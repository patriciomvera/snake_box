import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2539080 : Store4 := (node (node (node (node (node (node (lf 1161964990027153418) (lf 15369715802) (lf 1161964990027153418) (lf 1161964990027153418)) (lf 1499191) (lf 123709622509781) (lf 3440943)) (node (lf 30238247673875) (lf 1135011022027194524) (lf 1013430876934635680) (lf 3490145)) (node (lf 1482925) (lf 58829979639883) (lf 129758144315562) (lf 15369109520)) (node (lf 15906349229) (lf 50033618231379) (lf 136905641107641) (lf 128654538260526))) (node (node (node (lf 1812062219) (lf 15436914790) (lf 1812062219) (lf 1812062219)) (lf 100617260679318) (lf 120960977617098) (lf 3440955)) (node (lf 50031738724379) (lf 1441184869865881632) (lf 1941733) (lf 3391851)) (node (lf 15503532199) (lf 5436448781) (lf 9298240007367613317292) (lf 15033171992)) (node (lf 3288719405) (lf 133055538446547) (lf 16980549853) (lf 133053121708086))) (node (node (node (lf 1187983) (lf 136355146301546) (lf 1187983) (lf 1187983)) (lf 101717040857256) (lf 123709890978005) (lf 3293509)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 127558852591782) (lf 3342709)) (node (lf 12416524425) (lf 52232104501263) (lf 134706483716275) (lf 119857237147676)) (node (lf 1466419) (lf 1761367) (lf 3285391) (lf 13825065027))) (node (node (lf 6493974569610265067656) (lf 103366643761306) (lf 1843297) (lf 3359063)) (node (lf 53328528744465) (lf 7047094345) (lf 1925227) (lf 3383707)) (node (lf 128654538801323) (lf 53331750395921) (lf 136905641320661) (lf 15033172003)) (node (lf 1482805) (lf 118761685926038) (lf 3424537) (lf 16107814990)))) (node (node (node (node (lf 1630345) (lf 133055537627226) (lf 1630345) (lf 1630345)) (lf 30239992635415) (lf 136903762043081) (lf 3244337)) (node (lf 1499287) (lf 4228341815) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 1368103) (lf 120410416455883) (lf 68726792478765) (lf 133050571571216)) (node (lf 25841409253391) (lf 50033618214931) (lf 136904835801273) (lf 138550143057966))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 3825655833) (lf 1810525) (lf 3350935)) (node (lf 12550643867) (lf 811075) (lf 57731273482279) (lf 3309933)) (node (lf 15503646887) (lf 14832738507) (lf 16175145169) (lf 15704342552)) (node (lf 3288670225) (lf 5704933397) (lf 25636356158) (lf 113262180548666))) (node (node (node (lf 13892722831) (lf 16913399932) (lf 13892722831) (lf 13892722831)) (lf 1531963) (lf 121510733455517) (lf 3342667)) (node (lf 10403111055) (lf 127008023060679) (lf 66527500754985) (lf 3424633)) (node (lf 32438747504683) (lf 12322848423038629232654) (lf 134156727894194) (lf 126454307012636)) (node (lf 63225878470707) (lf 52232775721031) (lf 3416479) (lf 15704342595))) (node (node (lf 3422724115) (lf 4094124077) (lf 12986944728738600517712) (lf 3490135)) (node (lf 15100813469) (lf 14027399367) (lf 1630362445917470794) (lf 3506559)) (node (lf 3288703019) (lf 132505178595533) (lf 134706483601589) (lf 16643981347)) (node (lf 4094107701) (lf 53332287348821) (lf 3522845) (lf 119861129461846)))) (node (node (node (node (lf 1368215) (lf 15369764960) (lf 1368215) (lf 1368215)) (lf 11437260579666835849238) (lf 12765570287955625001034) (lf 3359031)) (node (lf 48929945346069) (lf 4094107697) (lf 133056343867619) (lf 3424615)) (node (lf 56628540203047) (lf 119860593524939) (lf 139104396091627) (lf 286744)) (node (lf 11142112669538808283150) (lf 102158438020455122562727954) (lf 68727329366077) (lf 117659958689846))) (node (node (node (lf 112161729937549) (lf 16912449637) (lf 112161729937549) (lf 112161729937549)) (lf 3825639449) (lf 53332555816989) (lf 3473729)) (node (lf 119859250954395) (lf 1745097) (lf 1612345848116068390) (lf 3359091)) (node (lf 7046832169) (lf 14027432077) (lf 1990771) (lf 16912449560)) (node (lf 97318524493969) (lf 14564368595) (lf 2040049) (lf 12483076154))) (node (node (lf 13892968591) (lf 11584834534455804051482) (lf 123709890928797) (lf 3457359)) (node (lf 10738647182) (lf 15503843527) (lf 132506789404873) (lf 3187075)) (node (lf 58827026554891) (lf 936862535504150670) (lf 68727597867123) (lf 136349911810076)) (node (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3547567) (lf 16912449603))) (node (node (lf 5570224147) (lf 68723570860061) (lf 12986944727638820388896) (lf 3440987)) (node (lf 352291) (lf 15638077641) (lf 1630361895557480490) (lf 95667175669776)) (node (lf 7315365933) (lf 114912858284177) (lf 2039929) (lf 11677491246)) (node (lf 7852171285) (lf 66526426882073) (lf 3260709) (lf 126458199326806)))) (node (node (node (node (lf 22541666230281) (lf 133055940280416) (lf 22541666230281) (lf 22541666230281)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3506487)) (node (lf 84628054252200188107210772) (lf 1441185969646010416) (lf 893029) (lf 3211625)) (node (lf 11745435815) (lf 5436448843) (lf 139104127639725) (lf 548888)) (node (lf 96768768688270) (lf 133605361377491) (lf 1711436585663037500) (lf 15369420854))) (node (node (node (lf 43433863553039) (lf 133056342933606) (lf 43433863553039) (lf 43433863553039)) (lf 8120639513) (lf 53332555767837) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 1876181) (lf 127008828350631) (lf 3506547)) (node (lf 12416524455) (lf 44535523139655) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 132503030800529) (lf 14832836821) (lf 3162371) (lf 16107651130))) (node (node (lf 44532435656719) (lf 103916399648923) (lf 6510338127) (lf 3162451)) (node (lf 53328528777241) (lf 5973286983) (lf 9150666052579048063144) (lf 3416479)) (node (lf 129204361732267) (lf 1712209) (lf 68727597867061) (lf 12482723875)) (node (lf 133603213631667) (lf 119311441748167) (lf 3244303) (lf 13825253454))) (node (node (lf 15944596496403) (lf 139100906021045) (lf 15101272273) (lf 3318163)) (node (lf 10773348927599370633250) (lf 1663051) (lf 129207851638955) (lf 113259361976336)) (node (lf 15906218155) (lf 123709085556881) (lf 1693419988130267192) (lf 123156980039726)) (node (lf 12685090997) (lf 66526963769417) (lf 3260711) (lf 136353804124246))))) (node (node (node (node (node (lf 1171593) (lf 126458467762266) (lf 1171593) (lf 1171593)) (lf 31339772796967) (lf 136903762043093) (lf 3457327)) (node (lf 47830433718291) (lf 516155) (lf 1859683) (lf 3514795)) (node (lf 1876141) (lf 50033081278475) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 1433647) (lf 63227757764691) (lf 16712016089) (lf 16107552814))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 1515577) (lf 120960977617050) (lf 3473723)) (node (lf 50031738707987) (lf 581699) (lf 2007269) (lf 3457387)) (node (lf 12282355879) (lf 7315628109) (lf 16175177961) (lf 827416)) (node (lf 3288719401) (lf 1744981) (lf 16980549821) (lf 136351656640566))) (node (node (node (lf 11745239183) (lf 138554169589866) (lf 11745239183) (lf 11745239183)) (lf 136351858475188) (lf 123709890977997) (lf 3342661)) (node (lf 10805797015) (lf 56630687948871) (lf 127008761233574) (lf 3252619)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 134706483585203) (lf 123155772080156)) (node (lf 32439284441139) (lf 52232775721043) (lf 3293443) (lf 14362001475))) (node (node (lf 7674638247921714299016) (lf 102816283967642) (lf 53332555800609) (lf 3408215)) (node (lf 6509830169) (lf 7047159881) (lf 59930565173291) (lf 3408255)) (node (lf 128655344107691) (lf 53331750363153) (lf 136905641320629) (lf 15435874339)) (node (lf 3825639475) (lf 118761685827734) (lf 3522841) (lf 133054732320846)))) (node (node (node (node (lf 1237135) (lf 136354072559706) (lf 1237135) (lf 1237135)) (lf 34638307581975) (lf 1117015867454554312) (lf 3162419)) (node (lf 1761431) (lf 4228341807) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 30239724216359) (lf 129206509478091) (lf 68726792233005) (lf 136349106503696)) (node (lf 11142112670088899674150) (lf 63227757748243) (lf 1121530463204868280) (lf 102266795671606))) (node (node (node (lf 1155085) (lf 16242221170) (lf 1155085) (lf 1155085)) (lf 8120639543) (lf 53332555817045) (lf 3375425)) (node (lf 14698127515) (lf 696393) (lf 57731273252903) (lf 3342701)) (node (lf 3288670247) (lf 15906480331) (lf 16175145137) (lf 1966104)) (node (lf 11215841098488869093392) (lf 5973385237) (lf 2072825) (lf 117660227125306))) (node (node (node (lf 113811198713999) (lf 136355683172466) (lf 113811198713999) (lf 113811198713999)) (lf 33539064487979) (lf 139103053766861) (lf 3391821)) (node (lf 87971266216078) (lf 14430052551) (lf 13282128667113555558440) (lf 3449251)) (node (lf 58827831877675) (lf 114912858300615) (lf 134156727763122) (lf 128653330300956)) (node (lf 63225878437907) (lf 52232775720983) (lf 3449251) (lf 1966147))) (node (node (lf 5570207763) (lf 4094124061) (lf 12986944728738600517664) (lf 3539287)) (node (lf 15100813457) (lf 14564270279) (lf 1630362445917470762) (lf 3539327)) (node (lf 4094042157) (lf 114912858316945) (lf 9150688575524852891828) (lf 16912449571)) (node (lf 3825639445) (lf 53332287348809) (lf 3178789) (lf 123159664394326)))) (node (node (node (node (lf 1630359) (lf 126458870415456) (lf 1630359) (lf 1630359)) (lf 11437260579116744491030) (lf 104575551798932480008470554) (lf 3408183)) (node (lf 31338296188951) (lf 4094107681) (lf 133056612303075) (lf 3457383)) (node (lf 10846928735012546469922) (lf 128656686547147) (lf 132507057873101) (lf 11677319192)) (node (lf 97318524510375) (lf 120410953392339) (lf 68727329235005) (lf 119858981978166))) (node (node (node (lf 112161730035853) (lf 16913309820) (lf 112161730035853) (lf 112161730035853)) (lf 8120639541) (lf 68725718605901) (lf 3506497)) (node (lf 1286173) (lf 1876169) (lf 1612345298024710182) (lf 3391859)) (node (lf 7046897705) (lf 15906611405) (lf 64329148424243) (lf 10469269532)) (node (lf 132503030849705) (lf 14832804051) (lf 2040033) (lf 15369453626))) (node (node (lf 13892968591) (lf 11584834534455803985946) (lf 123709890863261) (lf 3490127)) (node (lf 10335993998) (lf 15503909063) (lf 132506789404841) (lf 3219847)) (node (lf 58827831861259) (lf 114363102478478) (lf 66528306159669) (lf 138548935098396)) (node (lf 102816619602099) (lf 12617996333166656897046) (lf 3383707) (lf 117661569302606))) (node (node (lf 3422773267) (lf 8389107765) (lf 15101305041) (lf 3473755)) (node (lf 417827) (lf 14027399305) (lf 130307900334283) (lf 100065222246416)) (node (lf 11879686315) (lf 132506252353743) (lf 66528306077785) (lf 113261375242286)) (node (lf 12416622771) (lf 66526963769429) (lf 3309861) (lf 128657222615126)))) (node (node (node (node (lf 40133852274697) (lf 136354475212896) (lf 40133852274697) (lf 40133852274697)) (lf 101167352135846) (lf 121510733439179) (lf 3522871)) (node (lf 84628054252200188107210760) (lf 1441185969646010400) (lf 958565) (lf 3309929)) (node (lf 127005338443943) (lf 6241755211) (lf 130307900154029) (lf 13825064984)) (node (lf 96768768655502) (lf 119861130461395) (lf 1711436585662906428) (lf 126456051843126))) (node (node (node (lf 43433863536651) (lf 136354877866086) (lf 43433863536651) (lf 43433863536651)) (lf 66524279021593) (lf 68725987057741) (lf 3195205)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 127558852821190) (lf 3539315)) (node (lf 15637749927) (lf 44535523139599) (lf 1666395641519685682) (lf 10469531676)) (node (lf 1080961229026328720) (lf 16443449557) (lf 3187075) (lf 133053390143546))) (node (node (lf 82209907429036952849055752) (lf 102816351084699) (lf 6376087639) (lf 3277139)) (node (lf 2214830097) (lf 7047028807) (lf 8855486620552901755048) (lf 3441021)) (node (lf 129205167038635) (lf 53331750412365) (lf 112434676543674628493180980) (lf 13825064995)) (node (lf 102266796671155) (lf 119311441748119) (lf 3522833) (lf 15369617486))) (node (node (lf 10182981059645553156114) (lf 103916399599773) (lf 123709622460577) (lf 3375457)) (node (lf 1417385) (lf 50033081294923) (lf 129758144512202) (lf 117657408552976)) (node (lf 12685025453) (lf 123709085524113) (lf 1693419988130136120) (lf 11677769774)) (node (lf 16443187381) (lf 53332287234073) (lf 3244331) (lf 138552827412566))))) (node (node (node (node (node (lf 1237129) (lf 128657491050586) (lf 1237129) (lf 1237129)) (lf 31339772796951) (lf 123709622509769) (lf 3522863)) (node (lf 47832447000599) (lf 516151) (lf 63229100089443) (lf 3539297)) (node (lf 1876149) (lf 58829174300683) (lf 129207784521898) (lf 128652524994576)) (node (lf 26941189349415) (lf 63228026200147) (lf 16712016057) (lf 133052584837166))) (node (node (node (lf 2885902347) (lf 1966181) (lf 2885902347) (lf 2885902347)) (lf 3825655861) (lf 120960977551514) (lf 3506491)) (node (lf 50031738707979) (lf 614467) (lf 1892455) (lf 3506539)) (node (lf 127005875364007) (lf 100344827939109294114947084) (lf 16175177937) (lf 1875992)) (node (lf 3288719377) (lf 6241820755) (lf 1139544861982818492) (lf 138550679928886))) (node (node (node (lf 13892722831) (lf 16242311282) (lf 13892722831) (lf 13892722831)) (lf 136351858475176) (lf 123709890977949) (lf 3424585)) (node (lf 10805797007) (lf 118211393167559) (lf 1908841) (lf 3375481)) (node (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 133605898215603) (lf 10469810204)) (node (lf 63225878454323) (lf 48934106587207) (lf 3326211) (lf 14630469699))) (node (node (lf 7674638256168252850312) (lf 1548349) (lf 53332555735073) (lf 3424599)) (node (lf 6509830161) (lf 7047028745) (lf 59930564976683) (lf 3441023)) (node (lf 128655344124075) (lf 12396576851988690042896) (lf 139104664576213) (lf 1966115)) (node (lf 4094074931) (lf 118211594469526) (lf 3244315) (lf 136353267253326)))) (node (node (node (node (lf 1368207) (lf 138553095848026) (lf 1368207) (lf 1368207)) (lf 11437260579666835947558) (lf 1794139) (lf 3277107)) (node (lf 14429905047) (lf 4228309039) (lf 133606435250403) (lf 3359079)) (node (lf 56628003282983) (lf 129207314784459) (lf 13429720636300764741676) (lf 138548129792016)) (node (lf 11142112670088899674126) (lf 63228026183699) (lf 2072701) (lf 12214362166))) (node (node (node (lf 42332338626571) (lf 16643981413) (lf 42332338626571) (lf 42332338626571)) (lf 66524279136297) (lf 53332555817037) (lf 3408193)) (node (lf 120409073885339) (lf 11953940565911115726914) (lf 1612345848116297798) (lf 3285391)) (node (lf 2751782921) (lf 13758980237) (lf 16174948529) (lf 16241279000)) (node (lf 97318524526737) (lf 7852499029) (lf 2072817) (lf 119859250413626))) (node (node (node (lf 1433743) (lf 138554706460786) (lf 1433743) (lf 1433743)) (lf 32439015923739) (lf 121510733389981) (lf 3359055)) (node (lf 10738679958) (lf 127008023109831) (lf 13282196222757233557544) (lf 3506553)) (node (lf 32438747488267) (lf 114912858300559) (lf 133605831098546) (lf 16107405340)) (node (lf 92484965266054652776169490) (lf 52232641470487) (lf 3482023) (lf 16241279043))) (node (node (lf 1812127763) (lf 8389107771) (lf 12986944728738600452128) (lf 3359067)) (node (lf 123156108116112) (lf 15638012103) (lf 1630362445917274154) (lf 9663873040)) (node (lf 3288702989) (lf 123709085573321) (lf 9298262528114529304756) (lf 100067235512366)) (node (lf 7852204085) (lf 66526963769431) (lf 3195173) (lf 14362124374)))) (node (node (node (node (lf 1630375) (lf 128657893703776) (lf 1630375) (lf 1630375)) (lf 101717107957927) (lf 12765570287955625000986) (lf 3424567)) (node (lf 48932092911641) (lf 4094042145) (lf 827491) (lf 3506535)) (node (lf 10847144907794660253730) (lf 128657491853515) (lf 132507057873069) (lf 12214255640)) (node (lf 792729753094504590) (lf 133605092925651) (lf 68726792364093) (lf 123157516910646))) (node (node (node (lf 1171471) (lf 128658296356966) (lf 1171471) (lf 1171471)) (lf 3825541145) (lf 68725718605853) (lf 3522881)) (node (lf 33537319477275) (lf 1745101) (lf 128108608643271) (lf 3424627)) (node (lf 7046766601) (lf 14832738445) (lf 63228563054643) (lf 95667980976156)) (node (lf 132503030849681) (lf 16443416787) (lf 1974497) (lf 126456320278586))) (node (node (lf 1187857) (lf 11584825526706189451290) (lf 6510338139) (lf 3539279)) (node (lf 1318945) (lf 1646665) (lf 136904835915945) (lf 3375485)) (node (lf 90068884478223274941366282) (lf 114363102445710) (lf 68727329415221) (lf 11677319203)) (node (lf 133602945179827) (lf 12617996333166656798742) (lf 3211529) (lf 119860592590926))) (node (node (lf 5570256915) (lf 8389107757) (lf 123709890896033) (lf 3490139)) (node (lf 811043) (lf 15638143177) (lf 130307900334251) (lf 102264245534736)) (node (lf 12684992683) (lf 123709085573265) (lf 66528305946681) (lf 117659421818926)) (node (lf 12685058227) (lf 53332287332377) (lf 3326245) (lf 16107880534)))) (node (node (node (node (lf 1188989886728896521) (lf 138553498501216) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 101167352135830) (lf 121510733373595) (lf 3359035)) (node (lf 1269787) (lf 1441185969645944864) (lf 1876195) (lf 3342697)) (node (lf 12282306727) (lf 6241787981) (lf 139104396091597) (lf 14362001432)) (node (lf 96218677297294) (lf 133055269994707) (lf 1711436585126035516) (lf 128655075131446))) (node (node (node (lf 1215997189231337482) (lf 138553901154406) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 136901614297269) (lf 53332555702301) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1630279) (lf 127558852821158) (lf 3277173)) (node (lf 12416589993) (lf 52232104534087) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 1080961229026295952) (lf 16443482325) (lf 3195139) (lf 136351925076026))) (node (node (lf 114909770817673) (lf 103366643826858) (lf 6376087631) (lf 3293523)) (node (lf 6509830173) (lf 4899528713) (lf 9150634525732254580904) (lf 3506557)) (node (lf 129205167055019) (lf 53331750412361) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 133053122248883) (lf 119311441649815) (lf 3178773) (lf 126457662455886))) (node (node (lf 14228553877) (lf 139100906021037) (lf 15101272225) (lf 3408225)) (node (lf 1482921) (lf 58829174317131) (lf 129758144512170) (lf 119856431841296)) (node (lf 15906250925) (lf 8855446076609772716176) (lf 1693419987324829752) (lf 15369355310)) (node (lf 16443220149) (lf 66526963769369) (lf 3359023) (lf 123159932829786))))) (node (node (node (node (node (lf 1368201) (lf 16107913306) (lf 1368201) (lf 1368201)) (lf 31339772698647) (lf 136904298930391) (lf 3211569)) (node (lf 47832446984211) (lf 516143) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 125356406571176) (lf 99740291233316286277107722) (lf 1941613) (lf 16107307024)) (node (lf 26941189349391) (lf 63228026216531) (lf 16711884985) (lf 136351119769646))) (node (node (node (lf 5033385995) (lf 1966309) (lf 5033385995) (lf 5033385995)) (lf 3825655849) (lf 120410617757850) (lf 3522875)) (node (lf 10404224881745549475850) (lf 680003) (lf 57731273482311) (lf 3244397)) (node (lf 15503581351) (lf 14027432139) (lf 16175177905) (lf 15435874328)) (node (lf 3288702993) (lf 7852433491) (lf 778303) (lf 12482797626))) (node (node (node (lf 11745239183) (lf 16644964472) (lf 11745239183) (lf 11745239183)) (lf 136351858458792) (lf 139103053766869) (lf 3244363)) (node (lf 10805764239) (lf 13893181639) (lf 66527500755017) (lf 3408249)) (node (lf 1400875) (lf 12322848423588720590862) (lf 134156727894226) (lf 15369207836)) (node (lf 32439284424723) (lf 48934106587159) (lf 3350935) (lf 15033172035))) (node (node (lf 1543675923) (lf 4094124085) (lf 53332287299617) (lf 3473751)) (node (lf 10805813393) (lf 99135754527527676485877768) (lf 58830516477995) (lf 3473791)) (node (lf 1417261) (lf 123709085573325) (lf 139104664576181) (lf 16241279011)) (node (lf 7852171315) (lf 1777753) (lf 3490077) (lf 138552290541646)))) (node (node (node (node (lf 1630351) (lf 15033213024) (lf 1630351) (lf 1630351)) (lf 11437260579666835947542) (lf 51133398278219) (lf 3309875)) (node (lf 14429905047) (lf 4228325409) (lf 128658297356515) (lf 3408231)) (node (lf 56628540153895) (lf 129207314800843) (lf 13429788191944442740780) (lf 10469212184)) (node (lf 11142112670088899641358) (lf 102157552558725185994768402) (lf 68727329366109) (lf 113261912113206))) (node (node (node (lf 24740957921293) (lf 16644874360) (lf 24740957921293) (lf 24740957921293)) (lf 66524279136281) (lf 68725987057755) (lf 3440961)) (node (lf 14698373275) (lf 1679561) (lf 1612345848116297766) (lf 3482023)) (node (lf 3825606697) (lf 14832771277) (lf 1085497268139327664) (lf 16643981336)) (node (lf 132503030849709) (lf 7852433429) (lf 2072801) (lf 123157785346106))) (node (node (node (lf 1695887) (lf 138555109113976) (lf 1695887) (lf 1695887)) (lf 11584834534455804051498) (lf 139103053766813) (lf 3440975)) (node (lf 10738679950) (lf 14430101703) (lf 136905372803303) (lf 3539321)) (node (lf 58827831894059) (lf 114363102478534) (lf 2007157) (lf 133051376877596)) (node (lf 92487031301390908245950482) (lf 52232641372183) (lf 3514795) (lf 16643981379))) (node (node (lf 3422740499) (lf 68723570860085) (lf 12986944728738332016672) (lf 3391835)) (node (lf 319523) (lf 14564335817) (lf 13355929156955920744490) (lf 85771570872336)) (node (lf 7315267629) (lf 132505178595529) (lf 9298276040562678857908) (lf 102266258800686)) (node (lf 7852236853) (lf 53332287348761) (lf 3227941) (lf 15369683030)))) (node (node (node (node (lf 891803995751956616) (lf 16107962464) (lf 891803995751956616) (lf 891803995751956616)) (lf 101717107957911) (lf 12765570287955624935450) (lf 3473719)) (node (lf 84628054144109948558278664) (lf 3825606689) (lf 860261) (lf 3539303)) (node (lf 100617059377319) (lf 1679437) (lf 139104127639757) (lf 12482723864)) (node (lf 96768768688294) (lf 133605361361107) (lf 1711436585663037532) (lf 12214640694))) (node (node (node (lf 25839664226315) (lf 16108011622) (lf 25839664226315) (lf 25839664226315)) (lf 8120639529) (lf 68725987057749) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 1876173) (lf 128108608413863) (lf 3473779)) (node (lf 11879653543) (lf 1695823) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 132503030833297) (lf 14295916693) (lf 138555110064352) (lf 128655343566906))) (node (node (lf 26939175854093) (lf 11584834533905444192282) (lf 6510338135) (lf 3244369)) (node (lf 2214830105) (lf 5436416071) (lf 9150666052579048063176) (lf 3391869)) (node (lf 102816082665643) (lf 113813011087502) (lf 68727597867093) (lf 12214255651)) (node (lf 133603213615283) (lf 12617996332616565440534) (lf 3211535) (lf 123159127523406))) (node (node (lf 5570453523) (lf 8389107741) (lf 15101304993) (lf 3539291)) (node (lf 434217) (lf 14564270217) (lf 130307900137643) (lf 9664225296)) (node (lf 11611234445) (lf 132505178595473) (lf 1693419988130267224) (lf 119858445107246)) (node (lf 16443154611) (lf 66526426865689) (lf 3162407) (lf 133055269191766)))) (node (node (node (node (lf 109962438246537) (lf 15435874405) (lf 109962438246537) (lf 109962438246537)) (lf 101167352037526) (lf 120410684874907) (lf 3391803)) (node (lf 50029725442067) (lf 1441185969377509408) (lf 1908965) (lf 3359083)) (node (lf 127005875314855) (lf 7315529805) (lf 9298226494919463764140) (lf 14630469656)) (node (lf 1450033) (lf 133055538430163) (lf 16980549869) (lf 16107618358))) (node (node (node (lf 1216014781417381898) (lf 16108044394) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 136901614297257) (lf 68725987057693) (lf 3260741)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 1044962122311188646) (lf 3309941)) (node (lf 15637815465) (lf 52232104534031) (lf 134706483716307) (lf 117658213859356)) (node (lf 1080961228892078224) (lf 16443416725) (lf 3227907) (lf 138550948364346))) (node (node (lf 114910844690577) (lf 103366643826842) (lf 6376054863) (lf 3342675)) (node (lf 2214797329) (lf 5973352521) (lf 9150666052578913616040) (lf 3359103)) (node (lf 102266259734699) (lf 53331750412305) (lf 139104933028083) (lf 14630469667)) (node (lf 133053390684339) (lf 118761685926086) (lf 3277077) (lf 128656685744206))) (node (node (lf 1237015) (lf 139100906021021) (lf 15101206689) (lf 3440993)) (node (lf 1876137) (lf 50032947060747) (lf 1062978719843958954) (lf 123154966773776)) (node (lf 12684992653) (lf 1728595) (lf 16712114361) (lf 126455514972206)) (node (lf 9002857885867424759956) (lf 66526426767385) (lf 3408175) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1caa428c39907bd 0xbbc15d48538472 0xd5c1aa830b10ab 0xd5c174835290af) (w 0x1a36370868c90b3 0x18aa42dc3fd0e4d 0xff4395485d8dc2 0x18d242fc847102e)) (q (w 0x218614f86358ba2 0x216e41d885b1025 0x18bc431c6cb0d91 0x219e177840a90cb) (w 0xf8a434c48d0975 0x21b61aa886b8016 0xa0c3bc815d0f5d 0x1b842fe486f850e))) (q (q (w 0xa1c142876c90e3 0x128c027885690e7 0x21d6365867e90af 0x15ec23788778d92) (w 0x21ee04583e290f3 0x16a242bc56510ae 0x173e2e7887d8dd2 0x174c43fc6df0b51)) (q (w 0x1b12441c6c51103 0x1b8436f48858dc2 0x11bc443c5a90cf6 0x1e8c22a82851113) (w 0x1b8430e488b9016 0x15ec432829e8c3b 0x223e2e68692911b 0xb3c42b48918966)))) (q (q (q (w 0x17f642e85fc90af 0x1c72442c8850c21 0xc3c210489387fa 0x16b442b87f4912b) (w 0x225e111821c90af 0x108244cc13b09bd 0xc9c42a489b8732 0x20fa44ec35510ab)) (q (w 0x215e42b889f8b5a 0xaea450c287031d 0x228e1b5837186e2 0x21fe2e9828310fd) (w 0x1c1c072822b10f1 0x22961f684570f3e 0x39444583ef0e5d 0x88440b88a50e16))) (q (q (w 0x15041ac836b112a 0xc2c27d83530a7e 0x54009800f0576 0x16ac2a784a3058e) (w 0x15942d085af0b5a 0xbcc00b453f8b3e 0xc2c1b842f3869a 0xdc6022835706aa)) (q (w 0x48c2d0c15d0339 0x2296088818a9117 0x229e2d685ab108d 0x172c36488530af5) (w 0x87c3cf48a98cfe 0x69444682230456 0x2c028800d0f06 0x22a4237488d86aa))))) (q (q (q (q (w 0x16b42a7888d06b2 0x223607283ed08ae 0x1e7c445c0511115 0xa0c14287830f72) (w 0x14fc2d6888d050e 0x22a61f88720911b 0x16bc2d6888d102d 0x22ae0ec825c911b)) (q (w 0x16b4453888d0e0d 0x227c42b853f06e2 0x1d321b8c4a30aca 0x15ea29fc8070862) (w 0x9ac3a648579106 0x223615e83549107 0x1e2a44fc5ad0f71 0x1fa2453c283050a))) (q (q (w 0x1ff2456c45508ae 0x22be45687eb08b6 0x86a44ec89d06ad 0x22c608f84c10286) (w 0x22ce14382830edd 0x35423783ed1125 0x22de09384c0916b 0x34245cc37506a9)) (q (w 0x1b4430548bb81d6 0x3e40e785eb0c17 0x22f604680d2839f 0x151a45fc22b0419) (w 0x23061ca83e10776 0x12de17684b709b9 0x15ba461c26d0531 0x187431548c583f6)))) (q (q (q (w 0x21561d88854918f 0x2072464c1250979 0x1b6433e48cb8b5a 0x14c06748cd8dae) (w 0x2346141829c919f 0x18cc469c6830d01 0x194246bc46d11ab 0x1a0c32948d98d5e)) (q (w 0x18562e586148ca7 0x236e36b86d90c59 0x19ec336c6e10cd9 0x237e36c861e91bb) (w 0x17d415685c70c85 0x110c1b682ba91c3 0x239637285a891c7 0x63c473c5cd0c05))) (q (q (w 0x117c3f546318c62 0x115c3bc48e988b2 0xd9c15d48eb8eea 0x1e4422d879291db) (w 0x204422a880091df 0x1846370861091e3 0x18aa432c8650af5 0x23d610888f38c22)) (q (w 0x198247bc6cb0cc9 0x23ee36288f98dc2 0x16a430186af0dcd 0x18162e886048c07) (w 0x1fe2327c8f70c9d 0x88247ec7910456 0x112c15d48ff824a 0x1e441f687a28897)))))) (q (q (q (q (q (w 0x23e433d49018f2a 0x241636c86d69207 0x1e54483c22b1035 0x242e02981989213) (w 0x17c40e885c10c19 0x24363f781068b83 0x41a487c6390559 0x171c2fa49119066)) (q (w 0x7ac32185c781f2 0x128c2a441eb855a 0xa72489c49d0beb 0x2bc069491591aa) (w 0x1ebc22b87aa922f 0x246e02980d29233 0x152248ec8df0c25 0x116438d491f8abe))) (q (q (w 0x248e24684fc9243 0x11b2492c6310539 0x1b84326492788ae 0xd1c495c67b1253) (w 0x24be36c866e925b 0x24ce20a89318cc6 0x2122162c2c506a9 0x130249ac7e706e6)) (q (w 0x67249bc11b09a6 0x9ac3a94939824a 0x217436f493b84da 0x9dc42ec5a9053a) (w 0x1ed41358748927b 0x1cd413b8788927f 0x250e24288149283 0x251624e84a30a8d)))) (q (q (q (w 0xdf24a3c6830dd1 0xd541ab82ef064e 0x1dd41f687869293 0x207421a87fc9297) (w 0xad41be494d8e86 0x15442bd494f8562 0x1a7e370869e92a3 0x94a4a9c2d106a9)) (q (w 0x90a4aac271029e 0xa7a121c24501fa 0x18c414f4245834a 0x109a318c5a7034a) (w 0x256617c895786fe 0xc5235ac6cb0d69 0x1b84358495b864e 0x109c194831292bb))) (q (q (w 0x236c14d495f8846 0x9dc4b0c59b11b7 0x1e4c088880292c7 0x259e088863092cb) (w 0x184a4b4c3930575 0x15f24b5c6b30db2 0x172c36d496d8d8a 0x147a4b7c6c90b36)) (q (w 0x7e412f451f8942 0x2bc067497183e6 0x25d6463825092e7 0x38c38e49778536) (w 0x1f5c22e87fc92f3 0x25f636885b892f7 0x25fe07c80010bd6 0x1bd24c0c4c50af1))))) (q (q (q (q (w 0x15ea4c1c7a90092 0x1b64359498587fa 0x26264ae86c4930f 0x184c2bd83cb041d) (w 0x1acc2e985c90d8a 0x15ea1e5c5a70d62 0xf341e1820f110a 0xf0e2d383cb0a76)) (q (w 0x1a3a1e5c2390e41 0x14f425986b30db2 0xf361e683cf0ba7 0xa721e7c2290e39) (w 0x9b4358c18d0bfa 0x862359c5a7034a 0x16e400042198382 0x4c1aa45b98b76))) (q (q (w 0x22162a8853a8b77 0x58a48ec91d0425 0x1b642ff498b82e6 0x8e438e498d8c3e) (w 0x8a4115872e931f 0x264e46382529323 0x8ac3b649958536 0x206422c87e2932f)) (q (w 0x1e5422c878e9333 0x206c22c87e49337 0x1f9c22c881c933b 0x26860578422933f) (w 0x25ec22a84590fa9 0x268e1b782ba92f7 0x26962d381c904ad 0x189a4d3c1110321)))) (q (q (q (w 0x8bc4c245d18ba2 0x261608884b28c4f 0x342248c49d0921 0x173430b49a9809e) (w 0x26ae28384fc8b9b 0x14ea4d6c30f06ad 0xf0a4b5c20d12d6 0x1f4a1e1c1c90aa2)) (q (w 0xc3c4d7c7d708ae 0xa7a4d8c8e9115e 0x21dc2be49b38456 0x169c1358976936b) (w 0x51c30f89a492ef 0x184e30981990b92 0x3b24dbc15d0331 0x7244bb49b98152))) (q (q (w 0x26f611487209377 0x112e21084470895 0x269a474c8e9135d 0x23cc10749a78b4e) (w 0x1abc35149af8536 0x269427886230d47 0x5d40bd8198937f 0x270e09b81989383)) (q (w 0x12cc10685cd0d25 0x72412845cd8b4e 0x271636c86a08d27 0x93a4e3c36f06a9) (w 0x12407649c98ba2 0x2736027899a9397 0x273e3d484590f5d 0x8324e8c04f12f5))))))) (q (q (q (q (q (q (w 0x11643ee49d38222 0x8bc49049d59026 0x1962490c99d120e 0x275e31c86598da2) (w 0x238a4ecc5510fcd 0xc3c21348e38882 0x27760d2870693b7 0x42410849df8f06)) (q (w 0x278e027835693c3 0x34a4f2c47f06a9 0x27a602789e78022 0x12ca4f5c00d06a9) (w 0x1a8434884f1067a 0x17fc30085c90b96 0x169c242814f0322 0x172623e80d0867b))) (q (q (w 0x1a422e5c399084d 0x11f406646a18d96 0x27be166835693db 0xaea4f8c4430849) (w 0x110c21049f38886 0x27de00a83e493eb 0xee415d49f98022 0x27f6029835293f7)) (q (w 0x27fe006801506a1 0xf82500c01507c5 0xca42114a0385d6 0x281e08081be940b) (w 0x26fa42ac85507c5 0x101415d49bf890a 0xb3c1f24a098802 0x283607d82469417)))) (q (q (q (w 0x15442bd89890a75 0x27ce22089f2941f 0x1544508c3f10af5 0x6f407d81ba9427) (w 0x6f623b80ce8377 0x23b21a5c34b07bd 0x14c1ab48ed86da 0x1f6c22e8800942b)) (q (w 0x44be8638942f 0x71c4bf497d855a 0x11744054a198386 0x117438f4a1b8fca) (w 0x7641104a1d8e36 0x28864c689a4943f 0x3e2511c1d904c5 0x117c37c48e191c2))) (q (q (w 0x117c3ba4a258df6 0x117c3f04a278ee6 0x116c3bb4a298fea 0x116c4034a2b8eea) (w 0x12742474a2d8fea 0x1f7c22c8814891f 0x1dcc22c8778945f 0x245648a846a9463)) (q (w 0x151a519c39907c1 0x28d61cb8423077a 0x9ac4bac97511a1 0x280e50183e4946f) (w 0x23ce10788f3053d 0x18a2e0c5c101f1 0x277a19ac32f066a 0x109a51cc19f0332))))) (q (q (q (q (w 0x7642a64a05940a 0x12e625c84909477 0x11aa51ec55110ad 0x24bc3714a3f910e) (w 0x290e2d484111483 0x26a522c455085e 0x25f200cc0190476 0x130211dc2fb0606)) (q (w 0x1082523c2f105d2 0x9dc14d4a498626 0x7dc2a1856a9497 0x15ae432829a8a87) (w 0x15da432c0af04bd 0x12ec2a384c50a9e 0xf54481846e949b 0x16ac13687a4949f))) (q (q (w 0xe241c0897c94a3 0xaec1c9831094a7 0x295e16683e494ab 0x67252cc42f082d) (w 0x16bc14049c39386 0x105446e846a94b7 0x145e28b84fa94bb 0x152252fc04906a9)) (q (w 0x2a40674a6183b2 0x33a531c04901ce 0x145426f4a658156 0x299e2b48561020e) (w 0x29a6237892b0685 0x29ae3c185110f11 0x21d6332887508d5 0x11ba536c4d30979)))) (q (q (q (w 0x10bc5354a6f86ba 0x19a2539ca3f14e3 0x16a24a3c5a9128e 0x10fc51f4a758dc6) (w 0x1e2413f873494ef 0x28fa53cc42f0862 0xff43894a7b885e 0x1b5c36c86e294fb)) (q (w 0x165c540c5a914ff 0x190e32182ac9507 0x11ac1ea80930e25 0x1b1c33e86630af6) (w 0x10bc2cb86d70db2 0x24e2a785650f12 0x41a538ca7108d5 0x87c28a8a85823a))) (q (q (w 0xf54111878300fe 0x1b2c36286650af6 0x16a436f86e50dc2 0x2a1e3be854f0ad2) (w 0x1984259820b07a9 0x19ec34186e10d2a 0x38c389420b8d02 0x2a2e1f887129513)) (q (w 0x41c290812114d9 0x29b600a84bc8243 0x3ec5338a8d8976 0x151c2b485650242) (w 0x1e0a090c2b5091a 0x2a3e3bc8a678b6a 0x16a22e7c5cf0ce9 0x23342cb4a918dce)))))) (q (q (q (q (q (w 0x15943c4842f08d2 0x9b43b74a938a9e 0x21cc0718a72952b 0x3540664a9788ba) (w 0x2a6e2d887829533 0x19a254ec3ef0e25 0x27452c4a9f8d06 0x21c1ae80cd0476)) (q (w 0x1a041ea846900fe 0x1a0c06a86690cea 0x1db4439887d14e6 0x11743bd87550ee2) (w 0x1e0c2888789085e 0x29fc2ce46698586 0x1dbc459826d0b52 0x1e24217866903b2))) (q (q (w 0xe8c2a587830a22 0x141c22e82c30126 0x199403f83d48cd3 0x1b9406a86cb01a2) (w 0x29fe22e85a914e6 0x16a412b85d10dd5 0x1a1431a8a4a84af 0x186e31b861a9543)) (q (w 0x2a8e2d4820f0dd6 0x342552c085045e 0x22cc51f4aa781aa 0x152c21781d9154e) (w 0x3c50483bb0ef2 0x1df404783e507c2 0x4c1f04aa9856a 0x2a5c3b94aab87be)))) (q (q (q (w 0x1c4c554808b1416 0xad43be8a090ef2 0x1de41f384551556 0xad43be8aab1412) (w 0xaf41ac834e952f 0x19a40498a930ee6 0x24e2b087870a0e 0x28fa334c77f151e)) (q (w 0x1c4c4598a9381c6 0x1ddc5158779085e 0x28ac334854b03b2 0x299c3bb8a970eea) (w 0xd4c007834e8cd3 0x2ab615e89e29553 0x1a0c37485a90416 0x2aa41ac84690d02))) (q (q (w 0x39402086f08417 0xb0c4398a7314fe 0x151c241820b0ee6 0x2a3c3b6842f0126) (w 0x2a5c3ba8a2b0cd2 0x1dd2049c77f0eee 0x19a654b820b953a 0x1de42d98a8b0f0d)) (q (w 0x2a5c3ba80930cd2 0x2c1ab40938eee 0x29aa334ca0b059e 0xa3c2d440938126) (w 0x1b8c33e857b08d6 0x165c36b86d90d8e 0x15843c3854f085e 0x2a3c147c5650f12))))) (q (q (q (q (w 0x1ba44a58a8e8dd3 0xeec2b08aab1456 0x1ddc04984f30a8e 0x1b742ce40938a0e) (w 0x1ba623586810d06 0x1cd4283894101ba 0x29ae3bc84570f12 0x29aa539c27104a1)) (q (w 0x1de45558775153a 0x112422084470772 0x111e04984210852 0x2a1a535c0af03b5) (w 0x252c53581d91166 0x15843ba82c30f0e 0x289c54785690efe 0x28d43b983bb1556))) (q (q (w 0x13cc18785470a9a 0x34a049c093088e 0x186c10944478026 0x1df4090809294d7) (w 0x54009821e8127 0xaec28987828243 0x24e3be809314ff 0x86c543c0110439)) (q (w 0x2d405e87349517 0x2d606a8265013a 0x19c4538859d082a 0x1b84365867b0daa) (w 0xb0c1e886610cca 0x252c2928aa90ee6 0xedc1d987750b62 0x1e2415d842f072a)))) (q (q (q (w 0x1df43c185110a26 0x1dfc049837f0a0e 0x22ca538c77908aa 0x13c1aa4a9783b2) (w 0xaf41618773155f 0x16c44a5852507a2 0x104433786d90cc6 0x1e0c2888789085e)) (q (w 0xcac15d83950eea 0x1df422a8a7105f2 0x1de43bf809306fe 0x1df41cb8a7e94e3) (w 0x29c60498a710eee 0x18e253fc2390e25 0x18e615686870da2 0x87a538ca6714e1))) (q (q (w 0x4c1104ab1827a 0x2ad60af85049567 0xab255bc11f0979 0xb44261463d8c7a) (w 0x12ec44c84c29573 0x187c36c8a749133 0x130a55dc2530c3f 0x123455ec2d113d6)) (q (w 0x75c1888ab4957f 0x123454684d3020e 0x2ad42928abe956b 0xaec1cb83b50a92) (w 0x1df43c185150a26 0x24e538848d0126 0x29c61ac82f91551 0x2aa255ac5810439)))))))) (q (q (q (q (q (q (q (w 0x2afe15d88ed0616 0x8ec066809d082d 0x27d618689f49583 0xab2561c0af1165) (w 0xc342104ac58c82 0x15340fb856e958f 0x23145454ac98a8e 0x21cc45981d90a96)) (q (w 0x2b362058aaa9597 0x1de2567c30d0895 0xda45544ad18b5e 0x1e0c3be82bb0616) (w 0xe0403f8ac095a7 0xf441ea835d0712 0x19ec337866508d2 0x35437086d90d96))) (q (q (w 0x28fc36f86e30dca 0x1dec3aa87710b52 0x252c56582c308aa 0x2b4c3b98acd0eea) (w 0x2a6c3bf8779085e 0x1e0c2da877d0b1a 0x1b8e2d687888cdf 0x8ea337c7830cde)) (q (w 0xf4426383890702 0x193433084ad0686 0x19ec34186e10d2a 0x193616184690d02) (w 0x108422185b11599 0xaec3378777061a 0xab2560c7830efa 0xea44ebc39113ae)))) (q (q (q (w 0xf441ea84c700ce 0x17a433084ad016e 0x1a0c31b86e10d2a 0xb0c34086850cf6) (w 0x289c4a5877308d6 0x37456087751552 0x1e2439a877904ee 0x10a4226832f0886)) (q (w 0x28142108acf013a 0xc5c298877b0ee2 0x1e1c18684fb0906 0x1e0c33787770b62) (w 0x1dfc049877d0576 0x1986496846e80cf 0x21ca337c6830ce9 0x95c3b74675952e))) (q (q (w 0x51c04e868184b6 0x1a560e08501084e 0x289c496c4011555 0x2a842354a979462) (w 0x1c4c0718a7a9543 0x1de44a58ac18cea 0x2b2e2a58a9b14ce 0x1e24567c5ad0f05)) (q (w 0x13ea565cacb15a7 0x1b1c2bb4ad58622 0x1b5c29786d9098a 0x5c4083859b0372) (w 0x19e4354850d02ce 0xd7c15686f10c82 0x19341ac835d06b6 0x1dcc56a84830f06))))) (q (q (q (q (w 0x1df43bd87550ee2 0x1906217840d09c2 0x11ac52c80b50b35 0x10bc33f86710db6) (w 0x1b2453f857a816b 0x29c4234464d8d96 0x1934217867f016a 0x1de44a5828f0c82)) (q (w 0xefc1de878914ce 0x2b2c2a785690aca 0x19c1d182b50126 0x1dd43bf8a9b0f0e) (w 0x15a630f8250851f 0x152c55583e71581 0x187e1478a670ef2 0x187c320c3bb1555))) (q (q (w 0xa3e569828f00ce 0x1c4263835b13ad 0xf541e884ad0686 0x1abc33286910ca2) (w 0xb0c37286e70d96 0x1a5417c861f8b52 0xe8c298877b0ee2 0xc3c34a464d8eee)) (q (w 0x252c33a864d0ee6 0x152c2418a670ef2 0x1e1c03380930a8e 0xa3c3bb877f1536) (w 0x1dc430f464d8eea 0x19c1d185310ef6 0x1dfc17c8a9b0f0e 0xe8e14787771586)))) (q (q (q (w 0x13f40e081470d01 0x2b0c1d184830a9a 0x1dcc53387791296 0x10842118895013a) (w 0x19c049864d077a 0x1dd414787771536 0x2b454a829a8747 0x10fc37087350c56)) (q (w 0x38c2d48a3f0dbe 0xee421187130472 0x19d43c48aab07ce 0x1e1c2a587830b5a) (w 0xe8c49687791536 0x1904033828f0eee 0x1de2147c0670746 0x28ac22b88950882))) (q (q (w 0xc3c33443a38eea 0x299c3bc84550eee 0x19c1478a970746 0x16a4520841480cf) (w 0xe8e2208894851f 0x2a3230fc4f906ad 0x96c0af80fb09be 0x226416883110846)) (q (w 0x151c15a83bd0ac2 0x19063be85b50a9a 0x19042d785b31591 0x248c24684fb0efa) (w 0x15da320c09300ce 0x1e1c546894b098a 0x188413682548c9b 0x2aac32686c90d96)))))) (q (q (q (q (q (w 0x28d404e825b0ede 0x15340e0854f028e 0x15943c485610776 0x1de415a83110a8e) (w 0x1b241688a4c84ab 0x153c4a580b50d96 0x2d622a87870a8e 0x2d4326c2cd07bd)) (q (w 0x1e2412a830f0eee 0x15941df83bd0ac2 0xbe42a389230776 0x19c049848d09f6) (w 0x2b2205ac6410ef2 0x2d43c185ad0b62 0x19e033848d0efa 0x15b205ac2390ad5))) (q (q (w 0x127c25b42558946 0xefe25188c4877b 0x136225bc4a30add 0x127c26b44d9893e) (w 0x136e24f84da89af 0x148226fc49f09bd 0x127c26e45218942 0x150e251854289bb)) (q (w 0x132a0aac0f102a9 0x126c2ad44cb892e 0xc1e15283068ab7 0x1572266c4970999) (w 0x3cc0e8455d8936 0x73607981cc83a3 0x143a089c0ef0225 0x1264286450f8932)))) (q (q (q (w 0xe4615383908a1b 0x4521c7c2a7071d 0x3d4244411581de 0x121e07a84868913) (w 0xbca245c0f50915 0xa0c46142f3858e 0x159614288be8ac3 0x22d20e7c0f3039d)) (q (w 0x115c527456d915a 0x8ee152823a8adf 0x29ea320c45914d1 0xa9c529465188aa) (w 0x19a622a8a5c8ccb 0x22e1c5c30001 0x16f400045c58b8a 0x62df80008b7b))) (q (q (w 0x3e22dfc5eb01f1 0x17bc07c45eb8bda 0x17be2f880f88bdb 0xab207cc5f301f1) (w 0x18fc15645f18c76 0xb9e32282e6855b 0x16a2192c64b0649 0x1b6419245a98dd6)) (q (w 0x178636585e0864b 0x179a173c6cb05cd 0x18dc2ed45e78d06 0x178e31b85e28bb7) (w 0x1a1a2f4c6370bd1 0x1b442fb45f38da2 0x16f636985bc8bef 0x17c22f5c6d30bd5))))) (q (q (q (q (w 0x1b0c00045f18da6 0x17b636185ec8003 0x17e231bc6c30c79 0x1ab42f745f98d5a) (w 0xab635682ac8bdf 0x170a31dc6790cb9 0x19e456245c38cf2 0x171631485c48c7b)) (q (w 0x121a244c2a90911 0xaa424544878552 0x122624a84888917 0x122a243c495090d) (w 0x1274249448b892a 0xef609d83bc8927 0x25522a1c3b50a85 0xb4c1cd428b8516))) (q (q (w 0x18fe0508a728c53 0xa6a322c00d0441 0xc04521464b84d6 0x131c26488e08cbb) (w 0x1a060ba81608cf3 0x18aa341c26304be 0x170c30746879102 0x15ec47d83d28c1f)) (q (w 0x1a561848aa88d23 0x1532356c64f0691 0x1062357c549076a 0xc541a746c39262) (w 0x1b26054825e8d8f 0x342365c2750b8d 0xafc4be46d18026 0x1b5e343829e8da7)))) (q (q (q (w 0x152a36cc5c50d15 0x1fc06546db86fe 0x1b860e088968dbf 0xf92372c3270841) (w 0x24142cd46e785a6 0x225e1c6823a8dd7 0x1a42456c6350535 0x1a1c14d4691810a)) (q (w 0x22fe31a82a0916b 0x166c31f85330829 0x230e0bc85208c7f 0x23ee27d88c58a0a) (w 0x1a42496c08507a5 0x25bc2bd4691845e 0x24c62a8843504ee 0x5c4286863d0d51))) (q (q (w 0x17ac34c84ca82e3 0x1b6636c848692ab 0x3424b7c30f0849 0x107c554497d8082) (w 0x28ae04480d093af 0x342520c5bb01a1 0xbe42104a4380fe 0x23ee18788fa949f)) (q (w 0x18fa529c26d10b9 0xf9231fc4350142 0x1df40834a59801e 0x29a606e891494bb) (w 0x15dc538c1330995 0xad42054a7390ae 0x1aae2e386aa94f7 0x11ba53fc0e30535))))))) (q (q (q (q (q (q (w 0x1a9c2864a959512 0xb2426884ba8a1b 0x2a5e53e87868d4f 0x3e2353c48d0d4d) (w 0x18ec3444ac184ea 0x2b165448a3e9587 0x12345644a97952e 0x2b5e24684fa9597)) (q (w 0x15dc2be81ed0ab5 0x2a5c2178ad283db 0x2b4e16484c0952f 0x292256cc5670a91) (w 0x144619b85110a3a 0x15f409682070225 0xd7426382e70962 0x1dc43bd85f9055a))) (q (q (w 0x2b02089c8630d42 0x4cc26381e90c7a 0x154451e85770b32 0x10ec089865b0722) (w 0x1dec28385110f12 0x10a43bb87550ee2 0xdfc53a890510c6 0xf441ea8071074a)) (q (w 0x4b616188e511ee 0x7a618e831b0685 0xd1c1a180230b89 0x8cc560829c840f) (w 0xd64232852f033e 0x131c31e8643040e 0x28f42bb8133098a 0xe442d687890aa2)))) (q (q (q (w 0x4b40f481130cb6 0xf441ea83a500e2 0x18d447b88630ca6 0xb0c2d488e510fa) (w 0x1e1c3aa87710ef6 0x44e4a58775152e 0x3dc099855b10ad 0x1a6435f81ed0996)) (q (w 0x239443185f10c7a 0xf54038839081ef 0x2ac065412d87a2 0xe44103865e8267) (w 0x1c61e883d500e2 0x12343c08a4f09d1 0x2394431837f149a 0x1e143bb8a75138a))) (q (q (w 0x134443441ed857a 0x13a43c040938126 0x4b415e83390126 0x243c34486590912) (w 0x1dc43bd835d0c7a 0x81e3c285070efe 0x24c212832b0625 0x81c03882bd0156)) (q (w 0xcdc3aa87710f0a 0x18f2049c77f0eee 0x9d423780f906ba 0x166411b82330526) (w 0x1cd40498551147a 0x1e2421f843b086e 0x1dc43bd85070b5a 0x10a454b87870eaa))))) (q (q (q (q (w 0x23dc089894b0eea 0x29d448289c511ca 0x24e43e88d30ca6 0x1c61ae82bf00e1) (w 0xdfc103c0ab0845 0x23944318a7285cf 0x59c0ea8a5c8a23 0x14bc07c821d09a6)) (q (w 0x67c0978223132e 0x15642c9829d0536 0xb9c1e9807f0a22 0x1d543bd835908ca) (w 0x23dc2d486350852 0x10fc39a877f11ca 0x35401a81328a3b 0x2ac212413380fe))) (q (q (w 0xf4c099834505f2 0x11bc288858f03da 0x122409687350a3a 0x1a643448659087e) (w 0x17c431e890f01ee 0x234c3bf84290ef6 0x194c03887770f0a 0x1d5447288f710fa)) (q (w 0x10ec37140718ee2 0x1a64288407180e2 0x4cc1a340f78be2 0xd7415f846f07aa) (w 0x10ec2a8873501ee 0x1c42d68789087e 0x1ddc3c387710ef6 0x44c4a58775152e)))) (q (q (q (w 0x234c32988e511ee 0x1b8a038c09310fa 0x15ea038c071086e 0x1e0a049c57714e2) (w 0x1dc1c7407180e2 0x19a089c5390a6e 0x13ea033c3990d4e 0x2a52099c513061a)) (q (w 0x1dec2a880f706ba 0x129443e88d30ee2 0xabc15a8acc81ef 0x1e141cc80671492) (w 0x11843c3833701ee 0x2a5c3bb80710852 0xa72033c4370876 0x3e413a859902de))) (q (q (w 0x1d543bd84650466 0xd0c011830681ef 0x129c24281ed868e 0x191c32c80f70226) (w 0x131c31b863d121e 0x28f42a885770992 0x16a431a87710ef6 0x241447288630d6a)) (q (w 0x10ec43e865314ea 0xe6410340f7886e 0x81e21f87350852 0x1e1c03380f70efd) (w 0x1c410387850782 0x1b8c3c18a970eee 0x23c37340678f06 0xc8c18d84e880e3)))))) (q (q (q (q (q (w 0x1e1c53e806681ef 0xc1e1cc8aaa80cf 0x11aa033c0671589 0xe3e2cd831b919a) (w 0x129e14d88d508d5 0x19e3c38a7d00cd 0x144626182ed0979 0xf8a28ec26b14d1)) (q (w 0x7d40ee45f985a6 0xaea323c26304c2 0xabc53d465b8596 0x159c0eb85488cbf) (w 0x1a66315829e8acf 0x19e03385b50ef1 0xf42353c26d0b31 0x9942cd46bf8586))) (q (q (w 0x19e03387828dc7 0x86a189c3130849 0x9f452e46e783b2 0x2356111829a919b) (w 0x113622684490575 0x13ec28283331185 0x17b42fd81549187 0x17ee04585f882ab)) (q (w 0x13a2443c88708d9 0xbe429b89978b1e 0x2ac211842506fe 0x77a526c43f0e6a) (w 0x77e110821f03e6 0xaea527c0890252 0x57a534c4090806 0x146e27d85050a36)))) (q (q (q (w 0x1082538c08f0bf1 0x9b414d4a73873a 0x2a5613688d094f7 0x14da28bc30d0a2d) (w 0x225a54bc8e50d6a 0x9b448a4385870a 0x11ac46e8416912f 0x1afe1c386be9583)) (q (w 0x2ad42a44947928e 0x2b1613288ac956b 0x2b36199832b0841 0x97a197c32f0575) (w 0x75c2a54adb83b2 0x2a6c03345638ac6 0x2b7631c848a80cf 0x151a466c1f91199))) (q (q (w 0x17cc2df4adf8736 0x9c431f4ae18916 0x12407380ce8c7f 0x2b9616684ba95c7) (w 0x57a573c049019d 0x4ac470417982f2 0x6ac2f5860695d3 0x21b6167886c8c0f)) (q (w 0x221a496c3ef1259 0x11342124aeb86b2 0x2a2453e846a95db 0x29f63bc887d11a6) (w 0xc3c44a89d70849 0xdfc55683d093af 0x166a556c30f112a 0x21dc2354aef8aa2))))) (q (q (q (q (w 0x132408784ae90ef 0x78e0f181ce821f 0x27ea578c04f01a5 0x131426049fb8652) (w 0xf661ec834e95e7 0xd3a371c54f0dc5 0xda44d1434f8616 0x2a6e54d87869347)) (q (w 0xd5a430c8610d09 0x153c2a54af585f2 0x29f653e8a9a95ef 0x1b8e12f86e30a95) (w 0x11ba54dc1c10a91 0xb441ab4af987da 0x19ec47c8aac95f7 0x275c1ac877908de))) (q (q (w 0x19c3b98a7d0852 0x2ab42d8894a955b 0xdbc15d83930eea 0x1df44eb889506d2) (w 0x29f421787770852 0xda603387730ef2 0x15dc26282d10975 0x11bc1ac8abc912b)) (q (w 0x1dcc44a86cd11a6 0x1e1c3bc855100ce 0x1e241b484930b62 0x26ba1b4c7850f06) (w 0x54c27846cd8392 0x13c1b782c482a7 0x1df43c183930576 0x2ac21283090846)))) (q (q (q (w 0x1dcc214843f0e6a 0x1e24217877700ce 0x2932162c77914fa 0x121453a89c5130e) (w 0x2ac212830f0f02 0x1ddc214843f0e6a 0x1dcc3bc8a7d085e 0x82c1b4436f80ce)) (q (w 0x1e14162836f0efe 0x1ddc10387790f12 0x1de453e8789085e 0x82e0948ab8840f) (w 0x4a4162c2d10981 0xf4415e8aae86d3 0x2a7c237835905ce 0x1dd4440887d0cf6))) (q (q (w 0x1cd40338773040e 0x1e242178777087e 0x2a7453e84290ef2 0x19e3bc82070eea) (w 0x19a103c3b1073d 0xbd444c4067959e 0x2a7c35c42e78976 0x2256163835486df)) (q (w 0x19a4a5c38707a5 0xf42033c7791512 0x299c03349d7870e 0x29362a8856a80cf) (w 0x1ba2352c6530d49 0x10fc1c746e9887e 0x29f61968030871f 0x2262544c3ef0ee9))))))))) (q (q (q (q (q (q (q (q (w 0x49c2474a9d891a 0x1e42556c15d0336 0x1e5422b80d30116 0x2af606a80ce955f) (w 0x240457ec08b01a5 0x166c36e88d308d6 0x2abc3d1843f0aa2 0x9dc2da85b10f2a)) (q (w 0xf8a557c79f157a 0x1e441f38abd859e 0x11aa493c92708e2 0xb3c3c8890108ae) (w 0x10fc493835906aa 0x16b42d887950f4a 0x18cc469879f0b6a 0x2bfe0718714924f))) (q (q (w 0x16b439b843f0f49 0xd7c379879f01ce 0x994130878a9603 0x2c162d6879e9607) (w 0x10bc44b4b078f4a 0x1e942178914912f 0x1c52584c5ab14a2 0x16c4585c7a307fa)) (q (w 0xeac0f54b0d8f3e 0x2dc097816d0642 0x16b43d2416d8172 0xa7454a8b0283d7) (w 0xeae2d8879e8643 0x1e7a581c1470319 0x2c0c1904b0f8b6a 0x1e4a190c6350c0a)))) (q (q (q (w 0xbe4214842f084a 0x1954342834508da 0x1e5406680d50642 0x2c0e22f85a88643) (w 0x1e2c13b80a90e6d 0x2c0c31a8a95053a 0x1e5422f832115fe 0xd7c0d28287160e)) (q (w 0x1db43798b0f0f2a 0x13c02680410f1e 0x1e52190c0350016 0x37c38a4b03961e) (w 0x9ac34388d09623 0x2a8621f8aa09627 0x2c5613b843f1229 0x1c5258bcaff1111))) (q (q (w 0x1e8a58cc7a307e2 0x292c2d88b1b8472 0x11ac34286350f3e 0x1c5439b843f050e) (w 0xeac3d14b1d81ce 0xf8a590c3fd163f 0x27b6005800f13da 0xf9c1af8287162d)) (q (w 0x3c1f1878f0de6 0x2734005804f0082 0xc843c88b0f0f2a 0x27360ae82628643) (w 0x2c5e3d185ab0f49 0xc86190804d0ed9 0x15419080ed01a1 0xff43284b23961e))))) (q (q (q (q (w 0x16b42d887a50f46 0x235c54a4b258f3e 0x229c59248d7885e 0x2a43ca87930e2a) (w 0x35459180e90156 0x66a591c32101a2 0x6943b68b258022 0x1a1c2b04b27833e)) (q (w 0x1e3c11c845f1653 0x16cc45c87a50f46 0x2cae3c883210b5e 0xc742f885d50039) (w 0x11ac17083a7026a 0x15f42bd809b08de 0x218c2f088d307a6 0x18ac317863311f2))) (q (q (w 0x1e343d18239053e 0xfbc07184570f2e 0x299439b41358f22 0x1e943c98915087e) (w 0x4d42d58b0914a2 0x1e5422b80e307de 0x30c03f83211656 0x1c5404587910026)) (q (w 0x9dc3d245e18de6 0x4d421885ab122a 0x4d606b879107de 0x1e542d7893d0f49) (w 0x1e4c47780d7026a 0x1e2c05480af0e6e 0x1c54045807f0bc2 0x17861aa878e826b)))) (q (q (q (w 0xdae1ab836b0629 0x10d43ca85af0f49 0x6d43cf45f18862 0x4409a88730336) (w 0x11b209ac6f30642 0x1403248ef95fe 0x29462178b0680cb 0x67c0cd887310f9)) (q (w 0x234c0088aff8642 0x1941ac8a5111de 0x1e5419080c3033e 0x2c3c3ca8455161e) (w 0x11bc4698afe91df 0x1c5422b83ef01b2 0x1cdc04580110f22 0xd64477879314ca))) (q (q (w 0x67c587879500ca 0x1bcc19080c3026a 0x4d60a3819880cb 0x18d414d8239163d) (w 0x9ac453871501aa 0x34407387370f16 0x23be379832100ca 0x11b41fe843f162d)) (q (w 0x249c3c74aff88de 0x8e4235829b1602 0x2bfc1d587a307fa 0x35445d87950e2a) (w 0x1cdc3c5826b114e 0xc8403280d101ce 0x2bc47786850de6 0xb3c20f83568757)))))) (q (q (q (q (q (w 0x115c3c888ef9416 0x22ec3ca83ab1336 0xeae379832100ca 0xb3c1f183b11139) (w 0xff458e4b099416 0x16b42d887a50f46 0xc840cd876d0f3e 0x2c5e0cf871501aa)) (q (w 0x664556825b0a99 0x24c41bf876d0f42 0xff411c8669163a 0x16b42d887a50f46) (w 0x67c38a80d5013a 0x17c445d879508aa 0x39c05887370f26 0x1bcc190806501a2))) (q (q (w 0x1e521d5c79f0756 0xc8403288bb161a 0x9dc5834b0d8de6 0x18d458f82390542) (w 0x2c3458fc46b0d0a 0x39c39b87150be2 0x1bcc45d87950756 0xc8403280d101aa)) (q (w 0x2c04590851c8be3 0x234c57f89270f1e 0x229c13588d10c66 0x17c43c980af0f16) (w 0xeac07387370e2a 0x35437988bb0f2a 0xeae190806501a2 0x266c22b8b090f21)))) (q (q (q (w 0x19445d87950756 0x19619087990de6 0x14721d5c0c31646 0x2bc39b878b114e) (w 0x1940688b2714ca 0xbc07c451d8642 0x25c118823500f6 0x6c2ee805b0136)) (q (w 0xc0c11d85c30b72 0xbe41ab878f06be 0x19a420b83890702 0x178c336851d0f26) (w 0x11ac342867b0bb6 0x2743cb87570f1a 0x4c0328b2700fe 0x22c3c883ef08ae))) (q (q (w 0xc841d580d10e2a 0x2c1a017ca510037 0x1e4c5328737087e 0xc841d5801b005e) (w 0x6e0328b111606 0xbfc016850b0649 0xab42f783910866 0x17742ef86590b72)) (q (w 0xea4035855100f6 0xf4c2bd82dd03e2 0x218c00c809b0132 0x19f433f85e311f2) (w 0x11bc2b786850cf6 0x178200cc3ef08ae 0x8e400c835906be 0x16b42d887a50f46))))) (q (q (q (q (w 0x15407680b30f3e 0x1fc3cb87570f1a 0x1e4400980cf01aa 0x6c06987150116) (w 0x2c7a00cc4610642 0xd641aa878f1602 0x1c541f7801301aa 0x22c3c88457162e)) (q (w 0x39c39b80d30022 0x6c06780190de6 0x75c083402d8642 0x55c0d8837f0dc6) (w 0x1e2c0ce819b07a6 0x10fc54a876d0f42 0x1fc3cc8b1d155e 0x39c39b8011162e))) (q (q (w 0x1a1431a80190de6 0x19f4482867b11f2 0x1c541f7802d08de 0x1e4422b80cf01aa) (w 0xc8400d80d30116 0x28fa00ccb03160e 0x1cc0e7401b87fa 0xbe28f852e805b)) (q (w 0x16e1fe8239094d 0x1ae11982730535 0x25e0d081a30b7d 0x7c613689931529) (w 0xab622984510575 0xa6a16ec31f0a1d 0x3e217fc2670462 0x109a190c1a10346)))) (q (q (q (w 0x7d41314325815e 0x154429b43a984c2 0x10ce21886688757 0xeee1dd83b10a8d) (w 0x662228c0430335 0x5741304453836a 0x142e24683ba894f 0x24ca28ec03515e9)) (q (w 0x67228fc9d7070e 0x262c0ce45db802a 0x6d40cd45dd8336 0x17c608d84bc8bc3) (w 0x19f605480e9019d 0xe6a371c05306a9 0x23e44b649278762 0x11ac46e84109267))) (q (q (w 0xb0c35686be9317 0xe1c36186be8d5b 0x13f419583108d7f 0x1e6408346c38a0a) (w 0x2b5c24688c494a3 0x2abe00783e2918b 0x46c0cb4af581a2 0x2f40bf803095ff)) (q (w 0x161c1f140bb8176 0x4240ce40bd843e 0xaec1dc84229603 0x2c0e00883e28773) (w 0x205a583c52d102d 0x262429b4b0d8b62 0x2c46302818c9313 0xbac1dcca050771))))))) (q (q (q (q (q (q (w 0x27e258bc3e507c2 0x34c05785dd083e 0x25ec474830d0116 0x67c0a381f0963b) (w 0x27e44cf819b033a 0x27440885a70896 0x34406a80af0f5e 0x134474897b0116)) (q (w 0x9ac4c988d0963f 0x66c0ce819f028e 0x28da4c9c0d50b4e 0x28de06a85a7033e) (w 0x188430a89bd0419 0x28dc0cc8147134a 0x424091899b0392 0x2c7c1cc89991326))) (q (q (w 0x1ebc3a1808b01a2 0x169c04e80af0156 0x26f6026897b11d2 0x26be2d38229135d) (w 0x23a458e89bd15f9 0x7d414049bd809a 0xa060268afc83eb 0x264c0684b1d91d2)) (q (w 0x1ebc3a1808b13f2 0x2c7404e80af0156 0x20444de82bb0726 0x26f6026897b11d2) (w 0x7241068a370c25 0x424091899b120e 0x102417b8999002e 0x3441f283e30732)))) (q (q (q (w 0x1ebc3a1808b0596 0x169c04e80af0156 0x26f4026897b11d2 0x28dc09a89a48597) (w 0xb2c57e41358392 0xd52165c04d11d2 0x4240cd8013160e 0xa6c31586110422)) (q (w 0x1fc06a85a70452 0x1ebc05780d30e42 0x6217bc04d0596 0x2bc06982f70112) (w 0x2c2217bc7af009a 0x204417b88af0116 0x2c2217bc2cb009a 0xb2c026808b1022))) (q (q (w 0x67c11488f28c27 0x27a4044819b0032 0x97c03f81c10e42 0x184c45780af01a6) (w 0x1342d382f704ca 0xbde06a87af0596 0xf8a309c8f5053d 0x22c45748f3840e)) (q (w 0x1ebc06880cf015e 0xbde02682f7134b 0x109c21283b3065d 0x17724dec2e9065f) (w 0x4c0088a151362 0xb2c0268b078116 0x247258ec2f70492 0x7242428135079a))))) (q (q (q (q (w 0x7dc0ed43cd8b4e 0x206448ec54d0a8e 0x123c4fc87eb079a 0x2854187841f102a) (w 0x48c00a88130f2a 0x1d0c4c98109024e 0x34c068809d0156 0x924165804d163a)) (q (w 0x256c1aa43cd85ee 0xd5258eca1512b7 0x282c50a885590aa 0xddc40b4b1f859e) (w 0x1344088b1e9643 0xf361e688af0596 0x9ac11488f50535 0x2c1c1e648f58b4e))) (q (q (w 0x13416582f70492 0xbde04580d08597 0x2c8e02683cd91d2 0xe642a381f70a99) (w 0x7dc0ed854c83ef 0x8a438d4b278732 0x7243108615041a 0x27e41cc8999026a)) (q (w 0x2c8c2d389930212 0x1cf405787a9013a 0x1f4c04580d30156 0x11644bd804d08ae) (w 0x24844a841358596 0x48c4c94951933a 0x2ac06287a90e7a 0xb2c22c809d015e)))) (q (q (q (w 0x4d44cd8b2312f6 0x2c8c02688bc9647 0x11643e981351336 0x87a09ac2cb08ae) (w 0x14b43fa4b23824a 0x4c00883550336 0xb2c22b80d30116 0x1fda595c13500a6)) (q (w 0x4040ed854d137e 0x1fcc3c8814702c6 0x7242a687f6937f 0x26fc0cc8a370382) (w 0xbe4187841f091e 0x49c3c88a150fe2 0x1cfc4c98123002a 0x27416584571232))) (q (q (w 0x2bc58380d10156 0x264e09a80531656 0xb3c505841f1429 0x2cac0578b071326) (w 0x2c7a4c9c13500a6 0x184a4dfc0530116 0x26fc3f446138452 0x115409a89931002)) (q (w 0x34209ac2cb08ae 0xb2e457808b13a2 0x23d24c9c0e30e3d 0x36c46848f581ae) (w 0xec41f149d184d6 0x1bfa51bc2cf1416 0x2c1e0d2881706ee 0x1a7c0c6851d09e1)))))) (q (q (q (q (q (w 0x37c14f862b10e2 0x130c2418b210dfe 0x4d43bc8b070b4e 0xc3c0278afa8a3b) (w 0x2054168851c95f7 0x1c8411482cb15f6 0x1de408481111026 0x13c067451d826a)) (q (w 0x2c860278a2a963f 0x2bc197834d1349 0x2bec40a814f0f5e 0x2044165851d148e) (w 0x1e5408888130212 0xcbe09a87791642 0xcbc1a6c04f12a5 0x4d43bc81111026))) (q (q (w 0x2902197cb210f2a 0x23d4390451d809e 0x1d0c02780d100fe 0xb2c05780ab0f5e) (w 0x2c7c1978b210f2a 0xc840a685c2865f 0x18d42e8829904a6 0x173434b81c70386)) (q (w 0x173608885a70966 0x7040e482211335 0x18ac30e82510d2f 0x6941cc89d11332) (w 0x3c13586ff07ca 0x1ebc3a18041001a 0x27405780ab0192 0x23a409a87790b4e)))) (q (q (q (w 0x23d404580cc91eb 0xb2c19788e9079a 0xf364c6824e865f 0x23d62d38a210319) (w 0x5e6282817909f5 0x124426085230fc1 0x53c51785010a0a 0x116409a8773028e)) (q (w 0x13ec0d288f489f7 0xe644cc81df0032 0x3c37c83e5083e 0x3243d48041001a) (w 0xd4165809d015e 0x4d43b984570fa6 0x2c066832f08b2 0x148e16684c289f7))) (q (q (w 0x275227dc04f09f5 0x120c15e82d30b9a 0x26641cc8b2707ca 0x1736135899b1376) (w 0x265247ac4fb01a1 0x2bc48c814f04d6 0x33c4c6c5a7013a 0x1fcc06c81350eea)) (q (w 0x23a41658357061e 0x265627d832f08ae 0xf3e1978457079d 0xf3c4ca8a650e7d) (w 0x13ec16580130e3a 0xd4a165c32f08ae 0x1e421e7c357137a 0xcbc22b80890596))))) (q (q (q (q (w 0xb2e47a808b11ea 0x87c0e0822312ed 0x1494280432f8442 0x1496086897e89f7) (w 0xb2c06188f11611 0x34c16580c311de 0x23c64c3853a91df 0x83247ac6050315)) (q (w 0x2b9441049958392 0x295a4d2c49d093e 0x215616689ef10aa 0x25fa2fec5fd0315) (w 0x13024bfc2a9092a 0x22c47749bd859a 0x1f6c22c881091df 0xbd417683e28fb7))) (q (q (w 0x16c449085cc93df 0xb2c06a8201102e 0x1f1c04e81351462 0x2bc3d78761101e) (w 0x25ec06980ab0e86 0x27143474a2191de 0xd0419f84b309e2 0xe644cc833d090a)) (q (w 0x28c44bd810913f2 0x354197433d826a 0x4d40bc432f8596 0x4a44fc83990922) (w 0xcfe4bd87af065e 0xcfc517814f0679 0x4a44fc89d5083e 0x1d0c510899b065e)))) (q (q (q (w 0x4d451887af0fae 0x34c05580af013a 0x1f8219ec8ef12f6 0x18c37c433f88b2) (w 0x67c02b802b06b2 0x62c0c880b908e2 0x189447385e711a6 0x10fc138828b0c46)) (q (w 0x28bc0a785ad133e 0xf9c248833f02f2 0x27e4581841f0732 0x4240038129002a) (w 0xb2c06a85a7065e 0x1ea404e81351462 0xcf422c873d015e 0x23bc4bd80d30156))) (q (q (w 0x7e02e801e8057 0xb2c06a82290b99 0x266c09a8a3112f6 0x1ea439e802b0e36) (w 0x11643ec87c10eb6 0x27405780ab067a 0x22c477897b01a6 0x15e19f88168057)) (q (w 0x87c1f085871339 0x14e4084837f0aa2 0x239c35a81910a7a 0x169c12786230c42) (w 0xb2c01580c7006a 0x9b409a8a31029e 0x174006869680bb 0x1214165802b018e)))))))) (q (q (q (q (q (q (q (w 0x7241e6405d93aa 0x9b402e899b134e 0xac01a85a7029e 0x1764ea81351462) (w 0x261c27889590a79 0x12144d385ff138a 0x2e40a386468173 0xac06280351336)) (q (w 0x266409a8a310596 0x16c402b40b992f6 0x3446a821e8517 0x3542d3826104ca) (w 0x1744e780b9018a 0x14f435d8635133e 0xb2c0638a5906fe 0x26644ea84850056))) (q (q (w 0x3542d3829a865f 0x267219ec2230596 0xcf42c8857b017a 0x87c1f1822307ce) (w 0x6442758109001e 0x1a8c362832f028e 0x1adc4ae86350c0a 0x169c05c853d0d76)) (q (w 0xdfc09a8a31006a 0xac16580c714b2 0x1744e789d5090a 0x1a0a05cc99f1332) (w 0x1744e780b90382 0xac06281351332 0x176270899f0596 0x16c418688c30849)))) (q (q (q (w 0x1804431895114d2 0x266c1f380b9934e 0x34007822107c6 0xd40e08263028e) (w 0x1f6c09a8a31018a 0x267c248899913aa 0x29641cc805d145e 0x25ec01582cb018e)) (q (w 0x218c1458950865f 0x8844cd89a70c02 0x275409a8a31006a 0x51c1cc899f1332) (w 0x3c1f183e7001a 0xac063897b14b2 0x2e44cd428b8596 0x4d451880c5006a))) (q (q (w 0x12444cc89d50fb6 0xe6402e8a2f133e 0xac16580c714b2 0x267205cc3e712f6) (w 0x88c083823f141e 0xa2c05c821f03a6 0x3400783e307ce 0xdfc3ed814702b6)) (q (w 0x174517899f1332 0xb2c0638a590732 0x2e6197897b0056 0x257436a89ab0b31) (w 0x26641bf85510a76 0x994197899f0922 0x17451780b904c2 0x25ec0638a590732))))) (q (q (q (q (w 0xa2e165802b018a 0xc3421283330a05 0x13f40c08520865f 0xa2c4ce85b1065e) (w 0x124406280b904c2 0x29641cc805d145e 0x25ec01582cb018e 0xcbc5348aae8173)) (q (w 0xe64248805d145e 0x25ec52c87db018a 0x176165802b018e 0x4440e4892112d5) (w 0xa2e09a8a310b4e 0xa2a197c00d03bd 0x642145c99d0aa2 0xa2c02e8147079a))) (q (q (w 0xcbc4cd81110392 0x267c05c89cf04da 0x4d451880350b4e 0xe644cc837f13aa) (w 0xac16580c714b2 0x16b402b405d92f6 0x3c261405d80ba 0xb241dc40b9801a)) (q (w 0x15da145c3e507c2 0xf9c24184c51312 0x3c2fc80b90982 0xe644cc8551001a) (w 0x31c062828b06fe 0x1742d6899f0fb6 0xac4bd85b1133a 0xa7202bc0570596)))) (q (q (q (w 0x15a02ec1a504da 0x23aa015c02b009e 0x109202bc02b026a 0x130a063c0ab089e) (w 0x26c41e7428b8026 0x2bc3f7833391d2 0xd5a19ec02b115e 0xccc457433f8026)) (q (w 0x22406943338056 0xf36044821e8683 0x130a238c3b30739 0x1a0413145038926) (w 0x115c40b45cd815e 0x204a2ffc02b0fea 0x130430986018222 0x4c1aa8529160e))) (q (q (w 0xb2c06a85a70022 0xac47485ff00ae 0x1e54069872100fe 0x13c069808908ae) (w 0xd4a310c02b11d2 0x23a42ff89b109f6 0xf2c4c644fb8056 0x1d0c02b82cb01aa)) (q (w 0x189601588af0156 0xd4c0a38b0703e1 0x189440a89b109f6 0x27406280af1232) (w 0x115c40e881b0c42 0x15c16580d50b4e 0x23a42d888af0b5a 0x1bea310c5ff0056)))))) (q (q (q (q (q (w 0x51c1bb81f1034a 0x169c4d884fb06a6 0x18843fd805701aa 0x27447485ff0b5a) (w 0x2bc48c82cb018a 0x263227dc02b115e 0x1cfc27d87f3131e 0x15c16580d50156)) (q (w 0x16c431087f9115e 0x34a27dc5ff0056 0x189602483770b76 0x16e408581c30b7d) (w 0xd0403985090f22 0xbe40c5824f09da 0xf3c438861d0d3e 0x7c401a80370c56))) (q (q (w 0x1bec0d286b300ba 0x169c136814f0c4a 0x1f0c3ae87ef01aa 0xde2d687fb0fda) (w 0x83c0e085cd04bd 0x23f414f862b0c22 0x34c1a0807f0f22 0x6942d3804f01aa)) (q (w 0x174027833c80bb 0x1bec2d88057026a 0x22bc2ff84fb0c4a 0xac31082cb11d2) (w 0x1fcc027833280bb 0xb2c02e8919006e 0x17fc02b88af11d2 0x13ec01586210fde)))) (q (q (q (w 0xde16389c68057 0x93a02bc4cf0979 0x17614481c304de 0x4d601585b51459) (w 0x90a0f8c5af0055 0x16cc01542898b66 0xcce2da802a8597 0x67419ec25b0441)) (q (w 0x27c03c80b6899f 0x27e242853880f3 0xcae27e832b0a09 0x1e5227dc2c3068d) (w 0x9dc3a145098c02 0x17fe18689f08b9b 0x332300c9d300cd 0x10fc23546218152))) (q (q (w 0x145628a84fc8c4b 0x9b4340c9c90b51 0x1ace3d981068d2f 0x3423adc0af04c5) (w 0x234c35c47d9809a 0x66400681968fb7 0x152435783be915f 0x2356026819a877f)) (q (w 0x21dc2bd48e9835e 0x23ae24684c290ef 0x972477c48d0979 0x4e40cb491983f2) (w 0xaf42614921827a 0x25661d9839a92a3 0x25ae0ce81590bb9 0x9824bdc51909f9))))) (q (q (q (q (w 0x24624c4c1571382 0x4e40ca491983e6 0xd7c3f04195827a 0x10bc2188752931b) (w 0x266e2638adc9333 0x91a4cec3990161 0x10ca4cfc0ed080e 0xff438749a787fa)) (q (w 0xff438f49ab8ea2 0x269c38949b19016 0x269e3c387770e6a 0x19824e3c5b50f71) (w 0x1eba330c5a706be 0x7cc11049c9938e 0x273e45982470246 0x4f409c88d51165))) (q (q (w 0x273e04689cf13a7 0x151a4eac2830d65 0x27524f8c3e10b02 0x22cc091804d12d6) (w 0x273e4e989cf047a 0x274e3d784310e71 0x27562e3868b0911 0x23ca4e7c9cf114d)) (q (w 0x192510c9f9002a 0x13404580d3050a 0x28b609184ce80cb 0x13404580d300ca) (w 0x1340694065939e 0x28c60918220945f 0x19402a80ed0512 0x273c140825b0186)))) (q (q (q (w 0xa26142801880cb 0x194520c0a90501 0x13417b4065939e 0x2464120406580ca) (w 0x273c032804d032a 0x295e091819c8483 0x1960328241009a 0x1e4a120c42f0cd1)) (q (w 0xa1c52e4add850a 0x1de453c866894bb 0xf9c20382870eee 0x3441bf83e301aa) (w 0x2bc00689f9002a 0x98c12e8247013a 0x273c09c82151232 0x29e60328873011a))) (q (q (w 0x296a557c3b1155d 0x3a42d9824701f6 0x296e439822103e6 0x11bc3edc7db0a75) (w 0x1dcc3bc855106be 0x1e1c37887890f0a 0x3c1f183e7050e 0x9fc52e823f009e)) (q (w 0xdfc52d80ed04f6 0x7cc0e08a1f0b4e 0x34c02080cd01aa 0x273c046822104b2) (w 0x34c52c806510e6 0x23411089cf04b2 0x299a52dc06510e6 0xd1a58fc065050e))))))) (q (q (q (q (q (q (w 0x41ae85d9007a 0x19b420b8303070a 0xe34235867b1252 0x1cd43bc84330862) (w 0x1d543bb87850ee6 0xa1c2d3877b0ee2 0xf9450583e7057a 0x14143c0403d87c2)) (q (w 0x19c435a853d090a 0x1cd43bc8431082a 0xa1c3bf87770f0a 0x28dc52a8a710922) (w 0xac415c82b50762 0x15401e837f073e 0x27405780a901da 0x169c06888bd01aa))) (q (q (w 0x8840e089cf143e 0x194439808d14f2 0x234557403d963e 0x17660578260871b) (w 0x176452c838d073d 0x29e450f8a5b007a 0x194439808d139e 0x96c4fc8220807b)) (q (w 0x2341f2800f117a 0x5dc22680c0871b 0x29744cf84090206 0x257429d4409848e) (w 0x11ac2a887da8a77 0x21bc3c287890f0e 0x304214844f050e 0x3a420582af0062)))) (q (q (q (w 0x5841f380d50b4e 0x3b42ff8a088063 0x3fc11f81610062 0x7cc03e840901f6) (w 0x88452d839f0382 0xf8c00683b1143e 0x3340698041001e 0xf41c6837f011a)) (q (w 0xc64e7806510e6 0x11f414389a710dd 0x354123810102c2 0x29740ad848e8813) (w 0xe7c204823d156a 0x341f180d10762 0x8840948139002a 0x27405780a904b6))) (q (q (w 0xf41c6837f0062 0x1944e78873011a 0x22c00780d28063 0x1d0421f880c807b) (w 0x27643f140659332 0x1c342a88708871b 0x102643a894a8763 0x1992227c4850f35)) (q (w 0x97217dc30305f6 0x574361470984f2 0x1f6e1428a508d87 0x342437c2850e6d) (w 0x153c36d48758022 0x267e49081068db7 0x25324d3c2850f49 0x49c0cd494d80ca))))) (q (q (q (q (w 0x11424ecc0b9139f 0xdec15d4a558232 0x2c592437986f2 0x296e0ac851486f7) (w 0x248607d81631241 0x193e1e8864f0685 0x2ba253cc0350331 0xc0420b4aaf8632)) (q (w 0x2ba60568422956b 0x225e230802b112d 0x16240a182f509bd 0x2c7e0a784ea8b13) (w 0x2c9617a82eb10d1 0x1592595c4d50979 0xfc43484b2d8212 0x2cbe2c2821e8d23))) (q (q (w 0x156a305c60b0b7d 0xc3c1a94b318d82 0x38c11486d69667 0x12144488a90966b) (w 0x1ef41f887169123 0x2ce617884de966f 0x1340448123002d 0x22a61f688a89677)) (q (w 0x22a439783ef1035 0x224e44987ea967b 0x1f4a59fcb3d0ff2 0x14f25a0c71b07de) (w 0xdbe1c3894b06de 0x2d0e09f813b0335 0x1e422b7c2c30add 0x108c4a64b45850a)))) (q (q (q (w 0xa4c3754b478852 0x10bc3288a7510ae 0x2d261e081348dd7 0x224a493c3db124d) (w 0x116c4a548939152 0x252e0478a309153 0x25fa17fc28305fd 0x2514564497f81ea)) (q (w 0x251e22e89469463 0x2962564c0dd1629 0x117435f4b158016 0x235e22a88d68d7f) (w 0x294a358c2870d61 0xa143094a538506 0x1a5e14186968c27 0x19e2292c0ef0a49))) (q (q (w 0x117c3274679892e 0x2cd61428b348c9f 0x275a496c4571259 0x117432e49d788b6) (w 0x16e071805a8cbb 0x1ab228fc45b0a3d 0x14c58e46ad88be 0xd7c01c8346963b)) (q (w 0xc525a5c4570586 0x12dc2a4441d883a 0x48c0ef4b4d8d5e 0x10ce1c38432969f) (w 0x29b25a8c4290845 0xf3a536c869091a 0x169c37443cf861e 0x1f9c1af870c8dd3)))))) (q (q (q (w 0x1bbc1af873c96a7 0x1f9c161883c96ab 0x2d66005821e96af 0x137a1c7c5a7071d) (w 0x13f25adc4bd0a22 0x48c1e6415f82be 0x2b062188ac096bb 0x16ea5afc0471175)) (q (w 0xcac2904b6180a2 0x20bc0834b6389fa 0x1ff445487ea96cb 0x15443fd4b679032) (w 0xc042784b698fee 0x15be1af856e96d7 0x872560c5a71581 0x5744574b6d8062))) (q (q (w 0x66c1de835496df 0x2dc60ec83be877b 0x20ca5b9c3870a6d 0x2dd6417882b0aa2) (w 0x41a5bbc49d020d 0x15444224b7983a6 0xed40ff4b7b9092 0x15443d141ff876e)) (w 0x76b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652362),(12,1490998),(13,36573585135081778856591385),(15,941362284558819465),(21,1835103),(22,282280554095039643588122443803),(23,623994626214584615929455706284),(24,14429921343),(27,132505044328590),(30,14430036122),(43,1121528813870399654),(45,36573585135081778856820761),(46,11585118260682304167978),(50,1135026963334570077),(51,95663820357678),(53,11806479223652149010464),(56,127008023134391),(60,703177750965524787600633831443),(73,113652309244507546731610184),(75,14315123789751940145186),(79,13651113095330943262770),(90,36574286084318489246695449),(92,15503999119),(93,66498447071048940483936400),(94,9187446931491174793366),(99,139102919409821),(123,1630361895557636173),(124,14905419600110310195234),(135,13208413748962376736809),(137,916177787583101432530488442964),(138,1324114368627277863),(144,13356171447),(150,6937420966373282454330931436748870),(153,1085496717980950733),(154,14631485535),(169,13355924648406880313355),(170,2150183021712667094620374800023562),(175,8707921672960638042284),(182,212523165492200682788326650029407069528578917757329434),(184,269902968788159846498022473789),(188,1058470170803519662),(202,833262149740863630),(221,131953275027600),(222,123709890445454),(230,11289668611578937106450),(231,282280554095039643588122443794),(232,11289920815357093109778),(239,1089973376687325334),(241,282280554205729115229634494482),(244,12322848430735546228806),(245,132503365976118),(246,6775141880085588885621298107613254),(248,2072671),(250,1135011021960085660),(251,1094498968963571893),(255,7859263338288086687922),(259,133055538471123),(261,127008761307319),(268,828762947891413043),(285,247615514018881117783834509330),(288,37782510941183411468107802),(289,16644513974),(290,11806195461140489961489),(298,1135041812513849524),(299,3468267141473241481242),(320,14429839514),(324,1491007),(325,127008760971415),(327,3468402267056396288026),(342,1026944424931295389),(354,127558852665510),(357,2039903),(366,1639378441399312428),(371,74962256293719262833090758),(377,7711671379547378729110),(379,14429716622),(381,247615514129579598823826194466),(383,1441184319908610073),(387,133605361385687),(393,8634067138824441004186),(397,14056855885013754511392),(400,14905419600110645796898),(402,120410617757883),(405,129207784546474),(407,1089973376687194255),(409,1974367),(410,8154384215269987958920),(414,6899906536318566621334),(415,113813010702478),(416,12282183822),(421,7969961829225159319755),(422,15503851727),(423,1058460275534569670),(436,127558852665527),(437,70730204169238078947467406),(439,284755831186615783449415794710),(440,1139545412208287850),(444,1026944424327389329),(445,11812593815),(450,284756435538809092576119423010),(454,9298248997517256466510),(455,309520072249178594676352221213),(456,12470512453668838203410),(465,8670983144970466771151),(468,102816485294234),(469,13651153631026661310546),(472,9298248963432396005392),(474,9150404784419448447030),(476,8412701705241055789210),(477,133605831155925),(478,74961997935707891241967758),(479,9298276039463032791218),(481,309521584070567438007828676663),(485,123153423269945),(486,12349530278),(487,8670996655768945770638),(492,8006855317922267128010),(516,2332717293200714834256562932154390),(526,1053963822531436699),(537,284755528844466903997535723546),(547,13355925646),(549,9335079442422691348680),(550,1026942225773822109),(551,8486321992267675230262),(552,96768768655505),(553,1085463728873414798),(568,133055739773139),(579,194620672491619),(580,194621209362531),(581,194621209395299),(583,15705358563),(584,16242229475),(585,16242262243),(595,1058449279075868826),(603,1135043461982617780),(604,133056142303399),(613,1621353597059530792),(614,1621361843598065704),(615,56524034363536096271450254),(619,1117024664621465800),(620,1117024664621465768),(621,1080992019110232232),(622,1117020816129196200),(623,1117024664621220008),(637,100949106390486919353589774),(641,1089999768187879590),(644,8486511180284925698087),(645,1094503917571219669),(646,1783485382936592428),(647,1639378441399271468),(648,127008761258150),(650,1085496717980573866),(651,1139539913509396685),(653,8670987640872774353070),(654,13960339616),(655,34760011924706101771681818),(656,1135039063399170220),(657,1040455773166624934),(658,2089335797133173826439968242941962),(669,1860050425496617010),(671,1080983767806124125),(673,136355885244595),(685,13724936101522781667380),(686,13724936103172250435636),(688,1441220604195176496),(689,1121529911972421813),(690,1396182408629731366),(691,1139544311555645621),(692,3468267142023601340442),(693,36574286084318489246892064),(694,106393515870362343802937424),(695,255044967790932804960025493521),(708,131957033476281),(720,1058448728514674830),(724,28991799358),(732,1751936541212688394),(733,114363102060686),(734,1769950939722170378),(735,14315123789751604543522),(736,2312442300355490579888528234397714),(737,1823994135250616330),(738,1842008533760098314),(739,15089887040847405711394),(740,123709621977230),(741,1094495120404332698),(742,1008892086827352125),(743,23287545918),(744,3547451),(745,34760417784597621097512998),(748,120409141239978),(749,109413152407694),(750,1053944579131490446),(752,1085463728604979342),(753,3547417),(755,3514653),(756,3547421),(757,14499591230488700059682),(758,14647165183078376472610),(759,14794739135668052885538),(760,1044962122311000233),(761,3187043),(762,133606032556210),(763,3186983),(764,127008090284182),(765,15503917271),(766,11843088944889862635558),(767,1058469622188712090),(768,767575416430541658444316205106),(769,20334755902),(770,3547439),(771,247603725700719154157431570448),(773,11326751249810657181730),(775,1382641371768307722),(776,3383607),(777,2029358041783033077782),(778,3449143),(781,3547447),(782,3383611),(783,8670992145571644792974),(784,102815075901590),(786,106390084249006641569333277),(787,13872496542762679066649),(788,1040451374918820039),(792,28714054462873773724016654),(794,3547457),(795,14647165200672710262850),(796,13097638698481107927106),(797,3318099),(798,14942313105852063088706),(799,63145348290970495287153816260730904605),(800,29319698112943136233275424),(801,15052993570294320398402),(802,100617260548239),(803,1089973926376063130),(805,11806195462790361382941),(806,1040450275608510671),(807,26599578134329822517215302),(808,4612122917624927993888),(809,3514703),(812,3187027),(813,1026938926769209543),(814,3948017612972844769342),(815,136354476007629),(816,240186966904296145429062623246),(818,247615514129579597174357114890),(820,29319845736440270149648410),(822,3383643),(823,3514715),(826,133602676686911),(828,2454431560583041301546289728946210),(830,123707608768654),(832,3468267142023601340458),(833,1053945129088696474),(835,21542715454),(838,3383655),(840,36574286111353832382849049),(841,94904919870141509616984090),(842,120410483581133),(843,563001634427650090),(844,1855517135095595040),(847,3383659),(848,3449191),(849,3481963),(850,2974031),(851,1711436585663037499),(853,13466573562360965169186),(854,284757342233196325944452268046),(855,133605831123122),(856,2213825487468602064910),(857,837768498281513018),(858,3449203),(863,284757342233196325944452268058),(865,8670987648019868377263),(867,8634058125577939419334),(868,103366643826845),(869,123617277192007761833295906),(870,284744949599716521992184397846),(872,13355974798),(873,16617114724944771795730637837180223498),(875,423372453591777312),(876,32040297801471359153487882),(877,133602609111123),(879,87971266150423),(880,100615380738099),(881,114363102445743),(882,990912328639324365),(883,1094477526137757862),(884,309517654397539365418002808861),(885,309521584107469937204940963902),(900,1139513522210095274),(941,120409074057386),(1004,11745362070),(1005,819754099772031039),(1064,1094495120471548102),(1065,16107118649),(1066,8523422700980246069390),(1067,4464634535077439062072),(1068,113813011112078),(1069,1117019166458298457),(1070,423372453860212768),(1071,136355549806681),(1072,1589804757080735776),(1073,3449209),(1074,120409141239986),(1075,1117015867454554321),(1076,1094503917638443206),(1077,118761685827727),(1078,118761685909711),(1079,100066027626524),(1080,3383599),(1081,12215238719),(1082,11208491150),(1083,299616551934922590019721297952),(1084,299616551934922587820161171488),(1085,14497276102),(1086,28723363902),(1087,27716730939),(1088,27716730942),(1089,131951864815675),(1090,13651153631026661179442),(1091,3579091739247529934880),(1092,3579091737048506679328),(1093,1058459724436398255),(1094,114363101986887),(1095,3481959),(1096,34760565381074805980643366),(1097,123159664599129),(1098,114363102470286),(1099,309514329630174495753434955808),(1100,74962256293719262832951494),(1101,1094495670428688586),(1102,8412692695292820635790),(1103,16980066362),(1104,1360113478899384334),(1105,1026937277300465809),(1106,91277699689437103546294314),(1107,12483739711),(1108,12618090910408166268950),(1109,1094478076094898346),(1110,1950092727538876448),(1111,11812593834),(1112,1040440377856114857),(1113,12483674175),(1114,423372453860278304),(1115,127558852591791),(1116,1013423728900579470),(1117,123705125642382),(1118,118209782169742),(1119,1950091627758747680),(1120,1094498968695120022),(1121,9298240006267967611082),(1122,76171292834334579537576138),(1123,2629947),(1124,1044962122311065775),(1125,132506184548448),(1126,76471531802160004332847150),(1127,113811198836890),(1128,1441184870067208224),(1129,3514721),(1130,11812593830),(1131,37782510941179011878223904),(1132,3481935),(1133,1715905546915610656),(1134,2892123),(1135,3416379),(1136,2028448957264014187371642338213922),(1137,8412728729038447321295),(1138,28186492990),(1139,3481903),(1140,132502896615590),(1141,1094503917571063974),(1142,1026944424327389391),(1143,1094503917638443174),(1144,1878064824006098994),(1145,8929206034605851328662),(1146,15975159617400802197542),(1147,3449175),(1148,3383639),(1149,76171182131347190535807180),(1150,1117010367546572857),(1151,1040432131183337622),(1152,9150593984536427307062),(1153,2892119),(1154,3416445),(1155,1117015859333111863),(1156,1117015865104793657),(1157,113811266068650),(1158,963869287847886934),(1159,14315123807345938333762),(1160,1135006073687965820),(1161,16309330098),(1162,240188780772721977534689181728),(1163,120409073827982),(1164,102816753819818),(1165,113811198787734),(1166,1094498968359354550),(1167,1139547611231699122),(1168,1053944579802652841),(1169,1094504467595583658),(1170,18740564029514220541575182),(1171,119861331779735),(1172,3383631),(1173,2892111),(1174,12618009843415447429145),(1175,3416411),(1176,37783396492986990253768733),(1177,1544801199621603384),(1178,1135030815182258254),(1179,1085494517078286505),(1180,1040432130981970062),(1181,138548934582331),(1182,4612109390880442679325),(1183,1035930179346415677),(1184,1135002774078464046),(1185,8634085096041432768608),(1186,16309330130),(1187,34760417753075723381891134),(1188,72543814295617704243101838),(1189,118209782366383),(1190,1135030266030686301),(1191,1080987070167130256),(1192,127008760971335),(1193,127007553347726),(1194,259998239548003133278107533346),(1195,120410080493651),(1196,121510666354899),(1197,8634058125027915120782),(1198,3383667),(1199,1053962723422486682),(1200,37783211921947516931080224),(1201,37783211921947516662448157),(1202,8486484158686758821927),(1203,255044362147287244147764895758),(1204,8412701704141611303112),(1205,837765749569536142),(1206,1855549573910167608),(1207,1058466873409659034),(1208,102816753819802),(1209,120409073909902),(1210,18740564079055466381180954),(1211,28714165183877209697525786),(1212,117654254436385),(1213,1139539913509019818),(1214,10738647185),(1215,3652689537967054798858),(1216,1693481561117065272),(1217,837748151007264784),(1218,13208332681418425950255),(1219,3416435),(1220,842269349196808334),(1221,240188780772735502628699062304),(1222,1080977166776803345),(1223,117655865049145),(1224,16643465271),(1225,119853277724705),(1226,93695994050526330485137446),(1227,109412398888122354550677578),(1228,1134992874514653275),(1229,20106885893416695299843607646205214786),(1230,8966086009753686999195),(1231,8412548562510411038890),(1232,120960977617083),(1233,1085492868750647503),(1234,125908511481958),(1235,138550679928895),(1236,13892845718),(1237,1116978476005138460),(1238,1058466322848465038),(1239,28714202072861757489225750),(1240,1117012560865607769),(1241,11806461176817576706080),(1242,1589837195895308344),(1243,1058448728581857422),(1244,1008909131673985168),(1245,284754923200821343185275166746),(1246,1044962121573064870),(1247,125358755668143),(1248,103915594293390),(1249,96218677321870),(1250,3416427),(1251,15101018170),(1252,12483035194),(1253,1008920126790271119),(1254,1058448728716075162),(1255,127005405601934),(1256,1441184319573041169),(1257,8264979100320718872634),(1258,282281160255261575416230772770),(1259,12618090910408166268998),(1260,127008761053359),(1261,1058466323049865370),(1262,131951059410991),(1263,131953073455153),(1264,11437733460926311882774),(1265,13893189830),(1266,1013423728900710542),(1267,11208441998),(1268,13892903066),(1269,114363102445735),(1270,123709487792271),(1271,128107534688406),(1272,75264598406562216347639958),(1273,1026944424931451080),(1274,1058469622188753101),(1275,118211594215574),(1276,14430126247),(1277,1026942225639629000),(1278,114363102478511),(1279,114363102478503),(1280,118761685573782),(1281,118211594494102),(1282,120410617782426),(1283,1080963428250878096),(1284,1026944424662982860),(1285,118211594543254),(1286,136351858458797),(1287,37783396492985340583673906),(1288,13872496542762007986201),(1289,113643639274792352479641625),(1290,113813011087535),(1291,125908712800351),(1292,2028404386284037923462673126932490),(1293,1117012568180719711),(1294,119860592631832),(1295,1094477526070509718),(1296,1089990971020861590),(1297,1094477526070542490),(1298,963883579619401744),(1299,963883581632667694),(1300,131955758317663),(1301,12282232974),(1302,6899906538516851638414),(1303,11745312918),(1304,9298276039463033012434),(1305,1094495120471548054),(1306,1094498968963555482),(1307,118211795869846),(1308,1080957378722119729),(1309,1094498968359362743),(1310,37783396492988639521259576),(1311,3579091739248066805792),(1312,118210050777245),(1313,10738581527),(1314,4612122917624525439038),(1315,127007620407462),(1316,8634067138824709456076),(1317,11806479191216153165853),(1318,309521584070535899066608844832),(1319,133056410632375),(1320,819754099772031030),(1321,563001634427633696),(1322,96768768680081),(1323,100617059385486),(1324,118211594076303),(1325,1085496717980590253),(1326,810743601982406719),(1327,114363102445713),(1328,1099011914909311159),(1329,113812004118673),(1330,120407261945998),(1331,15100919854),(1332,1121521666105204940),(1333,15975159621249294188566),(1334,133606435258599),(1335,106389051217824415813804064),(1336,127008090284215),(1337,8929215044004330766538),(1338,27918057534),(1339,37782510954694209008042013),(1340,96768768688143),(1341,11806479191216354689056),(1342,111611974123661),(1343,11806353090426855424025),(1344,25569247294),(1345,4612208495364099768382),(1346,1026921332435419303),(1347,101167352135847),(1348,7895990143215137570841),(1349,12349530290),(1350,15571149026),(1351,11677728814),(1352,28454928446),(1353,3579091739248066805785),(1354,1441220604195110944),(1355,4280162592940142247998),(1356,10335993889),(1357,134156727894067),(1358,614091710584585833374241325254),(1359,3514711),(1360,309514329740854960195490807837),(1361,3468267139824309649430),(1362,36573474423075646063656985),(1363,10067492897),(1364,13960339658),(1365,14497276114),(1366,8375664079363223412878),(1367,136126905305392017666793401822978867781666),(1368,824256049930616982),(1369,109413689344166),(1370,104576031423286146071388186),(1371,1044962122311065769),(1372,127008761307302),(1373,3468267142023601274906),(1374,118761685901462),(1375,8670996659067816632520),(1376,240187873930720264126225162266),(1377,2908499),(1378,1950162546661457952),(1379,1058466873409683661),(1380,37782510954694209008173085),(1381,623996742166823858302160109778),(1382,130306826453197),(1383,16979968046),(1384,139099898642478),(1385,1044962121573015718),(1386,8707921672962785788108),(1387,1094504467595583690),(1388,1139544311555596466),(1389,1094478076094898330),(1390,119858981978175),(1391,9003105606939157643476),(1392,282282369181081190045405478946),(1393,113809990828177),(1394,1044962122311327951),(1395,113810192154769),(1396,990912328639144093),(1397,7711175923657668542496),(1398,8412701696994047139994),(1399,14020088512500852293692),(1400,13892796566),(1401,127006881923177),(1402,118761685516438),(1403,133604757094517),(1404,106389936675054051826204704),(1405,129208120205519),(1406,14429667470),(1407,1040428282691272873),(1408,96218677100583),(1409,118761685827751),(1410,16980033590),(1411,8265082711149895884847),(1412,1026938926433222798),(1413,1116992769656299574),(1414,16711942240),(1415,15100985398),(1416,15975159617400802197518),(1417,3468267141473107181597),(1418,14430126223),(1419,8412701704141543784598),(1420,1116992769119412278),(1421,1116992766971658265),(1422,1053962173465280687),(1423,13355929156955920621615),(1424,13893034144),(1425,1040432681274695830),(1426,1094503917571219657),(1427,8966135553749580988598),(1428,4612109390881181073456),(1429,1121523315976249510),(1430,1396207701826396210),(1431,1121524412602171542),(1432,15053101674829869383732),(1433,1058466322915647630),(1434,436900844592824345),(1435,1116994968142667834),(1436,1117024664621293736),(1437,108863933505672),(1438,136354474958935),(1439,136354475982937),(1440,963883576465236046),(1441,128104850071694),(1442,117659958689855),(1443,9298167934925336166493),(1444,14630510679),(1445,100949106403997718168330257),(1446,9298276039463032750258),(1447,1089973376687399062),(1448,120410617364573),(1449,9298086833846011830353),(1450,7600761199081552486428),(1451,9298194954321929101383),(1452,101167352037519),(1453,9150666051479267508390),(1454,12349530287),(1455,123706803404945),(1456,114363102257303),(1457,9298240006267967209642),(1458,1116991675178483832),(1459,846824135148410040490903928854),(1460,9298249001915302977622),(1461,13355924648408021327914),(1462,968374537145204799),(1463,129205167063215),(1464,76171477315281164759933111),(1465,13651113095330339184727),(1466,1135043461781430389),(1467,124806650757288),(1468,8412557571359201657000),(1469,1135040163111444597)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539080,get4 s2539080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a58ccb190f21 0x9ec5bc4b7d8732 0x1b9a5bfc26304c2 0x872373c1d9150e) (w 0x2a1e008811d16f2 0x2d625c0c919048d 0x5f427e4b59801a 0xbe42134b8396c6)) (q (w 0x2d461bf8b50970b 0x87410f811f16f1 0x2a065408aee970f 0x1b6e20a86db0b35) (w 0x21f4440866f0daa 0x2e2e1878aa89713 0x83a5c6c08d1645 0x8fc5bb4b8f8392))) (q (q (w 0x16d43954b91847a 0xaa5cac02b1727 0x1c94083447388e6 0x1f74088878e972f) (w 0x2e6e45980669733 0x1c5a5cec07f07c1 0x6e01587af0036 0x41a4cac2831329)) (q (w 0x20840834b9f9022 0x23d647a85a89043 0x2e863d181111075 0x214258bc399162d) (w 0x2142176c2ed05ea 0xc1a174c2e905de 0x108c2e582ed13f6 0xa0c2b442ed8732)))) (q (q (q (w 0xbd60ad897a85df 0x15a65b8857f14c1 0x62a428c15b1155 0x3324bdc261028e) (w 0x2e8e06789fb8016 0x2e0a5d2c3770a5d 0x87a5c1c4fd0a4e 0x71c1094ba7950e)) (q (w 0x2d9e54f8b66838f 0xd1416183011069 0x15844214835868e 0x1b5e11586d69753) (w 0x114a5d5c1d90a95 0x4045064453808e 0x2eb62da87f4941b 0x2ebe5d6802b1101))) (q (q (w 0x8c5a681e112fd 0x1bc0e081a30342 0x8442b2818b0322 0x120c3c888fd0222) (w 0xefc54541e18ae2 0x76434b87aa877f 0x186c0f083bf0382 0x2eb401585a90c0a)) (q (w 0x120c3fd8571050e 0x78624287f709ce 0x2cfa1dfc61b0ac9 0x15d445a497f8b6a) (w 0x2a4c38e4bb18b22 0x2ece2da87eb0666 0x17cc2bb85510915 0x215a5dac5bf0cf2))))) (q (q (q (q (w 0x10dc5da82330ab2 0x218c4bf8bb30876 0xa1c0d181a111ca 0x1fe43ae87ed0f86) (w 0x1fec2da87eb0666 0x13dc5d24bb38b5a 0x12c0cc8353077a 0x29843d543bd86ee)) (q (w 0x15e4136854f16d2 0x239431a88630536 0x16b43fd83330b52 0x153c2a48b68974b) (w 0x218c2b285790382 0x16b42d488e50c36 0x15645704bb78666 0x2dbc3d54ae18aa2))) (q (q (w 0x2dbe2d687fb04da 0x166c2ce816f15c1 0x25fe4bf87f49773 0x1c74367863514fd) (w 0x1fe426482370afa 0x67c5b785b50fd6 0x2ef621b863c9777 0x266a5dfc23914fd)) (q (w 0x18e24cdc57d147a 0x15443e9848b06ba 0x5bc37d8599077a 0xa5c5da8889034e) (w 0x10ec21b899b0466 0x239448288631772 0x1fb43e18bbb14ea 0x1fac19987f90eba)))) (q (q (q (w 0x1dd45b787fb0b6a 0x1fcc2d6819f1766 0x2d7448c899e877b 0xa0c5a287ab02ba) (w 0x1dd452d897f077a 0x1fcc24187ef1766 0x2d7447e43bd8fea 0x16a431a82990446)) (q (w 0x294a31cc33316de 0x57437d87ab01ca 0x120c31c8b83036a 0x16d43f583330fe6) (w 0xef43fa85ad0ff6 0x9944558b688c73 0x62c14c8579028e 0x18d443187910f56))) (q (q (w 0x23945db8b2911ce 0x1fec1998a910b52 0x43426482370b5a 0xef43fa87f90906) (w 0x1b2a086c6390eea 0x2efc38e46cb84e6 0x16d43f587f91337 0x12a4056897a933f)) (q (w 0x2b8437585770fd2 0x99413682750f56 0x25fc564873f133e 0x2394473863510c6) (w 0x1dd40868a910b52 0x1fe43ae87ed0c72 0x1fec2da87eb0666 0x4361de87f50b5a)))))) (q (q (q (q (q (w 0x65c5ae81171701 0x1eac3ba815d1706 0x4341418287168a 0x1fcc24187f50b5a) (w 0x16a431a899a821b 0x18e62c88578877b 0x22ba375c0a91745 0x2da24bdc15d1706)) (q (w 0x1dd24bfc54f14c2 0x8343c8499f850e 0x374375873e94b7 0x15843d5829f01aa) (w 0x1fac3fc898f931e 0x2b262d687fb0b6a 0x2eda570c26d1335 0x1e442768887155e))) (q (q (w 0xfcc1fc8bb10b26 0x1f0c2be8579174a 0x16d43f5875d0fda 0x23944318a910d46) (w 0x18d414d816b00d6 0xccc2d687fb0b52 0x1654575852e955f 0x19e2575c3330a0e)) (q (w 0x222444383f30876 0xd7c55487d29653 0x13b417c8b2906b2 0x17b430481ab15d6) (w 0x51c55784c50992 0x1ac14d816b115e 0x1fb43e1818312f2 0x67c54886a30eba)))) (q (q (q (w 0x1fec19985a90c6a 0x1fd42da87eb0b5a 0x1e440888bb6955f 0x218c2d6857912fe) (w 0x296a4bfc33311ca 0x51c12e88ab0382 0xa5457581e109da 0x1314254899b04ca)) (q (w 0x1eac557877512fe 0x16d43f587f915c2 0x67c30d8a910d46 0x1fec2d486351592) (w 0x1fdc3fa83330b5a 0x786241810d090a 0x5bc34b802d04a5 0x48c0cb402d89c6))) (q (q (w 0x53c1b181aa89c7 0x17b407c86090c7a 0x11bc0e0869702d2 0x155c2ba843b0a92) (w 0xb42cc859d0a9e 0x234c2d485d10906 0x8ac53a890510fa 0xa5c1198291046e)) (q (w 0xb437387aa805b 0x2b240f0822311fa 0x1fac3fd85a90c6a 0x1fd42da85ad0666) (w 0x1fe43ae87ed0f86 0xb608684850fee 0x6ae12f80af0735 0x6ac2d181fd1699))))) (q (q (q (q (w 0x29840ec8a3b0d5e 0x6ae14187ab168a 0x43424287f7005a 0x10dc321402d8906) (w 0x16c43fa410d8876 0x2a6a016c02d03c3 0xfe453741fd8a9e 0x15d621d8bbc89db)) (q (w 0x132a304cbaf0c55 0x1faa4bfc57907f2 0x1fe43fa85b51336 0x15644ea499b83c2) (w 0x49c55c49d58aa2 0x266e304899a94b7 0x1fd42da898f0fd5 0x182630481e10ff2))) (q (q (w 0xb43f8848313b1 0x215c34e897e931f 0x22044ea85c70d8a 0x1fac4c787750346) (w 0xa443fa85b50666 0x7843fc8609033e 0x1fb44cd827304ea 0x1fd20f0c02d0eba)) (q (w 0x7843fd86098b5a 0x12f45a18b5a83c3 0x130c007819a92ff 0x1dd446481250a56) (w 0x7843fa8b45050e 0xb6241802d0fe2 0x1fa439f80ad12dd 0x786214842f087e)))) (q (q (q (w 0x2e420e6c60b0399 0xb640f6460b82b2 0x10ec0f0810d0fa6 0x1f0c237846d085e) (w 0x7b632487f30fda 0x33a324c04512a5 0x1a8c275496f808e 0x27562e2810c931f)) (q (w 0x2b22537c0510bb9 0x1fd42d883330d0e 0x2abe091819a9537 0xccc1de4ab980a2) (w 0x1eac13685b10ff2 0x16d43f585ad0ff6 0x1b9c47e43bd8fea 0x2204315829b0446))) (q (q (w 0xef44bc85b10666 0x23f63fa85b50fd6 0xccc0f08b3f147d 0x16d43f589790b62) (w 0x1fd41de85ad0ff6 0x18f41f98a3e83c3 0x1f4c276835b0aea 0x19ec46c81ed03c2)) (q (w 0xccc3e188811522 0xef44bc85b10ff2 0x171c19085b50fd6 0x1fcc5b787750346) (w 0x9d43f68a9b033e 0x1fec47e82730eba 0x2baa0f0c7f50b5a 0x220436285911302))))))) (q (q (q (q (q (q (w 0x61410641ed8666 0x9743ba87910382 0x13ac0a388af1156 0x2a4430d86a303da) (w 0x99414881e10b52 0x1fec199802d11fa 0x67c2d887f90b5a 0x1fac1de89791536)) (q (w 0x3e20f0c7f50b6a 0x2a0c2ba85790262 0x22040f683f90d8a 0x9cc13a829110ae) (w 0x25e40f08b691336 0x1fb43e18a9b033e 0x16d43f583330eba 0x16c43fc85ad0ff6))) (q (q (w 0x48c50f41e18fea 0x2d1414187ab0112 0x7b60f082870eea 0x5745a2804d1271) (w 0xa1c3ba82830f56 0x12444bd43bd83c2 0xa0c3d581ed077a 0x7b60f082870eea)) (q (w 0x4941dec089143d 0xa0c3d581ab091e 0x7841438775168a 0x234c59f846a8357) (w 0x11842d38aef0dba 0x2dfc0d984e28b23 0x1adc35184f1028e 0x10941bf82f90a6e)))) (q (q (q (w 0x1fa439f80ad15d2 0x1644214842f087e 0x1fe40d587f716d2 0x2d1401687ef0b62) (w 0x7b43f982870eea 0xa0c3d589790b1a 0x1faa016c7f503c2 0xd02016c02d175a)) (q (w 0x2d140f041ab809a 0x1cfc05481aa83db 0x78414187ab04ee 0x7b430487fb005a) (w 0x2caa016c1e1133e 0x17b428641e18236 0x138e04e80d283db 0x14362a686af0735))) (q (q (w 0x13962ce84e5082d 0x1646482892f0db5 0x15722f6c3670d29 0x17dc2df455d874e) (w 0x182614186928bef 0x12bc25982db0999 0x1a4e1fc8468899b 0x1a06141814f0d01)) (q (w 0x14f234ac0350dbd 0x121c2aec5390aba 0x16fc2e385f30d82 0x5cc0be85008d6f) (w 0x1b760a7824e8db7 0x94c127807303c5 0x121429e41e38506 0x1d760a18ab68dbf))))) (q (q (q (q (w 0x143a47ec1d515b1 0x2714278450f8d56 0x1cda355c48514ea 0x183c0e849798456) (w 0x213c217880a8c1f 0x266e2c9857a9303 0x18ac4cfc6c50536 0x2ade0d289b29537)) (q (w 0x11b41f6835f0fc9 0xc7c2ce4ac988d6 0x2b8611283210c7a 0xf5a575c0510335) (w 0x183a594c2a3054e 0x273a039c0f300e6 0x6a414f460f80a2 0x166a5a2c2271657))) (q (q (w 0x9dc39e4b69885e 0x2e96161898496df 0x6725d6c4c30e91 0xfb43854baf80a2) (w 0x2b26564846b1763 0x2ece3a88b5515f1 0x10fc4278b5315f1 0x1c1a564cac91766)) (q (w 0x1354260498d931a 0x2be61af87d489ab 0x2ece235846f085e 0x2c6e4c88b1b0e29) (w 0x1c4a5dac2290e61 0x9e45cf4bb7850e 0x6e40834bb984fa 0xe435841b7836e)))) (q (q (q (w 0xa1c3bc41b9834a 0x1c3421786fc8ef3 0x1d3413b88489777 0x10f421c8642977b) (w 0x104403a85b8887b 0xcee01d833b082e 0x15da5e0c5ad0e99 0x87a5e1c49b092e)) (q (w 0x63c14f81090446 0x166c18f8170978b 0x2ef414d41718b2e 0x2f1e0ad84fc8b2f) (w 0xd925e4c6cb0219 0xbba1b2c6370cae 0x179405346378392 0x4a424740018002))) (q (q (w 0x17961ae8692814f 0xe1620b83850829 0x195e11583ed0af9 0x12ca349c3871489) (w 0x25e43a84bcb8586 0x29441158b6492f3 0x2496143892494a3 0x2d960e483870a79)) (q (w 0x23825e6c0dd1625 0x2f3e3ff875f0f8a 0x1d9441287cb11c1 0x2f4605285c291c3) (w 0x174e16184850ba5 0x41a051c0a317a1 0x53c420417382e6 0x53c41f4bd18f7a)))))) (q (q (q (q (q (w 0x38c3954bd38f72 0x2f5e161883697ab 0x2f6638d83fd0fc9 0x1ef25edc801020d) (w 0xff43764bdd87fa 0x11b45ec835f0e16 0xff44274bd988d6 0x2f7438b4bdf8e62)) (q (w 0x2f8621f875097bb 0x2f8e39e843f0fcd 0x11bc235842f16a5 0x212421f874c97cb) (w 0x2f642178bde97cf 0x1cc41f787fa97d3 0x2f865f0884e97d7 0x11aa5f2cbe917c9))) (q (q (w 0x1c9a5f4c46110be 0x36439e4bed87de 0x3643a64bef8e36 0xc3c0bc40d98e56) (w 0x2fce0058a1e97e3 0x28c24fbc9f7043d 0x26c45d943bb8776 0x2f645f28bbb101a)) (q (w 0x2ece17383e29363 0x21125f2c0451611 0x2eca5fac849147a 0x210a4d2c2cd134a) (w 0xd525d9c7bf029e 0x445ad4bf79672 0x269625289a497f3 0x12ea5fdc01503bd)))) (q (q (q (w 0x2fd44234bfd893e 0x2ffe16683e297eb 0x22724b6c88112d9 0x274c3d64c01859a) (w 0x20fc5bd809e93a7 0x230c539409f908a 0x2d52461c2b5061a 0x1fd2539cb53087e)) (q (w 0x2632601c72b07de 0x1eaa602c35906aa 0x1cfa603c71707de 0xf32604c70f07de) (w 0x2244be4c0b8252 0x10404680d0981b 0x12fe2a284be981f 0x1072608c3991629))) (q (q (w 0x2345b6441d8652 0xbb624f82ec96db 0x94a128c28304a1 0xa0c12742538506) (w 0x13ee22f84fa849f 0x912276c45909d9 0xa145a24245850e 0x225e1418896968b)) (q (w 0x2ada0f6c49903d9 0x12642874ab7850e 0x95e14182568a1f 0x1b5a41ac45b1069) (w 0x3cc50c46d7850a 0x2aee1418aba9433 0x18fa204c4550811 0xa0c58944558506))))) (q (q (q (q (w 0x115e22b8ac88c7f 0x151a19dc45d0675 0xa0c5c74ac9891a 0x116622c85e49627) (w 0x1b722f2c45d1569 0x116c1b746dd8506 0x116e06e8aa086df 0xe12461c1331185)) (q (w 0xd7c1a2438588ba 0x211c04f88369543 0xecc15a8312813f 0x2882189c95f073a) (w 0x23ca510c08d015e 0x1f82479cb15001e 0x34255ac8371696 0x1eaa5c7c08d16b2))) (q (q (w 0x10d439c4b37966e 0x25345404c138f5a 0x305640d8819103a 0x22a460bc2c31005) (w 0xfc43944c1987aa 0xfb43d74c1b8fe6 0xfc439347ab8f56 0xfb43fd4c1d8fe2)) (q (w 0xc45ae4c1f903a 0x308e4d587429843 0x2fe2612c3951555 0x2b9429189a50276) (w 0x26764ce8b14934b 0x12fe2c484bf0441 0x211c3fa83ed102d 0x2b963d587bc8b13)))) (q (q (q (w 0x2e3a5fcc5530cf1 0x55c0834b8f8062 0x30a60718716984f 0x2da2615c2870f05) (w 0x1ac218dc42f0636 0x1432358c14704ca 0x17f414e4b6983b2 0xfb41f0802c8bfb)) (q (w 0xb0c3f14c2d87ce 0xa1c3438244985f 0x3cc07a853c8d0f 0x1b7e1c386de9863) (w 0x22a41ea8c2f1071 0x2cae11b8b2a985f 0x73a619c35f0de9 0x2be437e41cf82d2))) (q (q (w 0x39407186ec95f3 0x30de2d6884e986b 0x25d261cc8c704a1 0x3ac60649758b4e) (w 0x34261ec02b1877 0xac0588c3f81d2 0x18740e086dc9883 0xa74084862b0442)) (q (w 0x17f60a785a70bfa 0x1b7601585b51451 0x8dc2be83c90961 0x170c29280f90992) (w 0x218c129814d0292 0x7140e5861d0d1a 0x27444ba862b0c5e 0xf2606d826b034a)))))))) (q (q (q (q (q (q (q (w 0x12c64e888c704a5 0x1496015847f1665 0x20fc3dc88830bf9 0x34c05783331472) (w 0x30f4292816514ce 0x2bc4d480e901aa 0x22436e804f01a6 0x4f40df41658056)) (q (w 0x2d740cd896b0b6a 0x2bc0158c3d0246 0x594044804f01a6 0xf2442241658dba) (w 0x2094423874d0e0e 0xf263dc87650f96 0x1d2449f814f0961 0x1e0c1e487b50e06))) (q (q (w 0x1b9a1e4c9df107e 0x76445844b196e2 0x10042d784b68a4b 0xac18381f716fa) (w 0x28220fbc1650596 0xe4c32d44b7904e 0xac5048aab07c6 0x67409e8c268bfb)) (q (w 0x107c1a8468d8336 0x26a41f188bd08f6 0xac1678a0b009e 0x22f21a8c165011e) (w 0x48c02681df015e 0xcbc2e4447b811e 0x17260b2808f0056 0xac05789ed01a5)))) (q (q (q (w 0x77c2e48a00927f 0x7dc0b2808f127e 0x25dc3a741f7891e 0x25dc3a945c98f76) (w 0x17262e48a0f0f7e 0x1e143c489411499 0xb4c1cc8502927f 0x5940fb812900e2)) (q (w 0x27d44a285fc83ef 0x2aa2281c02b0732 0xa624bbc02b11da 0x24ec4ba49d184ca) (w 0x1c5c11c85c892eb 0xec22e4c9750f7a 0x1f842bd818f0072 0x218c3158871127e))) (q (q (w 0x277c2d3829f0c5e 0x1e1c01c86308763 0x88c1d8870b0fca 0x3542e481c1043a) (w 0xf8c08480d107ce 0xdfc5fd81df065e 0x16bc04e80af0156 0x209c2fe85ff13ea)) (q (w 0x30f41a8847b13be 0x7dc28182cb0056 0x5961998165011e 0xe5432d4135826a) (w 0xac5048aab07c6 0x283456c8a8483ef 0x1b9c0ec84b1143e 0xb2c02788bd1882))))) (q (q (q (q (w 0xd4609a808f02ca 0x23c0b28c411179 0x11743f043b1826a 0xd440b2845d900e) (w 0xe7c5054351891e 0xcbc1d8447b946e 0x27a281c135011e 0x704315895d0b5e)) (q (w 0x3541108239053e 0x22f40688a21143a 0xb2c50d802b0b4e 0x59409a808f08f6) (w 0x27e2818c3d13be 0x74c12d8195020d 0x27c5ae894b141a 0xd4447988bd0762))) (q (q (w 0x4d404781650596 0x11ec53083b0813f 0x27c2518a17009e 0x4d40478165091e) (w 0xad41858976813f 0x4d404781f708ba 0xec20cac09f02ca 0x1284530815f009a)) (q (w 0x65424e84a30206 0x11ec22e409f813e 0x4d40478165013e 0x302a04fc02b0b6a) (w 0xb4c094808f097e 0xac5388401073e 0x4d404f807102ca 0x28c2038c02b0b6a)))) (q (q (q (w 0x27e2038401124e 0x108209ac47f0055 0x209c15d41658696 0x1fe422f87e4832b) (w 0xb2e11c893083ef 0x1b32173cbfd05cd 0x236c2cc434b8b4e 0xdfc29d43518b4e)) (q (w 0x28242bd89f50d8a 0x22121cfc02b07ce 0x18ac1f0895d06fe 0x3541a5829b00fe) (w 0x724136839f0902 0x8ac2a8802b0b4e 0xe7e3728a488697 0x10821d8c3091411))) (q (q (w 0xc2c50443d987b2 0x2dec5de856a8617 0xac07480d50b4e 0x2ef406b8a4c897f) (w 0x140e422872b1092 0x1bb229dc0af1745 0x140c3a645c981b6 0x2812281c5a707ce)) (q (w 0x140c05580cd07b6 0x25f21edc02b096e 0x267417b44b78116 0x25141dc80af0156) (w 0xbde42383db0732 0xee601585b508b9 0x6423e899105ee 0xac03885af0b6a)))))) (q (q (q (q (q (w 0xf6e0388b1a85ef 0x121441b82d31131 0xc8c48786590226 0x20fc5bd8aef06a2) (w 0x209c42287cb104a 0x2414249840d0782 0x9dc315862d12ba 0xffc42485a71496)) (q (w 0x1cac06a84bf07ee 0x30e06184228227 0x1d3408983991466 0xac24085b501d2) (w 0x1c92089c2f707b6 0x9dc5ba896101ae 0x20cc3a38b7d06a3 0x111415d849d0946))) (q (q (w 0x44c21484430882 0x16bc1ed802b0b4e 0x16d442341138056 0x44c1ffc02b07ef) (w 0x17fc4b484228227 0x21141a587b9015e 0xf821a5c02b104e 0xd2c00c40c38186)) (q (w 0x44c01585b500e2 0x2bc4dd87be8697 0x1d4c15d85ff013a 0xf6c1a58833109a) (w 0x3a406a80710032 0xac24080c30726 0x30c1cc82f70226 0x30e17b802b0902)))) (q (q (q (w 0x169c41983510e8d 0x110422283070576 0xac06184290886 0x7c41ff82f707b6) (w 0x1f9a061c6dd0772 0x1c6a089c02d08be 0x44441b41f187e2 0x37c37742f78aca)) (q (w 0x2c6c525434b81ae 0xd4603885a701aa 0x258217bc2f70f3d 0xf6e2d38b7b177a) (w 0x21b21ffc2cf0dc5 0x110e061802b08fa 0x2124403843507b5 0xac2d785b50e9a))) (q (q (w 0x123c04f89a887b7 0x16bc061886d069a 0xf6a04fc4430056 0x1c400c822b0696) (w 0x33c20e835287b7 0x1241ed8846883b 0x12041568b95083a 0xac2da80c30886)) (q (w 0x172438742ad813e 0x16bc5bd857a87b7 0x1caa22ec02b0b6a 0xa7c281c70701be) (w 0xac2da85a713be 0x3441ee889c8b93 0x17221eec02b0802 0x264422e86cf0c6a))))) (q (q (q (q (w 0x259a22ec0710032 0x1c2c41d878701be 0xd4024845d0e5e 0xf9c1ff899107ba) (w 0x27c24989a5055a 0x1c400c85b50186 0x16d441384430056 0xc2c4bb409f8056)) (q (w 0x30c04f886d0802 0xac2da88270056 0xab643680c2813f 0x27cc15683b107b1) (w 0xac04f85b5104e 0x3141a9409f8186 0xd3424740c5884a 0x28d4057891c855b))) (q (q (w 0xf22185c071072e 0x34c04e80af0bba 0x13c1aa8013002a 0xaec156830b069a) (w 0x3ac062830f0612 0xac4f985b501d2 0x30c04f802d1692 0x16d441380c30a3a)) (q (w 0x1014436409f8056 0x2d2404f802b005a 0x22c2fe40c38772 0x27c06182b3055e) (w 0x1cfc22f873c86a7 0xf261a986dc8763 0xf663fb845f0fc5 0xf7601580e91779)))) (q (q (q (w 0xf744d781fd0ad5 0x3542d3808507e2 0xb401585b50b5e 0xd4c39580710032) (w 0xc3c15680711636 0x16d40618477018a 0x16d442383c90056 0xfc425f40c58056)) (q (w 0xb406288470e56 0x2c6c1a985af0b6a 0x1e0a062c0710056 0x13c20e41fd85ee) (w 0x30c5c580c50792 0x13c44e40c38792 0xac4015848105d6 0x3141e4809f0566))) (q (q (w 0x117c3c7409f8186 0x1c72061c0710f22 0x21ea062c71b08be 0x16cc04f42ad859e) (w 0x169c4b1409f8056 0xbde239809e85d7 0xab209ac135013d 0xdcc1b388271412)) (q (w 0x27c01583b9055b 0xe7a1a9cb49005a 0xac174839913e6 0xbaa1cfc353013e) (w 0xde43a6870701b6 0xac2148441088a 0x22c57a42eb813e 0x2ef405580be8793))))))) (q (q (q (q (q (q (w 0xcc42818a4d04ca 0xf9c2008a0906f2 0x8ac5bd82eb0792 0xccc3cf8847108a) (w 0x27c038802b0b4e 0x2fe09a8353073e 0x2fc09ac5b5104d 0xccc42440bf8056)) (q (w 0x2fe01585af017e 0xbae04f88e30055 0xaec504839302c9 0x27c015836d06ce) (w 0x209c05f835305d6 0x27c01580bf06e6 0x1ea205fc02b0b66 0x2fc36e41658786))) (q (q (w 0x7041cb8af685d7 0x9dc4d784bf0ad6 0x1cac4c8808507e2 0x169c06a80e90e9a) (w 0x211c05f87f506a6 0xdcc0ca80710f3e 0xac49a836706da 0xcc61758337013e)) (q (w 0x26a2199c22f0e55 0x53c5338baf0022 0xc2a1bcc02b028e 0x188c35184f10906) (w 0x1d34138837904a6 0x27405780ab0f72 0xe5c210842305f2 0xcdc49a8331107e)))) (q (q (q (w 0xbdc1b3836d032a 0xac175837306a6 0xccc3cf4195813e 0x1c404f802b06e6) (w 0xf0c4b987b88617 0x13c0ca88450616 0xcdc1a989350662 0x1e7c42380bf0fea)) (q (w 0x27c175837300e2 0x16cc01585af0056 0x8bc0b240718056 0xb40fb83d908be) (w 0xc1a05fc0c30226 0xe6418689451412 0x1b74038802b1136 0xf220b2c2f70772))) (q (q (w 0x27c015847908fe 0x2fe0b280bf032b 0x16cc05f81950189 0x11d429d40bf8056) (w 0x289a175c09f0056 0x98c0a3815d0372 0x25743e988850382 0xd442b5862b07e2)) (q (w 0x3ac1d88a2504ee 0xac2d380d501d2 0x1544061822f00e2 0x44c1ec853b03ee) (w 0x108c1bf8195018a 0x5941dc80af05d6 0x2fe01585b3017e 0x30e04f82ad0055))))) (q (q (q (q (w 0xe5c1d140c5817e 0x2d2447d849d157e 0xd9c03880c5005a 0xac05f836d06e6) (w 0x22c57840c5813e 0x2d24061802c8227 0x2bec24840c3817e 0x1c406280c311f6)) (q (w 0xac05f837306ce 0xaa436c4071813e 0xac2d78070813f 0x1c61a583da8057) (w 0x2fe38b80d70e71 0x21aa061c02b1101 0x39437e40c5801e 0x6561418a7a82cb))) (q (q (w 0x6e62f2802b0b9d 0x7de38f80d70e81 0x294a156c0e30e51 0x264c3fe42eb8056) (w 0x1c8406f86fe85ef 0x3545d1430b986a 0x44430181908663 0x2f5440b43338056)) (q (w 0x41424e8b4c8697 0xd4e015888686a3 0x1c92156c2ad1029 0xac5f4436d8472) (w 0xe7e06e874086f3 0xa7a1d1cb030a21 0x2c6c45a43b19636 0x2dbc3f343b98056)))) (q (q (q (w 0x1cac114879e8787 0x1c0c08886f28793 0x97c0eb8c2687b3 0x49c22843db84c2) (w 0x4a40478a1e87bb 0x100661487ae87ff 0x130a202c11b09a9 0x1c1a20ec2d3024e)) (q (w 0x67c45744438072 0x11762d887b888a3 0x117e41b81110f3d 0xa3a228c451053d) (w 0x9f4428428f8056 0xe361c687e488e7 0xf4223ac02b10ed 0xac23743d18056))) (q (q (w 0x11ae015846a88df 0x105220bc02b082d 0xac20944158056 0x104601584108827) (w 0x11a2236c02b08d9 0xac1ea44698056 0xf5e01583d687ab 0x10621e9c02b07a5)) (q (w 0xac1a244198056 0xd1e0158346868b 0xd221a1c02b0685 0xac49e43498056) (w 0x11e60158a3e88ef 0x28f2240c02b1229 0xac55144bf8056 0x14760158aa489ab)))))) (q (q (q (q (q (w 0x16a229dc02b10ad 0xac47245a78056 0x17260158a748b53 0x2a422e7c02b10f9) (w 0xac34845fd8056 0x95e01582568bff 0x1152096c02b0259 0xac0f444558056)) (q (w 0x180e015887e83d3 0x19a02dc02b00b5 0xac44440678056 0x180601586008c47) (w 0x2242318c02b0d2d 0xac54b465b8056 0x1a5e01588788d23 0x2cd2366c02b1525))) (q (q (w 0xac31f46d98056 0x1b760158a828c7f 0x2a02372c02b1735 0xac17747478056) (w 0x1e460158b8885df 0x139236bc02b0dad 0xac34044e58056 0x1fde015885c8d03)) (q (w 0x1aaa2c8c02b0b21 0xac47a46ab8056 0x116e015845a909b 0x2ca242bc02b1575) (w 0xac5ec485d8056 0x21b60158bcc90d7 0x2fd231bc02b0c6d 0xac60a48778056)))) (q (q (q (w 0x21ee0158c1890f3 0x189243ec02b1541 0xac4d846258056 0x2206015896c90ff) (w 0x1a1a443c02b14ed 0xac18d46878056 0x22260158c2e8637 0x295a015c02b1315)) (q (w 0x2a7c1ea48918016 0x226e09083549133 0x1fce18088350fe5 0x1a1241ac00b11e5) (w 0xfec32148b5958a 0x23c55e43f587ea 0xd6c216846c87f7 0x238e0568b7e91b7))) (q (q (w 0x239605480e70199 0x23ce31a86051789 0x3e411282670531 0x42c0a4814d0b86) (w 0x18d4302818f031a 0x234c234418f850a 0x17222e1c3ed0b9e 0x18d42d348f5920a)) (q (w 0x24560ae89c2920b 0x95a493c19f0fed 0x4ac3654931829e 0x33249ac29f0536) (w 0x188249ec0d31396 0x24bc20c462181d2 0x25164ad8356927f 0x7324adc123043d))))) (q (q (q (q (w 0xa0c29e853703ce 0x79e00784c0839b 0x87a4b1c1250985 0x259e04586e71442) (w 0xd0a4b4c387051d 0xe1c20c496d86b2 0xca6194831092e7 0x1ee24bac2290e55)) (q (w 0x2143d149778392 0xd4271497d8e5e 0x1a62271c6ad0d7e 0xe1c1eb46998186) (w 0x1ebc32587428d5b 0x262e43980668d7f 0x1a1a4c9c08903bd 0x1ad42d4499d81be))) (q (q (w 0x26be0ae8450934b 0x9724d8c2c10959 0x10d42c849bb84fe 0x27b654f85ce9397) (w 0x17223f9c7f30689 0x22b42d348f191e2 0x9144d78066915b 0x27d6217846a93e7)) (q (w 0x1702500c6a30bf9 0x7942e04a0580de 0x283e0938bae8b83 0x2cb24aac13112a9) (w 0x80c2664a178382 0x287632985ce9437 0xd4a312c9b50c49 0xc0420c49b5885e)))) (q (q (q (w 0x1e4c3c7879d070e 0x23d647a859c944b 0xd4a513c3ef08dd 0x9ac3fb4a29887e) (w 0x22642e740db81b6 0x23d251cc2c31133 0x19941e848f584da 0x138e18084e2947b)) (q (w 0x74c091804d0d19 0x24e24adc82712b6 0x256c11049398172 0x13c24adc0890246) (w 0x8ac3de4a019402 0xc8e19181ec947f 0x95a524ca6b0b4d 0x13a43e442578392))) (q (q (w 0x11ba526c2a50552 0x24ac23749039206 0x216618788589257 0x1ff2364c27f0d91) (w 0x12842d24a5388da 0x9943fb44a18946 0x6be0d7810694d7 0x1f7c3ee86df0fa5)) (q (w 0x204a3efc7d50fc6 0xfbc37647e39286 0x11e45a883d29287 0x1ab2538c5a911ee) (w 0xcb401946ad8586 0xcb60ad85008067 0x2edc3bc82871511 0x29de14385ce94eb))))))))) (q (q (q (q (q (q (q (q (w 0x205a53dcc03102d 0x9dc377498d931a 0x2a0e0ae84fc9503 0x41a542c409100d) (w 0x25aa544c13912e2 0xf52548c1250172 0x10cc39a4a93810a 0xa0c3b7809d0152)) (q (w 0x97c10b8af08867 0x2bc2198776952f 0x29d43ba80e3152e 0xa0c3b780310e26) (w 0x29d42194a9788c2 0x3744b384338eea 0x2bc05487770e6a 0x2a8623082830ede))) (q (q (w 0x2a84551c04f0681 0x2a5e3b98785152e 0x9fc23080891279 0x10ca49ec2830ede) (w 0x2bc12c877716da 0x9fc39a80dd127a 0xa0c3b78461152e 0x9fe56887850ee6)) (q (w 0x22aa219caa30ee5 0x47424788cd0c3e 0x287c10e8129002a 0x2bc2868089009e) (w 0x9fc0ec8b6d0866 0x9fe3b982830ede 0x1de453a82f91581 0x2db400a89e506ae)))) (q (q (q (w 0x34406a81d9143e 0x12bc09881cc8867 0x141c5e38781090a 0x59c2ce80790542) (w 0x1e1c11e8a5d1282 0x4e408487131426 0x1d5410e82210446 0x1dec3b682830ede)) (q (w 0xe1c39a8789086a 0x141c4a0859c839b 0x14f4242878109fa 0x1b540e681c104b6) (w 0x17a444788630d6a 0x19cc338866d0c6a 0x1dd41c384150cee 0x3543c4843508f6))) (q (q (w 0x12443bf878501a2 0x13c05487350866 0x27405787770112 0x736141876f0eda) (w 0xd5c1798143003d 0x302c09484c1002e 0x734068834d05a2 0x7e3b68089009e)) (q (w 0x7c57880890ed9 0xa143b6877304fe 0xa0c4e3401f850e 0x7342da895a839b) (w 0x9fe00f81cd8512 0x41a179c0890511 0x25ac110813d03e6 0x14c5ae81230336))))) (q (q (q (q (w 0x3444dc82830f66 0x14c14482f31236 0x2c213fc27f003e 0x67419e8163061e) (w 0x27f4029891b0246 0x34407381ad00be 0x9fc557808900a6 0x58e144801f00a6)) (q (w 0xa241418a2d0f51 0x1340698163003e 0x7e1448089003e 0x58e1ab832706a9) (w 0xf420d6c01513d5 0x4741de427f86fe 0xdfc12087d485e7 0x25c45d5809d015a))) (q (q (w 0x1b9c179824703f6 0x38c11c845b0e7a 0x7c3e983ed0e36 0x16b43f385b50fae) (w 0x1c6a120c5b10fca 0xf9c3ea842f0d9a 0x544fc8b030732 0x76400f808f0442)) (q (w 0x16b43f385b50fae 0x38431142418482 0x7e4179810681c3 0x1b9c50681d906a2) (w 0xf9c1fd8b3e85e7 0x27cc31988d308de 0x2aa41ac83770e16 0x12c417988ab09f2)))) (q (q (q (w 0x12c424786e70446 0x2c294895285e7 0x4a41688a1f0982 0x394606870a864f) (w 0x3032179c2f301aa 0x38c376833d81aa 0x4c50f443381ca 0x22d445544fd802a)) (q (w 0xd6427c861f88de 0x2c59f835506ae 0x13f43738223011e 0x13e41f6861e8ce7) (w 0x2c241ab8359005a 0x19cc110800d035a 0x7641a882f30866 0xc9c24786e70446))) (q (q (w 0x13f42d685b10962 0x22ac31589d085e7 0xd5c58384f90186 0x48c00681ad00ce) (w 0x13f424786e70446 0x10ce34386fe86a3 0xc9c17983510779 0x16b42d882410962)) (q (w 0x137a120c01f0b6a 0x22c42608a470b0a 0x107c2d18ada85e7 0x123c51d85490ad2) (w 0xc9e37381d9062a 0x19b4469841314a5 0x165c1bf862b0c66 0x15fc4d48bab01aa)))))) (q (q (q (q (q (w 0x11cc13d85b7129a 0x98c48c809d16ee 0x1b9c11184f91156 0x344d682f9023a) (w 0x9ee27e81d90442 0x9ec2a483710ad1 0xd5c193835909c2 0x3409481ad02c6)) (q (w 0x1b9c0ec80890442 0x241414c427b89fa 0x224403389dd06a3 0x13e445582651352) (w 0xbca1b8c6e70446 0x11fc1b883270252 0xd540b183571172 0x16bc2b484fd03b2))) (q (q (w 0x2fca13dc6e704f6 0x9ec3f042f3801a 0x906120801f05e6 0x17d213dc88f0bf9) (w 0x5d4544832796ee 0x7e409c81d91446 0x76410e822115b6 0xdc61f6846a83f3)) (q (w 0x6aa209c3ed08dd 0x8fc1e641ab815e 0x8a439444df823a 0xc9e19381068ad3) (w 0x14522bfc0d70e61 0xa3445245f582b6 0x1986330801e8c3f 0x21b2325c2830c95)))) (q (q (q (w 0x145c461466d8506 0x55607881548a2f 0x255206dc28301b5 0xa0c47a4673892e) (w 0x165e14385968ddb 0x23ca3b6c0ef1269 0xa44570476f850e 0xcce14683328ee7)) (q (w 0x5123bdc57110ed 0x1fc1e9486d800a 0x22461f6847490ef 0x9e613e827916ed) (w 0x183c09f805117ed 0x19ca13ec2d1116e 0x8bc23a48a58342 0xb346008b02916b))) (q (q (w 0x1fa2291c5230172 0xd1e3f98347182e 0x188c5f58a291811 0x1fce061867a8fd3) (w 0x22de3118a7308f1 0xfbc5f5842f0e3d 0x230e1e0846f08da 0x2b52466c2291159)) (q (w 0x189c3d248f38a42 0x23d640e884f0e62 0x1ef21bcc7f306f1 0x14ea482c7170472) (w 0x4fc57f4919845e 0x56445745f18be2 0x24f609b8ab0926b 0x211a4aaca3f0f15))))) (q (q (q (q (w 0x6524dcc79f0456 0x53c5b549c78456 0x2dac352834893a3 0x27ae21787e68d4b) (w 0x24ec39c82770f7d 0x27ae4f587d493e7 0x6ba4fec6790ce5 0xb0c1e841af8366)) (q (w 0x28ee0738c0c945b 0x109e2128471084d 0x23fa238c0350665 0x120c248853d0382) (w 0x542d04a3f8a62 0x29ce042872694a7 0x11aa54bcbd70fc1 0x29cc3cd4aa197aa))) (q (q (w 0x1fda3cdca2d07a6 0xd740864a7393be 0x552552c46b08de 0x944127802502d2) (w 0x88c046821c82ab 0x5b616f816c82d3 0x210216fc61b0b4d 0x36a4d9c79d1366)) (q (w 0x53c42b40db834a 0x20fc36f8836955f 0x2ac63fa8845100e 0xa0c01886e70e71) (w 0x5fc0bb88aa9577 0x5fe06b872e82ef 0x22ae40d80e50e15 0x188c5aa843115f1)))) (q (q (q (w 0x8e43874abd88f2 0x53401d8332957f 0x71e04381c69583 0xc6618c831f09d1) (w 0x12341648b250745 0x1cbc4c88a7e863f 0x18ac10185608747 0x53c0618681109a)) (q (w 0x374390420384da 0x35c3a144e98e1e 0x1e7253fc4e901c6 0xfb4311444f889e) (w 0x2b1600a89448f3b 0x187a568c053033a 0x194c1a4461f829e 0x2b864f683d695b7))) (q (q (w 0x2bd61ba837313b9 0xb9e25d858305cd 0x12ee2858b250575 0x382285c42f0b85) (w 0x27ec53240e186be 0x35459049fb8156 0x26964d2853c95ef 0x2a8a57cc3370481)) (q (w 0x74c1234afb815e 0x5c110821f0282 0x205c2c48622802f 0x20f413b87488283) (w 0x2c962c283cc95ff 0x211c03f83f106dd 0x1cac0e08845100e 0x3ec0a188b1170e))))))) (q (q (q (q (q (q (w 0x2c9424f85291672 0x50c5c0436f8252 0x254c5548b5909f2 0x124c0168b2506de) (w 0xb441b4820b0906 0x2bec19b82410252 0x1b1c2fa8b788417 0xdc163800b0c8a)) (q (w 0x136426e8529055e 0xcdc12084910b0a 0x82c57d8143093e 0x135c26f84da806f) (w 0x20a45b987ec855f 0xb1e24d84950ffe 0x1d021b7c3ed07a1 0x135e4b9880d08ee))) (q (q (w 0xd541788529055d 0x82c01b8b590242 0x74c12a858a806f 0x16cc5458949129e) (w 0xd5419b82410b56 0x2c8212acb590242 0xdc12a85b713ca 0x2de212acb590242)) (q (w 0x16bc17a837d0566 0x82c2488a8b04aa 0xc541aa83370482 0x4841ab8afb02c6) (w 0x21b45d3425596b2 0x95407d80ff023a 0xc5444580370376 0x4841ab8afb02c6)))) (q (q (q (w 0x5145bc41bb96b2 0x2e9c54380050436 0x20443498832828b 0x17d40a2882b1002) (w 0x6ec2da85ad0a5a 0xd541ab831505f2 0x7c5ac812102c6 0x904105849115f6)) (q (w 0xde0168037066e 0x2dd4072842f1121 0x20044088833105e 0x74c55941458e02) (w 0x48c445868d128a 0x1a1c5d841bb80a2 0x1a1c386420b8ca2 0x82c34386fc8437))) (q (q (w 0x19c57b84330436 0x16b42d881450376 0xcdc120801f0b6a 0x2bdc34c41458446) (w 0x82e19b801f13ba 0x66c0ab80ff037d 0x1440918baf0376 0x6ec10580668377)) (q (w 0xb401b8223028a 0xde57d8337003e 0x98417c809d12e5 0x188c5b341458a0a) (w 0x277c34c41bb8b9e 0xdd457b81408417 0x7c01b835906ee 0xeb45fc4141866e))))) (q (q (q (q (w 0x21143e5876502d6 0x15f45df86990af6 0x1b142d386350472 0x188c23c831d0186) (w 0x95651d87508437 0x86c40582af8862 0x7c57d8479006e 0x2bdc40b872b066e)) (q (w 0x2c8210dc837167e 0x2be401b821b01d6 0xc7421583648437 0x275c31184790582) (w 0x2bdc2da8b3f0e42 0x1c643968a77153e 0x1c7c38e87230e4e 0xdc02a8337003e))) (q (q (w 0x22344eb42b395f6 0xb0619b801f13da 0x10ac0b581ef0cf1 0x1a6429d8881085a) (w 0x20e440c8479115a 0x7c16087670f9a 0x2f3a160c239066e 0xc740b581a30aa6)) (q (w 0x14ec44083ad05c2 0x11e431188ad0d32 0xb2178c8090ffa 0x2bdc59f82f10582) (w 0xdc0228337003e 0xace159823915f6 0x202c40d82af08f1 0x16d457b8b3f0566)))) (q (q (q (w 0x19c01b81410436 0x2be457d8337003e 0x2cfc29281ba8283 0xddc1ba8b3915ee) (w 0xcdc00f8afb06b2 0x4a400b807f06d2 0xdc0a082d1008a 0xdc022814112a6)) (q (w 0x1a641118b5c802f 0x48c0cd819f15ee 0xdc02280170283 0x205a00bc337003e) (w 0xd6453b88d31186 0x16c42d581ad15ee 0xf34090802d1172 0x5c01b804515f6))) (q (q (w 0x6b619b801f00ce 0x9940a2c15b0289 0x2ac442287f5100e 0x19bc24881c1115a) (w 0x7c2e4898714ee 0x7c03381d9066e 0x2bdc57d85b1066e 0x6b411e81070446)) (q (w 0x8820ddc01709be 0x1a7426681090112 0x20fc0f284850b8e 0x17f444788ad1562) (w 0x17244c382c70346 0x1a643b28845106e 0x21143fa8807028a 0x29dc456866f04ca)))))) (q (q (q (q (q (w 0x6ec2d882410922 0x88c11e810702ce 0x137c2b88afb035a 0x2bdc19b801f00ce) (w 0x2c941b44145802e 0x51600b81450252 0x16ac1f789f51221 0x1c944008af7173e)) (q (w 0x40c3f78a7711a6 0x19c082801709be 0x2bec0a28337003e 0x1140a080170b66) (w 0x5e19b801f006e 0x23ec488889717b5 0xadc1f785b10b56 0x2e7c5cb86b316ee))) (q (q (w 0x17744b5802d020e 0x48c0cd819f002e 0x2d7201bcaf700a2 0x48c0cd8037027a) (w 0x8f45ae403780a2 0x28ec4414037806e 0x50610588ad0f72 0x51631183591135)) (q (w 0x29ec5ac8337003e 0x88c0a04167902e 0xcdc00f803702ce 0x2a7c1e94037802e) (w 0x59e00585ba8283 0x16c42d9804f1291 0x16cc01b83fb059e 0x16cc01b41ad8b62)))) (q (q (q (w 0x161c1fd41bb8b62 0x23c5f241bb8376 0xf92157c0370437 0xf9c0a242b3840e) (w 0x7c251849f0b16 0x6b40dd8045066e 0x16c42d981ad055e 0x514408821a828b)) (q (w 0x16c44a441458b66 0x5142d983fb059e 0x51400680bc828b 0x16cc01b808f059e) (w 0x282a01bcaf70b62 0x224c05a40bd811e 0x51607184e8816b 0x6b64e681f5094d))) (q (q (w 0x1920ddcae70615 0x1d320fac429084a 0x5143a1421b8b62 0xade4f988ac855f) (w 0x26aa160c0fd140d 0x16c38742f18436 0x99413089f286cb 0x1096555802c86fb)) (q (w 0x2e40cd852b0979 0x2da44bc4433824e 0x253418d889113e6 0x5142d687530e82) (w 0x16d43a183ed0782 0x43218dc21b0ea2 0xf442b282d70eda 0x2d1c12f837f0382))))) (q (q (q (q (w 0xfb43a9873b0e8a 0x2bc10d87510e86 0x99431a861b11f2 0x15ac34b86cf0d8a) (w 0x21bc4bc88910af6 0x5142d684b10e6e 0x1d442da874307da 0x15aa18dc31b0436)) (q (w 0x1ce44f98283157e 0xfb40a285ad0636 0x86c3a885b50e86 0x86c55f87508637) (w 0xb5c03689d4899b 0xf4c1b8846f004a 0x234c128824f07a2 0x18ac319861d11f2))) (q (q (w 0x13340ca42d787da 0x1d1439c89f305ae 0x16b43a9873b0e66 0x1d442da8743028a) (w 0xdfc2a481c10436 0xb5e18d854f0a8e 0x42425582bd1759 0x218c2b283d10cae)) (q (w 0x18ac317861111f2 0x1d442da874307da 0xb6c33944cd8436 0x15941e886570956) (w 0x19fc30d88f910c6 0x164c23586850cf6 0x133414d829f04ea 0x12c439b886f12f2)))) (q (q (q (w 0x151c0e0837f05ae 0xc6c2a785590a92 0x86c3a8873307da 0x1d0c0a285ad0ea6) (w 0x9c2dc42d78b6a 0x2534334802b00da 0x230451883990e82 0x83c095807f0b7e)) (q (w 0x1cec39987450aca 0x16d43a181450ea2 0x9d413982d7005a 0x25e443787370ea6) (w 0x86c2d689f30962 0x1b144cd846a8637 0xc6c30c861111a6 0x1d0c0a287530ea2))) (q (q (w 0x27cc25889790b6a 0x2aaa18dc21b0b5a 0x21844fa43bb8776 0x1d0c0a287530636) (w 0xe643a0837f0b6a 0x21bc16b802d0776 0x16b44f984b112f2 0x86c611431b8436)) (q (w 0xc6c01380728957 0x9cc25586690056 0x514298873b1276 0x16d44a6837f0e86) (w 0x86c1dd83990e82 0x16b43a982d7005a 0xc6e55d886e80e7 0xe644a6807306ca)))))))) (q (q (q (q (q (q (q (w 0x1d0c16b802d0776 0x86c3a885b50b5a 0xa2e008828a80e7 0xb5e05c812712fd) (w 0x1d02039c0730e99 0xf941f383990ca2 0x24002814507c6 0xc6c2d6875308c2)) (q (w 0x16d43a6431b8e9a 0xc6e18d874306cb 0x86c111821f12f1 0x27cc14188ac8963) (w 0x5142d68a1f0e72 0xd943a1874d0962 0x13660038005099b 0x66c2968355116d))) (q (q (w 0x1d4439f83ed0bc2 0x2e9226dc5ad0436 0x1d044d6873d04f6 0x21bc26d87350ca2) (w 0x129424784d90e6e 0x1cfc1f680030012 0x16b43a9821b0ea2 0xd943a1874d028a)) (q (w 0x1c03984830636 0x1cd414380c284f7 0x14ac2be819b0d8a 0x9ec3a484c1098a) (w 0x1d0c1f6874d0962 0xc003800506ca 0xc6c39f87510012 0x13f459d40038436)))) (q (q (q (w 0x1ce443782870e6a 0x2745a340058506 0x1ce44f9847905de 0x7042a281d9185a) (w 0x16b4039821b0ea2 0x1d0c0a28003000a 0x2a9213dc74d0b6a 0x234c0d186cb05e2)) (q (w 0x1d1453b8699115a 0x9043a9873b0e66 0x9ec10e8223056e 0x51426681230e6a) (w 0xc00285b50e86 0x9ee044874d0b5a 0xabe3a685b5055d 0x51c178c4ef0e95))) (q (q (w 0x108412e82f909f2 0x25342ca82650d3e 0x11d42b586c50852 0x1cc24187510af6) (w 0x16b43a985b50e86 0x9ec4bc8003000a 0x152c2a7874d0436 0xf9c1f684248637)) (q (w 0x15ac18d89f286cb 0x1d442a5854f06ca 0x142da87430b5a 0x86c13d89790006) (w 0x16b415b44218e9a 0x9ec4bc8003000a 0x19a2212c74d0436 0x2bc3a18741129a))))) (q (q (q (q (w 0x2743a685ad0b6a 0x2534147447586fe 0xfb401683990e82 0x10841bf842508ea) (w 0x16d43a18751013a 0xc3a680050b5a 0x12aa210c2af0436 0xbc2212c74d0b6a)) (q (w 0x163c0fa82f909f2 0x18cc34f88d308d6 0x99414d856b0c56 0x1d44131825f028e) (w 0x16d43a180730906 0xc00285ad0ea6 0x1d3410d827b12f2 0x142d68425056e))) (q (q (w 0x86c13d89790006 0x7d621082af0e9a 0x142d68b4708f1 0x151461682af0006) (w 0x16d43a1807303ea 0xade10d87510e9a 0x1ce44f98c390329 0x27423c894d015e)) (q (w 0x142d68753056e 0xabc13d89790006 0x7d42a28c2d0382 0x1d342da874300e6) (w 0x11e2039c21b0ea2 0x83c0a286111536 0x16d43a187510382 0xc00285ad0ea6)))) (q (q (q (w 0x86c13d89790e6e 0x516039807f0e9a 0x19ac47c8635133d 0x97c23a831a83eb) (w 0x1d342d6826513e6 0xf4c39f42b7828a 0x16d44a681f50732 0x1cc03f85ad0ea6)) (q (w 0x15ac2a7854b06fe 0x9ec4bc8751056e 0xc3a680050436 0x18cc469846b028a) (w 0x16d43a182b70536 0x9ec4bc8003000a 0xabc4d5874d0436 0x86c3a685b50e86))) (q (q (w 0x48c26780d28007 0x1ce0448005809a 0x1ce443782870e6a 0x2f043a941458506) (w 0x1d3c10d8751097e 0x2afc0a284250006 0x1c3a001c21b0ea2 0x30920a2cabf1426)) (q (w 0x24a41a141f58806 0x13c600421b8cf6 0x2374208427b893a 0xade5f68812855f) (w 0x1cd438982cb0f0d 0x4c0028a4e8597 0x23a43dc42f192c6 0x287c49081d5020e)))))) (q (q (q (q (q (w 0x124c0448b2311fe 0xc6e092849d0506 0x1eec201c04d0b41 0xa0c092831b091a) (w 0xef4459431b8512 0xa1c18d87850252 0x2db45b4431b8512 0xa1c459878503b2)) (q (w 0x41c0ea88fe8843 0x2a4409080130eba 0x1096464849f12c6 0x5ca23ac0311719) (w 0x66c47f84ab83e6 0x24e400780130eba 0x258c464849f0242 0xa2418d8421024a))) (q (q (w 0x2cfc165431b881a 0xbc43c185b10b6a 0xb2e143831b0a62 0x234258c129043d) (w 0xb2e16584cd8062 0x87c25c82b307c5 0x2e42159c031011a 0xbe43c38507065a)) (q (w 0x1b542088a130b3a 0x1ae44ae866f0d8a 0x4a411081c10a7a 0x120c25882230e26) (w 0x124c39a84351282 0x22cc1598775070e 0x10342c685310596 0xace044831b050e)))) (q (q (q (w 0x67c3de860b032d 0x18d436282a11426 0xe1c51f86bb12ba 0x27cc01680bf0e2e) (w 0x124c04482230506 0xf34201858d0a62 0x124c159812508ea 0x6418d85310596)) (q (w 0x124c17842b3850a 0xb2e0928403077a 0xc6e092804d0bb9 0xc6c527848d0849) (w 0xc0c000431b8596 0x102401586690106 0x3a43bc8a75070e 0x7e4066878501aa))) (q (q (w 0x1dc4059801f0506 0x22cc05487130eaa 0x224000c2870eea 0xa24159831b099a) (w 0xcb61438a8e8637 0x1ebc074804d1455 0xc6c217832d0596 0xace14182b30512)) (q (w 0x2d74110893d0955 0x1ecc0ce819b0597 0xa0c044804d0246 0x2a4517431b914e) (w 0xc6e14480890636 0xef614280730031 0x100e02381230bc1 0x3b2165c1930595))))) (q (q (q (q (w 0xc6c4538403039a 0x73614183bd0f72 0xef4201c28308b9 0x14bc11d896c8813) (w 0x131426387b9033e 0x1ef448286250542 0x1e451683a70812 0x18d42f4892911f2)) (q (w 0x1ba4342867b0a0e 0x1d64603846b071e 0x103460987390f62 0x2e3c01682c313e6) (w 0x1ed4453858d039a 0xc6c05f801f0566 0x272414183bd0e2e 0xf5a03cc3bd0506))) (q (q (w 0x17a447b80b70122 0x147c20a86770ce2 0x2244c54091870e 0x3b205bc079050e) (w 0x34c066804114ce 0x2fe03c8287016e 0x262c3c2808903f1 0x2f2a0e6c8b3050e)) (q (w 0x272c08487750d1e 0x19d450f848316da 0x7c20687850842 0x250439a82b30efe) (w 0x22cc05f8089013a 0xa1c03c898b0b1a 0x7c16180908637 0x1dd401889668123)))) (q (q (q (w 0x2fc04e831b0122 0x250421a871301ae 0x1dfc4c5858d0e6a 0x1e445982b3050e) (w 0x1dd441a88bc8123 0x73429882871316 0x1e4217832c817f 0x73405b8000839b)) (q (w 0x24405480bf0782 0xa1c03c898b1166 0x6e43eb4001881a 0x1cc3d04079902a) (w 0x1eec14382850f0a 0x16c442240918506 0x2fe04887f2816f 0x5ac1d682e113f9))) (q (q (w 0x1a6429d888103de 0x11ac237831d115a 0x2443e68767017e 0x1cb41fe823901c6) (w 0x24405b884a8123 0x10ac1ae86428123 0x236c1fa84790c46 0x1a6205bc5cf11a6)) (q (w 0x206205fc1a3046a 0x24642280910b6a 0x28a445685e702d9 0x5b621f85cf110e) (w 0x6e6008800b0b41 0x6520e6c22f0421 0xfc454942358472 0xc6e20783428567))))))) (q (q (q (q (w 0xcb6365822b1159 0x11e21c7c2e10ce5 0x3e42ba863d07e6 0x2cac0d3836306c2) (w 0x3e6061862b00d6 0x69e0cd801506a9 0x4de09f81370981 0x91a09fc367069d)) (q (w 0x23ac048434f83e6 0x119c17d834286c3 0xb0c51c83d707d6 0xd8e2e78a9f0ca6) (w 0xef623183c70829 0x102642b82951099 0xfa4231823b0821 0x86c234423b87d6))) (q (q (w 0xf5c03683bc8437 0x1b61618a2d0476 0x19bc03683c706c5 0x11a2036c5cf153e) (w 0xbec1a4423b8636 0xd6c232890f0676 0x19bc469823b06ba 0x8ee161838114ee)) (q (w 0x100403f828306c5 0x25bc02380a901a2 0x1c8427487230e22 0x8ea17dc0d50616) (w 0xbec3898a770ca6 0x1c8439187190e22 0xc6e06a84b68477 0x8ee185823b0e3a)))) (q (q (q (w 0xbec068808b0e39 0xbee18580d5008e 0x2edc03684b70e39 0x1c8c388823b05f6) (w 0x1b606a830b0e42 0x8ee06a84b70615 0x2940c7829510ad 0x11a2052c03b029a)) (q (w 0x30a217dc42d06b6 0x1c6438880a50dd6 0x1772052c0d50e46 0x2a4068801111d6) (w 0x294389896f008e 0xafc1e282fb0cca 0x3543918711057a 0x2961c380910712))) (q (q (w 0xd242328021082d 0x28f215fc3030686 0xd0c1ae835b08ce 0x167c36e873085f7) (w 0x2b5c56485070a9e 0xbe4180840f0e52 0x19bc05282bf05f6 0x173c33d8653153e)) (q (w 0x1c5414485a70186 0x1c8427487230e22 0x1b4393837f0616 0x8ec38e83870122) (w 0xdb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389353535),(1,1277980),(2,102816619552918),(11,117661637238967),(12,1490998),(13,67706708632200790344679456),(15,639039),(21,29319845736440270149992480),(22,1753174),(23,623994626214584615929455706284),(24,14429921343),(25,111611974221965),(27,16711803063),(30,14430036122),(43,1121528813870399654),(45,4464548965583262547993),(46,11585118260682304167978),(50,1135026963334570077),(51,11677450286),(53,11806479223652149010464),(54,67706560923135265185472536),(56,10470162465),(57,12550856879),(60,579423645831947342402778808346),(72,1982578),(73,113652309244507546731610184),(75,14315123789751940145186),(79,3911169165216524156938),(81,14942272563558670942235),(83,128658095661223),(90,554661819595834263299028156441),(91,8275470735617547397922289581555737),(92,15503999119),(93,66498447071048940483936400),(94,118211594543287),(95,279249018171949081),(97,3383358),(98,14497276047),(99,139102919409821),(108,131951865110561),(109,32438747373585),(112,3579064710501731868689),(123,1630361895557636173),(124,170161290062386623800236476629814067068945),(134,123315045737123898500644930),(135,13208413748962376736809),(137,14430101658),(138,1324114368627277863),(144,13356171447),(150,846853145309220565352855535686),(153,1085496717980950733),(154,1876193),(155,127006882013353),(159,1058469621383405766),(160,1932092624492707862),(162,113644782990942621395509276),(169,13355924648406880313355),(170,52174349017582079009859655311515041832),(175,8707921672960638042284),(177,113813212414094),(178,981863890114265121),(179,13960339607),(180,118209782366265),(182,170157800777973701560060336633980609863706),(184,63140865388218089759925032312006836290),(185,1026919682966642856),(187,1094477526070567053),(188,1058470170803519662),(191,136347495178269),(199,71946493676244855658828510660783128590),(202,1441220604195176480),(211,936862533759131790),(213,120409074098351),(214,76170997447705630625464474),(215,1085492866602901679),(219,1085492866602901649),(220,129205167054999),(221,1008920126723145761),(222,123709890445454),(227,93694961032858202682998803),(230,93696215411453014768295958),(231,2312442299146564760276648040136722),(232,11289920815357093109778),(239,1089973376687325334),(240,1121523315976298665),(241,52174511276858908223245567086349860904),(243,127558852329615),(244,1504253408134668358),(245,132503365976118),(246,32947139636544433371283490),(248,927808049665204302),(250,136905506873557),(251,119857237147681),(252,1094477526070411414),(254,93700606493217123155779634),(255,7859263338288086687922),(257,37782879745444551734984751),(259,133055538471123),(261,8855220860884745650208),(268,828762947891413043),(269,29319845722925073020043334),(282,11806479223651947511833),(288,133603213631566),(289,16644513974),(290,1441182670238515217),(295,1414163272303001642),(296,1414163272303001626),(297,1414163272302936090),(298,1116993322633592860),(299,517946396431958042),(316,1139535512979595432),(317,8523418198480667705551),(318,1117024664487059631),(319,1540347076943732806),(320,14429839514),(324,1491007),(325,15503999127),(327,414381199000584218),(342,128657893703713),(343,1589821252104241226),(345,12618117929805699014681),(347,1035951066443358295),(352,131953543487632),(354,127558852665510),(355,1666464917665529957),(357,8412539553661888848022),(363,1117024664487215279),(366,1639378441399312428),(367,2547774),(371,1080990919330308294),(372,1094495120404390089),(373,68723436552224),(374,1094502817254269082),(375,32989308665882),(376,1089998118584770735),(377,133603213631631),(378,1139539913509134509),(379,123159932780577),(383,1441184319908610073),(387,133605361385687),(389,15033565217),(393,8929278094399113904282),(396,1630361895557537869),(397,14429593633),(399,1094503917571203273),(400,14905419600110645796898),(401,32947139713105627036581922),(402,120410617757883),(403,1094473677444317352),(404,121510666289355),(405,129207784546474),(406,8295815049477050219873841153589280),(407,1089973376687194255),(408,1261601),(409,463901001343385614),(410,8154384215269987958920),(414,12282109985),(415,113813010702478),(416,12282183822),(417,1504246261309063238),(418,1504246261309063182),(419,827014676889565655717609332750),(420,1504245711217672206),(421,16107962401),(422,15503851727),(423,136351858450600),(424,34088887451696),(425,436899746759032864),(432,1058472919313989746),(434,115456841883737),(436,127558852665527),(437,70730204169238078947467406),(438,15368921145),(439,12618117935304398225478),(440,12987052816778924843040),(444,9150665977802994991136),(445,11812593815),(446,1135000575055970365),(450,7017998479299053705295269300813850),(454,9298276038911934242894),(455,31738066265495212992593954),(456,12470512453668838203410),(463,981870487184031777),(465,96723215694716179673743415),(468,102816485294234),(469,13651153631026661310546),(472,11807033199941420187680),(474,9150404784419448447030),(476,1116992767307251744),(477,9298276039463033037010),(479,1950125162796302374),(481,1135020366264647741),(484,16107618361),(485,123153423269945),(486,12349530278),(487,8670996655768945770638),(488,1540279456911474758),(489,1540279456911474710),(490,1540279456911376406),(491,1540278906820018198),(492,8486322008206566809616),(493,73450656103665879947215002),(494,127005405601937),(506,123314123386405014953541657),(507,16644841592),(509,118761685901495),(511,1094501717473976503),(512,123157785034785),(513,16711630911),(514,1121523314097250473),(516,18740527131519724716040218),(521,12987052816778589241376),(523,1558296054712582170),(524,1558295504352788506),(526,127008761372847),(531,1089991520709853338),(537,132506655146159),(542,123314123386407213708361757),(545,1080943080708104207),(547,13355925646),(549,9335079442422691348680),(550,1026942225773822109),(551,8634112154473641828406),(552,11806704430571552440352),(553,132502896590993),(554,940939013525403965817992208413),(555,7140032177226189398194071995605024),(556,12987052816778924777545),(557,4612122915973915672605),(559,1080990366620311591),(565,1585320401323098144),(566,1585320401323032608),(567,1585320401054597152),(568,644071375254183978),(569,9335147005211651268781),(571,562984041503260701),(572,436899747295903776),(573,1089990971021189270),(576,29319845722915176140111904),(579,194620672491619),(580,194621209362531),(581,194621209395299),(583,15705358563),(584,16242229475),(585,16242262243),(592,139103590645948),(595,1058449279075868826),(603,14429716625),(605,8966176092744169758924),(607,4612231017210124419128),(613,1621353597059530792),(618,279253966913945622),(619,470992670922397623931455498364110084767770),(625,371416772350995155627658633295),(626,7708172341677700124820318760296474),(628,123155771564056),(630,12987052816778052313120),(637,12322888959833724805134),(638,133604018970807),(641,16107307041),(644,8486511180284925698087),(645,37783396411922196894187582),(646,1094498968896454834),(647,37480722140563735033741346),(648,127008761258150),(650,1085496717980573866),(651,8929282601847367581901),(653,8670987640872774353070),(654,4464503913093844582425),(656,1135039063399170220),(657,8523422707028097401039),(669,544999332492329016),(671,1080983767806124125),(673,136355885244595),(685,13724936101522781667380),(686,921139219441970303187357696050),(688,1441220604195176496),(689,1121529911972421813),(690,1396182408629731366),(691,1139544311555645621),(692,128649974456375),(693,36574286084318489246892064),(694,106393515870362343802937424),(695,255044967790932804960025493521),(698,122408351372412926619615298),(703,138546786869277),(708,1117024664017354841),(712,1032515441575152628765896966170),(715,96723363809133159824875552),(720,1058448728514674830),(723,3539006),(724,3440702),(732,1751936541212688394),(734,1769950939722170378),(735,14315123789751604543522),(736,2312442301262406305528384630046738),(737,4464548965584940433470),(738,1842008533760098314),(739,15089887040847405711394),(740,3407934),(741,1094495120404332698),(742,1008892086827352125),(743,3506238),(744,3547451),(745,284758551601733291994249576486),(748,120409141239978),(749,109413152407694),(750,1053944579131490446),(752,1085463728604979342),(753,3547417),(754,12765628834750780792858),(757,14499591230488700059682),(758,123709756661965),(759,14794739135668052885538),(760,1040455770481967273),(761,3187043),(762,1085496717980688557),(763,10884029392041627942946),(764,127008090284182),(765,15503917271),(766,3473470),(767,4464634531228745654297),(768,93698170950976262201860146),(769,3383355),(770,3547439),(771,247603725700719154157431570448),(772,11585073225236054728730),(775,127007485984943),(776,3383607),(777,2029358041783033077782),(778,3449143),(781,3547447),(783,91277847448039477437923375),(784,123707608768662),(785,436897547735777312),(787,13872496542762679066649),(788,1040451374918820039),(792,68723436568618),(794,3547457),(795,517946946456313882),(796,113643639274789055085649976),(797,3318099),(798,14942313105852063088706),(799,32438814507037),(800,29319698112943136233275424),(801,15052993570294320398402),(802,100617260548239),(803,1089973926376063130),(804,127007553347729),(805,1441184320109936669),(806,1040450275608510671),(807,26599578134329822517215302),(808,4612122917624927993888),(809,3514703),(811,13872496536165609562167),(812,3187027),(813,4243233078742872473638),(814,3948017612972844769342),(815,136354476007629),(816,29319698067898341047541774),(822,53330273763357),(823,3514715),(825,31738066224962816346259490),(828,2454431560583041301546289728946210),(830,123707608768654),(832,481918149437308975),(833,1053945129088696474),(835,30789479956497),(840,522480785270915134),(842,87971265175567),(843,36574286124865180886564896),(844,34088618950688),(848,3449191),(849,3481963),(850,264948790447315183715521740814),(851,1711436585663037499),(853,4243233078743140909098),(854,103367400792108542871592982),(855,133605831123122),(856,6973639401789924311054),(858,3449203),(859,4125806661722910743014263376384913609589063714),(863,792349331851433204911765389344),(865,8670987648019868377263),(868,139100771729565),(869,15089999657227509891106),(870,436899747295903769),(872,13355974798),(873,16617114724944771795730637837180223498),(875,66524144861216),(876,53330005327897),(877,129206173704365),(879,111829881547431942942285874),(880,100615380738099),(881,114363102445743),(882,12483674158),(883,133603213639863),(885,12550668445),(886,68726725247035),(900,1139513522210095274),(931,4612231017210392854588),(941,120409074057386),(951,130872972157180921396854798),(953,34712057819312087065533747433496526225899220492322),(956,123156980039743),(957,76171255940783750357958712),(968,601692660903768064224295092250),(973,103371643899028217363316815),(974,4464548962835691454496),(981,8265105217604838694970),(1004,11745362070),(1005,819754099772031039),(1007,7505090787060779112545627602010162),(1009,8634112177563386011744),(1012,76170222544800059247542304),(1019,34088887386144),(1040,1035926881885814886),(1062,279249568330498086),(1064,8966176069101918019757),(1065,16107118649),(1066,8523422700980246069390),(1067,32989308600346),(1068,1058466322848489614),(1069,1117019166458298457),(1070,188022327369750),(1071,136355549806681),(1074,120409141239986),(1075,1117015867454554321),(1076,1094503917638443206),(1077,106394622638968621897580576),(1080,3383599),(1081,12215238719),(1082,11208491150),(1083,1540314091594899538),(1084,5111781311527983705351631355232316),(1085,846820508149126327687409426454),(1086,12322861933837510909966),(1087,871585959134110393705056444448),(1088,544992735422562360),(1089,131951864815675),(1090,13651153631026661179442),(1091,4612122915973915475997),(1092,846824135369716858559388114966),(1095,3481959),(1096,36574286124867380379582496),(1097,123159664599129),(1098,114363102470286),(1100,396364600662540310),(1102,8412692695292820635790),(1103,16980066362),(1104,1360113478899384334),(1105,1026937277300465809),(1106,31738066224962816346284066),(1108,12618090910408166268950),(1109,1117015862554853409),(1110,34088887451680),(1111,11812593834),(1113,12483674175),(1114,299616551934913580619228512281),(1115,623984045235574534627597467680),(1116,1013423728900579470),(1117,123705125642382),(1118,118209782169742),(1119,1950091627758747680),(1121,106394770266938567907999776),(1122,76171292834334579537576138),(1123,2629947),(1125,132506184548448),(1126,279256165937053721),(1127,113811198836890),(1128,1441184870067208224),(1129,3514721),(1130,11812593830),(1131,37782510941179011878223904),(1132,3481935),(1133,12986944727088460570656),(1135,3416379),(1136,72538648572195291275821096),(1137,68916852234211894783967389),(1138,102814874517649),(1139,3481903),(1142,1026944424327389391),(1143,1094503917638443174),(1144,522480784197009458),(1145,623994324019996184319509495980),(1146,113648325319804157141418100),(1147,3449175),(1148,3383639),(1150,1139544311555612853),(1152,9150593984536427307062),(1153,1544788004408262688),(1154,136351924568121),(1155,1117015859333111863),(1156,1117015865104793657),(1157,113811266068650),(1158,963869287847886934),(1159,14315123807345938333762),(1160,1135006073687965820),(1161,16309330098),(1162,1058448728514699406),(1163,120409073827982),(1164,4464634531777159290905),(1165,113811198787734),(1166,1094498968359354550),(1167,1139547611231699122),(1169,1094504467595583658),(1170,2213825487468333629454),(1171,97310940299296),(1172,3383631),(1173,1508759207389298720),(1174,12618009843415447429145),(1175,3416411),(1176,481917599077490714),(1177,1544801199621603384),(1178,129204428857517),(1179,1085494517078286505),(1182,100617193595030),(1183,1878051077896093722),(1185,648571678628700176),(1186,1053962173465280654),(1187,34760417753075723381891134),(1189,118209782366383),(1190,1135030266030686301),(1191,1080987070167130256),(1192,127008760971335),(1193,127007553347726),(1194,1116994974383554617),(1195,120410080493651),(1196,121510666354899),(1197,131953946189999),(1198,3383667),(1199,1053962723422486682),(1200,37783211921947516931080224),(1202,8486484158686758821927),(1203,968376736571383963),(1204,4243165518152533000218),(1207,96218006110353),(1208,102816753819802),(1209,12765664862997775466522),(1210,16106594359),(1211,1080966172868272179),(1213,1135036313881764015),(1214,1116992771199787031),(1216,9298276025712023183453),(1217,837748151007264784),(1218,13208332681418425950255),(1219,3416435),(1220,842269349196808334),(1221,12215238702),(1222,1080987069696835665),(1223,1914089222441812010),(1224,16643465271),(1225,133053390708902),(1226,11437499272096421175334),(1227,109412398888122354550677578),(1228,1134992874514653275),(1230,30789479899153),(1232,120960977617083),(1233,1085492868750647503),(1234,517967838720802866),(1235,138550679928895),(1236,13892845718),(1238,1058466322848465038),(1239,96722736381154319212675104),(1240,13208337187768711700553),(1241,792356587177355422850800287776),(1242,4612122917624391122976),(1243,1058448728581857422),(1244,136355549462585),(1245,1139513522008703133),(1246,1044962121573064870),(1247,125358755668143),(1248,103915594293390),(1249,96218677321870),(1250,3416427),(1251,11806479223651947700256),(1254,1058448728716075162),(1255,127005405601934),(1256,109411734719758510718410799),(1257,8265123232005697019962),(1260,127008761053359),(1261,1058466323049865370),(1262,131951059410991),(1263,131953073455153),(1264,11437733460926311882774),(1265,13893189830),(1267,11208441998),(1268,13892903066),(1269,9298140911124588765262),(1270,2809918),(1271,128107534688406),(1272,75264598406562216347639958),(1273,138550948626493),(1274,12987070831177367224352),(1275,968389380955103382),(1276,14430126247),(1277,14698152093),(1279,114363102478503),(1280,481939041164967978),(1281,118211594494102),(1282,2312442300355490579888528234397719),(1284,1026944424662982860),(1286,16644513965),(1287,127007485976746),(1288,13872496542762007986201),(1289,113643639274792352479641625),(1290,113813011087535),(1291,1396214301983711287),(1292,247607957310063223078939590666),(1293,7302553858654304744000000899833896),(1294,2744382),(1295,1094477526070509718),(1296,8929192508411927126171),(1297,1094477526070542490),(1298,7018293144695921571928420030791706),(1299,12986944724889504055321),(1302,12618036865563303231567),(1304,9298276039463033012434),(1305,1094495120471548054),(1306,1094498968963555482),(1307,118211795869846),(1308,3800425643785434152982),(1309,12282208401),(1310,56826525286097205461726660409856114698),(1312,118210050777245),(1313,10738581527),(1314,4612122917624525439038),(1315,127007620407462),(1316,279253416822489110),(1317,11806479191216153165853),(1318,199027308986435),(1319,133056410632375),(1320,9150404814659709632569),(1321,1058455326389821582),(1322,96768768680081),(1323,100617059385486),(1324,118211594076303),(1325,127008761307311),(1326,810743601982406719),(1327,114363102445713),(1328,1099011914909311159),(1329,113812004118673),(1330,120407261945998),(1332,1121521666105204940),(1333,103908009967648),(1334,133606435258599),(1335,1053956124741853350),(1336,542264284430116438528821035030),(1337,8855220860884745682976),(1338,1008923975952834623),(1339,3506223),(1340,96768768688143),(1341,131956429471833),(1342,111611974123661),(1343,15033663521),(1344,702640715096104976),(1345,1062978719843836079),(1346,4868318081493725724197634821062678),(1347,8412557571909225906343),(1348,8412557572458243481754),(1350,15571149026),(1354,1441220604195110944),(1355,1080990368231252039),(1356,10335993889),(1358,614091710584585833374241325254),(1359,3514711),(1360,1585399016740061272),(1361,13893034138),(1362,8276094665860160089353458796740640),(1363,10067492897),(1364,13960339658),(1366,8375664079363223412878),(1367,481918149437284378),(1368,916148777938759212642279800882),(1370,827016490278240970144882221073),(1371,11806461172968749006865),(1372,113811735838895),(1374,539804122564168675934457020448),(1375,85770027606044),(1376,3800385095994014294027),(1377,2908499),(1378,1053962173465026702),(1379,1058466873409683661),(1381,623996742166823858302160109778),(1382,130306826453197),(1383,16979968046),(1384,1053962173465092266),(1385,1044962121573015718),(1386,8707921672962785788108),(1387,1094504467595583690),(1388,1139544311555596466),(1389,1932087675817869326),(1390,119858981978175),(1391,9003105606939157643476),(1392,391858252256100374),(1393,113809990828177),(1394,9150593984536695742522),(1396,990912328639144093),(1397,113811266068646),(1398,8412701696994047139994),(1399,14020088512500852293692),(1400,13892796566),(1401,127006881923177),(1402,1013424829015400495),(1403,13893034017),(1406,14429667470),(1407,1135033560404377661),(1408,96218677100583),(1409,118761685827751),(1410,16980033590),(1411,8265082711149895884847),(1412,1026938926433222798),(1413,1116992769656299574),(1414,16711942240),(1415,15100985398),(1416,15975159617400802197518),(1417,11437499272096421175318),(1418,14430126223),(1419,8966144560948835467414),(1420,1117010367546597430),(1421,16644489273),(1422,1053962173465280687),(1423,13355929156955920621615),(1426,136904835522726),(1427,8966135553749580988598),(1429,11806461176816637050897),(1430,1396207701826396210),(1431,1121524412602171542),(1432,15053101674829869383732),(1433,1058466322915647630),(1435,1117010367815032890),(1436,1117024664621293736),(1438,136354474958935),(1439,136354475982937),(1440,963883576465236046),(1441,128104850071694),(1442,1441182120080048145),(1445,100949106403997718168330257),(1446,9298276039463032750258),(1447,1089973376687399062),(1449,9298086833846011830353),(1451,9298194954321929101383),(1452,12349530255),(1453,9150666051479267508390),(1454,12349530287),(1455,123706803404945),(1456,114363102257303),(1457,9298240006267967209642),(1458,111829881506892948957519927),(1460,8966135553199758074039),(1461,13355924648408021327914),(1467,124806650757288),(1468,8412557571359201657000),(1469,1135040163111444597),(1470,1099011914909573335),(1473,1135036313881682090),(1474,120410617364555),(1475,69823878640316744065187990),(1477,129207314809039),(1481,1843224),(1484,8486430115490425069607),(1486,118761685925911),(1488,9150620988537844391975),(1489,1310874),(1490,108202661326189092844003375),(1492,96723363782084074471358512),(1495,113811198918822),(1497,9298212957725321977899),(1498,138546787065911),(1499,11677458456),(1500,9335061411529963667552),(1501,9298140877039728304144),(1502,138554572505149),(1503,11806461196059500052505),(1505,206716307021912),(1508,2535548817784198423396314847182882),(1509,13208332681419566997542),(1512,9150639005135377129515),(1513,1080992565912002603),(1514,16106922017),(1518,1116994968679555130),(1519,1135043453861503065),(1520,9298275991627162722397),(1521,9298086840441269624910),(1523,1135039057962475613),(1525,1135024762163830873),(1527,927827291655487521),(1528,8670987648569691291822),(1535,1040450275608486038),(1537,131955757424729),(1538,8855328947281171587153),(1541,15503655095),(1542,12282232977),(1543,118209782218897),(1544,133605361377423),(1549,1053959968669909081),(1550,1035945570160394329),(1551,9298167937122211668057),(1552,118209782341695),(1553,1117015863359905820),(1557,16107552831),(1558,945838393240854617),(1560,203417369329699),(1561,6862837367098044964922),(1563,136355616096376),(1565,15100993681),(1567,123705595445390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354052c041019d 0x34443b871c8477 0xa3c54f8463096e 0x35460682890b9e) (w 0x1b411d809d0082 0x3541858721181a 0x59c1bb872a80db 0x1b438d804901a2)) (q (w 0x93a036c0d50616 0x8ee0e48995030a 0x35403689fb0e3d 0x12ec18342bf89d2) (w 0x1cac042879e85f7 0xc1e05784268607 0xe1c38f83f11015 0x2a1219dc3d507ae))) (q (q (w 0xd8e40b83030a7e 0x93a1c0c54d0121 0x14d41c043899432 0x26fa1dec37f0906) (w 0x249c0cc440f905e 0xcdc00f826500a6 0x10460288a568333 0x7c12e81c11491)) (q (w 0x10443d18199066e 0x1cba0cccbaf0212 0x3540cc8411810a 0x48c3fc89a90f46) (w 0x1440ce840f0022 0x103e04282be8333 0x55220ac5510d21 0x55609781c9044a)))) (q (q (q (w 0x2e62210c07f09a9 0x1f82212c3d90072 0x248c048442b8886 0xe661cc8090885b) (w 0x2420eac1d50121 0x152404841d783ae 0x11762a580908887 0x124a231c48d0121)) (q (w 0x150404844658a62 0x11a62a2809088cf 0x2420eec53103b9 0xe5404844758abe) (w 0xe5e1cb8090872b 0xe821cec5310739 0x76404843a18a62 0x12362e5809083b3))) (q (q (w 0x242248c5310921 0x28c40484493946a 0x12c650f80908957 0x24225ccacb0121) (w 0x1abc04844cd90d2 0x136656b8090899f 0x24226dc531149d 0x2a7404844dd95be)) (q (w 0x13a6593809089bf 0x2420efc53103bd 0x14c419744ef918a 0x14164f88090865f) (w 0x242283c91f0121 0x29b4048451f969a 0x14ae5be80908a4b 0x24229ac53116f5))))) (q (q (q (q (w 0x298404845418dce 0x151e56c80908a8b 0x2422a4c5630121 0x1e44048454b923a) (w 0x157e42880908a9b 0x2422b1ca330121 0xba404842ed85da 0x15c658b809085d3)) (q (w 0x2422b3c5670121 0x1434048458591fa 0x161e2c880908a1b 0x21e22c7c5310ef5) (w 0x14c428b45918a62 0x16562988a208a2f 0x11ea2cec5311111 0xffc048447b8a62))) (q (q (w 0xf6e1ed809087ff 0xe32239c4730121 0x14c44c9438d8a62 0x16ee51180908b3f) (w 0x242189c5310625 0x90404845cb91de 0x179e29887de8483 0x242193c3270121)) (q (w 0x14c432341f983f2 0x81e29882068bd3 0x242179c2f30121 0x13f4048460b9226) (w 0x109e298842689fb 0x24230ec5311561 0xc7c048417782ee 0x12ee25d8090863f)))) (q (q (q (w 0x2d3a163c531058d 0x14c417846258a62 0xeee1dd809085e3 0x2420fac1f50121) (w 0x3044048462f96d2 0x24617d80908c8f 0x1ee217dc531060d 0x44d343079106)) (q (w 0x440e453195ba 0xdfc14746658ffa 0x11e41f3880707c2 0x22c0024669902e) (w 0x14c406a86688ce3 0x16c404580d1013a 0x16ac2d98a41129a 0xa040578671009a))) (q (q (w 0x11e414787fc8a63 0x96c2b383268cd3 0x26dc457848f02ae 0x9e42d18442864f) (w 0xa1433445a384ba 0x6406a809d06fe 0x34423e83e70ce2 0x2bc4fc804d0116)) (q (w 0x19a600a8b030502 0x1284083817d0b49 0x168c12c81d70a86 0x10a44a683270326) (w 0x27e423e82070cd2 0x49c00a81191606 0x34414080af1482 0x64e298804d0116)))))) (q (q (q (q (q (w 0x966061862b0761 0xa140c9819b033e 0x34406a80190a62 0x64e338804d0116) (w 0x2072140c6650b21 0x43d2432797be 0xe644af447d8f26 0x14c611588808943)) (q (w 0x10d413884e504a5 0x35c00140a18142 0x13962d58b1a84e3 0x150e2fe8485131d) (w 0x1dda1dfc3bf0b4d 0x16463c480670002 0x11e2036c0e300d9 0x24c22d1c7af13a6))) (q (q (w 0x11641c246658392 0xe162e7866f11a6 0x25ea22cc9ed1151 0xddc0d3466988c6) (w 0x5fc3a8404b8096 0x1ce406e87ae82ff 0x19c607182be834f 0x168e3de87ab0b45)) (q (w 0x1af434e8a1b0ab9 0x89411385ef0b8e 0x45608a820c8abb 0x1d2233ac2950475) (w 0x24a33fc81301ba 0xeb434840938d36 0xb844d843838706 0x15d41da80928d1b)))) (q (q (q (w 0x24e3d1878d0f2e 0x832347cb43020d 0x95c14981471602 0x237c2d486150c12) (w 0xd8a304c1c90b92 0xa3423e43639806 0x11f653d8478851b 0x2034405822f097d)) (q (w 0x23c2349c08508b2 0x11642a884bf040a 0x1c7c398872f070e 0x21458942058e2a) (w 0x1a7e0ae84648d37 0x1ada357c5a108c9 0x49c0ce46b384d2 0x2d043eb46b7809a))) (q (q (w 0x1aee4a186fe8d73 0x1a1a35ec2390d0d 0x1c843ca86ff0452 0x11f440b46c78616) (w 0xc0c26a447d929a 0x1b761c3892c8d9f 0x1ada373c9811035 0x119416b46e982ba)) (q (w 0x2b3c2d585ad0dd2 0x1c4e115829a8e03 0x1a7e507869f14b5 0x273c0cf8b1b06a1) (w 0x1c7614482650e2b 0x226238ac2890e29 0x254419d472d92a2 0x2c6426a81c110ca))))) (q (q (q (q (w 0x16a447b8b1b0e5a 0x1ba42328289005a 0xf0c180880a8e5b 0x28944d986d709ae) (w 0x27405780a901aa 0x172449780d301a2 0x1cb21e1c5a70c6a 0xa2401683c300fe)) (q (w 0x49c0cd819f0dd2 0x13434f871d0e2a 0x2bc23e43c38e02 0x23945af80d314fe) (w 0x15c26181bf0026 0x11940f082890336 0x1c041e186e9024e 0x1abc1784057809a))) (q (q (w 0x15e0268057024a 0x297408f814303cd 0x2245c380d312e2 0x2bc4c5877d00ce) (w 0x15e38080570b22 0x209a08fc3fd0e49 0x200400088330b5a 0x297414187b30356)) (q (w 0x40c08280ff0fb6 0x50e03f8a98824b 0xefa0d5c44515d1 0x19c54688210222) (w 0x41407f849f093a 0xbc63cc81250206 0x1c9216fc12505bd 0x294416f820f010a)))) (q (q (q (w 0x182c0e081250b62 0x414081852b121a 0x128c2a2879901fe 0xdb425f42df893a) (w 0x4d4408811f024a 0x244416f85b1105e 0xb7e082810301fe 0x2044092811f097d)) (q (w 0x24442d8882f026a 0x47e082810301fe 0x47c2d8836d105d 0x20bc0c982f0823f) (w 0x151426e81c10b62 0x127416f811f0c16 0x1c9208fc2b90946 0x494061862b177e))) (q (q (w 0x1ecc09a881104da 0x40c07f8911023e 0x16b42d8882f020a 0x23c31240ff904e) (w 0x416047847a8207 0xf4a08fc9ed07a5 0xabc23641259266 0x291c1cb82ba826b)) (q (w 0x26b40b3816308ca 0xabe07f800b0986 0x1fdc5a28bc906a5 0x1e7c4128707102e) (w 0x213a15cc5a70c6a 0xecc05d42df983e 0x2eec23640bb856a 0xbe409a42f18dfe))))))) (q (q (q (q (q (q (w 0x4c0b3835706b2 0xcfa09ac42f0016 0xe8423f88cf083e 0x147a19fc0530116) (w 0xb0427c815d03b6 0x2bac0ce8a15128a 0x16cc02980110026 0xe5c1b983750b5e)) (q (w 0x76e07f88ed067e 0x84219fc0b11745 0x19bc30d841912ca 0xd8458d85cf0b4e) (w 0x3241ab82f9062a 0x16cc19f80bb013a 0xdd41bf807f0032 0x76c03383b706ce))) (q (q (w 0x23b41cb8337003e 0x2ee23f801101fe 0x7c05d82bd15c1 0xb41bf807f066e) (w 0x2ee07f88ed072a 0x19bc20c81f70761 0xbe406185cf0c56 0x4c33e8357013a)) (q (w 0x11fc2d9804f1746 0x2bd41bf83970176 0x7c0ed806711da 0xe8205dc0ff066e) (w 0x3265d1808b015e 0x1c5a0fbc47f0176 0x264458986f5133a 0x19c03f85a70c36)))) (q (q (q (w 0x642d98337003e 0x2ec1ba81db03ee 0x29f205dc08902ce 0x322019c03315c6) (w 0x15435f81d101da 0x1ec00e80b304d6 0x17ac2ef860d0baa 0xb941d780690bde)) (q (w 0x83c098816b03de 0xec4389809b0132 0x19ac31a85e30c36 0x206c1e985ff024a) (w 0x1d841bf807f167a 0x1e543908229101e 0x15620d8958803b 0xcdc00f8b0d0039))) (q (q (w 0xb200ec0bb0112 0x240a00ec01d0116 0x2cfc0b383d306b2 0x2ec1bf807f005a) (w 0x742d8808b00d3 0x58c157831480f7 0x266009804f0022 0x20f439881110c25)) (q (w 0x1d9415c409b8f4a 0xb544ee809b0f96 0xe5c2d582bb1146 0x3fc1ac8337003e) (w 0x253c57187e88137 0x7c04d839d0b56 0x30204dc359066e 0x253c076807d14d6))))) (q (q (q (q (w 0x67c02f82c10066 0x29bc4678aeb1312 0xd54034809b00ce 0x2ec03f8337003e) (w 0x13c0088055003a 0x107c03d80990026 0xce044808b062a 0x15615a83090735)) (q (w 0x24b45f581350e3d 0x6433d88f907a6 0xd6403485ab1186 0x154019830f06aa) (w 0x22c016804f0026 0x2241bf807f003a 0xc5200ec01313c6 0xabc26183a108c6))) (q (q (w 0x58c1ab808b0022 0x198a019c04f0026 0x200c393892d127e 0x25438f40559026) (w 0x18541e984190422 0x173c2d48a9f0cde 0x33c04e80550222 0x19c06a8337003e)) (q (w 0x123c27c89ad033a 0xbe41bf8337003e 0x254210405586ae 0x7c26782bf0382) (w 0x7400c80bb066e 0xcdc00f811f0112 0xe84016837f00fe 0x1432034c08b0736)))) (q (q (q (w 0x107c067407b8382 0xb4019805500d2 0x13c009808b06ae 0x35405d807f0022) (w 0x76044801d0032 0x15e42be855105bd 0x169c2128b108067 0x1a4c00c4055909a)) (q (w 0xaea034c28d040a 0x3fc476407d81fe 0x26607f8a08812b 0x12e204dc0ff1139) (w 0x3fc08340b381fe 0x30607f8a688177 0x137a064c0ff0899 0x3fc58440ed81fe))) (q (q (w 0x47e07f89be820f 0x112a092c0ff10a9 0x3fc4d1413581fe 0x74607f8b7882c7) (w 0x15c20edc0ff150d 0x3fc57641f781fe 0xabe07f83da840b 0x238a0dbc0ff036d)) (q (w 0x3fc0b942b981fe 0xaee07f88a282e7 0x148a160c0ff1511 0x3fc0d742d581fe) (w 0xb9607f83ce835f 0xb2a184c0ff0975 0x3fc04842cb81fe 0x3fe07f868e8123)))))) (q (q (q (q (q (w 0xeaa0e6c0850399 0x280218ac2a70552 0xaa415286e5029e 0x1c6219fc7a70506) (w 0x745ff436787de 0x29e41a4436d8c9a 0x173c5008653028e 0xdce15482a50546)) (q (w 0xdca1bac5ad0fa1 0x16c43e74373850a 0xd241a180590dae 0xa9415185cf0ca6) (w 0x67c0da86f7050a 0x354521405986e6 0x1f3c11586d70422 0xd40c381890b62))) (q (q (w 0x2804329861b0692 0xa941518a770b4e 0x8044c582850552 0x1f0a02cc7c100b2) (w 0x159408489bd06de 0x29dc2d38a9f0c36 0x80415382a31316 0x6bc3074187850a)) (q (w 0x131431c8298835f 0x29341158187030a 0x27143e787c70aca 0x16d431586c50c36) (w 0x169c2e48a010b62 0x138415482a50186 0x8044c58059050a 0x61e1b687c2830b)))) (q (q (q (w 0x16b43e881af0309 0x61602c81c103ae 0x1f1a0d7c0c106d9 0x1f443e28299948a) (w 0x16b43ad83438b6a 0xaa41528a01028e 0x6160c28285054e 0x144307852d12a5)) (q (w 0xf9c1f6818686e7 0xc544ae86c50af6 0x1f1c3e8822b0aa2 0x16c42da85ad0f9e) (w 0x21438c418780b2 0x6160c38184872b 0x1c642ee822913c1 0xe5442e866b0c36))) (q (q (w 0xcfc14284e100a6 0x1f0a0c3c059030a 0x61419f8187023e 0x9b4389405980b2) (w 0x1b143138718823f 0x4cc048418592ba 0x285c221409188c6 0x15ec262854f0b96)) (q (w 0x23e430d86c50cae 0x8ac1f683d10cd6 0x16c42da87cf0f8e 0x1f2423182a70546) (w 0xd0a0c3c7c300b2 0x64c04885ad10e6 0x80415382a5030e 0x1c62048c0590f92))))) (q (q (q (q (w 0x1f44136842f00b6 0x16d42d687cf0f8e 0x13a43e282830b62 0x80402c87c908c6) (w 0x1c6202cc0910f4e 0x1640c3405b977e 0x1f3c20a87d080b3 0x1642d885ad050a)) (q (w 0x61202cc2a70552 0x1c62048c3150aa2 0x1f1c2d887cf07fa 0xd7c37b41858b6a) (w 0xea4297821b036e 0x12ac27c84f30f82 0xbb424689db05d2 0x2b421480c90892))) (q (q (w 0xe6415282a315d2 0x22b40718718815b 0x1f1405687a704da 0x1cec15382a5148a) (w 0x16c40c287d108b6 0x2b62d685b50f8e 0x29143e283990775 0xa9c15280ad091e)) (q (w 0x1f442da87c70b62 0x27b41e840ad8b5a 0x2b43e183ed0193 0x1f1c3e8822b0122) (w 0x16d42d682850f9e 0x16415382a30b62 0x118c5f840598f96 0xa9c151836e8123)))) (q (q (q (w 0x144167809a815b 0xbd42f880ba8137 0x118c334815d0ace 0x4fe09f8098830b) (w 0x3220c3c5b50f95 0xf42064c2a70546 0x6de2d488f706ce 0x88c018845b06e9)) (q (w 0x2ac1f381210e76 0x2340fb856307ca 0x1f1c02c878d0732 0x7e2090c7cb030e) (w 0x9b402d421b815e 0x22410d87a70506 0x1f44056866b0c6a 0x1f1c2d885ad0f9e))) (q (q (w 0x1f0c02c878d030e 0x66a02dc7cb0242 0x414c40ad8366 0xa942d687d10b6a) (w 0x1f2c02d87c5054e 0x19041f380c48003 0x35407386f706be 0xa9415188bd019a)) (q (w 0x16e02c878d011a 0x27e400a820707c5 0x2ac054812183be 0x1643c6808d0002) (w 0x169a02dc05b0533 0x14c3b881a50ede 0xd402d801f0f82 0x39c37b80d5117a)))))))) (q (q (q (q (q (q (q (w 0x1e340468299019a 0x7c0db405b80b2 0x1f0c15382a3066e 0x3243e141b780b6) (w 0x16c3e1836700b6 0xba6073896e8533 0xd9c327835f0dee 0xa1c3d387710152)) (q (w 0x6dc3e082990506 0xa94151805b0f86 0x1f2202dc7c7054e 0x114c0a3815d09e2) (w 0x199c3e586f70d46 0xd9c32783d106be 0x1e9c3b88c210f86 0xa8c141801f050e))) (q (q (w 0x1e3415382a9054a 0x32606481b780b2 0x415382a91349 0x3261b380c88003) (w 0x1f1c0db81c10001 0x9dc1ba87ca8003 0x410e8223115a 0x6dc06487c3011a)) (q (w 0x1e3402d873b01ba 0x60c387c700b2 0x2c0c158839b0165 0x16d42d982e701da) (w 0x1662d7836108c6 0x148407d801516b5 0xcac21685b508c6 0x16bc2d9846300b2)))) (q (q (q (w 0x16cc31480b280b7 0x2b52064c5af00b2 0x118c06482b505a2 0x16d4277405980b2) (w 0x16427b85af056a 0x12f202cc0c900b6 0x46c056405b965e 0x3264ad87b8815b)) (q (w 0x15f42bd85530ce5 0x3ee0a3832a81bb 0x34a08dc0af15f9 0x6de04581878082) (w 0x2ea14cc92b0689 0x57448a89890752 0xa9602781068547 0x2122153c0e7181d))) (q (q (w 0x1e7a154ca7b0ca2 0x1b5a158c2870d9e 0x211c3cf870701ca 0x5bc0d1850e85db) (w 0x6840f285c6862b 0x2dc26a88ad017e 0x407182290db2 0xcae06b864a816f)) (q (w 0x206a06fc0df0489 0x1e92122c9091102 0xac21786e70a62 0x202c2988792867f) (w 0x2a9c1468245067e 0x3b428984d905f2 0x164402c84cd098a 0xe642c180ed0b5a))))) (q (q (q (q (w 0xd841f2812906fe 0xc7c1f38309099a 0x17e416980b9083a 0x10c440340ed88c6) (w 0x47c3dc424588f2 0x47e424879f108e 0xb4c173846907c9 0x26e4456428d8bf2)) (q (w 0xec2dc4309850e 0x9743dc403b8002 0x64418fc1470496 0x1bc0f280970076) (w 0x84410686d70382 0x1e7c22f88471372 0x18543f088250eca 0x9942fe88e70b52))) (q (q (w 0x99418f403b8612 0x14fc40b431f8382 0x34440380eb082e 0x34219fc307122e) (w 0x8c010833f01ce 0x12418f83330b72 0x1724497820b106e 0x26e4108807f00de)) (q (w 0x7f40f2809708be 0x209418485a90c2a 0x211c3cf81830dae 0x2122010c0010eca) (w 0xb642bb40238b56 0x30aa037c4c7095a 0x882064c2830192 0x48c45941e5869e)))) (q (q (q (w 0x7f614182850f16 0x7f404481e5043d 0xa14141878b0806 0x7f61bf845c83cb) (w 0x1e2c0f2811711a9 0x45e45982850506 0xa1414180c90f15 0xa0c0d981168507)) (q (w 0x22f208bc1e51166 0x87c2a08595001a 0x45a0d9c117011a 0xbd43c041e5922e) (w 0x16443bb83870ba6 0x2d640ed81c103ca 0x7c0848089043a 0x1dfc0d98775022e))) (q (q (w 0xf346058491050e 0x76e2a081168367 0x76a0f2c6610ef1 0x45a0d9cb5d0366) (w 0x322002c089000a 0xa1c2c881db8b5a 0xc42d78a748507 0x1414142858366)) (q (w 0xb216cc117015e 0x1a9217ac1b30062 0xd0218fc01f0602 0xdfc192433385b2) (w 0x23e41a48a2d05f2 0x1e2450986c51252 0x1e1c14180c90b5a 0x88c0ad8a5d047e)))))) (q (q (q (q (q (w 0x45c0fc81b3176e 0xa1c3bf82c305b2 0x1dda192c01f05ea 0x1e04242831f0626) (w 0x51c0d98031066e 0xccc04481f9006a 0xb6408b8005050e 0xc7e00f82f50586)) (q (w 0x29741f8823f0f0d 0x1dfc18f815b064a 0x6cc5db82f5022e 0xa1c1998089006a) (w 0x119402d431f800a 0xc402b8a0d02b6 0xa1c04481f90366 0xc7a02dc2d9022e))) (q (q (w 0x6cc08b805b12e2 0x16d40f2405b85b2 0x3540c380c90de2 0xa0c48b80cd006a) (w 0x297411f878707e2 0xa1c3bf82c3176e 0x85c4b8801f05ea 0x45c16c805b04c6)) (q (w 0x277c45f40c98366 0x3541a481870caa 0x34c06682f9006a 0x3240c085150a02) (w 0x98c130821704ca 0x16ec24881b30446 0xb0c16c811700b6 0x7c17a82870efe)))) (q (q (q (w 0x1ddc14284e28193 0x7c19b83130b22 0xbd416c81b30062 0x45c2dd82870f02) (w 0x3243bf805b05b2 0x98c08b401f850e 0x34c59281e68193 0x85c00f8057141a)) (q (w 0x16ec01882870192 0x45c0d982d900b6 0x5d4160401f800a 0x3240ed859110ca) (w 0xb6400f8215000a 0xa2408b82870366 0x110a00fca1d000b 0x1d8a018c1c10a9e))) (q (q (w 0x16e07780f51796 0x1aea064c2b70fe1 0x143f488b706be 0x5d600285ce822f) (w 0x188a0c0c0050b4d 0x436941b3800a 0x2ec0e8870883b7 0x7964f78ad283a3)) (q (w 0x3b400882d306c1 0x10bc5ea802a8023 0x51c4dd402b87ce 0x212432e8a010a7e) (w 0x1440383010056 0x197435189968057 0x2124423853b0bfa 0x205c2d784071372))))) (q (q (q (q (w 0xa3417384830056 0x20fc1ff88070602 0xdfc2fc83e70022 0x14169808b07ca) (w 0x1f8402781248057 0x22b2015c08b0056 0x78a092c005060e 0x1744468829b025e)) (q (w 0x1caa097c0050c6a 0x132a0f1c74d01ae 0x29ec55041e78d3a 0x8241eb4215902e) (w 0x2122104c0050cb6 0x1446642178c62 0x98e242883e84c3 0x11aa141c2970ce9))) (q (q (w 0x37a06cc53f01b2 0x16bc42440df8452 0xa1e01a876e850b 0x36640b8a7b01b1) (w 0xa262838547048d 0xa3600281110399 0x63215bc0050a75 0x140c5418d800a)) (q (w 0x64600281908317 0xa7214fc005053d 0x14107429d800a 0x8460028210841f) (w 0x83214dc0050535 0x14109420d800a 0xb0600284768427 0x1202169c00508f1)))) (q (q (q (w 0x142b542d9800a 0xbd60028a4485cf 0x12fa183c0051495 0x14328431f800a) (w 0xcce00284d4864b 0x30a19fc0050a39 0x142d440c3800a 0xd0e00285c88683)) (q (w 0x17121a2c0050bf9 0x431e43498002 0xd9e000890e869f 0x16e21b7c0010c85) (w 0x42de43758002 0xe6e0028960872b 0x19a1cec005128d 0x140354067800a))) (q (q (w 0xe86002860080d7 0x1a421d4c0010cf1 0x1436643ab800a 0xd4e0028352875f) (w 0x6a1d8c0010ae9 0x143a3401b800a 0xede002854c8767 0x4321ddc005177d)) (q (w 0x143fb410d8002 0xf360008a18877f 0x21321e7c0050d55 0x421e43d7800a) (w 0xff6000877287b7 0x116a0b8c00102e1 0x405143ff800a 0x100e002858e8147))))))) (q (q (q (q (q (q (w 0x221a20ac0051101 0x142284419800a 0xa3e002828e8837 0x170a212c00512d1) (w 0x41fa442d800a 0x10f6002869887eb 0x1afa0c7c001031d 0x145954445800a)) (q (w 0x112e0028a388893 0x26ba226c0051401 0x145384451800a 0x11de00287e888b7) (w 0x23c223cc005116d 0x1455e447b800a 0xde6002837888fb 0x22b2240c00514e5))) (q (q (w 0x1448c448d800a 0x71e00281c6893b 0x2fa24fc0011549 0x1403c40bf800a) (w 0x82e002820a80f3 0xe8a251c0050a15 0x1405a43a3800a 0x80e0028202816b)) (q (w 0x5b2070c00501c1 0x10220b6c001000a 0x1407c4409800a 0x41c440f98002) (w 0xe2600283b88003 0x1e721dcc0050841 0x141964421800a 0x9660028258865b)))) (q (q (q (w 0x1c4a02ac00500a9 0x1457044b9800a 0x12f600286088977 0xe1225fc0051369) (w 0x142a14385800a 0xd460028350898f 0x168a08ac0050229 0x1434944cf800a)) (q (w 0xe0e002838289ab 0xaa20e6c0050399 0x1422c42a9800a 0x2de00280b688b3) (w 0x47a122c0050489 0x1401d411f800a 0x1600280208077 0x842010c3250045))) (q (q (w 0x19c22f81810c36 0x8a40c980238f3e 0x11d401d44d78f3e 0x110c3a680d70b2e) (w 0x1c1c0e0848311ca 0x117c4ce820d0966 0xf8c15e819300ce 0x20dc11484d700fe)) (q (w 0x186c061862b0f3e 0x11d61a086a10302 0x46a26bc0a90b75 0x64c1d0411b8c8e) (w 0x1514221879f0382 0xd0415b86150a9e 0x20dc11c83e7091e 0x110e472874c8743))))) (q (q (q (q (w 0x136639580d70a06 0x15642ab82750751 0x212420a82b7091a 0x1d9407688370b5e) (w 0x8e404c831707ce 0x13643958407108e 0xac1d088468133 0x26439584070236)) (q (w 0x13f416784748133 0xac04c83e301db 0x1caa04cc11b0e56 0x46c1f1802b01da) (w 0x914221898c81db 0x46c07683e70366 0x91604c834b102e 0x28dc002809b00cd))) (q (q (w 0x91419b82410056 0xd2c07683e70042 0x46c4038099102e 0x8c0dc8944800b) (w 0x2c015872b0452 0x1403f811b0026 0x2e19b82410f3e 0x1fc08d802b0045)) (q (w 0x860c989b9000a 0x209440b80b70e55 0x1fc08d88070eca 0x64c033879f000a) (w 0x842d9800b0fc2 0x1b2002c005011a 0x64c1e1400b88c2 0xae42981248043)))) (q (q (q (w 0xd4a036c43f0735 0xe414c409986b2 0x3b62ee80668137 0x46e0d280390319) (w 0x25343988bdf075d 0x1efc0fc821b0152 0x994246424588c2 0x20742da88488533)) (q (w 0x11b2122c089048a 0xd64075881d129a 0x2492030c06300c2 0x18438681a50072) (w 0x12c403380070212 0xbcc04487e7136e 0x135c0ec875b006e 0x5ec14d863311a6))) (q (q (w 0x5dc0ad855f04ca 0x18bc2c083e2800f 0x12c405384fd0a8a 0x8fc11e8911000e) (w 0x86c1118249048a 0x7e2003c5410112 0x15fc3a940398112 0x1e00380390152)) (q (w 0xe63fd8beb0add 0x1863fd8731010a 0x48c0ce82cb0335 0x2d2c27d8067006a) (w 0x1fec1af807f003e 0x7e01c80610f4a 0xccc0ba85330281 0xe61178085093a)))))) (q (q (q (q (q (w 0x1f9a026c04d00cd 0x10c2f040618602 0x18e0ca870c8087 0xa6c12882230431) (w 0x1cc411c884e8283 0xf4c54f817482b7 0x866047810682ef 0x34c23f8b330161)) (q (w 0x86e027808901a2 0x9420a9c30502a5 0x157211ec24f004a 0x1214134888f0d6a) (w 0xefc1a28341087a 0x209441f86d705d6 0x118415f423f8eca 0xb3e231854a848b))) (q (q (w 0x17445898293049d 0x7241a081810c2a 0xe6e4698456860b 0x5b613b816d077d) (w 0xe861618adb02e9 0xebe3958a970565 0x1e7a1e1c61b0301 0x12a429c440792ee)) (q (w 0x2f7445a87168887 0x19cc2bc44618f7a 0x7ec0f9845c88eb 0x9f613e806683e7) (w 0x14e41ba849b0b7d 0x3c40e48149029a 0x5240a683cc88bb 0x6042e8825110ae)))) (q (q (q (w 0x1276284821088ff 0x1f2254c1090425 0x81c1f242c98592 0x16d4281420787c6) (w 0x5ca18dc31b0616 0x4f60cd819d027a 0x1f20b9c9f30c6d 0x114c033419d9406)) (q (w 0x9c61388b9288a7 0x19a26bc5510d4d 0x39c25b44d9836a 0x1924168836a896f) (w 0x94013844c86d7 0x9e0ab8066804b 0x19a064c2c30191 0x10140334157922a))) (q (q (w 0x13761368260880b 0x19a1dec1c10779 0x106c03342d785ae 0xa8e15180668837) (w 0xcca0c2c18500cd 0x114403344df9636 0x138e084821088a3 0xd74096865906cd)) (q (w 0x23dc46c81e9086e 0xd041a282d30366 0x556148815483d3 0x187214ec6b30539) (w 0xd9e1a18987080e 0x18ac17581550329 0x10de1a188df0186 0x4ba08ac5f70229))))) (q (q (q (q (w 0xd24345412f8342 0x9b455744e98916 0x13ce5e1882c89df 0x1232195c2390655) (w 0x13de2d6822313e6 0x10ca23ac27508e9 0x271c3f3443388c6 0x13ee3d487e50f1e)) (q (w 0x1ef44aa831f0f7d 0x1ebc57289f48a0f 0x143e17080dc8a17 0x12a289c26d0919) (w 0xdb4016404b836a 0x4fa0dac3e707da 0xcca09fc36d059a 0xb360e486370526))) (q (q (w 0xd6e1ad843b08d9 0x171c1fac3f5093d 0x1e92118c35b0462 0x1ef221dc2eb0dae) (w 0x9cc23a446d8dae 0x141c24686c507f2 0x15444aa87590186 0x16b423687bd0f7e)) (q (w 0x1232236c78b0f5e 0x10cc03344759212 0xb3e1cb82ce8867 0x1456061862b023d) (w 0x13b41b783f3093d 0xb842bb436f86b6 0x9b41d140938126 0x105224fc5ad109e)))) (q (q (q (w 0xe3c20a451d8ce6 0xbac136812e8a3f 0x1ee4412884917a6 0x1e43fe412f8302) (w 0xfcc1fc817080f3 0x1b5421784bf064a 0x5bc27541718186 0xd3c354414b8296)) (q (w 0x58e0b1835482df 0x4f21f9c5ad108d 0x48c4a5821f03aa 0x2e2a047c067011e) (w 0xdba09ec41306b2 0x2ae403341d58692 0x126c24c8598843f 0x20ec356880a8693))) (q (q (w 0xd840098b2e87f3 0x210a094c1290b96 0x1caa209c823086e 0x1376424849989ba) (w 0xf841f183930591 0x42457984148593 0x7c60f887e489d7 0x1f201cc0390e2d)) (q (w 0x148e23182cf0266 0x12be24b8495095d 0x13a2295c5db06ad 0x9bc34040f581ea) (w 0xe542eb41c5838a 0x27c5b2403f807e 0x14c43a85dc813f 0x5c62a8817080a7))))))))) (q (q (q (q (q (q (q (q (w 0x1efa137c38705e9 0xd321cac7ad0a16 0xacc39044e986b2 0xa2c05c80d08a17) (w 0x1f944f583708a5b 0x2124050874c8a5f 0x5d433787b9100e 0x30c36a81810ba2)) (q (w 0x1a24244844c8143 0x7a41d883390586 0x13b421083ed06e2 0x6ca0f4c17511a6) (w 0x8bc34d43399616 0x216a298c80b0e3e 0xc7a299c3e706da 0x121c29e453b967e))) (q (q (w 0x1cc436e880c8a83 0x11e408b86b88a87 0x5160a28750822f 0x14f41bf8b850899) (w 0x1062226c3410d6a 0x15163df873917ba 0x1bd43d48bdd01c1 0x38439e45478e2e)) (q (w 0x38638786ef1846 0x152e496879b0e35 0x3845ef843f10d5 0x14cc59f40e188f2) (w 0x213c22a880a887f 0x7041c044558f7a 0x2cdc01c87bc8703 0x5640334039805a)))) (q (q (q (w 0x5760ae806682b3 0x19a091c12300cd 0x49c033405180a2 0x46608c8066824f) (w 0x19a0cbc19700cd 0x60c0b0419b8336 0x11e023806682c3 0x19a0d8c1b100cd)) (q (w 0x270c03345339382 0x146e0c1851a8a9b 0x19a2aec93700cd 0x60c0bc455f955a) (w 0x159e58e806682f3 0x19a2b5c8af00cd 0x1684033456f8d86 0x15d648d80668ae3))) (q (q (w 0x19a2becb5d00cd 0x1b8c033437b86f6 0x16065b080668aff 0x57a2c1cb5f00cd) (w 0x2ebc033415f8306 0xabe15780668b1f 0x1a0a0f0c1e100cd 0x107403345918306)) (q (w 0xf761ee8066883b 0x19a2cac96f00cd 0x273403344a7894e 0x168648580668b33) (w 0x19a2d1c8cf00cd 0x2a0c03345a792b6 0x12060c184808b53 0x19a2dcca5500cd))))) (q (q (q (q (w 0x60c10545bb94a6 0x16f64ec80668417 0x19a2e1cad100cd 0x25ec03342cb8596) (w 0x6b60d680668b8b 0x19a039c07300cd 0x6e403345c995d6 0x6660cc80668373)) (q (w 0x19a25ec4bd00cd 0x1adc03340ff81fe 0x64e0c980668b9f 0x19a010c02100cd) (w 0x2b4033437386e6 0x174e49a8066815b 0x8a174c2e900cd 0x10c03340238306))) (q (q (w 0x17563ec80668087 0x19a048c1830121 0x14ac033405380a6 0x40e08180668307) (w 0xb2025c04b00cd 0xc6c01c40678636 0xfbe1f784d48073 0x1eb41c3892d0e2d)) (q (w 0x2d9423144d58f5e 0xaf4275452b8906 0x175e22e824e89d7 0x7042a781fd07a5) (w 0x306c19f8a11010a 0x2a7c06186c5005a 0x11ba0fec72902ea 0x540738c0510be)))) (q (q (q (w 0x67c1bd819b01a2 0xa7e315867b053e 0x10f4084819f0335 0xf4e0c0861b132a) (w 0xa7e061829f0249 0x9fa237c0510456 0x19ec09a82bd11f2 0xc3c09e8859135a)) (q (w 0x11bc40b413587da 0x39c521427f8696 0x82c09280230092 0xd2c13f822b0402) (w 0x9ac001427f908e 0x13414f881688df 0x211c1a5822b053f 0x9fc100803a8bb7))) (q (q (w 0x9fe40b86710bb6 0x1a840e380f51749 0x3d60c083410c36 0x6ca0e3c5ad04fd) (w 0x2ec1ac81ff06ca 0x5408c857f02c6 0x42412185650382 0x186c132819b0ba6)) (q (w 0x1b5c0c0848d033e 0x144115827f0402 0x1a2c24589848233 0xd542e38995057a) (w 0x68c30d86a104ce 0x12341bb80490342 0x1c3436b81810682 0x20c441e86870222)))))) (q (q (q (q (q (w 0x58e11587bf0ed6 0x27cc59984b70729 0x30c24683770cf6 0xcdc34386f51306) (w 0x138408c81630a26 0x466115827f038e 0x1bd420a84b715c9 0xdbc19681a90992)) (q (w 0x30c246867b13e6 0x1ed43df87a90dae 0x58e11587590f62 0x66c1f380151605) (w 0x12dc5a9804d0366 0x195c26486068353 0x99c0d4802d003e 0x67c0b586c513e6))) (q (q (w 0x20f436b80c3091a 0x8ac3b588310fce 0x7e0e3811902c6 0x7a0b5c4b70e05) (w 0x4640b1822b0a26 0xf342b2401f838e 0x20c441e8ac10222 0x18ac30d826d09f6)) (q (w 0x60424681a10346 0x58c00f86d70186 0x46411581c70402 0x1ebc289881c803f) (w 0x7e0e3822b003e 0x27412684710195 0x1024125847e8233 0x1594108807f0232)))) (q (q (q (w 0x60420a861b0992 0x1efc418883d0222 0x11fa0b1c22b01aa 0x84403f81a98232) (w 0x60430d81110aca 0x7fe11583510346 0xb8431d84a30259 0x1d8c339832105b6)) (q (w 0x155c2ac81a103fe 0xadc1a88a9f092e 0xfb40ba8415063e 0xe42121c26d0456) (w 0x122c04383a71586 0x2e941ea83d10af6 0x18444478a9f0d8a 0x7a126c6170c32))) (q (q (w 0x5452f432d8ce2 0x11c3eb819b06ee 0xc2c449844b09b2 0x204c033831b081e) (w 0x204c40e826d03fe 0x35419687af101e 0x7e13f81c7003e 0x1ef44c88513109d)) (q (w 0x7c40d8671038e 0x1fc0d181a8803f 0x186c1088351041a 0x16bc00f41a98302) (w 0xc6018820c838f 0x47c196c5b5003d 0x71c10080c30c56 0x4c45c850286cb))))) (q (q (q (q (w 0x35400f805101a2 0xebc033439186ca 0xe440ba8a9f06ca 0x20f21c8c01f0b6a) (w 0x2c4c08883c7110a 0x100c3dc89950392 0xd0435a81810c36 0xd44125818a878f)) (q (w 0x83430289dd0f72 0x62e0c0861b0222 0x1f82024c0491175 0x464204814d01ea) (w 0x1fc0c580490f72 0x7c088820d0422 0xf1c0c0861b01aa 0x71c1c884e10456))) (q (q (w 0x16d441b836500ce 0x7e1968847003e 0x125429c40498b56 0x10dc42440f58936) (w 0x4661a086b501ea 0x1441e984371769 0x1ee402484dc8317 0x71e04e84bc8093)) (q (w 0x92e06a80510b46 0x1502196c5950615 0x16fc1ba868b0716 0x12643dc43658b8e) (w 0x7b437643919092 0x29fc0238a6483db 0x20321e3c0d50616 0x122005c81d0016)))) (q (q (q (w 0x12600f85b30696 0x1ad40e480f50315 0x16c4024418b8682 0x2c4578401f803e) (w 0x1a1c031404982ce 0xf4e07489fa80c7 0x99c09580ef0229 0x123421e899504d2)) (q (w 0x1ad407a81810c36 0xa7208ac1c90682 0x89c11281550ed2 0x3d421b81150456) (w 0xd0431585d10d6a 0x4ae0e486030302 0x7c25284e10f72 0x19c19f82be82ab))) (q (q (w 0x71c2ca429d8392 0x35414e88ab008e 0x5520e3c1550802 0x1fc2ea429d8072) (w 0x724115833307ab 0x3541ea440381aa 0xf5405182cc87ab 0x202c5b284870d12)) (q (w 0x13841e984030ed2 0xd0435a8067094a 0x1fc2c180708147 0x5fc0e4822b0666) (w 0x71c0aa801f0146 0x2e2c3d440a3853a 0x10bc1ac835f0f5a 0x1bd45ee84610d2e))))))) (q (q (q (q (q (q (w 0x25543de87af096e 0xba461941558402 0x1eb45c580ab0f52 0x224434b842f06b2) (w 0x1ebc0aa802d15ca 0x55610089550f7a 0x5544f9806d0e71 0x25542d687bf0aa2)) (q (w 0x28c10087af0f7a 0x556469887e80db 0x7c27084a50255 0x13641ee406d80da) (w 0x28c00f806d0616 0x1b42da80a280db 0x205c4ee82ec80db 0x28c25b81248147))) (q (q (w 0x28e036822b0402 0x8ac05182b10059 0x1ee40e4806d0402 0x16bc08f40a3908e) (w 0x1ee410086030c56 0x6240c740a38146 0x2741778257052a 0x265407a80ef1532)) (q (w 0x186c35a807f010e 0x19c0c083410666 0xe4051412b8392 0x174411d85608073) (w 0x5fe13686350c36 0x1b4115812b0071 0x5241b240398146 0x93c0c7c23d0313)))) (q (q (q (w 0x89c11285d10d6a 0x4ac0c083410526 0x1ef43b4882d0392 0x138405180670072) (w 0xe6036801f094a 0x7c252820108d9 0xcc28784208147 0x1c3425b802d05be)) (q (w 0x6844f9881d0ed6 0x16b425c89c7156e 0x1b4252822b0dae 0x28c30186c50c56) (w 0x127c40d4033803e 0x28c301862b0066 0x16b401c40338072 0xcc2da80388147))) (q (q (w 0x71e1bb8a5e8067 0x141a102c0ab0409 0x8ee18d8ae50b5a 0x63a14ac22b0255) (w 0x9b43188227044a 0xa543b4884f0256 0xd042e886b501ea 0x72403384e10302)) (q (w 0x1294100823b0146 0xcc01c806d003e 0xb5a019c0390b6a 0xcc00f84630b5a) (w 0x684133851c8073 0x1b5c24687650b12 0xb8420a406d8456 0x1b440b85890842))))) (q (q (q (q (w 0x1294036c22b005a 0xcc01c80110b5a 0x16bc1f9889f003e 0x118c21982d68073) (w 0x129403687b88147 0x7c01980a30022 0x1344546418f908e 0x195a11dc4630a46)) (q (w 0x20743b58421071e 0x6841ca826d04ce 0x1b5c33d86c5091a 0xb425280c30456) (w 0x63c11d80a30022 0xe4100801f0066 0xfac1f483fc852b 0x12fc175848d0daa))) (q (q (w 0x213c13680c3064a 0x1ef43b4882d1036 0x8ec14a880b0dce 0x28c008802d031e) (w 0x80400f80330072 0x1f44f38510831f 0x5e420f830d0172 0x63c02c82cf0166)) (q (w 0x7c23180390146 0xc201cc0330402 0xc60c082b70c36 0x105408484c50b95) (w 0x8ac59f84630062 0xcc00f80390636 0xc4338881a8063 0x63e2d780318072)))) (q (q (q (w 0x2cc0bc841f1745 0x28c0188059059e 0x118c01c80d5031e 0xc600f82010066) (w 0xce09284b70e0d 0x16f201cc5ab0061 0x2744f982e9037e 0x1ee40e48257049e)) (q (w 0x16c45b181e1028e 0x6042e88039003e 0x16c4290815f0062 0x1072059c0310072) (w 0x2cc18685170a36 0x2744ab40b3803e 0x1ad40e482570a7a 0x13e43dc81258682))) (q (q (w 0xf7a0afc483028e 0x153c1bf858b096a 0x2c4c29c853d0446 0x60430d84830392) (w 0x1ee40c7c3410d6a 0x304164807f0166 0x4920f0c01f0062 0x173c241814709f2)) (q (w 0x1172092c01f0f72 0x155454a86310346 0x14e4061862b1092 0x1ad40e4853d0716) (w 0x89c2eb423b8682 0x17440958293044a 0x7241a086b50302 0x72429e838b0476)))))) (q (q (q (q (q (w 0xd0435a81250f72 0xb405984830072 0x49601885b103c2 0xc34059815f0a01) (w 0x101c29e415f824a 0x2b341bf83410d6a 0x2cc241820102be 0x2ce01885b1024a)) (q (w 0x1ebc3df826f0f59 0xe4270818a824b 0x5d454f84d50496 0x7c0d7802d0166) (w 0x2e740c7415f8062 0x120c29e837f0182 0x62e1a086b50392 0xb41c384371019))) (q (q (w 0x1384241853d0316 0x1ad407a8039003e 0x23cc01881c90682 0x57c05987b90072) (w 0x27405c80ce8317 0xc4427f814704ae 0x63c29582f6831f 0x2cc00f83410d6a)) (q (w 0x19c06a80390a42 0x57e0af818b0802 0x13843dc81c90231 0x27417741198072) (w 0xe7c136816505d2 0x18c20b2c80d0ffa 0x594295800b01f6 0x72403383410d6a)))) (q (q (q (w 0x7c0af81190802 0xe42005c0b30072 0xaf425d40fb8072 0xbe4065835700fe) (w 0x260c2128125013a 0x1eb4072842f070e 0x35419b87af0f7e 0x3c40c440cb80ce)) (q (w 0x894113824f047a 0x1ad407a812b0526 0x19c0c083410ba2 0x3ec06581198392) (w 0xe400f84a509c2 0x68c11281ec8197 0x5fc21787650292 0x212446d863105d6))) (q (q (w 0x1ee40e487e1100e 0x60401c84e1102e 0xe606580c30cf6 0xe4065c1190f71) (w 0x7c25284e10016 0x2e01885b10166 0xe601885b101f5 0x2c00f81590b9d)) (q (w 0x7c25284e10196 0x16cc01885b10072 0x118c296400b8062 0x3ec06a800b003e) (w 0x18da005c0310b62 0x15d404e80ab08de 0x3b4084821300fe 0x72400581810c36))))) (q (q (q (q (w 0x1394589401f80a2 0x95c04e857500fe 0x80400f85c3028e 0x7e00581810c36) (w 0x154c276814b11c1 0x211c11f87e1021e 0x30c33d837901ee 0xe9c1a189c50d42)) (q (w 0x20dc24285390a7a 0x205c0e483410d6a 0x12dc4c64031907e 0x7c2d580308073) (w 0x5ca00fc7b90016 0x12a2018c09d0156 0x1442ba80ed00fe 0x1d41ba40b38016))) (q (q (w 0x18dc11282270b7e 0x6540a5853d02a6 0x8fc3f0848504da 0x18ac3b288371092) (w 0x3d41a189c50186 0x2cc20983410d6a 0x72401881810c36 0x1d63dc800b003e)) (q (w 0x95c04e80130ae9 0x1442e18147128a 0x2ce03a87b90016 0x201c0508039097d) (w 0x104c10083671092 0x2c00f80750166 0xb3200fc8170f72 0x344067807f013a)))) (q (q (q (w 0x26341a3403981aa 0x179c01c8035008e 0xd0435a81750ca6 0x14c1e381c90636) (w 0x2c00f80d50802 0x20da029c5af003f 0x16cc08f407584c6 0x30c315820100a6)) (q (w 0xc40a140a1803e 0x8044dc80319626 0x14c3dc81810c36 0x7e00f85b30142) (w 0x7c18d820106cd 0x20fa00fc00b0142 0xa444ca40538016 0x72434081110c3e))) (q (q (w 0x18143dc8053106e 0x7e00f81810c36 0x16ac25289910229 0x1002029c01f0f72) (w 0x11c18540a18b5e 0x32e29880668167 0xa404384e7013d 0x19bc12b82cd12e6)) (q (w 0xe1c6188b6502ea 0xa61a086b500ce 0xa404e814309bd 0x60430d82010196) (w 0x16bc05940298392 0x14e02980a10072 0x1ee425289750229 0x2cc01c409f803e)))))))) (q (q (q (q (q (q (q (w 0xc401440398802 0x7c25282011372 0x1ee404f81810c36 0x27c01c85b300a6) (w 0x1b425b89dc8053 0x9ac3a688470dae 0x16ac25282010612 0x1ee4014801f0b5e)) (q (w 0x20fc0a78216803f 0xa43dc81c9003e 0xc6050801f8016 0x1994182809d0285) (w 0xc441f8bd30073 0xc600f800b0052 0x30c31585691751 0xc63dc80310016))) (q (q (w 0xc401cc14f0071 0xa0c01487b9003e 0x186c2e8801f0f72 0xb5200fc0290302) (w 0x6bc1b682b504f6 0x1fc27180ec8053 0xc741d683a88063 0x8044dc829e80a7)) (q (w 0x1a1c019806c813f 0x80442389b9013e 0xd2c13f84a50f72 0x80428a40338b56) (w 0x2cc01880d080db 0x212204fc0d50016 0xd2c3dc84990066 0xaca050c5af0067)))) (q (q (q (w 0x28403640b389d6 0xca036c0330b66 0x11c01840cb8b66 0x60430d80330b06) (w 0x8044dc85030016 0xc601985b300da 0x17cc24480250799 0x2abc0d081a3012e)) (q (w 0x80c02e863103fe 0x20fc5e9884704da 0x1ee400f88251092 0x6043b285d101aa) (w 0xc4005806d0142 0xc62d6801f8196 0xada019c5b5003d 0x12e45ee801b0b26))) (q (q (w 0x18ac10087bd12aa 0x1ebc01887bf0186 0xcc00f85b10037 0x9cc0d18a0480db) (w 0xa6c21e820d0422 0x60430d80c30c56 0x6cc02982d28143 0x99c5ef88f5082a)) (q (w 0x213c11584b904d2 0x8043b5881d107a 0xc406186c50c56 0xe8c40d405380da) (w 0x14c065c26d138e 0x16c403680c30c56 0x14e00f85b5003e 0x264404f406d8802))))) (q (q (q (q (w 0x14c0c0861b013f 0x213c16f816281db 0x6a207ac31b0062 0x20ea07bc0d50222) (w 0xa5c07b88130486 0x3d413683490406 0x30c36a806d01da 0x2c156806701aa)) (q (w 0xcc00f85b100a6 0x7c2da801a8067 0x2f7c28f81b28037 0x12e421d826904ce) (w 0x1dac40e884f0456 0x18ac01984a50402 0x32c00d80310186 0x16d400d80c30c56))) (q (q (w 0x16d404f401b803e 0x7c0c0801b0c36 0x105409883d680a7 0x732036c22d0216) (w 0x60430d822f0166 0x4b204fc175153e 0xc84339863b05b6 0x1b2c0f340b38342)) (q (w 0x84434a88a08197 0x10b417080cb0216 0x2ac05983510b26 0x60430d8605081a) (w 0x156432b8175153e 0x1b14115857b0aae 0x76c01f40b38186 0x120c0438319147a)))) (q (q (q (w 0x2a3410888a102a2 0xd44065810b00da 0x1eb425182e1114a 0x13142ac85570166) (w 0x39432b85070af6 0x1efc3d781a70f56 0x129410087590f62 0x181406186c50066)) (q (w 0x5d454f81810c36 0x3540188343138a 0xab402980670636 0xfe115801b0016) (w 0x22942e382ab1661 0x1a041a881c30342 0x132c155855a810f 0x99c2e3869d0d82))) (q (q (w 0x15ec036808704d2 0x20c440e82df0cae 0x8ac06186c50ed6 0x94000406d829e) (w 0x171c34580018912 0x68c557834901e6 0x9b4318805d0342 0x53c095806d0406)) (q (w 0xcc252822b007e 0x6042e880c30daa 0x14c033831b0062 0x9600d800b055a) (w 0x68c55785f30001 0x17401c80970342 0x1da45e8820304da 0x943de882d109e)))))) (q (q (q (q (q (w 0x174401984a5055a 0x6c00580310302 0x16c400f85b500a6 0x49c1624001803e) (w 0x1ebc09a84ce8017 0x1e7a00dc02d0f7a 0xb2c2c7401f8002 0x640448123043e)) (q (w 0x400c40258002 0x61c51d80b08063 0x9ac0a040338112 0x26b43a8801b002a) (w 0xb418780c7026a 0x30c3158af1013a 0x205c2db81810ba2 0x6e00f8089054a))) (q (q (w 0x28ec1058853108d 0x224578801b0162 0x86a00dc01f004a 0x7c044801b187e) (w 0x6e00f8af7009e 0x2774105863f157d 0x34461f80eb0f72 0x1ebc31f87428073)) (q (w 0xd6415d81b313ba 0x2ac1f3841f13fe 0xfec05e8a370b3e 0x2245788025020a) (w 0x1a340b782dc807f 0x20dc03a84c70706 0x53c129826d04d2 0x1084279831d0f72)))) (q (q (q (w 0xb440b83ed06e2 0x6c41f8039007e 0x30c362817511a6 0xd0435081810ba2) (w 0x2bc404e804f004a 0xe6423801f0112 0x4bc08e8585048d 0x24c40e08221043a)) (q (w 0x20fc24780010f72 0x224578809d0112 0x7c00d80250072 0xc8a00dc01f15ee) (w 0x135c1d982370342 0x9b40ca8a9500d6 0x13842d68039903a 0x6a01fc7611036))) (q (q (w 0x22415240538b6a 0x4f42d6839480bb 0x174016801b0f5e 0xc40ba88d30f7a) (w 0x1084513872e80cf 0x1b60ba88d306b2 0x213c38686bd0e61 0x1240a08a3b04da)) (q (w 0xd545c585ad002a 0x19c04e804f004a 0x6c0448af10b6a 0x6042e880c30c56) (w 0xbac46540498062 0x94024806d160e 0x16d4033805d005a 0x6a024c01b0062))))) (q (q (q (q (w 0x5b4001405d8b5a 0x1741ca87bf0156 0x1ec402987af0432 0x2bc404e804f0eb2) (w 0xc40ba88d30112 0x24c41e7838080a7 0x174421883d1766 0x123c1f683d106fe)) (q (w 0x2aa417c8175153e 0x540a0826d057a 0x1744016806d06aa 0x18ac578809d0302) (w 0x22401280490186 0xc4027821900a6 0x540a0826d186e 0x2bc404e806d06aa))) (q (q (w 0x13c10c802d0112 0x1744061862b0036 0x17602980310302 0x16d440e84ef1029) (w 0x274029805d0b5a 0x94024808915e2 0x6200dc0310036 0x400d804995ee)) (q (w 0x1c82029c4db0037 0x20741368551016a 0x6d427481b280bb 0x14a41a640678036) (w 0x19c423406d86d2 0xc400d806d102e 0x19c0008b0e80cf 0x8e41f882e680db)))) (q (q (q (w 0x212429a872b04da 0x16bc09f802d0f72 0x19c2da801b00ce 0x1d4048805880eb) (w 0x6e033801b004a 0x4ba029c05300d9 0x16bc00d80250002 0x19c2da806700a6)) (q (w 0x4024806707ee 0xdc00f85b10037 0xaa4403401b8036 0x13c0458106804b) (w 0x211c429829e8093 0x166111857c80a7 0x19e2d58849032a 0x1b603f8a7b0895))) (q (q (w 0x1ee4301862b00cd 0x14e018805300cf 0x1d644183bb0e55 0x5445e82070156) (w 0x180c3158847065e 0xc404681df0f72 0x1d651d8074810f 0x21c0168421131a)) (q (w 0xc442386030c56 0x2382043c01b0f72 0xd741df84390342 0xb4c18b88830e9a) (w 0xf9c06080ab0366 0x2fc17f83e3040e 0x1cac00a88bd0c56 0x1ee4029832f0c06))))))) (q (q (q (q (w 0x2340ef801b0fc2 0xbba00ac031010e 0x220c04e8a2d077a 0x28ec0c384b314f6) (w 0x1c1c03681df0212 0x1ee441b8a97156a 0x29dc54f86530fc2 0x6c01683410d42)) (q (w 0x14c018801509b6 0x1340474015902e 0x21e463829a80a7 0x2b1c4f9842905b1) (w 0x6741f380ab091e 0x158c0fb89f70a0a 0x7d404685ab0732 0x263431a8074811f))) (q (q (w 0x14c01684210302 0x1ee400a801b108e 0x1e7a029c0010f3e 0x14e029800100ce) (w 0x1d44ee842b0edd 0x22400d87b90c6a 0x211c0c080010f3e 0xcd4563406780a6)) (q (w 0x6740cf89dd0012 0xe6404783e514b2 0x43cf808d00a6 0x26033801503ea) (w 0x6c4c689dd11ad 0x22f203ac0530f72 0x1d415380410162 0x19c2d58849100e)))) (w 0x3ac0010f3e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523767),(1,1277980),(2,131955825270898),(3,1135009922716500082),(4,4868360206216364786069270698926112),(5,127558852665390),(8,129208120172658),(10,1080987068354420768),(11,117661637238967),(12,1490998),(13,1695930),(14,14161666199),(15,16107651254),(16,9150625494890412138542),(17,8855473083354196598806),(18,76171182081803196251775008),(19,102815948431406),(20,136904701567183),(21,1080966175620276256),(22,1753174),(23,623994626214584615929455706284),(24,1523894),(25,119859251175569),(27,16711803063),(28,4237577191025702624717337597463656676326653984),(29,74962256289203565623631904),(30,14430036122),(31,517282371870292200936451935681342150664224),(33,132502292406318),(35,9731956782),(36,1761487),(37,132505043869742),(38,1171502),(40,13892706350),(41,8855446063958207086624),(42,69520835506133846121111594),(43,8523359635189950996526),(44,12281389102),(45,1612415116274950179),(46,623989487541481540113903607840),(48,9298086822849754652747),(49,96723363376734269283360800),(50,1135026963334570077),(51,9150666047628291874848),(52,623996741244247900055361216559),(53,1441220608355901472),(54,72543814282076112659603535),(55,113652235457531251960594505),(56,10470162465),(57,12550856750),(58,72543814300125701111291936),(60,70730425570698803507068954),(61,1017933376915390515),(62,14228750536),(67,173177108365344),(73,34348054017427171135392283601096511687701870288950),(74,123709286916303),(76,114905475416096),(77,240186966941230172021448769553),(79,8522940745993075220505),(80,170160126987793745119591157619397316853792),(81,1117021915707228206),(82,10738679953),(83,128658095661223),(86,1085494515131858990),(91,2028481148238765635688335702958102),(92,15503999119),(93,12081004712),(95,25841274978329),(97,413),(98,14497276047),(99,139102919409821),(100,69521499733005453788569671),(101,309516747887696143326615240738),(108,12987588814962027053212),(109,32438747373585),(110,62476170258210127769589112657001414690),(111,1441182120482643985),(112,7140032177226853706167307131953184),(124,2535600812172690388554471153336337),(127,1049437680767713326),(129,968376186747904046),(130,981902930159788147),(134,15053106169082507141192),(135,13208413748962376736809),(137,14430101658),(139,5111721881942952907779604531044384),(141,1360130521329647633),(144,8043748792324112695411),(145,12282290222),(147,15503515694),(148,1121525515335164018),(153,1085496717980950733),(155,127006882013353),(162,113648177331465971424747548),(170,1062228725184058956039521574944),(171,1058448728111824942),(173,138555109113913),(174,129205167022126),(176,128654404575279),(179,13960339607),(180,118209782366265),(181,1035946122332127248),(182,37782621648639761320222746),(184,309521584070616984753105756192),(186,428),(187,48384350765078),(188,1058470170803519535),(192,432),(193,932356184949768238),(194,1058472918575366190),(195,10335994001),(198,1360113478899417102),(200,1360112928808026126),(201,14429937710),(202,1441220604195176480),(203,96768433111086),(204,9150517408498549981230),(205,96768164479022),(213,1013430326775996573),(214,76170997447703980284264494),(216,97318121644078),(217,53332220182560),(219,14429667473),(220,129205166858286),(221,1008920126723145761),(222,123709890445454),(226,4612203991212367454255),(227,132505044304017),(231,2312442299146564760276648040136722),(232,9334894775044209459368),(234,58488567415348471098147049677762215946),(235,102816485367922),(236,102816619585650),(238,100067639189619),(241,16107405345),(242,1040449724912812182),(244,170161290346365122795687037594315446894624),(245,132503365976118),(248,1117005963258945614),(249,115461137539186),(251,986406526230118514),(252,842273745968218226),(254,70730056198917588597014583),(258,120410080870557),(259,981902929555538035),(260,6936868843000473018281953585455155),(261,1080943079164600352),(262,1396146674501828646),(263,1396146674501828630),(264,1396146674501730326),(266,1585399025263886428),(280,479138343840596640478122039811007288967193),(282,11806479223651947511833),(288,102816619053134),(290,6509830168),(294,28409287425890310251487321304264585782441577734191),(295,1414163272303001642),(296,1414163272303001626),(297,1414163272302936090),(298,1116993322633592860),(300,136351656050720),(304,32989040082969),(312,15100772385),(316,1139535512979595432),(318,1117024664487059502),(320,623996741465770981068261556284),(322,16107970684),(323,130872972157233148266405920),(324,9335070416529591173234),(325,15503999127),(326,93696215596118192817561625),(327,50583642456090),(332,12684034080),(333,175925887434784),(337,1058448727105191982),(342,128657893703713),(343,6936818037214422122542),(344,8855256858345280520239),(347,66528238829624),(348,8080516178031825715357),(351,15032655896),(352,68722698223645),(355,1666451723256750181),(361,53332488683552),(363,1117024664487215150),(367,9298276029016866521177),(370,1058466322848104590),(372,86321998733358),(373,68723436552224),(375,32989308665882),(376,871585958248666644077842006032),(377,102816619290738),(378,563003285842837578),(381,986405979695833203),(383,1441184319908610073),(385,131953609859095),(387,1441220603993653277),(388,9150666024530091565088),(389,15033565217),(393,8634062632476034154611),(394,37480722140563735369343010),(397,1761313),(399,563016481593032760),(400,14905419600110645796898),(402,563003285842886688),(403,1135043460572610649),(404,121510666289355),(405,1441218405171699737),(406,1008894287796355105),(407,837770146072354931),(408,1261601),(409,30790016974870),(412,9150404769023802130464),(413,103372308143959300899389462),(414,12282109985),(415,544983387359035417),(416,420),(418,424),(422,15503851727),(423,1824012830304206920),(425,53332488618016),(429,12987070831176561827872),(432,1058472919313989746),(433,39881383673105235536381826110138802208),(437,8634116677870652891278),(439,1010265462141227400649450840096),(440,12987052816778924843040),(441,132506654990382),(445,11812397102),(446,1135000575055970365),(450,2454456318477612331858072023875610),(452,136351656149024),(454,9298276019114752237646),(459,120410819158130),(460,120410953375858),(461,8701777716707368020838010344628256),(462,4243215057748501389391),(463,981870487184031777),(464,463918595677175822),(468,299613227610234533879222730786),(469,63779392733266),(471,103372013050147347135914039),(472,14942425704640249831496),(474,9150404784419448447030),(475,53801811172330366824841242),(476,83016886444082),(477,1441218407722090521),(479,4026925088),(481,311),(484,16107618361),(485,123153423269945),(487,517972787932512298),(491,26391433527334),(492,8486322008206566809616),(493,15052993577442286829597),(503,623996741243946148984655372313),(506,8276094665860160089348510792810521),(508,6937198172229634782358807857717270),(511,563003285641297949),(514,1121523314097201198),(519,1008854148978057239),(520,1116958684124471319),(522,66527433523256),(523,1558296054712582170),(524,563003285641101341),(525,1441245343005392928),(528,544988887064903712),(530,517964540790104090),(531,986405979695562867),(533,1080977169930641423),(542,3758489632),(543,1117015866782564441),(545,111829918476949987696984103),(546,96722330548270654896406560),(547,13355925646),(548,1441218403963764753),(549,463919145969901590),(550,66194370739048437453832234),(551,8634112154473641828406),(552,11806974655894640771104),(553,132502560841774),(554,63145348291008883589319002928257589277),(555,7140032177226189398194071995605024),(556,517963990832963606),(557,66194370657973198062354454),(559,1080990366620311591),(561,129208120270962),(562,15705333875),(563,134705409581170),(564,124808731189362),(565,1585320401323098144),(569,9335110950026084720754),(570,9150593966938469662752),(571,9298122869238288482336),(572,76169927396920719559032864),(573,63779392602162),(574,65894057930196371574030368),(576,1080943079433035808),(582,4026990624),(583,15705358563),(584,15436898419),(585,1017933926604423282),(590,6288116497256650051988519800659990),(592,8634062633025789968498),(595,1058449279075696686),(597,9298276030116244635762),(599,196819494412326),(600,842273746773524594),(603,14429692049),(604,1441218405239021600),(605,47834259308566),(614,1058473471284658290),(620,132503030603822),(621,127006076756083),(630,12987052816778052313120),(633,206724829847640),(635,1085469777194090528),(638,109413957820530),(641,16107307041),(642,75263971167721363864731762),(644,8486511180284925698087),(645,103371422263384153625509943),(646,1017933376915914866),(658,129208187412594),(663,7140032177226632345205983198953504),(665,103915459821614),(669,74961665921291078566043704),(671,1080983767806124125),(673,846827157241174755388594774071),(674,76171477058537497052004384),(675,9150512904347421777978),(676,1121511768487010418),(677,6937153599133337321810194516820023),(678,93469830922286),(686,1085494517078237230),(687,8375664079362954739758),(691,1053962173465280558),(693,11812552750),(694,106393515870362343802937424),(695,8670987648019868377134),(696,1058448727910498350),(698,113809789468718),(703,114363102445614),(704,114363102060590),(705,123705125642286),(707,1032495794575179479632694444058),(711,113810863341614),(712,1053945129088532527),(715,96723363809133159824875552),(716,1058448728715903022),(718,846820507706404471567714803734),(720,113811266027566),(721,113810192154670),(723,131953946189870),(724,1062978719843835950),(732,96768365830190),(733,1058455326389551150),(736,2312442301262406305528384630046738),(737,1053962173465051182),(738,1135036313881763886),(739,15089887040847405711394),(740,113811265994798),(742,1008892086827352125),(743,15503540270),(744,3547451),(746,10738647086),(748,120409141239978),(754,12765628834750780792858),(756,842273197286178931),(758,123709756661965),(762,1085496717980688557),(765,15503917271),(769,3383355),(770,3547439),(776,3383607),(781,3547447),(784,123707608768662),(791,8338910223695779127410),(794,3547457),(799,32438814507037),(802,100617260548239),(805,1441184320109936669),(809,3514703),(815,136354476007629),(822,53330273763357),(823,3514715),(824,15033180193),(831,1035951070067343393),(835,30789479956497),(848,3449191),(849,3481963),(856,6973639401789924311054),(858,3449203),(867,1008906381753581615),(868,139100771729565),(869,15089999657227509891106),(872,13355974798),(875,66524144861216),(876,53330005327897),(877,129206173704365),(879,111829881547431942942285874),(880,100615380738099),(885,12550668445),(941,120409074057386),(951,130872972157180921396854798),(1009,8634112177563386011744),(1067,32989308600346),(1071,136355549806681),(1074,120409141239986),(1075,1117015867454554321),(1080,3383599),(1085,846820508149126327687409426454),(1086,12322861933837510909966),(1087,871585959134110393705056444448),(1089,131951864815675),(1090,13651153631026661179442),(1095,3481959),(1098,114363102470286),(1104,1360113478899384334),(1118,118209782169742),(1121,106394770266938567907999776),(1129,3514721),(1132,3481935),(1139,3481903),(1147,3449175),(1152,9150593984536427307062),(1154,136351924568121),(1155,1117015859333111863),(1156,1117015865104793657),(1163,120409073827982),(1182,100617193595030),(1190,1135030266030686301),(1196,121510666354899),(1199,1053962723422486682),(1203,968376736571383963),(1209,12765664862997775466522),(1210,16106594359),(1214,1116992771199787031),(1222,1080987069696835665),(1228,1134992874514653275),(1230,30789479899153),(1232,120960977617083),(1236,13892845718),(1244,136355549462585),(1256,109411734719758510718410799),(1262,131951059410991),(1268,13892903066),(1271,128107534688406),(1273,138550948626493),(1274,12987070831177367224352),(1275,968389380955103382),(1277,14698152093),(1286,16644513965),(1309,12282208401),(1329,113812004118673),(1339,3506223),(1341,131956429471833),(1343,15033663521),(1344,702640715096104976),(1359,3514711),(1361,13893034138),(1367,481918149437284378),(1370,827016490278240970144882221073),(1375,85770027606044),(1378,1053962173465026702),(1393,113809990828177),(1399,14020088512500852293692),(1400,13892796566),(1407,1135033560404377661),(1409,118761685827751),(1410,16980033590),(1414,16711942240),(1418,14430126223),(1421,16644489273),(1423,13355929156955920621615),(1430,1396207701826396210),(1436,1117024664621293736),(1438,136354474958935),(1439,136354475982937),(1440,963883576465236046),(1449,9298086833846011830353),(1451,9298194954321929101383),(1452,12349530255),(1461,13355924648408021327914),(1467,124806650757288),(1473,1135036313881682090),(1488,9150620988537844391975),(1489,1310874),(1500,9335061411529963667552),(1502,138554572505149),(1513,1080992565912002603),(1519,1135043453861503065),(1520,9298275991627162722397),(1521,9298086840441269624910),(1523,1135039057962475613),(1527,927827291655487521),(1541,15503655095),(1542,12282232977),(1550,1035945570160394329),(1553,1117015863359905820),(1558,945838393240854617),(1565,15100993681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x244fb848f0a09 0x5404680750732 0x2603380010f3e 0xbbc1df8083039d) (w 0x2fc17f844b10ae 0x1cac53d809d1106 0x209400a81871476 0x1f8441b806d0f72)) (q (w 0x60431a80010f3e 0xd1446c8ab50e0e 0x6c004802d00a6 0x10ac3b781808013) (w 0x6c000879f13ba 0x21c129406d80a6 0x28ec111809d1106 0x4a45e98c0b030e))) (q (q (w 0x43cf87b9002a 0x1b4004806700a6 0x26000879f0112 0x563a1832b0e41) (w 0x1672004c009102d 0x21ea029c7d503e2 0x14c16183f9183a 0x1340cd40538676)) (q (w 0x3a404485d480cf 0x1d609c828880db 0x482015c02b108d 0xbac1424083811a) (w 0xc4036802a810f 0xae00485b30012 0x1ee400489dd010d 0x7c01580091876)))) (q (q (q (w 0x6419e85028013 0xc2a004c0010012 0xae00c801f867a 0x9b457783b10641) (w 0x22035c2eb00d6 0x16b4004406d8b6a 0x23e2e383da810f 0xbac0ca81a10461)) (q (w 0x25e1ad83f48123 0x13640cd81230061 0xce2023c009008e 0x1e543c786f306be) (w 0x34a058c01b0002 0x2ce22d807f009a 0x17440d40b58156 0x2d408b405d8f5e))) (q (q (w 0x40c0168b3f00ba 0x1c8202ec0b10036 0x1ebc40d881d046a 0x18ac33d887f0163) (w 0x17406180bd8036 0xc52023c047010e 0x1ac0f5405d8466 0x18ac33d86d509da)) (q (w 0x1e543c787a30c06 0x43c587570f2e 0x1cc2035c01b0012 0x72c5f181d50776) (w 0x13cc16980f1029a 0x274616885704a2 0x61c4f98545083e 0x234c0448a3b02f2))))) (q (q (q (q (w 0x30c362862b14ee 0x242d681810ba2 0x242060c01b0922 0x1f94397884f017e) (w 0x2463de882d0ed2 0x18ac53b88d30182 0x6c00485ad0186 0x1d8401c881a8183)) (q (w 0x30c36a862b0f5e 0x39619780d28073 0x30407080ab0112 0x16b453b88d30072) (w 0x1ac00d800909c2 0xcac3944039808e 0x27455787b70e96 0x28ec0c389f30a8a))) (q (q (w 0x244061862b0112 0x18ac53b88d3010e 0x18fa048c01b0186 0x31c3a1844500ba) (w 0x1763b087af0b1a 0x1bc19083a5069d 0xbac136859b0a6e 0x17440e81c50aa2)) (q (w 0x53c27882f905fa 0x204c3f18815163e 0x203c3b087d71036 0x1b54362862b0f5e) (w 0xd14351888f0186 0x17600d83410d6a 0x30638280db0e95 0x31e37c80db0e79)))) (q (q (q (w 0x9ac32586e1049d 0x53c063811b0dde 0x1814061862b0182 0x30600d81810ba2) (w 0x392063c01b0a8d 0x22406380c10156 0x1ac01c805d0122 0x28ec4a64039808e)) (q (w 0x115412a405d86e2 0x30c36a802d00ba 0x242d681810ba2 0x29dc469866f0106) (w 0x274440a405d80d6 0x1f5c3fe803f0fc6 0x1b5431580090f5e 0x6c1a286a30186))) (q (q (w 0x242d680bc807f 0xfc02e806b8186 0xc201cc0470072 0x18a01cc03909b6) (w 0xe201fc0c30c56 0x27ea01cc0090b6a 0xac01c404781aa 0x1f9a015c06d0002)) (q (w 0xe63eb873d0832 0xae00485b10055 0x68c0d08233011d 0x9ac336848d05a6) (w 0x18e04681f680bb 0x30c31580b50161 0xfc1118b5880db 0x33406980e70a8e)))))) (q (q (q (q (q (w 0x18c016845b00fe 0x2c400d802b0156 0xb4061862b00da 0x2ac0158063167e) (w 0x27da01fc0870062 0x24046839909ee 0xae01f802b0062 0x123202ec05d157d)) (q (w 0x21c4f9803100b2 0x1745f04059807e 0x13cc169835d00b6 0x2cfc48284770072) (w 0x30c362802d0036 0x27cc2468345111e 0x206c00a87ae8037 0x18ac04380590036))) (q (q (w 0x56015803f0186 0x5404380330179 0x242da80310186 0x6e59f845a802b) (w 0x88c605402b80fe 0x16b401f89f3091a 0x560188009002a 0xc400a803300d5)) (q (w 0x11c00ac0090b6a 0x242da801514fe 0xc4019830a8063 0x16d400a80010032) (w 0x600485b10012 0x169c00040098492 0xc61328388802b 0xdec019c19f04b1)))) (q (q (q (w 0xfe2f480008073 0x2023c4851079 0x75c000405983a6 0x18e0ae800080bb) (w 0x2035c0af0001 0x2a4000406d84b6 0x21e12e80008107 0x2047c25f0001)) (q (w 0x9c000409183b2 0x2a62588000804f 0x2055c55f0001 0x15bc00040af8bb2) (w 0x2d62b880008163 0x205ec5490001 0xabc00040c19772 0x3362c88000818f))) (q (q (w 0x206dc4a70001 0x268400040e18b32 0x3b615c800081cb 0x2078c9670001) (w 0x55c00040f58b52 0x3ee228800081ef 0x2081c2410001 0x7e4000410784f2)) (q (w 0x45636480008217 0x208bc5f50001 0xbcc000411990ca 0x47e27e80008237) (w 0x2090c5bb0001 0x6b400041238b8a 0x1ce0398000824b 0x2094c62f0001))))) (q (q (q (q (w 0x6e40004017802e 0x4b617d80008257 0x2097c4730001 0x1bac00041318332) (w 0x4e63ad8000826b 0x209ec1ab0001 0x64c000413f94c6 0x8601080008283)) (q (w 0x202bc0570001 0x61400041438c42 0x52e48b80008293 0x20a6c2a30001) (w 0x1c000414f83a2 0x60028000800f 0x282002c0090b81 0x5b43a640098012))) (q (q (w 0x1d9441288171092 0x5460d885b88143 0x113c3d283b50a6d 0x14456285c882a7) (w 0x5664dc829a82af 0x2c20aec4b90f3d 0x18d407d415f8922 0x58e0c080fb8456)) (q (w 0x202a0b2c7a5109e 0x4341a9416382c6 0x112407c86cb00de 0x1b5c25c84850aa2) (w 0x200c402880d0dfa 0x18d4405875f0ffe 0x223c06186c50302 0x1844596406f868a)))) (q (q (q (w 0x21c31581c10b1e 0x1b2a07cc22b0836 0x12e4242836f021e 0x1ffc4018805101a) (w 0x1e4c3ea880b0ebe 0x30c33d81810c6a 0xfa086c345111e 0x6a087c06b00c6)) (q (w 0xb42ba807f00d6 0x1ac189814100d6 0xf3a00dc141021e 0x4b405782f9028e) (w 0x204c40a847504ca 0x6e0a0810f0036 0x6c06a85a30625 0x6e0a0806b021e))) (q (q (w 0x4ac0df805f01a1 0x149c09080f70afe 0x57c2d0805102fa 0x17e248806301ea) (w 0x3d640384310849 0x12c4a6842500dd 0x6401680f50b5a 0x15d40418003013a)) (q (w 0x6c02f85670026 0x1b5c40d404b8282 0x55c0cf80190096 0x1f82025c01b00be) (w 0xfb44038837073a 0x50401685ad108e 0x21040b8884280df 0xc0417a854281eb))))))) (q (q (q (q (q (q (w 0x4341c3815301ea 0x23dc016806f0a5e 0x1ad416380c30cf6 0x1be0a0805f0682) (w 0xb0c36f83870411 0x1ff440a80f58fae 0x1ad403787951026 0xb4025834111ee)) (q (w 0x12e0a0801b00be 0x1be02886d10acd 0x2fbc1cf83ed0739 0x16b409a88470cfe) (w 0xfbc122410d81aa 0x4340a0802d0032 0x12c06a806f005a 0x43600d814100be))) (q (q (w 0x43440980f50ff9 0x1bc1a088f70d6a 0x12c15680d50032 0x504016801b00be) (w 0x12e026814c8037 0xe603580390ae9 0x52a07ac141167d 0x2ca086c07f009a)) (q (w 0x1ac0a0802d01ea 0xd0447b850a8167 0x206c3ca8141005a 0x3d640987d70586) (w 0x50401680390166 0x2ce02680ce8073 0x1ac01c810f81aa 0x15b407d86848073)))) (q (q (q (w 0x4c400c80390282 0xd64031812b1352 0x3ee02881210afe 0x105a060c0c101f1) (w 0x173415086350cee 0x241c060881d129a 0x153417c80fb0ffa 0xe402881310306)) (q (w 0x67c041809d0032 0x306031804b0ad6 0x146436d83290b49 0x21c02e846716ee) (w 0x12cc41d40f9820e 0xd141f683c5111e 0x58c0b28325051e 0x3ec484843c81f7))) (q (q (w 0x3dc08480f9129a 0x2c4241804d016a 0x20c2b5819f0182 0x64031804b013a) (w 0xe400d8141005a 0x123c036850c8163 0x504009857500db 0xe405885c30ace)) (q (w 0xa6404740c18036 0x34c58d83b90382 0x3ee58280f9809a 0xfb423e8453075d) (w 0x1792090c175153e 0x21043f287510862 0x20c03681211016 0x19bc58280fb013a))))) (q (q (q (q (w 0x6c0a0802d02ea 0x3d405880c10072 0x6e0608141005a 0x20c4a68b3f05a5) (w 0xe400d801901f2 0xb406080f50282 0x4d453f401b8282 0x354196403981aa)) (q (w 0x1be095806e80db 0x34200dc0390035 0xeaa037c05100de 0xe1c1ce84ad0ae6) (w 0xd140948485111e 0xb0c3fe848f102a 0x6a058c7eb1026 0x2642c0401b80e6))) (q (q (w 0x15d400e84230852 0x1ac025409980d6 0x116c0648b408097 0xdfc03f802d0976) (w 0x12c026895f0296 0x12e03581410132 0x12c04ccb0d0035 0x53400985668097)) (q (w 0x2662060c0510aea 0x263440382d305d2 0x16c42d588c314f6 0x6c06080c30cf6) (w 0x3060258141005a 0x16ac4a68a7b05a5 0x12c0a0801b0b62 0x6e04c80c10106)))) (q (q (q (w 0x6a025c06b0165 0x2214023401b8072 0x99404781c1089a 0x18ac41f884702ba) (w 0x16d41a086b50186 0x25444a807c808f 0x11041cb8422812b 0x17b402880948133)) (q (w 0x4f204ac01b0132 0x5ec092812308d2 0x36c2d7800d032e 0x6c031814d01c2) (w 0x2e0c2d7801a8167 0x30603184910ad6 0x32601381510175 0x15d40de801d0845))) (q (q (w 0x11a00ec06b00a2 0xfc4af814706fe 0x1ac06085af003a 0xcc0ab401d8036) (w 0x10d4030403380be 0x20c21289730006 0xc1c0a24047813a 0x2e8c42480e91636)) (q (w 0x19bc0198807008e 0x30c0ba862b0d8a 0x17c2da85af107e 0x504016801b003a) (w 0x18d41838b56803b 0x43400181810976 0x12ac0748b1b06fe 0x26424785af0096)))))) (q (q (q (q (q (w 0x6c03580950166 0xce00e8141005a 0x21c0e083c30419 0x3dc03181bf0a66) (w 0x2c6c2da80b50212 0x15ac026812b0b06 0x11e00d80630032 0xb4181807b041d)) (q (w 0x2c6c3cf81810c36 0x14603d83b88097 0xcc00e81410095 0x6c2da8047091e) (w 0x1752019c331003b 0x2c6c02840478256 0x175403f8053091e 0x11c0ba8a9f0032))) (q (q (w 0x1ac00e80d500de 0x16cc0a0802d0066 0x6c2da80150036 0x6e000802c802b) (w 0x2ec056800f0ab9 0x2ac0098136803b 0x2ec02682d701a6 0xa02019c015004e)) (q (w 0x173a023c81d0b9a 0x562019c0150066 0x994061862b021e 0xcc07e8021018e) (w 0x9c2e74033802a 0x2dac394404b802a 0x1f84403843d01ae 0x67c1a286a31636)))) (q (q (q (w 0xb5c0a380ab0906 0xc2e7804d04fa 0x1ac04180210292 0x15a010c0150066) (w 0xce00a81410096 0x2ec202804d088d 0x14601380150042 0x540cf812700cd)) (q (w 0x14c03683be80a7 0x14407e80c704ca 0x173c01980210b66 0x26341a94051802a) (w 0x3fc185800b102e 0x1ac4a6804b0192 0x842d580830b66 0x2e028804d002a))) (q (q (w 0x2f41bf828f100d 0x1ac4a6809d0016 0x14404180330b66 0x542e780210b56) (w 0x54013801c8017 0x7600a85cf0016 0x7407e8031018d 0x1b400580330b62)) (q (w 0x5d200ec00b0b6a 0x10c03c830b0736 0x16d44a6812706e6 0x7404e806b0106) (w 0xcc2d685b10146 0x50400a802d0016 0x117c1eb400b80e6 0xb8c065401593ba))))) (q (q (q (q (w 0x1b1425c85790af6 0x63200ec22b0c56 0xdc2010c34511ce 0x1e5448084210126) (w 0x9e1da87a3005a 0x68c11886cb0535 0x18ac33d80970342 0x202c4fa884e8063)) (q (w 0x1141b540339036 0x23c13284808087 0xd4010404583ba 0x4e4358808e8097) (w 0x12e0a3804a809b 0x60431a83c90b2d 0xb425b85ab0016 0x109c1b1881680a3))) (q (q (w 0xfc073828b09f2 0x1441e08ba3030e 0x14e080816080a3 0x15e066803f03ba) (w 0x144232828b030d 0xf9c0d986c680a3 0x1b1a02fc00b0bf6 0xa2c27c8427004a)) (q (w 0x17c01f804b01a6 0x263400589dd0b56 0x14c022402580a2 0x2c0288025007e) (w 0x205c5f38214804b 0x33c073817511a6 0x1062d58041036e 0x277401f814700a9)))) (q (q (q (w 0x9600580250082 0x10604e80830141 0xa1a012c5ab004a 0x2240c380d313ba) (w 0x12e21588a0808b 0x11600580450301 0x962d58041004a 0x130c23284f9007d)) (q (w 0xb444f4804f06ae 0x25d42cb4041804a 0x144073801480a3 0x18d401f81470f3e) (w 0x13c06785ab0302 0x56012800b0082 0x20c04e85ab0141 0x29ec4fa4015802a))) (q (q (w 0x234c40b8849100e 0xdc00a404182ea 0x961988015804a 0x9401bc08314fd) (w 0x217c06e4015802a 0x211c276843d0342 0x1f8425288171372 0x1b140ba88d30076)) (q (w 0x2c00a87650186 0x201c0e08118804b 0x116418482b104ca 0x1fc0168b3d1636) (w 0x2c0128af10226 0x217c1694025802a 0x1ac04188170a7e 0x114012c015004a)))))))) (q (q (q (q (q (q (q (w 0x201c29f83848077 0x20943b28817108e 0x20c035809d0fc2 0x5a00ac0150076) (w 0xec0358015020a 0x16c400ac039004a 0xc9c1838c22802f 0x21fc25b894d05a6)) (q (w 0x18d40ba88d31636 0x12dc2e640258302 0x1162d680148077 0x10a42a5837f01c9) (w 0x5d41698a9f00a7 0x1562d680690032 0xf9c27c820508f1 0x22c2fd81e50172))) (q (q (w 0x6941ec405f801a 0x84302819100be 0x34c01a85ad0302 0x51c005808b036e) (w 0xac0c3403f807e 0x2d4c04d402b805a 0x17e16f87e70e1a 0x2cfc22d831f0821)) (q (w 0x234c36280271636 0xac02f81750186 0x9e21382f9005a 0x12940168b3f00a9) (w 0x2c01f8045004e 0x81a013c017002a 0x1a2015c08b007a 0xac2d6802d167e)))) (q (q (q (w 0x540058017004e 0x1b5a00bc00b00ae 0x16c437f881b034a 0x1e5400a800b036e) (w 0x11429d881c804f 0x9c2d8881b1212 0x1c2a00bc017002a 0xe345a9835f110a)) (q (w 0xd0423d81b30d6a 0x8841bf83e70382 0x6dc0068b15018a 0x16c404688bd0b5a) (w 0x115a013c017002a 0xb427c84d301da 0x3400780b90982 0x1c0c1d086f8801b))) (q (q (w 0x110c2bb402b8df6 0x1f743e981c107da 0x228402687e5071a 0x3401581a510fa) (w 0x234c30286c50d6a 0x60406183410ca6 0xbe401a804502ea 0x2240c3842701a6)) (q (w 0x542d8800b004e 0x16b443f400d802e 0x2240c3817511a6 0x5c00a85b1001a) (w 0x1bfc1e58686801b 0x206c0058089030e 0x5c00a85b1001a 0x27bc49e802e801b))))) (q (q (q (q (w 0x219c2058247141a 0x1645ac85b10cbe 0x33406980c50726 0x114044895f0626) (w 0x3400b80150016 0x1f5c058881a804f 0xac0aa81748057 0x3c10385b10172)) (q (w 0x16b4044818701a6 0x5c0068465004e 0x37c390400d802a 0x16b446182f10f2a) (w 0x5d40c088d30c6a 0x59c01681c706b2 0x2bc408982e50026 0x54006800b009e))) (q (q (w 0x34551800b00ae 0x16b40128046801b 0x3403580830b62 0x5b43a0400f802a) (w 0x10943fe875f101a 0x1ad416385ad129a 0x3c009c02d0682 0x1ac041809d002a)) (q (w 0xa3c406400f801a 0x88c001837f060e 0x1ac04e80f107c2 0x60431a80890106) (w 0x11c16983e7167e 0x542d685b1129a 0x3c006806b0106 0x4c00a400f8092)))) (q (q (q (w 0x340358083013a 0x6ea006c039001e 0x32007c03701aa 0x2a0438640138b5e) (w 0x16cc0064015891a 0x563438014802f 0x60431a85b50b2d 0x2c6c00a40259636)) (q (w 0xae07580a4804f 0x2e8c0748013004d 0x5c006802b0016 0x840a3837c804f) (w 0x16bc2da89dd0902 0x34c01a81430056 0x2c00680270112 0x2ef418440218662))) (q (q (w 0x30340098024804f 0x3ac01080830016 0x341388017001a 0x56a012c0210106) (w 0x277400180150582 0x4c2da808300e2 0x340058025002e 0x26e421e400d8042)) (q (w 0x134c292401393ba 0x3400040178176 0x10f40d080088003 0x98413a80088043) (w 0x30c01886d8804b 0xc60418330805f 0x3403580890215 0xde05b8806806b)))))) (q (q (q (q (q (w 0x20943b2802f1091 0x1f843cf88170e56 0xbe00580390b56 0xdc01ec06b08b5) (w 0x1cac41287650606 0x2cfc3f0879f102e 0xbc000802d0072 0x5ac57f402f8016)) (q (w 0x3cc2578004806f 0x444108820d0102 0x2fc13081a1006e 0x2c11486d9133a) (w 0x60430d831b001a 0x9201fc3410d42 0x1e54284881d0452 0x2c3b0880f0e42))) (q (q (w 0x16c40174025801a 0x460068010808b 0x1c9c13a81110011 0x123439187110e62) (w 0x2c008803f0013 0x3400c85ad0636 0x11c0088024808f 0x1282008c31b0b5a)) (q (w 0x9dc5ef404780d6 0x12dc032800305a6 0x30c33d831b10fe 0x1b1c01d881c809b) (w 0x16b42468047009a 0x2c6c008831b001a 0x46005802f008a 0x4cc03e84d10a49)))) (q (q (q (w 0x34231806b0926 0x143402e80168077 0x3423181170076 0xa34161824c802f) (w 0x1c843eb881b1026 0x11aa01dc00d0016 0x2c6c01d867100a6 0x19ec2708b3f005a)) (q (w 0x5c0ba8a9f0186 0x103401780450022 0xea441e403b8032 0xeb42c981ef00b6) (w 0xdc40d0852f063a 0x9421082b7082a 0x19ec019848d087a 0x2c1a086a10186))) (q (q (w 0x103c071849c808f 0x2c6c2d68047057e 0x60430d8b3f005a 0xbc0228011002e) (w 0x5e00c803b0016 0x1c8438d81e90e61 0xccc4be808503fa 0x2bc08c81470382)) (q (w 0x1234362826509e6 0xb400685ad0186 0x2c6c017840d167e 0x4400b8039008a) (w 0x13b406540178032 0x1c84388871b0e62 0xcc279809f082a 0x19ec36281a3094a))))) (q (q (q (q (w 0x30c246843d008e 0x5c00c800b0b5a 0x440168b3f0072 0x4601780451636) (w 0x4200bc3030045 0x16bc00840238b66 0x9c041802a805f 0x44005802f0026)) (q (w 0xc40f140138046 0x442da80130047 0x1692009c0350023 0x7ec0f984f512b2) (w 0x474123814f020e 0x4a404480a9043a 0x24409785ab0002 0x9e009800d0022))) (q (q (w 0x2a410e80a700e9 0x340088091011a 0x30c33d80d88057 0x24408a80270056) (w 0x9e009800d0022 0x165c31988d301b1 0x42c10e80830446 0x400680910016)) (q (w 0x2240088013004e 0x4e008801f0022 0x18b41ff85870ff9 0x2c0c183827707ce) (w 0x20c08f894d0006 0x5a4054810b013a 0x340038091011a 0xedc3fe4027806a)))) (q (q (q (w 0x2534001827707fe 0x87404e80830446 0x9c59f80890216 0x1c04885b1006a) (w 0x4400985ad001a 0x16bc001c011003e 0x2774438804a800f 0x3442cb80eb0c56)) (q (w 0x87432281090446 0x24404480a90286 0x44003800d0016 0x16d400140078006) (w 0x22408d80d08007 0xc00380d5001a 0xf0c14640038022 0x205c01e8040800f))) (q (q (w 0x16ac53d872b010a 0xa401685b10b66 0xc19b81030032 0x4ec59c4011801a) (w 0xb4426683610a52 0x211a009c00d069a 0x12942d7843f013e 0x442d68001005a)) (q (w 0xc19b81030032 0x62d6872b001a 0x23c04180430029 0x994009800b0232) (w 0x164c1694013891a 0x1cc4390843f003a 0x21407785b50e46 0xccc106897d0606))))))) (q (q (q (q (w 0x186c0d180130382 0x30c0c0848d087a 0x2c0008049005a 0x40c00c8b1b094a) (w 0xc008800d066e 0x2b8c4ba820a8003 0x30c31580510106 0x3419b81030032)) (q (w 0x16ac2d880030016 0x16b400b801a8023 0x40088b1b0016 0x3400183370206) (w 0x82c09f8bbc8027 0x8442740158612 0x2c41687691742 0x843984017801a))) (q (q (w 0xfc08887230e22 0x1a1c2da8025006e 0x2c6c0098015091a 0xcdc08180010022) (w 0x56001800b001a 0x1d8c0bb80770009 0x2141f8833f103e 0x24006800b000e)) (q (w 0x6840d18015005a 0x2c6c00b848d087a 0xc19b81030022 0x40058013001a) (w 0x9dc09f87368003 0x1e94343848d0de6 0x4458d80130002 0xc19b81030016)))) (w 0x16d40114001801a 0x18001001e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h59 h61 h67 h69 h76 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539080 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4126,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,Z1341,Z2250,Z3539⟩,⟨Z515,(R Z1552 u96 96),(R Z2483 u111 111),Z3762⟩,⟨(R u82 Z910 82),Z1866,(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨(R u82 Z1120 82),Z2065,Z3113,Z4029⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4142,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3593⟩,⟨Z628,(R (R u32 Z1632 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R u67 Z953 67),(R u34 Z1918 34),Z2805,(R Z3931 u76 76)⟩,⟨(R u32 Z1184 32),(R (R Z2116 u73 73) u97 97),(R u128 Z3215 128),Z4047⟩⟩,⟨⟨⟨(R u79 (R u67 Z331 67) 79),Z4160,(R u79 (R u67 Z331 67) 79),(R u79 (R u67 Z331 67) 79)⟩,(R (R Z1441 u76 76) u96 96),Z2356,Z3639⟩,⟨Z722,Z1754,(R (R Z2645 u119 119) u123 123),Z3849⟩,⟨(R u82 Z1010 82),Z1976,Z2947,Z3951⟩,⟨Z1235,Z2170,Z3324,Z4079⟩⟩,⟨⟨Z400,(R (R Z1497 u95 95) u125 125),Z2435,Z3716⟩,⟨Z795,(R u34 Z1811 34),Z2700,Z3881⟩,⟨(R (R Z1072 u69 69) u81 81),Z2026,Z2994,Z3999⟩,⟨Z1288,(R (R Z2219 u111 111) u123 123),Z3434,(R Z4110 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4130,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,Z1355,Z2257,Z3547⟩,⟨(R u79 (R u67 Z555 67) 79),(R u63 Z1566 63),Z2512,Z3773⟩,⟨Z917,Z1880,Z2762,Z3915⟩,⟨Z1141,Z2077,Z3117,Z4033⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1400 32),Z2329,Z3613⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1669 1) 34),Z2598,Z3816⟩,⟨(R u67 Z963 67),(R u98 Z1936 98),(R u128 Z2902 128),(R Z3935 u76 76)⟩,⟨(R u32 Z1199 32),(R u34 Z2126 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4053⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4164 u56 56),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1447,Z2362,Z3670⟩,⟨(R u79 Z761 79),Z1780,Z2656,Z3860⟩,⟨Z1025,(R Z1984 u55 55),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨Z1248,Z2175,Z3331,Z4093⟩⟩,⟨⟨(R u1 Z414 1),(R u32 Z1502 32),(R Z2456 u64 64),Z3722⟩,⟨(R u79 Z807 79),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨(R u18 Z1077 18),Z2040,Z3001,Z4013⟩,⟨(R u18 Z1299 18),Z2224,Z3458,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4134,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,(R Z1366 u59 59),(R Z2297 u61 61),Z3572⟩,⟨Z569,(R u32 Z1617 32),(R (R Z2538 u81 81) u97 97),Z3787⟩,⟨Z935,(R (R Z1900 u69 69) u97 97),Z2781,(R Z3920 u76 76)⟩,⟨(R Z1155 u55 55),Z2089,Z3195,Z4039⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4151,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1406 32),Z2333,Z3617⟩,⟨(R (R Z669 u69 69) u73 73),(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),Z2912,(R Z3939 u76 76)⟩,⟨Z1214,(R u98 Z2145 98),(R u128 (R u127 Z3295 127) 128),Z4057⟩⟩,⟨⟨(R u67 Z345 67),(R Z1470 u61 61),Z2368,Z3684⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u67 Z1791 67),Z2679,Z3866⟩,⟨Z1039,(R Z2006 u111 111),Z2966,Z3959⟩,⟨Z1260,(R Z2191 u59 59),Z3339,Z4101⟩⟩,⟨⟨(R u1 Z421 1),Z1510,(R Z2461 u64 64),Z3737⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),Z3900⟩,⟨(R u18 Z1094 18),Z2044,Z3071,Z4020⟩,⟨(R u18 Z1308 18),Z2233,Z3493,Z4118⟩⟩⟩,⟨⟨⟨⟨Z158,Z4138,Z158,Z158⟩,(R Z1388 u95 95),(R Z2302 u61 61),Z3578⟩,⟨Z588,(R (R u32 Z1628 32) u64 64),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u67 Z949 67),(R u34 Z1906 34),Z2788,(R Z3926 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2102,(R (R Z3199 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨Z310,Z4155,Z310,Z310⟩,(R u32 Z1413 32),Z2342,Z3632⟩,⟨Z695,(R u98 Z1742 98),Z2636,Z3840⟩,⟨(R u82 Z998 82),Z1959,(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z1227,(R u98 Z2154 98),Z3317,(R Z4061 u56 56)⟩⟩,⟨⟨Z362,Z1479,(R u63 Z2390 63),Z3697⟩,⟨Z790,(R u34 Z1801 34),Z2695,Z3875⟩,⟨Z1053,Z2011,Z2978,Z3985⟩,⟨Z1274,Z2198,Z3385,Z4106⟩⟩,⟨⟨Z460,Z1533,(R u128 Z2478 128),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2745,Z3906⟩,⟨(R u82 Z1109 82),Z2052,(R (R Z3093 u59 59) u64 64),Z4025⟩,⟨(R u82 Z1325 82),Z2240,Z3503,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4127,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,Z1343,Z2252,Z3540⟩,⟨Z516,(R u63 (R u32 Z1557 32) 63),Z2488,Z3763⟩,⟨(R u82 Z912 82),Z1867,(R Z2751 u125 125),Z3912⟩,⟨Z1129,Z2067,(R u128 Z3114 128),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1394,(R (R Z2325 u111 111) u125 125),Z3594⟩,⟨Z637,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R u67 Z960 67),(R u34 Z1922 34),(R u128 Z2896 128),(R Z3932 u76 76)⟩,⟨(R u32 Z1187 32),Z2117,(R u128 Z3216 128),Z4048⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4161,(R u67 Z332 67),(R u67 Z332 67)⟩,(R (R Z1443 u76 76) u96 96),Z2357,Z3641⟩,⟨(R u79 Z751 79),Z1763,(R (R Z2646 u119 119) u123 123),Z3854⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z2948,Z3952⟩,⟨Z1236,Z2171,Z3325,Z4081⟩⟩,⟨⟨Z402,(R (R Z1499 u95 95) u125 125),Z2448,Z3718⟩,⟨(R u32 Z796 32),(R u34 Z1813 34),Z2707,Z3882⟩,⟨(R (R Z1074 u69 69) u81 81),Z2029,Z2995,Z4005⟩,⟨(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3439,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4131,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,Z1358,(R Z2275 u76 76),Z3553⟩,⟨(R u79 (R u67 Z556 67) 79),(R u63 Z1568 63),Z2513,Z3774⟩,⟨Z922,Z1881,Z2773,Z3916⟩,⟨(R Z1151 u55 55),Z2080,(R Z3121 u123 123),Z4034⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,(R u32 Z1401 32),Z2330,Z3614⟩,⟨(R u79 Z648 79),(R u34 Z1720 34),Z2604,Z3817⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u128 Z2903 128),(R (R Z3936 u56 56) u76 76)⟩,⟨(R Z1205 u56 56),(R u34 Z2132 34),(R u128 (R u127 Z3291 127) 128),Z4054⟩⟩,⟨⟨⟨Z336,Z4165,Z336,Z336⟩,Z1452,Z2363,Z3672⟩,⟨(R (R u79 Z772 79) u111 111),(R u67 Z1781 67),(R Z2670 u56 56),Z3861⟩,⟨Z1032,Z1985,(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨Z1254,Z2177,Z3333,(R Z4095 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),(R u32 Z1503 32),(R Z2458 u64 64),Z3724⟩,⟨(R u79 Z812 79),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u18 Z1087 18),Z2041,Z3015,Z4015⟩,⟨(R u18 Z1302 18),Z2228,Z3488,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4135,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,(R Z1367 u59 59),Z2298,Z3574⟩,⟨Z571,(R u32 Z1618 32),(R (R Z2539 u81 81) u97 97),Z3789⟩,⟨(R Z938 u3 3),(R (R Z1901 u69 69) u97 97),Z2782,(R Z3922 u76 76)⟩,⟨Z1156,Z2091,Z3196,Z4040⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4152,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1407 32),Z2337,Z3618⟩,⟨Z671,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),Z2922,Z3941⟩,⟨Z1215,(R u98 Z2148 98),(R u128 (R u127 Z3296 127) 128),Z4058⟩⟩,⟨⟨(R u79 Z346 79),(R Z1471 u61 61),Z2370,Z3686⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u67 Z1792 67),Z2680,Z3868⟩,⟨Z1043,(R (R Z2008 u111 111) u119 119),Z2969,Z3960⟩,⟨Z1262,(R Z2193 u59 59),Z3341,Z4103⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1513 32),(R u128 Z2475 128),Z3738⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2732,Z3901⟩,⟨(R u82 Z1103 82),Z2045,Z3085,Z4022⟩,⟨(R u82 Z1316 82),Z2235,Z3495,Z4119⟩⟩⟩,⟨⟨⟨⟨Z159,Z4139,Z159,Z159⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3579⟩,⟨Z590,(R (R u32 Z1629 32) u64 64),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨Z950,(R u34 Z1910 34),Z2789,(R Z3928 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2112 u73 73) u97 97),(R (R Z3200 u61 61) u64 64),Z4044⟩⟩,⟨⟨⟨Z316,Z4156,Z316,Z316⟩,Z1414,Z2343,Z3633⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2641 u119 119) u123 123),Z3841⟩,⟨(R u82 Z1000 82),Z1962,(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨(R Z1232 u96 96),(R u98 Z2157 98),Z3318,Z4062⟩⟩,⟨⟨Z379,Z1490,(R u63 Z2394 63),Z3703⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2696,Z3876⟩,⟨Z1058,Z2013,Z2990,Z3993⟩,⟨(R (R Z1282 u73 73) u81 81),Z2200,Z3399,Z4107⟩⟩,⟨⟨(R Z484 u2 2),Z1534,Z2479,Z3758⟩,⟨(R u82 Z906 82),Z1854,(R (R Z2747 u119 119) u125 125),Z3907⟩,⟨(R u82 Z1113 82),Z2055,(R (R Z3094 u59 59) u64 64),Z4026⟩,⟨(R u82 Z1329 82),Z2241,Z3521,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4128,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,Z1344,Z2254,Z3543⟩,⟨Z522,(R u63 (R u32 Z1560 32) 63),Z2499,Z3764⟩,⟨(R u82 Z914 82),Z1868,(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨Z1130,Z2070,(R u128 Z3115 128),Z4031⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4145 u56 56),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1395 32),(R (R Z2326 u111 111) u125 125),Z3595⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2594,Z3808⟩,⟨Z961,Z1929,(R u128 Z2899 128),(R Z3933 u76 76)⟩,⟨(R u32 Z1190 32),(R u34 Z2122 34),(R Z3228 u125 125),Z4049⟩⟩,⟨⟨⟨(R u67 Z333 67),(R Z4162 u56 56),(R u67 Z333 67),(R u67 Z333 67)⟩,(R (R Z1445 u76 76) u96 96),Z2359,Z3654⟩,⟨(R u79 Z752 79),Z1777,Z2647,Z3858⟩,⟨Z1021,(R Z1982 u55 55),Z2958,Z3953⟩,⟨Z1242,Z2172,Z3327,Z4083⟩⟩,⟨⟨Z404,Z1500,Z2450,Z3719⟩,⟨(R u32 Z797 32),(R u34 Z1815 34),Z2710,Z3883⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2034 u56 56),Z2997,(R Z4009 u56 56)⟩,⟨(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3445,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4132,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,(R Z1363 u59 59),Z2276,Z3559⟩,⟨(R u79 Z557 79),(R u63 Z1571 63),Z2525,Z3784⟩,⟨Z924,Z1886,(R Z2776 u56 56),Z3917⟩,⟨(R Z1153 u55 55),Z2083,Z3177,Z4036⟩⟩,⟨⟨⟨Z251,Z4149,Z251,Z251⟩,Z1403,Z2331,Z3615⟩,⟨Z654,(R u34 (R Z1729 u2 2) 34),(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨(R u18 Z973 18),(R u98 Z1938 98),(R u128 Z2905 128),(R Z3937 u76 76)⟩,⟨Z1211,(R u34 Z2134 34),(R u128 (R u127 Z3292 127) 128),Z4055⟩⟩,⟨⟨⟨(R u79 (R u67 Z343 67) 79),Z4166,(R u79 (R u67 Z343 67) 79),(R u79 (R u67 Z343 67) 79)⟩,Z1464,Z2364,Z3680⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1789,(R Z2673 u56 56),Z3863⟩,⟨Z1037,Z1988,(R (R Z2964 u123 123) u125 125),(R Z3957 u56 56)⟩,⟨Z1256,Z2183,Z3335,Z4097⟩⟩,⟨⟨(R u1 Z417 1),(R u32 Z1504 32),(R Z2459 u64 64),Z3733⟩,⟨(R (R Z829 u76 76) u96 96),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨(R u18 Z1088 18),Z2042,Z3016,Z4017⟩,⟨(R u18 Z1303 18),Z2229,Z3489,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4136,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,Z1369,(R Z2299 u61 61),Z3575⟩,⟨Z584,(R u32 Z1620 32),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R Z940 u3 3),(R (R Z1903 u69 69) u97 97),Z2783,(R Z3923 u76 76)⟩,⟨(R Z1176 u95 95),Z2093,Z3197,Z4041⟩⟩,⟨⟨⟨Z300,Z4153,Z300,Z300⟩,(R u32 Z1411 32),Z2339,Z3619⟩,⟨Z674,(R u98 Z1739 98),Z2623,Z3837⟩,⟨(R u18 Z986 18),(R u98 Z1949 98),Z2932,Z3943⟩,⟨Z1218,(R u98 Z2151 98),(R u128 (R u127 Z3298 127) 128),Z4059⟩⟩,⟨⟨Z353,(R Z1472 u61 61),(R u63 Z2385 63),Z3688⟩,⟨Z777,Z1799,Z2682,Z3873⟩,⟨Z1046,(R (R Z2009 u111 111) u119 119),Z2972,Z3981⟩,⟨Z1265,(R Z2195 u59 59),Z3352,Z4104⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1515 32),Z2476,Z3739⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2733,Z3902⟩,⟨(R u82 Z1107 82),Z2046,Z3087,Z4023⟩,⟨(R u82 Z1319 82),Z2236,Z3496,(R Z4120 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4140,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R Z1390 u95 95) u123 123),Z2311,Z3589⟩,⟨Z618,(R (R u32 Z1630 32) u64 64),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u67 Z951 67),(R u34 Z1916 34),Z2793,(R Z3929 u76 76)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2114 u73 73) u97 97),(R (R Z3201 u61 61) u64 64),Z4045⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u15 15),Z4157,(R (R Z321 u3 3) u15 15),(R (R Z321 u3 3) u15 15)⟩,Z1424,Z2344,Z3635⟩,⟨Z720,Z1746,(R (R Z2642 u119 119) u123 123),Z3847⟩,⟨(R u82 Z1007 82),Z1969,(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨(R Z1233 u96 96),(R u98 Z2160 98),Z3319,Z4063⟩⟩,⟨⟨Z397,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3704⟩,⟨(R u32 Z793 32),(R u34 Z1803 34),Z2697,Z3878⟩,⟨Z1064,Z2016,Z2991,Z3995⟩,⟨(R (R Z1285 u73 73) u81 81),Z2205,Z3412,Z4108⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1535,(R u128 Z2480 128),Z3759⟩,⟨(R u82 Z907 82),Z1855,(R (R Z2748 u119 119) u125 125),Z3908⟩,⟨(R u82 Z1115 82),Z2063,(R (R Z3096 u59 59) u64 64),Z4027⟩,⟨(R u82 Z1332 82),Z2242,Z3536,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4129 u56 56),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,Z1349,Z2255,Z3546⟩,⟨Z528,(R u63 (R u32 Z1562 32) 63),Z2511,Z3765⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1877,Z2753,(R Z3914 u56 56)⟩,⟨Z1132,Z2076,(R u128 Z3116 128),Z4032⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4146 u56 56),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1399 32),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨(R Z639 u15 15),(R u34 (R u1 Z1668 1) 34),Z2597,Z3813⟩,⟨(R u67 Z962 67),(R u98 Z1932 98),(R u128 Z2900 128),(R Z3934 u76 76)⟩,⟨(R u32 Z1196 32),(R u34 Z2125 34),(R u63 Z3246 63),Z4051⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4163 u56 56),(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1446 u76 76) u96 96),Z2361,Z3665⟩,⟨(R u79 Z755 79),(R u67 Z1779 67),Z2655,Z3859⟩,⟨Z1023,(R Z1983 u55 55),(R (R Z2959 u123 123) u125 125),Z3954⟩,⟨Z1247,Z2174,Z3328,Z4085⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1501 32),Z2453,Z3721⟩,⟨(R u79 Z805 79),Z1824,Z2719,Z3884⟩,⟨Z1076,Z2039,Z2998,Z4011⟩,⟨(R u18 Z1297 18),Z2223,Z3456,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4133,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,(R Z1364 u59 59),Z2281,Z3560⟩,⟨(R u67 Z558 67),(R u32 Z1612 32),(R (R Z2537 u81 81) u97 97),Z3786⟩,⟨Z926,Z1892,(R Z2779 u56 56),(R Z3918 u76 76)⟩,⟨(R Z1154 u55 55),Z2086,Z3194,Z4038⟩⟩,⟨⟨⟨Z261,Z4150,Z261,Z261⟩,Z1404,Z2332,Z3616⟩,⟨(R u79 Z660 79),(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),(R Z2908 u119 119),(R Z3938 u76 76)⟩,⟨Z1212,(R u34 Z2137 34),(R u128 (R u127 Z3293 127) 128),Z4056⟩⟩,⟨⟨⟨(R u79 (R u67 Z344 67) 79),Z4167,(R u79 (R u67 Z344 67) 79),(R u79 (R u67 Z344 67) 79)⟩,(R Z1469 u61 61),Z2365,Z3683⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u67 Z1790 67),Z2678,Z3864⟩,⟨Z1038,(R (R Z2005 u111 111) u119 119),Z2965,Z3958⟩,⟨Z1259,Z2188,Z3337,Z4099⟩⟩,⟨⟨(R u1 Z420 1),Z1507,(R Z2460 u64 64),Z3735⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),(R Z2725 u61 61),Z3896⟩,⟨(R u18 Z1089 18),Z2043,Z3017,Z4018⟩,⟨(R u18 Z1306 18),Z2230,Z3491,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),(R Z4137 u56 56),(R u67 Z139 67),(R u67 Z139 67)⟩,Z1370,(R Z2300 u61 61),Z3577⟩,⟨Z587,(R u32 Z1623 32),(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨Z948,Z1905,Z2787,(R Z3924 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2096,(R (R Z3198 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨Z303,(R Z4154 u56 56),Z303,Z303⟩,(R u32 Z1412 32),Z2341,Z3620⟩,⟨Z694,(R u98 Z1740 98),Z2630,Z3839⟩,⟨(R u82 Z997 82),Z1958,(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨Z1224,(R u98 Z2152 98),(R u128 (R Z3316 u96 96) 128),Z4060⟩⟩,⟨⟨Z356,(R Z1473 u61 61),(R u63 Z2388 63),Z3691⟩,⟨(R u32 Z789 32),(R u34 Z1800 34),Z2694,Z3874⟩,⟨Z1051,(R (R Z2010 u111 111) u119 119),Z2977,Z3983⟩,⟨Z1268,(R Z2196 u59 59),Z3384,Z4105⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1516 32),(R u128 Z2477 128),Z3741⟩,⟨(R u18 Z891 18),(R u98 Z1840 98),Z2736,Z3904⟩,⟨(R u82 Z1108 82),Z2047,(R (R Z3092 u59 59) u64 64),Z4024⟩,⟨(R u82 Z1323 82),Z2239,Z3498,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4141,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R (R Z1392 u95 95) u123 123),Z2320,Z3591⟩,⟨Z625,(R (R u32 Z1631 32) u64 64),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨Z952,(R u34 Z1917 34),Z2804,(R Z3930 u76 76)⟩,⟨Z1182,(R (R Z2115 u73 73) u97 97),(R u128 Z3214 128),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u15 15),(R Z4158 u56 56),(R (R Z322 u3 3) u15 15),(R (R Z322 u3 3) u15 15)⟩,Z1429,Z2345,Z3637⟩,⟨Z721,Z1751,(R Z2644 u123 123),Z3848⟩,⟨(R u82 Z1009 82),Z1973,Z2946,Z3950⟩,⟨(R Z1234 u96 96),(R u98 Z2163 98),Z3321,Z4064⟩⟩,⟨⟨Z399,(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3706⟩,⟨(R u32 Z794 32),(R u34 Z1810 34),Z2699,Z3880⟩,⟨(R (R Z1070 u69 69) u81 81),Z2020,Z2992,Z3997⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2217 u111 111) u123 123),Z3417,Z4109⟩⟩,⟨⟨Z512,Z1536,(R u128 Z2481 128),Z3760⟩,⟨(R u82 Z909 82),Z1861,(R Z2749 u119 119),Z3909⟩,⟨(R u82 Z1119 82),Z2064,(R u128 Z3110 128),Z4028⟩,⟨Z1337,Z2243,Z3538,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
