import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879702699) (lf 7852499029) (lf 3309923)) (node (lf 113811198828687) (lf 66524279136281) (lf 827491) (lf 12483584058)) (node (lf 50029859659795) (lf 1581121) (lf 138554371571884) (lf 133054732320846)) (node (lf 1368227) (lf 129207314800843) (lf 68727262249020) (lf 1368227))) (node (node (lf 10134560903) (lf 1466419) (lf 991321) (lf 100065222246416)) (node (lf 3422773267) (lf 33539064487979) (lf 127558852821190) (lf 12215238710)) (node (lf 120409073901723) (lf 11953940565911115726914) (lf 63779392602162) (lf 138553901154406)) (node (lf 96218610196615) (lf 15906480269) (lf 3350935) (lf 96218610196615))) (node (node (lf 5033287691) (lf 133603213598867) (lf 14698561690) (lf 86871887822876)) (node (lf 1237015) (lf 35738222026797) (lf 136904835670185) (lf 119858981978166)) (node (lf 17044242358287) (lf 113812943986823) (lf 112434528969722038816768052) (lf 17044242358287)) (node (lf 15637749927) (lf 5436465229) (lf 3309867) (lf 15637749927))) (node (node (lf 17043571204103) (lf 1499191) (lf 6241853473) (lf 102265185058846)) (node (lf 1253401) (lf 139101174472877) (lf 129207784521898) (lf 113262583201856)) (node (lf 2214830105) (lf 15638012041) (lf 66528305946681) (lf 2214830105)) (node (lf 8633913991695816810658) (lf 6107586579) (lf 3260741) (lf 8633913991695816810658)))) (node (node (node (lf 1335431) (lf 4362477613) (lf 134154714497172) (lf 3244397)) (node (lf 114908697043081) (lf 94300641436780481642561560) (lf 1892455) (lf 14630469667)) (node (lf 50031738707987) (lf 35737953509409) (lf 7047094321) (lf 126458467762266)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 139104597409980) (lf 10773348927599370633250))) (node (node (lf 13355835527) (lf 63225878454323) (lf 8120901717) (lf 133050571571216)) (node (lf 14161191059) (lf 32989308665882) (lf 127008761233574) (lf 13825851470)) (node (lf 51131384569883) (lf 14228750536) (lf 134156727894226) (lf 138554706460786)) (node (lf 127005875364007) (lf 43435743043599) (lf 3178789) (lf 127005875364007))) (node (node (lf 13624254603) (lf 4094074931) (lf 6241869909) (lf 105563585773596)) (node (lf 30238650327059) (lf 68723570860077) (lf 59930565173323) (lf 133053121708086)) (node (lf 17044175241230) (lf 126457260597382) (lf 136905641320661) (lf 17044175241230)) (node (lf 15637749897) (lf 5436465169) (lf 3162419) (lf 15637749897))) (node (node (lf 9961593089371192508422) (lf 30790016974870) (lf 6174736416) (lf 119857371365406)) (node (lf 720660063086346376) (lf 7084401006900703232156) (lf 7315742765) (lf 128655746220096)) (node (lf 88521357631641) (lf 58829979623499) (lf 66528238829624) (lf 88521357631641)) (node (lf 4094009387) (lf 120410819158163) (lf 3211591) (lf 4094009387)))) (node (node (node (lf 89070240874630) (lf 11215908654132547092496) (lf 5570617367) (lf 3277173)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 57181517660230) (lf 15704342563)) (node (lf 87421711769747) (lf 35737886392352) (lf 6979977264) (lf 138553095848026)) (node (lf 1482921) (lf 5436448843) (lf 3162371) (lf 1482921))) (node (node (lf 84122371432583) (lf 63225878437907) (lf 51133398278219) (lf 11678187544)) (node (lf 12013756563) (lf 103916399648939) (lf 7047274537) (lf 15704899690)) (node (lf 846764701413228692) (lf 6912811079) (lf 2007157) (lf 846764701413228692)) (node (lf 8486322021408760414342) (lf 43435675926542) (lf 3309861) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 7852236853) (lf 68725718605853) (lf 128653330300956)) (node (lf 2080563207) (lf 68723839311917) (lf 59380809154602) (lf 113262180548666)) (node (lf 1318945) (lf 7047028807) (lf 134706483601589) (lf 1318945)) (node (lf 10994520700901422022666) (lf 114912858316945) (lf 3211577) (lf 10994520700901422022666))) (node (node (lf 96216999387271) (lf 12416639143) (lf 63229100089443) (lf 133051511095326)) (node (lf 828750302635262088) (lf 1581215) (lf 7315497005) (lf 15704342595)) (node (lf 106113677893777) (lf 58829979607051) (lf 136905574121656) (lf 106113677893777)) (node (lf 7315365933) (lf 133055135768722) (lf 3342667) (lf 7315365933)))) (node (node (node (lf 4764852231) (lf 106114751783057) (lf 5503500310) (lf 3187075)) (node (lf 1204243) (lf 136902151184537) (lf 128108608643271) (lf 16643981347)) (node (lf 120407060603019) (lf 680003) (lf 64329148424243) (lf 16643981413)) (node (lf 56628540153895) (lf 7315628109) (lf 3260675) (lf 56628540153895))) (node (node (lf 900812294115631238) (lf 133603213615283) (lf 50583642390554) (lf 128653061865496)) (node (lf 86321931657363) (lf 12550758555) (lf 8121032745) (lf 102266795671606)) (node (lf 1302559) (lf 56630151012359) (lf 68727329415221) (lf 1302559)) (node (lf 3825606697) (lf 114363102478478) (lf 3309863) (lf 3825606697))) (node (node (lf 95118293082253) (lf 16443154611) (lf 6241755165) (lf 10603487262)) (node (lf 87421443301511) (lf 139100906021037) (lf 129758144512202) (lf 128655343566906)) (node (lf 2214846489) (lf 14027399367) (lf 1135041812513849524) (lf 2214846489)) (node (lf 129205167055019) (lf 1728595) (lf 3350935) (lf 129205167055019))) (node (node (lf 113810124955787) (lf 35737953558569) (lf 133606435250403) (lf 1425571)) (node (lf 32437673631771) (lf 1499311) (lf 139104127639725) (lf 119860592590926)) (node (lf 319523) (lf 120410416455883) (lf 2072701) (lf 319523)) (node (lf 15906250925) (lf 6241820755) (lf 3244381) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440800262) (lf 11745452199) (lf 16443416787) (lf 3342691)) (node (lf 1187857) (lf 66524816023605) (lf 860261) (lf 12885426211)) (node (lf 32437673615371) (lf 35738222010417) (lf 7315726417) (lf 136353267253326)) (node (lf 1400995) (lf 120410416439435) (lf 68727262117948) (lf 1400995))) (node (node (lf 13355786375) (lf 32439284441139) (lf 729113) (lf 102264245534736)) (node (lf 5570256915) (lf 33539064487963) (lf 127558852821158) (lf 12483674170)) (node (lf 120409073868939) (lf 1679561) (lf 63228495937586) (lf 136355146301546)) (node (lf 127005338443943) (lf 1695823) (lf 3244303) (lf 127005338443943))) (node (node (lf 2885902347) (lf 6863008549520194945170) (lf 14698496154) (lf 11678220316)) (node (lf 30238650343447) (lf 35738222026781) (lf 128108541313192) (lf 12214640694)) (node (lf 17594266632214) (lf 127007083520135) (lf 112434676543674628493180980) (lf 17594266632214)) (node (lf 11879653513) (lf 5436465229) (lf 3211569) (lf 11879653513))) (node (node (lf 43432789811215) (lf 31339772796967) (lf 6241787937) (lf 105563719991326)) (node (lf 31338296188951) (lf 139101174472861) (lf 1941613) (lf 119859653066816)) (node (lf 4362346525) (lf 1044949476249747592) (lf 66527500640313) (lf 4362346525)) (node (lf 8633913990596238000266) (lf 7718199315) (lf 3293509) (lf 8633913990596238000266)))) (node (node (node (lf 1204363) (lf 35737416572945) (lf 5973368903) (lf 3342701)) (node (lf 114910844690577) (lf 136902151184567) (lf 57731273482311) (lf 14631067738)) (node (lf 50031738707979) (lf 35738154893360) (lf 7248609360) (lf 128657491050586)) (node (lf 1417379) (lf 1053955576194228362) (lf 16980541628) (lf 1417379))) (node (node (lf 11208417415) (lf 32439284424723) (lf 8120901705) (lf 136349106503696)) (node (lf 10403111059) (lf 32989308600346) (lf 1908841) (lf 14631157850)) (node (lf 103914386137229) (lf 1630279) (lf 134156727894194) (lf 138555109113976)) (node (lf 127005338427527) (lf 43985767317574) (lf 3195173) (lf 127005338427527))) (node (node (lf 10403045515) (lf 7852171315) (lf 6241869901) (lf 113260167282716)) (node (lf 2080563219) (lf 68723570860061) (lf 59930565173291) (lf 136351656640566)) (node (lf 10805829775) (lf 1646665) (lf 136905641320629) (lf 10805829775)) (node (lf 1400875) (lf 663629) (lf 3277107) (lf 1400875))) (node (node (lf 87420906365067) (lf 30790016876566) (lf 6174670880) (lf 10604027934)) (node (lf 828750302635278484) (lf 1581243) (lf 68726792478765) (lf 133053792796736)) (node (lf 88521357631633) (lf 58829979639883) (lf 66527433523256) (lf 88521357631633)) (node (lf 7315234859) (lf 133604958691475) (lf 3342663) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 106114751783085) (lf 5906251846) (lf 3309941)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 57181517660198) (lf 15704809578)) (node (lf 87421711769739) (lf 869298094524989600) (lf 1990771) (lf 15435874405)) (node (lf 1482925) (lf 6241755211) (lf 3187075) (lf 1482925))) (node (node (lf 110511187370119) (lf 92487031301390908245950482) (lf 51133398212635) (lf 100065759117336)) (node (lf 14161240211) (lf 103916399648923) (lf 66527500755017) (lf 16241770610)) (node (lf 846764701413228684) (lf 56629748359175) (lf 68727597867123) (lf 846764701413228684)) (node (lf 3288670247) (lf 114912858300615) (lf 3326245) (lf 3288670247))) (node (node (lf 13624369291) (lf 4279914871868140961812) (lf 8389369941) (lf 133051376877596)) (node (lf 3691241495) (lf 68723839311901) (lf 58830449360938) (lf 119859250413626)) (node (lf 35736342749213) (lf 5973352521) (lf 139104933028053) (lf 35736342749213)) (node (lf 10994736873683535806474) (lf 114912858284177) (lf 3277113) (lf 10994736873683535806474))) (node (node (lf 113809185431687) (lf 1515577) (lf 106993846205060452603936802) (lf 136350046027806)) (node (lf 1269787) (lf 1532087) (lf 68726792233005) (lf 16241279043)) (node (lf 106113677861009) (lf 99739700883462732043010058) (lf 16712106168) (lf 106113677861009)) (node (lf 11879686315) (lf 133055538421906) (lf 3162451) (lf 11879686315)))) (node (node (node (lf 2617434119) (lf 106114751766673) (lf 729173) (lf 3219847)) (node (lf 1812127763) (lf 136901614182553) (lf 128108608643239) (lf 16644333688)) (node (lf 120409073885339) (lf 811075) (lf 63228563054643) (lf 16912449637)) (node (lf 56628540137479) (lf 14027432139) (lf 3285391) (lf 56628540137479))) (node (node (lf 1138699) (lf 133602810945683) (lf 50033282596890) (lf 133051108442136)) (node (lf 117108525670547) (lf 102816351084699) (lf 108807751456828358694338600) (lf 105565330604086)) (node (lf 18144022454295) (lf 6912794631) (lf 68727597867093) (lf 18144022454295)) (node (lf 7046832169) (lf 114363102445710) (lf 3326247) (lf 7046832169))) (node (node (lf 112710479126669) (lf 12685090997) (lf 8389369885) (lf 10940039198)) (node (lf 819742003801809042) (lf 139100906021021) (lf 129758144512170) (lf 133053390143546)) (node (lf 35736342749201) (lf 15638012103) (lf 1135043461982617780) (lf 35736342749201)) (node (lf 129204361715851) (lf 6107603027) (lf 3178821) (lf 129204361715851))) (node (node (lf 113811198697611) (lf 35737953558553) (lf 128658297348258) (lf 12214255651)) (node (lf 50029859676187) (lf 1499295) (lf 130307900154029) (lf 13825253454)) (node (lf 352291) (lf 129206509478091) (lf 68727329366109) (lf 352291)) (node (lf 15906349229) (lf 7852433491) (lf 3342685) (lf 15906349229))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 14295916693) (lf 3309929)) (node (lf 79724190736521) (lf 66524816023593) (lf 893029) (lf 12886237248)) (node (lf 50029859659787) (lf 35738222010401) (lf 7315726385) (lf 138552290541646)) (node (lf 1466531) (lf 129206509461643) (lf 68726725247036) (lf 1466531))) (node (node (lf 10134610055) (lf 63225610018867) (lf 8120901705) (lf 105562780467216)) (node (lf 10403094675) (lf 32439015923739) (lf 1044962122311188646) (lf 12886327360)) (node (lf 1286173) (lf 1745097) (lf 134706483716307) (lf 138554169589866)) (node (lf 127005875314855) (lf 44535523139655) (lf 3244315) (lf 127005875314855))) (node (node (lf 5033385995) (lf 1482805) (lf 120410617757850) (lf 100066027552796)) (node (lf 2080579607) (lf 68723839311931) (lf 136355079848104) (lf 126456051843126)) (node (lf 17594266632206) (lf 127007486173319) (lf 112434676557187076642734132) (lf 17594266632206)) (node (lf 15637815465) (lf 5436465225) (lf 3244337) (lf 15637815465))) (node (node (lf 43432789794827) (lf 31339772796951) (lf 5973352481) (lf 10603749406)) (node (lf 101715094446217) (lf 139100905971869) (lf 8389501035) (lf 12885729344)) (node (lf 4362346521) (lf 1663051) (lf 66528238960728) (lf 4362346521)) (node (lf 1417261) (lf 102158438020455122562727954) (lf 3342661) (lf 1417261)))) (node (node (node (lf 1335435) (lf 4362477609) (lf 5973368855) (lf 3285391)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 57731273482279) (lf 15435874339)) (node (lf 85232590831888008332066826) (lf 35738154893344) (lf 7248609328) (lf 133055537627226)) (node (lf 1482915) (lf 1053962173263995018) (lf 16980476092) (lf 1482915))) (node (node (lf 13355901063) (lf 63225878470707) (lf 8120901657) (lf 138548129792016)) (node (lf 12013723795) (lf 32438948806682) (lf 8121032807) (lf 1425509)) (node (lf 6936696433977169445004) (lf 5302198343) (lf 134156727763122) (lf 6936696433977169445004)) (node (lf 127005875298439) (lf 43985767317518) (lf 3227941) (lf 127005875298439))) (node (node (lf 11476787339) (lf 4094107701) (lf 8389369947) (lf 119857237147676)) (node (lf 3691175955) (lf 35738221977629) (lf 59380809351242) (lf 138550679928886)) (node (lf 10671579279) (lf 5436416071) (lf 139104664576213) (lf 10671579279)) (node (lf 58827831877675) (lf 663625) (lf 3309875) (lf 58827831877675))) (node (node (lf 113809185431691) (lf 30239925518358) (lf 5906235424) (lf 126454441230366)) (node (lf 828746454143238280) (lf 1581239) (lf 8389501005) (lf 136352327729216)) (node (lf 88521223381137) (lf 50033081278475) (lf 136905641238713) (lf 88521223381137)) (node (lf 4094042157) (lf 133605361344659) (lf 3162443) (lf 4094042157)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 5906251798) (lf 3342709)) (node (lf 7674638256168252850312) (lf 106115288604825) (lf 57181517430822) (lf 16241279011)) (node (lf 120407194837147) (lf 581699) (lf 64329148555347) (lf 15704342629)) (node (lf 98967590600866) (lf 7315497035) (lf 3195139) (lf 98967590600866))) (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 50583642456138) (lf 102264782405656)) (node (lf 14161436819) (lf 12550824107) (lf 66527500754985) (lf 16644423800)) (node (lf 846763051944411276) (lf 6912860231) (lf 66528306159701) (lf 846763051944411276)) (node (lf 3825541159) (lf 114363102478534) (lf 3162407) (lf 3825541159))) (node (node (lf 13624500363) (lf 12416622771) (lf 6241820701) (lf 136349911810076)) (node (lf 3691175943) (lf 95507501207548606221221916) (lf 130307900334283) (lf 12483076154)) (node (lf 2214846493) (lf 7047094345) (lf 139104933028021) (lf 2214846493)) (node (lf 129204361732267) (lf 114912791199944) (lf 3244349) (lf 129204361732267))) (node (node (lf 113810124972175) (lf 35737953558581) (lf 106994141352965631956762658) (lf 138549069316126)) (node (lf 17044376608787) (lf 1532079) (lf 110016824868412175078228012) (lf 16643981379)) (node (lf 864779649745649808) (lf 99740291179273090748661770) (lf 136905574121656) (lf 864779649745649808)) (node (lf 12684992683) (lf 1744981) (lf 3277139) (lf 12684992683)))) (node (node (node (lf 4764917767) (lf 106114751733905) (lf 8120901717) (lf 86871082516496)) (node (lf 3422740499) (lf 9150449853405433594024) (lf 128108608413863) (lf 16912449571)) (node (lf 120407194820755) (lf 630857) (lf 63779392733266) (lf 128658296356966)) (node (lf 10846928731713944436742) (lf 15906480331) (lf 3293443) (lf 10846928731713944436742))) (node (node (lf 1812062219) (lf 133603213631667) (lf 120410684874907) (lf 136349643374616)) (node (lf 99516339658901) (lf 1548349) (lf 136904835915977) (lf 12214362166)) (node (lf 18144022454287) (lf 98531217785703672605851654) (lf 68727597867061) (lf 18144022454287)) (node (lf 7046897705) (lf 113813011087502) (lf 3162411) (lf 7046897705))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 105181121517887267174711324) (lf 11678236702)) (node (lf 819742003801809030) (lf 106115557138589) (lf 1062978719843958954) (lf 136351925076026)) (node (lf 2214846481) (lf 13490512009) (lf 2039929) (lf 2214846481)) (node (lf 129205167022219) (lf 7718215763) (lf 3195205) (lf 129205167022219))) (node (node (lf 113810124955783) (lf 66524816023607) (lf 133056343859362) (lf 12215148598)) (node (lf 50031738724379) (lf 1433759) (lf 139104127393965) (lf 126457662455886)) (node (lf 417827) (lf 129207314784459) (lf 68727329235005) (lf 417827)) (node (lf 15906218125) (lf 6241853525) (lf 3318163) (lf 15906218125))))) (node (node (node (node (lf 1204359) (lf 1450033) (lf 16443416725) (lf 3342697)) (node (lf 114908697059469) (lf 66524816023577) (lf 958565) (lf 13825064995)) (node (lf 50031738740763) (lf 35738221944865) (lf 7315529777) (lf 14630559834)) (node (lf 1859747) (lf 129207314768011) (lf 16980541676) (lf 1859747))) (node (node (lf 11208351879) (lf 32439150206995) (lf 8120901657) (lf 128652524994576)) (node (lf 12013707411) (lf 32989308665898) (lf 127558852591782) (lf 1425475)) (node (lf 33537319477275) (lf 1745101) (lf 134706483716275) (lf 136355683172466)) (node (lf 127004935774343) (lf 44535523106831) (lf 3277083) (lf 127004935774343))) (node (node (lf 5033517067) (lf 3825639475) (lf 120410617757850) (lf 102265050841116)) (node (lf 3691192343) (lf 68723570860085) (lf 1925227) (lf 128655075131446)) (node (lf 17594266599438) (lf 113263121064070) (lf 139104933028083) (lf 17594266599438)) (node (lf 15637881001) (lf 663631) (lf 3326257) (lf 15637881001))) (node (node (lf 43432789794823) (lf 30790016974886) (lf 6174736464) (lf 113260301500446)) (node (lf 6789122479188201341064) (lf 139100905906333) (lf 7315742797) (lf 126456722931776)) (node (lf 4362346513) (lf 50033081294923) (lf 66528238960696) (lf 4362346513)) (node (lf 3288703019) (lf 133605361361107) (lf 3162439) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 4362477585) (lf 5973270551) (lf 3178869)) (node (lf 7674566190327676371080) (lf 106115288703129) (lf 57731273252903) (lf 15436374118)) (node (lf 85232590957988797898440714) (lf 35738154827808) (lf 7248412720) (lf 136354072559706)) (node (lf 1417385) (lf 1679437) (lf 139104597409980) (lf 1417385))) (node (node (lf 13356032135) (lf 63225610002451) (lf 1794139) (lf 86871619387416)) (node (lf 14161207443) (lf 12685107379) (lf 7047274569) (lf 15436464230)) (node (lf 720662262378037388) (lf 56630151028807) (lf 133605831098546) (lf 720662262378037388)) (node (lf 6715398561535624495238) (lf 43985767284750) (lf 3260709) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 7852204085) (lf 6241869853) (lf 10469810204)) (node (lf 30238650327047) (lf 68723839311925) (lf 59380809351210) (lf 105565599039546)) (node (lf 720663361889681550) (lf 5973286983) (lf 139104664576181) (lf 720663361889681550)) (node (lf 58827831861259) (lf 663569) (lf 3326259) (lf 58827831861259))) (node (node (lf 87420906365063) (lf 12416639155) (lf 1859683) (lf 128653464518686)) (node (lf 828750302635278472) (lf 1581231) (lf 8389500973) (lf 138551351017536)) (node (lf 106113677893785) (lf 58829174300683) (lf 16712106216) (lf 106113677893785)) (node (lf 7315267629) (lf 119860996235410) (lf 3244363) (lf 7315267629)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 5906153494) (lf 3252619)) (node (lf 7674638256168252833928) (lf 136902151184553) (lf 56631426072614) (lf 16241680498)) (node (lf 120407060603027) (lf 614467) (lf 64329148555315) (lf 16241279077)) (node (lf 1368103) (lf 6241787981) (lf 3227907) (lf 1368103))) (node (node (lf 110511187435657) (lf 133602945179827) (lf 50583642456090) (lf 105563317338136)) (node (lf 46732801122323) (lf 12550824091) (lf 8121032777) (lf 16912859260)) (node (lf 846764701413179532) (lf 5302181895) (lf 66528306159669) (lf 846764701413179532)) (node (lf 7046766631) (lf 936862535504150670) (lf 3211559) (lf 7046766631))) (node (node (lf 86321394720907) (lf 12685058227) (lf 8389369933) (lf 138548935098396)) (node (lf 87421443301523) (lf 95509714816837451367415836) (lf 130307900137643) (lf 126456320278586)) (node (lf 35736342749209) (lf 7047159881) (lf 1117027414004367540) (lf 35736342749209)) (node (lf 129204227498123) (lf 114912656949392) (lf 3277117) (lf 129204227498123))) (node (node (lf 113811198713999) (lf 66524279136309) (lf 106994141370980030466244642) (lf 1425443)) (node (lf 17044376608779) (lf 1532063) (lf 139104127639757) (lf 16912449603)) (node (lf 1335331) (lf 99740291233316286277107722) (lf 16712007864) (lf 1335331)) (node (lf 15906218155) (lf 5973385299) (lf 3342675) (lf 15906218155)))) (node (node (node (lf 4765048839) (lf 864788446778294416) (lf 729161) (lf 11678122000)) (node (lf 5570224147) (lf 1531963) (lf 127008828350631) (lf 16912769148)) (node (lf 120407194820747) (lf 696393) (lf 63779392733234) (lf 136354877866086)) (node (lf 10847144904496058220550) (lf 15906513101) (lf 3326211) (lf 10847144904496058220550))) (node (node (lf 2885804043) (lf 133602945163411) (lf 14698561738) (lf 138548666662936)) (node (lf 117108525703317) (lf 35738222026805) (lf 136904835915945) (lf 113261912113206)) (node (lf 18144022421519) (lf 127007486189767) (lf 66528305913909) (lf 18144022421519)) (node (lf 12416524455) (lf 1712209) (lf 3244331) (lf 12416524455))) (node (node (lf 1171471) (lf 16443220149) (lf 6241853521) (lf 100066161770526)) (node (lf 819742003734659206) (lf 106115557073053) (lf 129758144315562) (lf 138550948364346)) (node (lf 4362346527) (lf 15638077641) (lf 66528306077753) (lf 4362346527)) (node (lf 6862972516324592599178) (lf 7718264915) (lf 3227973) (lf 6862972516324592599178))) (node (node (lf 113811198697607) (lf 66524279136297) (lf 133056612294818) (lf 12482723875)) (node (lf 32437673615379) (lf 864793395251757214) (lf 130307833036972) (lf 128656685744206)) (node (lf 811043) (lf 120410282221707) (lf 68727262249052) (lf 811043)) (node (lf 8707709976289488486540) (lf 7852466261) (lf 3162467) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a92396c48509e9 0xeaa397c61f041e 0x5fc2494731878e 0xd641dc473382f2) (w 0x41c0a14735877a 0x19cc36e815f0e6f 0xf441dc47398e1e 0x128239ec0770e77)) (q (w 0x57c236473f88f2 0x1d0e25685648e83 0x1d1638481070dad 0x16c23a3c3cf0c39) (w 0xc840c485e30bfa 0x1d2e11f80108e93 0x13123a6c381087d 0xf4c194474f8382))) (q (q (w 0x185c304475187a2 0x13d619084f50bbe 0x104a304c32b0775 0x76433047538656) (w 0xf4c1dd41d98cba 0x1d5e08381448eab 0x1b743acc42108d9 0x1d762b185108eb7)) (q (w 0x423afc31108da 0x17223b0c1850482 0x62411985a90c32 0x1d8e13e82668b93) (w 0x156a185c2c50615 0xb1c2c0476584ba 0x30c0a347678a7a 0x954121476982b2)))) (q (q (q (w 0x7d40fb85888ed7 0xbc4177865c8edb 0x1dc617181368edf 0x42345c68b0021) (w 0x1a14008469f8d3e 0x1a0634080108d0b 0xaa23b9c3790885 0x19f400847758442)) (q (w 0x1dde21086ca8cfb 0x6242e8861b0b55 0x8d42cd85ca8ba3 0x176c190459b8b5e) (w 0x6242d085b28b97 0x16ce2a385728b43 0x14aa3bcc0b10021 0x11e426d477b8a8e))) (q (q (w 0x1dfe13985728efb 0x195a3c0c383087d 0x12523c1c2c50586 0x19e40084785895a) (w 0x1e26238866e8f0f 0x13ec26e478b8ce2 0x1ad23c6c37b03aa 0x7ec26f478f8842)) (q (w 0xe7c280479183ea 0xc9419383d68f27 0x1e5e1a283ba8f2b 0xeec1de839b0719) (w 0x63c0c9829c8f33 0x1e6e1df83ba853b 0x16a43cec6190b21 0x19ca3cfc1890006))))) (q (q (q (q (w 0xa3d0c6750a66 0xd222c8c5930b22 0xb41dd459386b2 0xef42c983b88f47) (w 0x9ec13e863c8b27 0x1a8413e86a48f4b 0x11f60c3847c8f4f 0x13823d4c3810779)) (q (w 0x161a027c04d009e 0xaf42c547ab8a62 0x198a3d7c5310f5b 0x138c3d547b184fa) (w 0x14c42c547ab8a3a 0x163412f85868f67 0x1ede11682a88f6b 0x134a3dcc40307e1))) (q (q (w 0x138c2c647bb88e2 0x17ce30c85f28f7b 0x176c2f6c6190bd9 0x1e1a3dfc32106e6) (w 0x162a03ec07d0102 0x13942c240818aa6 0x1f0e17e86a48f83 0xee23e2c4e50a1d)) (q (w 0xb2c32447c78096 0x1f0e3e186628f93 0x156210fc193043d 0x15662b7857704ba) (w 0x1f2e37384710dd1 0x15ba3d5c7ab0999 0x71c26147cd8a62 0x1e1a3e7c56f0ae6)))) (q (q (q (w 0x1e742ed47d1823a 0x1e7a3cec3210006 0x16323e9c2230456 0xf3c23647d5857a) (w 0x1f661be84428faf 0xed23edc3e70881 0x71c2b947dd8702 0x166c0c447df8ade)) (q (w 0x7ec26a84fe8b37 0x162c2c38529073a 0x1f8e06281428fc3 0x15a224fc49f08f9) (w 0x113421a47e58a66 0xd9c1b6879c8fcf 0xd7c1ac84a68fd3 0x1fae0fd858686b3))) (q (q (w 0x110421f80530715 0x96c0fd81948fdb 0x1fbe2b987df0b0e 0x1fc626982a50a45) (w 0x14a425585310ac9 0x139426647f38942 0x1fde08384388feb 0x1fe61f083db0f39)) (q (w 0x125c24884b10339 0xdac07d84388ff7 0x1ffe07c81428ffb 0x1f1a400c44d0871) (w 0x17642f847c780a6 0x200e00183750b3e 0xdec402c4f709b1 0x187c0b387d6900f)))))) (q (q (q (q (q (w 0xf3428548098d4a 0x152426244af895e 0x203605f86429017 0x11a2407c3c70a15) (w 0x34c0a14811889e 0x20561e2846c9027 0x190a40bc1550c85 0x160422882bd026a)) (q (w 0xb6c32148198afe 0x113422786b705b7 0x207622684689037 0x153435b844d0afd) (w 0x1794190481f8a62 0x46c40b81428bcb 0xbc251481781e6 0x14040c7880b0942))) (q (q (w 0xc9c23c85290a9a 0x208e25684909043 0x1dbc35248258d5e 0x20a62a487ce904f) (w 0xbdc35282c50d45 0x142a415c65d0ede 0xefc41486b5095a 0x1abc2718349076a)) (q (w 0x20be0698416905b 0x1a8c418c2c50b09 0x19743b782f70d4a 0x208a41ac82f1067) (w 0x207c294846f066a 0x7743b0481f89c6 0x207e40f86b483bb 0x20de35282c50b01)))) (q (q (q (w 0x20e608382c50551 0xbec176865d0d4a 0x203640684089077 0x20a440f483d88a2) (w 0x1abc355882d0d52 0x90c00581de903f 0x207e21f881e905b 0x197241fc7430d5d)) (q (w 0x11442bf484185ee 0x7f409a86431087 0x4428080b103f6 0x1adc2718679070a) (w 0x1240298818908b 0x138c35588450712 0x101c298852f064e 0x1354294854d0d6e))) (q (q (w 0xe1c3bc84409033 0x135433c852f1032 0xa041344779903e 0x14c441f4819818e) (w 0x1a8a40fc5490d6a 0x211611e883b9076 0x1aac40f852d0442 0xee401483b4903f)) (q (w 0x21261df8466908f 0xcd441a484b908e 0x138c226884b0d52 0x1f3c35a48358d42) (w 0x1aac40f88349097 0x1e3a40fc6af0ef2 0xaa240fc81f1052 0x90c17d865d020e))))) (q (q (q (q (w 0xaf415782570d46 0x1c11086790b16 0x1adc3bc854d0a5a 0x9a240fc6ab103e) (w 0x19743d3883581a6 0x90c35082f705d6 0x1adc42282210cf2 0x15242a682210d6a)) (q (w 0x1354294852f0aa2 0x1de400386ab103e 0x20da422c43f103f 0xadc351824305da) (w 0x15442a686b70cf2 0x14a429787db0a62 0x138c40f884509aa 0x77a3bcc779000e))) (q (q (w 0xe143a542bb8576 0x12842518347035e 0x63c0fb880b09c2 0x2084193850108f2) (w 0x14a42a6852f0cf2 0x15fa3a5c77908f2 0x1adc29487798a62 0x207e03a865c9017)) (q (w 0x211c1a448218c3e 0x208c4254837876a 0x1abc41b86a9066a 0x1a92293c46f0a4e) (w 0x1de4296484585da 0xe74271880b0a4e 0x13dc35b844d073e 0xaea293c74b0652)))) (q (q (q (w 0x10fc35542bb80a2 0x1d2c194839d0a4e 0x6940ee882c8a4f 0x12fc25084a3005e) (w 0x138412c81950ab6 0x149c23c85290a5e 0xca41ce84f709f6 0x1f3a293c6790e96)) (q (w 0x19723a5c4e30ef2 0xa34318477982be 0x1adc226874a9017 0x100c3e7482d89ee) (w 0x149c41683291097 0x20dc1df850a905b 0x1ad4256880f0d52 0x20b635784e3105a))) (q (q (w 0x2092425c84b0a4d 0xeec300832b08ee 0x187c2f180730bfa 0xf341e783cb0642) (w 0x1ab433b86a7077e 0x1aa41c280110a16 0x212c35a84ad101e 0x138c26385130cf2)) (q (w 0xe7419483eb07ea 0x1972425c6af0a4e 0x20b2426c61f02ba 0x116c3a5482d9096) (w 0x1440ef811b0c86 0x110c33c852509c2 0x13dc35b839d09f6 0x20b435583e70652))))))) (q (q (q (q (q (q (w 0x1aa2292c7cf0a4e 0x1ad4256880f106e 0xca41ce839f0a4a 0x138c41686ab07ce) (w 0x176a292c6af0a4e 0x176e19085ff0c32 0x11443a5c3650869 0x15ca416c64309c2)) (q (w 0x6fc2bb484b84de 0x652427c4bf0946 0x100c2a5832909f6 0x11e4427857310a3) (w 0x12fc0d284a290a7 0x151c3f7858a90ab 0xe2400283468fdf 0x202e40586a090af))) (q (q (w 0x14ac42cc0b507dd 0x138415d844290b7 0xf9c194839d09f6 0x177c19042bb88f2) (w 0x7f409a882c8bbf 0x101415b82b5055e 0x9541f78243032a 0x214429580b504de)) (q (w 0xf64217884f10a6 0x1fbc35b852508f2 0x42137c6790a4e 0x12fc02884a3034e) (w 0xe7442884e10886 0xfb415d83290a56 0x19e413786ab07ce 0x69e29284790a4e)))) (q (q (q (w 0xd1a137c3c708cd 0x1284157c4a3005e 0x12a215dc4ab056f 0x12ac28547ef868a) (w 0x12843a784a8905b 0xf643c784128e9f 0x69c3a7832b0a4e 0x20aa0d3c52508f2)) (q (w 0x149615382ad020e 0x209a293c5470b0d 0x187c428c15d02ce 0x1adc2a387ce90a7) (w 0x217e1be843e90bb 0x149c35b48618d56 0x1fa4066841890c7 0x11dc24b819b0ff2))) (q (q (w 0xc842f185fd0c02 0x1cc420f841b06da 0x21961e3833508ce 0xefc1e8885308d5) (w 0x2194354837b106e 0x1ab433b86a7089a 0x1abc194838f098e 0x219619488610d42)) (q (w 0x2192433c37b106d 0x218e0d388630a26 0x11dc3fd8017092d 0x178c2fe86010b72) (w 0xebc20f841b0642 0x1ab433b86a708ce 0x11aa3fdc3c7066a 0x1aa41bd8837077e))))) (q (q (q (q (w 0x197435287fb02be 0x144c22682fb05da 0x984357838f098e 0x2174431832910c2) (w 0x178e2f183208ff7 0x14c442ec46f0a51 0x218e25687430922 0x14a429782590ab5)) (q (w 0xdec424883690cb 0x1e3c226826f0d52 0xca443087fb0652 0x218e43186ae90c3) (w 0xb8c0ae88110c85 0x187c404858d0ede 0x20261bd883707a2 0x2024354833510c5))) (q (q (w 0x1ad435781a70f1e 0x218435b885f0d56 0x13d23fdc7fb0652 0x55423444f583de) (w 0x5640b288269013 0x57c0b388209023 0x3ec16d86a29043 0xbcc35042db820e)) (q (w 0xc3c35248618d46 0xad429286a290d3 0xc3215ac2210396 0x20a43fd45258efe) (w 0x21ae42086a28eff 0x1dfc35a878f107d 0xbcc41d486d8a62 0x21aa40cc8190d42)))) (q (q (q (w 0x102241dc0fb01fa 0x20ec4064409817e 0x137c1b2883d0872 0x88440c8631056a) (w 0x21b435a87fb0a5a 0x1ada3fdc1a70efe 0x69c3fd880d8b0e 0xcd441247fb90da)) (q (w 0x1d3435486af0d6a 0x11bc3bf87fb0d56 0xe223bfc86d0a52 0x1fee26d84d900aa) (w 0x1a8240cc44d1019 0xcd41d5483b81a6 0x21b619a8730907b 0x21be0c784c5056d))) (q (q (w 0x7d615881f503bd 0xadc3c784ab0ac9 0x152429882b18d6a 0xad435548718a52) (w 0x153435b88710702 0x1364294852f0efa 0x21c63bf81a708f2 0x1aac2c682b50d6d)) (q (w 0x7d4438832906fa 0x11e429784d900aa 0x19e40d3877f0efa 0xad60c3847a83eb) (w 0x11fa0d7c181035d 0x60c0ef447b830e 0x7860c181e083bf 0x6c20f1c18303c5)))))) (q (q (q (q (q (w 0x61412141b18302 0x11fe0c2876a8487 0x1f2180c3010e5d 0x5ec0e9407980f2) (w 0x74e243854280fb 0xdd21bbc31706ed 0xc5c1b94375862e 0x12ee24184ba86e7)) (q (w 0x15022a1c4870a89 0x5f411a4541890e 0x8ce0be8232846b 0xf920cec1790339) (w 0x5ec0e843e58632 0x67e0bc819e83a3 0x11d219ec3150679 0x5fc239447582fe))) (q (q (w 0x11de0bf847688e7 0x200a2a2c17d0b91 0xc5c3f445c9862e 0x1dae18c87f88cf3) (w 0xa2cec59d0005 0x1654001459f8b3e 0x165e2cb80028b2b 0x622001c5990005)) (q (w 0x16ac0c445998b52 0x16ae2d681888b53 0x6222d6c5af0311 0x177419041898b62) (w 0xc862f083208b5f 0x179a2d8c6190bfd 0x18642da45dd8c32 0x16f630c85bc8b6b)))) (q (q (q (w 0x16a22cac61b0b29 0x186c2d745a98c36 0x165e30b85968b5f 0x177a2d5c6170b55) (w 0x183400145df8c2e 0x16b630685ac8007 0x1672190c60d0641 0x17f42f1459d8bfa)) (q (w 0x16ee2ec85ba8bc3 0x173a2e3c5d90b8d 0x17642cf45cf8bb2 0x6060c080108b3f) (w 0x420c6c18d0021 0x5dc0084187830e 0x60e0c1801082ef 0x420c2c1850021))) (q (q (w 0x196c008418b8316 0x178e34780108bb3 0x422f3c6970021 0x1a4c00845fd8d36) (w 0x2600481948023 0x652006c00d0329 0xc6c23a400f801e 0x11ce18d8472832b)) (q (w 0x65223ac31b08ed 0x120423941958902 0x11d6240847488e7 0xec223bc32b0769) (w 0x17fe21d84190282 0x612306c36b1079 0xc3230bc00d0012 0xd4c3a446198586))))) (q (q (q (q (w 0x12cc25a87488c37 0x196e17d86a08967 0xaa22e6c59d0b99 0x1a4e161868f81f2) (w 0x1a5e29584030a5d 0x74234dc1450cb9 0x1fd435841098212 0x170408485908eff)) (q (w 0x7ac1cc85e10b96 0x10ec01f8337065a 0xeac26684d3086a 0x19dc35386ad075a) (w 0x7ec27f410986d6 0x161c3f4c58b03d7 0x344065859e8ff3 0x168241ec1471007))) (q (q (w 0x11442c2487185a2 0xcb43ce44518596 0xd143c34873866e 0x21761ec885c90eb) (w 0x17da15dc46f0575 0x243c348778b3e 0x53a43cc00d001e 0x7343a4487b8182)) (q (w 0x21fe3e086b090fb 0x20ee3b782ed1075 0x2206267804706e5 0x3cc441c3d90881) (w 0x221e17986a2910b 0xa46148829710f1 0xa5e27081f70a01 0x1d3c357488989b2)))) (q (q (q (w 0x223606384149117 0x12dc25c81ed0e91 0x142c28785810ece 0xeb401e843a911f) (w 0xa0614085689123 0x224e19b832d0cf1 0x11bc44ac5310a39 0x22662f08604912f)) (q (w 0xaee28e82bb0ac9 0x182620b805f0c11 0x222e19583351115 0x10f43e388470f0d) (w 0x227606988609137 0x190c44fc2e30261 0x13bc27687489143 0x1f4608f87d08e93))) (q (q (w 0x21e2451c4e50a15 0x162c27c88a584b6 0x154c3ef85730b0e 0x22a62a987f8914f) (w 0x22ae2cf85eb0679 0x110a456c0f30881 0x204c40548af81e6 0x22c62a985869017)) (q (w 0xeac1ec8365087d 0xe0444448b38832 0x22d629885729113 0x14cc40648b784e6) (w 0x97c2ab480d8a62 0xaee15d883e8aaf 0x155e2c385570b19 0x20642c581a703d5)))))))) (q (q (q (q (q (q (q (w 0x1acc23383290a9a 0xfc3b541eb878e 0x134c39883ad066e 0x19dc356836b0212) (w 0x11e41584109878e 0x18040ca81090d62 0x119c25b84490bc2 0x1ad435386ad0aca)) (q (w 0x122435483c70d66 0x7ac1c786b5107e 0xeb2158c6a90d56 0xc041b5809300be) (w 0x143c35886a5040e 0xe8427b839f05c6 0x20642c5864309c6 0x14c41e38467089e))) (q (q (w 0x1aac35481eb0562 0x206c2c641eb8d6e 0x1abc23c888a8563 0x7d41ec8413066a) (w 0xaee40682ba8603 0x10c40cc09b0b3d 0x206e1b584d10876 0x27433c88910b3d)) (q (w 0x138c40d84730a46 0x17842f286010576 0xcb419b844b0892 0x104c20a8467066a) (w 0x19dc35386ad078e 0x10d215dc3df0d52 0xe94233481b86d6 0x1ad21d2c413086a)))) (q (q (q (w 0x19c3ce42bb8576 0x1a8c11686a09117 0xf7c1d2489185f6 0x1aac15d81ea874b) (w 0x1a94171858c83d7 0xaee0aa815f0c86 0x11e41ec874b09b1 0x1e3c0f548b983ea)) (q (w 0x22ee408846883d7 0xc3245ec1650c61 0x6e42b348bf82ca 0x11ca460c4b90a22) (w 0x93428f8567095a 0x180446081890492 0x160c27784ed0bc2 0x9bc21584290afe))) (q (q (w 0x15fa461c3c70a66 0x14cc46188c589ca 0xf7c28e48c3889a 0x6242398537118f) (w 0x12dc10485e10c02 0x142c28784ad0972 0x2326224844b078e 0x230c21783a303d5)) (q (w 0x1ab435386770d6a 0x1a94397875e83d7 0x190c318816f02da 0x11ac236844f085a) (w 0x1e3c137416f82a2 0x105441d86a49197 0x155c27188c907be 0x5bc0f583250a26))))) (q (q (q (q (w 0x1adc3c788cb078e 0x1a9c33b86b51186 0xf440c48c38d5a 0x641ef84150876) (w 0x230c1b58731075a 0x112c22485e50f1e 0x5bc0f5834b1196 0x19dc35386ad078e)) (q (w 0xc8c3fd416f8d6a 0x7ae21784791172 0xec240cc47910c9 0x22e619b8417002a) (w 0x1362461c73f0d61 0x93c0e948c988f2 0xc4a0e9c5650ad6 0x10c439848cd85c6))) (q (q (w 0x42446148cf8826 0x180435986af032a 0xcd435386ad0bc2 0xc8430881d30956) (w 0x1ab4467832b065a 0x1124226844b0d4e 0x1e3c0b788cb0d6a 0xe5c1c983aa8213)) (q (w 0x10400a859e82df 0xf92461c3af0756 0x232e2098417013e 0x23460aa8163104d) (w 0x104c20b83e31185 0x17e42fd85df065a 0x12ac0e948d388ba 0x6542d884a10c1e)))) (q (q (q (w 0x53a46ac46f0d5e 0x235e09f865d022a 0x27c1f288c30bed 0xcb446cc413082e) (w 0x17c46b48db878a 0x110a46bc0c102a2 0xc8246ec119070e 0xf642fa81f50696)) (q (w 0x1a9c35684131196 0xf9c0fa48df8d66 0x2bc3c348e18652 0x143c0f6858091c7) (w 0x147c123818909de 0x12dc2f0860108e6 0x14cc3f288c10aca 0x142c2bd85649183))) (q (q (w 0x237c195873e91cb 0x1ab426388c10d66 0x230635786770d4e 0xc2412681ed05a9) (w 0x14cc3f28581111e 0x6243b381d085ab 0x1dfc267836f03ce 0x139428782d5032a)) (q (w 0x1a9c35688c10d62 0x175425686010cee 0x12dc2ef85e10b7e 0x114c47284ab0972) (w 0x1a9c356845b08ae 0x1a9216ac3c708da 0x143c1038309119a 0x234432188d30732)))))) (q (q (q (q (q (w 0x19dc35386ad04e6 0x175635b8151078e 0x1a9c35688d111a5 0xb9443c47e58cee) (w 0x20342c584f9111f 0x1a8425381a50a62 0x235c20a851904d2 0x5bc32183ad0656)) (q (w 0x12ac3f284590726 0x1aac2ea85690ad6 0x203635b83c708da 0x38c13980ef0c61) (w 0xd8420a856b0182 0x1fcc25083d90956 0x236423c832b0602 0x19dc353880d0d66))) (q (q (w 0xb541e3846d02a2 0x38e08486b50f1e 0x133446b85150829 0xe641c98643075a) (w 0x17542b487e508b2 0xc061e3846d0d56 0x17562ef85f908b9 0xe641c988d50999)) (q (w 0x1a9c35688d10baa 0xc0446d88d90656 0x1a9c35780e30d62 0xb541e3846d0cee) (w 0x38e08486b50f1e 0x2094209851511b1 0x38c24483350e86 0x42435a86770d4e)))) (q (q (q (w 0x110a071c3c70f1e 0x1d040d6865d0fa2 0x20ec25386a50f4e 0x235c25583ad06ca) (w 0x20fc2b485650656 0x10043218413082a 0x11b4071845507f2 0x1aac35a878f078e)) (q (w 0x1041bb40e38212 0x13d2084c3af0756 0xb5628585110732 0xe4c2664301895a) (w 0x38c13744f58732 0x17e62d0860681c7 0x7d23d3c37d11c1 0x38a3f2c819064a))) (q (q (w 0x58c32140e38f1e 0x7dc19185008fe7 0x11e446484e1034e 0x454037814e901b) (w 0x18c4321861f01b2 0x544408816302ce 0x1be3b786a50cba 0x2066221805109c1)) (q (w 0x5440aa88a10d49 0x128a450c46d0e82 0x2022460c4a906b6 0x484321865d08b6) (w 0x1943ce41218236 0x233617586a49013 0x234e22180b307e1 0x217e193837d10be))))) (q (q (q (q (w 0x110429680f30ee9 0x132e26582a68eeb 0xfba46ac2c5061d 0x19e246bc3890016) (w 0xcd420948e581a2 0x23a61ec841291cf 0x23922b0c5610b05 0x10dc20c84350202)) (q (w 0x23ae39f86ae91cb 0xf0c476c4ed0a15 0x23be1b284428787 0x2c059838b0885) (w 0x21e21c5c7ed07e2 0x1ebc18648f185b2 0x45432147af8ad2 0x11ac02f845b029e))) (q (q (w 0xcd445980c1075e 0x143c0dd84ba91e7 0xf6428e857b0a16 0x1814479844108e6) (w 0x17840b481150b62 0x115c31886430b96 0x108c20d841f08b6 0x1ab41e3846d08d6)) (q (w 0x1974071855d0d4e 0x5a635986b7098e 0x17c0a780d911c5 0x110c1b28387075a) (w 0x190c31881150882 0x209c0a8816302ca 0x19740b480d9878e 0x136c0e582a682d3)))) (q (q (q (w 0x1a8c35084e3045a 0x20ac17b82fb1066 0x15c2302c47d0cba 0x1f22b8c2730a62) (w 0x1f322d5c5ab0b7e 0xf641948521097a 0x190a2dfc4410fb2 0x3cc08a82a90586)) (q (w 0x1a8411688a70b7e 0x1a9417b82fb0d46 0x16fe071865d0ede 0x1f3608485ed0b95) (w 0x21b420f83350726 0xaa23ecc3fd078e 0x1a8c350822d0586 0xbc417b82fb0d4a))) (q (q (w 0x11ac3ec846c91c7 0x16fc35783c711e7 0x1aac35986a70d5a 0x1aac32e80d9098e) (w 0x12ea06cc6ab02d2 0x114c22b81699132 0x11ac23681bb06ae 0x13942dfc50b0a1e)) (q (w 0x1ab424483c71133 0x1ac4071855d0d4e 0x221429148f58d6e 0x1a8c350822d0552) (w 0x197441582f705f6 0x14742bd84cc910b 0x110422183d906ca 0x23de22d8643022a))))))) (q (q (q (q (q (q (w 0x23e635784711109 0x1adc35886ab11ea 0x23ee22d846a91eb 0x23d606c88f50d65) (w 0x145c0cb830904cd 0x128c2c086a50d42 0x20ac17882fb110a 0x143c255882b8cba)) (q (w 0x1adc35884e50a16 0x1adc35888f9078e 0x11ec35586b311ea 0xbc0d7488581b2) (w 0x224617b889091eb 0x110c1ec83650f55 0x23d425047ab8882 0x132c28f48f58946))) (q (q (w 0x161c2c68531057a 0x23d4255850b09c6 0xbec448884f0d46 0xbde07186b305ee) (w 0x3cc08a88e30c85 0xbdc35784710f56 0x1ac423d86b3078e 0x36432e88850d56)) (q (w 0xbde42788f481b3 0x1a94265c2990c61 0x23e62988524910b 0x213c2bb827111e9) (w 0x8bc35042718946 0xf8c3c38523035a 0x16c42c884730132 0xfd4254832d0b96)))) (q (q (q (w 0xca4195801900ca 0xdf41c38731075a 0xf0c27184d906ca 0x9c425584bd0a16) (w 0x131c33b86a70d5a 0x1a8a117c3c70912 0x32c29188170462 0xfd42e5859107c6)) (q (w 0xca4196801900ca 0xd941be8731075a 0x1a9c356843f0882 0x1a92118c3c70cee) (w 0x57c44248178532 0x15ec2b9846b02b2 0x8c41ec851d0a62 0x12ac25e850b0786))) (q (q (w 0x221623783c701c6 0x102c118845704dd 0x147421f83650e62 0x15bc19285310806) (w 0x8bc23788850ab2 0x8be35b86b301c6 0x1062118c3d9087d 0x2022442c3e30196)) (q (w 0xec41ee83c50782 0x22e444284130756 0x4fc4794809866a 0x131c19a88b3075e) (w 0x8bc35788b3878e 0x1aac06c86a70d5a 0x22e602881de845f 0x119a479c4bd0941))))) (q (q (q (q (w 0x222a47ec4530836 0x20241d8841b00ca 0xf041e28335110a 0xae615c88b89013) (w 0x222e16288f90b05 0x9c444bc8970add 0xeac194840b097a 0x10fa45cc36506fa)) (q (w 0x132c2bb48d391a6 0x11b425e86a502b2 0xdf445c83290e82 0xf1c45386b311a6) (w 0x13e43c8858c8997 0x155414d88788f23 0xb54255856f0aee 0xff4211841f0c62))) (q (q (w 0x1a9c356846b08da 0x132c07148b98af2 0x1e4415c84e08997 0x1ab445942b98886) (w 0x15da3c8c6ab0d4e 0x1e4435748b38532 0x8bc35580d90996 0x1a9425588b2845f)) (q (w 0x5640af850b0c62 0x157435386ad0b7e 0xb1418644cb8912 0x23e60dd81688f23) (w 0x23fe285850f06ae 0x38c35b83c70995 0x240e08b84409203 0x1ac435b84e51201)))) (q (q (q (w 0xc9c20187ec9203 0x1242482c5590ade 0x24142558907866a 0x1abc23880e30746) (w 0x1aac35886b31202 0xeaa480c22f01b2 0x202a404c3351012 0xd9422280f30fc6)) (q (w 0x14c428e83d91012 0x124425585770ade 0x19dc35386ad066a 0x1ffa3f1c47101c6) (w 0xb6439886a3081e 0x1554469887906ca 0x161c2c685d50aa6 0x12fc28584e309ce))) (q (q (w 0x15e435386ad0956 0x107c1fe83c70d56 0x13f43ea830c9013 0x154c43c86a50716) (w 0x9cc12e82990536 0xe8c40485770ade 0x38c35586b101b2 0x11b423584230c62)) (q (w 0x9761178901078e 0x16342bb84e31059 0x18c435282e30532 0x5540ac815f0c86) (w 0xf1c071825d0717 0x1f8a12ec0d91202 0xf1c12e86af0716 0x8bc35880d90d66)))))) (q (q (q (q (q (w 0x366355890101c6 0x1562117c37d1009 0x17c212ec32506be 0x42403280670b3e) (w 0xe2e19a8885075e 0x7462cc85bd03a1 0x142c27ec4ab0941 0x11cc44885228b7b)) (q (w 0x180430284c70912 0x1ab43f383670bc2 0x106c20f83df0d4e 0x1acc06c844d074a) (w 0x40433c46058cba 0x18144728437066e 0xf7c33b86ad0fce 0x11341d2841b083e))) (q (q (w 0x181635980d90d6e 0xcdc1e388c30831 0x11cc29180a10cf2 0x17941ef86770912) (w 0x1ab41b385e10c02 0xb9c2c647d58d4e 0x11cc44a47e389f2 0x178425586010ade)) (q (w 0x1184467832d05aa 0x113c32187e31172 0x1a9c356844b0892 0xf7c2448579098e) (w 0x106c3ea42d5878e 0xe9421b8435083e 0x36407183df05aa 0xb5630284c70d66)))) (q (q (q (w 0x14c42c587df111d 0x1794461809d0a42 0x104c20c845f083e 0x1a9c35683df066a) (w 0x190c224844b0cee 0xd407747d5889e 0x1f8c3ea48058536 0x1814071844f0c86)) (q (w 0xb5435786b301b2 0x17941e388c28c0b 0x107c20d809b06ce 0xe9421b84350832) (w 0x1a9c35683df066a 0xe9635980d90cee 0x22f23eac55510f1 0xa4443c86a50536))) (q (q (w 0x12ac2b785770aaa 0x202627184f90a16 0x190a405c8bd0d49 0x18141d2488f8fc6) (w 0x228a16ac2d50d5e 0x181635883a5878e 0x14c446248958956 0x233e07188bd8ade)) (q (w 0x225406c844d0d62 0x21e244ac2d50d6e 0x1634472c2e505ce 0x206a480c44f0c86) (w 0x138c480890587be 0x38c25f83c70a16 0xb5435884ab112a 0x241a484c6b301b2))))) (q (q (q (q (w 0x1acc48486af08e2 0x241e25582d50d62 0x143c285835111f1 0x1ab427183c70e62) (w 0x2426244855d0d4e 0xcac48081bf0949 0x112c2bb89090e62 0x22fc35244a58892)) (q (w 0x1a84146828b0c62 0x9cc28f82a1045a 0x1a8c2b785770a62 0x133426984e30562) (w 0x1acc25286af08e2 0xb54358836b08f6 0x241c071889501b2 0x1ac448286b28563))) (q (q (w 0x36615880d905aa 0x113c32188e50b15 0xb56227888e8563 0x2032252c3df11cd) (w 0x14ba3d3c4bd0f4e 0x138c2c4488f87da 0xb840b186a4912b 0x96c47288790c86)) (q (w 0x150418f84ba85c3 0x22fe1ce843e863f 0x1a94211816508d9 0xa2e146828b0c62) (w 0xcd4137845311b1 0x236c47c4901878e 0x9bc47e850f08ae 0xf1c27283a51202)))) (q (q (q (w 0x1ac427181ea91b7 0x12ac1e383a50a16 0x23e622680d90746 0x21e414882931015) (w 0x54418986a48523 0x14442358207060e 0x1782405c2bd078e 0x10d420f841b06ce)) (q (w 0x14a430083d90826 0x11bc28984c708ea 0xf400b879c920b 0xf6c1f083c50782) (w 0x206c30688010762 0x183619a844d06d6 0x14c42b6880b0b05 0x125430686b1120a))) (q (q (w 0x23e435783350922 0x19dc35386ad0956 0x15b622680e301b2 0x1d22306c56f01c5) (w 0x1a9424882cf0962 0x18c4300829908ea 0x23f420f84230bc2 0x15dc1e3826f09da)) (q (w 0x144c33b86a70d5a 0xcd4263858301c6 0x138c06c81eb0d5e 0x15b430685310afe) (w 0x1ac20f5c3a3089a 0x14c42bf81eb09ca 0x1adc2b6844d0c1a 0xcd43d386ae83d7))))))))) (q (q (q (q (q (q (q (q (w 0x107c2ef85ef0212 0xf1c13783c311fa 0x38c35386ad098e 0x3640f586ab0d6e) (w 0x1adc25586050956 0xcac19a88ea8787 0x15fc27687cc8adb 0x23f420f856f0a62)) (q (w 0x1a9c35683c704de 0x131c0f586b701c6 0x181606c83c30ada 0x1ac41e188cf0d6d) (w 0x1f6448043c38c0a 0xe9435887a70d5e 0x144c33b86a70d5a 0x1aac07183c30d6e))) (q (q (w 0x181625580d903d6 0x237c2f7841f0bbd 0x1ab4263856d0212 0x16822b6c5130d4e) (w 0x160435281ed059e 0x15bc2bb85310532 0x108c2f281bb0c62 0x139446d83570a1e)) (q (w 0xf1c2b686b1074a 0x157433b86a70d5a 0x1adc22b84530a26 0x3640f580e30786) (w 0x16404641eb8c0a 0x15b60af88408787 0x22522f7c2730aed 0x1816235850b05c2)))) (q (q (q (w 0x2292306c25b11e1 0x15cc293858b03f6 0x3640f585470fbe 0x216c29440d981c6) (w 0x7ae1b2847681c7 0xbac3b787570d45 0x222419388d288ef 0x20dc1da84990f4f)) (q (w 0x11c3df47d98702 0x10d41df81ea808f 0x36435484670826 0x17c03c869a83d7) (w 0x202e1bc88d28f7f 0x1a6a420c3df03d5 0xf6422380f30fa2 0x211c195805f0826))) (q (q (w 0x77a223c3b50772 0x16a42e1469b83ee 0xc942a987ce8b87 0x1cc036878690b7) (w 0x172c2f68374912b 0x4ec410882686eb 0xed41dc832b0832 0x59c02c861e904f)) (q (w 0xa4405f86a5025a 0x15cc3ef86430532 0xca429882bd024e 0x1adc12e857f0b0a) (w 0x225a093c15101e6 0x202428584d90956 0xe442358827024e 0x131c1ba838f072a))))) (q (q (q (q (w 0xf7c35486a70d5a 0x49e02283650d66 0x19742c880d50cb5 0x17c20c883d0136) (w 0xed41dc88270656 0x36435486770d4e 0x97625588a28137 0x9742bb828b05ed)) (q (w 0x12ac19d849084bb 0x14c4050856f0b22 0xdd6238851d0a46 0x1474291824b0a85) (w 0xe562a983288497 0x97412584c911fd 0x26c1df83750d5e 0x172c2f283210c22))) (q (q (w 0x49c358847b06d2 0x36433b86a70d5a 0x18c420d841f0aba 0x1141b288410846) (w 0x1acc1ef8435086e 0x8b40af886a8137 0xa6435086a5024f 0x148c29885730516)) (q (w 0x205c2b943758a3a 0x202621188ba8cb7 0xa4417084f90b11 0x209e45388d28523) (w 0x1564435c4030e99 0xcfc41387d90ade 0x22322acc381076a 0x12641de47d98846)))) (q (q (q (w 0x1e54444856f112a 0x234c193840307d2 0xe042ac88270e9a 0x26c35580d90d52) (w 0x15dc14682f68ab3 0x15cc1068816904f 0x7b429885390b42 0xf2c286857f0bca)) (q (w 0x209c255887f09ca 0x107c20d84230c62 0x97433b86a70d5a 0x14c432d425d8d62) (w 0x1394286857f060e 0x18c441384ab10fe 0x1ac412e84691022 0x10fc1f4889484bb))) (q (q (w 0xca232dc3b911a6 0xc9c40548179152 0x9c425e88171017 0x97435b427188f6) (w 0x1aa42ac847b04e2 0x26c35586b301b2 0x1adc45e86b084bb 0x20dc19288d28ab3)) (q (w 0xae43c9488d8702 0x136427081f7111a 0x1dfa3c9c47d0702 0xcac1da888d86ca) (w 0x1adc2ac84ab0922 0x1ac423880d90d52 0x22c419445598d66 0xaf41708868912f)))))) (q (q (q (q (q (w 0x18142c482990a0e 0x522452c4e30ae6 0x17942cf865d0086 0xf741f184111122) (w 0x2294298851d0a3e 0x138c44b84c109ce 0xde402f84cd09a6 0xcc41da83bb06ca)) (q (w 0x12ac248832b0676 0x1aa433b86a70d5a 0x2024318847101b2 0x66401e879e8677) (w 0x50c13581470336 0x89432e80d302be 0x1a841f1889103ca 0x1a9428e851f10f2))) (q (q (w 0x1554139828d0536 0x15bc2bb88b30a62 0x156440486310676 0x11c433b86a70d5a) (w 0x11a219dc6b30d62 0x162431882e10846 0xb862718573114a 0x1aac35787930675)) (q (w 0x1a8219dc0d90d52 0xa2c352851f024e 0x15bc2bb88b30a62 0xdd420584910956) (w 0x11ac23388110c62 0x1ac4238833b077e 0x1aac12e86af0f26 0x1acc06c86a90136)))) (q (q (q (w 0x49e1c087a68137 0x1054209801d0679 0x26c3c78840803b 0xee212ec6ab0d66) (w 0x1361c284e1009a 0x11a4428865b0c3d 0x2124145c0d90d52 0x36435483810f1e)) (q (w 0x226a12ec09b04ba 0x1d34221833b8166 0x210435543758702 0xa2e359828b0823) (w 0x9c4108845035d 0x12a425083bb0382 0x1a9408b87f28ab3 0x1e1c1ec883b0882))) (q (q (w 0xcac1a28413082e 0x36435484690ab2 0x1aa414583830822 0x1acc23d841101b2) (w 0x97404d878f1092 0x14340f384ce8517 0x17840da818909d2 0x14d429b856b0926)) (q (w 0x20fc25683cd0796 0x11c433b86a70d5a 0x1ad43c784670d5e 0x97414586b30d62) (w 0x8342d0409b8136 0x664249425d8412 0x3cc0a2428b896a 0x34c0a344118cba))))) (q (q (q (q (w 0x190c171858a896b 0x15b62b688cc8a6b 0xca232dc33f03e9 0x1e9e0fa879387d6) (w 0x1fce1a2833f0f0e 0xeec25e87a71129 0x1341bd87f30e7e 0x1a923d3c479101a)) (q (w 0xbee17682fb0ef2 0x190c05c88950775 0x22cc0aa80f106b6 0xdc0a8876f0532) (w 0x140c19584908ef3 0x208441988418776 0x18c43bc86a502be 0xf3c30f83bf1012))) (q (q (w 0x20ce1a087869013 0x178430084751011 0x7ac1ec83db03ea 0x131c28986a70d5a) (w 0xf2c23480d90d52 0x1a92404c467079a 0x20dc31888210ef2 0x1aac1c088110772)) (q (w 0x1abc23486b71012 0xefc1e7861f0f4e 0x364354809b08ce 0x1fd442e84348f4f) (w 0x181c30a831e9013 0x143c0dd81ed0b42 0x150218fc2510a16 0xeea303c5e10c26)))) (q (q (q (w 0x105419580d3103e 0x94430383fb0826 0xbec350887f0afe 0x36435486a70d5a) (w 0xf3430f86b109ca 0x119c1df83cf0796 0x144c35b87a708d2 0xa423d3c6b50136)) (q (w 0x11a4148c5730fbe 0xe7c19d481f8a8e 0x212600c833c908b 0x34c41781070292) (w 0xeec24c856e90bb 0x17a442e865d00ea 0xf641ed85290b5e 0x151c35386ad03d6))) (q (q (w 0x12241e683cb077e 0xf3c30f82fb0d42 0x1aa42b686a308ce 0xbfa2f4c46901b2) (w 0x14d609c81550a6a 0xeec3b9833f102d 0x197403780750fa2 0x15b42f486ab0a6a)) (q (w 0x151c06c86a905f6 0x187c1df8469103e 0xeea2f4c467079e 0x36435487d18ea6) (w 0xde43f4852690bb 0x225442e47e98a8e 0x14a429583d9016a 0xf3c30f85e9056a))))))) (q (q (q (q (q (q (w 0x151c40f8467077e 0x36435486b50f4e 0xf640f545e98136 0x34432e47a78fca) (w 0x1f961958075082e 0xdc41da83b90b3e 0x187c2f2880906ca 0xf3c1e583cd0a62)) (q (w 0xf84233857f077e 0x1ac427281eb07b6 0x19dc35386ad0f4e 0x1e9e06c86a90d6e) (w 0x1dfa404c3811019 0x16c42f681951102 0xf2c1e6853b0b96 0x1ac427284670afe))) (q (q (w 0x12243d386ab1012 0x36435486a70d5a 0x17a435b855d0a26 0x7b428645ed8136) (w 0x6d43a481890b0a 0xf2c1e684930bc2 0x14a4233856b08de 0xf641ed85310a7a)) (q (w 0x1a9c35681eb107e 0x1e9e35784ad0cee 0xf2c1da832b11bd 0x20fc29d8467077e) (w 0x36435486ab0702 0x6e42d0481f8a26 0x1794286856b03da 0x14f429d83cb079a)))) (q (q (q (w 0x139441f887f0a16 0x12b43d3881f0d62 0x1ab435b85ed0d5e 0x17a404d86770d4e) (w 0x69c1bd84d88bdb 0x1342ac833f0fe6 0x11e42348467077e 0x1daa2acc0d90d52)) (q (w 0xdc41da83b90fca 0x74c28184cd06ca 0xc842d88611032a 0xf2c1e6861f0b96) (w 0xf6c23383bf079e 0x1ab42ac86b103d6 0x15e428986770d4e 0x156606c86a90912))) (q (q (w 0xcfc39f835f0769 0x11e41c0822f11c2 0x55448186428f4f 0x225403a83ed0cba) (w 0x14b405884408fcb 0xca43c3854d07ce 0xd1419f838306f2 0x187c3f283bb0772)) (q (w 0x11a423383bf079e 0x36435485590d56 0x156604d85ed0bd2 0x197417587f70d45) (w 0xd9441080750d4a 0x36435483b50776 0x7ac1ec88628bdb 0xf3c30f85ed0656))))) (q (q (q (q (w 0x7ae2348467077e 0xeec19588e910c5 0xefc1e7861f0fca 0x364354846908ce) (w 0x17a42ac81eb0d56 0xf2c30341eb8136 0xc7e2bf831f04a2 0x12f40fa83d90fcd)) (q (w 0xe1435587f30e7e 0x2034404836506f6 0xc7c43f45598d6e 0x1ab42ac86b109ca) (w 0x122428986770d4e 0x1ad435b841b083e 0x181a18fc0d90d52 0xee22acc25107fe))) (q (q (w 0x17a644a8787070a 0x15fa2f6c5490a51 0x1aaa2acc5850ab2 0xed41b283810fce) (w 0x11d4248832b0816 0x15642f085030c02 0x1a9c35683bf0796 0x140e20d841f098e)) (q (w 0xf4c1dd83410bd1 0x20a41f745e9912a 0x36435485e903ea 0x35c07447f3885e) (w 0x57c321865d0172 0xf4c3bc86a502c6 0x214430f8151006e 0xd941e888368ef3)))) (q (q (q (w 0xf641f587e70652 0x187c3f9877903ea 0x1fce06c86a910a2 0x17a41dc83d111c1) (w 0x7d22f4c381112a 0x1aac2f483ed0ef2 0x11ac428861f0fe6 0x1abc35a85130a06)) (q (w 0x108c31880d90d52 0x26c0f586b7063e 0x12c40f685ac8a07 0x1504285850f0c22) (w 0x15641ff82510796 0x139443f84af0afe 0xc7c35785030d62 0x19dc35386ad0d6e))) (q (q (w 0x9460f5809b0a26 0xc7e25e81a70a4d 0x14b43b0823f05fd 0xf6444a807300ea) (w 0xf3c23b84350c3e 0x17c06c86a90c0a 0xd941c083850d56 0xd6c1af83b50776)) (q (w 0x1aa4148831f0f9e 0x12ac3ef857301b2 0x26c12885470ade 0x3540cf42918d6a) (w 0x92418fc26904ce 0x17842f285a10b72 0x11941e5820d061a 0x1ab417086050a1a)))))) (q (q (q (q (q (w 0x12ac13986770d4e 0x1a9420d841f0ade 0x79414686a10532 0x108c318829310f2) (w 0x7ac24487df0ae6 0x1ad404d82510a8e 0x1fa421a86aa851b 0x187c44a83b706ca)) (q (w 0x3643548605079e 0x14ac05a83d90a8e 0xad41ad835f0a52 0x12ac148828d0f9e) (w 0x151c2b9856f0fbe 0x26e04d86b504a2 0x1e3a128c37b0e75 0x26e0f5809b0aba))) (q (q (w 0x1cda0f5c32310cd 0x95c121428d81a6 0x20ec30481468523 0x41c44e42e18ede) (w 0xe040a281470d56 0x11de1dd83b500be 0x11a281c5e10c25 0x11c43bf84cf095e)) (q (w 0x139406c86a70d5a 0x21240a340478d62 0x1040a24605882e 0x18260e7810309a2) (w 0x172c2ee88030c09 0x114c22f83cd0bca 0xd141de460588ae 0x1e543c388950e77)))) (q (q (q (w 0x234c23e80b30232 0x1d341c081270886 0x484441477986ea 0x177419e86a30826) (w 0x18142e580010c12 0x1a9c356846d079a 0x1aac22b84530cee 0x139406c809b089a)) (q (w 0x117c265878e8003 0x11c27286af0002 0x36435487790d62 0x1134355845708a6) (w 0x1acc04d845b0c86 0xefc23640018d6e 0x36435483750243 0x1f5c21085be8997))) (q (q (w 0x1ab402384e5079e 0x134a2dfc6b10d4e 0x21ec20a4605839e 0x16fc30f807502d6) (w 0x1aac08a80d90d52 0x110c1c0844107b2 0x36435486ab022a 0x190c35980010cba)) (q (w 0x1134229845708b6 0x23da0b5c6b70136 0x110c1c086b108e2 0x1aac22d8643022a) (w 0x364354809b089a 0x117c21088988b7f 0xe0435885bf02d6 0x432e81150886))))) (q (q (q (q (w 0x190c35386ad0d66 0x1adc22686ab08b6 0x606c86a90136 0x12240ca888d088d) (w 0x240a0b5c0d90d52 0x176c0b545bf87da 0x1ab423683bf079a 0x115c22984cb0d4e)) (q (w 0x113435580010a26 0x221a0b5c09b0d6e 0x34c41e86a10206 0x17c03c87bf0cba) (w 0xcac19883bb0bca 0x1a9c35684150826 0xfc15645db8cee 0x17d434b80030442))) (q (q (w 0xd0404f88cb0652 0xeec0a181450656 0x4543df86a30cba 0xf6422080f30236) (w 0xde43c380130bb6 0x11b41df84470706 0x5ac35784cb056a 0x115c22986770d4e)) (q (w 0x1aa400085bf0a26 0x1aac22d864301b2 0x5ae04d86b7089a 0x22cc1b183d30e5d) (w 0xcc272882d0a1e 0x1ac43c383290682 0xe041c1837907ce 0x1aa435b84430882)))) (q (q (q (w 0xb1c119403381b2 0x167c01f82ad0556 0x50c06980cb028a 0x1e1c32e80130b9e) (w 0x46c08c81150d46 0x1794318803301e6 0x117c3c7841f0846 0x428985bf02d6)) (q (w 0x114c22b86ab0c86 0x1ab435b844d08b6 0x604d86770d4e 0xce3ab876910c1) (w 0xb6c05c816d0261 0x197401981450c62 0x1d4208805f00ea 0x72019c05f112a))) (q (q (w 0x21a208dc5cb0bba 0xeea0b5c2bd05c6 0xefc30f832b0066 0x1aa423687d70826) (w 0x113c321800101b2 0x1aac35983df0136 0x12fc14d85768467 0xb543ea82b085b7)) (q (w 0x12ac3de850a86c7 0x23941b1847b104e 0x26c227864305b6 0x131c16a88b886c7) (w 0x92a208c09b0002 0x1abc20886b108e2 0x1784318861306c6 0x10843c7841f0846)))))))) (q (q (q (q (q (q (w 0x11241ef823308be 0x1a9c35686ab0896 0x1acc00085790136 0x234c453878e8467) (w 0x36435483810996 0x23ca1b1c0010466 0x111e40b8411867e 0x1a8c0e782c30555)) (q (w 0x1a8406882f30b3e 0x238c32e88130286 0xb842f285d50d4a 0x11b41df8397079a) (w 0x15e433b86a70d5a 0xf741b186b1085e 0x110407986b307c6 0x364354809b07b2))) (q (q (w 0x1972170c0010466 0x3cc3df8145023a 0x7ec3d9411d80be 0xc942ab856509fe) (w 0x1ad425084ab0e9e 0xd8c23d8001088e 0x36435483b506f2 0x48417087530466)) (q (w 0xb84138878e85c3 0x1aa4119800106c6 0xefc420427181b2 0x11c4236811d099a) (w 0x11043a683650d62 0x8cc06c86a9087e 0xb8635982710d5e 0xcea15cc3810571)))) (q (q (q (w 0x11c423687ab077e 0x8cc00082b90d62 0x1abc23e80d90d52 0xae617086b304e2) (w 0x50a170c39f0651 0x238c125865d081a 0x107c2f085d50c26 0x15e435386ad0842)) (q (w 0x13d415c83fd085e 0x423887ab01e6 0x1abc1b186b10136 0x8ce11986b304e2) (w 0xcc1ec865b0775 0xefc1e6861f0236 0x1a9c356846d0fae 0x113c32184490896))) (q (q (w 0x26c00082330912 0x21e208dc0d90d52 0x230412c84a10382 0x7d42978529067e) (w 0x46c35541f588f2 0x151c43186b48237 0xee41dd87e10656 0x1aa43eb861f0066)) (q (w 0x190c000823301b2 0x11b41df809b089e 0x1e4054812e84e3 0x197402e814d0296) (w 0xed423b8033070a 0xf64209832b0776 0x11b41df81eb04e2 0x113c32180d90d52))))) (q (q (q (q (w 0x46c000809b05aa 0x5ac2c6405d8d56 0xd9426684e30a0e 0xcc2d883b9032a) (w 0xefc1e6861f0b96 0x1a9c356846d0fae 0x8cc28980d90d52 0x190c224844b0002)) (q (w 0x1224358809b089e 0x1f4202ec05d0d56 0x1f5c1ec861f0066 0x4227864304e2) (w 0xefc06c86a90136 0xce355805d08da 0x14c42a3883f0d69 0x151c3ef82b080bb))) (q (q (w 0x1aac11980010f1e 0xc42019c0330136 0x46e236856b0a12 0x13fc3b98845117d) (w 0x5362c581fb0297 0x5ae3d385470a4e 0x5363d3814d0b0d 0xde43b9833b087d)) (q (w 0xfb408e844083d7 0xeec3eb861f112a 0x8cc0f58329067e 0x48406c86a90066) (w 0x8cc000814d0a9a 0x47606c86a90066 0x1aa408e816b0f1d 0xcc119800101b2)))) (q (q (q (w 0x3640a586a8823b 0x132c2c3858b03f6 0x172019c0330002 0x41198033023a) (w 0x4761a083ba8067 0xa6430681fb05d1 0x18c42c588e50526 0x151c29387df0ae6)) (q (w 0x1a8a090c78f0846 0x1dcc07982b30552 0xaf40fd822109fe 0x1aa42c3858b0a56) (w 0x484019414b81b2 0x240a000c0010466 0x20ba019c32907d2 0x128441581218656))) (q (q (w 0x1394285850f0956 0x1a843bc86b108f6 0x4231846105f6 0x1134355845b0c86) (w 0x1acc06c86a90136 0x1de4023414d8d6e 0x364354814d0d5e 0x1134355845708a6)) (q (w 0x26c35b845b0c86 0xe0c43a40478d66 0x16f20a6c3b90776 0xd941d9877f08de) (w 0xf4c19483e7087e 0x187c44a814d07a2 0x16fc000846310a2 0x1ac4272845b0c86)))))) (q (q (q (q (q (w 0x26c22686ab1012 0x1adc06c86a9008e 0x225403c884c82d7 0xca405f80e880f3) (w 0x1e1c1a08023005a 0xee41dd838306f2 0x1e4408863102a2 0x116c32180470b7e)) (q (w 0x26c35b844d0d56 0x1e606c86a90002 0x17940f385c70421 0x143c25784d10962) (w 0x45432e815f0a16 0xf9c21f844106ca 0xf4c358832909ca 0x1ab430f85e907a2))) (q (q (w 0x115c22984630d4e 0x190c02385bf0002 0x1aac06c86a908b6 0x1e404d86b7089a) (w 0x5ac357800110a2 0x1e61ef8414808f 0x4dc055808501d1 0xd94079843a810b)) (q (w 0xcac06083bd029e 0x53a055c413082a 0x30441d82ff0222 0x23c0e188e48223) (w 0x1f1c02b81330126 0x5ae1ef84128127 0x22820e1c3bb0656 0x2e432e82e3010a)))) (q (q (q (w 0x208444a80750d4a 0x54440886310386 0x113c321846308c2 0x1aa400080470136) (w 0x2ac17f408581b2 0x15b41ef84151076 0x4230815105f6 0x1aa435586b30136)) (q (w 0x2ec3b840ab81b2 0x208444a80870d4a 0xf441e983290156 0x1acc0008151010a) (w 0x11c355844f0c86 0x214c06c86a90136 0x44420b40858002 0x24c19583450f0e))) (q (q (w 0x15b423081510776 0x26c023800105f6 0x13fa043c0d90d52 0x161c2c581a705ce) (w 0xf441e983290a9a 0x7f40fa84fe8157 0x4c409b80b30742 0x1a9405c82e30b1a)) (q (w 0x18c40438821112a 0x2ac00081511022 0x26c023844f0c86 0x252043c0d90d52) (w 0x143c35282071042 0xac427182e3006a 0x18c402e85870b16 0x54405580871022))))) (q (q (w 0x113c321846308c2 0x36435480010136 0x40428853008e 0xcc0a640858d56) (w 0x20ca019c3bb067e 0x1ad43d58817022e 0xcc3578471104a 0xeec04986b10656)) (w 0x40a8837503d6 0x11c04280d90d52 0x67 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425440),(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1053922586415644778),(14,12027736551604634632264),(25,7674629247319730667635),(35,2064558),(38,1058470171206344843),(39,129207784038539),(46,9335156016811838128216),(55,986383984965722142),(60,63228026224662),(62,1342130966025822218),(64,139104932765884),(66,1786030),(77,1425500),(85,76473524149611251394388113),(108,1425487),(113,1099011914909565140),(132,99740291233318485568880710),(141,544983937785987104),(142,936862535436583047),(144,109407312994335),(147,9298249013467222335695),(165,76473561196236633041232046),(166,69823546693511653247565966),(180,2434149150677748508063339809095720),(181,63228026224710),(183,51132592922694),(187,80273610948643),(192,91819019944070),(193,94018043199622),(194,98416089710726),(195,124804368777350),(196,14905419600110310195234),(197,95117554827398),(198,99515601338502),(202,194621209362531),(206,1324087979945549830),(207,1324114368224616454),(215,819750800968704134),(216,1035927981128999046),(232,247605539200120032794440384522),(233,112434676561689027271131220),(236,1058439931279917086),(238,8966176068551625236614),(239,837765199746654346),(240,1053944579064430763),(241,1053944578930204810),(271,864790646137094288),(279,1139539913509396685),(280,14698496083),(282,11289920815357093109778),(289,837769598330101906),(293,112434676557185976996888658),(296,1058459725644046478),(302,15089887047994768236578),(311,6174736463),(320,544999332492271641),(325,544992186337779753),(326,409860005374984223),(328,851282596369686674),(331,9298226495469085360330),(334,1116998273120780461),(343,8560329705973794537671),(346,15705358563),(347,1044962122311254216),(349,1139540459774025759),(365,136904701190297),(368,130306356682952),(379,9187523510829667762350),(381,12282347553),(384,20605488368702659740253697723727413314),(389,562985691509096496),(399,10847144913293225115688),(400,14794739153262386675778),(414,12027736546106405347334),(428,127007620407462),(441,12175256455500821782538),(443,12175328519691929477130),(453,19109802629869004625621708635778596895),(458,1139547611365736648),(466,68726658236495),(481,53199119357155448965939336),(498,12470512453668838203410),(516,1098995421160906905),(520,1121523315976560841),(552,563009333156601885),(569,194620672491619),(570,194621209395299),(573,16242262243),(574,16242229475),(575,837771247731761298),(591,133056142303399),(594,517970588104065103),(599,7248601161),(601,20106703344301110340738612848971055138),(602,30238717501454),(605,13282196222757367775272),(634,58830449516621),(638,127008761233513),(641,13761721485134651785282),(658,1121530451996409888),(659,139104933011692),(666,76473560939502863487606815),(672,13724918087124272185396),(673,13724936103172250435636),(674,282280554095039643588122443794),(684,20771621605574722358532351492748804162),(688,4612231004565807792185),(694,12550783009),(696,136904767873081),(712,14351864145614343323654),(713,1035941727305842822),(714,14499438098204019736582),(715,14647012050793696149510),(716,14315123789751604543522),(717,2312442300355490579888528234397714),(718,14942159955973048975366),(719,15089733908562725388294),(720,15089887040847405711394),(724,14499591230488700059682),(725,262473513392650549699564290058),(726,14794739135668052885538),(727,14499591248083033849922),(728,3187043),(729,139104933011640),(730,3186983),(733,3350823),(735,133605360902291),(737,11252964273515818975266),(740,262466865186225991416331452422),(741,14315123807345938333762),(742,11326598117525976858630),(744,11548112178695171801122),(746,2515266406971510306941989988876316),(748,711649014735487006),(750,3187015),(751,14647165200672710262850),(752,14942313105852063088706),(753,1035908187906162790),(754,15052993570294320398402),(755,1089951383434608754),(756,73450914497705495378411665),(758,1121529913046376658),(759,16712007737),(761,3187027),(764,13318999609771288756258),(766,1116972981198831736),(767,3357676760020258701343),(770,481939041164943371),(771,2434178864865468816033824912195636),(779,810746350761476242),(780,292766415130460189),(781,16617155289764583561958767352223170594),(828,2028466290842674116885172300431366),(830,819735405792378934),(832,837749804301860922),(834,864771402066083904),(837,981864992377716826),(839,270248416590946333),(841,292766414727798813),(843,133605831123122),(845,1067455377946534026),(847,1134987379708313724),(918,13429788191944845393964),(920,5302206534),(921,6980165667),(922,113813011112078),(923,409860003831472150),(924,74961444434279546359390230),(925,1040445326933213319),(926,932357836364963985),(927,1094503917638443206),(928,48383880863775),(929,66528238952536),(930,8486484160886587252763),(931,86871082934302),(932,2535571101611267883558907536539682),(933,111606604980306),(934,129207314825423),(935,1117019716349132998),(936,116562259992721),(938,932355637073027214),(939,409860003831472142),(940,8120827936),(941,1116994967538450464),(942,544984488548442160),(943,544979539739410464),(944,1094477525801844870),(945,544971292731129894),(946,1135043461982617785),(947,563016481123033141),(949,247615513981974117185715519494),(950,139104596893867),(951,1581086),(954,9003105603090328813627),(955,136351656386614),(957,1139547611231699122),(958,1094504467595583658),(960,120410617798795),(961,1134992872366907451),(962,66527366266918),(963,95667310641286),(964,8633787858466026315806),(965,8929278060856559296542),(966,8670987641972487217325),(968,562985691509096480),(969,1094490721619607699),(970,14295900304),(971,1040445877024571527),(972,8634058125027579117706),(973,113812742193233),(974,2028448957264014187361744988487686),(975,2028404384168011861222355525255174),(976,9298275992726473170974),(977,936862532081139847),(978,1116976274834137143),(980,1058466322848465038),(982,16980541501),(983,9334597485234819104800),(984,7084261359569871495198),(986,16980476085),(987,517946946456313882),(988,134706416476306),(989,517972787932512298),(992,68726658138172),(993,12885426206),(994,68726658039856),(996,7084252354570109820987),(997,8634112159971199967296),(998,17614299407965097948433072918719152194),(999,136905574105288),(1001,16616688732438838669006218255830958086),(1004,5503377433),(1005,133605361361050),(1006,1058466322915647686),(1007,16712106153),(1009,139103992914077),(1010,73450324147833797256273953),(1011,68725584314442),(1013,139104597024941),(1014,1053962723422486732),(1015,1040455772629418119),(1016,34760565358550211042435099),(1018,68726658187338),(1019,414381198463688735),(1020,139104597393612),(1021,8707921672962785788108),(1022,3948017612972643049501),(1023,265729972281516054),(1024,68725584248858),(1026,9187239745015581425809),(1027,1139539913509298381),(1029,133055605498061),(1031,7248609359),(1032,11677212697),(1033,30238717501466),(1034,48383813820448),(1035,1139547610627539144),(1036,1058470171944501387),(1037,481935743771099215),(1038,68725584363552),(1040,932340789974409249),(1041,66527366496326),(1047,48383209693215),(1048,563009333223759931),(1050,30790016974879),(1052,4612095881731566354463),(1054,123615100178953544371650570),(1057,563013732344225821),(1059,114363102478471),(1061,136905573720243),(1063,136904701657257),(1065,11678122017),(1066,1121523315976364201),(1067,8043708269824413597895),(1068,119860996235443),(1069,139104932905173),(1071,133056679338189),(1074,9298276039463033012434),(1077,1103511116020621519),(1078,6912860234),(1079,9150625516332500189357),(1080,1012672734756945604285477224482),(1081,2028448958170856148560897942634506),(1083,12507189738243388162054),(1086,145657470096019569166547312004427082432546),(1089,14698102867),(1090,63226616471571),(1092,9298217483321558556876),(1093,9187041549242675453984),(1095,1094498968963268755),(1097,247615514018881117783767400466),(1098,932340790176391311),(1099,1139547610761756872),(1103,9334921783996583198868),(1105,68726658236496),(1108,1139547610627612876),(1109,2068998919981883390543564107759622),(1110,14698561563),(1111,14698496027),(1113,136904768495769),(1114,16711614581),(1115,16711065657),(1119,130306826453197),(1120,127008761258150),(1121,1012659133566734209357168435218),(1122,68727262240860),(1123,63779392733275),(1124,1094504467595583690),(1125,12470512453669106647110),(1128,11677212701),(1129,133055605539018),(1130,562985691509030944),(1131,8043735295270669877451),(1132,2312417550622829241637099134271522),(1134,129207314391179),(1139,56630755082319),(1142,68726456713293),(1143,14698102859),(1146,8560329705972183711912),(1149,68724845707293),(1150,8389304400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc43581fd09fd 0x1dbc17182bb0a6a 0xca405f82fb02a2 0x1e1a043c8110c62) (w 0x1bc22180d70706 0xbfc0af8115029e 0xf441e980870d4a 0x15b417d81510066)) (q (w 0x36435488110c62 0xce0008047010a 0x1a9408b80b9113d 0x5440198821112a) (w 0x44088631008e 0xce06c86a9010a 0x17a415a805d0295 0x16fc3f280ab029a))) (q (q (w 0x1aa423080330d66 0x214468864301b2 0x214c04d8001008e 0x15542b940018002) (w 0x14f429d87488067 0x17607e8436808f 0x602037c4790e9d 0x1b2a042c02b015e)) (q (w 0x11e42704087850e 0x26e16585848127 0x2ae07f81030b3d 0x2ee14182cf0619) (w 0xc3406bc24f0b05 0x4142ce40d9859e 0xdec39e41118202 0x3c006867c8297)))) (q (q (q (w 0xbf4350414d8012 0x69e03d83bc829f 0x127a0e1c0410b91 0x2cc21f41eb8a26) (w 0xb942c541f58886 0x74e28181d28467 0x29609980a5026d 0xa5a0d8c1c10361)) (q (w 0x14aa138c8c908f2 0xca214bc2390a96 0xb2c32042b1867e 0xae60cb84a88567) (w 0x61215dc39f0099 0x96412140ad815a 0x16020c2c52f0a52 0x83c46a42d589d6))) (q (q (w 0x12a40e081ae85c7 0x1a6c26c41af8942 0xcac24b42fb89c2 0xcee1ec852285ff) (w 0x99a1a0c22d0a41 0x12043cf4363845a 0xa4254431b8636 0xb1c1534029804e)) (q (w 0xd6c1a443758446 0xece238851e8693 0x185c27c82d90b11 0x15cc3ef847f04aa) (w 0x151c2958529016a 0x136c1ce84e084ab 0xe76069841485b3 0xf46331815d0c49))))) (q (q (q (q (w 0x11fc1f4c2f50001 0x15cc2958529016a 0x11de1e383ac888f 0x179a23fc2c5054d) (w 0x1a0224fc00d0012 0x1286007800d0012 0x3c004800d0bb1 0x3400786848997)) (q (w 0x23041a344ff8012 0x14d623c84a88a07 0x128a29ec3350dcd 0xcac254455788f2) (w 0x75427c84da8adb 0x16262a385888b7b 0x1daa2e3c4710d89 0x19ba2e4c36d06ce))) (q (q (w 0x7dc26545cf89ca 0x9341cb861a8bb7 0x15fc28581ed0372 0x17622f3c50d0b02) (w 0x11aa036c06d00e6 0x12b428645e9878e 0x155412d858a8beb 0x182626585550ae6)) (q (w 0x1972306c36b0871 0x212c295461b83aa 0x19a226ac4d5088e 0xa1c2b4461f889a) (w 0x90c00582fa850f 0x77426581a50346 0x11e4294852f0a96 0x196e0d1865c8c87)))) (q (q (q (w 0x196c25146778996 0x152c32dc4cb097e 0x11e415d469b88f2 0x132a15dc3851192) (w 0x9c412a823710aa 0x2d42ec83850576 0xd1423c869b0a56 0x17641bd87928577)) (q (w 0xaec0fb81d71192 0x176215dc33f068a 0xb641c2832907d6 0xd1423c82bb09c2) (w 0x12fc25142bb867e 0x13ec32184cb0d37 0xca416c837b1192 0xaec29485490a96))) (q (q (w 0xaee19f834508f2 0x19a409a88430c81 0x176227dc3ed0166 0x97c27d404d809a) (w 0x2a407185310ab6 0x19d4432804d07da 0x138c1d0839f09ee 0x11e4193837b1192)) (q (w 0x97e0ed865c809b 0x17641c2837b89c2 0x190227dc47907d6 0x11440fe81fb026a) (w 0x114633a84e30a02 0x63c0ea84c511e9 0x198c21682868d47 0x72407682ef0c5e)))))) (q (q (q (q (q (w 0x77c0d184a3038e 0x11443be86a30996 0x2b411f80b10cc2 0x9c41c285d90ec2) (w 0x1544203854d0cd2 0x13ec294874d0a62 0x19cc02683290d2e 0x11e41a2833f0576)) (q (w 0x77c0d18502809b 0x15402684790996 0x23d41ad8346850f 0x8fc143818f03aa) (w 0x13423c80070476 0x63c17c81de850f 0x153c12184c50577 0xc9c42c886501c6))) (q (q (w 0x17641a182b70712 0x11e40268055050e 0x4d609a82b2867f 0xaec159c61b0995) (w 0xf9c29485510486 0xd0c19f837d0652 0x15423c82870bb2 0xa1c14f81d8850f)) (q (w 0xd1c00383ee83b3 0xa7e194837d050f 0xd0c3fd83ed0bb1 0x14bc34b829f0646) (w 0x11e426b805503b2 0xe1c2ec41d9809a 0xcfe46b82bb87da 0x219412c84f90ced)))) (q (q (q (w 0x230419f85290a5e 0x136c02683250686 0xd1623c81d905b2 0x14a42a6886f0a01) (w 0xca426d804d07ce 0x11e40ec82d9068a 0x76416c834510ae 0xdec0ecc04d08f2)) (q (w 0x13dc432434588f2 0xa1e23c8329050e 0x104a1adc32704e1 0x1014076862f084e) (w 0x131429481c707b2 0xb4143835b0a9a 0x11e415b83470046 0x2324339804d0656))) (q (q (w 0x1534280428783b2 0xd6e19383e70a52 0x24430e83c90a15 0xe841cf84c5038a) (w 0xa4011835b0652 0x199c15b83470956 0x23240fb84e3009a 0xa1c23c81d909c2)) (q (w 0x14bc05884448047 0x109c140402987da 0x21405480ed0c5e 0x197c17d82410a5e) (w 0x132c0df81a50346 0x138446481f70a9e 0xbea0d2c53108f2 0xa0432f81a905e6))))) (q (q (q (q (w 0x2a4076862f084e 0x6944328765010a 0x176401480e30a62 0xd0c1ae88c1068a) (w 0x19cc0ec8023064a 0x7dc32d402388f2 0xd0c19f88c909c2 0x152402684790646)) (q (w 0x176a014c0230a96 0xadc16c88c9097e 0x11e40148329053e 0x8c2a58549009a) (w 0x128c01786428053 0x23240fb84cb097e 0x1762054c02308f2 0x128c47a802f047e))) (q (q (w 0x199c1958730834b 0xca416c80a906ca 0x8c2a58549009a 0x4d42c040a988f2) (w 0x136c27181fd03f6 0x11e40c781a503aa 0x2c405386610cb6 0x12f41a185d90ec2)) (q (w 0x152c014852f0152 0x19d401184790a62 0x14ac11b84468053 0x212c12140a788f2) (w 0x11e4294852b016a 0x2a411e84468153 0x11e4014852b014e 0x1db43be40298046)))) (q (q (q (w 0x8dc42a84cb09f2 0x11e42a382550a56 0x136c26a84e0814f 0x8c053802903ae) (w 0x6a432e40a988f2 0x2a42a483291182 0x215426581d705b2 0x8c0538029046e)) (q (w 0xbd417b40a988f2 0x77416c8329097a 0x11e42a4854b0486 0x29c014800b000a) (w 0x2a422380a90046 0xcfa054c02308f2 0x1402684e105b2 0x14bc01180a70052))) (q (q (w 0x97c23c80a90d2e 0x8e01180a70052 0x153c262832304e1 0x8dc295854b0053) (w 0x76c0eb81af0996 0x12a40e0800500aa 0x136011873f08f2 0x77c05a81ab0bb1)) (q (w 0x152c14b85290a56 0x17640d581de8153 0x14a429580b50472 0x132c0548029026b) (w 0x12a40e081f709ae 0x134011873f08f2 0xaec3f386688053 0x19d41ec865d0356))))))) (q (q (q (q (q (q (w 0x4d42a8854f10ca 0x11e425481930152 0x23241b2804d0046 0x12a40e082b30052) (w 0xa6011873f08f2 0x81c1e480910c39 0x124333850d0a16 0x6ac2ec804f070a)) (q (w 0x13141af83610cba 0x12a40e084ab014e 0x138c27080230e7e 0x13623c802909b6) (w 0x64c0d482f50485 0x156c295804f8cba 0x12a40e084c5064a 0x14040c980230e7e))) (q (q (w 0xa426d804d05b2 0x13c34b409188f2 0x140404884bd0652 0x136c01184a90e7e) (w 0x13423c802905b2 0xc942a4806e809b 0x219425e8328809f 0x14a426584f9009e)) (q (w 0x12a40e080b50476 0xb6426d80230e7e 0x13602684790052 0x13e26584f90ab5) (w 0x13c0c9854f0a01 0x14ac34b8329097a 0xa426d82d9009a 0x8c39f84a90382)))) (q (q (q (w 0xe041dc402388f2 0x13603b83b88053 0x1312027c471092d 0x108c31e406f86be) (w 0x108c31d40918842 0x2a60118670814f 0x120c18a832d02d1 0x57c0b3861c816b)) (q (w 0x59e1e386be826b 0x1a820b4c0bd01e1 0xa4c0b4419385de 0x69609a83d082d3) (w 0x185a036c07500d9 0x5fc18d4075801e 0x6be24386068353 0x1d2205ac3350169))) (q (q (w 0x121402341bf890a 0x70624184b2808f 0x1e06d800701b9 0x1a206dc2c3061d) (w 0xaba06ec5970b46 0x124a0e2c73f08f2 0xe0422141d788e2 0xbc24e81b083b3)) (q (w 0x77630184748363 0x192211bc0550b25 0x2304262416182c2 0x12b439542398946) (w 0x1540ef423b8e42 0x12ea02ac4db09b2 0xb6428041df8bf2 0x140c254423d89b6))))) (q (q (q (q (w 0x97e1b584d28483 0x24006800f030d 0xa062d685d684e3 0x1cea143c4ad0acd) (w 0x170c108429780fe 0x3dc07a859e853f 0x3de12e85e481eb 0x199a157c35f0aed)) (q (w 0xcd446c42b3866a 0x19c4011866e856f 0xaee11682688047 0x4216cc7eb0b15) (w 0xbce007800d0012 0xbde00780090305 0xc6e08380f90c99 0xc8e07e81070c81))) (q (q (w 0xcfe06980c50c65 0x9aa1a1c00f093d 0x55c186434581a6 0xe84280415784f6) (w 0x6d41278188868f 0xf7c1a0435b890e 0xd7613e83108683 0x17821bdc335075d)) (q (w 0xb3c438438988a6 0xf261e588ec8743 0x17921e8c25d0c29 0x1502203c45708a6) (w 0x13821e8c24f07a2 0x10ac40a4427870e 0xe2622b8388885b 0x1682223c1ab0fdd)))) (q (q (q (w 0xdd2228c27f04ee 0x1dc014449d8396 0x1ce0398796893f 0x12ce2cc85b5033d) (w 0x7d225dc44d08d5 0x10ac0df44d58702 0xe0442344d78852 0x13ee081859089ef)) (q (w 0x68e23c81a30d35 0x133a281c2930ae5 0x57c186452b89ca 0x14bc34b83ee8aa3) (w 0x170e1e784ba8ab7 0x8122ebc0cf0b21 0xb2c34745db8396 0x17e61e580f68597))) (q (q (w 0x1f7a303c05f0bb5 0x113c02e46178a8e 0x18ee1fd85428c37 0x162a2dac5b50b31) (w 0x162a12bc25704b2 0x113c23542598a8e 0x13ee07f84fa8c7b 0x3242eb46438b32)) (q (w 0x11d623a84928baf 0x18ee28f863b0a45 0x16842d8861508e6 0x11e412a45b18b32) (w 0x7cc0fc84de84ab 0xcbc1e283aa83e7 0x7e62f885e506ee 0x3b2197c4710a45)))))) (q (q (q (q (q (w 0xd941db40ed806e 0x8fe11f888e876f 0x43a11ac5cd0469 0x1062087c5970b4a) (w 0x8d22d2c3150632 0xc4211ac17d0142 0xb5a105c2790416 0xb5e12482818502)) (q (w 0x43a2e6c2750b31 0x15da087c06500ce 0x105a260c3290982 0x11aa32dc32d083e) (w 0x18c0a3465d879e 0x160e226858280c7 0x21e3d280870c65 0x31e19f80c70c5d))) (q (q (w 0x140a17bc00d05ed 0x103421b45038aaa 0x19de2348143081b 0x1a3e315827d0c41) (w 0x179230fc61f0ce9 0x19da22ac45908aa 0x120c2b24459820e 0x34c3604677890e)) (q (w 0x1a6e14982708d2f 0x112c23583910871 0x1a8602c81328723 0x1ae2351c3a1080d) (w 0xb9c35046a9820e 0x1aae05f812e8d43 0x162627c82e70b11 0x6ba356c0bd01d5)))) (q (q (q (w 0x152c2b946af86aa 0xcd424b46b18526 0x1ad627286fe892f 0x1ade35f827d0e05) (w 0x1cbe11683df0a45 0x7fa06dc16301b5 0x44c00841ff80b2 0x1c94226870a8227)) (q (w 0xcac27e880e8e77 0x1cf642d84c089fb 0x11122e8c5d10511 0xf743ce473f87b2) (w 0x1d4e0aa86488e93 0x10ea3b0c44f0ff9 0x191a1b8c10506e2 0x156a3b0c6d90ec2))) (q (q (w 0x1b722adc075001e 0x19d23b2c6d7050e 0x18da3b4c6df0eae 0x18ba3b6c15f02b2) (w 0x1a2a3b7c15f02ca 0x36007800d0012 0x1a2e04981f71191 0x5c60b8821b0625)) (q (w 0x1dea3b8c38105f5 0x10040e9407580ea 0x1de61e3846c8ee7 0x5c23b4c7690e21) (w 0x41c388417185be 0x12b42b5477d8dbe 0xf2c1e687728eff 0x12b423684690e86))))) (q (q (q (q (w 0x1e1e07d86d28ee7 0x13823c7c3cf0f89 0x108c31a47938306 0x7f60fe83468f2f) (w 0x31a1a3c17906b5 0x120c0ef40c784c2 0x7460bd81d083bf 0x74a1adc17d0fa5)) (q (w 0x7dc17b41d38cee 0xace159866c83ef 0x179a3d2c1fb0479 0x108436e45e7837e) (w 0x60e0c1823c8f4f 0x198a3d5c3c706f5 0x18d23d9c76d0ede 0x6fa3dec6cf02ca))) (q (q (w 0x39a378c6910de2 0x3a073c0b902da 0xd4350813105ca 0x1d4c33141318172) (w 0x1d4e0b686a085cb 0x4b2213c1db084d 0xbe4000412d82da 0x58c0af86408f7f)) (q (w 0x57c33342e585ca 0x57c33647c78dc2 0x57c2ec47d18dce 0xdc04745d98d0a) (w 0xfdc12380f6811f 0x11a41c882a9079a 0x3f431e861b061a 0x3de161844f01b6)))) (q (q (q (w 0x19e207ec2c10b41 0x5fc291424780ce 0xf7c197461b82fa 0x14f629e86e0865f) (w 0x22a2c1e70a89 0x2cc297463d85fa 0x57c27f40b18162 0x1d261f187488167)) (q (w 0x1f4e16c82e90b15 0x3a21bfc37f087d 0xdfc3f640e9880a 0x1bc627286f086ff) (w 0x60a013c027094d 0x1d320c1c1870316 0xe7c26c44a787ce 0x1f5e08384368fab))) (q (q (w 0x1b8a3f0c15f0dd1 0x19ba3f2c66902be 0xbbc00047e18fc2 0x11a42b085508fd3) (w 0x9fc0cc826a8ac3 0x1ae03580108fd7 0x1fbe2b784990a51 0x1be23f9c035012d)) (q (w 0xf1c33347fb878e 0x200e0af86728ffb 0x1d2404c15f0cbd 0x65c102407584e2) (w 0x51c135820700be 0xbbc359480d8622 0x31c32f48118dd6 0x152c2ad4815867e)))))))) (q (q (q (q (q (q (q (w 0x80400040e381c6 0x152e10280008403 0x144428781f103bd 0x15e02b812e8ab7) (w 0x207e33882fd0d65 0x208636482f90d65 0xf2c23583990a1d 0xf04225846a904b)) (q (w 0xf561cd83d4904f 0x1e72414c0f90289 0x77a415c3f90146 0x57c40f482d837a) (w 0x20ce2108466903f 0x1b8a40fc81f1021 0xf7c21b483780f2 0x20ee07c8812886f))) (q (q (w 0x8da41fc3df0875 0x7840f1800500f6 0xa6c14982f683c3 0x8de3df86ba83c7) (w 0x124214dc3df0831 0x1adc37048418662 0x1d763ae83108d6f 0x210e0bd817f09a5)) (q (w 0x10ec0a483a90831 0x1c401880948753 0x21162728580812b 0xee41dd83790561) (w 0x9242cd42b18ea2 0x146e28d843a8b37 0x10ea3c7c20f0f1d 0x1afc36383df06d6)))) (q (q (q (w 0x1043ce48478d82 0x1743fb809f07ee 0x50c0a280150722 0x11ac234835301f2) (w 0xd4e41186e680bb 0xfc00a81cd0f3d 0x1e7e0a181450556 0x11dc01e80190b39)) (q (w 0x107c2f248498e62 0xcd420b484b8836 0x2146299857e909b 0x19a20a9c1530c31) (w 0x214e0b584170d2e 0x215636e827d0d9d 0x147a42bc3110cc5 0x8b415648598a66))) (q (q (w 0x1c34441841890bb 0x204c14680d301e6 0xbe417e86c90ce2 0x21861dd832b103e) (w 0x105c20c83f707c9 0x1604200854090c7 0x50a432c2c51062 0x2182433c44301e6)) (q (w 0x9cc3938817055e 0x2354188835d0e52 0x1b2406988670702 0x18f4338881f05f2) (w 0x21a636d80011016 0x1acc17c84b50d91 0x19c440f886900be 0xf1c28748698c7a))))) (q (q (q (q (w 0x1ca415e858d09c6 0x207c38088d5061e 0x2082434c8690db6 0x21a438681071026) (w 0x1b6c31e8671103e 0x1f7c0b483429043 0x1c9c201808900b2 0x1084220816d0d56)) (q (w 0x3cc3298741014e 0xefc3a8870d0ffe 0x218414680d31026 0x18f4338881f00ee) (w 0x622044c2f90d92 0x1c5c37982751092 0x175c13440a78d2a 0xc3415f82a30b32))) (q (q (w 0x3fc2218365014e 0x1c5c37980f30206 0x18f4338881f0d2a 0xaa415f8188814f) (w 0x33c032835b0b3a 0x5a60a181450192 0x5a408380a70e19 0x1c5c37980890e02)) (q (w 0x18f4338881f0d2a 0x1acc31482f90d92 0x2084106820f0412 0x190c0a240898db6) (w 0x33c13a82790582 0x29e0a38311061e 0x175c15482bf0b31 0x13ec2e641698282)))) (q (q (q (w 0xd6c0b4814304d2 0xe140ed84e082d3 0x194033816883b7 0xc4405382c104f2) (w 0xa8418640a7861e 0x99e0d981b904ce 0x2062044c0891021 0x170403e42a18702)) (q (w 0x1c40d0820480fb 0xd0e1c087348343 0x10522e0c3c70f89 0x167c42545cd9106) (w 0xa6e19a829a8c53 0xf52321c3b30e15 0x1e2c28f43d586be 0x2329c6710cda))) (q (q (w 0x113422c41d583aa 0xd341a8850a8ce3 0xef41cd83ba8d2b 0x86610c80008737) (w 0x1baa355c0770775 0xece37486e70766 0x2364c42108d1 0xf9c296407f80fe)) (q (w 0xa5418946db8a9a 0x151c29446eb843a 0x1bce070876c8a53 0x6820b9c1730dd5) (w 0x1e041bf41a1842e 0x16ae0bd85aa86ff 0x1d22375c3191055 0x58c07b47018632)))))) (q (q (q (q (q (w 0xa54147800881ef 0x1c363d8865e8013 0xb8639a82e10771 0x1e1a16ac2c905a9) (w 0x15243f747278636 0x1e0617a86d88e93 0x199c37c81070da1 0x54409982e48f0f)) (q (w 0x1ec640186ec8f17 0x1ae23f7c70d0ce5 0x113c02e480390aa 0x9640fd852680bb) (w 0x204613a825c83f7 0x187240cc27d0f21 0x207e331861d841e 0x3ba410c20f061d))) (q (q (w 0x1134382417582ea 0x191c16986de9057 0x153c11942d38f06 0x1e0e41586f88a9f) (w 0x7de26c81f709c1 0xab4162822d0e51 0x34c33647298556 0x16f4000482b8d8a)) (q (w 0x21261e386e08b7b 0xeac1c983170f99 0x11b41e28406862f 0x79c2d5485588d2) (w 0x218615482a70086 0x21a610a82170995 0x1c603880310785 0x191a437c61d061d)))) (q (q (q (w 0xc6c36980fb0646 0x192c16186e081f7 0xc8e35486c08637 0x198a325c61700e9) (w 0x1de438146a990de 0x1d0420f845490df 0x6d4249487188d6 0x96c03a41bd837a)) (q (w 0x1d612c85b30c2e 0x1b5a058c4790161 0x1b1a30bc6d908e2 0x1dc00045c78b8e) (w 0x1d60fd807490eb 0x1cdc07981d90dc5 0x7ee36780d30286 0x21e61ef81070875))) (q (q (w 0x120438388c70e2d 0xcbc3374717890e 0x1c7a43dc66d0cd2 0x943d1487f8eb2) (w 0x22060ed80008f47 0x235423585071061 0x6460c8821e9107 0x7261b081c90989)) (q (w 0xa0c14285630bcd 0xd863d284da843f 0x1ba22b1c63d0ce5 0x1a422f3c627041e) (w 0x1e960bd817f04be 0x145c432c61510c9 0xdd4267847f04ba 0x221e162884509ca))))) (q (q (q (q (w 0x9a2432c25d10c9 0x88c3c882a90276 0x179209dc2c504ea 0x20c41cb825d079a) (w 0x1abc286488d8276 0x133c23f88870a2e 0xb14422840106ea 0xdd62728831072e)) (q (w 0xe5c1ba835510f9 0xc2c3e2850d04f2 0x20c416288450802 0x1454209430b89ca) (w 0xebc00a841686eb 0x10c405183730b3a 0xd5c1ba85230fea 0x1bd434c85e506a2))) (q (q (w 0xb1442284010e32 0x1b740e784e51062 0x11c40ef43518be2 0x14241a8831d09ea) (w 0x1394432825d1062 0x1a6410481890dba 0x19ca18ec719041a 0xc74451888d05fa)) (q (w 0x2194000822d0f6e 0x1bd434c830b110e 0xb1442284010e32 0x1b7439184e51062) (w 0xc7409d8562863b 0x135c236413b8dba 0xbd4044431d8a0e 0xd4615087708113)))) (q (q (q (w 0x4040a1809f0875 0xdce1518268813f 0x1aca061c0c30286 0xf1c47d40898112) (w 0xf8406583a886eb 0xf1c20783ae8753 0x93c18644318ef2 0x93e12e83a1108a)) (q (w 0xdce0a183730619 0x135e17682f90d49 0x2112284c3650fe1 0x56c46a45158a66) (w 0x100c3fc4517841e 0x14d629a80888ac7 0x107c23285c90755 0x1a9619a884d0832))) (q (q (w 0x172a206c4610819 0x1dba357c4490896 0x119a318c63105fa 0x18aa359c44b0782) (w 0x14bc04446f58cba 0xd6e1ad82a68a5f 0x1876331861d10ad 0x71c078476f8fde)) (q (w 0x11520e3c1c9098a 0x19c0a080f50cb6 0x726318863681eb 0x85410b80b310d1) (w 0x85e08083a88167 0x21821d4c8930759 0x18c60dc822d04ea 0x22231bc15511f5))))))) (q (q (q (q (q (q (w 0x11e4044452d8a5a 0x11ee289847a88f3 0x2222a3c5470111 0xf9c044454d8a9a) (w 0xfae1f5808887cf 0xfca1f8c51307e1 0xfb404443f38a26 0x15262a4808887db)) (q (w 0x11f232dc5130f71 0x1f6c044447d8a26 0x149e29380888ee3 0x234a3bac7750111) (w 0x144c42f47b98a26 0x49e28981268fb7 0x2222dfc5bf0111 0x714044477b8ef6))) (q (q (w 0x6160c28088838b 0x22212cc2590111 0x95404445b38b66 0x24e049808884ab) (w 0x2220d1c1a30111 0x8fc044468b8d16 0x16262c48088847f 0x222071c0e30111)) (q (w 0x155c04445298a52 0xece28983b28aaf 0x194a3f8c5131015 0x1b6c04446538a26) (w 0x1d263a480888db7 0x2222f6c5ed0111 0x153c044464b8c96 0x1ca628987288a9f)))) (q (q (q (w 0x1c5a058c0b10111 0x1d404445138a26 0x129e253808880eb 0x1892044c6b10111) (w 0x11c412f46258d1e 0x1a3e13d830c84bf 0x143a358c471099d 0x12b40eb47178e8e)) (q (w 0x1d1e02f879a83af 0xeca2fcc3cd0bf1 0x1b421d9c6bb045a 0x554337479b8ef2) (w 0x19c0a4480b8ca2 0x64e0c986ba90af 0x64a42fc041107d 0x14b20a7c14f1012))) (q (q (w 0x1e4436641938442 0xc42296c6b9029e 0x3cc39f480984e6 0x221e31e81a490fb) (w 0x22361a283630cc1 0x1612447c2730b65 0xf2c23344f389e6 0x1b043ab865e9123)) (q (w 0xc407848938d72 0x10843bf40098012 0x7240b281608eff 0x596298819282c3) (w 0x107c235816f0f99 0x1af4361846d0836 0x131c1e3842f029e 0x7260a787788327))))) (q (q (q (q (w 0x722148c2910b1d 0x14720c9c193081e 0x21020e4c3dd0802 0xf7c00e435586aa) (w 0x53c3bc86be803b 0x210620f86788b1f 0x1ef63de87970f35 0x108e31984230b1d)) (q (w 0x1bba319c27d0619 0x14823e4c2d30f92 0xf7c3db84370afa 0x1394358457d845a) (w 0x9f4210811a912b 0x226e2fc846a9133 0x22761e7820f0a1d 0x19cc44fc4210829))) (q (q (w 0xd641f383289143 0x1ea43d1839b08f6 0x4ba1acc0250952 0x15a024c04900a6) (w 0xc941eb405782da 0x941cd87a307e2 0x1efc05780df005a 0x68417a81e0825f)) (q (w 0x42b784c3031e 0xfc432d8325025e 0x37c01680250f52 0x1e02097c7bf015e) (w 0x1ba439285e711aa 0x72c27284d08343 0xac3e28207040a 0x17520f0c3bf004a)))) (q (q (q (w 0x20941fe81298252 0x11ac0a1830f0b9a 0x83c38d86f7085e 0x78433a86ef0c5a) (w 0x22cc0d280010342 0xca43a8834b06be 0x30409783e700ea 0xefc1cd87a9000e)) (q (w 0xef421e83650f46 0x2bc06f8025005a 0x1084395412f8f7e 0x228c25686ec8343) (w 0x3fc06e81a105c6 0x169443f8843007a 0x1dbc0a18147082a 0x417a81a50eb6))) (q (q (w 0x37c00983d90182 0x1d6437641e1815e 0x2094094830e85eb 0x1c6437a820f0836) (w 0x169417a84210c56 0x6943b78143082a 0xca41a581e10af2 0xf6406083a307ce)) (q (w 0x1e8c1df839b085e 0x9401683bd06ca 0x4bc3df80af01be 0x1f2416986ce8253) (w 0x4a43ca83f083c3 0x1efc05780df0f46 0xb4e44f87228253 0x1ea41ec80c10252)))))) (q (q (q (q (q (w 0x2bc06f8025005a 0x4a63f4812f0f7e 0x1e9c17584210f61 0x54407882730576) (w 0x1fe40d042eb8eee 0xb4c43f84710fea 0x100c1f3841505d6 0x4bc0948751080a)) (q (w 0x8400383d90182 0x1e8c1df839b0f52 0x9401683bd06ca 0xd643df80af01be) (w 0x2bc06f802d0056 0x1d445040078f7e 0x30433487e70cea 0x1a6438c86288043))) (q (q (w 0x108422581050202 0x10542d284350876 0xd9401080130182 0x37c012802d077a) (w 0xfcc03a83d90f7e 0x1c3a010c0af000e 0x1d40108129913e 0x2bc00383f30182)) (q (w 0x68420a402187b2 0x1f3c06081290fce 0xd941c685350042 0xac00283d9077a) (w 0xc941f98025005a 0x1c1f78403064e 0x1e3df80af01be 0x1a010c27d06e5)))) (q (q (q (w 0x95c12140078c7a 0x15ac29981a08057 0x21dc1f2402d8ace 0x213420c83f70146) (w 0x50c01e8067066a 0x10041e840a3828e 0x21143e0830d061e 0x4a61d483ae815f)) (q (w 0xb143c8863111a9 0x68617e86a6825f 0x1994121c0d30831 0x68618c83150342) (w 0x1a9c0d082f90d79 0x6ae0d580008343 0x71212bc3eb0bd9 0x13140178181070a))) (q (q (w 0x11e4280818f0472 0x1940828144805f 0x148445b82688303 0x83c0ad8310838b) (w 0xe043ea84f682b7 0xf0423542d39112 0xbf6375841485d7 0xc560d083071135)) (q (w 0x8241068281089e 0x10e41df83b68503 0x40400c88aa8633 0x50c20c841f007a) (w 0x6841ef8079028e 0xf40b7879c86b3 0x19e41d884350876 0x6841ef8425083a))))) (q (q (q (q (w 0x7fe17381fe86bf 0x5e40bf84970d19 0x6042eb86ae870b 0x6842368469078a) (w 0xede0d088728753 0xc4a1e8c3f70869 0xe9c23642198432 0x66c2ce4313882e)) (q (w 0x34c41a826d068e 0x5bc23543478342 0x212c0cf83c1066a 0xc4c2ce859f0b72) (w 0x50c0a3810300ce 0x1d4404743a78342 0x23e03b816d00b2 0xa1f2c1a10b2d))) (q (q (w 0x6842ce40038342 0xfbe0d0859e87d7 0xc021f8c1a11079 0x6842ea43018342) (w 0xfde0d085de87e7 0x1782190c1a10641 0x6842e544038342 0x10e60d085e4883b)) (q (w 0x164221ec1a10b5d 0x6842ca444f8342 0x130e0d088c2892f 0x6ba262c1a10ab1) (w 0x6841c541af8342 0x14860d087cc8717 0x4420dfc1a1037d 0x68402341118342)))) (q (q (q (w 0x2ae0d080aa808f 0x7020e9c1a103a5 0x6841c441c18342 0xade0d082b68713) (w 0x7e2203c1a1080d 0x6842eb41f98342 0x13ee0d084fa8ab3 0x8d222ac1a108a9)) (q (w 0x68408742358342 0x16460d08772821f 0x1e7a07bc1a101ed 0x6840b445958342) (w 0x29e0d080a682d3 0x1722cbc1a11095 0x68406e405d8342 0x16760d085f881bb))) (q (q (w 0x21c22cfc1a110a9 0x68418545a58342 0x87e0d0821e8617 0x1a8a18ec1a10639) (w 0x6841ad45af8342 0x172e0d086ae86b7 0x28a07ac1a101e9 0x59413440a38342)) (q (w 0x49439341658ad2 0x3ee09c80fa8343 0x1aea02ec15500b9 0xc3c2eac6cf0f6e) (w 0x50a2ebc205040e 0x175a0bac175067e 0xdfc32d856f0362 0x78402880f30016))))))))) (q (q (q (q (q (q (q (q (w 0x1d220d8c1230232 0x18820d8c1b107ce 0x1aec35c86cd05c6 0x6c43a886a91026) (w 0x164c3df83b9034e 0x3cc1c1800500f6 0x4640f0811f05ca 0x149a0d8c2ef0246)) (q (w 0x6c440b839f0fe2 0xe0c03d83b90e6a 0xa7401c81748363 0x16343b782e9031e) (w 0x1cd417087510f6a 0x158a01cc0df0772 0x1ec21f8039064e 0x2c09180f30706))) (q (q (w 0x47c17782e5000a 0xe63df81b10232 0x90c32286370d99 0x1fbc186866282eb) (w 0x78421f83d902ea 0x69c19581b10072 0xe0c03d83b9077e 0xbbc17281230f7e)) (q (w 0x105a01cc119023e 0x22c07588150122 0x1f4c202825b0322 0x15bc280843f0b16) (w 0xb84102886b03e6 0x24c24c81eb073e 0xbbc01c82a109be 0x164c1dc81a70656)))) (q (q (q (w 0x464028838300f6 0x2c08f80df0246 0xe0c22187bf000a 0x2e32e8620800b) (w 0x1e4a002c0050001 0x140c3800509aa 0x106c1f9403983ea 0x11ac3a0816f083e)) (q (w 0x1ee0b7859680a3 0x22e066840f0986 0x2461a683970dd5 0x9f42b4851904d1) (w 0x47e18981468127 0xa6c19a8885021d 0x5d61b786048247 0x14fc05b822704a5))) (q (q (w 0x10f42d482bf0506 0x2de0ce85b7092e 0x61e15380430551 0x64615482650285) (w 0x67627b83810071 0x19820d3c4790309 0x1bba0d8c6cf02be 0x4da0f0c67502be)) (q (w 0x53a0f5c05905ce 0x45c22241f38f7e 0x7de13881f683eb 0x17fc20f841b0cf1) (w 0xcd425283df042e 0x89e19a83b0840b 0x1de412683571059 0x11aa121c30f0622))))) (q (q (q (q (w 0x94e1e083ad0726 0x144428781f10485 0x1b8c08386ce83e3 0xd3c22785ca84b7) (w 0x10cc1d583ad0032 0x107214ec1810202 0x6042ac83a90852 0x85410981a48303)) (q (w 0x85605f83288427 0x3e05c81eb001d 0x6220f5c2130001 0x1d441dc42138712) (w 0x4ee09d872a8543 0xb863db83050575 0x175202bc0bf00ad 0x2cc00042e389ae))) (q (q (w 0x118c0f685848167 0x100c285850d0312 0x11e29d83c9008e 0xf34419857b0a15) (w 0x9fc13b8565008e 0x1f82023c4210ad6 0x2e407842e78c7a 0x9403580de85d3)) (q (w 0xbb404682e901de 0xbcc14a821d006a 0x54417382df05ba 0x9409580f0804b) (w 0xb7c1798295006a 0x96173815105ba 0x164179828f0431 0xb9c012817302a2)))) (q (q (q (w 0x3ac08980de806b 0x4b40b882ed0012 0x5440b882f3017a 0xd4173802502e6) (w 0xd40a881368013 0x9c0084059804a 0x4cc1d7804b0656 0x1bfc037877f0e3a)) (q (w 0x25c02f83bf0ea2 0x16405f80e50786 0xa3c39182f30436 0x54400482730532) (w 0xd4173802502e6 0x5440128035014a 0x96178866e8013 0xb9c004863902b2))) (q (q (w 0x189c0ae80248013 0xb9a004c2e70012 0x26004880b05e2 0x602012c3eb00f9) (w 0xc82013c737104e 0x17442e982c909e6 0x93406b40358512 0x106c20a4035806a)) (q (w 0xd34236404b87ba 0x115c2038597082e 0x1ae00b826c80b3 0x13a037c0670155) (w 0x9b2027c0170032 0x103c261407d845a 0x10dc371408d8196 0x100c300409784b6)))))) (q (q (q (q (q (w 0x2f6162868e814b 0xc3a06bc0790e1d 0x7741aa40df8582 0x1052072c5c907de) (w 0xe5c17e40938126 0x11a41a68019007a 0x11b420b8143028e 0x3ae03c86890e0e)) (q (w 0x11b437d86870121 0xf400c811f08d2 0x105c20a8143028e 0x3c606280788123) (w 0x1b04369827b0575 0x31606280f10dc6 0xd3400e85dd0b95 0x76234846d02d6))) (q (q (w 0xf1446585f30839 0x11a4236816f08a6 0x244159841681e3 0x51402282268227) (w 0xf14473870100ca 0x11a423680d102de 0x16e2095c335109a 0x5c096c19f07d6)) (q (w 0x8b41ef86d28267 0x20fc0e18144826f 0xda421a41598722 0x5c6181863082d7) (w 0x40c0a441738576 0x67c2db849700ca 0x8b415d826d04fe 0x77614986ac8387)))) (q (q (q (w 0x5ae230816b0b2d 0x35e41b809301ad 0xe2a03ec0d300f9 0x21b42f483c70726) (w 0x19cc3f7811a8433 0x172c32e421b8cc6 0xfba10ec44f01ba 0xe442cb80cb01a2)) (q (w 0x1afa00ec01d06b2 0x1b0c069867b0256 0x1de437e428981a6 0x23403d85e8851f) (w 0xa4e139815a80f7 0xa3a14ac2890225 0x198a089c1130512 0x21741538307027a))) (q (q (w 0xa3436f413d845a 0x1d5a144c7110d9a 0x1ae4191801d10be 0xd6200ec3df0c36) (w 0x144c30d801d01a6 0x1ddc2c7401d87be 0xa664098846851f 0x1b2a159c4210b21)) (q (w 0xb7636286c30b22 0x11a16fc2c5015d 0x57c34186e5095a 0x187c16287c085cf) (w 0x1902174c66303c2 0x187c44140f781ee 0x1ae416f86c685db 0xbbe35d86c30cf6))))) (q (q (q (q (w 0x64e06981930d7d 0x165a178c5b5063d 0x19dc38c42f3811a 0x191402e86c085fb) (w 0x176361867b0d72 0x1b7435c842d0301 0xdca0c0c8270daa 0xc0e360827d0d2e)) (q (w 0x5a2182c0d30d95 0x33c16081b3039e 0x1edc1ae885d06c6 0x1afc35b87370eae) (w 0x1b443c387030dfe 0x4e437086fb0d0e 0xc4e244801c860f 0x132190c0d306e5))) (q (q (w 0x894140404d86ca 0x60418682690976 0x200c21483c706ba 0x1e6c36886dd0d72) (w 0x1662193c6d50cfe 0xfc106833f8ab2 0x1d5c39b82c1057e 0x8b415482ad014e)) (q (w 0x41c38c86990d96 0x9c21583a886ab 0xdbe1e38758804f 0x226435f437f86aa) (w 0xc9c1bf87030707 0x226436043278f7e 0x1efc193837f8e1e 0x83c1e7875e864f)))) (q (q (q (w 0x1b74401811a8717 0xc9c1d183128727 0x1e9c1c943138f7e 0x1efc189837e864f) (w 0xa3435d431382be 0xea636786e309ae 0x1e21d5c31309ad 0xeac0a780d30842)) (q (w 0xc4c37186ed0752 0x9e013873680f3 0x90e1e382430a21 0x9a421482490501) (w 0x1de40c0835d061a 0x1ae436e867f0daa 0x92640183c70976 0x1cdc1e387590609))) (q (q (w 0x1b42124c7bf0492 0x1efc12486bf051a 0xc9a124c7bf06fe 0xa3436543138f7e) (w 0xeae18987bf06ff 0x1894073816d0261 0x1741c580c10d9a 0x9f41398737103a)) (q (w 0x19f40588777010e 0xeac18987bf04fa 0x11e412481db088e 0x1ddc08d405d80f2) (w 0x39e0838813010f 0xeac073805d0001 0x165202ec7bf0626 0xf34065843901fa))))))) (q (q (q (q (q (q (w 0x1d6439b83910892 0x1b0c33d86c708b2 0x41c13e8283050a 0x1743df837f01ce) (w 0xc0c387405d8626 0xea43df805d0da6 0x71a073c15f00bb 0x11e42ab88c1042a)) (q (w 0x1941db841681fb 0x119c2248129027e 0x85c1e384210d66 0x1b8c37286830dc2) (w 0x4a602e80e70dda 0x48402f87550e9d 0x53c06981318292 0x11e40d284210f7e))) (q (q (w 0x1bb412d80790272 0x1e6094805d01ce 0x1d441c680bf0091 0x17c1dd83bd0736) (w 0x53c06981490242 0x1ecc0d2842109ae 0x1e409c82e502a2 0x39c12d86ed0252)) (q (w 0x115c235404980ba 0xd74366405d8782 0xf1c3ad407991aa 0xe0a073c6d1017f) (w 0x4a6381800105f2 0xb0415f820d05e1 0x2ac02e8596838f 0x51c08f814300ce)))) (q (q (q (w 0x47e210811e83b7 0x834032806702d1 0x85605381470412 0x1b2a06fc0df0485) (w 0x47c38c8699042a 0x2fc02487bf0326 0x47e0698214817f 0xe205fc0bf0251)) (q (w 0x4a61c08001052e 0x2049c0d30125 0x4a405f4243852e 0x34c04840bf8092) (w 0x135c124c6bb0842 0x219a14bc0bf0dda 0x2fc3df86bb01a6 0x2fe02482970702))) (q (q (w 0x152010c0d30041 0x230411c802f031e 0x60c1be81ad0a6a 0xbe423c823f05f6) (w 0xf9c05881a6805f 0x57c05f40558ee2 0x1c01880e8831f 0xe043a680390f72)) (q (w 0x6b411780fc8063 0x70a017c479005e 0x20bc1ce833707c6 0x3a626b814f01a6) (w 0x1b3c34184890dc2 0x2fc0c786ed0842 0x1ecc0a880490062 0xc609c80bf034a))))) (q (q (q (q (w 0x53c0d383d90739 0x23742df85d9005e 0x1ecc17281510092 0x1bb405f84210272) (w 0x1b42017c031031e 0x34c0ed40318bd2 0x19541168692817f 0x1b2a07ec6dd0d96)) (q (w 0x1a6438186dd023e 0x13f40b7414f8e32 0x1214407418f8732 0x8b40e341a78906) (w 0x1adc35f85510622 0x12241b786fb0d0e 0x70e0e38632835b 0x1efc0a781ad01cd))) (q (q (w 0x10a42cf414f82be 0x6b602e842d0872 0x159c1b181b7063d 0xb540d685bb08a2) (w 0x15620d6c22d0a66 0x107441487ff00ca 0x17a4214818f07e6 0x135c35d81ad0ef2)) (q (w 0x1242178489085a 0x1b3c372868308f6 0x53c37086e90dda 0x108407441ad805e) (w 0x1b3c37686e1035a 0x3a6244814f0d06 0x53e0be847f0d39 0xfcc19583dd0825)))) (q (q (q (w 0xefc1e682fd0776 0x1d643648421104a 0x107c19e8418835b 0x11042e685eb07b2) (w 0x12d400b80f30156 0x1b2c069807d1026 0x36c0d641b78d32 0xac41fa859d11aa)) (q (w 0x1d6421082fd085e 0xe2c141862110ea 0x1084049867b010e 0x12243df8327036e) (w 0x57c07483a30092 0x48415c807c8127 0x1bb421084d70d76 0xbc23d80930d9e))) (q (q (w 0xb0c0c881528127 0x47c38140e981f2 0x4e43d886990e32 0x54e3df86cb0dba) (w 0x218a0d6c0e90d95 0x17ac2fb841f067a 0x3cc07f80ab0b9a 0x17f406988130026)) (q (w 0x140d686550b7e 0x1efc36581530746 0x4e434c87b10dba 0x124049842f0912) (w 0x6b6067814682a7 0x54c0738021051d 0x1732010c15f0f7e 0x1eba073c14301e6)))))) (q (q (q (q (q (w 0x1dd20dbc7a71006 0x167406d41c787ce 0x16fc158864507ea 0x1cc000867d00ee) (w 0xe2c14183bf0c42 0x1b0c33d808708da 0x1efc21080050d72 0x54c02480930042)) (q (w 0x34c21080e68043 0x1240a9802100e7 0x21e26b802182be 0x1be0a3806f0285) (w 0x1bc06780c907dd 0x11bc3fa83f281b7 0x10fc0c2838f06ca 0x9bc1fc85bf0fda))) (q (q (w 0xe7441783d9065a 0x92417281550842 0x124049842f0dc2 0x1ba437686e50272) (w 0x8404386bb005e 0x1aec03986ec82a7 0x1ce0248021010e 0x1b6c2a684e30521)) (q (w 0x17c23782b1099a 0x10fc0a4813106ca 0x12422080f3022e 0xe741ec80d30dd2) (w 0x69435d86ed0842 0x21c0a9807305ca 0x4e401780930042 0xb54109857e8093)))) (q (q (q (w 0x139402386950abe 0x9fc13b80490dde 0x20bc1ce83d902ca 0x1b3c37286830126) (w 0x1bb4210802f0dd2 0x21c35d807301a6 0x1dc15840218042 0x1ce13e813a8093)) (q (w 0x21e01e80a101b9 0x24e36987610da1 0x5ec326864f004d 0x1edc42e80e90636) (w 0x98407d809301fa 0x9a40f382d6804f 0xd74319825f0516 0x200c36b86170302))) (q (q (w 0x19fc36886dd0db2 0x8413086d30daa 0x1be2013c027024a 0x11541754093860e) (w 0xb340c485a10806 0x1b743df81b681f7 0x45e2ed800081fb 0x1422098c85d00be)) (q (w 0x14dc140415387b2 0xd7431987650852 0x55635c88030726 0x19fc36e86d30f7e) (w 0x5962bc80210daa 0xc020c0c7bf0d95 0x17a42168429078e 0x1b1435f86c30b1e))))) (q (q (q (q (w 0x842bc81810f7e 0x1c3c1aa8702830b 0x13ec0d38598836f 0x21720f3c1390f0e) (w 0x6cc0f381450c0e 0xb040cb81790036 0x1d8c1038373057e 0x6dc1ae827d0c66)) (q (w 0x614130822d0002 0x5660658158830b 0x32401f82c10049 0x1efc365885d0f6e) (w 0x1ce40838757002a 0x79e09c86990e1e 0x1d5c39b801502b1 0x19ec0acc6c10646))) (q (q (w 0x13ec3838598845f 0x4c40a24239820e 0x5e400d81b30472 0xdcc15f82c1032e) (w 0x9f43198763040e 0x1efc117822d06ba 0x131c0c283a303ce 0x1940a2401b82ca)) (q (w 0x16642ac84fb0263 0x834067830d057e 0x29c10a81710412 0x1c6438187bf0d96) (w 0x6020b2c6dd0d32 0x138445781cb10ba 0x11f436e81650702 0x10ac1804165898e)))) (q (q (q (w 0x1b5401887790852 0x131c2bc86d1078e 0x8436b801b02ca 0x188c1df849e83cf) (w 0x1364271838b0a16 0x12b40f383510702 0x6c0b2847d0dae 0xafc25941e78042)) (q (w 0x1d8c104820d019e 0x8b41ae82150c66 0x1bf4389868d0d8a 0x10b42148300845f) (w 0x69c1e387790bd2 0xc542ce8300847f 0x46c15f84290856 0x1afc35b835d0c66))) (q (q (w 0x12b4399823f0df6 0x131c2bc87bf045e 0x840f3801b02ca 0x92607981d88237) (w 0x67212fc6c510ba 0x97c256850b077e 0x138427181cb0f7e 0x79c08d838109b2)) (q (w 0x8400d816508fa 0x46e0db86dc8037 0x6c2bc80270d71 0x2dc2ac806e804f) (w 0x13d419c841d0872 0x82410681750922 0x10a4256847102f2 0x17a411781d70eba)))))))) (q (q (q (q (q (q (q (w 0x6140d383c70ef2 0x24c08d842d004e 0x9e010801b0f7e 0x19fc36e81550da5) (w 0x82c0b440938daa 0x21740e681cf01ba 0x41c3ab80cf0192 0x1c3c39187390d96)) (q (w 0x46e09c87190d32 0xec1b2809f01b9 0x17c1d18799077a 0x224c411804f0656) (w 0x1b1433d86c10b8e 0x46c1c581390d8e 0xe8c3df85790126 0x2264010801b004e))) (q (q (w 0xe8c3df80930236 0x8400d8579004e 0x82407d83f2804f 0xd74319828b0852) (w 0x1ae43cd842d09ea 0x1b5c30b86d10062 0x1b5433f86dd0db2 0x117406d85fa8063)) (q (w 0xff4074817509ea 0x21bc36584710bd2 0x1a6438f87230e06 0x83400f80b68077) (w 0x208c0ba84f50412 0x10b41e385e90a22 0x1afc36185c703ae 0x226425687330d8e)))) (q (q (q (w 0x1efc018803b045e 0x10bc010801b0af2 0x226435c401f804e 0xde43fc40318dba) (w 0x148c29883d9087e 0x1b2c238822d0a3e 0x70a01dc71f0e46 0x1b14116835d04fa)) (q (w 0x1d62049c7130d1a 0x1aac000409f877e 0x171c411832b013e 0x84049838b0c42) (w 0x1efc018803b1132 0x9c010801b003e 0xfc133833e8037 0x18cc39482bf0582))) (q (q (w 0x1cdc3df80790d9a 0x1df438d869d0ed2 0x159a00fc1390e22 0x1d0c214842b043e) (w 0x1b7c36b84ad0a66 0x9e36a867f0dba 0x8fc3828127003d 0x131c23e87210e56)) (q (w 0x4bc0c0401f804e 0x4bc36040318e32 0x10ac10f403b8e0e 0x9f43a186c30cf6) (w 0x1584186809308a6 0xc43df8533058a 0x6c0108027003e 0x13ac267401f898e))))) (q (q (q (q (w 0x9f40164031839a 0x1cac11d87bf0d9a 0x13942578406805b 0x1c8c3e08093849e) (w 0x27e38c86990e3e 0x160428a86910639 0x6e404f85330176 0xb416288d50f22)) (q (w 0x7c00d8021004e 0x7340f784ce8037 0x3cc221825a803f 0x2741148594804f) (w 0x1102016c1430552 0x3cc12d802702a6 0x27e2c686ee804f 0x1b8a013c0270d9d))) (q (q (w 0xeec3ee805f0eae 0x2dc1df82f4816f 0x1b8437683530656 0x3cc0ec825a81f7) (w 0x1fdc22483f68237 0x8441b286e30b8a 0x51402f83b90052 0xcac3c281b30236)) (q (w 0xefc1e583cf016e 0x12bc2fa850b03da 0x2de25686cf0dca 0x1b8c12d851b0559) (w 0x136c1b283810396 0xb8a0a9c6cf09b2 0x54c27180b70236 0x11f411f86e101f6)))) (q (q (q (w 0x8437386ed0d9e 0x1aea05bc01b098e 0x3ee00082f901a6 0x17d43588207022d) (w 0xb40de8566822f 0x27c2c382bd0a62 0x51402f811709c6 0x1ba42498197004e)) (q (w 0x1bbc25680b70f96 0x1bb436786e50d06 0x27e010801b0dce 0xb240e084210ac9) (w 0x16043b3845708a6 0x14cc367868310a2 0x10e42288236816f 0xf24214842b09de))) (q (q (w 0x12b43728683016e 0x843738743050e 0x6c376809f0a66 0x27e3d385908037) (w 0x2de1e3829d0bd1 0xc8a07ec0fd0ef9 0x6643b141178f7e 0xafc15180cf0472)) (q (w 0x9f4319837303da 0x45c083868906ba 0x3f4083870f0e12 0x1b5404f40fd8042) (w 0x6c01086d70dba 0x3741078824813f 0x1b2c1ce84b50b2e 0x4c055800105f2)))))) (q (q (q (q (q (w 0x21b438180050bfa 0x1a6438c80ff0206 0x11042df83d906ca 0x3cc38f88af0caa) (w 0xbe416e411781f2 0x10842e680d30002 0x3f4079809f022e 0x5a204fc0210036)) (q (w 0x29c032820d0412 0x20ac36182b281fb 0x6c09c83051026 0x27c01087bf0286) (w 0x18842538750813f 0x64418641178052 0x41c3df81538d96 0x27c36e82c50e1e))) (q (q (w 0x4140cd823482ab 0x200c4098345106a 0x8436b86d30d72 0x32c2a241058036) (w 0x1b0c0a182a90556 0x1e4440c82850646 0x1efc08282c500f2 0x15e400d81550176)) (q (w 0x12142c04079813e 0x28408740bb890e 0x166a082c269028e 0x9a416880a10fd6) (w 0x6c04f80d3061a 0x1b5c36e867f0daa 0x1efc40186b90042 0x2863df86b91026)))) (q (q (q (w 0x28c38181d900e5 0x1a6438f86cb01a6 0xb14186842f0af2 0x8404f87bf0142) (w 0x104a087c01b00f2 0xfc41ec8407069a 0x1d642e681410882 0x206433d87770d92)) (q (w 0x2ec0798103021e 0x1e43df80a1058a 0x2742a24079813e 0xaa415581430506) (w 0x2ec03c81530322 0xb1446a830d0372 0x6c04f87bf0142 0x1e612488128037))) (q (q (w 0x39a04ec01b0751 0x274376842101f6 0x3441af401b8036 0x129419a82170536) (w 0x2134212876a813b 0x89c09f806700ca 0xdac0b7809f8876 0x142a050c3350c1a)) (q (w 0x6a07dc4e7072e 0x3941bd410f82be 0x21341b6813f01a2 0x27c1f083850142) (w 0x108404e86b311ce 0x27e18c8832813b 0x113422584ad03a5 0xcac19883db013e))))) (q (q (q (q (w 0x524417839d00be 0x1efc35d80d301ae 0x1b8c12d809d0f8e 0x8437386e50d06) (w 0x43c37684210272 0x20bc0f9409d8036 0x8429e86ed0842 0x1fe204fc01b021e)) (q (w 0x1dc1cd81e10f52 0x159400085310a66 0x1b9c367807d091e 0x1bb42108139034a) (w 0x8400d87bf0d76 0x1ba203bc32b021e 0x74c3a6889101f6 0xb9c256874307f6))) (q (q (w 0xcc41ce83d900ee 0x1bb421086e7105e 0x27c3df86bb013a 0x6e08780210036) (w 0x1de3ab801501f9 0x417c83c70039 0x117204ec4890ff6 0xff40a085fb04a6)) (q (w 0x11b4235821501b6 0x40c08386890e0e 0x204a04fc1a10646 0x1b4c35c80a1816e) (w 0x91c3ab40d78cfe 0x1b0433d821710f2 0x39404f881281cb 0x11b420f841b01ae)))) (q (q (q (w 0x35c00e86f881af 0x15e404e87bf0a26 0x834188409d8912 0x1c14116883881af) (w 0x59c3fd83c70da2 0x43e25d86de81cb 0x1dc0a1413f8da6 0x1c4434e86cd0efa)) (q (w 0x33c13a823880ef 0x854186820d0412 0x1a2436087b7014e 0x69c03b82c50ce2) (w 0x19c43824077827e 0x39409f80770df2 0x1b4203bc09d0f7e 0x1e0c441409d878e))) (q (q (w 0x39604e83c70e0a 0x6b206bc27901ad 0x19c4366415380ce 0x1a7438d811e82ab) (w 0x55425d87050976 0x39603a80e5021e 0x1b4c38386890429 0x39437c86c101a6)) (q (w 0x1efc00d807701cb 0xa6c0688204821f 0x1b5433f86d70da2 0x55622f888a823f) (w 0x21143c884ab0ae1 0x1b4a0b2c2c51146 0x2843cd411f823e 0x19fc36986d10d72))))))) (q (q (q (q (q (w 0x27c0a240a18daa 0x1be4360815301fa 0xec34487070ff6 0x186c42086be8077) (w 0x20fc089841b0196 0x5428983df01a6 0xec39b8757020e 0x1efc08781390142)) (q (w 0x1efc00d80e5098e 0x47c08382988077 0x148c1f18346813f 0x11c40ba801f0c86) (w 0x1b0438580a7045a 0x1c2434487070df2 0x1efc087811f013e 0x1efc00d80e50076))) (q (q (w 0x114c29c859c803f 0x27e2cb812a8077 0x142050c431028d 0xcd41e381a70b4a) (w 0x17405d809e80a3 0x1941f78051058a 0xcd444280a100ce 0xf6420d824a80a3)) (q (w 0x13ec22080910c1e 0x1a1c36880f30282 0x165c236409f8af2 0x1de2053c0670156) (w 0x27419a80a300f6 0x1ee1c286d50dae 0x1692072c1050285 0x48c1f787010782)))) (q (q (q (w 0x107c442841900ca 0x34c25a881302a6 0x1b4435c8295066a 0x4e436a867f0dae) (w 0xe9c240863a820b 0x3fc0da82750c2a 0x204c03e883500de 0x1c92037c22d01a6)) (q (w 0x76a087c715025e 0x34c03782c50176 0x2ac09883ee80df 0x76c2cb888501a2) (w 0x1b3414a833500ba 0xe1403786c50d86 0x7c4187411f8272 0x1474237818e8247))) (q (q (w 0x103c2058143014e 0x154c3dc83650e62 0x140c0a682d90a62 0x108c05085e905b6) (w 0x1ae433d858f02ce 0x191a050c6bf0d86 0x188c07a84a10ea6 0x18c2f482db0a06)) (q (w 0x1b5433f86d10f7a 0x4ca031c01b01e6 0xdcc07f8179036a 0x204c01e806300fa) (w 0x122405080d3096a 0x18e3df801f0036 0xf643fc88bf0b0d 0x28628f85230a62))))) (q (q (q (q (w 0x1b1435f867b00a1 0x5cc278850c80a3 0x11c424681a90b2e 0x1bc04f86fd0df6) (w 0x6d400b827507de 0xdcc01e80ff02f2 0x34c25a881300fa 0x18c089810500a2)) (q (w 0x10bc00d855d0272 0x1a72028c7bf003e 0x5ec0bf86910a56 0x76c02e82f280c7) (w 0x19ec366858f02ce 0x27e35f86c30d72 0x48c07288110b2d 0x1b7c04e837500ba))) (q (q (w 0x29e06986d50cfe 0x29c03e817900dd 0x372037c0d30122 0x3fc1628821002e) (w 0x1b44343870500fa 0x12d4409803d00de 0x6c2ae8489013e 0x1443df801f085e)) (q (w 0x235406b80928123 0x208406e40939106 0x5c01e80ff058a 0x12d440986870e0a) (w 0x41404f811f00fa 0x6c2ae80510122 0x1d404f40918f7e 0x3f40bd814e813f)))) (q (w 0x51c03380a7034e 0x204402c40a781a6 0x1c141b988d51106 0x29c37d86d10d0e) (w 0x27c06980e700ea 0x7c217855d0912 0x27e00d80910f7e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,174),(1,1805962143481282566),(2,14698537099),(3,14161666199),(4,15704342561),(5,819734303193088032),(6,981883686357368922),(7,626452067739111748440538898577),(8,1053922586415644778),(13,136352328269855),(14,4422025862301046316902538906173471),(15,65894058092349045755609119),(16,1117019714067316767),(17,1040418382992457758),(18,32038157726939636452900870),(19,475425194379431181811578036251),(20,1058466322915647630),(21,1139512972521398418),(22,19109822904841900322993826641530314778),(23,9150643533478849101855),(24,563008783870550061),(25,139104932528309),(26,1393959927061502133799118802974615903288967192),(28,1058466322848497798),(29,2535590913185958663592363417804834),(35,37783396443452339940245537),(36,8523382166934332498065),(37,7718215702),(38,936862533691777099),(39,517972787932028935),(40,626459926642500029562893893663),(42,71032915284526946693070962),(43,7859020125214430339211),(44,15053106169082238205974),(46,68724778967072),(49,16913350691),(53,247725468772589575),(54,932325396946477086),(55,2810174318592186445036166533301994795286396959),(56,435807790716356108556700885127),(57,76171477274726769692713015),(58,16980582514),(59,571994192207910975418723991583),(60,8670956116765028122655),(61,4665464296355326649277589701787679),(62,517946396431925279),(63,13892706439),(64,139104932765884),(66,116009685147786),(67,23575935203518019092471814),(68,136901345615986),(69,247616118666262871633027153943),(70,123615948936372356594786327),(71,524949145984545636301342449809),(72,62266764097610463937036319),(73,2535566150758395371030093045710880),(74,62870636662092568835793031),(75,65893541556454353273356319),(77,563009333223710749),(78,113262180573242),(79,69823067006096590573404191),(80,9335106464014079377458),(81,282281462117691515710375976982),(82,1598832848935682120),(84,1058472916629209118),(85,15089702383366206349318),(86,98416425255046),(87,2535598340524221206903788415500320),(88,1058472916428152946),(89,7084360469554777956385),(90,36271648783040158756298792),(91,247615514203348535978257276955),(93,8389435452),(94,4611978784842451255321),(95,309515235881686740717124452383),(97,18438295717155610491609113),(98,539799892430775815836363120665),(99,86871619592215),(107,35737819226144),(108,563000535318700064),(109,1012658830597341971164761939978),(110,23575307942155871548686342),(111,297136439951769769080447582240),(113,75263971181233261386203250),(115,986336699053498390),(116,2398342472198974070813),(117,8043298378475171471382),(118,7416419864085382987921),(120,309519467896958272748447645728),(123,391236204210903815452025438238),(125,58830852169805),(132,99740291233318485568880710),(135,623992506203507668607664840736),(136,14942272545964605792262),(139,581898014790524409870815772688),(141,71032029719199367100096539),(142,936862535436583047),(144,109407312994335),(147,9298217483321558556787),(148,129208120205519),(150,30829084315358019092299782),(151,309519770349819128640803627040),(154,86871082803233),(155,8043618148895544500275),(157,76171477274726773383766071),(158,3894613867712329179010947229163535),(159,9298140900128331350048),(165,1058459725644292241),(170,75260244357893994932822048),(171,292766964819157017),(172,296757132197643645547159503421518861565983),(173,35737886253073),(176,105563586494497),(178,75260244438958238469677088),(180,1115125743146102711470055765401584230054576134),(181,123314381654333946153549857),(184,284758249259498832057036365873),(186,481939041500487691),(187,80273610948643),(193,1135036308512653446),(195,32989308665867),(196,14905419600110310195234),(197,95117554827398),(198,99515601338502),(199,1040455764978294861),(200,18136064266755552825303066),(201,8670956116223795126295),(202,194621209362531),(207,1324114368224616454),(209,9187537021625127215218),(210,105563720646689),(211,827471),(213,15503515783),(215,36272091640008665385730100),(216,864793393640194081),(222,56631425966121),(223,37782953631507184999530530),(226,9186996507748172447766),(227,9002997513394294587451),(228,63228496027733),(232,30225285546889652440727562),(234,15772000427),(236,129207314800794),(237,309515235881686729172118134806),(238,9187293788211378331798),(239,297137347494716228791800496162),(240,1135012669817847841),(241,1121498023584948377),(245,97318390186017),(249,442401),(250,986403780672331923),(251,1058456975187476648),(252,8275485592711739642850351551971338),(253,581894387459681215285601501215),(254,16913375373),(255,76473265746556739791331473),(256,1450155),(265,309515236398254119927551426594),(268,284758249370291897483550523423),(269,74960485185573312805470238),(270,16617195839725788761101275759716155398),(280,14698496083),(281,139104596959389),(284,4421711386238358975924283461820422),(286,1135036313881641130),(288,1040455772562309254),(289,127007486197895),(292,129207314800667),(293,112434676557185976996888658),(296,1058459725644046478),(297,43435876941838),(298,9335174026812368273522),(299,1121520566324584562),(300,139104932561010),(301,8043645209524696244251),(302,15089887047994768236578),(311,6174736463),(312,124806650757288),(324,76170370253907369941794847),(326,409860005374984223),(329,101709187899409),(333,517970588103991318),(335,247607352588871973286095110160),(336,954876934013198478),(343,136903225057464),(346,15705358563),(347,282281462117732075598034624546),(349,517946396499173398),(357,562982392370028573),(361,9298217483321558556807),(362,563013732276854829),(364,16980541613),(365,136904701190297),(367,2535598340524221206903788348391456),(368,34759015656392787813941270),(370,105563720744993),(372,623987673341262007712604233758),(374,623987672086734768822907306014),(375,4746559272451342255168236735086624),(376,2069053384507318309965187319660578),(379,98967590625448),(383,109408319979558),(389,20771621588241142665477075745131331618),(395,2150183034105780239313138958794822),(400,2398342472750273396767),(407,517972787932651570),(413,116006195052594),(416,522480784800964663),(417,1058466322848489614),(419,2373296955899913120224057109921802),(420,128108541304966),(428,284757040001696357150672281622),(429,2028389531003566467373077434023942),(432,1135036313881780394),(433,517946396499173414),(440,481935193410887691),(441,19647221536770239666315286),(442,68724778598429),(443,12175328519691929477130),(450,15435685923),(452,1824026575273435208),(458,1139547611365736648),(462,48384014999583),(464,123617277192009961460531234),(466,68726658236495),(473,579425458704555253046377447483),(475,247613398214215838445227622410),(488,414381199470534730),(490,128107132076235),(498,1787947744971800582),(499,120410819158130),(500,187),(502,120410684416114),(503,1841990940500246534),(515,1837537374155546696),(516,1098995421160906905),(518,409876496572956695),(520,1121523315976560841),(526,1747451636638908488),(531,1058470171944280203),(540,1837523629186318408),(547,1040455772629491847),(556,414381197456834591),(569,194620672491619),(570,13060808272824979218470),(571,5302206478),(572,129208120270962),(573,15705333875),(574,15436898419),(575,562985691509047338),(587,1769933346462318598),(590,770184259716964405),(592,837768498281513018),(595,1058466323251191922),(599,7248601161),(602,30238717501454),(605,68725584298016),(608,1121512869139513513),(610,2535598340524258100406781188079688),(613,810742502202261534),(618,129207314800787),(634,58830449516621),(637,14351832620417824284678),(639,864790096045736000),(641,139104932503705),(649,14630674533),(650,563016481593188412),(651,562985691508891665),(656,2150183033198864495658334096523334),(658,1121530451996409888),(660,1139547610090717298),(662,9297996782740225589302),(663,124258908258418),(666,1058472919313989746),(670,1035941176878358592),(672,13724918087124272185396),(673,13724936103172250435636),(675,139104933027954),(676,136905641074802),(677,96768433111182),(679,139100368904306),(680,35738154893343),(685,2434141716387387666637115038695458),(694,127008760971335),(702,4612203982416274448410),(705,68727262109756),(708,9335174026808475754610),(713,1035941727305842822),(715,224307083681868),(716,14315123789751604543522),(720,15089887040847405711394),(724,14499591230488700059682),(725,32040223802813787805122570),(726,14794739135668052885538),(727,309515236398254127075517857826),(728,168799994745461830155495944966730982686754),(729,139104932528242),(733,3350823),(734,139103993348269),(736,68726658031664),(737,68725583904785),(739,8634112154473641828406),(740,247615513981987629636415406086),(743,1053929182612791326),(744,2434136759790973803798492227059736),(746,58035302350015978734583834),(748,7084261373319203307553),(753,1035908187906162790),(756,6174662688),(758,1121520566325100658),(759,16712007737),(772,9335173992173523943454),(779,8634112156672665083962),(780,292766415130460189),(781,7718191139),(782,7084261372214187917342),(783,1135026963468754974),(797,112434676557185976996626482),(798,159),(805,1139547607003398258),(809,70730646661362233630933022),(814,6174277649),(832,837749804301860922),(834,864771402066083904),(837,1058472919582482546),(845,9187500967539139477657),(847,1134987379708313724),(848,9334831712004035788945),(850,255045874595941926838200352774),(852,7084261372214456352798),(858,1053955570891857998),(888,70726772624412777812230184),(889,105555331112985),(896,284756435243629658348332335110),(902,7084369466306188484638),(907,711647913209888798),(918,13429788191944845393964),(919,517967839324758071),(920,5302206534),(922,113813011112078),(923,409860003831472150),(925,1135035763588415581),(926,9335174024061777281193),(927,120410080493651),(930,8486484160886587252763),(931,113812741693455),(933,111606604980306),(936,116562259992721),(947,563016481123033141),(948,76170370253894175802261518),(950,105563317084191),(952,120410818691186),(956,5906227232),(957,1139547610090455154),(958,9298140900131283918875),(959,8121016376),(964,8633787858466026315806),(965,7084396487906167980065),(966,8670987641972487217325),(967,68726657916945),(968,562985691509096480),(971,102264782659642),(972,8634058125027579117706),(976,9298275992726473170974),(978,128648968003619),(980,1058466322848465038),(981,6912860174),(982,16980541501),(984,1116998271308333089),(985,105563720712225),(987,517946946456313882),(989,517972787932512298),(991,183),(992,68726658138172),(993,12885426206),(994,68726658039856),(995,927847086958428193),(997,8634112159971199967296),(999,136905574105288),(1000,1035933478015516705),(1003,414381199000559647),(1004,5503377433),(1005,129207314784371),(1007,16712106153),(1008,1053947876525031457),(1009,139103992914077),(1010,981890282486972449),(1011,68725584314442),(1012,193),(1015,9150449851754554531870),(1016,120410416455795),(1017,62870636635070971071570060),(1018,68726658187338),(1019,414381198463688735),(1020,139104597393612),(1022,113260301525022),(1024,68725584248858),(1026,9187239745015581425809),(1027,1139539913509298381),(1028,101709188038688),(1030,433330395495545679354710450198),(1031,7248609359),(1033,30238717501466),(1035,1139547610627539144),(1037,481935743771099215),(1038,68725584363552),(1039,864777999537807390),(1040,35738154696721),(1042,5167775776),(1047,48383209693215),(1048,563009333223759931),(1050,30790016974879),(1053,265742616732360733),(1055,63228026109978),(1058,68727262240828),(1060,113262583226432),(1062,56630755057686),(1063,136904701657257),(1065,8043600158138682769478),(1067,355801414737510407),(1068,563016481593114674),(1069,139104932905173),(1070,517946396431958042),(1072,262473513687866013821801209896),(1073,12470512453667898179602),(1074,20771621605574722358410737808524582946),(1076,6641625099887354978334),(1078,6912860234),(1082,13892722831),(1085,70730646931601301017346078),(1086,120410079911963),(1088,129207784562827),(1089,563000535318749216),(1091,12886081569),(1094,6862900427386754883622),(1095,139104931954745),(1097,65893320177534707198853134),(1098,563013182521401386),(1099,1139547610761756872),(1102,7248289809),(1105,68726658236496),(1108,1139547610627612876),(1110,14698561563),(1114,16711614581),(1120,127008761258150),(1122,68727262240860),(1130,562985691509030944),(1143,14698102859),(1150,8389304400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14a43bd83ed0055 0x165c0aa808c8057 0xac366805d01e2 0x19ec35c86c3085e) (w 0xcd40518193056a 0x10bc36286bf0cf6 0x6d40bc812c8057 0x8b415d80ff04da)) (q (w 0x29e01e8017011b 0x4840a3874708d9 0x1c056852e81cb 0x2960528472815b) (w 0x9cc297808501dd 0x65c136826b0442 0xdf419488c1006e 0x148a01bc479070e))) (q (q (w 0x1fd415283650e7e 0x3cc36285c7112a 0x139447784d0810b 0x17a432e806881df) (w 0xf941f785a3080e 0x13d424580fa80d3 0x17ec32e886308ba 0x3e405580dd0bee)) (q (w 0x41c05180ff0206 0xfc0f4802481e3 0x1edc42e80c902f6 0x129c1944015802a) (w 0xaf415540258686 0x1de405b807a807f 0x1ee33f86d50da2 0x1940a2804508ed)))) (q (q (q (w 0x11dc1298376808b 0x1960228141016e 0x1b63d484d500d9 0x1b7a05bc3df0fcd) (w 0x32636986230b86 0x17a419a81a7062d 0x3d620f841b078e 0x11aa04ec09d027d)) (q (w 0x1c0207cc7fd0c3e 0x148c3d5841f009e 0x17a43c4817509ea 0x199c336822d0ef2) (w 0x3ee33586590cc2 0x13600083bf0099 0x26e272845b0135 0x207ec2030001))) (q (q (w 0x52c00041058f1a 0x47e0d180008227 0x2091c4270001 0x254000412b901a) (w 0x1c60388000812b 0x2096c8690001 0x23c0004131888e 0x60248000811f)) (q (w 0x15ca024c3df0389 0x2162099c4bd072a 0x12240118473045a 0xb543d081948283) (w 0x13943b381890062 0x12e41c486010282 0x199c1378047096e 0x19d433586590912))))) (q (q (q (q (w 0x11e2023c6730842 0x920a0c46f0e5e 0x1fbc3bf402584a2 0x6c339866d04c2) (w 0x1b8a0a5c63d0fd2 0x1fa40fd414d851a 0x54e00a8144829f 0xaec06d85f100ca)) (q (w 0x1b8403a8779008a 0x1a0c36784c7029e 0x1960a587e90dca 0x201c019873d09fd) (w 0x11f42d941558b7a 0x5560a587e902aa 0x1b8403a828d0431 0x131c032827302aa))) (q (q (w 0x1b9c34186630d9e 0x192a032c14b0fd2 0x17420aac5890112 0x175442e81e9049a) (w 0xaec03e811b036a 0x1b3c2ae826102aa 0x52c3f486e50d06 0x10fc04b411b81a6)) (q (w 0xd9423083d902aa 0x14f4436884d0832 0xb94069811b0f8e 0x1b9c032876d0de6) (w 0x1960a587e90cc6 0x12d441a819b010d 0x198436b815b1026 0x78c260408782f2)))) (q (q (q (w 0x7742a580810996 0x31c40f816d10ea 0xaec41a86410182 0x65c043822d0c32) (w 0xc4415e8207111a 0x21e1d187e9061a 0xf7c20c80190439 0x3ac369841f0202)) (q (w 0x34c079803d03b2 0x1b543308813096a 0x227204bc3a30cfe 0x3ac11c859709e2) (w 0x76405580dd0a26 0xf407f8179002e 0x12d4069807d01e6 0x214a055c3a31026))) (q (q (w 0xefc43a848b0052 0x1cb423687170a1a 0x184430585970c76 0xc3c16085ad0b42) (w 0x19ac3368171104a 0x25c11680ab0cb2 0x201c043827904ea 0x131c130847d0b7a)) (q (w 0x52c03285790aba 0xc3415e82588053 0x52c0328029111e 0x1463f480508053) (w 0x17a407a808b0535 0x19b433387fd0ef2 0x131c02886590cd6 0x52c03a802900ca)))))) (q (q (q (q (q (w 0x77440284ca8053 0x110402487e4810f 0x30400382e101e6 0x16f41168151010e) (w 0x138c09e850e800f 0xd9427084d90396 0x199c3fe886d0f56 0x19423e815f000e)) (q (w 0xb940d887b3034a 0x52c3f480290fa2 0xa43d982e502aa 0x1e31e814b0fd2) (w 0xa63f4814f0cc5 0x19624384810a3d 0x242043c63d0cc1 0x1fa43678661012e))) (q (q (w 0x36c0fc408b8c7a 0x17a402284bb08a6 0xa4370884900ba 0x25e37386ef0cc6) (w 0x1c26387e90d06 0x306045822d00ca 0x33c2cc84fb02a5 0xc441b981ed057e)) (q (w 0x31e11680650aa2 0x35c06382750155 0x4bc33a869d0122 0x131c3f480650182) (w 0x22e045822d000e 0xe61c082d30071 0x1372045c63d0115 0x20c40e5836509c6)))) (q (q (q (w 0x198c30f847f0fce 0x1f941ef857d020e 0x1062060c22d03c2 0x1cc406983650462) (w 0x7f43c540c78cc6 0x72c07984db06c2 0x31c162847f0f6e 0x30409387c7066a)) (q (w 0x1f440d8822d03c2 0x22c23e80070fd2 0x540a1408b8c7a 0x4bc33a87690efa) (w 0xf4200ac22d00ca 0xee426281bf06ca 0xefc1e683cb01b2 0x21d425d881d089a))) (q (q (w 0x157403c80c90da6 0x1b7c36a867f0116 0x1b3c0a580d7000e 0x1ec40940cf8fd2) (w 0x1ee0458661019e 0x1fa434186e5012d 0x19d204bc007098e 0x9240c840cf80f2)) (q (w 0x1aa417f806c81b3 0x218413180d90cda 0x1e4405d81b904ea 0x11bc06782c511aa) (w 0x19d2036c4c70072 0x33e13080070512 0x37428280190929 0xf43a2882110ca))))) (q (q (q (q (w 0x2ec46a81470322 0xbb43c88275058a 0x5f413182650456 0x2ec0dc827510c2) (w 0x33c16288d50f22 0x131c3f483a300da 0x25c04580070aba 0x1de2036c14b00f6)) (q (w 0x131c390870501ea 0x16444140cf885e 0x21840be826504ba 0x1e4405d81b904ea) (w 0x131c06782c511aa 0x16400f80f880b3 0x25c00387e900da 0x1b8a02cc63d00f6))) (q (q (w 0x1b637788490976 0x1fa40d288750049 0x4c2c940258c7a 0xf841b2804101ba) (w 0x96c3eb87f70292 0x1a0c331844d01a6 0x20c3f281b10746 0x1063f481a510ea)) (q (w 0x1f7c192808f0995 0x57c2c185310f9e 0x1f9402082c50112 0x6c40f081a50f66) (w 0x52c00387e905ca 0x18f40458059004a 0x1f1c19a80c6804b 0x20c427685208083)))) (q (q (q (w 0x23f415b8461083e 0x2ec19a815f0ffa 0x131c2178041058a 0x1f1c1c287d103c2) (w 0x34c03386a48083 0x19e37286630f56 0x107c26f849d035d 0x23f41b2836709c6)) (q (w 0x160c436883104de 0xb140af861f0ffa 0xe1402087e500ce 0x1f440d881e10f8e) (w 0x22c003855d0fd2 0x18f4012814b00b2 0x963a584e0800f 0x1bba020c14d0cc5))) (q (q (w 0x1a0c3708663017e 0x107c0da803480b3 0x1f441a804b08c2 0x38433180d3105e) (w 0x12e11680650f66 0x194382812f0dc1 0x34c0514067845a 0x1ee1c286750e42)) (q (w 0x18fc13d80c302ad 0xc2d340838cea 0x61c06680d5021a 0x86a001c2690552) (w 0xbc2044c6730842 0xb0415f81b302f2 0x194186831106c6 0xb040c3408b845a))))))) (q (q (q (q (q (q (w 0x67c2db84970b52 0x33425c8537111a 0x9a42b5856901aa 0x1224047c421045a) (w 0x198413086730e1a 0xbc33586590cc6 0x25e31e87e9000e 0x1fa4017863d0151)) (q (w 0x1922017c097000e 0x1fa4367883b0466 0x16f427f802f0aaa 0x1c01787e9109e) (w 0xf644568812812f 0x1fa4367822d0a46 0x96c40940a388de 0x198c04b87e90146))) (q (q (w 0x1e402840978fd2 0x1824051c09700a3 0xbc00385bd109e 0x1284146800c8153) (w 0x30e281802e817f 0x1fa43cb80c50c69 0x2fc06182bb018b 0xbc427826101a6)) (q (w 0x198205fc5bd000e 0x122405480bf0116 0x18ba054c007012e 0x213c02884cb0a06) (w 0x14601780070b7a 0xe8c00e80ab0da5 0x1c244826100ee 0x128439b800c80ef)))) (q (q (q (w 0xbc42780d30066 0x3613985bd000e 0x14400680330995 0x16f4054827304f6) (w 0x25c0178007109e 0x12f427c8896801b 0x146244808a8067 0xb6c2bb803304e1)) (q (w 0x9cc13d862f0a06 0x1f6c051866100a2 0x3404b802f000e 0x14606b80768067) (w 0x1de04b8033048a 0x34c02882750255 0x28e099857680a3 0x25c01981d500a1))) (q (q (w 0xbc16d80c480a3 0x34c15d8261000e 0x14413884bf0bde 0x34017800700ee) (w 0x9ec04540518066 0x1de24485030c5e 0x122425f85ef0115 0x9c43f180f68153)) (q (w 0x19ac32c80770152 0xcc02886610cd2 0xbc0038097001a 0x57c265400d8c7a) (w 0x16f43d9850309fe 0xbc3f4863d109e 0x7fa019c00d000e 0xb6c13884f903aa))))) (q (q (q (q (w 0x1ecc17285030166 0xbc3f4863d034a 0x582006c00d000e 0x1462aa85030466) (w 0x1de28f81370a39 0x1b42006c00d0065 0x1fa4367866100de 0xbc2ae80070912)) (q (w 0x9e42d84033801a 0x4bc160808b0d3a 0x8b403282a700b2 0x122426387e90066) (w 0xbc006855d000e 0x2a612e8596812f 0x3401c842f012d 0x1ecc04a8240812f))) (q (q (w 0xf5404b8151034a 0x80417b84a3048a 0x136431e884f01fa 0xe411e85010396) (w 0x1c006802f0fd2 0x21f429140958fb6 0x198204bc22d10ba 0x2ae3f486cf0122)) (q (w 0x1fa433081b100f1 0x137c0e580970c7a 0x6c401940798702 0x1bc33a40338fd2) (w 0x1fa40338059025e 0x15740038489098e 0xcc1168065001a 0x1a6c2b94059805e)))) (q (q (q (w 0x1ecc28f853105b6 0x18f40198059045a 0x11bc21787e900f2 0x1c00680950a02) (w 0x6c40554033805e 0x1f6c01940598fd2 0x1be31e80aa8067 0x1e636f80b70da5)) (q (w 0x3426380150051 0x18f406040298c7a 0x50431e87e4812b 0x1fa40148095812a) (w 0xf5a04bc00d000e 0x12641da83bd10ea 0x1dc2988575097a 0x137c31a846f03c6))) (q (q (w 0xf7c1b287d909b2 0xcc04b86d300f2 0xbc003800d0a02 0x25e31e81b080f3) (w 0x131c3f4801500d9 0x1b631e800d013a 0x16204ec0790066 0x5043f240b78c7a)) (q (w 0x1fa404a40bf8182 0x2dc0068033000e 0x32203cc079013a 0xcc03c81130052) (w 0x1fa40898887001a 0x1a7406f402980f2 0x22c032812f02e2 0x2fa033c22d00ce)))))) (q (q (q (q (q (w 0x18f400680070fd2 0xa403cc06d016e 0x4a400340298066 0x1b3c31e80408067) (w 0x1982020c0330fd2 0x984369863d003a 0xcc1d180070912 0x342638014812b)) (q (w 0x18f404a80410066 0x10e41a78108802b 0x11406d40338be2 0x148c20f80a48083) (w 0x198c08a844107b2 0xff422b80330082 0xdd43bc846b0c92 0x1b9437786e11092))) (q (q (w 0x10bc24484c70d06 0x131c0334045845a 0x12242ae806f008a 0x1c017800d002a) (w 0x5600a806d0fd2 0x1412184d50315 0x11601480070702 0x67c01a85bb080d)) (q (w 0x20d419b832d036a 0x198c02580e100fa 0x1b94341863d0f66 0x212447e822d0dde) (w 0x1fa436786ef0dc2 0x34017855d0912 0xd60228007002a 0x10c13a82790b55)))) (q (q (q (w 0xb1423f82a90006 0x18f40f086590cd6 0x57c0b1842f098e 0x1fa401a80b7045a) (w 0x5401481e5001a 0x1f5c3314035808a 0x1b8c31e844d07be 0x343f486cf0dde)) (q (w 0x1fa404b4043806a 0x126c2f78362808b 0x21d42a58197004a 0x6940f5861f07be) (w 0x18f40af81d50fca 0x1c3f48043008a 0x54014800d005e 0xd403c400d806a))) (q (q (w 0x414194400d801a 0x22040c1825701c6 0x104401c811f0262 0xbc00ac25508f2) (w 0x96003800d04c2 0xa63f4809f0d9d 0x1b9437781db0dc1 0x1fa404f40358d06)) (q (w 0x342638023004a 0x940148035000e 0x954263802301a6 0x984003800d005e) (w 0x632012c63d0fd2 0x7dc29a80b10356 0xdc195868b0886 0x11e402a8123018e))))) (q (q (q (q (w 0x1ecc0d2811f02a2 0x131c01180d30f8e 0x984003800d002a 0xa601780250fd2) (w 0x2004137841f0b91 0x96c22687d710ae 0x1a0c37280290fca 0x1f1c12a81e1008a)) (q (w 0x9840178025002a 0x131c01180d30fd2 0x8c0af800d000e 0x94003800d098e) (w 0x6c04440078c7a 0x282006c2610fd2 0x3ec33740238f12 0x24c0084025800e))) (q (q (w 0x1a1434f85e302ee 0x19241b281f48023 0x1ba43e582cb0fea 0x742014c6ef0f86) (w 0x72c274812b04ea 0x110c1b284d3099a 0x12d440980f3007a 0x1b3c33080d701a6)) (q (w 0x1fa436a86170db2 0x20d430e402f800e 0xd61e982af04e6 0x15da01bc07f0239) (w 0x17c13983bb0692 0x19b2021c4b5106a 0xd401b80430046 0x1fa43f888a90652)))) (q (q (q (w 0xbc116800d000e 0x1f2c19d80288047 0xd940e687ba8053 0x5c2c98169011a) (w 0x204c03e805f0206 0x8b403280d3096a 0xc42578212806b 0x19d42e788830a72)) (q (w 0x10e33687890ca6 0xa408780d7006a 0x194002801100c6 0x6d42cc4029845a) (w 0x1f441a84fb0a72 0x1f2c1d980311026 0x1a0c37787c30dd2 0xd6116806504c2))) (q (q (w 0x5a423880310c75 0x40c04682750c1e 0x12d4409883509f6 0x156116806501a6) (w 0x19403180d70086 0xd601a810f045a 0x8c01a80130051 0x157400387e9005e)) (q (w 0x9c4094023801a 0x1c3f486e90f96 0x1fa40128091004f 0x184c2a140238046) (w 0xe741ff804f0222 0x1dc25a8813044a 0x15742bc832f07be 0x1b6430b86d70cfe)))))))) (q (q (q (q (q (q (q (w 0x1fd2014c6d3000e 0x1b7c064813f009a 0x185c36c86610052 0xa6011800d000e) (w 0x5c0bc80550e15 0x35c25a807d051a 0x21ec2ae8007004e 0xa41168023001a)) (q (w 0x7c0134029800e 0x8c01487e9004a 0x174408182e08047 0x20d40bc81b5068e) (w 0x8b403280d300fa 0xc2c1848002804b 0x943318659058a 0x1cbc29980310a72))) (q (q (w 0x148c1f180650a3e 0x782012c22d08e2 0x1cbc3f280250142 0x11c4116812501c2) (w 0x1f4402282e50f66 0x1c3f480230fc2 0x843e140238c7a 0x12d40538812804b)) (q (w 0x92013c07d01a6 0x1fc405140258fd2 0x20d402482730dc6 0x8b431e866301a6) (w 0x203c26487308053 0x1b8c255832b0142 0x65c02484a30952 0x11ec331807d01a6)))) (q (q (q (w 0x1b8431e86e9045a 0x1fa436780250052 0x21a012c023000e 0xa601187e90042) (w 0x1b4c017c7f1102d 0x34c1d1841106b2 0x1c23d86610156 0x18f433f80230912)) (q (w 0x18f43f740298052 0x22c13087e90042 0x22d41a040318912 0x37a01ac7f10cd2) (w 0xd433387790152 0x9c32c80a3071e 0x9f4139822d00ca 0xc4244808b04ea))) (q (q (w 0x18f401180250052 0x1fbc32c808e8053 0x9843f480210f62 0x19401280230912) (w 0x860148045045a 0x5ac206810b07dd 0x14c02b8750806b 0xcac1de83bb0f32)) (q (w 0x354066803510a6 0x1f941ef80490c36 0x21d40108411005e 0x2409a82e50f66) (w 0x8c23d82610fd2 0x1141168065004a 0x176201ac0070052 0x4b435080710232))))) (q (q (q (q (w 0x144007815f0996 0xb9409a81510fca 0x63c1db400f8f66 0x20fc200810b0e62) (w 0x1e941b5881b019a 0x3c1ef83410092 0x2401087c7109e 0x94011847b0fd2)) (q (w 0xa4022822d00ca 0x3e31e8035000e 0x146446285af1089 0x5c00c826d0832) (w 0x14340809901ba 0x39401e86d3083e 0x34c25a881306b2 0x1643c783a30262))) (q (q (w 0x1b5433f848908f6 0x35c00786df0db2 0x1fa433086cf000e 0x9c33140178046) (w 0x5c01184890fd2 0x139445a85808033 0x43c0138675058a 0x22c139800f000e)) (q (w 0x5c00c80310912 0x12a00bc63d0046 0x1f42ae81970ada 0x1fa434186630036) (w 0x4ea00cc00708f6 0xb1400380090a2a 0x1fa400b81e1008a 0x10bc1744021801e)))) (q (q (q (w 0xc2c18488350006 0x49403288450a72 0x11fc0bd82c505ca 0x842ae822d03c2) (w 0x1fa40f080090032 0x1140078023000e 0x21a007c63d002e 0x1b3a00bc7e90036)) (q (w 0x1eb42a387e90a4a 0x6600780170a8e 0x231423483ff0a81 0x11b41ab88a28043) (w 0x185401085af079a 0x157405782cf0742 0x1b3c36a867f002e 0x1b3c00780d70fd2))) (q (q (w 0x1b6400c86df0fd2 0x1f0a00bc045000e 0x3200cc7e90036 0x2cc3f9400d8c7a) (w 0x153c02d839f0996 0x5443fc82d90b0e 0x1fbc21085690a62 0xb940d287b30f62)) (q (w 0x34007863d04c2 0x863f4801b000e 0x86010800f00e9 0x2011c63d0ce9) (w 0xba40d282c5038e 0x15a4298863d03c2 0x4ec03980090842 0x6c006814b0032)))))) (q (q (q (q (q (w 0x3c00b80210fd2 0x18f40234019800e 0x8400b814b0032 0x3600687e90036) (w 0x6600b87e90299 0x3bc03482a500d5 0x3cc07f803d083e 0x34c40984b501ca)) (q (w 0x1b9434180170032 0x1c01086ef0dd2 0xd5c21c40198fd2 0xe9402e804108a6) (w 0x6437087790bd2 0x1ba43728683002e 0x1fa400380210dde 0xa7a00cc7e90f86))) (q (q (w 0x1f0425882c70592 0x119423088a30f8a 0xeec2f68750804b 0x69400382b510ea) (w 0xcac1ec853d0fd2 0x574012882f073a 0x3400b800f0272 0x1bbc37486e50d06)) (q (w 0x1b9c00380210032 0x963f487c30fd2 0x42a483e70811 0x6bc20f81208003) (w 0xd941b482c7077a 0x20043e088c507b6 0x1f9412d844d0fae 0x157400788750002)))) (q (q (q (w 0x5c04d8649001a 0x8437780070dd2 0x4e40d2876d004a 0x77a013c0190fd2) (w 0x107c3e082c70592 0x115c05a402988c2 0x6ec014882f08ce 0x21242e083a511fa)) (q (w 0x157400b80270dc2 0x1bbc3748683001a 0x1fa400380210032 0x1fa43e180250912) (w 0x18b405c80ec8033 0x4c0308011015a 0x106c1bc80f10652 0x1407387710886))) (q (q (w 0x204c144827301e6 0x1fa425a80d30642 0x1c9415a800f04c2 0x195c38d869d0e42) (w 0x6409c808301d2 0x160038021002e 0x7c382842f00f5 0x8400787e9000a)) (q (w 0x1252002c1390032 0x141438e819b0666 0x114c2d5835b0de2 0x220c104886505be) (w 0xb1405d88d500c6 0x463c8827904ea 0xb143c881910206 0x157400b800f000a))))) (q (q (q (q (w 0x1c0108019001a 0x140108022800b 0x1c741318474800b 0xb7c0c385050c06) (w 0x18c008886504ba 0x9d416280bb11aa 0x157400c80050f22 0x3c00b8021001a)) (q (w 0x156c1874005800e 0x107c316820f079e 0xa2407282750002 0x20c32b80d30642) (w 0x1fa409c809f01d2 0x157400b800f04c2 0x1a740028489001a 0x8c010801901ae))) (q (q (w 0xcc35a40118042 0x18e4313846d0002 0x115c283873b0ca2 0xb7c22d8453089a) (w 0x220c410886504ba 0x2ec46a855d00c6 0xb141868275058a 0x2f4007800d000a)) (q (w 0x8400b80190022 0x18f40f04001800e 0x21941118002800b 0x118c22687c50612) (w 0x57c03184e50f82 0x1416280bb02c6 0x157400c80010012 0x1c3f48021001a)))) (q (q (q (w 0x197a000c017001e 0x1fa400d80010f7e 0x113444140038c7a 0x1aec35c86cd0d82) (w 0xfa002c0010fd2 0xa840ec808101e6 0x72c44e862110ea 0xe0426c84e109c6)) (q (w 0x19ec32f81590072 0x43f486bb0d72 0x131c23e80030746 0x1072003c63d0f7e) (w 0x34427d84f50392 0x21d40a381450016 0x1414404400980be 0xcac1a484910aee))) (q (q (w 0xabc14986208017 0x2c1dd400d87a6 0x2439a8365099a 0xca41a5800d006e) (w 0x1fa435d885b0fe2 0x1b1c361867b0d72 0x1c00086c50b8e 0xfbc30a40098006)) (q (w 0x32c22483710496 0x13c39b845907be 0x15e400488930d82 0x1b1c33d86b90aba) (w 0x1c00186c50b8e 0xb2004c0010cbe 0x14b41628085037a 0x197c00486cd000a))))))) (q (q (q (q (w 0x1b0c33d87e90d76 0x1ae436285c70d8e 0x1efc31e80070002 0x260018075000f) (w 0x1c0028517022d 0x197c35c87e90d76 0xbbc00080090d9a 0x1b3400380030aba)) (q (w 0x1600087e90012 0x1443a85170c41 0x1ae432f80090d9a 0x1efc00087e90d76) (w 0xec42240058c7a 0xb1446a888302ca 0x1b1c208802f0d9a 0x1b0c33d812908f6))) (q (q (w 0x1c00e86c0800f 0x1fa435d86b90cbe 0x122400183a30002 0x1e31e87bf000a) (w 0x1b32004c00300ea 0x1fa42ae800905de 0xc0028007002a 0x7ca001c7bf0002)) (q (w 0x7cc00140058002 0x24432f40038002 0xc00087e90d76 0x27c01540078f7e) (w 0x1aec32f801b003e 0x1efc00180010fd2 0xfa4002863d000e 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h43 h48 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u95 Z1157 95),(R u34 Z2134 34),Z3773⟩,⟨Z346,Z1404,(R u34 (R u18 Z2551 18) 34),Z3986⟩,⟨Z631,Z1606,(R (R Z2805 u114 114) u120 120),Z4111⟩,⟨(R u82 (R u65 Z859 65) 82),Z1892,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R u48 (R u43 Z2229 43) 48),Z3901⟩,⟨(R u1 Z423 1),Z1452,(R (R Z2641 u119 119) u123 123),(R Z4017 u23 23)⟩,⟨Z660,(R u34 (R Z1729 u2 2) 34),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4157⟩,⟨Z949,(R u98 Z1950 98),Z3328,Z949⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3940⟩,⟨Z512,Z1502,Z2693,Z4040⟩,⟨Z735,Z1779,Z2989,Z735⟩,⟨(R u82 Z1000 82),(R u48 Z2013 48),Z3524,(R u82 Z1000 82)⟩⟩,⟨⟨Z305,Z1341,(R u48 Z2448 48),Z3965⟩,⟨Z565,Z1541,(R (R Z2752 u119 119) u125 125),Z4067⟩,⟨(R u48 Z790 48),(R u98 Z1841 98),Z3087,(R u48 Z790 48)⟩,⟨Z1071,(R u43 Z2077 43),Z3637,Z1071⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1197 56),(R (R Z2166 u108 108) u110 110),Z3813⟩,⟨Z392,Z1420,Z2594,Z3997⟩,⟨Z637,Z1623,(R u56 Z2878 56),Z4127⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),(R (R Z3225 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1242,(R u48 Z2235 48),Z3915⟩,⟨(R u65 Z441 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2646 u119 119) u123 123),(R Z4022 u23 23)⟩,⟨Z681,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),Z4166⟩,⟨Z961,Z1971,Z3488,Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1293 18),(R u48 Z2330 48),Z3946⟩,⟨Z524,Z1509,Z2706,Z4047⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R Z1796 u97 97) u107 107),Z2994,(R (R (R Z750 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1012 82),(R u56 Z2021 56),Z3553,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z323 u23 23),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3971⟩,⟨(R Z613 u108 108),Z1547,(R u56 Z2757 56),Z4074⟩,⟨Z804,Z1860,(R (R (R Z3094 u59 59) u64 64) u188 188),Z804⟩,⟨(R u18 Z1081 18),Z2097,Z3644,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1203 u23 23),(R u43 Z2185 43),Z3847⟩,⟨Z402,Z1433,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4007⟩,⟨Z645,(R (R (R Z1631 u31 31) u64 64) u160 160),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4132⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z3317,(R u82 Z907 82)⟩⟩,⟨⟨Z172,Z1254,Z2281,(R Z3922 u23 23)⟩,⟨(R u65 Z449 65),Z1478,(R u56 Z2654 56),(R Z4029 u23 23)⟩,⟨(R Z720 u110 110),(R u43 Z1754 43),Z2965,(R Z720 u110 110)⟩,⟨Z967,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3495,Z967⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1306 18),Z2339,Z3956⟩,⟨(R u43 Z530 43),Z1515,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4053⟩,⟨Z777,(R u34 Z1802 34),Z3001,Z777⟩,⟨(R Z1044 u23 23),Z2041,Z3582,(R Z1044 u23 23)⟩⟩,⟨⟨Z332,(R u95 Z1372 95),Z2499,Z3978⟩,⟨(R Z617 u108 108),(R u127 (R u95 Z1589 95) 127),(R u56 Z2769 56),Z4093⟩,⟨Z817,Z1872,(R (R Z3119 u123 123) u128 128),Z817⟩,⟨(R u18 Z1094 18),(R (R Z2114 u97 97) u107 107),Z3670,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1216,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3866⟩,⟨Z406,Z1439,Z2623,Z4013⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),Z2922,Z4149⟩,⟨Z926,(R u34 Z1922 34),Z3323,Z926⟩⟩,⟨⟨(R Z190 u66 66),Z1268,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3935⟩,⟨Z486,(R u95 Z1487 95),(R u56 Z2665 56),Z4034⟩,⟨Z724,Z1765,Z2972,Z724⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),Z3505,(R u18 Z981 18)⟩⟩,⟨⟨Z287,(R u82 Z1323 82),(R u48 Z2344 48),Z3961⟩,⟨Z543,Z1535,(R (R Z2747 u119 119) u125 125),Z4060⟩,⟨(R u48 Z784 48),(R u98 Z1826 98),(R Z3016 u114 114),(R u48 Z784 48)⟩,⟨Z1064,Z2064,Z3613,Z1064⟩⟩,⟨⟨Z341,Z1399,Z2525,(R Z3982 u23 23)⟩,⟨Z621,(R u127 (R u95 Z1597 95) 127),Z2788,Z4104⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,Z3177,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3745,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 Z1166 95),(R u98 Z2151 98),Z3774⟩,⟨Z353,Z1407,(R u34 (R u18 Z2557 18) 34),Z3987⟩,⟨Z632,Z1617,(R u56 Z2871 56),Z4112⟩,⟨(R u82 (R u65 Z862 65) 82),Z1893,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1236,(R u48 (R u43 Z2230 43) 48),Z3902⟩,⟨(R u1 Z424 1),Z1453,(R (R Z2642 u119 119) u123 123),(R Z4018 u23 23)⟩,⟨Z664,(R u98 Z1735 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4160⟩,⟨Z950,Z1958,Z3385,Z950⟩⟩,⟨⟨(R u1 Z211 1),Z1282,(R (R (R Z2326 u110 110) u111 111) u125 125),(R Z3943 u23 23)⟩,⟨Z518,Z1503,(R (R Z2696 u114 114) u120 120),Z4042⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),Z1782,Z2990,(R (R (R Z747 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1008 82),(R u56 Z2014 56),Z3546,(R u82 Z1008 82)⟩⟩,⟨⟨Z309,Z1343,(R u48 Z2450 48),Z3966⟩,⟨Z571,Z1542,Z2753,Z4069⟩,⟨(R u48 Z793 48),(R Z1850 u108 108),Z3091,(R u48 Z793 48)⟩,⟨Z1074,(R u43 Z2080 43),Z3639,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1199,(R u43 Z2172 43),Z3817⟩,⟨Z399,Z1427,Z2597,Z3998⟩,⟨Z638,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4128⟩,⟨(R u82 Z902 82),(R Z1901 u97 97),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1247,(R u48 Z2240 48),Z3916⟩,⟨(R u65 Z443 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2647,(R Z4024 u23 23)⟩,⟨Z714,Z1746,(R (R Z2960 u123 123) u125 125),Z4167⟩,⟨Z962,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3489,Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R u48 Z2331 48),Z3949⟩,⟨(R u43 Z525 43),Z1510,Z2707,Z4048⟩,⟨(R u95 Z758 95),Z1799,Z2995,(R u95 Z758 95)⟩,⟨Z1023,(R u56 (R u48 Z2025 48) 56),Z3559,Z1023⟩⟩,⟨⟨Z328,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z3973⟩,⟨(R Z614 u108 108),(R u127 (R u95 Z1583 95) 127),Z2762,Z4076⟩,⟨Z805,Z1866,(R (R (R Z3096 u59 59) u64 64) u188 188),Z805⟩,⟨(R u18 Z1083 18),Z2100,Z3651,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,Z1210,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3848⟩,⟨Z403,Z1436,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4008⟩,⟨Z646,(R Z1658 u128 128),Z2912,Z4141⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z3318,(R u82 Z910 82)⟩⟩,⟨⟨Z176,Z1259,Z2285,Z3923⟩,⟨(R u65 Z450 65),Z1479,Z2655,(R Z4031 u23 23)⟩,⟨(R Z721 u110 110),Z1756,Z2966,(R Z721 u110 110)⟩,⟨(R u18 Z971 18),Z1985,Z3496,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1311 u154 154),(R u48 Z2341 48),Z3958⟩,⟨(R u43 Z531 43),Z1516,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4055⟩,⟨Z780,(R u34 Z1810 34),Z3003,Z780⟩,⟨(R Z1046 u23 23),Z2044,Z3585,(R Z1046 u23 23)⟩⟩,⟨⟨Z333,Z1394,Z2511,Z3979⟩,⟨Z618,(R u127 (R u95 Z1592 95) 127),Z2773,Z4097⟩,⟨Z820,Z1874,(R (R (R Z3120 u108 108) u123 123) u128 128),Z820⟩,⟨(R u82 Z1103 82),(R (R Z2116 u97 97) u107 107),Z3697,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1222,(R u48 (R u43 Z2224 43) 48),Z3868⟩,⟨(R u1 Z417 1),Z1440,Z2624,Z4014⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2932,Z4151⟩,⟨Z937,(R u98 Z1932 98),Z3324,Z937⟩⟩,⟨⟨Z194,Z1271,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3937⟩,⟨Z492,Z1490,Z2671,Z4035⟩,⟨Z725,(R u43 Z1766 43),Z2977,Z725⟩,⟨(R u18 Z983 18),(R (R Z2009 u111 111) u119 119),Z3506,(R u18 Z983 18)⟩⟩,⟨⟨Z288,(R u82 Z1325 82),(R u48 Z2345 48),Z3962⟩,⟨(R Z561 u107 107),Z1536,(R (R Z2748 u119 119) u125 125),Z4062⟩,⟨Z785,(R u98 Z1828 98),(R Z3017 u114 114),Z785⟩,⟨Z1065,(R u43 Z2065 43),Z3632,Z1065⟩⟩,⟨⟨Z342,Z1400,(R (R Z2537 u97 97) u114 114),Z3983⟩,⟨Z622,(R u127 (R u95 Z1598 95) 127),Z2789,Z4106⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,Z3194,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3749,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1178 u119 119),(R u98 Z2152 98),Z3799⟩,⟨Z380,Z1412,(R u34 (R u18 Z2560 18) 34),Z3988⟩,⟨Z633,Z1618,(R u56 Z2872 56),Z4113⟩,⟨(R u82 (R u65 Z864 65) 82),Z1894,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1239,(R u43 Z2231 43),Z3903⟩,⟨(R u65 Z437 65),Z1464,(R Z2644 u123 123),(R Z4019 u23 23)⟩,⟨Z671,(R u98 Z1736 98),Z2946,Z4161⟩,⟨Z952,Z1959,Z3445,Z952⟩⟩,⟨⟨(R u1 Z212 1),Z1288,(R (R Z2327 u110 110) u125 125),Z3944⟩,⟨(R u43 Z519 43),Z1504,(R (R Z2699 u114 114) u120 120),Z4044⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1791,Z2991,(R (R (R Z748 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1009 82),(R u48 Z2016 48),Z3547,(R u82 Z1009 82)⟩⟩,⟨⟨Z315,Z1344,(R u48 Z2453 48),Z3967⟩,⟨Z605,Z1545,(R u56 Z2755 56),Z4071⟩,⟨(R u48 Z796 48),Z1852,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u48 Z796 48)⟩,⟨Z1076,Z2089,Z3641,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u56 Z1200 56),(R u43 Z2174 43),Z3823⟩,⟨Z400,Z1430,Z2598,Z4005⟩,⟨Z640,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4130⟩,⟨(R u82 Z903 82),(R Z1903 u97 97),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,(R u48 Z2242 48),Z3917⟩,⟨(R u65 Z446 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u56 Z2652 56),(R Z4026 u23 23)⟩,⟨Z718,(R u43 Z1751 43),(R (R Z2961 u123 123) u125 125),Z718⟩,⟨Z963,(R (R (R Z1982 u47 47) u55 55) u167 167),Z3491,Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),(R u48 Z2332 48),Z3951⟩,⟨(R u43 Z528 43),Z1512,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4049⟩,⟨(R u95 Z764 95),(R u34 Z1800 34),Z2997,(R u95 Z764 95)⟩,⟨Z1032,(R u56 (R u48 Z2028 48) 56),Z3560,Z1032⟩⟩,⟨⟨Z330,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z3975⟩,⟨(R Z615 u108 108),(R u127 (R u95 Z1586 95) 127),(R u56 Z2767 56),Z4077⟩,⟨Z814,Z1867,Z3112,Z814⟩,⟨(R u18 Z1087 18),Z2109,Z3661,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3849⟩,⟨Z404,Z1437,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4011⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2920,Z4143⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1911 34),Z3319,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z184,Z1260,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3924⟩,⟨(R u65 Z452 65),(R u95 Z1484 95),Z2656,(R Z4032 u23 23)⟩,⟨(R Z722 u110 110),(R u43 Z1763 43),Z2968,(R Z722 u110 110)⟩,⟨(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3498,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1316 82),(R u48 Z2342 48),Z3959⟩,⟨(R u43 Z532 43),Z1521,Z2732,Z4057⟩,⟨(R u48 Z781 48),(R u34 Z1811 34),Z3004,(R u48 Z781 48)⟩,⟨Z1053,(R (R Z2058 u112 112) u120 120),Z3601,Z1053⟩⟩,⟨⟨Z335,Z1395,Z2512,Z3980⟩,⟨Z619,(R u127 (R u95 Z1594 95) 127),Z2778,Z4099⟩,⟨(R Z827 u112 112),Z1875,(R (R Z3121 u108 108) u123 123),(R Z827 u112 112)⟩,⟨(R u82 Z1107 82),Z2117,Z3703,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1225,(R u43 Z2226 43),Z3897⟩,⟨(R u1 Z420 1),Z1442,Z2630,Z4015⟩,⟨Z657,(R u34 Z1719 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4153⟩,⟨(R Z938 u23 23),(R u98 Z1937 98),Z3325,(R Z938 u23 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2320,Z3938⟩,⟨Z497,Z1500,Z2681,Z4036⟩,⟨Z726,Z1769,Z2978,Z726⟩,⟨(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3517,(R u18 Z985 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),Z2354,(R Z3963 u23 23)⟩,⟨(R Z563 u107 107),Z1538,(R Z2749 u119 119),Z4063⟩,⟨(R u48 Z786 48),(R u98 Z1829 98),Z3071,(R u48 Z786 48)⟩,⟨Z1069,(R u43 Z2067 43),Z3633,Z1069⟩⟩,⟨⟨Z344,Z1401,(R (R Z2538 u97 97) u114 114),Z3984⟩,⟨Z628,(R u127 (R u95 Z1599 95) 127),Z2799,Z4108⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z3196,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R u34 Z2128 34),Z3756,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1182,(R u98 Z2163 98),Z3800⟩,⟨Z383,Z1413,(R u34 (R u18 Z2561 18) 34),Z3993⟩,⟨Z634,Z1620,(R u56 Z2875 56),Z4125⟩,⟨(R u82 (R u65 Z866 65) 82),Z1898,(R (R (R Z3224 u110 110) u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1241,(R u43 Z2233 43),Z3913⟩,⟨(R u65 Z440 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),(R Z4020 u23 23)⟩,⟨Z674,(R u98 Z1739 98),Z2947,Z4165⟩,⟨Z953,Z1965,Z3446,Z953⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3945⟩,⟨(R u43 Z522 43),Z1507,Z2700,Z4045⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),(R (R Z1794 u97 97) u107 107),Z2992,(R (R (R Z749 u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1011 82),(R u56 (R u48 Z2019 48) 56),Z3551,(R u82 Z1011 82)⟩⟩,⟨⟨Z318,(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),Z3969⟩,⟨Z612,Z1546,(R u56 Z2756 56),Z4073⟩,⟨(R u48 Z797 48),Z1854,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u48 Z797 48)⟩,⟨(R u18 Z1077 18),Z2096,Z3642,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1202 56),(R u43 Z2179 43),Z3842⟩,⟨Z401,Z1432,Z2604,Z4006⟩,⟨Z643,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4131⟩,⟨(R u82 Z906 82),Z1905,(R (R Z3229 u110 110) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1251,Z2276,Z3919⟩,⟨(R u65 Z447 65),(R u95 Z1474 95),(R u56 Z2653 56),(R Z4028 u23 23)⟩,⟨(R Z719 u110 110),Z1752,(R (R Z2964 u123 123) u125 125),(R Z719 u110 110)⟩,⟨Z964,(R (R (R Z1983 u47 47) u55 55) u167 167),Z3493,Z964⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),(R u48 Z2333 48),Z3953⟩,⟨Z529,Z1513,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4050⟩,⟨(R Z772 u111 111),(R u34 Z1801 34),Z2998,(R Z772 u111 111)⟩,⟨Z1043,(R u56 (R u48 Z2031 48) 56),Z3561,Z1043⟩⟩,⟨⟨Z331,(R u95 Z1368 95),Z2488,Z3976⟩,⟨(R Z616 u108 108),(R u127 (R u95 Z1588 95) 127),(R u56 Z2768 56),Z4078⟩,⟨Z815,Z1868,(R (R (R Z3118 u108 108) u123 123) u128 128),Z815⟩,⟨(R u18 Z1089 18),(R (R Z2112 u97 97) u107 107),Z3665,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3854⟩,⟨Z405,Z1438,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4012⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),Z2921,Z4147⟩,⟨Z917,(R u34 Z1916 34),Z3321,Z917⟩⟩,⟨⟨Z185,Z1265,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3925⟩,⟨Z469,(R u95 Z1485 95),(R u56 Z2664 56),(R Z4033 u23 23)⟩,⟨(R Z723 u110 110),(R u43 Z1764 43),Z2969,(R Z723 u110 110)⟩,⟨(R u18 Z974 18),(R Z2006 u111 111),Z3500,(R u18 Z974 18)⟩⟩,⟨⟨Z275,(R u82 Z1319 82),(R u48 Z2343 48),Z3960⟩,⟨Z539,Z1525,Z2736,Z4059⟩,⟨Z783,(R u34 Z1813 34),(R Z3015 u114 114),Z783⟩,⟨Z1059,(R (R Z2063 u112 112) u120 120),Z3602,Z1059⟩⟩,⟨⟨Z336,Z1398,Z2513,(R Z3981 u23 23)⟩,⟨Z620,(R u127 (R u95 Z1595 95) 127),Z2787,Z4101⟩,⟨Z830,Z1877,(R (R (R Z3122 u108 108) u123 123) u128 128),Z830⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3706,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1234 u120 120),(R u48 (R u43 Z2228 43) 48),(R Z3900 u23 23)⟩,⟨(R u1 Z421 1),Z1447,Z2636,Z4016⟩,⟨Z659,(R u34 Z1720 34),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4156⟩,⟨(R Z940 u23 23),(R u98 Z1943 98),Z3327,(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3939⟩,⟨Z498,Z1501,Z2682,Z4038⟩,⟨Z729,Z1778,Z2981,Z729⟩,⟨(R u82 Z998 82),Z2011,Z3521,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R u48 Z2446 48),Z3964⟩,⟨(R Z564 u107 107),Z1540,(R (R Z2750 u119 119) u125 125),Z4064⟩,⟨(R u48 Z787 48),(R u98 Z1837 98),Z3086,(R u48 Z787 48)⟩,⟨Z1070,(R u43 Z2076 43),Z3635,Z1070⟩⟩,⟨⟨Z345,Z1403,(R (R Z2539 u97 97) u114 114),Z3985⟩,⟨Z630,(R u95 Z1600 95),(R (R Z2802 u114 114) u120 120),Z4109⟩,⟨(R u18 (R u1 Z840 1) 18),Z1887,(R (R (R Z3198 u61 61) u64 64) u190 190),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u34 Z2131 34),Z3765,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
