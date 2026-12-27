import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 3825639449) (lf 133606435250403) (lf 128652524994576)) (node (lf 50029725442067) (lf 811075) (lf 860209) (lf 113261912113206)) (node (lf 11745435815) (lf 647245) (lf 3547567) (lf 133055940280416)) (node (lf 96768768688270) (lf 123709622509721) (lf 3473755) (lf 96768768688270))) (node (node (lf 5033517067) (lf 33539064487979) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 121508719763613) (lf 14430052551) (lf 133605831098546) (lf 12483076154)) (node (lf 12416589993) (lf 63228026183699) (lf 3309867) (lf 133056611369066)) (node (lf 1466419) (lf 120960977617098) (lf 3457383) (lf 1466419))) (node (node (lf 13892968591) (lf 4094124085) (lf 1049465172316979368) (lf 126454307012636)) (node (lf 53328528777241) (lf 99739700883462732043010058) (lf 16712016057) (lf 16912449603)) (node (lf 129204361732267) (lf 16443416787) (lf 3359035) (lf 129204361732267)) (node (lf 3825639475) (lf 123709890977949) (lf 3506547) (lf 3825639475))) (node (node (lf 47832446984211) (lf 516151) (lf 1062978719843958954) (lf 100067235512366)) (node (lf 417827) (lf 14832738445) (lf 2072801) (lf 128657222615126)) (node (lf 12685025453) (lf 119311441649815) (lf 3342661) (lf 12685025453)) (node (lf 11437260579666835947558) (lf 6376054863) (lf 3441023) (lf 11437260579666835947558)))) (node (node (node (lf 1368207) (lf 136901614297269) (lf 1876069) (lf 85772107743256)) (node (lf 10404224881745549475850) (lf 1876169) (lf 64329148424243) (lf 12214640694)) (node (lf 15503532199) (lf 6510206993) (lf 3244315) (lf 15436914790)) (node (lf 3288719405) (lf 136903762026649) (lf 3375457) (lf 3288719405))) (node (node (lf 1171471) (lf 11584834534455804051482) (lf 127008828350631) (lf 138548666662936)) (node (lf 10805797015) (lf 15503843527) (lf 13724904574675183108148) (lf 133053390143546)) (node (lf 15637749897) (lf 133605361377491) (lf 3440943) (lf 138554706460786)) (node (lf 63225878470707) (lf 120410617757850) (lf 3359083) (lf 63225878470707))) (node (node (lf 792713258540826760) (lf 68723570860085) (lf 58830516477995) (lf 138548935098396)) (node (lf 53328528744465) (lf 129207314800843) (lf 2072701) (lf 13825253454)) (node (lf 128654538801323) (lf 14832803989) (lf 3506491) (lf 128654538801323)) (node (lf 7852236853) (lf 121510733389981) (lf 3342709) (lf 7852236853))) (node (node (lf 12282175639) (lf 4094107697) (lf 7315742765) (lf 117659421818926)) (node (lf 1417385) (lf 52232104534087) (lf 3187075) (lf 123159932829786)) (node (lf 1433647) (lf 118211594469526) (lf 3293515) (lf 1433647)) (node (lf 101717107957927) (lf 6510321697) (lf 83572547584016) (lf 101717107957927)))) (node (node (node (lf 1630375) (lf 136901614280857) (lf 958565) (lf 102264782405656)) (node (lf 120409073885339) (lf 125358554317000) (lf 1666395090623021106) (lf 133053121708086)) (node (lf 15503646887) (lf 794641) (lf 3195173) (lf 2031717)) (node (lf 3288719377) (lf 1794139) (lf 3514795) (lf 3288719377))) (node (node (lf 1187983) (lf 103916399648923) (lf 127558852591782) (lf 102265050841116)) (node (lf 87971266216078) (lf 14564270279) (lf 139104664576213) (lf 14362001475)) (node (lf 58827831877675) (lf 1744981) (lf 3162419) (lf 58827831877675)) (node (lf 92487031319405306755432466) (lf 53332555816989) (lf 3244397) (lf 92487031319405306755432466))) (node (node (lf 5570256915) (lf 8389107741) (lf 1630361895557480490) (lf 14362001443)) (node (lf 10805813393) (lf 1679437) (lf 1711436585663037500) (lf 133054732320846)) (node (lf 3288703019) (lf 47834326425623) (lf 3408193) (lf 3288703019)) (node (lf 12685090997) (lf 9298167940976811344076) (lf 3219847) (lf 12685090997))) (node (node (lf 14429905047) (lf 1441185969646010416) (lf 110016824868412175078228012) (lf 15369355310)) (node (lf 1876141) (lf 12322848423038629232654) (lf 3285391) (lf 128657491050586)) (node (lf 11142112670088899674126) (lf 53332287348761) (lf 3408215) (lf 11142112670088899674126)) (node (lf 101167352135830) (lf 15101304993) (lf 102264245534736) (lf 101167352135830)))) (node (node (node (lf 2885804043) (lf 1116994424628740248) (lf 2007269) (lf 119856968712216)) (node (lf 51131384602653) (lf 12027736546106405347394) (lf 133605898215603) (lf 113262180548666)) (node (lf 7046897705) (lf 63228026200147) (lf 3326245) (lf 128658296356966)) (node (lf 401425) (lf 12765570287405265141786) (lf 3342691) (lf 401425))) (node (node (lf 13892722831) (lf 103366643761306) (lf 7047274537) (lf 119857237147676)) (node (lf 10335993998) (lf 1663051) (lf 16712114409) (lf 15435874371)) (node (lf 90067113590792198824411146) (lf 7852466261) (lf 3424567) (lf 90067113590792198824411146)) (node (lf 133603213631667) (lf 68725987057693) (lf 3482023) (lf 133603213631667))) (node (node (lf 116560313385109) (lf 139100906021037) (lf 129207851638955) (lf 15704342563)) (node (lf 15100813457) (lf 14832738507) (lf 1139544861982818492) (lf 123159664394326)) (node (lf 11879686315) (lf 12617996333166656798742) (lf 3547567) (lf 11879686315)) (node (lf 1499191) (lf 6510338135) (lf 3539325) (lf 1499191))) (node (node (lf 7969714099905612644488) (lf 1441184869865881632) (lf 1135037413527748780) (lf 16644423726)) (node (lf 30239724216359) (lf 13893189774) (lf 3416479) (lf 15033213024)) (node (lf 97318524510351) (lf 136903762043093) (lf 3178841) (lf 97318524510351)) (node (lf 1515577) (lf 63229100089443) (lf 119856431841296) (lf 1515577))))) (node (node (node (node (lf 1237129) (lf 3825541145) (lf 128658297356515) (lf 133050571571216)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 202317388120112) (lf 117659958689846)) (node (lf 127005338443943) (lf 6510207049) (lf 3383707) (lf 16644833376)) (node (lf 96768768655502) (lf 136903762043081) (lf 3490139) (lf 96768768655502))) (node (node (lf 15944059559947) (lf 33539064422427) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 6936696433977169445004) (lf 15503794375) (lf 2007157) (lf 15369453626)) (node (lf 11879653513) (lf 120410953392339) (lf 3326251) (lf 16644915306)) (node (lf 32439284441139) (lf 120960977617050) (lf 3539303) (lf 32439284441139))) (node (node (lf 13892968591) (lf 4094124077) (lf 1117020815994978472) (lf 128653330300956)) (node (lf 2214830097) (lf 120410416455883) (lf 16711884985) (lf 117661569302606)) (node (lf 129205167038635) (lf 14832836821) (lf 3391803) (lf 129205167038635)) (node (lf 7852171315) (lf 139103053766869) (lf 3539315) (lf 7852171315))) (node (node (lf 1253527) (lf 516143) (lf 129207784521898) (lf 102266258800686)) (node (lf 811043) (lf 15906480269) (lf 2040033) (lf 133055269191766)) (node (lf 15906250925) (lf 118761685926086) (lf 3293511) (lf 15906250925)) (node (lf 11437260579666835947542) (lf 1843297) (lf 3473791) (lf 11437260579666835947542)))) (node (node (node (lf 1630351) (lf 101717107875993) (lf 827491) (lf 10200834072)) (node (lf 10404368996933625331722) (lf 1745101) (lf 1666395641519816786) (lf 15369420854)) (node (lf 12282355879) (lf 647185) (lf 3277083) (lf 15704342629)) (node (lf 3288719401) (lf 136903761928345) (lf 3408225) (lf 3288719401))) (node (node (lf 43433863553039) (lf 11584834534455803985946) (lf 127558852821190) (lf 10469269532)) (node (lf 10805797007) (lf 15503909063) (lf 13724936101521842143284) (lf 16644522042)) (node (lf 1400875) (lf 119861130461395) (lf 3457327) (lf 16913465468)) (node (lf 63225610002451) (lf 1810525) (lf 3391851) (lf 63225610002451))) (node (node (lf 792721505079378056) (lf 68723570860061) (lf 1630362445917470794) (lf 11677319203)) (node (lf 6509830169) (lf 119860593524939) (lf 68727329366077) (lf 15369617486)) (node (lf 128655344107691) (lf 1761367) (lf 3522875) (lf 128655344107691)) (node (lf 12416622771) (lf 139103053766813) (lf 3252619) (lf 12416622771))) (node (node (lf 118209782161559) (lf 4094107681) (lf 68726792478765) (lf 119858445107246)) (node (lf 1482921) (lf 43435743043599) (lf 3195139) (lf 14630559834)) (node (lf 26941189349415) (lf 1777753) (lf 3457359) (lf 26941189349415)) (node (lf 101717107957911) (lf 6510288929) (lf 85771570872336) (lf 101717107957911)))) (node (node (node (lf 891803995751956616) (lf 136901614182553) (lf 1876195) (lf 10201096216)) (node (lf 14698373275) (lf 1630279) (lf 134706483716307) (lf 16644489270)) (node (lf 3288670247) (lf 1728595) (lf 3227941) (lf 2031845)) (node (lf 401453) (lf 12765570287955625001034) (lf 3539297) (lf 401453))) (node (node (lf 11745239183) (lf 102816351084699) (lf 127008761233574) (lf 10469531676)) (node (lf 10738679958) (lf 15638012103) (lf 139104664576181) (lf 14630469699)) (node (lf 32438747488267) (lf 5973385299) (lf 3277107) (lf 32438747488267)) (node (lf 102816619602099) (lf 68725718605853) (lf 3285391) (lf 102816619602099))) (node (node (lf 15944596496403) (lf 103916399665309) (lf 130307900334283) (lf 15033172003)) (node (lf 15100813469) (lf 630859) (lf 1711436585662906428) (lf 16644685902)) (node (lf 4094009387) (lf 52232641372183) (lf 3473729) (lf 4094009387)) (node (lf 12416622741) (lf 9298167940976811344028) (lf 3375485) (lf 12416622741))) (node (node (lf 14429905047) (lf 1441185969646010400) (lf 139104127639757) (lf 126455514972206)) (node (lf 1876149) (lf 13893189830) (lf 3293443) (lf 133055537627226)) (node (lf 11142112670088899641358) (lf 53332287332377) (lf 3424599) (lf 11142112670088899641358)) (node (lf 828762948696850582) (lf 15101272225) (lf 9664225296) (lf 828762948696850582)))) (node (node (node (lf 5033287691) (lf 1116994424628641944) (lf 1892455) (lf 123155503644696)) (node (lf 85837127663781805736280084) (lf 118211393167559) (lf 134156727894226) (lf 117660227125306)) (node (lf 11879653543) (lf 63228026216531) (lf 3162407) (lf 133056342933606)) (node (lf 97318524526737) (lf 121510733439131) (lf 3359079) (lf 97318524526737))) (node (node (lf 113811198713999) (lf 846779546229620890) (lf 13282128667113555558440) (lf 123155772080156)) (node (lf 1318945) (lf 50033081294923) (lf 16712114361) (lf 15704342595)) (node (lf 90068884478223274941366282) (lf 7852499029) (lf 3473719) (lf 90068884478223274941366282)) (node (lf 102266796671155) (lf 123709890978005) (lf 3359091) (lf 102266796671155))) (node (node (lf 1237015) (lf 139100906021021) (lf 129758144512202) (lf 16241279011)) (node (lf 1008894837687255184) (lf 15906480331) (lf 778303) (lf 14362124374)) (node (lf 12684992683) (lf 12617996332616565440534) (lf 3178821) (lf 12684992683)) (node (lf 31339772796967) (lf 6510338127) (lf 3359103) (lf 31339772796967))) (node (node (lf 7969822190145161576584) (lf 581699) (lf 893033) (lf 138550143057966)) (node (lf 56628540203047) (lf 13893157006) (lf 3449251) (lf 15369764960)) (node (lf 96218744414351) (lf 119311441764505) (lf 3359067) (lf 96218744414351)) (node (lf 3825655861) (lf 106993846205060452603936802) (lf 123154966773776) (lf 3825655861))))) (node (node (node (node (lf 1630345) (lf 11511025036863824265240) (lf 133056343867619) (lf 16644177936)) (node (lf 50031738707987) (lf 1679561) (lf 1990771) (lf 119858981978166)) (node (lf 12282306727) (lf 647241) (lf 3162383) (lf 138553498501216)) (node (lf 96218677297294) (lf 119311441666201) (lf 3539291) (lf 96218677297294))) (node (node (lf 24740957921293) (lf 32439015923739) (lf 1612345298024710182) (lf 133051108442136)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 68727329415253) (lf 126456320278586)) (node (lf 15637815465) (lf 133605092925651) (lf 3359023) (lf 138554169589866)) (node (lf 63225610018867) (lf 120960977551514) (lf 3309929) (lf 63225610018867))) (node (node (lf 1187857) (lf 4094124061) (lf 1925227) (lf 133051376877596)) (node (lf 6509830173) (lf 129206509478091) (lf 136904835801273) (lf 119860592590926)) (node (lf 129205167055019) (lf 16443449557) (lf 3440955) (lf 129205167055019)) (node (lf 4094107701) (lf 121510733455517) (lf 3277173) (lf 4094107701))) (node (node (lf 12282175639) (lf 4228341815) (lf 1941613) (lf 11677491246)) (node (lf 434217) (lf 1695823) (lf 16913465568) (lf 16644751446)) (node (lf 15906349229) (lf 118761685926038) (lf 3162443) (lf 15906349229)) (node (lf 11437260579666835849238) (lf 6510321753) (lf 3506559) (lf 11437260579666835849238)))) (node (node (node (lf 1368215) (lf 136901614297257) (lf 860261) (lf 95667712540696)) (node (lf 12550643867) (lf 1876173) (lf 1666395641519816754) (lf 126456051843126)) (node (lf 127005875364007) (lf 794701) (lf 3522845) (lf 15705350250)) (node (lf 3288719377) (lf 9150593986187843240136) (lf 3440993) (lf 3288719377))) (node (node (lf 43433863536651) (lf 11584834533905444192282) (lf 127558852821158) (lf 95667980976156)) (node (lf 10805764239) (lf 729161) (lf 136905641320661) (lf 138550948364346)) (node (lf 32438747504683) (lf 133055269994707) (lf 3506479) (lf 32438747504683)) (node (lf 92484965266054652776169490) (lf 53332555817037) (lf 3441003) (lf 92484965266054652776169490))) (node (node (lf 3422740499) (lf 8389107765) (lf 1630362445917470762) (lf 12482723875)) (node (lf 6509830161) (lf 128656686547147) (lf 68726792364093) (lf 126457662455886)) (node (lf 128655344124075) (lf 48934106587207) (lf 3350935) (lf 128655344124075)) (node (lf 12685058227) (lf 123709890928797) (lf 3449251) (lf 12685058227))) (node (node (lf 1499287) (lf 4094042145) (lf 8389501005) (lf 123156980039726)) (node (lf 1876137) (lf 52232104534031) (lf 3227907) (lf 15369715802)) (node (lf 25841409253391) (lf 53332287348821) (lf 3490127) (lf 25841409253391)) (node (lf 828762948696850582) (lf 12986944728738600517664) (lf 95667175669776) (lf 828762948696850582)))) (node (node (node (lf 10268844169) (lf 833265998702641304) (lf 1908965) (lf 113259898847256)) (node (lf 119859250954395) (lf 47834058006599) (lf 134706483716275) (lf 138550679928886)) (node (lf 3825606697) (lf 50033618231379) (lf 3260709) (lf 16912449637)) (node (lf 3288670225) (lf 12765570287955625000986) (lf 3162467) (lf 3288670225))) (node (node (lf 13892722831) (lf 103366643826858) (lf 1908841) (lf 113260167282716)) (node (lf 10738679950) (lf 15638143177) (lf 9150688575524852891828) (lf 15033172035)) (node (lf 58827831894059) (lf 6241820755) (lf 3359031) (lf 58827831894059)) (node (lf 133602945179827) (lf 68725987057749) (lf 3375473) (lf 133602945179827))) (node (node (lf 29139004497941) (lf 139100906021045) (lf 130307900334251) (lf 1876003)) (node (lf 10805780625) (lf 7315497035) (lf 1711436585126035516) (lf 138552290541646)) (node (lf 7315267629) (lf 12617996333166656897094) (lf 3506497) (lf 7315267629)) (node (lf 16443187381) (lf 9298167940976811278492) (lf 3391869) (lf 16443187381))) (node (node (lf 48929945346069) (lf 1441185969645944864) (lf 139104127639725) (lf 128654538260526)) (node (lf 125356406571176) (lf 113813011087502) (lf 3326211) (lf 16644784218)) (node (lf 11142112669538808283150) (lf 12691792317210304249880) (lf 3490135) (lf 11142112669538808283150)) (node (lf 101167352037526) (lf 123709823844512) (lf 113259361976336) (lf 101167352037526)))) (node (node (node (lf 2885902347) (lf 1116994424494424216) (lf 57731273482279) (lf 10201374744)) (node (lf 85837127663781805736280076) (lf 13893181639) (lf 134156727894194) (lf 119859250413626)) (node (lf 12416524455) (lf 50033618214931) (lf 3162411) (lf 16644882534)) (node (lf 97318524493969) (lf 121510733373595) (lf 3408231) (lf 97318524493969))) (node (node (lf 1433743) (lf 102816283967642) (lf 136904835915977) (lf 10469810204)) (node (lf 18143888220177) (lf 58829979639883) (lf 136905641107641) (lf 16241279043)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3522871) (lf 90068884532266470469812234)) (node (lf 133053122248883) (lf 123709890977997) (lf 3391859) (lf 133053122248883))) (node (node (lf 47830433718291) (lf 1135011022027194524) (lf 129758144512170) (lf 2031651)) (node (lf 319523) (lf 13758980237) (lf 25636356158) (lf 15369683030)) (node (lf 11611234445) (lf 119311441748167) (lf 3260741) (lf 11611234445)) (node (lf 31339772698647) (lf 6376087639) (lf 3383707) (lf 31339772698647))) (node (node (lf 7969822190145161560200) (lf 614467) (lf 7315726385) (lf 102266795671606)) (node (lf 10847144907794660253730) (lf 113813011087502) (lf 3482023) (lf 126458870415456)) (node (lf 792729753094504590) (lf 123709622509769) (lf 3391835) (lf 792729753094504590)) (node (lf 3825655849) (lf 106994141352965631956762658) (lf 15369109520) (lf 3825655849))))) (node (node (node (node (lf 1237135) (lf 101717107974297) (lf 133056612303075) (lf 138548129792016)) (node (lf 50031738707979) (lf 1745097) (lf 64329148555315) (lf 123157516910646)) (node (lf 127005875314855) (lf 794703) (lf 3211535) (lf 15435874405)) (node (lf 1450033) (lf 136903762043033) (lf 3318163) (lf 1450033))) (node (node (lf 112161729937549) (lf 11584834534455804051498) (lf 128108608643271) (lf 16644243480)) (node (lf 8117414155484147122316) (lf 14430101703) (lf 68727329415221) (lf 128655343566906)) (node (lf 15637881001) (lf 133605361361107) (lf 3408175) (lf 16644980850)) (node (lf 32439284424723) (lf 990912328639266970) (lf 3342697) (lf 32439284424723))) (node (node (lf 97317584773257) (lf 8389107771) (lf 59930565173323) (lf 16644276252)) (node (lf 2214797329) (lf 129207314784459) (lf 1121530463204868280) (lf 123159127523406)) (node (lf 102266259734699) (lf 16443482325) (lf 3473723) (lf 102266259734699)) (node (lf 7852204085) (lf 139103053766861) (lf 3309941) (lf 7852204085))) (node (node (lf 14429659287) (lf 4228309039) (lf 8389501035) (lf 113261375242286)) (node (lf 10773348927599370633250) (lf 5302214671) (lf 3162371) (lf 138552827412566)) (node (lf 15906218125) (lf 118761685827734) (lf 3244363) (lf 15906218125)) (node (lf 11437260579116744491030) (lf 53332555800609) (lf 3539327) (lf 11437260579116744491030)))) (node (node (node (lf 1630359) (lf 136901614297241) (lf 893029) (lf 100065759117336)) (node (lf 14698127515) (lf 1876181) (lf 1666395641519685682) (lf 128655075131446)) (node (lf 15503581351) (lf 794697) (lf 3178789) (lf 16241279077)) (node (lf 401455) (lf 9150593986187708924056) (lf 3490145) (lf 401455))) (node (node (lf 1216014781417381898) (lf 103916399648939) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 10403111055) (lf 860233) (lf 136905641320629) (lf 13825065027)) (node (lf 58827026571307) (lf 133055538430163) (lf 3522863) (lf 58827026571307)) (node (lf 92487031301390908245950482) (lf 68725987057755) (lf 3457387) (lf 92487031301390908245950482))) (node (node (lf 3422773267) (lf 8389107757) (lf 1630362445917274154) (lf 13825064995)) (node (lf 10805813401) (lf 128657491853515) (lf 1711436585663037532) (lf 128656685744206)) (node (lf 1417261) (lf 52232641470487) (lf 3375425) (lf 1417261)) (node (lf 16443154611) (lf 123709890863261) (lf 3187075) (lf 16443154611))) (node (node (lf 1761431) (lf 3825606689) (lf 8389500973) (lf 11677769774)) (node (lf 1482925) (lf 52232104501263) (lf 3260675) (lf 126458467762266)) (node (lf 11142112670088899674150) (lf 53332287348809) (lf 3359063) (lf 11142112670088899674150)) (node (lf 101167352135846) (lf 15101305049) (lf 100065222246416) (lf 101167352135846)))) (node (node (node (lf 1812062219) (lf 1116994424628740264) (lf 1941733) (lf 117657945423896)) (node (lf 1286173) (lf 56630687948871) (lf 134706483585203) (lf 12482797626)) (node (lf 7046832169) (lf 63227757764691) (lf 3309861) (lf 16913309820)) (node (lf 401449) (lf 12765570287955624935450) (lf 3309923) (lf 401449))) (node (node (lf 11745239183) (lf 103366643826842) (lf 7047274569) (lf 117658213859356)) (node (lf 10738647182) (lf 15638012041) (lf 9298276040562678857908) (lf 1876035)) (node (lf 58827026554891) (lf 7852433491) (lf 3408183) (lf 58827026554891)) (node (lf 133603213615283) (lf 68725987057741) (lf 3457393) (lf 133603213615283))) (node (node (lf 99516339658901) (lf 103916399599773) (lf 130307900137643) (lf 15435874339)) (node (lf 15100813465) (lf 761933) (lf 16980549821) (lf 119861129461846)) (node (lf 7315365933) (lf 12617996333166656897046) (lf 3522881) (lf 7315365933)) (node (lf 9002857885867424759956) (lf 6510338139) (lf 3416479) (lf 9002857885867424759956))) (node (node (lf 119309428072601) (lf 1441185969377509408) (lf 130307900154029) (lf 133052584837166)) (node (lf 1368103) (lf 113813011087502) (lf 3350935) (lf 138553095848026)) (node (lf 97318524510375) (lf 123709622509781) (lf 3539287) (lf 97318524510375)) (node (lf 100617260679318) (lf 1859683) (lf 117657408552976) (lf 100617260679318)))) (node (node (node (lf 5033385995) (lf 1531963) (lf 1612345848116297798) (lf 15369175064)) (node (lf 121506572230805) (lf 127008023060679) (lf 134156727763122) (lf 123157785346106)) (node (lf 15637749927) (lf 63227757748243) (lf 3244331) (lf 138553901154406)) (node (lf 97318323159184) (lf 120410684874907) (lf 3424615) (lf 97318323159184))) (node (node (lf 1695887) (lf 1548349) (lf 136904835915945) (lf 15369207836)) (node (lf 2214830105) (lf 50033081278475) (lf 16712016089) (lf 2031683)) (node (lf 102816082665643) (lf 14832804051) (lf 3211577) (lf 102816082665643)) (node (lf 133053390684339) (lf 139103322218715) (lf 3424627) (lf 133053390684339))) (node (node (lf 47832447000599) (lf 516155) (lf 129758144315562) (lf 16912449571)) (node (lf 352291) (lf 15906611405) (lf 2072825) (lf 126458199326806)) (node (lf 15906218155) (lf 119311441748119) (lf 3293509) (lf 15906218155)) (node (lf 30239992635415) (lf 6376087631) (lf 3408255) (lf 30239992635415))) (node (node (lf 1269787) (lf 680003) (lf 892977) (lf 12214362166)) (node (lf 100617059377319) (lf 6510207053) (lf 3514795) (lf 128657893703776)) (node (lf 96768768688294) (lf 136904298930391) (lf 3440987) (lf 96768768688294)) (node (lf 3825655833) (lf 106994141370980030466244642) (lf 126453501706256) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb60cc818f0bd9 0x1c0c397c3070da5 0x166e2ee859a8e63 0x153a399c5cd0a51) (w 0xec17c47358bba 0x155e28085568e6f 0xd9c39cc00705f5 0x1004215473b854e)) (q (w 0x1cfe00383668e7b 0x14921c2c3850521 0x98433047418bba 0x17342c6474384c6) (w 0x1d162f284dc8b1b 0x140c3a3c5db09b9 0x16242ee85da8e93 0x17742a0474b89ba))) (q (q (w 0x157c2c385168a83 0x16823a6c28301ce 0x1d46212874f89fa 0x10cc3a9c00905f5) (w 0x149639a85248eab 0xbca3abc29305e5 0x47c2214759854a 0xbcc00582f88eb7)) (q (w 0x140c12f87468ebb 0x1d7e16282f88e8f 0x16c23b0c03505f5 0x11c623885130b96) (w 0x42c2d8c1450309 0x1d9607d816e8ec7 0x7c23b3c3110c09 0x42c0fa47698372)))) (q (q (q (w 0x1db60c782768ed7 0x1dbe12f82610cf9 0x1dc61eb83d90dad 0x1dc436c83dd0dd1) (w 0x1dce09a81708ee3 0x1dd6131825f0cc5 0x2da3bbc10f0861 0x173c298477981b2)) (q (w 0x39c0d7850f0a63 0x1dee03880b8835f 0x12da3bec24704e1 0x72c0dd41d583aa) (w 0x1e062a0854e8eff 0x162a3c1c10d0859 0x2da3c2c5d50bae 0x10c05a478780ce))) (q (q (w 0x1e2e12f82748f13 0x15542c7c5910b1d 0x15ae2dc856a8f1b 0x14e22b6c5910ad9) (w 0x175c2a8478f89f6 0x17742bd47918baa 0x15223cac5890f27 0x175c2a144ff89fe)) (q (w 0x13fe27f85828a93 0x146414184f70ac1 0x1e662f084dc8f2f 0x14aa1c2c37b0709) (w 0x154c0b9879b89fa 0xf6c1f086d88f3b 0x19a41ec866c8f3f 0x1a0c1ee86848f43))))) (q (q (q (q (w 0x14d62ee85348f47 0x1e9e0f287a58a9e 0x15ba3d4c5cd0ae5 0x16e42f1456f8bba) (w 0x5cc295c4dd0a56 0x14be280852e8f57 0xa423d6c10d03ed 0x175c2ea47af878e)) (q (w 0x1ece27086948f63 0x14ca3dac0430301 0x6c628a81b109e2 0xa0a278c6dd01e9) (w 0x1c5c07a45338ab6 0x39c27b85188f6f 0x146620c849c89ef 0x1e3413a47b98826))) (q (q (w 0x1ef604980b88f77 0x1efe34f83d90d35 0x2e23e0c14508bd 0x11c407347c38086) (w 0x14de2a4853688e3 0x15f23e2c40108b9 0xe542b887c78bae 0x1f2e15282fa8f93)) (q (w 0x14e23e6c29b05f5 0x4340c245398e66 0x1c6c18d86ee8e67 0x91c12286488f9f) (w 0x9d439a85da8fa3 0x1f4e128873589ba 0x1f5635282450c81 0x1f5e31682510cf5)))) (q (q (q (w 0x190e32182510e49 0x126a3ecc3f90dfd 0x17923edc4130832 0x13f42db45e58b22) (w 0x1c141d986e88b6f 0x17742d447dd8c76 0x1f7e15482fa8b53 0x86610d80eb0431)) (q (w 0x9da10dc18d04ed 0x1e7626d818d0f3a 0xae43f0c3130751 0x16fe2e685be8fc7) (w 0xbea2ddc5dd0b75 0x10417d47e5854e 0x2ca3f4c2a70fcf 0x85a3f5c067019e))) (q (q (w 0x4a10bc0e901de 0x3ec3ce47ed854e 0x1fc600782fa8fdf 0x1fce0e581d1046d) (w 0x9cc3fac7810451 0x1b1c1ef86e88fef 0x1fee2e784e68ff3 0x1ff607380010a1e)) (q (w 0x17c23ffc12f026e 0x16f2400c6990072 0x175c2ce48038bae 0x16f624884250b7a) (w 0x9d21a7c34f06a6 0x21a9c1710a4a 0xbea273c4e909ce 0x1fc405c44e98022)))))) (q (q (q (q (q (w 0x201e29b81e6900b 0x52a404c79b02dd 0x175c293480b82b2 0x13a40c2480d8a86) (w 0x20460ff8626901f 0x9cc409c7810455 0x1aac09a8678902b 0x1c041ed86d0902f)) (q (w 0x1a1c1ed86809033 0x1c0c1ed86d29037 0x1b541ed8704903b 0x208604983a2903f) (w 0x1fe41eb83db0d89 0x136c0d4822c8ff3 0x209607d81749047 0x185a280c5010a95))) (q (q (w 0x3ec212454b83fe 0x10162098404904f 0x14ea414c03f016d 0xb2417e44fd89fa) (w 0x20ae16482f88a77 0x20b636383d90d85 0x20be3cf87710592 0x612418c3110be9)) (q (w 0x9143fb48338256 0x5140c047f789b6 0x46c09187ec906b 0x14de29b81e08247) (w 0x5c241bc1a90fed 0x2ac17c48398052 0x20f60d484909077 0xf0e1d083c30f5d)))) (q (q (q (w 0x20923d7c79f1059 0x1e940f1482589b6 0x16ba41fc273105b 0x11442a388418b72) (w 0x5840c048439046 0x13f42d0484582b6 0x13f626d842503c2 0x16aa2d0c1a90451)) (q (w 0x140411348478bae 0x1a641ed869e9093 0x213601f87f89097 0x1b32427c0fb03c1) (w 0x1592428c6fd07b6 0xa0c160855b0b9e 0x214e02f861a8acb 0x2e242ac46709a9))) (q (q (w 0xd9a42bc03f001a 0xba421248598536 0x13ec2d5859f08a2 0x5d4293852909f2) (w 0xba626d83f9026a 0x167a27cc3f3016d 0xfcc05944fb8b9a 0x16ae1de83a48a53)) (q (w 0xe8242dc3bd0521 0x441b443bd877a 0xa4242fc00d10bb 0x10c17c48618686) (w 0x2196008836690c7 0x210a433c0ef033d 0xdf4148484387f2 0xa9c1b4486986ee))))) (q (q (q (q (w 0x21b629c816e90d7 0x216a437c0e90439 0xfc405a485b8776 0x21ce420844e90e3) (w 0x1bb243ac04305f9 0x135243bc6cb07be 0x156a281c5030ba6 0x156e14180010ff6)) (q (w 0x1fee0d181a70ff9 0x21e636983df0de9 0x79a43dc1b903ed 0x21b607d84db10da) (w 0x21f633483dd0cd5 0x100a43fc0d90169 0xf6c37f44038826 0xf6c33648818d9e))) (q (q (w 0x1eec1f648838cce 0xf4c14583d48f77 0xf1c16383a487a7 0xf561a3849a878f) (w 0x1e2a442c3270746 0x221e12287f58fea 0x22260f187a504ed 0x1220d8c1b101cd)) (q (w 0x604396404985c2 0xb641d1488b830e 0x6e4250488d8752 0x10a62148404911f) (w 0x177a448c74b07d9 0x13741c988938f8e 0x225e1eb83af112b 0x226615d82bf0ab5)))) (q (q (q (w 0x12d244dc25104e5 0x8da24bc1cf092e 0x1d0c26e44b58126 0xe4c281857a913b) (w 0x112e233844a8a07 0x227e26f82470d29 0x156e18e83150ab5 0xe4c2d785b90b01)) (q (w 0x1c0a2d7c2bd08a2 0x228638285b989be 0x228e14883230595 0x972452c3af072d) (w 0x1e541f648a789c2 0x11cc22d48a9872a 0x22b606a80b69157 0x22c603188af8072))) (q (q (w 0x39c21c81970905 0xa0c2af85870a2e 0x135419c81c9049e 0x22ce2da85d3099e) (w 0x1f9245ac1b90939 0xf6433488b78072 0x34404680b49173 0x1dd43eb88bb8072)) (q (w 0x9dc13c86670bda 0x120c08c83070622 0x22f62da854f032e 0xfb407383390f2d) (w 0x19bc3258665117a 0x133c187830d0b12 0x17b445c85d30cf6 0x1e5e18386670622))))))) (q (q (q (q (q (q (w 0x1e5c45cc4df0cf1 0x22f604780b48f2f 0x19ec3cb824d09a9 0xc1c33647978ba6) (w 0x230618485ec917f 0x15ce2b9858d07d9 0x15d217bc02905ed 0x13722c6c4dd0bca)) (q (w 0x96c31645e58bbe 0x96e1d783b10cf6 0x230e082820b03e9 0x177a462c3af1121) (w 0x13742eac5d50bae 0xa0a464c4cf118f 0x41407a45618ac2 0x23362e984d09197))) (q (q (w 0x10ac467c0110859 0x3ac22084c691a3 0x1372220c1bb0efe 0x2ec05945e38bc6) (w 0x234e271866c8eff 0x13522bac5910ae9 0x179a2eac4dd0baa 0x8b626e822d0a02)) (q (w 0x23562c985571135 0x14f246bc3070ccd 0x78c2f3853d8ab2 0x3c1b248d989ba) (w 0x12b433c48db86c6 0x237e065889091bb 0x235a470c4e30cf1 0x238433648e38eba)))) (q (q (q (w 0x1e5a473c8e311cb 0x2342ee862d018a 0x59444e82390bb6 0x19c42208479029e) (w 0xebc264828b08ca 0x238c3364441895a 0x237646e849a913b 0x8a2473c8e708a6)) (q (w 0x3c05c48e98496 0x23b6119814691d7 0x23be14882db11c5 0x2396472867111ce) (w 0x239e0f7800d03e1 0x1dd2478c43f11a1 0x110444b88f38372 0xf5c18984df0cf6))) (q (q (w 0xae433c88e5067a 0x114c1a0849d08ae 0x239433882db0522 0x23ba220c66d113a) (w 0x2394220866b064e 0x1106271866d0ce2 0x2da229c30b0bd9 0x110433c48ef8062)) (q (w 0x23d62c385c68883 0x235a47bc12103e9 0x7da47cc2db0eb2 0x11dc07a48fb801e) (w 0x23f61a084af0522 0x23f247fc1070859 0x239433888f191e2 0xcaa47ec4410802))))) (q (q (q (q (w 0x19c447cc29111f2 0x158a480c8e50882 0x72414c84a911ea 0x133c1aa8307061e) (w 0x17742eb85d30ae2 0xe4c281857b0afa 0x19a40af84630572 0xa2c198832508f2)) (q (w 0xe441eb83af1202 0x1214338866f0cca 0x106c472831308ca 0xa6626484410802) (w 0x11dc23188ed0749 0xc9c14882db05be 0x127433585638802 0x110420088fd0532))) (q (q (w 0x19c447284df0cf6 0x23e4220429991a6 0x15c647286710722 0x16cc2ae830d0505) (w 0x133c0e484a90b8a 0x15ec2ee855d8ba6 0x118c15c83930a06 0x11e4334815f06de)) (q (w 0x15c41458331064a 0x19bc33283d7075e 0x10041898465090a 0x137c33d82990882) (w 0xa66469867111ca 0x19ac2b188f10939 0x100447286710532 0x110c46842998882)))) (q (q (q (w 0xaa4215450381d2 0xaa421945718886 0x235c2b881090af7 0x19c422084010532) (w 0x10ac3ad84328ae3 0x150c2eb85e48eb7 0x2392476c22b0a87 0x1d6c15583910656)) (q (w 0xa6422086710802 0x140c270847891e3 0x15c433688f10516 0xa6422086710802) (w 0x3ac22188ce8ae3 0x158c239849d096e 0x15c433583270522 0x239433882990eb6))) (q (q (w 0x7c214cc4410802 0xb143ae4441897a 0x19c414888d7097b 0xef616383bc8ac7) (w 0x107a2b1c56311a5 0x157c14145718eae 0x12840e784b68507 0x158c33c455f8936)) (q (w 0x1d5e270866c8ac7 0x17b4469c06f11dd 0x236a472c0bb019a 0x16442c148f186f2) (w 0x164647987428b07 0xc3420f847b1165 0x1774448836f069a 0x17842e6859f0bb6)))))) (q (q (q (q (q (w 0x22c4165459f89ba 0x33406585ed0c1a 0x227415c83930b3e 0x13742ef85d70afa) (w 0x137c33d83af0b22 0x19bc32586650cda 0x19a41c8887d0516 0xfdc47884e30ce6)) (q (w 0x158c256849f0936 0x8cc11686628afb 0x117c1d4812b00fe 0xb2446b459f8342) (w 0x12b424f85910b3e 0x19b4478866907b2 0xa642be866b09c6 0x1b405945638ac6))) (q (q (w 0x18c414457d81a6 0xfb22e6c0cf0b3f 0xb2c22d45d791aa 0x177600480b68bb7) (w 0x19e22efc5430451 0xb243ae45638ac6 0x21f61a188da8bc3 0xe5244ec07f0729)) (q (w 0xbea449c4dd1126 0x140c0a348b1807e 0xaa416583a30466 0xa2c1a384ad0eb6) (w 0x51a1a3c4a10936 0xd1a256c22f02b6 0x138c2af43478ce2 0x116c338834709c2)))) (q (q (q (w 0xa642b187c50802 0x158c20088dc868f 0xa4416288d68a07 0x19c41a3866d0a06) (w 0xa642b1840108b6 0x140e0ff8276868f 0x12da0eac41903a9 0x105422144b78832)) (q (w 0x11e620b84788887 0x4ea24bc419092d 0x9f4160413b81be 0x4f606f813c8583) (w 0x12aa21dc40d0875 0x104425444ab8822 0x6b607081ac8953 0x3f209cc0df0271))) (q (q (w 0x38c1fe40fd81ba 0xfee07183fa87fb 0x230a1ffc0e307fd 0xf5c452456380d2) (w 0x1df612f877c914b 0x1ffa0d7c0e1035d 0x9f444c47ff81be 0x22ce1eb88c49133)) (q (w 0x22a22adc27f0ab5 0x13cc00048a987ae 0x13d627a800089e7 0x2275c4eb0001) (w 0x13bc00044ed89da 0x13be28780e68003 0x39a287c51101cd 0x145407345118a26))))) (q (q (q (q (w 0x39e28b80e68a27 0x143226ec5e709b9 0x173c2ca450d8ab2 0x14162e785048a2b) (w 0x147228bc5cf0a35 0x1744275451b8b9e 0x143e2e8850e89d7 0x1442276c5cb09d9)) (q (w 0x16cc00045118b96 0x144e2d985128003 0x13ca28ec5870ad1 0x161c14144f38b0e) (w 0x148e2a685228507 0xff227ac54d09e9 0xa041fd43fd8502 0xffe14083fe87f7))) (q (q (w 0xfea1fec40b07f9 0x102c1ff43fb8816 0x101e209840687ff 0xcaa24bc341092d) (w 0x20c474454d8556 0x15a612282728ab3 0x8dc2c3c15b0291 0x1d242a74595847a)) (q (w 0x172e161875c8b67 0x12821eac33f07a9 0x2d21a0c49d0682 0x93c27b45cf80fe) (w 0x179e15c82f88ba3 0x1f2a461c03f0fbd 0x16cc13b48c5807e 0x235e27a859891ab)))) (q (q (q (w 0x2c246ec313093d 0x4c43a648e980b6 0x19d423385d491e3 0x23ce15583688bab) (w 0x9ca190c3211131 0x16cc13948f58aae 0x17642ab827891f3 0x156424483948bb3)) (q (w 0x1224269455989a6 0x23f60af84788913 0x240e22d890188c6 0xe92482c05f06ad) (w 0x35c3c349078592 0x242603780b68f0f 0x2da485c06d016d 0x11b43a6490d8fe2))) (q (q (w 0x1fc1d2446f88de 0xb24481490f8572 0xecc04185589207 0x244600583688ab3) (w 0x2252489c67101e9 0x19c1b24895857a 0x245e0658272922b 0x157a48cc20703e1)) (q (w 0x100422d491b8802 0x1ae0358366923b 0x2d2259c4b30939 0x1cc479491f8062) (w 0x248619488da91e7 0xd8a2d3c4f70b4d 0x1e141f64923853e 0x1e363c683ec8f0b)))))))) (q (q (q (q (q (q (q (w 0xa640af828508f1 0xa66200891d08c6 0xd9a151c2a30865 0x7340de49258556) (w 0xa420dec23d0472 0x153c13b49278542 0x24ae46384d29253 0x91c496c5b30f15)) (q (w 0x24c614b8354925f 0x7ba499c2cd0749 0x23c31649358372 0x24e60fc8272926f) (w 0xf161e483c50521 0x116c23182df11f9 0x144428f813a8793 0x23f603789248a3f))) (q (q (w 0x19a449dc06f0165 0x34448f493d8176 0x6fa4a0c08f127f 0x6fe0fb81f50396) (w 0xa424a1c06d0222 0x51a4a2c38306f2 0x251e22d846308ee 0xa424a4c0731249)) (q (w 0xe821c4c38b0712 0x91c139438b865a 0x2536123878a9297 0x1352455c2c71155) (w 0x146c09c494f88fe 0x16fc245413989de 0x138c45f49518f32 0xc6419048bf8cf2)))) (q (q (q (w 0x254e12387ba8643 0x25561f68795072d 0x2ca498c31b1261 0x1634498495780fe) (w 0x1106220849c8b1b 0x24c60dc81430469 0x256616f82db0741 0x127e25781b7093d)) (q (w 0x31431680910169 0x6e4473495b8176 0x1566125855892bb 0x257e01c80d10169) (w 0xd5c1ca805b12ad 0x258605d85750b06 0x24de06089371279 0x242249ec2a50855))) (q (q (w 0x2ec06485ed0072 0x1d144b088908193 0x258e161875892c3 0x22ca4b2c31b12c1) (w 0x19a2472c36b11ca 0x19dc1b588e512ca 0x18b44a085ec91cb 0x19ac44880c5019a)) (q (w 0xdac26f867b11ca 0x57c0a348e58cda 0x24161b8890482bf 0x239445f873b0ccd) (w 0x225c15c875c91cb 0x137c33d88bf0cce 0xaa417e49418636 0x23944a0866892cb))))) (q (q (q (q (w 0x239633b866d0cd6 0x22fc33382c911c5 0x1e5c01f895a91c7 0x1d24123824f0cc6) (w 0x199c33a85d508ce 0x2394471867b117e 0xd9a3cbc66d09be 0xa943aa48e380de)) (q (w 0x1bc18983688eab 0x239617982b90726 0xbcc161838511c5 0xd2c49b860d0ce2) (w 0x1e5e3cb867891c7 0x24de0c9819709ed 0x179a0d7c1c1035d 0xd1c1898897006a))) (q (q (w 0xd1a2f3c8e50536 0x19ac47183290536 0x1e5c3a285830bce 0xfb445f86670cf6) (w 0x19b43a583110bda 0x11ec149841e8537 0x238e14e82fa8bcf 0x25841898347007e)) (q (w 0x19aa472c8bf0cce 0xa6c33488e50bc2 0x22fc33387970cda 0x239601f80b88537) (w 0x32439d83870c19 0xa0c2e384a88193 0x22fc06486668b8f 0xd5414987608193)))) (q (q (q (w 0x133c0e485c7066e 0x1d243a285d30aea 0x199c332866f0baa 0x19a433a8467117e) (w 0xc3418785ed0192 0xa6c3a583ed0622 0x1e5c242866d0cf6 0x32633c84df0cf2)) (q (w 0x1f7a14dc2c90531 0xc4c44b474b806a 0xaa439e843d068e 0xa6414d82b90cd6) (w 0x1d242ae42998cf6 0xa6433a84670baa 0xdbc24286650cde 0x19ec39d866906da))) (q (q (w 0x22fc333836b0cf2 0x72419c85c68533 0x1354267830d0393 0x724267429b861e) (w 0x1cec33441c989aa 0x3241b588bf0cce 0xb2444b866a868f 0xa4c1a682f30572)) (q (w 0x11ec2cb83ff083e 0x19bc18681c90506 0xdb41b784450cca 0x1d243cc85d309f6) (w 0x22fc3338673090a 0x32433d8299068e 0xa6a14cc66d0f2e 0x19d423387490ba6)))))) (q (q (q (q (q (w 0x1994337867b0532 0x3243cb84850cda 0xbca064c67909be 0xa2c1c6429986ba) (w 0xfc3e6429b850a 0xe8c33883230522 0x18b404783a50586 0x22fc33383ab0772)) (q (w 0x32433d83af0cd6 0x23a41ab43478cda 0x17b42ba803901a2 0x22fc33383110e8a) (w 0xd1c334866b011e 0xeac04783a30626 0xebc1dc862d0cd6 0xf94336867b0192))) (q (q (w 0x10c2064c66d0192 0xcf419743478552 0x10ac15a875a86bb 0x32645c80c8871b) (w 0xd5220fc31b06ad 0x2384064443d8636 0x133e03280b68193 0x158216ec2dd004d)) (q (w 0x20c1ca455d861a 0x1e5e1b886688bab 0x100a3adc4010eb5 0x1f360a28183021e) (w 0x183a45fc06f0171 0xee41f68371115e 0x22be1ec85550b1e 0x22bc34a84df0d25)))) (q (q (q (w 0x1a1c17d82a70d06 0x13bc28d813c915f 0x63c0c1866091d3 0xebc4a94941830e) (w 0x1a541d787ba92a7 0x1a024adc4df113e 0x117c3474961860e 0x5c24b3c46508ce)) (q (w 0xe041b349698256 0x1a0418585ee92d7 0x24b24b6c03f0062 0xc1c343492d848a) (w 0x175e1dc85d692df 0x1eea4b8c1450d1d 0x9441dc8263031e 0x1a024b9c0d10c5e))) (q (q (w 0x14a41b349758616 0x8f2294c0070016 0x340c14977828a 0x25ee200846292f3) (w 0x18ba4bec4e30d25 0x1a143dd83b9117a 0x137c4ad889f0d2a 0xf6406583710d26)) (q (w 0x2a44b6897d0d0e 0x18c307806f0d06 0x1eec1288694913f 0xdc434983b109be) (w 0x1a524adc0bf0d06 0x256c34384e10fa6 0x18bc34287a3017e 0x227c33e808d0126))))) (q (q (q (q (w 0x1e8e031860f00de 0xae415e82fd0d01 0x1ece3d98686913f 0x1eca4adc3b10766) (w 0x2104227830708ce 0x1a044ad83970b02 0x1a14347889f05f6 0x24c09581450c5e)) (q (w 0x1d0c3b78185011a 0x3400787a309b6 0x12a3d1c07f12da 0x2a43d181870006) (w 0x602001c5ef12da 0x22bc340404b8256 0xe7c17e47a3860e 0xbec00889408f67))) (q (q (w 0x1de4343896112da 0x227e2f7896d0006 0xdc434187e512c1 0x1de434380d50c1e) (w 0x17bc4b68003016e 0x119c4b88966915f 0x9444b984d50cc2 0xae434984df0d2a)) (q (w 0x162c3c987b1072e 0x25445783ed0b12 0x18bc03f839112b6 0x17bc3bc868701a2) (w 0x25b400180b70176 0x9143d1878a915f 0x22bc34280930cfa 0x1a1c44f80d10c5e)))) (q (q (q (w 0x2dc05d85ef0ef2 0x1a0a3d1c96d0006 0x1e8c40d83d90fca 0x17bc00187790d0e) (w 0x1e8e188800392da 0x1e8e3d1897d0d0d 0x2e400782fb12c1 0x25d244fc96d0f46)) (q (w 0x1a1c06c85ef05f6 0x2d405c800f113e 0x134a44fc96d0f46 0x22be1268273038e) (w 0x25060c4818b09dd 0x256e12388131299 0x25861e783cd0521 0x259e120820104e5))) (q (q (w 0x6260c4818b01cd 0x25b611c81cd0479 0x126a4b8c3b11151 0x60a1a2c345067a) (w 0x51411c49738066 0xd16200834492eb 0x1f224bfc33d0655 0x61221ec43d0636)) (q (w 0x10b23e4c1831016 0x34c05a480b8206 0xe4a4c1c08d1303 0xb2a3cac3ed0f2a) (w 0x118c4c2c45d05b6 0x262634580f4930f 0x240648e84011201 0xd1446882b50521))))))) (q (q (q (q (q (q (w 0x12bc24e43458802 0x2c1b344af836e 0x5fa4c5c0b7123b 0x130c1b3498d8206) (w 0xe1c30d498f83ea 0x6124c8c1ff0e06 0xd0c1d1499381ee 0x128c26349958522)) (q (w 0x14462888566932f 0x1c122b3c00d06cd 0xe7c42f49998896 0x1bc05c80930f92) (w 0x266e3fc87af058e 0x6140c3812b12b5 0xf0c42f881f0306 0x1a7c03f86fb09b6))) (q (q (w 0x1bc05b80bb0126 0xf0e01e87af0ff2 0x914409c8130f15 0x60c0c281870256) (w 0x221a4cec0bb09b6 0x221e05d84db030e 0xe1c4cfc1ff0c35 0x15143c781e1103a)) (q (w 0x221c0c0812b1046 0x42c1b3881b0352 0x20644ce80f70022 0x1bc05b83c30652) (w 0x24c047869f0c76 0x1fe43d784db00fe 0x7fc41f43c3807a 0xf0c45f483f89b6)))) (q (q (q (w 0xf0e01e87af1336 0x22fa0e6c1cd04b9 0x26863d7899b807a 0x1bc42f899d016d) (w 0x24c047869f0c76 0xa4419189a100fe 0x1fe43d786fb0786 0xe0c38143c3807a)) (q (w 0x1ebc03782a106ce 0x12c41142a18786 0x20fa025c1a9110e 0x8e411e823f0342) (w 0x1a7c04988048787 0x1dc241fc03d0542 0xa8401e883f0fca 0x26863f482a0907f))) (q (q (w 0x9da444c1ff1111 0xd741b347a78f4e 0x21d441787c89347 0x2696037800f001a) (w 0xf4150883f043e 0x12c1a78806934f 0xd3e26d81a907f2 0x128424d81cf0375)) (q (w 0x1b641a78701100f 0xe7c37f840310be 0x1bf434388750592 0x3dc087810b0022) (w 0x1fc047863b133a 0xf44d380b9016e 0xa8641f821f0542 0xa8615089a10ee1))))) (q (q (q (q (w 0xf41a7c9090f5d 0x268618585fa907f 0x6a438083290941 0x73c25049a78342) (w 0x1ff20e7c3290936 0x6ec25049a982a6 0x18524d5c329039e 0x78440e838703fe)) (q (w 0x12c0d485450f1e 0x217c1b383291032 0x136c4ce80f70022 0x24c34c807f107e) (w 0x1bc05c808f0c6a 0x1fe401e83d90d86 0x2222025c2a107b6 0x22344ca488989b6))) (q (q (w 0x18d4085899c932b 0x24c04780ab0d32 0x1fe415083db00fe 0x20fe025881b107e) (w 0x206c41f803d0ef5 0xf641ed86c30096 0x4340fa404b8542 0x12c0218804907f)) (q (w 0x128442186e2935b 0x4ac0a580ef0376 0x1b8a421c6e10d06 0x221c0d081a90942) (w 0xe7c20188430302 0x21d436f82b90592 0x42c008810f0d06 0xf643df8637133a)))) (q (q (q (w 0x2dc047807f0542 0x10c4d68093134a 0xe7c43a48438096 0x269442182a710d6) (w 0x12c02189ad0126 0xf643f486d69087 0xa841eb88430096 0xa860ff87a68097)) (q (w 0x1dc4037884d016d 0x6a446b83fe9087 0x109409a8133009a 0x166c0b781e503c2) (w 0x9dc2a787410a6a 0x1e2a2cdc0fb09b6 0x1a1a426c2450186 0xcf41b348759322))) (q (q (w 0x166a443c2a710d6 0x166e0ff818d018e 0x243246bc03f1215 0x4cc2794991807e) (w 0x1404138822b0312 0x168c0d381a30aae 0x3ec26d842509fa 0x269c29b82288313)) (q (w 0x214407d818907ee 0xd9414982ab10ea 0x1be435a84db06d2 0x1ebc025866d0ca6) (w 0x7dc40d44fd9036 0x8a429bc1a10352 0x213440c854f0a82 0x17ec1b4818d0652)))))) (q (q (q (q (q (w 0xc4004800b048a 0x23c057869f0c76 0x19b426d807f0126 0xd3c49d87af0096) (w 0x2be42189910f5e 0x116a1a7c80d044d 0x20c20afc46302be 0x203605783db0062)) (q (w 0x2032418c2a50865 0x624428480d807e 0xda41fb82930556 0x20dc40c83291356) (w 0x2da0c4c2451036 0x91440a4837901a 0x1fc04987bf026a 0x12c33480b509b6))) (q (q (w 0xbf416486e10182 0x2bc1ec87af1086 0xf642a540c1901a 0x22f431b454b815e) (w 0x3c30b854b0182 0xf64406884300c6 0xf640368683015e 0x20dc0378837015e)) (q (w 0x12c0c7866c815f 0xae4232845e8183 0x203628d84ee8a97 0x123a40ac46508c1) (w 0x14bc0b7448f9006 0x210e0d481e0906f 0x104c20a893d0e11 0xf0e05d83c28e13)))) (q (q (q (w 0x5ba281c18f0a05 0x102c3fe45258a4a 0xd8417d499d8502 0x1b2c1ed86fa86c3) (w 0xad41598366934b 0x185406786348567 0x2ec281878b048a 0xca427e49a7831e)) (q (w 0x150411481a91032 0x136c12282750a9e 0x1a7c03f80af0176 0x1fe4047863b0126) (w 0xaac42844fd83b2 0x220c07b80fb0026 0x13f2009c04b0fca 0x13f63f280b90182))) (q (q (w 0x109422888470b39 0xba41fc82ef05da 0x3dc42f83291032 0xba602588830ff2) (w 0x7d40d081f90fed 0xbb605780bb03ee 0xca4202804b02bd 0x1a7c176811110be)) (q (w 0x4d417442ef8ff2 0x21441cf82ef1102 0x206c176811110be 0x1a7c363863b09fa) (w 0x24c03f804b1106 0x1f943fc80b9011e 0x9140c7881285d3 0x2ec26d8881026a))))) (q (q (q (q (w 0xbbe0258883015e 0xca4202804b02be 0x1a64176811110be 0x217c1cf87f907b6) (w 0x24c34c807f05da 0x23c17483db0c6a 0xbb63f287f90172 0x17d42a381911011)) (q (w 0x51c0ac80491046 0xb1c23083a10256 0x101440e894512b2 0x220c3fc84db1032) (w 0x1f9434c89a50096 0x168c2ab89a68093 0x1244d583f7084a 0x1442882ef0026))) (q (q (w 0xda41b282930556 0x12c44180af09b6 0xbb434c881b0c6a 0x1fc3fc8093011e) (w 0x1f9417483db0172 0xca4202815e800b 0x1fc047863505de 0xf6c34c8005073e)) (q (w 0x1fe405c809305d2 0x1620d804b0fca 0x622009c7e51039 0x1fe405780bb03fe) (w 0x185440d804b1106 0x21444928013070e 0x1a6431a82ed000a 0xf6c36486af0c9e)))) (q (q (q (w 0x1fc049808f05d2 0x1bc3f287f90172 0xd94261881c800b 0x124407b831303ea) (w 0x15143cd85bf02ea 0xa426d82270a8e 0x4d40578005015a 0x4e123804b1106)) (q (w 0x2b400980090a6d 0x21441fc80af000a 0x20940d4834e8027 0x4d412380131036) (w 0x220c002802909b6 0x1242009c8510096 0x211c40184510fc6 0x1261fc88250a4e))) (q (q (w 0x206c024812b0379 0x2bc00280ab0052 0x1fe440c804b1106 0x2449c81f48093) (w 0x2ec26d8239047e 0x4c42580490156 0x12442e18557103e 0x2bc05689110626)) (q (w 0x206442883f9000a 0x2c4c7881c8313 0x624095817501ee 0x12424885c30a5e) (w 0x12c441802909b6 0x2bc05689110626 0x212c42883f9000a 0x12640f88190026))))))))) (q (q (q (q (q (q (q (q (w 0x212c02481a10b29 0x2ac02588190026 0x111440f80af000a 0x1261e483a48027) (w 0xd9c40e8945058e 0x10144d280ab0016 0x244419480131102 0x1fe400280af015a)) (q (w 0x5960b284788027 0x4a0c4c009037d 0x10ca009c81d09be 0x101a0c8c0090016) (w 0x2c0c883690652 0xd9414f899485d3 0x12fc27242ed86d2 0x249400580090862))) (q (q (w 0x2bc00280ad0026 0x10c4159829085df 0x2c17782e9078e 0x4c17683230012) (w 0x2b405587f9134a 0x1401f80af000a 0x1402587a0800b 0x23c1e583a48027)) (q (w 0x2b600784328157 0x1b84159c82f05f1 0x136c1228353026a 0x143d780af0176) (w 0x1eba174c013031e 0x8f2159c0050566 0x153c0d0874112d2 0x63c26d85031112)))) (q (q (q (w 0xbbe036868285db 0x24c05c805b05da 0x185c31b82e90d36 0x17dc01c80d501a2) (w 0x1ebc05780bb0622 0xf6400980050ee2 0xbb603680b885d3 0x18c30b434f8126)) (q (w 0x8dc0d083c79112 0x2ec1a786830b0e 0xd3e04980b900b6 0x24c05c805b078d) (w 0xd3c11e81a105de 0xbbe04980b90176 0xd3e00287df0f5d 0xacc057804b05dd))) (q (q (w 0x1dc4174802907b2 0x20bc3ae42ef800a 0x8ac09a86e1078f 0x9143c5854f0a82) (w 0x136c03f808f0c6e 0x1efc3b887af0176 0x4c1ec818f05de 0x1b7a1e5c005015e)) (q (w 0x185c2fb859b0fbe 0x91431b80cf01a2 0x1a0c14986b10ca2 0x11a44ce43db85da) (w 0x3e400b804f0346 0x8ac113844f08a2 0x1d042a085a902de 0x1a0c1ed878b0a9e))))) (q (q (q (q (w 0xbe415c82fb05da 0x19443d780bb09b6 0xf2c15986e1026a 0xbbc3df82e90052) (w 0x2bc00983d9031e 0x25c06d42e9800a 0x142c017808b008a 0x13ac00080650a0e)) (q (w 0x91c17488a08003 0x1417c87ae8117 0xf2e095883885df 0x1bfc417845f05de) (w 0x1426d846508ce 0xbbe17480c10026 0x7f407c88430b8d 0xa0c2d2843b01ca))) (q (q (w 0x120c19d82d7055e 0x106c17784d509a2 0x1be435a801309b6 0x1ec42a785350e82) (w 0x1e2c2a985b70aa2 0x22c05780bb0182 0x1bfa072c2e91142 0x5cc09a80290566)) (q (w 0x1d0400984db02de 0xba4060878b0a9e 0xbbe04580af0176 0xbbc07d80e50df9) (w 0xba434382e90026 0x13c00080b881cb 0x8ac014801700fe 0x1e7c26d8171044e)))) (q (q (q (w 0x4c00287710722 0x1d0407286530d6a 0x3043c5854f0a82 0x22c05780bb05d2) (w 0x4d41e386fe8003 0x4c00287af0002 0x1b40fa400185d2 0x24c3d788570117)) (q (w 0x143b880010f7e 0x1ebc0f588e481cb 0x7ae00287710126 0xd4c01482b30291) (w 0x8f411f812b02b6 0x136c07281eb046e 0x4c05780bb0096 0x1efc04982e90182))) (q (q (w 0x39600287710002 0x7ae002803f0f5d 0xbbe04985870479 0x8bc03183c30c35) (w 0x1a1c057804b05de 0x16c17482b301ca 0x1efc04981eb0172 0x12e00287710002)) (q (w 0x4ac436834f0df9 0x12c11b82390342 0x1a1c0f580b900b6 0x43df809301ca) (w 0x143b882e90182 0x3ec37e40018026 0x68c1248226800b 0x138c000401384ca)))))) (q (q (q (q (q (w 0x2be1ee86f50097 0x614060c23303ed 0x8c01287fc81cb 0x204029809a8047) (w 0x117416d8462804b 0x7ae18585f08103 0x14343422f8d32 0x926128863a800b)) (q (w 0x1b2a132c2c70b55 0x213c06442b3860e 0xbbe04680b285d3 0x1b0a1a7c96f0d01) (w 0x59411c43c3860e 0x13720b2c08108ba 0xf6e12383c79092 0x8f2234c6a301e9))) (q (q (w 0xf405b44fd8126 0x5fa293c0630a17 0x1a6229bc1810012 0x4fc29b4545860e) (w 0xe6c19f832e8a8f 0xecc2ec88548737 0x7522a9c2510186 0x60a0eac49d0682)) (q (w 0x10042194587807a 0x166e200842c8b2b 0x5fa0e8c1d10469 0x23ba2d1c121023a) (w 0xa4c21945a581aa 0x6140a087c88b57 0x1d0623a845c8bb3 0x8e23b8c03d0171)))) (q (q (q (w 0x19b23c5c13f108a 0x35406b85ed0612 0x98c01f86670166 0x230433343098ee2) (w 0xc2405c479f8cda 0x72c0e8430980c6 0x9843d1830883a3 0x48408e817c8613)) (q (w 0x1e8618885ea82fb 0x1e8e1d783b10c91 0xc243d7c10b0309 0x1f7e06b80b68f7f) (w 0x1efa3f1c3110be1 0x83c33c47bf807a 0x1efe3df82630612 0x3d23d7c03d0f5d))) (q (q (w 0x98c33c47f78e26 0x1efc3fb813f0ff3 0xc24103820f0416 0x1dd408585868ffb) (w 0x82c3fb81590ffa 0x1efc1848207041e 0x5ee0bd81f6840f 0xc2606d837f0439)) (q (w 0x1b123dfc3070c69 0x72c0fb47f7860e 0x81c3ba821d0216 0x4742c387748ffb) (w 0x1c43fe85878242 0x176412f84688ffb 0x8243ba810b007a 0x161e3b785870ffa))))) (q (q (q (q (w 0x268a3b7c03d1211 0xa3fec85f0022 0xf403780b904c2 0x202608580e48007) (w 0xf403780b90006 0x223416640038b0e 0x42c0fb42cd8752 0xea427182188753)) (q (w 0xc022820701b6 0x161c4cd82330152 0x2a6046899a8007 0xe3b785870006) (w 0xf40be81d10429 0x1ebc10385870006 0x98c48940038006 0x19b412d88a882fb))) (q (q (w 0xdac1bf82630cd6 0x2dc18983670176 0x24c004885f0022 0x8f411a821d00fe) (w 0x161c08e81e903a2 0xc3a18071040e 0x7a619e891c83a3 0x138c10e80e9114d)) (q (w 0x81c0fb81cb01a6 0x98c3cf42158e86 0xc40598215007e 0x1c40fb82310172) (w 0x85600187430b0e 0x86600589a31221 0x96e001826311c1 0x1e4c1cb83030641)))) (q (q (q (w 0x25c41d883ed0b12 0x19dc333862d0cda 0x136c337864b0cd6 0xd94435836b04c6) (w 0xfe423186748643 0xe542bf85bf0922 0x19dc316866d0762 0x101413186730cd6)) (q (w 0xcf444388a31292 0xcbc143828f0516 0x24c04683210626 0x2dc3bd80bb00fe) (w 0x6842c3887b09b6 0x1d0c03881d103ee 0x7a212dc25b0006 0x24c11c41e980e2))) (q (q (w 0x24440f4832e8643 0x21ec10a825b0642 0x1d0c038858703a2 0x217c0fb41d18006) (w 0xda4005877b0466 0xf1405341e980e2 0xc241c180f102ba 0x576103821d02fa)) (q (w 0x1640ae820d0ff1 0x7dc10a832f0396 0xd9c004833d10f6 0x2cc05c80310016) (w 0x1d0c0e881e900e2 0x57610385870006 0x11040be81430805 0xcf419787f90412))))))) (q (q (q (q (q (q (w 0x44408e801106ce 0x574049823303ee 0x1d0c03881d103d2 0x1bda001c0030b0e) (w 0x5763d186390772 0x74634182670cd1 0x17a20f4c573083d 0xaec2ad42158622)) (q (w 0xc2c30a425b857e 0xc260a289868577 0x2622190c2610d19 0x984317433d84c2) (w 0xf1600680b68707 0x237220fc261113d 0x268436345738946 0xc4418385f48b0f))) (q (q (w 0x1a123cfc5870edf 0xc2c365481384c2 0x98434a48198bfa 0x1f760ae87dc9037) (w 0x64440ec10f0305 0x208e0808972903f 0x168a412c00712f1 0x237a2d1c0e90296)) (q (w 0x20be1f1800104c2 0xe8a41cc2bd072d 0x44a948498122 0xad4221484b87c6) (w 0x1cf2262c4c5024e 0x10b215ac2b50562 0x14c4277484f887e 0x32c0ff88d48a63)))) (q (q (q (w 0xfe43a885e290a3 0x189c1b887028ea3 0xdc4361486d8dca 0x47c0c148818c2a) (w 0x9843414883824a 0x2d400380b29113 0x15e02b807c9143 0x169203ec35f12fd)) (q (w 0x1cc1d4435f80c6 0x228e12f89668b4b 0x171a2afc7db0abd 0xf7c2c645c78822) (w 0x229e12f895a8b1b 0x16ba281c2610a05 0x103c23745af87be 0xd4e131835288df))) (q (q (w 0xa8246ac25f125d 0x97c1ed42a184c2 0x2146130885087b7 0x22521ecc3d91209) (w 0xf7421e489587be 0x10f60cc855287bb 0x12721cec39d059d 0x1cda2a9c341096e)) (q (w 0x138c35547378592 0x241618d897091bb 0x233a489c3ab0745 0x1082467c73d0802) (w 0x163c1f6491d87f2 0x1b5414b871e925f 0x254e00381f49273 0x256e21682a30885))))) (q (q (q (q (w 0x1b4c4b3c30b0c09 0x25be18385fa92d3 0x2ca4b8c03b05f5 0x51c22e497380ca) (w 0x10ee2d3843a92f3 0x25522d3c10b0115 0xdc3bc49558762 0x261e02087f092ff)) (q (w 0x262622e808108f1 0x7b6085806d03d9 0x25524cac2bd08a1 0xc0f8495589b6) (w 0x26860dc81d4933b 0x21a24d1c31b0915 0xc2c36a49a5879e 0x26b620980f4934f))) (q (q (w 0x181a4d7c1b301e9 0x54c09c49a7934e 0x5e417c49b18042 0x2596020896482f3) (w 0x26c02980550045 0xca424d4023813a 0x15604883a480a7 0x239a04ec0330309)) (q (w 0x3c0fa449b935e 0x4144d781f09367 0x24dc2b049b5801a 0x26e60208184936f) (w 0xd941b482b110c1 0xc06180856090c3 0x26ee20182ab0861 0x11724a9c00912a5)))) (q (q (q (w 0x244a4dec98902c6 0x41c4d749138626 0x134a4dfc1f103ea 0x174c269c3950ae6) (w 0x15ce3a287490b06 0x78a4e0c071107d 0x8344d649c38352 0x3c4df49c58412)) (q (w 0x41c2168433024e 0x272612a8236938f 0x3d23d3c4db0f4d 0x1b2c07a49cb8c3e) (w 0x1b3407d86808d97 0x273e3ba80c8939b 0x274636382bd0dd1 0x210a4e9c05b06c9))) (q (q (w 0x1bec07a484384be 0x275e15c844e93ab 0x1c7241bc83709b9 0xe8a4ecc69301f6) (w 0x2186194888d10c2 0x26a2446c25f0bc5 0x26a60b9816f0032 0x12ca2efc25f0bbd)) (q (w 0x50c3a049db836e 0x268425d88b48e83 0x27760c782749343 0x4ea0d3c1a703cd) (w 0x97c1138229003a 0xb8e17184788277 0x20b60ff882d0a05 0x1d22437c0ef10dd)))))) (q (q (q (q (q (w 0x75447349df8002 0x6e41ed869a83ab 0x116c37049e18342 0xae41fb8465088e) (w 0x127425d88e6888f 0x138c00083f713c2 0x1b82473c4df0dce 0xfdc095844908c6)) (q (w 0x12f448144498572 0x3ec41b49e18d86 0x422488e70d06 0x239e131818f09c6) (w 0x1b5c4f0c30713c1 0x40c7883693c7 0x3ec0b481d109c6 0x6e40ea41d18d06))) (q (q (w 0x27961da828283ab 0x17424f3c2c90dad 0x26f429b45d1849a 0x91c34d89bd828a) (w 0x2ec29349e98992 0x17da4f5c0cb0c2e 0x7d24f6c0cd06be 0x234450406980d2)) (q (w 0x17762ee81f493df 0x158c24d49f180ca 0x126e36e845d0286 0x19a22b1c3af13c5) (w 0x4ac22749e384c6 0xbe409589d693e7 0x17224ebc03b0302 0x275c36149f5926e)))) (q (q (q (w 0x27bc31b49f7860e 0x9dc4fcc0bb018a 0x185a4fdc77d0d36 0x6409e49fd93da) (w 0x280600085b293ff 0x27f2501c6e509c6 0x28164a689fd8196 0xc642374a078dce)) (q (w 0x185c44b82030402 0x2784187849b0dae 0x1ac42418465088e 0xfdc0fc86d90ca2) (w 0x1b9c3a485b50dc6 0x1b94271800109be 0xc6645289e68403 0x594183807f0d86))) (q (q (w 0x5bc095844908c6 0x1b9c27186d9083a 0x1b9426f89bd0cd2 0x4ac0e8444787ee) (w 0x120c100846508ba 0x1d142978583088e 0x43a485b509ba 0x137c4de866909c6)) (q (w 0x742100c3f70dca 0x1174189812b111e 0x120c36b8465112e 0x14bc2c1844713c2) (w 0x1d2426e87450b6a 0x8044de866911ce 0xfdc0008a070d36 0x138c36c8a0313f6))))) (q (q (q (q (w 0x1b8437284df0dce 0x1d242e9894e83a3 0x1b6400085630403 0x63c33489e909c6) (w 0x1b9426f86e703a2 0x21520e8c3f70dc2 0x153c123894d07d2 0x67427844478ba6)) (q (w 0x22ca224c9d70336 0xebc42a81c904d6 0xcc43a6449b88ce 0xa74341829103f6) (w 0x126c36b85cb12ba 0x5cc097802905f6 0x12bc224866902de 0x1b0c2fb84470d36))) (q (q (w 0xc1c188841d0872 0x120c18781f9061a 0x174c297884113f6 0x13742f1854f0b6a) (w 0x1b7436d86b10e92 0x1b6400083f70ca2 0x137c373846709c6 0x7441fc86e30dca)) (q (w 0xed40e385c6825f 0x21542688273076e 0xed42b0433188ce 0xce42e3441d876e) (w 0x10744648891061a 0xc3c198824d126e 0x119c3a4854f0ba6 0x71c4fa84a88663)))) (q (q (q (w 0x19a44f583308893 0x7441fc812f031e 0x432886db0d62 0x137c37384e30db2) (w 0x26842d3412f8dca 0x26f437083f90dc6 0x2224131869b0cd2 0x1b9426f812f04be)) (q (w 0x4ac4c4412f87ee 0x1b40fb41d1829e 0x5bc4ff81728663 0x158e27186e48937) (w 0x28123a6c3b713c9 0x239e2b186d91402 0x158c4ef49a18d36 0x185c088806893af))) (q (q (w 0x13dc0fe82030d06 0x7e413a824d049e 0x27e432886db13f6 0x1b644d08a0313c3) (w 0xfec2cc86df0ac6 0x63c33449a1825e 0x150c09d49e5937a 0x19a44f582730382)) (q (w 0x1b640c78193126e 0x194436d84e30002 0x280c37282470a46 0x4bc1fd85991342) (w 0x4ec4f2869a8277 0x268437084c907ee 0x148e27189de8277 0x1b622a1c10f0af5)))))))) (q (q (q (q (q (q (q (w 0x15ee2718523088e 0x10724d0c13b0dca 0x71c49b89df861e 0x27ac42a84d104e6) (w 0x138c29186d90ba6 0x119c32886db0d62 0x1b944f2c18f0cd2 0x91c501813b1342)) (q (w 0x279413a49a18d36 0x279e27186d913f2 0x4344ad80e9138d 0x26844f386e4938f) (w 0x10ea4d0c13b1406 0x27ec241830f0232 0x27d623386510db6 0x66433489f70bed))) (q (q (w 0x21044fa8187031e 0x1b642da84670bc6 0x1b9427185230002 0x4bc09d8a03049a) (w 0x1b9209dc9a1049e 0x27d637389a189be 0x220c4ad413b8276 0x26cc21949f7885a)) (q (w 0x5bc0e8849a93ff 0x434260808a83a3 0x98c3348a018f06 0x4bc36f83f71112) (w 0x271c3344a038276 0xfdc36e888904c6 0x97c34d812f0dbe 0x1cd2097ca030276)))) (q (q (q (w 0x137c373800113d2 0x4ee27186d913d6 0x159236ec8330899 0xebc1db83b5060e) (w 0x113442a830f0042 0x15442d487b10896 0xede123894d088e 0x8409c444788ce)) (q (w 0x1134126824f0872 0x210413a84830896 0x1d242f1854f0b6a 0x280436f844708ce) (w 0x1b9c4f5813b0dc2 0x138c26f80010db2 0x4bc32886db0d62 0x1a6a010c6e502d2))) (q (q (w 0x1b9c00089bd11aa 0x138c36c89eb09be 0x1b6c35883b68273 0x119c27186d9025e) (w 0x26c209dc4df0dce 0x112c22681fd03f6 0x153c42089fb04ea 0x194436d87490bc6)) (q (w 0x1b8409d8467025e 0x1b6437389eb0272 0x5a427184df0002 0x8601086e50d06) (w 0x68409cc48d0dc5 0x7e426581ef126a 0x5bc4fd827501ee 0x1d243cd88030a9e))))) (q (q (q (q (w 0x1a6c09785e30bca 0x1b644fe800111aa 0x19a4232845d0256 0xdcc448413b89c6) (w 0x14fc3a68283040a 0x934127850f01ce 0x9d4157830d0232 0x16dc2a7848313f6)) (q (w 0x1b6c35885e30e92 0x1b644fe80010ca2 0x76409d81ef89c6 0x24445286d68277) (w 0x118c0b282b900fe 0x81627186d90992 0xdce04680d31141 0x4ee010813b0dc9))) (q (q (w 0x185c2a789ed04e9 0x434188510e92 0x4e21dbc4e30db2 0x120c27884cb095e) (w 0x1b7c4688435087e 0x81407d81db0286 0x14bc3e3880303a2 0x132409784dd0bca)) (q (w 0x16d427180010d06 0x19a4370869b0a46 0x27ec0fe84ef0a36 0x194436d85230a9e) (w 0x93427186d90d06 0x94431b8247049e 0x2444834139876e 0x4ec09c86e483a3)))) (q (q (q (w 0x1b92010c0210dc2 0x764010846703de 0x232419c88908273 0xc3c073874d0506) (w 0x7f40fd824f061a 0x153c4fc89fb13ce 0x148c00086d90d36 0x1b6c35884e30af6)) (q (w 0x1b9409dc4670ca2 0x8609c86830042 0x27d209cc2a30521 0x74431b40218042) (w 0xeac1d783b90dae 0x1b0c39b85f683a3 0x81636b83070622 0x27120d6c5310359))) (q (q (w 0x1fc18c42838282 0xc6615c84590472 0x25421dbc8e70dcd 0x107425288910666) (w 0x2784186830f0ac2 0x1ac400086d913f2 0x1b8c2b1812f0db6 0x275c2a780210802)) (q (w 0x1b841db869b0dce 0x11ec18c8570888f 0x17940e4874f0f8e 0x4bc36d86b10bc6) (w 0x1b0c0e8830f061a 0x1b0c0e883ed060e 0x27e413a823f060e 0x1b9427180010db2)))))) (q (q (q (q (q (w 0x111c36f8405090a 0x8437383b70d36 0x275c2e985890a9e 0x7ba010c9a10dc2) (w 0x137c37384670276 0x812010c0210dca 0x41238201075e 0x138c36c84df0dce)) (q (w 0x1b84010818f0cd2 0x60401d83c28277 0x1b6409d869b028a 0x63c334818709c6) (w 0x1b8401081990bee 0x74601b80b48277 0x26c209dc13b0dc9 0x112c226824d048e))) (q (q (w 0x178c2a7884113ca 0x437384670a46 0x194436d84e309be 0x840cb818f025e) (w 0x24dc2ae40218276 0x8601086e48277 0x60a0f7c8410899 0x81602082018216)) (q (w 0x16a4115890f08a1 0x42c43d43198a82 0x222412f869b00da 0xede01082630cd2) (w 0x514444803d0e65 0x98c334825f0d36 0x10144de43c38042 0x97c34d83b70786)))) (q (q (q (w 0xede01082630cd2 0x1b0a1e1c06d10f5 0x112c18382b910c6 0x4bc42a85d30b52) (w 0xedc37082630cd2 0x21ea223c0210992 0x1296176847b8012 0x24444484cb80da)) (q (w 0x97c34d83af0dae 0x13c61dc86370042 0x8f4036817b05d9 0x16fc37184910342) (w 0xae422585ad09e2 0x24442483a50626 0xebc1dc86d70c6e 0x1a6c09784470756))) (q (q (w 0x98c334888904be 0x13241db86e10042 0x4bc2b186d8825f 0x5ee01e82ec825f) (w 0x5ea1dbc8890041 0x1a6c1288637011a 0x1b9c097802104be 0x844f183b71342)) (q (w 0x4be081884e8043 0xede23381ef1119 0x20aa223c07f0f85 0xd0419544f18086) (w 0x1f1c26943418942 0xec42ea44d38f62 0xcde19b84aa8a1f 0x1682255c51709dd))))) (q (q (q (q (w 0xb240af451784be 0x97c09a83c68a37 0x148e2a78270878f 0xcde24683370921) (w 0x13dc28a85c907f6 0x4b40b7453189de 0x100425881388a7f 0x5640b1845e8273)) (q (w 0x157609a82268963 0x8ac113804f035d 0xfe4248404f84be 0x158e09388fe835f) (w 0x4e20f9c0f703e5 0x211c228413988e6 0x2352239c3f90bca 0x56c12e4565831e))) (q (q (w 0x60a0adc237047a 0x9fc1ad425d8082 0x11dc22f457184f6 0x15ee128863488ef) (w 0x17422c4c297104d 0x51404e45a183fa 0x11de0a18476813b 0x24aa2d4c43f0861)) (q (w 0x66c0c045ad875e 0xc1c36a45d5827e 0x194640886928bef 0x60a341c2630c19) (w 0x1cd207fc19d01fe 0x3ec3d5469b831e 0x1b5e08482a28d87 0x63613a818d0c09)))) (q (q (q (w 0x17e236cc2630cd9 0x139a370c607075e 0xb9c1cb839300a2 0x6842ef4051805a) (w 0x1f1c169839685cf 0x11721d6c3ad0bca 0x24bc29646e38286 0x1b962e8841c8a5b)) (q (w 0x1cde32382510e55 0x1c8a3d5c8b30d29 0x9644984803902e 0x20ce15785c6902f) (w 0x222427c1a90bbd 0x17aa044c4ed0a12 0x1092276c0c5019a 0x119c3674509852e))) (q (q (w 0x6a418d84909113 0x23fe062892c91cf 0x16f2483c08709e5 0x241a2dec29707f2) (w 0xeac1d34085810a 0x241e0ac80f4874f 0x1c8a487c0fb1239 0x3d2495c6ab026a)) (q (w 0x17f407a492f8dda 0x18d41dc86d4926b 0x18a41b886e69343 0x26c61b886208dcf) (w 0x271e36a888909a9 0x28c052834900b1 0x29618886e08147 0x21ea1a4c3070d99))))))) (q (q (q (q (q (q (w 0x21740fa46cd800e 0x1c241c6836690bb 0x4d439242a5854a 0x344ad47098d5a) (w 0xa9620d82a493af 0x181a4f0c4150855 0xc442fe49e38622 0x232623388c88bfb)) (q (w 0xe2a4f2c63f01e9 0xf2614582c70792 0x22a4f3c06d0bb9 0x1b447749e98222) (w 0x27ae24c842e91df 0xb8a1cec2d90739 0x1c44ce416782ce 0x8a612f822885c7))) (q (q (w 0x89a115c25f0455 0x97c3b9422784be 0x143e1eb850e8ee7 0x212a10dc2630435) (w 0x103421d484b84be 0x267612f82708877 0x1b0a09cc4190271 0x97c11646c384ce)) (q (w 0x20b6133882c845b 0x23b23fdc0e10ff5 0xf5c0f448ed84be 0x156612f855883d3) (w 0x142496c25f1259 0x2f4011405187be 0x2f612f89c28047 0x20e23b6c2630ed9)))) (q (q (q (w 0x97c2ae43df87be 0xf5e1eb85ac8abb 0xc622d6c0c50bad 0xa2c499431984be) (w 0xcb6166832d067e 0x175e03880930ff9 0x1bfa2eec0710bb9 0x20c32447fd88ce)) (q (w 0xaee15d85e89073 0x169a2b8c5710d61 0x47c4eb49338006 0x47e49e8831054a) (w 0x7da152c52f0ee5 0xa42262c4c513d6 0xec437a48319246 0x24f609f80f49247))) (q (q (w 0x18420b7c18f02dd 0xdc45649c38196 0x4ac11f8352915b 0x1496292827486a7) (w 0xc3c19981c1136d 0x9cc44883ad0bbe 0xec447f80830a1e 0x160c3a4854f048a)) (q (w 0x253a0e0c25f0e8a 0x174c46a8247075e 0x25ca199c25f0e92 0x16cc10d43ad819e) (w 0xc6c0d7421b84c6 0x33406585e8835f 0x7ce0fc81f2929f 0x23ba3fac4db0fe9))))) (q (q (q (q (w 0x26de000897381b2 0x2da4ebc0af0041 0x404a89eb81a6 0x15040d0855c93db) (w 0x9d407b854f03ee 0x136e09a84db0a4a 0xf8601083e10da5 0x1e0411545418096)) (q (w 0x914323422b909a 0x222c39186ab09b6 0x53447080b90126 0x2ec4db804b1056) (w 0x2e4049882901a6 0x40368541007e 0x1764090819e829b 0x26dc08585a70306))) (q (q (w 0x1b401f80b90126 0x153a0a6c541029a 0x91442683f90632 0xefc30286470e4e) (w 0x4d445380010e56 0x4d411543198d56 0x1a942ff86410faa 0x1cb439186790632)) (q (w 0x57c15484048457 0x12da18cc2c90a76 0x73c029837709c2 0x53402580011242) (w 0xd9c191892680a7 0x73e000886911b6 0x60c0c281211279 0xfc3d9877a877f)))) (q (q (q (w 0x53403982a710d6 0x6fc049877a896f 0x136e039810b007a 0x1cc000818909f1) (w 0x14a405c44f9829a 0x219229dc0010126 0x1cc29d81bf09f2 0x14e2018053029a)) (q (w 0xaac19484070865 0x534029811111e6 0xef43ed81ce80a7 0x20621dec0010652) (w 0x1fd227cc9b7096e 0x1e7229dc6ab0fa2 0x181436986790056 0x14ec0d081f103f2))) (q (q (w 0x62407b80b70176 0x1fc049808f037e 0x13e40e7826509c2 0x26dc25b84db0e5a) (w 0x14c1de804b0002 0x275c029c14d00e6 0xd9c1928926829b 0x626000886911b6)) (q (w 0x21ec43784b31195 0x27b44ae81b903aa 0xa9c01f896b0ef6 0x1cc029804b0002) (w 0x27b43bd41bf829a 0x7560a6807300a6 0x14c1dec04b10f1 0x6fe20181bf0967)))))) (q (q (q (q (q (w 0x12de443832f10d5 0x14c0a68073077a 0x22d40ea41bf837e 0x106443b803f096e) (w 0x1cc0298403037e 0x12f425941bf829a 0x6fc0a680730312 0x25e401e81d48313)) (q (w 0x10640788417116a 0x6260df81890826 0x12c0c484b710f1 0x12e0a6807300a6) (w 0x44403984c513d1 0x25241bb832f0556 0x12c47980530002 0x1f442ae404b829a))) (q (q (w 0xddc03e855e80a7 0xb6c1c5414d86fe 0x27841c641898516 0x7560c78482837f) (w 0xa7c16dc5670545 0xdde1618868865f 0x21a214cc2990741 0x1cea1bfc75d058a)) (q (w 0x24c450437d86fa 0xe3606185e88717 0x41f988d312d1 0xfd406c89668743) (w 0x1b4c389885b0002 0x2ca1d0c3a10002 0xe6e03389150736 0x22821d0c3a110f1)))) (q (q (q (w 0xe841f043bd811e 0x2fc06385ea8743 0x191c21e86048967 0x10f637a872b0e46) (w 0x41d083f30e75 0x100c0a68828897b 0x13841d0873b1186 0xbe20a6c4bd0002)) (q (w 0x10f21cec0b5073a 0xe6c1ce88110072 0x227c27083f512c2 0x41d084bd0096) (w 0xe34304439b829a 0xd861b080b6871b 0x1c7433c80c70fdd 0xa401c86270c0a))) (q (q (w 0xe043f4881106c2 0x534203811f0736 0x4025889f0742 0x1cea08fc713097a) (w 0x41d0811f06fe 0x1cec1d0411f8e26 0x5341bb8298829b 0x408f871310b6)) (q (w 0x20ec1d2411f8742 0xa664618402829b 0xc9c4428093100d 0x1f2411543618096) (w 0x2e403f8093015e 0xfc17d800f0022 0xa4414c83611186 0x3640a682c90586))))) (q (q (w 0x442d80bb01a6 0xe8408f8021015e 0x201208fc3a11322 0x1c4c08f414d807e) (w 0x41be8020823f 0x2be43c80af023e 0x1a4c33c89d90f4d 0x1bc0e7422b8096)) (q (w 0x47c0578289050a 0x8aa144c3e1039f 0x17c0cc829d0fce 0x47c46186270c0a) (w 0x35c32880d90176 0x12c44f81cf0042 0x25c2890002 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(1,14429921343),(2,8486511180284925698087),(9,11585118260682304167978),(16,1753174),(17,386577386038278515699307387713842374189073),(18,703177750965524787600633831443),(36,9298217483321558515866),(37,16644317279),(39,52174511276858908223245567086349860904),(40,7890714018136336792444254701240335),(41,94909974701381909530165295),(42,990912328102273181),(43,65288783476248604570755208),(52,101167352037529),(53,972895730301067417),(62,119861331779735),(64,129207784546474),(66,14942272563558670942235),(68,19949415999091713996111882),(69,12349530278),(78,1058448728514674833),(81,56826155070416369027842188),(82,1135026962529263709),(84,118210050777245),(85,139102919409821),(86,127008760971415),(87,16644784223),(94,11437499272096421175318),(96,6899906536318566621334),(100,95663820357678),(114,56524034363536096271450254),(115,14905419600110310195234),(126,1324114368627277863),(127,824254950418817166),(143,16644636767),(145,7933032294136094572686),(151,1121523315976298665),(156,76473598089726430331855014),(157,247617327407579009581060595746),(158,10994736881380184383498),(166,1695898),(173,9298001285247925452954),(174,1135026963334570077),(175,1058470170803519662),(178,9298217483319410770074),(179,16913375373),(183,1360121175480811558),(188,932356185419800747),(189,12282355866),(190,810743601982406719),(196,8929291605748087439565),(198,96723215802783329142824992),(200,15503999119),(211,93694038682141518159069203),(214,2028384577732141402395546015252498),(215,111829881547431942942285874),(216,2312442300355490579888528234397714),(222,1089973926376063130),(223,1117019716349272262),(224,2028481149145902771803269584125981),(228,63140865383266934065693321275441217602),(230,1135011021960085660),(232,96218006110353),(234,202317388120111),(244,284755528881373903497283764246),(245,102264245706810),(246,101167352135855),(247,1914089222441812010),(249,824256598410469415),(256,100617126535310),(258,113811735838895),(259,12416393279),(266,83572548182040),(267,136351858475181),(268,1089990971020722319),(269,423369154452783121),(275,1414163272303001642),(276,1414163272303001626),(278,423370803921633306),(279,113262181089338),(292,1008892086827352125),(301,247615514129579598823826194466),(302,113811266068646),(306,1058469622188712090),(321,75264303263144142135746731),(324,16644685919),(333,1117015867454570701),(336,2029358041783033077782),(337,127008761258150),(338,15975362285431414972430),(345,15369617505),(346,1094503917571219657),(349,113259899387928),(352,12175256455500821782538),(358,1053962723422486682),(365,8523413694331284431046),(366,111611974123661),(369,118209782366271),(371,806196014372839450),(372,767575416430541658444316205106),(374,12282183822),(375,102815075901590),(379,113813011087375),(384,15052993570294521724994),(388,8670987648019868377263),(396,73148683042801838890270862),(400,126456051843135),(406,8929278094399113904282),(407,1040455773233799369),(408,12282380454),(409,4612122919274396737568),(411,112443752373284640605503538),(414,819754099772031039),(416,1094498968896454834),(418,8966176092744169758924),(419,127558852665510),(420,126457662455905),(423,123159128227894),(425,6973639401789924311054),(430,133055538471123),(431,1253521),(441,15101026461),(449,100066027626524),(450,1026940026482163865),(452,1121521666105114777),(453,14698373280),(454,702645114417455128),(462,1053963822732411022),(467,986403780672307293),(468,100617260753046),(470,100615851294873),(475,4612167957469895024682),(478,14698152093),(479,68915671633582329186009230),(481,133603213631654),(482,11208491150),(483,3948026603128125538351),(484,76171255918323485374070989),(485,11142603614676092059695),(489,1135030266232520860),(490,133605831188693),(491,4612208489316584243260),(492,12618009843415447429145),(493,563001634427650090),(494,34760011924706101771681818),(495,12765628834750780792858),(509,194620672491619),(510,194621209362531),(511,194621209395299),(513,15705358563),(514,16242229475),(515,16242262243),(526,123315045737123898500644930),(527,1491007),(532,133056142303399),(541,31738066224962816010682402),(544,75264598406563314047271062),(545,136355079848104),(547,113811198754843),(548,35365286531782855188946978),(549,1630371791766306890),(553,95667175940142),(564,837768498281513018),(567,309517956149306867213540851746),(568,2515288693821595256373964144181282),(569,34760565381074806249078826),(571,1058458625931436205),(572,138554371571884),(573,1094477526070378639),(580,114852565067372739238002739),(583,1878064824006098994),(587,136355885244595),(589,6126025544605040431963892701560870),(591,1121529911972421813),(594,1094477526070411414),(596,1675403390463148084),(597,10884029392041627942946),(598,103915862737067),(599,1121529913046163637),(600,129206173704365),(601,85771570913305),(602,120409141239986),(603,1089990971021189270),(613,133603213631642),(615,100616052613262),(617,8458366497383650343857979038072858),(622,28991799358),(627,1751936541212688394),(628,13892903054),(629,1769950939722170378),(630,85771571437601),(631,14315123789751604543522),(632,129207314800815),(633,1823994135250616330),(634,1842008533760098314),(635,15089887040847405711394),(637,3449191),(638,120409074057386),(639,2842939),(640,3547451),(641,1441182120482701337),(642,3186959),(644,13208332681419566997542),(645,11745362070),(646,3547421),(647,12765583798204147130397),(648,12212194965348715659298),(649,14794739135668052885538),(650,3187043),(651,11585073225236054728730),(652,133606032556210),(653,8670987648569691291822),(654,3318091),(655,2150183021712667094620374800023562),(657,1855517135364096048),(658,18740564029514220810059808),(659,11745362073),(660,123709487792271),(661,20334755902),(662,11179163809515064459296),(663,3547439),(664,503638508409663170661393010583121042931746),(665,14315123807345938333762),(666,3383607),(667,11812593834),(668,2548015),(670,3547447),(671,91276187042908412123127846),(673,127008761307311),(674,113262180704314),(675,102816149790893),(676,3416379),(677,129204025663563),(678,1040451374918820039),(681,9298276039463032750258),(683,3547457),(684,7708172398800109287982643586490397),(685,247615514129579597174357114890),(686,11585037196439035723823),(687,9298276039463033012434),(688,15052993570294320398402),(689,1040455771153162409),(690,563001634427625504),(691,118761685827751),(692,11806195462790361382941),(693,3481935),(694,3514703),(695,3383639),(696,1540348726613663766),(697,4929066278123741773621262914387994),(698,3514711),(701,927827293534535741),(702,123707340333210),(705,3514715),(707,123159127916640),(708,108202661326189092844003375),(710,34760417753075723381891134),(711,3514721),(712,133602676686911),(714,1094503917571063974),(717,1094503917638443174),(719,13892845721),(720,123617277192007762168963106),(721,1053944579802652841),(722,118209782366383),(723,12349530287),(724,1121523314097201318),(725,127008760971335),(726,37782510954694209008238621),(727,32342381650910976496230442),(728,1058448728514674830),(729,21542715454),(731,3481969),(732,16980377696),(733,3383667),(734,284758551601733291994249576486),(735,3449203),(739,35365286459720864111280180),(741,14698537165),(742,13892821145),(743,10738581531),(744,15089999657227509891106),(746,842269349196734606),(747,8929192508411927126171),(748,837765749569536142),(749,8707921672962785788108),(750,118209849516192),(751,423371354281492506),(752,15772377295),(753,28454928446),(754,27918057534),(755,1612398075321311330),(763,138552290541665),(766,15369109601),(801,1135035759427665981),(808,136351656902713),(833,95667712679960),(845,423372453860204576),(865,3800452647788931833870),(869,927840490828922958),(870,1094477526070509711),(875,127008761258153),(876,123156980039743),(878,109414243783225349371682914),(880,9298140877039728304144),(881,1062978719843836077),(882,2535548817784198423396314847182882),(883,9298122867041077305433),(900,9298212957725321977899),(918,11678122033),(919,16644685921),(920,16644833486),(921,1040432130981970062),(922,423372453860212768),(923,138555109376061),(924,13893157015),(925,14497276111),(926,1094503917638443206),(927,118761685827727),(928,1139539913509134509),(929,12215238719),(930,28723363902),(931,27716730939),(932,27716730942),(933,15503843473),(934,122408351372412926619615298),(935,3481959),(936,34760565381074805980643366),(937,13893157031),(938,127008761372879),(939,139099898642478),(940,127008023109834),(941,74962366992199753001402566),(942,1695946),(943,129206509478030),(944,13893157009),(945,1058448729051619470),(946,91277699689437103546294314),(947,16644178017),(948,1094477526137757846),(949,101167352111254),(950,175925618925600),(951,13825605729),(952,11745312918),(953,11142315338119512449038),(954,12483674175),(955,127558852591791),(956,123705125642382),(957,118209782169742),(958,1441220604195176496),(959,10335993889),(961,1044962122311065775),(962,14056855885013754511392),(963,123709487784078),(964,113811198836890),(965,842269349196808334),(966,11843246596168608317472),(967,3449143),(968,3121473),(969,3383643),(970,240188780772735502628699062304),(971,7895990143215137570841),(972,28186492990),(973,3481903),(975,15034073232),(976,85771571437596),(977,1134992874514653275),(978,2629943),(980,3449175),(981,623976789503702350425024282656),(982,1040432131183337622),(983,12282355882),(984,3416445),(986,113811266068650),(987,1135006073687965820),(988,16309330098),(989,240188780772721977534689181728),(990,120409073827982),(991,113260167438364),(992,1062978718233223343),(993,113811198787734),(994,1094504467595583658),(995,3416411),(996,1053944579131490446),(997,127008023109774),(998,8375664079363223412878),(999,8929260079443331440723),(1000,138548934582331),(1001,4612109390880442679325),(1003,1135002774078464046),(1004,8634085096041432768608),(1005,16309330130),(1006,1135030266030686301),(1007,123705327009934),(1008,120410080493651),(1009,102264245854266),(1010,14430101646),(1011,13893157039),(1012,14430101679),(1013,118208037339289),(1014,7933032288087505485960),(1016,13892771982),(1017,102816753819802),(1019,119860592648282),(1020,16644423743),(1021,247607957310063223078939590666),(1022,1053965466496508000),(1023,264949393987766175309473579026),(1024,837748151007264784),(1025,1117021362932006955),(1027,1094498968359354550),(1028,6899906538516851638414),(1029,1044962122311000233),(1030,11031603344631304355874),(1031,113811198918798),(1032,136349642858551),(1033,119858981978175),(1034,1058470170803388525),(1035,9335147005211651268781),(1037,138550679928895),(1038,127005405601934),(1039,127008761053359),(1040,120960977617083),(1041,96768768680081),(1042,11812593815),(1043,13208332681418425950255),(1045,129207314800782),(1046,2029367053930090143766),(1047,436899747295846425),(1048,69823878770938177635631308),(1049,35365286554300854601007156),(1050,1058448728581857422),(1051,3468267135425726201894),(1052,9297861642867312123931),(1054,13651108582383788974135),(1055,1040432681274695830),(1056,3481963),(1057,11437499272096421175334),(1058,103915594293390),(1059,3416427),(1060,990912328639144093),(1061,37782510941183409924735008),(1063,4243174508307478405146),(1064,436900844592824345),(1065,8264825944947636494359),(1066,1711436585058926652),(1067,13892903066),(1068,972895730905194646),(1070,968389380955103382),(1071,14430126247),(1072,8966144560948835467414),(1073,13893189807),(1074,118761685573782),(1075,99517681959056),(1078,1117015867252736089),(1079,136351858401432),(1080,123709890445454),(1081,1914089222441615402),(1082,8265118744350733107257),(1085,1094477526070509718),(1086,121510465020114),(1087,123705394077838),(1088,7896134288640320413774),(1089,128104850071694),(1090,1094498968963555482),(1092,1053955570891857998),(1094,28454928443),(1095,1094498968359362743),(1096,3579091739248066805792),(1097,3468402267056396288026),(1098,3948017612972844769342),(1099,4612122917624525439038),(1100,247615514018881117783834509330),(1101,11806479191216153165853),(1102,12765845008632473411666),(1103,1490998),(1104,1310874),(1105,1441184319908610073),(1106,12765709902292852490266),(1108,29319845736440270149648410),(1109,1139539913509396685),(1110,96217536315537),(1111,114859759342597480827494432),(1112,1695942),(1113,4612122917624927993888),(1115,14430101649),(1116,16979968046),(1117,113812004118673),(1118,120407261945998),(1119,14429667470),(1120,783705506509873198),(1121,1892559),(1122,15503909071),(1123,25569247294),(1124,4612208494814343954494),(1126,1855551773738893372),(1127,133606435258599),(1128,15571149026),(1129,14429716625),(1130,563001634427633696),(1131,13893034144),(1132,3468267139824309649430),(1133,14497276114),(1134,15101018170),(1135,3579091739248066805785),(1137,13893181582),(1138,13892796566),(1139,111829881506892948957519927),(1140,2150183023526277184971203076702218),(1141,13355925646),(1142,423371354281426970),(1143,12282232977),(1144,145657470096019569166547312004427082432546),(1146,1950092727538876448),(1147,824256049930616982),(1148,423372453860278304),(1149,109413689344166),(1150,15503917271),(1151,3579091722753446117405),(1152,9298253517067185127626),(1153,9298217483321558556876),(1154,284755528844466903997535723546),(1155,1026919682966642856),(1156,14429716622),(1157,12282232974),(1158,13892845710),(1159,108203104088588605979025455),(1160,118211594076303),(1161,120406858768467),(1163,11806353090426855424025),(1164,824258249557745814),(1165,623996742166823858302160109778),(1166,13208386729564038815782),(1167,10738679953),(1169,1117012560865632285),(1170,127008090284182),(1172,1855517135095595040),(1173,1117021362930966571),(1174,423370803787333661),(1175,981883686357368922),(1176,8966176069101918019757),(1177,118209782341695),(1178,810742502202146832),(1179,1842027226665984034),(1180,9298194954321929101383),(1181,14429716634),(1182,8412557569709665771688),(1183,10537353361),(1184,14315123789751940145186),(1185,133056410632375),(1186,1121521666105204940),(1187,8670987640872774353070),(1189,11806479191216354689056),(1190,1441220604195110944),(1191,83572548182049),(1192,4280162592940142247998),(1193,12349530255),(1194,240187873930720264126225162266),(1195,10738647067),(1196,130306826453197),(1197,1117019716348870822),(1198,133603213639863),(1199,113809990828177),(1200,1026944424931295389),(1201,1040451924875927757),(1202,127007486197935),(1204,16644685968),(1205,1013428126947156118),(1206,102816485294234),(1207,123154966634512),(1208,113812742463633),(1209,15100993681),(1210,1058449279075868826),(1211,1058448728716075162),(1212,8707921672960638042284),(1213,1094503917571096746),(1214,15100985398),(1215,123706803404945),(1216,123705595478158),(1217,123707608768654),(1218,8670987648019868508330),(1219,13892968599),(1220,1135036313881641130),(1221,118761685516438),(1222,1040428282691272873),(1223,9187446931491174793366),(1225,96218677100583),(1226,13355924648408021327914),(1227,1121523865061097589),(1228,109417084843002236905455690),(1229,14429839514),(1230,1441184870067273776),(1231,1008889885857620023),(1232,9298086840441269624910),(1233,13651113095330339184727),(1234,8412728729038313152669),(1235,138552290705532),(1236,3367548648892281095422663763606074239930875922),(1237,8966135553749580988598),(1238,124806650757288),(1239,8412557571359201657000),(1240,8486186877131357364311),(1241,109413756493990),(1242,8412557571909225906343),(1244,113811198918822),(1245,1053969871388991654),(1246,1135036313881764015),(1247,69823878640316744065187990),(1248,1040449723772100783),(1249,837753100084658209),(1250,1121521114201645228),(1251,114857251076358489888112700),(1252,1139513522210095258),(1253,810742502202212376),(1254,8486430115490425069607),(1255,102266259095598),(1256,8265123242997524987979),(1257,118761685925911),(1258,1008905284121591904),(1260,1117019163639275559),(1261,1139544311555645621),(1262,1441185969645936672),(1263,15053106169082507141186),(1265,138548129792097),(1266,810742502202245148),(1267,12349530272),(1268,15503655095),(1269,123705595445390),(1271,12550668445),(1272,101167351988377),(1273,1630397080600928330),(1275,9150625516330419536014),(1279,1040455771086053542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c144803f0739 0x2be14480af0bc2 0x41fa82b11161 0x2bc0258289023e) (w 0x262a000c00109c6 0x12cc1c6404b80de 0x184405f8630815f 0x73e41c86f6823f)) (q (w 0x8ae3bd800b0e7d 0x1802144c0cd0bf1 0x97c4a54299819a 0xac62fb8704853b) (w 0x21d2161c07f07bd 0x18e21b0c1f90bba 0x188a1bbc619017e 0xc1c34f437d8196))) (q (q (w 0x97c173857286ff 0x446a42e78002 0xa1414383d0871b 0xa6614c86fe850b) (w 0x253c30d80c70bf5 0xe7601b89088737 0x5d21d0c0bb1141 0x5d600080fb0a56)) (q (w 0xbfc18188af0b8d 0x22cc2ab87b10672 0x426e85e507ae 0xf5e12389c6874b) (w 0x20c21f0c24705cd 0x20c17343f58fb6 0xc1c37f424b8496 0x12ce18386e8887b)))) (q (q (q (w 0xb9c03f852910e1 0x1bd439883ab048e 0x1b1c1d0833285cf 0x267c14e43338002) (w 0x155c05d80cf074a 0xccc000825f09ba 0xe4c13e889f1142 0xc4c1ca807f0456)) (q (w 0x97c2f287c711b6 0x12141d582470002 0x8ae17384e307a6 0x1b1425984e305cd) (w 0xc1c382422b8456 0x8ac271872a85cf 0x8ae11586d505ce 0x1fc1f0433387de))) (q (q (w 0xeac06780670166 0xa141a1838f07a6 0x19e37a822b0666 0x18541eb80cb0f09) (w 0x1ff2142c0010d8e 0x17943d884d5060e 0xdc2e7438f8002 0xeac123838e874b)) (q (w 0x19c1c3828504be 0xeac115836b0666 0x4ac24c8460850b 0x13c038885d03e2) (w 0x7fc10181550d02 0x1ec448b84d503f2 0x164c2c585570a02 0x91c06583ed0f76))))) (q (q (q (q (w 0x121436386c90c2a 0x13a0aac00104be 0x65c0c9829d03fe 0x137446a85490aae) (w 0x4123825f0bca 0x1be4242845f0256 0x2672027c3870c36 0x273c0c783610b66)) (q (w 0x13c05d839b073a 0xe1c10f825f048e 0xe1c0aa83070002 0x19c14283ab06d6) (w 0xccc1e882df05b2 0xac2027c22b0686 0x1384027c04f0666 0x55644a872280cf))) (q (q (w 0x18ea0c9c37d0dfd 0x19c381422b860e 0x31431c40678e5e 0xcce0c78270850b) (w 0x13e02784df00cd 0x19e340882f0c29 0x23e21a1c65104ed 0x2ba1b0c0010ca2)) (q (w 0xdf603780b70062 0xd821c7c57b0da9 0xf4a1cec41f0e6e 0x231c4e343d787e2) (w 0x13c35543e18002 0x1186432887a87e3 0xe74038847b016d 0xfc41e9804b0702)))) (q (q (q (w 0xe041be439d87ae 0xf4c1eb839d0096 0xdf613189dc8097 0x3ec2f743818f22) (w 0x138c025439d8bfe 0x6dc49e404b87a6 0x16921e9c239046e 0x1cc43d43d78372)) (q (w 0x225437f43f18222 0x21d40d082e888f7 0x1e6446d84a10f1e 0x1bf4343847b0626) (w 0x1102174c0010806 0x2343f5407d80fa 0xf3c4d283f48883 0x1f1c44e447b879a))) (q (q (w 0xf8411f85e5046e 0xeac24c81550002 0xcbc4b041558626 0x554197c71307de) (w 0xf5c1f7841f07ea 0x5521e6c3cf079a 0x104c23d83f10e86 0x1aac272832f079a)) (q (w 0x1a620aac04f0096 0x75c4d6432f86fe 0x27c09f84c1087e 0x8dc11a82ab0eee) (w 0x26ea04fc4930932 0x95c07a810f087e 0x236c209809f04a6 0x1dda04fc4e3065e)))))) (q (q (q (q (q (w 0x27e04f84bf0556 0x1b5436788890899 0xf362d7843c83af 0x10ca081c1030b51) (w 0x27c1e7c2ab021e 0x27e0258155009e 0x1854065878d0a05 0xf5e00086c70d02)) (q (w 0xf86155806f06d1 0xf321f7c7fd0e09 0xf5c046823b0256 0x32447e836b070e) (w 0xc4c24c83f10e86 0x27c1fb832f07c2 0x13c025815509c6 0x10c211dc0010756))) (q (q (w 0x26b421f82ab0212 0xcbc11d825304ae 0x12c0aa84e3009e 0xe061c088548477) (w 0xf3615585670865 0xa42c3852d02e1 0x8e40c780b90256 0x405d80d100de)) (q (w 0x1d0c064808d0146 0xb8427183ab07e2 0x41c3836b095e 0x6e403e888e8147) (w 0x10fc084842e80fb 0x28c12b82ab01ea 0xa3419784af079a 0x27c11d83d507a2)))) (q (q (q (w 0x12c027815509c6 0x1bd427184b2813f 0x1aaa04fc09f0d8a 0x28e027804b06e6) (w 0x1392084c08d117d 0x138c19740a38146 0x8ee27180a282ab 0xc3c0e4844100cd)) (q (w 0x1a0413085e50f62 0x1b2435786d51112 0x552033c0010d8e 0x12c051804f0152) (w 0x1d0c18382e885c3 0x12141d5806705c2 0x13c02580a302aa 0xf5411d83d105a2))) (q (q (w 0x1182033c09f0806 0x554033807d00e6 0x27c201804f0146 0x1b1411d84b280cf) (w 0xcfc43e406780ce 0x27e0c3853680fb 0x55616f82d90f81 0x13e11d804f065d)) (q (w 0x23411c80a11275 0xa40c781708143 0x324050812b0212 0x1d0c00084dd0a5e) (w 0xf44025804f02aa 0x12e11d806700fa 0x11dc4e280730ed1 0xb7c16c845b009e))))) (q (q (q (q (w 0x8ec051807d07a2 0x1384025c04b00ce 0x27c13b404f8e62 0x1f6000889280cf) (w 0x12e02584df009d 0xfb2027c00106a9 0x41cb409f8002 0x28e00083948143)) (q (w 0xd62084c0010725 0x41ad41558002 0xb4600083568477 0xbc2170c0010731) (w 0x43e942e98002 0xcfe000889085e3 0x1d221aac00111b1 0x426e43578002))) (q (q (w 0xd6e000879886b3 0x1d121c9c0010bc9 0x42f143958002 0x8b6000822c872f) (w 0x1d1a1ccc0010ab1 0x406443cd8002 0xf4600083da8193 0x25421eac0010ea1)) (q (w 0x446f43db8002 0xfb6000885087c3 0x273a1f8c0011259 0x42ef43f58002) (w 0x10f6000888c885f 0xf1a1dbc001076d 0x42b243c78002 0x118600087348883)))) (q (q (q (w 0x11ca23bc00109a5 0x441b44738002 0x124e00086c288f7 0x23b2250c0010b59) (w 0x447f44b38002 0x1316000869a897b 0x2322269c001109d 0x42b844db8002)) (q (w 0x86e000821a89bb 0x1e520e0c0010381 0x160c1ca40018002 0x14a6271870089f3) (w 0x552295c1810191 0x444d941558aea 0x254c29dc2fb0a5b 0x15660c180c88a83))) (q (q (w 0x22f210cc0070431 0x344059456581a2 0x46421d4571811a 0x7ec12082708233) (w 0x4b409984f301ce 0x14bc0b9817101f2 0x180a21dc2610aae 0x32c31280cd06be)) (q (w 0x15ee27187268ae7 0x15ce2b985878e02 0x148a2c5c7b10725 0x98c262452386ae) (w 0x164e09a822c898b 0xbba2d2c25106f9 0xebc08442ef81a6 0x122c0e181ac8b53))))))) (q (q (q (q (q (q (w 0x10c20d6c25f0922 0x434219448b8016 0x16be274887a8b5b 0x1bc4ae85d703e9) (w 0x171e18d807c8b67 0xb2a2e7c31b05c1 0x5e40a442d985b2 0x3d20a4c159059e)) (q (w 0x139a0acc2130422 0xd5c4944179802e 0x84e18d823a8423 0xd6a167c7430191) (w 0x51403345dd8b7e 0x92e1d9824a80cf 0x8ea2efc3b308ed 0x123c1c945e38aea))) (q (q (w 0x179647a8358891f 0xe5a2f4c873072d 0xd5c46645ef9082 0x1340d8469b88ce) (w 0x1b0e08789b88363 0x13522f4c2bd0bd1 0xb4c16047358b16 0xdb41b7856085a7)) (q (w 0xc06182830086df 0x94413c82030045 0x91423043058766 0x5541ca45618186) (w 0x91c39a4155852e 0x1cfe2ad804e8e6b 0x11423a1c1910e65 0x4ac1e845ef8bde)))) (q (q (q (w 0x1d1e0d4822c8e8b 0x1cd4268833b0951 0x1d261ab85d3048e 0x5140c0811b0b61) (w 0x1da602f882c8ea3 0x15660c3818f0ab1 0x106620c841709b1 0xb423bbc7d90df9)) (q (w 0xd6c3d4833f1226 0x84e14b82128f03 0x1e5a3c2c14308bd 0x1e3634186d904c6) (w 0x21523c8c2630729 0x9442f5458b8b16 0x1e5e0a2845c8f2b 0x4623ccc3071101))) (q (q (w 0x176208cc483055e 0x1fe23cec10d0322 0xfc17647a789be 0x108408b81ac85db) (w 0x1194371867507f2 0x53c26a802504f2 0x19e4104817d0fae 0x81c08e80f70c1a)) (q (w 0x192c0f881f703f2 0x19bc330825f0cc6 0xc6c316867b0766 0x11943eb84d4804b) (w 0x12441fc867508ba 0x174c01281a10466 0x155c286874f0b7e 0x16142c0857f0f26))))) (q (q (q (q (w 0x12dc334831b0146 0x2dc05d867b0766 0x16bc20286730cee 0x1b401f808d0c5a) (w 0x198403f80930cd6 0x96461825f0cc6 0x94472806d0cc1 0x98c13086670f4e)) (q (w 0x42c06089b8804b 0x42c3e441178f86 0x45e0368043022e 0x1d8c34e41ad888a) (w 0x10c12f81171056 0x1f0c3b18094822f 0xe4404b804300da 0x8c0ca83048b03))) (q (q (w 0x2842c285570a1a 0x1f0c3ef807f0c46 0x1c2c32c86bb00da 0x94402180c30b02) (w 0x6b408b88630572 0x18043b185f08b03 0x10c12f81ad0b02 0x67c09081ec835b)) (q (w 0x60c3e4813f0466 0x1b43e1810b1372 0x6b420f45818086 0xecc08b41ad804a) (w 0x45e012841f035a 0x16020d6c06d083d 0x34c31885818ec6 0x97c08b81ad016e)))) (q (q (q (w 0x45e012841f0086 0x1ab22c0c0430b01 0x45c12f858109c2 0x3d208bc025083e) (w 0x17640fb81210396 0x10c2d3810b0306 0x7b22c0c25f0d46 0x42c4dc82070466)) (q (w 0x2dc2c0808d01b6 0x10c20f81ad0f86 0x25208bc117004a 0x614060814b0592) (w 0x218c02187c30216 0x10c05b80d10336 0x10c08b820100da 0x1a62060c41f004a))) (q (q (w 0x9420f825f1012 0x9401e80b90182 0x1d4a012c41f00da 0x3c43d40c18022) (w 0x52e39c81178022 0x6e40a580c103ed 0x52e00486cc8183 0x128449882570c69)) (q (w 0x1b2c2b386d51102 0x130c10784df0d8e 0x45c36984e30412 0xf0c082895d03f2) (w 0x1b4a0cdc0250182 0x66c201849d0976 0x257406083c30222 0x1d3c1cb40c18372)))))) (q (q (q (q (q (w 0x7b64d685188337 0x22a0bdc09302f5 0x3d2082c105041a 0x99c3b241ed83da) (w 0x62616f81888403 0x5ba16fc25f0ad1 0xc2c012416f84c6 0x12ee12f84bc8943)) (q (w 0x147a1e4c8ab0791 0x97c2b044bd81be 0x146612f87348987 0x63228fc2630a49) (w 0x3140e0418d84c6 0xc1605f83048383 0x1dc20bac26702e9 0x16c168452580c6))) (q (q (w 0x96412a89ac8ac3 0x96615487e684ab 0x18ea2b4c4e10e05 0x1c1434f86e90496) (w 0x16064e1869e8497 0x26322d7c4790bb5 0x23da300c80b024a 0xfbc2f446618236)) (q (w 0x17a637486c70dfe 0x1ab2331c3af0da9 0x199e3e8863104a2 0x5d2331c6630d89) (w 0x6843d6466f8052 0x12141fb84050922 0x1b2e00885b08d8b 0x13b431d80c30bf5)))) (q (q (q (w 0x1b3606788bc89db 0x12f2371c72d08c1 0x8a4113801d02a2 0x12f602d835482a3) (w 0xf7a27fc4ff0a2d 0x74c03c473589f2 0x4d4259407980f6 0x15a6062856883a7)) (q (w 0x1ce638180cd0c09 0x1d4e32380d10c09 0x7f44a0853f09dd 0xb40ba453f83f6) (w 0x1840d341758266 0xc941bd8364834f 0xa7c15a82da86f7 0x204448b42b58802))) (q (q (w 0x76c3be42db8c4e 0xd5c1e3847b0a9e 0x186a3b2c247026a 0x18ea3b8c609018a) (w 0xfe435247a7817e 0x10c40747b38d4e 0x1f0609a82008f77 0x1c7a3e8c0d70a4d)) (q (w 0x26bc0fb47d389c2 0xc140ca80228fab 0x14343e983b304a2 0xaf417085850aae) (w 0x1bbc3e7871900fe 0x5ec43d87630172 0x34c320810b007a 0x1c1c4bf850b0bfe))))) (q (q (q (q (w 0x1b7c01286570d72 0x19cc3e886211266 0xc8412f86a504c6 0x1a610780688047) (w 0x65621584bf037d 0xb020dfc0bb11ad 0x103c16a81570a22 0xb0604982ec82af)) (q (w 0xb5637f87771331 0x1bac38789a30db5 0x18e2176c4110816 0xc162e786f705e2) (w 0xefc17d81b311f5 0x8420d9c0410216 0xb94012818f037e 0x4fc076819e8643))) (q (q (w 0x42c4dc81b30306 0xc8406441b38082 0x942a081f90366 0x1c3f841b385ca) (w 0x7dc09389ae8643 0x7d4437841503ea 0x144639682108857 0x5244c3828d0fa9)) (q (w 0x60c07f809d1372 0x27601a85d50216 0x3fe1ac85570ed9 0x9406482e5004a) (w 0x15040fc81bf05ca 0x27616081b3013a 0x240c3db884b125d 0x26b4146837109be)))) (q (q (q (w 0x3d44ea89cb08d2 0x2743e485d90042 0x1040858183030e 0x59c22d4149837e) (w 0x4842d3416785ba 0x10408581830292 0x484104853a8243 0x1a608580690082)) (q (w 0x48634f84410e09 0x7e40a4c0ff0191 0xb9401280690a82 0x1f94004898e80d3) (w 0x138c0348073054e 0x2ec4774069837e 0x6ce0dc834080e7 0x199c06481870a8d))) (q (q (w 0xa9e139876d04ee 0x98c1c185a70c59 0xe3423f85188583 0x138c3d0863a85bb) (w 0x18ec03487be88d3 0xe34324453b89c6 0x1fc259454189be 0x60409588250172)) (q (w 0x66406485eb006e 0x91c1608187031e 0x8aa2a3c4df0c92 0x151c2a0422b89c6) (w 0x151e1af87708a83 0x15042eac0cb09da 0x25d22a0c4e30c76 0x18d20e6c977039a)))))))) (q (q (q (q (q (q (q (w 0x176618387a1116e 0x151a2f5c4e30c76 0x1d8423445478196 0xdba115c22b0c6a) (w 0x15d40fe804f0ba2 0xe541088461061a 0x18cc315863d0a8e 0x137c32484e30c76)) (q (w 0x18dc189853b0c5e 0x442ac82930bd6 0x1e84160822b0016 0x572027c4e30c76) (w 0x18c426f83ab1042 0x13c271863b0a82 0x8442d0836e809f 0x442ac833f08c2))) (q (q (w 0x18dc01a82fb009e 0x1e8418685d90c6a 0x18ac31e85d5060e 0x1924271863b0c66) (w 0x14ec31782c109be 0x61c0c7852a806b 0x279409f87ae809f 0x18c43168209041a)) (q (w 0xd412f82630706 0x47401e83be82bb 0x83601a863f13ca 0x18ec183875d0c69) (w 0x175431d422b89c6 0x13e445242c189c6 0xe43d043838c72 0x18ba1dfc3070c6a)))) (q (q (q (w 0x2e402d806d03c6 0x24c0ad81a1077e 0x14d43c988a50c72 0x1924271863b0a9e) (w 0xae401a81f909be 0x834064415b8456 0x137c0ad876d054e 0xe0a0adc03503f2)) (q (w 0x18ec0ad87f30126 0xd426f864909c6 0x1e2a0adc22b0572 0x1fc3f9820d007a) (w 0xd40ae82c102b6 0x57401a81f90292 0x7e42f241498582 0x97c26f8667006a))) (q (q (w 0x18ec2ea81490c62 0x3ac433403589c6 0x8fc11c86668293 0x5763a7843c82b7) (w 0x27da056c00d0159 0x191a106c191021e 0x4a42214035806a 0x39405c4129856e)) (q (w 0x1b4072c03d0216 0xa9e18887528457 0x236a15bc07f0efd 0x1f2a160c379064a) (w 0x26c437e43258086 0x3c072894286f3 0xc1c12543838b5a 0x168c0da821d09c6))))) (q (q (q (q (w 0x20fc3d6887b040e 0x941c8840700da 0x16c210ec10d0992 0x100435483bf807a) (w 0x107c12f810d043a 0x4441e18774843b 0x107c131821d0cee 0x6e417181b2843b)) (q (w 0x110e13187750cee 0x158c07a81b50f59 0x16b43ce852d001e 0x2702234c783082a) (w 0x72c48344f98006 0x158c0c187ad0397 0x14b43a1800b001e 0x4342d68783082a))) (q (q (w 0xe4420f821d0886 0x3c260842a843b 0xe0c3ba8433085a 0x444103821d090a) (w 0x105408889fe882b 0x10ae08881f4882b 0xda2216c00300e2 0x7d4214836706ba)) (q (w 0x27121b4c00300e2 0xae433c84650f0a 0x160c2e9810909aa 0x68424885c10b76) (w 0xfdc215811103ee 0x101c31683b30fae 0x1dd41b486690636 0xe442648485082a)))) (q (q (q (w 0xda6036821d04c6 0x61c355828302fd 0x1b142e1855704f2 0x199c010811f0636) (w 0x1b410381f904be 0xefc2648485080e 0xda408684f90116 0x8742428415080e)) (q (w 0xe0a08fc261113e 0x4341df83c3080e 0x43401e87c8843b 0x250c200846884f3) (w 0x22213cc21d04f2 0x4454805d057e 0x1b643c6831b03d2 0x2cc33b80bb01a6))) (q (q (w 0x25c012825f094a 0xeb4306864b0cca 0x98c3348775011a 0x9e4216800180da) (w 0x15f202ec41f023e 0x98c3ba866d011a 0x7a601e890a8113 0x22410e869f01a6)) (q (w 0x47c20f805d075e 0x19840e5405d84be 0x74208fc5a703ee 0x8ac44f41cb81b2) (w 0x3640f541f784c2 0x47e0bb811e83d7 0x1aaa10ec3070049 0x8ea13cc1f704be)))))) (q (q (q (q (q (w 0x14343d4809b00ea 0xf7405185850afe 0x138c13c40758636 0x97c0fb821d0d3e) (w 0x81c4f882ce8137 0x1b62051c09b04c6 0x28c06b80d51182 0x28e04d8263004a)) (q (w 0x6b405c803108a5 0x6b604d8263004a 0x98c16784cb0ced 0x167428441f78eea) (w 0xb8c2ef80f70cd2 0x110c2c8887b07ee 0x19cc01283910cee 0x1fc3eb862d00ba))) (q (q (w 0x13243ba81ad00da 0x9e6131809b059e 0x1d6012829700e9 0x1d433480030b65) (w 0x2fc0d6807f04f2 0x1f5c1d980a30c1a 0x19cc16784c90c5a 0x26c3ba805d04c6)) (q (w 0x19a410c877a80bb 0x7dc2428263059e 0xb3c1d7808880eb 0x402e82630136) (w 0x17404680750696 0x98c04d82cf0eea 0x1cd436340018722 0x17243a4405d8dfe)))) (q (q (q (w 0xf4449b848700eb 0x21042338013089a 0x1a6c1ac8501087a 0x1d2044c25f048e) (w 0x120a03ac25f126e 0xf4404484871066 0x21042db8013089a 0xcec1ac8501087a)) (q (w 0xb5c12f82470d36 0x23c2009c4670a32 0x7f416b8013055e 0x10f42db877d0906) (w 0x1a6c19d83590aae 0x119c28c825f048e 0xc043da86d28027 0x22449b80c90256))) (q (q (w 0x19740098187031e 0x1a6c19d87110d7e 0x119c28c825f048e 0xada044c6ab0e46) (w 0x78c217809b80b6 0x2240fd81a3053a 0x97c1ac853d0aae 0x602044c6ab048e)) (q (w 0x1182051c12b006e 0x61c0e8825f0176 0x88c03f86050146 0x1c0a051c8030d56) (w 0x118432380cd1302 0x61c01e825f0986 0x200c09580a30a6e 0x28e355822300fe))))) (q (q (q (q (w 0x6b6087803d0309 0x86620281f7828a 0x98433b822b0d21 0x88e12f86a904c6) (w 0x1b4213cc091127d 0xfb4183869100d2 0x1c9c3128677031e 0x62c10182108507)) (q (w 0x1c9c14185288407 0x18c059428386be 0x15ec1888700855f 0x16c2141c2830c06) (w 0x1792003c00d000e 0x71c2f242b783fe 0xb5e49b85d10d36 0x88c033829d0d51))) (q (q (w 0x26f2033c5730506 0x72423387210432 0xa0c38786bd061a 0x1ca44a686a90ba6) (w 0x15cc11183570a9e 0x1c8210cc3e5055a 0xae44ba823913e6 0xeac26680550122)) (q (w 0x864459833f0de6 0x9444a686450d52 0xd5c2a782830e52 0x118411f83971082) (w 0x1c9a02ac5730446 0x15602a821989be 0xc4436889710c05 0x1aa2171c283060e)))) (q (q (q (w 0x26f434881fb00ea 0x1c6c390810d00ce 0x10a40958423089e 0x60c0c082b901ee) (w 0x180c149803b05f2 0x11fc24082e30da2 0x86439483070622 0x1c3c32d8055030e)) (q (w 0x153c1ad84fb0506 0x88c1cb884106ae 0x49408d84308077 0xee01d858680ab) (w 0x1d3c48e847d08f5 0x1c40724067872e 0x4960cc83f08237 0xea10cc4e30c4d))) (q (q (w 0xfac0aa42238b2a 0x14412d82e882ab 0xc0c17f83e90a66 0xa5c18a87910b06) (w 0x16c12f815480a3 0xdc04680b70b02 0xe6c30d877103a2 0x15b402841558176)) (q (w 0x182c0aa860d0f22 0x14630d861d0c26 0x185c0aac0bb11a5 0xe6a028c39b00a2) (w 0x12ca12dc0bb11a6 0x4cc043843b04da 0x27bc4e1402d805a 0x1874309860b005a))))))) (q (q (q (q (q (q (w 0x16543e4402d8176 0xdc04680b7001a 0x156c016860d03a2 0x182c149829505fe) (w 0xec18e80bb0c3a 0x5c050402d8636 0x21e15f82e907d2 0xc0c17f83eb0e7d)) (q (w 0x15d42c1802d010e 0x107c1ac83950ada 0x1dc430e860b0c1e 0x144310839b0c36) (w 0xb42016c25b0c2e 0x16c1ca857507d6 0x107c46980b30c2e 0x185a028c0bb11de))) (q (q (w 0xf9c46980b70ac2 0x107c1ca807d0aea 0x1fc01880bb11de 0x186c477802d00a2) (w 0x2432016c0bb0736 0xe6c01686150072 0x5ac113402d8176 0x1862028c1a91086)) (q (w 0x1dc405d802d077a 0x5ae1b88214810f 0x1bd210ac8530d0d 0x2e212dc23b0636) (w 0x16fc29842839222 0x1f42e98488852b 0x271a15fc357085e 0x17c04342e3871e)))) (q (q (q (w 0x94e12989ac85f3 0x4540d481fb02a1 0xbfe3e2803a822b 0xea180c3290075) (w 0x6dc01d41b5836a 0xc0e24e803a836f 0x101a18ac4010075 0x125401d431d890a)) (q (w 0xd2e24c803a8653 0xea193c3270075 0x121420241b98372 0xdc6442803a86d3) (w 0xea1c8c55f0075 0x246c01d43bf90f6 0xf7639e803a8787 0xea1f2c95d0075))) (q (q (w 0x26ac01d43e78eb6 0xfc6480803a87d7 0xea200c4af0075 0x154c01d4345868a) (w 0x101e467803a880b 0xea20ac49f0075 0x24c401d4429900e 0x10b6430803a8857)) (q (w 0xea218c9db0075 0x11dc01d43418682 0x113e4bd803a8887 0xf2209cc1390075) (w 0x12142eb43c9890a 0x626242818888a7 0xc62234c485096d 0x12c01d4319890a))))) (q (q (q (q (w 0xf4e1e9803a8097 0xcb223bc8170075 0x166c01d432d890a 0x306060803a8903) (w 0xea0f6c1ed0075 0x12140de4487894a 0xd76242835c837b 0xea125c24b0075)) (q (w 0x1ee401d414b8296 0x45e08b803a8913 0xbb215ac2b50075 0x12141c142ed890a) (w 0xdee1bd803a8707 0xea160c2c10075 0xe64125403b8366 0x1f1c2a4869f012e))) (q (q (w 0x1ba400083930f62 0x440d41b38e0a 0x4382424b9026 0xc4c03e43998dd2) (w 0xcfc1b587f706ca 0x11c3f684858bd2 0x4ac12580bb033e 0x11c0918484808f)) (q (w 0x60c2d8812b027e 0x2dc05d807f030a 0x138c05487dd00de 0x46c01e84df0496) (w 0x1ba2023c99b0126 0x2ec091c33f00fa 0x217c1b583130496 0x1f7402380110ace)))) (q (q (q (w 0x1fc05484df09c6 0x1bc05b899b0126 0x7b2023c03d0236 0x100c09f82330862) (w 0xc0a0f6c8350a6e 0x92e11a825509ae 0x1fc18982610245 0xdac08d889f0176)) (q (w 0xf403780b707e6 0x159c4cd809310be 0x58c26c41238022 0x6dc24b841901ea) (w 0x7b40bb824b0462 0xd7409183ab0fba 0x4042b3885f07e6 0x24c054810f0022))) (q (q (w 0xf403780b71336 0x248c3814101808e 0xf7c3694123806a 0x160c37a87e90e46) (w 0x984091807f072a 0x48c3c383428247 0x16c40c383570a9e 0x11c13081010306)) (q (w 0x266c04980a9113e 0xf403780b70176 0x274416a40478236 0x40632882108153) (w 0x46e1cb83f903dd 0x19ec06480010cd5 0x1a94487867c8247 0xc3c09d41638d4e)))))) (q (q (q (q (q (w 0xb6065802c8277 0xd520bbc5c5066d 0x6a42c941ed8352 0x8c606b865083df) (w 0x1b72125c3151379 0xcc106810f07ee 0x28e0518226866f 0x1c721aec5690c8d)) (q (w 0x7821b5c6ab0f82 0x32c3d340fd81fa 0x30c32343f3810e 0x13b427180c38c0a) (w 0x2ec059808d06be 0xc5c19d83da8833 0x121644180f4862f 0x9ac095899303c1))) (q (q (w 0xd6c3c785170e8e 0x12560d483930a92 0x17a20d9c1b30c75 0x1e6419f43998732) (w 0x12660a2831c892f 0x12763d682330e65 0x14c224fc5b10639 0x5403d44a58486)) (q (w 0x12be27f850e802b 0x17a225bc8810d8d 0xf6224bc7dd092e 0xc7410644c18636) (w 0x130e45c84df03ee 0x150a265c5e30729 0x106224cc6c30932 0x148c230865100c6)))) (q (q (q (w 0x8fc20cc81d030e 0x107c20c44cd883e 0x12d42d5825a8833 0x194434983550342) (w 0x18c010835b0f52 0x96e0fb831d083e 0xc141c782bd0de9 0x24c04680bb0e46)) (q (w 0x1f1c05c80b700fe 0x16c12d43058726 0x7dc20f8021060a 0x10640878183030e) (w 0x130c01e8499099a 0xfcc049849684b7 0x22b42b8897f0172 0x10cc095819f001e))) (q (q (w 0x107c24c81850306 0x7dc087831d025e 0x4be01e84c304b6 0x4bc086849f0705) (w 0x49c245410d807a 0x2e43f9817d020e 0x19c4064806d137e 0x4340918093059e)) (q (w 0x119c08d41078986 0x49e10e86fa821b 0x5f412f817b0d45 0x3c407980ed067a) (w 0x42708716825f 0x6093812f0dda 0x322093c4e30e25 0x1dfa097c70d0f2e))))) (q (q (q (q (w 0xf04424417b80b6 0x6843a2845c82fb 0x87648182b283ef 0x32c34583ad0c3d) (w 0x118431f81a900fe 0x1bec25d83c703a6 0x74e00080c9024e 0x742167c4df0e25)) (q (w 0x33431f8935011e 0x3cc07680bb018a 0xc1609386fb01e2 0xace09382b30df5) (w 0x195420482d713bd 0x49c37d80010d6e 0x87438642d7832e 0x25341d786ed05ae))) (q (q (w 0x1bec146841305ba 0xb3c3db86a3024e 0x87607980f101da 0x1bb41d783a5057d) (w 0x91c00080370d9a 0x187c05d82cf0f6e 0x24d4062863f0196 0xf342a7821d019a)) (q (w 0x3b409386fb0d46 0x25e215fc0f301e2 0x1c3420b80f10826 0xafc064818f03a6) (w 0xb3c3db82470002 0x1a8c07880f301da 0x2ec01e88bc83a7 0x6841e380c9043a)))) (q (q (q (w 0x153c376863f0912 0x162c1ab83af0772 0x91c09386fb0002 0x3cc07682cf0f6e) (w 0x8760e986a301e2 0x87438681f70911 0x1edc20b841303a6 0x3c407980ed059e)) (q (w 0x71c09d41d38d46 0x195420485e508c2 0x1edc1da80010d6e 0x1bec07980f101da) (w 0x1a6c18282cf024e 0x105c20987970e1a 0xebc37681d30002 0x3c407682cf0f6e))) (q (q (w 0x71e09386fb01e6 0x32426280bb0779 0xebc3768001038e 0xb3c3db83b90c7e) (w 0x1bec07980f101da 0x16405341c7824e 0xe2c13c80cf004e 0xa3c14680f101e6)) (q (w 0x18fc0e3823f0122 0x1edc1d783b90dda 0x49c37d83ab059e 0x3b407980f103a6) (w 0x162c262812e804f 0x31416787b704a2 0x3b420b84130c7e 0x1bec00080f101e6))))))))) (q (q (q (q (q (q (q (q (w 0x601381d3024e 0xacc00088bb0bf9 0x609386fb03a6 0x9e1ce83110009) (w 0xe12048c0010521 0x41e140ed8002 0x3ce00080f481e3 0xe2207ac0011289)) (q (w 0x41f341278002 0x71e0008344825f 0x10b20e9c0011369 0x41e941f78002) (w 0x5660008158843b 0x121208fc001023d 0xcec22440018002 0x1a6c2c585e508c2))) (q (q (w 0x8240e9808a84f3 0x4d42f740ef81de 0x97c140827d07ea 0x3d439d42098d2e) (w 0x9fc140883c851b 0xa4644b86b2851f 0xace13f827d0b51 0x9fc13e844705c1)) (q (w 0xa0413d8826857f 0x1b0426f86be859f 0x9f41cb88410896 0x1ad216bc2670502) (w 0xf2c415430589c6 0xc1c35986af09fa 0x138c36086b50566 0x160c24881a109be)))) (q (q (q (w 0xd641ca85bf0a5e 0x99c13f828106b6 0xb5c35d818f0d7e 0x54c47442b38cca) (w 0xbfc0a180f28677 0x10d421f848308ca 0x1afc46883150802 0x99c0c783570b6a)) (q (w 0xcf635d83150cca 0x66e35c819b059d 0x99c16b82b3067a 0x4ac04042b38cca) (w 0x1fc43f85f285af 0xb84014802b0d6a 0x15ac2c182e9060e 0x9ec3598397072a))) (q (q (w 0xb3a19ec27f04fa 0xfac18a86b902ba 0x199413381d9067a 0xacc10486bb0d2e) (w 0xa3e2ee828e82bb 0x1a5c332826702ba 0x99c147415d8566 0xcf615986970cca)) (q (w 0xac35a87790be5 0x16c17483070052 0x9ec1cb84cb0ad6 0x1994133827f04fa) (w 0xe520aec15d0d62 0xd162ba866504ce 0x99c0cd83150ea9 0xcf40ae86af0cca))))) (q (q (q (q (w 0x66e15982090d76 0x146c359895705c1 0x160c16786b9062a 0x35c21e83950e9e) (w 0x137402d805f0c26 0xd1435d819b0d62 0x9fc13e8209067a 0xacc34b866504ce)) (q (w 0x1b020cdc15d0d5e 0xc5426f851b0522 0xd6c27d82cf0d72 0x1994133827f04fa) (w 0x1aec19e815d0d5e 0x1ad435f82b30412 0x66e3f4815d8336 0x132c2c1805b057d))) (q (q (w 0x9413f827b072a 0x66c35886b305ca 0x16c265420982ba 0x9413f827b0f86) (w 0x5740cd86b105ca 0x77405d82de84cf 0x155c02d8425016e 0xd6c1ac84cb09f6)) (q (w 0x23c04986330d2e 0x9ec021820904ce 0x57435c827f0502 0x66c35882e5004a) (w 0x77612f828e8337 0x1abc18383050d7d 0x3ca0cdc19b0413 0x51421887410c02)))) (q (q (q (w 0x1aba125c3150496 0x138435a83070d86 0xa3e130839484cf 0x1b0a148c1450d85) (w 0xa4435d85ef0256 0x66c130828104fa 0x77434b429182ba 0x138c35f41dd8522)) (q (w 0x7760ee82088523 0x1fc04189810c65 0x20e13f827d05c2 0x16c02f87df0c25) (w 0x1acc1f586b109ba 0xa3c2c185750106 0x7741258697062a 0x20e0ec815d0336))) (q (q (w 0x77418a854302b9 0x20c35a41dd8336 0x1abc17483070052 0x15b413e827b03ba) (w 0x99c3604083851e 0xe5c09588410896 0x66c04186bb0bde 0x9840ae828104fa)) (q (w 0x19fc03486be8107 0x1ad418386af0106 0x3440e840838522 0x3bc08280f282bb) (w 0xa1c19580f081df 0x138c0ca812f0ace 0x4162708223062a 0x11e4074801112b5)))))) (q (q (q (q (q (w 0x41404082ff062a 0x4627084e3062a 0x414271854d01e1 0xaa42ed408189c2) (w 0x41418a80810516 0x138414583f0820b 0x204008810508ae 0x206129821c8023)) (q (w 0x2e2082c66307ad 0x25b407941958062 0x66e0a287510f16 0x2960b580a5067d) (w 0xd520b5c7ab0d0d 0x4ea0eec61b00be 0xc54202413b8106 0xf7425f812e8413))) (q (q (w 0x4be49282ab056a 0x94e19f83b10fed 0xe5c3cd89d902e5 0x260c3234267831e) (w 0x1cac22085a50d56 0x99c014873109c2 0x19f2133c3570a9e 0x1dd4130825f03d2)) (q (w 0x7a40f5802483d3 0x97c012837f04be 0x114c004877a83d3 0x7a403881f507ca) (w 0x7ae3de81e880e3 0xc6c2de87410ce9 0x6840f581230cd6 0x1b40f8895303a6)))) (q (q (q (w 0x19a40f4802501ee 0xda4131867300e2 0x7a2038c08b13d2 0x1b43b5807107ca) (w 0x1b407281e880e3 0x11dc4e286788117 0x106c001803b0806 0x7a4131812300e2)) (q (w 0x98c482875681cb 0x81c34181d3817e 0x13843c641eb80e2 0x7d603882070006) (w 0x19ac31680e503d6 0x1fc131808b0246 0x3960f4808d0126 0x19ac31681f503a5))) (q (q (w 0x81c13186830246 0x234049807f00e2 0x255437e412383d2 0x190401182bd017e) (w 0x127438c86210dde 0x94036803d0ec6 0x24c03f8071040e 0xde20e9c1e9011a)) (q (w 0xf40e9849d0046 0x81c0f4812300da 0x19ca011c0e500e2 0x1b41df83a90222) (w 0x98c07280230372 0x1c4001802103d2 0x19b406c85ec8007 0x98c01283070942))))) (q (q (q (q (w 0x22c03680030166 0x5e42bc4003883e 0x22641ba82e905c2 0xde436f40238106) (w 0x341558222804b 0xc44b4071825e 0xf540ef823a8117 0xc1c940e58006)) (q (w 0x4be00182b68247 0xcfa0bcc00306ad 0xc2e341d38006 0x5ce001817283bf) (w 0x9da0b8c00302e1 0xc13a41e98006 0x7d6001827083d7 0x7920f1c00303c5))) (q (q (w 0xc13941e58006 0x78600181e0840f 0xbc20f3c00303cd 0x20c3ff42238006) (w 0x97e001889a8477 0xd52130c0031165 0xc1ac42638006 0x9ce001835a84e3)) (q (w 0xe5a13ac0030729 0xc44a42778006 0x9f604184f284f7 0x139a13fc08309e9) (w 0x20c27542818106 0x72604181c8850f 0x1632145c08308dd 0xc064428f8006)))) (q (q (q (w 0xa4600183da8193 0x126a155c00307c1 0x20c3a642b38006 0xc04189a8856b) (w 0xafe041841c856f 0x1fea167c00308c1 0xc23942e18106 0xbc6001847a85d3)) (q (w 0x136a042c0830109 0x20c0e042ff8006 0xc1600183428383 0x84203ec00300f9) (w 0x20c21d42118006 0xcf6041836e8657 0x1e0219fc0030bdd 0xc24743438006))) (q (q (w 0xd5600186e2868b 0x69a1abc0030bc9 0xc29f41a78006 0x80e001820286b3) (w 0x3fa02ec00300b9 0xc28840ff8006 0x4e041801286b7 0x13a16dc00305b5)) (q (w 0xc3b2404f8006 0xdd6001855886df 0x1b92033c00300cd 0xc1b040838106) (w 0xde600184bc86c3 0x402199c0030665 0xc08641018006 0xdfe00184ca821b))))))) (q (q (q (q (q (q (w 0x12520f6c00303d9 0xc2c543838006 0x46e001811a870b 0x3f21c4c0030a45) (w 0xc18b40fd8006 0x9e60018278862f 0x5aa052c0030149 0xc0ee416b8006)) (q (w 0x94e001825283bb 0x792001c00304cd 0x60a133c2710a7a 0xb21c9c0c9030e) (w 0x11c12d402d87c6 0xb3c0cc860484b7 0xc0618083a2872b 0xd5a1cbc7c90191))) (q (q (w 0x278c38243a5847e 0xaf615e86d48753 0x1b405c882b0129 0x7411443ad807e) (w 0x244c04f43b5844e 0x15542b7858f05a2 0xa04277409f8a9e 0xdc02185f485a3)) (q (w 0xee618a8428806f 0x140405e826b044d 0x6a413982710f1e 0xf0e29e82708783) (w 0x322033c0670235 0x1044277425984b2 0x4b4099848d0502 0xb821e5c0df0352)))) (q (q (q (w 0x8a4259812d0266 0x792114c2710a02 0xf0c0f042e18a72 0x3dc0f343c38342) (w 0xa7e14f8090879b 0x9c215ac2b501cd 0xa9637f869f054a 0xf4e30380cd0e09)) (q (w 0xc4037896b0f3d 0x1bf2005c03f0016 0x2da018c5ff019a 0x2e03780bb0016) (w 0x86427180c70c09 0x2e00581550736 0xdba063c66709a5 0x2243954155831e))) (q (q (w 0x134c13581ec8113 0x86606888d283db 0x792133c1ff04cd 0xd7c14c436f83fe) (w 0xa661f181938326 0x78a1eac0431219 0x7c19f43d78a7a 0x4fc064401d803a)) (q (w 0x9614b8024803f 0x32209fc7510191 0x91c09741038206 0x83610680c887b7) (w 0x8720cdc19b0191 0x322040c08104ae 0xc6c34e424b8496 0x9a408a42578352))))) (q (q (q (q (w 0x153c1c6829d022b 0xf76091854902f2 0x91c13c43e18882 0x194c37c87050dfe) (w 0xcfe19f872287c7 0x3f2009c0750025 0x9fc2cc40fd8956 0x604064427f87fe)) (q (w 0xf9e0c781728303 0x145a1f5c1a10681 0xfc6349872b048e 0x14821fac985089d) (w 0xf7436a427d84fa 0x1a4c1f0872a880b 0x7e410844098e22 0xee619383b88827))) (q (q (w 0x1b5220bc0dd02dd 0x17437444198882 0x4c4235844c80bb 0x6d60da89188263) (w 0x32220ec12b009d 0x81406440338066 0x104420784d0840b 0x3b442c8090883f)) (q (w 0x1c7410986f481db 0x2842a584d48427 0x7f40cb81e88143 0x1c2c1ee8724832f) (w 0x10a61e8871e83d3 0x38c32c83b70cbd 0xc8c14f43b781be 0x71a14fc36506ce)))) (q (q (q (w 0xa6415241c78536 0xc4c1d342998ee6 0xa9615c82e88537 0x2732071c0e304fd) (w 0x8ec033427f860e 0x79c21c81ab034a 0x1a9435080fb02c6 0x13ec3c786a70cfa)) (q (w 0xc84076406784e6 0xbc143850681db 0x10c1e287c8834b 0x22e18d808a8087) (w 0x16240ba81a701c5 0x9c429e844501f6 0x2da071c27309f6 0x1e7a056c0ad0322))) (q (q (w 0x218c28d417586be 0x218c06441918592 0xba61fd8490850f 0xc8e31484c10ded) (w 0x1e221d3c1bb0605 0x50406443c5812a 0x5160a280c88283 0x322085c10b0191)) (q (w 0x43c06440418082 0xf601e80c8821f 0x3220bfc17f0191 0x5a40a341838306) (w 0x6160c280c8828f 0x3220cec19d0191 0x5a4256442d908a 0x10ee0b489468863)))))) (q (q (q (q (q (w 0x57a21ec7cd0191 0x1fa4064415f82d2 0x11263f380c8888f 0x322226c5270191) (w 0xc24064444f8a6e 0x114e2d880c88613 0x32222bc7c30191 0x2094064445d8b4e)) (q (w 0x11964bf80c888c3 0x322235c16912f1 0x5a418c446f9372 0x87610e80c88633) (w 0x3221e7c3cf0191 0x25d406441d183a2 0x11de4bb80c888e7 0x32223dc7b50191))) (q (q (w 0x22b406444838f12 0x122629280c8890b 0x3221aac16906a9 0x1b2c064448b9046) (w 0x5a60b4835a891f 0x3221adc81f0191 0x47c06444958f76 0x125e4de80c8823f)) (q (w 0x3220e6c1cd0191 0x974064422b8456 0x1e00380c884bb 0x3220e5c1cb0191) (w 0xe0c0644337866e 0x600080c88707 0x322192c3250191 0x6b406444998a86)))) (q (q (q (w 0x11e02380c8835b 0x32212dc25b0191 0x57406440818102 0x126e28580c882bb) (w 0x3221eac3d50191 0x13c40644037806e 0x10e02180c8893b 0x32224fc9650191)) (q (w 0x2c01040c9878a 0xfdc4738314878b 0xf2e1e582268943 0x210c10880f70725) (w 0x20421c9c2710a7a 0x12ae02083930b9a 0x642828311005d 0x640d244ad86b2))) (q (q (w 0x3ec2498201034e 0x12fe019879e897b 0x130605d844d0b01 0x6643a98461016d) (w 0x10410882df030e 0x1bd216fc1790a9e 0x173432381c1093a 0x1c4432e82df1022)) (q (w 0x32c1af808685bf 0x1c0c35582df0e72 0xbc429784ac85bf 0x63c07f82710926) (w 0x12b6388865d05ca 0x2ec065859f010d 0x1c7416f89d9095a 0xb7e0ec86ab0e06))))) (q (q (q (q (w 0x2ec065844d010d 0xb7e16f8730895b 0x3b6162837b01d9 0x1fc112866f0161) (w 0x2ec22640b18452 0x8a6067844c844b 0x78402d818b0161 0x9c429e81e50712)) (q (w 0xdee09981a48163 0x1132261c4e105bd 0x118423244cb81ae 0xe601c877888c3) (w 0xa741b082310899 0x91c0bc854f03b2 0x664230860486c3 0x11344084461830e))) (q (q (w 0xd8405d84610efa 0xa021b0c1790a9e 0xf141ac8461834e 0x5bc22083330266) (w 0x1cac123836113b2 0x153c297853d0986 0xb7c0ec817904e2 0xb7e388865d0d56)) (q (w 0x1214308436189be 0x3dc0f2805b00be 0x61c0cc81830be2 0x130e138853d0422) (w 0x8040d380df056d 0x6419d42b781f6 0x193435284930402 0xadc32b85308677)))) (q (q (q (w 0x71419d81a90486 0x63c262819701fe 0x14f429781790a9e 0x133613985bf04e2) (w 0x102e208840b0919 0x54c09e804d04f9 0x7840f2801901be 0x3ec24982011086)) (q (w 0x90407c8530827b 0x195c0d482431086 0x63c199813d0d4a 0x63c09e833284fb) (w 0x66401985f0827b 0xcea208c2110986 0x63c262819703f6 0x5e42a786a101fe))) (q (q (w 0x118219dc2710a5e 0x4b429884ef01f6 0x7ec1da822701be 0xf1413e826b03fa) (w 0x265a230c1a90816 0xc4c2118345086a 0x16c1b383650526 0x13ec138853d03ce)) (q (w 0x8642f8434584e6 0x84431880210332 0x5e42a7825f0822 0x32606a80c886cb) (w 0x15142e681910fc6 0x1ab41b281ff0c22 0x6461b483610d3e 0x18a416785cd0ccd)))))))) (q (q (q (q (q (q (q (w 0xe4c1ee811503fe 0xd8422283678082 0x16fc20582710a02 0x10460c881a904e6) (w 0x102c20883dd0561 0xd8422282730b7e 0xd120c8c1910352 0x3ec1a2c021070e)) (q (w 0x7e438f84cd0c52 0x153c07f84410a06 0x9cc2df840b02f2 0x64419d83878352) (w 0x6461b082df088a 0xe0a208c2b91029 0x104241838380fe 0xf405a44238176))) (q (q (w 0x91c269807f086b 0xd8426084ad0e0a 0x52241c1910176 0x563af812700c6) (w 0x7e424980290a8a 0x33409e818f0be2 0x111434f86a50b02 0x5e42a781910176)) (q (w 0x120c138853d0a5e 0x153c230413d85be 0x140429e852f02f2 0x118613985bf04e2) (w 0xa042cc831f05d1 0x3ec174c4f709de 0x98c0f381fd03f6 0x37c096807f02f6)))) (q (q (q (w 0x91c1e884d3076a 0x4f40d4840b08c2 0x9cc29e85010b7e 0x6441e2848304e2) (w 0x4f616f84e3088a 0xd640d383b50501 0x17fc1af862082f7 0x11f42cc83ff0842)) (q (w 0x11140cc8075126e 0x91c20f827309f6 0x3840ed81790ba6 0x107c0fe81fb02a2) (w 0x91c1ed838d053a 0x111424e82b1065e 0x174c2a7813d06c2 0x646138850102f2))) (q (q (w 0x7fc30885cd0191 0x1a7c35683650fc6 0x292064c19106c2 0xd41ea85cd01a2) (w 0x1bdc22381c10042 0x29632f87150e0a 0x4ac259807f10ad 0xe340c3847b0306)) (q (w 0x10406480a5048e 0x1d2052c19106c2 0x107c1c6807588fe 0x3840bc85d3048e) (w 0x107c0fe81fb02a2 0xac4123838d053a 0x174c28080a5065e 0x11140bc82710a9e))))) (q (q (q (q (w 0xbda052c13d06c2 0x63c41384930526 0x3b413984fb0e3e 0x79c1ff802100b6) (w 0x18a41108515056e 0x13140cb835903f6 0x3ec0b780ff0a06 0x197c38a871f031e)) (q (w 0x14bc0bc854f088a 0x32622082710a7a 0x324070c4410bed 0x111405281210676) (w 0xb7c271813d06c2 0xfcc01988bc814b 0x32605d844d0736 0x1c1437b82250059))) (q (q (w 0x79407b8374805b 0xe6c0ff80330efa 0x6cc114808705f2 0x1304064802d095a) (w 0x153c05283c506c2 0x3b6138853d02f2 0x54638f80e30da9 0x6940f0804d03c9)) (q (w 0x6400a81f9009b 0x17c4400816f02e6 0x160406680fb031e 0x2ec326869f0d4a) (w 0xb7c138853d0a5e 0x5605282e501da 0x1c7c0c780cd0979 0x14bc1e2865f0e0a)))) (q (q (q (w 0x6617282710a7a 0x80424980df06f5 0x3ec0d380b104de 0x14f429783c50176) (w 0xd7c01840b184e2 0x33406580870162 0x64123841f05ca 0xa02018c1790ba6)) (q (w 0x69c0b783590266 0xc432980050666 0x5400c8247083e 0x2941e281d906c2) (w 0x14bc0bc85d30a9e 0x5607682710a7a 0x38c0584019865e 0x107c0668349078a))) (q (q (w 0xc60bc85d3048e 0xc437e80e30d8d 0x3b400a801902a2 0x2941e2813d06c2) (w 0xd9a00ac2df09c6 0x6a420582710a02 0xf5a00cc2730b7e 0x18a42bb81ff00be)) (q (w 0x73c25740318646 0xc42e686670c92 0x6a438286f70636 0x102c20240318d5a) (w 0x2960d482730b7e 0x2c61c683ed0c51 0x1c0c08a84bb0c8d 0x16fc17684ab0726)))))) (q (q (q (q (q (w 0x111413882730a02 0xc94355849d0082 0x5743cf40e3802a 0x38e071873081db) (w 0x138435581d90811 0xef2071c0e3088a 0x37407e411581a6 0x210c12182410226)) (q (w 0x9c429e83570422 0x6a413985bf0816 0xcc1c181d081fb 0x38c26080bb0e72) (w 0x2ec02d849a8227 0x4cc04281ec8267 0x1bd447383fb0b2e 0x106c22281150cba))) (q (q (w 0x45613985bf078a 0x30c1f8807f0395 0x9c4280811506ba 0x44c071801503b2) (w 0x90c14a40e38d56 0x131413981fd03f6 0x197438880ff0882 0x38c00a841b088a)) (q (w 0xcaa089c6ab0352 0x10bc3a3826d02da 0x102c06e877f00fe 0x16fc02d80611086) (w 0x9c413982630a7a 0x1df206ec1a9078a 0x155c29e850100a2 0x4b41744051848e)))) (q (q (q (w 0x16fc11383b5022b 0x9ac0fe81fb0a02 0x6a406e827104e6 0xf14355865d0e22) (w 0x5420d84450226 0xfc18c40e381c6 0x4b618a820c8227 0x3fc099c0e3002a)) (q (w 0x90c2388118827b 0x13142da830d02a3 0x63c388865d02f2 0x1c0c09e81fd03f6) (w 0x132420d84450d56 0x4f627080150266 0x4b435584410e55 0x4f600a80e3027a))) (q (q (w 0x23420b6c1bb0411 0x3ca094c3150252 0x1ec03c8217023a 0x4a409e80bb00c6) (w 0x1e60ec801501c6 0x3a42358139074d 0xc5403c895b01d6 0x76400a80e30266)) (q (w 0x71c38180cb010e 0x54071813d0016 0x15c0b6407989c2 0x21c323838903f2) (w 0x63c06580c5048e 0x4a435587030e56 0x71c03c812d0176 0x76400a813d0016))))) (q (q (q (q (w 0xe7c450405781c6 0x441dc80f102be 0x2ec03c812d00ae 0x7640718315027a) (w 0x95c1484057802a 0x1e613985bf091a 0x199a03dc4df00ad 0x1d1c113807f01da)) (q (w 0x4ac2f0832f0352 0x9c4280807b1312 0x38e03d847908d6 0xb1c1e4843b079d) (w 0x1f82071c01501c6 0x6a43a3849100fe 0xd8a074c2730b7e 0x128c18984c7084e))) (q (q (w 0x2f4246849103f2 0x9c429e83f70352 0xcbc05ec2730b7e 0xa7c02d828d01c6) (w 0x3b600a805701ea 0xfdc095845901d1 0x127419781ad01d3 0x51c22f40f1802a)) (q (w 0x384090411d8592 0x7ec0fe83ca81c3 0x9c428080dd04d6 0x3840d482730b7e) (w 0xcbc0d48491063e 0x9cc2df80f1023a 0x8407183f700f6 0x1ec23c80ed01c3)))) (q (q (q (w 0xb1c3ac80e081db 0xcba070c01501da 0x38c22f80e101d2 0x52070c0ed058e) (w 0x38c0708455035a 0x12440d4854481d3 0xc4c09082730b7e 0x6244ac800b12c6)) (q (w 0x1ec00a80e901c2 0x38607680e307ee 0x1a7c356808b0d39 0x1ec22280188117) (w 0x109c17940198846 0x56403c84a3098e 0x116c30883f7024e 0x22c18d82b907b2))) (q (q (w 0x15d400c869f0d3a 0x1ec23c80e104ea 0x15c00a828d0042 0x3d44e980bc8033) (w 0x6a41fb84910626 0x1bda03cc2730b7e 0x1e4010831b07ba 0x5422283f70922)) (q (w 0x9cc2df840b00f6 0x1ec2d780570352 0x1e600c80e1065e 0x176c25084ad0dd1) (w 0x9cc2df83c5002a 0x130403d847901c2 0xa1a00cc01900f2 0xb9a03cc019058a))))))) (q (q (q (q (q (w 0x2942df840b07ba 0xcbc045c1a904e6 0x10ba052c07b088a 0x91c144815d00fe) (w 0x2f637b86e9050a 0x128401682d707a1 0xf1413985bf017a 0x29426080e38352)) (q (w 0x1ec00a801900f2 0x230c00a401981c2 0x65c0fd84a480f3 0x102c32f80ff098a) (w 0x37c08a40a58352 0x7ec0fe8227076a 0x16fc20580dd04d6 0xf1413882730a02))) (q (q (w 0x110405240e18352 0x5420d8445065e 0x16fc0bc854f00f6 0xcba052c07904e6) (w 0x1e405280e181c2 0x5420d84450032 0x296164849e8033 0x17dc22084450115)) (q (w 0x22e03d8079065e 0x22c37c83e10e09 0x1e403d8445065e 0x5408980a48117) (w 0x89c06f82e8814b 0x7ec0fe83b50816 0x37428085bf04d6 0x1114064827104e6)))) (q (q (q (w 0x106c19781a9078a 0x540458019029e 0x128420840a5814a 0xebc18d84d50212) (w 0x174c2c185bf048e 0x9d4139802d017a 0xb60d483c502f2 0x16fc16584a108c5)) (q (w 0xb4374827301c6 0x1ec00a81410982 0x29404583c50032 0x106c22280e100f2) (w 0x138c03c808b002a 0xc5424c401980ae 0xdb41458118805b 0x93c0fe830f0b6a))) (q (q (w 0x3fc0bc8261049a 0x1ab434e818f098a 0x15c26f841b0c9a 0x9040a84079802a) (w 0x131407f8197061a 0x153c32f8715031e 0x1ee22081790b6a 0x1c4010812100f2)) (q (w 0x106c22285e1005a 0x6400a805709be 0xd6a038c32f005b 0xc54158838d030e) (w 0x5402b807109be 0x1512038c02d0032 0xb4038812100f6 0x15c26f841b088a))))) (q (q (q (w 0xb602b84e3002a 0x6400a83150159 0xad200ac02d0176 0xb742538131061e) (w 0xbec2f3811a8033 0xcbc02084950256 0x1ecc352827309f6 0x115a016c0150d4e)) (q (w 0xbec3a3807f001e 0x15e02084950256 0x1c626f802d0e62 0x1e603f808f018d) (w 0x115c1cb805b0799 0xa6a03dc0150082 0x1b52045c4910572 0xfe424683070032))) (q (w 0x6a42058123108e 0x153c0cb82730b7e 0x7a41db834902f2 0x1e4138853d00f6) (w 0xb400a80710352 0x33 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1049437680767713326),(1,9150621001736144674848),(2,8486511180284925698087),(3,129205166858286),(5,1761313),(8,1058472921126355058),(9,2535583483430361052915246993670178),(10,15772106807),(12,4665508872173035378534677024718880),(14,58830448975883),(15,102815948431406),(16,1753174),(17,258938448018291339841239269359849318492178955393761298),(18,569520125813064405312535650375),(19,8486511180288146923559),(22,69521499606918955927003182),(24,5111721883151915755979376037650487),(25,9731956782),(26,1277980),(27,78620316254224),(28,123708950888593),(29,8338910223695779127410),(30,1171502),(32,13892706350),(33,1053956124741730350),(35,14429937710),(36,9298217483321558515866),(37,995415378846400626),(38,6287740112705137138354927270223882),(39,11409670193),(40,130870832177248432049020975),(41,94909974701381909530165295),(42,127006882013353),(43,932308348744163374),(46,70730425570698803507068954),(51,579425458483194323608281669654),(52,16711803063),(53,972895730301067417),(56,76473044601807780524253230),(57,12282109985),(58,37783138170998369307467810),(60,76170407147380673350164535),(61,93699388809934473571745838),(62,50583642456090),(64,68613440102104832433602606),(65,309515236545922659105659748386),(66,1824007880823816219),(67,123155503128600),(68,1135043461244207159),(69,916141823441920446914668093490),(72,14228750536),(77,2214813719),(78,13893066935),(79,794823699591872109683300106262),(80,7708172374925484602595248007774234),(81,777501306705948848661551530011),(84,60152678555913023355153157013407359072),(85,139102919409821),(87,85772108693537),(88,76167934882801648849518624),(96,102816619053134),(97,136349912006689),(114,6936868843000473018281953585455155),(115,14905419600110310195234),(119,136901748514988),(121,12081004712),(126,34760380715454793553133600),(127,3758481440),(128,1116992773346951200),(129,1121523314097201198),(130,41875225666780191494080283147491721263),(131,8523359635189950996526),(133,12282290222),(134,563013182521401386),(135,15503515694),(139,109413957820530),(140,911156513674562002119505051682),(143,824256050064703534),(144,9298167921727169224736),(145,416),(146,32437740740625),(151,32989040082969),(157,3689785710088743690274),(159,1058448728111824942),(162,129205167022126),(164,12148154512),(165,102816619290738),(166,1695898),(170,563008781253271599),(171,2211005499581924213504224828604426),(173,1135000575055970365),(174,86321998733358),(177,7261682063565781206096727329161263),(178,9298217483319410770074),(179,9298217483318403924109),(180,79168595681312),(181,76170591596771825752129568),(183,166029410254886),(184,1360113478899417102),(186,15034073241),(187,120906233110587044828446770),(188,413),(189,28685426659202458371493434346725726504663029956642),(190,1013430326775996573),(191,96768433111086),(192,96768432914478),(193,96768164479022),(194,93469629595694),(198,11807033179050565034016),(201,128657893703713),(202,10335994001),(203,175925551767584),(205,1058448727105191982),(206,97318121644078),(214,15503540270),(215,111829881547431942942285874),(216,2312442300355490579888528234397719),(218,824258247879999602),(219,102816485367922),(220,102816619585650),(222,842273197286178931),(223,13893034017),(228,7707625168855826912316079257256008),(229,123705394077742),(230,76170997447703980284264494),(232,87971266175022),(233,53332488683552),(234,202317388120111),(235,109417084888092659004588074),(238,67705454141011038229159986),(239,517964540790104090),(240,1396146674501828646),(241,1396146674501828630),(242,1396146674501730326),(244,623992506203507665308861448224),(245,175925887369248),(246,4243016879569996300310),(247,4243233054552609906714),(249,824256598410469415),(250,175925887434800),(251,986406526230118514),(257,25841274978329),(258,113811735838766),(259,175925887434784),(262,136354945843246),(264,3758489632),(265,846825948758500336892750979094),(266,8264961083723387428887),(268,14429692049),(269,30789479956497),(270,6936818037214422122542),(273,68722698223645),(276,10537345070),(277,12550856750),(278,32438948806682),(279,113262181089338),(280,1117016414861140025),(285,32342455257719094366240786),(292,1008892086827352125),(293,1058472918575366190),(297,8043708210992822616093),(298,1139535512979595432),(300,15503843374),(301,9150625494890412138542),(302,113811265994798),(303,1441220603993653277),(304,563003285842886688),(305,30790016974870),(306,1058469622188712090),(307,30239120105494),(312,432),(313,420),(314,428),(315,424),(316,37783138202546107224178720),(317,481935743771099215),(318,33800793904509212887382192755716296096430286102575),(319,8486430115491700138023),(321,118211594109078),(323,13893189678),(327,4243215057748501389391),(328,63779392733266),(332,6125867123947898378954145863573518),(334,1441220604195176480),(336,2029358041783033077782),(337,127008761258150),(338,914293953456300074),(339,136350247165980),(341,53332488683545),(343,10738679961),(344,138553499172988),(345,747805852612901954708832616486),(349,113259899387928),(350,9298086822849754652747),(351,15053106169082507141192),(352,136903627808882),(353,12765845015779298992207),(358,1053962723422486682),(359,4026925088),(360,30225064149929771279728650),(361,1486237360290619402),(362,896344759403363218228358414410),(364,121510666289355),(365,11807033183451094679607),(366,68725651234848),(368,1364621477110136854),(369,114857251076358494183194702),(375,123707608768662),(376,26391433527334),(383,68727262240860),(384,990912328974418034),(385,134155586650226),(386,11807033199947459985440),(388,8670987648019868377134),(394,129208120270962),(395,517967839459205205),(398,15705333875),(400,1695895),(403,120410819158130),(404,134705409581170),(406,8634062632476034154611),(408,12282380454),(409,175925887434799),(411,109416937300595736012742702),(414,15052993577442018517068),(415,1117021357025607722),(416,1017933376915914866),(417,66194370657973198062354454),(418,5050775599489378770818591887867942),(419,127558852665510),(421,124808731189362),(423,123159128227894),(425,6973639401789924311054),(426,79168864116768),(427,4026990624),(430,139104865189921),(431,1253521),(434,56219662559338252416172064),(436,15436898419),(437,747790745615525795312550936623),(439,1396146123604959254),(440,1017933926604423282),(441,15101026461),(443,981870490875019297),(444,83016886444082),(446,175925887361056),(447,47834259308566),(448,4612167954169078341664),(450,68726658138172),(451,41875732756724796627521042927604588576),(453,14698373280),(454,68723436552224),(455,1135020366264647741),(456,9298276030116244635762),(458,136349106012192),(460,76170960720874311200276522),(461,123155504037921),(462,8486322008206566809616),(464,1261601),(466,12684034080),(468,138553498665084),(470,1058459724369289372),(475,138554169057315),(479,842273746773524594),(480,4243016879570600337430),(481,98410049232934),(482,704545),(483,481918149437308975),(487,127008761372718),(488,68723436568618),(489,1135030261064368161),(490,13892845614),(492,12618009843415447429145),(495,12765628834750780792858),(496,37783175091530654948974624),(497,76170960720817129213354016),(498,102816686727282),(499,166029410222094),(501,1017933376915390515),(503,1135035763991093344),(505,123155772538913),(506,71032915316054894205812850),(510,194621209362531),(512,1121520564580032626),(513,15705358563),(515,129208187412594),(517,203417369485362),(521,12415533088),(522,1121511768487010418),(523,166029410254883),(524,9298086797557765627936),(526,9529860139),(527,208915598712892),(532,9298194897142962077738),(533,8670816494190054449266),(534,103915459821614),(536,103915862712367),(538,10738679854),(542,8375664079362954739758),(544,68723436544032),(545,1032495794575179479632694444058),(547,14430101550),(548,13893156910),(549,1630371791766306890),(550,10738671662),(551,11812552750),(553,1058448727910498350),(555,113809789468718),(558,12349530158),(560,4665414760015441995574587668422689),(562,123705125642286),(564,981902930159517811),(567,113810863341614),(569,1058449279075696686),(571,1058448728715903022),(576,1058473471284396146),(578,84122707042350),(579,842273745968218226),(580,10336018478),(581,96768365830190),(583,1058455326389551150),(585,463901001410535438),(586,13892927534),(587,1135036313881763886),(589,10738647086),(596,1675403390463148084),(600,129206173704365),(602,120409141239986),(603,8265105228602035347534),(607,123159127908398),(608,1008908575005065249),(610,4026916896),(613,15100747822),(614,38219077714046500827931687357163888672),(615,100616052613262),(617,517946946456313882),(628,13892903054),(630,123155772473377),(631,14315123789751604543522),(635,15089887040847405711394),(637,3449191),(638,120409074057386),(640,3547451),(641,1441182120482701337),(642,3186959),(649,14794739135668052885538),(650,3187043),(652,68726725247035),(654,3318091),(655,2213825487468602114080),(663,3547439),(670,3547447),(674,113262180704314),(683,3547457),(686,11585037196439035723823),(690,120407060521102),(694,3514703),(698,3514711),(705,3514715),(713,481917599077490714),(719,13892845721),(722,1441220603389673501),(729,968376736571383963),(732,16980377696),(735,3449203),(741,14698537165),(742,13892821145),(743,12765664862997775466522),(744,15089999657227509891106),(752,15772377295),(763,138552290541665),(801,1135035759427665981),(808,136351656902713),(817,9298140911124588765262),(819,138550948626493),(875,127008761258153),(880,9298140877039728304144),(883,9298122867041077305433),(900,9298212957725321977899),(919,16644685921),(920,16644833486),(923,138555109376061),(933,15503843473),(935,3481959),(937,136350246600720),(947,16644178017),(948,3209981194295912431641),(950,175925618925600),(951,13825605729),(953,11142315338119512449038),(955,8634112177563386011744),(958,1441220604195176496),(970,702640715096104976),(972,963883580156289113),(973,3481903),(975,15034073232),(977,1134992874514653275),(978,2629943),(980,3449175),(984,3416445),(985,8634112156672665083962),(990,120409073827982),(991,113260167438364),(992,91277847448039477437923375),(1006,1135030266030686301),(1007,123705327009934),(1019,119860592648282),(1030,11031603344631304355874),(1032,136349642858551),(1043,13208332681418425950255),(1045,129207314800782),(1046,2029367053930090143766),(1056,3481963),(1057,11437499272096421175334),(1059,3416427),(1067,13892903066),(1078,1117015867252736089),(1088,7896134288640320413774),(1103,1490998),(1104,1310874),(1105,1441184319908610073),(1121,1892559),(1122,15503909071),(1134,15101018170),(1137,13893181582),(1138,13892796566),(1141,13355925646),(1143,12282232977),(1157,12282232974),(1167,10738679953),(1173,1117021362930966571),(1180,9298194954321929101383),(1199,113809990828177),(1204,16644685968),(1207,123154966634512),(1209,15100993681),(1214,15100985398),(1226,13355924648408021327914),(1232,9298086840441269624910),(1235,138552290705532),(1238,124806650757288),(1252,1139513522210095258),(1254,8486430115490425069607),(1260,1117019163639275559),(1267,12349530272),(1269,123705595445390),(1271,12550668445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ddc16a808b0a31 0x1e400c83ef0e0a 0x48c42382730b7e 0x1c401681a9002a) (w 0x15e02b802c8033 0x134c3ee807f02b9 0xc4412382dd0dc2 0x1c400c80570bee)) (q (w 0x15c0f480a9005a 0x211c01680710032 0x7b200cc0150246 0x2dc05a807f00b6) (w 0x10c25f802d8176 0x5400c80bb0982 0x188202bc4e10033 0x1e403d407183fe))) (q (q (w 0x1ee00a808880f3 0x9c428080a309a5 0x1ea045c1a9002a 0x15c00c808f89c6) (w 0x144c0d581768033 0x7ec0b781530476 0x3fc07d843906fa 0x1a943d981630d4e)) (q (w 0x153c0ec864d0d42 0x13ec138852f02f2 0x6400a82730b7e 0x3ec0fc834480af) (w 0x1c6413e8623099a 0x102c29e81790a9e 0x6402b85bf0352 0x54138852f04e6)))) (q (q (q (w 0x5e42a785030e46 0x210a051c0150032 0xf1c07d87c104d2 0x137c38e40a58352) (w 0x14bc02b80a3014a 0x132400c82710a7a 0x12440e1829080af 0x1840b783510476)) (q (w 0x19c07d88270872 0x1a943d981630d4e 0x9c429781d90d42 0x5413985bf09f6) (w 0x118400c40678032 0x15c1e280670992 0x7bc04d83c08147 0xf1403380a3026a))) (q (q (w 0x1a6202bc01900ae 0xae4175802905ea 0x209c22583e70526 0x1ecc35386ad01f6) (w 0x13ec138852f0d4a 0x54091884704e6 0x1c8a033c0570032 0x15c00c8015070e)) (q (w 0x294214409b80ce 0xf12051c1a9026a 0x14412380fb02f6 0x196439287190136) (w 0x19c0d4840b0146 0x14042df801900ae 0x9c4139852f0a7a 0x137c3554019802a))))) (q (q (q (q (w 0x914114864680a3 0x106c07e808b1022 0x19e24285fa80af 0x6402884df00ad) (w 0x26e27084c08117 0x26c016c03d0059 0xd7c308408b8116 0xd9418881ff0be2)) (q (w 0x237404586ad0d3e 0xcc4b780368137 0x61c0cc812b0302 0xde158838d07a2) (w 0x1e2051c31d079d 0x1e60d482710a7a 0xc41c6841d07a1 0xdc0d4804100f2))) (q (q (w 0x6405180210352 0xc604d80150116 0x26c01884e300ad 0xb426040318032) (w 0xc201bc03111ba 0x105a016c037005a 0x93c08c403181be 0x144356803788ce)) (q (w 0x63c3b684c503f6 0x6420d864d0d4e 0xb40bc85b50a9e 0x33c05a4057802a) (w 0xc14323802900f3 0x5e42a7818f0ee6 0x131412282710a5e 0x1c8c0f7807f03b2)))) (q (q (q (w 0x15c00a802d09be 0x102c1f087248117 0x26e13985bf0352 0x14c09080790161) (w 0xa40f7807f0a02 0x26c0d4818f0ee6 0x9c429780570116 0x222029c02d002a)) (q (w 0x54045805309c6 0x18407c82d080a7 0xf040b782410486 0x4d40f783c7002e) (w 0x102c29781930532 0x9c40d482730b7e 0x15e0c783c5002a 0x14bc018805109c2))) (q (q (w 0x1e6029802d04e2 0x1a7c044c8c30a89 0x14a00cc8dd0032 0x9c4297803100ae) (w 0x23a00cc019005a 0x12a200cc01900f2 0xb617f81d30672 0x1724016830f0105)) (q (w 0x1a7c13c824d0ba2 0x65c46e86a10c9a 0x1a9c35681790a9e 0xb60288019002a) (w 0x7ec12785b50231 0x63c07f84c502f2 0x20c0e481d280a3 0xc3c18681fd0ba6)))))) (q (q (q (q (q (w 0x119c07f84c502f2 0xb446e84c080a7 0xe14135804c80af 0x1c2409b830707d2) (w 0x1aac24982f109be 0x63c32686a501f6 0x9c429e80cd00ae 0xb400a86a70d3e)) (q (w 0xb646e869f0112 0x17343a981990609 0x35416d404d812e 0x1343238245072a) (w 0x153c0ec80430e06 0x1cc4016801502f2 0x15e0c7836a809b 0x54138852f0e46))) (q (q (w 0x10c398404d809a 0x1e602680bb002a 0x1e4138852f00ad 0x13600a804d0326) (w 0x15e02682590e61 0xcfc00e808502ad 0x16640ed83fd0b26 0xc1c0b7811901ce)) (q (w 0x24ac0fd824309ee 0x1c8c0cb87110e06 0xc40c780ff098a 0x9c42a785b50a5e) (w 0x6400a805702f2 0x76026841b005a 0x2ac01789950de9 0xff422882b90036)))) (q (q (q (w 0x13dc27785990a0a 0x197438882410486 0xccc0ed855c8037 0x3343b980f90036) (w 0xd74381818f02de 0x14044238057026a 0x9c4091854f0a5e 0x13420d802d02f2)) (q (w 0x5400e81930032 0x554382401b89be 0x181c0cc81ea803b 0xbe06780d50cce) (w 0x228c1ec83350275 0x2c431486e70556 0x10c2238021005e 0x15d40bc854f005a))) (q (q (w 0x1c5432f801504ea 0xbe00d85f70036 0x107c1c683b700e9 0x7ec12381790ba6) (w 0x5400d801906ae 0xf8c016802f048e 0x5400d802d0032 0x1c943e0871e805f)) (q (w 0x9c4297818f0882 0x54017801b005a 0x5c04282d28087 0x76c1fe822d08a2) (w 0x13bc0b7851d0a2a 0x1c54384877301ce 0x90412181fd0e4a 0x11042978847060e))))) (q (q (q (q (w 0x48c1db84c501fe 0x6c016801904e2 0x63c021841b002a 0x6c0178121005e) (w 0xbe1148648802f 0x10e12383e90709 0x32c0628087005e 0x16c033402f8326)) (q (w 0x1df413181dd0332 0x1c1400981fb0346 0xbc32986f907de 0xf140c981790a9e) (w 0x1c7c3a585f68027 0x64c0c783d30f82 0x6c00982710a5e 0x5c00a8019005a))) (q (q (w 0x5401681930086 0x64c009801d002e 0x6400a801b002e 0x1ec2708013805a) (w 0x6c2009c01309c6 0x7840f2824d0316 0x5e42a782070422 0xd1a00ac2710a7a)) (q (w 0x4c3494017821e 0x81408f846e8033 0x4c44f806d0216 0x76009889e8037) (w 0xf4485402d80d2 0x25404b82a6805f 0x239405b87031056 0xeb2021c01900da)))) (q (q (q (w 0x64036804313d6 0x7cc0b74043807e 0x4d42c981a101fe 0x1c8c138852f0d56) (w 0x1b4472807f00da 0x6fc00c80430036 0x110434a40198032 0x6601680188037)) (q (w 0x19f2016c1c5006d 0x1b4a00dc0130036 0x268201bc3070032 0xb7401986630aca) (w 0xc1c2a2879f0daa 0x10e01b84df0032 0x13614e81f908b9 0x1c1202bc0430e05))) (q (q (w 0x153c02b84df009a 0x10c343869f02f2 0x137c20c40438026 0xc1c02180190d32) (w 0x16e40904037806e 0x8ba01bc043006e 0x1b423240438032 0x15e00c8968809b)) (q (w 0x60a033c2130da5 0x1340214075807a 0x191a03cc037003a 0x13403c8605024a) (w 0x13e01e804e809b 0x7402680d3005d 0x7601b84e3006e 0xdc00e84e10035))))))) (q (q (q (q (q (q (w 0x269a00dc03712e6 0x74220801909c2 0x6600d8043006e 0x4c00c8073113d) (w 0x7605d802e8037 0x279a00dc01b00ad 0x2ec039839b041e 0x6c2718013113e)) (q (w 0xf405c40138032 0x6e1a1805b0033 0xfca017c05b06fd 0x4a01bc4ed06be) (w 0x88c1584043843e 0x1c74086872a809b 0x1ce0de801280af 0x4a03cc1b70025))) (q (q (w 0x514009407b8286 0x21604980128107 0x4a044c2330025 0x8d4009408b811a) (w 0x23e11c8012811b 0x4a049c2370025 0x6e40094095847a 0x7e00f8012812f)) (q (w 0x4a04dc3bf0025 0x10f400940a387ca 0x2a60b28012814b 0x4a055c4010025) (w 0x114c00940ad8612 0x2f602182b28163 0x4a062c4150025 0x10ac00940c79392)))) (q (q (q (w 0x3361b980128193 0x4a06ec21d0025 0x11cc00940df93de 0x38e23b801281c3) (w 0x4a073c5b30025 0x4fc00940e98716 0x306060801281db 0x4a078c2550025)) (q (w 0x12d400940f5890e 0x3f60a5801281f3 0x4a084c1170025 0x125c009410d891e) (w 0x4560e680128227 0x4a08bc22b0025 0x274009403b8076 0x1e0038012813b))) (q (q (w 0x4a08cc4fd0025 0x11c009411b82fa 0x47612d8012808f 0x4a083c1070025) (w 0x92c009411f85de 0x3be07780128243 0x4a040c0810025 0x66c00941258f7a)) (q (w 0x5602180148027 0x3ba021c19d0915 0x172c04840ef803e 0x972093c04111c6) (w 0xe62094c04109d2 0x1efa096c12b0106 0x119c0e4413184a6 0x4ce344868f061a))))) (q (q (q (q (w 0x2b209ac08300e5 0x21409a413786d2 0x4e61908456826b 0x214196813b810a) (w 0x112209ac047026a 0x4dc020c041021a 0x1bd41d881de821b 0x22c01a807f0042)) (q (w 0x4d4224800f08ae 0x39209ec703008e 0x1b1c14b81af0636 0x1a1c37e86e90dfe) (w 0x9cc3d485bf0e5e 0x4d40868021027a 0xf400940e5808e 0x4f60c38100826b))) (q (q (w 0x214023848910d9 0x16c01e8124827f 0x8409f801a8283 0x6e3818085008e) (w 0x6c09fc0bb0869 0xb6426c401b810a 0xca44d684750962 0x3c6078808d00f2)) (q (w 0xd343a784250e39 0x1cac130807d04ee 0x3c43ee87030dea 0xf405880ed01ee) (w 0x113c02080ad07ee 0x20c09a807f0116 0x6c07280470042 0x100c0448340815b)))) (q (q (q (w 0x1124023800f08ae 0x39400d80ad092a 0x6841d2809281cb 0x122405c865106f2) (w 0x3c6072834f007a 0x1b4c32383b107bd 0x1fc04586f50e46 0x6c13a858301e2)) (q (w 0x6e38180ad01ca 0x2ec06f844d07e5 0x6200dc01b015b 0x45c00d401980da) (w 0x39604281348037 0xdfc1a180251101 0x494189805b0042 0x39401e8489059a))) (q (q (w 0x9604280470276 0xb340928313005d 0x3943638297007a 0x21401286fd0276) (w 0x6a012c0470042 0x5743d1402f89be 0x1e643cf87f703a6 0x6c09c848909be)) (q (w 0xa1a072c025008e 0x77c37786f1054a 0x125409580470042 0x22401787dd0682) (w 0x11c0208403092a 0x394045807f004a 0x1e7c1af87988083 0x6c26f87dd03a6)))))) (q (q (q (q (q (w 0x3940458025008e 0x1f740ef40418082 0x1ba40238021005e 0x4e4045807f0082) (w 0x22402740e5804a 0x1fc0918443059e 0x137c38287dd04a2 0x4e4045863b01ca)) (q (w 0x9402086e90036 0xab418b802281cb 0x15b42c1805f00c2 0x9d43bb837f04f6) (w 0x4dc18d828f0dfe 0x1ba432986f90d0e 0x8e37e86c7052e 0x23c37f823f04f1))) (q (q (w 0x4b432986f9026a 0x39402380210046 0x94020802f0e0a 0x17412480a08047) (w 0x8c03f808b0fba 0x9d40bc85830ba6 0x3940178705025a 0x8e01280410dd2)) (q (w 0x8a012c0850869 0x13c1084023815a 0x8c22e80ef03f2 0x6e011801d0036) (w 0x20c27080570e45 0xe8a00ec0730256 0x49c011c3bb064e 0xd2c08d402f8036)))) (q (q (q (w 0x5fc0b081150226 0x38c07084e10012 0x4e00d80830026 0x3ca020c079018d) (w 0x23a021c01f0086 0x72027c23f0256 0x4a200ec01b010a 0x15e1ea80d7027a)) (q (w 0x173c01a83b30579 0x17603f808b03be 0x34c118825f0c8d 0x1740e588a1134e) (w 0x153c2c180570dea 0x1384391817904ea 0x8400d801d021a 0x17c313401d808e))) (q (q (w 0x155c12f893880af 0x50401a827106fe 0xe4406982310626 0x8c20184e1004a) (w 0x6c042802f0026 0x4e00e80470042 0x67c21683c30119 0x2c407b80ed0106)) (q (w 0x1c23287df0ca2 0x20c44f844f007a 0x132c00d40258036 0x15c1f581e2805f) (w 0x1a4c138853d0042 0xfac1bc40578ca2 0x11c017805680bb 0x942018013003a))))) (q (q (q (q (w 0x126a00ec3a10027 0x194402e4007800e 0x126c02d80670806 0x1c13a8575113e) (w 0x21400980bb07aa 0x11c010802f003a 0x64003c01b09c6 0x42c04483308027)) (q (w 0x612009c0070026 0x1c0858013007a 0x17e42338336800f 0x612009c6f10dee) (w 0x1c08780330086 0x29400780548033 0x3cc01e820d0172 0x1c0d68007003e))) (q (q (w 0x72c09f83948037 0x10406e84e5047e 0x1c00d80eb023a 0x1c00f81ac8037) (w 0x1e7c3ef8304803b 0x154007849b0176 0x2940c380f30032 0x5e42a7820d007a)) (q (w 0x1c00e81ad04b2 0x13840568304801f 0xd7c0bc854f030e 0x83401e80a50292) (w 0x66003800f035a 0x84405f89950c45 0x194400c81d70026 0x3c0a4804506be)))) (q (q (q (w 0xfdc0c382771082 0x964106812b014a 0x48401a81ad007a 0x6c042808b023a) (w 0x74083400f800e 0x23aa009c007008e 0x3c0798103007a 0x1d200cc01f000e)) (q (w 0x6e0038187021e 0xb3c05d81d109d9 0x374040823f0036 0x138c00c80eb0156) (w 0x1c0d68013001e 0x400b879e8033 0x3c271801d0086 0x1fda000c03d000e))) (q (q (w 0xc4c12c812d00fa 0x1f7403f8001018a 0x22c00984e3010a 0x1c00784df0032) (w 0x608b8007035a 0x5bc0a9880d0179 0x63c262876d03fa 0x3e07d82f0800f)) (q (w 0x4e13b879b02e1 0x63c3b6802d0989 0x5e42da82710aae 0x13142da802c802f) (w 0x1b3c00cc17901fe 0x103420781d48037 0x147c13f8004803b 0x4641a98092803f)))))))) (q (q (q (q (q (q (w 0x7e0c7801e804b 0xb601a818f0099 0x137c00088a101a2 0x22c016402f8f3e) (w 0x137c000802f005b 0xce0ca879e805f 0x10cc18e845900e5 0xaa442b803f05fa)) (q (w 0x1694304403d805e 0x1063b681ff0c52 0x63c0b4800f00e1 0x4ac44f804101a2) (w 0x137c138855700e6 0x239401f8063016a 0x3e0178001007a 0x18e201ec06f08d1))) (q (q (w 0x77c26286f704a2 0xf401084df0fba 0x214045807f005e 0xbc0348001001e) (w 0xda017c3a1001f 0x3c01780378116 0xbe32880fe801f 0x404381835f0ecd)) (q (w 0x3c000803d831e 0x1b44728032807f 0x104c0734033807e 0x4c40ba886c8087) (w 0x40c780430e06 0xcc042808b007e 0x3e01f809d001e 0x3e00780370741)))) (q (q (q (w 0xce4e6836f0c29 0x181a01bc4e1001d 0x3a01fc3570f2a 0x86c01f404389c6) (w 0x36448f403f8ca2 0x34c01b803e808b 0x3c02280011142 0x4ac0ad403f8086)) (q (w 0x13840c783550026 0x2e4014811f008a 0x4007803f00da 0x3c06b82ae8027) (w 0xba009c3a10026 0x3c06c800111de 0x2640fa402f8086 0x9c40ef818f0aae))) (q (q (w 0x19441bb83c5006a 0x364021802f11de 0x22c03f800f0002 0x1caa007c013010a) (w 0x2bc0c780350446 0x3c02180370116 0x632007c0130002 0x30c13885570e6e)) (q (w 0x4021803706be 0x3e00780130116 0x28a009c3210071 0x3fc000402f83f2) (w 0x4bc1278014806f 0xe60ff8036802b 0xfe1f9808b0741 0x10e042806f03ed))))) (q (q (q (q (w 0x24c04a802906a5 0x29a014c0010172 0x1ec21880db02ce 0x1e402c80a9032a) (w 0x2cc14180290696 0x63c26f82c10016 0x3c021804b0002 0x2c000806f005a)) (q (w 0x1b5c079402d89be 0xdc4163807b0122 0xc5402480a90156 0x7c0004047801e) (w 0x7c0658086803f 0x3e411f81190256 0x7fc170816e803f 0x7c30d8687000a))) (q (q (w 0x7e00081190256 0xc1c30d882d0d0d 0x400f81a10742 0x1a1a00fc05b010a) (w 0x684183861b0ed2 0x84000818f0052 0x7c04280b30176 0x32c04f8502803f)) (q (w 0x185434084b700be 0x214023801f0d8e 0xb426f80210002 0x3cc21f8406803f) (w 0xfd418a80ab00f6 0x141334029862a 0x4183861b0d0e 0x11c1838214808f)))) (q (q (q (w 0x1b1c25b8104808f 0x137c00f8029008e 0x4007802d0042 0x214180401f8e62) (w 0x9241c083ab0fba 0x1c1418585fb0432 0x2c00083070dfe 0xa600f84df001e)) (q (w 0x1dbc10c89a105c5 0x1a0428185510f62 0x137c01486c70c2a 0x2e000800b003e) (w 0x194c37f80190e09 0x6c36a4019831e 0x63c00c83070c9e 0x6420d80468033))) (q (q (w 0x400f803f09be 0x1b3a005c00b0042 0x193c36386d500a6 0x137c44f800b0d92) (w 0x7c000800f007e 0x194401f80fe8017 0x52005c0010016 0x1a1c002870503fe)) (q (w 0x432986f90c36 0xac0124005801e 0xcc0f281a1073a 0x56042800103c6) (w 0x2a00cc05f0575 0x24092401b89c6 0x24418a82a3001a 0x3c042802304ca)))))) (q (q (q (q (q (w 0xc143d280148013 0x4328818f0032 0x10c0108085008a 0x2c00d8009001e) (w 0x400880028013 0x2400d800b001e 0x2605d80e88007 0x9c429e89d903c9)) (q (w 0x189c00083c500be 0xc00480110ca2 0x227c00d800b001e 0x26270800a8007) (w 0x214022801b12d1 0xb0c450400d8016 0xda008c38f0c86 0x6600d80158ca2))) (q (q (w 0xddc01a80990021 0x153c2c18333019a 0x2ec004817904ea 0x4001800b0032) (w 0xe00d8651001a 0xc000802f01fd 0x3f405b4009801e 0x2405d800f00da)) (q (w 0x12e424040038006 0xa840d080f70606 0xc54000818f105a 0xcf2004c05f001e) (w 0x98423681fd0ba2 0x186402880ff098a 0x187430586290c36 0x106c00085e10012)))) (q (q (q (w 0x188a004c02109be 0xe43058629002e 0x138c26f841b0012 0x30444f8001118a) (w 0x54007800305ca 0x3c00182e50182 0x9c0fd80068013 0xc4045895f02d2)) (q (w 0x16d42978041003a 0x11140bc82710a9e 0x3c17280c1113e 0x138c00180090002) (w 0x2140a6400789be 0x13c178400b8006 0x138c013818f06aa 0x304020808b12be))) (q (q (w 0x5e42a7800f05ca 0x24000800309be 0x10dc15f8132801b 0x7542e8800502d6) (w 0x80c233827912fa 0x1a3434286950d1e 0x74018800d0c1e 0x9c42da85d30a5e)) (q (w 0x417280c102f2 0x2426f800b001e 0x30400a80070006 0x16007800305ca) (w 0x2ec06f8013015d 0xe0018005007e 0x1626282510751 0x1e7c003c35f0005))))) (q (q (w 0xd2004c0030b3e 0x2406a80cf000a 0xf426f80030002 0xd7c27640018002) (w 0xc00080bb01be 0x25a2002c4e30003 0x35c2cf8005000e 0x322000c0030002)) (q (w 0x1ac01d8403074a 0x1f7c26784ed00ee 0x3f4084835f0222 0x22c0fc820b01e6) (w 0x3d40f881b5010a 0x404b80650136 0x3001e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h56 h59 h60 h61 h67 h79 h95 h96 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u32 Z1406 32),Z2525,Z3913⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),(R u56 (R u40 Z2878 40) 56),Z4038⟩,⟨(R u67 Z949 67),(R u56 (R u40 Z2014 40) 56),Z3339,Z4138⟩,⟨(R (R Z1179 u95 95) u119 119),Z2256,Z3738,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z213 1),Z1452,(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨Z713,(R u67 Z1781 67),(R (R Z2964 u123 123) u125 125),Z4057⟩,⟨(R u82 Z1007 82),Z2083,Z3524,Z4159⟩,⟨Z1235,(R (R Z2323 u111 111) u125 125),Z3789,Z1235⟩⟩,⟨⟨(R u67 Z345 67),(R u32 Z1501 32),(R Z2696 u120 120),Z3955⟩,⟨Z790,Z1874,(R u128 Z3115 128),Z4101⟩,⟨Z1053,(R u98 Z2151 98),Z3589,Z1053⟩,⟨(R u18 Z1290 18),Z2359,Z3840,(R u18 Z1290 18)⟩⟩,⟨⟨Z528,(R u63 (R u32 Z1560 32) 63),(R Z2751 u125 125),Z4017⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),(R u128 (R u127 Z3293 127) 128),Z4119⟩,⟨(R u82 Z1113 82),Z2205,Z3641,(R u82 Z1113 82)⟩,⟨(R Z1363 u59 59),(R u63 Z2399 63),Z3883,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1424,Z2541,Z3918⟩,⟨(R Z639 u15 15),(R u98 Z1737 98),Z2922,Z4042⟩,⟨(R u67 Z953 67),(R u40 Z2020 40),Z3445,Z4142⟩,⟨(R u32 Z1184 32),Z2265,Z3758,(R u32 Z1184 32)⟩⟩,⟨⟨Z300,(R Z1470 u61 61),Z2636,Z3939⟩,⟨(R u79 Z751 79),(R u67 Z1791 67),(R Z2989 u60 60),Z4062⟩,⟨(R u82 Z1012 82),Z2102,Z3539,Z4166⟩,⟨Z1248,(R (R Z2328 u111 111) u125 125),Z3801,Z1248⟩⟩,⟨⟨(R Z402 u104 104),Z1507,Z2719,Z3960⟩,⟨Z795,Z1892,Z3177,Z4106⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2161 98),Z3595,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u18 Z1306 18),Z2364,Z3849,(R u18 Z1306 18)⟩⟩,⟨⟨(R u67 Z546 67),(R u32 Z1617 32),(R u56 Z2757 56),Z4023⟩,⟨(R u82 Z906 82),Z1969,Z3318,Z4124⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3668,Z1129⟩,⟨Z1369,(R u40 Z2450 40),Z3895,Z1369⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1436,(R u34 (R u18 Z2561 18) 34),Z3924⟩,⟨Z654,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2938 u59 59) u61 61),Z4047⟩,⟨(R u67 Z963 67),(R u56 (R u40 Z2031 40) 56),Z3489,(R Z4149 u60 60)⟩,⟨(R u56 Z1192 56),Z2276,Z3763,(R u56 Z1192 56)⟩⟩,⟨⟨(R u79 (R u67 Z331 67) 79),Z1479,(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1827 98),Z2997,Z4081⟩,⟨Z1032,Z2117,Z3553,Z1032⟩,⟨Z1260,Z2333,Z3813,Z1260⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1516 32),(R (R Z2726 u55 55) u61 61),Z3995⟩,⟨(R u79 Z805 79),Z1905,(R (R Z3199 u61 61) u64 64),Z4111⟩,⟨(R u18 Z1077 18),Z2185,Z3615,(R u18 Z1077 18)⟩,⟨(R u82 Z1325 82),Z2376,Z3868,(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z557 79),(R (R u32 Z1628 32) u64 64),Z2778,Z4027⟩,⟨(R u82 Z912 82),(R Z1984 u55 55),Z3324,Z4128⟩,⟨(R Z1153 u55 55),Z2230,Z3718,(R Z1153 u55 55)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u128 Z2477 128),Z3902,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z1443 u96 96),(R u98 (R u82 Z2587 82) 98),Z3930⟩,⟨Z687,(R Z1769 u3 3),Z2958,Z4053⟩,⟨(R u18 Z985 18),Z2070,Z3496,Z4153⟩,⟨(R u56 (R u32 Z1202 32) 56),(R Z2302 u61 61),Z3774,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1497 u95 95) u125 125),(R u56 Z2654 56),Z3951⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1852,(R u128 Z3108 128),Z4091⟩,⟨Z1044,(R u34 Z2131 34),Z3575,Z1044⟩,⟨Z1274,Z2345,Z3830,Z1274⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1535,Z2745,Z4007⟩,⟨(R u79 Z812 79),(R u98 Z1936 98),(R Z3228 u125 125),Z4115⟩,⟨(R u82 Z1103 82),(R Z2195 u59 59),Z3620,(R u82 Z1103 82)⟩,⟨Z1341,(R u63 Z2388 63),Z3879,Z1341⟩⟩,⟨⟨Z613,(R (R u32 Z1632 32) u64 64),(R Z2805 u120 120),(R Z4032 u60 60)⟩,⟨Z922,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3331,Z4133⟩,⟨Z1158,Z2252,Z3725,Z1158⟩,⟨Z1394,Z2499,Z3908,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u32 Z1411 32),(R (R Z2537 u81 81) u97 97),Z3915⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4039⟩,⟨Z950,(R u40 Z2016 40),Z3341,(R Z4139 u60 60)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2257,Z3739,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z249,Z1455,(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨Z718,(R u67 Z1782 67),Z2965,Z4058⟩,⟨(R u82 Z1008 82),Z2091,Z3525,(R Z4160 u60 60)⟩,⟨Z1236,(R (R Z2325 u111 111) u125 125),Z3792,Z1236⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1502 32),(R Z2699 u120 120),Z3956⟩,⟨(R u32 Z791 32),Z1880,(R u128 Z3116 128),Z4103⟩,⟨Z1058,(R u98 Z2154 98),Z3591,Z1058⟩,⟨(R u18 Z1297 18),Z2361,Z3841,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 (R u67 Z543 67) 79),(R u63 (R u32 Z1562 32) 63),(R (R Z2752 u119 119) u125 125),Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),(R u128 (R u127 Z3296 127) 128),Z4121⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3649,(R u82 Z1115 82)⟩,⟨(R Z1364 u59 59),Z2435,Z3884,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1428,(R u34 (R u18 Z2551 18) 34),Z3920⟩,⟨(R Z640 u15 15),(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4043⟩,⟨(R u67 Z960 67),(R u56 (R u40 Z2021 40) 56),Z3446,Z4143⟩,⟨(R u32 Z1187 32),Z2269,Z3759,(R u32 Z1187 32)⟩⟩,⟨⟨Z310,(R Z1471 u61 61),(R (R Z2641 u119 119) u123 123),Z3941⟩,⟨(R u79 Z752 79),(R u67 Z1792 67),(R Z2991 u60 60),(R Z4063 u60 60)⟩,⟨Z1023,(R (R Z2112 u73 73) u97 97),Z3540,(R Z4167 u60 60)⟩,⟨Z1251,Z2329,Z3803,Z1251⟩⟩,⟨⟨(R Z404 u104 104),Z1510,(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R u32 Z796 32),(R (R Z1900 u69 69) u97 97),Z3195,Z4107⟩,⟨(R (R Z1074 u69 69) u81 81),Z2170,Z3596,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1316 82),Z2365,Z3854,(R u82 Z1316 82)⟩⟩,⟨⟨Z548,(R u32 Z1618 32),Z2762,Z4024⟩,⟨(R u82 Z907 82),Z1971,Z3319,Z4125⟩,⟨Z1130,Z2223,Z3684,Z1130⟩,⟨Z1370,(R u40 Z2453 40),Z3896,Z1370⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1440,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨(R u79 Z660 79),Z1746,Z2946,(R Z4048 u60 60)⟩,⟨(R u18 Z971 18),Z2064,Z3491,(R Z4150 u60 60)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R Z2297 u61 61),Z3764,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u67 Z332 67),Z1490,(R (R Z2646 u119 119) u123 123),Z3947⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u98 Z1828 98),Z2998,Z4083⟩,⟨Z1037,(R u34 Z2119 34),Z3559,Z1037⟩,⟨Z1262,Z2339,Z3823,Z1262⟩⟩,⟨⟨Z460,Z1532,Z2732,Z3999⟩,⟨(R u79 Z807 79),(R u40 (R u34 Z1906 34) 40),(R (R Z3200 u61 61) u64 64),(R Z4112 u60 60)⟩,⟨(R u18 Z1081 18),Z2188,Z3617,(R u18 Z1081 18)⟩,⟨(R u82 Z1328 82),Z2378,Z3873,(R u82 Z1328 82)⟩⟩,⟨⟨(R u67 Z558 67),(R (R u32 Z1629 32) u64 64),Z2787,Z4028⟩,⟨(R u82 Z914 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3325,Z4130⟩,⟨(R Z1154 u55 55),Z2236,Z3719,(R Z1154 u55 55)⟩,⟨(R Z1391 u123 123),(R u128 Z2480 128),Z3904,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z1445 u96 96),Z2594,Z3931⟩,⟨Z694,Z1777,(R (R Z2959 u123 123) u125 125),Z4054⟩,⟨(R u82 Z997 82),Z2076,Z3498,Z4155⟩,⟨Z1211,Z2309,Z3784,Z1211⟩⟩,⟨⟨Z336,(R Z1498 u125 125),(R Z2671 u60 60),Z3952⟩,⟨Z777,Z1854,(R u128 Z3110 128),Z4093⟩,⟨Z1046,(R u34 Z2134 34),Z3577,Z1046⟩,⟨(R (R Z1282 u73 73) u81 81),Z2356,Z3833,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z512,Z1536,(R (R Z2747 u119 119) u125 125),Z4011⟩,⟨(R Z829 u96 96),(R u98 Z1937 98),(R u63 Z3246 63),Z4116⟩,⟨(R u82 Z1107 82),(R Z2196 u59 59),Z3632,(R u82 Z1107 82)⟩,⟨Z1343,(R u63 Z2390 63),Z3880,Z1343⟩⟩,⟨⟨Z616,(R u34 (R u1 Z1663 1) 34),(R u56 (R u40 Z2871 40) 56),Z4033⟩,⟨Z935,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3333,Z4134⟩,⟨Z1167,Z2253,Z3733,Z1167⟩,⟨(R u32 Z1395 32),Z2511,Z3909,(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z1418 u60 60),(R (R Z2538 u81 81) u97 97),(R Z3916 u60 60)⟩,⟨Z637,(R u98 Z1735 98),Z2912,Z4040⟩,⟨(R u67 Z951 67),(R u56 (R u40 Z2017 40) 56),Z3382,Z4140⟩,⟨(R (R Z1181 u95 95) u119 119),Z2258,Z3741,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z261,Z1464,(R (R Z2620 u55 55) u59 59),Z3937⟩,⟨Z721,Z1789,Z2971,Z4059⟩,⟨(R u82 Z1009 82),Z2093,Z3536,Z4161⟩,⟨Z1239,(R (R Z2326 u111 111) u125 125),Z3799,Z1239⟩⟩,⟨⟨Z353,(R u32 Z1503 32),Z2700,Z3958⟩,⟨(R u32 Z793 32),Z1881,Z3117,Z4104⟩,⟨Z1064,(R u98 Z2157 98),Z3593,Z1064⟩,⟨(R u18 Z1299 18),Z2362,Z3847,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z544 79),(R u63 Z1566 63),Z2753,Z4020⟩,⟨(R u18 Z891 18),Z1958,(R u128 (R (R Z3316 u96 96) u120 120) 128),(R Z4122 u60 60)⟩,⟨(R u82 Z1120 82),(R (R Z2219 u111 111) u123 123),Z3661,(R u82 Z1120 82)⟩,⟨(R Z1366 u59 59),(R u40 Z2446 40),Z3885,(R Z1366 u59 59)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1429,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R u79 Z647 79),(R u98 Z1740 98),(R (R Z2934 u59 59) u61 61),Z4044⟩,⟨Z961,(R u56 (R u40 Z2025 40) 56),Z3458,Z4144⟩,⟨(R u32 Z1190 32),Z2270,Z3760,(R u32 Z1190 32)⟩⟩,⟨⟨Z316,(R Z1473 u61 61),(R (R Z2642 u119 119) u123 123),Z3943⟩,⟨(R u79 Z755 79),(R u40 (R u34 Z1810 34) 40),Z2994,Z4064⟩,⟨Z1025,(R (R Z2114 u73 73) u97 97),Z3542,Z1025⟩,⟨Z1256,Z2331,Z3805,Z1256⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1513 32),(R (R Z2722 u55 55) u61 61),Z3985⟩,⟨(R u32 Z797 32),(R (R Z1901 u69 69) u97 97),Z3197,Z4108⟩,⟨(R (R Z1075 u69 69) u81 81),Z2172,Z3613,(R (R Z1075 u69 69) u81 81)⟩,⟨(R u82 Z1319 82),Z2368,Z3861,(R u82 Z1319 82)⟩⟩,⟨⟨(R u79 (R u67 Z555 67) 79),(R u32 Z1620 32),(R u56 Z2767 56),Z4025⟩,⟨(R u82 Z909 82),Z1973,Z3321,Z4126⟩,⟨Z1141,Z2224,Z3686,Z1141⟩,⟨(R Z1388 u95 95),(R Z2458 u64 64),Z3900,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),(R Z1441 u96 96),(R u98 (R u82 Z2583 82) 98),Z3928⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,Z2947,Z4049⟩,⟨(R u18 Z981 18),Z2065,Z3493,Z4151⟩,⟨(R u32 Z1199 32),(R Z2299 u61 61),Z3765,(R u32 Z1199 32)⟩⟩,⟨⟨(R u67 Z333 67),(R (R Z1495 u95 95) u125 125),Z2647,Z3949⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1839 98),Z3015,Z4085⟩,⟨Z1038,(R u34 Z2122 34),Z3572,Z1038⟩,⟨Z1265,Z2341,Z3826,Z1265⟩⟩,⟨⟨Z471,Z1533,Z2733,Z4002⟩,⟨(R u79 Z808 79),(R u34 Z1911 34),(R (R Z3201 u61 61) u64 64),Z4113⟩,⟨(R u18 Z1089 18),(R Z2191 u59 59),Z3618,(R u18 Z1089 18)⟩,⟨(R u82 Z1329 82),Z2379,Z3874,(R u82 Z1329 82)⟩⟩,⟨⟨Z569,(R (R u32 Z1630 32) u64 64),Z2788,Z4029⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2006 u104 104) u111 111),Z3327,(R Z4131 u60 60)⟩,⟨(R Z1155 u55 55),(R Z2249 u60 60),Z3722,(R Z1155 u55 55)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2483 u104 104) u111 111),Z3906,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1446 u96 96),Z2598,Z3932⟩,⟨Z695,(R u67 Z1779 67),(R (R Z2960 u123 123) u125 125),Z4055⟩,⟨(R u82 Z998 82),Z2077,Z3517,(R Z4156 u60 60)⟩,⟨Z1214,Z2311,Z3786,Z1214⟩⟩,⟨⟨(R u79 (R u67 Z343 67) 79),(R (R Z1499 u95 95) u125 125),Z2681,Z3953⟩,⟨Z788,Z1866,Z3113,Z4097⟩,⟨Z1048,(R u98 Z2145 98),Z3579,Z1048⟩,⟨(R (R Z1285 u73 73) u81 81),Z2357,Z3835,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z516,(R Z1552 u96 96),(R (R Z2748 u119 119) u125 125),(R Z4013 u60 60)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4117⟩,⟨(R u82 Z1108 82),Z2198,Z3637,(R u82 Z1108 82)⟩,⟨Z1349,(R u63 Z2394 63),Z3881,Z1349⟩⟩,⟨⟨Z617,(R u34 (R u1 Z1666 1) 34),(R u56 Z2872 56),Z4034⟩,⟨(R Z940 u3 3),(R (R Z2010 u111 111) u119 119),Z3335,Z4135⟩,⟨(R Z1176 u95 95),Z2254,Z3735,(R Z1176 u95 95)⟩,⟨(R u32 Z1399 32),Z2512,Z3911,(R u32 Z1399 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1423,(R (R Z2539 u81 81) u97 97),Z3917⟩,⟨Z638,(R u98 Z1736 98),Z2921,Z4041⟩,⟨Z952,(R u56 (R u40 Z2019 40) 56),Z3384,Z4141⟩,⟨Z1182,Z2259,Z3756,Z1182⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1469 u61 61),Z2623,(R Z3938 u60 60)⟩,⟨Z722,(R u67 Z1790 67),Z2972,Z4060⟩,⟨(R u82 Z1011 82),Z2096,Z3538,(R Z4165 u60 60)⟩,⟨Z1247,(R Z2327 u125 125),Z3800,Z1247⟩⟩,⟨⟨Z396,(R u32 Z1504 32),Z2706,(R Z3959 u60 60)⟩,⟨(R u32 Z794 32),Z1886,(R Z3121 u123 123),Z4105⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2160 98),Z3594,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u18 Z1303 18),Z2363,Z3848,(R u18 Z1303 18)⟩⟩,⟨⟨(R u79 Z545 79),(R u63 Z1571 63),(R u56 Z2755 56),Z4022⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 Z1962 40),Z3317,Z4123⟩,⟨(R u82 Z1121 82),(R (R Z2221 u111 111) u123 123),Z3665,(R u82 Z1121 82)⟩,⟨(R Z1367 u59 59),Z2448,Z3886,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1430,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R u79 Z648 79),(R u98 Z1742 98),(R (R Z2935 u59 59) u61 61),Z4045⟩,⟨(R u67 Z962 67),(R u56 (R u40 Z2028 40) 56),Z3488,Z4147⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2275,Z3762,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R (R Z322 u3 3) u15 15),Z1478,(R Z2644 u123 123),Z3944⟩,⟨(R u79 Z761 79),(R u40 (R u34 Z1811 34) 40),Z2995,Z4079⟩,⟨Z1027,(R (R Z2115 u73 73) u97 97),Z3543,Z1027⟩,⟨Z1259,Z2332,Z3806,Z1259⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1515 32),(R (R Z2724 u55 55) u61 61),Z3993⟩,⟨(R u79 Z804 79),(R (R Z1903 u69 69) u97 97),(R (R Z3198 u61 61) u64 64),Z4109⟩,⟨Z1076,Z2183,Z3614,Z1076⟩,⟨(R u82 Z1323 82),Z2370,Z3866,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 (R u67 Z556 67) 79),(R u32 Z1623 32),(R u56 Z2768 56),Z4026⟩,⟨(R u82 Z910 82),Z1976,Z3323,Z4127⟩,⟨(R Z1151 u55 55),Z2228,Z3716,(R Z1151 u55 55)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 Z2473 128),Z3901,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z1442 u96 96),(R u98 (R u82 Z2586 82) 98),Z3929⟩,⟨Z671,Z1763,Z2948,Z4051⟩,⟨(R u18 Z983 18),Z2067,Z3495,Z4152⟩,⟨(R u56 (R u32 Z1200 32) 56),(R Z2300 u61 61),Z3773,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1496 u95 95) u125 125),(R u56 Z2653 56),Z3950⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1841 98),Z3017,Z4088⟩,⟨Z1039,(R u34 Z2125 34),Z3574,Z1039⟩,⟨Z1268,Z2343,Z3829,Z1268⟩⟩,⟨⟨Z497,Z1534,Z2736,Z4005⟩,⟨(R u79 Z810 79),(R u40 (R u34 Z1916 34) 40),(R u128 Z3216 128),Z4114⟩,⟨(R u18 Z1094 18),(R Z2193 u59 59),Z3619,(R u18 Z1094 18)⟩,⟨Z1337,(R u63 Z2385 63),Z3875,Z1337⟩⟩,⟨⟨Z610,(R (R u32 Z1631 32) u64 64),Z2789,Z4031⟩,⟨Z917,(R (R Z2007 u104 104) u119 119),Z3328,Z4132⟩,⟨Z1156,Z2250,Z3724,Z1156⟩,⟨(R (R Z1393 u95 95) u123 123),Z2488,Z3907,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1447,(R (R Z2615 u55 55) u59 59),Z3933⟩,⟨Z704,Z1780,(R (R Z2961 u123 123) u125 125),Z4056⟩,⟨(R u82 Z1000 82),Z2080,Z3521,Z4157⟩,⟨(R (R Z1234 u96 96) u120 120),Z2320,Z3787,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u79 (R u67 Z344 67) 79),Z1500,Z2682,Z3954⟩,⟨(R u32 Z789 32),Z1867,(R u128 Z3114 128),(R Z4099 u60 60)⟩,⟨Z1051,(R u98 Z2148 98),Z3582,Z1051⟩,⟨(R (R Z1286 u73 73) u81 81),Z2358,Z3837,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z522,(R u63 (R u32 Z1557 32) 63),(R (R Z2750 u119 119) u125 125),Z4015⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),(R u128 (R u127 Z3291 127) 128),Z4118⟩,⟨(R u82 Z1109 82),Z2200,Z3639,(R u82 Z1109 82)⟩,⟨Z1355,(R u63 Z2396 63),Z3882,Z1355⟩⟩,⟨⟨Z618,(R u34 (R u1 Z1668 1) 34),(R u56 (R u40 Z2875 40) 56),Z4036⟩,⟨Z948,(R u40 Z2013 40),Z3337,Z4136⟩,⟨(R (R Z1177 u95 95) u119 119),Z2255,Z3737,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1400 32),Z2513,Z3912,(R u32 Z1400 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
