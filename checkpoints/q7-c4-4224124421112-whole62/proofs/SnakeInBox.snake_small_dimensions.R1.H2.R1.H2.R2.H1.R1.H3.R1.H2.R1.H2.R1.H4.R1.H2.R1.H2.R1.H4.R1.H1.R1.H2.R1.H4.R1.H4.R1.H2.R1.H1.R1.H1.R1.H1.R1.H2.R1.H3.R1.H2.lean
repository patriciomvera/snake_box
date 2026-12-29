import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1640415 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58829174300683) (lf 105562780467216) (lf 9518817198302440800262)) (node (lf 12953329821) (lf 1859683) (lf 12885450816) (lf 12953329821)) (node (lf 96768768688294) (lf 132506990739632) (lf 138553901154406) (lf 96768768688294)) (node (lf 1414163272303001626) (lf 3309861) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 900812294652502150) (lf 53331750412305) (lf 105563585773596) (lf 900812294652502150)) (node (lf 1876137) (lf 1612345848116297798) (lf 786499) (lf 1876137)) (node (lf 132504104607917) (lf 136905641320661) (lf 132504104607917) (lf 132504104607917)) (node (lf 139100906021037) (lf 3506491) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013756563) (lf 16443416787) (lf 1335392) (lf 12013756563)) (node (lf 11879653543) (lf 136905372803241) (lf 16107044942) (lf 11879653543)) (node (lf 1089973376418857106) (lf 1121530463204868280) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 614467) (lf 3490139) (lf 614467) (lf 614467))) (node (node (lf 101715094462601) (lf 119311240331416) (lf 136351119769646) (lf 101715094462601)) (node (lf 129204361715851) (lf 132507057873101) (lf 16107044960) (lf 129204361715851)) (node (lf 66524279136281) (lf 991345) (lf 66524279136281) (lf 66524279136281)) (node (lf 1026937276964864194) (lf 3539307) (lf 1026937276964864194) (lf 1026937276964864194)))) (node (node (node (lf 1204363) (lf 7315497035) (lf 131951059927056) (lf 1204363)) (node (lf 106113677893785) (lf 8929260084949279064226) (lf 12885639232) (lf 106113677893785)) (node (lf 1450033) (lf 1990771) (lf 133057014022256) (lf 1450033)) (node (lf 103916399648923) (lf 3457327) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 909820593553113227) (lf 132505178546321) (lf 131951865233436) (lf 909820593553113227)) (node (lf 56628540203047) (lf 127558852821190) (lf 1876163) (lf 56628540203047)) (node (lf 132503030800529) (lf 1117027414004498644) (lf 132503030800529) (lf 132503030800529)) (node (lf 139100905906333) (lf 3293509) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 116558702747794) (lf 16443482325) (lf 15704809578) (lf 116558702747794)) (node (lf 15637815465) (lf 1630362445917470794) (lf 786518) (lf 15637815465)) (node (lf 1396146674501828630) (lf 8389566573) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 1663171) (lf 3514795) (lf 1663171) (lf 1663171))) (node (node (lf 1269787) (lf 1558296054712582170) (lf 12214599734) (lf 1269787)) (node (lf 1417261) (lf 139104396091597) (lf 15436914790) (lf 1417261)) (node (lf 136902151184567) (lf 925761) (lf 136902151184567) (lf 136902151184567)) (node (lf 109964519030918) (lf 3424627) (lf 109964519030918) (lf 109964519030918)))) (node (node (node (lf 873787397950750854) (lf 14832771277) (lf 105563317338136) (lf 873787397950750854)) (node (lf 811043) (lf 860261) (lf 126456722931776) (lf 811043)) (node (lf 62125695688721) (lf 1666395090623021106) (lf 138554706460786) (lf 62125695688721)) (node (lf 103366643761306) (lf 3473719) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 5301985297) (lf 63228026216531) (lf 12215148598) (lf 5301985297)) (node (lf 127005875314855) (lf 127008761233574) (lf 16107044931) (lf 127005875314855)) (node (lf 1466419) (lf 8121032761) (lf 1466419) (lf 1466419)) (node (lf 106115557171377) (lf 3490127) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 100615582834835) (lf 1540279456911376406) (lf 16644333688) (lf 100615582834835)) (node (lf 32438747504683) (lf 130307900334251) (lf 786522) (lf 32438747504683)) (node (lf 100617327796375) (lf 139104597410012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1646787) (lf 3457383) (lf 1646787) (lf 1646787))) (node (node (lf 12550627467) (lf 53332555816989) (lf 138550679928886) (lf 12550627467)) (node (lf 12685025453) (lf 9298226494919463764140) (lf 16242221170) (lf 12685025453)) (node (lf 106115288604825) (lf 3350935) (lf 106115288604825) (lf 106115288604825)) (node (lf 15638012103) (lf 3178869) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11208417415) (lf 1712209) (lf 131951596797976) (lf 11208417415)) (node (lf 1859747) (lf 1908965) (lf 136352327729216) (lf 1859747)) (node (lf 132503030849705) (lf 133605831098546) (lf 132503030849705) (lf 132503030849705)) (node (lf 68723570860061) (lf 3359035) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 5570224147) (lf 7852433491) (lf 1335363) (lf 5570224147)) (node (lf 8486285992611741450374) (lf 132506789404841) (lf 16644595832) (lf 8486285992611741450374)) (node (lf 133603213598867) (lf 136904835801273) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115490054304) (lf 3490135) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 12282159239) (lf 66526426882073) (lf 13087653934) (lf 12282159239)) (node (lf 102816082665643) (lf 129207784521898) (lf 827488) (lf 102816082665643)) (node (lf 100617260679318) (lf 1024121) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876169) (lf 3391851) (lf 1876169) (lf 1876169))) (node (node (lf 10738679958) (lf 139103053652125) (lf 15369453626) (lf 10738679958)) (node (lf 15906349229) (lf 132507057856721) (lf 16913309820) (lf 15906349229)) (node (lf 864792845495894168) (lf 3547567) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15638012041) (lf 3219847) (lf 15638012041) (lf 15638012041))))) (node (node (node (node (lf 1138823) (lf 128656552321218) (lf 9664315408) (lf 1138823)) (node (lf 10805780625) (lf 63229100089443) (lf 13087801408) (lf 10805780625)) (node (lf 11812593834) (lf 132506990543024) (lf 131957099724906) (lf 11812593834)) (node (lf 1414163272302936090) (lf 3326245) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 11476885643) (lf 62127843434513) (lf 13087506460) (lf 11476885643)) (node (lf 1876141) (lf 1612345848116297766) (lf 1597536) (lf 1876141)) (node (lf 132503030833297) (lf 139104664576213) (lf 132503030833297) (lf 132503030833297)) (node (lf 139100906021021) (lf 3522875) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 14161240211) (lf 14832836821) (lf 1335397) (lf 14161240211)) (node (lf 12416524455) (lf 136904835670185) (lf 16241279054) (lf 12416524455)) (node (lf 7852204085) (lf 136904768684216) (lf 7852204085) (lf 7852204085)) (node (lf 680003) (lf 3539291) (lf 680003) (lf 680003))) (node (node (lf 6789122479188201341064) (lf 50033349713947) (lf 138550143057966) (lf 6789122479188201341064)) (node (lf 6862972516324592599178) (lf 132507057873069) (lf 16241279072) (lf 6862972516324592599178)) (node (lf 94300641436780481642561560) (lf 991329) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1630279) (lf 3342701) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335435) (lf 14027432139) (lf 136349106503696) (lf 1335435)) (node (lf 106113677861009) (lf 8929278099347788546210) (lf 12885688384) (lf 106113677861009)) (node (lf 26941189365777) (lf 1666395641519816786) (lf 136355548954736) (lf 26941189365777)) (node (lf 102816351084699) (lf 3522863) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 95117487743115) (lf 114912656949392) (lf 136349911810076) (lf 95117487743115)) (node (lf 56628540137479) (lf 127558852821158) (lf 15436636262) (lf 56628540137479)) (node (lf 132504104607889) (lf 1135041812513980628) (lf 132504104607889) (lf 132504104607889)) (node (lf 1135011022429847708) (lf 3408207) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 1237015) (lf 16443416725) (lf 16107044899) (lf 1237015)) (node (lf 15637881001) (lf 1630362445917470762) (lf 16107044950) (lf 15637881001)) (node (lf 1396146674501730326) (lf 139104664527037) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 1728707) (lf 3539297) (lf 1728707) (lf 1728707))) (node (node (lf 50031738724379) (lf 1558295504352788506) (lf 15369420854) (lf 50031738724379)) (node (lf 11879686315) (lf 139104396091565) (lf 15705350250) (lf 11879686315)) (node (lf 101717107875993) (lf 794689) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047028807) (lf 3473779) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 188423) (lf 15906513101) (lf 13087473688) (lf 188423)) (node (lf 1368227) (lf 893029) (lf 128655746220096) (lf 1368227)) (node (lf 106114751783085) (lf 134156727894226) (lf 138555109113976) (lf 106114751783085)) (node (lf 102816283967642) (lf 3506487) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 5301985291) (lf 50033618214931) (lf 12483584058) (lf 5301985291)) (node (lf 127005875364007) (lf 1908841) (lf 16107724912) (lf 127005875364007)) (node (lf 63225878470707) (lf 136905641238745) (lf 63225878470707) (lf 63225878470707)) (node (lf 106115557171361) (lf 3359063) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 12282175639) (lf 1777753) (lf 16912449571) (lf 12282175639)) (node (lf 58827831877675) (lf 129758144512202) (lf 16107044954) (lf 58827831877675)) (node (lf 101167352135846) (lf 139104597409980) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745091) (lf 3506535) (lf 1745091) (lf 1745091))) (node (node (lf 8117414155484147122316) (lf 68725718605853) (lf 105565599039546) (lf 8117414155484147122316)) (node (lf 11879686285) (lf 1974385) (lf 16643981413) (lf 11879686285)) (node (lf 136902151184553) (lf 3449251) (lf 136902151184553) (lf 136902151184553)) (node (lf 14564335817) (lf 3342709) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 13356032135) (lf 53331750412365) (lf 136349643374616) (lf 13356032135)) (node (lf 10773348927599370633250) (lf 1941733) (lf 138551351017536) (lf 10773348927599370633250)) (node (lf 132504104607919) (lf 2007157) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115557187757) (lf 3391803) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 12013707411) (lf 5704933397) (lf 1597603) (lf 12013707411)) (node (lf 8486322021408760414342) (lf 136904835915977) (lf 16912449603) (lf 8486322021408760414342)) (node (lf 837769598262853778) (lf 136905574121688) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 106115489988768) (lf 3539287) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1253401) (lf 66526963769369) (lf 11677728814) (lf 1253401)) (node (lf 129204361732267) (lf 1941613) (lf 1876064) (lf 129204361732267)) (node (lf 1515577) (lf 1024113) (lf 1515577) (lf 1515577)) (node (lf 1745101) (lf 3441003) (lf 1745101) (lf 1745101))) (node (node (lf 1318945) (lf 121510263619740) (lf 131953878499386) (lf 1318945)) (node (lf 15906218125) (lf 132507057856689) (lf 131956831289446) (lf 15906218125)) (node (lf 1116994424628641944) (lf 3522841) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1663051) (lf 3416479) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1204359) (lf 112163810721930) (lf 9664462864) (lf 1204359)) (node (lf 12953329817) (lf 133606435250403) (lf 12885540928) (lf 12953329817)) (node (lf 11812593830) (lf 132506722107568) (lf 136355146301546) (lf 11812593830)) (node (lf 1414162721943142426) (lf 3408175) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 13624369291) (lf 62128917192721) (lf 10469720092) (lf 13624369291)) (node (lf 125355869667490) (lf 1612345848116068390) (lf 1876035) (lf 125355869667490)) (node (lf 106114751733905) (lf 139104933028053) (lf 106114751733905) (lf 106114751733905)) (node (lf 139101174472877) (lf 3547567) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14161436819) (lf 16443449557) (lf 1876131) (lf 14161436819)) (node (lf 15637749927) (lf 8855486620552901755048) (lf 16643981390) (lf 15637749927)) (node (lf 1499191) (lf 1121530463204868280) (lf 1499191) (lf 1499191)) (node (lf 811075) (lf 3318163) (lf 811075) (lf 811075))) (node (node (lf 7969822190145161576596) (lf 1558296054712647754) (lf 105565330604086) (lf 7969822190145161576596)) (node (lf 8633859947400709554314) (lf 139104127639757) (lf 16643981408) (lf 8633859947400709554314)) (node (lf 106115288719529) (lf 991297) (lf 106115288719529) (lf 106115288719529)) (node (lf 56630687948871) (lf 3482023) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1597579) (lf 14832738507) (lf 138548129792016) (lf 1597579)) (node (lf 319523) (lf 1876069) (lf 12885729344) (lf 319523)) (node (lf 35737416622097) (lf 1666395641519816754) (lf 138554572243056) (lf 35737416622097)) (node (lf 103366643826858) (lf 3408183) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 918828891648401546) (lf 1728595) (lf 138548935098396) (lf 918828891648401546)) (node (lf 100617059377319) (lf 1044962122311188646) (lf 15704342595) (lf 100617059377319)) (node (lf 7084346957107568115856) (lf 2039929) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1581121) (lf 3440975) (lf 1581121) (lf 1581121))) (node (node (lf 30238247673875) (lf 1540279456911474758) (lf 16107462768) (lf 30238247673875)) (node (lf 15637749897) (lf 1630362445917274154) (lf 16643981398) (lf 15637749897)) (node (lf 1396146124410372118) (lf 139104664395965) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1859779) (lf 3408231) (lf 1859779) (lf 1859779))) (node (node (lf 12550643867) (lf 1810525) (lf 131953610063926) (lf 12550643867)) (node (lf 12684992683) (lf 132507057627309) (lf 16107044965) (lf 12684992683)) (node (lf 136901614297257) (lf 3162371) (lf 136901614297257) (lf 136901614297257)) (node (lf 14027399367) (lf 3506547) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 4764917767) (lf 15906611405) (lf 10201251864) (lf 4764917767)) (node (lf 1400995) (lf 958565) (lf 131954281152576) (lf 1400995)) (node (lf 132503030849709) (lf 134156727894194) (lf 132503030849709) (lf 132503030849709)) (node (lf 1548349) (lf 3522871) (lf 1548349) (lf 1548349))) (node (node (lf 5301985287) (lf 63227757748243) (lf 12885426211) (lf 5301985287)) (node (lf 127005875298439) (lf 108807751488355205353373736) (lf 16241942642) (lf 127005875298439)) (node (lf 102816619585683) (lf 136905641238713) (lf 102816619585683) (lf 102816619585683)) (node (lf 106115557105825) (lf 3408215) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100615582834823) (lf 66526963769431) (lf 16912769148) (lf 100615582834823)) (node (lf 58827831894059) (lf 129758144512170) (lf 16643981402) (lf 58827831894059)) (node (lf 101167352135830) (lf 139104597278908) (lf 101167352135830) (lf 101167352135830)) (node (lf 1679561) (lf 3539303) (lf 1679561) (lf 1679561))) (node (node (lf 1319067) (lf 68725987057693) (lf 13087752250) (lf 1319067)) (node (lf 15906250925) (lf 7584194665) (lf 16644874360) (lf 15906250925)) (node (lf 136902151184537) (lf 3482023) (lf 136902151184537) (lf 136902151184537)) (node (lf 15638077641) (lf 3449251) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 22541666230281) (lf 53331750412361) (lf 138548666662936) (lf 22541666230281)) (node (lf 1417379) (lf 2007269) (lf 1597526) (lf 1417379)) (node (lf 132503030849681) (lf 112434676557187076642734132) (lf 132503030849681) (lf 132503030849681)) (node (lf 106115557187741) (lf 3440955) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 10403111059) (lf 14564368595) (lf 1335382) (lf 10403111059)) (node (lf 1384489) (lf 136904835915945) (lf 16913031292) (lf 1384489)) (node (lf 1089973376620322978) (lf 136905574121656) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 106115221553312) (lf 3359067) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 84628054252200188107210772) (lf 136903762026649) (lf 15369355310) (lf 84628054252200188107210772)) (node (lf 102815948431499) (lf 110016824881924623227781164) (lf 15435874400) (lf 102815948431499)) (node (lf 31339772813337) (lf 1024097) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876173) (lf 3457387) (lf 1876173) (lf 1876173))) (node (node (lf 18143888220177) (lf 6510288977) (lf 136351925076026) (lf 18143888220177)) (node (lf 1433647) (lf 132507057660081) (lf 133056342933606) (lf 1433647)) (node (lf 1531963) (lf 3178789) (lf 1531963) (lf 1531963)) (node (lf 58829979623499) (lf 3383707) (lf 58829979623499) (lf 58829979623499))))) (node (node (node (node (lf 1335431) (lf 1679437) (lf 15369109520) (lf 1335431)) (node (lf 12953329809) (lf 8634112179769926238370) (lf 12885606464) (lf 12953329809)) (node (lf 11745444006) (lf 1085497268139327664) (lf 138554169589866) (lf 11745444006)) (node (lf 103916399648939) (lf 3440943) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 13624500363) (lf 132505178579089) (lf 10469769244) (lf 13624500363)) (node (lf 1368103) (lf 1612345298024710182) (lf 1597541) (lf 1368103)) (node (lf 132504104607913) (lf 1135043461982863588) (lf 132504104607913) (lf 132504104607913)) (node (lf 139101174472861) (lf 3178821) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 29139004497941) (lf 14564368533) (lf 15436374118) (lf 29139004497941)) (node (lf 12416589993) (lf 9150634525732254580904) (lf 16912449614) (lf 12416589993)) (node (lf 1396146674501828646) (lf 2072701) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 1630403) (lf 3375457) (lf 1630403) (lf 1630403))) (node (node (lf 7969822190145161576584) (lf 1558296054712647706) (lf 13087719478) (lf 7969822190145161576584)) (node (lf 8633913990596238000266) (lf 139104127639725) (lf 16912449632) (lf 8633913990596238000266)) (node (lf 106115288719513) (lf 925793) (lf 106115288719513) (lf 106115288719513)) (node (lf 56630687883271) (lf 3391859) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 1335443) (lf 15906480331) (lf 10939990040) (lf 1335443)) (node (lf 352291) (lf 827491) (lf 15369502784) (lf 352291)) (node (lf 62126769446959) (lf 1666395641519685682) (lf 136355683172466) (lf 62126769446959)) (node (lf 103366643826842) (lf 3424567) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 3154255883) (lf 50033618231379) (lf 11678277678) (lf 3154255883)) (node (lf 127005338443943) (lf 127558852591782) (lf 15705071722) (lf 127005338443943)) (node (lf 8855234388183685070992) (lf 8121131065) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 4362543153) (lf 3457359) (lf 4362543153) (lf 4362543153))) (node (node (lf 47832447000599) (lf 1540279456911474710) (lf 16241680498) (lf 47832447000599)) (node (lf 1400875) (lf 1630361895557480490) (lf 16912449622) (lf 1400875)) (node (lf 101717107957911) (lf 139104127525053) (lf 101717107957911) (lf 101717107957911)) (node (lf 11953940565911115726914) (lf 3424615) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12550627475) (lf 68725987057755) (lf 136351656640566) (lf 12550627475)) (node (lf 15906218155) (lf 8855504637150434525356) (lf 16108003440) (lf 15906218155)) (node (lf 136901614297241) (lf 3187075) (lf 136901614297241) (lf 136901614297241)) (node (lf 14564270279) (lf 3539315) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 11208302727) (lf 1504246261309063238) (lf 10201333784) (lf 11208302727)) (node (lf 1466531) (lf 1876195) (lf 133053792796736) (lf 1466531)) (node (lf 106114751783081) (lf 134156727763122) (lf 106114751783081) (lf 106114751783081)) (node (lf 35738222026781) (lf 3211577) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 792721505079361672) (lf 116562394103954) (lf 12886237248) (lf 792721505079361672)) (node (lf 6715398561535624495238) (lf 136905372803303) (lf 16643981379) (lf 6715398561535624495238)) (node (lf 133603213631667) (lf 136905641107641) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3473751) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 12282159251) (lf 53332287348761) (lf 105564793733166) (lf 12282159251)) (node (lf 58827831861259) (lf 129758144315562) (lf 16912449626) (lf 58827831861259)) (node (lf 101167352037526) (lf 139104060407996) (lf 101167352037526) (lf 101167352037526)) (node (lf 1745097) (lf 3309929) (lf 1745097) (lf 1745097))) (node (node (lf 1319063) (lf 139103053717661) (lf 12483035194) (lf 1319063)) (node (lf 12684992653) (lf 7584194609) (lf 16912449637) (lf 12684992653)) (node (lf 136901614182553) (lf 3514795) (lf 136901614182553) (lf 136901614182553)) (node (lf 15638143177) (lf 3187075) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 40133852274697) (lf 62128917192783) (lf 10940022812) (lf 40133852274697)) (node (lf 1417385) (lf 1892455) (lf 1597530) (lf 1417385)) (node (lf 106114751766673) (lf 139104933028083) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472891) (lf 3473723) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 12013723795) (lf 14832804051) (lf 1335386) (lf 12013723795)) (node (lf 7046832169) (lf 136905372803273) (lf 786510) (lf 7046832169)) (node (lf 1089971177395601554) (lf 136905573990584) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1597507) (lf 3391835) (lf 1597507) (lf 1597507))) (node (node (lf 84628054252200188107210760) (lf 136903761928345) (lf 131953073193006) (lf 84628054252200188107210760)) (node (lf 129205167038635) (lf 139104396091627) (lf 15704342624) (lf 129205167038635)) (node (lf 31339772715033) (lf 1024065) (lf 31339772715033) (lf 31339772715033)) (node (lf 1876181) (lf 3506539) (lf 1876181) (lf 1876181))) (node (node (lf 53328528777241) (lf 12986944727638820388896) (lf 138550948364346) (lf 53328528777241)) (node (lf 1360113478899417126) (lf 132506990739664) (lf 136354877866086) (lf 1360113478899417126)) (node (lf 1414163272303001642) (lf 3195173) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 58829979639883) (lf 83572547584016) (lf 58829979639883) (lf 58829979639883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1456202811108b5 0xe1a28bc1f303c1 0xe621c3c3cf07ea 0xf141c0439987fa) (w 0xe060e7809b0752 0xb4a1e8c37507a1 0x145a28cc1c9039a 0x2a407f451b8416)) (q (w 0x134c13884288a3b 0x148608a81028a3f 0x148e07680ef06a5 0xc5a292c2df05fd) (w 0xb7c1694527863e 0x127421e80108a53 0xebe1f283ae887b 0xec224ec1270379))) (q (q (w 0xdcc1c743b18792 0xe3e1fe83bc86e7 0xe6a1dec3770741 0xef41e0439b87f6) (w 0x11cc1b58476877b 0xd7e1af84e68a57 0x14b6268836b0911 0x10fe24f843f0021)) (q (w 0x10de24184370021 0x110622084a30021 0x10ce23a84330021 0xe2223ac1710149) (w 0x1114008437586ea 0xdde1bb83928713 0x111614d829d06a1 0x421d9c3fd0765)))) (q (q (q (w 0xe2a1fec4670862 0xecc1e3438b86f2 0xe5c1fc837e8863 0x115423a437f8136) (w 0xe5e0cd819f09f2 0xfe604a80970319 0x119e14d829d06a5 0x2921fcc3f908ea)) (q (w 0xfe422ac4f908aa 0xdc41c1447582e2 0xc7c19f43718136 0x6dc075818c8707) (w 0x67c0c7449f8336 0x63c011818c89f3 0x14c608d81b68a5f 0x604299c39b0719))) (q (q (w 0xc7c18a4535829a 0xefe1fd83be8a6f 0x14ee1338539876a 0x14f628082b70a19) (w 0xd661ae835909c9 0xd861b0836709c9 0x126229fc2e90605 0x139224cc48b06c6)) (q (w 0xd9624c836b06ca 0x11be234836308dd 0x4224cc1210375 0x137a217c42f08b2) (w 0xd8c27f45418506 0x24c05c44ff89ba 0xc040fa82c68173 0x45c08245438606))))) (q (q (q (q (w 0xd8c2854545815a 0xcf2285c36109c2 0x5522a3c299053a 0xc12028c051026a) (w 0xa2a2a4c1f303ee 0x36006802505ae 0x109c273827309a1 0x3b407c82d68a97)) (q (w 0x153e04f817a8a9b 0xe742a8c3f507d1 0xbc22aac30d0aa7 0xfdc1b642f18536) (w 0x26c000837d07ef 0xdf61fd83e68137 0x155e1f383fb0799 0x22acc311054e))) (q (q (w 0x3fa1b6c36f06da 0xfec1c2436f8212 0x11f406a84608ab7 0xde61bc83a28abb) (w 0xa221d1c0a9054d 0x11da144c099052e 0x157e09881330326 0xd522b0c2df05a9)) (q (w 0x51a2b1c31b032a 0xb7c1a845658a66 0xf9e2ad83e68acf 0xe7c1eec3e507b9) (w 0x3b4078810287cb 0x15a609981808ab7 0xf62166c0d50599 0xfee1c683d987f6)))) (q (q (q (w 0xf6e1f483f507b5 0x105a1f4c24906ad 0x67c1aa456b809e 0xf3e1fa83ce8adb) (w 0xd0a1fac0310909 0x103c008456f8192 0xfdc1d3440f8826 0x5ea000c1cf0002)) (q (w 0xe9e0dd81b9018e 0x6421fbc2b30679 0xa5c14344138336 0xd741b5849a850f) (w 0x15c612483128937 0x15ce19d80cb067d 0xaba2bac1370631 0xc022bbc1f503da))) (q (q (w 0x2240dc4579824e 0x8cc11780008af7 0x8be04180788003 0x9440a483770771) (w 0xdde09281bc8467 0x15ea2bec08700f1 0x18401b457b834e 0x15fe17c833a80c3)) (q (w 0xe521dcc3c90771 0x56c0de4395874a 0x160e09381b68b03 0x2e22c2c16d0685) (w 0x161e0a981550032 0xaf415580c30685 0xaac00d81e88b13 0xadc19d458b8552)))))) (q (q (q (q (q (w 0x163e18f83508b1b 0x164606781fb05ad 0xd0c2c9c0c50589 0x165e14082a08b2b) (w 0xc0a0e7c3a9039d 0xf241e043a9844e 0xf260f282168783 0x54a2ccc2b705fd)) (q (w 0xa2200cc1550032 0xec0244289839a 0xa1e04c82868093 0x2da0a0c0970281) (w 0x72c11b40b78126 0xca614e8328846f 0xa2a195c29d0655 0x71c0f4428b8132))) (q (q (w 0x4fe04b813e838f 0x39a071c09501c5 0x25407240e7812a 0x7a60e4820481cb) (w 0xc9a05dc0930175 0x25c09e4205853a 0x4ee04b813a827b 0x80a177c29b05dd)) (q (w 0x72428d42038392 0xb1614c82c48393 0xad2163c299058d 0xa5418e42b58522) (w 0xb7614982dc863b 0x32193c39708e9 0x70c000400d8132 0xdee1d2837a8003)))) (q (q (q (w 0x420e7c3c5039d 0x26400840938126 0x25604a80108133 0x4204bc0970021) (w 0x10e4008409d813a 0xe962218010872f 0x421e2c4470021 0x11340084439889e)) (q (w 0x107e20f80108887 0x42223c4510021 0x1c05240118892 0x2e00580a4800f) (w 0x292007c00f0149 0x12a41c440a58876 0xa1e0e682868713 0x262145c2970515))) (q (q (w 0x6fc1cb4099839a 0xe5e25383a4837f 0xf12052c4a90149 0x12d421c43a58956) (w 0x10e62598442878b 0x111a20fc423083d 0x12bc00844238972 0xfe60cf83f88023)) (q (w 0x8da006c0230019 0x7fc1e4443b808a 0x111e1df83aa8887 0x11260058007012d) (w 0x392226c2150605 0x8fc2b840238046 0xc541208318889f 0xc1407a82f08483))))) (q (q (q (q (w 0x2d40ab445185fe 0x3c003842e816b 0x8b418b442f8016 0xf64164422d8262) (w 0x129e0cf835688eb 0xeaa223c44704c9 0xf041e943ab88ea 0x7fc0f282a104ca)) (q (w 0x11740b9842e88eb 0x12ae08485808953 0xf5a257c04f049d 0xf741db41cf839e) (w 0x794141824d0592 0x4ba1ebc23103fe 0x12ce0de81b901e2 0x12d6090819b0375))) (q (q (w 0xd0a28dc2e30601 0x1174217457182d2 0x9dc13c81e0885f 0x9e61b883e284ef) (w 0xf8e18181f50601 0x69c2c0c0810371 0x167609581bc8b37 0x7c615881f10555)) (q (w 0x8a2cfc1e50499 0x6422d0c18f01d6 0x16960cd85a381be 0x5fa2d3c13702a5) (w 0xc6c19e45a9819e 0x16b60b481b68b57 0xaac154801b016d 0x2de15f81e08037)))) (q (q (q (w 0x7be15481ef0b15 0x162e12f825d03c1 0x145a2d7c1750379 0xd0a28bc2430422) (w 0x6841ab45b182ea 0x10409f45b385ce 0x16de0c685b58322 0x6a2cfc2310b3d)) (q (w 0x15405a45898b12 0x16e61758352816b 0x10ee189843b0629 0xb122ddc19b036d) (w 0xb840f045bd8192 0xb0415b80b88b7f 0x170e19281e08b83 0xc0a2e2c2e706a5))) (q (q (w 0x172617185c78246 0x1622257c257095d 0x10ba2c4c34302de 0x75c13d45cb834a) (w 0x173e0b481b88b9b 0x9822e8c23f0b1d 0x49c21745d3847a 0x175e04081ba8bab)) (q (w 0x15e22ecc05302a9 0xadc2c445db8572 0x177e1dc83ec8bbb 0x93a2f0c1db05dd) (w 0x8c412645e38462 0x17961de8182849b 0x17522f3c13102a5 0x175617f830505d6))))))) (q (q (q (q (q (q (w 0xd5c1aa82e90b85 0x116415f82c10b96 0x48421745c388ba 0x6da2f5c3030bd3) (w 0x17ac17582fb0952 0x17562ea82c10b96 0xd8c230836b08ae 0xd74231836708be)) (q (w 0xd5c2bc85ca8bd7 0x12a4122833c8bdb 0x17b417482eb03c2 0x11640f985170b86) (w 0x11841b5845708ba 0x118c1b3845f06c6 0x7822f6c5eb06ba 0x172c10883530492))) (q (q (w 0x7d417c82c10b86 0x17a222cc45d08b2 0x6da22ec3010af2 0xbac25483450696) (w 0x17b422c845d05fa 0x11841b584570bd6 0x118c1b3845f06c6 0xcea17ec45b06ba)) (q (w 0x110a22ec3510a2e 0x172a223c1ff088e 0x11641aa834502e6 0x117e0b9834288b3) (w 0xba41a8833305fd 0x118e07a835288c3 0xcf42e1c2450655 0x55c02b81408b97)))) (q (q (q (w 0x1ac13345e982a6 0x17ae067810284cf 0xff229fc2270a7d 0xff6235800f0016) (w 0xff22f6c11b0201 0x8f418943fd800e 0x47408145ef848a 0x934118853a823b)) (q (w 0xb5410781e88a77 0x11ac1fe45f185b2 0x11ae0b881bc87fb 0x4e40c745f3824a) (w 0x17de04381bc8beb 0xc2a2fcc0f10605 0x3bc08145578aae 0x17f6105822a8bf7))) (q (q (w 0x17fe04a8093020d 0x180623b80d509bd 0x9ea2b2c5650301 0xd541a98603842a) (w 0x181e099830e8c0b 0x51a304c54709e9 0xa3c04d460b8266 0x4842dd428f838a)) (q (w 0x183e01884048c1b 0x10f2308c3d90799 0x179a21ec05900ae 0xde407f817f014e) (w 0x2a426e45e78716 0x16fe2a485be8c27 0x10ea30ac2bf05fd 0xd4a30bc5ef063e))))) (q (q (q (q (w 0xa6422482e70342 0x185c2b9833b0276 0xc5418981cb008a 0x83c16c4617863e) (w 0x17bc21d420f85aa 0x130401884088c33 0x184e30984688c37 0xb5230ec0c70679)) (q (w 0x940f4461f85c6 0xb5407c82d90322 0x15cc22480df041e 0x72c18a80450276) (w 0xc4c30c833b0532 0x2c00383c4804b 0x44c00342d989e2 0x1c21944f1822e))) (q (q (w 0x40230cc4790016 0x2c00380950126 0x3b40814621814a 0x186600786188c47) (w 0x189614e81df0875 0x1882313c0710321 0x18a62ad8621801e 0x18ae1a982490651)) (q (w 0x1c005800f086d 0x84c1784437891e 0x412316c301060a 0x71a317c0c70186) (w 0x79424341c783e2 0x79424241f18922 0x10c18b4631890e 0xb9c31585b28087)))) (q (q (q (w 0x6842db45b38342 0x18ce11f82368c57 0xb521f4c3e90651 0xfa4102463585ce) (w 0x88411284c0840b 0x9bc138842c8443 0x1c40378440844b 0x24c0ac406f88ee)) (q (w 0x9be16f830082b3 0x1a1f4c1ff042d 0x9d426b463782e6 0xd4a112c225084a) (w 0x8541774275863e 0x896112854a842b 0x17d2177c1730379 0x8541aa40438086))) (q (q (w 0x84413d421586a6 0x148c212c24904ee 0x152e07680ef06ae 0xcf419f81f70b25) (w 0x9140eb85948b27 0x8aa2cac5930656 0x67c0db45f583b6 0xd4c21283568c73)) (q (w 0x18ee15b8300884b 0xd4a31ec1730c71 0x5cc19e463f85be 0x190e0ff82688c83) (w 0xa82322c22903c1 0x35416542a18aae 0x191e15e82aa8aaf 0x7600f801d0701)))))) (q (q (q (q (q (w 0xd6427383630a25 0x126c1af848a803f 0xd7e0b4815286b3 0x105a1c0c1130205) (w 0x139212ac25504b2 0x95612a841b04ae 0x1334264825b0829 0x18a4298425584aa)) (q (w 0x44c0d281b684b3 0x386070810284b7 0x18b419e82450b7d 0x177c18844158686) (w 0x41224dc2310bc6 0x139606480c5818a 0x42289c2c10c59 0x13ac31b800b001e))) (q (q (w 0xd0c12a45bf82e6 0x2bc310462984a6 0xcea31bc297050e 0xcee0ef829904c2) (w 0x6e2324c1d9053a 0xff20cec175033a 0x9a2325c1270242 0x734145464d84e2)) (q (w 0x226044819c8517 0x320cec00f0891 0x244147400d852e 0x11262a38592851f) (w 0x7a2289c09f0a25 0x164e16982d5004e 0x10a0cec0a50339 0x11642ea40438272)))) (q (q (q (w 0x116623c86188273 0xa8a2eac3390601 0x153c0db46198506 0x3e4310842e8a9f) (w 0x193e18283030532 0x40a328c1d505e1 0x79415240e781ce 0x194e0538104854b)) (q (w 0x164a32ac0770379 0x2e232bc1dd0536 0xc02002c141000a 0x150a05cc2990536) (w 0xb1a056c0b3015a 0x1dc0ab40b38ca2 0x101411184be8283 0xb4c01380e28447))) (q (q (w 0x6c41a9402785aa 0xb1e15b833c8363 0x17fe005800f0bfd 0x44c08b80a509e2) (w 0x2c007842289e3 0xac2211c4f5000e 0x178c26441c7838e 0x130a328c4e309a2)) (q (w 0x82261c4fd03ca 0xf40c7402183f2 0x8e011818e807b 0x16e20fcc2eb06ad) (w 0x63227ec2eb040a 0x3c04c465981de 0x196e14b80070016 0x5cc32ec117036d))))) (q (q (q (q (w 0x198609b818c8cbf 0xca2102c20506a5 0xca610a82050bc2 0x17861928243067d) (w 0x198e0fa81f30685 0xcaa187c5df061d 0x3d4102432b826e 0x2cc31643298652)) (q (w 0x55c058819c8167 0x172c2b845df82aa 0xcf42e183428ae3 0x199e09981488ccb) (w 0x103a320c6410cb5 0x4202bc05700b2 0x13ac007800b000e 0x3c00380948023))) (q (q (w 0xa8c3088556881f 0xbec19e46118152 0xc32334c1b706a6 0xf6e141855707b6) (w 0xf6a325c1530c95 0xadc00d466b8266 0xc341f380fe8cdb 0xe9414180a907cf)) (q (w 0x192c0a281330cda 0x294049865b0212 0x10cc090842f01aa 0x2542b08011031a) (w 0x3c005800705b2 0xc7c32d819d014a 0x14c4334831b053a 0x10ce0db81210b06)))) (q (q (q (w 0xa8c18682b30b55 0xa0c05483d10aa2 0x5fc1d2839f073a 0x51407e80d50cda) (w 0x17b421745838266 0x158400885830b57 0x2540cf8459032a 0x196c0ce853705b2)) (q (w 0x3c00580070126 0x694052832d0c12 0x54c1fe45838866 0x3c00380930b06) (w 0xcb4304800b033a 0x160e21981a5014a 0xb0419e834b0af1 0xcf2219c5830866))) (q (q (w 0x7fc2684583863e 0x184422c45ed897e 0x6cc310818d0272 0xff4052809505b6) (w 0xcd417d82b302d2 0xadc1d282830672 0x2c0078007078a 0x196c14d819d0a6e)) (q (w 0x5cc16f82eb0022 0xfec0a341398866 0x4cc19cc0a90aae 0x56c0cf84590c9e) (w 0xbec0b483fd05b6 0xadc1d2828305f2 0x2c0078007078a 0x196c14d819d0a6e)))))))) (q (q (q (q (q (q (q (w 0x5cc16f82eb0022 0x4e40dd43fb8866 0x61209cc3fb05f6 0x12a406a855707ca) (w 0x10fc20f806b0c42 0x1164099813904ee 0xe9414183fb031a 0xb6c17d82bf056e)) (q (w 0x29404a816907fa 0x1c1e282df0022 0x67429b800b001e 0x5cc175865b0536) (w 0x24c2d541398866 0x2940058007012a 0x5cc14d82eb001e 0xa0c19c42fb8866))) (q (q (w 0x67c0c643398266 0xe9419c845907cb 0x4e417d80fd0036 0x4429b83c5012a) (w 0x2c0ce800f000e 0xbac1fe865b014a 0x56c14d82db05be 0x4e6219817302d2)) (q (w 0xad41048239039d 0xc4418681eb017e 0x3fc15182a7059e 0xdd414180d50672) (w 0xdf41c883dd07a2 0x2a40998147071a 0x2fc2b085be817f 0xb641f28459028f)))) (q (q (q (w 0xe5c0df83a50a6e 0xcb41798097012a 0x196c0b483fd02b6 0x2562198173014a) (w 0x38c29b814705b1 0xcb4179817d0276 0x196c0b483fd02b6 0x38e07e843302e6)) (q (w 0x11e40a3c19f06a5 0xa3425284e901c6 0x5cc04a8007053a 0x9ba04ac1390866) (w 0xb6405f85bf0362 0x51c22c813b0a6e 0xa3414c84a509d2 0xbcc04a800b053a))) (q (q (w 0xff409c815b065a 0x10cc0b9865b02d2 0x5d40ec833a812b 0x5cc04a800f053a) (w 0x5a407e866d0866 0x25621981730cb6 0x10bc08d80b90c41 0x2562198173012a)) (q (w 0x38e05380cf0201 0x95c2f1843104fd 0xcd42dc4147809e 0x69409084330602) (w 0x110204ac139012a 0x4e6005800f000e 0x2ee05d800301cd 0x6ea073c4db0271))))) (q (q (q (q (w 0x37c31a4139810e 0x6fe30784be8363 0x181a0e7c2bd08bd 0x179413441eb8462) (w 0xad60578646851b 0x8de18c8241046d 0x90626483630999 0x9da16cc35d0991)) (q (w 0xbce175835707c6 0xc7217dc27104cd 0x162c1a143198472 0xce60bb82e90582) (w 0x182a19dc36b0991 0xcec24343978ca6 0x182c071817e8677 0xd5618f835481c7))) (q (q (w 0x132a1fdc08508d5 0x904264809506ce 0x90616c84cf0676 0xc4216cc2810aad) (w 0x185a18cc30d0632 0xaf4320433b850a 0x107e022813a87fb 0xb5a217c2df0605)) (q (w 0x2da218c0eb01ea 0x2de181830505da 0x2dc176c2270c89 0x11ae1f184248867) (w 0xe0c2c181f70b79 0x60c2c88268894b 0x9e613c82dc8953 0x5bc15d825f0685)))) (q (q (q (w 0xaee1ec82ce84bf 0xc02166c1ff0599 0x2c0ac42dd882a 0x674052800f000e) (w 0x1056077819082b3 0xb721d1c1e50745 0x3c431d44cb8582 0x49c26544cd81f2)) (q (w 0x100c10f84088997 0x3ac209421f8442 0xd6c27042218b76 0x155e13083428807) (w 0x103a2c8c3f50801 0x9d2207c0a50016 0x196a2d5c3550c06 0x68407345bb8ae6))) (q (q (w 0x16fe060801a8b7b 0x5622f2c1e30499 0x68432c460382d6 0x180e30181548c0f) (w 0x6322dac0ef0b69 0xb0405240238046 0x184619f833d0b16 0x4a616081290601)) (q (w 0x18d632d840f05a9 0x10522d1c1a10b45 0xb942c544158342 0xaf421d8287039a) (w 0x5dc2b9858304ba 0x190614d831f033a 0x3ac192846b016d 0x68420a81910b72)))))) (q (q (q (q (q (w 0x7e60d081f88c8b 0x54a094c3390251 0x191e003800b0126 0x67409b84150409) (w 0x111220ac467031e 0x192e0ee81df04f6 0x105604f81a10829 0xf8c18182110455)) (q (w 0x67420781928c9f 0xce417580e68ca7 0x9ea32cc4a309b6 0x7e41248303044e) (w 0x89e09185b905d6 0xbf2334c19d0c05 0xce421b43f587ea 0x120c24783530b72))) (q (q (w 0xfd61fa84008673 0x4b22dcc083037d 0x2c42f4412d8192 0x19642e380e68cdf) (w 0xbf41b585b88b8f 0x20e04185908b73 0xb5c21783e30bf9 0x16e4041459185be)) (q (w 0xadc1a1408385fa 0x634303840e8b73 0x181c2da819c8c0f 0x37c2db45b588ce) (w 0x181e19d85b50c6a 0x16ae1c1825d0b55 0x19c03182470091 0x18e0d086528093)))) (q (q (q (w 0x640ab80170091 0x17f4181401780aa 0xd74238404987c6 0x2c33683a480ab) (w 0x19e003800f0cb6 0xd0a091c1230a35 0x91e2c581e1057e 0xbfa1d2c2c10685)) (q (w 0x191a096c303025a 0x15742824635833a 0x19a40b585de8c8f 0x89e179822682d7) (w 0x1092329c1cd0b25 0x89c07346698aee 0x128c26d81290b7a 0x19b6195833e844f))) (q (q (w 0x4a432c846b0b8d 0x1772235c4a309b6 0x6322e3c2b703de 0x185c17382d10c82) (w 0x179415742d184ea 0x162c2dd45dd84a6 0x9d430b82e705ca 0x2642f845bb863e)) (q (w 0x2743014099802e 0x26204ec389012e 0x14403680710316 0x26603c805302aa) (w 0xe9215dc2bb0709 0xb841d443a582ee 0xa9605482a48753 0xd5c21282110ca5))))) (q (q (q (q (w 0x9bc21782df03ea 0xcfc125806483eb 0x1960b7858b048e 0x103c005865b0be1) (w 0x131c018840c848f 0x186030822e8497 0x8be0aa818900f1 0x2c003800f0871)) (q (w 0x4cc11883108bcb 0x166412f84248be3 0xc0407c862c84bf 0xb5407680268c07) (w 0xc4c20f831485ab 0x4cc29384e2883f 0xd442b2823f0262 0x1374192806b0152))) (q (q (w 0x18ec21981af084e 0x196407381950352 0x128c26d812908d6 0x101408784e109a2) (w 0x11a4084845b021a 0x137a0d7c36b06ca 0x10ce16d82df059a 0x6bc029806506c9)) (q (w 0x43427084050a7e 0x136c0418109021e 0x6be1b5845b0946 0xc7c1d18281083d) (w 0xa0c15d80fe88d7 0xd5a15dc5ed01aa 0x164c29fc2d3041a 0x137c16f864185aa)))) (q (q (q (w 0x137414480a90576 0x194e271817d08b6 0x109416b81950b51 0xc941a186630392) (w 0x133433441c988ba 0x5dc30580e7014e 0xe541bc81c902b6 0x17c416f852507de)) (q (w 0xadc2e382810516 0x136c27181330ca6 0x16a626884c90946 0x7a410c85c90015) (w 0x4a40fd820d042e 0x163c26f840505ae 0x10cc06780d50062 0xe2c1d883d901fe))) (q (q (w 0x11ac1ea83d3079a 0x128c26d81e50152 0x11a40be84bf09a2 0xba422e85988867) (w 0x137415b858d0b16 0x13842d4831f0866 0x116c25184db06d2 0xdac1b284690992)) (q (w 0x171c26e4433835e 0x128c26f828b0576 0x14fa15dc4e308b6 0x3c31a446b85aa) (w 0x97c05884cd0a7f 0x97e029816f02ae 0x5f415d828908d5 0x9dc00b42bb85d2))))))) (q (q (q (q (q (q (w 0x5e2c1858f0b82 0x754174825f0576 0x13840ab8065014e 0x14c1b2836902de) (w 0x136c04181af0866 0x39a0d7c36b0946 0xd6213bc58b074a 0x89c20241af835e)) (q (w 0x424087810d09c2 0x136c2de8606821b 0x33c034855e821f 0xdf407f826b0622) (w 0xf4c1e6838b0782 0x8c414183a307aa 0x19642e842278152 0x138c18f83130876))) (q (q (w 0x132426e8287044e 0xd4a113c4df09a2 0xc7c0bb86590b7a 0x171c15b828b0b06) (w 0x128c26f85ed044e 0x4b2113c4bf08b6 0x37c10580e70252 0x136c2b0859305a6)) (q (w 0x160a096c2df0946 0xb442de81770582 0x43c094860e8577 0x89c09682bb0512) (w 0xd641b4810d09c2 0x116c25f84a309b6 0xdac23481af08ee 0xa0c2ac410d86ca)))) (q (q (q (w 0x8bc0c8410f83ca 0x2d4037809d01ba 0x137c08784dd02d6 0x14425f84a309b6) (w 0x8c40ab80a70262 0x5bc0aa813709c6 0x1324268847700a6 0x14c23b816f0132)) (q (w 0xdac0d7810d06ca 0x4cc08740518106 0xc7c20f406f8462 0x1bc24b83650133) (w 0x1194054847306b2 0x110c13e859e813b 0xe8c1e983b10772 0x5dc30840b58506))) (q (q (w 0x6840c4806303b6 0xc7c29b83390876 0xd9c24a80b5092e 0xa1c04e835906ca) (w 0x1194245848f0922 0x124c2448485090e 0xce4266843680c7 0xa2c2c1831f02ee)) (q (w 0xd9c24a85c7056e 0x122c1ac8365013b 0x14422b80630906 0x86c10e800080c7) (w 0x85c1328033006a 0x7ec2a6865a8003 0xc420081290002 0xf4c13683b10782))))) (q (q (q (q (w 0xa241d185bb0b1e 0x125416f86410502 0x123c1ac836506ce 0x120c2458435091a) (w 0x7c40318489090e 0x115c2328491090a 0x11841d2400180a2 0x37c105820d048e)) (q (w 0xb7c2b082d30b26 0xc409484008067 0xa2416881a10cb6 0xd941b384950066) (w 0x122c247800106b2 0x144242848308ae 0x1174292400180c6 0x17f201ac2b705be))) (q (q (w 0x29c09184310aee 0x56c0bb860b00ce 0xadc14f81330392 0x43616f85990c76) (w 0xa7c03381a10c0d 0xe9406085dc80cf 0xee4086847300ce 0xfbc1f6839506f2)) (q (w 0x8c4140831b0616 0xadc16f80350c76 0xcec24a84970b8e 0x41ac836506ce) (w 0x123c243848900c6 0x14423284830916 0xd616181e08003 0x1622031c37f02c5)))) (q (q (q (w 0x6c421b406783de 0x4c4053810e821b 0x12240aa81570462 0x124424b8053090e) (w 0x1214000836502de 0x97421d410f80a2 0xd640878383063e 0x124c000836502de)) (q (w 0x11aa087c28700a2 0xa22019c2df0066 0x1940ea8033002e 0xb7c0b7805302ae) (w 0xd64241848f021e 0x1442458367092a 0x5e041800106ca 0x120c245809d06b1))) (q (q (w 0x97a019c01700a2 0xd641b3849505be 0x400b848b0066 0xd94028848f0906) (w 0x5e04281b88003 0x3ac2074033833e 0x196054861880a3 0x1304041c0b50481)) (q (w 0xd9c269836708da 0x25428484fb0a06 0x20c262409d86ce 0xd8c26a846f06c6) (w 0x27427f85050a1e 0x20e17e800106c6 0x902019c03308ed 0x11a405484bf00de)))))) (q (q (q (q (q (w 0x138c26e803309a2 0xbf4000808309be 0x67c2da82048067 0x143c05f847c8107) (w 0x27625b84f30a0a 0x39c087c1a509f9 0x142c27f809d06c6 0x5c4041846f06c2)) (q (w 0x4019815b02ea 0x172c2d8403385fa 0x64c0cd840e8107 0x2d4267409d831e) (w 0x131c28384d706ba 0xd7423885010a22 0x2a403784c8816b 0x157c186406f89a2))) (q (q (w 0x190c067834900d2 0x7fc13982cf0592 0xf041ec837d09a2 0xacc15183d3079a) (w 0x11dc0448083084e 0x139c054828300de 0x137c23484e309ba 0x7c0ba80b5097e)) (q (w 0xce17e80010066 0x5d419384fd0651 0x67c1a381bb0372 0x1412041c08500df) (w 0x2d62838503012a 0x5c428584fd0845 0x69c2cd812382ea 0x1ac06a828c8253)))) (q (q (q (w 0x4b6214851f08f6 0x157403582710519 0x4b404a847d0856 0x48c0dc412d85fa) (w 0xd9c094812d032a 0x48e000808506c6 0x12f400f853d00cd 0x19e1ae8367053e)) (q (w 0x7fc26080950989 0xd9c00080670246 0x2d4019828b06c6 0x41b3836306ba) (w 0x135404a84d28247 0x48c1b1836700ce 0x48e000828b0066 0xf0413582310991))) (q (q (w 0x7fc03581850742 0x15ec21384d101aa 0x39a094c13302ea 0x166c27e816382e2) (w 0xef4135416b834e 0x5ac213806b030a 0x7fc27184c90462 0x142c26880d5097e)) (q (w 0x138c09984bf0252 0xd6c2e384e08253 0x4a40b5c4e7003e 0x128c26f846908ee) (w 0xa2c17e80010246 0x20c03341238066 0x414580330246 0x128c041816a80cf))))) (q (q (q (q (w 0xa2c019812300ce 0x3c11b40338002 0xa740908067833a 0x166c20f81bb02e2) (w 0xdba041c085034e 0x6541e181bb0716 0x9c4035812d04d2 0x20c26a842b03fe)) (q (w 0x157423e82fd010a 0x48e09084228107 0x2a428280830989 0xd9c1b1846f0a16) (w 0x4143809909fe 0x196a041c03305fa 0x6f40938129834a 0x126432d412d8372))) (q (q (w 0x4b609681710252 0x160c0dc82bd0251 0x304155416b82ea 0x5de0b881bd0192) (w 0x6ea0c9c1a50845 0x48e04a81930246 0x5dc09180990a15 0x4b40b5850a8133)) (q (w 0x20c1b180850132 0x8a041c0330002 0x8e0938121033a 0xc9c175864f03f1) (w 0x119c1a380230c72 0x22c0dd4099833e 0x67c23380230132 0x5d404485aa8047)))) (q (q (q (w 0x20c0cf80230a16 0x672011c0330002 0x48422a4033853a 0x7c04285af024e) (w 0x20e011800106ba 0x2261b3835d0a19 0x140a011c0230106 0x1142041c47b01aa)) (q (w 0x7640ee82990456 0x19e32d80668133 0x1892091c0b907f6 0x48c09380670cb6) (w 0x6940b14067896a 0x7a091c1bb037a 0x494307412d8b5e 0x58e0428123097e))) (q (q (w 0x58c073811f0c1d 0x48e04284bf0246 0x6fc2f9811f01cd 0x40428123025a) (w 0x1762011c02305fa 0x55a091c17f0262 0x3fc053812d80a6 0x354091839f06ea)) (q (w 0x6940ca801108b2 0x59c0de81090372 0x44060812c8023 0x14fa008c167037a) (w 0x2140084123814a 0x46000802305fa 0x6f2096c08b0b39 0x40118167010a))))))))) (q (q (q (q (q (q (q (q (w 0x4b404c812282c7 0x58c09381210022 0x58e000802302ce 0x48c22a835b09dd) (w 0x6f40dc80f10be6 0x401181670116 0x55a008c1630022 0x6f4259816b8182)) (q (w 0x5de0b3808500a6 0x401181630022 0x49c04c81588023 0x19c0de84b500de) (w 0x59c096808500a6 0x19e00880010046 0x6e40aa81890af9 0x59c042805302ee))) (q (q (w 0x4011801100ce 0x15ec32582468023 0x8e0de81b901e2 0x91c32d829b05a9) (w 0x1be01882fc80cf 0x6e407880670021 0x26600081bd024e 0x4b601883670811)) (q (w 0x4b40acc3670981 0x26400880230be6 0x183a011c00105fa 0x12fc073812d8be6) (w 0x6f40dc80f10046 0x222011c00105fa 0x19a011c0230132 0xbf40788011025a)))) (q (q (q (w 0x6f401184bf0002 0x1532011c0010372 0x8a024c2e30092 0x182011c001010a) (w 0x150c0f48285001a 0x3b407b854d0c3e 0x2e41d4806705c6 0x5c40ba812b0272)) (q (w 0x1241234061810a 0x9a024c0b90376 0x48432d82470536 0x5c404280610092) (w 0x142c00080110046 0x8e000802302ea 0x17cc25a80b9048d 0x122030c08b0256))) (q (q (w 0x126030808507f6 0x186123865b0cad 0x4402481270242 0x6e2024c0230002) (w 0x4404280610336 0x142a008c0230002 0x124000801102ea 0x6e40cf80888023)) (q (w 0x1312030c08502e2 0x1840df406786c6 0xbf402480850be6 0x600080230022) (w 0x17a2008c121036d 0x8e05882bd0b06 0x1792024c2df0bb5 0x47c09c406189de))))) (q (q (q (q (w 0x67420783e48117 0x2c60cf809988ce 0x6e40db807702d5 0x21c1bb412d82ca) (w 0x59e0d2808a82c7 0x5ae20e8257099d 0x30406485a70ae1 0x15d42b8417182ca)) (q (w 0x132c16081cd0396 0x5de0b280a1013e 0x177a0d7c1650939 0x72603b80750442) (w 0x55c0aa81370b29 0x5c417780770392 0x5de0b280a102ee 0x14da0e4c6090339))) (q (q (w 0xb7c01341cb833a 0x7be3378288839b 0x7e623f80d50a0d 0x852008c1a50021) (w 0x6942e2421b88c6 0x89e18f8448843b 0x27c09382b90c59 0x3c049835e845f)) (q (w 0x161c00285e8801f 0x24e1788306800b 0x8de20580310989 0x15a010c0cd0041) (w 0x254087405780a6 0x43e051854a819b 0x150a01ec03f0079 0x28c32242478172)))) (q (q (q (w 0x8e0b6802284bb 0x2da12fc29304f1 0x151c2ca40b78146 0x9c605182f284d7) (w 0x9c2139c0b905b9 0x75c2fa42718352 0x9f60cd808a84f3 0x392142c0ef081d)) (q (w 0x2c007429381d6 0x5c405281c9000e 0x3c40b48547065a 0x6ec0758098801f) (w 0x91a04cc19f0cc2 0x17ec05640b38166 0x2ce06280b2815b 0xe3c0c0822d04cd))) (q (q (w 0x59404c41718732 0x67c0dd81b90652 0x6440d0800a8133 0x8b406e800a845b) (w 0x178c26182508017 0x158407681cc845b 0x91e2a98568839b 0x72150c2830541)) (q (w 0x7602e805f008e 0x11e14b829b05a5 0x113202fc12705dd 0x83421882bb8422) (w 0xb0e1608584841b 0xa5c05082990035 0x1ac0cb828c8037 0x137c21385ed01aa)))))) (q (q (q (q (q (w 0xb460ea85cc832f 0xb4e1b3836b0929 0x108a033c067097d 0x48416ec0e706c6) (w 0x137a178c12705df 0xbf406a864706c6 0xd8c268417d82fa 0x1ac0b842f389aa)) (q (w 0xc1e1fe828682e3 0x131a003c0070bfd 0x139a193c4bf06ba 0x1292044c0890806) (w 0x196c0e54329818e 0xce616082fe8397 0xd7428480950a21 0x40c17e434986ce))) (q (q (w 0xb0422f435b8062 0x2ee05d810486bf 0xa3205bc121016d 0xf3c2cb428d80d6) (w 0x7ec10b83ad089e 0xdbe2ad85ac86c3 0x17e21bbc1730c41 0xc942c6437f85d6)) (q (w 0xd8c1a4850e8707 0xe6614184908717 0x121d1c16d02a9 0xb0419a8437022a) (w 0x16181859905fe 0xb0c21b811507e9 0x21d4c51707c6 0x31c21b8179022a)))) (q (q (q (w 0x123c21283e30cc6 0x57c12f43ad8906 0x10920afc41102ba 0x123c00282ed0752) (w 0x9d424582d30906 0xd641a9832506ae 0x340f4400586ca 0x10dc2d181b10862)) (q (w 0x84428b83e30586 0x9d4241848f084a 0xa24086400d86ae 0x9d400685990672) (w 0xf043218484801b 0x1a4098830d07da 0x1224075825d031a 0x12441608283086e))) (q (q (w 0x120c181859905fe 0xd4c18d8275092e 0x34249835704da 0xd6424582d3000a) (w 0x1b4168400d86ca 0x145c161843704ba 0x123c002800d084a 0xd5c24582d30906)) (q (w 0x19aa002c36506b2 0x124c23980bf02be 0x8342db82fd0002 0x81c07480eb022a) (w 0x124416081e1086e 0xc0c2cc82ff0c2a 0xc940028465075a 0xd4c1ab84970636))))) (q (q (q (q (w 0xd1c1b2832d04ea 0x1234241848f06b2 0xb4c1b38481086a 0x198c13040058916) (w 0xc94006c0010686 0xc0422e8119018e 0x123c1ac83650582 0x43624582d30906)) (q (w 0xbb4200835b0909 0xd641b2815f864a 0x122c1698483091e 0x5e429080008363) (w 0x6c41a88517067e 0x27c2478483028a 0x122c16980f101da 0x27e1ac800506ca))) (q (q (w 0x9fc24b8171078d 0x18c424382570a76 0x5bc208807f00d6 0x9b428b8489067e) (w 0x654241848f06a2 0x12440d084730432 0xd9424582d3099a 0xd6400281a90842)) (q (w 0x3c40af809f08ca 0x1424582d301da 0xd941ac848f0906 0x1fc086843680ff) (w 0xdfc160843680ff 0xb4c002807f05fe 0x161ac83650916 0xd641a9837f01cd)))) (q (q (q (w 0xda427082ff0582 0x1fe1b2800506d6 0x13241188475097d 0x137c136828309a2) (w 0x3ac078820f06ae 0x39c0f0828909c6 0xb0403f8325063e 0xbfc30a84dd0566)) (q (w 0xd641b283030b32 0xda427084a309b6 0xa2203fc00506d6 0x65c0e682d706c2) (w 0x12fc0f2811d05fa 0x8641b484e104f2 0x84413d84d10992 0x128c26d82d1084a))) (q (q (w 0x148c295836b09ba 0x15cc07382b30b7a 0x10941c1832508ba 0xd641b282d104f6) (w 0x145c108836909c2 0x141b584db0946 0x454037409f80fe 0x12fc063840501ce)) (q (w 0x1be1f186630452 0x158426f8447097d 0x163c27182890462 0x6a408784dd013e) (w 0x1bc2128219099a 0xda427084c909a2 0x128c26d835906ca 0x27e03f800506d6))))))) (q (q (q (q (q (q (w 0x31c19280010aad 0xb04180845d0232 0xd94037809f01ce 0x138425184db06b2) (w 0x141b5807f06d2 0x464063800c80df 0x137a006c2c10602 0x164415981e50542)) (q (w 0x1334076830109ba 0x12fc00680e701e2 0xc6c192823105da 0x163c1ab835109c6) (w 0xd94268806f04da 0x138425184db06b2 0xdac264807f06d2 0xabc26e4005800a))) (q (q (w 0x14b2006c1e303ca 0x9441db83af07d2 0x86416f84df001a 0x11a402780c304a6) (w 0xcf417580e702da 0x162c20b84c905f2 0xda427082e90afe 0xa6c25183590916)) (q (w 0x3625f8365000a 0x13442f683ab0885 0xaa426e82830992 0x138c14584bf03da) (w 0x34192831f03c2 0xa6c1b2821905f2 0x137c17484a305b6 0x122c1b484e105be)))) (q (q (q (w 0x1372006c359000a 0x31c155862907ae 0xa2c16083050182 0x137c18f80e709c6) (w 0xc12037c4d10992 0x39c03fc2c10c3a 0xda4270805b00de 0x1be251827680b7)) (q (w 0xb6c16f800d00b5 0xbac174806f082e 0x1414d836909c2 0x12fc245836506b2) (w 0x78c15481f0801b 0x4c40f1823280b7 0x8f41438317055e 0x152402781e10bde))) (q (q (w 0x30c0b6857308ca 0x160c18f815b018e 0x120c16f82e90536 0xd6417584370582) (w 0xd94169836b000a 0x1212037c00d04ae 0xb7c249821907d2 0xebc002835905a6)) (q (w 0x1bc24b824d076e 0x27e006825706d6 0x30418582ab0731 0x27c03f83050636) (w 0x124c12683b506fa 0xd9417584370582 0xb4c16f828b04ae 0x125c1188359000a))))) (q (q (q (q (w 0x1fe006836b00de 0xa2c03f805b0909 0xb0416f848900de 0x141ac82eb086e) (w 0xdac243836505a6 0x162c1d2405b801a 0x1bc02d841080df 0xbac1748483086e)) (q (w 0xa6c00682d306d6 0x161b28359000a 0xf9a006c24703d5 0x2a02dc0a90266) (w 0x13c4082400b80e2 0x1fe0b2865c80df 0xe0204fc2b90609 0x1d40dc410d81b2))) (q (q (w 0x4560008260821f 0x142080c2270201 0x9d42db4119818e 0x16e207ac0eb01ea) (w 0x18ca08ec2c70b86 0x10e2b683170086 0x4660dd81190371 0x97a0a2c06b0c99)) (q (w 0x584205415f8412 0x3c0de416187fe 0x12b2007c1690b9e 0x5c60e081c50592) (w 0x5e621780c90a49 0x68c0c880810231 0x7dc336406d80da 0x4dc33282c503ae)))) (q (q (q (w 0xc6c187824e832f 0x110419f823104ae 0x4c41e28115087e 0x74409b814f0096) (w 0x15c09a809703a6 0x15bc028404b887a 0x12c083810504c2 0xe240e881d300a6)) (q (w 0x5440a78135012e 0x1462a084dc8097 0xc0a025c0590095 0x3c403b803704f2) (w 0x14c010862701f2 0x67402580dd0006 0x53c2a386650582 0x3dc0c84021826e))) (q (q (w 0x1c402982610042 0x67402580dd057e 0x53c2a386650582 0x3ec1814021826e) (w 0x80c014403781e6 0x1c413c80370053 0x67402580dd0c3e 0xa242a386650582)) (q (w 0xcac0ed8137023a 0xde0a78021067e 0x374038802b0051 0xcac0ed8037033a) (w 0x37430f8021067e 0x4741608289033a 0x53c2a381370cca 0x25400240218096)))))) (q (q (q (q (q (w 0x71c0cb40218042 0xc0a8814f0016 0x4b2001c04b0042 0xc005c177033e) (w 0xe00281370516 0x77c14c82610681 0x53c00181d9053a 0x2c0e4400380a6)) (q (w 0xcb400180050b4a 0xe0258071029e 0x2e10f822309c1 0x860b682c10cc9) (w 0x840ab85df04d5 0xc09b819d02da 0x151c0b786488007 0xa603a82208043))) (q (q (w 0xae0cd810f0441 0xae0158169003d 0x16cc20a80750131 0xa42e74037819a) (w 0x66c015803702d2 0x4b40ce4029826e 0xae014819f08ce 0x18240014037803e)) (q (w 0xac01b832d02d2 0x1dc00740038052 0x3e0b4800302aa 0xf421c83670881) (w 0x3c0cf80950a5e 0xc0b481550032 0x48c0608654801f 0xc0aa8153093e)))) (q (q (q (w 0x13d41b184da8033 0x6600780190053 0xb72014c00f0051 0x1d408c402b82ca) (w 0xac0cd818d006f 0x640b28029013a 0x17ea001c003001e 0xaec13d400f8226)) (q (w 0xd5c124850b04e2 0x44c0d2800f06a6 0x64a007c3630972 0x1fc21140198a8a) (w 0x7c1b1800f0032 0x66089836e801f 0x142a014c0ad00dd 0x28c014403d8032))) (q (q (w 0x6600c803d0226 0xa600c854501cd 0x640b480210245 0x3e00780288033) (w 0x3e00785450031 0xc0db80810355 0x6d4096401982d2 0xcb430481230032)) (q (w 0x6bc044401982d2 0xcb430481230032 0xca42f4401982d2 0x6f2010c0230182) (w 0x48c04a80210282 0x5a4001832d0c12 0x5a432a40298032 0xbdc2f383ee807b))))) (q (q (q (q (w 0xf6c028830d01aa 0x138426e84e309be 0xc00782fd08ee 0x5fc14185548097) (w 0x11ec27d80830a06 0x4c402583670692 0x3c17e803d0746 0x6dc0ca8023012a)) (q (w 0x7bc16a800302d2 0x1124113831b0696 0x8c01081b70052 0x3c0918019012a) (w 0x5a419686090006 0x6608f85f68007 0xbf40b484bf0c1e 0x186a010c003001e))) (q (q (w 0xbf41b3808902ce 0x641254023801e 0x841ae80230022 0x3c17e81690006) (w 0xd5c15d822a8007 0x7c17583e30606 0x7a008c1210272 0x8da008c011034a)) (q (w 0x19c00cc60f06c6 0x166c325812302c6 0x4401582fd003e 0xc2858003001e) (w 0x5f41b184768007 0x254193400f8c8e 0x30c207401180ce 0x95c02782508043)))) (q (q (q (w 0xa618f821a8047 0xae20283630815 0x1201ec29b0509 0xc7c189404b8716) (w 0x14e06f861e80a3 0x1092008c0110009 0x294003405788ce 0x16607880f4800f)) (q (w 0x10a00ec07d0039 0x21c13c4043833e 0x13442f6828c80df 0x109c1b3842880e3) (w 0x1f6272826e80ef 0x27a03fc31f0ae5 0x158c0f54097824e 0x2661be839b0ad2))) (q (q (w 0xa9a03fc07f0395 0x99a04ec1e70156 0x28e11885e30a72 0x10c0ce83290c79) (w 0xfcc18e4043863e 0xd8c1ae80b4814b 0x13c12040ab800a 0x18b42728006815b)) (q (w 0xd1c05c810301b2 0x40c07680b2800f 0x2cc11782588167 0xd1c29886030172) (w 0xadc31180ba8167 0x14c430180b30a26 0x2ce0038003068e 0x11dc213819900e1)))))))) (q (q (q (q (q (q (q (w 0x204112835d09be 0x4640678007068e 0x2e41bb81030c46 0x17ac32340078166) (w 0x44c08b842280e3 0x1c6002864700e2 0x24604780910595 0x7600e823b00b9)) (q (w 0xc0a025c04b09c5 0x38a02bc3e300ae 0x176099839506f2 0xd9c20d80950831) (w 0xd7420e80b386c6 0x67c2338020816b 0x6dc0868103020a 0x44c0584021833e))) (q (q (w 0x11a2010c021022e 0x105a05dc46d06ce 0x6fc17e40b5816a 0xd9c0a384d28183) (w 0x2c05d80c10166 0x12c010824104fa 0x5d4136807b019a 0x46407581b7040a)) (q (w 0x3bc253819f08ce 0x153a066c0030c56 0xc29180eb063e 0x1641d340dd833e) (w 0x1660cf80030376 0x104a06fc0210001 0x37c06e805900ea 0xcec0214059819a)))) (q (q (q (w 0x119c001831f042a 0x10e04a8059033e 0x31c06482430689 0x1b405886050c7a) (w 0x155a03ac19f08ce 0x31c064824905a2 0x1b403a80b10c7a 0x1b602c819f08ce)) (q (w 0x1d6269836709a1 0xda066c3670831 0xc2db818f08ce 0x51a01bc19f0086) (w 0xd9c23684d30a3e 0x12c00580c1019a 0xb4039807b0482 0x2401d80e505ca))) (q (q (w 0x49401b813f0316 0x2c42db81190c7a 0x254021806d094e 0x840cf84670006) (w 0xc1d3400b80b2 0xde005819f005b 0x2c059804f08dd 0x11a201dc0030482)) (q (w 0xc120803b0ad6 0x52c01881608077 0x79412883bb072a 0x95417e80670152) (w 0xec01082410016 0x2c27f8037010e 0x86001800b08de 0x84c06185770455))))) (q (q (q (q (w 0x49c04b85db036e 0x21c02c819f0162 0x13c32840218042 0x2c2854037882e) (w 0x2c01640218042 0x5a005c19f0042 0x67c02c800b07f2 0x20c1b386008017)) (q (w 0x3e17e800f012a 0x5e26f83670155 0x3c23b835d03f1 0x5c06a80fd000a) (w 0x39c1ae8454801f 0x12d404a805f0043 0x31c058402d800a 0x7c0cf81b90376))) (q (q (w 0xee00284b5005a 0x67c0dd80290b6d 0x3c01d80890a16 0xee06780050006) (w 0x10e002800b0111 0xd742804059801e 0xd74250405f89ba 0x19e00280950976)) (q (w 0x1b627b835d09b1 0x1ce206835d0809 0x14007800b003d 0x20e0188326801f) (w 0x25e00284130041 0x9840ea81f30125 0xb041af833d048a 0x64420980970366)))) (q (q (q (w 0x82049c005012a 0x1ca04bc0050336 0x2ae04380838106 0x16400780950076) (w 0x2d4002400f800a 0x166056814c8077 0x19628e838700c9 0x14001805508d1)) (q (w 0x2c61fb806480ab 0x1409081270041 0x2cc04a82dc8167 0x2ce00281270242) (w 0x2414940b58112 0x1400185b7027e 0x142c014813d0052 0x2cc07e80050006))) (q (q (w 0x7940084009816a 0xa040f182ad09fe 0xf741dc82cb04a2 0xc041c8839305b6) (w 0x13c06580c30292 0x21401d817b04aa 0xc120815b08de 0x4c40078095000a)) (q (w 0x2400281b70376 0x2b40a440b3802e 0xa0416583e1072a 0x10c09d804500a2) (w 0x56c098827505b6 0xec00180bb002e 0x31e002850b02ea 0x2cc063800b0279)))))) (q (q (q (q (q (w 0x140db800f0006 0x2ac0dd40b38012 0x2605980050012 0x2ce23b836308f9) (w 0x31e23b835d08fd 0x14414383fd0cb5 0x4ec09e8045063e 0x142c044819f034a)) (q (w 0x107a022c0050006 0x176c16d834b05b2 0x146002819f0006 0x14427f80a900b1) (w 0xe7c1ce83dd06e6 0x49c1fd817f0076 0x4f416e846f0166 0xc0cf81a5012a))) (q (q (w 0x14600281950262 0x1e405680850075 0x8202cc005029a 0x7c002822f099a) (w 0x5fc299805880f3 0x4ec063803f0082 0x65409880050006 0xfec049403f80aa)) (q (w 0x62404b802d024e 0x17c054803f030e 0x14400f805500f2 0x140048017008a) (w 0x49c2894009801e 0x12016c005003e 0x12ac305403f8156 0xe741ba83730a3a)))) (q (q (q (w 0x14099817f073e 0x2b40a540418152 0x107c19a860280a3 0x7c0de80050006) (w 0x104025829f050e 0xb404b80c7007e 0x3c02a8005032a 0xfc0788020807f)) (q (w 0x1e402f403f805a 0x22c041403f807e 0xfc002802d0042 0x10b41ae8426805b) (w 0x128c1b184b8807f 0x140d282dc80b3 0x20e005800480f3 0x22e02c82ed0031))) (q (q (w 0x32c045806f0379 0x49c05085790606 0x1401680950022 0x6609c801880df) (w 0x4400483150696 0xb404a806f024e 0x22e14f8287000a 0x4400cc0190009)) (q (w 0x140168095024e 0x2540ff82f28127 0x30c2fb4097800a 0xc40f1802b055e) (w 0xf7c1d88097042e 0xd2c18a82810596 0x5c0088009001e 0x86415c806f05b6))))) (q (q (q (q (w 0x22c27f8127013e 0x24c0168005012a 0xf7416682f28117 0x2cc099817f073e) (w 0x2542378195033e 0x12c00c80050006 0x49c03782db0116 0x25400b8011001e)) (q (w 0xaa037c005005a 0x1401880190256 0xb404a806f00f2 0xf9200cc011000a) (w 0xd9c23b402d8b42 0xd9c073406f88f6 0x47c092806180c2 0xc6c058408b800a))) (q (q (w 0xbd405f805b02b6 0xf6416782cb0382 0xa0c03283850522 0x13ea02dc32d0a3a) (w 0xaaa032c4dd06ce 0x56425f40938b7e 0x27e0358074812f 0x86c00283350b01)) (q (w 0xb4037809f00ee 0x6400280fd0012 0x2c600c821a8157 0xec12080230181) (w 0xcd404581b9010a 0x29c15881e30162 0xe841ba83b901fe 0x24c0558185073e)))) (q (q (q (w 0x1bc099805b00ca 0x12c084800f0006 0xb400c80290516 0x8e00280fd0012) (w 0xe341cd809f0309 0xa602781330cce 0x149c1aa823f0c09 0x1dc014804b063e)) (q (w 0x1bc12080050102 0x56c0ba803b0106 0x1401181bb036e 0x5c00c8009001e) (w 0x6400280030176 0x6400180ba8047 0x6c2744029800a 0x14dc088804b00b6))) (q (q (w 0x13ac2778479080e 0x3c07e8003052e 0x8c0cf80190012 0x72a00dc029000a) (w 0xb629b831f060e 0x4c026802f051d 0x534186810b02ba 0x29c18d80ff0c16)) (q (w 0x3c15e82ab067a 0x140b980bd0266 0x42c0ae815e8027 0x16c05f82cf0596) (w 0x102400980650506 0x3c22584ed0962 0x2f400b832d0032 0x16c0098064805f))))))) (q (q (q (q (q (w 0xbc1b38515080a 0x5c00c800f01fa 0x16c08483fa8027 0x64007800500ca) (w 0x24c1fd402f802e 0x4c01d802f057a 0xdd41ee83730aa2 0x4cc0bf839f073a)) (q (w 0x12c145806f00c2 0x3f4001801b005a 0xd1c00c8009001e 0x8c0cf81a5032a) (w 0x17da004c029000a 0x64030808b02e6 0x240028023034a 0x6404480190a16))) (q (q (w 0x135c1ae84d08013 0x4e0188010801f 0x66251835d0979 0x183414482d5036d) (w 0x84190812105c6 0xadc19a82c103c2 0x6400480fd057e 0x6e002829d012a)) (q (w 0x8e00281210a35 0xa600281730041 0x2400d80230686 0x1ca00dc005012a) (w 0x8c139812b0026 0x2400d83370666 0x6e00280950032 0xbe00280950041)))) (q (q (q (w 0xcd4105854d036d 0x140908023016e 0xb042bc403183b6 0x6c1708031005e) (w 0x1404a80190012 0x6c014833c8037 0x82017c005012a 0x1404a80318582)) (q (w 0x3b430f402f805e 0xbc0908009036e 0xf24193404d800a 0xa8c1e982410762) (w 0xb5c0fd804d0502 0x8c15981b701da 0x17c05483030432 0xbc17181210c76))) (q (q (w 0x1404a80550012 0xf541ca8050809b 0x42028c2810546 0x182c1c883d1054a) (w 0x6c00180250096 0xec0288053018e 0xacc02f80a902ea 0xb8c090863b0046)) (q (w 0x254017800900aa 0x904026815b000a 0x140b980608023 0xd0c06480608037) (w 0x3ac16b40238036 0x99403b81fb0bae 0x7ac1f683c104ce 0x12c13680750462))))) (q (q (q (q (w 0xb9c18d831f06ae 0x2405d81a5043a 0x2c03780030482 0x9600880050112) (w 0x12c13686290145 0x18a42f1402f8b06 0x12c0178099076a 0x1ac064804f0b06)) (q (w 0x21403b812f0076 0x2ec07e859b010e 0x2c03780030482 0x9400d80050112) (w 0xcec252402f8022 0x34405e8062809b 0x13c14a8143011e 0x1594006804100c2))) (q (q (w 0x6e403581950a6a 0x2a42cd802f00ee 0x4cc120832d035a 0x9400d804d0096) (w 0x224005806f0012 0x1400180110176 0x126c1408092801b 0xec030804f0192)) (q (w 0x194011800104a6 0x1340258133001a 0x90400480bb01fa 0x224005806f0006) (w 0x44012801b000a 0x14d40e786128003 0xec01b804f04a6 0xee41e0808505f6)))) (q (w 0x4cc11885690742 0xc12080bb0612 0x1ac03081bd032a 0x40db81a700ee) (w 0x2c03780250036 0x4403a80050112 0x1b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136901076672559),(1,1581239),(2,192),(3,75264524655602621618708605),(4,1916975),(5,16980123835),(6,16711049263),(7,2064474),(8,16712081455),(9,16173621265),(11,1917034),(12,2064579),(13,136905305301164),(14,209530010094337335607088938098977896168170038042476561),(15,2064632),(16,16912842920),(18,16711524399),(19,8707921672960638042284),(20,138555176722604),(21,16644177936),(22,626472924476845017258008133804),(24,1135044011470168236),(25,134702188298408),(26,75264229480686291741327529),(29,1245208),(30,15906201768),(31,16912711708),(33,1966267),(34,131957100355763),(35,15772459210),(36,9335137998015349399721),(37,1982578),(42,2064438),(43,9335137998562622144688),(44,2031811),(46,1072109273214080734491128037431),(48,16107536552),(50,16108011622),(51,16712081475),(54,2064485),(55,16107651130),(56,1117021362931564587),(57,16912613392),(58,1966170),(59,16107405340),(60,139104865460392),(62,9335137998011658264745),(63,9335174031210213736620),(65,2072763),(68,2064624),(72,199018853261347),(74,139104932995265),(75,1966158),(77,2028404384168011861222355525255174),(78,13208332681419566800903),(79,131945354993691),(82,15053101676479338151988),(86,3691192343),(89,16644522042),(90,2064561),(92,16175112368),(93,16107618358),(98,128104917229737),(99,16912957498),(112,129204428857483),(128,5132066197314535751308738464964778),(148,1139535513248047272),(162,12765583798203610259485),(181,1134990677303369817),(184,199027308986435),(188,1139543212648169641),(230,76473450479738993235148974),(244,13691871370),(250,9335137998015148032176),(274,16912711773),(278,103372086837060417840930838),(288,86),(301,1139516820946280621),(313,623997044324478254521815269548),(314,1139547611231781052),(324,16242229475),(325,16242262243),(346,1121523315976298665),(349,132505983885488),(366,16644407464),(374,8892357580805304238225),(375,1117025211692490920),(376,136355616661681),(377,2031706),(382,1425454),(396,921139219441970303187357696050),(413,9335174031210683621558),(431,1121528812863496361),(438,14351864145614343323654),(440,15089887040847405711394),(441,3449143),(443,75264044855604722401665196),(444,3547451),(445,3547417),(448,106114617548970),(455,3383643),(459,93698245062240867470213175),(473,3383639),(476,3514711),(479,3416411),(480,3514715),(488,3481959),(494,3481963),(509,106114684625049),(527,1099011914909302966),(546,16980418780),(563,16980418748),(567,16644489270),(596,7018491220543442926857347916062746),(599,12618009843415447429145),(626,15637799081),(636,1139516821147631770),(639,16644882534),(645,2031856),(652,15839617219),(654,11142297321521979711530),(660,1139543212648317130),(664,1085473625686343855),(666,18136064257745605194104854),(680,3449203),(688,1139543212648317098),(690,18136064262251954405949466),(691,1139544862318485724),(692,11585073225236054728730),(700,1085497268139204777),(705,1139547611231748280),(727,1121502421899804825),(745,119311173222552),(746,9187564045974489211056),(747,106115489988765),(752,1139547609755197624),(779,9335174031210683580598),(780,13208386729564038815782),(784,1026917483809177768),(788,127555698098265),(791,12416573609),(795,8634098640380251963559),(799,1139544862318485692),(815,1121502422705234089),(819,11437499272096421175318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1640415,get4 s1640415 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1640415 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4c404285d3062d 0xa8c1ea83790302 0xa0415981f70152 0xc7c03f858300ca) (w 0x34025833b0c2e 0x1dc030806b0142 0x6dc0de8195034e 0x2405d80750002)) (q (w 0x224005806f0006 0x44012801b000a 0x119c17781f48003 0x24285804900f2) (w 0x2e000801f000a 0xefc034826905e5 0xcc013838509f2 0x42409081270a3a))) (q (q (w 0xd5c0fa863f04da 0xc23780fd08ce 0x2c27f82df000a 0x14a40fd8561019e) (w 0x24000801f0a16 0x340cf81cc801b 0x142c00480fd000a 0x10aa006c001003e)) (q (w 0x46000842706c6 0x9b4179806b0951 0xde40ca80830166 0xa8c1e983c107aa) (w 0xb7c09485790566 0x11bc054850b0012 0x13fc00682810006 0x7c0d380110016)))) (q (q (q (w 0xaa008c0050002 0x159c19182ed0026 0x16409481790022 0x42858009003e) (w 0x341448297000a 0xbc40fa400b8016 0x7c00682970016 0x1400480010a16)) (q (w 0x46c02c80568003 0x1400082fd0a16 0x2417582dc8013 0x142c298862f0a16) (w 0x26002800105fa 0x197c2eb811300c1 0x2e002800105fa 0x14000838105f9))) (q (q (w 0xe741b98396801b 0x2c03b809f030a 0xbf412d815b0226 0x25405d81330002) (w 0x12c00280030012 0x34067803d04ea 0x1bc00082fd0cbe 0x1840028009012a)) (q (w 0x25400082fd0cbe 0x25402180050012 0xcf2004c0050012 0xaec310850b09ca) (w 0x417e81a503ba 0x2400281b3069a 0xcf42f080348017 0xbf407081e8801b))))) (q (q (q (q (w 0x1882008c00b0002 0xd340d28047001a 0x417e834f0a32 0x2c00480050366) (w 0x1f4285400b8022 0x1400481a505ba 0x2c006c00105fa 0x69404a801a8017)) (q (w 0x1400581bd0012 0x4431782dc8023 0x417e800b037a 0x2e0028009034a) (w 0x4600283fb0075 0x2bc31485830459 0x1d408284e5015a 0xee400883fb0482))) (q (q (w 0x417e80030176 0x402009c005012a 0x60c02580cf0676 0x27c00983a10ad2) (w 0xddc05d806f00ee 0x1114310800d012a 0x6940ca80030016 0x14004819f034e)) (q (w 0x182005c00105fa 0x2c006c11b022e 0x240d2800105fa 0x3417e400b800a) (w 0x1400481a50002 0xe40a1809a801b 0xa4400a80d701a6 0x2440b88311061a)))) (q (q (q (w 0x154430c82a70596 0xe7c1ce83d107ba 0x6542b485650a6a 0x4cc05382db017a) (w 0x2bc27f80170506 0x142c0628301020a 0x417e800d0016 0x1c2009c00900f2)) (q (w 0xf7430c82cb0662 0x14004819f07a2 0x29200ac2830016 0xa54197814306e2) (w 0xc3404780d30472 0xe7c1f5817f0622 0x240ca8347002a 0x98c17940158506))) (q (q (w 0xf841f782c90622 0xa0c009801500ba 0x2f400b81950266 0x2bc27f80a705b6) (w 0x142c0628301020a 0x417e800d0016 0x12a009c00900f2 0x18dc1a58013083e)) (q (w 0x1e40628301020a 0xbf40d2800d0a16 0xc0cf800b0002 0x25a009c0050012) (w 0xdb406b82cf0402 0x2340ae831907e2 0x8d402785350cce 0x70c0088241013a)))))) (q (q (q (q (w 0xf741b985510622 0x15a41cf839d07a2 0x341968195068e 0xad403282830266) (w 0x5c00082fd0516 0x184050802d0096 0x4c04a8045034a 0x27c002800b0012)) (q (w 0x69c009809500ee 0x2ea005c0050012 0x14001846f012a 0x25403740038016) (w 0x14004819f0006 0x240cf80030166 0x2600f8003800a 0x1400480850b5d))) (q (q (w 0x2c08d80888017 0xc002800105fa 0x3600180b48017 0x40a008c0030111) (w 0x4e00082fd001a 0x6f40dd80ed06ed 0x46c05c80130012 0x5600082fd000a)) (q (w 0x24001835f0041 0x4c07680050022 0x5140fe801c8037 0xdec1d9838f095e) (w 0x13c13f83cb078e 0x114c273824102d6 0x8640078225000e 0x36c18180c7002e)))) (q (q (w 0xa401e80e901b2 0x6c298865f02b6 0x21c01d803f00e6 0x1b402a800b0102) (w 0x46c00a807b00ce 0x417e80050022 0x1e00980090006 0x3b407785d50a61)) (q (w 0x2400082fd000a 0x9ca000c0070026 0x6400080290062 0xc04480090006) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h64 h79 h90 h95 h111 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1640415 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1868,Z3903,(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z806 79),Z2488,Z4065,(R u79 Z806 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2907 u119 119) u128 128),Z4157,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3495,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R Z191 u66 66),Z2020,Z3946,(R Z191 u66 66)⟩,⟨(R u82 Z909 82),(R (R Z2615 u55 55) u59 59),(R Z4085 u112 112),(R u82 Z909 82)⟩,⟨Z1223,Z2994,Z1223,Z1223⟩,⟨Z1535,Z3595,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),(R Z4000 u112 112),(R u65 Z449 65)⟩,⟨(R u82 Z997 82),Z2691,(R Z4110 u103 103),(R u82 Z997 82)⟩,⟨(R Z1286 u90 90),(R Z3121 u123 123),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3739,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z599,(R (R Z2271 u107 107) u112 112),Z4032,Z599⟩,⟨Z1065,Z2782,(R Z4137 u112 112),Z1065⟩,⟨Z1404,(R u64 (R u63 Z3269 63) 64),Z1404,Z1404⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3809,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1911 34),Z3914,(R u65 Z28 65)⟩,⟨Z815,Z2538,(R Z4069 u109 109),Z815⟩,⟨Z1182,Z2912,Z4162,Z1182⟩,⟨Z1479,Z3540,Z1479,Z1479⟩⟩,⟨⟨(R Z244 u71 71),Z2056,Z3957,(R Z244 u71 71)⟩,⟨Z935,(R (R Z2641 u119 119) u123 123),Z4090,Z935⟩,⟨Z1227,(R Z3015 u90 90),Z1227,Z1227⟩,⟨Z1546,Z3639,Z1546,Z1546⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z2160 98),Z4008,(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 Z1009 82),(R (R Z2721 u55 55) u61 61),(R (R Z4115 u107 107) u112 112),(R u82 Z1009 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u64 Z3188 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3763,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z618,(R (R Z2300 u47 47) u61 61),(R Z4041 u112 112),Z618⟩,⟨Z1076,Z2793,Z4142,Z1076⟩,⟨Z1427,(R u64 (R u63 Z3273 63) 64),Z1427,Z1427⟩,⟨(R (R Z1794 u103 103) u107 107),Z3837,(R (R Z1794 u103 103) u107 107),(R (R Z1794 u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 Z1942 98),Z3925,(R (R u65 Z34 65) u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u18 Z2557 18) 34),Z4073,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1192,(R (R Z2938 u59 59) u61 61),Z4166,Z1192⟩,⟨(R (R Z1497 u95 95) u125 125),Z3577,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z2076,Z3984,(R u7 Z310 7)⟩,⟨Z952,(R (R Z2646 u119 119) u123 123),Z4095,Z952⟩,⟨Z1235,(R u64 Z3089 64),Z1235,Z1235⟩,⟨Z1643,Z3686,Z1643,Z1643⟩⟩,⟨⟨Z541,(R (R Z2195 u47 47) u59 59),Z4014,Z541⟩,⟨Z1025,Z2733,(R (R Z4124 u109 109) u112 112),Z1025⟩,⟨Z1381,(R (R Z3224 u125 125) u128 128),Z1381,Z1381⟩,⟨(R u98 Z1730 98),Z3789,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R u79 Z658 79),Z2333,Z4049,(R u79 Z658 79)⟩,⟨(R u82 Z1113 82),Z2804,Z4148,(R u82 Z1113 82)⟩,⟨Z1437,Z3328,Z1437,Z1437⟩,⟨(R u98 Z1828 98),Z3842,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2011,Z3936,(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u82 Z2583 82) 98),Z4077,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,(R (R Z2964 u123 123) u125 125),Z1215,Z1215⟩,⟨Z1510,Z3589,Z1510,Z1510⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2125 34),Z3991,(R u1 Z421 1)⟩,⟨Z966,Z2680,Z4100,Z966⟩,⟨Z1280,Z3117,Z1280,Z1280⟩,⟨(R (R Z1655 u95 95) u128 128),Z3722,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),Z2233,Z4021,(R u79 Z555 79)⟩,⟨Z1051,(R (R Z2752 u119 119) u125 125),(R Z4133 u112 112),Z1051⟩,⟨(R (R Z1393 u95 95) u123 123),(R u64 (R u63 Z3265 63) 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),Z3803,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R (R u79 (R Z771 u71 71) 79) u95 95),Z2375,Z4058,(R (R u79 (R Z771 u71 71) 79) u95 95)⟩,⟨(R u82 Z1120 82),Z2897,Z4152,(R u82 Z1120 82)⟩,⟨(R Z1441 u90 90),Z3339,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u98 Z1841 98),Z3868,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1899 u103 103) u109 109),(R Z3906 u103 103),(R u65 Z24 65)⟩,⟨(R u79 Z808 79),Z2499,Z4066,(R u79 Z808 79)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2909 u119 119) u128 128),Z4158,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3496,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z237 65),Z2021,Z3948,(R u65 Z237 65)⟩,⟨(R u82 Z912 82),(R (R Z2616 u55 55) u59 59),(R Z4086 u112 112),(R u82 Z912 82)⟩,⟨Z1224,Z2997,Z1224,Z1224⟩,⟨Z1536,Z3596,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),Z4003,(R u65 Z450 65)⟩,⟨(R u82 Z998 82),Z2693,(R Z4111 u103 103),(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3741,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z612,Z2294,Z4033,Z612⟩,⟨Z1070,Z2783,(R Z4138 u112 112),Z1070⟩,⟨Z1420,(R u64 (R u63 Z3270 63) 64),Z1420,Z1420⟩,⟨Z1746,Z3817,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1932 98),Z3916,(R u65 Z29 65)⟩,⟨Z820,Z2539,(R Z4070 u112 112),Z820⟩,⟨Z1185,(R (R Z2933 u59 59) u61 61),Z4163,Z1185⟩,⟨Z1490,Z3543,Z1490,Z1490⟩⟩,⟨⟨Z276,(R (R Z2059 u103 103) u112 112),Z3959,Z276⟩,⟨Z937,(R (R Z2642 u119 119) u123 123),Z4092,Z937⟩,⟨Z1228,(R Z3016 u90 90),Z1228,Z1228⟩,⟨(R Z1551 u90 90),Z3682,(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩,⟨⟨Z512,(R u98 Z2163 98),Z4009,Z512⟩,⟨(R u82 Z1011 82),(R (R Z2722 u55 55) u61 61),(R Z4120 u107 107),(R u82 Z1011 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3221,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3764,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z628,(R (R Z2302 u47 47) u61 61),Z4043,Z628⟩,⟨(R u82 Z1103 82),Z2794,Z4144,(R u82 Z1103 82)⟩,⟨Z1428,(R u64 (R u63 Z3274 63) 64),Z1428,Z1428⟩,⟨(R u34 Z1802 34),Z3839,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u98 Z1943 98),Z3927,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u18 Z2560 18) 34),Z4074,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1210,(R (R Z2959 u123 123) u125 125),Z4167,Z1210⟩,⟨(R (R Z1499 u95 95) u125 125),Z3578,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z2077,Z3986,(R u7 Z316 7)⟩,⟨Z961,Z2647,Z4096,Z961⟩,⟨Z1248,Z3111,Z1248,Z1248⟩,⟨Z1644,Z3716,Z1644,Z1644⟩⟩,⟨⟨(R u79 Z544 79),Z2223,Z4015,(R u79 Z544 79)⟩,⟨Z1032,(R (R Z2747 u119 119) u125 125),(R Z4129 u109 109),Z1032⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1732 98),Z3791,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z722,Z2339,Z4050,Z722⟩,⟨(R u82 Z1114 82),Z2859,Z4149,(R u82 Z1114 82)⟩,⟨Z1438,Z3333,Z1438,Z1438⟩,⟨(R u98 Z1836 98),Z3849,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2013,Z3938,(R u65 Z130 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u82 Z2586 82) 98),Z4078,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1217,Z2965,Z1217,Z1217⟩,⟨Z1528,Z3591,Z1528,Z1528⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z2126 34),Z3992,(R u65 Z440 65)⟩,⟨Z967,Z2681,Z4101,Z967⟩,⟨(R Z1282 u90 90),(R (R Z3118 u123 123) u128 128),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3724,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z565,Z2242,(R Z4025 u112 112),Z565⟩,⟨Z1053,Z2753,(R Z4134 u112 112),Z1053⟩,⟨Z1394,(R u64 (R u63 Z3266 63) 64),Z1394,Z1394⟩,⟨(R u98 Z1739 98),Z3805,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z777,(R (R Z2377 u109 109) u112 112),Z4061,Z777⟩,⟨(R u82 Z1121 82),Z2898,Z4154,(R u82 Z1121 82)⟩,⟨(R Z1444 u90 90),Z3439,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z1852,Z3875,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1900 u103 103) u109 109),(R Z3909 u112 112),(R u65 Z25 65)⟩,⟨(R u79 Z809 79),Z2525,(R Z4067 u103 103),(R u79 Z809 79)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2910 u119 119) u128 128),Z4160,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3538,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z238 65),Z2031,(R Z3951 u109 109),(R u65 Z238 65)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R Z2619 u55 55) u59 59),Z4088,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1225,Z3003,Z1225,Z1225⟩,⟨Z1541,Z3620,Z1541,Z1541⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),Z4004,(R u65 Z452 65)⟩,⟨(R u82 Z1000 82),Z2696,(R Z4112 u103 103),(R u82 Z1000 82)⟩,⟨Z1341,(R Z3123 u128 128),Z1341,Z1341⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3756,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z614,(R (R Z2297 u47 47) u61 61),Z4035,Z614⟩,⟨Z1072,Z2787,(R Z4139 u112 112),Z1072⟩,⟨Z1425,(R u64 (R u63 Z3271 63) 64),Z1425,Z1425⟩,⟨Z1763,Z3830,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1936 98),Z3917,(R u65 Z30 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2541,Z4071,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1190,(R (R Z2934 u59 59) u61 61),Z4164,Z1190⟩,⟨(R (R Z1495 u95 95) u125 125),Z3574,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z296 u66 66),Z2064,Z3960,(R Z296 u66 66)⟩,⟨Z948,(R Z2643 u119 119),Z4093,Z948⟩,⟨Z1229,Z3071,Z1229,Z1229⟩,⟨Z1606,Z3683,Z1606,Z1606⟩⟩,⟨⟨Z515,(R (R Z2191 u47 47) u59 59),Z4010,Z515⟩,⟨(R u82 Z1012 82),(R (R Z2724 u55 55) u61 61),(R Z4122 u107 107),(R u82 Z1012 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3222,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3786,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u79 Z647 79),Z2329,Z4046,(R u79 Z647 79)⟩,⟨(R u82 Z1107 82),Z2795,Z4145,(R u82 Z1107 82)⟩,⟨Z1429,Z3317,Z1429,Z1429⟩,⟨(R u98 Z1826 98),Z3840,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1948 98),(R Z3929 u107 107),(R u1 Z103 1)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u18 Z2561 18) 34),Z4075,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R (R Z2960 u123 123) u125 125),Z1212,Z1212⟩,⟨Z1500,Z3579,Z1500,Z1500⟩⟩,⟨⟨(R u7 Z319 7),Z2080,Z3987,(R u7 Z319 7)⟩,⟨Z963,Z2673,Z4098,Z963⟩,⟨Z1273,Z3112,Z1273,Z1273⟩,⟨Z1646,Z3718,Z1646,Z1646⟩⟩,⟨⟨Z546,Z2229,Z4016,Z546⟩,⟨Z1038,(R (R Z2748 u119 119) u125 125),(R Z4131 u109 109),Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3226 u125 125) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3792,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u111 (R u79 Z754 79) 111),Z2345,Z4052,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z1115 82),(R u64 Z2870 64),Z4150,(R u82 Z1115 82)⟩,⟨Z1439,Z3335,Z1439,Z1439⟩,⟨(R u98 Z1837 98),Z3861,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨Z158,Z2016,Z3939,Z158⟩,⟨(R u82 Z902 82),(R u98 (R u82 Z2587 82) 98),(R Z4082 u107 107),(R u82 Z902 82)⟩,⟨Z1218,Z2991,Z1218,Z1218⟩,⟨Z1529,Z3593,Z1529,Z1529⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R Z3996 u107 107),(R u65 Z443 65)⟩,⟨Z970,Z2682,Z4102,Z970⟩,⟨(R Z1283 u90 90),(R (R Z3119 u123 123) u128 128),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3733,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z588,Z2265,Z4027,Z588⟩,⟨Z1057,Z2779,(R Z4135 u112 112),Z1057⟩,⟨Z1397,(R u64 (R u63 Z3267 63) 64),Z1397,Z1397⟩,⟨(R u98 Z1740 98),Z3806,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z788,(R u64 Z2452 64),Z4063,Z788⟩,⟨Z1129,Z2901,Z4155,Z1129⟩,⟨Z1447,Z3488,Z1447,Z1447⟩,⟨Z1860,Z3881,Z1860,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1905,Z3911,(R u65 Z26 65)⟩,⟨(R u79 Z811 79),Z2537,(R Z4068 u107 107),(R u79 Z811 79)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R Z2911 u128 128),Z4161,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨Z1478,Z3539,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z239 65),Z2053,(R Z3952 u112 112),(R u65 Z239 65)⟩,⟨Z917,(R (R Z2620 u55 55) u59 59),Z4089,Z917⟩,⟨Z1226,(R Z3013 u90 90),Z1226,Z1226⟩,⟨Z1542,Z3632,Z1542,Z1542⟩⟩,⟨⟨Z471,(R u98 Z2158 98),Z4006,Z471⟩,⟨(R u82 Z1007 82),Z2697,(R Z4113 u103 103),(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3177,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3758,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z616,(R (R Z2299 u47 47) u61 61),Z4037,Z616⟩,⟨Z1074,Z2788,(R Z4140 u112 112),Z1074⟩,⟨Z1426,(R u64 (R u63 Z3272 63) 64),Z1426,Z1426⟩,⟨Z1766,Z3835,Z1766,Z1766⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1937 98),Z3921,(R u65 Z31 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u18 Z2551 18) 34),Z4072,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1191,(R (R Z2935 u59 59) u61 61),Z4165,Z1191⟩,⟨(R (R Z1496 u95 95) u125 125),Z3575,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),Z2065,Z3982,(R u7 Z303 7)⟩,⟨Z950,(R (R Z2645 u119 119) u123 123),Z4094,Z950⟩,⟨Z1231,(R u64 Z3084 64),Z1231,Z1231⟩,⟨(R u64 Z1624 64),Z3684,(R u64 Z1624 64),(R u64 Z1624 64)⟩⟩,⟨⟨Z522,(R (R Z2193 u47 47) u59 59),Z4012,Z522⟩,⟨Z1023,(R (R Z2726 u55 55) u61 61),(R Z4123 u107 107),Z1023⟩,⟨Z1370,Z3223,Z1370,Z1370⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3787,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u79 Z656 79),Z2332,Z4048,(R u79 Z656 79)⟩,⟨(R u82 Z1109 82),Z2802,Z4146,(R u82 Z1109 82)⟩,⟨Z1430,Z3318,Z1430,Z1430⟩,⟨(R u98 Z1827 98),Z3841,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1979 u47 47) u55 55),(R Z3931 u112 112),(R u65 Z117 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2577 82) 98),Z4076,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,(R (R Z2961 u123 123) u125 125),Z1213,Z1213⟩,⟨Z1503,Z3582,Z1503,Z1503⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z2112 u107 107) u109 109),Z3988,(R Z400 u71 71)⟩,⟨Z964,Z2678,Z4099,Z964⟩,⟨Z1274,Z3113,Z1274,Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),Z3721,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u79 Z550 79),Z2230,Z4019,(R u79 Z550 79)⟩,⟨Z1043,(R (R Z2750 u119 119) u125 125),(R Z4132 u109 109),Z1043⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3227 u125 125) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3799,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u111 (R u79 Z757 79) 111),Z2374,(R Z4056 u112 112),(R u111 (R u79 Z757 79) 111)⟩,⟨(R u82 Z1119 82),(R u64 Z2874 64),Z4151,(R u82 Z1119 82)⟩,⟨Z1440,Z3337,Z1440,Z1440⟩,⟨(R u98 Z1839 98),Z3866,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨Z159,Z2019,Z3942,Z159⟩,⟨(R u82 Z906 82),Z2594,(R Z4084 u109 109),(R u82 Z906 82)⟩,⟨Z1222,Z2992,Z1222,Z1222⟩,⟨Z1530,Z3594,Z1530,Z1530⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2148 98),(R Z3998 u109 109),(R u65 Z446 65)⟩,⟨(R u18 Z983 18),Z2690,(R (R Z4105 u103 103) u112 112),(R u18 Z983 18)⟩,⟨(R Z1285 u90 90),(R (R Z3120 u123 123) u128 128),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z1659,Z3735,Z1659,Z1659⟩⟩,⟨⟨Z590,Z2269,Z4030,Z590⟩,⟨Z1058,Z2781,(R Z4136 u112 112),Z1058⟩,⟨Z1402,(R u64 (R u63 Z3268 63) 64),Z1402,Z1402⟩,⟨(R u98 Z1742 98),Z3808,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z790,(R Z2457 u47 47),Z4064,Z790⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2906 u119 119) u128 128),Z4156,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3489,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1866,Z3895,Z1866,Z1866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
