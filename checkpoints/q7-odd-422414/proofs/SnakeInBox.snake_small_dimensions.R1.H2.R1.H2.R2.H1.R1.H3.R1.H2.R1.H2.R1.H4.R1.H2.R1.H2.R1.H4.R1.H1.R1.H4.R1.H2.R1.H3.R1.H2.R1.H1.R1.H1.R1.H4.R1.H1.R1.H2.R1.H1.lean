import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2546779 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214640694) (lf 90119) (lf 90119)) (lf 88859811084653856798556166) (lf 14027448523) (lf 136905641107641)) (node (node (lf 25840603766799) (lf 16643981413) (lf 25840603766799) (lf 25840603766799)) (lf 62125695688749) (lf 1540278906820018198) (lf 3277107)) (node (lf 17044108140563) (lf 100617260679318) (lf 139103053717661) (lf 3506545)) (node (lf 720663361889681550) (lf 56630687948871) (lf 1941613) (lf 10469851164))) (node (node (node (lf 1543626759) (lf 131954281152576) (lf 1543626759) (lf 1543626759)) (lf 3288670217) (lf 123709085573325) (lf 16980541676)) (node (node (lf 96217938911371) (lf 136355683172466) (lf 96217938911371) (lf 96217938911371)) (lf 132504104607919) (lf 66526426882121) (lf 3178821)) (node (lf 118209782145159) (lf 94300641436780481642561560) (lf 1859683) (lf 9663873040)) (node (lf 18143888220177) (lf 5436416071) (lf 131956832059566) (lf 10604068894))) (node (node (node (lf 1122313) (lf 15369617486) (lf 1122313) (lf 1122313)) (lf 11745468587) (lf 1728595) (lf 3211529)) (node (lf 114908697059469) (lf 16308936883) (lf 1117012018962530504) (lf 3211601)) (node (lf 10671595675) (lf 11946770586) (lf 1612345848116068390) (lf 131951059927056)) (node (lf 106113677893777) (lf 14564270217) (lf 7718330451) (lf 15033720928))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 7852499029) (lf 3522847)) (node (lf 5570256915) (lf 12148170901) (lf 68725987057741) (lf 3539297)) (node (lf 720662262378037388) (lf 581699) (lf 136905372803303) (lf 868376)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 139104664576181) (lf 113261375242286)))) (node (node (node (node (lf 1138823) (lf 131953610063926) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 1712209) (lf 136905573990584)) (node (node (lf 43432789794827) (lf 15435907174) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688721) (lf 118761685926086) (lf 3424567)) (node (lf 30238650327059) (lf 35737953558569) (lf 1585320401323098192) (lf 3309941)) (node (lf 87421510402190) (lf 118211393167559) (lf 110016824868412175078228012) (lf 10603487262))) (node (node (node (lf 4764917767) (lf 13825065027) (lf 4764917767) (lf 4764917767)) (lf 11879653543) (lf 132506252353743) (lf 3162371)) (node (lf 113810124955783) (lf 132503030833297) (lf 66526963769417) (lf 3293509)) (node (lf 963870385950048390) (lf 136902151184567) (lf 827491) (lf 10939924496)) (node (lf 53328528777233) (lf 7047094345) (lf 13577312604388730732592) (lf 138549069316126))) (node (node (node (lf 9740205152083120300038) (lf 133054732320846) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1417261) (lf 16309199059) (lf 3326221)) (node (lf 7674638247921714299016) (lf 16308920467) (lf 14832787611) (lf 3359063)) (node (lf 10671579283) (lf 68723839311917) (lf 15638257863) (lf 10469212184)) (node (lf 864779649745649808) (lf 58829174300683) (lf 134156727894226) (lf 1335402))) (node (node (node (lf 10403045515) (lf 131956428636256) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 14832804051) (lf 3309861)) (node (lf 12013723795) (lf 1499191) (lf 15101305045) (lf 3424615)) (node (lf 990878240020267148) (lf 598083) (lf 136905372803241) (lf 16912449560)) (node (lf 1417385) (lf 15906513101) (lf 9298276040563618513076) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 62127843434569) (lf 1024107)) (node (node (lf 87420906365067) (lf 138553901154406) (lf 87420906365067) (lf 87420906365067)) (lf 62126769446929) (lf 118211594469526) (lf 3326265)) (node (lf 47832447049751) (lf 66524279136297) (lf 12986944727638820388896) (lf 3424633)) (node (lf 35736342749213) (lf 127007083520135) (lf 1135039063399366828) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 868419) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 123709085556881) (lf 3285391)) (node (lf 7600842271574581174406) (lf 132504104607889) (lf 136903762043093) (lf 3293511)) (node (lf 84628054252200188107210760) (lf 864792845495992488) (lf 1876195) (lf 9664225296)) (node (lf 53330676293657) (lf 7047028745) (lf 16175177905) (lf 12215148598))) (node (node (node (lf 110512261177481) (lf 14362124374) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 133605092909203) (lf 3424537)) (node (lf 1204243) (lf 4094074931) (lf 120960373571738) (lf 3539287)) (node (lf 1302683) (lf 1441187618913452064) (lf 1044962122311188646) (lf 12214255640)) (node (lf 319523) (lf 13758980235) (lf 2007157) (lf 16241680498))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 16443449557) (lf 3309863)) (node (lf 14161436819) (lf 1396146124410372118) (lf 16980353237) (lf 3211625)) (node (lf 10551681742394114621454) (lf 1679561) (lf 9150666052578913616040) (lf 100066027552796)) (node (lf 1876141) (lf 15906480269) (lf 2039929) (lf 133052584837166)))) (node (node (node (node (lf 1006706695) (lf 12885729344) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 62128917192781) (lf 8389566525)) (node (node (lf 96216999387271) (lf 16912449642) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783081) (lf 48934106603545) (lf 3473729)) (node (lf 118209782145171) (lf 35737953443865) (lf 123709823844560) (lf 3539321)) (node (lf 53328528793625) (lf 963883583378350214) (lf 1974447) (lf 123155906297886))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 132505178546321) (lf 3449251)) (node (lf 44533509398537) (lf 11289920812058490978322) (lf 136904298930389) (lf 3440975)) (node (lf 1270030489893355530) (lf 1458346) (lf 1892455) (lf 9664503824)) (node (lf 123705863954589) (lf 13490512009) (lf 1085497268139327664) (lf 13825761358))) (node (node (node (lf 1812045835) (lf 131955757547606) (lf 1812045835) (lf 1812045835)) (lf 11611234445) (lf 7852433491) (lf 3359007)) (node (lf 1812127763) (lf 7852204085) (lf 14094516378) (lf 3440993)) (node (lf 51129237069837) (lf 12953518256) (lf 66528037642313) (lf 14362001432)) (node (lf 1368227) (lf 6241755211) (lf 139104933028083) (lf 16912769148))) (node (node (node (lf 95118293082253) (lf 16107044965) (lf 95118293082253) (lf 95118293082253)) (lf 11745452175) (lf 1761367) (lf 3457327)) (node (lf 10182981059645553156114) (lf 828762948696850582) (lf 123709890928797) (lf 3285391)) (node (lf 88521357615255) (lf 1876181) (lf 59930564976683) (lf 117658213859356)) (node (lf 30239724216359) (lf 1504246261309063238) (lf 1693419988130136120) (lf 12214362166))))) (node (node (node (node (node (lf 155655) (lf 15369420854) (lf 155655) (lf 155655)) (lf 88859811120682653817520134) (lf 113813078204559) (lf 136904835801273)) (node (node (lf 43432789811215) (lf 16644874360) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622121) (lf 119311441748119) (lf 3309875)) (node (lf 30238650343447) (lf 1515577) (lf 139103053652125) (lf 3539313)) (node (lf 87971601793174) (lf 47834057990151) (lf 68727060930667) (lf 131951865233436))) (node (node (node (lf 2617368583) (lf 133053792796736) (lf 2617368583) (lf 2617368583)) (lf 7046832169) (lf 114912858316945) (lf 16980541660)) (node (node (lf 113810124955787) (lf 138554706460786) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 66526426882073) (lf 3195205)) (node (lf 819742003734659206) (lf 106115288719541) (lf 106994141370980030466244642) (lf 85771570872336)) (node (lf 35736342732825) (lf 5973286983) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 13745036271623) (lf 126457662455886) (lf 13745036271623) (lf 13745036271623)) (lf 11611234443) (lf 12470512450370236071954) (lf 3227913)) (node (lf 114910844559501) (lf 12282388627) (lf 1117015867454570696) (lf 3162451)) (node (lf 10537361555) (lf 35738221977629) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 134706483716307) (lf 1876131))) (node (node (node (lf 10403029131) (lf 15369764960) (lf 10403029131) (lf 10403029131)) (lf 1062946280693907596) (lf 6241820693) (lf 3178789)) (node (lf 5570453523) (lf 16443154611) (lf 53332555702301) (lf 3309923)) (node (lf 8117288054694580748428) (lf 614467) (lf 136904835915977) (lf 16107044888)) (node (lf 1384611) (lf 15906480331) (lf 139104933028053) (lf 117659421818926)))) (node (node (node (node (lf 1204359) (lf 133053121708086) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 53331750412365) (lf 1121530463204868280)) (node (node (lf 43433863536651) (lf 131956831289446) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446957) (lf 972895731106496662) (lf 3473719)) (node (lf 47830836371475) (lf 35737953558553) (lf 1585320401323098144) (lf 3342709)) (node (lf 1318945) (lf 113812943986823) (lf 139104396091597) (lf 10940039198))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 12416524455) (lf 123709085573265) (lf 3195139)) (node (lf 113811198828687) (lf 106114751733905) (lf 53332287234073) (lf 3342661)) (node (lf 963870386419851398) (lf 136901614297257) (lf 860261) (lf 95667175669776)) (node (lf 53330676293661) (lf 5436416009) (lf 1657386792527724592) (lf 11677319203))) (node (node (node (lf 9740205152083657170950) (lf 136353267253326) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288703019) (lf 14295916691) (lf 3490065)) (node (lf 7674638256168252850316) (lf 8929043885775664726162) (lf 14832722075) (lf 3424599)) (node (lf 10671579283) (lf 68723839311901) (lf 15638257831) (lf 10603446296)) (node (lf 1008894837821505680) (lf 12175328511995280900106) (lf 134156727894194) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 133055940280416) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 16443416787) (lf 3326245)) (node (lf 14161207443) (lf 1396146674501828646) (lf 15101305037) (lf 3457383)) (node (lf 990879889489035404) (lf 630851) (lf 136904835670185) (lf 86871887822876)) (node (lf 1482921) (lf 14027432077) (lf 9150688575524852891828) (lf 126455514972206)))) (node (node (node (node (lf 1335443) (lf 113262583201856) (lf 1335443) (lf 1335443)) (lf 8486322024707362447522) (lf 62128917192783) (lf 942187)) (node (node (lf 96216999387275) (lf 16107044970) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783085) (lf 1777753) (lf 3350935)) (node (lf 47832446984199) (lf 66524279136281) (lf 123709890961617) (lf 3449251)) (node (lf 53328528793629) (lf 118211393151111) (lf 1080994217999302828) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (lf 12416524425) (lf 132505178579089) (lf 3293443)) (node (lf 1187857) (lf 8855234388183685070992) (lf 123709622509769) (lf 3342663)) (node (lf 1269787) (lf 1116994424628740264) (lf 1908965) (lf 113259361976336)) (node (lf 53330676293649) (lf 14027399367) (lf 16175145169) (lf 12885426211))) (node (node (node (lf 109960827576454) (lf 15369683030) (lf 109960827576454) (lf 109960827576454)) (lf 7315365933) (lf 16309182611) (lf 3490073)) (node (lf 1812111379) (lf 3557187605) (lf 14765670554) (lf 3244381)) (node (lf 1269907) (lf 1441187618913386528) (lf 1908841) (lf 12885426200)) (node (lf 352291) (lf 13893197963) (lf 66528306159701) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 11879702695) (lf 14564368533) (lf 3326247)) (node (lf 15944596496403) (lf 101717107957927) (lf 16980353229) (lf 3309929)) (node (lf 1288047087694594070) (lf 1745097) (lf 7315742819) (lf 105563585773596)) (node (lf 1876149) (lf 1695823) (lf 66527500640313) (lf 136351119769646)))) (node (node (node (node (lf 1543577607) (lf 15369502784) (lf 1543577607) (lf 1543577607)) (lf 3825541159) (lf 62128917192777) (lf 8389369917)) (node (node (lf 113809185431687) (lf 133057014022256) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 53332287348809) (lf 3506497)) (node (lf 100615985488007) (lf 66524816023593) (lf 123709823844512) (lf 3187075)) (node (lf 35736342749201) (lf 1035941177416278150) (lf 1892559) (lf 10604027934))) (node (node (node (lf 13355901063) (lf 117661569302606) (lf 13355901063) (lf 13355901063)) (lf 1400875) (lf 132506252353681) (lf 3482023)) (node (lf 82209907429036952849072140) (lf 12282405043) (lf 136904298930377) (lf 3457359)) (node (lf 87421711769747) (lf 1458330) (lf 57731273252903) (lf 15369109520)) (node (lf 106113677910161) (lf 14564335817) (lf 1990771) (lf 14362001443))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 5704933397) (lf 3440927)) (node (lf 3422740499) (lf 4094074901) (lf 1810525) (lf 3473761)) (node (lf 51131384569877) (lf 12953518240) (lf 66528037642281) (lf 15033171992)) (node (lf 1400995) (lf 6241787981) (lf 136905641320661) (lf 100067235512366))) (node (node (node (lf 918828891648401546) (lf 16108003440) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 1540279456911474758) (lf 3506479)) (node (lf 99516339626131) (lf 101167352135846) (lf 139103322218701) (lf 3375473)) (node (lf 88521357615247) (lf 125358554317000) (lf 7181459531) (lf 123155772080156)) (node (lf 56628003282983) (lf 1504246261309063182) (lf 1693419987324829752) (lf 113261912113206))))) (node (node (node (node (node (lf 548871) (lf 126456051843126) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 13893197967) (lf 136905574121688)) (node (node (lf 43433863553039) (lf 16912449637) (lf 43433863553039) (lf 43433863553039)) (lf 35737416622097) (lf 119311441649815) (lf 3326259)) (node (lf 47830836387863) (lf 31339772813337) (lf 9298167940976408625308) (lf 3195253)) (node (lf 87971601793166) (lf 98531217785703672605851654) (lf 62129722712141) (lf 133051376877596))) (node (node (node (lf 4764852231) (lf 136352327729216) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 123709085573321) (lf 16980476124)) (node (node (lf 113811198697611) (lf 138555109113976) (lf 113811198697611) (lf 113811198697611)) (lf 106114751766673) (lf 66526963769429) (lf 3227973)) (node (lf 963857191810515078) (lf 136901614297269) (lf 126459139874978) (lf 86871082516496)) (node (lf 53328528777241) (lf 7047028807) (lf 1657386792527921232) (lf 133051511095326))) (node (node (node (lf 22541666230281) (lf 13825294414) (lf 22541666230281) (lf 22541666230281)) (lf 11745452171) (lf 14430150867) (lf 3326217)) (node (lf 6493974569610265067656) (lf 16308953267) (lf 1117015867454554312) (lf 3277139)) (node (lf 10537361547) (lf 68723839311925) (lf 15638257891) (lf 136349106503696)) (node (lf 123708011454621) (lf 1663051) (lf 134706483716275) (lf 15436374118))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 7852433429) (lf 3195173)) (node (lf 10134659219) (lf 12416622741) (lf 68725987057693) (lf 3342691)) (node (lf 990879889489084564) (lf 680003) (lf 136904835915945) (lf 16241279000)) (node (lf 1417379) (lf 13758980237) (lf 139104933028021) (lf 123156980039726)))) (node (node (node (node (lf 1335431) (lf 136351656640566) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 62127843434573) (lf 136904768684216)) (node (node (lf 25840603750407) (lf 133056342933606) (lf 25840603750407) (lf 25840603750407)) (lf 35737416572945) (lf 118761685926038) (lf 3506487)) (node (lf 47832446984211) (lf 66524816023607) (lf 1585320401323032608) (lf 3252619)) (node (lf 18144022470681) (lf 127008023060679) (lf 139104396091565) (lf 95668115193886))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 15637749927) (lf 132505178595473) (lf 3227907)) (node (lf 7600842263877932630150) (lf 132504104607913) (lf 66526963769369) (lf 3162439)) (node (lf 48929945346057) (lf 136902151184565) (lf 893029) (lf 100065222246416)) (node (lf 35736342700049) (lf 7047159881) (lf 1657386792259289136) (lf 11678277678))) (node (node (node (lf 92918464454791) (lf 138552290541646) (lf 92918464454791) (lf 92918464454791)) (lf 4094009387) (lf 16309215443) (lf 3522833)) (node (lf 7674638256168252850312) (lf 1482805) (lf 14161633435) (lf 3473751)) (node (lf 10671579275) (lf 1581121) (lf 15504007367) (lf 1335320)) (node (lf 1008911880453079196) (lf 13893214411) (lf 134156727763122) (lf 16107462768))) (node (node (node (lf 13624270987) (lf 136354475212896) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 14295916693) (lf 3162407)) (node (lf 12013756563) (lf 1396146674501828630) (lf 16980386013) (lf 3506535)) (node (lf 1302559) (lf 696397) (lf 8855486620552901755048) (lf 10940022812)) (node (lf 1876137) (lf 15906611405) (lf 9298262528114529304756) (lf 11677810734)))) (node (node (node (node (lf 89070240874630) (lf 117660629778496) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 53331750412305) (lf 2072701)) (node (node (lf 113809185431691) (lf 16241279082) (lf 113809185431691) (lf 113809185431691)) (lf 97318524526737) (lf 53332287348821) (lf 3375425)) (node (lf 100615985488019) (lf 35737953542169) (lf 123709890961569) (lf 3473785)) (node (lf 18144022437905) (lf 127008023044231) (lf 1974503) (lf 113260301500446))) (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 15637881001) (lf 132506252353737) (lf 3326211)) (node (lf 26939175854089) (lf 1466419) (lf 136904298930391) (lf 3342667)) (node (lf 17044376608787) (lf 1116998273120764072) (lf 1941733) (lf 117657408552976)) (node (lf 88521357631633) (lf 14564270279) (lf 16174948529) (lf 12886237248))) (node (node (node (lf 109962438246537) (lf 126458199326806) (lf 109962438246537) (lf 109962438246537)) (lf 7315234829) (lf 1089988771796639890) (lf 3522841)) (node (lf 3422724115) (lf 7852171315) (lf 14765605018) (lf 3318163)) (node (lf 1269899) (lf 1441187618644951072) (lf 66528037642343) (lf 548888)) (node (lf 417827) (lf 113263389532298) (lf 66528306159669) (lf 16644333688))) (node (node (node (lf 9887797121271134789642) (lf 868453) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96218744414351) (lf 16443482325) (lf 3359023)) (node (lf 29139004497941) (lf 101717107957911) (lf 16980353181) (lf 3342697)) (node (lf 1288047087694594062) (lf 1876169) (lf 7315742795) (lf 10469531676)) (node (lf 1026919682631073954) (lf 44535523139655) (lf 1693419988130267224) (lf 138550143057966)))) (node (node (node (node (lf 2617319431) (lf 126456722931776) (lf 2617319431) (lf 2617319431)) (lf 2751782921) (lf 62128917192721) (lf 139104664527069)) (node (node (lf 96217938927759) (lf 136355548954736) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 66526963769431) (lf 3522881)) (node (lf 118208171532423) (lf 66524816023577) (lf 123709823778976) (lf 3219847)) (node (lf 53328528793617) (lf 1035945575462789254) (lf 1892527) (lf 15369224222))) (node (node (node (lf 13356032135) (lf 123159127523406) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 8855446076609906966728) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 133602945179827) (lf 1008925627905638600) (lf 3490127)) (node (lf 87421711769739) (lf 1392794) (lf 1612345848116297798) (lf 126453501706256)) (node (lf 123705863954577) (lf 15638077641) (lf 7852679251) (lf 14362632278))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 6241853525) (lf 3473695)) (node (lf 5570224147) (lf 7852236853) (lf 68725987057749) (lf 3490145)) (node (lf 121506840682651) (lf 12953452704) (lf 108807456308923179341512744) (lf 1875992)) (node (lf 1466531) (lf 7315628109) (lf 136905641320629) (lf 105564793733166))) (node (node (node (lf 918828892453707914) (lf 16241279077) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 1540279456911474710) (lf 3522863)) (node (lf 116560313360530) (lf 101167352135830) (lf 123709890863261) (lf 3457393)) (node (lf 88521357582479) (lf 1630279) (lf 7181459499) (lf 15369207836)) (node (lf 56628540203047) (lf 1504246261309030414) (lf 136905641238745) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214681654) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218610196615) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 25840603750411) (lf 16913309820) (lf 25840603750411) (lf 25840603750411)) (lf 62126769446959) (lf 118211661586583) (lf 3359031)) (node (lf 47832447000599) (lf 66524279136309) (lf 1843297) (lf 3277173)) (node (lf 87971601760398) (lf 98531217821732469624815622) (lf 62129722712109) (lf 138548935098396))) (node (node (node (lf 2617434119) (lf 138551351017536) (lf 2617434119) (lf 2617434119)) (lf 7046766601) (lf 114912858284177) (lf 139104597410012)) (node (lf 96217938911367) (lf 132504104607917) (lf 53332287332377) (lf 3260741)) (node (lf 963870386419851410) (lf 106115288719529) (lf 133056209641634) (lf 9663963152)) (node (lf 35736342732817) (lf 4899528713) (lf 1657386792527921200) (lf 136350046027806))) (node (node (node (lf 40133852274697) (lf 131955220676686) (lf 40133852274697) (lf 40133852274697)) (lf 783720904639398026) (lf 133605092925651) (lf 3244301)) (node (lf 7674566190327676371080) (lf 133602945163411) (lf 14832787659) (lf 3342675)) (node (lf 1286299) (lf 35738221912093) (lf 128108608643271) (lf 138548129792016)) (node (lf 123708011454609) (lf 58829174317131) (lf 134706483585203) (lf 868387))) (node (node (node (lf 13624254603) (lf 15033253984) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 14564368595) (lf 3260709)) (node (lf 10403111059) (lf 16443187381) (lf 12839492372788570325020) (lf 3359079)) (node (lf 990879889489084556) (lf 811075) (lf 136905372803273) (lf 16643981336)) (node (lf 1482915) (lf 14832771277) (lf 139104664330421) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 138550679928886) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 53331750412361) (lf 1024115)) (node (node (lf 43433863667727) (lf 136354877866086) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446953) (lf 118761685827734) (lf 3522871)) (node (lf 30238650327047) (lf 31339772715033) (lf 1585320401054597152) (lf 3375481)) (node (lf 18144022470673) (lf 118210990497927) (lf 139104127393965) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 15435874371) (lf 11208302727) (lf 11208302727)) (lf 12416589993) (lf 132506252353741) (lf 3260675)) (node (lf 7600842271574581174410) (lf 132503030800529) (lf 123709622509781) (lf 3211591)) (node (lf 84628054252200188107210772) (lf 136902151184553) (lf 958565) (lf 105562780467216)) (node (lf 53328528744465) (lf 5973286921) (lf 16175177937) (lf 12214255651))) (node (node (node (lf 110510650499207) (lf 123159664394326) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 14430134419) (lf 3178773)) (node (lf 7674638256168252833928) (lf 3825639475) (lf 14765670602) (lf 3490135)) (node (lf 10671579275) (lf 35738222010417) (lf 15504007335) (lf 11677319192)) (node (lf 1008911880453062800) (lf 113813212455051) (lf 133605831098546) (lf 16241279011))) (node (node (node (lf 11476885643) (lf 138553498501216) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 14832836821) (lf 3211559)) (node (lf 14161240211) (lf 1396146674501730326) (lf 15101304989) (lf 3539303)) (node (lf 17044242358287) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 95667980976156)) (node (lf 1482925) (lf 14832738445) (lf 9298276040562678857908) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 62127843434513) (lf 8389566557)) (node (node (lf 87420906365063) (lf 16643981418) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849709) (lf 66526426882133) (lf 3440961)) (node (lf 118208171532435) (lf 66524816023605) (lf 123709890896033) (lf 3506553)) (node (lf 35736342749209) (lf 1035945575865450695) (lf 1974479) (lf 117658348077086))) (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 15637749897) (lf 123709085524113) (lf 3350935)) (node (lf 44531361898505) (lf 63225610002451) (lf 136903762043081) (lf 3359055)) (node (lf 17044376608779) (lf 12013887643) (lf 2007269) (lf 123154966773776)) (node (lf 106113677910173) (lf 15638012103) (lf 132507057856689) (lf 13825064995))) (node (node (node (lf 1138699) (lf 14362165334) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 6241820755) (lf 3244315)) (node (lf 5570207763) (lf 4094107701) (lf 120960373571738) (lf 3375457)) (node (lf 1286173) (lf 106115288670369) (lf 66527500755017) (lf 13825064984)) (node (lf 811043) (lf 1679437) (lf 112434676543674628493180980) (lf 16912449571))) (node (node (node (lf 86321394720907) (lf 1876074) (lf 86321394720907) (lf 86321394720907)) (lf 11745452199) (lf 14832803989) (lf 3440943)) (node (lf 46731190542357) (lf 100617327796375) (lf 139103322218709) (lf 3342701)) (node (lf 1288047087694561294) (lf 1745101) (lf 7315742763) (lf 113260167282716)) (node (lf 1368103) (lf 44535523106831) (lf 1693419988130267192) (lf 105565330604086)))) (node (node (node (node (lf 4764803079) (lf 12885770304) (lf 4764803079) (lf 4764803079)) (lf 3825606697) (lf 101553901283135817486237712) (lf 139104597410012)) (node (node (lf 113810124972175) (lf 138554572243056) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 53332287348761) (lf 3547567)) (node (lf 118209782210711) (lf 66524279021593) (lf 123709555343520) (lf 3383707)) (node (lf 53330676293663) (lf 1646665) (lf 1695919) (lf 126454441230366))) (node (node (node (lf 7305658333200028598407) (lf 13825253454) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827026554891) (lf 8855378520966094717072) (lf 3547567)) (node (lf 97316511015053) (lf 12148170899) (lf 1117015867454570708) (lf 3539279)) (node (lf 10671595675) (lf 11946770586) (lf 1612345848116297766) (lf 9664544784)) (node (lf 123708011454623) (lf 15638143177) (lf 7852679219) (lf 15033172003))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 7852466261) (lf 3490079)) (node (lf 3422773267) (lf 12416622771) (lf 53332555767837) (lf 3514795)) (node (lf 121506572230797) (lf 106115221553312) (lf 108807751456828358694338600) (lf 15435874328)) (node (lf 1859747) (lf 14027432139) (lf 139104664576213) (lf 11677491246))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 35737416622125) (lf 1540279456911376406) (lf 3162419)) (node (lf 1237015) (lf 101167352037526) (lf 139103322218653) (lf 3482023)) (node (lf 87421577519247) (lf 56630687899719) (lf 7181262891) (lf 126454307012636)) (node (lf 56628003266567) (lf 1504245711217672206) (lf 136905641238713) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x229e39b82890fc9 0x1f722c4c52d0b11 0x1cba454c2890522 0x22ae454872b050e) (w 0xdea456c41307f1 0x20413448af8776 0x1b9e38f86e69163 0x1a5432cc71f0cb1)) (q (w 0x19da45ac1731167 0x155443648b78e26 0x1c7c34a48b990ca 0x1a7631f869c9177) (w 0x197c1aa863d0d35 0x22fe099833a917b 0x1a5c460c7130e21 0x23161dd84c49187))) (q (q (w 0x19842fc863f0e31 0x232638f8674918f 0x1b62465c6590e1d 0x143c466c7110e26) (w 0x143a468c5f9119f 0x15542fa48d3833e 0x235e32c86d691ab 0x1c7c38748d982ee)) (q (w 0x18e438885f891b7 0x237638f86d68e23 0x14f446fc6e70e1d 0x1cf2470c55511aa) (w 0x1baa471c88b083a 0x22ec33a46eb8c76 0x22ee46d86868ceb 0x22ba46dc4ad0eb1)))) (q (q (q (w 0x109c1bd48e587be 0xc743b044238846 0x23342fc48e78bf2 0x198631f866091d3) (w 0x1c04325c6df0c95 0x23b60fe826691d7 0xd52477c4a30eb5 0x1bfc32e48f1850e)) (q (w 0x66c39b48f38cf2 0x17cc2d648f5833e 0x1b5c37d83550a1e 0xb2400a45f38d2a) (w 0x6f40c348f783ba 0x19fe38d867e91f3 0xbaa47dc11f0311 0xb9c2f748fd861a))) (q (q (w 0xecc1dd848e91ff 0x240e47981749203 0x22fc0ba490584da 0x241e33c863b0cba) (w 0x24260cc810302ed 0x209a485c25b0c41 0x2392486c81709da 0x134c28d851d08ce)) (q (w 0x17642e6490f89aa 0xd4c45981769223 0x244e05581849167 0x1b7248ac7bd0029) (w 0x246634d89178dbe 0xd7a48dc6ff0d75 0x1b7c35e491d855a 0x1a2248fc67b0d7b))))) (q (q (q (q (w 0x235c28646398c72 0x248e3ec80149243 0x523dac7b50029 0x18dc35547c18f82) (w 0xdea492c66b06de 0x13ec27b8927884a 0x249a494c51b0a3e 0x13dc1bd492789d6)) (q (w 0xf3426a492b89f6 0x1134244492d89e6 0x24c6276890e925f 0x9ac33cc63b0cf1) (w 0x167c3ee49338d32 0x10841bd49359026 0x1f0e3e18014926f 0xbba49cc71f0d0d))) (q (q (w 0x230c2fc493b9176 0x24fe49c8694927b 0x18f4346494185de 0x251632f82ef1287) (w 0x251e29a85370c3d 0x196c365c7130d95 0x1b224a5c47f1293 0x253e387894d8e3e)) (q (w 0x1c0a4a8c6390cb5 0x524a9c5ad0c7e 0x18fc33e47b18f62 0x2556149835c8c7f) (w 0x20543fe830d10b9 0x2566279837a92af 0x1ffc3fe849d1019 0x25764a686d692b7)))) (q (q (q (w 0x7d231ec63d0cbd 0xc34436465f845a 0x5c24afc7ff102e 0x18c434041719296) (w 0x7d2318c6670572 0xdba3dec8530f7a 0x14dc31049618d42 0x7d24b2c53512c7)) (q (w 0x19aa3ecc8870fb2 0x61231bc1e10c6e 0x1764304466b8142 0x25a60aa833c92cf) (w 0x25ae1ac82570671 0x183429b85dd0cbd 0x172a32fc1d90c12 0x1b5a4b6c5310a6e))) (q (q (w 0xd4a4b7c26b1192 0x5440c449719232 0x25d605187b492e7 0x25de0ec81dd0601) (w 0x5344bcc0a10311 0x25d64ba881292f7 0x172a4bec2a106b1 0x24cc1a9497f8bb2)) (q (w 0x260e0a581829303 0x1c7c35b4985822a 0xff44c3c6d70d6f 0x1e8c21a892a9313) (w 0x14624c5c79d0f52 0x159c495837b085e 0x2636304860d0bc6 0x19724c7c5d90c09)))))) (q (q (q (q (q (w 0x1bac36649919236 0x1a2645b86889327 0x5da45bc2a706b9 0x1c4c35c49959296) (w 0x26661e984ce932f 0x1ea430782c50f49 0x1e041a588989337 0x267e45e8176933b)) (q (w 0x524d0c7ad0029 0x1ee400a497792ee 0x14c429b85c88f73 0x9ac47981769347) (w 0x8560ec8214934b 0x181a4d3c2bb0671 0x1bf24d4c5330a6e 0x12743f949ab8c76))) (q (q (w 0x7bc19949ad8fc6 0xa141aa49af83d2 0x26ce0a381ca9363 0x134c26c83e107a9) (w 0x84a4dbc0ab136b 0x11141bd42138456 0x26ee15a83389373 0x233428849bd8476)) (q (w 0x47408b80148a23 0x270616f833a937f 0x1ef24e1c1b10eb1 0x1a2413649c5845e) (w 0x18a638d86288d13 0x271e0f080070cc6 0x17e24e4c23d047e 0xc2c3ac49cb895a)))) (q (q (q (w 0x273e33c8266939b 0x274617788bb0bf5 0x1d9a4e9c4690a09 0x134a4eac30b061a) (w 0x1cc26c49d782a2 0x276e189874a93b3 0x272a4eec3130bf1 0x12b428889cb8626)) (q (w 0x277e0fe85428a23 0xd524f0c93f11f9 0x17444e549e3861a 0x279e2aa85fa93cb) (w 0x187a31dc63b0d31 0x18ec37e49e98ba2 0x1bf62e886228c77 0x1e424f5c3130eb1))) (q (q (w 0x13c44ac49ed861a 0x60a4f7c4cf12b3 0x11c42f549f181d6 0x27d649f82ec93e7) (w 0x16044f449f786a2 0x27e6264833c93d3 0x11524fdc15309a5 0xc9c1ac49fd88d6)) (q (w 0x28060a8834093ff 0x1b0a501c4750c49 0x17442fc46c38e36 0x281e083875a940b) (w 0x249a504c1bf0305 0x10a428c492789d2 0x2a405589a08853 0x1fbc14287409417))))) (q (q (q (q (w 0x283e1328287141b 0x2092506c8ab1419 0xe40c44a118626 0x12bc1bd4a138152) (w 0x2856248848d0712 0x123450bc3b50735 0xe242474a198922 0x113426c4a1b8966)) (q (w 0x287e2c185aa943b 0xdea510c7130dd1 0x24ec2fb4a2389d6 0x124249dc3130aaa) (w 0xdea512c039007a 0x2a44ba4a2788de 0x52c0c449759026 0x11c41e0837a9453))) (q (q (w 0x28b620085189457 0x28be25784b306f5 0xdea518c3930921 0x146424783df0766) (w 0x28d625d837a9467 0x288a51bc1e90669 0x128c2fc4a3989d2 0x28f615a83409477)) (q (w 0x181430482350ad9 0x29062e885f6947f 0x19f2212c425126d 0x8ac10a467d92a6) (w 0x254e180893785fa 0xd723a6c74d0029 0x290e0f581ef0566 0xdbc00386290d41)))) (q (q (q (w 0x3cc02380430c53 0x684097813101ee 0x3ce2ce85248087 0xcca0f1c1e30029) (w 0xd741ad86a1845e 0x291e21a837a948b 0x146a524c0910309 0xddc260851f07ce)) (q (w 0x154c3034a4b86e2 0x239428d4a4d8606 0xb141a04a4f8a3a 0x249649281e094a3) (w 0x294e28e83bb0a35 0x61252ac56b0c09 0x149252bc091037a 0x1441bd45258a62))) (q (q (w 0x3ac094405183da 0xe661da839894b3 0x143a4b8c9710a15 0x1b7c3804a5b883a) (w 0x297e162830094bb 0x1722530c44d0919 0x11242698a6388ea 0x299e24f850a94cb)) (q (w 0x1822534c4ed0c45 0x1232535c605046a 0x1cb2536c491076a 0x782537c7db0102) (w 0xb542df86318c62 0x5cc4a4847c94e3 0x29d612a892494e7 0x5cc53bc8d70a15))))))) (q (q (q (q (q (q (w 0x2874267813309b6 0xf842694a79889a 0x4140b94a7b89b2 0x29fe16285ce94fb) (w 0x2a060e384310a39 0x116022831f0261 0x133c18fc07107a9 0x25440bb4a8389a6)) (q (w 0xd2c1a84a8585da 0xb8c2e385ea950f 0x2a2e49e83509513 0x146428d81c3087d) (w 0xcea546c37706e6 0x261c2844a8f82a2 0x25764ae850e9523 0x12e451a4a9388fe))) (q (q (w 0x291e2178a46946b 0xce254ac07307a9 0x235c2874a9785c6 0x12b446785fa9533) (w 0x127c4a548cf8aaa 0x1d2254dca7d020a 0x1b7254ec721031e 0x6643a746dd94ba)) (q (w 0x2a7e4c383f894bb 0x250c3674aa18a1e 0xad4176494385da 0x2a964a882ec9547) (w 0x41c3a74aa782e6 0x2aae4a481769553 0x2a640b94aad88fa 0x2ac620985a4955f)))) (q (q (q (w 0x4444a5c94b02e5 0x1e3409e876e9567 0x142a55ac199034a 0x8a410a4ab7895a) (w 0x2aee0c9876e9573 0x1e3255ec1050e9d 0x12b43a74a5d94ba 0x1aae355836e957f)) (q (w 0x4cc0a38abb02e5 0x1a1e46e86869577 0x28c0c448dd8a16 0x1f6c189874e9583) (w 0x2b1624f874e9587 0x622367c6df0d9d 0x235c0b94ac78252 0x1a3e34f868e9593))) (q (q (w 0x2b2e244803b0919 0x1422566cac50fc5 0x322567c5a50dba 0x24ac311404d809a) (w 0x2b4e156835895a3 0x183256ac68f05e1 0xe6c2444ad78926 0x27c3c6439b9596)) (q (w 0xcac3064ad98e56 0x2b7620985aa95b7 0x85256fc4b50a31 0x2b8617d82fd0072) (w 0x5ca571c4c10a31 0xfa428c4ae58222 0x155429e4ae787da 0x1b64365847c95d3))))) (q (q (q (q (w 0x2bb619382fa95d7 0x2bbe2ee82bd0b95 0x1812352c6a506dd 0x11ac3024af18ac2) (w 0x1b24554847c95e7 0x176430f46c98e3e 0x1eb44df8a5c8e3f 0x8b6116856c8f5b)) (q (w 0x17ba354c6a906dd 0x26fe2e485cf05c6 0x2b6252ec8cd0be9 0x143256cc19f0366) (w 0x2bde1fd8af5930e 0x1aec37f865d02e9 0x1bfe04183fd0d77 0x13624c4c9890a1d))) (q (q (w 0x2a444564af982aa 0x4140cc8a929523 0x2bf608882ec95f7 0x2bfe3f58ae90fdd) (w 0x2bfc45689970dd1 0x11bc28f46e98fde 0x4fc19d49978a3a 0x2aa655487da95ff)) (q (w 0x22b2548c4131521 0x253c23d4b018702 0x2c1604181749607 0x1492583c30b06a9) (w 0x14dc2f5452583be 0x17b629b85ec8bd7 0xb2a293c1df0a4d 0x76c12342cb83ba)))) (q (q (q (w 0x17a629b85e8848f 0x17ba47fc53711fd 0x14d42c945ef8a6e 0x15b6299856c8b27) (w 0x16422b8c5330ae1 0x14cc2b745918a6a 0x28361a68a0c8adf 0x84a505c0a31415)) (q (w 0x14dc515421383b2 0x27ce29b89f29457 0x2a22079c1df01e5 0x14ac2ae4a898a6e) (w 0x175e29785d68abb 0xf2a1c3c361070d 0x14ac2af43cb86c6 0xae60ea82b88abf))) (q (q (w 0x80a221c3650885 0x744100420383a2 0xe161b083848403 0x21720ebc1d70a45) (w 0x13e4546452393d6 0x29c62978a7093d7 0x26324e4c1d31391 0x18cc003498d9352)) (q (w 0x18d631a80068c67 0x1a315c62b000d 0x18bc003462d8c5a 0x18be33181e0800f) (w 0x782331c66503c1 0x19a40f046658cce 0x199e351836e83c3 0x19421b7c6a706dd)))))) (q (q (q (q (q (w 0x1b7c32946518e26 0x193634f864c8ca7 0x1ab232ac69f0ca9 0x1c6c33646698e36) (w 0x1a7e38e87048cdb 0x198a315c71d0c55 0x1c7433346638e3a 0x190e38686428ccf)) (q (w 0x1a92316c70d0c59 0x1be400346a38e1a 0x199637c8664800f 0x1ac21b7c6f906dd) (w 0x1b5431946a58daa 0x1a9e36a86a88c67 0x1922322c6930c89 0x1a4c33946498d26))) (q (q (w 0x1a1634986848ce7 0x18d2348c6930d21 0x76400a46358d26 0x79e0f3801483b3) (w 0x520efc1df0029 0x77400a41db83b6 0x7960f2801483bb 0x52349c78b0029)) (q (w 0x1f4400a46a98f8a 0x1ac63e680148d5b 0x5236ac76d0029 0x1f2400a46df8faa) (w 0x5639480148df3 0x7d2006c00d03e9 0x4c0fa40118022 0x14a41b381d68027)))) (q (q (q (w 0x7d6298852683af 0x2a22079c53101e5 0x754538452788d6 0x1c160cc8a9a8a53) (w 0x1c3625084970d4d 0x2352170c2e101f9 0xd3c2fb47139606 0x2a0c2388a2c869f)) (q (w 0x112427485c9099e 0x1c6e29287e906f6 0x77238ec0350601 0x1682394c011001a) (w 0x4a23b6c42f0842 0x1bc123478b8066 0x1f26077833a8f8b 0x26fa3e6c6330d05))) (q (q (w 0x1fd23e8c7e90c4a 0xf8c3e885d90c22 0x1fb429285c9099e 0x2b8a3e8c4eb06ee) (w 0x1c6c27583770eda 0x1c6e38d87d1089a 0x1db63088a690fe9 0x1c6c30887f50bb2)) (q (w 0x1c340f0471b8fda 0x1f4634782ec8e1b 0x173a3eac46914c5 0xffa516c5cb08d6) (w 0x166c3f04a638d76 0x13a41f98a8294e3 0x1c6c53887e906f6 0x1c6e3f4837b0892))))) (q (q (q (q (w 0x16aa1a4c3490c6d 0x2a3620b8a899356 0x147254dc3770981 0x2b8e27e84310386) (w 0x17ea581c06b048d 0x2682461c3551186 0x2c260088013001a 0x105c35dc6bb07f5)) (q (w 0x2c360ca8b0b8106 0x2c3e163811505f9 0x55417d82111341 0x18943fa4b11858a) (w 0x13ac589c7ed0c22 0x2c5638d83e90e36 0x105c1fd85750b55 0x26ac34a86b70106))) (q (q (w 0x2a6c28c4b178d32 0x2a6e38d8b1509d6 0x268258ac6110fd9 0x1fd258cc1190242) (w 0xf8c5894b15962a 0x13ac54d844d099e 0x8a417d4a9b8e36 0x2c6e162833a9627)) (q (w 0x2b7c22683df099d 0x4145394b1d89d6 0x2c7c0a8878c963f 0x124c3a7818b0266) (w 0x135428e85190882 0x1c7c1f183e9099e 0x2a6c58e87e3162a 0xd7238dc71b09d6)))) (q (q (q (w 0x188a54dc1670186 0xc0c1ac4b2188d6 0x2c96083847c9647 0x128c08281951559) (w 0x2ca637e85f8964f 0x2cb64a68b2b8e1e 0x2cbe33186f10ab9 0x61a598c4a30e21)) (q (w 0x20c0b84b33812e 0x184c3f641718702 0x2cde38d8b358fe2 0x2c7c32d85bd0e21) (w 0x1c44d0471194fa 0x2b2c26784d301ce 0x20c5934071891a 0x2ce60df874f0f1a))) (q (q (w 0x16ce54185b315e5 0x134a579c5e30c45 0xf142674b3b8266 0x16b259fc441167b) (w 0xaca5a0c3550c76 0xad419d4b43864e 0x12425a3c133168b 0x1fa45844b49806e)) (q (w 0x2d2e01283869613 0xdea112c2250ab9 0x13125a6c5010a06 0x6c41a84b4f86ee) (w 0x16b410f85f696a3 0xac41ae4b538ab6 0x6bc3ee872b16ab 0xfe25abc18b0362)))))))) (q (q (q (q (q (q (q (w 0x1d3a5a5c3fb1696 0x841ff4b5996ae 0x175a5adc38308fe 0x17225aec5fb05b2) (w 0x17d25afc5df088e 0x17842e54b5d96ba 0xf6c1ec83f896c3 0x174010863487b3)) (q (w 0x110a010c3fd07f2 0x17623d847f01ba 0x37422180210d8d 0xf5206ec47b08fe) (w 0x8942fc4b6387c6 0x1b4c27342258bea 0xed426244e78d46 0x173424884710d47))) (q (q (w 0x113403846d38232 0x2d9631b86f480e3 0x2d9e1a889190a15 0x1e325b4c2110601) (w 0xf8c3124b6b95ca 0xfcc2678a8316db 0x2dbe3f686110fea 0x5ca5b8cb6d07a9)) (q (w 0x2dd607f8b738cc2 0x135c5bbc0730679 0xb145b44b7982aa 0x29cc07f81110fb6) (w 0x5443b7878d0326 0x2dc426a8133028e 0x1fb430887f51342 0x13525b4c4530882)))) (q (q (q (w 0x1f8c5b4815516ee 0x2cd45b783f3135a 0x188c2e3833a96d3 0xc0c474850896df) (w 0x1fbc2e882fb0826 0x29fc2ca85cd0a9e 0x29dc57248e9858a 0x4cc0a8878d0326)) (q (w 0x80415c82f094ef 0x8942fc8b53060e 0x1a04338844308b2 0x1c31986c70dea) (w 0x11fc09a83f70c6a 0x5cc0bb847d16b6 0x1adc4a689ab1182 0x1b6c36c86610d1e))) (q (q (w 0x44428586e10dae 0x1b4563878d0326 0xf54004800f00ae 0x1f6c53b84d9078a) (w 0xfcc3d587df11d2 0x16ec4d687e30fe6 0x13cc26d8b350a72 0x1dbc3f48959073e)) (q (w 0x18443fa8b6909ea 0x2bac28540078fda 0x142436486d6844b 0x16543ed87ef0826) (w 0x1c22084c91636 0x26b43f18b6909b6 0x149453f4007966a 0xfdc55987da87ef))))) (q (q (q (q (w 0x5443b7878d0326 0xe042698133028e 0x26b459a80070fd6 0x1cc12346718fc6) (w 0x11ec22c88d48d93 0x1adc4a688c101ba 0x104c28486d70db2 0x51c19d4ac78702)) (q (w 0x2d4e5bb83d495d7 0x13d43b78a7709b2 0xfdc3ed8b1509e6 0x1c33884db07e6) (w 0x19c63f189ad166a 0xfcc26a8b7716e1 0x103c044862894ef 0x143c0ba83d909be))) (q (q (w 0x2aec0c9810b0a16 0x26843b7878d002e 0x4cc0aa814702a2 0x1eac3ef87e714ee) (w 0x246c368866108a6 0x11ec36586d90d9a 0x2c543f583810882 0x1c4d68671166a)) (q (w 0x2d643f743d98fc6 0x136c563850b0c53 0x11ec36586d907b2 0x1fac1c086710882) (w 0x1f7c59a85bb000e 0x26b43f187f30f56 0xf661ca848e800f 0x2a0c338c371169d)))) (q (q (q (w 0xfcc59a844d00e2 0x2d7253bc0070a0e 0x1bdc385858906da 0x94410f82d90c6e) (w 0x23042d688d50bf6 0x2b3c36d86d91356 0x5ca10fc5550a12 0x1a3c55142519242)) (q (w 0x1f6c18982ec85b3 0x14921b6c2b5058a 0xdb42e785898b2a 0x2d5c28586e10d1e) (w 0x136c24880ff0e9e 0x5545bb8a1c8def 0xe3429285cf11ee 0x1bda551c44d071e))) (q (q (w 0x256455184890926 0x11343f987e9162a 0x1fac47487da8def 0x17342e888d50a22) (w 0x69434788c106da 0x14243a786e10db2 0x1224248849301fe 0x1ba21b6c41309b6)) (q (w 0x87c56785750ae6 0x155420987ab0fce 0xe3455f87ef0fd6 0x13d43b7836d06fa) (w 0x1fbc58a861512b2 0x2cd42dd844d0dee 0x1fcc3f48a7709b6 0xb042e54007800e)))))) (q (q (q (q (q (w 0x51419e421f8bc2 0x1354077845486db 0x1ba607682fc8a23 0x11ea37bca470a39) (w 0x3c43e448e98702 0x146a53bc4550f93 0x2cda37bc6f7095e 0x2cda21ac519086a)) (q (w 0x1f9458a84ed14a6 0xf5426a4aa3800e 0x115400780ef1577 0x2af423e4ac79506) (w 0xb1417d4abd8926 0x1db62e3876c969f 0x2a5626a8a950681 0x4cc54a4b5782a2))) (q (q (w 0x2d5c3c68b1f152b 0x1fb454184410eda 0x124c25987e30e9e 0x1c6c1b883f3086a) (w 0x62c00387e5166a 0x1db45ab44359546 0x1c6c1b88a830fda 0xcec58885a096af)) (q (w 0xd541818ac3058a 0x22ac5ab878d162e 0x11042298b390fba 0x10dc39587ed1506) (w 0xdc43f983f30a32 0x1c3f28b350e36 0x10d43f78aa30316 0x2b0c03887e29587)))) (q (q (q (w 0x27a42d54ac3966a 0x1a6446089ab0bf2 0x105c18e83550d2e 0x6fc39587dd1156) (w 0x2a524f4c18b037a 0x2a0c2208b1f0eda 0x1f8c249818b06e2 0x1fb438d874f0966)) (q (w 0x124c3a789e90f1a 0xfcc21a87ef1586 0x1f9459a8b150fe6 0x1c2a21acaa3000e) (w 0x2244e3476d8c6e 0x2c5427684348113 0x1caa003c0070fca 0x1eb43a78091035e))) (q (q (w 0x1f8c3c68183030a 0xe3c24744358316 0x2a56194835893d3 0x12c625b84b106f5) (w 0x22ba551c12107b1 0x1822457c46f07ce 0x14442674ac38bda 0x2f409681768a23)) (q (w 0x2c5e2f286229623 0xb2a59cc07d0191 0x2d5e19c833d01da 0x2b6a5acc2bb0675) (w 0xdcc59b4b5b8aca 0x2d761958aa8966f 0x173a5b4c3b70911 0x40c0b94b7188a6))))) (q (q (q (q (w 0xfb41f184ce96f7 0x2dfe279871e96fb 0x1c7c2098581159d 0xefc2b089590fde) (w 0x2e0624987e90aa6 0x12f25c1c0ff0921 0x12c25c2c37106ee 0xdea5c3c44d16fa)) (q (w 0x2da44ac4b8987ce 0x2da63f48071089a 0x17745c5c2c10b99 0x12c45c38b7e971b) (w 0x2e1e0a8833c96ff 0x444584878d1216 0xb143ed82ed16ba 0xc0c2ec82b505be))) (q (q (w 0x1f6c2a78a5e96bb 0x11f407f874f020e 0x2d742e585cd0882 0x1b8436b868f129a) (w 0x2dfc3f185d90926 0x104c3144b8f8fd2 0x181c5c785090a16 0x176424987e51702)) (q (w 0x18a60038b35162a 0x18a45c0c4db0c45 0x1c59a8b150bb2 0x162c45687ee8c53) (w 0x25641bd857b0e3e 0x181c2a983bf0a7a 0x1a3c48d86eb16ba 0x119c23d86d10d9a)))) (q (q (q (w 0xe042e485cb0882 0x1f8c31487eb0a4a 0x2c542ec87ed16fe 0x1c59a87e90926) (w 0x51c0c246298fca 0x67c3b7878d171f 0x18825c8c18b0356 0x2b145678b938b02)) (q (w 0x1f942098b690fc6 0x18a42ec86050aa6 0x2b160038b15166a 0x1c7a567c58d0c41) (w 0x11244ac837b0b16 0x15842b385250b92 0x18143f48ac50fde 0x2cd43148b150bb2))) (q (q (w 0x2c542ec8b81000e 0x2b82314c007166a 0x24091471f858a 0xef42768518958b) (w 0x1c6c25d85d90c0a 0x2c543148007166a 0x27c0da8184800f 0x27c3d681868c53)) (q (w 0x1e3421a872b156a 0x10d60c58199035e 0x1cac0a0809f0309 0x6940d7878d0ede) (w 0x27e3a7818b0332 0x144221ac4790869 0x10d43a7476f879a 0xdcc2f18a3e8f5b))))))) (q (q (q (q (q (q (w 0x2da6235837a956b 0x2e0604d80951341 0x2c92538c00714e1 0x2bcc1bd4b25893e) (w 0x2e5e1bb876e972b 0x182a5ccc3bd0c09 0x2b645c8460b8606 0x2e4636e85aa95b3)) (q (w 0x11f423d80290709 0x2e6e29386268053 0x142a5cec09f0a15 0x1eb428548cd919a) (w 0xa2c14786368f5b 0x2e860888176973f 0xd6a5d1c1c106b5 0x11342e44ba58652))) (q (q (w 0x1f842cd8525174f 0x1fcc58a85d9000e 0x282c4b94ba9966a 0x1f6c088878d1417) (w 0x3c423e80ff058a 0x14942e485cb0882 0x1f8436b894d14e2 0x289a5d5c5d9000e)) (q (w 0x131c31143e187c2 0xd6c3ee4bad8bb2 0x1b443478b5d15b2 0x2eb4203837d08f6) (w 0x172c22080f11702 0x1cac53885250b92 0x14240c58409083a 0x2ea43f18bab0a16)))) (q (q (q (w 0x1f843f98b150bb2 0x1fbc59a87e5000e 0x1e3421a8a788fbb 0x2c6408f874f07a6) (w 0x10d607f80070fc2 0x23542e885250b91 0x1fac3f786d91182 0x1c3f0844d0f5a)) (q (w 0xb14554847c8f5b 0x17442e485cb0882 0x1b644a688c111aa 0x14945ce8a798dae) (w 0x29c43f587ad0fc6 0x1f9400387e10fba 0x12323d6c7ef166a 0x17223eec4510232))) (q (q (w 0x27e43114aa98bb6 0x172c16f8b091216 0x29ac53885250b92 0x1fcc58a85d90c12) (w 0x2afc3d68493166a 0x12323d6c7e50f5a 0x165c3d649f988a2 0xd723d6c0070fc2)) (q (w 0x177c3114abf836e 0x169436e850e95b3 0x2c6624e850e9613 0x189252eca5d0a1d) (w 0xfa41bd4b5d8b16 0x2ea61bb8592973b 0x1f6c0b988cb1395 0x47407f84350f1a))))) (q (q (q (q (w 0x3b41c489a10922 0x17242e784c50ba2 0x1d3c2cd852516be 0x266426987f30266) (w 0x1c4226849316fe 0x1eb426d87e50fd2 0x1c3f08b15166a 0x296c36e85ac80e3)) (q (w 0x2dac3ed4435883a 0x134c53f813302a2 0x101c266833a8e9f 0x171c3898b8106fa) (w 0x19843a7844108a6 0x296c38c84090e56 0x1fcc53c88d50a1e 0x1fbc31185d10bb2))) (q (q (w 0x1fac56685250b2e 0x2cd403887e314e2 0x1f9400387e1162a 0x1f82038c7ad09b6) (w 0x1f940388007013e 0x27e47b833a80e3 0xbba389c1150305 0xe24244472b820e)) (q (w 0x3fc50547ad889a 0x114c55e847d0f1a 0x19844a6874f0882 0x174446a87190e1e) (w 0x1fac29287ef0c46 0x1fcc3f1859b0b2e 0x2cd438d84bb0966 0x146428e84930316)))) (q (q (q (w 0x2cdc2128b1509da 0x1fa400387e100e2 0x147425d892a800f 0x40c54240718a3e) (w 0x1d3e07884548e37 0x18323f4c4211469 0x97c31047eb865e 0x282e23885ec9333)) (q (w 0x2e4452d4a718c0e 0x3ac0ec4a79883a 0x4740c44abd8072 0x2c561c9848e959b) (w 0x25c259ac2450679 0x1d4259bc34b09ca 0x13625b5c80d0946 0x100e22784910806))) (q (q (w 0x76a5c0c31d1019 0xc745b34b9180de 0x13e41bd4b67895a 0x54426c4bab89fa) (w 0x4c00887b0975b 0x51c19e4baf9006 0x2ebe0068bae9763 0x2ece23884670b91)) (q (w 0x288a5dac1050ea1 0x3bc2674a2388de 0x4144ca4bb789aa 0x4fc0dc8184932b) (w 0x2eee52984c09773 0x175a5dec2c10671 0x261c1fd476d8eda 0x12fc1b984c2930f)))))) (q (q (q (q (q (w 0x130e4018bae897f 0xd725d7c42b0a39 0xb2419d4bbf854a 0xa1c2aa88c29783) (w 0x17ec46f85409187 0x2f0e46088d491bf 0x2dc63d888f716e1 0x2f1616085dd0b95)) (q (w 0xce25e3c1bb06bd 0x4a25e4c33d01da 0x1a0c15c4bcb801e 0x6a43b54bcd85aa) (w 0x2f464ac84d2979f 0x7725e9c2e30595 0x9aa5eac0e90066 0x45c514467d8cfa))) (q (q (w 0x25064a083549453 0x7725ebc11d0f81 0x11a45c44bd981d2 0x260a5c4c4d909aa) (w 0x11342e74983822e 0x172417185ce97b7 0x9344e34bdd889a 0x2506185894097bf)) (q (w 0xe4c5188467091d 0x2f8e08b818297c3 0x1d325f2c8bb05d9 0x6125f3c759022e) (w 0xe341bd4be9829e 0x7fc0fd89c697d7 0xbc411d8a3c83f7 0x26a444141ff84ce)))) (q (q (q (w 0x2c1e1438b06947b 0xd6233ac67504cd 0xedc2474bed854e 0xdc50b4bef877e) (w 0x135250bc491091a 0xdec4ac8bf196da 0xd40fa855117de 0x13d426a4bf3806e)) (q (w 0x245e54bf58282 0x115423484d49797 0x2fe61e98bf795f2 0x164a5fdc5d111a9) (w 0x46c5ec4bfd84be 0x11525ffc2ff05f6 0x7f44324c0188d2 0x13c45908bd09807))) (q (q (w 0x13e42124b2186e6 0x163c3124c058a3e 0x30263f48070980f 0xe72605c3b70739) (w 0x105c37f4c0d876a 0x2140478724981f 0x1e5404087329823 0xe041fe4c119822)) (q (w 0x305620b85ac9827 0x1ffa584c4131611 0x261c2874c039806 0x305e1c08994930f) (w 0x250260cc11108f9 0x30761438c1b83fa 0x205c3c8819d0e5d 0x3086272850a983f))))) (q (q (q (q (w 0x2a12611c103133d 0x104c1fd4c258222 0x204c0478790984f 0x11ec2e0853c9853) (w 0x14f61c0894d0dce 0x17063a1829f1045 0x21fc008800d0d59 0xa64149800c9857)) (q (w 0xa641498728985b 0x30c62cf8a82985f 0x1e7400680110d25 0x23fa619c79d0026) (w 0x1ed261ac5cb145a 0x29c0f34c37814e 0x28461b4c398142 0x233646685f8986f))) (q (q (w 0x30ee0a4814d0f69 0x205261ec0f109b1 0x17aa61fc81d0702 0x16642c94a039406) (w 0x188c310824707da 0x16641234c419216 0x11d4312825b0b26 0x188a621cc4106ee)) (q (w 0xc02622c5270992 0xb7c19c4c4781da 0x17a650185e89893 0x280e20a841d108d) (w 0x15ba625c0f30b95 0x1074467456f97de 0xfea627c1af189b 0x167450c4c518d6e)))) (q (q (q (w 0x2f8e09d8be29433 0x13f428e83eb02d5 0x3156173833298a7 0x29c04e80a10029) (w 0x47405381888143 0x113c4db8a2898af 0x9140a88c5703b6 0x28a61068300936f)) (q (w 0x315e196832f0019 0x47c048809712ed 0x316e165833a98b3 0x31765ec80ad0311) (w 0x189262dc9c118b5 0x1ac19e4c5f84b6 0x318e0a6818518c3 0x2f560c28bd50675))) (q (q (w 0x1fea632c5d90c41 0x318c5ea4c678702 0x31a62cd852497ab 0x188c31083ed0b25) (w 0x1ea636c2e718d7 0x31be0b0816507de 0x27c600789f11369 0x1732638c32f06bd)) (q (w 0xd6a639cbc101de 0x6bc53c4c7598da 0x2b2c0914a79895a 0x24c3494c77891a) (w 0x26413d4c798132 0xa6e14d820718f7 0x31f6218843706f5 0x8b263fc6110f41))))))))) (q (q (q (q (q (q (q (q (w 0x32063038609077e 0x11c41b9822d0c19 0x12a116cc810bda 0x1d2a00ec3af003a) (w 0x104c2864c83895a 0x321e2aa85a6990b 0x25643124c89850e 0x32362f286209917)) (q (w 0x323e62487c51381 0x2562648c5990c0e 0x17943ce8c910ace 0x184c3d24c91962e) (w 0x187411785b89927 0x262c25d8a550c1a 0x168c30a879d1256 0x1764649498b8ad2))) (q (q (w 0x29ac64ac7a114ab 0x7f4347872a992f 0x1e343cf86e10f2e 0x16642ca850b0962) (w 0x1e3c2dc81b10b16 0xcac11787910e96 0x136c2b48303065e 0x22bc249898b0f32)) (q (w 0x2954303472b8f3a 0x15a464b87a10e56 0x1e9430987a08e57 0x29560d8874a9317) (w 0x146264bc32f06b1 0x32543114c99948e 0x1cae6488c330e56 0x134a648c43906f5)))) (q (q (q (w 0xefc2b84c95828e 0x1d2a2b8c603046a 0x9aa301c76b034a 0x136c312491f923e) (w 0x704032807c9937 0xdc41dc80cd0192 0x327e19482fa993b 0x18324d6c9ad0fc9)) (q (w 0x12744774ca18652 0x1d9c24f886c91df 0x236c42748ef91de 0x454623871291b7) (w 0x23bc46d885c988f 0x1d5c24f883a91b7 0x13ac1e884d09947 0x12241db839a994b))) (q (q (w 0x219c24f8760994f 0x1d9424f886a9953 0x32b600881d89957 0x30ca657c29306b1) (w 0x1d2a658c32f065a 0x6345bd4cb3820e 0x4400986f896f7 0xcbc196887718ae)) (q (w 0x32de15f833a996b 0xcec19e824517b1 0x32ee26d84d29973 0x23d439281b30f31) (w 0xa9415584c291eb 0x32f6277890e8987 0x1ff265fca2f0a3d 0x104c2874bb5976a))))) (q (q (q (q (w 0x288e2598a229983 0x7247ac8f5183d 0x4c394401d843a 0x16fe2df8bcc8e53) (w 0x26fa514c1211451 0xde455a49a39346 0x2ad624f8afa937f 0x31d257dc3791641)) (q (w 0x26a46404b2183de 0x2cde0d58b36979b 0x2b620a5c14b13e1 0x7440fd49f189e2) (w 0x2fce0198bf283f7 0x2be05780090161 0x2c6093800b0255 0x31ca093c59f1431))) (q (q (w 0x70454d412b8592 0x2a6e0d88b669433 0xff25b3c25b0b25 0x307e1c08415010a) (w 0x1e1a639c9af06b1 0x172a63ac86f0326 0x2d22640ca2d0bde 0x4ec6374b498066)) (q (w 0x142a07dc00f01f6 0x10543a34c6f922e 0xc8c1ac4cc3909a 0x331e1c08540998b) (w 0x332642683811121 0x1dca665c13b0e25 0x240924ccd834a 0x4543748712999f)))) (q (q (q (w 0x11a421f85188dd3 0xd6a668c37306ee 0x2d942af4cd3836e 0x1cdc20b883c96cb) (w 0x23e604e88f899ab 0xbf266bc1af0e95 0x228266cc60705c6 0x123266dc88d0aaa)) (q (w 0x39c0914cdd88d6 0xfc61f8807c99bf 0xcea670c0e70675 0x7bc4d387c58f8a) (w 0x3396276862499c7 0x30d2673c2ad13fd 0x16343124ce9858a 0x3204105852499d7))) (q (q (w 0x33be251874a99db 0x33c62c685e9159d 0x2d3a679c5530aa1 0xce267ac71f0452) (w 0x2f267bc27b05e6 0x4c0ef48eb91d6 0x14c6298800d0022 0x76267cc2bb0e51)) (q (w 0x33f60088cfb8026 0x33fe3a184171091 0x9be4d3826f06b1 0x3406197829906b1) (w 0x17da681cb6b0ff9 0x30f419d4d058aaa 0x11345654c3d82a6 0x4dc09a86349a0f)))))) (q (q (q (q (q (w 0x18d60a384d4826f 0x33e2684c9ab143d 0xce2685c2a50556 0x95c1ae4d0d858a) (w 0x2d3c01c82fc9a1f 0x33e417e4d11858a 0x492689c0390412 0xb9c2e54d15896a)) (q (w 0x34660f78c6c9a2f 0x289a2f4c5e90c41 0x289e2468491076a 0x31ac2f48ba90bd5) (w 0x346e20e88d09753 0xbfa68ecb7d0b25 0x183268fc0350066 0x17b2690c3bd0776))) (q (q (w 0x17a22f6c2c50576 0x1c92691cba904be 0x82c67c4d258512 0x91a693c2fd05fe) (w 0x31fc3d44d29801e 0x29c65388ca098ff 0x372695c3810f29 0x282c30640dd8702)) (q (w 0x41c4e84a0b8c0e 0x91a4e8c3130946 0x2872696c25b0b3a 0x2f9a697c06f00e6) (w 0x1d325f3c479023a 0x1d32698c1150236 0x343ae80110026 0x3437c4d338eba)))) (q (q (q (w 0x34d643b80130022 0x76a69bc2411791 0x320269cc013001a 0x34ee19483270a62) (w 0x4c008800d0f71 0x7f43fd4d3d9082 0x142c4354d3f9086 0x16dc3034d418c26)) (q (w 0x34d26a1c3590c42 0x35160098c2b0c26 0x350c29b85d90bca 0x2b4e1ac82a715a6) (w 0x1c126a1c5d90c0d 0x159c5684d478702 0x35262998ad18bfe 0x16d61ab85b50a3d))) (q (q (w 0x16d41ae85170b71 0x352431086010c4a 0x187464c45b595a6 0x162c51a86050bc6) (w 0x14d456885b50a6a 0x35122dacad30b6a 0x14c429a872912fe 0x2b4c196832f0b1a)) (q (w 0x30ac3098cb495a3 0xcbc29881dd12fe 0x3265acad3065a 0xcbc1968cb512c6) (w 0x4265acad115a6 0xcbc5688cb512c6 0x21fa4b1cad3065a 0x14c469a8613174e))))) (q (q (q (q (w 0x14cc3028379097a 0x4c29b85b506ea 0x2b4c196832f12c6 0x72c21c895886f3) (w 0x16e445b81f10b6a 0x2b4456986210bfe 0x16d627a8379054e 0x316c4b1c0f11369)) (q (w 0x2e1c0a882430676 0x2b4c19485970b6a 0xde6568837918ca 0x1d622dac0851091) (w 0x72a569c1110206 0xde43124cb589ea 0x343e0437995a2 0x1c82568c0110026))) (q (q (w 0x1ea6a2c1a9034a 0x18e0b5816500c6 0x1cda03dcad31769 0x52569c1950332) (w 0x218c5684bb58022 0x2b46189876090c7 0x30aa6a4c3130ebd 0x7f44d24c2b8026)) (q (w 0x20340fe888e9a97 0x29ec51384d29a9b 0xefc4974d4f889a 0xeec4974d51876e) (w 0xf4c6534d538766 0x17342a380e903ba 0x11d43ea8d07125e 0x28746a8837b07c2)))) (q (q (q (w 0x11342698a7b1a9e 0x321404788d89aab 0x356604783fe9aaf 0xd726adc11105dd) (w 0x8ec1334d5d8376 0x358601981829abf 0xd426b1c1970eb5 0xbfa6b2c30b032e)) (q (w 0x15943f54d139a26 0x359e04789a48fd7 0x35a61428081133d 0x1812342c6850e15) (w 0x20826b5c5370a66 0xd72455ca0f1156 0x90c6864a0f853e 0xc2c4fa8b069adb))) (q (q (w 0x35c6074848c9adf 0x28da6b9c0f3048d 0x97c0654a3783de 0x2040ba4d7584c2) (w 0x35e60df81849aef 0x1e5a6bdc97f10bd 0xd141a44d7d8102 0xd265ea8182868b)) (q (w 0x2e7c3854bd5827e 0x138426e86aa9aff 0x9a4011820289bb 0x1ec3cb4d8184ce) (w 0x36160a189149b07 0x36026c3c1970eb1 0x27ea6c0c62f0cda 0x270c427445388a6))))))) (q (q (q (q (q (q (w 0x362604e81849387 0x29226c5c08f02e9 0x6dc1a44d8d827a 0x10ac28f4d8f827e) (w 0x364e0d687589b23 0x1dba6cac1a30eb1 0x18223b7c37709d6 0x1d626cbc5dd065a)) (q (w 0x326a6ccc735035e 0x16ac2868c9b8b02 0x1a6434d89ab122e 0x36762c58a349b37) (w 0x188a6cfc47302d5 0x18743024da18bb2 0x369620988ce9b47 0x28d26d3c6611609))) (q (q (w 0x13f628e851f09fa 0x1cd2383c7070bad 0x21c3194da99aba 0x71c5d74633811a) (w 0x20544e687fc975f 0x36b6495851a9b57 0x9a26d7c1f50aa1 0x30d417e4db191e6)) (q (w 0x32462198c90986b 0x8b26d9c61110ad 0x1882116cbcd05c6 0xaf45b04db585ce) (w 0x17ec22f85d6857b 0x27f430f445f8bee 0x15541a78c869b6f 0x36e60de8734869f)))) (q (q (q (w 0x1de26ddca350a35 0x361c3cb4dbd8386 0x364e6c988149b0f 0x143a3e6c7cd0571) (w 0x9141b648d991b2 0x2d1e5a382ec9b7f 0x4e631686570271 0x18b60bb88f304d9)) (q (w 0x96c19e46578476 0xd841b2848091e7 0x75406f87cc9b83 0xc24146835481bf) (w 0x4445528ae483ab 0x18443078894851b 0x1f361c089de8613 0x280c39984130e81))) (q (q (w 0xd6412b833c9407 0x107424e889c9b87 0x219a6e2c50d0a16 0x18444074dc78c22) (w 0x372e23a85ec9b93 0x3736185810713ed 0x181c23783bf0979 0x30943a544bd8c12)) (q (w 0x2e043a84dcf8ea2 0x28443a94b8193aa 0x1ec6594a1193aa 0x183c3b24cb388f2) (w 0x374604781768c1f 0x183c3b44dd3820a 0x34e60088d388c1f 0x78231dc63b0b4d))))) (q (q (q (q (w 0xd4c18d8317068e 0x1ca218dc28711e2 0x37a6eac2a9055e 0x184c4244dd785aa) (w 0x1f1419c4dd9908a 0x30ae43f8c2a8f8b 0x376e3a2830d0e59 0x149c47986c909ad)) (q (w 0x51c311833b0c4a 0x197226bcbb109ea 0x1cc5b148f39512 0x2d8e309889a9513) (w 0xa1c56e4ddd9126 0x37860ec82fa9bbf 0x378e40980850e5d 0x225a6f2c61310ed))) (q (q (w 0x32126f3c8a10c26 0x227a36ecddf0dba 0x23c26f4c7830696 0x1aaa6f5cc851232) (w 0x14326f6c4e309be 0x247c6094def89b6 0x1ce4492491f83fa 0x14ac2fa47278e4e)) (q (w 0x190c3234c138a5e 0x191e49f8d5a8c87 0x2a2a49fc19f06aa 0x2b8230bc61b0c2e) (w 0x5146c2461b99f2 0xd444788de89b0b 0x37c667c833a9bd3 0x1ee60aa81530f71)))) (q (q (q (w 0x2ed600680131769 0x298a6f0c1dd1bc1 0x1f026f9c36106c6 0x37a0a1c1450286) (w 0x1a241784df585a2 0x37de03b80c68d13 0xfea6fcc5ed0c11 0x8440f24dfb8afe)) (q (w 0x149410881de9bfb 0x331e0fe8cc69bff 0x380644f86111125 0x212a701c2c10675) (w 0x1b52702c7fb061a 0x381e008800d0026 0x1ac2704c4f50c49 0x382e008800d0026))) (q (q (w 0x2492706c1ab0eed 0x383e3e588791066 0x384619c82b505e1 0x1dca709c5c50c0d) (w 0x95c69c4e158326 0x2ea415687289c2f 0x184c42b4e1992ca 0x226270ec85b1c37)) (q (w 0x6743914e1f8c26 0x7bc6354e218326 0x389639487c49c47 0x18fc35b8dfb04d1) (w 0x1e8a6fdc6e10dae 0x9ac0ba8d259a4a 0x1ea2713c63f0cc2 0x7bc1594c7598ea)))))) (q (q (q (q (q (w 0x2f3c3924e2983d6 0x287c3d44bcf9c42 0x211c14487329c43 0x38b61e28b0a9c57) (w 0x1dea717c63f04d1 0x1784635418f831e 0x38ce25e86229c63 0x38d60cf81990ea5)) (q (w 0x34ca52ac19f14a9 0x6740cc8721054a 0x6640c987489c6f 0xac40e546038c06) (w 0x382a71cc35b06b2 0x104c54c487b90f6 0xe044454e0b9ba6 0x1d5c256884a9c77))) (q (q (w 0x38fe0e08bbe9c7b 0x2c42720c15d0c49 0x207a588c6610c9a 0x39164118e438c26) (w 0x33e4723cd390671 0x1cec5da4e4992ca 0x1d240d787228e77 0x155440e4bb59a8a)) (q (w 0x392e04081769a8b 0x39363b4849f10bd 0x31c2727c6110ec1 0x335a638c2ab0382) (w 0x6643904cd7833a 0x247266bccd70e4a 0x4fc19e491d864e 0x59c23b80fc9ca3)))) (q (q (q (w 0x184440f40fd82c2 0x3fc6ab4477904e 0xbf410881249ca7 0x1ca272acae105f6) (w 0x16546644e57947a 0x23c7058995113e 0x236272cc199109a 0x226a72dcc111406)) (q (w 0x127c0cc88491c16 0x153c57780129cbb 0x2d3c38f896b1caa 0x4e19489a9058a) (w 0x494577c0e71635 0x39561628d1105fa 0x397e2ec84bd1b41 0x398612f8e090395))) (q (q (w 0x398e1ad8359054a 0x33a2678c1ef19e1 0x1c7e2ca871f0b12 0x18444228e0b1c01) (w 0x1c7c24f81991cb2 0xcc52f4e5984ca 0x399e6348c809ccb 0x4c1628e5919c6)) (q (w 0x305a72cc26508f2 0x387c4514c17811e 0x228e72c83098612 0x142c6b984db18bd) (w 0x196422086d714fe 0x4cc0378a7d163e 0x6641628d0d0676 0xc8c71c4c5f893e))))) (q (q (q (q (w 0xce419d8d39028e 0x25941bc8cf119f2 0x376470588929c3f 0x127c0cc8e5d0c26) (w 0x141c4518c5f1c3e 0x2b8468582b29c17 0x25941948a951cc6 0x2594731861a9c73)) (q (w 0x32420284ce8c37 0x4c4285804109b6 0x196420486510dae 0x311453e8aaf0cb6) (w 0x2ec419c81cb0266 0x163c5b3835d067a 0x17a45d48d2304c2 0x38e430d83030646))) (q (q (w 0x387c082849f0332 0x994705859b0a0e 0x34e2020c8a318be 0x186e67c833919c6) (w 0x228e4b2837919e2 0x10419384791ca9 0x2bec3a74e0b8612 0x51c27a8c950676)) (q (w 0xaac70fc1cb0e9f 0x382c62f835906b6 0x141c23c8041064e 0x317e2a785ce8083) (w 0x15147094e0b993e 0x32842a4892e9c27 0xbdc24285509c73 0x384c5d38e390bfa)))) (q (q (q (w 0xbea705c44d1c16 0x2ecc4d14c5f98be 0x396609982509c73 0x397619187291a75) (w 0x33b60f58ced15d9 0x2b8269dc3231a75 0xb1419480131c16 0x216446d8cc08027)) (q (w 0x196409086d71076 0x4cc073817303be 0x32042988d6d0676 0x141c07f80130e3e) (w 0x149238fc2c519c6 0xca46748e0b8a9e 0x39a616282fd14be 0x39a40098e670e3d))) (q (q (w 0x77a009c2c519c6 0x395238fc1190242 0x82c2928a7f089a 0xb14009832715da) (w 0x4e020819904ca 0x33661948cd914e1 0x2362009c0130611 0x20ec46cc08f0826)) (q (w 0xaec6714e6790b2 0x39b66858a949cd7 0x32b2737cd0b06b1 0x32b673782fb12d6) (w 0xf642b8c5710aa1 0xbcc1218977072a 0xf6619d833d0586 0xca44d48e6d193d)))))))) (q (q (q (q (q (q (q (w 0xdcc1df8ac29cdb 0x2b8415d8a710ada 0x9942d04ac38652 0x1b5c20a8c509cdf) (w 0x16e44808c8a98a3 0x254a738c58d054e 0x39c4739c729001a 0xde42b78589057a)) (q (w 0x132431242bd8b2a 0x1bc123858d0adf 0xb1453f83390676 0x33ea738c2650b12) (w 0x228a67dc011001a 0x99473888a399ce 0x2d7c2624e718026 0x123424883b50a9a))) (q (q (w 0x26664cc8c6a876b 0x1a8e24686a30921 0xbec570822906b1 0x39de2358a829ceb) (w 0x188c31285eb0b1e 0x27cc66e85ea9cf3 0x7643e486a299bb 0x23c52f883b0422)) (q (w 0x19840b9817501fe 0x319426d850b0dc2 0x141c6968c430c4a 0xb1419d806f0266) (w 0x2a8c36f4e7b9a1a 0x124c25688db0fba 0x16846968e7b18ca 0x1bc0cc850704ca)))) (q (q (q (w 0x39ee68682c50676 0x29fc2b7c25b0add 0x39ec2cd8525048e 0xb14686833b00de) (w 0x4c738804104ca 0x39f67318d269cf7 0x25942838e6701fe 0x396c1558cac9ccf)) (q (w 0x39ac07f81210232 0x2a547338e7d04ca 0x396e4b285070652 0x3374733ca270c45) (w 0xbd46228e1d1cfb 0x163c12d8339067a 0x348c5d485e906b2 0x39ac4b28e5b1cff))) (q (q (w 0x390419e4e5b84ca 0x39867308cf89c83 0x32842a58c9f1cda 0x259454a8ba50fd6) (w 0xbd4622848c9cdb 0xd6412d8339067a 0x348c5d485e911b6 0x39ac72d84931cda)) (q (w 0x396e737850704ca 0xbf417f822919f1 0x39ca736c96506b2 0x66472d4e73864e) (w 0x39ec0098e710082 0x2b846568e609cb7 0x2e9454a832912ca 0x32544b28b4c995b))))) (q (q (q (q (w 0x72c65084b70906 0x46465682ab0462 0x39ac2cd85070242 0x39b25a6ca95174a) (w 0xca470e8b4d1cc6 0x25947358e7f0a0e 0x1047388e7b04ca 0x2e42009c0131cb6)) (q (w 0xcec19c82fd01ce 0x2d3616280419a22 0x33a25c8c01318fd 0x2d344c54cad8a4a) (w 0x14f436b4b4d8026 0x234229ec4130a1e 0x95c2e8835d0316 0x1e9c6b68d0d1882))) (q (q (w 0x1e8c2cd87950826 0x396e3d08c930b2a 0x343453f856f0675 0x1494649856f858a) (w 0x30cc25687a11cb6 0xc8c19483270f4e 0x4c5c88b4d0606 0xec24283988027)) (q (w 0x2d3612f82b28733 0x16b25c8ce291529 0x324e2aa841d0512 0x10d272dc03d0429) (w 0x393c3b444358512 0x2af2731c0131cc3 0x25ac7358c5f0022 0x82c16282fd147a)))) (q (q (q (w 0x153c6404c5f969e 0x39c61628b4f1cd6 0x7646408d6d0a61 0xb145a78ced19c6) (w 0x240e481826899c7 0x34e23bec77d1c0d 0x33d42a78b6112d6 0x25941628b4f1a1a)) (q (w 0x95c7204e0786b2 0x381c45182b3169a 0xace1ad81cb06b2 0x228e3b286130ec1) (w 0xacc1148b4f0026 0x398c1ac850704ca 0x25945f6861a8567 0xaac7358d328c37))) (q (q (w 0x9941ac82b3054a 0xa2448142b38026 0xcec11d87630266 0xb14686856f0b12) (w 0x184c3b24e078102 0x1d840ce8e071c83 0x398c19383231a66 0x297a703c0130566)) (q (w 0x153c26d87571ca6 0x14943b186250b36 0x34342b7858904b6 0x1c8471f86031c82) (w 0xc9c69987611c0e 0x4c73182b30646 0x3782009c0130e96 0x32a442b42b387a6)))))) (q (q (q (q (q (w 0x2fa60488be89953 0x1be2703c11b1665 0x311a491c9230c22 0x397210ac00b042a) (w 0x1f0e3e1832703ca 0x311e3a280851095 0xfc22dac5b50e85 0x994455426184c2)) (q (w 0x14ce2998d5487e3 0x33c2455c2e91965 0x6d46c64cb386f2 0x36360748ce09aab) (w 0x38d207dc1ef01f5 0x13dc3114e379c6e 0x32761d98c9c9c7f 0x33425b2c52b16c9))) (q (q (w 0x66c6b44cd188ce 0x29c61948a709ad3 0x8b2720c4cb0679 0x654588422d9352) (w 0x394e0db8b8e9623 0x38fa07dc1b701f5 0xc8c1374e3f8bbe 0x397620a83fa84df)) (q (w 0x39a2731c06d17ed 0x39ee162833b02f2 0x76a73fc0130612 0x2aea740c11b022a) (w 0x26d422a846906ee 0x3a040ee834088d3 0x60c38980331cc6 0x4c73f8151030a)))) (q (q (q (w 0x2c3c6888ce29577 0x317c67a835e961f 0x99455d8b0f0be2 0x3432587ce7f0026) (w 0x2aec1628d3b1a1e 0x168255dce7f161e 0xb0c1ec89770152 0xcf419d8b0300d6)) (q (w 0x1f0a1ecc8fb023e 0x32b419d82110292 0xbf469d83291ada 0x47c18482c514be) (w 0x386255dc0131576 0xcf419d82570576 0x386419c4b0f9576 0x39ac2f4825f048e))) (q (q (w 0x4c0a88b0e98bf 0x27645ff4b0f86b2 0x8a4118860713fa 0xcec6e18d390586) (w 0x5441ac8965067a 0xd6458783791c52 0x4c0dd8abb04ca 0x2c3e12d8d3893b3)) (q (w 0xc8c19485e9170e 0x259400989d9064e 0x1ca472349d99576 0xd745d28c5e97ff) (w 0x4c13289d918c6 0x38a469149d99576 0x318e7148cc498bf 0x1352656c2c5151d))))) (q (q (q (q (w 0x32b44ec42b38566 0x95c12349d98026 0x343e191835a99c7 0xf64714c4c9144d) (w 0x7d4311835907da 0x47c66e8c5f0bd2 0x6ec656896518c6 0x9940098abb13b2)) (q (w 0x25947398e6c87b3 0x7a415e8cf098bf 0x2594735859518be 0x4c08f83d9057b) (w 0xf661328abb13b2 0x47c73681511b85 0x276455d83d90652 0x31645a143d98026))) (q (q (w 0x260c1ad835d04be 0x47c0c38d0f0bd2 0x1ba468f89769687 0x47c0c1818700d2) (w 0x31662268b488dd3 0x60c0c3806912ee 0xed410a4c5f823e 0x47c5a18c5f08a2)) (q (w 0x47c15e86e9064e 0x27641ec86e90652 0x99428380131576 0x8566e3886e8027) (w 0x184c43342bd8026 0x4c0df83b590d6 0x34ac3cf43d9995a 0x2766308873e8dd3)))) (q (q (q (w 0x240c1448abb8e8e 0x343419d823b0266 0x1494700859b1822 0x39ac1628c810b12) (w 0x128c3b44b4384ca 0x2d0c63f4c5f914a 0xf6418482bd038e 0x36cc42f4b438316)) (q (w 0x32b61ec898a98c7 0x166c38c8c111c5d 0x16242928a3b1a4a 0x17444b5856f0606) (w 0x8ec0378c41048e 0x9941628d0d0676 0x1d2c0e387a70f2e 0xf6465680130f32))) (q (q (w 0x4c1da43d99686 0x96c70c89fe995b 0x259419e833b161e 0x100454149ff8bd2) (w 0x27f45738519099e 0x13b40a98a6913e6 0x34ae73589ff0bd2 0x36ce5a18cad04ca)) (q (w 0x1d6c2fc88cb14f9 0x17444b5830311b6 0x1bc6208133048e 0x21b41628d0d0676) (w 0xf640c58265109e 0xf660098b431b66 0x1bc123825b19c9 0x232e1628d0d0676))))))) (q (q (q (q (q (q (w 0x2d0c6d983d904ca 0xca473d8e5487b3 0x32b472f83d9195a 0x39b25a1c3d90652) (w 0x370c12382c3199e 0x1892656c33d0676 0x2ff6276876f17fa 0xde41ac82650b42)) (q (w 0xf641948b430612 0x36ce5be8624999f 0x2f242768ac713fa 0x178c4c589030476) (w 0x9f44cc81331822 0x9941ac8cad0b36 0x6fc0e383290316 0xf6466783791686))) (q (q (w 0xca472a4cad8612 0x2d0c0df83d9195a 0x2d0e6aa87c087b3 0x265e28f89970981) (w 0x13e627c8d9f0a35 0x1d2a656c1950e45 0x6343c34a9d953a 0x6343c14ccf8f52)) (q (w 0x23942884d9f8f46 0x6346564dc78a3a 0x8c45384cad953a 0x27cc3114a7183d6) (w 0xd724f9c4ed0a36 0xc2470ccd0f1a46 0x27cc4314e2f87b2 0x343c48e88b70026)))) (q (q (q (w 0x2e941ec83091c5e 0x95c69d48b787b2 0xd741ad82c51a1a 0x20aa48ec8b707b2) (w 0x128c3b049f39b82 0xc9c1ad4d3b90ae 0x95c7244dc187b2 0x38be6878d0d06ba)) (q (w 0xf6448e88b71b82 0x22de276851c87b3 0x72a48ec2c303b9 0x5540a381e50132) (w 0x34dc5c38cf7067a 0x128c3af4dc18482 0x63c3cc4e4790aa 0x1a0c7cbcf0e6e))) (q (q (w 0x9bc5a74bcf87b2 0x1c0798ce91902 0x127442f4e55858a 0xf6472a4e5f90de) (w 0x367c3b14e558612 0x398e0c6877a9b3f 0x3202739c1511411 0x39ee16285251cd6)) (q (w 0x39fe44582890e79 0x320273dce7b0611 0xb145a78277134e 0x39ec292830919d2) (w 0x12b420e87209cf7 0x12cc6a9851e9d07 0x14c46b687c29d0b 0x39c409081191902))))) (q (q (q (q (w 0x16747348ced1cd6 0x113426747c3858a 0x39ec3e1830899db 0x6343c247c39caa) (w 0x311473e4e558eca 0x163c587833905ea 0x17a469181e906b2 0x259473589ff1752)) (q (w 0x39c63e18bcf1cd3 0x1bc292856f048d 0x39ee1628d0d0676 0x186a738c7c31ce2) (w 0x339c6788e490646 0x186e3e18e711cf6 0x269e6918271134d 0x27fc587817b19ed))) (q (q (w 0xd6466283270bd2 0x5e417c4ce792ca 0x348c67c833b04de 0x339c1ab82930532) (w 0xa7c70f4ce792ca 0x339e3e1861b19ce 0x2ff42768db3158d 0xbe407389fd19ce)) (q (w 0x33e419d826f0bce 0xa4c14c8d231332 0x1f0c30d896506ae 0x37042768e7886af) (w 0x33141938e490b3e 0x186c3e1835706b2 0xbd46228a1686af 0x27fc587833919ee)))) (q (q (q (w 0xd6466283270bd2 0x179e4b2859f134e 0x186c2f383571c31 0x2bb472443578f86) (w 0x14945b082770482 0x16641ab82c51a1a 0x2b821abc7c30c36 0x68439245e79626)) (q (w 0x186e6568a9d0ed6 0x34cc3be818d1865 0x21a24d3c61b054a 0x27fe44e8859093a) (w 0xe0450bc4131525 0xdf41e38aa0953b 0x174c2a886370d56 0x154c2ad85590baa))) (q (q (w 0x104c58488d105e6 0x1f843f883030672 0x1fbc3f689ad0fca 0x1fcc3f387ab0fbe) (w 0x16041ac824904b6 0x17a46918ba907b2 0x166c73581f51cd2 0x1242179c3570f86)) (q (w 0x15bc2a6871f0b86 0x1bc1238c41179e 0xbcc1628d0d0676 0xbce0c587c306ae) (w 0xd6c69183271c5d 0x1f0c1798d0f06ba 0x232c7348d2a85e7 0x133a179c2f30f86)))))) (q (q (q (q (q (w 0x167417943d989da 0xbce1ab859506ae 0x34e21abc19d14b5 0xb1c36945598482) (w 0x230a163c4510fba 0x1ac43a6855b863a 0x1e422b7c6a90f6a 0x1cba2e9ce3514aa)) (q (w 0x35142fd45d5835e 0x1b6434e88c111e2 0x282369c50f0dc2 0x1d32050cc370366) (w 0x53461d871f8362 0x62c05081850f57 0x62c2e989850ba6 0x2d3c13b8a968143))) (q (q (w 0x3cc6258ce91902 0x2d6464047c3858a 0x297a3eec2c50a4a 0x1f723f0c2c5126e) (w 0x15bc09287e5829a 0x1f0c00387e115de 0xc2428388db05e6 0x34c40d887b48fcf)) (q (w 0x2843f081150fca 0xc243f380a18ba6 0x4644a947e585e6 0x5543ee47e78586) (w 0x1d323f6c56f0fbb 0x1c3f684ad0fba 0xc2405087c3058e 0x2863f282f30a0e)))) (q (q (q (w 0xb1e12281550681 0x1f7661d8b1b1c89 0x121c4ac8427080d 0x2541e984d909aa) (w 0xb1469783408fcb 0x4940aa8e431046 0xb0c67047ed8f6a 0x39123eec7dd0fda)) (q (w 0xcea3eec7dd0fc2 0x37c23f6c2c302a6 0x1f72465c33d0486 0xc7439047dd85e6) (w 0x10d62aa88c3086a 0x1d7c471831d0da5 0x2fe43ab48d1886a 0x1d6400787650a7a))) (q (q (w 0x14f62aa88c3063a 0x104c5fb83d31085 0x14f43af831d0da6 0x3c179811f1636) (w 0x62404888d08a7b 0x1f7400382f30a7a 0x1e7c18e8d688a7b 0x10d621a875f0e7a)) (q (w 0x17cc369c65902ed 0x23461438413011e 0x1d2c46887e50ead 0x3fc461831d0eba) (w 0x23443f2884291c7 0x10d447188730f3e 0x10d600780ff024a 0x21ce461831d1145))))) (q (q (q (q (w 0x238e44686131111 0x14f421a87e110e6 0x10d63ee80a1000e 0x10d42b782c30675) (w 0x15ba21ac00705e6 0xbcc21a815502a6 0x2043694435800e 0xa1c74187210be6)) (q (w 0x1d743f2453d895a 0x1d2c29e88d11c7a 0x12b428388db023e 0x62229ec15501fe) (w 0x24b41bd456f98c2 0x1adc2f943898712 0x38f4209808f07fa 0x15bc3a584450712))) (q (q (w 0x1234256875d050e 0x141c46d848f06fa 0x1d3429e81550926 0x10d425688db0fce) (w 0x1f7400380a10a0e 0x174c5ea87488143 0x2840c581ab0362 0x76a050c7dd05e6)) (q (w 0x10d619e833b0586 0x377229ecde510fd 0xd4a2f9c0a11636 0x54c35846758cea) (w 0x17cc3eec1550da7 0xc743b240a18142 0x110426d82248be7 0x1d4a112c4d909aa)))) (q (q (q (w 0x62c52485d58baa 0x1f9e70a87908fcb 0xd5416e8d7f08bd 0x282439c5f706a2) (w 0x111c2e640a1966a 0x2860aa80a091a3 0x77449bc1db0681 0x78c0f38334935b)) (q (w 0x28421a41e79bc2 0x1ab430986f895db 0x2bb40a981e695df 0x1daa050c2f30142) (w 0x1f9e3f381ab033e 0x1ed2576c4f509a5 0xb146ee471f8e3e 0x28458d8de69627))) (q (q (w 0x54c0aa86de96b3 0x2fda050cb590142 0x10d436fc073001e 0x2cd421a4b59970e) (w 0x10d436f833c979f 0x2f5620485b88dbf 0x204a5fcc2e30c45 0x184c39f4bfd987e)) (q (w 0x12b44514cad8e86 0x339e5bb8434998b 0x37ec2874ce989b2 0x339e67384d499e3) (w 0x24040e680cb1959 0x9a407f827d050a 0x23ec4c5808f1ba2 0x391411d806500d6)))))))))) (q (q (q (q (q (q (w 0x1b8419e86610c7e 0x331426d85070a16 0x25645fb85971bb2 0xbcc29e84350f92) (w 0xc2427a80070142 0x16646748ce7098e 0x2bba035cb1b0142 0x286035815302aa)) (q (w 0x3be07680ef0b9d 0x1ac179815503cd 0x1ac050852501de 0x6cc0d8872080d7) (w 0x62c3f28a490143 0x1eac0c587130e3e 0x1ac2e9818b130a 0xf3451a406b85e6))) (q (q (w 0x79e0a78ac08367 0x2342389c2450681 0x111c50a471f8bbe 0x188a210c421084a) (w 0x5545fb47ab93fa 0x11141cd47e5801e 0xddc1f1851091a3 0xf440aa84d491f7)) (q (w 0x285615781c8930b 0x292647882871265 0x169a4fdc44f13f5 0xfa43124ac1850e) (w 0xf345174bf7945e 0x33a6081876099cf 0x360a67bc3d30fc9 0x7f41778d0f9156)))) (q (q (q (w 0x34ae71f84249a47 0xd22698c4c7080d 0x69c3904d4582a2 0x2cce08e8b32834f) (w 0x35fe1bb84491505 0x360e0d181ad0e45 0x1d224fcc11713f1 0x2f2c0c441a7834e)) (q (w 0x10e32880429b83 0x217a5f5cbeb125d 0x5343584de18c22 0xecc24441498292) (w 0x37961ef83d48767 0x4746f8c0a90311 0x69e6c181a69c2b 0x1fda6c1ca110fed))) (q (q (w 0x1e44614881d1a96 0xdc019848e9c33 0x38be04187469c3f 0x335c3ad8ad30f31) (w 0x219c0cf881e95a7 0x1e840cc876099af 0x1d4c0c687909c7b 0x65c3a44e3f8ee6)) (q (w 0x207c0d887609c87 0x39a608e8bd89c93 0x22d66b281031169 0x10540428c510a19) (w 0x1d6c0d6873698a3 0x248458240a18142 0x15a456d4921882a 0x39e60cb87209ce3))))) (q (q (q (q (w 0x28fa73dc4370a3d 0x151c2e44a3f9ad6 0x40c6ab45478c0a 0x71427e4d578332) (w 0x390e0c88e429cfb 0x1e62724ce4910cd 0x1f9c40b877b0322 0x205c6b187989d07)) (q (w 0x25140b945d38ba6 0x1e5420987a29ac7 0x27a609089e89d0f 0x175605085d5102d) (w 0x39ea744c2a70b71 0x12cc4954e7b838e 0x383670688129d17 0x3a22746cb8106a9))) (q (q (w 0x68c3b54e898b1a 0x38fe71f8e430e96 0x390e3c38191104d 0x1cb24c0c1fd1301) (w 0x1ca2747c73d03fa 0x31da748c2c10482 0x3a4419d4d719ae2 0x35543a64e91867a)) (q (w 0x3a560818dd09d27 0x3a5e40487a30ec6 0x1a8274cc24503b5 0x1a861ae835b1486) (w 0x2022521c27d1abd 0x37426afc88b03fa 0x6f428f4945928a 0xa444cf4e9b886e)))) (q (q (q (w 0x15cc6434e9d8106 0x3a7e46787608ae7 0x2512706ce0d1079 0x1e8444481fd19d2) (w 0x1664751c0071d43 0x3a7e74f88889d4b 0x3a9e635899918e5 0x3aa658d806f1a19)) (q (w 0xc04514811903b5 0x3aae08287648233 0x2e52756c22f1855 0x16e2757c87f0b16) (w 0x36765238c991b3a 0x1e3a758c6cf08fd 0x1a22687c07b1a1e 0x23c4ca468983fa))) (q (q (w 0x25264a484809d67 0x20ec3fd8c250f29 0x1e7c61288049d6b 0xddc2d94eb790aa) (w 0x165c6b58c990a32 0x35ae48d83fa8b67 0x3ae61fd899102ed 0x215275dc1fd1289)) (q (w 0x3af63cb87fd1a96 0x2d5a6becd7d0e69 0x156275fc359065a 0x325c75f832d12ca) (w 0x20c0bb455986b2 0x3b062ec8a689d7f 0x1aaa761c6611d7d 0x143a253c4a70956)))))) (q (q (q (w 0x15e41e544ab9232 0x1044206855f0b4e 0x41c183fd07fe 0x1ad437a866d0406) (w 0x9a412686370c5e 0xb5c4d586791236 0x22cc4cf865d0436 0x23c0828dd31ace)) (q (w 0xc6431b4001850e 0x9361f1837a8407 0x1e606480790399 0x1bec28683dd0b55) (w 0x2c521c1c4190dae 0x73406243cb8242 0x10462568764881b 0x1834304856716d1))) (q (q (w 0x19b620e80bc8abf 0xd5235ac1551195 0x95c75646f59b36 0x24666d881769167) (w 0x6c43b24b158102 0x6000889a96d3 0xb5c18c82531b01 0x1a7431f835506a6)) (w 0x9c10d8bde84a7 0x9ac13480d900be 0x198431f817702ea 0x5f85ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1483635283841909197551379741575901480321641568110853218329),(3,1425454),(6,1026919682631073927),(8,1026919682631073931),(9,106115153797167),(10,657604719695413264),(14,1188999232510689289),(16,8296332496021207130562548075782162),(20,846849518089030855946956030024),(32,133603012305074),(33,4694442991860514126867617576783566700420407306),(34,693282995252667918627511648273),(38,62870636635062723996123271),(40,954875282531164297),(46,103375628089503363965288518),(47,589385676195802809921743210661550512922638),(49,66498447125093785481150608),(53,9150620989088540336225),(56,9335174022963675136160),(60,37222603098597378193702463875729965192),(61,117659958239255),(68,136126074233601554334350604022784301588486),(79,133600998670470),(80,123154966519841),(87,927837191354318991),(88,117659959279767),(110,465561775529117575319551556915063255744546),(111,34456821063449881121734662),(119,133605830647955),(121,1859759),(125,7121258451406152687760),(126,6641548528797816602764),(140,64986515114354248252702858),(147,968389380350853254),(149,16376553619),(155,123615100178952994481725446),(156,19948530528354027813552134),(161,1008892638596743264),(164,1080951332146298992),(165,113260436381843),(184,2089306092920087586909012038434833),(199,1008893188419747873),(211,85771571175457),(217,9187505493132019622091),(234,11806208971389213605905),(235,194621209395299),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,113810125013131),(250,1982691),(253,2089335797133173826439968242941962),(255,767614103938161574013628104726),(256,10847144907794660253702),(257,1012665177679264893948108488729),(265,1035929631336022183),(266,16913268832),(271,139104530219189),(274,61056435924611024069853206),(278,623997044361407791257462661287),(291,95669055742090),(294,1067478470241116360),(296,29319845686869884500394006),(297,4828259715543542787479122960686501842062147609),(304,130302598029450),(311,869295345544585383),(326,26296202859679909463449626),(333,788223404620783751),(345,66498557859614067449282694),(348,1378164161628233746),(350,1135030264353185839),(355,11946811531),(357,1089971177462849682),(364,1950157048700657686),(368,116560246251666),(377,16644579511),(388,2064626),(397,67132504457827065467285634022837059613),(399,113263389532315),(418,123617277192009961460531234),(420,10738720922),(423,7627097171416228316220263823319101),(427,12987016787981636984849),(438,11409793163),(439,14794739153262386675778),(444,139104932995265),(449,15200626076826045120544),(450,12027736546106405347334),(451,12027736550504451858438),(452,76472970774313388866068634),(460,119310837670039),(461,8486475169637500305608),(473,972895731106586825),(474,16242180192),(485,972895730905047175),(492,139103322128586),(496,1026942225639629000),(504,1080969473349263407),(507,133606099534007),(513,7933032281490435760271),(518,4543735173391625697801987450568840),(520,1089937637928345689),(528,73450656270314461604733078),(529,1026937277300465809),(530,1026944424327389391),(532,1085491220020134095),(538,100615649837190),(545,1522279351851835410),(553,16309256339),(559,931043344219167655751412285492),(564,8929188015255713890442),(571,16913006656),(595,123314123386405014953541657),(597,1445708812606111776),(600,1121521666105204940),(606,9187577550176570228920),(607,136354476007638),(609,7121262966551994310710),(619,139104865337501),(622,123315045737123898500644930),(627,307039356319737415769300418588),(636,1013427024885424268),(638,9187505493131415257245),(648,1089992070465749194),(657,1117010361103884343),(658,1884387),(659,136355885244595),(660,526949196901974034),(664,124806650757288),(665,133606300901530),(670,1982693),(675,75264635376620353927921863),(684,76473745659151227567866031),(685,299615645461891771488432029721),(686,13282160193960348811304),(687,75264524628593670587252920),(694,1080992019110232232),(695,87421510402187),(696,72544072590572630381633702),(697,111225640025577310462435376),(708,1974499),(712,138554573168812),(713,131957301805228),(729,1121528813467697368),(730,8929151952371149299727),(735,222109200965650),(736,8929021365024385925136),(745,123158188507169),(746,123158188392481),(747,13724936101522781667380),(755,8486331036855090684078),(756,1139547061408858292),(757,1117027414004367540),(758,1135041810500346035),(759,1135043461982617780),(761,1089937637928083513),(769,86871888371745),(773,1121530463204868153),(775,16913416216),(779,37783396393906147640672288),(781,86871888756769),(788,932332544577454225),(789,14499438098204019736582),(790,14206428078128464511811598),(791,14315123789751604543522),(792,282280554021248159845097685010),(793,122406174417886809864421391),(794,14765605021),(795,15089887040847405711394),(796,3449143),(797,1445717610041507888),(798,3514655),(799,3547439),(801,2203913),(802,3350793),(803,11843201539279130247199),(804,3350797),(805,3514641),(806,3547409),(808,3449113),(809,3514649),(810,3547417),(811,51683312953622706023219214),(812,3383583),(815,9187573042176412975271),(816,3547423),(817,14499591230488700059682),(818,14794739135668052885538),(819,14499591248083033849922),(820,3187015),(821,788217906391629963),(822,673473537104535523494402834440),(824,136354476007629),(825,3350823),(826,19647258394225192691089440),(828,3481903),(830,34155991687194967395319822),(831,3186995),(834,3055923),(835,2892087),(836,31131869222130632009891854),(839,3547447),(840,3350841),(841,711649014735487006),(846,3547457),(847,3219829),(848,74962256122557184735445136),(849,9150593985088197378198),(850,3318087),(851,14942313105852063088706),(852,1035908187906162790),(853,15052993570294320398402),(854,1089951383434608754),(856,1080944184179867760),(858,125356607864971),(859,3383631),(861,24181431311140196295327758),(862,3514703),(865,3187027),(868,111612108570795),(869,3449175),(871,3514711),(873,1080949131982192752),(874,702641815480746012),(878,279807093454708262015361998880),(879,1089988769850015878),(883,3383655),(884,8486430102296889712670),(885,3481959),(890,626431815611835206380871352352),(891,8892357587952868188320),(892,80273610948714),(894,16980344949),(895,24181431293125797785845777),(898,3579060201952221806617),(899,14757953769650516557876),(902,20106601897586841678289148997976522786),(904,2454456314850465775970684909076505),(905,97868280184971),(909,16926990841650492131713038),(910,824256598411174023),(911,1139544310817661106),(915,2920874979824687686025321394798608),(916,1026919683100868776),(917,9335174030106943537182),(925,810742502202146832),(934,80273610948632),(935,139104463011997),(950,2515308503280075497716417898545186),(951,1089994819244777677),(958,810742502202245148),(965,963870385950048399),(981,9335142493367498858642),(982,1094493471136932041),(984,819735405792378934),(986,864771402066083904),(988,113260100632654),(990,963869287847886934),(992,1008886590141939808),(993,1135043461848162479),(994,11946803372),(996,1728659),(998,108202661326189092844003375),(1000,1950089428668399638),(1002,133605831188693),(1004,1135006073687965820),(1006,131951798304880),(1008,8966153548354129412230),(1010,133055269912715),(1011,864778000343506977),(1012,9187505493132019638479),(1013,1121523315305357481),(1014,1499283),(1073,1008905284121591904),(1081,4192975679358904340354670985729690661581766688),(1085,1080962878159519856),(1105,1982488),(1107,8264925050529462878257),(1108,864786793550454801),(1109,86867257516055),(1110,12322934001327489499206),(1111,125359158403281),(1112,11142049619144025038865),(1113,8929057396574412693618),(1114,19647258425742143007178777),(1115,139103322112160),(1116,9150621011627119288416),(1117,3088695),(1118,1292568830941724704),(1119,1458203),(1120,3449209),(1121,299615645461891771489036132384),(1122,1117015867454554321),(1123,1292599621294161976),(1124,3383599),(1125,1026921331629965451),(1126,36574286124867380446691360),(1127,299615645461932312132019552281),(1128,8486475169637701632200),(1129,12986944725439260139551),(1130,13872496542763753201752),(1131,2892063),(1132,279803768576604364068803043350),(1133,136354475982937),(1134,1400672816600907808),(1135,36573843430029008950460454),(1136,36574286196931022469922886),(1137,16242229350),(1138,1026940026280878283),(1139,13872496542763283316801),(1140,12618036865563303231567),(1141,111526358554691710335696904),(1142,11142297321521979711530),(1143,136354474958935),(1144,11806425149669892284448),(1145,1292595222710714416),(1146,1008911880251637793),(1147,133602676392070),(1148,1013406134097330321),(1149,1090001416717254861),(1150,11437526296992653131814),(1151,1135043461982617785),(1152,118211527385238),(1153,14508844018487257410519054),(1154,14206428078128464511844366),(1155,1364688545775869966),(1156,10551974489564368805902),(1157,139104596893867),(1158,995401079087431744),(1159,1026944424863858842),(1160,1139547611231568050),(1161,932341340871843994),(1162,963850593868234838),(1163,3514721),(1164,14508844018487257410486286),(1165,3481935),(1166,100617327558790),(1167,255041945181199821217651351566),(1168,29319845682366284873023505),(1169,138548264124550),(1170,2028448957264014187371642338213922),(1171,1026944424931369167),(1172,9335079445721628926112),(1173,1139536065151606984),(1174,139102114128026),(1175,133605160050886),(1176,1139536065151107226),(1177,1445681871819423758),(1178,105558351282222),(1179,801725405866311814),(1180,3383607),(1181,299616552525258912430752473110),(1182,1445722008624758840),(1183,240186664156269352916145717279),(1184,19647073926779507122053142),(1185,1544765462205054998),(1186,195611453197918226425913270294),(1187,16980418780),(1188,1292580927314640918),(1189,26599578080260235488083990),(1190,3383639),(1191,3088727),(1192,2547999),(1193,8486326530506415587462),(1194,106114617548960),(1195,9150548936445525671993),(1196,139103523545288),(1197,9150593984536427307062),(1198,1544788004408262688),(1199,9150593972441799458873),(1200,14315123807345938333762),(1201,927839939864977546),(1202,2072805),(1203,1139547611231617208),(1204,1392779),(1205,106115221569709),(1206,16309330098),(1207,1589797059895279630),(1208,29319845722916825407553568),(1209,10671538318),(1210,7084265876919165763648),(1211,824241204979908742),(1212,788217356300238987),(1213,96217938968715),(1214,132504104665263),(1215,1139547611231699122),(1216,255035295351214087569393582094),(1217,118208238706835),(1218,14765629579),(1219,29319698112943136232964110),(1220,29319698112943135964528654),(1221,16241639454),(1222,9335174030110500782264),(1223,1139547611231748312),(1224,2744607),(1225,2941271),(1226,26599578080260235488075790),(1227,9150598488137800417440),(1228,139104597442737),(1229,1135007723425087518),(1230,1134992875118403645),(1231,19647110820264355939139598),(1232,783706608773414958),(1233,9298276039463033012434),(1234,14508844000472858901004302),(1235,58337312421501896743944225),(1236,16711983288),(1237,3481969),(1238,84672194363526),(1239,136351858475181),(1240,11806208971939372072977),(1241,1008894837821497488),(1242,115462546604170),(1243,118209245438111),(1244,1026938926702100680),(1245,1392691),(1246,417835),(1247,9335174029561080512725),(1248,12416622746),(1249,1008923970047057953),(1250,7896039728446677811286),(1251,2028404384168011861222355525255174),(1252,2170465435547780508135207559380998),(1253,13872496542762679066649),(1254,963817603619823671),(1255,1914056233065988134),(1256,4464580488031405129753),(1257,9298167940976341516444),(1258,136343804387383),(1259,14765670559),(1260,9664700432),(1261,711635265403674654),(1262,13872496542762075086873),(1263,13208332681418425950255),(1264,11843354666614263267366),(1265,11806461178466844147744),(1266,13873054991865252077593),(1267,13872496541113814548536),(1268,972895730502393991),(1269,8855450584058294812829),(1270,7084261359569871495198),(1271,1139536064144818376),(1272,16980533461),(1273,188030850195478),(1274,1445686270402904086),(1275,19647258430258388293386262),(1276,1094493471136538771),(1277,14765711507),(1278,1103514963975757970),(1279,9150666047630171045977),(1280,11946770591),(1281,1080977169931051089),(1282,1693488158186602552),(1283,1008859098928046103),(1284,1013416029702013078),(1285,9298280542513306992820),(1286,1080959577744744497),(1287,106114617442449),(1288,136352327213111),(1289,932336942758183047),(1290,72844864978735765826814108),(1291,279803768576640410460558196758),(1292,8117508750867732578449),(1293,1013428127551529110),(1294,133605092835482),(1295,13577366650333239574576),(1296,3449191),(1297,1026944424931434711),(1298,118211594215559),(1299,8412710711340798935190),(1300,968374537145409671),(1301,134704738697353),(1302,133605831123122),(1303,1026944424662982860),(1304,968389382498336903),(1305,564568668109027016408521334934),(1306,1121521666642092236),(1307,136352328261805),(1308,125359426871496),(1309,13872496542762007986201),(1310,15369437304),(1311,9187577558973267247304),(1312,1693488158186733624),(1313,1360184405720948774),(1314,1116998822675251360),(1315,1085492869623087313),(1316,34154552733070276633559054),(1317,1117016417008984224),(1318,136905573081145),(1319,8412728728488221696160),(1320,133602945089690),(1321,123709823721632),(1322,86867928686625),(1323,1013397337668722827),(1324,963886330949066886),(1325,12987016787981636993041),(1326,36574286156395326617550880),(1327,133602945056918),(1328,133605160050838),(1329,23879015370781403396653070),(1330,133605831123098),(1331,12986944727638752886809),(1332,16980541665),(1333,136905573990569),(1334,118211594494102),(1335,6715398548333900587023),(1336,76171514204247570341306537),(1337,26599578134303431016529942),(1338,18112759891526742782501742838389424141),(1339,133055269994707),(1340,36574175493945280184918033),(1341,14094540954),(1342,10551929440923711389721),(1343,133605831098551),(1344,1013430876196315281),(1345,120960373604556),(1346,16926990841650492131688462),(1347,11806479192865420607517),(1348,130305953980587),(1349,36574286084320138514333728),(1350,15680241428789941633041),(1351,1458335),(1352,34155733486843123370377286),(1353,29319698144468883111936022),(1354,136902151168176),(1355,16443154602),(1356,1292586425275514912),(1357,4464548965583463874585),(1358,279805582297415733729370046486),(1359,1589814654229102662),(1360,29319698112943136233275424),(1361,1040450275608289415),(1362,1292563883072307222),(1363,16926990841650492131721238),(1364,1121529913046376658),(1365,1544752266454679566),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,26599578080272879938953242),(1370,3579060207452397232153),(1371,12987052816778924392473),(1372,1035925232752582790),(1373,16912613392),(1374,116009685147786),(1375,106114684543133),(1376,13577312604388730609711),(1377,5111783787408652625986082192081064),(1378,819742003734659211),(1379,8929215041255417430220),(1380,1589788262728417302),(1381,118761685926023),(1382,968361341394993287),(1383,139104597450925),(1384,66527567487031),(1385,123155906691105),(1386,1950088878576943126),(1387,136904768421977),(1388,139104530170069),(1389,1121523865061089449),(1390,13577312604388260962352),(1391,1121520017039089872),(1392,8486331036855090659496),(1393,123708816728209),(1394,10551929453568162258970),(1395,130307229155533),(1396,13208413754460270772294),(1397,1458333),(1398,139102315061402),(1399,133050705985670),(1400,1121530463808970968),(1401,139104932823253),(1402,1508759207657734176),(1403,29319845686895725909377038),(1404,14094516363),(1405,16980287642),(1406,11437373169657520209951),(1407,11946680477),(1408,100949475365906288218857546),(1409,95669055742095),(1410,10551893412126692425745),(1411,96718234826095207838384153),(1412,34156139369260888915304480),(1413,34155069322960886986653713),(1414,34155069322960336895287313),(1415,1067478468093370536),(1416,1072082975572320985181528924174),(1417,131953677721712),(1418,14508844018487257410486289),(1419,139104932823221),(1420,12987052816778589241376),(1421,16308953242),(1422,1121529912979284173),(1423,26599578134303431016529945),(1424,1139542660073562272),(1425,12953452601),(1426,12618009843415447429145),(1427,36573216146123571549315086),(1428,13873091075089707499576),(1429,15201256648396795215928),(1430,12655605966224877092920),(1431,2271889873848535090615370251567138),(1432,15532703509395867631641),(1433,968361891486376071),(1434,11745312907),(1435,4612122915974116933661),(1436,4219246330294658328979492876402824),(1437,14765670427),(1438,14765670475),(1439,14764630091),(1440,34155991687204313848217632),(1441,67705712670180088998838368),(1442,1261619),(1443,1396146674501640214),(1444,118211594018951),(1445,827042477460455760500823244872),(1446,8855504605810728960144),(1447,133603012305062),(1448,11806353092076122865689),(1449,113263389532314),(1450,132504104468625),(1451,133053122248874),(1452,8929188002611665780870),(1453,1121523315305275561),(1454,139104395952333),(1455,1139544311555875029),(1456,1139544311555596466),(1457,133057014005867),(1458,297137347494716228791800496162),(1459,131957301805227),(1460,1089933788496535585),(1461,1116992769119412278),(1462,139102986543307),(1463,1139544311153189018),(1464,8966135533403448066102),(1465,1950076232918056982),(1466,1950141653927059482),(1467,13624361099),(1468,14765670539),(1469,10551785325185745502233),(1470,15906521293),(1471,9335174031210213744855),(1472,136351656190009),(1473,118211594469399),(1474,123159866687693),(1475,1392799),(1476,1026935627563204762),(1477,134156727763125),(1478,136905506832565),(1479,87971601817742),(1480,75264487577461392254812304),(1481,16980541549),(1482,9335174022963339559112),(1483,1089992070465708237),(1484,1121530462131069129),(1485,9335169523761758757043),(1486,1067478470241165512),(1487,123616834470152191827386402),(1488,10551929453568162258958),(1489,106115221397649),(1490,136902151168160),(1491,134156727894231),(1492,9335169527061635563692),(1493,1026944424931295389),(1494,14094516383),(1495,1013430876330533009),(1496,1392797),(1497,133605831155925),(1498,85771571437601),(1499,14765605011),(1500,123705729720462),(1501,74961702841851407526166688),(1502,16308936874),(1503,106114483224721),(1504,16308715667),(1505,15532703509397612847192),(1506,136905506963637),(1507,869295894964723857),(1508,1392787),(1509,117659959222411),(1510,9187577558973266985127),(1511,100617059254406),(1512,1139536064144801946),(1513,1103514961828012178),(1514,1085497268139065425),(1515,67707778714526292569571424),(1516,98416425255046),(1517,133605831139506),(1518,133605831139509),(1520,968391031765778567),(1521,968361891486474387),(1522,1697887849535651862),(1523,968361341193633816),(1524,87971601719435),(1525,73450766964290252902662348),(1526,132504104665261),(1527,128107534688406),(1528,139102986543258),(1529,5132048862526765507744630599442567),(1530,139101778206877),(1531,76472970819353783857504465),(1532,139102986346675),(1533,13873054991866326212696),(1534,8486466157489234174016),(1535,125356406571176),(1536,1089992620221554834),(1537,8486511180284925698087),(1538,68917073748281311054004381),(1539,139102986543277),(1540,76473745596118427319787680),(1541,1049465171377447046),(1542,1035947225669755014),(1543,34155069304946488477171729),(1544,927828394320977935),(1545,206716307021912),(1546,13577312602188029493265),(1547,255042247670909137507758366745),(1548,12617969311018801094687),(1549,255035295166715121084143968278),(1550,279805581116675472230868787222),(1551,100949106403997718168330257),(1552,12987070831177165439005),(1553,160949132097932079029763121166),(1554,26296202859679909463449614),(1555,12322934001327489499150),(1556,7600923336362504347663),(1557,1089970077414260850),(1558,8412584591307564245127),(1559,68915892971992665942253714),(1560,120960373588143),(1561,810742502202261534),(1562,76171477315281164491440278),(1563,7084337941660231131200),(1564,815247750492995727),(1565,864778550032515136),(1566,1654931),(1567,8486466149785069477952),(1568,139104596877450),(1569,139102516502666),(1570,1139547059328016539),(1571,9150512881256066572303),(1572,12416622762),(1573,134156727500975),(1574,299615645461932298936269348881),(1575,36574175471427282584936465),(1576,29319845682389375690997777),(1577,1013422626838913172),(1578,1117027410178916520),(1579,9187505475537685807239),(1580,133605092352135),(1581,1089972826864304274),(1582,510085402036187522577743298694),(1583,1135043453861437527),(1584,10335936651),(1585,16913186902),(1586,139104933011692),(1587,7600878270131204579382),(1588,1859791),(1589,139104597442732),(1590,1139542659536691372),(1591,1932097572630626336),(1592,1121502421430018193),(1593,1116998822675218605),(1594,9298167906338033598497),(1595,7969961829223346978962),(1596,6457072074813548388382),(1597,6494042137350181625991),(1598,1026944424327389329),(1599,16912728094),(1600,9298276039463032750258),(1601,711635268088307742),(1602,12987016787981905813536),(1603,13577348635934797389872),(1604,111225640025577860217970735),(1605,139104060473544),(1606,139104932954293),(1607,101716973699244),(1608,1085492868750647441),(1609,111225640025575111036100625),(1610,14765670557),(1611,136902151110825),(1612,8892357587952868196564),(1613,16979435613),(1614,497712046973484638866670493838),(1615,1121502422369714342),(1616,1121523865061171383),(1617,963883576465236046),(1618,1013425378637856907),(1619,8597218685024632193230),(1620,123159664476249),(1621,1089994262777110615),(1622,16241524752),(1623,106115221545133),(1624,9187347845151808798750),(1625,1139543762806513837),(1626,9335061429120404799632),(1627,12147966099),(1628,96217603432582),(1629,14094123101),(1630,1026944420837302426),(1631,8412728725739174199456),(1632,12987016787981637378080),(1633,9298086833846011830353),(1634,133049027928153),(1635,108202698242195238399959087),(1636,9298194954321929101383),(1637,824246703410618515),(1638,7084252339176946802713),(1639,9297870667660967288857),(1640,8855450582408893153424),(1641,106115221414045),(1642,8265069165717538734161),(1643,1008911876761067551),(1644,76171514204269011489185942),(1645,9150675058121249792105),(1646,9150688575523980214422),(1647,819742004003135622),(1648,11946614931),(1649,97318457401482),(1650,16980476129),(1651,8412728726839155613899),(1652,58277807513623),(1653,139104395952301),(1654,133605428486346),(1655,711635267551420446),(1656,2170458014557669965520083685212174),(1657,1040455772025438313),(1658,8966153548904489427118),(1659,133055269953675),(1660,1026921332368310440),(1661,1026919682631073959),(1662,8412526040113757872262),(1663,8929151952371149840465),(1664,136902151102633),(1665,1117010367546597430),(1666,13872496542763753201720),(1667,133605160050823),(1668,15680295474736128458800),(1669,8412584592956965920913),(1670,16308953258),(1671,117659959279639),(1672,133603012305031),(1673,8412544060559849603207),(1674,75263934283211826116313222),(1675,1094498966681591986),(1676,139104328556725),(1677,299616552525231908976138125329),(1678,131957301854380),(1679,101167351849095),(1680,136903225057464),(1681,767587508603611621298312503343),(1682,8855148803289835233310),(1683,8523422683936205406358),(1684,95669055742099),(1685,9335147001365910921423),(1686,130307631440010),(1687,133605092581515),(1688,8154411254464099434638),(1689,98967590600728),(1690,98967590600810),(1691,11745468563),(1692,1026919682631098536),(1693,117655865213017),(1694,927840490828922958),(1695,8486430115490425069607),(1696,106394401359084189374939168),(1697,1139547611231748280),(1698,1310879),(1699,31133418915283601272815641),(1700,1035894441594265655),(1701,255032272593907155633241767950),(1702,9150620988537844391975),(1703,1094500068206264470),(1704,133606300901577),(1705,133605092892873),(1706,87421711687819),(1707,279803768724178321057532600345),(1708,12322780866295170981919),(1709,11437373169657520111647),(1710,106114684543121),(1711,8855473083357954695207),(1712,720663361889624199),(1713,16926990787607296603275286),(1714,11806208974138932191257),(1716,2398328957001978265617),(1717,1914073827399778318),(1718,133602945114251),(1719,279794095952431733781381193750),(1720,7969961829223347151006),(1721,124806113878154),(1722,8744693534779314937998),(1723,10551749296938616569873),(1724,1013416029702013070),(1725,75264598406561664443842646),(1726,7895918111459421577231),(1727,133605428469966),(1729,1116998272918487097),(1730,963856642323038294),(1731,963857187447775265),(1732,788217906391629969),(1733,10551893420373096783898),(1734,1237139),(1735,12953313437),(1736,1013428677307007121),(1737,963875879145185297),(1738,963817603619627037),(1739,1121529912375124149),(1740,963849491604750369),(1742,5132066196709777684611588211507376),(1743,1080950782457413665),(1744,139104933011676),(1745,9335174027911947329752),(1746,299615645461932311582263738393),(1747,15975236169797300600849),(1748,7896075755043464855568),(1749,963875885588070457),(1750,9335079445721628868768),(1751,1089998668676251814),(1753,139102986584269),(1754,139104060121269),(1755,76473487377727443424665746),(1756,8301998692010912563216),(1757,9187505493132220924064),(1758,8301998692009973039132),(1759,11745337483),(1760,7896026206101379858571),(1761,106115221528730),(1762,871584749912597875665628561425),(1763,599231896087867831312828760224),(1764,138550679789622),(1765,1135041811104325811),(1766,26296534923593984359268377),(1767,450657930079738895810215215118),(1768,10551893420373096783894),(1769,86441406191725022686732313),(1770,8892357563211104788625),(1771,35365286378642323902906374),(1772,16242032718),(1773,9150404794861318774800),(1774,16242311280),(1775,111225344855148633803726895),(1776,138552827273302),(1777,7600923328665922953231),(1778,114912791191690),(1779,16644980856),(1780,792357796324418850233786949664),(1781,279803768724178326555694850080),(1782,123314123386407213708361757),(1783,1585388571379499040),(1784,932332544376094855),(1785,2914887322415409610766),(1786,34456821103982277768069126),(1787,62870046285209169762017416),(1788,76171514087164425457295539),(1789,106691651544554202632413198),(1790,8523220015904585826442),(1791,1022417731935420554),(1792,16913399920),(1793,16308936858),(1794,9150512902143969075257),(1795,824246703410520199),(1796,16980476061),(1797,1859751),(1798,8265069192108703334433),(1799,594245071879327059109264850984),(1800,1396209346664513558),(1801,9187573050425635963059),(1802,968387730009702535),(1803,1026919682966642856),(1804,38219483530618670629929661365341126678),(1805,14362239062),(1806,16242098262),(1807,118761685377159),(1808,911200037070355696843114283038),(1809,139104597442741),(1810,1026919682765324456),(1811,8782877617357913024862267493269518),(1812,8412710711340395880598),(1813,8855364976073895190575),(1814,61357154665405053803905041),(1815,9297807599670978142223),(1816,1139544312495120556),(1817,9335174031759701098680),(1818,105559626096671),(1819,6641625096034969722911),(1820,9298276039463033053394),(1821,8855473044873370263623),(1822,86868532928545),(1823,105563720744993),(1824,14832722090),(1825,9298023790048297885727),(1826,16241918016),(1827,1035945570160394329),(1828,123158188081185),(1829,10551749296938616537105),(1830,1135024762163830873),(1831,1024024),(1832,11409809565),(1833,106113543676046),(1834,1089956879381307423),(1835,6789212565475876470904),(1836,46849454592792328503812118),(1837,1035937327380496551),(1838,12322861933837510909966),(1839,9298167937122211668057),(1840,2064408),(1841,8264843959342521901081),(1842,1094475325906215047),(1843,76473561128672192196346006),(1844,968372336846889098),(1845,12282405038),(1846,9334921797192467710102),(1847,131956832059439),(1848,1121528812863414441),(1849,123708011438230),(1850,8486371569801828384942),(1851,1103502869280702668),(1852,648554082684100624),(1853,1013428676904624273),(1854,9187505493131415527581),(1855,8855473062466562695215),(1856,824252750724522122),(1857,1008911880251736097),(1858,1094498418939207840),(1859,8855364983771751915550),(1860,9335137996364538454189),(1861,9335079445721964552407),(1862,11807033199941621514272),(1863,8486322008206566809616),(1864,1094500065522024602),(1865,5866771760855215292440),(1866,86441110935733452277014553),(1867,708174244735740868142135894048),(1868,96218744242310),(1869,1013428676904345745),(1870,279798327561762279809043578897),(1871,569488992246759864536675057696),(1872,569500174552215263093002199072),(1873,569505012174076715109884289056),(1874,596756617999829685966110908448),(1875,9335169528161147297974),(1876,16308953227),(1877,1089933787825168407),(1879,626472924439983059257595068530),(1880,1932092624492609558),(1881,217903743965704388027491803161),(1882,4340945741489597362302450498011150),(1883,4665484102188652763256395961466894),(1884,24181431311140196295294990),(1885,255039526444008785631066185750),(1886,38219645765129442846264554911344803854),(1887,10551893412126692392977),(1888,139104933011681),(1889,15975236169797300568081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546779,get4 s2546779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33210dc5f31141 0x5342b7407980f2 0x4fc0da81828adf 0xd5402f83528be7) (w 0x34c0b9405f8d3a 0x1ab2069c101025e 0x2e3c080c0970122 0x1d940d787430316)) (q (w 0x58405f8d5c86a7 0xd4c07280e7030a 0x62c3b281af0e86 0x1d92072cb691046) (w 0x3960728785034a 0x3943d281990ec9 0x4ec080818681cb 0x1e943a187850306))) (q (q (w 0x1d940cc81af034a 0x2eaa072c18b01ca 0x31a080c51b1cf6 0x5aa09dc51302be) (w 0x4ea061c51d0186 0xd7209dcbab0782 0x147463e84730186 0x62c072886b0202)) (q (w 0x21ac080813b10fe 0x30e43f818b01ca 0x21ac0c58a190a39 0x21ac06184ef01ca) (w 0x13bc28e40c381ca 0x406072886b0316 0x40463e80c109f1 0x394435887f0186)))) (q (q (q (w 0x119c64a40c18316 0xfac0a081668187 0x21ac0c58a2f0277 0x1d940ca87a501ca) (w 0x1d0c43f8101115e 0x5040b2415f8182 0x1e940c584c108e6 0x21fc4578765032a)) (q (w 0x3043a181010776 0x4ec51a415f82be 0x1e94072886b0316 0x4044578765032a) (w 0x57c060874310fe 0x394277886a8183 0x21ac0c580c10a36 0x35143d240c181ca))) (q (q (w 0x3060c580c11caa 0x2eaa080c0951bed 0x1e1209dc51b1d36 0x208c3b281a309de) (w 0x57e072886b0182 0x57c28e80c318f9 0x1e943a187850276 0x1d940cb81ad0346)) (q (w 0x39443580c11046 0x12aa060c87f0316 0x1bf451d40c38826 0x39618e865b1182) (w 0x4ee43f8b6d145d 0x57e32d88c11651 0x1940b4847305c1 0x514007833d0676))))) (q (q (q (q (w 0x104c28c886a82d3 0x1604313416b8812 0x119c235816b0b56 0x304047805f0e06) (w 0x21f441a87cf050e 0xd4e209898885c3 0xeee2eb86850571 0x11be238846f0c45)) (q (w 0x12ae32d86391ab5 0x1d92289c2891161 0x33e419c46278206 0x54c21a468590fe) (w 0x1c143b244358d5a 0x128c3a948b18702 0x28660a884d49313 0x29fa38ec71d12a5))) (q (q (w 0x39c1a04b2981e6 0xcdc2344b698586 0x3ac4da4bdf8586 0x7626c0c1531acf) (w 0xbfc17e820d0586 0x36c64a78a3a9b37 0xbf26fbc4c115cd 0x132c2034e558656)) (q (w 0x1ed228bc5170997 0x1e9a756c11d022e 0x31245ab4ec58e56 0x3b1e68781729893) (w 0x91c764c0730fc9 0x3b267648c409d97 0x3b363a981070fed 0x2b1a5c0cb811b05)))) (q (q (q (w 0x13ec5ae4d8389da 0x6f463e851c9d9f 0x3b4e2ce80069da3 0x36b60de8e9b1b59) (w 0xfec07f8ec30d7d 0x28ce04183c51466 0x2bc4653cca70c09 0x3b0e2c58a8295e3)) (q (w 0x13645c380731369 0x27a40ee4ed582a2 0x316c19d8e711196 0x263c30687c914ee) (w 0x251c5798a4698b7 0x16e2579c4ed0a32 0x2cfc1ff4da39b46 0x1974365891b0902))) (q (q (w 0x3b5e5d081110cb6 0x2f441e2813314c5 0x28440b4a63899e 0x17fc5704ed9976a) (w 0x40c0cb89408bff 0x22d60cb88b49db7 0x204a76ec6111089 0x41423e4e059c0a)) (q (w 0xa442d54edf8946 0x3b8e0cb8a7c9dc3 0x3512772c1a10eb1 0x51c4e04ee78316) (w 0x3b9c3cb818d0ef2 0x3ba60c5835b0eb2 0x3ba43de82ab06b9 0x2052774c18b177e)))))) (q (q (q (q (q (w 0x24526cacee91b2a 0x295c2f980971b1a 0x361c6ca87791772 0x361a2f9cee9102a) (w 0x3ba440a85f3027e 0x20544e18d950ef2 0x366442745f39dd2 0x35845dc49c38be6)) (q (w 0x2e941794a57827e 0x65452b87969773 0x6843bc818b1386 0x270e2f987350eb2) (w 0x1e5a52bc18b1771 0x6840ca87791ca2 0x214c19687591c2e 0xd6c11785f30e6a))) (q (q (w 0x29126c3c18b06ba 0x361e6c3818b14ae 0x1e5c0c180fb0251 0x1d643bc81951b0a) (w 0x1cd40c58d871dca 0x364c52b89c30be6 0x33207dc5f30e6a 0x319442f45f398fa)) (q (w 0xd524e1c5810b06 0x154c18189c30c76 0x18ee07d86050c12 0x270e1238b031b81) (w 0x176427d8a350c75 0x18ee42c88531b42 0xd54469830315ad 0x1c0c380869d122e)))) (q (q (q (w 0x295e6c5879691a7 0x378256bc59b1075 0x17740f785a318d6 0x176463545dd90ae) (w 0x215c308885f1607 0x2dea6c2c1e90b46 0x1ff43cb8d0f154a 0x1de40a88aa58eb2)) (q (w 0xc0c0ae8133056a 0xd641ae833d0672 0x17646d089991216 0x168c42b861110be) (w 0x361e2ee8d850f7a 0x18ec19885d90979 0x215c308885f1b42 0x1f8c6c38815050e))) (q (q (w 0x16742ee8d850b46 0x91c13e8c728bbb 0x19e411d806f04d2 0xad432e83390676) (w 0x343c189871b02ee 0x21743fe80fb0eb2 0x144a31dc7970fc6 0x361e2d58d858aee)) (q (w 0x166c41d808f0c75 0x346a6c5c7e30f2e 0x236c75387350ba2 0x6fc0dd8523109e) (w 0x1ff407d859d1b16 0x168c63185dd10ba 0x26641178c549a37 0x346c62ac35d06b6))))) (q (q (q (q (w 0x346e2d18c630bba 0xa1c4cf808f15ad 0x3ec687859d0fc6 0x177468d8957102a) (w 0x105c6dc4ad78f2e 0x15fc61383fb109e 0x2d146b74d8b84d2 0x362c03f818901fe)) (q (w 0x54441d83490eb2 0x1a5446486b70b36 0x16743f1828711e2 0x346c40a895715ae) (w 0x17743fe80fb10ae 0x17761438eda8693 0x1d644a080ff12e5 0xa1c03f8ad781f6))) (q (q (w 0x2d163f187fd03fa 0x7fe31f868f03fd 0x13942c0862510bd 0x1c0c28685ab09b6) (w 0xa2420e81ff0dc2 0x1de407f81bb0e6a 0x5447298189030a 0x7f45a2881501f6)) (q (w 0x7fe03f87e30ffa 0x2054272c5dd0eb1 0x7fc3cb87fd03fa 0x18446bd4b458fc6) (w 0xadc42d88570a4a 0x196c31c82f1056a 0xade084813516f6 0x215c34589c9139d)))) (q (q (q (w 0x20ac42882b905e2 0x1a0c0f082811c36 0xc3c42e82b70c66 0x1eec4288313060a) (w 0x2340fe85391056 0xd6c3ac81c10ef2 0xd64521833c8503 0xbbc099868b0cf2)) (q (w 0x2d1468782811ac6 0x3ec0ff87971afa 0x7fe3f187fd03fa 0x35e2140c1c706b5) (w 0x1f8c1408d7d02a2 0x25043ac428180fe 0x2b5c6be42b781fe 0x1a0e40a828700fe))) (q (q (w 0x3ec0de82b7030d 0x61c2728796830f 0xa0440a82870d06 0x7f403f81ff109e) (w 0x29220c3c7e30ffa 0x7f407d8815139a 0xd620ffc7e30ffa 0x6ec6878ebd04fa)) (q (w 0x14e407d81ff06b6 0x12a0ffc1870fc6 0x19b433e82270762 0x9ac33d864b083a) (w 0x343c75e42818512 0x1cd4144853901f6 0xade0c387e303fe 0x1d645838e731029))))))) (q (q (q (q (q (q (w 0x139607f87e301f6 0x117414086450d55 0x143400d83b1025a 0xe0c3368a5b0cfa) (w 0x2144272884f083a 0x245c32580fb1056 0x9ac46486950cf6 0x1f8c0fe87350512)) (q (w 0xec422e8a748037 0x16ac28680bb044e 0xe0c3368a5b0cfa 0x19ec48b864b083a) (w 0xa2413588c90df6 0x20540df835a8503 0x213c07d8759160e 0xbbc17882cf0502))) (q (q (w 0x18e434a82b70036 0xa2413586771192 0x7f40c381ff0e6a 0x3ec41587bb10a2) (w 0x24c200dc7e30ffa 0xd2470e418782a2 0x6e00d81ff90aa 0x21742f4858114f1)) (q (w 0xe0e1718e22856f 0x13c41bb83731729 0x13b4642884e89cb 0xb2a322c0fb09b6) (w 0x1074286466d81e2 0x8ec15a8a008cef 0x7fc0fe826705d6 0x24e446482870ffa)))) (q (q (q (w 0x6c18188f10d2a 0x1ff233ec0fb0fc6 0x23c434a89391a46 0x3ec3f1801b0606) (w 0x31220ffc1ff0cfa 0x3af448c83490476 0x5b46be801b01f6 0x19f63f187350512)) (q (w 0x1a0e624825b0bd1 0x136c46d850b109d 0xd743128c65038e 0x8ec133827d16ce) (w 0x19e448b833d125a 0x20ec345868d0266 0x19f44a282ef1ac6 0xd2442a81fd1a1e))) (q (q (w 0x1f8c2d187fd01f6 0x7fc40a801b0606 0x1cd233ece1d02da 0x6fc0dd884f189a) (w 0x3464522493181f6 0x168c1a488551262 0x250642e87590606 0x273e13e82891b51)) (q (w 0xadc53c85811b69 0xd7439a81bf109e 0x270215bc85d1aba 0xadc1178e1702a2) (w 0x6c42989411892 0x19f43cb89cf0eb2 0xade3f181ff102a 0x95c12f8c651891))))) (q (q (q (q (w 0x273e6328e1c9283 0x1ef44e7825b170d 0x1e5c15b832f065a 0x6c0ff88150cfa) (w 0x7fe55287788037 0x18c200dc01b18c5 0x1c6434e835105a2 0xa3c14585290bee)) (q (w 0x26ac2b9853e856f 0xd5434a86990dce 0x25fc42e8555056e 0x1eec42882b501b6) (w 0x184442f885b01f6 0xbbc42a88570a4a 0xd3c42e40db85d6 0x188c6d085810ba2))) (q (q (w 0x167c41d86450c4a 0x215c308885f056f 0x245c34a870f06a2 0x1a2c34689391356) (w 0x215442d80fb01b6 0x1ff442d8349139a 0x109206dc8150036 0xd3e28c86230bc6)) (q (w 0x19da06dce1b01b5 0x5447484573922e 0x24c233ec8531a02 0x351442e87590a46) (w 0x2c844e245238cfa 0x19f61ad835d12aa 0x1844059885f0396 0x141c42b85a30a46)))) (q (q (q (w 0x236c4f3493182ae 0x3a44387832f10ba 0x358c17781331272 0xd643cb83031a1e) (w 0x1ff407d829f1aba 0x216c1a4885510a6 0x141c06d8e1b0036 0x217418188ce938b)) (q (w 0x3ec14c8d0106b2 0x233c0a38e90919f 0x107449887790eb2 0x214c3fe89c50e6a) (w 0x6c42d834910aa 0xdea467c0db1c36 0x71c5408d7f14a6 0x174449d4931975e))) (q (q (w 0x21542d18ea710ba 0x184442f87590692 0x233c42781bf1a1e 0x215c70d885b01b6) (w 0x184442f8ec10ffa 0x213c70d885b10ae 0x19f46f048cf919e 0x6c2d18857119e)) (q (w 0xc0c55240db81b6 0x38741608c2d06b2 0x3b448a81470ef2 0x1a400d8853056a) (w 0x9e419c467d8266 0x1c6233ec01b0cfa 0xc0c2fb8d0f16e6 0x155469c829906b2)))))) (q (q (q (q (q (w 0x31ac42e85d10bc2 0x168c42980fb12fe 0xd2429288550f2e 0x378400d83390482) (w 0x30bc13d477990ae 0x1de419b80ed0582 0x36c0fb801b10a6 0x54470e867d0266)) (q (w 0xd2429188548cfb 0x148e70e801b0ffa 0x1c3c42f8a411881 0x343c17689390c22) (w 0xd6442e83030aaa 0x3a4442a82991a02 0x215c42987fd0692 0xcf4122833b056a))) (q (q (w 0x148e291801b0cfa 0xb8c5d48d011a71 0x387233ec24118d6 0x179463545238a46) (w 0x148c6d5477983de 0x2f2c62185f2919f 0x9ec0738129005a 0x27447c81bd030a)) (q (w 0x36c0fb801b10a6 0x343c5a38b7a813b 0x9f43fe809d0f2e 0xadc1a8409d8eb2) (w 0x217c1a48855119e 0x1bec38786111c3a 0x6c07d86950dae 0x147206dc523102a)))) (q (q (q (w 0x24e432c809d1b7a 0x1cd406d861110be 0x205407d83550522 0x2ac4204884f0a46) (w 0x191431285810b4a 0x217c00d859f1076 0x17dc38a89ab0c22 0x20ec32286230ba2)) (q (w 0x1554308885f0b3e 0x6c70e834910aa 0x36e3228622813b 0x174406d859f1075) (w 0x27434b88c10bee 0x21542aa861110be 0x27600d8e1d0692 0x1b6434e88c110e5))) (q (q (w 0x21442aa809d0dc2 0x184440a80fb0f76 0x38741a488550c26 0x7a4748409d8a46) (w 0x17246d084c918d6 0x214c04e885d0bb2 0x1494308885f0b46 0x36ac00d8e1d0692)) (q (w 0x188200dc8570a46 0x36d42f4409d952e 0xade1118b2e81b7 0xd26123806f1385) (w 0x18ec04785971075 0xde43f183490f2e 0x7fa1a4c01b10b2 0xcf40998bb1170e))))) (q (q (q (q (w 0x16641a48339056a 0x1ef415683590606 0x2fb20ffc01b10b2 0x148e1bc8349935e) (w 0x17322f9c01b10b2 0x18ee19d86230992 0x7fc322c2c10bc2 0x21620ffce1d0be6)) (q (w 0x4da2f9c01b0b32 0x1c560ba8177021e 0x15a46a147598106 0x6c42c830312ae) (w 0x1e5a3ddc1ff1c3a 0xcdc136808f1386 0x295a428c7e30476 0x214419e8b870266))) (q (q (w 0x1a2c34686790c7a 0x3ec3e282b505d6 0x1ef43dd87e30ffa 0x215441d821f03fa) (w 0x1f8c2ca85970b12 0x6c42c87fd0be6 0x13242e745f39c3a 0x32442dc47bb8676)) (q (w 0x17dc13e87350aa6 0x1a5438783551362 0x1eec15a82eb1272 0x16542c4885503fa) (w 0x177c3f1885d12ae 0x166463286250ba2 0x3ec2f9858d159e 0x6c42c88530ffa)))) (q (q (q (w 0x318c0ff88151c3a 0xb040f787c48037 0x17ce6e4880683ff 0x125624a849b0d55) (w 0x126e40689e71009 0x11ec22c85bd00b9 0x113416545bd8d8e 0x8bc70b46c7889e)) (q (w 0x143a3dec35d06b6 0xb6c4e347e3893e 0x4bc1108019049e 0x5dc098835501a6) (w 0x1fbc2cf88468033 0x1e8c3a080810106 0xcea16dc1bf038e 0x13b431184d30a4e))) (q (q (w 0x1ff60aa86b08fdf 0x21461068bcf1792 0x2f3c42882450da5 0x297c6ee46d3841a) (w 0x34645d446d38da6 0x6600c835090a3 0x46c35881490e25 0x3b7a08ac6d3022a)) (q (w 0x11042e888591b62 0x226c2e785cb17b6 0x227418180f30c26 0xbd408a87a31126) (w 0x2c7a08ac7630da6 0x21ea389cb290882 0x45608a83250656 0xbd408a82410671)))))))) (q (q (q (q (q (q (q (w 0x214e17d81158da6 0xd04429820d0ff9 0xd0658986d316d2 0x2d3c1078abd07ed) (w 0x4545b183f7848a 0x4561a088930da6 0xd063c08191103d 0x202c3d280c11741)) (q (w 0x228418688f08da7 0x205a3fec80b1046 0x2bf43cc48539c6a 0xc0c1ac895e90ab) (w 0x21ce143826690bb 0x198413481771a49 0xc4c3a2487b8c7e 0x88402448cf8e42))) (q (q (w 0x33c030807c8093 0x23cc0ba4221819a 0x32a47cc081083a 0x13d403e8915839a) (w 0x102475c493b89da 0x255e3d280c10a32 0x12ec4e2cb271141 0x216c3b2810512ae)) (q (w 0x1104225844f06f6 0x1e94041887f09a6 0x112e2768bb7078a 0x24040f7812116ad) (w 0x2736312859316ce 0x27344e7c1550d59 0x28bc64c837b0a32 0x273643f84ed088a)))) (q (q (q (w 0x1d0c4e68a3309a9 0xdec28c8e7b0812 0x304424887f145e 0x273622287a509da) (w 0x279e2768ae70c49 0x2c2c32d83c90085 0x202c0818b7b0626 0x714099878505e6)) (q (w 0x225445b84d51136 0x4ec4508ecf0eca 0x279c24984b517ee 0x1f3c1eb8a810e86) (w 0x212443f887d106a 0x10e27687a50182 0x13b42678bb71399 0x10c18f413b8086))) (q (q (w 0x112c4e6413b8276 0x71c3a1813b09a6 0x21fc0218a2f0a36 0x2712021c4ed1092) (w 0x255a09dc7a506f2 0x4ec6688511078a 0x1d943a181050106 0x1e94424851b038e)) (q (w 0x1104021885b09da 0x4ec2338d828277 0x13b45408a830086 0x2c0078c5c8277) (w 0x6fc43580130596 0x5446a2833b0376 0x1f244da431f8fe2 0xb2a1e4c00f02a6))))) (q (q (q (q (w 0xcf419d8ce3152a 0x16a41088cf28897 0x15e41be89ab16ae 0x240c37f865d0476) (w 0x112c0998b0b160a 0x23c0fa88950d5a 0x349a288c7f10512 0xb2c58a832901fe)) (q (w 0xcf419d823b0486 0x33fc144851102aa 0x21243f8887f0e86 0x189426d8d568a23) (w 0xb2c3e2825b0eca 0x21ac009880b16ae 0x1e941e485110276 0x166c4248779063e))) (q (q (w 0x226c060859d0fe2 0x13d431a413b86f2 0x10f64f5843c8a23 0x1ef22bcc1b914a5) (w 0xcf40db8cd31382 0x4c5e941b7827e 0x17c37045a98c42 0x18d60478287190a)) (q (w 0x1ef237fc30b1845 0x16aa43fc35b05be 0x65c38d49579936 0x8ec48149c58616) (w 0xa1c19d83390266 0x279e26d8a66939b 0x26924f5c1031add 0xc2c1774a338102)))) (q (q (q (w 0x392a524c1031487 0x24cc4d84a578336 0x2e82499c2850102 0x13624d8c1111292) (w 0x37e24e9c4d513a6 0x282c2b68373077e 0x3aca53ac2bb058a 0x32ac53cc3810332)) (q (w 0x21ac3b2885b0fe2 0x26ca3f8c88d0f4a 0xd642258ba51a16 0x112e15d82c3058a) (w 0x2b4c2e98d0b06bd 0x3324759488d8316 0x1ea4726885f0ed2 0x216a4d9c3f310de))) (q (q (w 0x21243d287650002 0xc22000c7cf10fa 0x351c6ec4849858a 0x262c4718e1d1146) (w 0x165c2ca84690266 0x383c1ab872690b7 0xfc41aa8319062a 0x18942c98d750492)) (q (w 0xf3426d845707b6 0x1a5436b840714ce 0x19641b0837f0812 0x5cc3828b1f155e) (w 0x7ea18cc49f1c8a 0x21c39c80e105ae 0x11f44b8835504ce 0xfc443d8a5713e6)))))) (q (q (q (q (q (w 0x1a7431f8661129a 0x1b8436b80cd0492 0x142c11d8ce3048e 0x136426d8e410802) (w 0x127c18c813309a6 0x238c70e88a31c8a 0x9942d0874f039a 0x3864d484e508aa)) (q (w 0x2e540fdc8fb0c49 0x7d42a8856312b2 0x99c070898a84cf 0x2234424885b0896) (w 0x3fc16182c51352 0x48417a8d1f05ee 0x46c132803b005a 0xb141da40e1923a))) (q (q (w 0x1c141da40e181c2 0x38744518dd90702 0x11a44c5813311c6 0xb0c162859f0b3a) (w 0x38408d80070242 0x2c3442640e1923a 0x99e44f87690e8e 0x2eac57181c31b75)) (q (w 0x32412c824685af 0xd5e60489288633 0xdfe21287e9137d 0x13b428c876f1469) (w 0xdfe4d485a106fe 0x344958c071729 0x366d785650ac6 0x36ca225c4fb180d)))) (q (q (q (w 0xddc22a872789f6 0x28d44df8d828e73 0x341bf859f0e72 0xaec16182c51092) (w 0x26a401d812105ee 0x3648e82f501c2 0x2d721bfc13308d1 0x263425d8a351256)) (q (w 0x38400688491352 0x7a435a400d85ea 0x344cd872b01c3 0x38235ac2f51352) (w 0x8ec4b440e19352 0x291c03847399232 0x1dbe1bc818b11ea 0x1dbc39c80811959))) (q (q (w 0x16e23b7c27d055e 0x28ac029858b0866 0x1a029c2390782 0x11c4029829d0ede) (w 0x1ca42b48e710c0e 0x3fc15d82c501c2 0x26a4006800905ee 0x492029c6b505ea)) (q (w 0x14c18440e18962 0x5345ac4053858a 0xb14029811f823e 0x47a029c00d0012) (w 0x47e0068009058a 0x340048155179d 0x140c0b44125800e 0x17f46d785a082d3))))) (q (q (q (q (w 0x3841cc84f30c46 0x2d6c2d042398012 0x26a415d858f0e52 0xbd4029812504ca) (w 0xa745b38968853b 0x26a409282650472 0xbdc0068053023e 0x189417a82c50586)) (q (w 0xe664b4800c853b 0xcdc465856b12b1 0x8e4306829d0732 0x3417b82c3058a) (w 0x47c13282f51352 0xb141848053024a 0x227c1438826824b 0xa7668a86088473))) (q (q (w 0xbde6e889911ab1 0xe665018cd510d1 0x10ce0c580c511e9 0xa7468a8dcb0a35) (w 0x3f607e8e3e853b 0xaec161833700ca 0x62c1ad811f001a 0xd5c741406585ea)) (q (w 0x5160c5833d028a 0x2417a82c30539 0x514446811f001a 0x47c006835b00ca) (w 0x62c17a89a9024a 0x8c42cd8a7480cb 0x14c1628a0b06b2 0x51615d82f5024a)))) (q (q (q (w 0x26a470b836d0395 0x72a14ec35b06b2 0x8c465080e102d2 0xd644d48009053a) (w 0x13b41a7416986b6 0xd6468581691a2a 0x2415d82c3028a 0x26a4092811f001a)) (q (w 0x132c465414585ea 0x26a4690856b076e 0x5a630689a912b2 0x5a400481550565) (w 0xb0c006812505ea 0xa76242839c82d3 0xa7420383e91915 0x5a40708371079e))) (q (q (w 0x4944d480090b36 0xb0c17a800d023e 0xfc439c898a81c3 0x1fc04a80a5000e) (w 0x3407f82c501c2 0x514032812500a6 0x282a006c849023e 0x8b2029c32b0ad2)) (q (w 0xcac02982ff1a4e 0x3415d82c50e52 0x19626b81ca80a7 0x2963e080131341) (w 0x2692070c8d71841 0x5cc3d1411f9822 0x49634e866111e2 0x11fa085c10b02e5))))))) (q (q (q (q (q (q (w 0x5a624f8145820e 0xbf4657820519f1 0x347c28b429d85fe 0x2b0c55c8e5b0c4a) (w 0x7a45d2859b067a 0x1e62159c32906b2 0xbd643488a7134a 0x38ac0df811f0f29)) (q (w 0x345208fc18b107a 0x1de469e4357837e 0xbcc6808329195e 0x33d41da436d8b3e) (w 0xca454a883d0b36 0xdb400382f30026 0x33d45388a7486db 0xf3e1948a951cea))) (q (q (w 0xaf61b682bd000d 0x814106826f19f9 0x32bc029826f85f6 0xbcc19489a9057a) (w 0x3413742bd86da 0xca44d48caf053a 0xbfa14ec2f304df 0xca464f836d801a)) (q (w 0x8b42a58cd889af 0x289c41d422d8652 0x1e543ab81050992 0x370c31282b3023e) (w 0xd64225825f04ae 0x141c006822d1cda 0xca44d4829d000e 0xaf45d281bf038e)))) (q (q (q (w 0x47e17984d703ee 0xa7408f896b0f89 0xd5a08fc2f30652 0x25ac17e865f19c2) (w 0x135c08f82c51a22 0xaf41798329174a 0xa7676e884c823f 0xbcc08f83790b2e)) (q (w 0x16343dd86248567 0x184442642bd858a 0x16242cb8845057a 0xaf616285990f8a) (w 0xd5e01e803b14bd 0x76a01ac0351cc9 0x1f82281cd0d1b1a 0x2c6c07780f30a9e))) (q (q (w 0xb140058d8d0602 0xb1470583008a2f 0x1ad624f8b368cbf 0x1cbc39087470e46) (w 0x20463f47238e6e 0x1c8e1f88d7d0e46 0x1c0c3d18e210f41 0xfc43918e271206)) (q (w 0x1024211842515a6 0x13340a88625080e 0x28b409984c9028e 0xb142e5853714fe) (w 0x343411d803506ae 0xf2c30083348e73 0x343458785a10e72 0x8ac0fb8b1b0422))))) (q (q (q (q (w 0x172c17385370602 0x1ce600382c505fa 0xacc39c815503b1 0xc0458d8517057a) (w 0x1ee228bc2c50cbe 0x2c6c28b820d0b3e 0x207a28bc2c50602 0x267c32e88211a12)) (q (w 0x1ad43cb465f82e6 0x1e443b587990e96 0x1ea232fce3f0cbe 0x1c8c32f8827133e) (w 0x1024211842507e2 0xd409084cd080e 0x28b409980ff06ae 0x38fc2928a7f058a))) (q (q (w 0x1d4c58f881486af 0x394425465f8f22 0x34e4771832b0f86 0x1d5c41d87bb05ce) (w 0x312c49a88410f2a 0x994120859f01e6 0x4cc68682c50566 0x46c0908d111636)) (q (w 0x39628b8ea90a06 0x1ad616281e90f89 0x28dc19a8d731a2d 0x166c0a383568e47) (w 0xd5e68883030236 0xa1c0cb88bd1dc5 0x204c3ca87571076 0x96c6328357108e)))) (q (q (q (w 0x1ad439187c503e2 0x46c18180e5000e 0x4cc2818d110242 0x145c58d8ea91a1a) (w 0x39615982c5057a 0xaf64a980e715dd 0x10cc27e84f90849 0x1e421abc18b1c7e)) (q (w 0x496330812502e6 0x13b453384270e6d 0x189426d89590996 0x391470e8d69084f) (w 0x1b844c583091146 0x46c0198357024a 0x4cc07f802d0076 0x24cc21341258b2e))) (q (q (w 0x262c18488a31c3a 0x29f442c44278dc2 0x198447887a30ec6 0x165c09984270d3a) (w 0xf40a883571c8a 0xc0438e81f7005e 0x2b8418182bd024a 0x96c12c8dd90b36)) (q (w 0xcec19c806f04ae 0x7a400380e50566 0x2a44b9403d83e2 0x1a544788ddc824b) (w 0x38740cb8ee30cb2 0xaf6099898b1146 0x1cfc20284010195 0x13b46b484d9039a)))))) (q (q (q (q (q (w 0x3824312810513fa 0xc2445186131d92 0x13c03c40cb9316 0x18941bd842309da) (w 0x1d0c184892d1886 0x4144cf8b1500fe 0x226c3b287a5050e 0x242cb81f10196)) (q (w 0x96412d82570476 0x62c07e40799c3a 0xaf419e825900f2 0x494722859703de) (w 0xb0c00682b30606 0x68c3b0407981ca 0x1cfc04082808197 0x19d4064898b0686))) (q (q (w 0x347c0fb802f1426 0x1e412c8d2105fe 0x33dc36f8ecb19c6 0x8ec41887c710ea) (w 0xa1c57d887706f6 0x342cf80071126 0x13b443382bb0bd2 0x38243c080cb0c4a)) (q (w 0x165c19e892d16ce 0x32e1628309108a 0x32c1c484b1091d 0x24b45b385e9001a) (w 0xaec43b88450b2e 0xb141848afb067a 0x2b6c46589768197 0xdec2588bef13d2)))) (q (q (q (w 0x4962798bf081fb 0x3f6161800d01f9 0x16546f3806b0769 0x31045348b670012) (w 0xaec19e85eb0bd2 0xc240928afb0676 0x15cc3a143579636 0x21ac43980c90cf6)) (q (w 0x184c0fb802f1136 0x1e412c80cb05fe 0x3b2c6718e451d06 0x167c0c482b3000e) (w 0x13b426d83f30b2e 0x134c5ef84050802 0x1d3c22a800909b2 0xd5c00680fd0dbe))) (q (q (w 0x14f41618afb024a 0x2c6c19d823b0612 0x347c265402f867a 0xaf203cc38b1a42) (w 0x167c00380790606 0x54c0ee81511bb2 0x13c064407982aa 0x164c47c825f0e86)) (q (w 0x1014200858104c2 0x1e414384cf0c4a 0xacc2cf8e45000e 0xc2409988b11bb2) (w 0x38740a8898b028e 0x77429e837b08aa 0x304017815502a6 0x360a03cc8e31136))))) (q (q (q (q (w 0x32e2768a35069e 0x166c00380011c89 0x1e429c859d0276 0x17c4017815105d2) (w 0x14f4065886b0182 0x37642cb80018612 0x10140c440798fe2 0x2eb40a8856f07aa)) (q (w 0xc2429e80cb00f2 0x1e61618455001a 0x207ec5990001 0x607e80790b2a) (w 0x1b74370857704a5 0x226c26d8287190a 0x39140d88595158e 0x376445180070026))) (q (q (w 0x1f3c29c859b0b3a 0x32c435889510fa 0x1e617483090a7a 0x262c09987051145) (w 0xe0453b8ed5005e 0x21ac70e88e31bb2 0x1e4184853d0196 0x94e2b585fe81fb)) (q (w 0x18040e685e70199 0x132c31182530786 0x1fc3a18423009e 0x262c1c589cd0102) (w 0x39140a981510d5a 0xacc003833b1136 0xfcc2cf8cf70b2e 0xdec3a780c101fa)))) (q (q (q (w 0x4184853d0196 0xd64411400180f2 0x18e41778a490606 0x26940bb827d0cb6) (w 0xaac54b8e2480f3 0xac44cc82a519c6 0x245c4f38624819b 0x3b2c435868d04b6)) (q (w 0xc0c62481c705de 0xc24066835906ba 0x202c23c80c10a7a 0x94e2798b9681fb) (w 0x41b984f11729 0x94e18482530a7a 0x21ac24e855b0ec9 0x167c20080070a32))) (q (q (w 0x11ac23889ef0182 0xc2429e889b0c46 0x22841f982b31c8a 0x238c1b9847904a6) (w 0x11ac56342538b36 0x2dea15ecb5d1506 0x10446a0434f82be 0xe2660b876486af)) (q (w 0x376423481511316 0xb2a1dac00b0012 0x10063e4833b17f2 0x134a208c9d702a2) (w 0x7bc5ab44018802 0x1f141718b56884f 0xe1a219c4270c46 0x9b408786b303fa))))))))) (q (q (q (q (q (q (q (q (w 0x3744369871507fa 0x18fc33086b70afe 0x1d0c37086d718a2 0x1f3c2048c910a1a) (w 0x5b4060880b106a 0x1b5c6a0410f811e 0x304369849d0cb2 0x1274435438790d6)) (q (w 0x11ae26d84ed1a82 0x13e62b384b118b5 0xd5e43580c106ad 0x6ec07f8a1105dd) (w 0x1fc2da8189030a 0x1b8431f868f04da 0x29dc27c88a106ae 0x13b411d8b53175a))) (q (q (w 0x136c279895909e2 0x202c208833d03fa 0x1c18488950a7a 0x16642cb859511c6) (w 0x28bc64c435782a2 0x54401783568823 0xc24017840086af 0x7f4524876489f3)) (q (w 0x3abc312456f9016 0x2d74258457393d2 0x196c31c856f0ae6 0x4cc0aa81750d5a) (w 0x238c060853d09f2 0x262c04783c90b2a 0x1c2cb8dd906ae 0xc241bc8e450b32)))) (q (q (q (w 0xbc4f489ce89f3 0x16e22b7c5970792 0x15bc0878b571166 0x181430685e50c3a) (w 0xe7c2b3886b0f0a 0x256427684f50962 0x14f427c84db09e6 0x16640038309112a)) (q (w 0xd5c4c585971bb2 0xdcc23788d0821f 0xc242cb8595021e 0x3abc6db8a62821f) (w 0x2512237c0c112b2 0x202c18181fd0222 0xdcc2b380010c1a 0xc2429e846f06e2))) (q (q (w 0x262c04783c90182 0xe042cc800706ae 0x165c6ec810f1c3a 0xe22237c59511c6) (w 0x387423783898926 0x165447180c1021e 0x165c6ec83571316 0x5d2087c599000e)) (q (w 0x1ac330800906fe 0x136c23583870dc2 0xe221bfcac710d6 0x1c1ab898b0182) (w 0x165c6ec8e1d0b32 0xdfa1c3c59511c6 0xc241b883731b06 0xf240608595112a))))) (q (q (q (q (w 0x37641ab898b011e 0x22842cc80070b2e 0x1aa1bfce1d021e 0x1464435849d076a) (w 0x3b5c30f880b0b5e 0xe1c1bf8959057a 0xc2429e8e1d0702 0x23c2ca88e30182)) (q (w 0x165c6ec83571316 0x43c4508599000e 0x2d744dc8a8286ff 0x734067438792b2) (w 0x8cc03e803f015e 0x82412382ff1762 0x1a121c4c00903d2 0xe242dc858d048e))) (q (q (w 0x35021c4c0090b2e 0x189437084db0926 0xe2413e85b100be 0x27a44808a2f077e) (w 0x20d43e78121071e 0x23c060889510fa 0x1c6ec83571316 0xdfc1c383710b32)) (q (w 0x3914184853d0b2e 0x10421c4c10f05e6 0xe2403543b589da 0xed443588a10b2a) (w 0x43c1c3837106e6 0xc2429e837f0b2e 0x228c081807880d7 0x23c035880b03fa)))) (q (q (q (w 0x238c6ec83571316 0x1c2ca85970182 0x1e43b2406b8b32 0xc4c5208ea680f3) (w 0x154c2b188a10ffa 0xc240fa85511146 0xba4060806b1136 0x230434a88e30722)) (q (w 0x196c32c81f703fa 0x189c060817700f2 0x43e12c807c80f3 0xd740648c490382) (w 0x177441180cd06b2 0x166c47181fd1146 0x37643a18423009e 0x1e403f808f0102))) (q (q (w 0x226c29e830904ca 0xdcc1b8800900d6 0x9c459c407985d2 0x164c04e43578482) (w 0x27614d84271856 0x36e2ac80db06b1 0xd5c03e84370819 0xd5e138824106e2)) (q (w 0x9c45b380db0a22 0x20c3a1804f013a 0xc242cf8dd907aa 0x5b41b8800900d6) (w 0x1fc03c800705d2 0x13c0a38356813b 0x1d0c19d83390132 0x27141858e9d056a)))))) (q (q (q (q (q (w 0x24035889b1c8a 0x3764451810302da 0x156466d43578b3e 0x15d42d585a504fa) (w 0x10c4358c270826 0x246c2cf8dd906ae 0x2740bb865d1356 0x225418488a30206)) (q (w 0x5b4060806b1136 0x14e403c800705d2 0x2d9c2138592813b 0xba404e801a86af) (w 0x2742ce88e2813b 0x94204ec079000e 0x136c099886b0826 0x30c46ec84691b06))) (q (q (w 0x1ac44d83090b3e 0x1c1b880090182 0x11e422a811100f2 0x1e61b9800b013a) (w 0xfcc2098e5908d1 0x3764755800b0012 0x21ac26d806b1136 0xc240608e1d09da)) (q (w 0x18cc09a810a813b 0x1c143831b00be 0x1a74330809d0b3e 0x13d423587850dc2) (w 0x21f441a87cf0612 0x304035889b112a 0xbcc72288a11c3a 0x202c1b983710002)))) (q (q (q (w 0x29f43b2409d80f2 0x86c47886950cb2 0x1a085c06b1136 0x4cc08581358b3e) (w 0x391404e8ac709a6 0x387422a800105e6 0xdcc1b8800b0182 0x1d0a000c0791016)) (q (w 0xfc4718099189e 0x1ac44d820d0b3a 0x8442a8409d8242 0x274003855b11c6) (w 0xbcc4358e45063a 0x12c451783c11142 0x27a45f788a30926 0x202c000838f0242))) (q (q (w 0x226c29e81f500f2 0x61b880c100d6 0x29c2348bf30b41 0x2408d81890152) (w 0xb2a03cc1510016 0x2419d824703de 0x167c234409d8016 0x1e419e809d136e)) (q (w 0xdcc00087a502a2 0x24035853d0612 0xd5c31240018016 0x14f4000895900d6) (w 0x464540798612 0x1e447d83090a7a 0xc2429e800112b2 0x54404e833c8217))))) (q (q (q (q (w 0xe4c1e68406813b 0x2046ec87430846 0xddc29e807f011e 0xc6e31283088437) (w 0xc6c2c782470865 0x44ac800900f2 0x1d0a03cc3090a7a 0x2f4c19d431b809a)) (q (w 0x13541f1861f0016 0xc2429e800112b2 0xa2c084808886ff 0xd540b98175051e) (w 0x17dc38c869d0cc2 0x16743118cdb0ba2 0xb3458b88a1061a 0x226c43e88350f9e))) (q (q (w 0x256400b80c100d6 0x202c184853d0002 0x5444c5813300f2 0x188a044cdd91c8a) (w 0x4084c9590bd6 0x2241bb83090a7a 0x369c3a1428b86fe 0xfa42d280c90e06)) (q (w 0x5ac312858104c2 0x8c42fe82371c3e 0x30444d85530ada 0x5ae2ce81330012) (w 0xc6a118c8d30b55 0x21ac20982310522 0x9841f48b0f15be 0x189413c82710b02)))) (q (q (q (w 0x188c0b5800916ae 0x226c6ec80890516 0x44ac80c100d6 0x1e408583090a7a) (w 0xdfc0a8898b028e 0x9c42ac40899c8a 0x1704330875882d7 0x12941ac87030d56)) (q (w 0x29741738ab10952 0x5ac45085eb19b6 0x2f4c43583390826 0x188c02185810ba2) (w 0x2241a6859d0c4a 0x262c3c2859f1bb2 0xf5c1bf8151028e 0x21f441a87cf06ee))) (q (q (w 0x2c060806b1136 0xc2429e800112b2 0x1e603c810b1016 0x1ac03c83571915) (w 0x1e6184853d0002 0x3872044c12117c1 0x422044c08904a6 0x42651482bb06ee)) (q (w 0x4241958c071855 0x4845148d9b0576 0x14f400089590012 0x25640fd80790612) (w 0x426184853d0002 0xdec54184450f55 0x14f400089590016 0x426084859f0612))))))) (q (q (q (q (q (q (w 0x21ac18f804311f5 0x39ac009862507e6 0x44ac806b023e 0x1c03c83090a7a) (w 0x15c417f40138212 0x16845518211072a 0x23c4e640438242 0x7d402181fa8217)) (q (w 0x14f4000895900d6 0x10e08480790612 0x3114300858f1a25 0x86c4e686230c4a) (w 0x5444f783cb1316 0x2e5c49683cd0242 0x304035889b0086 0xc2429e800112b2))) (q (q (w 0x3914084800700f2 0xb844c540138026 0x37641ea8a831432 0x42400380091136) (w 0x2e541798e4506f6 0x14f400089590026 0x22403c830900d6 0x256403c801306f6)) (q (w 0x1ac29e83090002 0x4e0aa802e8003 0x1f12021c001086a 0x13cc1ab8c8d0596) (w 0x3c19e82430802 0x262c4f5876480f3 0xad426c84050312 0xcec1e480e90f92)))) (q (q (q (w 0x406080790d5a 0x202c035889b04ca 0x273a03cc3090086 0x403c808982a6) (w 0x2f4c71182ca80f3 0x15dc47641098612 0xcea08fc2871912 0x3c08480010112)) (q (w 0xf22084c06b0086 0x424356816b8b36 0x23244d5811f11c6 0x22843fe86950d32) (w 0xd34021880b00f2 0x304035889b112a 0x6240e540438002 0x10140fe810701fa))) (q (q (w 0x123447188a31c3a 0x13b434186010276 0xd64485835d15da 0x1f2415f880b0802) (w 0x338c5ec8c3d0792 0x9943568435048e 0x10c411833b067a 0x1e600080890612)) (q (w 0x13b430e85a910d5 0x1cc12184d518d6 0xcf419d8079001e 0x1ac18480431046) (w 0xcea021c0010112 0x42435684d301e2 0x125203cc0010112 0x11ec24083c70042))))) (q (q (q (q (w 0x1b5c35b894d07f2 0xe042098c850882 0x167c4718dd9136a 0x21f441a87cf0b3a) (w 0x304035889b112a 0x34402180070112 0x136c00081090d5a 0x387418484ed10d6)) (q (w 0x167c4da402180f2 0x1c0448021089e 0x408486ad0086 0xcf433e833a8003) (w 0x189447d80ca8043 0x255c642404389da 0x178c02188670826 0x14f4184889318d6))) (q (q (w 0x1b8423c80010c26 0x178c563406b8e06 0xc2431286230b16 0x368a03cc3f308f2) (w 0x1054249873f055e 0x136c286850b0812 0x184c18480790ad2 0x367203cc6e10002)) (q (w 0x1c428c84b9142a 0x28d457940718ad2 0x22629e8309085e 0x1c451a81470249) (w 0x219c27680890a32 0xc2469a806b00f2 0xd3400086130a7a 0x178c021406b82da)))) (q (q (q (w 0x3214449404394d2 0x1c63118acf09b6 0x159c2dc82a90e7d 0x14344498409082a) (w 0x136c4ac861d190a 0x163456e889280f3 0x1c403c86250b02 0x14f4184804310ce)) (q (w 0x1b8423c80010c26 0x299c3b040718e06 0x2c5c02184db10ce 0x14f4184807100d6) (w 0x1b8423c80010c26 0x1c624e850a80d7 0x29a4311886709b6 0x1e600086130612))) (q (q (w 0x225c38c849d11cd 0x2262e880010c26 0x189415e88fb0b25 0x1e4044886709da) (w 0x1b841f984790612 0x3060008613112e 0x17ac276844b1ced 0x30404481ef10ce)) (q (w 0xc24035889700f2 0x1b841f980010c26 0x1e6047805e80d7 0x238a044c36d05f5) (w 0x2044c040c1982e 0x106424a40cb850a 0x21d42cc8893173e 0x622068c8310f8e)))))) (q (q (q (q (q (w 0x3f60a880a70236 0x228c32d831d1661 0xb9c17c80ff02e6 0x1de463588970ba2) (w 0x5444c581330612 0x1f145148e1d041a 0x5540a986f903de 0x42600086130676)) (q (w 0x228c69d831d0e21 0x262c09980010c26 0x225c08fce1d02a2 0x1f142cc8108824b) (w 0x844060410983de 0xc0470e803d1952 0x13cc27684c9144e 0x90431285e9000e))) (q (q (w 0x1be419c8d35161e 0x5444c5815502a6 0x430988a30676 0x49201ec3090a7a) (w 0x82472a87c50232 0x1be419c803d03d2 0x42419d815502a6 0xd4201ec0010c26)) (q (w 0x299c060c12f02b6 0x219c65483030213 0x1a5436b80430112 0x196c32c88970ca2) (w 0xe40b98e1d023e 0x228c01e80ff0242 0x55437c898b0f02 0x4cc0a98151028e)))) (q (q (q (w 0x184c29e83090676 0x47c017403d8002 0x184c090800d112e 0x399a09dc03d0002) (w 0x47c6228cdd16fa 0xc2444b85e9005e 0xaec00086130a7a 0x38a208fc13b007a)) (q (w 0x12c44f441f589e6 0xcac04441fb86f6 0x301c0fd42098412 0x80a0fac4e503ea) (w 0x299c0608ded062a 0x194434a86d70742 0x196c32c8705155e 0x41453e88671952))) (q (q (w 0x9240fa8e1d0086 0x262c3c082091a6a 0xbc0998151028e 0xc24451813b023e) (w 0x20c43e388750a7a 0xf415d80010c26 0x30400986f88183 0x4309803d0586)) (q (w 0x34d40aa8dfc8027 0x8a401787ed0b42 0xde454a877904e6 0xacc17984d707e6) (w 0xbe00086130612 0x13b448781470f01 0x35144c58cd70322 0xbc72280130316))))) (q (q (q (q (w 0x4309853d0612 0x11c45fb8dc68027 0x225a017c51b116e 0xf64518b81069e) (w 0x201c1848493096a 0x1e04099834d0026 0x262c0008613028e 0x111454140c182a2)) (q (w 0x72463e842b020b 0xd340608ae70a32 0xbc312814702a2 0xbe184853d0c46) (w 0x14f401780430249 0x184c0a387810322 0xc240a8898b0002 0x32a41858108805f))) (q (q (w 0x194434a86d71146 0x444572865b0cb2 0x4cc00988071c3a 0x262c0a387810322) (w 0x184c017886702a2 0x272c3b040438002 0x124c25b803c8183 0xd3400988070612)) (q (w 0x184c0a387810266 0x10c0a8898b0002 0x17440608896807b 0x16641818ea28183) (w 0x165400988070abe 0x42629e80010c26 0x1c643308b7b0ec1 0xdec01e81090182)))) (q (q (q (w 0x165c6ec8ec3088a 0x4cc00988070a7a 0x5444c587810322 0x51c18486230c4a) (w 0x4309802f10ce 0x13c206403d8086 0x387c565844506f6 0x4c01e83568087)) (q (w 0x2c1201ec3090c4a 0x42614880c191e6 0x1cfc04c82711229 0x167c6ec84130212) (w 0x162c44983390f8a 0x219c01e858f07d2 0x16041308bd3005e 0x4c18486250c46))) (q (q (w 0x55437c8133069a 0x51c3c0819102a6 0x5444c580010c26 0x4c2d18356805f) (w 0xf6184802f09e6 0x6c249838f0785 0x1e4370806b0a16 0x9f42db82a3000e)) (q (w 0x184c41887c710ea 0x3872035c04f0002 0xf0c2458553198e 0x288436b850b0926) (w 0x5d4003865b0cb2 0x26401b803311c6 0x1ac49d859500fe 0x2b3c64885971bb2)))))))) (q (q (q (q (w 0x201c027803d1126 0x1be4099834d0026 0x1e040c8815302aa 0x136c0a8898b028e) (w 0x13c429e895909e6 0x184c27688670992 0xbc184861d0002 0x21142cb8356806f)) (q (w 0x4c01b873f1242 0x51c3c081910266 0x13cc26d81511316 0xc2401784ed10ce) (w 0x132a01bc0010c26 0xf61c5809b0846 0x32a2035cce9100d 0x17da084c4930916))) (q (q (w 0x224c2b38897061a 0x132c2a98dd90826 0x42401680330786 0xdc31085d1100e) (w 0x196c46082510812 0x196436b850b0926 0x2564264806b02e6 0x4c0a981550df2)) (q (w 0x1e040c881330a7a 0x136c0a8898b028e 0xc2401784ed10ce 0x32a201bc0010c26) (w 0x1b5c2858037071e 0x219c03581730cb2 0xbc26d895909da 0x262c3c086f90322)))) (q (q (q (w 0x54c0a8814702aa 0x184c29e83090266 0x11a2017c0130002 0x2c004838f0716) (w 0x3a8201bc959091e 0x2e042cc8007013a 0x224c2ca80370962 0xd3400988070826)) (q (w 0x219c0d5853d09e6 0xc2427a878109da 0x11a46ec80010c26 0xde004802f0016) (w 0x274084c9b7170d 0x2f4c2cc8c6a813b 0x2c19e833b0482 0x47e1848013005e))) (q (q (w 0x47c0038ce91ba1 0xdc28686e10cc2 0x219c0d584db100e 0x184c27a878109da) (w 0x2744c58dd90002 0xbc004800b08d2 0x3a9201bc3090026 0x184c00988070b2a)) (w 0x11f8002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1982578),(3,1425454),(6,136901480046743),(8,1026919682631073931),(9,1982647),(10,657604719695413264),(12,239478555724302879372056982676053456799775627191435274),(13,14362787926),(14,1188999232510689289),(16,76473487395746238571077786),(20,846849518089030855946956030024),(23,16241614913),(26,133602944868487),(27,8929219540452836958273),(30,564567458888018956502940393607),(32,133603012305074),(33,2542589881526769308393419706016334180349214855),(34,693282995252667918627511648273),(36,9740205157030922625030),(38,62870636635062723996123271),(40,954875282531164297),(41,9298280534813437223084),(46,103375628089503363965288518),(47,71946493676246668789299004826024402958),(49,66498447125093785481150608),(50,76473708684587840086196368),(53,100062671921175),(56,12987052816778924843040),(60,71946493708433412669367604883407241247),(61,117659958239255),(68,136901547188390),(78,1089989319538761863),(79,133600998670470),(80,123154966519841),(82,67706967165886084789911686),(87,927837191354318991),(88,117659959279767),(96,2292179704442555594092023589847057),(97,11843318655411645177888),(101,255035295351214087018631127057),(102,76472970675214953395396746),(104,3549684153247105862766627540860977),(105,708186330525489717430808944659),(109,76473487377712597869920431),(110,465561775529117575319551556915063255744546),(111,34456821063449881121734662),(112,10588994101594923728925),(114,16308953166),(119,133605830647955),(121,1859759),(125,14362001441),(126,100617059295367),(128,62871780292669494613074056),(130,990910129817370828),(132,14429839519),(133,53801368292831764477640735),(135,918828342697894026),(138,131953677688944),(140,64986515114354248252702858),(143,8929309586052339925024),(147,968389380350853254),(149,16376553619),(154,1695790),(155,123615100178952994481725446),(156,19948530528354027813552134),(161,1008892638596743264),(162,12617969311017995788313),(164,1080951332146298992),(165,113260436381843),(175,10589570629969407311928),(180,12618009843414642122777),(181,1892499),(184,2089306092920087586909012038434833),(195,1139536065151107231),(199,1008893188419747873),(211,85771571175457),(217,9187505493132019622091),(219,125357278879901),(234,11806208971389213605905),(235,194621209395299),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,113810125013131),(255,16308936878),(256,10847144907794660253702),(260,136901479964807),(265,1035929631336022183),(266,16913268832),(271,139104530219189),(272,515044718053547161499015979144),(274,61056435924611024069853206),(278,5111783787408652459347398152741014),(284,9298239982621621100591),(291,95669055742090),(294,1067478470241116360),(296,29319845686869884500394006),(304,130302598029450),(307,623994322949715681189004828698),(311,136902151168175),(320,153824247165768652291024141555170449432590),(326,26296202859679909463449626),(333,788223404620783751),(334,16913121358),(345,12953509966),(347,2271889873848535090615370587144226),(348,1378164161628233746),(355,11946811531),(357,1089971177462849682),(363,9187505493130878361745),(364,1950157048700657686),(365,8855450571410420662287),(377,16644579511),(378,326708294157513406181957256344753058005006),(379,23879015370789649801011222),(388,2064626),(396,515036255499018370953050669192),(416,864776897475911711),(418,123617277192009961460531234),(420,1117025211692531885),(425,34155733468823776454246414),(427,1090003067125465270),(439,14794739153262386675778),(444,139104932995265),(449,139104328523955),(450,12027736546106405347334),(460,1080987069696835665),(461,8486475169637500305608),(473,972895731106586825),(477,37481017459623292949651474),(484,1687699),(487,76171514195260712722817198),(492,139103322128586),(496,1026942225639629000),(504,1080969473349263407),(507,8965946382771337650327),(512,1139543761397137562),(513,7933032281490435760271),(528,73450656270314461604733078),(529,1026937277300465809),(530,1026944424327389391),(532,1085491220020134095),(542,594276508710496062912792690845),(545,1522279351851835410),(553,16309256339),(559,931043344219167655751412285492),(564,8929188015255713890442),(571,16913006656),(589,931005871429744064899861381174),(595,123314123386405014953541657),(597,10588822942266880737311),(600,1121521666105204940),(606,9187577550176570228920),(607,136354476007638),(609,7121262966551994310710),(622,123315045737123898500644930),(627,307039356319737415769300418588),(638,9187505493131415257245),(641,1094475324899541126),(648,16980197533),(649,11142342353119804121105),(651,133602944925774),(657,1139543209829384365),(658,1884387),(659,136355885244595),(660,526949196901974034),(664,124806650757288),(665,133606300901530),(670,1982693),(675,75264635376620353927921863),(686,13282160193960348811304),(687,75264524628593670587252920),(694,1080992019110232232),(700,1013430875927601309),(708,1974499),(712,138554573168812),(713,131957301805228),(729,1121528813467697368),(734,15054083459546891345990),(735,222109200965650),(745,123158188507169),(746,123158188392481),(747,13724936101522781667380),(750,34154552728566677006180377),(755,8486331036855090684078),(758,1135041810500346035),(759,1135043461982617780),(761,16912924726),(769,86871888371745),(773,1121530463204868153),(775,16913416216),(779,37783396393906147640672288),(781,86871888756769),(788,932332544577454225),(789,14499438098204019736582),(790,14206428078128464511811598),(791,14315123789751604543522),(792,282280554021248159845097685010),(793,122406174417886809864421391),(794,153824247165833033334017361607349995044895),(795,15089887040847405711394),(796,3449143),(797,139104597467314),(798,3514655),(799,3547439),(801,2203913),(802,16980533429),(803,11843201539279130247199),(804,3350797),(805,3514641),(806,3547409),(808,3449113),(809,3514649),(810,3547417),(811,51683312953622706023219214),(812,3383583),(815,529896371083051749000909946906),(816,3547423),(817,14499591230488700059682),(818,14794739135668052885538),(819,14499591248083033849922),(820,3187015),(821,788217906391629963),(822,1089987120515678387),(824,136354476007629),(825,3350823),(827,12987016787981905428497),(828,3481903),(831,3186995),(835,2892087),(836,31131869222130632009891854),(839,3547447),(840,3350841),(841,711649014735487006),(846,3547457),(847,3219829),(848,74962256122557184735445136),(849,9150593985088197378198),(850,3318087),(851,14942313105852063088706),(852,1035908187906162790),(853,15052993570294320398402),(856,1080944184179867760),(859,3383631),(861,24181431311140196295327758),(862,3514703),(865,3187027),(867,968389930576674995),(868,111612108570795),(869,3449175),(871,3514711),(874,702641815480746012),(878,279807093454708262015361998880),(883,3383655),(884,8486430102296889712670),(885,3481959),(890,626431815611835206380871352352),(891,8892357587952868188320),(892,80273610948714),(894,16980344949),(895,19647073926776208520060942),(899,14757953769650516557876),(902,20106601897586841678289148997976522786),(905,4929078672635485989127556264312857),(909,16926990841650492131713038),(911,1139544310817661106),(913,614091708813473193175872241802),(915,139103322128589),(916,1026919683100868776),(917,9335174030106943537182),(924,601711402980664804413621321863),(925,810742502202146832),(934,80273610948632),(950,2515308503280075497716417898545186),(956,139104932987061),(958,810742502202245148),(965,963870385950048399),(982,1094493471136932041),(984,819735405792378934),(986,864771402066083904),(989,133605831188658),(990,1026926829993549984),(992,1008886590141939808),(993,1135043461848162479),(994,11946803372),(996,1728659),(998,108202661326189092844003375),(1000,1950089428668399638),(1002,133605831188693),(1004,1135006073687965820),(1006,131951798304880),(1009,12986944724889504055321),(1010,133055269912715),(1011,864778000343506977),(1012,9187505493132019638479),(1013,1121523315305357481),(1015,139104865755290),(1064,9335169527061635604652),(1065,1008911873942495263),(1066,767590530032437710360200798258),(1070,9150593966943838666809),(1073,1008905284121591904),(1081,11142342363015744405542),(1087,1026926829926441120),(1105,1982488),(1108,864786793550454801),(1109,86867257516055),(1110,12322934001327489499206),(1111,125359158403281),(1114,2398346975798534291481),(1115,139103322112160),(1116,9150621011627119288416),(1117,3088695),(1119,1458203),(1120,3449209),(1121,299615645461891771489036132384),(1122,1117015867454554321),(1123,1292599621294161976),(1124,3383599),(1126,36574286124867380446691360),(1127,1116971876250738704),(1130,13872496542763753201752),(1132,279803768576604364068803043350),(1133,136354475982937),(1134,1400672816600907808),(1135,36573843430029008950460454),(1136,36574286196931022469922886),(1137,16242229350),(1138,1026940026280878283),(1140,12618036865563303231567),(1141,111526358554691710335696904),(1142,11142297321521979711530),(1143,136354474958935),(1144,11806425149669892284448),(1147,133602676392070),(1150,11437526296992653131814),(1151,1135043461982617785),(1152,118211527385238),(1153,14508844018487257410519054),(1154,14206428078128464511844366),(1155,1364688545775869966),(1156,10551974489564368805902),(1157,139104596893867),(1158,995401079087431744),(1159,1026944424863858842),(1160,1139547611231568050),(1161,932341340871843994),(1162,4543774792309250200229201235263628),(1163,3514721),(1164,14508844018487257410486286),(1165,3481935),(1166,100617327558790),(1167,255041945181199821217651351566),(1169,138548264124550),(1170,2028448957264014187371642338213922),(1171,1026944424931369167),(1173,1139536065151606984),(1174,139102114128026),(1175,133605160050886),(1176,8966144564247706214545),(1179,801725405866311814),(1180,3383607),(1182,1445722008624758840),(1183,240186664156269352916145717279),(1184,9335173999321289203885),(1185,1544765462205054998),(1186,195611453197918226425913270294),(1187,16980418780),(1188,1292580927314640918),(1189,26599578080260235488083990),(1190,3383639),(1191,3088727),(1192,2547999),(1194,106114617548960),(1196,139103523545288),(1197,9150593984536427307062),(1198,1544788004408262688),(1199,9150593972441799458873),(1200,14315123807345938333762),(1201,927839939864977546),(1202,2072805),(1203,1139547611231617208),(1204,1392779),(1205,106115221569709),(1206,16309330098),(1207,1589797059895279630),(1209,10671538318),(1210,7084265876919165763648),(1212,788217356300238987),(1213,96217938968715),(1214,132504104665263),(1215,1139547611231699122),(1217,118208238706835),(1218,14765629579),(1219,29319698112943136232964110),(1220,864757654882017344),(1221,16241639454),(1223,1139547611231748312),(1225,2941271),(1226,26599578080260235488075790),(1227,9150598488137800417440),(1230,1134992875118403645),(1231,19647110820264355939139598),(1233,9298276039463033012434),(1234,14508844000472858901004302),(1235,58337312421501896743944225),(1237,3481969),(1238,84672194363526),(1239,136351858475181),(1240,26297162157928485549760526),(1241,5111736740246034038280858540302368),(1242,115462546604170),(1245,1392691),(1246,417835),(1248,12416622746),(1249,64684246747946395762942106),(1250,2398324455051618361358),(1251,2028404384168011861222355525255174),(1252,2170465435547780508135207559380998),(1254,53801368229771473083162638),(1256,4464580488031405129753),(1257,9298167931629888307354),(1258,136343804387383),(1259,14765670559),(1260,9664700432),(1261,711635265403674654),(1262,13872496542762075086873),(1263,13208332681418425950255),(1264,11843354666614263267366),(1265,11806461178466844147744),(1266,13873054991865252077593),(1270,7084261359569871495198),(1271,1139536064144818376),(1272,16980533461),(1273,188030850195478),(1274,1445686270402904086),(1275,19647258430258388293386262),(1276,1094493471136538771),(1277,14765711507),(1279,9150666047630171045977),(1280,11946770591),(1282,1693488158186602552),(1283,1008859098928046103),(1284,1013416029702013078),(1285,9298280542513306992820),(1286,1080959577744744497),(1287,106114617442449),(1288,136352327213111),(1291,279803768576640410460558196758),(1292,14765605023),(1293,1013428127551529110),(1294,133605092835482),(1295,13577366650333239574576),(1296,3449191),(1297,1026944424931434711),(1298,118211594215559),(1299,8412710711340798935190),(1301,134704738697353),(1302,133605831123122),(1303,1026944424662982860),(1304,968389382498336903),(1305,14508844000472858901004305),(1306,1121521666642092236),(1307,136352328261805),(1308,125359426871496),(1309,13872496542762007986201),(1310,15369437304),(1311,9187577558973267247304),(1313,11437274089914821189654),(1314,1116998822675251360),(1316,11437274089914821238809),(1317,1117016417008984224),(1318,136905573081145),(1319,8412728728488221696160),(1320,133602945089690),(1321,123709823721632),(1322,86867928686625),(1324,963886330949066886),(1325,12987016787981636993041),(1327,133602945056918),(1328,133605160050838),(1330,133605831123098),(1331,12986944727638752886809),(1332,16980541665),(1333,136905573990569),(1334,118211594494102),(1335,6715398548333900587023),(1337,26599578134303431016529942),(1340,255044967790932804961032200217),(1341,14094540954),(1342,10551929440923711389721),(1343,133605831098551),(1344,1013430876196315281),(1345,120960373604556),(1346,16926990841650492131688462),(1347,11806479192865420607517),(1348,130305953980587),(1349,36574286084320138514333728),(1350,15680241428789941633041),(1351,1458335),(1352,34155733486843123370377286),(1353,29319698144468883111936022),(1354,136902151168176),(1355,16443154602),(1356,1292586425275514912),(1357,4464548965583463874585),(1358,279805582297415733729370046486),(1359,1589814654229102662),(1360,29319698112943136233275424),(1363,16926990841650492131721238),(1364,1121529913046376658),(1365,1544752266454679566),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1368,13577312604388730871887),(1369,26599578080272879938953242),(1370,3579060207452397232153),(1371,12987052816778924392473),(1373,16912613392),(1374,116009685147786),(1375,106114684543133),(1376,13577312604388730609711),(1378,819742003734659211),(1380,1589788262728417302),(1381,118761685926023),(1382,968361341394993287),(1383,139104597450925),(1384,66527567487031),(1385,123155906691105),(1386,1950088878576943126),(1388,139104530170069),(1391,1121520017039089872),(1393,123708816728209),(1394,10551929453568162258970),(1395,130307229155533),(1396,13208413754460270772294),(1397,1458333),(1398,139102315061402),(1400,75264635367604908268863694),(1402,1508759207657734176),(1403,29319845686895725909377038),(1404,14094516363),(1406,11437373169657520209951),(1407,11946680477),(1408,100949475365906288218857546),(1409,1139547611231813804),(1412,34156139369260888915304480),(1415,1067478468093370536),(1416,1072082975572320985181528924174),(1419,139104932823221),(1420,12987052816778589241376),(1421,16308953242),(1422,1121529912979284173),(1423,26599578134303431016529945),(1425,12953452601),(1426,12618009843415447429145),(1427,36573216146123571549315086),(1429,15201256648396795215928),(1430,12655605966224877092920),(1433,968361891486376071),(1434,11745312907),(1437,14765670427),(1438,14765670475),(1439,14764630091),(1440,34155991687204313848217632),(1441,67705712670180088998838368),(1444,118211594018951),(1445,827042477460455760500823244872),(1446,8855504605810728960144),(1448,11806353092076122865689),(1449,113263389532314),(1450,132504104468625),(1451,133053122248874),(1455,1139544311555875029),(1456,1139544311555596466),(1458,297137347494716228791800496162),(1459,131957301805227),(1461,1116992769119412278),(1462,139102986543307),(1463,1139544311153189018),(1464,8966135533403448066102),(1466,1950141653927059482),(1467,13624361099),(1468,14765670539),(1469,10551785325185745502233),(1470,15906521293),(1471,9335174031210213744855),(1472,136352328237113),(1473,118211594469399),(1474,123159866687693),(1475,1392799),(1476,1026935627563204762),(1477,134156727763125),(1478,136905506832565),(1479,87971601817742),(1480,75264487577461392254812304),(1481,16980541549),(1482,9335174022963339559112),(1484,1121530462131069129),(1485,9335169523761758757043),(1486,1067478470241165512),(1487,123616834470152191827386402),(1488,10551929453568162258958),(1489,106115221397649),(1490,136902151168160),(1491,134156727894231),(1492,9335169527061635563692),(1494,14094516383),(1496,1392797),(1497,133605831155925),(1498,85771571437601),(1500,12953510048),(1501,74961702841851407526166688),(1502,16308936874),(1503,106114483224721),(1504,16308715667),(1505,15532703509397612847192),(1506,136905506963637),(1507,869295894964723857),(1508,1392787),(1509,117659959222411),(1510,9187577558973266985127),(1512,1139536064144801946),(1513,1103514961828012178),(1514,1085497268139065425),(1515,67707778714526292569571424),(1516,98416425255046),(1517,133605831139506),(1518,133605831139509),(1521,968361891486474387),(1522,1697887849535651862),(1523,968361341193633816),(1524,87971601719435),(1525,73450766964290252902662348),(1526,132504104665261),(1530,139101778206877),(1533,13873054991866326212696),(1534,8486466157489234174016),(1535,125356406571176),(1536,1089992620221554834),(1537,8486511180284925698087),(1538,68917073748281311054004381),(1541,1049465171377447046),(1542,1035947225669755014),(1543,34155069304946488477171729),(1544,927828394320977935),(1545,206716307021912),(1546,13577312602188029493265),(1548,12617969311018801094687),(1549,255035295166715121084143968278),(1550,279805581116675472230868787222),(1551,100949106403997718168330257),(1552,12987070831177165439005),(1554,26296202859679909463449614),(1556,7600923336362504347663),(1558,8412584591307564245127),(1559,68915892971992665942253714),(1561,810742502202261534),(1562,76171477315281164491440278),(1563,7084337941660231131200),(1564,815247750492995727),(1565,864778550032515136),(1566,1654931),(1567,8486466149785069477952),(1568,139104596877450),(1570,1139547059328016539),(1571,9150512881256066572303),(1576,29319845682389375690997777),(1577,1013422626838913172),(1578,9335169525958969835680),(1579,9187505475537685807239),(1580,133605092352135),(1583,1135043453861437527),(1584,10335936651),(1586,139104933011692),(1587,7600878270131204579382),(1588,1859791),(1589,139104597442732),(1590,1139542659536691372),(1591,1932097572630626336),(1592,1121502421430018193),(1593,1116998822675218605),(1594,9298167906338033598497),(1595,7969961829223346978962),(1596,6457072074813548388382),(1597,6494042137350181625991),(1598,1026944424327389329),(1599,16912728094),(1600,9298276039463032750258),(1601,711635268088307742),(1602,12987016787981905813536),(1603,13577348635934797389872),(1607,101716973699244),(1608,1085492868750647441),(1609,111225640025575111036100625),(1610,14765670557),(1611,136902151110825),(1612,8892357587952868196564),(1614,497712046973484638866670493838),(1616,1121523865061171383),(1617,963883576465236046),(1618,1013425378637856907),(1619,75264635318065312367788238),(1620,123159664476249),(1624,9187347845151808798750),(1625,1139543762806513837),(1626,9335061429120404799632),(1627,12147966099),(1628,96217603432582),(1629,14094123101),(1630,1026944420837302426),(1631,8412728725739174199456),(1632,12987016787981637378080),(1633,9298086833846011830353),(1634,133049027928153),(1635,108202698242195238399959087),(1636,9298194954321929101383),(1637,824246703410618515),(1638,7084252339176946802713),(1639,9297870667660967288857),(1641,106115221414045),(1647,819742004003135622),(1649,97318457401482),(1650,16980476129),(1651,8412728726839155613899),(1653,139104395952301),(1654,133605428486346),(1655,711635267551420446),(1656,2170458014557669965520083685212174),(1659,133055269953675),(1661,1026919682631073959),(1664,136902151102633),(1665,1117010367546597430),(1666,13872496542763753201720),(1667,133605160050823),(1670,16308953258),(1671,117659959279639),(1672,133603012305031),(1678,131957301854380),(1682,8855148803289835233310),(1684,95669055742099),(1685,9335147001365910921423),(1686,130307631440010),(1687,133605092581515),(1688,8154411254464099434638),(1689,98967590600728),(1690,98967590600810),(1691,11745468563),(1692,1026919682631098536),(1693,117655865213017),(1695,8486430115490425069607),(1698,1310879),(1700,1035894441594265655),(1701,255032272593907155633241767950),(1702,9150620988537844391975),(1703,1094500068206264470),(1704,133606300901577),(1705,133605092892873),(1706,87421711687819),(1708,12322780866295170981919),(1709,11437373169657520111647),(1710,106114684543121),(1711,8855473083357954695207),(1712,720663361889624199),(1713,16926990787607296603275286),(1714,11806208974138932191257),(1715,927826195768303754),(1716,2398328957001978265617),(1717,1914073827399778318),(1718,133602945114251),(1719,279794095952431733781381193750),(1720,7969961829223347151006),(1721,124806113878154),(1723,10551749296938616569873),(1724,1013416029702013070),(1728,113259832303754),(1730,91278068836016347458822161),(1731,7464674484083645453358037196857361),(1732,788217906391629969),(1734,1237139),(1735,12953313437),(1736,1013428677307007121),(1739,1121529912375124149),(1743,1080950782457413665),(1744,139104933011676),(1746,299615645461932311582263738393),(1750,9335079445721628532881),(1753,139102986584269),(1759,11745337483),(1760,7896026206101379858571),(1762,871584749912597875665628561425),(1766,26296534923593984359268377),(1767,450657930079738895810215215118),(1768,10551893420373096783894),(1769,86441406191725022686732313),(1770,8892357563211104788625),(1771,35365286378642323902906374),(1772,16242032718),(1773,9150404794861318774800),(1775,111225344855148633803726895),(1777,7600923328665922953231),(1778,114912791191690),(1780,792357796324418850233786949664),(1781,279803768724178326555694850080),(1782,123314123386407213708361757),(1783,1585388571379499040),(1784,932332544376094855),(1785,2914887322415409610766),(1786,34456821103982277768069126),(1787,74962145586225525290541256),(1789,106691651544554202632413198),(1791,1022417731935420554),(1792,16913399920),(1793,16308936858),(1794,9150512907648506642489),(1795,824246703410520199),(1798,8265069192108703334433),(1800,1396209346664513558),(1801,9187573050425635963059),(1802,968387730009702535),(1803,1026919682966642856),(1804,38219483530618670629929661365341126678),(1806,16242098262),(1807,118761685377159),(1809,139104597442741),(1814,61357154665405053803905041),(1815,9297807599670978142223),(1816,1139544312495120556),(1817,9335174031759701098680),(1819,6641625096034969722911),(1820,9298276039463033053394),(1821,8855473044873370263623),(1822,86868532928545),(1823,105563720744993),(1825,9298023790048297885727),(1827,1035945570160394329),(1828,123158188081185),(1829,10551749296938616537105),(1830,1135024762163830873),(1831,1024024),(1833,106113543676046),(1835,6789212565475876470904),(1838,12322861933837510909966),(1839,9298167937122211668057),(1840,2064408),(1841,8264843959342521901081),(1844,968372336846889098),(1845,12282405038),(1847,131956832059439),(1852,648554082684100624),(1853,1013428676904624273),(1854,9187505493131415527581),(1855,8855473062466562695215),(1856,824252750724522122),(1857,1008911880251736097),(1858,1094498418939207840),(1859,8855364983771751915550),(1860,9335137996364538454189),(1861,9335079445721964552407),(1862,11807033199941621514272),(1863,8486322008206566809616),(1864,1094500065522024602),(1865,5866771760855215292440),(1866,86441110935733452277014553),(1867,708174244735740868142135894048),(1868,96218744242310),(1869,1013428676904345745),(1870,279798327561762279809043578897),(1871,569488992246759864536675057696),(1875,9335169528161147297974),(1876,16308953227),(1878,7932964730244871307328),(1880,1932092624492609558),(1882,4340945741489597362302450498011150),(1883,4665484102188652763256395961466894),(1885,255039526444008785631066185750),(1887,10551893412126692392977),(1890,9335137963375833579550),(1891,86446092128651529427345434),(1894,864791189852258327),(1896,8412728728488221335697),(1897,1892398),(1900,1008911880117420065),(1901,2398324453952576544793),(1904,13577312604387119996945),(1905,10551929459065653248025),(1907,1302561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546779 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f4021810f0679 0x104c74e86f50e7e 0x228c185811f1126 0x262c01b80ff0906) (w 0x376423489b5013a 0xbc1a68013100e 0x219c0d5853d09e6 0xc2427a878109da)) (q (w 0x2c00480010c26 0xd5c5e98620806f 0xdc2cb80438676 0x13cc01780130016) (w 0xc2c3b040378612 0x184c0098807013b 0x5ac471410f8002 0x4c403893f03fa))) (q (q (w 0x184c18484ed10ce 0x224a08fc0070002 0x47c14381258b2e 0x33dc37c8e1d1316) (w 0x1c0008613006e 0x36340c4410f821e 0x14340688354823f 0xd0c48b86950a16)) (q (w 0x2bf44fb868d1272 0xad404e81110356 0x47c4c5810f0676 0x201c70e8cf70df2) (w 0x219c26d802f0026 0xc2427a878109da 0x27601b80010c26 0x165c51387c90085)))) (q (q (q (w 0x363402140d189e6 0x4c04e80d10b2e 0xc2429e84f3005e 0xcfc32b898a813b) (w 0x34607f80e9022e 0x165c50689a51315 0x34437c80950146 0x1c2cd88e303fa)) (q (w 0x4c40380ff1972 0x13b443381ab005e 0x1fc01b84f50f02 0x43098309013a) (w 0x32c1a1828081a3 0x165c39f898b1126 0x1f1c43a80950146 0x13b443381ab1062))) (q (q (w 0x1fc18484f50f02 0x4c40381fd013a 0x1be2065c0010c26 0x166c47180cb0806) (w 0x27401b802f000e 0x32e06880010c26 0x262c15a89c51145 0x201c06580ab0676)) (q (w 0xbc00086130026 0x30f2055c09d00fe 0x2ac67b86f9080a 0x43098037013a) (w 0xcec4b186f8813b 0x2741e440ab966a 0x346017833a8197 0x1a3448b8cc50a15))))) (q (q (q (q (w 0x219c0d584db11fa 0xad427a878109da 0x31ac2ca88e303fa 0xb2c0f7830917a6) (w 0x2ac00380cb01a2 0x201c0178037013a 0x2ae00086130026 0x2ac44b84b10abd)) (q (w 0x31ac5a987e515f2 0xb2c5e981ef05be 0x27406586f901a2 0x14f418484f3006e) (w 0xbc00980010c26 0x4c184802f0802 0xcec33684d2805f 0x34042cc8ba8806f))) (q (q (w 0x2c3c01b8155048e 0xde3128b5704b6 0x1cfc6ec84170181 0xa7c0c5898b0b3e) (w 0x4cc0a8889304fa 0x1f144be835906b6 0x7bc17182e70676 0x18943118581006e)) (q (w 0x207c009853d0612 0xde0008613005e 0xdc0aa861d1881 0x9c406d409d8612) (w 0x207c19c87c5013a 0x184c1848013005e 0x16c41ac409d8002 0x2f4c16f86211c46)))) (q (q (q (w 0x207c0098153013a 0x43098309005e 0x16c431040ab83de 0xafc17183590086) (w 0x4c055833b1382 0xdc279802f103e 0x10e00086130612 0x1a3470e891714cd)) (q (w 0xc0c17588a3144e 0x1c67181fd06b2 0x165c2cd802111c6 0x3c61e80f107aa) (w 0xcec15a82cb01d2 0x219c27984db100e 0x62c184803709da 0x14f40098b570f7a))) (q (q (w 0x184c017881f0086 0xf442240218002 0x94444984130396 0x1be404e806b1966) (w 0x5440aa83371316 0x62c010813302a6 0x219c0218b570f7a 0x256427884ed09ea)) (q (w 0xbc40f803709b6 0x184c29e83090026 0xc9439140018002 0x3aa40f583230027) (w 0xbf2010c0011a1a 0x1f14010802f87ee 0x860f780011a1a 0xde42b8d3b08f9)))))) (q (q (q (q (q (w 0x34ec3d081970e25 0x225c3b08e8110ae 0xcac40f8a5f0232 0xbc69a8327040a) (w 0x343475480210482 0xbe0008b1b0266 0x1a540a38a870f01 0x65c63286591132)) (q (w 0x440f83351dc6 0xf63b083030266 0xf4021c32905e5 0x140c3d0812110ae) (w 0x34347548b1b1d02 0x62c482403d8002 0x8ec15987bd011e 0x23c2cb884480d7))) (q (q (w 0x276439826d1126 0x23c47881251089 0x27446489070d2a 0x2740cb8760813b) (w 0x21dc035881f0606 0x7dc11d8b1b0266 0x343412d803d14be 0xbc00387c503d2)) (q (w 0x1e82010c0010042 0x458d802102a2 0x344428182fc8043 0x860008ea90042) (w 0x2017cea90a05 0x3434000403d8082 0x1f6419587c28083 0x732035c009048e)))) (q (q (q (w 0x1d1c06280c90876 0x9040038d691bd2 0xd5413e806b04b2 0x401a8303104e) (w 0x1ae3b48ccf18fe 0x10c03581eb0025 0x333c53e86590d2a 0x31fc42f8769028e)) (q (w 0xf407f80210c22 0x48400080090082 0x4e099811b005a 0x240f78d7316c1) (w 0x2c7c390406b8002 0x1e6204ec7250e6a 0x105c1488e9d0dea 0x245446d865f013a))) (q (q (w 0xdc41f484c10a32 0x189471f82610b26 0x11042648147022a 0x28b42cc80e505e6) (w 0x91c13880f314fe 0x2401e80ff0606 0x4cc08d8001006a 0xd602081210026)) (q (w 0xf401a8043146d 0x27629a8b0e806b 0x1ac01a820918ca 0x2c6c02080010026) (w 0x4e000802f0002 0x145c39c85b31365 0x30d45ed84c90c02 0x1c2928a7f0b96))))) (q (q (q (q (w 0x209c10682110322 0x10c3c381d918fe 0x51c0aa815302a2 0x297c01e80210c22) (w 0x8600080131636 0x14dc6868b0f0c49 0x29fc2e5821f0992 0x2c6c0aa81531bfe)) (q (w 0x40098a5f0456 0x1f12009c021007a 0x63c7418a0f177e 0x62c45b8aeb1a8a) (w 0x283c066835c8043 0x5540a8818f1d06 0xbe4b2818b0676 0x29a431285df1739))) (q (q (w 0x259401784ed14a6 0x840c5800115d6 0x1f14507861a8043 0xce412b814702a2) (w 0xbe0c5835d0676 0x172201ac1a50ec1 0x16640ff403d8bb2 0x10e4d38e3e8083)) (q (w 0x1bfa035c00f1b01 0x14ac15b40ab832e 0x3160f78c8e8183 0x18d2065c3730879) (w 0x66c74e40cd833e 0x32e1bb80ca81a3 0x51c72186110681 0xbc5478c7f0676)))) (q (q (q (w 0xe5429240218042 0x11345ed8491005f 0x2b940b9801b01fe 0x36e01080130002) (w 0x201c1a588b50ec1 0x4c40f88990f02 0x1fd2074c1470266 0x165c11c80f18b3e)) (q (w 0x173c22084811992 0x196c36580010a4a 0x5540a9892301b6 0x184440781110266) (w 0x8e2087c01301d2 0x43c2ce80070b2a 0x4ba087c0e90c22 0x341c15c849301aa))) (q (q (w 0x43c332801b0d02 0xd5412783430432 0x3594524810305da 0x42dd87690616) (w 0x51c3c388270042 0x18e432888850fae 0x36c32c86950cb6 0x4c0748611101e)) (q (w 0x4cc0aa81531246 0x17342498a0481d3 0xe12087c44d1a0e 0x14ec100855d11b2) (w 0x19a422180e305e2 0x258433986f30d8a 0x115c6f686a706de 0x4561d2850b09c6))))))) (q (q (q (q (q (q (w 0x17442fc83130ed1 0x317c23e84410b9a 0x1b2c4608001114a 0x54c49180db0cb6) (w 0x466088813302aa 0x13ac5408b3d04cd 0x16242cd860d146a 0x4cc2e785250a8a)) (q (w 0x46e0748001110e 0x1f6421285651991 0x124c6cb860d0a32 0x11242648c190902) (w 0x4444b5811b0882 0x248c06d865b0d96 0x221c099815502a6 0x46e07481190002))) (q (q (w 0x144c4488595113d 0x71c003874703fa 0xce411d87bd0482 0xc0c1968c571ab6) (w 0x19e432d86390236 0x54c49180db0cba 0x464443813302aa 0x3d4492411b81d2)) (q (w 0x138c22b821d074e 0x2c945338131025e 0x1da4726824902d2 0x221c23c89f318ae) (w 0x330208fc8850fae 0x1fac4268e010926 0x1494298859b0b2a 0x401085cf171a)))) (q (q (q (w 0x33240fe80f0824b 0x18343ec85651122 0x306424084931b2e 0x47c4b581250882) (w 0x194408880211ab6 0x1b5c32d86cb0c72 0x54c49180db0cb2 0x51c3c3813302aa)) (q (w 0x21bc07481190002 0x393460c40f18236 0xc0c4b581250882 0x46408d886f01e2) (w 0x196c365847901d2 0x248c06d86590dae 0x3c6099815502a6 0x1a9c34884990641))) (q (q (w 0xb3c0eb86e30dca 0x7f46ad82f10a7e 0xe04422859f000e 0x15941bd888907ae) (w 0x154c2b585db042e 0x365c30686091a6a 0x306424084930746 0x288431c834d0b76)) (q (w 0x36c32d86cb13e6 0x21dc23c81110266 0x46600085f110ea 0x2a042678e2d0e7d) (w 0x33044338a3509d6 0x1fac4228e010926 0x1494298859b0b2a 0x46422085cf171a))))) (q (q (q (q (w 0x196436b802112d6 0x5540a9892301b6 0x3c430888770266 0x308208cc0e90002) (w 0x1cfc0e388671952 0x22242ca8e010a26 0x1ef4120800703fa 0x315c6ad83390476)) (q (w 0x8408c8303065a 0x196c31c847901d2 0x196436b865d0cf2 0x5540a9892301b6) (w 0x18443c088770266 0x173208cc14701e2 0x1d842208a3b0ba2 0x225c23c8001006e))) (q (q (w 0x46444b8ad10222 0x230436580f10c22 0x248c09980db0cb6 0x375a01bc15502a6) (w 0x356c57e85f90046 0xdc19d40f180b6 0x2f6a01bc0130be6 0x219a08cc00101e6)) (q (w 0x3fc70084b511b2 0x12442ca85ef108a 0xe5424984710b36 0x338c4918a971a0e) (w 0x1734010815502a6 0x45ed8525089a 0xdc00d8119000e 0x23fc1ac411b8026)))) (q (q (q (w 0x1b5c6108867096a 0x36c24984710cb2 0x46c3c089231a0e 0x4cc0aa814702a6) (w 0x17342f980210676 0x4c01b801b089a 0x219a08dc8990002 0x28bc44b8a11119a)) (q (w 0x11d45f584930962 0x3a453d84d309b6 0x25b42f980210236 0x17342e88bdb0a4a) (w 0x4c01b801b089a 0x236470040e98002 0x229425a859510de 0x2304426876913ba))) (q (q (w 0x124432d859b01fe 0x341c1ca80db0926 0x4cc0aa81531246 0x184408c833b000e) (w 0x173429285d101d2 0xdc00d844d17b6 0x4c2f980210002 0x225c30888a4806f)) (q (w 0xdc5478c7e81d3 0x119406a83ba806f 0x277409782ed05aa 0x195425181070626) (w 0x253438786d10d1e 0x46e596847c8233 0x7f408fc55513a1 0x4ee3478afc824b)))))) (q (q (q (q (q (w 0x1f120b5c49d1199 0x4c1ac859d135e 0x431d85250bb2 0x95c6b9418f806e) (w 0xce419d806f031e 0xe5c058803e831f 0x164c1ac83710466 0x167c6168279040e)) (q (w 0x27469687c50b32 0x3bc31281db04b6 0x2a3c009818f0f76 0xce419d806f12ca) (w 0xdc23c863b0bc2 0x2d9c19f406f8002 0x188c63284c907da 0x17644c785250ac2))) (q (q (w 0x27601b800112fe 0x188c0c7c4c90675 0x76645f8ae483af 0x120436881eb8cc2) (w 0x1674447838103eb 0x212a0fdc1110882 0x1d9a0fdc1fb0b3e 0x35342cb889d0bba)) (q (w 0x20940fd80070b36 0x1e9c009880d00de 0x124c04e8021151e 0x16544e6889c83ff) (w 0x23c4d88381111e 0x1c40688250882 0x80c0ff884a8407 0x2743d3880d03f6)))) (q (q (q (w 0x2a3c01080130926 0x22fc539409d80de 0x20340ffc11103f7 0x2a3c01080130f4e) (w 0x1fea04ec09d0882 0x42e0ff88090216 0x30a460c81111555 0x3192085c10b0fee)) (q (w 0x158c1bd862307da 0x17640eb42038bb2 0x27604e8001006e 0x14940ebc59b1505) (w 0xdc400085cf040f 0x3342cd884a8413 0x21b444e859d000e 0x82426d84ed0b2a))) (q (q (w 0x244444087d3106e 0x42e78525006e 0x177c6d9837a841b 0x220c4ac85cd042f) (w 0x401b809d1222 0x21b406680068437 0x2a0c26d84ed0b3a 0x209454787a7113a)) (q (w 0x22043e9883700de 0x173c29280371222 0x86c1b88001013a 0x2742e7858907e6) (w 0x31a42e7421b8002 0x86c4258001043b 0x401b809d1222 0x13b40b58798813b))))) (q (q (q (q (w 0x85c01b421b89b6 0x85e00085cd0a6e 0x2e02118c9ed0f1d 0xb4406042438026) (w 0x17dc2fc8351075a 0x9fc14388c10d2a 0x309432d865903a2 0x23c6e88945133e)) (q (w 0x7ac38c42538222 0x85c1b88a8283d7 0x9fc060421787e6 0x1fdc03c80cd062e) (w 0x304c2fa87f90f5e 0x1b6433088c11742 0x1274038808f0dc2 0x1e62f8895f0462))) (q (q (w 0x5ac3ff8253102d 0x167400380790436 0x136c4ac84ed073e 0x173c2928539042e) (w 0x42e685d10a6e 0x2a3c01b80210026 0x63c03cc09d00de 0x14bc16e870c8183)) (q (w 0x267c1298351049e 0x25140fc81d1011e 0x4446e886590d2a 0x3c60788ba0831f) (w 0x2534330868f0e1e 0x262423e8a730da2 0x44400085bb1022 0x199c295845e83f3)))) (q (q (q (w 0x63c100866f0d3e 0xb444a3837b07ae 0xd4401583810432 0x356c57e848106aa) (w 0x230431c86cb0d2a 0x18540ec865b0cb2 0x7fc25084970222 0x7e40ff84a30eaa)) (q (w 0x1bc01b80210b76 0x1e42248441013a 0x11ea015c0c10002 0x63e2f88b6b165a) (w 0x1a0fcc5951011 0xfcc2ca859d0216 0xe0440285f116d6 0x84009802b031e))) (q (q (w 0x2740378a8f006e 0xae06080790882 0x11e401b807b0235 0x30403c8441013a) (w 0x17c40098b6b0026 0x4cc26a410b813a 0x19841638ae507aa 0x120404786d1000e)) (q (w 0x11041f980211362 0xac1b880c100f2 0x3b4a0c7c10b0222 0x205c4ff88b904a6) (w 0x80624e85f108f2 0x16740fb8945000d 0x34444542178aa2 0x10dc10b8c3f0e7a)))))))) (q (q (q (q (q (q (q (w 0x11e42a982010a32 0xe041be84930222 0x8040f585f68403 0x188c2e885c3031e) (w 0x1bc01b80210002 0xac0608079013a 0x1654432418f8216 0x63c64c81f50702)) (q (w 0x1e422484410042 0xac1ba80c10002 0x1274249810b0222 0x8408581ff013a) (w 0x46a015c0790882 0x1e3c67784411156 0x2a3c01b80130056 0x2e040608079013a))) (q (q (w 0x2742f8806f0026 0x1e669585188057 0x17e42fa83110229 0x196446086390dae) (w 0x2b9455980170cb6 0x17443b981330f6a 0x173464a84d316f2 0x204401085bb0882)) (q (w 0x4c3fb81111032 0x1bc229809d093a 0x110410e40c18002 0x127436b894d1832) (w 0x426d890d00e2 0x27401b86150042 0xac40980130fee 0x124c463410b80de)))) (q (q (q (w 0x4cc03c8ae51702 0x173426988170ba2 0x8400084410182 0x1fdc04e85f1006e) (w 0xac409881b0026 0x7ea060c10b00de 0x4c3fb81110042 0x205a060c0c100de)) (q (w 0x304249849d00f2 0x440d88130216 0xac04e806f006e 0x42e29d83848183) (w 0x42e08580e30901 0x1c2c33f845f0572 0x78431b862f0d4a 0xd5416883470432))) (q (q (w 0x2304365869506a2 0x1dec32d8659002e 0x2b941468d630f82 0xcec0998155028e) (w 0x1efc4ad895f0222 0x16ec009807910c2 0x11e401b86150042 0x30401585f100de)) (q (w 0x274250849d0926 0x251c3ab800108a6 0xac04e80370946 0x4565fd85ca802f) (w 0x46e26981331d8d 0x46c220807b08f9 0x2e0423c8b2d02be 0xdc0108013002e))))) (q (q (q (q (w 0x2742f8806f151e 0x201408a8808802f 0x42cd85970a4a 0x1c436c88c10026) (w 0x4c3fd895b0ffe 0x2742f884790042 0x5c27684db0056 0x1a3c078407b806e)) (q (w 0x894368882d0cc2 0x13242638c1914e6 0x17e42e885cd0882 0x13b401080010b76) (w 0xc340888037002e 0x3c604e80c100f6 0x11fc02d80251be9 0x2e845728afd13e6))) (q (q (w 0x1984347894d06a2 0x3c438c870f0d3a 0x11e401080010b76 0x30403d830d0222) (w 0x8c06f4025813a 0x356c57e834300b6 0x1a3c1a88ba115ca 0x762011c69d0cc2)) (q (w 0x42a078c07b0042 0x19fc22f82b90006 0x18dc31786a50e16 0x864168834703c2) (w 0x356c57e835106aa 0x196c32c86390d2a 0x1c64078830d0222 0x1efc3bd80230da2)))) (q (q (q (w 0x12742508861105a 0x8400085bb004a 0x13d4276802b0c2a 0x1ec1868037002e) (w 0xd42001c09d0182 0xd0c16a853b13c2 0x110402e85d70052 0x173433486c30e12)) (q (w 0x17444b086a709ce 0x17e41ed84610752 0x1c64038850f0bf6 0x42dd86d10dc2) (w 0xac01b86150042 0x1e6c3c987910f1e 0x2a3c03780030462 0x5e04e849d0026))) (q (q (w 0x18dc36081d5083d 0xf6c6f68667173e 0x165c3d1402389be 0x1c428780230836) (w 0x1e543cd87930f12 0x14a447e4023893a 0x11f4014810d0a76 0x1acc2de8441074a)) (q (w 0x88c2e886370b9a 0x253446085fb0bf2 0xd0c01186d70db2 0x1e6c3c4878f0002) (w 0x93c347849d0056 0x5c34e835106aa 0x27400182310f22 0x840098a8f00de)))))) (q (q (q (q (q (w 0x1c46187a2802f 0x166c3cf859f0b2e 0x1e6427680790926 0x1e54575876b002e) (w 0xc3ce87910462 0x8400980010056 0x2740378a8f006e 0x5540a981de8007)) (q (w 0x36c0b980ff1a9e 0x54c1ca81de802f 0x3fc6a7849102aa 0x17e438c866102e6) (w 0x2f6c2e685250ba2 0x6c4b68021089a 0x8e00080130006 0x27bc1e880e703bd))) (q (q (w 0x14941c68beb17a2 0x2f6c683892f091a 0x25b401b871f089a 0x400980030036) (w 0x8e0118493004b 0xa61a685f10485 0x12440aa83950d25 0x1d2a015c44d1a9e)) (q (w 0x86431880d5025e 0x195424982ef05da 0x1763cd87890d1e 0x3fc6a781530055) (w 0x16ec547878f00ba 0xd0c1a3869d06aa 0x17442fc8a8b0e32 0x942e685250926)))) (q (q (q (w 0x25b4010844d17b6 0x400980030036 0x1dc2011c0290046 0x1984575876b002e) (w 0x124c2e885f90e32 0x11345ed80250b9a 0xc00d896d0042 0x2a3c01480010026)) (q (w 0x26bc4b540178046 0x14942ce87c50043 0x4c001801b17b6 0x2e0408740238002) (w 0x1ed406d865b1182 0xcec3c8815502a6 0x4001801b151e 0x4c2f880230fee))) (q (q (w 0x9343124017802e 0x25b438f8ced0412 0x4c001801b089a 0x75a012c0370002) (w 0xa62268ced16da 0x1e9c10689590049 0x8c412896d151e 0xc00d844d1222)) (q (w 0x5c00080370026 0x71428d4013917e 0x5440df890e802f 0x964b28bfe8047) (w 0x28f472b8cfb05f5 0xae17983290be2 0x8b201bce2f0f51 0x3fc09982fd1636))))) (q (q (q (q (w 0xca40bb81750112 0x1d04041818b05e6 0x6fc3d182b3038e 0xac6b68a0a80bb) (w 0xf2473580150a96 0x84410582b307e6 0xbcc1948089041e 0xaa00acbb9038e)) (q (w 0x11c45c885ed12d6 0x83c10586071942 0x1be17983290112 0x18f437d8c1500b9) (w 0x7dc135867b1192 0x30440378553002a 0xca4044820f000e 0x2ee40df81c705e6))) (q (q (w 0xbca00ac2b307e6 0x9f400a405d952a 0x9bc1e7401580ba 0x339200ac01505e6) (w 0x8a42f2802b04be 0xca402e8089179a 0x1832015c2f3002a 0x2d3431285150a96)) (q (w 0x2e94114820f038e 0x5417983290112 0xbcc19483590056 0x39ac70b8968802b) (w 0x8a42f88a3d04e6 0xbcc02e83290112 0x385c5e48211014a 0x28f400a82731cd6)))) (q (q (q (w 0xca404482290be2 0x9cc2d0805d05e6 0xacc1f9805d0112 0x1d1a00ac2f30652) (w 0x23c04287a90376 0xca42ca85e68057 0x54150801505e6 0x17c451e82a700a6)) (q (w 0x54179832906f2 0x151a00ac2f3152a 0x398c3ad40538bb6 0x2adc3d3405d8c06) (w 0xb242e7406f8f32 0xb3c06f407988a2 0x1e9a03dc2f105de 0xc3444e409d8462))) (q (q (w 0x2082052c8091042 0x207441287531b4a 0x1d6a060c8171026 0x1f12055c7ff0156) (w 0x24e459540d5856a 0x136206dc8fd061a 0x209a073c4d51802 0x112400040f18c22)) (q (w 0x1a341be8eb08217 0x45631180f0821f 0x1d7a08dc1510309 0x38ec4234153820e) (w 0x2014088879e82bf 0x11f40a98804831f 0x104c409415391d2 0x319c0c741d59042))))))) (q (q (q (q (q (q (w 0x1ba423e847b1832 0x321c425418f88f6 0x75e2d584131086 0x142c287840f09b9) (w 0x44c08689c683b3 0x171c64a410d8622 0x4c71f84ed14d2 0x62c50781138002)) (q (w 0x7ae0a38cbc83c3 0xb5a0fac2790679 0x174a0fdc4fd086e 0x62c63f8a0f03c2) (w 0x7fe160800083c3 0x10ac63e843b0195 0x32e5718cbf145e 0x8063d389db0f1d))) (q (q (w 0x225a104cd030935 0x82e40f880713c6 0x882106cc7d0e41 0x11fa028c2ab00a2) (w 0x1d2c3cb84a30232 0x29aa107c78f1a1e 0xad400942118bb2 0x86600a8a44842f)) (q (w 0x4a10dc4171dc1 0x19a4327421d866e 0xb4c02380f9070a 0x1944097813108b6) (w 0x5dc593865b01c6 0x194409840478946 0x5dc023865b003e 0xc4c25181030e36)))) (q (q (q (w 0x62c6a287e6808f 0xcf416087bc81c7 0xb0400940f98676 0x23ac2d642218002) (w 0x2b62111c3ad075e 0x6ac3a942298a02 0x1dea116c7490eb6 0xa343cc42318346)) (q (w 0x15f43e642438ffe 0x1ae431f8a2104da 0x2862126c1fd0d7e 0xf14127c611121a) (w 0xe0412683ff183e 0x22a46fd850c849b 0x1ed2129c2650352 0x94c39780970122))) (q (q (w 0x75426d87731042 0x93c50c8bf50b2a 0xb241e283f300fe 0x184441380010026) (w 0x124c4b38824849f 0xc0c36b850b00e2 0x94e5d08c250cb2 0x207a12ccb8105d9)) (q (w 0x3a0c1294115822a 0x93c40e42538f22 0x25d403f8c51049a 0x244003872f1db2) (w 0x13b427a8253186e 0x205408a84db121a 0x171c50e88270fee 0x4c30882b5058a))))) (q (q (q (q (w 0x1b4007807f103e 0x28d425e411580d2 0x2e3a126c5d912ce 0x2127c1411ac2) (w 0x96e1f9825381ca 0x17e142808100bd 0x1e8a12fcce30631 0x98a130c7410102)) (q (w 0x2131c35504fa 0xb140094267889a 0x2fa436a426f8002 0xa0671c8aca84e7) (w 0x602061c0c311e1 0xe6a09ec13d0122 0x6d409e41818766 0xdec0298488827b))) (q (q (w 0x274443640538962 0x32a145c7ff0eb6 0xad438d40cb8386 0x25bc33b428f8626) (w 0x2a0451a42918512 0x18ac32042a38a36 0xe0424e847e855f 0xf1426d8af68567)) (q (w 0x133a15bc4d909a6 0x19641e286d71bde 0xadc09981750d76 0xae65448624856f) (w 0x51215dc31305dd 0x2e428741458946 0x13b464c40b98262 0xafe27684d4857b)))) (q (q (q (w 0x3a9a160c49f11b1 0x1b1c6d942c3802a 0x28bc0098221058a 0x1da4259875d1256) (w 0xaf4165c0011c9e 0x41215ece610eba 0xaf427b842906ee 0x2082c2cb1cc2)) (q (w 0x1d3215ec2cb13f2 0x5440c482bd1c3e 0x215ecbe70596 0xb4619e82cd9a5e) (w 0xaf615e814d829a 0x3982169cd531471 0x111c6b842d589da 0xfcc21280e50e3e))) (q (q (w 0xb5428c82bd0eba 0x34410640e58596 0x12346b880ff0e3e 0x1d4c08287630eba) (w 0x1d5c28c82bd0e96 0xb546d08b8101ca 0x149c00940d18596 0xb546d080d10c46)) (q (w 0x18945738b6681a3 0xb2c08280d11a1a 0x346730800105aa 0x164c63b8c450041) (w 0x1fbc27689fb15ce 0xb2c308876919ca 0x5b40688015020a 0xb4c30740218ec2)))))) (q (q (q (q (q (w 0x6fc28f851b0eba 0x34416580210e96 0x843a581bf18aa 0x860688015020a) (w 0x18946d08ae706ad 0x41416584ed002a 0x86730802101a2 0x35545998be30e99)) (q (w 0x4165e5813c81cb 0x4f67038ccb1d25 0xd3411681410c51 0x836050875b14aa) (w 0x93c1068d670e99 0x60c050813d020a 0x1d6c52a81410316 0x8b4072834d045a))) (q (q (w 0x62c1a680a114aa 0x13d40b340a18eb6 0x4f65ed8000820b 0x83617382ab1c6d) (w 0x13d45d1835d0c46 0x8341ae422d8316 0x3943a5818b06b6 0x1d6c05087530316)) (q (w 0x183c2268b8a841b 0x1d6c072874b045a 0x2843a9818b041a 0x31c471b835c841b) (w 0x541068a450316 0x1d4c0c580e50e96 0x183a072c75b0142 0x1840368105143a)))) (q (q (q (w 0x260c72981410e9a 0x1d4c0728ad3049e 0x1d32072c18b0142 0x2ed45f48b331306) (w 0x1d6c0c580e50c06 0x164c1b88df681cb 0x83610787a6820b 0x1cb2107c01b0702)) (q (w 0x83c38d8b6b02e2 0x373c75b8eb50132 0x1a415a88f71a1e 0x7d419c813302f6) (w 0x16ec00d807f04f2 0x1a62ce859f0316 0xfc2c98371072d 0x3bc3dd81e30c4a))) (q (q (w 0x5c610f8025066e 0x373c38d8b6b1329 0x20c3fd417b8036 0x20c42541f58e5a) (w 0x341472340838e8a 0x11fc46d808305b6 0x1a3449c86cf0e1e 0x6c0bd81f515fa)) (q (w 0x83400a8d0f0316 0xfc1be8397193a 0x5c419d82b511ee 0x62c18185bb0162) (w 0x174430a801506ba 0x8cc1158c6b0bb2 0x20e1ac821f004a 0x26d20b8c1710311))))) (q (q (q (q (w 0x5c40bc833b0a4e 0x1a413d82450106 0x942ec822b0466 0xd64181861518d6) (w 0x87c2cc859f06ba 0x1a600a859d01e6 0x20e6d084c90079 0x5c626485c70c45)) (q (w 0x90419e8083135d 0xd6400a80f300d2 0xa4c718802480d3 0x403482a10532) (w 0x95c2ec8c7280d3 0x2912041c0151216 0x541ad835d1282 0x2d34639417983de))) (q (q (w 0x7a400a86251b42 0x5e40e384ed02f7 0x54291800100d2 0x1d146e2886c841b) (w 0x5745c381ca841f 0xd645f682a502f6 0xcf40bc820d00d2 0x2d920bdc0010106)) (q (w 0x1e243b580f5044e 0x3a5c09781311562 0x198432a89ab14fa 0x373c75a86e10db6) (w 0xfc249807f0a16 0x153c1cf804f0c0a 0x166c0ef82030a9a 0x25940aa84f112b2)))) (q (q (q (w 0x136c2f88bc90492 0x1c29c8c650b02 0x72c68780b100d2 0x17642928b8702ba) (w 0xde46d08171007a 0x4cc0f481ef0666 0x5ec181820d067a 0xce415a81790316)) (q (w 0x5400d80010106 0x5ec1818b870486 0xce40c58133056a 0x8340418179067a) (w 0x13e00a801b0002 0x32d2041c3791606 0x9464b82ab09da 0x545ab87bd009e))) (q (q (w 0x31ac2f289650106 0x31aa0aec379009e 0x34a45e9417186f2 0x17945ab8a8f02f3) (w 0x1a400a815d02e2 0x1f120aec083009e 0x2d5c0bc804f00d2 0x20c0ae8623162e)) (q (w 0x20e0278069002a 0x2a120aec0150d41 0x1cf20b8c919137a 0x1c843a28e8f023e) (w 0x35220bcc2610102 0x26940b88d4d03fa 0x4943cf417182f2 0x1d2c3c787a30f4e))))))))) (q (q (q (q (q (q (q (q (w 0x18e41818d5a82f7 0x39fc32d835903fa 0x5e40b8817704fa 0x2e4a0b8c01502f6) (w 0x17d42d381798ba2 0x196c32e88c11356 0x20140bb85550512 0x29bc406872d1012)) (q (w 0x343c0bd817116d6 0x5740c581bf000e 0x5404180690036 0x5c62cb87fa82bb) (w 0x1d4440289950702 0x20c00d8b6b14de 0x54034818b02ba 0x8ec31c8e108407))) (q (q (w 0x7f40bb862d0cb6 0x8342cb8c10841b 0xc4c06a871a845b 0x223c39e875f0102) (w 0x20c0278203045a 0x1a4003818b02ba 0x80e00a81bf1a1e 0x1b3c23f85970dd1)) (q (w 0x128c0fe82ef0d1a 0x1e3c762879f0402 0x1c68782030e96 0x13c034801b037e) (w 0x5760ae80150106 0xd6c062c0c51489 0x1a400a815d0403 0x31b4522415d8106)))) (q (q (q (w 0x5740e38b5506b6 0x576041804f002a 0x20c03480150401 0x1d5c69f811e8407) (w 0x211c3fd88431096 0x8b61718c6a823f 0x219443485550515 0x136212bc86d1806)) (q (w 0x5cc099833d0d92 0x98628586e10cc2 0x98426d8d1d0c49 0x62c46d8c6b0a4e) (w 0x57412b804f0406 0x1a4003817b1a1e 0x1f1400a801b0106 0x91a0bdc069009e))) (q (q (w 0x5445c3822507a6 0x80c0c588db009e 0x574034800704ae 0x5ec00a801b0106) (w 0x2e1c0f3824684c3 0x1d8c08388088517 0x1c84649875e8543 0x324c39642bd8ece)) (q (w 0xaf4083880d100a 0x98407f828a8597 0x9860bd8069009e 0x75a165c2cb0541) (w 0x223c73f89dd02f2 0x57c1c082bd100a 0x26ac46082cb1526 0xe6428786db0db2))))) (q (q (q (q (w 0x5ec0dd8261023e 0x5400d800704ae 0x20c101818b11b6 0x1d5a08fc06902ba) (w 0x1adc60f815f8516 0x62c027850f0dae 0x343c0dd872101fe 0x236c10180070ebe)) (q (w 0x5400d815d0106 0x10540af417980d2 0x1a4027872102f2 0x5468781bb01fe) (w 0xa2c3fd415f8406 0x54027841502f3 0x307c0bc417b80d2 0x5ec28786d70d6e))) (q (q (w 0x57c08388050e5a 0x236c003818b009e 0x1a400d815d0106 0x5468781bb01fe) (w 0x281c3ff415f8406 0x57400a801b02be 0x23b405a868882bf 0x1f1443382b51392)) (q (w 0x1dec39b80f5008a 0x1a44b281b70376 0x20b44308865009e 0x1ffc1898131025e) (w 0x1160c5886d002a 0x8ec320804911d9 0x16c040833d0c56 0x1e646b1820d0266)))) (q (q (q (w 0x35c1d3801f008a 0x4bc098847f08fa 0x1a3433c86530d9e 0x1d6c18982ef0d16) (w 0x21943df882d0ffe 0x1c0c5886d1806 0x57404188db0406 0x57c03480150036)) (q (w 0x1162cb811e803f 0x4dc48b8ded0a15 0x155c1778d630d1a 0x2744189808d0eee) (w 0x1edc41f820d0382 0x1ccc421884b1052 0x62c02287951a7e 0x20c46d8203000e))) (q (q (w 0x1a400a801b02ba 0x9aa024c01f02be 0x19e432989170172 0xc4c177868b0d1a) (w 0x2d60fe820d1d8a 0x245c09880b70a1d 0xc4c177868d0ca6 0x7f405a80811d8a)) (q (w 0x2040238994816b 0x55c05a879f111e 0x13c02480b30396 0x80c08f80070316) (w 0x6c0ae808311b6 0x7c0af8069002a 0xc4c06a8a84808f 0x1c3cf888f011e)))))) (q (q (q (q (q (w 0xbbc1898ec48093 0x1b44330868f1d2a 0x1240fe838108fe 0x1c0c5804f008e) (w 0x20c46d8203023e 0x1a400a801b02ba 0x307c467404782be 0x1b34347891b05de)) (q (w 0x7f41c0847f0da2 0xc4c2cb884a8093 0x17e426d86fc8167 0x1c3c2cb884b0a16) (w 0xbbc3468939122e 0x62c0fe80490166 0x20c46d811f000e 0x1a400a801b02ba))) (q (q (w 0x11c0dd801f02be 0xb6437040b38406 0x210c20a850f0f8a 0x223c39e83130b2e) (w 0x13c02381bb0166 0x236c101811f0316 0x57c034815d0106 0x165c3ab4047803e)) (q (w 0x57c0dd80490167 0x1c023875f003e 0x20c46d8203023e 0x1a400a801b02ba) (w 0x83404780b28093 0x11c3af80490e96 0x80c08f80070316 0x1fea023c15f00d2)))) (q (q (q (w 0x1c3c7804514f2 0x7c034801b11b6 0x20143a8808302ba 0x2a4a022c015008e) (w 0x1cb40b88381082a 0x11c40280450376 0x62c08f815f003e 0x6c0ae88db0406)) (q (w 0x2ea200fc0150106 0x7a022c7c5045a 0x11e00a87fb0b36 0x1f1463585271759) (w 0x1adc72e83c50b2a 0x1ffc20a850f0dae 0x2dac00f804f037e 0x1f6c04280830036))) (q (q (w 0x62c0238069002a 0x143c1ec87fe8093 0x2ce22083c507ea 0x2cc1fd841703f1) (w 0x197432c891b0dae 0x1e3c75f8995164e 0x7c0c580491a1e 0x20c406801b16d6)) (q (w 0x543ed80850ea2 0x1cb4100804700d2 0x1260418069002a 0x29145aa86450089) (w 0x1a400a8083009e 0x23640fc40b38092 0x6ec3ff8d0f0f1e 0x124059818b038e))))) (q (q (q (q (w 0x6c5b587db008e 0x7c0418069002a 0xbb40878550808f 0x31ac42882b50b8a) (w 0x8d42ca83030f8a 0x12615583590456 0x12401286450001 0x71c0dd88db1a1e)) (q (w 0x1a4041801f008e 0x9602780150036 0x3392023c595003d 0x31ac02285df020a) (w 0x1a40238083009e 0x5444e18b86808b 0x34946088cf08093 0x1e343cc87a10f2a))) (q (q (w 0x236c2cd83990092 0x7c00a804f00d2 0x20c02280250316 0x5b4032401f808e) (w 0x1a40128045003e 0x54062401f8106 0x1a400f835b0106 0x44404082f4803f)) (q (w 0x963ff8c030e6e 0x11668781030041 0x227c44882891a95 0x13b426940478102) (w 0x13e2e780008093 0x13a032c33317d9 0x2b52041c4410a42 0xac45e340b3856a)))) (q (q (q (w 0x2de0a7866a816b 0x4c05cc8f70001 0x7aa062c00f0016 0x184444440d5838a) (w 0xa741c08cc901af 0x62c4aa8852820b 0x2860508752821f 0x1c9209bc1e115a5)) (q (w 0x66c3a541579cf2 0x1d1a0abc157035a 0x320c3d3415d8c22 0x5c62e4800082bf) (w 0x20bcc5cd0001 0x1764000417b8b8a 0x6b62ef80008337 0x11520dbc4470001))) (q (q (w 0x171c00041d78b76 0x7e6162800083c3 0x2100c5db0001 0x287400042038592) (w 0x8b653280008457 0x211ac9a30001 0x2d7c0004261963a 0xac63ea80008517)) (q (w 0x215ec92f0001 0x2dbc00042c596fe 0xb2e5d980008593 0x216ac7ad0001) (w 0x2f7400042d793e2 0xb865e2800085b7 0x2171cb710001 0x25fc00042e79782))))))) (q (q (q (q (q (q (w 0xbd6640800085e7 0x217ccd070001 0x319400042fb974e 0xbfe299800085fb) (w 0x2184cd530001 0x87c00043179a9e 0x4ae0958000843f 0x218ccd510001)) (q (w 0x114c000431b9b42 0xc867428000863f 0x2191ce130001 0x3bc00043278842) (w 0xca6676800081df 0x2199ce910001 0x27c000433597d6 0xcfe5288000813f))) (q (q (w 0x201ec03d0001 0x24c40004341931e 0x10602080008687 0x2014c0290001) (w 0x2aa400043478b76 0x39e2dd80e68697 0x207cc0f90001 0x1e400042118422)) (q (w 0x8a6114800080f3 0x2126c24d0001 0x2ef4000434f9c06 0x14e029800086af) (w 0x208ac1150001 0xa04000436d94c2 0xdd669580008503 0x21bbcc590001)))) (q (q (q (w 0x376c397400185a6 0xb9c74c833c85a7 0xdfe13389b485cf 0x2a821c2cb331685) (w 0x6fc5c043878826 0xdec1f581668713 0x59c239816482cf 0x50427785790a3a)) (q (w 0x35743fb41658372 0x59e0cc81b10f1e 0x17c3fd84230e59 0x143c3fb86e1019a) (w 0xc240c9801f12b6 0x13c427a89590ee2 0x200c3fc87af1002 0x17cc26d85070812))) (q (q (w 0xc5c687405f9012 0x5d4066c0ff0266 0x1e3c401808f1ba2 0x136c28686e10cc2) (w 0x10b402f41938812 0x64e3c781930ff6 0x29bc6bb80cd02ed 0x99440181930e5a)) (q (w 0x143437086610f1e 0x1cb2066c40909b6 0x67c0ce87f716aa 0x1e3c066805f0316) (w 0x25641de834080bf 0x200c457805f0be6 0x1ffc27685f280bf 0x2a6202fc05f019b))))) (q (q (q (q (w 0x1d420c9cdd3093e 0xd720c6c78f031a 0x3b9c0c6419d8316 0x25c3d8418d8ee2) (w 0x5943c743918122 0x200c3a887f7032e 0x63440180d5031a 0x62c277851a82cb)) (q (w 0x59a1ccc165031a 0x1fdc0d7872d0986 0x1d441cc87ff0362 0x1fdc55f878e82cf) (w 0x1d440c681b10332 0x394c05f81608733 0x1e3c66982e50282 0x6641cc87f70e5a))) (q (q (w 0x62c3ff81b1035e 0x2fe0b38751031a 0x146a0b3c1411979 0x63405f84ef02ca) (w 0x6e40b340bf8316 0x1fa4602851a82cb 0x3e20b3c1c51cfa 0x2e1c42a40f98382)) (q (w 0x1a540018939056a 0xba440b895f04c6 0x9ac0408790831b 0x1bc42ae81fd170e) (w 0x20643d986630bea 0xb4c183863f1182 0x1b8436c830d0622 0x63424e807102d6)))) (q (q (q (w 0x63617480070492 0x44451985951a99 0x6343a28b870f4e 0x3b6400386210ba2) (w 0xa9c14b8e1704ba 0xba42d1827d0552 0x16340f881e903de 0xe7c27684f509b6)) (q (w 0x1054142891e831b 0x6be4258745188e 0x1bb436781690ecd 0x10e42dc8553198e) (w 0x212c1c08825035e 0x21b43f9888f00ca 0xba400d81e903de 0x16342ca85990b2e))) (q (q (w 0x6be174834880cb 0x15ec2a98bd507f1 0x246c37587cd0a82 0xc15a82eb0d16) (w 0x20f460188650702 0x716174895f10ce 0x245c2dc84090a11 0x23f446f868d0aa6)) (q (w 0x15f440f425d861a 0x1f34086808b04da 0x1a3c373830705e2 0x1b8436b816b0c7e) (w 0x38c31080710ba2 0x97440c88110f66 0x136c1248003056a 0x1c0fe849d09ea)))))) (q (q (q (q (q (w 0x22e1c0858d0b32 0x38e0b585d1159d 0x38a086ce051c1a 0x1dfc40e830d0356) (w 0x1c0e2810d0116 0x16642ca8065035e 0xba400d818d0b2e 0x13b427a84db0b1a)) (q (w 0x3a32032c1f112b2 0x2e1c70c89d513ea 0x9f41548e171db2 0x165c2cc82b5000e) (w 0x165407f8e890b72 0x289c18c8309027a 0x25642c4806504ce 0x7c40f481ef05d2))) (q (q (w 0x13cc27684f50b1a 0x1962c682fd19d6 0x7a045c4ed0635 0x180c3cc40e38212) (w 0xb94008405d80ba 0x4361ae835b045e 0x2f8c6aa8b330f69 0x45e08b8bd6831b)) (q (w 0x205a0d7c1b10461 0x6be05081af199a 0x2ccc5f489830f81 0x1cec0d4877c838b) (w 0x30bc1668ce28353 0xc0c5c08359067a 0x28bc40687ff119a 0xb6c05f84930962)))) (q (q (q (w 0x4f410182fb0ba2 0x136c53d85251006 0x322118c26709a6 0x1054404872d1baa) (w 0x1432124c8030826 0x33405f8249153e 0xee43fd806d00ce 0xaf416a87b106fa)) (q (w 0xf14184823105f2 0x8ac53d837b09b6 0xb6c133822d09a6 0x200c292813d0406) (w 0x28bc393823480cf 0x3361658267096a 0x165c32d8bc31011 0x15444028a8302e6))) (q (q (w 0x203433884c50632 0x3fc2e880bf007a 0xaf406682cb0926 0x275c3c7813305f6) (w 0x134c0aa82e30072 0xe613384911006 0xe44078ac91841 0x275c3b881330f1e)) (q (w 0x3fc05f8c9509a6 0x1ffc24982670922 0xe640182bd019a 0x29ec258833500cd) (w 0x732118c80304ce 0x7d406380c90986 0x1fc2488a310062 0x2fc0b9817501fe))))) (q (q (q (q (w 0x1b5c0a886590f1e 0xfbc17c84930a16 0x55428282e307ce 0x8d41188133028e) (w 0x141c16d8267017e 0x289a063c2b109b6 0x142c27986e116ea 0x124c06687ff018e)) (q (w 0x544171878f05f2 0x200c13380bf02aa 0x154403340c789b6 0xc5c17f8a250076) (w 0x1ec2033c2671006 0x4f4101806705a2 0x19c09980c680cf 0xf941248aa080cf))) (q (q (w 0x23941bd87fb0ffe 0xc424982cb019a 0xddc17c838f0726 0xf140aa837d05c6) (w 0x19c19484d30072 0x200c05f813d05b6 0x1894407403184ce 0x99c5be88070c22)) (q (w 0x99c10380308073 0xbc5c140398072 0x5440ef878f04a2 0x8ac0998c3d02aa) (w 0x136c018826707c2 0xe451187ff0826 0x19e05f87fb1006 0x1e3c07988d90fb5)))) (q (q (q (w 0xdfa05fc0bf02a2 0x1ffc01880bf05a2 0x3fc24987fb1446 0xe40338371144e) (w 0x1624404880304ce 0x19e0188c690062 0x14941c689590be5 0x200c03382bd0062)) (q (w 0x328c41e40318072 0x19e5e5897a8073 0x2fe3ec861110ed 0x2fa063c4ef1929) (w 0x7c40f981ed12ca 0x73620e8ee0817f 0xcc0518bd9126d 0x253c2fd41ed81d6))) (q (q (w 0x254211840683e3 0x80e698851883e7 0x1cfa0f9c0bf03e5 0x572103c7a11c96) (w 0x11c3a342318102 0x2292023c5f30c22 0x10740ae42499cbe 0x28ca0aec41d0e7e)) (q (w 0x1cfc44481fd0512 0x2c212ec893100e 0x1ea131c26704b6 0x20404687311d1e) (w 0x15c2cf800714de 0x1114212820280af 0x42c212407b817e 0x5f403d4297817e)))))))) (q (q (q (q (q (w 0x98c24184870a3e 0x464412407b852e 0x3a3430887530fee 0x62c34e83f10416) (w 0x75c52786d11af2 0x11f426384cd1da2 0x80c24984670366 0x167c20380070b2e)) (q (w 0x6c52c80a90076 0x3ac22080ff00f6 0x96c05f829704c6 0x1aa460e800680f7) (w 0x166c5f3859f0f62 0x3ac07f86b11d5a 0xf4c131811d04b6 0x306c3b4417d8b2e))) (q (q (w 0x6ce4078891104e 0x398415a8d6f103d 0x4c70085f30c22 0x75c11c81b283af) (w 0x17ca105c31b0407 0xad40f082ed0c46 0x11f436880130d1e 0x1c1058b8111b6)) (q (w 0x1ec22080ff0b3e 0x165c2cd84c70036 0xbb20bec25b02fa 0x2574592420b842e) (w 0x17cc730815d093e 0x6c08f82151c02 0x6140dd85970b36 0x110409480a9099a)))) (q (q (q (w 0x5f412d807b01d6 0x95a054c26704c6 0xef430288db044a 0xec2038b89115e) (w 0x99c04f81e10036 0x135403d80ff0676 0x166c2cf80070b2e 0xee05f825b0152)) (q (w 0xec004825b14b1 0xee13181ed04ce 0xee01d815104c5 0x46c131817f03d9) (w 0xee01d818b04c6 0x31da03dc0bf0195 0xdea054c0bf0962 0x2fc4ac40cb817e))) (q (q (w 0x46e05f842481d7 0x28d208fc0bf145d 0x2fc008415d817e 0x5f605f84b08023) (w 0x1bda0bfc0bf1729 0x2fc16241bb817e 0x8e605f88ae83db 0x1ca2131c0bf1711)) (q (w 0x2fc4f74297817e 0xaa605f8c2e854f 0x31f215ec0bf1859 0x2fc49342c5817e) (w 0xb4e05f83e08597 0x34e2171c0bf062d 0x2fc1934307817e 0xc3605f8ce68613))))) (q (q (w 0xcca188c0bf1d15 0x2fc6ea4317817e 0xc9e05f83348633 0x3242199c0bf1471) (w 0x2fc6d64335817e 0xdee05f8ed08693 0xd0a1c6c0bf197d 0x2fc65e4343817e)) (w 0x61e05f8186871f 0x8a1ccc0bf0845 0x2fc64c4023817e 0x7ae05f81ea8737)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1026944424931418321),(1,1458263),(3,1425454),(6,136901480046743),(8,98967590600843),(9,178),(10,1581239),(11,1013430876934512797),(12,239478555724302879372056982676053456799775627191435274),(13,14362787926),(14,1188999232510689289),(15,16980295873),(16,15101255704),(17,123709823656095),(18,2676402520823317751747073096962196836840636447),(20,139103724863703),(21,76169447804081804922970127),(23,124808999788679),(24,14429896758),(26,58280626102301),(27,9297870661063897899023),(28,1008923978100318286),(29,14161666199),(30,139104932872402),(32,1974453),(33,6641625096039064371233),(34,8301854575166589493271),(35,41875550215037155906583266049336270870),(36,139103322128538),(38,62870636635062723996123271),(39,15168323762),(40,4300385880692834866341770484220049),(41,75264155693711646573297864),(43,421988354485751952682584368252063246893071),(46,123155906789409),(47,8154402232967904018479),(49,66498447125093785481150608),(50,139104395567159),(51,963870387560767627),(52,139102583791791),(53,13825663123),(55,871584749322576784880501506073),(56,12987052816778924843040),(60,15168364691),(61,123709487816849),(65,11946188883),(68,136901547188390),(69,16980582625),(78,9150449851754554531870),(79,10335895686),(80,123158187483160),(82,9150666030035837517881),(84,75263565316830445381599378),(85,67706560945643365637283854),(87,927837191354318991),(88,117659959279767),(89,1950157048633409558),(90,1085473625417703569),(91,96218006151307),(92,12013617286),(95,229),(96,5030631862445970944704149973303328),(97,279803768576604373966018437152),(98,147),(99,15101214877),(101,14228750536),(102,1026944974955684055),(104,123709488103448),(105,708186330525489717430808944659),(106,125359426642077),(107,15436062822),(109,626464155262989642046305091622),(110,465561775529117575319551556915063255744546),(111,34456821063449881121734662),(112,10588994101594923728925),(113,139101174358175),(114,123159730987032),(115,963881381267652723),(116,16913465464),(117,16980353224),(119,15167873171),(120,138551350878272),(121,1859759),(124,1026926828449906833),(125,14362001441),(126,100617059295367),(128,62871780292669494613074056),(130,1135033563759697991),(132,14429839519),(133,1745107),(134,8412584586908376670347),(135,8264929570068720001055),(137,1139534413669056545),(138,950365084089147456),(139,8265109706363072757856),(140,849264348114804446112893894681),(141,123709286916303),(143,123709622509772),(146,36574175471421784959868953),(147,968389380350853254),(149,1998995),(154,1695790),(155,1008902534401892382),(156,19948530528354027813552134),(157,15975272211790069907487),(158,15168364722),(161,1008892638596743264),(162,12618117929805699014681),(164,1080951332146298992),(165,113260436381843),(166,14429708427),(169,103371643899028217363316815),(171,86871082803233),(174,136904298930380),(175,1116979575516766238),(178,125359426363549),(179,9187505493131348418717),(180,12618009843414642122777),(181,36574286124867380379582496),(184,16376414418),(188,16376283314),(189,16443531443),(190,136903762043084),(191,1139547609688015048),(192,8486475169637500330190),(195,139103321718943),(198,64986847074673984699244608),(199,846820507706706249576388157522),(201,240186664709775253519741476889),(205,16980582645),(206,12953452577),(211,85771571175457),(212,54408008319310177917214753),(214,16980549845),(215,123158188490785),(217,5111736730573446736578936811290646),(219,14430150867),(221,1085491220020125856),(226,8265109706913365500000),(230,13577312604388260847633),(234,8855365002463449587776),(235,623994322433377984458921345046),(236,8276094665860160089353458796740640),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,16443400371),(241,92918531571846),(242,95117554827398),(243,113810125013131),(245,15100805277),(246,139104932798679),(248,1544801199621603384),(249,7822351843439678726283),(250,7600878292668978028559),(252,1499315),(253,9187505493128194007185),(255,1482931),(256,16712114389),(257,623994323835375601393202364438),(259,86444025922149901821804566),(260,931005871429888218022766116918),(261,170428060852246),(262,31131869208611586052374542),(263,7140022271288687504652877993533472),(264,139104932790441),(265,1035929631336022183),(266,16913268832),(267,51),(268,136352395329696),(269,13577312604387052888081),(270,1400987),(271,16980394165),(272,181),(273,279801350429790208583092281358),(274,61056435924611024069853206),(276,16980287645),(277,14430060698),(278,15168348314),(280,9297807590322981822479),(282,1135043460707549394),(284,14832836817),(289,4543710409148386094868209466605594),(291,95669055742090),(292,9298276029016866521177),(294,76473745596116228095180984),(295,87971601817735),(296,29319845686869884500394006),(297,1499214),(299,614090803521236674385374011439),(300,93700901469985508681990166),(301,1695927),(302,4868347812305910108840050878046230),(303,62870562857093628412641416),(304,136904298913997),(305,114912522731674),(307,1761491),(311,183),(313,48362899551842422576168988),(320,9298276030116445962375),(325,139103389278421),(326,26296202859679909463449626),(327,54103894787536067051593742),(328,279803768724034196522601160718),(331,98968060395688),(333,788223404620783751),(334,16913121358),(336,1080963973643952151),(337,75264044999739153071734929),(339,139102315430088),(340,7121253958802984001682),(343,9777071615334374522886),(344,15168413909),(345,103367622153040725921095702),(347,63472184558449734371762190),(348,1139531665829879979),(349,11437526291493953937430),(350,869293696008708231),(351,139103322063002),(352,2292152471877311495547977237471254),(353,1139547061543108801),(354,123709286916241),(355,11946811531),(356,139102986592410),(357,123709890896079),(358,14429806731),(360,14429667467),(361,121510599155912),(362,118761685901513),(363,2072789),(364,1950157048700657686),(365,15168364725),(368,16711958709),(369,14429667478),(371,11745312902),(377,139104932872370),(378,1135043460707287218),(379,23879015370789649801011222),(380,14497276039),(381,16376414423),(382,16980582636),(383,15638126746),(387,98967590625448),(388,1013428127685795990),(390,1013429227600077003),(392,1139534415615697111),(395,11745427610),(396,1085466478256726161),(397,16980582620),(399,1802387),(400,123709488177312),(401,1121523316043481267),(403,1040450275608527052),(404,14765711562),(409,15101305032),(410,132505379938449),(415,12282314906),(416,139104932921560),(417,123709823656081),(418,123617277192009961460531234),(419,115),(420,1139534415279677585),(421,136904366006482),(423,1482906),(425,34155733468823776454246414),(427,1482922),(438,14497276054),(439,14794739153262386675778),(442,1139536065151508687),(443,14429577351),(444,139104932995265),(445,1013430876665798801),(447,118211325673610),(449,139104328523955),(450,554662123266328911722218397792),(451,34155733468823776722993184),(452,9150598470542459920441),(454,1013428127618662560),(455,123705796829338),(456,6715330995445109481526),(460,116562259992721),(461,1085491220020134100),(484,1687699),(504,1080969473349263407),(571,16913006656),(595,123314123386405014953541657),(597,10588822942266880737311),(607,136354476007638),(627,307039356319737415769300418588),(648,16980197533),(649,11142342353119804121105),(658,1884387),(694,1080992019110232232),(708,1974499),(712,138554573168812),(735,222109200965650),(745,123158188507169),(746,123158188392481),(759,1135043461982617780),(761,16912924726),(769,86871888371745),(773,1121530463204868153),(779,37783396393906147640672288),(781,86871888756769),(790,14206428078128464511811598),(793,122406174417886809864421391),(795,15089887040847405711394),(796,3449143),(798,3514655),(799,3547439),(801,2203913),(803,11843201539279130247199),(804,3350797),(805,3514641),(806,3547409),(808,3449113),(809,3514649),(810,3547417),(812,3383583),(816,3547423),(819,14499591248083033849922),(824,136354476007629),(828,3481903),(835,2892087),(839,3547447),(846,3547457),(849,9150593985088197378198),(853,15052993570294320398402),(856,1080944184179867760),(859,3383631),(862,3514703),(867,968389930576674995),(869,3449175),(871,3514711),(874,702641815480746012),(878,279807093454708262015361998880),(883,3383655),(884,8486430102296889712670),(892,80273610948714),(899,14757953769650516557876),(909,16926990841650492131713038),(917,9335174030106943537182),(925,810742502202146832),(934,80273610948632),(950,2515308503280075497716417898545186),(956,139104932987061),(965,963870385950048399),(986,864771402066083904),(992,1008886590141939808),(994,11946803372),(996,1728659),(998,108202661326189092844003375),(1000,1950089428668399638),(1006,131951798304880),(1009,12986944724889504055321),(1013,1121523315305357481),(1070,9150593966943838666809),(1073,1008905284121591904),(1081,11142342363015744405542),(1087,1026926829926441120),(1110,12322934001327489499206),(1114,2398346975798534291481),(1115,139103322112160),(1116,9150621011627119288416),(1117,3088695),(1120,3449209),(1121,299615645461891771489036132384),(1122,1117015867454554321),(1124,3383599),(1126,36574286124867380446691360),(1130,13872496542763753201752),(1133,136354475982937),(1134,1400672816600907808),(1136,36574286196931022469922886),(1140,12618036865563303231567),(1142,11142297321521979711530),(1143,136354474958935),(1144,11806425149669892284448),(1150,11437526296992653131814),(1152,118211527385238),(1153,14508844018487257410519054),(1156,10551974489564368805902),(1158,995401079087431744),(1161,932341340871843994),(1163,3514721),(1164,14508844018487257410486286),(1165,3481935),(1166,100617327558790),(1169,138548264124550),(1174,139102114128026),(1180,3383607),(1182,1445722008624758840),(1185,1544765462205054998),(1186,195611453197918226425913270294),(1188,1292580927314640918),(1189,26599578080260235488083990),(1190,3383639),(1192,2547999),(1194,106114617548960),(1197,9150593984536427307062),(1199,9150593972441799458873),(1209,10671538318),(1210,7084265876919165763648),(1212,788217356300238987),(1213,96217938968715),(1217,118208238706835),(1218,14765629579),(1219,29319698112943136232964110),(1225,2941271),(1226,26599578080260235488075790),(1227,9150598488137800417440),(1230,1134992875118403645),(1231,19647110820264355939139598),(1234,14508844000472858901004302),(1237,3481969),(1238,84672194363526),(1240,26297162157928485549760526),(1242,115462546604170),(1245,1392691),(1250,2398324455051618361358),(1256,4464580488031405129753),(1257,9298167931629888307354),(1258,136343804387383),(1259,14765670559),(1260,9664700432),(1262,13872496542762075086873),(1263,13208332681418425950255),(1266,13873054991865252077593),(1280,11946770591),(1284,1013416029702013078),(1287,106114617442449),(1288,136352327213111),(1291,279803768576640410460558196758),(1292,14765605023),(1293,1013428127551529110),(1295,13577366650333239574576),(1296,3449191),(1297,1026944424931434711),(1298,118211594215559),(1301,134704738697353),(1304,968389382498336903),(1311,9187577558973267247304),(1313,11437274089914821189654),(1317,1117016417008984224),(1318,136905573081145),(1321,123709823721632),(1325,12987016787981636993041),(1331,12986944727638752886809),(1332,16980541665),(1333,136905573990569),(1334,118211594494102),(1340,255044967790932804961032200217),(1341,14094540954),(1344,1013430876196315281),(1345,120960373604556),(1346,16926990841650492131688462),(1348,130305953980587),(1350,15680241428789941633041),(1352,34155733486843123370377286),(1353,29319698144468883111936022),(1357,4464548965583463874585),(1358,279805582297415733729370046486),(1363,16926990841650492131721238),(1366,26599578134303431016497166),(1367,29319698112917294823981078),(1369,26599578080272879938953242),(1370,3579060207452397232153),(1373,16912613392),(1374,116009685147786),(1376,13577312604388730609711),(1378,819742003734659211),(1382,968361341394993287),(1385,123155906691105),(1391,1121520017039089872),(1394,10551929453568162258970),(1396,13208413754460270772294),(1397,1458333),(1398,139102315061402),(1400,75264635367604908268863694),(1402,1508759207657734176),(1406,11437373169657520209951),(1407,11946680477),(1408,100949475365906288218857546),(1412,34156139369260888915304480),(1416,1072082975572320985181528924174),(1420,12987052816778589241376),(1425,12953452601),(1426,12618009843415447429145),(1429,15201256648396795215928),(1433,968361891486376071),(1437,14765670427),(1439,14764630091),(1440,34155991687204313848217632),(1444,118211594018951),(1445,827042477460455760500823244872),(1448,11806353092076122865689),(1462,139102986543307),(1467,13624361099),(1468,14765670539),(1469,10551785325185745502233),(1470,15906521293),(1472,136352328237113),(1474,123159866687693),(1475,1392799),(1479,87971601817742),(1484,1121530462131069129),(1485,9335169523761758757043),(1488,10551929453568162258958),(1496,1392797),(1498,85771571437601),(1501,74961702841851407526166688),(1503,106114483224721),(1509,117659959222411),(1521,968361891486474387),(1522,1697887849535651862),(1526,132504104665261),(1534,8486466157489234174016),(1537,8486511180284925698087),(1541,1049465171377447046),(1542,1035947225669755014),(1543,34155069304946488477171729),(1548,12617969311018801094687),(1552,12987070831177165439005),(1556,7600923336362504347663),(1561,810742502202261534),(1564,815247750492995727),(1565,864778550032515136),(1577,1013422626838913172),(1584,10335936651),(1589,139104597442732),(1591,1932097572630626336),(1594,9298167906338033598497),(1595,7969961829223346978962),(1596,6457072074813548388382),(1597,6494042137350181625991),(1599,16912728094),(1602,12987016787981905813536),(1609,111225640025575111036100625),(1618,1013425378637856907),(1619,75264635318065312367788238),(1620,123159664476249),(1624,9187347845151808798750),(1627,12147966099),(1629,14094123101),(1632,12987016787981637378080),(1633,9298086833846011830353),(1639,9297870667660967288857),(1647,819742004003135622),(1664,136902151102633),(1665,1117010367546597430),(1666,13872496542763753201720),(1671,117659959279639),(1689,98967590600728),(1691,11745468563),(1695,8486430115490425069607),(1698,1310879),(1702,9150620988537844391975),(1708,12322780866295170981919),(1711,8855473083357954695207),(1713,16926990787607296603275286),(1717,1914073827399778318),(1719,279794095952431733781381193750),(1720,7969961829223347151006),(1724,1013416029702013070),(1730,91278068836016347458822161),(1731,7464674484083645453358037196857361),(1732,788217906391629969),(1735,12953313437),(1736,1013428677307007121),(1743,1080950782457413665),(1759,11745337483),(1760,7896026206101379858571),(1766,26296534923593984359268377),(1768,10551893420373096783894),(1769,86441406191725022686732313),(1775,111225344855148633803726895),(1777,7600923328665922953231),(1778,114912791191690),(1781,279803768724178326555694850080),(1784,932332544376094855),(1785,2914887322415409610766),(1792,16913399920),(1794,9150512907648506642489),(1802,968387730009702535),(1804,38219483530618670629929661365341126678),(1817,9335174031759701098680),(1822,86868532928545),(1823,105563720744993),(1827,1035945570160394329),(1828,123158188081185),(1830,1135024762163830873),(1840,2064408),(1844,968372336846889098),(1847,131956832059439),(1853,1013428676904624273),(1856,824252750724522122),(1859,8855364983771751915550),(1863,8486322008206566809616),(1866,86441110935733452277014553),(1868,96218744242310),(1869,1013428676904345745),(1871,569488992246759864536675057696),(1883,4665484102188652763256395961466894),(1885,255039526444008785631066185750),(1894,864791189852258327),(1897,1892398),(1901,2398324453952576544793),(1907,1302561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546779 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9320fdc0bf03f5 0x2fc029424d817e 0xdd605f837480a7 0xa8a1cfc0bf10fd) (w 0x2fc00042a3817e 0x35605f80d48003 0x59a0b2c0bf02c9 0x2fc07c4167817e)) (q (w 0x43605f810c81f3 0x288a066c0bf0199 0x41c15d40bf817e 0x42403482148577) (w 0xb7e16f80128743 0xb7e16f895510c5 0xd6c16f822f06b9 0x36fc0a3837e845f))) (q (q (w 0x167c1d0822f0396 0x21b45f28d04845f 0xf415a85d110ba 0x854009826705f6) (w 0x8bc14f875b0206 0x21a42ce886501e6 0x1ffc1d087990b32 0x7c10a422f802a)) (q (w 0x136c18d422f845e 0x245c2868c7f05bf 0x9ec0fb82eb0d1a 0xce463c8e87056a) (w 0x16641208d370b3e 0xa7c1ac83031962 0x4dc3cc80150f1e 0x72c1208bb0826f)))) (q (q (q (w 0x4dc1ac835d1962 0x30cc3bc87a8826f 0x1e8409b82930c22 0x1d209bcd010b32) (w 0x18f405d817502b2 0x19ec6c240758c96 0x1614355864900ea 0x11742d5852d0b0e)) (q (w 0x720acc2890446 0x74401380d9055e 0x9ac0bb8175017a 0x18fc330864d1622) (w 0x296c28681590e06 0x15dc2d540278512 0x18fc4d58d8681b3 0xa2401386e10db6))) (q (q (w 0x19ec32580ba804f 0x8fc481851300b2 0x190c02540598512 0x954113812d00ea) (w 0x296c28685ab0b5a 0x1bec05d80bd02ee 0x2324325863d122e 0x1d2025c2890cf6)) (q (w 0x1434096801d0c86 0x18f448b817714b6 0x1d638080d8803b 0x1d4325801d0179) (w 0x12c1358513047a 0x9c1b5800506d2 0x1603f80590512 0x1fe417189b11055))))) (q (q (q (q (w 0x3fc099882904b6 0x1af40bb81751ab2 0xd8c1b0867b0c7a 0x166c417401d86ca) (w 0x20a412d87f903fa 0x7413581331be6 0x74134823b067a 0xc2c05a8810803b)) (q (w 0x2143c987310eaa 0xc0c1b183ff1ab2 0x7f42a186ed0d7a 0x20bc1b083670fbe) (w 0x165c41440278b2a 0x4c15a82eb004e 0x7f42a186ef0d1e 0x165441785990fbe))) (q (q (w 0x277a013c36706c2 0x23f2025c36706c2 0x65c3aa40599376 0x23b411d805880eb) (w 0x2ba4377863f0d1e 0xa1c1b3836103fa 0xbaa02cc0271066 0xad42d3819b149a)) (q (w 0x184400985771072 0x18fc34786fb11da 0x16437786e7106e 0x20cc14381fd0096) (w 0x1d5202cc831004e 0x61407f818b1ade 0x9c419807f0312 0x20b40de88b6816b)))) (q (q (q (w 0x86c6ef84090e62 0x1bec13485770b56 0xffc35f86b70c7e 0xd8c1b08151016a) (w 0x20e40138833050e 0x1d400e40b58c22 0xad405a8793011e 0x9c41982870026)) (q (w 0x20bc2cd88291062 0x763ef881100b2 0x147202cc6111061 0x1cc40e383490622) (w 0xfe4042882d0812 0x35643c983ff115a 0x20b203ac36306c2 0x136c27684931522))) (q (q (w 0xa427884f3064e 0xd8c1b0804b105e 0x20cc03a86b91442 0x124c1b64075804e) (w 0x174407f883711c2 0x99c17d82f1007a 0x1bbc3478013056a 0x20bc29281fd0096)) (q (w 0x7c03a88290b36 0xd9c1b080591072 0x743ef80271066 0xd840a28754803b) (w 0x167c00e404b9056 0x2ba44c9804a80b3 0x99c6b8404b906e 0xba42928013019a)))))) (q (q (q (q (q (w 0x20e203ac01d0212 0x149430882fb0336 0x288457488371062 0x1d441688ad0d72) (w 0x20bc1b3836306c2 0x16441480271066 0x104c0d58af480eb 0x13d44168775115a)) (q (w 0xd8c1b084db09da 0x2d418d804a816b 0x184441c80691022 0x20cc1b383611062) (w 0x20a4417801d004e 0x742ce807500b2 0x7413787f8803b 0x21bc00f8816803b))) (q (q (w 0x12e14a8c7a804f 0x209a02cc1511599 0x5b40cb8ccf01aa 0x1be037874a80d3) (w 0x1d4c39781950f21 0x2a0408f407582ae 0x2ee0a0838e816b 0x65c3c3886f0f52)) (q (w 0x2f60c581a30362 0x1ea40cc806910dd 0x1a605e88271b1e 0x62c0348d45199d) (w 0x2f631c820a80d3 0x3b41ca815503b9 0x4c13382e30922 0xc4c0cc88cc81ab)))) (q (q (q (w 0x12dc05f889d10d2 0x21a206cc4db0926 0x1e8c6cf819909de 0x4b645d85f881db) (w 0x14720abc1fd0575 0x139a0acc38d09f6 0x741b74189803a 0x82e00e86668357)) (q (w 0x18ca06ec01d01b9 0x7409c421b803a 0x37e00e80de8273 0x62111c01d094d) (w 0x740ec4019803a 0x7660a482d0803b 0xa670080eb0051 0x48a113c0c50d61))) (q (q (w 0x89e1138015001e 0x76606281d90d61 0x1f741714227844e 0x1a8a113c227047b) (w 0x136c0f68623035a 0x141c610850b113e 0x89c17c849304ce 0x21a429280cc847f)) (q (w 0x2dec32c86d7047e 0x202424883950ec6 0x89c17c8267002a 0x3340148524847f) (w 0xa611382f90966 0x7b431189e51139 0x3084285889f09b6 0x230436b802910d2))))) (q (q (q (q (w 0x5cc3b1865b0cb2 0x367c249823f01fe 0x54404878305f2 0x51c0b68133044e) (w 0xa40a887a28053 0x8fe08e8a088053 0x174437082d902f1 0x3b418980d90a16)) (q (w 0x1d8c3d18869113a 0x136c16980bf0152 0x29ec24980ff023a 0xbe426c82e309a6) (w 0x89c005802904ce 0x5ca014c0151012 0x195400c890900b6 0x2754370869d0cc2))) (q (q (w 0x2a440487630a16 0x29ec07f812109b6 0x1f2c43c82e309a6 0xbe424980c504ce) (w 0x142a054c19f02da 0x194436b812f02b6 0x22d45bd865b0cb2 0x3660cf830b0206)) (q (w 0x3b60fc81210601 0x51c3c180d90ec5 0xa441080a90266 0x202417c849310d2) (w 0x2a61338a2501da 0xddc05480590f45 0xcfc09181d900b3 0x1f7411e86b1059a)))) (q (q (q (w 0x1a02cc0c500b2 0x211c17b80a985ce 0x122417c82d506fa 0x134c1e280bf0666) (w 0x31c3c1819109b2 0xa4410826700b2 0x20244ea80bc81b3 0xbe4090865b096a)) (q (w 0x36409987dd02e6 0x1e0c01488210322 0x3fc1338059018e 0x5240248e008053) (w 0x99c01487a3023a 0xbc066402980b2 0xa411e836d0922 0x112014c26700b2))) (q (q (w 0x6640c9402f82da 0x16600a8066808b 0x142033c49f14f1 0x286c199405183d2) (w 0x4444a48ae4818f 0x95c4778224819b 0x303460583411a1e 0x8e420340d98036)) (q (w 0x943cc40ed981a 0xedc3024025800e 0x10241078407147e 0x1e9a090c50d00e2) (w 0x18144ad849d0222 0xdf4605847b0902 0x324c3d341498036 0x5e63d187250f3e))))))) (q (q (q (q (q (q (w 0x15e57280571741 0xef430281790222 0x524203826300be 0x1984347894d1356) (w 0x48437086d70db6 0x3b4012800303c2 0x241a382670036 0x11042cb859f000e)) (q (w 0x96c2cd84d509b6 0xf4c26c803b03ce 0x136401d81e715a6 0x1a3c02b405f87a6) (w 0x1b4463f85f30cc2 0x39c1be8d0f0902 0x31c203861b0036 0x17c27682cb09de))) (q (q (w 0x166c220803b03ce 0xf4c00784d909aa 0x4044e9405784b6 0xe6426a80ed1b22) (w 0x241ce83b906e2 0x42c0f9859b0456 0x17e1e9805709b2 0x343c13e81d70365)) (q (w 0x62c03b81c10192 0x39ec687820281cf 0x17c0c580e70a0a 0x96c2cf8597000e) (w 0xec0f384d501da 0xe741dc83710732 0x7cc2cd822b0012 0xf4c02b84d90216)))) (q (q (q (w 0x13b411580d880bf 0x13b427a805d09aa 0x42c0f381f300be 0x136426a859b0076) (w 0xf4c00480570b2e 0x15e2cf800704b6 0x15c051809515a5 0x59c2368bba80bf)) (q (w 0x1d42688163002e 0x18404a83d309de 0x17c0c580570146 0x15c05180950c36) (w 0x186277861a802f 0x134428e84450235 0x62c00b805f00c2 0x15c051809507a6))) (q (q (w 0x17e1e984d4802f 0x17ca023c04704b9 0x1c023c0470222 0x96c2cb8c7f0036) (w 0x13b400b80950b3e 0x15c051805f0b36 0x136401d80c681b3 0x17e1e9805f01b2)) (q (w 0x12063c3d30455 0x1cb44048807083a 0x1e7c0fe8290800b 0x3663c787a30e4a) (w 0x3a3c6af89ab0399 0x269432e8577022a 0x4445d0825d1232 0x36400283f100fe))))) (q (q (q (q (w 0x7c2cb859b004a 0x25403f859f000e 0x17c00b80570146 0x136c063825b0036) (w 0x161e984d909aa 0x15c04a8597008d 0x14063801b002e 0x166c2cf800704b6)) (q (w 0x15c051800518fe 0x2f436c400582aa 0x11e13384d2802f 0x5c202bc085130d) (w 0x214134405f8bfa 0xe7c19e4085850a 0xada04ac13f15fe 0x24f41aa40a38826))) (q (q (w 0xc4c0818aa6818f 0x39e0a380f881b3 0x180c28380ed95a6 0x2ed4599827281f3) (w 0x6940c589831b1e 0x39628380e501f2 0xe12010c0210eb5 0x318408b40f997c6)) (q (w 0x62c0a08183030a 0x71439b410181ca 0x62c080877b0342 0x2822080c0e50042) (w 0x76c0a88a011cd2 0xe34275851c822b 0x46e000851e822f 0x4560a8823f0229)))) (q (q (q (w 0x61408a806d0455 0x62c080898302a2 0x45673d83328203 0xb1408f81b70301) (w 0x16742cf81170862 0x13bc03141178316 0x1cec031c2e518a6 0x6541ae835b0532)) (q (w 0x394010818b12aa 0x8608081170c36 0xd6c14c80631865 0x186c010895506ba) (w 0x8bc080818b022e 0x4340b0402181ca 0x32dc3e0406380ee 0xaac431814300c6))) (q (q (w 0x91c1ab4063854a 0x1ec43180630012 0x62c0ce82a50556 0x39ea010c02101ca) (w 0x2d428d40638966 0x174031818b0666 0x2b4a010c1010042 0x186080802100c2)) (q (w 0x47c031c3df0651 0x2b4c030851b0a3a 0x860c581010042 0x1860ef81dd05e9) (w 0x2cca03bc11d01a9 0x18c21f40b58316 0xc2400081bb1202 0x62c01085d5023a)))))) (q (q (q (q (q (w 0x149411a4001816a 0x99c25a84af00c7 0x1754000815906da 0x62c08e8077016a) (w 0x1ec03a40018042 0x401080779c7e 0x600080210ba6 0x1de01080770ba5)) (q (w 0x2d60c5811b0a35 0xdec65281a70f69 0x2d4257811f017e 0x62c05d89830002) (w 0x68c06840b58042 0x53c0a08c3b0daa 0x260c0008021016a 0x6ba000c2670316))) (q (q (w 0x29b406540b58042 0x2fe13d80068177 0x2d4000c00100ed 0x3e40d8818c816b) (w 0x405a80a10baa 0x60c5802100ee 0x62c04a80350f01 0x862838e491c7a)) (q (w 0xbe403c81090245 0x124c00a80f306da 0x2f2a01ac5071952 0x540a789790212) (w 0x1dc091836c80ef 0x3e00780150012 0x224c08284131569 0x21142cc859d003e)))) (q (q (q (w 0x3c04ac8570ec2 0x3e00280770f42 0x224c17686871981 0x840098599056a) (w 0x201c3b088970626 0x3fc06a4077802a 0x104c74f80770143 0x12fc18985991126)) (q (w 0x201c0108507112e 0x211401a8761002a 0x337a03bc00f000a 0x99c1158127029e) (w 0x540be83d10012 0x4da007c077001e 0x1dc0078059012a 0x2112007c507000a))) (q (q (w 0x167c4448893153a 0xd4010859d0b32 0x201c3b08857020e 0xcdc13d4035802a) (w 0xdfc1bb8a25057a 0x2e40ff82670b3e 0x3e00780350026 0x28c201ac33706fd)) (q (w 0x3fc08388570d8e 0x39c3c04059900e 0x136c18d88991842 0x8452d850b0e7e) (w 0x1a3448b85971126 0x1405c805905e2 0x22240fe87610442 0x166c403800f000e))))) (q (q (q (q (w 0x16600982b5002a 0x16424982f91951 0x141c00980050172 0x31dc0a686f880b3) (w 0x124c65486c705f2 0x3141108013002a 0x2560aa82d080ef 0x7b474a80e11131)) (q (w 0x51c17c87a10f02 0x2541bf80b902a2 0x1d8400a88070042 0x164422800f000e) (w 0x25628380770026 0x1e843c080e11ba5 0x1d840108151028e 0x1f4205ac00f000e))) (q (q (w 0x2c9430486d10606 0xf5422081e1170a 0x41c15a8507136a 0x226405a822516ee) (w 0x25442b801f020e 0x84283801300ee 0x21143b08015100e 0xdcc193405980b2)) (q (w 0x4e203bc17d00a6 0x234329863d01a6 0xbb438d868d00b6 0x40c57582b501b2) (w 0x1c01087c70f42 0x544038313001e 0x1d8402c8897095a 0x3e3c08d8f0f02)))) (q (q (q (w 0x215c3d0815105c5 0x201c07f81070206 0x1c1a04ac761002a 0x3d41d883db0356) (w 0x30844ee85fb01ee 0x4bc098850f0a16 0x24e432989170e1e 0xd1c15a82ed0d1a)) (q (w 0x2d625683130026 0x16444b800f012a 0x21d400a88070ec2 0x904003400f8042) (w 0xd042b180ea812b 0xad404140e18636 0x20e0fe87cd05e2 0x5aa072c3db0311))) (q (q (w 0xc7430b8a9b0c32 0xad44a1816881cf 0x176076805c81eb 0xd2a076c01f1cc1) (w 0x1a5400c40f78216 0x219a00cc6530c7a 0x744136405980b2 0x1c442540f983a6)) (q (w 0x136c5954071990a 0x4362558ba08203 0x143208bc1450ea5 0x7208dc40b09c2) (w 0xc5431b801d8446 0x3fc05e411d8236 0x47e66080d50db2 0x4860e888730f95)))))))) (q (q (q (q (q (q (q (w 0x1892093c30d0651 0x265a09cc827121a 0x1ec0e182c514a6 0x5bc549407b89fe) (w 0x50e24e841306a6 0x7720a4c1e10c45 0xe1a0a6c04f16f2 0x222a0a7cb090aea)) (q (w 0x56624e82b31982 0x38204cc099000d 0x12dc19340e183da 0x5320b0c37106e6) (w 0x2abc26d849305f2 0x2bc20b1c26704a2 0x59e133819b03da 0x99c0cd81ed194d))) (q (q (w 0x5be2b180ca82d7 0x4560e381150a35 0x1de133826100ed 0x2b4a0b8c22f000d) (w 0x5e60c5835f053e 0x45415184bb0665 0x8601088668313 0x34ca007c00f10cd)) (q (w 0xd34197832d021e 0x31ba087c16d02f2 0xb3c06f416d89b6 0x7f404682f105de) (w 0x1a3c0b9817700b6 0x7c40a2405b8cc2 0x1b443478156811b 0x55e08380b481bf)))) (q (q (q (w 0x5e659281530ead 0x1a0c6c205000d 0x99405640a7814e 0x6461328246815b) (w 0x1a0c9c245000d 0x9d4003419584f2 0x24e0498006833b 0x1a0cfc277000d)) (q (w 0x99410941a184e2 0x3ce07980068347 0x1a0d2c2a9000d 0x340400341a78536) (w 0x2be13280ae8357 0x1a0d8cc39000d 0x166400341b392f6 0x6ee18b8006836f))) (q (q (w 0x1a0e0ca0f000d 0x244c00341c39b12 0x73613287c4838b 0x1a0e8c2c7000d) (w 0x99412f40fd81fa 0x76674c800683af 0x1a084c109000d 0x4dc00340e381c6)) (q (w 0x12e0258006826f 0x1a012c2650049 0x2dc003410f821e 0x2de00080fa800f) (w 0x61207dc1290305 0x40c581830f16 0x37422b88e88307 0x245c6608509016e))))) (q (q (q (q (w 0x1c3c38b86b7129a 0x23205bc5550bf6 0x236427875b11b6 0x5fa06ecbfd022d) (w 0x1b7208bc0eb125a 0xc6c17e84db0b02 0x1e643d1879502ff 0x99c05141dd8f22)) (q (w 0x77e15a82f28147 0x12d4133818115bd 0x135403680ac8303 0x13bc0a08b8f049e) (w 0xccc28d40ad8372 0xdea0a0c1bd1d36 0x50425c84bb0666 0x7608d801c8283))) (q (q (w 0x2e6a08dc2df0a15 0x2bac27a8aed1512 0x43a0dcc1470a22 0x13d415c410f8332) (w 0x4cc19e41998a22 0x2e43e4804e83cf 0xd409e41d983b2 0x26d40f08c6a806b)) (q (w 0x4d404a8013066e 0x50c55941f18326 0x31fc0748105093a 0x17cc7008215053a) (w 0x4d401a801b03e2 0x31aa0a1c5250326 0x2ad473041f18336 0xa7463f81050826)))) (q (q (q (w 0x7c40f9ce01042a 0x4d401a801b0286 0xd629280950326 0x1e416d828100c1) (w 0x6941ac406184ce 0x212c68283031c0a 0x289405f41439086 0x6940aa80b906ee)) (q (w 0x50a05fc267067a 0x50e36b870f1982 0x2ec0758b6d054d 0x3fc12c40bb94da) (w 0x124c0a189390176 0xc415a80b905f2 0x17440b5828b04ce 0x3ae05f852505f6))) (q (q (w 0x50e00481550151 0x257c05d80ff154d 0xdfc07581330f32 0xa2c0b580bf0286) (w 0x1494014803104ce 0x8840628135006a 0x33205fc013056a 0x223c1c08b01167e)) (q (w 0x1b5c038815909b6 0x29470286cb1236 0xa3432d865d0cb2 0x53a038c11115ca) (w 0x201c4ad85550702 0x202440688050ff6 0x127405b40a58036 0x1e7c3d38e87013a)))))) (q (q (q (q (q (w 0x2763d187890f2a 0x29404e81e700e1 0x1c600d8013056a 0x1c44af81e70485) (w 0x1c600d8013056a 0xcf404ec4c90635 0x2fc00f8071007a 0x4d401a83470a4a)) (q (w 0x17bc1588b78806b 0xb6c17d826700c2 0xdfc56282e280c3 0x40c209816280e3) (w 0x398410a829d18fe 0xc403c80710266 0xd409a85250052 0x1c40f9801a80e3))) (q (q (w 0x38fa01ac135006a 0x1c6000801f0372 0x8430880690ed1 0x1a601a813500e2) (w 0x7c5d8861118e9 0x1a42e980210002 0x43c0b84021806a 0xd401085d3026e)) (q (w 0x634044402184de 0x2e8463f40358656 0x1a636886610be6 0x222010c1b70041) (w 0x2540ce8307064a 0x42446d4035806a 0x5e407f894280e3 0x110405389731702)))) (q (q (q (w 0x42400d89b50172 0x6ca044c2b502a2 0x29404480b79796 0x4c09a80e3036e) (w 0x226010810900e2 0x1b5c66081b71c01 0x414220847b129a 0x1c4044829d046a)) (q (w 0x1494084801b045a 0x1c609a802102a2 0x6dc43488b90119 0x21b44af883d0702) (w 0x1c43ff886502e2 0x84084801b026a 0x7945d881a880e3 0x6c40ed87c103c6))) (q (q (w 0x70c0c2814b014e 0x62c044c007038a 0x1c6010815100e2 0x1c2046c1190289) (w 0x2dc05c407184de 0x29601081090026 0x7c205fc1991761 0xa5a066c1b7012a)) (q (w 0x73c066804b034e 0x2af40c280e3017e 0xb840538973136a 0x285a05fc1510012) (w 0xa747308e01093e 0x3fc00980bf020a 0x2940538973036e 0x6c03881350a4a))))) (q (q (q (q (w 0x4a066c0210212 0x14940528215017e 0x8403880cd026a 0x840a88088814b) (w 0x25ca044c0a50316 0xd60c980351d02 0x280400681b31239 0x1c404480fd006a)) (q (w 0x42c269400d8042 0x124031402189d2 0xd6006802104ce 0xb22031c19303b1) (w 0x1462038c9b509da 0x1b42044c4d51bca 0x120463f85f30276 0xc0c119803f06fa))) (q (q (w 0x6c1ac80b11a1e 0x1a3c5088afc814b 0x17cc08884810da2 0xad40528c7f020a) (w 0x6840cf81bb0676 0x6c0068071032a 0x244da8441006a 0xd619e81350152)) (q (w 0x2b940fa4071843a 0x2df454140a582ea 0x13b4534862503c2 0x3982066c013017f) (w 0xad407485f301b2 0x1c406681330672 0x31fc0068035026a 0x1c60068135019a)))) (q (q (q (w 0x186a06cc1471c7d 0x51c038818b0382 0x1c401a80d9006a 0x2540d58306806b) (w 0x1c601a833d069e 0xdb204ec09d0079 0x38e07f8d0f096a 0x2a9a075c4b505f1)) (q (w 0x17cc15a81a51646 0xb840998c7f0026 0x1c4079809d01de 0x1c6006803501c6) (w 0x6a077c2370ad9 0x3f624984b5031e 0x12d41338d710279 0x10fc0f08b988217))) (q (q (w 0x135404483df03a2 0x22609a81b709a6 0x7844da80090151 0xccc19d83bd0c0a) (w 0x3dc09a82c50112 0x1f4026400981e6 0x64c03181a1060e 0x13619e80f3012a)) (q (w 0x13404980990171 0x13bc27581c90676 0x1c400485190a3e 0x3401a80f305c2) (w 0x181c077803e8013 0x2bf4178830303ee 0x17cc49182b503c2 0x1a3c03f8c7f0026))))))) (q (q (q (q (q (q (w 0x110407e86d100d2 0x2c453d8985063e 0x574199839701c6 0x42c00d80090976) (w 0x22c0798135036e 0x2762004c00d006a 0x246c1fe8037181e 0x197414e8e01020a)) (q (w 0x10241628c7f014a 0xde0c085190036 0x7dc14b804b1575 0x18e430682f10ad6) (w 0x2a9c607865b0606 0x17cc082811115ca 0xccc170829d1c02 0x3ac00d8337056a))) (q (q (w 0xdc264804f0172 0x4d407b808b0266 0x240aa80f3036e 0x22c63f800d006a) (w 0x252a01bc00d006a 0x38c63f801b020a 0x4cc01b8493096a 0x3409a808b0012)) (q (w 0x10dc30d4009806a 0x7ac28f851b0666 0x2a0430d40378316 0x12ec0ae83331c7e) (w 0xde0c581eb006e 0x2600680350012 0x6140a580a71245 0x1e0a88187000e)))) (q (q (q (w 0xd602481e114d1 0x39840a281071285 0xd407485f3020a 0x1c1c48013056a) (w 0x4d4084801b001a 0x1d3201ac00902a2 0x41c4b981b3014e 0x824404404b81fe)) (q (w 0x13e06e8824809b 0x11f42498a6b0375 0x784053897301fe 0x6c4da80b90882) (w 0x42405b40638212 0x207c308813880e3 0xbb404a830b0b22 0x1b44025833d0d1e))) (q (q (w 0xad403185f31cc2 0x6fc06280130116 0x141c03881b7000e 0xd400481090036) (w 0x240a88135001a 0x191c1a8400784de 0x3607f8a848013 0x732003ced3000d)) (q (w 0x120201ac1ef0706 0x4843d9404b8106 0x75458c406383a6 0x754022875280e3) (w 0x128c189812c8107 0x6e45d840898576 0x4741a283508127 0x25600e827f0506))))) (q (q (q (q (w 0x14ac2968ac110f1 0x2bac1cf8bb08133 0x2460488dc0814b 0x290c3ab40a7935a) (w 0x330c02b40a99a7e 0x15e124884d0e8e 0x21ba025c3810095 0x25c0c2405780ae)) (q (w 0x19c3a84097837a 0x2de5428eb70ffe 0x1ba43d3811902d1 0x18543a587990f1e) (w 0x20740818eba81bb 0x1d4c3c887f71026 0x1d4114807a81d7 0x57c061407b9c7e))) (q (q (w 0x20c40940ef8f32 0xc2c3fd4083902e 0x2f440440f38eae 0x37444cf865b050e) (w 0x7205ec007011e 0x18b436b824b0c6e 0x40c0fe86591c32 0x3ac484830f060a)) (q (w 0x1d4c4138c29103a 0x206440b87f71026 0x762e987910f66 0x1d7c43880951121) (w 0x267c4a28c0303fa 0x196436b8695011e 0x25440740f79ba2 0x3dc40087ff0ea2)))) (q (q (q (w 0x19e434a86d701f2 0x267c6e8865d0cb2 0x12c3af4095811e 0x1b2c31c80070616) (w 0x19c40240f79442 0x196c07b87ff0ea2 0x13a033c0071ba2 0x13e3a9881d01be)) (q (w 0xbb463b81ed1701 0x88406282b50d8e 0x18e408180df8026 0x1fdc3c88e950cb6) (w 0x3de00387531026 0x3dc00d85950105 0x3c42e980070f22 0x77c1784083903e))) (q (q (w 0x3ac00e81fd1702 0x18e40418525103a 0x1d4c74a81030cb6 0x1c3c887f71026) (w 0x5fc055401d8ba6 0x23c0b38029050e 0x28405e4083800e 0xad400680308157)) (q (w 0x2aa006c01301aa 0x2ae0418b810b2a 0x211a06ac2171add 0x40c075c0d50b2a) (w 0x1c05587570ff6 0x2bf447888088157 0x3e60cd8e3281ef 0x3e4181859501ed)))))) (q (q (q (q (q (w 0x2f207bc01b000e 0x1a5407b8b810b2a 0x196c32c82b50c72 0x6c0038dd10006) (w 0x1d5c07587fa817b 0x1c0558d0f017a 0x32055c01d0ba6 0x23c2f98e610616)) (q (w 0x2b12006c29d000e 0x1ae171837f00d6 0x2ac00e85d30019 0x398415a89c4801b) (w 0xa7404785f30006 0x3400d80bd800e 0x37a006c01d0156 0x2ae0038dd112a2))) (q (q (w 0x2ac07f82670d45 0x20c00685250516 0x20e01885d3003a 0x37e6b1813300d5) (w 0x1fec69f80f30206 0x174c00380830eae 0x3982041c00d003a 0x25604a80eb8616)) (q (w 0x1c04a81031cc1 0x174c041829d0be6 0x2da041c00d003a 0x23c0338003056a) (w 0x19e687801b000e 0x1a3449c80870031 0x3cc01c80a9021a 0x1edc3ab87fb1a7e)))) (q (q (q (w 0x6c6878067107e 0x174c003800d0106 0x3bc014400d803a 0x174c003859503ba) (w 0x743c7830b0f2a 0x1ba00cc00d0e96 0x245c3d3815f0202 0x1e8c346893902ce)) (q (w 0x31fc18580d505de 0x19e003874b0f32 0x4c363816b0d45 0x1be292821f0516) (w 0x1e7c0fe806701fe 0x174c0038c7f0032 0x66006801d0f1e 0x194395859501b9))) (q (q (w 0x343c06a8c7f0f46 0x1d2c3c780190036 0xd1c2e9801d001a 0xbc055400d800e) (w 0x343fb88130033 0x6600c8030803b 0xa42ca8d3f01bd 0x1fec079802f01aa)) (q (w 0x3406880070032 0x85c4e24019803a 0x11dc2f9829d011e 0x6400680d1000e) (w 0x2a1418d8b808033 0x11dc00182b509da 0x3400387f71852 0x7600c8d0f0036))))) (q (q (q (q (w 0x7405e80bf0005 0x6600c801b001a 0x1ec23b81971cc1 0x62c71f807503f6) (w 0x31fa00cc00d0032 0x9bc0068019019a 0x3c40708e6e801b 0x3c200cc81f000e)) (q (w 0x6640f801902ce 0x204c014811f0181 0x205c41284ad0002 0x2d43b9401d8ea6) (w 0x1654037809301fe 0x209440f801d01e2 0x206400080191702 0x6640b87f70ea6))) (q (q (w 0x209c176830301f1 0xc308868f056a 0x1d4c40b87e30dc2 0x2c04f401d903e) (w 0x175409f80910306 0x2cc368400b835e 0x2ff40fe81690006 0x740ea8595103a)) (q (w 0x1fdc003800d0016 0x205c00c801b1d9a 0x5c038401d8ea6 0x2c2ca8825102e) (w 0x745c08825009e 0x3400c801b1d9a 0x3c200bc7f7000e 0x6600b881f0116)))) (q (q (q (w 0x12200ec04f0035 0x3c4027c15104ce 0x35ac3664067903e 0x1cbc6f1847d082e) (w 0x1240de83c50882 0x204c0a88187057e 0x128c07880071042 0x34033801b1d9a)) (q (w 0x6441280170ea6 0x19c00e406f903e 0x64412806f0b2a 0x3400387f7002e) (w 0x182c6f5401784de 0x32c26d82d30402 0x58402382ff14f6 0x1c0a882670456))) (q (q (w 0x38410a80290002 0x38414e800d002e 0xdfc0398b868033 0x39ba00ec1510456) (w 0x35200cc0070032 0x1d6c3ff8047820e 0xcc40f48c6a80cf 0x640cd877901f2)) (q (w 0x201c50f880e80df 0x30c36d830b1356 0x104c143849f0fc6 0x380410a829d1cc2) (w 0x6400d800b00de 0x660038017001a 0x1abc5a583c51431 0xf7422e83ad0416))))))))) (q (q (q (q (q (q (q (w 0x377c6608b4109b6 0xa1c23c84131bd6 0x1a6c48b86950d6e 0x23c434c89ab0132) (w 0x28406a406f8002 0x43ad87ff00e3 0x1c43fd4075800e 0x14e403a806f0eae)) (q (w 0x2e040038017001a 0x39bc01480010032 0x11c3fd406f800e 0x11e03380c30eae) (w 0x21e404980b50f05 0x1d8c1508e01113a 0x236c023880910d2 0x2e04037801b0016))) (q (q (w 0x5c00680070032 0x253436b811a8033 0x1104108849302a6 0x6c07c803d0662) (w 0xc08280f4808f 0x17cc730830b020e 0x6c0208589008e 0x165400b801d0016)) (q (w 0x392023c00d0032 0x18441d5815b08c6 0x4bc285850f16a2 0x194c48b86950262) (w 0x41c054868d1272 0x1fec07988450072 0x1c023883f0eae 0x5c00e800b0036)))) (q (q (q (w 0xe600680190b2a 0x120410a84410079 0xe04177868d0d9e 0x300c43281070616) (w 0xe43ad883d0ffe 0x16542c4801d0036 0x6400b800d000e 0x11e00e800c8073)) (q (w 0x35143c381b500ad 0x221411280b5078a 0x3a473080e7020e 0x54400388db042a) (w 0x2e1c039819080af 0x5440038107044a 0xbac26d88dc80cf 0x1d9c3af81fd01b6))) (q (q (w 0xc15a800700ce 0x21941c0808c80cf 0x19c3ad883d10da 0x6c0328615068e) (w 0x11c005859511b6 0x5c00c80391702 0x6c00b8057001a 0x34023800b0072)) (q (w 0x25cc01681d680af 0xe4404880a7066a 0xb5c6a28b87039e 0x2034073880f0126) (w 0xf2402b87510ffe 0x6c00c801702a2 0x2c003803911b6 0x3ea005c00d008e))))) (q (q (q (q (w 0x21200cc1bd012e 0x1a2c11d87470cf2 0x26741768b870c22 0xa747308dcd020e) (w 0x7400d80eb0073 0x5c045833b056a 0x54400383c90306 0x2c00681650282)) (q (w 0x11c04585f2808f 0x52400140478016 0x13c27680490036 0x15e00681510016) (w 0x15c01c82b50005 0x11c5c08183002e 0x54400c80ad0036 0x2c003800d0792))) (q (q (w 0x19c02b85f280cf 0xb8c07f80d480af 0x15c06880310052 0xf240c1800b002e) (w 0x15e0068151000e 0xf545e5806d12e5 0xafc1cd84c106e2 0x544010804f09da)) (q (w 0x17cc15a80388043 0x18400d80190006 0x16540b285250042 0x60c0238b8100ae) (w 0x5c00681510792 0xe13780070016 0x208440e81251049 0x16fa005c7530fee)))) (q (q (q (w 0x1d7c4cf80d30436 0x7f472380c70f3e 0x13417682ef1a9a 0x24e4460865100c6) (w 0x1a5434b86591192 0x2c687828711e2 0xa006c01b1702 0x66c17d40178b36)) (q (w 0x17ea00cc0170a4a 0x16c2aa84ad0e32 0x205c40e88250206 0x1c3c887530fee) (w 0xc1f982531702 0x3fc1764021868e 0xc413389390d46 0x23c40098695056a))) (q (q (w 0x94c5c080070042 0x35c2010c00307e6 0x4c13384ed024e 0x149414580190042) (w 0xfcc1298029002e 0x6600185970006 0x124c04d82250049 0xcc41198211007e)) (q (w 0x13b412684c70346 0x24b408b838b0c46 0xf4002809d0172 0x1c3bc819b05e6) (w 0x14940588d0f0036 0xc1f98253002e 0xb743b640218032 0x9fc1418c1908b2)))))) (q (q (q (q (q (w 0x2425181190112 0x1f2c44e8d5f1db6 0x1e8c404876310f2 0x845c0800b001a) (w 0x6c30a8007002e 0xc1f982530032 0x165c0014009868e 0x174a004c009001b)) (q (w 0x3802004c0090226 0x66730800701aa 0x1824306820102dd 0x9600c85f28043) (w 0xf3420382390651 0x2e40be839306ee 0x99c03c813d18ee 0xe600283f304a6))) (q (q (w 0x94023c00908ed 0x94c29280391a1e 0x5c004800307e6 0x182012c0030b2e) (w 0x5c004804d8a4a 0x165c00c4025804a 0x240128d0f0be6 0xc1f98253008e)) (q (w 0x62c06c838e8013 0x2600485d31c7e 0x4ac01d897512e5 0x14941f9819b007a) (w 0x2400b881f01e2 0x37c44d640198006 0xec012c151000a 0x14940cd803d0256)))) (q (q (q (w 0x39846b78e00807b 0xad407f80478be6 0x1404f833b1be2 0x1c1f9825302a2) (w 0x5c00c803d0b2e 0x2e200cc0030012 0x4c0a880051c2a 0x24005801b007b)) (q (w 0x6400183f304a6 0xc2cb8007002e 0x236c0b682568017 0xbb402489d70d1a) (w 0x54401280ff0076 0x6c00980c5056a 0x2e040048007007a 0xfcc12980170032))) (q (q (w 0x230a006c00d0006 0x1c404803d1a06 0x20140058b810012 0x64006880d002e) (w 0x165c00183f304a6 0x165c023400d8006 0x18415a801b020e 0x640038e610026)) (q (w 0x2c00183f304a6 0x17cc00b8525001a 0xc1f98253001a 0x3140a881828017) (w 0x2400183f304a6 0x5ec19c40038016 0xddc51281d70aa2 0x121451583bf0246))))) (q (q (q (q (w 0x1a8c33884c5118a 0x99c0aa8c770396 0x5403583c90126 0x6b400380350432) (w 0x165400f80e10586 0xddc06440098006 0xcd43388a2b00fa 0x31dc03283190172)) (q (w 0xbec09e81550396 0x1ac04982670062 0x7c1458079002a 0xc02083790432) (w 0x1c0048e6f0a4a 0x12c0034009819a 0xa405182148017 0x1c04785950012))) (q (q (w 0x38041608214801b 0x54003800d0036 0x40c00185950012 0x5e0e38188801b) (w 0x152402a803f0299 0x18340f0837109d6 0xc8c3f586090042 0x154200cc003002e)) (q (w 0x2ab41be844100be 0x2bc00c8493132a 0xc0c0fb8323002e 0x31415a871b05e2) (w 0x1dc00d80b10026 0x374432d8639001a 0xc00a8007011e 0x3984004829d0206)))) (q (q (q (w 0x2463f400d8012 0x114018801a8033 0x2a32010c0070826 0x3744396865d0512) (w 0x843ff80e3002e 0x203c40388090b06 0x6400687fb0ea2 0x1c00480150b2a)) (q (w 0xab414b400d8006 0x31dc3008bed06b2 0x54133813d05f6 0x6673780790082) (w 0xc003800d0a4a 0x85408281688043 0x8400d806901da 0x340048003002a))) (q (q (w 0xa010c007011e 0x6629280070032 0x2c012c0d71121 0x1b2c51080190036) (w 0xbc6e8865b0c72 0xc00a80070042 0x2414e800d0012 0xc00480150be6)) (q (w 0x3982005c00918fe 0x23c0748013051e 0x2c00485f3000e 0x2414e8003002a) (w 0x166c004c00918fe 0x7c29280388017 0x79c0b9400d8006 0x1a343a2863d03ae))))))) (q (q (q (q (q (w 0x353410682f10102 0x6600a8007111e 0x861898be513b9 0x1d7c46a805b0e31) (w 0xad400380190042 0x2ec01680ff1692 0x7c292828b04ce 0x4c1a380b90006)) (q (w 0x1d2c01087a68033 0x641ba88c48043 0x31dc07f84930042 0x1413382b50176) (w 0x1e414580290026 0x174400a801f0a4a 0x165c005800d0586 0x7c01880030012))) (q (q (w 0x5ca002c003002a 0x18f422084db1676 0x1b84346847d14ce 0x7f402d82f10da2) (w 0x8543088e4d1122 0x31fc081800700b2 0x4c15a80051cc2 0xd1c29280390036)) (q (w 0xc00a80090016 0x5dc1188206801b 0x7f4178868d0c7a 0xad40068017004a) (w 0x31fc0098e610206 0xc002800b000e 0x1400180150be6 0x15542cb8e00801b)))) (q (q (q (w 0x398401281fd13a2 0x1c026801b01d2 0x2c0048003002a 0x142f9800d000a) (w 0x14a002c003002a 0x260b0826714f6 0x261c03f802b0309 0x41c1128413078a)) (q (w 0x9c726884d1c02 0x2400f801b01da 0x165400781510c22 0x541a680070b36) (w 0x72004c003000a 0x110465d400b807a 0x1b3c48b847d14ce 0x41c0fe82f10d1a))) (q (q (w 0x3b40138e4d004a 0x1844005801f0036 0x4c0078151056a 0x541a680070012) (w 0x12004c003000a 0x55c3c3400d8016 0x3b401380e9110a 0x541a6801f0036)) (q (w 0x24005800f0c22 0x2600180051b1e 0xccc01983210251 0x5440118a091af2) (w 0x5400481bf018a 0x17ca002c003000a 0x54002800d003e 0xc02e80058006))))) (q (q (w 0x2401b80048013 0x10c03e80ce8017 0x32c02883c10022 0x40058a4b058a) (w 0x29430d8bbf022a 0xc00480050316 0x40ff81cc8003 0x186c5df834309d2)) (w 0x140c58007014a 0x12000c0030012 0x11dce 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h59 h61 h76 h93 h94 h95 h97 h109 h111 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546779 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4042,(R u1 Z8 1),(R u1 Z8 1)⟩,Z940,(R u119 Z1987 119),Z3113⟩,⟨⟨Z308,Z4149,Z308,Z308⟩,Z1186,(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨Z513,(R (R Z1393 u95 95) u123 123),Z2374,Z3831⟩,⟨(R Z772 u111 111),Z1763,Z2753,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4075,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z982 18),Z2039,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z340,Z4165,Z340,Z340⟩,Z1217,Z2231,Z3632⟩,⟨Z558,Z1420,Z2488,(R Z3895 u76 76)⟩,⟨Z788,(R u34 Z1800 34),(R u119 (R Z2855 u117 117) 119),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z141,Z4107,Z141,Z141⟩,(R u93 Z1051 93),Z2064,Z3352⟩,⟨Z383,(R u93 Z1268 93),(R Z2273 u76 76),Z3690⟩,⟨(R u109 Z648 109),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3914⟩,⟨Z817,(R u98 Z1840 98),(R u61 Z2929 61),Z4000⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3467⟩,⟨(R u1 Z424 1),(R u82 Z1322 82),Z2343,Z3764⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1663 1) 34),Z2678,(R (R Z3935 u76 76) u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z2998,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4046,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z315,(R Z4153 u117 117),Z315,Z315⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z524,Z1399,(R (R Z2456 u47 47) u64 64),Z3848⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,Z2778,Z3961⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4079,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z997 82),Z2045,Z3317⟩,⟨Z344,Z1224,Z2240,Z3639⟩,⟨(R Z562 u76 76),Z1427,(R u34 (R u18 Z2551 18) 34),Z3899⟩,⟨Z792,(R u34 Z1811 34),(R Z2882 u55 55),Z3980⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4111,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1076,(R u109 Z2096 109),Z3380⟩,⟨Z402,(R u93 Z1280 93),(R u109 Z2309 109),Z3716⟩,⟨(R u93 Z656 93),Z1515,(R u119 Z2626 119),(R Z3918 u76 76)⟩,⟨(R Z824 u76 76),Z1868,(R (R Z2959 u123 123) u125 125),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4137,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2148 98),Z3495⟩,⟨(R u65 Z446 65),Z1341,(R u109 Z2356 109),Z3787⟩,⟨(R Z722 u94 94),(R u34 Z1714 34),Z2691,(R Z3939 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3013,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4065,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z2017,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z328,Z4157,Z328,Z328⟩,Z1202,(R (R Z2222 u111 111) u123 123),Z3587⟩,⟨Z531,Z1403,(R Z2461 u64 64),Z3860⟩,⟨Z780,Z1782,(R Z2801 u117 117),Z3966⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4093 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),Z2052,Z3324⟩,⟨Z351,Z1228,Z2252,Z3649⟩,⟨Z590,(R Z1441 u76 76),(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨Z796,(R u34 Z1815 34),(R u119 Z2889 119),Z3984⟩⟩,⟨⟨⟨Z186,Z4116,Z186,Z186⟩,(R u18 Z1089 18),Z2106,Z3434⟩,⟨Z406,(R u18 Z1293 18),(R (R u109 Z2324 109) u111 111),Z3724⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1629 u31 31) u64 64),(R Z2644 u123 123),(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1887 109),Z2965,Z4012⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u119 Z1159 119),(R u98 Z2157 98),Z3505⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3794⟩,⟨(R Z746 u47 47),(R u98 Z1735 98),Z2699,Z3944⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3071,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4071,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),Z2025,(R u61 Z3184 61)⟩,⟨⟨Z332,(R Z4161 u117 117),Z332,Z332⟩,Z1213,Z2227,Z3617⟩,⟨Z554,Z1411,(R (R Z2482 u111 111) u128 128),Z3864⟩,⟨Z784,(R Z1794 u97 97),(R u127 (R u119 Z2841 119) 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1021,Z2056,Z3333⟩,⟨Z372,(R Z1260 u29 29),Z2261,Z3683⟩,⟨(R (R Z643 u29 29) u45 45),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2594,Z3910⟩,⟨Z807,(R u98 Z1829 98),(R Z2911 u128 128),Z3994⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4120,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1108 82),(R u34 Z2125 34),Z3460⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3760⟩,⟨Z680,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2664,(R Z3929 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z2992,Z4016⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,(R u119 Z1171 119),Z2170,Z3540⟩,⟨(R Z484 u2 2),(R Z1388 u95 95),Z2368,Z3823⟩,⟨Z751,(R u98 Z1742 98),Z2710,Z3950⟩,⟨Z922,(R (R Z1979 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4043,(R u1 Z9 1),(R u1 Z9 1)⟩,Z941,Z1997,Z3117⟩,⟨⟨Z309,Z4150,Z309,Z309⟩,Z1187,Z2200,Z3560⟩,⟨Z518,Z1394,Z2375,Z3832⟩,⟨(R (R Z773 u95 95) u111 111),Z1764,Z2755,Z3957⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4076,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z983 18),Z2041,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z341,Z4166,Z341,Z341⟩,Z1218,Z2233,Z3633⟩,⟨(R Z559 u76 76),Z1421,Z2513,Z3896⟩,⟨Z789,(R u34 Z1801 34),Z2859,Z3977⟩⟩,⟨⟨⟨Z146,Z4108,Z146,Z146⟩,(R u93 Z1057 93),(R Z2089 u45 45),Z3353⟩,⟨Z395,(R u93 Z1273 93),(R Z2274 u76 76),Z3697⟩,⟨(R u93 Z650 93),Z1512,(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨Z818,Z1850,Z2946,Z4004⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1126 u94 94),(R u34 Z2135 34),Z3488⟩,⟨(R u1 Z426 1),(R u82 Z1323 82),Z2344,Z3773⟩,⟨Z719,(R u34 (R u1 Z1666 1) 34),Z2681,(R Z3936 u76 76)⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3003,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2013,(R Z3121 u123 123)⟩,⟨⟨Z316,Z4154,Z316,Z316⟩,Z1197,(R Z2218 u111 111),Z3577⟩,⟨Z525,Z1400,(R (R Z2458 u47 47) u64 64),Z3849⟩,⟨Z777,Z1779,Z2793,Z3962⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z998 82),Z2046,Z3319⟩,⟨Z346,Z1225,Z2241,Z3641⟩,⟨(R Z563 u76 76),Z1429,(R u34 (R u18 Z2557 18) 34),Z3900⟩,⟨Z793,(R u34 Z1812 34),(R (R Z2883 u55 55) u64 64),Z3981⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4112,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1077 18),(R u109 Z2097 109),Z3397⟩,⟨Z403,Z1285,(R u109 Z2311 109),Z3719⟩,⟨(R u109 Z657 109),Z1516,(R u119 Z2627 119),(R Z3919 u76 76)⟩,⟨(R Z825 u76 76),(R Z1877 u45 45),(R (R Z2960 u123 123) u125 125),Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4138,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2151 98),Z3496⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3789⟩,⟨(R Z723 u94 94),(R u34 Z1715 34),Z2693,Z3940⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3015,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,Z965,Z2019,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z329,(R Z4158 u117 117),Z329,Z329⟩,Z1210,Z2223,Z3613⟩,⟨Z532,Z1404,Z2472,Z3861⟩,⟨Z781,Z1790,(R Z2802 u117 117),Z3967⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4095,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1010 82),Z2053,Z3325⟩,⟨Z353,Z1231,Z2254,Z3651⟩,⟨Z618,(R Z1444 u76 76),(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨Z797,(R u98 Z1826 98),(R u119 Z2891 119),Z3987⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4117,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u18 Z1094 18),(R u109 Z2109 109),Z3437⟩,⟨(R u1 Z411 1),(R u18 Z1296 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3745⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1630 u31 31) u64 64),Z2647,(R Z3925 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1893 109),Z2968,Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u119 Z1162 119),(R u98 Z2158 98),Z3506⟩,⟨Z460,Z1369,(R u109 Z2363 109),Z3799⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1736 98),(R u61 Z2705 61),Z3946⟩,⟨(R u82 Z914 82),Z1958,Z3091,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4072,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z972 18),Z2028,(R u61 Z3187 61)⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,Z1214,Z2228,Z3618⟩,⟨Z555,Z1412,(R (R Z2484 u111 111) u128 128),Z3866⟩,⟨Z785,(R Z1795 u97 97),(R u127 (R u119 Z2849 119) 127),Z3973⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4103,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1023,Z2057,Z3335⟩,⟨Z377,(R u93 Z1262 93),Z2266,Z3684⟩,⟨Z645,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2604,Z3911⟩,⟨Z811,(R u98 Z1836 98),Z2912,Z3995⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u34 Z2126 34),Z3463⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),Z2329,Z3761⟩,⟨Z690,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2665,(R Z3931 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2994,Z4017⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4146,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1176 u95 95),(R (R Z2191 u47 47) u59 59),Z3542⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),Z2369,Z3826⟩,⟨Z752,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u61 Z2717 61),Z3952⟩,⟨Z924,(R (R Z1982 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4044,(R u1 Z11 1),(R u1 Z11 1)⟩,Z948,(R u119 Z2000 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z310,Z4151,Z310,Z310⟩,Z1190,Z2205,Z3561⟩,⟨Z519,Z1397,Z2381,Z3843⟩,⟨(R (R Z774 u95 95) u111 111),Z1769,Z2756,Z3958⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4077,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),Z2042,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z342,Z4167,Z342,Z342⟩,Z1222,Z2235,Z3635⟩,⟨(R Z560 u76 76),Z1424,(R (R Z2537 u97 97) u117 117),Z3897⟩,⟨Z790,(R u34 Z1802 34),(R (R Z2880 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨Z158,(R Z4109 u117 117),Z158,Z158⟩,(R u93 Z1063 93),(R u109 Z2091 109),Z3359⟩,⟨Z400,(R u93 Z1274 93),(R Z2275 u76 76),Z3703⟩,⟨(R u93 Z652 93),Z1513,(R u119 Z2621 119),Z3916⟩,⟨Z819,Z1852,Z2947,Z4006⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u34 Z2137 34),Z3489⟩,⟨(R u65 Z434 65),(R u82 Z1328 82),Z2345,Z3774⟩,⟨(R Z720 u94 94),(R u34 (R u1 Z1668 1) 34),Z2682,(R Z3937 u76 76)⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z3004,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4048,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,Z2014,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z317,Z4155,Z317,Z317⟩,Z1199,(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z528,Z1401,(R (R Z2459 u47 47) u64 64),Z3854⟩,⟨Z778,Z1780,Z2794,Z3963⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1000 82),Z2047,Z3321⟩,⟨Z349,Z1226,Z2242,Z3642⟩,⟨Z574,Z1433,(R u34 (R u18 Z2560 18) 34),Z3901⟩,⟨Z794,(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z173,Z4113,Z173,Z173⟩,(R u18 Z1081 18),(R u109 Z2102 109),Z3399⟩,⟨Z404,Z1288,(R u109 Z2320 109),Z3721⟩,⟨(R u93 Z658 93),Z1606,(R u119 Z2632 119),(R Z3921 u76 76)⟩,⟨(R Z826 u76 76),(R u109 Z1880 109),(R (R Z2961 u123 123) u125 125),Z4010⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4139,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2152 98),Z3498⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),(R u109 Z2358 109),Z3791⟩,⟨Z724,(R u34 Z1723 34),Z2696,Z3942⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3016,(R Z4029 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4068,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,Z2020,Z3177⟩,⟨⟨Z330,(R Z4159 u117 117),Z330,Z330⟩,Z1211,Z2224,Z3614⟩,⟨Z550,Z1406,Z2474,Z3862⟩,⟨Z782,Z1792,(R u127 (R u119 Z2837 119) 127),Z3969⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1011 82),Z2054,Z3327⟩,⟨Z359,Z1235,Z2255,Z3670⟩,⟨Z619,(R Z1446 u76 76),(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨Z805,(R u98 Z1827 98),(R u119 Z2895 119),Z3988⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4118,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u18 Z1095 18),(R Z2114 u97 97),Z3439⟩,⟨(R u1 Z414 1),(R u18 Z1297 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3756⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z1631 u31 31) u64 64),Z2652,(R Z3926 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u97 97) u117 117),Z2969,Z4014⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4143 u117 117),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1167,(R u98 Z2160 98),Z3536⟩,⟨Z471,Z1370,(R u109 Z2365 109),Z3800⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1737 98),(R u61 Z2708 61),Z3947⟩,⟨(R u82 (R Z916 u66 66) 82),Z1959,(R (R Z3092 u59 59) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z973 18),Z2031,Z3220⟩,⟨⟨Z334,Z4163,Z334,Z334⟩,Z1215,Z2229,Z3619⟩,⟨Z556,Z1413,(R (R Z2485 u111 111) u128 128),Z3868⟩,⟨Z786,(R Z1796 u97 97),(R u127 (R u119 Z2850 119) 127),Z3974⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4105,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,Z2058,Z3337⟩,⟨Z378,Z1265,(R Z2271 u76 76),Z3686⟩,⟨Z646,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3912⟩,⟨Z812,(R u98 Z1837 98),(R u61 Z2918 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R u34 Z2128 34),Z3464⟩,⟨(R u1 Z421 1),(R u18 Z1306 18),Z2341,Z3762⟩,⟨Z701,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2670,(R Z3933 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z2995,Z4019⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4147,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1390 u95 95) u123 123),Z2370,Z3829⟩,⟨Z755,Z1746,(R u61 Z2718 61),Z3954⟩,⟨Z935,(R (R Z1983 u47 47) u55 55),Z3111,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4045 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z949,(R Z2006 u111 111),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z314,Z4152,Z314,Z314⟩,Z1191,Z2211,Z3572⟩,⟨Z522,Z1398,Z2435,Z3847⟩,⟨(R (R Z775 u95 95) u111 111),Z1770,Z2757,Z3960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4078,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z986 18),Z2044,(R (R Z3228 u94 94) u125 125)⟩,⟨Z343,Z1223,Z2236,Z3637⟩,⟨(R Z561 u76 76),Z1425,(R (R Z2539 u97 97) u117 117),Z3898⟩,⟨Z791,(R u34 Z1803 34),(R (R Z2881 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z159,Z4110,Z159,Z159⟩,(R Z1072 u117 117),Z2093,Z3375⟩,⟨Z401,Z1277,(R u109 Z2307 109),Z3706⟩,⟨(R u109 (R u93 Z654 93) 109),Z1514,Z2623,Z3917⟩,⟨Z823,Z1855,Z2948,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4136 u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2145 98),Z3493⟩,⟨(R u65 Z443 65),(R u82 Z1329 82),(R Z2354 u45 45),Z3784⟩,⟨(R Z721 u94 94),(R u34 (R u1 Z1669 1) 34),Z2690,(R Z3938 u76 76)⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z3010,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4049,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,Z2016,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z320,Z4156,Z320,Z320⟩,Z1200,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨Z529,Z1402,(R (R Z2460 u47 47) u64 64),Z3858⟩,⟨Z779,Z1781,Z2799,Z3964⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1007 82),Z2051,Z3323⟩,⟨Z350,Z1227,Z2250,Z3644⟩,⟨Z588,Z1438,(R u34 (R u18 Z2561 18) 34),Z3903⟩,⟨Z795,(R u34 Z1814 34),(R u119 Z2888 119),Z3983⟩⟩,⟨⟨⟨Z174,Z4115,Z174,Z174⟩,(R u18 Z1087 18),(R u109 Z2103 109),Z3412⟩,⟨Z405,(R u18 Z1290 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3722⟩,⟨(R u109 Z659 109),Z1617,(R u119 Z2633 119),(R Z3922 u76 76)⟩,⟨(R Z829 u76 76),Z1882,(R (R Z2964 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4140,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u98 Z2154 98),Z3500⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),(R u109 Z2359 109),Z3792⟩,⟨Z735,(R u34 (R Z1729 u2 2) 34),Z2697,Z3943⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3017,Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4070,Z88,Z88⟩,Z970,Z2021,(R u61 Z3183 61)⟩,⟨⟨Z331,(R Z4160 u117 117),Z331,Z331⟩,Z1212,Z2226,Z3616⟩,⟨Z551,Z1407,Z2476,Z3863⟩,⟨Z783,(R Z1793 u97 97),(R u127 (R u119 Z2840 119) 127),Z3970⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1012 82),Z2055,Z3328⟩,⟨Z360,Z1251,Z2257,Z3680⟩,⟨Z620,(R u93 Z1490 93),(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨Z806,(R u98 Z1828 98),Z2898,Z3993⟩⟩,⟨⟨⟨Z194,(R Z4119 u117 117),Z194,Z194⟩,(R u82 Z1103 82),(R u34 Z2122 34),Z3445⟩,⟨(R u1 Z415 1),(R u18 Z1299 18),(R (R u109 Z2327 109) u125 125),Z3758⟩,⟨Z671,Z1649,Z2655,(R Z3928 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2990,Z4015⟩⟩,⟨⟨⟨Z275,(R Z4144 u117 117),Z275,Z275⟩,(R u119 Z1168 119),(R u98 Z2161 98),Z3539⟩,⟨Z472,Z1381,Z2367,Z3817⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),(R u61 Z2709 61),Z3949⟩,⟨Z917,Z1965,(R (R Z3093 u59 59) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4074 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z981 18),Z2034,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z335,Z4164,Z335,Z335⟩,Z1216,Z2230,Z3620⟩,⟨Z557,Z1414,(R (R Z2486 u111 111) u128 128),Z3881⟩,⟨Z787,Z1799,(R u127 (R u119 Z2852 119) 127),Z3975⟩⟩,⟨⟨⟨Z139,Z4106,Z139,Z139⟩,Z1039,Z2060,Z3339⟩,⟨Z382,(R u93 Z1267 93),(R Z2272 u76 76),Z3688⟩,⟨(R u93 Z647 93),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z2616 u55 55) u59 59),(R Z3913 u117 117)⟩,⟨Z813,(R u98 Z1839 98),(R u61 Z2919 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3465⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2342,Z3763⟩,⟨Z706,(R (R Z1657 u95 95) u128 128),Z2671,(R Z3934 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z2997,Z4020⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,Z1184,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),Z2371,Z3830⟩,⟨Z761,Z1754,(R u61 Z2720 61),Z3955⟩,⟨Z936,(R (R Z1984 u47 47) u55 55),Z3112,Z4041⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
