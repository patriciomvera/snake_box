import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2546779 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 100617327796375) (lf 1630362445917470762) (lf 141838208024582)) (node (lf 30238650327047) (lf 5973286983) (lf 3383707) (lf 30238650327047)) (node (lf 56628540137479) (lf 5436448785) (lf 3440993) (lf 56628540137479)) (node (lf 25841409253391) (lf 1810525) (lf 102265050841116) (lf 25841409253391))) (node (node (lf 1188989885118226438) (lf 1414163272303001642) (lf 202317388120144) (lf 1188989885118226438)) (node (lf 32437673615379) (lf 50033081278475) (lf 3211559) (lf 32437673615379)) (node (lf 3288670247) (lf 133605361361107) (lf 3285391) (lf 3288670247)) (node (lf 11879702697) (lf 121510666272924) (lf 113261912113206) (lf 11879702697))) (node (node (lf 918828892453707914) (lf 103916399599773) (lf 7852679221) (lf 918828892453707914)) (node (lf 990895282651824268) (lf 7315497035) (lf 3359035) (lf 990895282651824268)) (node (lf 32438747488267) (lf 16443449557) (lf 3473789) (lf 32438747488267)) (node (lf 133603213615283) (lf 1585318752055656480) (lf 128658296356966) (lf 133603213615283))) (node (node (lf 1543675923) (lf 56630687948871) (lf 208914994659388) (lf 1543675923)) (node (lf 2214830097) (lf 100948774286038799349235726) (lf 3342667) (lf 2214830097)) (node (lf 1053937981860438154) (lf 1777753) (lf 126453501706256) (lf 1053937981860438154)) (node (lf 12685058227) (lf 1612345298024710182) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 9799024774) (lf 100617260679318) (lf 129758144512202) (lf 9799024774)) (node (lf 118209782145171) (lf 14564270279) (lf 3490077) (lf 118209782145171)) (node (lf 96218610196615) (lf 114912858316945) (lf 3539297) (lf 96218610196615)) (node (lf 1360112928808026126) (lf 6241869853) (lf 128653330300956) (lf 1360112928808026126))) (node (node (lf 1006739467) (lf 103366643826858) (lf 1990771) (lf 1006739467)) (node (lf 50031738740763) (lf 120410416455883) (lf 3244331) (lf 50031738740763)) (node (lf 89464347826477860678582280) (lf 133605092909203) (lf 3506545) (lf 89464347826477860678582280)) (node (lf 11879653521) (lf 778319) (lf 113262180548666) (lf 11879653521))) (node (node (lf 25840603750411) (lf 1548449) (lf 16443654356) (lf 25840603750411)) (node (lf 17044242358287) (lf 14027432139) (lf 3244349) (lf 17044242358287)) (node (lf 10994736874783114616842) (lf 48934106587159) (lf 3441023) (lf 10994736874783114616842)) (node (lf 133602945163411) (lf 63229100089443) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 5570256915) (lf 12027736550504451858438) (lf 3187075) (lf 5570256915)) (node (lf 10805813393) (lf 114363102478534) (lf 3162451) (lf 10805813393)) (node (lf 7315234859) (lf 729173) (lf 1294366) (lf 7315234859)) (node (lf 12416622741) (lf 127558852821158) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 2617368583) (lf 1405154423445291048) (lf 893035) (lf 2617368583)) (node (lf 118209782145159) (lf 15638077641) (lf 3490079) (lf 118209782145159)) (node (lf 100617059360903) (lf 1728595) (lf 3359079) (lf 100617059360903)) (node (lf 11812593830) (lf 6241820701) (lf 113260301500446) (lf 11812593830))) (node (node (lf 2885902347) (lf 1548349) (lf 1666395090623021106) (lf 2885902347)) (node (lf 33537319477275) (lf 120410416439435) (lf 3457327) (lf 33537319477275)) (node (lf 15637749927) (lf 5973385299) (lf 3375481) (lf 15637749927)) (node (lf 63225878454323) (lf 6376087583) (lf 128655343566906) (lf 63225878454323))) (node (node (lf 43433863667727) (lf 178126521466952) (lf 206715971502168) (lf 43433863667727)) (node (lf 10551960965571011592206) (lf 14832771277) (lf 3178821) (lf 10551960965571011592206)) (node (lf 129204361732267) (lf 12617996332616565440534) (lf 1179664) (lf 129204361732267)) (node (lf 1089973376486105234) (lf 133606435250403) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 14161207443) (lf 118211393151111) (lf 3285391) (lf 14161207443)) (node (lf 1482921) (lf 13893189830) (lf 3424599) (lf 1482921)) (node (lf 11611234445) (lf 51133398212635) (lf 1687630) (lf 11611234445)) (node (lf 16443154581) (lf 860263) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 892973) (lf 4765048839)) (node (lf 963870385950048390) (lf 1663051) (lf 3260709) (lf 963870385950048390)) (node (lf 819750800968704134) (lf 12470404365078758055954) (lf 3391851) (lf 819750800968704134)) (node (lf 3288719401) (lf 121510733455517) (lf 128653464518686) (lf 3288719401))) (node (node (lf 13624500363) (lf 11658617006051033448476) (lf 134156727763122) (lf 13624500363)) (node (lf 103914654638229) (lf 1053955576194228362) (lf 3424567) (lf 103914654638229)) (node (lf 15637881001) (lf 14564368595) (lf 3219847) (lf 15637881001)) (node (lf 11289920815357093109778) (lf 6241853473) (lf 133054732320846) (lf 11289920815357093109778))) (node (node (lf 936845489248239752) (lf 14228750536) (lf 7852630109) (lf 936845489248239752)) (node (lf 1302678) (lf 1695823) (lf 3342661) (lf 1302678)) (node (lf 129205167055019) (lf 972895731106496662) (lf 102264245534736) (lf 129205167055019)) (node (lf 7852171315) (lf 1892455) (lf 7852171315) (lf 7852171315))) (node (node (lf 116560313360530) (lf 1035941177416278150) (lf 3449251) (lf 116560313360530)) (node (lf 30239724216359) (lf 663631) (lf 3490139) (lf 30239724216359)) (node (lf 15906349229) (lf 120960977617098) (lf 1917034) (lf 15906349229)) (node (lf 1396146674501828630) (lf 860201) (lf 1396146674501828630) (lf 1396146674501828630))))) (node (node (node (node (lf 1138823) (lf 101167352135846) (lf 1630362445917274154) (lf 1138823)) (node (lf 47832447049751) (lf 7047028807) (lf 3211529) (lf 47832447049751)) (node (lf 10847144907794660253702) (lf 663625) (lf 3473761) (lf 10847144907794660253702)) (node (lf 1360113478899417126) (lf 6241869909) (lf 113260167282716) (lf 1360113478899417126))) (node (node (lf 92918464454791) (lf 1414163272303001626) (lf 202317388120112) (lf 92918464454791)) (node (lf 50029859659795) (lf 12175256455500821782538) (lf 3309863) (lf 50029859659795)) (node (lf 3825541159) (lf 120410819158163) (lf 3375473) (lf 3825541159)) (node (lf 97318524493969) (lf 121510263619740) (lf 119858981978166) (lf 97318524493969))) (node (node (lf 25840603766799) (lf 12685058205) (lf 7852679253) (lf 25840603766799)) (node (lf 1302559) (lf 6241787981) (lf 3391803) (lf 1302559)) (node (lf 58827831894059) (lf 14564368533) (lf 3359103) (lf 58827831894059)) (node (lf 133602810945683) (lf 1585318752055590944) (lf 133056342933606) (lf 133602810945683))) (node (node (lf 1812127763) (lf 47834057990151) (lf 208914457788476) (lf 1812127763)) (node (lf 88521357631633) (lf 12322848423588720623630) (lf 3359055) (lf 88521357631633)) (node (lf 1417261) (lf 5973401685) (lf 128652524994576) (lf 1417261)) (node (lf 12148170901) (lf 128108608643271) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 1105927) (lf 1515577) (lf 129758144512170) (lf 1105927)) (node (lf 100615985488007) (lf 15638012103) (lf 3359007) (lf 100615985488007)) (node (lf 127005338443943) (lf 114912858284177) (lf 3162467) (lf 127005338443943)) (node (lf 97318524510375) (lf 6241869901) (lf 133051376877596) (lf 97318524510375))) (node (node (lf 1812062219) (lf 12617998514) (lf 1666395641519816786) (lf 1812062219)) (node (lf 50031738707987) (lf 129207314784459) (lf 3309867) (lf 50031738707987)) (node (lf 11879653543) (lf 133605361344659) (lf 3391859) (lf 11879653543)) (node (lf 1466419) (lf 778271) (lf 117660227125306) (lf 1466419))) (node (node (lf 43432789794827) (lf 1515697) (lf 16443654324) (lf 43432789794827)) (node (lf 10551960966121102983190) (lf 14832738507) (lf 3277117) (lf 10551960966121102983190)) (node (lf 10994736881380184383498) (lf 12617996333166656897094) (lf 3473791) (lf 10994736881380184383498)) (node (lf 133603213598867) (lf 194620672491619) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 12013707411) (lf 127007486189767) (lf 3195139) (lf 12013707411)) (node (lf 434221) (lf 114363102478534) (lf 3277139) (lf 434221)) (node (lf 4094042157) (lf 729161) (lf 1425454) (lf 4094042157)) (node (lf 16443187381) (lf 127558852591782) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 4764852231) (lf 12416639157) (lf 7315742765) (lf 4764852231)) (node (lf 819742003734659206) (lf 14027399305) (lf 3522847) (lf 819742003734659206)) (node (lf 127005875364007) (lf 63228026216531) (lf 3424615) (lf 127005875364007)) (node (lf 11745444006) (lf 761933) (lf 117658348077086) (lf 11745444006))) (node (node (lf 5033385995) (lf 4094124085) (lf 133605898215603) (lf 5033385995)) (node (lf 51129505521691) (lf 129206509461643) (lf 3522863) (lf 51129505521691)) (node (lf 12416589993) (lf 6241820755) (lf 3424633) (lf 12416589993)) (node (lf 32439284424723) (lf 6376054815) (lf 119860592590926) (lf 32439284424723))) (node (node (lf 81605370723237347941498886) (lf 1679561) (lf 206715971502136) (lf 81605370723237347941498886)) (node (lf 10738720918) (lf 15906513101) (lf 3195205) (lf 10738720918)) (node (lf 102815948431499) (lf 119311441748167) (lf 85771570872336) (lf 102815948431499)) (node (lf 1089973376620322962) (lf 15705358563) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 14161436819) (lf 127007486173319) (lf 3293443) (lf 14161436819)) (node (lf 1482925) (lf 1712209) (lf 3490135) (lf 1482925)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 1753174) (lf 15906218155)) (node (lf 9002857885867424759956) (lf 7047274569) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 11208417415) (lf 33539064487963) (lf 15906472108) (lf 11208417415)) (node (lf 963870386419851398) (lf 50033081294923) (lf 3309861) (lf 963870386419851398)) (node (lf 1035923583082487942) (lf 12470512451469814947858) (lf 3457387) (lf 1035923583082487942)) (node (lf 3288719377) (lf 121510733389981) (lf 133051511095326) (lf 3288719377))) (node (node (lf 86321394720907) (lf 12685107381) (lf 133605831098546) (lf 86321394720907)) (node (lf 846764701413179532) (lf 1053962173263995018) (lf 3522871) (lf 846764701413179532)) (node (lf 1400875) (lf 14832804051) (lf 3375485) (lf 1400875)) (node (lf 102816619602099) (lf 6241787937) (lf 119861129461846) (lf 102816619602099))) (node (node (lf 936845490254913676) (lf 1630279) (lf 7852499005) (lf 936845490254913676)) (node (lf 1318945) (lf 44535523139599) (lf 3211591) (lf 1318945)) (node (lf 129204361715851) (lf 118761685926038) (lf 113259361976336) (lf 129204361715851)) (node (lf 4094107701) (lf 1612345848116297798) (lf 4094107701) (lf 4094107701))) (node (node (lf 116560313417877) (lf 1035945575462789254) (lf 3482023) (lf 116560313417877)) (node (lf 56628003282983) (lf 5436465169) (lf 3318163) (lf 56628003282983)) (node (lf 15906218125) (lf 14765744338) (lf 1982578) (lf 15906218125)) (node (lf 1396146674501730326) (lf 15638003880) (lf 1396146674501730326) (lf 1396146674501730326))))) (node (node (node (node (lf 1204359) (lf 101167352135830) (lf 1630361895557480490) (lf 1204359)) (node (lf 100615985488019) (lf 5973352521) (lf 3244303) (lf 100615985488019)) (node (lf 10847144912192706764806) (lf 5436416017) (lf 3490145) (lf 10847144912192706764806)) (node (lf 1360113478899417102) (lf 6241869901) (lf 119857237147676) (lf 1360113478899417102))) (node (node (lf 109962438189190) (lf 1414163272302936090) (lf 202317387923504) (lf 109962438189190)) (node (lf 32437673615371) (lf 12175328513094859710474) (lf 3326247) (lf 32437673615371)) (node (lf 7046766631) (lf 133605361377491) (lf 3457393) (lf 7046766631)) (node (lf 11879702673) (lf 778331) (lf 126456051843126) (lf 11879702673))) (node (node (lf 43432789811215) (lf 12684992669) (lf 958549) (lf 43432789811215)) (node (lf 18144022454287) (lf 5436448781) (lf 3506491) (lf 18144022454287)) (node (lf 58827831861259) (lf 16443482325) (lf 3383707) (lf 58827831861259)) (node (lf 102816619585683) (lf 1585318751787155488) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 3422740499) (lf 56630151012359) (lf 3129438) (lf 3422740499)) (node (lf 10805829789) (lf 12322848423588720590862) (lf 3457359) (lf 10805829789)) (node (lf 3288703019) (lf 5973401673) (lf 133050571571216) (lf 3288703019)) (node (lf 16443154611) (lf 127008828350631) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 1006706695) (lf 3825655861) (lf 129207784521898) (lf 1006706695)) (node (lf 118208171532423) (lf 13490512009) (lf 3408159) (lf 118208171532423)) (node (lf 100616656707719) (lf 114912791199944) (lf 3309923) (lf 100616656707719)) (node (lf 96768768688294) (lf 6241869853) (lf 100066161770526) (lf 96768768688294))) (node (node (lf 2885804043) (lf 12617998506) (lf 1666395641519816754) (lf 2885804043)) (node (lf 85232590957988797898440714) (lf 120410282221707) (lf 3326251) (lf 85232590957988797898440714)) (node (lf 12416524455) (lf 1089988771796639890) (lf 3424627) (lf 12416524455)) (node (lf 32439284441139) (lf 6376087639) (lf 119859250413626) (lf 32439284441139))) (node (node (lf 25840603750407) (lf 1450145) (lf 16443408564) (lf 25840603750407)) (node (lf 10551960966121102983182) (lf 15906480331) (lf 3350935) (lf 10551960966121102983182)) (node (lf 102816082665643) (lf 12617996333166656897046) (lf 3506559) (lf 102816082665643)) (node (lf 837769598330101906) (lf 194621209362531) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 14161191059) (lf 127008023060679) (lf 3227907) (lf 14161191059)) (node (lf 160532187676712) (lf 13960339658) (lf 3342675) (lf 160532187676712)) (node (lf 7315365933) (lf 14564360392) (lf 1490998) (lf 7315365933)) (node (lf 12685058197) (lf 127008761233574) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 2617434119) (lf 12416639145) (lf 7315742765) (lf 2617434119)) (node (lf 963857191810515078) (lf 15638143177) (lf 3178789) (lf 963857191810515078)) (node (lf 127005338427527) (lf 63227757748243) (lf 3457383) (lf 127005338427527)) (node (lf 1450033) (lf 6241755165) (lf 119857371365406) (lf 1450033))) (node (node (lf 11476770955) (lf 4094124077) (lf 134156727894226) (lf 11476770955)) (node (lf 85837127663781805736280084) (lf 129207314768011) (lf 3277107) (lf 85837127663781805736280084)) (node (lf 15637815465) (lf 7852433491) (lf 3449251) (lf 15637815465)) (node (lf 63225878470707) (lf 6375989279) (lf 126457662455886) (lf 63225878470707))) (node (node (lf 792721505079361672) (lf 1745097) (lf 206715971371064) (lf 792721505079361672)) (node (lf 1310879) (lf 15906611405) (lf 3260741) (lf 1310879)) (node (lf 129205167038635) (lf 118211661586583) (lf 86871082516496) (lf 129205167038635)) (node (lf 1482805) (lf 16242229475) (lf 1482805) (lf 1482805))) (node (node (lf 945853788350218387) (lf 127008023044231) (lf 3326211) (lf 945853788350218387)) (node (lf 12081004712) (lf 5436465229) (lf 3359067) (lf 12081004712)) (node (lf 12685025453) (lf 12765570287955625000986) (lf 1785946) (lf 12685025453)) (node (lf 1499191) (lf 7047274569) (lf 1499191) (lf 1499191)))) (node (node (node (lf 13355901063) (lf 33539064422427) (lf 7315726417) (lf 13355901063)) (node (lf 32437673631771) (lf 58829174317131) (lf 3326245) (lf 32437673631771)) (node (lf 1035927981128999046) (lf 120410953392339) (lf 3506539) (lf 1035927981128999046)) (node (lf 11879702701) (lf 121510666338508) (lf 100067235512366) (lf 11879702701))) (node (node (lf 112710479126669) (lf 12685107373) (lf 2007157) (lf 112710479126669)) (node (lf 990879889489035404) (lf 5436448843) (lf 3277113) (lf 990879889489035404)) (node (lf 32438747504683) (lf 16443416787) (lf 3391869) (lf 32438747504683)) (node (lf 133602945179827) (lf 5973352481) (lf 126458467762266) (lf 133602945179827))) (node (node (lf 936845490254913672) (lf 47834058006599) (lf 208914994790492) (lf 936845490254913672)) (node (lf 2214846493) (lf 44535523106831) (lf 3342663) (lf 2214846493)) (node (lf 129205167022219) (lf 118761685827734) (lf 117657408552976) (lf 129205167022219)) (node (lf 7852204085) (lf 1612345848116297766) (lf 7852204085) (lf 7852204085))) (node (node (lf 1237015) (lf 1646665) (lf 3514795) (lf 1237015)) (node (lf 30239724199943) (lf 5436465169) (lf 3375457) (lf 30239724199943)) (node (lf 1433647) (lf 14765744330) (lf 86871887822876) (lf 1433647)) (node (lf 1396146124410372118) (lf 1925227) (lf 1396146124410372118) (lf 1396146124410372118))))) (node (node (node (node (lf 1204363) (lf 101167352037526) (lf 129207851638955) (lf 1204363)) (node (lf 118208171532435) (lf 14027399367) (lf 3244315) (lf 118208171532435)) (node (lf 100617059377319) (lf 663569) (lf 3514795) (lf 100617059377319)) (node (lf 1360113478899384334) (lf 761947) (lf 126454307012636) (lf 1360113478899384334))) (node (node (lf 1138699) (lf 1414162721943142426) (lf 202317119488048) (lf 1138699)) (node (lf 50029859659787) (lf 12175328519691929477130) (lf 3424553) (lf 50029859659787)) (node (lf 3825606697) (lf 120410953375891) (lf 3482023) (lf 3825606697)) (node (lf 11879686289) (lf 778327) (lf 128655075131446) (lf 11879686289))) (node (node (lf 43433863553039) (lf 1548465) (lf 958517) (lf 43433863553039)) (node (lf 18144022421519) (lf 7315628109) (lf 3522875) (lf 18144022421519)) (node (lf 10994520702001000833034) (lf 1761367) (lf 3408255) (lf 10994520702001000833034)) (node (lf 133603213631667) (lf 1859683) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 3422773267) (lf 12027664488512367419398) (lf 3162371) (lf 3422773267)) (node (lf 10805829777) (lf 12322848423038629232654) (lf 3490127) (lf 10805829777)) (node (lf 4094009387) (lf 729175) (lf 1277980) (lf 4094009387)) (node (lf 12685090997) (lf 127558852821190) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1543626759) (lf 3825655849) (lf 1941613) (lf 1543626759)) (node (lf 118209782210711) (lf 14564335817) (lf 3473695) (lf 118209782210711)) (node (lf 127005875314855) (lf 114912656949392) (lf 3342691) (lf 127005875314855)) (node (lf 11812593834) (lf 761941) (lf 102265185058846) (lf 11812593834))) (node (node (lf 5033287691) (lf 12550815914) (lf 1666395641519685682) (lf 5033287691)) (node (lf 1286173) (lf 129207314800843) (lf 3359023) (lf 1286173)) (node (lf 11342766217) (lf 1089990970819895442) (lf 3252619) (lf 11342766217)) (node (lf 63225610018867) (lf 6376087631) (lf 126456320278586) (lf 63225610018867))) (node (node (lf 43432789794823) (lf 103366442483872) (lf 7852597337) (lf 43432789794823)) (node (lf 10551960966121102950414) (lf 13758980237) (lf 3547567) (lf 10551960966121102950414)) (node (lf 96218878664843) (lf 12617996333166656798742) (lf 3539327) (lf 96218878664843)) (node (lf 1089971177462849682) (lf 194621209395299) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 12013723795) (lf 127008023109831) (lf 3260675) (lf 12013723795)) (node (lf 1417385) (lf 13960339654) (lf 3359063) (lf 1417385)) (node (lf 12684992683) (lf 1794139) (lf 1523770) (lf 12684992683)) (node (lf 16443220149) (lf 1908841) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 4764917767) (lf 101717040857256) (lf 893005) (lf 4764917767)) (node (lf 963870386419851410) (lf 14564270217) (lf 3227941) (lf 963870386419851410)) (node (lf 127005875298439) (lf 63228026183699) (lf 3359083) (lf 127005875298439)) (node (lf 3288719405) (lf 761885) (lf 126454441230366) (lf 3288719405))) (node (node (lf 13624254603) (lf 4094124061) (lf 134156727894194) (lf 13624254603)) (node (lf 85837127663781805736280076) (lf 981897982156300426) (lf 3309875) (lf 85837127663781805736280076)) (node (lf 12416524425) (lf 7852433429) (lf 3187075) (lf 12416524425)) (node (lf 63225610002451) (lf 6241853521) (lf 128656685744206) (lf 63225610002451))) (node (node (lf 936836693155217544) (lf 1745101) (lf 206715166064696) (lf 936836693155217544)) (node (lf 10738720918) (lf 15906480269) (lf 3293509) (lf 10738720918)) (node (lf 102816082649227) (lf 118761685926086) (lf 100065222246416) (lf 102816082649227)) (node (lf 3825639475) (lf 16242262243) (lf 3825639475) (lf 3825639475))) (node (node (lf 99516339626131) (lf 963883583378350214) (lf 3350935) (lf 99516339626131)) (node (lf 1368103) (lf 5436465225) (lf 3391835) (lf 1368103)) (node (lf 15906250925) (lf 12765570287955624935450) (lf 1884262) (lf 15906250925)) (node (lf 1396146674501828646) (lf 860233) (lf 1396146674501828646) (lf 1396146674501828646)))) (node (node (node (lf 13356032135) (lf 32439015923739) (lf 7047094321) (lf 13356032135)) (node (lf 50029859676187) (lf 58829979639883) (lf 3162407) (lf 50029859676187)) (node (lf 1384489) (lf 133605092925651) (lf 3539307) (lf 1384489)) (node (lf 97318524526737) (lf 121510666338460) (lf 102266795671606) (lf 97318524526737))) (node (node (lf 918828891648401546) (lf 12685107357) (lf 958579) (lf 918828891648401546)) (node (lf 990895282853224596) (lf 6241755211) (lf 3309881) (lf 990895282853224596)) (node (lf 58827831877675) (lf 14832836821) (lf 3416479) (lf 58827831877675)) (node (lf 102816485367955) (lf 1585318752055656528) (lf 128657491050586) (lf 102816485367955))) (node (node (lf 7674638256168252833928) (lf 43435608825863) (lf 208914994790460) (lf 7674638256168252833928)) (node (lf 2214846481) (lf 12322848423588720623686) (lf 3162443) (lf 2214846481)) (node (lf 837765199746654346) (lf 118211594469526) (lf 119856431841296) (lf 837765199746654346)) (node (lf 12416622771) (lf 1612345848116068390) (lf 12416622771) (lf 12416622771))) (node (node (lf 30238650327059) (lf 5436416071) (lf 3547567) (lf 30238650327059)) (node (lf 56628540203047) (lf 663629) (lf 3408225) (lf 56628540203047)) (node (lf 26941189349415) (lf 14698561738) (lf 100066027552796) (lf 26941189349415)) (node (lf 101717107957927) (lf 1630362445917470794) (lf 101717107957927) (lf 101717107957927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbb22e2c28f04b1 0x6122e3c2f1050e 0x151424545c98086 0x172e1f885768917) (w 0xdb22e6c5350a65 0xf441f345cf851e 0x174e19480088ba3 0x1402257c545095d)) (q (w 0x1142299c5330a6a 0x2a42d745d587e2 0x122c27e45d78b7a 0x11922edc0cf0bb3) (w 0x124423e85dd8a9a 0x150c23245df819e 0x151427e44818902 0x178e2a285428bc3))) (q (q (w 0x179e23285e589fa 0x151426045e9878a 0x17ae18385608983 0x14522f6c3070aa9) (w 0x178c298451588f6 0x17be2ea85e388ca 0xfea2f8c2af06f1 0x4c41fd45f38522)) (q (w 0x17de16485c48beb 0x151429145f985de 0xc2c12c45fb8a86 0x171c13d43098612) (w 0x11fc24945fd85e2 0x17fe0ac81928927 0x812300c0ff0305 0x12bc2914603838e)))) (q (q (q (w 0x181e0e382288c0b 0x123a22ac5e308a9 0xbba304c4b10a4e 0x4ac08e460b84b6) (w 0x812306c18f0326 0x2a4066460f80fa 0x17e62fc82f08c23 0xfaa309c1430309)) (q (w 0x72c0044615822a 0x186604780d88c2f 0xc7c1ad83410869 0x18760f5844c8c37) (w 0x187e223823308bd 0x18860cc83f90845 0x188e143828f06b9 0x3b2312c1df0399))) (q (q (w 0x17da313c4710932 0x44c1f445f78672 0x11c426a82508c53 0x18ae0ab800889ab) (w 0x1392316c5070a09 0x141c27344e58a4e 0x11e623c84b889cf 0x13d225cc5d90785)) (q (w 0x14fc26144f58a8a 0x94423b84d88987 0x9bc17445d9893a 0x15262a484648c5f) (w 0x12c2318c32506ad 0x6ac111463388f6 0x13c629a84f08c6b 0x152a277c54509dd))))) (q (q (q (q (w 0x12c623284b10a4e 0x11fc2594637830e 0x53e0a7818e8967 0x124231cc53f0a79) (w 0x14141e1449188fa 0x67407a447d88fa 0x6e423884b48c77 0x134412844718932)) (q (w 0x3b423b849c8933 0x12760d0863a88ef 0xdfc25ac35505e1 0x61c25784fc8c77) (w 0x18f61588008895f 0x15c231fc3c90aed 0x1c431e46418752 0x138e2a284e28c7b))) (q (q (w 0x14fc27b464389fa 0x19161e8843a89ef 0xfaa323c2b106f1 0xfc41ef46498226) (w 0x19361e485988c97 0x1824067459b8b36 0x141c2a64609830e 0xa3c164830e8a9b)) (q (w 0x1492187c2ef05e2 0x151428b447b88f6 0x149613982ee8a2f 0x151611b81430449) (w 0x193e07780f3042d 0xaea296c5350a59 0xb2c15c46518592 0x8aa329c37b06fe)))) (q (q (q (w 0x3fc2de41c5838a 0xeac2b446558b46 0x115e29884568caf 0x23432cc0870011) (w 0x77c0f3822a8cb7 0x8bc0b7816083cf 0x14dc233465d8456 0x3b400084950cbf)) (q (w 0x14ae29f852a8cc3 0x2331c1430311 0x22233c46908ce 0xbba042c08b010a) (w 0x10fc2174469803a 0x199e1d285748ccb 0xd62334c1e1039d 0x11fc263435984b6))) (q (q (w 0x131e21f846088ff 0xbc2335c4c10a75 0xc1c213466d855e 0x146e293851a8cdf) (w 0x5d60b78175031d 0x1462293c12b031d 0x7840e645198a7e 0x19ce1e484048ce3)) (q (w 0x61233ac47f0441 0x14dc27446058c0a 0x14dc26f44e989a2 0x19de208846289bf) (w 0x9e233cc44d086d 0x19ee1af835b0512 0x109233ec32506fd 0x14d4289467f8822)))))) (q (q (q (q (q (w 0x1a0613782f08a27 0x1a0e00d801f06bd 0xd72342c33f04b1 0xa5c12c45f78bee) (w 0x9c41af42978682 0x1a2619d82588d0f 0x100a345c15b0325 0x197c268468d8a36)) (q (w 0x1982268c2510002 0x113232fc1ad0366 0x71c104468f83de 0x1a4e0e3822e8d23) (w 0x2622ecc5d901d9 0x95c1d0469580e2 0xc1c1e2439f873e 0x1a5e28385288743))) (q (q (w 0x10d234cc32506b5 0xc841bd869b868a 0xba615782e88d3b 0x16762ce80430aad) (w 0x22238c47101d9 0xdea34fc0890122 0x10ea350c37f0596 0x10fc22a46a3838e)) (q (w 0x1a962f383c088ab 0xdcc353c4f70a8d 0xe941c386a988ca 0xa6c15084d08d57) (w 0xa8620883fe8537 0x8a2356c0a90195 0x32a357c1e503de 0x38c06a46b1813a)))) (q (q (q (w 0x1ace137835e81c7 0x64a35ac38706ed 0x1a5c28245278a4e 0x1a5e0e384368a0b) (w 0xfce1f983030841 0x1ade0f581df0871 0xf12349c15d0d25 0x153427946b985ee)) (q (w 0x1aee1a7854d88ca 0x57a35ec54708c9 0xe5c35246bf82e6 0x1b0e1c386a48d83) (w 0x119429e853f0a8d 0x94229fc45d0a7b 0x14ec22f44d989b2 0x150c2f083be8a8f))) (q (q (w 0x13ce28384f28a87 0x153a35dc0830d75 0x119411386c588fe 0x1b1e1598008844f) (w 0x12ea364c0db01a9 0x7e42a784bb899e 0x741ad44cf88ca 0x9c417846cb86ae)) (q (w 0x1b3e079841a8d9b 0xd5a368c4bb03f9 0x46a369c6cb04f2 0x46e10182050036) (w 0x119236ac0830195 0x85410145fb8bf6 0x1b6613983ec8daf 0x17d61f385f507d9))))) (q (q (q (q (w 0x94236dc0a906ed 0xec423244d789ae 0x1b7e1e384348dbb 0x10d421d81e50899) (w 0x14ce29984508dc3 0x9422a1c54308c9 0x141c27c44e989d2 0x1b16362846489f3)) (q (w 0xada371c08303f1 0xade20584090072 0x1442362c6c50445 0x17941e145118bc2) (w 0xdd22f0c3870dba 0x8aa2f2c4650d4e 0x1bc00446a7847e 0x1b9613783568dbb))) (q (q (w 0x1a3a373c6dd06b5 0xec435646e9868a 0x1ad61d286b48d5b 0x1782361c3a50d85) (w 0x11cc00045e18756 0x11d623a800088e7 0x2235c46b0001 0x11bc000446d88da)) (q (w 0x11be24a80ec8003 0x3b224ac49701d9 0x129c09440ed8936 0x94626982508253) (w 0x119224bc54f08c9 0x14d409444658a96 0x122628384888253 0x127a24dc5370a15)))) (q (q (q (w 0x14e4235449f8a6e 0x94629c825088d7 0x1252236c52f08d9 0x148400044958a5e) (w 0x11ce27d84728003 0x1292253c4fb09ad 0x133425644a5899a 0x11d62668474895b)) (q (w 0x1aea266c3b30da9 0xa142ec44d38766 0x13ee003865c89af 0x12da283c5fb0849) (w 0xcec34d44b788e6 0x10dc19e843a8a17 0x148628d8464867b 0x14be131825d09a1))) (q (q (w 0x143a29ac3110dbd 0x14e61e6853788ea 0x141a2a5c3110871 0xc441bd45078822) (w 0x1a6e13a835e8a9f 0x1aee2ee84910195 0x106a36ac1a701e9 0x1f41ae46df82e6)) (q (w 0x183e0d5860e8dd7 0x1762305c60b069d 0x10822ecc419082e 0x104421046ed8bf6) (w 0x1bc6188835a8ddf 0x1bce04f838d06e9 0xd7a37ac1ab0455 0x136c13446f784b6))))))) (q (q (q (q (q (q (w 0xc6e274831a8df3 0x150a274c29f0d51 0x11d426e454385f2 0x1bee208845c8d53) (w 0xd741ab8071065d 0x1bf61e3842c865f 0x117237fc3d10dc1 0xf442044701888a)) (q (w 0x1c160de80f48e07 0x1a6a383c0710011 0xa241b6469b8122 0x1c2e12d835c8e13) (w 0xb1e16382bf07fd 0xdf237dc43f0df5 0x128c081470d856a 0x1c3e21e84368947))) (q (q (w 0x1c461f6828b07d1 0x1132251c4730945 0xb2c15b471384aa 0xd7215bc3d10e06) (w 0x19a4116471584ea 0x32a38bc22f0cd3 0x57411644b98972 0x1c6e130834a8e33)) (q (w 0x108238ec07309f5 0x9b4197471f882e 0x1f4378432f84aa 0x1c8614c837c8de3) (w 0x80a15cc2b906f9 0xf1c3874723838e 0x1c9604680088e1f 0x1c9e1cd839904b1)))) (q (q (q (w 0x102420682d50dbd 0x1ca625481488dbf 0x46223ec47d0bb9 0x1cae1f483e7003e) (w 0x82410381df03a1 0x1c52045c08b022e 0xb442e242098122 0xc9c1bd45c5867e)) (q (w 0x1524296842a8e2b 0x1cb61f783e68857 0x43c0ddc1bb01e9 0x1534189871a8e5f) (w 0xb4616882588e37 0x1bba398c1c70455 0x71c08d46ef85f2 0x1cd606483748e67))) (q (q (w 0xdf239bc0030125 0x9bc1f347398dbe 0x96c1e483da8e77 0x1cfe13882ee8e7b) (w 0xbb23a0c2af0e71 0xabc1be42b38566 0x6426d82668e87 0x136a3a2c3dd04a2)) (q (w 0xb2c34244db84a2 0xca4044835a8e8f 0x1d2e194835a8e93 0x1a223a6c26f05dd) (w 0x11b439442cb8596 0x14141e2468982ce 0xcac1bd45058842 0xd7403886e48e53))))) (q (q (q (q (w 0xa542fa474f84de 0x14cc1e2475187ce 0x1d4e189834c8a67 0x8aa3aac3130695) (w 0x8ec07a47578c2e 0x111c22285d88eb3 0xfe167803e8eb7 0x11323aec3d10be9)) (q (w 0x6c38346cf8d9e 0x1d7e04680d88e0f 0x17e23b0c3d10819 0x1a1c138835d0672) (w 0xfdc1fc85d884e3 0x1d8e0ae822e8d0f 0x1d9605080a508e9 0x4541f684070325))) (q (q (w 0x28c05384728ecf 0x1dae0f0822e8ed3 0xf1c396476d845a 0xd0419c84348e5b) (w 0x1dc612280f48edf 0xf443b747738486 0x1dde21f84508eeb 0xb8a3bcc01f0325)) (q (w 0x72c115477b8c86 0x1dfe227845c8efb 0x1d6229ac5350541 0xec40664759847a) (w 0x9ac12c4781813e 0x1e1607b81928f07 0x19da070c0e10af9 0x15f611b85450cd6)))) (q (q (q (w 0xbc23c3c0f707d9 0x1c1c1ae47898562 0x12cc0c2478b86ae 0x19fc0a186048f1b) (w 0xdf419d82d08c0b 0x7940e642d186fe 0xbba3c7c43b086a 0x3d2328c2f10ca2)) (q (w 0x17dc177479182e6 0x105620a845e8bef 0x10ea3c9c08701a5 0x79421d4795864a) (w 0x10ea0f2c325086a 0x1e5e19281e5039a 0xb423ccc113040d 0x23413842d1850e))) (q (q (w 0xfb4098811884e3 0x14dc1e7479b87ce 0x103435f84088a6f 0x1e7613783ec8d7f) (w 0xbb21f0c25b07c1 0x1e6a168c2f105a2 0x136c133479f84de 0x1e86295842e89b7)) (q (w 0x60a31dc2b10c75 0x18ec33347a38966 0x195c043808d0012 0x199e0da81f68c77) (w 0x18ee32b863b01b1 0x9bc34085f70d65 0xce41a985f88bef 0x195e13783ea86a7)))))) (q (q (q (q (q (w 0x106a31dc63b0c81 0x9b41ae417982f2 0xe9c31d85728c83 0xc0038098874f) (w 0xcb419d837c8c77 0x50433047a586fe 0x1c421c413d827a 0x6b411982208f4f)) (q (w 0x1eae208845e8f53 0x1eb623584a10209 0x10323d7c3c90859 0x15523d8c40b059a) (w 0x156a3d9c04700a2 0x1ece3d985910086 0x62217ec2fd084d 0xbe428244b18962))) (q (q (w 0x1ed602885de8a0b 0xf1231bc0ff0c6d 0xd323bdc2f90ef6 0x2742c147b78106) (w 0x15423dcc5a90b22 0xbe417147bb860e 0x102c0bc822c8f7b 0x19d424b41798f62)) (q (w 0x12ae23984aa8ceb 0x5340c747bf828e 0xcf430e47c181ea 0x1cc1bf47c3886e) (w 0x9de38882768f8b 0x8b23e3c3d107d1 0x3d23e4c14d02ea 0x6442b547cb8426)))) (q (q (q (w 0x11dc28783cc8f9b 0x1f4614f82de8f9f 0x4ce099812d0321 0x3623e9c08701b1) (w 0x8543e546598cb2 0xe1c1cb85848f97 0x1f5e21f85b88fab 0x1b822b2c43f0ac9)) (q (w 0x9842d047d98ede 0x1f7606a85688fb7 0x24a2a5c43d0a95 0x6423efc35b0d96) (w 0x4240c847e1822a 0xb4c148830c8213 0xb4e00d81908523 0x49c0ed82c309ad))) (q (q (w 0x117c22e842102d6 0xe4204430d8846 0xbe41e144d78816 0x1f961f884228fc7) (w 0x1bb23f3c29f06ed 0xa541fd46ed8822 0x1fae0a184008fd3 0x17423f6c3870b29)) (q (w 0x223f7c2950512 0xd402047f1856a 0xa3402e805901d2 0xd9c2b9428d84a6) (w 0x1fd629184208fe7 0x1fde1ab828b0da5 0x81c101806f03a1 0x1fee126818e8ff3))))) (q (q (q (q (w 0x6423fec15b031d 0x171a3ffc1350262 0x1b7215dc2530576 0x171e115822d02ae) (w 0x20061c0837b0fa9 0x11d2020c0370081 0xfa401c4d90092 0xec436d403f806e)) (q (w 0xece1d987b68db7 0x1bca3a9c3ad0ea5 0xec430846f38762 0x14161d485048763) (w 0x1c6a045c0050115 0x1404d4611875e 0xeb43aa4097812e 0xeb61d487bc8137))) (q (q (w 0x1dea38dc3a90fc5 0xea42a147558752 0x13a61d784e88a87 0xdea33cc33d0cf1) (w 0xf241ee477b8702 0x1ef615782d08f6f 0x9ea13cc27906b9 0x17f215dc6510576)) (q (w 0x1c441fd45fd8072 0xbe417247e387d2 0x102401c815e900b 0x1ec420d48078816) (w 0x9dc1f648098816 0x202e15882d084ef 0x1f0a406c23b0455 0x43c1e9480f838e)))) (q (q (q (w 0x7404a48118cf2 0xe361c685749027 0x125624a84c90471 0x8aa264c3f108a5) (w 0x5640c747c58f8a 0x205e1928434902b 0xdfa40cc3250d95 0x9040dd42b5856a)) (q (w 0x6ea120c22f045a 0x81240dc1a70352 0x6e0e387230036 0xd6c1af82890d09) (w 0x20240bb840a8d0b 0x102e0cd855482ef 0x1dea40ec0890409 0x1cbc103477b8622))) (q (q (w 0x14f4263472f840a 0xdd42a584608a7b 0x166c1f883dc8a97 0x207e13085908b37) (w 0x19f2410c1b503f1 0x10442bc48238072 0x16d407f85a0904b 0xec404e8584904f)) (q (w 0xf242de4829819a 0x15b404185729057 0x1e8e3d18496905b 0xc94350868506f5) (w 0xa2c14a8630905f 0xa1c14786308517 0x2415887f6852b 0x18c421c83e300de)))))))) (q (q (q (q (q (q (q (w 0x1d1c1a2850b1032 0x20bc33e828b04b2 0xa2e192837b0d42 0x8121a2c1550c0d) (w 0x106a1f1c1c90f4e 0x77407642d785ae 0x144304441b8246 0x2ec01e839c8c13)) (q (w 0x10443f5403d817e 0x8f40a986068d43 0x1d1e037835a8c0f 0x3dc3f147a780e6) (w 0x20c6293856a8fef 0x20ce05480430199 0x129a2f1c5e308a5 0xbfc38f4835871e))) (q (q (w 0xe4c1c784d88e3f 0x1c1c0ae86ae906f 0x1a8c30187230cf2 0x180e4078697038e) (w 0x20d234bc36b0d71 0x14341e646a38726 0x10fc22387ce8d5f 0x1b6608a86d88d73)) (q (w 0x4123e7c1130321 0x4160c181850022 0x44c3f181350f9d 0x5408146298c52) (w 0xfa43ff87e2906b 0x1dfe3bf83be9073 0x83423b483b8d46 0x1a8c22e4477841e)))) (q (q (q (w 0x11bc24f8104907b 0x127e118824e820b 0xf0a41fc51b0801 0x13741344841870e) (w 0x1a8c380426988ea 0x108438f8303094e 0x20ea26ec53b0a46 0x14ec26e841f07ee)) (q (w 0x1c0630f80ec89bb 0x145c316853b09ba 0x65c20886a10a3a 0x446088819089bb) (w 0x119a41dc2b10e0d 0x20fc2324843814a 0x13dc2a548458822 0xc1c420454b8c72))) (q (q (w 0x211e04084669083 0x184007828509a1 0x11841628029066e 0x33406583c10786) (w 0x18b429d80b7016a 0x131426084890922 0x8dc04e83970446 0xe1c25c40298756)) (q (w 0x7da030c3ab0152 0x89a05ac20f01f2 0x7f205bc0a10366 0x198211bc1890192) (w 0x8d411b80fd01f2 0x2dc1138221014a 0x11fc25d84b30f52 0x1c3c22f40b7892e))))) (q (q (q (q (w 0x28442142c58fd6 0xeae03f8846866f 0x19d2230c36b077d 0x110421644898286) (w 0x110628680ed0796 0x12e6026804908e5 0x13061c380a90a95 0x812262c04f0ec9)) (q (w 0xf4413b454b8f86 0x2a431a84c08cc3 0x3d40de811a8983 0x19d61e488448c6b) (w 0xf2435e85190809 0xec602883b08e1f 0x81a3d4c1070ff1 0x62406780f700fa))) (q (q (w 0x162e21f858a9087 0x6e2332c3130cc9 0x176c1e241b9896e 0x211e0ab822c896f) (w 0x2b623684870159 0x156a033c0670371 0x177a0dcc30705f2 0x67c0c74045808a)) (q (w 0x21264168568890f 0x642425c051019d 0xd241ba484d820e 0x17ec213434989f2) (w 0xaf402688028bf7 0xddc3c083170662 0x13dc142849306ea 0x1af423e84970d4a)))) (q (q (q (w 0x1aea18bc09f0712 0xcc635285dd0692 0x13621a4c3870abd 0x12621c8c3950722) (w 0x2a4198439586d2 0x200e05486ba8663 0x1fe20a5c4ab0295 0x20c2d144ab821e)) (q (w 0xaf41bb45bb8b76 0xe1435e847d09ee 0xa9601982a4909f 0xf4a428c687084d) (w 0x6d4362485387ca 0x118617b84608d8b 0x1dda42ac1c10455 0x16da2dcc5b906ce))) (q (q (w 0xbcc02d47778822 0x2166129875c90af 0x161402880dd1051 0x216e2d685b30b2a) (w 0x217606e80df0aa5 0x216a08cc1190fc5 0x3842aa47818f02 0x1442c740e190ba)) (q (w 0x66c2ad485d8b52 0x218606e86b090bf 0x20a42c0c7810b01 0xd2406f88328f03) (w 0x1b6e27c84910db6 0x1b5606f86d50aa1 0x15a4414c0dd0acd 0x204e03788129067)))))) (q (q (q (q (q (w 0xec62ac83b10abd 0x109c0c383f90f59 0xbec2a847ad8336 0x218e0dc83c285f7) (w 0x5ce3b081730e05 0x16062c7885d0b01 0x15c22c1c3970b05 0xe1c431476180a2)) (q (w 0x219617c857090c7 0x37c2b448678786 0x7fc3f148698aa2 0x21b62a1857090d7) (w 0x252437c77708c5 0x46c1018205022e 0x3a40d3824e90e3 0x1524278860a834f))) (q (q (w 0x14fc20e84508c17 0x182a20ec5490b9a 0x12da305c5e905e6 0x180a25bc7b30372) (w 0x8f41a2460387a2 0x46e40d811a90e7 0x81c101881307d9 0x1e52409c10f07a2)) (q (w 0x1f8c37f861b0402 0x19ea43ac32507a2 0x21de103835f003e 0x12dc074833f0745) (w 0x12dc2e7805706c2 0xd841a0837b052e 0xdfc31882ad006e 0x10e403e83e50012)))) (q (q (q (w 0x81440e82030876 0x1ee201bc3250d36 0x124c06780cb00a2 0x219c13685090e4e) (w 0xa2c1c0820107d6 0x15e192837b105e 0x1a641af83e50fb1 0xdc02b807d040e)) (q (w 0xbe42f44037864a 0x2243f8837e80af 0x2022145c8770122 0x1b5c10386dd1046) (w 0x3bc087869b07a2 0x8541458325042a 0x66c302428b864a 0x19f214bc043060e))) (q (q (w 0x1e2400442ad855e 0x1a6c359826f0112 0x191c36e87948747 0x1dbc30d850b1032) (w 0xab41d183d30dc2 0x1ab442d42ad864a 0x219c28484930b02 0x66c1d843a38faa)) (q (w 0x1e0439a885a8763 0x142427e849309ea 0x12de3ea83a310ce 0x1862b780610ae9) (w 0x1b3a27ac8630ae9 0x81421b835510b2 0x13d22c0c3d1063e 0x93a2edc7b30bb6))))) (q (q (q (q (w 0x15c430481950ee6 0x1f407b85db01d2 0x69a302c2050406 0xd541f641a7848a) (w 0x215c1e246098866 0x96c402461b86c2 0x13f4304861b06ae 0x33c247848b09ca)) (q (w 0x6a401d805101d2 0x176c2b883a30dba 0x81c048807d0dae 0x1b4a1abc215021e) (w 0x1e412a831f0686 0xe04074803b017a 0x122c27e88670746 0x15c40048051019e))) (q (q (w 0x1f404880890bb6 0x217a044c35701e2 0x12cc24981870762 0x2f63d984f50a12) (w 0x17c31185cf04f1 0x12dc05e80e90076 0x4ac188831f0012 0x72407b812f021a)) (q (w 0x224102820710ee 0xd2201dc357042a 0x21842b3405f860e 0xd0437240898ade) (w 0xc2c12c831f0872 0x9bc34082ef0592 0xfac3f486e4817b 0x9bc05e82010c12)))) (q (q (q (w 0x4363a8835c817b 0x4be359826f0866 0x9e607888110dad 0x15cc40e86930011) (w 0x71c43987cb0036 0x45c2e9835e8037 0x181c34f869107ca 0x15cc33c83d301ea)) (q (w 0xb260e3801b101a 0xd5e1cb809d0af9 0xf141d1c2f90b05 0x1443aa43b18782) (w 0x436137810c891f 0x12de2c585d50b0d 0x18ba272c5f305dd 0x17cc372832f1076))) (q (q (w 0x9bc39d87510bea 0x3c4255432f8fc6 0x17ac2b285d48957 0x8fc074824e8afb) (w 0x173e137835c8b07 0x115a2e9c15d0819 0x2a42d944578902 0x33c065805110ba)) (q (w 0xd6c384835e8bb7 0x181e1f884568beb 0x2fa304c26f0bf1 0x6a408d461b81d2) (w 0x120422c87f48237 0xbe41f885ef0a86 0x18c643587c28c47 0x19dc22e82350d71))))))) (q (q (q (q (q (q (w 0x11ec31c86a10c42 0x13f428184ff0a2e 0x3b222ec4110782 0x4bc10244ff832e) (w 0x10741df40bd817a 0x203a097c5dd0c5a 0x20ca1a2c34507a6 0x12ba20ec0f50486)) (q (w 0x12be02183a10336 0x10ec00385810129 0x201c0de815f040a 0x1f8c08b80f51012) (w 0x6ac014411787a2 0x3cc0d386790ace 0x3dc2578551022e 0x15bc0be83d10fc6))) (q (q (w 0x21c41568036895f 0x15d407a8729037a 0x159c1c08387034e 0xa5c1ab845d0aa2) (w 0xf640be84af0af2 0xa2c01d42ad8ade 0x43c1e888130f3a 0xa2e11884888077)) (q (w 0x15440d480e9049e 0x159c01d8579052e 0x43c10181ab0052 0x1e8a156c56f055a) (w 0x654101814301ee 0x45c12781bd0af2 0x15bc0be841d01ea 0x117641981a701b6)))) (q (q (q (w 0x57c01a829100b5 0x20243ce83e9100e 0x57e08783d11026 0x8c40af84890af1) (w 0x6a4101824f0356 0x15440d3845d021e 0xab406d80df1066 0x1fda148c17d0ade)) (q (w 0x50c42287a3078e 0x14640d582c4855b 0x120435e84890a76 0x6c42088440858b) (w 0x12fc10880eb0c3e 0x11441fb83f90d46 0x4bc298853b0a56 0x10fc22a84810d7a))) (q (q (w 0x1092075c56f0af6 0x6c4220412f90a2 0x7d414880ea8363 0x10c42140eb87b2) (w 0x130c2a2429181be 0xa6436d43f7891a 0x21d429481730aea 0x66c01d8425022e)) (q (w 0x5f42a880df060e 0x2426b840f0ade 0xd843f982090e92 0x57a01dc3d101d6) (w 0x69c07481170352 0x1eb201dc17d0076 0x61c0a08063002a 0x66c14880cd0bbe))))) (q (q (q (q (w 0x7d406f8043060e 0x1244240852307b2 0x5624b84b30bba 0x45e3a786c70c5d) (w 0xedc08b83bd10cd 0x93c0ca812f05e6 0x3a407a81d50486 0x148c00a8551034e)) (q (w 0xda4104848109fa 0xd8401d84ab0fe6 0x1aea00ac56f01d6 0xa40d5820500fa) (w 0x544148567013a 0xa5c2a840158ade 0x181201dc56f0af2 0x3d422e8037037a))) (q (q (w 0x159c0d387f3017a 0xec2bc856f06ae 0xa2a01bc01501d6 0x6a413c824f0356) (w 0xd5c2b380e9006e 0x5401d856f0af2 0x14ec3518700806f 0x120429f8199032e)) (q (w 0x10441b5843f055a 0x12ac2b785790af6 0x560758015006e 0xfc4183819b084d) (w 0x15dc2408523006f 0xfca01dc0150aa2 0x12f431384d50832 0x115c22284470422)))) (q (q (q (w 0xfc438f85310baa 0x19f205ec4810a46 0x1fcc40c87490fe2 0x130405e857506c2) (w 0x47c0d4824f0462 0x7d40d380e90c6a 0x15dc24b847f0d7a 0xa43078860817b)) (q (w 0x201a075c8290ace 0x114c1b4830d081e 0x15ec1f8843f0bde 0x3ac0d380bd07aa) (w 0x148c298853b0922 0x15bc2bb84810bba 0x2f601d801502fa 0xb1208bc3f10bf5))) (q (q (w 0x18d420881a9093e 0x5f401d81a701d2 0x5405e85790ade 0x3ac04e83f68077) (w 0x19d42bd409d8ace 0x15dc0a1809d0076 0x5405e856f0af2 0x158c20887e4802b)) (q (w 0x16bc01485868077 0x170421f87aa8053 0x542b4409d8b86 0x187c26e8104802b) (w 0x12cc291853b0c42 0x1044350851f0a2e 0xf1c1e885790286 0x58c0fa83d90c62)))))) (q (q (q (q (q (w 0x15bc10a821301ea 0x3401040bd802a 0x3ec0cc8129030e 0x129c223848301da) (w 0xdc38f845304a2 0x14c4259836906d6 0x125c2a484570a46 0x2f42bb83f10902)) (q (w 0x84c07a81630416 0x1762006c015042a 0x14f422f86a30362 0x14ac240853b087e) (w 0x176441e40218d7a 0x104401040bd81da 0xfe405e82330c3e 0x14c429d845307e2))) (q (q (w 0x1154240836906d6 0x82c006857b087e 0x85410980f502c6 0xec2006c0150ade) (w 0x14fa00ac48109fa 0x4ec12040218822 0x206c11540bd8522 0x2f42a8858301d7)) (q (w 0xc5405640bd847e 0x24402485730626 0x177c35d842f0016 0x80c03e81ab0dba) (w 0x2f4077810f0e5e 0x177424880af0432 0x1af429584970966 0x3411f87310af6)))) (q (q (q (w 0xe1c1bd8574817b 0x10bc01083110702 0x8ac38c81ab0af2 0x10fc35e852b017a) (w 0x3411f87310af6 0xb241b386a4817b 0x340e3860304f2 0x219c157862e81f7)) (q (w 0x13f417987f30af2 0x11f435280210aea 0x15ec21f83170902 0x2f42b3839701f6) (w 0x154408d8582817b 0x5f42408523006e 0xf0207dc577001a 0xf1c1b383dd0a22))) (q (q (w 0x3c413c86790036 0x71c391873301ee 0x219c15784088037 0x15d427e840f0af2) (w 0xc5c240853f0042 0x6c2bd83d5087e 0xfc407d8567072e 0x340be80bd0aee)) (q (w 0x2f61e485788037 0x85407a823d0e61 0x416006801b0426 0x8aa08dc1550459) (w 0x46c1eb87e303fe 0x3d411e81050237 0x3400d8213042a 0x15ec21f85e2820b))))) (q (q (q (q (w 0xfc40afc3450253 0x3d411e81050aee 0x6c1058213042a 0x8fc398401b801a) (w 0x3ac12741059052 0x46c07a40eb847e 0x4140758213042a 0x8fc06d80df0aa2)) (q (w 0x57c07a40eb9052 0x3ec1058213042a 0x8fc075857707e2 0x36006801b1052) (w 0x15f200dc03b0ac1 0x120429885e9060e 0x3ee2f5867e81d7 0x154a006c00d0ad1))) (q (q (w 0xbbc0dc4105860e 0x1b04082411b85e6 0x39406a41058bd2 0x58e04780d682bf) (w 0x920b9c0e701a9 0x9602a805b0526 0x53a02ac17b05ad 0xebc3e8405b833e)) (q (w 0x67e037822a82f7 0x21020d8c3a90d2d 0xa1c14641c7874a 0x8261da87b483eb) (w 0xc5a108c3a50981 0xea42304241874a 0x9e61d787e684a3 0xae2120c0dd0481)))) (q (q (q (w 0x194c196833b04ae 0x394073810484af 0x41600687f301b6 0x41608280d50019) (w 0x3608286190019 0xde2de80370abd 0x8b2082c81f0b2d 0x9842de4287847e)) (q (w 0x15aa145c34f0ea6 0xd9c2d5428d8342 0x6e43f985e88523 0xfc4094429381b6) (w 0x1b0425b41298aee 0x15aa14bc4810a62 0xfc433742ad893a 0xe842a842b98076))) (q (q (w 0x1582162c48109fa 0x166c2cb42c98336 0xc3612d86ea85af 0x80403986f707bd) (w 0x7843fc81d101ee 0x1ac4122858883a3 0x136a18ac5b101ea 0xb0c16e827f088a)) (q (w 0x104433b86ed08be 0x90c2c443178026 0xc5c2d883150d62 0x41c16b83df0bbe) (w 0x80c03e808f01ee 0xd1c1f881d1040a 0x120429d84970926 0x74611885490a26))))))))) (q (q (q (q (q (q (q (q (w 0x8c4240853b013a 0xb5e07887a8813b 0x1e740868131065d 0xc941bc410d8e76) (w 0xc560d087ce8263 0xc5e1bd850b0dc1 0x88216bc21505ad 0x99a196c2310276)) (q (w 0x1cf42bc42678d52 0xcbe047835d0af6 0xf2403e870b07b5 0x15a42bd85790d62) (w 0x136a19dc3610ace 0xd74163807d008a 0x154412d801908fa 0x3a41ed83dd0f76))) (q (q (w 0x15ec2bc833b0792 0xd1c1f8832f0ad2 0xdac1b480db06c2 0x1af428c85dd0922) (w 0x662bb85490a26 0xe82006c00d0ad5 0x18ac3fd404581be 0x1f02163c24d0222)) (q (w 0x84e10a824b0426 0x6ec101818b0451 0xb1a0ddc19d0342 0x6ee0dd824f038a) (w 0x6ec123884d0eb1 0x6a0ddc00d0426 0x1f7400dc367008a 0x1774232862d08f6)))) (q (q (q (w 0x6941268195008b 0x17a20e2c573001a 0x743f9811b10d2 0x5dc0ad80850012) (w 0x340d2806f038a 0x11ec00d41c587aa 0x15a42ee84650c5a 0x81c0c580d71012)) (q (w 0x6940ce824d032a 0x15cc0e283d5001a 0x62c40480448037 0x6542b9801b0406) (w 0x340d2819d049a 0x3ec2e0401b87aa 0x1194022c47b0572 0x81c04886dc81f7))) (q (q (w 0x3ec0bb815b0316 0x3ea0e2c3d5032a 0x714101818b1012 0x6740ca83d50036) (w 0xd3200dc00d034a 0x1f418883670a9a 0x12740de854b0876 0xf4c00d800d0ae6)) (q (w 0x19fc15c85c081f7 0x6940ca846508f6 0x81421d83550236 0xf4c07d849d037a) (w 0x3ee00d800d034a 0x7160d0819d0e09 0x144c2bb85cb07b9 0x84e1e382078a92))))) (q (q (q (q (w 0x80c07b818b1012 0x67400d80fb038a 0xd9c075401b801a 0x3aa07dc57301b6) (w 0x6607d80db0032 0x243d3836101d5 0x15bc08880190ffa 0x6c12780db01f6)) (q (w 0xa5a075c1bb001a 0x17e400a418b8fe6 0xd741af83610672 0x152428983df04b6) (w 0x62c0c880f70402 0x39c2b4802907e2 0x340d580eb01d2 0x6ec00d824f01b6))) (q (q (w 0x1ff400c856e8053 0x44407d881d0012 0x6ec00d824f001a 0x124404440198052) (w 0x3a407385690bba 0xa4102807d0032 0x6600d824f0376 0x63a014c14f01e9)) (q (w 0xbcc0dc82ed0072 0x64408380288113 0x4440e48009037a 0xa6006801b0032) (w 0xd9c06d860b0525 0x81403e801b049e 0x182075c5730052 0x81c2b483c70f2a)))) (q (q (q (w 0x207404780090112 0x80c03e80f701d6 0x4440dd8029040a 0x6c12780db001a) (w 0x16c07a40298032 0x1860e481bd0012 0x14042e685d50aed 0x1c421e88010782)) (q (w 0x8143f9809507c6 0x39c0c8810700c2 0x36c00c802901d2 0x3400d8111049e) (w 0xbc42f38866811f 0xf4c3ea843b06aa 0x63c0ad88230072 0x814047881d0012))) (q (q (w 0x3a40c8810700c2 0x44406d80190052 0x66006801b049e 0x21a42b983670589) (w 0x6e00c824901aa 0xe042ba87150011 0x74423e85e10ffa 0x4442b485770f76)) (q (w 0x91c00d824902c6 0xa600681bb0032 0x63a030c1c91039 0x17842b4408f9046) (w 0x22412481630aea 0x1840888009011e 0x64123801b0052 0x6c0b18869001a)))))) (q (q (q (q (q (w 0x215a00dc0190492 0xa60c785e9006a 0x5d417781f504f5 0x1dcc00a4089831e) (w 0xd9c2f482f30112 0x91c08881bb05ae 0x15cc00d800d0032 0x7bc3b88014811f)) (q (w 0x2417983e30112 0x44412480290bd2 0xd9c1238191020e 0x6400d808f0ae6) (w 0x5d407a4015801a 0x24014c81d03c2 0x27400640898ffa 0x41c08880890376))) (q (q (w 0x6412380150322 0xd40124089801a 0x184012c009031e 0x540c881070112) (w 0x6412381110492 0x107200ac01b001a 0x17bc2c3403580b6 0x37420e82450b16)) (q (w 0x6412480d50ad2 0x340dd82d7002a 0x20ca02dc57306ce 0x1861f181ef0ee2) (w 0x41c03080350011 0x92402d80d50322 0x3400c82470222 0x9200ac0150036)))) (q (q (q (w 0x41c08882490052 0x6c00a82470322 0x2200ac00d0032 0x12740de83d70d16) (w 0x80c3e7879900de 0x5400681130c52 0x14cc17e85648033 0x16e41e2850308f6)) (q (w 0x17cc17685010b9a 0x1d9c08d83c507de 0x21a43f985730c92 0x640458091003a) (w 0x6940ca83150376 0x1e6424e81bd07ae 0x44c31482030f9e 0x4a200ac015001a))) (q (q (w 0x1f0a00cc0150416 0x64407b81ff0426 0x6400a824b001a 0x6412587ce8033) (w 0xbaa006c015001a 0x149c07a40158616 0x6e01c82ec8033 0x15c4012c4e90af1)) (q (w 0x56c0bb87fc8053 0x16e13f83de806b 0x18601c80070f49 0xe72044c7c901e9) (w 0x10fc3d7408b8a16 0x2463c2856a811f 0x1b7a04ac1590ad5 0x27628586e10596))))) (q (q (q (q (w 0x1d2a075c32506f5 0x7406c40fb810e 0x4460ab860c820f 0x16fa036c06d00f1) (w 0x2a41ba40798cee 0x87433b4129874e 0x13e429d840304f2 0x11942ee84810a36)) (q (w 0xe720a7c3a70822 0x12c20b1c25304aa 0x22a0bac3a701fe 0x22e15b83d105aa) (w 0xa141b4831b0251 0x1b0c42784f700fe 0x2a435e88030bc2 0xa7c0a74177874e))) (q (q (w 0x93c3d38624829f 0x36c06f855b034a 0x8641a385a102ee 0x44c24e818c82ef) (w 0x15ac09d8177037a 0xf1c1e987eb108a 0x4a418884350872 0x8c421e815f0b22)) (q (w 0x1ddc2db886f0a7e 0x18e428c84f70852 0x15e2089c3a70d7a 0xe041cf8113029e) (w 0x8422786ec8227 0x16fc1d382f90a86 0xe04089814f8b66 0x994080864a8227)))) (q (q (q (w 0x188c12883690536 0x57c2cb85910b1a 0x4a41ba83730156 0xe0400686d30622) (w 0x1af427b8163073e 0x152428985dd0c5a 0x22e1d381130116 0x15d2055c6b701e9)) (q (w 0x2094231408b8116 0x1bbc12d872c8227 0x145c23d817b07fe 0xbe429d854109c6) (w 0x4a614f86770822 0x8420bbc3a70901 0xe042a1417b8986 0x22e045857106c2))) (q (q (w 0x219a0c5c2f90b65 0xbe42c841bb874e 0x146421e8534838b 0xa7c35e802109d2) (w 0x746045856e8393 0x155a0e4c3a70391 0x1f7a0f0c56101fe 0x211c3ab41f58e8e)) (q (w 0x8061b4831a83ff 0x148c29d877f0ddd 0x104428e85170c5a 0xdb2101c3a705f2) (w 0x1ddc2004205867e 0x4541f642078b6e 0x7d427d421184ea 0x7242d842138fbe))))))) (q (q (q (q (q (q (w 0x9c0a341c98b52 0x143c19484ad0012 0x59c28586e10422 0xa8420183c7079a) (w 0xa7c20881290406 0x10a41c085a90b62 0xfea013c17d07b2 0x9d408a83eb0ffe)) (q (w 0x9e013823f03fe 0x4a61d38521040d 0x8ac21982050425 0x3f43b44147847e) (w 0x18cc2868375046e 0x11941e684f708f2 0x168409486bd0a92 0xc4401283a70b22))) (q (q (w 0xe040a3850b0dc2 0x8b409d83d90852 0x57c2b5822b0356 0x9c0e4823f0e62) (w 0xe7c1c0808b02c6 0x9e10286ca804b 0x961c08025029d 0x1b8418883810051)) (q (w 0x15d401283d30a16 0x2742198026804b 0x1a9c11f87190c2e 0xe7c0e8802502c6) (w 0x9e1d38548804b 0x1792014c07f08e9 0x19ac263408b874e 0xe9c065409d8446)))) (q (q (q (w 0x33e1d380ce8197 0xf12094c3a70695 0xe9c1e04147874e 0x3361d380cc829f) (w 0xdda068c3a701a1 0xe9c1ba41c9874e 0x7fe1d3837283a3 0xefa101c3a70785)) (q (w 0xe9c1a74205874e 0x84e1d383508423 0xb8a10ac3a70699 0xe9c1724223874e) (w 0x9161d382e08453 0xb9a123c3a705bd 0xe9c2ef424b874e 0x9961d386a4849b))) (q (q (w 0x133a13dc3a708a9 0xe9c24b4285874e 0xa5e1d386bc8527 0x119214dc3a70bb9) (w 0xe9c11342b7874e 0xae61d386ba844f 0x10aa162c3a70bd1 0xe9c23e42c7874e)) (q (w 0xb561d3853e8597 0x141a16bc3a70a79 0xe9c05b42df874e 0xb861d3877e816f) (w 0x1e8a171c3a70e1d 0xe9c19842e5874e 0xbf61d3863685cf 0x181a185c3a70d89))))) (q (q (q (q (w 0xe9c0104315874e 0xa2e1d3828a8043 0x115a18dc3a709e9 0xe9c2ed432f874e) (w 0x361d3800c8663 0x45a02bc3a700ad 0xe9c4014117874e 0xcee1d3884a8673)) (q (w 0x15da1a2c4f30421 0xc34114434b84c2 0xd360288228861b 0xd3e17a83850405) (w 0x122c1a8c4fd028d 0xcee19d82f906af 0x1a6199806909a1 0x80a0c1c1230305))) (q (q (w 0x18b410243338c86 0xdb61b382058536 0x3441b9c4930525 0xdde31c829686eb) (w 0x89a1cec0f107f5 0x190c114439f8286 0xba21d0c2f9028e 0x1722144c28f0512)) (q (w 0x1c4329428f8336 0x55c3e4801885d3 0xe96189808a8033 0xe9e0b080030bf9) (w 0x15da030c06102c1 0xc4c0e840bd817a 0xea623d82b683a3 0x84a1d7c151090d)))) (q (q (q (w 0x1e8414b421389e6 0x34602880d08763 0xdfa1dac6f30acd 0x1a3415b43b7855e) (w 0xf061c3814e877f 0x151a1e1c51b056d 0x1c6a1e2c41102ee 0xaa43c143dd870e)) (q (w 0xf8e18482ed05de 0x80a039c073039d 0xa7c1df4307860e 0xa8e15e82a2877f) (w 0xaf61b1836509b1 0xa6a1b2c3970595 0x10fc16a4345868a 0xc041828498872f))) (q (q (w 0xf0e1e18404860b 0x26c10885bb0b29 0x1d8c0ae86688137 0xfe6368829287ef) (w 0x89a20ec43f0859 0x1c743294227836a 0x1441d64427800e 0x63c09585fe8857)) (q (w 0x1dec10a443382b2 0x111e01384f104ca 0x16ca020c2cf0081 0xe1c2d9428b8516) (w 0x113e3f682ca859f 0xada1bbc3770ced 0xe1c1734045808a 0x115614c82a085cf)))))) (q (q (q (q (q (w 0xba222bc367029d 0x30c19842e9800e 0x26e1a3809a8663 0x5e21fbc00707ed) (w 0x4d4272445d82b2 0x9ce13986150fc2 0x9bc00186090f15 0x105222fc79f0f3a)) (q (w 0xc4c1da4415846a 0x11861b28566876b 0x16442d980a90b51 0x5460a8818e88cb) (w 0x11ee19481cb0875 0x88a1b9c3730199 0x9e613c829f018a 0x114a033c1d700cd))) (q (q (w 0x75e01385cd0b96 0x10321abc3570199 0xf7a206c4090f22 0x3fc20f82eb04b6) (w 0x165a175c2f30c02 0xecc3ed85a50106 0x4a408282150252 0x51c17b8836820b)) (q (w 0x1bc0e94129829e 0x53e006856c828f 0xec214fc29f0445 0xf6a20fc3130dea) (w 0xc440ff43db8e8a 0x1fbc3c5871088fb 0x1b9a136c3d104da 0xcf618f833d0ede)))) (q (q (q (w 0x962240c23b10a9 0xdb2241c7750fde 0x1c9c1bd4487870e 0x19942af43238646) (w 0xfc02a84088913 0x15603883b6807f 0xc5a088c0030221 0x45441c43178656)) (q (w 0x110625384408813 0x1aba245c3110761 0x50c30986010972 0x12e40ba83cc891b) (w 0x66423780ed0936 0x50c350848d032e 0x19c43748438891b 0x640ab876a892f))) (q (q (w 0x17dc2b940198b8e 0xb2a24dc07d0106 0xc0c41b449d870e 0x4ba255c265058a) (w 0xd9c108412f8752 0xccc111426184c2 0xdfc1bd82990702 0xea617c83648667)) (q (w 0x12b617880390ca1 0xfaa257c2af0d99 0x131a095c1350256 0xf12058c0b30162) (w 0x23400c40b3887e 0x126209ac0d90cb6 0x2da1c1c383070a 0x10ac2b840b78286))))) (q (q (q (q (w 0x19f41db83858532 0xf16192829b09ce 0x6d40d681b30919 0xadc05b84b30a36) (w 0x1e542bd41ad8526 0x6d42a783b08857 0x1afc3a083848763 0x139c296842d078e)) (q (w 0xe162b5829b004e 0x36c36a8217049d 0x7c430d448d801a 0x1ca41a087de83e3) (w 0x112c2268341864a 0x7c6071800d03e2 0x90c34783410895 0x7c6071800d03e2))) (q (q (w 0x15ac01083c50af1 0x1874224824f034a 0x7c41c083990dd2 0x36c0718569087a) (w 0x150c39f857083e3 0x7d403783610126 0xc9414a86850872 0x17d214ac381001a)) (q (w 0x51e0a381d3064e 0x1f40e9c20b0509 0xc9c03b868503e6 0xa2443640778736) (w 0x122c3ef41f386c2 0x15bc0da814700ee 0x1c9c0f9857b0732 0x7d203bc56d0702)))) (q (q (q (w 0x1dc11581ab0916 0x10fc010857903e6 0x3407182950af6 0x1de1cd87270702) (w 0xee41b4868705c1 0x10fc13d8453077a 0x5dc29d853109fa 0x8640da8384828f)) (q (w 0x1c3431384cb0472 0xb5c16a857902da 0x342b680af0042 0xe3c097416d887e) (w 0x6540d2816d0776 0x51c105820f049e 0x15ec006856d01b6 0x38c2b4807701d6))) (q (q (w 0x17203bc1d503e2 0x10e40fa837b0b8a 0x1bf41f4412f864a 0x51c0eb852d035e) (w 0x4bc2bd843f004e 0x82c0968139026e 0x1dc24681a9049e 0x38c2b4800d0ada)) (q (w 0x1a1203bc1f101b6 0x10e424b839b00de 0x10ba097c32501d6 0x10fc0da82d70ef6) (w 0x9c296812f0af6 0x1dc118823f0ade 0x1de006856d03e2 0x1de03b815f10d1)))))))) (q (q (q (q (q (q (q (w 0x1dc097c0d51065 0x18342b5407781b6 0x4be06d812e82db 0xd8403e83590699) (w 0x150c1ba831109ce 0x14417c808b0536 0x76c23741d78ad2 0xbc412d864a83e3)) (q (w 0xa64340857701fe 0xa6c28984f90392 0x2a4006856d004e 0x75c2b880770aea) (w 0x15a403b85750152 0x15ea0ebc12f01c6 0x2a4185817b82f6 0x2ac099856a83e7))) (q (q (w 0x82c32781470af6 0x7cc1188233049e 0x6941c3808b0622 0x38c2b480a90ad6) (w 0x4bc03b8575052e 0x2ae06d800d0ada 0x15d4055838703ad 0x219416540ab80ee)) (q (w 0x4be07380d681c7 0x15ca099c7c50f49 0xc3cd41d78626 0x8e621d857a83e7) (w 0x64a144c65f0441 0x10cc04441938d06 0xdca044c1590eda 0x105c16a415980a2)))) (q (q (q (w 0x6041fc42958716 0x209a16ac227036a 0x15ea023c1e1008e 0x6f42bd42e1864a) (w 0x7060e0857a837b 0x15ea0e1c1c30af5 0x10d42bd4325886e 0xd6621c857a8683)) (q (w 0x15ea1b9c3d10af5 0x10a41eb43858c2e 0x73e21481ce8717 0x15ea18fc31f0af5) (w 0xcac2bd43218642 0xca6194857a8657 0x15ea0e5c1cb0af5 0x10a41ea438f8cfa))) (q (q (w 0xf1634e857a8737 0x15ea1e8c6ff0af5 0x142c2bd43d58ba2 0xfa6381857a87af) (w 0x15ea1fcc75d0af5 0x1ca42bd44178ede 0x10d63cb857a8867 0x15ea0f2c1e50af5)) (q (w 0x1f0c2bd44378efa 0x10ee33c857a8873 0x15ea224c8170af5 0x208c2bd444b8f1e) (w 0x1236417857a8917 0x15ea086c4290219 0x4c42bd4025804a 0x3ee07d857a8263))))) (q (q (q (q (w 0x18224bc4290fad 0x10a412b40618852 0x12c6322857a84af 0xfda25bc7c70af5) (w 0x10a438b43f78852 0x12fe21487a4897b 0x15ea075c0eb0af5 0x9b42bd447b88f6)) (q (w 0x1206240857a84db 0x15ea241c4830af5 0x1a642bd433d867a 0x1ce21480728983) (w 0x15ea18bc3170af5 0x10a409944c38cc2 0x10a617086528267 0xd0c05c81ed00f5))) (q (q (w 0x10dc194835b00ea 0x1d604387930396 0x1ee15b83c9107d 0x1002043c5b50b6e) (w 0xadc28d83bf1056 0x72e1f887b68173 0x7b63a984f1004d 0xbf21a1c37308b9)) (q (w 0x76423843bf8086 0x1960fb81fb00ca 0x7660fc883503ed 0xdd20fcc3670629) (w 0x3742c242d585aa 0x3e40cc8186862b 0x31e06383ab08de 0x10d4215806f0919)))) (q (q (q (w 0x78c03581ce80df 0x3620c3c22b017e 0x104403d41e38c76 0xefe0cd83be8803) (w 0xa6a215c0430499 0x3404b42138426 0x15d414c86aa812f 0xc4404b835505e2)) (q (w 0x10d604b83550cda 0x158a21bc4b5012d 0x9c28983bf0396 0x37c21543bf81fe) (w 0x1674126442b8ac2 0x15ac21583bf10d2 0x5a43df43bf80fa 0x5a60be840507fe))) (q (q (w 0x2b423a8391060d 0x6dc0da81690ac6 0x14b40bb84fd0862 0x2f414b8519004e) (w 0x21a412682b90056 0xe2c3ce807d0016 0xc441df856d0012 0x9f414c836f00e2)) (q (w 0x1e7418e82a904b2 0xe2c21b82b10e0e 0x25c170800d086a 0x2c18482ee8017) (w 0x2e04b831d06aa 0x6d409d84bd0b1d 0x14b428c8431080a 0x165c01382970c9a)))))) (q (q (q (q (q (w 0x1e74005858d0b32 0x10dc14c82b10e0e 0x1c418882e10716 0x2e21a8097001a) (w 0x2f600680710e6d 0x5a62ac81ad0ac5 0x10d400583550ca1 0xd42005c097017a)) (q (w 0x11a410a82f309de 0x1f42b980990fe6 0x1c600680710622 0x236005808d0c79) (w 0x168c2bf8389060d 0x7fc2ba40978aae 0x39414d84f90faa 0xa64188808d01aa))) (q (q (w 0x1a52038c0710016 0xbc4006801d06aa 0x2e00586c900e2 0x1e3200ec00d0e6d) (w 0x11e1728293008e 0x173a038c1df0871 0x1d02046c6e50016 0x105c22f40bd86e6)) (q (w 0x1ba0dbc373011a 0x1caa13ec3730686 0x6f61b980f1037a 0x6f4206810f0399) (w 0x332087c373096e 0x9a20dec04b014e 0x18c00b82830066 0x123c19d83a106ae)))) (q (q (q (w 0xe3a00bc2f900a2 0x2a42ba4063855e 0x856034821484d3 0x15ca0d1c1a30ad5) (w 0xa0e12d826f09a6 0xaa612c84830c81 0xc13a826d07f1 0xca419e83d084db)) (q (w 0x43a13ac373000e 0x462087c1cd073a 0x56c087843b01e2 0xaa412987b1059a) (w 0x241b9844b063e 0xd6a087c26d04ea 0x46624182a9063e 0x2416685d3021d))) (q (q (w 0x9b413a811906e6 0x2401c83e9001a 0x4643d8826d04ea 0x1f42fb410f86e6) (w 0x4d42b541198ae6 0x73617d8460826b 0xbdc0de83ab0705 0xa6c16282650922)) (q (w 0x11ac17b86f884a7 0x139c04082230496 0x11ca125c29b049a 0x1b8c0fe841b0202) (w 0x8c411042a98106 0x634196824e8563 0x76003801c831b 0xb7a00cc0030031))))) (q (q (q (q (w 0xc1c2ab42cd85e6 0x5a60b4855485bf 0x166420585ed0cfd 0xbcc16542fb81be) (w 0x84616e82108613 0x15c202dc3f500b5 0xe1c2a142dd82b2 0x82c0fc431d8aea)) (q (w 0x2ac1218573049e 0x35c2bb88691066 0x242b782d3022a 0x6440c7881502b6) (w 0xdcc21c40d781b6 0x93c10581df028e 0x644419811d0486 0x754078800d01aa))) (q (q (w 0x35e06b800501b6 0xb2a078c2f90665 0x139c17a8223057e 0x119c1c141158536) (w 0x91c11180130502 0x4760de80a306e2 0x9920adc387072d 0x94a0fcc49906d2)) (q (w 0x12440de83ab072a 0xc9c1db42238536 0x8cc0a080c6848f 0xa4c18582270966) (w 0x31e006856d05aa 0x15b406382350615 0x69a063c0a9001a 0xa5a0a0c00d0c9e)))) (q (q (q (w 0x93c2b7823102f6 0x5ee2ba81a90b06 0x3142ea83350115 0xbe417f801309b6) (w 0xbf402d83bd0776 0x3fc1f8811707be 0x9c28981770a62 0x15e4166874c80b7)) (q (w 0x15e208bc00d036e 0xa7c14c840f07d2 0x14417c83ad084a 0x16c2bb81170ae2) (w 0x5dc14d852309ce 0x15ac0ca8575068e 0x3d4121824f034a 0x15a4006856d02f6))) (q (q (w 0x21a40a080db00ee 0x2ac2b741179066 0x1920bdc8690157 0x3fc02d84c9032e) (w 0x4e409686570aee 0x1dc2ba8347023e 0x79c10b405b8416 0x12ec0bd821900b6)) (q (w 0x15ac0bb82930a62 0x45c006856d0ad2 0xc9442984ac80b7 0x85c0f581df01ae) (w 0x6940c78191025a 0x21a403b800d00b6 0x7a405f405b822e 0xc7c036803c80cb))))))) (q (q (q (q (q (q (w 0x1b4c389835880db 0x4b425b806d03ea 0x15e403280f50272 0xef427384f904f2) (w 0x9418e829b06c2 0x15a406d805b0ae2 0x21a44198141001a 0x1dc2ba8387022e)) (q (w 0x9411f80aa804b 0x272012c8691066 0x15bc05481b5070e 0x110202dc231047e) (w 0x6bc1b583690992 0x9ec298852d0832 0x9c0ad8147052a 0xe1c21f802102ee))) (q (q (w 0x1dc2ba80250416 0x3d408f800d0ada 0x93c43488330282 0x50406d80f50352) (w 0x15a4012805b10d2 0x15b403b85751066 0x106424a4065801a 0x51c16b815b041e)) (q (w 0x15b441980af070e 0x6942b580c7001a 0x16c43480db049e 0x342b688330ad2) (w 0x16c105814680b7 0x1dc2ba802503aa 0xdd2012c6c900ca 0x5a202dc2d510ba)))) (q (q (q (w 0xd4c1af406585f6 0x5ac231406d86ba 0x108421180ed0776 0x111438f875b094e) (w 0xdb422c842080ef 0x83422880770606 0x18e42918531041e 0xd9c14b8177065e)) (q (w 0xae4378808a80ef 0x27605182b88117 0x60a055c1b503f9 0x1f242b540af824e) (w 0x31e0a6856a817f 0x15aa06bc2090ad5 0x2242b540ed8812 0x93427982108113))) (q (q (w 0x85208bc2c50536 0x9fc009802b0586 0xae4126826509e6 0x47e162829b068a) (w 0x165c2c886110b29 0x7b414541278b26 0x4e60ce8150825b 0xdd20a3c2f30589)) (q (w 0x1284235804b014a 0x20840fe820f0206 0x40e14984bb036a 0x1da055c0830155) (w 0xd9c08f414d87e2 0x6ac1888238823f 0x6b42df41518426 0x5ae0d8822282d3))))) (q (q (q (q (w 0xa6c316834f0b3e 0x94410084e882f7 0xe1c1e085b108ae 0x28e05480a3069e) (w 0x60e1b0808d0521 0x67617a83930405 0x13c17b825f0489 0xf2c28684730d46)) (q (w 0xdf418882990862 0x69e1fe838106f6 0xf120d7c36700ad 0x9ac00a41b786e6) (w 0xc441b383b2802b 0x13641b4812883bf 0x762094c19d0362 0x11dc2298667024a))) (q (q (w 0x105405b8129094a 0x2aa05bc1b5087e 0xe0407541258f0e 0x67602880f081d7) (w 0x15ca0ecc081019d 0x131415c41e7891a 0x20401441e9849a 0x20c223402983d2)) (q (w 0x21a0f5c57306ce 0x12c06641f58172 0x91c25780088403 0x47438d42039016) (w 0x1f404181e6823b 0x3ae075871a83cf 0xe1c36183610115 0x76602781d88117)))) (q (q (q (w 0x1424249830d019d 0x128a106c4fd09c6 0xfbc1ea41238246 0x7a427e8128841f) (w 0x7a619c85b302ee 0x5dc15c84fd0145 0x13e416d847c8147 0x93424e83870896)) (q (w 0x9b42d682750536 0x16b42d480a306e6 0x802051c00d03d2 0x13f409480290eca) (w 0xa614d849102ee 0x119404541298102 0x28c06181290b66 0x16b40bd85a88253))) (q (q (w 0x28e00680a30252 0xce41b381170b65 0xa4408b85a88253 0x28c2b980830252) (w 0x4408140a3829e 0xcc40fe84650142 0x1244061824d0572 0x6d401384790536)) (q (w 0x15d4054808a8253 0xf6409480830ae6 0xe0c0fc40a38146 0x6f40bd809d08ce) (w 0x16a40d8834f03b2 0x13f424880a30b5a 0x53c00681770536 0x12a405b8148813b)))))) (q (q (q (q (q (w 0x3340b3802d08da 0x20403f82270616 0x5dc29d853109fa 0x9c23c829b0922) (w 0xbdc22184988147 0x96c2178229066e 0x139c1ad835d0622 0x2de013852d0536)) (q (w 0x99417b8765106d 0x45405b8361058a 0x1f41ec80a30192 0xa9a051c1b50102) (w 0x294270824b035a 0x1440ac81150eca 0x20c1b783d90146 0x15cc2b7808100fe))) (q (q (w 0x40a051c09d0106 0xae4104804f0142 0x28c2b783d9049a 0xd8402b404f8ae2) (w 0x13c04e807d0982 0x28e2b880830ae6 0x123413e801d0ca5 0x45a00ec00d05c2)) (q (w 0x30c00e857306ce 0x28c02780d7013a 0x48c0fe401d8ae2 0x13e0da88210142) (w 0x126c00ec01d029d 0x28e0a382ee813b 0x2de046826f06c2 0x2dc06bc11f0ae5)))) (q (q (q (w 0x28a00ec09d003a 0x740a7409d8506 0x50c29c83c2803b 0x2de18883b68147) (w 0x941f687f30505 0x40e006801d0ada 0x7b208bc3670505 0x10c208fc5ad0306)) (q (w 0x11e409240b7816e 0x15b40128573004e 0xe2a091c00d003a 0x3dc08183c7016e) (w 0x9c23c852d0156 0x15cc006856d036a 0x2de2b7801d004a 0xabc393801510d1))) (q (q (w 0x40e1e3841c802b 0x14b408f81b50246 0x15b40418027022e 0x740128573001a) (w 0x4f40c240b7816e 0x93a08bc2930966 0x47e0ca817f0562 0x45c1e581dd0859)) (q (w 0x1d94287811f0c26 0x82c05580fd01f2 0x11e429684b308fe 0xa4c14280c50142) (w 0x30c0da805b004e 0x15b404180db07b2 0x740128573001a 0xafc034405b816e))))) (q (q (q (q (w 0x150c12e82630766 0xcc14d84f309a6 0x16e02d856e80d3 0x6340d081030fc5) (w 0x11fc10580ab01ee 0xa4c14284790a5a 0x20c06d81b5004e 0x942b9800d0ada)) (q (w 0x16c2b5801d0ade 0xcdc0f886e280b7 0x65c07e865f0512 0x2940c286630242) (w 0x12cc0138479018a 0x942b9829308fe 0x1942b540ab8286 0x19606181770a46))) (q (q (w 0xa5c28c82a10af1 0xde42258299078e 0x95419083990646 0x3402d80bd07c6) (w 0x3e6414801c816f 0x158a032c0bd00c9 0x541bf83c708aa 0x37c19583170866)) (q (w 0x2dc03282730012 0x30c14b851901f2 0x34405801d0ada 0x2a40b4406580b6) (w 0xa0c16082bc816f 0xa641e682f10fd6 0x12e423a80a30a1a 0x14641ec839f0366)))) (q (q (q (w 0xdd4024804d052e 0x15cc2bc80b70106 0x83a051c56d004a 0x15b41b380770506) (w 0x15ac05180250ae6 0x19402d801d001a 0x96c1f2815080ef 0x63c07b84ad03fa)) (q (w 0x9c23c81a50322 0xd9c141811a8147 0x37c051855f090e 0x15cc006856d0106) (w 0x16c03b801d004a 0x7bc192406580ca 0x3d403881c3049e 0x6940c883af0216))) (q (q (w 0x1b64004886906e6 0x1dc0328373006a 0x16c00e80db0186 0x1960688570806b) (w 0x15ac01a80830156 0x15cc14d84910af2 0x3400e856d004a 0x7f410f818880e3)) (q (w 0xaac12c871101ee 0x11e404180c50e72 0x15cc14984b3004e 0x15ac0418065004a) (w 0x15cc14d849106e6 0x1fcc1d94077804a 0x1dc2b640a38622 0x1c401a801d036e)))))))))) (q (q (q (w 0x1afa03bc00d00b6 0xd3414c825b03e6 0x2a4232818b075a 0x1942b580c3018a) (w 0x20c14d849109ce 0x942b9800d0ada 0xdcc2b58035003a 0x1c603b805b00e2)) (q (w 0xecc10d83b906ed 0x112c07b831103fa 0x20c204831704ee 0x1de01285730ada) (w 0x7f410580f70319 0x11fc0138479050a 0xd8c29740ab8526 0xdfc18882130766))) (w 0x87c2028299053a 0x146414d84f30106 0x2de05080a5052e 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(5,14161666199),(6,183),(10,581901642084658756745501581345),(11,259998239105344340747469717535),(12,102816082485387),(13,114363102224523),(14,127006075519007),(16,7785504860),(18,1761313),(19,420),(20,2914851306262841516038),(26,1040445325858791455),(27,13577839586020957044783),(29,13577857559734784491536),(30,65894279435249244284551313),(31,1058470168789909645),(32,111611974221965),(34,128658296668208),(35,69520835506133846121111594),(39,421969244703354975981790823339307602886662),(42,1058466322848080019),(43,5906227232),(45,127006076198943),(47,119856431865937),(48,70730241085226080816947315),(49,1058466323385409650),(50,10552465377525705687062),(51,34456525938062699905761286),(52,26599578120816273245069339),(54,118211393142934),(55,8338914727845095194738),(56,1040433780181393439),(57,950359589014364275),(58,968376734893367410),(59,2096685890547363290439325680591369926002414392606391001115),(60,14020579458185006104636),(61,517973337956999210),(66,100615985488010),(67,70730646877534465519370282),(68,15772114990),(69,968323949811458074),(70,127008090284239),(71,1666395091227172914),(72,11408883751),(74,129205167022126),(75,106393515726244408491163680),(77,846816880043695580120248672326),(78,8523328055558881411103),(81,12618536832741906243615),(85,53199193144077861693833238),(86,27202970889757340920266758),(87,1360118426701742121),(88,1711431082534215707),(89,7718395964),(90,1396146124410445865),(91,36389786845102207500839538959956828187),(92,69521277926230652866912298),(95,12550774830),(99,102815948431406),(101,1288047087694594070),(102,1288047087694594062),(103,1288047087694561294),(107,117649891909654),(112,86871888756769),(113,13825179680),(117,12987494234415069519904),(118,127008760717358),(120,986403772416917518),(125,972895727683526770),(130,846820507706706249576388157522),(131,13355966599),(132,96768768680071),(134,1040455773166624883),(135,1058472920454709362),(136,1035930730847658123),(137,208922913505340),(138,43435876941838),(140,127007485247511),(142,58492806847473126883203635613635174427),(147,569518312424578215683681878046),(149,127006882013353),(150,846820508149536170096974290966),(151,10671538321),(152,990912328974811250),(153,8080637785668333297779),(154,118210050646062),(156,15772016813),(158,17833574512392270791196678),(160,11611119761),(165,32038674240282247750041606),(166,56630687752225),(167,54),(172,355810211233259546),(173,7718404187),(175,1302685),(177,14832845001),(181,871537293634231813799214833687),(182,1035927981262946350),(185,1302673),(186,463901001343385614),(187,413),(188,129207784399018),(195,66497856896849516015362163),(201,968389380351017095),(206,8080619703640395087903),(207,103366643605651),(209,97318121644078),(211,4126092518020886163613438506775498405867307018),(214,481917599413035039),(215,5839118368),(220,13825605713),(221,193527871668256),(224,102816485367922),(226,113260301525022),(227,193520153657361),(228,1558296054712582170),(229,1612351895698726950),(230,85771571290144),(231,819754100241612915),(232,12765664863547799822362),(233,101708516966422),(235,117655462436947),(239,1540347076876361759),(240,8486322008206566809616),(241,117659959287947),(242,1017933926738862194),(243,986350994248163351),(245,986405969829560351),(250,579425459663894030720105799722),(255,1558296054712647754),(257,129207314866383),(258,6174736464),(259,13356496664934795034666),(260,355810211233259542),(262,874050957662197947152369704974),(265,47834259308566),(275,517946396431958042),(283,6288294709540321106910483858055195),(284,124258908258418),(288,517963988081041437),(294,17594266599438),(299,70730241085243671257890931),(304,1540287703248658454),(306,6174736416),(307,25994783138088232987738118),(308,119850727104539),(310,1058472920454586482),(312,118211392823431),(317,7718240312),(322,30790016974870),(323,12550750365),(326,11879653422),(327,1360112928807968785),(329,432),(331,416),(333,428),(337,12175256457150223441930),(338,12175328513094859710491),(340,51509958133631061579194132508788801546),(342,12081045550),(345,129206576603275),(346,129207314825355),(347,424),(348,17594266632214),(349,70730646931632093517660294),(350,224306345467980),(354,5906235424),(355,63779392733266),(356,1035907085977919535),(357,6174670880),(359,119860592615502),(360,14698537162),(366,927767363909312538),(367,12987327562194717425696),(368,120410953375858),(369,517972787932512298),(370,26391433527334),(371,409875398806208543),(372,1053962723153600659),(373,7261850416460390495037289012781098),(382,463901001410535438),(386,213310893596689),(387,193520220766225),(388,14026506272),(389,517946946456313882),(391,119310904770704),(394,981870486713802783),(395,124259511984242),(397,1585386929427447840),(405,120410684416114),(413,3246982767184114343958),(416,134155586912370),(420,119856431865872),(421,126449676312647),(434,5368971293),(441,129208120270962),(450,842271545871089778),(453,15705333875),(454,14630494237),(459,7718404188),(461,15436898419),(465,113260167405649),(466,517964540790104090),(467,70730646913613844503167147),(468,5301862429),(470,183623744045070),(472,8117553744529989263415),(474,12765849523776905732127),(491,124259646742642),(493,7261360160768925175141195976376392),(494,193520154042400),(496,1612398074918617126),(505,202317388111945),(507,1058448728984215667),(512,63229100089386),(516,127008761045127),(517,711647909250457630),(525,1819518574713471015),(527,6936818008624502366295),(531,8634062628076712738963),(532,8634062633025789837426),(547,986336702744494102),(548,1099002568590942322),(549,8338874179505261527154),(551,981871585554333726),(555,193520221216800),(558,129207784399023),(560,10469638176),(562,8043708259925788049435),(564,114363102060679),(566,218254266155014),(569,222652312666118),(570,224851335921670),(572,3449143),(573,1017931725836279922),(575,3547451),(576,12550840434),(580,111833681743350910123655184),(581,986406527370879090),(582,120410952876146),(584,3514655),(585,3547423),(587,113257550340174),(591,101166882226237),(597,27381137440),(600,1058472920119394418),(601,3547439),(604,1823983689688825871),(605,3547447),(606,842273197286113395),(607,986405979695497331),(608,986407080079573106),(609,71032915262005098922950770),(611,208914927550524),(614,10551929453568162258970),(623,3187019),(627,3514703),(633,3514711),(636,3514715),(639,1819482840048721960),(642,486445940266885152),(649,3449191),(650,3481959),(652,3416427),(653,3481963),(658,127007553347719),(662,3449203),(667,4206335084793312657414),(705,842274297200484497),(733,8043744286519219970071),(747,8486484160886587252763),(760,1058466873409683663),(761,15638077608),(768,11142297321521979711530),(774,1035927981598785670),(781,990895282651824273),(789,842269349062525062),(790,3514721),(793,3481903),(799,126451555590243),(805,196819494158374),(808,1053962173465280650),(809,1053962723422486666),(810,8486484158686758821927),(812,118208171425926),(814,1053945129088696458),(815,17833685210871661313736710),(819,11437499272096421175334),(825,13355960682153647882282),(827,208914390679612),(829,8486470663288824971398),(831,202317320814640),(836,32038784929753889262092294),(851,12550815901),(853,6107578442),(857,1040449725517127830),(858,190221619118106),(865,6107627552),(868,1302561),(878,98416425255046),(879,129207784677578),(893,208914927673436),(904,127008761258150),(909,193520221151264),(910,1053958323832209555),(911,24696913997),(912,14765744203),(914,968361341193699466),(915,121510733349021),(924,129207784661194),(928,129207784661199),(929,129207382008015),(943,14429708423),(944,113252852031503),(946,1842004685268148230),(950,12550840490),(955,128656685768782),(956,109413152407687),(973,8523413684433464967302),(975,69823804979453883109982342),(979,118761685672083),(985,927828394320977935),(989,1179729),(990,15772377295),(998,11812519982),(1001,14429708435),(1002,14631010397),(1006,1310750),(1017,1753177),(1024,14094139485),(1028,129207784276138),(1029,14698537099),(1040,11437499272096421175318),(1043,8486430115490425069607),(1044,10469253151),(1046,117659958239255),(1048,11409891374),(1049,10604478497),(1051,27381178440),(1060,117659959279639),(1076,10604380193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546779,get4 s2546779 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546779 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6540d281b90cfd 0xf1c05b8206817b 0x13cc2bc8077043e 0x146401384790536) (w 0x15b40128573052e 0x894105849e80ef 0x63c07b813b03f6 0x11e404180db0322)) (q (w 0x15cc149847f004e 0x2de006856d004a 0x36c04180770155 0x5dc29180bd016e) (w 0x342b680250ae6 0x1c42bc803500b6 0xd9c0344077803a 0x31403b8465075a))) (q (q (w 0x148c27380bd016e 0x30c2bc81770536 0x942b9800d0ada 0x1a60388035003a) (w 0x7f40d580a30961 0xa6c01384f308f2 0xdcc20484c301ee 0x15b4041807100d2)) (q (w 0x740128573001a 0x762b7803500b6 0xd62b581ad0af1 0x16e0cc81970cbd) (w 0x183201ac035029d 0x15da034c2f10ef2 0xcd418c4071803a 0xf2403bc431085a)))) (q (q (q (w 0x2043b284ed00e2 0x2a4013852d0106 0x1ea051c1b50142 0x10b420d8413027e) (w 0x44239804f0792 0x28c126882103fa 0x9c296847902fa 0x460da80a1014a)) (q (w 0x34008806f03d5 0x53c01a857907a6 0xa8c2014011803a 0x1e4165871b043a) (w 0x14ec27e84e1106e 0x104414b851902ee 0x934009864a809f 0x1d94009c0810202))) (q (q (w 0x175c20883f3009e 0x15e405480a50022 0x9c28981770a46 0x1da008c01d029e) (w 0x51400084eb0c7e 0xdbc03781b5044e 0x15cc013852d001a 0x13e04585bc8003)) (q (w 0x20dc38d830700a5 0x14e2368475090a 0x14c017802d0805 0x148c27e841107e6) (w 0x33414b851902ee 0x5f42bc829b0922 0x13c15c808100fe 0x15cc03f80810002))))) (q (q (q (q (w 0xf4c00884cd0572 0xa6c24880350af2 0xb8a000c01d029e 0xaa41bf813f0532) (w 0xf24218842d0622 0x15b40128573036a 0x4605080a5001a 0x15cc18b81df0895)) (q (w 0x13cc00680250ada 0x11e429680110536 0x42bc83d3004e 0x2a42ba8071003a) (w 0x6540d2803a8023 0x15dc0bb8523016e 0xd4000801101be 0x69c38d4001803a))) (q (q (w 0x6d439c82af0b6a 0x13f405080a50736 0x14b414d84e702ee 0x3ac2da4011804e) (w 0x5dc27e81eb00c6 0x4400e800d0b4a 0x742eb800d0b4a 0x116c1d840118002)) (q (w 0x4ec11080e30702 0x2024149847f036a 0xe6c39c82af0272 0x2a42ba8001003a) (w 0xf6a017c00d0ada 0x12ac1e7836b06d2 0x144c01487650a1e 0x148c1f8871f004e)))) (q (q (q (w 0x144c009402982ee 0xaf42554013804e 0x1c7c00987650052 0x148c00883fd07e2) (w 0x15b4000802f02ee 0xb43444011801a 0x3c185822700fe 0xa6c24880cd0ada)) (q (w 0xff40be80110572 0x19ea007c00d0002 0x4c42f884070326 0x13041b082650702) (w 0x1f4416806f05c2 0x74006800f0572 0x15d2007c0010022 0x3c04185730116))) (q (q (w 0x15ca009c0110572 0x4c2d182e70116 0x3e0078011001a 0x1d9427082a70759) (w 0x3240408571022a 0x46052829b09ce 0x4e104882703f9 0x4c1b783fd0021)) (q (w 0x6d4000839b0e82 0x3c2b5802708f2 0x1d0416e800d003a 0xe6c007856b0002) (w 0x2d409e4011803a 0x2040c0866703b6 0x334185822700fe 0x6d400882690572)))))) (q (q (q (q (q (w 0x11e414d84910ad6 0x1802008c00f004e 0x4c2da821f00b6 0x934104804d0f7a) (w 0x9c23c80a503ce 0x15c2009c2930966 0xd8413283810be2 0x1f42b984c105c2)) (q (w 0x4c0ac82b9099a 0xf82009c29b0922 0xb742bb806d01fe 0x20402485730a6e) (w 0x334266807d00fe 0x4400982690572 0x15ac00083fd001a 0x9c289829b0922))) (q (q (w 0x60a7801d001e 0x942b6814d0ae5 0x740008577001a 0x1fc13340018ade) (w 0x7ea007c0830102 0x3fc02681fd00ce 0x5940a540118056 0x3240ba82fd0062)) (q (w 0x192a009c07f0102 0xcc1d6400f801e 0x33a00ec04b019a 0x124c25d80cb0022) (w 0xa600087dc8023 0x34a000c0010ad1 0x71c0f0402b80aa 0xbe07d8008805b)))) (q (q (q (w 0x6ea018c1c5089d 0xa6c3168575070e 0x115c0d782ce8067 0xee04785b4806b) (w 0x1261b0808d0aed 0x3942b387bb06c9 0xa6014800101ce 0x1fca025c1cd0ae1)) (q (w 0x6942b540498092 0x13e0be8160809b 0x15aa029c1570ad5 0x5f438e40558216) (w 0x18e0be879a80b7 0x15aa033c17d0f3d 0x5f432e406d8212 0x1c60be83a680df))) (q (q (w 0x15aa030c17d00c1 0x5f4213407788ba 0x1ee088856a80f3 0x15aa00cc0190ad5) (w 0x1a42b5408f8c56 0x286012857280d3 0x600086c90051 0x12fa00ac0150e85)) (q (w 0xcac11c4029855e 0x2963ea82ca8147 0xbcc1b082b3005d 0x2a617080f0805f) (w 0x15c200bc0170a09 0x13cc09640ab8696 0x86400040b58536 0x2541578068816f))))) (q (q (q (q (w 0x2034c00d0002 0x2440e540898112 0x100c1c087208123 0xadc28d8411072e) (w 0x4ec061c579017b 0x10041d485b4818b 0x2cc118822c8197 0xa1c00040b38002)) (q (w 0x3140598578819f 0x6fc00040b38112 0x3460e08000818b 0x2069c23b0001) (w 0x57400040e582aa 0x25604a800081d7 0x2078c3850001 0x8b400040f9847e))) (q (q (w 0x3f6115800081f7 0x2080c22f0001 0x14c00040c7818e 0x40e11e800080a7) (w 0x2084c1530001 0x5e4000405b80b6 0x2fe05f80008217 0x2056c0b70159)) (q (w 0x1bc00041118b06 0x1de03b800080df 0x208bc6a70001 0x67c000407980f2) (w 0x47e1fb80008237 0x2090c4bd0001 0x107c000412388f6 0x4a62408000824b)))) (q (q (q (w 0x203dc07b0001 0x1db400040198032 0x4c60998000825b 0x2047c08f0001) (w 0x1d40004133830e 0x609a800080eb 0x42009c0b70025 0x20c407a4011816e)) (q (w 0x1b205bc12d017e 0x3c405140bf855a 0x3d4146806d011e 0xf4c02980c70252) (w 0x1b2051c0b30112 0x28c05b406d8346 0x11341eb837a8147 0x2ce0f2844905c2))) (q (q (w 0x4162b983670209 0x7e3e6801f0ca1 0x17a09ac4010091 0xb14132820b0222) (w 0x99202fc13504f6 0x15e402f87d5026a 0x17e1cd80770276 0x17c0ca804d0089)) (q (w 0x1161cd80770146 0x56a026c3490df5 0x169202fc5bd0822 0x96c32841358802) (w 0x11405083670136 0x14c051829b09e6 0x2e2022c39b00ee 0x9c296803b0822))))))) (q (q (q (q (q (q (w 0xec0d580fc8077 0xee065856701f2 0xc4c09385bb0169 0x94050810506ce) (w 0xa6c27985790076 0x7d201dc39b00ee 0x11401d40b58822 0x17a01dc0a30276)) (q (w 0xe6c03b85790122 0x28c01d82b70a2a 0x23c09182ba8077 0x4a407a828d003e) (w 0xf4c063807b0146 0x7e05b803b012a 0x4a407a806d0635 0x23c0bb84fd018e))) (q (q (w 0xec01a85730246 0x2540bb84fd07a6 0x15c201ac01f0146 0x942bb884904c2) (w 0xa6c27980350142 0x1f540714035803e 0xd400f80a3019e 0xee0678832803f)) (q (w 0x15a00fc035003e 0xa4c24982f9023a 0xa6c273817709fa 0x1163bb8086806b) (w 0xaea00fc00d003d 0x1ec3288001020e 0x19cc2bb40578112 0x8e415b851b0af2)))) (q (q (q (w 0x202c0b686dd0276 0xb4414c806907a6 0x17e00f80d90016 0xe0402f830908d1) (w 0x7c06c800b06f6 0x364174809880bf 0x17c044801f0002 0x15cc055821280d3)) (q (w 0x194c06c831100fa 0x17c04480690006 0xca000c01f0002 0x6000801f00ae) (w 0x406d80d5003d 0x36400c80848003 0x3d2000c01f0002 0x1662001c129017e))) (q (q (w 0x16fa00cc5970802 0x169a00fc5bd0802 0x12242ae4033826a 0x15414687cc80af) (w 0x31c069805581ea 0x26a02fc0fd0002 0xa6c279857306ce 0x4076808e80d3)) (q (w 0x17c080406d8716 0x1b604a806c80bf 0x31c03680c500a9 0x3c2000c00100be) (w 0x14c06380010006 0xfea000c0b700be 0x2c06c40038256 0x102c14781e080a7))))) (q (q (q (q (w 0x18cc3d980470312 0x6a402c4047856e 0x27c35a40238046 0xa640208023006e) (w 0x37416582f305da 0x13e42b385690faa 0x8e0bb85230536 0x3d2020c38d098d)) (q (w 0x1d0408b80090046 0x41cd80eb01ca 0xbcc0524023839e 0x6c405802500ab) (w 0x3e4081806f00e2 0x202c020401b81fa 0x8c407c806f0ace 0x132020c1770a76))) (q (q (w 0x15e401681890086 0x14ec14d862d0032 0x7c15b863302ee 0x8c02080fc8087) (w 0x131a011c001039e 0x8c40bb853b0faa 0xe6c3a0804181f2 0x1e9c0eb81fe809b)) (q (w 0x1b7c19f85750532 0x3a430d803d0702 0x1ac14d84f90736 0x9042ba403d81fa) (w 0x13401e85670ad2 0x72201ec39b0e82 0x15d414c802d046e 0xe0436f856905be)))) (q (q (q (w 0x13e405d80c101b6 0xadc319829b0c5a 0x3f40d5802708f2 0xb60168654809b) (w 0x32401b808b00ad 0xb940fe840b0336 0x1f5416f802d0312 0x18b41cd804d01c2)) (q (w 0x18cc0bb85230536 0x9c2968479056e 0x3f403580fd0356 0x1d0401e803f0082) (w 0xde09d839b01ca 0x7a01ec0e90175 0xf42b380c30482 0x5c409d801b00d6))) (q (q (w 0x1e003804f02de 0x15e405e88690085 0x8c01b8019000e 0xd92003c13b0002) (w 0x3742b380e30746 0x1c00dc5670ad2 0x81200fc1cf022e 0x17433d82f30fe6)) (q (w 0x4cc09b80730702 0x3a408881170236 0x3d40d4800501f2 0x6c09d804701ca) (w 0x6e0008007003e 0x1440ba80b50b81 0xcc00c8079008a 0x4003801f0036)))))) (q (q (q (q (q (w 0xe6c08540078276 0x14ec0894019800e 0xe04089401b82ee 0x16c0bb853b06f6) (w 0x6a00fc0010462 0x3ec00f82310faa 0x1c0908019019e 0x93400980cc800f)) (q (w 0x2bc25c84fe8033 0xadc319817505ca 0x124400c401b81fe 0x1fc00d40198536) (w 0x11e407f81f703fa 0x15a40ea8577004e 0x4b407e813b0356 0x15b4000800701a6))) (q (q (w 0xadc3198184800f 0xae426681188037 0x2b200fc2930926 0x12441d48035003a) (w 0x20403f829b09ce 0xa6c24880cd049a 0x15a400087610ae2 0xc4421f82c6803b)) (q (w 0x15cc08686b3078e 0x8e126807d0106 0x35c04683610139 0x74011801f0192) (w 0x342b68569000e 0x1c442038130803b 0x4cc0fe872701ee 0x45c06780f90356)))) (q (q (q (w 0x7e2b6802501b6 0x8e2b380b100c9 0x124425d853b003e 0x20c14d829302ee) (w 0x400e80a10ada 0x2841da8314803f 0x65410581108067 0x6ac00d82850912)) (q (w 0x14401d81170276 0x284013852d0106 0x4942d9401b81be 0x3e4050801b092e) (w 0xa6c27c856d0066 0x400e801f0037 0x95c0848060803f 0x940118079019e))) (q (q (w 0xa6c248856d0106 0x28400f81770a76 0x7400d8001003a 0x6e00680070002) (w 0x7200fc8290039 0x17cc2924015802a 0x18403183e701de 0x1c9c13580150716)) (q (w 0x7c06780f90266 0x7401280db0002 0x34003801b001a 0x159c04f83a4802b) (w 0x6e05083150faa 0x3dc127800307d5 0x58c14281fd0416 0x36c08b81330356))))) (q (q (q (q (w 0x12ec07c800d0ada 0x342b680830526 0x34034825b0142 0x7400a80250036) (w 0xc00680068007 0x3cc02740038ad2 0x1e0378121039e 0x2200ac11f0cb1)) (q (w 0x1b74037401b823e 0x1a00ec0011016 0x6e40524007800a 0x5cc0af804a803f) (w 0x3400a40238006 0x36200ac0030ebe 0xb2200ec75f003a 0xb417282cb05d6))) (q (q (w 0x1f5404b80390276 0x18b40af80090242 0x144c14984b30536 0x5cc0068001004e) (w 0x19c00e80230006 0x5400680010716 0x1f4c00180230ebe 0x92409840158006)) (q (w 0x99200ec2af0056 0xa94355402b8faa 0xc1418981d109be 0xb2c1b183010aea) (w 0xac2a8829b09f2 0x1f541fe857305b2 0x3400a801b003a 0xc0af802302e6)))) (q (q (q (w 0xa402a84688037 0x57c00d800501b2 0x1600a80230006 0x2400dc00d03c5) (w 0x1542004c003002a 0x20040bb84fd060e 0x40b9815f00b6 0x1c0018009000a)) (q (w 0xc00080050036 0xa002c015001a 0xe00280db01aa 0xdcc08781230125) (w 0xad4392400584da 0x1e1708075091a 0x2607d848b0851 0x15d42bb80130115))) (q (q (w 0x1fcc19d85708027 0x15a400280159092 0x1600680030002 0xb842b4819d0ae1) (w 0x16d200dc0030002 0xc14982090022 0x14400c401d8002 0x6c01885710aee)) (q (w 0x15b4000800507fa 0x742b64019801a 0x3400c88490ad2 0x2a42ba4005800a) (w 0x5c1b0820d07ba 0x40288003068e 0x15e41ec841105f2 0x140068001002a)))))))) (q (q (q (q (w 0x5aa00ac5690ae2 0x20b40598575022a 0xc0bb801d09fa 0x4028800d07a6) (w 0x3400a80050ada 0x272002c5690ae2 0x15a400283d90092 0x1200ac00d0ada)) (q (w 0x1b0c2de40178f7a 0x4c00840198092 0x410182930032 0xff400a80050006) (w 0xa4c00880188027 0x5400280030002 0x4c00b800d1092 0x21243f984468027))) (q (q (w 0xf4c00180b30ae6 0x4e00680150026 0x1b0c053836b001d 0x4441685750116) (w 0x144c009801901fe 0xc00080270526 0x3400a800505b2 0x6006856d0ad2)) (q (w 0x7a002c07d025d 0xbc230400f82e6 0x4138815f04ca 0x1c3ea800f0006) (w 0x1e000800302be 0x57c0258005088d 0x1ef4002c0010ae6 0x57c00387f30056)))) (q (q (q (w 0x10f401040078002 0x15e406c800b0682 0xc0af87d507a6 0x8c440086768017) (w 0x262bc800905c2 0x57c00487d50375 0x5dc29d84fd0002 0x39c18740098006)) (q (w 0x24046826f01aa 0x1c004400f8002 0x24059800a8013 0x4001800f07a6) (w 0x14c0024007800e 0x9941c087d506f6 0x40af80070fe6 0x6a40e981108003))) (q (w 0x3f40d580d101ea 0x94424856d0006 0x21a40a080f9001a 0x2001c0011066) (w 0x30d92 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h12 h31 h32 h55 h56 h59 h61 h71 h76 h77 h95 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u96 := (R (R (R Z3925 u12 12) u32 32) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have u62 := (R (R (R Z3939 u12 12) u76 76) u126 126)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u48 := (R (R (R Z3931 u12 12) u76 76) u112 112)
  have u60 := (R (R (R Z3938 u12 12) u76 76) u124 124)
  have good : Claims4 f s2546779 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1381,(R (R Z2722 u55 55) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z529,(R u34 Z1801 34),Z3341,Z529⟩,⟨Z937,(R u48 Z2026 48),Z3760,Z937⟩,⟨Z1141,Z2329,Z3945,Z1141⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R (R Z1469 u31 31) u61 61),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R (R Z163 u2 2) u12 12)⟩,⟨Z630,Z1867,Z3500,Z630⟩,⟨(R u18 Z971 18),Z2096,Z3823,(R u18 Z971 18)⟩,⟨(R u96 Z1213 96),(R (R Z2379 u112 112) u126 126),Z4038,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z298 u66 66),Z1534,(R u60 Z2969 60),(R Z298 u66 66)⟩,⟨(R Z722 u77 77),(R u34 Z1911 34),Z3589,(R Z722 u77 77)⟩,⟨Z1037,(R u98 Z2157 98),Z3877,Z1037⟩,⟨Z1268,(R (R u48 Z2458 48) u64 64),Z4153,Z1268⟩⟩,⟨⟨(R u1 Z408 1),Z1763,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u1 Z408 1)⟩,⟨(R u48 Z792 48),Z1980,Z3670,(R u48 Z792 48)⟩,⟨(R Z1072 u81 81),Z2223,Z3912,(R Z1072 u81 81)⟩,⟨(R u82 Z1319 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1393 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z554,(R u98 Z1827 98),Z3456,Z554⟩,⟨Z949,Z2041,Z3764,Z949⟩,⟨(R (R Z1155 u31 31) u55 55),(R u48 Z2333 48),Z3956,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1495 u95 95) u125 125),Z2912,(R u1 Z195 1)⟩,⟨Z634,Z1880,Z3521,Z634⟩,⟨Z995,Z2106,Z3831,Z995⟩,⟨(R u96 Z1225 96),(R u63 (R u48 Z2390 48) 63),Z4053,(R u96 Z1225 96)⟩⟩,⟨⟨Z314,(R u128 (R u96 Z1648 96) 128),(R (R (R Z3012 u114 114) u124 124) u126 126),Z314⟩,⟨Z735,(R u98 Z1932 98),Z3601,Z735⟩,⟨(R Z1046 u17 17),Z2174,Z3883,(R Z1046 u17 17)⟩,⟨Z1277,Z2499,Z1277,Z1277⟩⟩,⟨⟨(R u1 Z424 1),(R Z1770 u33 33),Z3318,(R u1 Z424 1)⟩,⟨(R u96 Z817 96),(R (R Z2005 u111 111) u119 119),Z3697,(R u96 Z817 96)⟩,⟨(R u18 Z1083 18),(R u60 (R u48 Z2235 48) 60),(R (R Z3919 u12 12) u76 76),(R u18 Z1083 18)⟩,⟨(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1415 u12 12) u32 32),(R u62 (R u56 Z2755 56) 62),(R u1 Z100 1)⟩,⟨Z558,(R u98 Z1837 98),Z3465,Z558⟩,⟨Z960,Z2064,Z3784,Z960⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u48 Z2342 48),Z3969,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),Z1500,(R (R Z2938 u59 59) u61 61),(R u1 Z211 1)⟩,⟨Z674,Z1893,Z3540,Z674⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),Z3858,(R u82 Z1000 82)⟩,⟨Z1242,(R u63 Z2398 63),Z4060,Z1242⟩⟩,⟨⟨Z320,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z320⟩,⟨(R Z750 u31 31),(R u98 Z1942 98),Z3632,(R Z750 u31 31)⟩,⟨Z1053,(R Z2196 u59 59),(R (R Z3895 u12 12) u76 76),Z1053⟩,⟨(R Z1286 u81 81),Z2525,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨(R u65 Z447 65),Z1790,Z3324,(R u65 Z447 65)⟩,⟨(R u82 Z907 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3719,(R u82 Z907 82)⟩,⟨(R u82 Z1108 82),Z2285,(R (R Z3928 u12 12) u76 76),(R u82 Z1108 82)⟩,⟨(R u82 Z1334 82),(R u60 (R u56 Z2652 56) 60),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,(R u62 (R u56 Z2768 56) 62),(R u1 Z104 1)⟩,⟨(R Z562 u76 76),Z1852,Z3493,(R Z562 u76 76)⟩,⟨(R Z964 u81 81),(R Z2086 u33 33),Z3803,(R Z964 u81 81)⟩,⟨(R u56 Z1189 56),Z2362,Z3976,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1521 u32 32),(R (R Z2961 u123 123) u125 125),(R u65 Z239 65)⟩,⟨Z709,(R Z1901 u97 97),Z3575,Z709⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3868,(R u82 Z1011 82)⟩,⟨(R Z1260 u17 17),(R u48 Z2448 48),Z4111,(R Z1260 u17 17)⟩⟩,⟨⟨(R Z402 u71 71),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z3194 62),(R Z402 u71 71)⟩,⟨(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111),Z1958,Z3641,(R (R (R (R Z776 u71 71) u77 77) u95 95) u111 111)⟩,⟨Z1064,(R Z2218 u111 111),Z3902,Z1064⟩,⟨(R u18 Z1297 18),Z2594,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z1795 u97 97),Z3333,(R (R Z509 u66 66) u76 76)⟩,⟨Z922,(R u56 (R u48 Z2019 48) 56),Z3739,Z922⟩,⟨(R u82 Z1120 82),(R (R Z2323 u111 111) u125 125),(R (R Z3935 u12 12) u76 76),(R u82 Z1120 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u60 (R u56 Z2665 56) 60),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1389 u95 95) u123 123),(R (R Z2724 u55 55) u61 61),(R u65 Z24 65)⟩,⟨Z531,(R u34 Z1802 34),Z3352,Z531⟩,⟨(R Z940 u17 17),(R u56 (R u48 Z2028 48) 56),Z3761,(R Z940 u17 17)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2330 48),Z3949,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z173,(R (R Z1470 u31 31) u61 61),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z173⟩,⟨Z631,(R Z1874 u33 33),Z3505,Z631⟩,⟨(R u18 Z972 18),Z2097,Z3826,(R u18 Z972 18)⟩,⟨Z1214,(R (R Z2381 u112 112) u126 126),Z4040,Z1214⟩⟩,⟨⟨Z308,(R u96 Z1538 96),(R u62 Z2971 62),Z308⟩,⟨Z724,(R u34 Z1916 34),Z3591,Z724⟩,⟨Z1038,(R u98 Z2158 98),Z3880,Z1038⟩,⟨Z1271,(R (R u48 Z2459 48) u64 64),Z4155,Z1271⟩⟩,⟨⟨(R u1 Z417 1),Z1764,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u1 Z417 1)⟩,⟨Z805,(R Z1982 u55 55),Z3680,Z805⟩,⟨Z1076,(R u48 Z2224 48),Z3913,Z1076⟩,⟨(R u82 Z1322 82),Z2623,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z88,Z1394,(R (R Z2748 u119 119) u125 125),Z88⟩,⟨Z555,(R u98 Z1828 98),Z3460,Z555⟩,⟨Z950,Z2044,Z3765,Z950⟩,⟨Z1156,(R u62 Z2337 62),Z3958,Z1156⟩⟩,⟨⟨(R u1 Z205 1),(R (R (R Z1496 u77 77) u95 95) u125 125),(R (R Z2933 u59 59) u61 61),(R u1 Z205 1)⟩,⟨Z637,Z1886,Z3524,Z637⟩,⟨(R u82 Z997 82),Z2109,Z3835,(R u82 Z997 82)⟩,⟨Z1235,(R u63 (R u48 Z2392 48) 63),Z4054,Z1235⟩⟩,⟨⟨Z315,(R u128 (R u96 Z1650 96) 128),(R (R (R Z3013 u114 114) u124 124) u126 126),Z315⟩,⟨(R Z747 u31 31),(R u98 Z1936 98),Z3602,(R Z747 u31 31)⟩,⟨(R Z1048 u17 17),(R Z2191 u59 59),Z3884,(R Z1048 u17 17)⟩,⟨Z1280,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1280,Z1280⟩⟩,⟨⟨(R u65 Z440 65),Z1778,Z3319,(R u65 Z440 65)⟩,⟨(R u18 Z894 18),(R (R Z2006 u71 71) u111 111),Z3703,(R u18 Z894 18)⟩,⟨(R u18 Z1087 18),(R u60 (R u48 Z2240 48) 60),(R (R Z3922 u12 12) u76 76),(R u18 Z1087 18)⟩,⟨(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1421 96),(R u56 Z2757 56),(R u1 Z101 1)⟩,⟨(R Z559 u76 76),(R u98 Z1838 98),Z3467,(R Z559 u76 76)⟩,⟨Z961,Z2076,Z3787,Z961⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u62 (R u48 Z2343 48) 62),Z3970,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z212 1),(R u62 Z1507 62),Z2958,(R u1 Z212 1)⟩,⟨Z675,Z1894,Z3543,Z675⟩,⟨(R u82 Z1007 82),(R u34 Z2122 34),Z3860,(R u82 Z1007 82)⟩,⟨Z1247,(R u63 Z2401 63),Z4104,Z1247⟩⟩,⟨⟨Z323,(R u98 Z1735 98),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z323⟩,⟨(R (R (R Z773 u77 77) u95 95) u111 111),(R u98 Z1943 98),Z3633,(R (R (R Z773 u77 77) u95 95) u111 111)⟩,⟨Z1057,Z2198,Z3896,Z1057⟩,⟨(R Z1287 u81 81),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨(R u65 Z452 65),Z1791,Z3325,(R u65 Z452 65)⟩,⟨(R u82 Z910 82),Z2011,Z3722,(R u82 Z910 82)⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),(R (R Z3929 u12 12) u76 76),(R u82 Z1109 82)⟩,⟨Z1337,(R u56 Z2653 56),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1453,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u65 Z128 65)⟩,⟨(R Z563 u76 76),Z1854,Z3495,(R Z563 u76 76)⟩,⟨(R Z966 u81 81),(R Z2088 u33 33),Z3806,(R Z966 u81 81)⟩,⟨(R u56 Z1192 56),Z2364,Z3978,(R u56 Z1192 56)⟩⟩,⟨⟨Z275,(R u96 Z1527 96),(R (R Z2964 u123 123) u125 125),Z275⟩,⟨(R Z718 u77 77),(R Z1903 u97 97),Z3579,(R Z718 u77 77)⟩,⟨Z1023,(R u98 Z2148 98),Z3873,Z1023⟩,⟨Z1262,(R u48 Z2450 48),Z4114,Z1262⟩⟩,⟨⟨(R Z403 u71 71),Z1746,(R u62 Z3196 62),(R Z403 u71 71)⟩,⟨Z777,Z1962,Z3644,Z777⟩,⟨Z1065,(R (R Z2219 u111 111) u123 123),Z3906,Z1065⟩,⟨(R u18 Z1299 18),(R (R Z2615 u55 55) u59 59),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z1796 u97 97),Z3335,(R (R Z511 u66 66) u76 76)⟩,⟨Z924,(R u48 Z2020 48),Z3756,Z924⟩,⟨(R u82 Z1121 82),(R (R (R Z2325 u77 77) u111 111) u125 125),(R (R Z3937 u12 12) u76 76),(R u82 Z1121 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2699 u114 114) u120 120) u124 124),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1390 u95 95) u123 123),(R (R Z2726 u55 55) u61 61),(R u65 Z25 65)⟩,⟨Z550,(R u34 Z1810 34),Z3385,Z550⟩,⟨(R Z941 u17 17),(R u48 Z2029 48),Z3762,(R Z941 u17 17)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2331 48),Z3951,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R (R Z1471 u31 31) u61 61),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R (R Z191 u66 66) u76 76)⟩,⟨Z632,(R Z1875 u33 33),Z3506,Z632⟩,⟨(R u18 Z974 18),Z2102,Z3829,(R u18 Z974 18)⟩,⟨(R u96 Z1216 96),(R u63 (R u48 Z2385 48) 63),Z4044,(R u96 Z1216 96)⟩⟩,⟨⟨Z309,(R u96 Z1540 96),(R u62 (R u60 Z2977 60) 62),Z309⟩,⟨Z726,(R u34 Z1918 34),Z3595,Z726⟩,⟨Z1043,(R u98 Z2160 98),Z3881,Z1043⟩,⟨Z1273,(R (R u48 Z2460 48) u64 64),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z420 1),Z1765,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u1 Z420 1)⟩,⟨(R u96 Z806 96),(R Z1983 u55 55),Z3684,(R u96 Z806 96)⟩,⟨(R u18 Z1077 18),(R u48 Z2228 48),Z3915,(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),Z2636,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u60 Z1398 60),(R (R Z2752 u119 119) u125 125),(R u1 Z89 1)⟩,⟨Z556,(R u98 Z1829 98),Z3462,Z556⟩,⟨Z951,(R (R Z2058 u112 112) u120 120),Z3773,Z951⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2339 62),Z3964,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z1497 u77 77) u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R u1 Z206 1)⟩,⟨Z643,Z1887,Z3525,Z643⟩,⟨(R u82 Z998 82),(R Z2114 u97 97),Z3837,(R u82 Z998 82)⟩,⟨Z1236,(R u63 Z2394 63),Z4055,Z1236⟩⟩,⟨⟨Z317,(R u128 (R u96 Z1652 96) 128),(R (R (R Z3017 u114 114) u124 124) u126 126),Z317⟩,⟨(R Z748 u31 31),(R u98 Z1937 98),Z3613,(R Z748 u31 31)⟩,⟨Z1051,(R Z2193 u59 59),Z3885,Z1051⟩,⟨(R Z1282 u81 81),(R (R (R Z2512 u17 17) u33 33) u50 50),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z441 65),Z1780,Z3321,(R u65 Z441 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3706,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1094 18),(R (R (R Z2275 u76 76) u112 112) u124 124),(R (R Z3923 u12 12) u76 76),(R u18 Z1094 18)⟩,⟨(R u82 Z1331 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 Z1425 96),(R u62 Z2762 62),(R u1 Z102 1)⟩,⟨(R Z560 u76 76),(R u98 Z1839 98),Z3488,(R Z560 u76 76)⟩,⟨Z962,Z2080,Z3789,Z962⟩,⟨Z1182,(R u48 Z2344 48),Z3971,Z1182⟩⟩,⟨⟨(R u65 Z226 65),(R u62 Z1509 62),(R (R Z2959 u123 123) u125 125),(R u65 Z226 65)⟩,⟨Z694,Z1898,Z3559,Z694⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3861,(R u82 Z1009 82)⟩,⟨Z1248,(R u63 Z2402 63),Z4108,Z1248⟩⟩,⟨⟨(R Z400 u71 71),(R u98 Z1736 98),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R Z400 u71 71)⟩,⟨(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111),(R u98 Z1948 98),Z3637,(R (R (R (R Z774 u71 71) u77 77) u95 95) u111 111)⟩,⟨Z1058,Z2211,Z3897,Z1058⟩,⟨Z1288,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1288,Z1288⟩⟩,⟨⟨(R Z455 u77 77),Z1792,Z3327,(R Z455 u77 77)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2013 48),Z3733,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1113 82),(R Z2299 u61 61),(R (R Z3930 u12 12) u76 76),(R u82 Z1113 82)⟩,⟨Z1341,(R u60 Z2655 60),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1455,(R u56 Z2871 56),(R u65 Z129 65)⟩,⟨Z621,Z1855,Z3496,Z621⟩,⟨(R Z967 u81 81),Z2091,Z3808,(R Z967 u81 81)⟩,⟨(R u96 Z1210 96),(R (R Z2376 u112 112) u126 126),Z4017,(R u96 Z1210 96)⟩⟩,⟨⟨Z288,(R u96 Z1528 96),Z2965,Z288⟩,⟨(R Z719 u77 77),(R u34 Z1906 34),Z3585,(R Z719 u77 77)⟩,⟨Z1025,(R u98 Z2151 98),Z3874,Z1025⟩,⟨Z1265,(R u48 Z2453 48),Z4127,Z1265⟩⟩,⟨⟨(R Z404 u71 71),Z1751,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z404 u71 71)⟩,⟨(R u48 Z781 48),Z1965,Z3651,(R u48 Z781 48)⟩,⟨Z1069,(R (R Z2221 u111 111) u123 123),Z3907,Z1069⟩,⟨(R u18 Z1303 18),(R (R Z2616 u55 55) u59 59),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z512,Z1799,Z3337,Z512⟩,⟨Z934,(R u56 Z2021 56),Z3758,Z934⟩,⟨Z1129,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3940,Z1129⟩,⟨(R (R Z1367 u31 31) u59 59),Z2700,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1392 u95 95) u123 123),Z2745,(R u65 Z28 65)⟩,⟨Z551,(R u98 Z1826 98),Z3445,Z551⟩,⟨Z948,(R u56 (R u48 Z2031 48) 56),Z3763,Z948⟩,⟨(R (R Z1154 u31 31) u55 55),(R u62 (R u48 Z2332 48) 62),Z3955,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z194,(R (R Z1473 u31 31) u61 61),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z194⟩,⟨Z633,(R Z1877 u33 33),Z3510,Z633⟩,⟨(R u18 Z981 18),Z2103,Z3830,(R u18 Z981 18)⟩,⟨(R u96 Z1222 96),(R u63 (R u48 Z2388 48) 63),Z4045,(R u96 Z1222 96)⟩⟩,⟨⟨Z310,(R u128 (R u96 Z1647 96) 128),(R u62 (R u60 Z2978 60) 62),Z310⟩,⟨Z729,(R u34 Z1922 34),Z3596,Z729⟩,⟨(R Z1044 u17 17),Z2170,Z3882,(R Z1044 u17 17)⟩,⟨Z1274,Z2488,Z1274,Z1274⟩⟩,⟨⟨(R u1 Z423 1),(R Z1768 u33 33),Z3317,(R u1 Z423 1)⟩,⟨(R u96 Z811 96),(R Z1984 u55 55),Z3686,(R u96 Z811 96)⟩,⟨(R u18 Z1081 18),(R u60 (R u48 Z2229 48) 60),(R (R Z3918 u12 12) u76 76),(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u60 Z1403 60),Z2753,(R u1 Z99 1)⟩,⟨Z557,(R u98 Z1836 98),Z3464,Z557⟩,⟨Z952,(R (R Z2063 u112 112) u120 120),Z3774,Z952⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u62 (R u48 Z2341 48) 62),Z3965,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2935 u59 59) u61 61),(R u1 Z207 1)⟩,⟨Z671,Z1892,Z3536,Z671⟩,⟨(R u82 Z999 82),(R Z2115 u97 97),Z3854,(R u82 Z999 82)⟩,⟨Z1239,(R u63 Z2396 63),Z4059,Z1239⟩⟩,⟨⟨Z318,(R u96 (R Z1653 u95 95) 96),(R u60 Z3085 60),Z318⟩,⟨(R Z749 u31 31),(R u98 Z1938 98),Z3620,(R Z749 u31 31)⟩,⟨Z1052,(R Z2195 u59 59),Z3886,Z1052⟩,⟨(R Z1285 u81 81),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z446 65),Z1789,Z3323,(R u65 Z446 65)⟩,⟨(R u82 Z906 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3716,(R u82 Z906 82)⟩,⟨(R u82 Z1107 82),Z2276,(R (R Z3924 u12 12) u76 76),(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),Z2647,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1444 u76 76) u124 124),(R u62 (R u56 Z2767 56) 62),(R u1 Z103 1)⟩,⟨(R Z561 u76 76),(R u98 Z1840 98),Z3491,(R Z561 u76 76)⟩,⟨Z963,Z2083,Z3801,Z963⟩,⟨(R u56 Z1186 56),(R u62 (R u48 Z2345 48) 62),Z3975,(R u56 Z1186 56)⟩⟩,⟨⟨(R u65 Z227 65),(R u62 Z1510 62),(R (R Z2960 u123 123) u125 125),(R u65 Z227 65)⟩,⟨Z695,(R Z1900 u97 97),Z3560,Z695⟩,⟨(R u82 Z1010 82),(R u34 Z2137 34),Z3866,(R u82 Z1010 82)⟩,⟨Z1251,(R u48 Z2446 48),Z4109,Z1251⟩⟩,⟨⟨(R Z401 u71 71),(R u98 Z1739 98),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R Z401 u71 71)⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1950 98),Z3639,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨Z1063,(R (R Z2217 u111 111) u123 123),Z3901,Z1063⟩,⟨(R u18 Z1290 18),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z491,(R Z1794 u97 97),Z3328,Z491⟩,⟨Z917,(R u48 Z2016 48),Z3735,Z917⟩,⟨(R u82 Z1115 82),(R Z2300 u61 61),(R (R Z3934 u12 12) u76 76),(R u82 Z1115 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u60 (R u56 Z2664 56) 60),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1464,(R u56 Z2878 56),(R u65 Z130 65)⟩,⟨Z622,Z1866,Z3498,Z622⟩,⟨Z970,Z2093,Z3809,Z970⟩,⟨Z1211,(R (R Z2378 u112 112) u126 126),Z4034,Z1211⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1529 96),(R u62 (R u60 Z2966 60) 62),(R Z296 u66 66)⟩,⟨(R Z720 u77 77),(R u34 Z1910 34),Z3586,(R Z720 u77 77)⟩,⟨Z1032,(R u98 Z2154 98),Z3875,Z1032⟩,⟨Z1267,(R (R u48 Z2456 48) u64 64),Z4128,Z1267⟩⟩,⟨⟨Z405,Z1753,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z405⟩,⟨(R u48 Z786 48),(R Z1979 u55 55),Z3661,(R u48 Z786 48)⟩,⟨(R Z1070 u81 81),(R (R Z2222 u111 111) u123 123),Z3908,(R Z1070 u81 81)⟩,⟨(R u82 Z1316 82),(R (R Z2619 u55 55) u59 59),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z524,(R u34 Z1800 34),Z3339,Z524⟩,⟨Z935,(R u56 (R u48 Z2025 48) 56),Z3759,Z935⟩,⟨Z1130,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3944,Z1130⟩,⟨Z1369,(R (R Z2721 u55 55) u61 61),Z1369,Z1369⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
