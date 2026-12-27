import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1499191) (lf 127008828350631) (lf 16912449566)) (node (lf 114908697059469) (lf 68723839311917) (lf 132506722107568) (lf 1597518)) (node (lf 32437673615371) (lf 1679437) (lf 563017031415988284) (lf 32437673615371)) (node (lf 1908873) (lf 53332287348821) (lf 95667175669776) (lf 1908873))) (node (node (lf 13355786375) (lf 1515577) (lf 16712081641) (lf 11677581358)) (node (lf 5570256915) (lf 4362534960) (lf 68727597867093) (lf 704590)) (node (lf 121508719763613) (lf 61028197523471) (lf 3227907) (lf 121508719763613)) (node (lf 26941189316623) (lf 14832787659) (lf 95667712540696) (lf 26941189316623))) (node (node (lf 5033287691) (lf 16711688377) (lf 68727060930637) (lf 12214599734)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 7986798679) (lf 16912449622)) (node (lf 105563922071704) (lf 131955422757064) (lf 3211577) (lf 105563922071704)) (node (lf 35737416622097) (lf 16980353229) (lf 10469269532) (lf 35737416622097))) (node (node (lf 112160656171146) (lf 102816351084699) (lf 7449960495) (lf 128655343566906)) (node (lf 119307280507017) (lf 14564270279) (lf 136904768684216) (lf 131957099724906)) (node (lf 12282290311) (lf 14564368595) (lf 3293533) (lf 12282290311)) (node (lf 1466419) (lf 128658297348290) (lf 138548935098396) (lf 1466419)))) (node (node (node (lf 1204363) (lf 531455546046693414) (lf 127558852591782) (lf 1597475)) (node (lf 114910844690577) (lf 139101174472891) (lf 67627817787443) (lf 1597536)) (node (lf 102814874558603) (lf 14027432139) (lf 139104664395965) (lf 102814874558603)) (node (lf 58827831894059) (lf 66526426882073) (lf 13087408144) (lf 58827831894059))) (node (node (lf 11208417415) (lf 66524816023607) (lf 4501501009324950700074) (lf 126455514972206)) (node (lf 14161207443) (lf 106115490054304) (lf 139104664576213) (lf 15704342606)) (node (lf 8117414157133615939732) (lf 495439394686681102) (lf 3244315) (lf 8117414157133615939732)) (node (lf 495422350444281870) (lf 1728667) (lf 10201096216) (lf 495422350444281870))) (node (node (lf 11476770955) (lf 67624059232307) (lf 139104127639757) (lf 131953610063926)) (node (lf 30238650327047) (lf 1679561) (lf 66528440393785) (lf 16241279072)) (node (lf 417827) (lf 1728595) (lf 3195205) (lf 417827)) (node (lf 62126769446929) (lf 139103053652125) (lf 105563585773596) (lf 62126769446929))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 1974385) (lf 138550948364346)) (node (lf 119309428072601) (lf 15638077641) (lf 8255332459) (lf 133057014022256)) (node (lf 127005875364007) (lf 16443449557) (lf 3211625) (lf 127005875364007)) (node (lf 92487031319405306755432466) (lf 860261) (lf 12482723870) (lf 92487031319405306755432466)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 13282160193960349040712) (lf 16107044899)) (node (lf 7674638256168252850316) (lf 138551351550138) (lf 134706483585203) (lf 16107044931)) (node (lf 12550627467) (lf 15906513101) (lf 139104597278908) (lf 12550627467)) (node (lf 129204361715851) (lf 103972048106303450790821912) (lf 126453501706256) (lf 129204361715851))) (node (node (lf 84122371432583) (lf 11511308765289750364184) (lf 130307900137643) (lf 136351119769646)) (node (lf 86321931657363) (lf 581699) (lf 138555110105300) (lf 16912449614)) (node (lf 2080587798) (lf 53331750412361) (lf 3260709) (lf 2080587798)) (node (lf 96768768688294) (lf 68725987057749) (lf 10201333784) (lf 96768768688294))) (node (node (lf 13624270987) (lf 67623924883483) (lf 138554371817676) (lf 105565599039546)) (node (lf 100615582834823) (lf 1630279) (lf 545000433883217976) (lf 16107044965)) (node (lf 30239724199943) (lf 16309199059) (lf 3342661) (lf 30239724199943)) (node (lf 106114751783057) (lf 6510313560) (lf 10469687324) (lf 106114751783057))) (node (node (lf 43432789794823) (lf 35738222026781) (lf 508967238281003088) (lf 12885688384)) (node (lf 7969822186296669536392) (lf 8560262142083443769480) (lf 2072701) (lf 138554706460786)) (node (lf 1515687) (lf 16443416725) (lf 3252619) (lf 1515687)) (node (lf 133603213598867) (lf 61029808365607) (lf 639006) (lf 133603213598867)))) (node (node (node (lf 4765048839) (lf 101167352135846) (lf 136904835915977) (lf 102266258800686)) (node (lf 1812127763) (lf 35738222010417) (lf 134156727763122) (lf 16643981379)) (node (lf 103914654638235) (lf 8707854109071898132620) (lf 974959) (lf 103914654638235)) (node (lf 128654538793098) (lf 119311240331416) (lf 136349106503696) (lf 128654538793098))) (node (node (lf 900803498022609030) (lf 12416639129) (lf 129758144315562) (lf 12214362166)) (node (lf 1237015) (lf 1630403) (lf 8121147447) (lf 15704342614)) (node (lf 106113677893785) (lf 53331750363153) (lf 3309863) (lf 106113677893785)) (node (lf 1450033) (lf 68725987057693) (lf 133051108442136) (lf 1450033))) (node (node (lf 86321394720907) (lf 549471593488007194) (lf 7584211023) (lf 12482953274)) (node (lf 101715094462613) (lf 109964519030918) (lf 136904835801273) (lf 131956831289446)) (node (lf 10847144912192639614982) (lf 1744981) (lf 3162451) (lf 10847144912192639614982)) (node (lf 16174817457) (lf 63229100089443) (lf 128653330300956) (lf 16174817457))) (node (node (lf 79174434898054) (lf 68723570860061) (lf 132507057856721) (lf 133053792796736)) (node (lf 17044376608787) (lf 13758980235) (lf 68727731888189) (lf 17044376608787)) (node (lf 1450121) (lf 531473140380483606) (lf 83572547584016) (lf 1450121)) (node (lf 133053390676114) (lf 4353927054535982366758) (lf 15704342558) (lf 133053390676114))))) (node (node (node (node (lf 1138823) (lf 65424767508519) (lf 127558852821190) (lf 11677319203)) (node (lf 114909770817679) (lf 68723839311901) (lf 1085497268139327664) (lf 704579)) (node (lf 10404224881745549475850) (lf 6241755211) (lf 563017030879117372) (lf 10404224881745549475850)) (node (lf 1044936280432230536) (lf 53332287348809) (lf 100065222246416) (lf 1044936280432230536))) (node (node (lf 10134610055) (lf 35737953558581) (lf 16175145161) (lf 11677646894)) (node (lf 12013707411) (lf 106115557171361) (lf 112434676543674628493180980) (lf 786510)) (node (lf 103914386137229) (lf 495439944778072134) (lf 3293443) (lf 103914386137229)) (node (lf 61026184060943) (lf 14832787611) (lf 100065759117336) (lf 61026184060943))) (node (node (lf 2885902347) (lf 136902151184537) (lf 110016824881924623227781164) (lf 12214640694)) (node (lf 47832447000599) (lf 1646787) (lf 7986798647) (lf 15435874400)) (node (lf 105563922071696) (lf 114912656949392) (lf 3277117) (lf 105563922071696)) (node (lf 62126769446959) (lf 14832738461) (lf 95667980976156) (lf 62126769446959))) (node (node (lf 1171471) (lf 103366643826858) (lf 7449927759) (lf 131953878499386)) (node (lf 119307817394325) (lf 15638012103) (lf 8389615731) (lf 133056611369066)) (node (lf 15503646887) (lf 14832804051) (lf 3318163) (lf 15503646887)) (node (lf 32439284441139) (lf 133056343859394) (lf 286750) (lf 32439284441139)))) (node (node (node (lf 1597579) (lf 531455546046693398) (lf 127008761233574) (lf 639011)) (node (lf 6493974569610265067656) (lf 139100906021021) (lf 4501537042520553046066) (lf 15436636262)) (node (lf 10537361547) (lf 15906480331) (lf 139104127525053) (lf 10537361547)) (node (lf 90068884532266470469812234) (lf 66526963769429) (lf 9664315408) (lf 90068884532266470469812234))) (node (node (lf 13355901063) (lf 66524279136281) (lf 4501501008774590709802) (lf 128654538260526)) (node (lf 12013756563) (lf 106115489988768) (lf 139104933028053) (lf 16107044942)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3326235) (lf 8117414157133615939724)) (node (lf 495422350444249102) (lf 1663131) (lf 13087473688) (lf 495422350444249102))) (node (node (lf 13624254603) (lf 67624059232299) (lf 139104396091597) (lf 133053121708086)) (node (lf 47830836371463) (lf 1745097) (lf 66528440164409) (lf 16643981408)) (node (lf 811043) (lf 63227757764691) (lf 3227973) (lf 811043)) (node (lf 12953460911) (lf 1135028616360984732) (lf 10469531676) (lf 12953460911))) (node (node (lf 25840603750411) (lf 1548349) (lf 62129856913489) (lf 13087801408)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 8255332411) (lf 136355548954736)) (node (lf 127005338427527) (lf 14564368533) (lf 3342701) (lf 127005338427527)) (node (lf 102816619585683) (lf 893029) (lf 12885426206) (lf 102816619585683)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 136905372803303) (lf 16241279011)) (node (lf 7674638256168252850312) (lf 138551150198940) (lf 133605898215603) (lf 16107724912)) (node (lf 1286173) (lf 14027432077) (lf 139104060407996) (lf 1286173)) (node (lf 129205167022219) (lf 136903762026649) (lf 128652524994576) (lf 129205167022219))) (node (node (lf 10268778631) (lf 12953526455) (lf 129207851638955) (lf 138550143057966)) (node (lf 117108525703317) (lf 614467) (lf 8121147507) (lf 786518)) (node (lf 2080587790) (lf 62128917192783) (lf 3309861) (lf 2080587790)) (node (lf 96768768688270) (lf 53332555767837) (lf 126454038577176) (lf 96768768688270))) (node (node (lf 11476885643) (lf 549472143847866410) (lf 138554573168844) (lf 12482797626)) (node (lf 83573018345606) (lf 56630687948871) (lf 545000433077911608) (lf 16241279077)) (node (lf 56628540203047) (lf 14295916691) (lf 3162443) (lf 56628540203047)) (node (lf 132504104607919) (lf 6510313552) (lf 10469769244) (lf 132504104607919))) (node (node (lf 43433863667727) (lf 68723839311931) (lf 508967238281003056) (lf 126456722931776)) (node (lf 7969822190145161576584) (lf 1663051) (lf 68727732084829) (lf 138555109113976)) (node (lf 1368201) (lf 65426915254343) (lf 3187075) (lf 1368201)) (node (lf 102266796662930) (lf 61029808136231) (lf 704542) (lf 102266796662930)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 16712016103) (lf 105564793733166)) (node (lf 3422740499) (lf 35738154893360) (lf 133605831098546) (lf 16644595832)) (node (lf 121506840682651) (lf 61028331806791) (lf 8188248174) (lf 121506840682651)) (node (lf 128655344099466) (lf 1810643) (lf 138548129792016) (lf 128655344099466))) (node (node (lf 1138699) (lf 16711622839) (lf 129207784521898) (lf 13087719478)) (node (lf 17044108140563) (lf 1663171) (lf 7986896999) (lf 16107044950)) (node (lf 106113677893777) (lf 62128917192721) (lf 3309867) (lf 106113677893777)) (node (lf 35737416622125) (lf 12839492372788570325020) (lf 136349643374616) (lf 35737416622125))) (node (node (lf 112710479093899) (lf 103916399648939) (lf 7584210991) (lf 12483035194)) (node (lf 119307280507029) (lf 1646665) (lf 136905574121688) (lf 133056342933606)) (node (lf 12282355879) (lf 6241820755) (lf 3277139) (lf 12282355879)) (node (lf 16174686353) (lf 106993846205060452603936802) (lf 131951865233436) (lf 16174686353))) (node (node (lf 95667176464522) (lf 35738221977629) (lf 132506990739664) (lf 136352327729216)) (node (lf 17044376608779) (lf 129206375243915) (lf 68727329366109) (lf 17044376608779)) (node (lf 1908913) (lf 531473140380385302) (lf 85771570872336) (lf 1908913)) (node (lf 4094074931) (lf 4353927053985891008550) (lf 16107044894) (lf 4094074931))))) (node (node (node (node (lf 1204359) (lf 65424767508503) (lf 127558852821158) (lf 12214255651)) (node (lf 97317584773261) (lf 95509714816837451367415836) (lf 1990771) (lf 1597526)) (node (lf 102814874558611) (lf 7315497035) (lf 139104664527069) (lf 102814874558611)) (node (lf 1400875) (lf 66526963769431) (lf 102264245534736) (lf 1400875))) (node (node (lf 11208351879) (lf 66524279136309) (lf 16712016073) (lf 11677728814)) (node (lf 10403111059) (lf 106115557105825) (lf 139104933028083) (lf 827470)) (node (lf 121508719730837) (lf 495439944778072078) (lf 3326211) (lf 121508719730837)) (node (lf 61026049777679) (lf 14832722075) (lf 102264782405656) (lf 61026049777679))) (node (node (lf 5033517067) (lf 16711622809) (lf 139104396091627) (lf 126456051843126)) (node (lf 30238650327059) (lf 1679555) (lf 7986667575) (lf 15704342624)) (node (lf 319523) (lf 131955422757008) (lf 3350935) (lf 319523)) (node (lf 62125695688721) (lf 16980353181) (lf 100066027552796) (lf 62125695688721))) (node (node (lf 25840603766799) (lf 103366643826842) (lf 7449927727) (lf 133053390143546)) (node (lf 119307280490633) (lf 13490512009) (lf 8389615723) (lf 136355146301546)) (node (lf 15503515783) (lf 16443416787) (lf 3260771) (lf 15503515783)) (node (lf 32439284424723) (lf 133056612294850) (lf 11677319198) (lf 32439284424723)))) (node (node (node (lf 1597587) (lf 531455546046595094) (lf 1908841) (lf 704547)) (node (lf 7674566190327676371080) (lf 139101174472861) (lf 134706483716307) (lf 15704342595)) (node (lf 12550643867) (lf 13758980237) (lf 139104597410012) (lf 12550643867)) (node (lf 102816082649227) (lf 66526963769417) (lf 9664380944) (lf 102816082649227))) (node (node (lf 13356032135) (lf 66524816023605) (lf 130307900334283) (lf 131953073193006)) (node (lf 14161240211) (lf 106115221553312) (lf 136355885498580) (lf 16241279054)) (node (lf 8117414155484147122316) (lf 53331750412365) (lf 3178789) (lf 8117414155484147122316)) (node (lf 495421800352890894) (lf 120960373571738) (lf 10201186328) (lf 495421800352890894))) (node (node (lf 10403045515) (lf 67624059232283) (lf 138554573168874) (lf 136351656640566)) (node (lf 47832447049751) (lf 1745101) (lf 545000433883349080) (lf 16912449632)) (node (lf 1315106070263595042) (lf 63227757748243) (lf 3260741) (lf 1315106070263595042)) (node (lf 11879702673) (lf 53332555800657) (lf 13087506460) (lf 11879702673))) (node (node (lf 43432789794827) (lf 35738222026805) (lf 62129856913457) (lf 12885540928)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 8255266875) (lf 138554572243056)) (node (lf 127005875298439) (lf 16443482325) (lf 3285391) (lf 127005875298439)) (node (lf 133603213631667) (lf 958565) (lf 548894) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 101717107859607) (lf 132506789404873) (lf 16912449571)) (node (lf 7674638256168252833928) (lf 138551351550108) (lf 134156727894226) (lf 16241279043)) (node (lf 51131384569883) (lf 15906611405) (lf 1007735) (lf 51131384569883)) (node (lf 102266259726474) (lf 136903761928345) (lf 131951059927056) (lf 102266259726474))) (node (node (lf 10268844169) (lf 106115288719513) (lf 129758144512202) (lf 102266795671606)) (node (lf 116558434312338) (lf 680003) (lf 8121147495) (lf 827478)) (node (lf 2080555022) (lf 53331750412305) (lf 3326245) (lf 2080555022)) (node (lf 96768768655502) (lf 68725987057741) (lf 128653061865496) (lf 96768768655502))) (node (node (lf 13624500363) (lf 549472143847866394) (lf 7584211051) (lf 13087752250)) (node (lf 100065692762246) (lf 127007083520135) (lf 136905641238745) (lf 16912449637)) (node (lf 10846928735012479320070) (lf 16309182611) (lf 3244363) (lf 10846928735012479320070)) (node (lf 132503030849681) (lf 6510280784) (lf 10469810204) (lf 132503030849681))) (node (node (lf 96216999387275) (lf 68723570860085) (lf 508967238280806448) (lf 128655746220096)) (node (lf 7969822190145161560200) (lf 12175328511995280900106) (lf 68727732084797) (lf 7969822190145161560200)) (node (lf 1908903) (lf 65426915254295) (lf 3219847) (lf 1908903)) (node (lf 133053390700723) (lf 4353927054535982596166) (lf 786462) (lf 133053390700723)))) (node (node (node (lf 10134560903) (lf 101167352037526) (lf 15638257865) (lf 11677491246)) (node (lf 5570224147) (lf 4362567736) (lf 2007157) (lf 16912449603)) (node (lf 103914386186389) (lf 44535523106831) (lf 3162371) (lf 103914386186389)) (node (lf 4094009387) (lf 1810635) (lf 85772107743256) (lf 4094009387))) (node (node (lf 1812062219) (lf 136901614297241) (lf 1941613) (lf 12214452278)) (node (lf 17044108140551) (lf 1728707) (lf 7986896983) (lf 16241279062)) (node (lf 106113677861009) (lf 132505178579089) (lf 3277107) (lf 106113677861009)) (node (lf 26941189365777) (lf 16980353237) (lf 138548666662936) (lf 26941189365777))) (node (node (lf 112710479126669) (lf 103916399648923) (lf 7449960551) (lf 12483076154)) (node (lf 88520954929289) (lf 5973286983) (lf 136905574121656) (lf 136354877866086)) (node (lf 11745419399) (lf 7852433491) (lf 3342675) (lf 11745419399)) (node (lf 132504104607889) (lf 106994141370980030466244642) (lf 133051376877596) (lf 132504104607889))) (node (node (lf 95667176464518) (lf 68723839311925) (lf 132506990739632) (lf 138551351017536)) (node (lf 32437673631771) (lf 15772246155) (lf 68727329235005) (lf 32437673631771)) (node (lf 1515657) (lf 531472590289027094) (lf 9663922192) (lf 1515657)) (node (lf 4094107701) (lf 128108608643239) (lf 16241279006) (lf 4094107701))))) (node (node (node (node (lf 1597575) (lf 65424633258023) (lf 1044962122311188646) (lf 12482723875)) (node (lf 114909770817677) (lf 106115557187741) (lf 67627817787475) (lf 786499)) (node (lf 10537361555) (lf 6241787981) (lf 139104664527037) (lf 10537361555)) (node (lf 32438747504683) (lf 53332287348761) (lf 105562780467216) (lf 32438747504683))) (node (node (lf 13355835527) (lf 35737953558553) (lf 1925227) (lf 11677769774)) (node (lf 12013723795) (lf 106115490054320) (lf 136905641320661) (lf 15435874382)) (node (lf 8117288054694580748428) (lf 495439944778039310) (lf 3350935) (lf 8117288054694580748428)) (node (lf 495422350444281894) (lf 1728715) (lf 105563317338136) (lf 495422350444281894))) (node (node (lf 9597722763) (lf 1531963) (lf 132507057873101) (lf 128655075131446)) (node (lf 47830836371475) (lf 1745091) (lf 2039929) (lf 16107044960)) (node (lf 352291) (lf 131955422724240) (lf 3178821) (lf 352291)) (node (lf 62126769446957) (lf 139103053717661) (lf 102265050841116) (lf 62126769446957))) (node (node (lf 43432789811215) (lf 103366643761306) (lf 7449731119) (lf 136351925076026)) (node (lf 119309428007061) (lf 14564335817) (lf 8389615675) (lf 138554169589866)) (node (lf 100617059360903) (lf 14832836821) (lf 3342691) (lf 100617059360903)) (node (lf 63225878470707) (lf 827491) (lf 12214255646) (lf 63225878470707)))) (node (node (node (lf 106662426919046) (lf 531454995955236886) (lf 66528037642343) (lf 15704342563)) (node (lf 7674638247921714299016) (lf 105565801365660) (lf 134706483716275) (lf 15705071722)) (node (lf 12550627475) (lf 14832771277) (lf 139104597409980) (lf 12550627475)) (node (lf 129205167055019) (lf 66526963769369) (lf 9664462864) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 66524816023577) (lf 130307900334251) (lf 133052584837166)) (node (lf 14161436819) (lf 1597507) (lf 138554908754132) (lf 16643981390)) (node (lf 17044175241230) (lf 62127843434573) (lf 3195173) (lf 17044175241230)) (node (lf 792729753094504590) (lf 1810525) (lf 10201251864) (lf 792729753094504590))) (node (node (lf 11476787339) (lf 67623924949035) (lf 131957302051020) (lf 138550679928886)) (node (lf 100615582834835) (lf 116561924391106) (lf 545000433883349048) (lf 15704342629)) (node (lf 1368103) (lf 12470512450370236071954) (lf 3293509) (lf 1368103)) (node (lf 16174686383) (lf 53332488683600) (lf 10469621788) (lf 16174686383))) (node (node (lf 25840603750407) (lf 35738222026797) (lf 62129856716849) (lf 12885606464)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 13946297033705831350330) (lf 136355683172466)) (node (lf 1450151) (lf 14832803989) (lf 3342709) (lf 1450151)) (node (lf 133602945163411) (lf 1892455) (lf 1597470) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 100617327796375) (lf 16175145191) (lf 100067235512366)) (node (lf 1204243) (lf 1581121) (lf 134156727894194) (lf 16241942642)) (node (lf 88521223397525) (lf 15906480269) (lf 1007727) (lf 88521223397525)) (node (lf 128655344124075) (lf 136354006204616) (lf 133050571571216) (lf 128655344124075))) (node (node (lf 13490135177) (lf 136902151184567) (lf 129758144512170) (lf 105565330604086)) (node (lf 116558702747794) (lf 811075) (lf 8121147479) (lf 15435874390)) (node (lf 88521223381137) (lf 62127843434513) (lf 3162407) (lf 88521223381137)) (node (lf 96218677297294) (lf 53332555702301) (lf 131951596797976) (lf 96218677297294))) (node (node (lf 7453250302387237781643) (lf 549472143847800858) (lf 7584211047) (lf 12482887738)) (node (lf 1253401) (lf 126457260597442) (lf 136905641107641) (lf 128658296356966)) (node (lf 10847144907794593103878) (lf 1089987672217763986) (lf 3342667) (lf 10847144907794593103878)) (node (lf 12953460881) (lf 1859683) (lf 126454307012636) (lf 12953460881))) (node (node (lf 96216999387271) (lf 68723570860077) (lf 508967238012370992) (lf 131954281152576)) (node (lf 1269787) (lf 15772262603) (lf 68727732019293) (lf 1269787)) (node (lf 1515697) (lf 531473140380483654) (lf 3342715) (lf 1515697)) (node (lf 133053122240658) (lf 4353927054535982596134) (lf 15435874334) (lf 133053122240658)))) (node (node (node (lf 11208302727) (lf 100617260679318) (lf 136905372803273) (lf 13087653934)) (node (lf 3422773267) (lf 4362567728) (lf 68727597867123) (lf 16913031292)) (node (lf 103914386186381) (lf 61028331806735) (lf 3187075) (lf 103914386186381)) (node (lf 1433647) (lf 1810587) (lf 10200793112) (lf 1433647))) (node (node (lf 2885804043) (lf 12953526425) (lf 68727060930667) (lf 12214517814)) (node (lf 30238650343447) (lf 1859779) (lf 7986896951) (lf 16643981398)) (node (lf 88521156264080) (lf 132505178546321) (lf 3309875) (lf 88521156264080)) (node (lf 62125695688749) (lf 14832803997) (lf 10469228572) (lf 62125695688749))) (node (node (lf 112159850864778) (lf 103916399583387) (lf 7449960527) (lf 126456320278586)) (node (lf 119307817394327) (lf 14027399367) (lf 136905573990584) (lf 138553901154406)) (node (lf 15503581351) (lf 7852499029) (lf 3211609) (lf 15503581351)) (node (lf 1080969475564880016) (lf 133606435250403) (lf 136349911810076) (lf 1080969475564880016))) (node (node (lf 95667109314694) (lf 35738221912093) (lf 132506990543024) (lf 639043)) (node (lf 32437673615379) (lf 1053954476615417994) (lf 563017031416119356) (lf 32437673615379)) (node (lf 1908921) (lf 1777753) (lf 9663963152) (lf 1908921)) (node (lf 7852236853) (lf 128108608413863) (lf 16643981342) (lf 7852236853))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd62c781c50c49 0x1bde0e281c90c35 0x1bdc2c081c30b0d 0xccc22c83228def) (w 0x115c22c86a68df3 0x1bf617382ce8df7 0x18a237fc4b507e9 0x18b2380c6d908b6)) (q (w 0x1c06380845708ca 0x1b2a381c15307f5 0x16da382c6c3081e 0x1c1e37586c7071e) (w 0x1332384c3df0805 0x86a385c40f096a 0x1c3e10f870d82e2 0x10d2388c2290411))) (q (q (w 0x1bf2389c2bb057e 0x63c0db47158612 0x1c660c282668e2f 0x1c6e06881670439) (w 0x10d238ec32b07a9 0x70c150471f891a 0x17940c785e88e43 0x1c9611084d08e47)) (q (w 0x1ada393c40d0999 0x1b62394c4b5096e 0x1afa395c45508ba 0x1ca639486dd0982) (w 0x1cb631884b70c45 0x1cbe25b84c50c99 0x1cbc35f84b90c7d 0x12d425c86448e63)))) (q (q (q (w 0x193426186dc8e67 0x6240d447338e66 0x1cde1c283d48e6b 0x69a39cc1f1001d) (w 0x14421c473b8386 0x2fc09a473d8366 0x1d06222847a8e7f 0x12623a1c1690809)) (q (w 0x111421a4745894a 0x19f414386688e8f 0xa3414586508e93 0x107c26d47498e92) (w 0x1d36342800e8e97 0x3a3a7c1d90559 0x1b323a8c1070216 0x3a3a9c65b0516))) (q (q (w 0x19ac00747558d3e 0x1d66344800e8eaf 0x6c23adc655001d 0x12dc379475d82d2) (w 0x12e431e475f8d82 0x29406a47618d5e 0x19bc26286368ec7 0x179c26285f28ecb)) (q (w 0x1da631d800e8ecf 0x19bc31f82290d7d 0x1db6262864e8ed7 0xb3a3b7c169043d) (w 0xe1432647718782 0x1b2a3b9c6410c7e 0x1dd632086710452 0x5342a085750a5d))))) (q (q (q (q (w 0x1acc25b86ca8a83 0x1de627185008eef 0xb023bdc1cb0c65 0x12dc333477d8a8e) (w 0x12dc2ff477f8cb2 0x12e42ff47818be6 0x11642f847838bce 0x149c29a47858bf6)) (q (w 0x1340db4527829a 0x1e1e25284de8a6b 0x13823c4c11104cd 0xa24132478b82ea) (w 0x99402982628f1b 0x18940c687588f1f 0x1e4e0c781b08f23 0x1b2a3cac18f0871))) (q (q (w 0x19e23cbc6410972 0xa9a3ccc66f097a 0x129424b479b83a6 0x1e7e1ef84368f3b) (w 0x1e8636f84130dd9 0x1ada3d1c4a509b5 0x11fa3d2c6bb0826 0x105c20447a78896)) (q (w 0x104c31647a982be 0x49405b47ab8c52 0x4d42fd412586de 0x1ebe19385f08f5b) (w 0x1ec62fd84550bf1 0x6da3d9c1690811 0x118c2f847b582d2 0x117c2fc47b78bee)))) (q (q (q (w 0x7b42f447b98be2 0x180427184e70bfa 0x9cc13885e08f77 0x1efe271851a8f7b) (w 0x1f062ee82710cc9 0x1f0e2e182830c65 0x1f1630d84670cd9 0x1f1e15c82bf0815)) (q (w 0x1e123d7c1350f5d 0x8c23e4c7b70826 0x14d413342318a82 0x187c0074535831a) (w 0x1f2e1bd866e8a83 0x1f3635084630d6d 0x17e23e7c681001d 0x6ca3e8c5fd07b2))) (q (q (w 0x5d424047d3831a 0x117422b86e08fab 0x1f660e581b48faf 0x12ec35e47db82b6) (w 0x3f42eb47dd8982 0x86a3efc65f0bee 0x12023f0c0cf03d6 0x18c23f1c2e705da)) (q (w 0x13423f2c623070a 0xa0c14e47e7893e 0x1fae1c484d08fd3 0x22a3f6c1e704a9) (w 0x10a23f7c049009e 0xc4422847f1887e 0x5fc3f9c48108fa 0x1fde1c784d08feb)))))) (q (q (q (q (q (w 0x19623fcc1e70915 0x6240d647fb84ca 0x1ffe0cc82688ffb 0x429685730a39) (w 0x10342674801829a 0x201624f85fe9007 0x18021fdc14f07f5 0x14740004805900a)) (q (w 0x784107451d8a3e 0x1fde11587f68a3f 0x13fa281c43f0a05 0x79c1294807893a) (w 0x202e115820c9013 0xa7a406c76b0539 0x784105480f8372 0x204e135829c9023))) (q (q (w 0xa8240ac14f0419 0x8a42dd48178372 0x8a430d4819844e 0x9ac38c481b8c2e) (w 0x207611584d08e33 0x10ea40fc1530359 0xa82410c04f00a2 0x111421b48238452)) (q (w 0x209e138829c904b 0x1432414c1e70411 0x8a42f5482b888a 0x19ac114869a905b) (w 0x20c621e8474905f 0x12b23b8c3bd0ee1 0x54c0d5483386d2 0x20de05f820a906b)))) (q (q (q (w 0x163a41cc1e70415 0x144241dc5f500ca 0xd941ab483d893a 0x21060e681b4907f) (w 0xa7a421c43d0a25 0x15cc2ac484584d6 0x15cc2a945478a8e 0x156624f86b08aa7)) (q (w 0x992423c40d09a5 0xa2428848499026 0x213625585109097 0x213e31681c10b29) (w 0x213a428c38909a5 0x213a429c19f0386 0x1274267484f8dee 0x215e115867a90ab))) (q (q (w 0x133a42cc43f08e9 0x5ec23f485b881e 0xbbc167485d88f6 0x12bc26d485f86d2) (w 0x218e207847290c3 0x219626d817f09bd 0x11c2433c17b09c1 0x16ac0074869887e)) (q (w 0x21b624e84d090d7 0x78e0f181e51001 0xaa20f2c5090961 0xb3a437c2ab02ee) (w 0x7b410f487185d2 0x16340e281aa90e7 0x21de0f6826890eb 0x144a43cc49d0a01))))) (q (q (q (q (w 0xda4286487b84d6 0x21fe252850c90fb 0xb62440c5090529 0xcec1ea488385c2) (w 0x221e1b68494910b 0xf42444c271053d 0x206c105488b870e 0x160a446c6170c62)) (q (w 0x4c2447c61700ca 0x12e43fb489181ee 0x224e06081308fef 0x146a44ac1ed0935) (w 0xb7c20448978966 0x3f4449489985d2 0x227624884ac9137 0xc9244fc1d908f9))) (q (q (w 0x1202450c4590666 0x4e415448a38826 0x229e0338132914b 0x134a454c0fd0261) (w 0x146a455c40f071e 0x12d428d48ad88ce 0x22c62248434915f 0x11c2459c1ed092d)) (q (w 0xbf421d48b58666 0x7ca45cc3df116f 0xf7c45c849b0326 0x30c1bd48b98012) (w 0x22f603381349177 0x22fe30b84c306f5 0x22fc1c980c30b41 0x21941bf862305a6)))) (q (q (q (w 0x22fe3148617094e 0x1f94460c0cd06f5 0x188c31285e505a6 0x18a42618621117e) (w 0x168245cc6171172 0x33409848bf9126 0x23160c988769187 0x58c463c4170809)) (q (w 0x125425484531193 0xf52465c2cd07be 0x75c15648cd8662 0x234620683f4919f) (w 0x234e43283670759 0xcd41ea48d5894e 0x23661d783d091af 0x18943f288db875a))) (q (q (w 0x179246ac8d511bb 0x21941c985a11126 0xdda46fc0f7094e 0x14942a2855d069e) (w 0x187406580c70002 0x179409884c10c06 0x188416980f70076 0x121431287e50c46)) (q (w 0x237c465862906b2 0xee45c862311aa 0xea301c26b09fd 0xb4c1bd403b85fa) (w 0x126405588d29173 0x187c01d800f094e 0x234e1dc83d09197 0x187c3f287510b86))))))) (q (q (q (q (q (q (w 0x126425486330c4a 0xec00788dd0156 0x146a465c8cb0c3e 0x237631488d588c6) (w 0x3c0f786170972 0x129c318862109ce 0x18cc24d87390c32 0x187c21684950952)) (q (w 0x102a01dc03b1196 0x238620188df82ea 0x232c216803b05b2 0x3dc449403b8c3e) (w 0x188c1d685e51197 0x21941c983670b42 0x8e410e48e3894e 0x239e068816111cb))) (q (q (w 0xa1c45248e98b42 0x15462a882c091d7 0x18cc476c4e70a35 0x23a2477c4b50952) (w 0x179446d80f71126 0x229246dc6230c2e 0x23042f248e9851a 0x18c425a87e511b6)) (q (w 0x1894310862305a6 0x236e314803b11c6 0x18c444a88ef0c31 0x185a471c495094e) (w 0x118c47188ef9182 0x18842f282d30fca 0x18c425a86230c4a 0x236c2168495094e)))) (q (q (q (w 0x59446348db8c52 0xb4202416588a6 0x12542548164918f 0x236c16683df11c7) (w 0x103c37f403b8076 0x236e314862d0e02 0x1864478c2730539 0x23d6031813491e7)) (q (w 0x22d247bc32b07a5 0x1ce247cc463081e 0x103c1fa48fb8326 0x7cc004819491fb) (w 0x236e1eb88da91ff 0xf3a480c23f0559 0x23b430c49038656 0x241e1c4881c920b))) (q (q (w 0xa9a484c2610329 0xac10e490b83b2 0xccc23a490d805a 0x24461bf83ce921f) (w 0x11c2489c4c10a35 0x3041bd4915881a 0x86248cc5a1122f 0x246e260823b07f6)) (q (w 0x126c21d80531211 0x185c0f689049213 0x123c432837f1182 0x188c26085e50e02) (w 0x2454270491d8c52 0x247e1c385a1048a 0x246c30b88c106fe 0xf5c47c8631123a))))) (q (q (q (q (w 0x130416983331212 0x188c31286210bca 0xc54185843d075a 0x18a422486330c5a) (w 0xec16784470e02 0x23ec47f49098c3e 0x100c202802d02c6 0x126c21d84b10836)) (q (w 0x112448483df092a 0x187c01d82cf0616 0x23fe16983768077 0x188a484c33708e1) (w 0x1f9248ec6290982 0xb4c1bb837f123e 0xd2421e86210666 0x247438086290076))) (q (q (w 0xb3a48ec6230c5a 0x2474312491f86a2 0x24860bb821c923b 0x2474491c447123d) (w 0xf3a48ec03b0c3e 0xac10f49258666 0x5c427049278816 0xf7c494c41b080a)) (q (w 0x7b4479861a9257 0x1012479c221046e 0x24be20d892d82c6 0xf7c31184c50c2e) (w 0x152c1604931923a 0xb4448a84028a97 0xf7c1a4843d06ee 0xccc22c803b123a)))) (q (q (q (w 0x24541bf892a922b 0x24c431186250c42 0xb6248ac62d123a 0x24c62018405005a) (w 0x188c39687e506ed 0x2384168803b0692 0x189448e83df122a 0x247620984da922b)) (q (w 0xec30f89231229 0x245605f81308077 0xe62491c77110fd 0x1382499c4dd047a) (w 0xe1c2d0824511a2 0x1304380837b06fe 0x18a416980cd0c52 0x24140f6891a926b))) (q (q (w 0xf5c16989350c2e 0x189421a86210bca 0x1c0430f82cf05ee 0x18a401d86230982) (w 0x18944928620920b 0x21fc43283af06fe 0xec4828633094a 0x153c16049058c5a)) (q (w 0x246e25884948a9f 0x18841eb82d30dfd 0x103c31182f7086a 0x18b438089050c62) (w 0x187c16786290076 0x241619e847e8dff 0xc9a49ac8d108f5 0xcac19e858100ce)))))) (q (q (q (q (q (w 0x13041698463126a 0xf5c31186210bca 0xf4249ac2f7086a 0x151c160493786fe) (w 0xb3c49a86fe8a8f 0x1bfe314803b0c3e 0x1be249ac8d109b5 0xe4c48c493985a6)) (q (w 0xb4c49a84c106fe 0x18842f284c108c6 0x129c24a83d70c46 0x11c248cc6ff0c52) (w 0xef428644418882 0x24ee0c28252926b 0x249447c84fb0e15 0xb4c46d849489f7))) (q (q (w 0x234423e48db8c52 0x76c3148631096a 0xb4c46d885d0686 0x18a4166862108c6) (w 0x12541eb86230c62 0x234601d86ff1232 0x13ec316871d10b9 0x18943f286290c42)) (q (w 0x18c446884a90c66 0x13ee48c803b0dfe 0xc8a37fc3af07a5 0x96c0ca48d185e6) (w 0x246617b82ce91b7 0x1cb449887e50e4d 0x189425386310c3e 0x13ec1ef8495093a)))) (q (q (q (w 0xf7c21a861f1232 0x9a227dc4fb0076 0x8bc14e472781ee 0x24fe11382a0927b) (w 0x250610d80290431 0xf8a4a1c23709bd 0x28c05b43e3857e 0xb5e15c82d6928b)) (q (w 0xd5a16cc2b905b1 0xaec17f4357857a 0x1c5615d871485ff 0x20fa427c297109d) (w 0xae4441483f857a 0x7961b681e49107 0x128a1f4c3e90821 0xacc17a43ed87da))) (q (q (w 0x51e0a3818a85eb 0x5520c5c14903d1 0xfac2214155828a 0xd3e15a834e83d3) (w 0x55a0acc14502b1 0x52c1ed4157828a 0xf760a583dc87b7 0x22ea1f5c4c51181)) (q (w 0x131428d4411870e 0x128e29180008887 0x2291c5250001 0x14b40a640018a42) (w 0x1496297814c8a43 0x532296c5310299 0x1524160414d8a66 0xb062a682c08a5f))))) (q (q (q (q (w 0x14da277c57709dd 0x15d429245318ae6 0x14be2ba852e8a4b 0x152a000c5710001) (w 0x15b42b245338ae2 0x14b62b6852c8a6f 0x1582160c56d0581 0x158c25145498ac6)) (q (w 0x152e2b1854e8947 0x148a295c5450a55 0xadc1ed45238a8a 0xf7615b83dc87b7) (w 0xf721edc3e707b5 0xafc1f043dd87ce 0x15361b2889c8a8b 0x3a2a7c2bf001d))) (q (q (w 0x1a2c00745618bde 0x159634b800e8ac7 0x3a2b6c693001d 0x1a6c00745718b9a) (w 0x15d6347800e8ae7 0x1c422bbc589001d 0x12d445545cd8972 0x104626284108e23)) (q (w 0x227627d861f123d 0x146a455c2f70869 0x14c0cc48bb88ba 0x2526139829e928f) (w 0xde229fc4a30a7d 0xd8c443494b819a 0x125c1b2849a86c7 0x2536066820a910f)))) (q (q (q (w 0x146a4a7c45f0a35 0x12dc28d49518e5a 0x1146228847a92a7 0x4d406580c70a45) (w 0xa06140852692ab 0x8724abc4a71239 0xa0c14f495982da 0x257640b847e92b7)) (q (w 0x12021fec3fd0431 0x15024afc413101e 0x7b4088821902da 0x258e179832492c3) (w 0x4d24b2c2890a25 0x25a60338967819a 0x146a4b5c4ed0a35 0x10f4238496d89ca))) (q (q (w 0xe24060837892df 0x25ce059812892e3 0x146a4bac28b0a21 0x25bc286497788b2) (w 0x25ee012800e92f3 0x18a23f3c4b30fcd 0xd241bb48ff91fe 0x25fe274851a92fb)) (q (w 0x225a4c0c34906f1 0x13ac28d489789c6 0x261621f84fe9307 0x21924c3c9770c59) (w 0x30409a49898956 0x263625e851a9317 0x113c286498f8c46 0x264e255850c9323)))))))) (q (q (q (q (q (q (q (w 0x24c24cac0f71185 0x2e409849978826 0x266e0f082649333 0xb3a4cec4ad0a19) (w 0x23921e3c3c70792 0xd9c43e48e582c6 0x100a4cfc99d10fb 0xb7c23d49a1882a)) (q (w 0xba423e49a385c6 0xf7c48d49a588fe 0x26a61ef8434934f 0x11ec23e81db0685) (w 0x10344ce82cb059a 0x18c4286849d099a 0x10400885229357 0x2352008c3270646))) (q (q (w 0x2741a749ad8e5a 0x15724d7c37706f6 0xdec04e834f0022 0x1054384409d86ee) (w 0xc2c17f49b18076 0x105c4d187089367 0x26a425482f7059e 0x26d630f84450a1a)) (q (w 0xb2c168897d1235 0x1cb4311803b1362 0x18ac4da83df0fca 0x151c4d749b788be) (w 0x26e618d83310a8f 0x156c27d82db0581 0x189c1bb89af0692 0x1502160c62f0c3a)))) (q (q (q (w 0x1c241aa82db85aa 0x227416584151236 0x1e7c4d4805505ee 0xebc1ef89b5136e) (w 0x26aa2adc45f0c56 0xebc4d5c633088a 0x13324d7c7e50e5a 0x14bc2b483e987d2)) (q (w 0x11a430e8627136f 0xf524ddc49f076a 0x1cb44dd83310fca 0x26bc318862f0fca) (w 0x254422f862b0ab6 0x26722adc9ad0c52 0xec43198445136a 0x117c315855b06b2))) (q (q (w 0xebc4d6862912a2 0x26da2adc72d130e 0x111c4554951893e 0xc8c02082f49157) (w 0xd2c1bb4323864e 0xc6c198832d12a2 0x26ac1a5c3cf08c6 0x1874313845f0c56)) (q (w 0x146c242862d0c62 0x156c39689770c46 0x1054481874092a3 0x18a431586330ee2) (w 0x187c231845f0696 0x188c318861d0c4e 0x156c39689770c5a 0xd2e396851b12a2))))) (q (q (q (q (w 0xcb41988463136d 0xd644be89a69207 0x26e218dc31b1206 0x189c196831b0942) (w 0x18cc31186310c3a 0x18b422f862b136a 0xd2c317872d12ee 0x227218dc4630c52)) (q (w 0x10544d484a185ee 0xf3a481c7091362 0x25f218dc55b0636 0x11144d1455b85a2) (w 0xd8c2ad89a709f6 0x18ac1ef89030636 0x188c231845f0c52 0x18bc39689770c5a))) (q (q (w 0xc6e396851b0696 0xd2e4d382cb09f5 0x229218dc7e50635 0xbf41d64363847e) (w 0xccc1ea472d8222 0x269e222885c92a3 0xf5419583330c5a 0x18ac27186330fca)) (q (w 0x26ae18d862f09d2 0x10ec01d819305b5 0x22724d6c3df1352 0x26b417b82fd05b6) (w 0xd2c27383550c32 0xb6e48189b50c66 0x26a401d82c908a5 0x5b416a840a935b)))) (q (q (q (w 0x26d64a8862c935f 0x26ac3f2831b05b6 0x26a44d889ac85b7 0x188c1a583a10ab6) (w 0xb8c202434b8fca 0xe744d442e38816 0x26c61ef84950a0a 0x10f420688b50c59)) (q (w 0x156c4d487091206 0xb6c1a589b10742 0x188c18d85150a2e 0x1ffa16dc9ab0fca) (w 0x1c944b0434b8756 0x12741a583ad021e 0x22321d0c1ed0932 0xd2c28981e10512))) (q (q (w 0xeb21a5c2ff0616 0x3341a5855b9122 0x18cc28a83a10c2e 0x18ac276861909ca) (w 0x1f944d582db0bca 0xd2e318831b0c46 0xa2430d881b0539 0x9a413381ed04d6)) (q (w 0xd2c08883ad00aa 0x13b430c84e50c66 0xc6c4d582db0c56 0xa24133434b8c62) (w 0x86411c80d28743 0x664001816310e6 0x992318c1ed04d2 0x185a392c5110922)))))) (q (q (q (q (q (w 0xea42f286311296 0x14541a5834906aa 0x18644d587e50c46 0xc6c16d862b09da) (w 0xd2e02a82fe85b7 0x18c624c850904c9 0xb6c1d787e507a1 0x206e110829c85b7)) (q (w 0xccc31684230e81 0x13ec446c3d50656 0x139c27686330c56 0x223425849038c32) (w 0x12641f084fb0596 0x240c30f81ed112a 0xc6c3f289ab05b6 0xc6c28a85e511de))) (q (q (w 0xb6c31482d30fca 0x434132488d8c46 0x111438f882a91df 0xb4c4be888c8e3f) (w 0xc6c28a82db0c52 0x9a216dc7e50c46 0xbb43a0431b83ee 0xbcc37c488d85ce)) (q (w 0x252e08482669207 0x251c13249618326 0x26ae3848628928f 0x11024d8c4530869) (w 0x1054228432f865e 0x2e409a44418592 0x26de0f6821888a3 0x9a24dcc4150e81)))) (q (q (q (w 0xb6c31249bb8696 0x26f61dc83d285b7 0x26fe1e183bf059d 0x114a4e0c1dd0559) (w 0x271621a89c3862a 0xf4a4afc8f712bd 0x154c3be49c78666 0x12ec46a45538646)) (q (w 0x8dc153477d8c52 0x272e225850c9393 0x137a4e6c1f9043d 0x3dc09949cf86fe) (w 0x274e0bb847c93a3 0x22fa4eac37f07a9 0xeb412288bf81ee 0xd9449889d3085a))) (q (q (w 0x247443084e10596 0x261c311861f0826 0x188c25e82db0bca 0xb8449843658c5e) (w 0x1c7423d49d78806 0xdfc312842d13b3 0x27761c982ce93b7 0x22fc1d649df872a)) (q (w 0x137245fc3610726 0x168430b823d095e 0x156a4f0c0c1019a 0x22fc4f089e39302) (w 0xdfc3178623097a 0x104c4eb89db0826 0xd944c382db0c3e 0x17943178623097a))))) (q (q (q (q (w 0x22fe12182ac86cb 0xd9631783650ef9 0x1f0c1df893710c1 0x16040ee861b12be) (w 0xebc19583350902 0x21823e1c2db0826 0x276e209891d06da 0x1bf61b3830f0df9)) (q (w 0xebc3e1891113b5 0x107c43047c385b6 0x1f0c46e48618596 0x237625e86228f87) (w 0x1bfa3e1c62f0f86 0x18943e1862d0666 0x5dc270436586ca 0x104c488c47d0f87))) (q (q (w 0x237416d8987088a 0x104c4ec49878c5e 0x276e1bf844513b3 0x276c31688dd12ed) (w 0x237616d862f130e 0x1df24c3c24309c1 0xd94312862f11ba 0x117c4c7862e86cb)) (q (w 0x25e21b2c3650c56 0x22c23bec40d09aa 0x104431148b185ee 0x168430b840905a2) (w 0x1384122823b02e2 0x185a46ec2db0836 0x91411d85a10822 0x109445882ce92f3)))) (q (q (q (w 0x18ac30f898909c2 0xf8c31182d312f2 0xb6c31288dd0c52 0x2ac0fb48dd8c66) (w 0x141c4c7c26304ce 0x138c27488dc93c3 0x26d246ec3650c5e 0x26d616d837f13b6)) (q (w 0x16841ca88b113b9 0x18a41f182d3122e 0xb6c30f8623136a 0x18cc31588dd06fe) (w 0xd9428a84e309d2 0xd9631786250bca 0x138246ec1eb043d 0x276e20d89b58476))) (q (q (w 0x244622284211221 0x1eae23184590f55 0x275a4eec02b1105 0x26b24f2c61f07be) (w 0x126a250c4190942 0xf7c49749ad86aa 0x131426086170c52 0x279e1b282db0c46)) (q (w 0x27a630f803b1245 0x11024f5c27312bd 0x58c10c49ed85ce 0x25ba4f8c48f13df) (w 0x1dc4316887f0666 0x187c20682ed0826 0xdfc1e8862492df 0x1374479849893e7))))))) (q (q (q (q (q (q (w 0x2562479c2db06ca 0xbfc1d6495981a2 0x189419989d493eb 0x23cc26b89f093ef) (w 0x104c4eb84c50c2e 0x130431489f70c5a 0x187c16d83650c46 0x123449948f38c66)) (q (w 0x275c4f688f306c2 0x18a44fb862d0826 0x188c26284c10c2e 0x279c16d83650c3e) (w 0x18b4199877c91e7 0x8ec26e477d8826 0x130430b86290efa 0x23cc2528623098a))) (q (q (w 0x189416d89f3075e 0x992479c3650a32 0x276c314493383da 0x188c26284c10c2e) (w 0x253a479c8f305b6 0x27b631589e789ca 0xd2417b89a911fd 0x227627d803b113a)) (q (w 0x1eac44e896d0c55 0xdfc47982db05da 0x17923d5c62306ca 0x13ec1ca85a1122e) (w 0xdfc479897d06fe 0x1eac4f2862905a6 0x27b4311836505b6 0x146a27dc8f30c66)))) (q (q (q (w 0xb4c4bc47ab91e6 0xbb426e89e50c52 0x1294312862313d2 0x22761b284fb05b6) (w 0x160447fc1db0901 0xcac19983350c5a 0xdfc312896f079e 0x117c16d836509f6)) (q (w 0x186a4b7c89d0c56 0x13741108241053a 0xebc288826b0efa 0x117c252862512de) (w 0xd9427d889d0c56 0x25f424a477d85b6 0x1df431483e105a6 0x13ec252889d0c46))) (q (q (w 0xb6c1b2861f06fe 0xb4c4d543e191e6 0x24ac31544fb85a2 0x1df6231845f0c52) (w 0xb042aa83830a65 0x189c21384fb0646 0xb02191c4850c3a 0x121427d8323079a)) (q (w 0xf843be87aa8583 0x154a191c2db06ca 0x24941c18381065e 0xccc250862905a6) (w 0x18cc30e862708d2 0x18ac311840d0efa 0xcbc27b8470865f 0x1034210862d0666))))) (q (q (q (q (w 0xcbe31984e50efa 0x12021e6c9c70c49 0x9142d044a182ee 0x128419583cf070e) (w 0x188c1e6862d09c2 0x18941f08323065e 0xb021e6c2db06ca 0x188c1da83b10efa)) (q (w 0x18cc272862b079a 0x23cc1f08323065e 0xb061b282db0c4a 0xf84191c4a510c9) (w 0xb0616d82c106ca 0x1dc4167844b10fd 0x130c28d42db86a2 0xd9622382ce865f))) (q (q (w 0xb3a1e6c4ab059d 0x22ea1f0c7711326 0x3ec4aa44a189d2 0x21f41cb44fb8266) (w 0x1de2299c445111a 0x71c2934553893e 0x168614482628aab 0x1252313c1111189)) (q (w 0x21f4167462986a2 0xe5a315c445111a 0x227a3bcc2c9059a 0x7c4134477d882e) (w 0x21f6168837a8f57 0x2276166844b1339 0x106c479c24509c1 0x25be166844e92ab)))) (q (q (q (w 0x18824bcc7290a35 0x141c15342c18582 0x25f60ec824109ba 0x264e28686fd09b5) (w 0x2676167831508f5 0x11ea4d5c24109c1 0x2796225850d09aa 0x25f6210897d113d)) (q (w 0x13744f4c369095d 0x27c61eb83f693db 0x2382186c30d00bd 0x1dd426749f387be) (w 0xa4054800e93ef 0x27ee0c9826693f3 0x27f6323845f0c79 0x6a24ffc18d04cd))) (q (q (w 0x1cbc28d4a01830a 0x2816117864c9407 0x10ea503c18f04d1 0x6140d94a0987be) (w 0x283622a88589417 0xa7a507c38707a9 0x139c31a4a118392 0x140e27285029427)) (q (w 0x4ca50ac80f0365 0x70c14f4a1780e6 0x3fc08085229433 0x1e9e19e87a69437) (w 0x260a50ec1bb0299 0x235c31e4a1f8976 0x288e08682669443 0x28960ea88d70b05)))))) (q (q (q (q (q (w 0x289e1d680f7114d 0x1252514c4630c79 0x1912515c36906c2 0x1dc0da4a299452) (w 0x119c3d48616945b 0x116432484630c8a 0x28c60ea81b2945f 0x2522519c18f04cd)) (q (w 0xf7c5154a358382 0x28be517863c946f 0x6d251cc19b036d 0x28942404a3b83aa) (w 0x185c22c864906fe 0x275251ec63d08ce 0x28f651e8a3f8656 0x220a520c15f0809))) (q (q (w 0xffc0da8a43804e 0x28bc1bf8a3d144a 0x116432484630c8a 0x190431e84670c2e) (w 0x28960eb890087ff 0x4a2517c1f104c9 0xb3a51ec28b020a 0xf7c51b89d705da)) (q (w 0x1da439c89ac948b 0x57c0d84a478c76 0x99c05582629493 0x196c0f686c89497) (w 0x10a2526c4e709c6 0x53c0d544298312 0x205640a840a949f 0xd0a528c40d08ed)))) (q (q (q (w 0x29c0074a538612 0x295e0f9849a94ab 0x252252cc18d0635 0x5a410e4a5b8392) (w 0x9ac13987fa94bb 0x297e0a7820e8ff7 0x1022530c1950875 0xf142e74a6385da)) (q (w 0x299e19d858c94cb 0x1742534c76b0541 0x7142c24a6b878a 0x11ce206847294db) (w 0x70c49f4a6f89c2 0xadc1f3880094e3 0xf9e047858a856f 0x94a284c509095d))) (q (q (w 0x9c20548018312 0x70c0d44a73804a 0x29de3f182ce94eb 0x101253cc8890ba1) (w 0x30c4054a7b8826 0xd963f183649017 0x22ca53ec3d90915 0x107c23d48b3894a)) (q (w 0x96c1cd851094ff 0x2bc0f983a70876 0x2a062528497092a 0x2a0e21b830b0875) (w 0x29d433888b50cd9 0x192440f86d8950b 0x207e0478063150a 0x1a416983350f5d))))) (q (q (q (q (w 0x1aec36385950db2 0x1cc2be4a878d56 0x1942c54a8980d2 0x2a14544ca890be2) (w 0x1ec01780b9150e 0xc5c01d82d7103e 0xb3c2068435087a 0x5d424a82bd1456)) (q (w 0x1c04176817b0302 0xb5e19b84768077 0x96c15382f70075 0x6140c7819311f6) (w 0xaf451582cf09b2 0x2bc17681f302f6 0x4d201dc497092a 0xab414a481f80e6))) (q (q (w 0x13141bc48fb824e 0xec5414a85819a 0x125415e82ed059e 0x9141cc403b9456) (w 0xe9c4d84a878592 0x13745158a81150e 0x173a01dc4950076 0x2a1e32b85f101fa)) (q (w 0x176a45ac4591169 0x2a2e33185fb01fa 0x173a546c3eb0be9 0x275a547c6b111a6) (w 0x2a4624a82bd0836 0xe9c21a83110681 0x2a4401d82e7092a 0x2a460bb84dc8077)))) (q (q (q (w 0x22ac16784250fc6 0x125415e8a2b0076 0x17c449c85f48077 0x24e62f985fb0bee) (w 0x10da01dc03b10c9 0x17aa549ca8308a6 0x10ea54ac66d00e6 0x128c29d49039206)) (q (w 0x6c4026897a8a77 0x99c525897b8366 0x143c1b684ac952f 0x34410f4a998a26) (w 0x221c2584a9b82ce 0x43c4bd4a9d892e 0x2a8619a83d2953f 0x102a551c2e305b1))) (q (q (w 0xb4c3374aa587be 0xf7c2024aa78ce6 0x5dc0b881b09553 0x2ab619a87369557) (w 0x2abe0bb8171035d 0x2ac619a833b0d55 0x26f2559c337064d 0x111423e4ab5866a)) (q (w 0x2ae60fb8264956f 0x143a2acc5590d59 0x1a41934abb894a 0x2afe169863c957b) (w 0x22c049831300c1 0x2b0e18a844e9583 0x2aaa562c18f0875 0x9041564ac7831e))))))))) (q (q (q (q (q (q (q (q (w 0x28bc05684989593 0x143c56185109597 0x29cc0b581b4959b 0x2b460ae8a2c959f) (w 0x6ba569c29504cd 0x2b560e6815d00ee 0xc4417484790681 0x8c01481b488f3)) (q (w 0x87410c8a5515af 0x2b6e3b8851295b3 0x1e2a56ec17509b9 0x2b7e56e84af06d2) (w 0xd1a570c45b08ed 0xd0a1a2c3450592 0x8f42f34347859a 0x2b8e2f98781098a))) (q (q (w 0x2b960da804f0335 0x2b9e0bb81711556 0x218e23281c310c5 0x288a574c48f07c5) (w 0xa241534a238516 0x2bb60b7848095d7 0x4fa577c41308f9 0x107c3b84af1878a)) (q (w 0x138428289d295e7 0x17d24e9c42110ca 0x274e4e9837f11b2 0x167a57ac24115d5) (w 0xa742f54af78822 0x1444110824104d6 0x2bee2108af989ba 0xfcc0a784050bed)))) (q (q (q (w 0x30c28d820d06f6 0x13a42f9859f044e 0x112c2fc83e513be 0x17f41bf85ef088a) (w 0x6e423e4afd8bce 0x2bf4289826b053e 0x6e438e848295fb 0x2bfe289826b053e)) (q (w 0x122a53bc5ef14ed 0x17dc0f08b018fa2 0x29dc0b784050432 0x112c2fc83e509d2) (w 0x17f421085ef088a 0x135c24e837f15fe 0x2bec25284ab15fa 0x17ca53bc42113a6))) (q (q (w 0x7645754afd897a 0x2bf453b85eb15ff 0x2bec25284d70bfa 0x146a53bc5f513a6) (w 0x13a425f84050f6e 0x8ec2fe83e50bce 0x13842fc84a502e2 0x108453b891110ca)) (q (w 0x79c5804a778bde 0x8ec20285e70bee 0x244427083e502e2 0x13ac24e84210bde) (w 0x29dc2f484a50bfa 0x138411d85e695f7 0x12942fe8afb097e 0x10a257dc8650842))))) (q (q (q (q (w 0x17dc2f2845d0fa2 0x2bb4202843d039e 0x12941f2847b0902 0x1d042fc84ed15f2) (w 0x17d23e8c5e90bde 0x1f44195837f07aa 0x2bb612084dc8fa3 0x108457d8a770fa1)) (q (w 0xcfc16747d193a6 0x130420985f693a7 0x1c2253bc5f30f02 0x101257cc2ed05c2) (w 0x5ec0da4afb8836 0x57c5514afd880a 0x1402a83df032a 0x7cc0bf821c9603))) (q (q (w 0xb54016802b1262 0xf7c2f78b010ac2 0x3c457b402d80aa 0xd4424a83710bea) (w 0x17bc17b82cf148a 0x5fc2f982d107be 0xb54010802b1262 0xb40f687390bce)) (q (w 0xb602a83df0bde 0x246416a83550ac1 0x154016849b110e 0x1582016c3df0bde) (w 0x2bde1aa888785fa 0x11142fd89030be9 0xb2c16a8af71236 0xb421b85f105a2)))) (q (q (q (w 0x1416c490387be 0x2bdc0b2856095ef 0xbf41a884950952 0x2a0c48182cf086e) (w 0xb61ef85ef005a 0x238a0b2c1b50329 0x15f2471c2cd06a2 0x1e140bd808f1212)) (q (w 0x22ac18b83110bf6 0x29cc01088e3059e 0x17bc49882d9081a 0xb44d4843d0be2) (w 0x6e4047402187be 0x119c0d681a71512 0x20840c880490bca 0xb421d81850be2))) (q (q (w 0xb8c0a782e505be 0xeb2172c3df0042 0x126c48d80ab0a0a 0xb942b08355092a) (w 0x26a401082cb05aa 0x24a2010c3df005a 0xb601083df05c2 0x17bc016841b1261)) (q (w 0x110a010c02107be 0x1054167402d89ce 0x844f942e5888e 0x17a427386008043) (w 0xe1427085fe91c7 0x1f94312490386fe 0x199c1c485a48fcb 0x27ce11b84e09213)))))) (q (q (q (q (q (w 0x2bde1c283890b61 0x2bdc2dd83870d95 0x1acc1c785ae95ef 0x72c11982ac9603) (w 0x124405781f89607 0x2c1e16983f8960b 0x1afa584c43d09fd 0x1a8257bcaf71602)) (q (w 0x17ca580c5ad070e 0xe1c2da4b0b870e 0xe1c3644b0d8d8a 0x13c0d84b0f8b72) (w 0x86405381f89623 0x64439e4b13843a 0x2c4658881b48e7b 0x17f258ac31700bd))) (q (q (w 0x2c662fb8b178042 0x1fcc26e836906c9 0x5d40da436589c2 0x10843f94b1b82f6) (w 0xdfc2708af6963b 0x2c860af8544963f 0x994133818d14a9 0xf3c27b851a9647)) (q (w 0x7ca1e7c33308ea 0x13de0518945050e 0x17121e7c45b079d 0x12cc4c14b2581fa) (w 0x2ca6398851a964f 0x3f412a4b2b89ce 0x146a597c279165b 0x118439a4b3188c2)))) (q (q (q (w 0xb2416683988e6b 0xf9615f83e49667 0x14224fcc2bd13f1 0x12c186450986da) (w 0xc3609e8a248097 0xada49ac4a91269 0x116416b414b8296 0xb5e2768428856f)) (q (w 0xb6a214c387122d 0x131448342db857a 0x21a622a8868920f 0x1f240ac4b91029) (w 0x2b2a03dc07b0006 0x118416b407d83e2 0x29660048a5885af 0x12824b8c4b712e1))) (q (q (w 0x12f44bf44a18976 0xb4c19a8abc9597 0x2cd614484b0957b 0x1fa259bc1671399) (w 0x231c16c4b398442 0xd0a463c70907be 0x640aa4b3b8622 0x1ac419a859a8033)) (q (w 0x15ec19a85ce82ab 0x2cfe57281b0967b 0x2d06031814f0369 0x1b7a5a1c40d07ed) (w 0x8725a2c6b105a6 0x2e41bd4b478046 0x25ee029897a9693 0x6525a5c40f160d))))) (q (q (q (q (w 0x2d3e21a8b4d80aa 0x2d344d44b51886e 0xcdc35149a98f3e 0x2a8c2054b4d8b1e) (w 0x2d4e17e84389547 0x2d5635e849f0d81 0x14425abc86d0a21 0x134424e8b59878a)) (q (w 0x2d760ad8ad896b7 0x14425afc15b1621 0xc5c0304b618ee2 0xd4e1a983ac96c7) (w 0x9925b2c00d0eb5 0x11144b24b67814a 0x2dae217847c96d3 0x26dc54e81630a89))) (q (q (w 0xee42fa4b6d83da 0x2dc61c285f496df 0x26da239c47309b9 0xcdc3564b7382de) (w 0x56c0d84b758b2e 0x14b6296854296ef 0x9042a1c1cb054d 0x2dee0c78a9696f3)) (q (w 0xafc15d82c51361 0x3ec07c85229363 0x2dfe1dc89c696fb 0xf8a05ec0bd0a45) (w 0x4441344b8182c6 0x1f8438d85609707 0x2e1e4e385f0970b 0x6da5c4c1cf16ed)))) (q (q (q (w 0x7b41314b8b80ee 0x26dc014821a971b 0x2bdc1e84b8f83da 0x2a644b784ac9723) (w 0x2c2b0496f959a 0x3440784b93800e 0x2e5e0eb813e972b 0x2d1a5ccc425059d)) (q (w 0xb9c2704b47804a 0x22142be42e985d2 0x2e760f684ae9737 0x6ba5cfc167036d) (w 0x234c2df4ba182f6 0x2e9643381b09747 0x86c5d3c0a504d1 0x208438b4ba983d6))) (q (q (w 0x2eb60e2857c9757 0x8623f3c3890fcd 0x58c10e4baf82d2 0x2ece0b18aa29763) (w 0x27cc10e80df01a5 0x2724154817b02de 0x2ede23385f0976b 0x72c5244bb98bca)) (q (w 0x2ef641080789777 0x2725dfc2d30be1 0xee447b409d85a6 0xa1c2df82890c02) (w 0xe141e848f78bea 0x10842ff85f31783 0x18041dc88f70902 0x76414385bf0512))))))) (q (q (q (q (q (q (w 0xee45c348f78bea 0x16fc14486010bea 0x23de47b85fb050e 0x13942fe80210bf1) (w 0x27a42704b8789c6 0x90420d8bc389ba 0x2eee0c78bba978b 0x8725e3c4e30915)) (q (w 0x2f2e11c8bc982b6 0x7645e6c15d0361 0x12042258342979f 0x54c31e4bd188fa) (w 0x118436b4bd38d4e 0x34409f4bd588ca 0x141c44f4bd7843a 0x2f66485842109ba))) (q (q (w 0x1fb25edc4a509b9 0xcf416747ed89d6 0x18fc25f883697bb 0x19825efc6bd0b5e) (w 0x16ba5f0c4eb09d2 0x82a5f1c0cd017e 0x6ca5f2c1e7097e 0x2f9e00180250336)) (q (w 0x16942f480c10cb1 0x168c060863e97d3 0x54c36e4be397c6 0x22b430c4beb8c9a) (w 0xb4c03983288c33 0x3341064bed88ca 0x245607e891497df 0xfda5f8c185034d)))) (q (q (q (w 0xa725f9c56707ba 0x58410e4bf5844e 0x114e18b845297ef 0x6aa5fcc41b1355) (w 0x146a5fdc46700e6 0x22b43514bfd88ca 0x3006066881e97ff 0x19409a4c038d46)) (q (w 0x17d406686b2980b 0x1b045ac85d0980f 0x12fc26286bc9813 0x214c37b86769817) (w 0x119c23086a88def 0x303621f82d690a7 0x24604881790119 0xafc15e82c71235))) (q (q (w 0x303e0f684989237 0x30461698463064d 0xa6a19bc33710b1 0x6d242cc26d045a) (w 0x1942f94c1382ba 0x305e3f485d0982b 0xa0260cc3b10a95 0x9b414e428184fa)) (q (w 0x15542b74c1b845a 0x133c1c581ff07da 0x1efa1f6c29d09a6 0x15422b7c6bd0fba) (w 0x233260ec3b50762 0xed460c438d871a 0x23362428b12876b 0x1d0a60cc4550a35))))) (q (q (q (q (w 0x2cc1ab4c1f82f6 0x308e088874c9843 0x69c0d4801302b1 0x20a400b81568027) (w 0x89429341579072 0x8962728c1882b3 0xb3a414c1050e99 0x14c40094c2585c6)) (q (w 0x2d543fc40138a42 0x1fe636084e70d7a 0x1e22613c3330d41 0xf7c35b47898326) (w 0x30ae2618c0b1853 0x1ca425983df0d79 0x641fb4c2d8d7e 0x1484298840f11fa))) (q (q (w 0x6440d94019845a 0x6420783ec8a63 0x23b200cc1c3038e 0x1d43e943ed88aa) (w 0x11de61384768fa7 0x307247eca731545 0x103445a4c2f8a46 0x30ce1dc85d09863)) (q (w 0xa7261ac96d0d71 0x145428044c98992 0xee428144c98992 0x30de080851c8a07) (w 0x137261cc1b91291 0x202435e4c3b8826 0x309e61383d49013 0x30f633782731019)))) (q (q (q (w 0xf7c57dc15f15f5 0x139c3e6851a987f 0x30fc35b84c31883 0x202435c863f187a) (w 0x19bc13984e70c7e 0x2fd42d74c43830a 0x3f42e84c458c7e 0x1aec3d287f2988f)) (q (w 0x312635d81cf07de 0x109c2788c3d07da 0x1fc2625c4270a8a 0x13c46248c4d8a32) (w 0x312c3988427030a 0x139c24b83d70a8a 0x312e32c8c43084e 0x313e27388bb0d6d))) (q (q (w 0x30f46278c191891 0x313e21384e709e2 0x310a3f8c7f10d75 0x3122627c659189e) (w 0x1cc426186b7130a 0x18fc625849d189e 0x19bc13984e709e2 0x202432c8c43084e)) (q (w 0x9cc273863f030a 0x10e2404c6590cde 0x277c223898585ee 0x10f4403803a9887) (w 0x30f4620879f07be 0x1ae4337827309ce 0x10dc24e8b088f3f 0x1e7c3988c2b0076)))))) (q (q (q (q (q (w 0x19bc13984e70c7e 0x286c2b3479f8d72 0x9543fc801707b6 0x183434185cd1072) (w 0x302c13984e709e2 0x1afc3b586bd03ce 0x55a1edc63f0cde 0x31402184a30a72)) (q (w 0x20e41298255002e 0x183434181e70412 0x302c35e827309ce 0x13820abc7cd07de) (w 0x14e634284131886 0x1aec3fcc4590d41 0x89c2d785391437 0xfbc1ed81570442))) (q (q (w 0x18fc35c866f0f9a 0x302c2f988ed02af 0xf6e0cf879f0c7e 0x23b229cc45f0d41) (w 0x14e431f86b70986 0x2c260e784808f3f 0x1c542ad4c3d8826 0x129c4eb848d187a)) (q (w 0x257c61d84e1075e 0x1a822adc6850826 0x201c26e840d116a 0x8142ad86bb087e) (w 0x9cc27386b311da 0x1e7c478876b0442 0x17cc337863f0a72 0x302c476455b87b6)))) (q (q (q (w 0x156c29c879f8c7e 0xf6e32c880907b6 0x282a2adc22911e1 0x95e099825700c6) (w 0x16ba403c0630369 0x4e448048098e7e 0x4ec0b882ac9417 0x18c03381b50b1a)) (q (w 0x2b965728a489883 0x282c2d78c410e7d 0x18fc07e85d10396 0x1632621c3db0cb2) (w 0x310c12b81d1114e 0xf6c2f984e70d42 0x310409942578cb2 0xf6c3508c430396))) (q (q (w 0x95c32c82790ba2 0x74c50d42578be6 0x282c59685d087b7 0x31042e84b2d89ce) (w 0x2f8c35088a90e7e 0x18fc0f38b2d0b5e 0x2cb635e865907b6 0xa9c505822117bd)) (q (w 0x196431f86bd03ce 0x9ac13c85d107b6 0x282a13cc659165a 0x9e43cf43db8396) (w 0x134213cc6590be6 0x116435d4b2d95ee 0x196461c866e97bf 0x2b3c0af8aa29883))))) (q (q (q (q (w 0x1f3422f86b907be 0x53c2e64c438d42 0x31066208c429893 0x310429c893b02ad) (w 0x95c0f084e7033e 0x17cc32c866f04e6 0x24ee064851c82af 0xb7c26d848f0805)) (q (w 0x104c188834313be 0x1aea620c8a315de 0x130c35b8c411422 0x9cc34288ed0e62) (w 0x3112620c63f0b1a 0x30e432c4c4384e6 0x277c4ab82ce9897 0x255e451833d067e))) (q (q (w 0x3fc08080710a39 0x8142908131026a 0x25240e3829d0446 0x1adc35089570d76) (w 0x310447687310986 0x1a1430686b50d06 0x95c2f982730c7e 0x19bc0ab86591896)) (q (w 0x1e7c33786591886 0x2cba0abc65902ae 0x30fc35c420589ce 0x8ac22f86bf0f3f) (w 0x18fc10586a10f9a 0x17441ed8be30b5e 0x2cbe2f98519040a 0x310635080670e7d)))) (q (q (q (w 0x4ec15682411651 0x31042c64c4383a2 0x139c31f8b2f1886 0x8142e883db0b5e) (w 0x55c32c825703c2 0x55e0ab82790be6 0x115c35c8aa90d6d 0x5ec0b786bb08aa)) (q (w 0x108435d4205839e 0x1dac0e48bdb04af 0x19bc14e829f0442 0x2cbe20b8ab684f3) (w 0x310609b82790b19 0x1114621c5390d71 0x144c4d283c69897 0x11740af86b6989f))) (q (q (w 0x313c22286b9167e 0x9ac1028a1b0d0a 0x8160ab86c11882 0x277a50dc1b91089) (w 0x137c55d8511062a 0xa84110876b094a 0x1a140dc8a1b1883 0x286e33781570d82)) (q (w 0x55c360826b04f1 0x313e4b586b884f3 0x144c25284450e62 0x55c36086590a22) (w 0x9e40ab86c1078a 0x81609b858d040a 0x81435d81c91881 0x1a1409b858d04f2)))))))) (q (q (q (q (q (q (q (w 0x8160ab86c10cde 0x55c360887f1019 0x112459f42798cde 0x21945ed89df02ea) (w 0x9e4283880d048a 0x55c360826b0d0a 0x1b041e2866f1436 0x2c406a427982ae)) (q (w 0xdc5f380f301ea 0xb3c59f8ae70fc6 0x144c254844b088a 0x1a140ab86c10a22) (w 0xde0ab86c1078a 0x1adc0af83df05c5 0x1a1422482cf10b6 0x4ac3b180f29883))) (q (q (w 0xc5c3bc8be702e6 0x31042278ae7167e 0x129435f87310952 0x144435d8513093a) (w 0x12943b581570d82 0x1de60ab86c10a22 0x1de21c5c38b0aa1 0x286c13c8037078a)) (q (w 0xde0ab86c1040a 0xf42102c4a51019 0x26943b84279939e 0x19bc10285108ef3) (w 0x273c1cd8498939f 0x81433785d104e2 0x81633785d104e2 0xdc1028037051d)))) (q (q (q (w 0xde0ab86c10cb2 0x1afa102c8130cdd 0x18fc24e84a50fee 0x2d644e7c6b30b5e) (w 0x89c0ab86c1040a 0x81631f866f0b5e 0x4c450dc24d0a35 0x81601b820496b3)) (q (w 0x16bc10289150ba1 0x17cc31f8659006e 0x2adc22e86b8806f 0x5d435b84570d76) (w 0x11242a2420582be 0x115c61486b897cf 0xa7c3374c2988aa 0x5ec2024c418372))) (q (q (w 0x53c1f886b718a3 0xfc09943f187ae 0x3240a5810104b2 0x122c1f8820f018a) (w 0x1af40f384eb1816 0x1b0431f8511093a 0x19bc136826f04d6 0x1af42758c0b0a36)) (q (w 0x302c28d403f8c7e 0xfc635e84eb0297 0xfe620803f0be5 0x94c0c282050361) (w 0x1af40f384eb0d82 0x117435b42058c7e 0x55c102865898a7 0xa8423684ce840b))))) (q (q (q (q (w 0x11b633786bf0ed6 0x11b462ac9df12a9 0x115c35c86b70892 0x1a1462586bb08aa) (w 0x18fc60581570d82 0x1b042888513093a 0x11b6102826b02ae 0xfc632c83f10c7d)) (q (w 0x312e21089df09c1 0xfc262bc2450896 0x55c32c803f08da 0x1a1462b403f806e) (w 0x956275825488db 0x125262cc80d0cdd 0x11b405786bb1852 0x3164252887f03e6))) (q (q (w 0x31040ab86c1040a 0x106c5f34205807e 0x2bc5ed89df092a 0x21fc0f9824510ca) (w 0x1a141f88c59094a 0x55c01f82050d82 0x4b409b8b14840b 0x2405580a30252)) (q (w 0x144c2478b0514ae 0x9c42e881f50a22 0x196401f820504d6 0xfe33781570d82) (w 0x7840f380370d79 0x20e201bc63f0cb2 0x1442102c6bd1816 0x311413586c1139e)))) (q (q (q (w 0x8140ab803f0cde 0xfc2d78be3044e 0x17cc337863f0cb2 0xdfc1e886b2807f) (w 0x8161d784a509be 0x1dac10282550d79 0x3f4337829d0442 0x8162f983c50ba2)) (q (w 0x19bc102827114d5 0x1b0432c8037007e 0x2c4094403782ae 0x81627686b8807f) (w 0x11d212ac4a50a21 0x2adc57343f188b2 0x20f4596446d82fe 0xa341ed82a70442))) (q (q (w 0x1afc39881570d82 0x299c1e9483d806e 0x216e24e885a939f 0x2e423bcc6850ef1) (w 0x1af2533c6b3075e 0x229c3504b0589d6 0x8fc156813d0b1a 0x16ba58ac65901fa)) (q (w 0x20f42e88b15122a 0x196401b81cb0c7e 0x4f44e7483d8be6 0x1de411f86bb055a) (w 0xa9a3bcc3af0a16 0x72c5338779047e 0x55c3608037107a 0x2b740d847798d66)))))) (q (q (q (q (q (w 0x2a0443f84a5085e 0x13b427586b90d7a 0x24563fc851a907b 0x1adc533c41b17b5) (w 0x20f448a84c31816 0x25f435d863f0482 0x55c36087790396 0x273a41ec0370cb2)) (q (w 0x25f435d83af03a2 0xbb43b849cf8d66 0x1fb435e878717b6 0xa342e8824101fa) (w 0x17cc31f868504d6 0x1b0401b8779107a 0x17423f6c65902ae 0x90c5f183c51152))) (q (q (w 0x19644e787ed054e 0x20f42f980370ef2 0x1a8201bc1570d82 0x81c129415788ce) (w 0x1b023bcc1a704a7 0x9cc40d47ed9872 0x1e941b28aee907b 0x273e35b86850d76)) (q (w 0x188a58ac3d705ad 0x70c35d4b2d82ae 0x2f9e20c84e09723 0x11fc3f18315059d) (w 0x310601b8b2c9873 0x310432c8b2b0d81 0x1b0447686589657 0x139c12981ac988b)))) (q (q (q (w 0x1cc35042538d82 0xdc311825318b7 0x94e31f8c450cb2 0x148412c80ff186d) (w 0x1a0c0d68151040e 0x139c311860d0d6a 0x316c13a82770c7e 0xdc3118c4504a6)) (q (w 0x24a2103c6590d82 0x129c54182cf15f2 0x130c61586b70076 0x6140c486b9188a) (w 0x18fc32c8685040e 0x2cac0a580370c46 0x1b04273863f1882 0x1ae2103c5f30cb2))) (q (q (w 0x31449d4253941a 0x9d61eb8bc684b3 0x9de31f8465065d 0x111455b841f1245) (w 0x1a140dc81c30d76 0x277c22489229277 0x1e1c2d78b2b872a 0x24ec14d8221044e)) (q (w 0x13b427586b90d7a 0x19643428c5904ee 0x81c01b86230c7e 0x310428d493b8cde) (w 0xb3c2548628978f 0xb3a314c14f05c6 0x2bbc3f183610896 0x6e40e186bb123a))))) (q (q (q (q (w 0x30ac35c81890ef2 0x1a140f0879d0932 0x30ac5404779894a 0x200435c4c2b8c7e) (w 0x18fc28d87791856 0x188c1038c410d6e 0x146a3bcc659006e 0x30ae605880182ae)) (q (w 0xdc311863f0ef2 0x30de1ef8a808ef3 0x13b427586b90d7a 0x24ec35b8c590ef2) (w 0x1de633782070cb2 0xb8a49dc731178d 0x218c35b83df1892 0x111422486bb059e))) (q (q (w 0x144428984a9087a 0x92435c86bd078a 0x1afc49d84ed09d6 0xdc311863f0d0a) (w 0x9c42e8826b040e 0x92633786590ef2 0x30ac5e3c3c504a9 0x30ae13885d104d6)) (q (w 0x13ac60484a50d79 0x9ac13882491856 0x18fc32c866f0ef2 0x81c27880370c46) (w 0x1de649a8bdc8493 0x111423f8bdd934a 0x6f435d858d1813 0x6f60dc8685037e)))) (q (q (q (w 0x2ada0dfc06b0be5 0x103c35d8c2b83b2 0x1bc2f94c41881a 0x69c0df81bd03c6) (w 0x183435a8683035a 0x1ae435e824f02a6 0x81c28b84ed09d6 0x18fc32c80370c46)) (q (w 0x54c3988208837f 0x6fc01b86230c7e 0x5645f941bf9276 0x1ad40d381bd02b3) (w 0x54c35e86b90c1a 0x6f40c38158837b 0x1ad40a98c41037e 0xdc311863f0c1a))) (q (q (w 0x1cc435f8249040e 0x13ac27686b90a2e 0x188a0acc6591276 0x2284350418798b6) (w 0x282441282f30d76 0x145c35981ad030a 0x1af427686b907be 0x61c103862309d6)) (q (w 0x19640ac86b70be6 0x22c431480371276 0x1af40ac86b707be 0x24ec27684eb0d72) (w 0x56610386590d0a 0x1aec22d832f0c7d 0x106c57641bd92fa 0x6f425286b7037f))))))) (q (q (q (q (q (q (w 0xdc31182070492 0x116c31f814b02b2 0x25f435d80370c46 0x52e124820702b2) (w 0x6f6037806b0945 0x54c1208b4317b5 0x2a0461b83d70d6e 0x13b427586b90d7a)) (q (w 0x1aec22d814b0a2a 0x18fc32c815912fa 0x92410380370c46 0x52e05781f2806f) (w 0x56655d8ac304a9 0x30920f1c44508fd 0x17ca103c3df0952 0xd9c61c424997c6))) (q (q (w 0x12541aa81f2849f 0x1b044788658865f 0x22861ef8aa28c53 0x5a452e86b901a2) (w 0xdc35087cd08be 0x1326264851a91e3 0xeb402a80510f69 0x2954551810b0926)) (q (w 0x5a452e8baf01a2 0xee42e888ed0e52 0x1a1447884c9075e 0x88432c827309ce) (w 0xdc35f822f0b5e 0x2e45d844c98d66 0x23b439488f1826a 0x188c59686a100e6)))) (q (q (q (w 0x196436085f30992 0x132601b86290442 0x2a8a49dc4b311d9 0x2ebc06881e104ea) (w 0xdc3e6816914ba 0x2cb435f86bd0966 0x1af435f86591276 0x8bc2d784c916aa)) (q (w 0x1b0435f86290442 0x1ae41ef874284eb 0x1164231845f0f4a 0x9d459686a10f9a) (w 0x1e2c56c44c9806e 0x1cf6342873d0476 0x13823a1c4210901 0xcac4ea87a58842))) (q (q (w 0x6e431482210e86 0x196435986c11292 0x157c1c8493b84ea 0x10f439e43918a5e) (w 0xdfc270840d08e2 0x18a4110803707aa 0x9d426489490372 0x1aec19986590d82)) (q (w 0x14be35086b31276 0x11c420689d509c1 0xccc29786b9087e 0x18a4110893b0d76) (w 0x132413a86c10d42 0x1fb432c44718d66 0x14be1398a188993 0x274a2afc9d509bd))))) (q (q (q (q (w 0x286435d4629867a 0x196441e86c08e7b 0xb3c253855e8fdb 0xa7c0e0858d067a) (w 0x1d0c19587ed05d2 0x9d423886230d0a 0x196435986c104e6 0x11c4311873d0992)) (q (w 0x11c632c86c104e6 0x6a403481db0b19 0x2524360455f8372 0x2c4456c473d8cb2) (w 0x1adc504c16913a7 0x196434287f9143e 0x2b5c3a64ac3806e 0x1cf40dc8ac295b3))) (q (q (w 0x188c23886bd0fda 0x19ba39ec93b0d76 0x119450f44c98992 0x196426487ed139e) (w 0x1cf423886bd04ea 0x1b041398a190cde 0x9d6337873d0cb2 0x11b2238c7dd1661)) (q (w 0x56c4e9446d839e 0x1a1439ec1cf0993 0x1fb635d803708da 0x9d249dc9a515b5) (w 0x8ec01b47ed8fda 0x2cb645583e09587 0x146a598c9990435 0x73c35d4b438fba)))) (q (q (q (w 0x12543f182da96ab 0x1af2612c4a50f0e 0x2bdc6134c418966 0x309e01b86b30472) (w 0x25e2622c0cf0e99 0x1154624c65909da 0x188c61387ec98bb 0x11de2078476984f)) (q (w 0xf742b38c1b0aa9 0x11dc4bc84eb0032 0x183435a86b70e52 0x1afc01b82010cb2) (w 0x260c35e4019884e 0x282460f83df185a 0x196434287f90032 0x13c401b86230d66))) (q (q (w 0xa8426588848033 0x6e462781cd0b1a 0x1afc32c86851412 0x317401b86b908aa) (w 0x19bc61380190d72 0x188c3f682750d66 0x11de40b81b08033 0x2452265c17b17b5)) (q (w 0x132c35e87dd09d6 0xf1a2aac6b70cb2 0x1e1c5ed825505da 0x1fe60ad81b48acf) (w 0x1fe4342882116b9 0x129456e89d296bb 0x15545ae83e31837 0x155656180370d0a)))))) (q (q (q (q (q (w 0x15540b48c3f1625 0x1af22aac0371586 0x19642658a1f943e 0x1ada5aec6b708aa) (w 0x1a145ae8c1b1686 0x115432c84ed006e 0xdfc442858c96bb 0x28245898787039a)) (q (w 0x1ae45618b5d02d2 0x188c3f680190aaa 0x9d435980370d0a 0x15560bf892c8033) (w 0x1fb61f18b4f1049 0x29aa496c8450cdd 0x24b4535c5131112 0x9d4222866f0cb2))) (q (q (w 0x7044964ac38372 0x12a4167833d0b1a 0x2b6c14783c71056 0x1a1456181e3134a) (w 0x6413a84450cde 0x111400c819f0fda 0xf1c53c47ed84ea 0x11144d4492d8d0a)) (q (w 0x12cc27588009353 0x19643f689a90d7a 0x9d400c86bf033e 0x9ac1d785108fdb) (w 0x29e60e188449353 0x218a561c0190cde 0x70c5618a6b087a 0x1aec35f86b70cb2)))) (q (q (q (w 0x1fb400c866f04ea 0x1444224820690c7 0x9c42e883c70a26 0x58c171829f04d6) (w 0xf7c0e186590d0a 0x1af2103c6bb006e 0x116c4318207164e 0x19bc32c87ed0d76)) (q (w 0x81e35f801904ea 0xb8e35c84611891 0xb5c215830503d1 0xa7c137801283d3) (w 0x80430686b510b2 0x19640c484610d7e 0x2c5216bc03707de 0x58c23e8405087a))) (q (q (w 0xcfc2404305882e 0xc1432c47ed882a 0x1ae416b81b9006e 0x118400942d785c6) (w 0x9b413781c30312 0x80435d83ef1432 0x1ad43068659006e 0x81c35c82e305ae)) (q (w 0x2aea009c0190cde 0x196450f8445108a 0xcf41f042078d6e 0x78c4d2858d05af) (w 0x111410381b90382 0x81e35b84650d0a 0xb8e342823b0acd 0x9ac13885d11686))))) (q (q (q (q (w 0x13b42328037053e 0x206c61248598cb2 0x6e432c84ed08e2 0xf640f4447190b2) (w 0x149c171856b0d7a 0x9ac138826d0ba2 0x62442c81bb08e2 0x81c35c854509da)) (q (w 0x183435a86b708ca 0x11a427880370cb2 0x138438a84388313 0x1a842af823b030a) (w 0x81e37f851283d3 0x2adc4c984ab03d1 0x55c34284450e82 0x55e01b81890826))) (q (q (w 0x196414f81b90609 0x24ba0f4c6b9006e 0x17445e382e387ca 0x7a4135830584e2) (w 0xdc32c818902ae 0x55c53c86ba82af 0x9d400c866f0026 0x17442b38a1e8313)) (q (w 0x1a1411d829f04e2 0x116c35b80370cb2 0x7a60ab86bb0386 0x276c1ecc2e10811) (w 0x144c496841902c6 0xe62238c659006e 0x12ac4ef816307b2 0x8ec34284dd09c2)))) (q (q (w 0xb3c1e3884c87b3 0x11c422483d90832 0x1a1414f82710ba2 0x13821e3c0370cb2) (w 0xf1c0f443d9926e 0x55c35d81c30312 0x6433782750026 0x17445e38a1e8313)) (q (w 0x116c35b829f04e2 0x28620f4c6bb0386 0x1aec53c81e9060a 0x62432c803702ae) (w 0x9d433780190026 0x662078ae08027 0x13820abc973059d 0x62611e8419072a)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(8,8295777898883607280199393268129810),(9,12886425686),(12,4464621029225822289967),(16,133606435250206),(22,563010432399794231),(27,12483739734),(29,9187577560622870315190),(31,66497856775238581778325651),(37,13624279181),(61,11678122127),(62,1099011912359174291),(72,936836693155233932),(78,160632220916942988455256372266252223660066),(94,1012654900665982928595003260938),(146,121508719665298),(163,10994736881380184383498),(165,116010960470195),(166,1819509228529090594),(170,1134986279256858705),(171,4462635252792845092617313580171417),(172,9335174031211019190460),(178,6862981522973755818122),(195,95663283232783),(196,1121523314298642585),(197,11289920815357093109778),(222,122406174417886809864421391),(223,136905574113473),(241,1139543212648169648),(242,136355885326525),(258,128651115544635),(259,1139540460714074192),(274,68727396507755),(280,297135834677153679078179749912),(292,100065759379479),(295,8892326058356624605360),(297,8633639238577670455344),(298,1139547611231649980),(299,136904834941014),(300,117570471175457090184601610),(315,819722209303642159),(316,1121530459982667868),(320,15089999657227778498594),(347,508963937799503889),(352,1425454),(363,626472924403067037717534097553),(364,13423403142),(365,9335174031211086110920),(369,1121529363827581111),(370,72846525446946367144100034),(372,136903225057464),(378,1486246156249423882),(383,128656552321162),(390,12953264273),(397,8929066404872709161106),(401,139104933011672),(407,9003105606937009897651),(411,37783101322572608253067281),(418,16107839632),(419,117112015749264),(421,128656552321195),(423,1522279351851835410),(425,990909029567119507),(427,133055135768722),(433,106115489833113),(434,623997044324500793411344203952),(453,1010195645752699359689353789506),(454,66526963687497),(456,2434136767347830231678982132613144),(464,1139516821147566234),(474,122408351372412926619615298),(486,9335174032308114620610),(487,309520677302424758491462107183),(492,1121523862912901212),(493,106114617417881),(494,194621209395299),(496,9335174027360312295618),(497,16242229475),(498,16242262243),(499,62870636513462784874889232),(500,891353402645471220991630442568),(501,396364600662482975),(502,563014832191529019),(504,508966136890122288),(509,6161744005855072501830),(510,8597223194669492920498),(511,119309226336310),(520,436896997308817433),(532,4353868498392762802201),(544,9298244509318174605513),(545,67077591982135),(552,10133692430),(553,138554573168781),(566,1139543209359646895),(569,75264635110843097612648496),(571,788223404418801720),(572,15906709713),(592,7718396007),(593,14942159955973048975366),(612,873799495061995695),(613,1139547611231355057),(631,15053101678128404447290),(635,7822288785896996495509),(637,123615875086320927760424974),(641,4612194984015662907421),(644,134706416558269),(654,14351864145614343323654),(655,806209208176656406),(656,1747451634491162658),(657,15089733908562725388294),(658,1769969632628015138),(659,1842027226665943074),(661,3350811),(662,1427696060947857442),(663,563012080190840879),(664,1058442681200525451),(665,1139547061341741273),(666,846779546028261515),(667,3285347),(668,7449960534),(669,11031450212346624032774),(671,11326598117525976858630),(672,783706608773414958),(673,106115490054319),(674,15705358563),(675,19608425380136932850978873927885439042),(676,3318109),(677,14942313105852063088706),(678,136355885244595),(679,124804368777350),(680,15052993570294320398402),(681,563016481593065532),(682,127008761127095),(684,1135040155125456974),(685,563016478237351991),(688,80273610948638),(689,1035908187906162790),(690,1089951383434608754),(691,76473745663655377353769117),(694,1080944184179867760),(695,1089939836683214934),(696,702641815480746012),(697,1116972981198831736),(698,1053922586415644778),(699,657604719695413264),(720,1139516821147631786),(742,544971292731129894),(769,851249057237991532),(780,6862972488833244454970),(787,1094503914618151051),(788,1085484072456175761),(789,9335137998014409965762),(792,76473524203656097062863002),(890,783705507583754289),(891,8855301942176215605295),(892,508960089509019718),(893,15435964527),(894,121510599205058),(895,14831853648),(896,131956831797359),(897,35667370426252419142180911),(898,1117019159009239136),(899,1117024659184681049),(900,1094503917638443206),(901,544999334170386520),(902,100617260687510),(903,12282380438),(904,4464621029226963206169),(905,15839617219),(906,119311240405195),(907,1058448728514674830),(908,102814672461867),(909,828762948495417479),(910,14026547288),(911,76473524293741835720483018),(912,62126769504303),(913,1058439924568932382),(914,76473524199153047258488986),(915,102816283967515),(916,16644882551),(917,131956831281259),(918,1058466872805515403),(919,136351656632407),(920,16644489335),(921,136354878374007),(922,481917598943272974),(923,66526963753040),(924,8965991420966902775942),(925,4169459592354651783206),(926,1085474175173714095),(927,30238650343438),(928,1139543212648366288),(929,136905372598448),(930,1139547611231568050),(931,1139543212648317130),(932,851266649557827642),(933,1121530463808848073),(934,80273610948694),(935,132504104665248),(936,106663165255814),(937,851266649558089786),(938,1134987379708313724),(939,864771402066083904),(940,80273610948704),(941,837749804301860922),(942,1040432131049119914),(943,138555109113975),(944,136351656632398),(945,100065961238662),(946,105565331054656),(947,12214788126),(948,819735405792378934),(949,1116998272918667321),(950,1135007169977966679),(951,1040432131183337622),(952,139103053611202),(953,136351656386614),(954,1116998272918749241),(955,16643973216),(956,626471111014337615773772038289),(957,1135013220848730158),(958,132506990731457),(959,136351925067834),(960,16643973150),(961,136351656632350),(962,16107036702),(963,1139547611231617208),(964,129205234262155),(965,136903694680231),(966,1139516821147631770),(967,103366643826827),(968,6899852479376994861102),(969,1058448728581857446),(970,1062978718233223343),(971,136351656632416),(972,133053792837696),(973,1085473625686343855),(974,1139547611231699122),(975,9187573050422145663062),(976,9298280537558256320614),(977,1139547611231748312),(978,136905372663992),(979,1139543210634641553),(980,132506654916783),(981,1094477525197996179),(982,131948911706126),(983,495439944173666318),(984,131957099716638),(985,1044962120432017583),(986,1040432130981970062),(987,15435948062),(988,15704383518),(989,1135007723424800798),(990,1134992872366907451),(991,68727396524142),(992,8929061886975671803965),(993,136904768684209),(994,105564794118208),(995,15503745190),(996,136904834932766),(997,7084081197443707306006),(998,15435948118),(999,80273610948686),(1000,139104932995102),(1001,842269899086766219),(1002,132505111232679),(1003,131957099716711),(1004,106114617491598),(1005,106115154436238),(1006,16241320039),(1007,1035930179346415643),(1008,842274297670213779),(1009,132505715417264),(1010,136351119515694),(1011,4612231017210057261081),(1012,68723839270941),(1013,4464643554371254550553),(1014,1085494517279621265),(1015,6494024117452704669832),(1016,594249002290346497887880003626),(1017,1135039612953886896),(1018,1135039612953501872),(1019,544999333096251417),(1020,100617126535310),(1021,6567734513308464062525),(1022,4058765613814977445902),(1023,8633918497494601515146),(1024,67078128844847),(1025,1049405241550602296),(1026,1135043453391888414),(1027,96768768655375),(1028,684594426051551246),(1029,4464643538426188316697),(1030,9150449851749722759228),(1031,11878801468),(1032,806209208243904534),(1033,12684107832),(1034,69823804902845401987997718),(1035,11878801464),(1036,1116976274834137143),(1037,12415672380),(1038,4464643554371321651225),(1039,43433863667734),(1040,129207784038539),(1041,66524816007216),(1042,1139543212648317098),(1043,35738087784477),(1044,6899789433930282745942),(1045,1139544862318485724),(1046,864757652734271518),(1047,1116999922856960055),(1048,1067415241476407344),(1049,136355885498585),(1050,4058747597217511890958),(1051,4353683833214512390169),(1052,4353949547791953354774),(1053,79171280035855),(1054,101713214709819),(1055,134706416476306),(1056,96218408689806),(1057,139102986403949),(1058,12684107824),(1059,1049405241550372920),(1060,842270997188452408),(1061,1139544860908855483),(1063,1080959577744744497),(1064,4464643547774184783897),(1065,15704383535),(1066,1103448437078949944),(1067,9150449786876590481433),(1069,9039449596551362306104),(1070,16175169744),(1071,1103501219409182857),(1072,9298280542513911234761),(1074,16712106200),(1075,136903694680241),(1076,563012083009781840),(1077,684627416971264024),(1078,1103448437078818872),(1079,12953551008),(1080,1049455275437293762),(1081,1094477526070509718),(1082,43525498965730549813264398),(1083,1094477526070542490),(1084,1103450636370542652),(1085,139104060407869),(1086,896281202939060246),(1087,1139547611231781084),(1088,1103503417627091100),(1089,14564253830),(1090,62128917250065),(1091,1058457522661277726),(1092,35738087718941),(1093,53332488675353),(1094,1139543212648243401),(1095,6715398548333900587023),(1096,10402127894),(1097,47830836396057),(1098,1094498968359362743),(1099,68727597850734),(1100,127007620407462),(1101,391845605254864921),(1102,9335169527061703000269),(1103,132506990739649),(1104,1094503917570801798),(1105,1121528813870252208),(1106,869298094524833945),(1107,43432789884945),(1108,32437673631766),(1109,132506923581645),(1110,67078128787503),(1111,67078330368103),(1112,139103993348301),(1113,9335174031210079281335),(1114,508966138500882511),(1115,129207784259723),(1116,4353895520541424082966),(1117,67078129016935),(1118,43432789852177),(1119,1121502421899804825),(1120,4353827965996116664351),(1121,47832447049754),(1122,8966176068551893532811),(1123,1094503917638443208),(1124,132506655146167),(1125,85217989877785),(1126,837770698042949747),(1127,106115221422225),(1128,914291202865094726),(1129,68725987016733),(1130,67078128984143),(1131,53332220174353),(1132,14831853656),(1133,851278747542053002),(1134,842273746773524627),(1135,128108608635078),(1136,15503999174),(1137,138550948356126),(1138,127005875183766),(1139,12282175623),(1140,1139516820946133145),(1141,869297544769020057),(1142,68727396483131),(1143,103366643826845),(1144,1040432681273516046),(1145,136904768684185),(1146,9596821526),(1147,106115557187614),(1148,4464621031976145264719),(1149,5111711970866040685487522242003084),(1150,127008760971407),(1151,132506722107537),(1152,106114684551321),(1153,8560117965864955469854),(1154,1085497266327126161),(1155,544999332425162777),(1156,9150422813659485626426),(1157,132504104698040),(1158,109413756493959),(1159,4169459615997507526704),(1160,1139547611097555160),(1161,67077592113239),(1162,67078129066070),(1163,4353827965996116467737),(1164,1058462474289348802),(1165,138555110088899),(1166,1121530463808970968),(1167,1094490721619607746),(1168,100617193570454),(1169,9335174031210750476482),(1170,508960090381549647),(1171,8523413676186859257991),(1172,136904701657304),(1173,1121529913650503896),(1176,1044962122311205058),(1177,1094478076094898330),(1178,139104530301141),(1179,14563418204),(1180,131956830978078),(1181,9335137998562622144688),(1182,66524816048153),(1183,35737819283481),(1184,101167352135815),(1185,1121530462130938039),(1186,116560246309013),(1187,8633923006042299809963),(1188,68723839295536),(1189,846779545692643467),(1190,4353823445353052389407),(1191,67078129016911),(1192,62128917250127),(1193,67078330368087),(1194,136904701575321),(1195,616567590700032047328494035089),(1196,1040432681274515591),(1197,68723839205405),(1198,1085497266527543352),(1199,75264524642039040540418108),(1200,1058449279075721355),(1201,914291202865094670),(1202,1139540462862344379),(1203,47832447049742),(1204,391856601981771793),(1205,64878568890427),(1206,68727396483179),(1207,9335169527061636006076),(1208,544983389170819097),(1210,1139544860908806301),(1211,67078129066063),(1212,136354877882478),(1213,7158129430351393734795),(1214,139104932995265),(1215,64878904459371),(1216,950324398467506198),(1217,64878904459323),(1218,129758144340138),(1219,1121523865061171353),(1220,139104932790485),(1221,47830836387854),(1222,67077927714903),(1223,1089974476467519658),(1224,9335151511563212128460),(1225,76473745668182069678317762),(1226,85217990074399),(1227,9187564043226314244290),(1228,10133692442),(1229,103366643630131),(1230,72846340916443688849703106),(1231,9335169527061367455961),(1232,1085494518957547718),(1233,132506990485703),(1234,132506990485680),(1235,139104396075216),(1236,139104596238397),(1237,136904768684225),(1238,133605830836371),(1239,1040455772226904199),(1240,138554573152451),(1241,130307833028746),(1242,136904768684215),(1243,1094477526137757862),(1244,9335137998015349522633),(1245,8633995072433034772634),(1246,68725986951197),(1247,121509458231453),(1248,1085473625417711761),(1249,138554573168861),(1250,9298240006267967611082),(1251,62128917282895),(1252,1121502422705299632),(1253,1139544862318362829),(1254,8929061901822569136274),(1255,76171513943029441339637846),(1256,10402127886),(1257,7158165463547868733606),(1258,14563418192),(1259,1044962122311344322),(1260,9187564045975428014168),(1261,136904701575351),(1262,14564253847),(1263,1121515617918664857),(1264,76473598085222827482857642),(1265,66498373094883523647758358),(1266,76473745654662473696542925),(1267,68727396458575),(1268,138554908754137),(1269,616566985867709923647262564411),(1270,9298280542513307263160),(1271,127005942538418),(1272,8375353294700285845542),(1273,1121523865061171383),(1274,8634067133876504051850),(1275,614076294640049961814511648864),(1276,116009685147786),(1277,1058449279075696779),(1278,128655075172406),(1279,846779546028163211),(1280,770176012641493006),(1281,1116992771334193239),(1282,9150404751430072582169),(1283,1058448728716075162),(1284,8523269561548874842287),(1285,106114684526745),(1286,563012083009585200),(1287,53332153073689),(1288,62126769537041),(1289,837769594638655542),(1290,788223402808188988),(1291,43433863667738),(1292,62126769537071),(1293,531485233263370267),(1294,122105197422654854925770786),(1296,819708464401399825),(1297,139100771664029),(1298,106113610752145),(1299,8117513259409926774801),(1300,126456051916854),(1301,133605831155925),(1302,792729752825897095),(1303,1094478076094660755),(1304,1085463728873414798),(1305,1058449279075868826),(1306,562985691509022737),(1307,1094503917571219669),(1308,8633913992245169733770),(1309,1085463728604979342),(1310,76472675500278829288685715),(1311,14564335713),(1312,127558852821167),(1313,14564253839),(1314,8966176092743431454914),(1315,73450582312183234219262006),(1316,127005405601962),(1317,103366643761299),(1318,824257146489102432),(1319,752161614132011022),(1320,1049400842966925360),(1321,114912589840528),(1322,873796744135131270),(1323,8966135548799832473746),(1324,8929066404873044705419),(1325,563012080190840849),(1326,1040432681274695830),(1327,752166012648308758),(1328,8670987639222433071242),(1329,1040450824424702118),(1330,139103052611612),(1331,1139547611231740088),(1332,9150449851749722759216),(1334,6862837375892594237487),(1335,75263602093174969877758000),(1336,508942495712141337),(1337,127008760782983),(1338,4169459592354651783182),(1339,132506788487198),(1341,1121528813870399654),(1342,36876591452328371157786674),(1343,1121528814205796553),(1344,9335174031210683580598),(1345,129207784546474),(1346,396364601467789343),(1347,102265051004955),(1348,9664061455),(1349,1080966175620202523),(1350,432393948578234423),(1351,1134992874514612302),(1352,136905574121649),(1353,1135039063265132714),(1354,105557411618831),(1355,7158183480145401471146),(1356,1139547061408858300),(1357,824256600088977543),(1358,1135043461848514738),(1359,7158178970498392998043),(1360,53332488609809),(1361,127008760971398),(1362,1094503917571063974),(1363,1035933472713662528),(1364,1094503917638443174),(1365,12416573610),(1366,544988887064895505),(1367,101716571013262),(1368,131947905556497),(1369,4169459600052776476686),(1370,563003285037096977),(1371,1139543212648366256),(1372,8929070911221920907410),(1373,1139547611231781052),(1374,33249260505578484384784401),(1375,819711762869313590),(1376,53198639723788536736989320),(1378,1058470170803527855),(1379,129205167136943),(1380,136902151110816),(1381,63229301448791),(1382,1139544862251368636),(1383,1040455770549117063),(1384,96768768483463),(1385,9298023807093816131738),(1386,96218677125255),(1387,96768768532615),(1388,6494042126903478927446),(1389,1139540461520175292),(1390,136905573728423),(1391,1135044011536875687),(1393,101715094200350),(1394,8634116660276386717862),(1395,128655344214191),(1396,134705611301043),(1397,1139516821147680944),(1398,136905574121665),(1399,1121528814205984944),(1400,1139532212565377168),(1401,9335174030111037694146),(1402,1139547607875936432),(1403,16644243545),(1404,1094503917571219657),(1405,136904701657263),(1406,1040455770481934478),(1407,1139543209829425336),(1408,83569393999950),(1409,106115154436256),(1410,133049162055739),(1411,35667370430758768689668134),(1412,132506722107567),(1413,53332286881817),(1414,1053925882802675799),(1415,1089954680358510679),(1416,96768768655499),(1417,1089973376754573478),(1419,129208119345182),(1420,129200267509790),(1421,15637799054),(1422,1135044011470176432),(1423,127555698098265),(1424,128658095595687),(1425,58639839069350577686372486),(1426,6715317436811363737627),(1428,136351656657006),(1429,76473745663677919288377497),(1430,626472924403067052012930138306),(1431,1139543212648358064),(1432,828762948695744538),(1433,14564303000),(1434,9150688559029829476539),(1435,73146875099735434166681735),(1436,101713214709789),(1437,130306155282576),(1438,702640713217220636),(1439,1053944579198673062),(1440,96768767614991),(1441,133049095143527),(1442,1135033558256771143),(1443,101167351849095),(1444,680108420825276486),(1445,299617156988200271334299263014),(1446,79172421288017),(1448,1062978719843827886),(1449,129758144053387),(1450,97318524026966),(1451,76472675504760985821577272),(1452,4353927030893529260054),(1453,76471494773528679961788472),(1455,100617126535307),(1456,1139544859566686396),(1457,130302598029450),(1458,878304191180750906),(1459,846779546229465235),(1460,9335137998014611202235),(1461,8892389116999019921579),(1462,76171477315285562806436023),(1463,68725718106141),(1464,66526426882078),(1465,1094477526137757873),(1466,1089950282312196177),(1467,100617126535338),(1468,136902151209135),(1469,8670843516337842946223),(1470,123615100178952994481725446),(1471,563012082338488349),(1472,133056142172327),(1473,102816283967627),(1474,56524071293057988377526302),(1475,127001982623774),(1476,132503433502890),(1477,788223404419457159),(1478,1094478076094898346),(1479,1094477526137757831),(1480,1080911193931391023),(1481,13087424542),(1482,65288783485251954930679943),(1483,869292045667369112),(1484,1121524414548639938),(1485,648580475258601502),(1486,9298262511619103187123),(1487,824254950485901447),(1488,1049434931854622862),(1489,702630267856814110),(1490,9187451427393683931302),(1491,842270998262898835),(1492,842274297670353043),(1493,8670987630975357599883),(1494,648580472037040158),(1495,1040432681274720431),(1496,127005942538390),(1497,127008761110662),(1498,75262753561001015309910150),(1499,7449468958),(1500,11677851678),(1501,1058472918978617519),(1502,1058470166910853254),(1503,56630687883294),(1504,66526963794007),(1505,1135044011537268920),(1506,1135044011537260737),(1508,101167352111254),(1509,100617059246230),(1510,96768768688263),(1511,1085473624813813895),(1512,9335137996364001443984),(1513,1035927975088218151),(1514,128658296397871),(1515,55617339958289979032076423),(1516,1139547611097211064),(1517,1139547611231748280),(1518,626471111014337615773369237649),(1519,131948845121615),(1520,128655343706227),(1521,100065758928919),(1522,517946396499173398),(1523,1121523315305423032),(1524,102264782405655),(1525,9150620988537844391975),(1526,3800421135787424604191),(1527,4353823445353052291103),(1528,770176012641493030),(1529,1010194739574902038924224159782),(1530,35738154885145),(1531,101167351906439),(1532,136904701575361),(1533,355810761995763743),(1534,67078128984111),(1535,67078128926767),(1536,391856601981902879),(1537,432393396674748447),(1538,25840603807761),(1539,6442901527),(1540,76473524293741833975365777),(1541,16241319991),(1542,4612194984015730008111),(1543,1099011913835569335),(1544,463918595744325646),(1545,96768768458887),(1546,47282154250255),(1547,702630267118428216),(1548,67078129066091),(1550,123315045737123898500644930),(1552,8929174477518729814162),(1553,842258352268427350),(1556,1094499511604994134),(1557,1139543212648366273),(1559,20771215915288153484462596383238602758),(1560,1049400842832846927),(1561,702630267856855126),(1562,1053911040201179222),(1563,9335174031210683621558),(1564,72845935070059668730036400),(1565,1121530463808970936),(1566,1121528813870252207),(1567,1121529913650503855),(1568,133049028108374),(1569,15704383574),(1570,6752197464743073595478),(1571,702608824829468699),(1573,9187564028380759654553),(1574,37783433404501632085671978),(1576,127008761061542),(1577,126451287154774),(1578,1121523314500059289),(1579,9335174030111305908377),(1580,1116998272918667324),(1581,47282154364943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4a0f4c1ef1359 0x1a40d4427582b6 0xd961b2847c860b 0xf1e2ee849f0bc1) (w 0x1b9437989e70d5d 0x1cac3eb86d688e3 0x15ae114829c8abf 0x1ab2395c67d0c9e)) (q (w 0x1aba3ebc6e308be 0x21361e883851542 0x216625b84bd0ddd 0x173229fc53f0315) (w 0x53c114884903c2 0x235c33645cd836a 0x11c451085cd10c7 0x11c60d9818f0e5e))) (q (q (w 0x11c22e6c01f01e1 0x22ec36e4471821a 0x1b9427281b502be 0x1bcc45dc1b3031e) (w 0x147e0a7851e925b 0x1cbc23883851259 0x259c2f8492d8286 0x18c1ea83350c7a)) (q (w 0x25ce4b385fe925f 0x25cc3b949ad8c9a 0x24b4031892f070a 0x279e0e0882292e7) (w 0x287e4f389670bd5 0x1c6614f87190351 0x287c03289e70bd5 0x26b2535ca21143f)))) (q (q (q (w 0x29ae53585ff00ca 0x17fc53cc06512cd 0xb0453583850ee6 0x208c431497392e6) (w 0x1aba561c1b91442 0x17fc4d68ae180ce 0x2b844b34ac39586 0x2b0c1c287730bfe)) (q (w 0x2e45e5497392e6 0xa7a58ac13515c3 0x120420684cd09fa 0xf441ea832b1562) (w 0x12dc58a82c10382 0x2c9e46b85f089fb 0x19c5c244fd89fa 0x6cc0b3818d0f9e))) (q (q (w 0x18c54482c1036a 0x13f643187e109fa 0x13f627e88d70d5d 0x218e003816713a5) (w 0x13f627e815507a9 0x1aaa4a5c18d1295 0x22141ea8335039e 0x252e422894a969f)) (q (w 0x5bc5aec4510439 0x2c9c1608065178f 0x132227ec4fd169e 0x13e414f4b4f8d36) (w 0xf4c19383730a36 0x194357833508ce 0x17fc5a782c10382 0x252c2b94b4f870a))))) (q (q (q (q (w 0x306e0dc87e10e36 0xc9c36e82d10811 0x5bc19a84671822 0xb0403286af02f6) (w 0x1bcc2ff8b4f1836 0x25cc27e83850cf6 0x2d045f749738286 0x7844244b4192ce)) (q (w 0x334461820b01ee 0x161c2c182290afa 0x2d7c2bb4b4f896e 0x5d45ae4c1b90c6) (w 0xcac19985950902 0x16042c58a8907aa 0x15da5aec57d1836 0x6e43f0871b1296))) (q (q (w 0x16045448bc69297 0x15f40a18b5d1296 0x2d3c4a5c7e10b0e 0x25ce4b98599070a) (w 0xb04238c92f08e1 0x2fba497cac314d6 0x2f1e11081b5029e 0x1f9260dc221102d)) (q (w 0x18c60d8065178e 0xe143b985ff12ce 0x186a497c72f125e 0xe1450f8ac308e2) (w 0x50c497867b0c6e 0x2d3c2cc447192e6 0x25cc11c8471125f 0x25ce03a876888e3)))) (q (q (q (w 0x8a450fc8d30b89 0x1fa42e24b4f870a 0x176411285da978f 0x7540a788d30e2e) (w 0x259c5a08bef00c6 0x234c2df8385178e 0x2d3e1c2872f169e 0x1caa60fc29504c9)) (q (w 0x4c407b826504d6 0x8a4066820b03c2 0x1cbc5a7864f0c02 0x2d3e47a81b48e57) (w 0x147e0e68c1f0a3e 0x203c4b380631175 0x1bcc141864d0e5e 0x4dc39585df0bfe))) (q (q (w 0xe1446948bb88e2 0x309633e867b0b92 0x40a613c385143d 0x27c616c0010a52) (w 0x17040a8806b1893 0x82c09a81310b96 0x8a406688d317de 0x2e8c035c385184e)) (q (w 0x207c3584151870a 0x5443278601019a 0x1cc3574ba3848e 0x19342ff8967184f) (w 0x22ec1608ba3189f 0x11c409b872f184a 0x1d40ad81b69177 0x234c2b88c5d831a)))))) (q (q (q (q (q (w 0x1d5262fc71b0fc2 0x1f841c28c5f18ba 0x1d450a4c5d8e36 0x177c2b98283031a) (w 0x1f8438d8c5d0de6 0x13c38e808e942b 0x114410d4c5d8092 0x7b43df85dc98bf)) (q (w 0x173c039846718be 0x12dc50a85bf0582 0xa544fd856498c3 0x64c2fc49fb91ce) (w 0xe144698c6098c7 0x31962308aca98c3 0x1542633c19315a5 0x1ac4039838d09f6))) (q (q (w 0xb041e883b3076e 0x1b5434e8385142a 0x318430085e10c2a 0x31a6230896c98c3) (w 0x2e3c00788c50dca 0x31ae379869b0582 0x5b436e84650f7d 0x1b92636c0d1043a)) (q (w 0x31b42b98c6718ca 0xb043f08c6b0dde 0x4dc63086f3142a 0x7b46138c5e98d7) (w 0x28541608c6b10b2 0x285609b8c610bfe 0x31ae07b81ed1661 0x31b607b89990bfd)))) (q (q (q (w 0x10ec637c4a10dc9 0x5b41d586dd07c6 0x98408886ef0ae6 0x31ac636821b043a) (w 0x4dc63085ff142a 0x22ee45d8c250fc2 0x2d0250ac471026e 0x5442e285c31836)) (q (w 0x234c2df84b7048e 0x13422e1c221070a 0x234c60f81ed078e 0x1b41988c2e878f) (w 0x31c1e883d50b9e 0x3dc09881330196 0x17042df85c3078e 0x88446985cb0baa))) (q (q (w 0xf1e6128385096e 0x82c07b81e1183d 0x12dc11080cd0262 0x170c11c864e8b87) (w 0x177a1e3c3c70c02 0x19ec2e1c6f30fd2 0x28542eac221078e 0x2a12238c471026e)) (q (w 0x20444244a158692 0x26543bb85f5019a 0x19c42fa86410eea 0x1945ea81aa9683) (w 0x53c0b181930382 0x1f8410c87590f22 0x306e134823911ce 0x19c2338b150581))))) (q (q (q (q (w 0x29343bb851b0d46 0x19c42c785f51836 0x1c6c0b48aa2962b 0x119c23182c10d86) (w 0x122e24583d70d46 0x1b345a0810d1629 0x1dd43f44c2f88e2 0x30be617814298d7)) (q (w 0x1b343388c6b0ba5 0x127c245851a98d7 0x7b452686c90917 0x1b3460f8c6d83c2) (w 0x1b3433885d31672 0x31b407b8b3098e3 0x31ac6388b390d9a 0x30bc09b85d30bea))) (q (q (w 0x1ddc33886cb0d9a 0x2c6c160447188e2 0x30be0d180631663 0x9e2635c4210c91) (w 0x1bec6354c6d90f2 0x31ce1ff895509c2 0xd3c081852b0ab9 0x30bc14f40a18142)) (q (w 0x2a141bf84e10a57 0x259c461803d0142 0x146c63683b118e6 0x160c19a863c985f) (w 0x160c0e48c6a98eb 0xac415a837c98ef 0x5240a2820e98f3 0xd3408185290002)))) (q (q (q (w 0x31e41bd803d002a 0x3344b388c3150a 0x259a000c51b18e6 0x138428d8c730a56) (w 0x6617800106fe 0xb02081cc77053d 0x18c0a781a1036a 0x27c29f41a18372)) (q (w 0x68414f409f8292 0x91c111809f041e 0x31220a4c015007a 0x5245f7820b028a) (w 0x33463c837d002a 0x230c123803d0142 0xe04270810312ce 0x51627183d106fe))) (q (q (w 0x223c0a4c1c10351 0x160c323818f0582 0x2a24598434d830a 0x284542837f09c2) (w 0x259c4618063007a 0x138c12381450762 0x145c272834d0143 0x9a4132826b0002)) (q (w 0xa7a0a2c113048e 0x44c05045298382 0x22ac15d89de8143 0x1384247843b1526) (w 0x191c1a6810309ba 0x145c0a280a10c96 0x1aa2050c4e309ca 0x63c2c9810380ce))))))) (q (q (q (q (q (q (w 0xf4a1a6ca890582 0x191a295c96718ea 0xd34295453f92ce 0x9ac27c82670a57) (w 0x2050c4e50142 0x4dc0508113048e 0x63c380400188e2 0x13844aa84210abe)) (q (w 0x4b402583ac8227 0x13844f480e30922 0x2a241608b1b09ba 0x11c409b896700c6) (w 0x11c409b814504d6 0xffc08940e38002 0xf52447c51b028b 0x223a598c37f18ea))) (q (q (w 0x4135826701c6 0x43423881370142 0x138401089e88003 0x1ee43e487b709ba) (w 0x38e00084710a36 0x137c24888d10759 0x23462f8833506fe 0x6143918a890291)) (q (w 0xb4c1ea88d104d2 0x17dc08685f1066a 0x138c5c385f90bfa 0x15f4071851709ca) (w 0x4dc23882470002 0x4d2000c471048a 0x19c071c3d506ea 0x13142c18c750c7a)))) (q (q (q (w 0x234626285e70293 0xa12000c1370002 0x108454942858a5a 0x14b626f84e1091e) (w 0x2a12617ca790581 0x25a43584c4986fe 0x180409b8c778b36 0xb02000c0010c9e)) (q (w 0x4c403280b91792 0x159263dc0f70266 0x130425e86db12b2 0x31ee11e8c7a98fb) (w 0x3441bf85cd0439 0x1f8463d85771296 0x4dc0848117047a 0x37c0ba821c822f))) (q (q (w 0x8f42e6c4df09ba 0x99c024812c9297 0x6c4427829e98f7 0x96c0ba817b0842) (w 0x239c0078c7b04d6 0x27a416380b309c2 0x4dc0f6894b173a 0x1e2a63fc23d0fc2)) (q (w 0x320610d821901be 0x11c411e811718fe 0x1c0428d41178002 0x5ec21081b118ff) (w 0x31ec12d81750836 0x2cc27088e70ac2 0x17f45ce89e9097a 0x1f840f687bb1296))))) (q (q (q (q (w 0x45c0868c81047a 0x62388001047a 0x137c07884a71289 0x287a63dc999022f) (w 0x31ec1bf8131019a 0xc405581f701ee 0x257c4e38648943f 0x320e461876898f7)) (q (w 0x287e05580f7143e 0x321626284bd0c95 0x40a18111143d 0x138c3714a1f88e2) (w 0xa541314c8789ca 0x322e1418c6c9913 0x1762646c8c30b8a 0x118c22f85d707be))) (q (q (w 0x32341dc85cf0a36 0x19246358364991f 0x6a4648c1b90386 0x191c0c782c100e6) (w 0x145c0c288c30c7a 0xb4c3814c9389ca 0xafc6498c8e992b 0x191c6268648991f)) (q (w 0xee414183df12be 0x131426085c50c8a 0x126c1eb8c8f0a2a 0x30ec2ed4c4d830a) (w 0x118c22c89e90bae 0xee42e7851b0226 0xd92089cc85191a 0x323e0ed8c8d8842)))) (q (q (q (w 0x44c27188c30c95 0x3dc64483a9189a 0x44e0008471143e 0x18ca50fc03501e1) (w 0x117c23386e7031e 0x3136461864e8c67 0x2f1a089c0f70226 0x88462680f71186)) (q (w 0x44e00080f70226 0x31363dc80210f6d 0x277c49284470bf5 0x10e424784df06fe) (w 0x17e42f782610876 0x322438187229927 0xb4c649849b07ae 0x13945c385f90bee))) (q (q (w 0x2dbc1238c4d0a36 0x17c426286010b7e 0x13743e4851a8e07 0x1c0c2fe84e310f2) (w 0xa0c5b783ab0752 0x1c0e26286010b7e 0x18042df85e71672 0x44e00084710226)) (q (w 0xb3a3e4c18d0ae1 0x73460943018602 0xb045b7c18d0ae2 0x99c4b3806300e6) (w 0x322c2e78c6d04d6 0x324e40f82c098db 0xb0464bc18f15a5 0x176464cc96700e6)))))) (q (q (q (q (q (w 0x66264dc4e50b9e 0x2c6c21280551232 0xeb415d829504ce 0x137c27084a70922) (w 0x259c49b8063183e 0x1b40388c2c9233 0x7dc04b8135185b 0x172c0668247183e)) (q (w 0x170646185cf0b82 0x326437145cb9916 0x172c27284e30d5a 0x2dbc13349199232) (w 0x18c03982c1052a 0x170460f81f112ce 0x63c5c545c18b9e 0x24641dc85c096df))) (q (q (w 0x11c400081430226 0x137c1ff851a8b83 0x31ec322487990f2 0xee431e88790982) (w 0x2b5243cc5c50506 0x2e2e03982c1031e 0xeb424884930075 0x2e408b89df05ee)) (q (w 0x1c0188b8b026a 0x307c63381f10ed2 0x138c32584e50c8e 0x11c42e088790c7a) (w 0xee00081430226 0x7842e0c4c51299 0x88460f8bc718f7 0xee08980010076)))) (q (q (q (w 0x116c353895f0d55 0x257c3db4bc788ca 0x16fc141851b0f0a 0x119c5e34c8b898a) (w 0x326621284e0978f 0x327e4ef8c9d859e 0x129c24883ad05ee 0x108449285fa8923)) (q (w 0x124426f84dd06fe 0x13942fc85ef183e 0x322c2f884e30bfa 0xec089800108e2) (w 0x8843f485be924b 0x249601d8001124a 0x179a650c3b90b7d 0x401d8ca1124a))) (q (q (w 0x146c3198ad28077 0x328e26289258d62 0x1d52652c1cd15a1 0x13a437881f115a2) (w 0x63c0c681cd0dce 0x32a660082c0994f 0x307c14a8267194e 0x328c0a18ca78d62)) (q (w 0x4089803b0c9e 0xb0201dc03b0c02 0x7b456f4113915a 0x4c405c821b043a) (w 0x146a655c0f7047a 0xb045c7846718fa 0x17c40888b850ac2 0x2e1611e87e11956))))) (q (q (q (q (w 0x1f263f0871b0f91 0x1ba2655c1ed183d 0x2e52656c6db12be 0xb1c1b8800f0062) (w 0x8f43f084df173a 0x1f2425e8112972b 0xa0c13385cf0bba 0x319c2ec47c984d6)) (q (w 0x32be2e7857108be 0x1d40c68adf036d 0x37c52e85629963 0x32c43e78b9508c6) (w 0x1f845e382c10e36 0x271c6564cb3847a 0x146c26084bd0d5a 0x1c6c1604cad9966))) (q (q (w 0x173c3f08467195e 0xee42ee84bd0a36 0x8f43e48143195a 0x1f265c28c1f1956) (w 0x1f840f688e70ac9 0x4c42b04b85847a 0x2e1410d80b901a2 0x8f43f080f70222)) (q (w 0x1b8a5c2c7c909c6 0x138c5c28cab13f6 0x8f43f087c909ca 0x27ee49b8b948f93) (w 0x4445c2c8e70ea9 0x32b63e4823d0fc2 0x32ac37884bd1249 0x401d87c9195a)))) (q (q (q (w 0x319c5c2492588e2 0x1bc449284e90dce 0x1f843e48cad1956 0x11c4000803b047a) (w 0xee110894c8003 0x18dc06688bd0cd9 0x1f2609b85eb0b0e 0x117c3e28c970ce9)) (q (w 0x1f240a149258cda 0x1dc5188676970b 0x146c3ab84590f8a 0x19b413080ab0222) (w 0xb0454a8134995b 0x249428d4caf8bd6 0x307a656ccad124b 0x32b4659c13101ee))) (q (q (w 0x19da656c5eb019a 0x271c26e8cb58842 0x19f42e483b90922 0x1d5c003803b0cda) (w 0x7840f8899518ce 0x19d433c8cb30bd6 0x33465684e509c6 0x1d943e48b850bd6)) (q (w 0x433e84710c6e 0x124611e8c808077 0x1cb433a88691969 0x1384473840d0eae) (w 0x19b44f4883f066a 0x8f43f0867d1296 0xec238849103da 0x2492248c0010b0e)))))))) (q (q (q (q (q (q (q (w 0x7b43cc89fb0222 0x19f409b85c90772 0x307c05c88908f93 0x8f43e488698436) (w 0x1d5a3e4c1370bd6 0x19e45c78cab0222 0x124409b87c909c6 0x19f401d823d0fc2)) (q (w 0x1892000c4710002 0x25a4351403b94f2 0x19042fa84918b1e 0x104c0e787f28f93) (w 0x115422e86c70d86 0x43e449258d8a 0x29e640f86a293f7 0x63c24080831461))) (q (q (w 0x1b1c362841303aa 0x118c22c845f0d86 0xb0426286a30a36 0x2b5439c4a319806) (w 0x1b243448ad30222 0x1394362818f09c6 0x63c6448ad58d9a 0x1b143518c010582)) (q (w 0x4dc2fa8a3109ca 0x1b34238864113f6 0x3443ac49fb8002 0x1f8460d821b0212) (w 0x1b2425e8bfe9807 0x219c4e94c1b83da 0xb044a5815b13d2 0x17d460181ed1836)))) (q (q (q (w 0x8f400086890ce2 0x163c0a189fb08e2 0x300c0a148678002 0x163c4338a4d0bea) (w 0x8f400086cd0ce2 0x1d62433c47113f6 0x306c160871b1962 0x21a411e87e103da)) (q (w 0x21a609b85f5047a 0x1b240888b8f0eb1 0x21a42718a4d183e 0x43668867026e) (w 0x27ec238823d0fc2 0x11c64b3863c8003 0x524544851b08ce 0xa940d948678582))) (q (q (w 0x18c4b3494b84ce 0x2de4152825b0366 0x52428d824318e6 0x6c2152c13d10ce) (w 0x31dc32749fb84b6 0x119c3cd82c09807 0x13142f8851b0f0a 0x90c15288f70bce)) (q (w 0x31ce3b983d0854b 0x21341e883850b31 0x117c22a86aa98ef 0x177c59e87369963) (w 0x1bcc0aa87369967 0x32ce63b8cb30772 0xa96152813d0272 0x261a19dc33b1419))))) (q (q (q (q (w 0x259c0318b1b126e 0x19142098648926f 0x261c28d846308b2 0x4f449b8b310c7a) (w 0x15ec4b485ce926f 0xee46014b318b8a 0x219c0a489371662 0x3232433c13d0272)) (q (w 0x6e41b2493783b2 0x32d645685f09663 0x1e6c2fc833b0bf5 0x6e465a82c10e46) (w 0x15f413182a7098a 0x219c30088f70bce 0xa9409e82470486 0xa9609e81391966))) (q (q (w 0x2ac42c583330b29 0x171463a89bc8677 0x261a3cdca8912ce 0xf4419d837f0842) (w 0xdfc296486787a6 0x17642ee83d5031e 0xb0443383b9167a 0x90c27284e30f36)) (q (w 0xd34393452d9806 0xee42e289671186 0x14b44338c0309ca 0xa96152813d0272) (w 0x32842be8aa10be1 0x4f409c82a50c02 0x3dc4a582c0854b 0x230c0318a89069a)))) (q (q (q (w 0xa94659434d92ce 0x219a152c13d0272 0x25dc2ed452d827a 0x12f41bf89870842) (w 0xf540f683b90bba 0x14b41dc8b3d0b9e 0x1d72296c13d0272 0x18cc36f82c10ef6)) (q (w 0x12f428d846308ce 0x7b429686b10de2 0x37c0ba89868a5b 0x8d4296821b0432) (w 0x2ad42cb452d854a 0x7b427186ad0bba 0x1d5456f8bd68c67 0xdfc4a1883f0e5a))) (q (q (w 0x1bc427486e707aa 0x4e40f6863302aa 0xa9411a87e1027a 0x8d464080010a5a) (w 0xb02296c001054a 0x18ce03180650fb6 0x1c9e23384650d4d 0x4f409c852d1965)) (q (w 0x72c4fd452d8002 0x19023bdc15b16f2 0x139436244918922 0x4f429687c88f37) (w 0x29345ff48678002 0x7b436484bd0d9a 0x1b2a3bdc77b0c4a 0x78411a877b0916)))))) (q (q (q (q (q (w 0x1b2425e86cd149a 0x18cc62f448b83da 0x17d4433848b046a 0x409e852d0b1e) (w 0x6a44b381448003 0x5160c280650382 0x18c1eccb1b07b1 0x18ce4b3888e8a5b)) (q (w 0x18ca3bdc41b0811 0x514160852d0292 0x13942954145875e 0xb020a2c3af028a) (w 0x259c03183d91512 0x5160a283af0b06 0x5142cd8aa10d61 0x46c13383af170a))) (q (q (w 0x51600081430242 0x24b456183850d5d 0x41d78aa100c6 0x253411489ac87b3) (w 0x19b4617872f07b2 0x31cc00083af1542 0x51400081e1075e 0x334114820a87b3)) (q (w 0x1cbc33e864f0de6 0x5141ec892e8a57 0x172c0f88c6c828b 0xf6609b84c5195a) (w 0x4dc1ec88790c6d 0x63c609857487b3 0xa5413381cd031a 0x13940f8813500c6)))) (q (q (q (w 0x325c371452d819a 0x14b627184e50a5a 0x1544212836d0601 0xe0c1c084e109be) (w 0x1a045be88d306fe 0x1bc33f860b0d4a 0x326c09a88c300e6 0x14b416080cd073e)) (q (w 0x30e4324406f873e 0xd9c37e81b90386 0x2e416081170352 0x2b4c09a8185031e) (w 0x1da400380311716 0x191c31e81f118ce 0x138c03786370c96 0xebc1ec851709ca))) (q (q (w 0x40a28137073e 0x193c6538ca28603 0x51409b839f0602 0xe7c28f43018002) (w 0xc043978145026e 0x1aba1c0c0cd0002 0xe041608151103e 0x4dc6128247019a)) (q (w 0xc04295872f028a 0x1cac160415183c2 0x1cbc612824700d6 0x1ac0a8864c80d7) (w 0x51409b83010a56 0x277c64c414583c2 0x17bc0a183c3137e 0xc06262820e82a3))))) (q (q (q (q (w 0x45c1c0c37f11a5 0xc40a983010172 0x2b4c63385610e46 0x17e42fe85f703e2) (w 0x322c27284e3170e 0x54409b87030b7e 0x78400083af048e 0x5142f385eb0c02)) (q (w 0x5465e085fe822f 0x41d78145022e 0x48408d8264822f 0xc061bf88d8828b) (w 0xe7c132888109be 0xe0e0008117028a 0xb040c7894f0dc9 0x1bbc06684e3103e))) (q (q (w 0x1cbc035864d0d5e 0x1cac5d182c080d7 0x3094397806b0de6 0x126413481430706) (w 0xe6c1cf82651102 0x1ae0008117028a 0x138c64588050a01 0x17f430085eb0bce)) (q (w 0x9ac440849900d6 0x5141cd839f04ca 0x1ae00083af022e 0x1aa08bc4e50c9d) (w 0xe7c60f4383848a 0x25346394145828a 0x1cbc1108001075e 0xe0e035838303c2)))) (q (q (q (w 0xe0c1d7824502a1 0x1ae000806b028a 0x9e20a8c36d1739 0x1ac0a883af047a) (w 0xe1427e406b8002 0xe0e1d78c7684f3 0x1bca1ecc001026e 0xf6213cc59b04f2)) (q (w 0x22ec0a143d980d6 0xf642ea806b07b2 0x1ae000814500d6 0x54465982350b99) (w 0xa940008139027a 0x1e2c65943d980d6 0xf6410d821901be 0x4e409e82a5046a))) (q (q (w 0x2494221406b80d6 0xec0c786c509ca 0x4dc08d82670b1e 0x1ac2fa86cd0242) (w 0x3004312403b8002 0x50c51886a315aa 0xee01d806b0bea 0x99c16081670f21)) (q (w 0x48408d8c1b043a 0x21a426f814301be 0x7ac5268151047a 0x1ac366803b0c82) (w 0x1ac5a0403b8002 0x4dc08d8b148243 0x46c1cf8c708237 0xec3bb86cb0242))))))) (q (q (q (q (q (q (w 0x514000806b0d9a 0x122c3e4403b8002 0x19c4b386408237 0xa8c62f85f50d46) (w 0x1a8c033811b04ca 0xec09e858f073e 0x6000806b0bea 0xee26284c10c89)) (q (w 0x13741b382ed0731 0x106c380406b89be 0x26c416741218842 0xb3a0a2c421084a) (w 0x2544324415180ba 0x119c22d86aa8547 0xf66031898a854b 0x122e3558bed0db1))) (q (q (w 0x140640c8a050b45 0x147e40c88570b4d 0x14ae5f180c30b3d 0xb04296c8530a35) (w 0x13841b48b9c8b97 0x1a9c11d84131876 0x207a2eac465054a 0x138c45646258182)) (q (w 0x1c0e31286008c67 0x6d2395c1cd0ff1 0x17a3c8c15b1242 0x2c40cc812d0892) (w 0x95428981f70012 0x251405380f080bf 0x21943c384ab03ee 0x3c23e4c035048a)))) (q (q (q (w 0x12023fcc035048a 0x258417148058e3a 0x130425e8c7d0db6 0x20d2171c23d0fc2) (w 0x2804133481988ca 0x17fc4f3857c906b 0x1bac22286e490af 0x17ec22285f890cf)) (q (w 0x2212434c45b08c2 0x68409a4881870a 0x8a439041a19046 0x22ee11c821a911f) (w 0x43402fc05f04c9 0x50c51183c50516 0x11ec0448ab6924b 0xa943538413088a))) (q (q (w 0x226233885308ca 0x70c252843d08e5 0x11cc542864888e7 0x10842a284950692) (w 0xdfc07484dd0836 0x3a609b84a50f92 0x7dc00481991495 0x24be05783ac925b)) (q (w 0x142c22781f70616 0x158a496c92d04ba 0x23844a1c5650942 0xae4005800d0d1e) (w 0x112c3e489df000e 0x4dc07483e5125a 0x3a600082c10112 0x158c06682d30f5d))))) (q (q (q (q (w 0x1da42b680730666 0x2c006868111c2 0x277c15f80070572 0x3a422284490f92) (w 0x41608089026e 0x125415f89de81d3 0xe6c1e087c9125b 0x1ab24a5c4a510fe)) (q (w 0xccc4bbc6a909d2 0x2384245851b07aa 0xbdc64282c107ca 0x1354179871508f6) (w 0x277c3b8850d075a 0xdfc1ca83931106 0x3408780af0f92 0x3a44a581f7000a))) (q (q (w 0xb044928089026e 0x251c13140e98002 0x1aac60086488917 0x206c21084dc928f) (w 0x9ac2838a19128e 0x23a4a5c2c10916 0x1d8c011847902f6 0x91401a87f909c2)) (q (w 0x277c0038c828ec7 0x144425580b70ec6 0x3dc1cf810f16c6 0x1d8e22482650f1e) (w 0x1d8c1358a19128d 0x249409b894b088a 0x1d8e07480010582 0x1fe6289839f04c9)))) (q (q (q (w 0x26b621081db08f9 0x1aaa4fdca19128e 0x9ac4fd4a05935a 0x249407487630ff2) (w 0x18da074c0010582 0x28c654a876392ce 0x1902074c2c101d2 0x2b0e3518ab19802)) (q (w 0x17ea074c2c101d2 0x2c561bf8ad592a2 0x17c409b87c90fa2 0x243e0e1890e9683) (w 0x2de621e87d10bf6 0x1f445c2ca190bf5 0x1fe45ebc26b1717 0x17ac2f88b4116f2))) (q (q (w 0x249404480e90bea 0x277a074c2c10002 0x111435547f98892 0x2d06233885308b6) (w 0xf4a5f6c33b07a9 0x7041824c038676 0x26b260dc185060b 0x8a42c14c2598ae)) (q (w 0x10c40cc4c2f8b32 0x144c2a683ad00aa 0xa2c086851104ca 0x83261cca23078a) (w 0x1abc06682290342 0x68639785f10c7a 0x1922636c3330c91 0xe144a885fb1186)))))) (q (q (q (q (q (w 0x9ac2b582a298e7 0x31ce07b8c7298eb 0x8a4390894d0bf5 0x19240398a74929b) (w 0x6140f0894d0bce 0x31cc63a826704ca 0x1cbc627894d870a 0x31ce62782c094eb)) (q (w 0x2d5e1c2839f16ad 0x1536288854d0759 0x99c0cc805511b2 0x1cbc1148b5718eb) (w 0x179a5abc48b070a 0x179c0398c7513a2 0xe14160848b16ae 0x125415e891e96af))) (q (q (w 0x247e21184170a8a 0x146c274864b100a 0x141c2b5864703b6 0x31cc1c28b5704d6) (w 0x68453a84450896 0x29d639782c11682 0x271c14f83af10f5 0x6844a686eb0386)) (q (w 0x11fa43dc72f054a 0xe140ed894d8e3a 0xb0453a887b189e 0x313c51885ea989f) (w 0x2b0c2fa4a318582 0x30e40a18a31189f 0x3a6160800101d2 0x26ce02a84311365)))) (q (q (q (w 0x954289883f075a 0xf14145810d0a22 0x10f45374a239446 0x3c08883ac9463) (w 0x1dc41ab830b02c2 0xe541c989df043a 0x70c2398a3101be 0x28c6340823d0fc2)) (q (w 0x1a045188c250d55 0x17f2518c2c10112 0x31ce2fc8a6f92fe 0xeb263ac07313a1) (w 0x113c56683c1107e 0x243c2b6819300aa 0x99c13281ed11ce 0x10f411e87e118ea))) (q (q (w 0x137c21283cc907f 0x11241e6c9df09c2 0x17bc2fd847318e6 0x17f2640c23d107e) (w 0x12f441f85fb08e6 0x1a3a41fc23d1902 0x3094464800b1286 0x122c0f683e511ce)) (q (w 0x1f84518883f088a 0x250e1608089047a 0x8f44a185070b99 0x250e11e8c9e8b9b) (w 0x1594518c97f0ae9 0x1c005843518fa 0xf041b68943057e 0x144c2878abb073a))))) (q (q (q (q (w 0x281221ac23d0fc2 0x25fc37049439432 0x2d4c25e8a058dd2 0x96c37488e70ada) (w 0x17ec0398c5f03da 0x26b463ec23d0fc2 0x10d413589431432 0x173616080890b9a)) (q (w 0x64c4a1c4e90ce9 0x4440f682670cf2 0x3445fb4c818f1e 0x146a641c23d17ef) (w 0x1e3c64081ed0f32 0x8f43f08c830eae 0x103445a86769917 0x322c28384dd184a))) (q (q (w 0x322e335823d087a 0x19e45a989430a35 0x317c0f6825b0f32 0x322c21a8c830eae) (w 0x17342f5866d152a 0xb04044823d0fc2 0x12f44bf86c48b9b 0x7b413386c90326)) (q (w 0x320c3ac878f0222 0x1b1a4a1c23d0fc2 0x250c1358c251432 0x2242e686890ce2) (w 0x8f43f08a230286 0x22600082c101d2 0x15b22e6cc5708f9 0x315e4b78193121e)))) (q (q (q (w 0x58425682c7001d 0x12b610d821d03da 0x146c22284e90ae9 0x225425b856d0aca) (w 0x1f3c2a78573121e 0x10f45a084ad01a2 0xea408885110a26 0x146a256c7e1073e)) (q (w 0x1f3c0c98c8b92ee 0x10f462b4c9b90b2 0xcfc0474c579532 0x1240278c9f8ee2) (w 0x2c02a854d03b6 0x326c62b84450332 0x2a645a0803511ce 0x12b4133826503da))) (q (q (w 0x1f3a256c7e10582 0x250405c8561103e 0x328e088825d0436 0xa9435381db165d) (w 0x329e233885308ca 0x1f3c1c2816f18b9 0x1cc62f4c5d8d5e 0x58c45c85f6995b)) (q (w 0x32b42ff8781070a 0x9a405c80dd18ba 0x7b44db8b8f0436 0x22dc6454c5d8fc2) (w 0x1cb265bcbb107c6 0x322c5a9850b1302 0x239c3e78cb70172 0x21643f086af070a))))))))) (q (q (q (q (q (q (q (q (w 0x158c25085749303 0x12844334c8b8aca 0x281265bc6ef0dba 0x243c65b8385100a) (w 0x17e2402c43d10b2 0x32de2fe85f70942 0x31be3778c6f0db9 0x31bc1c289511409)) (q (w 0x201642c880508fa 0x31be15d82fd001d 0x5d41f188050876 0x874473816f02c6) (w 0x22e2402c25b0fc2 0x17fc2fb8cb9870a 0x21641f28bb3103e 0x2d4c2228ad49977))) (q (q (w 0x207c2ff8561070a 0x201405c80d11976 0x1f84000825b1302 0x64c0b18cb69977) (w 0x9a464d8cad0ac2 0x317465d82191282 0xb042568ca3194e 0x1d5a65bc7e10002)) (q (w 0x2fde3f08c8117ee 0xb2c20682d90811 0xf8c1ab88b502c6 0x111421d83ad0cee) (w 0x2d4c17e843d0a16 0x19e43ab84e90cea 0x32b462e88e704b6 0x12dc28d8bf71946)))) (q (q (q (w 0x17ac33687c50cf6 0x30e40a182c1196e 0x3a43f080010112 0x15340ed8c9e8a17) (w 0x154024804f12de 0x4440f682670326 0xd447387590f1e 0x1b12024c7e10d12)) (q (w 0x1b0c1f184a1116e 0x2d4a5fbc6c91762 0x70c36286c7088a 0x207a62ec29f09d2) (w 0x2fde5fb8c818172 0x1d640f68c9f84b6 0x1a8c02488e7195a 0xb043f0850b0bea))) (q (q (w 0x22461c814301d2 0x12607482390002 0x226133819312dd 0x2512074c48f0875) (w 0x9ac294450b86e2 0xb7616e83909947 0xf4c1ea83030762 0xe4619a8325064e)) (q (w 0x1a84360858d08ce 0x12406b86830d6a 0x1acc1608a89098e 0x138c35e4cb78092) (w 0x13844e382569977 0x91436083810772 0x1acc65ec6a10ba2 0x32fe0248cb7026e))))) (q (q (q (q (w 0x307418280450a45 0x324192838d07a6 0x119c19a8c05018a 0x17cc2c686bf1512) (w 0x19bc350863f0d82 0x1a0c35a860d0d66 0x1b043b58c16818b 0x31409b8c178cde)) (q (w 0x3161608049197e 0x17c1334925924a 0x30e40a1405f8516 0x16344f386be997f) (w 0x249465f4cc18c7e 0x1a146124925818a 0x45608a8132997f 0x70c039829f138e))) (q (q (w 0x174465f86bb1987 0x331633786a10be6 0x4ca663c6b3026e 0x148412c80fb81f6) (w 0x1cc24581e10416 0xcb41c542598582 0x332613d829c8717 0x330c35d844504b2)) (q (w 0x1ad4341860d0c7e 0x24ec16082a10376 0x1a1466186bb03b6 0xecc2a842598582) (w 0xe2c1e84551876e 0x204c12c438b87a6 0x1cc43b585f30ba2 0x966359866f0d42)))) (q (q (q (w 0x3144928137198e 0x50a062c0490582 0x32dc11e87e11446 0x2e3c6114925818a) (w 0x6e44e7856f1956 0x1b041418a1912b6 0x1744337823d0fc2 0x308e1608467026e)) (q (w 0x243c135843d040d 0x81e35d83331432 0x1a842338c23197e 0x12416086b30cde) (w 0x99a492c925018a 0x43442284671836 0x19bc0a181c10d42 0x306e02482c10b1a))) (q (q (w 0x7b43f482211959 0xa0c1dc85530d7a 0x1fa616086bf0d82 0x9fc293838d0715) (w 0x25fa1c5c29f04f6 0x122c0f686bd0966 0x1a1449d84450d72 0x70c35d81b908ce)) (q (w 0x320410e4c238582 0x1ae2655c48102ea 0x146c02b84e905fa 0x12cc65580870106) (w 0x317c0f6825b0d7a 0x239c3f0874d0222 0x70c35d8c230472 0x1ad4341838b0372)))))) (q (q (q (q (q (w 0x4dc2e884670c1a 0xbf616085f300e6 0xa7c08ac0730229 0x20cc64080f09847) (w 0x7b428580350472 0x144c28884450916 0x258c02b48338582 0x32ac19580870106)) (q (w 0x1d340888c5f04b6 0x20cc11c88e70fc2 0x308c0dc81c30d76 0x1cc3f482fd075e) (w 0x306c09b85d10be6 0x19bc35086bf08ce 0x12416080c50d66 0x1f5410e4049924a))) (q (q (w 0x18d2043c23903b6 0x1f442fd40c592ce 0x257a3eac45b05fb 0x171c331865f0506) (w 0x28d435848338cd2 0x259a492c6570b16 0x28d4327495f9512 0x2a24062895f0b06)) (q (w 0xb430049638026 0x110a60dcbb70bce 0x306c2f44cb788ce 0x31260dc01312c6) (w 0x328c28940c59512 0x328e2338b410b16 0x20ac1358a190c91 0x191c32584a504aa)))) (q (q (q (w 0x257c28d84ed09d6 0x32fe1e28ca30292 0x32fe65f895f0c81 0x4c0a18cc3818a) (w 0x2f5c12a4cc79836 0x131428d84eb0bfa 0x1f540a185e7078a 0x4c60d8cc70bd2)) (q (w 0x17a25ebc0490582 0x306e31a86571802 0x1ac42e783b9178d 0x23b43584bc788ce) (w 0x332e4768600998f 0x2f1c2628cc71802 0x2ce443c4ccd8f7a 0x333432785c509ce))) (q (q (w 0x22a42e748799836 0x3336066881f1673 0x2e2a667c1c305f9 0x3334668c5bf04e2) (w 0x334e07e8132999b 0x335e2e28cd580e6 0x306c666863d0bce 0x313c09b82c110f2)) (q (w 0x1240098bd70582 0x229c128830497af 0x257c31e85830a36 0x3140a183c51946) (w 0x316009872f12c6 0xb0406288570bcd 0x4ca062cbd70092 0x9c42b548578346))))) (q (q (q (q (w 0x16fc2ff85e70bd2 0x33440f8656989f 0x33440f81a099b3 0x1bbc5ee81e299b7) (w 0x219e37586e510ce 0x336c31e8cd70c69 0x4dc6278bdd8026 0x1241608bd7018a)) (q (w 0x1a43b185ea818b 0x4c2c382c10cda 0x230a3b1c049018a 0x17242f58bd781fa) (w 0x18dc3288763026e 0x3160248013018a 0x1d8e50c84f9138d 0x13843b184210cc5))) (q (q (w 0x5d458947638582 0x1d8c33484a5189f 0x146c4ea84e109be 0x195c19a8467047a) (w 0x1241608585018a 0xcd403485e901c6 0x4c16085850cae 0x14ec0a34cd78092)) (q (w 0x146c1c08762828f 0xe061608467047a 0xa8413d827f0461 0x53c5834231853e) (w 0x10342098b130cbe 0x14ee11e84e10f0e 0x103424a89f10cbd 0x12945ed82db1876)))) (q (q (q (w 0x209420983e285b7 0x19942748661156e 0x53c0d6818505b6 0x14ec06f8395043a) (w 0x8c40dc81c30cc6 0x35c1c086690c32 0x181c11e84c70402 0x119c09b85c70cba)) (q (w 0xb6e16085e900e6 0xee41418a191065 0x198a1c0c5c70cd2 0x129461d82310386) (w 0x12f432f86650702 0x171c32b82db0982 0x181c32e8cd7026e 0x12400982c101ae))) (q (q (w 0x31411e84c70402 0xe0611e87a485b7 0x260a29dc4a51875 0x215c14f4619897a) (w 0x138406f8bb08ec7 0x119415286a70826 0x1e82419c23d08ce 0x146c2608375110a)) (q (w 0x275412684e1026a 0x1ac42cd8155114e 0x2a2411e829f04e6 0x228c59d8aee90af) (w 0x23b426085910312 0x6e442781c10b36 0x1ef414f485790ae 0x13044f586a693e3))))))) (q (q (q (q (q (q (w 0x331c2e786ab0772 0x2a2c0994b078d62 0xdd438e88a29677 0x2cec09981350fbe) (w 0x1cc0dc851b0982 0x335e4f881c3160e 0x139c2f0ccd30bc1 0x70c583807319ae)) (q (w 0x20cc42b813713e2 0xdd41ea48578582 0x336e09a8b078a36 0x337619a88a7049a) (w 0x9ac12a86ad0b2e 0x337e544829f0c32 0xe041ca842117a1 0xf1466f81b9109e))) (q (q (w 0x215c16088330286 0x12400980c505b6 0xe6c1e0892c8703 0x1f0412a8787094a) (w 0x8f414f861904d6 0x1a9c4ab86ac8f83 0x24b634084c1097a 0x1e1c22283951245)) (q (w 0x13ac27686ad0d52 0x1a04355892d0a36 0x24b60e181b900e6 0x17725e8ca870265) (w 0x4cc07e87df0a76 0x2cec28d84c1097a 0x10845ed453b847a 0x4cc07e85dd19c3)))) (q (q (q (w 0x24b429d84eb1676 0xe0409b87c10386 0x4c160883310ae 0xb6c062823d0092) (w 0x1e1c1bf88848703 0x20cc4c685fc9067 0x338e4a4860090af 0x338e67181c10af9)) (q (w 0x17ec26089eb0bed 0xee450c84e70a36 0x4dc3de85bf0c02 0xbf24f5cbb719c6) (w 0x27ac5db857d10ae 0x31416d8381047a 0xbf602482c10026 0x1294419882b0bf5))) (q (q (w 0x15f42fe85f9078a 0xbf427584ed0286 0xb6c1c0823d13d6 0x1241608013018a) (w 0xbf409b8cd085fb 0xb0416d838113d6 0x174a16dc0490026 0x163c17ec13719a6)) (q (w 0x9cc14f83818382 0x9ac2b386c890af 0x50c0e0829f0c32 0x1b3417e86890b1e) (w 0x1a8c233807310ae 0x31411e80130582 0x17d402482db0cb6 0x58c58942db85b6))))) (q (q (q (q (w 0x159e46b858485fb 0x215e293855107a1 0x9ee14f827b04fe 0x4561c2811507a1) (w 0x45414e822d10ad 0x4dc2e3827b0376 0x195c1c2838d0ace 0x199c30386530cba)) (q (w 0xf7c17e427b8026 0x1ac45a08b510472 0x31413d858b146a 0x119c23286a710a6) (w 0xbf602482db0582 0x173c54382710ec5 0x9ec23382fd026e 0xbf602482c105b6))) (q (q (w 0x159e2cc8cdd0d5d 0x12dc3b1ca1b0265 0x159e14f8a890ace 0x164c42bc71d03c5) (w 0x23b42cd895309da 0x213c2cc84b7070a 0x4c2b381b90382 0x12416082db04f6)) (q (w 0x1cc3b1456785fa 0x177c2e789eb896e 0x4ca50dc29f04e2 0x30243544a35849a) (w 0x13ac27686b10d5a 0x1aac25b851b09ce 0x6e403986af0d02 0x337666985de99a3)))) (q (q (q (w 0x338e35581e30d51 0x1c742ed81e30bb1 0x13b42f0813301fa 0x33741c2895309ce) (w 0x286c0dc81c319a2 0x9ec17e8567026e 0xb6c02480130582 0x146c12581a884f7)) (q (w 0xe0414f807308ce 0x1ddc32d86a300e6 0xb6c02482c104f6 0x17fc556857c8497) (w 0xb6c12585f104f7 0x16fa17ec0490026 0x17a417e81371112 0x1de217ec0490496))) (q (q (w 0x17e21c0c445067e 0x13ac27685fd1812 0x17ec47686010a36 0x7042be85ef0f02) (w 0x17a417e81b90386 0x12416085f108ce 0x92c2fa824b05b6 0xf1441586768497)) (q (w 0x19f433a8833094a 0x19e428d84e709da 0x50c19a80e30c32 0x1e1a16dc6710b0e) (w 0x334c2e442fd9656 0x2a5416d8567826e 0xb0411e866d0f8a 0x92c32880c50026)))))) (q (q (q (q (q (w 0x159c2c340c58092 0x19ec3368a95155a 0x19c400982c1018a 0x17ac024824b0ca2) (w 0x2e0458940498496 0x111443f8b51018b 0x78c4d28a528497 0x87216dc4450872)) (q (w 0x104c2704567949e 0x11c654484708bc3 0x11942ea89ef0d4d 0x1efa2eac23d0582) (w 0x7b413586ad05c6 0x1ac42ea8c5f0a52 0x1a8411e87e11446 0x8e427e42e38582))) (q (q (w 0xb8c3578c39070a 0x1a84544858b08e2 0x11c435042e38582 0x13ec2a844718582) (w 0x21341c283d50672 0x35c26382308673 0x704352860b0402 0xce435744fb8582)) (q (w 0x2a242c585cf09f6 0x1a8433f860b0d4a 0xb8e16082e308e2 0xce615f82b90805) (w 0xa7a238c05d13bd 0x3e40de814d04fe 0x70c39082231186 0x9fe0d182a081f3)))) (q (q (q (w 0x13841ca88c713d1 0x13ee12284131876 0x1a9c1528853194e 0xa0c35844fd88ca) (w 0x259a2eac5cf178e 0x13f4357822904fe 0xc4c0a2427f8d42 0x5ec25380930116)) (q (w 0xeb20a2c4e109be 0x277c4df82f7142a 0xd40a2837f072a 0x138c27286ad0d52) (w 0x1a0408682210886 0xa7230cc0630d62 0x5141bf83d109f2 0x1ab43548245006a))) (q (q (w 0x186422184e309ca 0x1a844b386b100c6 0xfc511461984fe 0x43430c828b078a) (w 0x24640378c1e807f 0xee411088c301ee 0x1ac4141851b053a 0x1be2e7863d098a)) (q (w 0x19fc61280f90d55 0x1a8431e86a50c16 0xc4404840f98d02 0xe544ef8923062e) (w 0x3e403740918f0e 0xb8c13f803f0b9e 0xb04350863d0092 0x1be3408c24807f))))) (q (q (q (q (w 0x18f4350803f12cd 0x22a01fc6a10342 0x20a207cc03502de 0x318437241098212) (w 0xdac4a241a18d72 0x250413fc0f301d6 0x3e2018c03101a2 0x7b44db8269009e)) (q (w 0xcac04a404f80b2 0xdfc0bd80f987aa 0x3d230cc4df09ba 0x18644f484af06e2) (w 0x1f3c02c804f006a 0x12be3f0810d1906 0x76c20b81630305 0x146c23282a50d4e))) (q (q (w 0x13c356803509c6 0x1abc25b88e70f9e 0x43435087e1095e 0x288a027c2390d62) (w 0xa2c61c826503d6 0x13e160810d009e 0x12be088810f0f9d 0x7b4272898d0d59)) (q (w 0x1a846338c1f0d52 0x80411846198d62 0x1aac0e186a50c16 0x131c27e861900de) (w 0x1f3c25785cf01ae 0xfc02788e70fc2 0x1be02482c105c6 0x26dc134816f0fdd)))) (q (q (q (w 0x326c4c044fd83da 0x12b4653803509fa 0x1f3c03786af18c2 0x13c47384af0fc2) (w 0xb04171803f0d42 0xfe01f82390092 0x300432780a10a35 0x43416084670292)) (q (w 0xc9c16e83d4809f 0x16341c886c080df 0x1cc23386830d6a 0xb0406b84c7009e) (w 0x259c2c1404f807e 0xb761c28a6b0143 0xb74171cc010c99 0x13c16eccc100e6))) (q (q (w 0x17a027c03f0582 0x17e0868c39078a 0x17c027824505b9 0x1c62027c03f0582) (w 0x1da202fc0071922 0x32443f782dd801a 0xe4613388350372 0xa7c648800b05b9)) (q (w 0x259c02f839104d6 0x4340398467006a 0x1cc23381a880bf 0x70c64686ba85bb) (w 0xb7227ec6850372 0x1c6230cc267030a 0x1cc233805f09fa 0x17e122810d0582)))))))) (q (q (q (q (q (q (w 0xf1451180b11479 0x13d4268405f80be 0xed41e844fd8532 0x8b414e43b5943a) (w 0x13f41dac3b50ef3 0x1934456838d0352 0x181431c864f0ee6 0x99c0c28c010c86)) (q (w 0x434160807308ce 0xed2414cc390e62 0x1dcc326829f071a 0x190c30286390c9e) (w 0xb04414826b1802 0xe5a414c05f1872 0x3ac07980b30fc6 0x70c10586bb0172))) (q (q (w 0x99415081e10372 0x18fc3b580351026 0x1cc408682c11052 0xfc024804f00be) (w 0xcf44df815680bf 0x70c35d8481067e 0x204c342810d0542 0x884414817f02ee)) (q (w 0xb04024804f00be 0x1efc2b2404f807e 0x15dc4b08b1c80bf 0xb740dc81c1109e) (w 0x1f84133818511ce 0x55e160810d047a 0x2c414c4211661 0x320c2bb8595053e)))) (q (q (q (w 0x55c13585291432 0x288c160823d0fc2 0x27b20abc23d0fc2 0x1fbc2b68b950842) (w 0x61416e81b90386 0x32b40f687e104ce 0x2c72419c035047a 0x153c2b682bb0876)) (q (w 0x30841d6484d801e 0x14417489bf11f6 0x2c02c808b012a 0x286414f81b9109a) (w 0x1f84511826b04b6 0x4344738cad03da 0x239c4198035047a 0x8f43f08a2302ae))) (q (q (w 0x2d720abc10d0582 0x6e40e08599070a 0x146c27c8c769067 0x7b442c8833053e) (w 0x8e43f08cad04f2 0x9e661c82c108ce 0xf4c29482811839 0x1afc3608335071a)) (q (w 0x1a0c35a860d0b1a 0x55c61c82c104f2 0x9e601f8049009e 0x138c27c8bc10ddd) (w 0x2164233829f0a36 0x1fbc31985649067 0x18ce42c88330372 0x1d544b0897f0dcd))))) (q (q (q (q (w 0x216413386330de2 0x18ce2338cad03da 0x20ce42c87bf0ddd 0xe1402f805901f1) (w 0x6e442c84671066 0xb3c05988fa80bf 0x25419e833f137e 0x1d54376800b00b2)) (q (w 0xa7c0dc81c300be 0x32b40f6863304d6 0xd411c88e70fc2 0x17e61c810d0582) (w 0x32b40f688970d79 0x1afc360823908ce 0x55c61c827900be 0xfc1608049009e))) (q (q (w 0x17e63a82c0809f 0x1862050c1c10141 0x1cc02f80a1108a 0xecc03740a18582) (w 0x174419a8aa1076e 0x28434186b50b1a 0xb04039846701ae 0x1be263804f007e)) (q (w 0x3242050c05f007d 0x259c1c88835000e 0x13c40398467006a 0x60a0abc4f1052a) (w 0x6e40e1814f18d6 0x18142e28231035a 0x35c01a89670c86 0x614263807308ce)))) (q (q (q (w 0x259c327427984ce 0x31ac5ed81f68723 0x8c407581c3014e 0x35c3e48393128a) (w 0x17143028643098e 0x76c55b894a8767 0x28643248c6b135a 0xe4401a89670766)) (q (w 0x2840ab827904d6 0xfc16080730092 0x55e122806f009e 0x1bc0ab8cc51979) (w 0xf42037c04f0582 0x160c3b981c11846 0x55e1608ca90b8a 0x1c6443d81b91299))) (q (q (w 0x1dcc3268ba314ea 0x119c05081571952 0x13c01f82c100e6 0x2a82050c06f0e62) (w 0x9642c681c11846 0x1bc0508c170ba2 0x1be02782c1007e 0x250410e801f04fd)) (q (w 0xa0c294401f81a2 0x213a050c5710aee 0x319c16e81b9163a 0x1cc4e88267030a) (w 0x2843aa41578582 0x28414a81568143 0x2c2e640a18582 0x213c2bb81578842)))))) (q (q (w 0xb0416e81b90382 0x99c0c2823d0fc2 0x6e40ab884e84b3 0x9ac294829f0aee) (w 0x1cc4e880a104b2 0x7c3f0803f0582 0x124027806f047a 0xb141e583ac8143)) (q (w 0x55e15e82c70576 0x1fbc0bd89ed1369 0x2b4c12cc23d006a 0x7b43f08157001e) (w 0x1cc00f89d1195a 0x2c6124279847a 0x10d441f84450332 0x9fe160846704ce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(8,8295777898883607280199393268129810),(9,12886425686),(12,4464621029225822289967),(15,6789226065828324253831),(16,133606435250206),(22,563010432399794231),(24,55617339931265632287465607),(27,12483739734),(29,126456051982423),(31,475425498787809051200641835039),(36,105564794527897),(37,13624279181),(39,475425498787827096386751963167),(47,95667914137631),(53,1121530462466408600),(55,475425499083051562759770087455),(61,11678122127),(62,1099011912359174291),(67,8892267492866079768721),(68,626472622208523625060424171659),(72,5132066197312838443675178643890318),(78,160632220916942988455256372266252223660066),(79,282270278373146871828672757766),(80,5050795416808053744639906010374175),(94,1012654900665982928595003260938),(98,1089995916877168823),(113,4390761986540852994062),(116,9039999100033305043114),(124,53198639674246191653855320),(125,17044376502283),(129,1053900589001482255),(132,842259452384034902),(137,95665699864655),(138,299610809168276968017357955101),(139,1135007169910759478),(141,623980117370516576429813792855),(144,136904835448943),(146,121508719665298),(162,41875732788926050716824848474014072968),(163,2150098843603310626698781677142022),(164,6715263426604070264863),(165,116010960470195),(166,1819509228529090594),(168,7822320313841489158285),(170,1134986279256858705),(171,138551552606362),(172,9335174031211019190460),(178,6862981522973755818122),(195,95663283232783),(196,1121523314298642585),(197,11289920815357093109778),(208,2810231494006556229711176884110492422705520705),(222,122406174417886809864421391),(223,136905574113473),(241,1139543212648169648),(242,136355885326525),(244,133605830877331),(258,128651115544635),(259,626470199486299889513697648687),(274,68727396507755),(280,297135834972301582057838190616),(292,100065759379479),(293,5132066196709888329025790556954798),(295,8892326058356624605360),(297,8633639238577670455344),(298,1139547611231649980),(299,136904834941014),(300,5111783787406549431431157332975755),(314,1089973376754573487),(315,819722209303642159),(316,2810232848157576933111391002830390413941399583),(317,9150233632238432018462),(319,23112771338995533797735891698454413091109027307585),(320,15089999657227778498594),(322,307039355139028688265558638620),(337,8855256863844986380342),(338,16107036719),(347,508963937799503889),(352,1425454),(363,626472924403067037717534097553),(364,13423403142),(365,9335137998011658223760),(369,74960115971429628450824223),(370,72846525446946367144100034),(372,136903225057464),(378,1486246156249423882),(382,76473745663677917744791705),(383,128656552321162),(384,14832836705),(386,4058639516323945988113),(390,12953264273),(397,8929066404872709161106),(401,139104933011672),(407,9003105606937009897651),(411,37783101322572608253067281),(412,15571148995),(413,131951059804241),(418,16107839632),(419,117112015749264),(421,128656552321195),(422,477901378386723938385751629855),(423,1522279351851835410),(425,990909029567119507),(427,133055135768722),(433,106115489833113),(434,76171514199765411928932528),(448,76473524293741834982146193),(449,1117014213287223383),(453,20106601917395393574810223272182169629),(454,66526963687497),(464,1139516821147566234),(474,1393961288191071239504511302922207108285194274),(483,41875712380232054804386023727495389271),(486,9335174009767455031449),(487,309520677302424758491462107183),(492,78620920111129),(493,106114617417881),(494,194621209395299),(496,9335174027360312295618),(497,16242229475),(498,16242262243),(499,62870636513462784874889232),(500,891353402645471220991630442568),(501,396364600662482975),(502,563014832191529019),(504,508966136890122288),(509,6161744005855072501830),(510,8597223194669492920498),(511,119309226336310),(520,436896997308817433),(532,4353868498392762802201),(544,9298244509318174605513),(545,67077591982135),(552,10133692430),(553,138554573168781),(566,1139543209359646895),(568,75263639031723305712361613),(569,5132066197314424863639676255739951),(571,788223404418801720),(572,15906709713),(581,1053945679448522926),(584,819734303461793823),(592,7718396007),(593,14942159955973048975366),(598,2821381858962760565518679138132712659786326081),(599,102814740168782),(612,873799495061995695),(613,1139547611231355057),(631,15053101678128404447290),(635,7822288785896996495509),(637,9298280541963752890521),(638,309522188754941757548518678577),(640,1116992773347090489),(641,4612194984015662907421),(644,134706416558269),(645,134702188167317),(654,14351864145614343323654),(655,1116998270905163831),(656,1747451634491162658),(657,15089733908562725388294),(658,1769969632628015138),(659,1842027226665943074),(660,35738154819601),(661,819738700904062999),(662,128651048697903),(663,563012080190840879),(664,1058442681200525451),(665,1139547061341741273),(666,846779546028261515),(667,3285347),(668,7449960534),(669,23112771336272609700693429079646529347439217074190),(671,8633895939908206583822),(672,783706608773414958),(673,106115490054319),(674,15705358563),(675,19608425380136932850978873927885439042),(676,3318109),(677,14942313105852063088706),(678,76473708666588836551614618),(679,124804368777350),(680,123314123386407213708361757),(681,563016481593065532),(682,127008761127095),(684,1135040155125456974),(685,563016478237351991),(687,131957100691567),(688,80273610948638),(689,1035908187906162790),(690,1089951383434608754),(691,55617339886204340199088142),(693,66524816048183),(694,1080944184179867760),(695,1089939836683214934),(697,1116972981198831736),(698,1053922586415644778),(699,657604719695413264),(720,1139516821147631786),(736,391843957598208031),(737,9298275991627162460216),(741,128654538391670),(746,623997041187986773102851268655),(752,1121528813870317752),(769,851249057237991532),(786,391856601444900889),(787,1094503914618151051),(788,1085484072456175761),(789,9335137998014409965762),(792,76473524203656097062863002),(890,783705507583754289),(891,8855301942176215605295),(892,508960089509019718),(893,15435964527),(894,121510599205058),(895,14831853648),(896,131956831797359),(897,9297717507337465749529),(898,1117019159009239136),(899,1117024659184681049),(900,1094503917638443206),(901,544999334170386520),(902,100617260687510),(903,12282380438),(904,4464621029226963206169),(905,15839617219),(906,119311240405195),(907,1058448728514674830),(909,828762948495417479),(910,14026547288),(911,76473524293741835720483018),(912,62126769504303),(913,1058439924568932382),(914,76473524199153047258488986),(915,15435948079),(916,16644882551),(917,100617059180686),(918,1058466872805515403),(919,136351656632407),(920,16644489335),(921,136354878374007),(922,481917598943272974),(923,66526963753040),(924,8965991420966902775942),(925,4169459592354651783206),(926,1085474175173714095),(927,30238650343438),(928,1139543212648366288),(929,136905372598448),(930,1139547611231568050),(931,1139543212648317130),(932,851266649557827642),(933,1121530463808848073),(934,80273610948694),(935,132504104665248),(936,106663165255814),(937,851266649558089786),(938,1134987379708313724),(939,864771402066083904),(940,80273610948704),(941,837749804301860922),(942,1040432131049119914),(943,138555109113975),(944,136351656632398),(945,4353927030893529260046),(946,105565331054656),(947,12214788126),(948,819735405792378934),(949,1116998272918667321),(950,1135007169977966679),(951,1040432131183337622),(952,139103053611202),(953,136351656386614),(954,1116998272918749241),(955,16643973216),(956,66524816048181),(957,136904701427878),(958,132506990731457),(959,136351925067834),(960,16643973150),(961,136351656632350),(962,16107036702),(963,1139547611231617208),(964,129205234262155),(965,136903694680231),(966,1139516821147631770),(967,103366643826827),(968,100617059221646),(969,1058448728581857446),(970,1062978718233223343),(971,136351656632416),(972,133053792837696),(973,128651250065504),(974,1139547611231699122),(975,9187573050422145663062),(976,9298280537558256320614),(977,1139547611231748312),(978,136905372663992),(979,1139543210634641553),(980,132506654916783),(981,1094477525197996179),(982,131948911706126),(983,495439944173666318),(984,131957099716638),(985,1044962120432017583),(986,1040432130981970062),(987,15435948062),(988,15704383518),(989,1135007723424800798),(990,1134992872366907451),(991,68727396524142),(992,344407131318339850018820545851387539841072),(993,136904768684209),(994,105564794118208),(995,15503745190),(997,7084081197443707306006),(998,15435948118),(999,80273610948686),(1000,139104932995102),(1001,842269899086766219),(1002,1139547602371862558),(1003,133056611369071),(1004,106114617491598),(1005,106115154436238),(1006,16241320039),(1007,1035930179346415643),(1008,842274297670213779),(1009,132505715417264),(1010,136351119515694),(1011,4612231017210057261081),(1012,343045835717439038092234649708511896002589),(1013,4464643554371254550553),(1014,1085494517279621265),(1016,594249002290346497887880003626),(1017,1135039612953886896),(1018,1135039612953501872),(1019,544999333096251417),(1020,76473745636656321524154521),(1021,6567734513308464062525),(1022,4058765613814977445902),(1023,8633918497494601515146),(1024,67078128844847),(1025,1049405241550602296),(1026,12706374329102345773060450035042304669559851736093334799130671),(1027,96768768655375),(1028,684594426051551246),(1029,4464643538426188316697),(1030,9150449851749722759228),(1031,11878801468),(1032,806209208243904534),(1033,12684107832),(1034,69823804902845401987997718),(1035,11878801464),(1036,463901001410535438),(1037,12415672380),(1038,4464643554371321651225),(1039,43433863667734),(1040,129207784038539),(1041,66524816007216),(1042,1139543212648317098),(1043,35738087784477),(1044,9298280541961001041969),(1045,1139544862318485724),(1046,864757652734271518),(1047,1116999922856960055),(1048,1067415241476407344),(1050,56826413297785957559689230),(1051,4353683833214512390169),(1052,4353949547791953354774),(1053,79171280035855),(1054,101713214709819),(1056,96218408689806),(1057,139102986403949),(1058,12684107824),(1059,1049405241550372920),(1060,842270997188452408),(1061,1139544860908855483),(1064,4464643547774184783897),(1065,15704383535),(1066,1103448437078949944),(1067,9335137998011657625688),(1068,136355683164247),(1069,9039449596551362306104),(1070,16175169744),(1071,1103501219409182857),(1072,9298280542513911234761),(1073,828762948562706567),(1074,16712106200),(1075,5132063706622754324186389594112106),(1076,1139541005302095902),(1077,684627416971264024),(1078,1103448437078818872),(1079,12953551008),(1080,1049455275437293762),(1081,1094477526070509718),(1082,43525498965730549813264398),(1083,1094477526070542490),(1084,5111783770481550995749568011313199),(1086,896281202939060246),(1087,1139547611231781084),(1088,544997683829071889),(1089,14564253830),(1090,62128917250065),(1091,1058457522661277726),(1092,35738087718941),(1093,53332488675353),(1094,1139543212648243401),(1095,544997681681326127),(1096,10402127894),(1097,47830836396057),(1098,1094498968359362743),(1099,68727597850734),(1100,127007620407462),(1101,391845605254864921),(1102,9335169527061703000269),(1103,132506990739649),(1104,1094503917570801798),(1105,1121528813870252208),(1106,869298094524833945),(1107,43432789884945),(1108,32437673631766),(1109,132506923581645),(1110,67078128787503),(1111,67078330368103),(1112,139103993348301),(1113,9335174031210079281335),(1114,508966138500882511),(1115,129207784259723),(1116,4353895520541424082966),(1117,100617260572822),(1118,43432789852177),(1119,1121502421899804825),(1120,4353827965996116664351),(1121,47832447049754),(1122,8966176068551893532811),(1123,1094503917638443208),(1124,132506655146167),(1125,85217989877785),(1126,837770698042949747),(1127,106115221422225),(1128,819734305005379671),(1129,68725987016733),(1130,67078128984143),(1131,53332220174353),(1132,14831853656),(1133,851278747542053002),(1134,842273746773524627),(1135,128108608635078),(1136,15503999174),(1137,138550948356126),(1138,127005875183766),(1139,12282175623),(1140,1139516820946133145),(1141,869297544769020057),(1142,68727396483131),(1143,103366643826845),(1144,1040432681273516046),(1145,136904768684185),(1146,9596821526),(1147,106115557187614),(1148,4464621031976145264719),(1150,127008760971407),(1151,132506722107537),(1152,106114684551321),(1153,8560117965864955469854),(1154,1085497266327126161),(1155,544999332425162777),(1156,9150422813659485626426),(1157,132504104698040),(1158,109413756493959),(1159,34156213174251581658898479),(1160,1139547611097555160),(1161,67077592113239),(1162,67078129066070),(1163,4353827965996116467737),(1165,138555110088899),(1166,1121530463808970968),(1167,9003105615186568749260),(1168,100617193570454),(1169,9335174031210750476482),(1170,9297996761850377150511),(1171,8523413676186859257991),(1172,136904701657304),(1173,1121529913650503896),(1174,23112771333545365937128748874034080569041432600591),(1175,990902980709662867),(1176,1044962122311205058),(1177,1094478076094898330),(1178,139104530301141),(1179,9298280541961001115832),(1180,131956830978078),(1181,9335137998562622144688),(1182,66524816048153),(1183,35737819283481),(1184,101167352135815),(1185,616550965977547790890178445399),(1187,8855256872091256217631),(1188,68723839295536),(1191,67078129016911),(1192,62128917250127),(1193,67078330368087),(1194,136904701575321),(1195,616567590700032047328494035089),(1196,1040432681274515591),(1197,68723839205405),(1198,1085497266527543352),(1199,648566178788532255),(1200,1058449279075721355),(1201,623979815102181690470878797855),(1202,1139540462862344379),(1203,47832447049742),(1204,391856601981771793),(1205,64878568890427),(1206,68727396483179),(1207,9335169527061636006076),(1208,544983389170819097),(1209,55012581810496695578968118),(1210,1139544860908806301),(1211,133056611442766),(1212,136354877882478),(1213,7158129430351393734795),(1214,139104932995265),(1215,64878904459371),(1217,64878904459323),(1218,129758144340138),(1219,1121523865061171353),(1220,139104932790485),(1221,47830836387854),(1222,67077927714903),(1223,1089974476467519658),(1224,9335151511563212128460),(1225,76473745668182069678317762),(1226,85217990074399),(1227,9187564043226314244290),(1228,10133692442),(1229,103366643630131),(1230,72846340916443688849703106),(1231,9335169527061367455961),(1232,1085494518957547718),(1233,132506990485703),(1234,132506990485680),(1235,139104396075216),(1236,139104596238397),(1237,136904768684225),(1238,136905372827793),(1239,1040455772226904199),(1240,138554573152451),(1241,15906463915),(1242,136904768684215),(1243,1094477526137757862),(1244,9335137998015349522633),(1245,8633995072433034772634),(1246,68725986951197),(1247,121509458231453),(1248,1085473625417711761),(1249,138554573168861),(1250,9298240006267967611082),(1251,62128917282895),(1252,1121502422705299632),(1253,1139544862318362829),(1254,8929061901822569136274),(1255,76171513943029441339637846),(1256,10402127886),(1257,7158165463547868733606),(1258,14563418192),(1259,1044962122311344322),(1260,9187564045975428014168),(1261,136904701575351),(1262,14564253847),(1263,1121515617918664857),(1264,76473598085222827482857642),(1265,66498373094883523647758358),(1266,76473745654662473696542925),(1267,544971292731105297),(1268,138554908754137),(1269,299614738177190715562981187615),(1270,9298280542513307263160),(1272,1134992872366891056),(1273,1121523865061171383),(1274,8634067133876504051850),(1275,614076294640049961814511648864),(1276,116009685147786),(1277,5050904354019283375148526912004127),(1278,128655075172406),(1279,846779546028163211),(1280,770176012641493006),(1281,1116992771334193239),(1282,8929305124236772114542),(1283,1058448728716075162),(1284,8523269561548874842287),(1285,106114684526745),(1286,563012083009585200),(1287,53332153073689),(1288,62126769537041),(1289,837769594638655542),(1291,43433863667738),(1292,62126769537071),(1294,122105197422654854925770786),(1295,7969822186296669536401),(1296,819708464401399825),(1297,1139547607473037458),(1298,106113610752145),(1299,8117513259409926774801),(1300,126456051916854),(1301,133605831155925),(1302,792729752825897095),(1303,1094478076094660755),(1304,70727547518295753685360750),(1305,1058449279075868826),(1306,553976293230895118),(1307,1094503917571219669),(1308,8633913992245169733770),(1309,1085463728604979342),(1310,76472675500278829288685715),(1311,14564335713),(1312,127558852821167),(1313,14564253839),(1314,8966176092743431454914),(1315,73450582312183234219262006),(1316,127005405601962),(1317,103366643761299),(1318,824257146489102432),(1320,1049400842966925360),(1321,114912589840528),(1322,873796744135131270),(1323,8966135548799832473746),(1324,8929066404873044705419),(1325,563012080190840849),(1326,1040432681274695830),(1327,752166012648308758),(1328,8670987639222433071242),(1329,1040450824424702118),(1330,139103052611612),(1331,1139547611231740088),(1332,9150449851749722759216),(1334,6862837375892594237487),(1335,1089935988392550430),(1336,508942495712141337),(1337,127008760782983),(1339,132506788487198),(1340,52779712503830),(1341,1121528813870399654),(1342,36876591452328371157786674),(1343,1121528814205796553),(1344,9335174031210683580598),(1345,129207784546474),(1346,396364601467789343),(1347,102265051004955),(1348,9664061455),(1349,1080966175620202523),(1350,432393948578234423),(1351,1134992874514612302),(1352,136905574121649),(1353,1135039063265132714),(1354,105557411618831),(1355,7158183480145401471146),(1356,1139547061408858300),(1357,824256600088977543),(1358,1135043461848514738),(1359,7158178970498392998043),(1360,53332488609809),(1361,127008760971398),(1362,1094503917571063974),(1363,1035933472713662528),(1364,1094503917638443174),(1365,12416573610),(1366,544988887064895505),(1367,101716571013262),(1368,6715047236228562149407),(1369,4169459600052776476686),(1370,563003285037096977),(1371,1139543212648366256),(1372,8929070911221920907410),(1373,1139547611231781052),(1374,33249260505578484384784401),(1375,819711762869313590),(1376,53198639723788536736989320),(1377,819707914578419743),(1378,1058470170803527855),(1379,129205167136943),(1380,136902151110816),(1381,63229301448791),(1382,1139544862251368636),(1383,1040455770549117063),(1384,96768768483463),(1386,1080917242789093406),(1387,96768768532615),(1388,6494042126903478927446),(1389,1139540461520175292),(1390,136905573728423),(1391,1135044011536875687),(1392,100617059246103),(1393,101715094200350),(1394,8634116660276386717862),(1395,128655344214191),(1396,134705611301043),(1397,1139516821147680944),(1398,136905574121665),(1399,1121528814205984944),(1400,1139532212565377168),(1401,9335174030111037694146),(1402,1139547607875936432),(1403,16644243545),(1404,1094503917571219657),(1405,136904701657263),(1406,1040455770481934478),(1407,1139543209829425336),(1408,83569393999950),(1409,106115154436256),(1410,133049162055739),(1411,4501501003276294422551),(1412,132506722107567),(1413,53332286881817),(1414,1053925882802675799),(1415,1089954680358510679),(1416,96768768655499),(1417,1089973376754573478),(1418,1080983214090739742),(1419,129208119345182),(1420,129200267509790),(1421,15637799054),(1422,1135044011470176432),(1423,127555698098265),(1424,128658095595687),(1425,58639839069350577686372486),(1426,6715317436811363737627),(1427,53332219772945),(1428,136351656657006),(1430,626472924403067052012930138306),(1431,1139543212648358064),(1433,14564303000),(1434,9150688559029829476539),(1435,73146875099735434166681735),(1436,702604426782957590),(1437,8855274910680699101198),(1438,702640713217220636),(1439,1053944579198673062),(1440,139104126623791),(1441,133049095143527),(1442,1135033558256771143),(1443,101167351849095),(1444,680108420825276486),(1445,299617156988200271334299263014),(1446,79172421288017),(1447,792729752824963094),(1448,1062978719843827886),(1449,129758144053387),(1450,97318524026966),(1451,2821381866605841831118887063113263618724585537),(1452,4353927030893529260054),(1453,76471494773528679961788472),(1455,100617126535307),(1456,1139544859566686396),(1457,130302598029450),(1458,878304191180750906),(1459,846779546229465235),(1460,9335137998014611202235),(1461,8892389116999019921579),(1462,76171477315285562806436023),(1463,8670811983992216232071),(1464,66526426882078),(1465,1094477526137757873),(1466,1089950282312196177),(1467,100617126535338),(1468,5132066195496350269391147968618526),(1469,8670843516337842946223),(1470,123615100178952994481725446),(1471,563012082338488349),(1473,102816283967627),(1474,1080899648723738654),(1475,127001982623774),(1476,132503433502890),(1477,9335173933342403190814),(1478,1094478076094898346),(1479,1094477526137757831),(1480,1080911193931391023),(1481,13087424542),(1483,869292045667369112),(1484,1121524414548639938),(1485,648580475258601502),(1486,9298262511619103187123),(1487,824254950485901447),(1488,1049434931854622862),(1490,9187451427393683931302),(1491,842270998262898835),(1492,842274297670353043),(1493,8670987630975357599883),(1494,648580472037040158),(1495,1040432681274720431),(1496,127005942538390),(1497,127008761110662),(1498,75262753561001015309910150),(1499,7449468958),(1500,11677851678),(1501,1058472918978617519),(1502,1058470166910853254),(1503,56630687883294),(1504,66526963794007),(1505,1135044011537268920),(1506,1135044011537260737),(1508,101167352111254),(1509,100617059246230),(1510,96768768688263),(1511,1085473624813813895),(1512,837755297832624142),(1513,1035927975088218151),(1514,128658296397871),(1515,391845606865494045),(1516,1139547611097211064),(1517,1139547611231748280),(1518,614076294787898654868755570719),(1519,131948845121615),(1520,128655343706227),(1521,100065758928919),(1522,517946396499173398),(1523,1121523315305423032),(1524,102264782405655),(1525,9150620988537844391975),(1526,131951059804248),(1527,4353823445353052291103),(1528,770176012641493030),(1529,1010194739574902038924224159782),(1530,35738154885145),(1531,4908798741332790028943873743904799),(1532,136904701575361),(1533,355810761995763743),(1534,67078128984111),(1535,67078128926767),(1536,391856601981902879),(1537,131951059804252),(1538,25840603807761),(1539,6442901527),(1540,76473524293741833975365777),(1541,16241319991),(1542,4612194984015730008111),(1543,1099011913835569335),(1544,463918595744325646),(1545,96768768458887),(1546,47282154250255),(1548,67078129066091),(1549,837769592087986223),(1550,123315045737123898500644930),(1553,28110440184364141633593373),(1554,9335174030108419891345),(1555,1116958681439920143),(1556,1094499511604994134),(1557,1139543212648366273),(1558,1602473784304346536324238242103311),(1559,9150404794861318774800),(1560,1049400842832846927),(1561,702630267856855126),(1562,1053911040201179222),(1563,9335174031210683621558),(1564,1139547057717362845),(1565,1121530463808970936),(1566,1121528813870252207),(1567,1121529913650503855),(1568,133049028108374),(1569,15704383574),(1570,6752197464743073595478),(1571,702608824829468699),(1572,977328953398583327),(1573,9187564028380759654553),(1574,16308363294),(1575,1089999215412052151),(1576,127008761061542),(1577,126451287154774),(1578,1121523314500059289),(1579,189339732067391340742765311617420338082134862290493487),(1580,1116998272918667324),(1581,47282154364943),(1582,5131870571351940295169354716643375),(1583,828762948695744526),(1584,2810231486197280904761944737219688371057254465),(1585,842267147891458078),(1586,63229099958319),(1587,76170997470230224758325387),(1588,68727396458543),(1590,8855256863844516618294),(1591,129206240559238),(1592,41874576552913639922248701828848861280),(1593,1089999760603856926),(1594,85217453137951),(1596,64877025058838),(1597,806192165813674015),(1598,2776769487505366396161118875128032103122985007),(1599,1080990366084055158),(1600,83018429882399),(1602,133053121749079),(1603,133056611459195),(1604,9298023807094353117340),(1605,8929278100441863897222),(1606,9298280541961001042096),(1607,9298280541961001042065),(1609,95662813470742),(1610,292187098531859826960205537327),(1611,76170997470230226033410202),(1612,136903694819512),(1614,9187451442788793073848),(1615,329424737984135064402324169455852446933023),(1616,702630267856855070),(1617,9335043372387341443119),(1618,11745239175),(1619,139097952608303),(1620,783674169220325407),(1621,596749969867399327837711622175),(1622,6789226075718760652831),(1623,105564793733142),(1624,16107036779),(1625,9298275991628773335127),(1626,67078128525342),(1627,549486988597059631),(1628,36574359938868021761269782),(1629,133049296576598),(1631,42041886137346903697870897539344359455),(1633,42041886147257980278398594361118285855),(1635,1134971984666017851),(1636,35737886433309),(1637,1134971984665862174),(1638,626472921266449429668131430447),(1639,9335173933341664993310),(1641,32437673631758),(1642,355816809309659165),(1643,2810232847160027030531192353794734096623460383),(1644,6862580640477063012383),(1645,36876296218839403909603342),(1647,2821383225408267905558118531930312808889442335),(1648,1139547611231822008),(1649,9334989346784066486350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b40458b631359 0x1fe450242c580fe 0x1ba428384bd09be 0xb140058c2518fa) (w 0xa7c50c80350372 0x7b413c827f04d6 0x7c05089d1195a 0x119c024823d0fc2)) (q (w 0x13c01f82c100e6 0x25b437940a180de 0x319c6598c610342 0x32b40f6800f10b2) (w 0x119c02487e1003e 0x28402f81570582 0x55e01f804f00de 0x55c11083c70b85))) (q (q (w 0x15320abc04f0142 0x11140cc80550706 0x1f841338a9918ae 0x119c65681ed003e) (w 0x320440241a18582 0x32b40f681a104f3 0x12b20d0c2c108ce 0x32b40f681a104f2)) (q (w 0x55c11c82c108ce 0xfc02480a100be 0x273a050c06f009e 0xa7c50c856f0372) (w 0x55e23386c10506 0x8040d0c1c10461 0x1634612820684f3 0x32b40f6815704f2)))) (q (q (q (w 0x119c06b84c7047a 0x1744342860d0d6a 0x81e611838a82af 0x12cc222897f0d71) (w 0x267c28580f484f3 0xcfc3b882790a1a 0x7b435e8cab006a 0x6e42338685195a)) (q (w 0x7042c681c30d76 0x17440ab86bf040e 0x8e434186b50c1a 0x2842e881570fd2) (w 0x12401f804f00de 0x2494160403f8582 0x1be461863c809f 0x28637684e70cc5))) (q (q (w 0xa9442984fb0d4d 0x1ac20abc2c108ca 0x55c32b863d005a 0x32fa016c03f0026) (w 0x4c1608657194e 0x1ab20abc02d007e 0x7cc3a2820789d6 0x195c08383a90a36)) (q (w 0x4ac02e83cc84f3 0x1aac0e1829f04d6 0x131413c8245184a 0x1a0431e83c5197e) (w 0x12401681570cae 0xb601f80130582 0x55e2628c6d01c5 0x277c167841f09c1))))) (q (q (q (q (w 0xb0463a802c84f3 0x1bb4476866284ff 0x2384645415782ae 0x3415d8a6114ae) (w 0x1c15e82b90016 0xa4409542c5857e 0x4a40598b9885bb 0x1744ef829109c2)) (q (w 0x271c0ab438385ba 0xebc1e183bf04f2 0x91403984670706 0xb04024896304fe) (w 0xfc009802d058a 0x10f4487894682af 0x9ac4fd844b08ce 0xf141e6805d0256))) (q (q (w 0x1744ef80f48257 0x9e60588127006a 0x330c02f82450255 0x12401682c502ae) (w 0xb601f80130582 0x4a202fc23d1895 0x109416780b306da 0x277c14884e109be)) (q (w 0x239c007412b847a 0x4ac085810702af 0x239c3e7427f8d02 0x17416e810b020e) (w 0x124027827f0786 0xf32027c02d007e 0x1e1c627427f847a 0x5d45ed436d89c2)))) (q (q (q (w 0x86c10e81f90707 0x3c02d812701b6 0xf2411e836d11ce 0x8740b980ea81b7) (w 0x7e606d80b1019e 0x214a06dc27901b5 0x337a125c2a50496 0x1f3a13cc58b0382)) (q (w 0x239c06d810b020e 0xf1413f824b04f2 0x12402786570d02 0x8f401f80130582) (w 0x6e4451404f805a 0xa7c2b1832b0ada 0x9cc26080e30a5e 0x343ad875511da))) (q (q (w 0x1cc23380070016 0x28d433440db8582 0xa7c28d8c0309f2 0x17c19d86f701c6) (w 0x36c160807308ce 0x4a4058800e80bf 0x217437b829f04d6 0xb7402d83170626)) (q (w 0x1d44160805f0786 0xb7202dc0db11ce 0x16c095805d0786 0x16e06d88e70ea2) (w 0x239c3a8823d03f1 0x27441d6405f84fe 0xf1402f82bd0576 0xb4027807300b6)))))) (q (q (q (q (q (w 0xfc00982c10092 0x4c43c82c0805b 0x16e543806e809f 0x306c6668cd30b89) (w 0xb04027805b00e6 0x13e016803f0026 0x335a02dccd30af5 0x195c2ea86b109ce)) (q (w 0xa7c414866280df 0x19a42e382831432 0x4ae11e80db0582 0x6e42738c8d0dd9) (w 0x1ef44f88cd71432 0x1bc23380db0256 0x2f42037c23d0582 0x6842e340db88ce))) (q (q (w 0x804303865d0b0a 0x112c14785128257 0x16a0d0c27f0782 0x36c09587c10382) (w 0x131c16080d71512 0x6840058b6480b7 0x171c11881c30cc6 0x131c06b86070cba)) (q (w 0x2cea06dc2c10402 0x2984347412b8386 0x68415f800b0576 0x24b429d84ed0256) (w 0x329c06d87c10386 0x8f400f806f00b6 0xb04024802d009e 0x18d2016c03f0026)))) (q (q (q (w 0x6945f7404f99b2 0x18f4357822912ce 0x1cc663405b88ce 0x193a037c05b12ce) (w 0x13c02d806f11da 0x16e39880130582 0x1aba037cca71945 0x36e066881f1046)) (q (w 0xa72095c69b10cd 0x13b4095822916b2 0x6e40e1851b09d6 0x36e4af80cd01b6) (w 0x192422288450a25 0x2ca427689510c8e 0x302432341a18ee6 0x254c27584ed0c96))) (q (q (w 0x70c0e086490b06 0x18f416281a10372 0xf1403780db0c9a 0x1cc400982c1009e) (w 0x13e1608bdd00b6 0x287425180cb0269 0x40407f87790346 0x9cc4a481a30266)) (q (w 0x9c4532851280b7 0x6e4597406f84d6 0x1ac45a0806f053e 0x1a9435786a700b6) (w 0xa9432b867f0c16 0xb04233846510a6 0x13e41e8405b8026 0x22b2037c29f115a))))) (q (q (q (q (w 0x1bc1da838509fa 0x23fa037c38d070a 0x198c24e84cd081a 0xcd419985110b0a) (w 0xf441ea83af0656 0xe1414f866904d6 0x181c329865d00de 0xa140ff84d08197)) (q (w 0x197430381150532 0x133206dc1bb070a 0x12042a5840d06be 0xf441ea832b065a) (w 0xe341c2822d143a 0x36c08ac29d0372 0x1bc06581c30cc6 0x197432b877f0cce))) (q (q (w 0xa7a037c6070ca6 0x32e039851b146a 0x2e404340db8582 0xccc2cc86eb103e) (w 0x36c071832b066a 0x21e16086af00e6 0x146c27584ed0255 0x70c0dc88ed0de6)) (q (w 0x36e16081c10b32 0xcac095c4170901 0x1bac06d872901c6 0x1cc04381b90386) (w 0x21e160806f0d5e 0x19fc0de80c716b1 0x9b40a687630c16 0x1a9430584b704de)))) (q (q (q (w 0xb0406582c1053e 0x12dc47640cb896e 0x1aa41c08ce281b7 0x254c27584ed0d5a) (w 0x1aac2c580db0d62 0x7040e181b90d02 0x1a7408a86ec81b7 0x70c25b86150daa)) (q (w 0xddc16983e881c7 0x15441dd835b06be 0x15a41ea83d1065a 0x287429285270a92) (w 0x70c1c284b7045a 0x45614e838d0376 0x183c3088c090c25 0x1a320a6c6090afe))) (q (q (w 0x1b3a0d0c69110ae 0x68408a86d110ae 0x13b427380e3029a 0x36c4f5895309d6) (w 0x32c0dc81c30382 0x16c0378087070a 0xfc009802d009e 0x80c5fd402d8582)) (q (w 0x6a41288132807f 0x301c40f404f8a2e 0x1e3c3ac405b8d46 0x1b0c364895903da) (w 0x22b43f084c1097a 0xb0402d8641047a 0x1acc01686a304d6 0xb0202dc02d0d96))))))) (q (q (q (q (q (q (w 0x1be01686b31586 0x7b43ac825917ed 0x1f845118cad11ce 0x21e16086a3047a) (w 0x32b40f68c9f1285 0x163c04380310eb2 0x8f43f086b30a52 0x1bc16086a308ce)) (q (w 0x16c01686cb0092 0x16e5ff82c08063 0x3a037c99504c9 0x16a043c78f1282) (w 0xb43598031096e 0x1b345118c388063 0x30043208a4d03d6 0x1a8c35982c104ca))) (q (q (w 0x8e462f405b821a 0x1d4c5588a4d0197 0xc412386b300b6 0xb0401686a300e6) (w 0xb455882c080b7 0x226088808881b7 0x7c043875903da 0x70c15082210fc2)) (q (w 0x1b12071c6890d8e 0x1b2454c84e9088a 0x34445d411583da 0x9943c7810f0eb2) (w 0x1b344a180e3022a 0x38e2e985170506 0x99c27481930d89 0x1d640f681110d92)))) (q (q (q (w 0x1a243f0801f010e 0x12406d80e31036 0x10e206dc2c1005a 0x9fc36282f90892) (w 0x7b436686c909d2 0x1d64656825b149a 0xb0411e87e1003e 0x97c64440e38d12)) (q (w 0x45628a8c7104ba 0x96c0f68c5d0d91 0x239c3f08759195a 0x38c36581150472) (w 0x16c06d826b1562 0x1acc16080490d46 0x2ffa018c031005a 0x163a02dc2c1005a))) (q (q (w 0x70c0e086c712ae 0x1b3206dc6890372 0x9c413985d300be 0x1b0c36480db053e) (w 0x16c3bb84c1097a 0x196c3518ab10d12 0xb0401686b30062 0x30242c7405b8092)) (q (w 0x6e40e181c10d8e 0x1cc02740db8d12 0x1b3406d86a3009f 0x1b1427586c909ce) (w 0xf7c5d940db89da 0x196c06d805a81c7 0xb601682c10062 0xc60bf81710809))))) (q (q (q (q (w 0x17c202dc9d71251 0x36e2f985e7196e 0x16fc0868bf104cd 0x18042f8846712b6) (w 0x5361228364822b 0x2e1c2fb81530229 0x17a42f3860101b6 0x144a06dc02d0bca)) (q (w 0x456233839f16f2 0x17f20d0c8230bfd 0x29c07541a389d2 0xd404881f70146) (w 0x68408a8265048a 0x17c42f285ef1512 0x246016804900c6 0x119c0d081151069))) (q (q (w 0x179c04885e70be2 0x1592048c02d0bca 0x1ada051c007001a 0x277c4324115870a) (w 0x6862528abb0892 0xb406d80910bd1 0x36e63485f88123 0x7b42fe41a58c02)) (q (w 0x17cc2f784bd010e 0x32d20dec23d0fc2 0x1f842f780870f76 0x36a0dec1bd047a) (w 0x36e30081bd0f02 0x43413281eb02ad 0x234c2df80db12c2 0x17bc30085ff070a)))) (q (q (q (w 0x1afa0abc1bd0be6 0x29ba0dec8591882 0x7b424541f983da 0x7fc63285fc83ff) (w 0x15820ffc5f30bf2 0x1f84511801f0f12 0x33c2b0401f847a 0x7b40c988bb01a2)) (q (w 0x243c2f84203971a 0x10f443484450bf6 0x7fc00f82031532 0x12401685e502ae) (w 0x7e01680910bd2 0x17cc262896d0c01 0x2462fc84610bce 0x333c2ff8b570be1))) (q (q (w 0x2ee20abc5f30122 0x10340a641ff805a 0x17dc0a982d307f2 0x17c426285ef0042) (w 0x8b612287a4829b 0x8b2118c4471209 0x8c42f7824b93be 0xd6404e4251805a)) (q (w 0x1204195833f059e 0x17c42fb84d3081a 0x32d428b84e3170e 0x2762ff8229070a) (w 0x178c2f7860104a2 0x179c2f984c50bda 0x7042be81570462 0xb42f281c30bf6)))))) (q (q (q (q (q (w 0xcfc56d42518372 0x55c12881e3088a 0x17a42f785fb0afa 0x7c0e081c30372) (w 0x1b820abc02d0bca 0x134a128c6ed09ca 0x325212cc229070a 0x138c65a425d898a)) (q (w 0x36c10185fd097a 0x17942f985e90c02 0x7e206dc157005a 0x7e62fc848b08c2) (w 0x7e410184451531 0x17a42fd8ccf0f02 0x17940ab80db0386 0x25b200fc01f005a))) (q (q (w 0x116c28d40db88b6 0x5120fcc4c502af 0x91401a808b08e2 0x17dc60880631512) (w 0x138c5c385bf0bfa 0x17c419981f912b6 0x131406d85f90bde 0x103c58c41458c02)) (q (w 0x8a41c284d3112e 0x240c1e741f9898a 0x5142f8817702f6 0x36c2fc81f90bfe) (w 0x18042f285fb08b6 0xcd460840db898a 0x7e62be8a89028b 0x146c271814d0bf9)))) (q (q (q (w 0x13140d28601029b 0x76c0fc41a58be6 0x17c428d8b870bee 0x18042f281ff034a) (w 0x17cc2f380db098a 0xa6a06dc049005a 0x9ac06d85ff0452 0x53206dc02d0bce)) (q (w 0x179c262860103fe 0x70c2fd80910be6 0x36c0dc802d0bca 0x17ec2be8231013a) (w 0x6e40e181c10122 0x179c30084c501b6 0x17cc2f785e30bda 0x24600f802d0bca))) (q (q (w 0x1aba04ec6fd024d 0x1b0206dc63d0452 0x130c31f414d8eda 0x17fa01dc03b0d6e) (w 0x2d8a0d2c5e70ad6 0x11fc04a8093008e 0x333c13581a483ff 0x7c01685e5108a)) (q (w 0x106c26e40918122 0x7c1358b84834b 0x862101c02d0bca 0x13741c9816f173a) (w 0x8f4210822d06ca 0xb404885ef0406 0x139463182688407 0x119c28d86010f76))))) (q (q (q (q (w 0x1f8408685610be2 0x234c2df823911ce 0x17cc2ff83850c02 0x24401685e50406) (w 0xd438e81fe8407 0x70c0e085fb0afa 0x17fc1c2829f0372 0xa2c13585f31716)) (q (w 0x12401685e50406 0x7e01685e9003e 0x17dc2fe8163136d 0x17cc57184c1097a) (w 0x1adc25e86da83ff 0xb40ff42038fba 0xb42f4801f0122 0x2465db8cca803f))) (q (q (w 0x17e427581a10bf9 0x17bc3ea896b0a36 0xe141148b5a8343 0x111449d41ff8bce) (w 0x91c0ff801284db 0x209c2df41ff8bfe 0x6842ff822903fe 0xb42f285e70122)) (q (w 0x2442f241a1803e 0x17a048c01f005a 0x11142fd405f8bde 0x17e42fe8a191576) (w 0x9c428d896b09d6 0x17e123805f0b7e 0x144a00cc3330031 0x642fd844511b2)))) (q (q (q (w 0x842fb85f1070a 0x17ea0ffc5f90bfa 0x7fc0dc81c304da 0x146c27684eb0bf2) (w 0x17bc5db805f0bfe 0x4c024802d0bca 0x2440d0801f048e 0x17dc1eb825c80bf)) (q (w 0x17c42fe80211502 0x146c27684eb0bf2 0x91c0098bb70bce 0xb42f28091003e) (w 0x17e417e85fc8343 0x8f428d84ed09d6 0x2445db85ef0342 0x68601685e5003e))) (q (q (w 0x17ec55b81b90535 0x17dc269840d081e 0x13ac2fc85fd0042 0x179c114851b09da) (w 0x221a0ffc5ff070a 0x1d4410d83ad019e 0x8e44738ae9091a 0x17bc1e28b511056)) (q (w 0x17ec14784450042 0x17dc2f882470032 0x862fc85fd0042 0x7042fd8c090af9) (w 0x17f401081b90386 0x146c27684eb0bf2 0x2edc0d085ff03fe 0x4c01685e50bde)))))))) (q (q (q (q (q (q (q (w 0x17c135801f048e 0x52c24b40218122 0xaec530405f892a 0x248a048c2bf0016) (w 0x129461d85fb08e6 0x62457185ef0a32 0x27620a5c7670f02 0x240c24e84ff087a)) (q (w 0x1e0428a8a771876 0x62626085f715c6 0x9cc0c4852f0bf5 0x17dc2fe814b0c02) (w 0x179400984c1097a 0x8400f8247005a 0x1d0200fc02d0bea 0x8620984451326))) (q (q (w 0x19ba016c03114cd 0x2a542f5863712ce 0x25fa0a5c01f0c36 0x7c30d84650976) (w 0x68654a861a8313 0x70630d8bfd0ce5 0x139432888b30cf9 0x19bc26081c109da)) (q (w 0x19cc0a581890cf2 0x62600f85450cea 0x12d430d846512fd 0x97623288ae83ff) (w 0x13b432881ed0195 0x19e40d085eb04ba 0x62433d814b03fe 0x7c339861b0cea)))) (q (q (q (w 0x12ec5fe861a8197 0x1d5c0c988b68313 0x194411c88e70fc2 0x19e4339818909d6) (w 0x7c065814b07c6 0x1f8431387568313 0x19f42738651171e 0x130428d82fd0343)) (q (w 0x19bc11e84650cd6 0x7fe0a5801f0c36 0x3ca12ec0b90f95 0x1034446874105d6) (w 0x1c2c26682cf0cee 0xd2424a849d0952 0x19ac458825d06ee 0x19b433982d3096a))) (q (q (w 0x22e4339425d870a 0xfec10e426d8cda 0x9741eb826d0172 0x19cc16984b508ca) (w 0x8e40d083850cda 0x12d433880490382 0x32c0c481ff0cf6 0x7c30d814b0ce6)) (q (w 0x52a024c01f0cde 0x2a542f5804911e2 0x194200fc01f0c36 0x8e400f404989d6) (w 0x13b4371401f8296 0x17da065cbe10cca 0x1ae20a5c5f303f2 0x261a0c4c6bd09d2))))) (q (q (q (q (w 0x13a437341a193da 0xe1416983ea8383 0x97606585ca83ff 0x97612e8c85006d) (w 0x9be144823f0551 0x191c2fc89670d71 0x321425f863e84f3 0x9e4274851b04ff)) (q (w 0x7c137813d1512 0x97612e82c110a6 0x191c37384bf0f7d 0x214c12e897f10a6) (w 0xa1c1b1425d8582 0x97613f825c84f3 0xb0435e8c010bf9 0x97612e86ad0c96))) (q (q (w 0x1b9c370897d0dc9 0xa6611f8aea84ff 0x17a14dc23f15fd 0x33542ec42c5894a) (w 0xb7633086a90bf2 0x17a217ec7330a59 0x13b4189c63512ce 0x2af42c9431785ba)) (q (w 0x2af42c2432d8dae 0xcb619684ed0cbe 0xd6e32b84ed0d51 0x9742a282c505f9) (w 0x8fc47442fd8582 0x17e45eb85d886bf 0x32e21b1c6610c8e 0x199c2f48381819a)))) (q (q (q (w 0xd8c27686350cbe 0xdc1af835b0e66 0x9742a282c505fa 0x1cc429642c5803e) (w 0xd8e11f874e85fb 0x7c17e824314cd 0xb16162825d0582 0x5ec17ec16f0809)) (q (w 0xe4611f82ad0717 0xece33384ed0dc9 0xe141d982430f0d 0x13b42f443b586fe) (w 0x2a2418b43b78bf2 0xd7c1608a25062f 0xeec09e83168777 0x7c162835f006e))) (q (q (w 0x1a460842c58582 0x1aa436b85930d72 0x2fac0a9811486bf 0x52c1ea877317f6) (w 0x4545e981aa822b 0xcec1608a8910a6 0xa6c57584cb0372 0x974162826f027a)) (q (w 0x123c1c54115803e 0x2bac08a848b159a 0x974162829b0512 0x2eb42fd4115803e) (w 0x7c11f81148297 0xa6e3a7801e822b 0x1982162c01f047e 0x234c59e43bb89ce)))))) (q (q (q (q (q (w 0x242a1dfc3d502aa 0x45412181390526 0xda1e1c01f058a 0x4e409e83c31966) (w 0xf0e08a801f058a 0x1d221e3c0fd114d 0xd7c2e584ed09ca 0xa5c01d81d70676)) (q (w 0x30342cd435f8582 0x28821e4c5850b26 0xedc1e4837b019a 0xb04429851b04a2) (w 0xdfc20482d111a2 0x255420d816f07ae 0xdc1af8a250722 0xf0c12182a9117e))) (q (q (w 0x19a21afc01f022a 0xa4a1e4c4ed09ca 0x7c12182a906be 0xda407a435f822a) (w 0x3aa1b4c4b106e2 0x3a1b8c0f513ba 0xc6402b82cf05aa 0x48c27b8499074e)) (q (w 0x2cc058811d024a 0x17c2a2840906e2 0xd1403d83690552 0x75c0bc817b02de) (w 0x240448d8197089a 0x48e00f823f003e 0x49631a84ed0c8d 0x289416083170b95)))) (q (q (q (w 0x7c01b87310246 0x4541e1835f04ba 0x214c18b851a8247 0x4e409e803711a2) (w 0x48e160801f0246 0x1cc40cbcc350d81 0x7640008b1d062f 0xb04429801f058a)) (q (w 0x261a162c123022a 0x5ec19d835f93aa 0xc5a1b4c90103ae 0x240413c81d71966) (w 0x48c162836910a6 0xda600f82c1022a 0xdc62fc84e50c01 0x1aec2e885030d71))) (q (q (w 0x90c153826b029a 0x214c18b8853032e 0x53412986ba8487 0xcec0cb82430372) (w 0xda409c813d0002 0x7c08a8123058a 0x1cd208ac2c110a6 0x334a091c58f00d2)) (q (w 0x4f42e985f51512 0x12e429642438272 0x8fc0bd8bdb0d96 0x196c121890109da) (w 0x131435942538d8a 0x1b1c12986cd07da 0x7c32d824306c6 0x1904362825d0582))))) (q (q (q (q (w 0x1bd419b4243822a 0x1b343518a250b1e 0xd8c363801f04de 0x1b141608853003e) (w 0x4d2121c243022a 0x4542fa8641180e 0x7c121813d1512 0x435941158582)) (q (w 0x94e11a874e8487 0x17e42c983c70bb1 0x1dfa12ec6610d52 0x2212137c52d0e6a) (w 0x198c2c28659076a 0x2a2412e826f09da 0x5ec0b78b1317b6 0xab40dc8253144a))) (q (q (w 0x60a129c23511d2 0x58c472841701ba 0x25f4429897881bb 0x8d4160825301ba) (w 0x1962162c115003e 0xb142768657065a 0x4f412e885301ba 0x8d447482c104a6)) (q (w 0x7c0ec801f022a 0xb164ea836c84bb 0x146c3c0845111c9 0xed41ea431792f2) (w 0xc5c06584ed0cb2 0xcec16282dd10a6 0x94c09e8a8904ba 0x7c11a88e90582)))) (q (q (q (w 0x4f44e04253822a 0xb161298b1c84bb 0xb0442980dd12f1 0x94c16e82c50792) (w 0x45411a82ad0272 0x7c0ec82c1003e 0xb16186801e81bb 0x17ea18bc1350bf1)) (q (w 0x9ba196c601141a 0x2a2418b83c906be 0x5ec0b7821d0172 0xb0409c82ad0372) (w 0x198a137c33b046a 0x8740a787fd14da 0xc5e544814b08a2 0xc5c19684510acd))) (q (q (w 0xb744298a890676 0x7c08a823504de 0xb0412980dd058a 0x2db40de819681bb) (w 0x8d41568001163a 0xb044298aff03b2 0x37400f8115046a 0xa240688bb4832f)) (q (w 0x159c129c2350fc2 0x1a3c04381ed12de 0x2bac0dc87e110a6 0xa24154813d1512) (w 0x7b44b7426f846a 0xa243f0808704a6 0x13a466d4087846a 0x1a145c988950146))))))) (q (q (q (q (q (q (w 0x21c15f82bd0016 0x2a2419d87e110a6 0x8d414482a9027a 0x4f4544856704de) (w 0xa2457582a90372 0x45411a82c110a6 0x28e0cb80dd003e 0x1b042e88b7f0d41)) (q (w 0xab400082538d76 0x94a137c23511d6 0x5bc4db81a11966 0x8d4475830d02f6) (w 0x3740cb80a304de 0x17d2051c01f022a 0x37609c85d3078e 0x37415681b90e69))) (q (q (w 0x8d412e858f00d2 0x68612182ac832f 0x196c57f81d9046a 0x7c11a82c1032e) (w 0x3742c741978d8a 0x8d4156813d01bb 0xc3409142438d46 0x7c32d82430372)) (q (w 0xb0408a86a30d8a 0x2bac0d041238146 0x46c10c41a1803e 0xc34154828902de) (w 0x87208dc01f046a 0x4043824382de 0x48c0d086b30236 0x28c34486a3032e)))) (q (q (q (w 0x21e00f8115046a 0x7a051cc110bad 0xf7c2ee4115944a 0x146c05184eb0722) (w 0x16fc54480370292 0x46e27585fc8147 0xdc669890307a9 0xcec15280a31512)) (q (w 0x28e156817b11d2 0x18d42f48967006d 0x17c2051ca890146 0x2a24051812397a2) (w 0xb0414d8087022a 0x17d2051c01f11d2 0x28942c7806919a6 0x28c351865b0ba6))) (q (q (w 0x1a600f82c111d2 0x28e32789670c01 0x28c18988d111d9 0xa9401b8a251512) (w 0x1a414d801f0582 0xa9422180368147 0x1b3432d84e70c82 0xb0414d80690146)) (q (w 0x14c24683ac80d3 0xd0c0ca882b113a 0x78c4d284330ee2 0x2d444be809105b6) (w 0x13ac58c4091888a 0x28e2f885e903f2 0x4f401b88d10a35 0x2c9431a4115803e))))) (q (q (q (q (w 0x4e405189670266 0xdc160813d1512 0x1a400f8087022a 0x28c23381228147) (w 0x1a409e8a890272 0x196a051c01f0582 0x28c06ec6a301ba 0x1a600f8069027a)) (q (w 0x28e27584e70de1 0x28c33484e30cc9 0x174c1e3858e8147 0x456351865b0bea) (w 0x1a600f823f00d1 0x48e14381390555 0x51a0a4c685126d 0x11602280990192))) (q (q (w 0x1b043508ab50b19 0x4091830d0ba2 0x43598299055a 0x76411f8299055a) (w 0x1b02091c069003e 0x51e00085d1137a 0x3ac079836b09ed 0x4d407b80b904d2)) (q (w 0xab40dc8a010266 0x8fc15282ad02f2 0x8fc475833b028e 0x23dc144830d1512) (w 0x5e424886b282f3 0x1a409182c111ee 0x17ca0bcc01f061a 0x17ec2ff857d1102)))) (q (q (q (w 0xeac0748510832b 0xe844c78263073e 0xb0454482a51402 0xcec0a382a70372) (w 0xc340bc82a911d6 0x21c0348123047e 0xd3435940e9803e 0xaa407486410bea)) (q (w 0x1a411f830d02f2 0x1a60438427003e 0x86c4a080cf001d 0x161407e857a81d3) (w 0x1962091ca8b038a 0x244c2fb4147988e 0x4d415285f30f76 0x86458980b901c6))) (q (q (w 0xab40ec816f043a 0x239c11a8139051a 0x6520bcc30d1512 0x37c1b68195826a) (w 0x65e544821d0172 0xa94544814b0355 0x2a2409181328343 0x65c0a781ab0342)) (q (w 0x37415282931512 0xc3411a82ad0122 0x1a416081790526 0x17fa048c01f010e) (w 0x17c42fd85f70032 0x6608a8a89026a 0x2c4c05c80e317b6 0x7640bd816f043a)))))) (q (q (q (q (q (w 0x5e414980910372 0xc344738235010e 0x24600f80690582 0x37c07189870031) (w 0x5bc10e8b130172 0xa9c0dc81d902f6 0xb0404882a9114a 0xc344738235010e)) (q (w 0x1af200cc01f00d2 0x44435f88c50aa6 0x1acc3a681490772 0xab400085d10d82) (w 0x23ac3f088e703b2 0x246144826b046a 0x64c5a9845300ad 0x2444d8800f0222))) (q (q (w 0x8d43f08c6f0512 0x2a240ca405791ce 0x18b43f288848123 0x1d62048c0910b02) (w 0x1aca044c0910112 0x261c044800104a6 0x26dc10e80b901be 0xa9c0ec817b02de)) (q (w 0x1f8447580570552 0x239c186807b0032 0x7c0438069046a 0x6611d81a48003) (w 0x58c20d8bdb1625 0x189459c8656803f 0x33542d240578182 0x402b859d0b5a)))) (q (q (q (w 0x51c50b4057833e 0x2c4a02bc0570d42 0x78c2838175123e 0x764144847f0902) (w 0x15e144805680d3 0x1ee1548b97054d 0x15e0cf800100ae 0x15a043c2d30db1)) (q (w 0x1df435340578466 0xa945a0846508ce 0x2460d185f88113 0x17c203dc00100f5) (w 0x1c7403440dd95aa 0x764156813f0f4e 0xe3c119807b01ba 0x402b859f0bfe))) (q (q (w 0x2c541b64069833e 0x1ec47b806917b2 0x67c02b85f10466 0x144c418870680af) (w 0xf4c1bf83af09c2 0x7640bd833b07aa 0xaa4153813b0372 0xa340cf80010466)) (q (w 0x19ba02bc08900ae 0x17ac2d3866d0c4a 0x67c000805700d3 0x1ee38185bc80af) (w 0xf44044cc330d81 0x16b4543889281bb 0x3284312859c81bf 0x67c000807b0772))))) (q (q (q (q (w 0x173c1dc86b080f7 0x3741e8807b0247 0x1bb41dc85da80f7 0x16f41c386c081bb) (w 0x5265808a8e828f 0x5e62ce8b7f0b6d 0xe1c35d8089138d 0x1d0a0bcc14702f2)) (q (w 0x4ec564419583b2 0xcac0ca419783ae 0x6860cb83d517da 0x2e409a8b0b0b3d) (w 0xdfc4f98175043a 0x8cc0cf80010342 0x11420d0c1971512 0x5d409d821d1512))) (q (q (w 0x8cc0ec8481055a 0x68457b83d50656 0xab20d1c19f0002 0x2fb20d2c1d70276) (w 0x2bdc11981a50346 0x68e0cf80010342 0x6940d18b270af9 0x40d08af70466)) (q (w 0x65406e41a1833e 0xf441ea83330656 0x6840cf80010292 0x2c0421081788293) (w 0x67c0008149163e 0x1ea0a4c1a10466 0x67c0008af70342 0xe1c2d9407b8292)))) (q (q (q (w 0x1aec25b86ea8293 0x1aac38886a682f3 0x1a20cac5ad0d5e 0x15c03d819f0002) (w 0x1a61e483ba80af 0x1e1c51584250731 0x13b4331407b97b6 0x11145a841a18dc2)) (q (w 0x69601188728347 0x70664381c10de1 0x1a61e480690dcd 0x7e632f84ed0dad) (w 0x1b6a11ac4210305 0x1bba129c4b3096a 0x12cc2cc426f8976 0xcd42cb42998b2e))) (q (q (w 0x9bc36e429b8d5a 0x12cc375425384a6 0x12ec36c426f8dd2 0x81432c42c58dd2) (w 0x90e1218aea840b 0x76416dc4170fe5 0xc4e582865885bb 0x1b0218bc16318a1)) (q (w 0xa5c02b432d89c6 0x5541dc8b3c852f 0x16dc1c386ba866f 0xd7e58686b8869b) (w 0xd8e36c84c10d75 0xda62d283870cb1 0x1bda1b5c3b90aa5 0x8042954391833e))))))))) (q (q (q (q (q (q (q (q (w 0xed60538b668743 0x1faa1ddc4c517dd 0x12e412c43c3896e 0xf1e25c880a84b3) (w 0xc121b6c23b06d9 0x8ec00f430588ce 0xf2625a84d2803f 0x12521e6c97d126d)) (q (w 0xb2c1a343cf87be 0xfa65df85f6868f 0xfb632f82d30cad 0xfe62cb84eb0b09) (w 0x16e41fdc4eb0b49 0x1acc4c585b0886b 0x16d427685a4888f 0x114e15e8494889b))) (q (q (w 0x1a0a230c9090cb1 0xe242da447198f2 0x56c3c944738d72 0x128e0f5800e8923) (w 0x12b632c83850cb5 0x1bec36c84630d55 0x17ec44d85da8963 0x1f1c50444bb8b6e)) (q (w 0x314c35c44f782d2 0x1b0c23186a289f3 0x13f623186b089f7 0x1ac427fc0671315) (w 0x1b04300859b0b7a 0x1aec25d86628a07 0x1b341c286c08977 0x149603386ac8a17)))) (q (q (q (w 0x1b7a295c45f0d4d 0x37c2f844fd89fa 0x46e08d85e881bf 0x1b22296c4eb0cbd) (w 0x17d2297c65b09d6 0x13ac331453b9736 0x1aec1c286c68a93 0x13ac333454b8dd6)) (q (w 0x12b22a9c6ef0a9b 0x14bc2a98385160a 0x159e25686668aa7 0x11841d984ed08e5) (w 0x11ce0e582ac88c3 0x196c2b4c4ed0d89 0x15c616884288adf 0x34c00680a51645))) (q (q (w 0x16060e58a088aff 0x1c82298c0750a61 0x1640a045c3845e 0x21ca2e2c093011e) (w 0x1c422e5c1ed0e1a 0x13cc1e845cd845e 0x17560c68b8289e7 0x9922f1c239143d)) (q (w 0x81c32b45e58946 0x181e4a886a6840f 0x1826058813701d5 0x9a2308c191116d) (w 0xa8230ac18f03d6 0x2372237c3d508de 0x186644a80a902b6 0x18b633a84e90cf1))))) (q (q (q (q (w 0x146a319c4eb0cad 0xa2c2f2446f88de 0x182601a86088ca7 0x63c21d82bb001d) (w 0x11742ba46158c2a 0x73c5af46598ac6 0x1a764ff85e48cbb 0x1a9632f84630cad)) (q (w 0x1b5a35acaa70cd9 0x32ec360452b8a56 0x16d427485b88da3 0x1b6c27486d68dab) (w 0x2d1427383ec8deb 0x117423186a88def 0x13b43ad452b8a56 0x2b424d46fb8aea))) (q (q (w 0x139c35840ad8156 0x1c1e0bb81b48e07 0x26d2385c10d0259 0x2fc5f2470d884a) (w 0x9261d082488e33 0x193c2c18a5b0c69 0x199c52d86ea8743 0x3452b47498b32)) (q (w 0xf1a3a7c2bf057a 0x2f9432b475197a6 0x147e28f86368ea7 0x1d6e65884590dc1) (w 0x17aa3b1c0670af5 0x1db62fd857d14b6 0x20523bcc0670b35 0x117c33a477d8456)))) (q (q (q (w 0x118c339477f8cda 0x78441b47818cda 0x1e9621089b48f13 0x1e9e658875b0d51) (w 0x130e35384c30c79 0x52c40c82970bcd 0x11ea0a5c5f70bea 0x117c362430f861e)) (q (w 0x206c52e447b8d46 0x1f0622289a48f7b 0x1f262f883330bf5 0x28b20dfc1bf0a89) (w 0x57c3bd47cb82d6 0x18f453885ac8fab 0x2a5a3f2c66d0d56 0x1fa614e81b904d6))) (q (q (w 0xa823f5c9c70cc5 0x65435147e98fd2 0x63c0e58a96832b 0x5dc26547ef8512) (w 0x1fe609a85f08997 0x1ff649980531719 0x1bba2acc5590d5d 0x193225cc4b9097e)) (q (w 0x12e625c864b0966 0x12fe357845f0dc9 0x20160ad8aab0439 0x85c0078023036d) (w 0x8c5cf480b83d6 0x20c638382c09053 0x26aa419c1b30581 0xafc22948358842)))))) (q (q (q (q (q (w 0x129422582cf08a7 0x9242f3483f90fe 0x21361bc824997c6 0x17c2427c2490269) (w 0x219e350863d0b82 0x21a62cf85c10b45 0x6c243cc0631821 0x30542c6487b82ea)) (q (w 0x2dd40338c109103 0x1af437486ad0db6 0xc9a443c5fd0b2e 0x2824160489d85a2) (w 0x16e2452c2210372 0x229414e48ad87b2 0xf92452c29f1432 0x29740bb85550922))) (q (q (w 0x149629281348aab 0x2954551819107c9 0x1ed452e821901a2 0x1ab403982c102d2) (w 0x80c605864b0d2e 0xdd42fe813500c6 0x302c3258b0f047a 0x1604101485990b2)) (q (w 0x1b2414b82c10d2e 0x302c3258679046e 0x28241014581837a 0x22ce22885fc915f) (w 0x1a5c60588af0c95 0xdfc52884e0915f 0x6e428c833312a2 0x22de35686c9115e)))) (q (q (q (w 0x7542cb80671165 0x22bc35688b70dd2 0x297410148af8bfa 0x8ec605864b115e) (w 0x9d2457cc0b0c96 0x22bc0de48b382ee 0xc00480d2915f 0x23161ea86c8916f)) (q (w 0x23460dc88a30405 0xcac468812b04a5 0xa12129c1b9118a 0x1b2429385510e6a) (w 0xa8414f81fd09e2 0x184c457862f0b02 0x6a20fec6d30d2a 0x146414f81fd033a))) (q (q (w 0x22bc31780730b02 0x148a0cec4450dc6 0x6a404c80170086 0x1cc40f81330356) (w 0x1b4c0ce86f1183a 0x18bc28c86130d2a 0x23143568331115e 0xa0200bc2530d92)) (q (w 0x160414f86130da6 0x9ac28986f1183a 0x1b2434a86d3053e 0xcc400b83af0b02) (w 0x94c36488c50d5a 0x5e2fe86c907a2 0x5c021c8590d79 0x231419986ac802f))))) (q (q (q (q (w 0x10c00b86e90d92 0x10e051851a802f 0x25204cc00912f5 0x39602e812701ca) (w 0x872093c93d0ddd 0x63c0ad82191016 0x14d44228678833b 0x2aac0ce81b90396)) (q (w 0x63c34b849102b6 0x274c0e688868353 0x56c5558b891766 0xf9434b88051052) (w 0xc5c44341fd8352 0x6a41f281cf039a 0x2c3c169891684a7 0x2b3c47386db0b72))) (q (q (w 0x5c34b81eb001e 0xa062fe86ad031a 0x1594067898b0b71 0x6d410f80630046) (w 0xa040ad85fd0d7a 0xf940c686bd04a6 0x22b20d4c1a903fa 0x56c13a81b50472)) (q (w 0x22cc0d485fd0d7a 0x7ac5d341a98352 0x87e0f68b8283fb 0x2542129c10f001d) (w 0x8ec10d4281870e 0xcc60b4840a850b 0x249a293c0570ce1 0xba41cc455182da)))) (q (q (q (w 0xe622c0c00109c2 0x5dc2c046138002 0x1606210847d039e 0x160216bc33f05ad) (w 0x1cc41846958956 0x102436146d380c6 0x1202371c2d105a6 0xb0239ac4211522)) (q (w 0x79c2e04831839e 0x221e5f383e290b3 0x147a456c4130671 0x2dc076451f8a02) (w 0x22ce389868e915f 0x231620983391261 0xf92468c4451659 0x10843d189291222))) (q (q (w 0x23865ea851a91b3 0x2396222871315b5 0x23c626d8af30a19 0x23ee34088d112ed) (w 0x23643d284c30a35 0xf8c25288f08987 0x10840e78ab691e3 0x130c29587270c42)) (q (w 0x2f4c0d344c391b2 0x6e432b818f0c42 0x1ab40c287c109d6 0x145c540882511f6) (w 0x1e94340844511e2 0x25da0d3c4c311b2 0x130c0d388f18646 0x18845e9873a8987))))))) (q (q (q (q (q (q (w 0x195c28b8185031e 0x26d4356843709d6 0x130c355866d084a 0xc8c458868107c2) (w 0xe9421d473b91e2 0x7dc38682ce874b 0x292c1d285110956 0x22c4340826704c6)) (q (w 0xc8c35684eb0cae 0x1c362838864874b 0xe96478873b074a 0x18f4000893f0b59) (w 0x12ac1678425136a 0x219247dc6810a22 0x70c38688fb0a0a 0x1cec1d2818f0c42))) (q (q (w 0x1ab427586571162 0x130c355866d0646 0xc8c1f143a591e2 0x106c3e143a5874a) (w 0x13ac32b818f1492 0x1e8a386c3230d5a 0x1c3638689770836 0x18844ed89550fc9)) (q (w 0xe9626183a50e1a 0x1fa2261c23b0991 0xb7c20144c9831e 0x36c33646219262) (w 0x1cee47e8afc8e1b 0x1f0e3d383df0961 0x16b403180c10ff1 0x1f962f8823d0f6a)))) (q (q (q (w 0x16722a1c2330a85 0x73c5ef47f989fe 0x8744ee84e091e3 0x74c55582ac91f7) (w 0x73c5244903831e 0x3aa484c18f120b 0x19bc01989991036 0x17cc1358287023a)) (q (w 0xce08c810901ee 0x1aea084c6d30269 0x43401b481b911e 0x206040809c9217) (w 0x18c2f9845101d9 0x206e314881a813b 0x5dc04a86230d7e 0x3cc02c8075048a))) (q (q (w 0x18fc34280d5001e 0x2cc01b82790cde 0x4dc01a809d0162 0x2541788150921f) (w 0x5dc0bf86bf1036 0x9c31180f3048a 0x2cc48780770046 0x4dc31f8685013a)) (q (w 0xdc13c866f006a 0x5464ef8a68813b 0xebc35d81db01ca 0xf541e8832b0666) (w 0x19bc35981370d0a 0xdfc485803704f2 0x3ac059839681cb 0x1202075c17f05da))))) (q (q (q (q (w 0x3ac0c180e70102 0x8d2073c035026e 0x70c35d80e7048a 0x188c35080e50372) (w 0x1a1403b8023004a 0xdc13c866f006a 0xcf404a40e79216 0x2cc31440eb80ba)) (q (w 0x1202040c1370102 0x1dac0408235908e 0x3ac4ef86bf0e62 0x9e401a81370d0a) (w 0x2741bf890b006e 0xf441d78a3c8103 0x11bc26884f30d82 0x2c435f87310ed6))) (q (q (w 0x11c02e800f13be 0x19bc35981370d0a 0x39c1bf803704f2 0x3e404086bb013a) (w 0xdfc01a86b3026e 0x3943504081813a 0x20604e80810372 0xcac046805d02a1)) (q (w 0x1acc09b868507aa 0xdc13c866f006a 0x1daa04ec1b90102 0x396337872109c2) (w 0x5dc0bd8623013a 0x27601b8279039a 0x274073c71d0125 0x20401a86b3026e)))) (q (q (q (w 0x1aec0ed80e6813b 0xd43598137013a 0x1bfc094409d8102 0x24c195829d04d6) (w 0x4dc07a822102ee 0x9e433780350d66 0xdfc040890b006e 0xb7c01740e7813a)) (q (w 0x16402e800f059e 0x3640bb81710116 0x2c40598035026e 0x60c02e8870805f) (w 0x394311408b8116 0xa404581cd02f6 0x1aec01780f301aa 0x9e409b86850c52))) (q (q (w 0xdfc0408035006e 0x39c05880b3013a 0xb3c01582f0805f 0x16402e80f3001e) (w 0x24c046817702f6 0x39c05980b1005e 0x1a14040809d06fe 0x1a82017c035026e)) (q (w 0xdbc05b4059938e 0xb2c17388ae80bb 0x1ae426286468103 0x137424784048117) (w 0x16ba04ec17702de 0xfc150402f805e 0xfe2f9863f0d42 0xd9202cc0590d65)))))) (q (q (q (q (q (w 0x9ac5ed8265013a 0x276150829f0442 0x1aec1e9832b1879 0xb04398803b00b2) (w 0x22202cc6b3007e 0x274110810d17b6 0x1cd2044c4130542 0x27625287a3147e)) (q (w 0x1acc02c86850111 0x302c01d80370e62 0x28343cf40898c7e 0x11d421e887f029a) (w 0x1a8419983af0a32 0x18fc605803b0e62 0x1acc02c80890d76 0xb6201fc03f0582))) (q (q (w 0x290c3ec4059804e 0x2260af87d517f2 0x275c24786030915 0x10fc24e84270d0a) (w 0x145434283cd0d76 0xec5fc80370112 0x18fc6058bdb029a 0x19bc398824109ba)) (q (w 0xec20d803f0113 0x275c5fc40b38e62 0x2cc35c83df0836 0xec342803f0cde) (w 0xfe31f8c0b0e62 0x302c34283df00b5 0xec398841b0c7e 0x106c342805a8167)))) (q (q (q (w 0x19bc58e8b9080b7 0x106c0dc8bf90f46 0x1aec0e1808881b3 0x106c0dc86130fc6) (w 0xb0405980d90116 0x1cc431f8c0b007e 0x27416d40898076 0x2bb433781c30d76)) (q (w 0x302c04484a70d66 0x106c01f81b90c7e 0x2cc160803b0e62 0x53458e87f08113) (w 0x6d401388830f46 0x1f5404583d7030a 0x30fc57d8a491642 0x145428c841b0112))) (q (q (w 0x18fc60587310076 0x1a8201fc03f0372 0x1c1a044c249103e 0x2f6c045c2e100b2) (w 0x1f5411286c10f46 0x2ce35c841b02be 0x30dc06cc18f1525 0xdc01f80b307be)) (q (w 0xf7c02d40b388d2 0xa244b686c080b7 0x39450c866e81cb 0x188c22d805b0d72) (w 0xdc01f826b0166 0x13940ac86c08167 0x11a402d851b0d72 0x30a457d82c080b7))))) (q (q (q (q (w 0x2cc01f805b08b6 0x2ce01f896c80b7 0x1154072c03f0a35 0x1b0435c84e501cf) (w 0x8fc42785f281d7 0x72c3ec8aeb00c6 0x122a079c03702be 0x16bc115883703c2)) (q (w 0xa2435f803f0c7e 0x3cc2f98001006e 0x1632079c0eb00b6 0x43c0e4874d0f96) (w 0x1cec24782650542 0x2b3440b818d02be 0x3e623487210582 0x188a0a8c6850fd1))) (q (q (w 0x3e40a881598e42 0x18c44e840881f3 0x57c52481b702f6 0xdc40980f882a3) (w 0x3cc3b5866f01d6 0xe2c57540eb80b6 0x16ba018c3df0062 0x78441b80f38002)) (q (w 0xc601883df153a 0x19ba07cc3a90935 0x18fc2f98031111e 0x3ac02d86bf007e) (w 0x3ca018c623006e 0x1afc31f80310456 0x3144524403180b6 0x3ce0c7805b82be)))) (q (q (q (w 0xdc07583df0062 0x19bc3b587e88063 0x63c5498a810fde 0x3ae23480370d0a) (w 0x1aca178ca690cdd 0xbc4270837f110a 0x72c0bb817b0b1a 0x2ca1b7c1b9039a)) (q (w 0x1b0401886b708ae 0x1afa059c0eb0d72 0x2bd41108acd10b6 0xfc01b8aeb0512) (w 0x2154566438b88d2 0x1dac207881308d2 0xe2c337803f0d7e 0x1adc075836f0166))) (q (q (w 0xe0c0d8438b8062 0x1e74566825b1556 0x7241784383894a 0xe0c1c543a98cde) (w 0x11a4075836f0166 0xcc2d740b3806e 0x98c135829517ea 0x2f6c26e848f140e)) (q (w 0x72c0bd866f0752 0x18fc0e6858d1556 0xc40598545031e 0x2a7c5034033806e) (w 0xfda075c685031e 0x123c075436f88ae 0xdbc20786bf15ba 0x6c40a783d70d6e)))))))) (q (q (q (q (q (q (w 0x5c401f8545031e 0x15140c780330362 0xce01880370166 0x188c059cc5b0be5) (w 0xdbe4ef878681d7 0x20621c1c1890a35 0x188c31f866f0386 0x4f440485f28717)) (q (w 0x3ac31f838b119e 0x18fc0a980eb10ea 0x1efa075c62308b6 0xc435e845b007e) (w 0xe2e31180eb0d6e 0x1b041448a01131d 0x163444081c50716 0xdc018862308b6))) (q (q (w 0x222018c0eb0d6e 0x188c01888cf027a 0x89c01740318be6 0x2bc0fb402f8ba2) (w 0x449f85ae8113 0xc433781c30c7e 0x8840ac40318c46 0x61c09a40af8062)) (q (w 0x19bc018823f0492 0x2062018c5f3015e 0x10f445a40af9102 0x61e01986bc81d7) (w 0xbdc3ca41c58062 0x221c1f0438b8892 0x278426f43a9886e 0x63c1c589df0752)))) (q (q (q (w 0x1a1422c851b0312 0x8842428031007e 0x18fc11385af0ed6 0x30621d4c0370cde) (w 0x1a821f0c6b90312 0x1b4448a43a98752 0x714242803f0752 0x4cc03187168753)) (q (w 0xf8434284c8880b 0x19bc0e284850752 0x71601b8031007e 0x61c35c84e901cd) (w 0xcc01840e78062 0x2a4c5dd83e28067 0xcc4c7818f0512 0x11a40e280e7031e))) (q (q (w 0x2092018c0370062 0x14e41c18033831e 0x1aec01986b9007e 0x162073c0370062) (w 0x4ac0da840705be 0x146a0c3c41702be 0xea601f81c589f2 0x104c34289d71239)) (q (w 0x21844cb43e18d7e 0x10fe35f868509ae 0xf8421f89e90bc1 0xc435d86bf01ce) (w 0x6e40e982f087c3 0xbc601886bb098e 0x10fe01b818f1492 0xf8421f82f105b5))))) (q (q (q (q (w 0xb6e07380310d76 0x74c0c788030fe5 0xab40418bbc85e3 0x2f3c55584810fe6) (w 0xf860e9887b0366 0xa1c2e8836b0d65 0xbc411082a704d6 0xdc01f81d307c2)) (q (w 0xbc636080310d76 0xdae01b818f0751 0xdac43d84c90fe5 0xc435d80370d0a) (w 0xea6263876b0cde 0x19bc1d481b91045 0x1b4435e863f05e2 0xc92178c2db01ce))) (q (q (w 0xcac17986a10f9a 0x2c7424080630876 0xc435d887b0366 0xea40c781c48753) (w 0xdc01f8b550753 0xb6c07386d10062 0xda178c2f10d7e 0x127c35f803f0752)) (q (w 0xb6c17881cf0d82 0xc435d80e70da2 0x24241f140e78d7a 0x39c1f280310d76) (w 0x1bf446c40e7806e 0x1d0422285131532 0x21141f283e3082e 0x2cbc0dc866f0d0a)))) (q (q (q (w 0xf941f180310d76 0x25f41448a9885b7 0xf9401b844505b6 0x163216dc0310d76) (w 0x200431142f193ce 0xfc07382db0da2 0xa84141802e85b7 0x2002017c63f053e)) (q (w 0xa0e0738623007e 0xc142c682d71019 0x2da4289866f04d6 0x11143118685006e) (w 0xb5e0c280310d76 0x18a43598aa10b19 0x1a8416b83af077a 0xa0c0c486d1104a))) (q (q (w 0x39c01886bb0d0a 0x269c368428385b6 0xfc28d80310d76 0x188c35084670506) (w 0x1a84233838301ce 0x39e0738623007e 0xa0e3598af707a9 0x8fc4be84810656)) (q (w 0xa240ec82a702fe 0xb5e01886bb006e 0xb6e42583a30931 0x1f8c19a80ed0505) (w 0x1dc4359805d0286 0x6c2c686a1078a 0x1d3456b8c1300ee 0x1f40e78a97031a)))))) (q (q (q (q (q (w 0x20200dc6850a22 0xeb203ec2eb0286 0x2b6403e40818e4a 0x2bdc040810d021e) (w 0x120431484d105fe 0x112c28282cf0846 0x634254849d0d7e 0x1a140e78a97031e)) (q (w 0x1dac00d81cf1276 0xdc073803f0d0a 0x6e01886bb05ae 0x1f643286fd0e69) (w 0x1a1400d84a504aa 0x6e07380310d76 0x206210809d0d65 0x4cc09a80c916f9))) (q (q (w 0x39c040880c813b 0x1aec13582d70cde 0xbc200dc01b0062 0x206342895d0c52) (w 0x16340dc86290901 0xb3c21189e70542 0x1dac040844b0193 0x1a1425284a90d7e)) (q (w 0x39c01886bb0c7e 0x6c31182d70cde 0xc5434280c88103 0xef4311850f0a22) (w 0x1f435f40c98a22 0x8a406440ed8d0a 0x19bc409851101da 0x18fc01886bb05ae)))) (q (q (q (w 0x884670876a8193 0xc435d80810192 0x6e00d82d701ce 0xc435d84211019) (w 0x14dc29e40818cde 0xfdc04d818b07ba 0x26e0a98209041a 0x2fca040c26b0101)) (q (w 0xfc341860d013a 0x119420680e7090a 0x1aec20b86b702a6 0x22042f9863f0062) (w 0x1acc57b88d2813b 0x6c360809d027a 0x7640bf82ad0842 0x174463480310d76))) (q (q (w 0x1b0401f8081050e 0x712040c0370036 0xc435d803f082e 0x6c36084e5084e) (w 0x3266348622813b 0x21ec0c7809d0d71 0x1aec04082c1039e 0x2a5a040c0370062)) (q (w 0x20401b868506d6 0x27601886bb082e 0x1adc04e82770c45 0x27601886bb082e) (w 0x188c62c827d0135 0x145c27286b916f6 0xa9c337876b013a 0x1a1420b817f0d6e))))) (w 0x121401f82470c7e 0x1aec00d86c101ce 0x20420680370062 0x2060bd803104ae)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(8,8295777898883607280199393268129810),(9,12886425686),(11,16241320050),(12,136905574113463),(13,16980033622),(15,1139547610426065079),(16,76473745668184818658894018),(22,1139547611231740130),(23,6715267933501494140976),(24,12214739030),(25,9335137998015013806255),(27,12483739734),(29,15436529783),(31,12214788182),(33,1135040159487541358),(34,144292186425721043604700185687782081126423),(36,864793391291850816),(37,13624279181),(39,4538254858941926596639),(43,100611824025647),(44,13423403151),(45,127008761045162),(46,121506505072786),(47,1099011914909302966),(52,138554170097787),(53,1121530462466408600),(55,6936818042707483484191),(61,9335174031210079256728),(62,1121530463808889026),(64,15637856342),(67,8855473044873370263623),(68,133055068422323),(69,977390532962934950),(72,133056611442718),(76,873795096478441611),(79,282270278373146871828672757766),(80,1135039059975954544),(81,138554706968699),(86,133605830647955),(87,5313126211272661401647),(89,5771747343),(94,1012654900665982928595003260938),(98,1089995916877168823),(100,783695062558924886),(101,133056611958907),(108,9298240006267967332527),(109,1116992768381034553),(110,9298239962829606887517),(111,837755302799138894),(113,1094503917570941062),(114,100063746310230),(115,16241836118),(116,7158165463548002771082),(117,1067415241073893455),(121,1058472921193210031),(124,133605830836379),(125,17044376502283),(129,1053900589001482255),(132,833257195830501398),(137,95665699864655),(138,102265051545696),(139,1135007169910759478),(141,133053390217246),(144,136904835448943),(145,1134992874514653262),(146,1053944579600900150),(147,9150674994346286612505),(149,132506654998704),(162,3800466176182080118798),(163,1134990677303369817),(164,8486186877131357364311),(165,72544035548425552950181902),(166,138550679928951),(168,8523183985454473674831),(170,1134986279256858705),(171,67078129066031),(172,783688463341330488),(178,6862981522973755818122),(188,136355548946544),(195,1085494518957342895),(196,133056611442774),(202,9150666050924544901176),(203,136902150955153),(206,71031550081334360990408842),(208,1080992565912625264),(209,9335137998015013798062),(210,8965959893569615552647),(211,9335174030111171870798),(212,133053189316722),(222,16644980855),(223,1121530463339176129),(224,138554707361915),(241,1139543212648169648),(242,136355885326525),(244,133605830877331),(252,1053968769125146726),(254,842273747041968275),(255,36573806509518714615291935),(257,16242229367),(258,128655343706198),(259,133053390217294),(271,1094477526070542475),(274,68727396507755),(278,136905372663961),(280,1085496716571312273),(282,72845455270016133739774008),(289,9334921798841802350742),(292,12215058455),(293,1121528812058198169),(295,8892326058356624605360),(296,1135039063197180016),(297,873801142450077830),(298,1139547611231649980),(300,4464580493531110973495),(302,1085473625417654417),(310,69520318709038622393761814),(311,1117025764601946224),(314,1089973376754573487),(316,106115422724249),(317,9150233632238432018462),(319,8633945489401927565418),(320,508960090045931545),(322,136901480038550),(331,106115153797167),(332,1117025758159495184),(333,1089950282312065105),(337,8855256863844986380342),(338,16107036719),(347,508963937799503889),(352,1425454),(354,1090003066655006832),(364,13423403142),(365,76473561196214090435281051),(366,1135039612953878721),(369,74960115971429628450824223),(370,72846525446946367144100034),(372,136903225057464),(378,1486246156249423882),(382,127558852821169),(383,128656552321162),(384,14832836705),(390,12953264273),(391,1085497268139434189),(393,133053390217302),(395,127008761110705),(397,8929066404872709161106),(401,139104933011672),(406,138546720432214),(407,9003105606937009897651),(408,1040455772025577647),(411,9297861653862831333457),(412,15571148995),(413,131951059804241),(418,16107839632),(419,14295900304),(421,128656552321195),(422,1080947480969617497),(423,1522279351851835410),(425,990909029567119507),(427,133055135768722),(429,128655343706190),(431,128653061865561),(433,131956831346800),(434,76171514199765411928932528),(436,837753100084912186),(438,1139547609419432119),(439,76473745663660875314561177),(440,138554169581598),(448,299617156619206834268322324511),(453,1139539912099848367),(454,66526963687497),(456,1080969473349263407),(464,76169189644251362562154550),(466,9335174016364390080590),(473,1117021362931589240),(474,103366643605651),(475,128655343706142),(477,391843957598109727),(479,1134992877668802648),(481,544999332425170969),(483,544983387358937113),(484,544992736429408312),(486,1121528811387101368),(487,1099011915513651410),(492,78620920111129),(493,106114617417881),(497,16242229475),(498,16242262243),(499,62870636513462784874889232),(500,126449676247070),(501,396364600662482975),(502,1035930174715650106),(504,508966136890122288),(508,1089973374069727248),(509,837753101829955608),(510,8597223194669492920498),(511,119309226336310),(514,8670811983992215298074),(520,436896997308817433),(532,4353868498392762802201),(538,1089973374606598168),(544,9298244509318174605513),(545,67077591982135),(547,83569326415886),(550,1053944577587634200),(552,10133692430),(553,16376553667),(560,9150639005137525235801),(566,1139543209359646895),(567,36876591438807675395645496),(568,7919394838),(569,106115221545120),(571,788223404418801720),(572,15906709713),(573,15704383584),(581,1053945679448522926),(584,1058448729051627695),(592,7718396007),(593,7158178974346951868550),(598,102262702284858),(599,102814740168782),(600,16108011631),(604,136355683680375),(605,1080966175620530288),(607,136355146301551),(609,1121502972125511855),(612,8670843515787280916536),(613,139104933011633),(631,15053101678128404447290),(635,1040432681274704047),(637,15435948128),(638,138553901154415),(639,391856600371109905),(640,1116992773347090489),(641,138548666826876),(644,134706416558269),(645,138546787590233),(654,14351864145614343323654),(655,1116998272919207993),(656,1747451634491162658),(657,15089733908562725388294),(658,1089933784066998289),(659,105565397712943),(660,35738154819601),(661,15705358447),(662,1035930177131929702),(663,133053390217312),(664,1058442681200550027),(665,1139547061341741273),(666,846779546028261515),(669,79172421222430),(671,8633895939908206583822),(672,783706608773414958),(673,106115490046127),(674,15705358563),(675,19608425380136932850978873927885439042),(676,1080966173405634672),(677,136355548889177),(678,1116994970424639603),(679,124804368777350),(680,1040455771018903687),(681,1117025760978100313),(682,8929264566005965119638),(684,1135043461780512846),(685,563016478237351991),(687,131957100691567),(688,80273610948638),(689,1035908187906162790),(690,1089951383434608754),(691,136351924822074),(692,128651115626555),(693,66524816048183),(694,1080944184179867760),(695,128655343706208),(696,7342335619424583933977),(697,1116972981198831736),(698,1053922586415644778),(699,657604719695413264),(703,6936818041062578905222),(704,1121528814205829329),(720,1139516821147631786),(736,391843957598208031),(737,544997681681260569),(738,515041091275998237371667669128),(741,133603213631638),(742,4464621029226963279897),(746,102816284008587),(752,1121528813870317752),(753,7969817682697042165905),(754,58639839069354975732777094),(771,1035890043548082264),(772,6789108968389319221393),(776,129207784300683),(777,119311240331438),(778,581900129672843494267743715462),(780,8966135536155247370387),(784,1044962122311278786),(786,391856601444900889),(787,1094503914618151051),(788,1085484072456175761),(789,9335137998014409965762),(790,1089999765570019392),(792,76473524203656097062863002),(793,102262836715598),(809,626456299680560257235109888134),(812,8634112134683976319087),(814,132503433502859),(842,9335174032310597943505),(846,58639839069354977142194310),(850,126456320352314),(858,126456722677824),(873,833257195830501391),(874,1089999762885664792),(881,8560036900521772703815),(890,1089999768120156262),(891,9298194943326745714759),(892,508960089509019718),(893,8633913976300372017275),(894,121510599205058),(895,14831853648),(896,131956831797359),(897,138546720129083),(898,1117019159009239136),(899,101716570980494),(900,1094503917638443206),(901,8117414171977022865548),(902,1116998272918601785),(903,12282380438),(904,4464621029226963206169),(905,15839617219),(906,119311240405195),(907,1058448728514674830),(908,4243016880121228550169),(909,828762948495417479),(910,14026547288),(911,76473524293741835720483018),(913,1058439924568932382),(915,15435948079),(916,16644882551),(917,100617059180686),(918,1058466872805515403),(919,136351656632407),(920,16644489335),(921,136354878374007),(922,136905574195408),(923,66526963753040),(924,8965991420966902775942),(925,127008761045158),(926,1085474175173714095),(927,30238650343438),(928,1139543212648366288),(929,136905372598448),(930,1139547611231568050),(931,1139543212648317130),(932,74962256091011093334261825),(933,1121530463808848073),(934,80273610948694),(935,133603750527158),(936,569507428660571313970983854105),(937,6862706752261812838422),(938,1134987379708313724),(939,864771402066083904),(940,80273610948704),(941,131957099716687),(942,1040432131049119914),(943,138555109113975),(944,136351656632398),(945,5756032712776511356943),(946,105565331054656),(947,12214788126),(948,819735405792378934),(950,8855301925682266202142),(951,1040432131183337622),(952,139103053611202),(953,136351656386614),(954,1116998272918749241),(955,16643973216),(956,9297807599670978142223),(957,136904701427878),(958,69823804902845401920643094),(959,128655746261056),(960,126456723005504),(961,136351656632350),(962,16107036702),(963,1139547611231617208),(964,6604465833934066016281),(965,136903694680231),(966,1139516821147631770),(967,103366643826827),(968,100617059221646),(969,1058448728581857446),(971,136351656632416),(972,133053792837696),(973,128651250065504),(974,1139547611231699122),(976,9298280537558256320614),(977,1139547611231748312),(978,136905372663991),(979,16108044399),(980,132506654916783),(981,1094477525197996179),(982,131948911706126),(983,495439944173666318),(984,131957099716638),(985,1044962120432017583),(986,1040432130981970062),(987,15435948062),(988,15704383518),(989,1135007723424800798),(990,8523220017002955939900),(991,68727396524142),(992,1139543212648112304),(993,133606770761839),(994,105564794118208),(995,15503745190),(996,131947905556510),(997,1040428282691068039),(998,15435948118),(999,80273610948686),(1000,139104932995102),(1001,842269899086766219),(1002,136904701427887),(1003,133056611369071),(1004,106114617491598),(1005,106115154436238),(1006,16241320039),(1007,1035930179346415643),(1008,842274297670213779),(1009,132505715417264),(1010,616563961856321683957622693966),(1011,4612231017210057261081),(1013,8855274878243764297786),(1014,1085494517279621265),(1017,1135039612953886896),(1018,1135039612953501872),(1019,544999333096251417),(1020,47153715167025545888366609),(1021,6567734513308464062525),(1022,1094478076094898315),(1023,8633918497494601515146),(1026,100617059385494),(1027,96768768655375),(1029,480377259277109102104450097290),(1031,11878801468),(1032,806209208243904534),(1033,12684107832),(1034,69823804902845401987997718),(1036,463901001410535438),(1038,4464643554371321651225),(1039,43433863667734),(1040,129207784038539),(1042,1139543212648317098),(1043,35738087784477),(1044,824254950485975175),(1045,1139544862318485724),(1046,864757652734271518),(1047,1116999922856960055),(1048,16174686254),(1049,96768432914478),(1050,136905372664001),(1051,4353683833214512390169),(1052,4353949547791953354774),(1053,79171280035855),(1054,101713214709819),(1055,76473745663681218024734920),(1056,96218408689806),(1057,139102986403949),(1058,12684107824),(1060,842270997188452408),(1062,6715299454850729435218),(1063,100065758928910),(1064,4464643547774184783897),(1065,15704383535),(1067,9335137998011657625688),(1068,4243142982560129671199),(1070,16175169744),(1071,1103501219409182857),(1073,828762948562706567),(1074,16712106200),(1075,100060793077810),(1076,6715299437806151417880),(1077,684627416971264024),(1078,1103448437078818872),(1079,12953551008),(1081,1094477526070509718),(1083,1094477526070542490),(1084,644071377401937999),(1086,896281202939060246),(1087,1139547611231781084),(1088,79170608947215),(1089,14564253830),(1090,62128917250065),(1092,35738087718941),(1093,53332488675353),(1094,1139543212648243401),(1096,10402127894),(1097,47830836396057),(1098,1094498968359362743),(1099,68727597850734),(1100,127007620407462),(1101,391845605254864921),(1103,132506990739649),(1104,1094503917570801798),(1105,1121528813870252208),(1106,8523269560994420498492),(1107,43432789884945),(1108,32437673631766),(1109,132506923581645),(1110,136905372786883),(1112,139103993348301),(1113,15839289450),(1115,10201784459),(1116,4353895520541424082966),(1117,100617260572822),(1118,43432789852177),(1119,1121502421899804825),(1120,4353827965996116664351),(1121,47832447049754),(1122,1121528813870399688),(1123,1094503917638443208),(1124,132506655146167),(1125,85217989877785),(1126,837770698042949747),(1128,76473745654670720637665474),(1129,68725987016733),(1130,67078128984143),(1131,53332220174353),(1133,851278747542053002),(1134,842273746773524627),(1135,128108608635078),(1136,1053968764830138415),(1137,138550948356126),(1138,1139543212648104124),(1139,12282175623),(1140,1139516820946133145),(1141,869297544769020057),(1142,68727396483131),(1143,103366643826845),(1144,797233348761796687),(1145,136904768684185),(1146,9596821526),(1147,106115557187614),(1148,4464621031976145264719),(1149,9187523493234663153830),(1150,127008760971407),(1151,132506722107537),(1152,106114684551321),(1153,8892389095555858817184),(1154,132506654728362),(1155,544999332425162777),(1158,109413756493959),(1160,1139547611097555160),(1161,67077592113239),(1165,138555110088899),(1168,100617193570454),(1169,9335174031210750476482),(1172,136904701657304),(1173,1121529913650503896),(1175,990902980709662867),(1177,1094478076094898330),(1178,139104530301141),(1180,131956830978078),(1182,66524816048153),(1183,35737819283481),(1184,101167352135815),(1188,68723839295536),(1191,67078129016911),(1192,62128917250127),(1193,67078330368087),(1194,136904701575321),(1196,1040432681274515591),(1198,1085497266527543352),(1202,1139540462862344379),(1203,47832447049742),(1204,391856601981771793),(1206,68727396483179),(1207,9335169527061636006076),(1208,544983389170819097),(1209,55012581810496695578968118),(1210,1139544860908806301),(1211,133056611442766),(1212,136354877882478),(1214,139104932995265),(1215,64878904459371),(1217,64878904459323),(1218,129758144340138),(1220,139104932790485),(1221,47830836387854),(1222,67077927714903),(1223,1089974476467519658),(1224,9335151511563212128460),(1226,85217990074399),(1229,103366643630131),(1230,72846340916443688849703106),(1232,1085494518957547718),(1233,132506990485703),(1235,139104396075216),(1236,139104596238397),(1239,1040455772226904199),(1241,15906463915),(1242,136904768684215),(1243,1094477526137757862),(1244,9335137998015349522633),(1245,8633995072433034772634),(1247,121509458231453),(1249,138554573168861),(1250,9298240006267967611082),(1251,62128917282895),(1252,1121502422705299632),(1253,1139544862318362829),(1254,8929061901822569136274),(1257,7158165463547868733606),(1259,1044962122311344322),(1261,136904701575351),(1262,14564253847),(1263,1121515617918664857),(1265,66498373094883523647758358),(1266,76473745654662473696542925),(1274,8634067133876504051850),(1275,614076294640049961814511648864),(1276,116009685147786),(1278,128655075172406),(1281,1116992771334193239),(1283,1058448728716075162),(1285,106114684526745),(1287,53332153073689),(1288,62126769537041),(1289,837769594638655542),(1292,62126769537071),(1299,8117513259409926774801),(1300,126456051916854),(1303,1094478076094660755),(1304,70727547518295753685360750),(1305,1058449279075868826),(1307,1094503917571219669),(1308,8633913992245169733770),(1309,1085463728604979342),(1312,127558852821167),(1314,8966176092743431454914),(1315,73450582312183234219262006),(1316,127005405601962),(1318,824257146489102432),(1321,114912589840528),(1322,873796744135131270),(1323,8966135548799832473746),(1324,8929066404873044705419),(1325,563012080190840849),(1326,1040432681274695830),(1327,752166012648308758),(1329,1040450824424702118),(1336,508942495712141337),(1337,127008760782983),(1340,52779712503830),(1341,1121528813870399654),(1342,36876591452328371157786674),(1343,1121528814205796553),(1344,9335174031210683580598),(1345,129207784546474),(1346,396364601467789343),(1347,102265051004955),(1348,9664061455),(1349,1080966175620202523),(1350,432393948578234423),(1354,105557411618831),(1355,7158183480145401471146),(1356,1139547061408858300),(1357,824256600088977543),(1359,7158178970498392998043),(1360,53332488609809),(1361,127008760971398),(1362,1094503917571063974),(1364,1094503917638443174),(1365,12416573610),(1366,544988887064895505),(1367,101716571013262),(1369,4169459600052776476686),(1371,1139543212648366256),(1372,8929070911221920907410),(1373,1139547611231781052),(1375,819711762869313590),(1376,53198639723788536736989320),(1378,1058470170803527855),(1379,129205167136943),(1381,63229301448791),(1383,1040455770549117063),(1384,96768768483463),(1386,1080917242789093406),(1387,96768768532615),(1390,136905573728423),(1391,1135044011536875687),(1392,100617059246103),(1394,8634116660276386717862),(1395,128655344214191),(1397,1139516821147680944),(1398,136905574121665),(1399,1121528814205984944),(1400,1139532212565377168),(1402,1139547607875936432),(1403,16644243545),(1404,1094503917571219657),(1405,136904701657263),(1406,1040455770481934478),(1408,83569393999950),(1409,106115154436256),(1411,4501501003276294422551),(1412,132506722107567),(1415,1089954680358510679),(1416,96768768655499),(1419,129208119345182),(1421,15637799054),(1422,1135044011470176432),(1424,128658095595687),(1425,58639839069350577686372486),(1428,136351656657006),(1431,1139543212648358064),(1433,14564303000),(1434,9150688559029829476539),(1435,73146875099735434166681735),(1438,702640713217220636),(1439,1053944579198673062),(1440,139104126623791),(1441,133049095143527),(1442,1135033558256771143),(1443,101167351849095),(1444,680108420825276486),(1445,299617156988200271334299263014),(1446,79172421288017),(1447,792729752824963094),(1449,129758144053387),(1450,97318524026966),(1455,100617126535307),(1456,1139544859566686396),(1457,130302598029450),(1461,8892389116999019921579),(1463,8670811983992216232071),(1464,66526426882078),(1465,1094477526137757873),(1467,100617126535338),(1469,8670843516337842946223),(1476,132503433502890),(1478,1094478076094898346),(1479,1094477526137757831),(1488,1049434931854622862),(1490,9187451427393683931302),(1492,842274297670353043),(1493,8670987630975357599883),(1495,1040432681274720431),(1496,127005942538390),(1497,127008761110662),(1501,1058472918978617519),(1504,66526963794007),(1505,1135044011537268920),(1506,1135044011537260737),(1508,101167352111254),(1509,100617059246230),(1510,96768768688263),(1513,1035927975088218151),(1514,128658296397871),(1517,1139547611231748280),(1521,100065758928919),(1522,517946396499173398),(1524,102264782405655),(1526,131951059804248),(1530,35738154885145),(1536,391856601981902879),(1538,25840603807761),(1539,6442901527),(1543,1099011913835569335),(1544,463918595744325646),(1555,1116958681439920143),(1557,1139543212648366273),(1558,1602473784304346536324238242103311),(1559,9150404794861318774800),(1560,1049400842832846927),(1563,9335174031210683621558),(1564,1139547057717362845),(1567,1121529913650503855),(1569,15704383574),(1570,6752197464743073595478),(1572,977328953398583327),(1574,16308363294),(1578,1121523314500059289),(1591,129206240559238),(1593,1089999760603856926),(1597,806192165813674015),(1599,1080990366084055158),(1600,83018429882399),(1603,133056611459195),(1607,9298280541961001042065),(1609,95662813470742),(1611,76170997470230226033410202),(1612,136903694819512),(1614,9187451442788793073848),(1616,702630267856855070),(1618,11745239175),(1619,139097952608303),(1620,783674169220325407),(1623,105564793733142),(1625,9298275991628773335127),(1628,36574359938868021761269782),(1636,35737886433309),(1641,32437673631758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32404dc03116a9 0x1ae401f801b0d82 0x1adc1ef82fc807f 0xfe01f808101ce) (w 0x188c01f81db015d 0x1aec31f81b90136 0xbc440403f8062 0x18fc00d86c11032)) (q (w 0x6b40228324805f 0x3942728133026a 0x2cc240832b0be6 0x183401781bb0d42) (w 0x1aec01b82470d06 0x20400d86c10062 0x18fc0a98465007e 0xa9c1208af6805f))) (q (q (w 0xee42e882871416 0x120419583d307aa 0x1b04017866f0d66 0xdc01886bb0036) (w 0x1882017c03f0102 0x120434287f307be 0x20401f802f0d6e 0xc435d80e70036)) (q (w 0x9a40828294805f 0x20c39c874d1206 0x2dec240853102ba 0x1fcc0c781b30362) (w 0x1a14073801b0102 0x188c01886bb007e 0x1e2022c037005e 0xeb204cc1b30132)))) (q (q (q (w 0x14424986b30dfe 0x26450387391042 0x9402284810656 0x1fcc0c781b10366) (w 0x1a14073801b0102 0x188c01f80310d76 0x16200dc037005e 0x2c843d481b51132)) (q (w 0xc6088856c805f 0x274a01bc55f0a35 0x56c0e5803f8466 0x11da02cc693008b) (w 0x19dc5e4815b0442 0x1e9c4bf405980b2 0x1ba402c818f0dc2 0x8ec0ad887304de))) (q (q (w 0x23d438340599792 0x8542fd80b90103 0x26e10c809980b2 0x9a404d81670061) (w 0x19da018c05903fa 0x6c40dc81cb053e 0x1641358031042e 0x6dc026880a8063)) (q (w 0xc41318267042e 0xda018c0590d26 0x96c0c78099175e 0x151444a404d8062) (w 0x63c4db816913f2 0x9bc026409b831a 0x26404d86e909d2 0xc40c786e100b2))))) (q (q (q (q (w 0x15b4067857e809b 0x27602c818d0046 0x9bc0da8317006d 0x26c37484e907ca) (w 0x63c37080590132 0x136018804d013a 0x9bc0268169006d 0x26404d86e909d2)) (q (w 0xc40c786e100b2 0x26c0fe856c8063 0xde04c8059171e 0x1b8401b897f0dd1) (w 0x20a42b6404d8f4e 0x13402c818f03fa 0xdc37486bb097a 0x1362748a7c806f))) (q (q (w 0xb141f18bab0dc2 0x78437480370db2 0x2644db849d0432 0x276c4ee87d4813b) (w 0x6bc03187ac815f 0x2bc04e84dd02f6 0xdc0c680590172 0xc60ad80990062)) (q (w 0xfa01bc7b10a35 0x2d7c2bb800d02b6 0x72c11987db168e 0x2c444318576807f) (w 0x161c422853480b3 0x8640f580590372 0x80c4bf409982b6 0x6743d985930abe)))) (q (q (q (w 0x2642bb80070056 0x165c02c81cf02f6 0x8644db821d03d6 0xa644bf405982b6) (w 0x21cc2aa852b0b2e 0x15fa04cc59315ae 0x2642bb88dd1026 0x8ec0bb818d031e)) (q (w 0x161c11082391556 0xfe0ad803f00b2 0x52a02cc62b034d 0x3f42ee4099826a) (w 0x2ce4a88662813b 0x1c5a064c40d04b1 0x3960c781b302de 0x210a073c0d11889))) (q (q (w 0x20da076c475075e 0x12244834105844e 0x2d8c4c280608287 0x62e37e824e8297) (w 0x70409a8b430bed 0x7b41f184b11756 0x2e2403182170172 0x187a0cec0af031a)) (q (w 0x2b1451841a7958a 0x15942a7807f0377 0x69a03fc5630fba 0x158c03f865908ca) (w 0x153c10b81ed0f8e 0x1fe0f5800f0576 0x196423287170c3d 0x406941a78ac6)))))) (q (q (q (q (q (w 0x6ec104c1eb038b 0x1f1c2b187dd034e 0x7b42b2854f042e 0x1fc0f5800f0576) (w 0x25dc27f86d480ff 0x157c28d80910312 0x1cac0e78203007e 0x1c5c43183e5062e)) (q (w 0x3445a3821703da 0x1b5201fc21300fe 0x2440c481a78c4a 0x4a2106c2c10377) (w 0x18414583c5021a 0xf143854061811a 0x1840a080850516 0x111c2fa406183ae))) (q (q (w 0x1d0414b81de810b 0x236160820d010a 0x25dc14b805903bd 0x184544808d0d46) (w 0x223447040618582 0x262046c1df0582 0x25f416082971076 0x31fa046c203011a)) (q (w 0x60c030808d03b6 0xba41648b47000e 0x10245e1820305da 0x85c05c81ed05da) (w 0x84c01f802b003a 0x1fc06882cb016a 0x1861098c9903d6 0x18ba046c20318e5)))) (q (q (q (w 0x17f42dc86bd0c4a 0x7b410188d48133 0x2d440f85f6816b 0x2d601f82c10172) (w 0x77e2fa80730109 0x17ec2db86250d75 0x26241bf8951041b 0x2542127c8b1059e)) (q (w 0x93c3768257828e 0x18942de41df83be 0x96630086c1049f 0x6ec12c88d103bd) (w 0x26416080b509c6 0x344030803f000e 0x2660f6807f07c6 0x80c04c897711c1))) (q (q (w 0x52c1f340b583da 0x96c145817b0a52 0x2d8426e805704d6 0x234416783410956) (w 0x1c9c3df86b11162 0x2d1c00386a30d5a 0xf8c1098061003a 0x1fc04c81ed0406)) (q (w 0x7601f82c1016a 0x7201fca790be9 0x1fc01582170ef6 0x16f427185b8803b) (w 0x18625e801680af 0x84c03fc4211785 0x164204cc7d103da 0x1942c98597009a))))) (q (q (q (q (w 0x120a026c1db026a 0x217c01c844b067a 0xe60c182ef01c2 0x73c16082030099) (w 0x1e9426e849d0072 0x2e40f681e10842 0x740058003042e 0xf9453d80990426)) (q (w 0x178201cc21703da 0x10e41f182fb0c56 0xe40c98825088a 0x84c00e800b03da) (w 0x1364ef80d28073 0x84c0f6803900fd 0x1fe1a686c68073 0x2c00181110d39))) (q (q (w 0x2e8204cc2c1003a 0x84c0f68bc3033a 0x2d600e818d042e 0x85c00e818d036d) (w 0x144023831881c3 0x134284850701c2 0x73427084dd068a 0xc0f581ed02f6)) (q (w 0x7410980390016 0x11e16080b50132 0x23402388f5035d 0x2bc1f184b11756) (w 0xe410b80b903da 0xe6160801d031a 0x67c00e80030411 0x2d34363401d8072)))) (q (q (q (w 0x8ec10e40398676 0x84456f4047803a 0x4fa023c1ed008e 0x75c00e804d9872) (w 0x415482a70486 0x14614485430466 0x17d410e806508a1 0xa5c0eb816f0b1e)) (q (w 0x150c1604065854e 0x304359406580ca 0xa5c2d885f5007e 0x2e2401fc0010582) (w 0x72c5bb408d84b6 0x293425981568133 0x1b2c36486cd0d8e 0x23404c82c1052e))) (q (q (w 0x1440f6806504b6 0x2360c7843680cb 0x144023823300c9 0x1d6414b854080a3) (w 0x250410d878f076a 0xa5c53c406580a2 0x56c03282c111ee 0x14410d80b90432)) (q (w 0xe6c24a40518466 0x274c389819a80cb 0x56c1198b110362 0x2be02880998396) (w 0x8cc13a845313a5 0x2d628381cb02b6 0x2be02880af0a86 0x8cc13a891b13a5))))))) (q (q (q (q (q (q (w 0x16da070c1cb02b6 0x139c36f414b9316 0x2bc07041578cbe 0x4e406940af80a2) (w 0xa4c431821d001a 0x56c04c8045016a 0x2bc11b85430396 0xfe01f80511606)) (q (w 0x872022c89b0af5 0x940d24099803a 0xa7409885ea815f 0x153c15e8894816b) (w 0x60e1da80e1801e 0x25dc00081a70121 0x104436a419d8582 0x1bd418882d30496))) (q (q (w 0x2bec210848108fa 0x624364864b039e 0x1a5c1f289770352 0x69e06688b8834b) (w 0x192c1c281bb8dea 0x6a40c481870122 0x1bbc1f2851512ee 0x69636481cf034a)) (q (w 0x6940cec19d0311 0x1bd443c8b1a834b 0xf941228afb09c2 0xe143778b0f06fe) (w 0x1ba4199819d07aa 0x1b240c48977034a 0xccc07689c6834b 0x145c37088450d8a)))) (q (q (q (w 0x3b60d284e90382 0xb4416984030de9 0x1b541af80c106f6 0x1454289844b0496) (w 0x13a434781c107ca 0x164a0efc421034a 0xf4c195833511fe 0x77a104c421075e)) (q (w 0x6942748209108a 0x69427480ed0d8a 0xb2c2558b6081db 0x1b141d78bc083bf) (w 0x69427481c10a22 0x8460ea84808413 0x1b842c985b50002 0xccc19a822f081a))) (q (q (w 0xf5426884cd0656 0x13a43728515070a 0x824362849d034a 0x84e0d284e90dca) (w 0x2bd2076c0ed108a 0x19c160859303a2 0x7040d284e900e6 0xfc29f42178196)) (q (w 0x13a40768675042e 0x88c6644217834a 0x25c616851d0a42 0x230c07b826503ee) (w 0x71c4b3806d00e2 0x32c1238af50c5a 0x1b84346860f0d9e 0x191c0e082170372))))) (q (q (q (q (w 0x862038c1a509d2 0x32c0ad85e3003a 0x1c6c34e401d847a 0xdfc00e80b7021a) (w 0x1f8437a82d306f6 0x77c28a823d09ee 0x69427481c10d1e 0x1f2c34e401d8196)) (q (w 0x4c416980f70dea 0x145400e86d50852 0xb04065868f0d8a 0x18b40e485930386) (w 0x1b840dc80711392 0x760d284e9042e 0x3042da823d1791 0x70c160801d0172))) (q (q (w 0x1b8403889c90c5a 0x85c0dc81a509d2 0x1c604c8218803b 0x8e4369898b0da9) (w 0x24407681b913a6 0x6740ad89770312 0x13a4144862d0d1e 0x25e06581c1034a)) (q (w 0xa24316826b17e9 0x25c32381c10196 0x1b9204cc1a509d2 0x18b413580b78ad6) (w 0x191c06581c10512 0x3b60d284e9012e 0x25dc57d81bb0121 0x191c1f285150312)))) (q (q (q (w 0x69427480ed012e 0x13a404c85b50002 0x259c0c440ed834a 0x69427480970c8e) (w 0x6ee58d88f2833b 0x3b41bf80990b6a 0x694274819d00c6 0xa24316826b016e)) (q (w 0x69427480970c8e 0x404880cb0382 0x69427480990b6a 0x26611d8070812f) (w 0x25f400e40b782c2 0x25dc04b81c11532 0x24ba076c0910312 0x9920b0c1f704c2))) (q (q (w 0xc2c4c781611122 0x32c0e0844f0782 0x13a432380cd012e 0x6760c48091034a) (w 0x62404b806f0195 0x2417f41c78122 0x5864c781f702c2 0x71c0b085050411)) (q (w 0x674234844b04fe 0x32c64381c101da 0x6942748647012e 0x131c10940ed8312) (w 0x18b40c48977012e 0x1f437240ed81da 0x32c0b0850501da 0x25c0d284e90d1e)))))) (q (q (q (q (q (w 0x1bc0e0819d0896 0x191c0c480970196 0x1be04881a509d2 0x2a6400e858114fd) (w 0x1f62898771077a 0x25c34781c100de 0x13a4048818912ee 0x1f40e0406f834a)) (q (w 0x6244bb80970d1e 0x1f604881a509d2 0x25c0e0801d12dd 0x76048818912ee) (w 0x6244bb80970425 0x32c03780510c5a 0x1c40b787e280a3 0x77c11d87a5059e))) (q (q (w 0x70400e844b00a2 0x694274868f0196 0x7603e806f012e 0x17e2028c09b0435) (w 0x7142e5406f9126 0x1ffc0048003003a 0x8cc33a407d84be 0x2e3c048c221053a)) (q (w 0x9ac088810f0aea 0x1f600e807d10ee 0x86c0fe81110ae9 0x25e12f801d171e) (w 0x43c2ba80af155d 0x7412f80970222 0x24404d409780fa 0x1f404b85cb10ee)))) (q (q (q (w 0x1ae203ec01d04d6 0x14411c85b500de 0x1f449980f7171a 0x232c2da4051803a) (w 0x60c2fc80d10d72 0x1be00e87fd1266 0x145c0d680730d51 0x1bc439814f030a)) (q (w 0x1f402882c1171a 0x60a028c5f9003a 0x6640fe406f8ffa 0x22542a2854f02d2) (w 0x71203ec01d13f2 0x26dc03e818d0012 0x87c00e8b8f0436 0x2e3c4db821b00fa))) (q (q (w 0xa743ab407d803a 0x9ac08887550512 0x88414480b48123 0x224c2de409784d6) (w 0x139404b83710d82 0x244068807d00a2 0x2e3443b81fd01ee 0x88402884e5003a)) (q (w 0x662048c0b900fa 0xc03e82150e0e 0x25e048801d015e 0x1ecc16c82c913e9) (w 0x2a42a2863102fe 0x1f40c680e10c32 0x7404b806f04be 0x22dc3ff40b58122))))) (q (q (q (q (w 0x1bc048825f016a 0x1f411c801d012e 0x8cc14e867c8123 0x25c037826b0122) (w 0x88402884e5003a 0xe14268405180fa 0x1440b888728123 0x19d2028c07d003a)) (q (w 0x159a03ec65109da 0x131c00983850ad2 0x2d628a8378812f 0x13441d940cb8182) (w 0xd2424c849d094a 0x1a400e85150196 0x4c076c051076e 0x5861108051089a))) (q (q (w 0xfc0b0823b08c1 0xff42a2416180a2 0x740c1cbdb0f3a 0x5860b0805100d2) (w 0x814230822f01d9 0xfc03e83b3089a 0x60a076c05102c2 0x144034801d047a)) (q (w 0x2ebc000416181da 0x6262a280ed0307 0x6762c284ed0b25 0x62607682390311) (w 0x2e4169876f03f1 0x25c1ad837906ee 0x3b428a8001007e 0x126c1a481610766)))) (q (q (q (w 0x14400e8189040a 0x171c27685d880a3 0x58614588ee81db 0x6262ba84e50ea9) (w 0x2aca0d2c4a50929 0xce44eb41ad88b2 0x71e12083cc8383 0x1882010c8ad0041)) (q (w 0x130446a41df8672 0x61e0e7818683fb 0x6a104c18f0365 0x191c109c0511186) (w 0x193a10ac0f700a2 0x14410a84e50426 0x45c323421381ee 0xeb4166834a822f))) (q (q (w 0x99413481e5166a 0x19f41148848842b 0x1a400e8499042a 0x8563798051022e) (w 0x8541a4850b1509 0x14408b82130de6 0x85e0e68c92842b 0x1f540c480270369)) (q (w 0x1a40c68afb1642 0x166c50882508433 0x72c0e681cf0cfa 0xb443ea8b44843f) (w 0x862111c0cd06fa 0x7424d8545043e 0x8641a482228433 0x145400180050ffe)))))))) (q (q (q (q (q (q (q (w 0x9a4132826b042a 0x1a402881170426 0x6240c68c928433 0x334034801d06aa) (w 0x32a4358421f8d62 0x942111c051022e 0x2264220895504ae 0x57c3ea82d91106)) (q (w 0x87c24d85450446 0x9a436686b10432 0x14408b821300d2 0x1aa210ac01d042a) (w 0x14408b80cd103e 0x4d210cc21509ca 0x45c06681038206 0x87e10a84e500a2))) (q (q (w 0x88e0af81cd169d 0xb040288117019a 0x139410f85930432 0x32940c44233842a) (w 0x63400e849b06aa 0x8cc2a2806904d2 0x854272821f0b26 0x6c10c82c10426)) (q (w 0x145440e418d80a2 0x8563cd86cc8427 0x86637284e50de5 0x15120c6c18d06e1) (w 0xe1405a421f8836 0x1e7425281be8467 0x21b20dfc18d003a 0x14541d984990456)))) (q (q (q (w 0xe1c0288125003a 0x22140d042378692 0xab40eb81d9033a 0x54e0a983c68487) (w 0x14409282371509 0x113211bc4c7076e 0xe142b78237047e 0x95e2b782410766)) (q (w 0x6fc1d983850485 0x21ba121c56f04ae 0x90e0c682430512 0x95e14482db04c9) (w 0x94a12cc1cb0331 0x5fc3ec8409004e 0x964575848b02e2 0x99402982bf0a8a))) (q (q (w 0x3e40c685a10512 0x740c6828904ca 0x33445e835a80a7 0x8da07cc13d033a) (w 0x14c0df83b3070a 0x2d606680b4833b 0x90c0ce80f90899 0x14c1db8051024a)) (q (w 0x32a029c0530ade 0x8cc2b740cb8712 0x4941db80cd0692 0x14c04b40f980a2) (w 0x3e424c849d09a2 0x1f400e85150452 0x25e028812500a6 0xd2405a837f10c9))))) (q (q (q (q (w 0x25c1d984a50932 0x14400e8125076e 0xc8c00e4097831a 0x18c42040b5831a) (w 0x5744b489670b32 0x1abc1aa85d50ae6 0x1abc17182c081f3 0x2d42ff864d01f2)) (q (w 0x25c028801d06fe 0x17fc542864c816b 0x3e605a834900a2 0x106c5ed82451099) (w 0x2d407c879d0a8a 0x14400e85150692 0x2c8440340b5831a 0x85c09a82f90332))) (q (q (w 0x21743758a110b32 0x26541d682690612 0x19ec04b826b0a0e 0x14432680cd00a6) (w 0x1d1435784990bfe 0x3e600e818d016a 0x229c2cc81cd0f95 0x66407b810f0a9e)) (q (w 0x3e43c7826304ca 0x25c16787710d5e 0x1264254869b0bfe 0x126c2a2818d0e8a) (w 0xeb207cc01d016a 0x6fe4ca819d9376 0x6fc10bc39f0c61 0x17fc028864d012e)))) (q (q (q (w 0x7405a818d0e8a 0x17d205ac0f90592 0xe144a840f98122 0x73c23e41bf816a) (w 0x1924119c44b082e 0x15141148001037e 0x1dd428f82bf059e 0x1264254849b00a6)) (q (w 0x131c028801d031a 0x254433b41bf816a 0x33464983850466 0xb3c2a281bf0c6e) (w 0x126c0298775057e 0x740c684990952 0x6fe05a84c700a2 0x6fc119c82d0bcd))) (q (q (w 0x6fe05a805300a2 0xe1445e82230b1d 0x300416084d1019a 0x1dcc26842238a2a) (w 0x3e426385150446 0x12740288515037e 0x2d424c849b0a8a 0x145407c41bf803a)) (q (w 0x230c3b940f9816a 0x145407c84d1098e 0x2d424c849d00a2 0x25c164819d01ee) (w 0x102207cc1bf003a 0x147c000816b083a 0x43c2a782d501f2 0x6fc164819d0222)))))) (q (q (q (q (q (w 0x131c04b805300a2 0x7424d8545016a 0x25c0c6801d042e 0x19c20cec39b01f3) (w 0x33428a8379070a 0x230c07b8848837f 0x2d404b8053037e 0x272a0dfc0f90692)) (q (w 0x14544a8864910da 0xb3c26387730c82 0x2d40c68051037e 0x7407c8351057a) (w 0x1ea432441bf833a 0x1914000864112a2 0x2f8c1bb82d105a6 0x3e41a4851506f2))) (q (q (w 0x2544320421780a2 0x1dcc10b42238c92 0x85e05a84c700a2 0x3e41a4851506f9) (w 0x1c1211bc217019a 0xe14263854b0806 0x8dc26782d1081a 0x14544c8849d091a)) (q (w 0x3e405a818d003a 0x6760df82c9033a 0x1b0c40f87a90581 0xdf406682d105a6) (w 0x3e41a48515033a 0x2d41c28217019a 0x3e41a48217150a 0x17ec4a885f4833b)))) (q (q (q (w 0xb3c0ed87ec837f 0xaf4314895d0896 0x76c46b857c83b7 0xddc1f481bf0bea) (w 0x17ac1a883490a2a 0x14c0c6819d16e2 0x63600e80f9016a 0x67626382290ee5)) (q (w 0x30bc0ce88d70c81 0x3a0cec229098e 0xd5400085d5194a 0x147c00e8097033a) (w 0x3e415e8053098e 0x67602880b5031a 0x18dc33883851509 0xd240c68233033a))) (q (q (w 0x2d4029805101f2 0x3e4029866c81f3 0x2d41c286a280a7 0x7ec14e418d81f2) (w 0x170400a803d013e 0x1454461837b12ce 0x25c123801d090a 0x18f433f80db019a)) (q (w 0x3e405a84c700a2 0x3e42f8818d00a6 0x14e039873e807b 0xf6028803d0035) (w 0x1ea028c7790c01 0x103415b40978a8a 0x1b34273865a813f 0x17dc26085f2816b))))) (q (q (q (q (w 0x3e60b7892081b7 0x636002800900f1 0x27da029c0530b79 0x1ccc36386cb0e0a) (w 0x6fe11985fe833b 0x192433b82290dd5 0x18a416f834283b7 0xae423e84810896)) (q (w 0x85e4a886ea83f7 0x26da119c6af0d96 0x8de0ad849102ee 0x90e2fd80730d55) (w 0xb0412cc06301c9 0x2c84572425f826a 0x22f42c742638a8a 0x1abc23186dc84df))) (q (q (w 0x21e04386aa84ef 0x9f632280cd0bed 0x9fe31a84eb0c95 0xb2416687d50c25) (w 0xf042c089e48507 0x1a5c3158445059a 0x14ba145c01d0146 0xdfc14586e912a2)) (q (w 0x7431580b28517 0x13ac32a837f0146 0xfe2149c52f0516 0x146528357144e) (w 0x184c1f1828305b2 0xb3417b83c11162 0x13ac2f482930592 0x81c051801d0516)))) (q (q (q (w 0xc01381648507 0x5c40bb840905b2 0x22c41f1841b09c2 0xb2417b84490872) (w 0x59614180a3003a 0xa2e32a84eb0d2d 0x10d4149c3d90369 0x1384122817102ee)) (q (w 0x219425582cf084a 0xa2c0b282830146 0x10d20b2c3130236 0x81c16080010c4a) (w 0x5960b283130236 0x812103c1411581 0xe542b7844d1116 0xebc0b287a30c56))) (q (q (w 0x81620f82c90586 0x23fa141ca130c9d 0x2672145c41f067e 0xc3a14ac3670dfa) (w 0x26fc25383cb062a 0x10840b2829509b6 0x4c01f801a852b 0x129422987708027)) (q (w 0x9041e2828e852f 0xf42a2832e8533 0x139c2d242a982ca 0xfd40ab42ad8b7a) (w 0x145428b83d707be 0x1c0c32b42b780d2 0x1a7c2738654858b 0xb3644582ac8597))))))) (q (q (q (q (q (q (w 0x2a842c2828b0fd5 0xa2e1d782c5016a 0x271216ac3010169 0xa5420682b7856e) (w 0xe74034816509c2 0xb5616a86550516 0xb5412282cd0025 0x2712166c0b5075e)) (q (w 0x1bdc46383df0826 0x1a41ce828b059a 0xd6a145c1650026 0xa5c32d82050fd6) (w 0x129403283af07be 0x4c1f681650516 0x1694122836e840b 0xf0432d85e90852))) (q (q (w 0x19540098515040a 0x212102c1650516 0x2aac1608a8907a2 0x2aec5b1842f012a) (w 0xa6426581410012 0x1ac120823b03e6 0xdfc37e89df05de 0x19422983af0646)) (q (w 0xa5c1e083c5094a 0x2160b2839b0e8a 0x4c44ef80c10899 0x3b420c80fd0f46) (w 0xa5c0428545076e 0x114c03283c50782 0x8140b28013094a 0x145421482ac80cb)))) (q (q (q (w 0x1bdc05a88e3010b 0xebc0a383d0812b 0x19405a820509ce 0xb2c20f829481db) (w 0x138420682b700ca 0x4c49586f7048a 0x594032839d00d2 0x2544050420581da)) (q (w 0x8141ca837f052a 0xb2c16280b501da 0x2f2c141406580ca 0x238c00980b9019a) (w 0xab41bf837b0002 0x145405a80130852 0x3b600986f711c6 0xe540b28613187e))) (q (q (w 0x1d0a102c0690726 0x28dc04a428b839e 0x59403482050732 0x1a457c80ec812b) (w 0x256009809502ca 0x2d447180850025 0x3b649586f6810b 0x1a404a8013010a)) (q (w 0x3b4009408582ca 0x3b60b28069012a 0x2c6c1998063064d 0x91411684e10142) (w 0x407680950a2e 0x21605a82c5010a 0x2560f980ab0759 0x8c0478391053d))))) (q (q (q (q (w 0xeb40e28479023e 0x7bc293821d051e 0x6c41608095007e 0xd84216842f0e8a) (w 0x5d40c0839900f6 0x9ac17684d902f6 0x11244ef844504aa 0x114c032886510fe)) (q (w 0x23e0b28085094a 0x2a0421680950e89 0x23c5ed887f0476 0x2560b2808500ca) (w 0x8ec04a83491099 0x11244ef808f17b6 0x4c229887f0a2a 0x1294032886506fe))) (q (q (w 0x1f2047c165010a 0x49420d8bf515da 0x95413584a50552 0x23c0b2808500ca) (w 0x8ec00c8096812b 0x214252844d012a 0x68200cc08f02ca 0x91441f8bdb1862)) (q (w 0x15bc00c83950726 0x1294432808f06b6 0x594042887f087a 0x2afc13e401980ca) (w 0xfa41bc8377150a 0x7428d406586ee 0x16144b48634810b 0x78401e408f8cae)))) (q (q (q (w 0x25e312825e812b 0x3b603180731065 0x29040e7802f0901 0x214c29582c1082e) (w 0x58c038402f8f4e 0x5963868866823f 0x4a0acc1590d75 0x18603081bd00e2)) (q (w 0x4c40c0c0b90f21 0x199c669806301fa 0x230c00941c58bbe 0x199c07e81c50c9a) (w 0x309c16041c58bbe 0x177c3338cd3038a 0xafc15d843a838b 0x8762648205831e))) (q (q (w 0x95657783111145 0x97e0f780a50edd 0x11ac28d8489106d 0x103433e87410cee) (w 0xe3c3fb84d3093e 0x169c1c783d50656 0xa5628f86370cf6 0x19ca14bc77f0a35)) (q (w 0x161a14cc66f1226 0x169c0008077028a 0x19bc2f580631316 0x9c552866d0ce6) (w 0x281a012c671004a 0x2e42e542a98e72 0x19444b381350c6e 0x1c744d342b780c6)))))) (q (q (q (q (q (w 0xe144a88677058b 0x139c00c867d0cf6 0x19c42f582b7048e 0xfbc3c082990cda) (w 0xade0668a5e8533 0x18dc3b28aa303c2 0x1d5c1aa81e90936 0xa6433983df1042)) (q (w 0x9633785eb004a 0x1ce214cc4cb15e9 0x82401e801d15a2 0xe141bb42cd8fa6) (w 0xb5e0028b3685ab 0x2bf216dc2d10821 0xb5a16fca7302d6 0x131400d42d781a2))) (q (q (w 0x5260a486c285c7 0x1e22175c1cb0411 0x33435e42ed8456 0xbc658783d085df) (w 0x4ee146813b10dd 0x1ab435e86250bf9 0xbe600085b90c5e 0x281a17dca330cc9)) (q (w 0x8c38b42fd94aa 0x1f0447240298052 0x6a4177864a85ff 0xc0609882ef85f2) (w 0x64126856b0ddd 0x6a4166864b0cca 0x23d428d82f90d2e 0xc0409b89010cf2)))) (q (q (q (w 0xc162cb82ef002e 0x192c0b880cd0211 0x42635e86ad0472 0x146c184c8f50599) (w 0x15943f0864b019a 0x1f4c00b8697194a 0x3f433286bd05f2 0xc142ee81090602)) (q (w 0xbbc29241098b2e 0x7342cb41098212 0xbe417786ad117a 0xbea084c10905df) (w 0x3dc17c801d049a 0x199217dc51b04d6 0x4ec33c409d813a 0xf542ee8bf50536))) (q (q (w 0x2c3c519866501fa 0x740d4864b0d7a 0x1b2418080f705f2 0x1f6209dc51b0b72) (w 0x192c0b8873f00c6 0x6a617c803f054e 0xbec08480170275 0x192a09dc301002e)) (q (w 0xbe434b84c317ea 0x49c17781090b72 0x9ac08485b9024f 0xa3404e429b8276) (w 0x4ec14d86790512 0x5c021409d8602 0xbc435e4043813a 0x10c14385dd0772))))) (q (q (q (q (w 0x42404e86f10d92 0xbbc08485b90352 0x7451980a28087 0x3dc17c80170a36) (w 0x49a00bc09d0602 0x10c33c801704d6 0x1ab200bc1090b72 0x2922021c6e908b2)) (q (w 0x192a04ec2f9031e 0x6c4076816912ce 0x118c36d82f90213 0x227c1484127802e) (w 0x61c5978417085e 0x1f5c17c809d024e 0x1b6c22c86e90d7a 0x27600b86ad08c6))) (q (q (w 0x61c482841716d5 0xcac39b86ee824f 0xd4a09dc47f15de 0x6a620a82e5137e) (w 0x15940d481df0901 0x6444d9842f159e 0x4ec08482f90d2e 0x2dec33280fd0bba)) (q (w 0x118c37486db013a 0x1f5c36486bd08b2 0x5c17c86970d5a 0x8e452e409d81ee) (w 0x30406685b90c96 0x22f4084c2f90172 0x7542cb86ad0d7a 0x5c021809d05f2)))) (q (q (q (w 0x1b6c23186ac8087 0x10e00b8043013b 0x4c200bc09d002d 0x1af400b80430212) (w 0x10e0e78126802f 0x102200bc0170bf9 0x2eba04ec17b02de 0x5dc0d841099556)) (q (w 0x161a093c18f02d2 0x3c03a813b917a 0x49c52e8b470172 0x19ac0f5866d0bd6) (w 0x42401f81690e2e 0x2f043384127831e 0x10cc33d83ad075e 0x19bc5d78aa30476))) (q (q (w 0x1d5c05280a902d2 0xfc3b781090322 0x8ec428867a8153 0x169c3378799081a) (w 0xac0688aa50812 0x1dbc5d782210152 0x1142015c169007e 0xfc0ea858700ce)) (q (w 0x42622c89828153 0x2b5c33680a90cee 0x19440b489cd0eae 0xfc3cc8127002e) (w 0x29c07c82928153 0x2a2015c02b02d2 0x5a401589cd116e 0x35c01f866f024e))))))))) (q (q (q (q (q (q (q (q (w 0x5a015c03f0bd6 0x73c33b866d0212 0xfc30d81270ca2 0x13da054c03f0f32) (w 0xac2d380a90472 0x13da015c03f0c36 0x5a4554817b02fe 0xae01f861b0056)) (q (w 0xfc015801d052d 0x1e2054c03f0f32 0x5fc3d980270cba 0x13da06bc03f0c36) (w 0x186c06b8109839e 0x27c33b40d7807e 0xb440d6409f8b0e 0x6e404f87b3024f))) (q (q (w 0x19b406b86770c36 0x66a04fc03f0b0e 0x6c45888757015e 0x2a40c6802b013e) (w 0x27e01f861b02d2 0x5ec3d981270cd9 0x27c0da85870cee 0x73c01f861b02d2)) (q (w 0x186c0b4809f036a 0x19c336409f807e 0x27c2c3803f0bd6 0x73430d409f807e) (w 0x19ea06bc09f007e 0xf4337823b12a6 0x1f2c3ab877f03de 0x27c06b84f71622)))) (q (q (q (w 0x186c0b4802b0152 0x103c1e4409f807e 0xf7c4558a448153 0x49e552801681af) (w 0x14ac3d7813307d1 0x120419581fb0f52 0x92412b84a902fe 0x18c153803f0036)) (q (w 0x2dec54b826101ee 0x18c09741a98512 0xdc01f824901ee 0xa9c120803f0e62) (w 0x6a454b8261007a 0x21a20d4c28916f6 0x88400d81e11316 0x6b601f8289054e))) (q (q (w 0x7840d6820b0bcd 0x88403181a90f1a 0xa2415382410e62 0x5c40da803f0492) (w 0x18f20d4c289054e 0x6a20d6c58300ce 0x6a614482a7047e 0x6d4031812f0bdd)) (q (w 0x8fc2d580c302e2 0x18ec00d8289054e 0x30e07b803f0352 0x1e340f088370bdd) (w 0x88411f85ab0186 0x18ec2628289054e 0x72c0d4803f0036 0x6340868ab88187))))) (q (q (q (q (w 0x12040da8083027e 0x63c4b7817f02e2 0xaac57a898f047e 0xa2401f81cb054e) (w 0x75c57840838186 0x30e144886f15ea 0x21bc132810d027d 0x4be57a81d70512)) (q (w 0x240cc84310759 0x4bc0fb808904c2 0xa640618965131e 0x2260418289007e) (w 0x179c2ff81530bed 0x1d442d640c38b3e 0x4be40f863d0d5e 0x4ba09fc2210b81))) (q (q (w 0x20c16080c30492 0x30e01f801b0112 0x179a097c03f0c79 0x185c0978249103e) (w 0x122a097c083007e 0x101a0ccc2211022 0x263c54c842f10fa 0x5c40bf81991552)) (q (w 0xfc14481d7054e 0x20c00d8af70492 0x30c01f80890e62 0x20c02640c3825e) (w 0xa2443780890186 0x5a026c0830002 0x121454c40898936 0x4be3a280168187)))) (q (q (q (w 0x15ca02fc05f002d 0x1ed40de825f015e 0x2be39881110e52 0x2bc39888770379) (w 0x18c22880f8815f 0x2844375417f8bfe 0x72c0e785990cf6 0x9ac0db81b100ea)) (q (w 0x33435f419984ce 0x17fc35788bd0353 0x5bc3e985990c9a 0x6c20ccc19910ee) (w 0x6a409a41d78372 0x19340ae81af00c6 0x17fc135880f10ee 0x2f320d4c67b04ce))) (q (q (w 0x66439c81a90396 0xa7a0ccc69b04d2 0xfc0b3867b03ae 0x140cc826b03ee) (w 0x2bc28d41a984ce 0x73418441af84ee 0x17fc03c86bf019a 0x1a6c0d7801d01ca)) (q (w 0x15cc0f5864d0332 0x184404241a98352 0xf8c13b80af0352 0x7da042c2690332) (w 0x1e40c6802914ba 0x2aa455580e504d2 0x29240e6815f02f6 0x2962057c18f010a)))))) (q (q (q (q (q (w 0x5ec55480af02fe 0x2140728a4902be 0x4cc2ff4085831e 0x2be04280f700c6) (w 0x1401e87390039 0x7ac45d41338012 0x334060864d0b76 0x17fc35f81350172)) (q (w 0x2b2c00b417f80c6 0x1dc03a85728333 0x12fc0cc86e48353 0x1932057c6bf015e) (w 0x22f405c80cd0b96 0x6a42cc86bf015e 0x2be35785ff02fe 0x18da0bfc7ab002d))) (q (q (w 0x1f401e81ed1186 0xb3203ec5eb0a36 0xb042c38199839a 0x259c0318a9500ce) (w 0x17ac01e81ed0c6e 0x194428d866d0cd6 0x17242f5807d01fa 0x27c339407d8cde)) (q (w 0x19bc3b284c10a4e 0x6a43bf807c8353 0x940c0837a80fb 0xb040d4866f0d6a) (w 0xae293807d0056 0x19420c0c0250375 0x32bc01280e51152 0x17240158637019a)))) (q (q (q (w 0xae2f5807d0cde 0x19ec2d381810001 0xac1bf8385070e 0xae337867100fa) (w 0x16f203eca070581 0x137a0c0c5b509ca 0x12541a48c49027e 0x45c00d837103c2)) (q (w 0xf400c81ed005a 0x24a426a81c0805b 0x21f4204402d805a 0x6c000824902e2) (w 0x1f5209fc4dd06fe 0x137409f815f0116 0x123c00c81ed0a2a 0x1aa2045c03d005a))) (q (q (w 0x22a09fc6b109ca 0xb424788650836 0xdfc032402d807a 0x6c0d283490646) (w 0x2d3c000406583da 0x9444a883870302 0x8540bd842102ea 0x22e09f8371019a)) (q (w 0xb4c5a284e50dad 0x14541bd413f827e 0x91404584e082f7 0x5ec1bf83870302) (w 0xdc408b80cd042a 0x151428a8065027e 0x640f6801b005a 0x74445f402d807a))))) (q (q (q (q (w 0x4d4190837a80cb 0x146406083870117 0x5ee11c873c827f 0x4fc2d9868b0962) (w 0xb0423187cd09f6 0x1cc34041af88ce 0x156426841bb8bde 0x77e24b801683af)) (q (w 0x5a0f5c495002d 0xf7c00b41f78932 0x94639c801683f7 0x5a12bc48507c9) (w 0x124c00b425f891e 0x99e246801684c3 0x5a134c4a5002d 0xd5400b42878952))) (q (q (w 0x7b60f680168513 0x5a0fac48503e9 0x7c400b4291894e 0x7be0f7801683e3) (w 0x5a149c48507c5 0x1c2400b429790fe 0xa6e49a80168533 0x5a155c71f002d)) (q (w 0x28bc00b42e5948e 0xbc65b9801685df 0x5a17ccb8f002d 0x12145e242fb9236) (w 0xc1660780168603 0x5a184cbdb002d 0x248c00b430b94ae 0xc463c38016861f)))) (q (q (q (w 0x5a189cc37002d 0x313400b4315987e 0x6f624281bc862f 0x5a101c4850405) (w 0xf3c00b40e381c6 0x28e24280a28633 0x31203dc07b002d 0x121413a40c5890a)) (q (w 0xc86242852e84eb 0x5a192c5cb002d 0x121408d41e983d2 0xcbe24285528237) (w 0x12e2056c0ad002d 0x1d3c00b433b890a 0x6960d28016867b 0x5a19fc453002d))) (q (q (w 0x2aa400b409b8136 0xd0e2428bc28683 0x5a070c0e1002d 0x121418d406f80de) (w 0x76242801c8637 0x18202bc48500ad 0x121413f4061890a 0x8de11b801684ff)) (q (w 0xb5a012c025002d 0xc8c00b42d7890a 0xaa615480168647 0x5a1a2c627002d) (w 0x35c00b434b9142 0xae015801681af 0x5a016c02d002d 0x12140eb40178f86))))))) (q (q (q (q (q (q (w 0xd36617858683af 0xaa21a8c4b10a35 0xaa60c782050636 0xd4e32b845f0cc1) (w 0x198c32d89510cad 0xd5e026864e86ab 0x7aa1b0c2830a35 0x6428d43678692)) (q (w 0xdbe4d189a086d7 0xdc628d84d3097d 0xdde38684cf0d5d 0x298a1bec32b141d) (w 0xc0c4e342e185c2 0x44020855705ea 0x18e430286f9064e 0x461998459084e))) (q (q (w 0x10653d81710bc1 0xec416789b90c9d 0xc1c195854706b2 0x190c5e0838d07aa) (w 0x22ac00d863b0c72 0xdbc16742f583f6 0x7ec45584450536 0x1cc43b982f48607)) (q (w 0x7ec06b80410c9a 0xec1b040418c76 0x1924020864508c6 0x35e00d80c70022) (w 0xc3c134888d0e95 0x13c30b42f5888a 0x78c2c181b903aa 0x23541ea832b066a)))) (q (q (q (w 0xec06b82f50ee6 0x4432480410c8a 0x6c06386350c76 0x5d414c40118c82) (w 0xb441698645024e 0x952008c01b0022 0x13e151804183aa 0x1aba063c1d51145)) (q (w 0x88c31e40d783ae 0x16da0ebc773024f 0x84437641e392a2 0x84619581550f42) (w 0x88e0218257030d 0xa6623d8385097d 0xe5c4568255059d 0x196c1b4835484ab))) (q (q (w 0xd6658086a2860f 0x23f21b4c527013d 0x6c40da818f04ae 0x228c1a3825486df) (w 0x254435d42558fc6 0xe0e19a8a0e868f 0x11ba1c4c1d51925 0x82a1c6c229070a)) (q (w 0x340694095812a 0x142c379438f800e 0xe4e4a4865a8723 0x100410781e103bd) (w 0x110c00d41df829e 0x7ce0f9803c841f 0x146a1cbc8ab0039 0x85428d439b8ade))))) (q (q (q (q (w 0x74c4be8b1c842b 0xfc3cb8214873f 0x1b14361845d073e 0x854575839a842b) (w 0x74c36286c308ba 0x85601f839f0f2e 0x57c59f42dd85ba 0x74c10a82dd15d6)) (q (w 0x1fd40418ae7042b 0x1b1a10ac21503a6 0x85436686c5044a 0xb7601f82e2844b) (w 0x190416e80830449 0x83c3204083807e 0x1b143638455007e 0x20e10a80830ade))) (q (q (w 0x82a10ac0cd08e1 0x852112c51f0492 0x9ac17f4215898a 0x8a4150856b0372) (w 0x17b410a86828543 0xad415882d4842b 0xac437c867e856b 0x7ec07942b18566)) (q (w 0x1a44158868681e7 0xabc0e784c28563 0x16a210ac2150c72 0x19fc30e80010c4a) (w 0x1a0c2f682b1042a 0x1a0c25b82b4842b 0x85434c42af8d0e 0x94c30a4215855e)))) (q (q (q (w 0x59e0b38611040a 0x18cc2a68b4b0025 0x145c0a781670032 0x94e1f782930a2a) (w 0x64190832f12a1 0x12bc30a42af8c66 0xa440242b18c22 0xca2158c18f0562)) (q (w 0xfc419986b305a6 0xbcc03181b90562 0x2b1438b81b1087a 0x94c157818f011a) (w 0x2361f782930a2e 0x18dc2d380bf195d 0x2f205fc2c10a4e 0x3b205dc2150176))) (q (q (w 0x18a423f40bd839a 0x106c11d834281db 0xc6018866284a7 0xc2157c1690809) (w 0x14b4275801d011a 0xace021801c8563 0x22f454581970b29 0x4a15ac4590262)) (q (w 0xfc22c8649019a 0xad63c28247056a 0xc0216ac3150961 0x2a1c12082a7051a) (w 0x12c415a82d50262 0x106c1a0428d848e 0x7ec0e08928854f 0x146a15ac4210383)))))) (q (q (q (q (q (w 0x12c41b542d5805a 0x1b1c52d865a85bb 0xb8e338858f0d9a 0x8ec0b188fb0811) (w 0x20c425841638836 0xb1c1cc43158e4e 0x76441a87e3038e 0x1ec10f8308838f)) (q (w 0xd240f0812e80f7 0x2e920ecc3790416 0x87e563818f0f16 0x2092163c13300d1) (w 0x14ac28d41938326 0xe7e00b851a8653 0xdaa1d1c03b05a9 0x401d83a3043e))) (q (q (w 0x52435b43a386fe 0xea639b85fe8293 0xec6000823904e9 0x1ef20e2c1c50bfd) (w 0x27e04f80b904e2 0x4c0e287370229 0x4c404f8582838b 0x67c23185911186)) (q (w 0x2b842c1409f81fa 0x15f407e88c30262 0x71459e83350b0a 0x3f608a80010026) (w 0x2e40668bcb0c79 0x4c42f880010026 0x3f4098ca870be2 0x7161bf895481fb)))) (q (q (q (w 0x12f428d89550961 0x1d8c65042718646 0xdcc19380510772 0x9c406e84590a36) (w 0xe41ea83d306fe 0x3761bf822c80a3 0x15f2138c33707aa 0x2cf419a8585013e)) (q (w 0x4c116837f07aa 0x4c407e81150002 0xcfc4e589de813f 0x146c25e82690646) (w 0x1441d78271013e 0x45407e80190262 0x3741e8409f8026 0x4540098051013e))) (q (q (w 0x14609880fd0032 0x2fa204fc7f90b7d 0x37603388bd19a6 0x3742fa83830b3d) (w 0x14400980df013e 0x1614022857c813f 0x4c028809f0af2 0x1f243e88600808b)) (q (w 0x1f7c06382c0813f 0x17a4449862503fa 0x27a063c0190026 0x12ec063889b11a6) (w 0xccc19580450026 0x175c1c488a2813f 0x16fc2ed80c103fa 0x640228013013e))))) (q (q (q (q (w 0x169a04fc3330656 0x31e0dc81dd1112 0x31c45181fd0b65 0x27c2d2859d0b6e) (w 0x114009832b0666 0x19204fc3d50032 0x6bc28d4065827a 0x26d40ba8070818f)) (q (w 0x7a43a640dd8476 0x9644b340df85ca 0x4563b782c081fb 0x209a098c8c30d75) (w 0xfc33b821b0442 0x43c33180ab014a 0x4c2052c1070bb6 0x29432485fb01ee))) (q (q (w 0x2ae26286ba814b 0x4c61b1816302f1 0x2ae09880ab0c91 0x90c0a541318a36) (w 0xb1c50382c10002 0x1aec055812f0a36 0x29404480170bf6 0x34002800904a2)) (q (w 0x4cc215412f8512 0xeb417984330dc2 0x5c0c2812f03ca 0x5fc17781f707ae) (w 0x3400282510112 0x5e14480a50012 0xa24055839f0111 0xe7c52f8aa2825f)))) (q (q (q (w 0x192406681fd0db2 0x1409781e103de 0x17ec35d86ab0156 0x4f61868044825f) (w 0x76c11585b711d2 0x170432486eb0442 0x1aec0f081ef0c92 0x4bc05080190bf6)) (q (w 0xe0437540a1802e 0x8bc07485b68297 0x19dc004800d0442 0x52c3248091007e) (w 0x28404481fb0db2 0x1aac14480ab093a 0x6842fd86c70d76 0x5c09780190dd6))) (q (q (w 0x1b640a586488113 0x2240fb831903de 0x5c09780190342 0x1aac35d86c70bf6) (w 0x1bb200bc0ab0512 0x23ac02685db11a6 0x8ac2db81f50d8e 0x80400b822103b6)) (q (w 0x7842e0854b0dd6 0x17ea044c6bb0bf6 0x2c6a050c6bb0b82 0x334649896700c6) (w 0x137435585fb0d76 0x78404480a10442 0x16dc09f898c8143 0x2074c6c70d76)))))))) (q (q (q (q (q (q (w 0x52e074812f9796 0x28432484a30a92 0x295400b86ab0bf6 0x2860028009001a) (w 0x6162fd824312cd 0x1f63ad846700f9 0x1c620edc1f5002d 0x90c42741dd844e)) (q (w 0x242f280010bf6 0x2941608005001a 0x2bec53e86d883cb 0x1b8400e82570112) (w 0x28424e81e51466 0x192400b80ab03c2 0x29400680090bca 0x2260528265000a))) (q (q (w 0x294355807d0261 0xb04000820c80fb 0x3403e8133140e 0x165203ec0a50d56) (w 0xb044b38067017a 0x1aec2fd86ab030a 0x1f4251825b0c92 0x2400680050112)) (q (w 0x15240a586aa80fb 0x3452a85fb002e 0x1f40ed80050012 0x12c415281148013) (w 0x17ec07486aa8113 0x4d418f83d48143 0x1aac074c0cd014b 0x45636386bb0bf6)))) (q (q (q (w 0x4541bf89550a95 0x1f425885490142 0x33c0444115802e 0x28400481150c92) (w 0x146c00b807d0a92 0x5c03e85490156 0x5e10a85228013 0x22625880f30f4d)) (q (w 0x149a055c2470025 0xfc1b44115807e 0x24625b80908263 0xe32099c4b51971) (w 0x30404b414b896e 0x61619d8294812f 0xda0edc76106ed 0x36c28d40378f06))) (q (q (w 0x7be4a4859a83cb 0x18da0fac2030a35 0x6a0fbc6490742 0x7428d420d931a) (w 0x1a6034851a842b 0xdaa121c11b0a35 0x96e12380130982 0x1d7c09a831d06f5)) (q (w 0x84464942658182 0xccc132801903fa 0x16f406081470d62 0x91c0a383d50026) (w 0x1b7c27e825a84e3 0xa561ea86cc84b7 0x1f8400780470ba9 0x11e000823d0e36))))) (q (q (q (q (w 0x11c334816304b5 0x53428d40478d3e 0xdfc14a425b8032 0x84409f85bd045a) (w 0x1b0412d84590dda 0xfbc36686b10c02 0x96c0fe86de84b7 0x324c00c86c10d62)) (q (w 0x180432780cd0d62 0x4127425b8d82 0x1b04300824f8582 0xfbc1088a0e852b) (w 0x1022163c6b112a2 0x18c0cc42ef8ae2 0x140c0fe898b063b 0x16f40a382c70dbe))) (q (q (w 0x180436086b10d3e 0xc7e00e802c858f 0x854193c22d01b1 0x23041bf83a30526) (w 0x85632784fd168a 0x1ac422c822d0dd9 0x193c07e8294866f 0xc7c35886c10c02)) (q (w 0xa5416383370a36 0xcde366814d0d62 0xf5219dc9510dd9 0xcdc1bf89510422) (w 0xa54163821507de 0x1804360814d04b6 0x2620a6c6cd0d62 0x96418f409982d2)))) (q (q (q (w 0x26436f81fd1316 0xb0204cc6c10d62 0x19a404c82118c4a 0x53402385bd04e2) (w 0x1b3435886010d82 0x26612786c0808f 0x1b042de8265141d 0x2544358414d8d62)) (q (w 0x85636680470722 0x5343798ae10265 0x11c1c886b10132 0x1b0436f86010d9a) (w 0x166c0ea8b10849f 0x33c06888bd0eaa 0x5a45e586b10172 0x53410a86ed049e))) (q (q (w 0x1b3435886010132 0x120204cc0470722 0xcac0aa81d50192 0x26432786cd0d82) (w 0x1b341ea80470de6 0x972064c0470722 0x1b341ea8155047e 0xf54195823481a3)) (q (w 0x74c06885bd0456 0x1bcc36680c90cfa 0x193c02383910ebe 0x402940c98132) (w 0x32419d40538582 0x1b34358860100a6 0x26432780470722 0xbe4037821a808f)))))) (q (q (q (q (q (w 0x95c205405383da 0x5b452e890d0052 0x1be24e83668053 0x153c15c88df0671) (w 0x262c3a64099801e 0x6ec2b0800110d6 0x1f3a064c2c1001e 0x34604c856311aa)) (q (w 0x1d320a6c03b0a35 0x20bc04841558982 0x1a6c3b4816d893a 0x13a418f80e103d6) (w 0x153c3ac874d11aa 0x8142ba87cf057a 0x2642b180c902aa 0x62428d41bb801e))) (q (q (w 0x7440da817115d6 0x18c10281550376 0x118c2b080670b12 0x26406487cf0ac6) (w 0x5542b14067801e 0x15b2068c09901a2 0x1a6c3ac843d11f2 0xb2c00c87130e8e)) (q (w 0x153c03380d10df6 0x158c3e7800f0576 0x1d1c0cd40678132 0x1d3460883330d26) (w 0x2642b182bb0a9e 0x3c3ac80670f9e 0x19e00780d10596 0x7ac3a6804d02d9)))) (q (q (q (w 0x6943b4869b0eb2 0x344274818901c2 0x153c03382050aea 0x19e064800f057a) (w 0x1f2204cc19116a5 0x1142064c32b1146 0x47a068c80500c6 0x94c00fc01f0476)) (q (w 0x5560ea8598823f 0x4aa0b6c0dd06d9 0x238c28d412b839e 0x66e45485d88313) (w 0x4e411f84730001 0x6961dc85d90273 0x13433081390335 0x1ae406681a50dce))) (q (q (w 0x66e2fc803f0c8e 0x403281030b25 0x1ae406683850dca 0xf442fc803f0c8e) (w 0x244c35341038336 0x18f20cdc18f00b6 0xc545c48793056e 0x1a9c260819b0962)) (q (w 0x63c50381e100b6 0x1704086899a80b7 0x2f9446986570b9e 0x1a8406086a3044e) (w 0x323c0b882ee8337 0x1c9c28c86a10d02 0x42d686a3054a 0x644c641a5833e))))) (q (q (w 0x1164488807e8377 0x74657b837f005e 0x7ae1c58ac71939 0x6ec28d831f1926) (w 0x16b42cf824903a2 0x9a425584bd02da 0x16bc2d58af706fe 0x2bdc43285b1028e)) (w 0x14786fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(4,16107331696),(8,581888040229869106081342677015),(9,1523798),(11,1841990940500246534),(12,16711630971),(13,1491030),(14,15704481907),(15,139104932913335),(16,9335174031760842121447),(18,1058451475145834560),(20,69822365993791350706856051),(21,105563586183232),(22,136904902140018),(23,1917039),(24,1080964527627829306),(25,9335137998015013806255),(27,9150666053125581783070),(28,16107307089),(29,15436529783),(30,15704932475),(31,1581239),(32,9187564043224904753297),(33,132506923622575),(34,12483526800),(35,2064508),(36,864793391291850816),(37,13624279181),(38,16980123835),(39,41376907113034378768810805978894819382),(40,102265051619472),(41,846779546632380530),(43,1134990677236408344),(44,76473745654670719161221198),(45,4766925862279638662542989380403231),(46,121506505072786),(47,1099002566376079474),(48,828762947891159155),(50,1121502421832638609),(51,94018043199622),(52,1135035761441030254),(53,1121530462466408600),(55,124252666609747),(56,1121499123901980838),(61,9335174026259458097266),(62,131953945895024),(63,131951596798041),(64,833262149471297558),(65,128655813894240),(66,9150643509288452178040),(67,1080990361923018823),(68,1080966726651101295),(69,35667407252180525440557078),(70,71031144198888004183269479),(71,6863008529722810777631),(72,544999333096513592),(74,8633630234125181313046),(75,8670811935607865204761),(76,129758144094347),(77,56524071293057989585592434),(78,15503769777),(79,75262495162451197342449743),(80,1080947481640853616),(81,138550948356211),(82,4095614081911188873238),(84,544997684231733304),(85,704571),(86,124255217016946),(87,1116995523670302840),(89,8855274878243495862330),(90,138550948356192),(91,136901748514951),(93,15089589791725851959306),(94,6457126117454890917903),(95,864786796167823391),(97,1139547061005811827),(98,1022419382344015987),(99,8486326499716331331615),(100,9187518976984812757022),(101,4538444025521720516633),(104,824254950485909535),(107,76171476752270181798625336),(108,9298240006267967332527),(109,15436013598),(110,136903694704823),(111,68311208512080539250507830),(112,6899906522572792053874),(113,1058472918307094642),(114,129205167054990),(115,824242854582894678),(116,33551270559020860517572639),(117,1067415241073893455),(118,8892393609601316421777),(121,1058472918575865970),(124,12282372246),(125,17044376502283),(126,8670811983986913894431),(129,1053948425945301089),(130,4353724365611158724633),(132,1085494516138827951),(137,95665699864655),(138,12281446447),(139,1135035761172635702),(141,102262836715550),(143,136904701304947),(144,136904835448943),(145,1134992874514653262),(146,1053944579600900150),(147,131953609867318),(149,132506654998703),(151,12282175638),(152,15503646784),(153,4464575989931483717654),(156,12953297049),(157,7084198286085813690390),(158,106115355607193),(159,4095614081361433059353),(161,37178933583177474428526617),(162,3800466176182080118798),(163,83571205939224),(164,126454038577241),(165,36876702119272117585846327),(166,126456052007022),(168,8523183985454473674831),(169,4464575984431777832985),(170,9150670525388657983504),(171,1135033562417815654),(172,1080959573852430392),(176,139100771729565),(177,16711999671),(178,1116998272918601778),(179,8670987630975894544551),(188,136355548946544),(189,1085474175106539673),(191,842266599142613106),(192,1135035759159369752),(193,1040432681274720409),(194,5030619471559233034823523358998559),(195,132506655146159),(196,1135009368598495262),(197,1085489020795371696),(198,9866182799),(201,9335137998015013806219),(202,9150666050924544901176),(203,136902150955153),(204,7158178969946623688827),(205,3813402525256199676964878430756889),(206,74962256289195869042802784),(208,1080992565912625264),(209,9335137998015013798062),(210,623997043992045002390614958111),(211,35667112104275346087927839),(212,12885876800),(214,819734300642762767),(215,1035928527058886687),(221,1121498569515057239),(222,16643973235),(223,1116998272918429726),(224,1121525515402666098),(226,136904701059161),(227,136905372475544),(235,136355549462582),(236,5132066159530954669280520493785110),(237,9150449851751736344654),(238,4243043903368260214809),(239,604184561979904626338621218838),(241,8855121755856165265432),(242,126452025376798),(244,124257096065138),(245,626472924181616038489336799407),(246,102816619585650),(247,9297807567234043084816),(248,102816350888050),(249,1053944579601088635),(250,126452025417838),(251,76171181937670413842776118),(252,1053968769125146726),(253,129208120270962),(254,67077122220111),(255,36573806509518714615291935),(257,15436013683),(258,129205704024239),(259,475422173577717847109814796424),(260,1058448728581857422),(262,100063746351214),(263,100063746310199),(264,783674169220128793),(265,4538444041465041969177),(267,9150665990447714467919),(268,1135043461243691128),(270,1058448728513847352),(271,1121525514328563887),(273,132506654728307),(274,74960485185570016284041266),(278,136905372663961),(280,1085496716571312273),(281,136355548954712),(283,1058448729051619442),(289,837734409595371550),(292,12215058455),(293,1121528812058198169),(296,7158178972145177116786),(298,9187564043225710067856),(299,15705333875),(303,134705409581170),(304,124808731189362),(305,1053967119858139311),(307,134705409843314),(308,139104933027954),(310,69520318709038622393761814),(311,648571128201338902),(314,837770698043023475),(315,136354877866095),(316,106115422724249),(317,9150233632238432018462),(318,1035927976699158551),(319,837769594504372278),(320,508960090045931545),(321,1135009372893569078),(322,136901480038550),(323,139104664330354),(324,14161174642),(325,136905372598447),(326,41377089729000538573999982059209351190),(328,136905641074802),(329,15436898419),(331,1139547610761887858),(332,1117021357898145879),(333,139104060350578),(336,9335137998007966375991),(337,8855256863844986380342),(338,16107036719),(339,1121525515335024754),(340,581888342461598770553766887558),(341,76473450479735696176791666),(342,1135009370880303128),(343,71032915140395265203363866),(344,72544035516921804626026611),(345,1085494515534356595),(346,1121528814138876018),(352,1425454),(354,1139543212647260248),(358,58639802126322833762140283),(362,1121524957995483246),(363,6863013050369298194547),(364,13423403142),(365,896269657999597593),(366,1121528264047149174),(367,127008761045127),(368,127008157278374),(369,9298239982625782628448),(370,68311208710241123220471862),(372,136903225057464),(373,1058452027854938254),(374,6604479378817808588825),(376,842274297670410354),(378,9335174030111171690610),(381,138555109695602),(382,581890458266250536892253683846),(383,1139543212648005808),(384,1135044010798751859),(385,9335137998015349407858),(386,1098993770350174322),(387,131953878827066),(388,1139547610493157490),(389,8338874179505261527154),(390,12953264273),(391,9335174027360043810930),(392,1139547609419415666),(393,9335174026812368273522),(394,15436488815),(395,7651319838),(396,1099007517198532722),(397,6899902032168378056819),(398,7158178969946623533071),(399,16712024187),(400,102262836715616),(401,139104932790386),(402,102816619348082),(403,623997044103090316134365651097),(404,128658296488054),(406,138546720432214),(407,1116994970424598617),(408,1040455772025577647),(414,107214867447922),(415,16376160370),(416,1058473471284396146),(417,1135044010865786995),(418,1058448729051324530),(419,1080917242789150799),(421,1058472917166243954),(422,9150449851753615007760),(423,1522279351851835410),(424,131956831371382),(425,128655343607866),(426,131953878302778),(427,869297544634531894),(428,10201276494),(429,128655343706190),(431,128653061865561),(432,9297996782743782801462),(433,131956831346800),(434,76171514199765411928932528),(437,136901680873582),(439,8523238031952899784819),(440,74962034441837537607221304),(446,114905475375129),(453,1139539912099848367),(455,13087473815),(457,837738256610631728),(459,1085491768768553075),(461,1053944575305826400),(465,75264118593023824991469657),(466,9335174016364390080590),(468,1116946039740956702),(472,102266863558771),(473,1117021362931589240),(475,128655343706142),(477,391843957598109727),(479,1134992877668802648),(481,544999332425170969),(483,544983387358937113),(493,106114617417881),(500,126449676247070),(501,396364600662482975),(509,837753101829955608),(511,119309226336310),(520,436896997308817433),(532,4353868498392762802201),(545,67077591982135),(550,1053944577587634200),(566,1139543209359646895),(567,36876591438807675395645496),(573,15704383584),(592,7718396007),(598,102262702284858),(599,102814740168782),(600,16108011631),(607,136355146301551),(609,1121502972125511855),(612,8670843515787280916536),(631,15053101678128404447290),(635,1040432681274704047),(637,15435948128),(640,1116992773347090489),(655,1116998272919207993),(661,15705358447),(664,1058442681200550027),(665,1139547061341741273),(669,79172421222430),(674,15705358563),(677,136355548889177),(678,1116994970424639603),(680,1040455771018903687),(685,563016478237351991),(689,1035908187906162790),(691,136351924822074),(694,1080944184179867760),(695,128655343706208),(697,1116972981198831736),(736,391843957598208031),(737,544997681681260569),(738,515041091275998237371667669128),(742,4464621029226963279897),(746,102816284008587),(752,1121528813870317752),(771,1035890043548082264),(772,6789108968389319221393),(776,129207784300683),(786,391856601444900889),(788,1085484072456175761),(789,9335137998014409965762),(793,102262836715598),(809,626456299680560257235109888134),(814,132503433502859),(842,9335174032310597943505),(850,126456320352314),(858,126456722677824),(881,8560036900521772703815),(891,9298194943326745714759),(896,131956831797359),(899,101716570980494),(902,1116998272918601785),(903,12282380438),(904,4464621029226963206169),(906,119311240405195),(907,1058448728514674830),(909,828762948495417479),(913,1058439924568932382),(915,15435948079),(916,16644882551),(917,100617059180686),(918,1058466872805515403),(919,136351656632407),(922,136905574195408),(923,66526963753040),(925,127008761045158),(926,1085474175173714095),(927,30238650343438),(928,1139543212648366288),(931,1139543212648317130),(932,74962256091011093334261825),(937,6862706752261812838422),(940,80273610948704),(942,1040432131049119914),(947,12214788126),(950,8855301925682266202142),(952,139103053611202),(953,136351656386614),(954,1116998272918749241),(955,16643973216),(958,69823804902845401920643094),(959,128655746261056),(960,126456723005504),(962,16107036702),(969,1058448728581857446),(979,16108044399),(986,1040432130981970062),(987,15435948062),(988,15704383518),(989,1135007723424800798),(991,68727396524142),(992,1139543212648112304),(994,105564794118208),(996,131947905556510),(998,15435948118),(1000,139104932995102),(1001,842269899086766219),(1002,136904701427887),(1010,616563961856321683957622693966),(1011,4612231017210057261081),(1018,1135039612953501872),(1021,6567734513308464062525),(1026,100617059385494),(1034,69823804902845401987997718),(1039,43433863667734),(1042,1139543212648317098),(1043,35738087784477),(1044,824254950485975175),(1045,1139544862318485724),(1047,1116999922856960055),(1052,4353949547791953354774),(1054,101713214709819),(1067,9335137998011657625688),(1068,4243142982560129671199),(1077,684627416971264024),(1078,1103448437078818872),(1089,14564253830),(1093,53332488675353),(1097,47830836396057),(1099,68727597850734),(1105,1121528813870252208),(1106,8523269560994420498492),(1107,43432789884945),(1108,32437673631766),(1109,132506923581645),(1112,139103993348301),(1113,15839289450),(1115,10201784459),(1116,4353895520541424082966),(1118,43432789852177),(1122,1121528813870399688),(1124,132506655146167),(1126,837770698042949747),(1129,68725987016733),(1131,53332220174353),(1133,851278747542053002),(1139,12282175623),(1142,68727396483131),(1144,797233348761796687),(1146,9596821526),(1147,106115557187614),(1160,1139547611097555160),(1161,67077592113239),(1180,131956830978078),(1182,66524816048153),(1183,35737819283481),(1191,67078129016911),(1192,62128917250127),(1193,67078330368087),(1194,136904701575321),(1196,1040432681274515591),(1198,1085497266527543352),(1203,47832447049742),(1206,68727396483179),(1208,544983389170819097),(1209,55012581810496695578968118),(1210,1139544860908806301),(1212,136354877882478),(1217,64878904459323),(1220,139104932790485),(1221,47830836387854),(1222,67077927714903),(1224,9335151511563212128460),(1235,139104396075216),(1236,139104596238397),(1239,1040455772226904199),(1241,15906463915),(1247,121509458231453),(1249,138554573168861),(1251,62128917282895),(1261,136904701575351),(1263,1121515617918664857),(1265,66498373094883523647758358),(1278,128655075172406),(1281,1116992771334193239),(1283,1058448728716075162),(1287,53332153073689),(1288,62126769537041),(1292,62126769537071),(1300,126456051916854),(1308,8633913992245169733770),(1309,1085463728604979342),(1321,114912589840528),(1322,873796744135131270),(1326,1040432681274695830),(1336,508942495712141337),(1345,129207784546474),(1348,9664061455),(1350,432393948578234423),(1357,824256600088977543),(1359,7158178970498392998043),(1365,12416573610),(1366,544988887064895505),(1371,1139543212648366256),(1378,1058470170803527855),(1379,129205167136943),(1386,1080917242789093406),(1390,136905573728423),(1392,100617059246103),(1395,128655344214191),(1403,16644243545),(1411,4501501003276294422551),(1412,132506722107567),(1419,129208119345182),(1421,15637799054),(1425,58639839069350577686372486),(1428,136351656657006),(1431,1139543212648358064),(1433,14564303000),(1439,1053944579198673062),(1440,139104126623791),(1444,680108420825276486),(1463,8670811983992216232071),(1469,8670843516337842946223),(1476,132503433502890),(1492,842274297670353043),(1495,1040432681274720431),(1496,127005942538390),(1497,127008761110662),(1501,1058472918978617519),(1504,66526963794007),(1509,100617059246230),(1513,1035927975088218151),(1514,128658296397871),(1522,517946396499173398),(1524,102264782405655),(1526,131951059804248),(1530,35738154885145),(1538,25840603807761),(1539,6442901527),(1557,1139543212648366273),(1559,9150404794861318774800),(1569,15704383574),(1578,1121523314500059289),(1591,129206240559238),(1597,806192165813674015),(1600,83018429882399),(1607,9298280541961001042065),(1609,95662813470742),(1611,76170997470230226033410202),(1618,11745239175),(1619,139097952608303),(1625,9298275991628773335127),(1628,36574359938868021761269782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2082628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba0b6c4430b45 0x13c402b81d1931a 0x88c0a44215828e 0x119c231807f0582) (w 0x85610a85ad08b2 0x8d61bf883d0bc1 0x52411a88a500fd 0x2bdc2d785ab0982)) (q (w 0x51c01f85a704e6 0x169457b80190a36 0x2bdc2d7801902da 0x2bdc1bf80dc828f) (w 0x87c6494235828e 0x924262851b005a 0xdfc0a382350b46 0x2bdc2cf85ad0b5e))) (q (q (w 0xad41af4147842a 0x118c22f807f0292 0x16b410a814708b2 0x374009414795ee) (w 0x2bdc0a383870036 0x25c00c421586fe 0x1a8c2fa851b063e 0x2bdc10a86b3097a)) (q (w 0x110c359421f828e 0x13040a442358032 0x8d4320851b13b6 0x1acc57b837f0032) (w 0x25c0164235842a 0x37432084c50a36 0xdfc35185f5046a 0x1acc10f814715ee)))) (q (q (q (w 0x10c1af4147842a 0x117c03f82c10292 0xd6422c846708c6 0x3f4160407f828e) (w 0x16ea0a4c81f028f 0x2f210ac5af12a6 0x4d4160858d031e 0x1a84009881f117a)) (q (w 0x2cbc0ac421f8be6 0x4c5d880f9158e 0x1b04117821f0172 0x56635f803f0cde) (w 0x144c11ac8db0e1d 0x64c4128033073a 0x1c4435d8747088a 0x2e40ac86b70526))) (q (q (w 0x1b0428d801d043e 0x1acc337822f112e 0xfc0de86bf0026 0x8fe0de851a82b3) (w 0x224c16080f70109 0x17fc333824f8c4a 0x13ac00e82538d5e 0xde424384d084b3)) (q (w 0x96412dc22f00fe 0x94a12cc1bd0262 0x740de84eb04b6 0x17ac35a842884bb) (w 0x6f412c825d0ce2 0x2cbc56a4259807e 0x3e62f8807f01f2 0xcc41282350185))))) (q (q (q (q (w 0x25442fd84450326 0x17d42f880f90526 0x96405c80c117d2 0x7427184eb008e) (w 0x30e03f8159047e 0x13ac00e82530035 0x50c11585c081f3 0x17aa0a1c27f0236)) (q (w 0x13412d8671030a 0x138c02380f90286 0x6c124898d003a 0x2e22061c1bd0186) (w 0x310c23382c1031e 0x8bc23786bb0d42 0x1afc00986b30cde 0x3e601f8517037a))) (q (q (w 0x283c222832b12b9 0x1abc09f85fe8287 0x14ac168833082b3 0x11141bd82c104ae) (w 0xdf4117895d1682 0x11a0c2c1bd02b2 0x56411781850fce 0x119c11182c0830b)) (q (w 0x3042f887b70327 0x8bc23780a1030a 0x3e40ac8517037a 0x1e020c2c0c300fe) (w 0x1b8a11ac03f0262 0x5a41bd84d3081a 0x30411784670582 0x17d436586a309f6)))) (q (q (q (w 0x1fc07c8235030a 0x191207cc0c3037a 0x119c23182c10446 0x564115863d024e) (w 0x1fc06180f90036 0x4fc3a9863c830b 0x30c07c82490036 0x1df42954259830a)) (q (w 0x96e150825705b6 0x11c14e826b0335 0x4fc050863d04b6 0x564124851708de) (w 0x6f406180f90036 0x35a0cdc18500fe 0x66c09f866d009a 0x30c0de807f04b2))) (q (q (w 0x35e0c280f90036 0x17ac47b81d316f5 0xb045f285e90992 0x17c43c287b908ce) (w 0x61406b85e70bde 0x35e07c82490186 0xb0441c80fd0cb5 0x11ec351822b08ce)) (q (w 0x35c2fa86cb0c82 0x6f407c801b0492 0xc07140c38186 0x38e168809c81af) (w 0xf0c24e83490609 0xb0207cc22f12e2 0x15cc0c2c81f05be 0x1abc0fd80d703d2)))))) (q (q (q (q (q (w 0xb4c214419b8bfe 0x1ca412cc6dd03a7 0x17fc06086af0336 0xcd40aa419b8d7e) (w 0x1b740b48a0f167e 0x324c35f83b303fa 0x17fc06086af0336 0x30c03f82330d7e)) (q (w 0x8ce0fd88c882ab 0x5a412dc1fb0e75 0x5a43838bae84bb 0x1b7410881ed015e) (w 0x1abc0cd803d03fa 0x66e0f686bf0bfe 0x552127c24f0d5d 0x37a0aac0c30336))) (q (q (w 0x7b410081fb0aa2 0x3ea06fc013068a 0x13bc10f80bb00da 0x13c40b085d10a36) (w 0x17cc30680ab0026 0x24f2036c4270d42 0x234c2e8810d0ff6 0x37c394806d008e)) (q (w 0x30c00981ed00fe 0x1b60aa803f0cde 0x2544195812b02f1 0x1c3a05dc07f07aa) (w 0xb0403981350172 0x1a842f9851b0176 0x1b401e801303da 0x25e4061801303da)))) (q (q (q (w 0x4c0f6806d007a 0x21b418c406d8186 0x8bc25b80cb0692 0x4c458b851b00e7) (w 0x20aa05dc4b700fe 0x1344022849d078a 0x22cc14d895d0c52 0xdea07dc427088a)) (q (w 0x4ae06084b7010e 0x2ec09582810329 0x1b425b822f01f6 0x58603f80c302aa) (w 0x5842fd85cd0bed 0x12dc03f822f01f6 0x30c0aa806d0176 0x17ac060826c81f7))) (q (q (w 0x12dc01f807f01f6 0x30c0aa806d0176 0x24f427a809081f7 0x58625b851b045e) (w 0x19b433984e703f9 0x3ec02381610ca2 0x55401f80c30176 0x50c2fd40bb80da)) (q (w 0x11c58b85f70e22 0x3ee117816101f2 0x940a1c0e50581 0x30c05d80fb022a) (w 0x2ee0368155007e 0x8440f68ae70211 0x3ec4a881a081f7 0x3ee01e81ed00fe))))) (q (q (q (q (w 0x30407d813303f1 0xf40f683b706b6 0x1b405d84b70a36 0x1afa036c0c302aa) (w 0x37c3e640bb82b2 0xd7404840df9886 0x5400b855d069e 0x40407f897106f6)) (q (w 0x182c32b8893026a 0x37c060813f01f2 0x8d418b80bb045e 0x30c03f806d0a32) (w 0x1d644d782ce802b 0xc640f488b1050e 0x5e34481fb01ae 0x1b0a036c37b0d65))) (q (q (w 0x1b42b782d3002e 0x146c05a80cb0692 0x1a8c2fa80c101f2 0x1ddc35980c300fe) (w 0xfc00a86710d96 0x116411986c6802f 0x5c23d86a309f6 0x1df200ac0c3002a)) (q (w 0x205200bc1fb05b6 0xfcc1e3409183f6 0x32e1ab86368177 0x18f419e83030545) (w 0x179c06181d30c8a 0x6c39783610c7a 0x146a06fc07f002a 0x6c39780df024a)))) (q (q (q (w 0x269c37540df802a 0x139c1958333008e 0x199c357851b141e 0xa0405486a681f3) (w 0xa8428d80730256 0x1ce03f8161008e 0x2c5c054c3e906f5 0x1fc28080f900e6)) (q (w 0x92400d872f0186 0x85a039c0df002a 0x139c02386af0606 0x1abc2ff82590a36) (w 0x1ad420840f98cce 0x21e043841081f7 0x30ac043840f0c0d 0x5c07d84d3081a))) (q (q (w 0x1bdc20840878456 0x3e428d8087002e 0x6c397807f00e6 0x54061833d0492) (w 0xecc28d407381be 0x3e604a851a810f 0x146c1db8c7b0079 0x37c03980870456)) (q (w 0x1ce00a801b0e5e 0x18f42f380970035 0x6b2043c01500e6 0x73c4c58063059a) (w 0x18ec00d86250582 0xc7416040df8c7a 0x22f42e181350b06 0x37c32440fb8c76))))))) (q (q (q (q (q (q (w 0x45c27880cb01f6 0x179c31e851b010e 0x92400d872f0c9a 0x93a043c073002a) (w 0x92400d80c3002e 0x5e0438073002a 0x9601286250285 0x6c0a386250035)) (q (w 0x51c0a986a68197 0x6c00b82530196 0x21c0398247002a 0x32e1f48410802f) (w 0x6c0618017162e 0x82a00bc087002a 0xf402681e10a3e 0x6c397851b0432))) (q (q (w 0x146c176803c81bf 0x92400d872f01be 0x5c0438073002a 0x17fc11580f880e7) (w 0x1cbc043801700e6 0x5e00a82490036 0xc5c00d813f0c79 0x24405d86a680e7)) (q (w 0x1044017822b05a2 0xc5c0ac8073027e 0x92400d80c3002e 0x77c1a04017802a) (w 0xb4c03640738122 0x127420680730d86 0x146c351821309a6 0x15ba036c6cb0456)))) (q (q (q (w 0x18c160806d0332 0x146c1378967103e 0x1b62fa86a30d12 0x7ec36381870581) (w 0x11ec27d845908ce 0x5c32086a300da 0x1cbc061807f0492 0x1b1a00ac0150036)) (q (w 0xc5c28d40178086 0x1ce52e811280db 0x5a40318a3b0af1 0x6bc1608135117a) (w 0x254428d881f0b6e 0x16bc2dd84b700fe 0x2952043c0150b62 0x22dc6498baf0052))) (q (q (w 0x16b42cf85ab1762 0x22e42d9402987f6 0x16bc2dd84b700fe 0x2b1c6494091802a) (w 0x21c1fd80910052 0xa600a85ad0b3e 0x29428d814907f5 0xa42d14087896e)) (q (w 0x16ec2d7807f010e 0x542d885ad0b3e 0x7a40c2886a8053 0x4cc2d981fb01ae) (w 0x16c42d685bb0b5e 0xa400a859f002a 0x16cc18181e2810f 0xab2048c5ab0266))))) (q (q (q (q (w 0x29428d80910292 0x1fc01480870b46 0x167c2d785bb096e 0xa600a85b10b5a) (w 0x1fc4a882c50b6d 0x21e00a85ad0b62 0x1344063822100e5 0x12dc03f8057093e)) (q (w 0x1ce00a85af0b76 0x31c25b825d0225 0xc941564091896e 0x21c02380730122) (w 0x16b401480b90492 0x542dd85af0b3e 0x16ec25b894e8053 0x74039c5b50b5e))) (q (q (w 0x542d680150052 0x540148072810f 0x7b411285a280e7 0x1cc226803d03c2) (w 0xa42d785bb096e 0x542d68015010e 0x604026844c80e7 0x540148073042a)) (q (w 0x1cc22f85ac80e7 0x5600a80290b6a 0x1ce00d802982c6 0x5403881691925) (w 0x12f4009801b0406 0x6c00a86a10476 0x8ec5d84087897a 0x12f404380b90036)))) (q (q (q (w 0x372043c0150406 0x1ae2048c8b10c56 0x6c00a80910942 0xa4c35b86850026) (w 0x1fc3508073068e 0xcb428d40738d66 0x52039c08700e6 0xc7a048c08706d6)) (q (w 0x5428d80bb812e 0x171432981408187 0x2a2416782e70126 0x5cc0d584ab00c6) (w 0x70c0a78add02de 0x23411d82c100e2 0x7c35584af0d4e 0xe94599862b016e))) (q (q (w 0x1a04336898d063e 0x21c03980150186 0x1efc023401f8122 0x7e043801f011b) (w 0xb0205dc0bb0029 0x18c07280c394e2 0x2ccc02c86ab026a 0x1a04336863d074a)) (q (w 0x5418f80c10176 0x1cc00f80910a36 0x7e043808d010e 0x34c5d4809b1925) (w 0x5411d80b70436 0x1a8400d801303da 0x16405c832480b3 0x16600f801b0026)))))) (q (q (q (q (q (w 0x103414b80eb06c5 0x1a9c184806b05ea 0x58c11d807b0d86 0x1ae00a8269067e) (w 0x6e40e68a1103dd 0xb0439e84c306c6 0x1a9c34582730c4a 0x540b1823b0cbe)) (q (w 0x1ac02381a90982 0x1ae00f80590982 0x1a9c038815b1925 0x130400a81630476) (w 0x1ae02c80c100d6 0xf144c8837d0e69 0x9a431e807f013e 0x952039c0150626))) (q (q (w 0xc2278975040e 0x220c013830f0ee2 0x5f40bb840905c2 0x1cc03d841b02e2) (w 0x2ccc18982690c82 0x18ec00a803b0646 0x7c02c84c500d6 0xb840af8c92804f)) (q (w 0x137427082910732 0xa8a039c0150836 0x5c40bb82a70fea 0x30400a807f00e6) (w 0x9c26286410076 0x7c262806b0c7a 0x2864004402780b2 0xe3c069830906ca)))) (q (q (q (w 0xbc413580bf02ea 0x14c03882c1064a 0xb400c8237016e 0x9c00a823b0a36) (w 0x89c0ec4053803e 0x146c05d866d0c7a 0x9c029807f06d6 0x7c00a80590182)) (q (w 0x1ee04b863c80d7 0x1cfa043c41b0381 0x323c14582c11512 0xa441cc82c305d2) (w 0x5421084dd09c2 0x78450380c28123 0x173c35585c1021a 0x89c4698091012e))) (q (q (w 0x19b2048c04700fe 0x2f4c1dd4025804a 0x24456382c1012e 0x94035807b044e) (w 0xdac28d802d010e 0x16400a802700a6 0x69c3614025803e 0x21c01286a30c82)) (q (w 0x14c00f851b005a 0x1fc00a8059004e 0x2f540d18342803f 0x47c16087010242) (w 0x9611d80c504ea 0x19b2013c15b00e1 0xc1c22c81e7020a 0x146428b80a1024e))))) (q (q (q (q (w 0x5a404088cc80a7 0x164111805280b3 0x4c060801f00fe 0x58c0ee863c80a7) (w 0xb043e284670cae 0x14e00f801500a6 0x1660b487e500e1 0x1a8402c80fd0c79)) (q (w 0x2843d38459031e 0x14c28b80150446 0x329c0d24053803e 0x104c0608c050b16) (w 0xb0423382a50d42 0x14e00f801500a6 0x1a940ee80250c79 0x1f3427d813f002a))) (q (q (w 0x9600f80530f02 0x9402d83ab1589 0x14ac393813f0582 0x14c3e684fb0526) (w 0xba012c01f0a2e 0x7c00a8053810e 0x2fd431e4059804a 0xb0418a84c280b7)) (q (w 0x16c035c6810e4e 0x1a0417a804704e6 0x543e684fb027e 0x132202dc52b0962) (w 0x195c035863d044e 0x4fc160868100b6 0x13ec29587810e4e 0x7c01280590f9a)))) (q (q (q (w 0x110c320401f802a 0xf540dc80c8804b 0x17ac01485e7127e 0x7c00a807f0bea) (w 0x1fc3e88ad480b3 0x16e2fa85f1002a 0x146c3dd8b490509 0xfa400a807f00b6)) (q (w 0x16400f80db0be6 0x179c06585f480b7 0x16400f805b0036 0x7e00f80590f6e) (w 0x6c00a804d0375 0x6c25e808d007e 0x16e00f8059807e 0x18f400a824100e5))) (q (q (w 0x92400d8767098a 0x16c28d801f007e 0x1ee043802c80e7 0x16e00a805b00e6) (w 0xec00a804d06d5 0x65c01c4073807e 0x25c44583d50246 0xfc00d807f038e)) (q (w 0x5400c802d003e 0xfc01d80590a36 0x2a400f805b00e6 0xec124801b00fe) (w 0x16600f805b007e 0x17d436181a70d45 0x16c01d80590c82 0x7c01f801b00fe)))))))) (q (q (q (q (q (q (q (w 0xb040e5828c80b3 0x1343c282a506aa 0x1fc0178301038e 0x16401f8249002a) (w 0x16400a8053003e 0x540e384b080b7 0x7e02d8059003e 0x843a084450d29)) (q (w 0x104c00f831f00ae 0x7c0e84021802a 0x7c2d681930042 0x16c403f85ad03c6) (w 0x18ac4884021803e 0x5418f85ab072e 0x7f40f1801f00ae 0x842d982930b5a))) (q (q (w 0x7c2d885af00fe 0x15e03d80148043 0x15c2d7802902d9 0x16d2014c021003e) (w 0x54014845f010e 0xa600f80210b5a 0x15e00f81fd0b5d 0x9c1428c810581)) (q (w 0x8ec02b801903da 0x7c2d6859f002a 0x7c01485b30042 0x541f585a2802b) (w 0x167c01485b305a6 0x7c2d7807f0b5a 0x2c8c13588a4802b 0x20142a580f712b2)))) (q (q (q (w 0x19bc15982af158e 0x63c102801b0be6 0x411f832f003a 0x3443da401f802a) (w 0x7400a8001031e 0x4440b5800e8043 0x2bc0428717021e 0x3f43b94027840a)) (q (w 0x7400a80010042 0x9c1c285f5065e 0x8fc00e832f003e 0x17ca00fc0150002) (w 0xa600d80130042 0xc419089510c65 0x5400082b30042 0xa84059402189d6))) (q (q (w 0x7413f854d0092 0x2f40d6403189d6 0x1260c781350292 0x138c023801d0062) (w 0x18f407e86328063 0x542018c01d0062 0x63c11186490666 0xc4066827f0c7a)) (q (w 0x87432d4031803a 0x8401886710eea 0x7400f80150002 0x8611f802909d6) (w 0x2e4018c0e306f5 0x6f400a8bcb0eba 0x74275819f0e46 0x15c0df821c80af))))) (q (q (q (q (w 0xa401085eb0236 0x400f823f003a 0x18428d401f802a 0x54000823d02d2) (w 0x15f2010c20d003e 0x1f2419a88a303aa 0x3152014c5f10656 0x138c10280470716)) (q (w 0x7c010831f0032 0x5200fc0150002 0x73c2a540218762 0x5400086a108b2) (w 0xa641c2802680af 0x540008057004f 0x16647886a080af 0x16402b85190061))) (q (q (w 0x54000816906de 0x540008ae10042 0x5412383b08043 0x63c5c486c68063) (w 0x1a8c23d865b08b2 0x5400080310042 0x14640454021803e 0x1dcc111812680af)) (q (w 0x16601080150002 0x3342b380a50cad 0x52c11186aa80b7 0x33428b80a50d5e) (w 0x1243bf40618036 0x401380610cda 0x164066801f002a 0x1baa030c0210036)))) (q (q (q (w 0xe1435784590446 0x8400d80150002 0x2940b24073803e 0x1ee0f3801b019a) (w 0x7c030805b00e6 0x16e010801b00b2 0x196a024c0490035 0x1dd423d804917ca)) (q (w 0x164066805b0d46 0x5400080210036 0x1c44664021803e 0x16600a823d02d2) (w 0x195c22c80430cc5 0x10c324405b86a6 0x255400a404393fa 0x95c46287a680c3))) (q (q (w 0xe541ff80fd00e3 0x16c00d801500c2 0xdfc030405980b2 0x16c074804280b7) (w 0x10e02c80ab08b2 0x1464039c2f713c5 0x173c1ca89bf00b6 0x277c05580cd1152)) (q (w 0x1c400a868100c2 0x10c31e8061072a 0x5400080590062 0x5a010c021003e) (w 0x84351847b08b2 0x5e00f80150002 0x400b82230f09 0x2f2a00bc01f002a)))))) (q (q (q (q (q (w 0x233200fc01501ce 0x1902010c0150472 0x6a018c65b01fa 0x56c010401f803e) (w 0x20a403c87168043 0x840c781671796 0xc6a010c611002a 0x2b141d580e5031a)) (q (w 0xa4c0478043831e 0xa4c308801f0042 0x3c0678bca80b3 0x19c21d4071802a) (w 0x1c4006c00d0576 0x1c6308801505ae 0x9dc1c2807b1451 0x91c275807103ea))) (q (q (w 0xa4c308801f00b2 0x16600a8001002e 0x196c010c0210085 0xa4c4c180150002) (w 0x5c02c84fb0406 0x7f442b80a280b3 0x197c3338657095a 0x41498611003e)) (q (w 0x5c43044071802a 0x281c64b82a9014e 0x1e4c54f807702ce 0x63c10280330412) (w 0x1ee0ea8611002a 0x52038c0710cb5 0x5416b800d02f6 0x13ac0fa407f8c22)))) (q (q (q (w 0xe1413e80568103 0x5c040827708c6 0x18f438688588103 0x1c4308801f0102) (w 0x1640ea807b00fe 0x5400080170526 0x1fe27d851a803f 0x1ec03884eb003e)) (q (w 0x5c149820303aa 0x7e02c80150002 0x197c32b82b103f9 0x2dbc17e40718026) (w 0x2b140b38bcb0756 0x1c43088015040a 0x1c614980150002 0x199c32b84ad0165))) (q (q (w 0x1f44a881648103 0x281c18d838503c2 0x63c56283ab010a 0xa4c00a80010102) (w 0x16400f80710036 0x1c400d8031002e 0x16400b80150002 0x7c2588983003e)) (q (w 0xc9a00fc0170406 0x54102803313be 0x512018c2931156 0x92a019c583035a) (w 0x5428d84630d16 0x92a02cc0190406 0x52038c0150d02 0x1c006407d8496))))) (q (q (q (q (w 0xc402c8070800f 0x54000801f1156 0x15b2006c0170526 0xdaa018c009194a) (w 0x7c00684b10406 0x26240f54059802e 0x63c06c8a8313be 0x7c003800d00b2)) (q (w 0xa4c00a80010c22 0x1edc121400d802e 0x7e00680170406 0x400f807b0041) (w 0x8600b8293002a 0x7c56282f31271 0x54000800d0042 0xca2006c0170526))) (q (q (w 0x7400b801f8406 0x22f42cc400d801a 0x8609e8014802f 0xf6c00a4059801a) (w 0x1c45dd805880e3 0xfc1064059801a 0x7411187a7001a 0x7600a800100b2)) (q (w 0x8202cc30d0029 0x54000800d07b6 0x164021801e80f7 0x540008293007e) (w 0x1ec026804709c6 0x174a006c00d003a 0x19a00ec775104e 0x239c32e8b89019e)))) (q (q (q (w 0x1b0a00fc0151796 0x98c0c340439226 0x754076407b839e 0xd2c59f40818536) (w 0x340af81cd194a 0x144042c0150002 0x1cdc3a44051802a 0x75c4b38036810f)) (q (w 0x18c009818d03e6 0x22e1e2850c806f 0x22c02380870725 0x27416c82c9089e) (w 0xd2c01c825f0372 0x7c5d9818309ee 0x34098823911ce 0x54000815f0026))) (q (q (w 0x3412d4087810a 0x23600a800102be 0xeb416482671321 0xc085805505b2) (w 0xf1401b8a39036e 0x1440428087001a 0x2cfc04e807b0e76 0x54000815f011a)) (q (w 0x1cbc046802f00d2 0xe0288013010e 0xdfc0fb8bed1519 0x255403d830905a2) (w 0x58c122841b0faa 0x57c0428003054e 0x4c00a8001001a 0x14c403381b08007))))))) (q (q (q (q (q (q (w 0xbe00a8001039a 0x278c1c280170d5d 0x17ec1c2853a806f 0x19b201bc0370bfe) (w 0x93445340518276 0x163c363851b1422 0x19c432d85f50d46 0xbc02283c5006e)) (q (w 0x2e406784b118de 0x2f2c473801f02b6 0x1ca400980150002 0x2d403f40558006) (w 0xb8c4e1803680cf 0x3c637802f0132 0x7c0ad80b9019e 0x15417d8bcb11ce))) (q (q (w 0x4c00a8001001a 0x3ba00fc0030e52 0xeb40118119023a 0x294c58d82ab00f2) (w 0x1f0455b82ff0132 0x73c2368445134e 0xf1400a80010a66 0x18f2011c00d008a)) (q (w 0xd32008c0cd0022 0x14414f829d0392 0x24058812d04d6 0xdc1d58c6f0096) (w 0x4c00680150022 0x11400f80030e52 0x10cc47a81b68013 0x140ae83a70616)))) (q (q (q (w 0xea40088009006e 0x1ca400980150002 0x1141e2801f0006 0x160118039001a) (w 0x1a8c2c780111179 0x4c00680050bea 0x11140404005803e 0x2600a8001001a)) (q (w 0x8e4e38bc10d5d 0x26cc21780ad0759 0x4d2017c00d0512 0x18c00680130022) (w 0xdc3e483a8806f 0xebc289802f0366 0x2401880130046 0xcf40e68531001e))) (q (q (w 0x540008005194a 0x8e00f828f001a 0xac011801d0cb5 0x76a00ec01f001a) (w 0x8e35386af081e 0x24c0b8871501e9 0xa6c09a8063036a 0xd400081cd001a)) (q (w 0x17a015c015026e 0xbe0068507085a 0xccc1d480110055 0xc01880130046) (w 0xbc045849d0012 0x4dc0948289075a 0x14c400781070162 0x3294006833d039a))))) (q (q (q (q (w 0xf1400a8001000a 0x12740ce801d003e 0x4a41d6802f0116 0xf1409b81070162) (w 0x14c40078289003a 0x1400481cd194a 0xcf400180150002 0x1aba002c00d003e)) (q (w 0x7f2004c6570ab6 0x4c31e86450506 0x199c13b88ec803b 0x146c09981568047) (w 0x4c011838500ae 0x11c00480470e52 0x19ec1c283ea8013 0x4400e80090d6a))) (q (q (w 0x7c0018013001a 0xc5c0c44009800a 0xc394800d0012 0x1ca40028067000a) (w 0x112418740058006 0xc4419f839513be 0x26006801504d2 0x6bc45e89130b21)) (q (w 0x1a9c0358912803b 0xc00c8013003a 0x734261401f800a 0x1a011c0150002) (w 0x52003c2bf0016 0x1db42f4400b825e 0x3c0c88b89003e 0x8c00580b9019e)))) (q (q (q (w 0x8f438d8009008e 0x1c00280150002 0x277c4df80728013 0x1c00a837f072a) (w 0x4400180050076 0x11400680130012 0xb7411680148017 0x14004803b0016)) (q (w 0x8c403e400b8006 0x1c00a800103aa 0xec00c800b06a2 0x1b40048003000a) (w 0x2401d8019001a 0xca4002c003000a 0x7e2003c0030e52 0x146c1d9835b1972))) (q (q (w 0x2b84394852b0026 0xc00280150002 0x14394852b0736 0x7fc09240098006) (w 0x1c1d9835b03f2 0x2400180050026 0x1c1db851a800f 0xc39480050a56)) (q (w 0x1ca4002852b0736 0x1d439540078006 0x16441ba88d68013 0x1a9c2b18009003a) (w 0x7a400c80130982 0x3400180050a8a 0x4003823d0e36 0x64295851b002a)))))) (q (q (q (q (q (w 0x7940038003000a 0xc00280190a56 0x14ac0098043000e 0x1c00c8003000a) (w 0xc002852b029a 0x382001c0070032 0x33c1924005801a 0x7b42ea8a9b000a)) (q (w 0x1600a8001001a 0x1dfa003c0031652 0xcac5844009811a 0x8a41b883d5081a) (w 0x22400489fd097e 0x40068007004e 0x1400d872f002a 0x5a003c003011a))) (q (q (w 0xe1434d80af0332 0x1400d80150002 0x2e45e85828013 0x30bc14e89a907a1) (w 0x3401e825f0b0e 0xdec1688814801f 0x30bc2728047001e 0x5c45e85930b0e)) (q (w 0x1400d872f0016 0xc0038009011a 0x66403b89728013 0x2bc0cc400f8c76) (w 0x1d412840118d36 0x4e006819900ee 0xafc15c882f1029 0x2400780110026)))) (q (q (q (w 0x7c400280150002 0x340468007007a 0x1c3410540098006 0x6c39780090c7a) (w 0x1c01e81e1000a 0x160a004c003011a 0x18f4326800f155a 0xf40f88009019a)) (q (w 0x54000800d000e 0xc04680050036 0x3418b8a02800f 0x4c13d40098036) (w 0x17c40048019807a 0x5400080070bde 0xc04680050036 0xf4009826e800f))) (q (q (w 0x11ec3208c070a36 0x1c34485f50d46 0x54000872f011a 0x1e00180050036) (w 0x54000800d01e5 0x2e262800a803b 0x1841bf80570a35 0x1400d800b003f)) (q (w 0x1c001801d005a 0x13c4ef400b801a 0x131431d806106fe 0x1400d80150002) (w 0x1400d800b003e 0x1c001801d005a 0xcd4583400b801a 0x49a00fc0cd0b06))))) (q (q (q (q (w 0x1841bf89df0082 0x33431d89fd003e 0x6c00a80010016 0xc00e802d000a) (w 0x83a005c00d000e 0x34029401f800a 0x2c00f863c8047 0x3400e802d000a)) (q (w 0x2e00180070046 0x2c01481c507a9 0x9400380150002 0x1c00e802d0046) (w 0xc002801b001a 0x3c087817e800f 0x4006818f0a36 0xcc231803b002a))) (q (q (w 0x2e002801b0c8a 0x73465287d305c9 0x1914019800b0a8a 0x6c00a8001001a) (w 0x2e0038003000a 0x3e00a80fd0001 0xc002801b0016 0x22f40998590803b)) (q (w 0x5e00d80cd002e 0x4400981330d15 0x14ac28d803d002e 0x400580cd003a) (w 0x1c01d801b002a 0x1342005c003000a 0x3f42a2837900de 0x18f43868385019a)))) (q (q (q (w 0x4006800b0d5e 0x1c01d801b002a 0x2005c003000a 0x2400c8015043a) (w 0x17bc2f581bf0be2 0x6c00a80010016 0x252004c003000a 0x13ec603851b0092)) (q (w 0x17d435186410eea 0xec00a80010012 0x260018005000e 0x74005c52b05a9) (w 0x14003803b001a 0x18f2008c0090006 0x1400d8011001e 0xec006800b0006))) (q (q (w 0x240018005000e 0xcac14587c8801f 0xe8c00a800107aa 0x3400a800f062e) (w 0x240018005000e 0x146c07e831e801f 0x3c2fa864109f6 0x4003803b0012)) (q (w 0xc002801b002a 0xa002c0210007 0x134659800780b2 0x540008071000a) (w 0x26001803f0036 0x4004808d0105 0xefa004c003002a 0x134079808300b6))))))))) (q (q (q (w 0x1c40048065008a 0xc00a8001001a 0xc09c80148013 0x62c0784005800a) (w 0x984396805d1386 0x1e406a86110132 0x2a7c0ae8173140e 0x9e40e5818d0f26)) (q (w 0x340c782eb1556 0x4001804d007e 0x1e0028007002a 0x20c081852b12d9) (w 0xec00682fb000e 0x54000803f0012 0xc002804d008e 0x41028006801f))) (w 0x3c0058005002a 0xfc00680090076 0x6 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h64 h84 h86 h90 h95 h109 h111 h125 h128 h136
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1341,Z2636,(R Z3980 u79 79)⟩,⟨Z383,Z1515,(R (R Z2910 u119 119) u128 128),(R Z4080 u103 103)⟩,⟨Z632,Z1905,(R (R Z3200 u64 64) u190 190),Z632⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2224,Z3900,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z118 65),Z1394,(R u84 Z2691 84),(R Z4022 u103 103)⟩,⟨(R u1 Z424 1),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2977,(R (R Z4103 u103 103) u107 107)⟩,⟨Z713,Z1977,Z3321,Z713⟩,⟨Z1135,(R u109 Z2307 109),Z3922,Z1135⟩⟩,⟨⟨(R u1 Z207 1),(R u84 Z1438 84),Z2767,(R Z4041 u112 112)⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),(R u63 Z3035 63),(R Z4123 u107 107)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2058 u103 103) u112 112),Z3582,(R (R Z826 u79 79) u112 112)⟩,⟨Z1190,(R u109 Z2363 109),Z3941,Z1190⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1490,(R u63 Z2821 63),Z4060⟩,⟨Z600,(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4158⟩,⟨(R u84 Z951 84),(R u98 Z2145 98),Z3747,(R u84 Z951 84)⟩,⟨Z1235,(R (R Z2537 u81 81) u114 114),Z3960,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u155 155),(R (R Z2645 u119 119) u123 123),Z3990⟩,⟨Z399,Z1530,Z2919,(R Z4086 u112 112)⟩,⟨Z652,(R u98 Z1932 98),Z3222,Z652⟩,⟨Z1038,Z2233,Z3905,Z1038⟩⟩,⟨⟨(R u65 Z128 65),Z1401,(R Z2722 u181 181),Z4028⟩,⟨(R u65 Z447 65),(R (R Z1655 u95 95) u128 128),Z2997,(R Z4109 u103 103)⟩,⟨Z720,(R (R Z1984 u47 47) u167 167),Z3445,Z720⟩,⟨(R (R Z1153 u31 31) u151 151),(R u111 (R u109 Z2315 109) 111),Z3926,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1454,Z2787,Z4046⟩,⟨Z529,(R u98 Z1735 98),Z3075,(R Z4138 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3633,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,Z2375,Z3946,Z1202⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2859,Z4064⟩,⟨Z610,(R u98 Z1837 98),(R u63 Z3135 63),Z4162⟩,⟨Z961,(R u98 Z2157 98),Z3794,Z961⟩,⟨Z1260,(R u34 (R u18 Z2557 18) 34),(R Z3965 u79 79),Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R Z2670 u20 20),Z4009⟩,⟨Z403,(R (R Z1548 u86 86) u90 90),Z2948,Z4095⟩,⟨(R u109 Z664 109),(R u98 Z1943 98),(R (R Z3226 u125 125) u128 128),(R u109 Z664 109)⟩,⟨Z1065,Z2247,Z3912,Z1065⟩⟩,⟨⟨Z172,(R Z1418 u20 20),Z2736,Z4032⟩,⟨Z486,(R u34 (R u1 Z1663 1) 34),(R (R Z3017 u90 90) u114 114),(R Z4113 u103 103)⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z2016,Z3493,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,(R Z3931 u112 112),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),Z1467,(R (R Z2804 u86 86) u114 114),Z4050⟩,⟨Z546,Z1746,(R (R Z3094 u64 64) u188 188),Z4145⟩,⟨Z934,(R u109 Z2096 109),Z3641,Z934⟩,⟨Z1216,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z3950 u107 107),Z1216⟩⟩,⟨⟨Z318,Z1503,(R (R Z2880 u64 64) u184 184),(R Z4070 u112 112)⟩,⟨Z615,Z1850,Z3177,Z4166⟩,⟨(R u84 (R u82 Z998 82) 84),(R u98 Z2163 98),Z3854,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1280,Z2607,(R (R Z3969 u79 79) u103 103),Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1389 u95 95) u123 123),Z2681,Z4018⟩,⟨(R u1 Z417 1),Z1617,(R (R Z2961 u123 123) u125 125),Z4099⟩,⟨Z700,Z1955,(R u63 Z3241 63),Z700⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2271 u107 107) u112 112),Z3916,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R Z189 u66 66),(R u84 Z1428 84),(R (R Z2750 u119 119) u125 125),Z4036⟩,⟨Z512,(R u98 (R u65 Z1689 65) 98),(R u63 Z3025 63),(R Z4119 u107 107)⟩,⟨Z815,Z2029,Z3505,Z815⟩,⟨Z1182,Z2345,Z3937,Z1182⟩⟩,⟨⟨Z275,(R (R Z1473 u31 31) u157 157),(R u63 Z2814 63),(R Z4054 u107 107)⟩,⟨Z594,(R (R Z1794 u103 103) u107 107),Z3117,Z4154⟩,⟨(R Z941 u20 20),Z2117,Z3697,(R Z941 u20 20)⟩,⟨(R u84 Z1226 84),Z2499,Z3956,(R u84 Z1226 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1510,Z2897,Z4076⟩,⟨Z619,(R u109 Z1887 109),Z3187,Z619⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2193 u47 47) u171 171),Z3895,(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2619 u179 179),(R Z3976 u79 79),(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1350,(R (R Z2641 u119 119) u123 123),Z3981⟩,⟨Z388,Z1516,(R Z2911 u128 128),(R Z4081 u107 107)⟩,⟨(R Z643 u45 45),(R u34 Z1910 34),(R (R Z3201 u64 64) u190 190),(R Z643 u45 45)⟩,⟨(R u84 Z1021 84),Z2228,Z3901,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z125 65),Z1395,(R u84 Z2692 84),(R Z4023 u107 107)⟩,⟨(R u65 Z440 65),Z1644,Z2990,(R (R Z4105 u103 103) u112 112)⟩,⟨Z714,(R (R Z1979 u47 47) u167 167),Z3325,Z714⟩,⟨Z1139,(R u109 Z2309 109),Z3923,Z1139⟩⟩,⟨⟨(R u1 Z211 1),Z1439,Z2779,Z4042⟩,⟨Z522,(R u98 Z1730 98),(R u63 Z3036 63),(R Z4135 u112 112)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2059 u103 103) u112 112),Z3602,(R (R Z827 u79 79) u112 112)⟩,⟨Z1191,(R u109 Z2364 109),Z3943,Z1191⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),(R u63 Z2823 63),Z4061⟩,⟨Z604,(R u98 Z1828 98),(R u63 Z3125 63),Z4159⟩,⟨(R u84 Z952 84),(R u98 Z2148 98),Z3756,(R u84 Z952 84)⟩,⟨Z1236,(R (R Z2538 u81 81) u114 114),(R Z3961 u79 79),Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1364 u31 31) u155 155),(R (R Z2646 u119 119) u123 123),(R Z3993 u103 103)⟩,⟨Z400,Z1536,(R Z2934 u185 185),Z4092⟩,⟨(R u109 Z653 109),(R u98 Z1937 98),Z3223,(R u109 Z653 109)⟩,⟨Z1048,Z2235,(R Z3906 u103 103),Z1048⟩⟩,⟨⟨(R u65 Z129 65),Z1404,(R Z2726 u181 181),Z4029⟩,⟨(R u65 Z449 65),(R (R Z1656 u95 95) u128 128),Z3003,(R Z4110 u103 103)⟩,⟨Z721,Z2011,Z3449,Z721⟩,⟨(R (R Z1154 u31 31) u151 151),(R u111 (R u109 Z2317 109) 111),Z3927,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z227 65),Z1456,Z2793,Z4047⟩,⟨Z530,(R u98 Z1736 98),Z3081,(R Z4139 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2067,Z3635,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1213 84),(R Z2381 u112 112),Z3947,(R u84 Z1213 84)⟩⟩,⟨⟨Z314,Z1500,Z2865,Z4066⟩,⟨Z612,(R u98 Z1838 98),(R u63 Z3137 63),Z4163⟩,⟨Z962,(R u98 Z2158 98),Z3817,Z962⟩,⟨Z1273,(R u34 (R u18 Z2560 18) 34),(R Z3966 u79 79),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,Z2678,Z4011⟩,⟨Z404,(R (R Z1551 u86 86) u90 90),Z2958,Z4096⟩,⟨Z671,(R u98 Z1944 98),(R (R Z3227 u125 125) u128 128),Z671⟩,⟨Z1069,Z2265,Z3913,Z1069⟩⟩,⟨⟨(R u84 Z175 84),(R u84 Z1425 84),Z2745,Z4033⟩,⟨Z498,(R u34 (R u1 Z1666 1) 34),(R u63 Z3019 63),(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z2019,Z3495,(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2342,Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1469 u31 31) u157 157),(R (R Z2805 u86 86) u114 114),Z4051⟩,⟨(R (R Z560 u79 79) u107 107),Z1763,(R (R Z3096 u64 64) u188 188),Z4147⟩,⟨Z935,(R u109 Z2097 109),Z3661,Z935⟩,⟨Z1217,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),(R Z3952 u112 112),Z1217⟩⟩,⟨⟨Z320,Z1504,(R (R Z2881 u64 64) u184 184),Z4073⟩,⟨Z616,Z1852,Z3183,Z4167⟩,⟨(R u84 (R u82 Z999 82) 84),Z2178,Z3866,(R u84 (R u82 Z999 82) 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2613,(R (R Z3970 u79 79) u107 107),(R (R Z1282 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),(R u84 Z2682 84),Z4019⟩,⟨(R u1 Z420 1),(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2964 u123 123) u125 125),Z4100⟩,⟨Z701,Z1964,(R (R (R u63 (R (R Z3247 u31 31) u47 47) 63) u64 64) u191 191),Z701⟩,⟨(R (R Z1074 u81 81) u86 86),(R u111 (R u109 Z2303 109) 111),Z3917,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z194,(R u84 Z1429 84),(R (R Z2752 u119 119) u125 125),Z4037⟩,⟨Z513,(R u98 (R u65 Z1692 65) 98),(R u63 Z3029 63),(R Z4120 u107 107)⟩,⟨Z817,Z2031,Z3524,Z817⟩,⟨Z1184,(R Z2354 u45 45),Z3938,Z1184⟩⟩,⟨⟨Z282,Z1478,(R u63 Z2815 63),(R Z4056 u112 112)⟩,⟨Z595,Z1799,(R (R Z3118 u123 123) u128 128),Z4155⟩,⟨(R u84 Z948 84),(R u34 Z2122 34),Z3703,(R u84 Z948 84)⟩,⟨(R u84 Z1227 84),Z2511,Z3957,(R u84 Z1227 84)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1512,(R (R Z2906 u119 119) u128 128),Z4077⟩,⟨Z620,Z1888,Z3194,Z620⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2195 u47 47) u171 171),Z3896,(R u84 (R u82 Z1009 82) 84)⟩,⟨(R u18 Z1293 18),(R Z2620 u179 179),(R Z3977 u79 79),(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1351,(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z393,Z1525,Z2912,(R Z4082 u107 107)⟩,⟨Z650,(R u34 Z1911 34),Z3220,Z650⟩,⟨Z1023,Z2229,Z3902,Z1023⟩⟩,⟨⟨(R u65 Z126 65),Z1398,(R u84 Z2693 84),(R Z4025 u112 112)⟩,⟨(R u65 Z443 65),Z1646,Z2992,(R Z4106 u103 103)⟩,⟨Z716,(R (R Z1982 u47 47) u167 167),Z3327,Z716⟩,⟨Z1148,(R u109 Z2311 109),Z3924,Z1148⟩⟩,⟨⟨(R u1 Z213 1),(R u84 Z1440 84),Z2781,Z4044⟩,⟨Z524,(R u98 Z1731 98),(R u63 Z3037 63),(R Z4136 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2061 u103 103) u112 112),Z3613,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1192,(R u109 Z2365 109),Z3944,Z1192⟩⟩,⟨⟨Z308,(R (R Z1496 u95 95) u125 125),(R u63 Z2824 63),Z4062⟩,⟨Z606,(R u98 Z1829 98),(R u63 Z3126 63),Z4160⟩,⟨(R u84 Z953 84),(R u98 Z2151 98),Z3771,(R u84 Z953 84)⟩,⟨Z1247,(R (R Z2539 u81 81) u114 114),(R Z3963 u79 79),Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1366 u31 31) u155 155),Z2647,(R Z3995 u107 107)⟩,⟨Z401,Z1542,Z2946,Z4093⟩,⟨(R u109 Z654 109),(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),(R u109 Z654 109)⟩,⟨Z1063,Z2240,(R Z3907 u107 107),Z1063⟩⟩,⟨⟨(R u65 Z130 65),Z1407,Z2732,Z4030⟩,⟨(R u65 Z450 65),(R (R Z1657 u95 95) u128 128),(R (R Z3015 u90 90) u114 114),(R Z4111 u103 103)⟩,⟨Z722,Z2013,Z3488,Z722⟩,⟨(R (R Z1155 u31 31) u151 151),(R (R u109 Z2327 109) u125 125),(R Z3928 u103 103),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1457,(R (R Z2801 u86 86) u114 114),Z4048⟩,⟨Z531,(R u98 Z1739 98),(R (R Z3092 u64 64) u188 188),(R Z4140 u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2080,Z3637,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u84 Z1214 84),Z2446,Z3948,(R u84 Z1214 84)⟩⟩,⟨⟨Z315,Z1501,Z2866,(R Z4067 u103 103)⟩,⟨Z613,(R u98 Z1839 98),(R u63 Z3139 63),Z4164⟩,⟨Z963,(R u98 Z2160 98),Z3823,Z963⟩,⟨Z1274,(R u34 (R u18 Z2561 18) 34),(R Z3967 u79 79),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1375,Z2679,Z4015⟩,⟨Z405,(R (R Z1552 u86 86) u90 90),(R (R Z2959 u123 123) u125 125),Z4097⟩,⟨Z681,(R u98 Z1948 98),(R u63 Z3237 63),Z681⟩,⟨(R (R Z1070 u81 81) u86 86),Z2269,Z3914,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z1426,(R (R Z2747 u119 119) u125 125),Z4034⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),(R u63 Z3023 63),(R Z4116 u107 107)⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z2020,Z3496,(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2343,Z3935,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u157 157),(R u63 Z2808 63),Z4052⟩,⟨(R (R Z564 u79 79) u107 107),Z1782,Z3111,Z4151⟩,⟨(R Z938 u20 20),(R u109 Z2109 109),Z3665,(R Z938 u20 20)⟩,⟨Z1218,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3953,Z1218⟩⟩,⟨⟨Z329,Z1507,(R (R Z2883 u64 64) u184 184),Z4074⟩,⟨Z617,(R Z1877 u45 45),Z3184,Z617⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2180,Z3868,(R u84 (R u82 Z1000 82) 84)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z2615 u179 179),(R (R Z3972 u79 79) u112 112),(R (R Z1283 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1392 u95 95) u123 123),(R u84 Z2683 84),Z4020⟩,⟨(R u1 Z421 1),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2965,Z4101⟩,⟨Z703,Z1965,Z3317,Z703⟩,⟨(R u18 Z1081 18),(R u111 (R u109 Z2304 109) 111),Z3918,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1430,Z2753,(R Z4038 u103 103)⟩,⟨Z517,(R u98 (R u65 Z1694 65) 98),(R u63 Z3030 63),(R Z4121 u107 107)⟩,⟨Z820,Z2053,Z3559,Z820⟩,⟨Z1185,(R u109 Z2361 109),Z3939,Z1185⟩⟩,⟨⟨Z288,Z1479,(R u63 Z2817 63),Z4057⟩,⟨Z596,(R u34 Z1801 34),(R (R Z3119 u123 123) u128 128),Z4156⟩,⟨(R u84 Z949 84),(R u34 Z2125 34),Z3706,(R u84 Z949 84)⟩,⟨Z1228,Z2513,Z3958,Z1228⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1513,(R (R Z2907 u119 119) u128 128),Z4078⟩,⟨Z621,(R u109 Z1898 109),Z3196,Z621⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z2196 u47 47) u171 171),(R Z3897 u79 79),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u18 Z1299 18),Z2624,(R Z3978 u79 79),(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1356,(R Z2643 u119 119),Z3985⟩,⟨Z394,Z1529,Z2918,(R Z4085 u112 112)⟩,⟨(R u109 Z651 109),(R u34 Z1916 34),Z3221,(R u109 Z651 109)⟩,⟨Z1025,Z2230,Z3903,Z1025⟩⟩,⟨⟨(R u65 Z127 65),Z1400,Z2700,Z4026⟩,⟨(R u65 Z446 65),(R (R Z1654 u95 95) u128 128),Z2994,(R Z4108 u103 103)⟩,⟨Z719,(R (R Z1983 u47 47) u167 167),Z3328,Z719⟩,⟨(R (R Z1151 u31 31) u151 151),(R u111 (R u109 Z2313 109) 111),Z3925,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z2782,Z4045⟩,⟨Z525,(R u98 Z1732 98),Z3071,(R Z4137 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2062 u103 103) u112 112),Z3632,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1197,Z2374,Z3945,Z1197⟩⟩,⟨⟨Z309,(R (R Z1497 u95 95) u125 125),(R u63 Z2826 63),Z4063⟩,⟨Z607,(R u98 Z1836 98),(R u63 Z3128 63),Z4161⟩,⟨Z960,(R u98 Z2154 98),Z3774,Z960⟩,⟨Z1248,(R u34 (R u18 Z2551 18) 34),(R Z3964 u79 79),Z1248⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1367 u31 31) u155 155),Z2652,Z4007⟩,⟨Z402,(R (R Z1547 u86 86) u90 90),Z2947,Z4094⟩,⟨(R u109 Z663 109),(R u98 Z1942 98),(R (R Z3225 u125 125) u128 128),(R u109 Z663 109)⟩,⟨Z1064,Z2242,(R Z3909 u112 112),Z1064⟩⟩,⟨⟨Z139,Z1413,Z2733,Z4031⟩,⟨(R u65 Z452 65),Z1659,(R (R Z3016 u90 90) u114 114),(R Z4112 u103 103)⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z2014,Z3489,(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨(R Z1176 u95 95),Z2329,(R Z3929 u107 107),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1465,(R (R Z2802 u86 86) u114 114),Z4049⟩,⟨Z541,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3093 u64 64) u188 188),Z4143⟩,⟨Z917,(R Z2089 u45 45),Z3639,Z917⟩,⟨(R u84 Z1215 84),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3949 u103 103),(R u84 Z1215 84)⟩⟩,⟨⟨Z317,Z1502,Z2869,(R Z4068 u107 107)⟩,⟨Z614,(R u98 Z1840 98),(R Z3149 u45 45),Z4165⟩,⟨(R u84 (R u82 Z997 82) 84),(R u98 Z2161 98),Z3849,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1277,Z2594,(R Z3968 u79 79),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1381,(R u84 Z2680 84),Z4017⟩,⟨Z406,Z1606,(R (R Z2960 u123 123) u125 125),Z4098⟩,⟨Z698,(R u98 Z1950 98),(R u63 Z3238 63),Z698⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3915,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u84 Z187 84),Z1427,(R (R Z2748 u119 119) u125 125),Z4035⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1669 1) 34),(R u63 Z3024 63),(R Z4118 u107 107)⟩,⟨Z814,Z2021,Z3498,Z814⟩,⟨(R (R Z1181 u95 95) u119 119),Z2344,Z3936,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u157 157),(R u63 Z2811 63),(R Z4053 u103 103)⟩,⟨Z565,(R (R Z1793 u103 103) u107 107),Z3113,Z4153⟩,⟨(R Z940 u20 20),(R Z2114 u107 107),Z3670,(R Z940 u20 20)⟩,⟨(R u84 Z1225 84),Z2488,Z3955,(R u84 Z1225 84)⟩⟩,⟨⟨Z332,Z1509,(R (R Z2884 u64 64) u184 184),Z4075⟩,⟨Z618,(R u109 Z1886 109),Z3185,Z618⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2191 u47 47) u171 171),Z3872,(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2616 u179 179),(R Z3975 u79 79),(R (R Z1285 u81 81) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1393 u95 95) u123 123),Z2690,Z4021⟩,⟨(R u1 Z423 1),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2966,Z4102⟩,⟨Z705,Z1968,Z3318,Z705⟩,⟨Z1129,(R u111 (R u109 Z2306 109) 111),(R Z3919 u79 79),Z1129⟩⟩,⟨⟨(R u1 Z206 1),(R u84 Z1437 84),Z2755,(R Z4039 u107 107)⟩,⟨Z518,(R u98 (R u65 Z1695 65) 98),(R u63 Z3031 63),(R Z4122 u107 107)⟩,⟨(R (R Z825 u79 79) u112 112),Z2056,Z3560,(R (R Z825 u79 79) u112 112)⟩,⟨Z1186,(R u109 Z2362 109),(R Z3940 u79 79),Z1186⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1481,(R u63 Z2820 63),Z4059⟩,⟨Z598,(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),Z4157⟩,⟨(R u84 Z950 84),(R u34 Z2134 34),Z3726,(R u84 Z950 84)⟩,⟨(R Z1232 u86 86),Z2525,Z3959,(R Z1232 u86 86)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1514,(R (R Z2909 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨Z630,(R Z1901 u103 103),(R (R Z3199 u64 64) u190 190),Z630⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2223,Z3898,(R u84 (R u82 Z1011 82) 84)⟩,⟨(R u18 Z1306 18),Z2630,(R Z3979 u79 79),(R u18 Z1306 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
