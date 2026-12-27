import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2574815 : Store4 := (node (node (node (node (node (lf 548871) (lf 106114751733905) (lf 15638225063) (lf 548871)) (node (lf 1812127763) (lf 1414163272303001626) (lf 16443449529) (lf 1812127763)) (node (lf 157232243359766) (lf 14564335817) (lf 3195205) (lf 157232243359766)) (node (lf 7046897705) (lf 14564368537) (lf 138549069316126) (lf 7046897705))) (node (node (lf 11208351879) (lf 4094107701) (lf 129758144512202) (lf 11208351879)) (node (lf 10671562903) (lf 68723839311901) (lf 139104664527037) (lf 10671562903)) (node (lf 12953313425) (lf 13758980237) (lf 3211625) (lf 12953313425)) (node (lf 102815948431499) (lf 999920078253867210) (lf 138550679928886) (lf 102815948431499))) (node (node (lf 13624369291) (lf 3691405351) (lf 1657384043480219696) (lf 13624369291)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 3350935) (lf 32437673631771)) (node (lf 1008911880117485712) (lf 123159329702032) (lf 3391869) (lf 1008911880117485712)) (node (lf 12685025453) (lf 123709890928797) (lf 1835075) (lf 12685025453))) (node (node (lf 96216999387271) (lf 106115288719529) (lf 2007157) (lf 96216999387271)) (node (lf 120409073868947) (lf 1679555) (lf 3408175) (lf 120409073868947)) (node (lf 1876149) (lf 14967054547) (lf 102265050841116) (lf 1876149)) (node (lf 96768768688270) (lf 1826975) (lf 138554169589866) (lf 96768768688270)))) (node (node (node (lf 1335431) (lf 102816619602099) (lf 15571108006) (lf 1335431)) (node (lf 14161207443) (lf 103916399583387) (lf 15638143161) (lf 14161207443)) (node (lf 10671579279) (lf 1663051) (lf 3457359) (lf 10671579279)) (node (lf 15637749927) (lf 1777865) (lf 1597603) (lf 15637749927))) (node (node (lf 13356032135) (lf 16443154611) (lf 129207784521898) (lf 13356032135)) (node (lf 10671546515) (lf 139101174472891) (lf 1153060609204125884) (lf 10671546515)) (node (lf 12953297049) (lf 15906480269) (lf 3457387) (lf 12953297049)) (node (lf 129205167055019) (lf 999919527894007962) (lf 15033909306) (lf 129205167055019))) (node (node (lf 95118293082253) (lf 101717107957927) (lf 7852679251) (lf 95118293082253)) (node (lf 87421711769747) (lf 175926223011896) (lf 3547567) (lf 87421711769747)) (node (lf 1368227) (lf 16309248211) (lf 85771570872336) (lf 1368227)) (node (lf 15906349229) (lf 139103053717661) (lf 16913031292) (lf 15906349229))) (node (node (lf 711647915559436422) (lf 12416639145) (lf 16443662549) (lf 711647915559436422)) (node (lf 8043618172539877081226) (lf 1876169) (lf 3424567) (lf 8043618172539877081226)) (node (lf 100617059377319) (lf 14967054487) (lf 15033663516) (lf 100617059377319)) (node (lf 35737416622097) (lf 9445746397716005191888) (lf 35737416622097) (lf 35737416622097)))) (node (node (node (lf 1597579) (lf 133602810945683) (lf 1621353596925313064) (lf 1597579)) (node (lf 7748434236364146507923) (lf 103366643761306) (lf 134155989614776) (lf 7748434236364146507923)) (node (lf 999886538786652302) (lf 129207314768011) (lf 3391835) (lf 999886538786652302)) (node (lf 15637881001) (lf 1794139) (lf 15704809578) (lf 15637881001))) (node (node (lf 2885902347) (lf 12685058197) (lf 139104127639725) (lf 2885902347)) (node (lf 12282224791) (lf 139100906021037) (lf 2097374) (lf 12282224791)) (node (lf 15101075613) (lf 183623408467982) (lf 3408241) (lf 15101075613)) (node (lf 8633859947400709554314) (lf 123709890977997) (lf 13087801408) (lf 8633859947400709554314))) (node (node (lf 1171471) (lf 101167352135830) (lf 134706483716307) (lf 1171471)) (node (lf 102814874558603) (lf 17248559281) (lf 3440927) (lf 102814874558603)) (node (lf 10773348927599370633250) (lf 14564368595) (lf 102264245534736) (lf 10773348927599370633250)) (node (lf 1360113478899417126) (lf 9298167940976811344028) (lf 138553095848026) (lf 1360113478899417126))) (node (node (lf 783713206178758790) (lf 12416622745) (lf 16980549813) (lf 783713206178758790)) (node (lf 121508719730843) (lf 1026937276964864194) (lf 3506491) (lf 121508719730843)) (node (lf 11342766215) (lf 14161600663) (lf 102265185058846) (lf 11342766215)) (node (lf 4362477609) (lf 8929278099347788546210) (lf 4362477609) (lf 4362477609)))) (node (node (node (lf 2617434119) (lf 133603213598867) (lf 59930564976683) (lf 2617434119)) (node (lf 30238650343447) (lf 68723839311931) (lf 1711436585663037500) (lf 30238650343447)) (node (lf 15100797085) (lf 1679437) (lf 3514795) (lf 15100797085)) (node (lf 58827831894059) (lf 1558295504352788506) (lf 138550143057966) (lf 58827831894059))) (node (node (lf 10403045515) (lf 3825655859) (lf 1067481769849749676) (lf 10403045515)) (node (lf 14563877013) (lf 139101174472877) (lf 2105569) (lf 14563877013)) (node (lf 1008893188419813520) (lf 663569) (lf 3211639) (lf 1008893188419813520)) (node (lf 11879686315) (lf 139103053766861) (lf 128655746220096) (lf 11879686315))) (node (node (lf 3154370575) (lf 35737953558581) (lf 134156727894226) (lf 3154370575)) (node (lf 120407194820755) (lf 1663171) (lf 3178789) (lf 120407194820755)) (node (lf 1482921) (lf 16443449557) (lf 102264782405656) (lf 1482921)) (node (lf 97318524510375) (lf 1843423) (lf 16242180210) (lf 97318524510375))) (node (node (lf 11879456911) (lf 12416524441) (lf 17248985305) (lf 11879456911)) (node (lf 121508719730837) (lf 1630343) (lf 3473729) (lf 121508719730837)) (node (lf 12282290311) (lf 118761350283414) (lf 15033679902) (lf 12282290311)) (node (lf 106114751783081) (lf 1908965) (lf 106114751783081) (lf 106114751783081))))) (node (node (node (node (lf 9518817198302440800262) (lf 797232803100295312) (lf 15637995687) (lf 9518817198302440800262)) (node (lf 12013707411) (lf 1414163272302936090) (lf 17248887001) (lf 12013707411)) (node (lf 157232243359758) (lf 15638077641) (lf 3342661) (lf 157232243359758)) (node (lf 11879653543) (lf 15101272265) (lf 12215148598) (lf 11879653543))) (node (node (lf 13355835527) (lf 12416622771) (lf 129758144512170) (lf 13355835527)) (node (lf 10268893319) (lf 106115557187765) (lf 139104664395965) (lf 10268893319)) (node (lf 15100797073) (lf 15906513101) (lf 3342697) (lf 15100797073)) (node (lf 129205167038635) (lf 999920078253867162) (lf 105565599039546) (lf 129205167038635))) (node (node (lf 13624500363) (lf 3691405335) (lf 202317387923504) (lf 13624500363)) (node (lf 50029859676187) (lf 9298023808193998979228) (lf 3449251) (lf 50029859676187)) (node (lf 319523) (lf 1728595) (lf 3416479) (lf 319523)) (node (lf 11879686285) (lf 139103322218701) (lf 1835203) (lf 11879686285))) (node (node (lf 96217938911371) (lf 106115288719513) (lf 68727329415253) (lf 96217938911371)) (node (lf 120409073868939) (lf 1745091) (lf 3457327) (lf 120409073868939)) (node (lf 1026919682631073954) (lf 14564352199) (lf 105563585773596) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 123710025212121) (lf 96768768655502) (lf 96768768655502)))) (node (node (node (lf 1597575) (lf 100617462112403) (lf 15570878630) (lf 1597575)) (node (lf 12013756563) (lf 102816351084699) (lf 140753864818904) (lf 12013756563)) (node (lf 14966579355) (lf 7181393995) (lf 3490127) (lf 14966579355)) (node (lf 12416589993) (lf 14564270233) (lf 14631067738) (lf 12416589993))) (node (node (lf 7305658333200028598407) (lf 12685090997) (lf 1941613) (lf 7305658333200028598407)) (node (lf 12282159251) (lf 103916399665309) (lf 1153060608667254972) (lf 12282159251)) (node (lf 15100780697) (lf 8707854109071898132620) (lf 3506539) (lf 15100780697)) (node (lf 129204361715851) (lf 1810525) (lf 15369453626) (lf 129204361715851))) (node (node (lf 112710479126669) (lf 101717107957911) (lf 7852679219) (lf 112710479126669)) (node (lf 102815008792731) (lf 175926223011888) (lf 3383707) (lf 102815008792731)) (node (lf 1400995) (lf 14698569875) (lf 86871082516496) (lf 1400995)) (node (lf 15906218125) (lf 139103053652125) (lf 15034171482) (lf 15906218125))) (node (node (lf 783705509597364358) (lf 12416639129) (lf 16443662517) (lf 783705509597364358)) (node (lf 10537361557) (lf 1745101) (lf 3359035) (lf 10537361557)) (node (lf 11745435815) (lf 14564253847) (lf 138548935098396) (lf 11745435815)) (node (lf 4362477615) (lf 1859683) (lf 4362477615) (lf 4362477615)))) (node (node (node (lf 1335443) (lf 102816619585683) (lf 1908937) (lf 1335443)) (node (lf 954862087250813074) (lf 102816283967642) (lf 140753059381432) (lf 954862087250813074)) (node (lf 10671595673) (lf 981896882577490058) (lf 3473755) (lf 10671595673)) (node (lf 15637749897) (lf 1558296054712647754) (lf 16912769148) (lf 15637749897))) (node (node (lf 9597722763) (lf 16443220149) (lf 130307900154029) (lf 9597722763)) (node (lf 12282159239) (lf 139100906021021) (lf 2105597) (lf 12282159239)) (node (lf 12953264273) (lf 1712209) (lf 3457393) (lf 12953264273)) (node (lf 8633913990596238000266) (lf 123709890977949) (lf 119859653066816) (lf 8633913990596238000266))) (node (node (lf 25840603766799) (lf 101167352037526) (lf 134706483716275) (lf 25840603766799)) (node (lf 120407060603019) (lf 1153027620096901296) (lf 3473695) (lf 120407060603019)) (node (lf 1417379) (lf 14832804051) (lf 105562780467216) (lf 1417379)) (node (lf 1360113478899417102) (lf 9298167940976811278492) (lf 1835109) (lf 1360113478899417102))) (node (node (lf 1187857) (lf 106115288604825) (lf 9298262528114529304756) (lf 1187857)) (node (lf 12684861589) (lf 1630279) (lf 3522875) (lf 12684861589)) (node (lf 100617059360903) (lf 14966907031) (lf 105563719991326) (lf 100617059360903)) (node (lf 4362477585) (lf 827491) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 11208302727) (lf 6863008549520194945170) (lf 1630362445917470794) (lf 11208302727)) (node (lf 100615582834835) (lf 68723570860061) (lf 1711436585662906428) (lf 100615582834835)) (node (lf 10671562897) (lf 14027432139) (lf 3162467) (lf 10671562897)) (node (lf 102816082665643) (lf 121510733439179) (lf 105565330604086) (lf 102816082665643))) (node (node (lf 11476787339) (lf 31339772698647) (lf 1135037413527748780) (lf 11476787339)) (node (lf 14564139161) (lf 139101174472861) (lf 2105537) (lf 14564139161)) (node (lf 1008911880251736216) (lf 123159329734856) (lf 3187075) (lf 1008911880251736216)) (node (lf 12684992683) (lf 121510733389981) (lf 133053792796736) (lf 12684992683))) (node (node (lf 87420906365067) (lf 35737953558553) (lf 134156727894194) (lf 87420906365067)) (node (lf 102815008776331) (lf 1728707) (lf 3326245) (lf 102815008776331)) (node (lf 1876137) (lf 14564368533) (lf 15033630744) (lf 1876137)) (node (lf 97318524510351) (lf 15101321375) (lf 16913268860) (lf 97318524510351))) (node (node (lf 14026940559) (lf 7084382990303170461848) (lf 17248985273) (lf 14026940559)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 3506497) (lf 8117414155484147122316)) (node (lf 6715398561535624495238) (lf 122060287819926) (lf 15369224222) (lf 6715398561535624495238)) (node (lf 97318524493969) (lf 1941733) (lf 97318524493969) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 864788446778294416) (lf 15235342503) (lf 1138823)) (node (lf 10403111059) (lf 103916399648939) (lf 17248886969) (lf 10403111059)) (node (lf 157232243326990) (lf 15638143177) (lf 3359055) (lf 157232243326990)) (node (lf 12416524455) (lf 1843417) (lf 12483584058) (lf 12416524455))) (node (node (lf 11208417415) (lf 12685058227) (lf 129758144315562) (lf 11208417415)) (node (lf 12282175639) (lf 106115557187757) (lf 1153060609204256988) (lf 12282175639)) (node (lf 15101075615) (lf 15906611405) (lf 3359083) (lf 15101075615)) (node (lf 129204227498123) (lf 999920078253801626) (lf 13087752250) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 3691307031) (lf 202317119488048) (lf 7453250302387237781643)) (node (lf 50031738724379) (lf 1581121) (lf 3482023) (lf 50031738724379)) (node (lf 352291) (lf 14698586323) (lf 3539325) (lf 352291)) (node (lf 15906250925) (lf 123709890863261) (lf 1876163) (lf 15906250925))) (node (node (lf 96217938911367) (lf 12953526455) (lf 68727329415221) (lf 96217938911367)) (node (lf 6862900449933387776138) (lf 1679561) (lf 3506479) (lf 6862900449933387776138)) (node (lf 1368103) (lf 14564352151) (lf 13087506460) (lf 1368103)) (node (lf 96218677297294) (lf 15101305049) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 15168225446) (lf 1204363)) (node (lf 14161240211) (lf 103366643826858) (lf 140753864818872) (lf 14161240211)) (node (lf 14966579351) (lf 129207314784459) (lf 3539279) (lf 14966579351)) (node (lf 15637815465) (lf 1777817) (lf 1835043) (lf 15637815465))) (node (node (lf 900812294115631238) (lf 12416622741) (lf 8389501035) (lf 900812294115631238)) (node (lf 100615985488007) (lf 139100906021045) (lf 9445872510601273245884) (lf 100615985488007)) (node (lf 12953297041) (lf 183623811153934) (lf 3539307) (lf 12953297041)) (node (lf 129205167022219) (lf 68725718605909) (lf 128655343566906) (lf 129205167022219))) (node (node (lf 112711552868493) (lf 100617327796375) (lf 7718330451) (lf 112711552868493)) (node (lf 102814874558611) (lf 175926222979120) (lf 3359007) (lf 102814874558611)) (node (lf 1466531) (lf 16309182611) (lf 10939924496) (lf 1466531)) (node (lf 8707709976289488486540) (lf 9298167940976811344076) (lf 15369715802) (lf 8707709976289488486540))) (node (node (lf 783713206245908618) (lf 106115288703129) (lf 139104664576213) (lf 783713206245908618)) (node (lf 14832345243) (lf 1876173) (lf 3391803) (lf 14832345243)) (node (lf 100616656707719) (lf 14967005383) (lf 10940039198) (lf 100616656707719)) (node (lf 3288719377) (lf 13060808269526108487714) (lf 3288719377) (lf 3288719377)))) (node (node (node (lf 1597587) (lf 133603213631667) (lf 1908905) (lf 1597587)) (node (lf 954862087519273109) (lf 1548349) (lf 68726792364093) (lf 954862087519273109)) (node (lf 10671595665) (lf 1053954476615417994) (lf 3490139) (lf 10671595665)) (node (lf 8560118009301034123400) (lf 1558296054712647706) (lf 105564793733166) (lf 8560118009301034123400))) (node (node (lf 10403029131) (lf 9002857885867424759956) (lf 139104127393965) (lf 10403029131)) (node (lf 6715326495144419672198) (lf 139101174472885) (lf 17249050849) (lf 6715326495144419672198)) (node (lf 15101075609) (lf 663629) (lf 3482023) (lf 15101075609)) (node (lf 8633913991695749628042) (lf 139103053766869) (lf 15033958464) (lf 8633913991695749628042))) (node (node (lf 2080514063) (lf 100617260679318) (lf 134706483585203) (lf 2080514063)) (node (lf 120409073885339) (lf 811075) (lf 3490079) (lf 120409073885339)) (node (lf 1482915) (lf 16443416787) (lf 13087408144) (lf 1482915)) (node (lf 1360113478899384334) (lf 9298154428528259072156) (lf 1876192) (lf 1360113478899384334))) (node (node (lf 9731956877) (lf 12953526441) (lf 942135) (lf 9731956877)) (node (lf 12684861581) (lf 1646791) (lf 3375425) (lf 12684861581)) (node (lf 12282355879) (lf 122060287918278) (lf 13087522846) (lf 12282355879)) (node (lf 106114751783085) (lf 860261) (lf 106114751783085) (lf 106114751783085)))) (node (node (node (lf 13355786375) (lf 8929043885775664726162) (lf 1630362445917274154) (lf 13355786375)) (node (lf 10268893331) (lf 68723839311925) (lf 1711436585126035516) (lf 10268893331)) (node (lf 12953313433) (lf 14832738507) (lf 3195235) (lf 12953313433)) (node (lf 96218878664843) (lf 121510733373595) (lf 13087719478) (lf 96218878664843))) (node (node (lf 13624270987) (lf 3825655847) (lf 202317388120144) (lf 13624270987)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 17248821441) (lf 7969822186296669536392)) (node (lf 1008911880251736208) (lf 114912656949392) (lf 3219847) (lf 1008911880251736208)) (node (lf 11611234445) (lf 139103053766813) (lf 138551351017536) (lf 11611234445))) (node (node (lf 96216999387275) (lf 106115288719541) (lf 134156727763122) (lf 96216999387275)) (node (lf 120407194820747) (lf 1859779) (lf 3162407) (lf 120407194820747)) (node (lf 1482925) (lf 16443482325) (lf 86871887822876) (lf 1482925)) (node (lf 96218744414351) (lf 1827035) (lf 15705350250) (lf 96218744414351))) (node (node (lf 11879456905) (lf 1531963) (lf 16443580633) (lf 11879456905)) (node (lf 1302559) (lf 14564270279) (lf 3522881) (lf 1302559)) (node (lf 3825541159) (lf 122059885166742) (lf 128653464518686) (lf 3825541159)) (node (lf 106114751783057) (lf 2007269) (lf 106114751783057) (lf 106114751783057))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 15571108038) (lf 1204359)) (node (lf 12013723795) (lf 103916399648923) (lf 17248755897) (lf 12013723795)) (node (lf 1288046537603203086) (lf 15638012041) (lf 3408207) (lf 1288046537603203086)) (node (lf 11342766217) (lf 15101272217) (lf 12886237248) (lf 11342766217))) (node (node (lf 13355901063) (lf 12148170901) (lf 1062978719843958954) (lf 13355901063)) (node (lf 100615985488019) (lf 106115557187741) (lf 1153060609204256956) (lf 100615985488019)) (node (lf 10537345169) (lf 14832738445) (lf 3391851) (lf 10537345169)) (node (lf 102816082649227) (lf 990912328639266970) (lf 119859250413626) (lf 102816082649227))) (node (node (lf 95118293049483) (lf 11437233557518980268054) (lf 1990771) (lf 95118293049483)) (node (lf 50031738740763) (lf 1441187618913452080) (lf 3514795) (lf 50031738740763)) (node (lf 811043) (lf 16309199059) (lf 3383707) (lf 811043)) (node (lf 12684992653) (lf 139103322218653) (lf 15705071722) (lf 12684992653))) (node (node (lf 6420178585566483398790) (lf 101717107875993) (lf 16980549875) (lf 6420178585566483398790)) (node (lf 8043492070650799079562) (lf 1745097) (lf 3522863) (lf 8043492070650799079562)) (node (lf 10846928731713944436742) (lf 14967054535) (lf 119857237147676) (lf 10846928731713944436742)) (node (lf 1450033) (lf 17248821469) (lf 1450033) (lf 1450033)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 1908841) (lf 1335435)) (node (lf 14161436819) (lf 103366643826842) (lf 140753864687800) (lf 14161436819)) (node (lf 87421577519247) (lf 129206375243915) (lf 3359067) (lf 87421577519247)) (node (lf 12416524425) (lf 15101272265) (lf 1835171) (lf 12416524425))) (node (node (lf 900812294652502150) (lf 16443187381) (lf 139104127639757) (lf 900812294652502150)) (node (lf 10671546503) (lf 103916399599773) (lf 2105567) (lf 10671546503)) (node (lf 15100780689) (lf 183623811121166) (lf 3375473) (lf 15100780689)) (node (lf 6862972516324592599178) (lf 68725718605853) (lf 138550948364346) (lf 6862972516324592599178))) (node (node (lf 112711552966797) (lf 101167352135846) (lf 7718199347) (lf 112711552966797)) (node (lf 120407060603027) (lf 106115557171377) (lf 3408159) (lf 120407060603027)) (node (lf 1859747) (lf 8929206032956583854226) (lf 95667175669776) (lf 1859747)) (node (lf 1433647) (lf 8265136760400524181660) (lf 128657491050586) (lf 1433647))) (node (node (lf 783713206245908614) (lf 12953526453) (lf 16980549845) (lf 783713206245908614)) (node (lf 121506572230805) (lf 1876181) (lf 3473723) (lf 121506572230805)) (node (lf 12282306727) (lf 14967005335) (lf 95668115193886) (lf 12282306727)) (node (lf 4362477613) (lf 16309379299) (lf 4362477613) (lf 4362477613)))) (node (node (node (lf 873787397950750854) (lf 133602945163411) (lf 1925227) (lf 873787397950750854)) (node (lf 1237015) (lf 35738222026781) (lf 1711436585663037532) (lf 1237015)) (node (lf 12953313437) (lf 1053962173196812426) (lf 3539291) (lf 12953313437)) (node (lf 1400875) (lf 1558296054712582170) (lf 15033810990) (lf 1400875))) (node (node (lf 11476770955) (lf 1499191) (lf 1135037413930598572) (lf 11476770955)) (node (lf 10268893321) (lf 106115557073053) (lf 17249050817) (lf 10268893321)) (node (lf 15101075601) (lf 663625) (lf 3539313) (lf 15101075601)) (node (lf 4094009387) (lf 121510733455517) (lf 15369502784) (lf 4094009387))) (node (node (lf 3154255887) (lf 1515577) (lf 133605898215603) (lf 3154255887)) (node (lf 102815008776339) (lf 1630403) (lf 3522847) (lf 102815008776339)) (node (lf 1417385) (lf 14832836821) (lf 15033565200) (lf 1417385)) (node (lf 1360112928808026126) (lf 15101321435) (lf 15705309290) (lf 1360112928808026126))) (node (node (lf 9731956873) (lf 12953526425) (lf 25099649078) (lf 9731956873)) (node (lf 14832607389) (lf 13490512007) (lf 3408193) (lf 14832607389)) (node (lf 11745419399) (lf 122060287918230) (lf 119857371365406) (lf 11745419399)) (node (lf 97318524526737) (lf 1876195) (lf 97318524526737) (lf 97318524526737)))) (node (node (node (lf 10134610055) (lf 8929061900174174208146) (lf 1630361895557480490) (lf 10134610055)) (node (lf 100615985504407) (lf 68723839311917) (lf 139104664527069) (lf 100615985504407)) (node (lf 15100797081) (lf 15906480331) (lf 3178857) (lf 15100797081)) (node (lf 129204361732267) (lf 122610245001371) (lf 15033876534) (lf 129204361732267))) (node (node (lf 11476885643) (lf 3825655831) (lf 202317388120112) (lf 11476885643)) (node (lf 1269787) (lf 7084401006900703232156) (lf 3162371) (lf 1269787)) (node (lf 1008911880251703440) (lf 123159329734800) (lf 3375485) (lf 1008911880251703440)) (node (lf 15906218155) (lf 139103322218709) (lf 14631329882) (lf 15906218155))) (node (node (lf 87420906365063) (lf 12416639157) (lf 133605831098546) (lf 87420906365063)) (node (lf 120409073901723) (lf 11953940565911115726914) (lf 3359023) (lf 120409073901723)) (node (lf 1876141) (lf 16443416725) (lf 10940022812) (lf 1876141)) (node (lf 96768768688294) (lf 14967070879) (lf 16913309820) (lf 96768768688294))) (node (node (lf 7674638247921714299016) (lf 1414163272303001642) (lf 16443580601) (lf 7674638247921714299016)) (node (lf 1288046537603203086) (lf 15638012103) (lf 3178821) (lf 1288046537603203086)) (node (lf 7046766631) (lf 1777877) (lf 133051511095326) (lf 7046766631)) (node (lf 106114751766673) (lf 15638225095) (lf 106114751766673) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a2f1c34906e9 0x16522f2c55703da 0x154a2f3c1ed03e6 0x153e2f3854f03d6) (w 0x13d4266c5470999 0x17a62a384f48bcf 0xa3a2f5c0c70201 0x132427e45ed810a)) (q (w 0xb3426384fa8bdf 0x31c2d444fb89aa 0x17ce1f784068be3 0x137a1c5c38b05e1) (w 0x151c27545f58a8e 0x137e2f484de89d7 0x17de16c82dd0841 0x14ba2fcc3490741))) (q (q (w 0xfbc21045fb8a8e 0x135e26484d68bfb 0x14ba2ffc1a903c9 0x7ac16646018bea) (w 0x138c29a84d28c07 0x181e1f784228c0b 0x74a304c0c70205 0x5dc205460b8332)) (q (w 0x53410c80168c1b 0x184605881108c1f 0x40a163c299058d 0x88c10d46138c0a) (w 0x6ec0df84a68c2b 0x186627584f48c2f 0x186e26284e303a9 0x187e082861d89a6)))) (q (q (q (w 0x124a310c1750811 0x119c22e4623871a 0xb2c2f381048c4b 0x166403180168c4f) (w 0x14222ccc5930b92 0x146428545098a6a 0x13a228cc4e50a17 0x150c27b44c38986)) (q (w 0x34c00b44e98a82 0x151c28740cf819e 0x18a626384f081a7 0x133c315c54309d9) (w 0x145631485148c5b 0x16942c280cf0b4d 0x16fc2c58016819f 0x35406680d10b17))) (q (q (w 0x34c29f40cf819e 0x164c2e4801681a7 0x16c42c380168b27 0x163c2e180168b0f) (w 0x16942c280168b1f 0xf0c1df82f08b0b 0xe2e1c0838a877f 0x138a1e1c17503bd)) (q (w 0x186c27c44e3898a 0x4400a80e48b7f 0xb6416d83a081cb 0xfec1fe84a48b93) (w 0x111426485368c37 0x5a27ec4fd0c53 0x139a2c1c59d0b06 0x5d412a462f8992))))) (q (q (q (q (w 0x18ce1dc82f08c63 0x13522a0c5430a81 0xe3424744c7898e 0x18d60c4816289ab) (w 0x129a31bc26b04a1 0x136a31cc3fb07fa 0x792260c1510982 0x92400b84db8072)) (q (w 0x66c148828d0116 0x18f6233848e8c77 0x12d431fc3d90961 0xb4c0dc828c896b) (w 0x11ac31a4641854a 0x524247849307fa 0x190e1fe845a8c6b 0x1916147803f0519))) (q (q (w 0xdda323c03b0525 0x53412a46498696 0x35c2c5464b8292 0xdf22c5c0df01b6) (w 0x116a326c2d705b6 0x12f4258464f88ce 0xb2a328c3d9097b 0x5d40f146538b7e)) (q (w 0x195e2a385048cab 0x117a32cc5430a21 0x119c245465b87de 0x197e28484d28cbb) (w 0x5d42054661865e 0x19960ba81e48cc7 0x199e14c82970ad5 0x19a616b82dd0819)))) (q (q (q (w 0xa42335c4fb0209 0x5a26dc1a709b6 0x172a325c64d0c96 0x1162336c5690186) (w 0x782337c3f707fa 0x7e40f14671834e 0x824146467382d2 0xff424646758546)) (q (w 0x84c128467787f2 0x1314299409b8136 0x176c1d785ca8cf3 0x724212467b8ad2) (w 0x10ea33fc1bb0cfb 0x1492340c3fb0646 0x66414145478a8e 0x7a416646838536))) (q (q (w 0x14962f485248d0b 0x14fa343c4e90591 0x8ac14746898a8e 0x1864140468b8446) (w 0x14ec25f468d8592 0xe0a8800309b2 0x5460e984df0595 0x163a25fc5410a61)) (q (w 0x6e40d944d981b2 0x13b42a184e089bf 0x14c630c828289db 0x13ca347c1170b69) (w 0x13ac29f44c98992 0xfc020842889e7 0xec01e84288d23 0x14162fd85048d27)))))) (q (q (q (q (q (w 0x131427c45fb888a 0x1a561ae83ce898b 0x18ca262c4c50a65 0x14d429443b5876a) (w 0x782277c4ef0a67 0x782319c1bb0382 0x13bc14146978306 0x149e2a1852689df)) (q (w 0xea2300c60103a5 0x127234cc2d905b6 0xd241d4469b885a 0x1a7e21684428d3b) (w 0xbc2350c29b0ac5 0x57410246a386ae 0x1a9e0e082be8d4b 0x11ca354c35305e1))) (q (q (w 0x1aae2458493045e 0x9ea356c3e70961 0x180422146af8446 0x139e31484e68d63) (w 0x132e265853f0939 0xa4a314c21504a9 0xa9414846b3842a 0xf4417583d28d6b)) (q (w 0xf4e1a4837687a3 0x123a35bc35d08b1 0x78235cc48b0322 0xc741d141fd83fa) (w 0x85422f46bb8752 0x150e2a184ce8d7b 0xa0a35fc3ef08b1 0xa8416446c18c5a)))) (q (q (q (w 0xe4c265850e8d87 0x1b16216841a8997 0x17ac288c5430a21 0xe5a2a1c0c7072e) (w 0x144a363c30b0186 0x107c1c985290a6a 0x6740b145298616 0x14d60bb816b002e)) (q (w 0x176a364c0c10201 0xd1418946cb8966 0x7921a2c2d905e2 0x10bc21046978d2e) (w 0x1b3e10a845a8d9b 0xb7a368c46908b1 0x2fc08045038a06 0x1b5625d84b08da7))) (q (q (w 0xdda36bc1ad0c1d 0xa0236cc375004e 0x9c12946db8536 0xe141f446dd8052) (w 0xc8c1f446df8972 0x13fa1f4c2f1064a 0x13fe16f851b0a76 0x94228dc18b04a5)) (q (w 0x12cc25846e18112 0x10240c284928dc7 0x12e425846e5882a 0x1ba60b784088dcf) (w 0x83422d46eb882a 0x119c25246ed88d6 0xc2421246ef8966 0x1bce13582528de3))))) (q (q (q (q (w 0xea237ac0c7072d 0x17a428746f781c6 0x10c189450f8592 0x1b7a2f4c4230842) (w 0x13cc24d46df87b2 0x1bee02a81028df3 0x93a37ec25b0599 0x40a37fc251004a)) (q (w 0x123a330c0550cc2 0x53410f470184ca 0x5ee0a4817a843f 0xfc2239c3fd08e5) (w 0x53410e43f1829e 0xd3e16d834e843b 0x6ca0d7c14b035d 0x52c0d841b38296))) (q (q (w 0xc4e16c83128363 0x6d210dc14d0435 0xfec21c41b58296 0xc5616c83148873) (w 0x10ea18bc2d9062d 0xfec21b443b87f6 0x18560a68614886f 0x137a34ec3dd0d39)) (q (w 0xfd420844df8296 0x59e0a181668823 0xdea0a3c14707d9 0x52c29a43ed87c2) (w 0x18ee0a9863a8a6b 0x11da16fc50105bd 0x14ec26e44778a72 0x140629e851c89bb)))) (q (q (q (w 0x5a16fc53d05bd 0x55400b41498292 0x53e0a7801682ab 0x5a0a5c14b002d) (w 0x54c00b414d829a 0x14762b6801682a7 0x5a29cc55f002d 0x153400b453b8b22)) (q (w 0x260048162802f 0x58a007c00f02c5 0x16240b140138026 0xfcc16a814682c7) (w 0xb561fb83f0828f 0x58a0a7c2dd029d 0x15d428e41638b8a 0xfce2b2853887e3))) (q (q (w 0x5a28ec5c70a75 0x5e410d40178aaa 0x14ee1ec86e68a73 0x1b6a29ec62b0501) (w 0x135c2f5454d818a 0x92c30a45558a6e 0x3c004814c8abf 0x15b601f81b08acb)) (q (w 0xa4c14781bb0361 0xb2c26284428b13 0x171628881028b23 0x1ada29ec53d099d) (w 0xd5422f45c786a6 0x197c08146b788b6 0x10e2381c3310db7 0x1302382c4a90392))))))) (q (q (q (q (q (q (w 0x34c1cb4707853e 0xa6c1d780c5093a 0x1c261d786c6893b 0x1262385c03b0361) (w 0x1b6c196470d897e 0x1b6a387c0550db7 0x1b7a388c0550672 0xc6c2fc47138646)) (q (w 0xec61d883d70dbe 0x126a38ac2f906f9 0x34c1ca47178a82 0x1c6e274849a8e33) (w 0x132a38bc717099d 0x126a265c42d0616 0x126e14d80c50e32 0x52238cc5090661))) (q (q (w 0x30437d471d8042 0x126e1d7849a8df7 0x153238fc42d0879 0xebc22784490df2) (w 0x113e38284a48893 0xe5227ec4fd0599 0xdf237cc0c3075e 0xf2c17847058046)) (q (w 0xbd420343c98792 0xbe40bc840c8e43 0x1c961a384588e47 0x11b4392472786b2) (w 0x1c960b7825288db 0x148a38ac0b30e29 0xbd41ba47298982 0x38c18883a48e57)))) (q (q (q (w 0x38c18883a68e5b 0x103417f8408874f 0xa4c15881b08e5f 0x1cce15482908e63) (w 0xfbc2fe831d0bd1 0x1cd617c837a8bd3 0x10ea39bc0d10521 0x1ce621484210346)) (q (w 0x1cee15281a30521 0x1be626786590df1 0xbc239ec215049d 0x1cd21dbc3bb076e) (w 0xbdc1bd473f815e 0xcb4282844285ef 0x99425d82d28e83 0x101c014817a8e87))) (q (q (w 0x88c10f47458812 0x5e43a3c25504a6 0xe241bd4749815a 0xdfc178474b85ea) (w 0x104c390474d8712 0x1d3e05987348e43 0x12c23a8c35d0d55 0x9dc249475387ba)) (q (w 0xa6416447558976 0x1d6614c82ca8eaf 0x12323adc0a50275 0x1d76259847104be) (w 0x872366c30d0d99 0x1d7e14682910116 0x1aae17383030d55 0x9523b0c0550cd5))))) (q (q (q (q (w 0x1d9605587638426 0xd543b3c40306f1 0x294249848f04a6 0x97c247476984d6) (w 0xaac104828e8ed7 0x1dbe11984728edb 0x1dc620a82690925 0x101a3b9c5150729)) (q (w 0x11ac3b5477586ce 0xbf418285f28ed7 0x1de6209848a8eef 0x4023bdc42b094d) (w 0xc7c1d0477d8132 0xee437743a1864a 0x13fe27f81468eff 0xd241ee83a10e99))) (q (q (w 0x1e0610a828e8743 0x1e0e235820f08b9 0xe863a683a10efd 0x1bbc25382b3079d) (w 0x165a3bfc4670966 0xa9416947858a76 0x1e26286832e8f0f 0x129a3c5c1bf035d)) (q (w 0xedc1d2478d8862 0x7bc0f884c08f1f 0x7c605f810283df 0xb4c20781e7087d) (w 0xc7435144c1891a 0xd3405583768d47 0x1b461a386d08f23 0x86a3c9c34d06ed)))) (q (q (q (w 0xc743544795844a 0x1e5e00f87348d53 0x124a3ccc351069d 0xa3a3cdc41504f2) (w 0x1454141479d8c1e 0x145604c85428507 0x1b1a295c50b0a55 0x71425345438b8a)) (q (w 0xd661ac84728f3f 0x2240a447a1891a 0x5dc0f14089804a 0x1e9625c859e8f47) (w 0x10a23d3c1a90525 0xc2c1cb47a987de 0x1eb6262869e8f57 0x1ebe1e283c105e1))) (q (q (w 0x1ec614882250525 0xa42030c06103c5 0xfbc39347b38352 0x1ede11284a88f6b) (w 0x137e0f184df03c9 0xc4a3dcc16b0811 0x1eee2148423063e 0x116a3dec219051d)) (q (w 0x77a3dfc20f08d6 0x22c14647c182d6 0x30c08147c38522 0x96c1c6855a8f8b) (w 0x1a0c279869a8f8f 0xed41d144f38536 0x1f2e0b281d48f93 0xdea3a8c7510915)))))) (q (q (q (q (q (w 0x107a044c3750112 0x139c0ea44ef89de 0x1a7c0cc860089cf 0xbc41ab83a28c03) (w 0x14c629882ca8f9b 0x7043e7c2250585 0x1f4e3cc837a8fa3 0x86a3eac0870299)) (q (w 0x1f5e22f84590452 0x117a3ecc34908bd 0x1f6e1a484590452 0x117a001c1b70005) (w 0x6de1a487db0436 0x1d623e6c6bb0f99 0x94a3d6c1f30f5a 0x5240f247db82ea))) (q (q (w 0x6240bd47dd8296 0x167a3efc407081a 0x37426c47c78f8e 0x1f86192843a89b3) (w 0x10823f1c4ed04fd 0xbc23c5c4290f16 0xc941e747e585ea 0x10fa3f3c4a9094e)) (q (w 0x123c20784610e1a 0x7ac37e470d8926 0xc1417f837a8dfb 0x1fae02b81d48fd3) (w 0x10ea251c4a30edd 0x8c206476f8392 0xbd43e647ed8042 0x1f36326837d06ee)))) (q (q (q (w 0x5423f7c2f506f5 0x7a43ac4151852a 0x1cc6398828e8fe3 0x94c12780ad0fa9) (w 0x1fce23386ce815b 0x89421382850435 0x10bc25284a7063a 0xe6c14284268feb)) (q (w 0x1d321cdc4a5094e 0x116404787f505b6 0x109e259846708b6 0xaa43bf838704f5) (w 0x19dc10d84a70736 0x109c0b0815b07f6 0x116404787f50e4e 0xe1e259846708b6))) (q (q (w 0x159421882b1094d 0x122c30a822307f2 0xe1c259848f0d72 0x116c22c82db011e) (w 0xc7c214438788ce 0x1642a5431f8846 0xce4222439b80ae 0x12961508568884f)) (q (w 0x1164393c3610961 0x1fd604c866a8eff 0xc4a3fbc6d105e1 0x7241a482910082) (w 0x68c18f84290846 0x123c11185650c2a 0x1dfc24583f90d72 0x116c22c82db011e))))) (q (q (q (q (w 0x108c3b782908eff 0x1642b9476f863e 0x3c00485848ff3 0x5240ef47fb8b56) (w 0x58c00780090296 0x77c01c871c8ffb 0x4c3fd471d83c2 0x1ffe06d82908ff7)) (q (w 0x1ff2400c7c30e39 0x200414847fd8026 0xfc2401c19b1003 0x4c2bd8009001e) (w 0x4c2c348058af6 0x201e2db8009001e 0x202603180650b0d 0x202e06b80db0b0d))) (q (q (w 0x203614981bb051d 0x1022407c3ef0819 0x8ac146481187de 0x62c0c281de9027) (w 0x205e179840c902b 0xc561d486bb0629 0xea60f2819f09bd 0x20660cd86330521)) (q (w 0x502409c2231025 0xc2c196481b870a 0x2bc0328110903b 0xd2c18a481f87c2) (w 0x37c34c881f0296 0x207e0d481a707c2 0xe4c17987190a25 0x2086058864a8e33)))) (q (q (q (w 0x192a411c17304a9 0x2c41f0805b00be 0x209e06f8290904b 0x129a035c06b0221) (w 0xc9421c482988ce 0x1ef4046845c9057 0x20be216857c905b 0x20ae253882b0951)) (q (w 0x20c61bb86d90169 0xcea3d1c7ed0f45 0x78a419c3230606 0x1f5441ac01f004a) (w 0xcfc1728340906f 0x6fc0e281de85cb 0x78c01d81b2867f 0x6140ab88150683))) (q (q (w 0xaa416948398316 0x1dce06287729077 0x1e2a41ec2750919 0x5bc0b5821b001a) (w 0x117c23586d7100a 0x20fe1f7857508b2 0x1f32420c4150811 0xd341f8484387ba)) (q (w 0x79c03f484585f2 0x211e0eb81d10736 0xe6c424c339065d 0x20fa425c07f0a96) (w 0x201420a84090052 0x20fe1f785fd037e 0xc74426c6df0af1 0xbc418f883f0636)))))))) (q (q (q (q (q (q (q (w 0x11ac234857b0aea 0x20fe42282f507de 0xfbc41f884508b1 0x10c430b8606907f) (w 0x116c10686eb100a 0xfbc23383870966 0x21161b684b08863 0x2114427c4b90af1)) (q (w 0x124a422c3ef08b2 0x104c3978249109e 0x211423482f105fa 0x1bac40281a5063e) (w 0x20fc2bd8575041a 0x1043b742fd87de 0x86c36b872f8852 0x141f7857508d6))) (q (q (w 0xbf4218883f001a 0x2114427877e908b 0x211a17ec3ef05fa 0x60c0c3884b0a32) (w 0xdc40286810ade 0x5940cb81bf0356 0x15d418f87e48adf 0xfbc17e86b70af6)) (q (w 0x1a4c179856e8d03 0x105420480430bfa 0x20fc34081a5100a 0xbf422d846b0862) (w 0x1bb440242fd87de 0x140d581a50fbe 0x17cc1f7840d0312 0x5dc1f8443185fa)))) (q (q (q (w 0x116422d81af011e 0x20142b7c46b0f7e 0xfbc2068189037e 0x1a0621882fd0be6) (w 0xfbc206815d0add 0xfc22b7c43105fa 0x20fe04785398a72 0xbc4354831b1099)) (q (w 0x15d441f86b70826 0x1a042fe84310af6 0x6242b788050346 0xbf42f983ef081a) (w 0x1c10b87de8d03 0x117a29cc40d0a72 0x67c0d185390d02 0x624218856f100a))) (q (q (w 0xbf42f983ef081a 0x17cc20987f68863 0xfbc218831f05fa 0xbc217ec5750af6) (w 0x10407444318826 0xf2415e84ac8a73 0x12b61328492857b 0x8a422a808f043d)) (q (w 0x15ee114824e8adf 0x87a340c03b03bd 0x1aa6129824f010e 0x15fa340c68103c5) (w 0x6240f146b785fa 0x35c32547f7831a 0x20fe058861101b6 0x21161ba82ff0925))))) (q (q (q (q (w 0x1f52338c0630ce1 0x211e1478291034e 0x137416f800102cd 0x5fc208851f0a42) (w 0xb7416a400187ea 0xb561ae84a282cf 0x184216fc3dd0bc5 0x12ec25644a387c2)) (q (w 0x137625b883a895b 0x20a228fc2d90d45 0x4c2b245218966 0x178e05988228acb) (w 0x1d22308c3891089 0x57c15e46a3800e 0xdfe1bf8768857b 0x1ba3a4c0bb1035))) (q (q (w 0xc4a036c06d000a 0x1be21084230086 0x1c02189c1630ac9 0x86441645658976) (w 0x1da61f0883e8e03 0x10e2224c29b0891 0x16ac3fd4439837e 0x1c1600f87048ff7)) (q (w 0xb4a40dc1730e8d 0xc2c24e482384ba 0x4400a85869053 0x1be1fd806e905b) (w 0x6ec1e1483b85da 0x211600f8252907f 0x952425c1190ac5 0x2024426c0a7042e)))) (q (q (q (w 0x201c0ce8152909f 0x20b6416820d042e 0x152a428c03f0e39 0x6ba2a5c579026e) (w 0x214e21184210086 0x155a394c7290821 0x5d412748558672 0x108c18f843a90af)) (q (w 0x216e00987dc90b3 0x217605883e10c99 0x39a20fc30b083d 0x7c034485f810a) (w 0xba430c1e30d02 0xf5c1d24863860e 0x219e01c806890cb 0x19d42b6c56d051d))) (q (q (w 0x942434c2a302ba 0x6fc146486b814a 0x3c009814e90db 0xc4a437c3f70012) (w 0x4c0a448718412 0x21d60fa878690e7 0xb4a43bc35508e5 0x21ee13a887983f2)) (q (w 0x1f0c148804101cd 0xb64170873890fb 0x12fc34f473985ba 0xabc43844bf8d36) (w 0x21c243fc2930522 0xa32100c1ff0402 0x941284881842a 0x942441c2150e7a)))))) (q (q (q (q (q (w 0x5b6012816d10e2 0xfc243dc4bb10f5 0xbe420548858072 0xe761ce887c910f) (w 0x11ca422c0211089 0x18ca444c2150412 0x792445c2930072 0x222c146488d82e6)) (q (w 0x223e0e086809117 0x12fa442c01f1109 0x71421148918672 0x2ac128489390b2) (w 0x94c0b78870912b 0x1e84256489784a2 0x15fc17e857c8f43 0x12341ac84928aff))) (q (q (w 0x21ba44dc4151133 0x21ba44ec813102a 0xa3a44fc25f04d2 0x10c34e48a1855a) (w 0x12cc25448a3807e 0x229e0cd87c2914b 0x22a600980090295 0x159a455c20b049d)) (q (w 0x40c30488ad8182 0x22c6233848c915f 0x22b2459c30b0b95 0xaa425348ad818e) (w 0x22de23a859e916b 0x3c00980090b1d 0x314063855c9173 0x74c30286089177)))) (q (q (q (w 0x22e62ea88b8917b 0x14660e985190659 0x22f60cc80531179 0x1f361ee83490f99) (w 0xbfe17f830505bd 0x147c2e383ff05bd 0x1a6434e82ff05e2 0xd241ee83a30d76)) (q (w 0xc1602c833085ff 0xb2a28fc47b0d9d 0x96c16448bf83d6 0x10460bf84109183) (w 0x187a461c265049d 0xf842bc805903d6 0x93c0b285970b6a 0x8bc1148251012e))) (q (q (w 0x231e02c861e918b 0x79c04b824f02ca 0x8cc086857905a6 0x8bc1148251095e) (w 0x412117c597118a 0x4342bc459780b2 0x11d423585d8918b 0x19aa117c22f0b3e)) (q (w 0x122a464c1e900a6 0x77a465c3fd07f2 0x1172466c28d0492 0x12dc45a48cf842a) (w 0xa0e1418396916b 0x107214ec29d0e0d 0x1f8c0e84707832e 0x234622386a88fc7))))) (q (q (q (q (w 0xa3a445c1a71115 0x1a1c24c48d3819a 0x1a4c0d581e08d0f 0xece1d9886491ab) (w 0x109a420c16b1081 0x65c0fe486583e6 0x11ac137848e83fb 0x236628886c691af)) (q (w 0x1df426684f51181 0x236e06082809183 0x12a21ebc3d70745 0x8e414048dd88ce) (w 0x90413f48df8592 0x7462fa84eb03a2 0xb1c11c823d0fc5 0x74614c81d109ea))) (q (q (w 0xe1a11dc23b0209 0x714212424187de 0x1a0441b427f8372 0x5d4163c7db049e) (w 0x13ae0c886e8870f 0x93a374c4711055 0x18223f1c2250456 0x5a4354483780b2)) (q (w 0x238e01e827e91c3 0x23960f4805703a5 0x2e0058173058d 0x21fa0b9c1a70e6d) (w 0xbcc205473781a2 0x52412a48e7865e 0x58c0098009001e 0x18140eb48e990e2)))) (q (q (q (w 0x14c30f4605820a 0x23ae2f381028c3f 0x3ea476c1e30f09 0xc7a477c291006e) (w 0x20643c248f187de 0x1e1c0dc86b49033 0x105445c48f3895e 0x23d61f787bf0812)) (q (w 0x12bc24780b90469 0x23e620a840a91ef 0x3dc47dc0ed051d 0xd761ae888891fb) (w 0x78247fc4150919 0x78a480c19b03ee 0x22a2481c1690a36 0x123a454c163001e))) (q (q (w 0x2416257847104e2 0x241e009800f01cd 0x10fa484c23d03a9 0xac443644c5898a) (w 0x15b62b6828c90db 0x3c485c149049d 0xf3c30d490d8012 0xbbe25782ed05de)) (q (w 0xd5423984510819 0xb400d801d06f2 0x55c0ae80bd060e 0x12bc1c6848f0c46) (w 0x6c051858e8037 0x4f406880cd01d6 0x114c214401b8216 0xa343e1887d043a))))))) (q (q (q (q (q (q (w 0x2741ff8378803b 0x10421180e7011a 0x68c00e867f0392 0x760ae81270216) (w 0x15a42eb80590a85 0x123c00e85790b96 0x12bc33d838d0c46 0x6c093810b017e)) (q (w 0x146200dc3dd0f0a 0x175c0f488b310aa 0x65c1cd85b50aae 0xa440d183dd0f0a) (w 0x6e00d8113055e 0x6c00ec3e10279 0xa8438b87c48037 0x16d42e5856900b2))) (q (q (w 0x123c23085db0af2 0x1e14257867b071a 0x6c1ee811b024e 0x17d412281d48037) (w 0x1a14464802d89ea 0x16d42cf855703d2 0x1e14089839b0af2 0x27600e801b04ae)) (q (w 0x19b402c88eb0d85 0x15e42da856907ba 0x274093811b0bb6 0x6e3c2801b04ae) (w 0x27618988a90525 0x135c342823b03a9 0x2f60f485ef0c5e 0x9c4117820f11ed)))) (q (q (q (w 0x1e6c2ec88b90556 0x12bc2cf838d08ea 0x23d200ec01d0036 0x17642eb82570c6a) (w 0x13d423a86c70d86 0x40c26784cd0cb2 0x19b402c867b0b96 0x167c2b4838d07ba)) (q (w 0x46c2ed85790b6a 0x12bc00d801d024e 0x68c454401b8f0a 0x124c2eb842504f2) (w 0x103c18488b30856 0x2154432832d0886 0x12bc05e850d0a6e 0x155c0f480570baa))) (q (q (w 0x16d43c2838d120a 0xf842bc83dd0b3e 0x23643e2401b8036 0x22a44838292803b) (w 0x7ac4848602817b 0x13d426984e30b3e 0xf743368103099a 0xa5445f40eb8af2)) (q (w 0x15e402c80ea843b 0x6c08d81270b6a 0x12bc1bf401b8f0a 0x3ac1a7876681d7) (w 0x294311821504a6 0x26c1ee886b071a 0x6e00d84af04d6 0x26e0ea84ed0501))))) (q (q (q (q (w 0x94a075c16f0d51 0x754166816504ae 0x90423a85d8845f 0x8ee2ed85d70b3e) (w 0x8ec122c0a50de5 0x13d40ea87f102ca 0x134c26688bd09c6 0x172c2ab883703d2)) (q (w 0x6c3c2839b0b52 0x167a0f4c3dd07c2 0xb2412b823910d6 0x18ac27a8281040e) (w 0x20dc14b84cf099a 0x16a42e585690cda 0x6c3c281e9024e 0x16d41f0857907ba))) (q (q (w 0xb7416b84068037 0x8ee0d0829083d3 0xc1e002800701cd 0xdfe00788711141) (w 0x8ea05ec3130179 0x1c074423b855e 0x6243544473800a 0x13b625784930c7a)) (q (w 0x242a2a1c3131219 0x8fc463461b829a 0x13d446f423d847a 0x18d626784cd0c56) (w 0x163a133c2670e49 0x53a342c0d1019a 0x4c1f946c382f2 0x23fa363c00f0012)))) (q (q (q (w 0x6ec42946f384f2 0x23c30a47178846 0x135230ac45908b6 0x1b5c18f44d5895e) (w 0x125e06984968daf 0x40a3b3c1b91151 0x30c388479b8182 0xad443747f18616)) (q (w 0x15c30048658572 0x172a450c55710aa 0x1fc63f888c787ba 0x150e0b180130a85) (w 0x23260ac815d0405 0x4742b486fb0af1 0x1fc42ab46fb8252 0x4742b485790266))) (q (q (w 0x1fc600d85d70252 0x236606083090e21 0x10ac205840f0881 0x65c0b282f3084a) (w 0x74c0ea86610612 0x138c2f288550e22 0x1bec06084d30cf2 0x16a42b485570af2)) (q (w 0x4a4099811d0736 0x110600d87850fe2 0x1b1c21488d9002d 0x22a40048013001e) (w 0x2014437885307f6 0xc7434a46618ff6 0x21f43d44695894e 0x20ec05e46c78ebe)))))) (q (q (q (q (q (w 0x1fee1ee86fb90de 0x21f241dc2a3054a 0x1cec0d1827f073e 0x20ec16981330406) (w 0x1fc42578129023a 0x20ea429c4410036 0x4a400d48d9854e 0x9b408e87fa91bf)) (q (w 0x68c13686c68ff7 0x1b1c1cf87a88d8f 0x1fec39d81a30ebe 0x9b408e88d911be) (w 0x110400d87f110a6 0x12bc20a862284db 0x9b600d826d04e6 0x9ce0cb842b0d61))) (q (q (w 0x15e42ab866d0e21 0x894330867f0612 0x4a409983dd10d6 0x1fc4136811d04c6) (w 0x14f4457439f8036 0x19b42ed85690536 0x11061cd85a90af2 0x71413f86950955)) (q (w 0x21ac10384410406 0x4a43f8811d0f0a 0x12bc1cf82d30266 0x4ce00d826d04c6) (w 0xa6c08280c10a79 0x4ce1ee8132873f 0x1bec0d1887d04fd 0xb4c3a9886b0412)))) (q (q (q (w 0x4cc094811d1076 0x9b413187f1095e 0x294133401b8036 0x93a00dc26d0036) (w 0x1dd4372411d82de 0x3b42554129895e 0x1ea40df85fc8267 0x80e0e2820284c7)) (q (w 0xc2418582630b71 0x40c28887aa84cf 0xc4c25d867684db 0x1446189864e8883) (w 0x3ea075c15901d5 0x70e15b82d30386 0x14f605580b3029d 0x17f62d781990bc1))) (q (q (w 0x21ca311c20910d1 0x198600781630012 0x1e3234ac79f1055 0x169a358c4b70572) (w 0x1d0a363c5610186 0x102237dc8c90466 0x74a39dc16f031a 0x1dcc2a646138c26)) (q (w 0x186c0bc80ac8a9b 0x37433787cc815b 0x64c431475f8692 0x1dce0e7854e8327) (w 0x22123bac4b31161 0xfe417f410f821e 0x1e3625988dc85ff 0x8ea31ec4b30c79))))) (q (q (q (q (w 0x1054094423b81a2 0x17b604385ec8253 0x1ca2174c2e90d55 0x9a427643f587ea) (w 0x1aae34c878e89db 0xa42394c2650f41 0x214087439d873a 0xba618082e8821f)) (q (w 0x1ca2180c15909d9 0x8c3e944ed8976 0x6fc45447298e0a 0xad44648822837f) (w 0x10b42eb478f896e 0x1e8616d84588f3f 0x15823d4c0c50ad5 0x18023e9c5a7075e))) (q (q (w 0x31427946018672 0x1fc60e4885889e7 0x20023fdc2130299 0xe1a411c1a90e72) (w 0x2382415c1750cd2 0x7b4300483b82b2 0x214e14d88da8c03 0x15742bb83af09e5)) (q (w 0x175a431c5710afa 0xbc2434c5a91142 0x1a0429e472b8e56 0xd061a081de90d7) (w 0x21ce02b88b30a31 0xa32442c2131129 0x22a20ecc24f03b2 0x21c40ec48a18336)))) (q (q (q (w 0x21660a5885883b3 0x1fa324c0ab0c91 0x23c3a340f581ea 0xac41bf48b184aa) (w 0x6841bf48d98522 0x65c0a8437f91b2 0xfca0a8c293051e 0x20821f9c0d70196)) (q (w 0x84c14948d981b2 0x237611380fa91b7 0x235246fc35f01f5 0x1b8246ac1ab1126) (w 0x8a43db46e1811e 0x236606e88d88f6f 0x2386045808d08bd 0x128a475c5c70799))) (q (q (w 0x2282413c8270076 0x22860f181e50316 0x1cc2394c0070e51 0xe1446547318426) (w 0xb5c1ba48f58972 0xba419e48f785b6 0x180c0f585be85d3 0x16fe0f5843e867b)) (q (w 0x1da410a80db0c8d 0x3ae27580ea8c8f 0x18023b4c38511ed 0x2a43c9460180ae) (w 0x21660a988588f27 0x216225fc1f3097d 0x23dc3f24859829e 0x1abc22d47e585be))))))))) (q (q (q (q (q (q (q (q (w 0x12fa357c48f0d72 0x543eb48ff8542 0xa02483c2dd05b6 0x1eac2e84909817e) (w 0x1ea42e8490b8bc2 0xe5434d85ce8f53 0x173e2a086591216 0x16e42de842d1051)) (q (w 0x1d82414c5630b66 0x15440f9809904b6 0x4ac09785a30ab2 0x14542bc412b8262) (w 0x167c2eb855b1166 0xa6442a84be8263 0x12fe2da85d70aae 0x1bd4069c0d30d35))) (q (q (w 0x175c45985790532 0x1e1228ac5b50b96 0x20dc20e805103fa 0x135c29985570c12) (w 0x31c28b85130e22 0x22cc2bc842d0dea 0xa0a0fec5cb0bae 0xf4220ec0c50536)) (q (w 0x15c28c4559822e 0xc942e383d48e23 0x1ba1eac5e907de 0xf84258406f87ee) (w 0xfbc19288ea8ec3 0x133441b48eb8bd2 0x1d5a486c78509ea 0x1ab230cc2810c32)))) (q (q (q (w 0x19bc39546ad87b2 0x243e1a6821a8e57 0xf1446584310915 0x101a488c4b90782) (w 0x244e20982f508a2 0x1f5a069c0d30f55 0xddc36280b107d6 0x132c29f83430a8e)) (q (w 0x1e4c13e830b0d36 0x16d229fc5d707c2 0x23ac28a853f0532 0x157a29fc3ab0a76) (w 0x125c3d5455f810e 0x49429f4497885a 0x1cfe1f0873e922b 0x156629f89150ab1))) (q (q (w 0x116248ac6510a7d 0x7f248bc48b07fe 0x14fc1d5891511d6 0x9bc487453f8ab2) (w 0x1594247845908b6 0x1643c245598976 0x245648b8374921f 0x14fe29f853b0b95)) (q (w 0x166404b81070b01 0x1e44332825500a2 0xb22083c74f02ea 0x81c08385a10472) (w 0x65c2fe82810f0a 0xa0c2f784d70992 0x1784485830b0a2e 0xeac1ea87a90cce))))) (q (q (q (q (w 0x41e29f85d104fa 0x1ebc39589131221 0x177c08383c1078a 0x14fc2de85db0a7e) (w 0xa0e1ec85da820f 0x176c25e853f020e 0x41e29f82830a7e 0x45425f428387ca)) (q (w 0xf441d588eb0a2a 0x1b121eac6d50506 0x7f428a44bd8616 0xf541f183e10756) (w 0x20dc2bc41fd820e 0x23ac0fe44bf8b96 0x41e08383d507c6 0x41e08382830bb5))) (q (q (w 0xfe4337836d080d 0x11b41e741fd87ee 0xa0e2f483ef064a 0xefa17bc0b305ed) (w 0x119c24588cb0826 0x1b8c08343d58966 0x1456135813a87c7 0x13f229fc4130791)) (q (w 0x189227ec5b510aa 0x6a2ccc36f0abe 0x9ec0e0861703be 0xd4c3f3822b057e) (w 0x185420083ff06f2 0x245c1bc42bf87b2 0x122c28a82be8b43 0x166425984670d72)))) (q (q (q (w 0xf841ec827d0c7a 0x119c24588cb0a7e 0xafe1f181070966 0xd4c1ba859906f1) (w 0xc9420983ff05e2 0x1ae42ac88650a42 0x119c31e88cb0916 0x41c13e82bf096e)) (q (w 0xe0e1c183be857f 0x1e121f1c0a50fb5 0x1c9c22e44b78cc6 0x145c2648281040e) (w 0x175c2b480c50f56 0xa5423383850966 0x12cc23383570fce 0xeac08382bf070a))) (q (q (w 0xe1e1c3878486af 0xafc1c283570b95 0xe4c28785b686af 0x95c18582950576) (w 0x19dc2ee86390686 0xd5c1e485cd0cde 0xe2408384b30756 0xe1414142bb857e)) (q (w 0xa0e15d82bf020e 0xa0c1e5806f0791 0x41c15f83890576 0xf641f288f680df) (w 0x41e17082e3079e 0xb8c1e683d90ed1 0xf1c2e1428385c2 0x1be03781070506)))))) (q (q (q (q (q (w 0xf441f3863f07a1 0xaee061877c820f 0x1c4215fc33911fd 0x16e42a9830b0672) (w 0x13a445f42e18ee6 0x83c0cd831285c7 0xe2641a873486af 0x1cd21e3c1730f39)) (q (w 0xd5c14743e58146 0x5dc03043578522 0xf9e307858880c3 0xddc1bd83430e31) (w 0x5e4059862889d3 0xfc066814a8a1f 0x12f228ac8810f02 0x53a28bc5130a66))) (q (q (w 0x5cc1e3853f819a 0x114439087ae8ab3 0xe14488872b1196 0xf641e083c50972) (w 0xf1607b85588783 0x175c25e86890d35 0x1b641e245998bb6 0x105411a886e878b)) (q (w 0x1834077819b090a 0x1564147828d05f2 0x53a077c45108ae 0x69c29a8415110e) (w 0xaac15782931152 0xd3422b80ef01e2 0x16a425883c507ee 0xbe430640ef8782)))) (q (q (q (w 0x156414a8598846b 0xfac0778483046a 0xeac1e085a90962 0x7940cd886e81df) (w 0xde4205801f082a 0x53a1e2c2f902ee 0x20541b981a70122 0x1ae4249840b08a6)) (q (w 0xabc437816b082a 0xf142ac80f101f2 0x175a07cc4af0f06 0xfac14681970a52) (w 0xaac157886e878b 0x115c22886b9078a 0xf041d580f90686 0x1f1c27e40f9895e))) (q (q (w 0x7340fb81e70b6a 0x103c20a886f0336 0xf162ac8177110e 0xf1227ec16b11f1) (w 0x21bc157819b1102 0xc94193878309fa 0x3e43a6836106ce 0xf042d483f701de)) (q (w 0xbe40bb840c81df 0x3340a5828c81f3 0x5cc1e383c58c1e 0xabc420809c82e7) (w 0xbb407c817301e2 0x3bc2e387bf079a 0x41c1e0806f0b52 0xa44068860e813b))))) (q (q (q (q (w 0x15c2ab40ef851a 0xb3427a85f503a6 0x20c408a877305c2 0x114c248825704f2) (w 0x21bc2f681b10c8a 0x65c3c283770f06 0x183c469814a82e7 0x145407781730342)) (q (w 0x16a41ba83ff0db2 0x1bc08383c1013a 0x12f4292860281df 0x176c2eb85b50f8e) (w 0x14fa0d8c3eb02e7 0x6c43c2427981a2 0x15f2170c3c10a2a 0x1e121e3c581097a))) (q (q (w 0x3bc170850f02e6 0xf0404e83eb0b52 0x9ea077c06f020e 0xb8635c848f02ba) (w 0x23ea292c79f0bb5 0xf042d480ef08ae 0x1682077c06f020e 0x2d422b84530362)) (q (w 0x145413c87bd051e 0x123c22988fc8363 0x94205841504f6 0x143c17c878306f2) (w 0x12bc00d806f0b52 0x1144170856c8a6b 0x6c257853508ae 0x5cc03785a90a1e)))) (q (q (q (w 0x6c3c281b10a1e 0x16a407784af07c2 0x41c1e0809d07d6 0x227c08e40ef80de) (w 0x3dc077411d842a 0xb8c34d40ef820e 0x6c6287851482e7 0x155c18588550e21)) (q (w 0x1dcc0cb82e18bae 0x32c171c1150522 0x49c17044518f0a 0x1ef414880b5032e) (w 0x16d43c281eb0d0a 0x15e4185805909d2 0xf1229ac7850bae 0x114429a43c581a2))) (q (q (w 0x14d61d583c10b52 0x1417c80890819 0xf042d481b10a6a 0x8ec00741b181ee) (w 0xf161e283e68a6b 0xde422a80ed0b11 0x143c20686af004a 0xf1222ac5a905f2)) (q (w 0x14d422a83e701e2 0x6c4257801b0252 0xf042d487bf05da 0x7ac02c87f481e3) (w 0x167c3e385790ab6 0x2642cb41b18b6a 0x14540d8878485db 0x6c21e2c451071a))))))) (q (q (q (q (q (q (w 0xb8c0d844518196 0xf14287878508a2 0x3c407b838d0782 0x3bc2e383cd0b52) (w 0x41c03783c1013a 0x2741e085ca813b 0x3b41ab409d820e 0x12ec258887b03fa)) (q (w 0x179417040ef854e 0x3b40968291032e 0x16a40778785054e 0x2741e085cb0782) (w 0x52a04ec10700de 0xb2c2da40ed834e 0x79c14a880081df 0x1ab447540f18592))) (q (q (w 0x6ac29e409d813a 0x16ac1c183d481ef 0x1de2083c06f013a 0x41c2d441b18e9a) (w 0x164136406f80de 0x1540f9866a820f 0xf843d284b085c3 0x3c607882cc85c7)) (q (w 0x2721c1c4d70a59 0x21bc28843c18dc6 0xf641f0813a878b 0x14840e28800879b) (w 0x1ae405e82b10336 0xf341c689050036 0xf041ec83e105de 0x27423384b300de)))) (q (q (q (w 0xbbe1b08624817b 0xefc18380b50fd1 0x2d21e0c3d9024a 0x24542d083e1060e) (w 0x1f0c1e087e706a6 0x9bc13b81bf0e66 0x1d3431e848b0d72 0xaa445a8639064a)) (q (w 0x119c259806f017a 0x18e40d840b5813a 0xf2c25984670566 0x12cc15986390792) (w 0x2d604e806f016a 0x2f63c0803f1101 0xab4158811d10dd 0x1fcc287814f017a))) (q (q (w 0x1bc23388cf069a 0x1162037c09d016a 0xb6c141809d88ce 0x52a037c06f05ba) (w 0x2d612a85e30156 0x95412b82070d19 0x94208ec1750fb6 0x6c647488711026)) (q (w 0x6c40b4881504a5 0x9be00f888c8363 0x1e12141c88f09b5 0xb743d043079142) (w 0xf261ed84b08783 0x89422082a50435 0xebc20e422585a6 0x16b400e8560879b))))) (q (q (q (q (w 0x39434c401d8b4e 0xf5602a810481cb 0x19aa1edc01f0e51 0x8f40f58603005a) (w 0x1762016c05903d6 0x176211ec4b107b2 0x189a11ec23d0972 0x146220ec05503e6)) (q (w 0x1d82220c30b0332 0x179c3ab44518976 0x79c1c344558c12 0x7b41c344db84ae) (w 0x136c16441ed83ce 0x123a164c2cb117e 0x1f121c3c25f0af6 0x82c44a44db8bce))) (q (q (w 0x1fc024813a8a23 0x145602c832e8093 0x9441bb822910ed 0xc6c19d45198966) (w 0xcee06a887e8637 0xa29ec18b1075 0x204018801902fa 0x41408181d503a6)) (q (w 0xe11084d70c5e 0xb2a00cc18107e9 0xe2f782cd0006 0xc62f7862f045d) (w 0x20624985190921 0x24a082c00d10a1 0x3ec1ad82270172 0x34148828f006e)))) (q (q (q (w 0xa8445f417d81a2 0x74e1ce84248303 0xf22113c0df0749 0x1a4319422f8972) (w 0xe761ec813a851f 0x7921e4c05d1201 0x93443881df11c6 0x145c38443f5834e)) (q (w 0x146605985868a2f 0x14fe2da83af1095 0x11ee22e847b0961 0x10322acc26904a1) (w 0x1f440f0457b82ea 0x14402c83068b33 0x14561798514860f 0x11c4247822b0951))) (q (q (w 0x16ae0ea87848b43 0x26007800910b5 0x155c2eb88bd0af1 0x176604285868b9b) (w 0x22922eec0db06fd 0x19b446045df876a 0x17862da859f0ab6 0x17a61348169058d)) (q (w 0x21e20f9c1f30885 0xb4a2fec4af04c2 0x12bc43a85fd03b2 0x5a4340806883b3) (w 0xa8c0ec46098ce6 0x2340aa41d982c2 0xffc24546158f06 0xa940fa88008c4b)))))) (q (q (q (q (q (w 0xe0c25e46278336 0x4d609a801a8707 0x7940c6805111cd 0x1ba231cc16b0f82) (w 0xaac3fe467382ba 0xcd42814685855e 0xfbc3dd4689866e 0x1ab63f686648d33)) (q (w 0x1a040f2805d0409 0x13f236cc1a70d5f 0x1602374c77106d6 0x1bd42b0470990c6) (w 0xaea2b3c55d0ace 0x18b442942bb8df2 0x76612e81d88c5b 0x7d40cd82a51199))) (q (q (w 0x22fa37cc4af10ea 0x96c3fa471189ea 0x1c9e0d687fe8e33 0x1b2394c4bb0ee1) (w 0xc4c3c388750402 0x12ec33b82090e52 0xe435a47298496 0x21d40dc820100ce)) (q (w 0x7c10483130f0e 0x7e12584bb0cee 0x1054033c36b0815 0x7e1268729003e) (w 0x17403183e3027d 0x7e031801f0496 0x19dc10482830625 0x1ba4126824b0972)))) (q (q (q (w 0x19a200fc01f0972 0xf8e109814d049a 0x137410181330271 0x4ce15884af11e6) (w 0xc4a101c4130925 0x2cc1f144dd882a 0x1ad60f5869e87c7 0x1ba61ae88df1111)) (q (w 0x1ca62da85250b7d 0xd3a395c1e50f09 0x7c332434f86aa 0x1e1400fc3e3034e) (w 0x3ec00d809286ab 0x1d341e5817c8e67 0x44068837f0ee2 0x11f4205417d8cee))) (q (q (w 0xbac1dc87e70797 0xee41e584a88773 0xdae008874d06d6 0x82421a87710625) (w 0x44218824b0cee 0xdac249848f08de 0x9341f1867702fa 0x74a1dcc4ab0496)) (q (w 0x9b42e541d3835a 0x15e2136c5790bae 0x9b613683cb80b2 0xeac14880bf01c6) (w 0xdac247849f03a6 0x5f41dc824d0cee 0xf8c058824b06aa 0xa2c3b8837e83a7))))) (q (q (q (q (w 0x9340be836b03a6 0x5f6125867707c6 0x21fa0e9c3650ded 0x226433b818d0ece) (w 0x344104824b042a 0x6840e6436587c6 0x74c1e8836509ba 0xc74193832506d2)) (q (w 0x441ae848f0e9a 0x92c44c867707c6 0xc9e10a817d0412 0x123c05c835b0125) (w 0x82410986e901f6 0x824125889a86cb 0x9b21b5c21502fa 0xa4405f80e30cf6))) (q (q (w 0x11c1b2426d8342 0xdac189826d01a2 0x2c41f18209064e 0x5f41aa824b0cee) (w 0x134c33c843e808f 0x9b407f857884db 0xb4c02487730736 0xc4c00d827f0326)) (q (w 0x19dc04b84150962 0x10ac419840f039e 0x2fc01c8041084a 0x226402381ad0522) (w 0x14104821502fa 0xd54058824b07c6 0x11e0f585bc8083 0x1b7c1ba83330a29)))) (q (q (q (w 0x165c269850907b2 0xe142478877012e 0x5f617486de81ff 0xd7433b82d30402) (w 0xe14247888905d6 0x64e12582150082 0x6b41d3887d0849 0x7ac386842b105e)) (q (w 0x15cc2ae85810542 0xd7443b835501fe 0x2c40208385091e 0x92c10a820907c6) (w 0x34447741938326 0x22241ae819306be 0xf8c1258385091e 0x1c4c21c41938082))) (q (q (w 0x1040c984ab035a 0x18441f4426d87c6 0x38c1a7838507b2 0x12ac237826d0522) (w 0x4410982150952 0x104125867707c6 0xe3c101426d8326 0x1040c9826d077e)) (q (w 0x92c33b83e30022 0x1cdc0e983d08083 0xc741b4841506fe 0x123c246874d070a) (w 0x64e33b801105aa 0x1dc418982a50275 0x10433b84b10036 0x92c0588355039e)))))))) (q (q (q (q (q (q (q (w 0xda425841d38412 0x1c442da41d383a6 0x21fa101c597099a 0x8240e982b31136) (w 0x10414282870cee 0x1c6a0e9c2150496 0x16042bb88bf075e 0x118407f85730aba)) (q (w 0x21fa07fc385091e 0x19dc07f826d882a 0x21dc1eb82951132 0x74c1048385091e) (w 0x2c41aa82850326 0xa1c10a824b07c6 0x4dc0be40ff8082 0x123c44482eb01fe))) (q (q (w 0xa141438193070a 0x85412583e30082 0xe1424740ff83a6 0xdfc1c28770826f) (w 0x10414381d301fe 0x1061f1824b0cee 0x135c16585970ae5 0x197c18240ff8bde)) (q (w 0xbcc0b386f10b2e 0x10ec2bc83750dd6 0xa1c3ad82af10fe 0xff405884bb012e) (w 0x222417584b908f2 0x12cc257820910ee 0x1d6a0bec2150082 0x5f4148419381a2)))) (q (q (q (w 0x10425d84b90326 0xc4a0bec3e30162 0x6b40d081670dd6 0xf8c10483fd02fa) (w 0xfe4136417d842a 0x654101880483a7 0x25c0e9807700f2 0xabc14a806d0f0a)) (q (w 0x19c248406d8522 0x1d6c01c806c80cf 0x12e4126824b0412 0xf8c058801f0976) (w 0x12942da406d8082 0x7c0be878480f3 0x143442a832c82fb 0x3fe3b9839b01fe))) (q (q (w 0x4ea101c3030635 0x3fc101807f016e 0x1f3c0e380450612 0xa4414a81d30fa2) (w 0x7c3c284b3012e 0x10425d84b900da 0xf8c0c983e30162 0x2c402084bb0972)) (q (w 0x5f4126824b00ce 0x1060b38408803f 0x6b402083f909b9 0x82410a801f0342) (w 0x19ea00fc3e3049a 0x1cba020c0e301a2 0xfe42044045835a 0x1b60ba828280cf))))) (q (q (q (q (w 0x19dc27682490db1 0x1b40d8815b07f2 0x7c1048215034e 0x227c033831280db) (w 0x7c104825304d2 0x92433b889680cf 0x16d2033c01f00ce 0x14dc39440b787b2)) (q (w 0xf6402c81eb0062 0x103c05b83d90af2 0x85444c801f0f0a 0xf6409c40ff8412) (w 0x3fc3c381350402 0x92444c8401008a 0x8ec0af8209042a 0xe72036c06d00ce))) (q (q (w 0x94c13582650476 0x19e00f806700da 0x225a036c4011131 0x7c104831304d2) (w 0x19e1f0806681ff 0x42e132810b11e5 0x19c12981790b1d 0x84c2578265003e)) (q (w 0x1e1c100813280cf 0x57c0ab84af04ca 0x19c08586f90036 0x99433b80fe80cf) (w 0x150a033c4af00ce 0x55207fc1d902d2 0x188c0d685ed0e72 0x3fc2a186750546)))) (q (q (q (w 0x5bc13284af0cee 0x12bc32082510dfe 0x3fe13280671186 0xaa432285ed0b1d) (w 0x99412886ff01fe 0x1d4c037406780ce 0x17dc0d940ff895e 0x98434081df058e)) (q (w 0x150a085c1f902d2 0xb1a099c7fd059e 0x5a4130883b0782 0x128415a813303f2) (w 0x1d0a099c3fb0572 0x1b6a09ac1f5107e 0xf3209cc5d70616 0x108c21081970612))) (q (q (w 0x56e12e87da8277 0x5d40afc369070d 0x18220adc4af02b6 0x4cc160800b025a) (w 0x150c2fe81f90216 0xf8425782650cee 0x2e0ad813500ce 0x150c085c3690ee1)) (q (w 0x1c9413284af0cee 0x99425786770a86 0x13c426388368267 0x26a09ac0c70502) (w 0x15a412980c502ca 0x179408b810d00ae 0x4d42bc81210aae 0x16a413283dd0b96)))))) (q (q (q (q (q (w 0x26e033800b0f0a 0x12ac18e846f079d 0x175c2ed827f0d62 0x15a402b84410536) (w 0xf7c08b85cb10aa 0x7140f38295095e 0x1302086c1ff0aae 0x1aa42ed8453092a)) (q (w 0xeac0b284ab1186 0x19e427186f503aa 0x133c26983090cb2 0x173441b827f0846) (w 0x14c0dc81c503ce 0x12bc132810d0af2 0x19c00587850b52 0xa543a181ff0aae))) (q (q (w 0x187a029c8c70266 0x1b2086c5570bca 0x1a0c2eb87170c0e 0x1b242ed84cf0c56) (w 0xae40dd81c90182 0x7fc09682d30ad2 0x16a43c284af021a 0x93c0b2800b00ce)) (q (w 0x26c1038251012e 0x2314132813300a6 0x14c04d820704a2 0x13cc2b4405384ca) (w 0x16a42e585d70bb6 0x10b42dc406d8cf6 0x111421e804703d6 0x18c4445885e808f)))) (q (q (q (w 0x3060fb87848137 0x6621f82fb0031 0x4360c2868b1151 0xd02045c08b0295) (w 0x179208bc7fd02d2 0x1a52092c121024a 0x18b4364413388ce 0x159c14d85d0826b)) (q (w 0x18ac32c8281072e 0x56e45688af099e 0x230c00fc01f04a5 0x9c314417d84ca) (w 0x21bc32140278052 0x85435981bb021a 0x1af2014c22b030a 0x17b40a5814f05b6))) (q (q (w 0xa43c041859102 0xa610a825104aa 0xbda00fc01f049d 0x6fa0c9c2f10e9a) (w 0xf7432441b187f6 0x74e06d83f2837f 0x1e4a0ecc3dd0bf1 0x12cc32e41f987c2)) (q (w 0x8061ef822683ff 0x2362113c4bb11ad 0x44082423b87c2 0x92e25985a0820b) (w 0x22205ec0bd0309 0x14323408991ee 0x93e0068730830b 0x4ca12ec4b30ce5))))) (q (q (q (q (w 0x232c3a841338966 0x260b1800884c3 0x4da0b1c0db104d 0x4c42e541378972) (w 0x9b625d84c08263 0x21ba143c3dd0fc9 0xa6e25482b1055a 0xdf406c82f9029d)) (q (w 0xd241ee875f0f9a 0xec3cb81528547 0x3142b442a98e16 0xace1b98252818b) (w 0x1faa119c2330ac9 0x12c2160c5570bca 0x194425d800b8016 0x19e43bd826c858f))) (q (q (w 0x4842ef84bf09a6 0x1d7415a878f0826 0x12ec132867708e2 0xb1c3c285a90b86) (w 0x14c258426d8ca2 0x194425d826d056b 0x194403384b084db 0x9b613680678976)) (q (w 0x4b42a581350ad1 0x94c0908207012e 0x16a403982651186 0x232415a407382fa) (w 0x12ec13685db00e6 0x1f8c15a40738ca2 0x194425d80730e86 0x172c2aa842680e7)))) (q (q (q (w 0x5f62d485570af2 0x194425d800b00e5 0x1bec2f983588017 0xcbc24684ad05e6) (w 0x1394273850b081e 0x215443482c100ae 0x59413285e50aae 0x2c0ba87850bb6)) (q (w 0x1ce32884bb04da 0x15e402c861d0f35 0x15a42d481650242 0x5d43c28073025a) (w 0x8ca090c6510016 0x944258805306d2 0x133c3158853040e 0x1d0c2bc80590f36))) (q (q (w 0x176c09081e7024a 0x1cc09685690b52 0x2c0ba878504ca 0x19c25d865104da) (w 0x14e1f0813e8017 0x54a033c55f08b9 0x245a039c0b30156 0x874255412188d2)) (q (w 0x133427a806d086a 0x1b62bc85a9115e 0x4c200ec01d0ae1 0x7433d85b50016) (w 0xf641f08578803b 0x8762e28394824b 0xb141ee83d90039 0x11f41bc401d87c2))))))) (q (q (q (q (q (q (w 0xf2409e423388b2 0xf8400886270a6a 0x4618983d90036 0x9963dc818d0f81) (w 0x7f400d81a70022 0x4610c83d90b1e 0x189c2da825b01e1 0x1b5c2eb40f18b86)) (q (w 0xbd419882f11166 0x1e143ef805905e6 0x133428484f501e2 0x684336810109a6) (w 0x1b441ee83130a6a 0x8642c785c303fa 0x167c008855b0132 0xf641f08579042a))) (q (q (w 0xbb42ad40118252 0x1e1c2da40f18af2 0x75412b825b03ce 0x134c26184e3048e) (w 0x16404c80f109a2 0xc4c2bc859f0ab6 0x1e14206816502e2 0x4407c82f90036)) (q (w 0xf842578207042a 0x12aa008c1fd07b2 0x3e625782b110da 0x5c634881a30d31) (w 0xabc29987070519 0x125c1cc867b0a26 0x176c3cf85d70616 0x2fc07c81710b96)))) (q (q (q (w 0x10340c48661101a 0xd0c1b68461080e 0xf74008845f08b6 0x460fe80ff07b2) (w 0x7dc0e282e50655 0x1f7c0ce80350e3a 0xd6239853901d2 0x67c0dd87330ad1)) (q (w 0x23c4219813b0642 0xcdc27f40e984c6 0x19e4299843d097a 0x125c1cc83ad0a26) (w 0x3a43cf85d71166 0x172c2d485db018e 0xd42bc85d30b82 0x11fc17882510632))) (q (q (w 0xf7422387210c9e 0x1b4407f83d907c2 0xdbc1a182db0022 0x103c22d8461069a) (w 0x7f420381890cc2 0xd622f836d081a 0x9242578361091d 0xd3410d840d0ade)) (q (w 0x3a6008803506da 0x1024206847f0565 0xd9c20184928277 0x8cc2034171895e) (w 0x93412481710343 0x3a401a84590276 0x22b436088ae8277 0x91e074809c8467))))) (q (q (q (q (w 0x96e028867b0039 0xf641ee8633056e 0x77403a81cc84db 0x30c24b407580d2) (w 0x169c2d785ad0ac2 0x19ec0928131039b 0x1d40f081bd01f6 0xf741ec80ff07c2)) (q (w 0x78407d825a80eb 0x9b403a81b10396 0xf641ee827b03ea 0x1a3203ac17b01fe) (w 0x73445688290cce 0xa3a0e5c67b0af2 0x72c02780fb024e 0xf641ee80750eaa))) (q (q (w 0x95c0bd83e101fe 0x49e0cf869880eb 0x5ec201817100ea 0xcaa03ac36707ba) (w 0x137c034804d00f6 0xc5c1f080ff067e 0x164036404d87ba 0x19ec38481cd1052)) (q (w 0x1b402c801c80db 0xf74257867b0e12 0x761f080ff07b2 0xcbc32b852f008d) (w 0x3d4199857900b2 0x70c07d813f0382 0x1c4017801d009e 0x12bc026801b0f0a)))) (q (q (q (w 0x761f080ff07b2 0xe6c309815b0d8d 0xbc024867b0ee6 0x1e1403882d301f6) (w 0x65c0dc81bb0036 0x49c18482030642 0x7417e82630d32 0x1d4204840f08fe)) (q (w 0xc4c17881a105e6 0x21c12381290e42 0x1c00688e10106 0x118409d89070fae) (w 0xd410380e908b2 0xf7425781fd0022 0x1b4407f83d907c2 0x760c1851a8023))) (q (q (w 0xc5a017c3d900a5 0x6ec1694035807a 0x6c13b81f503be 0x340344047895e) (w 0x4e42e54049800e 0x2154387404d8af2 0xc2c027c5790aae 0x7dc029c5cb0bae)) (q (w 0xf7440183ef10de 0xf8443782dd07b2 0x1b614880bf0022 0x3c2038c3ef0021) (w 0x167c2eb80758706 0xf7403dc5cb0bb6 0x1e1403883d907c2 0xfac1ec806d0036)))))) (q (q (q (q (q (w 0x44229829b042a 0x1e12036c4af01fe 0x68c0cd801b00f6 0xfac1ec83dd00da) (w 0xa6c1f0821510de 0x12bc07f801108a6 0xf642f0812480db 0xe2c245407b87ba)) (q (w 0x53c1e482e50656 0x77c01a80210802 0xb7403d801b0c66 0xa5410a821907ee) (w 0x7240e387d1050a 0x3fc229829b07ba 0x1b415282af095e 0xfbc00883d910de))) (q (q (w 0x1d43c240358022 0x1b62eb85cb0036 0xa54157867b01a5 0xf84036819b051a) (w 0x4440680bf07d6 0x3e42ed83dd0b96 0xf642eb859f01fe 0x1c401a801110de)) (q (w 0x172c08385d680db 0x26c3c281250cf6 0xf84036850f04f2 0xf7440680bf07b2) (w 0x3fc437803501f2 0x124a01ac01100e2 0xe3402382770802 0x13a023c3d9095e)))) (q (q (q (w 0x172c2d480c7025a 0x13e2eb88b30af2 0x13c33d80470261 0x21bc1ec83ef0b52) (w 0xf7400583e10022 0x149c20f4047806a 0x175c25f8199099e 0xfac027c5cb0b52)) (q (w 0x1e32036c78507de 0x21bc07f80470572 0x72437740478022 0x4443780758f1a) (w 0x31c029407b81fe 0x7dc2bc85cb0b52 0x1d5c12c81ee8107 0xeb42f785030eb2))) (q (q (w 0xcdc19a80d30a5a 0x17042e985250836 0xa642eb830b0b1a 0x65c277409b8bb6) (w 0x26c026805103c2 0x16d41858299018e 0x176c2cf85a90bae 0x15e4041804d8b96)) (q (w 0x11c00d807b07d6 0xf64008886f006a 0x441f783dd07c2 0x1ec023802e80f7) (w 0x1ee38c855a805f 0xf641f0804d0af1 0xfbc023803507d6 0x44017886f03ee))))) (q (q (q (q (w 0xa64460402f87ba 0xf74017806c809b 0xf841ec80350022 0x4443780ff00ea) (w 0x1b607f8074805f 0x14402c86550f09 0x5d4041886a8137 0x31c14c8785023a)) (q (w 0x176c2d485b5009e 0x1b41f785790b96 0xf841f583d907ba 0x21bc01a8047005e) (w 0x1ec2cf402f8022 0xd62bc85b503d6 0x18a408b804f0f09 0xfdc1f583dd003a))) (q (q (w 0x44038816f02ae 0x42c1f083d9005e 0x13a023c02f095e 0x4403883eb07ba) (w 0x124a027c3e107b2 0x1054036c4fd06ce 0x1e1441c807b895e 0x1c4027c02f009e)) (q (w 0x107c29583308107 0x1442e585d71166 0xbcc40a88a1032e 0xf740b584fd00f6) (w 0xbc1fb83eb07b2 0x1c6041801100e2 0x1c400d80350f09 0xd61f083d9008e)))) (q (q (q (w 0xd41f083d90795 0x15b201ac0710f0a 0x119c41e404788a6 0xd401784af082a) (w 0x9d4023848c80e3 0x15a4153887b082a 0x172c2eb85db0a2e 0x13c0ab83eb095e)) (q (w 0x44017803500e2 0xf842bc83dd07b2 0x4600883ef07b2 0x12bc3db82ef0495) (w 0x3ea017c01101fe 0x14b402584d70da6 0xbc417084bd0aae 0x15a41f784130bae))) (q (q (w 0x167c2ad80990576 0x95c115822d04e2 0x122c247876b0b6a 0xd0c1b08347044e) (w 0x12bc22d845d07d6 0x11ac2bc85c302c2 0x176c1f080ff0022 0xf641ee85cb005e)) (w 0x6b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3874194599633979097127),(1,8782530966338704686193726175043598),(4,8412526041763293757582),(5,1581239),(7,1026919682631073931),(8,16309280948),(9,1026919682631073939),(11,657604719695413264),(12,911156512899798751023703883810),(13,123160269013145),(14,100617193595030),(15,102816686727334),(19,1094484123408851079),(20,1094477526070411414),(22,35737819275295),(23,16980533471),(24,130872972157190267312922638),(26,16309280946),(32,9298167922280885215325),(34,1135036313881763979),(36,86871284777103),(38,37781330205429360616488985),(41,8634085152669972955162),(48,96768768483463),(51,9003105598140916899991),(53,549697971582620330679600234630),(54,9445777923460736344233),(55,16309264602),(57,873798944634888330),(58,139104530170029),(60,1008911880117264445),(64,73148572375853143183253654),(68,999917877820973194),(69,7158142938951252525190),(77,100617125355535),(78,139104530219218),(86,7158165463546727645322),(90,58639654561377445085495434),(91,14966849600),(94,8965964399369407094918),(96,97318390079534),(98,1008892084545347611),(103,707150362641645626),(105,4612167954171158822938),(114,8191340764260302307484),(117,1089995367121346729),(118,7158178969948368552070),(119,1441275038946263088),(123,8670992132375961755799),(130,96768768565387),(134,68915671633577930871070874),(135,85222285762590),(142,55314813283370765346365466),(144,9445827459210293166279),(146,1826846),(149,8301872589015544684575),(153,1139544312092524721),(154,4611951758295274070038),(155,16376406200),(163,23757471843),(164,873790146729820294),(165,873792345753075846),(166,873796743799586950),(167,124804368777350),(168,56523849801464234482458638),(169,873793445264703622),(170,873797843311214726),(175,9445737369073656053911),(177,8080520683831348682891),(179,16242262243),(182,68915671629080378624761991),(185,4612167954169413992495),(190,554663030919919803777723793430),(192,1441220604597755933),(194,1094477526070452363),(201,68916963027277874208366727),(215,837765199746654346),(216,130304208887976),(217,1053944578930204810),(218,1053944579064422538),(219,8966135553747634798738),(223,120411020255379),(232,37781330205429361757511722),(233,842260551895662620),(236,133605428519114),(244,1900739),(246,873799495060955153),(247,15089887047994768236578),(248,157240564899854),(249,1657384041869484049),(252,133605159592083),(255,139104530268376),(256,990912328102273183),(269,837769598330101906),(270,3394610782210705539086),(271,1089973376486105234),(274,633883637574132679281430823058),(275,133605159870645),(279,1843359),(281,65892212823396703455666190),(282,15570690183),(285,986388934379659398),(286,1982578),(288,139104530292918),(290,12282282137),(295,76473192009125538680750227),(302,139103925928117),(304,9445868005901865820376),(305,133606435012781),(306,124256559382697),(307,8965982406065160544320),(311,824254950485975175),(313,8744526850458294542350),(316,1022419930287661190),(319,129206173704365),(321,842269349196906635),(323,8966144560948903051468),(334,123617277192009961460531234),(337,8966144565347150454934),(340,579423041738413814411210932367),(350,633901773675279393490155708573),(351,4612167954169413738513),(356,1441258545667907644),(367,133605361385670),(369,12215115830),(370,15034097808),(383,133606300934298),(384,9335056922773676286121),(387,68915671633582328580923407),(393,1026919683100868776),(394,8634076146023963771018),(395,128657491845258),(399,129207784546474),(413,68916852234211894783967389),(414,292764765259087886),(415,130303873360038),(418,8412665669296741482634),(427,73450656103665879947215002),(447,76472970648196653763477643),(452,999917876344643719),(453,1026940025743884441),(461,86871082655759),(463,37781108803954885181751310),(464,9335147001365508333762),(468,6862977020473640075402),(472,133605764063437),(473,1013430326238879898),(474,9335079443522806939842),(475,8412710713539151020189),(481,100617126535338),(482,9335147001362890719400),(483,109417084888066270725627934),(485,123155905896463),(488,1135030266232520860),(489,1094496769940324502),(490,157232243326993),(493,1089993170245247111),(498,122060287451271),(499,601709588411321238805166506118),(502,118760544657558),(504,711649014735487006),(506,4766930814040091064588401508540555),(520,197919140020263),(526,292766963208470545),(527,1630361895557619754),(531,202317119225873),(539,138554371817644),(548,4612203982417885093917),(551,9445872510601139028172),(552,1581215),(554,37782289463144991978414094),(566,139104530219221),(571,26307608630),(573,1094496769336090802),(589,4612208486017445355549),(590,4612172457219889520669),(593,100615985512590),(602,2072801),(603,127556637876270),(607,10552546536335765626927),(610,176478864867376),(612,3547451),(613,4612167954171159003196),(614,3383583),(618,134155385372825),(619,3547423),(620,1008926723725811846),(621,1445705510245605390),(625,3481903),(628,67103352657642289470455822),(629,124257230577833),(637,157784281120816),(638,13288988841),(640,3219811),(642,3023183),(648,101167352160403),(652,7084373966059203543104),(654,1053922586415644778),(655,9482720952853525373111),(656,139104530301116),(658,138554170409069),(659,3416427),(660,3948044635120968810538),(664,2398346977998698528794),(666,8412557569709195894923),(669,225),(670,8929061901823307538601),(671,7084265865370938335296),(672,3416445),(675,3383659),(678,37782326473739374294351901),(679,105564794388529),(684,100617260703894),(687,102266997989527),(701,124258102993071),(703,86869069873182),(705,819735405792378934),(706,837749804301860922),(707,864771402066083904),(708,8633918497494601515146),(709,842260551895662682),(711,123155101335686),(712,486432744583692336),(713,1134987379708313724),(715,157233317142550),(716,623979815212848661163731550350),(725,1360182748199043086),(735,1657384043480096815),(739,133605831188693),(740,122060556427459),(743,1032518163724700932701751312410),(748,7084247865269100265536),(750,76472970648196653763518603),(752,554663031141388825653586395167),(753,100617260753031),(754,123156980432945),(755,2629919),(756,873798944836411561),(757,1288079525166702614),(759,3547457),(760,1008908577219534875),(761,133606435258566),(762,3383599),(765,184175177629744),(767,1058448728514674830),(768,563008781253206033),(769,175926222979119),(770,1734183115005848895502),(771,133606502391978),(773,11142315338119512449038),(774,127556637810823),(775,8965991420966902775942),(778,73449401720561968193028230),(779,1153060609203740843),(780,37781330209935160945033242),(781,7158165463545855164550),(784,127558516924591),(786,1153055660260917447),(788,1094477526070509718),(789,3416379),(791,3547439),(792,100617260753046),(794,10588723865274370416666),(795,100617260572822),(796,1504298494219067472),(797,480377561656164984347566645382),(798,139104530137272),(799,2097377),(802,103366643826827),(805,8191178609932020826246),(806,14899765398),(809,2398346971951317434382),(811,3383631),(812,3416411),(813,133606435078322),(815,2744607),(816,1026919682631073959),(817,127556637876399),(818,100617059385486),(819,1134992872366907451),(820,1597606),(821,2398328957551734079502),(822,1008926173767655451),(823,16309330130),(824,842269899086880907),(828,3481969),(829,1135030266030686301),(830,1058456975791464618),(831,129206173802669),(832,96768768655499),(834,68915745429563624255717533),(835,4612208495362153349176),(836,1837523629186359362),(839,123155973906496),(840,129207784136843),(841,129207784038539),(843,96218677321870),(845,1711436585058926652),(846,133605361270938),(847,1657393389530382384),(848,7084252354570109820987),(849,1089973376687267975),(850,864790646137094288),(851,7084401006900703273116),(852,8929061902373466046630),(853,68916963058801972490772634),(854,1017914132845117575),(855,58034896476640604400697483),(857,1094477526070542490),(858,13577366647032892629039),(859,129203220398110),(860,140753864687785),(861,999919527894032538),(863,134156727967954),(865,1022417731935420554),(866,1630371791766306890),(869,17248813180),(870,1139539913509396685),(871,1099011914909311159),(874,1818817),(878,109413756493959),(879,15101296848),(880,116010826260627),(881,2072798),(882,140752656728233),(883,1843422),(885,15168102569),(886,133605830877365),(887,139104530301148),(889,140753864302745),(894,1441187618577834009),(896,1099011912359174291),(897,333304857412976654),(898,122059884716167),(901,1053937981860438159),(906,122059885043847),(910,7158129430352400441490),(911,1657393389530579024),(912,1851593),(913,15168102535),(914,101167352062102),(915,1058449279075737739),(917,93469629595694),(918,8670969634721742938251),(922,122060287426695),(923,68915671624569631903293579),(925,124257096310953),(926,1094477526137757862),(927,14496817287),(928,486432745187573774),(930,1044959370579132584),(931,8929061901822569136274),(932,977386684672082064),(933,14899814550),(934,125358889861314),(939,1441220604597854264),(944,2097311),(945,842273746773524627),(946,102816619479187),(947,1026919682966642856),(950,842273747780214938),(951,9298217483319410770074),(953,105562780344367),(954,139104530268344),(955,133606435135689),(959,9445831977654804037814),(961,133604757168309),(962,1425454),(964,237499880882190),(965,8670987639222433071242),(966,139104530170044),(970,851282596369686674),(971,122060287369351),(972,1089990971155439762),(973,1288061931101593614),(977,124256626532487),(979,1058448728716075162),(982,4612167947572344217617),(984,102816485294234),(985,1058449279075868826),(986,133606435135701),(990,1094478076094660755),(991,133605830910133),(996,626466576841461225469494444186),(997,1360178899908419598),(998,1094500068474699926),(1000,9298023808193931911324),(1001,8043618171438351753274),(1002,873796744135131270),(1003,8966135548799832473746),(1004,133605831172274),(1005,101167352111254),(1006,7158124910807975280774),(1007,1017922379652120710),(1008,138554371711148),(1014,15167774855),(1015,122060287844502),(1016,9298226495469085237418),(1019,128104850071694),(1020,864777994169081871),(1021,7158178974346951868550),(1027,864790096045736000),(1028,7084337941660231131200),(1029,7084391984856363483200),(1031,133606434980006),(1032,133606435258534),(1034,101716571013289),(1035,15167963207),(1036,842268248410013742),(1037,73146875099735434166681735),(1038,1504261105521393678),(1039,986391134476787871),(1040,8191178614879823151238),(1041,9298217462428689891503),(1042,824246152782291087),(1045,101167352119471),(1046,4929100957977402469016370397888576),(1050,96768768532615),(1056,15168037033),(1057,1026941125657837718),(1058,101167351849095),(1059,58639839069350577686372486),(1060,183623139598350),(1062,1094475325906346131),(1063,601696894284332867983982583872),(1066,15033565265),(1067,101167352135855),(1068,9298217465724473000070),(1070,13087727775),(1072,6494042135150621548688),(1075,711653962940539014),(1079,124806650757288),(1080,8412557571359201657000),(1081,554663028004982906580296351761),(1087,68915671624569631903293594),(1089,1094477526137757831),(1090,102816686727315),(1091,15570616455),(1096,4612167954169078349841),(1097,1135036313881682090),(1099,8412557571909225906326),(1100,9445868005901865517236),(1102,8375664084311025746090),(1105,133605361016971),(1107,846779546028318867),(1108,1026919682631098536),(1109,828762948898177171),(1110,981870484633411611),(1112,8929174493463661822102),(1113,123159932919883),(1115,15033876595),(1116,123157383315624),(1117,711654509138894875),(1119,175926223011887),(1125,17181745368),(1128,6863017558368784269427),(1130,1135036313881665675),(1133,842273747041992851),(1134,66497856869826268782346380),(1136,133605830647955),(1138,1360122824748253201),(1142,96768164479022),(1146,1876193),(1147,14899937475),(1153,824254950418858126),(1155,133603750527158),(1156,1414215499172503602),(1158,1445751144004935711),(1159,11677196303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574815,get4 s2574815 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574815 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5f2023c04d0b69 0x15e42ad8099081e 0x4d42b4812d0b3e 0x264023822503ce) (w 0x135424680c70ab6 0x88c10885a90b3e 0xd4103820f041a 0x172c235802f0bb6)) (q (w 0xf841ee84af0af2 0x46008815907b2 0x199c2b082a10b5d 0x10840d88428805f) (w 0x1360f58784806b 0xd61f786e50069 0x1582027c1ab0d5d 0x22b42d380c31176))) (q (q (w 0x1ee23386b880e3 0x7ca041c1750f09 0x7ac22140998672 0x3a634e806e8187) (w 0x1ec465822b0789 0x1ee259878d0c7a 0x441a3838106ed 0x3d60cc81d081e3)) (q (w 0x43207cc4750b35 0x113420f40ff8346 0xc2c32c85270726 0x16f40eb853f09c2) (w 0x1e1407f85b9049e 0x22143b2816503ba 0x16dc0cb803b0296 0x3e41ed80510b62)))) (q (q (q (w 0xf840888391088e 0x41e1c285b481f3 0x16cc185853f09d2 0x2242085c5b907c2) (w 0x58c1d582950ee6 0xdfc2de810b0402 0x2c402885b702ae 0x842c3803d0b72)) (q (w 0x20942a988090f0a 0x225a086c4a311b6 0x2c42db82930492 0x1772086c10d022f) (w 0x42c2c385bd04d2 0x2c41f085b707b6 0x8bc0a0410b80a2 0x42c134833b04d6))) (q (q (w 0x4343b18253104a 0x2c401484a30b6e 0x1e5c01e85868217 0xcec0e48749084a) (w 0x16dc43881a30522 0x2c41348252821b 0x94c12a83e1021a 0x128c0588763104a)) (q (w 0x19fc1348870821b 0x3e42c38291007a 0x94c08685b307b6 0x128c2db876304aa) (w 0x2c401485bb07c2 0x45c33e8726821b 0x434251803b007a 0x84c07f8292822f))))) (q (q (q (q (w 0x8408b8587110a 0x8625185b7021a 0x24c0c983bb01f5 0x211405d874906a2) (w 0x20942c382a90e0a 0x84c1048285037a 0x16cc40f85890e16 0x84085803b01f2)) (q (w 0x2c425180290b76 0x861f085b10b6e 0x10a203dc07500f5 0x101a049c42104e6) (w 0x1ddc17840bb8906 0x121400f40f98f6a 0x9540c8887081f7 0x17aa07fc3f904a6))) (q (q (w 0x206a085c7570bce 0x4143c2410d800e 0x45e0318784820b 0x1a92093c4b90ad1) (w 0x1fc4211412982b2 0x36406f81b6825b 0x1f5a098c7cd0546 0x1afa09ac7df06e2)) (q (w 0x215209cc4b108f2 0x1d8209dc3330dbe 0x44373413f8966 0xa6431a4157847a) (w 0x90c11f861882b7 0x56e14c815b0bd6 0x27422d834d0f29 0x3740a7409d88ce)))) (q (q (q (w 0x4c435d80af0152 0x3761fb80110692 0x58610d879511b9 0x12c409c83630175) (w 0x2743c641638022 0x19bc0548842813b 0x3661a481b701b2 0x21542ab87ad0d1d)) (q (w 0x12742b4811502e3 0x22cc04e85db0a4a 0x8f406c85cb00de 0xe142eb827d08ea) (w 0x1b2c258409d846e 0x5c42b4417b8022 0x22cc2e5842d093a 0x1d3404e80dd0bae))) (q (q (w 0x8f40bd85c30baa 0x45411b838508ea 0x5ec216849d0ad2 0x3742e585d71166) (w 0x170c2ea874d013a 0x8dc1c28475047a 0x2741f78162813b 0x216204ec475047a)) (q (w 0x37612083ef11aa 0x45442a87ad0aad 0xa642e584cb0cf6 0x58e0bd85d70b6a) (w 0x4447b873f01ba 0xd0c25d84b901b2 0x8f404e81f90fae 0x1d8413e823708ea)))))) (q (q (q (q (q (w 0x5c6312837481b3 0xb92033c0670921 0xbc4004832b03f6 0x10dc033846908d6) (w 0x674021803700de 0xffc34081e51146 0xddc1ba82f5080a 0x5ee1fb80110dc6)) (q (w 0x12ec1a4834302c5 0x9f403184b902f6 0x1cfc0a788f701ba 0x1b8c06c876103f2) (w 0x11d411e809d0022 0x4841ba409d846e 0x366008874d05e2 0x44206ec505084d))) (q (q (w 0x224c411412187c2 0x18c20b1c1a9025a 0x5d43b1417b8446 0x64e0e0889c82fb) (w 0x86005880b0041 0x77c42b81930519 0x103c2fd419382ea 0x8c19c840b065a)) (q (w 0x7dc31d83090aa6 0x62c43881c104fe 0x79c2ff80510b6e 0x6a40ba85b103be) (w 0x197c31c419d8016 0x154c19c81a187aa 0x25c30d805d07ea 0x15cc0ce87db108a)))) (q (q (q (w 0x16dc2d882131012 0x2c0d481750bfe 0x9bc3488586833b 0x18c43d38193010a) (w 0x64e00581a9033a 0x8120cec0390bb1 0x5d40ef800b04fe 0xf402e8857102a)) (q (w 0x2ac00585870cca 0x5d405a41a98c62 0x2c0d481ab0b62 0x64441641a98bc6) (w 0x2c41581df0f46 0x714303419182ea 0x6440c68767100e 0x16dc40883ef041a))) (q (q (w 0x6460d481750016 0x1d1c422804f0fa9 0x16c4189820b0446 0x6440d481750b6e) (w 0xde20d8c00b0326 0xdda0ddc3ff0912 0x23c03483e1020e 0x87c2af8007001a)) (q (w 0x6c40ae81f70d52 0x2c0d481750cca 0x1a60c981910a7a 0x1d9c10585190e8d) (w 0x16dc29e80690356 0x6a40c981750016 0x9a418940698322 0x20ac0ef8223033e))))) (q (q (q (q (w 0x5d42db81a900d2 0xdda034c00b0b2a 0x1f540478489016e 0x1fb441581b302a6) (w 0x18842d881db0076 0x2c2ca806902ce 0x2c09b85b4816f 0x78c3b382290446)) (q (w 0x5d42db80eb016e 0x2c2ca806902ce 0x211c39d8834816f 0xa14145887101fe) (w 0x16dc2d880b70336 0x1a40b3862102ea 0x2d205bc00b0b2a 0x16c412f87670d02))) (q (q (w 0x215c27581750b6e 0x16540348167016e 0x37442440b78016 0x174075c55301bb) (w 0x188420780ab0b0e 0x59c356857b05e6 0x79c332805100d2 0x16540ba80b703be)) (q (w 0x7dc07540ff8016 0x1f6c3188223100e 0x99402881e701fe 0xbcc05b866503be) (w 0x59c310857b081e 0x2c034859502ea 0x3ae005884e816f 0x18c433184570375)))) (q (q (q (w 0x161c41a87a30046 0x2dc2ca81750d02 0xb7c2d940ff8016 0x14bc1798657103a) (w 0x103c244842701ba 0x16f206ec5530672 0x195c297869f0266 0x37433182f31092)) (q (w 0x79c0c582050382 0x165405b80690b72 0x3fc00585530672 0x5d405b80eb0092) (w 0x15ca06ec00b0b2a 0x1f6c04b83390342 0x3ac06e882b03b6 0x16542a98175016e))) (q (q (w 0xecc2d940ff8016 0xe7c3a0856304ce 0x16e425a85bd085a 0x1a742d941078b46) (w 0x201c08385b48267 0x25c0ce803d01fe 0x186c0f68207041a 0x215c3ed873d108a)) (q (w 0x15cc024833901ba 0x16540ba85b101d6 0x2c2a980b700d2 0x149c20f813281bb) (w 0x10c17988490a0e 0x215c36e87d5007e 0x6340c583eb0cc6 0x16c4102873b003a))))))) (q (q (q (q (q (q (w 0x154c05b80690b72 0x78c33281b9032e 0x2c2ca817501ba 0x2c402a8572807f) (w 0x78c005801d0087 0x18c200ec17500a2 0x74403820d0086 0x14433281e30372)) (q (w 0x16540ba8553007e 0x215a00ec0b70016 0x201c05b820d04be 0x2c2ca81f703f6) (w 0x85c05a403f803a 0x77c34080610b0e 0x5d405b801d007e 0x7600585b10b2a))) (q (q (w 0x8f201fc20710ad 0x1f6411e4043901e 0x155c2f2887280d3 0x2de3c288550bae) (w 0x1bba06ec45f0479 0xa6414040eb80de 0xaac43740ff818e 0x4ce02c8574820f)) (q (w 0x8f209bc3490479 0x84411e4191841e 0x676235823c8327 0x8f20d0c45b0479) (w 0xfbc11e41a988ba 0x6ce307823c8363 0x8f20b3c44702cd 0x119c11e41bb88a6)))) (q (q (q (w 0x70e1a3823c837b 0x8f20e2c34d0479 0x11a411e41c7842a 0x73610c823c8397) (w 0x8f20e8c6290479 0x11b411e41db8762 0x7b62f9823c83c3 0x8f20f9c5c70479)) (q (w 0x111c35141f585be 0x7f61d0823c83f3 0x1d1a0dbc1b70479 0x1dfc11e4201888e) (w 0x81e3df823c8407 0x8f2104c44704c1 0x1c0411e420b8f7a 0x83e441823c841b))) (q (q (w 0x8f2108c6cf0479 0x148411e42158e7a 0x8663ba823c842f 0x8f210dc7830479) (w 0x228c11e421f8fae 0x89617f823c8447 0x8f2114c7cd0479 0x1bb411e422b8a3e)) (q (w 0x8be120823c845b 0x22c211fc2630479 0x61411e4241888e 0x90e470823c830b) (w 0x8f2037c06f0479 0xd5c11e41d983b2 0x926143823c848f 0x8f2125c9070479))))) (q (q (q (q (w 0x1acc11e424f87ce 0x966223853c84ab 0x8f2040c4470101 0x7fc11e425b88f6) (w 0x89e113823c83ff 0x8f2130c6150479 0x111c44c42639022 0xa6014823c84cb)) (q (w 0x1e6205ec0bd0479 0x9c11e4267888e 0x1d603a823c804f 0x8f2136c3c50479) (w 0xd411e40e981d2 0x46008823c806b 0x8f2098c1310479 0x36411e40f981f2))) (q (q (w 0x4d609a823c81b3 0x8f2086c4470219 0x1ec11e406780ce 0x9be1e9823c80f7) (w 0x8f2078c0f10479 0x213411e41398272 0x9ce32d823c84e3 0x16aa075c0eb0479)) (q (w 0x29c3ed423d8a9e 0x9d603280630b1e 0x9a412f83a90025 0x29c00682530ec6) (w 0x12c213bc5d502ea 0x23c1f08377090e 0x9dc13a80a70c62 0x1f417c802a811f)))) (q (q (q (w 0x1fdc11a402b840a 0x7940f1819b0056 0xae0bb8065015e 0x5dc0f182d10ec1) (w 0xa42015c0650056 0xb0a03ec20b01da 0x32c22883e10dc6 0x36c015815302aa)) (q (w 0x3b40a6828d01ae 0x2be06d802b01ae 0xf8425880bb11ed 0x36c01580d7029e) (w 0x2082057c0af05ae 0x4dc18a40bb87c2 0x3cc11880948197 0xddc04880b906b6))) (q (q (w 0x2a40e6820b038a 0x1b9c2c7409187c2 0xac1f084750122 0x2ec2c14091815e) (w 0x1d8c0ee8292812b 0x2a408882e30426 0xac1f08091012a 0x1a5c102402b815e)) (q (w 0xabc08a84510ce2 0x69c03180af0522 0x18c22885990056 0xac0d382910526) (w 0x110a015c13f015e 0x95c33540198032 0x2460d8816280c7 0x1312057c0c50b95)))))) (q (q (q (q (q (w 0x8a205cc8bf03d6 0x6dc0348243010e 0xbc35085bc810f 0x3ce3108784818b) (w 0x202059c0b30219 0x6c052826b071a 0x20647a85d48037 0xbe062802f0b45)) (q (w 0xe2a062c08105e1 0x2041da410d8102 0x5360408344827f 0x3a009c0810025) (w 0x2043a6400f8102 0x58e04081fc82a7 0xc4a0dbc081076d 0x2043e441cd8102))) (q (q (w 0x82e040884283fb 0x21fa118c08110e1 0x2040b6426b8102 0x8a6040822882db) (w 0x1aaa13ac0811151 0x20412342778102 0x9ee0408534848f 0xc1a124c0810491)) (q (w 0x204004427f8102 0xa0604086848013 0x1cda142c0810ecd 0x20433042878102) (w 0x9b6040826c8517 0x3e2098c0810261 0x20406c40f98102 0x206040808681b3)))) (q (q (q (w 0x204043c22f0121 0xa5c29840918362 0xc340a683a2851f 0x1d2c13b81b70622) (w 0x12e431f85c0829b 0x41c12341b78b82 0x10541348264820f 0x9de27d810284cb)) (q (w 0x6b40d1816d0295 0xd2c055820a82db 0xfc43ee890e852f 0x7140a5429b80a2) (w 0xa8e20a82628543 0x34003811500d5 0x3e2035c0a70192 0x44326826f0d9a))) (q (q (w 0x3e43f740c98362 0xa96008864d018a 0x19341bb87350541 0x120c10142a18022) (w 0x7b4021817908fa 0x6c4008873505f2 0xa9421780ea83db 0x3260d881e10192)) (q (w 0x3e415281c306ed 0x24a07cc0110c9a 0x24e42a87730736 0x6c4375822d001d) (w 0x44403f809283c3 0x12ec1518183030e 0x1a440ab8035001e 0x169a007c1b10d26))))) (q (q (q (q (w 0x1fe201ac233043a 0xbc03880350172 0x4440b086b70cf6 0x6743a281a1081e) (w 0xd0c0078159044e 0x7843ef821f06c6 0x10843c2842b0646 0x6ac0d281ad01d2)) (q (w 0x1a443498037061e 0x65c0f68011001a 0x55c0d880f9063e 0x71409c400d8192) (w 0x1934006814b0542 0x3e418f81ed0022 0x22c034400d8362 0x4432682230452))) (q (q (w 0x7b407c831f001a 0x62400f400d8362 0xd645588d0801f 0x7b401282f90085) (w 0xde0ba8270804b 0xa021c0a90019 0x6dc3444003836e 0x24e00585b48117)) (q (w 0x9ba038c0fd00e1 0xf7406540a987ba 0x16040c0855c8173 0x4dc1d140c98ae6) (w 0x83c05e82508197 0x92c0a540bd838e 0x15ec3c581b481f3 0xb5c0a784750b3a)))) (q (q (q (w 0x6ba088c14b05b2 0x3e42bd81b5047e 0xb6416b814f0222 0xe142c740f98296) (w 0xb6c302809706f2 0x4cc334816505ae 0x53c16b857b0f0a 0x52c0cb885d07e2)) (q (w 0x66c0c4828a8223 0xb5c3ef81e9081a 0x11d40c880dc8267 0x52c16d814f0266) (w 0x376088858301f2 0x3962e483bd01c9 0x28e051838d0e69 0x2d42f1801501b9))) (q (q (w 0x2d61b48724802b 0x2d4249800f0601 0x1b2007c4af04d2 0x1b6257818b031a) (w 0x2d60dc81c10521 0x5206ec17b0fb5 0x5d40cd81a70462 0xac435340158786)) (q (w 0x185c15e84a70786 0x5d419f800b095e 0x2344141807281f3 0x1ce0ae801104a6) (w 0x992088c15f11a1 0x78a007c4af001e 0x240c0ba8665050a 0x4ce3c280dd81ba)))))))) (q (q (q (q (q (q (q (w 0x188407c847f00e5 0x1ce390815d02ea 0x5d43ed801f0221 0x94a07cc011095e) (w 0x3e2088c4af02be 0x9640fb88b904be 0xf6400884750b3e 0x67c0b380728273)) (q (w 0x14422a88b90bb6 0x17a40f1825704be 0x170c0ba80f90786 0x11d42cf800b0b6a) (w 0xf7400881250b96 0x95c07c407387b2 0x155c02a82770297 0x31c03981e70272))) (q (q (w 0x11d42cf800b0b6a 0x4409285cb0b52 0x234202ac3d907ba 0x9dc0b282570222) (w 0x167c00585b503aa 0x134c27183cb08ea 0x31c02a8785097e 0x4409285cb0b52)) (q (w 0x7ac1ec83e107ba 0x2c2da80550f0a 0xf6400884750b3e 0x5600a804c80ab) (w 0x2c2da8055001e 0x52026c3d90022 0x16d402a804d02b2 0x9aa00ac3d90016)))) (q (q (q (w 0x1c8a026c8b90336 0x9ec0d1858f02ce 0x84c00788b904d6 0x2c2da801102a2) (w 0x4941ec866d0eda 0x3e02a80bf07ba 0x3c3c285e90099 0xf7405f866d0eda)) (q (w 0xf6402a85c3024a 0x5942d5404d802a 0x95c271801f1056 0x134081827709a6) (w 0x16d402a8125002a 0x49404d83d90016 0x561ec8011116e 0x95c27187cb003d))) (q (q (w 0x3c081827709a6 0xf2c23a859f0126 0x4941f080110f0a 0x540f3805507b2) (w 0x13d40a582cc801f 0x3c00a81e7099a 0x1361ec800b0b6a 0x22e413f81f10169)) (q (w 0x5d407c806d04be 0x3c00a8055024a 0x4445b804d07b2 0x6740d4400f87b2) (w 0x99c1be40118326 0xa1200ac00f07da 0x1360f181e50316 0x10da02ac1eb01e9))))) (q (q (q (q (w 0x3c36a406d8392 0x364173824880e7 0x104c09f409b82a6 0x3660cd8784816b) (w 0x1ee03d80b503fd 0x91a05ac4fd0f09 0x1e1207ac107055e 0x17c42e54087810e)) (q (w 0x5140a181d681f3 0x44604b811c820f 0xfa024c0490401 0x18ac08580ff04ae) (w 0xa6408885eb099e 0x3dc332403f818e 0x12406e40c781ba 0x574027404982ea))) (q (q (w 0x98c3488224809f 0x94034824d0faa 0x186a034c1b1001a 0x12c201ac175006a) (w 0x3c37140dd801e 0x18bc083800281ef 0x14403188d08007 0x218406381e70252)) (q (w 0x5d40248621012e 0x59c310404981fa 0x243416440498092 0x172c2ed8299007e) (w 0xfe07b85a90b86 0x3e42ed815b0b3d 0x3dc01f85a90b96 0x18e12f8510807f)))) (q (q (q (w 0x234207cc179110d 0x12c42428035009e 0x13e00784150166 0x39403dc16300f5) (w 0x121c0df40e5801e 0x31c02e858f006a 0x12c402784090092 0x3c05981750b86)) (q (w 0x10fc0f7808a806b 0x103c23184650e3e 0x59c29286210932 0x174c2c680350bae) (w 0x13e433c84f70a82 0x3dc2ed82990592 0xd62e185a9007e 0x2fc2b4814d0bad))) (q (q (w 0x40c3cd860b012e 0x1e141e581eb0b2e 0x13d426685f5006a 0x3dc2ed82990592) (w 0x170c2d4803f01fa 0xeac0ec4035801e 0x51c362869b0612 0x13dc28085470a82)) (q (w 0xa64164847709ea 0x16a411b80e50bb6 0x3f42e180690bae 0x5c201ac03f006a) (w 0x13244844049801e 0x9242a282390d76 0x11840e584990d0e 0x2a40fa83ff00ce)))))) (q (q (q (q (q (w 0x13e0078299026e 0x126c1d7844b0a99 0x4dc0ed809a80cf 0x22e00783e480d3) (w 0x152404e86010f09 0xdea04dc5610ad6 0x3c1be40a9801e 0x31e00783a48167)) (q (w 0x192a072c00f06ed 0x3c35d40fd801e 0x41e007871481ff 0x1cd2085c00f0e59) (w 0x3c0fe4111801e 0x2260078088823b 0x1e5a092c00f0711 0x3c12d4139801e))) (q (q (w 0x516007874a8287 0x32a035c00f00d5 0x3c05140cb801e 0x28e0b48784801f) (w 0x1e120a3c1770f09 0x1943c2414b8c1a 0x5360ef878480cb 0x1e120a8c1a70f09)) (q (w 0x1743c2415b83ba 0x57e0b5878480bb 0x1e120b0c1fb0f09 0x1f743c241638d2e) (w 0x5ae38e878482d3 0x1e120b8c8150f09 0x23543c24175914e 0x5ee123878482ef)))) (q (q (q (w 0x16220c1c8410f09 0x73c1274187839e 0x18603087848313 0x1e12092c1250f09) (w 0x243c2418d846a 0x64e3d987848013 0x1e120cdc7a70f09 0x73c09a419d8502)) (q (w 0x27604e8784826b 0x2da0bec17d0f09 0x73c11e40b7839e 0x3b60768784833f) (w 0x1e1200dc1cf0035 0x23c3c2407d80fa 0xae0158784811f 0x1e12048c0910f09))) (q (q (w 0x73c03540f581ea 0xde01b878480d7 0x19a026c04d0f09 0x10c09a40678892) (w 0x4d60d88025001a 0xfc11b84750121 0x105c2bf80730b6a 0x1cc2da409188ea)) (q (w 0x15fc048802d0343 0x1612048c475082e 0x2440bb80250086 0x8dc23a822f0362) (w 0x24409a8091013a 0x11d40ab823708ea 0x10b414f80188123 0x1c43e980d28033))))) (q (q (q (q (w 0x16b4039812b005e 0xbe2d385af0122 0x154404d87d3057d 0xbc2b881230232) (w 0x16bc2d484b900d2 0x16b42d2847501ee 0xbe03985a30122 0x15c19c84190659)) (q (w 0x11a034c8e50132 0x54c2ad80ff017e 0x20409b804f071a 0x176c04e8579007e) (w 0x8dc03985c30a4a 0x24407b802f08ea 0x1542ed403f8342 0xbc048803f0bae))) (q (q (w 0xbe29d81a101ee 0x4200cc2210031 0xbc2cf4011838a 0x68401a8578807f) (w 0x80201ac073007e 0x167c04780b10106 0x252023c035005e 0x474063834b007a)) (q (w 0xc43c4404f827e 0x594120820a8063 0x13c2ed82990ca6 0x16a426c84a300a2) (w 0x2c403985b50b86 0xc2027c02f0b3e 0x7ac42a855700ae 0x19c07b85da8063)))) (q (q (q (w 0xc202ac5cb0ad2 0x1ac08a801505e6 0x7e40a2804f00aa 0xbc2cf85a90162) (w 0x1cc2da81eb006a 0x45c07e4031808e 0x2c401b813300ca 0xde01a8031007e)) (q (w 0x4dc11481070475 0x2bc147403f8162 0x66405b81150ad2 0x2c401f800d0bae) (w 0x16a42da803703d6 0x1cc01a80310b3e 0xf1c2bb400d805e 0x3629d800c805f))) (q (q (w 0x644006403184fa 0xde156800c806b 0x3201fc1a30019 0x6cc0064047835a) (w 0x156071800c809f 0x3202bc0e10019 0x37c006406581aa 0x1ae06d800c80cf)) (q (w 0x32038c0d10019 0x334006408181ae 0x246146800c811f 0x3204ac2910019) (w 0x71c00640998526 0x27606c800c8137 0x32057c1510019 0xac400640b78426))))))) (q (q (q (q (q (q (w 0x336157800c818f 0x33a068c2890019 0x162c00640318062 0x34e322800c819f) (w 0x3206ac1d10019 0x1dbc00640d78216 0x36e103800c81b3 0x3206fc80b0019)) (q (w 0x206400640e1841a 0x3f63b1800c81c7 0x3207fc26b0019 0x85400641078422) (w 0x45e10d800c8217 0x3208cc1750019 0x2214006411d8456 0x4ae0e9800c8247))) (q (q (w 0x32099c2790019 0x61c006413582f6 0x5460c4800c827f 0x320abc2550019) (w 0x66c00641758326 0x5ee130800c82ef 0x320c3c19d0019 0x7c0064189850e)) (q (w 0xa6014800c803f 0x32020c0410019 0x3ec0064027804e 0x6160c2800c81f7) (w 0x32010c0210019 0x1ec4006417d82fa 0x3b6076800c8323 0x3203ec07d0019)))) (q (q (q (w 0x21c006402b8056 0x64e3fd800c810f 0x3207ac0f50019 0x114006416d82da) (w 0x3605e800c808b 0x2607181630011 0x28e13480a3003d 0x56c13a825f003d)) (q (w 0x2205ec0a3013a 0x33410240098322 0x23405940e3830e 0x5ac1218405010a) (w 0x12e445b40b3829a 0x1540aa415b81ba 0x205c381415580ae 0xfc428e829b0616))) (q (q (w 0x23c03880310292 0x1dc4764031817e 0x155a038c161032a 0x1c42bc85b5083a) (w 0x50c23c80e5012e 0x14ec06e81c50352 0xa5420a815f00e6 0x56c076807d009e)) (q (w 0xbe404e8275015e 0x1c604e8275016a 0x12440a980e90655 0x60c20a81710376) (w 0x3dc06680e3086e 0xcc01e809500e6 0x13c29d805d05ca 0x17409e80090132))))) (q (q (q (q (w 0x21c039853b009e 0x56c03880090132 0x2d40e0886e80bb 0x51c01187ed029a) (w 0x1c404a800900ba 0x38423c80e48013 0x3740768085011a 0x2d417c815b01a2)) (q (w 0x176004809d04ea 0x58a018c1330061 0x24402781cd0072 0x154029404f8586) (w 0x704433811902d2 0x13c05980bf0182 0x1cc29d80f70062 0x56c02e8009010e))) (q (q (w 0x52c24181388013 0x240a3872b0046 0x53a004c0dd00ba 0x36c0c880af0022) (w 0x15da008c15b0012 0x19ec2f0857f0a52 0xa54043800f0172 0x65c0578011026a)) (q (w 0x14ec07b819101ea 0x36c1f5815900e6 0x56c00481170686 0x173c27b80ee801f) (w 0x34c02081e7052a 0x3dc0bd8155020a 0xd0c01a80730a76 0xba008c117017e)))) (q (q (q (w 0x14bc26b85470202 0x25c19984450a6e 0x314088804b0656 0x1bc20784130906) (w 0x37407b818d0386 0x1840f38005062e 0x120c0948124805f 0x374032818d005e)) (q (w 0xfac07b815d086e 0x3c00880bf01b6 0x1cc0048117010e 0x4dc073402f82b6) (w 0x2340088005005e 0x21c0048117001e 0x3fc3e8400982b6 0x3e005817702ea))) (q (q (w 0x59c07980fb01b9 0x3dc051814d001e 0x97c02680bd02ae 0x3e0048083003e) (w 0x37401180fb096d 0x9dc087817d07e2 0x7400780bf0072 0x5340f3805104ae)) (q (w 0x7c12f804d017a 0x2601580090106 0x3e18880470849 0x3c04a81c90fc1) (w 0x3e06b8055008e 0x3740bc80fb01f1 0x216402b82968023 0x56c07b800f0022)))))) (q (q (q (q (q (w 0x101404680d8801f 0x4c05480e5007e 0x48c0318559090e 0x21640c980ab01fa) (w 0x7a008c01101ba 0x602009c26902de 0xf2c2e585b509b6 0x49c00780090bb6)) (q (w 0x4402380130312 0x56c06e80f70016 0x12e42bc80dd0972 0xe6c0cf400f81ba) (w 0x2400f812f02ca 0x6419e40118016 0x1a1a00cc1eb0ca6 0x118c2918257053a))) (q (q (w 0x4208817f003e 0xcdc19a801902ca 0xc29b80c30b7e 0x174c29285d70bb6) (w 0x8dc04981eb0b1a 0x3c004815b00b2 0x100c054400181ee 0xe1c6801b014a)) (q (w 0xccc20782090dbd 0xe1425c86b50b7e 0x629d80008033 0xdc12e401b8af2) (w 0x180c12b8010803b 0x14dc2f7862f0192 0x12d42c0842d0032 0x2c2b9800f0afa)))) (q (q (q (w 0x6c0ad80090002 0x2e02288588003 0x3e05d82f90029 0x502001c0030489) (w 0x16c01d800301fe 0xe00984a30176 0x14412b833d0041 0x3f4251825102ca)) (q (w 0xe00180b7014e 0x8c20584890e7d 0x1c0bc80ad0946 0x40048003000a) (w 0x2c4007400382b6 0x1ac03380810002 0x1cc000815b0006 0xebc15f40018a76))) (q (q (w 0x37c28e80170b26 0x20403580cf0256 0x25c05f80288007 0x400485970206) (w 0x4b2002c00900b2 0x1b84085800d02da 0x3740d88273023a 0x1ea003c0010136)) (q (w 0xb42cf400d8002 0x14ec2bc85b50012 0x95c0b2810a801f 0x240f5860303aa) (w 0x138c27a85b50002 0x1402c84d3099a 0x14ec2bc800f0012 0x3dc012800a800b))))) (q (q (q (q (w 0x2e00081b10086 0x12007c53b0b69 0x17c0a8400b8016 0x62c03f810900b6) (w 0x105409d8219031e 0x9b419483230b22 0x12a403a844f052a 0x34075806f0856)) (q (w 0x7ac0de801d0966 0x32a006c0090002 0x5cc1d5867b00ce 0x1a42ab811500f2) (w 0x13e42fa86570cf2 0x175c2ed86fd09ea 0x4004855b0b3e 0x14007800b001a))) (q (q (w 0x1204044400d8a76 0x5243618027020e 0x4fc06a82510102 0x26c00481850162) (w 0x1407b80070002 0x122003c073001a 0x104c06281f306a6 0x85c192810d03fe)) (q (w 0x1bcc1368075018e 0x1c00e81bd0966 0x284098400d8002 0x3e00280070002) (w 0xec195806d0129 0x544090803d0066 0x5140788003018a 0x24050838d0116)))) (q (w 0x1400680070002 0x44c1e8811b05ca 0x14005800d000e 0x14003811f001e) (w 0x26c04f86368007 0x1c00080050006 0x29d85c300e6 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h39 h48 h56 h59 h80 h95 h107 h115 h119 h124 h125
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u120 := (R u56 Z2859 56)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574815 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1225,(R u115 Z2624 115),(R u1 Z11 1)⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R u124 Z3113 124),(R u1 Z417 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1836 98),Z3633,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R u107 Z2253 107),Z3980,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1299 18),(R (R Z2747 u119 119) u125 125),(R u65 Z126 65)⟩,⟨(R u107 Z545 107),Z1516,Z3221,(R u107 Z545 107)⟩,⟨(R u80 Z811 80),(R u98 Z1938 98),Z3794,(R u80 Z811 80)⟩,⟨Z1057,(R Z2323 u125 125),Z4049,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u59 Z1356 59),(R u56 (R Z2882 u55 55) 56),(R u65 Z238 65)⟩,⟨Z621,Z1551,Z3328,Z621⟩,⟨(R u80 Z829 80),(R (R Z2062 u103 103) u120 120),Z3874,(R u80 Z829 80)⟩,⟨(R u82 Z1113 82),Z2368,(R Z4085 u48 48),(R u82 Z1113 82)⟩⟩,⟨⟨Z332,Z1425,Z2965,Z332⟩,⟨Z663,(R u98 Z1731 98),Z3538,Z663⟩,⟨(R u82 Z914 82),(R u107 Z2197 107),Z3945,(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u107 Z2427 107) 127),Z4161,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1262,(R (R (R u115 Z2642 115) u119 119) u123 123),(R u65 Z26 65)⟩,⟨(R u65 Z447 65),Z1481,(R u124 Z3117 124),(R u65 Z447 65)⟩,⟨(R u80 Z752 80),Z1852,Z3684,(R u80 Z752 80)⟩,⟨(R u82 Z1000 82),(R u124 (R u107 Z2257 107) 124),Z3992,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R u65 Z130 65)⟩,⟨(R u107 Z551 107),Z1530,(R Z3226 u125 125),(R u107 Z551 107)⟩,⟨(R u80 Z815 80),(R u98 Z1950 98),Z3806,(R u80 Z815 80)⟩,⟨Z1064,(R Z2328 u125 125),(R Z4056 u48 48),Z1064⟩⟩,⟨⟨Z287,Z1369,(R u59 Z2915 59),Z287⟩,⟨Z645,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3339,Z645⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z2102 107),Z3896,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2374,Z4102,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z348 u103 103),(R u124 Z1429 124),(R u124 Z2994 124),(R Z348 u103 103)⟩,⟨Z670,(R u98 Z1737 98),Z3575,Z670⟩,⟨Z948,(R u107 Z2203 107),(R Z3952 u48 48),Z948⟩,⟨Z1190,Z2482,Z1190,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1271,(R (R Z2671 u51 51) u60 60),(R u65 Z30 65)⟩,⟨Z455,(R (R Z1497 u95 95) u125 125),(R u124 (R Z3121 u123 123) 124),Z455⟩,⟨(R Z776 u95 95),Z1898,Z3735,(R Z776 u95 95)⟩,⟨(R u82 Z1011 82),Z2276,Z4008,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1331 82),Z2788,(R u1 Z211 1)⟩,⟨(R u107 Z557 107),Z1535,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u107 Z557 107)⟩,⟨(R u80 Z819 80),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3827,(R u80 Z819 80)⟩,⟨Z1072,Z2357,Z4066,Z1072⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2946,Z300⟩,⟨Z652,(R u80 Z1652 80),Z3463,Z652⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2145 98),Z3902,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2378,Z4132,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z352 u103 103),(R u124 Z1436 124),(R u124 Z3004 124),(R Z352 u103 103)⟩,⟨Z707,(R u98 (R Z1745 u66 66) 98),Z3595,Z707⟩,⟨(R u115 Z953 115),(R u107 Z2211 107),Z3965,(R u115 Z953 115)⟩,⟨(R u56 Z1200 56),Z2539,(R u56 Z1200 56),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1280,Z2710,(R u1 Z102 1)⟩,⟨Z518,Z1504,(R (R Z3199 u61 61) u64 64),Z518⟩,⟨(R u80 Z807 80),Z1905,Z3763,(R u80 Z807 80)⟩,⟨Z1038,(R (R Z2302 u47 47) u61 61),Z4033,Z1038⟩⟩,⟨⟨(R u65 Z231 65),(R u59 Z1345 59),(R Z2802 u120 120),(R u65 Z231 65)⟩,⟨(R u80 Z604 80),Z1541,(R u127 (R u124 Z3296 124) 127),(R u80 Z604 80)⟩,⟨(R u80 Z825 80),(R u56 (R u39 Z2021 39) 56),Z3852,(R u80 Z825 80)⟩,⟨(R u82 Z1103 82),Z2363,Z4074,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z320 39),Z1395,(R (R Z2959 u123 123) u125 125),(R u39 Z320 39)⟩,⟨Z657,(R u98 (R u65 Z1692 65) 98),Z3488,Z657⟩,⟨(R u82 Z907 82),(R u98 Z2157 98),Z3924,(R u82 Z907 82)⟩,⟨Z1156,(R u127 (R u107 Z2414 107) 127),(R Z4138 u48 48),Z1156⟩⟩,⟨⟨(R u80 Z387 80),(R u124 Z1440 124),(R u124 Z3109 124),(R u80 Z387 80)⟩,⟨Z716,(R u115 (R u107 Z1792 107) 115),Z3617,Z716⟩,⟨(R u115 Z963 115),(R (R u107 Z2220 107) u123 123),(R Z3972 u48 48),(R u115 Z963 115)⟩,⟨Z1213,(R u98 (R u82 Z2583 82) 98),Z1213,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1231 u120 120),(R u115 Z2630 115),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),(R u124 Z3114 124),(R u65 Z440 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1837 98),Z3641,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z997 82),(R u107 Z2254 107),Z3984,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),(R u65 Z127 65)⟩,⟨(R u107 Z547 107),Z1527,Z3222,(R u107 Z547 107)⟩,⟨(R u80 Z812 80),(R u98 Z1943 98),Z3800,(R u80 Z812 80)⟩,⟨Z1058,(R Z2325 u125 125),Z4050,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u59 Z1357 59),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u65 Z239 65)⟩,⟨Z622,Z1552,Z3333,Z622⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3875,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1114 82),Z2369,(R Z4086 u48 48),(R u82 Z1114 82)⟩⟩,⟨⟨Z340,Z1426,Z2971,Z340⟩,⟨Z664,(R u98 Z1732 98),Z3540,Z664⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z2198 107),Z3946,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2462,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1264,(R (R (R u115 Z2645 115) u119 119) u123 123),(R u65 Z27 65)⟩,⟨(R u65 Z449 65),Z1490,(R u124 (R Z3118 u123 123) 124),(R u65 Z449 65)⟩,⟨(R u80 Z754 80),(R u39 Z1866 39),Z3686,(R u80 Z754 80)⟩,⟨(R u82 Z1007 82),(R u107 Z2258 107),Z3998,(R u82 Z1007 82)⟩⟩,⟨⟨Z139,(R u82 Z1325 82),Z2753,Z139⟩,⟨(R u107 Z554 107),Z1532,(R Z3227 u125 125),(R u107 Z554 107)⟩,⟨(R u80 Z816 80),Z1955,Z3808,(R u80 Z816 80)⟩,⟨Z1065,Z2329,Z4058,Z1065⟩⟩,⟨⟨Z288,Z1370,(R u59 Z2916 59),Z288⟩,⟨Z647,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3341,Z647⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z2103 107),Z3897,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1121 82),Z2375,(R Z4124 u48 48),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z349 u103 103),(R u124 Z1430 124),(R u124 Z2995 124),(R Z349 u103 103)⟩,⟨(R u80 Z698 80),(R u98 Z1739 98),Z3589,(R u80 Z698 80)⟩,⟨(R u115 Z950 115),(R u107 Z2205 107),Z3960,(R u115 Z950 115)⟩,⟨(R u56 Z1191 56),Z2488,(R u56 Z1191 56),(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1273,(R u124 (R u115 Z2681 115) 124),(R u65 Z31 65)⟩,⟨(R Z509 u66 66),(R (R Z1499 u95 95) u125 125),(R u124 (R Z3122 u123 123) 124),(R Z509 u66 66)⟩,⟨(R u80 Z804 80),(R Z1900 u103 103),Z3738,(R u80 Z804 80)⟩,⟨(R u82 Z1012 82),(R (R Z2297 u47 47) u61 61),Z4016,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1332 82),Z2789,(R u65 Z221 65)⟩,⟨(R u107 Z558 107),Z1536,(R u127 (R u124 Z3291 124) 127),(R u107 Z558 107)⟩,⟨(R u80 Z820 80),Z2011,Z3829,(R u80 Z820 80)⟩,⟨Z1074,Z2359,Z4069,Z1074⟩⟩,⟨⟨Z308,(R (R Z1392 u95 95) u123 123),Z2947,Z308⟩,⟨Z653,(R Z1654 u95 95),Z3464,Z653⟩,⟨(R u82 Z902 82),(R u98 Z2148 98),Z3903,(R u82 Z902 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2379,(R Z4133 u48 48),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1437,Z3016,Z353⟩,⟨(R u80 Z709 80),Z1746,Z3596,(R u80 Z709 80)⟩,⟨Z960,(R u107 Z2214 107),Z3966,Z960⟩,⟨(R u56 Z1202 56),(R u34 (R u18 Z2551 18) 34),(R u56 Z1202 56),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1282,(R (R Z2721 u55 55) u61 61),(R u65 Z117 65)⟩,⟨Z541,Z1510,(R (R Z3200 u61 61) u64 64),Z541⟩,⟨(R u80 Z808 80),(R u98 Z1932 98),Z3765,(R u80 Z808 80)⟩,⟨Z1051,Z2307,Z4035,Z1051⟩⟩,⟨⟨(R u65 Z232 65),Z1349,(R Z2805 u120 120),(R u65 Z232 65)⟩,⟨(R u80 Z610 80),Z1542,(R u127 (R u124 Z3297 124) 127),(R u80 Z610 80)⟩,⟨(R u80 Z826 80),(R (R Z2058 u103 103) u120 120),Z3866,(R u80 Z826 80)⟩,⟨(R u82 Z1107 82),Z2364,Z4076,(R u82 Z1107 82)⟩⟩,⟨⟨Z328,Z1400,(R (R Z2960 u123 123) u125 125),Z328⟩,⟨Z658,(R u98 (R u65 Z1694 65) 98),Z3496,Z658⟩,⟨(R u82 Z909 82),(R u98 Z2158 98),(R Z3931 u48 48),(R u82 Z909 82)⟩,⟨Z1158,(R u127 Z2418 127),(R Z4140 u48 48),Z1158⟩⟩,⟨⟨(R u80 Z388 80),Z1441,(R u124 Z3110 124),(R u80 Z388 80)⟩,⟨Z722,(R u34 Z1811 34),Z3618,Z722⟩,⟨Z964,(R (R u107 Z2221 107) u123 123),Z3974,Z964⟩,⟨Z1214,(R u98 (R u82 Z2586 82) 98),Z1214,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u120 120),(R u115 Z2636 115),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1478,(R u124 Z3115 124),(R u65 Z443 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1839 98),Z3680,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z998 82),(R u124 (R u107 Z2255 107) 124),Z3986,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R u65 Z128 65)⟩,⟨(R u107 Z548 107),Z1528,(R Z3224 u125 125),(R u107 Z548 107)⟩,⟨(R u80 Z813 80),(R u98 Z1948 98),Z3801,(R u80 Z813 80)⟩,⟨Z1059,(R Z2326 u125 125),Z4052,Z1059⟩⟩,⟨⟨Z244,(R u59 Z1361 59),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z244⟩,⟨Z628,Z1606,Z3335,Z628⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2091 107),Z3879,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),Z2370,Z4090,(R u82 Z1115 82)⟩⟩,⟨⟨Z343,(R u124 Z1427 124),Z2972,Z343⟩,⟨Z665,(R u98 Z1735 98),Z3542,Z665⟩,⟨Z917,(R u107 Z2200 107),Z3948,Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R u80 Z2474 80),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R (R (R u115 Z2646 115) u119 119) u123 123),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R u124 (R Z3119 u123 123) 124),(R u65 Z450 65)⟩,⟨(R u80 Z757 80),Z1886,Z3688,(R u80 Z757 80)⟩,⟨(R u82 Z1009 82),(R u124 (R u107 Z2259 107) 124),(R Z3999 u48 48),(R u82 Z1009 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1328 82),(R u56 Z2755 56),(R Z190 u66 66)⟩,⟨Z555,Z1533,Z3229,Z555⟩,⟨(R u80 Z817 80),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3809,(R u80 Z817 80)⟩,⟨Z1069,Z2335,Z4060,Z1069⟩⟩,⟨⟨Z289,Z1381,(R u59 Z2926 59),Z289⟩,⟨Z650,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3460,Z650⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z2106 107),Z3899,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1126,Z2376,Z4126,Z1126⟩⟩,⟨⟨(R Z350 u103 103),Z1432,Z2997,(R Z350 u103 103)⟩,⟨(R u80 Z701 80),(R u98 Z1740 98),Z3591,(R u80 Z701 80)⟩,⟨Z951,(R u107 Z2207 107),Z3962,Z951⟩,⟨(R u56 Z1192 56),(R Z2512 u51 51),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1274,(R u124 (R u115 Z2682 115) 124),(R u65 Z32 65)⟩,⟨(R Z511 u66 66),Z1500,Z3197,(R Z511 u66 66)⟩,⟨(R u80 Z805 80),(R Z1901 u103 103),Z3739,(R u80 Z805 80)⟩,⟨Z1021,(R (R Z2299 u47 47) u61 61),Z4019,Z1021⟩⟩,⟨⟨(R u65 Z225 65),Z1337,Z2799,(R u65 Z225 65)⟩,⟨Z559,Z1539,(R u127 Z3293 127),Z559⟩,⟨(R u80 Z822 80),(R u56 (R u39 Z2014 39) 56),Z3830,(R u80 Z822 80)⟩,⟨Z1075,Z2361,(R Z4070 u48 48),Z1075⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1393 u95 95) u123 123),Z2948,(R u39 Z309 39)⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z3465,Z654⟩,⟨(R u82 Z903 82),(R u98 Z2151 98),Z3905,(R u82 Z903 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2380,(R Z4134 u48 48),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u80 Z381 80),(R u124 Z1438 124),(R u63 (R u59 Z3031 59) 63),(R u80 Z381 80)⟩,⟨(R u80 Z711 80),(R u115 (R u107 Z1780 107) 115),Z3614,(R u80 Z711 80)⟩,⟨(R u115 Z961 115),(R (R u107 Z2217 107) u123 123),Z3968,(R u115 Z961 115)⟩,⟨Z1210,(R u34 (R u18 Z2557 18) 34),Z1210,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1285,(R (R Z2724 u55 55) u61 61),(R u65 Z118 65)⟩,⟨(R u107 Z542 107),Z1513,(R (R Z3201 u61 61) u64 64),(R u107 Z542 107)⟩,⟨(R u80 Z809 80),(R u98 Z1936 98),Z3767,(R u80 Z809 80)⟩,⟨Z1052,Z2311,Z4037,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u59 Z1350 59),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u65 Z233 65)⟩,⟨Z615,Z1546,(R u127 Z3300 127),Z615⟩,⟨(R u80 Z827 80),(R (R Z2060 u103 103) u120 120),Z3868,(R u80 Z827 80)⟩,⟨(R u82 Z1108 82),Z2365,Z4078,(R u82 Z1108 82)⟩⟩,⟨⟨Z329,Z1421,(R (R Z2961 u123 123) u125 125),Z329⟩,⟨Z659,(R u98 (R u65 Z1695 65) 98),Z3498,Z659⟩,⟨(R u82 Z910 82),(R u98 Z2160 98),Z3940,(R u82 Z910 82)⟩,⟨Z1167,(R u127 (R u107 Z2420 107) 127),Z4144,Z1167⟩⟩,⟨⟨(R u80 Z396 80),Z1447,(R u124 Z3111 124),(R u80 Z396 80)⟩,⟨Z724,(R u98 Z1827 98),Z3619,Z724⟩,⟨(R u18 Z972 18),(R (R u107 Z2222 107) u123 123),Z3976,(R u18 Z972 18)⟩,⟨Z1216,(R u98 (R u82 Z2587 82) 98),Z1216,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,(R (R (R u115 Z2641 115) u119 119) u123 123),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z1479,(R u124 Z3116 124),(R u65 Z446 65)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1841 98),Z3682,(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 Z999 82),(R u107 Z2256 107),Z3988,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1322 82),(R Z2751 u125 125),(R u65 Z129 65)⟩,⟨Z550,Z1529,(R Z3225 u125 125),Z550⟩,⟨(R u80 Z814 80),(R u98 Z1949 98),Z3803,(R u80 Z814 80)⟩,⟨Z1063,(R Z2327 u125 125),Z4055,Z1063⟩⟩,⟨⟨Z281,(R Z1362 u31 31),Z2912,Z281⟩,⟨Z634,(R (R Z1628 u31 31) u64 64),Z3337,Z634⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2093 107),Z3881,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),Z2371,Z4094,(R u82 Z1119 82)⟩⟩,⟨⟨Z347,Z1428,(R u124 Z2992 124),Z347⟩,⟨Z666,(R u98 Z1736 98),Z3543,Z666⟩,⟨(R Z941 u51 51),(R u107 Z2201 107),Z3951,(R Z941 u51 51)⟩,⟨Z1182,(R u80 Z2477 80),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,Z2647,(R u65 Z29 65)⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R u124 (R Z3120 u123 123) 124),(R u65 Z452 65)⟩,⟨Z761,Z1888,Z3733,Z761⟩,⟨(R u82 Z1010 82),(R u124 Z2266 124),(R Z4000 u48 48),(R u82 Z1010 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1329 82),Z2787,(R Z191 u66 66)⟩,⟨(R u107 Z556 107),Z1534,(R u127 Z3251 127),(R u107 Z556 107)⟩,⟨(R u80 Z818 80),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3826,(R u80 Z818 80)⟩,⟨Z1070,Z2339,Z4064,Z1070⟩⟩,⟨⟨Z293,(R (R Z1389 u95 95) u123 123),(R u59 Z2928 59),Z293⟩,⟨Z651,Z1643,Z3462,Z651⟩,⟨(R u82 (R u65 Z866 65) 82),Z2115,Z3900,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,Z2377,Z4128,Z1129⟩⟩,⟨⟨(R Z351 u103 103),(R u124 Z1433 124),(R u124 Z3003 124),(R Z351 u103 103)⟩,⟨Z704,(R u98 Z1742 98),Z3594,Z704⟩,⟨(R u115 Z952 115),(R u107 Z2209 107),Z3963,(R u115 Z952 115)⟩,⟨(R u56 Z1197 56),(R u115 Z2525 115),(R u56 Z1197 56),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1277,Z2700,(R (R u65 Z34 65) u66 66)⟩,⟨Z512,Z1503,(R (R Z3198 u61 61) u64 64),Z512⟩,⟨(R u80 Z806 80),(R Z1904 u103 103),Z3741,(R u80 Z806 80)⟩,⟨Z1023,(R (R Z2300 u47 47) u61 61),(R Z4025 u48 48),Z1023⟩⟩,⟨⟨(R u65 Z226 65),Z1341,(R Z2801 u120 120),(R u65 Z226 65)⟩,⟨(R u80 Z596 80),Z1540,(R u127 Z3294 127),(R u80 Z596 80)⟩,⟨(R u80 Z823 80),(R u56 (R u39 Z2017 39) 56),Z3832,(R u80 Z823 80)⟩,⟨(R u18 Z1081 18),Z2362,Z4072,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z310 39),Z1394,Z2958,(R u39 Z310 39)⟩,⟨Z656,(R u98 (R u65 Z1689 65) 98),Z3467,Z656⟩,⟨(R u82 Z906 82),(R u98 Z2154 98),(R Z3909 u48 48),(R u82 Z906 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 Z2411 127),(R Z4136 u48 48),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u80 Z384 80),(R u124 Z1439 124),(R (R u59 (R (R Z3042 u43 43) u51 51) 59) u60 60),(R u80 Z384 80)⟩,⟨(R u80 Z713 80),(R u107 Z1781 107),Z3615,(R u80 Z713 80)⟩,⟨(R u115 Z962 115),(R (R u107 Z2219 107) u123 123),Z3971,(R u115 Z962 115)⟩,⟨Z1211,(R u98 (R u82 Z2577 82) 98),Z1211,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1286,(R (R Z2726 u55 55) u61 61),(R u65 Z125 65)⟩,⟨Z544,Z1515,Z3220,Z544⟩,⟨(R u80 Z810 80),(R u98 Z1937 98),Z3793,(R u80 Z810 80)⟩,⟨Z1053,Z2317,(R Z4041 u48 48),Z1053⟩⟩,⟨⟨(R u65 Z237 65),(R u59 Z1351 59),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z237 65)⟩,⟨Z618,Z1547,Z3317,Z618⟩,⟨(R u80 Z828 80),(R (R Z2061 u103 103) u120 120),Z3873,(R u80 Z828 80)⟩,⟨(R u82 Z1109 82),Z2367,Z4084,(R u82 Z1109 82)⟩⟩,⟨⟨Z331,(R u124 Z1424 124),(R (R Z2964 u123 123) u125 125),Z331⟩,⟨Z660,(R u34 (R Z1729 u2 2) 34),Z3536,Z660⟩,⟨(R u82 Z912 82),(R u98 Z2163 98),Z3942,(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 Z2424 127),Z4152,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z402,(R (R Z1469 u31 31) u61 61),(R u124 Z3112 124),Z402⟩,⟨(R (R Z745 u16 16) u31 31),(R u98 Z1828 98),Z3632,(R (R Z745 u16 16) u31 31)⟩,⟨(R u18 Z974 18),(R u124 (R u107 Z2252 107) 124),Z3978,(R u18 Z974 18)⟩,⟨Z1222,(R u115 Z2623 115),Z1222,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
