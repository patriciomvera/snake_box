import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1966115) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127004935774343) (lf 132505178595473) (lf 139104664330421)) (node (node (lf 5301854223) (lf 16107913306) (lf 5301854223) (lf 5301854223)) (lf 12685058197) (lf 5973401673) (lf 3195173)) (node (lf 87421443301523) (lf 1135011022429913260) (lf 6241853473) (lf 3490145)) (node (lf 121508719763613) (lf 50033081294923) (lf 129758144512202) (lf 16912613500))) (node (node (node (lf 11208302727) (lf 128655075131446) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 102158438002440724053245970) (lf 16712106168)) (node (node (lf 720655664502898824) (lf 128658296356966) (lf 720655664502898824) (lf 720655664502898824)) (lf 12416639143) (lf 12765570287955625001034) (lf 3408183)) (node (lf 7896026202252887867526) (lf 11953940565911115726914) (lf 860261) (lf 3457387)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 132507057627309) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 16912957564) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 1089990970954113170) (lf 139104060407996)) (node (lf 10403111059) (lf 101717107875993) (lf 6241869901) (lf 3293509)) (node (lf 17044376608779) (lf 98530627489893313900199942) (lf 127558852821190) (lf 3424633)) (node (lf 270361) (lf 15906480331) (lf 1666395641519816754) (lf 10940039198))) (node (node (node (lf 147339658502154) (lf 133054732320846) (lf 147339658502154) (lf 147339658502154)) (lf 8929061900174174208146) (lf 48934106587207) (lf 3383707)) (node (lf 954862087519248530) (lf 12550758555) (lf 1135028616763703500) (lf 3342675)) (node (lf 120409073901723) (lf 1035945575462789254) (lf 136904835670185) (lf 10470162460)) (node (lf 1482915) (lf 12322848423038629232654) (lf 68727329415253) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16643981347) (lf 1204363) (lf 1204363)) (lf 1035920284480454790) (lf 941365585509941392) (lf 9298276040562678857908)) (node (node (lf 113809185431687) (lf 15435874405) (lf 113809185431687) (lf 113809185431687)) (lf 1499191) (lf 66526426882073) (lf 3326245)) (node (lf 100615985504407) (lf 12483739806) (lf 1585318752055590944) (lf 3260771)) (node (lf 6936696433977169445004) (lf 58829174300683) (lf 1941613) (lf 10939990040))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 1053944578930204834) (lf 118211795902611) (lf 68727329366077)) (node (node (lf 936836693155233928) (lf 138553901154406) (lf 936836693155233928) (lf 936836693155233928)) (lf 828762948696850582) (lf 121510733439179) (lf 3522871)) (node (lf 84122774184073) (lf 1745101) (lf 1908965) (lf 3342701)) (node (lf 10671579287) (lf 1053955576194228362) (lf 132507057856721) (lf 12483526684))) (node (node (node (lf 5033385995) (lf 15435874371) (lf 5033385995) (lf 5033385995)) (lf 11289650596080848748562) (lf 7852433491) (lf 3187075)) (node (lf 14161240211) (lf 136901614182553) (lf 8389369941) (lf 3162443)) (node (lf 10404098780955983101962) (lf 127007486189767) (lf 1908841) (lf 3219847)) (node (lf 1335331) (lf 14027432077) (lf 134706483716275) (lf 113260301500446))) (node (node (node (lf 112711552835723) (lf 14362124374) (lf 112711552835723) (lf 112711552835723)) (lf 7852171315) (lf 12617996333166656897046) (lf 3522841)) (node (lf 17044108140551) (lf 4094074909) (lf 1135028616360984732) (lf 3490135)) (node (lf 8043492070650799079562) (lf 7047028807) (lf 9150666052578913616040) (lf 12214992950)) (node (lf 1482925) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 13825064995)))) (node (node (node (node (lf 1105927) (lf 12483739702) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 63227757764691) (lf 66528305946681)) (node (node (lf 711647915559436422) (lf 1966181) (lf 711647915559436422) (lf 711647915559436422)) (lf 30239992635415) (lf 5973286937) (lf 3440943)) (node (lf 118209782161559) (lf 175925887434784) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 139104396091627) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 14631256154) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 133605361377491) (lf 1711436585662906428)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 3825655833) (lf 120960977617098) (lf 3408193)) (node (lf 6789122479188201341064) (lf 1630279) (lf 57731273482279) (lf 3424627)) (node (lf 2214846493) (lf 6241755211) (lf 16175136976) (lf 10469810204))) (node (node (node (lf 13624254603) (lf 16912449603) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 14832804051) (lf 3285391)) (node (lf 86321931657363) (lf 1116994424628641944) (lf 8389369885) (lf 3490127)) (node (lf 120407194837147) (lf 127007083520135) (lf 136905372803303) (lf 3359103)) (node (lf 811043) (lf 8707854109071898132620) (lf 134156727894194) (lf 15369224222))) (node (node (node (lf 918828892453707914) (lf 16107880534) (lf 918828892453707914) (lf 918828892453707914)) (lf 7852236853) (lf 14430126278) (lf 3490077)) (node (lf 30238650327059) (lf 103916399665309) (lf 778271) (lf 3391835)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 1630362445917470794) (lf 14630912090)) (node (lf 1368103) (lf 1712209) (lf 136905641320661) (lf 14630469667)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 50033618214931) (lf 1693419988130136120)) (node (node (lf 114908697059469) (lf 16643981413) (lf 114908697059469) (lf 114908697059469)) (lf 1396146124410372118) (lf 1794139) (lf 3277107)) (node (lf 118209782210711) (lf 811075) (lf 1053968771944571042) (lf 3211625)) (node (lf 17044242358287) (lf 120410282221707) (lf 139104127639725) (lf 128653061865496))) (node (node (node (lf 110511187435657) (lf 15704997994) (lf 110511187435657) (lf 110511187435657)) (lf 352295) (lf 1089990970954121427) (lf 139104127525053)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 8120639541) (lf 990912328639266970) (lf 3547567)) (node (lf 828750302635278472) (lf 56630687948871) (lf 1612345848116297766) (lf 3309941)) (node (lf 270367) (lf 7315628109) (lf 64329148555315) (lf 133051376877596))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 14832803989) (lf 3449251)) (node (lf 117108525703317) (lf 103916399648939) (lf 121510733389981) (lf 3260753)) (node (lf 120407060603019) (lf 127008023044231) (lf 136904835915945) (lf 3473791)) (node (lf 1859747) (lf 43435743043599) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 5301723147) (lf 14630559834) (lf 5301723147) (lf 5301723147)) (lf 16443154611) (lf 14430027926) (lf 3473695)) (node (lf 47830836371463) (lf 139100906021021) (lf 6376054863) (lf 3318163)) (node (lf 103914386186389) (lf 14027399305) (lf 130307900334283) (lf 15704653930)) (node (lf 56628540137479) (lf 132505178595533) (lf 134706483601589) (lf 15435874339))))) (node (node (node (node (node (lf 1138823) (lf 1966243) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 132505178579089) (lf 9298276040563618513076)) (node (node (lf 87420906365067) (lf 133055537627226) (lf 87420906365067) (lf 87420906365067)) (lf 16443220149) (lf 8120901719) (lf 3227941)) (node (lf 100615582834835) (lf 1532087) (lf 5973352481) (lf 3514795)) (node (lf 121506572181645) (lf 58829979623499) (lf 129758144512170) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 16107618358) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 102158438020455122562727954) (lf 136905574121656)) (node (node (lf 7674566190327676371080) (lf 16108011622) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416639127) (lf 12765570287955625000986) (lf 3424567)) (node (lf 7896026205551422750854) (lf 1679561) (lf 893029) (lf 3178861)) (node (lf 10805829787) (lf 129207314768011) (lf 8855504637150434525356) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 13825065027) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 1744981) (lf 1139544861982818492)) (node (lf 12013723795) (lf 136901614297257) (lf 8389369947) (lf 3342661)) (node (lf 50029859676187) (lf 98531217785703672605851654) (lf 127558852821158) (lf 3449251)) (node (lf 88521357631633) (lf 13758980237) (lf 1666395641519685682) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 136353267253326) (lf 86321394720907) (lf 86321394720907)) (lf 1482805) (lf 48934106587159) (lf 3178765)) (node (lf 1237015) (lf 102816351084699) (lf 995415378645057692) (lf 3359063)) (node (lf 120409073868947) (lf 1646665) (lf 9150666052579048063144) (lf 10604380190)) (node (lf 1417385) (lf 114912858267791) (lf 68727329415221) (lf 1523747)))) (node (node (node (node (lf 1335435) (lf 16644333688) (lf 1335435) (lf 1335435)) (lf 1035927981061849222) (lf 1080978823225868432) (lf 2039929)) (node (node (lf 113810124972175) (lf 15436914790) (lf 113810124972175) (lf 113810124972175)) (lf 31339772796967) (lf 8120901717) (lf 3162407)) (node (lf 118208171548823) (lf 499769) (lf 1585318751787155488) (lf 3309923)) (node (lf 8117288054694580748428) (lf 58829979607051) (lf 68726792478797) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 1523779) (lf 11208417415) (lf 11208417415)) (lf 1053936882281627786) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 936836693155217544) (lf 16108044394) (lf 936836693155217544) (lf 936836693155217544)) (lf 1515577) (lf 121510733439131) (lf 3277117)) (node (lf 101715094462613) (lf 1876173) (lf 1941733) (lf 3285391)) (node (lf 10671546511) (lf 1053962173263995018) (lf 132506990739664) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 11289920812058490978322) (lf 7852466261) (lf 3195139)) (node (lf 14161436819) (lf 833265998702641304) (lf 6241820701) (lf 3342667)) (node (lf 10404368996933625331722) (lf 113812943986823) (lf 66527500755017) (lf 3375485)) (node (lf 319523) (lf 15906611405) (lf 134706483585203) (lf 117658348077086))) (node (node (node (lf 95118293082253) (lf 15369683030) (lf 95118293082253) (lf 95118293082253)) (lf 4094107701) (lf 12617996333166656798742) (lf 3244315)) (node (lf 30238650343447) (lf 8389107765) (lf 778331) (lf 3539287)) (node (lf 8043618172539877081226) (lf 5973352521) (lf 1925227) (lf 1523856)) (node (lf 1876141) (lf 114363102478478) (lf 112434676543674628493180980) (lf 13825761358)))) (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 15637881001) (lf 63228026200147) (lf 66527500640313)) (node (node (lf 927820697673220230) (lf 1966309) (lf 927820697673220230) (lf 927820697673220230)) (lf 1396146674501828646) (lf 8120901657) (lf 3457327)) (node (lf 118208171532435) (lf 581699) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 132507057873101) (lf 119856968712216))) (node (node (node (lf 84122371432583) (lf 1523813) (lf 84122371432583) (lf 84122371432583)) (lf 15906349229) (lf 120410953375891) (lf 1711436585126035516)) (node (node (lf 3422740499) (lf 16242311282) (lf 3422740499) (lf 3422740499)) (lf 8120639543) (lf 990912328639266970) (lf 3440961)) (node (lf 720660063086346376) (lf 47834058006599) (lf 57731273252903) (lf 3506547)) (node (lf 2214846493) (lf 7315497035) (lf 132506990739664) (lf 126454307012636))) (node (node (node (lf 10403045515) (lf 117661569302606) (lf 10403045515) (lf 10403045515)) (lf 133602810945683) (lf 16443416787) (lf 3293443)) (node (lf 99516071190675) (lf 12685107379) (lf 139103053766869) (lf 3539279)) (node (lf 102814874558611) (lf 127008023109831) (lf 132506789404873) (lf 3383707)) (node (lf 1368227) (lf 1695823) (lf 134156727763122) (lf 126454441230366))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 12416622771) (lf 118211594469526) (lf 3359007)) (node (lf 47830836371475) (lf 139100906021045) (lf 6376087639) (lf 3473755)) (node (lf 85837127663781805736230924) (lf 15638012103) (lf 1630362445917470762) (lf 1179749)) (node (lf 3691307015) (lf 5436465229) (lf 136905641320629) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 12214640694) (lf 4764917767) (lf 4764917767)) (lf 7181000715) (lf 63227757748243) (lf 1693419987324829752)) (node (node (lf 88520417992841) (lf 16644874360) (lf 88520417992841) (lf 88520417992841)) (lf 12416639155) (lf 51133398278219) (lf 3309875)) (node (lf 118209782145159) (lf 630857) (lf 1089997568963535010) (lf 3309929)) (node (lf 10551960966121102983190) (lf 129206375243915) (lf 130307900154029) (lf 16107372568))) (node (node (node (lf 110512261177481) (lf 1966266) (lf 110512261177481) (lf 110512261177481)) (lf 352271) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 8120639513) (lf 120410617757850) (lf 3178821)) (node (lf 828750302635262088) (lf 47834057990151) (lf 1612345848116068390) (lf 3342709)) (node (lf 2214830105) (lf 7315496973) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 6863008549520194945170) (lf 16443416725) (lf 3482023)) (node (lf 117110136316053) (lf 103916399648923) (lf 139103053766813) (lf 3162451)) (node (lf 120409073885339) (lf 1035945575865450695) (lf 136905372803273) (lf 3506559)) (node (lf 160535408967714) (lf 12322848423588720623686) (lf 68727597867123) (lf 136350046027806))) (node (node (node (lf 2080497671) (lf 15369715802) (lf 2080497671) (lf 2080497671)) (lf 12685090997) (lf 118211594469526) (lf 3490079)) (node (lf 47832447049751) (lf 139100905971869) (lf 6376054815) (lf 3375457)) (node (lf 121506572230805) (lf 15638012041) (lf 130307900334251) (lf 1966224)) (node (lf 10847144912192639614982) (lf 114912858316945) (lf 139104933028053) (lf 15436374118))))) (node (node (node (node (node (lf 1204359) (lf 16241279011) (lf 1204359) (lf 1204359)) (lf 819747502366670982) (lf 132505178546321) (lf 9150688575524852891828)) (node (node (lf 113809185431691) (lf 136354072559706) (lf 113809185431691) (lf 113809185431691)) (lf 16443154581) (lf 5973401625) (lf 3260709)) (node (lf 118207768879251) (lf 1532063) (lf 1585318752055656528) (lf 3539297)) (node (lf 121508719730837) (lf 58829979639883) (lf 129758144315562) (lf 86871619387416))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 129205167022219) (lf 120410953392339) (lf 16712007864)) (node (node (lf 936828446616682632) (lf 133056342933606) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282388631) (lf 12765570287955624935450) (lf 3473719)) (node (lf 84628054252200188107210772) (lf 1745097) (lf 958565) (lf 3244397)) (node (lf 10805829783) (lf 1053962173398221003) (lf 9298226494919463764140) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 14362001475) (lf 5033287691) (lf 5033287691)) (lf 63225475784723) (lf 5973385299) (lf 3129438)) (node (lf 14161207443) (lf 136901614297241) (lf 6241869853) (lf 3211591)) (node (lf 50029859659795) (lf 98531217821732469624815622) (lf 127558852591782) (lf 3539321)) (node (lf 88521357598865) (lf 14832771277) (lf 1666395090623021106) (lf 12483543070))) (node (node (node (lf 95117487743115) (lf 138552290541646) (lf 95117487743115) (lf 95117487743115)) (lf 3825639475) (lf 48934106488855) (lf 3211543)) (node (lf 17044108140563) (lf 846779546229620890) (lf 1135028616763703452) (lf 3408215)) (node (lf 120409073868939) (lf 5436416071) (lf 8855486620552901755048) (lf 1179683)) (node (lf 1482921) (lf 113813078204559) (lf 68727597867093) (lf 1523875)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 1728595) (lf 66528306077785)) (node (node (lf 113810124955787) (lf 15704342629) (lf 113810124955787) (lf 113810124955787)) (lf 31339772796951) (lf 5973385241) (lf 3162411)) (node (lf 100615582834823) (lf 499745) (lf 1859683) (lf 3342691)) (node (lf 8117414157133615939732) (lf 99740291179273090748661770) (lf 1639370194860933196) (lf 12483493912))) (node (node (node (lf 13355901063) (lf 13825949774) (lf 13355901063) (lf 13355901063)) (lf 12684992683) (lf 120410819158163) (lf 1711436585663037532)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 3825655861) (lf 121510733373595) (lf 3350935)) (node (lf 101715631349911) (lf 1876181) (lf 2007269) (lf 3482023)) (node (lf 720663361889681550) (lf 1679437) (lf 16175169768) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 1966147) (lf 9597722763) (lf 9597722763)) (lf 133602945179827) (lf 7852499029) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1116994424628740264) (lf 8389369933) (lf 3359055)) (node (lf 87421711769747) (lf 127008023060679) (lf 1621353597059760200) (lf 3391869)) (node (lf 352291) (lf 14832738445) (lf 133605898215603) (lf 119857371365406))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 7852204085) (lf 12617996332616565440534) (lf 3326235)) (node (lf 47830836387863) (lf 8389107741) (lf 778327) (lf 3211609)) (node (lf 1286173) (lf 7047094345) (lf 59930565173323) (lf 13825605710)) (node (lf 1876149) (lf 114363102445710) (lf 112434676557187076642734132) (lf 14362001443)))) (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 63227623530515) (lf 1693419988130267224)) (node (node (lf 927828394254614662) (lf 16241279077) (lf 927828394254614662) (lf 927828394254614662)) (lf 1396146674501828630) (lf 66526426767385) (lf 3522863)) (node (lf 118209782145171) (lf 614467) (lf 106994141370980030466244642) (lf 3539303)) (node (lf 1302559) (lf 113813212455051) (lf 132507057873069) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 1876154) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 133605092909203) (lf 139104664527069)) (node (node (lf 5570224147) (lf 16644964472) (lf 5570224147) (lf 5570224147)) (lf 66524279136281) (lf 120960977617050) (lf 3506497)) (node (lf 828750302635278484) (lf 56630151028807) (lf 56631493189671) (lf 3178869)) (node (lf 2214846489) (lf 6241787981) (lf 1990771) (lf 128653330300956))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 14295916693) (lf 3326211)) (node (lf 117108257235091) (lf 12685107371) (lf 121510733455517) (lf 3211601)) (node (lf 120407060603027) (lf 118211393151111) (lf 132506789404841) (lf 3408255)) (node (lf 1400995) (lf 44535523139655) (lf 1099011914909499570) (lf 128653464518686))) (node (node (node (lf 2080497675) (lf 136353804124246) (lf 2080497675) (lf 2080497675)) (lf 12685058227) (lf 14430126230) (lf 3408159)) (node (lf 47832446984211) (lf 103916399599773) (lf 6376087631) (lf 3490139)) (node (lf 121506840682651) (lf 13490512009) (lf 1630362445917274154) (lf 1876112)) (node (lf 6912663591) (lf 5436465225) (lf 139104664576213) (lf 1335397)))) (node (node (node (node (lf 9597689991) (lf 15369420854) (lf 9597689991) (lf 9597689991)) (lf 1342130965958639626) (lf 63228026183699) (lf 16712106216)) (node (node (lf 114908697059465) (lf 16912449637) (lf 114908697059465) (lf 114908697059465)) (lf 101717107957927) (lf 51133398278171) (lf 3326259)) (node (lf 6715326495144419672198) (lf 827469) (lf 1089999767986790562) (lf 3342697)) (node (lf 10551960966121102983182) (lf 129207314800843) (lf 139104396091597) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 16241868914) (lf 900812294115631238) (lf 900812294115631238)) (lf 319503) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 12013707411) (lf 138555109113976) (lf 12013707411) (lf 12013707411)) (lf 101717107974297) (lf 1810525) (lf 3195205)) (node (lf 1269787) (lf 56630151012359) (lf 1612345298024710182) (lf 3252619)) (node (lf 2214830105) (lf 14027432139) (lf 63228563054643) (lf 138548935098396))) (node (node (node (lf 13624500363) (lf 128656685744206) (lf 13624500363) (lf 13624500363)) (lf 8929061901273753084066) (lf 1098999269653364884) (lf 3514795)) (node (lf 117110136348821) (lf 103916399583387) (lf 139103053717661) (lf 3277139)) (node (lf 120407194820755) (lf 963883583378350214) (lf 136905372803241) (lf 3539327)) (node (lf 1384611) (lf 12322848423588720623630) (lf 66528306159701) (lf 138549069316126))) (node (node (node (lf 43432789794823) (lf 126458467762266) (lf 43432789794823) (lf 43432789794823)) (lf 12416622741) (lf 5973401685) (lf 3522847)) (node (lf 47832446984199) (lf 139100905906333) (lf 6375989279) (lf 3408225)) (node (lf 121506572230797) (lf 1044949476249747592) (lf 130307900137643) (lf 16241524850)) (node (lf 100616656707719) (lf 132505178595529) (lf 139104933028021) (lf 15704342563))))) (node (node (node (node (node (lf 1335431) (lf 16241680498) (lf 1335431) (lf 1335431)) (lf 1035927981128999074) (lf 1080978823360118984) (lf 9298262528114529304756)) (node (node (lf 87420906365063) (lf 138553095848026) (lf 87420906365063) (lf 87420906365063)) (lf 9002857885867424759956) (lf 66526426882121) (lf 3309861)) (node (lf 87421443301511) (lf 1499295) (lf 1585318752055656480) (lf 3162467)) (node (lf 121508719730829) (lf 50033081278475) (lf 129207784521898) (lf 10200834072))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 837764100167843978) (lf 133605092925651) (lf 2072701)) (node (node (lf 936836693155233932) (lf 136354877866086) (lf 936836693155233932) (lf 936836693155233932)) (lf 12282290327) (lf 12765570287405265141786) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 1876169) (lf 1876195) (lf 3309933)) (node (lf 10805829775) (lf 981897982156300426) (lf 9298240007367613317292) (lf 100066027552796))) (node (node (node (lf 2885902347) (lf 14630469699) (lf 2885902347) (lf 2885902347)) (lf 63225610002451) (lf 6241820755) (lf 3162371)) (node (lf 12013756563) (lf 136901614280857) (lf 68725718605853) (lf 3342663)) (node (lf 50029859659787) (lf 118211393167559) (lf 127008761233574) (lf 3187075)) (node (lf 88521223381137) (lf 15906513101) (lf 134706483716307) (lf 10603749406))) (node (node (node (lf 112710479093899) (lf 119861129461846) (lf 112710479093899) (lf 112710479093899)) (lf 4094074931) (lf 12617996333166656897094) (lf 3490073)) (node (lf 30238247673875) (lf 1548349) (lf 1135028616763637916) (lf 3424599)) (node (lf 6862900449933387776138) (lf 5973286983) (lf 9150634525732254580904) (lf 1335440)) (node (lf 1876137) (lf 114363102478534) (lf 68727597867061) (lf 1335363)))) (node (node (node (node (lf 89070240874630) (lf 16912769148) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 50033618231379) (lf 66528306077753)) (node (node (lf 113810124955783) (lf 15705350250) (lf 113810124955783) (lf 113810124955783)) (lf 31339772698647) (lf 8120901705) (lf 3309867)) (node (lf 118207768879239) (lf 466977) (lf 63229100089443) (lf 3359079)) (node (lf 8117414157133615939724) (lf 99740291233316286277107722) (lf 1639378441399468108) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 14362820694) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 133604958691475) (lf 1711436585663037500)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 66524279136309) (lf 120410684874907) (lf 3375425)) (node (lf 101715094462601) (lf 125358554317000) (lf 1892455) (lf 3391859)) (node (lf 1318945) (lf 5436448843) (lf 16175169744) (lf 119857237147676))) (node (node (node (lf 11476770955) (lf 16241279043) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 7852433429) (lf 3260675)) (node (lf 46732801187861) (lf 1116994424628740248) (lf 6241755165) (lf 3457359)) (node (lf 87421711769739) (lf 118210990497927) (lf 1621361843598295112) (lf 3416479)) (node (lf 417827) (lf 15906480269) (lf 134156727894226) (lf 10604027934))) (node (node (node (lf 112711552966797) (lf 128657222615126) (lf 112711552966797) (lf 112711552966797)) (lf 4094074901) (lf 118211661586583) (lf 3375389)) (node (lf 47832447000599) (lf 1423205656064065564) (lf 778319) (lf 3359067)) (node (lf 85837127663781805736280084) (lf 7047159881) (lf 58830516477995) (lf 14362476630)) (node (lf 1026919682631073954) (lf 113813011087502) (lf 139104933028083) (lf 14362632278)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 1044936279962468488) (lf 63228026216531) (lf 1693419988130267192)) (node (node (lf 79724190736521) (lf 16242221170) (lf 79724190736521) (lf 79724190736521)) (lf 1396146674501730326) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 118208171532423) (lf 680003) (lf 133606435250403) (lf 3178857)) (node (lf 18144022454287) (lf 129207314784459) (lf 139104127639757) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 15436562534) (lf 92919001391241) (lf 92919001391241)) (lf 1062952877763674252) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 3422773267) (lf 16913399932) (lf 3422773267) (lf 3422773267)) (lf 3825639449) (lf 120960977551514) (lf 3522881)) (node (lf 828746454143238280) (lf 56630687899719) (lf 1612345848116297798) (lf 3277173)) (node (lf 2214846489) (lf 7315529805) (lf 64329148555347) (lf 16107405340))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 16443482325) (lf 3350935)) (node (lf 99516339658901) (lf 12685107355) (lf 139103053766861) (lf 3244369)) (node (lf 102814874558603) (lf 127007486173319) (lf 136904835915977) (lf 3441023)) (node (lf 1466531) (lf 44535523139599) (lf 133605831098546) (lf 16107421726))) (node (node (node (lf 43432789794827) (lf 138552827412566) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 118211594469526) (lf 3440927)) (node (lf 30238650327047) (lf 139100906021037) (lf 6376087583) (lf 3539291)) (node (lf 86322065875085) (lf 15638077641) (lf 1630361895557480490) (lf 15436218470)) (node (lf 6912532487) (lf 1513254010252525640) (lf 139104664576181) (lf 1876131)))) (node (node (node (node (lf 10134560903) (lf 126456051843126) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 102157552558725185994768402) (lf 136905574121656)) (node (node (lf 114909770817677) (lf 16913309820) (lf 114909770817677) (lf 114909770817677)) (lf 101717107957911) (lf 51133398212635) (lf 3359031)) (node (lf 7895918115861830975622) (lf 827477) (lf 827491) (lf 3391851)) (node (lf 10551960966121102950414) (lf 120410416439435) (lf 139104396091565) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 16644522104) (lf 900812294652502150) (lf 900812294652502150)) (lf 166029074677774) (lf 1089990970819895442) (lf 139104597278908)) (node (lf 14161191059) (lf 136901614297269) (lf 6241869909) (lf 3227973)) (node (lf 17044376608787) (lf 56630687883271) (lf 128108608643271) (lf 3375481)) (node (lf 270365) (lf 14832738507) (lf 1666395641519816786) (lf 10603487262))) (node (node (node (lf 7453250302387237781643) (lf 16107814990) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8929043885775664726162) (lf 1761367) (lf 3547567)) (node (lf 954862087250813074) (lf 12550824091) (lf 139103053652125) (lf 3293523)) (node (lf 120407194820747) (lf 1035941177416278150) (lf 132506789159081) (lf 10201727000)) (node (lf 1417379) (lf 12322848423588720590862) (lf 66528306159669) (lf 12214255651))) (node (node (node (lf 5301723143) (lf 128657491050586) (lf 5301723143) (lf 5301723143)) (lf 16443187381) (lf 66526426882133) (lf 3178789)) (node (lf 84023517546404981246148614) (lf 851282596235411612) (lf 6241853521) (lf 3440993)) (node (lf 103914654638221) (lf 1663051) (lf 129207851638955) (lf 16644178040)) (node (lf 127005875314855) (lf 114912858284177) (lf 136905641074869) (lf 15704809578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf6a45fc43108e1 0xc6429b48c189de 0xdc41f548c38626 0xcc423848c587de) (w 0x1c3e3a9870e918f 0x1d4c33948c98d5e 0x1a42465c6af0ce7 0x124c3cd46918e86)) (q (w 0xfec1f548cd916a 0x1ade32f86b6919f 0x234638887430ced 0x1acc469c7430e81) (w 0x150246bc61711ab 0x1d0c37f48d98a2e 0x142c3a0c74111b7 0x13c428548dd8c32))) (q (q (w 0x19cc37d48df8372 0x238e3ad864491c3 0x239e33d88e58cba 0x1d4432248e9833e) (w 0x23b639f88eb8cc2 0x1d42477c7530e7d 0x19143a8c6fb0ea6 0x1a1a479c50b11e3)) (q (w 0xc840ed86c10df2 0x23de476861891eb 0x14f447cc65b0e25 0x23f639f861691f7) (w 0x12c2477c8ef0d3d 0x941f648ff873a 0xfec1ff832e9203 0x24161ca832e9207)))) (q (q (q (w 0x160233ec65f0cf9 0x197c3ae49078b8e 0x1cb433c49098c8a 0xcc41f6490b8d26) (w 0x243e0878478921b 0x244627584f10f99 0x244e0eb8259001d 0x2456433835310f9)) (q (w 0xa4a34bc7470d2d 0x9fc30449178566 0x246e1b884789233 0xdc41af83f9065d) (w 0x247e139825a923b 0x1bf2490c5910b55 0x1872491c74d0e9e 0x1fbc00749258ab6))) (q (q (w 0x1c063818700924f 0x1cb436749298d6a 0x1b4638186d09257 0x142232cc6590d45) (w 0x1d3c358492d91c2 0x13cc3e646b18e9a 0x5540ac800e925f 0x24ce3a986ee9263)) (q (w 0x24c441849358df6 0x1fcc00749318fca 0x56c0a981570fe7 0x203c00749319262) (w 0x1f963f2800e926f 0xf9a49cc14d029e 0x1d5c322493b86a6 0x242648486a88eaf))))) (q (q (q (q (w 0x24f626b8391096d 0xa5a49fc65b0d25 0x13ec42949418556 0x13e43e549438f92) (w 0x3a4a1c94309fa 0x251619787f78fee 0xa5a34fc7530d3d 0x1a7c357494791de)) (q (w 0x252e32e86a69293 0x18ea4a6c67b052e 0x1b9a4a7c52b0a5a 0x254e33b89518e86) (w 0x1cfc371c7530dc5 0x255e32c867692ab 0x252e33d894b0531 0x1d623f0c7e1001d))) (q (q (w 0x1a4e32286930e5a 0x21d232fc65f0d29 0xcba34ac8170566 0x120c413495989ae) (w 0x1b8c37d495b902e 0x257e3a7874c92bb 0x1a6232ec65d0cf5 0x1946342824b0ca2)) (q (w 0x19ee43587ef03dd 0x18f23f7c6bb0641 0x7ba4b0c52b0a5a 0x1a22407c89f101e) (w 0x188232bc1db0cae 0x11bc1f746898bde 0x258e276882e913f 0x17424b2c43308e9)))) (q (q (q (w 0x145c2c149678bde 0x1bec3a986cc92d3 0x1d4e3a786f08d9b 0x19e24b5c5ef0c39) (w 0x1544436496d9256 0x16742d7496f90e2 0x1a4634886a292e3 0xfb41f380570121)) (q (w 0x24be49787ca8d47 0x24bc27d84f710cd 0x25ce1cf84b0925f 0x3a4bac41710f9) (w 0x13c43e547eb8fd6 0x13c43e9497789da 0x25ee28787d492f3 0x25fe278897d8fb2))) (q (q (w 0x1f424c0c27701c1 0x13c43e0498389e2 0x149c29685ce930b 0x262648e85b0930f) (w 0x8224c5c42908e9 0x83c2d8420983a6 0x16b41bb8566931b 0x1c0c3ad498f8b5e)) (q (w 0x14a4296861e8eb7 0xff42a9837c9323 0x8b411985849327 0x14ac1e385a6932b) (w 0xc94194840a932f 0x266e1ab83ec9333 0xb3e16881e5059d 0xeaa168c7430e61)))))) (q (q (q (q (q (w 0x1540504731877a 0xf1c2d2499d809e 0x79c10985b10b5a 0x78c0f482cc933f) (w 0x12ec1df83a89343 0x1ac418849a3896a 0x1ac626882ed0c62 0x269640c81f510f9)) (q (w 0xfb24d3c21306f9 0x14ac2d249a987e2 0x1a46348823e8b4b 0x19fc4d5c7470c8d) (w 0x86c4d6c1db0002 0x1f14045876a935f 0x124c30c49b1905a 0x26d62ed87da9367))) (q (q (w 0x22ba397c74f0e5d 0x26d43ee49b78566 0x26e61bf8570936b 0x191e32486470001) (w 0xfb2324c37106c1 0x176c2e149bb805a 0xa5c477861a937b 0xfbc32483ea91df)) (q (w 0xac4159879e8c93 0x81e0e98206937f 0xcba4e0c1f5052d 0x176c31849c387fa) (w 0x26ce15a89b2938b 0x146a4e3c1f50a79 0x1a9228dc1d90a4e 0x16c2c3465b8cb6)))) (q (q (q (w 0xe741f749c980b2 0x15402b85869397 0x273e2c88582939b 0x274627784f10f91) (w 0x18ea4e9c911073a 0xb9c31f49d58bb2 0x164431d49d78bb2 0x276e278878493b3)) (q (w 0x12c44acc4d312b1 0x58c21984ba93bb 0x26164c2800e93bf 0x2752239c10508e5) (w 0x12d24eac5bf0b12 0x1cb439049e182c6 0x196e32d87128e43 0x10f2389c74f0e3d))) (q (q (w 0xff41f6471f88a6 0x27962a985aa93c7 0x19024f3c5890ae1 0x1d1c36d49e988ae) (w 0x14da4f5c6bb0db7 0x1d1c36449ed8a92 0x27be2ed88648d93 0x18724f8c39d0975)) (q (w 0xd1c23c49f38a92 0x27de21884ba93eb 0xfba388c7430e21 0x14c1f5474386a6) (w 0x251e4a3861693f3 0x11d24fdc34707cd 0xefc25a49fd8182 0x28061aa847a93ff))))) (q (q (q (q (w 0x181a501c451065d 0x281630e862504fe 0x12dc1e28a0308e9 0x27542b84a07868e) (w 0x14ec32d829693ab 0x282e13982ca9413 0x187431082130ac9 0x283e3908574941b)) (q (w 0x18ca3c4c789001d 0x1aea330c6610e96 0x1aee19080011356 0x26ae31b82830c11) (w 0x28120eec1dd001d 0x1742508c61d0a5a 0x149c28c4a138a1a 0x79c01d832e8a33))) (q (q (w 0x139419484e68077 0x139e02d83ee89cb 0x12da50ac43108e9 0x173a50bc4d7072e) (w 0x10ac25a8a1988ae 0x28761ce83e69437 0x18822b0c5610c39 0x76a50fc61d0426)) (q (w 0xf3405246518ca2 0xeec47a4a21878a 0x18c431982b9089e 0x1d2c188816f02e2) (w 0x12ea0b7c6af0cde 0x9542eb417193fe 0x113e3a786748777 0x141a337c5db11ed)))) (q (q (q (w 0x1d4c3aa49ff91e2 0x289632284a11447 0x1aea513c4eb0986 0x5ba514c381070e) (w 0x5be0d882ed0286 0x28ae1bb83710a89 0xea2516c5170b9d 0x28be25a84b100b6)) (q (w 0x28c614a8957033d 0x1812519c2ed0621 0x1bba51ac2790b96 0x1852330c4a10cc2) (w 0x16c2377c5490bb2 0x25742854a378aa2 0x113c3784a3988d6 0x106420786ba889f))) (q (q (w 0x1bc63ac8644881f 0x15242d8472d8e5a 0x28ee15d861b0eb3 0x28f61c281430949) (w 0xfa472c8e50de9 0x7605580a7003a 0x129251fc35308f5 0x16c4fc4a418986)) (q (w 0x1d563aa864493f3 0x1bd42df87030e65 0x290e108803c8e67 0xe3432a86ad0d95) (w 0x165c2c04a458002 0x242414a4a478726 0x1b3e39686ce9213 0x239c0cd472d87c2))))))) (q (q (q (q (q (q (w 0x1b9c46d850691cf 0x236e2aa85428dcf 0xfd42854a4983fe 0x293625e89fe9497) (w 0x1d6e322875b0dd1 0x1d52527c4d113fd 0x18b43a6c74d0e9e 0x294626189fe8e9f)) (q (w 0x236a361c6c30641 0x236e0f785a70402 0x1872529c2a508e9 0x27cc29b4a558b52) (w 0x1ba638186e894af 0x28ca52cc2251225 0x1ae43544a5b8d6e 0x11c401684748d53))) (q (q (w 0x297e0e089fe94bb 0xf9a530c2c50c45 0x1882531c3eb0052 0x941f74a65858a) (w 0x29a6500835514cf 0x29ae52e835f08e1 0x29b61f38a6306c1 0x66a161c2c30c49)) (q (w 0x25442344a6f81f6 0xa6c3104a718dfe 0x150c106862494e7 0x7fc2a14a758ab2) (w 0x9342e84a778ab2 0x1afc1904a798be6 0x150c017835c8d7f 0x151a53ec54114f7)))) (q (q (q (w 0x154430e4a7f86ae 0x2a0e01383ec9503 0x11da542c5ef0c75 0xcc0514a878662) (w 0x2a2e1c98a6c9513 0x1912360c6c10641 0x9e43044a8d89ee 0x1852547c5cf0bae)) (q (w 0x153c29b4a918e82 0x27ae4f583209527 0x12ea37ac7030de9 0x3ec14a4a9582ca) (w 0x2a6606c845c952f 0xe9a54dc4d30c75 0x2a762c1858100ba 0x130c54687510a11))) (q (q (w 0x23c647885088ea3 0x288e3228a230945 0x16aa546c35308e1 0x2f44c04a9f8aa2) (w 0x14660ec8518817b 0x812130c1d704c1 0x74c105420583a6 0x181629686048417)) (q (w 0x1472303c52d0c0d 0x75c12f451d83b2 0x89e0ea822684bf 0x8aa114c1d50451) (w 0x14b4301422b83aa 0x9760eb825c8c07 0x246212dc1d704b5 0x14b430449198a5a))))) (q (q (q (q (w 0x168e29585a28c13 0x15922b1c5290ac5 0x14a42b445658a52 0x169e29585a68ad3) (w 0x247a2b3c5290acd 0x14b451a491f83ae 0x26ae22b89aa9303 0x17aa2a6c5210a99)) (q (w 0xc4c1a245eb8a4a 0xe3e18a838e868b 0x8721c6c3150719 0x14842a7421d839a) (w 0x17b629285ec8a9f 0x92a2f4c5250bd1 0x73c124424b839e 0x163e291858e8493))) (q (q (w 0x108a2c6c5230b19 0xc5c20f4423862e 0x108618b8420883f 0xd0a0fdc1cb03f5) (w 0xc4c1a043438626 0x144e0e885128683 0x1452288c1d10a21 0x4144c5451583a2)) (q (w 0x264e1a48992946b 0x2912520c4eb1481 0x7344d74a45862a 0x28e62768a38935f) (w 0x2942514c3151451 0xc5c2074a5189d6 0x1d462788750881f 0x246dc00711b5)))) (q (q (q (w 0x195400046538ca6 0x192e32580008cab 0x2326c64d0001 0x19fc0ed40018c9e) (w 0x19fe34081da8c9f 0x76a340c68303b5 0x1a1c0ed46838d0a 0xc8635e832083b7)) (q (w 0x199a322c75d0c89 0x1c0c33846678e06 0x19a635c86688ce3 0x1a2a342c7470e0d) (w 0x1d1c34646878e8e 0x192e3a4864a8d17 0xc8233fc7490cfd 0x1cf432643218e92))) (q (q (w 0x1a0639e86808c9b 0x1c22346c73d0d7d 0x1cac36c46b98e56 0x639580008d7b) (w 0x1b7a341c72b0d05 0x1be432946bf8df2 0x1b0637c86c08ca7 0x1a72336c6ad0cd9)) (q (w 0x1ab432a469d8d5a 0x74e0e9800e8cab 0x3a0f0c1e1001d 0x72400741d983b2) (w 0x7560ea800e8393 0x3a0ebc1d7001d 0x1f9c00741df83be 0x1b663fa800e8d5b)))))) (q (q (q (q (q (w 0x3a36fc7c1001d 0x201c00746f98ff6 0x1c1e401800e8e07 0x3a384c7a5001d) (w 0x1ffc007472b9016 0x3e3b3800e8e7b 0x7ba003c00703dd 0x340f7400b8016)) (q (w 0x7be18c8512801b 0x1452288c3190a21 0x147c0f745138632 0x144628f851083df) (w 0x1472289c51f0a25 0x114c4c045158a4e 0x1d1e29689aa8a3b 0x236a3a4c4fb14dd))) (q (q (w 0xcc41f3475d8a56 0x11b40cc83e08ecf 0x1d4c4a8892b094e 0x1e963aa87570de2) (w 0x10ea3e0c20304b5 0x1f9e06581d706b2 0x16940f185670b61 0x247a3fdc5af0feb)) (q (w 0x1c0eb47ff853e 0x32c2e848038016 0xf2c2d748078876 0x236e2a588f49017) (w 0x1a6a4c0c8eb0d5d 0xe6425b49ab8ca6 0x18644aa846894df 0x2a861c88a6c92ab)))) (q (q (q (w 0x175a50cc4511431 0x672551c5d108a6 0xeaa552c3e112da 0x2a9e1f683e700ae) (w 0x2aa631f82330b45 0x67c07c80f30ca9 0x2ab62f88a809557 0x28f2557c4271519)) (q (w 0x239451e4ab1898e 0x2ad636783dc9567 0x284a55bc6550dc1 0xd6423d4a138482) (w 0x2aee20e8a289573 0xc4255ec74d0c61 0x3bc4aa4abf8d6e 0x26064c0831092ab))) (q (q (w 0x18b2560c5890b5d 0x257c25085bf0ada 0x2b1649583e09587 0x15c001836107d9) (w 0x18fa563ca6d0756 0xbe431f4ac988a6 0x2b3611785a69597 0x2b462c08acf8b0e)) (q (w 0x2552569c0ef08d1 0x164454e4955856a 0x1634360872695ab 0x19fc38c854c95af) (w 0x2b661ce84b68cff 0xd0a56dc0731219 0x18ea56ec6550d8e 0x2b7e2fd8aa99552))))) (q (q (q (q (w 0x18ea570c13d096d 0xe745684ae38bf6 0x2b9e09e874895cb 0x11d2574c55114f9) (w 0x131c2514aeb881a 0xa0c3024aed8286 0x1cce39984a095df 0x2892578c02908f5)) (q (w 0x2bbc3204a25870a 0x10342384aef8c76 0x2bd62c7857095e7 0x11d24f5c9eb0841) (w 0x137c1974af78216 0x109c54c4af989ba 0x195c3944a998bea 0x2bee0e083108e53))) (q (q (w 0x11e423880c5087d 0x1636392858c95fb 0xd3457fc5530a81 0x16aa581c5171603) (w 0x16b2582c37306e2 0x11e2583c5af06ee 0xd644874b098216 0x2c3628b8a8e9617)) (q (w 0xcec235801507c1 0x2c3e28b85808677 0x2c4630d826d0bd5 0x1512589c4270b9d) (w 0x17d45894b1583fe 0x2c4658886149627 0x28ba58bc5f70ba1 0xf6a58cc5910b3a)))) (q (q (q (w 0x195258dc3b50762 0xf7c1ed8045002a 0x11ac05a8422963b 0x153430a4b1f88ce) (w 0x2c8e14682489643 0x107a592c40d0b9d 0x2c9e2e085bf0176 0x2ca62c983970b01)) (q (w 0xf7c1ed8045071d 0xf0e1e180a2871f 0x1c721edc11b1571 0xd342384ab98cae) (w 0x2afe55f87049657 0x154c23a82a70a89 0xe8c25b4b2d869a 0xdcc2a14b2f82ca))) (q (q (w 0xb5c3204b318a8e 0x29c653885069667 0x1aea59ac2830c11 0xefc54e4b3780ee) (w 0x11e259cc517161e 0x2c142384b3b86b2 0x2cfe496819a967b 0x2cf25a0c2410529)) (q (w 0x171c31e4b3d8b22 0x2d1606880cc9687 0x10f25a1cb431539 0x10ea5a3c4b70192) (w 0x119a5a4c3a70012 0x10342334b4b8672 0x2d3e3088630969b 0x2baa0b7c4c702dd)))))))) (q (q (q (q (q (q (q (w 0x10342e14b5181c6 0x2d561bf84b696a7 0x2406483a9096d 0xc425abca2f087a) (w 0xaec4ebc8f713ae 0xc425acc6450d6e 0x13541974b5b8556 0xf2c5664b5d89b2)) (q (w 0x187a566c5810b0e 0x18c41558b5f8bb2 0x1bf435b895f0622 0x28dc1f885090e0a) (w 0x2d8e08b8b3a96c3 0x2d825b2c11708f1 0xbc1024b618aa2 0x10341bf89d496cf))) (q (q (w 0x15024eac4b5096e 0x11e25b3c54316ce 0xaac3104b69869a 0x18941508b6696d7) (w 0x11b2150c54314ea 0x16025b6c41b01e6 0x156c1974b6f8b26 0x2cde1f98b3696e3)) (q (w 0x161c2cd8059044d 0x155c2a04b738b02 0x2dde08d8b3a96eb 0x2a045bcc4571409) (w 0x156c5024b7b8aa2 0x2d1c2584a05864a 0x2df62cb832e968f 0xa825bfc1550969)))) (q (q (q (w 0xbdc3204b818aa2 0xbcc31f4b838b32 0x19543654b858bfa 0xf7c1c7807700fa) (w 0x16fa1c7c33916da 0x2bda365c75705a2 0x152429d4b87881a 0x18825c5c61d1713)) (q (w 0xa0c3034b8d857e 0x2e4617e8640971f 0x15742d64b938b32 0x4e25cbc591172b) (w 0x2e6e1648b99806e 0x16c255dc4131575 0x105c5a54b9d87e2 0x2e323adc75b1697))) (q (q (w 0x29d45b34b8d8be6 0x2e8621b85d6973f 0x96a5d1c2330c7d 0x9cc063829b05be) (w 0x2e9e1e2832e974b 0x174a570c4bd15c1 0x138a5d4c5f304a2 0x17bc542863d05f2)) (q (w 0x2eb62cf863c9757 0x2564197859d1509 0x201c2e74baf8856 0xa8628b82a0900f) (w 0x144c5d8c6850c9d 0x1d9e1bf87669767 0x2d1a5dac3530a81 0xe4c1974bb78722))))) (q (q (q (q (w 0x1b1c18d83429773 0x1240588655148a 0x119c25084a30036 0x8bc11346c788d2) (w 0xd544808478948b 0xc942fd8a0c9203 0x2ef604283ee9777 0xe325dfc453065d)) (q (w 0x23fa1c6c7ef0d92 0x2b4a364c45708a6 0x2b7c1974ad3890a 0x2ede1948bb695bf) (w 0x2b8e4ac8ae3065d 0x2aaa5e0c0490719 0x12da555c19d0282 0x90c2e04bc396ba))) (q (q (w 0x105c3634bc58bc6 0xc941a38afc8d8f 0x2f2602a83ea978f 0x2dba5e5c3a10b0e) (w 0x3540664b6f8726 0x1d063a08506979b 0x67a5e7c32509c5 0x10bc1974bd181f6)) (q (w 0x1b0439c85e897a7 0x2f562068a268e73 0x1ce2575caeb0945 0xfaa5ebc2710896) (w 0x45423a4bd98742 0x17c42e74bdb886a 0x18b25efc42717bb 0x28325ebc63317ae)))) (q (q (q (w 0x4040994be18be2 0x58c25d4be381a2 0xe4c4674be5886e 0x2f9e1c983e6919f) (w 0x16c24e1c3f91385 0xcbc1fe8be98ab6 0x27ee1fe89fa97d7 0xa825f6c43508e9)) (q (w 0xc8c54542a18aa2 0x2fbe21585ce9517 0x2fc632780b70c8d 0x1fd25f9c347154d) (w 0x9d412d47f58782 0x1fd63fa85ae97eb 0x186a501c3bf1405 0xb6c25a48ed91da))) (q (q (w 0x17d4215863f0baa 0x1b8c49986c685b7 0x9222eac5070df6 0x1d6429b46c78d32) (w 0x29fa5fbc3ed0662 0x80c2a24a7f8406 0x2dfe21b8b7e97f3 0x2fee10183570a89)) (q (w 0xd4c23c80c51519 0x2a46548850a97fb 0x2ffe194859d15dd 0x1564600c2c90c49) (w 0x2dd61a48b749807 0xf9a602c3c7065d 0xd2c1f64c078782 0x302e06c81329813)))))) (q (q (q (q (q (w 0x6b2606c41708d1 0x105c2334c0f829a 0x10c41a384709823 0x92434e86c29827) (w 0x18d430e4c1584d2 0x30662fe8620982f 0x74a60dc6a9052d 0x11e260ec02b018a)) (q (w 0xbe43d34c1f86aa 0x308626184c51052 0x12ea611c14d0fc1 0x11ee219847b07ca) (w 0x1e2a612c2bb104d 0x124c5284c278216 0x256c2498c269853 0xfec1d54c27904e))) (q (q (w 0x12bc1f74c2b87de 0x308a616ca0106aa 0x124c4ff4c23829e 0x30c61c28818985f) (w 0xc42619c40107d5 0x18c261ac2b905d6 0x9b6175831104da 0x30de0a281470ca5)) (q (w 0x25c261cc3b70b1d 0x2c3f04c3b8806 0x30f6003881d001a 0x237a61fc2750c7d) (w 0x3242584c4192ba 0x207461e4c43896e 0x8541bd801c987b 0x2143f0401d8156)))) (q (q (q (w 0x145c5674c458112 0x244c5d04acf961e 0x17cc2e84c478fc2 0x27e43f04c4984a2) (w 0x13dc0ce4c4b8182 0xd241974c4d8286 0x314621989fc989f 0x2744629c4010fad)) (q (w 0x274404283ea98ab 0x2241f44c5798aa 0x12ec4884c5986aa 0x25dc488843313fa) (w 0x316c62b898498b7 0x31544e8897718b2 0x316604483ec98af 0x31444c24c5b86aa))) (q (q (w 0xe7c4bb8c5518b6 0x31464e8891118ae 0x296a62ec9590969 0x2fdc31087150556) (w 0x115c3d181bd0fea 0x28d44ed84b516ba 0xe441978a1b12fe 0xd4c4bc89d30a32)) (q (w 0xd1c6288c5d0fba 0x316c4c2843307da 0x274462b839f18aa 0x6f64c1891112ee) (w 0x10cc0de83e508e1 0x31544bb8c5b130a 0x27444888c57073e 0x2de430e41bd8fae))))) (q (q (q (q (w 0x24464fe84b48e2b 0x1d8a4bbc3fd07cd 0xf1c5e541bd837a 0x11c460e847892f3) (w 0x15240f888ee92ff 0x6f2477c5410a8e 0x196c29e41bd89e2 0x260e11c85728cb7)) (q (w 0x75a4c2c3bd0811 0x11445d349d18186 0x96a4e9c4bb096e 0x175c2e789db84f2) (w 0x1cc639883ec93fb 0x175a52dc4310bad 0x2de621885cf04f2 0x10c45bc825b0bad))) (q (q (w 0x45c08987f2974f 0x151c107820498a3 0xd4c23c4c558a82 0x6f4182883098af) (w 0x31861e083ea98bf 0x11d2631c0d10269 0x115409a4c658192 0x13ac62f4c6795ee)) (q (w 0x31a6047899a98bf 0x243a635c3770c49 0xf2c2d34c6d8052 0x161c522858098df) (w 0x214c0148478948b 0x1db2638c4ef09da 0x317c21987eb0106 0x13bc0de84ed10a6)))) (q (q (q (w 0x13bc429847518e2 0x31c60de81ab09da 0x6f2639c3530a8d 0x22c0074c758356) (w 0x31c40de808d011e 0x57423d876e98ef 0x22c2768c5f18ee 0x11ee63a81bd18e2)) (q (w 0x13bc3f28c2d1059 0x317c0d6815f060a 0x14f2616c1bd08f6 0x30b44b14c718662) (w 0x258a616c1bd060a 0x274a63ac1bd060a 0x31de1f783eb06e2 0x1f9263cc39f02be))) (q (q (w 0x45c63c8c7b860a 0x57c44f84ba98f3 0x1fdc63c489f873e 0xcba44fc117113e) (w 0xc144164c79869a 0x6f46168c75113e 0x227e23d84ef18be 0x6b4182811312c5)) (q (w 0x6f423d889f02ba 0xd4c62a415d98be 0x227e1ce858688f7 0x6f24b1c1f71359) (w 0x138a0d1c15d0346 0x30b631f863d0796 0x161263ec50f0b7d 0x6940ae4c7f8b12))))))) (q (q (q (q (q (q (w 0x281c1f74c81837a 0x1cbc2e14a0787d6 0x14a45da888a9907 0xf042d74bb58a4e) (w 0xc6428f89ac990b 0x10944fa8944990f 0x16b4449494588ea 0x281a644c5290a56)) (q (w 0x1fde4a287f70722 0x1fdc1cf8c89140d 0x320460f84750866 0x11e20d1c1a318be) (w 0x25162d887f786e6 0x6f418284ef1059 0x18dc5c741a38346 0x2e3e3fb832e940f))) (q (q (w 0x2fce191891b17e5 0x5740de81a70345 0x54426d84b682bb 0x10f422884b68347) (w 0x2409041a7952a 0x114421e41bd8006 0xd2e1a589e298bf 0x31720aec15d18e9)) (q (w 0xfb24f1c32f0856 0x31d61fe85b106e6 0xc942698ac918b9 0x32062a885429593) (w 0x16aa645c37306c1 0xbdc31e4c8d8ab6 0x9cc29488030b32 0x188450f861d123e)))) (q (q (q (w 0x17bc2e885cf0196 0x160c1e08586991f 0x1db404087629923 0x3256349823e9927) (w 0x11a264bc08111d1 0x13442834c9981f6 0x32762ca85829937 0x208c4b787490fad)) (q (w 0x327c4ab8292993f 0xd5c2a381f11046 0x14bc12083a103ae 0xc1ae8c54993f) (w 0x50c3db4ca1874e 0x6bc64f88810fae 0x151c60e80210266 0x32841d081d706ae))) (q (q (w 0xc1416f82cb0322 0x2f7c50c842b08aa 0x32741558a0d065e 0x8d411985871922) (w 0x200c48f82210b06 0x14a450f862104e6 0x17442e780cb0c3a 0x21c407d8a30993f)) (q (w 0x1dec05280731046 0x1f5c0dc89430556 0x9044038ae5060a 0x17442e780cb123e) (w 0x328e055877a9943 0xdec3fb82cb025a 0xdec1bb8ca106ee 0x160c11a8c9f064a))))) (q (q (q (q (w 0x88464e8c8f1922 0x18841398803123e 0x32c30e8529143e 0x1c0a64fc5d10b9e) (w 0x328644b800b000e 0x20d400580070fc9 0x2c36f4ca5801a 0x1f4400687d1000e)) (q (w 0x18f422b8604994f 0x32ae1e385a49953 0x1862656c5ad0b62 0xd5c01847418e82) (w 0x32c6598835c995f 0x150a659c5170a8d 0x32a45c14cb58a2e 0x14e25c1c2f70b32))) (q (q (w 0x114421d4ca98e1e 0x27a64f48604996f 0x12ac5d1cba30c75 0x16642c14cb98a3a) (w 0x180e4f486029977 0x27a626184c50f79 0x32f63dd84930f05 0x32fe44284930f25)) (q (w 0x16b2660c4c50f51 0x1c340f74cc38b22 0xcc41f041ef8cae 0xcc456286f28e1b) (w 0x134444346f38942 0x21824f4c9e90f5e 0x236c45449ef93de 0x14842ed85df101a)))) (q (q (q (w 0x33162f7863c958b 0x207a373c6e71819 0xe042074cc78a1e 0xf2c2d14cc9870e) (w 0x4722d1c63d0c7e 0x101a665c47514ba 0x101e1e383770b52 0x138a2d4c22f194d)) (q (w 0x115c57c83c512b2 0x333e2ca8584999b 0x1022668c159096d 0x22436f4cd38652) (w 0xdc44c64cd5810a 0x335e2af85430a82 0x2c8a66cc0390265 0x1902591c2650166))) (q (q (w 0x16b2666c63d199a 0x167c5834cdb8aa2 0x337e0ae88f099bb 0x2ad2670c4050ec5) (w 0x59a55ac4f5070a 0xbdc3e24ce380b6 0x167c3e88ce1199a 0x17f4179863c99c3)) (q (w 0x339e1d788f499cb 0x1bec39085090ae2 0x27fc47586f10922 0x25f41638785037e) (w 0x1f1c3df8c490c42 0x1f540ae82630f9e 0x110c54087d30a32 0x5b425e849909c6)))))) (q (q (q (q (q (w 0x256457c87cd0f46 0x17f43e885b10ab6 0x16442c48b850796 0x57452f4ce999ca) (w 0x339452a8ce894bf 0x15742d84ce98bfa 0x103423887ca99d7 0x25f41b884850d96)) (q (w 0xfc43e9832f11e6 0x16b42d885430b3a 0x14543c2815d0382 0x17ec10682c90fb2) (w 0x287c31285d90bde 0x33a4653855d172e 0x1f324bec7c50fa2 0xe142524ce9870a))) (q (q (w 0x33be202832e99db 0x12d2372c95f0dc9 0x141af4cf182b6 0x18fa679c43f15fa) (w 0x29cc2e84cf585f6 0x1f3267bc579193e 0x245224cf98986 0x329c67dc1ff04b6)) (q (w 0x173c2eb85f314b2 0x29d46534cfd8a2e 0x340628b85f319ff 0xe84587851712f1) (w 0x93453b8ca692f3 0xe844bc8acf191e 0x174454080cb0dbe 0x25e61ab85171a02)))) (q (q (q (w 0x2c3c36f839317a5 0x1f444bc822f0446 0x1b7a4bcc34906ae 0x32441d0832f085e) (w 0x145c3e889790b0e 0x150a4bcc34906ae 0x166c67e8ca70ab2 0xcbc6488393161e)) (q (w 0x25e42e785f10be6 0xd241ab85170fa2 0x11fc2438bc092f3 0x24cc23384a10946) (w 0x131c316874b0dc6 0x1f3449781910f46 0x1f3c3e384370192 0x1b7a23fc40d0f96))) (q (q (w 0xa0c23f44879796 0x2fc40385d90c12 0x1f745478487086e 0xf2c1e783c70b2e) (w 0xeb41c98b0f0b12 0x145c2b587d10652 0x64223fc7db07a6 0x1f12243c7a305ce)) (q (w 0x1b7c1d0858714b2 0x24be28b8aa3085e 0x329c2aa8cfb0a85 0x161c567822f14b2) (w 0x1f12499c517161e 0x17d449983a11226 0x2a8c49785cf0bf2 0xd244bc847f065e))))) (q (q (q (q (w 0x145c3e8835306ae 0x11d41ae447f8662 0x25e602e8226925f 0x1f441cb8a1b065d) (w 0x19045474bc18a2e 0x2ce41d383290fce 0x244c17183511782 0x145c3e887c505b2)) (q (w 0xb6602e857d08fe 0xb8e1ae80050875 0x1f9e1ac84350dbd 0x2f06197839705c5) (w 0xd4454e84370dbd 0x2a8c3f38bc10646 0x15f402e82d90bae 0xb6623f85170fa2))) (q (q (w 0x2d2421b83a30dbd 0x2f4e2c887d69693 0xd341a88b49151e 0x160c23f87d1064a) (w 0x33ee28b82d91922 0x24be00280c3125d 0x29f40f18c9d0ad1 0x24bc36f83590eba)) (q (w 0x10ac2e785f90bea 0x2a8c2c1847f0746 0xb646488cfb065e 0x121a497c5170fa2) (w 0x1d2c316862f098e 0x1f742ec845b11d6 0xd742138b130b9e 0x13d4001805100b6)))) (q (q (q (w 0x286449787cd074e 0x32442c48cfb065e 0x145c3e882d90b06 0x24ca16cc47f0f92) (w 0x109c58985cf0bf2 0x121e28b83291546 0x121c19785930fad 0x11fc3e8800306ba)) (q (w 0x2a3a263c2d9161e 0xd643f3848716fa 0xb6458785170fa2 0xb8c2cb8a8e890f) (w 0x1f12171c517065e 0x2c3c117875d04a2 0x145c55183290b0e 0x121c1ae82e317a6))) (q (q (w 0x2c3c23f87d1098e 0x17d43ae42e385b2 0xca421585cf0bf2 0xcbc59487d6898f) (w 0x11fc3e8835d098e 0xb642c38b0f045e 0x121a263c2e30a2e 0xb8c26389f700b2)) (q (w 0xb8e28b82d90b0e 0x1a4c11f80a51925 0x161c10c89cd009e 0x250c1ba837105b2) (w 0x2cc40f8834d08fe 0x12e2243c51705c6 0x175c54780c70c6a 0x255225cc4370b9e))))))))) (q (q (q (q (q (q (q (q (w 0x2fc09b87850912 0x9642eb840d183a 0x8340ff87c3148a 0x2c3c11785f7194e) (w 0x8362ec85170b0e 0x25543e183031489 0x2fc09b87850912 0x2a3c48c840d183a)) (q (w 0x12e440385d9041a 0x1f2c4a184870dbe 0xd341a883751662 0xb6458782e3064a) (w 0x11fc28b87d10fb6 0x161c1178cfe841b 0xc8c1a88b49161e 0x17cc2f8847f0a2e))) (q (q (w 0x15642d442d9841a 0x2f0453e8c91161e 0x1f443f382d9065e 0x17cc2f8847f0a2e) (w 0xbc67e42d9841a 0x8bc65385590a86 0xb8e1068517161e 0x2d9c01782570dbd)) (q (w 0x2a7c3eb43518a86 0x324417183bd0782 0x17cc2f887d1065e 0xd42171c517041a) (w 0x155c67f851703c6 0x17cc16c85d705c6 0x327a16cc20d0a2e 0x145c171c5d1049a)))) (q (q (q (w 0x32c539825a86a3 0x121e28b85cf0ba2 0xd442438255193d 0x83428b82d90ba2) (w 0x160c67b858684ab 0x145c10682550446 0x2cc414e862485b3 0xb642f8832f0aae)) (q (w 0x29dc65382231922 0x83412a87d1049a 0x155c5cf429d8a2e 0x96c52c8c91065e) (w 0x145c3e885f10be6 0x83412a80090006 0x145c14e8c9f053a 0xd345a4429d841a))) (q (q (w 0x1f442c38c91065e 0x175c12a800308fe 0xb6628b829d1546 0x17cc16c822319fd) (w 0x83412a829d0ba2 0x154c197420d8a2e 0xc8c56742558b26 0xa762fb82550ad2)) (q (w 0x9342e88aa30be6 0x88c5878c55194e 0x83c3e8800300ba 0x83446c85170a8e) (w 0xd46624822685b3 0x11fe2e88251044d 0xd4423f85f90539 0x1f44117857d194e))))) (q (q (q (q (w 0x236428b8547041e 0x89a14ec2d9041a 0x2cc32844878606 0x131e14b82930973) (w 0xacc30b87450d52 0x15242da87cf0f7e 0x176413181f111b2 0x11fc24387c30fb6)) (q (w 0x151c16c81e906a2 0x1f5a1a8c517041a 0xd4422986090aa2 0x1b7a23fc20d11b2) (w 0x16a606584878f82 0xb642d4847f0ba1 0xd4465386270442 0x236428b8547041e))) (q (q (w 0x95c62a447f841a 0x121e2a38487000a 0x1f743eb8ce10b5d 0x88424385d708fe) (w 0xb6414e8351194e 0x236428b8547041e 0x3bc477429d841a 0x4dc3c28483056a)) (q (w 0x151c62a802b0042 0x173c21387cb0f86 0x17e4126827304ee 0x9543ed8ca71546) (w 0x1f443eb8551193a 0x83446c8547041e 0x83628b829d0b06 0xfaa12ac2a708f1)))) (q (q (q (w 0xbf43214277873a 0x23ec378429d95f2 0x12243c542d98a1e 0x12143cf4351904e) (w 0x124c3c8447f8906 0x16a62498784890f 0x11fe23f848710e9 0x214a321c3851161)) (q (w 0x29aa349c78f090a 0x1e723a2c47106e6 0x4443e5475d890a 0x30c15289da8f83) (w 0x2a8c21384750b9e 0x23be10687d88fcf 0x187247dc55d1959 0x1f1248cc52d0a52))) (q (q (w 0x1d8a497c303060e 0x35c09d49338372 0x255604088149287 0x276e36180750ca9) (w 0x250a52cc601065d 0x41c3f04a77858e 0x115c5034acf8202 0x121e2418486940f)) (q (w 0x2b3a5a4c08b19a9 0x17d454d4acf8212 0x200e00688029537 0x32625cfc3fd1919) (w 0x13cc6064bc189f6 0x28f627a8a3c97a7 0x2ac2576c4f715d9 0x13d45a54ab189ea)))))) (q (q (q (q (q (w 0xc9e1938a049697 0x2f42502c4fb16d9 0x13c44714b6d89f6 0x30360e88c8697a3) (w 0x2a3a5c1c1e91705 0xc5c4f54a8f930e 0x2eee1968bba93d7 0xe3239cc5250e71)) (q (w 0x13d43ad438d862a 0x2b261968ac88eb7 0x23ea14ec1eb0539 0x13e419d48fb83c6) (w 0x2a861918aa08677 0x258a16dc4d305b5 0x148446d49638396 0x17762ee8ac491b7))) (q (q (w 0xe3a3d2c4fd0f49 0x13ac2ea438f89fa 0x2a6626e8a988bab 0x3042276c4ed15a5) (w 0x13d451244f389e6 0x16c25683aa944b 0x2b1641a8ca4895b 0x2b4e55186090ba1)) (q (w 0x12d2578c02515e1 0x145c53d4c11897a 0x143c29c4a7b91b2 0x32661ce8c76990f) (w 0x14ea652c3230b49 0x14ac54e4cd58672 0x14a429585ac99c3 0x219419c88a899ef)))) (q (q (q (w 0x33f61af847899f7 0x15a2652cca50acd 0x29ba67fc5431662 0x1602537c9e312b2) (w 0x169a4bcc58312f2 0x18fa680c5831922 0x343954d0385fe 0x226e44d80070016)) (q (w 0x1922658ccb10a8d 0x21da682c0030742 0x11d2683c8730bb6 0x3040b44d0988a6) (w 0x342e1bd803e82d3 0x1e12038c3cf00e1 0x105c2df47c18f82 0x167c3018bac9a1b))) (q (q (w 0x2c00681d89a1f 0x74a688c527000e 0x114c3034d13801a 0x1aae34186aa8c0f) (w 0x205a68ac5db104d 0x10c42e7435186a2 0x34662188a5c9a2f 0x346e0a0813f0ca9)) (q (w 0x12da074c0e90ca9 0xdc6534d1d82b6 0xe8c54a4d1f8152 0x18603081729a43) (w 0x32b20b9c6030c79 0x10346084603994a 0x1d363a689c49823 0x248e28389231389))))) (q (q (q (q (w 0x1f52652c3390f91 0x1882106c7d9041a 0x1c39e4d238596 0x1cf6447800d0016) (w 0x3496006800703a9 0x3400580070fd5 0x7d440a47eb90b2 0x15445b34d2790b6)) (q (w 0x34ae2f7861e9a53 0x34b607d80eb0f21 0x11d2504c1f51411 0x30bc3c64d2f81c6) (w 0x30bc3ce4d3182ba 0x1c0074c2f82ba 0x1ea2699c00b001a 0x3b44174d358286))) (q (q (w 0x205a69bc78d0f8a 0x34b6696878b01da 0x34e60fa80eb0f2d 0x2c00680070df1) (w 0x34650488b9116 0x34ee1bf85749943 0x34f641381f5114d 0x22fa69fc4010b61)) (q (w 0xdc445f4d4186e6 0x75c1cf87449a87 0x22fc2e9853f0186 0xcbc22b8a191a32) (w 0x5c450a89f71a82 0x2a926a2c431096a 0x2041f04aa589fa 0x3ec14b4d478672)))) (q (q (q (w 0x352e4e884749a93 0x245c29c85d91425 0x234c32c87110c2e 0x35361288b169427) (w 0xc4265dc2211975 0x7526a7c2b1036a 0x4726a8c105021e 0x2400182c7057e)) (q (w 0x62403684e09aa7 0xdbc2a64d55831a 0x3566004825a9aaf 0x356e16382c90fd5) (w 0x2bea6aec4c90d81 0xbac32b4d5f8576 0x133426486c29ac3 0x292e2478a4a9ac7))) (q (q (w 0x7ba6aec4cd1ab9 0x18520f7c5db0bce 0xabc32b4d6586da 0x359e2588866855f) (w 0x27aa6b4c153124d 0x18c0c44d6b8172 0x2b660ad8ad89adb 0x27826b7c07307d9)) (q (w 0x2244cd4d71886e 0x35ce0ab81d89337 0x310a6bac7210ae5 0xe745314d77873a) (w 0x2141cf83ea9af3 0x35f622284209af7 0x1a526bfc5510c3d 0x16326c0c2ab0c42))))))) (q (q (q (q (q (q (w 0xb1c310458d8d02 0x13c40dc89808d03 0x164c1c985849b07 0x361e035867a9b0b) (w 0x359e25e84c31acd 0x36262c983970b09 0x17a26c5c5d91501 0x2a8c21d45e98e76)) (q (w 0x3dc3234d8d8bae 0x36464f584a29b1f 0x2be26c9c5551985 0x36562cf8641160e) (w 0x287a6cbcb0712b1 0x11242f64d998bde 0x2d4e2ec8b528bdb 0x2e226cdc5ef0c7d))) (q (q (w 0xda42a74d9d8662 0xa626cfc5390a7a 0x363a6d0c23f0332 0x123c2824d8f81e2) (w 0x369613486309b47 0x270a4a0c0e31281 0x17b42e24da78bf6 0x1cec28885ed8b82)) (q (w 0x36a632786570d0a 0xa4a6d5c517191d 0x177c2e04dad8616 0x36be38581db0a22) (w 0x194a6d8c4af0b0d 0x96a6d9c07b00ea 0x17d431f4db58196 0x36e62c885ae9b6f)))) (q (q (q (w 0x32c26ddcd2d0f95 0x16463b4dbd8a2e 0x76a6dfc587139a 0x1bb424b4dc19aba) (w 0x10043b744978642 0x2fbe2f88bee8ddb 0x17c42158a730ba5 0x16845b84a73865e)) (q (w 0x33ba5b8c5af0b62 0x370e5b88cef8806 0x18f26e2c06b014d 0x249a6e3c27f04f6) (w 0x93458b4dc98206 0x373620289e49b97 0x17aa6e7c4bd0c7d 0x374630b861b0896))) (q (q (w 0x16c2394c7290b1d 0x63a6e9c553080a 0xaac55f4dd5838e 0x375e2a88cc2957f) (w 0x367a6ecc2ab0c49 0x377632b8ddb8e3a 0x92a6efc2b30f4d 0x130c44249ab9356)) (q (w 0xbd461e4de1917a 0x1241c64de385e2 0x379e2aa8d3e9bcb 0x37a6326866b0295) (w 0x76c36083b70c65 0x15744114deb855a 0xc5c2364ded987a 0x2dc4d54def8626))))) (q (q (q (q (w 0xedc31649ab839e 0xbbe35582ee9be3 0x1612355c04f0321 0xbb43d5459b8b36) (w 0x37d619c89c69be7 0x327a6fbc57919b5 0x336a6fcc5cb0b9a 0xfd451c4dfb8466)) (q (w 0x166a199c3330902 0xdec01e459b8442 0x28e603d8c36807b 0x33aa55ec4c31579) (w 0x1b41974dfd8802 0x25564aa87c29bff 0x30964df8c250f15 0x1e12700c7f11bd1))) (q (q (w 0x380e22f8d2d01de 0x3492702c081033d 0x17f43404d258016 0x201e2f788069c0f) (w 0x2df65be8bb90b01 0x11141d7807b13b5 0x128c2528c4d083a 0x27fc3a9836b0cfa)) (q (w 0x13143aa88f10c8a 0x127423449db8286 0x238c4ff88e70dd2 0x328644b8ca09773) (w 0x38263bf82b30ed1 0xacc4c04e0b8622 0x383e2a48b9c9c1b 0x1dc2708c3851481)))) (q (q (q (w 0x2f2709c7810986 0x33e43ee40bd88b6 0x1edc17688b699f3 0x385e023821c9c2b) (w 0x133e26784cb0d85 0xc5c4238a251095 0x386617486569097 0x38363e18e0d0fb5)) (q (w 0x20b270dc67d1899 0xd9458f4e1d992e 0x149429086149c3f 0x388e2a886249c43) (w 0x389643380fb1031 0x2b5a713c65d1899 0x352256bc62d076e 0xebc25249499292))) (q (q (w 0x13043aa88f10ea6 0x2241018cae9c53 0x35a2657c033021a 0x1ac0c74d6982ae) (w 0x385670a83109c57 0x20a2716cd611ac5 0xbf47154e2f94a2 0x135406c818a9c57)) (q (w 0x38ce06b81309c63 0x38d606b82fb0319 0x379271bc0b71b65 0x99c48b4de5875e) (w 0xb045cc4e3985de 0x2e6633280fe8583 0x34fa71dc0d70269 0x98c0ed4e3d8abe)))))) (q (q (q (q (q (w 0x1a4634882989c7f 0x8da720c0630145 0x390e03582210b2a 0x526326866b0291) (w 0x14f2326c1bf0ec1 0x40c36f466b8a1a 0x368e1fa8da29c8b 0x2aee2528abb0945)) (q (w 0x391e16385f30c41 0x186a66ac1f519a9 0x19ea724c2b30906 0x377c3dd4e4b85e2) (w 0x205415988629bbf 0x30f4159889a9c9b 0xb242ac861e9c9f 0xbf417d8ac48c3f))) (q (q (w 0x12041fa88f29ca3 0x1c00687069ca7 0x6fc3d54e558016 0x1fc442388f49caf) (w 0x213447a4e5990f2 0x62a72dc8011122 0x247a118c3010462 0x39762e785d10196)) (q (w 0x1aea72fc2f71005 0x152c5884e618822 0x39961628e229cc7 0x129a733c4c51479) (w 0x321a734c1470716 0x386c37b4e6b83ea 0x313270dce670366 0x1d82496c4c5125a)))) (q (q (q (w 0x81467f47618366 0x39b64018d8c9ccf 0x1f123b0c7610ec5 0x1082737c82d0102) (w 0x7043c24e718db6 0x3b45dc4e738372 0x344473640ed890a 0x1c3f94bb9801a)) (q (w 0x3952736c00d0016 0xce445148939126 0x1e3c24988629cab 0x39b643d8e6c9ceb) (w 0x306273bc493107d 0x39dc3c64e79857e 0x39ee26887ba9cef 0x39f63d584d110c9))) (q (q (w 0x1d7a73dce7b1179 0x33b273fc763036e 0x37a227c19d089e 0x3a060c4818f08b2) (w 0x259a741c39d1489 0x16444bc4e859006 0x3a261df805e9d0f 0x762745c3c509c1)) (q (w 0x12ca746c1150236 0xe845de4e8f82b2 0x8fc023819c977b 0x238c322865d0cbe) (w 0x27bc47b4e9180ea 0x8942c349ef992e 0x2c0038d129d27 0x3a56737819e9a27))))) (q (q (q (q (w 0x1812660ccc11061 0xf0455346059a12 0x34261a9893b0b5e 0x3a5e3d481431061) (w 0x275274cc02f0411 0x7542c349d58a1e 0x1e6c24288709d37 0x1e34242882e9d3b)) (q (w 0x3a86698883e9d3f 0x2840538379007d 0xde61df84ac807f 0x1c2256c2151a15) (w 0x14a46a24071846a 0x35161448e029a17 0x39a2701c2f91ca1 0x13e46a344f789ee))) (q (q (w 0x292e2778a4a89f3 0x343a4c7ccf7131d 0x7440f74d0f83d2 0x1636291858c83df) (w 0x1ca26a3c8471c01 0x33dc4c447298a46 0x13c62788b3e9313 0x370a59fc1eb16e1)) (q (w 0x13f464b4b7183d6 0x1b9e27586e689fb 0x1cb2496c4eb1259 0x7ac6ca472d89ea) (w 0x13ee27d8aaa992f 0x368a4edc4eb13b5 0xbd472144ef89de 0x33b627a8cec9557)))) (q (q (q (w 0x2af20f7c52503dd 0x6cc49644eb89d6 0x2af617e8c96925b 0x276a27ac4f51575) (w 0xc9466941b38366 0x213c279884493b7 0x8bc6924abb8626 0x18fc5ff8a58845f)) (q (w 0x2b0a64bc1ed12b2 0x1f4a561c7530e5e 0x95c6714ca5994a 0x334e2eb84b50962) (w 0x20ba6cacdef1089 0x43634da38906 0x180e301898e8d8f 0x370e4208a4f0f51))) (q (q (w 0x12c26f7c48310ed 0x2cac1974e018862 0x334c50c8a8e9657 0x1a41e84cd38862) (w 0x19ec241889a80d3 0x22d424188709c87 0x39a66d1883e9ca3 0x3402751c4c51109)) (q (w 0x4544b24d0183aa 0x2a40bf80a49d4b 0x3a9e1838e7282ff 0x174a754c1c10f19) (w 0x18c6ea4eab88ae 0x3abe6e089fe9d5b 0x20ea758c2ab0551 0x176c41e4eb38606)))))))) (q (q (q (q (q (q (q (w 0x35b60e38d6c9d6b 0x1ecc43e81b31149 0x1fe442488890fa6 0x37260888dc89d6f) (w 0x29c2084c1091c89 0x12ec25b840d097a 0x39160428bd894e3 0x4c606881c70261)) (q (w 0x38ac0c682fb0019 0x34401b803915f2 0x120c23a882e9d73 0x3046e487889d77) (w 0x3afe234882e9d7b 0x1f02760c1111ced 0x174a3e0c0e311ce 0x71c0c44ec3884e))) (q (q (w 0x6fc0dc87a29d8b 0x3b260dc87c89d8f 0x1f4a765c4db0969 0x6e436f4ecd8372) (w 0x3b4601c80a29d9f 0xb9c5ad4ed3838e 0x2e8612b8ba096b7 0x38c47186f515d5)) (q (w 0xc9467e4aeb91ce 0x13043614cfd887e 0x73c0e885c49dab 0xcdc36186551daf) (w 0x2f4c27980f901e6 0x16242ba4ed9882e 0x2f2602e8bc89db7 0x130445d88510bb9)))) (q (q (q (w 0x27fc52888ed11ee 0x18542a58eae8bbb 0x1d5c46985db186a 0x1f2276ec8eb0d5e) (w 0x20dc5a5cb4b1db2 0x20f42798331154e 0xfc4420830717fe 0x388425e84bf0982)) (q (w 0x29444ff88f31576 0x1ba4020882f0906 0x1d5c16888d311c6 0x210276cceb30606) (w 0x28ec3c64edf94a2 0xfc43ab88d30222 0x183c4c04ee191e6 0x1b2c31f853705ce))) (q (q (w 0x103421f84530662 0x20e4287847508f2 0x3b843ab87110012 0x3acc76f89ff097a) (w 0x23c2771c837107a 0x3b961f884011c26 0x5140ce47fb8ff6 0x14ec28f823d12c6)) (q (w 0xae430988c30a6e 0x197402087c50622 0x1abc3ab871111c6 0x20dc23c833111d6) (w 0xd7c3fd863f05ce 0x114418383250652 0x3aec23c843f08a6 0x2476c8ee31d82))))) (q (q (q (q (w 0x3a1a309c3031d66 0x22ec3dc88c39726 0x33ec4618eb69727 0x2f2c5c984f31696) (w 0xfc455d8e21060e 0x12f425f84c50982 0x23cc37488d305a2 0x238c3ab8a5113fe)) (q (w 0x20bc241851b0082 0x2aee67e84749187 0x23cc1f88bcb1dc2 0x2f2a5a5c51b0012) (w 0x114c22889d91dca 0x3b0475d8abb087e 0x146c0048eb31696 0x3acc18186131186))) (q (q (w 0x103c19d83f68c27 0x126c19086d50fc6 0x3654235846906ca 0x39bc1f0440f905e) (w 0x398c3f7449b870a 0x3e407986470e6a 0x388441587e3125e 0x1d5c4698a510dab)) (q (w 0x120c4ff84c1097e 0x1304207c40f106e 0x27fc4798e21097e 0x120c36886e911a6) (w 0x10441788e30eae 0xe0c47a47358b6a 0x23ac3578c35144e 0x2d2e4b8832e9187)))) (q (q (q (w 0x39bc23c83850e19 0x21045a58bf3105a 0xfc4386c8351072 0x3acc52888f31dc2) (w 0x20b25c9c8e30da2 0x21045a58bf30936 0x1f8c41c891d1186 0x1b4441a88331056)) (q (w 0x103424dc33111c6 0x3b0467ecebb08f2 0x1f9c5c9848b091e 0x184c39a8519060e) (w 0x36e239aceb30606 0x2944479884107e2 0x289c67388f08fcf 0x23ac35784c3186a))) (q (q (w 0x2102673c48f0916 0x109c48e8ce71b72 0x3b0475d8479081a 0x20ac3f187e71cd2) (w 0x1cd475988351066 0x2482309c3030c26 0x12f41f889d90dde 0x1d5c4ff88f311a6)) (q (w 0x1b2c1b28c148ddf 0x1ba420b84f30b8a 0x1cd63ab82d111c6 0x1e3408a8a350e19) (w 0xfc439a8a3b105e 0x142c52884bf0982 0x1cfc37d82890a0e 0x20cc47186d111d6)))))) (q (q (q (q (q (w 0x20e428780ad1056 0x28d467e470d906e 0x123c7348e771d82 0x20f4183870d0916) (w 0xc0c3098eb30fca 0x11a427b86d48e1b 0x103421a882f125e 0x1f9441c82570bae)) (q (w 0x13042da8519106e 0x184c2838a51097e 0x23ac39f86fb0e1a 0xc0c47186f50dd2) (w 0x20bc5ed87e489ef 0xc0c30984f70906 0xae447a44f78e1a 0x214427985dd06ca))) (q (q (w 0x130445d889d101a 0x23cc52886e9097e 0x1b5624188e313fe 0x3a1c4e7822d1a1d) (w 0xdfc51388408e1b 0x3b0475d840d148a 0x146c38686d5105e 0x184c28d870d1dbe)) (q (w 0x1b5675984f70606 0x120c37784831dbd 0x75c4e78ad28e6b 0x1f9e0ec81d503c2) (w 0xc0c7598735105d 0x1b543f38bdb09ee 0x13de3098eb309ee 0x184e5538c8507cd)))) (q (q (q (w 0x13de18184f71061 0x387a36ac3f10b5d 0x30d40ed8eaf0d7e 0x120c47989ff0992) (w 0x238c37488eb0d5e 0x23ac35789d68e6b 0x273c1168e86925f 0x1ab476e870293af)) (q (w 0x305636c86f90392 0x1fd2642c6391b2d 0x23cc1f8843d064a 0x27bc31587dc8feb) (w 0x27fc15d8d5f11ee 0x4443c688eb0d5e 0x14a45c749ef81c6 0x109418389ef0b62))) (q (q (w 0x241cc839f0fea 0x23cc1f88eb309ee 0x73c76e47f58606 0x2e3e42089ef937a) (w 0x1fe44548c351b81 0x22ec402873499fb 0xc4c1b28cfd171e 0x23cc4ff882f08ce)) (q (w 0xb4447186e90d5e 0x23ac39f8e210eae 0x305660a8936971f 0x10343fa8b8f0866) (w 0x27fc25e84b5096e 0x1fd627b83030932 0x33f419c89ef10c1 0x119c67d831306ca))))) (q (q (q (q (w 0x12d425b840d073a 0x1ba416884bd1c42 0x27fc47986af0e7e 0x20bc47588e30eae) (w 0x10cc1d18c1493df 0x27bc52684b5096e 0x1fd627b83030fea 0x20dc41e8c7d1071)) (q (w 0x27be3ab82d11d6a 0x1034526cec11d75 0x120c417884113de 0x4441d18788971f) (w 0x3a942498ebb0976 0x18b263ec483105e 0x1e026afc74b1d6a 0xfc46af87a11da6))) (q (q (w 0x12f4274832f11e2 0x2734027852b0b12 0x29142c38581096e 0xe8c4758b290926) (w 0x2e3c63e84250fca 0x1fd4241882f1d4a 0x3acc27b83030a36 0x1e744ea87988feb)) (q (w 0x44475f49d58f2e 0x26341044b8f81c6 0x98413c8c3e98fb 0x2e3c63e82a90196) (w 0x103415582bb13aa 0x12f41f884b5125e 0x1ba427b89ff11e6 0x1c4c3ab82d111c6)))) (q (q (q (w 0x1fd428d870d0eaa 0x20ba5c7c3031d66 0x11e2526c483149a 0xcbc08887f71312) (w 0x26265ff894f13aa 0x33dc2d887f712b1 0x12f44788ec107e2 0x20bc52684251312)) (q (w 0x1c4c5c784830926 0x1c343ab875505a2 0x1fd4181851b1d66 0xce467e47f589ee) (w 0x1cd24c4c313105e 0x27561898cfb0fd2 0xe7c49b81c90e69 0xc4c1b2898913aa))) (q (q (w 0x1cfc3748e2108ce 0x238c4ff88f30d5e 0x20bc241849911d6 0x103421b84310606) (w 0x1fd42da84b5096e 0x3b0423a41c989ee 0x27fc241882f0862 0x13dc3fa830313ab)) (q (w 0x16c20e4c1c9097a 0x167c0058b8f8abe 0x31f4154851d0c76 0x253c537892f0556) (w 0x1ba4417846901c6 0x1034181843111c6 0x29be28c8dcb096a 0x74c0eb8eb1125d))))))) (q (q (q (q (q (q (w 0x1bbc1f880e314de 0x120c37488f308d2 0x10dc218882f11c6 0x72418184b5081a) (w 0x72675984f70fea 0xc0c0e484bd13a9 0xdf20e4c4f70fea 0xf9a01dc55f0076)) (q (w 0x3b7444346ef9386 0x3884423887d1106 0x1fd6475873f1dbe 0xc9419487fb1575) (w 0x20bc064843f1d82 0x1f8c3fa8483149a 0x1fd60e48eb30606 0x24dc17684d10e99))) (q (q (w 0x58c0b287090e06 0x5646e147fb82b6 0x30540aa8dc293ab 0x30563fd89d514df) (w 0x3aec20689ef1081 0x120c249813d0f82 0x20bc75287e502be 0x1fd43fd8c150906)) (q (w 0x27240e447f58392 0xaa23fdc7f50a36 0x17744f7c2ab18fa 0x30406388f307e2) (w 0xc0c3fd87e51d66 0x177618188310392 0x3aec064830702d5 0x177424184931d7a)))) (q (q (q (w 0x5ae18181c90ff6 0x177628d89c914dd 0x3a9475d81d51b61 0x120c249882f1d7a) (w 0xc0c0b589c90bba 0x5ae28d81c90fea 0x167c17f86c11c7d 0x18ec31f831306ca)) (q (w 0x103438f844308ce 0x16c0ac84b1168e 0x12f43f1882f0fca 0x23cc1da88e30dd2) (w 0x23ac39f8e2113fe 0x5ac27b8eb30392 0x27bc49742ff8606 0x12f41f880c1018e))) (q (q (w 0x72417f89ff11e6 0x192217fc16b1d66 0x3ac22eec05b00a6 0x74c4978a3b0f82) (w 0x4f44fc830703ae 0x1fd6475873f08be 0x4f44a28b590f81 0x28bc212832f08be)) (q (w 0x253c5ff83070fea 0x23cc25e83f11d4a 0x13dc17f81c913fe 0xcba17fceb302d6) (w 0x2ffc4a7891d128a 0x11d423c84ab084a 0x124c41783070f82 0x72409e82ff0906))))) (q (q (q (q (w 0x5ac27b83031d66 0x146c0b583030e1a 0x104207416b9d66 0x4f471485b50fca) (w 0x23cc378892b12a2 0x388441889ff097e 0x20bc241875711a6 0x31c06485d685ff)) (q (w 0x72428c82ff081f 0x2e4a17fc30302d6 0x20c476f8b13060e 0x146417f816b0606) (w 0x11e4183849a8f83 0x2934760840d084e 0x5ac41882ff1d66 0x1f04247848b0606))) (q (q (w 0x1b64356873485ff 0x12644ea87e3126e 0x32e4681449b8906 0x12f4258451d8a3a) (w 0xaac28e82a88d5b 0x103423480e3125e 0x1f9402d81590962 0x25441f884bd18fa)) (q (w 0x120c3ab88f313fe 0x20bc24d85191b96 0x5ac2da82ff0606 0x16ca24dceb30392) (w 0x256431a8d411a86 0x16c0ac84b119a6 0xc1c1dd898703ae 0x126c2188a5b1a2e)))) (q (q (q (w 0x146417f840f1d66 0x27ba17fc1c902d6 0xeee47988f707e2 0x12c472989891699) (w 0x1adc25e8e7d1c42 0x19144ff88d312a2 0x341441784830eae 0x115c15285d28937)) (q (w 0x10c425884e908ea 0x16142c885930936 0x16c029805902b2 0x3acc0e483030fce) (w 0xa9627b816b05fe 0x174c75d85d90775 0x31c06080c902c6 0x5ac0e48eb3054a))) (q (q (w 0x7043af40c789ee 0x1f5467687c882d7 0xa963e68cf90393 0x16ba17fc1b90f89) (w 0xc0c17f43bb8802 0x3912063c0c7060e 0x6fc384449b8802 0x5640aa8ece89ef)) (q (w 0x1b6650c84e08a3b 0x3982384c1b90fa1 0xc0c41f441b8836 0x10046bd4735818e) (w 0x29141ab851a8f83 0x1f46001839d1396 0x3b0a3fac11b183d 0x15c1f647fb8bea)))))) (q (q (q (q (q (w 0x26262138474929f 0x275612b84350bad 0x69e0048165034d 0x29aa4f7c3990961) (w 0x11540994a4d884a 0x14a429585aa94df 0xe7c4fc84b68b57 0x2d360468bd8968f)) (q (w 0x2ff44bf81d918e5 0x2d661f6805706a6 0x28ba5c9c43313c1 0x210c47a49ef93de) (w 0x305620689bc97b3 0x2cec1ac802b0a8d 0x69e1cf81a6987f 0x81263ecd451b75))) (q (q (w 0x15141be898d0042 0xcc4504498d8aa6 0x334e0fa89169973 0x28ba67dc243122d) (w 0x6b267ec3290856 0x334c4514d03811a 0x44c5f64cd39046 0x7640ef8d009a83)) (q (w 0x31e663c88be9a03 0x17425b2c35516c9 0x282e3108a1f1416 0x7b40f382cb1321) (w 0x357e2d58bea83cf 0x29aa47dc8fb1a51 0xeac1f74d7b884e 0x36c6182883a9b2f)))) (q (q (q (w 0x3826ddc3571395 0x386099813904fa 0x23aa6e0c3c70b01 0xefc1d24dc382ba) (w 0x38360ae8e0c9b97 0x387e014802508f1 0x1f343e48a250fa9 0x38fe2068a249c43)) (q (w 0x1f52722c1b90f99 0x5144f54e538372 0x23960ae88e49cc3 0x1e0a731c1b10f5d) (w 0x5744ff4e7d836a 0x149e2938ce09d0f 0x3386191832509c1 0x1384757c3c51015))) (q (q (w 0x3ad671f8a6a9d63 0x3ade28c8a191d61 0x27fc6c1895f169d 0x32525a7c15d0eaa) (w 0x1b6264ac15d03ea 0x1b6659c85170796 0x16bc2ae8595194d 0x2ab47454ebd8b62)) (q (w 0x15741614e8b946e 0x10344c38b2a9d7f 0x1ffe06187fe9657 0x173a506c9191419) (w 0x11c4760c61d0a7e 0x2a2670f8a889d87 0x161273ec1b11cf9 0x2c945124ed3844e))))) (q (q (q (q (w 0x151412a898c964b 0x243a12ac553069a 0x6fc3d7490f869e 0x9542d58af89db3) (w 0x27f406185d69dbb 0x4140994edf88ea 0x18c3f94ee181a2 0x3b962c88b069dc7)) (q (w 0x145c1e58b1309c5 0xc8c5e74b399672 0x3b9e0dc87d6979f 0x2cc423c802b18a9) (w 0xcba774c517069a 0x16442938b43167a 0x261c71f888e8a4f 0x5744c0488f90b2))) (q (q (w 0x1e140dd87a29303 0x37cc43249879cfa 0x37ce2288a6a9687 0x1ef44588a3d0fb9) (w 0xac43c94e3f90ca 0x1eac57687c89cfb 0x1ed457687d49dd7 0x5742508eeb070a)) (q (w 0x1ddc0fa876895db 0x241e4838a0c9dd7 0x13f2755c4511d55 0x5146764eed81d6) (w 0x123c37a83f313d6 0x2f444788a250916 0x35aa777c15d14a2 0x1f3c71082a50916)))) (q (q (q (w 0x2e1c51242a58fb6 0x20b441c8ea1170f 0x113e0ae844e9ad7 0x20fc6b58eef0f89) (w 0x20cc2da84bd08be 0x3a2c420882d1072 0x193c0a28e709ad7 0x123c1758aeb1186)) (q (w 0x39344ff8d830916 0x1fa4431885d0f92 0x16d422f88571086 0x1d4c15248c382ba) (w 0xfcc1fa89ff0eaa 0x2a1a152c15d19be 0xe1451283e1081a 0x122c4f54a8782ba))) (q (q (w 0x22344578ce71ce3 0x6740a28a870ffa 0xfcc495865d01c6 0x238c27e884b06d6) (w 0x117c4ff88f10de2 0x3bbe0ae80810b6a 0x11d423c840d0de5 0x3bbc15246f382ba)) (q (w 0xc142da845f1186 0x27aa777c4bd1ad6 0x111405a848f07e6 0x28944ff88f109fa) (w 0x219445887dd117a 0x12f422f8eef113a 0x5746b583050b6a 0x35ae7458d6b0606)))))))))) (q (q (q (q (q (q (w 0x257c357826d1cb1 0x23ac245848f07e6 0x22144ff88f10eaa 0x21544438e8b02ba) (w 0x1f126b5c4bd1ad6 0x20e40dc8ea9170e 0x3b225c3c4bd105a 0x5c0a44eef860a)) (q (w 0xcc414b804107c2 0x11c407181051d9e 0x1f1c739847514ba 0x33b405c815d0f7e) (w 0x1d4c32c892b081a 0x1d543ab86f1144a 0x1f6c3e183850566 0x3bc60ae81b90faa))) (q (q (w 0x3bbc0b684bd060a 0xc0c2728d6b170e 0x39125c3cd6b170e 0x3a2c5c38831060a) (w 0x289441c4b879ad6 0x3a2e0dc8e209ad7 0x3ada461c8c310c9 0x3dc6f44b87970e)) (q (w 0x3a4427e819d01e2 0xc143e68e450102 0x5b40fa88e30cba 0x57441887f1108e) (w 0x3ade0a981d89d23 0xa92461cec91185 0x3bbe2da845f09fa 0x2044958a871155)))) (q (q (q (w 0x3bbc15286f101c6 0x117c18288c31de2 0x20ec0b685b5097a 0xc0c0ae84e5170e) (w 0x244a152cb871076 0xb92461c5d714ba 0x240a98eef8456 0x3bc66888c031996)) (q (w 0x4ac0828d730311 0x3bc40f182cb025a 0x115c2e484e1079a 0x14fc1828ec30c4a) (w 0x11d452e84710606 0x2e1c272883b1752 0x55c75b4d73854a 0xf841c288aa9d6f))) (q (q (w 0x354c23c4ef182ba 0x287c310853f1a22 0xb94182821f0c3a 0x1d8a75bceb703b2) (w 0x24cc649867d033a 0x5d425180a30dee 0x1bde0ae84bd027a 0x287c31081e90595)) (q (w 0x7c37b82e50456 0x2d8c59d8e1f021e 0xf3475b83030006 0x17342e384e1078a) (w 0x35cc206843508a2 0x2e1c27282a51076 0x13841e28ca28457 0x287c31284570422))))) (q (q (q (q (w 0x34440c081870ab2 0x20ec11582f505e2 0x6061528b8709ca 0x61e0ab81530e0d) (w 0x244c21a81d505c9 0x1b3c778422b9186 0x2c10f805f00e6 0x29d419881870456)) (q (w 0x217c62483cd18aa 0x30fc0ae832b1076 0x224a0c3c83b0606 0x61c17a8c4914ea) (w 0x3ac70241879076 0x57441187d70f36 0x28640c384e08457 0x372c27282a50302))) (q (q (w 0x6065c38881170e 0x12f442f8eb51155 0x22045c3818119c2 0x14345224181970e) (w 0xcc41af853d0006 0x20d453584791406 0xa5c071871119c2 0x1964159883703ea)) (q (w 0x20fc0c086d90eae 0x339a0c3c81102ba 0x2bac1f9848b1cc2 0x1f140dc88f113fe) (w 0x20cc3f1845f060e 0x238c38084ef1056 0x20fc41684bd1082 0x3aa469842a582ba)))) (q (q (q (w 0x16d415281868657 0xa961598a12830f 0x1b646708df31d61 0x34e43e945598302) (w 0x1964484829303ea 0x36922e6c15d0eae 0xc5445b89ab05d6 0x4445a8cd30092)) (q (w 0x10d425084a31a02 0x1d4c2da8a6b081a 0x1d5c32c875512be 0x12f42c2822502ba) (w 0x37cc27083cb077e 0x60436c8ce1030e 0x61e0c383030ab2 0xf2c757890714d5))) (q (q (w 0x37cc2708187077e 0x61e67081810db2 0x156645181f51045 0x115c5d48a1f1a45) (w 0x3a4443e46cf88a2 0x21540c084e50db2 0x20c418181871032 0xfcc7384181830e)) (q (w 0x1f140dc85090a0e 0x13bc67680b915ee 0xcac20686fb0dea 0x20fc51288eb11c6) (w 0x20e441984bd08be 0x2c920c3c15d105a 0x20ea195c8390a32 0x17bc19585ef1502)))))) (q (q (w 0x6042da84bd030e 0x20ea0c3c82d1062 0x37cc271432b9d5e 0x6045e78b390656) (w 0x3b9457c432b830e 0xcac41d8181106a 0x4ac0c44187830e 0x1b66447887a8657)) (q (w 0x381237bc15d0ead 0x2d023abc15d129a 0x11d42eb86a901c6 0x12f4512840d0c8a) (w 0x83582ba 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(14,8597119575042276073612),(29,596751179678757247349001887889),(30,1049431081818857606),(31,50780788066544879878111366),(48,5760867891106229390697611940495370),(52,71334740861516989502693515),(56,130302598029450),(94,134702188167317),(99,9150620989088540336222),(112,64078972100324597892792456),(116,1012654900665982928595003260938),(118,3468397761254389964825),(132,6752197464743073595422),(152,55616380669045303061651592),(164,163418362162067680691423887366),(174,95),(180,8043492070650799120522),(181,10201727009),(183,68457777383735339923533166140278956061),(184,120410617782426),(185,9335169527061367193780),(191,7674696801314141225096),(192,9298253509369731408078),(195,8966113035201688486074),(209,1139531115805270173),(211,8929210537655454359691),(217,34760307072599182939512861),(222,963870386017198219),(228,856725236946700783730016108570),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,222108060123170),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,136904567079064),(247,563016481727365219),(253,1324114369164140550),(258,100066833784966),(259,126456052383911),(260,126455112851590),(261,126456052375686),(262,1040418382992457758),(270,163834346430474),(275,102266125508746),(276,128655344107691),(277,86447051359343370377486368),(279,1067478468093370536),(280,5111711970866114490478215791067284),(292,1378131176279400466),(293,1378164161628233746),(298,1085494518219407561),(301,837769598330101906),(302,1089973376620331187),(303,1089971177462849682),(304,1089973376486105234),(310,14020966716625668972576),(315,1058466322915647630),(334,9335151509361906786461),(336,1121529914053189863),(338,127248408177052279909048358),(343,15089981642828732096546),(352,6752269527285920612497),(353,136904768413865),(359,136351858475160),(360,3449203),(364,4243233078744483151910),(365,9335147000265996673211),(369,9187577560622870315189),(375,4575242923781300437020),(383,12483543073),(400,14499591248083033849922),(403,1135044011537342665),(405,465521373494125413362618785932),(409,391856603189739542),(413,103375480398456633684475911),(416,12027664488512367419398),(417,12027736546106405347334),(418,12027736550504451858438),(421,1085481323139809415),(424,9150548930945954291766),(444,128657693171867),(454,262473514573395310948597170186),(455,31243321878943707634555287773012210295862385197087),(477,132506990534801),(481,62871706699349633019265160),(493,1040449725516931207),(515,130307765969102),(519,133605830647955),(525,19109680895795185690677187267669344262),(527,12470404365078758055954),(528,12470512451469814947858),(529,12470512453668838203410),(551,264946977058585738679398121486),(569,968389381894381715),(573,8523413693780991590534),(575,136353804386393),(579,117657945710681),(587,2434136767347830231678982132613144),(589,1085496716705276043),(598,128103306305670),(604,4206308037359239970839),(611,767557282432395833930038951970),(615,15052993575241854238749),(626,138553297944732),(627,932353984919879819),(629,68727262109756),(630,1540278906819895321),(631,1585333595462557769),(632,3394561215127013769238),(633,12618090910408166268998),(634,57491443542417847953778846112267059206),(635,702641815480746017),(636,12322888959833657655327),(637,8296213655892576140887563882962958),(638,43432857034774),(648,194620672491619),(649,194621209395299),(650,16242262243),(652,15705358563),(653,16242229475),(654,8080385559347973898273),(659,42041764588989783207700376048128065724),(678,197919140266056),(679,197920146923592),(684,131956831862823),(688,136905573867689),(689,1117024664621465768),(690,1080992019110232232),(691,1117020816129196200),(692,1117024664621220008),(710,490950638600355874),(711,200119438647372),(717,1058458625931436205),(721,9335151511563211866284),(722,1135037413930401964),(723,1135039063399170220),(724,711652312129151006),(725,16175112400),(742,8486213926214160539698),(746,156547503123609431374476603121202731696160),(750,8486466158036507517062),(756,15053083660431359901748),(757,13724936101522781667380),(758,921139219441970303187357696050),(769,76171477306278366437277864),(770,9150688575523980214422),(771,1135041812513841332),(772,1135043461982617780),(777,8892384605701536342214),(783,1121530463137374361),(801,9298212923638247186507),(802,3539038),(803,14351864145614343323654),(804,8486466158039661658246),(805,14499438098204019736582),(806,10470162465),(807,213311967100962),(808,4206308037359239970834),(809,14942159955973048975366),(810,15089733908562725388294),(811,224856839192610),(812,3449143),(813,1400676115538296870),(814,3514655),(815,3547439),(816,309517654286876930768894509116),(819,3514649),(820,3547417),(821,1612413468081176614),(822,3350811),(823,4612231017210527285304),(824,3514653),(825,3383583),(829,963869287847886934),(830,3547423),(831,3874275677621411282978),(832,136905573703833),(833,220458792681506),(834,3187043),(835,3186983),(836,139104933011640),(837,3186987),(838,14647165200672710262850),(840,2029367051181713702926),(841,963883580156223566),(842,1117010367546572857),(843,3186995),(846,3350835),(847,3383607),(849,7674777888648294695046),(852,3547447),(853,66497856824778177679360139),(854,120410617757789),(856,563013728854081565),(859,3547457),(860,3285347),(861,2028448957264014187361744988487686),(862,3285329),(863,3318099),(864,14942313105852063088706),(865,15052993570294320398402),(867,163424407602926079720237907974),(868,1103511116020621519),(869,522480785271013458),(870,2892111),(871,75264598384043117155631256),(872,3514703),(874,16175169617),(876,8966171588044359581788),(877,3187027),(879,711649014735487006),(881,3383639),(882,3121495),(883,34760011924706101771370518),(884,3514711),(886,1085485171967909974),(887,8892357580805170086086),(888,3473502),(889,64985297241889629805297678),(890,3514715),(891,420),(892,1035908187906162790),(896,3514721),(897,1089951383434608754),(899,131951194357894),(900,15369224225),(902,76473708765689471985008826),(903,3383655),(904,3449191),(905,3416427),(906,9298280542513307353309),(911,1103514963975757970),(912,3481963),(916,558506282278354978),(917,1116972981198831736),(918,409871001766641678),(919,3416435),(920,70730204160228680669446282),(921,287236849347507371761057022026),(922,1117019163707097182),(924,297140974714950986839901093940),(926,1053941280395296874),(928,36574286111356581564579872),(929,1040449725315760270),(930,1049465171444646094),(931,136355885326525),(932,10551929453568162258970),(934,4612231017210527318076),(935,563013732344250460),(936,562999986569347103),(937,3416411),(938,3407966),(939,23878351220444054044270614),(940,16174940265),(941,4243215057748501389391),(942,1089954680358510679),(944,86871888756769),(947,114363101438023),(964,684627416971264024),(978,27506272499040244306853919),(992,1085487920612253835),(1000,73148683042801838890008711),(1008,819735405792378934),(1010,102264380407942),(1011,74962367019223544285446278),(1013,927840490828922958),(1015,14315123807345938333762),(1017,981864992377716826),(1018,118211393020039),(1019,128107534688406),(1021,1139544310817661106),(1023,102266997989527),(1025,1026919683100868776),(1027,76473745663672971553325268),(1029,132505983910093),(1031,1135006073687965820),(1050,4929185149386197020498586686128183),(1061,1053962165746786371),(1093,1035926881885814886),(1097,131953476337832),(1101,1116991675178483832),(1103,1058470171944542378),(1119,133605361377478),(1120,1504246261309063238),(1122,113813011112078),(1123,14430126151),(1124,2941249),(1125,2629919),(1126,136355549216857),(1127,1058459725644046478),(1128,2941215),(1129,3449209),(1130,3088705),(1131,1445722008624889912),(1132,1094503917638443206),(1133,299613227610234533880162320418),(1134,36574286111354382004453408),(1135,193519952723999),(1136,2892063),(1137,3506270),(1138,347),(1139,423355959239458838),(1140,423355959239426062),(1141,3383390),(1142,544992735825428536),(1143,1058472916629209118),(1144,51683221176352),(1145,51682952740896),(1146,30226244885683271100694562),(1147,544999332895195192),(1148,3481959),(1149,76171514199766513923932342),(1150,1855549574715605048),(1151,1058466873409683663),(1152,118211460325511),(1153,1026937277300465809),(1154,8412670174545636294795),(1156,423369154989801494),(1157,2482463),(1158,114363101986887),(1159,118210990121095),(1160,990912328974876819),(1161,1094477525801844870),(1162,8043712770668483002454),(1163,1396182408629731366),(1164,2040037),(1165,118211527385238),(1166,72846267160992591470190726),(1167,837771247731761298),(1168,1139543212648366288),(1169,309521584070562937158926565408),(1170,136905574195401),(1171,963850593868234838),(1172,2892097),(1173,3481935),(1174,409871548636438542),(1175,76472675203004965367250976),(1176,86322065752154),(1177,10604380193),(1178,2892123),(1179,1134987379708313724),(1180,837756952402681990),(1181,1040449725382910154),(1182,1139531116141191322),(1183,3481903),(1184,1396217599444312102),(1185,6789217058629136621704),(1186,1085485721656565910),(1187,36574286156372784414244886),(1188,11843201539279130247199),(1189,1292563332980850710),(1191,936862535571259531),(1192,3449175),(1193,2810143),(1194,927841589400092687),(1195,2547999),(1196,1139536064883155144),(1197,1117010367546597430),(1198,2892119),(1199,3416445),(1200,16980418748),(1201,31133529501157608485175306),(1202,120410952876179),(1203,1139547611231699122),(1204,1094504467595583658),(1205,139104933011688),(1206,2744607),(1207,1121524414682021974),(1208,139104395854029),(1209,990912328639307915),(1210,8486484121853924925523),(1211,1085481323207401670),(1212,1062978719843827884),(1213,8633787858466026315806),(1214,9335174030106943537182),(1215,118210788909194),(1216,4026990624),(1217,1630362445917470759),(1218,941365585442832528),(1219,86871888822305),(1220,133605092925590),(1221,118211795402899),(1222,8892371089404626256054),(1223,1117025214578606248),(1224,16711983288),(1225,1085494517682479240),(1226,129206173802669),(1227,1135039063399211180),(1228,131955691233424),(1229,1040445877024596103),(1230,770203506942501000),(1231,9298244509315087302825),(1232,136351858475181),(1233,8634062630277010899082),(1234,1035947773277192231),(1235,7674750867052342616200),(1236,113812742193233),(1237,34456821063449881121734662),(1238,30225580694789332557447174),(1239,32342455320772237928316934),(1240,102264178589726),(1241,1693419988129865753),(1242,9298275992726473170974),(1243,1117021357562339383),(1244,1630414672786972770),(1245,936862532081139847),(1246,13651153631026661179442),(1247,136349642858551),(1248,1396172513092231190),(1249,1085492868750647503),(1250,14020088512500852293692),(1251,1612345298024710199),(1252,129207784136843),(1253,1058466322848465038),(1254,129207784038539),(1255,1139543212648317098),(1256,98416425255046),(1257,8412701700842472407194),(1258,1094498968694874259),(1259,9335137998015013822650),(1260,1139544862318485724),(1261,117112015798416),(1262,9335079442422691348680),(1263,986406529451647123),(1264,990912328639144083),(1265,76473524235186243397812378),(1266,1085497268072218825),(1267,1630433364417462346),(1268,138553096110173),(1269,282280555275775397087943393298),(1270,1612416766616289350),(1271,8634067138824709456011),(1272,1058466323049865370),(1273,16712106089),(1274,118211393167510),(1275,1094495120404332698),(1276,114363102093451),(1277,1085485721589465289),(1278,8966135548799832473746),(1279,51683221241888),(1280,968389382498336903),(1281,1026942225236975816),(1282,12618090908207934595091),(1283,134706416558269),(1284,3837386676579871416342),(1285,9187577560622265974936),(1286,1121530463741853896),(1287,1914089222441615402),(1288,1135044011537268948),(1290,133605361377430),(1291,1139539913039519898),(1292,133605831188693),(1293,1094498968963555482),(1294,1058466322915647686),(1295,16712106153),(1296,995408227322675336),(1297,423388948615282714),(1298,481935743771099215),(1299,68725584314442),(1300,2028466290842674116885172300431366),(1301,127007620407462),(1302,1099011915513651410),(1303,8634067138824709456076),(1304,232749654376493142173167042574),(1305,1441220603993653277),(1306,118211795427475),(1307,136905372786896),(1308,122407096840658888262115343),(1309,13873037025297109286937),(1310,104576031414278396255133725),(1311,1040449725517127830),(1312,1558314196654440474),(1313,900821639964467334),(1314,1058470170803519626),(1315,1139539913509298381),(1316,1085494518957400233),(1317,1585333594590093344),(1318,8486488680436583743688),(1319,563001636373659677),(1320,68725584363552),(1321,118211594346675),(1322,1121530463809020113),(1323,13208990287230585815110),(1324,9335156008563756302517),(1325,1094498968963571890),(1326,14430126215),(1327,6174736409),(1328,1121530463204597913),(1329,114363102478471),(1330,136905573720217),(1331,932356186828890247),(1332,968389382498762887),(1333,1035946125889749192),(1334,8486466158589753508040),(1335,7859263322892843270280),(1336,542278793642907660631004151830),(1337,75264598415571614223106231),(1338,136904701657257),(1339,9187293788211378331784),(1340,1121529913046130869),(1341,73450914556265487358607560),(1342,8560329705974331457736),(1343,1040455772629557383),(1344,136905574195431),(1345,936862535235461255),(1346,1139547611231781084),(1347,827008931539943467807391997966),(1348,64987437370481044064665735),(1349,8671005660219488985293),(1350,127008023134415),(1351,9298276039463033012434),(1352,36574286156393677350109216),(1353,891425031574011810672575840326),(1354,986403780672577675),(1355,11437373169657520209951),(1356,9335146994218279608473),(1357,1139544312226996437),(1358,8707921672962785788108),(1359,1121528814205984976),(1360,8486488679886492393677),(1361,133605831123122),(1362,23879015370781403396653070),(1363,8634058125577939419334),(1364,9335151511563212128460),(1365,8892389092256384262289),(1366,1121529914053157077),(1367,1094501717474189519),(1368,104576695564619044209549341),(1369,32342234076958386618097693),(1370,481935193277063182),(1371,12507189738243388162054),(1372,198468560125986),(1373,599232500292500697545736077446),(1374,139104395567261),(1375,194076217933856),(1376,16174940269),(1377,8458074324795659913752771180585042),(1378,102266662387880),(1379,579425459663930110651060027592),(1380,1139531116543705242),(1381,1139544860908806301),(1382,9298240006267967611082),(1383,716156463526002742),(1384,9298240006267967471818),(1385,9298276039463032750258),(1386,76473450479738995181469900),(1387,63140865388218089759925032312006836290),(1388,8670960626971927077021),(1389,114363101405199),(1390,2068998919981883390543564107759622),(1391,626472924366164552817562976456),(1392,120410079993883),(1393,76473745632148873740386504),(1394,76171182131347190535807180),(1395,10552235715936553009183),(1396,75264524642109967228846280),(1398,7018293141067373108565363972071506),(1399,9335169527061367455956),(1400,118211594018951),(1401,14430027859),(1402,110025605586145804856950858),(1403,118211594150041),(1404,1139536064882999453),(1405,175925887434777),(1406,1089990971021230278),(1407,1085494518957547718),(1408,1085494518957662409),(1409,8966203116541158547657),(1410,132506990485703),(1411,16175169737),(1412,118210788843673),(1413,127008022667399),(1414,623996742166823858302160109778),(1415,1094504467595583690),(1416,931043344219167655751412547668),(1417,1139544311555875029),(1418,1044962120432017577),(1419,1139544311555596466),(1420,76473450488742895968469198),(1421,12322848430735546228806),(1422,67963555842068352477073370509482319890),(1423,6937420966373282454330931436748870),(1424,113652309244507546731610184),(1425,168229104672791),(1427,916177787583101432530488442964),(1428,1085496717980950733),(1429,8966158069548493406291),(1430,8892371093253520957623),(1431,1058466873409495179),(1432,127008761258150),(1433,1139540462862295195),(1434,1135043461982617789),(1435,136126905305401921187107603790487418429446),(1436,5132051339615880605609152222970012),(1437,127008022642823),(1438,9335137998014275797193),(1439,1121528812595183789),(1441,1135020366264647741),(1442,63475173277808086433841299),(1443,990912328505090187),(1444,932325396946477086),(1445,9335137994165783757000),(1446,1058460275534192779),(1447,4612231004563861405727),(1448,14429085719),(1449,1666466566462398514),(1450,120960977158219),(1451,599233709292125307270466224332),(1452,69823399119559065517736070),(1453,175934545535008),(1454,1026942225773822109),(1455,136904768422005),(1456,616566985867709921997995081760),(1457,127008022716551),(1458,118211392823431),(1459,1044962122311057576),(1460,127008023060630),(1461,16712106041),(1462,10551929453568162258958),(1463,1085496717980852429),(1464,1121528812594897041),(1465,8670987640872774353051),(1466,1121523315976560841),(1467,127008022913159),(1468,1094498968963571893),(1469,76171514204273961842016477),(1470,76473229087284912872612040),(1471,1094495670428213395),(1472,136905372786914),(1473,9335169527061300076717),(1474,1139547609687875765),(1476,1612416766616059942),(1477,13208990287230585585702),(1478,136905506611381),(1479,132505111437481),(1480,1139540462862180509),(1481,990912328974688403),(1482,136905372827817),(1483,1139547611097555113),(1484,118477903405421912725274630),(1485,9187239745015581425809),(1486,16175136849),(1487,1121528814205788361),(1488,1094498968963309715),(1489,139104597278893),(1490,12416606363),(1491,73450582456316567458594962),(1492,1121529911972421813),(1493,626472924476854018960980017339),(1494,1139544862318100653),(1495,626472924476876542457144828104),(1496,195170025242658),(1497,4206335085348504633378),(1498,125908511481958),(1499,8929215044004330725581),(1500,73450656238788712510881960),(1501,1139547611030405333),(1502,1058459725174284427),(1503,1103507267192979656),(1504,12617969311018801094687),(1505,8412701696994047139994),(1506,13651153627726985224245),(1507,1089990971021189321),(1508,114363102224523),(1509,1058470171206344843),(1510,64383048328715367900954771),(1511,121510666248348),(1512,3506207),(1513,12618090910408166268950),(1514,116006866083914),(1515,517249969341432039186687935647780430217282),(1516,510061522430471365928220524578),(1517,133605092679827),(1518,1121529913046376658),(1519,1121529913046393045),(1520,75264598469620858676224200),(1521,5903674262249740066952),(1522,1094495119531794579),(1523,1058460275534569670),(1524,136905372598473),(1525,9187564041576107335884),(1526,133605092409491),(1527,1121529913046425813),(1528,247607957051790782301506453510),(1529,8634058129426230091926),(1530,851282596369686674),(1531,108207753123015370616922210),(1532,1044962120432017543),(1533,1044962121035997319),(1534,127008023109779),(1535,9335169527061703000269),(1536,136904768299161),(1537,136904701190297),(1538,1067478470241165512),(1539,1067467474789310662),(1540,936862535436583047),(1541,7859033637662579933320),(1542,445884951620042758),(1543,5903674262249538740366),(1544,120406858768467),(1545,1094495120404373705),(1546,13651540942794041221170),(1547,1139547610829095133),(1548,139104932528309),(1549,1950089428668301334),(1550,116009685147786),(1551,118211392749703),(1552,6973711533054328791094),(1553,6715331001493094449206),(1554,136351656902713),(1555,9150404803113427607606),(1556,563016479981961241),(1557,579421832554398342737652990090),(1558,9335151499467107565724),(1559,8928908745346887942176),(1560,8043600130098720235574),(1561,1085481323206942862),(1562,1441220608355901472),(1563,122407096840658888262115334),(1564,200119438647377),(1565,139104395829393),(1566,819754099772031030),(1568,188572150399007),(1569,120960977551507),(1570,7637771781922016583734),(1571,601707171482019217629267410998),(1572,1121529913046163637),(1573,62871780391747587306209334),(1574,10551947455322220896270),(1575,8523422699330979070151),(1576,8043748777478558138458),(1577,941366132178296862),(1578,1040455772025569414),(1579,127008023109782),(1580,936862535235281031),(1581,968388282986668167),(1582,9335079442422691332250),(1583,1089992620221554834),(1584,1067467474789310606),(1585,6789122481387425939603),(1586,118207903088787),(1587,64987621946012021447401622),(1588,1040445877024710791),(1589,136903225057464),(1590,118207768813703),(1591,1135039063399309484),(1592,1612398074918617126),(1593,1040455773166624934),(1594,132505044328590),(1595,8412701699742960402574),(1596,73450766964291902170104012),(1597,87420973432966),(1598,7896026205551489114135),(1599,129206173646957),(1600,1121528813870399654),(1601,1878064824006098994),(1602,9335137994166387826877),(1603,13208386729564038815782),(1604,229),(1605,1049465171377447046),(1606,1121528814205796553),(1607,9335174031210683580598),(1608,129207784546474),(1609,113260302041103),(1610,56628540162062),(1611,626472622208528145703354466485),(1612,8670996655768945770638),(1613,12987070829527897997341),(1614,1085496717980573866),(1615,9187577560622870315190),(1616,1089970077414260850),(1618,8486430102296889712670),(1619,810742502202261534),(1620,1860043827621675046),(1621,1135037413930442924),(1622,1135039612953886892),(1623,8523328107792261324935),(1624,8523413693231168536710),(1625,1094503917571063974),(1626,1094503917638443174),(1627,995415378779332754),(1628,7342272572326255452182),(1629,1139539913509134509),(1630,1116978479696125980),(1631,1117012564556595289),(1632,119859250954333),(1633,139104396075240),(1634,1139547611231781052),(1635,8486321992267675230262),(1636,2028466291749516073564784185065478),(1637,7933045807683017572498),(1638,9335115476167445512380),(1639,1085496716369961130),(1640,990912328102027403),(1641,11438062316066542919730),(1642,13208337187767973437495),(1643,1085494518957547689),(1644,7416311777694326096017),(1645,136905372827879),(1646,139104395796653),(1647,6174670880),(1649,7490215850328657715346),(1650,1139547610761617589),(1652,8043492043707663343646),(1653,136905372598441),(1654,12765628834750780792858),(1655,1085492868750647441),(1656,990912328639144093),(1657,599232500292500700848365093064),(1658,1139544860908757149),(1659,1974501),(1660,1135026963468754974),(1661,11437526324480443850790),(1662,8966171583096624423118),(1663,9150666051479267508390),(1664,9298240006262598221958),(1665,7637672709877644050571),(1666,8671005660219421343883),(1667,9298249001915302977622),(1668,72846414748459278966325455),(1669,1094502817254269082),(1670,13651113095330339184727),(1671,9335169527061702738093),(1672,124806650757288),(1673,1026919682631073959),(1674,9150404784419448447030),(1675,1099011914909573335),(1676,133605361377415),(1677,123615100178952994481725446),(1678,990912328102273181),(1679,4219186907963404098265497017106462),(1680,1058466323049701515),(1682,1026919682631098536),(1683,1035941176207327271),(1684,9187564043226314096808),(1685,1139547611231748280),(1686,963870386016215063),(1687,14430126103),(1689,1026919682631073936),(1690,837755298705039387),(1691,963872585443115031),(1692,8486186851288941322263),(1693,1630414672786972714),(1694,1117019163639873575),(1695,132506722099345),(1696,133605092483219),(1697,1094495120404390089),(1698,711652309847171095),(1699,65889777709046191922167814),(1700,11437373169657520111647),(1701,968389380619190406),(1702,1139544311555645621),(1703,1441184869798633497),(1704,968367938397724810),(1705,9187311814154826997899),(1706,5111707026057354508643886771110033),(1707,197919140266073),(1708,837769598330101899),(1709,9187406391946964574286),(1710,14942425704639981224002),(1711,9187564032779745878220),(1712,1842040973782655010),(1713,15053106169082238533698),(1714,13872496542762075299913),(1715,7896152330528499671126),(1716,7896048723000072126550),(1717,8633913946610403524687),(1718,56825306493165181198278795),(1719,114363102445583),(1720,1094495670428459155),(1722,1914089222441812010),(1723,1058466873409659027),(1724,1058466322915647623),(1725,8966153565948933161160),(1726,12470512453119216607250),(1727,1121530463808970936),(1728,1098995969037090873),(1729,4026990623),(1730,1085496716705767594),(1731,64684172933940255078326358),(1732,1085496717511073962),(1733,136905372786805),(1734,8966135553199758000274),(1735,117570471175457090184601610),(1736,3858184104722370473047683692431122950143557650),(1737,1139543212648358057),(1738,1540348726613663766),(1739,70730204160229230425260170),(1740,139104933011625),(1741,1139547611231649980),(1742,1612416773058781222),(1743,13283268087715086483494),(1744,767614100285683726121861111835),(1745,117660227412057),(1747,76473745672688417816322255),(1748,61479310120983581885907998329176211490),(1749,9335174031210683621558),(1750,1396149423280898086),(1751,8195009592078595304595242908794914),(1752,1966239),(1753,14942159955973921456143),(1754,950361788171845811),(1755,1139544311153205436),(1756,139104396075216),(1757,8671010166567827783815),(1758,73450914551752541345202310),(1759,71032804635591001771688075),(1760,1058470171273437386),(1761,413),(1762,7674624745370176069774),(1763,139104060121269),(1764,6752197464743073595478),(1766,1085497268072161425),(1767,139104597016669),(1768,931043344219167655751412285492),(1769,132506654941329),(1770,66497856761726133561598092),(1771,1139547611097555175),(1772,16712007737),(1773,15054155518791203438630),(1774,886401339703400408729478545442),(1775,1116992773615460380),(1776,1135043460169924701),(1777,6973711533059362496566),(1778,262473514573408822846990909467),(1779,1085494517682217105),(1780,222849155601896803509655912454),(1781,4237311745521495003116912528502995573461671970),(1782,9187527987488173162550),(1783,1135024762164027481),(1784,14020088509750529630285),(1785,8486497687635838484680),(1786,13208332681419566997559),(1787,9187564045425673265355),(1788,9187573052623585460403),(1789,1121528813870096557),(1790,1121528812259319953),(1791,8412670170694258139277),(1792,1094495670428688586),(1793,139100905865373),(1794,10551960991959693385750),(1795,139104932503705),(1796,136351656837177),(1797,11807033199946923212832),(1798,9150404802557564420126),(1799,16174096465),(1800,12765709907790410670106),(1801,138553096011869),(1802,11807051246232075173920),(1803,163834346430491),(1804,1842027227269840925),(1805,3948013102772724670478),(1806,7600896279578220421142),(1807,14429577351),(1808,70730204155700334916419614),(1809,136905372786872),(1810,8043744286519219970071),(1811,15827716260403152658446),(1812,423388397919535130),(1813,76472675437228434505547921),(1814,37782621630646255813632034),(1815,9297978718315480530976),(1816,66196547657538609962229900),(1817,55617266144289887205113992),(1818,76472675473257231524511897),(1819,122406174435901208373977103),(1820,6287854022835456272638913716437020),(1821,6789217058629136621718),(1822,1085481323140030609),(1823,7018337715373039016012984512905307),(1824,62870046285209169762017416),(1825,9150548929847785488473),(1826,119857371365409),(1827,136905506594969),(1828,1693419987324821559),(1829,64684505060910222651138134),(1830,1117005969499996217),(1831,9150404814659709632569),(1832,136355549724761),(1833,128653464518689),(1834,1080990360245231687),(1835,113260167282721),(1836,8043185786288417079348),(1837,1080910095158149172),(1838,9003105606937009922230),(1839,76472970657206052846985384),(1841,981870486713802783),(1842,1121528813870047385),(1843,74962256293718160368271494),(1844,136353804664921),(1845,13208386729564038815799),(1846,981883686357368922),(1847,113262181203983),(1848,2454453842597238586166346861051922),(1849,10604445729),(1850,1117005967486820430),(1851,136351925338201),(1852,139104932520117),(1853,1135043456009175133),(1854,981868287690743863),(1855,86871620321313),(1856,465519862336850895076083253388),(1857,8670987648569691291786),(1858,626472924476817994559859818664),(1859,6174736416),(1860,66800715464475091397607563),(1861,70730204155700334916419617),(1862,1022435325195247754),(1863,8117553796212875042955),(1865,1058470170803527819),(1866,708163969013848086485068406806),(1867,981886983817388059),(1868,126457193234599),(1869,8670987639219748421766),(1870,131955757875289),(1871,117660227666009),(1872,1116994972370567200),(1873,1117012562409136157),(1874,120410953146515),(1875,12282167329),(1876,12483493921),(1877,133605495578802),(1878,66497856761726133561598091),(1879,16175046861),(1881,1966263),(1884,5132014178744612506526785484234889),(1885,945858186396508249),(1886,75264524660114467851583518),(1887,136905372393641),(1888,9187577560622601748679),(1889,9187577560622601789650),(1890,56825306493165181198278796),(1891,10604478497),(1892,113260301500449),(1893,1139531116342124698),(1894,126454441230369),(1895,711649014735487009),(1896,62871558931738411075223692),(1897,8707921659766498492554),(1898,123314123368391716492607554),(1899,203417369329699),(1900,119857237147681),(1901,1630433364417265706),(1902,76473450461721847691608221),(1903,8966135551550222188726),(1904,7932820613957418115208),(1905,65892250104241704473247834),(1906,139104396075209),(1907,16107421729),(1908,8966176092743297212598),(1909,126456052187175),(1910,355814609279770649),(1911,70729097265498519908860042),(1912,100954161428869262558674958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec4578ab30fb5 0x3c46c8487b82ba 0x38a41b5848b0ea6 0x23c44ff875511ce) (w 0x1f240a1888f82ba 0x215c42a88630f56 0x12f42da845f1187 0x241e0c383051d8e)) (q (w 0x38c48b823d150d 0x1bc448486a91256 0x25360ae82b30c8a 0x142407b80f1166d) (w 0x1c040cd8c4d09de 0x50c35786b50ce6 0x2044964a1382ba 0x1cf42aa85b107e2))) (q (q (w 0x284c18882e7175a 0x25343fe888d0faa 0x115c3fd824104a2 0xc1475784e30886) (w 0x212e15984bd1096 0x5141f983f51ce1 0x289444788f113fe 0x212c3d887b50f46)) (q (w 0xc142da84bd08be 0xc1425e887b02ba 0x61c0c083051d8e 0x34bc14a47b1920e) (w 0x221415986af0d3e 0x15346e847b58482 0x237437f848f11a6 0x1cec1f885eb0a12)))) (q (q (q (w 0x155432b85b10e3a 0xb9c1748bad1cda 0x1fec12887b50622 0x138c221845108ae) (w 0x1ebc44282b31d5e 0x3b1c3d888790fe2 0x189c2da84bd060a 0x57429781870302)) (q (w 0x1cee18281868bd7 0x1d4c3eb8a3d0f6d 0x1ec6455815d0eaa 0x1cec76388c31102) (w 0x16d425e845f0bd6 0x1f0c0408e1a8bd7 0x208440c87a7060a 0x17ae0c385eb102a))) (q (q (w 0x12f436c8bcf1695 0x146458984e3078a 0x230a2f5c1810bd6 0x117c40a8e57060a) (w 0x220418287b08db3 0x1ec61828ec68e77 0x61c2f5873b0db1 0x6022f5c4bd0b6a)) (q (w 0x122c72d46d99672 0xc4428384ef05d2 0x13be0ae86b30dfe 0xd7c0118e1f1441) (w 0x196414b80e308f2 0xacc0fa877b09de 0x12f445a87b71146 0x208c5e7885f075a))))) (q (q (q (q (w 0x1b646f984e31d5e 0x61c3d88bcf0bd6 0xfc412a885e89df 0x1d5a12ac15d11e2) (w 0x374c3b1847901c6 0x154c2a281f10566 0x374c3bf45eb869a 0x12f412a83050bd6)) (q (w 0x22ac5798a248bd7 0x12f412a85eb1102 0xbe44b08af9069a 0x9560c3818109de) (w 0x258457c84051db9 0x954411876905f2 0x9560c084ef030e 0x1abc3548e390621))) (q (q (w 0x393469388eb0c8a 0x57442b87e910c6 0x38c48d89448bd7 0x1f5445081f50eae) (w 0x3b8c055473b8566 0x71c01c8435121e 0x1dc448d84750f26 0x7d43ab80e301d6)) (q (w 0x1cec41a887d0f9a 0x258457c82b3060a 0x1cee28c818105f2 0x1d143d8c6350b65) (w 0x23c420683f10b9e 0x1cec44288af144a 0x5b431384bd0bd6 0x60412a851909de)))) (q (q (q (w 0x22aa2f5c15d030e 0x14641598881106a 0x9542f5885f116a 0x27ac0a287c284ab) (w 0xfcc2458c2719da 0x23c44ff84750ea6 0x2084512840d0eaa 0x206440a88271036)) (q (w 0x16d425e845f04aa 0xbe44b08af906c6 0x5740c084ef030e 0x144c32d8cd284ab) (w 0x194c172870b0482 0xcc4020822502ae 0x10d448784790e0e 0x3dc07884750f36))) (q (q (w 0x7d43ab80e301d6 0x200442688a30fae 0x208c2b585b50566 0x3ba442f8305116a) (w 0x137426f82550a4e 0x61c17c896115f2 0x388212ac18109de 0x17ae25e81b91656)) (q (w 0x1f0a32dc1b90fb5 0x137c2f5473b8372 0x9540c3830509ba 0x1f522f5c18109de) (w 0x14640dc8e45106a 0x1cec1598ec90bd6 0x9540c383050cb6 0x17ac2938ee68bd7)))))) (q (q (q (q (q (w 0x137426f8255060a 0x604277818705f2 0x13be0ae8a2284ab 0x16ba293cce90fa9) (w 0x17ae4b08591199a 0x259c401855d0b65 0x224a3daca9f0a32 0x366441ac2f705e6)) (q (w 0xbcc17b83c50f6a 0x1b3c61684e30c72 0x9542f7818703ce 0x397c61641e78302) (w 0x61c28c8df312ce 0x2f3c0c082550bde 0x1ed66888e848d9f 0x3b0c2288c2d05ee))) (q (q (w 0x1a2450f82c70d9e 0x17bc0c381e71232 0x34420f3c18104aa 0x30b417982f7143e) (w 0x17bc0c38bcf1be6 0x9540f38c8f0db2 0x55c0c441e78302 0x243c095812d03ae)) (q (w 0x259c50582590fee 0x1a242d18519046a 0xbe430e85570ab6 0x743bd412b8bde) (w 0xb1c172817502fa 0x16642bd8d1104a2 0x1a242b0812b191e 0x17bc30e855b080e)))) (q (q (q (w 0x2eac17c896115f2 0x9540f384df09ba 0x61a00ec181030e 0x1d0200ec01d0606) (w 0x5740cd412b82ba 0x6060ae819e82eb 0x142a0c3c15d08cd 0x574283419b82ba)) (q (w 0x6760ae819c833f 0x12920d0c15d0341 0x57425141e782ba 0x101e0ae84a084ab) (w 0x1412233c15d0a11 0x57423544a182ba 0x11b60ae846c88d7 0x129a234c15d08d1))) (q (q (w 0x5741ee44a382ba 0xf7e0ae83de87bb 0x23a21f0c15d07c1 0x57451844a582ba) (w 0x14160ae8660894f 0x2422283c15d0cdd 0x57447b450982ba 0x15860ae86448a17)) (q (w 0x238a2d1c15d0ea9 0x574378464582ba 0x19be0ae87328cc3 0x2c7a367c15d1639) (w 0x57447346d982ba 0x1cce0ae8b1a8de3 0x23ca3a0c15d16c1 0x57416c475582ba))))) (q (q (q (q (w 0x1b2e0ae86ca85b3 0x2372425c15d1521 0x5743a7484d82ba 0x1d360ae874c8e9f) (w 0x3b243dc15d1c51 0x57464d40ed82ba 0x230e0ae88ec911f 0x3a5246ec15d1c39)) (q (w 0x57452748e382ba 0x23a60ae8d9491cf 0x248a475c15d1585 0x57406348ed82ba) (w 0x23c60ae8e04818f 0x24ba479c15d14e1 0x57439a48f782ba 0x1cd6713864482bb))) (q (q (w 0x305a472c8e51561 0x295431d49078ab6 0x248e374846a9213 0x24b66968c7d0f85) (w 0x16ba14dc29b123d 0x254c236491f8b2a 0x2516757832e925f 0x9524a6c0091995)) (q (w 0xeaa4ffc6750ea6 0xfb41f58361129a 0x284e69a8174929b 0x2a04711827f0c0d) (w 0x288e031818a9443 0x28c624684910d85 0xf7a51ec27f0595 0x2141f64a4f8662)))) (q (q (q (w 0x262e08a898a94e3 0x1894310855b177d 0x2a4604083de950f 0x119a034c5a100d1) (w 0x19522d0c3f30982 0x119c1ee8d630092 0xc004811e9563 0x19cc37d819a9567)) (q (w 0x111c05c86ba9587 0x2bae2198a3e8d77 0x16ba579c59f1941 0x17ec5404b1b8b3e) (w 0x2c7e3668466963b 0x5d2592c59519b5 0x2be0728125015e 0x4c42d882131941))) (q (q (w 0x63404b809905f6 0x2af457c80d10316 0x2af60688cd9112e 0x25c180827b0261) (w 0x3440c5818d00d6 0x16bc04e81328263 0x4c425e86330b12 0x370c3a58abd1176)) (q (w 0x5340d6830d1166 0x1ee43be830501a2 0x6bc0e0879d037e 0x1c0a098c1b90fb2) (w 0x1bea186c0870106 0x2cae2508abd9b86 0x33bc0514b3787e2 0x4cc06c81771673))))))) (q (q (q (q (q (q (w 0x1c0c01988b3112e 0x4c418681ad029e 0x1e740df87b90efa 0x6bc0dc87d90382) (w 0x4a406c8b388263 0x2be46778ed09673 0x152466a4b4189ba 0x2a0438a88f9114a)) (q (w 0x218424188b90cc2 0x281c0538401166e 0x62c0c484bd1682 0x18c0a788b31672) (w 0x42c186870310e6 0x20940988101020e 0x1e743dc877d060e 0x6e40e081bf0fb2))) (q (q (w 0x2caa098c1af112e 0x19f42b0430d8906 0x2cae6e186ae8e2b 0x2cde031814f0315) (w 0xf7a2b4c1e50ad1 0x19646a446cd8d9a 0x58425b4b418cee 0x2d8639883ee82c3)) (q (w 0x2e1e0b180c51345 0x13ca5d5c41709dd 0x105c2514bbf8dd2 0x30fe4be87da982f) (w 0xe9a63ec50f115d 0x19f40ce4c9b877e 0x14403846d38da6 0x2a2a038c3eb014a)))) (q (q (q (w 0x2e7c4e1832f153e 0x16742ad8ac69517 0x36e42d78a370b62 0x25644838b9e953f) (w 0x254c23449079232 0x328e391858e92a7 0x6b2115c1b50455 0xc1441740938126)) (q (w 0x339e3a2861c99c3 0x33cc21c4ce99502 0x33b60a187ba8873 0x3232369c6d307b9) (w 0x17ec52a4cf38b3e 0xdfc09e8aa494ab 0x170a552c4b118ba 0x167c5c845c396a2))) (q (q (w 0x30062ae8c009723 0x25ac53a8b970a29 0x2dc43b64d238aba 0x348c58e87eb1a5b) (w 0x28da697ca810bfa 0x2c742968d2f1386 0x1d9c2b84d2f9502 0x168c38887130a6e)) (q (w 0x259c650850f0dee 0x3444401873d1116 0x16ac2c4859f0b22 0x16bc2d8855d0a92) (w 0x7d428788248ecf 0x1292698c53b0a6e 0x5a47774d3580e6 0x2a7c23a83051aa6))))) (q (q (q (q (w 0x2be42c88c2d08a2 0x16ac5c28ce5120e 0x9cc0f485b10ab6 0x1d9c2fe862104f6) (w 0x261c69a894c82d3 0x1c43b5494d92fa 0x11d4071894d0356 0x241c57c8451153e)) (q (w 0xafc13d81e90c7e 0x167419785fd0c42 0x5a42c885ab0ab6 0x16c43b38e07095a) (w 0x5a64ac863e80e3 0x2a7c48080711b8d 0x17f4310827b02d2 0x16ac2d8855b0ece))) (q (q (w 0x16ae20b846c80e3 0x2602038cd2f00e1 0x337a3b3c2e71266 0x1004499890787e2) (w 0x29544e1494d80e2 0x261e1fe8961199a 0x1882509ca131061 0x14b46d34a5584f6)) (q (w 0x2a7e17389808a5b 0x188420082ab0ecd 0x253425e852d0c7e 0x2954699476780e2) (w 0x18dc5ca84010eea 0x193466f46398c72 0xfc4200863905fa 0x16446664639930e)))) (q (q (q (w 0x14b629689088eeb 0x12f429646398c72 0xc6cb452d8c72 0x1c629680708c73) (w 0x14b62c083bd1539 0x1eac0dd8a9f1759 0xaac162829d0f1e 0x167c30e86210ab6)) (q (w 0x6ee75f8e790fd6 0x1fac0dd85fb1a59 0x19020ddcebf1cf2 0x167c4e78eaf045a) (w 0x6ee03881ba9213 0x156c72b8b9d19bd 0x1c442c84bd12b2 0xbdc5ca87ea929b))) (q (q (w 0x20b458c89878c82 0x1764365840d0bfa 0x2f6252ac07110c2 0x15c4197838306c6) (w 0x104c4c385890b3a 0x1fa442b8a5510aa 0x20b42d1871310b2 0x90c36585fb0bfa)) (q (w 0x1bdc16885d90b82 0x1c40dd881510c2 0x18944a084768707 0x14e416c85490662) (w 0x196442d88531a4e 0x1b2c20686f70e22 0x6ec40a8d2f0bb2 0x241a209c07110c2)))))) (q (q (q (q (q (w 0x11de26d8c8d1cae 0x104c20b885512b2 0x21842ec86cb10b2 0xe0c31a84bd00e2) (w 0x152469385388707 0x1c4442d83830c3a 0x1c469781bb0dee 0x2eb417b825a8707)) (q (w 0x17447038d5b0196 0x1a242f78a0b0b9e 0xe0a0ddc0710376 0x14640dd88610a1e) (w 0x34bc038885b0ad6 0x326c26d894c8377 0x16442c0805d13b2 0x1c40dd885d139e))) (q (q (w 0x326c23b832e8707 0x104e42c84bd077e 0x19041168b970fd5 0xe0c2fe85fb0826) (w 0x16444e7858100ba 0xe0e03881bb10ba 0xc44688829d1cad 0xaac6e3855b05ce)) (q (w 0x1a244b585ef198a 0x16441c1851b172e 0x370c35781bb10ba 0x119a0ddcd2f00e2) (w 0xdc42a04383897a 0x1ba4236441394fa 0x17f6374864488ef 0x15da42ccc830b45)))) (q (q (q (w 0x11b24a0c1cd03a2 0x68625181a107b2 0x1f2a4a6c92b0cc1 0x1c746ab4987860a) (w 0x282e6b085070c2e 0x1fb443488771a0e 0x6e466f4a5590e6 0x2a761f883050f96)) (q (w 0x2c660dc8987105d 0x67a507ca0f0cc1 0x38c3784b958986 0x4f467087cb1632) (w 0x2840bb8132972f 0x674039876f173b 0x338409e87cb1632 0x1c544178d69006a))) (q (q (w 0x5dc0504035972e 0x1cc0718b9c972f 0x4f458c819d02ea 0xebc6b086c2973b) (w 0x2e54233844506d6 0x130c0f382550c66 0x30b6012813297b3 0xcc05580a902ee)) (q (w 0x339667788709907 0x361a696c86b01b2 0x34b409d819304fe 0xfc423384bd0c7e) (w 0x21dc0198b191906 0x1d4c4af86fb17b2 0x16245ce86750ce6 0x2c6442287ed10d2))))) (q (q (q (q (w 0x56c433813d0f96 0xcc01a8ce105ae 0x5d201ac82f1ad2 0x339405541939196) (w 0x21ac06c8177173b 0x21da5eccd690066 0x13c40be84c30c82 0x38c01283f10142)) (q (w 0xd45ec81331906 0x219c09e87cb1632 0xcc67082d702b6 0x392a01ac82f1ad2) (w 0x71c01a417d85ea 0x176c6f886c297b3 0x119c125848f0916 0x195c25e8697033e))) (q (q (w 0x99c0c682ef0c9e 0x1abc37d831105ce 0x19d433980ad12be 0x21d40c084a70246) (w 0xaac16480e3004a 0x1fb4434813b0266 0x5b440b8b19108a 0x2e72641c0730f96)) (q (w 0x36443581dd00c6 0xdc5ec8c8301a2 0xdf46ff4b9d838e 0x4e41098ce50156) (w 0x3645ce80250052 0xdc0e3886b1906 0x15542d8421397b2 0x1b420180aa973b)))) (q (q (q (w 0x320e068818a8807 0x19f409980e311e1 0x237c06c88530e0a 0x2a41f88cef0802) (w 0x71c58c886b10e2 0x237e10987cb006e 0x5c021826717e1 0x1aa40c08295052e)) (q (w 0x119c27887050cfa 0xc44173818d097a 0x37a432a8ed497e3 0x119c00b8043016e) (w 0x6040ba8295052e 0x1ad4339869f0e02 0x122c1f88bf10d5e 0x38c43a80a9091e))) (q (q (w 0x4ec09982ab0592 0x2c6442287ed10d2 0xdc0e3816d102e 0x237c10987cb17b2) (w 0x71c10980a91a5a 0x28a109cce1006e 0xcbc01c86b599ca 0x249c10f805f077e)) (q (w 0x6240c780d901a2 0x84c0be886b00d6 0x237e0e38035105e 0x63425e8a9d0151) (w 0x71c01a867b01ae 0x237c417821302fa 0xa1c09780cc953b 0xe4197845708a2)))))))) (q (q (q (q (q (q (q (w 0x18c493824f153a 0x35c0c68189079a 0x5f443588df0cf6 0x71c01a882f0426) (w 0x1c1435b8bf0850f 0xfc405443cd88ce 0x1fb443482ab079a 0x1f2c40b8b19108a)) (q (w 0xcc25e80e319c2 0x71c01a818d050e 0x250c417821302fa 0x5f40c4806b0cf6) (w 0x71c01a882f0426 0x21c201ac2870066 0x35c33d806b1672 0x71c109886b006a))) (q (q (w 0x19ec03586b4806b 0x71c43580d901ae 0xa1c01980350266 0x295201ac1c70426) (w 0x189c12585b503ea 0xa5c32782ef0d2e 0x21d434a8311052a 0x25c33d826314ee)) (q (w 0x1964357818900d6 0x19cc05680d111a6 0x6046b481230cee 0x1fb443480e3004a) (w 0x71c0b688171632 0x84c0be8ce10f96 0xa1e01a8073105e 0x71c0c480970265)))) (q (q (q (w 0xd4417821302fa 0xfc40554035850e 0xf3658c8cde850f 0xa1c43880391289) (w 0x1ac0c784bd079a 0xd406c80d70cf6 0x71c109817d17b2 0x78201ac82f10d6)) (q (w 0x28f431242138192 0x1c8433042878c3a 0x1ad647c8660879b 0xe4462748df8a72) (w 0x251648183eb07da 0x1942065c0cb04bd 0x235c519465184ce 0x235e3058b190d2a))) (q (q (w 0x182c34a8dc311f9 0x367a51ec54911fb 0x364c4384a558516 0x33346e6876e953b) (w 0x164428d886b05ee 0x3b946664b398a2a 0x21ac59c867b05e6 0x2a742d785150b22)) (q (w 0x14542c8882f0a36 0xacc4c04a9d90e2 0x2f6601a876e9673 0xacc58c884d090e) (w 0x1eb454e8d07102e 0x21dc58c83f10d62 0x2a7468388170566 0x16545ce867a890f))))) (q (q (q (q (w 0x145428d84870b5e 0x10346b346b190e2 0x16242bc86cb0e9e 0x146c286887319b6) (w 0x21c454e88770a2a 0x21d46c586b110ea 0x1ac628d88710d62 0x341c2438a3d0b61)) (q (w 0x121e54e887110ea 0x1544312827f1501 0x146c3588487109b 0x358457d448790e2) (w 0xd43c882b11462 0x21a426684d10f5a 0x1ac640b88450fda 0x17ec31f8b5b0c41))) (q (q (w 0x1eb470c84ce947b 0x11fc5258311006a 0x21dc51e88750d2a 0x21143f688690d62) (w 0x21c44358cef1632 0x370c37d86af097a 0xfc458c875519be 0x21c437688530ede)) (q (w 0x1bb65ae8ad88d63 0x23f251ecdb910e1 0xcc0184a9d9a0e 0xa6415880e30f22) (w 0x2b412389270526 0x1e403f876f181a 0x81c131853900e6 0x19ec0fa8c9506b6)))) (q (q (q (w 0x15744b785510ab6 0x205c2a48a9d10ea 0x1584354887310e2 0xc6429866111f2) (w 0x86411282210b62 0x1ac451e8871105e 0x17fc272845c840f 0x19ec197803501b6)) (q (w 0x2942ae855b095a 0xe8c02888750882 0x2a740018009139a 0x16c43b785490062) (w 0x32743588a3d10d6 0x81c648858710e2 0x16e46d64031890e 0x1b041da874f0c66))) (q (q (w 0x1d2c11d81db07ba 0x1b442b086a91b86 0x14e422183350c8a 0x7d419782630a76) (w 0x15744b7855b0cf6 0x21a42a48a9d10ea 0x21ac40b88450fda 0x198447c887310e2)) (q (w 0x28f401885b110ee 0x21c464e86b110a6 0x16242c3837f1922 0xc624382070b06) (w 0xe1451285b70ae1 0x325c31f8867097a 0xcbc47e82f30c02 0x2e742a988750cf6)))))) (q (q (q (q (q (w 0x167c735886d12de 0x16bc2a485890b3a 0x21ac40b882f0b62 0x21bc358887310e2) (w 0xc4330872111f2 0x25bc43a403590a6 0x205c2a48a9d1cd6 0x16c433088f910e6)) (q (w 0x21c4018886f006a 0x16c443840318d62 0x6cc4c340358d62 0x219c31f8af90f5a) (w 0x19ec1798c970c02 0x21143f688690b3e 0x16bc54e887310d6 0x15542a486b1105e))) (q (q (w 0xd42a888750aa6 0x167454e40db90e2 0x21d406d832f0b5e 0x21c443585530aa2) (w 0x36e01a85490d62 0x21cc43786b51cd5 0xd6e04583ec840f 0x117664a8e170339)) (q (w 0x36cc61b80f102e9 0xd6c3e5845d00f6 0x98c0ed864f0d16 0x16bc3b785950cf6) (w 0x21a454e88750aba 0x15ac58c88450fda 0xcc450e88670cfa 0xc433088f90a76)))) (q (q (q (w 0x152410385611b72 0x21b440b81f5006a 0xc643886b101b6 0x260206dc385141d) (w 0x33bc3b742078d2a 0x16c222ec86b0b5e 0x121e435876f19de 0x34aa272c32f0abe)) (q (w 0x21c415586950aba 0x17d422e45b78062 0x21c417b859f175a 0x12d2319c82f0062) (w 0x13922e5c5cb05be 0x17d433d845d0b3a 0xc4438886b0bee 0x32421d445d8c66))) (q (q (w 0x121a064c4510956 0x1464228832f0aa6 0xf2c43585d10ba6 0x18f42c880310c7e) (w 0x121a255c87108ba 0x27aa243c871064a 0x1424277848f01e2 0x1eb40a1887b1d0e)) (q (w 0x256457c844310ce 0x21ac58c8869065e 0x157c24344e5897a 0x1f2c2da881709ca) (w 0x18f431f83cb060a 0x16dc120887108ba 0x20bc25582510cf6 0x25aa22ec6330062))))) (q (q (q (q (w 0x19ec22e88750aba 0xc443884ab04a2 0x260222ec633105e 0x20bc179867b0b6e) (w 0x2c6422e82e70c66 0x2c642ae820688bb 0x1ae434c420790e2 0x14e4059824b0a26)) (q (w 0x92e0fa8293052e 0x21dc58c8b2b1465 0x36040be87ad090f 0xb9c417845d040e) (w 0x185c2f3824a8957 0x92e46986590e22 0x358c43a82af0c2d 0x1dbc2d78cef0be2))) (q (q (w 0x21a40fa853b066a 0x176443588450fda 0x198447c8dc30e7e 0x23f443a44e58b12) (w 0x18bc31884e512de 0xc440b8dc30e96 0x1524438845d10ee 0x139625585d905ce)) (q (w 0x21d40be88d70f59 0x20bc436896f0aaa 0x152422e887710e2 0x1aca0bec4ab0bb2) (w 0x2c6434a83110496 0x21dc01885b5102e 0xb9c2a4887508ba 0xef459f424b82fa)))) (q (q (q (w 0x17c433d832f132a 0x21bc125855d0ab6 0xa0c018887110d6 0x270c59f424b8956) (w 0x214c33d8aa315a6 0x15ac27282070a32 0x5f429782d30496 0x21c422e803110d6)) (q (w 0x12ac14182e7105e 0x81e22e848682fb 0x81e1038bd90f59 0x1bc42528e370a11) (w 0x52e05b814a8497 0x92e61a824b03b5 0x10c00b85e71355 0x60414a82970c2e))) (q (q (w 0x19cc34f88d302ea 0x24b412586af0d66 0x21a418287cb040e 0x205c58c88450fda) (w 0x117443b80310b6a 0x1a5443a8549105e 0x92e38a819c840f 0x32a2141c1f5098d)) (q (w 0x88464e86af0a1a 0x98c175867b0622 0x2ecc29c44879632 0x121c14186a511f2) (w 0x15ac0fa87ed10d2 0x121e1cb8d1c8507 0x15744b78b6b0505 0x117443b8549040e))))))) (q (q (q (q (q (q (w 0x205c43880310b6a 0xf2411b4283905e 0xcbc1108595167e 0x21ac2f985f10cf6) (w 0x5f441780310506 0x81c438855b0aba 0x9045b5829282fb 0xa0e01888170ba2)) (q (w 0x157433d8b710edd 0x1aa414185f110e2 0x5f428c8c490ac2 0x20bc018881703ea) (w 0x81c4b788710aa2 0x12043614031806a 0x1cfc51d403588fa 0x81e2688cde82fb))) (q (q (w 0xce4141c9230c89 0x4c13789ac88bb 0x60409380af024a 0x2be2ed874e8027) (w 0x4962588ce30969 0x15da009c0130621 0x38943e64127879a 0x20fa137c4f308d6)) (q (w 0x167c4c743cd8566 0x1d6429d44ab83c6 0x13962c98a8a898f 0x2092279c3051079) (w 0x1b244ec455f9b1e 0x16de1fe89c312b2 0xf0a319c39d1b7d 0x293c23c43c3877a)))) (q (q (q (w 0x1a5650e88608cf7 0x2312358c1c719b1 0x4346e446b3873a 0x4dc04d81348d73) (w 0x1b260a981888137 0xa5a3acc08107c1 0xdfc570476f8562 0x3ec4978b6c8f23)) (q (w 0x1fb60e087548f5b 0x11a240bc4850ebd 0x1bdc4a88e871822 0x219e32a803490a7) (w 0x10fa2d5c3390b55 0x21d6310886b88a6 0x1d6243bc39b0b09 0x288a46bc8f112da))) (q (q (w 0x6bc763893302ae 0x248e67c8cde91fb 0x31cc3a183a10a29 0xc032803e924f) (w 0x25b6470818080cb 0x35fa4b7caad16e1 0x25b215fc2bf0be6 0x3bc235496d80e6)) (q (w 0x177600185dc930f 0x263e1f783bd07d9 0x8261048e991505 0x5a24d6c4d7176d) (w 0x67a0b4c3250bf6 0x120c0cd49eb8906 0x1c61e98070941f 0x8ba1a5c0890695))))) (q (q (q (q (w 0x10ac2e9422f8a56 0x3b2c763452b8bea 0x42608681089477 0x327251ec5ef0b9d) (w 0x135c5ff4a4f8442 0x2a2e0e18b369507 0x27ba0b4c32d02d1 0x245c3497392e6)) (q (w 0x1960f1806493df 0x238a4b0c9611999 0xc945f048e3832a 0x2b661928df2953b) (w 0x3b233fc5210cfd 0xc9401d40ed836e 0x6de2ce86408077 0x9ba35dc3170d75))) (q (q (w 0xc5c20d426f88be 0x2b861858dea8837 0x2a72063c60b018d 0x101401d432d865a) (w 0x37a40218b6c8077 0x28dc4b78caa953b 0xbcc688496f99b6 0xf2c6624afb85ee)) (q (w 0xacc3e14b378c7e 0x2d6e2908538967f 0x12d25b5c90318b5 0x25fa16bc2d70c6e) (w 0x11ec63983530006 0x231460283ea92ff 0x2eb62e38470970f 0xe925d9c3851061)))) (q (q (q (w 0x15c4e943a5877a 0x1ffc2e94bb780a6 0x2f862f88ec097b3 0x14b62c9852d0b5d) (w 0x1e4e3c980eb1031 0x6325f8ce3f110d 0xaec41f42318462 0x35641134bff8f1a)) (q (w 0x304674b819c980b 0x313e21a82590bad 0x26aa321c643110d 0x63c7634c9d84ca) (w 0x2cfc3ed4ca9835e 0xf361e688109957 0x333641182b31169 0x102266cc52d15a9))) (q (q (w 0x16c42ce8cef06e2 0x8cc5424ce18b5a 0x2b0c0ce4ce39b36 0x33960e38ee09587) (w 0x217a683c4c310c9 0x34b63eb8d2b8102 0x2102066c1050199 0x33d2697c7a905da)) (q (w 0x341c42a4cf58bee 0x34ce46d867e9a0f 0x354e21b82590ba5 0x63a6abc339030d) (w 0x317c25d4d5980da 0xebc1c64c5f896e 0x1bdc388853c871b 0x32526b4c50d1acf)))))) (q (q (q (q (q (w 0x161c5c3821900e6 0x35ce1c983290b02 0x16062c0822f0b0d 0x11a26bfc3071265) (w 0x395442f4d8188fe 0x145c53a85809b0f 0xb8e2f982e294eb 0x274406081d90bad)) (q (w 0x29741d18475096a 0x4ca2f9ce010862 0x358a6c8c033038a 0x36560cf819b07ea) (w 0x27ea6cbc26d0c9d 0x253e1a389c3129e 0x6de57c81b7065d 0x36962418d19105d))) (q (q (w 0x1b226d3c1ef0ae5 0x17f45e94dad81a2 0x4e413e81329b7f 0x27fe4ff817484fb) (w 0x1ed20bec48902f9 0x33341884dc99b32 0x1f5c0d887b69b97 0x1f6c24487849ba3)) (q (w 0x24045ac893a9bd7 0x2d664fb801c9277 0x15c2193c5b5064d 0x28da1dbc3af076e) (w 0x13926f8ccdb078e 0x2e9431044e58652 0x274c2f8842b0ba6 0x2e961ce83fd1386)))) (q (q (q (w 0x366448c827b0f69 0x103a6f9cd9b0d12 0x352c551440f8a2e 0x13746db4dff884e) (w 0x14b6594852c9b6f 0x1e0a702ce5d0c41 0x20da3c1c1c1037e 0x208270cc8390a1e)) (q (w 0x120c3aa4cc7998e 0x387e38e854e9c3b 0x1bdc2b787111be9 0xce44a683e1192a) (w 0x1a3e347821c9c4b 0x37ca713c13d0495 0xd9c2504df399c6 0x24ac380819707be))) (q (q (w 0xfd4330864519be 0x12861bf89e6832f 0x248201ec2150079 0xf1425849e78eea) (w 0x350c2188409130a 0x38de261830c9c53 0x38e604381070359 0x18c06f8281031d)) (q (w 0xbb43d94e3f8012 0x34344344e4b9152 0x149428f8879112a 0x21b450788a690d3) (w 0x71c05e862090db 0x2cda686c139026e 0x71c3bd4b378bde 0x85409b8139017a))))) (q (q (q (q (w 0xf041de85af0aca 0x270c3bd40bd8646 0x2f453183fb077b 0x189431085c914fe) (w 0xb1408682a91322 0x9e431040bd8652 0xaa400280bd04c2 0x2f618182c5021a)) (q (w 0xdec2ad8d0d0ef5 0x9e413085f1065e 0x1405e86250c42 0xb1408682a91322) (w 0x116c19740bd8606 0x246409b8c6b0c42 0xb140868209131e 0xbc0fe8203004e))) (q (q (w 0x297a010c0bd0042 0x15445fd4027890a 0x129403a8012817b 0x1f8c74f8d370f8a) (w 0x1adc419878d1056 0x199c01082ab0ac2 0x4de18186450cba 0x14a42ab898f14e5)) (q (w 0x1dea0fec35717f6 0x7f605e81fd0112 0x272c04480bd0ef5 0x29fc0fe851506ae) (w 0xc7468b3a83fb 0x3a743f6420394fe 0x2f410180210f36 0xfc463487d684f3)))) (q (q (q (w 0x1e6c440827901da 0x80c181882f0042 0x1d9a05ec0bd03fa 0x2a846af41fd87a6) (w 0x26ea13cc0bd0407 0x16942d7437b804a 0xc0c002826103d2 0x2f4531839d1542)) (q (w 0x14641548bef03fa 0x1574104827906f6 0x2f4531839d0b62 0xc1c0108ea7026e) (w 0x1f140768830817b 0x8405e83070f1a 0x2f63fa8303105e 0x1d542008817105d))) (q (q (w 0x1fd418180211d4e 0x2f675980bd07e2 0x240a09bc2bd1c65 0x82603580a31816) (w 0x4dc10482c1000d 0xcc1838ec70e12 0x4340d78d7f0112 0x8264e18612826f)) (q (w 0x1bc11b83cb031d 0x8de4ca8ed280df 0x3a9a130c11b1401 0x2f242c24137826e) (w 0x3044f842798742 0xe5437742a9818a 0x26442388a8708a6 0x3a1c30884ea857b))))))))) (q (q (q (q (q (q (q (q (w 0x1cc3d642c19302 0x10041bd43fb8662 0x2fd43a385d28a53 0x53c04181ac8b4b) (w 0x315423789fc8b93 0xdc45d68b008c27 0x2ab454085b1065e 0x1d1e2a88cf71be2)) (q (w 0x1eb66898d111901 0x24ea3f6c98f065d 0x264600e891986a6 0x744c88aaf1385) (w 0x11d45ec86209323 0x89a4cac4270be2 0x89e1fc8d85123e 0x17224ddc3251af5))) (q (q (w 0x2ed43f64a738386 0x24d4203435386a6 0x2a3421383528fdb 0xcbc5f0847086a7) (w 0x11c429f8ede926b 0x2abc29f8c4e955f 0xadc4c04aaf88e2 0x225440286571ac2)) (q (w 0x2ed61f88d78975b 0x34ca5e4c6331d05 0x230c138844d06da 0x66c1da89810a16) (w 0x213c4028abd033e 0x2af624982bb0382 0x11341b683f31a65 0x142c461875504e2)))) (q (q (q (w 0x213c4028981185e 0x1e7424982bb0382 0x2af655e879c889b 0x1a525ecc0eb11e1) (w 0x7d450487570662 0x15242a880eb114a 0x209414387d90562 0x1e741818ceb09e6)) (q (w 0x152465c88a48d2b 0x3ac2d88a3708e2 0x13cc21982b10fb2 0x316c1818703104a) (w 0x76a504c4010f82 0x22544028be184da 0x201415b865697df 0x18c0c84c0b912a))) (q (q (w 0x347419180df0752 0x56c26d81b71726 0x5a413182e90f72 0x302c4c082e703b6) (w 0x28c43608bef1176 0x1abc1f883f30d2a 0x337c246849112be 0x218474385a31b86)) (q (w 0x225442788051412 0x22e43ce81c1112e 0x21ca06fcabd1166 0x20f43ce80df004e) (w 0x20418287d8804f 0x13f43ec40df907a 0xdfc23c816101c6 0x1b441ef83dd0662))))) (q (q (q (q (w 0x13cc3ec41618c8a 0x218406f816082d3 0x13fc439883d1412 0x22e43ce81c10eba) (w 0x37e01384bd157a 0x22544278bad1b29 0x13b441241618382 0x2184504830310e6)) (q (w 0x1ee4678840d02c2 0x1ba445c84bd11ce 0x5860e086450e02 0xf7e6fe8af30775) (w 0x13b617b859f0c81 0x20941828eed0fb1 0x13b4650855d0586 0x22ec5c283df10c2))) (q (q (w 0x70441e88b902c2 0x1e7401380df097a 0xc0c41e4027957a 0x9c45940df904a) (w 0x218411c80da804f 0x98c13383df0526 0x234c4d982ef1172 0x158435486f71302)) (q (w 0x17642c48591115a 0x201417c8acb0c82 0x13143dc84bd112a 0xac445984c31176) (w 0xa4a0b0c83d0382 0x229432b81f504ce 0xfc41f98a370d86 0x22e424684910cb2)))) (q (q (q (w 0x3a1c37b8cdf1302 0x22544278805089a 0x1e740e082b11166 0x1d3c17585e88587) (w 0xeec45d85891ac2 0x260445c848d0376 0x22544028c2f1d0e 0x21840e082b11166)) (q (w 0x1e7444181610586 0x1b0a013c0df004e 0x3a1c3aa84bf07ea 0x191438085a11462) (w 0x9e013877c82c3 0x51437880b50945 0x20f2161c6450dea 0x1d427d87b919e2))) (q (q (w 0x108c36e86e10002 0x4c442788051106 0x3b6c45643df881a 0x6746dc85af0476) (w 0xf7c261849d1176 0x61c07980f9088e 0x1c84374865d08d6 0xcc41f5837f0cc2)) (q (w 0x1c040cf84bd07da 0xeaa1efc1310c8a 0x71c2ce80a700c6 0x22ec3dc8db90b5e) (w 0xfac24c84c3098a 0xcba226c0270802 0xe44246c703146a 0xd1c22688830f82)))))) (q (q (q (q (q (w 0x67c1ef887306aa 0x19143808131112e 0x100401383ed07d6 0xd1c24643df9166) (w 0xd56013889706aa 0xd842a480211a61 0x28dc2d88c75114a 0xd5443984831172)) (q (w 0x1f0413b8391115a 0x9c1f6833107d6 0x15f417240218802 0xeac178824f0b5e) (w 0x1b403187031942 0x2a40538033006e 0x50c3dc81c71b8a 0x11340f3883d027a))) (q (q (w 0xdfc1ef80211106 0x191437a802707d6 0x22cc20086f70e22 0xaac54f86c88043) (w 0x344099809b012e 0x313441e87b9038e 0x1c0c322865d004e 0x129407180850112)) (q (w 0xd56098802100e6 0x1ac404b8b5d0315 0xf7e0e380d10266 0xba4181855f0c9d) (w 0x113644a884f100a 0x32140dd8d0f1c9d 0xcbc274803b0606 0x12ec0b889e107ca)))) (q (q (q (w 0x26c06a80bf01a6 0x20f42268d830556 0x220c1ef87b90282 0xf4c013889706aa) (w 0x21404487031166 0x67409e84a501c6 0x1974098802100e6 0xaac54f40218c8a)) (q (w 0x3282044c135031a 0xcbc014806b0076 0xcc20180a90156 0x1a2014c1c7112e) (w 0xcbc650806f030a 0x15402b8039006e 0x1c0c03180a70156 0x36406b8cef0052))) (q (q (w 0xa60e3889701a2 0x35846aa84430d85 0x65c45d82e707e6 0x2d7457c898119be) (w 0x4d404482ab097a 0x225c0e380290d62 0x13f407188b3004e 0x4f444a8805109e)) (q (w 0x844308081033a 0x9e322865d0262 0x198c06782e900c1 0x191c36184cf03b6) (w 0x6c1f98d1b0ca6 0x2043ac83dd06ca 0x23d2014c1410162 0x9b417686310896))))) (q (q (q (q (w 0x8fc2b7853c80c3 0x1bc0fa80de80df 0x3b946e988ad114a 0xf5403088bb12b2) (w 0x3a1c66f819707e6 0xa41bf84b7097a 0x9c3dc81431106 0x20427e819d027a)) (q (w 0x257c357802110c2 0x19743688711127e 0x19842d18dc30ce2 0x213c40286450dee) (w 0x22cc0988897112a 0x12f458f83dc8043 0x9e25d84b506fe 0xdfc37d83830961))) (q (q (w 0x4f40ce86d30ce6 0x843be4027804e 0xa61bf8a408043 0xa5a010c02102d1) (w 0x12244c34061856a 0x22664289d880df 0x68204dcee50ee9 0x23da067c41901e6)) (q (w 0x104c2d840d3897a 0x37e6b08b3881ab 0x23d2098c36d0cfd 0x185c1b5848b04e2) (w 0x1bdc46983111186 0x36e20b4cdc30d5e 0xd244bb41858136 0x6862448282832f)))) (q (q (q (w 0x17121aacdfb0601 0x191c3468245082a 0x163c39487230e4a 0x8fc1b480450032) (w 0x23e42b0865f190e 0xecc2d1872f0cc2 0x5d2122c50f024e 0xc944a74383953a)) (q (w 0xf7e24f83dc87ab 0x821f2c7ff0c49 0x332446044159966 0x117423684810a06) (w 0x191437486d10672 0x12fc26087ee8897 0x39cc1828ea8889b 0x123671f8a8a8913))) (q (q (w 0x82248c30f052d 0x2654197449d966e 0xcbc1a3835a897f 0x323c01044f39206) (w 0x140e52d802089f7 0x157e3cd80ef1045 0xc8c2ce89610b5d 0x175e2eb80208b1f)) (q (w 0x159c19283730411 0x16bc583896086e7 0x14342de85d68acf 0x2ad444245bd881a) (w 0x2fb401045e9915e 0x92e040824a8c63 0x7340e781cb0d21 0x19c631485708cc7))))))) (q (q (q (q (q (q (w 0x28b2067c145019d 0x3a3a2fccb0d0bf2 0x82348c39f16ba 0x2e24312469592d2) (w 0x16a62d487da8d93 0x82218c4310041 0x944010424d849a 0x94e129802084a3)) (q (w 0x822fbc5f70041 0x173c01045d18ba2 0x174e2e980208b9f 0x8228bc5170041) (w 0x16d428a46d39226 0x171e2e380208a2b 0x10fa12fc5b504bd 0x17bc010443f8b6a))) (q (q (w 0x17d62fa80208bdf 0x82213c4270041 0x10bc010442b8856 0x10f62da843c885f) (w 0x82220c5b50881 0x10d40104437886e 0x9762da825c886b 0x822f8c5f10041)) (q (w 0x95c010425984b2 0x1b864fb802084af 0x146a381c5b50e3d 0x16d4508451b8b6a) (w 0x1c9650d80208e3f 0x823aeca8f0041 0x2c340104775950a 0x1e762da8aee8efb)))) (q (q (q (w 0x823dcc5b515f9 0x2c4c01047d9955a 0x201658180208fff 0x82412c8d90041) (w 0x2864010483d9532 0x21865518020909f 0x82439ca9b0041 0x16d45bd488397be)) (q (w 0xa861508020912b 0x8244bcb0f0041 0x16d45ab48a5917e 0x22ce5d78020915b) (w 0x8245ccbdb0041 0x2f9401048bb971a 0x23662da8bc6917f 0x8247acc130041))) (q (q (w 0x2dfc01042db85b6 0x253e5d380209227 0x824b0cb790041 0x31240104969993e) (w 0x26564f18020930f 0x281a4d9cc470041 0x16d45c149e38b6a 0x259e4b3802093ef)) (q (w 0x82503cad30041 0x34640104a0994f6 0x286668b80209423 0x8250dc5b51a1d) (w 0x2c5c0104a5b998a 0x5ce2da817294f7 0x82542cba90041 0x342c01049fd93fa))))) (q (q (q (q (w 0x2a666a18020951f 0x8250aca150041 0x366c0104a9b9a9a 0x1a263448020953b) (w 0x8253cca790041 0x36ac0104aa39b1a 0x2ad66b88020955b 0x82302c5b50c09)) (q (w 0x16d464b4a2d945a 0xcb61968020957b 0x824eac9d50041 0x1fec0104ad39742) (w 0x1c362da870c8ff7 0x82541c5b51505 0x16d455d47e78fce 0x1f462da87d09577))) (q (q (w 0x820d3c5b5034d 0x3b7c010401d803a 0x2bce67e802095df 0x8257ece010041) (w 0xa940104b0398f2 0x2c1e6a08020854b 0x2882586cdf90041 0x2ee40104a218b6a)) (q (w 0x10e62da8438961f 0x82403c8070041 0x25ac0104a3d947a 0x181e2da860692d7) (w 0x82589ccb50041 0xafc01045cb8b96 0x25be4b78020857f 0x26b243ac5b510e9)))) (q (q (q (w 0x14ac01049ad8b6a 0x249e2da89268a57 0x82435c5b510d5 0x16d462f4b1797ba) (w 0x2cde6718020963f 0x823dac7b50041 0x17cc0104b399b92 0x2d5e5ac80208be7)) (q (w 0x8253aca750041 0xb8c0104b5999ea 0x2de66cc802085c7 0x825bdcda50041) (w 0x313c0104b7f974a 0x2e166a980209707 0x824c8c9910041 0x103c0104b899b6e))) (q (q (w 0x16962d28020881f 0x21a249ac9350041 0x184c01048698b6a 0xd4e1a980208c27) (w 0x825c6cdf30041 0x26240104b939bfe 0x2e8671480209313 0x82065c5b50195)) (q (w 0x381401045b58e8e 0x26ee4dd80208e8f 0x82557caaf0041 0x3aac0104ba59b7a) (w 0x12fe25f8020974f 0x825d4ce470041 0x78c4cf40218bf2 0x267e15889808bf3)))))) (q (q (q (q (q (w 0x2962355c0590d55 0x7b4320863f0b3a 0x19842878d7483db 0x2eb6241888494b3) (w 0x36e41680db1061 0xafe15f851914f1 0x29e641c82d9106d 0x20424d4c0731351)) (q (w 0x2ebe41c88371cd6 0x3a1a5dcc4bd1d0d 0x13147434bc79982 0x6740228c1697b7) (w 0xd942268647028e 0x3cc07c87551d0e 0x191437a865d1b7e 0x2f7e0e0878a97bb))) (q (q (w 0x33942e4890f0fc1 0x1f825f2c0390216 0x17262e486b101a2 0x187463586370655) (w 0xfc41bb830d104e 0x2b3c04180630146 0xe425e8c230b92 0x207457c8be50062)) (q (w 0x41c0bd86b08657 0x207457c832b1c72 0x28c0318ace82f7 0x5ec39d432b835a) (w 0x2f7c0df87a70ed2 0x320c3f0417b835e 0x26404180871846 0x36422e4c0a10133)))) (q (q (q (w 0x2b3c0d68c2302ee 0x26604c85c900c6 0x308c0bb8acf1b21 0x264051832b00c6) (w 0x1f8406881328133 0x2640418087159e 0x38ac71a8c3c8133 0x26401980371846)) (q (w 0x2660bd81af0e76 0x264051c1bf0f4d 0x4d204cc76917be 0x21c3f0417b88b2) (w 0x116639d832b8106 0x3440bb8e390fc1 0x18c0d78acf0266 0x2820bbc73b0146))) (q (q (w 0x6bc39d8acf0106 0x5dc05045c982ee 0x4cc0688459035e 0x5de05181af0b92) (w 0x1cec195810118c5 0x28c0d781e9059a 0xcac080813488b3 0x35c762827b0e76)) (q (w 0x28c0d78459187a 0x1164611873a88b3 0x25c01b80330146 0x16bc411445982ee) (w 0xb1c09a45c98466 0x34476285c9187a 0x1cec1958c230202 0xcc05181af08b2))))) (q (q (q (q (w 0x5dc04b809d006e 0xcbc1e280a6813b 0x20742e985a50be2 0x1b945e9432b97ea) (w 0x18844138c27138a 0x206465b832b13c6 0x2a2c03184bd16ba 0x42c56781010062)) (q (w 0x6b4071812f0252 0xb9c6f1873b1846 0x26441481af103a 0xdc01980390146) (w 0x2b3a04cc09d02ee 0x308c0d681291ada 0x5dc01980a3035e 0x1da439d8099013a))) (q (q (w 0x4f4378409997be 0x28e2618cde813b 0x40659b8c8514b5 0x4a60f58cdd12b1) (w 0x382a097c3f10619 0x33bc5c8864d05ce 0x19040f582891636 0x1adc2cf88730252)) (q (w 0x167c0f581010ac2 0x337c1f88c8c8203 0x167c0f584bd12b2 0x5de20285b28253) (w 0x156c0bb864d0251 0x136c2cf81eb12b2 0x260414585c08253 0x20dc41c8e19190e)))) (q (q (q (w 0x193437b82d10e22 0x15242ec8b9116e2 0x37ec116851b139e 0x13b42cf864105ce) (w 0x4a45d185fb0202 0x2602094c59f0b5a 0xa243d483cd037e 0x286c17e82f705ce)) (q (w 0x142a080c1010252 0x2f3a094c83f1b46 0x167c50d879d05fa 0x6fc3dd422d864a) (w 0x2e8c25e830c8517 0xa7414585af07e2 0x176414480310b3e 0x4a6080822d0252))) (q (q (w 0x5ca116c2fd1435 0x4a414ec1e905ee 0x167c2b341298b3e 0x30c0bd8782861b) (w 0x18ec22885a50ba6 0x19342d78cef0bea 0xc3417b82fd059a 0x78c0f482890252)) (q (w 0x4a60d7859f03d6 0x33bc08581af18cd 0x193476385af0f06 0xb3417e859f03d6) (w 0xc3414481e303d2 0xacc14541298252 0x4a6186812905fa 0xc140bdc1bf0f51)))))))) (q (q (q (q (q (q (q (w 0x156c0bb428b9d8e 0x5dc57c8b9082ef 0x1daa166c59f03d6 0xa2c1668933060a) (w 0x78c69441298252 0x7ac6798af88517 0x12f466f432b9722 0x4a419583f1080b)) (q (w 0x2c1457f432b9722 0x8b6195822c88b3 0x2792195c32b0955 0x2e240f581b7120e) (w 0xbf42cf8641097a 0x8b611681290656 0xcae41f8da3178d 0x1eea2d2c0fb0de1))) (q (q (w 0x16ce66f8e1d1d46 0x1cdc38e8a550bd9 0x172615686830cae 0x17244c082e70acd) (w 0x167c31388330fc6 0x1bdc16887110252 0x2d6c0fa8ddc8bdb 0x90c37b871103ea)) (q (w 0x18f42ec85c1039e 0xb442cf85ed05ee 0x1c456a45ed8dee 0xbdc18646379212) (w 0x182c2f68e1905ef 0xc36080851b0c6e 0x286c14e83cd153d 0x20da2f6c59f053b)))) (q (q (q (w 0xa242f6830d05ee 0x336c6ef42f78252 0x2f3c320430d9302 0x15446fd851513ce) (w 0xa2e2cf81eb0516 0x17b630b88d50621 0xa2417b828b0539 0x8b409481010b3e)) (q (w 0xa7615985ec8517 0x2cdc25e89070b5d 0x3a8c18642f78b3e 0x4041448cdf053a) (w 0x16b42a4822d0252 0x167c25585af07e2 0x115c75784e2853b 0xbdc14e430d8c7a))) (q (q (w 0x16ca14ec28b0252 0x264401883f10252 0x18ec11685af0956 0x17640f581010b3e) (w 0x7ae144828b053a 0x7aa14ec6fb08cd 0x4a6145812905ee 0x8b432081010619)) (q (w 0x4a62cf812905ce 0x6c60d881430495 0xe40d78dc71285 0x105c12985d283d7) (w 0x164431a8e8b081a 0x136c72284bd03d6 0x2be401c8ee11632 0x39cc0d789330e12))))) (q (q (q (q (w 0x264c1b985b083d7 0x16442cf800d14ee 0xe426e8cef09b6 0x6bc1dd8af91c7a) (w 0x7ac73989330e12 0x8b603580aa83d7 0x7ac1168b8f0019 0x39cc57c8cef0072)) (q (w 0x13740d789330e12 0x30b404a41eb9d8e 0x2a40c180631692 0x39cc67780390156) (w 0xcbc0f581af1266 0x3b1c26e84df0372 0x10fc23a41838e12 0x8b60df87b283d7))) (q (q (w 0x2852145c9530301 0x30e4a785030186 0x15c02880a50ed1 0x284445287e106ea) (w 0x1b840b8832f1532 0x140c12c84310e4a 0xbde40e85190186 0x30c28185cb1431)) (q (w 0x1f8469082f6861b 0x10c40b88a111606 0x2074061850304b2 0x59450889b285ef) (w 0x213c17b43738186 0x285217bc30d06e6 0x16c50887e10182 0xc362188afd096a)))) (q (q (q (w 0x57c1f884f10f85 0xaa409e87e11896 0x264546851913e2 0xc3425e82f70862) (w 0xaa650a80e31422 0x3043f08d211021 0x3062188a151422 0x1f0a186c6551461)) (q (w 0xe8c0ec811311ae 0x26406086e106fe 0x22941988a1105ee 0xaa440a8a1501c6) (w 0x2a541bf88d68183 0xc144f787c30fc2 0x10c404c80c11022 0x38c45283311422))) (q (q (w 0x3061548815142a 0x16444398459065d 0x295a154c5171652 0x17bc49242f78a1a) (w 0x188455f846686e7 0x116625e85af07e2 0xd6a255c71b1641 0x345425544df8662)) (q (w 0x209c409881b1aba 0x97613a825c8957 0x66a271c2c71589 0xacc18844f192ba) (w 0x11de23b86448b67 0x172e40c8e7d052d 0x17b6414876f0f41 0x3b3a31ac32715d1)))))) (q (q (q (q (q (w 0x37aa31bc933010a 0x1a0e36f8109017a 0x11b41988c5314e1 0x1f2c20686f712a2) (w 0x42608480e30ec6 0x1a0c2fec5fd08d1 0x103407181091566 0x17f2084c7cb018a)) (q (w 0x1a0e3e587db0906 0x29c2372c7ed08cd 0x1b7c23787630802 0x1f5c06281090fea) (w 0x1c264818a708213 0x32241ea89050ddd 0x1c26644870887ab 0xfa6042890307d1))) (q (q (w 0x34d239dc1b50949 0x42408880e31ce6 0xc0c3b5479d87de 0x249c51583528fdb) (w 0xa9c43a815d0a5e 0x3141f68903084e 0x1fb404282a30fea 0x576644879d073e)) (q (w 0x1292151ce970de1 0xc0c3f242a79ade 0x57606287f502ba 0x20bc37b89511b01) (w 0x47c05e830306a7 0x574062840d01c6 0x114c2b28a60823f 0x240c20083ff1c86)))) (q (q (q (w 0x254400783ed08d2 0x103425286f700e6 0x32240f081df03ba 0x38c08f810d0d72) (w 0x47e0ae8109018a 0xc0c05e840d06a5 0xcba1a9c54703b2 0x263c28a8a2b0856)) (q (w 0x942a389cb06f6 0x4341a945659912 0x38c08f854703b2 0x6e460e815d018a) (w 0x18dc1f7410d8212 0x62a08fc003073e 0x18dc499806309ce 0xd4e76381af0006))) (q (q (w 0x1ae6028805b0315 0x32dc21d845506a5 0x2740c5411f823e 0x2763b581c700c6) (w 0xa8a1a9cd3507dd 0x10ec22a8303013a 0x2acc08f80e3196e 0x314084815d021a)) (q (w 0xa8e64483e8813b 0x47c1a9c0e306a5 0xe7c0ae80c50212 0x11da04ec10d013a) (w 0xc0c4178331081a 0x27604e846f01c6 0x1de2084c1c71445 0x4363b487771cd6))))) (q (q (q (q (w 0x1c0c37b871113e6 0x48c01680251396 0x283208fc09d018a 0x1c0c192811f0802) (w 0x314091837b087a 0x240c1de411f813a 0x48c1bd811f0856 0x47e644809d018a)) (q (w 0x11a20aecdef1179 0xfa632286e91ca2 0x48c1bd842b0779 0xef6644809d018a) (w 0x1e766e186af1c15 0x1b2a3f6cac905ce 0x11a4287815d0ce2 0x1bec374871310da))) (q (q (w 0x1e746e186450b46 0x38c1de843d0fda 0xdec1f88031081a 0xb41f784af06fe) (w 0x2740628123004a 0x11a20aec933023e 0x22bc24183bd89e2 0x1034071893302ba)) (q (w 0x9401689cb0062 0x314091837b07e2 0xfa20aec11f013a 0x38c08f815d0802) (w 0x48c1bd8031081a 0xac2b2809d018a 0x2740628123005a 0x48c205837a823f)))) (q (q (q (w 0x10ec1948325013a 0x119a0aec0c5023e 0x370c37d83e99c26 0xdec1f889330817) (w 0x10ec229815d13b2 0x314091811f196e 0xb431c415d813a 0xdfc3724639804a)) (q (w 0xb41bd83ef07e2 0x57431c4671804a 0x10ec194809d0246 0x1a0a0aec0c5023e) (w 0x1f3451387dd171a 0x3104234463981c6 0x226443346838906 0x13040a381451012))) (q (q (w 0x23a420384a30906 0x191437486f508d2 0xdfc31c801101c6 0xc4012802d07de) (w 0x2e34206809d0246 0x31408f8cb70882 0x1b9434188848dcb 0xdfc31c80e3171a)) (q (w 0xfc4012802d07de 0x47c65b844106f6 0x27406281230062 0x38dc45b4639881a) (w 0x28340188881116a 0xfc41d584150c72 0xac001837b07de 0xc942208025005a))))))) (q (q (q (w 0x14a421d84530652 0x314091811f02ba 0x1ed42b1411f813a 0xe41be8937139e) (w 0x7841bf832f144e 0x7540ee81d903be 0xf9c5f3811d0fe6 0x240c5b5891914e2)) (q (w 0x11bc04e80c5081a 0x576644811f084e 0x2441bec3d50ef5 0x43c0ae846f084e) (w 0xe840074529823e 0x314087852907de 0x14a60ae811f08de 0xb3c10b8cbb000d))) (q (q (w 0x322427d883b1536 0x1e0426186708ac7 0x1a0e73f86398ee2 0xb3c10b8afb0c79) (w 0x158c41d85c70af2 0x574206868312d6 0x270c1f7802b003e 0x944c7832f06ee)) (w 0x474480842708de 0x47c062809d0a52 0x1f9912 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80274013634694),(9,29233222134314316329596796922178171858345584148490),(14,995415378846400626),(15,71032435633148932811579506),(16,623996741871657937073822146674),(19,66196436616743308373516302),(20,1558357079889764378),(24,14362787926),(26,15052993573043837698114),(29,8892249488366194991249),(30,128102769434758),(31,50780788066544879878111366),(48,11437526291493953937430),(50,6383294109016499798155),(52,72845898136035275971076235),(55,12618117929805699014681),(56,139104932995279),(68,76473561187229983676522685),(73,510079659085119510680716787846),(76,12214255649),(77,9335137998015148204220),(78,950373333110866071),(81,68725584298016),(87,563016481593196636),(94,136903090692231),(96,986406528108871734),(97,8338914727845095194738),(99,126456119214201),(100,121510397894811),(101,950359589014364275),(102,64987511238522682488291475),(103,856757880895007686586643243027),(105,9334597487985141678112),(106,8892375605650315198670),(109,8043708259922432843818),(111,123617277286604794686095392),(112,64078972100324597892792456),(116,1012654900665982928595003260938),(118,50033617788953),(128,1139543211574140983),(132,66496713050082214595928203),(134,108207494967663786724319336),(143,963886332626845847),(146,66499000698567076326113426),(147,58830449360938),(148,139104395567159),(149,4464634533977927385120),(151,114907086028887),(152,472934041403162658),(155,113811735502881),(164,163418362162067680691423887366),(165,10404369009578076233738),(176,123314123359377918959812633),(180,2454429083796157685610326060711968),(181,10201727009),(183,68457777383735339923533166140278956061),(184,120410617782426),(185,9335169523759611019379),(186,1288047087694594070),(187,1121528814205739153),(189,12483526689),(190,15201202598604196995097),(191,7674696801314141225096),(192,1288047087694561294),(193,1139543211708235809),(194,1139543212648333500),(195,1540279456911474758),(201,1445673074652561430),(203,1085494517682487497),(205,193519952724000),(206,1288047087694594062),(207,193520221224992),(208,544983388365463574),(209,1139531115805270173),(211,8080637788417044865139),(216,50033080918045),(217,34760307072599182939512861),(219,76473450448206100000374941),(221,139104932995150),(222,963870386017198219),(228,856725236946700783730016108570),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(237,222108060123170),(238,92918531571846),(239,95117554827398),(240,99515601338502),(243,1558296054712582170),(245,8043748806615549231219),(246,9335137989766931775669),(247,563016481727365219),(253,1324114369164140550),(254,1139547611097325726),(257,616566985831239838194300747983),(258,100066833784966),(259,68724845707293),(260,72846414734948479882879174),(261,126456052375686),(262,1040418382992457758),(265,950359037580492934),(270,163834346430474),(275,8892389103253648261258),(276,128655344107691),(277,708174244735740890132368318489),(278,126454307012641),(279,130304208887976),(280,623988277582909994478114914452),(283,8707921659766699933834),(290,168799163856272483143475468785030770507810),(292,1378131176279400466),(293,43432857034778),(294,100617462112370),(296,102816485367922),(297,99517816004722),(298,1558296054712647706),(299,100617327632498),(300,102816350888050),(301,837769598330101906),(302,851282596369686643),(303,819754100241612915),(304,968389382498607239),(310,14020966716625668972576),(311,846816880043695580120248672326),(315,1058466322915647630),(316,1062978718636040331),(318,815239503753166984),(321,48384350666774),(323,1121523862779265176),(325,26599578134303431016497166),(333,102266997989522),(334,226505569992736),(336,1121528814138876018),(337,7822351843439678726283),(338,127243907139973097386860582),(339,7674777888639838052374),(340,76473450479741744631734386),(343,15089981642828732096546),(350,616568195162869804197345689739),(351,9187564044872695849074),(352,4612231004565942009888),(353,409868250168680467),(358,9335174030107010637969),(360,3449203),(363,9335156003616356540603),(364,517972787932479526),(365,9335070435223637811314),(369,1121525514999603314),(375,4575242923781300437020),(379,13208990287238907355206),(383,12483543073),(390,2028461336664185536115473586929670),(400,14499591248083033849922),(403,1135044011469906035),(405,9150566962938932068384),(406,1121528264047370354),(409,391856603189739542),(413,103375480398456633684475911),(416,12027664488512367419398),(417,12027736546106405347334),(418,12027736550504451858438),(421,1085481323139833991),(424,9150548930945954291766),(425,7637861882502268059679),(426,76171514199764861837590708),(429,936862535235395729),(441,1139547611097276530),(444,128657693171867),(445,114363102060679),(446,7933054828628851949707),(449,3189129079498663876464937027514075718432735238),(454,262473514573408822846990909450),(455,31243321878943707634555287773012210295862385197087),(466,1053962173599563979),(475,1630361895557537869),(477,132506990534801),(478,3247018815225808027670),(481,7564079388915934544008),(486,136351925583929),(490,8892299034010014236811),(493,1040449725516931207),(494,1504246261309063182),(495,100948737442090797922213902),(496,1504245711217672206),(498,1121523863047790743),(500,12987642854854053462048),(509,60149335686491133622616095),(513,8892253969423082332296),(514,14831714336),(515,1558296054712647754),(517,1135026962529124384),(519,1058472916428152946),(521,8560329705974331482318),(522,1058472919313989746),(525,2332724718724998253256490438705158),(527,12470404365078758055954),(528,12470512451469814947858),(529,12470512453668838203410),(531,118211795902578),(533,120410819158130),(535,117112149532786),(536,120410953375858),(538,118211661160562),(539,120410684416114),(540,69521278363136448215449715),(542,963886882650996851),(543,981901281160478835),(544,981902380672106611),(549,2089335804690251615226250368565254),(550,14315123812294747291714),(551,264946977058585738679398121486),(556,75264635367615903786565664),(558,463919145969901590),(563,193520221159456),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(569,968389381894381715),(571,47834259308566),(573,8523413693780991590534),(575,136353804386393),(579,8670960626971792859293),(580,1245217),(582,4462655047742924050855373231497355),(584,1396146123605024790),(587,2434136767347830231678982132613144),(589,1085496716705276043),(590,1139547608681250930),(592,1630433370859987042),(593,1558295504352788506),(594,17594266599438),(595,16926990841650492131688462),(597,62478746290120709115696003224871436342),(598,128103306305670),(604,4206308037359239970839),(607,75264044954694361174982770),(611,13208954238642357321766),(615,15052993575241854238749),(623,936862532618035271),(625,9187316319954417287321),(626,75264524660125465249964237),(627,932353984919879819),(629,68727262109756),(630,1139543211641364653),(631,50583642456090),(632,188572150399008),(633,68916704772862492212977809),(634,57491443542417847953778846112267059206),(635,702641815480746017),(636,12322888959833657655327),(637,9335174026812032729202),(638,43432857034774),(641,1017933926738837618),(642,37782916774058281973399612),(643,563016481593032760),(644,30790016974870),(645,66528238829624),(648,194620672491619),(649,194621209395299),(650,15705333875),(651,129208120270962),(652,15705358563),(653,15436898419),(654,8080385559347973898273),(659,8634058098081557733406),(661,1139531116543623282),(662,1085496717980844237),(678,197919140266056),(679,197920146923592),(684,131956831862823),(687,1080963976328306711),(688,432),(690,571994494623927941041799487623),(691,139104396083388),(692,1117024664621220021),(704,1058470170803470504),(710,490950638600355874),(711,139104395829436),(717,1058458625931436205),(720,1585317101915709472),(721,416),(722,391843406298734618),(723,1135039063399170220),(724,1116979579207753758),(725,103367400792108542871592982),(729,1441218405239021600),(730,1121528813870309490),(731,76473450479740094760231119),(734,97863179329587),(737,13651558952244345192471),(739,134705409843314),(740,503677388511116232133760281814015020556322),(741,93699794620288599509483542),(742,8486213926214160539698),(743,134155586912370),(744,134155586650226),(745,134154512908402),(746,156547503123609431374476603121202731696160),(747,124258908258418),(750,1035945575932190859),(756,74962034874184199735730190),(757,1139543212648104124),(758,93701048998885614040694806),(759,139104933027954),(760,136905641074802),(761,1058466873409724530),(762,139104664330354),(763,139104664068210),(764,1135039612953501865),(766,48384350765078),(769,76171477306278366437277864),(770,9150688560678224183411),(771,1135041810433212531),(772,1135043461982617780),(777,4685796232327918672635962653196402),(783,1121530463137374361),(792,118207567519858),(793,8670996659618042208395),(794,623997044324473768516387455091),(795,7637663695530825400353),(796,623987673894632825072564977696),(801,9298212975317508284491),(802,428),(803,14351864145614343323654),(804,8486466158039661658246),(805,14499438098204019736582),(806,10470162465),(807,213311967100962),(808,4206308042307042295826),(809,14942159955973048975366),(810,15089733908562725388294),(811,224856839192610),(812,3449143),(813,136350046027809),(814,3514655),(815,3547439),(816,424),(817,30238918754318),(819,3514649),(820,3547417),(821,1612413468081176614),(822,3350811),(823,35063091961364546388115530),(824,62567482689803853413105696),(825,3383583),(829,12323393397626606575630),(830,3547423),(831,472934040799182882),(832,136905573703833),(834,3187043),(835,3186983),(836,139104932528242),(837,3186987),(838,14647165200672710262850),(839,222108462702602),(840,68916852337807882366197899),(841,963883580156223566),(842,1062978720179241074),(843,3186995),(846,3350835),(847,3383607),(849,7674777888648294695046),(852,3547447),(853,8117414163180929843339),(854,120410617757789),(856,7416298266895443984529),(857,1058466322848489614),(858,359),(859,3547457),(860,8117481711128026448011),(861,2028471242300489109506482273075206),(862,3285329),(863,3318099),(864,14942313105852063088706),(865,15052993570294320398402),(867,163424407602926079720237907974),(868,13208990254245236752422),(869,63779392733266),(870,1589814654229069838),(871,8296332496021207130562548075782162),(872,3514703),(873,842271545871089778),(874,16175169617),(876,846853145309220565352855535686),(877,3187027),(879,711649014735487006),(880,986406529451376754),(881,3383639),(883,34760011924706101771370518),(884,3514711),(886,71032804604059206840443037),(887,8892357580805170086086),(888,17594266632214),(889,64985297241889629805297678),(890,3514715),(891,420),(892,1035908187906162790),(896,3514721),(897,1103499570611110003),(899,131951194357894),(900,954876933744763019),(902,76473708761182573218447475),(903,3383655),(904,3449191),(905,3416427),(906,287),(911,1135044010866016371),(912,3481963),(914,1017933926604423282),(916,558506282278354978),(917,1116972981198831736),(918,409871001766641678),(919,3416435),(920,70730204160228680669446282),(921,1504253408134668358),(922,409845160357371918),(924,297140974714950986839901093940),(925,17044108132366),(926,1053941280395296874),(928,75264524642054433703165984),(929,1040449725315760270),(930,1049465171444646094),(931,9187577551273732784242),(932,10551929453568162258970),(934,563016481593065532),(935,68727262249052),(936,562999986569347103),(937,3416411),(938,5906235424),(939,23878351220444054044270614),(940,1504245711217672223),(941,4243215057748501389391),(942,9298276030116244635762),(944,86871888756769),(947,9335174030109292347470),(951,1396146123604959254),(954,1139547610761887858),(958,623996741871657937073956601970),(961,10470228001),(964,684627416971264024),(968,120402764980251),(969,8043600154838469697559),(978,27506272499040244306853919),(982,75264524642111064458494120),(984,9335156015712461103312),(988,981902930495455347),(992,1085487920612253835),(1000,71032472508611135775236211),(1004,1121528813870293106),(1008,819735405792378934),(1010,102264380407942),(1011,74962293205176722878677106),(1013,927840490828922958),(1015,14315123807345938333762),(1017,981864992377716826),(1018,118211393020039),(1019,128107534688406),(1021,1139528917520367730),(1023,1139534964968824946),(1025,1026919683100868776),(1026,8892389116448459006066),(1027,76473745587107379573063794),(1029,132505983910093),(1031,1135006073687965820),(1035,83572548116567),(1042,1058473471284658290),(1050,1139542659805175976),(1054,9335020892325443477618),(1061,4464634540574997348384),(1062,136905372786869),(1063,124259646742642),(1065,8080367507011749019670),(1068,63779392602162),(1072,124259109585010),(1076,1666451723256750181),(1077,1103501769634365555),(1081,1139540462795399282),(1082,9187460449436949430387),(1083,1062978718434410635),(1085,50032946708506),(1089,1121520566459342962),(1093,1035926881885814886),(1095,1585335794216992797),(1097,131953476337832),(1098,76171514199764864455123059),(1099,1062978720179503218),(1101,1116991675178483832),(1103,1058470171944542378),(1106,120410953269362),(1110,579422437386274564424498511987),(1113,626472924403031014418811519090),(1116,118209782112370),(1117,136901480063090),(1119,986399381619105906),(1120,1504246261309063238),(1121,66527433523256),(1122,113813011112078),(1123,14430126151),(1124,2941249),(1125,2629919),(1126,136355549216857),(1127,1058459725644046478),(1128,2941215),(1129,3449209),(1131,2914918868503589281814),(1132,981902930159935603),(1133,299613227610234533880162320418),(1134,927843779967442966),(1135,57181517660198),(1136,2892063),(1137,10552465453941830967318),(1138,4612167953620597465117),(1139,68725382578205),(1141,1032479775976032704315389599826),(1142,37783396492987540009615392),(1143,1058472916629209118),(1144,1288072926284996630),(1145,66196141802109452939427862),(1146,986406529787306098),(1147,9335043359741414146080),(1148,3481959),(1149,76171514199766513923932342),(1150,8117409652433872838689),(1151,1058466873409683663),(1152,118211460325511),(1153,1026937277300465809),(1155,14026506272),(1157,2482463),(1158,114363101986887),(1159,118210990121095),(1160,990912328974876819),(1161,990912325082046578),(1162,8043712770668483002454),(1163,1396182408629731366),(1165,118211527385238),(1166,72846267160992591470190726),(1167,132506923434157),(1168,1139543212648366288),(1169,9298140884735168348190),(1172,2892097),(1173,3481935),(1174,963870386419859479),(1175,1292580927314640918),(1176,86322065752154),(1177,10604380193),(1178,616563963442885808728456102002),(1179,1134987379708313724),(1180,837756952402681990),(1181,1040449725382910150),(1182,1139531116141191322),(1183,3481903),(1184,199018785882147),(1186,69823878784447326914224270),(1187,36574286156372784414244886),(1188,11843201539279130247199),(1189,1292563332980850710),(1190,335),(1192,3449175),(1194,927841589400092687),(1195,2547999),(1196,1139536064883155144),(1197,1117010367546597430),(1199,3416445),(1200,1017933926738862194),(1201,31133529501157608485175306),(1202,120410952876179),(1203,1139547610090455154),(1204,9187577556224219463794),(1205,139104932921458),(1206,1589849285690908694),(1207,76171514199766513923268722),(1208,139104395854029),(1209,1053963273782313099),(1210,8486484121853924925523),(1211,1085481323207401670),(1212,1062978719843827884),(1213,8633787858466026315806),(1214,9335174030106943537182),(1215,1040455773166624950),(1216,4026990624),(1217,1630362445917470759),(1218,941365585442832528),(1219,1121520564580032626),(1220,118211795402866),(1221,118211795673235),(1222,8892371089404626256054),(1223,113813212414094),(1224,72846304054485687295729778),(1226,76472970792323388858908786),(1227,1135039063399211180),(1228,131955691233424),(1229,1040445877024596103),(1230,770203506942501000),(1231,32989040082969),(1232,136351858475181),(1233,8634062630277010899082),(1234,1035947773277192231),(1235,7674750867052342616200),(1236,113812741693455),(1237,34456821063449881121734662),(1238,9335038907277064642675),(1239,32342455320772237928316934),(1240,102264178589726),(1242,9298275992726473170974),(1243,1117021357562339383),(1244,1630414672786972770),(1245,1035946126091075698),(1246,13651153631026661179442),(1247,136349642858551),(1248,1396172513092231190),(1249,1085492868750647503),(1251,1612345298024710199),(1252,129207784136843),(1253,1058466322848465038),(1254,129207784038539),(1255,1139543212648317098),(1256,98416425255046),(1257,8412701700842472407194),(1258,1017931725567844466),(1259,9335137998015013822650),(1260,1139544862318485724),(1261,117112015798416),(1262,9335079442422691348680),(1263,986406529451647123),(1264,990912328639144083),(1268,138553096110173),(1269,1585333595462623264),(1270,1612416766616289350),(1272,1058466323049865370),(1274,118211393167510),(1275,9335169523209788039283),(1276,114363102093451),(1277,1085485721589465289),(1278,8338874179505261527154),(1279,27808651527870649867649046),(1280,968389382498336903),(1281,1026942225236975816),(1282,12618090908207934595091),(1283,9298276030114096889970),(1284,71032952232058840738758770),(1285,62476251402708055084323335106105638946),(1286,1121530463741853896),(1287,1585333595127021600),(1288,120410952753266),(1289,86446239720617418101612566),(1290,120410952876146),(1291,1139539913039519898),(1292,1099002568590942322),(1294,1058466322915647686),(1295,16712106153),(1296,9298280541963484291187),(1298,481935743771099215),(1299,68725584314442),(1300,2028466290842674116885172300431366),(1301,127007620407462),(1302,1099007517198532722),(1303,8634067138824709456076),(1304,15052993573043099418649),(1305,1441220603993653277),(1306,118211795427475),(1307,136905372786896),(1308,122407096840658888262115343),(1309,9335038905074752634913),(1310,1139547610090717298),(1311,1040449725517127830),(1312,1558314196654440474),(1313,900821639964467334),(1314,1058470170803519626),(1315,1139539913509298381),(1316,1085494518957400233),(1317,1585333594590093344),(1318,8486488680436583743688),(1319,1085496717980688557),(1320,68725584363552),(1321,118211594346675),(1324,517973337956999210),(1325,1139547610761625714),(1326,14430126215),(1327,6174736409),(1329,114363102478471),(1330,136905573720217),(1331,932356186828890247),(1332,968389382498762887),(1333,1035946125889749192),(1334,8486466158589753508040),(1335,7859263322892843270280),(1337,716158662482206859),(1338,9187537021626939244658),(1340,8634112156672664846374),(1341,1139534962686836850),(1342,8560329705974331457736),(1343,1040455772629557383),(1344,136905574195431),(1345,9335169526510470668403),(1346,1121511768487010418),(1347,9187564041576040202424),(1348,64987437370481044064665735),(1349,8117283551094550700171),(1350,127008023134415),(1351,1049459124130234482),(1352,1504246261309030431),(1353,891425031574011810672575840326),(1354,986403780672577675),(1355,11437373169657520209951),(1356,986406529921523826),(1357,1139534963089514610),(1358,1139547609687883890),(1360,8486488679886492393677),(1361,8338910223695174844530),(1362,344403642784541989143871934271339628847118),(1363,8634058125577939419334),(1364,9335151511563212128460),(1365,8892389092256384262289),(1366,9335174026812368273522),(1367,70428452356703584060072050),(1368,263428181326936631277573165434871483868691853077495814),(1370,990912327095312498),(1371,12507189738243388162054),(1372,198468560125986),(1373,569518312461471699435135221875),(1374,626472622171535567917967384691),(1376,16174940269),(1377,3246987262537337356302),(1378,102266662387880),(1379,579425459663930110651060027592),(1381,1139544860908806301),(1382,9298240006267967611082),(1384,9298240006267967471818),(1385,1017933924591100018),(1387,63140865388218089759925032312006836290),(1388,1035949424760234190),(1389,114363101405199),(1390,2068998919981883390543564107759622),(1391,626472924366164552817562976456),(1392,517249968935729370497669986389525625495586),(1393,76473745632148873740386504),(1394,76171182131347190535807180),(1395,10552235715936553009183),(1397,8523382168583599734931),(1398,7018293141067373108565363972071506),(1399,8338896710697806643314),(1400,118211594018951),(1401,8634067138824910782578),(1402,110025605586145804856950858),(1403,118211594150041),(1404,1139536064882999453),(1405,1139535512979595432),(1406,990912328974811250),(1408,1085494518957662409),(1409,69823878784448976517693554),(1410,132506990485703),(1411,118208171499634),(1412,118210788843673),(1413,127008022667399),(1414,9187537010630480781426),(1415,68916815462319288170643570),(1416,931043344219167655751412547668),(1417,1058473471284396146),(1418,1044962120432017577),(1419,1121520566325100658),(1420,14362001441),(1422,1139547611097522389),(1423,8080637785666051260531),(1424,113652309244507546731610184),(1425,168229104672791),(1426,1121528814138876077),(1427,916177787583101432530488442964),(1428,1085496717980950733),(1429,321),(1430,8892371093253520957623),(1431,1058466873409495179),(1432,127008761258150),(1433,1139540462862295195),(1434,1135043461982617789),(1436,9335174022960654942322),(1437,127008022642823),(1438,9335137998014275797193),(1439,819742001720664094),(1440,10588822942266880737311),(1441,1135020366264647741),(1442,63475173277808086433841299),(1443,990912328505090187),(1444,932325396946477086),(1445,9335137994165783757000),(1446,1058460275534192779),(1447,4612231004563861405727),(1448,14429085719),(1449,1666466566462398514),(1450,120960977158219),(1451,8154429267762761384050),(1452,1139531664151781490),(1454,1026942225773822109),(1455,136904768422005),(1456,8634058125027579117706),(1457,127008022716551),(1458,118211392823431),(1459,1044962122311057576),(1460,127008023060630),(1462,10551929453568162258958),(1463,1085496717980852429),(1464,1121528812594897041),(1465,8670987640872774353051),(1466,1121523315976560841),(1467,127008022913159),(1468,139104932405362),(1469,8080511648040630501465),(1470,76473229087284912872612040),(1471,616566986015747814076620333170),(1472,136905372786914),(1473,1017931725836279922),(1474,1098998718152204402),(1475,8744783628215493673102),(1476,1139527816330846322),(1477,13208990287230585585702),(1478,139104932823154),(1480,1139543211641249949),(1481,8338896712343852466290),(1482,1585335794418778144),(1483,48362825760364177378099336),(1484,118477903405421912725274630),(1485,9187239745015581425809),(1486,132506654998697),(1487,1121528814205788361),(1488,8080642293117458972786),(1490,71032915262005098922950770),(1491,121510330515570),(1492,136901345615986),(1493,517964540790104090),(1494,1117012560395837527),(1495,108207494967665988297711720),(1496,195170025242658),(1497,981886980529446987),(1498,1058466322847948881),(1499,8412701700842337722507),(1500,14831779872),(1501,1139547611030405333),(1502,1058459725174284427),(1503,15827824379233628250182),(1504,12617969311018801094687),(1505,8412701696994047139994),(1506,13651153627726985224245),(1508,8670996659618042208442),(1509,1058470171206344843),(1510,64383048328715367900954771),(1512,3506207),(1514,116006866083914),(1515,517249969341432039186687935647780430217282),(1516,10551893424771143295001),(1517,50033684906013),(1518,19109680905700217568058613775313666079),(1520,1000370411501929863999379488800),(1521,5903674262249740066952),(1524,136905372598473),(1525,9187564041576107335884),(1528,7018337715373481954044637315301468),(1529,8634058129426230091926),(1531,108207753123015370616922210),(1532,1044962120432017543),(1533,1044962121035997319),(1534,127008023109779),(1535,136351925338169),(1536,136905372278937),(1537,136904701190297),(1538,6863008549520195027115),(1539,1067467474789310662),(1540,936862535436583047),(1542,445884951620042758),(1543,5903674262249538740366),(1544,86446239720617418101612558),(1546,13651540942794041221170),(1547,12765664862997775466522),(1548,139104932528309),(1549,1950089428668301334),(1550,116009685147786),(1551,118211392749703),(1552,6973711533054328791094),(1554,136351656902713),(1556,563016479981961241),(1557,579421832554398342737652990090),(1560,8043600130098720235574),(1561,1085481323206942862),(1562,1441220608355901472),(1563,122407096840658888262115334),(1564,200119438647377),(1565,139104395829393),(1566,819754099772031030),(1567,9335137963375833579550),(1569,120960977551507),(1570,7637771781922016583734),(1574,10551947455322220896270),(1576,8043748777478558138458),(1578,1040455772025569414),(1579,127008023109782),(1580,936862535235281031),(1581,968388282986668167),(1582,9335079442422691332250),(1584,1067467474789310606),(1586,118207903088787),(1590,118207768813703),(1591,1135039063399309484),(1592,1612398074918617126),(1593,1040455773166624934),(1594,132505044328590),(1595,8412701699742960402574),(1597,87420973432966),(1598,9150638968851158327395),(1599,129206173646957),(1600,1121528813870399654),(1601,66496823744058005826723980),(1603,13208386729564038815782),(1604,229),(1605,1049465171377447046),(1608,129207784546474),(1609,113260302041103),(1610,56628540162062),(1612,8670996655768945770638),(1613,995415378242396298),(1614,34456821085967879258587142),(1617,213313578180684),(1618,8486430102296889712670),(1619,810742502202261534),(1620,8117414156033902870561),(1621,1116992773749678110),(1622,1135039612953886892),(1623,8523328107792261324935),(1624,8523413693231168536710),(1627,995415378779332754),(1629,1139539913509134509),(1630,1116978479696125980),(1631,1117012564556595289),(1632,119859250954333),(1633,139104396075240),(1635,8634112154473641828406),(1637,7933045807683017572498),(1638,136355549462585),(1639,1085496716369961130),(1640,990912328102027403),(1641,11438062316066542919730),(1642,13208337187767973437495),(1643,1085494518957547689),(1644,9335137998015014060238),(1645,136905372827879),(1647,6174670880),(1648,76473450466229295408332999),(1651,9187577553474702426318),(1652,9187577559522016379086),(1653,136905372598441),(1654,9150287688078612226075),(1655,1085492868750647441),(1656,990912328639144093),(1660,1135026963468754974),(1661,11437526324480443850790),(1663,9150666051479267508390),(1664,9298240006262598221958),(1665,7637672709877644050571),(1666,8671005660219421343883),(1667,1135026966689980494),(1668,72846414748459278966325455),(1672,124806650757288),(1673,1026919682631073959),(1674,9150404784419448447030),(1677,123615100178952994481725446),(1679,4219186907963404098265497017106462),(1680,1058466323049701515),(1681,1139547611097522345),(1682,1026919682631098536),(1683,1035941176207327271),(1684,9187564043226314096808),(1685,131955220013071),(1686,131955221053455),(1687,138550948626493),(1691,963872585443115031),(1692,8486186851288941322263),(1693,1630414672786972714),(1694,1117019163639873575),(1695,132506722099345),(1698,711652309847171095),(1699,65889777709046191922167814),(1700,11437373169657520111647),(1701,968389380619190406),(1703,1441184869798633497),(1704,968367938397724810),(1707,12618036865563303231567),(1708,66498484090639526938230929),(1709,9187406391946964574286),(1710,14942425704639981224002),(1712,1842040973782655010),(1713,15053106169082238533698),(1714,13872496542762075299913),(1715,56631426072614),(1716,124801482539046),(1717,8633913946610403524687),(1721,71032804635584404566892599),(1723,1058466873409659027),(1724,1058466322915647623),(1726,12470512453119216607250),(1729,4026990623),(1731,1080990368231252039),(1732,1085496717511073962),(1733,136905372786805),(1735,117570471175457090184601610),(1736,5866753748655930482823),(1737,1139543212648358057),(1738,1010265462141132818458998226976),(1739,960756330244797695202607513632),(1742,1612416773058781222),(1743,13283268087715086483494),(1744,767614100285683726121861111835),(1745,117660227412057),(1747,896306371839117322563598729258),(1748,61479310120983581885907998329176211490),(1750,56826413324833400894414988),(1751,8195009592078595304595242908794914),(1752,1966239),(1753,14942159955973921456143),(1754,950361788171845811),(1756,139104396075216),(1757,8671010166567827783815),(1759,517963990832963606),(1760,1058470171273437386),(1761,413),(1762,7674624745370176069774),(1763,139104060121269),(1765,11807033231835310555168),(1766,1085497268072161425),(1767,139104597016669),(1768,131951999811617),(1769,132506654941329),(1770,66497856761726133561598092),(1771,1139547611097555175),(1772,16712007737),(1773,15054155518791203438630),(1774,886401339703400408729478545442),(1775,1116992773615460380),(1776,1135043460169924701),(1778,262473514573408822846990909467),(1779,1085494517682217105),(1780,222849155601896803509655912454),(1781,9150296712869919252510),(1782,9187527987488173162550),(1786,13208332681419566997559),(1787,9187564045425673265355),(1790,1121528812259319953),(1793,139100905865373),(1795,139104932503705),(1796,136351656837177),(1797,11807033199946923212832),(1798,9150404802557564420126),(1799,16174096465),(1800,12765709907790410670106),(1801,138553096011869),(1802,11807051246232075173920),(1803,163834346430491),(1804,1053968769125081187),(1805,3948013102772724670478),(1806,66526292607008),(1807,224308425990216),(1808,70730204155700334916419614),(1809,136905372786872),(1810,3948067150369521065998),(1811,85214298890254),(1814,37782621630646255813632034),(1815,9297978718315480530976),(1816,66196547657538609962229900),(1817,55617266144289887205113992),(1819,563016479982411856),(1820,5903674260600472608903),(1821,6789217058629136621718),(1822,1085481323140030609),(1824,62870046285209169762017416),(1826,119857371365409),(1828,1693419987324821559),(1829,1135033560404377661),(1830,1117005969499996217),(1831,9150404814659709632569),(1832,136355549724761),(1833,128653464518689),(1836,8043185786288417079348),(1841,981870486713802783),(1842,1121528813870047385),(1843,74962256293718160368271494),(1844,136353804664921),(1845,13208386729564038815799),(1846,981883686357368922),(1847,113262181203983),(1849,10604445729),(1850,1117005967486820430),(1851,136351925338201),(1853,1135043456009175133),(1855,86871620321313),(1856,465519862336850895076083253388),(1859,6174736416),(1860,66800715464475091397607563),(1862,1022435325195247754),(1865,1058470170803527819),(1867,981886983817388059),(1869,8670987639219748421766),(1871,117660227666009),(1872,1116994972370567200),(1874,120410953146515),(1876,12483493921),(1878,66497856761726133561598091),(1879,16175046861),(1881,1966263),(1884,5132014178744612506526785484234889),(1885,945858186396508249),(1886,75264524660114467851583518),(1887,136905372393641),(1890,56825306493165181198278796),(1891,10604478497),(1892,113260301500449),(1893,1139531116342124698),(1894,126454441230369),(1895,711649014735487009),(1896,62871558931738411075223692),(1899,203417369329699),(1900,119857237147681),(1904,7932820613957418115208),(1906,139104396075209),(1907,16107421729),(1909,126456052187175),(1910,355814609279770649),(1912,100954161428869262558674958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5763e68cf90ce1 0x24044cc89d90c71 0x274206811d1cfe 0x1ee422880c510d6) (w 0x85e08f846f003e 0xe84233896d07dd 0x1a8c1f8800f1c26 0xf9c1f880a2859f)) (q (w 0x1f343ee86df0742 0x266435142cf859e 0x43c49982cf13b2 0x31443580e3042e) (w 0x11bc00f87b908a2 0x27643834217823e 0xdfc1738504859f 0x160c2c382e50b12))) (q (q (w 0x130c4ff813d0fca 0x27443f982cf126e 0x43c6a886df03b2 0x314435840d01c6) (w 0x11bc00f87b908a2 0x227418642cf823e 0x13043d08851101a 0xb0c02187550ea2)) (q (w 0x4433884a50de2 0x57444083f101c6 0x85c62d8401081a 0x47401283ef06fe) (w 0x11bc062809d059e 0x15e431d415d823e 0x1d52186cbbb18e6 0xfbc0ae830d119a)))) (q (q (q (w 0x316c01283f10802 0x21ac04e82cf023a 0x7c3dc8451018a 0x307410b811f08de) (w 0x5760878ece803f 0x57400f42cf9ce6 0x7c73980c5023e 0x47c2378217177a)) (q (w 0x19f40c087d6803f 0x136c3b084670e0a 0x12f410281e3132e 0x146c25b85851456) (w 0x18cc0298055176e 0xfc44e58073073a 0x161a02acc89143a 0x240c02a81d503b2))) (q (q (w 0xe7450e80250dde 0x7c21884251396 0x11bc04e80c501c6 0x60200fcc89023e) (w 0x1cc01286df1d9e 0xfbc02ac0c501c6 0x47c23786450cba 0x574151877a82bb)) (q (w 0x47c212846f0dde 0xdec007415d9912 0x1094062877b1386 0x322408f815d073e) (w 0x197402a83ec842f 0x11bc10b89030c8a 0x47c0ae839f084a 0x188c3ed40559912))))) (q (q (q (q (w 0xa5c2a4860f0556 0x25ec36581f51cd6 0x1aa43ea840d10d6 0x57637b87110ac2) (w 0xf544e189010dbd 0x1f4c3eb815d084e 0x47c23780c501c6 0x2743e18055003e)) (q (w 0x270c3eb415d9912 0x574237893b084e 0x11ea10bcc89023e 0x85c28a8c730056) (w 0x7c08f809d02ba 0xac23d820a82bb 0x47c00f8515013a 0x6bc35c8ec68417))) (q (q (w 0x1dac0848a12842f 0x1ae402683ee861b 0x330412a43778316 0x6bc1bb8e971cc6) (w 0x14c2734255861a 0x191432e86f504aa 0x10340718003023a 0x114422a80c502ba)) (q (w 0x47c02a846f0f72 0x299c3f24255813a 0xca406282550756 0x47c02a846f0f72) (w 0xd4c0ae4255803e 0x11bc3dc83290756 0xb3c00f8055023e 0x28ca167c11f018a)))) (q (q (q (w 0x1ebc1b5830d95c2 0x1fc443c8819110e 0x101c66f8e87108e 0x370c3a586af13d2) (w 0x382a1a9c6450dea 0x2a9c0dd82e70802 0xdfc1a98aa90c7e 0xfbc1e98dc30d5e)) (q (w 0x38221a9c4a500e6 0x4b414b85490c46 0xddc3b48eeb021a 0x1bc409e83530212) (w 0x1bdc354871111fa 0xb3c001811d0ac2 0x11441058c7304aa 0x1454194844308aa))) (q (q (w 0x103407187b910d6 0x154237809d018a 0x2760ae801f023e 0x109c384842706f9) (w 0x42608f846f013a 0xa9a086c5ef1419 0x3b44197412d81c6 0x214151839500a2)) (q (w 0x39fa105cc891206 0x2d8212ac00f021e 0x38c12a84a500e6 0x7c02a846f018a) (w 0x7e08f810902ba 0x240c0ae846f0259 0x47c04e8427003e 0x11bc1f640559912)))))) (q (q (q (q (q (w 0x274213801f1206 0x18da00fcc89023e 0x154062801f004a 0x1561988476803f) (w 0x205c1de409d87da 0x10341f8840102d6 0x103407184768213 0x4b6183801e823f)) (q (w 0x13c20aec4a9196d 0x11fc1bd846907e2 0x103407180310242 0x32f212ac12d018a) (w 0xb9c65f84c50322 0x1bec188819b08ce 0x16c0288dc30d5e 0x115422884250756))) (q (q (w 0x32241f889c307f2 0xd6c02b800e8337 0x3140cd82a387da 0x7c12a846f022e) (w 0x6444f48cde8337 0xb2c02d805104f6 0x10945438a1f0756 0xfe422a845308a2)) (q (w 0x6ec15183f11386 0x3141e9811708de 0x32240cd812d003e 0x484084837a80a3) (w 0x38c02881098062 0x2a1a028c12d018a 0x484047802d131e 0x3224096801f018a)))) (q (q (q (w 0x1f8415887888337 0x45c2378621057a 0x1441558c250336 0x146096801f018a) (w 0x4b406280e30211 0x273c51389368213 0x45c62881d503b2 0x1441ce83a10212)) (q (w 0xdfc00f80c5081a 0x45c062870680a3 0x21d43444109803e 0x309451385ed018a) (w 0x38c14b85cb0556 0x19644118559081a 0x1dea0cdc12d0dee 0x11ec28a842709e6))) (q (q (w 0x7c08b812d0336 0xe7c1d083951912 0x426028837f0212 0xac4c785650755) (w 0x6f4016801f011e 0x424062812d0242 0x10ac481877a8337 0xc94506427b9912)) (q (w 0x95413d843d0e06 0xb400f808f07da 0x1440cd80c50242 0x4b408481bd0756) (w 0xca41c8843a811f 0x114c50682548337 0x110421d8415064a 0xb40cd808f073a))))) (q (q (q (q (w 0x14408481210056 0x2c3a016c12d018a 0x11040ef81dd03c2 0x41c062839d0742) (w 0x322400f802d0216 0x23e241883e80a3 0x42632286e908d2 0x146429f8907154d)) (q (w 0x2e3430e874713d2 0xc140d286b90212 0x10ec1d5845508a6 0xc420680e30882) (w 0x42c0cd815d025a 0x144062801f005a 0x1441cf8c7a80a3 0x7c062802d020e))) (q (q (w 0x6a40d58c76805b 0x47a028cc89003e 0x4b423780310662 0x4240d583ee8213) (w 0x31ea016c01f005a 0x1222084c01f018a 0xb400f8109020e 0x280c22a86b8820f)) (q (w 0x5ac3c183ff09e6 0x11bc1f783ed131e 0xb40d7812d037a 0x322400f8107011a) (w 0x1bd42038ed88213 0x1004554864513d2 0xdfc1d086b90c9a 0x15404681af07de)))) (q (q (q (w 0x32dc194845508a6 0x31420680e30876 0x4240858031020e 0xb6096802d003e) (w 0x272028c39f00a1 0x42c0188051005a 0x38c083808d0212 0x7e096801f081a)) (q (w 0x63a016c43f0039 0xb2028c0671d12 0x14b2016c32909b2 0x3224197406796de) (w 0x41e644891c813b 0x1df2084cc8912b1 0x3224006411f9912 0x2e644800a801b))) (q (q (w 0x2faa003cc89000d 0x322444a41219912 0x5766448ae2825b 0x22ca0cdcc8915bd) (w 0x32245ae41a59912 0x6ae6448af88353 0x31da0decc8913a5 0x322440141df9912)) (q (w 0x9ee644899484ab 0x3172151cc8913b9 0x32244e142a79912 0xb3e6448d24857b) (w 0x2d2a197cc891785 0x322437743539912 0xdee6448b0286ef 0x2a921becc8919dd))))))) (q (q (q (q (q (q (w 0x322458743bd9912 0x10ee64486ec87ab 0x2512220cc891205 0x32242db44e79912) (w 0x13ce644863289e3 0x344a282cc8916f9 0x32245db45299912 0x14fe6448b868a5b)) (q (w 0x6da2b1cc891671 0x322467041b79912 0x139664484e48acb 0x32622c1cc8916fd) (w 0x32246b945b79912 0x17b664489908b97 0x24d204dcc890135 0x32243d6460f9912))) (q (q (w 0x82664482088c47 0x222319cc891791 0x322425f40899912 0x866448020897f) (w 0x1a420c2cc890309 0x322475c46399912 0xaa664482a88c77 0x180a030c0ef00c1)) (q (w 0x2adc21145f98bf2 0x117423b84450172 0x1bc4021807d0672 0x35841884423894a) (w 0x15242a287d28c07 0x230c0f883310a66 0x1e1415a806100de 0x191437485610d52)))) (q (q (q (w 0x1be30587cb1bd6 0xad6546801f18ad 0x3ec23b4533908a 0x19c617381848a8b) (w 0x25343ac46838b66 0x27422b85f28d23 0x145c4028b291432 0xc5418986908be7)) (q (w 0xc5c1898544862b 0xc5442143178a66 0xc144154315862e 0xf8218ac3150f8e) (w 0x7d46b34317929a 0xc5442483190626 0xc5610084148627 0xa8a18cc5170c65))) (q (q (w 0x14ce218839d11ea 0xc4c40983031055 0xe4e1c9809c8627 0x145c0f2824d16cd) (w 0x16040ff825a8d23 0x7fe28b8b130d22 0x1a4603b81470339 0x3a618980e501d1)) (q (w 0x16ba351c01d1719 0x177c33f46b986fa 0x272372c61b0c32 0x37046bc45ff8bfe) (w 0x119a376cae5073a 0x2b6425a46ef87e6 0x232c6a74703884a 0x2720dac1b517b2))))) (q (q (q (q (w 0x310c0b34709884a 0x12a423a4167896e 0x27421282a28953 0x1d1e21a81d48547) (w 0x2f323a8c39d0dc1 0x100462d477d8852 0x1e142d48a5e8f13 0x114423a479d897a)) (q (w 0x124c74347ad89c2 0x1ebe38484748927 0x32723dac6bb08d1 0x2db414c8d490086) (w 0xc4c33e86a90e92 0x45608a8aea8f73 0x14244c082670cad 0xc4c0e082b102c2))) (q (q (w 0x1f1e28b8a068383 0x1d1a3f6cb690139 0x225c1cd84751676 0x1ffc3f68c910b2e) (w 0x2e4c08f47478a2e 0x200e28b8009086a 0x15a612d856903fd 0x15a450381e51ccd)) (q (w 0x109c3f683230782 0x2cec401851713fa 0x20164c487ec8ad3 0x34041e08e930ad1) (w 0x200c40285170b26 0x2943bd43c19676 0x281c00581ff042a 0x30420ffc517139a)))) (q (q (q (w 0x217c040823f1216 0x2cd41428ca90d56 0x93467f85d103e2 0xc1c47781ff03ca) (w 0x13c5ab85930782 0x89444b83c71796 0x75402c805d0446 0x8641948b3b1006)) (q (w 0x13e28b88051922 0x20141cd82e314e9 0x13e3a3804f0a2e 0x94c10281e31809) (w 0x275455785d71626 0x13c0ea84351706 0x145c4028c911676 0x1abc6e5404f942a))) (q (q (w 0x1e4323405d9b86 0x363a0f1c31300fe 0x7fe189824b008e 0x7fc102c3050fad) (w 0x193c0f1823f1076 0xa5c14980b304ce 0x20044118559199a 0x1bdc32c885f1122)) (q (w 0x7fe02e8661127e 0x36cc11f80470339 0x76c6d887d71b1e 0xa5c05982670c9e) (w 0x196449f865d19a6 0x1bdc330864500ba 0x208c40088910ab2 0x8561898ccd116a)))))) (q (q (q (q (q (w 0x88e0718c570061 0x197441184a516da 0x99c327424d8c8a 0x1d414b82931b1e) (w 0x17432c824d047a 0x208c40088910dee 0x9361898215199a 0x582129c1c3181d)) (q (w 0x1ee2142c3130cae 0x12942b0807b047a 0x28e40ba42e381f6 0x2b721cdc3130302) (w 0x120402181450032 0x36fc25286f108ee 0x18521e0c313082e 0xf1e2a5853706ce))) (q (q (w 0x101e20384ff1181 0x8601085f71459 0x14de12085d90ba1 0x11322b4c9db0e3d) (w 0x19741fa86911b1e 0xc4c32287551d0e 0xa544ab81748ba3 0xac1ac84148d57)) (q (w 0x1cc43a1402b9676 0x1f5c115879a8e63 0x1cc438a830310be 0xc012810f022e) (w 0x9659d802b06b2 0x1c1a115c94d1521 0x20ea38ac16302ca 0xfc40bf473182c6)))) (q (q (q (w 0x1dec01c84e9004e 0xb5c0da879b1dce 0xb94696809d05ce 0x217c04a84570fae) (w 0x27c45c283050afe 0xc0c41184b502e2 0x20ec00286d30bae 0x2439884370976)) (q (w 0x129403984e6812b 0x3ec3eb85190ef6 0xc0c4118bfd10e2 0x268c25a85d308ae) (w 0x10dc2eb80950a32 0x14004883b0da6 0x20ec18287d70e62 0x5fe0dc8204812b))) (q (q (w 0x153204ac83b012a 0x3ec25241b58e3a 0x139e3eb8d2d040b 0x77c0398ee716d9) (w 0x15fe32e87310fae 0x3b9c23389a916d9 0x12f43eb87010cba 0x1abc3a5830c8e8f)) (q (w 0x374423384811b86 0xa9c0d488b70f6e 0x1c0439888911002 0x104423589e1097a) (w 0x1f5c07d86e908da 0xc4c04a88711046 0x10465ba8e50861b 0x3ec374846b061a))))) (q (q (q (q (w 0x145443888230fae 0x1d1a186c095073a 0x21c44f0830d0662 0x104404e430d9046) (w 0xc34206842d1782 0x2541c8839d0a2a 0x21c441187d70dd2 0xc1441188710afe)) (q (w 0xe461ff877a861b 0xfee2db83fb1439 0x3ec2528adb08ed 0xc143eb8ee7081a) (w 0x10cc438842d0882 0x20ec3bd83031046 0x10b608284748823 0xb6419883050e8d))) (q (q (w 0x21c418688a30ab2 0xc0c41189e11156 0x10444f886451076 0x1f5a186c0950e62) (w 0x208c17383051a9e 0x11cc3cd8dc30d5e 0x228c2ac82d90662 0x1454002830308f6)) (q (w 0x20ec4f888ab012a 0x11ce18684110e62 0x8642398d4b05c9 0x11ec451850f024e) (w 0xc0c25d837f061a 0x27c445585151076 0x1cc400480050822 0x3b9c2734095812a)))) (q (q (q (w 0xc141818823012a 0x38c27e430d90e2 0xc3421984751dce 0x25442f83050fae) (w 0xc3628788aa812b 0x6b204ac0951075 0x13a0e2c1c50116 0x7d403044118226)) (q (w 0x11ce082863080c3 0x33223bc38515e9 0xc4c4d744e7886a 0x5be189816e8aff) (w 0x194a000c3130001 0xc4c32a46318626 0x1956189868c8ca7 0x1fba346c3130d81))) (q (q (w 0xc4c36146c18626 0xc8618983208d87 0x192a323c3130c8d 0xc4c367464b8626) (w 0x1cc61898bd68d9f 0xe3a39cc3130e71 0xc4c61b438f8626 0x175618985d48e8f)) (q (w 0x236a3dbc31312c5 0xc4c68d47ef8626 0x20161898d5c9007 0x36ca409c3131ac5) (w 0xc4c6c748178626 0x133e18984ce903b 0x37a2415c31315c1 0xc4c56b48438626)))))))) (q (q (q (q (q (q (q (w 0x6ce18981b2908b 0x522423c3131355 0xc4c51841498626 0x21461898ab09093) (w 0x125a009c3130025 0xc4c01a44978626 0x219e1898d94806b 0x1b1a0b0c31302c1)) (q (w 0xc4c0b446c78626 0x916189824482d3 0x38b21c1c3130705 0xc4c226486b8626) (w 0x21b61898bdc889b 0x20d2189c3130845 0x2a72211c5ef143e 0x294445b84231772))) (q (q (w 0x21c660d85608847 0xac443ac8230ab2 0x225e19888d6912b 0xc143eb8ee708e2) (w 0x38c1bf839f10be 0x1c5450a87070976 0x1c5604a84311422 0x130c513856d0e61)) (q (w 0x108c086836f116e 0x172c45582150c16 0x156429e853b0a1a 0x168c37b895f0e22) (w 0x228c04e8823075a 0x224415a83470606 0xcc40bf87151102 0x3bc41828d2c842b)))) (q (q (q (w 0xd7c02786450da2 0x217c19887151102 0x11e42068427042a 0x3acc0ff45cb88ea) (w 0x1cc41128c7e9167 0x257c1bf83811156 0x22442d18a27144a 0x22dc261860b081a)) (q (w 0xd344598423171a 0x220438385cb06c6 0x85400e885f02fe 0x11d42068435084e) (w 0x13f21b1c71508f2 0xc143eb864f103a 0x22dc1c384c304da 0x2244211810d080e))) (q (q (w 0x217c0bf88811002 0x257c32286f50da2 0x1c542b086b70b46 0xc0c1a7882303fe) (w 0x109c10a8363004a 0x11e423a8331081a 0x19aa012c17f0e2a 0x90423885d70662)) (q (w 0x1bdc32c87110532 0x7c07188a30ab2 0xad41818823004a 0x1e6c08587d6821b) (w 0x22440bf81c109fa 0x38c38a88811002 0x43442f8823004a 0x1f5c696873a842b))))) (q (q (q (q (w 0x85408881190f36 0x9601280e3021a 0x14c75982bd07d5 0x61a086c42b073e) (w 0x20bc37b8951011e 0x10343708303146e 0x10ac1bb8331057a 0x1dfa047c39f0976)) (q (w 0x2a840018121018e 0x1b843e082bd011e 0x23e1cf84bb0856 0x1dea08cc39f03bd) (w 0x23c0ef8215810a 0xe7c462408f873e 0x27e21b1c08f00a6 0xc1c0048125078a))) (q (q (w 0x23c0ac8303021a 0x14645298d0486ef 0xddc04e884f174e 0x564092836300a6) (w 0xc0c047810d0012 0x387441f4377860e 0x27422b8eb31502 0xfac41783f1078a)) (q (w 0x3b1c1b183770e86 0x564029810d024a 0x241818307011e 0x1f043b5408f873e) (w 0x43604782b5034e 0x2422f85dd163d 0x1eba047c08f073e 0x60407184b71d5e)))) (q (q (q (w 0x191432e87631266 0x1f040398053011a 0x434047882f13f6 0x1ab466f4125873e) (w 0x109431c864d084a 0x1f041f583f1057a 0x434047882f13f6 0x20ec1818125073e)) (q (w 0x11043bd408f8606 0x3ec4978748821b 0x4b451084b0824b 0x29bc5218134834f) (w 0xc31b436388aa 0xdde08c808d0012 0x7c1f3891b0a59 0x4621c0c119073e))) (q (q (w 0xd1c04e880b042a 0x46425b838107c6 0xe7c25d8425073e 0x1da40398204842b) (w 0xc41bb8119010a 0x2143b1808f042a 0xa72042c119011a 0xfec5b683f10ce6)) (q (w 0x1f043b08cde811b 0x12f412d81e9132e 0xfc457e84d3174e 0x9dc682851b0a7e) (w 0xe7c00484f30b0a 0x14c0ac8059011e 0x166042815f02ca 0x4663d182070fb9)))))) (q (q (q (q (q (w 0x1de477582d90eed 0xfbc32483310186 0x23c1cf80030f82 0x1464042816500a6) (w 0x3ec411405980b2 0x59402c883a842b 0x5647634059810a 0xa76123829882b3)) (q (w 0x566042815f02b1 0x2140af81650f89 0xe067348e8686ef 0x59409e85a51021) (w 0x1d0c018837702b2 0x214029839f00b2 0x35dc74d4053811e 0x310c02981d900a6))) (q (q (w 0xfd4138867e80b3 0x387428588c31b06 0x6e43ee40858372 0x56621884b4811f) (w 0x30a138c6470d81 0xd645fc43779706 0xf165b88780873f 0x89a1f1c6b5190d)) (q (w 0x89e1fc859304f2 0x119436787330069 0x16ec14a427981ea 0x29b21fdc2b30c32) (w 0x191c327440792ee 0x35e41ce80588847 0x11061a4898c886b 0x4ea22bc51713f9)))) (q (q (q (w 0x34442c044b18592 0x134e26186e68977 0x194a122c24514b1 0xd407c80f3028e) (w 0x1d54252819d0982 0x1306322865d19be 0x28a2279c5011755 0x1e94240850188fa)) (q (w 0xce43ad8417019e 0x191437a86e90cba 0x3fe0b080fe819f 0x23da18bc339062d) (w 0x185a296c5a90f3a 0xe2c329453f8cfe 0x79c00a841d0d86 0x1cd437884ef10f6))) (q (q (w 0xe2e32286f50286 0x107617d81ab03d9 0x1bc403e81450ca5 0x206c0b080e9094a) (w 0x191432e86910fbe 0xf741d88cde81d3 0xec632286d107e6 0x13d60ce807d09e9)) (q (w 0xadc2c0c2670621 0x3bc444045a98492 0xf7e1ef8cde8b77 0x2e622e5c0490ca5) (w 0x122c36045dd8c96 0x1974348881d0ba2 0x164c04e46398c8a 0x43c019827c8c93))))) (q (q (q (q (w 0x1ab63a6865a8cd7 0x1b12367c51716cd 0x29bc23a46c58c96 0x16541dd40e181c2) (w 0x1c561a6809c8dcf 0x1cee0ec81d7140d 0x8c52e8a6f087d 0x19340a8800508f2)) (q (w 0x6bc08b8c6d035a 0xa6c719825a887f 0x281c0db877a8537 0x384c27747438c9a) (w 0x1d0c24e87618ee2 0x1276206809d0b8e 0x5e424e863f0ec1 0x2974206827d0266))) (q (q (w 0x140d780230536 0x262400e864d027a 0x54421f8479121e 0x6b418283070c9a) (w 0x6bc08b8c6d183e 0x36445cb80e082f3 0x5e401981ad000a 0x3860d7811718da)) (q (w 0x5e605483c90141 0x38618280e11d51 0x274003834f134d 0x2a2213ec06d00d6) (w 0x39cc0708933035e 0x384739429b81c2 0x4cc06c827c887f 0x24cc019866b0272)))) (q (q (q (w 0x6bc14d843f021e 0x9f60708ec701c2 0x39ca14dc0e11265 0xa6e070829b0066) (w 0x4cc06c837d1dcd 0x3b1c739829b021e 0x3840d7893304fa 0x10cc0aa84b281c3)) (q (w 0x9f46688ece84fb 0x2aa13ecec701c2 0x18c0d7829b86fa 0xe476380e11d9e) (w 0x135477389331ce6 0x10fe763827d0352 0x41406886b10351 0x3b1c739827d087e))) (q (q (w 0x28ec047427d9266 0x10fe763843302aa 0x127604e80390141 0x85c02b839901b2) (w 0x23c76784db00c6 0x39cc07081af087e 0x85e13e89331d8e 0x15c1cc8e310939)) (q (w 0x3b1c73981af00c6 0xe477043999266 0x9d4118443f8352 0x10cc066843f031a) (w 0x6bc1cc8ecf01a2 0x24cc7638e7301c2 0x9f410b851d0c4e 0x259210bc0e11d8e))))))) (q (q (q (q (q (q (w 0x3843f242758226 0x17e213ec21704ea 0x4e43bd89cd1342 0x1c7c1a683750a36) (w 0x68c19787f71612 0x11d45398057084a 0x42c1838a15035a 0x85c13e8ea9035e)) (q (w 0x6b404184f68273 0x4e43c1864d0216 0x85c0d7827501c2 0x57c0a884f68273) (w 0x38410b82750272 0x17c03282288273 0x29cc04180630216 0x10a43f241a3829e))) (q (q (w 0x122210bc0e108ea 0x85e10b82298216 0x5ec10b822914e5 0x6bc49c81ac842f) (w 0x9d6114808b01c2 0x320a13ec14f0919 0x6bc3f2832f829a 0xdd60368a7301c2)) (q (w 0x8dc4168d6b1061 0x3b1412e80cd081a 0xf2c3f2814d01a2 0xdd425e8c9b003a) (w 0x29cc18380e10912 0x1b409c82750452 0xcbc75440cd82f6 0x7aa12ec1af0fca)))) (q (q (q (w 0x25c77041eb8272 0x1f94754825d04a6 0x8a453980e1035e 0x18ec770409782f6) (w 0x138424481eb029a 0x8a40668097003a 0x5ec09c81af04ea 0x53c6814097842e)) (q (w 0x16c401e8be2819b 0x3c51a877b057a 0x42c07081af019a 0x534049403d82d6) (w 0x38400780e1035e 0x2bda049c16b0216 0xd340d587ad005a 0x24c0048abb08f2))) (q (q (w 0x42c070803d003a 0x1b442dd402d82d6 0x167423c83310c8a 0x1db411983010b2e) (w 0x62c0c7828100e6 0x5ac08581ad009a 0x24c0a78139005a 0xf60bd81af012e)) (q (w 0x1db432286d10cf5 0xf41e883f100e6 0x53c0d6804d00ae 0x24c0b5810b035e) (w 0x25c09c817b005a 0x1fdc2d8877a807b 0x36401e809d1236 0x53c0d6804d0316))))) (q (q (q (q (w 0x5ac08581af0126 0x4e40bd8097005a 0xd1c1b1809c807b 0x3840d78b0908ea) (w 0x16bc3bd404d8216 0x3c19783cf0792 0xb401e80cd009a 0x5ec04b816b0216)) (q (w 0x3e09c80e1035e 0xbfa016c4510139 0x17c42e9400f801e 0x11c2026c427007b) (w 0xdc0554093803e 0x2a6402b8e40812f 0x10b40d48ecf0072 0x56c21881590dc2))) (q (q (w 0x3b1c73980e1035e 0x139a01cc00f1266 0x3b3c369815301a2 0x3b1c739800f01c2) (w 0x3360bf800e8157 0x36400580370536 0x32a447e82f505e2 0x6bc02f8637003a)) (q (w 0x2401c8e7301c2 0x2ac031800f02ae 0x62202fc9331d8e 0x267206bc0d705e2) (w 0x35c10f800b006e 0x2ac0ab893300c6 0x6bc0078e731d8e 0x7ae01b80a08273)))) (q (q (q (w 0x36410583470139 0x63c0c48051003a 0x15c0f5800b05ea 0x18c06b813900be) (w 0x6bc01c80ab02ae 0x24cc7638e73001e 0x14612f82e48073 0x55c10f80578606)) (q (w 0x1ac17a8dad1d9e 0x3c07081af03d2 0xe44998ec71ce6 0x3c06b805680bf) (w 0x100c0bf4057835e 0x17c0058e73006e 0x3c0d78ec71266 0x12c425e86ac8157))) (q (q (w 0x39cc01b81af11fa 0xdc404b41399266 0x23c09c80d9013a 0x15c17382f90156) (w 0xe4004805f0016 0x3b1c0ab80d71266 0x25e0d7800f1ce6 0x27404b803b0199)) (q (w 0x23c055813901b2 0x24cc02b82e705f2 0x35c00580090072 0x3c7398ec702ae) (w 0xdc4ce805f035e 0x6bc0ab80d70016 0x24cc7638e73001e 0xdc099403980be)))))) (q (q (q (q (q (w 0x41406880d7001a 0x6bc01c8ecf02a6 0x3b1c739800f01c2 0x1df201cc05f1266) (w 0xdc04e800d049e 0x54c08280d10d62 0x18c0368ecf1dc2 0x3b1c499805f0072)) (q (w 0x3c07081af1ce6 0x21c2006c00f060a 0x5e404e400f8562 0x8c04381c3084e) (w 0x35a44fe4037869e 0x7d423c8331006e 0x204408b8b63106e 0xf0c1d34037860e))) (q (q (w 0xcc40118a79148a 0x7d401b84790a36 0x5444088b63106e 0x21c08b8c1f035a) (w 0xc1418381c318f6 0x1b41e5818a806f 0x1ae42d887f7013a 0x10a405f8db106fa)) (q (w 0x44c0a681c308ea 0x8441434037806e 0xe605084ad0c4a 0x42c00684bd1d41) (w 0xee182803714e6 0x70c545845504f9 0xdc539810b0076 0x15e00684048077)))) (q (q (q (w 0x20c0e180650601 0x27641d281a280bf 0x63c22d80dd00be 0x100402b8a8b096a) (w 0xec05383f106fa 0x53c04183050386 0xdc539810b00c6 0xc18381c30072)) (q (w 0x29cc08580630106 0xb9c02e403b806e 0x53c031800d1d02 0x29cc08581c30012) (w 0x79401f4057860e 0xfc01c8056807f 0x29cc031810b0076 0xc1c01b80030106))) (q (q (w 0x12bc1d540398386 0xd5c615403b80b6 0x20e201fc0031336 0x13ba02bce53060a) (w 0x280202ec6f116a2 0x38c50a405f821e 0x1d5470788c280cb 0xaac19886c88107)) (q (w 0x38c00f829708e2 0x2866f28a26812f 0x16ca055c32506f5 0x1c6c2a640bf85ce) (w 0x18fc45840cd8d1a 0x35e25e85d90bb6 0x36632b84cf05dd 0x36412185c30529))))) (q (q (q (q (w 0x22343fe80d710d6 0x158435485a30e5e 0xb9c241886f091e 0x15242d888aa81af) (w 0x11d206cc3f10c2e 0x18fc2ce8b01005a 0x38c29c863d1142 0x145448b82970b72)) (q (w 0x1bdc38885610d52 0x18342ec848310de 0x2282016c5db1162 0xfcc42e81f5056a) (w 0x1834455802d02d2 0xb9c06b8cdf01b2 0x1ff4241886f1302 0xb66e1873f111a))) (q (q (w 0xb6206bc1450de1 0x49a00bc0170032 0x76a06cc0470092 0x155c08440dd8e8e) (w 0x27b2070cb8d12d6 0x1a3438541058a1a 0xa6412085bc8217 0x3a1a087c1f51bea)) (q (w 0x19f447840d381a6 0x142c31589808227 0x336208bc2bb1d0e 0xfec23441338a2e) (w 0x4e6469865912a2 0x2efa0a6c67f0c29 0x1ed20a7cbd110da 0xd9400c8043076a)))) (q (q (q (w 0x1bc42528e870dd2 0x21e43aa86450506 0x2c5a00ccdbf0fe2 0x134c42041578856) (w 0x1abc00941799062 0x1f320bfc6670cba 0x1f2c3e987c90eb6 0x62e1f88a368313)) (q (w 0xfd436c86db0d81 0x254449587330992 0x1bdc3308e870eaa 0x67402483168347) (w 0xfd46ab841b00ee 0x19f44a8892b0e66 0x1984743875501f2 0xce422e85610dee))) (q (q (w 0x16fc20b883080ef 0x70e1638e3a835b 0x1da0f5c13d1585 0x20b46d188330fc6) (w 0x254383420b907e 0x2e54406814e8423 0x120c52842178906 0x20bc10587c4843f)) (q (w 0x8a632387168417 0x93e0e681cb047d 0x2d12129c5490c29 0x10dc12b810302aa) (w 0x205440d81a28207 0x95e5a08b6c82ab 0x226a12ec267108d 0x61417d82fd1b26))))))))) (q (q (q (q (q (q (q (q (w 0x122c03e827084bf 0x292c31c8083094a 0x20cc3f183cd107e 0x1c040a288110b42) (w 0x9d6322865d0d22 0x20fc4088a4b0c71 0x191438085a11066 0x15fc00d872c84fb)) (q (w 0x2b1406d838504c6 0x2e742c4859f1072 0x20cc1e985af1b72 0x358424586c281b7) (w 0x21042618a510582 0x292c1ef83f101b6 0x514419883f0b42 0x19741e9824b11c6))) (q (q (w 0x93c32287010da2 0xbfc2b0865f0102 0x20e206dc831032a 0x20140ed42819c22) (w 0x185c24a867e8507 0x1f8c3c68bff0a0e 0x20fc2ed8dc30e7e 0xcc0628122850f)) (q (w 0x380a019c13b026a 0x1ea40c2876b1bce 0x20b441987e30366 0x205c0ed40c581b6) (w 0x36e06d882c8247 0x53a09ac4011a11 0x1dac09a882f1cd2 0x31406d88330fc6)))) (q (q (q (w 0x218c3418814818b 0x4ee15a882e826b 0x1c04419883f042e 0x31606280db0c8a) (w 0x20fc1e685071081 0x18fc20e86048367 0x10043c042178356 0xaee2aa8b148537)) (q (w 0xb065c88b591589 0xb0217dc2b501b5 0x379c19589eb097a 0x20fc32287010ed6) (w 0xaf422042fd905e 0xbf2180c4dd0356 0x31606d80c505f6 0x2e5206dc1950611))) (q (q (w 0x370c37d82fd9cd2 0x20c4062884105f6 0x193a062c83b0372 0xad473442fb903a) (w 0x4ee241813a8657 0xcbe1f984cd08cd 0x195c1a7c84910cd 0xdf215bc32f056e)) (q (w 0x71c0358dc51c62 0x22422982a686c7 0x2a0c0c28ee5013a 0x34bc268874c8113) (w 0x2ba1bac8410f52 0x30d40ed858d100a 0x39bc1d880891082 0x20fc1258a4b027a))))) (q (q (q (q (w 0x65441987e3105a 0x1bec2b086b70ad6 0x39a2044c0c51b86 0xbac29f43999d4a) (w 0x6cc4c0873f091e 0x176c1e687e31b86 0x20ea1d2c83f1082 0xae414140898112)) (q (w 0x38740428e8707ea 0x1f8c41980858a5e 0x20bc7348841107e 0x22406285f30552) (w 0xcbc01a40899076 0x226044882c8553 0xf0e2c884f10b5d 0xfc45fd85491095))) (q (q (w 0xf261ce843500b2 0x12f40d48d2f11d9 0x10d21e4c5db0792 0xa6e1e181a90536) (w 0xf2414d8bb902cd 0xad41e1882f0906 0xe740cb8053032a 0x59e04480c5107e)) (q (w 0x7ae03983f103d5 0x1f4214dc1671169 0x84458f8d7903d6 0x120c029839d012a) (w 0x59c14d82b5105e 0x2b9a0b3c0c50112 0x3ec09c88f30cee 0xcac40882b5105e)))) (q (q (q (w 0x42421a41eb873a 0x59c0f5421189e2 0x59e41f8089018a 0xc620f5c0fb0271) (w 0x226062808902ce 0x1c94215840f08ad 0x6e404441678a2e 0xd241ff83e68113)) (q (w 0x2c042a980d48537 0x210206ac5150212 0x354697883f0e9a 0x20ec25e8089018a) (w 0xc664f5883e81ab 0xe0628a8b010701 0xe021e4ce690365 0x3540d4883b0112))) (q (q (w 0x3560dc84bd018a 0x200c04e84430d85 0xec43ac801b1ba6 0x12dc46e808106fe) (w 0x1c0409e876b1496 0x2f441258a830da2 0x20b441f87a906ea 0x35406288330fc6)) (q (w 0x1c2128cb08703 0xf2e20e809d0a52 0xf3e1928b011159 0x2a0c5c88a2f0796) (w 0x3ab43f243cb8a2a 0xe643b582e716ee 0x92c09e8e870e9a 0x52c4de43d1907e)))))) (q (q (q (q (q (w 0x2ddc3f2840d0082 0x1c6c59083991d76 0xf4440988050cda 0x5b424c852f0222) (w 0x1cfc12585db1066 0x20fc37b82d11b86 0x39a41298a7c8297 0x30d452582870296)) (q (w 0x370c35b87010e7e 0x21042b08bd10bb6 0xf2c297882d107e 0x3541c085151492) (w 0xf3a0a5c0c50112 0x1454062814b0646 0x28ba0a5c0d50112 0x14545808a830e12))) (q (q (w 0x354062852f074a 0xca129c0890296 0x393c5ce8409038e 0xb9c4c082ab184a) (w 0x1154229841d0c7e 0x2e4451788ad064a 0xe0412983c91506 0x22406281950296)) (q (w 0xce0dc883b01aa 0x292c361848b10cd 0x3e425240d5865e 0x76c2ba88170afe) (w 0x23dc1bf82b90e52 0x52e05686271886 0x132430a836d0199 0x20bc0a588410bb6)))) (q (q (q (w 0x1d5408a84bd076a 0x20e419587e51d0e 0x14c29788330fc6 0x145453f8dc30e7e) (w 0x31cc08a81d2819b 0x33208aca7f00a6 0xcc41f85a30e26 0x2042066c0c50112)) (q (w 0xad4417848303d6 0x359425541eb8dee 0x20fc06681ea84a7 0xef2019c1b90066) (w 0x2cb40848081118e 0x3a3451f40cd8862 0x4560298431022a 0x7ae07d8a15105d))) (q (q (w 0x210469784d1169d 0x132c13842878f52 0x4fc0a080f907ea 0x13f470e8e870762) (w 0x20bc73480810496 0x3143d48287019a 0x1f8c419883f0066 0x44c38240cd905a)) (q (w 0x44425e8e77033e 0x24c450a815901c6 0x20b424c843107b6 0x15542b282ba8223) (w 0x44e26d8af30582 0x39a408980851081 0xcc0668111105e 0x1f8c419883f018a))))) (q (q (q (q (w 0x21641d8089105a 0x3360eb81d90a05 0x2632042c1b90109 0x602088c34d1532) (w 0x21406d411381ee 0x1f944cd876a810b 0x1f8c41980530296 0x1f94657876a8297)) (q (w 0xa1c08b89130f1a 0x12f41da814b1082 0x3874743871307e2 0x20bc24180530b46) (w 0x214a08ac839022a 0x45208bc6f1027a 0x20fc04280c50112 0x40c76741158066))) (q (q (w 0x4547398ec7026e 0x2140298033032a 0x17dc7274033818a 0x216320863f0b3e) (w 0x2632019c03301b5 0x45a062c34907fa 0x191c39141038906 0x31c23b82c30022)) (q (w 0x38642d083850d22 0x20b441f88391022 0x370c37d88310fc6 0x168c38986450cba) (w 0x189c019851b19b2 0xcc28d870c822b 0x177425e84928297 0x4f406c80b1096e)))) (q (q (q (w 0x117c1d484fd0496 0x31c10580030022 0x20e440888371c32 0x6543f1882d107e) (w 0xcc08a8a830296 0x9c65958682822b 0x133c3774287907e 0xba40ed86570d1a)) (q (w 0x177c13385c08577 0x122c15d832b85de 0x38642d98a4b01a6 0x1f8c416883f079a) (w 0x1abc14486271066 0x1bdc1688dc30df6 0x45601981150296 0xd2c53689710755))) (q (q (w 0xc3b584010f12 0x1ea21b6c83f018e 0x1f8c4198cc10716 0x5b419543819062) (w 0x20c245848f0702 0xdb440883cd0b66 0x1f8c41981150c4e 0x158435b8e191072)) (q (w 0x52c37b82d1107e 0x12842d7432b8066 0x10043c4834b14da 0x20e441f80c70ed6) (w 0xdfc4fd82a28703 0x39a42b385890ae2 0xf342d980d305ce 0xcac54183811022))))))) (q (q (q (q (q (q (w 0x15842d186b70e26 0xcc41f88391c32 0x31a08ac14b022a 0x45441d414b8fea) (w 0xa8e28d8632822b 0x2944525848b1089 0x20b42ed84c30146 0x20cc41f88411062)) (q (w 0x4546e1874b0df6 0x12d41248c148657 0x13f4125813d0162 0xc08d8a450952) (w 0xe0628d8289018e 0x1a741c080df1021 0x20b410580d5186a 0x1f8c41f8841106e))) (q (q (w 0x1bec35781951066 0x45437b82d11b86 0x30d432b420b8066 0x15ac105832a8703) (w 0x122c24788448417 0x1d2c26180a314a2 0xa8c418432b9b86 0x20cc42085db0656)) (q (w 0x454019883f0ad6 0x162c1fb420b8416 0x201406a80af19be 0x1a6434d869d0d7a) (w 0x1fbc1db8cde815f 0x6cc30b886b0916 0x92414482b30b66 0xf1c2e080bb015e)))) (q (q (q (w 0x1c441688713186a 0x168c35b87010e7e 0x19143658dc30dee 0x20dc70c85610bb6) (w 0x1f8c41f88391082 0x82c08a80331066 0x4560228630815f 0x30e4245868d0e4d)) (q (w 0x337c74383b706d6 0x67c1b588448417 0xe9c11b42a388ce 0x1dac61d81850776) (w 0x1a0c40880c70006 0x20ec6e186af0b22 0x3fa001c83f1082 0x194c47184f90cca))) (q (q (w 0xa2406380110c96 0x9d432286d10cba 0x1f8c419882d070a 0x5140a38837107e) (w 0x2fca07fc0331062 0x2e24577809d003e 0x34c1738e690b1e 0xdb440883cd0b66)) (q (w 0x20fc0578e9701fe 0xcc28c8dc30d5e 0xc420883b1072 0xcc462c40038066) (w 0x20bc27c8187105a 0x12dc0ac840d06fe 0x12f41f8876b096a 0x31c5bd819f0eaa))))) (q (q (q (q (w 0x1b446e186fb106e 0x39a200fc6450dd2 0x1a0c06985190186 0x2bc00f8811079a) (w 0xcc6e186af107e 0xfb200fc8411076 0x4f400f40ff857a 0x66418940038006)) (q (w 0x46c063419f862e 0x152c226411b942a 0x1cdc21084631622 0x432384470dba) (w 0xdfc16181e70946 0x1d43b5840107d6 0x1f8c41981951cde 0x1cc37a8dc30e7e))) (q (q (w 0x191432e819d002a 0x2bc41d88370de2 0x20c4019883f0006 0x8241a38352846f) (w 0x82628c87ff057a 0x159213ac6d5141d 0x163c23c809d0fee 0x370c35785b305ce)) (q (w 0xd1c4c4809c86db 0x336408289208717 0x17d46048352820b 0x2b4c2e787e50733) (w 0xf0c1f58519095e 0x39bc3b580530802 0x20ec0ce8073032a 0x210400f86450cba)))) (q (q (q (w 0x2bc11b80030066 0x9840eb8502803f 0x98656980530862 0x175c2e7839903ad) (w 0x175c4b981d68733 0x2bc0f5881083af 0x7c00186f101c6 0x2e846dc4003846e)) (q (w 0x12f41f88434803f 0x194a0f5c9eb141e 0x1bec06380d50022 0x20c46e18147028a) (w 0x20b211bc8330fc6 0x92c11b814b8296 0x52c0198003107e 0x5a20a5c83f0066))) (q (q (w 0xbf441841698c1a 0x211a11bcdc30df6 0x352454b814703f2 0x20c440883cd0e92) (w 0x7e60578033106e 0x52e001814b046d 0x51417d86510529 0x130c02e4237828e)) (q (w 0x30d42d98237052b 0x20fc4188811079a 0x1bdc32c88330fc6 0x52c0018dc30d5e) (w 0x30d40fc4237815e 0x196411b882f107e 0x191437b86af0cba 0x52e001814b1b86)))))) (q (q (q (q (q (w 0xa0a08dc11b107d 0x7e62068187066e 0x39a418c84bd096a 0x1bec41b87e31066) (w 0x1abc61a86450dd2 0x20bc09e883f1b86 0x191c25e8d96846f 0x12405880f9096e)) (q (w 0x12640cf831306fe 0x4f46e1874b0d5e 0xc08d8236833f 0x46e01980af0296) (w 0x370c3578c350245 0x285441780f3046f 0x46c378819d01c6 0x2bc00186450cba))) (q (q (w 0x20fc3f188330296 0x20b444b88a48007 0x1464071837f0ea2 0xcc0618a150dc2) (w 0x4f400180af0296 0x142405b86508067 0xcc41780fb1302 0x20443f18833015e)) (q (w 0x1bc4019c003079a 0x2be0a580af00ca 0xcc05785a5105d 0xe4a001c0031022) (w 0xe2c23c4033868e 0x13c45828406815f 0xe7429985910422 0x52e4fa809c8237)))) (q (q (q (w 0x8460ba813d11e5 0xa141c385062d 0x15442b440038372 0xc2a88cc3146e) (w 0x18742fd837c8633 0x27c0c843379242 0x284c1aa813d0462 0x38c13f845b0de2)) (q (w 0x288423a8e231502 0x4b41be86450cba 0x17640d6409f8006 0x143437b82d11502) (w 0x28dc04f882f0826 0xc2a88319066e 0x28dc58e837c813f 0x6b628a8b808323))) (q (q (w 0x25aa04fc003013e 0x28dc00142318aa2 0xfc4118840a84ff 0xc66001809f04fe) (w 0xc6413f87d906f9 0x27e41d8003013e 0x9fe41880a31081 0x1d6203ec07d0225)) (q (w 0x1c8c3238113867a 0x1c4c2d0869108ee 0xb0c37d865d0da2 0x370c32283850b46) (w 0x20dc4168e191072 0x146c3138cd90fc6 0xf5c5ea8a6a8633 0x28c2d584a5105e))))) (q (q (q (q (w 0x28a219bc6450dd2 0x10e41af84430022 0x4653584790de6 0x4441780f9019d) (w 0x51419b80e30332 0x1bd41fa84f5064e 0x130c32280a30cba 0x1f8c41b8841105a)) (q (w 0x4600183191066 0xe1438881051071 0x130418b86f707e2 0x20dc4168e6f0672) (w 0x20bc0ca88330fc6 0x22ec56240cf8d46 0x2b0439841059d7e 0xfc41f983f50633))) (q (q (w 0x370c0518a510e96 0x20cc420882d0986 0x27c00880cf0c16 0x156c25f40118006) (w 0x27e2d785b10b26 0x4641d80111061 0x1a8c067c29510c9 0x29446be8a26866f)) (q (w 0xd5622f86a31082 0xce407d803508d5 0x194c36e8355105e 0x1684348807d0002) (w 0x1bec32e86e90586 0x20e46e18645070a 0x1f8c41b882d1022 0x288425a43559066)))) (q (q (q (w 0x2ddc498435f825a 0xe2e42087411a5e 0x13443d4839f1261 0x154424c835f0716) (w 0x34da1c5c8410006 0x6541c584fd1cca 0x20b415080031bae 0x181c23a438b8006)) (q (w 0x6b400143939502 0x171c54041ad8716 0x28dc1f88413004e 0x15440d68e6f0b6a) (w 0x20ec4168003032a 0xaac71141ad8022 0xe7e56684b68717 0x422055c3230155))) (q (q (w 0x9a4394432397d2 0xdfc2df85c50ae2 0xc8c25a84b7081a 0xdf46dc88391c32) (w 0x1bdc16887e30e06 0x172c01a43238c4e 0x20bc03b84f901f2 0x4f4058876b0646)) (q (w 0x39bc12584fd0762 0x1b443f18833032a 0x272191c8370c8a 0xea656c83271d5e) (w 0x2ca438183270139 0xcf436343b58a36 0x16fc2e287590bc6 0x12d425b840d06fe)))))))) (q (q (q (q (q (q (w 0xed441c8e1901b2 0x13f409e80b10752 0x1b443f182890496 0x210437b82d10c8a) (w 0x13fc42243a9906e 0x1764549850f071e 0x12041908a650e32 0x1dc19c847d1d3e)) (q (w 0x210419783a9105e 0x1ba438887130646 0x168c37d874b0da2 0x20dc6e186450dee) (w 0x126430588330fc6 0x275c0c240778006 0x6b403b80108643 0xf9203bc82d1076))) (q (q (w 0x29aa191ca15151e 0x5de316858902ee 0x5dc25e8a1103ad 0x4f40ce867512be) (w 0x175c2ec88410646 0x27c28c8a19147a 0x9c41d83f10ed6 0x2102013c4311172)) (q (w 0x34dc0cf82c50d12 0x9c41783130496 0x65441987e3106e 0x33a2013c0810932) (w 0x22920bbc4310bde 0xfc404f42c58662 0x6b40138002813f 0x339a008c01100ee)))) (q (q (q (w 0x20b2013c4310bde 0x38c1c940118022 0x4406d4077909a 0x1d640848b548023) (w 0x1c5206dc331069a 0x6b623a8479084a 0x842189c2010a51 0x17c4310421191c2)) (q (w 0x7ac24182108647 0x335c3674211873a 0x288447f438f8aa6 0x145c1c74393825a) (w 0x59c594809c871f 0x301c55343a98a2e 0x107a1dac4010776 0xef62e285c10892))) (q (q (w 0xf2643e82951151 0xf2e27e8d270531 0x31c219bc33710a9 0x12f404643cf83ea) (w 0x156c324408d881a 0x3c4362834087a3 0x15fa1a0c0fb01ee 0xa6403d82470486)) (q (w 0xf5e37b8659094a 0x9f21edc265108d 0x20c43f1882d06aa 0x204407d882f0186) (w 0xf6c14b427d8a32 0x10c0fa807b0532 0x11c318868e8087 0x3c407b8199192a))))) (q (q (q (q (w 0xd1c049814a808f 0x10c0c04093813a 0x10e33e86a902ea 0x20dc41885ab1059) (w 0x5d62ed832a8297 0x21021a3c417144d 0x1f9217ec83105fa 0x62c4ad4355960e)) (q (w 0x14020c5ce8719be 0x294451380fd01ea 0x9fc420814b07ea 0x3b5c32286e9105a) (w 0xf6e37b82d1082e 0x240af83a3163d 0xe8e219842c82bf 0x68a1efc4331221))) (q (q (w 0x36d451e41a394a2 0x3458c43e592ce 0xfce2ad809c87cf 0x8e05480231915) (w 0x1214054c2b50061 0xffe00187c487f7 0x7e00f837d1b71 0x7a201c2711075)) (q (w 0x330a00fc59110e6 0x1bdc38885390a92 0x100c202c8a71a7a 0x20ec190850d0512) (w 0x101e35a8df48807 0x276449084bd025d 0x142c46185d90a92 0x10046dc412f8906)))) (q (q (q (w 0x20ec159812e8813 0x218a205c40307ce 0x229c3bf8409080e 0x143420183e70816) (w 0xbf2201c83b0642 0x1bec6978277006e 0x370c4c084010936 0xf4c001876b1362)) (q (w 0xacc41d840307fe 0x101e01c8e68806f 0x370c37d80df01a9 0x1f8c4198841105a) (w 0xa5a01bc0370806 0x179c06fc9170972 0x141c28586a90813 0x20cc41b81f50ac2))) (q (q (w 0x2104205c2b30fc6 0xdc1f384830806 0x14dc1494037907e 0x18845a987448807) (w 0x9c00e440f8c4a 0x2e6c6534027971a 0xa2418444138386 0x23645dd809c8837)) (q (w 0x10860fa88de883b 0x103e155840f0061 0x14ec42c854916bd 0x11e423a8331081a) (w 0x1584354829901c6 0x125a215c6f70e22 0x2b3402c442d8886 0xc221ac39d0dda)))))) (q (q (q (q (w 0x1cc046442b8856 0xe742db89f1096e 0x3ec50a8030811b 0x14341e7443f81c6) (w 0xbde17b8968879f 0x232220c0b3052d 0xe32221c749027a 0x1d2423e8a27028e)) (q (w 0x2721c6c031082e 0x12942148073119e 0x1e2402384750fca 0x15ac46c8295012e) (w 0x1bdc38885610d52 0x126c41b81f50fc6 0x1c442086331062 0xe3401b883b0a36))) (q (q (w 0x20c413f8a5106d6 0x1f1442086330ed6 0xf4c2b582891066 0x146c03885610cfa) (w 0x1c7a1c6c0371076 0xcc4214853b0a92 0x25c23c84750fca 0x1c442b086a916ca)) (q (w 0x11f405044298dee 0x10a401884171756 0x29441f8836b169a 0x7d4418827f0986) (w 0x20cc41b88410c66 0x1c41e9856b0512 0xe3401b883b0a36 0x18cc1e78a1c8143)))) (q (q (w 0x20ec37b87110b06 0x307c1aa438d806e 0x1c442b086a9012e 0x20dc01b81f50dee) (w 0xebc2308a2686ab 0xa8c2ec873905ee 0x2d341aa803108fa 0x294413683f106d6)) (q (w 0xe3441884c30146 0x20cc41b88410836 0x1bec357860b0ad6 0x1bdc3888dc30e96) (w 0xdc05082890376 0x50c3d31076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,16644522015),(3,98967590600839),(5,98967590600843),(6,1761313),(7,30239120105494),(8,113262180171807),(9,3568508561317665567574710873074544053856681994),(11,517972787932028935),(12,65890700316498841330507798),(14,995415378846400626),(15,76473450479735146689446002),(16,9150643533480057020530),(17,576949579437758370962864218254),(18,131955825270898),(19,9335174024062515658866),(20,1558357079889764378),(21,1058472920454586482),(22,579392512634829878631049125920),(24,14362787926),(25,8670938105125499658439),(26,1837523629521952844),(27,1117021915640709175),(28,118208171581585),(29,1053958324973297819),(30,1121513419297931378),(31,70730683825116388485349511),(33,130870426294833414276374550),(35,32040334496783530580992023),(38,1121514519010885746),(39,1058472920454709362),(40,465521978768795551508016021619),(41,14698537099),(42,109407246106646),(43,15704342561),(44,8670960626971927199878),(46,7932514332890752081946),(47,968389382498361479),(48,11437526317885521584153),(50,120410952581143),(51,132506923581645),(52,72845898136035275971076235),(55,7895918115859816964126),(56,139104932995279),(59,76171514199764863581839383),(62,10551893424771143294983),(65,1085434036555808800),(66,5132063720829256211825641298739257),(68,1117021915707818015),(70,581898014790398278840720031775),(71,138549069316129),(73,118211728761036),(74,16107921555),(75,7261870236195220250834057556320294),(76,12214255649),(77,1139543212648177852),(78,14228750536),(79,75264524660118316544573521),(80,8671005656369720647712),(81,68725584298016),(84,127007486034006),(85,1040451924875878514),(87,968387733029568626),(94,136903090692231),(95,1441255792728006688),(96,986406528108871734),(97,8338914727845095194738),(98,1085494517682479286),(99,126456119214201),(100,121510397894811),(101,950359589014364275),(102,8080642258478279213170),(103,623986767163104373684826267674),(105,1139477232084254752),(106,123323420671536547930693664),(107,409845160357314579),(108,58830448975883),(109,6774951275103083049049932136308767),(110,30226503031993018907582470),(111,6287846593079600353513666068660258),(112,1139547610426335346),(116,55009482455701102111481881),(118,50033617788953),(127,1085484072321990798),(128,1139543211574140983),(129,8080218887670598983702),(130,9187564018484416708722),(131,8892366588004559020166),(132,139103053766856),(133,1598832848935682120),(134,131955624124623),(135,886458763679773548575596142614),(136,72846304013949990973390962),(137,12322888955435275247623),(138,14942200488369695350790),(139,8080070268882895757334),(140,9297870667658014490654),(141,76473450479741194271842418),(143,76171477279255118197964914),(144,1121528812595175628),(145,3689583020616311783439),(146,26297162157928485549760538),(147,58830449360938),(148,139104395567159),(149,4464634533977927385120),(150,9298280541963484373107),(151,9335137998007966556216),(152,472934041403162658),(153,76473450479741743960539250),(154,6490997545790706143291930548224032),(155,113811735502881),(156,127243907144467899847467030),(157,1040445325859299417),(164,10276976397484404739489798),(165,846820508149536209131449016342),(166,930967483828753349902627930146),(167,284756435538831614969550995487),(170,34231312599528915859304573726594875424),(171,1121520566727778418),(172,990912328974418034),(174,9335174027361318961352),(175,8670956120620299018355),(176,15052993574142812094489),(179,71032915284526946693070962),(180,2454461270237474275926148485759008),(181,10201727009),(183,8356662278288005361759417547350045),(184,120410617782426),(185,9335169523759611019379),(186,37783396492995237396570144),(187,76473745654661923806494834),(188,623987673119707413600631259158),(189,12483526689),(190,15201202598604196995097),(191,583992998906572181208902639073678942453770),(192,1288047087694561294),(193,1139543211708235809),(194,139104396075196),(195,1540279456911474758),(196,569518312424578215683681878046),(197,72846303991413843578765344),(200,1139547611097522321),(201,1445673074652561430),(203,1085494517682487497),(205,76473745650166570851860680),(206,1288047087694594062),(207,298108124922625973995169074399780937130011),(208,544983388365463574),(209,309519467896949264999437090848),(210,76473745654661923538010226),(211,76171514199764863850987635),(212,121510733349021),(213,139103053611165),(214,1040451924875903126),(216,50033080918045),(217,9298276008123998036056),(218,224307419332680),(219,9335137985368885264541),(221,139104932995150),(222,986403230916870298),(224,30226503153601753919987734),(225,9187293788211378331798),(226,7637668203529170501777),(228,856725236946700783730016108570),(233,91819019944070),(234,94018043199622),(235,579424250811919991410277793906),(236,124804368777350),(237,222108060123170),(238,92918531571846),(239,986402131404865678),(240,99515601338502),(241,1751943688038268943),(243,1558296054712582170),(245,106394143082204136831901728),(246,9335137989766931775669),(247,563016481727365219),(252,56828776717747667420065048014642118690),(253,1324114369164140550),(254,1139547611097325726),(255,9150666050928169631776),(257,616566985831239838194300747983),(258,391843406298734606),(259,68724845707293),(260,626470506293146374778295804018),(261,7342539322225675383267823452913696),(262,1040418382992457758),(264,581898014790249660051473293334),(265,950359037580492934),(266,1080963971965771799),(267,5132063720829071798431397528649843),(270,163834346430474),(271,563016479982411808),(273,1040445325590577175),(275,1085496716705767610),(276,1625818158386462726),(277,43985767284767),(278,126454307012641),(279,130304208887976),(280,1139547611097522290),(283,309521583516890365980823404559),(290,2515303549404408924402198767779874),(292,1378131176279400466),(293,43432857034778),(294,9150666038282174070815),(295,20267163662),(296,102816485367922),(297,4192877687674215226488315869274474325018812470),(298,98968060395688),(299,26296202859673312393682958),(300,102816350888050),(301,837769598330101906),(302,4206132396422405898246),(303,76473708761182573553754232),(304,8338914727846504489074),(310,14020966716625668972576),(311,846816880043695580120248672326),(312,9335137998007966294048),(314,12987593325152213590048),(315,1058466322915647630),(316,55497297295264351977437296352259489815),(317,9335038901779036323954),(318,4746653361939104872796739340591127),(319,1135026965347696672),(320,104580717310630175957442586),(321,3948067152569081389070),(322,30226503153600104652603417),(323,76473708761182570533019680),(325,26599578134303431016497166),(330,7932662951678455308314),(333,1040445326933696657),(334,11437499269896189689875),(336,1121528814138876018),(338,127243907139973097386860582),(339,1139531116342476954),(340,1010265462141132819009291018272),(343,15089981642828732096546),(346,15503909071),(347,871547570278475301141528969241),(349,7139655793883602187047981612793885),(350,132505379938511),(351,9187564044872695849074),(352,76473450412163007182512242),(353,409868250168680467),(354,120410952581191),(358,9335174030107010637969),(359,98967590625448),(360,3449203),(363,9335156003616356540603),(364,517972787932479526),(365,9335070435223637811314),(369,513458189967294495),(375,4575242923781300437020),(379,886440332763672841439801040966),(381,30225174866419711819833354),(382,106394770402113085706289184),(383,12483543073),(384,76473450461721847154524317),(390,1080992561147732067),(393,1040430481513177223),(394,8671010155020405497970),(395,463918595677175822),(396,517269244932250203896350320231958939533384),(400,1139543212648317114),(401,136903493353586),(403,1135044011469906035),(405,37783396497498837023940640),(406,1121528264047370354),(407,1585335793613381664),(409,391856603189739542),(411,5050859798153757737660648685559834),(413,103375480398456633684475911),(416,193140409412957761349448032266),(417,12027736546106405347334),(418,12027736550504451858438),(419,563013181447528522),(421,1085481323139833991),(423,1010265462141132813510994296857),(424,9150548930945954291766),(425,1139543211104665800),(429,936862535235395729),(431,76171514199764863850594419),(433,596753294007457792766359249038),(438,5132046381810393322148721674608672),(441,1139547611097276530),(442,1135009371148722291),(443,8338914727844826472562),(444,128657693171867),(445,8523382168583935721586),(446,132505379938449),(448,123624471534819487812698144),(449,389297983337212001704737635417069237452806),(453,136905372786745),(455,8892389116447519326322),(456,131955422781641),(457,623997044324491785664011559027),(460,42041723987024818570454581914920632434),(461,122414291183437625738649622),(463,76171182131347190535766170),(465,120410952900755),(466,76171477058551791911485472),(468,596758131850837812301245366386),(472,43435876941838),(474,8892384605701469159569),(475,1630361895557537869),(477,132506990534801),(478,916177787546131378791088799762),(480,2332729671694228797331117286088726),(481,1139543212648259791),(482,9298280541962208911484),(483,113652235457531251960594505),(484,623991301078208245861194129434),(485,6288116491816483679071803713773590),(486,136351925583929),(488,9187564046525453377748),(490,8043744285425212391538),(491,2332742053813523996022276574404630),(493,343042845583260168613971131465170812330016),(494,1504246261309063182),(495,120960977658003),(496,1504245711217672206),(497,517972787999858726),(498,76473745587089785239273586),(499,704545),(500,12987642854854053462048),(505,1121528814004502732),(509,1040445325590601753),(511,16644522142),(513,93700089475438910080737318),(514,626472622171607642004276576354),(515,9150422817512340201561),(516,51510120437482801327419310979754016802),(517,8486340012164682285111),(519,7505108117011517682355288492417074),(520,8671010164365583343730),(521,5050745891045642769239154279718942),(522,1058472919313989746),(525,12483543095),(526,5132066196407472397690141375299699),(527,12470404365078758055954),(528,57181517660215),(529,3689583020615439302662),(531,118211795902578),(533,5050775608254090963024653404487718),(534,527398728199910118375115259928),(535,117112149532786),(536,120410953375858),(538,9298240006267967594703),(539,120410684416114),(540,69521278363136448215449715),(541,8670956116774760177821),(542,963886882650996851),(543,8080493622092819062807),(544,11437233557519047376915),(545,708172734943746073946409402399),(549,2089335804690251615226250368565254),(551,264946977058585738679398121486),(556,75264635367615903786565664),(563,193520221159456),(564,1540279456911474710),(565,1540279456911376406),(566,1540278906820018198),(569,118207768846450),(571,901329760961706433389148102732),(573,8523413693780991590534),(575,136353804386393),(579,8670960626971792859293),(580,1245217),(584,1396146123605024790),(589,1085496716705276043),(594,17594266599438),(595,16926990841650492131688462),(598,128103306305670),(604,4206308037359239970839),(605,1058456975187476648),(611,13208954238642357321766),(615,1837523629790265373),(623,936862532618035271),(625,9187316319954417287321),(626,9187564045424532250829),(629,68727262109756),(630,1139543211641364653),(633,4243161013453393764378),(637,9335174026812032729202),(638,43432857034774),(641,1017933926738837618),(642,9335110971468507898056),(643,563016481593032760),(644,30790016974870),(645,66528238829624),(648,194620672491619),(649,194621209395299),(650,15705333875),(651,129208120270962),(652,15705358563),(653,15436898419),(659,8634058098081557733406),(661,1139531116543623282),(662,626472619109074267067579105310),(665,9335110967620418527346),(674,391858252256043039),(678,197919140266056),(679,197920146923592),(684,131956831862823),(687,1080963976328306711),(688,432),(689,1139547607003398258),(691,139104396083388),(703,3948053620326769246214),(704,1441182670641324064),(705,75264524660120517112094834),(710,490950638600355874),(711,139104395829436),(717,1058458625931436205),(721,416),(723,1135039063399170220),(724,96725355219765863794286610),(729,1441218405239021600),(730,1121528813870309490),(731,1058466322848104590),(733,100954161428939081547038734),(739,134705409843314),(740,503677388511116232133760281814015020556322),(742,8486213926214160539698),(744,2028466292051599846406918072688663),(745,134154512908402),(746,19109802627393729415829663466943430688),(747,124258908258418),(750,212942008510136900825406062598),(756,74962034874184199735730190),(757,1139543212648104124),(758,8892371096552592826482),(759,139104933027954),(760,136905641074802),(762,139104664330354),(766,48384350765078),(767,1121531011081502901),(769,123624471534807939987816480),(771,1135041810433212531),(772,1135043461982617780),(775,75264155635162102235725938),(777,4685796232327918672635962653196402),(783,1121530463137374361),(785,9187564043223227007144),(792,1823976541990764550),(793,1058470171944542394),(794,623997044324473768516387455091),(796,164713282785576419195440857789105092943895),(801,9298212975317508284491),(802,428),(803,1751918947952836614),(807,213311967100962),(808,4206308042307042295826),(809,1841990940500246534),(810,1787984033285242952),(811,224856839192610),(812,3449143),(813,136350046027809),(814,3514655),(815,3547439),(816,424),(817,30238918754318),(820,3547417),(823,35063091961364546388115530),(824,139104396075069),(825,3383583),(830,3547423),(831,472934040799182882),(832,136905573703833),(833,96723400707168341942788128),(834,3187043),(835,3186983),(836,139104932528242),(837,3186987),(838,1824012830304206920),(840,10551947481160811274251),(841,963883580156223566),(842,1062978720179241074),(843,3186995),(847,3383607),(849,9335174017465445892210),(852,3547447),(853,16926990841650492131721238),(857,1058466322848489614),(859,3547457),(860,132506990575761),(861,2028471242300489109506482273075206),(863,3318099),(864,1747451636638908488),(866,1472695771055865862),(867,16322417255883433553510406),(868,13208990254245236752422),(870,1589814654229069838),(872,3514703),(873,842271545871089778),(876,846853145309220565352855535686),(877,3187027),(879,711649014735487006),(881,3383639),(882,930967483791859861755208859682),(883,1085496716705505425),(884,3514711),(888,17594266632214),(889,64985297241889629805297678),(890,3514715),(891,420),(892,1035908187906162790),(896,3514721),(899,131951194357894),(903,3383655),(904,3449191),(905,3416427),(912,3481963),(914,1017933926604423282),(916,558506282278354978),(917,1116972981198831736),(919,3416435),(920,63140865398124028221031242144504447048),(922,409845160357371918),(925,76171477031510404481728626),(926,1053941280395296874),(928,75264524642054433703165984),(931,14942272545964605792262),(932,10551929453568162258970),(934,563016481593065532),(935,68727262249052),(937,3416411),(938,5906235424),(939,23878351220444054044270614),(940,1504245711217672223),(942,9298276030116244635762),(947,9335174030109292347470),(951,1396146123604959254),(954,1139547610761887858),(964,1085485721588998279),(968,120402764980251),(969,8043600154838469697559),(984,9335156015712461103312),(987,3800479667736824397834),(988,8782565635006296249892509514383366),(995,76171477279255116050219122),(1008,819735405792378934),(1010,102264380407942),(1011,74962293205176722878677106),(1013,927840490828922958),(1014,1040449725651320982),(1017,981864992377716826),(1021,1139528917520367730),(1023,1139534964968824946),(1027,76473745587107379573063794),(1031,1135006073687965820),(1033,1837537374155546696),(1035,1823976542863245327),(1038,14351814606019314769930),(1042,1058473471284658290),(1045,63140865348599776672078855759836143650),(1050,1139542659805175976),(1054,9335020892325443477618),(1057,27202085446041802861789190),(1063,124259646742642),(1064,32156760415885819247750630545068359802523874344966),(1068,63779392602162),(1072,124259109585010),(1075,123323420671525002253295648),(1076,1666451723256750181),(1081,1139540462795399282),(1082,1080990366620385302),(1083,1062978718434410635),(1089,1121520566459342962),(1093,1035926881885814886),(1095,1585335794216992797),(1097,131953476337832),(1098,8855473083354129309718),(1101,1116991675178483832),(1103,1058470171944542378),(1106,120410953269362),(1119,986399381619105906),(1120,1504246261309063238),(1121,66527433523256),(1124,2941249),(1127,1058459725644046478),(1128,2941215),(1129,3449209),(1138,4612167953620597465117),(1139,68725382578205),(1141,1032479775976032704315389599826),(1142,37783396492987540009615392),(1143,1058472916629209118),(1144,1288072926284996630),(1148,3481959),(1149,76171514199766513923932342),(1152,118211460325511),(1158,114363101986887),(1162,8043712770668483002454),(1163,1396182408629731366),(1167,132506923434157),(1169,9298140884735168348190),(1172,2892097),(1173,3481935),(1174,963870386419859479),(1176,86322065752154),(1177,10604380193),(1179,1134987379708313724),(1180,837756952402681990),(1182,1139531116141191322),(1183,3481903),(1184,199018785882147),(1187,36574286156372784414244886),(1188,11843201539279130247199),(1189,1292563332980850710),(1192,3449175),(1194,927841589400092687),(1197,1117010367546597430),(1199,3416445),(1200,1017933926738862194),(1203,1139547610090455154),(1204,9187577556224219463794),(1205,139104932921458),(1207,76171514199766513923268722),(1209,1053963273782313099),(1210,8486484121853924925523),(1212,1062978719843827884),(1213,8633787858466026315806),(1214,9335174030106943537182),(1215,1040455773166624950),(1216,4026990624),(1217,1630362445917470759),(1218,941365585442832528),(1219,1121520564580032626),(1220,118211795402866),(1221,118211795673235),(1223,113813212414094),(1229,1040445877024596103),(1231,32989040082969),(1234,1035947773277192231),(1238,9335038907277064642675),(1240,102264178589726),(1242,9298275992726473170974),(1243,1117021357562339383),(1244,1630414672786972770),(1245,1035946126091075698),(1247,136349642858551),(1248,1396172513092231190),(1251,1612345298024710199),(1252,129207784136843),(1255,1139543212648317098),(1260,1139544862318485724),(1263,986406529451647123),(1264,990912328639144083),(1268,138553096110173),(1269,1585333595462623264),(1272,1058466323049865370),(1275,9335169523209788039283),(1276,114363102093451),(1282,12618090908207934595091),(1284,71032952232058840738758770),(1285,62476251402708055084323335106105638946),(1288,120410952753266),(1290,120410952876146),(1291,1139539913039519898),(1292,1099002568590942322),(1296,9298280541963484291187),(1298,481935743771099215),(1299,68725584314442),(1302,1099007517198532722),(1305,1441220603993653277),(1307,136905372786896),(1310,1139547610090717298),(1312,1558314196654440474),(1314,1058470170803519626),(1315,1139539913509298381),(1317,1585333594590093344),(1318,8486488680436583743688),(1319,1085496717980688557),(1320,68725584363552),(1324,517973337956999210),(1325,1139547610761625714),(1326,14430126215),(1329,114363102478471),(1332,968389382498762887),(1333,1035946125889749192),(1334,8486466158589753508040),(1340,8634112156672664846374),(1341,1139534962686836850),(1342,8560329705974331457736),(1344,136905574195431),(1346,1121511768487010418),(1351,1049459124130234482),(1353,891425031574011810672575840326),(1354,986403780672577675),(1357,1139534963089514610),(1358,1139547609687883890),(1361,8338910223695174844530),(1365,8892389092256384262289),(1366,9335174026812368273522),(1370,990912327095312498),(1372,198468560125986),(1374,626472622171535567917967384691),(1378,102266662387880),(1379,579425459663930110651060027592),(1381,1139544860908806301),(1384,9298240006267967471818),(1398,7018293141067373108565363972071506),(1400,118211594018951),(1401,8634067138824910782578),(1405,1139535512979595432),(1408,1085494518957662409),(1413,127008022667399),(1414,9187537010630480781426),(1417,1058473471284396146),(1424,113652309244507546731610184),(1425,168229104672791),(1426,1121528814138876077),(1427,916177787583101432530488442964),(1428,1085496717980950733),(1431,1058466873409495179),(1432,127008761258150),(1433,1139540462862295195),(1437,127008022642823),(1438,9335137998014275797193),(1439,819742001720664094),(1441,1135020366264647741),(1443,990912328505090187),(1444,932325396946477086),(1447,4612231004563861405727),(1452,1139531664151781490),(1459,1044962122311057576),(1462,10551929453568162258958),(1463,1085496717980852429),(1464,1121528812594897041),(1465,8670987640872774353051),(1466,1121523315976560841),(1468,139104932405362),(1472,136905372786914),(1473,1017931725836279922),(1476,1139527816330846322),(1477,13208990287230585585702),(1478,139104932823154),(1486,132506654998697),(1487,1121528814205788361),(1490,71032915262005098922950770),(1492,136901345615986),(1493,517964540790104090),(1494,1117012560395837527),(1495,108207494967665988297711720),(1496,195170025242658),(1497,981886980529446987),(1498,1058466322847948881),(1506,13651153627726985224245),(1517,50033684906013),(1520,1000370411501929863999379488800),(1528,7018337715373481954044637315301468),(1531,108207753123015370616922210),(1536,136905372278937),(1537,136904701190297),(1542,445884951620042758),(1547,12765664862997775466522),(1548,139104932528309),(1551,118211392749703),(1552,6973711533054328791094),(1554,136351656902713),(1556,563016479981961241),(1560,8043600130098720235574),(1561,1085481323206942862),(1562,1441220608355901472),(1565,139104395829393),(1566,819754099772031030),(1567,9335137963375833579550),(1570,7637771781922016583734),(1574,10551947455322220896270),(1578,1040455772025569414),(1579,127008023109782),(1584,1067467474789310606),(1586,118207903088787),(1591,1135039063399309484),(1593,1040455773166624934),(1594,132505044328590),(1598,9150638968851158327395),(1600,1121528813870399654),(1605,1049465171377447046),(1608,129207784546474),(1609,113260302041103),(1610,56628540162062),(1617,213313578180684),(1618,8486430102296889712670),(1619,810742502202261534),(1621,1116992773749678110),(1622,1135039612953886892),(1627,995415378779332754),(1629,1139539913509134509),(1635,8634112154473641828406),(1637,7933045807683017572498),(1638,136355549462585),(1639,1085496716369961130),(1642,13208337187767973437495),(1643,1085494518957547689),(1644,9335137998015014060238),(1645,136905372827879),(1647,6174670880),(1653,136905372598441),(1654,9150287688078612226075),(1656,990912328639144093),(1660,1135026963468754974),(1661,11437526324480443850790),(1664,9298240006262598221958),(1667,1135026966689980494),(1674,9150404784419448447030),(1679,4219186907963404098265497017106462),(1680,1058466323049701515),(1681,1139547611097522345),(1683,1035941176207327271),(1684,9187564043226314096808),(1685,131955220013071),(1686,131955221053455),(1687,138550948626493),(1692,8486186851288941322263),(1693,1630414672786972714),(1694,1117019163639873575),(1695,132506722099345),(1698,711652309847171095),(1699,65889777709046191922167814),(1700,11437373169657520111647),(1708,66498484090639526938230929),(1709,9187406391946964574286),(1712,1842040973782655010),(1724,1058466322915647623),(1731,1080990368231252039),(1732,1085496717511073962),(1733,136905372786805),(1737,1139543212648358057),(1742,1612416773058781222),(1743,13283268087715086483494),(1744,767614100285683726121861111835),(1745,117660227412057),(1747,896306371839117322563598729258),(1748,61479310120983581885907998329176211490),(1751,8195009592078595304595242908794914),(1756,139104396075216),(1757,8671010166567827783815),(1761,413),(1762,7674624745370176069774),(1763,139104060121269),(1766,1085497268072161425),(1767,139104597016669),(1769,132506654941329),(1770,66497856761726133561598092),(1771,1139547611097555175),(1772,16712007737),(1773,15054155518791203438630),(1774,886401339703400408729478545442),(1775,1116992773615460380),(1776,1135043460169924701),(1779,1085494517682217105),(1782,9187527987488173162550),(1786,13208332681419566997559),(1787,9187564045425673265355),(1790,1121528812259319953),(1793,139100905865373),(1795,139104932503705),(1796,136351656837177),(1798,9150404802557564420126),(1799,16174096465),(1802,11807051246232075173920),(1803,163834346430491),(1804,1053968769125081187),(1805,3948013102772724670478),(1806,66526292607008),(1807,224308425990216),(1808,70730204155700334916419614),(1809,136905372786872),(1810,3948067150369521065998),(1811,85214298890254),(1815,9297978718315480530976),(1819,563016479982411856),(1820,5903674260600472608903),(1822,1085481323140030609),(1826,119857371365409),(1828,1693419987324821559),(1829,1135033560404377661),(1830,1117005969499996217),(1833,128653464518689),(1836,8043185786288417079348),(1844,136353804664921),(1845,13208386729564038815799),(1846,981883686357368922),(1849,10604445729),(1850,1117005967486820430),(1853,1135043456009175133),(1859,6174736416),(1865,1058470170803527819),(1871,117660227666009),(1874,120410953146515),(1876,12483493921),(1886,75264524660114467851583518),(1891,10604478497),(1892,113260301500449),(1893,1139531116342124698),(1894,126454441230369),(1899,203417369329699),(1906,139104396075209),(1907,16107421729),(1909,126456052187175),(1910,355814609279770649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3474f80ef02f1 0x1892077c2890062 0x20c20bcc32307e6 0x30ca151c841068e) (w 0xa8c1bf876b1362 0xbfc0ca83e707a6 0x28428d80710c66 0x5aa0cac0371076)) (q (w 0x247c25d808b1752 0x160c1ce827719d6 0xd1e20084de82d7 0x8b4200808b1b89) (w 0x152421081af0eee 0x17c44b4861d0a1a 0xf542ca8b9f013a 0x340bc82c9058e))) (q (q (w 0xc24244816b0512 0xa240508195044e 0x272050c0371076 0x23020b5c327149a) (w 0x20b419c8cd51c1e 0x1c4432286d1106e 0x57c522837f0dee 0xa24594816b0062)) (q (w 0x146c19080a1006e 0x10b20afc41b1076 0x29ac6978439133e 0xc43b583270072) (w 0xcbc1ed8a5107ea 0x20b4418884104fe 0x1bec30582891066 0x28420d815f1b86)))) (q (q (q (w 0x20ec28d8321006e 0x3d40a48baa832b 0x52c261838701fa 0x20b441888410546) (w 0x6fc0dc815f0fc6 0x6541f386450dd2 0x20ec050851b0642 0x143416289c681fb)) (q (w 0xa2437b87110186 0x27c051414b906e 0x9c0a588311082 0xdc05080fd1076) (w 0xdbc23e810a813f 0x335419781a30a26 0x20b442083391bea 0x370c37d8833106e))) (q (q (w 0x1ae2085c6f70e22 0x1db40bc83230b26 0x2842b5810a8297 0xa2404f803101fa) (w 0x296c1738458813f 0x27c2c885ef0eea 0x27e07e80371076 0x42e41b8df51059)) (q (w 0x17c40afc37d0b61 0x14343b5854912d2 0x20dc416810b19aa 0xdc37b87111076) (w 0x3f404f83e70512 0xf442d840378142 0x9d204fc37d0d72 0x1f72050c6831252))))) (q (q (q (q (w 0x3f6241812f0a0e 0x14bc14482870749 0x119a0cac83b006e 0x4bc0d942279056) (w 0x3441f83cd1cd2 0x65441d828907ce 0x145c190883a825f 0x184a0cac037025e)) (q (w 0x145c015804f0822 0x79412d87c6845b 0x47c2a9843716ce 0x47e28b81670752) (w 0x8b46e186fb05f9 0x20ec08f808911de 0x6541448037025e 0x1bec3a582268113))) (q (q (w 0x142c3548402823f 0x152458941678ac2 0x145c0b388c303e2 0x22415983e70906) (w 0x22641f8037025e 0x20ea097cdc71831 0x59e01b80891bae 0x6560b385a712f1)) (q (w 0xd7c1ef89c903a5 0x150431a802f025a 0x6542a88c810726 0xbe01b81670112) (w 0x2ca41cb8b73073d 0x69a017c167005e 0x336c41d41958af2 0x20ec0ca80370112)))) (q (q (q (w 0xbc01b81670112 0x388c60184e2805f 0xad4017816701de 0x3be01b80891076) (w 0x388c60182c70c45 0x59e0b38840832b 0x33ac71184e30f19 0x337c17583f1050a)) (q (w 0x20c441684c30e82 0x3bc0b387e31066 0x20ec0178089006e 0xbc0ca8ea8805f) (w 0xbe04480371076 0xdc0448b251075 0xdc451b402f805e 0x209403385f1013a))) (q (q (w 0x145c41d855112d2 0xa2401b8089005e 0xde18688a2805f 0x2264d681090335) (w 0x63422a80d10879 0x20b2077c4db1d96 0x20c460b803f070a 0x4f449c8151010e)) (q (w 0x155c4b540879072 0x187c7018a9d0356 0x8c1ad41518bde 0x272011cd3f0802) (w 0x120c06941678692 0x1dac20380828337 0xacc41d841b03cb 0x15fc1058a58844f)))))) (q (q (q (q (q (w 0x195c2a5801b099e 0x2ebc53c80b30486 0x20cc41c8e190f52 0x7d414b89170fc6) (w 0xacc0178289106e 0x1bdc38885610d52 0x1ea2105c5a30e26 0x20b43f188330576)) (q (w 0x123c09dc13b045b 0x89c10580830916 0x1c0415989810c4e 0x34a105c83b0c8a) (w 0x822113c76b080e 0x34c24180310186 0x1464159883b0512 0x22c011425b805e))) (q (q (w 0xacc113841a8047 0x260412d822c844f 0x123c24586450e02 0x82c159822701a6) (w 0x34c245848f0276 0x19144c08701044e 0x1daa09dc83f0566 0x38644e3810b068e)) (q (w 0xf9c41d810b906e 0x9a425c420b805e 0x7d42858917052e 0x1f8c41988371cd2) (w 0x89e2b086a90566 0x106c37b87110416 0x2d9a116c13b001a 0x71462a835d19ae)))) (q (q (q (w 0x4e404380e31c72 0x20ec01782890a2a 0x379c18082c0810f 0x15c209cc83b0512) (w 0x16242868af31766 0x30ec0d58a7d013a 0x20ec0178dd30b5a 0x15240438139105a)) (q (w 0x5ec7348e490ed6 0x340d7841b1d52 0x1bd437b805707ce 0x1c4c6e1873f0c8a) (w 0x4ec116802f0b46 0x90c1774087907e 0xf9413986888273 0x2ae42a7413b92ce))) (q (q (w 0x260409c829282f7 0x377209cc5610d52 0x17244c0813905d2 0x1f8c30586271c32) (w 0xb4438881f51066 0xbc41b80870dee 0xbc14485190276 0x348c69441ab810e)) (q (w 0x5de0bb86a2838b 0x15440e2851512d5 0x20ec01782890356 0x14540e241ab810e) (w 0x20ec043802f0512 0x1c4410582fe845b 0x146409d81ab0dee 0x4ee043802f0512))))) (q (q (q (q (w 0x4ec2a8896b045a 0x1daa043c83b010e 0x6cc73483750072 0x1f140438289107e) (w 0xbac6ee413b8006 0x1c446e186af0622 0xab46ee41ab8dee 0x20dc42081f50356)) (q (w 0x1c443f188331c32 0x182c01780870dee 0x42c17f413b8276 0x1c4409d83e71076) (w 0x2b12085c02f0dee 0x1e344c48ba916e2 0x3ec0758dfd0062 0x10c3b580e304fa))) (q (q (w 0x42c41d82890006 0xe41b802f0ac2 0x39a43b580391a5d 0x210441f840b0b66) (w 0xbac25c4039810e 0x1abc1888293052e 0x4ee2b086a91b86 0x22e1dd808b18c1)) (q (w 0x176406184eb1061 0x219c01a86210062 0x1dac1be808b105a 0x195c37d85190512) (w 0x5e41d68323055a 0x20dc0fa813b0556 0x42c3f188331082 0xc3e280391076)))) (q (q (q (w 0xbc0438dc30d5e 0x3fc19884c68007 0xc2c0014039857a 0x20cc42081f50276) (w 0x1f8c41b80870216 0x22e15e82028007 0x340858227107d 0x6bc01140c38006)) (q (w 0x8e41d8003001a 0x5220afc15702bd 0x112c1408a25016a 0x15240af88310986) (w 0x389466a807900fe 0x6fc3b58023105a 0x20dc42082ff0372 0x146441d87e31066))) (q (q (w 0x1c4432286f50216 0x15c1f380870dee 0xe0618003005e 0x34ba011c1570115) (w 0x20fc1e685b303ca 0x20ec6e186af0512 0x1b6202bc3ff010e 0x76c33f86bf06d2)) (q (w 0x42e6b081b48187 0x1ba4061c4990185 0x17942f38e490c8a 0x370c39f82b30c32) (w 0x4c60988e3682bf 0x18642f3815f1062 0x21046d18e490366 0x14bc14487e31066))))))) (q (q (q (q (q (q (w 0x21c6e1873f0006 0xacc02b83e7001a 0x25bc3b54057907e 0xbc02b80031076) (w 0x20ec47d8515010e 0x15c1448003010e 0x74c6404003805e 0x262c04e402f83b2)) (q (w 0x10942384057864e 0xf6217803c810f 0x2042063c137018d 0xffc001c3070006) (w 0x14540dd88fa826f 0x1acc14d809082bf 0x14c1ce80590212 0x24665b8b8c80b3))) (q (q (w 0x146c0388b6f00ad 0x29b41bf82a280af 0x126c3f28057105e 0x28c1f8876b064e) (w 0xc2405e88311082 0x146c41d80710c66 0x1d9c41d4057826e 0x29b20d5c3d3026e)) (q (w 0x3a942ad85891372 0x1dac2008d3f0776 0x2f441c8e190fca 0x1c4c029883b0612) (w 0x6ce02b81370b46 0x195422285e111d5 0xdac1db83f70dae 0x20c40518a510986)))) (q (q (q (w 0x20cc41c8e191082 0x6cc2d1871307a6 0x1daa02bc1ab00ae 0x6ce2a881ab9a7e) (w 0x15e41d8057026e 0xc243b586e70209 0x41602b81371076 0x8e28c82610045)) (q (w 0x134213829f08e9 0xed42f88c8b0c42 0x15743b58ac516e2 0x8c15f80bd0356) (w 0x15c09b83091076 0x4dc41d81b3020a 0x46008800305fe 0x1f12011c32f069d))) (q (q (w 0x25f2008c2ff0022 0xae4394404d859a 0xe001801080af 0x38ba008c5930b5d) (w 0x24451e40bd92b6 0x41612880028123 0xa09bc2f30005 0x88400141ab85e2)) (q (w 0x6d611280028367 0xa0dfc6d30005 0x58c001416582ca 0x56e0ad800282c7) (w 0xa0a9c1530005 0xbe400141d385ca 0x80e181800283cb 0xa105c3050005))))) (q (q (q (q (w 0xb84001422185be 0x89e1698002844b 0xa116c2d50005 0xbd4001425184b2) (w 0x96e16e800284b3 0xa130cb2f0005 0x2ccc0014269917e 0x9d616d800284e7)) (q (w 0xa13ecc210005 0x2a54001427f93c2 0xa164c380028503 0xa143c9f70005) (w 0x3484001428999e2 0xa7e54280028537 0xa151ca9b0005 0x166c00142bb956a))) (q (q (w 0xb065558002857f 0xa162ce930005 0xb5c00142cd8876 0xb5657d800285a7) (w 0xa16bccbb0005 0x2e0c00142db949e 0xb7e565800285bb 0xa170c4ed0005)) (q (w 0x277c00142e5890e 0xbce41a800285e3 0xa012c0250005 0x331c2e2400380a2) (w 0x14607880b3016a 0xddc4b08a5d0e75 0x213c4b940b38862 0x286421880b30c12)))) (q (q (q (w 0x34542df40b392c2 0x229a05accc71052 0x3a440a42f598fa 0x1c5c54942f981d6) (w 0x2f6a17ec81d0682 0xbfe3d3881912b6 0xc0629285230e9d 0x2fda0a7c483029d)) (q (w 0x39340cd43038a1e 0x1f4726430590c6 0x3ec3548d490f72 0x1f7451987a280fb) (w 0x1be2183c7db167e 0x1512184c16302ca 0x9bc5d6895b082e 0xc2e32286e90062))) (q (q (w 0xc42186c65301a9 0x134447643219292 0x209c41487a712b6 0x206447287a6868f) (w 0x1f0c4108829102a 0x1f5c12681fe86ab 0x15646668d4886b7 0xd6c1f380990fae)) (q (w 0x6721adc6f70cb2 0x74a1aec4a5008e 0xdd617383718482 0x35241cd82ad03b5) (w 0x220420e803101f6 0x1cc6968a470b6e 0x1bdc32e865906ba 0x20041ad851b0c8a)))))) (q (q (q (q (q (w 0x228c41187d71122 0x15fa1bbc56b0ab2 0x260402880f705d2 0x9142e4813910ea) (w 0x198416c872f11f2 0xddc01b88ab0b46 0x1f5c41188a30ab2 0x182c31388011122)) (q (w 0xab4149413986b6 0xb0c09143778486 0x233c4408ad106fe 0xd740398d2d086a) (w 0x1f5c400877b0ad6 0xdc6ee43879122 0x23e432c8377070e 0x191433086f70cba))) (q (q (w 0x224441188a30ab2 0x182c28d81391002 0xd6e773813986b6 0x273c2c8822d02e5) (w 0x185a1c3c35b0a36 0x123c38b85df0a9a 0x124069881d181a 0x162402885730aea)) (q (w 0x8e40b984a5033a 0x16cc45082e7047a 0x34f40fa81f30566 0x1abc322865d0396) (w 0x19843908dc30e7e 0x205a1c6c6f705a2 0x22340ed8917048e 0x1fa21cdc7fd115e)))) (q (q (q (w 0x14841bf824507de 0xb641f181270662 0x1cc040839b0a1e 0x1bdc32c8377192a) (w 0xf8c290857e8737 0x12941ae805101ee 0xddc16886450cba 0x8ec0e686f70cb2)) (q (w 0x8fa1cdc39b073f 0x76c07b857f102e 0xacc48b8297048e 0x1fe444488a71142) (w 0x189c1c683770736 0x1bdc32c8661127e 0xb9c02b8310871b 0x49c2c483b302e6))) (q (q (w 0x370c357862714b2 0x1a642d485c080af 0x15fc00085dd0bbe 0x2054028801b0672) (w 0x1abc11d8d3f094a 0x1da437b82d11b86 0x14f4410821b0fbe 0x206c11c85390a92)) (q (w 0x207c33088f9198e 0xe9620083ec82e7 0x209c410817300ad 0xe343ef881f198e) (w 0xb9c10c837082e7 0x25ec0fa80570526 0x1f6c3ea8b3f1c1a 0x5cc3df87d30f86))))) (q (q (q (q (w 0xd6c1c386f70cb2 0x3364772815c80af 0x57603880670b22 0x1de439e8dfd10b9) (w 0x1fa41dd876482e7 0x296429082450b12 0x2040b98e6b05b2 0x7d41cf81f5192a)) (q (w 0x1e5a0b9c66111f2 0x216c77683719802 0xe1e44587771bfa 0x5ce313812902e6) (w 0x7dc1d986471945 0x24fc11f8a59024e 0xcf4114438d8cc2 0xe3411c82d91b3e))) (q (q (w 0x13f404080b101b2 0x331c41081bb0496 0x189c0b987df103e 0x5ce33088f90c16) (w 0x5cc3e18129187d 0x146c02b860b02ba 0x1d417d405786b6 0xacc1ae8377052e)) (q (w 0x197445e880d113a 0x7d437b86590c8a 0x1974127835c82bb 0x5ce330893f0c8a) (w 0xb3c12a80bf03a5 0x14840e88236817f 0x11e4198853b0a7a 0x198447c80e301e2)))) (q (q (q (w 0x5cc159829703ea 0x1bdc32c81f50ad6 0x193c40e82968453 0x393442b87e906ee) (w 0x1d404086f70cb2 0xc41598d48859f 0x7d437b86590452 0x8a62b5805702ba)) (q (w 0xcc41618c0d0a79 0x22141f583ed06fe 0x1dfc1bb85b70802 0x20403a822910c6) (w 0x7d40b9807300f6 0x198447c835b0ad6 0x42a114c6f70cb2 0x282c2d9433d86de))) (q (q (w 0x229c45485db0566 0x1cfc11487f91112 0x8a602b8dc30d5e 0x16cc30b833d0c31) (w 0xcf615986af0e7e 0x325469f81e30f91 0x91c1aec1d30432 0x185c48b85490482)) (q (w 0xbac39f86590c9e 0x370c37b876305ce 0x1f7459f81f51302 0x1f3c3e989b50fb6) (w 0xd6c02b82290f7e 0x1d644f88e4c8453 0x1d1c02486171032 0x7dc3db85310a6a)))))))) (q (q (q (q (q (q (q (w 0xe36413881b0fbe 0xe341cfce17047d 0x92442c85c1081a 0x76c327868b0d2e) (w 0x15ac252819d0162 0x1b4432e881b0fbe 0x24fc6e1873f0c8a 0x92637b82d10cc2)) (q (w 0x20641f5837f0585 0x255411b85b70802 0x1da461a824900e6 0x209c68a8dc30d5e) (w 0x206c40f87c31052 0x15c1ad82290fbe 0x86c17d83d68453 0x227445882d9048a))) (q (q (w 0x19640fa8cfb101a 0x14840ed42c38dee 0x3dc10d8e6b0c62 0x93c64a817300a2) (w 0x198447c893f094a 0x19640fa8cfb05a2 0x194c6ed42fb8dee 0x325402880f70436)) (q (w 0x7d437b82d1094a 0x107a1c6c66111f2 0x1c5c38d86db0e8e 0x2164222836f0a9a) (w 0xa3c14885070c2e 0x3dc2ed8dc30e7e 0xea62bf823e86df 0x185a1b7c36f19f6)))) (q (q (q (w 0xacc11b83af8a42 0xb446e1873f00a2 0xbee17d85db0dee 0xbea1d9c4011219) (w 0xacc14b8293039e 0x7d437b86590586 0x2041d288628587 0xe343bf833100e6)) (q (w 0x202417a88af138e 0xb0e33088f90586 0x22a417ac5db0679 0xb0c3fc8889114e) (w 0x11421142fb9b86 0x5e64a8127002e 0x15fc00d8cab052d 0x170467d8247002e))) (q (q (w 0x1f544bd81f5138e 0x1f3c3e989b50fb6 0x198447c82fb0f7e 0x11637b82d10cb2) (w 0x1d3431783b90d75 0x49e05d86c704ce 0x49c0fb801b05b1 0x1974252819d01b2)) (q (w 0xb442e0874b0c8a 0x198447c83c70dee 0x1d32093cdc30e7e 0x1b1c32982671026) (w 0x2ec093807b00ea 0x345441085c1078e 0x2d44148cc7104e 0x1f7c40d881f0f86))))) (q (q (q (q (w 0x1cfc47c82d1008a 0x8a46e186610dee 0x10aa05dc05706b6 0xa4c14c82ab01f6) (w 0x8a637b865903ea 0x2e2a17dc1f51b3d 0x11d423c86070662 0x7d407180fb0062)) (q (w 0xfc420083e8874b 0x198447c86c8876f 0x16dc1db83ec8773 0x147c32743c780e6) (w 0x205c323871b05f6 0x5cc03a807b0c16 0x8a412182470ad6 0x8a40e7866111f2))) (q (q (w 0x12940758370879b 0x216c6fe877686e3 0xf341c343cf8102 0x146c1ad80bb05b6) (w 0xf366fe8762870f 0x1d540b582790061 0x3af41f8892319be 0x1efc03383cd0f92)) (q (w 0x1b4416d8ca70f9e 0x15c05d83870c8a 0xa5a033c51b06b6 0x1bdc32c80671bb2) (w 0x1f4c65381f50aba 0x2ec28d82db070e 0x143c1c6406786b6 0x198449f824f02e6)))) (q (q (q (w 0x1de41d983b884f3 0x205c38d82fb0a1e 0xa5c0e782470556 0x23e430583a50452) (w 0x7d437b86590cc2 0x15fc00b42fb80e6 0xa5c14c80b704ca 0xb641b482fd0de2)) (q (w 0x215c3f4850f1cd6 0x20403a82fb10ba 0x182c0fa827900f6 0x1bdc32c866111f2) (w 0x63c0d4887c802f 0x76c0e3806b0e8e 0x1ddc17382eb1c96 0x181c31082ab1302))) (q (q (w 0xc43cb832708ea 0x222c07180f701d6 0xdc42528b6d033a 0x22243fc86450cba) (w 0xeaa132c0171152 0x2425683610746 0x8d400180a5000a 0x16bc1948233045e)) (q (w 0x2dc41f583ed0b62 0x1ddc4458c750802 0x1cc04083cf10b6 0x5ea001c01704ca) (w 0x39ac4e38369178a 0x1f4c3ea87dd12f6 0xb4400187bf0f9e 0x19c33086f711f2)))))) (q (q (q (q (q (w 0xd6c05d860b00ae 0xcd400d88508007 0x2c42d883f10456 0x1b4432e84a5033a) (w 0x1f7c40d86450e02 0x37f440a89550013 0xb6c61e8ded0ed2 0x2c8c2c040678f86)) (q (w 0x206c3db85e30b82 0x1bdc1688dc30d5e 0x1f7c0fb80010d32 0xda43298e1e814b) (w 0x8ae16c83e30036 0x67402880d9014a 0x20a43ef860b094a 0x1bdc16886450cba))) (q (q (w 0x2964108cc7103e 0x1da4117c4010605 0x294119c07312aa 0x198447c80671042) (w 0xc40f87c31052 0xd6c28d80570176 0x1bdc32c84908007 0x7d41f3805781f6)) (q (w 0x3b3400180678132 0x19c76640a58006 0x1f6c59f80fc80cf 0x300473940bb87ce) (w 0x146c16d8ca70176 0x15fc28382448177 0x2cfc14b80f508ca 0x19643e787bf19f6)))) (q (q (q (w 0x7d416c833f0dee 0x8d41bb817a846b 0x1f5473582d906d2 0x1bdc47c86590176) (w 0x1f3c3e981f50cc2 0xf9c04c80a50f7e 0xd02001c35b0006 0xc9c2ff40a586d2)) (q (w 0xa443a383bc8177 0x12945b6819d01e2 0x197435f81f3047a 0x7ce37b82d10c8a) (w 0x1d440b881d0539 0x24fc32c81f3047e 0x1a1428886610dee 0xc13181db0c9e))) (q (q (w 0x1f4c44487f90ad6 0x2ee05d868083e7 0x1e5c075823b0949 0x7cc10c8c910176) (w 0x1f4c09c80030a36 0x7cc2c8812e83e7 0xcf2097c1390006 0x22a40f9c5db1b86)) (q (w 0x4bc45388890ff2 0x99609b8184825f 0x4be09c8003025e 0xbee69f8d9d078d) (w 0xcc41238c0d138d 0xc13183c70452 0x15ac0b9807500f6 0x1914380866111f2))))) (q (q (q (q (w 0xf2a114c139025e 0x193c40b881d048e 0x8a43f4885703b6 0x1bdc32c800304c6) (w 0x4bc0b980750102 0x3c414e42298ad6 0xcc41e382ce853b 0x8a414e8c0d0a7a)) (q (w 0x98c0b9807b00ea 0x7d42b581390006 0x198447c86450e02 0x8a609786f70cb2) (w 0xac44cf83750b99 0x146c64880bb0f0a 0x10042be83ea85fb 0x3d420743358776))) (q (q (w 0x78c12382990526 0x325403983350f92 0x193c3b182fd0432 0x7d409c800304c6) (w 0x4bc37b82d10cb2 0x78e11487cf0f7e 0x91c3b1854906b9 0x6ac30b864f0482)) (q (w 0x32ac18389b5122e 0x1efc3e781e30fb6 0x4e400182630452 0x370c39f86af03ea) (w 0x99409786f70cb2 0xb32097c1390006 0xc2090c121064a 0x48440a816b062e)))) (q (q (q (w 0x12440c87a71652 0x7dc3db87470282 0x207c40d87df0a36 0x12940ce80b1073e) (w 0x24fc322865d0ad6 0x367469f41218cc2 0x255411e82fa8357 0x193c3b4868b0242)) (q (w 0x4e4001826303b6 0x1c043e1881b0fbe 0x207c33088f90c8a 0x16dc40c4121825e) (w 0x924039895502ea 0x1f0c40d856b04c6 0x4844148d15104e 0x994097881f0006))) (q (q (w 0x70a090c1390006 0x1e5c0a087b3038e 0x67407180eb103a 0x1fe4322865d094a) (w 0x8f414e8816825f 0x193c3bb812f03c7 0xc131804503b6 0x1fe437b86590272)) (q (w 0x7de09087d31112 0x229c0a082ef0b65 0x12940ce812f103a 0x76c327877703c6) (w 0x22243e981f70c4e 0x197400182630ff2 0x19646e186af0c8a 0x1524656412f8dee))))))) (q (q (q (q (q (q (w 0x1ec03a8c0d0a72 0x98c0f4829d04f2 0x1bdc32c866111f2 0x25ec6ee414183ea) (w 0x182c0a087bf0f9e 0x4e40018263008a 0x7d4090866111f2 0x2040dd4045825e)) (q (w 0x7a4305897d04f2 0x91c00d857e83c7 0xb6448b8297048a 0x1f3c3ea8c3f1956) (w 0x189c0f1839b0f7e 0x7a409781f5008a 0x196409c800304c6 0x8ca022c1210dee))) (q (q (w 0x4be410866111f2 0x98c30587b70455 0x49a0f1c81b0fbe 0x78c41380b51a2a) (w 0x12940ce805101b2 0x191432e8829025e 0x206c3ef86f705a2 0x208466387c3103e)) (q (w 0x1edc00d853c816b 0x67402880d90c62 0x23e4322865d094a 0x14637b82d10cc2) (w 0x8f411d82450a79 0x2d431381db00a2 0x207c3e18cc71042 0x23e402287df1036)))) (q (q (q (w 0x98c09c81210cc2 0x7d402b40458006 0x112028c3e71d9a 0x70c3ed405780ce) (w 0x38c4968ec701fa 0xc3c37b8659052e 0xc02b87d303ea 0x2641f3800d035e)) (q (w 0x8d46ee4057808a 0x1f4c3ea897b03ea 0x23e402887bf0f9e 0xc13180570cc2) (w 0xe022809907ce 0x146713804586b6 0x48a02bc9750249 0xc43c486f9015a))) (q (q (w 0x9dc1f6833100ae 0x14403987770802 0x1fe428d89c904c6 0x4f4125885b1112) (w 0x7cc4534051808a 0x1444458e27079e 0xb6c3fc88891152 0x11d2028c0450a36)) (q (w 0x1dfa02bcc1f0426 0x19e3b28773046e 0x1bc407189c900ad 0x8946484057827a) (w 0x1fa411b88630176 0x15c43288570f1e 0x3ac2b581730496 0x15e09e86f101e2))))) (q (q (q (q (w 0x147c11b8a411109 0xcc41bf89c703a2 0x100413b83ed07d6 0x1cc1d2815d00ce) (w 0x191437a856b02e6 0x1bc4078866111f2 0x8dc600886280cf 0x215c3c787e90fd6)) (q (w 0xc402b806710ca 0x1bc407d80eb01e2 0x4f4125805102e6 0x146c16d856b008a) (w 0x1f3467c81e680a3 0x4f42c3889f06fe 0x1d8a02bc51b008a 0x86464a8073066a))) (q (q (w 0xc1a02bc7d300ae 0xc5c0ad803102d6 0x32442c3837f074e 0x1144e48c950432) (w 0x1f246e186af0a36 0x1f4c32286f500ae 0x43c236406780a2 0x194c1548866816b)) (q (w 0x2ee3e787bf01ea 0x1f243e98ca5016a 0x161c0b583a681b3 0x146c4e482251922) (w 0xa4c123863081eb 0xc407a8cab03b6 0x19c03c807f01b2 0x19641bb80570f92)))) (q (q (q (w 0x1ba437a870111f2 0x7d432286610dee 0x1efc3e787d30fba 0x2062028c04500a2) (w 0x1cc13b83eb0052 0x197437a8401033a 0x92c32288150ed2 0x4f402887c31052)) (q (w 0x31946804029808a 0x1bc407189c9183e 0x191432e87490062 0x146c0ce8d2d027a) (w 0x191432e8045027a 0x208c01487d70052 0x96c0c240298052 0x752028c51b139e))) (q (q (w 0x10740b1889f183e 0x93428d89c9148e 0x1bc407d803101c6 0x11409e802900a2) (w 0x191432e819d1a5a 0xa4022813d00a2 0xb6c3418c3e80cf 0x19c6e186af0fae)) (q (w 0x208a033c0290a36 0x19c022802900a2 0x271c05285388053 0x198447c8801006e) (w 0xc241e4403783ea 0x216c45187770f12 0x5a028c13d0496 0x144161860b0282)))))) (q (q (q (q (q (w 0x191432e87490062 0xdc0228029027a 0x1d2403a803100a2 0x4f412586f1033a) (w 0xa4322865d008a 0x1704123857e802f 0x2f1464a817b0bb6 0xb641b486f705a2)) (q (w 0x198447c8e6b03ea 0xeac144811880cf 0xfc402d83790076 0x2cfc00d82968077) (w 0x1efc32c817b00ce 0x1bdc1688bc50f9e 0x39ac0fa82d906d2 0xfb202dc66111f2))) (q (q (w 0xee1f7898f0076 0x1f241ec823b0aed 0x1c8402d80730076 0xcc433087dd12f6) (w 0x1f4c0fa87d505b2 0x5e0148045002e 0x79c26281530f65 0xc241bf89150df2)) (q (w 0x1e241f583ed13f2 0x216c3bb88a30802 0x91416c403b827a 0x189c0dd839a80b7) (w 0x1d401d803703ea 0x92c0ce803100e6 0x19f409e87490de2 0xde32286f50ac2)))) (q (q (q (w 0xa5c123801b0c61 0x76c0bd82b3122e 0x86c2b086a906ee 0x1c44735836900b6) (w 0x1f540fa82d90dee 0xdc3e987bf0f9e 0xa402280170c4e 0x1c441178822802f)) (q (w 0x1cc410881f0dee 0x92c0ce8769102a 0x158433e80170f86 0x5e0228029027a) (w 0x38c0188c5710bd 0x19f404086f10e92 0xf0444040298ac2 0x9345ba8089006f))) (q (q (w 0x145429782b50062 0xa40cc88010102 0x76a01dcd2b002e 0xa5c1bb82b31132) (w 0x1aa440b805b847a 0x66428a81c50ac2 0x31cc077888480cf 0x26fc70481e5038e)) (q (w 0x14246ef81f10566 0x2dc0a2813f053a 0x1aa409e819900ce 0x19e28a81c50ac2) (w 0x19f437887490445 0x72c6d040898ac2 0x22403381cd039e 0x19e2b086a90cbe))))) (q (q (q (q (w 0xa5a052c23d059d 0x19c05240b7847a 0x145400b803b038a 0xcc406d85ba8077) (w 0x1914368885f08f2 0x19f40ce813d01c6 0x3ec01882b50ac2 0x2fc44d4067894a)) (q (w 0x15d40248c0d04c6 0xb9c2b385890ae6 0x8e42a183110aaa 0x4f409481f1051e) (w 0x1b7423b8b26817f 0xc7418f88570e46 0x20740008c0d0a4a 0x8fc1bb821b0afe))) (q (q (w 0x19c0e28627017e 0x1aa46e186af0a2a 0x168c38986f705a2 0x197c12780f701e2) (w 0x3ec2b0867d033a 0xb40414001894a 0x2016c9b7115e 0x3ec018802d18ae)) (q (w 0x14540e284a501c6 0x600b803b00ce 0x2af4653402d8fae 0x150c2ba85550a4e) (w 0x1f5428a81f10472 0x149a01dc5670b12 0x15fc00d83e1035a 0xec11f8293048e)))) (q (q (q (w 0x1f3c10b87a305d2 0x1b442b086a90cbe 0x1f542d187130c8a 0x38c173858f0252) (w 0x6c0cd87ca8037 0x7146e98e0d1956 0x4a461f87630a2a 0x6e01680170002)) (q (w 0x1aa400d803b052d 0x32ac2d187130ac2 0x7146e98e0d05ce 0x409487630a2a) (w 0x1f2a00dc02d002e 0x7b423d84bd13d6 0x379c2008ca71336 0x1d8c6e9801b0f92))) (q (q (w 0x71461f8e0d05ce 0x145400b802d0252 0x6e0008dc30df6 0x76c12381150ae9) (w 0xddc1498589002a 0x8f411d8567052e 0x7146558e0d05ce 0x1f3c3df8515002e)) (q (w 0x168c38985610d52 0x1f5c00d80010faa 0x30c43ac40018002 0x5623c833101b6) (w 0x15fc3948d3b096d 0x53c15c84bd1032 0x3e41d8819b13d6 0x38c31380150062))))))))) (q (q (q (q (q (q (q (q (w 0x5640d87df094a 0x27ac09b86011b9d 0x167c2ce8c3d013a 0xad46f383bb0062) (w 0x4f40588015102a 0x1c043b4819d1ba6 0x1294389865d0da2 0x71441385a30c8a)) (q (w 0x20843e18515002e 0x5600088230002 0x2d1c206827f0fc1 0x27ac1378187097a) (w 0x266c1f6895b0662 0x14540e28401104e 0x370c37d876900e6 0xad401886450dd2))) (q (q (w 0x400b801512aa 0x30fa000c0011046 0x56000812904e2 0x1f5a00dcdbb00b1) (w 0x1abc09a4015802a 0xb60c084fd0ce6 0x36a201dc6711301 0xa3416888091132)) (q (w 0xec37b82b3055a 0xb4297856b0c4e 0xee3388310805b 0x400a802d002d) (w 0x4dc6c987ea805b 0x2046498dcd0bd6 0x4a400a8017005a 0x164466d80010b22)))) (q (q (q (w 0x6b2016c0170002 0x292c31c8881142e 0x4f444888b50762 0x3ec125824f0062) (w 0x217c37d865f01c6 0x46e18561094a 0x1660168015002e 0x162033c2050061)) (q (w 0x74a02cc015014a 0x32c17988930366 0x1e6c7038c0308ea 0x38c075819d027a) (w 0x42b084a50cfa 0x16400b802d002a 0xb4696801500ce 0xf4c29783c0805b))) (q (q (w 0x6c440880101f6 0xc4038806700e6 0x5400b8001056a 0xad400b401b805a) (w 0x93400a4059805a 0x2da041c01b005a 0x97c67640bf8d52 0x1bc435b8683110a)) (q (w 0x3ec04183c30ac2 0xb400d80590062 0x5600b8001002a 0x540008dd71045) (w 0x4dc61e401b802e 0xa1c6c98db90136 0x6c00b80011046 0x6d443b4001802a))))) (q (q (q (q (w 0xafc1308c6f002b 0x2c2c0d68707072e 0x38c07580950f36 0x14445e2401b894a) (w 0xb63a3870b03b6 0x67445b88911102 0x19f416880f71002 0x6c2b086f7094a)) (q (w 0x15ac29782050062 0x6e3eb8001002e 0x65202cc0770949 0x28cc3d54083964a) (w 0x288471182890556 0x16fa04dc865025a 0x19a065c4171b16 0xa442e2405980b2))) (q (q (w 0x143410c840d047e 0x197c5948d8902e2 0x6b437b82d10ac2 0x90c6d740d981c6) (w 0x6c43a385b305de 0x36e44e8887117a 0xb644c802d1109 0xacc2ed83af05e9)) (q (w 0xb639f802d01df 0x36401680db10c9 0xb440ce824f027a 0x3dc32e86b70cbe) (w 0x19142b08dc30dee 0x19c2b5852f094a 0x6c000801700b2 0xd64043809c805b)))) (q (q (q (w 0x98411286df1b12 0xc9c096835f07be 0x1f3c3df81c080b3 0x1f34041878500ee) (w 0x16600b800100b2 0x336c0ad857b03a5 0x142417387a30482 0x1adc158899f1466)) (q (w 0xb040ca40678ac2 0x28cc3b187a300ef 0x20e1c585610d6e 0x1f32033c0670f0a) (w 0x1bdc16880670196 0x3512033c50d0f96 0x1f2c31a80670106 0x43ee801b00b2))) (q (q (w 0x6e01687c9002e 0x370c3e787bf05e9 0x1f7400d80838fb6 0x400b852f005a) (w 0x26c05188548037 0x1adc00b8a3707e2 0x34b400088650ac2 0x6c052801b0102)) (q (w 0x18d405d8066805b 0x1fc03c80590f96 0x1f743e486450e02 0xb469680170002) (w 0xb43ee80830036 0x6e00080170a5e 0xb632782ad1465 0xe241c2881d1086)))))) (q (q (q (q (q (w 0x22ac23c83310eb2 0x3c4071824f1122 0x67435b86d101ee 0x19745b68031116e) (w 0x158432f84a50c8a 0x34b442f80010036 0x24dc020881c80b3 0x1b942458b0b0d82)) (q (w 0x1e8444e852f1496 0xeb40b8843301d6 0xd12020c0e3035a 0xf7434883650d8a) (w 0x19e32188870eb2 0x191438082b30081 0x22f40338dc30e7e 0x93c5b686d10a5e))) (q (q (w 0x3dc07885610cbe 0x19740ce813d094a 0x6a46ac40418c8a 0x28cc17387bb038e) (w 0x1fe2b086b71302 0x21e156828f0751 0x1d1c442807f0359 0x21c4c082eb03b6)) (q (w 0x22bc44c879f0efe 0x3ac07880e3049e 0x19740ce813d01ee 0x158432f84a50c8a) (w 0x370c39f852f01de 0x1fe2b0865f049e 0x22146f083850de5 0x23ec03f80408137)))) (q (q (q (w 0x19745b680311602 0x218a020c5150c8a 0x215c42e886506de 0x93c07880f70082) (w 0x14bc2528b6d033a 0x1aa432f86450cba 0x29428a88fb0ac2 0x400b805911f6)) (q (w 0x1f5c020c01b0a2a 0x1fe47d808280b3 0x145400b852f00b2 0x10400087dd0036) (w 0x129407d80a88037 0x5c15a801a8083 0x16401b803080b3 0x4f40cc88010b6e))) (q (q (w 0x1cc1e9852f0052 0xde00b801b0082 0x7c4103829d0705 0xd5c4cd854707e2) (w 0x126402980950e0e 0x158435486450cba 0x315420b80548107 0x1dec041803f1102)) (q (w 0xa401881991002 0x1ec01b8515056a 0x6c45b804100e6 0x1d1a014c0170002) (w 0x1b1201bc1db01ee 0x118406b83431dae 0x641858bad06ce 0x6601886f705a2))))) (q (q (q (q (w 0x6a01fc47d023d 0xb2020c0170082 0x1fc44438d470c8e 0xc4502846d082e) (w 0x16dc02c833110d2 0xb4409e8199078e 0x22437487010d6e 0xa432285610dee)) (q (w 0x1cc00b80010036 0xb6020807b00ea 0x1dfc39584011335 0x1cac5da84668083) (w 0x15602982111cf6 0x16a041c103115d 0x14c02080ad0c62 0xdfc04189410206))) (q (q (w 0x1aa4389813d03be 0x1cc2b085a30112 0x3ec252807b00ea 0x23ec28a897f0062) (w 0xf4c00c40418a2a 0x1ec03a803101f6 0x23ec29784a50082 0xc407d80010052)) (q (w 0x6c016851512fe 0xa63eb8019802e 0x163438e831b1641 0x4ac316826b055e) (w 0x13444af88d311da 0x7ac3d186fd0dfe 0x26d43ed82cd0906 0xad41c981970f96)))) (q (q (q (w 0x1efc00d852f073a 0x5c00087dd0f9e 0xb6014856b0032 0x6cc337837f199d) (w 0x1060ca850d0bb2 0xfec5c08a810f0a 0x33e410f85d50fb6 0x1efc00d83d30a5e)) (q (w 0x15ac00b80010fba 0x1643e584170052 0x6e00c802d0f9a 0x6c28a807f0051) (w 0x5c29780190fba 0x543f040198002 0x2cec0d684330b26 0x37dc0d3401588ea))) (q (q (w 0x292c0a6401b8c6a 0x209c68a895b186a 0x1adc39f80150036 0x15846e180e30e02) (w 0x1f7c29784fd0c8a 0x1da200ac8151052 0x1e2c3d3882700ee 0x206c074873502ea)) (q (w 0x206440a88290ad6 0xe0200ac823002a 0x35400dc5610d6e 0x209c40d87df0053) (w 0x145447d86450e02 0x544118829102a 0x643e1801712aa 0x6441140158002))))))) (q (q (q (q (q (q (w 0x1e9c1768346805b 0xe741c98197059a 0x1e2a02cc2b51052 0xfec5c08a810082) (w 0x87c20b85d5104e 0x14bc02c88190986 0xc41e988290fbe 0x27aa020c56b056a)) (q (w 0xc44ad8e1d04a6 0x1bec39f8d15104e 0xb4020815f1b86 0x20a400a83d3056a) (w 0x5c29780010032 0x5661a80dc8003 0x177200bcd61069d 0x2c40a3865302c2))) (q (q (w 0xadc00b89808033 0x5e3228701065e 0x8e01182b70c05 0xea2016c6af0df6) (w 0x106327868703f6 0x1edc345821d047d 0x16632f824f0c9e 0x202dc3a10589)) (q (w 0x1fe0dc80018406 0x20e44381430f79 0x1de31a80770a29 0x74a022c2030089) (w 0x28da044c1b304b2 0x13cc0c440958802 0x3409e815b0f9a 0x1fc3eb40a587ce)))) (q (q (q (w 0x3b1c05280448153 0x1de0c88076808b 0x1764052c18305bd 0x2b628386190fba) (w 0x120c0568203167d 0x370c39f80770fb6 0x2b203bc3e7001a 0x120c6558dc30e7e)) (q (w 0x39cc03b80950fb6 0xf9c05489331d8e 0x1de101807f0002 0x116000807f008a) (w 0x54c3ea8b490605 0x13404c800300ae 0x191437a8ec70406 0x1dc3e986f70e22))) (q (q (w 0x2a4022840100fe 0x2b2001c0011266 0x1f6c24180c71956 0x370c39f80450006) (w 0xf9c76380a900ee 0x1e6a000c07f0002 0x1e3a001ce150562 0x2d2022cd270ede)) (q (w 0x82c000404d8672 0x15e1ce82f08003 0xa7c2bd80c903a5 0xb54165863d020a) (w 0x17bc3448b79171a 0x2ab4013807789f6 0x472013c0010406 0x1fe28b804f05ba))))) (q (q (q (q (w 0x4739802703fe 0x25401581fe812b 0x2560008e73004e 0x19f403e89550301) (w 0x7c4198846b0dd6 0x145c4778ba518aa 0x95a03ec0310002 0x1f5c69688230ab2)) (q (w 0x218a054ce73184a 0x19f439f88f10c36 0xcc423586eb0dc6 0x80458984150a92) (w 0x1f415182d7000e 0x11fc054851711de 0x404a8031125a 0x2567398027184a))) (q (q (w 0x2cf42c2837d1309 0x17d42e3822d1b72 0x336400e89d90c82 0x7e0008591003e) (w 0xea03fc02b00fd 0xee47886730d5e 0xec3c780ed10a9 0x2b606987da8153)) (q (w 0x2a43b688730d71 0x24b423f80ad0076 0x2542c8801f0062 0x9c61280011ce6) (w 0x19cc01640278406 0x200445b882316da 0x34b442f879b1122 0xac440a403b8062)))) (q (q (q (w 0x9c01d40958f1e 0x39cc000807f11de 0xea054c0010542 0x1554504403b9ce6) (w 0x1d740108325000e 0x1e3a003c51705b6 0x19a442b87e90026 0x1d404086b70cfa)) (q (w 0x1034234828b0dd6 0x11fc03e803b000e 0x9c73980a9184a 0x1fc496803111de) (w 0x13f442f40078002 0x1f0a009c00111de 0x22a201dc7850562 0x7d43cb88890046))) (q (q (w 0x19cc37d86af0eae 0x8c414407d91e2 0x1f4011c81b0f16 0x24fc35786fb049e) (w 0x20447886790ce6 0x1fe0b9879680fb 0x3a43c940a981d6 0x4054878b0182)) (q (w 0x1da2054c07d0102 0x15ac054409f813e 0x2d602185608153 0x1e3c40a885b01d6) (w 0x2a600080a90177 0xb614b869f0059 0x1f743e787bf002d 0x2a43c287c9002f)))))) (q (q (q (q (q (w 0x1fe158807e8153 0x1e4c03f80e90f15 0x15ac27e80e3142a 0x25401d80810002) (w 0x9c0038e730152 0x2a6171881480ff 0xb203ec00100fa 0x1f0c3e987dd03ea)) (q (w 0x1efc3e787850f92 0x13f401d402d80fa 0xc4496802d012a 0x1c0138e7300fe) (w 0x9e0fa813a800f 0x80c003402d8fba 0x40bb8024800f 0x1f600080248077))) (q (q (w 0x17b431f85f50fd9 0xb9c071858f142a 0x309403e898109fa 0x218a03fc0010076) (w 0x217c0bb8e7501a6 0x1fe000807f012a 0x24b4054c4fd0151 0x39cc000807f0062)) (q (w 0x2c042e3847080ff 0x31e16f81b7069a 0x1e543d0830d0f3d 0x1e4c07580f7028e) (w 0x38c1278a150046 0x1c0435b865f0162 0x19142b0824b09fa 0x401285b50102)))) (q (q (q (w 0x4ec11e84a48047 0x1e3c40a886501d6 0x309401188570fd2 0x39cc00080250b6a) (w 0x4054402380fe 0x39cc0118031125a 0x1734133857e8047 0x1e5c3cc8981192a)) (q (w 0x3c407580f70f2a 0x204003802309fa 0xee739803b184a 0x30440c82f90949) (w 0x4040803b0f16 0x39cc00080bb1ce6 0x21c09d403b8046 0x1e642b0865f00ff))) (q (q (w 0x34e43ca87870f42 0x13f407880eb01ee 0x2062054c0810002 0x2a43c580c101d2) (w 0x25409d40a98002 0x1fa440a8d2710ca 0x401d80a910ae 0x1e0118e73000e)) (q (w 0x5fa01dc92d09f9 0x95c353869f00ea 0x349c04a8693008a 0x215c3f4878f102a) (w 0x1c018892d0076 0x1f6a003ce730046 0xac400082310a5a 0x401287850f86))))) (q (q (q (q (w 0x1e12011c0071ce6 0x19442e6400f801e 0x7d400780e7133e 0x400b80230fa6) (w 0x1f243e787bf1ce6 0x1c3c287c30562 0x4a44be80ac801f 0xc424280170fae)) (q (w 0x1f243e182b1001e 0x80c73980070f0a 0x12143aa40078416 0x5e2af8874801f) (w 0x8e1f5803307d9 0x1f4000820300ed 0x2cc41898c548067 0x218416b85050692))) (q (q (w 0x4101851714f6 0x5e00b80308077 0x6fc12a83570629 0xec151805b05ae) (w 0x5a01dc0010a2e 0xec1018033184a 0x1fea00bc07d000e 0xff415e85eb044e)) (q (w 0x1f6a019c0011b72 0x1162c887c30142 0x36e420080ed0ee1 0x1dc1dd875e80ef) (w 0x1c40188591008a 0xec00b811b0066 0x5e00080070406 0x6fa038c2b5000d)))) (q (q (q (w 0x10c4281839915e2 0xb7415e820900a6 0x1f403885190ffe 0x1de00b80070002) (w 0xc441182e30fad 0x256000820300ee 0x14aa054c00703fa 0x404e827b0442)) (q (w 0x1674139893c815b 0xb8a056c109015a 0x3b440c40b18002 0x80c05880bb8f16) (w 0x1f0c03787da8193 0x314056806f8192 0x1dc05480950062 0x182062c0070406))) (q (q (w 0x1f4c3ed817d0d3e 0xaf408b87850f86 0x254496803104ea 0x80c06280170a32) (w 0x1dc23f8001000e 0x1dc018806f0152 0x5e73982030152 0x208a030c5170869)) (q (w 0x1be01887d70162 0x1da203bc20300e2 0x410182e31a7e 0x80c15a80310aa2) (w 0x2544b78762812b 0x400380770542 0x10c45344077802e 0xc09e8192812b)))))))) (q (q (q (q (w 0x34046bc82cd037a 0x14c000839d04d2 0x9a46808d790722 0x1c0298001073a) (w 0x1e2c1f8800e8007 0x24b40188d790006 0x14c1348d01012a 0x5c0008203073a)) (q (w 0x332a007c7d7000e 0x4101843105ba 0x3c28c806f0153 0x12ea007c0770406) (w 0x9a46bc81e103ba 0x14c1ce8583123e 0x2a404540c58002 0x3c062851902ae))) (q (q (w 0x3e03b80070002 0xa52054c0b50f2d 0x1e843cb8047808e 0x1e6a064c0eb0f0e) (w 0x944968823112a 0x32e03b80010406 0x142403d807504b9 0xac44cf84a50de2)) (q (w 0x1d600080a90002 0x15ac03a80c90f25 0x2dc444540758406 0x129402183cf0eee) (w 0x1fa03dc5610002 0x1e843cb803900e6 0x3dc06487950f0e 0x1e4c0758d3901e2)))) (q (q (q (w 0x1bdc32f871100f6 0x146414288830ac2 0xe6000820300ea 0xa144418b711879) (w 0xf404f40758002 0x146424d87e1037e 0x1da43c48dfd00ea 0xe600082030072)) (q (w 0xf61018dfd00e9 0x32c00780170071 0x9a01cc00700ee 0x9e3e987dd0562) (w 0x1efc3e787850f86 0x80c03b80170072 0xb8c01840398002 0x1fe000820300eb))) (q (w 0x1efc3e780270f09 0x1f0a013c00100fe 0xe401880270176 0x5c1018077001e) (w 0x1f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,5111761502371550190207789779116054),(3,1687704),(4,40047699342696594890892013921926111246),(5,98967590600843),(6,1761313),(7,136899802103840),(8,132506923434189),(9,72544220187037168195338262),(10,53171655432208807384968229469315883014),(11,16979837080),(12,136128068481310275565407957847654071984134),(13,15089999668774999179296),(14,995415378846400626),(15,1139543212648227022),(16,9150643533480057020530),(17,8670938105125566800014),(18,16107888754),(20,106390084357096330557145120),(21,1058472920454586482),(22,41873886770223689446919732002677850142),(23,9187564043220945027206),(24,14362787926),(25,1139543212648227023),(26,1837523629521952844),(27,247615512948848341776001622039),(29,139103993389263),(30,75264524619585921307779126),(31,560806111901609495332360571583015002849312),(32,50180527311278158083044586524420194310),(33,130870426294833414276374550),(34,5132063720829809587113055245041694),(35,35725537950394492069003641219797213207),(38,886468442723354571917809344534),(39,1058472920454709362),(40,76170813106354683281408031),(41,14698537099),(42,3925274200778080756751012574361391159639793686),(43,1058466323385409683),(44,1072088114355838773471186370570),(45,129207784562827),(46,7932514332890752081946),(47,968389382498361479),(48,76171182131349939314876530),(50,120410952581143),(51,2047628076225845425439648132877568647248722600637233217542),(52,72845898136035275971076235),(55,1080981570528198688),(56,15503909016),(58,7896026181355723554847),(61,5050916747929258346861968987774998),(62,1966295),(65,9298140883638609502235),(66,5132063720829256211825641298739257),(67,6125552649696460206311655654670342),(68,1058443780578058394),(69,75264524637602519310827727),(70,581898014790398278840720031775),(71,138549069316129),(72,76473745587107379572523122),(73,118211728761036),(74,8080642292017678835826),(75,7261870236195220250834057556320294),(76,12214255649),(77,5111781304274096440005964402909198),(78,14228750536),(79,9187564045424397828150),(80,626470506366955815736365735968),(81,68725584298016),(82,9335151512107867152417),(85,1040451924875878514),(86,1139543211574419656),(87,968387733029568626),(88,47832447057951),(89,623996741834741925980799418482),(90,4206321549806114430998),(91,1396146674501599247),(94,76171477184652579866853408),(95,1950089428668170255),(96,986406528108871734),(97,465542667876683123145755708225037017710626),(98,1121528814138777807),(99,5132046386646391789078903730184306),(100,41875347353793849865645905813122048023),(102,8080642258478279213170),(103,623986767163104373684826267674),(106,123323420671536547930693664),(107,409845160357314579),(111,6287846593079600353513666068660258),(112,1139547610426335346),(127,1085484072321990798),(128,1139543211574140983),(129,8080218887670598983702),(130,12148170866),(131,8892366588004559020166),(133,37782806138634783120924706),(134,131955624124623),(136,72846304013949990973390962),(137,12322888955435275247623),(148,139104395567159),(152,309521583701664083931931508770),(153,76473450479741743960539250),(155,16980091061),(157,309519467896805132216423432224),(164,10276976397484404739489798),(165,75264524660113368608030798),(168,9335174024608378724466),(170,34231312599528915859304573726594875424),(171,1121520566727778418),(172,990912328974418034),(173,14698127515),(178,14698111115),(179,1040448076048335047),(180,2454461270237474275926148485759008),(183,8356662278288005361759417547350045),(184,120410617782426),(185,3911173644626761605134),(188,1121528812058116210),(193,1139543211708235809),(197,72846303991413843578765344),(205,1139477232017145888),(206,1288047087694594062),(207,298108124922625973995169074399780937130011),(208,544983388365463574),(209,309519467896949264999437090848),(210,76473745654661923538010226),(213,108207753118507373144367142),(216,50033080918045),(218,15771984011),(223,98415552807026),(228,856725236946700783730016108570),(235,579424250811919991410277793906),(236,124804368777350),(237,222108060123170),(242,16980091037),(247,563016481727365219),(252,56828776717747667420065048014642118690),(254,1139547611097325726),(255,9150666050928169631776),(257,183),(260,626470506293146374778295804018),(261,159),(262,1040418382992457758),(264,581898014790249660051473293334),(266,1080963971965771799),(271,563016479982411808),(272,1466523),(280,1139547611097522290),(283,309521583516890365980823404559),(293,43432857034778),(295,20267163662),(296,12013690994),(298,98968060395688),(299,26296202859673312393682958),(300,12684992669),(308,120410080436338),(310,14020966716625668972576),(314,1139534965237260402),(318,851280391373021238),(320,120410617757835),(321,3948067152569081389070),(322,136904365744242),(324,120960977617053),(330,7932662951678455308314),(333,129207314825355),(336,1121528814138876018),(338,127243907139973097386860582),(339,1139531116342476954),(346,15503909071),(349,120960977100914),(350,132505379938511),(352,1085496714423672977),(354,129207784521867),(361,1139545410597699773),(362,139103456174248),(365,132506923581613),(366,124259243548786),(368,139104395952301),(370,1058466873409642653),(379,886440332763672841439801040966),(383,74961444560393532481126432),(384,8389435484),(386,76473708603527439873327136),(395,463918595677175822),(396,517269244932250203896350320231958939533384),(400,26296350438138847948963871),(401,136903493353586),(405,37783396497498837023940640),(406,1121528264047370354),(409,391856603189739542),(411,5050859798153757737660648685559834),(413,103375480398456633684475911),(414,8356662278288595707124766726176800),(421,1085481323139833991),(424,9150548930945954291766),(425,1139543211104665800),(426,623992510003987372082644353078),(433,596753294007457792766359249038),(438,5132046381810393322148721674608672),(441,1139547611097276530),(445,8523382168583935721586),(446,132505379938449),(455,8892389116447519326322),(465,120410952900755),(472,43435876941838),(474,8892384605701469159569),(475,106394770370587887979323424),(477,132506990534801),(481,1139543212648259791),(482,9298280541962208911484),(484,623991301078208245861194129434),(490,8043744285425212391538),(499,704545),(514,626472622171607642004276576354),(516,51510120437482801327419310979754016802),(521,5050745891045642769239154279718942),(522,1058472919313989746),(536,120410953375858),(538,9298240006267967594703),(543,8080493622092819062807),(544,11437233557519047376915),(545,708172734943746073946409402399),(551,264946977058585738679398121486),(563,193520221159456),(569,118207768846450),(594,17594266599438),(595,16926990841650492131688462),(626,9187564045424532250829),(637,9335174026812032729202),(638,43432857034774),(641,1017933926738837618),(645,66528238829624),(649,194621209395299),(651,129208120270962),(652,15705358563),(661,1139531116543623282),(665,9335110967620418527346),(684,131956831862823),(688,432),(689,1139547607003398258),(710,490950638600355874),(711,139104395829436),(721,416),(729,1441218405239021600),(730,1121528813870309490),(742,8486213926214160539698),(744,2028466292051599846406918072688663),(745,134154512908402),(747,124258908258418),(756,74962034874184199735730190),(758,8892371096552592826482),(760,136905641074802),(762,139104664330354),(766,48384350765078),(775,75264155635162102235725938),(796,164713282785576419195440857789105092943895),(801,9298212975317508284491),(802,428),(807,213311967100962),(808,4206308042307042295826),(811,224856839192610),(812,3449143),(813,136350046027809),(814,3514655),(816,424),(817,30238918754318),(825,3383583),(830,3547423),(831,472934040799182882),(838,1824012830304206920),(842,1062978720179241074),(849,9335174017465445892210),(852,3547447),(853,16926990841650492131721238),(860,132506990575761),(870,1589814654229069838),(883,1085496716705505425),(884,3514711),(888,17594266632214),(889,64985297241889629805297678),(891,420),(896,3514721),(903,3383655),(904,3449191),(905,3416427),(914,1017933926604423282),(920,63140865398124028221031242144504447048),(931,14942272545964605792262),(937,3416411),(939,23878351220444054044270614),(940,1504245711217672223),(968,120402764980251),(969,8043600154838469697559),(984,9335156015712461103312),(1008,819735405792378934),(1011,74962293205176722878677106),(1013,927840490828922958),(1017,981864992377716826),(1023,1139534964968824946),(1027,76473745587107379573063794),(1031,1135006073687965820),(1038,14351814606019314769930),(1042,1058473471284658290),(1054,9335020892325443477618),(1072,124259109585010),(1081,1139540462795399282),(1089,1121520566459342962),(1093,1035926881885814886),(1095,1585335794216992797),(1106,120410953269362),(1121,66527433523256),(1124,2941249),(1128,2941215),(1139,68725382578205),(1143,1058472916629209118),(1144,1288072926284996630),(1152,118211460325511),(1163,1396182408629731366),(1169,9298140884735168348190),(1173,3481935),(1174,963870386419859479),(1176,86322065752154),(1177,10604380193),(1183,3481903),(1187,36574286156372784414244886),(1189,1292563332980850710),(1192,3449175),(1194,927841589400092687),(1197,1117010367546597430),(1199,3416445),(1203,1139547610090455154),(1205,139104932921458),(1207,76171514199766513923268722),(1214,9335174030106943537182),(1215,1040455773166624950),(1216,4026990624),(1217,1630362445917470759),(1220,118211795402866),(1234,1035947773277192231),(1245,1035946126091075698),(1248,1396172513092231190),(1251,1612345298024710199),(1268,138553096110173),(1269,1585333595462623264),(1288,120410952753266),(1290,120410952876146),(1292,1099002568590942322),(1299,68725584314442),(1302,1099007517198532722),(1305,1441220603993653277),(1310,1139547610090717298),(1317,1585333594590093344),(1320,68725584363552),(1325,1139547610761625714),(1329,114363102478471),(1351,1049459124130234482),(1358,1139547609687883890),(1361,8338910223695174844530),(1379,579425459663930110651060027592),(1398,7018293141067373108565363972071506),(1413,127008022667399),(1414,9187537010630480781426),(1417,1058473471284396146),(1428,1085496717980950733),(1441,1135020366264647741),(1447,4612231004563861405727),(1452,1139531664151781490),(1462,10551929453568162258958),(1463,1085496717980852429),(1464,1121528812594897041),(1468,139104932405362),(1476,1139527816330846322),(1486,132506654998697),(1492,136901345615986),(1496,195170025242658),(1520,1000370411501929863999379488800),(1528,7018337715373481954044637315301468),(1536,136905372278937),(1554,136351656902713),(1556,563016479981961241),(1562,1441220608355901472),(1566,819754099772031030),(1570,7637771781922016583734),(1574,10551947455322220896270),(1578,1040455772025569414),(1609,113260302041103),(1610,56628540162062),(1618,8486430102296889712670),(1619,810742502202261534),(1621,1116992773749678110),(1644,9335137998015014060238),(1653,136905372598441),(1660,1135026963468754974),(1664,9298240006262598221958),(1667,1135026966689980494),(1679,4219186907963404098265497017106462),(1683,1035941176207327271),(1686,131955221053455),(1694,1117019163639873575),(1699,65889777709046191922167814),(1709,9187406391946964574286),(1731,1080990368231252039),(1743,13283268087715086483494),(1747,896306371839117322563598729258),(1761,413),(1769,132506654941329),(1770,66497856761726133561598092),(1776,1135043460169924701),(1782,9187527987488173162550),(1790,1121528812259319953),(1798,9150404802557564420126),(1805,3948013102772724670478),(1806,66526292607008),(1808,70730204155700334916419614),(1810,3948067150369521065998),(1822,1085481323140030609),(1826,119857371365409),(1830,1117005969499996217),(1833,128653464518689),(1836,8043185786288417079348),(1846,981883686357368922),(1849,10604445729),(1859,6174736416),(1886,75264524660114467851583518),(1891,10604478497),(1892,113260301500449),(1894,126454441230369),(1907,16107421729),(1909,126456052187175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6844c083690215 0x209c1a888291186 0x2c43ef881b0f16 0x5c0388031125a) (w 0x14bc101800f184a 0x31544308166804f 0xe60008203037e 0x1054082820f04a9)) (q (w 0x141ab8aa3104a 0x7bc4c140058072 0xcf4389813b0c52 0x1f747068dc30b46) (w 0x1f3c3e1820d0fb6 0x5c29780270f7e 0x4101800f184a 0xe604a87e6804f))) (q (q (w 0x3041ce80570006 0x1c000820300a6 0x158405f84a48007 0x129406b8236800f) (w 0x206c40c88271052 0x5c00180070fbe 0xe101800f184a 0xbac0ce814700b1)) (q (w 0x8dc2b089810cfa 0x207c413882901ca 0x3243ef881b0f16 0x15ac00180650f26) (w 0x3c0138c25002e 0x20a2001c0010406 0x2064032c8271852 0x129411e82970f16)))) (q (q (q (w 0x1c610185610d52 0x17343ca87870ca1 0x1de00080eb01e2 0x1e4c03b80650f15) (w 0x1464059898100e2 0x9c61280170006 0xe0008203001e 0x1bc42fe80b9046d)) (q (w 0x209c1a88829094a 0x24b405887df1036 0x3c00b80030062 0x1efc09d40038406) (w 0x1963e180010f9e 0x1c63e987dd03ea 0x309401380030f86 0x39cc00b8203001e))) (q (q (w 0x10c42d40038416 0x3e000856109fa 0x340200bc08102e5 0x14c1ce8057012a) (w 0x1bec02a40278002 0x2d2021c15b0ce6 0x5c430740558002 0x15e00080ab0862)) (q (w 0x140c015829b037d 0x1de00085170862 0x1fe392822110c1 0xec009c2150025) (w 0x1dc018800111de 0x2540308012812b 0x1dc018800111de 0x2ca41c7809c8027))))) (q (q (q (q (w 0x4c000851700fe 0x166452d40138406 0x2ea45bc856305aa 0x427d80030002) (w 0x2db446889c680c3 0x1f5c6968d871146 0x144c1568bb080ef 0x224403b80fb0eae)) (q (w 0x1f5c400885f0ab2 0x136417240778002 0xc42b5807680ff 0x1de411801300fa) (w 0x298c009832d0219 0x18421a805303b2 0x1dc1ce800104d2 0xe8c14d80cc812b))) (q (q (w 0x40018a110862 0x223c01f8a328153 0x222445487b309a2 0x1c4435786fb009a) (w 0x19dc339865912a2 0x20419988f10cc6 0xaac0a5403f81f6 0xfc6938b430642)) (q (w 0x2a401880c50002 0x3bac160888a807f 0x1cc1b140ab83ea 0x1d5c12b8d5b0eda) (w 0x5e415582c90156 0xc000815b00fe 0x2a401880fb018a 0x1b34233403f807e)))) (q (q (q (w 0xbda055cebd07e2 0x119c2f886fb0e1e 0x324c75e83f106fa 0xc5d484d10156) (w 0x1d8a055c7c90002 0x5e41648ca70582 0x1f4c05587a300fe 0x2ea401f8ca50fba)) (q (w 0x31403080030002 0x80c0548031012a 0x2324519403f8026 0xc8c2f882ab05ee) (w 0x33ac61e40ab8002 0x27a05acb7106fa 0xb043b4409f8156 0x1fc0bc82c9187a))) (q (q (w 0x20a419c809f0f4e 0x2ea401f8815103e 0x25406280a90062 0xc000820300c2) (w 0x14cc013403f8026 0x84445a40278002 0x208c013803101f6 0x9e01f80770fae)) (q (w 0x11cc14d8a110fcd 0x1de00180010862 0xc403fc0fb001d 0xfc0138077012b) (w 0x114016409f8026 0x1efc3e78cab0fa6 0x1dc0188001013e 0xb6009803f004e)))))) (q (q (q (q (q (w 0x164443986b90ed1 0x554414409f8002 0x205440f8339013e 0x1dc018802d12b6) (w 0xfc00984990002 0x14c01c402d804e 0xe6000839d04d2 0x9a404680430885)) (q (w 0xf0c07d8001073a 0x1c201cc0390062 0xf0c00980391956 0x4e01f8027005a) (w 0x1f8453184010ed1 0xe7402982690026 0x80c0008027005a 0x9e02a88a28027))) (q (q (w 0x1ba016c0b10061 0x2f440c403980fa 0x22f40238054807f 0x10e4538809110a) (w 0x4ca01cc2030071 0x101201dc0010076 0xec0308cd90a1a 0x1be2c880a0808f)) (q (w 0x3a1c125849f062d 0x207c40a895512b6 0xc4023806f1032 0xee030803b003e) (w 0x11e2c883bb0efd 0x11c03783bb0ed1 0x164401d80330062 0xee01c80610026)))) (q (q (q (w 0x1140188033003d 0x7e01c80610076 0x21f2019c0010541 0x1eca00bc855002e) (w 0x313444580510112 0x191432e856b02e6 0x2045b887ea8077 0x2c3400b803b1926)) (q (w 0x2ea403d80e308ea 0x40018c011376 0x4c00f80390066 0xe401980950ad6) (w 0x1e9c1608dec802f 0x6c40048ba90ed2 0x207c40a89551052 0xc00080171032))) (q (q (w 0x4c00f80390066 0x16541dd87768013 0x262401140179116 0x5cc04b8073076e) (w 0x1964388801703ea 0x15ac32286f70e02 0xc5d48c010066 0x5e00980390002)) (q (w 0x16541dd80550eed 0x5e416482c707aa 0x5c01884e501f6 0xe401980090006) (w 0x5e009801f0002 0x2ea467586e71879 0x20a405183f10ed2 0x2400180171032))))) (q (q (q (q (w 0x4c00f80010072 0xeb42c687308013 0xdac13682ab02f2 0x3a1c4af86af0276) (w 0x1f742d18dc303ea 0x1f0c49187d319f2 0xcc00487bf0f9e 0x4c2b580010c16)) (q (w 0x18b2004c01f0072 0x257c3ac88651a0e 0xa6435286a11256 0x16242aa8b1303e2) (w 0xdfc2ec800b0482 0x28b401085d70d2a 0xcc423781b5058a 0xb740718c550fce))) (q (q (w 0x145c16d804f0056 0x87c431400b8002 0x3ec27e885510ca 0xe4009800b0062) (w 0x5a2005c009003e 0xcac52883b10c22 0x20544aa88290146 0x1f7c40d8819104e)) (q (w 0x7c009856b0016 0x16c002400b8012 0xb6c005897f16de 0xe400980010a2e) (w 0x22a4014885a800b 0x1942005c8890ff2 0xa9448b8521039e 0x3c4005801783ea)))) (q (q (q (w 0x3c4c087010cb2 0x10c15986450dee 0x352005c0010ad6 0x20a4322801b0e02) (w 0x1f7c40d8827102a 0x6c00580948037 0x24002801f0026 0x2bc1fc80108017)) (q (w 0x10c159800701c6 0x162003c0010ad6 0x179c0a38145046e 0x20a419582950ac2) (w 0x206c40c881f104e 0x4c2b580070fbe 0x24002801f0072 0x87c45440078016))) (q (q (w 0x3ec02a88a710fa 0x1c018803f0017 0x2400f8013000a 0x32ac4778070800b) (w 0x7c00480050f86 0x34f2002c2030002 0x11cc00140078566 0x60c32040098002)) (q (w 0x6e400240118b22 0x7940088ee68027 0x329a008c0051d8e 0x38c209401f9752) (w 0x23bc3e98003009a 0x7a010c2c10002 0xb0401087c91bfa 0x19644a887110fae))))))) (q (q (q (q (q (q (w 0x3b1c0d780030dee 0x141f380991266 0x102200fc0010026 0x120c37b850b0cb2) (w 0x7d400f865b1956 0x1efc3e788ef0fa6 0x264008808f0026 0x80c00283e70002)) (q (w 0x4600080e0800b 0xe8c02b8165005d 0x4e00080031422 0x414281010ac5) (w 0x403e8074803f 0x84009802c8043 0xa041df84e88027 0xe8c28181bf03ae))) (q (q (w 0x55c0018a110862 0x3ec01340238002 0x10fc01340298062 0x16c2013c0130002) (w 0x8c4988107151e 0x55c24c8a11114a 0x1fa011c0010a32 0x7c01180310116)) (q (w 0x4c28c8157004e 0x25ba009c0050002 0x9e3b4801f8002 0x2a72008c8230022) (w 0x692015c1e509b6 0xbe0008a3d06e6 0x22c40a819f0495 0x55c411802f1052)))) (q (q (q (w 0xc40088519103e 0x4c3ef881b0182 0x16d2008c0050002 0x4e010802d0002) (w 0xa6009807d0051 0x414281290ac5 0x4ec0408086805f 0x1fc443f89a510aa)) (q (w 0x10345f8830115da 0x38c07880f708ea 0x198449f8001001e 0x221c041805c8067) (w 0xeb418083188073 0xfc41b580330126 0x220c30584671d0e 0xbc01c8dc30df6))) (q (q (w 0xbc4f480010a32 0x190c3ac40338a32 0x12c64a403990ca 0x92c3ac887d1a8e) (w 0xee68384c30102 0x93c32780491039 0x24fc040824b0eb2 0x8fa01fc6611256)) (q (w 0x14f451381990ade 0x215442e83371a4e 0xc04136803f10b6 0xcc420680390076) (w 0x3c407b847908ea 0x1abc000800f01c6 0x24fc37b87111b86 0x203a01cc6611256))))) (q (q (q (q (w 0xe54034403b878a 0x12f42618e6d0fe6 0xc041b58318807f 0xec01f84671d0e) (w 0x24c15e8901075a 0xbc142860b0072 0x220c0018c010012 0x14646e186fb0002)) (q (w 0x1d4c4af803302da 0x4c00280290b46 0x4e00080750022 0x1544013800112d5) (w 0x1a8a013c0051046 0x259c128809103fa 0x9646ea40298002 0x741aa813d00d6))) (q (q (w 0x300401e8295187a 0x414288190006 0xa0c40a401d9052 0xca4563402f92aa) (w 0xc401780b5064a 0x28c3b483f1003a 0x4142881f1032 0x20a441085191046)) (q (w 0x9c28c88230052 0x4600280110026 0x7c3b140138fae 0x4400080130462) (w 0x4a44be4013800a 0x32940d187c8803b 0x8c018808b006a 0x743ee80010f9e)))) (q (q (q (w 0x111451340238f86 0xdac398868d0ada 0x1f3467c892314a2 0xeb438e8d9f0046) (w 0x5e419181db0cae 0x257c38882ab055a 0x1f742d186f70276 0x1f4c0fa87d7003a)) (q (w 0x1f3c3e187d50026 0x430580110f7e 0x844114011800a 0x88408882a68027) (w 0x190200ec0010862 0xb4c1bd859d09ae 0x10c400e852b0ba6 0xd2407f401d8002))) (q (q (w 0x1cc18280ad064a 0xc407d84fd094a 0x860098011003a 0x13f42528e4d016d) (w 0x17a2011c6f70cb2 0xe142e886f309fe 0x22bc44288630102 0x9e1b688991012)) (q (w 0x8c00080e31312 0x4c01080050022 0x212010c02d056a 0xb845ce8c3d026e) (w 0x38740cd84bd07e2 0x406080310316 0x8400888270026 0x79441e80c68053)))))) (q (q (q (q (q (w 0x255440a8e1b0f4e 0x400185ed056a 0xce40c80051042 0x9f41f88b9d0109) (w 0x62c70e819b097a 0xa440c80330062 0x440008021104e 0x10fc01140218026)) (q (w 0x1d415a80110002 0x8dc02040298002 0x24fc07c80f3186a 0x370c33081030d5e) (w 0x209c41480c10062 0xa43ef881b1042 0x14bc00880050002 0x20404d40298042))) (q (q (w 0x3962019c8af10c6 0x185c24585250c72 0x19c61a867f1186 0x1bec35783b11496) (w 0x3c44958dc30e7e 0x24fc12782b301ee 0x1d1c5f040358cc2 0x2154683886510ae)) (q (w 0x1abc127819d006a 0x3dc330893f1b86 0x6640678854806b 0xcc22f80350102) (w 0x257c32e802301c6 0x14bc00885a30c8a 0xad400280210052 0x2c2c3f04023805a)))) (q (q (q (w 0x63c0c6806301a2 0x113c3b4813d038e 0x130c0018955102a 0x206400085ed056a) (w 0xb9c17687a70316 0x20a440c84c3169e 0xa40118821104e 0x4400280130042)) (q (w 0x864a588f08027 0x2040108007094d 0xdf43d88158800f 0x251c649813d0a92) (w 0x349c43184a70d56 0x17643ff80071c9a 0x428182411432 0x421f80050a32))) (q (q (w 0x1e009801103fe 0x1c029805f037d 0xc00084310a06 0x1e00280130a32) (w 0x3ec0818055114d 0x4c00380310043 0x1e4412540078022 0x255440a8e87062e)) (q (w 0x256c0188013103e 0x4400380010182 0xd4c1a587e08047 0x208c25e82bb04ea) (w 0x3874743876907e2 0xc44ad802300a6 0x400388270182 0x4400980050a32))))) (q (q (q (q (w 0x30d40fc8288800f 0x1ba435784bd0f4e 0x19146e18e8711ce 0x209c414881f12b6) (w 0xc401087df1036 0x146400080070166 0x1e0088013000a 0x38c00087ff004d)) (q (w 0x3e28c800f03fe 0x400782090049 0x4c002800100ea 0x62007c0070022) (w 0x67425283850226 0x206c3ef8955102a 0x208a00cc6611256 0x422f80190412))) (q (q (w 0x6640f88191042 0x2e241a98e3d1879 0x12f41f882e116b2 0x387401781e51046) (w 0x6401882ff13d6 0x19143b486fb0cba 0x209c40c881f1b86 0x14000800f1042)) (q (w 0x3e00380110026 0x15414a826d006d 0x202445e88851bc2 0x370c3578899114e) (w 0x129200cc00b0062 0x544544021816e 0x22243fc887d0792 0x5a00acdc30d5e)))) (q (q (q (w 0x5400bc6590002 0x16cc01080f101ee 0x2c01880190566 0x370c35785a312be) (w 0x1c00786f70cb2 0x2ba005c0110026 0x129407180a700da 0x1e9c0a281c7046e)) (q (w 0x240b78c45052a 0x1da44ad848f07e2 0x206400d8a510146 0x1f7c40d88271052) (w 0x1c0078dc30016 0x1e00880030002 0x28543e980e31381 0x19640cd8031003a))) (q (q (w 0x1f0c00087d70dee 0x369a004c7db1956 0x8e4389833d0c52 0x38342d18dc303ea) (w 0x1f3c3df87dd00ca 0x1f543ed8cab0f86 0x17d404e400b800a 0x374c2f6858f0c7e)) (q (w 0x110448b400f8002 0x3c3e981f5002e 0x19643b1819b0062 0x1f5c70686f705ce) (w 0x32ac3ed800b0012 0x80c00880070f86 0x54428c8806800f 0x2601581e51712)))))))) (q (q (q (q (w 0xa005c1b9000d 0x4763800d0012 0x3b9a004c005000e 0x140048933003e) (w 0xd8c68f400f800e 0xdf47648e2500e6 0xa140ab87d70116 0x56c00785191d9a)) (q (w 0x3b1c00681af0006 0x2c4998e530002 0x1400383e70132 0xcec03c81488007) (w 0x134712841908c6 0x3b2471081c9070a 0x1efc763816d1ca6 0x254432c85a30ea6))) (q (q (w 0x198449586f70e22 0x1c722800507ce 0xed2004c00919f2 0x7d43eb80090356) (w 0x1c44001800f1d9a 0x14499800b0dee 0x1a001c0070132 0x142c2ec80a51dce)) (q (w 0x2c2418cab1d8e 0x1c1f380030cb6 0x230c00080c2800b 0x179c2f286f712a2) (w 0x3912004c4830a16 0x230c3e780090262 0x14047850b0bce 0x2c3df8cab0906)))) (q (w 0x1c1f380030cb6 0x240fa80de8013 0x1bdc28586590bce 0x32ac2418005011e) (w 0x196c00587bf0f9e 0xf9c00080990006 0x1058203000e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u88 := (R u24 Z1182 24)
  have u22 := (R u32 (R u24 (R u23 Z1184 23) 24) 32)
  have u20 := (R u32 (R u24 (R u23 Z1187 23) 24) 32)
  have u8 := (R u32 (R u24 (R u23 Z1190 23) 24) 32)
  have u56 := (R u32 (R u24 (R u23 Z1191 23) 24) 32)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4009 u56 56),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z953,Z2047,Z3010⟩,⟨⟨(R u23 Z320 23),(R Z4129 u56 56),(R u23 Z320 23),(R u23 Z320 23)⟩,(R u82 Z1331 82),(R u48 Z2228 48),Z3489⟩,⟨Z539,(R Z1548 u96 96),(R u48 Z2448 48),Z3762⟩,⟨Z713,Z1854,(R (R Z2747 u119 119) u125 125),(R Z3917 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4045,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2088,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z400 u88 88),Z4153,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u95 Z1372 95),(R Z2297 u61 61),Z3574⟩,⟨Z562,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R Z750 u31 31),Z1894,Z2795,Z3939⟩⟩,⟨⟨⟨Z194,(R Z4064 u29 29),Z194,Z194⟩,Z1235,(R Z2116 u97 97),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1428,(R u48 Z2331 48),Z3639⟩,⟨Z620,Z1768,(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u22 22),Z4111,(R (R (R Z270 u2 2) u8 8) u22 22),(R (R (R Z270 u2 2) u8 8) u22 22)⟩,Z1286,Z2172,Z3341⟩,⟨(R Z510 u66 66),(R u95 Z1487 95),(R Z2376 u112 112),Z3706⟩,⟨Z660,(R Z1796 u97 97),Z2693,(R Z3896 u8 8)⟩,⟨(R u82 Z903 82),(R Z1984 u55 55),Z2971,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4013,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z966 u87 87),(R Z2059 u112 112),Z3017⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,Z1341,Z2233,Z3496⟩,⟨Z544,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R u48 Z2459 48) u64 64),Z3771⟩,⟨Z718,Z1868,Z2753,Z3921⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1071 u87 87),Z2094,Z3195⟩,⟨⟨(R Z404 u88 88),Z4157,(R Z404 u88 88),(R Z404 u88 88)⟩,(R Z1391 u123 123),Z2307,Z3579⟩,⟨Z593,(R u98 Z1739 98),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨(R u95 Z762 95),(R Z1901 u97 97),Z2897,(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4091,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1256 u29 29),(R u34 Z2125 34),Z3318⟩,⟨(R u65 Z450 65),Z1440,(R u48 Z2341 48),Z3661⟩,⟨(R Z639 u29 29),Z1778,Z2647,Z3868⟩,⟨Z830,(R u98 Z1944 98),Z2947,Z3969⟩⟩,⟨⟨⟨Z283,Z4116,Z283,Z283⟩,(R u18 Z1297 18),(R Z2193 u59 59),Z3439⟩,⟨Z517,(R u32 Z1512 32),(R Z2381 u112 112),Z3722⟩,⟨Z666,(R u34 Z1802 34),Z2699,(R Z3901 u8 8)⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),Z2989,Z3993⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4034 u29 29),Z88,Z88⟩,(R u82 Z1010 82),Z2067,Z3087⟩,⟨⟨(R Z347 u87 87),(R Z4145 u56 56),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1355,(R u48 Z2241 48),Z3539⟩,⟨Z548,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2511,Z3787⟩,⟨Z722,Z1880,Z2781,Z3929⟩⟩,⟨⟨⟨Z139,(R Z4055 u29 29),Z139,Z139⟩,(R u82 Z1119 82),Z2102,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1400 32),(R (R Z2323 u111 111) u125 125),Z3615⟩,⟨Z612,Z1746,Z2598,Z3837⟩,⟨(R u32 Z780 32),(R u34 Z1910 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4101,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R u98 Z2148 98),Z3324⟩,⟨Z486,(R Z1445 u96 96),(R u48 Z2345 48),Z3686⟩,⟨Z648,Z1782,Z2678,Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),Z1955,(R (R Z2960 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4120 u56 56),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1306 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3456⟩,⟨Z524,Z1532,(R u63 (R u48 Z2392 48) 63),Z3735⟩,⟨Z695,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),(R Z3908 u8 8)⟩,⟨Z917,Z2011,Z2994,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z2077,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z383,Z4149,Z383,Z383⟩,(R (R Z1367 u31 31) u59 59),Z2276,Z3559⟩,⟨Z557,(R u34 (R u1 Z1669 1) 34),(R Z2537 u97 97),Z3794⟩,⟨Z735,Z1887,Z2788,Z3935⟩⟩,⟨⟨⟨Z185,(R Z4060 u29 29),Z185,Z185⟩,(R u24 (R u23 Z1130 23) 24),(R Z2111 u97 97),Z3223⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1407 32),(R Z2327 u125 125),Z3620⟩,⟨(R Z616 u108 108),Z1763,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u48 (R u32 Z787 32) 48),(R u34 Z1922 34),Z2921,Z3958⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,(R u98 Z2161 98),Z3333⟩,⟨Z498,Z1478,Z2364,Z3692⟩,⟨Z653,Z1792,Z2682,Z3884⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,Z2965,Z3978⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4125,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1323 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3464⟩,⟨Z530,Z1536,(R u63 Z2399 63),Z3756⟩,⟨Z703,(R u98 Z1838 98),Z2732,(R Z3913 u8 8)⟩,⟨Z937,Z2040,Z3001,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4010 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,Z2053,Z3013⟩,⟨⟨Z328,Z4130,Z328,Z328⟩,(R u82 Z1332 82),(R u48 Z2229 48),Z3491⟩,⟨Z541,(R u127 (R u95 Z1592 95) 127),(R u48 Z2453 48),Z3763⟩,⟨Z715,Z1860,(R (R Z2748 u119 119) u125 125),Z3918⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4046 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,Z2089,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z401,(R Z4154 u56 56),Z401,Z401⟩,(R u95 Z1373 95),(R Z2299 u61 61),Z3575⟩,⟨Z564,(R u98 Z1735 98),(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u95 Z753 95),Z1898,Z2802,Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4079,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,Z2117,(R Z3229 u128 128)⟩,⟨(R u65 Z446 65),Z1429,(R u48 Z2332 48),Z3641⟩,⟨Z622,Z1769,(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨Z805,(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨Z275,Z4112,Z275,Z275⟩,Z1288,Z2174,Z3372⟩,⟨Z512,Z1490,(R Z2377 u112 112),Z3716⟩,⟨Z663,Z1799,Z2695,(R Z3897 u8 8)⟩,⟨(R u82 Z906 82),Z1991,Z2972,(R Z3985 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4014,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z969 u87 87),(R Z2063 u112 112),Z3071⟩,⟨⟨Z335,Z4142,Z335,Z335⟩,Z1343,(R u48 Z2235 48),Z3498⟩,⟨Z545,(R u32 (R u24 Z1617 24) 32),(R (R u48 Z2460 48) u64 64),Z3773⟩,⟨Z719,Z1872,Z2761,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4051 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1072 u87 87),Z2096,Z3196⟩,⟨⟨(R Z405 u88 88),(R Z4158 u56 56),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1394,Z2309,Z3602⟩,⟨Z594,(R u98 Z1740 98),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨(R u95 Z767 95),(R Z1903 u97 97),(R (R Z2906 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1260 u29 29),(R u34 Z2131 34),Z3319⟩,⟨(R u65 Z452 65),(R Z1441 u96 96),(R u48 Z2342 48),Z3670⟩,⟨(R Z643 u29 29),Z1779,Z2655,Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1948 98),Z2948,Z3970⟩⟩,⟨⟨⟨Z287,Z4117,Z287,Z287⟩,(R u18 Z1299 18),(R Z2195 u59 59),Z3445⟩,⟨Z518,(R u32 Z1513 32),(R u63 (R u48 Z2385 48) 63),Z3724⟩,⟨Z670,(R u34 Z1810 34),Z2700,(R (R Z3902 u8 8) u29 29)⟩,⟨(R u82 Z912 82),(R (R Z2008 u111 111) u119 119),Z2990,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1011 82),Z2070,Z3091⟩,⟨⟨(R Z349 u87 87),(R Z4146 u56 56),(R Z349 u87 87),(R Z349 u87 87)⟩,(R (R Z1363 u31 31) u59 59),(R u48 Z2242 48),Z3540⟩,⟨Z551,(R u34 (R u1 Z1663 1) 34),Z2512,Z3789⟩,⟨Z723,Z1881,Z2782,Z3930⟩⟩,⟨⟨⟨Z172,(R Z4057 u29 29),Z172,Z172⟩,(R u82 Z1120 82),Z2103,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),(R Z4162 u56 56),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1401 32),(R Z2324 u111 111),Z3616⟩,⟨(R Z613 u108 108),Z1751,Z2604,Z3840⟩,⟨(R u48 Z781 48),(R u34 Z1911 34),(R (R Z2911 u88 88) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4103,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1271,(R u98 Z2151 98),Z3325⟩,⟨Z488,(R u95 Z1474 95),Z2361,Z3688⟩,⟨Z650,Z1789,Z2679,Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,(R (R Z2961 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,(R u82 Z1316 82),(R (R Z2218 u108 108) u111 111),Z3460⟩,⟨Z525,Z1533,(R u63 Z2394 63),Z3738⟩,⟨Z697,(R u98 Z1828 98),(R (R Z2722 u55 55) u61 61),(R Z3910 u8 8)⟩,⟨(R u23 Z934 23),(R u48 Z2013 48),Z2995,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z1039 23),Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z384,Z4150,Z384,Z384⟩,(R u95 Z1368 95),Z2281,Z3560⟩,⟨Z558,(R u34 Z1719 34),(R Z2538 u97 97),Z3799⟩,⟨(R Z747 u31 31),Z1888,Z2789,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z186,(R (R Z4061 u29 29) u56 56),Z186,Z186⟩,(R u24 (R u23 Z1132 23) 24),(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1413 32),(R (R Z2328 u111 111) u125 125),Z3632⟩,⟨(R Z617 u108 108),Z1764,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u32 Z789 32),(R u34 Z1924 34),Z2922,Z3959⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1282,(R u98 Z2163 98),Z3335⟩,⟨Z501,Z1479,Z2365,Z3697⟩,⟨Z654,(R Z1793 u97 97),Z2690,Z3885⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R Z1979 u55 55),Z2966,Z3979⟩⟩,⟨⟨⟨(R u23 Z317 23),Z4126,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1325 82),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨Z531,Z1545,(R u63 Z2401 63),Z3758⟩,⟨Z704,(R u98 Z1841 98),Z2733,(R (R Z3914 u8 8) u56 56)⟩,⟨(R Z941 u20 20),Z2041,Z3003,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4011,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z964 u87 87),Z2056,Z3015⟩,⟨⟨Z330,Z4131,Z330,Z330⟩,(R u82 Z1334 82),(R u48 Z2230 48),Z3493⟩,⟨Z542,(R u127 (R u95 Z1595 95) 127),(R (R u48 Z2456 48) u64 64),Z3764⟩,⟨Z716,Z1866,(R (R Z2750 u119 119) u125 125),Z3919⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1069,Z2091,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z402 u88 88),Z4155,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u95 Z1379 95),(R Z2300 u61 61),Z3577⟩,⟨Z588,(R u98 Z1736 98),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨(R u95 Z756 95),(R Z1899 u97 97),Z2804,Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4081,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1245,(R u34 Z2119 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z447 65),Z1430,(R u48 Z2333 48),Z3644⟩,⟨Z631,Z1770,(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨Z808,(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),(R Z3965 u29 29)⟩⟩,⟨⟨⟨Z276,Z4113,Z276,Z276⟩,(R u18 Z1290 18),Z2179,Z3424⟩,⟨Z513,(R Z1498 u125 125),(R Z2378 u112 112),Z3718⟩,⟨Z664,(R u34 Z1800 34),Z2696,(R Z3898 u8 8)⟩,⟨(R u82 Z907 82),Z1997,Z2977,(R Z3986 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),Z2064,Z3085⟩,⟨⟨Z341,Z4143,Z341,Z341⟩,Z1344,(R u48 Z2236 48),Z3517⟩,⟨Z546,(R u32 (R u24 Z1620 24) 32),Z2488,Z3774⟩,⟨Z720,Z1875,(R (R Z2776 u22 22) u56 56),(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4053 u29 29),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1107 82),Z2097,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R u32 Z1395 32),Z2311,Z3613⟩,⟨Z597,(R u98 Z1742 98),(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R Z772 u111 111),Z1905,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4095 u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1265,(R u34 Z2134 34),Z3321⟩,⟨Z455,(R Z1442 u96 96),(R u48 Z2343 48),Z3680⟩,⟨Z645,Z1780,(R (R Z2670 u20 20) u56 56),Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1949 98),Z2958,Z3971⟩⟩,⟨⟨⟨Z288,Z4118,Z288,Z288⟩,(R u18 Z1303 18),(R Z2196 u59 59),Z3449⟩,⟨Z519,(R u32 Z1516 32),(R u63 (R u48 Z2388 48) 63),Z3726⟩,⟨Z671,(R u34 Z1811 34),Z2706,(R Z3906 u8 8)⟩,⟨(R u82 Z914 82),(R (R Z2009 u111 111) u119 119),Z2991,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2074,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z352 u87 87),Z4147,(R Z352 u87 87),(R Z352 u87 87)⟩,(R (R Z1364 u31 31) u59 59),Z2243,Z3543⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),Z2513,Z3792⟩,⟨Z724,Z1882,Z2783,Z3932⟩⟩,⟨⟨⟨Z175,(R Z4058 u29 29),Z175,Z175⟩,(R u82 Z1121 82),Z2106,Z3220⟩,⟨⟨(R u1 Z421 1),(R Z4163 u56 56),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1404,(R (R Z2325 u111 111) u125 125),Z3618⟩,⟨(R Z614 u108 108),Z1752,Z2610,Z3842⟩,⟨(R u32 Z783 32),(R u34 Z1916 34),Z2912,Z3956⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,(R u98 Z2152 98),Z3327⟩,⟨Z489,(R u95 Z1475 95),Z2362,Z3690⟩,⟨Z651,Z1790,Z2680,Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,(R Z2963 u125 125),Z3976⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4122,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u82 Z1319 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3462⟩,⟨Z528,Z1534,(R u63 Z2396 63),Z3739⟩,⟨Z701,(R u98 Z1829 98),(R (R Z2724 u55 55) u61 61),(R Z3911 u8 8)⟩,⟨(R u23 Z935 23),(R u48 Z2016 48),Z2997,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4043,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1048 u22 22) u29 29),Z2083,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,Z1369,Z2283,Z3561⟩,⟨Z559,(R u34 Z1724 34),(R Z2539 u97 97),Z3800⟩,⟨(R Z748 u31 31),Z1892,Z2793,Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4062 u29 29),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u24 (R u23 Z1135 23) 24),(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4167,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1423,Z2329,Z3633⟩,⟨Z618,Z1765,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u48 Z790 48),(R u98 Z1932 98),Z2932,Z3960⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4109,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1283,(R Z2166 u108 108),Z3337⟩,⟨Z504,Z1481,Z2374,Z3703⟩,⟨Z657,(R Z1794 u97 97),Z2691,Z3886⟩,⟨(R u82 Z901 82),(R Z1982 u55 55),Z2968,Z3980⟩⟩,⟨⟨⟨Z318,Z4127,Z318,Z318⟩,(R u82 Z1328 82),(R u48 Z2224 48),Z3467⟩,⟨Z532,Z1546,(R u63 Z2402 63),Z3759⟩,⟨Z706,(R Z1850 u108 108),Z2736,(R Z3915 u8 8)⟩,⟨Z951,Z2043,Z3004,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z965 u87 87),(R Z2058 u112 112),Z3016⟩,⟨⟨Z331,Z4132,Z331,Z331⟩,Z1337,Z2231,Z3495⟩,⟨Z543,(R u127 (R u95 Z1598 95) 127),(R (R u48 Z2458 48) u64 64),Z3765⟩,⟨Z717,Z1867,(R (R Z2752 u119 119) u125 125),Z3920⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1070 u87 87),Z2093,Z3177⟩,⟨⟨(R Z403 u88 88),Z4156,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u95 Z1384 95),(R Z2302 u61 61),Z3578⟩,⟨Z590,(R u98 Z1737 98),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R u95 Z758 95),(R Z1900 u97 97),Z2805,Z3944⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4083,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1251,(R u34 Z2122 34),Z3317⟩,⟨(R u65 Z449 65),Z1436,Z2339,Z3651⟩,⟨Z633,Z1777,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨Z814,(R u98 Z1943 98),Z2946,Z3967⟩⟩,⟨⟨⟨Z282,Z4114,Z282,Z282⟩,(R u18 Z1293 18),(R Z2191 u59 59),Z3437⟩,⟨Z515,Z1500,(R Z2379 u112 112),Z3719⟩,⟨Z665,(R u34 Z1801 34),Z2697,(R Z3899 u8 8)⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),Z2978,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4016,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z2065,Z3086⟩,⟨⟨Z344,Z4144,Z344,Z344⟩,Z1349,(R u48 Z2240 48),Z3524⟩,⟨Z547,(R u32 (R u24 Z1623 24) 32),Z2499,Z3784⟩,⟨Z721,Z1877,(R (R Z2779 u22 22) u56 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4054 u29 29),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),Z2100,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1398,Z2320,Z3614⟩,⟨Z599,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2594,Z3835⟩,⟨Z777,(R u34 Z1906 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3951⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4097,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,(R u34 Z2137 34),Z3323⟩,⟨Z478,(R Z1443 u96 96),(R u48 Z2344 48),Z3684⟩,⟨Z646,Z1781,(R (R Z2673 u20 20) u56 56),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨Z293,Z4119,Z293,Z293⟩,(R u18 Z1305 18),Z2211,Z3451⟩,⟨Z522,(R (R Z1525 u22 22) u29 29),(R u63 (R u48 Z2390 48) 63),Z3733⟩,⟨Z694,(R u34 Z1813 34),Z2719,(R Z3907 u8 8)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2010 u111 111) u119 119),Z2992,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u88 88),Z2076,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z380,Z4148,Z380,Z380⟩,(R (R Z1366 u31 31) u59 59),Z2247,Z3553⟩,⟨Z556,(R u34 (R u1 Z1668 1) 34),Z2525,Z3793⟩,⟨Z726,Z1886,Z2787,Z3934⟩⟩,⟨⟨⟨Z184,(R Z4059 u29 29),Z184,Z184⟩,(R Z1126 u88 88),Z2109,Z3222⟩,⟨⟨(R u1 Z423 1),(R Z4164 u56 56),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u32 Z1406 32),(R (R Z2326 u111 111) u125 125),Z3619⟩,⟨(R Z615 u108 108),Z1754,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u48 Z784 48),(R u34 Z1917 34),Z2920,(R Z3957 u56 56)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,(R u98 Z2160 98),Z3328⟩,⟨Z497,(R u95 Z1476 95),Z2363,Z3691⟩,⟨Z652,Z1791,Z2681,Z3883⟩,⟨(R u82 (R u65 Z864 65) 82),Z1962,(R (R Z2964 u123 123) u125 125),(R Z3977 u56 56)⟩⟩,⟨⟨⟨Z315,Z4123,Z315,Z315⟩,(R u82 Z1322 82),(R (R Z2220 u108 108) u123 123),Z3463⟩,⟨Z529,Z1535,(R u63 Z2398 63),Z3741⟩,⟨Z702,(R u98 Z1837 98),(R (R Z2726 u55 55) u61 61),(R Z3912 u8 8)⟩,⟨(R u23 Z936 23),(R (R Z2034 u8 8) u56 56),Z2998,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z2086,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z394,Z4152,Z394,Z394⟩,Z1370,Z2285,Z3572⟩,⟨Z560,(R u34 Z1726 34),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R Z749 u31 31),Z1893,Z2794,Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4063 u29 29),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1424,(R u48 Z2330 48),Z3635⟩,⟨Z619,Z1766,Z2623,Z3858⟩,⟨(R u48 (R u32 Z793 32) 48),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z244,(R Z4110 u56 56),Z244,Z244⟩,Z1285,Z2170,Z3339⟩,⟨(R Z509 u66 66),(R u95 Z1485 95),Z2375,Z3704⟩,⟨Z659,(R Z1795 u97 97),Z2692,(R Z3895 u8 8)⟩,⟨(R u82 Z902 82),(R Z1983 u55 55),Z2969,Z3983⟩⟩,⟨⟨⟨(R u23 Z319 23),Z4128,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u82 Z1329 82),Z2226,Z3488⟩,⟨Z536,(R Z1547 u96 96),(R u48 Z2446 48),Z3760⟩,⟨Z711,Z1852,Z2745,(R Z3916 u8 8)⟩,⟨Z952,Z2044,Z3007,Z4008⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
