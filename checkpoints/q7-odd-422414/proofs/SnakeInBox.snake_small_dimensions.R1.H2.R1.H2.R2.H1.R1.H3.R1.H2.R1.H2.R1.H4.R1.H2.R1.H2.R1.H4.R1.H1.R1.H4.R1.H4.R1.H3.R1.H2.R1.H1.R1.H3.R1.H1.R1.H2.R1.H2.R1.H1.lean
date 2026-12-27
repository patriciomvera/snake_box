import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 90119) (lf 12550856883) (lf 1810525) (lf 102265185058846)) (node (lf 100615985504407) (lf 4094124085) (lf 1908841) (lf 136354072559706)) (node (lf 53328528793629) (lf 6241755211) (lf 134706483716307) (lf 53328528793629)) (node (lf 58827831877675) (lf 7852433491) (lf 3178821) (lf 58827831877675))) (node (node (lf 112161730035853) (lf 9002857885867424759956) (lf 6510338135) (lf 126455514972206)) (node (lf 119309428007049) (lf 4228243487) (lf 4501501008774590709802) (lf 133057014022256)) (node (lf 88521357631641) (lf 4058707078566841499718) (lf 2039929) (lf 88521357631641)) (node (lf 12685025453) (lf 423386749323591702) (lf 3342709) (lf 12685025453))) (node (node (lf 114908697059465) (lf 8120639543) (lf 15101305041) (lf 1490998)) (node (lf 12550643867) (lf 127008023060679) (lf 131957302050988) (lf 12550643867)) (node (lf 12081004712) (lf 53331750412305) (lf 8255332411) (lf 12081004712)) (node (lf 96768768688270) (lf 66526426882073) (lf 131951059927056) (lf 96768768688270))) (node (node (lf 1728667) (lf 1116994424494424216) (lf 61029942616163) (lf 131955220676686)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 62129454063665) (lf 8117288054694580748428)) (node (lf 3825541159) (lf 123709085524113) (lf 3187075) (lf 3825541159)) (node (lf 132503030849705) (lf 136903761928345) (lf 136349643374616) (lf 132503030849705)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 123709890978005) (lf 123155906297886)) (node (lf 14429708439) (lf 103916399599773) (lf 13282160193960348811304) (lf 131956428636256)) (node (lf 2214846481) (lf 14027432139) (lf 133605831098546) (lf 2214846481)) (node (lf 129204361732267) (lf 14564368595) (lf 3342661) (lf 129204361732267))) (node (node (lf 43433863553039) (lf 279253966913847318) (lf 6376087631) (lf 136351119769646)) (node (lf 7969822186296669536392) (lf 34088887386144) (lf 129758144512202) (lf 2031736)) (node (lf 123705863954585) (lf 114912858300615) (lf 66528238960696) (lf 123705863954585)) (node (lf 15906349229) (lf 119311441649815) (lf 83572547584016) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 8120639529) (lf 15101272225) (lf 123157785346106)) (node (lf 14698143899) (lf 126458200129735) (lf 7584211047) (lf 14698143899)) (node (lf 56628540203047) (lf 62128917192721) (lf 1007727) (lf 56628540203047)) (node (lf 3288719405) (lf 136903762043093) (lf 85772107743256) (lf 3288719405))) (node (node (lf 10537345173) (lf 4501284810151336230938) (lf 495453140528414790) (lf 119861129461846)) (node (lf 1302559) (lf 1663051) (lf 16175177961) (lf 1302559)) (node (lf 11879653543) (lf 1728595) (lf 3277077) (lf 11879653543)) (node (lf 1080961229026328744) (lf 67626206978131) (lf 102265050841116) (lf 1080961229026328744)))) (node (node (node (lf 109962438312073) (lf 12416622771) (lf 121510733389981) (lf 133051511095326)) (node (lf 3246879176145877778440) (lf 103915929829532) (lf 132506789404873) (lf 128658296356966)) (node (lf 53328528777241) (lf 14832771277) (lf 1675403390463148084) (lf 53328528777241)) (node (lf 128654538801323) (lf 14832836821) (lf 3211625) (lf 128654538801323))) (node (node (lf 113811198713999) (lf 101167352135846) (lf 6375989279) (lf 117659958689846)) (node (lf 32437673631771) (lf 1745097) (lf 129207784521898) (lf 32437673631771)) (node (lf 123705863905425) (lf 114363102478534) (lf 16712114393) (lf 123705863905425)) (node (lf 4058562945784431853606) (lf 118761685827734) (lf 100065222246416) (lf 4058562945784431853606))) (node (node (lf 1237141) (lf 101717107875993) (lf 63229100089443) (lf 133053390143546)) (node (lf 3394471143134332141588) (lf 7047159881) (lf 7449960527) (lf 3394471143134332141588)) (node (lf 127005338443943) (lf 123709085573321) (lf 909375) (lf 127005338443943)) (node (lf 3288702993) (lf 123709622509721) (lf 113259898847256) (lf 3288702993))) (node (node (lf 1237015) (lf 103916399583387) (lf 128108608643239) (lf 131955757547606)) (node (lf 87421577519247) (lf 120410416455883) (lf 1085497268139327664) (lf 87421577519247)) (node (lf 12416589993) (lf 14430150867) (lf 3227941) (lf 12416589993)) (node (lf 63225878470707) (lf 4501428942933745811482) (lf 126454307012636) (lf 63225878470707)))) (node (node (node (lf 95118293082253) (lf 12416622741) (lf 1008927827197264028) (lf 102266258800686)) (node (lf 119307817394325) (lf 516127) (lf 1117020816129196200) (lf 1884262)) (node (lf 2214797329) (lf 8707854109071898132620) (lf 134706483601589) (lf 2214797329)) (node (lf 3288702989) (lf 14832803989) (lf 3342701) (lf 3288702989))) (node (node (lf 113261375783055) (lf 1515577) (lf 436900847076114464) (lf 128655075131446)) (node (lf 50031738740763) (lf 47834058006599) (lf 132507057873101) (lf 50031738740763)) (node (lf 160532187676712) (lf 1712209) (lf 16711884985) (lf 160532187676712)) (node (lf 97318524510375) (lf 53332287348809) (lf 119856431841296) (lf 97318524510375))) (node (node (lf 1269911) (lf 136901614182553) (lf 15705358563) (lf 119860592590926)) (node (lf 121508719763613) (lf 15638012103) (lf 7449731119) (lf 121508719763613)) (node (lf 126455515512999) (lf 123709085573265) (lf 2040033) (lf 126455515512999)) (node (lf 91882494582086001678942224) (lf 123709622493337) (lf 126454038577176) (lf 91882494582086001678942224))) (node (node (lf 47832447049751) (lf 103366643826842) (lf 127558852821158) (lf 126458467762266)) (node (lf 87971601760398) (lf 119860593524939) (lf 64329148424243) (lf 87971601760398)) (node (lf 15637881001) (lf 133605361377491) (lf 3162411) (lf 15637881001)) (node (lf 133602945179827) (lf 120960977617098) (lf 136349911810076) (lf 133602945179827))))) (node (node (node (node (lf 17314168838) (lf 133603213631667) (lf 53332555817045) (lf 113260301500446)) (node (lf 118208171548823) (lf 4094124077) (lf 66528037642343) (lf 1785946)) (node (lf 18144022437905) (lf 6241787981) (lf 134156727894226) (lf 18144022437905)) (node (lf 58827831894059) (lf 7852466261) (lf 3195205) (lf 58827831894059))) (node (node (lf 1171471) (lf 1499191) (lf 6510338127) (lf 128654538260526)) (node (lf 6789122479188201341064) (lf 3825606689) (lf 130307900334251) (lf 136355548954736)) (node (lf 88521357631633) (lf 4058707078566841499662) (lf 66528306077785) (lf 88521357631633)) (node (lf 11879686285) (lf 423386749323493398) (lf 3252619) (lf 11879686285))) (node (node (lf 114908697043081) (lf 66524279136297) (lf 15101304993) (lf 113262180548666)) (node (lf 14698127515) (lf 127008023109831) (lf 130307833036972) (lf 14698127515)) (node (lf 1368103) (lf 62127843434513) (lf 8255266907) (lf 1368103)) (node (lf 96768768655502) (lf 66526963769417) (lf 133050571571216) (lf 96768768655502))) (node (node (lf 1728691) (lf 1531963) (lf 61029942616135) (lf 133054732320846)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 508967238281003056) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 132505178546321) (lf 3326211) (lf 3825606697)) (node (lf 132503030849681) (lf 9150593986187843240136) (lf 1245208) (lf 132503030849681)))) (node (node (node (lf 92919001391241) (lf 4094107701) (lf 123709890977997) (lf 126454441230366)) (node (lf 14429905047) (lf 103916332548268) (lf 13282196222757367775272) (lf 133055940280416)) (node (lf 53328528793617) (lf 14832738507) (lf 2007157) (lf 53328528793617)) (node (lf 129205167038635) (lf 14832804051) (lf 3162443) (lf 129205167038635))) (node (node (lf 43433863667727) (lf 279253416822489110) (lf 6376087583) (lf 1425454)) (node (lf 7969822190145161576584) (lf 34088618950688) (lf 129758144512170) (lf 7969822190145161576584)) (node (lf 123705863954577) (lf 114912858300559) (lf 66528238829624) (lf 123705863954577)) (node (lf 15906218125) (lf 118211661586583) (lf 85771570872336) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 8120639513) (lf 15101206689) (lf 126456320278586)) (node (lf 120409073901723) (lf 5436416071) (lf 7584211023) (lf 120409073901723)) (node (lf 10847144907794660253702) (lf 123709085573325) (lf 1007711) (lf 10847144907794660253702)) (node (lf 3288719401) (lf 119311441764505) (lf 86871619387416) (lf 3288719401))) (node (node (lf 99516339658901) (lf 4501284809600976371738) (lf 495453140528414758) (lf 123159664394326)) (node (lf 88521357615255) (lf 50033081294923) (lf 16175177905) (lf 88521357615255)) (node (lf 12416524455) (lf 63228026216531) (lf 3293461) (lf 12416524455)) (node (lf 1080961228892078224) (lf 67626206978123) (lf 113260167282716) (lf 1080961228892078224)))) (node (node (node (lf 2885804043) (lf 12685058227) (lf 123709890928797) (lf 136350046027806)) (node (lf 101715094462613) (lf 516155) (lf 132506789404841) (lf 131956831289446)) (node (lf 2214830097) (lf 15906513101) (lf 1675405039931916340) (lf 2214830097)) (node (lf 128655344107691) (lf 16443449557) (lf 3309929) (lf 128655344107691))) (node (node (lf 113811198828687) (lf 101167352135830) (lf 1843297) (lf 119858981978166)) (node (lf 50029859676187) (lf 1745101) (lf 1941613) (lf 50029859676187)) (node (lf 1008894837821505680) (lf 114363102478478) (lf 16712114361) (lf 1008894837821505680)) (node (lf 4058562945784431853582) (lf 118211594469526) (lf 102264245534736) (lf 4058562945784431853582))) (node (node (lf 1269909) (lf 136901614297257) (lf 194620672491619) (lf 136351925076026)) (node (lf 3394471143134332141580) (lf 7047028745) (lf 7449960495) (lf 3394471143134332141580)) (node (lf 127005875314855) (lf 132505178595529) (lf 778303) (lf 127005875314855)) (node (lf 3288670225) (lf 136903762043081) (lf 117657945423896) (lf 3288670225))) (node (node (lf 30238650343447) (lf 102816351084699) (lf 128108608413863) (lf 136353804124246)) (node (lf 720663361889681550) (lf 129206509478091) (lf 1990771) (lf 720663361889681550)) (node (lf 11879653513) (lf 133605361361107) (lf 3309861) (lf 11879653513)) (node (lf 1378164162030895155) (lf 4501428942383386017818) (lf 128653330300956) (lf 1378164162030895155)))) (node (node (node (lf 112710479126669) (lf 16443187381) (lf 995415378645057692) (lf 117659421818926)) (node (lf 119307280490633) (lf 4228341815) (lf 1117024664621220008) (lf 131957099724906)) (node (lf 53328528744465) (lf 1695823) (lf 136355885498548) (lf 53328528744465)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 3244399) (lf 11879686315))) (node (node (lf 1187857) (lf 3825655861) (lf 436900846807679008) (lf 131953610063926)) (node (lf 10671595675) (lf 56630687948871) (lf 132507057873069) (lf 10671595675)) (node (lf 1417385) (lf 53331750412365) (lf 1121530463204868280) (lf 1417385)) (node (lf 96218744414351) (lf 66526963769431) (lf 123154966773776) (lf 96218744414351))) (node (node (lf 1466519) (lf 1116994424628740264) (lf 16242229475) (lf 123159127523406)) (node (lf 121508719730837) (lf 13490512009) (lf 110620845065368920025317422) (lf 121508719730837)) (node (lf 126456052383911) (lf 132505178595473) (lf 1974497) (lf 126456052383911)) (node (lf 97318524526737) (lf 136903762026649) (lf 128653061865496) (lf 97318524526737))) (node (node (lf 10671562903) (lf 103366643761306) (lf 1044962122311188646) (lf 128657491050586)) (node (lf 87421510402190) (lf 128656686547147) (lf 549502933931933778) (lf 87421510402190)) (node (lf 15637749897) (lf 14698602707) (lf 3211569) (lf 15637749897)) (node (lf 12550840499) (lf 120960977617050) (lf 1277980) (lf 12550840499))))) (node (node (node (node (lf 2617319431) (lf 16308953267) (lf 53332555817037) (lf 117658348077086)) (node (lf 118209782161559) (lf 4094124061) (lf 66527500755017) (lf 126458870415456)) (node (lf 2214846489) (lf 7315529805) (lf 134156727894194) (lf 2214846489)) (node (lf 10994736881380184383498) (lf 5973385237) (lf 3260741) (lf 10994736881380184383498))) (node (node (lf 25840603766799) (lf 279253966913945638) (lf 6510338079) (lf 131953073193006)) (node (lf 7969714099905612644488) (lf 34088887451696) (lf 130307900137643) (lf 1966192)) (node (lf 123705863954589) (lf 4058707078566841466894) (lf 66527500640313) (lf 123705863954589)) (node (lf 15906250925) (lf 423386199232135190) (lf 3187075) (lf 15906250925))) (node (node (lf 114910844690577) (lf 66524279136281) (lf 15101272273) (lf 117660227125306)) (node (lf 120409073885339) (lf 117661570236615) (lf 131957301805228) (lf 120409073885339)) (node (lf 30239724216359) (lf 53331750395921) (lf 8255266875) (lf 30239724216359)) (node (lf 96218677297294) (lf 66526963769369) (lf 136349106503696) (lf 96218677297294))) (node (node (lf 945853788618670228) (lf 33539064487979) (lf 61029942616103) (lf 136353267253326)) (node (lf 8117414157133615939724) (lf 14564270217) (lf 508967238280806448) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 132506252353681) (lf 3350935) (lf 7046832169)) (node (lf 132503030833297) (lf 8265118743802991411352) (lf 86871887822876) (lf 132503030833297)))) (node (node (node (lf 110511187435657) (lf 3825639445) (lf 123709890977949) (lf 128653464518686)) (node (lf 118209782210711) (lf 103916332548252) (lf 13282196226605859799080) (lf 136354475212896)) (node (lf 6509830175) (lf 15906480331) (lf 66528306159701) (lf 6509830175)) (node (lf 129205167055019) (lf 16443416787) (lf 3318163) (lf 129205167055019))) (node (node (lf 96217938927759) (lf 101717107957927) (lf 6376054863) (lf 102266795671606)) (node (lf 7969822190145161560200) (lf 178126521466952) (lf 1062978719843958954) (lf 7969822190145161560200)) (node (lf 88521223381137) (lf 114912858267791) (lf 66527433523256) (lf 88521223381137)) (node (lf 1433647) (lf 118761685926086) (lf 86871082516496) (lf 1433647))) (node (node (lf 7674638256168252850312) (lf 101717107974297) (lf 1013430876934635680) (lf 128655343566906)) (node (lf 14698373275) (lf 5973352521) (lf 7584210991) (lf 14698373275)) (node (lf 10847144912192706764806) (lf 132505178595533) (lf 1007679) (lf 10847144912192706764806)) (node (lf 3288719377) (lf 123709622509769) (lf 100065759117336) (lf 3288719377))) (node (node (lf 117108525703317) (lf 103916399648939) (lf 495453140528185382) (lf 126458199326806)) (node (lf 88521357615247) (lf 58829979639883) (lf 16175145169) (lf 88521357615247)) (node (lf 11342766217) (lf 120410953392339) (lf 3178789) (lf 11342766217)) (node (lf 1466419) (lf 4501428942933745877066) (lf 119857237147676) (lf 1466419)))) (node (node (node (lf 5033287691) (lf 16443154611) (lf 123709890863261) (lf 1294366)) (node (lf 101715094462601) (lf 516151) (lf 136904835915977) (lf 133056342933606)) (node (lf 53328528777233) (lf 15906611405) (lf 136905641320661) (lf 53328528777233)) (node (lf 4094009387) (lf 14564368533) (lf 3342697) (lf 4094009387))) (node (node (lf 95668115996815) (lf 101167352037526) (lf 53332555800657) (lf 123157516910646)) (node (lf 50031738724379) (lf 14228750536) (lf 1639370194860736556) (lf 50031738724379)) (node (lf 1008894837687255184) (lf 114363102445710) (lf 16712016089) (lf 1008894837687255184)) (node (lf 4058562945784431820814) (lf 1777753) (lf 113259361976336) (lf 4058562945784431820814))) (node (node (lf 1466517) (lf 136901614297241) (lf 194621209395299) (lf 1523770)) (node (lf 121506572230797) (lf 14027399367) (lf 7449927759) (lf 121506572230797)) (node (lf 127005875364007) (lf 114912858284177) (lf 67077592039486) (lf 127005875364007)) (node (lf 7583703081) (lf 119311441666201) (lf 119856968712216) (lf 7583703081))) (node (node (lf 47830836387863) (lf 846779546229620890) (lf 127008828350631) (lf 1753174)) (node (lf 87971601793174) (lf 129207314784459) (lf 67627817787475) (lf 87971601793174)) (node (lf 15637815465) (lf 14698586323) (lf 3326245) (lf 15637815465)) (node (lf 102816619602099) (lf 121510733439179) (lf 131951865233436) (lf 102816619602099)))) (node (node (node (lf 94568470151309) (lf 12685058197) (lf 1008927826794610844) (lf 119858445107246)) (node (lf 119309428007061) (lf 4228309039) (lf 1925227) (lf 136355146301546)) (node (lf 6509830169) (lf 61028331806791) (lf 134706416484532) (lf 6509830169)) (node (lf 12684992683) (lf 1761367) (lf 3285391) (lf 12684992683))) (node (node (lf 97316511015053) (lf 3825655849) (lf 15101305049) (lf 133053121708086)) (node (lf 102815008792731) (lf 118211393167559) (lf 130307900154029) (lf 102815008792731)) (node (lf 1482921) (lf 53331750412361) (lf 8255332459) (lf 1482921)) (node (lf 792729753094504590) (lf 53332287348761) (lf 126453501706256) (lf 792729753094504590))) (node (node (lf 1728663) (lf 1116994424628740248) (lf 16242262243) (lf 126457662455886)) (node (lf 121508719730829) (lf 14564335817) (lf 1974385) (lf 121508719730829)) (node (lf 1384489) (lf 123709085556881) (lf 16644964576) (lf 1384489)) (node (lf 132503030849709) (lf 123709622395033) (lf 131951596797976) (lf 132503030849709))) (node (node (lf 12282175639) (lf 102816283967642) (lf 127558852591782) (lf 131956025983066)) (node (lf 1318945) (lf 128657491853515) (lf 549502933931933746) (lf 1318945)) (node (lf 8560118009301034123400) (lf 16309215443) (lf 3162419) (lf 8560118009301034123400)) (node (lf 133603213615283) (lf 120960977551514) (lf 95668115193886) (lf 133603213615283))))) (node (node (node (node (lf 1543626759) (lf 16308986035) (lf 53332555816989) (lf 119857371365406)) (node (lf 12282224791) (lf 103916399665309) (lf 66527500754985) (lf 128657893703776)) (node (lf 53328528793625) (lf 5436448781) (lf 134156727763122) (lf 53328528793625)) (node (lf 102816082665643) (lf 7852433429) (lf 3293509) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 279253966913945622) (lf 6376087639) (lf 133052584837166)) (node (lf 7969822190145161576596) (lf 34088887451680) (lf 129207851638955) (lf 1982578)) (node (lf 88521357598865) (lf 4058707078016750108686) (lf 66528238960728) (lf 88521357598865)) (node (lf 12684992653) (lf 119311441748167) (lf 3219847) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 8120639541) (lf 123709622460577) (lf 119859250413626)) (node (lf 12550660251) (lf 126457663258823) (lf 7584211051) (lf 12550660251)) (node (lf 56628540153895) (lf 53331750363153) (lf 8255135803) (lf 56628540153895)) (node (lf 1450033) (lf 123709622509781) (lf 1179664) (lf 1450033))) (node (node (lf 1243039680132513813) (lf 67624059232307) (lf 61029808136231) (lf 1687630)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 508967238012370992) (lf 8117414157133615890572)) (node (lf 7046897705) (lf 8265082710607389065360) (lf 3178773) (lf 7046897705)) (node (lf 132503030800529) (lf 9150593986187708924056) (lf 100066027552796) (lf 132503030800529)))) (node (node (node (lf 109962438246537) (lf 7852236853) (lf 121510733455517) (lf 131951999451166)) (node (lf 3246879176145877778452) (lf 103916332482716) (lf 136905372803303) (lf 1835104)) (node (lf 2214830105) (lf 13758980237) (lf 66528306159669) (lf 2214830105)) (node (lf 102266259734699) (lf 14295916693) (lf 3162467) (lf 102266259734699))) (node (node (lf 113810124972175) (lf 101717107859607) (lf 6376054815) (lf 113261912113206)) (node (lf 1269787) (lf 1679561) (lf 129758144315562) (lf 1269787)) (node (lf 123705863938201) (lf 113813078204559) (lf 16712114409) (lf 123705863938201)) (node (lf 61026184060967) (lf 118761685926038) (lf 95667175669776) (lf 61026184060967))) (node (node (lf 7674638256168252833928) (lf 136901614297269) (lf 1859683) (lf 131953878499386)) (node (lf 981886983952629915) (lf 7047094345) (lf 7449960551) (lf 981886983952629915)) (node (lf 100617059377319) (lf 114912858316945) (lf 909407) (lf 100617059377319)) (node (lf 7583703087) (lf 136904298930391) (lf 102264782405656) (lf 7583703087))) (node (node (lf 954862087519273109) (lf 103916399648923) (lf 495452590436827174) (lf 128657222615126)) (node (lf 88521357582479) (lf 12175328519691929477130) (lf 16175145137) (lf 88521357582479)) (node (lf 15637749927) (lf 133605092925651) (lf 3195173) (lf 15637749927)) (node (lf 63225610018867) (lf 4501428942933745877018) (lf 123155772080156) (lf 63225610018867)))) (node (node (node (lf 5033517067) (lf 12685090997) (lf 1008927827197329564) (lf 100067235512366)) (node (lf 119307280507017) (lf 516143) (lf 136904835915945) (lf 136354877866086)) (node (lf 6509830173) (lf 15906480269) (lf 136905641320629) (lf 6509830173)) (node (lf 7315234859) (lf 16443482325) (lf 3244397) (lf 7315234859))) (node (node (lf 113260302041231) (lf 100617260679318) (lf 436900847076180000) (lf 126456051843126)) (node (lf 50029859659787) (lf 1630279) (lf 1639371844329504812) (lf 50029859659787)) (node (lf 434217) (lf 113813011087502) (lf 16712016057) (lf 434217)) (node (lf 4058562945234340462606) (lf 53332287348821) (lf 117657408552976) (lf 4058562945234340462606))) (node (node (lf 1728661) (lf 136901614280857) (lf 133606435250403) (lf 117661569302606)) (node (lf 103914654638229) (lf 14564270279) (lf 7449927727) (lf 103914654638229)) (node (lf 100067236446375) (lf 132506252353743) (lf 2040049) (lf 100067236446375)) (node (lf 7583703057) (lf 136903762043033) (lf 123155503644696) (lf 7583703057))) (node (node (lf 47832447000599) (lf 103366643826858) (lf 127558852821190) (lf 123159932829786)) (node (lf 87971601793166) (lf 129207314800843) (lf 67627817787443) (lf 87971601793166)) (node (lf 12416524425) (lf 16309199059) (lf 3162407) (lf 12416524425)) (node (lf 12282405043) (lf 121510733373595) (lf 133051376877596) (lf 12282405043)))) (node (node (node (lf 112161729937549) (lf 16443220149) (lf 6510338139) (lf 123156980039726)) (node (lf 119309428072601) (lf 4228309023) (lf 4501501009324950700106) (lf 1917034)) (node (lf 6509830161) (lf 61028197556295) (lf 136355885252788) (lf 6509830161)) (node (lf 15906218155) (lf 423386749323591750) (lf 3309941) (lf 15906218155))) (node (node (lf 97316511015049) (lf 3825655833) (lf 123709890961569) (lf 136351656640566)) (node (lf 120407194837147) (lf 127007486189767) (lf 132507057627309) (lf 120407194837147)) (node (lf 1482925) (lf 62128917192783) (lf 8255332443) (lf 1482925)) (node (lf 96768768688294) (lf 66526426882121) (lf 128652524994576) (lf 96768768688294))) (node (node (lf 1466523) (lf 1116994424628641944) (lf 1892455) (lf 128656685744206)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 62129856716849) (lf 6936696433977169445004)) (node (lf 3288670247) (lf 132505178579089) (lf 3162371) (lf 3288670247)) (node (lf 97318524493969) (lf 136904298930329) (lf 133051108442136) (lf 97318524493969))) (node (node (lf 14429659287) (lf 1548349) (lf 127008761233574) (lf 133055537627226)) (node (lf 2214846493) (lf 128657491869899) (lf 549502383035138098) (lf 2214846493)) (node (lf 1400875) (lf 16309248211) (lf 3350935) (lf 1400875)) (node (lf 16308936883) (lf 120410617757850) (lf 100066161770526) (lf 16308936883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ba355c3790759 0xc822d7c1d7039e 0x1ab619f84cb0846 0x1abe26484cb0cb9) (w 0x133431080310b79 0xb7415a46b18992 0xcdc16a83328d67 0x1a4c26686208d6b)) (q (w 0x132426b86248c43 0x73415546218c42 0x1ae60a4846e8d6f 0x177235dc3c50bb1) (w 0x1af63518689078a 0xcca35fc05904f1 0x1b0e01886c1869e 0x1aee34b86bb0d09))) (q (q (w 0x11da362c1d70555 0xf5415a46c788ae 0xa5c14a86168d93 0x1b3612582aa8d97) (w 0x434367c4250875 0x1b4e2a385548da3 0x1b5614a82410449 0x126a36bc2f707f1)) (q (w 0xc2435946d982de 0x8ca36ec3350db7 0x71236fc07d040a 0x80c11946e1831a) (w 0x1b960e782aa8dc7 0x3da373c2850be9 0x14aa374c0f900b2 0x31c13c46eb8776)))) (q (q (q (w 0x8e429546ed840e 0x150c2a286468ddf 0x131c26786928de3 0x107c21086688de7) (w 0x1bde06483fa8deb 0x1bd433584270ced 0x1b7636e83368deb 0x54c23e81790461)) (q (w 0x107c21286068df3 0x19dc21586088df7 0x4242dd46fd8df6 0xa4c30c46ff821a) (w 0xeec21d4701852e 0x1c1629284e68e07 0x1c1e33482c30cf1 0x15f2384c12b01f1))) (q (q (w 0x11cc24c457d8b4a 0x86c28f470b85b2 0x1c3e0e781b08e1b 0xad2388c4830a59) (w 0x1c4e16a82c7069a 0xaa238ac15508f1 0x20c07a47178532 0x1c6e01980f68e33)) (q (w 0x1c7630b80330c5d 0x1bd238fc2930551 0x109c33a47198e32 0x15942c447218d06) (w 0xad2391c575055a 0xb0c198472586a2 0x1c9620587248e4f 0x1962364c3cb0d91))))) (q (q (q (q (w 0x19a2394c61d0066 0x19aa395c429085a 0x187a396c423085a 0x186a397c65b0066) (w 0x1cbc21086570066 0x1cbe1a582b48c37 0x1cc630a842f0ce9 0x1cce301842f0cad)) (q (w 0x1ccc218842d0c09 0x1a3c20f86828e67 0x1cde0aa82368e6b 0x18d431883bb0c7d) (w 0x18d4120868c8e73 0x1cf601981c08e77 0x180a2c0c5810559 0x15d239fc60f0996))) (q (q (w 0x16242b2c1390aca 0x9da106c2ad041a 0x61c2bac27b00be 0x1d0e03d80f48e83) (w 0x10843044745818e 0x32c07d4747885e 0x1d2e1bd83ae8e93 0x1d3614b82950e39)) (q (w 0x18d23a7c18d095d 0xcc07d4751852a 0x1d5604480f48ea7 0x3d23abc4570955) (w 0x115c28447598192 0x1a6424786a48eb7 0x1d7e1b583ee8ebb 0x1d860a8849308f9)))) (q (q (q (w 0x1bc432685470cf5 0x183c263860c8de3 0x1d960aa81c48ec7 0x1d9e30584d50c05) (w 0x1da630184d10c19 0x17f23b5c2850bf5 0xaaa2fec299052e 0x1094302476d8532)) (q (w 0x6d23a3c7470cd6 0x12f4256476f8542 0x13c2256c2f30312 0xeba25fc34d097e) (w 0x1a6a3b8c3cb06e2 0x8ca3b9c4cf0992 0x1dde03e87758402 0x1de634d84d30c49))) (q (q (w 0x1de426684c70c45 0x187c26986868c47 0x6740d484ae8ef3 0x1df603b82288ef7) (w 0x97612f813d04b9 0xffa12fc5530d6d 0x9a23bfc2e906d2 0x48407a478183e2)) (q (w 0x96a3c2c0830f07 0x16e23c3c13b027e 0x1964394802f04be 0x14aa12fc423083e) (w 0x2ec07a4729878a 0x1e2e19c83348f13 0x1e36108821704f1 0x1e3e32d84290ced)))))) (q (q (q (q (q (w 0x190c300802f0b65 0xb96172800e8f23 0x6ca3c9c2410d39 0x1e562a9854f039a) (w 0x157e2b0855f0005 0x1ca22b0c2d50591 0x15841994729848a 0x66c0c94561866e)) (q (w 0x1e661c5841c8f2f 0xa9a3cdc1c70551 0x1e7e13c879d84fe 0x1e8611f82410bc1) (w 0x19623d1c4510941 0x1e3e3c7841f0846 0xad23d2c2450a55 0x7c413547a786a6))) (q (q (w 0x195a3d4c5530a96 0xaaa3d5c65b0842 0x6340e047ad8482 0x1ec60f882248f5f) (w 0x1ece241834909cd 0xffa291c52309f5 0x1cb43d547b58192 0x3341bd83fe8f57)) (q (w 0x1ee602e80f48f6f 0x89a3ddc1490369 0x1efe12287bd80e6 0x7023e0c0cd07f5) (w 0x7023e1c19d0342 0x107c32447c582d2 0x32406387c78c8e 0x1a1420f86788f93)))) (q (q (q (w 0x1a1c20f867a8f97 0x1f3e285852a8f9b 0x1a022c5c5a50b15 0x102439247d18192) (w 0x1f4e17b83fe8e4b 0x1b123eac4810a59 0xb640be46c58aa6 0x7342e047d785b6)) (q (w 0x6b40e786258c4a 0x16be2d786248fb3 0xff2312c50b0a51 0x1f761fc87db80c2) (w 0xff41ff84430f71 0xe5403747df8192 0xad23f0c0650432 0xecc1d782bd078e))) (q (q (w 0xebc16b82c68fc7 0xaf41d842c78766 0x1841d947e5879a 0x1fa610d82608fcf) (w 0xeba3f5c37907fd 0x112407a443f887e 0x5640b582328fdb 0x1fc616183368fdf)) (q (w 0xfe23f9c40b0569 0xe4415a47f58816 0x1fe601983328fef 0xeba3fdc2bd0661) (w 0x1ffe1fd87fd80b2 0x3ea21fc43f07f5 0x200e04488018192 0xad2402c13f03d5))))) (q (q (q (q (w 0xeba403c3c7079a 0x4ec130480980c2 0x203618583fa9017 0x1fca407c38b0569) (w 0x18407a47f38812 0x204e22180f69023 0x11e240ac3290759 0xd44397481782ae)) (q (w 0x206601983368e5f 0x8da40dc16b02b1 0x3d402f881d8fde 0x147a410c087103f) (w 0x113c2824823843e 0x209e1018236904b 0x1cac32c84270cad 0x20a6101827c8e57))) (q (q (w 0x16d2391c7230271 0x1982415c5b7085a 0xaaa338c671085a 0xb5c162482d8aa6) (w 0x105c1598418905f 0x10661bc83ae882f 0xdcc1fd83970a05 0x20ce142871e9063)) (q (w 0xcc241ac1290e89 0xef421b483785ee 0x152c1d048398a96 0x20ee20084368a97) (w 0x1422406c80d07fd 0x11d422d483d8406 0x7de0fb8232907f 0x210616f82d508f9)))) (q (q (q (w 0x9e2421c2fb07f1 0x129c13e48458196 0xc8a423c0cb07fe 0x42424c4cb067e) (w 0x21360bb884b85b6 0xad2427c0b907e1 0x12821ecc3dd07b2 0xd0421d43dd85da)) (q (w 0x1d41de83a290a3 0x46008804e90a7 0x71242ac2c30765 0x13642aa47c58f8a) (w 0x216609380f890af 0x141242dc2f10d81 0x2f407b485d8406 0x3da42fc02f0246))) (q (q (w 0x1dc1d14861817e 0x219603c83a290c7 0x11e2433c407086d 0x10ea434c1530926) (w 0x5a40ac433d867a 0x16262c482ac90d7 0x11a2436c08b075d 0x16c1d7486f8906)) (q (w 0x21ce227846890e3 0x15523dec29f0f79 0x17c28348758e02 0xce41984877872e) (w 0x21ee08b843690f3 0x3d23d2c3c10f49 0xb24198487d8252 0x22060ac823090ff))))))) (q (q (q (q (q (q (w 0x167a441c2bb073d 0xab428885870b1a 0x221e02e8232910b 0x1b6623b86d908fd) (w 0x1fd2444c2f310fd 0x161c15647f585ea 0x142410a851e8b0f 0xaec35642158a06)) (q (w 0x213e2a3884e9117 0x3d21cdc06d0735 0xbe4254488d80b6 0x205e24d8816911f) (w 0x156410a48918276 0x225616183ac9127 0xaaa44bc24b054d 0x1ac43574899847e))) (q (q (w 0x226e1cb88228d63 0x1dc230dc61b0e8d 0x1c6437e474780fe 0xa6e14d822a8dfb) (w 0x1efa12fc25f0df5 0xa7c11346fb853e 0x1dc621083a28e33 0x214a3dfc43110a1)) (q (w 0x107c1f74853884a 0x218e1de8862913b 0x4e2001c5630005 0x15bc09c45638ada) (w 0x15be2b881388adb 0xab209cc5730271 0x161415645718b06 0x136e2cd84da855b)))) (q (q (q (w 0x15da2b9c5a50b1d 0x16942bc45778b4a 0x15b62d3856c8af3 0x15ba2b8c5a70ae1) (w 0x1674156456f8b46 0x15ae2c6856a855b 0xa2c1c58d0b0d 0x5bc38540038afe)) (q (w 0x1616396861a8aff 0x213a2c3c4231091 0x42c3df458d8856 0x166e21788648b1f) (w 0x1c8a2cec5430aa9 0x2072242c485090e 0x6740c8448780ba 0x1842d1c27d04f2))) (q (q (w 0x169e03185048b4b 0x186e282838d0a11 0x1672385c0790e31 0x13442aa459d89a2) (w 0x1cb617e83308e47 0x8ca3dfc1ed1049 0x21261028825810e 0xeca427c30907f1)) (q (w 0x2d41f7486586fa 0x228604380f4913f 0x12c4451c19f0989 0x1552453c4a9114b) (w 0x92c38848a98a7e 0x164e2c185929157 0x15b4244c5910911 0x220e1b588828b23))))) (q (q (q (q (w 0xaaa456c37507f5 0x3c05448af8472 0x22ce12586c49163 0x229a45ac1190555) (w 0x18c24348a785ee 0xfb629f83ec890f 0x396073805301c9 0xeba45bc1250bf9)) (q (w 0x113c27f48b98106 0x16662b285989177 0x22f61d8805d0759 0x22fe160849108ed) (w 0x20c1d848c188ae 0x231612682329187 0x12a2463c4570429 0x1c00148c988ae))) (q (q (w 0xe1928321002a 0xfea003c0c307f5 0xbd425448cb8f72 0x5417748cd8972) (w 0x1ffa00ac3250642 0x15942ca42ef86f2 0x5f6005817c8b2b 0x233e23f82d908f1)) (q (w 0xa9a468c33f0875 0xdec3e048d38472 0x235e27b822691ab 0x19246cc20704f9) (w 0x1f6c3fa48db80d2 0x8ca46ec40b05ea 0x18c2d248df80be 0x12a40c584c48b4b)))) (q (q (q (w 0x80c11848e18962 0x2ac02880ac91c7 0x104420782b491cb 0x12c418a88a291cf) (w 0xcfc21c48a38952 0x542c5858091d3 0x162e1c486da802b 0xad236dc4b90951)) (q (w 0x11da475c3d30792 0xf6c15a48ed892a 0xc4435943db87c2 0x8402443e18722) (w 0x23be10082368d67 0xfca478c21f0a39 0x234c11948f385d2 0x23d61bf850891a7))) (q (q (w 0xc4415a48f7840a 0x23ee101827891f3 0x141a47ec0590465 0x140a47fc51703fa) (w 0x80c44045a78b4e 0xbc09180f69103 0x240e45187dc9203 0xe7a482c2c308ed)) (q (w 0xb5c43f490786d6 0xe2436b49098662 0x243617887dc9217 0x15ea487c19f031d) (w 0x1b5a0ecc1d90ada 0x22f21c6c397071a 0xbdc481456d8586 0x244610f82788af7)))))) (q (q (q (q (q (w 0x22f2489c8e707f9 0xe4448548bd857a 0x245615f83309217 0x245e27e81ed0465) (w 0xad236dc2f30db5 0x1f6c36b49198e8e 0x22c42a47db85ee 0x247618587f69237)) (q (w 0x21b248fc2550dbd 0x1454281486d86fa 0xdfc06683fe9243 0x1b0617986c09247) (w 0xcc2492c3a70661 0xd343d3492785e6 0x1fee1a987fa8f4f 0x2222494c37d075d))) (q (q (w 0xbf43934889855e 0xabc15983e29257 0x203e185880e925b 0xfea3c5c2b70f15) (w 0x24c6061892f86fe 0x2152499c05d1129 0x1b6249ac06100b2 0x23b249bc47705c6)) (q (w 0xc4c15a48ed857e 0x24e61b583a08627 0x3ca461c6c91185 0x81c13c493b8176) (w 0xeb249fc0c1127b 0xdac1f64941857a 0x250e04080f887db 0x3e24a2c44f08d5)))) (q (q (q (w 0x5d424d4947805e 0x4fc262494985c6 0xe14106494b8a3e 0x3440b18199060e) (w 0x2ec3a140d181a6 0x6ca0ccc12101a7 0xf441d8420d82fe 0xe1614b8554860f)) (q (w 0xffa4a6c18d11b1 0x253e1bd83b3065e 0x10e24a8c24b0c7d 0x63413e4953880e) (w 0x255e22b84b092ab 0x25661de84210875 0xaa24adc4c309e1 0x72c2b1495d839e))) (q (q (w 0x104c15a41cb8392 0x101c43d495f882a 0x1b0e17986c290f7 0x258613d821304f9) (w 0x16c24b1c55b0c75 0xe2428149658682 0x78c0e049678726 0x25ae0c6827a92d3)) (q (w 0x3ea4b6c45712cd 0x7124b7c0c900f6 0x20fa4b8c7c502b6 0x1e5c0e2497389e6) (w 0x78c0e147978386 0x25de0a8847892eb 0xbf24bcc0330669 0xc3417c497b8612))))) (q (q (q (q (w 0x25fe258897d8956 0x15524c0c0c101c5 0x5cc42549838532 0x56a4c2c0470096) (w 0x115c452498782de 0x81c47a48a59192 0x7f428b85049313 0x26360a881be9317)) (q (w 0x185c38e802d12c9 0x38c0d3801e8e3b 0xafc15a401f81c2 0x8242cf851092cb) (w 0xad41c883fa8b3f 0x26460a181b4931f 0x139a1a9c3530661 0xed43ea499383ae))) (q (q (w 0x1854212868e8fab 0x1ff63fe87ea932b 0x259e4b388710c35 0x20ca0c1c1830f29) (w 0x1e5607e81c3038e 0x265e2a9823f054d 0x6844ccc2130521 0x265e14289969337)) (q (w 0x3ec4cec05b04f1 0xff41c588f8933f 0x268616a88f987fe 0x25c40ad813b0325) (w 0x25ec19a49a38f2e 0x11ba4d2c81912f7 0x162c1d849a788a2 0x2243ac458b866a)))) (q (q (q (w 0x1eac3c789951353 0x26b61bd82c69357 0x263a4d7c3790a11 0xecc1d7880d05ae) (w 0x26ce044837b1363 0x1e3c4dac0c91329 0x263e406898e936f 0x108c32b89b31329)) (q (w 0x26dc3c7868f0842 0x26e60aa82349367 0xcc4ddc08701f5 0x1a3c2108674937b) (w 0x26544d980331006 0x22ac0f1867c937f 0x27c3e885d5026a 0x25c40e082330a72))) (q (q (w 0xed449a87cb00be 0x2ec07c8061075e 0x107c4df84210cd2 0x26cc01980fb0d1e) (w 0x4fc35949c1932a 0xf9c13081350566 0x53c29c809f109a 0x1ea433f46b38466)) (q (w 0x268c25385090f53 0x5fc0dc86b30c66 0x2bc07c87951382 0x24d402f80c70c8e) (w 0xaf419480bb0bda 0x3ec03083af0766 0x19a44ca89b30066 0x1a3c210841f137e)))))))) (q (q (q (q (q (q (q (w 0x22ac1ad867c8d67 0x1c1c3fc80f9026a 0xed405d86b31032 0xcc07d8061075e) (w 0x108433489951366 0x26fc347841f0baa 0x191c05787a88e0f 0x14c428f47a9818e)) (q (w 0x4f43d485070726 0x2064161863302b6 0x1f423d4c06100be 0x8cc29c809f0e0e) (w 0x1e544e0817f0f52 0x17c03085ed075e 0x31c32380f90176 0x1acc334803301f6))) (q (q (w 0x107c4df8421132a 0x19a404489b30d1e 0x1a3c210841f137e 0x24d407a46b3932a) (w 0x1bd43c789950112 0x11fc0b781568e0f 0x184079479588ee 0x175401780831172)) (q (w 0x1ea608f811d0b72 0x20c37e83d71011 0x8fc12085d50d02 0x3e237ec6f5132a) (w 0x251a12fc25f0112 0x47c3d485b90752 0x4742ea47a984be 0x3d212fc08304be)))) (q (q (q (w 0x1bf43d4825f0fce 0x19dc37a878f132a 0x2654046881e84bf 0x1bf638386f50d66) (w 0x97e37e825f0c65 0x20ca37ec10f132d 0x16ec2f781cd0226 0x3d401787c90176)) (q (w 0x1e3c4ca808901f2 0x97c20f861f0dea 0x464362425f8d66 0x73408c882c8d8b) (w 0x2652383c23f0deb 0x97c4ca80c91142 0x175c11f88b48f53 0x18d42a980f500f6))) (q (q (w 0xbc2dd81cd0f52 0x3dc359861f132a 0x26d412f47a9932a 0x26dc3aa47a98f52) (w 0x1ea64ca87a90f56 0x1eae258890f0951 0x22823e4c0890ba5 0x11fa078c99501e2)) (q (w 0x1adc2db47d18586 0x47411f80890b0a 0xbc3d484210aa6 0x26544d580f10c82) (w 0x3c403d87c881e3 0x3c64ca87a90842 0x3c44ca875904bd 0xcdc4d0833281e3))))) (q (q (q (q (w 0x3c406480f68b0b 0x1e52078c25f132a 0x113c237425f8586 0x2654064873488df) (w 0x1cd62bc85628b6f 0x3ea3acc1cf1131 0x26542db87a98112 0x16ec20f85b88b6f)) (q (w 0x187c20f861c8f93 0x1f9e2a987588c3b 0x215230ec6b30c39 0x162e16187f10b16) (w 0xec2236c14908d9 0x13fa3f8c2e305b2 0x26b23bfc4a10efe 0x16dc078899501de))) (q (q (w 0x6a426248098f1e 0xebc160898e9033 0x207e1bd82c18766 0x2022416c1cf0365) (w 0x3bc076878f103e 0x1e3e07889950b6e 0x253a404c37d08b9 0x1e3c07880ef01da)) (q (w 0x1872419c9950b6e 0x154c3dd484d839a 0x213430e80230a9e 0x16dc3c7802f0f92) (w 0x1eaa455c833132a 0x18c22d83b3065e 0x190440e8201040a 0x3bc35987cb1156)))) (q (q (q (w 0x20cc4ca878f01e2 0x13b42ae48b58b6e 0x1fc429a82b5124e 0x21542b6847d0712) (w 0x265407788b50586 0x1fc62db878f01e2 0xb0c42a880908fd 0x8040c187c69013)) (q (w 0x1f2c4558641103a 0x1f243f887cd1012 0x8c35988330c3a 0x1e3c01780f101de) (w 0xeba0c1c9950b6e 0x1f22359c3710722 0x26542db802f109a 0x153c2a981b50f1e))) (q (q (w 0x18740c181430046 0x3bc3c7894f0b6e 0x3c44ca85b701da 0x32402e80fa81db) (w 0x1084076867481e3 0x16c11840ed8d1e 0x1a122dbc2350307 0x174283461d8292)) (q (w 0x1f1e21386828f1f 0x3e23e4c07b01f1 0x156c07647cb80b2 0x1fc616b82c88f9b) (w 0x12c2366c5530d99 0x264a404c4ab061a 0x213626588338686 0x22ae014802b0b59)))))) (q (q (q (q (q (w 0x18d245ac34309cd 0x73c3b7461d8c3a 0x253e03c83a0921f 0x9ea4c7c4bb0955) (w 0x206640484ab1032 0x1d0a4c9c0cb04f9 0x61c0a047438192 0x141430d870c932b)) (q (w 0x268614c8614932f 0x3ea4d5c15b037d 0x26d603d89b3818e 0x3e24dbc3410871) (w 0x5624dfc8b9013e 0x270607c81598066 0x270e13e819d04f1 0x22824e2c8cf0589))) (q (q (w 0x1d0a4e3c23700be 0x115c23f49c98252 0x273622b84789397 0x6fa4e7c21704ed) (w 0xbea4e8c17102d6 0x274e1ff880d0066 0x190c1a087030c89 0xcc2d986491172)) (q (w 0x3f40938129013e 0x26842a980f501f6 0x1c0414982550ca6 0x1c0e11b820100c6) (w 0x275613e818b0b49 0x93438089c30281 0x270e381822d04a2 0x275e13e81bb1369)))) (q (q (q (w 0x275c4ecc2930ca9 0x2684381822d1386 0x61c3e1827a8e07 0x26de20389b69387) (w 0x268438e855312a5 0x11ea4a9c295052e 0x11740a0863702f2 0x6340c381bb0576)) (q (w 0x18c1bd827d0c62 0xadc17483ff1246 0x154c2a883250646 0x254c319878d0046) (w 0x4843a6871d0bce 0x268407a80fb01fa 0x1c0c31686cb052e 0x18d223dc293052a))) (q (q (w 0x2684381847b10fa 0x11ee4d0807b052a 0x1902381c211139d 0xd24330471d852a) (w 0x101c2fd487d8682 0x273e063864892a7 0x16ca4ebc12901f1 0x194c327864b0f66)) (q (w 0x273c13b82930aa2 0x76c116815513ae 0x7143e181c703ba 0x95423d82930382) (w 0x1ece4d0871d0102 0x17a4323811f136d 0x2ec06485b30c86 0xb41498553018e))))) (q (q (q (q (w 0x120c41949b78066 0x554325855b0c9e 0x190c3298551046e 0x31c02f85b30526) (w 0x273c019802d04aa 0x1ecc38e8081136e 0x15464d0829308f6 0x11ec4d080c70e01)) (q (w 0x2044df45518aa2 0x9342a881408f67 0x21ea2a8c71d04a2 0x154c4eb89cf0776) (w 0x95432286530102 0x191c05d85e90e3a 0xa4c23d89a10192 0x20cc0dd82369067))) (q (q (w 0x1c74040870100be 0x31c2a889a108f6 0x1eca419c47b1342 0x17c03082370376) (w 0x154441980c70e02 0x268423d871d0102 0xb1c0aa803888f7 0x56642a81588aa3)) (q (w 0xed43d9c55310a1 0x2ec3aa4833875e 0x21ee1be82c690a3 0x27644dbc0c70ea9) (w 0x276e0dd827c937f 0xeba4eec201046e 0x203417d47e18fc2 0xa542d842fb87fe)))) (q (q (q (w 0x22407d802d13ba 0x200a4eec9d9018e 0x634065837b13a6 0xebc29c825c9007) (w 0x22423d87e10402 0xa4413c453993b2 0x14e403181870f1a 0x14e64ec80c713b2)) (q (w 0x3bc0dd88ef0e39 0x276429c80bd0f52 0x1d42077c9d9136e 0x23ba29cc74d1066) (w 0xf3c29c474d8aa2 0xec1d7874d04ba 0xcc4df80fd13ba 0x2244ec80c701f6))) (q (q (w 0x18c13e425d88f6 0x276407780c704ba 0x9761b882b481df 0x5ac0ac81230aa1) (w 0x80447787e101f6 0x56604680c7136e 0x275429cc78d0281 0x23bc0b586cb0402)) (q (w 0x1b2c0ac808d018e 0x3be23d89d901de 0x1a0a0acc03901f5 0x121434c455192a6) (w 0x154421b46cb8a1e 0xa601483248e9b 0x9e23a8c2bb0c5d 0x30413c47e1911a))))))) (q (q (q (q (q (q (w 0x22360c6897e9067 0xbea4a9c18d0961 0xac420d497f8f72 0x154434749bf855e) (w 0xffc031827893a7 0xd8415a49d5819a 0x6244c7435d86ba 0x139e26684e693bb)) (q (w 0x27421b3c2b306cd 0x2920c9c13b0326 0x151c44f49df801a 0x27861b584fe913f) (w 0xfea1b1c3630569 0xd3449349e3818a 0xb8c16b86c693cb 0x27a624b847893cf))) (q (q (w 0x205e09d8189102d 0x27ae25c84910569 0xcca4f6c1ad0f29 0xc419949ef85ee) (w 0x4fc14749f186b2 0xb7c24d428d851a 0xeec1e085d6851f 0x17841de868c93e7)) (q (w 0xf142e949f593e6 0x21c4e349f78cd6 0x27d44fb8672938f 0x227e203889e93eb) (w 0x176a176c2ed0d3d 0x3a4fbc687077a 0x5bc0e149f985c2 0xbf435a49fb82ea)))) (q (q (q (w 0x21c3ba49fd855e 0x280615d877093ff 0x280e22c81510281 0x1bfc2d6811f0c11) (w 0x219e08088668dff 0x1552502c06b0159 0xe5c4784a0789a6 0x167e27b859e9413)) (q (w 0x24e2217c42f129d 0x10a4441494f884e 0x109621289829107 0x218a45ac4cb1169) (w 0xa543ac48638842 0x20b614b882c8eb3 0xfca4bfc0c912fd 0xa5c0d94983884e))) (q (q (w 0x226614a88989417 0x1b2a4d3c4cf134d 0xa5c37246cb8a1a 0x283e20f8436941b) (w 0x22f2483c427120d 0x108c4744a1187a6 0x234621188d091d3 0x225a2cec4290b39)) (q (w 0xcc4d24897823a 0xfb621383ec934b 0x108415d83410051 0x10861fb82fc8053) (w 0x109e30d851f0a09 0x21ba509c2f713e1 0x10041fd486f8992 0x285e16286c6942b))))) (q (q (q (q (w 0x261a50cc2f70b09 0xd042e3498788e6 0xaec34c4a1b8cce 0x84c1194a1d8cce) (w 0x288605d88a0943f 0x288e0438205046d 0x26944fec9fd0591 0xccc1748982934b)) (q (w 0x11e4467849a944b 0x1a6424186a8944f 0x21c46f88a09453 0x28b604380f89457) (w 0x122a517c08101e9 0xd0c32d448b8b2a 0xdac4c145958b76 0x1c2601687089307))) (q (q (w 0x28c625588090989 0x237a4e2c9c508fd 0x237e0438753010e 0x8ca519c0c91375) (w 0x6240df40ef81de 0x28de18684c2946b 0x265a18bc3170041 0x120c45a4a398406)) (q (w 0x28ee0fa8140916b 0x140a51ec18d0ae9 0x3141fe4a3f86f2 0x290e10182769483) (w 0x1fda522c9f5086d 0x1fde1d783b305ae 0x291e0aa8059046d 0x9f2524c3c1129d)))) (q (q (q (w 0x6942554a4b80b2 0x80413c4a4d9462 0x29460458232949f 0x2852529c1550461) (w 0xaec3014a1586d2 0x1df6122877c94ab 0x50252bc08d1371 0x217252cc70313a2)) (q (w 0xfd419849119222 0x110407643ad875a 0x135c269869094b7 0x12362c9848c94bb) (w 0x190a2c9c5410f01 0x5fc0df47819106 0xef44a74a5f8286 0x1cc2e94a6180ee))) (q (q (w 0x7c411345d380f2 0x1ec614987b094c7 0x2996214842b0c05 0x174c2e680750c61) (w 0x40c08385ba8ba7 0x18c61bc89b08207 0xb8e16c82e30d55 0x9a24d8c0790451)) (q (w 0x142c3df42698526 0x1efe29486d508d6 0xdfc13e84a71079 0x2172533c0cd1246) (w 0x290a534ca390a66 0x14cc2834a6b8316 0x29be0a4877c94db 0x2932538c105054d)))))) (q (q (q (q (q (w 0x8ca275c4ab09d6 0x1e3a539c2050f1e 0xac32d478f80b6 0x1364015876e94eb) (w 0x29e626b855494ef 0x3a058c0b104d1 0x197a020c2e10082 0x7a253dc4d909a6)) (q (w 0x4143054a7d82e2 0x80c2834a7f8bb2 0x21c603188709503 0x2a0e15d84d50649) (w 0xfc2405c13f1015 0x92429643f18a8e 0x28c40d48574950b 0x1b8a543c18d0956))) (q (q (w 0x4c0c24a8980ba 0x20f45348a888027 0x60e0c189b89513 0x4c0da4a8b82aa) (w 0xf0c19e40138362 0xcf624989768363 0x2a3606081fb04f1 0x16da004c0090295)) (q (w 0x60a0a5c1550a6e 0x1c540aa8a2702f2 0x14de01889ee8307 0x15d2547c37f0f81) (w 0xb407b4a9184fe 0x139e19f84e69527 0x55454ac08711dd 0x26ce0dd89b2952f)))) (q (q (q (w 0x27a254cc37f0a0d 0xa9a4f4c45702a2 0xa4c2aa4a9b8526 0x12e417984ae953b) (w 0x2436205890c8973 0x257a54fc1430da9 0xa4c3694aa1801a 0xe061c085128da7)) (q (w 0x164a289c5770ac5 0x151454e45938526 0x2a960d787b09547 0x13fa503c293140d) (w 0x168422984fd0702 0xe062b185650ae6 0x1b5227ec5d30c09 0x694257460584ce))) (q (q (w 0xd7c1b14aa78336 0xd8e00c804a86bf 0x14a429683830a21 0x12de2cc84b68707) (w 0x144610982170461 0x2922ccc14f0b6d 0x1dcc34842e185c2 0x90415346f38de6)) (q (w 0x2aae0e687ac9553 0x9e413e819d0521 0x10dc1f4854a955b 0x12f625e84ae87d3) (w 0xae615c83b90ee1 0x19822a5c4c70cf9 0x1702557c4d1098e 0x21f643e85b5067e))))) (q (q (q (q (w 0x2ac6341853f0d4d 0x2ace26c84d70cb9 0x70255ac49708f9 0x2ae60c38ab783b6) (w 0x25463d089510b99 0xe742e980770b95 0x77c0a781c29577 0x2c12c80a8957b)) (q (w 0x2a603c894e8017 0x1eea55fca5d0aa9 0x90438547bb89ae 0x101e2038a0e9583) (w 0x1b92561c2b7120d 0x83413b4ac58482 0x2b1e01181b6841b 0x2b2626c84cd0cc1))) (q (q (w 0x2b2e2e282410b61 0x11b230fc2970c3d 0x1e43194acd8576 0x7941b146698cd2) (w 0xd8e086876c83cb 0x1a92567c1af0451 0x5fc5054ad18dca 0x188422b862295a7)) (q (w 0x2b5e1ad81e495ab 0x1a0a56cc01b01c1 0x52453b4adb8a8e 0x45c08f85aa95bb) (w 0x1a0c2a1869e95bf 0x9041dd852c8a87 0x72e2b981ca95c3 0xa24571c2870281)))) (q (q (q (w 0x18bc120866495cb 0x2ba608b85ea95cf 0x69e14581a701c1 0x1a7a0cdc19b0281) (w 0xeec3b84aeb8a7a 0x151434e47718576 0x15143004aed8ca6 0x151432a4aef8c1a)) (q (w 0xf8e1c483e295e3 0x2bce31685450c71 0x2bd6321802b0c01 0x195257bc5410c21) (w 0x151c3034adb95b6 0x15043534af98c02 0x151c3284afb8caa 0x150433f453f8a7e))) (q (q (w 0x172a29fc53f0c8e 0xfa233fc10d023a 0x4042e443e9877a 0x4442f24101820e) (w 0x1a4a080c1010b96 0xf1433241118576 0xf143294afd8ba2 0x178c1e286a895ff)) (q (w 0x2bfe57f85ce9603 0x19d2581ca1b0875 0x2c0a582c5e3077a 0x46c2e54b039602) (w 0x41c2d4410b8216 0x1762085c10b0b5a 0xbdc3d5411b877a 0x2c1e57586a6877b))))))))) (q (q (q (q (q (q (q (q (w 0x2942578caf10d3d 0xe343864b09840a 0x195405c8682871b 0x2c3649b83b09617) (w 0x2c32587c2b307cd 0x24dc4994b0d8586 0x121c1d749338586 0x2c46100881c926f)) (q (w 0x22c3ba4b138116 0x2c5616183b08eeb 0x2c5e32185470cb1 0xebc1d982d707cd) (w 0x23f647e827887cf 0x7da58ccafb0aa9 0x80c41941f780fa 0x240e17a89029067))) (q (q (w 0xe2337c9f70cdd 0x23407a80f9126a 0x2c6e06488a093ef 0xc5a210c30b0841) (w 0x23407741ab8356 0xc5e1438a8c81df 0x9aa546c2231575 0x10b4541426b8526)) (q (w 0x227e20f889e9507 0xa235fc05b0d7d 0x7d4488402989b2 0x6c621181b09223) (w 0x1ada211c20714cd 0x85c50f46b7852e 0x281e2a28a06943f 0x2aaa433c41f10cd)))) (q (q (q (w 0xa743dd4a67852e 0x2aae26a8acc8f77 0xa9214ec29d1589 0xa543d642a5852e) (w 0x215e21888568f5b 0x1e8a20fc41f1271 0x115c2814939899e 0x26c614f89b09577)) (q (w 0x215a531c29314c5 0x233448148578542 0x14f629e89389207 0x5021b3c2b106cd) (w 0x29543054939833e 0x2b162a085b294ab 0x1552566c5410b9d 0x22d432b453f8a7e))) (q (q (w 0xd0e1a18a828caf 0x192245ac1a91461 0x1982322c6450776 0x1abe357869309aa) (w 0x2c7634f84cf0d31 0x2c7e34284d50cb5 0x19d2590c4d50ccd 0x3ba591c68f0776)) (q (w 0x24cc58640ef8402 0x2c361bc83f89267 0x1a62592c4d10cb9 0x13243424b219642) (w 0x2bdc3004b278d12 0x2ca62a0864e95ef 0x194a595c5410ca5 0x1741ff46458c8a))))) (q (q (q (q (w 0x118e231852c965b 0x109a597c08b0e95 0x209a488c4591222 0x22823f7c2030fde) (w 0x206c4774b318246 0x1d1240dc07d0eee 0xb442c4b33824e 0x2cd6031823690b3)) (q (w 0x157259bc83b0dad 0x11ec4ff4b398866 0x3bc21989f51677 0x2cfe569827c967b) (w 0xed41dd83af0ce9 0x2d0e12586b69683 0x6345a2c20104f9 0x10ec26f82aa968f))) (q (q (w 0x4342f24b498aaa 0x4343014b4b822e 0x2d3e086860a969b 0xb9605382e50145) (w 0x11a5a8c0c11695 0x118c4294b53801a 0x1b2445e82b488c7 0x9825aac747117b)) (q (w 0x1940a78219013a 0xdf4584886d046e 0x28ba04ec08b040a 0x21c5884a2f8242) (w 0x1a62584c5550bfa 0x18ac5848b1189ae 0xb459d81349613 0x185404380f501f6)))) (q (q (q (w 0x199a59dc4330532 0x2cc44de85c70f66 0x2cf414c86151676 0x1ece58482990c2a) (w 0x1ecc59dcb1d0aa9 0x24423d9cb09168e 0x2446101827d031a 0x21d2584c2931675)) (q (w 0x21d63d9862b1622 0x1e02588c9d90aa9 0x194414c8615137a 0x1e061dd82930c96) (w 0xfcc21d82e910f1 0xdac15b86150172 0x135433389bd120e 0x1e042aa86550776))) (q (q (w 0x1a643d9867510ea 0x8e448b47818d4e 0x1186293852b08c2 0x92c14186cb0a59) (w 0x2d5427c85e304d2 0x9a617482f307e6 0x143c3658a850ac9 0xa0c0e882a890f3)) (q (w 0x171c1a3858910f2 0xce413483330062 0x185405c843b08c2 0x1a6426a8667137a) (w 0x2c7421b8403080a 0x2c4404589d90caa 0x1ecc43a87810d4e 0x77425d84f083a3)))))) (q (q (q (q (q (w 0x269c126864d0282 0x192c3288aff0e26 0x27740a04269856e 0x2a7458e8b01049a) (w 0x15fc1348b3908b6 0x2cd45288143029e 0x2d041d8837100c6 0x1e0404581d1076a)) (q (w 0x74659c88750f66 0x12ba134c24b08c5 0xda425d818911e6 0x93412880650282) (w 0x178c03e86df00d2 0x2e421b89d304d2 0x2c2433389bd0c2a 0x2a7433a843309aa))) (q (q (w 0x7443d98655040a 0xeec34c88751672 0x21d40e8809d0cea 0x7840a781be813b) (w 0x27604e868283a3 0x8e412586df0ba9 0xfa42f14269854e 0x1c4589881b0cea)) (q (w 0x2ac456d89110fde 0x153413443b1813a 0x2b6c101827904fe 0x27604e83b11562) (w 0x1e3423d816b04c1 0x21c10089ff046e 0x234a134c2990c2a 0x9fc1fd820100ba)))) (q (q (q (w 0x9a441d809d149e 0xa6624383fa84d3 0xec62198b2f1645 0x9a613483b5013a) (w 0x9a43808abf0c55 0x13641de865c87d3 0x18ac22d855509ae 0x27413483e90e02)) (q (w 0xec61da83b087d3 0x12da230c063110d 0x9940c082a70492 0x13fc250849f0a1e) (w 0xff41b482e909f6 0x1144200830307f6 0x2c7434f84370876 0x276434c86a70caa))) (q (q (w 0x17459a418189ba 0x16141ff84b10376 0x155426a866705ee 0x116c0c089d90d32) (w 0x2ce404e826907d2 0x274497809d0762 0x141c1cb870c8303 0x20ea124c2051092)) (q (w 0x9a604e82658762 0x602181cb250d21 0x36c148418184d2 0x9f40ce8065143e) (w 0x1f452240db8402 0x2bec5278b1301b6 0x2740c082990802 0xd4c50e40db8866))))) (q (q (q (q (w 0x19d41dd839f056e 0xe2c20e89131626 0xa6406d836907ea 0x2c1c4668afb0866) (w 0x116c04e8b390302 0x60457d8b07168e 0x27413283fa81b7 0x9963d383308303)) (q (w 0x36c04e837f0301 0x36e060874c813b 0x2c1c59d80c71341 0x2c1c59d4181813a) (w 0x2d020c0c18113b2 0x2682134c05900c2 0xcbc0e043e98192 0x18427584b10766))) (q (q (w 0x2c4c0c6888d00b2 0x118c59180da88c7 0x27422d81810866 0x2c6206dc09d019a) (w 0xa0c365446393b2 0x225c295852d080a 0x50412685e3086e 0x8cc11b8239029e)) (q (w 0x195426b862b13ba 0x2ce423186990d4e 0x17c4ec818108b6 0x1a0c04e80db00b2) (w 0x199a134c09d04d2 0x2c6434c84d5166e 0x9a41d883e900c2 0x36e04e818101b6)))) (q (q (q (w 0xc0c26784d50cbd 0x17c03085088303 0xc0e015866684d3 0xce427843b18c2a) (w 0x2d0428586ee87d3 0x16403085070466 0x27604e80db00be 0x36e08f811d0b51)) (q (w 0x118e07e88a10bf9 0x19fa24fc0fd1141 0x43457c44a19036 0x13ae5a78a79096f) (w 0x18ac250809d093e 0x118e04e8463093e 0x13aa250c0fd1041 0x17f4315809d16a2))) (q (q (w 0x118e04e84630942 0x1852250c0fd1635 0x128625084eb821a 0x13aa231c09d08c6) (w 0x2b7a275c09d093e 0x16405d80f9005a 0x3416444fb81fa 0x17f601889688aff)) (q (w 0x15543b3803115ad 0x53c126810d0282 0x17c02c82370466 0x2d2c5a889a1096e) (w 0x13ac27d867f0dfe 0x118c04e80fd0866 0x27604e84a11672 0x1c404089f5129d))))))) (q (q (q (q (q (q (w 0x128656d8a9c88c7 0x20da275c09d0d51 0x196227dc2f711f2 0x1a4653286070862) (w 0x3b2365c2030df1 0x4142e846ef900e 0x7140b889948e27 0x120c426474d8386)) (q (w 0x1a0c21586148ecf 0x199c21486828857 0x185421886668853 0xea439783308863) (w 0x1f8a3c0c0ed078e 0xfe212ec7e504ba 0xbc412e47b3902a 0x1f7420586ee902b))) (q (q (w 0xdec59782c7102a 0x10ac39880ed0116 0x206e06488ac902b 0x1742186c30d0fb9) (w 0x10b433246cd8d9a 0x26f414c483b8ce6 0x2c6a14cc8150192 0xa6440a88498886)) (q (w 0x1b34332429981da 0x195c33946cd885a 0x20ac0eb86cd0cda 0x2c6c07e81290256) (w 0xa64338881501da 0x195c04689ac8caf 0x3b42ac88150532 0x24da32bc7210533)))) (q (q (q (w 0x19ce04689bd0fda 0x8dc224814f1381 0x18402f83af103a 0x205404680ed0ce6) (w 0x156c14c84290cae 0x22c4d6414f81da 0x16bc45784608533 0x26f437b80fd0256)) (q (w 0x3b42a980c91636 0x195e076855b0e62 0x1cc432b884901d9 0x22cc41546578e42) (w 0x3f4094812b0ba2 0x19c6216867101da 0x19943388b1b0e55 0x3b42ac8675085a))) (q (q (w 0x3b42ad86570e62 0x19ce04588648caf 0x156c36c46cd88ba 0xf3440389270d9a) (w 0x3b4161856d079e 0x10c41e7c657029e 0x3b43f68b2e8d9b 0x1b3432b80c9011a)) (q (w 0x2cba1e7c3cf0852 0x1ccc1e780ed088a 0xdb444a44458d22 0xf3c1a5872f100e) (w 0x1114215814f01da 0x5544e344458e62 0xf1c223835d13ee 0x53c22283cf01da))))) (q (q (q (q (w 0x111e4088444829f 0xebc223844b079d 0x3b4222808d029e 0x213c421414f8cae) (w 0x11160388a62879f 0x1bba223c07314c5 0x24941fc465785e2 0x1ffa32bc4310cae)) (q (w 0x195e398865706f6 0x1bbc3d9836d0e5d 0x3b421886570696 0xbcc40346578e62) (w 0x195e32b842a8d23 0x142227eca8d09f9 0xaf415a46cd90e2 0x1024205843d075a))) (q (q (w 0xeb632b843101da 0xeb407684410cad 0x1f821d6c42b0e62 0x44c2d4440b8196) (w 0x11244d483ac8857 0x1902218c42901da 0x1b660a786578482 0x1a94362c6c50b8d)) (q (w 0x178c07683ad0256 0x1bbe07683ad0252 0x1bba075c0eb07f5 0x1b64076844d0ab6) (w 0x1aa407687f30862 0xeb407583ae8863 0x1b66041885881d7 0x1bbe04188111171)))) (q (q (q (w 0xeb2218c4310851 0x1cac1d6897f0ce2 0x10c433a80ed0ab6 0x19d421686668ce3) (w 0x10c4338883a885b 0x1c861e085d08ce3 0x2374398c81b0569 0x10c439587f30ce2)) (q (w 0x16aa218c3ad01da 0x268a338c10f0232 0x25e41d48753018e 0x1cae1d6814f0066) (w 0xeb4399c0891251 0x1a9436285e28fc3 0x1e843ffc0ed0ab6 0xeb432081290256))) (q (q (w 0x1fb2408c0ed029e 0x3b41d68089126a 0x11641be8892902b 0x10c43f083c7102a) (w 0x1bbc1d6481d81da 0x190412087fe9057 0x108419947ff829e 0x1aa241dc3ad01ee)) (q (w 0x20ac41d802f0ffe 0x10c440883ad089a 0x10ac2e447ff81da 0x14b451486a48857) (w 0x1b72415c0ed0ab6 0xf1c1d680f90752 0x24cc41543a981da 0x19043d0845d0ab6)))))) (q (q (q (q (q (w 0x18a241dc0ed029e 0x20ec2f085c50dea 0x1cac3d083a9005e 0x24cc3ff83b507a2) (w 0x156c218881d08ba 0x3b40a783ad0c82 0x22412e46f59022 0x3b43fc82f304bb)) (q (w 0x2cfc315472b875a 0xbc43880c70b5e 0xbcc19987ab0046 0x3b42ad83ad0a9e) (w 0x3b22a7c56d08b6 0x153c12ec3ad04ba 0x17122a7c7e10e56 0x142c29585e10e0e))) (q (q (w 0x1c1e315805f0a0e 0x1c1c22d89b70f55 0xcc401787ed074e 0x1a441d487f90f02) (w 0x1e8440a8449076a 0x10c437a854f07a2 0x3b40a783ad0c82 0x3ae1bd80ea874f)) (q (w 0x1cc21d4c37f0ded 0x3b41d687f3121a 0xe9c33a87c70862 0x204c02e83fa874f) (w 0xaf42a7872c8863 0xabc0768675079a 0x112621487c7074e 0xf34224844301d5)))) (q (q (q (w 0xaaa075c0ed074e 0x3ac4d443cd8ce2 0x82075c449075a 0x3ac216454f8346) (w 0xafc4bc87948deb 0x1bd41d383ad029e 0x25441e685e28e0f 0x16bc206814f0aa6)) (q (w 0x3241bf83fb0ab6 0xbc224897901da 0xeb41d382bf066a 0x1d0c1d643cd8dea) (w 0xf342a9c8110892 0x11641bf8214879b 0xf3422483a70562 0x16be17b87de879b))) (q (q (w 0x11241d680ed079a 0x20dc22e43cd8dea 0x11241d382bf0e0e 0xf0441583cd0dea) (w 0x18a2075c0eb0cea 0x32c07b80330fce 0x17e437e810f0ca6 0x2544075863f0d46)) (q (w 0x204437a83ad029e 0x1124076840d0f9a 0x32446540eb8bc6 0x204422483ad01d6) (w 0x3ae07685590aa6 0xf4437743a794b6 0x10a41a5825c879b 0x1f1c33a80eb01da))))) (q (q (q (q (w 0x112617e833684bb 0x1b122a9c7cd0d49 0xb5446185e312a2 0xc4420487f306ba) (w 0x3ac1d6814f01da 0xf3a0a7c55304ba 0x974075814f06f6 0x3ac39280ec829f)) (q (w 0x201c1b687b2879f 0x3b41a8834b056a 0x53c12e83cf01d6 0x53e21680ed0ab2) (w 0xf3e122807714c5 0x3b4075881b0e5d 0xe9c12e83ad029e 0x3b422589a8829f))) (q (q (w 0x10a421680eb075a 0xa9613f82a4874f 0x97417b87f30fb9 0x3b41d38351029e) (w 0x19c421540eb81d6 0x53e075855481db 0x97655784cb0d35 0xd4608480ff0b55)) (q (w 0x42c2eb81030c11 0x42e5a6865a8207 0x16d21d3c10d0d0d 0x10e21d6c65b023e) (w 0x434303442981d6 0xe9e1d3860c8857 0x10b630380ff0bd9 0x2a7221cc1050b91)))) (q (q (q (w 0x4742ed444b81d6 0x10de07584368aa7 0x16ea2aac10d11d1 0x36e06d85d70232) (w 0x1282215c42b0ced 0x197a250c0eb04c6 0x8a212ecaaf04ba 0x10e20a3c243028e)) (q (w 0xcfc33e424381fe 0x3ac1f744398cb2 0x180c08485b487df 0x154e2a986868b57) (w 0x2d2c2f780ff0c11 0x1a403f80a48b6b 0x183607586d28b93 0x17b232fc2851535))) (q (q (w 0x43c2f245ed822e 0x17ea121c2430b96 0xa5c4ae467181fe 0x1b163ac85e28d37) (w 0x1b4e2ee823f0c75 0x53a377c1fd1329 0x3ac58146f58a86 0x9ec37782788dfb)) (q (w 0x1c1e04582368ddf 0x1db2395c2070b45 0x3ac1c2472d838e 0x1cbe0a88ab4870b) (w 0x18bc2e8811d0eb1 0x272398c65b0cc2 0x2a44153409d81d6 0x1e0612087be8eb3)))))))) (q (q (q (q (q (q (q (w 0x1ece34981490c75 0x16b23dfc1d70ed9 0x196a3e3c5e50226 0x45c34447cd95d2) (w 0x45c47447df8bea 0xd461a887c68fc3 0x1f1e33284d10d39 0x199c3f3c4d10d3d)) (q (w 0xe7e075839e8fff 0xe8a21dc0eb0875 0x3ac1d243a381d6 0xe8607583a0874b) (w 0xc8a1f9c0eb07e5 0x3ac192432381d6 0xc860758320864b 0xa193c0eb064d))) (q (q (w 0x3ac454400381d6 0x5607580149023 0xfc240ac0eb1545 0x3ac50343f181d6) (w 0x1c8e07587229037 0x14fa3afc0eb0ebd 0x3ac5a4453f81d6 0x3ae07584ea903b)) (q (w 0x13ae2e984fd0bfd 0xe8a27ec0770741 0x145c0a045d380ee 0x70c315482b8b4e) (w 0x210e15d83a49077 0x2a0a424c2e90645 0x2cc1f7484d8046 0xdac1d240b386d6)))) (q (q (q (w 0x21960138a82909f 0x15b2438c2f10e4d 0x1004214487591d6 0x221e13f869a90f3) (w 0x8e4449ca8b0c55 0x225e34d82a7112b 0x6fc4e2818908b9 0x156c35048a183b6)) (q (w 0x22a619c84288d43 0x10ea192c33f0649 0xdec42a48ad8672 0x124c128817c9167) (w 0x121c163417d82a6 0x122e0b3848a9173 0x17da461c4cd029d 0x43430881170f12))) (q (q (w 0x18442ef807b01fa 0x189a2efc10d023a 0x882313c14f099a 0xc4313422180b6) (w 0x2bec4f18ab08c4f 0x10602080a49197 0x198c469c4cb029d 0x18440cc85f691e7)) (q (w 0x170e2e181090226 0x31c06487010a7d 0x132c03d80f510b2 0x1ba229fc0fd0b86) (w 0x14fc33186e9805e 0x194229fc5c301fa 0x16c26482790896 0xafc06e80d50d2a))))) (q (q (q (q (w 0x1a2c4af8335008e 0x189e31380fd0bbe 0x189c331c0690149 0x10f422089a101fa) (w 0x1034558895f001a 0x14fc30880ff0bee 0x23cc2ef868b0b86 0x3fc2fb840d1562)) (q (w 0x1a2c29f86111342 0x177c34586a10bbe 0x38404d804e8883 0x14fe22683d90036) (w 0x228a2e1c24d0281 0x20fc19a45df87ea 0x63401881c50956 0x184626683848bef))) (q (q (w 0xb7616e82d7106d 0xd0a313c3b51159 0x8045254027804e 0x1a2e4bd83368687) (w 0x23ba34ac18d12e1 0x94c11946a182a6 0x20fe0aa847e8e03 0x11e44fd84ef144d)) (q (w 0x12ac25d881891e7 0x23e602d80fa9033 0x213a486c1f10e15 0xfc4327484f80f2) (w 0x2446486863487e3 0x164a489c2e91305 0x2e41f94917850a 0x19441f68646924b)))) (q (q (q (w 0x24a626786868ca3 0x1d62497c1051131 0x9044d84759831a 0x257607f82aa926f) (w 0x1aba382c7050555 0x2ada4b4c25d08ae 0x26840a7497b8312 0x268e20a8ad8932b)) (q (w 0x10ea4d3c401086d 0x138629682ab09c2 0x24ba1a4c3490851 0x131c0a7492f839e) (w 0x2706264814e935b 0x53a0b2c1650b21 0xbc19a459189a6 0xedc1dc858893c7))) (q (q (w 0x27de02d89548b13 0x24724ffc4d5029d 0xb5e199833505ae 0x44c30787090b81) (w 0x1f7e2fa80ff0fbe 0x55402e84591079 0x13248ec18d11c6 0xfc229fc53f1542)) (q (w 0x1004206867d062e 0x1ac4d183d9089a 0x14fc0ef81db0282 0xd644f8803105d2) (w 0x3fc2e085dd0bea 0xfc607e8109020a 0x281405c878d0c9d 0x257c206800d0cfa)))))) (q (q (q (q (q (w 0x1ac4d183d9089a 0x50407f83f10bea 0xfc638d83590c1e 0x19e429fc4c90895) (w 0x1e3c220865107da 0x19d43c6821b15b6 0xafc15e80a5140a 0x10044af840d001a)) (q (w 0x1ac4d183d9089a 0xcd44f882e90282 0x11a15ec3590062 0x1106185800d0042) (w 0x1946053821100c9 0xa3432880950441 0x1d1c1648abb0bee 0x11c018833505fa))) (q (q (w 0xe640a08021012b 0x1fcc40782b5072e 0xc2c16b8441098a 0xaf41ac803113e2) (w 0x7fc353422187e2 0xda41b5806503ff 0x11c04d8097073e 0x216c1878141085a)) (q (w 0xed41e883d90cea 0xfc415e8221089a 0xcd415b89f10e36 0x29a04bc3590062) (w 0x1b0c0c683d90e06 0x1d8c07f85f28137 0x1f7c04d86f5098e 0x33c02c814100a6)))) (q (q (q (w 0xf6422642219342 0xaf61fb82f1051b 0x241c1d186690c0d 0xfc6120865285af) (w 0x18428382d70d4d 0x284109821f03ee 0x19d400d804701ce 0xed421e83d107b2)) (q (w 0xaf40188335056e 0xfde035835913e2 0x35606a8b5312bd 0x8840a083f7089a) (w 0xd6404b87c9057a 0x26a04bc03113e2 0x354067805900a6 0x27c422684210282))) (q (q (w 0x184a04dc3590062 0x7dc320859b0f5a 0x11c33a80a10282 0xf441ef83d9061e) (w 0x27c404d80a1876a 0xd640188335056e 0x2844f8409b812e 0xd640188335056e)) (q (w 0xe6404a40a1812e 0x106c010880f072e 0x25618580310882 0x257c00688af1409) (w 0xc2c0a084c5012a 0x27c404d80a1089a 0x76c0f1809706b2 0x2564d081c703be))))) (q (q (q (q (w 0x113420684410fe5 0x25e1ac82f107b2 0x76c04b87c90129 0x265204ac9f10062) (w 0x8da04bc6230a86 0xbcc04b409b9322 0x1ba404a83d90ab6 0x2865588994812f)) (q (w 0x284067c4cd0d49 0x1d1c1648abb0143 0xbf440782b5072e 0x356315844d0616) (w 0x11c05681a314f9 0x3544df800d00d2 0x156c3748095065e 0x3561ac8097089a))) (q (q (w 0x29453e807d0f0d 0x1a420d41a3815a 0xcd401f81a30732 0x11342ac830b01aa) (w 0x2541ac80970ab6 0x68c02a809a812f 0x29f43c3862b00fa 0x11c472802308f6)) (q (w 0x10343f9854f001a 0x156c22686230ab2 0x25c17b82f107b2 0x11e04a81c706b2) (w 0x121c11b805f07fd 0x29f43c3886b00fa 0x10f43f988e5057e 0xfc3ee855b0ab2)))) (q (q (q (w 0x2541ac83330662 0x188c4c84097808e 0x29f43c38aa7046e 0x68c02880550156) (w 0x156c2ac81c7087a 0x115c050409b8c56 0x7a4260816908f2 0x25243f88319034a)) (q (w 0x26c22683d107b2 0xfc01e89a10c56 0xccc1988023005e 0x2541ac855b0ab2) (w 0x193a01ec097008e 0x182201fc67d0172 0x8c3dd40478e16 0x25e0f0898c812b))) (q (q (w 0x10da04dc3c10ba5 0x1e41d240a18776 0x68e14f861481ab 0x69606685a505f5) (w 0x1ad2096c12d13bd 0xfac191422185ee 0x7040b486e0857b 0x31c54942c9831a)) (q (w 0x263422d888c85fb 0xb240c681df0062 0xc3e11f87bc8617 0x221c2a4854d0419) (w 0x13dc3d2420d839e 0xf7e07e80f88733 0x8ca1fbc48308d9 0x20ea20dc24d03ea))))))) (q (q (q (q (q (q (w 0xffa210c1c7039e 0x50221ec3fd0f32 0x7440df844183ba 0x18840a741f583ea) (w 0x175c082860888db 0x28541d0447b8cfe 0x2ac40a74487886e 0x153e0e786a48983)) (q (w 0x165643e85950d11 0xe122e9cb07029d 0x107c33e45f794f6 0x1ba60c0814e8ca3) (w 0x122a37ac5470ced 0x20aa271c4e3059e 0x174230870d0e02 0x80c42e883d0c36))) (q (q (w 0x14e60b585388e07 0x53a3b1c1551389 0x1c6a0d1c0e90346 0x18623c3c0330f96) (w 0x1e6630a8293018e 0x2723d2c0870c2d 0x187c38086290d42 0x2ab40ce88b70282)) (q (w 0x293c1008a1f04fa 0xa4c30c87a501ea 0xa5430a87990c2e 0x31c3a94617852e) (w 0x1c7404382930caa 0x10da30cc6170c2a 0x31c321461f93a6 0x3ec30c86150526)))) (q (q (q (w 0x276c30b46298c2a 0x8dc30c82930c86 0x190c31480c70402 0x1c7430a82930c32) (w 0x185e30a871d010e 0x185e30b80e91341 0xc2419a4619829e 0xc419a4309866e)) (q (w 0x19d41dd86a8866f 0x18a62ab83b510da 0x8e4285852b0d51 0x16403082331502) (w 0x19fc15347998406 0x26f4471807d0472 0x9fc10181550e6e 0x115c381467f91f6))) (q (q (w 0x674101867f0b46 0x19ca33fc82911f6 0x1e6433f46738586 0x8da314c6290aae) (w 0x80c3c78a730a72 0x19fe47d8829033a 0x19fa314c6290d1d 0x3aa33fca8100c2)) (q (w 0x18a62ab868f0c52 0x199a381c3bb0875 0x18a630b855b0c52 0x1994241894514d1) (w 0x197431486af0cc2 0x1974299867e8cbb 0x115c2d2465d8286 0x80c39b885d1502))))) (q (q (q (q (w 0x25743014799845e 0x1cac06080c70bd6 0x80c39b862b039e 0x1e9631486610c2e) (w 0x62c53581a90ead 0x1e6410d81410f4a 0x8e4117816b0cba 0xd0c0ce86be8cbb)) (q (w 0x1c4e38986028f33 0x73c15480870dbe 0x9fc1a1891d0c56 0x197411986610c2e) (w 0x8cc35f86290406 0x180a32ec2030cba 0x9fc30b808714e2 0x50412885d10d7e))) (q (q (w 0x1afc10b8343033a 0x197441388e30472 0x20a40ce85388c07 0x1d6c23a84488cbb) (w 0x50428087c30fde 0x1974066816b0436 0x14cc38682b3046e 0x112610182330cfe)) (q (w 0xa9c07e80410899 0x157438683930892 0x9fc32e889b00a6 0x86c29982610472) (w 0x8dc119816b0cfe 0x2b1c34540418406 0x18ac3f78ad508ea 0x1d0453580cd02fe)))) (q (q (q (w 0x50402088fb1486 0x5ac0a1867f0436 0x29a410182370466 0x20f2020c2030466) (w 0x2b1c2b0405380ba 0x18ac0c88ad5094e 0x238c48e814302a6 0x5041a1817f0116)) (q (w 0x14c33f821f0f32 0xd2224c0410d7e 0x129c2b0887f06b2 0xa9a01ac19108ae) (w 0x1d34018801f01fa 0x157415882b3006a 0x8bc299889b0a3e 0x87c55684490472))) (q (q (w 0x16404380510f32 0x14c045867f0686 0x180c02086bf04fe 0x7e31482030c2e) (w 0x8cc11b865d11f5 0xac10640358406 0xd0c3cc81908083 0x17441e845902aa)) (q (w 0x2c1c4718233160e 0x21c538861480a3 0x6740a082510bc6 0xd0c35f827f042e) (w 0x14602882390a9a 0x14401a80cd0a85 0x168a028caf1160e 0x18542e380cb05fa)))))) (q (q (q (q (q (w 0x14e07e80ff0226 0x21840c8803312fd 0x1a3c2068a8e85fb 0x9f417e8615021a) (w 0x14c2fd80c50512 0x150c57880fd160e 0xbf6086868e80a7 0x7da224c18b131d)) (q (w 0x2ec59841f7849a 0x5f60f3817c8c07 0x24920f3c3150619 0x4c401e430d8a8e) (w 0xc5614b870e807b 0x6da0d9c2a10365 0xa7c11442a18542 0x18a601989a4853f))) (q (q (w 0x2b4216bc39d05ad 0x148404e465d852e 0xc562668314813b 0x22e233fc1090f7d) (w 0x63440c46df8116 0x2bc402982788e1b 0x1c3c06286708e1f 0x14c2a188450c2a)) (q (w 0x334578405395e2 0x9043cf470f8a86 0x2bc402986a90a9a 0x1d0602886410e1e) (w 0x14bc15a87d708f9 0x29b450181410a2a 0x142447f8507101a 0x2c1c2a1837f0e56)))) (q (q (q (w 0x2bc413e8279033a 0xaa228ac70f0e82 0x14540e3827f0a9a 0x2bc4387827900a6) (w 0x14c22c88f480a7 0x130a029cb070a86 0x2fc3c141a98352 0x145612085fe8987)) (q (w 0x91c387c1c902c9 0x1ad418983328e83 0x1d3605a85ee8627 0x14602882030de1) (w 0x10ea3c1cadb029d 0x223a3ccc39d160a 0x1ca4320479f898a 0x1e9634786a90bc6))) (q (q (w 0x26320d3c1a701c5 0x26aa3dfc97702ea 0xbb434147cb8312 0x1c160eb870485db) (w 0x18b228ac5150c25 0x90435143f187e2 0x75c2d647d78c76 0x1b242e447df8c1e)) (q (w 0x268428a82aa8fdf 0x203e53a86088fe3 0x2066307802b0cc1 0x70a41ec07f00c9) (w 0x1dac32a485b82b6 0x1a640a486408ed7 0x11060f0844090bb 0x12c2435c2071531))))) (q (q (q (q (w 0x1a6243ec4a91272 0x1a9a43fc6a50992 0x1982443c26b03e2 0x1e430541118222) (w 0x150431e489b8c6e 0x44c2dd463d8c5a 0x140a089cadf0bde 0x155c2a488730bbe)) (q (w 0x20dc50e86990902 0x19d416c8af105be 0x125456d8afb05c6 0x4742f142d98a5e) (w 0x19d41e986aa85c7 0x2bec15b86c7143a 0x18aa1e9caf115b6 0x8c1d8852f92e2))) (q (q (w 0x152419286a48763 0x218430a43258d1e 0x23a456d80fd021a 0xc9401184010d4a) (w 0x155c2ac868f083a 0xb641e982b1055e 0x30c3e943258cce 0x229c29d85010bbf)) (q (w 0x156420e832505ba 0x2bec15782b105b2 0xb665788adb0aae 0xad421e837310ed) (w 0x1ff2192c2f711ce 0xc94188888906f2 0xc9617b88a308ae 0x1fac0648101086d)))) (q (q (q (w 0xed41f0890907ae 0x228c22b88e7064a 0x155c2008afb05ee 0x1a3c16c8af115b6) (w 0x239c3f085fa8203 0x1a9416c8adb0802 0x404333868f0aae 0x45c3b582a68203)) (q (w 0x1a3c47385fb0a9a 0x2b6c3f981010472 0x24e04984c28203 0x73c04982a501bd) (w 0x2fc00c8a930c56 0x95c30a85c70282 0xb8c086811f04b2 0x8e43528adb01fa))) (q (q (w 0x1a9447480198d1e 0x155c200841d0d1e 0x40416c82b1055e 0x1aac33a40938cce) (w 0x37e56d82b7143a 0x171a049c5590125 0xaac31581d70062 0x6411c854d141a)) (q (w 0xbdc35a8559083a 0xabc15882d90126 0x1a945788adb0202 0xcfc32740198aae) (w 0xbd400c87dc8127 0x4065788adb07b6 0x1a941da88d10ccd 0x156434782e30aae)))))))))) (q (q (q (q (q (q (w 0x242c1f242598202 0x2b6c2ac825905ba 0x4061ce810115e2 0x19d458682f511d5) (w 0x2b6c00c8afb0202 0x1ab4347410195e2 0xba42ab85590d4a 0x2b6c57882f70cce)) (q (w 0x287424a83d284b3 0x2b6c08082ef0cea 0x1a3a152cafb0032 0x19d42f188530ab2) (w 0x37c064861505de 0x641fd826908ae 0x40456d8af105ee 0x37e57d891f15f6))) (q (q (w 0xec435285870d1d 0x199c17485570ab2 0x37c56d8af105ee 0x3241348457094e) (w 0x2bc457d801907f6 0xa9412c40df95b6 0x2bec06f8373056a 0x2b6c57882f705ea)) (q (w 0xc84180801481bf 0x37c3ee8ada802b 0x1d4444d40198032 0x29541d0839f085e) (w 0x92c30940df873e 0xb3406841018b96 0x6460c88a4281a3 0x2aaa125c4d70709)))) (q (q (q (w 0x131c32642598906 0x86405242a58c9e 0xc7c1d240ab8156 0x8fc2ea421987e6) (w 0xb6608485b8859b 0xc0630983c10b95 0xc761d1831d0da1 0xa9c21480d1086d)) (q (w 0x34614282930e3e 0xa4e346811f0b89 0x7f658381fd00a5 0x9a218fc205148d) (w 0xf2c1d7432588ae 0xdbc4b3439d86de 0xe7e08785ee86df 0x2192023c0470c69))) (q (q (w 0x1ec42c43a58682 0xf0641882148763 0x183a1e9c4d708dd 0xad21edc5c10212) (w 0x1a1f2c96d13ce 0x1ee21f9c37511ce 0xc6c00f442f8176 0xe261c480a4887b)) (q (w 0x11b216cc2d90c0d 0x144558446d835a 0x8dc0bc8a3a80a3 0x18841c24237846a) (w 0x125617987aa88df 0x19221c4c38f0711 0x9c459644c38dea 0x2c1c55882f70686))))) (q (q (q (q (w 0x2d12280c6bf087a 0x1a8422d4607819a 0x103404e868e8c9b 0x238414886a910d2) (w 0x504380864d1206 0xff45278063143e 0x1404303818b07fe 0x10f45838ab105ee)) (q (w 0x10f621e8ab1019a 0xe34119450195f6 0x10f400c837f0a0e 0x2b6c280820500a6) (w 0x10f456d438d887a 0x10f621e8af08a03 0x1a8602e80590fa5 0xe3621e838d0a02))) (q (q (w 0xe1221ecac90709 0x19c42f2450189b2 0x25544cc896a8bcb 0x1ab609e88048d57) (w 0x35235ac4bb095d 0xdfc1e046d1856e 0x3d42da43c184d2 0x5ec24d46f581fa)) (q (w 0x2740ad417b85ce 0x142c375415b82da 0x142e45a84aa85cf 0xad2298c5311575) (w 0x7418c46eb8612 0xed430f401d85fe 0xc6616186ea85ff 0x288208dc11b0d09)))) (q (q (q (w 0x26cc13e461f824a 0x1c0603182fa8dd7 0x1c7e58387d31561 0x269c3ee475180c6) (w 0x2d0a3dcc2f70f57 0xed43a547e1823a 0x201642483fe8ffb 0xc8c174887907f1)) (q (w 0xb44292848c87f3 0x954119416782ce 0x1236108873685a3 0x14960e189870669) (w 0x10ea1a9c2bf06a5 0x11f23c5c3a30f16 0x249a0b4c17502d2 0x68452c447d8696))) (q (q (w 0x5540df8a5304ee 0x141c29987e89093 0x174426585dc8a67 0x214e43686a68fd3) (w 0x1602432c9cb0d4d 0x26122c0c403080a 0x21b61a783090036 0xbba439c9af0d4d)) (q (w 0x1dc31d487787ca 0x253c34048798bba 0x1a2443c86509113 0x26c40b181b48ca3) (w 0x1cc2f14145828a 0x226e530868282c7 0x1a9a451c70b0ce9 0x50c14d45098a12)))))) (q (q (q (q (w 0xe4e1c988228537 0x258416489c30281 0x81c58348a7831a 0x236435348af80a6) (w 0x21ee43d86a6916b 0x141430d88231279 0x16d245bc20704d2 0x5e405648b98ab2)) (q (w 0x1852056c17b0936 0x255431541798ce2 0x236608485bc82f7 0x16a62d681050b51) (w 0x16a408c81090b95 0x16b614489808b53 0x146646385191575 0x1a9a470c1dd1469))) (q (q (w 0xde435347578eae 0x7e60fc86a686f3 0x1a9a28bc5170d4d 0x140c35345058a0a) (w 0x141e28386a68a07 0x147222bc4570d4d 0x81c353451d89e6 0x1176279845c840f)) (q (w 0x1a9a1b9c3730d4d 0xdfc353437786ee 0xdf61be86a686ff 0x146a101c2030d4d) (w 0x814353451b89e6 0x1bb637686a6840b 0x116a3f5c7eb0d4d 0x20c4353445b89e6)))) (q (q (q (w 0x85610a86a69063 0x1a9a413c8270d4d 0x230435348c7918e 0x1b1e36386a69183) (w 0x1a9a30dc61b0d4d 0x169c35348c99192 0x220644086a68b4f 0x1a9a472c9230d4d)) (q (w 0x229435348f59262 0x23fe4c586a6914b 0x1a9a478c4f311e1 0x13cc50449039312) (w 0x242649e86a6920f 0x1a9a48fc9e70d4d 0x28e43534923932e 0x109e21386a6924b))) (w 0x1a9a498ca170d4d 0x290c3534939947e 0x238e47186a6927b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089932092239191261207),(3,120960977617053),(4,10847144907794660253719),(5,75263602025642968384438417),(8,515043509127709532471063355532),(9,6044430440735662447284741625708582),(10,2231327527800858345572226753429574),(12,16711630971),(14,39216972504261784159051219078604882064),(15,133603213631566),(19,4169428079254035488785),(20,3800466176182080364561),(26,1094477526070411414),(30,1013423727491358865),(31,8855419042361449373723),(32,463043376430113066134853124127),(35,67706561224883587581935666),(40,128657491681403),(41,15704932475),(73,8855274878243026100282),(74,644071375254192175),(75,1085494515534741673),(77,544983388365709337),(78,126456119107681),(80,544988887400505376),(84,4243161012903638130719),(85,7969808679346279465096),(86,614090803631881119930512515220),(88,4501275802401721540637),(89,36876480663764342361284637),(103,16107036719),(104,3579082713903111839770),(105,87971601817753),(106,391858252256043039),(109,123155504037921),(111,69520835506141545387188306),(114,990895282853224588),(117,136354878382177),(118,85772108693537),(119,968376736504078399),(120,120410684514446),(128,1116979579207491614),(129,1008893188151312417),(133,1008919576832491553),(136,8855473096552094556231),(137,123155772473377),(141,8486511163792654278743),(150,65289410557456870878118033),(156,222104838832168),(162,272373105067004267623121936398),(163,4464575970687882436630),(165,1121524415823536303),(167,8188182590),(172,7600842272125008134288),(173,1035919732711039073),(177,83566574952471),(178,33853797224871843798065196),(179,4132543599405718667321),(180,127006882013353),(188,10604478497),(189,1058448728715903022),(190,8892371075658583056529),(192,128658297176175),(193,9150666051479267631279),(200,73450877464594764998754476),(201,1053944579802652841),(204,10671595673),(205,98967926169768),(209,67077591719967),(210,1053962723153895598),(211,66497783078335928956305556),(212,130307833036989),(213,15906078861),(216,544988886527975456),(217,4058499894839557218318),(229,195166803992623),(232,1085468127255675049),(236,33851841631294956146851856),(242,72845455256526777952116878),(243,15906595021),(250,72844680538322124993282214),(251,12282405017),(252,100617462112370),(254,128655411290235),(255,12148170866),(257,102816619585650),(258,12282388594),(259,12550824050),(262,56523849661879034245808142),(266,1117016966630621298),(268,302090920634826372702982586390),(272,1058466322848489614),(283,8597025012095827361942),(289,86871888822305),(292,9150679556779517862047),(293,8188125231),(300,36574175471421786570547247),(302,131957100494959),(303,8523413693780991590574),(306,1085484072322023622),(308,16309305499),(309,549471593488007194),(326,8302025739450220544153),(327,1117024664621293736),(329,1117015862554853409),(332,1035948325248549047),(333,752133577055289366),(334,544997681010171936),(335,252231818252902422),(336,4058495388490882342926),(338,1080992565912526906),(342,220457719136328),(348,436896997912944662),(350,37178527655730861717446670),(352,8523382168583801094294),(355,1035946125889749142),(356,1058448728514699406),(358,981868287690743863),(360,1121496924475826326),(363,65893172495472089247703110),(364,981871589849776161),(366,1058466323519627465),(368,65289705903524282327285908),(369,10201341985),(370,55616786528941771532173456),(371,1103448435669524536),(374,128657490829387),(375,1094495670428696791),(381,1053962723422486682),(382,15032655903),(383,8265123249048127283232),(384,9150296712869919252510),(385,113252852031503),(387,1013428126947156118),(388,113813212414094),(389,73148683038287243408384145),(390,409872651033993247),(391,30239925461017),(393,1067469673812541582),(394,62125561430054),(395,12550840477),(396,8523364152535823220878),(398,33551270559020860517376022),(399,1094501715326394523),(400,495439944778072134),(401,495439944778072078),(402,133606435250331),(403,495439394686681102),(411,936862535235526801),(414,1085494518957334697),(417,102816619511959),(420,508960090381090833),(424,86871888756769),(425,1085494517682487497),(430,123709286916241),(431,132505379938449),(433,53330072436767),(435,1008923428546789520),(439,133605831139541),(441,120410819158130),(443,14295916658),(444,120410953375858),(446,14430134386),(447,14698569842),(448,2474751112015460766047508294369320),(449,13724922589073960796212),(450,8188182575),(452,7859263322892843270280),(454,13893034107),(457,136355885293757),(460,37178933583177474428526617),(461,73752592536779443454320793),(462,1094492921246458006),(463,1008892084880678937),(464,48384350765078),(465,48384350666774),(466,3800466176182080233489),(467,1053965468711075873),(468,133605428519071),(470,1008919575892967457),(472,96217938993297),(478,8670987648569691291822),(480,136355751149787),(486,1013428124397068441),(487,4464630027627574779929),(489,1022373744959938598),(492,123709622419609),(493,1080950781652107297),(494,36876296263881448235851818),(495,87421241901089),(496,14832836817),(497,9150593986187843231944),(498,1094503917571219660),(499,74961665925842512922214550),(500,1085497268139065425),(502,517964540790104138),(503,549489738181656602),(504,1116994974383554617),(505,120410819068061),(507,36574175502955779451183151),(508,542281209871246917803211751438),(515,436899197539844125),(517,986391685037818015),(523,123160135155868),(524,1094495120471548054),(525,842273747780182166),(527,4243188036150737166358),(528,91268995489841),(529,1094503916765667511),(530,67077592064031),(531,1117016964482875506),(532,53332488618016),(533,1008926173902356513),(534,981871590655082529),(535,116009215451293),(536,8302021208909202776206),(539,53332488683552),(540,8855419053355559501905),(541,53332220182560),(542,131955220758575),(543,68010157995616555272192150),(544,132503232192687),(546,680106769611423799),(547,4243016880121228550169),(548,1085496717980688557),(549,8188182587),(555,129208120270962),(557,15436898419),(558,15705333875),(560,14161477815),(561,5030592243527497689371073267327063),(566,1080990362593902639),(567,1080990366084055087),(573,123155906756641),(574,1058469621383405766),(578,36573880323514957748928556),(579,66194370657973198062354454),(580,14462751814677760114728),(581,36271648864101102483046444),(582,8523229028602338467990),(586,8670987641972487307438),(591,100615985512481),(592,14630633531),(598,8670987641972487217325),(603,8043618172537729196065),(604,1085496716705767594),(606,1058458625931321514),(607,8892375592454766067885),(608,133055537594430),(609,1008926175781675104),(621,119687788712478638835613742),(624,36574175444400737421295648),(625,19940712121438404135728881355261870124),(627,4169432588351221137455),(629,963870386419859479),(637,8670956116774760267930),(638,396364601467789337),(640,8187928623),(641,134155586912370),(642,134155586650226),(643,134154512908402),(644,124258908258418),(645,1080993118353334442),(648,103916131229862),(649,162181455118376),(650,1116992773749678110),(651,136905640812658),(652,9150679564477508763829),(653,136355884990579),(654,134704402956403),(657,36876702128283715625492562),(658,70427603770432002836521102),(663,1035927981263011886),(664,9187573052624927924434),(665,8966063477461362213016),(667,8670956117324985655441),(668,842274846687944858),(670,517972787932512298),(671,67077793439803),(673,15705260155),(677,1080983764786307162),(679,16106528815),(680,119857237205085),(681,1053965468308422689),(682,508960090381475871),(687,26105430022),(688,1035945575932575886),(689,213308745809960),(690,224853617901608),(693,3318037),(694,127008090284239),(695,218256548134952),(696,216059672625224),(697,3187043),(698,12617998506),(699,3186983),(700,3186987),(701,1080993118353580239),(702,3186995),(703,8486466153638326837385),(704,1747449987975569480),(705,222656742391880),(706,986402131404865678),(707,508960089509019662),(708,1837521980254511180),(709,1040449725315334286),(710,414381198463688735),(711,436897547668414481),(712,67077390450735),(713,517946946456313882),(714,1080987069696835665),(716,101167352111273),(717,396364600662482975),(718,58829979639870),(719,1819521877275213875),(721,1053945129088696474),(722,128657021952174),(723,16376414322),(724,86871620321313),(725,927828394321231905),(726,8117409660681015500948),(727,1058469622188728479),(730,123155906789409),(731,12349530278),(737,833266547921584281),(740,7969961801733878521992),(745,133056611336254),(751,1058466323049865373),(754,86871887847452),(758,981870487184031777),(763,128656685875247),(766,1085481321395208337),(769,100615985537169),(770,4538444011226526048294),(771,120409074098346),(774,7382720571),(776,8188207151),(779,639039),(780,8188182606),(781,124259109585010),(782,8486511180284925698087),(783,123707340349597),(784,131956831797359),(785,131957100232815),(786,134698295427128),(787,119311038160928),(788,70730646931632093517963423),(792,1094495120403939478),(798,1089973376619864118),(802,9150593984536695742522),(806,8929246551607455588502),(808,4868332967907173220560988210397271),(811,12214804537),(814,131945153814560),(815,32439351377949),(817,7969714102104837243016),(820,8043744286519219970071),(823,8634085150470546735193),(824,10469253151),(825,1094501717474140343),(831,62126165319697),(837,1053962173465280654),(840,8670983143871089336523),(842,8671005645374336917646),(845,62126433886240),(848,129207314800791),(853,8670811983992618975386),(854,131953543487632),(855,131956832059503),(856,1035906536960811024),(857,121510465020054),(858,1085496716369961130),(859,30789479956497),(860,4058747620858488348719),(861,9150621011629736509529),(862,9150666047626010296409),(863,12617998487),(864,1058459725644046478),(865,1058459725644292241),(866,684609269458657312),(867,1058473471284658290),(868,119311441690777),(869,8966158060200966676649),(870,1094498968762245330),(871,436897547735531551),(872,896264160105914399),(873,1080963976328511545),(874,66524144877606),(875,1058466873409683663),(876,968370137823649937),(877,1085496717980852429),(878,977397681265098894),(879,1035946125621125294),(880,1058448728514674830),(881,1094477526137757846),(882,508940846511808544),(883,1080949679992578107),(884,1053968770467315774),(885,56523849896095909200216214),(886,103366643671154),(887,8965964399368870363290),(888,128657491705979),(889,131957100691567),(890,1008892088773951521),(891,120960977617055),(892,1040440377856114857),(893,544965794837291033),(894,9150512885655724105760),(895,123155906691105),(896,1053962723153830042),(897,544988887064903712),(898,299615645720150700367336964113),(899,118209782366374),(900,1013406134097330321),(901,391843957598208031),(902,8670987630975357657242),(903,33853797224871843798065199),(904,544997684231733304),(905,927828394858102817),(906,1044962122311065775),(907,32988570320927),(908,252231819058208790),(909,932341340871843994),(910,1491007),(911,1089986572437373051),(912,7600743172038122463310),(913,67077390590014),(914,1013431426891784399),(915,1040449725382910154),(916,544999333096251417),(917,1094503364862263450),(918,97310537416735),(919,1121523314097250473),(920,72543814246064361359130671),(921,133605160050847),(922,164380478373928),(923,1040432131183337622),(924,9150593984536427307062),(925,1117015865104793657),(926,932341891634380959),(927,1080977170870689822),(928,299615343304286898369721671727),(929,120407261962393),(930,102815075917977),(931,14430150809),(932,986391133402873998),(933,120411020517526),(934,8264843959346414444571),(935,1062978718233223343),(936,1089984921290883195),(937,932341340804694166),(938,118208238706842),(939,1062978720179241074),(940,8670811983985236181024),(941,1094503917571162290),(942,136904834941030),(943,4501523518525920698394),(944,1085494517078286505),(945,8523413693231168676015),(946,1040432130981970062),(947,544997684231659537),(948,1053955573106466846),(949,12483526717),(950,30789547065375),(951,4058499894839288782862),(952,4464575989931483717654),(953,131957099716711),(954,118210050850999),(955,102816686727321),(956,1053965469784858720),(957,129206173802669),(958,4464503913093844484121),(959,4442229025608296464807049447227434),(960,73446708149107700602953766),(961,119859250577470),(962,968361341596418201),(963,113811198836895),(964,87971601817750),(965,62567150477271541508997142),(966,102816753819802),(967,16376553623),(968,6862832853051513225232),(969,1117021357562339383),(970,1040455772025569454),(971,1053944579131490446),(972,684600475513389088),(973,97310940299296),(974,103908010033184),(975,72544220164525770350887084),(976,136349642858551),(977,36876480744837932821069866),(978,1117015865105252468),(979,132505379938511),(980,118208171557006),(981,986399375578824736),(982,66524144861216),(983,1058448728581857422),(984,517946396499173414),(985,8855473083357954695207),(986,120410617757855),(987,120410953302203),(988,8670956116767847153696),(989,463901001410535438),(990,252231819058208793),(991,1040455770481967273),(992,120960977617083),(993,103915594293390),(994,96218677321870),(995,1117021364273741935),(996,87971601784974),(997,71032878224385271357874344),(998,1008919576698273825),(999,134698295296056),(1000,1040455773166624934),(1001,1058466323049865370),(1002,128107668250680),(1003,1117024661197946937),(1004,131951059410991),(1005,129207382008015),(1006,14765744330),(1007,1080950781651591198),(1008,544988884380098577),(1009,8302003222551797006486),(1010,1013428127551529110),(1011,15704383567),(1012,1080977170468036632),(1013,986406529451376754),(1014,1013429223841546390),(1015,7933018773990558343304),(1016,9150404802556759113758),(1017,123709890977992),(1018,1058469622188753101),(1019,995413729243398294),(1020,936862535503962271),(1021,1085485721589465289),(1022,120410952876121),(1023,15705161839),(1024,120407194779790),(1025,8080642281020750913695),(1026,66196436950026726450782222),(1027,123709622509772),(1028,129207784546474),(1029,136351858401432),(1030,120410617782426),(1031,8265069173412978876431),(1032,63229301317694),(1033,1013431422864801934),(1034,7382851643),(1035,5030631863957386563715866889134251),(1036,8855364983772758269967),(1037,7181131823),(1038,36876406899304394714972192),(1039,1040451924875493526),(1040,1035928531287408799),(1041,136355885252797),(1042,101167352135839),(1043,842273746773524594),(1044,1094477526070542490),(1045,1121529913046040744),(1046,508967234186854414),(1047,119311374598343),(1048,1017933926604423282),(1049,1094478076094898333),(1050,123707608785049),(1051,1058466322915647686),(1052,4538335941879778246681),(1053,96768164479022),(1054,7933045805483725889684),(1055,1040455772025577647),(1056,127007620407462),(1057,463918595878543382),(1058,986391685037965471),(1059,71032767710572707816292511),(1060,8523238035801391882410),(1061,109412682498185),(1062,644071377401937999),(1063,4243161012352741466143),(1064,118208238706845),(1065,118761685704818),(1066,1040449725517127830),(1067,67075511279647),(1068,788217356233130129),(1069,8486322025807343845518),(1070,126456051392551),(1071,932347937874485393),(1072,986376289995956366),(1073,436896997308817433),(1074,1058472919313989746),(1075,436899197539835933),(1076,1085494518957400233),(1077,134156727836859),(1078,62569475050789542951002254),(1079,544997684231815238),(1080,8523382168583667310797),(1081,1017933926738837618),(1082,1121523315238363340),(1083,73450914551755840752902348),(1084,8855256894083166822423),(1085,1035946125620854898),(1086,1058470170803470504),(1087,16108011631),(1088,69520134538887693346340978),(1089,4243215057748501389391),(1090,4317051569790144544820),(1091,8928773603269246533658),(1092,74961444137018329305636886),(1093,4169428084752130891850),(1094,8670987648019868377263),(1095,8707921672962785788108),(1096,614090803558139179633424580781),(1097,127005942538286),(1098,127005874397230),(1099,8523219982912189857824),(1100,30239791251481),(1101,8043298383426664980505),(1102,4501442453732627988506),(1103,436899197137412125),(1104,599232802376341099175820443793),(1105,963801110274261023),(1106,8855495628300301713522),(1107,1058448728514576526),(1108,114905475416096),(1109,711647911263723535),(1110,114905475383328),(1111,15705006203),(1112,534850550051423518200377278608),(1113,1040451924875927702),(1114,102815746965618),(1115,136355751149755),(1116,136899802136609),(1117,1022384193340588082),(1118,968390482010407065),(1119,1085494518957662409),(1120,8892389116448459006066),(1121,67077793103919),(1122,824258249557745814),(1123,9150643533480191475826),(1124,1062978720179503218),(1125,1089992070196863099),(1126,1085496717980950733),(1127,127008761258150),(1128,508960090113040416),(1129,67077793243198),(1130,120960977658043),(1131,37178786009211140923908118),(1132,1035907085977788447),(1133,7748434238013682426006),(1134,129207717552333),(1135,932346290217803935),(1136,1085496714558021798),(1137,842274297670320242),(1138,120410080764018),(1139,121510733349021),(1140,508960090381475872),(1141,136903762043084),(1142,1121523315976560841),(1143,102816619479190),(1144,134704403030131),(1145,74961924229779896954830990),(1146,120960977182834),(1147,133605831172279),(1148,98416962257038),(1149,1094478076094898330),(1150,846779546632380594),(1151,1121520564580032626),(1152,932332544577454225),(1153,124259512311922),(1154,1044962122311327951),(1155,134705007009907),(1156,103366643630194),(1157,1058466323519676623),(1158,4243142982560129671199),(1159,4169459582458443063310),(1160,554652147967826359132396912671),(1161,7489927596308643373082),(1162,1040445877025063113),(1163,517946396431851546),(1164,118211191832729),(1165,1040449725517127863),(1166,73449143452635238231269527),(1167,1058472920589344882),(1168,1121529913046376658),(1169,1117016964818419826),(1170,9150602976892477169778),(1171,1058460275534569670),(1172,1053965465556934752),(1173,70730683825120790760251596),(1174,1117015867454570701),(1175,508936997617000473),(1176,71032952232058840738758770),(1177,9150666051479267893455),(1178,127008023109787),(1179,544983387358937119),(1180,1099002568590942322),(1181,720663362091008142),(1182,846779546565165170),(1183,133603280773277),(1184,972895731106570441),(1185,824246703410585742),(1186,1022377595532795942),(1187,932333094467453073),(1189,9150688574425945243852),(1190,1094503914618085530),(1191,517963990832963606),(1192,136351656902713),(1193,1058470170803527855),(1194,1058448728716075162),(1195,1094503917571096746),(1196,436896997979717657),(1197,72846414752957380297097388),(1199,123709890822301),(1200,102816485294234),(1201,123707272855606),(1202,1040448076048335047),(1204,1094506666081763439),(1205,1058449279075868826),(1207,120407194804366),(1209,124807925784691),(1210,1085463728604979342),(1211,1044962122311000233),(1212,936862535235526815),(1213,1058442131310518414),(1214,8670987648019868508330),(1215,1053962723153674399),(1217,4501523517975896342554),(1222,1040428282691272873),(1225,986391134678106271),(1229,103915862761628),(1230,103366643630231),(1231,846779544954421390),(1232,1294399),(1235,121502545149984),(1236,120410952958111),(1237,8486322025807343861928),(1238,67077793472574),(1240,391843957598109727),(1242,102815008759950),(1243,118210050654367),(1244,1040432681274695830),(1245,100615985512590),(1248,67077793439806),(1249,842269349196808334),(1250,1040455773099507878),(1251,100616455323807),(1252,123709756268697),(1254,1094503917638443174),(1255,1008893738108059706),(1256,101716571013289),(1257,123159933321309),(1258,120410080772283),(1259,1013397337601654926),(1260,1523775),(1262,1085496717980590253),(1264,4501523521824455581746),(1265,936862535235395729),(1266,1085496716705767622),(1268,9187573052624927580329),(1269,8892398125847945208020),(1270,1040455772025569327),(1271,1058466322915647630),(1272,1013423729169260689),(1273,1008889887535603799),(1274,1117015867252736089),(1275,1058448728514576535),(1276,114910240571529),(1277,128104850071694),(1278,70730646931632093518160014),(1279,67077122154558),(1280,3800466176732373311510),(1285,495422350444281870),(1286,62126165450784),(1287,436899747497443360),(1288,136903627759817),(1289,8670983144970063831185),(1292,1058466322848104590),(1293,113259362132049),(1294,126457662332999),(1295,103916131229846),(1296,100616052662429),(1297,133602945056927),(1298,515045623493308057539496787994),(1299,9150666051479267508390),(1301,101167351988383),(1302,100616052662414),(1303,824246153520562329),(1304,1080993118353195178),(1305,120408805466254),(1307,130307833028780),(1310,129205234262191),(1312,990912328102273181),(1316,4464630029828476837910),(1318,1080993118353236138),(1319,103366643867802),(1321,1040432681274720431),(1323,8523364137141049614495),(1324,842274846889312426),(1326,128658296397871),(1327,96768767647783),(1329,517946396499173398),(1331,544965794635972625),(1332,1094498966815842487),(1335,36573806464468972835561497),(1339,355810761995763743),(1341,128656685785135),(1343,1035914785915191329),(1345,463918595744325646),(1347,1080993118353318063),(1348,133605830910135),(1349,127005942538415),(1353,788217906391629969),(1354,102816619479199),(1355,1040434330542137503),(1359,91817341542450),(1362,34760712756848120325087279),(1363,129206173704365),(1364,544969643799273504),(1365,3837386685927263756335),(1366,842272098311438490),(1368,16242131067),(1369,126457662529583),(1372,842269349196734606),(1374,824254950418817166),(1376,544983387359035423),(1377,896279553872953431),(1378,837748703783444496),(1380,131955220668463),(1381,1116992772810154000),(1382,837753101829955608),(1383,33549979142802918573727766),(1385,770176012641493006),(1388,66498483964537087903039633),(1389,14631256187),(1390,3800385093794521276447),(1391,85771571437601),(1392,544992736026746935),(1393,851283145454321821),(1394,103916399558813),(1395,1117005969499996217),(1397,15704481907),(1398,1117021362931589240),(1399,1053944577990287390),(1400,15704998011),(1401,1053944579600900150),(1402,7600896314764337471503),(1403,1089973375009251358),(1405,16241868923),(1406,9150512885652569923662),(1407,9150422813660022513722),(1408,136349643186265),(1410,117657945514073),(1413,119859249930267),(1414,1094495670428688586),(1415,9150593986187239162008),(1417,1035946124346056878),(1418,1040450275608486038),(1419,981897980947685454),(1421,120408805474463),(1422,15705358447),(1423,1035951073422860384),(1424,15436726383),(1425,123159664599129),(1427,1080990369439408224),(1428,1080966173405634672),(1429,1116994970424639603),(1431,120411020517559),(1433,102815008759953),(1434,116010759012502),(1436,16644964449),(1440,945838393240854617),(1443,1058448729051619482),(1447,1035914782559707169),(1448,842260002139545633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a371c6e30d4d 0x18c435344198832 0x252653486a68c63 0x1a9a211c4230d4d) (w 0x255c353478f8f1e 0x25764f486a692af 0x1a9a4b3c4f315f5 0x23dc35342498492)) (q (w 0x25b62798af691ef 0x1a9a134c2690d4d 0x1b34353493f927e 0x25c658686a68d9b) (w 0x1a9a419c8330d4d 0x1e0435346ef8dde 0x1cce39986a68f03 0x1a9a395c72b0d4d))) (q (q (w 0x13cc46543a98752 0x20a641486a69197 0x2282415c82b0d4d 0x13cc18548a189e6) (w 0x1d6e3ad86a68617 0x1a9a48ec91d0d4d 0x23ec3534981939a 0x7e00f86a691f7)) (q (w 0x2ac201ac0350d4d 0x19cc353498589e6 0x248649086a68ce7 0x1a9a365c6cb0d4d) (w 0x64435342ef85de 0x18f6279863c8323 0x1302443c4f3110d 0x21ac35344c189e6)))) (q (q (q (w 0xc9619286a690d7 0x19321f2c3e50d4d 0x2534353464d89e6 0xdbe1b786a6929b) (w 0x1a9a1cec39d0d4d 0x13cc38f431f863e 0x261e54486a68e3f 0x1a9a1e0c3c10d4d)) (q (w 0x288c35345318a62 0x1d4627987509313 0x174a299c5330d4d 0x21dc35344f389e6) (w 0x21de45b86a68ba7 0x1a9a45bc9690d4d 0xbcc15a45198a32 0x1bcc357887d0d4f))) (q (q (w 0x25a6019858a90fb 0x1a3a4c5c295029d 0x1abc0a7498f9602 0x10fc359841c9323) (w 0x10fe46a80d9101a 0xecc4b9879b037d 0x1d4c14a843f111a 0x15d413f89b701fa)) (q (w 0x224063827d00c6 0xcf40c046b38d3e 0x7ec0a0898b04ba 0x61c06380890ea6) (w 0x2656359818d08ba 0x19410e80d70521 0x26dc4ca8279132f 0x1acc0638089030e))))) (q (q (q (q (w 0x2b9420b801c932b 0xcf415a84e909da 0x60445f855b08f2 0x18c13c898b04ba) (w 0x6ec22e899506e2 0x1acc0c3818d1006 0x22407d802d0ea6 0x61c4cb401d818e)) (q (w 0x22d4103890906fa 0x31c04489b7003a 0x35c10e806e803b 0xebc0328099072a) (w 0x974247818080cb 0x11e4374406f829e 0x18c22e827d0376 0x26624e829506fa))) (q (q (w 0x4d206bc06504f1 0x1aa21cac3d715ca 0x6ec2ba83950daa 0x117423c89770286) (w 0x1fb406b81ed040e 0x1d4c04c82c7075e 0x7424e802d136e 0x266063808901f6)) (q (w 0x1aa206bc2951551 0x9e413f80d700de 0x3f43a9829500c6 0x31c044849d136e) (w 0x1aa4120852c80df 0x12041d783b50a6a 0x22400e809900de 0x24241be8064803b)))) (q (q (q (w 0x19604489b7040e 0x8e40dd879d04e9 0x1dd4077820111de 0x26dc07d80fd0c82) (w 0x76063801d0112 0x25ac4c28063087d 0x26dc457894d12aa 0x7600e80c70112)) (q (w 0x1a02037c0c9103d 0x18aa04cc6770776 0x152c33d40ef89a6 0x18e4263863a84eb) (w 0x105e27184e4872b 0x193c32488d10c85 0x123e1578b0e887f 0x5440ef802d0385))) (q (q (w 0x13961ae844c89c7 0xa3212dc21704b5 0x344af801b0086 0x13a611c876c851b) (w 0x2a1a29ac2f51481 0x28dc278454b88ae 0xc41ad83330a4a 0x19ee05785928a4b)) (q (w 0x17a62f481170c91 0x245a359c65f0bd5 0x61c4d540b5816a 0x1d3433b46e98276) (w 0x89c00482248e9b 0x89626681a28013 0xe7e2f1811d073d 0x17c23cec5411185)))))) (q (q (q (q (q (w 0x18c23f6c685022e 0x9a6439826900b6 0x5023c2c0bb0f09 0x132c327480393f6) (w 0x286c08a8428903f 0x193a08ac68f0b8e 0x199a439c64311a6 0x1b8422e48bf89b2)) (q (w 0x193c44f85f49187 0x262e4c283848beb 0x31c2ba81bb133d 0xfb41668640932b) (w 0x9fc42289d30556 0x1143fc82e90552 0x185c0f5812b1202 0x13bc07e81c70636))) (q (q (w 0x31c4da878703f6 0x70c23c880302ea 0x8a2022c45d0066 0x3ec4da807112a2) (w 0x185c019863f018e 0x12409a41eb8636 0x36401083290372 0xffc4c988451026)) (q (w 0x212c3c386f7101a 0x3ec02e8151136a 0x1a1a010c033018e 0x194413a84c7083e) (w 0x87c29d83b5029e 0x15645758aad0f1a 0x5442ab899515ca 0x1c402d8021018e)))) (q (q (q (w 0xcc06389b501f6 0x7ac239831b0c2e 0x1a7a010c0450286 0x53c3ae8045898e) (w 0x1f0420484ed0aba 0xb7c15a868b01e2 0x8423b89790612 0xcc22f8aeb08ba)) (q (w 0x2582010c31b0c2e 0xb240dcc141018e 0x860198021031a 0x117401988f30385) (w 0x50c114864083d7 0x254418d861703d6 0x27dc0388521136a 0x8401980c701f6))) (q (q (w 0x2712010ca970cea 0xb360c681eb88ba 0x1574158851d0a75 0x5a4092882f058a) (w 0x50422080f502ea 0x25544b086ab00b6 0x271422e80c714b2 0x8416681bf0042)) (q (w 0x5d63ff814e82d3 0x5a40a881bb0371 0x1c74575817482d3 0x9fc3cd87af02eb) (w 0x1c7406380f701fa 0x265437041b98042 0xb340108174859b 0x1d8a0bac1690372))))) (q (q (q (q (w 0x5a40ba81551186 0x612010c62b0042 0xeec40e4169832e 0x156408041b98482) (w 0xc264948684859b 0x1132194c72d037d 0x1aa2098c3590262 0x132433c43ed9646)) (q (w 0x1744a0441f8cfa 0x11de4b3814e88e7 0x2bc2276c3ed0a59 0x84449141fd83fa) (w 0x1476044896889df 0x185e22b86db07c9 0x174a328c90b04c9 0x233449c82b5072e))) (q (q (w 0x19421cbc4571182 0x174e17b856d0586 0xbdc36b87fb11cd 0x1204312465186f2) (w 0x19e622b83bc8c4b 0x254a38ec45704bd 0x1d76575898505ee 0x1d4c02e805b0eb5)) (q (w 0x11f623e88068f37 0x70a3d7c45711ed 0x81430d47f983c2 0xc6c1c68618905f) (w 0x211604387368c33 0x1c9a058c2850161 0x1b72142c56d07c2 0xf1e161856d078e)))) (q (q (q (w 0x2d1a1f0c6910e4d 0x6ec19a4691819a 0x169c17c894b0956 0xa3c15782b1114a) (w 0x5bc2ad85590936 0x115c3ca88650d8e 0x81409f842682df 0x55422b8987031e)) (q (w 0x4fe2ac886502de 0x20244f5894b0b4d 0x20bc2ac813f0eae 0x4fe22b86c702de) (w 0x255c15a82bf05f1 0x5be09f84571012 0x131452681c11121 0x81417c832f0ab6))) (q (q (w 0x4fc40489570eae 0x115c0b7861b0562 0xafc353416f8ab2 0x231c1be82c4851f) (w 0x223c15782f98ab2 0x232409f8457051e 0x5044018976851f 0x8140ff8817031e)) (q (w 0x156c19782070ab2 0xac4159861b111e 0x4fc22b88c9051e 0x156c452428f82de) (w 0xa3c25282b30937 0xbe409f44ab82de 0xabc24d413f8956 0xbe60b7828f094a))))))) (q (q (q (q (q (q (w 0x55c09e85590a3d 0xad40dd8495130e 0x4fc18984570b4e 0x5bc14784a505f2) (w 0x125c28f43138956 0x20ac5134495827a 0xc4c2d38479092a 0xbe415a813f0db6)) (q (w 0x5bc147819f0956 0x131c0d1413f88ae 0x67e0a887f882df 0x7a2147cae30ddd) (w 0x592008c0110342 0x7a6296852b0a1e 0xbe62a688d70a51 0x2612189c40d0899))) (q (q (w 0xb0224ac967019a 0x261436f837b0116 0x126e0d68495071a 0x126c252cb470c55) (w 0x12564b38aeb092a 0x16c03187f711a9 0x261417a896704fa 0x26144b380cd15d6)) (q (w 0x126e4c289670f6e 0x26121b6c36d0569 0x1a62255c9670f6e 0xa840a1814908fe) (w 0x19042a48327056e 0x129c174817f092a 0x126c0c6862b0056 0x12ac17b866712ce)))) (q (q (q (w 0xb1a193caeb130a 0x12ac17b837b00de 0xc9c30a898515d6 0xc9e19386150112) (w 0xeba1fac3f50fed 0xbdc3f5449586fa 0xdb61b687f68937 0x26a255c13b0f95)) (q (w 0x100c442450f943a 0x22c459451f880a 0x2ec30181588a9b 0x154408a4159810e) (w 0x17ea08ac5fb0866 0x2f43aa46a7821e 0x185236ecadb01fa 0x1a9c36e86df820a))) (q (q (w 0x1b7428786748dbb 0x10bc1fd450f8d52 0x1854217c40d017e 0x47408285fb0d1e) (w 0x1a3a36ec0fd021e 0x217c2874755823a 0x4642fd85c70ab2 0x2b6c4c2813f021e)) (q (w 0x1b7c3aa86dd0a86 0xbbc3fa8806821f 0x22bc578450f86f2 0x260431285048dbb) (w 0x7b40a1805308ae 0x231a282c2270452 0xdbe22b837d06de 0xdbc24a837d0a61))))) (q (q (q (q (w 0x198457386e486df 0x11be0d6846e892b 0x1b2449388ad0d11 0x2c5416183b507a2) (w 0x1cc03c85dd0cea 0x1db2298c63b00e2 0xe143118531159e 0x11b43eb863b035a)) (q (w 0x14c6091893a88db 0xbea312c4570781 0x94c2cc46e586fe 0x209410089d88b33) (w 0x31c4ec47559342 0x2a544d047959342 0x1bac4d047b793b2 0x1d543db822f045a))) (q (q (w 0xa5c315879513b2 0x1674116c2950c82 0xa5611689fe845f 0x640a7c22d029d) (w 0x46e08d866c852f 0x256a260c22d0981 0x89a2cec13b03c2 0x83c0b24227845a)) (q (w 0xf5c49941c98392 0x5dc053420f8ada 0x1a41e8812f0b92 0xa240c58574825f) (w 0xb2418580368cdb 0xc2e029814e8593 0x20da375c22d1321 0x8fc22346d18da2)))) (q (q (q (w 0x1d56379814e888f 0x1e56311813f0c41 0x3ce093802f01e5 0xdba3dbc1551311) (w 0x33c31547cb8112 0x1fd60918a928fd7 0xccc2c582f30de5 0x1fe61b488ba8fef)) (q (w 0x12a401c22d14dd 0xd6401e804d051a 0x1abc09f825c807b 0x3c16d8306851b) (w 0x193a007c5c9025e 0x82428f42db94c6 0x1c2c165852b086e 0x147a165c59b0d9e))) (q (q (w 0x14b421b8209059e 0xb3e36782270a56 0x6d2183c07f075d 0x8b40db41b5845a) (w 0xaae11682aa836f 0x8a2154c22d0551 0x8b41534229845a 0x8ae116822a854f)) (q (w 0x1df22cdc22d1021 0x8b4009477d845a 0x1c8e11687228027 0x51a404c22d1039) (w 0x8b444b4147845a 0x1d6611687589023 0x2702270c22d09c1 0x8b43824817845a)))))) (q (q (q (q (q (w 0x207611688d28e0b 0x5122c8c22d0b21 0x8b42794145845a 0x6e611681b889e7) (w 0x11da412c22d10e5 0x8b40044477845a 0x1e76116879c8013 0x1e0a417c22d1359)) (q (w 0x8b42824783845a 0x125611684948a0b 0x20a2116c22d08d9 0x9fc153446d8182) (w 0x53a425c6bf1053 0x7b4113485f84ba 0x1abc2a5825c90e7 0x223e280862a910b))) (q (q (w 0xfda448c0c716a1 0x740ba43f78992 0x225e077814e82eb 0x12fa452c55b0dfd) (w 0x35432044998932 0x12fe45486d081ab 0x171a368cb21029d 0x19c4084895f09ca)) (q (w 0x3f436f85e307a2 0x22a615982af0c2a 0x22a4457c2fd0c29 0x15c09689189153) (w 0x1b2430a8671075e 0x22a645486df0bc6 0x22a4459c1090b8d 0x15c05248a98c2a)))) (q (q (q (w 0xad408485c7001a 0x38245dc3d901fa 0x4242e3804300c2 0xe241c7844d0ce2) (w 0x185407e88bb0716 0x16b43c1404387b2 0x146c0a084cb11ea 0x4c410d81770cce)) (q (w 0xe6c35280a7014a 0x156c2ac806d0826 0xf6430a80fd0ce2 0x10e30a88b30086) (w 0x19c2052c8b30c29 0xad4052800d0cc6 0x10c1ec861501fa 0x29608285e28087))) (q (q (w 0x1262021c6150086 0x63c2ab813b154e 0xabc1a684b90e4e 0x117c04e413185e6) (w 0x115c029850082ef 0x155c35481770d32 0x8e44a482ab0a9e 0x5de32a801f0406)) (q (w 0x50c150817f0685 0x13640bb86e311c6 0x5de32a801f0056 0x156c352820d029d) (w 0x136410181770d1e 0x5de32a801f0056 0x9440a0819d1065 0x178c2368777049a))))) (q (q (q (q (w 0x676074810502f2 0xd2150c1770c55 0x225c34f42f3818e 0x80c422820300a6) (w 0x21221a6c92508b2 0x116410182a1030e 0x19541a68615124a 0x80c4258736869b)) (q (w 0x212c413438988b2 0x64410b814102d6 0x249411c834d0712 0x20a413b41918caa) (w 0x5dc315818d042f 0x64411c86550406 0x185404382f282ef 0x5de32a81770323))) (q (q (w 0x23f2150c2630541 0x24741a1434d8406 0xd0e15082030466 0x94c0a08187042d) (w 0xd0c11c8177049e 0x5de150820304c6 0x21c0bb82f30c29 0x6420bbc1770c2a)) (q (w 0x28020bbc177033a 0x1dc0c8c675160a 0x1f220cec6750bc6 0x19d41a08a830046) (w 0xc6c08a4203833a 0x80c4b781210076 0x19d41a0884d033a 0x6761d28614822b)))) (q (q (q (w 0x19d208ac675022a 0x254c176419d833a 0x18ac01182e90e92 0x116c0148a830642) (w 0x135422f834102ee 0x45432086750576 0xc2c44029833a 0x200434182eb0876)) (q (w 0x1c454183210046 0x19d415d84d50682 0xa414b4003833a 0x644500808107da) (w 0x454320819d0006 0xe219867509aa 0x90429584f9044d 0x45630886a48053))) (q (q (w 0x25d20c8c4cb0d49 0xaaa0cec1550062 0x1dcc0a74203838e 0x8fc03982da842f) (w 0x1c42c5867484a7 0x193c0f882db0e16 0x85e10b86928543 0x117410b820f10bd)) (q (w 0x19d412985dd1652 0x83e32781f10e16 0x2dc20284f91139 0x157c156859f03e6) (w 0x159c2b4856b0afa 0xb4c002838700ce 0x8240838091011e 0x1ef4394852d0452)))))))) (q (q (q (q (q (q (q (w 0x34a002c3c500e6 0x178c08986ff01fa 0x17aa033c433023a 0xec431584d90f12) (w 0x45c2f180fd00f6 0x18aa047c067023a 0x1e1c3f540918762 0x260a05bc08f01fa)) (q (w 0x3cc05783250a92 0x4742f185ed00f6 0xbc19982e913de 0xd6c4f182c30cea) (w 0x2de0478067016e 0x2dc079c07b0a61 0x178c033808f005e 0x434307408f823a))) (q (q (w 0x41e0868600816f 0x8aa0f9c37f0429 0x224037420980f2 0x85e0c8866680df) (w 0x19f2129c73f029d 0x26e2156c6590996 0x7c437d42d3891a 0x1b5452f826a85b7)) (q (w 0xbb60ed86fe85d7 0x1902036c06d0569 0x3f44d442f38b26 0xcce0a482288643) (w 0x141a1a0c37b0bbd 0x11da1a1c1ff0a2e 0x1844315438784c6 0x86c10885068713)))) (q (q (q (w 0x86e0c0814e8423 0x53a1c5c3ab10c9 0x1fc454438f8a86 0xe96193814e8737) (w 0x1a24324853f0d09 0x16f408f86848763 0x12363cb862a8827 0x192224ccb4f0d09)) (q (w 0x5c40cd4107820e 0x53a0e1c1c3038a 0x12dc26141c58de2 0x12e61cd847a896f) (w 0x239c26ac00d0fdd 0x84c0d344f98822 0xdec41e84f901c6 0x16d423d80fd00d2))) (q (q (w 0x38e2da80c30dfe 0xdec12183d1060d 0x1e2068006834f 0x26a4071837b034e) (w 0x20c1ef40e381fa 0x1f3426c844a834f 0x18ac2f481a7005e 0xe7c041811310b2)) (q (w 0x69e1da856c8107 0x20e07e88510105 0xf32109c24b0c55 0x2144353430781fa) (w 0x20c18385e301fa 0xd743a387128107 0xd94352814f0996 0x4bc4fc43078106))))) (q (q (q (q (w 0xf4407e807f0b92 0x185408485be825f 0x16a4097835086cb 0xc1e0418307025f) (w 0x22ba1e6c4cb08ed 0x18aa183c083060e 0x205c05b41bd837a 0x1a2205bc56d0932)) (q (w 0x15b424c80b70a7e 0x41c1a7835b0d92 0xc1c041847b0dfe 0x20c1ac812e816f) (w 0x1f9205bc0b7060e 0x11344af812f88e6 0x1bfc1a883d1060f 0x19c21a7c0fd0b52))) (q (q (w 0x1134097861512be 0x4be04180b701fa 0x24621efc5fd0c55 0xc431544738d86) (w 0x18ac23983a689f3 0xd3c0a784d7099e 0x20c0978499016e 0x11cc15784d488e7)) (q (w 0xd3c07e812f0b6a 0x1262097c083016e 0x20c09783d10426 0x12c0f1855c8427) (w 0x6c07e82130062 0xd3c1ea83cb056a 0x4bc1e885b5016e 0x4ec145404b8106)))) (q (q (q (w 0x3940188011027a 0xabc20a801b10da 0x4440383068023 0x12c23d82430ab6) (w 0x2dc04180fd069e 0x12e411878e8023 0x2de008855b0dd5 0x4408582950931)) (q (w 0x21ea008c0b70106 0x18456c40b780fe 0x1a43a383af056a 0x21f40a740e580fe) (w 0x29c1be825708b6 0x1d1c00583af025a 0xf5c2ab807f00d2 0x156423d85b50dfe))) (q (q (w 0x2e04180fd0022 0x46041895f115d 0xe9a096c3d50259 0x4be08583250e46) (w 0xbca109c4d90b35 0x4bc109862b0e6e 0x9fc083842b0216 0xf44057805f126a)) (q (w 0x6c07280e101ce 0x3f409682b50022 0x1d1c03f808301c6 0x3a005c0690016) (w 0x3f400586ff07a2 0x20c0bc807f0106 0x3e0f1862a8017 0x2c008c6df0bc5)))))) (q (q (q (q (q (w 0x1034287400b8106 0x90c4b38adb15e2 0x2b6a00dc00b08f6 0x6c034c00b0642) (w 0x2b6c20682ee8037 0xf44034800b02f2 0x1a44b384b90036 0xe6c008400b8016)) (q (w 0x2b2c08485148023 0x2c4db80108037 0x48c428400b81fa 0x45c06985f28023) (w 0x3f421983a70aa6 0x20e3c3862a80d3 0xe8a070c07f10a9 0xce421a8335056e))) (q (q (w 0x396578814e81c7 0x39e1bd8089075d 0x1e3a096c87300a5 0x914096412f8f9e) (w 0x84e0ee862a825b 0x18aa0c3c1870c55 0x1cbc31542439386 0x95e2008838848b)) (q (w 0x18aa145c4670ef9 0x229c31542958eb2 0xa3c14486ee85df 0xbce15d809a851f) (w 0x18aa014c0290741 0x50c11443078a96 0xd3e3b1862a8643 0x80a1cdc9530c55)))) (q (q (q (w 0x1e401442038472 0x1056014888887ab 0x183a21ac1b90cf9 0x53a233c5151012) (w 0x133c34e44738612 0x77437444b98d2e 0x133e322843e83bb 0x18da13ac275029d)) (q (w 0x53a26ac63b0992 0x70c4dc42a5854a 0xb2e12082ca8a2b 0x12aa28bc0450d49) (w 0x1e432041db83b6 0x2628980088a37 0x26c20e0c1c10c55 0xb4c28a45138546))) (q (q (w 0x16c491451582aa 0x233c162845706de 0x115c0aa8a8b107e 0x14fe25b814e8a63) (w 0x2c8c0428b351681 0x1a3c2e386fd0b1e 0x2c8a042c6a90636 0xa0c0f681e90e0e)) (q (w 0x5fc15382ab04d6 0x78c54581bf0472 0x117c34780850362 0x1aa40aa854909ba) (w 0x136431586550172 0x1ec40af8008810b 0x164c14182810556 0x136432081f10482))))) (q (q (q (q (w 0x21432a86a90172 0x170a004c78308be 0x5540be8a8b1142 0x190403c8218810b) (w 0x41c1b580b9010a 0x2c33a88a508f6 0x152418d80e90012 0x156c3c184d90c56)) (q (w 0x18ac29887fe8013 0xdbc1c586cc810b 0xa7c1da8b230286 0x8663478457059e) (w 0x1c403c836f0ce9 0x866120821904d7 0x21435486410fce 0xc6c3c184d90012))) (q (q (w 0x17405540858ab6 0x3446389770282 0x2774158891f0922 0x174053400d88ae) (w 0x146403584ef07c6 0x3449884930282 0x11ec1d3845713ba 0x156c0bc800b01fa)) (q (w 0x3a40048085114a 0x136431584d10636 0x156c21540098f06 0x24341400d81d2) (w 0x1ae30686428013 0x15b2042c60d0ca9 0x19d2053c35707c2 0x2b0c19840ab834e)))) (q (q (q (w 0xc3421d82e90672 0xb3e1dd81a786d6 0xeec0f88241008d 0xda448d40478e72) (w 0x22b439382e9061a 0x29c347856d076a 0xd5e2ad868e814f 0x29e0538675059e)) (q (w 0x1a3c1f681a70ce9 0x3bc0aa855b0fa2 0x1aa4053845d0d3e 0x2404286670caa) (w 0x1b243d38926810b 0xb6c053c5e30796 0x69e2b682c30c82 0x1904167c1f11581))) (q (q (w 0x2a7c3e842db8cea 0x69c320845d03e2 0x21432a86a905b6 0x199a042c0090cce) (w 0x124436340098012 0x81430d82b5057e 0x220d3c4570db6 0x122216dc0850ce6)) (q (w 0xd1c28f8571026e 0x10dc3818403080a 0xfb4347852b0a5a 0x8e42e3855b0d52) (w 0x137422f819d1516 0x3bc30641378cea 0x195416d81370d3e 0x4de0428009034e))))))) (q (q (q (q (q (q (w 0xba4186836901c1 0x15b44958727091e 0xce4367868e81c3 0x15b430b83b501c2) (w 0x2404286550ab6 0x1aa410c86408013 0x1a3c165864081c3 0x156c0cec6a907da)) (q (w 0x21400481370cea 0x21609f80e08013 0x2412004c0090d05 0x42a070c56d0faa) (w 0x13b209bc0e90ab6 0x156c45741a78902 0x2600480e90433 0xc40f181e50a49))) (q (q (w 0x22c28a41e586b6 0xb2e0eb82aa8117 0x26140c8c191029d 0xc3600482db8cce) (w 0x19121a3c0090d49 0x2a2a1c5c3b50ada 0xe2c40483cb8472 0x19242cd84cd0c56)) (q (w 0x129c3b243e18c9e 0x27c40c1803108ba 0x75c1e582aa87c7 0x18ac1f185b30913) (w 0x193c1f0859b099a 0xc344c280090c8e 0x22e018808a87c3 0x75c21080310b89)))) (q (q (q (w 0x5542db82390556 0x1a8c30684cd0c56 0xeec2b686748843 0x1246404848f876a) (w 0xf2c15581d70b76 0x253c03e89f28797 0x22c28a867500e2 0x133431583cb0062)) (q (w 0x2421086a50982 0xf2e1f0830d130a 0x16e40eb84e90b6d 0x1e2a1f0c1550cfa) (w 0x19d428a809900e2 0x18ac1f0808b0062 0x19f433b84c1099a 0x22e18680090796))) (q (q (w 0x18ac1f184890b8d 0x22c35284c1099a 0x15ba045c009061a 0x183415584db03a6) (w 0xa04018849d0b82 0x18ac150820f0506 0xfc11687d70b26 0x2422f863b0c9e)) (q (w 0x22c186831b130a 0xfc44048648807f 0xe02150c38b041f 0x8f4155438183e2) (w 0xaa414182810702 0x20221c0c45f03ae 0x16ec0dc80ab8156 0xe2e32b82cb0b62))))) (q (q (q (q (w 0xf2e2c584450c81 0x11c05488090c69 0xc432b83cb0cea 0x18ac15086a90716) (w 0x3a401f84c1099a 0x11e045830d130a 0x18cc0dc82410155 0x11c340867d0cee)) (q (w 0x22c18689850012 0x2ae0b18226808f 0xe2e2b682c308f9 0xf1c15b884f0ce9) (w 0x16cc1ac8031066a 0xfc414e862b0cfe 0x11c01f86a90c5a 0x1aa201fc30d0116))) (q (q (w 0x7c405543358cae 0x2ae2b6864107a2 0x2ac33a890d0c81 0x22c186803f066a) (w 0x19fc33e403f808e 0xf1c3348a628157 0x18ac05585b90062 0x19f43198241053a)) (q (w 0x11c01f86470d02 0xfe004830d0116 0xc4545824d0385 0x53c266862b02aa) (w 0x1a2407486ff08f6 0x1cec4864047821a 0x3a408380470c82 0x43433a89850012)))) (q (q (q (w 0x11e186803f0016 0x7b4045c07d0e6d 0xf8c22785a909fe 0x1304266862b0306) (w 0x261400480e90d4a 0x19d41b58047061a 0xe22055c03f0016 0x173c19ac03d0062)) (q (w 0x6c53143c78b66 0xc451243cb8c82 0x89431583cb06b2 0x1a942f283c70172) (w 0xdac055864100f2 0x3f44c2800901d2 0x41407f81090cea 0x11c186803f0016))) (q (q (w 0xb6419a85d48157 0x11c055867d085a 0xfc07e8105061a 0xfe4c2800901d2) (w 0x18ac0a788b70305 0x145431540478a02 0x89622b81828157 0x18ac57a82bd0aa9)) (q (w 0xcfc02386f1044a 0x183426580e90c92 0x89431540478996 0x1834266825d057b) (w 0x19d2023c0470c86 0x234438183b510a6 0x19dc21c86810cb2 0x9ac2824047808e)))))) (q (q (q (q (q (w 0xfc440e82d98de2 0x183401f86530c5a 0xfc1a380470996 0x50c432430d8012) (w 0xdbc366829f0756 0x1ac12e88b704d6 0x6e44048675076a 0x196c58b862f15ce)) (q (w 0xd1c023830d0cca 0x53a035c009007e 0x1a04319824105b2 0x24023806b055a) (w 0x53a023c347007e 0x4fc3788009051a 0xe22023c03f008e 0x53a035c38d044a))) (q (q (w 0x1ac1c682258a2e 0x1ae01f80090d4a 0xfc042826b808e 0x1bc400482a4810b) (w 0x114306428d810a 0x216042828d068e 0x24cc33a809909c1 0x19f409f84570cee)) (q (w 0x9d2146c6810482 0x214319828d0de2 0xfc004804704d6 0x21609f81c4808f) (w 0x190c083864f0996 0x11c01f80e90012 0x42c40e868884d7 0x42e08680e9027e)))) (q (q (q (w 0x217a13ac1550f2d 0x2413585470216 0x10aa085c047007e 0x2408582ad010a) (w 0x216023803f01d2 0x2604467806d0159 0x9d2036c3e508ae 0x1ac04240ad8062)) (q (w 0x1b40a189b080d7 0x68c266862b0d86 0x12dc37f86890e76 0x3f4004813f08f6) (w 0x43401f80e902f2 0x19d40358641010a 0xe9a036c0470016 0x434074868902de))) (q (q (w 0x1e52085c6f10c82 0x17740a7803d0062 0x3a40bc80fd07b6 0xc401e416f820a) (w 0x71603681c48347 0x1e541b281a30bb5 0x42c0b781c5098e 0x214035806d0de2)) (q (w 0x5e407e8009020a 0x2601f80e9008e 0x7a427683b5165d 0x1db4141828102ca) (w 0xa9c333868f0362 0x117c54582390d52 0xfe32a84dd0012 0x53c01f88bf0c55))))) (q (q (q (q (w 0x1ff42c7403f92ce 0x1c2c38c867500e2 0x19042e381f10482 0xfc32a86a90012) (w 0x150428040478cce 0x11e023868e80d7 0xa040ec815f0f61 0x90401d84dd0506)) (q (w 0x1ac32087ad01ae 0xfc02386550d52 0x259c412403b8cce 0x11e40e86a2807f) (w 0x1572036c2390b6d 0x60c315403b8076 0xec3d78008810b 0x190412085048217))) (q (q (w 0x1aa41dd831d029e 0xe5c33a810b0a36 0x1a3c2ae803b0012 0x17c3e9403b8cce) (w 0x17e0aa8737166a 0x1eaa085c8e70fb5 0xbdc2e986750776 0xec00486a90d1e)) (q (w 0x17e350805e82bf 0x4520b2c6110c9d 0x57c02f862b071a 0x190202fc0090076) (w 0x243433a415f81ae 0xffc1b484be82df 0x19d405885f90186 0x7c43ee8401050a)))) (q (q (q (w 0x2cac329863f0d1a 0x28433a41a385ee 0x1f6c17b8401050a 0x1f74142816e8363) (w 0x6c432486350e76 0xec17b805f0346 0xc943e9405f8012 0x2401d805f06fe)) (q (w 0x17e03f874a8077 0x19d40b7c3bb0f71 0x6c63b588108347 0x19920e2c55b0075) (w 0x642023cb2b008e 0x204433041918a82 0x24206876b0322 0xec0e2803f0fba))) (q (q (w 0x71401f41918012 0x6fc10185b683b3 0x223c0c18155094e 0x7642a08191038a) (w 0x129c036832883d3 0x19841c4818302aa 0x6440ec854103d2 0x1dac06b406d838a)) (q (w 0x64640e863a8307 0x1c40b183d10e95 0xec320824114c6 0x71402381d90012) (w 0x15040c841d980da 0x76433a803f059e 0x11e03681c5008e 0x11c3178ae71219))))))))) (q (q (q (q (q (q (q (q (w 0x7140ec8675007e 0x11e004862500da 0x1f743f987251229 0xec023806d85ee) (w 0xd54198403b8012 0x239c3ee4047857e 0xbf401d4191808e 0x16ac1e683da838b)) (q (w 0x7a61e685dc83b3 0x11341b083f306b9 0x1c4a101c40d07b2 0x3f40ec820303d2) (w 0x3fc2fd855b020a 0x2401d88dd01d2 0x17ec20687db038a 0x2401d81c501fe))) (q (q (w 0x7a620688f483b3 0xec07f81c50bf6 0x13cc01dc1d90012 0x7661d58b34838b) (w 0x80e01d87ff0389 0x386320824101c1 0x1a7a135c2a10c9d 0x8e4545828d81de)) (q (w 0x15340d387148543 0x1aa4150828d08ba 0x240e28657034f 0xa8601d82030d52) (w 0xa961dd83d50c81 0x38433a82a11222 0x69c22e86a90caa 0x2401d8203038a)))) (q (q (q (w 0x1a7426386a281c3 0x7161f982b4834f 0xdfc102808b0a65 0x18aa045ca8b0326) (w 0x269c4b8419384ea 0x1ffc01d80e48407 0x205408342758076 0x22c14642a181d2)) (q (w 0x384004803b0c32 0x20bc344408b84ea 0xed40978854851b 0x1daa097c56d06f2) (w 0x100412082a711ea 0x90409786750142 0x1aa404582750c82 0x26347800901c2))) (q (q (w 0x3f40f287790541 0x3a41d386ff0b6a 0x4342a2828d021a 0x22c0048107074e) (w 0x26074803b04ea 0x892045c1e902f1 0x2401d8af10ab6 0x386575885e8013)) (q (w 0x13ca097caeb0435 0xc2e341e98de6 0x24590847684eb 0x12c40bf8886851b) (w 0x216a150c58d05d2 0x5740e985c70062 0x14b41e185830272 0xa842028403090a))))) (q (q (q (q (w 0xa0414187ad038e 0x27432082410b26 0x1a6458584d70c56 0x259c004845b0d06) (w 0x195414684770d52 0x1f4c3b5867a8273 0xa9433a837b0682 0x195409c809d0c82)) (q (w 0x1a3c14680090d52 0x1a9426484768273 0x2c74279415d8d32 0x156c004813903a7) (w 0x4e443f814e8273 0x1a1209cc9670012 0x2741ab428d8ab6 0x1992152c6a90543))) (q (q (w 0xe0a167c0791086 0x231216cc5650b42 0x2af40a041f983f2 0x99c113430d92f6) (w 0x113c47b4267854e 0xa6433a82bb10de 0x1aa433382a10d4a 0x4e4004838d0d32)) (q (w 0xb1a14cc14f0f06 0x90445142c786f2 0x14c579826903da 0x80a18ec45915da) (w 0xf44364868f05ea 0x19d42f18419076a 0x99c038807900e6 0x195435486410482)))) (q (q (q (w 0x1e0c0a78299063a 0xb62101c1390012 0x51e14f814708ca 0xdf42838b410f9d) (w 0xbac0f6814700e2 0x9042a482ab038e 0xa0434c84d70c56 0x90458582a70506)) (q (w 0x132435282a10c82 0x67433a41478d32 0xa84341868f028e 0x1aa434c84c90d4a) (w 0x1a6426486a50ab6 0x2409c82030caa 0x1fcc068868e828f 0x1fec2fd80af0802))) (q (q (w 0xbdc328849b12e2 0x19d40b7835681a3 0x2c7426486a501a2 0x1aa40a386991642) (w 0x195410181390012 0x4e6108814081a3 0xc4026857f066d 0x2c7c31581e306b6)) (q (w 0x1aba018c4d7164e 0x1ac434941478ab6 0x156c2f88a7f007a 0x42407e80e911b2) (w 0x1a92084c14701fe 0x424264816f8ab6 0x344074853e833b 0x126423d86ff0062)))))) (q (q (q (q (q (w 0x2c07e800901d2 0x53a018c0d1021a 0x240188adb033a 0xbf4068403181a2) (w 0x6744b3808a833b 0x3440a780e90062 0xd6c29b862a8117 0x2c9c1848b1f09ae)) (q (w 0xf6a0cec4990dfe 0x132431086f31426 0x6740a381090ab6 0x3a408680310116) (w 0xaaa004c0d10012 0x24c321403183aa 0xc611e80308117 0xdbc02d837d0a11))) (q (q (w 0x52c315409388ae 0x15b41e4831881a3 0x196c265868881d3 0x51e39086648213) (w 0x18e20a5c81f0c85 0xb820cec635027e 0x1f4c41b810300ae 0x30c15f82dd008e)) (q (w 0x1a8417b80fd11ce 0x1a8c26586648207 0x3bc034877883ab 0x1a6034868681df) (w 0x12fa0f1c28b10c5 0x25c2101c3690802 0x84643882f10622 0xcfc47482bb0029)))) (q (q (q (w 0x10fa00ac3b9076e 0x15b435d423d95fe 0x28440744267876a 0xa2e44d85e281d3) (w 0xa662f183cf0d51 0x27d2096c0770259 0x44435c426784ce 0x55e0d681568223)) (q (w 0x18aa0c4c1890c55 0x6b401c418d831a 0x6fe0df862a8073 0x63a0f0c1e10c55) (w 0x554315418f835a 0xa860d6862082ab 0x18aa016c02d0c55 0xcc31541bb8376))) (q (q (w 0x5460a8862a8067 0x188a0efc1df0c55 0x12b431542bf835a 0xb763e1862a85b3) (w 0x1692170c7c50c55 0x6b444042eb835a 0xc663b0862a8623 0x18aa18ec74f0c55)) (q (w 0x6b412f43298d86 0xcc64c6862a84bf 0x18aa19ac9d10c55 0x27743154337911a) (w 0xd1e370862a8683 0x18aa1aac7530c55 0x1d94315435791be 0xd6e384862a86b3))))) (q (q (q (q (w 0x18aa1b0c6290c55 0x2964315436f94ae 0xcf619e862a8707 0x18aa1c4ca130c55) (w 0x2ae4315439792ba 0xeae0d68b12874f 0xef21e1c1ad1041 0x74431543bd835a)) (q (w 0xf1e377862a83a3 0x1caa1e4c1ad0b45 0x2a4c31543cb835a 0xf3e51e862a879b) (w 0x18aa1e8c96b0c55 0x1cf431543db8e1a 0xf8e450862a87c3 0x18aa1f9c71b0c55))) (q (q (w 0x6b40d244039356 0x101636c862a834b 0x18aa04bc0970c55 0x7d4315441994a6) (w 0x108642c862a83eb 0x18aa216c4410c55 0x25d431544398f7e 0x11064a6862a887f)) (q (w 0x18aa18fc31f0c55 0x1aac315444d950e 0x11f6424862a88cb 0x18aa244c8e10c55) (w 0x774315449989c6 0x126e292862a83bb 0x18aa00ec01d0c55 0x1474315417582ea)))) (q (q (q (w 0x12c60d6871c895b 0x18aa25bc75d0c55 0x1a4431544bf8f36 0x67e0cf862a8993) (w 0x18aa147c28f0c55 0x12ac31544db8d2a 0x5660d681588957 0x18aa270c59d0c55)) (q (w 0x1edc31542c98592 0x13a63fa862a89c7 0x18aa277c1ad0f29 0x6b409844ff910a) (w 0x70e0e1862a8263 0x18aa176c2ed0c55 0x6b433c42d385a6 0x3be0d680ee8a03))) (q (q (w 0x18aa0d6c30d0c55 0x76c315430d8b32 0x7960f2862a83b7 0x19d2056c0ad0c55) (w 0x25141de45158016 0x147607e80828a37 0x147e1de87f90dad 0x147c17b804711cd)) (q (w 0x147e0048614808f 0x16ca292c1210105 0x197c2fc4405880a 0x14ce37380d68a63) (w 0x178c04880d315bd 0x22f229bc0fd023a 0xd14242439d873a 0x171c286843b0a5a))))))) (q (q (q (q (q (q (w 0x149400887a51602 0x164c3b582830502 0x88c0448355015e 0x17ea140c6550482) (w 0x282141c2410cbe 0x178c03b895901c6 0x19d414180e38a4a 0x1a6432a80330502)) (q (w 0x32417f87328503 0xbfe04483550176 0xd1601980bf1431 0xa0c29281e30bc5) (w 0x1a6414082ff0cea 0x78e0a7851f0caa 0x1a62140c0c91431 0x78e0f1824b8496))) (q (q (w 0x25c217fc3450305 0x22409887fb06da 0x2b6c17f81a305ee 0x157428f81e312ce) (w 0x18c20d1c6d10263 0x22416341e38112 0x13c2163cadb12ce 0x12424081230356)) (q (w 0x10fc0ad852d009a 0x171c19c800f005a 0xb1c1f680030876 0x35a001c6990cce) (w 0x195400181490c0a 0x147c09881a30d32 0xe34782410aba 0x2acc3f6802f01e5)))) (q (q (q (w 0x178c0a7806709ae 0x147c0018537023a 0x1c41bf88da8093 0x90436a822903da) (w 0x2b6c2fd8149017e 0x14dc02489670d32 0x147c08b811d0bc6 0x34c08940038006)) (q (w 0x13607e80910093 0x19e1cf80bb0799 0x13607e804d01b6 0xe35480030d1d) (w 0xa8435781250105 0x147c0a7855b0306 0xb2c2e340bf8006 0x143a079cadb0712))) (q (q (w 0xbcc33a89a90886 0x27242f180f30cce 0x90456d89670d4a 0xa7435240f38ab6) (w 0x2fc34c80f30ab6 0x3b205fc51f0006 0x2fa079c3450712 0x45e375851f0a3a)) (q (w 0x178c07982f30ccd 0x45c34c8adb0e86 0x2fc28a80fd0006 0x3ce001855b0a3e) (w 0x146c56d411788de 0x47450e83f6823b 0x1a6435281490906 0x2fc28a82a1022e))))) (q (q (q (q (w 0x1aa4001855b01e6 0x1a4a05fc2970007 0x21fc05f40f38222 0x4462cd842a817f) (w 0x16cc08bc0bb09d1 0x47632485e9023e 0x3d4091c07b01b5 0x80c1fe4131879a)) (q (w 0x21820adc2f70fa6 0x1d0c06d839f005a 0x2bc44341a381fa 0x6ae30a868f02b6) (w 0xa2c292889f0bf5 0x1954347868306d6 0xc2ab80be8407 0x2fe1db81668007))) (q (q (w 0x9ac01982811309 0x119a0b3c03b0c02 0x9ae30986090776 0x19d413580330501) (w 0xa0617b87dd050a 0xed425684670c11 0x10d4340428b8ada 0x2ec2228354858f)) (q (w 0xb2e111852512a2 0xaa2163c2c70ced 0x6e42fc42f389be 0xb1c1b585f5113e) (w 0x245a163c6750a82 0xb2c16385ef0e9a 0x1504140867504d6 0x88c001803b02ce)))) (q (q (q (w 0x88c0b385410516 0x10120b3c0030076 0x83c11e84cf0e0a 0x1924045864f0ca6) (w 0x95c1fd408b8296 0x1bc0788acd0cea 0x2b1401680c90122 0x22c4c282ab03ae)) (q (w 0x19241f8864f0c02 0xec129408b8076 0x13020ebc5410006 0x88c04581d700de) (w 0x1af2107c00302ce 0x10ec0848afd0996 0x42400885950f0a 0x8f405a85fa847b))) (q (q (w 0x75c037820f055a 0x88c00181670116 0x59c1c3808a816b 0x1a920ebc0030446) (w 0x75c08481d50372 0x59c04585410cea 0x22e05a82230006 0x2d6001803b0c29)) (q (w 0xb6a0b3c217029d 0xc1c580b500de 0x49421741b98116 0x83e12086b283af) (w 0x75410784cb0a65 0x1742036c06d03ae 0x29220a3c14709fa 0x51c26585dd10f2)))))) (q (q (q (q (q (w 0x754156836b01a6 0xe1c11181250106 0x34c141853081a7 0x49612086a881a7) (w 0x19541c3806d01a6 0x19d40458003016a 0x40c3ed406d8372 0x34e04781088117)) (q (w 0x3f405a8083007d 0x20c10b838700da 0xfe03680fd016a 0x1a3c3c284ad0df9) (w 0x66414c406d8022 0xc0c1806d0cea 0x1b635480b50caa 0x40e0898091073d))) (q (q (w 0x13605a804d00d9 0xfe026855b007d 0x15041558aa50895 0xfa026c03f0482) (w 0x33c1c3406d82ca 0xfe01f896700da 0x13632a804d0d51 0x41c324808f08ed)) (q (w 0x1854047868e80db 0xec026806d070e 0xfe01f855b0006 0x1361d182b713d9) (w 0x6ec036c97d12ad 0x14644e2805d01f6 0xc941e08141097e 0x115c1a0833d0f96)))) (q (q (q (w 0x15741e0813e816b 0x169a05ac457016a 0x1f2c33a845705ce 0xc01f803b0c2a) (w 0xee354868f0482 0xc01d8625027d 0x5ac0a0403b807e 0x51e047814e807f)) (q (w 0xb5a0b2c2970075 0x15b40844183876a 0xec001816507ae 0x19240f8830f0bae) (w 0x111c02f87e88373 0x5940a5806f0e7e 0xc01d88eb10ea 0xbdc0c784ae83ab))) (q (q (w 0x10a43b582f2831f 0x1804083815b0186 0x3241aa420f8c92 0x22e04585b4847b) (w 0x100411e820f0356 0x5fc3ee86a50d42 0xec00c82f7095e 0x6ae33a82170006)) (q (w 0x5940d5818f1591 0x155c26281d5031f 0xa140c741ab8076 0xc0d582f50fba) (w 0x64225882483ab 0xf5c02f42578076 0x1cfc22387e900bf 0xec12b806f0296))))) (q (q (q (q (w 0x79c0ea818f0006 0x52e01d85570356 0x18543418b0b1305 0x80c33a803b0032) (w 0x1a0a0c7c14b0cea 0x7c433a81ab93c2 0xba40c741d5889e 0x41e08e8106831f)) (q (w 0x63c25481d50ca9 0xc01d801910ea 0x59208ec4c50296 0x47608e814b842e) (w 0x15b439386270371 0xe042e3418f8006 0x1484001849d0d4a 0xca432a803b0032))) (q (q (w 0x149408941b9823a 0xca40dc86ff01b6 0x43439f411d823a 0x53a084c1110212) (w 0x52a069c10901a6 0x33c0b24109823a 0xec2ab81090223 0x64107814e8213)) (q (w 0x2c42fd411d8076 0x1a3c30a815b0186 0x1a94200811d03e2 0x21d41f087dd0cea) (w 0xc17b84bd154e 0x4240c4803b0032 0xcac0c786148163 0x3a443a89270066)))) (q (q (q (w 0x30e01d80030586 0x15cc1f783b90b01 0xdac22980b90152 0x7c434181ab0c2a) (w 0x195424e867508be 0xec00c80b10186 0x19d4101868f0006 0x155c08880b10186)) (q (w 0xec00c81670076 0x882054c03b0aae 0x47c086810b0f22 0x2c618d86490bd2) (w 0x16d2045c1a30115 0x640a386ff008e 0xec04580b103e2 0x105a023c0030152))) (q (q (w 0x1e7434440b98966 0x155c058808b008e 0x11e054803b0006 0x6421e81a3115d) (w 0x155c02380a90076 0x13e40e040478076 0x22e0c486ff05da 0x22e045808f070d)) (q (w 0x13e403c829b0379 0x145437f82ed0c12 0x22c04181070312 0x424001810703e2) (w 0x442041c0a901fa 0x20e01d80830aae 0xc01d801901a5 0x155c04180470152)))))))) (q (q (q (q (q (q (q (w 0x11e01d85590076 0xad4041c3771241 0x20ac16c82b48117 0x115c47683970106) (w 0xec00c81150107 0x155c0a58003008e 0x12406d40038076 0x11e016803b81fa)) (q (w 0x3e403883210919 0x12607e8003008e 0x23e0018af10449 0x178a054c00301c9) (w 0x2c72058c5c70232 0xa4a061c0a90006 0x12412087a10122 0xcc07186748093))) (q (q (w 0x1aa430a84ad0506 0x30c001868f0ffe 0x30e32a80090152 0x30c069c4d30d3d) (w 0x1da2061c0a90006 0x3f437f85b503ca 0x30c077804901de 0x2a404780030446)) (q (w 0x155c047855b0012 0x2ce41d84003811e 0x1260018641071a 0x25b4047c8950921) (w 0x17fc30786130c12 0x2a602480090006 0x2aa061c0030c81 0xcc06180ab810e)))) (q (q (q (w 0x1902054c0490152 0x23c30440e3857a 0x17fc3078aef0c26 0x2402480a901c6) (w 0x64c06140098006 0x2a407180090066 0xa5c004c0030092 0x21c11e404990fe)) (q (w 0x195443f84a0811f 0x66c12788928153 0x55418683591076 0x62439681be81c7) (w 0x93c30a81550282 0x30c18688930472 0x11e2072c0090092 0x554072845d01a2))) (q (q (w 0x34600480490186 0x34401980e30185 0x892068c0090092 0x2406880830032) (w 0x7dc0d640098092 0x6637f847b09f2 0x64024c0471459 0xc004864101fa)) (q (w 0x20e4fe868a8033 0x190400c86f30c31 0x93444940198006 0x1bfc23d84f9035a) (w 0x1bfa024c0fd0092 0xc3208049015a 0x2b4023848c815b 0x190400c81550092))))) (q (q (q (q (w 0x147a004c0030012 0x11e00480198ab2 0x1fda024c6190185 0x1582056c7e30696) (w 0x18405686751226 0x23c1c68049083e 0xd5405780090066 0x2b602380c3010e)) (q (w 0x184405816b0271 0x2b42ac83571312 0xcc043835513ae 0x2600480c3008e) (w 0x11c030c0330155 0x1a3a004c0c30012 0x156c061804781d6 0x242ab80090157))) (q (q (w 0x30c030851e815b 0x260048557015a 0x24061838d08dd 0x1a5c04e828c80c3) (w 0x2402484d7015b 0x1842024c0c300c2 0x2cd2030c0030c7a 0x32427d87d308ea)) (q (w 0xef417b808706a6 0x34628f80490012 0x28bc2e387e10bc5 0x283c4e980bb0c06) (w 0x34428f80090d06 0x15740618049091e 0xea2068c6a90d1e 0x1a7a071c37f0492)))) (q (q (q (w 0x34400480e58b22 0x258a068c0c3071a 0xc068800900c2 0x184280819c80c3) (w 0x1240048003093a 0x18e2024c0d10866 0xc31680491036 0x45400440498012)) (q (w 0x156c0248009871a 0x2044a3404981a2 0x288407e8113073e 0x24320406181fa) (w 0x1842ad80098006 0x147c02480030c82 0x1242ab80088093 0x2410b82968013))) (q (q (w 0x20421040499672 0x126024868e80c3 0x190c32587670b65 0x122068c0090ca6) (w 0xc0438840198032 0x30a074c6130202 0x640ae80ef81c6 0x2a605480490ab2)) (q (w 0x6c207cc12b1635 0x147c06180a90c3e 0x1242ac86a50092 0x53c06484c28093) (w 0x3f459c83c3079a 0xc02486410a3e 0x250a054c0090d5e 0x36c2098595109a)))))) (q (q (q (q (q (w 0x145407e8009075a 0x2a400180490c82 0x21c1ad40a98a3e 0x190428f80a9020f) (w 0x147c07e83c30006 0x2a602480030c82 0x1abc4b3844b01a1 0x1e0a054c0a90012)) (q (w 0x190428f80a901c6 0x2a600486af0006 0x19a05dc0bb073d 0x6d2030c0fd00c2) (w 0x8c4e38143039e 0xc32080fd1286 0xe7c02480091592 0x190428f860300c2))) (q (q (w 0x4fa030c0030092 0x41c56480f908ee 0x190428f80a900c2 0x41a033c0090006) (w 0x19c3788009087a 0xc320806101f2 0x288408940618a3e 0x3f40aa89c680cf)) (q (w 0x3f401c894281a3 0x147c05480d10012 0x18402480030c82 0x1a9402480610162) (w 0x2a612a8a2a80c3 0x3f40548603073d 0xc32080fd00ce 0x12403080190ab2)))) (q (q (q (w 0x147a024c55b0033 0x2c82030c0190aae 0x19e4b3814f0012 0x5041ff84a703a1) (w 0x3241698b35069e 0x24244808700de 0x1be0aa80610032 0x39c04fc09f04c1)) (q (w 0x2341b782d3138e 0x1bc22e8869069e 0x18400480c302aa 0x101a037c01900ce) (w 0x18cc2e685e7078a 0x10fc0aa86350c7e 0xc0168091022e 0xb12048c0610032))) (q (q (w 0x13c41b3884107ce 0x124c12888690946 0x50421681d10632 0x224c04382d3166a) (w 0x18400c80090912 0x27c4e340a982aa 0xdbc0ec83af05a6 0x21a423f834f011a)) (q (w 0x30c0aa80a908ba 0x184004806f0122 0x53a033c01900ce 0x19c4b38009117e) (w 0x1902033c0190ab6 0x3f403080031442 0x1bc081806080df 0x1be03380190ab6))))) (q (q (q (q (w 0x1bc030800902b1 0x1f32001c0030c82 0x19c00485e900d6 0x155c024800300de) (w 0x2ac00c40038032 0x18400180ee8093 0x124271806080cf 0x1e0a001c0c30006)) (q (w 0x2400188bf00ce 0x2613a86988007 0xe00c85570005 0x116c226401984c6) (w 0xbdc47240498006 0x1f5c14a40618006 0x116c03040678006 0x1ae00182f70736))) (q (q (w 0x334037c4410005 0x1a72024c0030092 0xba4200853d0142 0xc4ea80630f82) (w 0x24602481e8811b 0x27e001870104f9 0xa054c4510d31 0xa1c00140ab83f6)) (q (w 0x30e0c580028163 0xa064c18d0005 0x33400140d1840e 0x3160628002819b) (w 0xa065c0cb0005 0x9bc00140e384e6 0x2f605e800281cf 0xa063c0c70005)))) (q (q (q (w 0x9dc00140c18182 0x3e613d800281df 0xa081c2790005 0x640c2410784fa) (w 0x42e0c380028213 0xa088c2010005 0xa24001411784da 0x47613880028233)) (q (w 0xa08fc7450005 0x211c0014139906a 0x52e4138002828f 0xa0adc2eb0005) (w 0xc74001415d8622 0x5ae3e0800282cb 0xa0c2c8b50005 0x23fc00141878aea))) (q (q (w 0x62e48180028313 0xa0c6c019139d 0x2424001418f936a 0x66e19b80028327) (w 0xa0cec3470005 0x23bc00141a38486 0x6b64db80028357 0xa0d8c78d0005)) (q (w 0x24f400141b5933a 0x6f647180028373 0x4a0e0c9d50005 0x252400140138032) (w 0x7561c1800283a3 0xa0ecc3170005 0xe9c00141e78846 0x7c61d5800283d3))))))) (q (q (q (q (q (q (w 0xa0fbc7750005 0x2ccc00141fb894a 0x80e52780028403 0xa103c93f0005) (w 0x2ab4001420f878e 0x8861e48002842f 0xa11ec3cb0005 0xf3c00142439482)) (q (w 0x9361e880028493 0xa0bdc17b0005 0x102c001425187b6 0x98e572800284af) (w 0xa135c8fb0005 0x1afc00141a5834a 0x9be14a800284db 0xa00fc01f0005))) (q (q (w 0x14e400141f583ea 0xd601a800284e3 0xa139c4490005 0x83400142758836) (w 0x1060208002841b 0xa13bc6cb0005 0x8dc001427990d6 0x9ee3268002846f)) (q (w 0xa13ec6070005 0x11940014281889a 0xa164c380028507 0xa143c8770005) (w 0x2584001428988fa 0xa364c980028517 0x5a2149c8910005 0x77400141698032)))) (q (q (q (w 0x196032800283bb 0xa00ec01d0005 0x84001417582ea 0xa5629a80028043) (w 0xa14bc4b70005 0x13240014299860e 0xa3e14780028537 0xa156c46d0005)) (q (w 0xbbc00142bd89b6 0xb2e3368002858f 0xa164c2c90005 0x13fc001417782ee) (w 0xb5e1a6800285a7 0x12001c6ed0005 0xb840a040058032 0x62a0d1c1a30033))) (q (q (w 0x34402942d988b2 0x24402486f3029e 0x2bac10280528123 0xb9e066810685c3) (w 0xeec30982cf0d2d 0x37e33a80df0e72 0x324167cb1d029d 0x1a5a175c0c900a6)) (q (w 0x100421b83bb011a 0x11cc33a806302d6 0x7040b5880d07ea 0x38c0bf805b00c6) (w 0x32457582eb022e 0x13a046c2eb01a2 0x13e14880dd01b2 0x13c1af840f0505))))) (q (q (q (q (w 0x5040b581bf02da 0xa2c01b8063085a 0xb9c06682c7049a 0x1ac046809103ba) (w 0x37606882e6809f 0x23406e804f03a5 0x3e007849a809f 0x199a027c8af009d)) (q (w 0x242004c68f0012 0xc22027c04f0aae 0x7c27984b9013a 0x13c14d85570636) (w 0xb840a7408d8122 0x37614d81810123 0x1302027c04f011a 0xa04027808d8de6))) (q (q (w 0xa043aa416b88b6 0xa6e2a1875483bb 0x1354137c24104dd 0x34407742e7829e) (w 0x171c2a8834885d7 0x772176c4f90182 0xaf20eec98508b6 0x3240c286a505da)) (q (w 0x13c14d816b009e 0xbb635784c082d7 0x1bc02cc05910f5 0xbb6027816b05da) (w 0x5632c801511a1 0x199c47483eb1115 0x53c3528699002a 0x1abc02782ed0cea)))) (q (q (q (w 0x1baa00ac49d02d6 0x13c0b580150a86 0x563478615021a 0x155c354826f0c81) (w 0xf7c37f410d802a 0x560648015021a 0x1ba0b5c45b0335 0x5ac08685b50182)) (q (w 0x50200ac04f002a 0x150c167410d83b2 0x56027801504df 0x52167c181071d) (w 0x1440a74047808e 0x2342ab828085db 0x13e40f442ef88b6 0x11c2ab82ee85e7))) (q (q (w 0x93c2db4047809e 0xc3408581bb0282 0x540238176809f 0x3d406c8282802b) (w 0x934031805b0dee 0x74c065825102f6 0xaf2023c01508b6 0xd820e9c16b0066)) (q (w 0x6042604283803a 0x5402381d30506 0x116441881f2808f 0x11c00a80cb00de) (w 0xaf6063806e83e7 0xa0c023c047002a 0x11c10d801503e6 0x11e02381f30a86)))))) (q (q (q (w 0x3720f9c2930319 0x23e0238015011e 0x19ac0c6846306a9 0xc6c00f80eb0cee) (w 0x148c23440dd803a 0xa14228836b1106 0x19dc02884590d0e 0x14633586850576)) (q (w 0x196c028818d03f5 0x374075868d163e 0x11c00a801d011e 0x19bc3d1811a808f) (w 0x1bca028c675090e 0x25bc28480510aae 0x14bc02d817f0dba 0x1ac22c8047003a))) (q (w 0xcc2c282e900e2 0x54065835500ba 0x9442ab8a3080a3 0x11c064806f08b6) (w 0x86c047c0150196 0x14604786dd00a2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12617769074),(2,299610809315747334515996196889),(3,123709756686493),(4,8486511197884494512160),(5,1761313),(6,1085487363003785247),(7,72846414640353093813936174),(8,118208171581585),(9,90069032322394041551781926),(10,126458870874158),(12,810742502336348206),(13,9150404802563201769505),(14,14429708334),(15,12281856078),(16,8523359626942741372974),(19,4169428079254035488785),(20,4464630028179209642006),(22,87420906364974),(24,62126098292768),(25,113810124955694),(26,100615649935474),(28,113259362508847),(29,123155973799969),(30,68009715026031669142495374),(31,101716906573991),(32,53801737380843322580664351),(33,1013422076948824097),(34,15704399983),(35,136354878717998),(36,1080993118622015534),(37,1117009268505239666),(38,69823804830769668088520726),(39,1121496924005982254),(40,69521499755574579886932000),(41,15704932475),(44,1035946125620895858),(47,136903896260761),(48,129207314800754),(50,118208171556978),(51,74962256311708364923322400),(52,128657893703713),(53,1058472370967797806),(54,71032915316054894205812850),(55,129202951962670),(65,8634112174271495790734),(66,9150666051479267631150),(69,1121520565721038962),(70,1080992568866193523),(72,15704973422),(73,129208120172658),(74,644071375254192175),(75,1085494515199189038),(76,9150593986729276547159),(77,544983388365709337),(78,126456119107681),(79,1053962723153756314),(80,544988887400505376),(82,10200817695),(83,72846451578895381797847064),(84,126451555590243),(85,1482931),(86,1117025214175567974),(88,12685058205),(89,36876480663764342361284637),(90,9150643533476633919534),(91,1035946125620879474),(92,4807228215831087528949466194640940),(93,1008893738108518433),(94,10671595675),(95,33853797202363193859080249),(96,1286299),(97,15772000427),(98,14698127515),(99,1302683),(100,15771983918),(101,14698143899),(102,1794203),(103,16107036719),(104,1466482),(105,15704383535),(106,819702966440738847),(107,66524480462880),(109,123155504037921),(111,5030607101831427572789742788157522),(112,131957100494963),(113,12013887643),(114,15704473647),(115,12685041819),(116,74959230671843573730304030),(117,136354878382177),(118,85772108693537),(119,12617924778),(120,120410684514446),(121,4868347819558284452949548262154287),(124,12617859226),(128,1116979579207491614),(129,12617924762),(131,11946770586),(132,1342130966025822218),(133,11611234350),(134,11544101021),(135,67623656366105),(136,1499315),(137,123155772473377),(138,16107126831),(139,12685041835),(140,12684992669),(142,12684976283),(143,10738720921),(145,1008893737840017441),(146,16643465271),(150,8633630235776529129497),(151,128658297176179),(152,8264862008383767953441),(155,1085480765128712223),(156,15100797081),(159,1058472921126355058),(162,33248670020594948546748430),(163,8670992152169519923359),(165,100616455241842),(167,999534),(168,127004935774254),(170,127005875298350),(171,100066833784879),(172,927842139223859247),(173,15705202735),(174,8486331036854419079215),(175,100063678791712),(177,83566574952471),(178,129758144315438),(179,16107815034),(180,1342132619454013450),(181,8671005662418377269294),(183,1843312),(186,8523215511754665517102),(187,1499250),(188,10604478497),(189,129204562903086),(190,8892371075658583056529),(192,128658297176175),(193,65894463875667281285144646),(194,11409768562),(195,1540266),(196,136904365744242),(197,15168397426),(199,10671562894),(200,8523382164185217736849),(201,12617728114),(204,10671595673),(205,1058470171877425198),(206,129203757498414),(207,1085494515131858990),(209,810741401750978606),(210,128657558978607),(211,1117024664687673455),(212,130307833036989),(213,12282282134),(214,14429716639),(216,12416622746),(217,4058499894839557218318),(218,12617728151),(219,495421800352890894),(220,103366375325810),(221,94019452526638),(222,101167352037490),(223,96768433111086),(224,14698496188),(225,833264898251276334),(226,120410215088285),(228,289711822990003856170797113391),(229,195166803992623),(232,124257230577778),(233,71032878386518155403878446),(234,101716369686574),(235,123709756268701),(236,1482909),(237,8671005642624953622574),(238,1080990369036787758),(239,97318121644078),(240,132503030800430),(241,986406526565695602),(242,596757828733772537927501488174),(243,129207314604146),(244,95117487751214),(245,8634116675671562698867),(248,126458267099183),(249,123155973890081),(250,8892154900677513232430),(251,14429913271),(252,824258247879999602),(253,129204898447406),(254,15704957051),(255,12148170866),(256,10671562897),(257,12617965722),(258,12282388594),(259,12617752690),(260,391843407506751519),(262,6567594895120328294414),(263,846769099258085422),(264,8523382168583600185458),(265,132503030833198),(266,1117016966630621298),(267,98967993155738),(268,16174530593),(272,128654807089199),(274,16108044410),(275,30790016974870),(276,30790016876566),(277,30239925518358),(278,5030631855493097577071490311127071),(279,7181393999),(283,1049439330035351702),(286,128653196148783),(289,120960977551517),(290,1121523314097201198),(292,15772123182),(293,15436038191),(294,129205233991726),(296,1058470168857100334),(297,1080977170870779934),(299,120409141018783),(300,36574175471421786570547247),(301,1116996623853338792),(302,131957100494959),(303,8523413693780991590447),(305,12684951709),(306,1085484072322023622),(307,9150593980686123450457),(308,124259512541298),(309,103366375194738),(310,1540247),(311,15705358554),(312,101716369662106),(313,132506923581613),(314,100617461899414),(315,1040440377856041074),(316,16376356978),(317,1022417732069671027),(318,14698340522),(320,131957167767598),(323,16644849778),(324,1040432131183296558),(325,12148097178),(326,120408470012063),(327,756691059396722734),(330,1058466873409642653),(331,1017927323494539310),(332,1080993118688264238),(333,131957100691674),(334,544997681010171936),(335,252231818252902422),(336,131956831281199),(338,136355616964791),(339,4026990624),(340,4026925088),(341,3758489632),(342,100616723734642),(348,436896997912944662),(350,129203287506990),(351,131957099716655),(352,8523382168583801094294),(355,129202952192046),(356,71032435610610043953504302),(357,15772000413),(358,1013396787777970206),(359,128658297274574),(360,1121496924475826326),(361,1080977167917899822),(363,103366442541170),(364,128658297282674),(365,131956026753139),(366,103915459821614),(368,15704973435),(369,10201341985),(370,55616786528941771532173456),(371,594282251735206887532498632736),(373,12617859186),(374,128657491681390),(377,113811064496174),(380,37178933583186820344504342),(381,1053962723422486682),(382,15032655903),(385,113252852031503),(389,15704932462),(391,30239925461017),(393,8302021240248908120221),(394,62125561430054),(396,1085494517078237230),(399,1040432129639333934),(401,495439944778072078),(403,14429413491),(408,1040428282355720238),(409,463901551636111382),(410,101716235460654),(414,1085494518957285422),(417,136903292002418),(420,508960090381090833),(424,86871888756769),(426,932332544376094766),(428,1040432130646196270),(430,123709286916241),(433,53330072436767),(434,1053929183887835169),(441,120410819158130),(444,120410953375858),(446,14430134386),(450,8188182575),(453,1058472921126330575),(455,15705260142),(457,136355885293757),(458,1080992565644091446),(460,37178933583177474428526617),(462,7933032308978427805810),(463,123155772538913),(464,48384350765078),(465,48384350666774),(466,14429347950),(486,720663361889640494),(489,1022373744959938598),(490,4464630028179209642015),(492,123709622419609),(494,36876296263881448235851818),(497,571992983282032842037309366318),(498,1058472920589369458),(500,1085497268139065425),(502,136354475982937),(505,932333094467485742),(508,542281209871246917803211751438),(513,8486322025807008301102),(522,74961444114485487694438422),(523,2434168960136523942336522487201836),(524,1040432681274720302),(530,67077592064031),(531,1117016964482875506),(532,53332488618016),(536,8302021208909202776206),(539,53332488683552),(540,1040455770146414638),(541,53332220182560),(542,131955220758575),(555,129208120270962),(557,15436898419),(558,15705333875),(560,14161477815),(567,131956831371311),(573,123155906756641),(581,36271648864101102483046444),(586,74962256181103973447884832),(588,1040424433326628910),(591,100615985512481),(597,8671005642625155178542),(600,71032915266509249379713071),(608,14630674542),(624,72846414752957380297039918),(625,1040432129907769390),(626,8302025743848803926161),(627,4169432588351221137455),(629,963870386419859479),(630,9150593984532333789240),(631,8855450585151161884719),(633,15704416366),(636,113809185431598),(641,134155586912370),(642,69820004526785198222139414),(643,134154512908402),(645,1080993118353334442),(648,103916131229862),(649,3209981193745552646175),(650,704545),(651,16108044399),(673,15705260155),(679,16106528815),(680,119857237205085),(689,213308745809960),(694,127008090284239),(695,218256548134952),(699,3186983),(700,3186987),(701,1080993118353580239),(707,508960089509019662),(712,8188157999),(714,1080987069696835665),(724,86871620321313),(725,927828394321231905),(727,1058469622188728479),(730,123155906789409),(731,12349530278),(745,8892389116448727556303),(763,128656685875247),(776,8188207151),(780,13893034094),(781,124259109585010),(782,8486511180284925698087),(814,131945153814560),(824,10469253151),(837,1053962173465280654),(845,62126433886240),(848,129207314800791),(854,131953543487632),(858,1085496716369961130),(859,30789479956497),(864,1058459725644046478),(866,684609269458657312),(867,1058473471284658290),(868,119311441690777),(873,1080963976328511545),(877,1085496717980852429),(878,1917051),(882,1053962723153625202),(889,131957100691567),(890,1008892088773951521),(891,120960977617055),(892,1040440377856114857),(894,9150512885655724105760),(895,123155906691105),(899,118209782366374),(901,391843957598208031),(903,33853797224871843798065199),(907,32988570320927),(911,945869731537051763),(920,72543814246064361359130671),(922,164380478373928),(928,299615343304286898369721671727),(936,932343539492151411),(938,131957100691578),(939,1062978720179241074),(941,1058472920119394418),(943,4501523518525920698394),(950,30789547065375),(951,4058499894839288782862),(952,4464575989931483717654),(957,129206173802669),(959,4442229025608296464807049447227434),(960,36574212396444478840692774),(962,118208171581593),(967,16375799922),(969,1117021357562339383),(972,684600475513389088),(975,72544220164525770350887084),(980,118208171557006),(985,8855473083357954695207),(986,120410617757855),(989,463901001410535438),(995,1117021364273741935),(997,1058472920454783090),(1000,1040455773166624934),(1001,1058466323049865370),(1004,131951059410991),(1005,129207382008015),(1007,1080950781651591198),(1016,9150404802556759113758),(1023,15705161839),(1025,4464575984431777832985),(1026,66196436950026726450782222),(1030,120410617782426),(1031,8265069173412978876431),(1033,1013431422864801934),(1036,8855364983772758269967),(1041,136355885252797),(1044,12684034080),(1046,508967234186854414),(1048,1017933926604423282),(1053,96768164479022),(1056,127007620407462),(1066,1040449725517127830),(1067,67075511279647),(1070,126456051392551),(1071,131957100494970),(1075,436899197539835933),(1076,1085494518957400233),(1081,98410049232918),(1085,1035946125620854898),(1100,30239791251481),(1109,711647911263723535),(1111,15033679905),(1112,534850550051423518200377278608),(1116,136899802136609),(1119,13825335343),(1125,990907377279524979),(1132,1035907085977788447),(1134,129207717552333),(1142,1121523315976560841),(1144,134704403030131),(1148,98416962257038),(1152,932332544577454225),(1155,134705007009907),(1159,4169459582458443063310),(1174,1117015867454570701),(1175,508936997617000473),(1176,71032952232058840738758770),(1178,127008023109787),(1179,544983387358937119),(1192,136351656902713),(1202,1040448076048335047),(1209,124807925784691),(1215,1053962723153674399),(1218,14630740083),(1221,119854485848111),(1223,136354475475033),(1229,103915862761628),(1240,391843957598109727),(1245,100615985512590),(1250,1040455773099507878),(1257,123159933321309),(1266,1085496716705767622),(1270,1040455772025569327),(1274,1117015867252736089),(1285,495422350444281870),(1286,62126165450784),(1287,436899747497443360),(1292,1058466322848104590),(1294,126457662332999),(1295,103916131229846),(1305,120408805466254),(1326,128658296397871),(1331,544965794635972625),(1339,355810761995763743),(1341,128656685785135),(1343,1035914785915191329),(1345,463918595744325646),(1365,3837386685927263756335),(1369,126457662529583),(1380,131955220668463),(1385,770176012641493006),(1390,3800385093794521276447),(1392,544992736026746935),(1395,1117005969499996217),(1397,15704481907),(1425,123159664599129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a3a047c6dd029d 0xb1c041405180a2 0x1ba041c01d0066 0x20c167808302d6) (w 0x540638051002a 0x14407e813080a3 0x14600a80c7002a 0xa3206ec04f1465)) (q (w 0xd5206ec0dd0222 0x46e00a8051010e 0x60406e81fb05d9 0x5402381fb0236) (w 0x5600a80c700a2 0x54023c55b0ea9 0x14622d829700d6 0x37602880c9025d))) (q (q (w 0x9441488063000d 0x27c1458187020e 0x14422d801501ba 0x7b4054877e80a3) (w 0x1aa40af827f0206 0xfea054caeb0d3e 0xb6206ec40906e6 0x1bc22c406b80d6)) (q (w 0x5406e8379042a 0x4be14581a28237 0xda430a8a1d01a9 0x144035811b0cea) (w 0x3740c988230a06 0x1440378459002a 0x45e08b830a80a3 0xa0208dc1810615)))) (q (q (q (w 0x772098c45b0ab6 0x1bc00a855b00a2 0x542ad80510536 0x520b5c0cd00a3) (w 0x156c046418d8262 0x2360b58015031a 0x5b60b9816d037d 0x68406086ad0521)) (q (w 0x50c0ce81bf09f2 0x1a64352848308d6 0x1aa402882e70a92 0x61c140844f0192) (w 0x5ce00a855b0192 0x14407180530ea9 0x67600a855b02e6 0x14417580e70615))) (q (q (w 0x5cc379819d011a 0x502073c0150ab6 0x1420b9c1db03be 0x166073808d00b2) (w 0x100c060813d0521 0x67606484ab0492 0x1c2c2e3802715cd 0x3bc0f681ff02e6)) (q (w 0x32434c82a904fe 0x1fc40e380670cea 0x1640ce81c70c82 0x156c073808d00a2) (w 0x5ac1c74027802a 0x9e07380270302 0x334126855b0a15 0x146064801508b6))))) (q (q (q (q (w 0x5e202cc18d00dd 0x16401380678182 0x10c02e8006804f 0x9c22c82868087) (w 0x9e00a8559011a 0x32c019843106a9 0x156c37980a880b3 0x14402c809f02fe)) (q (w 0x14601380150196 0x1444c281d3008d 0x178a023c027002a 0x4a43548a1d0136) (w 0x1ac037864112fe 0x7433a80150196 0x20a028c047004e 0x1660288027018e))) (q (q (w 0x11e02382bd004d 0x11c0c08051071d 0x5ec08d404780b2 0x9c1f980f500b6) (w 0x9c063804701fa 0x7a013c0150ab2 0x9c00a831b0262 0x66c22d8176808f)) (q (w 0x156c02380270092 0x2440134047802a 0x542ad80470de6 0x9e0bd830a802b) (w 0x69c12088290205 0x9e0bd8027072a 0xd942ed84f90079 0x53c30a84c7020a)))) (q (q (q (w 0x1a9401380fd02f2 0x9e0bd80530aba 0x5ec013825d0615 0x145c06484f2804f) (w 0x28c2d440478192 0x9c02380d08093 0x9fc0af86a880a3 0xcc2035c24d00b3)) (q (w 0x35c1ca406f83be 0x1aa407c827f029e 0x1ae0358aeb00a2 0x50427c811906a1) (w 0x1ac07c828b025e 0xb2c338408380a2 0x38414581410c2a 0x20e03580510106))) (q (q (w 0x77c02a805b0091 0x20c198833502da 0x9c00a806b01fa 0x9e028818500a2) (w 0x12613f80d70d51 0xb0c3e881bb0d15 0x16408140518192 0x5419e81410156)) (q (w 0x32422e810b004e 0x35c3e3814e80ab 0x1ffc212868e80d7 0x32041caeb0c2a) (w 0xcf4086408d845e 0x117402a855b0b6a 0x9c00a80c90216 0x156c2da815e80ab)))))) (q (q (q (q (q (w 0xa2c13f81410596 0x9c04b86a9049a 0x3e2048c055002a 0x23202cc05500b2) (w 0x18540f28137013e 0x156c03485b50dfe 0x154048805901fa 0xe4c2834055804e)) (q (w 0xe8202cc37d0ada 0xda417284eb04ce 0x87409985070f1e 0x50412d828f043e) (w 0x352046c6750216 0xacc411850706d2 0xc6415b832d09c2 0x117c046819f0926))) (q (q (w 0x42c064800f0ab6 0x34430a80590cea 0x9c00a80550326 0x1660358640801f) (w 0x162035c1a909e1 0x324029810304fe 0xf74006400f801e 0x4dc372844f09a2)) (q (w 0x2c430a81e5084e 0x3f40bc80690dfe 0x3440298103001e 0x1542ad817f0192) (w 0x3602a8185004e 0x32407180530449 0x334006400f801a 0x10543af8098804f)))) (q (q (q (w 0x19d44e9864100f2 0x144060855b0c2a 0x38c02980af002a 0x3c064845d001a) (w 0x156c0414027804e 0x9e00780c9004e 0x19d435480a10d1d 0x81c066893513a6)) (q (w 0x3408e800f0ab6 0x53a007c015004e 0x38c02980518ffe 0x3e00780c9001a) (w 0x9c007820702f1 0x57a007c00d023a 0x2bac112402784fe 0x1a0c4e9875e80ab))) (q (q (w 0x9c0c34059930a 0x3c034c6a9004f 0x3c033800c801f 0x3240888288801b) (w 0x54006808508ba 0xb14158804a801f 0x9ac0d8814104ee 0x7c18d81bd0296)) (q (w 0x55410287070216 0x12e1028289063e 0x3e00a800d001e 0x50411b851104d9) (w 0x42c22e886908f2 0x3400781550192 0x75420c4067802a 0x19c0df81f50426))))) (q (q (q (q (w 0x54006800f02aa 0x3600a800d0096 0xaa2007c045029d 0x1f4c007404584fe) (w 0x1852007c0630ea2 0x14ec11c86410e16 0xf8c20e84710722 0xa04037814104c6)) (q (w 0x19d400782fb006e 0xfec40682c1120e 0x16c35281ed00c6 0x41c07c812f0ab2) (w 0x11c00a800d0516 0xde08c80f8801f 0xb0c122804b8282 0x23c40c1853a80cf))) (q (q (w 0xcbc0b284c50566 0x7541228497056e 0xb1c12682cb04c6 0x10e413180f88107) (w 0x19c33a808308ba 0x3c0238015001a 0x824059863280cf 0x1f7c1544083930a)) (q (w 0x6fc33a81430106 0x9fc4cd89d310aa 0x7b4031805b09f2 0xb1c12685590bf6) (w 0x11c00a800d02f6 0xa2c02a8067001e 0xb240a04055808e 0x10e402540678596)))) (q (q (q (w 0x11c00a806708ba 0x94a025c055001e 0x25cc1d986750106 0x266c4e981bf0286) (w 0x18c02d85590bf6 0xa040bd824d03da 0x3c4c28047001a 0x261442f804b00aa)) (q (w 0x11c1458055001e 0x19d42ac8058801f 0x2bc00a800d126a 0x12e00780cd0182) (w 0x3c02580cd05b5 0xb2c0378140801f 0x16c2ac86f50dfe 0x13e400c404b82f6))) (q (q (w 0x156437f401985e6 0x2bac42f800d0032 0x34023800f0096 0x30445c4019802a) (w 0x64006800f0097 0x3c02580470516 0x1b74112400f801a 0x5400782990033)) (q (w 0x11e169814e801f 0x3e0068557001d 0x8e4155855908f5 0x13c0df81c704aa) (w 0x342db824f0386 0x3600a800f02aa 0x5d432080490325 0x3e00680150216))))))) (q (q (q (q (q (q (w 0x3c07e83f3008d 0x42c0ba80c90dba 0x3e2007c015001a 0x1a2024c03305ba) (w 0x4e4076404b801e 0x12c07e83cd0226 0x3c00e8021006e 0x3c0c2800d002a)) (q (w 0xde02e8354801f 0x3a025c0c70019 0x199a007c00d018e 0x59c2a48985100a) (w 0x18c011802d0b2a 0x1240bd82c70ab2 0x13e00e80210216 0x382016c02d03d1))) (q (q (w 0x12c0078049009e 0x3400e80210216 0x71c0224049802a 0xcc1aa883b036a) (w 0x11600a8151001a 0x36c02282d3022d 0x12640c982910332 0xa6400785590282)) (q (w 0x42c00680150092 0x7f401b8046808b 0xa6400780450686 0x61400680150092) (w 0x3e00680c70092 0x74010810b004d 0x46407640278d52 0x9c07e811f01f2)))) (q (q (q (w 0x42c025802d0aae 0x3400e80150042 0x1ac0014027801e 0xcc16282af1082) (w 0x67c24981e10632 0x74085814102a2 0x540138557016a 0x612001c00f001a)) (q (w 0x9c0068003018e 0x141c01b80508007 0x4f410781ff043e 0x155c05a800303fa) (w 0x3c0068015004e 0x7aa001c00d018e 0x12c1ac81fb0066 0x3400e80210216))) (q (q (w 0x138c00a800302aa 0xe00a800d0006 0x4a006c0170645 0x5a2007c1950e6a) (w 0x199a009c1970e6a 0x153c30a869915ba 0x11bc4c2857b0c82 0x2bac308401588b6)) (q (w 0x5600186a5002a 0x1aa200bc24b0005 0x155c1938675126e 0x185434c80030292) (w 0x5600a80170c82 0x1a6a00bc1af0451 0x73c0188315001e 0x5c3b6400f8476))))) (q (q (q (q (w 0x14a41df870e802f 0x13dc0f786a30a56 0x76385876d141a 0x15e40a680010211) (w 0x91c0ca85630aee 0x1db438b81b302c2 0x32000c4d914ee 0x165c00984b5060a)) (q (w 0x8ec0ca856f082e 0x153c506869b1416 0x2b240a286a50cce 0x341d28674801b) (w 0x2b2424e845f0a42 0x90400e400d8006 0x10f419386a90cea 0x5422f8003001a))) (q (q (w 0x7bc387400d8c2a 0x1c2c3b682f9077e 0x53c354824107aa 0xc1d2867500f2) (w 0x22fc2ab84dd08be 0x185400680150006 0x3630a80030606 0x360068aeb00a1)) (q (w 0x5fc0ca80b9095d 0x283450582410476 0x117c001854f0d36 0x261417b86a50a92) (w 0x33450c401395d6 0x261457580130046 0x7608a80028027 0x4e00a800d0026)))) (q (q (q (w 0x1aa411f88670009 0xed405386830d1e 0xe2c161856d0aae 0x5400680130ba6) (w 0xfb401486a8800b 0x19d42ab80790ab6 0x5a002c013000a 0x860a784d30f26)) (q (w 0x2bac010402780f2 0x19d403c80130aae 0x34002845d04be 0x1630a8003002a) (w 0x1902006c5910c71 0x4440204005800a 0x140a780030cce 0x18540018ac90d4a))) (q (q (w 0xe92010c5570027 0x1d04295402989b2 0xae41d084f50a4e 0x8d411c84ec805b) (w 0xce4278848108e2 0x12ec35a82e90646 0x9d40a080c304e6 0x1c403a85e302fa)) (q (w 0x71c0e685c7005a 0x137401584d908be 0xa4591868f0cea 0x1aa400086a90006) (w 0x1274015845f0446 0xc26c814f0006 0x14009802109e6 0x4c2ad800309b2)))))) (q (q (q (q (q (w 0xa9400240018cce 0x185400080210026 0x4e00286190003 0xa010c1f10005) (w 0x155c014c013019e 0xc0888220805b 0x24d40d882608063 0x1b2408886f903ee)) (q (w 0xb4161856d13ca 0x8400080050052 0x4c269869f000a 0x9c411940218006) (w 0x30c06686a10356 0x10ea019c11104fa 0x8c4251817107d2 0x5040a9849310d2))) (q (q (w 0x80c0ec81070232 0x1a3c50789d30182 0x4442ad868307da 0x84014802d0066) (w 0xb40568001000a 0xa4001801309ae 0x4c269869f000a 0x237402140018006)) (q (w 0x3fc2fd8001115e 0xc56484c10002 0x160018ac909e6 0x14009c2190001) (w 0x860e285b4800b 0x117401088ed0ab9 0x140c882f705e2 0x8600085b50dfe)))) (q (q (q (w 0x116c00a857b0061 0x42da80c50042 0x19c40004015800a 0x90c17b815a8003) (w 0xc0008007081a 0x33c2608015000a 0x630a80130006 0x23e2002c03901ed)) (q (w 0xa32003c0030072 0x32c260401395a6 0x1a9410086c4802b 0x8600086410006) (w 0x400180390f51 0x184406c88ca8053 0x3ec352813500ba 0x1c01c8103031e))) (q (q (w 0x840008003000a 0x18c0118012800f 0x1a3c2c387308043 0x80402e87b505d2) (w 0x8c00180050d4a 0x407e80f501ee 0xbc091402d8982 0x80401c818e8067)) (q (w 0x1c7c0108a18806f 0xe14000800315d6 0x262c00186a5039e 0x400a80070006) (w 0x4c01189ba800f 0x153c00080030222 0x31c26080070006 0x1e00180cf0002))))) (q (q (q (q (w 0x400380150059 0x3d407b849f0066 0x1c07e8001002a 0x155c003c003019e) (w 0x1dc1cc8226802b 0x254435485e30c82 0x541d28675029e 0x560018001006e)) (q (w 0x21c0ac8a1f042d 0x400181110406 0x6c44584015802a 0xabc2ab892d027a) (w 0x36409a841d0522 0xdd402b80f50ef6 0x1f6c0e0802f06f6 0x28643e986a105ee))) (q (q (w 0x1c00a84c10043 0x200ac4f30002 0x31c00a402d810e 0x22fc00140158002) (w 0x129c0834033802a 0x21541b8806304ca 0x1a64001825f0586 0x135c00380010112)) (q (w 0xde0198003002a 0xdc22e825f14b9 0xde01980150006 0x1062a883ed086d) (w 0x6644a886b70b8d 0x155c34780411202 0xcc00180070002 0xcc00380010042)))) (q (q (q (w 0x54269869f006e 0x3ac34240218006 0x30c0a0827b10d2 0x4441018107143e) (w 0x135c003802d0aae 0xc40108003002a 0x31c00040078042 0xbc01d4007800e)) (q (w 0x7cc00ac0fd01ee 0x400380330043 0xa409581ac800f 0x3d2014c0070002) (w 0x174016c0390256 0x73c009402f81e2 0x27142ad86a51566 0x51c10b813d02ae))) (q (q (w 0x3d407b805b0046 0x1c014802f0256 0x204a009c0010006 0xbc37b80130072) (w 0x4e00080070006 0x4c043802d01f5 0x4e00380010006 0xa6260855b1591)) (q (w 0x4e00980070006 0x400181d70051 0x2009c013000e 0x4c26080070b5e) (w 0x4c266816e8027 0x13cc009c0070006 0xa42ad82be8053 0x31c00380030026)))))))) (q (q (q (q (q (q (q (w 0x8e432e40018002 0xc22b804c800f 0xa009c6750002 0x2e43ab4029941a) (w 0x1c5c0bf81950416 0x117c000802b0366 0x18ba016c003039e 0x1b4a017c5d1047e)) (q (w 0x2b2432e802f005a 0x155c23d86150006 0x27d4009402d8a42 0x404984eb005a) (w 0x1a8c282863a805b 0xc42b876d039e 0x185400184950002 0x20c41f284e48063))) (q (q (w 0x16a4062840d052a 0x4fc22b80fd02f2 0x156c01840338002 0xb42ac89510066) (w 0xb6000809309d6 0xc6352847b0051 0x73c001885d14ed 0xbe01786a50006)) (q (w 0xbc2e5823f0bfd 0x1a62017c02d0062 0xc6320829f0292 0xc4019c1630c81) (w 0x2542018c6150006 0xb401780310aae 0xa7c2ad87b2805f 0xc0198a0d0c82)))) (q (q (q (w 0xc630a802d005e 0xbc018855912a1 0x25441998a7e8063 0x2c32084eb0ab2) (w 0xc016802f0062 0x1d6c0e88460805b 0xbe000820508ae 0xa440db817f0559)) (q (w 0xb5c09e813b0286 0x7c26c815d037a 0x52a018c0030002 0x5fc0db814304da) (w 0x8e4153827f0372 0x7c26c802b0062 0xde01780030002 0x183c2ab809d0c25))) (q (q (w 0xe6304802f0052 0x155c13f869b0c1d 0xe411c810105ae 0xc000847b006e) (w 0x1c0184039805a 0x400f80030056 0x156c014860e800f 0x156c0178007059a)) (q (w 0x1772003c02d0072 0x13640158105105a 0xab40bf8003003e 0x3a430740298002) (w 0x5e42ac8a7f0052 0xe42ad80070a2a 0xc3a003c02d005e 0x190402985e303da))))) (q (q (q (q (w 0x1c001866710ae 0xb8402840298c2a 0x1f2a003c0070052 0x32c0f140298002) (w 0xe7c05e823c805b 0x2b4a017c0010006 0xc07d81070046 0x1c014887a8063)) (q (w 0xa600380890002 0xe600084570315 0x50415784971261 0x115c0c480c30f3e) (w 0x1e6201dc45700da 0x1a3c1718041867e 0xa433a87310d4a 0x2c50640298006))) (q (q (w 0x178c11f86408087 0x10e35280030086 0x1a9434780410ccd 0x19d40148007005e) (w 0x274a014c5570086 0x263c21b86fd0022 0x1a3c000802d0016 0xa1a005c029000e)) (q (w 0x8a2008c00108ae 0xc42e85e300ee 0x4433a802f92a2 0x10632080290016) (w 0x53c354812d0bc5 0xc53d80290cea 0x2e320800b0082 0x208c13c40298ab2)))) (q (q (q (w 0x156c32e80028083 0x10e01489510016 0x32c12b80dd0081 0x53a020c0fd0002) (w 0x1160018ab3021e 0x17842ee82590bb1 0xc28a80450ba2 0x1142ad800a808b)) (q (w 0x40218041027e 0x1904014800b000e 0x2e00181a5000f 0xc0038a7b071d) (w 0x40bb40078016 0x8fc32e4007800e 0x7c32085e30006 0x2e00380010636))) (q (q (w 0xa626980170c71 0x182005c5570015 0x24bc2f140418002 0x17fa021c6410006) (w 0x73c02185cb1132 0xc6c00f80030d4a 0x10e2ab8001000e 0x7c00184b1011d)) (q (w 0x11600080070636 0xe14023c5050d51 0x13ac32080010006 0x7c0218951008a) (w 0x11600080070636 0x3444f6861b12c9 0x418d801f0006 0x1cc00b40498db6)))))) (q (q (q (q (q (w 0x7c25885db0c72 0xc26980010636 0xa422b8048802f 0x1334116801709d6) (w 0x254400180450a92 0x1c18d801f0086 0x8a200bc6150002 0xc6c00f800310ba)) (q (w 0x254432080298002 0xc6c00f8043002e 0x7c0198001000e 0x185400080070636) (w 0x1b7200bc615014a 0x53c00580338022 0xc005801101a6 0xc065823c8087))) (q (q (w 0x403240458002 0x1aa2024c017018e 0x19d434c85e31006 0x10c00580030092) (w 0x1c18d801f0c82 0x2ec00a400b8002 0x542ac8032802b 0x53c00380170016)) (q (w 0x15642ad8011057e 0x5c00580150006 0x156400a4033800e 0x5600380170016) (w 0x7c320802f0a29 0x1c00580010636 0x1a22003c0150066 0x182430e880f121e)))) (q (q (q (w 0xa84079400b8542 0x115411d81ca802b 0x1ecc00a89b10ede 0xa84000860f1032) (w 0x104414a40158006 0xbe02f8006802f 0x2b841b181c90a55 0x1a5c12083bb01ae)) (q (w 0xe8a019c0790572 0xaec555829f017e 0xfe419d80330292 0x2acc01580df06d2) (w 0xce33a80790006 0x6cc54181950915 0xcfc15c84e70e2e 0x8ec0e780790056))) (q (q (w 0x2c0e783630cce 0xc564849d002a 0xbc32086750a42 0x1842ae86150072) (w 0xeec009400b8002 0x1c00080b68027 0x1a3c0198666802b 0xe426e80150c82)) (q (w 0x18430a800b0aae 0x2e00081e70002 0x183c5068149001d 0x24a017c5ff0c16) (w 0x34410640338002 0x22a021c0030002 0x8c01285c70d82 0x23b400186a50086))))) (q (q (q (q (w 0x422b80330076 0x2c30a8003022a 0x73c00783628017 0xa84347885d0d4a) (w 0x2c24e86410006 0xc00582a1005e 0xa74354400b893a 0x19040058003001f)) (q (w 0x1f4168400b8d4a 0x15740008205000e 0x8e2ab800b8016 0x8c34780130d51) (w 0xcc33a80790cea 0x1dc433340138c82 0x1e434786a90d32 0x4c32080150cea))) (q (q (w 0xadc1e940158046 0x1c41ce86db13ca 0x1c00182410052 0x190434c86a90002) (w 0x4c005800310ba 0x1902005c0150046 0xc42e86a9126e 0x8c009800b0cea)) (q (w 0x2e00081770c2a 0x3c35240138ab2 0x4c00580030ab6 0xdc30a400b8c82) (w 0x3e457800b8016 0xfa009c07d000d 0x4c0a5823303f2 0x410282ad0186)))) (q (q (q (w 0x15640074013800e 0x22ac54188d8802b 0xce41ae86c70b56 0xad418982df05aa) (w 0x90c06e83d905ee 0xc20680c5002e 0x1c007851501fa 0x5e000800b02f2)) (q (w 0x5c011c13f0d31 0x1eea012c001001e 0x52428a802b0a26 0x198424187808053) (w 0x940a480290cca 0x5400b800309de 0x4c320800f0ab6 0x96005800102f2))) (q (q (w 0xf2011c0010045 0x26c400d82a3012a 0x5c01280230292 0x3c28a86410006) (w 0x2c0bc80fd0026 0x2e30a8015000e 0x3e00585570031 0x4e03f837d10a9)) (q (w 0x17da00ac0270ce9 0x2c36e80030016 0x15b410886c8802f 0x540038001002e) (w 0x3c00580030dba 0x150c02840178c82 0x1c009800b002e 0x3c00180150002))))))) (q (q (q (q (w 0x3400580170a86 0x2c00180170a86 0x14c0928872801b 0xc52e838500f2) (w 0x413486750c82 0x3c006800b08b2 0x34005826e8027 0xe12006c6150026)) (q (w 0x7c26c800b05c2 0xc000800d0027 0x11a00ac61505fa 0x19040a78001024a) (w 0xc00a855b057e 0x145403c800f0016 0x8aa007c00d0c82 0x14c34c81ed0292))) (q (q (w 0x190403c800b0006 0x53c007800d0a2a 0x2c00a855b057e 0x400986150006) (w 0x47c003400b8006 0x3e4e98348801b 0x3409385c70242 0x155c01c868f0d4a)) (q (w 0x4e36e800b000e 0x3d40938a670b8d 0x494065822700e2 0x7b432085430d52) (w 0xc009801100a6 0x74009c00b000e 0x155c00880e4802b 0x460018013002a)))) (q (q (q (w 0x32009c0fd023d 0x36005801101fa 0x344003807b0061 0x80400340118002) (w 0x10a434740158016 0x1c3c2802d13a6 0x165400480010016 0x42004c00d002a)) (q (w 0x3c2e34011817a 0x1f6415080110d1e 0x104001800d002a 0x26352800b0012) (w 0x2400682a1071d 0x2c00480450006 0x2600580070026 0x19042e38a670d51))) (q (w 0x2400a85570006 0x8405e80048013 0x54004811301fa 0x2c09c800b0006) (w 0x31c01a4003800e 0x400580030102 0xe 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h59 h62 h67 h69 h73 h95 h96 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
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
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u73 Z1273 73),Z2329,Z3965⟩,⟨Z544,(R u32 Z1501 32),Z2647,Z4131⟩,⟨Z781,(R u34 Z1910 34),Z2946,Z781⟩,⟨Z1032,(R u34 Z2125 34),Z3632,Z1032⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1337,(R u63 Z2388 63),Z4028⟩,⟨Z611,(R u63 Z1573 63),(R Z2726 u181 181),Z4162⟩,⟨Z804,(R Z1979 u167 167),Z3071,Z804⟩,⟨(R u82 Z1113 82),(R (R Z2193 u59 59) u171 171),Z3849,(R u82 Z1113 82)⟩⟩,⟨⟨Z386,(R u32 Z1401 32),(R u128 Z2475 128),(R (R Z4049 u62 62) u126 126)⟩,⟨(R u73 Z650 73),Z1780,(R (R Z2801 u114 114) u126 126),(R u73 Z650 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2020,(R u63 Z3137 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2233,Z3914,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R Z1446 u96 96),Z2595,Z4110⟩,⟨Z719,(R u98 Z1838 98),Z2878,Z719⟩,⟨(R u18 Z972 18),Z2055,Z3318,(R u18 Z972 18)⟩,⟨Z1215,Z2269,Z3938,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),Z2356,Z3972⟩,⟨(R u73 Z551 73),Z1534,(R Z2670 u50 50),Z4137⟩,⟨(R u32 Z785 32),(R u98 Z1932 98),(R (R Z2964 u123 123) u125 125),(R u32 Z785 32)⟩,⟨Z1053,(R u98 Z2145 98),Z3641,Z1053⟩⟩,⟨⟨Z310,(R (R Z1366 u59 59) u155 155),(R u63 Z2396 63),Z4032⟩,⟨Z615,(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2747 u119 119) u125 125),(R (R Z4167 u62 62) u126 126)⟩,⟨Z810,Z1985,(R (R (R Z3093 u59 59) u64 64) u188 188),Z810⟩,⟨(R u82 Z1120 82),Z2205,Z3895,(R u82 Z1120 82)⟩⟩,⟨⟨Z402,(R u32 Z1412 32),(R u128 Z2480 128),Z4056⟩,⟨(R u73 Z657 73),(R (R Z1796 u67 67) u97 97),(R u63 Z2811 63),(R u73 Z657 73)⟩,⟨Z935,Z2031,(R u63 Z3238 63),Z935⟩,⟨(R u32 Z1184 32),Z2252,Z3918,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 Z486 73),(R Z1470 u157 157),(R (R Z2615 u59 59) u179 179),Z4114⟩,⟨Z724,Z1852,(R u128 Z2896 128),Z724⟩,⟨(R u82 Z997 82),Z2064,Z3417,(R u82 Z997 82)⟩,⟨(R Z1230 u96 96),Z2282,Z3945,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1316 82),Z2364,Z3978⟩,⟨(R Z590 u140 140),(R (R Z1552 u96 96) u126 126),Z2679,Z4153⟩,⟨Z790,(R u98 Z1942 98),(R (R Z2990 u50 50) u62 62),Z790⟩,⟨(R (R Z1072 u69 69) u81 81),(R u98 Z2154 98),Z3794,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z336,(R (R Z1389 u95 95) u123 123),(R u63 Z2402 63),Z4039⟩,⟨Z621,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z621⟩,⟨Z821,(R (R Z2005 u111 111) u119 119),(R u128 Z3109 128),Z821⟩,⟨(R Z1151 u151 151),(R (R Z2221 u111 111) u123 123),Z3901,(R Z1151 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1428,Z2499,Z4062⟩,⟨(R Z694 u142 142),(R u34 Z1813 34),(R u63 Z2820 63),(R Z694 u142 142)⟩,⟨Z950,Z2042,(R u63 Z3245 63),Z950⟩,⟨(R u32 Z1196 32),Z2256,Z3928,(R u32 Z1196 32)⟩⟩,⟨⟨Z512,Z1481,Z2624,Z4120⟩,⟨Z761,Z1880,(R Z2908 u119 119),Z761⟩,⟨(R u82 Z1007 82),(R u73 Z2094 73),Z3491,(R u82 Z1007 82)⟩,⟨Z1248,(R Z2300 u173 173),Z3955,Z1248⟩⟩⟩,⟨⟨⟨Z287,(R u82 Z1328 82),(R Z2379 u126 126),Z4018⟩,⟨Z604,(R u63 (R u32 Z1563 32) 63),(R Z2697 u114 114),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u32 Z794 32),Z1955,Z3001,(R u32 Z794 32)⟩,⟨(R u18 Z1088 18),(R u98 Z2161 98),Z3817,(R u18 Z1088 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1394,(R (R Z2459 u64 64) u176 176),Z4045⟩,⟨Z634,Z1751,Z2782,Z634⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2011,(R u128 Z3116 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,Z2228,Z3908,Z1156⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1440,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4104⟩,⟨Z713,(R u98 Z1828 98),(R u63 Z2826 63),Z713⟩,⟨(R (R Z966 u67 67) u81 81),Z2046,(R u128 (R u127 Z3296 127) 128),(R (R Z966 u67 67) u81 81)⟩,⟨Z1205,Z2262,Z3934,Z1205⟩⟩,⟨⟨Z531,(R (R Z1496 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4127⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1900 u69 69) u97 97),Z2922,(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2102,Z3517,(R u82 Z1011 82)⟩,⟨Z1265,(R (R Z2323 u111 111) u125 125),Z3959,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1274,Z2330,Z3969⟩,⟨Z545,(R u32 Z1502 32),Z2652,(R (R Z4132 u62 62) u126 126)⟩,⟨Z782,(R u34 Z1916 34),(R (R Z2959 u123 123) u125 125),Z782⟩,⟨Z1038,(R u34 Z2131 34),Z3633,Z1038⟩⟩,⟨⟨Z300,Z1341,(R u63 Z2390 63),Z4029⟩,⟨Z612,(R u32 Z1623 32),Z2733,Z4163⟩,⟨Z805,(R Z1982 u167 167),Z3085,Z805⟩,⟨(R u82 Z1114 82),(R (R Z2195 u59 59) u171 171),Z3854,(R u82 Z1114 82)⟩⟩,⟨⟨Z392,Z1403,(R u128 Z2477 128),Z4053⟩,⟨(R u73 Z651 73),Z1789,(R (R Z2804 u114 114) u126 126),(R u73 Z651 73)⟩,⟨Z917,Z2021,(R u63 Z3138 63),Z917⟩,⟨(R (R Z1180 u95 95) u119 119),Z2240,Z3915,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1447,Z2600,Z4111⟩,⟨Z720,(R u98 Z1839 98),(R (R Z2881 u64 64) u184 184),Z720⟩,⟨(R u18 Z981 18),Z2056,Z3327,(R u18 Z981 18)⟩,⟨Z1218,Z2270,(R (R Z3939 u62 62) u126 126),Z1218⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1299 18),Z2357,Z3975⟩,⟨(R u73 Z554 73),(R (R Z1548 u96 96) u126 126),(R Z2671 u50 50),Z4138⟩,⟨Z786,(R u98 Z1936 98),Z2965,Z786⟩,⟨Z1058,(R u98 Z2148 98),Z3661,Z1058⟩⟩,⟨⟨Z320,(R (R Z1367 u59 59) u155 155),(R u63 Z2398 63),(R (R Z4033 u62 62) u126 126)⟩,⟨Z616,(R (R (R u32 Z1631 32) u64 64) u160 160),(R (R Z2748 u119 119) u125 125),Z616⟩,⟨Z812,Z1988,(R (R (R Z3094 u59 59) u64 64) u188 188),Z812⟩,⟨(R u82 Z1121 82),Z2211,Z3896,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,(R u32 Z1413 32),(R u128 Z2481 128),Z4059⟩,⟨Z660,(R u34 Z1800 34),(R u63 Z2814 63),Z660⟩,⟨(R Z940 u17 17),Z2039,(R u63 Z3239 63),(R Z940 u17 17)⟩,⟨(R u32 Z1187 32),Z2253,Z3919,(R u32 Z1187 32)⟩⟩,⟨⟨Z497,(R Z1473 u157 157),(R (R Z2616 u59 59) u179 179),Z4115⟩,⟨Z751,Z1854,(R u128 Z2900 128),Z751⟩,⟨(R u82 Z998 82),Z2076,Z3418,(R u82 Z998 82)⟩,⟨(R Z1234 u96 96),Z2284,Z3949,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u82 Z1319 82),Z2368,Z3979⟩,⟨Z594,(R u63 (R u32 Z1557 32) 63),Z2680,Z4154⟩,⟨(R u32 Z791 32),(R u98 Z1943 98),(R (R Z2991 u50 50) u62 62),(R u32 Z791 32)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u98 Z2157 98),Z3799,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z346,(R (R Z1390 u95 95) u123 123),Z2435,Z4040⟩,⟨Z622,(R u98 Z1739 98),Z2753,Z622⟩,⟨(R Z827 u96 96),(R (R Z2008 u111 111) u119 119),(R u128 Z3110 128),(R Z827 u96 96)⟩,⟨(R Z1153 u151 151),(R (R Z2222 u111 111) u123 123),Z3902,(R Z1153 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1429,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4063⟩,⟨(R Z695 u142 142),(R u34 Z1815 34),(R u63 Z2821 63),(R Z695 u142 142)⟩,⟨Z952,Z2043,(R u63 Z3246 63),Z952⟩,⟨(R u32 Z1199 32),Z2257,Z3929,(R u32 Z1199 32)⟩⟩,⟨⟨Z518,Z1490,Z2630,Z4122⟩,⟨(R Z772 u111 111),Z1881,Z2912,(R Z772 u111 111)⟩,⟨(R u82 Z1008 82),Z2096,Z3495,(R u82 Z1008 82)⟩,⟨(R (R Z1260 u9 9) u17 17),(R Z2302 u173 173),Z3956,(R (R Z1260 u9 9) u17 17)⟩⟩⟩,⟨⟨⟨Z288,(R u82 Z1329 82),(R Z2380 u126 126),Z4023⟩,⟨Z606,(R u63 Z1566 63),(R Z2699 u114 114),Z4158⟩,⟨Z795,Z1958,(R (R Z3013 u114 114) u126 126),Z795⟩,⟨(R u82 Z1103 82),Z2166,Z3821,(R u82 Z1103 82)⟩⟩,⟨⟨Z353,(R u32 Z1395 32),(R (R Z2460 u64 64) u176 176),Z4046⟩,⟨(R u73 Z645 73),Z1763,Z2783,(R u73 Z645 73)⟩,⟨(R u82 Z906 82),Z2013,(R Z3121 u123 123),(R u82 Z906 82)⟩,⟨Z1167,Z2229,Z3909,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1442 u96 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4105⟩,⟨Z716,(R u98 Z1829 98),Z2829,Z716⟩,⟨(R (R Z967 u67 67) u81 81),Z2047,(R u128 (R u127 Z3298 127) 128),(R (R Z967 u67 67) u81 81)⟩,⟨Z1211,Z2265,Z3935,Z1211⟩⟩,⟨⟨(R u73 Z539 73),(R (R Z1497 u95 95) u125 125),(R Z2643 u119 119),Z4128⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1901 u69 69) u97 97),(R (R Z2933 u59 59) u185 185),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1012 82),(R u73 Z2103 73),Z3546,(R u82 Z1012 82)⟩,⟨(R u73 Z1267 73),(R (R Z2325 u111 111) u125 125),(R (R Z3960 u62 62) u126 126),(R u73 Z1267 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u73 Z1277 73),Z2331,Z3970⟩,⟨Z548,(R u32 Z1503 32),Z2655,Z4135⟩,⟨(R u32 Z783 32),(R u34 Z1917 34),(R (R Z2960 u123 123) u125 125),(R u32 Z783 32)⟩,⟨(R Z1048 u17 17),(R u34 Z2132 34),Z3637,(R Z1048 u17 17)⟩⟩,⟨⟨Z308,(R (R Z1363 u59 59) u155 155),(R u63 Z2392 63),Z4030⟩,⟨Z613,(R (R (R u32 Z1628 32) u64 64) u160 160),Z2736,(R (R Z4164 u62 62) u126 126)⟩,⟨Z807,(R Z1983 u167 167),Z3091,Z807⟩,⟨(R u82 Z1115 82),(R (R Z2196 u59 59) u171 171),Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨Z399,Z1404,(R u128 Z2478 128),Z4054⟩,⟨Z654,(R (R Z1794 u67 67) u97 97),(R (R Z2805 u114 114) u126 126),Z654⟩,⟨Z922,Z2026,(R u63 Z3139 63),Z922⟩,⟨(R (R Z1181 u95 95) u119 119),Z2242,Z3916,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 Z455 73),Z1452,Z2601,Z4112⟩,⟨Z721,(R u98 Z1840 98),(R (R Z2883 u64 64) u184 184),Z721⟩,⟨(R u18 Z983 18),Z2057,Z3328,(R u18 Z983 18)⟩,⟨Z1224,Z2271,Z3940,Z1224⟩⟩⟩,⟨⟨⟨Z185,(R u18 Z1302 18),Z2359,Z3976⟩,⟨Z557,(R (R Z1549 u96 96) u126 126),(R Z2673 u50 50),Z4139⟩,⟨(R u32 Z787 32),(R u98 Z1937 98),Z2968,(R u32 Z787 32)⟩,⟨Z1064,(R u98 Z2151 98),Z3756,Z1064⟩⟩,⟨⟨Z334,Z1369,(R u63 Z2399 63),Z4034⟩,⟨Z617,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2749 u119 119),Z617⟩,⟨Z814,Z1991,(R (R (R Z3096 u59 59) u64 64) u188 188),Z814⟩,⟨Z1129,(R (R Z2217 u111 111) u123 123),Z3897,Z1129⟩⟩,⟨⟨Z404,Z1423,(R Z2483 u111 111),Z4060⟩,⟨(R u73 Z663 73),(R u34 Z1810 34),(R u63 Z2815 63),(R u73 Z663 73)⟩,⟨(R Z941 u17 17),Z2040,(R u63 Z3240 63),(R Z941 u17 17)⟩,⟨(R u32 Z1190 32),Z2254,Z3923,(R u32 Z1190 32)⟩⟩,⟨⟨Z498,Z1478,(R (R Z2619 u59 59) u179 179),Z4118⟩,⟨Z752,Z1866,(R u128 Z2902 128),Z752⟩,⟨(R u82 Z999 82),Z2091,Z3488,(R u82 Z999 82)⟩,⟨Z1235,(R Z2297 u173 173),Z3951,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1323 82),Z2370,(R (R Z3980 u62 62) u126 126)⟩,⟨Z599,(R u63 (R u32 Z1560 32) 63),Z2681,Z4155⟩,⟨Z792,(R u98 Z1948 98),Z2994,Z792⟩,⟨(R u18 Z1081 18),(R u98 Z2158 98),Z3800,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1392 u95 95) u123 123),Z2446,Z4041⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2778 u50 50) u62 62),Z628⟩,⟨(R Z829 u96 96),(R (R Z2009 u111 111) u119 119),(R u128 Z3114 128),(R Z829 u96 96)⟩,⟨(R Z1154 u151 151),Z2223,Z3906,(R Z1154 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1430,(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4064 u62 62) u126 126)⟩,⟨Z706,(R u98 Z1826 98),(R u63 Z2823 63),Z706⟩,⟨Z961,Z2044,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z961⟩,⟨(R u32 Z1200 32),Z2258,Z3930,(R u32 Z1200 32)⟩⟩,⟨⟨Z519,(R Z1494 u95 95),Z2636,(R (R Z4123 u62 62) u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),Z1886,Z2918,(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1009 82),(R u73 Z2097 73),Z3496,(R u82 Z1009 82)⟩,⟨Z1262,Z2307,Z3957,Z1262⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u82 Z1331 82),(R Z2381 u126 126),Z4024⟩,⟨Z607,(R u63 Z1571 63),Z2700,Z4160⟩,⟨(R u32 Z796 32),Z1964,(R (R Z3016 u114 114) u126 126),(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),Z2170,Z3823,(R u82 Z1107 82)⟩⟩,⟨⟨Z382,(R u32 Z1399 32),(R u128 Z2473 128),Z4047⟩,⟨Z647,Z1777,Z2789,Z647⟩,⟨(R u82 Z907 82),Z2016,(R u63 Z3135 63),(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2230,Z3912,(R Z1176 u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1443 u96 96),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4108⟩,⟨Z717,(R u98 Z1836 98),Z2859,Z717⟩,⟨Z970,Z2052,(R u128 (R (R Z3316 u96 96) u126 126) 128),Z970⟩,⟨Z1212,Z2267,Z3936,Z1212⟩⟩,⟨⟨(R u73 Z541 73),(R (R Z1499 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z4129⟩,⟨Z777,(R (R Z1903 u69 69) u97 97),(R (R Z2934 u59 59) u185 185),Z777⟩,⟨Z1021,(R u73 Z2106 73),Z3553,Z1021⟩,⟨Z1268,(R (R Z2326 u111 111) u125 125),Z3963,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u73 Z1280 73),Z2333,Z3971⟩,⟨(R u73 Z550 73),Z1532,Z2656,Z4136⟩,⟨Z784,(R u34 Z1918 34),(R (R Z2961 u123 123) u125 125),Z784⟩,⟨Z1051,(R u34 Z2137 34),Z3639,Z1051⟩⟩,⟨⟨Z309,(R (R Z1364 u59 59) u155 155),(R u63 Z2394 63),Z4031⟩,⟨Z614,(R (R (R u32 Z1629 32) u64 64) u160 160),Z2745,(R (R Z4166 u62 62) u126 126)⟩,⟨Z808,(R Z1984 u167 167),(R (R (R Z3092 u59 59) u64 64) u188 188),Z808⟩,⟨(R u82 Z1119 82),Z2198,Z3868,(R u82 Z1119 82)⟩⟩,⟨⟨Z401,(R u32 Z1407 32),Z2479,Z4055⟩,⟨(R u73 Z656 73),(R (R Z1795 u67 67) u97 97),(R u63 Z2808 63),(R u73 Z656 73)⟩,⟨Z926,Z2029,(R u63 Z3140 63),Z926⟩,⟨Z1182,Z2250,(R (R Z3917 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1454,Z2613,(R (R Z4113 u62 62) u126 126)⟩,⟨Z723,(R u98 Z1841 98),(R (R Z2884 u64 64) u184 184),Z723⟩,⟨(R u18 Z985 18),Z2059,Z3412,(R u18 Z985 18)⟩,⟨Z1227,Z2275,Z3944,Z1227⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1306 18),Z2362,Z3977⟩,⟨(R Z588 u140 140),(R (R Z1550 u96 96) u126 126),Z2678,(R (R Z4140 u62 62) u126 126)⟩,⟨(R u32 Z789 32),(R u98 Z1938 98),Z2969,(R u32 Z789 32)⟩,⟨(R (R Z1070 u69 69) u81 81),(R u98 Z2152 98),Z3765,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z335,Z1375,(R u63 Z2401 63),Z4038⟩,⟨Z618,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z618⟩,⟨Z816,Z1997,(R u128 Z3108 128),Z816⟩,⟨Z1136,(R (R Z2219 u111 111) u123 123),Z3900,Z1136⟩⟩,⟨⟨Z405,Z1424,Z2488,Z4061⟩,⟨(R Z668 u69 69),(R u34 Z1811 34),(R u63 Z2817 63),(R Z668 u69 69)⟩,⟨Z948,Z2041,(R u63 Z3244 63),Z948⟩,⟨(R u32 Z1191 32),Z2255,Z3924,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z511 u66 66),Z1479,(R (R Z2620 u59 59) u179 179),Z4119⟩,⟨Z755,(R Z1877 u33 33),(R u128 Z2903 128),Z755⟩,⟨(R u82 Z1000 82),Z2093,Z3489,(R u82 Z1000 82)⟩,⟨Z1239,(R Z2299 u173 173),Z3952,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u82 Z1325 82),(R Z2378 u126 126),Z4017⟩,⟨Z600,(R u63 (R u32 Z1562 32) 63),Z2682,Z4156⟩,⟨(R u32 Z793 32),(R u98 Z1950 98),Z2995,(R u32 Z793 32)⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3813,(R u18 Z1083 18)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1393 u95 95) u123 123),(R (R Z2458 u64 64) u176 176),Z4044⟩,⟨Z633,Z1746,(R (R Z2779 u50 50) u62 62),Z633⟩,⟨(R u18 Z891 18),(R (R Z2010 u111 111) u119 119),(R u128 Z3115 128),(R u18 Z891 18)⟩,⟨(R Z1155 u151 151),Z2224,Z3907,(R Z1155 u151 151)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1436,Z2525,Z4103⟩,⟨Z709,(R u98 Z1827 98),(R u63 Z2824 63),Z709⟩,⟨(R (R Z964 u67 67) u81 81),Z2045,(R u128 (R u127 Z3295 127) 128),(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1202 32),Z2259,Z3931,(R u32 Z1202 32)⟩⟩,⟨⟨Z522,(R (R Z1495 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z4124⟩,⟨(R (R Z774 u95 95) u111 111),Z1892,Z2919,(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1010 82),(R u73 Z2100 73),Z3498,(R u82 Z1010 82)⟩,⟨(R u73 Z1264 73),Z2311,Z3958,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1332 82),(R u63 Z2385 63),Z4025⟩,⟨Z610,(R u63 Z1572 63),(R Z2721 u181 181),(R (R Z4161 u62 62) u126 126)⟩,⟨(R u32 Z797 32),Z1970,(R (R Z3017 u114 114) u126 126),(R u32 Z797 32)⟩,⟨(R u82 Z1109 82),(R (R Z2191 u59 59) u171 171),Z3848,(R u82 Z1109 82)⟩⟩,⟨⟨Z385,(R u32 Z1400 32),Z2474,Z4048⟩,⟨Z648,Z1778,Z2795,Z648⟩,⟨(R u82 Z910 82),Z2019,(R u63 Z3136 63),(R u82 Z910 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2231,Z3913,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1445 u96 96),Z2594,Z4109⟩,⟨Z718,(R u98 Z1837 98),Z2869,Z718⟩,⟨(R u18 Z971 18),Z2053,Z3317,(R u18 Z971 18)⟩,⟨Z1214,Z2268,Z3937,Z1214⟩⟩,⟨⟨(R u73 Z542 73),Z1500,(R (R Z2646 u119 119) u123 123),Z4130⟩,⟨(R u32 Z780 32),(R (R Z1904 u69 69) u97 97),(R (R Z2938 u59 59) u185 185),(R u32 Z780 32)⟩,⟨Z1023,(R u73 Z2109 73),Z3613,Z1023⟩,⟨(R u73 Z1271 73),(R (R Z2328 u111 111) u125 125),Z3964,(R u73 Z1271 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
