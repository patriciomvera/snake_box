import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2082628 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115490054304) (lf 138548666662936) (lf 141838208024582)) (node (lf 116558702747794) (lf 729161) (lf 116558702747794) (lf 116558702747794)) (node (lf 15503581351) (lf 139104396091597) (lf 15503581351) (lf 15503581351)) (node (lf 4094074931) (lf 8255266875) (lf 4094074931) (lf 4094074931))) (node (node (lf 1812062219) (lf 14564335817) (lf 105565330604086) (lf 1812062219)) (node (lf 119309428072601) (lf 6241820701) (lf 119309428072601) (lf 119309428072601)) (node (lf 102816082649227) (lf 1990771) (lf 102816082649227) (lf 102816082649227)) (node (lf 66524816023607) (lf 1007727) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 1171471) (lf 15906611405) (lf 128655746220096) (lf 1171471)) (node (lf 12550643867) (lf 16242229475) (lf 12550643867) (lf 12550643867)) (node (lf 792729753094504590) (lf 136905641320661) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 549472143847866410) (lf 3326211) (lf 549472143847866410) (lf 549472143847866410))) (node (node (lf 7674638247921714299016) (lf 16309182611) (lf 133056611369066) (lf 7674638247921714299016)) (node (lf 213014) (lf 16712081641) (lf 213014) (lf 213014)) (node (lf 12953460881) (lf 4722911483303528562776) (lf 12953460881) (lf 12953460881)) (node (lf 68723839311931) (lf 3219847) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 9799024774) (lf 1679561) (lf 128653330300956) (lf 9799024774)) (node (lf 3691192343) (lf 136903762026649) (lf 3691192343) (lf 3691192343)) (node (lf 127005875364007) (lf 7584211051) (lf 127005875364007) (lf 127005875364007)) (node (lf 531454995955236886) (lf 4722929499901061201980) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 13624254603) (lf 13758980235) (lf 131953610063926) (lf 13624254603)) (node (lf 7969822190145161576584) (lf 14832803997) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 102266259726474) (lf 4501537041969656250418) (lf 102266259726474) (lf 102266259726474)) (node (lf 12953526455) (lf 1056893) (lf 12953526455) (lf 12953526455))) (node (node (lf 3154239495) (lf 5436416017) (lf 1884262) (lf 3154239495)) (node (lf 1286173) (lf 127558852821190) (lf 1286173) (lf 1286173)) (node (lf 96218677297294) (lf 138554908754132) (lf 96218677297294) (lf 96218677297294)) (node (lf 103916399648939) (lf 3309861) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 5570256915) (lf 14564368595) (lf 136355548954736) (lf 5570256915)) (node (lf 106113677893785) (lf 130307900334283) (lf 106113677893785) (lf 106113677893785)) (node (lf 1080969475564880016) (lf 136905641238745) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 139101174472891) (lf 102264245534736) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 10134610055) (lf 1630279) (lf 100067235512366) (lf 10134610055)) (node (lf 100615582834835) (lf 1810643) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515697) (lf 7449960495) (lf 1515697) (lf 1515697)) (node (lf 100617327796375) (lf 139104597410012) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13624500363) (lf 6241755211) (lf 105565599039546) (lf 13624500363)) (node (lf 1946378251) (lf 139103053652125) (lf 1946378251) (lf 1946378251)) (node (lf 26941189349391) (lf 133605898215603) (lf 26941189349391) (lf 26941189349391)) (node (lf 16711622839) (lf 8658034753) (lf 16711622839) (lf 16711622839))) (node (node (lf 95667176464522) (lf 132505178546321) (lf 2031736) (lf 95667176464522)) (node (lf 103914386186381) (lf 127008761233574) (lf 103914386186381) (lf 103914386186381)) (node (lf 62126769446959) (lf 8121147447) (lf 62126769446959) (lf 62126769446959)) (node (lf 103366643826858) (lf 3195205) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 14564368533) (lf 138555109113976) (lf 12013723795)) (node (lf 105563922071704) (lf 129758144512202) (lf 105563922071704) (lf 105563922071704)) (node (lf 102816619585683) (lf 136905574121656) (lf 102816619585683) (lf 102816619585683)) (node (lf 138551351550138) (lf 131951059927056) (lf 138551351550138) (lf 138551351550138)))) (node (node (node (lf 13355901063) (lf 7047094345) (lf 131953073193006) (lf 13355901063)) (node (lf 119307280507029) (lf 1663131) (lf 119307280507029) (lf 119307280507029)) (node (lf 1908873) (lf 132506990739664) (lf 1908873) (lf 1908873)) (node (lf 100617260679318) (lf 1056891) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 112710479093899) (lf 15906480331) (lf 133053390143546) (lf 112710479093899)) (node (lf 10404224881745549475850) (lf 1859683) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 495422350444281894) (lf 133605831098546) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 136902151184537) (lf 3162371) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 97317584773261) (lf 131955422724240) (lf 133056342933606) (lf 97317584773261)) (node (lf 8117414157133615939724) (lf 16175145191) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11879702673) (lf 974951) (lf 11879702673) (lf 11879702673)) (node (lf 1548349) (lf 3342675) (lf 1548349) (lf 1548349))) (node (node (lf 14161436819) (lf 64877092192278) (lf 14161436819) (lf 14161436819)) (node (lf 30239724199943) (lf 1941613) (lf 30239724199943) (lf 30239724199943)) (node (lf 102266796662930) (lf 8389615723) (lf 102266796662930) (lf 102266796662930)) (node (lf 70373106745400) (lf 105563317338136) (lf 70373106745400) (lf 70373106745400))))) (node (node (node (node (lf 1138823) (lf 106115489988768) (lf 100066027552796) (lf 1138823)) (node (lf 1237015) (lf 991321) (lf 1237015) (lf 1237015)) (node (lf 12282290311) (lf 131957302051020) (lf 12282290311) (lf 12282290311)) (node (lf 531455546046693414) (lf 2072701) (lf 531455546046693414) (lf 531455546046693414))) (node (node (lf 2885902347) (lf 15638077641) (lf 1490998) (lf 2885902347)) (node (lf 6789122479188201341064) (lf 6241755165) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 129205167055019) (lf 67627817787475) (lf 129205167055019) (lf 129205167055019)) (node (lf 66524279136281) (lf 974959) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1140973579) (lf 15906480269) (lf 131954281152576) (lf 1140973579)) (node (lf 12550627475) (lf 16242262243) (lf 12550627475) (lf 12550627475)) (node (lf 96768768688294) (lf 139104664576213) (lf 96768768688294) (lf 96768768688294)) (node (lf 549472143847866394) (lf 3244315) (lf 549472143847866394) (lf 549472143847866394))) (node (node (lf 7674638256168252850312) (lf 133055135768722) (lf 136355146301546) (lf 7674638256168252850312)) (node (lf 213006) (lf 16712016073) (lf 213006) (lf 213006)) (node (lf 16174817457) (lf 4722911483303528562744) (lf 16174817457) (lf 16174817457)) (node (lf 35738221912093) (lf 85771570872336) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 1105927) (lf 1745097) (lf 131951865233436) (lf 1105927)) (node (lf 188435) (lf 136903761928345) (lf 188435) (lf 188435)) (node (lf 1450151) (lf 7584211047) (lf 1450151) (lf 1450151)) (node (lf 101717107957927) (lf 139104664527037) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 11476787339) (lf 15772246155) (lf 133053121708086) (lf 11476787339)) (node (lf 7969822190145161560200) (lf 16980353229) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 128654538793098) (lf 134706483716307) (lf 128654538793098) (lf 128654538793098)) (node (lf 106115288719513) (lf 8658067521) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 96216999387275) (lf 7583965201) (lf 1917034) (lf 96216999387275)) (node (lf 103914654638235) (lf 127558852821158) (lf 103914654638235) (lf 103914654638235)) (node (lf 1450033) (lf 8121147507) (lf 1450033) (lf 1450033)) (node (lf 103916399648923) (lf 3309875) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10134659219) (lf 16443416787) (lf 138554572243056) (lf 10134659219)) (node (lf 106113677893777) (lf 130307900334251) (lf 106113677893777) (lf 106113677893777)) (node (lf 1466419) (lf 136905641238713) (lf 1466419) (lf 1466419)) (node (lf 139100906021021) (lf 105562780467216) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11208351879) (lf 6912811079) (lf 105564793733166) (lf 11208351879)) (node (lf 100615582834823) (lf 1810587) (lf 100615582834823) (lf 100615582834823)) (node (lf 1450121) (lf 7449927727) (lf 1450121) (lf 1450121)) (node (lf 101167352135846) (lf 139104597409980) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 7453250302387237781643) (lf 6241787981) (lf 1523770) (lf 7453250302387237781643)) (node (lf 3959660571) (lf 8590688344) (lf 3959660571) (lf 3959660571)) (node (lf 26941189316623) (lf 134156727894226) (lf 26941189316623) (lf 26941189316623)) (node (lf 136901614297241) (lf 1056881) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 95667176464518) (lf 131955422757064) (lf 2064508) (lf 95667176464518)) (node (lf 121508719763613) (lf 1908841) (lf 121508719763613) (lf 121508719763613)) (node (lf 62125695688721) (lf 7986896999) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366643826842) (lf 3293509) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 16443482325) (lf 14161207443) (lf 14161207443)) (node (lf 105563922071696) (lf 129758144512170) (lf 105563922071696) (lf 105563922071696)) (node (lf 133603213631667) (lf 136905573990584) (lf 133603213631667) (lf 133603213631667)) (node (lf 138551150198940) (lf 136349106503696) (lf 138551150198940) (lf 138551150198940)))) (node (node (node (lf 13356032135) (lf 14027399367) (lf 136351119769646) (lf 13356032135)) (node (lf 88520954929289) (lf 120960373571738) (lf 88520954929289) (lf 88520954929289)) (node (lf 1044936280432230536) (lf 132506990739632) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1515577) (lf 1056887) (lf 1515577) (lf 1515577))) (node (node (lf 112710479126669) (lf 13758980237) (lf 136351925076026) (lf 112710479126669)) (node (lf 10537361555) (lf 63229100089443) (lf 10537361555) (lf 10537361555)) (node (lf 495422350444281870) (lf 2007157) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 16711622809) (lf 3187075) (lf 16711622809) (lf 16711622809))) (node (node (lf 114910844690577) (lf 1728595) (lf 136354877866086) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 136904835915977) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16174686383) (lf 7986798647) (lf 16174686383) (lf 16174686383)) (node (lf 35738222026805) (lf 3318163) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 86321931657363) (lf 64876689539094) (lf 86321931657363) (lf 86321931657363)) (node (lf 56628540203047) (lf 139104396091627) (lf 56628540203047) (lf 56628540203047)) (node (lf 133053390700723) (lf 8389615675) (lf 133053390700723) (lf 133053390700723)) (node (lf 70373106745392) (lf 1245208) (lf 70373106745392) (lf 70373106745392))))) (node (node (node (node (lf 1204359) (lf 106115221553312) (lf 105563585773596) (lf 1204359)) (node (lf 3691192343) (lf 729113) (lf 3691192343) (lf 3691192343)) (node (lf 15503646887) (lf 138554371817676) (lf 15503646887) (lf 15503646887)) (node (lf 531455546046693398) (lf 68727732084797) (lf 531455546046693398) (lf 531455546046693398))) (node (node (lf 9597722763) (lf 15638143177) (lf 126456051843126) (lf 9597722763)) (node (lf 7969822190145161576596) (lf 8389369885) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 129204361715851) (lf 67627817787443) (lf 129204361715851) (lf 129204361715851)) (node (lf 66524816023605) (lf 70376932425838) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 3154255887) (lf 8707854109071898132620) (lf 136352327729216) (lf 3154255887)) (node (lf 12550627467) (lf 61029808136231) (lf 12550627467) (lf 12550627467)) (node (lf 96768768688270) (lf 139104933028053) (lf 96768768688270) (lf 96768768688270)) (node (lf 549472143847800858) (lf 3326235) (lf 549472143847800858) (lf 549472143847800858))) (node (node (lf 7674638256168252833928) (lf 6241820755) (lf 138554169589866) (lf 7674638256168252833928)) (node (lf 180238) (lf 4501501009324950700106) (lf 180238) (lf 180238)) (node (lf 16174686353) (lf 4722911483303528431672) (lf 16174686353) (lf 16174686353)) (node (lf 68723839311901) (lf 95667175669776) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 4764852231) (lf 1745101) (lf 136349911810076) (lf 4764852231)) (node (lf 188423) (lf 136354006204616) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 7584210991) (lf 1515687) (lf 1515687)) (node (lf 101717107957911) (lf 139104664395965) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 13624270987) (lf 128656552321162) (lf 136351656640566) (lf 13624270987)) (node (lf 1269787) (lf 14832738461) (lf 1269787) (lf 1269787)) (node (lf 128655344099466) (lf 134706483716275) (lf 128655344099466) (lf 128655344099466)) (node (lf 136902151184567) (lf 8658034801) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 96216999387271) (lf 12396716465226405969936) (lf 1966192) (lf 96216999387271)) (node (lf 121506840682651) (lf 1044962122311188646) (lf 121506840682651) (lf 121506840682651)) (node (lf 35737416622125) (lf 8121147495) (lf 35737416622125) (lf 35737416622125)) (node (lf 103916399583387) (lf 3350935) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 12013707411) (lf 14832836821) (lf 136355683172466) (lf 12013707411)) (node (lf 106113677861009) (lf 130307900137643) (lf 106113677861009) (lf 106113677861009)) (node (lf 63225878470707) (lf 136904835801273) (lf 63225878470707) (lf 63225878470707)) (node (lf 139101174472861) (lf 1179664) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13355835527) (lf 13423403142) (lf 1425454) (lf 13355835527)) (node (lf 83573018345606) (lf 1728715) (lf 83573018345606) (lf 83573018345606)) (node (lf 1908913) (lf 62129856716849) (lf 1908913) (lf 1908913)) (node (lf 101167352135830) (lf 139104597278908) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 86321394720907) (lf 7315628109) (lf 128655343566906) (lf 86321394720907)) (node (lf 3959644179) (lf 8590688336) (lf 3959644179) (lf 3959644179)) (node (lf 61026184060943) (lf 134156727894194) (lf 61026184060943) (lf 61026184060943)) (node (lf 12953526425) (lf 8657969217) (lf 12953526425) (lf 12953526425))) (node (node (lf 95667109314694) (lf 114912656949392) (lf 128658296356966) (lf 95667109314694)) (node (lf 8117288054694580748428) (lf 66528037642343) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 62126769446929) (lf 974963) (lf 62126769446929) (lf 62126769446929)) (node (lf 103366643761306) (lf 3342661) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 16443416725) (lf 12013756563) (lf 12013756563)) (node (lf 19596214316) (lf 129758144315562) (lf 19596214316) (lf 19596214316)) (node (lf 133602945163411) (lf 136904768684216) (lf 133602945163411) (lf 133602945163411)) (node (lf 138551351550108) (lf 138548129792016) (lf 138551351550108) (lf 138551351550108)))) (node (node (node (lf 10268844169) (lf 14564270279) (lf 138550143057966) (lf 10268844169)) (node (lf 119307817394327) (lf 1810525) (lf 119307817394327) (lf 119307817394327)) (node (lf 1400875) (lf 132506990543024) (lf 1400875) (lf 1400875)) (node (lf 35737953558581) (lf 1056879) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 112159850864778) (lf 15906513101) (lf 138550948364346) (lf 112159850864778)) (node (lf 102814874558603) (lf 133606435250403) (lf 102814874558603) (lf 102814874558603)) (node (lf 495422350444249102) (lf 68727597867123) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 1531963) (lf 3227907) (lf 1531963) (lf 1531963))) (node (node (lf 6493974569610265067656) (lf 7718199315) (lf 138553901154406) (lf 6493974569610265067656)) (node (lf 1812127759) (lf 16712016103) (lf 1812127759) (lf 1812127759)) (node (lf 132504104607919) (lf 974903) (lf 132504104607919) (lf 132504104607919)) (node (lf 35738222026797) (lf 3252619) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 117108525703317) (lf 1777753) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282355879) (lf 132507057873101) (lf 12282355879) (lf 12282355879)) (node (lf 133053122240658) (lf 8255332459) (lf 133053122240658) (lf 133053122240658)) (node (lf 70373106712624) (lf 131951596797976) (lf 70373106712624) (lf 70373106712624))))) (node (node (node (node (lf 1204363) (lf 178126521466952) (lf 1277980) (lf 1204363)) (node (lf 204823) (lf 8120901657) (lf 204823) (lf 204823)) (node (lf 100617059360903) (lf 138554573168844) (lf 100617059360903) (lf 100617059360903)) (node (lf 531455546046595094) (lf 68727731888189) (lf 531455546046595094) (lf 531455546046595094))) (node (node (lf 11476770955) (lf 15772262603) (lf 128655075131446) (lf 11476770955)) (node (lf 7969822186296669536392) (lf 16980353237) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 129205167022219) (lf 64329148424243) (lf 129205167022219) (lf 129205167022219)) (node (lf 66524816023577) (lf 8658067577) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 3154239499) (lf 1712209) (lf 138551351017536) (lf 3154239499)) (node (lf 837755303000948874) (lf 4353927054535982596134) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96768768655502) (lf 136355885498580) (lf 96768768655502) (lf 96768768655502)) (node (lf 549471593488007194) (lf 3178789) (lf 549471593488007194) (lf 549471593488007194))) (node (node (lf 3422773267) (lf 7852433491) (lf 133057014022256) (lf 3422773267)) (node (lf 88521223381137) (lf 4501501009324950700074) (lf 88521223381137) (lf 88521223381137)) (node (lf 132504104607889) (lf 4722911483302723125304) (lf 132504104607889) (lf 132504104607889)) (node (lf 106115557187741) (lf 100065222246416) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 10134560903) (lf 14228750536) (lf 138548935098396) (lf 10134560903)) (node (lf 450583) (lf 119311240331416) (lf 450583) (lf 450583)) (node (lf 1908903) (lf 7449960551) (lf 1908903) (lf 1908903)) (node (lf 101717107859607) (lf 139104127525053) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11476885643) (lf 1679437) (lf 138550679928886) (lf 11476885643)) (node (lf 1946378259) (lf 16980353181) (lf 1946378259) (lf 1946378259)) (node (lf 1433647) (lf 134706483585203) (lf 1433647) (lf 1433647)) (node (lf 12416639129) (lf 1056889) (lf 12416639129) (lf 12416639129))) (node (node (lf 79174434898054) (lf 132505178579089) (lf 1982578) (lf 79174434898054)) (node (lf 103914386186389) (lf 127558852591782) (lf 103914386186389) (lf 103914386186389)) (node (lf 35737416622097) (lf 991351) (lf 35737416622097) (lf 35737416622097)) (node (lf 102816351084699) (lf 3178821) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10403111059) (lf 16443449557) (lf 138554706460786) (lf 10403111059)) (node (lf 88521156264080) (lf 129207851638955) (lf 88521156264080) (lf 88521156264080)) (node (lf 11289920815357093109778) (lf 136905574121688) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 105565801365660) (lf 126453501706256) (lf 105565801365660) (lf 105565801365660)))) (node (node (node (lf 11208417415) (lf 5436416071) (lf 126455514972206) (lf 11208417415)) (node (lf 100065692762246) (lf 1728667) (lf 100065692762246) (lf 100065692762246)) (node (lf 1908921) (lf 132507057856721) (lf 1908921) (lf 1908921)) (node (lf 101167352037526) (lf 139104060407996) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 112709673787531) (lf 14027432139) (lf 131953878499386) (lf 112709673787531)) (node (lf 3959644171) (lf 8590655568) (lf 3959644171) (lf 3959644171)) (node (lf 216198623455920142) (lf 134156727763122) (lf 216198623455920142) (lf 216198623455920142)) (node (lf 16711688377) (lf 1056833) (lf 16711688377) (lf 16711688377))) (node (node (lf 1187857) (lf 131955422757008) (lf 131956831289446) (lf 1187857)) (node (lf 8117414157133615939732) (lf 136905372803303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953460911) (lf 7986896951) (lf 12953460911) (lf 12953460911)) (node (lf 102816283967642) (lf 3211601) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 64877092290582) (lf 14161240211) (lf 14161240211)) (node (lf 1368103) (lf 129207784521898) (lf 1368103) (lf 1368103)) (node (lf 133603213598867) (lf 8389615731) (lf 133603213598867) (lf 133603213598867)) (node (lf 1581121) (lf 100065759117336) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13490069641) (lf 15638012103) (lf 102266795671606) (lf 13490069641)) (node (lf 119307817394325) (lf 8389369941) (lf 119307817394325) (lf 119307817394325)) (node (lf 58827831894059) (lf 132506722107568) (lf 58827831894059) (lf 58827831894059)) (node (lf 35737953558553) (lf 1007735) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 112160656171146) (lf 14027432077) (lf 1572928) (lf 112160656171146)) (node (lf 10537361547) (lf 15705358563) (lf 10537361547) (lf 10537361547)) (node (lf 495421800352890894) (lf 139104933028083) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 67624059232283) (lf 3293443) (lf 67624059232283) (lf 67624059232283))) (node (node (lf 7674566190327676371080) (lf 1522279351851835410) (lf 131957099724906) (lf 7674566190327676371080)) (node (lf 1745010702) (lf 136905372803273) (lf 1745010702) (lf 1745010702)) (node (lf 132503030849681) (lf 2039929) (lf 132503030849681) (lf 132503030849681)) (node (lf 35738222026781) (lf 3187075) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 116558434312338) (lf 729173) (lf 116558434312338) (lf 116558434312338)) (node (lf 11745419399) (lf 139104127639757) (lf 11745419399) (lf 11745419399)) (node (lf 133053390676114) (lf 8255332411) (lf 133053390676114) (lf 133053390676114)) (node (lf 106115490054320) (lf 136349643374616) (lf 106115490054320) (lf 106115490054320))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104e0a981550825 0x104c1f2815107d5 0x11ce18584488827 0x105e22b830d082d) (w 0x105c18583130831 0x105e0a781fc8617 0xb2223ac0ad03a5 0x4340ca4477857a)) (q (w 0x6840c144798332 0x11ee09181488307 0x65a23ec0fb0271 0xada23fc093020e) (w 0xcac1784481848e 0x12160a881fc8907 0x121e1a7835908b5 0x12261a7835d0859))) (q (q (w 0x122e1a683510849 0x122c216835b08b5 0x123608f813a8917 0x10ec247c283056d) (w 0x11d60ec84748923 0xc62249c08501c9 0xcfc19b449585f6 0x111c0f3843c892f)) (q (w 0x7b40f584308933 0x58c10244998932 0x2ec05f80088937 0x25e0378096893b) (w 0x10b224fc2ab041d 0xd3c21d44a18506 0x129619f83728947 0x74a253c10f06e9)))) (q (q (q (w 0xbc0e844a983d2 0x48c17a44ab83a6 0x12be19f8334895b 0x57620e815d08d5) (w 0x111220ec33f06dd 0xb3a258c3b7075e 0x10b2259c10105b2 0x42416744b5875e)) (q (w 0x12e60848148896f 0x103e0f081df081d 0x51a25dc3af08b5 0xebc23444bd82ae) (w 0x5c40ca44bf8766 0x89418f44c18122 0xa0c20d44c38442 0x131e19e8364898b))) (q (q (w 0xd92264c1e503f1 0x30407744cb850e 0x9c015805c899b 0xc6c11e8304899f) (w 0x47c09f4305863e 0x134e09581d689a3 0xf1c1efc3df0771 0x226ac0f50002)) (q (w 0x6221dcc3bb0772 0x5b40e043bb82d6 0x13660d1818689af 0x61226dc14b03f5) (w 0x7640fc44dd82d6 0x138607b818689bf 0xffa271c14b03f9 0x106a272c19f0342))))) (q (q (q (q (w 0xd9220dc43b023e 0x6840fe44e78346 0x13ae17d82f289d3 0x127a276c2fb0721) (w 0x2140c2449f854e 0x13be0b68184810b 0x7fa278c26b04c5 0x7640fd44f38352)) (q (w 0xcf619e845289eb 0xfc226fc4df03a5 0xd9a27bc419029e 0x54427b44f9850e) (w 0x104c27b44fb825e 0x13f60d1844489ef 0x13fe18c81150639 0x140616980fb058d))) (q (q (w 0x140e1b7811706e5 0x81c00083df079d 0x80c0888200879f 0xf7e0b981988407) (w 0xe22282c17303ad 0x9bc1c845078676 0x142e19f83908a13 0x83a286c38d03e9)) (q (w 0xedc223401f803e 0x87410a450f8752 0x144e12582b68a23 0xf9a28ac1df03f5) (w 0x382208c411008a 0x72c0634517815a 0x21c07040c780ea 0x146e0b983388a33)))) (q (q (q (w 0x1476111821b059d 0xd1a264c3ab0991 0xec40fc451f865e 0x148e0b1831a8a43) (w 0x802292c2d7063d 0x2cc070452781d2 0x13e616a84f88a53 0xbda295c2ff05e1)) (q (w 0x22413c452d8456 0x14c604782788a5f 0xb2a299c08f01c1 0x584102453585b2) (w 0x14e614e82b28a6f 0x65a29dc2a50565 0x14f60498103035e 0x81a29fc1e70a4d))) (q (q (w 0xdec1d243d587aa 0x150e0f685268a83 0xad22a2c04101c9 0x6d41024547848e) (w 0x139e14384e68a93 0xdd22a5c16303fd 0x153616e82cb021a 0x6e165801b0429)) (q (w 0x127c285454f8592 0xf4e1e982068aa3 0xe422a9c27d0565 0xa7415a42a7854e) (w 0x155e113820e8aab 0x15660ca80170325 0x13da2adc06d0101 0xecc28944f783ee)))))) (q (q (q (q (q (w 0x15761db82b28a27 0x13e2298c35d0a61 0xa1429744f9875e 0xefe1df80008a5f) (w 0x21e0c3c10001 0xf1c07a4001877a 0x3d61e480f4877b 0x81e1f083d1040d)) (q (w 0xefa000c3dd0001 0xf6c1e943bf87b6 0xf161e683c4878f 0x147a1e0c3cd0781) (w 0xd440c1426b84d6 0xf261a684f88307 0xbc21e6c35d0a5d 0xbc09543d1844e))) (q (q (w 0xf6e0f081fa87a7 0x6121e5c3bf0795 0x69c0fc43dd811e 0x138e271831c87c3) (w 0x136e16b84db063d 0x39227cc1e9072d 0x764290451f811e 0xa1c04382768a5f)) (q (w 0xd2e1a584c68abf 0xe92263c25b04ed 0xdfc1d2456186fa 0x15961a285028ac7) (w 0xe422b3c08701c9 0x15ae1a285698606 0x74a2b6c3450721 0xd1c1c8456f82d6)))) (q (q (q (w 0x142613685088ae3 0x15ce18e82230635 0xa6a2bac2390459 0xbf41e8457785d2) (w 0x8d411882e487a3 0x8d60da85268463 0xb96062822b0535 0xb2a27fc2fb09fd)) (q (w 0xa6a10fc2d1043e 0x7a40ea45798a2e 0xcdc1c681d28af7 0xbec24184ec8afb) (w 0x15fe0be81d68907 0x125611082250929 0x74a05ec0bd03a9 0x20c07243d387a6))) (q (q (w 0x160e0b981928b03 0x2a4055806b0101 0x161615282b480d7 0x83a2c3c19b03f1) (w 0x812154c2ad0552 0x904183458982ce 0x136e2a384da8b17 0x6622a3c1ad03fd)) (q (w 0x9f415b458d82fe 0x66c13e83728b1f 0x164619d81f90566 0xb26164821d0a9d) (w 0x164e1458289041d 0x8122bcc4c70af1 0x4441ba45958372 0x6e41ba45978636))))) (q (q (q (q (w 0x14ae113852a8b33 0x7440ea807502f9 0x16760b881988b37 0x165a2cfc1b106e9) (w 0x15722cbc2fb05c2 0x6428845a184fa 0x168e0f084da8a23 0x74a116c22d0535)) (q (w 0xcfc28145a582e6 0xbf617e820e8b4f 0x83a2d4c345041d 0x15b4107456b8ad6) (w 0x1424146456d893e 0x742146c2fb092a 0x6b410045ab83d2 0x1254284820e8b5b))) (q (q (w 0xb64291449585f6 0x16be10882788a13 0x15c610683010ae1 0x16c616e81bb06e9) (w 0x64a2d9c20d0605 0xe2c0ff45b582d6 0x16de0b181b706e2 0x148a2dcc1b706e9)) (q (w 0xd222dbc2e10b6e 0x16f61b885bb84de 0x2211dc23b0079 0x7522dfc01700e6) (w 0x4840ea45c1824e 0x171608e813a8b87 0x10b22e3c2a50ab9 0x48c0eb45c9834e)))) (q (q (q (w 0x173614282b68b97 0x3d22e7c15103f5 0x3040ea45d1829a 0x9bc13483328ba7) (w 0x175e02681468bab 0x5222ecc14f07b5 0x40416545db825a 0x177e0b085488bbb)) (q (w 0x7422f0c1010285 0x4f22f1c1d500ea 0xb4c16345e581ee 0x179e27082d0858f) (w 0x2211bc23704a9 0x5e419c45e980e2 0x17b60aa83da8bd7 0xfa22f7c2af080d))) (q (q (w 0x1841f645f182a6 0xe361c683488be7 0xb422fac11f0381 0x16d22fbc013002a) (w 0x79429045b581ee 0x136604484d88bf3 0xbf226ac19d09a9 0xa441ca42fd8986)) (q (w 0x5e414a82f70392 0xcfc19a833300f2 0xbcc11c82f68987 0x17f602283ec8bf7) (w 0x17fe047835d04ed 0x180621980b3080d 0x180e21b80b30815 0x1816229853b080d))))))) (q (q (q (q (q (q (w 0x181e2fd830705e5 0xe5c1c98273068d 0x41c04981988c13 0x87e10f82148333) (w 0x50a305c2bd0595 0xb42306c111021a 0x92c226460f8422 0x184617d831a8497)) (q (w 0xe4a19ec33d089d 0x9041814613867e 0x185609182f68483 0x81230bc1230c19) (w 0xae41734619836e 0xe4c120839485cf 0x175e07f85d68c37 0x94a30ec1f503a9))) (q (q (w 0xc5e11e8223062e 0x17a40088017028d 0xe5a30fc1970326 0x43c1b84621893e) (w 0xd2413784a68c47 0x82412c46258c46 0xedc0fe425784ae 0x51c015812c84b3)) (q (w 0x444086860d025b 0x174e0f585d28c4f 0x123a314c1e903fd 0xb5c18d448f875e) (w 0x18b615780ee8c57 0x127a317c3b70749 0x6dc31442df85be 0x18ce0b186288c63)))) (q (q (q (w 0x83a31ac1b706e1 0x4540a3463784a2 0xebc23846398596 0x6b40c9463b8752) (w 0x18fe0d683748c7b 0x1906141828507fd 0x50a142c28507f5 0x1c40bf46438056)) (q (w 0x51a322c1970326 0x9bc17e46438c86 0xbf61ba830506e2 0x191e08a810f028d) (w 0xafa324c2e10609 0x79c100464b8202 0x79c0bc464d8372 0x38a036c06d0ab6))) (q (q (w 0x2cc0e1464f8166 0x1236188848c8387 0x8ea1c6c2730719 0x3b42ef40298052) (w 0x1936074864c8477 0xf6a153c343054d 0xe9c1a543438756 0xe9e1da85ec8697)) (q (w 0xf821dac35d09cd 0x12fc24843db875e 0x12461d884e287c3 0x14a271c3510bcd) (w 0x1762028c0510006 0xd3c2af40538756 0x157e1d4858489cf 0x136a2c2c3b70b45))))) (q (q (q (q (w 0x41c2c644db876e 0x11dc15e801a8b1b 0x8f611e82548037 0x51a23bc12d0285) (w 0x65a2d1c04101ee 0xc409445d98022 0x1912178c2f305e2 0x87c16842f38216)) (q (w 0x179e24f8394843f 0x18fa2f6c243007d 0x1bc0e946518b7a 0x13ce0b184f28ca7) (w 0x7fa32ac0fd0285 0x2bc1e0465782ae 0x41416040b18162 0x196e06281d68cb3))) (q (q (w 0x52232ec15b0ca9 0x5cc0e8404d809a 0x160c00b81948cbf 0x16cc1a3401782e6) (w 0x3ba1a3c61b0c12 0xb8c10745b382c2 0x176600985d88cc3 0x88e111822106e9)) (q (w 0x522331c1730691 0x4540a04665820e 0x1be03781d68ccf 0x64a1a5c2870695) (w 0x4140cb46698212 0x19b6082821e8cd7 0x18fc0cb809d0129 0x151c10081150216)))) (q (q (q (w 0x19be0ab85e08a8f 0xdd2338c2830565 0x19ba339c3710b76 0x3f40cb466f8246) (w 0x95233bc1af0ceb 0x19e618d831f0602 0x19ee22480fb0845 0x1156189831108a9)) (q (w 0x83a33ec33f06e1 0xdf421a467f849e 0xd6c22c468186fe 0x5b41ab81848d07) (w 0x23c04383f68d0b 0x10b407d845a8d0f 0x61e047818688b7 0x65a0c1c16b0305))) (q (q (w 0x90c18346898206 0xc1e16e85b88487 0x104e27d84130885 0x51a188c3110895) (w 0xc8432244fb81fe 0xde418483a48d17 0x1a3e09281448d1b 0xee22fbc5f7043d)) (q (w 0xb5c1b843b9816e 0x7841d581f88d23 0x1a4e11382f48757 0x51a1d5c1a10755) (w 0x3a42a446958082 0x4b609685e08d2f 0xe922f0c1570d2d 0xb6430846978912)))))) (q (q (q (q (q (w 0x1a6e1db81fa8d33 0x16c20dfc1bf0749 0x164c1ba469d8b26 0x1a7e0dd830105c2) (w 0x35a0e1c1df0385 0xcfc1ca46a180f6 0x45c30886268d47 0xee605a83b88c4f)) (q (w 0x19fa352c2bd0985 0xc742b9867f854e 0x58c30846a785f6 0x18d616e86348d53) (w 0x1aae0248047077d 0x1a8a356c07902f1 0xc72120c6130482 0xdec31746af85f6))) (q (q (w 0x87e15e821e8d63 0xdd2359c2e1063d 0x93c31b46b585c2 0x187e321861e849f) (w 0x56c31346378212 0x190e07e861e8c4f 0x15cc31046b782b6 0x15b61e8856c8d73)) (q (w 0x19f235dc0fd0c89 0x15541cb46bd822a 0x1afe10e82ce8aab 0xdd2360c55306e9) (w 0x1b0e0d982db0516 0x7e217ec2fd0635 0x1b16223842f0342 0xacc363c28308a1)))) (q (q (q (w 0xd3c1aa846c8d93 0x5be1e5816e8d97 0x3dc0d0818309bd 0x1144211843f028e) (w 0x3dc1dd41838182 0x3cc28781828777 0xf2e28f84228307 0x147c21644df8082)) (q (w 0x1b3e26f81828d9b 0x108c368c0450a3d 0x1b3e36784150da7 0x52c21184e9087d) (w 0x143c36784e988a2 0x1b5604186768d9f 0x3dc09b46d781ca 0x20c0ea8197023a))) (q (q (w 0x38c07281d9015a 0x1b660a7813783f6 0x2236bc6d7082a 0x51c0a281070242) (w 0x1b5c02085fd082a 0x187a36bc43f0982 0x11436c46db820e 0x1b5a36ec4150db3)) (q (w 0x48405e46d78a1e 0x144c0ad844c817b 0x13d627a80bc8dbf 0x52c370c045026d) (w 0x143c36b86df082a 0x190c36e46d7887e 0x11fc27a80088dbb 0x105227ac14b0982))))) (q (q (q (q (w 0x1b740a584f50dc2 0x1b3c36b8283088a 0x61a27ac50f01e6 0x74a2d1c51f0b46) (w 0x614056816b0a5e 0xf9c0d0808f0a66 0x65a297c34f07d6 0x1b7e08586dd8b02)) (q (w 0x13d41f646e18bfa 0x14be29783f289eb 0x13d627a81af0d9e 0x684367c5c70805) (w 0x17e420146e38506 0x1024346840a8bf3 0x57c07b85c708f6 0x147c2d181870082))) (q (q (w 0x143c37182830bf2 0x7d40e944098912 0x74c0ec86c48b47 0x6140b580e1015a) (w 0x102421781a1011e 0x51a204c4890a1e 0x5642d183bb0a8a 0x1014141853a8777)) (q (w 0x1b3a202c447088a 0xf0c05c45f98506 0xf0e03380018002 0x39407080f9008e) (w 0x23c29d8187030a 0x3e614185f90342 0x1822fcc1bd08a6 0x1206013802b0902)))) (q (q (q (w 0x14f40fa85c10011 0xa0c2e384068b83 0x1b16093861c8d1b 0x1144346c68d08a5) (w 0x1b3e287840501ce 0x17fa27ac4f501ce 0x191c20a46e384b6 0x1b9e09a80410dcb)) (q (w 0x10a22d0c5a106e5 0x141c2d046e985c2 0x2e41e283d88a0f 0x7ea05cc06904be) (w 0x9f41ba83c58dce 0x14cc01080b90bfe 0x141c14f84230a3e 0x16441c44507874a))) (q (q (w 0xf9c0aa86e88713 0x97612e80008b23 0x17fc13c8021001a 0x108c047851f0a66) (w 0x108c1e2851e8b43 0x168413e8375074a 0x16440fd43c58a0e 0x4cc0a384148a0f)) (q (w 0x4ce0a5804101ee 0x7ea0b7c06702dd 0x6740b781890266 0x16460068021037a) (w 0x342c883c30309 0x8405c808f04f6 0x141c28f8533037a 0xacc13e827f06ea)))))))) (q (q (q (q (q (q (q (w 0x53c09d43c386ee 0x109c09184150822 0x1b9209dc11d07ce 0x17fc13e83750bfa) (w 0x14cc02080210172 0x6f41e1829f0a3e 0xde409d80b986ee 0x74c0ec83c50742)) (q (w 0xa7e06481bd03ae 0x2e21e1c14f03f5 0xf442c940b98192 0xdc41ba832d0c0e) (w 0x10ac213813b0a0e 0xde41d0829f0172 0x48c22540b986ee 0x7541e585fd082a))) (q (q (w 0x2e61bc80b903b2 0x2e406481bd0789 0x2e628784f501ce 0xcbc06d80290535) (w 0xdc41ba85bb013e 0x1042fe84150c8e 0x76427a80e70a3e 0x143c27a80e7053e)) (q (w 0x6ec06084230172 0xd74211409f89ea 0x105204fc09f0173 0x27c22940c98da2) (w 0x20c33a8414813f 0x2b407180e1008a 0x4ee07383ed0366 0xdc404e810f032d)))) (q (q (q (w 0xf160d9829f86e6 0x9e0ea802701b5 0xb840a184f703f5 0x7640e4810f022a) (w 0xdd429e8009004e 0xf1433185bb00fa 0x6cc26080e702e6 0x64c04e84a6804f)) (q (w 0x143c09d8027032a 0x9e04f84f50366 0x10aa04fc30b0749 0xe2209dc35d06aa) (w 0x14cc211430b83ca 0xbf617082fc8713 0x100a1e2c0ad0711 0x154c1b944118992))) (q (q (w 0x8be117820e8993 0x1872185c30b080d 0x155c09545078246 0x75432382e30062) (w 0xd04197829b03ea 0x1042d1837306ea 0x113a197c51f0aa6 0xcbe197830b06ee)) (q (w 0x101a026c1230099 0x143c1978557854a 0x108c27a8027078a 0x16861ae83dc8b23) (w 0x168c208861d82d6 0xf1401385910336 0x112426d844c878b 0xdd2208c313061a))))) (q (q (q (q (w 0x164610784db85c6 0x5642eb46758b26 0xf161e284528baf 0x6540cb81730c49) (w 0x2b40d980e10106 0x1b9e0b985a28dcb 0x522374c1e5080d 0x2402581210c4a)) (q (w 0x1304208841508fe 0xd5422746eb8366 0x1bae37586ed874a 0x8e07b8023027d) (w 0x1ba407985570dd5 0x1b9637286e70a1e 0x1304374c53d0011 0x1182375c0c50366))) (q (q (w 0xddc37586e70b82 0x6cc26086e506f2 0x130406286e88b83 0xf142e084528dcb) (w 0x9e21f84f5004e 0x10541e2c5fd0795 0x128625082b289eb 0x114a184c3090899)) (q (w 0x1b242e0c407054a 0x191c2a985988d93 0x1704211851f0082 0x154e07680e909ea) (w 0xfd22e0c16305f9 0x57417e46d18da2 0xecc217846b0da2 0x6e407685530752)))) (q (q (q (w 0x154e31d86c882bb 0xfb20aec0e902ba 0xb842cc424b8496 0xad4159824b04fa) (w 0x3a42ab83a901da 0x112215ac02708a6 0xad42a945578626 0x1b02013c02701d2)) (q (w 0x1b0602082b58c8e 0xf2a368c2dd059d 0xa7436984150d82 0xad42fe84148d83) (w 0xa741f3851f0082 0xad6013850f0d82 0x60a099c1330a3d 0x60e287804109d2))) (q (q (w 0x60c1ee81a10d99 0x128421f80c90912 0x9c0b5850f053a 0x6840c240c9856a) (w 0x111c2178471011e 0x32429741838912 0xc2c21f40c9856a 0x13ec00442b581ce)) (q (w 0x7d40ea81590242 0x23c0bb80e50082 0x5dc283846082ef 0x8ba0bbc37706f2) (w 0xdcc1ea82e304e6 0x9f4140827f06ea 0x14cc02480b10b8e 0x1054047840701ca)))))) (q (q (q (q (q (w 0x2c621f829302ee 0x143c14e82b50846 0x114c01380c901ce 0x39c14983ba82ef) (w 0x9c0bb84890192 0x3e422841f5811e 0x10140de81f5082a 0x60c24480c901ce)) (q (w 0x7d6287816b02ee 0x6f407c84090829 0x3e6244850f080a 0x60c07c81f50859) (w 0x5ac06480e702ee 0x34c06681d28193 0xdcc13e8538819b 0xa4c0e9850d0a1e))) (q (q (w 0x5de01380c9019a 0x105207cc0f908a1 0x3e423884090bf2 0x143c0bb84050912) (w 0x9c06480cd01e6 0x3e61bc842e8193 0x168a0bbc1bb0191 0x1282066c0cd0526)) (q (w 0x9c287829d07ba 0x5dc0b584890336 0x32601380cd0192 0x13220bbc2730cc5) (w 0x5dc287829d0366 0x220c1c0270192 0xfca05ec47f017a 0xfb20fac2830db2)))) (q (q (q (w 0x8be07380c90dae 0x8bc14181f50889 0x39c05e84150a1e 0x6bc01380c901a6) (w 0x2f606481710306 0x60c05e86cf01e5 0xa7a05ec027019a 0x3a40bb85530356)) (q (w 0x9e05e815d004e 0x64c04e84a70aa5 0x5740d58027032a 0x1092013c0bd01d2) (w 0xa3a05ec35d06b2 0xdcc1b8826d044a 0x336186844c8193 0x34e27285c907ed))) (q (q (w 0x57627284fd07f1 0x4ac06d82ff0079 0xe5c0be800700f6 0x1c4053403d8d46) (w 0x12941a2817d0ab6 0x5de00e81bb0a06 0x29e00e81bb014d 0x3d20c1c19b082d)) (q (w 0x12140fd81a503c6 0x60c09b41f582a2 0xf5c1264137829e 0x8641e3820703ea) (w 0xa8c1ca833b06c2 0xacc15b829d0542 0x61c09981fc8307 0xf40e941338342))))) (q (q (q (q (w 0x174c15781eb0182 0x16c308403d81e6 0x112416b82fb0632 0x16e1888313019a) (w 0x127c0fd81d90d45 0x61e0a884a50516 0x96c0c385ff0851 0xb7417082bf0666)) (q (w 0x5dc13e80a106e2 0x178a050c0e7067e 0x7d60be80070256 0x5f411c80790535) (w 0x7d40e5838f0606 0x8662c98176840f 0x39c05082070602 0x862050c027082a))) (q (q (w 0x9c07380a105fe 0x142c15582188143 0x112c1be844e8433 0x4ec126c3a5045f) (w 0x164c24f829b044e 0x30c03c81770516 0x39c050821902fa 0x9c20a803d00b6)) (q (w 0x5de1e981d08143 0x11342c382e106e1 0x5dc0ec838b0b9e 0x4540304219882a) (w 0xdd404b8011062e 0x164c0dd801d014e 0x17b41ca83450102 0x74c25582930186)))) (q (q (q (w 0x173c226408185fe 0x86417d808103b2 0x9c20a803d01ce 0xa4c0e940818142) (w 0x59418d4097872e 0x173c22680a785c2 0x20404b821983b2 0x9c20a803d0142)) (q (w 0xbec2264081887e 0xada04bc311061a 0x1a7c05340a18496 0xedc1d98443014f) (w 0x9c040803d04db 0xfcc0d083e6807b 0xc4176812a8103 0x74c1cb826b0536))) (q (q (w 0xabc0f580c1072a 0x4cc228426b8ba6 0x10fc099c4890846 0xf601e827f8962) (w 0xa0601882ed0ae9 0x1a8c1cb84f10536 0xabc0f580c1072a 0xbfc330429f8ba6)) (q (w 0xdcc1a283a5045e 0x31414d42b586ea 0x98c11c81030012 0xa242c98197093e) (w 0xd5415a809d0516 0x6cc2608187089e 0x8e4053844c8473 0xa6a02dc41500b6))))))) (q (q (q (q (q (q (w 0xb8c2d4423989e2 0x98e2c9837506e6 0xaac13981b30ce9 0xbd2144c3970726) (w 0x86414442b58456 0x1a2202dc41500b6 0x10fa10cc1b30126 0x130414f80f300b6)) (q (w 0x9b4013803d0366 0x1304013829f01e6 0x60a02dc03d0366 0x1b2c22884070506) (w 0x105437281d302e6 0x2202bc05704d6 0x3140e581838ab2 0x11240b286988397))) (q (q (w 0x9b61888313019a 0x24141810b0901 0x6540eb809b08a2 0x13040b98583002e) (w 0xb04296824c8137 0x131c17242898cd6 0x20c12682b5071e 0xa0c29e80090512)) (q (w 0xa2636584c108a2 0xa22115c22b0011 0x932172c0270392 0x9363658009024e) (w 0x26c172855903ae 0x105402b81cb04da 0x12c421f84c1004e 0x9c02d826b01e6)))) (q (q (q (w 0xf601e81af007a 0x75202dc32d05ed 0xa841ea409b8256 0x17940cb40f38546) (w 0x75628f841e8397 0x114c20382a50821 0xa8e2a084528543 0x23c172c529080d)) (q (w 0x39c17bc4330846 0xc2e01e830189ea 0x4ca186c13501c5 0x20c0e543198962) (w 0xf4219431b81ca 0x1294087864486c3 0x6cc35a438f86ea 0xc3618681fa8727))) (q (q (w 0xb5c1ba809d0cd5 0x6cc18980cd0892 0x7ec0f084528777 0x149411e862a878f) (w 0x15041ac83ef0d86 0x52c27b814f07ea 0x103c0fd423d878e 0xd642c28448878f)) (q (w 0xa8c203844d054a 0xa8e1e3815108a6 0x10541dd823d01ce 0xf1e2fe831a847b) (w 0xe4c14582e10cf1 0x6cc1e3814b09ee 0xd8411e84150776 0x145420343938616))))) (q (q (q (q (w 0xbec14585508777 0xe04227844b094a 0x11340ef81c506fe 0x54409884070c02) (w 0xf5e30080e287ab 0x39c1eac3bb07aa 0xf420a823d0726 0x8f61b0830b0366)) (q (w 0x6bc15e81050c89 0x14c229809705e2 0xc44185843307da 0xf420a83130892) (w 0x18040ef830c8617 0x10cc18580e7080e 0x38a185c03d082a 0x17f4228834f037e))) (q (q (w 0x53c1f641bf83f6 0x105411e8433037e 0x101a0dfc30b007a 0x1a9c225423d83be) (w 0xdfc1c08453089e 0x180422681c506f6 0x1032098c14b0262 0x1abc225430b8c9e)) (q (w 0x4c41eb430d889a 0x39c1dd8151047a 0xf420a8433037e 0xbec128867e807b) (w 0x10fc1db803c8263 0x6fe32c8644807b 0x8f617d850b05e2 0xbd43578573046d)))) (q (q (q (w 0x4dc1e2425185f6 0xedc20a85fd07da 0xbd61db8484826f 0x1aac07a81e303f5) (w 0xbd40ce8533015e 0x7f2057c151076e 0x16ea0cec3b7026a 0x1a441ba828b0036)) (q (w 0xc4413681bb05ae 0x6e1898449019a 0x101c15081e508a5 0x6840ce851e83c7) (w 0x18ba0cec01b08a2 0x8fc33042a186ba 0x4541a0806300ba 0xa6a031c37506e6))) (q (q (w 0x164c15482270dc6 0x74031827d0516 0xddc1bc844f0896 0x114c060819b0542) (w 0xe1c0fc423f8082 0x74031827d0566 0xa841bb844f0376 0x114c1db8041047e)) (q (w 0xa7a031c19d0a3e 0x18c0f582af0d42 0x2c42d140638182 0x66c29980ad065e) (w 0xe940fc82a5076e 0xd741db845303ca 0x1132058c4070846 0x2c421180a7015e)))))) (q (q (q (q (q (w 0x4dc0ce8063080e 0x147c20a8423007a 0x18e1db81330846 0x2be00e810b00b9) (w 0x2ba058c08b01c1 0x5cc2c181d70056 0x91c032402b806a 0xdc413e8115056e)) (q (w 0x9d4055406586e6 0x7403285bb0692 0x86400480350056 0xd626080c1076e) (w 0x59416c81050235 0xe9418980cd0892 0xac227801d06ee 0x11441a7853d0012))) (q (q (w 0x3041db84c1006a 0xa7a015c1af08a6 0x7ac13581d302e2 0xae20a80c10056) (w 0x31401ac0c30011 0x5cc1bc86ec80cb 0xedc36285a30896 0xedc0c340af88a6)) (q (w 0xdc411482388187 0x88c08a849f04a6 0xc6a02ec05f00ba 0x159403541338082) (w 0x4cc02e80370b26 0x11340a8801d0186 0x19400d80af014e 0xac29e84c10012)))) (q (q (q (w 0xf420a813700c6 0x75c08584ce8037 0xa2201bc1730b06 0x9b400e8037049a) (w 0x6c228868d00ae 0x1941db84c10012 0x4dc031802b0a7a 0x18c0d7803d082a)) (q (w 0xae0d285208037 0x12402380b509a9 0x39407081f9029a 0x114c047834303c2) (w 0xedc20a84330846 0xdfc22740378036 0x36401d826280af 0x11340a8869b03b2))) (q (q (w 0x23c28b81bb014e 0xdc21182af078a 0x36201bc415007a 0x164c055405d83e2) (w 0x1ec06a801d0076 0x1f413980d6803b 0xdd41b982e3041e 0x18e0d9859303e2)) (q (w 0x10cc20a805307d9 0x2ec374405388a6 0x18e0318065817e 0xab401d806500b9) (w 0x6c01e805300c6 0x6cc131403b806e 0x176087867c80a7 0x2640ca819702fe))))) (q (q (q (q (w 0x14f4004803901aa 0x7415881b3071e 0x33411e8310803b 0xfb40a783c68073) (w 0x14f424e801c80c7 0xabc029803900c6 0x6c20a803d0076 0xbda00ec0370366)) (q (w 0xa8a01bc01d0036 0x10541db843303c6 0xe41ea84328073 0x105400e80370366) (w 0x118a00ec01b076e 0x23407240378836 0xac09a85d1077e 0x4d407180b7016a))) (q (q (w 0xe5a015c1e10686 0xe60ec81df0bde 0xe434d814b0d31 0x11240158453012e) (w 0xc44066843308a2 0xefa015c4150626 0x23404581970046 0x8e07180e50106)) (q (w 0x112a01cc2d9063d 0xee4058403b85f6 0x3d418d80490d56 0x76c12c819b077a) (w 0x10541db81fb03ba 0x1ae41c0803a807b 0x7640f08453074a 0x1ac201dc14b076e)))) (q (q (q (w 0x19c3554049869e 0x47c2fa8023038a 0x66c0d2830d0ba2 0xedc15b81f9048e) (w 0x8e0a8814b0506 0x113c22581310619 0x114c011837f0702 0x11341f6803b0092)) (q (w 0x53c0a8814b069e 0xac2198451007a 0x105400d801d0632 0x7625581828037) (w 0x47c2fa85b5027d 0xae164854c8047 0x164c01dc1bb0d69 0x12618883a4807b))) (q (q (w 0x14e21181a108a1 0x18e1ac835508b1 0x19619986ad0669 0x622015c2d70055) (w 0x10fa033c0fb06b6 0x3dc307401b8036 0xd5c1a9842480d7 0x1f4341842a80fb)) (q (w 0x266024841480fb 0xe0423040a780fa 0x1552055c6810872 0x3b41258177040e) (w 0x29c05581e90402 0x122057c01b0b6e 0x58c1a340b180fa 0x2c4055862903d2))))))))) (q (q (q (q (q (q (q (q (w 0x2be20a801b015e 0x1132058c08f0311 0x2c2061c3b30b6e 0xebc25a843b02da) (w 0x59c2fe813c81ab 0x11b406a86290296 0xebc06184bf08b6 0x1f420a83110036)) (q (w 0x2be00d81b5015e 0x119206ac5bd0b31 0x2bc053837706fa 0xb1c06a40a7889e) (w 0x11bc23280fb0576 0xc441d4842f08ba 0x29c31d81b900fa 0x1f620a801b015e))) (q (q (w 0x29e0f481b50401 0x1582057c1e70469 0x1054188844b0276 0x16dc23140d9889e) (w 0x71a07ac46508be 0x47c0b685430c06 0x6e42db8429086e 0x62407b85348263)) (q (w 0x10ec25f816d011e 0xe6420a8131085a 0xebc1d480f50736 0xb0c03e80d90766) (w 0xac23541318036 0xae1d483b30c76 0x4c423385b708d9 0x6c1d983af0056)))) (q (q (q (w 0x4c606c807d0586 0x17f42db851f0851 0x4d60da86288267 0x29c076813308a1) (w 0x10541d983af0056 0xb0c03e813101b2 0x6d4319402b8036 0x36619f806480fb)) (q (w 0x4c6188848b0749 0x4ce225838103a9 0x4de21983810895 0xac15f80d90261) (w 0x1142098c137082a 0x364098813b875e 0x12206cc02b057e 0x6d424d41318912))) (q (q (w 0x6e416e867c827f 0x105400d8131029b 0xb2a098c0d90056 0x54608a814f8216) (w 0x59e21d838108c5 0xa0c0b381b90949 0x17f4099417f84fa 0x60e20a85df0267)) (q (w 0x4c40c180ed0265 0x12fa098c4150036 0x10ea09fc13f029a 0x53420a85fd0616) (w 0xebc09f80e901da 0xac00d80d90262 0xc4433d813c81b3 0x18a40a584150bfa))))) (q (q (q (q (w 0x6c06c80a701da 0x186c1968150814f 0x7a431480a702ee 0x6c01580d900fa) (w 0x6a015c01b036a 0x6c0da807d8936 0x3661bd8434814f 0x6e407481f30a95)) (q (w 0x1b2400d80a70056 0xac00d80a701d2 0x4fe1d484528263 0x1262098c02b0262) (w 0x112c04c838106f2 0x108a0a6c1f7017a 0x2e413c8151811e 0x42c13e82cf0422))) (q (q (w 0x16540a685b105ba 0x53600d81b90402 0x60e1c083790879 0x6e4100814d03e5) (w 0x11aa0a6c02b0036 0x109a0c3c3b30752 0x2620cec41f0702 0x12242ef84150266)) (q (w 0x4c40c3814d0036 0x47c22f40998056 0x4cc024414d886e 0x26407680b9030e) (w 0xac20a801b0262 0xac01380a68133 0x163c2cc40a78132 0x61c0b081150496)))) (q (q (q (w 0x2bc36441318a92 0x2640538131030e 0xe92053c01b0056 0x9c0534131830e) (w 0x126a015c02b0132 0x123425140998356 0x5fc28940498092 0x1241c0843707d2)) (q (w 0x19f42fe84bf0896 0x177c08a810b0c8a 0x6ac102814b0132 0x105401184328093) (w 0x17f422580998622 0x1240ff81d901da 0xac00d81ab082a 0x29c1c08432814f))) (q (q (w 0x29e00d81630896 0xf82099c58f071d 0x6c0d584150046 0x2ac0bf82b68047) (w 0x76422583110046 0x17f4053824b0266 0x6ac20a804901da 0x38a011c02b0036)) (q (w 0x17f401183b30c06 0x150c02480ed014e 0x105400d802b0356 0x186c19f82f28047) (w 0x105424683e08267 0x7fc099814b0896 0x17f4053824b0046 0x6c0d5804901da)))))) (q (q (q (q (q (w 0x1622011c4150056 0x26420a404981da 0x8c225818303b2 0x6ac02485fd03fe) (w 0x58c20a801b0056 0x8ec00d40238036 0x2662fe80e48093 0x10da053c1970106)) (q (w 0x65c07b84d10be2 0x17f418d85fd0b02 0xac0d5844b0622 0x105401180490036) (w 0x12601382048047 0x5fe0b181338356 0x6c01581ab0c66 0x24c2a341a58046))) (q (q (w 0x72c0d584c103d2 0xc4400e8173068e 0x17f4314814b0982 0x6ac0f4820101da) (w 0x8c00d802b082a 0x3542a9401d834a 0x14fc08a810b0b06 0x8c00e81330356)) (q (w 0x65a00ec01b0056 0x177c00d40238216 0xac2fe83d68057 0xae00d8543082a) (w 0x4c206ac51f085d 0x3540ea80b906f6 0x105406685df0bfa 0xae015807d0036)))) (q (q (q (w 0x15c4017832b0535 0x127c12a812909da 0x944357857305de 0x1f617d82f10b6e) (w 0xaa05cc3b30899 0xae00d81b50602 0x58c0da81350091 0x1b2024c02b0036)) (q (w 0x75c05180a904e2 0x38c07280ad0106 0x44c102814b0b8a 0x9c0da80cd040a) (w 0x10540f4823b0bfa 0x1b600d802b0092 0xa4c14c805b0729 0x17142bd859b03a2))) (q (q (w 0x52c20a85fd019a 0x1b4100802703fe 0xac02481b50476 0xf8a013c01b003a) (w 0x180c0a983e90166 0x3a436f82048057 0x12611d85fd0356 0x4f42fe802b01c5)) (q (w 0x3342fe80a701ee 0x7cc11d81ab00fa 0x7401384150092 0x8ec0d586e10036) (w 0xae00d8027082a 0x105401586e103fd 0x6c013823b0356 0x1260f4817e8057))))) (q (q (q (q (w 0x49c15a82430065 0x7a40248009018a 0x14f40d584c10456 0x106426285128067) (w 0x2742cc809907ca 0x45408581970106 0xcc10081ff02c6 0x6ac11d80510056)) (q (w 0x6e00d801d004e 0x10ca00ec2fb0a11 0x9e1fd808705ca 0xae0f4812f0036) (w 0xac10085b303fd 0xae0d4812f0036 0x25c18985090891 0x52c1e34033819a))) (q (q (w 0x6a410081ff01d6 0x10fc019802b03da 0xce14286048057 0x1862024c1630d65) (w 0x122028c16101d6 0x14415b80a1048e 0x18fc08786dc8093 0x17f40d4804904fa)) (q (w 0x3ac053404980a2 0x58c18f8205021e 0x190415b82470352 0x146097801b0092) (w 0x16e0b080eb0409 0x6a402d80510141 0x4bc00d80490c82 0x4542c186508093)))) (q (q (q (w 0xca028c1a90216 0xce024812f0036 0x114422683c90891 0xcc21f404987f6) (w 0x60c06c402b8056 0x1754171828e8067 0xbc202dc67d094a 0x441ef406d85f6)) (q (w 0x60c019846480fb 0x10f408f84648067 0x64c08581fe813b 0x8e01186288143) (w 0x28e0b182d90609 0xaa053c0ed0a6d 0x4bc20940a983ee 0x1c60388652819b))) (q (q (w 0x136206ac34f0995 0x6c41c740d986a2 0x3a61d7836481c7 0x1702075c34d06cd) (w 0xaf419940ed8b6e 0x47e1a2828e8227 0x1132093c1710011 0x10c1e0412988e6)) (q (w 0x12c347404381e6 0x3ce090865a8097 0x10ca098c12703a5 0x494296405780ae) (w 0x48c0b881d68267 0xadc18a81fc826b 0x1cc07e859c827b 0xdfc21941538a36))))))) (q (q (q (q (q (q (w 0x4f609e83a482ff 0x4c209ac1350011 0xdec21941318b86 0xc3c225418388a6) (w 0x1dc19c41a58892 0x4440a3407780ea 0x71606080da8357 0xfcc21d83a708d1)) (q (w 0x74633d80d88397 0x10820eac6850865 0x68c271415d82ba 0x76e170859e83af) (w 0x15ca0eec3090895 0xebc01b41df85f6 0x78631a82be806f 0x1af20f1c1010da1))) (q (q (w 0xbc32f41118222 0xcf422841e58b4a 0x3f4306819683e3 0x7de008866483e7) (w 0x6dc2de82e10b71 0x9da0fec5b705c2 0x168421142078d0e 0x8a62d083f68433)) (q (w 0x8d600180070129 0x8e61328069079d 0x196a037c17100dd 0x6c40ca423d82e6) (w 0x90e08482d0847f 0x1ae0c4806b04f5 0x10fa0c4c01b051d 0x34c0ae424d876e)))) (q (q (q (w 0x94616b854e82bb 0xb0a12ac2fb0ad9 0xb8420e854d0b2e 0x99617d862084c7) (w 0x9b61b782df0721 0xe92138c255045d 0x93413181db017a 0xb0419f826c84e7)) (q (w 0xb840ad861084db 0x9cc0d28557082a 0x19ec09c427384c6 0x52c2198123082a) (w 0x113c08e81df06fe 0xe8426184eb04e2 0x98c0ed82fb04da 0x169c117413984e6))) (q (q (w 0x98e0d8864283b7 0x18e2136c053087d 0x11d428c42718bee 0x6a432b427383f2) (w 0x65c288837484eb 0xa2600a821484f7 0x181a10ec21d0356 0xcec07442938246)) (q (w 0xa5e14b8338853f 0x12b2150c07902f9 0xa22151c2ff044e 0xe40a382cd0436) (w 0x148201cc2d90202 0xc4c23e421b8342 0x51c28e8288854b 0x10ba144c64b0966))))) (q (q (q (q (w 0x31409842ad8b6e 0x55c0d4861e818b 0x15140a0413181fa 0x6b402882048283) (w 0x4e624a813880a3 0x83c00f822100c1 0x514085847a803f 0xc8c13b42218246)) (q (w 0xe6419283b48563 0x17b4349803e8597 0xb5e020858085a3 0x5c416fc01b0129) (w 0xa7412682b285c3 0xa3c1048303072e 0xdc4339827d04de 0x72408a815b06ea))) (q (q (w 0x11ec36d84bd03ee 0x24c2ec819102e6 0x35a137c18d024e 0xfc0f582af0182) (w 0xabc0e2405f80be 0x17c078805903d6 0x4e40b4405982c2 0x105402c822f0152)) (q (w 0x26420a40598732 0x594126809e80bf 0x46c02c805f02c2 0x89411182090bb2) (w 0x894167867300c6 0x3c0c8808302e6 0x1fc0c6826f0032 0x5c409380930416)))) (q (q (q (w 0x133202cc18d09b6 0x18a404d85ad02c2 0x84c11c405f83d2 0x8c4023832904f2) (w 0x93415980e501c2 0x114c14282bb00be 0x5ac22784490896 0x24c137800b0106)) (q (w 0x11540938063031a 0x9da02fc173045e 0x14ec023800100d2 0x4fc07280e1050a) (w 0x20c0de805f0706 0x5cc03180930016 0x97413b4001824e 0x14ec07280e1008e))) (q (q (w 0xb442f940478752 0x7240f581150786 0x179c1b8802b03b2 0x113412983450766) (w 0x114c2958255041e 0x6f42278285008e 0x3c2ec800b0106 0xb040c6809300b2)) (q (w 0x4093817300c6 0x644368826f082a 0x1972000c1270032 0x164c04a400b8242) (w 0x6600182e0801f 0x15aa005c0010016 0xda40c480c9041a 0x400180c4808f)))))) (q (q (q (q (q (w 0xb5c3334059882a 0x6440c681730ce6 0x52202fc0010242 0x1a60c880010242) (w 0x1a401680250489 0x95c007838d0716 0x4540ac837506e2 0x2c001817102e6)) (q (w 0x17c02c8001031a 0x6440418141082a 0x2e20a80010242 0x2c09780190001) (w 0x40d881968003 0x2c0c586248017 0x9ac077400b82e6 0x8c0b08001001f))) (q (q (w 0x6a400d820103fe 0x2a200cc1e904ea 0x1052011c0190c76 0x1952011c02304ea) (w 0x2a420a402582ae 0x8c0e48025005b 0x6400580190c76 0xfc2a2801e8017)) (q (w 0xa3c11a80ef0412 0xdc4050834103ce 0x43c08586730b3e 0x6c0ca808300a2) (w 0x6b4005863d01fa 0x8e03880088033 0x640f480258956 0x2c0d681950ab2)))) (q (q (q (w 0x156401281948033 0x18ec01640258016 0x6407e802503d2 0x2e0d4800b0326) (w 0x105407681870151 0x191200cc1ad0262 0x142a012c10b0222 0x11c06383310aee)) (q (w 0x8d402d80c905c6 0x65c322833f0cfa 0x38c098801b0c7a 0x16dc01281ff03da) (w 0xb600c81ad0016 0x3bc01f8055003d 0x7fc0f68205046a 0x38c1478209035a))) (q (q (w 0x7e098801b0016 0xecc21b814d0381 0x7c11f816b0152 0x7642db8131082a) (w 0x2c05581ad03fe 0xd141c581bf05e2 0xb4081862300ba 0x4c400c802503fe)) (q (w 0x2a200cc1ad0016 0x4c420a8019097e 0x6c28c83fe803f 0x13cc0f6840d0166) (w 0xebc21d863b003e 0x2c09884150152 0x16dc09f400b8032 0x65a00fc13b0033))))) (q (q (q (q (w 0x4c03e40018002 0x960b984788027 0x6a000c0010325 0x794011402d8cee) (w 0x424095806e8047 0x16fc28d82bf0012 0x1c16f403f845e 0x6542c1803f0242)) (q (w 0xfc11e822f002e 0x8bc00b8583032a 0x8bc28b8504802f 0x6ac095403f8106) (w 0x4c0018017031e 0x8b2009c03f045e 0x45c25b82150412 0x54c03982bf0afa))) (q (q (w 0x73400b81210012 0xfc11780130046 0x11c11a84d2808f 0x4c011803f039a) (w 0xfe00b81af045e 0xfc0d481f9088d 0xe64009802303b2 0x66c2258379045e)) (q (w 0xa0c0744013802e 0x4c08683de8047 0x1102009c017045e 0x9da00bc4310702) (w 0x11e043803f873e 0x4da028c6690035 0x2c12640138026 0x16619f833280ab)))) (q (q (q (w 0xaa00fc01f0499 0x56c01c402b80aa 0x1561db813c8073 0x109a02ec3b10749) (w 0x23c01f405f81f2 0x114c1bc844a80d3 0x118c1bc847080df 0xfe141803e80e3)) (q (w 0x1ce257833f03c1 0x4aa03ec0fb01b1 0x5401a407f82ae 0x43408b84bd059e) (w 0xafc03f862902ee 0x16ac0f481d3005e 0x7a40e9829700de 0x5609b822f00de))) (q (q (w 0xfa017c287008d 0x4c0ce808f04b6 0xcec1418364807f 0xe640d0803f066e) (w 0x5400b822f073e 0x140a01fc013033a 0xcdc12d806904fa 0x67401f8167067e)) (q (w 0xfe0378013045e 0x9f422881db00dd 0x4c2ff842c808f 0x81a034c04704b6) (w 0xafc16e867d0376 0x96c0238069095e 0x1bc009822f073e 0x1bc24b8450808f)))))))) (q (q (q (q (q (q (q (w 0x10fa023c22f008e 0xa0c0234015802a 0x5bc0c0852080d3 0x147c2d0800d0042) (w 0xc841cf853304f2 0x11c01f81bd045e 0x4c2118053011e 0x1a400a804706be)) (q (w 0x560a586948027 0xfe0028007009d 0x11e210808507f1 0x14e15f864b0259) (w 0x1a620f837f0855 0x11a03fc2b90a01 0x66c0db81b10aba 0x169c13e85930192))) (q (q (w 0xaac19f829d073e 0x15c148849702d6 0x1d414d40478306 0x3340fd407582f2) (w 0xc5c068801100c2 0x65c0f7829b05be 0x1d400581750056 0xbac24b8143082a)) (q (w 0xa3c02d826905d2 0xdb408a810f0232 0x1a8c0ec8399044a 0x142c17f859305f6) (w 0x60c19f80470a06 0x1d424b402b80ae 0x142c0d884c305d2 0x60c023802b0cfa)))) (q (q (q (w 0x96c103405b80ae 0xac33e81b100b6 0x142c1cf82ff0b26 0xcfc023850304fa) (w 0xae09b80570306 0xc7a023c5ff0845 0xb642ee815b0512 0x15e18881a5082a)) (q (w 0x77202dc10104e1 0x9b410c405780ae 0x1d6088863080c3 0x1632022c04507e1) (w 0xea407a4095800a 0xf3204cc24d075e 0x24c04a409b8422 0x2562f485ca8127))) (q (q (w 0x65204fc1df04c9 0x42c16740a18366 0x2c21f40a9822a 0xb541d680ea8157) (w 0xffc2db83fc818b 0xea420083af0766 0x2b402080de818f 0x8a2056c00b0d0e)) (q (w 0x7fc0cd816b0ace 0x2b4254800b03d2 0x7fc08681470082 0x7a40ff81b503d2) (w 0xecc21440ad82ae 0x18c40b0862c8193 0x74a066c1e90406 0x5840f48203099a))))) (q (q (q (q (w 0xbb414d40d18c62 0xa840e780070256 0x13e42cd80d102fa 0x7a40058075019a) (w 0x7441fd4007815a 0x2b420a842308a2 0x108a03ac00b000e 0x13740bb40cd8016)) (q (w 0x16bc16640d18336 0x182c2cd860905d6 0x7fc086811701a2 0x1a1c00581e902c2) (w 0x1c24480ad0c82 0x1d606680750016 0x1c03a80ad001d 0x2b400d81e90406))) (q (q (w 0x16dc1d9814c800f 0x262007c415006e 0xea404e40378766 0x3e097824d001e) (w 0x1d61268007030d 0xea422e4099801e 0x93428b857a813b 0x9340b18648815b)) (q (w 0x26400780ad0c76 0xea4156400f823a 0x2b6126800b096a 0x264056808f001d) (w 0x266063824c801f 0x93400583a9085d 0x31e0b1824c815b 0x2c0fa40cd830e)))) (q (q (q (w 0x9040bd8241049a 0x4bc126800b097e 0x12d2063c0cd018e 0x5ac00585b70b42) (w 0x31c12681ff0336 0x1e41738058819b 0x184c17c807502f2 0x2c01b839d0732)) (q (w 0x5ea01bc24d097e 0x2c0668037000e 0x21201bc24d001e 0x6e404c80ad0736) (w 0x9340ff819b0c76 0xde01b80c702d6 0x70203ac3af0875 0x5ac01b81d9001e))) (q (q (w 0x7a42db80750732 0x19a03ac037049a 0x934051809d011e 0x19e03a80ad02d6) (w 0x1e419f81e100b1 0x61c0f4817902f6 0x19c126800b097e 0x135c2274037806e)) (q (w 0x1d60a582a480cf 0x16aa03cc0070499 0xecc21b408587a6 0x28e1d9840a813b) (w 0x932022c3b30089 0xecc22b40ad82c2 0x1142498098818f 0x9341b580ad0a4e)))))) (q (q (q (q (q (w 0x2cc051861b003e 0x4bc01b8085013a 0x53c0e3801f049a 0x2740b682a5018e) (w 0x113c0a5800f0732 0x21400f82410586 0x116126812f006e 0x21624b82910d45)) (q (w 0x22404284ef089d 0x6e404c8079013a 0xe6c02281ff0336 0x32400f8037049a) (w 0x11600f824d0016 0x93400f800b0191 0x274039806680f3 0x7c01b800f0732))) (q (q (w 0x93402281e903b2 0x61c00f84bf00f2 0x6dc126400f803e 0x6600c824c803f) (w 0x130c33e807f018d 0x3c1ce839b0d4a 0x9340c3800b0192 0x2c201bc019003e)) (q (w 0xdc227816d0736 0x3240c38007013a 0xde126800b0032 0x6406480c701f6) (w 0x1afa022c24d0016 0x47c1b8406785b6 0x3dc18382dd00ce 0x7c022801b006e)))) (q (q (q (w 0x4bc1268019030e 0x18ec00e824c8033 0x7600c84bf001e 0x2c25a8075013d) (w 0x47400e84bb049a 0x6431d84bf09d6 0x7a40364037801e 0x3c097824d006e)) (q (w 0xde00c863b097e 0xe741cd82c70a45 0x12fc007863b05f6 0x6425a84bb01f6) (w 0xdc15c824d0016 0x30c126400f803a 0x55c20a40198276 0x113a007c24d001e))) (q (q (w 0x7c17e401d80ca 0x3c05c813b0032 0xe9200cc697001f 0x191c1ba401f801e) (w 0x169c16e82c8806f 0xccc12d806a808b 0x17c047816b073e 0x4c0158173008a)) (q (w 0x15341b482c8808b 0x16bc1674045808a 0x9f400d8687021a 0x8740f1405f86e2) (w 0xe7c1b8805f0202 0x114196802b02e6 0xcb428182dd0026 0x11a022c013008a))))) (q (q (q (q (w 0x16412d85a704fa 0x11415f806f02e6 0x1ada022c0130056 0x3c2b14047835e) (w 0x17e0f880e880b3 0xb0a032c2bd089d 0xcb422740678642 0x1b6195844e80d7)) (q (w 0xaca037c00f056d 0x3c1b34073801e 0x1e6007836280eb 0x113a03fc261089d) (w 0x3c0fc408582e6 0x26619082c08113 0x113a04ec2a7089d 0x3c06a40a38906))) (q (q (w 0x2c62f5844e815b 0x113a059c551089d 0xc8436540b9894a 0x18e19080628187) (w 0x1aea063c113089d 0x1dc22740c98642 0x33619081fc80ef 0x1732068c60b089d)) (q (w 0x3c13940d5801e 0x38e007867081bf 0x15fa012c025089d 0xc8411740eb8642) (w 0x3e007860481db 0x24a034c32100d1 0x87c22740938642 0x116022844e81df)))) (q (q (q (w 0xfaa02fc32100bd 0xac00f40818102 0x9b403c845081e3 0x35612380d480f3) (w 0x1ba02fc05f08a1 0x19c2fb40f58496 0x3de0a181470246 0x86c0a581d9013d)) (q (w 0x39207cc1a104b2 0x4d200ac259002a 0xd60838133006a 0x34207dc24f0639) (w 0x4a407840d185ba 0xde02080368207 0x6c4082827b059d 0x69400f410585ba))) (q (q (w 0x6ec01b851e820f 0x322085c423006f 0x38a064c01b035e 0x234045864f0086) (w 0x92407084070866 0x1bc22883ed0c02 0x10fa021c4510506 0x284005816b0386)) (q (w 0x14a429980830846 0xac21984070c02 0x9e01380438086 0x10628f80410441) (w 0x8a045c23b004d 0x122403c4023869e 0x2361aa801e80f3 0x112019c033003d))))))) (q (q (q (q (q (q (w 0x8cc11c404581da 0xc9c0c240a1842e 0xad2086c1a101d2 0xb5c0f9410f824a) (w 0x1684060856e8223 0x1a142e38433080e 0x1642060c087033e 0x7a089c2a30c2e)) (q (w 0x10420a41158186 0x2b615880ac822f 0xa140558451034e 0x46608a80870186) (w 0x1a416581a30b41 0x1c0ae80ac80d3 0xddc229845100d2 0xa1408c86870032))) (q (q (w 0x84412140198186 0x9e420a8067034a 0x69c248809705f6 0x1a6061845101aa) (w 0x69c034834b08a5 0x154226808708a2 0x11441d080c3034e 0x1a60558019050a)) (q (w 0x1a422881a30845 0x1a1c0ea8422812f 0x692056c09700d2 0x3e4033809b03ae) (w 0x14840ec80c081ab 0x113421180d508a6 0x114434383a100aa 0xa14061801900d2)))) (q (q (q (w 0x1c02f4019812e 0xa140568019087e 0x2a200cc0970186 0x21406f40558422) (w 0x194138405f834e 0x96c14f80c680d3 0xbe0d3834f005e 0xd3c14280ab003e)) (q (w 0xcec15784ec812f 0x124412780e9004e 0x122056c2fb013a 0xd3c0d380ad012e) (w 0x10fc142801908a2 0xe1401140498016 0xd3c00f81a707b6 0x124229843f012f))) (q (q (w 0x10fa024c4510016 0x2c00c804900be 0x21409b404988a2 0x10fc1a7805d0026) (w 0x2c00c84510092 0x97c13380228093 0x9e400683c107b2 0x39405b80b509ce)) (q (w 0x21c02f84330a32 0xe8c0558451034e 0x8e00c82850092 0x362024c06509c5) (w 0x26c024405d858a 0x196011842280bf 0xbc22680c50891 0x25c22980f9003e))))) (q (q (q (q (w 0x640698451050a 0xbe03280230912 0x112202fc1a300bd 0xb4c354844d05aa) (w 0x68c02f843f00ea 0xbc228801f0306 0x643438489050a 0x7a017c0650046)) (q (w 0x1874009407582ce 0x1d404bc1a3003e 0x8c2448065005e 0x6402f8450805f) (w 0x17e03280230d0e 0x114408b807d0891 0x17e032802f00be 0x1c0b5815d0309))) (q (q (w 0x122400f80710026 0x8c3438489012e 0x4e02f8065005e 0x844024805d0891) (w 0x108c1e680570346 0x1a1c00c801308a2 0x43413b40138046 0x4e00983fa8033)) (q (w 0x3403980a100dd 0x9dc07080e50042 0x4c0828448801b 0x4e1ae842306b2) (w 0xa14010c00d04f1 0x52009c0870026 0x4c1fd401589c2 0x48c08884b88027)))) (q (q (q (w 0x5fc07680130036 0x108c020817e8047 0x4c00d802301da 0x15413c4023822a) (w 0x114c151869c805f 0x234022802b06ee 0x8e009801b0046 0xba022c0c90025)) (q (w 0x42407b86c70746 0x1b5402280130036 0x322017c0130036 0x8a022c013037a) (w 0x1142017c423005e 0x10fc04783a30032 0xbe01780230d8e 0x6cc08480010d15))) (q (q (w 0x16c400940018026 0x19c12881dc8093 0xa2c211804100ab 0x421980130092) (w 0x10613e80488003 0x1041d182270af1 0x14a4203828b0552 0x4c0248593011e)) (q (w 0x108c024828b00aa 0x4c00d8001008a 0x1a2a000c02f0046 0x8e07e8013035e) (w 0x19dc0fb804f08f5 0x4c0118123006a 0xfc07540238266 0x48c30a82990442)))))) (q (q (q (q (q (w 0x26401180990866 0x2404886768047 0x4cc00980930026 0x11441418020805f) (w 0xe241e580dd007f 0x6f4017804180c6 0x6c00080990046 0x11c00940238026)) (q (w 0xa0c0478018805f 0x18c21f84510846 0x4c00d8001005e 0xa6402680948033) (w 0x4c30a80350cee 0x4c00d84330266 0x5ac03040358132 0x10cc30a82990b96))) (q (q (w 0xd404c80130036 0x4a402c80010046 0x6600080630032 0x641e8803d0025) (w 0x3c2011c0010132 0x64011812900c6 0x159408940358002 0x48c14985fb0b26)) (q (w 0x6c00c8023006a 0x6600080990026 0x640768063020d 0x54401040018002) (w 0x8e01b80128033 0x4a01ac53104fa 0xf600080378116 0xf2022c5e10025)))) (q (q (q (w 0xf600080450cde 0x6c01e806700b5 0x178401b403d8026 0x11e009801b0002) (w 0xf400580cd0081 0x2bc20140498002 0x92c020855f0046 0x6413e81b5014e)) (q (w 0x11c00384530092 0x2c1aa80130036 0x52000c03d0002 0x14c01c4015811e) (w 0x57c07d401982b6 0x3bc23b4039813a 0x408081590bae 0x10c01ec0130036))) (q (q (w 0x123c0e540418026 0x11e15783908087 0xc0c023804308a5 0x1ac05482150412) (w 0x14431b80ef0496 0x6bc29e802f0cda 0x6c08080010156 0x1a2021c03d0026)) (q (w 0x4c00d81010002 0x82403685688093 0x2fc01882150536 0x137c2ed81490006) (w 0x1040218001055e 0x11dc054801904e2 0x4c00d81010092 0x122402480570066))))) (q (q (w 0x3d2001c0410086 0x3442d8801904fa 0x4080803d0006 0x22001c0130036) (w 0x4c00d81590096 0xc636385788033 0x8ac00c8027055e 0x19dc29e80830122)) (w 0xc24380130036 0x33 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,115),(1,1892538),(3,16980123835),(5,1581239),(6,64877092200470),(7,16912711768),(9,152),(10,788194810338410551),(11,1053947878404218944),(12,1139547060938686647),(13,1425561),(14,1099002566376079474),(15,8188248174),(16,7919566870),(17,136903694606391),(18,102816619348082),(19,12483526800),(20,13624279181),(21,16711630971),(22,12282175638),(23,16174735535),(24,1117013667423895574),(26,136900942282807),(27,12953534620),(28,9335137998561346723954),(29,136905372663961),(31,16643964950),(34,12953444509),(35,139104597409949),(37,1058442681200550027),(59,124255217016946),(60,1116998272918913128),(63,14161174642),(64,9150449851753615007760),(66,102816619585650),(68,4362567736),(79,1139543212648005808),(81,76473450479735696176791666),(88,8338874179505261527154),(89,1139547610761724018),(92,1139547609419415666),(94,15436529783),(113,991324),(121,102816284008587),(129,1121528264047149174),(131,128658296488054),(133,1121515066686300313),(135,129758144094347),(168,1490967),(179,1117021362931589240),(204,824256600088977543),(206,1053944579600900150),(210,15705358447),(239,1139543212648112304),(277,129206240559238),(283,114912589840528),(305,136901480022191),(319,16644571318),(320,15906463915),(326,1139547061341741273),(467,563012080190840849),(469,563016478237351991),(579,16644882551),(623,1491087),(639,139104396075216),(670,12282175623),(674,1171478),(681,16913465500),(709,138554573168861),(713,136903761952921),(747,11745239175),(752,106114617417881),(776,1139543212648366256),(787,1139543209359646895),(803,15637799054),(806,1121502422637977753),(827,100617059246230),(845,4362567728),(874,100617059246103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082628,get4 s2082628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x8ac087858b0061 0xbc04180910012 0x6c00c86770a7a 0x6600184870026) (w 0x4406580cf0149 0x191c051804f0536 0x184404f810f046e 0x189c17d84ff03be)) (q (w 0x4c00d828d02b6 0x460008027055e 0x1a6c04481550101 0x1ec06d81d9087e) (w 0xa641158029089a 0x121c00981510062 0xa601380190006 0x2c417785450291))) (q (q (w 0xc400280ff052a 0x4c00d81510052 0xabc00c8003090e 0x160088001004e) (w 0x6c00082fb0071 0x38c22840118026 0xbac03b829a804f 0xa6000807f0502)) (q (w 0xe5c01484df0289 0x12c0048027053a 0x6c00285d702b2 0x9e00c81ef0026) (w 0x112422882d500f1 0xe2c174801c8053 0xa4226401d8002 0x11c19d80110006)))) (q (q (q (w 0x35c03f829b003a 0x2405d807b01ce 0x175c00081590096 0xabc009801b000a) (w 0x1142002c0270032 0x10fc22984330756 0x1600280190846 0xa2c2c982ff0165)) (q (w 0x4600080130172 0xe9c13e803b0899 0xfb41ac80130042 0x4422984490866) (w 0xc21f80130366 0x5641314011800a 0x4a00cc0130036 0x20c008401d805a))) (q (q (w 0x460028019003a 0xc05e827d0041 0x4a00cc01102a2 0x2f400c81030076) (w 0x1600180050022 0x460018487020e 0x6c36a8487007d 0x5200cc0030026)) (q (w 0x5c0b3819d0342 0x14009801b0022 0x4600c8003090e 0x7c00183590891) (w 0xc002802b034a 0x24401240038022 0x21407981990012 0x6009801b0002))))) (q (q (w 0x6a002c00304fe 0xd2004c0130046 0xd74009801b001a 0x108c004827d011e) (w 0x600180050002 0x1c2a94003806e 0x4c00d80450006 0x178400d40058002)) (q (w 0xe00180010026 0x1934007827d0215 0x6c0018007000a 0x800b0026) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h16 h31 h39 h84 h86 h90 h95 h109 h111 h125 h128 h184
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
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
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u43 := (R (R (R Z4103 u39 39) u103 103) u107 107)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2082628 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1655 u95 95) u128 128),Z3939,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z510 u66 66) u90 90),(R u48 (R u43 Z2228 43) 48),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 Z950 84),Z2793,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u18 Z1293 18),(R u63 Z3139 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1836 98),Z4035,(R u1 Z205 1)⟩,⟨Z610,(R u48 Z2342 48),Z610,Z610⟩,⟨Z1063,Z2912,Z1063,Z1063⟩,⟨Z1401,(R u63 Z3238 63),Z1401,Z1401⟩⟩,⟨⟨Z300,(R u98 Z1948 98),Z4074,Z300⟩,⟨(R u109 Z654 109),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1176 u95 95),Z2994,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R (R Z1469 u31 31) u157 157),Z3327,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩,⟨⟨Z402,(R u109 Z2109 109),Z4159,Z402⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u84 Z2691 84),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u84 Z1225 84),(R Z3092 u188 188),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1504,Z3868,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1735 98),Z3956,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 Z522 43),Z2265,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z961,(R u63 Z2808 63),Z961,Z961⟩,⟨(R (R Z1367 u31 31) u155 155),(R Z3200 u190 190),(R (R Z1367 u31 31) u155 155),(R (R Z1367 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z1887 109),Z4046,(R u65 Z227 65)⟩,⟨Z616,(R u109 Z2362 109),Z616,Z616⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z2938 u185 185),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u84 Z1425 84),(R u63 (R u48 Z3267 48) 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u15 Z317 15),(R u48 Z2029 48),(R (R Z4108 u39 39) u103 103),(R u15 Z317 15)⟩,⟨Z671,(R (R Z2641 u119 119) u123 123),Z671,Z671⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z3016 u90 90) u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1478,Z3495,Z1478,Z1478⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z2145 98),Z4163,(R u1 Z424 1)⟩,⟨Z815,Z2732,Z815,Z815⟩,⟨(R Z1232 u86 86),Z3111,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z1530,Z3902,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1746,Z4017,(R u65 Z125 65)⟩,⟨Z541,(R u111 (R u109 Z2303 109) 111),Z541,Z541⟩,⟨(R u84 (R u82 Z1007 82) 84),(R u63 Z2821 63),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1381,(R (R Z3224 u125 125) u128 128),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1910 34),Z4050,(R u65 Z239 65)⟩,⟨(R u15 Z620 15),Z2375,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1132,Z2958,Z1132,Z1132⟩,⟨(R u84 Z1429 84),(R u63 Z3271 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2056,(R (R Z4112 u39 39) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z705,(R (R Z2646 u119 119) u123 123),Z705,Z705⟩,⟨Z1191,(R u63 Z3025 63),Z1191,Z1191⟩,⟨(R (R Z1495 u95 95) u125 125),Z3633,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2158 98),Z4167,(R u65 Z446 65)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R Z2747 u119 119) u125 125),(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨Z1273,(R (R Z3119 u123 123) u128 128),Z1273,Z1273⟩,⟨(R (R Z1548 u86 86) u90 90),Z3914,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1811 34),Z4030,(R u65 Z129 65)⟩,⟨Z595,(R u111 (R u109 Z2317 109) 111),Z595,Z595⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2906 u119 119) u128 128),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 Z3232 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z282,(R u98 Z1937 98),Z4062,Z282⟩,⟨(R Z643 u45 45),Z2488,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2964 u123 123) u125 125),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨Z1439,Z3317,Z1439,Z1439⟩⟩,⟨⟨Z393,(R (R Z2062 u103 103) u112 112),Z4155,Z393⟩,⟨Z721,(R u84 Z2680 84),Z721,Z721⟩,⟨(R u84 Z1214 84),(R u63 (R u43 Z3035 43) 63),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1500,Z3706,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R u43 Z2195 43) u47 47) u171 171),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z934,Z2753,Z934,Z934⟩,⟨(R (R Z1282 u81 81) u90 90),(R u63 Z3126 63),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u160 160),Z3925,(R (R (R Z1629 u16 16) u31 31) u160 160),(R (R (R Z1629 u16 16) u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1656 u95 95) u128 128),Z3944,(R u65 Z24 65)⟩,⟨Z512,(R u48 (R u43 Z2229 43) 48),Z512,Z512⟩,⟨(R u84 Z951 84),(R (R Z2802 u86 86) u114 114),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1363 u31 31) u155 155),Z3177,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1837 98),(R (R Z4038 u39 39) u103 103),(R u1 Z211 1)⟩,⟨Z612,(R u48 Z2344 48),Z612,Z612⟩,⟨Z1064,Z2918,Z1064,Z1064⟩,⟨Z1404,(R u63 Z3241 63),Z1404,Z1404⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1950 98),Z4075,(R u15 Z302 15)⟩,⟨(R u109 Z663 109),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2997,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u157 157),Z3445,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩,⟨⟨Z404,(R (R Z2114 u97 97) u107 107),Z4160,Z404⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u84 Z2693 84),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u84 Z1226 84),(R Z3093 u188 188),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1514,Z3896,Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),Z3957,Z88⟩,⟨(R u43 (R u15 Z525 15) 43),Z2269,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u63 Z2811 63),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1369,Z3221,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z1898 109),Z4047,(R u65 Z232 65)⟩,⟨Z617,(R u109 Z2363 109),Z617,Z617⟩,⟨(R (R Z1072 u81 81) u86 86),Z2946,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1426,(R u63 Z3268 63),Z1426,Z1426⟩⟩,⟨⟨Z329,(R u48 Z2031 48),(R (R Z4109 u39 39) u103 103),Z329⟩,⟨Z700,(R (R Z2642 u119 119) u123 123),Z700,Z700⟩,⟨Z1182,(R u63 Z3019 63),Z1182,Z1182⟩,⟨Z1479,Z3560,Z1479,Z1479⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z2151 98),Z4164,(R u65 Z434 65)⟩,⟨Z817,Z2733,Z817,Z817⟩,⟨Z1235,Z3112,Z1235,Z1235⟩,⟨Z1536,Z3903,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u43 Z1754 43),Z4019,(R u65 Z126 65)⟩,⟨Z546,(R u111 (R u109 Z2306 109) 111),Z546,Z546⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u63 Z2824 63),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z244,(R u34 Z1916 34),(R (R Z4053 u39 39) u103 103),Z244⟩,⟨(R u15 Z621 15),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u176 176),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1135,(R (R Z2959 u123 123) u125 125),Z1135,Z1135⟩,⟨Z1430,(R u63 (R u48 Z3272 48) 63),Z1430,Z1430⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z2058 u103 103) u112 112),(R (R Z4113 u39 39) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z713,Z2647,Z713,Z713⟩,⟨Z1192,(R u63 Z3029 63),Z1192,Z1192⟩,⟨(R (R Z1496 u95 95) u125 125),Z3639,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2160 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z2748 u119 119) u125 125),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1274,(R (R Z3120 u123 123) u128 128),Z1274,Z1274⟩,⟨(R (R Z1551 u86 86) u90 90),Z3916,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1826 98),Z4032,(R u65 Z130 65)⟩,⟨Z596,(R (R u109 Z2327 109) u125 125),Z596,Z596⟩,⟨(R u84 Z1021 84),(R (R Z2907 u119 119) u128 128),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1394,(R u63 Z3233 63),Z1394,Z1394⟩⟩,⟨⟨Z288,(R u98 Z1938 98),Z4063,Z288⟩,⟨(R u109 Z651 109),Z2499,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2965,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u84 Z1440 84),Z3318,(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨Z399,Z2064,Z4156,Z399⟩,⟨Z722,Z2681,Z722,Z722⟩,⟨(R u84 Z1215 84),(R u63 Z3036 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1501,Z3756,Z1501,Z1501⟩⟩,⟨⟨Z486,(R (R (R u43 Z2196 43) u47 47) u171 171),Z486,Z486⟩,⟨Z935,Z2781,Z935,Z935⟩,⟨(R (R Z1283 u81 81) u90 90),(R u63 Z3128 63),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u160 160),(R (R Z3928 u39 39) u103 103),(R (R (R Z1630 u16 16) u31 31) u160 160),(R (R (R Z1630 u16 16) u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1657 u95 95) u128 128),Z3946,(R u65 Z25 65)⟩,⟨(R u15 Z518 15),(R u48 (R u43 Z2230 43) 48),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z952 84),(R (R Z2804 u86 86) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1364 u31 31) u155 155),Z3184,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1839 98),Z4044,(R u65 Z221 65)⟩,⟨Z614,(R u48 Z2345 48),Z614,Z614⟩,⟨Z1065,Z2919,Z1065,Z1065⟩,⟨Z1407,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1407,Z1407⟩⟩,⟨⟨(R u15 Z308 15),Z1955,Z4077,(R u15 Z308 15)⟩,⟨(R u109 Z664 109),Z2613,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3003,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u157 157),Z3449,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩,⟨⟨Z405,(R u34 Z2122 34),Z4161,Z405⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z2721 u181 181),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u84 Z1227 84),(R Z3094 u188 188),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1516,Z3900,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u98 Z1739 98),Z3959,(R u1 Z101 1)⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z2270 u107 107) u112 112),(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨(R u84 (R u82 Z998 82) 84),(R u63 Z2815 63),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1370,Z3222,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1901 u97 97) u103 103),Z4048,(R u65 Z233 65)⟩,⟨Z618,(R u109 Z2364 109),Z618,Z618⟩,⟨(R (R Z1074 u81 81) u86 86),Z2947,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1427,(R u63 Z3269 63),Z1427,Z1427⟩⟩,⟨⟨Z332,(R Z2034 u39 39),(R (R Z4110 u39 39) u103 103),Z332⟩,⟨Z701,(R Z2643 u119 119),Z701,Z701⟩,⟨Z1184,(R u63 Z3023 63),Z1184,Z1184⟩,⟨Z1481,Z3613,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z2154 98),Z4165,(R u65 Z440 65)⟩,⟨Z820,Z2736,Z820,Z820⟩,⟨Z1248,Z3117,Z1248,Z1248⟩,⟨Z1542,(R (R Z3906 u39 39) u103 103),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z4022 u39 39) u103 103),(R u65 Z127 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u111 (R u109 Z2313 109) 111),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2869,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3226 u125 125) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z275,(R u34 Z1922 34),Z4060,Z275⟩,⟨(R u15 Z630 15),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u176 176),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1139,(R (R Z2960 u123 123) u125 125),Z1139,Z1139⟩,⟨(R u84 Z1437 84),(R u63 Z3273 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z2059 u103 103) u112 112),Z4153,(R (R Z352 u79 79) u103 103)⟩,⟨Z719,Z2652,Z719,Z719⟩,⟨Z1202,(R u63 (R u43 Z3030 43) 63),Z1202,Z1202⟩,⟨(R (R Z1497 u95 95) u125 125),Z3641,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2163 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z2750 u119 119) u125 125),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1277,(R (R Z3122 u123 123) u128 128),Z1277,Z1277⟩,⟨(R (R Z1552 u86 86) u90 90),Z3917,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u98 Z1827 98),Z4033,(R u84 Z184 84)⟩,⟨Z598,Z2329,Z598,Z598⟩,⟨Z1023,(R (R Z2909 u119 119) u128 128),Z1023,Z1023⟩,⟨Z1395,(R u63 Z3234 63),Z1395,Z1395⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1943 98),Z4064,(R (R Z296 u66 66) u86 86)⟩,⟨Z652,Z2525,Z652,Z652⟩,⟨(R (R Z1154 u31 31) u151 151),Z2966,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1447,Z3321,Z1447,Z1447⟩⟩,⟨⟨Z400,(R u43 Z2080 43),Z4157,Z400⟩,⟨(R u15 Z735 15),(R u84 Z2682 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1217,(R u63 (R u43 Z3037 43) 63),Z1217,Z1217⟩,⟨Z1502,Z3854,Z1502,Z1502⟩⟩,⟨⟨Z498,Z2223,Z498,Z498⟩,⟨(R u84 Z948 84),Z2782,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u63 Z3135 63),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u160 160),Z3936,(R (R (R Z1631 u16 16) u31 31) u160 160),(R (R (R Z1631 u16 16) u31 31) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3949 u39 39) u103 103),(R u65 Z28 65)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u43 Z2233 43),(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨Z960,(R (R Z2805 u86 86) u114 114),Z960,Z960⟩,⟨(R (R Z1366 u31 31) u155 155),Z3187,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z1886 109),Z4045,(R u65 Z226 65)⟩,⟨Z615,(R u109 Z2361 109),Z615,Z615⟩,⟨Z1069,Z2922,Z1069,Z1069⟩,⟨Z1413,(R u63 Z3265 63),Z1413,Z1413⟩⟩,⟨⟨(R u15 Z314 15),Z2011,Z4078,(R u15 Z314 15)⟩,⟨(R Z665 u79 79),(R Z2616 u179 179),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z3015 u90 90) u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1473 u31 31) u157 157),Z3488,(R (R Z1473 u31 31) u157 157),(R (R Z1473 u31 31) u157 157)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z2125 34),Z4162,(R u1 Z423 1)⟩,⟨Z814,(R Z2722 u181 181),Z814,Z814⟩,⟨Z1228,(R Z3096 u188 188),Z1228,Z1228⟩,⟨Z1529,Z3901,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3960,(R u65 Z116 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z2271 u107 107) u112 112),(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u63 Z2817 63),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1375,Z3223,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z237 65),Z1905,Z4049,(R u65 Z237 65)⟩,⟨(R u15 Z619 15),(R u109 Z2365 109),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1129,Z2948,Z1129,Z1129⟩,⟨(R u84 Z1428 84),(R u63 (R u48 Z3270 48) 63),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z2053,(R (R Z4111 u39 39) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z703,(R (R Z2645 u119 119) u123 123),Z703,Z703⟩,⟨Z1190,(R u63 (R u43 Z3024 43) 63),Z1190,Z1190⟩,⟨Z1490,Z3632,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2157 98),Z4166,(R u65 Z443 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2745,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R Z1260 u17 17),(R (R Z3118 u123 123) u128 128),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3912,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1800 34),Z4028,(R u65 Z128 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u111 (R u109 Z2315 109) 111),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2897,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3227 u125 125) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z277,(R u98 Z1932 98),Z4061,Z277⟩,⟨(R u15 Z632 15),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u176 176),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1150 u31 31) u151 151),(R (R Z2961 u123 123) u125 125),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩,⟨(R u84 Z1438 84),(R u63 (R u48 Z3274 48) 63),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨Z353,(R (R Z2061 u103 103) u112 112),Z4154,Z353⟩,⟨Z720,Z2678,Z720,Z720⟩,⟨(R u84 Z1213 84),(R u63 Z3031 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3690,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R u43 Z2193 43) u47 47) u171 171),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z917,(R (R Z2752 u119 119) u125 125),Z917,Z917⟩,⟨Z1280,(R u63 Z3125 63),Z1280,Z1280⟩,⟨Z1606,Z3923,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u98 Z1828 98),Z4034,(R u84 Z186 84)⟩,⟨Z604,(R u48 Z2341 48),Z604,Z604⟩,⟨Z1038,(R (R Z2910 u119 119) u128 128),Z1038,Z1038⟩,⟨Z1400,(R u63 Z3237 63),Z1400,Z1400⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u98 Z1944 98),(R (R Z4067 u39 39) u103 103),(R (R Z298 u66 66) u86 86)⟩,⟨(R u109 Z653 109),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2992,(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨Z1457,Z3325,Z1457,Z1457⟩⟩,⟨⟨Z401,(R (R Z2089 u33 33) u45 45),Z4158,Z401⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),Z2690,(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨Z1218,Z3071,Z1218,Z1218⟩,⟨Z1503,Z3866,Z1503,Z1503⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u48 (R u43 Z2224 43) 48),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u84 Z949 84),Z2787,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1286 u81 81) u90 90),(R u63 Z3137 63),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3938,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
