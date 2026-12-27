import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (lf 3825606697) (lf 5436416071) (lf 1013430876934635680)) (node (node (lf 5436219409) (lf 100065759117336) (lf 5436219409) (lf 5436219409)) (lf 35737416605713) (lf 13960339658) (lf 131957302051020)) (node (node (lf 963870386017198226) (lf 136352327729216) (lf 963870386017198226) (lf 963870386017198226)) (lf 101167352135830) (lf 7852433491) (lf 136904768684216)) (node (lf 4362346525) (lf 35738221912093) (lf 136903761928345) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3457387) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 14564270217) (lf 128108608643239)) (node (node (lf 10134659219) (lf 113260167282716) (lf 10134659219) (lf 10134659219)) (lf 11289668611578937106450) (lf 101553901283135817486237712) (lf 16175169744)) (node (node (lf 119307817394313) (lf 133055269191766) (lf 119307817394313) (lf 119307817394313)) (lf 66524816023577) (lf 16443416725) (lf 8657969249)) (node (lf 88521223381137) (lf 4362592303) (lf 14832853195) (lf 3440955))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (lf 1417261) (lf 120410416439435) (lf 13282196226605859799080)) (node (node (lf 117108525670547) (lf 136351119769646) (lf 117108525670547) (lf 117108525670547)) (lf 4094074931) (lf 132506252353681) (lf 16309313715)) (node (node (lf 3959644171) (lf 128658296356966) (lf 3959644171) (lf 3959644171)) (lf 136902151184553) (lf 972895731106496662) (lf 3383707)) (node (lf 160532187676712) (lf 96718788228421268019740704) (lf 121510733389981) (lf 3293509))) (node (node (node (lf 95118293082253) (lf 85771570872336) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 14832771277) (lf 1630362445917274154)) (node (node (lf 3691175955) (lf 119859250413626) (lf 3691175955) (lf 3691175955)) (lf 9002857885867424759956) (lf 120410953392339) (lf 2039929)) (node (lf 103914654638221) (lf 11584834534455803985946) (lf 66526963769369) (lf 3522847)) (node (lf 100617059377319) (lf 47834057990151) (lf 778319) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 7047094345) (lf 194621209362531)) (node (node (lf 936836693155217544) (lf 117657945423896) (lf 936836693155217544) (lf 936836693155217544)) (lf 62126769446929) (lf 53331750412365) (lf 1974385)) (node (node (lf 48929945346069) (lf 123159127523406) (lf 48929945346069) (lf 48929945346069)) (lf 1515577) (lf 7852499029) (lf 1990843)) (node (lf 6509830169) (lf 106115557187757) (lf 9150593986187708924056) (lf 3326259))) (node (node (node (lf 891803995751907463) (lf 3342701) (lf 891803995751907463) (lf 891803995751907463)) (lf 10994736881380184383498) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 12013723795) (lf 126454307012636) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 123709085573321) (lf 64329148424243)) (node (node (lf 7969822190145161576596) (lf 126458467762266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 48934106488855) (lf 3187075)) (node (lf 123705863938193) (lf 516155) (lf 1810525) (lf 3178813))) (node (node (node (lf 11476770955) (lf 3506553) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 1053962173398212746) (lf 136904835915977)) (node (node (lf 117110136316053) (lf 113261912113206) (lf 117110136316053) (lf 117110136316053)) (lf 4094074901) (lf 8855446076609772716176) (lf 2007157)) (node (node (lf 102814874558611) (lf 1884262) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405433594008) (lf 53332287348821) (lf 3277077)) (node (lf 12081004712) (lf 106115490054304) (lf 1008927827197329564) (lf 3342663))) (node (node (node (lf 918828892453707914) (lf 105562780467216) (lf 918828892453707914) (lf 918828892453707914)) (lf 11745444006) (lf 14832738445) (lf 129207851638955)) (node (node (lf 5838659591) (lf 131953878499386) (lf 5838659591) (lf 5838659591)) (lf 31339772698647) (lf 133605361377491) (lf 13872528070710125199448)) (node (lf 8117288054694580748428) (lf 12685107371) (lf 123709622509769) (lf 3260709)) (node (lf 127005875314855) (lf 12027736546106405347334) (lf 106390194929471084095537232) (lf 3391835)))) (node (node (node (node (lf 2617319431) (lf 3506535) (lf 2617319431) (lf 2617319431)) (lf 15637881001) (lf 14027399367) (lf 16242229475)) (node (node (lf 936836693155217544) (lf 128653061865496) (lf 936836693155217544) (lf 936836693155217544)) (lf 32439284441139) (lf 62128917192783) (lf 13577380161132188991568)) (node (node (lf 119307280507029) (lf 133054732320846) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558553) (lf 14832804051) (lf 133056612221114)) (node (lf 18143888220177) (lf 106115557138589) (lf 50033349713947) (lf 3473719))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 58829979607051) (lf 62129454243913)) (node (node (lf 14161436819) (lf 136349911810076) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 123709085573265) (lf 1666395641519685682)) (node (node (lf 1269787) (lf 136354072559706) (lf 1269787) (lf 1269787)) (lf 136902151184567) (lf 12617996332616565440534) (lf 3285391)) (node (lf 123708011454617) (lf 1581121) (lf 53332555767837) (lf 3375425))) (node (node (node (lf 13624500363) (lf 3359103) (lf 13624500363) (lf 13624500363)) (lf 11611234445) (lf 7315497035) (lf 136904835670185)) (node (node (lf 954862087519248530) (lf 126456051843126) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170901) (lf 63227623530515) (lf 1675405039931916340)) (node (node (lf 120409073868947) (lf 1917034) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 53332287348761) (lf 3522841)) (node (lf 56628540153895) (lf 1679561) (lf 6510338135) (lf 3490127))) (node (node (node (lf 647185) (lf 123154966773776) (lf 647185) (lf 647185)) (lf 11745444006) (lf 5436465227) (lf 62129722712141)) (node (node (lf 118207768879251) (lf 113262583201856) (lf 118207768879251) (lf 118207768879251)) (lf 11437260579666835849238) (lf 1089990970954121427) (lf 136905641238745)) (node (lf 2214813719) (lf 846779546229620890) (lf 119311441666201) (lf 3211559)) (node (lf 127005875298439) (lf 127008023060679) (lf 123709890961617) (lf 3539291)))) (node (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (lf 58827026571307) (lf 14564335817) (lf 1612345848116297798)) (node (node (lf 3422740499) (lf 1245208) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 62128917192777) (lf 132507057856721)) (node (node (lf 101715631349909) (lf 123159664394326) (lf 101715631349909) (lf 101715631349909)) (lf 35737953542169) (lf 16443449557) (lf 210015311609918)) (node (lf 35736342700049) (lf 864795044787617948) (lf 12765570287405265141786) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 3178869) (lf 900812294652502150) (lf 900812294652502150)) (lf 129204361715851) (lf 120410416455883) (lf 57731273269289)) (node (node (lf 86321931657363) (lf 105564793733166) (lf 86321931657363) (lf 86321931657363)) (lf 1089971177462849682) (lf 132505178579089) (lf 16443662515)) (node (node (lf 6107144219) (lf 131956428636256) (lf 6107144219) (lf 6107144219)) (lf 106115288703129) (lf 118211661586583) (lf 3449251)) (node (lf 1008911880453062808) (lf 35737953509409) (lf 123709890978005) (lf 3178821))) (node (node (node (lf 112709673787531) (lf 3473791) (lf 112709673787531) (lf 112709673787531)) (lf 15906218125) (lf 14027432139) (lf 1925227)) (node (node (lf 1677910023) (lf 1490998) (lf 1677910023) (lf 1677910023)) (lf 16443187381) (lf 63228026183699) (lf 136355885498580)) (node (node (lf 981886983818403978) (lf 136355683172466) (lf 981886983818403978) (lf 981886983818403978)) (lf 32439015923739) (lf 66526963769429) (lf 3408159)) (node (lf 56628540137479) (lf 1630279) (lf 6376087631) (lf 3277139))) (node (node (node (lf 647175) (lf 133050571571216) (lf 647175) (lf 647175)) (lf 62125695688745) (lf 114912858300615) (lf 1639371844329504812)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 101717107859607) (lf 1089990970954113170) (lf 136905574121688)) (node (lf 10551960982613844508694) (lf 35738222026781) (lf 136903762026649) (lf 3309867)) (node (lf 1035927981531652230) (lf 127008023044231) (lf 123709823844560) (lf 3318163))))) (node (node (node (node (node (lf 141838208024582) (lf 3539297) (lf 141838208024582) (lf 141838208024582)) (lf 3288670217) (lf 5973286983) (lf 1859683)) (node (node (lf 114909770817677) (lf 102264782405656) (lf 114909770817677) (lf 114909770817677)) (lf 62126769446957) (lf 13960339654) (lf 131957302050988)) (node (node (lf 963870386017198214) (lf 1572928) (lf 963870386017198214) (lf 963870386017198214)) (lf 828762948696850582) (lf 5704933397) (lf 1121530463204868280)) (node (lf 6509830173) (lf 11658617006051033448476) (lf 9150593986187843240136) (lf 3162419))) (node (node (node (lf 11208417415) (lf 3539307) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 15638012041) (lf 128108608413863)) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (lf 11289920813158069854226) (lf 123709085573325) (lf 16175136976)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 94300641405253634983526424) (lf 9003002018649834406036) (lf 8657969217)) (node (lf 106113677893785) (lf 532543) (lf 14698569931) (lf 3473723))) (node (node (node (lf 2885902347) (lf 3375481) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 129206509461643) (lf 136905372803303)) (node (node (lf 117110136283283) (lf 1425454) (lf 117110136283283) (lf 117110136283283)) (lf 7852171315) (lf 8855446076609906966728) (lf 16309182643)) (node (node (lf 6107127819) (lf 131956831289446) (lf 6107127819) (lf 6107127819)) (lf 136902151184537) (lf 118761685827734) (lf 3162383)) (node (lf 1417385) (lf 106115557171361) (lf 123709890928797) (lf 3342661))) (node (node (node (lf 112710479126669) (lf 95667175669776) (lf 112710479126669) (lf 112710479126669)) (lf 3154468903) (lf 15906513101) (lf 1630361895557480490)) (node (node (lf 5838659603) (lf 123157785346106) (lf 5838659603) (lf 5838659603)) (lf 1499191) (lf 133605092925651) (lf 66528306077785)) (node (lf 103914386137229) (lf 11584834533905444192282) (lf 123709622509781) (lf 3178789)) (node (lf 96218610196615) (lf 56630151012359) (lf 1843297) (lf 3490135)))) (node (node (node (node (lf 9799024774) (lf 3408231) (lf 9799024774) (lf 9799024774)) (lf 11342766217) (lf 5436416009) (lf 194621209395299)) (node (node (lf 114358941221000) (lf 119856968712216) (lf 114358941221000) (lf 114358941221000)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 62129722695761)) (node (node (lf 48932092846103) (lf 126457662455886) (lf 48932092846103) (lf 48932092846103)) (lf 35737953558581) (lf 6241820693) (lf 1925339)) (node (lf 4362346513) (lf 106115557187741) (lf 1794139) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3285391) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 58829979639883) (lf 127008761233574)) (node (node (lf 14161207443) (lf 128653330300956) (lf 14161207443) (lf 14161207443)) (lf 133602945179827) (lf 132505178595529) (lf 63228563054643)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 12617996333166656897094) (lf 3195139)) (node (lf 123708011454621) (lf 4228309039) (lf 53332555817045) (lf 3277117))) (node (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 1679437) (lf 136904835915945)) (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (lf 7852236853) (lf 1728595) (lf 66528306159701)) (node (node (lf 120407060603027) (lf 131957099724906) (lf 120407060603027) (lf 120407060603027)) (lf 9150418326558640242840) (lf 66526426882133) (lf 3375385)) (node (lf 1368103) (lf 12953551008) (lf 1008927827197264028) (lf 3342667))) (node (node (node (lf 139275) (lf 113259361976336) (lf 139275) (lf 139275)) (lf 11745444006) (lf 15906480269) (lf 15772246187)) (node (node (lf 5838921751) (lf 133053390143546) (lf 5838921751) (lf 5838921751)) (lf 30239992635415) (lf 120410953375891) (lf 13872528070710125199416)) (node (lf 8117414157133615939732) (lf 12550824107) (lf 136904298930391) (lf 3309861)) (node (lf 100617059360903) (lf 118211393167559) (lf 106390194929471084095537184) (lf 3440987)))) (node (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (lf 15637749897) (lf 14564270279) (lf 16242262243)) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (lf 63225610018867) (lf 53331750412305) (lf 13577380161132188991536)) (node (node (lf 101715631349911) (lf 136353267253326) (lf 101715631349911) (lf 101715631349911)) (lf 66524816023607) (lf 16443416787) (lf 1056863)) (node (lf 35736342732817) (lf 106115557073053) (lf 12765570287955625001034) (lf 3506487))) (node (node (node (lf 92919001391241) (lf 3506545) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498123) (lf 12175256455500821782538) (lf 62129454243881)) (node (node (lf 7748434236364146507923) (lf 1277980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 132505178595473) (lf 1666395090623021106)) (node (node (lf 1946378259) (lf 1785946) (lf 1946378259) (lf 1946378259)) (lf 101717107875993) (lf 119311441748167) (lf 3293443)) (node (lf 123708011454609) (lf 35738222010417) (lf 53332555702301) (lf 3440961))) (node (node (node (lf 909820593553113227) (lf 3383707) (lf 909820593553113227) (lf 909820593553113227)) (lf 15906218155) (lf 6241787981) (lf 1080992019110232232)) (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 16443154611) (lf 63228026216531) (lf 136905641320661)) (node (node (lf 120409073868939) (lf 133057014022256) (lf 120409073868939) (lf 120409073868939)) (lf 33539064487979) (lf 66526426882121) (lf 3244315)) (node (lf 30239724199943) (lf 1745097) (lf 6510338127) (lf 3244369))) (node (node (node (lf 385035) (lf 126453501706256) (lf 385035) (lf 385035)) (lf 35737416622125) (lf 5436465223) (lf 62129722712109)) (node (node (lf 100615582834823) (lf 117660629778496) (lf 100615582834823) (lf 100615582834823)) (lf 11437260579116744491030) (lf 981902380739747986) (lf 136905641238713)) (node (lf 270363) (lf 1548349) (lf 136903762043033) (lf 3309863)) (node (lf 819750800968704134) (lf 127008023109831) (lf 123709890961569) (lf 3178845)))) (node (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 15638077641) (lf 1612345848116297766)) (node (node (lf 5570224147) (lf 100066027552796) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 53331750363153) (lf 132506990739664)) (node (node (lf 119307817394325) (lf 126458199326806) (lf 119307817394325) (lf 119307817394325)) (lf 66524816023605) (lf 14564368533) (lf 8658034801)) (node (lf 53328528744465) (lf 851282596235411612) (lf 121510733439179) (lf 3309881))) (node (node (node (lf 1138699) (lf 3277173) (lf 1138699) (lf 1138699)) (lf 1053944579064430763) (lf 129206509478091) (lf 66528037642281)) (node (node (lf 99516071190675) (lf 117659421818926) (lf 99516071190675) (lf 99516071190675)) (lf 1089973376486105234) (lf 132506252353737) (lf 134706483716307)) (node (node (lf 50031738724379) (lf 133055940280416) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 118761685926086) (lf 3482023)) (node (lf 1008911880453030032) (lf 96718788228421268288241712) (lf 123709890977997) (lf 3195205))) (node (node (node (lf 95118293049483) (lf 3506559) (lf 95118293049483) (lf 95118293049483)) (lf 1062952877763674252) (lf 14832738507) (lf 59930565173291)) (node (node (lf 3691192343) (lf 105565599039546) (lf 3691192343) (lf 3691192343)) (lf 12685058197) (lf 12470404365078758055954) (lf 136355885498548)) (node (node (lf 981886983751221386) (lf 1982578) (lf 981886983751221386) (lf 981886983751221386)) (lf 94902964506261946789871642) (lf 53332287332377) (lf 3440927)) (node (lf 10846928735012546469894) (lf 47834058006599) (lf 778331) (lf 3342675))) (node (node (node (lf 647215) (lf 136349106503696) (lf 647215) (lf 647215)) (lf 35737416622097) (lf 114363102478534) (lf 132507057873101)) (node (node (lf 118209782145159) (lf 128655746220096) (lf 118209782145159) (lf 118209782145159)) (lf 100617327796375) (lf 1744981) (lf 136905574121656)) (node (lf 1318945) (lf 33539064504349) (lf 136904298930377) (lf 3457327)) (node (lf 1384489) (lf 963883583378350214) (lf 123709823844512) (lf 3375457))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 7047028807) (lf 63229100089443)) (node (node (lf 114909770817673) (lf 105563317338136) (lf 114909770817673) (lf 114909770817673)) (lf 35737416572945) (lf 13893189830) (lf 130307833036972)) (node (node (lf 963870385950048390) (lf 117661569302606) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352037526) (lf 6241853525) (lf 1990891)) (node (lf 2214797329) (lf 11658630518499183001628) (lf 8265118743802991411352) (lf 3277107))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 10994520702001000833034) (lf 1663051) (lf 127558852821190)) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (lf 11289920815357093109778) (lf 132505178595533) (lf 132506990739664)) (node (node (lf 6789122479188201341064) (lf 1753174) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94300641436780481642561560) (lf 1761367) (lf 8657838145)) (node (lf 123705863938201) (lf 4228341815) (lf 14698504347) (lf 3506491))) (node (node (node (lf 5033385995) (lf 3424633) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 1053955576194228362) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (lf 4094107701) (lf 8265082710607389065360) (lf 133605898215603)) (node (node (lf 6107389979) (lf 133056342933606) (lf 6107389979) (lf 6107389979)) (lf 136901614182553) (lf 118211594469526) (lf 3244303)) (node (lf 1482921) (lf 106115490054304) (lf 123709890863261) (lf 3162439))) (node (node (node (lf 112711552868493) (lf 100065222246416) (lf 112711552868493) (lf 112711552868493)) (lf 11142112670088899674150) (lf 14027432077) (lf 15906726059)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 31339772796967) (lf 118211795902611) (lf 66528305946681)) (node (lf 121508719730837) (lf 103916399648939) (lf 136903762043093) (lf 3195173)) (node (lf 127005338443943) (lf 56630687883271) (lf 53332555800657) (lf 3539287)))) (node (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 7047159881) (lf 133606435250403)) (node (node (lf 114359947894924) (lf 123155503644696) (lf 114359947894924) (lf 114359947894924)) (lf 91882494649641645356941328) (lf 53331750412361) (lf 62129722695729)) (node (node (lf 84628054252200188107210772) (lf 128656685744206) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136309) (lf 7852433429) (lf 1925307)) (node (lf 6509830161) (lf 103916399665309) (lf 51133398278171) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 96218878664843) (lf 50033081278475) (lf 1908841)) (node (node (lf 12013756563) (lf 131951865233436) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 114912858284177) (lf 1666395641519816786)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719529) (lf 12617996333166656897046) (lf 3227907)) (node (lf 106113677861009) (lf 516151) (lf 53332555817037) (lf 3309885))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 5436448843) (lf 136905372803273)) (node (node (lf 954848893111279762) (lf 119858981978166) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416622771) (lf 50033618231379) (lf 66528306159669)) (node (node (lf 102814874558603) (lf 133056611369066) (lf 102814874558603) (lf 102814874558603)) (lf 9150449853405433495704) (lf 53332287348809) (lf 3424537)) (node (lf 30239724216359) (lf 12953518240) (lf 995415378645057692) (lf 3408207))) (node (node (node (lf 139271) (lf 117657408552976) (lf 139271) (lf 139271)) (lf 1433770) (lf 8707854109071898132620) (lf 1062978719843958954)) (node (node (lf 47832446984199) (lf 136351925076026) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579666835947558) (lf 133605092909203) (lf 13872528070710125068344)) (node (lf 8117414155484147122316) (lf 12550824091) (lf 123709622509721) (lf 3326245)) (node (lf 127005875364007) (lf 127007486189767) (lf 106390194929471084095471648) (lf 3473755)))) (node (node (node (node (lf 319495) (lf 3178857) (lf 319495) (lf 319495)) (lf 1400875) (lf 15638012103) (lf 1892455)) (node (node (lf 1812111379) (lf 133051108442136) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 62127843434513) (lf 13577380161132188794928)) (node (node (lf 119307817394327) (lf 1687630) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136297) (lf 14295916693) (lf 1056831)) (node (lf 53328528777233) (lf 864795044787683500) (lf 12765570287955625000986) (lf 3522871))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 12175328513094859710474) (lf 66527500755017)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (lf 837769598330101906) (lf 132506252353741) (lf 16443662563)) (node (node (lf 1946378251) (lf 126458870415456) (lf 1946378251) (lf 1946378251)) (lf 136901614297257) (lf 119311441748119) (lf 3326211)) (node (lf 864779649611399312) (lf 35738222010401) (lf 12839352759550854397980) (lf 3522881))) (node (node (node (lf 86321394720907) (lf 3408255) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 7315529805) (lf 1117020816129196200)) (node (node (lf 1677910035) (lf 131953610063926) (lf 1677910035) (lf 1677910035)) (lf 12685090997) (lf 50033618214931) (lf 136905641320629)) (node (node (lf 981870491076804746) (lf 136355548954736) (lf 981870491076804746) (lf 981870491076804746)) (lf 33539064487963) (lf 48934106505241) (lf 3522845)) (node (lf 56628540203047) (lf 1745101) (lf 794719) (lf 3342673))) (node (node (node (lf 647179) (lf 128652524994576) (lf 647179) (lf 647179)) (lf 62125695688749) (lf 5302214727) (lf 62129722466349)) (node (node (lf 118207768879239) (lf 119859653066816) (lf 118207768879239) (lf 118207768879239)) (lf 101717107957927) (lf 1089988771796639890) (lf 136905641107641)) (node (lf 270359) (lf 35738222026805) (lf 136904298930389) (lf 3162411)) (node (lf 1035923583082487942) (lf 118211393151111) (lf 123709890896033) (lf 3244381)))) (node (node (node (node (lf 4765048839) (lf 3391851) (lf 4765048839) (lf 4765048839)) (lf 32438747488267) (lf 14027399305) (lf 1612345848116068390)) (node (node (lf 3422773267) (lf 102265050841116) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 62128917192721) (lf 16175169768)) (node (node (lf 101715094446217) (lf 128657222615126) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 16443482325) (lf 8658034785)) (node (lf 53330676293657) (lf 4362592315) (lf 14832853203) (lf 3359035))) (node (node (node (lf 221195) (lf 3309941) (lf 221195) (lf 221195)) (lf 1053937981860438154) (lf 113813212455051) (lf 13282160193960348811304)) (node (node (lf 117108257235091) (lf 123156980039726) (lf 117108257235091) (lf 117108257235091)) (lf 1482805) (lf 123709085524113) (lf 134706483585203)) (node (node (lf 3959644179) (lf 136354475212896) (lf 3959644179) (lf 3959644179)) (lf 136901614280857) (lf 972895731106496662) (lf 3514795)) (node (lf 368681) (lf 96718788228421268288241696) (lf 123709890977949) (lf 3227973))) (node (node (node (lf 112710479093899) (lf 3539327) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 15906480331) (lf 1630362445917470794)) (node (node (lf 5838675991) (lf 113262180548666) (lf 5838675991) (lf 5838675991)) (lf 16443220149) (lf 12470512451469814947858) (lf 134706416484532)) (node (node (lf 1286173) (lf 2031736) (lf 1286173) (lf 1286173)) (lf 11584834534455804051498) (lf 66526963769417) (lf 3473695)) (node (lf 10847144907794660253702) (lf 56630687899719) (lf 6376054863) (lf 3408215))) (node (node (node (lf 9961593105863934033926) (lf 1179664) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 62126769446959) (lf 114363102478534) (lf 132507057873069)) (node (node (lf 819738705199775878) (lf 131954281152576) (lf 819738705199775878) (lf 819738705199775878)) (lf 828762948696850582) (lf 5973385299) (lf 136905573990584)) (node (lf 2214830105) (lf 33539064438813) (lf 123709622395033) (lf 3522863)) (node (lf 3288670247) (lf 1035941177416278150) (lf 123709823778976) (lf 3440993))))) (node (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 5973352521) (lf 194620672491619)) (node (node (lf 87970662154376) (lf 113259898847256) (lf 87970662154376) (lf 87970662154376)) (lf 62126769446953) (lf 1712209) (lf 131957301805228)) (node (node (lf 1253401) (lf 119860592590926) (lf 1253401) (lf 1253401)) (lf 100617260679318) (lf 7852466261) (lf 1990875)) (node (lf 4362346521) (lf 106115557187765) (lf 9150562459341049888920) (lf 3309875))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (lf 10994736874783114616842) (lf 50033081294923) (lf 127558852821158)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 102816619602099) (lf 114912858316945) (lf 1990771)) (node (node (lf 7969714099905612644488) (lf 123159932829786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 48934106587159) (lf 3162371)) (node (lf 106113677893777) (lf 4228341807) (lf 990912328639266970) (lf 3522875))) (node (node (node (lf 10403029131) (lf 3449251) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 1053962173263995018) (lf 132506789404841)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (lf 7852204085) (lf 8855378520966094717072) (lf 1099011914909499570)) (node (node (lf 85232590957988797898440714) (lf 136354877866086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 7084382990303170461848) (lf 1777753) (lf 3178773)) (node (lf 1482925) (lf 12953551032) (lf 1008927827197329612) (lf 3211591))) (node (node (node (lf 918828891648401546) (lf 102264245534736) (lf 918828891648401546) (lf 918828891648401546)) (lf 11745444006) (lf 15906611405) (lf 15772442827)) (node (node (lf 3691175943) (lf 128655343566906) (lf 3691175943) (lf 3691175943)) (lf 31339772796951) (lf 133604958691475) (lf 66527500640313)) (node (lf 6936696433977169445004) (lf 12685107379) (lf 119311441764505) (lf 3227941)) (node (lf 100616656707719) (lf 12027664488512367419398) (lf 53332287299617) (lf 3359067)))) (node (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (lf 12416524425) (lf 7047028745) (lf 15705358563)) (node (node (lf 114359947894920) (lf 126454038577176) (lf 114359947894920) (lf 114359947894920)) (lf 1466419) (lf 62127843434569) (lf 62129454063665)) (node (node (lf 84628054252200188107210760) (lf 131955220676686) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558569) (lf 14564368595) (lf 1794235)) (node (lf 6510092321) (lf 103916399599773) (lf 51133398212635) (lf 3424567))) (node (node (node (lf 84122371432583) (lf 3457393) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 58829174300683) (lf 66528037642343)) (node (node (lf 14161240211) (lf 133051376877596) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 132506252353743) (lf 1666395641519816754)) (node (node (lf 7969822190145161560200) (lf 133055537627226) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719513) (lf 12617996333166656798742) (lf 3260675)) (node (lf 123705863905425) (lf 516143) (lf 53332555816989) (lf 3350935))) (node (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (lf 12684992683) (lf 6241755211) (lf 136905372803241)) (node (node (lf 954862087250813074) (lf 123157516910646) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 63227757764691) (lf 1675403390463148084)) (node (node (lf 120407060603019) (lf 136355146301546) (lf 120407060603019) (lf 120407060603019)) (lf 9150449853405299277976) (lf 66526963769431) (lf 3490073)) (node (lf 56628003282983) (lf 178126521466952) (lf 6510338139) (lf 3457359))) (node (node (node (lf 385041) (lf 119856431841296) (lf 385041) (lf 385041)) (lf 1433766) (lf 1695823) (lf 1941613)) (node (node (lf 100615582834835) (lf 1523770) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835947542) (lf 133605361344659) (lf 13872528070709319761976)) (node (lf 8117414157133615890572) (lf 12550758555) (lf 136903762043081) (lf 3162407)) (node (lf 127005338427527) (lf 113812943986823) (lf 106390194929471083827036192) (lf 3490139)))) (node (node (node (node (lf 581639) (lf 3211625) (lf 581639) (lf 581639)) (lf 32438747504683) (lf 13490512009) (lf 56631493189671)) (node (node (lf 3422724115) (lf 136349643374616) (lf 3422724115) (lf 3422724115)) (lf 63225475784723) (lf 62128917192781) (lf 13577380161131920359472)) (node (node (lf 119307280507017) (lf 119861129461846) (lf 119307280507017) (lf 119307280507017)) (lf 66524279136281) (lf 14832836821) (lf 778303)) (node (lf 53330676293661) (lf 864795044787683484) (lf 12765570287955624935450) (lf 3178809))) (node (node (node (lf 900812294115631238) (lf 3424627) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167055019) (lf 12175328519691929477130) (lf 66527500754985)) (node (node (lf 10182981059645553156114) (lf 102266258800686) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1089973376620331187) (lf 123709085556881) (lf 16443662547)) (node (node (lf 3959660571) (lf 128657893703776) (lf 3959660571) (lf 3959660571)) (lf 136901614297241) (lf 119311441649815) (lf 3350935)) (node (lf 1008894837687255184) (lf 35738221944865) (lf 12839366271999003951132) (lf 3547567))) (node (node (node (lf 95117487743115) (lf 3441023) (lf 95117487743115) (lf 95117487743115)) (lf 15906349229) (lf 7315628109) (lf 1117024664621220008)) (node (node (lf 47830433718291) (lf 136351656640566) (lf 47830433718291) (lf 47830433718291)) (lf 12416622741) (lf 63227757748243) (lf 136905641074869)) (node (node (lf 981886983818403986) (lf 1966192) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064422427) (lf 66526426882073) (lf 3359007)) (node (lf 56628003266567) (lf 14228750536) (lf 6376087639) (lf 3162451))) (node (node (node (lf 385031) (lf 131951059927056) (lf 385031) (lf 385031)) (lf 35737416622121) (lf 12322848423588720623686) (lf 1639370194860736556)) (node (node (lf 118209782161559) (lf 123158187999296) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957911) (lf 1089990970819895442) (lf 136904835801273)) (node (lf 221207) (lf 35738222026797) (lf 123709622493337) (lf 3244331)) (node (lf 1035927981128999046) (lf 127007486173319) (lf 123709622460577) (lf 3342685)))) (node (node (node (node (lf 11208302727) (lf 3441003) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 15638143177) (lf 1612345298024710182)) (node (node (lf 5570256915) (lf 105563585773596) (lf 5570256915) (lf 5570256915)) (lf 63225878437907) (lf 101553310987325458780586000) (lf 132506990739664)) (node (node (lf 119309428007061) (lf 131955757547606) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023593) (lf 14832803989) (lf 8658034753)) (node (lf 53330676293649) (lf 4362592311) (lf 121510733439131) (lf 3391803))) (node (node (node (lf 352267) (lf 3342709) (lf 352267) (lf 352267)) (lf 1053944578930204810) (lf 129207314800843) (lf 13282196222757367775272)) (node (node (lf 99516339626131) (lf 131953073193006) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 132505178546321) (lf 16309313747)) (node (node (lf 6107127827) (lf 1835104) (lf 6107127827) (lf 6107127827)) (lf 106115288604825) (lf 118761685926038) (lf 3547567)) (node (lf 434217) (lf 96718788228421268288176160) (lf 121510733455517) (lf 3260741))) (node (node (node (lf 112711552835723) (lf 83572547584016) (lf 112711552835723) (lf 112711552835723)) (lf 3288719403) (lf 13758980237) (lf 1630362445917470762)) (node (node (lf 47832447000599) (lf 117660227125306) (lf 47832447000599) (lf 47832447000599)) (lf 16443154581) (lf 12470512453668838203410) (lf 136355885252788)) (node (lf 85837127663781805736280084) (lf 11584834534455804051482) (lf 53332287234073) (lf 3490079)) (node (lf 10847144912192706764806) (lf 56630687948871) (lf 778327) (lf 3424599))) (node (node (node (lf 1187857) (lf 85772107743256) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 114363102478534) (lf 132507057627309)) (node (node (lf 963853893275631750) (lf 133053792796736) (lf 963853893275631750) (lf 963853893275631750)) (lf 101167352135846) (lf 6241820755) (lf 1121530463204868280)) (node (lf 2214830097) (lf 35738221977629) (lf 136904298930329) (lf 3178801)) (node (lf 3825541159) (lf 1035945575462789254) (lf 123709555343520) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22e2274c4e90a75 0x21a24afc27f0512 0x218e4af886304fa 0x257e24885d308ed) (w 0x12024b0c41907ad 0x1d5a4b1c4850822 0x25963d8875790a6 0x259e49a862f1279)) (q (w 0x1ec24b4c561111d 0x1584449496b90a6 0x12024b6c9551272 0x1cfc3da496f894e) (w 0x251c4b489348f6b 0x25c6423884492d3 0x51447147b38f66 0x25d620c858892e7))) (q (q (w 0xf5a4bbc60d0c49 0x211c3fe45718ae2 0x1ff637685ef108a 0x63c422c5d50bdd) (w 0x25ee31786e892f3 0x25f6494814511c9 0x1c624bfc7570ff5 0x210a3a0c74110a2)) (q (w 0x214c428498190a6 0x261638c87fb1307 0x214c3ce49878bde 0x1f043fc876a8f3b) (w 0x203a4c4c3cf0382 0x263630f898b8e76 0x1c644c1c9831085 0x1e2a4c8c97b131f)))) (q (q (q (w 0xf6424249819302 0x265618483009327 0x25824cbc20d0cad 0x266e241899988b2) (w 0x20b24cec4590905 0x1c6434b885110a6 0x129c25683d6933f 0x268e39f87609343)) (q (w 0x19dc3b38841104d 0x8dc13846778382 0x269e0ea8264934b 0xf024d4c4870905) (w 0x216c38c49ab84fa 0x1c6439f885c935b 0x22b23b0c761135f 0xf6424149b186f2))) (q (q (w 0xe9e1d388b89367 0x23124dac0f50a85 0x12124dbc39d073e 0x1104242499b9336) (w 0x63c0c588709373 0xe841ce88b69377 0x26fe3738696937b 0x1fec41683c10bde)) (q (w 0x12c424149c18f62 0x1e0e42587829387 0x27160e082a30ec6 0x19524e3c31305d9) (w 0x1b7a4e4c4150c46 0x118c34e46df85b2 0x18ec34949cb8d46 0x10642a149cd84f2))))) (q (q (q (q (w 0x12941eb49cf8822 0x9b24e8c41107fa 0xb3415a49d3845e 0x1e763ce87b093ab) (w 0x189a4ebc8410f79 0x15cc38049d983da 0x240c1c588ee93b7 0x277e25785fe93bb)) (q (w 0xefa4f0c3330249 0x20043ff49e3873a 0x1f3e41887ce8fff 0x1f424f2c4bb0bfd) (w 0x1ce43c747d19002 0x1e3e42987e68e73 0x1cf43d249e78ff6 0x1e7e427879e8f4b))) (q (q (w 0x1e943f749e98eb2 0x5240a6800a8f4b 0x27b625483d693d7 0x27b24f7c3f308f5) (w 0x215c38c49ed8b76 0x26be4d7879490af 0x1dea2b8c5670ae1 0x240ab477b8e76)) (q (w 0x128c1eb415782b2 0x27c62ef892482b3 0x1ec43c5c8530f15 0x27ce39e879290a7) (w 0x1f7a4fac75f05e2 0x27de3ad87df908e 0x1ce43ad49f98a5e 0x1df639f877c93f7)))) (q (q (q (w 0xc1a4fec22d04d9 0x153c46b49ff83da 0x1d7a500c8cf1196 0x15cc37e473d8e7a) (w 0x23dc189893c8ebf 0x21343b24a03919e 0xc023ccc1c10f32 0x1cc43c24a05866e)) (q (w 0xf3a398c769054a 0x1cdc3b64a078f72 0x13ac29f47378382 0x28263cf878c8edb) (w 0x9ba505c2f306be 0x213c3f44a0d83da 0x16543eec7dd141f 0x252432189569423))) (q (q (w 0x28561f984829427 0x255a50bc3eb0905 0x240250cc915095e 0x1f8250dc71b0e46) (w 0x6c41e64a1d9316 0x342510c32f143f 0x59616d851f02ca 0x17f423d845b07ad)) (q (w 0x592512c4a31447 0x55c02941658142 0x22da513c45b0b76 0x245a45bc3af0752) (w 0x9c2514c5df0bb6 0xde44594a2b83da 0xefc4b58850945b 0xebc45c48518e32)))))) (q (q (q (q (q (w 0x94c13448b98746 0x1872517c4af0d42 0x1e641914a318c5e 0x1e6630289368647) (w 0x249a168c2d101a1 0x9b2519c8a70272 0x27443514a35846a 0x129433f869e946f)) (q (w 0x28ee272853e9473 0x106c32a4a3d8ace 0xaea51fc6a10d3a 0x9ba520c2d30d72) (w 0x4dc4544a4383c2 0x200442d4a4591ca 0x3bc157830090b7 0x292620f86a2948f))) (q (q (w 0x11642644a4b8832 0x293624184850832 0x2302417c73b105d 0x1a1a45dc8bb0a9e) (w 0xf54264468788c6 0x7141a44a4f87a6 0x71c1a54349869a 0x9ec1e0434d8386)) (q (w 0x20de423883694a3 0x19bc34e4a538f42 0x295e231868494ab 0x84452cc6a30d3a) (w 0x29761fa848294b7 0x297e46681d51251 0x9b2530c2d50735 0x1e741af4a638456)))) (q (q (q (w 0x299642587268f3b 0x299e0e080030ec6 0x1bb2534c2190442 0x15843764a6b8d96) (w 0x29be427883494db 0x20d641a884f1015 0xbf2538c4250cb9 0x1c9c00142fd851e)) (q (w 0x10441ff47278e52 0x29ce01284828e53 0xa6c1ae8a0905e5 0x121439484809413) (w 0xc4418988968e53 0x29de1cd83c694eb 0x230253cc1c3038a 0xf5a53dc8ed043e))) (q (q (w 0x1cfc3d34a7d8956 0x1e9e18b8a6c8e7f 0x1e42536c1d50c3d 0x110c242473b8e76) (w 0x2a0621f848494ff 0x21c2541c23704d9 0x20c44104a8580de 0x20c6127826c9043)) (q (w 0xd7a39dc73b101d 0x213c40e480f8536 0x13d2543c78d103b 0xcb41e34a898a26) (w 0x2a3625584829517 0xd72547c6050cc5 0x212c3eb4a918e7e 0x16e44f647d78f72))))) (q (q (q (q (w 0x2a4e2fd85ff13db 0x21da54ac4af0bf1 0x9f445fc8bf04f6 0x218c45f4a9784ba) (w 0x2a661478300917f 0xf5a54dc3171201 0x151429f83eb0ac6 0x15a41f58542953b)) (q (w 0x17e423c8542953f 0x2a741eb850f0a22 0x211c4064a9d953e 0x2a861f98484901b) (w 0x1512551c5bb07ad 0xf5a552c023004e 0x9c23e4aa78a2e 0x2aae1f5847a9553))) (q (q (w 0x150a556c04d04d9 0xf5a557c023004e 0x1512558c5630ad2 0x15ec1eb4ab387ea) (w 0x2ade1478306956b 0x236a55ccab10a85 0x14441eb4abb843e 0x1c0416c86dc957b)) (q (w 0x16e45514abf8df2 0x166e2cd847c9583 0x23ea561c3eb0a76 0x11f2562c8f90c0a) (w 0x11e429d4ac78872 0x2b2e02784809593 0x1cee30e873b05e1 0x1be437e82110ca5)))) (q (q (q (w 0x2b3e4108660959b 0x562568c4130905 0x95c1e541598952 0x11ea343c68715a7) (w 0x8240fa4ad5895e 0xf2a56bc3070602 0x1ee256cc3cd05aa 0x1ee61e7800314ca)) (q (w 0x2996148829914cd 0x2b6e29f85110bf5 0x17ea56ec4bb07ad 0x161c56fc5ff08c2) (w 0x17ea570c3d107aa 0x240a571c5fd0832 0x104c1fd4ae58e4a 0x17241ea85ca95cf))) (q (q (w 0x172e24e85ee8b93 0x26d2574c04f0909 0x1e744f149b58ae2 0x10fe21f847a8f3b) (w 0x2bae37c82110df9 0x22d4576c06f10c9 0x1cc639881c0916b 0x2bbe23084690115)) (q (w 0x2bc60bc897f0bd5 0x2bce2ef80dd02f1 0x1d6257ac2a90601 0x12dc2fe484f909e) (w 0x260c3764af78366 0x26142f549838e32 0x2bee507885495f3 0x2bf6213842d0f71))))))) (q (q (q (q (q (q (w 0x2bfe20d84110c51 0x4dc57989e906c1 0x2c0e2b5853e9603 0x17e42fd81a9098d) (w 0x1a12582c3d507a6 0x105c01c4b0788ce 0x2c2e1078b098042 0x5e2586c6430d45)) (q (w 0x1fa2587c1450752 0x165c58787e9909e 0x275c3e9484f828a 0x1ee24ebc49f079e) (w 0xf5a266c4d5099a 0x1a8a588c57d0aee 0xc843778b138c5a 0x2ad62ba8ab4962b))) (q (q (w 0x165a56ec4b515b9 0x72258bc42b0272 0x7bc0f2800b045a 0x1a7433f83d69633) (w 0x25fc2f74b1b9496 0xea409b817892ff 0x217c0bf887e963b 0x2c861f98544963f)) (q (w 0x17aa591c4250901 0xda592c59513ce 0x1ebc3e54b27841e 0x10d600184350e6a) (w 0x1f8a4d7c9af05dd 0x2ca617789f393e6 0xbba595c76102f1 0x25fc0bc4b2d93f6)))) (q (q (q (w 0x2cbe248869092ff 0xeb407589f902f1 0x7a4323862693f3 0x2cce24685ee9663) (w 0x1f8a59ac5610bd5 0x14bc42dc71910b6 0x2ce63b08b0e966f 0xf3a42ac8550e31)) (q (w 0xeb459b47c38f86 0x12bc2404b3781d6 0x1f8e40087e29677 0x217259ec1af0bfd) (w 0x1c641b18b3f8e7e 0x1e563db87949683 0x2d0e06f8317135d 0x14fa5a2c4af0905))) (q (q (w 0x1bf25a3c53b004a 0xc241e64b49866e 0x2d360d883c89697 0x14ea5a7c79505e5) (w 0xc125a8cb4707fa 0x1c025a9c027004a 0x15ac5664b55866a 0x2d662b585f896af)) (q (w 0xbfc180802303e9 0x2d76075817896b7 0x2d7e23384630bf1 0x1b3c3e087f91079) (w 0x18bc30c4b61879e 0x2d960f4862696c7 0xfea3dec7bd079d 0x18945b3c627004e))))) (q (q (q (q (w 0x2dae1fb862a96d3 0x265e31289970c55 0x12025b6c6430df1 0x10ec2404b6f8886) (w 0x2dce0a2836296e3 0x1c045bac20d0ca5 0xcdc079830096ef 0x11fe1ec847e96f3)) (q (w 0x16225bdc1450b2d 0x2df629d854501ee 0x1c623e0c7c1079d 0x1294240485990b2) (w 0x15ac5a84b7f8876 0x2e0e5bf83d69703 0x1bf23ebc7d7079d 0x20043f74b858af2))) (q (q (w 0x2cfe59f87188fdf 0xbba3f3c96b0fcd 0x19c0b6496b81d6 0x2e260638522970f) (w 0x17b25c5cb3f06bd 0xdcc1e34985930a 0x1c6457d8594971b 0x17f428b85fe95f7)) (q (w 0x2e461ef8476971f 0x14ea4afc3df12bd 0x190c34d4b9387e6 0x2e5e0e5861a972b) (w 0xb425ccc3310df9 0xec445f40a38146 0x22fe38d897a85a3 0x28f24bcc72512f1)))) (q (q (q (w 0x1c743d3497b81e2 0x28f62ed8b0e8f4f 0x271a4e6c71b1399 0x1c842e549c7873e) (w 0x2c3e1d68b5c8b97 0x289a582c5c31609 0xe945054a278b8a 0x282e1d48b00874b)) (q (w 0x2c924bfc5d512fd 0xf445124b018b9e 0x270638f89c0944b 0xa592c1851479) (w 0x1cd400147338e66 0x1cae39580028e6b 0xa396c72d0005 0x1d8c0e040038e5e))) (q (q (w 0x1d8e3b281c08e5f 0x7023b2c7670381 0x1dac0e047678ed2 0x1da63dd83ce8383) (w 0x1c621e7c7bf079d 0x211c3a6471990ba 0x1d3e400874e8e9b 0x1d523a8c7b70ea1)) (q (w 0x212c40247558f6e 0x1ede42587c48ed7 0x1dba3a1c84b0e85 0x212c3ba476f9096) (w 0x1cae426872a8eeb 0x1da23b1c84d0ec5 0x21043964769909a 0x1d9642087648e5b)))))) (q (q (q (q (q (w 0xa3ddc8410f79 0x20ac3b340039056 0xf3e41583ce8ecf 0x1f02399c7f90e65) (w 0x1ebc3c447bd8ff2 0x1cd63d787348f13 0x2c3a3d7c20d1391 0x176c42747bf8bbe)) (q (w 0x1f162348a268f83 0x2cda3fcc17d1415 0x287430c48018bbe 0x16640bb8530900b) (w 0x215442b8a0f0fbe 0x21062158b909057 0x1a8a3e6ca0f0f99 0x211e34281c30caa))) (q (q (w 0xde41de484b8d42 0x213e5078854909b 0x262242ec4670d41 0x2b5a4e4c6350c6e) (w 0x1ec2505c0070156 0x14d41804a1d8e82 0x2c3e3998786944f 0x1efa59bc4390901)) (q (w 0x1f742cc4b5d8272 0x2e6e07187349723 0x1ee25cec6d316d9 0xf2a1edc3e107b6) (w 0x116c2404b9f8726 0x2e8e05584f29743 0x12dc5d2c1a90bf9 0x28741e04ba78b8a)))) (q (q (q (w 0x2eae3d889e29753 0x1d403c848f0999 0xf043d986ee891f 0x2eb639a87da8f67) (w 0x165a5d7c13915e5 0xa3c4ca4bb1909e 0x2e361848b8c932b 0xf225d9c5751739)) (q (w 0x1fbc4084bb58612 0x10ac1ef86190b26 0x287650e83bc976f 0x145dcc3ff0905) (w 0x34c5954bbb888e 0xf1a5dfc53f177b 0x37c2964bc18612 0x2f1636486ac9787))) (q (q (w 0x18f25e3c7bd1031 0x1f8231ec763102e 0x1814295865d1042 0x2f26269842b07be) (w 0x2f2e3ef89b30a5d 0xfa25e6c3890795 0x14fa5e7c7350f92 0x19f434e4bd18996)) (q (w 0x2f56198870097a7 0x1512505c0b11415 0x1f5c26e4bd787b2 0x2f6639b88288faf) (w 0x13da5edc19d0779 0x2f762a1853b0156 0xfc45efc6450c49 0x2f8e03c873497c3))))) (q (q (q (q (w 0x1a6a5f2c3f10c49 0x1a725f3c4150822 0x14ba5f4c6a10836 0x1b3a1f0c3e10026) (w 0x2fae37486ef058e 0x11da5f6c0f70a85 0xf2a5f7c453089e 0x1fd42da4bf1834e)) (q (w 0xe440e445b58f76 0x2fce0d383cc8feb 0x10de23b8041086d 0x19725fac45f0111) (w 0x206a5fbc457089e 0x10543134bf98e6e 0xfe42a14bfb8c56 0x2ffe3d883c097fb))) (q (q (w 0x17f2600c0b90165 0xf7c2954c0395ba 0x4b40b2812e980b 0x158c2fd41658792) (w 0x10445ee4c079806 0xfc45ee4c0987a6 0x19143514c0b87a6 0x303e0698bd0981b)) (q (w 0xbfa608c4cb0d61 0x16fc1eb4c138562 0x1ddc11345c18b82 0xa7c35847658eca) (w 0x305e19883c6982b 0x7ca60cc2550119 0x306e3138625004e 0xc1c18282cd0575)))) (q (q (q (w 0xfc42b78542983b 0x26662878998983f 0x308626b80e30a61 0xf5a611c64d07ad) (w 0x1892612c56f0aca 0x19245f24c278c92 0x18942098b6897cb 0x16042bc83d69853)) (q (w 0x30ae06e897e8b03 0x2afa616c3430799 0x190c5b68c2f8a3a 0x145c23089609863) (w 0xf4c3268abe92c3 0x30d633d869a9867 0x1c0261bc6dd0df9 0x188c1824c398686))) (q (q (w 0xbf618482fc9877 0x30f61e9841b157d 0x1d403c87350f95 0x10de1ef8c21086e) (w 0x30fe39787750449 0x310642b88370d59 0xc1a621c62d0c49 0x18b430e4c45855e)) (q (w 0x1bf2624c6f9188f 0x132c2a04c4b8656 0x313e16e86dc989b 0x2d62628c0330259) (w 0x1b72629c45908b6 0x151262ac653038a 0x279c2cb4c3b9876 0x30162698c0493cf)))))))) (q (q (q (q (q (q (q (w 0x301261acadd1869 0x1b54625485b90b6 0x315e20c8c0c9897 0x21a62cc0db02f1) (w 0xe241e34c5b80c2 0x11fe212847e98bb 0x189262fc67b07ad 0x1b5c37e4c6187e6)) (q (w 0xa2c3b1878098c7 0x319e212848498cb 0x31a6327864303e9 0x1c0a5e1c5511785) (w 0x8409547038d92 0xfa2635c3ff004a 0x6e296852b0036 0x31b61e983eb17b9))) (q (q (w 0x1cda3b4c7690f8d 0x186a637c283050e 0x2712638c63703a2 0xf6430c4c73857e) (w 0x31de19883c898eb 0x18a263cc45b154d 0x5145d84c7b8c5a 0x13b407c853e9763)) (q (w 0x31fe21d896e98fb 0x190c4f7845d0d35 0x11742404c81894a 0x321621d847a9907) (w 0x1b1a53ec4a514f9 0x19343514c8785ee 0x322e1eb84ab1913 0x28f2555c4ab1555)))) (q (q (q (w 0x11744234c8d81d6 0xad616782b4908f 0x1a82569cad30d41 0x10543514847908e) (w 0x120a647c4ab0906 0x116c55e4c918966 0x32563c282a09927 0x121264bc7bd1079)) (q (w 0x2c4c30c4c998b46 0x1862589c48307b2 0x7c45b54c9b8812 0x7c41fb862896d7) (w 0x327e1fb8482993b 0x29fa650c50f09ed 0x2ac5c94ca387e6 0x1bf2652c3f30a86))) (q (q (w 0x107c4cb4ca785f2 0xd143804ca98c4a 0xfb46134cab8c96 0x32b62438986984f) (w 0x17bc377868f0781 0x1d043ff89710f62 0x14b2347c9ad10ae 0x134c2954caf89a6)) (q (w 0x32ce31786969963 0x14c24c7c98f0ddd 0xd8265ac5930fba 0x2cdc5584cb78f4a) (w 0xa843c487c29973 0x32ee39f83608f13 0x32f61eb84670d35 0x2ad265fc6430c49))))) (q (q (q (q (w 0xd043804cc18946 0xf2428e8c4e9987 0x146436e4cc58dfa 0x1bea664c6fb198f) (w 0xb6c0944ccb85ba 0x333e09d8594999b 0x8c668c0ab0015 0x33561fa854299a7)) (q (w 0x335e39787750451 0x235a66cc56d0a85 0xb140e04cdb8642 0x111a66ec24d063e) (w 0x9b266fc485094e 0x338e1b08ce1842a 0x33962a1850f1335 0x2322673cab307ea))) (q (q (w 0x1c41454ce980f6 0x1202145c7630f02 0x50439a47818966 0x9dc3974ceb827a) (w 0x50c3994ced84e6 0x170c1eb4cef827e 0x33ce2fc8cf18b8a 0x33d61ba83190779)) (q (w 0x33de13982770381 0x2eaa67cc07110c9 0x23225d5c74106f2 0x279c2f44cfb80e2) (w 0x143c27949e7828a 0x32c42698a1099fb 0x33fe02084349423 0x1202551c5171545)))) (q (q (q (w 0x30d455a4d01888e 0x19943504c358aea 0x2e8e2878ba29a07 0x3012682c459088d) (w 0x14aa5c8c4d31722 0x2faa3eec5990fba 0x12c42fe4c05992e 0x341e19f83cc992f)) (q (w 0x34261c883390791 0x26b2685c3910791 0x1fd2686c3a30e4a 0x18bc3d94d0f8726) (w 0x8340fb47b384fa 0x5ac12a80669a23 0xfb41eb4d1382d2 0x345e0e582709a2b))) (q (q (w 0x1be268cc3f508f9 0x31545664c2f985e 0x14cc4cd4c55957e 0x20d641a86ac9a37) (w 0x347629d8cd30a85 0x9b268fc5d5127d 0x70c51f4d2184a6 0x34961f584849a47)) (q (w 0x9b40fb81c3047d 0x349e136804d04de 0x150a682cd050905 0xff24ccc4831332) (w 0x34a62a2853f0826 0x9145334d2b89d6 0x34be0f5826e9a5b 0x7ca698c1ed0609)))))) (q (q (q (q (q (w 0x34ce312862b041a 0xfd4559850f0a85 0x34de25988709a6b 0x18aa69cc41f0c51) (w 0xf6430f4d3b87e6 0x34fe1f98d329a7b 0x71410482bb0601 0x299a6a0cc1d03ea)) (q (w 0x1ac20e7c1d7039e 0x1da41f34d438536 0x351623084c88ed3 0x9926a3ca6f0d61) (w 0xa6c1764d498efa 0x2a844cc8b209a97 0x143c68d499987e6 0x107c20a85429a37))) (q (q (w 0x94c12c80529a9b 0x35464e78a169a9f 0x2a326a9c1d51269 0x190c3134a8d87de) (w 0x17fc2e181589aab 0x356633384469aaf 0x317a69cc3ed1a71 0x72c55b4c5f9496)) (q (w 0x356e22d8446956f 0xffa6aec41507fd 0x18143574d5f8826 0x358e326869a9ac3) (w 0x219a6b2c07110ed 0x1bc4354d6780e2 0x354c4674d6980f6 0x35ae075852c9aa7)))) (q (q (q (w 0x35b647b818d10d1 0x22826b7c1891115 0x22b26b8c8dd026e 0x229a6b9c8e9026e) (w 0x1c8c4ab4d75826e 0x35e66b488c29aef 0x1c62597c721165d 0x1ec4784a919522)) (q (w 0x35f639987789af7 0x298c0e44d7f844a 0xeb41d488c49b03 0xdc438482b89b07) (w 0x361641881c88573 0x167e2cf851109ed 0x361e13482f506e1 0x14f26c4c3a31205))) (q (q (w 0xe9c46d4d8b89d6 0x36361fb8028874f 0x18aa6c7cbfb07f5 0xf643154d918c1a) (w 0x365628884f29b27 0x243a6cbc20904dd 0x22ca6ccc493093a 0x158443f4d9b8b5e)) (q (w 0x15844454d9d9162 0x26f41d34d9f9262 0x26f66a68654874f 0x1c426d0cadd0d45) (w 0x2272222c4450b4e 0x7da6d1c8e30b5e 0x20243044da58412 0x36a621584769b4f))))) (q (q (q (q (w 0x7226d5c1eb060d 0x24ca6d6c33b0682 0x27244a44d9b9b36 0x2b7c2e64daf8d9a) (w 0x18144684db18bf6 0x36d61c383c89b67 0x36de21684270999 0x2a0f1c1e304dd)) (q (w 0x36ee1368db9846a 0x17326dec0231349 0x24fa6dfc3d107a6 0x36fc5714dc19b36) (w 0x37161a083cc9b87 0x371e2d485470bf5 0x3f26e4c3ad11b1 0x9ba6e5c53f168e))) (q (q (w 0x12f41eb4dcd83de 0x8c1374dcf896e 0x19b438286109ba3 0x375620f8b749ba7) (w 0x2dda6ebc6fb0dfa 0x375c36e851907a6 0x376624885ec96ef 0x9f46edc62f0d25)) (q (w 0xf4c56e8c0c9bbb 0x377e321869c981b 0x165a6f0cadd0bf1 0x12fc1eb4de38856) (w 0x17ec28e8db09bcb 0x20d641a86189bcf 0x13dc5ee800707f9 0x84420f86569bd3)))) (q (q (q (w 0x87c32f4deb8dee 0x37be32586269bdb 0xfee1fd800709e5 0x26226f8c04f02b5) (w 0x1202015c02d0056 0x71c1cc402d8962 0xcc462e4397872e 0x24fc38e895c8733)) (q (w 0x37d6572893e9be7 0x21626fbc33105fd 0x32d24c6c605131a 0x22ec45e4df989a6) (w 0x23b42ab88829177 0x235c2ab8880917b 0x37f620d86569bf7 0x14ea6ffc257147d))) (q (q (w 0x155c4464e018b3a 0x154449e4e038a9e 0x2222701ce03112e 0xf32702c9190ac2) (w 0x2c415d4e07865a 0x1af616986bd1c13 0x382e1e983d5098d 0x38167018e051245)) (q (w 0x2412706c42b12a1 0xbfa707c8870aa2 0x1af41804e1185a6 0x384e1988b990a7e) (w 0x385629d841516a1 0x72270bc831078d 0x2a415d4e1984ae 0x99a70dc30505fe))))))) (q (q (q (q (q (q (w 0x8e41364e1d842a 0xf4458889e49c3f 0x12bc2608d689c43 0x1bec28c8c5e9c47) (w 0xbfa62fc70114b2 0x9ba712ce1b06ce 0x111c4b14e27841a 0x193c52c4e2987a2)) (q (w 0x31660be8c589c57 0x361a716c3431699 0xcb419381c90456 0xe2c1e44d87878e) (w 0x12c0344e2f8686 0x17f42b181589c63 0x38d655885fe9c67 0x38de3e180730e69))) (q (q (w 0x161267dccfb10c9 0x2e8a71cc3d107aa 0x2bc2cf4ba38a6a 0x26ee4dd8d6c8b3f) (w 0x341a684c1a31a11 0x68c7174d6d835a 0x2dee2ed8b7a9c5f 0x35aa255c4ab1ac5)) (q (w 0x175c6574d638bbe 0x35ae07d8daa995f 0x210258bc5d9162d 0x106460448418bb2) (w 0x36ae2b78c0a9813 0x2eba610c5df1841 0xe7467a4baf82fa 0x33d62ea8d0c873b)))) (q (q (q (w 0x3772686c7211bb1 0x1c945ed4dd98e36 0x28961ea8a2497b7 0x38aa42dc5d910b5) (w 0x1c6c4c84ddd8386 0xf862ee83e09323 0x1f725c8c5d91721 0x175c65a47dd8bae)) (q (w 0x36be3658dae996b 0x2eda3d9c3a10f65 0x17844154bb78bba 0x2c5638f8b149057) (w 0x40a21bc5e1086d 0x2f0a080c101000e 0x175c65841038ba2 0x2f0e2b78c6c8ba3))) (q (q (w 0x2842658c5d31a19 0x175c6fc4a118bae 0x17762ee8bc89a1b 0x1f23d9c7230f65) (w 0x22ca5e4c72d0e8a 0x30726fcc93f0306 0x1bdc34e4e2b83d6 0x25dc3068b669c77)) (q (w 0x2d9e302861a92ef 0x344271ec34d078d 0x21f271fc0270c46 0xf1a249c9150926) (w 0xc9c0e44e41864e 0x2e62722c32d1c87 0x36fc6f04e47956a 0x1994136443f887e))))) (q (q (q (q (w 0x1a12725c6a11c93 0x7840e44e4d87a2 0x9b2728c26f1c9f 0xf7c30e4e53847e) (w 0x395e0e5826e9cab 0x7241e382cf0601 0x305c51f4e459c8a 0x290c13682531062)) (q (w 0x7d272cc26f03da 0x389472dc2bb000e 0xf7c4a44e5d859e 0xff42a14e5f922a) (w 0x393672686549cc3 0xffa731c1ed1bad 0x1443944e659c52 0x39a673183049ccf))) (q (q (w 0x12041ec84250fb9 0x189c5fd86568fbb 0x39b609d85969cd7 0x2572737c8310795) (w 0x17e2738c9490c5e 0xf4c1ea8511098e 0x186030808c9ce7 0x18fa73ac77103b5)) (q (w 0x190c37d4bf997f2 0x39e61ee84cc9cef 0x242273dc42508f9 0xc0273ec871092a) (w 0x18aa73fc6fb05a6 0x110c3944d8f9b1e 0x32bc48c4e81800a 0x166248cc93b124e)))) (q (q (q (w 0x10ac3314e838856 0x3a1e243884a9d0b 0x39420aac0a702a9 0x3a2e1c48e89870e) (w 0x393c17f4d879b0e 0x3a3617c826e9c9f 0x23ba747c22f04d1 0x29c6c38e918752)) (q (w 0x108c01c4d879b92 0x39647448e909d27 0x360a744ce8d078e 0x37446c38e891b76) (w 0x12cc25781b69b07 0x11ae23580689b0f 0x29626e8c7af0905 0xe1c0e44e89841a))) (q (q (w 0x391274ac3891d1b 0x39646e481e11b06 0x313a6c1c26f1b92 0x305c5ea86fb0a32) (w 0x1c343094c4f8c9e 0x360c1d788c29c8b 0x396607b83009b07 0x389274bce230d41)) (q (w 0xc9c6c04e99841a 0x39aa74ec32d1d37 0xa9c0e44e9f83da 0x3a8e28986dc9d43) (w 0x1eaa752c245187d 0x33417047ab8ece 0x3a9e1a083c6819b 0x232a754c0dd195d)))))) (q (q (q (q (q (w 0x147462a4dfb9bf6 0x3ab631786ea9d57 0x17b2757c0d90e69 0x8c1804eb1893a) (w 0xc02759c2b11826 0x3ad601181e71d42 0x2a9a75bcc6f0f85 0x2a9e29f85450826)) (q (w 0x1c0275cc557195d 0x3fa20dc41b0832 0x1b7275dc56b0afe 0x305a75ec2b1054e) (w 0x29c1804ebf9c4a 0x39d2760c2af06e2 0x393452c4e758ec6 0x3b0e07c83009c9b))) (q (q (w 0x3a82762c0510901 0x3b1e180830503d2 0x2f52764c4af0d45 0x331c3804ecb9992) (w 0x192c767c6fb1d9b 0xcfc50f4ed18682 0x3b5614d82ee9da7 0x331c36e8513168d)) (q (w 0x242c0ea88c89daf 0x3b6e09b88a49db3 0xe9276ec6431835 0x181449443a581be) (w 0x242421589269dbf 0x3b6e0a28eda9dc3 0x7546f68a8705d9 0x3b8e21587c0950f)))) (q (q (q (w 0xa6c1d58605150d 0x11442808bc6950f 0x1abc20282050c82 0x186c30f86630d66) (w 0x181410f8a8704ca 0x1e44410898b0ef6 0xa6c176878d14de 0x9ba543c3ab03aa)) (q (w 0x72c70e4bc783ee 0x2af655e8b469dcb 0x3b9e07580db1111 0x234a39dc1d50e75) (w 0x2612774c8c5043e 0x11c0334eeb8e3a 0x261a776c16f02d6 0xea46a54eef8e3a))) (q (q (w 0x394e0028e529a97 0x7da778c1391139 0x37446f4ef39ca6 0x3744654ef59106) (w 0x21c2465cee71102 0x352a77bc1850312 0x1bc4334ef983aa 0x35266a487189df7)) (q (w 0x1a8a77ec06f10f5 0x10642744eff8966 0x3ac17844e98822 0x99401f8d2c9e03) (w 0x3c0e09b8c589a5b 0x26925c5c3a91715 0x146436f49a583d6 0x3c1e03d89089e0b))))) (q (q (q (q (w 0xef2784c27d077d 0xbca785c311030e 0xb1c0e04f0d8532 0x3d400542c783fe) (w 0x3c463258cc29e1f 0x1419e832b01f9 0x146436c4f138012 0x24663f189189e2b)) (q (w 0x2e2a6a1c4d31a85 0x218c47e4f17826e 0x61c4474863952e 0x2ea61898ba8952f) (w 0x165a78cc0a90a7d 0x9640464cb7996e 0x21b6037886c9e37 0x2f6a78ec795138d))) (q (q (w 0x33841ae4f1f8642 0x2cce2ae8b329e43 0x77a791c0f30609 0x772792c265002a) (w 0x389c73540198032 0x1dbc7924f278c4e 0x208432f4f258e5e 0x3cae2208cd29e53)) (q (w 0x1202796c1a1011d 0x5043934f2f8882 0x3cce1d487409e63 0x37ba79ac57f0df9) (w 0x94c52c4def83ca 0x13043504f379bbe 0x32ee65d87189e73 0x17562ea818f1439)))) (q (q (q (w 0x2dea50ec62d14a9 0x17fa3f3c3bd0fce 0x170c6e74a558962 0x2c4479dc5ff0bf6) (w 0x151c5ce4f3d974e 0x3d0621c8b3a9e7f 0x7227a1cbb315b9 0xea46714f458726)) (q (w 0xe4c19f81c899c7 0x3d1e68483cb079a 0x7941374f498346 0xea459f8ce29e97) (w 0x338e2518b36967f 0x1bf27a6c24f1a2d 0x2be27a7c6d50676 0x373c2ff4f519c0a))) (q (q (w 0x3d5607387269ea7 0xf1a7abc4a31621 0x1a8a7acc2cf059a 0x3ada7adc423083a) (w 0x5642fc4eb7892e 0x1b4628086d09ebb 0x30427afc76f0e5d 0x19346d04c118d92)) (q (w 0x3c861d48f209ec3 0x3d8e60185750bf5 0x373a407c3a9101d 0x3d962fd85fd0aee) (w 0x12027b3c29b1715 0x2d326a2c9631a8a 0x1c6c7564b4d8672 0x187c20286409d5b))))))))) (q (q (q (q (q (q (q (q (w 0x18b477f46418c36 0x19ec25c8b949ed3 0x3db623383d69ed7 0x21b27b7c6a11496) (w 0x7341764f71834e 0x5dc1794f73862a 0x3cc609e8f309eeb 0x3847aa4f778e5e)) (q (w 0x3de65d38ab49eab 0x87c5484f7b94aa 0x2ad44f24a918752 0x56455a85fe9efb) (w 0x2ad27bfc5c30b8a 0x3e062fe85ff0b8a 0x1b4635786d10d65 0x1cdc3b5883f0c0e))) (q (q (w 0x14243674f838e5e 0x181c36686ae9f0b 0x1cca303c8070382 0x9927c3c07700e6) (w 0x1042cc4f89842e 0x1a4c204863e9f17 0x18fe124824d0d2a 0x325a7c6c4c11749)) (q (w 0x145c7b74f8f8366 0x3e461a18f349edf 0x308a2eac7250ba9 0x3e4e35086a30cfe) (w 0x3e4c6f2c4b91bc9 0x3e5e10f835c9f2b 0x375c7ccc2d316ed 0x3e7630286b29f37)))) (q (q (q (w 0x2d927cfc0ef0015 0x72c30e4b658422 0x1bbc28386ce9f43 0x2f6433c46cf8dd6) (w 0x3e8e228867897b3 0x12fe32284bf0d45 0x267a7d2c8290cf1 0x2074331499f8c5e)) (q (w 0xbfa7d3c60510aa 0x2e927d4c2cf05aa 0x6a47c04ba58b7a 0x3e1c67b4fab8962) (w 0x3eb60f08e1a99ef 0x17ea7d7cb230cc1 0x6bc7b24fb1956a 0x170c56e8f809ecb))) (q (q (w 0x317e62f869c9f67 0xa927dac3131135 0x1d4c0a34b0f961e 0x1ec48a41478e5a) (w 0x3ede13788c28ea7 0x2c3a7dcc1cb04c2 0x8dc6ee4b0f813a 0x3ef614283c09f77)) (q (w 0x2cb43df4fbf861e 0x1eac1c14b2d81d6 0x1eae24e89568707 0x1cba7e0c0711229) (w 0x1e40a34fc38616 0x95c6ef4fc580ea 0x3f2603788769f8f 0x21827e5c06f10f9))))) (q (q (q (q (w 0x3f0443e4fcd80de 0x3f3e21180369f83 0x3664435849110ed 0x2bc609c8af09b33) (w 0x29427e8c51d1d79 0x1a8a7e9c7410f62 0x3f5e2598fd58c9e 0x336e53a8cdb1101)) (q (w 0x2a6e53a8a9b1109 0x3af27ecc5251195 0x190c73b87010a32 0x3f7613e88509fb7) (w 0x21a27efc33d0df9 0x149c2ca4fe180de 0x27dc6574fe38fde 0x10d622784349fcb))) (q (q (w 0x13f422680771c6d 0x101c2ca859709b2 0x21544c28af9141e 0x22ac71bc1390b5e) (w 0x3f8c595494d929a 0x2bc27f1caf9135a 0x16342964af18b5e 0x26b457c8b2b0fc6)) (q (w 0x3f9e24889868b1b 0x3fa643d831310c9 0x13127f5c5210145 0x4e44964fed88c2) (w 0x1c9c4124fef915a 0x16cc2d887c29fe3 0x3f8e0a28fe28b67 0x2caa7f9c07b11b9)))) (q (q (q (w 0x230a7fac07b1ae2 0x7a470d4ff780f6 0x3fee03888709ff3 0xc6c18f83770381) (w 0x190c3804ffd8f7a 0x245c07588cc9fff 0x400e2268596a003 0x16b442a8985141e)) (q (w 0x245c71b88a2a00b 0x7c46c649219242 0x2d6a6c6c02f01e6 0x51446250079d42) (w 0x402e01a8088a013 0x5a2806c06302d1 0x492807c5bf018e 0x83470d5011818a))) (q (q (w 0x1eec3e984a0a027 0x1f4e53d894e8943 0x314253dc0e31655 0x9f45d44c518666) (w 0x33bc53d50158e3e 0x77a53dc0771f0e 0x3f72677cced0ede 0x3af437e4fdd8e46)) (q (w 0x65c0cf8860a02f 0xcf436a86fca033 0x40760ea8e54a037 0x407e28b851f024d) (w 0x1cca7efc6d71fbd 0x3ed44585021807e 0x232418989129f6b 0x15e40638128a047)))))) (q (q (q (q (q (w 0x2eae0cb8baaa04b 0xd1619e83450391 0x261a813c8270cf1 0x1aca814c54d091a) (w 0x2eaa815c29b09a6 0x95c52c4bab8e4a 0x9540b4502d8d3a 0x164043502f872a)) (q (w 0x39da08bc1170b02 0x310c59750318daa 0x1b5437d4b2f87b2 0x364e0e58d929887) (w 0x1f0a819c4cf0f71 0x5d40bb8735200a 0x14ba81ac07300ee 0x2faa73cc52d1cf2))) (q (q (w 0x16ac41e87c30c6a 0x38c57c8a7b0e6a 0x1dc0398e7902ea 0x1f7c3a088430a9e) (w 0x5cc8014a7b90ae 0x29ec2d68af90bd2 0x1d0442a87fb141e 0x60c44f45e98a9e)) (q (w 0x2dce10f8b7294f7 0x16525f5c2570d39 0x39e62698caf02e2 0x400e0a184310b31) (w 0x2d9a81bc1831139 0x1ec485503983aa 0x40f60e58d4aa077 0xf2a81fc07b120d)))) (q (q (q (w 0x1c844ab5041835a 0x41167fb88dca087 0x411e474821f1295 0xf32824c5470a81) (w 0x60c58e504b835a 0x413e038887ca09b 0x4146433813710c1 0x2212829cd7304fe)) (q (w 0x163282ac18f0312 0x21fa2c6c55101ba 0x3fd282bc1890306 0x15844894ff5875e) (w 0x416e03d9059910e 0x4176498814511d9 0x257282fc56111d9 0x2be2830c8990ac2))) (q (q (w 0x41962f190639b82 0x2bca82fd05f1105 0x217a833c8871ae2 0x17ba834c06f15e6) (w 0x1ec707506b8926 0x22642a889249c1f 0x41ae830906aa0db 0x3712837cd870d41)) (q (w 0x2ebc4595071834e 0x25b25d7c899124a 0x17ac2f690590922 0x37047a8496d8bc6) (w 0x6340c4885e9ea3 0x41d67d48e1aa0e7 0x121c06e8bcb10ad 0xebc3a98189130e))))) (q (q (q (q (w 0x14246024bcb8aa2 0x264424c845312e2 0x3bbc57c88570c5e 0x41e628c853ea0ef) (w 0xc142a280271a51 0x1bec2b78652a0f7 0x40fa83ec3311732 0x1f0281fcff3147a)) (q (w 0x171c0b6507f884a 0x1fec59a895ca103 0x420e2f18dc10eae 0x1adc3618a271731) (w 0x1bec31086c68d6f 0x14ec37886248c43 0x14dc3118bd4944f 0x37dc31086b5144e))) (q (q (w 0x18aa310c6b70602 0x1bec61d82fb0a6e 0x188436086b91732 0x2fac1e346218d6e) (w 0x150c31189ca8d6b 0x1ade5f0858907ae 0x21f2513cbf314f1 0x21d23d5c5ef0f56)) (q (w 0x1bc437886716e6 0x1eac61dc8030e7e 0x42160a289328f57 0x95c837508791de) (w 0x305c1e690898726 0xaac0e486b920fa 0x188612e862116b6 0x6243d585611df9)))) (q (q (q (w 0x417c8268d9c8f57 0x36766e0908315f2 0xe441e34efd97e6 0x41347a283c6a09b) (w 0x21bc83f88669e8b 0x178c6e0806f090a 0xfcc7a2904d8312 0x1c1c492825d16b6)) (q (w 0x1ad283ec7531796 0x34ec3d58c8f0caa 0xaac17d86c10392 0x1884382907d051e) (w 0x1d4c1d78bcb124a 0x41f606981070e0e 0xf2283fc4b31429 0x3bf483e47f58fea))) (q (q (w 0x62408385e30c42 0x2f2c3838753124a 0x2c82310c0d3075e 0x1b0c5594efd8d86) (w 0xc041828efd03ea 0x41f665485429dfb 0x3bf2841c9750905 0x2f2c12e89250c42)) (q (w 0x4c40b646218ea6 0xe4c02d897f1dfb 0x413428d8517090e 0x34e483f85890906) (w 0x7245c985471bd6 0x34ec31486bf0016 0x62408385e307e6 0x188417c8331064e))))))) (q (q (q (q (q (q (w 0x34c49280f901f6 0xebc5e587070ea6 0x422e2718a7c9a73 0x1b1c29d851916f9) (w 0x2df62f184832116 0x353c098906112fd 0x11e40e4800b147e 0x19545be86a3090e)) (q (w 0xc9c0c48107191e 0x183c07c80fb01a6 0x2df619882f70e0a 0x12146f884592101) (w 0x33c1c9800b00b6 0x120c8268a4f0392 0x36726a7c1070bc6 0x62408383af0bc6))) (q (q (w 0xe4c02d816c9b3b 0x293c0e4800b1596 0x1b1c36f85210a3a 0x24942f18d4f0a72) (w 0x69c5cf4d4f81a6 0x353c826c1c91be3 0x34e43078b7d1b3a 0xbdc49280fb01f2)) (q (w 0x1c1c5e583af01a6 0x1c143108331064e 0x422c2414b7d8ea6 0x353e59083f31a73) (w 0x2b5c55983f51a71 0x121c61d85ee9a73 0x1b0c29f85470d46 0x26f477f8d39051e)))) (q (q (q (w 0x6241d7825d1a9e 0x24945be87530e0a 0x2f2c38386210662 0x354435f89968bdf) (w 0x2aba35fcb2107e6 0x2b5c1fa8d352106 0xa3c3d54c3b860e 0x41c1d785e31876)) (q (w 0x1eae12e87530e0e 0x34d45578e290b11 0x30ee1838ad7000a 0x72469ccdf120c5) (w 0x1b0c29f85471a9f 0x150a6a8c3af0bc6 0x367601c8b0b0842 0x30ea840c0570115))) (q (q (w 0x17bc35f87ab1aa2 0x9743828b7d124a 0x2f2c0c481070bc6 0xcc419387530e0e) (w 0x289c7e545ef8c42 0x5144334621865a 0x1eae0bc806f10de 0x14a2f7c6210bdd)) (q (w 0x3ec0054a27887a 0x17ba61dc0f916fb 0xe4472045ef8e12 0x420e1e681b71aa3) (w 0x422e3a98ca30015 0x2d6c5e589251d86 0x2f52846c33104ba 0x423e3218cbf0a6e))))) (q (q (q (q (w 0x3b0c00584411541 0x42343888753124a 0x9746fb8b5b0046 0x423619885ef1796) (w 0x305a848c4831ad1 0x2a4849c2bb059e 0x2d6a846c5ef211a 0x3ec07c825d2116)) (q (w 0x2a82845cbcb124a 0x41c82d50958cce 0x6243b087aaa12f 0x353e2f18d4e8ec3) (w 0x353c82f8b391b3d 0x422c193870b0ec2 0x34c0c48107075e 0x2fcc7fa4761a11a))) (q (q (w 0x422e06981891ad2 0xf1c1e68d0f20dd 0xfcc63084830d32 0x184c5e5810710da) (w 0x2b1c34246998bde 0x1a841e3862304ae 0x422c34c84b31dfe 0x27ba84cc5ef0e22)) (q (w 0x32a429d8dfd0b46 0x1c4449283f318c2 0xbfc5ad90992116 0x184c8468bcb04ba) (w 0x21b23b0c5ef0ec2 0x3fd2845c6131a76 0x42660c481c91be2 0x121c23e8b090115)))) (q (q (q (w 0x2c2208057130e 0x41841d781c91a9e 0x249407c80fb2132 0x41c3b083271f96) (w 0x42340698bcb0312 0x4236221800a8ec3 0x390284cc14f0b4d 0x2a417d82bb1f52)) (q (w 0x3b2a3b0c5ef0ec2 0x424a84dc3311cfe 0x427612e8c69000e 0xc042a280b12125) (w 0x3e6c31189250662 0xc04182909b213a 0x1ebc2a250938662 0xaec49286b50162))) (q (q (w 0x424c1e382cf0392 0xc041828bcb0bde 0x2c843a9509d8ec2 0x2c40e4867d147e) (w 0xc9c4928c1d060e 0x17bc3b09093213a 0x143c53e509f9796 0x2c841f984830a86)) (q (w 0x2a9469a84f6a143 0x35a485081f5000e 0xf0c04350a384ba 0x15c119867d04b6) (w 0x13942a242338392 0x1a7425c87af07ae 0x2c0e4867d0d42 0x7c425f8d9d0466)))))) (q (q (q (q (q (w 0x19f40e44233864e 0x427c8518233147e 0x1d84849870b124a 0xc9c0838bcb0bde) (w 0x34ec2224233a13a 0x11e42d344458c26 0x34a44de86a30e22 0x162428b83d5088a)) (q (w 0x2c42a2853f0826 0xc1c0038009015a 0x32b43514445983a 0x151429f86230a8e) (w 0xebc2f186b709c2 0x11143888613020e 0x2c6a2c4c5e3020e 0x9c55285430a1e))) (q (q (w 0x16240fa89bd0392 0xc9c1198925088a 0x424c2f1825d213a 0x6245e585ef0ec2) (w 0x37c47e54233820e 0x14fc2a3870b20ca 0xaa405881c9124a 0x1d841d78c1d060e)) (q (w 0x11160c48bcb0bde 0x143c333897513dd 0x2c841f985431952 0x424c2f189250ea6) (w 0x41c5e585ef0ec2 0x1c2c27b45898466 0x249455285430a1e 0x16240fa8007004e)))) (q (q (q (w 0x17bc3b0825d088a 0xfcc83e44459796 0x249430987530b13 0x1d848498233088a) (w 0x21f2222cbcb0bde 0x199e4ab8987093a 0x215c4b88e710ddd 0x23bc10f89508d6f)) (q (w 0xaec16783c692eb 0xc0418281f5000e 0x1adc4ab4b1b84ba 0x41846cec95d195b) (w 0x8cc2228b1b0612 0x41c1d787612126 0x27ba119c5ef1796 0x37f45c98c0b1e56))) (q (q (w 0xfcc6308ca9132e 0x9c6a044459cd6 0x3fe23b0ca0b183a 0x18841194b1b838a) (w 0x104c84785848467 0x32fc1808bd50a32 0xcc47ed86431cee 0x178c5f990628c43)) (q (w 0x302e1d78d690e1e 0xc9c0e48d391ad1 0x1c3c0c483af1816 0x1a62605c5e30466) (w 0x1c345e5908b05f2 0x249234cc2330bde 0x42844924ca9a0fe 0x2f2c6058ca90d32))))) (q (q (q (q (w 0xcc41cc90069817 0x2d6c62e8ea09953 0x6246a78fca997f 0x1c3c65f8327075e) (w 0x302e119825d1816 0x1ec4508139120d 0x17ac40189a302f2 0x35a45f9870f1b82)) (q (w 0xcc41d785e301a6 0xcc41cc8ec69a73 0xe2c7b88c769a9f 0x2bc648b8af11146) (w 0x33c23084651df9 0x293c264838b12fe 0x420c24181b7090e 0x1bf2067c5e3079a))) (q (q (w 0x30941eb8b930a26 0x3e40678483094e 0x309c3878af107e6 0x184c6a780d31a72) (w 0x33e1d783310e1a 0x1c3430984451249 0x184c2c489248993 0x33c3a984c90e1a)) (q (w 0x17bc5e58189020e 0x30da067cc0b0466 0x3b2c32983d3083e 0x2bc61988b5b054e) (w 0x2bc465f83091b39 0xebc60580cf04ba 0x3892067c2330bde 0xcb41e381c503d2)))) (q (q (q (w 0x30de1968c4e9817 0xcb40e28b771d7d 0xe2c3878dc0989f 0x2be419685e3078e) (w 0x32fe1b383c698ef 0x8cc06783af18ed 0x1a642a140cf8312 0x381484b83f320fe)) (q (w 0x178c38686130c42 0x33c2a38233020e 0x32a483046218bde 0x8cc083825d0c42) (w 0x188c5ee4621819e 0x3a840e48df70dae 0xe6419886fd17aa 0x416c2a3870f1c1e))) (q (q (w 0x33c11985ef020e 0x2e4c2898bdc8d33 0x1bf4387892507e6 0xfcc2a14c778662) (w 0x31dc70284c91a73 0x17bc08385e30d32 0x2f2c06785470466 0x2bc483044c98c42)) (q (w 0x41c12e86210992 0x132606782330bde 0x17bc0838c3720c1 0x34ea310c4c9019e) (w 0x381403d89131c8a 0x151c2f181e91e22 0x1a6462790608d33 0x33c2b084c90c42)))))))) (q (q (q (q (q (q (q (w 0x33e08385ef0466 0x2382119c62f131d 0x191c52c44c99b46 0x14dc57345ef8386) (w 0x5ec1e64621804a 0x2b9e68481c88d33 0x2264578d04b1f95 0x3bc57a4bcb819e)) (q (w 0x313e16e8c1695eb 0x28a616c1ad1859 0x396429f81290a2a 0x153c49240a381ee) (w 0x353e5bb8e1a98ef 0x386a6d1c02703e9 0x722707cb5b1cb6 0xcbc44c4e5b8556))) (q (q (w 0x2292067c0cf1796 0x199a5e5cb1d147a 0xe1c1e34e6b98ee 0x29de0e18a769d7f) (w 0x3b2e4498551123d 0x3bf6441855111bd 0x228e43f85511145 0xe25f5cbeb0795)) (q (w 0x3cae043808d083a 0x84c7494f7184aa 0x11ae12c846a9d27 0x3f62431c25d10c5) (w 0xea41af4fd985c6 0xd861d4836086bf 0xd6a1b1c3a906c5 0xea41ae435b8752)))) (q (q (q (w 0x36a62ec8da886bb 0x39fa7edc5db2005 0xeb462c4e7f8656 0x3b460e28ed098b3) (w 0x3c2a781c3ad1e05 0x1c8c4d54f0b873e 0x174e2e98b329357 0x2942599c71b1bb5)) (q (w 0xe7c7df4a518742 0x39ce2878e729bb7 0x3d8265bc3a9196d 0x68479e4f6187a6) (w 0x2cb61d68b2c9e7b 0x40522efc5df13f1 0xea45a049f98756 0x1ff638e87fc9683))) (q (q (w 0x2ea239dc3ab0e75 0x6f431f4ba9873e 0x18fe1d48cba837b 0x3dd22ebc5d71cf1) (w 0x173c71b4cbb875e 0x38de1d68f008b9f 0x26aa73cc3a91da9 0x1c742e949ab8742)) (q (w 0x3b561d58f728ba7 0x378a4b5c3ad12d5 0xea47cb45d98bb2 0x106620c8c3c9bc7) (w 0x2ea25b9c3a916e5 0xe8c2ea4ba98e3e 0x45e08a81168bab 0x7222e7c1830b9d))))) (q (q (q (q (w 0xcb48094c3d84a6 0x41ea780c9bd038a 0x21c2704c3011c12 0x1ec03789091dfe) (w 0x3dd6067893e9ee7 0x4e4477870f1265 0x268c8348fcd026e 0x6c443683af0e32)) (q (w 0x5ec7ba81ab0366 0x21ec2ab885e9f2f 0x3fe62ab88989f7f 0x2a12801c1371df5) (w 0x37458e5013819e 0x7241938db4a02b 0x418e703905b979a 0x41a62ff8b8f0b0d))) (q (q (w 0x169a83dc8bd11bd 0x2ebc499507d8a1e 0x41fe7cb83ca975f 0x420e43781851115) (w 0x2eba845c18510c1 0x2ebe1d789ad0e7a 0x722847ce070391 0xe4c8475093865a)) (q (w 0x41fc7cb8baf0722 0x41fe19783cc975f 0x22ca5d7cbaf1f2e 0x1c3c5d7508f82fa) (w 0x22cc8479014975f 0x37c4492889911de 0x1cf456c83cd2126 0x3f2c5d783af135a)))) (q (q (q (w 0x5f458e4baf9f2e 0x427658885fea12f 0x3d942dc85bb1b9e 0x3e5c83f8baea13f) (w 0x2c7c0be908a975f 0x17ec2bb8c02963f 0x2b4656890688aef 0xf327cbcbf30735)) (q (w 0xf7c494508b8662 0x17fa850c52f195e 0xd941334ad195a2 0x230c0f08e1b05fe) (w 0xcb45d783c7038a 0x4296157800aa147 0x3a42735ce6b127d 0xc246ce83271b02))) (q (q (w 0x428c1e3832f1c0a 0x184c74f8baf1186 0x36065d788c32146 0x3676702817b0ccd) (w 0x237e46f854f11c5 0x3d42853c70d1d21 0x24fc6ce81a70e16 0xf1c197817b214e)) (q (w 0x1c44854d819b02 0xc64a4d9d90e6 0x3d467fc8924992b 0x2ebc4618e9b078d) (w 0x4dc5794e9ba146 0x22cc1d489251132 0x23bc1d489ad0e7a 0x6ac0bd8e9b1ff3)))))) (q (q (q (q (q (w 0x39aa6c0cd810362 0x5ec7488ff9035a 0x39ae4ae8e951a1e 0x3a6e0f68fa91c49) (w 0x39ae6c090a31cd5 0x429e44990151159 0x6ac0d88e951ff1 0x5ec8518d811cd6)) (q (w 0x28fc69081c89b03 0x230c735c3c7064e 0x3fe65d78d811516 0x3fe4851ca0d1185) (w 0x3a2c4614ff9975e 0x28fa745cff9175e 0x39244614e4d9c9a 0x28fc12b8e4d175e))) (q (q (w 0x3fe41e18e8b14f2 0xe4c7284d819b02 0x230c74d8d810722 0x36067fc83c3175e) (w 0x424a745cf5b006d 0x2b645d788c31062 0x36066c083cd0796 0x381c74dcad90391)) (q (w 0x3d467a882329eb7 0x239444790151151 0x429c4744ff99236 0x1c247485093923e) (w 0x41dc49f50a79b02 0x2574702817b2153 0x42ae35389571292 0x22cc44c901511dd)))) (q (q (q (w 0x1cf485581ab124a 0x5ec38490a7135a 0x199c49f50ab9b02 0x31dc49f466782f6) (w 0x6c40d68667215b 0x1c248558e9112ba 0x2ebc4618a0d1b02 0x3d42855c3cd0ccf)) (q (w 0x25744a490ab0612 0x283483f8957214e 0x199e5d788c30cce 0xf1c53c8dff1c99) (w 0x29647138e4c9bff 0x3d446908d229ea3 0x2ebc855c8c3214f 0x428c6c086670e0a))) (q (q (w 0xe4c7a84667975e 0x1c2446183c71bfe 0x6cc7e54baf8e0a 0x37fe067893f1b03) (w 0x230a5cbcb9705fd 0x423c44c50af9bfe 0x16f460483d6a163 0x2b7c2ff85fb0b86)) (q (w 0x230c6ff9062a167 0x42d60be88a69bff 0x3a841b281e104cd 0x99e1e383871c9e) (w 0x21d21b2c07110e5 0x31741334e4f80e2 0x99e6ff8e9d1bfe 0xf9a6ffcf751185))))) (q (q (q (q (w 0x2f5c30e4e9d8f92 0xaec0e582fb0162 0x2e5c5ebc2cf1c36 0x18141d48857101a) (w 0x25444a48e7111de 0x99c1e3895b12ae 0x6ac8594b978cce 0x3dd606990969c37)) (q (w 0x386c1ec88b30a86 0x4184302893f16c6 0x256c4a8889911de 0x1c644d1832f0cce) (w 0x32b42a38857101a 0x2e5c18482671d22 0x2e5e4ae894912ae 0x21f270dc2671d21))) (q (q (w 0x9fc1e690b38366 0x39641478f1684ff 0x24fc83090a89e2f 0x34c54c835ea153) (w 0x3c5c44c9097026e 0x2a6638c873f1346 0x22cc0d181ab2151 0xf1c0bd83731532)) (q (w 0x386c35388ef079a 0x25245cb82670cce 0x321c29f4a9992ae 0x339c4fe800a990f) (w 0x2f2c461891501a6 0x6ac43e8fcb00e2 0x386e477817b0366 0xe4c2e684e3190d)))) (q (q (q (w 0x386c1e58adf0bf6 0x31f449f86c90e0e 0x210c2a390610dd6 0x1c643a082331346) (w 0x18bc47781c90752 0x2e5c133860f0cce 0xcb419783270612 0x25744ab89491532)) (q (w 0x7140e1839a8dd7 0x20341e38bd716b6 0x23bc1d4894910ae 0x24fc6e08eb09533) (w 0xd8c1be8226972f 0xc043bc828f1716 0x1b406980d50e66 0x6c444c909700d6))) (q (q (w 0x1c6439f89a3172e 0x24cc09d817b0752 0x2cd21bec8ef1166 0x6cc44c893f1b82) (w 0x1c2c1be887d035a 0x19640bd8a9904ba 0xea44ab87410ff6 0x3dd444c437d91de)) (q (w 0xf245eb8e590602 0x215c4d1880d06fa 0xea44a488b30e32 0x255c738870511de) (w 0xdf637582670cce 0x21f403789d31185 0x109473647798366 0x93c385866d1266))))))) (q (q (q (q (q (q (w 0x17ec34385a90796 0x283c49f87790bfe 0x1adc42a854720c2 0x23bc45981c90752) (w 0x1bac133861112ae 0xcb419783270612 0x13a42ff437d86fa 0xdf2336c5691b86)) (q (w 0x3eb21bec6eb0e0a 0x230c7a28687838a 0xf340d5893f019e 0x24fc0d583ca8d6f) (w 0x1bbc0e490610726 0xc24193832f065a 0x23bc79988430d6e 0xdf413389571ce2))) (q (q (w 0x6ac0d38a8484cf 0x1bac382826686fb 0x834222426792ba 0x8366308d3b0b12) (w 0x832222cff71229 0x35a22c4cd69212a 0x2c6a35bc613041a 0x4dc1af46eb865a)) (q (w 0x99c50690ae8ef3 0x72259ac3cd1533 0xc9c54c8b97979a 0x2b6a5ebcb35065a) (w 0x12de25b8dcf1562 0x23425b80fb1e55 0xcbc1e58a6104aa 0x99c49f86b7065a)))) (q (q (q (w 0x33c3338b351532 0x2ae256dcbd71186 0xfcc3148a2505f2 0x24fc6e186570ea6) (w 0x230c0678adb0e16 0x99c3338b35065a 0xbe435f4ab99532 0x1d4c35fc3f30c52)) (q (w 0xcb449f866d0cae 0x2ae446180cf079a 0x19b654c82670cce 0x9a41b4824f14c1) (w 0x19b40f683cd0796 0x37fa336c2671532 0x41347e04a998356 0x2a641e48327065a))) (q (q (w 0x1c241c58613041a 0x19b413386670e1a 0x230c35b86669533 0x99c461858904ce) (w 0xe447cb45898cce 0x37c47218df10792 0x19b413386eb0b12 0x28522c4d0af1532)) (q (w 0xcb46b486bf1bfa 0x230c1338667079a 0x390c6f887f48d6f 0x162435b8e071be2) (w 0x99a2c4c66d215e 0x2302133c589141a 0x28a2c4c91300f6 0x2f42051c32f0ada))))) (q (q (q (q (w 0x3a64351432f8a8e 0x361c80381c51516 0x6c46b4826718ba 0x1952336cdff1186) (w 0x35a46c386a3142e 0x230c0d8866d065a 0x19b613386671bfe 0x19b40d590131185)) (q (w 0x19b40d98dfe8cdb 0x3c047b9466da0c6 0x1ade471909701a6 0x72435fc3271a15) (w 0x1adc45386eb973e 0x26b483f873d111a 0x360c70380cf0cce 0x3bfc48a46b784ce))) (q (q (w 0x1bc03d8f0110fa 0x22cc44c909701a6 0x360c4d6873d11de 0x230c35b80a304ce) (w 0x28e33390af0cda 0x390c1e483911c1d 0x381c0518b9f0cda 0x28546b440a3a15e)) (q (w 0x1ade0d9866d9c46 0x37fa3fac3f31689 0x28c33386b78d6e 0x416a460c8c304ce) (w 0x9645304a999816 0x13041e6808d0d42 0x37fc3368ab98796 0x28c4608a990cdb)))) (q (q (q (w 0x302c37582670cce 0x28e46180a31182 0x23060e2832d14ed 0x26f453bce230d45) (w 0x26b439e87ab01a6 0x360c0d9817b0cce 0x37fc38382671182 0xdf405187091186)) (q (w 0x3f2a54cc8c3019e 0x2a644618dff1572 0x1bac05182670e12 0x77a54cca991c0e) (w 0x1d8c4e287710002 0x1ade35b88c28003 0x1bac35b866d1185 0x2a6438485ef0d6e))) (q (q (w 0x99c33380a30e0a 0xd9c0f082fe8147 0x39aa336c3c31d2a 0x99c051866d1516) (w 0x34847a8466da0c6 0x28fc72488c1147e 0x99c051866d1182 0x1bae19686868d6f)) (q (w 0x429c33e8d510391 0x19b43758a3f0d6e 0x1b1a336c2670146 0x273c1eb84e320f2) (w 0xbe417a89bd0d46 0xcb4691867f04de 0x1c145d7860f1ea2 0x28c12e86670cda)))))) (q (q (q (q (q (w 0x28e0518a0d04ce 0x255448f854f1271 0x199e46f88ec84cf 0x187a336c6cd1391) (w 0x132c1ec86b3156e 0x3b0a35bc53f0a86 0x6342e546eb855e 0x237e30286b68b97)) (q (w 0x32b24e2c2b31d85 0x3e43b64a99a0c2 0x2ade05188b88edb 0x6e255cc3210f65) (w 0x2b6e047808b00aa 0x21a259ac20b03e9 0x584045419b8336 0xc8444c4161811e))) (q (q (w 0x6744414b459206 0x28c6c44baf91b6 0x2a665a28a9897a3 0x2d1615780f915ad) (w 0x2a660518bd11531 0x2f5e1d483a311b5 0x19cc4c44c0b8146 0x25444c88b330d96)) (q (w 0x1264386894912b6 0x20b418f831b092e 0x9f43a08cad1dde 0x2f44481818f1186) (w 0x32b2643c9570146 0x28d40058a470612 0x321e54c8bd1190e 0x254446fc0f711bd)))) (q (q (q (w 0x1c344a4895b215a 0x215453785470bc6 0x240a685c857101a 0x342c6434d21831e) (w 0x321e3848a9917a2 0x704637837710a1 0x264428487bd0f86 0xc6c24b84991292)) (q (w 0x32b47778af9063e 0x2f5c48188ef031e 0x26464ab80a3190e 0x342e18380b11839) (w 0x215c4068a311291 0x342c0e5854307b2 0x249407b85470a7e 0x264454c8bd70a9e))) (q (q (w 0x348e4ab8c870146 0x28c40e586c3060d 0xf644a48857101a 0x2f5c07b853f0a86) (w 0x26442a3854f124a 0x28c54c8c871a46 0x173c44a499192ae 0x251254cc87f1116)) (q (w 0x173e45489290b9e 0x321e4728b391251 0x348e46e8b39120d 0x4920cdc19b1109) (w 0x24926a8c0b90342 0x37fe2a3854f0a7e 0x2a707cb350115 0x28f46cf4e1b814e))))) (q (q (q (q (w 0x367e06980f720be 0x29ea721c1a102cd 0x63c4784a7b831e 0x39ae0c788f89c93) (w 0x23ec47a8e8311e1 0x40a424d807c9cdb 0x1cd439687c30e8a 0x27223a2c01301c6)) (q (w 0x3c7c1ce898f06ee 0x3a0e3a087b10642 0x126c4288ffd0781 0x2063a087b10102) (w 0x15c41eb8c7d18d9 0x4c810449b92f6 0x26444ae45718382 0xc8e31983229323))) (q (q (w 0x3caa74cc2bd0391 0xddc39b41b98372 0x2be419785949d63 0xd3a197c9ad0fde) (w 0x2cc0f082d7023e 0x13b44e28c7d060e 0xcba08fc0f90566 0x36a2197cb2b01a6)) (q (w 0x34c4ca47cd8f9a 0xea459585d51716 0x3c0678286c6932b 0x3f4a782c52102d9) (w 0x143c7304f178742 0x1ee2730c4f707a6 0x174407480e307ba 0x25244928f33995e)))) (q (q (q (w 0x2be42d585ad12b6 0xe8c4d687e30076 0x28c48185e3215a 0x22ba7a2c9330e12) (w 0x158409c8a9911be 0x366c57c832f0a8e 0x173c4a6880d106e 0x28c45c88c310ae)) (q (w 0x3d143868a35065f 0x12041f588468b9f 0x864813494d8906 0x174c32e86630f76) (w 0x18144a689150856 0x20744d687ff0d12 0x25444ad894910aa 0x3bbc2d585ad090e))) (q (q (w 0x28c45c88c315f2 0x4164259894c9533 0x1adc07b807b10be 0x215c41b880d0c0a) (w 0x15844a8806f0a8e 0xe3c288816c8d6f 0x314475084f70a2a 0x3dc0d08ad70a7e)) (q (w 0x21e444a894d80aa 0x25344394ad78012 0x1bc56b86b712d2 0x230c54c85470ac2) (w 0x26442f180a31172 0x173e2e78f450012 0x23fc47d88df1109 0x28d42e746b791f2)))))))))) (q (q (q (q (q (q (w 0x173e49987090e1a 0x178c6e08c7715f1 0x2a665a2800a929b 0x1acc20086cd0f11) (w 0x134c29580931882 0x256c4a4800b0c0a 0x16ac2d68951124a 0x26b43f18af91dde)) (q (w 0x1e268568857106e 0x3e7256bc5e305c6 0xd4456b4b4589a6 0x1c342e78ab71532) (w 0x2f442f18788956f 0xb8c1a885cf0e1a 0xf0412483bc8f13 0x1ec42d6895b1b5e))) (q (q (w 0x1d0457c898f1306 0x28da750c90315af 0x151c29f854309ca 0x1bac18480f91d42) (w 0x3e462281e1137a 0x2adc5e887890016 0x1c242e789910146 0x3ccc81d45cf9266)) (q (w 0xec2e883d90906 0x1e242f489448f13 0x121c2d685ab0fc6 0x153c57c89ad1dde) (w 0x173c60588c3124a 0x9342c7863e8f13 0x18146f6866317b2 0x240c4a4831b063e)))) (q (q (q (w 0x25d44ad8ea112a2 0x16b442a881d11de 0x2ce446d4ab795f2 0x2ef40a2888297a3) (w 0x34c07b8bd1162a 0x3bbc243885712e2 0x26440518d4117a3 0x367c6a04c458012)) (q (w 0x26b439e8789188a 0x1e262e78c0b0012 0x14b41f284010999 0xf9665789450a5e) (w 0x350447780d31671 0x25167308d28899b 0xf92266c0090999 0x1f8c2d585ad0e8a))) (q (q (w 0xec4d68af91dde 0xf96492854f04ba 0x2f444a28ec504d9 0xf940048eef090e) (w 0x3bac2d689c88e8b 0x3b140e48487057a 0xf04124826d045a 0x203430e86e70baa)) (q (w 0x15643a087b110ae 0x2f4618f8fbc8dcf 0xdd43a1873700fa 0x4c50387c306ee) (w 0x321c0a29005132a 0x72c0f086e711ca 0x251460e83d908de 0x15746cf85430d6e))))) (q (q (q (q (w 0x1d142a385610ab2 0x1cf440688370f62 0x244d688570e82 0x302c1f2825d0076) (w 0x1e2405189910b9e 0x16ac2d6808080fb 0x3bbc48188ef10fa 0x387c03e408195f2)) (q (w 0x1a9c2f4407d8f12 0x25244618925074e 0x1ade5b9895087cb 0x1adc59c80992069) (w 0x226235bc7190e7e 0x154741808d0342 0x16ac2d68dc1090e 0x240c57c8eef0102))) (q (q (w 0x1b9e1d485e31292 0x272439b831f0d9d 0x1f0c1bb83751076 0x25c48028995079e) (w 0x25244818857028a 0xea437385590aba 0x173c35380a311de 0x1a2455b407d80fa)) (q (w 0x230c05183a71322 0x1d846ff46cf8b9e 0x2494373cd9f0a86 0x1cf436785470a9e) (w 0x173c05183a7135a 0x17a62f489488d9f 0x28c2e783e50d9d 0x282c7808c7c87cb)))) (q (q (q (w 0x1d0e00589c50566 0x1b3c307807d07ca 0xf642418e5e87cb 0x1f8c243895b0ba2) (w 0x1b3e2a789ad130e 0xc1459a8d510101 0x3a0c44c85e31b82 0x2be42d585ad11de)) (q (w 0xc241d389031292 0x2c48180f915ae 0x1d161d386cf124a 0x24944d6873d0dcd) (w 0x151c05183a70d9e 0x28c2e7807d0e8a 0x1b3a1f2c3e50e0a 0x28c2e7892517ae))) (q (q (w 0x7244de8a388d9f 0x2bd470486870936 0x3a0c56b88990612 0x16ac2d689491206) (w 0x28c74888ef15f2 0xc7c377449b81f2 0x1b9e3668daf0e6e 0x1b3c4c8849b0015)) (q (w 0x126e2e7807d07ca 0x239c0e4867d0d3d 0xe8c4e8898d0652 0x236c47288eb20be) (w 0x40144e4469f87b2 0xf041de824906aa 0x1b8c35882951206 0x1d043d885590c3a)))))) (q (q (q (q (w 0xea442b8837101a 0x150c1ec80a31292 0x256c18480f90a8e 0x72c0f087af0d3e) (w 0x13940588d0b1d86 0x151c6ff85430996 0x1b3c00580f90936 0xf9403e85cf0146)) (q (w 0x1840e4449b9322 0x20419483330342 0x3a0c44c80ef0602 0x16ac2d68dc1090e) (w 0x2be44c389491206 0x2c15983a90bc6 0x1f424d88ef0146 0x47c00540618b9e))) (q (q (w 0x24942a78060823f 0x1f41f2849b023e 0x2492030c9330146 0x237c830407d8a5a) (w 0x47e4a4895b12a2 0x2542199c70f00c1 0x25244ad8975151e 0x14e423d875287cb)) (q (w 0x282c6a080d300fa 0x1f8c46185a70996 0x121c57c85a9135a 0x10941f2407d930e) (w 0x1c2c42a881d00fa 0xccc1d388c300c2 0x3dc830407d8146 0x24943b68d4107cb)))) (q (q (q (w 0x18403e85470a9e 0x138453e407d8666 0x1b9a199c7290902 0x12343e18f510482) (w 0x31042848333122a 0x254430285a70996 0x16a43a088431292 0x1b9c7d2433388a6)) (q (w 0x198c31682470dd2 0xccc21286a30cba 0x210c40e848708a6 0x215457c89870c0a) (w 0x25244ad89510e82 0x240c344870b1b12 0x28c4c8806100fa 0x203441b811e80fb))) (q (q (w 0x1c2c48183a310ae 0x1f42a3854f124a 0x350203ec0610146 0x29f4241411f9416) (w 0x104c20b812a8667 0x126e1bc8360882f 0x186030870700f9 0x248203eca7d08f5)) (w 0x2be42a3854f177e 0x53445c8d9b1186 0x41922e7c1310146 0x1a7e00581491172))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,10847144907794660253719),(13,6937391252185562137352696987500616),(21,25390246351217788077613065),(22,123708951314577),(48,41210733276673834911023809606219186208),(62,1085484072322023622),(64,261367765267166671383399445501758711250976),(81,1116998822741934174),(102,4949432886693967323635782427803794),(103,7121267441558950232111),(128,117659959230615),(129,12618009843415447429145),(139,9187455913949270253707),(143,599232500034115663481835536518),(163,27202970889757340920266758),(170,981870491076845706),(171,119859250954395),(172,123709286916303),(176,936852636879167624),(178,66801121396443998319747208),(205,7084234350619175419937),(220,554655172238000519236088332422),(222,911232676960712175905661231149),(224,222104838832168),(231,31131758528153741401669642),(241,11745435783),(262,74962330121229603585056975),(281,316949224232528776009641082936),(307,9150666047630171045977),(319,8301904129060034191407),(325,33852837768987384746442792),(346,851282596369686674),(348,56826413423925238221193362),(355,1819518574713471015),(360,1080959577744744497),(382,824250001340702771),(401,2434168958625181997713866424156184),(407,1520416683814859924110894230245654383461874237466928177184),(409,132505379922118),(418,136901614207129),(420,1116998273120780440),(422,1116994424628682904),(429,11584825526706189451290),(430,1414163272303001642),(431,1414163272303001626),(432,1414163272302936090),(433,1414162721943142426),(434,126453501706319),(446,869283249305419823),(449,2250764014361208225820),(459,105565801365660),(460,1121502422638190765),(462,96718788228419618550841369),(466,215419702899913913437641719833),(467,105565599940671),(487,220457719136328),(493,26297235985448724523532298),(496,1540279456911450119),(498,9150553435095270432857),(509,65894353330339971014918343),(523,7416487435122425118868),(524,136905439715529),(525,136903225057464),(538,32039965665507386935296006),(539,56831271429371022594851252093598687308),(543,40047760296415756308813478763324555420),(546,1687726),(565,130302598029450),(575,114363101438023),(583,34155512103393492074094668),(585,113259362132049),(589,11584848044703789326362),(592,33853022367048455967801360),(597,1121528814205788361),(603,8302003221998886633617),(607,132506654941329),(612,8265123232005697019962),(614,2698703259708035677314119304178253685814968352),(628,1094495120404390089),(696,1918659565691582210066),(699,1085491220019675289),(704,136903761952921),(708,136353267695736),(710,316941969976580766388065665049),(717,8154447284910453022918),(719,133055739748507),(729,1837521980522823709),(730,3431499767861029175324),(736,121510733349021),(740,123160135155868),(741,12987016787982040104977),(743,185597739545060453750936940068641573281272772982194208),(744,12618090910408166268998),(745,12987052816778052313120),(746,53330676514872),(747,856757874586225719177231654945),(748,12765628834750780792858),(750,284758853980834210783664201807),(751,3247018808627060539418),(756,38217901326861546231811500386535587887),(759,132506856513705),(771,8195009592078595304595239553302568),(784,119310837670039),(798,33853797224871843798024232),(799,4722789854223926640666),(800,891425031574052344718489354278),(819,9150593984536695742522),(822,299616854830509825973505589292),(827,4021867631414115401768),(835,8929061902373466005673),(839,21270102383924464616588045829473239072),(844,12953518113),(847,2431042594571867127713902146745951622257115168),(858,1085495066498629805),(859,318525565053557452243444549614122861715488),(862,134704335896755),(863,869295345544462493),(872,112443752355270242096021554),(879,136355885252793),(885,968376736571383955),(897,1121523865061097589),(908,237503102304318),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,34456525915544702910005266),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,3449143),(925,31435871654542306642878486),(926,3514655),(927,3547451),(928,227057741840446),(929,5030639290086280484489550432911494),(934,3449113),(935,3514649),(936,3547417),(937,1687599),(938,3547421),(939,3383583),(943,1121530462063755417),(945,216057524879400),(946,32038452888361113923944458),(947,220455571390504),(948,25995004526041467670028294),(949,3187043),(950,986407080079843475),(951,3186983),(954,3186987),(956,1414163272303001629),(957,3481903),(958,3547439),(960,132505044336785),(961,3186995),(965,3383607),(967,3383643),(970,3547447),(972,8634085096041432768608),(974,2596309380213084992756451431940122),(975,3416379),(978,2842939),(979,13872496542762679066649),(981,5801308944721869864794707848331286),(983,136355079839911),(985,299615645461891771489036132384),(986,3547457),(987,3187015),(988,3099395317538511470598),(989,218258695880776),(990,222656742391880),(991,1288077325875019802),(992,3394610777814538125334),(993,224306009833544),(994,8302030241399372595339),(998,12802522322347705884742),(999,3481935),(1000,3514703),(1001,9150639005139001606187),(1003,34457559077345613054541842),(1006,515045625596097268704669745178),(1007,3449175),(1009,3514711),(1011,21269514139569644596097982531423895584),(1012,2842911),(1015,3514715),(1018,1085494518890553551),(1020,3210003717241516040217),(1022,299616551934922587820161171488),(1023,3514721),(1024,576509136654090295),(1026,1544791853705740358),(1030,3449191),(1031,11585073225236054728730),(1038,3416427),(1040,3481963),(1045,316940156329556390618482655294),(1047,3481969),(1048,12685009069),(1050,35063091988392191936053318),(1051,3449203),(1056,100949254004974105169363023),(1058,12987084341976047943712),(1059,74962293200719307437859016),(1061,74962293200719307437867208),(1062,792320313167227029267520159773),(1063,190773858123838),(1064,38689094508322055652769824),(1065,2629943),(1066,228707009282110),(1067,230906032537662),(1068,233105055793214),(1069,316947410474810426097557692478),(1070,132505983910093),(1073,1080969473349263407),(1078,117657408553007),(1105,7895909108658951888924),(1114,100067236249654),(1115,12483674175),(1117,9150593984535890436142),(1118,9150422813659485626426),(1119,13872496542763753201752),(1120,869296994946195612),(1125,117659959230487),(1164,1062225701984066208323351543830),(1186,599232500292500697545736077446),(1190,4422095179085708171620452598792224),(1199,100949475365906288218857546),(1200,14832836817),(1201,13893189833),(1202,2629919),(1203,9150621011627119288416),(1204,9150621011629736509529),(1205,1396163716999209010),(1206,58491062446391488167112047417361137696),(1207,113813212446865),(1208,3449209),(1209,1008908577555570715),(1210,128655343083563),(1211,73450914556265487358607560),(1212,1585320401054597185),(1213,118211795427475),(1214,1035947773545725979),(1215,316941969755170284161741307926),(1216,3088695),(1217,38690090862203211029659704),(1218,38689205319407381120532512),(1219,38689205319405182097276960),(1220,3099395317540793450536),(1221,3481959),(1222,316947410622438425180156444710),(1223,38690090808160015501213752),(1224,614090803521052000414520320094),(1225,13893189703),(1227,9150666051479267770566),(1228,127008023109782),(1229,119311240388806),(1230,113813212455110),(1231,316949224232528776009104212016),(1232,116562259992721),(1233,3547423),(1234,1058448729051619463),(1235,91277699689437103546294314),(1236,13893156945),(1237,11806425149669892284448),(1238,235304079048766),(1239,38689094494807957900247062),(1240,8855139778499468304443),(1241,13960339527),(1242,968386083359498375),(1243,102266795728959),(1244,120410416398475),(1245,123158188392481),(1247,911162559004888571988586995760),(1248,68457696234288978104637167672406442016),(1249,123708951281809),(1250,1094492919300546707),(1251,11437526296992653131814),(1253,16175136973),(1254,13577348635934796931113),(1255,118211527385238),(1257,15772016813),(1258,837771247731761298),(1259,29017319088589939268976656),(1260,1044962122311065775),(1261,1121523864993988761),(1262,103914385440826),(1263,1085491219751624864),(1264,55314591967526261657600136),(1265,96718788228420168709439520),(1266,1085491219751575712),(1267,2596388618048186549767876729454651),(1268,2580767),(1269,102814874558598),(1270,1013431426891784399),(1271,1040449725382910154),(1272,1753183),(1273,2810167),(1274,10588710352276196474902),(1275,2810143),(1276,36574175430877293685628960),(1277,2547999),(1278,11745468555),(1279,1040432131183337622),(1280,9150593984536427307062),(1281,9150593972441799458873),(1282,1121496924475826326),(1283,213310893555784),(1284,284744949599716521441556217878),(1286,15503646895),(1287,3416411),(1288,34760011924706101771681818),(1289,136904834941030),(1290,127008023118031),(1291,118211460325577),(1292,123709084794958),(1293,136352327802993),(1294,16174129257),(1295,123708011643033),(1296,123708011634841),(1297,68009899709672679297040544),(1298,1013423729370775712),(1299,7637875377908189593739),(1300,14631485535),(1301,127005875364010),(1302,85766269542459),(1303,8892344067255361183910),(1304,13208413754460270542886),(1305,1008926173768187931),(1306,12550791307),(1307,8892375605099619737734),(1309,972895731307430035),(1310,1288079525166710806),(1311,1117025214578606248),(1312,134702658117778),(1313,12282355881),(1314,1035930179346415643),(1315,842274297670213779),(1316,132505715474633),(1317,16175014089),(1318,8855446081008020537488),(1319,1080987070167130256),(1320,96718788228417968880746513),(1321,3039547),(1322,1013428677307007121),(1323,130307833077932),(1324,132506856521900),(1325,1085496165473288361),(1326,118211460325511),(1327,8486484158686758821927),(1328,851282596570955932),(1329,12550791341),(1330,17833685210871661313736710),(1331,1918659564040838266886),(1332,32340684347767820887670790),(1333,113643749955256794804297784),(1334,13208332681418425950255),(1335,3416435),(1336,1630414672786972770),(1337,114363102060679),(1338,1116976274834137143),(1339,132506722246703),(1340,869296995013304476),(1341,105563586043937),(1342,132505379938511),(1343,129206509420683),(1344,129207314800838),(1345,15772115119),(1346,123154966773807),(1347,2434173912501107104681488659439663),(1348,1103514963975757970),(1349,106115490046121),(1350,132505044328583),(1351,13355960682153647882282),(1352,38689574254271261716135983),(1353,1013430327178813600),(1354,1085491220020134095),(1355,1035911484024561697),(1356,69521167570066619963097222),(1357,1116998270905163831),(1358,8302003220902328230038),(1359,1013428127551529110),(1360,127008023109834),(1361,1013431426891849928),(1362,118211594215559),(1363,995413729243398294),(1364,936862535503896711),(1365,1085485721589465289),(1366,11745321099),(1367,118761685573767),(1368,123709622509772),(1369,968389382498336903),(1370,136904298930380),(1371,1483630804157572917069843549913159662718439796456930271264),(1372,299615645461891771488432029721),(1373,7084387452663326171179),(1374,8154433776310325674119),(1375,1121529363693240532),(1376,123709890977992),(1377,66801232180508277658476745),(1378,8634112159971199967296),(1379,986402681496641734),(1380,7969961829225159319755),(1381,114363102093451),(1382,9187577558973267247304),(1383,1914089222441615402),(1384,74961702814824861489430680),(1385,1085481872359006368),(1386,1085491219147604166),(1387,2698703250069875007821684770039990587541094432),(1388,12953493664),(1389,67707520608728598027788424),(1390,132506252378321),(1391,123709555318944),(1392,9150598488137598763160),(1393,123709823721632),(1394,12885958753),(1395,869289297358069913),(1396,113812742299787),(1397,136905573990569),(1398,100065222246447),(1399,121509793374344),(1400,106115221364783),(1401,10551929457416452915225),(1402,828762948898070675),(1403,1013430876196315281),(1404,38689205319407381657403424),(1405,38689094629935189986885658),(1406,27506161805062804009533446),(1407,127007620407462),(1408,316941969902793790644325449754),(1409,1121520016703504534),(1410,8855450584058294812829),(1411,130307833176236),(1412,109412682498185),(1413,109413823348873),(1414,136905372786896),(1415,34456525915544701768908806),(1416,123709622419609),(1417,13208954238649336914018),(1418,113647919311233919278915609),(1419,12765628834750780792861),(1420,8523206506205483950226),(1421,8929264565456276480169),(1422,10551960980964577091606),(1423,85772108693537),(1424,1040449725517127830),(1425,13960339531),(1426,10551947470165225160721),(1427,900821639964467334),(1428,12654745688531666354198),(1429,4722789855321626198038),(1430,3209985700644520198170),(1431,911193692718559914615343013959),(1432,1085494518957400233),(1433,13577348635934797389872),(1435,120410483581133),(1436,38689094625415645897162774),(1437,132506252337354),(1438,1013428677374058641),(1439,6456936938231720009754),(1440,4722789853673566847002),(1441,316949223531480426020239458329),(1442,111829881547431942942285874),(1443,118761685926023),(1444,1121530462130856089),(1445,12953321529),(1446,1013416031648391321),(1447,15975159621249294188566),(1448,8486475169637500305608),(1449,109413756493959),(1450,1121523865061089449),(1451,75264635363109005894017224),(1452,1121520017039089872),(1453,8486331036855090659496),(1454,10551947485560401297437),(1455,130307229155533),(1456,4317051569790144544820),(1457,13208413754460270772294),(1458,1040455771153162409),(1459,13208386729564038815782),(1460,8560329705974331457736),(1461,1040455772629557383),(1462,1121530463808970968),(1463,129206576603275),(1464,129206576603341),(1465,11585037213481465954351),(1466,1080992019110232231),(1467,75264561576132708304060583),(1468,1121496924475826311),(1469,1558296054712582203),(1470,968374535333232778),(1471,132506923425997),(1472,75264118786712700272099528),(1473,1085496717041328328),(1474,1121530461929537689),(1475,4462635249165255837419295248351370),(1476,73752592536779443454320793),(1477,4722789854223926706202),(1478,12952510521),(1479,123709354016928),(1480,284757342233196325944452268058),(1481,1040450275608510671),(1482,1121528814205984976),(1483,869297544500674720),(1484,1121530462130938039),(1485,1842020077893926918),(1486,9187573055923462799573),(1487,106114483224733),(1488,121509995208909),(1489,119861331779735),(1490,1013430326641533073),(1491,123708816728209),(1492,4464535439940503601184),(1493,29319919406308679481688093),(1494,186368428949510),(1495,7084387477404552478753),(1496,38689094629935189450014779),(1497,9187573055923462873301),(1498,106115489857593),(1499,2170475350252355925755882562535503),(1500,8486466158589753491590),(1501,4746653365566915466453483746058440),(1502,5571493222693795528730),(1504,12953550905),(1505,9187568539678377894089),(1506,1666466560019808338),(1507,1035927981598769286),(1508,2877899250978227568646),(1509,86446239585475346231984150),(1510,106115422855328),(1511,30830486416546749686562822),(1512,792320315233275877970132860945),(1513,132506923630765),(1514,1121523865061171383),(1516,4132561606655254822952),(1517,96717644530288698296041497),(1518,8929206035155875692742),(1519,1085494518957547718),(1520,1085494518957662409),(1521,224855429627914),(1522,1121523315976626377),(1523,132506990485703),(1524,16175169737),(1525,1085495066498539680),(1526,972895730301067417),(1527,12322848430735546228806),(1528,106115489833105),(1529,106115221397649),(1530,7674768884197953249416),(1531,1630361895557636173),(1532,36271648864101102147436584),(1533,127008761258150),(1534,1040450275608019079),(1535,124524082079557739037982752),(1536,63475173277808086433841299),(1537,1085491220020101280),(1538,7626502960197297506168624367894600),(1539,1085491220020125856),(1540,1089990971021205705),(1542,132506655137993),(1543,118761684885527),(1544,1666466566462398514),(1545,1094477526137757862),(1546,13651113095329265180691),(1547,136902151209143),(1548,936852637953032337),(1549,8560329705972183711912),(1550,8929061901822569136274),(1551,1121523315238314134),(1552,1540294300318351379),(1553,1121528814004502732),(1554,136903762043084),(1555,1121523315976560841),(1556,8560329705974532849870),(1557,2596388616234613303351303098023961),(1558,136902150922385),(1559,1121529363693281496),(1560,9187568552323835470040),(1561,1121529364297220297),(1562,9187564045425740357849),(1563,9187568552321285021865),(1564,1121523865061171353),(1565,118209782145162),(1566,130304208887976),(1567,17531343052985563827470346),(1568,38689906390261073732845630),(1569,1121529913448792245),(1571,1612416766616059942),(1572,108208048433055081739894822),(1573,1121529912375042229),(1574,972895730300797011),(1575,1121531010343166133),(1576,65288746528717261354746001),(1577,1121520016703463627),(1578,75264561576132710451806408),(1579,132506655072457),(1580,10551960978765352484889),(1581,779210707002597512),(1582,106115422945453),(1583,1121528813937164460),(1584,1044962122311327951),(1585,1121515068766748853),(1586,33851841631294956146851856),(1587,13893156939),(1588,9187564044322335940742),(1589,569517707961641409315949715604),(1590,8929206035155875651785),(1591,1842034374364004401),(1592,13208413748962376736809),(1593,34456489031063754745643026),(1594,1612398074985767010),(1595,117655865139289),(1596,121510599155912),(1597,127006881923177),(1598,1094493471136735379),(1599,129206509478033),(1600,9187564043225576104141),(1601,130306088231117),(1602,1058460275534569670),(1604,136905372598473),(1605,1121528812595175628),(1606,10551947485560669921312),(1607,16174932169),(1608,132505044304017),(1609,121510196502728),(1610,17531416866987303042629638),(1611,1013430876330262673),(1612,120410684907718),(1613,13208332681419164295238),(1614,1044962121035997319),(1615,127007553347719),(1616,1089990971155439762),(1617,1058472920455176331),(1618,1040450275608486035),(1619,9187577545775973195927),(1620,75264118642582117221253288),(1621,1121523315305160857),(1622,5030631862442428786982154953801784),(1623,12618090910408166268950),(1624,12987016787981905813536),(1625,111225898316026437949849648),(1626,27808651550416138681237526),(1627,232760536037143348928926007322),(1628,8302021240799134089423),(1629,11437229051170372501531),(1630,8892375600151817486536),(1631,106115422945459),(1632,1121520016837714127),(1633,1121523865061171369),(1634,75264561490556619406639264),(1635,134706416525492),(1636,9187568547375093317812),(1637,1121523863249158325),(1638,65288967957211685621801110),(1639,104575551798932480008347677),(1640,116008611299462),(1641,116009685147786),(1642,972895730904776839),(1643,32038674276311596202786826),(1644,1013428126947156118),(1645,1116992773347090489),(1646,14905514207039975825465),(1647,70730204169238078947467402),(1648,1433643),(1649,123709756661965),(1650,968389932254544022),(1651,118211392749703),(1652,113261911916591),(1653,224854087524358),(1654,1747432393037717551),(1655,2068966728099994729561739118305286),(1656,123709890822301),(1657,1013428677374443677),(1658,28723388481),(1659,292762566370123794),(1660,100065222451254),(1661,113261912653878),(1662,981904030141407378),(1663,3911061066183835009030),(1664,8634058125577939419274),(1665,132506923434155),(1666,8634058125027915120778),(1667,106114214789273),(1668,106115020071065),(1669,8929174493463661822102),(1670,34760011924705551143452694),(1671,106115557032093),(1672,1049465169229701254),(1673,544755278406032920444406988938),(1674,1040448076048335047),(1675,11745443879),(1676,968388282987135111),(1677,119311441748175),(1678,972895730300936330),(1679,1835103),(1680,12885696545),(1681,4422075381112023131038135575904278),(1682,118211393175753),(1683,70730646787499311108415622),(1685,69521315270132641979064454),(1686,50179614501320403205255507223513284614),(1687,12282355847),(1688,1040432681274695830),(1689,8523413684433464967302),(1690,968391031765778567),(1691,8892339564757392293904),(1692,1040450275608486038),(1693,1040455773166624934),(1694,1612398074918617126),(1695,69823804979453883109982342),(1697,111829918476942290041921591),(1698,8855446083207043825808),(1699,1878064824006098994),(1700,38689094494803559316799526),(1701,11437499272096421175334),(1702,128107534688406),(1703,616567288431679147526644490420),(1704,55616380669045303061651592),(1705,8486511180284925698087),(1706,1121528813870399654),(1707,8302030247448095752349),(1708,1022436975872401546),(1709,1053963823470960778),(1710,1049465171377447046),(1711,1035947225669755014),(1712,13651113095330943262770),(1713,1540279456911474743),(1714,131951059927119),(1715,102264245706810),(1716,13825605679),(1717,968374537145409671),(1718,106114214731921),(1719,981868288160776225),(1720,927843788289327131),(1721,1080966175620202523),(1722,1008892084880891931),(1723,16107184193),(1724,13825851536),(1725,113262583087151),(1726,164378196393990),(1727,17531121683048928624328710),(1728,123708011454511),(1729,16174817343),(1730,103915929854120),(1731,8892272009660383592600),(1732,1572927),(1733,8080646800015084404883),(1734,8523328107792261324935),(1735,8523413693231168536710),(1736,1094503917571063974),(1737,127008760193063),(1738,995415378779332754),(1739,12416573609),(1740,1080977169931051089),(1741,119857237205085),(1742,126457662799974),(1743,47524931426699291824819364668900057120),(1744,132506722246868),(1745,1035937327380496551),(1746,1035929631335964806),(1747,224308023312483),(1748,12322906976431257542726),(1749,9187568546825404866761),(1750,136902151184556),(1752,8302016736649549185180),(1753,8486321992267675230262),(1754,869297544769216672),(1755,27506272503543844001349638),(1756,842269349062525062),(1757,102816082444422),(1758,1058448728514551943),(1759,121510666248348),(1760,123159933321309),(1761,1013429776415981724),(1762,136902151053472),(1763,123705796304985),(1764,1491007),(1765,7969961829223346929810),(1766,15503581319),(1767,123709286916241),(1768,1117020814652858535),(1769,1062978720112394410),(1770,1080992019110371495),(1771,9187577558973266985127),(1772,111225640025577860217970735),(1773,96718788228417418722279441),(1774,136905372811433),(1775,136905372827879),(1776,1085491220020134100),(1777,11585037196439035723823),(1778,132505379938449),(1779,9039918025895102906524),(1780,4908912642396202648349303235002568),(1781,131957033476281),(1782,13355929156955920621615),(1783,1121523315976298665),(1784,106114483200145),(1785,16644833409),(1786,15033958529),(1787,1121502422369714342),(1788,15033663521),(1789,9150548930945954291766),(1790,1117024664621293736),(1791,945838393240854617),(1792,995415928669397190),(1793,1117015863091470423),(1794,1117015867252736089),(1795,106115154387104),(1797,1080981022584717456),(1798,128648968003659),(1799,69520909257093994834395270),(1800,1103483076057931942),(1801,75263602232830543892242582),(1802,8597218685024632193230),(1803,106115221545133),(1804,130304812941480),(1805,85222285721734),(1806,11745411115),(1807,15772016779),(1808,1085491218744606873),(1809,132506252353583),(1810,8929075413172348158118),(1811,15637799081),(1812,1053962173465305226),(1813,73146875099735434166681735),(1814,1121520015226929305),(1815,1121502422637977753),(1816,918845935957803149),(1817,8302025744398761451680),(1818,1013428127618662560),(1819,1396163716999208998),(1820,1008925627905581208),(1821,1121528814205870265),(1822,9150454358654328348824),(1823,128106460790951),(1824,106115490046133),(1825,56825306493165181198278796),(1826,16242204859),(1827,9187577550725185020087),(1828,927847082864787489),(1829,132506923434159),(1830,9150670556728430788776),(1831,128652524994639),(1832,100617394970796),(1833,1053944579131539591),(1834,13208337187767973437478),(1835,1433639),(1836,968375087236792473),(1837,1094475326778867880),(1838,4908912633630383511871285630451880),(1839,126457662332999),(1841,75264635363083714307678375),(1842,579425459663930110100766802054),(1843,8486466158037581258886),(1844,75264635363083714307678358),(1845,1035933474257379361),(1846,7018293144695921616952871096942618),(1847,106114617548960),(1848,136354877808745),(1849,8855450582408893153424),(1850,16322417233370934451429382),(1851,1121530463808970936),(1852,11437499272096421175318),(1853,114363102445643),(1854,8265069165717538734161),(1855,1121523862846480534),(1856,1058472370632253579),(1857,11693362433944188415969486204972712859517961109529),(1858,13355924648408021327914),(1859,74962293200719307169398865),(1860,1085496164600848551),(1861,1085459878837821574),(1862,869298644482097320),(1863,129204361732262),(1864,1523775),(1865,128103306305670),(1866,106115557187752),(1867,132506990682159),(1868,11544100917),(1869,106114416181408),(1870,15052930516600733884422),(1871,74962256293718160435437736),(1873,134706416476340),(1874,18438258805648117498970122),(1875,136902151209129),(1876,12618090910408166268953),(1877,616568195199875894981376540872),(1878,13872496542763753201720),(1879,1841985993033531402),(1880,15089729419809256800296),(1881,1094477526137757831),(1882,6899911046515666509959),(1883,279803768429039432424491483185),(1884,103367622207080622914215958),(1885,9187491977930661314694),(1886,1103498469489172659),(1887,106115422945461),(1888,6936818046012461760659),(1889,968375087236792467),(1890,114363102224523),(1891,8523238036351483216022),(1892,132506722246863),(1893,8855401009271242760281),(1894,9187582063672540201140),(1895,1121529363692978356),(1896,1121529363625943209),(1897,123708011520153),(1898,11437526291494759424041),(1899,1103514964042612871),(1900,8486430115490425069607),(1901,119857236893723),(1902,75264524642109965081100456),(1903,8486484121854260568154),(1904,8265123242997524987979),(1905,32342160285471893740584982),(1906,11744403495),(1907,117657945169943),(1908,8633913996085943459883),(1910,544755279439118145865691332752),(1911,36573585135079581041541152),(1912,837755298705260571),(1913,579425458483194356601281904807),(1914,963872585039691799),(1915,123154966257689),(1916,93695994235173915207327791),(1917,102264245534767),(1918,7896044216647773003834),(1919,132506722099345),(1920,74962366951659658565591218),(1921,10551960980966120595481),(1922,74054823978158554413744268),(1923,123159127523375),(1924,792320314938127972792055226400),(1925,11806492703664571342873),(1926,93694038682141518159069203),(1927,968358042658816138),(1928,1121523315305357481),(1929,1121498024188764299),(1930,136355885498585),(1931,38689094508318756245340177),(1932,972895731106341011),(1933,1067467472507240593),(1934,15975425339125202829350),(1935,96718530118121073832067097),(1936,1414226494288781362),(1937,828762947891437703),(1938,50180425800181033961131493015947657256),(1939,9150666051479267565734),(1940,1914089222441812010),(1941,6198826668279404265606),(1942,936835044424687752),(1943,120410483581067),(1944,213858971246598),(1945,6936868841791104481315904727646218),(1946,1121530462734844057),(1947,9187564044875984593067),(1948,132506990682257),(1949,1013428674152865937),(1950,123705595469969),(1951,9187573055923462774873),(1952,1085491219952951501),(1953,9187573055923462873297),(1955,106113610784921),(1956,12953297049),(1957,15503581353),(1958,103915594293287),(1959,1121529912375124149),(1961,1013428677642551441),(1962,213858702778378),(1963,1013429227197423769),(1964,12953493683),(1965,106115154411680),(1966,1013430876934668495),(1967,162181455118376),(1968,136905372737737),(1969,1121528813467697312),(1970,123709823328401),(1971,38689869402176441069002778),(1972,132505043869801),(1973,9187564045425673085073),(1974,130306960687304),(1975,132505983983824),(1976,57128128306933440539926662),(1979,2176950012070290743302),(1980,1121520016837288081),(1981,9187491972433707245713),(1982,9187564039926302974112),(1983,9187491980133442781341),(1984,1121520016233332893),(1985,7504788693721075031186426613301288),(1986,1675403390463221812),(1987,27179474962),(1988,91276187042908412123127846),(1989,12765570287405264748555),(1990,1085491220019650705),(1991,1013430876330533009),(1992,1121530462734917785),(1993,1121528812595183789),(1994,1121528812594897041),(1996,616568195199875894978893209767),(1997,75264561576132708304052391),(1999,824242854582894726),(2000,1612380482799722566),(2001,1639371844329496620),(2003,316947410622438425180424880170),(2004,103916131229862),(2005,1121520016166199441),(2007,13356379571894910541866),(2008,1121520017038999712),(2009,9187564039927443488925),(2010,9150404801458388541468),(2011,1359918),(2012,401447),(2013,9187564019033635643561),(2015,9150269686874108518416),(2016,1687696),(2017,14314966166514163875880),(2018,3320769749525998034962),(2019,1121528813870096557),(2020,131951059927087),(2021,1179695),(2022,85771571027996),(2023,1049431081818857606),(2024,1103503417291497651),(2026,136905372598441),(2027,1121528812259319953),(2028,83568722632727),(2029,1558304301049856011),(2030,34155622684767196247613472),(2031,1121515068766724249),(2032,105562780467247),(2033,2596388618048186549767325765558304),(2034,10588949062300115591190),(2035,316946805790553200696800821280),(2036,9150404794861318774800),(2037,134702188167317),(2038,8265136755452319170704),(2039,1080983767806246939),(2040,200662080110598),(2041,113262180384815),(2042,510087516992149416944947429398),(2043,1425487),(2044,5801338663746843256998559864307744),(2045,123154966773839),(2047,1121528813870317752),(2048,981902378725490711),(2049,837748698682466331),(2050,316941969976580760890507526170),(2052,837769592356388891),(2053,7674750846159474008204),(2054,66498483964537087903039633),(2055,66196547657538609962229900),(2056,55617266144289887205113992),(2058,86441664482177448709169177),(2059,75263602219316446341030067),(2060,702640713217089569),(2061,1121529912375025817),(2062,108202698242195238399959087),(2063,8154420235271450837128),(2065,9150512902143969075257),(2066,75263491412736369298186390),(2069,111829881506892948957519927),(2070,132506856521917),(2071,4462605538907061055616509398958228),(2072,9187573055923462537397),(2073,284752506234715910802440798214),(2075,837755299107913761),(2076,108203104088588605979025455),(2077,126457662455855),(2078,11437733490063571353655),(2079,86446239810705904330080278),(2080,106115489800337),(2081,16107184225),(2082,113262181335098),(2083,8855491099955487432747),(2084,968389381894357081),(2085,106115221364881),(2086,869293695404581009),(2087,1179727),(2088,837755302261776400),(2089,72542412068313880431288347),(2090,105563317608481),(2091,85772108308513),(2094,1117012566838542363),(2095,9150422813660022513722),(2096,136349643186265),(2097,106115422937248),(2099,5801279234161369998748403662045216),(2100,74961702814824861019668632),(2101,7140022261010161706786314215211040),(2102,117657945514073),(2103,8892393606850322595992),(2104,1121502421430018193),(2105,83572548182049),(2106,8929075414271926919334),(2107,21270102386405180730519206564052058144),(2109,9150548933144977547322),(2110,8117553800061904306330),(2112,936843839980789896),(2113,981868291314892833),(2114,14630215707),(2115,14631256091),(2116,72845418453126567072899224),(2117,136902151168160),(2118,1058459725509836934),(2119,10469253145),(2120,114362498023471),(2121,5801363422547628964604058517880864),(2123,10551960980964375732246),(2124,8117553796212875042955),(2125,9187568547373482696854),(2126,1013424279059169433),(2127,1013430323420274833),(2128,6937153602757642903437406078885910),(2129,15503646766),(2130,842273747645841542),(2133,1117025214444388398),(2134,123159664599129),(2136,10470228001),(2137,123708011454480),(2138,1008892084880678937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27ac47983a11299 0x2a6434f854f1176 0x1a7e03085e30146 0x173c27c832f1265) (w 0x18434f8009029a 0x37fc6cf8924865f 0x2adc49945cf8a9e 0x24946cf811e8d3f)) (q (w 0x1cf434f854f0b9e 0xcbc1d388c3135a 0xcbe4c886890146 0x17ac3ff8cf51205) (w 0x28c0a685cf9b36 0x5242e7469f80c2 0x184051869f0016 0x31dc1f2853e8293))) (q (q (w 0x2a0a4c1490a8e 0x52405783e5955a 0x526388832f00c2 0x2a197c3091d85) (w 0x18fa0a8c15102a6 0x23bc4818a2d12ea 0x1a7e13688c28b9f 0x4c4026814f0b9e)) (q (w 0x240c5168b3e8d9f 0x52c2e788c311de 0x54409886cf0016 0x52603080a30292) (w 0x133449941518e1a 0x13413681511d22 0x134c7c544cd80c2 0x16ac4a4895b1e66)))) (q (q (q (w 0x1f8c3f784531266 0x4c44d68af9130e 0x1840a889251d22 0x240c1978ad68d9f) (w 0x2c36780ad1d22 0x1840518151099a 0x2bc00541519266 0x13340a88e1b1bfe)) (q (w 0x5260a4870b00c2 0x5220a8c41707fd 0x1a9c2f4432f8e12 0x24941d388c31266) (w 0xf4c1ea8e86882f 0x1b2418486df0ffa 0x29c05786c70602 0x153c20b83e5015a))) (q (q (w 0x1844c880a3124a 0x105e197860f0292 0x2240b7811d0605 0xdcc14781a11c1e) (w 0x2d040408899177a 0x16a42d58e8306c2 0x11c477894912ea 0x173c481873f090e)) (q (w 0x261c802800b15f2 0x230c1d381310e32 0x28c030832f1266 0xe9c35b88ee8103) (w 0xcbc46189330146 0x206040855d0ab2 0x52404080090e85 0x182040c4170c1e))))) (q (q (q (q (w 0x3b0a040c08107ca 0x2bc63e80899e02 0x18420b8081015a 0x524383860f0292) (w 0x217a030c1490e0a 0x3482040c19f033a 0x2dba030c0610146 0x181474240ad8966)) (q (w 0x26ca0a4c8f1023b 0x654434432f8966 0x26b20cad019113e 0x135c81943a78752) (w 0x105e030895c87cb 0x1512266c4b31e5d 0x17a61ec85cf99ca 0x1ade38b87130f39))) (q (q (w 0x121424184a3088d 0x1b7e21c8ab48d9f 0x1b8e2ed85e1120d 0x1b9e2de81ab0bf9) (w 0x2b1a374cab11a3d 0x150c68f86e90946 0x1ba64f880fb07ea 0x221a2f0c5e11229)) (q (w 0x1ba42f04713830e 0x1c5e309862a8dd3 0x28a235bca2d0d6d 0x176c49947438dd2) (w 0x1d1607d8ce68bb7 0x1b8e37486e30e86 0x1c69a84f71565 0x18a46f583028dd3)))) (q (q (q (w 0x120a181cd3b0d8a 0x1b4c5ab46c58a72 0x1b8e371800a8e87 0x347a3b0c56918d9) (w 0x347c2b181591972 0x1bc34f478993e2 0x1bc461479d90fa 0x1b8c026879c8ffb)) (q (w 0x138429d84790b4e 0x17e425889f10eda 0x17e40ac87891a3e 0xf5a371c7891a3e) (w 0x167429d879d87d6 0x1b8c68f85bb0b72 0x176c2f089f10f12 0x1b8e64984808b3b))) (q (q (w 0x120245cc419098d 0x72245dc3d718a6 0x3e469548dfa102 0x2486652800a91d7) (w 0x184a4a6c3211355 0x2d9458d49959946 0x26f6529880e9367 0x22d23c4c7890bc1)) (q (w 0x256c2ce86b70536 0x694481886311de 0x349c6e588c30362 0x11e42d38131014e) (w 0x2d1c5c9853f0a76 0x1c3c2ce815909c2 0x17e42588a950e16 0x1e242fd817b0bc2)))))) (q (q (q (q (q (w 0x20d2053c9f11a3e 0x29c2ed44798c0a 0xf5a053c5db0e0e 0x16ec558459d9586) (w 0x167235bcd1f014e 0x178435b85b90b76 0x38022cecd1f014e 0x16ec1eb84110be2)) (q (w 0x167468f80a70b72 0x2b32053c5db13e2 0x155c443459d9d56 0x176e51688ee8b73) (w 0xaa2cdc59b0bf1 0xae086810f016a 0x3b7205ac6431851 0x138c5c045e19bba))) (q (q (w 0x1b1a35bc56b173a 0x2d5a3c4c5110a3a 0x15ac288851d1726 0x27262238484906b) (w 0x29824e8c4110a75 0x27c61e683cb069a 0x282e10e821714c9 0x49c09682d701a1)) (q (w 0x1d0605387409453 0x237447387cd0bb1 0x2a6c4634a3991c2 0x2a6638d895694a7) (w 0x254448a85d91265 0x213e42785d89537 0x2262559c07110c1 0x1f0443e80db035e)))) (q (q (q (w 0x2454499842b00e2 0x1c142d488d912a2 0x2ade38488ef02f6 0x2c3618aaf060d) (w 0x2b0e63e8b7d0a7e 0x230c36189ff07f9 0x34c3a9853f0a86 0x2454499842b0f82)) (q (w 0x16a4561800512a2 0x2adc0bd8dbf0e0a 0x21821fec70911de 0x2a6a361c18b0302) (w 0x24544998edb0f9a 0x121c38285a912a2 0x144429d83d90bfe 0x28e23e6c3fd1b62))) (q (q (w 0x28e6470889d0272 0x28e255bc4c11f81 0x144429d83d90f9a 0xff42ff8db1090e) (w 0xff638487050b52 0x29c59c807110dd 0x413a3e6c0a71a46 0x373c8274a398352)) (q (w 0x170c48a8a390bfe 0x29c1d343fd87fa 0x3bdc44643a78ffe 0x392448445c3a0e6) (w 0x2b0e0c788fa9473 0x63c47a4ac7926e 0x2c6e10881c895af 0x69c56c8b3594b2))))) (q (q (q (q (w 0x2cfe3828df117e6 0x1444243885d0b8d 0x34c3fd853f0bda 0x63c5bd87c10f1e) (w 0x245449989030856 0x2cfc6fa893f12a2 0x172438285a91f82 0x2ec23c7c0a707fa)) (q (w 0x245449990430856 0xea43c7893f12a2 0x29c1fe87050b52 0x3dba1fec70911de) (w 0xff449f878f8be2 0x28b419087e68f83 0x257444c8cf11436 0x16a421589571206))) (q (q (w 0x15a44a889330752 0xff4382856b0ada 0x1f0648a87c1127e 0x22123f3c1811149) (w 0x21fa50dc89f02fa 0x33c48584b47830e 0x15a649f856d0ad2 0xff23e0c3fd0f82)) (q (w 0x2cfc7fd478f8f1e 0x1f043c785c91212 0x36c05188d88f1f 0x257444c8ee31532) (w 0x24544a880a71266 0x24fc2d4856b0ada 0x1f041fe87050f1e 0x22622b4c3fd0ad2)))) (q (q (q (w 0x11847b7478f8ae6 0xff428b85e30b8e 0x12444f347c18ad2 0x254449989570856) (w 0x2b943e0891513cf 0xff42a387050b52 0x2be2572c0a70ad2 0x151c2d480a72086)) (q (w 0xcc0484b3f8752 0x221c6f88d090392 0x5ec0c6818910d6 0x11a423085c9167e) (w 0x279c28b85e30b8e 0x15a457287c12086 0xff42a387050b52 0x24638488ef014e))) (q (q (w 0x21c21fec07110d1 0x206040888d0332 0x249a0ccc3fd11e1 0x118442e446995ae) (w 0x242442789368ad3 0x193c5aa45c7814e 0x1f0625e85fe8b93 0x3e02427c3371cb1)) (q (w 0x6cc82749e78356 0x2b9654c895c95af 0x2612573cd6d15cd 0x37c45734985814e) (w 0x2cfe0c08b4695cf 0x2cf2166c2cd0791 0x62c4354b3d897a 0x6044534b4791e2))))))) (q (q (q (q (q (q (w 0x5e253dca7b11ee 0x1cba4fac0a713ea 0x9f41dd4b558636 0x2040cd88f68777) (w 0x66e0d987c08103 0xf023e0c9b111f9 0x29c42849b199b6 0x257438f890290a3)) (q (w 0x286e59f8a1a96cb 0x2dbe45981811205 0x25425bec3a11e11 0x2c5e48a88b3162e) (w 0x2ec643981d510c9 0x238a5decf191b95 0x17fa5dfc8db031e 0x7bc3154bd78ada))) (q (q (w 0x35dc48143f987f2 0x144428b8b509817 0x250c0ea88d4988b 0x31de821893e98db) (w 0x220a643c51d1599 0x29c42b4ca38312 0x2ea60538ba890af 0x2bea652c18f1279)) (q (w 0x2e8c1804afb814e 0x2d446228de89747 0x345c1784c458122 0x3e40054cb98f2a) (w 0x5e2672c3071ad6 0x29c2954179814e 0x17ae05385ea8a57 0x16522cbc0a70b2d)))) (q (q (q (w 0x29c2c94595814e 0x17b605385ec8b27 0x14c2297c0a70a5d 0x29c2964531814e) (w 0x166605385988a5b 0x11da4e0c0a71381 0x29c57c4477814e 0x2c760538b1c95f3)) (q (w 0x2d0a4d7c0a7135d 0x29c4c14b43814e 0x1c6605387189307 0x26b242ac0a710a9) (w 0x29c42c49ad814e 0x2d060538b4090b3 0x2fba595c0a71655 0x29c00d4bef814e))) (q (q (w 0x261e05389868037 0x2632667c0a7199d 0x29c620498d814e 0x31660538c589883) (w 0x32da5c5c0a71715 0x29c7814cb7814e 0x347e0538eee9a13 0x3e9a548c0a71521)) (q (w 0x29c6a44d23814e 0x34a60538fe29a4f 0x18fa695c0a72009 0x29c4b6463f814e) (w 0x2eae0538baa92db 0x27e22c6c0a70b19 0x29c7ee49f9814e 0x35260538f669a83))))) (q (q (q (q (w 0x33a6bbc0a720ed 0x29c65640cf814e 0x8ce0538232995b 0x2f2a6cfc0a72141) (w 0x29c8494bcb814e 0x1eae05387aa9b5f 0x425a6e5c0a71ff1 0x29c80a4dff814e)) (q (w 0x3826053906a9c03 0x3fd24c7c0a7131d 0x29c0514e0f814e 0x18605380608147) (w 0x39b270dc0a71e2d 0x29c4c84e49814e 0x39660538fe69323 0x267a347c0a70d1d))) (q (q (w 0x29c59c499f814e 0x172e05385ca9673 0x3b32053c0a7082d 0x9c220bce770c86) (w 0x11745dd4e6185f6 0x2eee25786a10902 0x1fc4736c9a302f1 0x314c54e859701a6)) (q (w 0x3112741c715084a 0x395c4614e879582 0x330e3278cc29d43 0x330a755c33b18c5) (w 0x71432783411992 0x3b363f1852e9993 0x397c4a488050a55 0x12bc36f8480900b)))) (q (q (q (w 0x1c54594852c9dbb 0x17dc12b86a09653 0x3b8e19883cd182e 0x396c5d1cba30d8d) (w 0xcc437d864f1dc6 0x2eec7e04e5b8e0e 0x2ad457b87050e0e 0x1a8a771c56b0af6)) (q (w 0x3f2c4614eeb8bee 0xcec5f581c89ddf 0x190c73b85ef1dd6 0x120a5f5c7051dc6) (w 0xaac5d14ee396a6 0x230c779826e9dd7 0x236406f83110e76 0x7243078e5f1dd6))) (q (q (w 0x18b432186f71426 0x1a243518ddd1f26 0x1c1c2b589251206 0x15fc44c870515ba) (w 0x2c325f5c70917d6 0x1c145f58bbb15ba 0x2eee2bd856b0e0e 0x37845dd86f11b41)) (q (w 0x236419b88989777 0x23625f5c0eb01ba 0x15d42fc4da1965a 0x397c2984eeb9776) (w 0x1f7c14786c70996 0x2f2c76d875b1b42 0x2454779cd670c1e 0x1c143838709124a)))))) (q (q (q (q (q (w 0x17ec0bd81ab1196 0xc245d98f911732 0xf4c54a86b70dfa 0x15d43698eeb0982) (w 0x2d745594ef79776 0x132c29887e51346 0x5ec0da81190a46 0x1d403c8b0e8233)) (q (w 0x1e5451e817912d6 0x132c29887e51346 0xd1c15e82d70a46 0x1c5446c8119034a) (w 0x4660bd83df0612 0x2bf2559ca3d1acd 0x11dc26a8555002a 0x1f3c298852f0c3a))) (q (q (w 0x1d6c3ae87df101a 0xcdc38488991566 0x2bac27d8beb0232 0x1b4c37c862d0dfa) (w 0x15d42fd817b07be 0x2ecc4a484c1090e 0x3bac77b8925122a 0x15d41e98a950d6e)) (q (w 0x24ca08cc95b1776 0x4664ad81190e0e 0x3a822aac18510d1 0xf7c4c5861d1c46) (w 0x1a6c3698f6c8ebb 0x146ad4ab38df2 0x18725dccbb90902 0x25d44c588c31a2e)))) (q (q (q (w 0x2a6c65b87ed042a 0x23bc76d842b06f2 0x240c1ef89511166 0x18b44a48bb9122a) (w 0x1c143848ab3161a 0x4642d4895b19e2 0x3dbc64489251266 0x32246784ab38232)) (q (w 0x2b54649853a9777 0x16a409c8e8295ab 0x17fc5dd88b302f6 0x24cc4ad80910ad6) (w 0x24424081191566 0x2ace08c8ab312b6 0x1c1458b875d0fd9 0x249437c89490c5a))) (q (q (w 0x1adc48a86d31766 0x12bc2f88add19e2 0x256c4998ab30976 0x14c235bc1190b52) (w 0x2c1c352475d93ee 0x3d8456046a58386 0x35e235bc1190d6e 0x275400381f704d6)) (q (w 0x305c1e387891772 0x15a461e82570b9a 0x183c38481c70d42 0x35c2135c705161a) (w 0x2c7c4658da11de6 0x183c18486c7051e 0x2db437e8511124a 0x379c6d88f911732))))) (q (q (q (q (w 0x1c2438281190d6e 0x6ac2e6478992b6 0x1bf43698569079a 0x1fb64ad81190d6e) (w 0x14443078bbd0d8d 0x9ac2e68b0d0da6 0x330c0d585f50366 0xcc41a187051ec2)) (q (w 0x256c35b85690fda 0x13043c4426b8232 0x277c2ff8b9f0122 0x256c08c86b704d6) (w 0x1adc7a78cc30392 0x9ae4ad870712b6 0x1adc35186f70799 0x46413585f10be6))) (q (q (w 0x32a472e8b5a8233 0x1e2656085f884d7 0x3d8476e8ac11529 0x245c80e88cc8fdb) (w 0x28f477849d59252 0x37444c49f782f2 0x2ece75f81c89567 0x8ac6d68369078d)) (q (w 0x10e44f74bb984da 0x3ffc16c8ea29777 0x1540b44bbd96da 0x156c2af87c29913) (w 0x32de16c83468ab7 0x20d6254883502b1 0x1bf268bcb7d2145 0x1c5a6adc32b1c22)))) (q (q (q (w 0x1c5e0f883f70e1a 0x3b0a6d0cf6f0bfd 0x3e451d42a98552 0x17b422b86949477) (w 0x379e24b87fb105a 0x17b266ac0fb19a9 0x194a72ec4890b5a 0x35439a4d4d9a9a)) (q (w 0xcac7088e769d07 0x1400480fe9c23 0x13fc04f87b89d43 0x3bae0ff82649d87) (w 0x142e28580950f71 0x377a778c4eb1641 0x81c5fc4ef38cfa 0x3bae7758f249def))) (q (q (w 0x5e23c2c7850545 0x25606a810d012a 0x1c0420a8b750609 0x3c062b983370a86) (w 0xb82781c3390391 0xcfc7814f099e2a 0x3c562be819a9e07 0x38da78bc7410f61)) (q (w 0xe846a04f198f2a 0x3c9621080389a83 0x2d02797cdcf0119 0x32bc47a4f33843e) (w 0x3d460c288849e8b 0x39827b3cd050909 0x1844804e61846a 0x3dbe0138f669edb)))))))) (q (q (q (q (q (q (q (w 0x2cb27b9c4d315f5 0x17427bac29b026e 0x134c2cc4f8b8fc6 0x26f64de8d429f2f) (w 0x16627cec605129d 0x18145db47e98fd2 0x3747f28af2976f 0x151c2bf8899030e)) (q (w 0x30d43098c289f4b 0x266c4c58c749f4f 0x284c65786050fc2 0x254435189330c5a) (w 0x3f04240843b0dbe 0x1adc3448ba701ba 0x15ac49285750a8e 0x2ad425a857f1132))) (q (q (w 0x15d66fa8c0b16ca 0x1b7c49981391f49 0x249435b87150902 0x302c55a84b50ad6) (w 0x37d45b285751166 0x1c344a847e19206 0x201476d860511de 0x252472f862d1422)) (q (w 0x24cc5ca869b09a6 0x1adc2d48aa308ce 0x15ac492857b0a8e 0x302c5b28ab5096a) (w 0x119e3f085751bea 0x2d9455a84b50d41 0x1a7a551cdf51816 0xd846f68c75842a)))) (q (q (q (w 0x169c39f881d0262 0x186426588131016 0xde4302862d100a 0x1774499870f11de) (w 0x1adc55a867b12a2 0x397c551866f1816 0x37d45b2856b124a 0x24542a384671292)) (q (w 0x15d445989030fc2 0x302c5b28ab51396 0x190c7d344679bea 0x302c35b86a708ce) (w 0x1f846fa8b650ad6 0xfc7f8867888cf 0xf8432e8663048e 0x204440587e3103a))) (q (q (w 0x18b4402861909ae 0x1adc4a886050d36 0x245422585470d12 0x2e5472f8949084a) (w 0x2ad425a846708ba 0x2d942b589251816 0x2e421f0c7e11bea 0xf8438589330272)) (q (w 0x109422e8b951292 0x22cc3f0891508ce 0x24942a386b70aea 0x2d9455a84b50ad6) (w 0x2a521f0cdf51816 0x1adc35383e1185e 0x119e6fa8b651816 0x22641ec80dd1a19))))) (q (q (q (q (w 0x277c35b81af0906 0x2b0449985a9095e 0x2a545b284670c9a 0x15d61f08c0b1bea) (w 0x277c0da8beb18d5 0x116c1eb851f19e6 0x2b0449983d91a1a 0x193424084250b52)) (q (w 0x30c4257892508ce 0x37d435b86a7152a 0x120c6058b6507c2 0x12bc24084250aea) (w 0x119e6058df5124a 0x17e22bacedb11dd 0x37d460583e10ad2 0x23645a488988bbb))) (q (q (w 0x57c40785310212 0x1fac3aa873f0fbe 0x3b6c6678a110fe2 0xf844818a2d1166) (w 0x302c35b893309a6 0x23ba084cdf516ca 0x1474084815f8e1a 0x17fc0bd85dd07ae)) (q (w 0x30c44a483df0b52 0x36fc23389150d4e 0x1adc49283e10bf2 0x4266fa8b651816) (w 0x17e40848c331581 0xf846fa86b70d4e 0x33c2084cb651816 0x1a9c2fc81091866)))) (q (q (q (w 0x302c1f08df50d6e 0x2edc4a8410996ca 0x1934560893309a6 0x245449286a30c5a) (w 0x30c44a485a908ce 0x37d435b86a70bf2 0x4245b28c0b07c2 0x17764e981c88213)) (q (w 0x302c2338ab70211 0x12bc55b41099bea 0x11aa233cdf51816 0x11ae240808b0096) (w 0x30c47438a5d0015 0x1adc3538c330bf2 0x2d941f08df51816 0xcac46f84670212))) (q (q (w 0x2c2c617864f1476 0x6d46188e8715aa 0x17fc288853f0226 0x33cc2fc851d0dfa) (w 0x1a9c0848c3308ce 0x302c5b283e10d6e 0x1a4045469b9bea 0x1a6c1a381c71e26)) (q (w 0x1bf40898b0b036a 0xf54288851d0a7e 0x30bc3278cf30bfe 0x30cc6188e8715aa) (w 0x2d9435b86a70212 0x37d423385f91816 0x30c474388bb07c2 0x42461984670bf2)))))) (q (q (q (q (q (w 0x2d9435b86a707c2 0x399a034cdf51816 0xf8611f8109800a 0x722084c1090479) (w 0x12ac5c1423d867a 0x12ae14d88e888cf 0x1a6e09c87e916b9 0x3d9a35bcec500a5)) (q (w 0x336c529475587b2 0x201614d8b288fc3 0x1be2405cdcf07f9 0x37a427848119c2a) (w 0x237e3218b689177 0x2ffa4e5c70f0475 0x134c2ca4a118e82 0x27a64f48360945b))) (q (q (w 0x229a529c4d30a61 0x1a447b88e3109a 0x26145198b2a9547 0x2f2c4fb88e09467) (w 0x2ade78b83bc93ef 0x31a401380051391 0x1a5c3a0882c95ab 0x2da420886249617)) (q (w 0x2d961898e369653 0x14b25b4d02311e1 0x26fa5c1c55701ba 0x20be42c8a11105e) (w 0x14c24dfc18715e5 0x6044504b918fc6 0x2ede13e8a10972b 0x1afa5e5cd4710a9)))) (q (q (q (w 0x11d429846bf8356 0x4e462c44758b32 0x2ffe1c58bf097d7 0x2162605c4b30d41) (w 0x33c42bb4acf959e 0x3cc4f04c599c42 0x26ac48f40318062 0x31ae16a8cca93c3)) (q (w 0x1c02621c33b1885 0xf1a65bc6f9196e 0x208442c4ccb8676 0x120c21c8d149a1b) (w 0x17b26a3c9a10902 0x15f459e4dbf893a 0x2ede3918bb6967b 0x2112398c2c10e61))) (q (q (w 0x81431e4de98922 0x31660d28c588c7b 0x26b2172c2e50c81 0xc5c4c14df58fa2) (w 0x3c4e40688569ccf 0x186a567c42b159d 0x6c44654f139e26 0x3e9619c83c69e2f)) (q (w 0x350a7d3c42b0b31 0x3ac6b18e790dca 0x20dc3ef87f10f2a 0x33e2372c4d30fd6) (w 0x2b042fd47eb8366 0x13f402087b88fe3 0x34ac6678b7b0136 0x2cac4d680130fde))))) (q (q (q (q (w 0x261457c8407026e 0x4c10d8a66880f 0x1e7c5958361007e 0x1f0a67cc3a910aa) (w 0x21026a1c5490a9a 0x210c58a48419bea 0x4ec1bc863e962b 0xde403488509f5b)) (q (w 0x26b27dec3b10326 0x3f4e1ef8ecd9d9a 0x3c12482c914cd 0xf0404a810d0406) (w 0xa145aa4095821e 0x80e1df83bd0502 0x1204241841318f1 0x104e1e680688593))) (q (q (w 0x2d565ac856b1d0d 0x3f761d181811099 0x28a7f1c1811159 0x2541de4fe595ca) (w 0x1a46c48854812b 0x1f9e3f388f49fcf 0x198a7f8c2c914a9 0x60447d4d0d9a1a)) (q (w 0x40042974ff59156 0xc4c46d4ff98ba2 0xb242fe4ffb91da 0x15f463c8c969ffb) (w 0x22945bd889c98f3 0x31e663c8a5496f7 0x401648081811161 0x23a263ccc790059)))) (q (q (q (w 0x23da803c92d028a 0x2d3c38c5013a0aa 0x40560208726969f 0x99280cc29b1681) (w 0xc5c43d502184fa 0x107c329502390be 0x409e6a786fb038a 0x702814c67b08cd)) (q (w 0xdd4397503386ea 0x40d60bb8f5506be 0x2cac4d78f311f85 0x1c6439f8a65206a) (w 0x1e47e1c3b100d2 0xf041bb830f00ea 0x1a43a087b1077e 0xd4c1de50358762))) (q (q (w 0x1a40fe820105da 0x3ff44ef50438762 0x2fd622c8bf49ffb 0x41661d480db1671) (w 0x3e7a261cb050985 0x2ab40b44f9f81e6 0x1604005856900ba 0x2e8a02ecaf5022a)) (q (w 0x3b14249505b8e0e 0x121c6818161047e 0x151c12783a7108a 0xb7437e8e6306a2) (w 0x93c0f081c905aa 0x5861a8839700d2 0x117423e8fd31229 0x24946ae84b50d42))))))) (q (q (q (q (q (q (w 0x151c4a4856b156a 0x5821d3c3a900d2 0x3a4c1d3893f033a 0xd441cb805d1132) (w 0x1bf47318c6b05b6 0xb3c18080d305ba 0x93c0f081c905aa 0x1814789405d9206)) (q (w 0x8dc1d1895b12a2 0x240c02e88ef0e12 0x18b40e5894900d2 0x93c0f081c918d6) (w 0x3e43fc892480bb 0x268c6ff41618016 0x256c302861b1026 0x8e44a8860f20b6))) (q (q (w 0x22cc08a889902c2 0x3a541c88ad911de 0x1bf431680d300ba 0xb3c16e8c6b0602) (w 0x72c0f081c905aa 0x93c10a894906e6 0x3cd407f405d84de 0x107c80b41618ad6)) (q (w 0xac4767865307a6 0xdac138419d854e 0xb6e61b8ca88473 0x24121cbc0cf1509) (w 0x2444486890b168a 0x62444743a7920e 0x61c809441f926a 0x12d682a8493911a)))) (q (q (q (w 0x24d2409c17b079a 0x3d9c1d347998f32 0x18ac03d8857106e 0x3624034870d0c26) (w 0x244617b8cbe920b 0x33c45d381a91f61 0x294e1ef8a52950b 0x230a22fc45f1c61)) (q (w 0xa3c3878239120a 0x244401280fb05f6 0x23ca482c2b1214a 0x8d41344ca99e8a) (w 0x30942c080fe997f 0x4bc2608e8a9a07 0x5ec50d8a7b0c02 0x24bc6b0892a9bff))) (q (q (w 0x22bc6b088aa925f 0x24a2457c92f0272 0x29bc45788a90272 0x36240348fe71656) (w 0x3f447f58dff115f 0x34c14786fd0d92 0x3b3c327870d000a 0xac4153841705b6)) (q (w 0xbec48282f7197e 0x19fc12d42db8e1e 0xabc16d8d0300be 0x193c0e48231000a) (w 0xac471289051d9e 0x17e15382fb05ee 0xf547ca8a271ad1 0xb6e00286fd1a06))))) (q (q (q (q (w 0x24be7e88f051d79 0x389402f805b05b6 0x72411888c306da 0xabc1588ecf0c9e) (w 0x241417b8cbf054e 0xe84481405b85f6 0x120c2fb8a4c80bf 0x1a402f89ac85b7)) (q (w 0x32fe7658938944f 0x24126b0cd9f120d 0x16bc4c24d9f9cc2 0x38c628984f69bff) (w 0x17ea730cd9f1185 0x8c412d4e8b9fa2 0x96e3a98e608463 0x240a663ccc702c1))) (q (q (w 0x1bf2730c95704fa 0x1bf275ecca11c62 0x39f449c416182c2 0x1a5c4a94d999b32) (w 0x187430c82610c0a 0x20b440689511292 0x39f61ec874110ae 0xabc0b08ebb1d15)) (q (w 0x3a2e482800505ee 0x24bc0b381110df9 0x29ec4dd814d00aa 0x24141e48e8b1026) (w 0x4461b3817b05ee 0x24fa0a6c9951a75 0x59e63b88c3019e 0x1672409c53707fd)))) (q (q (q (w 0x2b6a497caef1a06 0x146638d03094e 0x2bbe2fc8ada932b 0x14ec57784871cf9) (w 0x3b3c31680f7132a 0x265675e8d8900d2 0x148409781a1115d 0x45c37e8c550d92)) (q (w 0x34c497899501fe 0x84c3878fcb000a 0xabc147819d0ca2 0xbdc7678111120a) (w 0xac448888c3054e 0x16c6cf825b0e1a 0x21e4269886e8223 0x1f8c436853100de))) (q (q (w 0x1cd46a14117944e 0x10f43408230833b 0xf6408b805700a6 0x7241b5836d1c4a) (w 0x192c0a6870f0c56 0x34c38686130222 0x96c02d890505f6 0xa9c17b82b11d9e)) (q (w 0x14e4888d9f1186 0x3b3a02bc0dd1119 0x3e6a02dc3350c9e 0xcd402d83051d8e) (w 0x14c15382b10392 0x4461d48b3880b7 0x33c4718a91126d 0xc041478b8a822f)))))) (q (q (q (q (q (w 0x398434b423181a6 0x15e41a3425b80d2 0x3e543698b9d1cee 0x2c32157c1c3038e) (w 0x102477b42b19e86 0xd1e1ea89c885ef 0x312a1b6c32b2061 0xcac15586d51746)) (q (w 0x1a063788ba28ca3 0x21e619b857f0e01 0x1612457c1b30799 0x2c3428c8a4b15ba) (w 0xc1228cce771ffe 0x2ad438049059552 0x362417c8ebe9223 0x26560f688c2925f))) (q (q (w 0x24bc38480a316ee 0x36246c183af0e2a 0x37dc051492f85f2 0x28a4e4cd890e2a) (w 0x2aa66c4871500a6 0x24be554892f1391 0x22da4e4ccc114e5 0x398a554c92f04de)) (q (w 0x1c540518331189e 0x2bbe6c48d83116e 0x2bbc59cce170391 0x28c1988aa903c2) (w 0x1c546c4892f116e 0x3e64180492f9b92 0xcc47348d31060a 0x24bc6c187090146)))) (q (q (q (w 0x230c38a8d891b92 0x1ae46a74aa9875e 0x39a4698830105a6 0x2aa445b80a30662) (w 0x36246c1892f1b92 0x20c472848b78e2a 0x1c14383860f0ca2 0x28c19883c7141a)) (q (w 0x398c16e8d4e925f 0x28341e3892f20ea 0x1212497c0a30662 0x188c16d499d933a) (w 0x28c1988b990df6 0x1cf434b8dae85b7 0x2aa63a089ad105a 0xf34577c1b31ddd))) (q (q (w 0x312e0518ba38662 0x238c45381371655 0x5ec0678c4b198f 0x34c0e483c70726) (w 0x7a40518331079a 0xdf41cd4c4b9186 0xf1c6258b5b0386 0x33c0518331079a)) (q (w 0xf321bec2fb1186 0x28c1988c4f05b6 0x6cc0d38cc685b7 0x33c56c8c4b82f6) (w 0x12c47f88f8e989f 0xb6a681c1b3198f 0xdf40e281f5189e 0xb6e01180d31186))))) (q (q (q (q (w 0x34c0678c4b2115 0x27240b0437d8146 0xcc41cb8a411732 0xdf40518df70152) (w 0x9920b0c8c305b6 0xd743d1877b04fe 0xdcc4ba88ef12ae 0x384a13fc28f0396)) (q (w 0x305a16dc0a30ad6 0xc0418288c304fe 0x9fe0b080a30662 0x188c24184871551) (w 0xdcc5c5437d8c5a 0x3bec1be9053078e 0x230c1e6817b0356 0x426c16d8a21051e))) (q (q (w 0x9fc18087051f36 0x28c1988161060a 0x12c45c78a2285b7 0x192431182db0366) (w 0x9fc3828f9b2136 0xcc40b08301060a 0x230c067893f0146 0x24bc4618d6902c3)) (q (w 0x58448488af116e 0xcc449788c3019e 0x22ba067c8b70146 0x2b940678c770662) (w 0xe6c60b4161819e 0x31dc0e281c30356 0x33c5728dc5019e 0xb6e57280ce84ff)))) (q (q (q (w 0x111a1bec99d07ad 0xcc459c439787a2 0x310c6ea8df68f47 0x2ad2155c2ab1e9e) (w 0x18b44a88bd50876 0x203430f861d0c0a 0x12041ec8b1d0eb6 0xc040ac80d30906)) (q (w 0x72c6eb8f9b0dae 0x1afc45989490662 0x409a497c2ab12b6 0x24bc6fb8d5b05a6) (w 0x1afc45981910556 0x226447783310f46 0x1ff45068c771442 0x9fc16d891510fa))) (q (q (w 0x305a067c0cf02c2 0x45484441619f52 0x5840e48413078e 0xc140548a411732) (w 0x9fe06783311bee 0x12bc7fe8d811be5 0x9fe067827f1be6 0x305c72d8373022d)) (q (w 0xa3c15d87050d82 0x28c0548a411732 0xcc46fb830502c2 0x45e067827f0146) (w 0xb3c16e8e7716b5 0x2b520b0c331182e 0x1a843828707094a 0x1ad47e3825704d6))))))))) (q (q (q (q (q (q (q (q (w 0x5841988c170392 0x9ae2578ffc82c3 0x12bc24187af0d45 0x45c0b080a31be6) (w 0x120a08bc0cf1186 0x3efc43641619b46 0x37cc051427f80de 0x33243828ddc8557)) (q (w 0x230470381ab0556 0x45e48a80cf022e 0x28ba118c2311655 0xcc42578ec91ba2) (w 0x37cc193832d0392 0x120a051c3310146 0x2e6408a88131b0e 0xe440f583010c9a))) (q (q (w 0x3ea47ac8c6b05ba 0x28c50683cd078e 0x28c1e38d850556 0x71472841159486) (w 0x292c20a843e85b7 0x19ec723865507a6 0xc9e25786a11d92 0x1fb45cc86810e21)) (q (w 0xb74193860f1c9a 0x95c16d81c91eb2 0x12bc76481ab0d42 0xf1c1e68a0d022a) (w 0x33c08b89150146 0x7241c38e40819f 0x16c17f81e1022b 0xcc40b3805b98ba)))) (q (q (q (w 0x16a08bc0cf0556 0x16e0678fe50662 0x2e8a0b3c62316e9 0x16e08b8fe500b6) (w 0x33a08bc0530609 0x30dc08a42db8e12 0x16c067839905b6 0x31745d941158556)) (q (w 0x2a2c7448e2485b7 0x317438682db038a 0x245216dc05b019e 0xb6c577805b0146) (w 0x1c240679063022a 0x132c295405b819e 0x13b407c85448147 0x2d1447a40cf87e6))) (q (q (w 0x23ec47c88f311fe 0xfd421c8484822b 0xc9e2a785ea85b7 0xbfa196c54f1089) (w 0x79c19a8117822e 0x10fe19f83c48733 0x1b0c44f817f10d1 0x10fe0d6843e8cab)) (q (w 0x2bd2340c17d1c01 0x1c47546b58652 0x1b063918b7c8d7f 0x269a3d1cdad00d1) (w 0x1c846df47af8756 0xe8e1d189be8ffb 0x182409c7211bd1 0x1c846f340618e3a))))) (q (q (q (q (w 0x23060d78c7890db 0x4082426c3a91099 0x1c7c5e843a18742 0x23ae1d48baa8e3f) (w 0x1d0a1d7c3af0f55 0xeb44fa474387a6 0x1a9610886a4875b 0x1a23d5c0691ed9)) (q (w 0x2c429f48ff9772 0x269e1d48fbc925f 0x16324dfc3a91a51 0x1c6c4cf458d8312) (w 0x1c8e3918d16933f 0x130a4e4c5251ff1 0x1c9434744c387a6 0xc0e1818b208d1f))) (q (q (w 0x32e2392ca991959 0x644015439f873e 0x6461d484068057 0x101e1d88069077d) (w 0x1824fac7a315c9 0x3a3403440618dc2 0x8ce38d82329443 0x24ba20bc1c7082d)) (q (w 0x1c8472c471b8152 0x130e1ea84c28e43 0xc0a497c8b720cd 0x3dc780430387e6) (w 0x1c9637087249447 0x295a517c3d90a61 0xabe6ef8b0d055e 0x14ea525c9a114b9)))) (q (q (q (w 0x6ac2fd46bb8d76 0xaac56b805a94af 0xf2c4188f5a8557 0xaac02d807b1186) (w 0x59e20a81668557 0x261a02dc07b00b5 0x7ac02e4a8ba0da 0x28341e3826f04da)) (q (w 0xaac198805b1186 0x24ec3cc8f1280b7 0x41b4422405d926a 0x2ebc47142ab8a4a) (w 0x415c85a888c8663 0x39ac683841e9277 0x233254cc93502f6 0x26ba554c88b01b6))) (q (q (w 0x223449e831701b6 0x2b5e58b893295ab 0x2a6a56acad5119d 0x11c0b74a9ba10e) (w 0x5aa023c15b02ae 0xc844764157a05e 0x6b401b415b9106 0x5aa01bc12b0252)) (q (w 0x7ca0b7c3730346 0x51446e41f38bde 0x5147d34aef920e 0x2c5e18b893095eb) (w 0x2ce60bd8dc520a9 0x5ec59c8dc50925 0x2ce682c88868927 0x24025bece0d1265)))))) (q (q (q (q (q (w 0x3fec4624b8f994a 0x23f418989549733 0x16bc0c84ba391aa 0x232459c88dc8323) (w 0x3c46a84b39920e 0x2ebe07880b29757 0x255a023c04702d5 0x14aa5dcc899162a)) (q (w 0x11845d04bd187be 0x22c0d08b089743 0x27cc2984bd5811a 0xa3c4ff49f385e6) (w 0x1a9c30186110d66 0xd8c14d895a8c23 0x305e2c08c3893ff 0x30de28b89611979))) (q (q (w 0x229c47b819310e1 0x145c6434193832a 0x310e24888e8832b 0x312e0bd8d071375) (w 0x2142627c62d1f41 0x90c3b24c6b85a2 0xd7c1ae804318f3 0x312e62585c2990f)) (q (w 0x12f67c084bd1509 0x2a1659e8ac10bf9 0x12c46e784c10985 0x130e5d38e351562) (w 0x1c423c4cedd0f11 0x1bd43634ba78122 0x22463e82b3138a 0xacc27680cf0c1e)))) (q (q (q (w 0x30dc618408998fa 0x38fc24140cf8c86 0x286c2bf8a5489db 0x3cd24e2c17b0d86) (w 0x42c2984c37866e 0x2402085c4d30ba2 0x1a447e88f91966 0x32b677d88c298fb)) (q (w 0x32ce09c81451139 0x32e643a817f1155 0x32f6450837911e1 0x3ffa68bc4d315e9) (w 0x3ac67d4d298afe 0x155c58a4d319656 0x361e10f863e9b07 0x1e7c73c8b8d101d))) (q (q (w 0x36263ad87390eb2 0x367e47a818b10dd 0x18a26d1d0091199 0x7a60f48c130422) (w 0x1a41de86c11745 0x252c5a289429827 0x36be48f8953125a 0x227a6dfc27d0d29)) (q (w 0xc5c190889b00b6 0x1c4e38988f09b93 0x16ca6e8c1010165 0x37562f689790a9a) (w 0x30ca6e4cdc910fd 0xcec6da4de78d4e 0x33b47c4872e9b6b 0x3c326f4c30b061e))))) (q (q (q (q (w 0x115432e40e581ca 0x7fc30d444d889a 0x17f44dd4df7840e 0x118c5864e0182f6) (w 0xf548144e079bbe 0x138c2b3853e9c1b 0x239c30288e49c27 0x36ce6d988d29c2f)) (q (w 0x1eba712c54f130d 0x102c2854e41843e 0x1f621d807c9c8f 0x218a21dcb3d1581) (w 0x3f3a726c4b1095e 0x62c43b4e598426 0xcdc7914e5b91fa 0x21a462c8f509cc7))) (q (q (w 0x62c62c885e9cd3 0x23d2734ce69030e 0x16c4814e7d8e16 0x3a2e02d84b49d13) (w 0x3a3626981450b31 0x2e6a75dc05b1fc1 0xd3a763cb2b00e6 0xc14017820f054e)) (q (w 0x83e02d8029060e 0x255449c82671a3d 0x49e2878126854f 0x241623e80251209) (w 0x24ca235c46b0d41 0x1c2438b4ec989a6 0x3b2e38684468e2f 0x1204350867f088d)))) (q (q (q (w 0x16c4dd4efb800a 0x3c160c5887c9e03 0x3c367bf8cc10bf5 0x2d1443a4f139f02) (w 0x261c48c4f2390e6 0xcb449a4919935a 0xc1a196c91b128e 0x26947b380250472)) (q (w 0x1c3c0028eef03d6 0x24f43d989388473 0x24f455c888c860f 0x38144c382a7126a) (w 0x121c25984b11d16 0x8e4744805b00d2 0xc1a3d9c8b71186 0xc1e49e888d0642))) (q (q (w 0x254c12485090cd9 0x2ae478f8a110dda 0x1c643da83210dde 0x2be422987411086) (w 0x1634498466d930e 0x1a4744866d1246 0x19b645b870f00b6 0x1a3c24c87bd19b9)) (q (w 0x224c2d58d411bb2 0x114c336888b112e 0x3a24183898715f2 0x1a445b8741105a) (w 0x3814745870f00b6 0x223c190868e860f 0xc1c4a38943126a 0x3a2445b8e8b1c0a))))))) (q (q (q (q (q (q (w 0x250c4a6888e860f 0x2ae44ab466d928e 0x1a438c87b50cda 0x1ef674488b700b6) (w 0x25644988ea9112d 0x1b2c4eb491b9246 0x376445f83dd08aa 0x22fe2e8827d133e)) (q (w 0x222c44488951126 0x1f8c03f891b0f7a 0x1d04421882d144e 0x19b411c83070bc6) (w 0x1a438787190f6a 0x3a2423788b700b6 0x376422a89d68f7b 0x154c2a5827d133e))) (q (q (w 0x246e45b88891126 0x246c2ab832113c1 0x325430b86b2929b 0x42c01e813f1a5a) (w 0x26ac1d182c5063a 0x2554269827d1a82 0x248c4ac8931112e 0xb8c33687bd129a)) (q (w 0x1fc1a88e89001a 0x1ed451387e30e7a 0x1d0441687190efa 0x11bc45b885514de) (w 0x178c387805b00d2 0x225a085c239060e 0x246c45f4617830e 0x185c0c3888b1126)))) (q (q (q (w 0x42c492895b152e 0x20b442183070bc6 0x1a451387410fc6 0x8e403f8e8900b6) (w 0x1c2423788b71186 0x3ff4745410b8e1e 0x4e443f430782f6 0x10948348f970352)) (q (w 0x222c11c8b3b151a 0x1282336c8890e1e 0x2be41ee84530b56 0x381444685d1130e) (w 0x1f8c3f783070cda 0x22244478895144e 0x1a423788b71116 0x1c3c11c807f00b6))) (q (q (w 0x1d0458a43078d12 0x16c03488b71c0a 0x3b2a1eece89060e 0x1459d86a108ba) (w 0x163449e445d8e1e 0x11741ee89231262 0x1a43d9810b060e 0x1c3c45b88c300b6)) (q (w 0x3cb4235410b8e12 0x42c11c84b3005e 0xf76017808e860f 0x340222ec45f0901) (w 0x22c22e80650e1a 0x1c3c00283dd0342 0x11760858239005e 0x267c58582c50645))))) (q (q (q (q (w 0xa9c13e8d411356 0x289c3ff82e3065a 0x16c03487190f6a 0x267c73589668647) (w 0x3294034827d1616 0xcb40c78938865b 0x35041268dbe865b 0x121c19682a70646)) (q (w 0x1d0441688c108ba 0x1a40858107060e 0x230c11c8e8900b6 0x7a448c4107916e) (w 0x12c46fe8e8b1c0a 0x16c03484870966 0x363464e88b70e1e 0xfdc0f8820f01a6))) (q (q (w 0x41c64f8239020e 0x3fac37e41079a5e 0x42e096812b0342 0xbc08585791335) (w 0x2d4c07983010472 0x120a085c107066e 0x1c3477d41e99342 0x2d6c75a8f9b0966)) (q (w 0x8e43878eb3022e 0x286a107c1070732 0x16c0bd8e8b1ef6 0x302c33e8efa854f) (w 0x35c73643078966 0x33b43c182a1013a 0x2adc1718daf0582 0x247c42a8a6f0e32)))) (q (q (q (w 0x16c0348a1104fa 0x284413e88930e1a 0xcac0e483070e12 0x16c034820f0612) (w 0xe6438783511d12 0x42c15388b71186 0x391206bc239020e 0x1c5c06b41078e12)) (q (w 0x14841eb40d79a5e 0x1604095841b0dfa 0xcdc0798161133a 0x9c0f381f11a5e) (w 0xe8a00fce63003e 0x23a41ce8ced1e62 0x1cf43da827d1126 0x1a451387191422))) (q (q (w 0x42e461800d00b6 0x121c771420f8612 0x238c77e8239930e 0x16c45b801f00d2) (w 0x3cc457942a181ae 0xddc183c72f054f 0x24e41ce831d1a82 0x16c03488b7111a)) (q (w 0x3b1c3e14323801a 0x15242a68cbf10da 0x22dc11c432d8e82 0x350a11cc05b00d2) (w 0x32fc196886d19d6 0x1a41d982390e82 0x2494744800d00b6 0x7c45b8d2f1186)))))) (q (q (q (q (q (w 0x9cc1ce83068473 0x3504428889304ee 0xc8c11c87190f6a 0x3a2400682a10216) (w 0x289c39e801f124a 0x1c643da8d2f1186 0x35c45b805b00d2 0x7c4928e89041e)) (q (w 0x42e06b88b71a5e 0x33b2107c6431939 0x8e61ba8899054e 0x3bf477a80730129) (w 0x1c643da888311c6 0xc2455b8a110472 0x7c4928e89001a 0x230c513873d0e9e))) (q (q (w 0x22dc02d80691a5e 0x1f8c296423981ae 0x24e461588928543 0x1c1c5408612854f) (w 0x1ba2183cb6b07ee 0x1461d8bfd0606 0xaac49f430383e2 0x9f434b88330ffe)) (q (w 0x3a2464e862d00d2 0x12d469788c3124a 0xc1c181801f00b6 0x401c15342ab841e) (w 0x12d415582a7997e 0x249402d8069116e 0xc1c181801f01ae 0x121c64f42ab841e)))) (q (q (q (w 0x7c46c886cf0556 0xaae183800507ee 0x230c1688b0b1f91 0x722191c62d116e) (w 0x7c4138822f1ab6 0xaac3098c9d0c96 0x3304258832316d6 0x3a2464e805b00d2)) (q (w 0x24920f8c487041e 0x9f458542a7854e 0x7c25a88c3054e 0x22dc24381f11a5e) (w 0x3274316805b00d2 0xc1c18180d71d12 0x2de20f8cc9f041e 0x1c19b8f351482))) (q (q (w 0xa9e0038e2a841f 0x2bca155c1a90979 0x1cf4181c899210e 0x83c492805b144e) (w 0xc1e45b8d2f1186 0xc1c0bd8f131435 0x3352107c20f00b6 0x83e10783078ad6)) (q (w 0x286a168cd2f05a1 0x1a41df817b150a 0x2e9425888b70bb6 0x1b7c48243238962) (w 0x38042fc8a110612 0x1a438c87b50646 0x3a2406b820f116e 0x353a196c05b060e))))) (q (q (q (q (w 0x1b4c36b8a110612 0xf5c2fd8acd02f6 0x16c03488b7156a 0xe664f684a30952) (w 0x16f42ed86c3077d 0x1ed41918399065a 0x7c41078e890e32 0x35c45b805b00d2)) (q (w 0x16844824323860e 0x17fc0bd8ab70612 0x176c45b805b00d2 0x35c10785bd1d12) (w 0x83c2dd8ab5060e 0x2ad2196c30701ae 0x83c19685f919c6 0xb42196c30701ae))) (q (q (w 0x3a24191832d0962 0xc1c06b820f0fda 0x5845398304841f 0x34bc0f886a30c9e) (w 0x83c00f8e8b0472 0x309466a41618e8a 0x24fa0f8c161094a 0x261c49f4239a0da)) (q (w 0x7c400f8e8b0472 0x1a445b8161090e 0x42a0b0c20f00b6 0x292a085c161041e) (w 0x3f2c08580fb1a6a 0x3a2a085cd2f1186 0x7e107810b003e 0x26d44d08bf51a31)))) (q (q (q (w 0x34d40bd802f07ea 0xca4808410b81e6 0x31c1f7858282c3 0x79c0188c510052) (w 0x29ec0b08c5b0392 0x5ec780802f0216 0xc6079801f00b6 0x3a2a085c515024d)) (q (w 0x13fc26e40318062 0x14688826e824f 0x9b4127823f18be 0x230432a4161878e) (w 0x16c0f3ca1b14f6 0x10f402c86b683e3 0x2cf43f840599596 0x2cfc46086c2841f))) (q (q (w 0x8e645083b114f6 0xec402f882f1a3d 0x7bc79342d184fa 0x108c1098656860f) (w 0x17f47ab85fa8427 0xcb626988048647 0xf5c20886bb17c1 0x30945ce8b6d0d46)) (q (w 0x339a1ccc6431c0e 0xe8e69d8d3f0046 0x2d421dfc56b0bfd 0x15ac56e84bb09c6) (w 0x108e4e88b5087df 0x138c1bec3f306f9 0x188465b445d9726 0x36c428e86f888bf)))))))) (q (q (q (q (q (q (q (w 0x2f3458d446b8bf6 0x3cc2250c3cd15b2 0x12ee1d4817900da 0x432261c1a90985) (w 0x2ad2015c02b0a06 0x17fa281c5fb15ee 0xdcc5da42c98592 0x388456085768af3)) (q (w 0x16ec7be8ac08aef 0x20847d745839ec6 0x45c15d458d90b2 0x1bf40fa871b05a6) (w 0x1f0a15dcfff16b6 0x2be44c385ab091a 0x26b43ff8e5d0ab6 0x9dc18e8a1085a7))) (q (q (w 0x192e6d085fc863b 0x4fc595809b0b31 0x19da336c9ad0fde 0xd54177445588aa) (w 0x1c643ca80db1656 0x1ade18b82f08cef 0x11d235dc1b10645 0x37fa23ac4d501c6)) (q (w 0x1447b34197832e 0x14471444d5890a 0x156a361c3ff0e52 0x190c79b46cf9d06) (w 0x18f6204863c8e2f 0x7ae0f581ed00c1 0x13b4137471b84de 0xd544d744ed8d46)))) (q (q (q (w 0xec40348b2b156e 0x1ef60d8909c8f67 0xe523f8c5bd0bf5 0x134435943959f8e) (w 0x209c39387bb052e 0x1a3433c8bd9104a 0x10400b824b040a 0x262c5b38d27080a)) (q (w 0x114442a8a6f10b2 0x256a125c6051a1a 0x1c244ad42978e0e 0x40b471e8a5889a3) (w 0x1c144ad467980b6 0x37842718422900b 0x36a2412ca950bf2 0x13a456048279bea))) (q (q (w 0x1a43f08ab689d3 0x13a40484833910a 0x21fe23088b889d3 0x22266a58ee506b9) (w 0x22562a38cb71c05 0x15342f38db708ed 0x1f441ef8fd30a62 0x349a2f3c9ad0fc6)) (q (w 0x1aca44bc63f076e 0x16b450348b9813a 0x18c04648bf8b56 0x1c7442244a7894e) (w 0x222c2ab89308e3b 0x2416297853109a6 0x246e7e690031655 0x2ac456e885d180d))))) (q (q (q (q (w 0x21762b5856315ca 0xe1c5a68a490b0d 0x145e2f8851700d2 0x145c0e486a50799) (w 0x17c40348ae5179a 0xd061a08b968a2f 0x217428b80690826 0x217403485171b6a)) (q (w 0x17f471189f48a2f 0x1a40e383870792 0x2b945e68b348793 0xf241a0885d80d2) (w 0x1a41e680690a2e 0x1a452d83cc8683 0x2f3451083ca8793 0x1a45e683c900d2))) (q (q (w 0x33145e689f48793 0x29a228bcae500d2 0x74c48fc29d0526 0x1c5417882ef039a) (w 0x248e02d88d883a7 0x145c2fd494d80d2 0xd061a083c90e12 0x25d21e4c6a70e21)) (q (w 0x36d40e443418682 0x37cc0348bcd1b8a 0x31da1a0c34112ea 0xd0428bc0691b02) (w 0x205c15f87628e23 0x181417982070c82 0x17844a481d52072 0x1c544ad861303a6)))) (q (q (q (w 0x254410c825d00b6 0x1a438886e10d12 0x205e0d8889883a7 0x203439c870903a5) (w 0xf9a0e9c9751be6 0x3bfc31c886f1e46 0x181431686410c3e 0x1f242f089492072)) (q (w 0x1cd44ad8613102a 0xa3c4c58a6f0e4e 0x1e3404987090e1e 0xbc415c83710f22) (w 0x1c5418483c30676 0x88410a825d00b6 0x1b84034868912a2 0x24541a087111be6))) (q (q (w 0x21f47eb8bb28c3f 0x98c098861f18ba 0x1ec0bc891500ee 0x1c546f981d30eb6) (w 0x25d4037817b00d2 0x1bc85983410e22 0x256a0e9c34100d2 0x132c1ec870908f2)) (q (w 0x284c29f85430d92 0x276c2b9875f0c5a 0x1a2403488990686 0x36c06988171be6) (w 0x25340e980eb124a 0x1a44a883410e22 0x3a5403441d392ea 0x11e606d88988683)))))) (q (q (q (q (q (w 0x198230fcd8100d1 0x19bc4a4873b08fe 0x302c4108b0d0c5a 0x21f43c884b31dfe) (w 0x1ec03782ef122a 0x37cc63b871501b6 0x37cc1a18899129a 0xf1c184861f12a2)) (q (w 0x74c14780690796 0x18e635e853e88ff 0x42c42ba83091659 0x1a40d984bd079a) (w 0x24947e5894d15ca 0x1ae43838b031f22 0xad415b80a90162 0x1a402d8ae506ce))) (q (q (w 0x2a623f82cf051e 0xb3c0e482571d2d 0x29da058c0a908fe 0x1a430f83cd0422) (w 0x302a054c0a90162 0x245443e8fd71c32 0x2c66f9807b00de 0x31dc054847f059e)) (q (w 0x2d2c6a540a98152 0xa6c1ae87a10e72 0x14ba15ac1d500d2 0x2bfc1ec83d71e7e) (w 0x302a15bc1cb0c52 0x4c443e8371187a 0x1ec1d6891500de 0x2a1c44c88ef01b6)))) (q (q (q (w 0x5ec184833b0686 0x1a2405483cb078e 0x25340ea86e112a2 0x1a46f98cc912b6) (w 0x21f40d388b28153 0x36c1d6806f026e 0x5ec18483431132 0x37cc03483cb078e)) (q (w 0x25340ea88ef129a 0x38da054c0a90e12 0xc243ca87df056e 0x232c28c8823103e) (w 0xe6460b865f124a 0x180c3098e070cde 0x190c2f0869d0d46 0x342215bc06900b6))) (q (q (w 0x23bc459813713d2 0x253403483870722 0x226405882cf86e6 0x253415b89490152) (w 0x9740e989511be6 0x2a41a18af08153 0x296a054cdf300d2 0x1a402d834b069a)) (q (w 0x46415a88d88163 0x2a40e9805b0162 0xb5403483c306e6 0x7242f78ed31292) (w 0x2b641d8839313ba 0x2a47e581b3079a 0x21741cd40b180d2 0x2b4c0e441198386))))) (q (q (q (q (w 0x72208cc0690232 0x2c408c8dc51832 0x1a40d98ad9079a 0x2c60548fcb0982) (w 0x2a40348d810795 0x3f644a640a98162 0x46605485168163 0x21f403d8cc71229)) (q (w 0x2a463b806900de 0x134c4f940a98232 0x46638a80df07be 0x14bc316854708d5) (w 0x262c3f18fb313aa 0xbcc3c887931ec6 0x1c540ea83df0232 0x2a4382895b0e16))) (q (q (w 0x1a402d892501be 0x3ecc66788a08233 0x134c7b187ef0b52 0x46417989070f26) (w 0x37c14d894903aa 0x1c144ad870b0e2a 0x16c46c89250152 0x2a438688ef00d2)) (q (w 0x30d46188f628233 0x74e05487050c86 0x12bc4ef8b711569 0x74c0548119056b) (w 0x279462285fa8233 0x74c08c856b13be 0xf2a08cc0a90e16 0x27d443f8abd1ee2)))) (q (q (q (w 0x371466288350832 0x15ac2fd8adf0bfe 0x3b6c1af41d380d2 0x1e341e5879f06e6) (w 0x10641848cf105de 0x1c542fd85ff198a 0x256c4a6829b00d2 0x1a45a5832c856f)) (q (w 0x24cc15b8547129a 0x23bc0e989250162 0x1c2c382895b0232 0x187c44c80a90e1a) (w 0xdec14a835e8163 0x16c1a584128233 0x3afc03441d380d2 0xcb6260864a856f))) (q (q (w 0x1a426081b30c95 0x2c419dcae51f96 0xcec1a18a1e8163 0xf5a058c0690162) (w 0xcee7a78eab1866 0x93c6e98ac916a1 0xf5c3798513078e 0x2fa46ef86a10d3a)) (q (w 0x330c19d81c90cfa 0xd3603480a9184a 0x1c2c4998edb1379 0xf1c47783730726) (w 0x7243698c5d12b6 0x1bcc327833b07ae 0x1b244a680a90c9a 0xd36034834d124a))))))) (q (q (q (q (w 0xd345e987a30e01 0x2f4c62f434d8152 0x2a41a686f50de2 0x1a43d183c6869b) (w 0x1b721b3c1c905ba 0xdee1ea81c70e0a 0xdec1b3864f0d39 0xd36054834d0cf6)) (q (w 0xd9e1a687a30df5 0x1e54179829b02bd 0x2a438a8caf0fca 0x1e8c73b894903aa) (w 0x57e2a3894d069a 0x24ca1bdc7050151 0xdec4ad815f0e16 0x1f448a415f8152))) (q (q (w 0x262c30e83d900f6 0x23bc14d82f30f22 0x25240ea87150e1a 0xd9c316894d1cee) (w 0x2014054834d0f46 0x57c4928c250aca 0x412c6b4407d8152 0xf5433d858508ce)) (q (w 0x2a43d183670c9a 0x11e20afc0b100d2 0x1e8c4a6815f0ebe 0x3b9a0afc07d069a) (w 0x1f40af8c250b02 0x4dc6c4407d929a 0x1e8c03e86fc82bf 0xe9444c407d869a)))) (q (q (q (w 0x30942c0813b124a 0x1c2c14d86fd1266 0x7541a6870512b6 0x3174477894d1292) (w 0x11641c988b306e6 0x377c1e3824f1ba6 0x1f4054867d0d42 0x2c9443e413b80d2)) (q (w 0xd363858c0b1266 0x262c06f901d122a 0x352c3c9873d0f22 0x1c34477870512b6) (w 0x25240ea83431132 0x19f46ef8bd30c5a 0x1a403e80a9129a 0xd321b3c13b0612))) (q (q (w 0x1d4c47780a90cfa 0xd9c492854301a6 0x262c39e861d07b2 0x256c6a587910f26) (w 0x2264386870511de 0x4ec18483430dee 0x377c316894903aa 0x253403e867d17a6)) (w 0x2c463b80a900d2 0x3ec0b11be6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(12,10847144907794660253719),(13,846849518089030855946956030024),(15,136903090692231),(21,381130874143032894069226457405077563031569),(22,123708951314577),(24,1008920128266493985),(27,4381495708741934918596408827347078),(35,544759510679549847462585991314),(41,1121499123834839191),(43,1008889885857865751),(44,936862535705043083),(45,1581239),(46,4908922549543589146268020377108518),(47,12885418031),(48,1035928528602734689),(52,1572993),(62,1056815),(64,1008911879848984609),(68,8966171580347039801491),(72,1094496220117393614),(74,3568508561318233475046334236066302561083375626),(81,1540347076943732806),(83,9150620989088540393569),(86,1085496716705276043),(90,75264524642109967430238414),(102,4949432886693967323635782427803794),(103,9187568552323835470024),(107,963884132261617799),(114,93694961032858202682998803),(128,117659959230615),(129,12618009843415447429145),(131,1859771),(132,70730646913613844503167147),(133,7859263322892843270280),(136,576510784042172438),(138,7505090787060779112545626662371378),(139,1121499123901980838),(140,11585073224685896048666),(142,109412029908202684592807978),(143,599232500034115663481835536518),(147,12470512455318239862802),(163,27202970889757340920266758),(164,7342742365850772844723108072390698),(166,8929264581400738447499),(168,569517102945257196904988704902),(170,981870491076845706),(171,544751652587908354480348020884),(172,123709286916303),(173,9150422813657874776121),(175,86747548518508491603943446),(176,5050916749138848307882075075559599),(178,66801121396443998319747208),(179,131957033328807),(183,66498041229166870657138749),(188,1288063580436119574),(200,4722803382065238900765),(201,1008911880117420065),(202,9187559539076595622088),(203,38689205305889984162021405),(204,113262583742528),(205,1013428676904624273),(206,29319735037954828017942534),(220,554655172238000519236088332422),(222,911232676960712175905661231149),(224,222104838832168),(231,31131758528153741401669642),(233,9150395800862579687553),(241,11745435783),(243,113812339654689),(244,116562125701265),(245,824254950284402785),(248,113811735674913),(249,72846414748439485005226118),(257,7870367246532081400369504906903569),(262,74962330121229603585056975),(263,8302021240245686837393),(265,136355549880457),(280,455617247535913049483471224858),(281,4464621029226359275576),(284,702604427185627164),(286,1121498023584923801),(293,21269980679566345038796327002541735974),(301,111230030706454522499825711),(307,9150666047630171045977),(309,132506252337312),(319,9150548914452743004207),(325,33852837768987384746442792),(331,1794162),(336,1932092624492707862),(339,8929061901823173116039),(340,968375087236817043),(341,136904298438801),(343,616567590700045578469415239825),(344,1121529914053157089),(346,9187564045425270448288),(347,102816686710913),(348,56826413423925238221193362),(349,41377130308681979111114787106384576646),(355,1819518574713471015),(356,1013431426153570464),(358,869298094323687584),(359,851279844032725017),(360,316949224232501746713751838752),(361,1010197761262176193751890001945),(365,986406529787338887),(370,59822521210098784730594229708680224808),(379,36271648864106050285371436),(382,824250001340702771),(385,86446239720615222769598496),(387,9150666051479267565703),(398,38688024583646734004256793),(401,1013430876330262681),(403,106390195037559124419862560),(406,132506251952273),(407,132505043869767),(408,8265006138415116664865),(409,132505379922118),(413,9187564034978500583605),(416,103916399558785),(418,136901614207129),(419,8634058128326718439562),(420,1116998273120780440),(429,11584825526706189451290),(430,1414163272303001642),(431,1414163272303001626),(432,1414163272302936090),(433,1414162721943142426),(434,126453501706319),(438,9187573055923462529205),(446,1040449725651345608),(449,2250764014361208225820),(458,75264524642091273853288628),(459,1053962173196869770),(460,1121529914053157079),(462,96718788228419618550841369),(463,130872677099357081044443158),(464,11142342363015744405542),(465,8523413693780991590574),(467,7505090787060779112545627602010162),(470,2066283055127843782678),(471,86446239720610822038487062),(477,792320314938127972792055300143),(479,1121520016703488160),(484,128657491705971),(487,220457719136328),(493,26297235985448724523532298),(494,936836693692129415),(496,70730646913613845308473515),(498,34759827421229969580310534),(503,616567590700027560773914599630),(508,1040455773166362759),(509,65894353330339971014918343),(510,105562780590144),(515,11806208975238779502624),(521,12349341825),(523,9187568552323835166893),(524,136905439715529),(525,136903225057464),(527,1035951069798907937),(529,8486475169637500330190),(538,32039965665507386935296006),(539,56831271429371022594851252093598687308),(541,1013431426891325585),(543,869298093518168209),(546,1687726),(550,1630361895557537869),(554,4021867634162894471208),(558,8966158070098450571464),(559,5050894457754516731096352951566487),(564,1008926176184057889),(570,104584701379487241093726227),(571,1504246261309063238),(572,10200997911),(583,34155512103393492074094668),(585,1121519463860207649),(589,11584848044703789326362),(592,128106058178720),(595,932357833546244241),(597,8855274888140710928435),(602,123158188458017),(603,8302003221998886633617),(605,14352854951277199802385),(606,1121520013012082833),(607,132506654941329),(609,123709487816849),(612,8265123232005697019962),(614,1085487920612253835),(616,1532018),(618,1053962173465280683),(628,8966131051249465434318),(630,1085481873298604207),(641,9187491979582747443345),(645,28110329535413350150782982),(652,9187564043225508806808),(661,1540279456911474758),(662,1540279456911474710),(663,1540279456911376406),(664,1540278906820018198),(682,864770297587572761),(685,1837521980254421017),(692,16175046861),(696,1918659565691582210066),(698,119859250954267),(699,1085491219952566425),(700,106113609998393),(704,136903761952921),(705,1121528813467689120),(708,136353267695736),(710,62871780148527365951569962),(713,1558296054712647754),(714,1558296054712647706),(715,1558296054712582170),(716,1558295504352788506),(717,68010158000120707809927366),(718,75264561576132710787383496),(719,133055739748507),(729,1837521980522823709),(730,3431499767861029175324),(732,7600743172038122463310),(736,121510733349021),(737,123155504037921),(739,4746638506656493238599231621021722),(740,1121528812863414441),(741,1585329197751664657),(743,118211393142934),(744,12618090910408166268998),(745,12987052816778052313120),(746,53330676514872),(747,856757874586225719177231654945),(748,12765628834750780792858),(749,102265050898493),(750,129204697292968),(751,3247018808627060539418),(752,75264524655623515695136942),(755,21269737260935703982363872958622121990),(756,118211392749639),(757,12987084341976316444704),(758,12987084341976316379168),(759,132506856513705),(771,8195009592078595304595239553302568),(776,111834013960417611940257874),(779,1116976278525190177),(784,119310837670039),(796,9039877491847176020118),(798,33853797224876791600390188),(799,576493741612023834),(800,891425031574052344718489354278),(805,132506252345504),(808,9187573047676252905653),(810,105563586428961),(819,9150593984536695742522),(822,4722776351121827168275),(827,316931390658029897286980730905),(828,9150670556728565178520),(832,1288077326143430681),(835,8929061902373466005673),(839,299615645240530842604924239904),(844,12953518113),(845,27506272499037494252404765),(847,1392686),(850,8892384607350803603625),(858,100617461899411),(859,93696215411453014768295958),(861,1013430876330533017),(863,8486488680436113793171),(864,11806425149670160719904),(865,579425459663930110100767072390),(866,968389932321726615),(871,29319734988387194905903110),(872,112443752355270242096021554),(879,9187491979034602627275),(881,995411530085949640),(882,104878779481598909382877239),(883,1013430326641827997),(884,8929206034605582499975),(885,968376736571383955),(897,1121523865061097589),(905,927847086555775009),(907,1121528814071767211),(908,28992077886),(909,100617058984033),(910,12987052816778656350240),(911,96718529974004235079254033),(912,4169401058206027333664),(913,96722588789153246367678496),(914,8855473049821239558200),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,34456636623030742931537938),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,3449143),(926,3514655),(927,3547451),(928,27717009470),(929,75264598469620858474914005),(930,118211393020039),(934,3449113),(935,3514649),(936,3547417),(937,1687599),(938,1053962173464789063),(939,3383583),(942,1292580927314640918),(943,1121530462063755417),(944,8929237561452778873033),(945,216057524879400),(946,32038452888361113923944458),(947,220455571390504),(948,25995004526041467670028294),(949,3187043),(950,986407080079843475),(951,3186983),(954,3186987),(956,1414163272303001629),(957,3481903),(958,3547439),(960,132505044336785),(961,3186995),(962,14757908699015465558034),(964,75264524615084520771281096),(965,3383607),(967,136903762042904),(970,3547447),(972,8634112177563386011744),(974,968390482010407111),(975,3416379),(977,136901614207105),(978,2842939),(979,13872496542762679066649),(981,74961887183172657987985472),(983,11142297321521979711530),(985,19647332230746032105062422),(986,3547457),(987,3187015),(988,3099395317538511470598),(989,218258695880776),(990,1013424279059439769),(991,1288077325875019802),(992,8855301932278463569979),(993,224306009833544),(994,8302030241399372595339),(998,4422075381112613579962085317804054),(999,3481935),(1000,3514703),(1001,9150639005139001606187),(1003,34457559077345613054541842),(1006,515045625596097268704669745178),(1007,3449175),(1008,1116998272919207993),(1009,3514711),(1011,981890282352754721),(1012,1292583126337929242),(1013,8301904127963744034870),(1014,1121528813467689167),(1015,3514715),(1016,1013430327178428573),(1018,1085494518890553551),(1020,3210003717241516040217),(1022,12987016787981905428497),(1023,3514721),(1024,576509136654090295),(1026,1925234),(1029,8301989711202151424064),(1030,3449191),(1031,11585073225236054728730),(1032,75264635318065312367788238),(1033,12987016787981637378080),(1038,3416427),(1040,3481963),(1042,73451135908183874486337751),(1043,38689574240771459292643390),(1045,316940156329556390618482655294),(1047,2596448044912359161173876716994592),(1048,12685009069),(1049,614076294640189542612875870232),(1051,3449203),(1056,316944992623171196288982704190),(1058,12987084341976047943712),(1059,74962293200719307437859016),(1061,74962293200719307437867208),(1062,96718788228419618752167965),(1063,1121514516997619865),(1064,4722659250934311682080),(1065,2629943),(1066,27918336062),(1067,28186771518),(1068,28455206974),(1069,316947410474810426097557692478),(1073,1080969473349263407),(1078,15200626076826045120544),(1084,1121523865665069209),(1092,6369444191265729078415270944890930),(1098,574471885158684338592804446295),(1099,2596309380213048045220709766799386),(1105,7895909108658951888924),(1111,123708011643025),(1114,100067236249654),(1115,63),(1116,13651108582383788711955),(1117,599232500292505204447992463560),(1118,9150422813659485626426),(1119,1747449987975569480),(1120,123708950913169),(1125,117659959230487),(1135,75264524642109967228846280),(1141,436884901942657053),(1151,136901748449409),(1154,846825948315481241548315213846),(1160,1121523865665241272),(1164,40213690672051462512053153896113373206),(1165,460560848034365220868956880918),(1167,284758549830683712087677796358),(1168,8523368657784717525126),(1169,1581110),(1175,708163969013839111175342243872),(1181,123155772538913),(1186,599232500292500697545736077446),(1190,1056822),(1199,100949475365906288218857546),(1200,14832836817),(1201,13893189833),(1202,2629919),(1204,9150621011629736509529),(1205,1396163716999209010),(1206,7140022271288023457899419850735648),(1207,113813212446865),(1208,3449209),(1209,1008908577555570715),(1210,128655343083563),(1211,73450914556265487358607560),(1212,1585320401054597185),(1213,118211795427475),(1214,1035947773545725979),(1215,316941969755170284161741307926),(1216,3088695),(1217,4722911482202137542712),(1218,4722803382616404246560),(1219,4722803380417380991008),(1220,3099395317540793450536),(1221,3481959),(1222,38689869460746876463071270),(1223,4722911475605067776056),(1224,74962256289190918019350625),(1225,13893189703),(1226,127005875298350),(1227,9150666051479267770566),(1228,127008023109782),(1229,119311240388806),(1230,13893214406),(1231,4464621029225822404656),(1232,116562259992721),(1233,3547423),(1235,292766414593564689),(1236,13893156945),(1237,11806425149669892284448),(1238,28723642430),(1239,4722645736836559159318),(1240,6490985146439753263439996122431520),(1241,8929264587446643253417),(1243,102266795728959),(1244,120410416398475),(1245,123158188392481),(1247,38689205310399632579715104),(1248,8356652372349728709480075435048992),(1249,123708951281809),(1250,75263934238194521875161121),(1251,11437526296992653131814),(1252,103371201177185291808202822),(1253,1053962721006289067),(1254,13577348635934796931113),(1255,118211527385238),(1257,15772016813),(1259,29017319088589939268976656),(1260,1044962122311065775),(1261,1121523864993988761),(1265,96718788228420168709439520),(1266,1085491219751575712),(1267,1121520016233603229),(1268,1292566082363932698),(1269,102814874558598),(1270,1013431426891784399),(1271,1040449725382910154),(1272,74960522097089057706442904),(1274,131953811882113),(1275,86446239720617420114886678),(1276,4464621008333423632416),(1277,2547999),(1278,11745468555),(1279,11585645181838706425882),(1280,9150593984536427307062),(1281,9150593972441799458873),(1282,1121496924475826326),(1283,213310893555784),(1284,284744949599716521441556217878),(1285,17833685210873310782750726),(1286,15503646895),(1287,3416411),(1288,4722659250934043246624),(1290,127008023118031),(1291,118211460325577),(1292,123709084794958),(1293,105563586494497),(1294,16174129257),(1297,9187559539076192723097),(1298,1013423729370775712),(1299,28724166703),(1300,534854175943384603354314457224),(1301,127005875364010),(1302,12765664863547799822362),(1303,1540340479806816278),(1304,13208413754460270542886),(1305,4543799540227932346592598109192214),(1306,12550791307),(1307,8892375605099619737734),(1308,1008919579114192929),(1309,972895731307700371),(1310,1288079525166710806),(1311,1117025214578606248),(1313,12282355881),(1314,1035930179346415643),(1315,842274297670213779),(1317,968390482009923719),(1318,8855446081008020537488),(1319,1080987070167130256),(1320,96718788228417968880746513),(1321,103367400792108542871592982),(1322,1013428677307007121),(1323,1013430876934512797),(1324,132506856521900),(1326,118211460325511),(1327,8486484158686758821927),(1328,851282596570955932),(1329,12550791341),(1330,17833685210871661313736710),(1331,1918659564040838266886),(1332,32340684347767820887670790),(1333,113643749955256794804297784),(1334,13208332681418425950255),(1335,3416435),(1336,1630414672786972770),(1337,114363102060679),(1338,1116976274834137143),(1340,869296995013304476),(1341,123158188490785),(1342,132505379938511),(1343,129206509420683),(1344,129207314800838),(1345,15772115119),(1348,1103514963975757970),(1349,64683139736095152537059360),(1351,13355960682153647882282),(1352,4722848401019082522671),(1353,1013430327178813600),(1354,1085491220020134095),(1356,1035951070939758625),(1357,12766200861180407791708),(1358,8302003220902328230038),(1359,1013428127551529110),(1360,127008023109834),(1361,6490925728341436618938218147414048),(1362,118211594215559),(1363,995413729243398294),(1364,981884784526180375),(1365,1085485721589465289),(1366,11745321099),(1367,118761685573767),(1368,123709622509772),(1369,10201260055),(1370,136904298930380),(1371,4722659250934311747616),(1373,7084387452663326171179),(1374,8154433776310325674119),(1375,1121529363693240532),(1376,123709890977992),(1377,1053947873035296801),(1378,8634112159971199967296),(1379,1053965470992777249),(1382,9187577558973267247304),(1383,38689611206323248063561770),(1384,74961702814824861489430680),(1386,614085966046746495932573401138),(1387,12766200861180407545948),(1388,12953493664),(1389,67707520608728598027788424),(1390,132506252378321),(1391,123709555318944),(1392,9150598488137598763160),(1393,123709823721632),(1394,16644964481),(1395,106113409425553),(1396,113812742299787),(1397,136905573990569),(1398,100065222246447),(1399,981897980947316763),(1401,10551929457416452915225),(1402,12765628834200420999227),(1404,4722803382616941117472),(1405,4722780864068645797914),(1406,27506161805062804009533446),(1407,127007620407462),(1408,316941969902793790644325449754),(1409,1121520016703504534),(1410,8855450584058294812829),(1411,130307833176236),(1412,109412682498185),(1413,4722875446807511941168),(1414,136905372786896),(1415,34456525915544701768908806),(1416,123709622419609),(1417,13208954238649336914018),(1418,124528251687765581851271193),(1419,9150566894760553275417),(1420,8523206506205483950226),(1422,1288061931168702486),(1423,85772108693537),(1424,1040449725517127830),(1425,13960339531),(1427,900821639964467334),(1428,8560329705974331482318),(1429,576494839311581206),(1430,3209985700644520198170),(1431,911193692718559914615343013959),(1432,1085494518957400233),(1433,13577348635934797389872),(1435,120410483581133),(1436,539804123671144487382124445728),(1437,132506252337354),(1440,576493191252230170),(1441,38690090731581227435180057),(1442,111829881547431942942285874),(1443,927847086018904097),(1444,1121530462130856089),(1446,1013416031648391321),(1447,4722645736286467702806),(1448,8486475169637500305608),(1450,75264118786712700137881800),(1451,75264635363109005894017224),(1452,1121520017039089872),(1454,10551947485560401297437),(1455,130307229155533),(1456,4317051569790144544820),(1457,13208413754460270772294),(1458,11437526309087952166950),(1459,13208386729564038815782),(1460,9150512907648506642489),(1461,1040455772629557383),(1462,1121530463808970968),(1463,12886179873),(1465,11585037213481465954351),(1466,1080992019110232231),(1467,75264561576132708304060583),(1469,104580127014836859749089308),(1470,128657490829387),(1471,132506923425997),(1472,75264118786712700272099528),(1473,1540297598853333017),(1474,1121530461929537689),(1475,4462635249165255837419295248351370),(1476,73752592536779443454320793),(1477,576493741612089370),(1478,12952510521),(1479,1117015865776078881),(1480,1932092074401251350),(1481,1040450275608510671),(1482,927827290380312609),(1484,9150449853955188408377),(1485,1842020077893926918),(1487,106114483224733),(1488,14832754893),(1489,9150666030035837517881),(1490,1013430326641533073),(1491,8634071641874916556986),(1492,544971292731113504),(1493,64986551913254707258335368),(1494,186368428949510),(1495,64987511238522682488291475),(1496,8486322008206566809616),(1498,106115489857593),(1499,4169256928722756689952),(1500,124527033950455139498917953),(1501,8523382168583667310797),(1502,9187568552323835429075),(1503,1008911882129981473),(1504,12953550905),(1505,9187568539678377894089),(1506,1666466560019808338),(1507,1035927981598769286),(1508,2877899250978227568646),(1509,4722888963653842223154),(1510,106115422855328),(1511,30830486416546749686562822),(1512,12618036865563303231567),(1514,7674741843358534213772),(1515,1013428127618302105),(1516,4132561606655254822952),(1517,96717644530288698296041497),(1518,8929206035155875692742),(1519,1085494518957547718),(1521,224855429627914),(1522,1121523315976626377),(1523,132506990485703),(1525,1288079524898250777),(1526,972895730301067417),(1527,1504253408134668358),(1528,106115489833105),(1529,106115221397649),(1531,1630361895557636173),(1532,36271648864101102147436584),(1533,127008761258150),(1534,1040450275608019079),(1535,106115422724241),(1536,63475173277808086433841299),(1537,1085491220020101280),(1538,7626502960197297506168624367894600),(1539,1085491220020125856),(1540,1089990971021205705),(1541,132506990534801),(1542,132506655137993),(1543,118761684885527),(1544,1666466566462398514),(1545,53174150463247594541649066376441487392),(1546,13651113095329265180691),(1549,8560329705972183711912),(1550,8929061901822569136274),(1551,1121523315238314134),(1552,1540294300318351379),(1553,1121528814004502732),(1554,136903762043084),(1555,1121523315976560841),(1556,8560329705974532849870),(1558,136902150922385),(1559,1121529363693281496),(1560,9187568552323835470040),(1562,9187564045425740357849),(1563,1121530462734835865),(1564,1121523865061171353),(1566,130304208887976),(1567,17531343052985563827470346),(1568,4722888963654916128830),(1569,8855274878243026100282),(1571,1612416766616059942),(1572,108208048433055081739894822),(1573,123156644888609),(1574,972895730300797011),(1575,1612416770911297606),(1577,1121520016703463627),(1578,75264561576132710451806408),(1579,132506655072457),(1580,132506251927705),(1582,106115422945453),(1583,1121528813937164460),(1584,1044962122311327951),(1585,1121515068766748853),(1586,33851841631294956146851856),(1587,13893156939),(1588,9187564044322335940742),(1589,594263812443374558039622778912),(1590,8855473083357954695207),(1591,1842034374364004401),(1592,13208413748962376736809),(1593,34456489031063754745643026),(1594,376875),(1595,16107962497),(1596,32038452901873012317683722),(1597,127006881923177),(1598,911198831170329078187952701488),(1599,129206509478033),(1600,9187564043225576104141),(1601,130306088231117),(1602,1058460275534569670),(1603,6368939076971017257972522568499240),(1604,66496823744058005491163275),(1605,1121528812595175628),(1606,10551947485560669921312),(1607,16174932169),(1608,132505044304017),(1609,121510196502728),(1610,17531416866987303042629638),(1611,1013430876330262673),(1612,120410684907718),(1613,13208332681419164295238),(1615,127007553347719),(1616,1089990971155439762),(1617,837753100084658209),(1619,9187577545775973195927),(1620,846816881224440323224990384150),(1621,1121523315305160857),(1622,102266259505210),(1623,12618090910408166268950),(1624,12987016787981905813536),(1625,102265051111451),(1626,27808651550416138681237526),(1627,75264192533143952200892568),(1628,1053928084376207393),(1629,11437229051170372501531),(1630,7600923335263932358715),(1633,1121528812863496361),(1635,1013423728565158033),(1636,1121529364297031849),(1637,136902151209141),(1638,65288967957211685621801110),(1640,116008611299462),(1641,116009685147786),(1642,972895730905047175),(1643,32038674276311596202786826),(1644,1013428126947156118),(1645,1116992773347090489),(1647,70730204169238078947467402),(1648,1433643),(1649,123709756661965),(1650,7932924208295196278922),(1651,118211392749703),(1652,113261911916591),(1653,224854087524358),(1655,2068966728099994729561739118305286),(1656,123709890822301),(1657,1013428677374443677),(1658,28723388481),(1659,292762566370123794),(1660,2596413366571885129873384928395282),(1661,113261912653878),(1662,981904030141407378),(1663,3911061066183835009030),(1665,123708951240849),(1666,8634058125027915120778),(1667,106114214789273),(1668,1288061932712206361),(1669,8929174493463661822102),(1670,4722848421910810181674),(1671,106115557032093),(1672,1049465169229701254),(1673,544755278406032920444406988938),(1674,1040448076048335047),(1675,104576326629737570555781179),(1677,119311441748175),(1678,972895730300936330),(1679,4464548963385447268384),(1680,12885696545),(1681,38689869460746876731506730),(1682,118211393175753),(1683,4722645732437975711782),(1684,9187564043226247004313),(1685,38689205305888334693007386),(1686,50179614501320403205255507223513284614),(1687,12282355847),(1688,510086307623607940699459420186),(1689,8523413684433464967302),(1691,8892339564757392293904),(1692,1040450275608486038),(1693,1040455773166624934),(1694,1612398074918617126),(1695,69823804979453883109982342),(1696,508942496047685664),(1697,1837521980254511180),(1698,8855446083207043825808),(1699,1040451924674601105),(1700,4722884429816101527578),(1701,11437499272096421175334),(1702,8855486620552029077654),(1704,55616380669045303061651592),(1705,8486511180284925698087),(1706,1121528813870399654),(1707,8302030247448095752349),(1708,1022436975872401546),(1710,1049465171377447046),(1711,1035947225669755014),(1712,6937153602761000305435512970862614),(1713,1540279456911474743),(1714,131951059927119),(1715,102264245706810),(1716,13825605679),(1717,968374537145409671),(1718,106114214731921),(1719,981868288160776225),(1720,927843788289327131),(1721,1080966175620202523),(1722,1008892084880891931),(1723,2596448045215476163393457429659680),(1724,13825851536),(1725,113262583087151),(1726,164378196393990),(1727,17531121683048928624328710),(1729,124528251687765581784162329),(1730,103915929854120),(1731,4722848401019082498074),(1732,86747548518508491603918870),(1733,8080646800015084404883),(1735,8523413693231168536710),(1737,127008760193063),(1738,995415378779332754),(1739,12416573609),(1740,1080987069696835665),(1741,119857237205085),(1742,126457662799974),(1743,981890281547448353),(1745,981886985562406939),(1746,1035929631335964806),(1747,224308023312483),(1749,9187568546825404866761),(1750,136902151184556),(1752,8302016736649549185180),(1753,8634112154473641828406),(1754,1121502422638174368),(1756,842269349062525062),(1757,102816082444422),(1758,1058448728514551943),(1760,123159933321309),(1761,1013429776415981724),(1762,136902151053472),(1763,123705796304985),(1764,702645112874147868),(1765,708171223601909577270332014624),(1766,15503581319),(1767,123709286916241),(1768,529901812135089093925043077267),(1770,8276094666766743728559593160441885),(1771,9187577558973266985127),(1773,96718788228417418722279441),(1774,136905372811433),(1775,136905372827879),(1777,11585037196439035723823),(1778,132505379938449),(1779,1121528812863561843),(1780,7870322661647908724924154431004710),(1781,131957033476281),(1782,13355929156955920621615),(1783,1121523315976298665),(1784,106114483200145),(1785,16644833409),(1787,1612345298024603689),(1788,15033663521),(1789,9150548930945954291766),(1790,1117024664621293736),(1793,1117015863091470423),(1794,1117015867252736089),(1795,136905372786893),(1796,871584748658467005222938746912),(1797,1080981022584717456),(1798,1121528814138679501),(1799,62266542601580736218923030),(1800,9187564043223428407462),(1801,1094492921246458006),(1802,8597218685024632193230),(1803,8634112156672665083962),(1805,4722659247634904252433),(1806,11745411115),(1807,15772016779),(1809,132506252353583),(1810,38690090776630969282052128),(1811,15637799081),(1812,1053962173465305226),(1814,1121520015226929305),(1815,1121502422637977753),(1816,1103514964244193426),(1817,8302025744398761451680),(1818,1013428127618662560),(1819,1396163716999208998),(1820,1008925627905581208),(1821,1121528814205870265),(1823,128106460790951),(1824,91277847448039477437923375),(1825,56825306493165181198278796),(1827,230281330858954635311359008774),(1828,856725237389638869256136818714),(1829,132506923434159),(1830,8301976199303757439023),(1831,128652524994639),(1832,100617394970796),(1833,1053944579131539591),(1834,13208337187767973437478),(1835,1433639),(1836,128102769434758),(1837,1080969473349779489),(1838,106390194929469433955590176),(1839,126457662332999),(1840,131954280636463),(1842,579425459663930110100766802054),(1843,38690090862199910749888537),(1844,8892344059007815778337),(1845,1035933474257379361),(1847,106114617548960),(1848,136354877808745),(1849,8855450582408893153424),(1850,16322417233370934451429382),(1851,1121530463808970936),(1852,11437499272096421175318),(1853,114363102445643),(1854,129205501902912),(1855,1121523862846480534),(1856,1058472370632253579),(1858,13355924648408021327914),(1859,69521536658088626178605256),(1860,1499200),(1862,12765664862997775466555),(1863,129204361732262),(1864,1523775),(1865,128103306305670),(1866,106115557187752),(1868,11544100917),(1869,106114416181408),(1870,15052930516600733884422),(1871,74962256293718160435437736),(1872,117657945956491),(1873,134706416476340),(1874,18438258805648117498970122),(1875,136902151209129),(1878,13872496542763753201720),(1879,1841985993033531402),(1880,15089729419809256800296),(1883,279803768429039432424491483185),(1884,103367622207080622914215958),(1885,100614978142255),(1886,9187568539678109270162),(1888,6936818046012461760659),(1889,28110587807869520008265734),(1890,114363102224523),(1892,119854485659731),(1894,4722762847470307754006),(1895,1121529363692978356),(1896,1121529363625943209),(1897,123708011520153),(1898,11437526291494759424041),(1899,1103514964042612871),(1900,8486430115490425069607),(1901,119857236893723),(1902,9187564039927309738191),(1903,8486484121854260568154),(1904,8265123242997524987979),(1906,11744403495),(1908,8633913996085943459883),(1909,50180425800181940729301195231133532202),(1910,544755279439118145865691332752),(1911,1425552),(1912,8523382168583599734931),(1913,1121528814138876077),(1914,963872585039691799),(1915,36271648864101102483046444),(1916,93695994235173915207327791),(1918,7896044216647773003834),(1919,132506722099345),(1921,106115288629401),(1922,9664208929),(1923,123159127523375),(1924,614091407504369007302144311444),(1925,11806492703664571342873),(1926,9187491973536373014685),(1927,968358042658816138),(1928,1121523315305357481),(1930,1013420430030217361),(1931,8301998709604642725911),(1932,1950106471165780006),(1933,1067467472507240593),(1934,15975425339125202829350),(1936,1414226494288781362),(1938,977373488317800582),(1939,9150666051479267565734),(1940,1914089222441812010),(1941,6198826668279404265606),(1943,1013426475129512076),(1944,213858971246598),(1945,4722848400468722704410),(1946,1121530462734844057),(1948,132506990682257),(1949,1013428674152865937),(1950,123705595469969),(1952,1085491219952951501),(1953,9187573055923462873297),(1955,106113610784921),(1956,12953297049),(1957,15503581353),(1958,103915594293287),(1959,1121529912375124149),(1961,1013428677642551441),(1962,213858702778378),(1964,12953493683),(1966,1013430876934668495),(1967,162181455118376),(1968,136905372737737),(1969,1121528813467697312),(1970,123709823328401),(1971,1053962173465280650),(1972,132505043869801),(1973,9187564045425673085073),(1975,8634058125025498710151),(1977,38689869393186286123597850),(1978,34759827313132582266470429),(1979,2176950012070290743302),(1980,1121520016837288081),(1983,9187491980133442781341),(1984,1121520016233332893),(1985,7504788693721075031186426613301288),(1986,1675403390463221812),(1987,27179474962),(1989,15827824379233628250182),(1990,1085491220019650705),(1991,1013430876330533009),(1992,1121530462734917785),(1993,1121528812595183789),(1994,1121528812594897041),(1995,12765664862997775466522),(1997,75264561576132708304052391),(1998,9150638968851158327395),(1999,100615582834826),(2001,1639371844329496620),(2002,106115490029721),(2005,1121520016166199441),(2006,4722776346173823598621),(2009,9187564039927443488925),(2010,9150404801458388541468),(2011,1359918),(2012,401447),(2013,9187564019033635643561),(2016,1687696),(2017,1318510146635915144054923187011590),(2018,3320769749525998034962),(2021,1179695),(2025,38689426653311919024750614),(2026,136905372598441),(2027,1121528812259319953),(2029,1558304301049856011),(2030,11806492703664504242205),(2031,1121515068766724249),(2032,105562780467247),(2033,1080949679992610849),(2035,3408064),(2036,9150404794861318774800),(2038,8265136755452319170704),(2039,1080983767806246939),(2041,113262180384815),(2042,1053947876390813729),(2043,1425487),(2047,1121528813870317752),(2048,981902378725490711),(2050,1116998271174115361),(2051,1080983769819512859),(2053,7674750846159474008204),(2054,66498483964537087903039633),(2055,66196547657538609962229900),(2057,1008911879848329249),(2058,213860044914694),(2060,4722884429266077171738),(2061,1121529912375025817),(2063,8154420235271450837128),(2065,9150269686871960772624),(2066,75263491412736369298186390),(2069,111829881506892948957519927),(2070,132506856521917),(2073,14905261979072161218600),(2074,23878683293374124623527968),(2075,837755299107913761),(2076,108203104088588605979025455),(2077,126457662455855),(2078,11437733490063571353655),(2079,86446239810705904330080278),(2080,106115489800337),(2081,53175407539324712568250694166359908384),(2082,113262181335098),(2083,8855491099955487432747),(2084,968389381894357081),(2085,106115221364881),(2086,869293695404581009),(2087,1179727),(2088,837755302261776400),(2091,85772108308513),(2092,4722776342875020197913),(2094,1117012566838542363),(2095,9150422813660022513722),(2096,136349643186265),(2102,117657945514073),(2103,8892393606850322595992),(2104,1121502421430018193),(2109,9150548933144977547322),(2110,8117553800061904306330),(2113,981868291314892833),(2114,14630215707),(2115,14631256091),(2118,1058459725509836934),(2119,10469253145),(2120,114362498023471),(2124,8117553796212875042955),(2127,1013430323420274833),(2129,15503646766),(2130,842273747645841542),(2133,1117025214444388398),(2134,123159664599129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c2b58caf1249 0x2c6269869a8153 0x342209dcd970799 0x1c54504415f82be) (w 0x6ac6cb8a78869b 0x1a403e88c31be6 0x1f409d88c286cf 0x40b21b3c36700d2)) (q (w 0x19e21bdc3cb0942 0x230c5728ed31506 0x37cc034836700fa 0xd9e03e88c31c4e) (w 0xd9c0348ad903a5 0x245425784ec83a7 0x2b946f9805b00e2 0x21f4034807d1186))) (q (q (w 0x1a46f981d30366 0x2b6473781c883a7 0x1a46f981d30362 0x74e1b3807d1186) (w 0x104a1b3c07d0d3d 0xe461b3824f13ea 0x3d3c477815f12b5 0x36c0e98069056e)) (q (w 0xda41cd415f929a 0x6ac459889902be 0x93c4fa83910362 0x57e0348c7706ce) (w 0xeb215bc069078e 0x11e40bd83091cae 0x22cc09b894d1c5a 0x74c0af83cb0356)))) (q (q (q (w 0x8ac4778c7700d2 0x230c1b382b713ea 0x764532415f80fa 0x93c6d642b783a2) (w 0xd9c0e983cd0796 0x132c7ed439180d2 0xadc38386c71266 0x283c4ad8363051e)) (q (w 0xeb43ac8d890f3e 0x9040bd821502f2 0xc244a8822b11de 0x183c4a4869d0de6) (w 0x36c11782531bbe 0x93c1e383431132 0x1c5403e88c306ce 0x57c1c8894d00d2))) (q (q (w 0x395c5b342b783a6 0x23bc73c87911316 0xc2411789510456 0x377c4a4869d0c5a) (w 0xd0c44c80db04a6 0x230c1b3824f078e 0x74c4a6806900fa 0x8bc14b8932845f)) (q (w 0x8ac47782b7028a 0x57c1b3807d1186 0x330c16e81c8845f 0x74c3d183c70dfa) (w 0xd320afc06902be 0x230c1b382151cae 0xade4a680eb00fa 0x57a16ecfbb0681))))) (q (q (q (q (w 0xb741b3415f845e 0x8be0e9807d1186 0x93c1298e3b078d 0x57c1b381d300d2) (w 0x8bc382816085bb 0xb743d183c70a32 0x1a403e88c300b6 0x1fe4477434183a6)) (q (w 0xdcc0d588ff1166 0x1f446183c7079a 0x1a44928367042a 0x57c63b857f1132) (w 0x1d34015434d83a6 0x10943ad89330d36 0x21f42368d090e0e 0x6cc2f985f71166))) (q (q (w 0xf2c477817b0356 0x93c115825104a6 0xd3418489f50482 0x15fc23c844b1132) (w 0x230c63b894d156a 0x151c1b381d300fa 0xae034892502be 0x23bc09b89e91639)) (q (w 0xf1c4598373045e 0x25343d181a301d6 0xe4416e834102f6 0xd9c10a81d30056) (w 0x582015c069124a 0xb741cc87090f46 0xac2b58c770e0a 0x1a403e88c300b6)))) (q (q (q (w 0x722015c15f03a6 0x15cc6648899059e 0xd9c10a802b02be 0x1a416e87a3078e) (w 0xadc492416183a6 0xdcc11788ef02c2 0x1a416e87a3078e 0x586015895b03a6)) (q (w 0x5ec0d58f751165 0x93c11583cb11de 0x24941a6830913ea 0x58463b894d0ad6) (w 0x74c034807d1186 0xac4ad815f06ce 0x1e54034c7190057 0x326c413407d85e6))) (q (q (w 0x35fc3bb83e30f76 0x20342158d0d044a 0x3c220afc02b10ae 0x3f8c42841238246) (w 0xac47488fd0f82 0x83c0488f6482c3 0x427a0e9c56d14aa 0x83e50d865502f6)) (q (w 0x84c32b8211025d 0x8465ca88f0825f 0x5ec8098b9f1275 0xcf436b8f348427) (w 0x8be01583ba844b 0x217a120c02b1615 0x1662128c18b030e 0x11d215bc143085a)))))) (q (q (q (q (q (w 0xc2c64342cf827e 0x426216ec2010536 0x2d3a19ec4410b82 0xeac80c829b04c6) (w 0x1b544ad43418056 0xd9e363895a869b 0x1b621c8c60d12b5 0x1a9c36e43a58d4e)) (q (w 0xeb635386128757 0x13da1ddc02b0781 0xac42243c18d4e 0x104e01585ea8787) (w 0x1bba216c02b0dd9 0x138c4ad44678056 0x11d6273895a88d7 0x13d223fc6a709e1))) (q (q (w 0x1a9c27c44a18d4e 0x139e277895a89c7 0x1a42277c02b0d29 0xac34944f18056) (w 0x13de01585ec89eb 0x256a27cc6a70db5 0xacc4ad45178da6 0xef601583bc8567)) (q (w 0x278a28cc02b0d2d 0x1a9c54445858056 0x17b60158a6a8bd7 0x2be22f9c6a7157d) (w 0xac4d7460d8056 0x187e0158b428c27 0x2c02314c02b12fd 0xac400464f8056)))) (q (q (q (w 0x19e63538bdc8caf 0x1d0233ec02b1055 0xac4c146918056 0x1a5601588568d27) (w 0x26b234bc02b10a9 0xac42c469b8056 0x1af60158b408d73 0x30c2363c02b1655)) (q (w 0x1a9c20c46d38d4e 0x1b563538c088833 0x216a36cc6a71b55 0x1a9c5e146db8056) (w 0xe76015839c8dbb 0x261a376c6a71839 0x1a9c62a46ef8056 0x1bd60158c048de7))) (q (q (w 0x167a382c6a7185d 0xac4c6459f8d4e 0x1c263538b768e0f 0x256a388c02b1881) (w 0xac4c2471592ee 0x1cee3538ed68e33 0x2e2a3a0c6a71da1 0xac785474d8056)) (q (w 0x1e460158a908f1b 0x3e6a3d0c02b10a1 0xac0de47a38d4e 0x1eee0158d22837b) (w 0x26fa3fcc02b1a4d 0xac52848018056 0x205e0158d2a902b 0x376a31fc02b0c7d))))) (q (q (q (q (w 0xac4b6481f8056 0x20ae0158d489047 0x83241ac02b1aed 0xac704420d8d4e) (w 0x2146015898e908b 0x1a1a42ac02b1c1d 0x1a9c3b046878d4e 0x215e0158e1a8ec3)) (q (w 0x26423a1c74312b5 0x1a9c08f48598056 0x4460158110823f 0x1ba242dc6a71a15) (w 0x1a9c4a246e98d4e 0x29e01580a690bb 0x256a43fc6a71365 0xac4d840918122))) (q (q (w 0x23fe0158afa9143 0x16723e6c02b0f99 0x1a9c5de459d8d4e 0x105e3538416928b) (w 0x3dca4a6c02b1cb9 0xac50849538056 0x22ee35388ba92b3 0x28ca4b3cf4f12b5)) (q (w 0x1a9c751496d8056 0x25fe0158fdc92ef 0x33e24c1c02b2031 0xac82c49858056) (w 0x2136015884c930f 0x20ba04ac02b0129 0xac101482f8056 0x26360158fd28407)))) (q (q (q (w 0x2b3a4c7c02b1a19 0xac0c849918056 0x210601588408323 0x3b32193c02b064d) (w 0xdb44ad49a58056 0xabe157895a86db 0x3b3a08ac6a70229 0x1a9c75e49ad8d4e)) (q (w 0x8c60158230935f 0x256a1d3c6a7074d 0xac54542b18562 0x26ce3538ca09363) (w 0x17601586a700b9 0x5324dac02b1795 0x1a9c718414d8d4e 0x1946328895a937b))) (q (q (w 0x31aa4dfc02b1a61 0xac7d649d18056 0x27760158ab693ab 0x399a4efc02b1e65) (w 0x1a9c4ff49e18056 0x27a60158ad493c7 0x37524f9c02b1671 0x2244ad49f58056)) (q (w 0xc76015831c8113 0x361a067c6a7019d 0xac2e349ff8056 0xb4601582d08b8f) (w 0x256a169c02b05a5 0x1a9c15343ef87de 0x28267a1895a854f 0xaea22ec45d12b5))))))) (q (q (q (q (q (q (w 0x384c4ad42bb8d4e 0xe661cc895a9423 0x246601586a71231 0x19da2c6c02b0b19) (w 0xac33646778056 0x65e01581968cdb 0x92a509c02b1c49 0x20944ad424b8056)) (q (w 0x209e0158826904b 0x179a274c4e912b5 0xac44b45e78056 0xae015891a912f) (w 0x256a091c6a70245 0x74c4ad46a7a036 0x246e7f4886883a7 0x101a21dc43b1ec9))) (q (q (w 0x1cbc1bb835b0486 0x1ed4187830b05ce 0x1f04474435b8e7e 0x3dc2b986388f83) (w 0x18e619b875f109e 0x23d21e0ce730781 0x24fa0a4c8f90292 0x283c34b484fa0c2)) (q (w 0x336c4ac495b8b32 0x288614d8612943f 0x28ce35c86051e51 0x290645b890b121a) (w 0x20844c88edf0cbd 0x153c4984a498d72 0x22dc5244a51924e 0x2962524c2150cde)))) (q (q (q (w 0x1402d826f1a22 0x29ae302894894b7 0x3a4435c88210cbe 0x8543378a490e1e) (w 0x19bc10a86651482 0x22ee45d8b509483 0x29063328a4112a1 0x19941298a0d0475)) (q (w 0x9bc184903c9493 0x29e6332895094ef 0xd72542c0bf02d9 0x1e5439f8d4b171a) (w 0xa6c78e8068950f 0x26dc47788d912ba 0xa6c5438068936f 0x23bc46c89030752))) (q (q (w 0x1c5c13781cb136e 0x290410a86831492 0x8ee33282530476 0x5b21d4c3131a95) (w 0x2f546b449b78196 0x2a1e2b685f89493 0x370434d87ef15ad 0x2a1c1a480cc9513)) (q (w 0x1c3c52483a51512 0x21444ae40cd9186 0x211477085f90a8e 0xce40bd8b090116) (w 0x3341e383cb0612 0x1ae43ff88210cc2 0x191c45b8c3d0d36 0x34cc3138d8f0c5a))))) (q (q (q (q (w 0x85433785e103e6 0x1453c8a41075a 0xda438780490012 0xf54583823506d6) (w 0x8ec341868508c6 0x6d2066c2530cca 0x300c02d80490116 0x2c1c23185f91e4a)) (q (w 0x29041d680cd1662 0x1a141ea80050d06 0x48a0f9c66504a6 0x7cc1948d290236) (w 0xdac1b485f91806 0x1a1423183d5160e 0xeb40668b31187a 0x199411d86831482))) (q (q (w 0x22dc544411b84a6 0x8ec08d870f0247 0x188c848411b8cca 0xbfc4618a590116) (w 0x5b406282d70072 0x3345988c3d0236 0x1a1434183d108c6 0xda41b58235160e)) (q (w 0x1402680490476 0x290433283ad04a6 0x1c3c5be8914809b 0x19bc35c88210cc2) (w 0x13411f8a79042a 0x13645b82530cca 0x19bc4a889911229 0x13443328e91042a)))) (q (q (q (w 0x13414b8933009a 0xdb43078650809b 0x1a142528c82818b 0x33602682530cca) (w 0x46e45587071151 0x7ce473870711c9 0x199412980cd0d05 0x378c16589b4819b)) (q (w 0x8ee034873f052a 0x2d9a129c1b108f1 0xbdc27a43298c5e 0x40e446242f789de) (w 0x3ada1b6c8e711ca 0x40e446344638932 0x22aa27ac8f911f6 0xa6c4ef46278306))) (q (q (w 0x199603a83e48c8f 0x1a0e65787df0d29 0x50c342c0411f2d 0x183420088bf0e4e) (w 0x1a0c07180e91a3e 0x21a4c8c69b0fde 0x6a479d416382c6 0x6ac7198a569483)) (q (w 0x17142548e349493 0x17160d58a4919e2 0x279a524cd570bf5 0x2424f3c1ab1e1a) (w 0x15b42fd4a798b7a 0x2a2636a88ba950f 0x1b42545cbe717bd 0x1cdc41d881b05ca)))))) (q (q (q (q (q (w 0xb96185830f0ece 0x407a3b3ca031545 0x20ee28f8129164e 0x66177801905d9) (w 0x722546c54f0465 0x60c4934a9185ae 0x129459b4a97914a 0x133c2848710956f)) (q (w 0x1edc269801a8a13 0x10242da401b917e 0x2afe287847e9573 0x11fa444c29b1111) (w 0xddc7c14ac98a22 0x40e26981029597 0x1bba567cbb71271 0xc4c1de4ad388e6))) (q (q (w 0x2b5e5c8869a95ab 0x379a572c3d50749 0x240a05ac8df016a 0x1ec24f45db8bb6) (w 0x514415449f80de 0x2bc6184823091bf 0x18257bc1cb1c6d 0x153c3474af99a5e)) (q (w 0x3ec1534afb8626 0x2c1e23187189603 0x13ba07dc0fb0dd1 0x2222277c49d0512) (w 0xf2a374c30906e6 0x6a43f848898716 0x19543de8b1e8fe3 0x134438784e29613)))) (q (q (q (w 0x264e4c985309617 0x2c6e5668ca70299 0x1fa2592c9a108f9 0x219c1d787e9828a) (w 0xc641dd4b2b90de 0x1dc3d88a6904be 0x1a4418e866d131e 0x2cac43a84d10c0a)) (q (w 0x21cc220844310de 0x109445b885f0016 0x16c7f084cb00de 0x9442aa88988633) (w 0x53457f845c863b 0x21ec19089dc88bb 0x13441b88373135e 0x1bc17c885f1656))) (q (q (w 0x13c75d845d05f6 0xc64490844100a2 0xc7421284cb116e 0x3dc242848300b6) (w 0x34c055853519aa 0xc663f48a3c85f7 0x2c2aac05104d9 0x230c055853519aa)) (q (w 0x2a17dc48505f6 0x1fa6055853519aa 0x24864748bb711b5 0x2b340538acf11ed) (w 0x117446184b50a26 0x12c44d084b3095a 0x16c45b848304e2 0xc2407b853519aa))))) (q (q (q (q (w 0x1443f482fb05f2 0x96a3f4c4850fd2 0x14c37f90070c5a 0x20dc359879910b2) (w 0x1a4434a86c7105a 0x117417f88c3051e 0x132c06988b704e2 0x121c29a8cd500b6)) (q (w 0x172029c51308d6 0x24f449c89350c5e 0x72c5ba86ff014e 0x96c58d820c84b7) (w 0x14d466a88b700a6 0x12d423583ad0a26 0x12c44d084b3095a 0x1fa407b805b0906))) (q (q (w 0x144221844105f6 0x14d466a800b090a 0x12c470240538156 0x1a543ef852d04fe) (w 0x29cc4928d2f1186 0x34c45b80ff003e 0x3e7c02980ab0996 0x154574816881ff)) (q (w 0x16c5b7817b1376 0x12c027816880ab 0x5ec2fd8054809f 0x33f46ca84f30a2a) (w 0x155407f40559372 0x96e0d2804e82d3 0x2384452821f0935 0x283c2cc88f51256)))) (q (q (q (w 0x27dc2ba87590f3e 0x6840378b2a85f7 0x5a446182fb009e 0x34c45b84250886) (w 0x3a8402a805b0996 0x2c2c27985151b2a 0x1214055805301fe 0x2b5a029c0ff1372)) (q (w 0x3fe2658055916e 0x14e4069892507b2 0x684644405380a6 0x31f448d895882d3) (w 0x12c42438e4d00de 0x22dc348882d095e 0x4140128c9885f7 0x21d2221c0530156))) (q (q (w 0x117643288732072 0x111a24dd0ad12b9 0x940028485100a 0xf542718053020a) (w 0x96055844309e6 0x94235853903d1 0x3d4846848483d3 0x110e01285390156)) (q (w 0x1b1a256c1e91ddd 0x34c271c8b7210e 0x36f40f485c30aab 0x14c22180fd095a) (w 0x2ac78741e98156 0x1c342aa4443804a 0x237c1b98046895b 0x35bc82b817b06a2)))))))) (q (q (q (q (q (q (q (w 0x15544448ca28aab 0x12d40bd851520ae 0x236405585110886 0x14e433c84ad00a6) (w 0x155601281e90a6a 0xe2c0b5813112b5 0x203c3d285988b87 0x11c4718373028a)) (q (w 0x1554493893b0b86 0x110c25a8485084a 0x22dc256817b11b2 0x145402980ab0996) (w 0x14e40f486790a22 0x14e453f80250a6a 0x9429c8a81004a 0x9429c8484808f))) (q (q (w 0x14e47b341e98b46 0x12b601281e90887 0x164a2aac4d504e1 0xc6446245c398ce) (w 0x13541364759919a 0x23d418987b28f4b 0x1a218cc3191262 0xc645cc88db073e)) (q (w 0x34fc0fc43198eb2 0x8c242805104da 0x11c1d680531a3a 0x8e01285350a72) (w 0x7e61d7816913ed 0x1322027c04f0909 0x15d454b85950682 0x7e40bd88d9009e)))) (q (q (q (w 0x1cf43f78ae9116e 0x3f42aa88c30d36 0x132c06988b7000a 0x19e428885150156) (w 0x8c0f485350a72 0x7e60298047004a 0x7e402384430049 0xd1c33c41f983d2)) (q (w 0x7a401285350a72 0x37042e14347808e 0x1fbc0bd804f152e 0x25b21cfc8b70d36) (w 0x132645b8dc11352 0xbc431686ff1235 0x2ec422e81130346 0x13240b4804f116a))) (q (q (w 0xe7c363813100de 0x1a434a8795101a 0x1451a80fd1186 0x8c69d81f9068e) (w 0x26f41d685150a22 0x132c06988b70cf2 0x14e429a80530156 0x8e023802503d2)) (q (w 0x1e94461404f89a2 0x22dc34d873d075e 0x13c241846b1342 0x8c02381e901a6) (w 0x3bba027c0250a72 0x7a44d081f98f4a 0x14e4011846b008e 0x402c1eb4347804a))))) (q (q (q (q (w 0x7e4592843d0096 0x11ac02381e9068e 0x3f401285390046 0x13c0bd80ab000a) (w 0x11c221402380a6 0x8e012802303d2 0x11e27081590b35 0x13e242866b04e1)) (q (w 0x22820f4cd591a75 0x22dc7268c7d04a2 0x7e625784b1090e 0x295c386817b0055) (w 0x1ec441681f90bf6 0x230c0f48b570d22 0x144c66880f5009e 0x12c40ac84af1926))) (q (q (w 0x120c242899d0952 0x22dc66984ad1502 0x14e429a805301a6 0x562027c023004a) (w 0x6c435d85ff0a22 0xeb469f82fa83d3 0x17ec0bd8a7f1186 0x140ac846b0a22)) (q (w 0x3f40f485390906 0x2ac029804f000a 0x7e601285350046 0x17ea138c6c50049) (w 0x11ac28889af0226 0x7e4138815909c2 0x3f401180250a6a 0x2ac029804f000a)))) (q (q (q (w 0x195412d848483f3 0x1d7c51a831884b7 0x1aec12d85fb0226 0x56464985150a26) (w 0x109402884a90962 0x7e424280470906 0x8c027800501fa 0x14c01285350a72)) (q (w 0x2ac26580d3116e 0x13cc25082968047 0x14dc2b3899a804b 0x13e011853a808f) (w 0x146402860f06cd 0x14e1c98f030799 0x16c0028f4901f9 0x44e24d84668157))) (q (q (w 0x1ada0fcc1ab15bd 0x365c0e4425b81be 0x7da138cad9079a 0xbee02d8ddd0e2e) (w 0x13f404f8bad09bd 0x1e41ef898d15ae 0x43a04fc6c7007a 0xc66229810d1c8e)) (q (w 0x25621a3c5331abd 0x2e7c138436785d2 0x2e4c0118d3884e3 0xe7e6408c250727) (w 0xe4a21ec24519ad 0x267461244438ad6 0x1de222ec39307e6 0x25844f744ad86f2)))))) (q (q (q (q (q (w 0x158c4cd44c98726 0xfea26fc3f30726 0x35475743fb8a66 0x13f609f8be289e7) (w 0x1a8229acdcf16b1 0x25941de45379bca 0x62c4ac453982f2 0xf6462645558512)) (q (w 0x23a2b1c6190d66 0x309438044218842 0x286c26182508b2b 0x3b0c296459b896a) (w 0x16bc1db8b068b87 0xede14182870706 0x1ade2d685ab16c1 0xf641f986571249))) (q (q (w 0x1bfe07c8ef08d8b 0x61449f84c310f9 0x304a3acd08f0312 0x17e02f86910f62) (w 0x1de64878b69176d 0xbb47aa82c10e5d 0x9dc130807305e2 0x17c5d4873904e6)) (q (w 0x2e8c4aa88d50d2a 0x34c4cc405f8762 0x4fc00b8bce8fd3 0x1b1c56b854d007a) (w 0x119a450c4d30d06 0x2fbc3dc48a58c5e 0x2bf42c98599007a 0x164e26985530a96)))) (q (q (q (w 0x277238ec54f0e39 0x1a6a46fc8b715e2 0x22dc034493b916e 0x1a4645b869080d3) (w 0x2a8a4adc5510785 0x259645b88f70642 0x237a4b6c8b70ddd 0x3d5445f499b826e)) (q (w 0x18342468075133b 0x209a377c8b70dde 0x22dc2f288bf0806 0xbbc4fd81788bcb) (w 0x341455049b9916e 0x23f43e089dc93df 0x97c31f49fb916e 0x22dc3e088e902c2))) (q (q (w 0x90c100857094e7 0x18fc4fd8161052a 0x1f0447486c70e9a 0x58645b88fd1fc6) (w 0x390a2b8c8b70c25 0x2b4c4d2461380c6 0x35cc0b047c1916e 0x22dc67b87f882c3)) (q (w 0x29fe2de86ba93f7 0x1c62540c6051295 0x77424483df17de 0x1ccc39a87731a86) (w 0x1b1c0a080790f82 0x22dc34d87d100f6 0x15f62be8cf08d37 0x254a306c8b70c19))))) (q (q (q (q (w 0x15f41914953916e 0x344a2bec1a51492 0xa6c4dc40c18182 0x289254bc8e9200e) (w 0x22dc3634a2587b2 0x104c16186b68d8f 0x10044b887fb085a 0x18a4596875b0eae)) (q (w 0x22dc07587bf0bbe 0x235447e8ba3031e 0x102435b4aa392aa 0x10b423384130586) (w 0x1d6c3ab89710ff6 0x22dc0bc86291372 0x1d6e078853e8d6f 0xeea132c8b704c9))) (q (q (w 0x22dc20343bb916e 0x5e645b8178880f 0xbc2177c8b705dd 0x22dc1de42f1916e) (w 0x270645b89c0877b 0xbca176c8b705d9 0x22dc57942f3916e 0x187e45b861e959f)) (q (w 0x19f2314c8b70c51 0x22dc349467d916e 0x1a5645b86948d27 0x1ae234bc8b70d2d) (w 0x22dc36d46b9916e 0x1c1e45b87068db7 0x1c62388c8b70e21 0x22dc5ed4719916e)))) (q (q (q (w 0x2b5e45b8d2c95a7 0x1eea3d0c8b70f41 0x22dc3fc47bb916e 0x205e45b88168ff3) (w 0x1c9241ac8b71069 0x22dc1194725916e 0x214645b88508467 0x1a3a390c8b70e41)) (q (w 0x22dc4cf468f916e 0x23fe45b88fe933f 0x27da3e6c8b70f99 0x22dc77549f7916e) (w 0x256645b895895d3 0x252578c8b71f85 0x22dc4174095916e 0x1c7e45b871e905f))) (q (q (w 0x2632101c8b70405 0x22dc81a498d916e 0x2bfe45b904295e7 0x21024c7c8b7131d) (w 0x22dc4d24841916e 0x8c645b8230934b 0x1724d8c8b71361 0x22dc4da405d916e)) (q (w 0x26fe45b89be936b 0x27724e8c8b713a1 0x22dc4f049dd916e 0x27a645b89e893c3) (w 0x37a2072c8b701c9 0x22dc1814b07916e 0x171e45b85c68607 0xb4a585c8b7176d))))))) (q (q (q (q (q (q (w 0x22dc12042d3916e 0x246645b89188483 0x19da2c6c8b70b19 0x22dc3364677916e) (w 0x65e45b81968cdb 0xaa2f3c8b70bcd 0x22dc44b402b916e 0x92e45b824a912f)) (q (w 0x57a1adc8b706b5 0x22dc419415f916e 0x1ece45b87b29067 0x284a413c8b7104d) (w 0x22dc1174a13916e 0x46e45b811a845f 0x2bea50fc8b7143d 0x22dc56a4afb916e))) (q (q (w 0x2a3645b8a8c95ab 0x1a0a510c8b71441 0x22dc5194683916e 0x7ce45b81f29467) (w 0x8ea03ec8b700f9 0x22dc00c423b916e 0x264645b89908033 0x2482284c8b70a11)) (q (w 0x22dc12d4921916e 0x27e45b809e84b7 0x14e21b3c8b706cd 0x22dc2aa4539916e) (w 0x1d9e45b87668aab 0x1de21dbc8b7076d 0x22dc02f4779916e 0x228645b88a080bf)))) (q (q (q (w 0x3c5a055c0090155 0x16c3f548b780b6 0x2c6e7d98f628fd7 0xfba0c8c1830321) (w 0x16c4f843ef895e 0x1f361a887cc93e3 0x2c961c989b31641 0x32b2595c0131735)) (q (w 0xcf2598ca0d099a 0x249424d83d90146 0x18ac5fd8d551676 0x1fe445981cb029a) (w 0x1f8c481827b134e 0xa5c02d821f1276 0x25442208a0d1186 0x21f45988297075a))) (q (q (w 0x1ca2051c70f099a 0x53622080050a4a 0x26ec13dce690ca9 0x24f44b2888c934f) (w 0x151c61285670786 0x1b1c6ba88e28acf 0xc2455682ba92cb 0x25742d383bd0b92)) (q (w 0x18438c85a91206 0x1a43da805b000a 0x159c29f80d312ca 0x24ec03487ff0f6a) (w 0x64c02d85db09c2 0x29f425284e1067a 0x16c59d8481090e 0x249455584cd052e))))) (q (q (q (q (w 0x1c3c22080a3029a 0x1e8448140a38e16 0x28c6a08a72829b 0x176c55688c30262) (w 0x1c2c47d419380b6 0x64c46d805b13fe 0x16c2ed8aad1186 0x64e02d81e70262)) (q (w 0x176c15dcd411205 0x4dc31f456780b6 0x72c08d81f30b93 0x9b41ec821504de) (w 0x1c2c2208485141a 0x274447e411b852e 0x28c08d88c30ace 0x46e02d85db03e2))) (q (q (w 0x176c0f882bb12ad 0xaee05188c300b6 0x159e22080050e51 0x34c0ca885912c9) (w 0x159c27085a7154e 0x28341eb8441000a 0xaec4b7802d12c6 0x11040c981f10236)) (q (w 0x216449f411b8146 0xd1c2708f5d0de6 0x8c42d81ed0ace 0x12144b1833d0b82) (w 0x28c14b8441000a 0x349419e41938236 0x8c08f41958882 0x159c14b8005032a)))) (q (q (q (w 0x11ec6fe8624832b 0x1f4a15dc3ed184e 0x1fe42be8251105e 0x230c4318a4f1206) (w 0x5a47014251890e 0x14ac37c82511482 0x121424083d90c46 0x216c28a850f0396)) (q (w 0x132c01184a10bd6 0x1f8c15d833d0b82 0xeb443f89571276 0x110400489250e16) (w 0x6540a7829700b6 0x2a84051811b0326 0x110408d8193032a 0x70c0fb40a38e1e))) (q (q (w 0x56427085a68237 0x110424089631582 0xf1c38c87668327 0x21c1cd85a902f6) (w 0x1384527833d0b4e 0x124240848712c6 0x71410487090416 0x296403487b503ee)) (q (w 0x8b4242826f1c7e 0x1c2c0c9800504da 0x2a8451a8aad052e 0x2b4a043c0a30882) (w 0x24fc48188330fc2 0x3441e3812b0bb6 0x34603487b50736 0x240c46c83a912b9)))))) (q (q (q (q (q (w 0x656034879503e6 0x25a414d870711a5 0x68c1b983c306ba 0x6541e383cd127e) (w 0x8c1a38c4b01a2 0xf5c4d084610b4e 0x1a43ff873f010e 0x71452c87091276)) (q (w 0x38fc105820903e6 0x64c13781cb03ee 0x1c2c1368215045a 0x240028aad052e) (w 0x121c24283d912c6 0x11045508a350902 0x1d743df40878146 0x2c9c09440d181d6))) (q (q (w 0x42e28785150216 0x24ec39e87bf11b1 0xe6a0cac9250327 0x70e1e58ad904e2) (w 0x1c3c0bd81c59cde 0x351401285a683ef 0x11042408009149e 0x26c2012caad010e)) (q (w 0x944fe81c3035a 0x1c3c2408487127e 0x7de0fb80870882 0x1aec2d388cb01fd) (w 0xf644b181f71582 0x24942208aad090a 0x296207fc0a3010e 0x9bc4fe81f79c7e)))) (q (q (q (w 0x1c2c24280a301fe 0x7dc13740ff8882 0x110438580a3090a 0x258483e41f793fa) (w 0x3cac8078a7a8413 0x22544d2420b82f6 0x170406581691196 0x21409440cb924a)) (q (w 0x4140dc80c90256 0x176c48189dd0612 0x2684104820b0196 0x12041ec8963005a) (w 0x28c71f80ff0e1e 0x9bc58c81e5090a 0x1404387290012 0x1104556826d0092))) (q (q (w 0x21607580548093 0x2b042d384cb11b2 0x2ab40fb8049004a 0x258c1ec8087124a) (w 0x960518441090a 0x37e438c40499dde 0x2b042408487127e 0x11042d3833d0b52)) (q (w 0x24940758530810f 0x12041ec89a109c2 0x236449d87e3090a 0x132c02480a30882) (w 0x21e2208963010e 0x16f44f685bb1611 0x32e33089408193 0x21d45d8870710e5))))) (q (q (q (q (w 0x12141ec829700de 0x1c2c0518441099a 0x219a07fc0251186 0x1bc45a88750c8e) (w 0x19c421941059186 0x1cd46f6898f0f96 0x234c46a8ee9118a 0x207407580e31b66)) (q (w 0x28c46c41298d2e 0x18c474e870682d3 0x23941b681d50e6a 0x253a0dcc64711d2) (w 0x10fc76a8d4d13b6 0xc241b988fb15ae 0x20ac1bc811904be 0x7544c18d4b0536))) (q (q (w 0x250447388ab1122 0x5a407080db0372 0x34c0098129124a 0x1df43ca873f101a) (w 0xa5c03486950d8e 0xec2c5846f0092 0x94461814f0262 0x21c0a9870b01fe)) (q (w 0xa7417940498146 0x1dc0ea81b90233 0x1e541a088e511ce 0x5d434a880d00d2) (w 0x236414b85670a4a 0x11bc38580ff0092 0x9446180a30076 0x12604381530262)))) (q (q (q (w 0x219c0c184b111c5 0x4c41a0806f113a 0x230c0a7848102a6 0x249446c80eb004a) (w 0x21c22080491542 0x1a5a012c2970146 0x4c40c940ff94de 0x1245508925004a)) (q (w 0x9605180870882 0x16d2024c98512a1 0x25e45f7854d0a92 0x1fec35c87cf0e32) (w 0xa743dc40878d22 0x35fa051c2ef0bda 0x10ac742865d048e 0x53e0f68e108253))) (q (q (w 0x54e5b3898b0d71 0x15c449d86a90541 0x5a618b80df13c2 0x64e20084531d85) (w 0xc4c21686a905dd 0x269403a83da8373 0x135c26785470896 0x151c3e041ed922a)) (q (w 0x24ea0fbc187122a 0x7b429682098fc6 0x22640fb893f156a 0x63c3e041ed8a8e) (w 0x24540f6857f127e 0xb242fe41ed8a8e 0x82e2378a1903ef 0x1d34100824318e5))))))))) (q (q (q (q (q (q (q (q (w 0x1e844ee866d13aa 0x10940d488b30bb6 0x23bc1718b3b0416 0x134484389330d12) (w 0x240c4608899030e 0x314c54e420b80b6 0x2cec241884707fe 0x245450c8d2f191e)) (q (w 0x62c51e807101a6 0x1344477805b1206 0x24ec39e89330d12 0x15ac5dc895c845b) (w 0x301c2a385f70ada 0x91e3448091104a 0x2492116c8050459 0x187410582471cbe))) (q (q (w 0x9bc35181cb0c5a 0x1a4435c84c11316 0x16c481822d10fa 0x91e222822d9292) (w 0x230c123820b1f95 0x444498420b845a 0x91e06e885e845b 0x23744728ef514a5)) (q (w 0xbf41af425191c2 0x30847e24271877a 0x29ca150ca5307be 0x3cf444942bb9ae6) (w 0x396c0c781871272 0x1b1a17ec8fd1fc6 0x2492173c74d05ce 0x2cb4069833d9332)))) (q (q (q (w 0x401c474829b152e 0xdb601f8764868f 0xa6c3a6898306ee 0x142a1d4c30b061e) (w 0xf0c205800f0b5a 0x1ffc087810d0826 0x26e401e87930e9e 0x102e06d818905de)) (q (w 0xf0c00781430631 0x1ffc08781790826 0x36c0c4874f0e7a 0x16b4354864e801f) (w 0x1c9c1e782a50286 0x2dc3a387490f06 0x103c00880970a1a 0xb0c0c4810f021a))) (q (q (w 0x10240518b0e8023 0xf0c0a180150b5a 0x1d5c40181790826 0xb0c008874b0ea2) (w 0x1e4c3d3846705e2 0x36c205800f1092 0x23ea007c5610312 0xc5c44340119576)) (q (w 0x2afc05940979226 0x2de2d489528147 0x2bf2086c24b1465 0xb3c33e854d0a92) (w 0x1f8c1ef86db09a6 0x9ba087c93b0fde 0x9ba08dc23f0236 0xa9602d88af1b4a))))) (q (q (q (q (w 0x256218cc4ab11a9 0x103477b43c38612 0x101c1dd8813058a 0x2db21e7c7b10ff6) (w 0x317a204ce07184a 0x3ffa205c643082e 0x1022206ce07184a 0x2672206c40d05b2)) (q (w 0x103e3ff80750ba6 0x1b1a1b3cfb906cd 0x1d416984f309fa 0x23d40a288da8827) (w 0x281c2ac860c882f 0x1bbc2ac8a06885b 0x3192220c0751eaa 0x271c1ba837703fa))) (q (q (w 0x230a225cad51752 0x75417644619e0e 0x20ac2bc85708943 0x124c74d44ab8536) (w 0x874533449382f6 0xc5c119421d842e 0xd7c505863e8467 0x2882266c0690e7e)) (q (w 0x188c13444d781a6 0x147428886f90a76 0x140c52a819b1d0e 0x93c12a856b1e5e) (w 0xf2c16a839b13e2 0x343a127c4c3115e 0x3e1c0e0413b8276 0x1f66a9807c84ab)))) (q (q (q (w 0x1f1a134c7591131 0x1b5453c439b8e56 0x17fc2e284fd99e2 0x142e2b685fb0b7a) (w 0x142c459817f10f9 0x306a286c17b04d2 0x41e02d81071b76 0x17fc25b8e1f1e1d)) (q (w 0xd047f9450f8ada 0x230c2878ba68683 0x3b4c08385750682 0x2954743843b03a6) (w 0x34c4bd8adf157a 0x14747c8812f096e 0x13042fd8dcf0a3e 0x41e78a856d0bfe))) (q (q (w 0x23640bd82690a1a 0x9a42868f3d00b6 0x3d4055800a825f 0x2ac0b181248157) (w 0x10fc019833f1756 0x9a2019c17b04d2 0xce0198d0f2082 0xce019812f1bf1)) (q (w 0x2ae49c81831159 0x11e4cc80470725 0x3d649f818d10f9 0x4b42a180211cb1) (w 0x4bc01980f4824b 0x3d673589348067 0x24fa096c4c30639 0x58e019812f9a42)))))) (q (q (q (q (q (w 0x58c2de817b150d 0x4b60b18033025a 0x58c0968033041d 0x74e2a38392825b) (w 0x2ac452484fd0bf5 0x12de76d882a8683 0x2dba27ec1811139 0x2dba286c0330986)) (q (w 0x2b7c263450f8066 0x273c2b6817b0a2b 0x20ac1da8a208a3f 0x152404885fa8a93) (w 0x219c0a2851f01a6 0x4b46cf817b0316 0xc7432a8c590ada 0x2d1c1fe80330a1a))) (q (q (w 0x1452096c0330a1a 0x4b446c80f7139e 0xc7432a856d18b2 0x4bc019817b0a1a) (w 0x145c028412d8066 0xc742be865480a3 0xcc09681630962 0x2a7c1f5804e825b)) (q (w 0xfae30b8900809f 0x9a4096817b17ad 0x4032096c033025e 0x25ec29f83d7015e) (w 0x2362057c0f10172 0x59c37640f19056 0x3dc5f683370e02 0x9a6019890282cf)))) (q (q (q (w 0x2b7c287870f0681 0x5ec2cd856d0bfe 0x9a40b1812d0066 0x4b60c5891a8067) (w 0x337a0b1c3411c69 0x9a60028c9f07ee 0x14e561817b00a5 0x2b0c029817b0789)) (q (w 0xd0419c904c8683 0x14e5618053087e 0x14e02981891121 0x189c029818d10e9) (w 0x1b1c60788fe80a7 0x4444a684408683 0x4421fbc6910ff6 0x1edc1f4443f81d6))) (q (q (w 0x1e467543e9940e 0x143e72b82f28a1b 0xbba28ac0690f2a 0x4fc363451f8f2a) (w 0x5400b87068ac3 0x10c022898e8acf 0x11614d82f28087 0x99610081ff04c9)) (q (w 0x8b2115c22b1185 0x23d2116c55701ba 0x24c22cdc41712a6 0xddc57445ad995e) (w 0x16161bb85848b83 0x230a183c3071185 0x6e429645eb9506 0x6e64b887390fbe))))) (q (q (q (q (w 0x17b667a89911f15 0x170a30bcfb91c6d 0x100400b803d08a6 0x2694363860d0fc6) (w 0x1a0c48c89271276 0x18340c9896c8b87 0x14b4363803d002e 0x2424297893b0fc6)) (q (w 0x64e49d898d0fc6 0x64c48587c11269 0x1744200801a8327 0x24ec306896d0fc6) (w 0x14be3418d608037 0x2f42313c48712d9 0x1f3c5f7848d0cca 0x18344b680e90fbe))) (q (q (w 0xf7c4c686950d72 0x193e3998772891b 0x25cc493466183ba 0x205c67f8f968ccb) (w 0xb72354c93b0fde 0x1bb673c82dd8766 0x7743b880750e55 0xa6c73c82f3062a)) (q (w 0x16b218ac0690f2a 0x1f7c65487df0372 0x1be643f8e9e8b5b 0x18b423389811a95) (w 0x1d1e3218efe8e13 0x10da022c0eb0089 0x32c424883df17de 0x17b62a785ec886f)))) (q (q (q (w 0x350a3a4c0e90e69 0x6c45088171656 0x3ac24688c88e97 0x242c39089428ea3) (w 0x1c4636487108eb3 0x1ee20c9c7510325 0x2fbc610842f00f2 0x32c41ef895f086e)) (q (w 0x1d4624c896c886f 0x72c5198a1d02a5 0x3234477475d842a 0x18023b2c93311b2) (w 0x1542a38171016e 0x24ec3f1817b0ba2 0x151c34140b789a6 0x1806678860082e3))) (q (q (w 0x233c6d186850e95 0x1992342c93b0fde 0x1a1407587bf1142 0x1a16492893b0e7a) (w 0x20d23b3cdc10e31 0xc4c35b47838a9e 0x52c60046b781d6 0x52e27382b301de)) (q (w 0x101c1de82891235 0x1e9e7af801889cf 0x1ede30587351011 0x23323dcc64d19e1) (w 0x1f4e462889b0322 0x11c638c84710b2d 0x27723e9c7d3119d 0x11023efc3090bb6))))))) (q (q (q (q (q (q (w 0x253447688c50ba6 0x1792220c93b0ffe 0x112a2f2c6ef1eaa 0x103c46c444b8536) (w 0x24ec363847112ba 0x283c843893f081f 0x238a238ca0d1fce 0x11c47fb44418882)) (q (w 0x2492238c933025e 0x11e2401c8670986 0x2362409c8d918b2 0x44440985db096e) (w 0x23bc03d88c3141a 0x151c2eb481388e2 0x17fc50787e30b52 0x13047f3893b0bfa))) (q (q (w 0x5ec0198925134e 0x1372409c4711026 0x13fc00187d90eca 0x10ac57a85d90cda) (w 0x1e44618a0d12a2 0x1d4477814500f6 0x3f9c49d8a0f0e7a 0x33c2409c813100a)) (q (w 0x13042fe85ff18ae 0x204c0bd89a716de 0x6a4325447188e2 0x11c4499464b8982) (w 0x38c21a8f9688e3 0x1dc4cc892512a6 0x4443f780d300e6 0x120221ac1451276)))) (q (q (q (w 0x3e5c212874b1a6e 0x1cc0378999124a 0x3f9c0888a0f01a6 0x1112409c1450c2a) (w 0x204c477482f941a 0x20bc2388a0d1186 0x219c46088829027 0x23b40378b831067)) (q (w 0x230c21a893b0fc6 0x1fd449284d3141a 0x20bc23886591026 0x74e0e989248feb) (w 0x4423fac7f50791 0x212647788138fd2 0x212442dc7651249 0x1fd449d873d122a))) (q (q (w 0x1f7424147f588e2 0x1c7c1bb90328fbb 0x80e39387330406 0xa8e1518f870f0d) (w 0x264151471f8582 0x27fc08882a38582 0x11c448a42c193be 0x19b438f89fe8f0f)) (q (w 0x1204212814513be 0xb8c037887d0966 0x23bc50688c312a2 0x1c7e3fa8787100a) (w 0x2c840698629127d 0x28542438a7d08d6 0x137c0a283930a8e 0x11ae3c387f511de))))) (q (q (q (q (w 0x14e62ba85db0a71 0x126c49f86b711b1 0x240c35bc14512ba 0x14e462c88989093) (w 0x1d5c18980eb1b06 0x240c4ae876511b2 0x23bc38f89251092 0x18a229cc7f508d6)) (q (w 0x240447b80eb0a9e 0x121c25786b7118e 0x249447781450a72 0x1c7c3c387f508d6) (w 0x151c0e5870888d7 0x14e61c98d3b18c2 0x842235c46b1265 0x8463898a3918b2))) (q (q (w 0x4bc25988c115a1 0xcc4d384710422 0x428a108c46b02f6 0x3d54397446b80f6) (w 0xdd401f828708e3 0x1af4579811106ee 0x235c4aa829b0e9a 0x15743774629828a)) (q (w 0xa1c57843f787ee 0x1c2610889568d6f 0xddc46c86b71751 0x1c2403a807901e2) (w 0x20bc47781450c52 0x69454340f18422 0x24cc07889148c53 0xa2424e89c081e3)))) (q (q (q (w 0x56c82f80948d6f 0x228449280471106 0x1cf43a7846f0c2a 0x5dc03487b51276) (w 0x1d2c49240958286 0x230c06980731332 0x25450686c70e27 0x199a04ac46f0c2a)) (q (w 0x238a38fc5470726 0x1bc8514095812a 0x19a4515474f90ce 0x19a601686f9075a) (w 0x230c58588c102b5 0x254474874f0cd2 0x256078821111c2 0x18540888a0d0e25))) (q (q (w 0x2ba20adc14508de 0xc6c1bb8669843e 0x26ac360827d086a 0x28343da877d1186) (w 0xb8c237861500d2 0x6a60d48c96886b 0x2544ab843512b9 0x256499821101e2)) (q (w 0x84446a8ba3068d 0x238a1a3c09501e2 0x10d64768b990d1e 0x1a141c985471026) (w 0x254078846f0c2a 0x1c7c21a4713868e 0xc4c0e9868e886b 0x24b449388cd15f6)))))) (q (q (q (q (q (w 0x3c410887131262 0x16a40d441d3812a 0x3ac0688cb50aea 0x10941ec892509a6) (w 0x12c4016848309be 0x23145cc855510ce 0x3c404a81d3068e 0x249464688d881a3)) (q (w 0x6a603489a309be 0x74c04a80f101a2 0xf6c02a40959266 0x180c308850901a6) (w 0x34601989250df2 0x1522078c18f08c2 0x3c446c81d381d6 0xb3c2cc82b7084e))) (q (q (w 0x254c3f187ef14de 0x1994269893b1fce 0x84451c8bbf08d2 0x254019818f124a) (w 0xadc0688ff681e3 0x29bc3f18b47059e 0x1fbc2cc844f1fce 0x24944a984d31276)) (q (w 0xfaa068c1450066 0x405215bd0051e7a 0xa7c02a87f3002e 0x142435980d30b6e) (w 0x113c37c86030c22 0x134c49d87ef0b32 0xfa21a3c14512a6 0x1a0c20180170a96)))) (q (q (q (w 0x1664227807b00aa 0x254c269893b0fde 0xd1e1a388c302ea 0x3f9c53780d1056e) (w 0x5140c0818f0422 0xcc49280f111de 0x222a068c615012a 0x1f9c15bcd9f1e7a)) (q (w 0x3c404a818701a2 0x23bc0a2854881a3 0x3c6019892501d6 0x238449883131441) (w 0x34446c80eb01e2 0x34604a8033124a 0x18547f38a6f068d 0xcc4928181031e))) (q (q (w 0x264a078cb8f177e 0x16643c984250fc6 0x280c07586e51cf2 0x199426980f111b2) (w 0x8445df8b8f08d2 0x254019818f124a 0xfb430040f181a2 0x12c43ee84830a8e)) (q (w 0x8e4419814510fa 0x62c492817b09a6 0x25401981870302 0x8e607880d108de) (w 0x8e46cf88c11115 0x2540c380d101e2 0xfdc08840959206 0x12441e7851881a3))))) (q (q (q (q (w 0x64073864e81e3 0xa1c33687310ae2 0x2b544fc842b0506 0x23145cc88e71752) (w 0x1d43ca87b511da 0x3ac46c423980d2 0x13fc39a87db09ba 0x10ac57a85d90cda)) (q (w 0x514088807912a2 0x24ec3f780750472 0x20144178933122a 0x8e604a86150e12) (w 0x197a1a3c0951009 0x1cdc3458609048a 0x1f0c37a87230ed6 0x1ed4421881d140e))) (q (q (w 0xc7c24b84990b56 0x1a43488fe70636 0x239c347896d0c1a 0x185447688e30e3e) (w 0x24940718a66879f 0xc7c1bb80d31332 0x1dc03981110636 0x28344618b0b1a82)) (q (w 0x255c40283cf12ba 0xf3e11c80950422 0x137c49280e304a9 0x44418d831f06ee) (w 0x28344618b0b1a82 0xf3c4ab88ef12ba 0x95649982390422 0x11c4f7800901f9)))) (q (q (q (w 0x23a207ec2691332 0x280434743cf886a 0x1cc44b543db919e 0x109426f866d124a) (w 0xa0c1438867005a 0x2ea44ee85550f2a 0x2e64474843500d2 0x25410888ed118a)) (q (w 0x2932016c2550472 0xfa61c983f301fa 0xfa449282671545 0x8e404a82111272) (w 0xb40a2834704aa 0x34c075833c84cf 0x235c1f4c111067b 0x11e0238cda87d7))) (q (q (w 0x1a3c07e855510e1 0xe4c1f98547008e 0x1f0c7588984808f 0x205c2d5849901c6) (w 0x234c4008a130222 0xc4c501831b063e 0x10fc1ed40fd828a 0xfac023892501fa)) (q (w 0xd1c12a823904ce 0x8e401681a9005a 0x2664800402d84aa 0x233418987b301a6) (w 0x95401688e11262 0x1f6c093402d8472 0x254439a8e490bb2 0x1d440280e101d6)))))))) (q (q (q (q (q (q (q (w 0x24ec08887ef00f2 0x2544788e89118e 0xb446d841711ea 0x3f60168e88808f) (w 0x11c07e83e9118d 0xb601688f511b6 0x1fdc2db860917ed 0x1ccc39a84ff100e)) (q (w 0xb3c03c8af500ea 0x2efc3328ac70b8e 0x24945b7815d1472 0x207449d87ef0fc6) (w 0x2262023c0331fce 0x18540238fc11e7a 0xd1c0c3809516de 0x11a2023c02d031e))) (q (q (w 0x61c5b78047056e 0x152c4eb4047805a 0x214412086710aa6 0xdd4000863b139a) (w 0x27fc44b83b506ee 0x230c13e821f13be 0x2b1c348882d141a 0x2efc5c789390cca)) (q (w 0xcc49282110c2a 0xb40c5818f012a 0xd1c02382e308de 0x23402584468003) (w 0x3c1425884a70902 0x5ec1a380010097 0x6023802d16de 0x1cc0e6837714c9)))) (q (q (q (w 0x5413788c3045e 0x1ed43ca8e370396 0x24e450180690ae2 0x2364075818f177e) (w 0x12a04ac033124a 0xd1c04a8b6f02f6 0x84401680470002 0x2ea446c40019206)) (q (w 0x11e6be8226805b 0x3052025c82d01e1 0x1f0c363809b0d96 0x1cbc39b8f310e4e) (w 0x1dc039837714de 0xc6c18f84970932 0x2c2c1688d411fce 0x3c63858000812b))) (q (q (w 0xddc1ba82870f4d 0x1d403c8af081fb 0x49e5798283050e 0x12e3d885850095) (w 0x3f120d4c0eb0371 0x3ac51041b9853a 0x219a0e6c8d91406 0x4b646c812d1442)) (q (w 0x3ed409b880f11b1 0x176c03489dd0e7e 0xa6c256421191de 0x89e47688d71162) (w 0x2362117cad511b1 0x1ec4038807b0896 0x23bc34a87390d22 0x20bc344891512ba))))) (q (q (q (q (w 0x23a424882d08473 0x243a12ac8dd11c6 0x954783807b012a 0xeb437c88c30b12) (w 0x255204ac23901e2 0x244c47688d7024e 0x1dbc03d801884ab 0xddc1ba81fd0e5e)) (q (w 0xc645d48ad51a96 0x1ec448788d51746 0x99e34a87390d22 0xade22b8b2f17dd) (w 0xadc108815d0b69 0x174c65887210a0a 0x1fec1d680010b16 0x24ec3e88691105a))) (q (q (w 0x84630a80f104ce 0x17541dd829b01f9 0x8445b488c90ef2 0x1a5439c86910f62) (w 0x2b52108c61504ce 0x27e45d4829b01fa 0x99c10888cf1406 0x1ec439c825511de)) (q (w 0x8e404a86910d2a 0x73449240958c2a 0x63c2358033177e 0x25648180951472) (w 0x77a07ec21b06b9 0x1dc7c38ad70ee6 0x1bfc00541df8f42 0x27ea108cb6b004a)))) (q (q (q (w 0xc7c18d81df19de 0x2ae408941df843e 0x133c0ef8453109a 0x30844d2852b01d2) (w 0x2834461848307b2 0x284c193848712a2 0x1ed42c586150a9e 0x210c3fd80690efa)) (q (w 0xb8c49d87e30d22 0x844492895d11de 0x407883ad012a 0x1b3431e41df927e) (w 0x2b5434988510492 0x23145cc896d1752 0x8e630a88e30e3e 0x95646c83130a71))) (q (q (w 0x1a542a781a911b1 0x7341d68255124a 0x77c11c8255124a 0x1a244ae80690f6a) (w 0x73604a80f1075a 0x16d41ec84cf0a55 0x21b424384990906 0x1fec50983270a9e)) (q (w 0x8e649d87e30d22 0x351c27d846311d6 0xc6c4328a130b16 0x6a446a83db0d6e) (w 0x6a634886950a9e 0x233c501829b12d5 0x77c1e7895d0352 0x83449286950e72)))))) (q (q (q (q (q (w 0x3c41d68001039a 0x256481812f012a 0x25604a82970001 0x4dc1bc82e712fd) (w 0x2a0d4c6910f62 0x1434363414b8296 0x21542618d68839b 0x21543f88d6883bf)) (q (w 0x1a245888bb884ab 0x3d04348895d0a8e 0x30345608a95095e 0x240c0008095105e) (w 0x3f2c2588ba484cf 0x255c04a8d410bb6 0xeb437c88c30002 0x240c13380f1105e))) (q (q (w 0x17f4258887c84cf 0x5ec0f885bd0316 0x404a82671206 0x99e0008297105e) (w 0x15c436381b911b9 0x89a0dcc15d1442 0x2492113c5db045e 0x6e407584790c52)) (q (w 0x16f446c895d0626 0x1a43d8873f044e 0x254000858b0d22 0x240c000829704ce) (w 0xbbc42983bc844f 0x177a117c7e108f2 0x11ec45983d9026e 0x2c442b68439124a)))) (q (q (q (w 0x151c25785db045e 0x2a5446c88ef0536 0x89c0008c0d1582 0x2262117c267012a) (w 0xbbc3c5895d162a 0x8bc62c87e108f2 0x151c46c88ef0536 0x12bc6068ac1152a)) (q (w 0x99c11380950002 0xade13388d8845f 0x1ecc168c31312b9 0x249415b80eb11de) (w 0x89c1d6822f041a 0x240c000829701e2 0x288421d8882844f 0x61c46c82d1025a))) (q (q (w 0xcc49280eb0316 0x254113826711b2 0xc7204ac9030002 0x4b60bd857d192e) (w 0x60008095052d 0x230a04ac3790b91 0x5145b989831c3a 0x89e034873f0536)) (q (w 0x1aa2117c74500c1 0xf0c182426781c6 0xf6451881cb1f72 0xade34a880d0b9e) (w 0x3a34071844f19fd 0x2f22168c01312a6 0x121401d84250cda 0xb9e237825d1ece))))) (q (q (q (q (w 0x230a177c6691281 0x245403d83198e36 0x514207434792ba 0x24cc1aec93b0fde) (w 0x23bc1a38915076b 0x11c21a3c70b127e 0xdd41bb803f15fe 0xb446c8ad513c6)) (q (w 0x4442f68925045e 0x1a443d88933210e 0x1a439f86950e72 0x44ae88ef0e16) (w 0x2452016c347127e 0x21f4212807b0f02 0x230c4ba806f131e 0x25244a8860515f2))) (q (q (w 0x89c3ed84da868f 0x72c07085010e6e 0x1acc357837506ee 0x352c638857112d6) (w 0x236414d831315aa 0x1e544068837068e 0x1a430286950f6a 0x23bc4a4895d12a2)) (q (w 0x213a113c001005a 0xd1e2a3849b17da 0x226401780f30051 0x1841a384670642) (w 0x4122014ce7112ba 0x1a3c08980d30996 0xa6c18985710d66 0x72c1ec802911b2)))) (q (q (q (w 0x1adc1948b6310fa 0x25444ab86051ce2 0x1a44421894912ba 0x89c34a8837101a) (w 0x24fc016800111de 0x197c7d1898e8053 0x20a441f86d106a6 0x20dc1ba83770e6e)) (q (w 0x7f40a9402d8d2a 0x27744ac802d040a 0x10439940f38c0a 0xd4c363898f0026) (w 0x20fc368829f06aa 0xdd41bb87370382 0x1cca020c695106e 0x12ec06c80d500d6))) (q (q (w 0x3660e0872f18ca 0x44e43e85471481 0x89e31b828510a2 0x364037864b10f9) (w 0x22641908959044e 0x176c1ba837718b2 0x24ec39e88ef0d12 0x97c01f8c7881b3)) (q (w 0x226462c88b3012a 0x1e8418d8321063e 0x89e47780d913ba 0x2522142c4791cf1) (w 0x25740008659044e 0xa7c02442278052 0x31644598137095a 0xc6c190831f1132))))))) (q (q (q (w 0x1a439f80d913ba 0x411388ef1292 0x1152024c95d0052 0xecc5998519049a) (w 0x366317831b063e 0x11a113c36d0129 0x90c01f8013053e 0x25458e84ad04be)) (q (w 0x1a439f893b0e7a 0x1c942aa8112868f 0x1a4441685db01b2 0x36632c89571292) (w 0x226443e8f3d1165 0x1e841908289068e 0xa432c80d913ba 0x255c477800112ba))) (q (q (w 0x127c0ed40d98092 0x1f543b886710802 0x1cdc3b18b330a32 0x20b4189831f0766) (w 0x744a889570d22 0x44e477837706ea 0xd1e226867109e1 0x31bc28384030f85)) (q (w 0x44c4ac87251d5a 0x23bc348884306ea 0x25443028b630652 0x255c34a880d1292) (w 0x227 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945564858),(1,220453289410566),(7,299610809315756342266617364505),(8,8633941019883402027051),(12,767611684168065468537604784168),(13,284757040223115862520848039968),(15,136903090692231),(17,14161666199),(18,14698537099),(20,74961665822245421465477152),(21,6862891436129814577174),(22,60150000983179944355979436267078639656),(24,1008920128266493985),(25,1761313),(27,4381495708741934918596408827347078),(32,2434173910989617617634189291880480),(33,58830448975883),(34,11437499287489785290790),(35,32038231518424478720802822),(36,74962293011543927590232096),(37,68457675951880885720917222854052151328),(38,15906488491),(39,1013428677844263113),(40,9187514493733734596722),(41,128649974784033),(42,47834259308566),(43,1008889885857865751),(44,936862535705043083),(45,1581239),(46,70730646958599258543751206),(47,74962256072979098611605536),(48,1035928528602734689),(52,432),(62,569520124632220564321810636822),(64,1008911879848984609),(66,47834259308599),(67,1967616587058371811065201126801436),(68,8634044614227690414194),(72,995415378846400626),(74,35738087669789),(75,9150512885651294593079),(79,34458186293667916167774230),(81,4422102624257213091369524367876211),(83,1117019163707097185),(84,103372345069028722682322966),(85,1080987066341130273),(86,1085496716705276043),(87,4462664967887481000125215976611985),(88,34759975013195857113907229),(90,75264524642109967228846195),(91,68009751716821545016410145),(96,4462657536921223530864991035064458),(98,75264524655616365983866994),(100,8302030249097363062817),(101,109416420787237731149889578),(102,1941675),(103,9187564043225978699891),(104,36573585121563832947761184),(107,963884132261617799),(108,74962071650615043075612704),(114,11437373171306787553299),(120,1117021915707867322),(121,60150000983179944356001954265081249824),(122,1035951072483262497),(125,8043748803868984664179),(126,11585037196439035723821),(127,371),(128,117659959230615),(129,103367400765086945107173401),(130,70729023456002026031177754),(131,557138004562389284187188371511),(132,70730646913613844503167147),(133,527426234951974958342899630214),(134,34760565381062160053256230),(135,34760417780098970413555718),(136,50031738748950),(137,2676407966338190482004948429764768483542278176),(138,7505070978810781986962331767668786),(139,1121499123901980838),(140,11437499269896189689875),(141,579425458483194356601214550150),(142,109412029908202684592807978),(143,569516195771272647961903939699),(145,1053965472738427036),(146,576945348234175100076168495248),(147,4169319980767008710688),(148,60149737269758787654810196241998233606),(150,8302025738899659399201),(151,15033958433),(157,869298643676692637),(163,27202970889757340920266758),(164,7342801794834034060705374474338346),(165,66195440839381188409868402),(166,105557143191584),(167,9187564043223428407471),(168,569517102945257196904988704902),(169,517972787999858726),(170,981870491076845706),(171,544751652587908354480348020884),(172,123709286916303),(173,571990866813037042330451271712),(175,1193230080741448620356065272052773300587347978),(176,72542633564357355266506770),(177,8302016736099256500381),(178,66801121396443998319747208),(179,5050914267818050115006633964879987),(180,4464630028179209642009),(183,66498041229166870657138749),(184,977344347165614102),(188,157232310468630),(200,53332421337117),(201,38219848648653855873743617100272558112),(202,117659958247450),(203,436899197003243549),(204,113262583742528),(205,1013428676904624273),(206,29319735037954828017942534),(212,292766415063351325),(220,4178636939501439845161301023391766),(222,111234457600773039487164461),(224,222104838832168),(225,869296994409349280),(226,106115355762848),(230,1842015682263515158),(231,31131758528153741401669642),(233,34759827340155829298143258),(239,68010010381118367158501398),(241,11745435783),(243,113812339654689),(244,8302007726701180100761),(245,824254950284402785),(246,75263639085743407066783766),(248,113811735674913),(249,70730646787462470421659686),(251,123709018464416),(252,1013428677173059741),(257,6490670674305263026353152637091846),(260,343),(261,8892366595151988449394),(262,74962256293718162583183475),(263,1013430325567782945),(264,8523413695980551921847),(265,1008901434487865377),(270,17833574512392270791196678),(274,1121520016569049241),(275,262462935550019369172774223901),(277,102815948431406),(278,74961443997391345747755033),(279,8486470661638013788257),(280,6789226010846232313882),(281,4464621029226359218201),(284,34396228847257104832622603901237198876),(285,4243233067197262110767),(286,1121498023584923801),(288,62129386946608),(291,684626314036174864),(293,284759156212289103443089768486),(295,557138004562506388223330287761),(296,56829162313820535711506753681273577530),(297,1013416029835419671),(298,557139214336966308275421446166),(301,11437526309087280939033),(306,1360118426701742121),(307,19109802615014026643901938234648879110),(308,8634116677870652891271),(309,132506252337312),(312,53175488961148411874944578649900449818),(317,1085491218140495905),(319,9150548914452743004207),(322,11437665936069160796215),(325,33852837768987384746442792),(331,1794162),(336,6936868841790956866814971727798294),(337,4206132398073284255767),(338,8486515689937169424518),(339,6863013050369096867955),(340,968375087236817043),(341,136904298438801),(343,616566985978867821882863919218),(344,1121528813870391410),(345,100617327632498),(346,9187564045425270448288),(347,4361230627275264104171549103759392),(348,56826413423925238221193362),(349,8855301948774091194415),(352,282282671080314557490545295386),(355,1819518574713471015),(356,1013431426153570464),(358,869298094323687584),(359,12766687180113188610067),(360,7017998481112405523214116505993239),(361,15052980063343929983001),(365,986406529787338887),(366,6368961373794592712843636861444142),(370,503677388429974213412066372579163946541100),(371,4746623651680836168893726309089286),(374,1396146674501828646),(375,411099983824577139094696388581190034382892),(376,1396146674501730326),(377,1396146124410372118),(379,7464223873909382567510261274902572),(381,75264524655602621283098758),(382,131954281152545),(385,10552519497145412935712),(387,9150666051479267237934),(394,20106906165914918995887324693736341510),(396,100613434908718),(398,105563317993505),(401,1013430876330262681),(403,12987052816778924843040),(404,108203325485551235583762470),(406,132506251952273),(407,132505043869767),(408,8265006138415116664865),(409,132505379922118),(413,9187564034978500583605),(414,127007484993559),(416,7969961764346053001242),(418,136901614207129),(419,111234531356220838533414989),(420,1116998273120780440),(422,136905640812658),(429,8783244019498880289936320820887575),(430,74960115867849036044656672),(431,1414163272303001626),(432,1414163272302936090),(433,1414162721943142426),(434,126453501706319),(435,292764214966353943),(445,1085496166010282144),(446,1040449725651345608),(449,2250764014361208225820),(456,129208120270962),(457,127008090284239),(458,75264524642091273853288628),(459,1053962173196869770),(460,1121528813870309490),(461,179771359182854),(462,11806208973589042167833),(463,1121528813870309583),(464,11142342363015744405542),(465,8523413693780991590574),(466,136355885252723),(467,7505070978810781986970028349177906),(468,284758247968199724199957610522),(469,134704402956403),(470,15705333875),(471,86446239720610822038487062),(474,74961444416231609993748512),(475,2292152473086421863684081531125809),(477,1441187618644951072),(479,1121520016703488160),(480,594279228978066643760893263987),(484,128657491705971),(494,936836693692129415),(496,70730646913613845308473515),(498,34759827421229969580310534),(503,75264524637605817912795250),(508,1040455773166362759),(509,65894464010804413272228039),(510,105562780590144),(515,1441187618913386528),(516,1121530463808970967),(517,1121528813870055539),(518,1121528813870309557),(521,436899196935864345),(523,981890284365807643),(524,136903225057395),(525,136903225057464),(527,1035951069798907937),(528,977395481838878865),(529,8486475169637500330190),(534,117270269051584614148669472),(539,32156849903345165088018794460827794747628091670560),(541,123709756219537),(542,32038784983802034270830602),(544,5030592235064979752296160719798295),(545,1121523315909517519),(546,1687726),(558,136904701567183),(559,5050894457754516731096352951566487),(564,1008926176184057889),(568,2029376059480614297610),(570,117112149532786),(571,1504246261309063238),(572,10200997911),(575,981902380739747955),(582,34760417780097321146114080),(583,34155512103393492074094668),(585,9187487461138303746081),(589,136354475982937),(592,11437445227251558137903),(597,58336574272455841167917078),(602,123158188458017),(603,8043483040905179914295),(606,1121520013012082833),(607,132506654941329),(609,123709487816849),(612,1040453024387555530),(614,18136064257743956060880902),(616,1532018),(618,1053962173465280683),(619,680106769611423799),(623,127008694264015),(625,119859249938454),(627,6490985149463174689204974150713376),(628,8302030246898474532978),(630,1085481873298604207),(631,13577312604388260847633),(632,1657386792527921232),(633,224851805790218),(634,7261682063566002567025611843829807),(635,1585320401323032608),(636,136355884990579),(638,837755296960430113),(641,9187491979582747443345),(645,8302003213202793668761),(647,1396212095443681302),(650,96210958827542),(651,136905641074802),(655,1950089428668399638),(661,1540279456911474758),(662,1540279456911474710),(663,846820508149536170096974290966),(664,1540278906820018198),(666,9187491979584224264337),(667,132506990575761),(682,62126769504273),(685,1837521980254421017),(688,50029926727699),(689,61484056442545548688442607980019204146),(691,63229100089351),(692,16175046861),(696,30790016974870),(698,119859250954267),(699,1085491219952566425),(700,106113609998393),(702,123708950945945),(704,136903761952921),(705,1121528813467689120),(710,936862529195171882),(713,471006293541859169428238257925715126272006),(714,1121523864994152632),(715,1558296054712582170),(716,1558295504352788506),(717,65893541556454353273544768),(718,75264487744115471537471603),(719,121510196109427),(726,69955653855569445169670854628402978838),(729,1837521980522823709),(732,7600743172038122463310),(736,411078048215947592297046454630857218318378),(737,554663031952743786334015193110),(738,1013428127551463581),(740,32989308600349),(741,1585329197751664657),(743,118211393142934),(744,12618090910408166268998),(745,12987052816778052313120),(746,53330676514872),(747,856757874586225719177231654945),(748,12765628834750780792858),(749,105565599793213),(750,129204697292968),(752,75264524655623515695136942),(754,2170458016069233068411839047720970),(755,255044967901613269402349912070),(756,118211392749639),(757,15772114990),(758,36574249231378683204739104),(759,132506856513705),(761,1121523865061326963),(771,8195009592078595304595239553302568),(774,53332488683552),(777,61964384938171274156474513),(779,1396163716999209009),(783,544983387359035417),(784,119310837670039),(787,114905475383328),(796,1121514517198987417),(799,32989308600346),(800,891425031574052344718489354278),(803,4243233054552609906714),(808,9187496482082192269426),(810,105563586428961),(811,48384350666807),(816,30829305680793252013359110),(818,1008926175781453851),(819,9150593984536695742522),(822,50032745381907),(827,2250768520160596983833),(828,8043753311868605218931),(830,3357699279667998572614),(832,1288077326143430681),(833,517963990832963606),(834,37222805977165799085346668970703962144),(835,6863017558368448749683),(839,36574175444400737622622240),(840,413),(842,420),(843,416),(844,12953518113),(845,1967609156999509520645767469121554),(847,1392686),(850,8892384607350803603625),(851,1121515066619011186),(852,19109802615014026643901938234648838150),(858,100617461899411),(860,424),(861,1013430876330533017),(862,32438948806682),(863,8486488680436113793171),(864,11806425149670160719904),(865,579425459663930110100767072390),(866,1040445326731444279),(867,2147696662),(871,29319734988387194905903110),(872,112443752355270242096021554),(873,9187564043225978830963),(874,981902930294153331),(876,9187519000082476769395),(877,4243215057748501389391),(878,9187460451637516640371),(879,9187491979034602627275),(881,995411530085949640),(883,1013430326641827997),(884,777520043395941468405949227063),(885,968376736571383955),(886,52178486666293327997505573863945519126),(887,29319808829436374234169367),(889,75264487744112722489966707),(897,1121523865061097589),(898,1121523865396904051),(899,517972787932479526),(904,134697892724818),(906,71032952232058840738758770),(907,1121528814071767211),(908,53332488618016),(910,12987052816778589241376),(911,74961924220789191112073274),(912,508960090113040416),(915,213856219643910),(916,1035945575932575878),(917,216055242899462),(918,218254266155014),(919,213308745809960),(921,222652312666118),(922,224851335921670),(924,3449143),(925,1103500118286458995),(926,3514655),(927,3547451),(928,1121523313761656947),(929,75264487744117670493724786),(930,118211393020039),(931,1121528813870243985),(932,1842020077893992458),(933,2332729673507765141262236626665482),(934,32989308665882),(935,1040433780786069562),(936,508960090112991264),(937,1687599),(938,1053962173464789063),(940,72544035606949261717733408),(941,972895731106128019),(942,8892100850881223549031),(943,1121530462063755417),(944,8302016736099458162803),(946,10552519497147426201632),(947,8265123215509063073824),(948,25995004526041467670028294),(950,986407080079843475),(954,3186987),(957,3481903),(958,3547439),(960,132505044336785),(961,36574212409954727564599328),(962,14757908699015465558034),(964,75264524615084520771281096),(966,1441187618913443865),(967,136903762042904),(968,481918149437308975),(970,3547447),(972,8634112177563386011744),(974,968390482010407111),(975,3416379),(976,35738154827808),(977,75264487744095128089059443),(978,1053962173465280687),(979,6287799533827022899667315317899304),(981,74961887183172657987985472),(983,11142297321521979711530),(985,2398342472750273396758),(986,3547457),(987,4206335084793312657414),(988,9187564044325758935197),(989,517972787932512298),(990,1013424279059439769),(991,1288077325875019802),(992,3579064714900919287830),(993,224306009833544),(994,8302030241399372595339),(998,8043708236829399711766),(999,3481935),(1000,3514703),(1001,8265123232007442366518),(1003,34457559077345613054541842),(1007,7084387495550453817376),(1008,1116998272919207993),(1009,3514711),(1012,127008023109655),(1013,1013416029835616310),(1014,1121528813467689167),(1015,3514715),(1016,1013430327178403985),(1020,26391433527334),(1022,12987016787981905428497),(1023,3514721),(1025,8301872589017423757328),(1026,1925234),(1029,8301989711202151424064),(1030,3449191),(1032,75264635318065312367788238),(1034,11806208971939372072977),(1035,436899196801646618),(1038,3416427),(1039,11806208971389213605905),(1040,3481963),(1041,871584749913088801011032358944),(1042,72846267147486191104483442),(1043,481935193277063238),(1045,517946946456313882),(1047,15503835319),(1048,12685009069),(1050,36574212409954727564607520),(1051,3449203),(1053,4482947376886669760739649415938182),(1056,3948067152569081397327),(1058,106394622638973023098249248),(1059,74962293200719307437859016),(1061,74962293200719307437867208),(1064,66527433523256),(1066,7600896313664087523350),(1067,292764765259038737),(1068,9150666050926625734753),(1069,10552519512540858204192),(1070,569518312461471699435135221875),(1078,15200626076826045120544),(1084,1121523865665069209),(1092,106115422748829),(1104,284757040223115861970487869462),(1105,7895909108658951888924),(1106,13872496541113814548536),(1111,123708011643025),(1114,100067236249654),(1115,1013427576855863319),(1116,13651108582383788711955),(1117,569518312498405754068088193139),(1118,9150422813659485626426),(1119,1747449987975569480),(1120,123708950913169),(1125,117659959230487),(1135,6751801097942783492122),(1154,846825948315481241548315213846),(1160,1121523865665241272),(1167,284758549830683712087677796358),(1168,72542633564303475236790304),(1169,1581110),(1175,708163969013839111175342243872),(1181,428),(1186,9187564043225643245683),(1190,12986944727088460570656),(1193,517964540790104090),(1196,35737886392352),(1197,12986944724889504055321),(1203,1121515067424546930),(1204,9150621011629736509529),(1205,1396163716999209010),(1206,53332220182560),(1210,128655343083563),(1211,134704335847539),(1213,118211795427475),(1214,1035947773545725979),(1217,517946396431958042),(1219,409860005374984217),(1220,3099395317540793450536),(1221,3481959),(1222,463919145969901590),(1223,58830449360938),(1226,127005875298350),(1227,9150666051479267770566),(1229,6751801097942783492125),(1231,544997684231667760),(1232,116562259992721),(1233,3547423),(1234,48384350666774),(1235,132504037228577),(1236,13893156945),(1237,11806425149669892284448),(1238,1121523862913581171),(1239,9187460449436949430387),(1240,963853889651212320),(1241,981904029939548275),(1242,63779392602162),(1243,66498779238556251163148428),(1245,123158188392481),(1246,1103501769634365555),(1247,7600878292671192629274),(1249,123708951281809),(1250,75263934238194521875161121),(1252,103371201177185291808202822),(1253,1053962721006289067),(1257,15772016813),(1260,1044962122311065775),(1261,1121523864993988761),(1262,35738154893344),(1263,481917599077490714),(1264,544999332492271641),(1265,11585073224686030372890),(1266,1085491219751575712),(1267,1121520016166494365),(1268,9150593966942228054066),(1269,102814874558598),(1270,1013431426891784399),(1272,9150454357553340186776),(1273,65894058065325254806978592),(1274,1010265461108056599137121206301),(1275,10552519497145680920598),(1278,11745468555),(1279,481918149437284378),(1280,9150593984536427307062),(1282,1121496924475826326),(1283,213310893555784),(1284,9187564043226247209074),(1287,3416411),(1288,968391028141899890),(1291,118211460325577),(1293,105563586494497),(1295,9150404799259365212192),(1297,9187559539076192723097),(1298,1013423729370464327),(1299,28724166703),(1300,534854175943384603354314457224),(1302,12765664863547799822362),(1303,1540340479806816278),(1304,13208413754460270542886),(1305,517973337956999210),(1306,12550791307),(1307,8892375605099619737734),(1308,1008919579114192929),(1309,972895731307700371),(1310,1288079525166710806),(1311,1117025214578606248),(1312,123709554925713),(1313,12282355881),(1314,1035930179346415643),(1315,842274297670213779),(1316,1013428677307007133),(1317,968390482009923719),(1320,9150593986729276547159),(1321,103367400792108542871592982),(1322,1013428677307007121),(1323,1013430876934512797),(1324,132506856521900),(1325,72846414743941932758958219),(1326,118211460325511),(1327,8486484158686758821927),(1328,851282596570955932),(1329,12550791341),(1330,17833685210871661313736710),(1331,1918659564040838266886),(1332,32340684347767820887670790),(1333,126451555590243),(1334,13208332681418425950255),(1335,3416435),(1336,1630414672786972770),(1338,1116976274834137143),(1339,11437814587845970976823),(1340,8302030246898272804978),(1341,123158188490785),(1342,132505379938511),(1343,8302021235300099137689),(1344,8855491060922825105507),(1346,66497856869814173953056908),(1348,569518312498405754068289568883),(1349,1085497268072366281),(1350,4464621029226963460152),(1351,13355960682153647882282),(1352,101716369670293),(1353,1013430327178813600),(1354,1085491220020134095),(1356,1035951070939758625),(1357,12766200861180407791708),(1362,118211594215559),(1364,981884784526180375),(1367,118761685573767),(1369,10201260055),(1370,136904298930380),(1371,132505849684173),(1376,123709890977992),(1378,8634112159971199967296),(1379,1053965470992777249),(1380,995415378779332723),(1381,503637843795665278202165327131776219758632),(1382,9187577558973267247304),(1383,1288077324331466777),(1384,74961702814824861489430680),(1386,11806461178467179749408),(1387,6125438744705404038538038238920710),(1388,12953493664),(1389,67707520608728598027788424),(1390,132506252378321),(1391,123709555318944),(1392,9150598488137598763160),(1393,123709823721632),(1394,136355885195379),(1395,106113409425553),(1397,136905573990569),(1398,100065222246447),(1399,981897980947316763),(1400,160950038792278780001248165894),(1401,2914878330061172637728),(1402,12765628834200420999227),(1403,1396207699544703031),(1408,7932937721842857205875),(1409,1121520016703504534),(1410,8855450584058294812829),(1411,960732746783178471124440047654),(1413,508942495779250208),(1414,136905372786896),(1415,34456525915544701768908806),(1416,123709622419609),(1417,13208954238649336914018),(1419,9150566894760553275417),(1421,1121528813467205789),(1422,1288061931168702486),(1423,85772108693537),(1425,13960339531),(1426,69823509831548701609443443),(1428,8560329705974331482318),(1435,120410483581133),(1437,132506252337354),(1442,111829881547431942942285874),(1444,1121530462130856089),(1446,1013416031648391321),(1448,8486475169637500305608),(1450,75264118786712700137881800),(1451,75264635363109005894017224),(1452,1121520017039089872),(1454,10551947485560401297437),(1455,130307229155533),(1457,13208413754460270772294),(1458,11437526309087952166950),(1459,13208386729564038815782),(1461,1040455772629557383),(1462,1121530463808970968),(1463,12886179873),(1469,104580127014836859749089308),(1470,128657490829387),(1471,132506923425997),(1472,75264118786712700272099528),(1474,1121530461929537689),(1475,4462635249165255837419295248351370),(1476,73752592536779443454320793),(1487,106114483224733),(1488,14832754893),(1489,9150666030035837517881),(1490,1013430326641533073),(1492,544971292731113504),(1494,186368428949510),(1495,64987511238522682488291475),(1496,8486322008206566809616),(1498,106115489857593),(1501,8523382168583667310797),(1503,1008911882129981473),(1504,12953550905),(1506,1666466560019808338),(1507,1035927981598769286),(1508,2877899250978227568646),(1510,106115422855328),(1511,30830486416546749686562822),(1516,4132561606655254822952),(1522,1121523315976626377),(1525,1288079524898250777),(1527,1504253408134668358),(1528,106115489833105),(1529,106115221397649),(1531,1630361895557636173),(1532,36271648864101102147436584),(1534,1040450275608019079),(1535,106115422724241),(1539,1085491220020125856),(1541,132506990534801),(1542,132506655137993),(1544,1666466566462398514),(1551,1121523315238314134),(1552,1540294300318351379),(1553,1121528814004502732),(1554,136903762043084),(1555,1121523315976560841),(1556,8560329705974532849870),(1558,136902150922385),(1562,9187564045425740357849),(1563,1121530462734835865),(1564,1121523865061171353),(1566,130304208887976),(1567,17531343052985563827470346),(1569,8855274878243026100282),(1571,1612416766616059942),(1572,108208048433055081739894822),(1573,123156644888609),(1575,1612416770911297606),(1579,132506655072457),(1580,132506251927705),(1582,106115422945453),(1584,1044962122311327951),(1585,1121515068766748853),(1587,13893156939),(1588,9187564044322335940742),(1590,8855473083357954695207),(1591,1842034374364004401),(1592,13208413748962376736809),(1594,376875),(1597,127006881923177),(1599,129206509478033),(1602,1058460275534569670),(1605,1121528812595175628),(1607,16174932169),(1608,132505044304017),(1610,17531416866987303042629638),(1611,1013430876330262673),(1617,837753100084658209),(1621,1121523315305160857),(1624,12987016787981905813536),(1625,102265051111451),(1627,75264192533143952200892568),(1628,1053928084376207393),(1629,11437229051170372501531),(1630,7600923335263932358715),(1635,1013423728565158033),(1637,136902151209141),(1638,65288967957211685621801110),(1644,1013428126947156118),(1648,1433643),(1649,123709756661965),(1650,7932924208295196278922),(1651,118211392749703),(1652,113261911916591),(1653,224854087524358),(1656,123709890822301),(1657,1013428677374443677),(1661,113261912653878),(1665,123708951240849),(1667,106114214789273),(1671,106115557032093),(1672,1049465169229701254),(1673,544755278406032920444406988938),(1674,1040448076048335047),(1675,104576326629737570555781179),(1677,119311441748175),(1678,972895730300936330),(1687,12282355847),(1689,8523413684433464967302),(1694,1612398074918617126),(1696,508942496047685664),(1697,1837521980254511180),(1699,1040451924674601105),(1701,11437499272096421175334),(1702,8855486620552029077654),(1704,55616380669045303061651592),(1705,8486511180284925698087),(1706,1121528813870399654),(1710,1049465171377447046),(1713,1540279456911474743),(1714,131951059927119),(1715,102264245706810),(1716,13825605679),(1717,968374537145409671),(1718,106114214731921),(1720,927843788289327131),(1724,13825851536),(1725,113262583087151),(1729,124528251687765581784162329),(1730,103915929854120),(1733,8080646800015084404883),(1735,8523413693231168536710),(1737,127008760193063),(1739,12416573609),(1740,1080987069696835665),(1741,119857237205085),(1742,126457662799974),(1745,981886985562406939),(1747,224308023312483),(1750,136902151184556),(1752,8302016736649549185180),(1753,8634112154473641828406),(1754,1121502422638174368),(1756,842269349062525062),(1760,123159933321309),(1761,1013429776415981724),(1762,136902151053472),(1763,123705796304985),(1764,702645112874147868),(1765,708171223601909577270332014624),(1766,15503581319),(1768,529901812135089093925043077267),(1771,9187577558973266985127),(1774,136905372811433),(1775,136905372827879),(1778,132505379938449),(1779,1121528812863561843),(1781,131957033476281),(1782,13355929156955920621615),(1783,1121523315976298665),(1784,106114483200145),(1787,1612345298024603689),(1788,15033663521),(1789,9150548930945954291766),(1794,1117015867252736089),(1795,136905372786893),(1797,1080981022584717456),(1798,1121528814138679501),(1802,8597218685024632193230),(1803,8634112156672665083962),(1806,11745411115),(1807,15772016779),(1809,132506252353583),(1811,15637799081),(1812,1053962173465305226),(1815,1121502422637977753),(1819,1396163716999208998),(1820,1008925627905581208),(1824,91277847448039477437923375),(1828,856725237389638869256136818714),(1829,132506923434159),(1831,128652524994639),(1832,100617394970796),(1833,1053944579131539591),(1834,13208337187767973437478),(1836,128102769434758),(1839,126457662332999),(1840,131954280636463),(1842,579425459663930110100766802054),(1847,106114617548960),(1848,136354877808745),(1850,16322417233370934451429382),(1851,1121530463808970936),(1852,11437499272096421175318),(1853,114363102445643),(1854,129205501902912),(1855,1121523862846480534),(1856,1058472370632253579),(1860,1499200),(1862,12765664862997775466555),(1863,129204361732262),(1865,128103306305670),(1866,106115557187752),(1868,11544100917),(1874,18438258805648117498970122),(1875,136902151209129),(1878,13872496542763753201720),(1884,103367622207080622914215958),(1888,6936818046012461760659),(1889,28110587807869520008265734),(1890,114363102224523),(1892,119854485659731),(1898,11437526291494759424041),(1900,8486430115490425069607),(1901,119857236893723),(1902,9187564039927309738191),(1904,8265123242997524987979),(1906,11744403495),(1910,544755279439118145865691332752),(1913,1121528814138876077),(1914,963872585039691799),(1916,93695994235173915207327791),(1918,7896044216647773003834),(1919,132506722099345),(1921,106115288629401),(1928,1121523315305357481),(1932,1950106471165780006),(1933,1067467472507240593),(1936,1414226494288781362),(1939,9150666051479267565734),(1944,213858971246598),(1946,1121530462734844057),(1948,132506990682257),(1950,123705595469969),(1955,106113610784921),(1956,12953297049),(1957,15503581353),(1958,103915594293287),(1961,1013428677642551441),(1962,213858702778378),(1964,12953493683),(1966,1013430876934668495),(1968,136905372737737),(1969,1121528813467697312),(1970,123709823328401),(1971,1053962173465280650),(1972,132505043869801),(1973,9187564045425673085073),(1975,8634058125025498710151),(1979,2176950012070290743302),(1980,1121520016837288081),(1983,9187491980133442781341),(1984,1121520016233332893),(1986,1675403390463221812),(1987,27179474962),(1990,1085491220019650705),(1991,1013430876330533009),(1993,1121528812595183789),(1994,1121528812594897041),(1995,12765664862997775466522),(1998,9150638968851158327395),(2002,106115490029721),(2005,1121520016166199441),(2011,1359918),(2012,401447),(2016,1687696),(2021,1179695),(2026,136905372598441),(2027,1121528812259319953),(2029,1558304301049856011),(2031,1121515068766724249),(2035,3408064),(2038,8265136755452319170704),(2039,1080983767806246939),(2041,113262180384815),(2042,1053947876390813729),(2043,1425487),(2047,1121528813870317752),(2051,1080983769819512859),(2063,8154420235271450837128),(2065,9150269686871960772624),(2066,75263491412736369298186390),(2069,111829881506892948957519927),(2075,837755299107913761),(2076,108203104088588605979025455),(2077,126457662455855),(2079,86446239810705904330080278),(2082,113262181335098),(2083,8855491099955487432747),(2085,106115221364881),(2087,1179727),(2088,837755302261776400),(2094,1117012566838542363),(2102,117657945514073),(2103,8892393606850322595992),(2104,1121502421430018193),(2109,9150548933144977547322),(2113,981868291314892833),(2114,14630215707),(2115,14631256091),(2129,15503646766),(2130,842273747645841542),(2133,1117025214444388398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c18f82831ce9 0x27743d08ad51a82 0x2d8c00e83470226 0x3644a886050652) (w 0x20744a489571ce2 0x3f9c3d8882d101a 0x178c00086910d2a 0x76024895d0052)) (q (w 0x105a014c56d1249 0x7448140498e16 0x36607587b2803b 0x44e00e8297210d) (w 0xc6e4d08a1707ad 0x1d4143828315e1 0x3d541ad434795e6 0x1b1c034855500d6))) (q (q (w 0x1ae035820286a7 0x35ac1478e1d0d79 0x28c20f5c06103d6 0x3ab41ef831f03b6) (w 0xffc01d839683b7 0x34bc1738bc90e52 0xc6a101c46f04ba 0x36c63f888f1422)) (q (w 0xc6e06988d110e6 0x7ac461822f0ea5 0x121c0d083dc83d7 0x38c38e806b10fa) (w 0x22cc0f589250606 0x82c49f80610322 0x1fec3d889330026 0x1b1c49d873d0d22)))) (q (q (q (w 0x13fc5d684dc83d7 0x2a6c5be8af50cda 0x245403a880512a2 0x24ec3f789330026) (w 0x2262117c5250d8e 0xadc11743559182 0x255c4a486c701a6 0x44c477895d03d6)) (q (w 0x1762117c001003a 0x182c0ed83751f0a 0x202441f877104e2 0x2d8c39a872b0396) (w 0x245472f80751462 0xb8c4a489330ea6 0x1ac49f887d1182 0x249418180e30f06))) (q (q (w 0x740f58957045e 0x210c3d888ef0026 0x24ec3f7873d0d22 0x1a439f8695101a) (w 0x44a486c701a6 0x255a0edc11312ba 0x3441a3893f180e 0x34649989150122)) (q (w 0x23c031803507ad 0x68406889a1011a 0x1ac44c887d1422 0x38406d89251166) (w 0x76c46c87650352 0x4c3d8873d01a6 0x2574348893b0d8e 0xa5c4778113003a))))) (q (q (q (q (w 0x34bc461401d803a 0x323c4238b3a80c7 0x28443ce406b895e 0x421c0bc80d30b9e) (w 0x3467ed8f54811b 0x221200ec01d1205 0x137406e81139eca 0x13fc2d487350fb6)) (q (w 0x39242ec80750136 0x23ec20b88f10332 0x236c47a81110026 0x164a0edc93b0fde) (w 0xf7c1678a5301d2 0x1fbc3f187d10db6 0x114c27840e99276 0x4bc00e41eb8ce2))) (q (q (w 0x16642478476845f 0x7ac3e1427187be 0x226479e8b6e83d7 0x740c3818b10fa) (w 0x5b200ec903045e 0xe5409881570106 0xb6429086c713ee 0x14fc7ff8b6d01a6)) (q (w 0x24ec39e8565128a 0x7420c80cf1bca 0x1b2476486ac8107 0x55e34a883716da) (w 0x1604271896d00ad 0x2ca430181570a8e 0x121c25c8083124a 0x743218fc1161a)))) (q (q (q (w 0x3f0441782ae80af 0x15e00e8057100a 0xeea041c013068d 0x20c3634157850e) (w 0x245447788d9210e 0x15e02b882f12ae 0x55a041cc4311b9 0xcac1544157861e)) (q (w 0xf242ee885d045f 0x43c15389251486 0x1ec06980791186 0x23bc48a89490222) (w 0x1e1435e410f803a 0x19b41ba82150006 0x20145be88df04da 0x1d4c00980751186))) (q (q (w 0x51417189150222 0x24cc02b810f11de 0x24942a68436821f 0xaa64e98e50854f) (w 0x1a82087c10f127d 0x3b9417642b7819a 0x230c14d83a913c6 0x1ce40a2875311b2)) (q (w 0x24cc034873f0d2a 0x2014087865911de 0x2a6c03a85e4868f 0x1fbc4a888d9122a) (w 0x24cc477893b0222 0x24fc087834706b7 0x33c2b786d2821f 0x30944bb853e868f)))))) (q (q (q (q (q (w 0x2d421b6ce070812 0x379a1cac4e10aca 0x379456d43978ade 0x2c521803910fa) (w 0x1afc580863900e2 0x43c4178397072a 0x183201ccff7003a 0x308439a43a99a86)) (q (w 0x1c6424484730752 0x1d403c893b0fc6 0xeee6a1848c8753 0xf7c5f78c210e6a) (w 0x1e403a83a91292 0x249449d87e30fa2 0x1cd201cc82f0072 0x1b1c03c8ec31172))) (q (q (w 0x385c5fb855b09e6 0xec385855f11ce 0x2c040b3800b1106 0x25b42a387190d7e) (w 0xa9c34a88370106 0x1fec3e887e3103a 0x24ec7f388c30a0a 0x3fcc38c896d0d22)) (q (w 0x7447288e90106 0xcd4343403b8b16 0x31bc5fc81ea8107 0x1c2c1ce855f1282) (w 0xa1c1418167111e 0x12c65885470a0a 0x1afc37089430eb2 0x1a4441687fb0f62)))) (q (q (q (w 0x1fec65889568097 0x7342ad41eb8d22 0x18145fb88990d9e 0x1c842a3816712a2) (w 0x1d438581eb12ae 0x3f9c40e86bf00f2 0x20bc01c803b0096 0x21a01dc01d021e)) (q (w 0x5841dd815d0912 0x24ec3f183df1842 0x12444fa80868097 0xf7c34887fb0096) (w 0x308403c80750e6a 0x252449d87e307be 0x162c01c803b124a 0xa5c48a882f021e))) (q (q (w 0x135a01cc93f021e 0x102c206836d0612 0xee477801d11b2 0x3ac579807b0dd9) (w 0xeb446c89150cb2 0x1a439c873f016a 0x23bc01d89250d2a 0x12244fa403b803a)) (q (w 0x1d4150873507ca 0x1e42a68c2100aa 0x64c1ef80eb0f7e 0x1fec47288dd118a) (w 0x24ec3f1873d0d22 0x4f40ff869a8097 0x3ac3df804512d6 0x1ce449d873d0536))))) (q (q (q (q (w 0x90c3d040878d2a 0x10bc0e88ea5187e 0xaf4519865d02a6 0x1a8c0e4866f0c5a) (w 0x9747ea85371f2a 0x239c70b90451bca 0x2314038870b10ce 0x54e1ca88e511ba)) (q (w 0x1814079821b05c9 0x20dc40689491466 0x14dc33789510d2a 0x1b8438588d910fa) (w 0xe540a980710d12 0x23620a9c915072e 0x24940258915010e 0xec7f3881d02a6))) (q (q (w 0xee01c810f003a 0x50403b837715e1 0x1ec40ab86471a82 0x132c5e2404b8d22) (w 0x352a043cb51159a 0xe446c4153960e 0x23bc093895682c3 0xee48a803b02c2)) (q (w 0x190c25f8715055d 0x59e14b810e82c3 0x22641428987162d 0x64e34a87390ada) (w 0x17ec52b825313ed 0x58c28885cc839b 0x94c29f85fb15be 0x7e40b141eb81a6)))) (q (q (q (w 0x58e0f589f70356 0x1cf40b1819311dd 0xc2445741939276 0x1ce43e68e7903f3) (w 0x5c452042a18d2a 0x1c415088e110ce 0x3ac3df89f715de 0x24ec39e8193124a)) (q (w 0x70a0b8c05b11b2 0x64e46181ab173e 0x27cc23c807b13ee 0x24ec39e81cd0ada) (w 0x5c60b8809100b6 0x64e2ba903f0325 0x3ac49d86c70e7a 0x16c46c8171124a))) (q (q (w 0x17ec1f88ac082e3 0x34c129847919b2 0xdb60ff8660854f 0x39e41798075027a) (w 0x185415381df0d8e 0x1e434a87390536 0xc244579022873b 0xe742b6828500e2)) (q (w 0xea634a873902e2 0x1b1c6b885bd14ad 0x25c14243bd854e 0x1ce41d483bd0ada) (w 0x93a142c1710d2a 0x1c443381b30876 0xea646e81df1186 0xf0e1428171054e))))))) (q (q (q (q (q (q (w 0xf0c2b684790751 0x25a142c171050a 0x77403d8d690876 0x540ff872b0ee2) (w 0x1ce401e813d008a 0xa6c2b886950d8e 0x22f40b441dd81d6 0x1c4433843b1106)) (q (w 0x24940ee88dd11da 0x7760b88615050a 0x66e2fd819b1581 0x77602d81dd11b1) (w 0xa5a0cdc1b30335 0x58a0b8c17103ba 0x12f443341638ad6 0x3ac0c987be83bb))) (q (q (w 0x24ec39e8163124a 0x58e02d88d902e2 0xe741d44193852e 0x5c42b582a7077a) (w 0x35a2142c19302c6 0x95612a88551ef2 0x3ac153c29b0a29 0x6cc0e2439d924a)) (q (w 0xe7446e807110ce 0x249407582551186 0x64c0b18171050a 0x343a0b1c05b11b2) (w 0x27dc4378bf120e2 0x1cf43e6807f147a 0x30b443e41719276 0x132c57a8aa900e2)))) (q (q (q (w 0x24ec3f7805b0a7e 0x25443c7891501a6 0x23bc0b8880501b6 0x15844a6819c8327) (w 0x1fec47087c100f2 0x5c43328aef007a 0x249407586c70d22 0x24fa0c9c1630326)) (q (w 0x24540cec05b076a 0x237212ac19302c6 0x138c12a88e10882 0x64e0c9816300b6) (w 0x220467d8c2d06b9 0x233446488c50826 0x58c02d8193119e 0x1bf41a188988327))) (q (q (w 0x14fc26586b10d92 0x34c34a88370f1e 0x3ac06d892504ab 0x5c60c9829b02e2) (w 0x219c1698c2d1105 0x1d42b080710e6a 0xdc05289ae850b 0xd0c788853f17fa)) (q (w 0x24944418547183e 0x34c07580db0dde 0x238446e8079050a 0x64c0b1817111c6) (w 0x4f400a8314806f 0x40fc179905d15de 0x1ce449d873d0d8e 0x620b8c29b0d2a))))) (q (q (q (q (w 0x6fc18686070c8e 0x244c4848191070a 0x1ccc3d48771033a 0x91401f8f550e56) (w 0xec40a289831056 0x1a5441b87390c2a 0x6607380e10536 0x6449383b5120d)) (q (w 0x58c30a805b02e2 0x10b200cc0370326 0x11042b08727117e 0x174c4a6807900ea) (w 0x23b447188e111ba 0x1a443fd80370032 0x16c46c816300b6 0x230c67089828033))) (q (q (w 0xde477807b02ee 0x1ec39c850f1185 0xdc477829b0d2a 0x6600c8297122a) (w 0x15cc3af8c110a7d 0x238c446829b0686 0x58e7a4885e806f 0x58c0d38df10385)) (q (w 0x4f41b682f282c7 0x248a0b8c29b1cf2 0x343c5f840198032 0x67619e80188327) (w 0x151c24186270cc9 0x6fe1c983f309be 0x5c0b481711105 0x15f452489050a8e)))) (q (q (q (w 0x1ce449d87e30356 0x41742ba803d0d2a 0x19942a785c2802f 0x270a0b4c9250d8e) (w 0x15f41d7890507b2 0x6fc4928169002e 0x1cf43f1857520ba 0x6430a893b0d8e)) (q (w 0x189c49f4017833a 0xfcc26f848302d3 0x25b20e1c3930a8e 0x70c00c42859352) (w 0xc8c4f682c88387 0x23b412d88830362 0x1454137829b0396 0x249434a8739127e))) (q (q (w 0xa16362828485a7 0x178c28a829b0e3e 0x5c0e1801905a6 0x31c0b742d3833a) (w 0x1e444f488a70b7e 0x24dc14d81371a8e 0x1c2c02d88e310e2 0x6c413f40c78262)) (q (w 0x5be2a3819b1526 0x9fe36289c310f9 0x1b1c03780c702de 0x67400b81c30032) (w 0xc92063c2d31186 0x9947c382c50f36 0x39e409e821f0f22 0x199c2a785510536)))))) (q (q (q (q (q (w 0x254414285e3124a 0x1b1c39c877d0e16 0x641d8869500d2 0x230c0ce80170386) (w 0x350a00bc0c705a6 0x33ac496826110da 0xc2400a8fff02e2 0x23842a38e79008a)) (q (w 0x279c34285c30cca 0x27dc01e81bf124a 0x185402d833d0d8e 0x1cf4348801908de) (w 0x5c34a87391276 0xdc3138bba818f 0xe4c2a3856b184a 0x34c07580db124a))) (q (q (w 0x5c34a88370032 0x15941be4037818e 0xa6c477416f8726 0xac461819d8a2a) (w 0x309c4f38ac11f1e 0xdc063870b075a 0x6720e1c019002e 0x1e5c192419d806e)) (q (w 0x1e440ff82c50e4e 0xa6c73c813d008a 0x3bf4616886683ff 0x230c03b806f03fe) (w 0x24fc1428551033a 0x5bc49281c312a2 0xf438583ad184e 0x1ce406380370d8e)))) (q (q (q (w 0xec400b86e10d2a 0x6c454940178032 0x5e00b8922806f 0x2e12063c2971b45) (w 0x5c14b419d8a2e 0x642a782848387 0x2142169c92303ff 0xc5c36281cb18f6)) (q (w 0x15f4445855704b6 0x1a5436387390aea 0x44449882d3124e 0x249407581c30032) (w 0x7fc49242d39246 0x7fe16988ed1246 0x96c1618015161d 0x220c45e861f13c2))) (q (q (w 0x1ce401e8cb30afa 0x7fc47186950d8e 0x3ac16988ed11c2 0x248c00b8019124a) (w 0x6fc36341ff8386 0x640e181ff0fd2 0x263c39a8da6837f 0xebc46141ff843e)) (q (w 0xd0c0d18e6f17e6 0xb4e44582c38392 0xb4c0a282c31df9 0x151c2a889671e22) (w 0x1cf44f38665050a 0x3ac363893b0aea 0x248c00b8019124a 0x6fc22e81c3037e))))) (q (q (q (q (w 0x6c42bb40178032 0x6c62dc89128033 0x2b420dfcf490ae9 0x70e2578c590356) (w 0xa168118071012d 0x7ae0f5856d08f1 0xb0e49286dd02dd 0x3ac0bd81730955)) (q (w 0xb4e46c8033124a 0xc56477805b002e 0x124a18bcec900a9 0x22ca109c3430426) (w 0x420c437857d02fe 0xc960bd8a488647 0x5fc441857d1139 0x2b0219ec867030a))) (q (q (w 0xd760cd85030af6 0xdb62fe8ae3098d 0x5fc4418f471139 0xb4a1bec17b030a) (w 0x13045d2439d80b6 0x6140be8867113a 0x24da1d4c0191106 0x11446a1405380a6)) (q (w 0x121449f8ded0d8a 0x7fc40384250c12 0x277c14c8f870e6a 0x1dc34b881d0c2a) (w 0x249446c817300e6 0x16c18a88c30066 0xc54402801700a6 0x6340b18df8862b)))) (q (q (q (w 0xc5400b893f0312 0xd8218ac8c30ea6 0x72c10a82f10af2 0x3ac0bd826f04da) (w 0x1a439f86950e72 0x16c46c8033124a 0xc5400b8173076b 0x6345738866862b)) (q (w 0xc5447190371946 0x151c52a4315802e 0x1bc13f887d077b 0x5c46188d902f6) (w 0x230c3a9831500b6 0x4ee0bd813a84ff 0x5c0bd81c504fd 0x32ec0ea8948802f))) (q (q (w 0x23640e2c29b0c8e 0x16c00b86950e72 0x1ccc3d6427f92a2 0xf0e52f8cba862b) (w 0x9d613c827514c9 0x9e6461827f052d 0xf3e0ea8bb505e1 0x5cc4ff83731292)) (q (w 0x23640bd86950e72 0xb0446643db80b6 0x9fc4a8805b1b46 0x1fe2160c2791186) (w 0x1cc4ab821f04ea 0x1b1c4ef80e705d6 0x230c4a882c1210e 0x19cc1c2427984f2)))))))) (q (q (q (q (q (q (q (w 0x250c30481831bda 0xf3c40387ad126a 0xdcc39c881d1f0e 0x1a5434b82910532) (w 0x5cc07589df13fe 0x5ec019892511b2 0xec4461827f04f2 0x9e64a8801700b6)) (q (w 0x26c165863314cd 0xd7c35986af0ac6 0x1cfc34a8837101a 0x223a13fc0d300d2) (w 0xb0600b8a451e92 0x1acc357850109b5 0x1f6c160860506bf 0x3ac07380db19d6))) (q (q (w 0x51434a88370583 0x28ca1eec29b027a 0x1abc16386730436 0x5439981710c0a) (w 0x9741ee8e7905e6 0x50434a88370e72 0xa5c4ab829b027a 0x421c491827912a2)) (q (w 0x1f64535835e858f 0xa6c4c182230006 0x1a5441b858b052e 0x1e3c638895c8007) (w 0x3d54165827f0e5e 0x181412282230d5e 0x2034415829b1306 0x36c0738695106e)))) (q (q (q (w 0x49461c42238d8e 0x34c3c78343185a 0x1f5c0688a06824b 0x257441a855d0ab2) (w 0x64445981a3024a 0x88c4998899102e 0x1efc3f7893f12a2 0x36c070893b0e7a)) (q (w 0xc4a489570d8e 0x1b1c49280e101ce 0x1cf44a882c70f7e 0xe00b89231276) (w 0x34620f8f491151 0x84a092c0eb0955 0x3c0a109c6990762 0x5ec0558893173e))) (q (q (w 0x58c45840ab8d32 0x84c18480ab151a 0x60c06881890d32 0xcc492893f031a) (w 0xe00b82790006 0x36c12a40ab8e16 0x2ac84340d18536 0xfc122804682c7)) (q (w 0x4c415898301c2 0x97436388d9008f 0x58c001805b0cb2 0xbca0b1c003100a) (w 0xf0a0c1c07b1db2 0x1ce4461805b028a 0x95614d80170d2a 0x24c413cc1910709))))) (q (q (q (q (w 0x9fc76a821c84ff 0x352c3d482c501a2 0x249410b82630e4e 0x260c07080e700e6) (w 0x95436387bf1056 0x230c1d8829b0156 0x1a5439c893b0e7a 0x9d43d740ab82c6)) (q (w 0x5dc179807706b2 0x5044be900714be 0x1a5439c805b028a 0x87600b80690efa) (w 0xc6c2e781d51a79 0x1cc49287b70ea6 0x1efc06980e101ce 0xa5c10e806f0d8e))) (q (q (w 0xc32c805b0156 0x203449d873d1186 0x2ae00b81630d2a 0x230c6a9829b1975) (w 0x5c34a873900b6 0x1cbc76a893c843b 0xb1410b8f5501a2 0x874415898300e6)) (q (w 0x1146a5807d124a 0x354c34a87390536 0x5c0b188c30156 0x1f6001880500b6) (w 0x248a055c55d0ea1 0x4c4092407d80fa 0x16c169807c81a3 0x58e03c85e680fb)))) (q (q (q (w 0x72c31f857905e1 0x1ce4136826f042a 0x92456b42178d2a 0xc03e8804843b) (w 0x51414d82c08007 0x1ce441b850f027a 0x254403ec29b0d2a 0x9b410a86bc84ab)) (q (w 0x95614d825504eb 0x8540138c67131d 0x94136826f0236 0x16c6d98da319f6) (w 0x14a43b4411b802e 0x25b427d8451080a 0x28cc4c7870716ce 0x8540e5848714fa))) (q (q (w 0x33ec136826f09da 0x46c36380710026 0x36cc4328695101a 0x5c02d825511a2) (w 0x2aa208dc00312a2 0x6fe02d8297037e 0xf1c4188a5b047d 0x9bc0e582f10612)) (q (w 0x5c34a873904da 0xc08d8145037e 0x2abc37b8a3e8237 0xdcc6888e27078e) (w 0x854066863f0d3a 0x3ac492826d04de 0x8fe00b805b0d8e 0x31a08dc0030236)))))) (q (q (q (q (q (w 0x46c49140c780b6 0x95625984ec8237 0x1f614d807d04e9 0x64e5f98d970325) (w 0x2344137875d04d9 0x1f600b805b00fa 0x372472982fb1161 0xf1c5f9904b1062)) (q (w 0x9b40e582f10612 0x6fc34a873904de 0x6fe11f8137028a 0x64c02d82970fa5) (w 0xc08d807d037e 0x1ce40e2407d92a2 0xeba08dc0170d2a 0x24ec39e8177052e))) (q (q (w 0x28da0c9c8c30236 0x339c50883d9188e 0x36c492885f0b9e 0xbac439886b01a6) (w 0x1ec03786c70f7e 0x24ec39e819313be 0x46c00b8695101a 0xa5c57741939186)) (q (w 0x16320dfc11b00f6 0x6fc2598c0b0cde 0x17a430e41bf843e 0x81413c8929120e) (w 0x1dfc3d48249051a 0x1cc7aa87f9052e 0xa4417580d3124a 0x1ec4ff86c70f7e)))) (q (q (q (w 0x64c03f81bf13be 0x1a5439e880d0236 0x5c34483b11276 0x22d208dc8c3043e) (w 0x16c5b38ce91ed2 0x1ec21941939186 0x5140a08ceb0f96 0x87c4688a3308a2)) (q (w 0x23220dfc01700b6 0x6fc03d81051816 0x19bc406819303ae 0x36cc5198695131e) (w 0x46c46888c3043e 0x31a082c05b002e 0x1b1a063c1050236 0x64e4ef89ff0546))) (q (q (w 0x230c08d8105018e 0x1f6001895100fa 0x29dc1e383731e41 0x1cfc34a87390536) (w 0x248c03e880500d2 0xbcc3858a5e818f 0x1a5439c81771186 0x352a082c29b028a)) (q (w 0x1ce41b982631782 0x230c34a89831056 0x5c03e80c7020a 0x236403e880500b6) (w 0xe7403ec93f00b6 0x2b646cb8d84818f 0x4160bd86990796 0x21cc48584250f01))))) (q (q (q (q (w 0x1dc03983cf03fe 0x27fc03d829906e6 0x1a5439c817313be 0xc4a881051186) (w 0x2494075801702f6 0x63402d88d90066 0x221a082c0c700fa 0xcfc12a8e05131a)) (q (w 0x2b640e48a991896 0x5ec34c821313a6 0x2364019892501d6 0x5cc03e411b80b6) (w 0xf141b984cc837f 0xbc43db83091bee 0x16c4858ed901ca 0x71634a880d0e72))) (q (q (w 0x23c20a802f07fd 0x21cc2598eff0906 0xbe019817b083e 0x3e1c0e0821d0999) (w 0xbc43db82911bee 0xbc0ea80e505e6 0x1ec03b8073038a 0x1a439c880d0efa)) (q (w 0x2494075817b0d2a 0x6fc02d88d90066 0x41432c811b1186 0x5c0c68189018e) (w 0x23bc49f807d0006 0x1ff420285b28007 0x1cd40a381f316ce 0x9bc14e81cb1792)))) (q (q (q (w 0x1a443fd858b0a2a 0x10c12e8695101a 0x239447385671c2e 0x17a40f9402f88de) (w 0x3841cd83e68087 0x247a03ec0eb01ce 0x1a5439c82f300ee 0x370c1fa883a811f)) (q (w 0x2a4c6d881e90a82 0x15f435d81070ada 0x3ac23c8253124a 0x2314063c00301a6) (w 0x8cc44140e580b6 0x17142be88ed20f6 0x39438589f713ce 0x1cf446288e50006))) (q (q (w 0x41600b805b1276 0x7245a683391999 0x94c0698d0713a6 0x11e407589250ada) (w 0x3fdc001805b118a 0x78c16a81c88237 0x6cc45783cb13a6 0x1c44618867054a)) (q (w 0xc08288dd00f6 0x2362082c8e9002e 0x24ca0a3c05b018e 0x51c38581050222) (w 0x222c1168232828f 0x444803897d20ba 0x15b401b41898d8e 0xc0758479124a))))))) (q (q (q (q (q (q (w 0x10446c58a28806f 0x2b7c70584c7083a 0x10ec2b6850b0bfe 0x3ac23c8253124a) (w 0x24920c6c0d30006 0xc0dfc0eb03d6 0x71602d88d90e16 0x16c36382a11b45)) (q (w 0x51c0e2870b0006 0x27c49241d7820a 0x15d44be8aef0986 0x5c36381110f9a) (w 0x71438581d70006 0x229204fc105028e 0x242c48980970362 0x1fac4644097921e))) (q (q (w 0x51e2578e4a820b 0xebc0d582c91f19 0x24ec363873d0aea 0x1c2c07281471186) (w 0x39604f8003095e 0x12bc3de84791245 0x42143638003013e 0x1a82072c70b01ca)) (q (w 0xc25780e50cf6 0x16c27640e5813e 0x24920a3c003095e 0x6ac62c8867049e) (w 0x230c4fb807114a6 0x46c03d873d0fc6 0x239446e88e11276 0x39438580170006)))) (q (q (q (w 0x77c461409f813e 0xc0f58003054e 0x1f340fc85708237 0xa6c08d892501d6) (w 0x16c04f88d90006 0x27e40280e50e16 0x238419e83bd0d05 0x396019892502f6)) (q (w 0x5ec0a28cc70645 0xcc49280eb01ca 0xc04f805b11b2 0xc38580e50956) (w 0xcc49280eb02f6 0x39602d809f11b2 0x1c42a3819b10cd 0xc47288dd131a))) (q (q (w 0xcc46c892501d6 0x237208dc01700b6 0x66e47288e114a6 0x1c2c0cd81730249) (w 0x5ec072893b0fc6 0xcc49280eb002e 0x201402d809f11b2 0x2c7c7818164813f)) (q (w 0x2b7c26385bd083a 0x3960bd85ff0bf6 0x219a092c07b012d 0x3cf4092416586fa) (w 0x49625e86911086 0x146c36381311a25 0x331c06384a30363 0x17f42fd8159004a))))) (q (q (q (q (w 0x71600181ab0b7a 0x634038898d1005 0x17ec2a381c511ba 0x239400181ab0b7a) (w 0x71602d88c5002e 0x704242867314e1 0x385c0f98df707b2 0x219c0368733161e)) (q (w 0xbc418482bf115e 0x27409a826f0396 0x1e5406385150d8e 0x207434a880d00d2) (w 0x5c47280030d2e 0x27c473805b118a 0x2767378e5280db 0x1c443381b3054a))) (q (q (w 0x71444e806d11ba 0xc04f801711d2 0x4d6153829680db 0xa6c14b41c5831a) (w 0x2364063813483af 0x1b209ac06d00b6 0x272036c135038a 0x232467d82a50fd6)) (q (w 0x27c00b813500da 0x3bb2036c00300b6 0x5645cf851b0276 0x32458885fd163e) (w 0x5ec6818a9319c6 0xf2c3748296813b 0x32639f8795115e 0x11642d380d1052d)))) (q (q (q (w 0x358c26580c906da 0x1a42fd85fd0a8e 0x27c2064c93b0fc6 0x392068c43b06ba) (w 0x34458f8b111cde 0x46c06485bb0b7a 0xcc49288d9013a 0x16c001806d02f6)) (q (w 0x2b840d8858680db 0x171401b8ae31f1e 0x16f453f89e71492 0x16c00188d90356) (w 0x331c015409d804a 0xdc46c40c98006 0x32604e805b0192 0x6cc015803715d9))) (q (q (w 0x16c001809d0192 0x2242064c06d1186 0xcf41ed887d030a 0x3ac00b809f0006) (w 0x16c46c8033124a 0x2c4432b83d91386 0x23645498ce30a8e 0x3240bd8033124a)) (q (w 0x1b4461805b0006 0x60c0eb8ff28193 0x16c0348795031a 0x32403688c3002e) (w 0x1b4461805b19d2 0x1084560406d8192 0x6cc2588a551f1e 0xae04e80030056)))))) (q (q (q (q (q (w 0x6cc01580371169 0x1b40a388c304d6 0x6cc58f800300b6 0x6425786e704d6) (w 0x6e2015c00300da 0xe741d44037850a 0x11e47c68297006e 0x23640d585bd1636)) (q (w 0x1b400c805b0b16 0x27c201bc02b0006 0x1b400c809d8b06 0x4142064c0370006) (w 0x3463638d7100e2 0x6cc06882530209 0xc02d802b0192 0x5ec04e402b806e))) (q (q (w 0x1b400c80370056 0x8cc47640198006 0xae47288e91106 0xde0d584b115a1) (w 0x1bc5d8902305e1 0xf6401b87a51186 0x249403486570f2a 0x29242e284790a8e)) (q (w 0x23640d589e70afa 0x5c00c800300b6 0x3ac0144037813e 0x31c363402988f2) (w 0x642ba805b11b2 0x5f4445406d806e 0x116c2cb8b7b1622 0x195c1ec847d084a)))) (q (q (q (w 0x29547c785470b52 0x642ba817b0962 0x24ec3f7892511b2 0x276001805b0066) (w 0x230c73783e104d9 0x27465c833d07b6 0xcc49288d901d6 0x16c01b806d02f6)) (q (w 0xde04f80170006 0x232c2a381890055 0x3cf425e8a41124a 0x23640d580190986) (w 0x1b600b800300b6 0x11e4075850b1249 0xc0d5805b11b2 0x1f346b38aee813b))) (q (q (w 0x64036809d02f2 0x1b649d873d006e 0x2634015897d0769 0x49404b85471186) (w 0x6479e84bd1482 0x1a4442181ab006e 0xcc49280eb002e 0xc02d88d900da)) (q (w 0x420c0a28216802f 0x5c0b28d791e8e 0x1b4019892501d6 0xc02d88d90356) (w 0x249200bc0370032 0x1b1c23c80eb020e 0x6400b85750006 0x1732015c05b11b2))))) (q (q (q (q (w 0x7342ff8adf1c16 0x24ec363873d0052 0x5c2ba80370006 0xac67d802b0032) (w 0x1b1a015c03700b6 0x1b667d800304a6 0xc02d802b0366 0x6400b8575006e)) (q (w 0x29847a682f08057 0x111445783cb0612 0x3ac034879502f6 0x16c46c8033124a) (w 0xac00b80370006 0xd2a00bc0371f82 0xf341e586a505aa 0x316402d84c11f1a))) (q (q (w 0x70a015c1ab1636 0x25e0d58b1b0b8a 0x2764f987cd1acd 0x35a4461821702c9) (w 0x25c04e8173018f 0x6ac62c84790056 0xc02d809f11b2 0xa015c0170032)) (q (w 0x14f204ec017065a 0x144480f883b0042 0x1cf40e689e51b62 0x34c0148479124a) (w 0x16c36389bf1276 0x5c135802b0aea 0x33ec04e80030032 0x5c135805b013a)))) (q (q (q (w 0xcb406340218006 0xcc49288d901d6 0xc02d826b0042 0x640158575002e) (w 0x6cc01b806c802f 0xac2ba801702f6 0xe001805b0032 0xd8a00bc24b14d9)) (q (w 0x1cfc14a823b0b22 0x13ac3ad401980d2 0x5e00b8dec8043 0xa62a3839312d1) (w 0xae44c81031265 0x209a014c0291c09 0x245472f8933092a 0x230a01bc95710fa))) (q (q (w 0x8dc461406d83c2 0x27e0f788c2813b 0x230a063c2351185 0x28d446140c983ca) (w 0x40e12e81f481cb 0x31a2082c25d1a65 0x2764461410784ba 0x49652188c28237)) (q (w 0x47a09aca631185 0x387c461411f84ba 0x51e12e85e08277 0x230a0b2cdef1185) (w 0x3734461418387f2 0x62667288c2830b 0x4220c6c5dd1185 0x2f1c461410984ba))))))))) (q (q (q (q (q (q (q (q (w 0x6e612e89ca8363 0x230a0e1cf4b1185 0x9741d141c59ca2 0x75e74788c2839b) (w 0x230a0efcf271185 0x27f446141e19b72 0x53e0a788c283c7 0x230a0f2c5151185)) (q (w 0x954461402f805e 0x7ae15488c283d3 0x230a041c0831185 0xb9c46141ef8406) (w 0x7d658088c283e7 0xe420fcc0331249 0x720ffc6032056 0x1243df42038006))) (q (q (w 0x19d427740498006 0x170c7bb90071a86 0x1c2c6758bc90cca 0x11401e813d002a) (w 0x249423787bf01d6 0x1ebc01f843c840b 0xc6bd421791ca 0x1efc00a8f76843b)) (q (w 0xc2c10b422d808a 0x248413e8d4102ae 0x1ec400188db11d2 0x85e034877d0d22) (w 0x18744da862d0e05 0x150c29f83d90996 0x1a43ca82f301a6 0x240a119c695101a)))) (q (q (q (w 0x44473e42358006 0x8cc2b98884846f 0x249411b82e901b6 0x1a44d1829b0092) (w 0xc2400188f90406 0x1cbc79880468093 0x1ecc124837501ce 0x1b1a073c5d512b2)) (q (w 0x1cbc17481d91e62 0x1e842b983770466 0xc2c16e8899040a 0x55c07383090622) (w 0x24fc4a489570076 0x268c3ca873f046a 0x1a4403487b1105a 0xa6c10186590006))) (q (q (w 0x12477c41d991de 0x1a43ca800311f2 0x1cc03b8af08093 0x1ec4360815706ee) (w 0x85c02489570d22 0x7660ec80498cb2 0x764102c003025d 0x220c188855483b3)) (q (w 0x85e7d5857d10ce 0x17ec11bc4190b39 0x1b1a11dc56b077e 0x1c2c023d087008e) (w 0x92e477823f8cb2 0x772127ca4110f9 0x7760bd84fd0316 0x74e0fc908703a5))))) (q (q (q (q (w 0x9560bd8f7f0259 0x76438581d303b9 0x92c0ecc2350406 0x77446d40498092) (w 0x76402441dd8006 0x7662be888a8093 0x58a024c0491009 0x58e0fc88f701d6)) (q (w 0x7540398f5502a5 0x1c2c4a489330222 0x1e543be88ef047e 0x54e402823500d2) (w 0x1f9418880df0a3d 0x1c02015c02b1132 0x37e2c0819d1846 0x32da11fc20502a5))) (q (q (w 0xad212ec1b50f72 0xe541eb426d82f6 0x1e32137cc251bce 0x1ec444c83110cee) (w 0x13046b342758d22 0x9e646e839716aa 0x80a13fc85710f9 0xa160a9823f03ba)) (q (w 0x1c2c14285db096d 0x54c0bd8b1b0006 0x20140248203047e 0x23d42a7801a8093) (w 0x12200dc90111ee 0x1e9a078c00301e2 0x352c1bb837503fa 0x1a43ca89dd12b2)))) (q (q (q (w 0x7fc47a41538536 0x7f6024800311b6 0xc46d803b11c5 0x11a11fc003177e) (w 0x16047ef40478cb2 0x24fa142c88b0392 0x11c477402b8056 0xa36102824a808f)) (q (w 0x35040ab830b1595 0x240c14d89571616 0x185432c800311de 0x1a443d886e10092) (w 0xa460788695106e 0x8f2146c28d040a 0x8f62c08fff1956 0xa6c11e802b1205))) (q (q (w 0xe7c70688ef124a 0x3c4146870b0006 0x15c481402b8092 0xac38580490006) (w 0x8f477f80808057 0x7f202bc6431c1a 0x3dac433408181fe 0x238c198819f047a)) (q (w 0x3fc0ff41fd8006 0x2040fe818f124e 0xcc0fc8057016a 0xc385828d0056) (w 0x11a015c0f10092 0x3bcc023c70b0522 0x814015804901e2 0x15e12a81e68057)))))) (q (q (q (q (q (w 0x1304184827f0495 0x30d47ff87050bf2 0x11c078802b0c86 0x8d2023c2350092) (w 0x774385804983a6 0x201402380f10056 0x3ac01787be8057 0x1a44d188e911c6)) (q (w 0x14ea017c9250056 0xfd416d8023184a 0x15cc010402399ce 0x221406d81e4808f) (w 0xa6c005804704ea 0x80c001802311de 0xbe0178023804a 0x5c4212821b151d))) (q (q (w 0x50400a872915e2 0x268c07587bf008a 0x1a5c40e80690f2a 0x18143684047924a) (w 0x5040b8830b1072 0x3ac3df896b1e62 0xa6c03487951346 0x2544040c695106e)) (q (w 0x79207fc90301e3 0xbc14d80ff01da 0xac0018023124a 0x2422011c2030dc2) (w 0xc01d8939024e 0x8c11f8903005f 0x88c08a40238006 0x23e447e841711f6)))) (q (q (q (w 0xac34a88370006 0x421c11140ed8536 0x3407840ff9292 0x55c07f8925008e) (w 0x1ec4076895112ae 0x80c370802b0d22 0x8d2006c8ef0046 0xc011800d021e)) (q (w 0x10a006c003025e 0x1b1c49280d305d6 0xac03489a30f7e 0x10e54089428047) (w 0x6a4447857d1151 0x2492023c1530622 0xc2c3af8283045a 0x277427387a10612))) (q (q (w 0xc2be843b0bb6 0x1a43ca89a305c6 0x9d434887b102ae 0x20dc30286af0d92) (w 0x11c4ab829b0d2a 0xac11a8951001a 0x49c48540ed91de 0x202078c0430c0a)) (q (w 0x20444928045002a 0x1a43ca82750afe 0x1abc36486b30996 0x20dc481895101e2) (w 0x80c370829b0d2a 0x23bc006802b0006 0x1b745ab408181da 0x1abc5a286c9124a))))) (q (q (q (q (w 0x8c10b857481db 0x1a5441b801d01da 0xac4738e1711ca 0x2384474800311b6) (w 0x57a011c00d0102 0x1abc28084d9007e 0x47434a88370d66 0x10ac32e86710ce6)) (q (w 0x30fa07fc697103a 0x19cc07f8293007e 0x237408e842b0cba 0x239434b881d0046) (w 0x20447088e71c2e 0x1a443d888e902ae 0x8e00188db0056 0x181410180ed1265))) (q (q (w 0x254434a8837008e 0x34040829b1206 0x11e011802b0006 0xe9a076c56b1021) (w 0x1a5441b829b024e 0x1b24076820281ff 0x3fc35986af0996 0x3434a883701e2)) (q (w 0x11c48189510536 0x8c01580030102 0x15c00e402392ae 0x12f443a401d8006) (w 0x11e0bd8ff50316 0x3ac10781ed049d 0x80c48181f90316 0xc011800d003a)))) (q (q (q (w 0x3402488ee801b 0x1a346f6400d8046 0x23ec56284f51c82 0x7617188f911fa) (w 0x75472083b31a95 0x236a011c29b0f22 0x1a43be8003003a 0x1a5c40e8695101a)) (q (w 0x252200ec00d0056 0x23bc011c9510046 0x1df43ca800d003a 0x5c2006c02b00d2) (w 0x1efc00ac141002a 0x200ec04501d6 0x2f940b740018006 0x7600e8924808b))) (q (q (w 0x268c1d6802f008a 0x185401580690f2a 0x3447782350002 0xbcc00a86c6805f) (w 0x34c03487950536 0x1b244da84cb1606 0xc2414d88991e6a 0xbc00e81530622)) (q (w 0x185447782350002 0x1a43ca89a3001a 0x3200ec205002b 0x12f443e40018002) (w 0x360bd8b6f0316 0xc00e82350002 0x12c4a84001802a 0xac00088ef12ae))))))) (q (q (q (q (q (q (w 0xac4a84015846a 0x740b98646803b 0x600088ef002a 0x68402c80af0015) (w 0x21f42d489a11496 0xd4c1a083d107aa 0x15cc8438933011a 0x268c0008203052e)) (q (w 0x6a4459895700d2 0x56477823504ea 0x5449282970ec9 0x1a44d1800105c6) (w 0x8d4000800302ce 0x16f442d4015840a 0x6947c085fb09d2 0x6a4459857f0afa))) (q (q (w 0x54477800105c6 0x1a44d18203046a 0x6477823504ea 0x3e0425e8e0b1015) (w 0x15c006817b11e2 0x540018b6f0406 0x39c49b40018002 0x352c0a981d101e6)) (q (w 0x1a5c40e80690f2a 0xb407e82e4802b 0x2034034873f0c0a 0x20dc14d8697103a) (w 0x5a00ec30f0d2a 0x23e4562821f03aa 0x1a5c40e880d11f6 0x744a440178d2a)))) (q (q (q (w 0x240c4a88015003b 0x80c47786e10d12 0x56001802b0002 0x1a5c40e80f302a5) (w 0x8c00b401d803a 0x1e5400a801791de 0xac00180690efa 0x1b8400e4015840a)) (q (w 0x254400086890406 0x7601588ef046a 0x54001800d0405 0x5a00ac01d046a) (w 0x1a43ca877d0006 0x138a00ac0150056 0x1d7c4928b3701d6 0xa5c1ad4017869a))) (q (q (w 0x8e15b869e803b 0xccc1ec8c470d45 0x3e4c0e4402d94fa 0x15cc1ad8a7d0d4e) (w 0x34c6ee82971422 0xb8c06c87b3124a 0x447780150056 0x3e4c00b81c8805f)) (q (w 0x67406f84a51faa 0xc2400e80150002 0xb8c49f8275005e 0x8d410180150056) (w 0x3164459401591de 0x8d400081a904ea 0x5600a801791de 0x2c6c101401d840a))))) (q (q (q (q (w 0x540bd800316de 0x58200ac001003a 0xf2200ec9bb0e8e 0x25b405a8487166e) (w 0x22642a389db0b02 0x24fc18483111ffe 0x190c30a88ef02a6 0x401583ad046a)) (q (w 0x26ea017c203002a 0xbc01980b50e8e 0x540158003075a 0x2492017c0010406) (w 0x54000839901b2 0x23bc01782350406 0x145c70383d6808b 0xc247ff8e7718ae))) (q (q (w 0x410180450093 0x72022c02f002a 0xc01780450066 0x80c000801505c6) (w 0x2054157887c803b 0x1a443d88147075a 0xeb411a80030092 0x54000801d028e)) (q (w 0xbe015820305c6 0x238c0cf82af10cd 0x51c1d682350006 0xb8c00a8001003a) (w 0x116017802b0406 0x1146f6866f1bbd 0xbc0298697103a 0xb8c00e81470c06)))) (q (q (q (w 0x80c00a802b0002 0x282200bc017003b 0x5ec7b18b0d019e 0x80c00e8c0d002e) (w 0x2364000c001002a 0x3e473f81ea802b 0x1b74329801f0016 0x24ca00bc13b0e16)) (q (w 0x249439484251d1a 0x3f9c50788ef002e 0x1c2c041801f0006 0x1e8200bc0150406) (w 0x1974319868d0082 0x10e40b48480803b 0x2c3b68547184a 0x54101801f004a))) (q (q (w 0xbe6fb80408057 0xae00b802b0791 0x25245b386050039 0x3edc0e5890312a2) (w 0x2034370800312ae 0x109434b881d0d2a 0x54477801f0e52 0x760158203002e)) (q (w 0x78c0e2402b900a 0x1944044800b008b 0xac307801f052e 0x12600a8203003a) (w 0x4c29385cb03dd 0x24cc36385990cda 0x1a443fd8925210e 0x24fc4ab893b0fde)))))) (q (q (q (q (q (w 0xa5c0248729084a 0x7400a801f0056 0x428c00a40138406 0x7aa009c013003b) (w 0xc425a800b0d6a 0xcc001802b9d02 0x126000801311b2 0x1ca42128c750f75)) (q (w 0x12e018803301ea 0x78c34f86c31ecd 0x12c14b86510392 0x14c101860f024a) (w 0xc401980030092 0x74000801311b2 0xa1c15f82268027 0x1e843a689dd0486))) (q (q (w 0xc609b8379012a 0x15ac36e8a3b0de5 0x5e00b88048093 0x20607c84eb1605) (w 0x148417a82f90165 0x10643298acd1222 0x168c2d085f91eba 0x1ca467186df0b4a)) (q (w 0x947db800b0102 0x20c00b80630792 0x20600a82030026 0x5641eb8ec50f89) (w 0x1d0c027800b1eba 0x5c031856b0112 0x4c10180150102 0x13e7328f668027)))) (q (q (q (w 0x19440318013008a 0x80c00b860f052e 0x4e00e80150102 0xe5c6128c6307ad) (w 0x309451d83d6802f 0x19ac34f4081872e 0x63419580170e52 0x4aa00bcb7f003e)) (q (w 0x26b41d58e59017a 0x16045a486b501de 0x20c00b408d866e 0x5e00a80130406) (w 0x2be4718efd12d9 0x26c4453899b11ed 0x6ec05780c10bb6 0x120c24384b3011a))) (q (q (w 0x1ca41ff85a10b4a 0x323c0018c8b0102 0x80c1e480250016 0x5400b80630026) (w 0x4c00b83c9156e 0x5c10183c90fda 0x22400540178026 0x11d40284063809e)) (q (w 0x3e4c7ea81c880a3 0x314159805114fa 0x18a028c805052e 0x201414b80c5008a) (w 0x4c00b8203003e 0x3bcc1d64017802a 0x5a031cd550392 0xaa00bc0152146))))) (q (q (q (q (w 0x2b1a015c03304da 0xc01580570096 0x5c46c82030026 0x53c03140178002) (w 0x80c0418017132a 0x5e00088d90026 0x11400e80510015 0x7c4028297018a)) (q (w 0x4c46c80170406 0xc00840138002 0x1df41ba85c08023 0x9f40348d411616) (w 0x265c2548482802f 0x309408f853e8057 0x34c1688c7f124a 0x24cc03786c710fa))) (q (q (w 0xc7f38a0f210e 0x80c00a801f08de 0x116009870b0cb2 0x99a025c80511de) (w 0x2384450807702ee 0xb0c009846f11c6 0x12c30a86590406 0x56c49940518e16)) (q (w 0x1c2c0258015127e 0x176a025c80500a2 0x1e8443380519f56 0x23a4031c27d00de) (w 0x4c101800311b6 0x201402580450113 0x4c0018062808b 0x1d3a031c8e90406)))) (q (q (q (w 0xc4748d4100a2 0x14610180150026 0x1b1c7f38a0f05a1 0x8d402890871266) (w 0x249432c846f0006 0x11438582030886 0xf5a022c8050096 0xd40a889a1190a)) (q (w 0x3bc6a880b9204a 0x5ec00f8e810016 0xcdc4dd8a7b0066 0x4bc0224035896a) (w 0x9544e2408d8006 0x11404680af846a 0x1b42022c2030006 0x1cc7c38c95107a))) (q (q (w 0x73c3fc408d80ee 0xbbc049807312ea 0xb14477800b06ee 0x1a46a08b0b0efa) (w 0x8d4009827d0002 0x80c00f8957008a 0xc5205ac025002a 0x19cc14f838500ee)) (q (w 0x277c00c81910862 0x23d44c78a3313fe 0x4447b8ac5082e 0x236c47e88f911f6) (w 0x2d400980450006 0x136404c86b28033 0x29bc162808d0ac2 0x24844708fe71a82)))))))) (q (q (q (q (q (w 0x400188e91c2e 0x4c02282030dc2 0x1aa420083e68173 0x17430e82411256) (w 0x1fe4319821f06ae 0x1a5440681cf0382 0x1dc7c3872b0f8e 0x288c448405d80e6)) (q (w 0x1b1c07180d5124a 0x80c14f813d13be 0x17417740bd8026 0x350458582c506ee) (w 0x4c237800104fa 0xd8202ec0690efa 0x401c07982650082 0x250c823894b0086))) (q (q (w 0x20743be80bd00ba 0xc7f380690f3e 0x11400a82030dc2 0x2d400c80b90026) (w 0x421c0c989508033 0x414b88ef00bb 0x6600c80450026 0x2d63a581771141)) (q (w 0x255c00bc975002d 0x23bc00986150002 0x660228019046a 0x268424180591a29) (w 0x1814132804080b3 0x2e6034877d043e 0x1bc43b8fab0575 0x6400982030006)))) (q (q (q (w 0x254405c8948817b 0x1b8411a8d411616 0x22400980450406 0x227a044c019017a) (w 0x21a47d585db0b92 0xc46d801100de 0x142008c2030026 0x22430a8011002e)) (q (w 0x4c0228001017a 0x14614b80178032 0x4602280110031 0x18a044d0870325) (w 0x5c009800100ba 0x4402880450032 0x5e001812f0023 0x6625a80250295))) (q (q (w 0xc0f88255002d 0x460088203002a 0x31fc49280810015 0x283c43e82d1015a) (w 0x24cc0888fe700de 0x7c2378003210e 0x4c3858659002a 0x5e47782030022)) (q (w 0x11607980b913fd 0x1bc43384b31625 0x203400888e51c2e 0x14600980170d2a) (w 0x7c25280810e51 0x10943dd894880bb 0x87c00f800b00ba 0x18e3028b1280bb))))) (q (w 0x1744a48695101a 0x4400a805112a2 0x9400980170406 0x421c022894880a3) (w 0x254410186e10026 0xc7f3881d11de 0x14411a80110d12 0x17802e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1581242),(6,1121520015158812705),(7,299610809315756342266617364505),(8,16107823290),(9,13893058606),(10,1523894),(11,1035941726231879712),(12,4543802031524176710551006828445729),(13,41210611668883499845170837058562293792),(14,15503671342),(15,136903090692231),(16,986407080079597715),(17,16174940206),(18,14698537099),(20,9150593980686123450457),(21,74962256293718163254272198),(22,13208954240848360169510),(23,487304290183462708139450874763621758869536),(24,34156065406623315069763613),(25,1761313),(26,616565172442532930399042461729),(27,72544035661049635005096023),(28,67707446821770997436784672),(29,554659404363947973620892442656),(32,2434173910989617617634189291880480),(33,8855491124144945102947),(35,75264266360652638584315937),(36,41377089716630811137409795305193496691),(37,1058469071627436064),(38,15906488491),(39,70730646931632093517660294),(41,128657893703713),(42,47834259308566),(43,1121520016166486049),(44,1040448076047851659),(45,1581239),(47,74962256072979098611605536),(48,1035928528602734689),(49,108207753123015368805015655),(52,432),(53,9150670556728431222991),(54,100616656707630),(62,2878016373708214689802),(64,75264524570040276482154611),(65,9187316318854703898670),(66,47834259308599),(67,61481845719324408449308839558192717922),(68,539798076385377446517765693472),(70,7504788693720779685123963302043666),(71,284758549830665695489943715862),(72,995415378846400626),(74,35738087669789),(75,1085491219147530397),(78,129205167022126),(79,127004801294382),(81,4422102624257213091369524367876211),(83,1117019163707097185),(84,103372345069028722682322966),(85,544997683828957216),(87,9187491972435854966817),(88,34759975013195857113907229),(90,284757040223115861970487869450),(91,68009751716821545016410145),(98,75264524655616365983866994),(99,102815813951534),(100,127004935774254),(101,109416420787237731149889578),(102,1941675),(104,7600896313670597083158),(107,963884132261617799),(114,12550496302),(116,4464630036425815547983),(122,1035951072483262497),(125,8043748803868984664179),(128,117659959230615),(129,1035920284480225327),(130,8523413684433464639535),(131,9187564044321865908271),(132,70730646913613844368941103),(133,527426234951974958342899630214),(134,34760565381062160053256230),(137,8302025730650167312408),(139,1121499123901980838),(140,11437499269896189689875),(141,1044962122311065646),(145,1053965472738427036),(148,60149737269758787654810196241998233606),(150,8302025738899659399201),(151,15033958433),(154,12550774830),(163,75264524655623515695136815),(164,7342801794834034060705374474338346),(166,105557143191584),(167,9187564043223428407342),(170,981870491076845706),(171,11806425149669825126432),(172,123709286916303),(177,554655169839631015540456611873),(178,1121523315976249390),(179,67707446821770992806273056),(188,157232310468630),(193,1040455773166034990),(194,15503253550),(196,7932924208294592069678),(202,117659958247450),(203,436899197003243549),(204,113262583742528),(205,6937153602761000625204830342168598),(206,1121513417552896114),(216,1035927981128728622),(220,1053962720872063023),(222,111234457600773039487164461),(223,1013429775878250519),(224,222104838832168),(225,15503532078),(230,8523413693780991590447),(235,129204227457070),(236,8302016731698055299096),(237,4746640986166227392676410451034144),(239,9150666051479267491886),(240,842267148361449518),(243,113812339654689),(244,1085481321864765486),(248,113811735674913),(249,4746623651680835790566618598342662),(250,7932937721840172687406),(251,123709018464416),(252,704545),(257,2031802),(258,15033909281),(260,343),(261,8892366595151988449394),(262,74962256293718162583183475),(264,8523413695980551921847),(265,136904231624737),(270,113262180433967),(274,1121520016569049241),(277,102815948431406),(279,1121514516997644435),(280,6789226010846232313882),(281,5050854846392788943917650935169062),(282,1523776),(283,75264487744115471537545331),(284,34396228847257104832622603901237198876),(285,75264487744117670493290611),(291,684626314036174864),(296,56829162313820535711506753681273577530),(297,1013416029835419671),(301,11437526309087280939033),(302,338961285010717125808260948321150902141072),(308,8634116677870652891271),(309,132506252337312),(311,616566985831239838743653875827),(312,57495885422310813237061550586034995226),(316,5050916747929738119916895857434682),(317,1085491218140495905),(322,616560033880520178483312934936),(325,33852837768987384746442792),(331,1794162),(341,136904298438801),(344,1121528813870391410),(348,56826413423925238221193362),(349,8855301948774091194415),(358,869298094323687584),(359,12766687180113188610067),(360,7017998481112405523214116505993239),(370,503677388429974213412066372579163946541100),(374,1396146674501828646),(376,1396146674501730326),(377,1396146124410372118),(379,7464223873909382567510261274902572),(382,131954281152545),(385,10552519497145412935712),(387,9150666051479267237934),(395,981847946524409878),(396,100613434908718),(398,105563317993505),(402,1013428677306982433),(403,12987052816778924843040),(404,108203325485551235583762470),(406,132506251952273),(407,132505043869767),(413,9187564034978500583605),(416,7969961764346053001242),(418,136901614207129),(419,9187564043225978822771),(420,1116998273120780440),(426,123708950847512),(434,126453501706319),(435,292764214966353943),(445,1085496166010282144),(449,2250764014361208225820),(457,127008090284239),(464,11142342363015744405542),(466,136355885252723),(470,15705333875),(475,2292152473086421863684081531125809),(477,1010193832474650401088538771488),(479,1121520016703488160),(480,594279228978066643760893263987),(503,75264524637605817912795250),(509,65894464010804413272228039),(510,105562780590144),(515,1441187618913386528),(523,981890284365807643),(524,136903225057395),(525,136903225057464),(529,8486475169637500330190),(541,123709756219537),(558,136904701567183),(559,5050894457754516731096352951566487),(564,1008926176184057889),(568,2029376059480614297610),(575,981902380739747955),(589,136354475982937),(592,11437445227251558137903),(602,123158188458017),(606,1121520013012082833),(609,123709487816849),(612,1040453024387555530),(616,1532018),(618,1053962173465280683),(631,13577312604388260847633),(635,1585320401323032608),(636,136355884990579),(661,1540279456911474758),(662,1540279456911474710),(663,846820508149536170096974290966),(664,1540278906820018198),(666,9187491979584224264337),(682,62126769504273),(688,50029926727699),(691,63229100089351),(692,16175046861),(698,119859250954267),(702,123708950945945),(705,1121528813467689120),(714,1121523864994152632),(716,1558295504352788506),(717,65893541556454353273544768),(718,75264487744115471537471603),(719,121510196109427),(726,69955653855569445169670854628402978838),(737,554663031952743786334015193110),(744,12618090910408166268998),(746,53330676514872),(747,856757874586225719177231654945),(749,105565599793213),(757,15772114990),(758,36574249231378683204739104),(759,132506856513705),(761,1121523865061326963),(774,53332488683552),(777,61964384938171274156474513),(779,1396163716999209009),(784,119310837670039),(796,1121514517198987417),(800,891425031574052344718489354278),(810,105563586428961),(811,48384350666807),(822,50032745381907),(828,8043753311868605218931),(830,3357699279667998572614),(832,1288077326143430681),(833,517963990832963606),(839,36574175444400737622622240),(840,413),(842,420),(843,416),(847,1392686),(860,424),(867,2147696662),(874,981902930294153331),(876,9187519000082476769395),(878,9187460451637516640371),(881,995411530085949640),(885,968376736571383955),(889,75264487744112722489966707),(898,1121523865396904051),(899,517972787932479526),(904,134697892724818),(907,1121528814071767211),(908,53332488618016),(918,218254266155014),(919,213308745809960),(921,222652312666118),(922,224851335921670),(924,3449143),(925,1103500118286458995),(926,3514655),(928,1121523313761656947),(929,75264487744117670493724786),(930,118211393020039),(932,1842020077893992458),(934,32989308665882),(937,1687599),(938,1053962173464789063),(944,8302016736099458162803),(947,8265123215509063073824),(954,3186987),(957,3481903),(958,3547439),(964,75264524615084520771281096),(970,3547447),(972,8634112177563386011744),(976,35738154827808),(977,75264487744095128089059443),(981,74961887183172657987985472),(983,11142297321521979711530),(986,3547457),(989,517972787932512298),(991,1288077325875019802),(998,8043708236829399711766),(999,3481935),(1007,7084387495550453817376),(1008,1116998272919207993),(1009,3514711),(1014,1121528813467689167),(1015,3514715),(1016,1013430327178403985),(1020,26391433527334),(1022,12987016787981905428497),(1023,3514721),(1026,1925234),(1030,3449191),(1038,3416427),(1039,11806208971389213605905),(1040,3481963),(1041,871584749913088801011032358944),(1042,72846267147486191104483442),(1043,481935193277063238),(1051,3449203),(1056,3948067152569081397327),(1058,106394622638973023098249248),(1061,74962293200719307437867208),(1064,66527433523256),(1068,9150666050926625734753),(1070,569518312461471699435135221875),(1078,15200626076826045120544),(1084,1121523865665069209),(1092,106115422748829),(1105,7895909108658951888924),(1115,1013427576855863319),(1117,569518312498405754068088193139),(1120,123708950913169),(1125,117659959230487),(1135,6751801097942783492122),(1154,846825948315481241548315213846),(1175,708163969013839111175342243872),(1181,428),(1190,12986944727088460570656),(1193,517964540790104090),(1196,35737886392352),(1197,12986944724889504055321),(1206,53332220182560),(1211,134704335847539),(1213,118211795427475),(1220,3099395317540793450536),(1221,3481959),(1222,463919145969901590),(1223,58830449360938),(1226,127005875298350),(1227,9150666051479267770566),(1231,544997684231667760),(1233,3547423),(1234,48384350666774),(1235,132504037228577),(1237,11806425149669892284448),(1241,981904029939548275),(1242,63779392602162),(1243,66498779238556251163148428),(1245,123158188392481),(1246,1103501769634365555),(1249,123708951281809),(1252,103371201177185291808202822),(1262,35738154893344),(1269,102814874558598),(1275,10552519497145680920598),(1280,9150593984536427307062),(1282,1121496924475826326),(1293,105563586494497),(1295,9150404799259365212192),(1298,1013423729370464327),(1299,28724166703),(1302,12765664863547799822362),(1303,1540340479806816278),(1305,517973337956999210),(1308,1008919579114192929),(1309,972895731307700371),(1314,1035930179346415643),(1315,842274297670213779),(1316,1013428677307007133),(1320,9150593986729276547159),(1321,103367400792108542871592982),(1324,132506856521900),(1326,118211460325511),(1327,8486484158686758821927),(1331,1918659564040838266886),(1332,32340684347767820887670790),(1334,13208332681418425950255),(1338,1116976274834137143),(1340,8302030246898272804978),(1341,123158188490785),(1342,132505379938511),(1346,66497856869814173953056908),(1348,569518312498405754068289568883),(1349,1085497268072366281),(1352,101716369670293),(1354,1085491220020134095),(1362,118211594215559),(1369,10201260055),(1370,136904298930380),(1378,8634112159971199967296),(1379,1053965470992777249),(1380,995415378779332723),(1383,1288077324331466777),(1384,74961702814824861489430680),(1386,11806461178467179749408),(1387,6125438744705404038538038238920710),(1390,132506252378321),(1391,123709555318944),(1394,136355885195379),(1397,136905573990569),(1398,100065222246447),(1403,1396207699544703031),(1409,1121520016703504534),(1410,8855450584058294812829),(1413,508942495779250208),(1414,136905372786896),(1422,1288061931168702486),(1425,13960339531),(1426,69823509831548701609443443),(1437,132506252337354),(1444,1121530462130856089),(1446,1013416031648391321),(1450,75264118786712700137881800),(1451,75264635363109005894017224),(1452,1121520017039089872),(1454,10551947485560401297437),(1455,130307229155533),(1457,13208413754460270772294),(1458,11437526309087952166950),(1461,1040455772629557383),(1463,12886179873),(1470,128657490829387),(1472,75264118786712700272099528),(1475,4462635249165255837419295248351370),(1476,73752592536779443454320793),(1488,14832754893),(1489,9150666030035837517881),(1492,544971292731113504),(1495,64987511238522682488291475),(1496,8486322008206566809616),(1503,1008911882129981473),(1504,12953550905),(1508,2877899250978227568646),(1510,106115422855328),(1511,30830486416546749686562822),(1516,4132561606655254822952),(1525,1288079524898250777),(1535,106115422724241),(1554,136903762043084),(1556,8560329705974532849870),(1563,1121530462734835865),(1566,130304208887976),(1572,108208048433055081739894822),(1575,1612416770911297606),(1580,132506251927705),(1582,106115422945453),(1584,1044962122311327951),(1587,13893156939),(1590,8855473083357954695207),(1592,13208413748962376736809),(1594,376875),(1607,16174932169),(1608,132505044304017),(1611,1013430876330262673),(1627,75264192533143952200892568),(1630,7600923335263932358715),(1637,136902151209141),(1652,113261911916591),(1656,123709890822301),(1657,1013428677374443677),(1665,123708951240849),(1675,104576326629737570555781179),(1677,119311441748175),(1678,972895730300936330),(1696,508942496047685664),(1702,8855486620552029077654),(1705,8486511180284925698087),(1710,1049465171377447046),(1714,131951059927119),(1716,13825605679),(1718,106114214731921),(1720,927843788289327131),(1725,113262583087151),(1729,124528251687765581784162329),(1735,8523413693231168536710),(1737,127008760193063),(1740,1080987069696835665),(1741,119857237205085),(1742,126457662799974),(1750,136902151184556),(1753,8634112154473641828406),(1754,1121502422638174368),(1760,123159933321309),(1762,136902151053472),(1763,123705796304985),(1765,708171223601909577270332014624),(1768,529901812135089093925043077267),(1771,9187577558973266985127),(1774,136905372811433),(1778,132505379938449),(1779,1121528812863561843),(1781,131957033476281),(1787,1612345298024603689),(1788,15033663521),(1789,9150548930945954291766),(1797,1080981022584717456),(1802,8597218685024632193230),(1809,132506252353583),(1812,1053962173465305226),(1815,1121502422637977753),(1819,1396163716999208998),(1820,1008925627905581208),(1831,128652524994639),(1834,13208337187767973437478),(1840,131954280636463),(1848,136354877808745),(1853,114363102445643),(1860,1499200),(1865,128103306305670),(1866,106115557187752),(1868,11544100917),(1875,136902151209129),(1884,103367622207080622914215958),(1888,6936818046012461760659),(1901,119857236893723),(1902,9187564039927309738191),(1904,8265123242997524987979),(1914,963872585039691799),(1919,132506722099345),(1921,106115288629401),(1932,1950106471165780006),(1933,1067467472507240593),(1948,132506990682257),(1961,1013428677642551441),(1964,12953493683),(1966,1013430876934668495),(1968,136905372737737),(1970,123709823328401),(1971,1053962173465280650),(1975,8634058125025498710151),(1984,1121520016233332893),(1987,27179474962),(1994,1121528812594897041),(1995,12765664862997775466522),(1998,9150638968851158327395),(2002,106115490029721),(2011,1359918),(2012,401447),(2016,1687696),(2021,1179695),(2026,136905372598441),(2027,1121528812259319953),(2035,3408064),(2038,8265136755452319170704),(2039,1080983767806246939),(2041,113262180384815),(2076,108203104088588605979025455),(2077,126457662455855),(2085,106115221364881),(2087,1179727),(2102,117657945514073),(2103,8892393606850322595992),(2129,15503646766),(2130,842273747645841542),(2133,1117025214444388398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2526713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1160378eff10f9 0x5c10186430026 0x404440178022 0x12c14b89510026) (w 0x1e22025c8ef002e 0x1462578edd1bce 0x80c00a87ed0415 0x2c3400b80110096)) (q (w 0x4402584af0406 0x12e59187ba802f 0x6740628f950391 0x2b1c10f804b0032) (w 0x29ec00f80f5006a 0x3f5c25984b5066e 0x2efc2598b0d1376 0x4c00a80031376))) (q (q (w 0x2bc00b82030022 0x461018003002e 0xc463803b119d 0xe2009c0110002) (w 0x8d400980110006 0xc0b388c68027 0x8d200bc0110002 0x5c00180110072)) (q (w 0x13842f940138026 0x5e2b58b031a9a 0x22aa00cc0111229 0x2c7445940318062) (w 0xd603489a30986 0x15ac04384190bf1 0x34201cc695106e 0x393c30280390b7a)))) (q (q (q (w 0x34c4778019006a 0x543858083002e 0xd610180130022 0x1c452284c310e5) (w 0x4c008890b0d8e 0x20c00b80d3006a 0x5e0098203002a 0x353442e84e50be5)) (q (w 0x7d42b580831606 0x4c0088203002a 0x38542f94035802e 0x27dc2618b050782) (w 0x3e400880130ad6 0x1a44d1803501a6 0x5e00b8203002a 0x263444f85470fe1))) (q (q (w 0x10ec44280dd0d02 0xc46d88f107fa 0x10ec49740358022 0x1f7c18240398022) (w 0x1044ee403b8006 0x26342a387010612 0x18b4319803b01a6 0xf7c38386190396)) (q (w 0xaac01886050072 0x268c35c898b0dc2 0xc600a870b00d2 0x1554302802f0f41) (w 0x262c435890d0512 0x44827802f8d72 0xd447780310dc2 0x5c03489a3124a))))) (q (q (q (q (w 0xc600982030e16 0xd6155843b1b95 0x4c018890b06ca 0x80c00b80691346) (w 0x1e8c18240318022 0x34c77a8337140a 0x24ec3f189250336 0x16a408940398022)) (q (w 0xc20b859b159e 0x3b6c2ed88de8077 0x4c00182ab0083 0x4c00a803b0097) (w 0x5c03489a3124a 0xb4201dc0310406 0x19644998145209e 0x443e6893b0fde))) (q (q (w 0x21bc68b887480bb 0x4402e802f00e2 0x66449d87ef0dc2 0x5400180390076) (w 0x441018017124a 0x12c6ce40178062 0xc400b88f911ca 0x80c0088003002a)) (q (w 0xbe14b801792ae 0x3f043a180910a69 0xbc00b80130022 0x4400181da8063) (w 0x15d424582708073 0x239c155842b1082 0x1f3c00888dd11c2 0xee49d87ef0d72)))) (q (q (q (w 0x12e00a802f0095 0xc449280390076 0x5c0178203100a 0xdc4a840398026) (w 0x4401889250072 0x5c1018805005e 0x243c0258d64802f 0x80c00b88fd11d2)) (q (w 0x5e4a480110006 0xbe000801119d1 0x35a2018c0111fe5 0x4410e40378556) (w 0x5c0088d688073 0x1ec65e8d408077 0xc01d82ab0576 0x4401c80310026))) (q (q (w 0x1d4c00e80170406 0xc09780178022 0x3d9428e8f52803b 0x12f450d857f186e) (w 0x80c0bd8003003a 0x76000801711b2 0x382c20d8adf07ad 0xc747c0857f066e)) (q (w 0x4400189bb0caa 0x5c46c820302f6 0x8c200bc01d0002 0x227c19b81370bb6) (w 0x400188db118e 0xa2a00ec01718b2 0x1d341218201057e 0xde404a89dd0f42)))))) (q (q (q (q (q (w 0x2444124031826e 0x2324018889a8073 0x1a240088001118a 0x39544724001802e) (w 0x2912018c01111ba 0xc41188d711caa 0x1ae43d0898b1f72 0x18b42ed89250022)) (q (w 0x419b88790c72 0x7400b8c590006 0x1d4a000c2030026 0x6000801d8022) (w 0x21a42608f6116a9 0x23c4009801700e2 0xc610180030022 0x1c444f82ab10d1))) (q (q (w 0x268c01889250d02 0x236c009820300d2 0x44000888511e2 0x193438240318006) (w 0x445ac8b5514f2 0x217201dc56b002e 0x7d443387cd01a6 0x108c03884e11476)) (q (w 0xaac01d8add07de 0xee2b580170022 0x80c00b801104f1 0x2d7c79c404b8026) (w 0xc2c181b504de 0x80c2b580170022 0x6401d804b0082 0x5401880010006)))) (q (q (q (w 0xe2018c2030026 0x5c0088031052e 0xc600982030ad6 0x1a8c1ef8c4f1f6d) (w 0x262c82780350982 0x1a44d180190d72 0x94201ac017124a 0x1f3201cc9250022)) (q (w 0x13479c403b848e 0xe4038803b0d3e 0x1f8c0088019006a 0x6600b89251276) (w 0x268c00c82970605 0x4c000820300d2 0x600e8031124a 0x1cf40088037125d))) (q (q (w 0x1ec1018003144e 0xeb40eb81c88023 0x46c0a789950106 0x5600b8643002a) (w 0x444924019805e 0xd1c7118b588023 0x80c0008013002a 0x6443c8011002e)) (q (w 0x41018643002a 0x4c1588013002e 0x600b80010406 0x269c0bd832d0409) (w 0x600b80030002 0x221c4458a53111d 0x24ec3f1852e8007 0x4e17c8fb68023))))) (q (q (q (q (w 0x200ac3510001 0x1c3400040178bd6 0x7638780008033 0x2017c2ad0001) (w 0xe340004031870e 0xde04e8000806b 0x201cc36f0001 0xdc4000403b8716)) (q (w 0x12e00a82288083 0x2026c4d10001 0x8ac000405d86d2 0x21e06380008107) (w 0x2044c3890001 0xe3c000409186d6 0x2765238000812b 0x2056c0e50001))) (q (q (w 0xae400040af98ba 0x2f671780008173 0x2060ce950001 0x541c140c59d82) (w 0x33e09a8000818f 0x2068c9eb0001 0x1bac00040d5979a 0x3765ff800081b3)) (q (w 0x206fc1170001 0x36d400040d781ae 0x39e0f0800081cb 0x2076c8890001) (w 0x429400040ef86f6 0x3c600a83b68003 0x3a079c0150251 0x54046400f802a)))) (q (q (q (w 0x2363a280d6802b 0x3f619a806d01bd 0x3eda07fcf9d128d 0x26cc552410f9ede) (w 0x1c7db80271a3a 0x72c1948948804f 0x25444ae89571f6e 0x44600c86b91316)) (q (w 0x44e0d181a71089 0x132078c0f11265 0xf6438341158222 0xf6426a411786ce) (w 0x43e087804e8237 0x150a08ec07901e5 0x2f42b98903022e 0x34c4a888b31132))) (q (q (w 0x2f242c787fc817b 0x25443028567131e 0x1a7c10a86910ff6 0x50c09f801908de) (w 0x45e4ab89491266 0x28cc2d7868b0e31 0xf6410a80bd0c32 0x3d9c34f80db0c0a)) (q (w 0x252446c895712a2 0x268c056811702f2 0x6435c898b00d2 0x64056810f1266) (w 0x2f60268115003a 0x1e406dc66d01e5 0x2df430280f380ea 0x24cc4a48951122a))))))) (q (q (q (q (q (q (w 0x13435c88210032 0x2f600e80bd022f 0x58c51c80ad021d 0x63c00b80f508d2) (w 0x2f401988d90426 0x5e49f8115003a 0x5a05ec2810f41 0xf1a087c0192156)) (q (w 0x4566ee8dad0182 0x9345ec8ddd1d31 0x2f208fc6890baa 0x10a408f82e5049a) (w 0x1b843448a33131e 0x1a5441b86b91316 0x1ed440f89510c0a 0x252443e8c7500d2))) (q (q (w 0x240c49981e9019e 0x640878115003a 0x13446c8017019e 0x3bc4dd40bd927e) (w 0x5c0f480bd02f6 0x181406d40bd8032 0x20844a4895116fa 0x1e406dc0750d72)) (q (w 0x24cc026810f922a 0x47e00c80bd003a 0x3ac3f18a530099 0x3d42348a391276) (w 0x5ec0fc88d901de 0x5c00c80bd023e 0x2340534017803a 0x2f6046804e814f)))) (q (q (q (w 0x29e00b80a7127d 0x2572002c005004d 0x3ca08fc0170632 0x3b8448480e903f2) (w 0x249c49b893d0f32 0x1ae4410811f126a 0x13400e8019014e 0x3a600c8950814f)) (q (w 0x1c1c1ec856703e5 0x72419580df0396 0x1fe07e807f019e 0x19cc6fb82c5018d) (w 0x13bc2aa87a1032e 0x240c43e8289093a 0x1ae44c58691105a 0x1fe02d807f0c0a))) (q (q (w 0x3ce00f80ad009d 0x644ab807f1265 0x3ca03fc94901d2 0x39c34f40f38066) (w 0x47e00f84a50102 0x262c08f80631291 0xa1208fc07f0d72 0x129453e895b019e)) (q (w 0x245c03180fd090e 0x1ae44c586910ff6 0x2d242698710824b 0x25b42a3906d124a) (w 0x49c2438062824f 0x262c03f8605024a 0x3a44a4811f0d72 0x5c053801901e6))))) (q (q (q (q (w 0x36a03fc93f003a 0x2454248882707c6 0x255c4a489511266 0x36e00c807f003a) (w 0x19fc032856908d9 0x8bc04081c90972 0x21bc05684490016 0x1407e890700e2)) (q (w 0x196302811c800b 0x206215866d1292 0x1448a807512a2 0x1600c86b91042) (w 0x294c16787490775 0x20403a8941123a 0x24cc48a8075129a 0x1f8c3f78821000a))) (q (q (w 0x1a4449d86b90ff6 0x29c00e80db0032 0x19f2002c07f002e 0x28e41ef84d30856) (w 0x7e402980f508d2 0x208403a806480a7 0x3b84484866d0d72 0x1449a8927126e)) (q (w 0x7400c807f00a6 0x16026801700b6 0x3d7200bc14911f5 0x139468d81590dc6) (w 0x2494465890480a7 0x1fe0188b4c80cb 0x1400c806b0221 0x7400c8933021e)))) (q (q (q (w 0x9e04380268103 0xc72040c0810099 0x1d5429840a78afa 0x14c206dc0eb09a6) (w 0x3ac26987e30236 0x23640fc89331276 0x1a7c0408019003a 0x3ce01c869e81d3)) (q (w 0x29242be85f115a1 0x3d6019817b025a 0x254a074c0e90099 0x16a40fc893302e6) (w 0x7400885470bf6 0x7e40bd800501d6 0x206074808111b2 0x3a60bd832d04f5))) (q (q (w 0x722040c0810099 0x43e04180e51b8a 0x1b1c088c1391165 0x6ac49988d904a6) (w 0x1a7c0408005021e 0x36c46c411d803a 0x2b449d87e31266 0x2e1c0da40db924a)) (q (w 0x2d640738baf0962 0x148439d83d50a26 0x2d5c379859d0dae 0x36c2b586dd0476) (w 0x2b4041809100ba 0x20400e811d0032 0x2d5a06dc69f000a 0x1b542118a890a26)))))) (q (q (q (q (q (w 0x105433c411f8ad6 0x2d545ac83d30e0a 0x252208fc56b023e 0x496499891514a6) (w 0x24ec3f188d901d6 0x20406d811f124a 0x36e079801d000a 0x24405d8053175d)) (q (w 0x1434f81c901ce 0x167c0aa8b0281e7 0x297412e8cf301e6 0x15ac36e8b59077e) (w 0x2b4067801d023a 0x142578fd503d2 0x111a079c0db0102 0x12bc54a84811742))) (q (q (w 0x24943aa8656823f 0x47c46c8547015a 0x36c00280ad003a 0x6c2079c01901e6) (w 0x144c575869f004e 0x15ac6f38b811176 0xc1888e36804f 0x7247db82250396)) (q (w 0x1a7c10a80171bba 0x1f8c067800515ba 0x6403487951276 0x3f9c46c881d0046) (w 0x24940ca8177023a 0x20400e80db004e 0xe02680f3000a 0x5ec2fd82370bfd)))) (q (q (q (w 0x33c08a80e8802f 0x2040018019002e 0x28944d24017800a 0x15fc55a88cb0022) (w 0x20400b801d0a8e 0xcc0fc817b000a 0xbfa001c04d0006 0x724056806d0002)) (q (w 0x25448189dd0612 0x23402d8373006a 0x14c05f80b28023 0x3e43b0806d069e) (w 0x13402d818901b2 0x39c04380050afa 0x2440278003011a 0x23400c801d010e))) (q (q (w 0x2b400040178006 0x23400880170082 0x2a4405940118006 0x62406c805300da) (w 0x1b1c0278e2901a6 0x24407389330272 0x2340028083010e 0x44459801d0032)) (q (w 0x2c0a008c69f0006 0x194c4de87010026 0x15ac02486dd16ae 0x1405e80fd009a) (w 0xc0088019003a 0x3d40f84011815a 0x16c002801100ae 0x1ac00240118006))))) (q (q (q (q (w 0x724117804e8027 0x234041808701ce 0x14434f800301fa 0x4c00c804d000a) (w 0x492001c0190022 0x24ec3f181f902ea 0xc00e804d022e 0x722001c69f0072)) (q (w 0x1604180310386 0x3240e48fa500c9 0x20c26a81df07b2 0x1f8c00283ad041a) (w 0x212008c93b0032 0x27245288a0109a6 0x4e49d87e3124a 0xc106801d0236))) (q (q (w 0x4200bc019075a 0x24ca008c003003a 0x8e45988d916ba 0x1f840328d9305e1) (w 0x8c46c857d1196 0x1a439e87e30f2a 0xc10689251276 0x4400e8019075a)) (q (w 0x1741e54011802e 0x3d40f3402382f6 0x13400b80110046 0xc18380e68023) (w 0xa00bc019075a 0x44c1e54027800a 0x3c0c8258d988093 0x1246cd882309ee)))) (q (q (q (w 0x20c49f8027003a 0x9e008893b0ffe 0x77c0e58bc105e1 0x23640df80690f2a) (w 0xeb40138005003a 0x1601180030032 0x1ed4011cad512b9 0xa013c8d900d2)) (q (w 0xaf4078404983be 0x156402480c90392 0x741d680030d1e 0x25744ab8ba90626) (w 0x240c49f88d9004e 0x9e00280190106 0x1a43da80231205 0x70403a87328047))) (q (q (w 0x22cc48a837f00f2 0x1554124887d0986 0x240c0ab83131752 0x363a024c0690f6a) (w 0xc4c024892515ee 0x2364011890312ba 0xeb4001802712ae 0x6400880690f2a)) (q (w 0x1400b8093000e 0x25740e58b648047 0x7e446c8d8f1206 0x1c00280230066) (w 0xeb40348795002e 0x13400c80110006 0x2b246e840058d3e 0x111c03389b70992)))))))) (q (q (q (q (q (q (q (w 0x7a483784a514fa 0x21c04180370006 0x24fa008c0cd003a 0x121c26080dd0ece) (w 0x3fb4232816c802f 0x37ea011c1b7098a 0x1f8c3ca852d05e2 0x22dc492893b00d2)) (q (w 0x17dc2918d1d0996 0x188c0118add0bea 0x4400b8fb70396 0x334350818501ce) (w 0xc2416c82d7003a 0xf1c7d28f590c8a 0x3bc0e480c114b2 0x20c00280030bde))) (q (q (w 0x1352008c037010e 0x135200bc03707e6 0x8e01b8fb70c46 0x74041803714b2) (w 0x19a013c003000a 0xd2454282e115ca 0x2fc2618c5919e2 0x1a844bd8de48093)) (q (w 0x3c038889910fa 0x39c48a8933127e 0xdc1d680030306 0x124481815d0626) (w 0x21c02e80cd1516 0x39c04185ef0392 0x141d6801d0306 0xdc00880270006)))) (q (q (q (w 0x7409188d912ba 0x3f02007c037004e 0x9c00280cd1e72 0x17b449f400f801e) (w 0x1e5430b40279266 0x236418980691752 0x3c492895d1206 0x4ba007c0910022)) (q (w 0x3c0bd80ef01d2 0x13434f8005006e 0xc851869f0072 0x151c10489c8800b) (w 0x32da007c9250e02 0xd1416b81010146 0x8c7b383d9001e 0x174665802f010e))) (q (q (w 0x5c04181650392 0xeb40018005003a 0x1b5c23f400f806e 0x4601782e10166) (w 0x151437880a505c1 0x24ca00bc02f0a86 0x1bf43f18e390152 0xb7c49d83d71196)) (q (w 0x5c00880c30176 0x5940e486250c92 0x740418037075a 0x46001800500ba) (w 0xb7c61485330165 0x4431186fb0e02 0xeb40b281c9005e 0x20c0018005006e))))) (q (q (q (q (w 0x5e3098fc08023 0x7040de82830299 0x1e439a87331036 0xc3c00b8fef122a) (w 0x1e54416803d05e2 0x1a434888d90d8e 0xf5c33c81011206 0x185431286490de2)) (q (w 0x7404982bd0dc2 0x34c007805d1996 0x5940e486d70142 0x20c0018037075a) (w 0x18843804017800a 0x28417080170c46 0x72402e802f0022 0x20c00183ad02ca))) (q (q (w 0x72c01b800f000a 0x1a478c88d88023 0x18946f58542802f 0x188c1fd85f28047) (w 0x1b6405984e50046 0x18946f58d1c8047 0xf4311845e807b 0xb5c00b89250046)) (q (w 0x72c0088309068a 0x332c00e802f010e 0xeb40b281c900ba 0x140418003006e) (w 0x3e0738fb7001e 0xf6446c80eb062d 0x60c315801d124a 0xdc1d68003013e)))) (q (q (q (w 0x63c006893e8023 0x3c0bd810f1206 0x1a7c01c80050022 0x1c5c34f400d809a) (w 0x1400680030032 0x1d4c001c0032146 0x360888340800b 0x344928b5d1145)) (q (w 0x24fc6e0860d0a8e 0x23640d981ad034e 0x5ec499893b0e7a 0x7402e83cb1f96) (w 0x39c481c400d8006 0x255c007c94912a2 0x3c46c401191b2 0x1ae44c58010801f))) (q (q (w 0x5e00180190023 0x24cc4598beb1131 0xec0e48d6d11b2 0x12844a440238112) (w 0x724057830911b2 0x8c020828f1d4e 0x1a5439c893b0e7a 0x3400b8fcb003a)) (q (w 0x17c47e400d8006 0x31b45d18e36802f 0x262c00780168047 0x3400180190d72) (w 0x8c00c800e802f 0x1ce400b81f911b2 0xc35c86951316 0x1dd4025400f801a)))))) (q (q (q (q (q (w 0x85404980b8802f 0x25240ea87af15ae 0x55c1b9830b00ee 0x240c13e8d411616) (w 0x1ae43bd86910f62 0xc2c176402391b2 0x8c4ab402f8526 0x22a2011c00d0006)) (q (w 0x7545d88d530556 0x11c56340378006 0xc3c14e807714d2 0x38dc01783a105e6) (w 0x63c0c0818b006e 0x7e400180eb1206 0x1ce435c877b11b2 0x8c17e80190d2a))) (q (q (w 0x40ea006c00f001a 0x3e03788731fae 0x8e149830d05d9 0x88410c8471011d) (w 0x18143838c71021a 0x8c35c898b12a2 0x8e34a873903aa 0x244a01bc4b310f9)) (q (w 0x21ec1ec807b1922 0x8c07f806f14da 0x2524011c6b91316 0x6446c80398006) (w 0x3094119403b801a 0xbcc18480eb124a 0x1a5439c81d505da 0x81c71b403d8006)))) (q (q (q (w 0x186c320840507ce 0x3122023c1d514da 0x14fc2a1897707b2 0x34c0758925184a) (w 0x2492024c00303aa 0x187402a862d0b2a 0x120a027c6b91316 0xcbc0274051806e)) (q (w 0x11c30286ab10ea 0x3e1c39a88190f92 0xf4178829d0612 0x1a2401683d50092) (w 0x1ce435c898b0dc2 0x1ec03b81d50d2a 0x2454001806f00e6 0x111a01ec00300f6))) (q (q (w 0x3a4c09083ff0042 0x2e404580070012 0x95c61e82591e36 0x120c35186a107aa) (w 0x323c2598f950902 0x3c48588730392 0xc01e807b00de 0x1e006803b0032)) (q (w 0x2bb4004c4b300c5 0x262c00c88d319d2 0xc00388d10d72 0x5c3974007801a) (w 0xc46658010801b 0x46202807c801f 0x18cc03d807d011d 0x262c81c84050442))))) (q (q (q (q (w 0x5e0ea87070d72 0x91400b80730019 0x35044d5830f0742 0x1dec34887b11206) (w 0x255c006c1d50d72 0x3e0078949057a 0xf642438e7b131d 0xca45b1899f04c6)) (q (w 0x236200bc6b91316 0x1c0018019001e 0x860ea87f8801f 0x332a01dc0e10231) (w 0x101c47d40498062 0x18140258049048a 0x1ddc3e4881b008e 0x1dc03d872d0e6a))) (q (q (w 0x1b840ea86890076 0x1c01fc021007e 0x1ae44c586910f62 0xc4a486950e72) (w 0x11e00780190072 0x35ec47d800910d1 0x9dc1398a668013 0x1dc039806f0012)) (q (w 0x1ae44c582bd0076 0x260ea86950e72 0x1c01c80470092 0xc4a48019001e) (w 0x198c13187068073 0x1204241842507b2 0x20846748aed0966 0x234c6d988d10d72)))) (q (q (q (w 0xc00780190072 0x38dc1dc8902801f 0xc416680408073 0x3ac08481248063) (w 0xc60e380310372 0x240c1878a6912a1 0xaf471b803b00ee 0x1f8c01886950e72)) (q (w 0x5ec01981f91276 0x252401081d5000e 0xc00c800f11b2 0x236401c81f88043) (w 0x75401086950e72 0x5ec00380311292 0x3c46c81f90066 0xc00c893b0fc6))) (q (q (w 0x21ec31a807c800f 0x254425990390e0e 0x3e64781d51096 0x3c01e8c250675) (w 0x1ae44c5802d07aa 0x1f2007c00303aa 0x8681c87070c62 0x10c53680110c35)) (q (w 0xb60ea86b91316 0xb40ea802112a1 0x1ec35c898b001e 0x249403986c700de) (w 0x4c449d873d0f7e 0xc00380191292 0x40e40088706801f 0x25240ea800f121a))))))) (q (q (q (q (q (q (w 0x1b1c03d86b91316 0x1c098801900e6 0x2401f400f8006 0x1a443d88023007a) (w 0x252439c86b91316 0xc00c8695001e 0x240c017800c8013 0x25240ea8009005a)) (q (w 0x1ec3638073001e 0x1a5439c80070262 0x1c1a004c0030032 0x2446c400d821a) (w 0x3e22e820c8013 0x287c3ca826105e1 0x412008ca7500d2 0x24cc13484d3145e))) (q (q (w 0x1bc43e83ad003a 0xeb4007892501d6 0xc49d87e30032 0x100c2b08bce801f) (w 0x24942e1801314a2 0x2400780048043 0x21f44608010801f 0x2262008c0031206)) (q (w 0x8e499895d1d72 0x2494075846f0041 0x74008807700e6 0x3c0a3861500de) (w 0xeb40e6892501d6 0xc00480050032 0x1bc1ec80508023 0xeb40e681470026)))) (q (q (q (w 0x1094058886e8027 0x1bc59d8d0310c2 0x4400e8013012e 0x641d681cd124a) (w 0x240028003001e 0x26c4da400991b2 0x984006400f8132 0x2d4496400d84be)) (q (w 0x3c36340119272 0x91456b80c70266 0x40c1d086c903f6 0xb1406f81cb1bae) (w 0x2c2c6a0827d0612 0x22007c0690efa 0x38c2b040139d12 0x196c01280151266))) (q (q (w 0x86406282f70016 0x37c0e583a1042a 0x350418482c506e6 0x254473089251616) (w 0x7c37082e312ae 0x1a5441b8691105a 0x117402d80690efa 0x11200ac6150006)) (q (w 0x6400180150c86 0x560098009000a 0x7c03b800f12ad 0x19bc065400f8006) (w 0x98412f86a10c3a 0x109406f830912b2 0x1204316810707b2 0x1bc01b86a30906))))) (q (q (q (q (w 0x20740098015001e 0xc34a8697101a 0x640048005003e 0xe042d88988801f) (w 0xc7c055886d064e 0x1a4449889270472 0x4e162893b0ffe 0x109402a81771f2d)) (q (w 0x12c44e1848107b2 0x23d400d886909a6 0x24ec3f7846f11e6 0xa406985c2802b) (w 0x2c000809d0602 0x4c58540018c2a 0x1742005c27d1a82 0xf4c4cb83d90936))) (q (q (w 0x24ec3f1887d00b2 0xc24000800b041a 0x1cc23780111616 0x740378015124a) (w 0x83402d861516d6 0x2412000c003075a 0x12c40fb81af1566 0x401583d910fa)) (q (w 0x1bc492893b0fc6 0xc1d6820d003a 0x3c00480050032 0x240400680168003) (w 0x2b1402d88fd11f6 0x5a005c05b11f2 0x24dc49e879904fa 0x223a006c9351272)))) (q (q (q (w 0x251c43983211182 0x254430280168023 0x2c2c13e801112ba 0x2164005800d00de) (w 0x44ab80190006 0x2340048005001e 0x2572000c009000a 0x3dc592400b804e)) (q (w 0xc2419080d91132 0x25741c9854710a2 0x844630862d1206 0x3600c83ad00b6) (w 0xd52005c00b1249 0x12bc492887d1b06 0x744ae806f0016 0xc348800d1d12))) (q (q (w 0x14000800f0012 0x16c3d588f6801b 0x2574030893e8023 0x400e80fb00d6) (w 0x24002800f001a 0x2c00840138032 0x3574351400b81ae 0x7400584af0906)) (q (w 0x4006801301ae 0x600780050012 0x260bd80ed1bf1 0x24ec3f78c670b31) (w 0x3609780008017 0x3e00680090001 0xc92008cb6f0001 0xcc34a85ad0a8e)))))) (q (q (q (q (w 0x740fc88d901d6 0x44000800500ae 0x42c5c44013801e 0x151c2588159063a) (w 0x14ac05b8cf101a6 0x5ec1ec83ed00aa 0x134c49d87e3000a 0x5aa00ac00103f2)) (q (w 0xe9427c8521006a 0x5ec1f6801519e2 0x344000800500ae 0x641d689330056) (w 0x3c0088057003a 0x4019800501ae 0x3540e440138026 0x5e0bd80e5002b))) (q (q (w 0x5200cc0010e82 0x222c437807f1ada 0x1541ec800a802b 0x5fc00a84d30272) (w 0x2364075817b02fa 0x8a005c1f900b6 0x6400588b30afa 0x1400e893b0fc6)) (q (w 0x16c46c80eb001e 0x2e00081f90026 0x3e47a818703b1 0x151c2eb85a9192d) (w 0x1fbc3f1817b1492 0x3c05381f91276 0x4002800d0022 0x371400b400d803a)))) (q (q (w 0x96c00a400f82f6 0x7e40bd8a5f1262 0x28b2008c05b11b2 0x3c00886831b8e) (w 0x3ac098806f0012 0x3402d88d9000e 0x24ec03487ef0f2a 0x5ec001801d0016)) (q (w 0x22001c00103f2 0x14001800d04d6 0x26800102f6 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h62 h79 h88 h95 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u97 := (R (R Z4102 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z981 18),(R u34 Z1800 34),(R Z2487 u128 128)⟩,⟨⟨(R u7 Z363 7),Z3923,(R u7 Z363 7),(R u7 Z363 7)⟩,Z1196,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z561 u79 79),Z4077,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1390 u95 95) u123 123),(R u34 Z2125 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u15 Z780 15),Z1514,Z2269,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3806,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u98 Z1840 98),Z2624⟩,⟨⟨(R u65 Z434 65),Z3949,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1256 u17 17),Z2034,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z609,Z4121,Z609,Z609⟩,Z1413,(R u98 Z2163 98),(R u63 Z3272 63)⟩,⟨Z814,(R u63 Z1562 63),(R u125 Z2310 125),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1076,Z1893,(R Z2673 u50 50)⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,(R u18 Z1293 18),Z2057,(R u125 Z2956 125)⟩,⟨⟨(R u15 Z632 15),Z4153,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1438,(R Z2220 u123 123),Z3341⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1631,Z2364,Z3639⟩⟩,⟨⟨⟨Z287,Z3896,Z287,Z287⟩,(R u7 Z1135 7),(R u98 Z1942 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R u15 Z524 15),Z4055,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1337,Z2091,Z3071⟩,⟨Z711,(R Z1471 u61 61),Z2242,Z3467⟩,⟨Z948,Z1764,(R u63 (R u15 Z2402 15) 63),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u34 Z1811 34),(R (R (R Z2512 u17 17) u33 33) u50 50)⟩,⟨⟨(R Z401 u71 71),Z3929,(R Z401 u71 71),(R Z401 u71 71)⟩,Z1202,Z2013,Z2859⟩,⟨⟨Z569,Z4105,Z569,Z569⟩,Z1394,(R u34 Z2134 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u15 Z784 15),Z1528,Z2275,Z3561⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3817,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1048 u17 17),Z1860,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R u65 Z446 65),Z3955,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,Z2042,Z2922⟩,⟨⟨Z614,Z4127,Z614,Z614⟩,Z1423,Z2179,Z3318⟩,⟨Z818,(R u63 (R u15 Z1569 15) 63),Z2329,Z3598⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3863,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R Z1904 u97 97),Z2681⟩,⟨⟨Z501,Z4038,Z501,Z501⟩,(R u18 Z1305 18),Z2063,Z2965⟩,⟨⟨Z650,(R (R Z4157 u62 62) u126 126),Z650,Z650⟩,Z1443,Z2224,Z3417⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1655 u95 95) u128 128),(R Z2378 u126 126),Z3651⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3903,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z1949 98),Z2745⟩,⟨⟨(R u15 Z530 15),Z4061,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1349,Z2102,(R Z3092 u59 59)⟩,⟨Z719,(R u125 Z1482 125),Z2254,Z3493⟩,⟨Z952,(R Z1769 u33 33),Z2456,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3791,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1011 82),(R u98 Z1826 98),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z405 u88 88),Z3935,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1236,Z2019,(R Z2880 u55 55)⟩,⟨⟨Z595,Z4111,Z595,Z595⟩,Z1400,(R u98 Z2148 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z788,Z1538,Z2294,Z3577⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,Z1057,Z1872,Z2653⟩,⟨⟨(R u65 Z452 65),Z3959,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2046,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,Z1427,(R Z2196 u59 59),Z3324⟩,⟨Z822,Z1606,Z2342,Z3614⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3880,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1108 82),(R u34 Z1911 34),Z2693⟩,⟨⟨(R Z510 u66 66),Z4044,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1322 82),Z2074,(R (R Z2991 u50 50) u62 62)⟩,⟨⟨Z663,(R (R Z4161 u62 62) u126 126),Z663,Z663⟩,Z1447,Z2230,Z3439⟩,⟨Z926,(R u98 Z1735 98),(R u63 Z2388 63),Z3686⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),Z3909,(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u7 Z1962 7),Z2756⟩,⟨⟨Z542,Z4067,Z542,Z542⟩,(R Z1366 u59 59),(R Z2111 u97 97),Z3111⟩,⟨(R u15 Z725 15),(R Z1494 u95 95),Z2258,Z3500⟩,⟨Z963,Z1780,Z2472,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u98 Z1836 98),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u1 Z420 1),(R (R Z3939 u62 62) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,Z2028,Z2897⟩,⟨⟨Z603,Z4115,Z603,Z603⟩,Z1406,(R u98 Z2157 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z794,(R Z1550 u126 126),(R Z2302 u61 61),Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3842,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1065,Z1880,Z2657⟩,⟨⟨Z486,Z4019,Z486,Z486⟩,(R Z1285 u81 81),Z2053,(R u125 Z2945 125)⟩,⟨⟨(R u15 Z622 15),Z4137,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1432,Z2211,Z3333⟩,⟨(R Z826 u79 79),Z1623,Z2356,Z3632⟩⟩,⟨⟨⟨Z277,Z3884,Z277,Z277⟩,(R u82 Z1121 82),(R u98 Z1932 98),Z2700⟩,⟨⟨(R u15 Z517 15),(R (R Z4049 u62 62) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1329 82),Z2083,(R (R Z3012 u114 114) u126 126)⟩,⟨⟨(R Z668 u79 79),Z4165,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1464,Z2235,Z3462⟩,⟨Z937,Z1746,(R u63 Z2396 63),Z3703⟩⟩,⟨⟨⟨(R u15 (R u7 Z318 7) 15),Z3915,(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1189,Z1985,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z554,Z4073,Z554,Z554⟩,Z1375,(R Z2116 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u15 Z747 15),Z1503,Z2265,Z3524⟩,⟨(R Z969 u81 81),Z1792,(R (R Z2482 u111 111) u128 128),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3764,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z982 18),(R u34 Z1801 34),Z2488⟩,⟨⟨Z394,Z3924,Z394,Z394⟩,Z1197,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z563 u79 79),(R (R Z4078 u62 62) u126 126),(R Z563 u79 79),(R Z563 u79 79)⟩,(R Z1391 u123 123),(R u34 Z2126 34),(R Z3123 u128 128)⟩,⟨(R u15 Z781 15),(R Z1525 u62 62),Z2270,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3809,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u98 Z1841 98),Z2630⟩,⟨⟨(R u65 Z440 65),Z3950,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1259 u17 17),Z2039,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨Z610,Z4122,Z610,Z610⟩,Z1418,Z2166,(R u63 Z3273 63)⟩,⟨Z815,(R u63 (R u15 Z1563 15) 63),(R u125 Z2319 125),Z3594⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3858,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z1894,Z2678⟩,⟨⟨Z495,(R (R Z4033 u62 62) u126 126),Z495,Z495⟩,(R u18 Z1297 18),Z2058,(R u125 Z2957 125)⟩,⟨⟨(R u15 Z633 15),Z4154,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1439,(R (R Z2221 u111 111) u123 123),Z3382⟩,⟨(R u82 Z906 82),Z1644,Z2368,Z3641⟩⟩,⟨⟨⟨Z288,Z3900,Z288,Z288⟩,(R u7 Z1141 7),(R u98 Z1943 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R u15 Z525 15),Z4056,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1341,Z2093,Z3085⟩,⟨Z714,(R Z1473 u61 61),Z2250,Z3488⟩,⟨Z949,Z1765,Z2435,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3786,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z999 82),(R u34 Z1812 34),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨(R (R Z402 u71 71) u88 88),Z3930,(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,Z1205,Z2014,Z2871⟩,⟨⟨Z575,Z4108,Z575,Z575⟩,Z1395,(R u34 Z2135 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨(R u15 Z785 15),Z1529,Z2276,Z3572⟩⟩,⟨⟨⟨Z158,Z3823,Z158,Z158⟩,Z1051,Z1866,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R u65 Z447 65),Z3956,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1265,Z2043,Z2932⟩,⟨⟨Z615,Z4128,Z615,Z615⟩,Z1424,(R Z2191 u59 59),Z3319⟩,⟨Z819,(R u63 Z1571 63),Z2330,Z3602⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),Z1905,Z2682⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,(R u18 Z1306 18),Z2064,Z2968⟩,⟨⟨Z651,Z4158,Z651,Z651⟩,Z1444,Z2226,Z3432⟩,⟨Z917,(R (R (R Z1656 u88 88) u95 95) u128 128),(R Z2379 u126 126),Z3670⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),Z3906,(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,(R (R (R Z1178 u71 71) u88 88) u119 119),(R u98 Z1950 98),(R u125 Z2746 125)⟩,⟨⟨(R u15 Z531 15),Z4062,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1355,Z2103,(R Z3093 u59 59)⟩,⟨Z720,(R u125 Z1491 125),Z2255,Z3495⟩,⟨Z960,Z1777,Z2458,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u82 Z1012 82),(R u98 Z1827 98),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩,⟨⟨Z406,Z3936,Z406,Z406⟩,Z1239,Z2020,(R Z2881 u55 55)⟩,⟨⟨Z597,Z4112,Z597,Z597⟩,Z1401,(R u98 Z2151 98),(R u63 Z3235 63)⟩,⟨Z791,Z1540,(R Z2297 u61 61),Z3578⟩⟩,⟨⟨⟨Z184,Z3831,Z184,Z184⟩,Z1059,(R Z1874 u33 33),Z2654⟩,⟨⟨Z455,(R (R Z3960 u62 62) u126 126),Z455,Z455⟩,Z1277,Z2047,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z619 15),(R (R Z4132 u62 62) u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1428,Z2198,Z3325⟩,⟨Z823,Z1617,Z2344,Z3616⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3881,(R Z244 u71 71),(R Z244 u71 71)⟩,(R u82 Z1109 82),(R u34 Z1916 34),(R Z2696 u114 114)⟩,⟨⟨Z512,Z4045,Z512,Z512⟩,(R u82 Z1323 82),Z2076,Z2994⟩,⟨⟨Z664,Z4162,Z664,Z664⟩,Z1452,Z2231,Z3445⟩,⟨Z934,(R u98 Z1736 98),(R u63 Z2390 63),Z3691⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z3912,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1184,(R u7 Z1965 7),Z2757⟩,⟨⟨Z546,Z4068,Z546,Z546⟩,(R Z1367 u59 59),(R Z2112 u97 97),Z3112⟩,⟨(R u15 (R u7 Z726 7) 15),Z1500,Z2259,Z3505⟩,⟨(R Z964 u81 81),Z1789,Z2474,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,(R u98 Z1837 98),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u1 Z421 1),Z3944,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,Z2029,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z604,Z4118,Z604,Z604⟩,Z1407,(R u98 Z2158 98),(R u63 Z3269 63)⟩,⟨Z795,(R Z1551 u126 126),Z2307,Z3586⟩⟩,⟨⟨⟨Z194,Z3847,Z194,Z194⟩,(R Z1071 u81 81),Z1881,Z2665⟩,⟨⟨Z488,Z4023,Z488,Z488⟩,(R Z1286 u81 81),Z2054,Z2946⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,Z1433,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨(R Z828 u79 79),Z1628,Z2357,Z3633⟩⟩,⟨⟨⟨Z281,Z3885,Z281,Z281⟩,(R Z1126 u88 88),(R u98 Z1936 98),Z2707⟩,⟨⟨(R u15 Z518 15),Z4050,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1331 82),(R Z2086 u33 33),(R (R Z3013 u114 114) u126 126)⟩,⟨⟨(R Z670 u79 79),(R (R Z4166 u62 62) u126 126),(R Z670 u79 79),(R Z670 u79 79)⟩,Z1468,Z2236,Z3463⟩,⟨(R Z938 u17 17),Z1751,(R u63 (R u15 Z2398 15) 63),Z3706⟩⟩,⟨⟨⟨(R u15 (R u7 Z320 7) 15),Z3916,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1190,(R (R Z2005 u111 111) u119 119),Z2782⟩,⟨⟨Z558,Z4074,Z558,Z558⟩,Z1381,Z2117,(R (R Z3119 u123 123) u128 128)⟩,⟨Z777,Z1506,Z2266,Z3540⟩,⟨Z970,(R Z1794 u97 97),(R (R Z2484 u111 111) u128 128),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),(R u34 Z1802 34),Z2499⟩,⟨⟨Z397,Z3925,Z397,Z397⟩,Z1199,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z564 u79 79),Z4103,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1392 u95 95) u123 123),(R u34 Z2128 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨(R u15 Z782 15),(R Z1526 u62 62),Z2271,Z3559⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1044 u17 17),Z1852,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1260 u17 17),Z2040,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z612,(R (R Z4123 u62 62) u126 126),Z612,Z612⟩,Z1420,Z2170,(R u63 Z3274 63)⟩,⟨Z816,(R u63 Z1566 63),(R u125 Z2322 125),Z3595⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3860,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R Z1901 u97 97),Z2679⟩,⟨⟨Z497,Z4034,Z497,Z497⟩,(R u18 Z1299 18),Z2059,Z2958⟩,⟨⟨(R u15 Z634 15),Z4155,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1440,(R (R Z2222 u111 111) u123 123),Z3385⟩,⟨(R u82 Z907 82),(R (R Z1653 u88 88) u95 95),Z2370,Z3642⟩⟩,⟨⟨⟨Z289,Z3901,Z289,Z289⟩,(R Z1151 u55 55),(R u98 Z1944 98),(R u125 Z2735 125)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,Z1343,Z2094,Z3087⟩,⟨Z716,Z1478,Z2252,Z3489⟩,⟨Z950,Z1766,Z2446,Z3724⟩⟩⟩,⟨⟨⟨⟨Z88,Z3787,Z88,Z88⟩,(R u82 Z1000 82),(R u34 Z1813 34),Z2525⟩,⟨⟨(R (R Z403 u71 71) u88 88),Z3931,(R (R Z403 u71 71) u88 88),(R (R Z403 u71 71) u88 88)⟩,Z1208,Z2016,Z2872⟩,⟨⟨Z588,Z4109,Z588,Z588⟩,Z1398,(R u34 Z2137 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨(R u15 Z786 15),Z1532,Z2283,Z3574⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,Z1052,Z1867,Z2647⟩,⟨⟨(R u65 Z449 65),Z3957,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2044,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,Z1425,(R Z2193 u59 59),Z3321⟩,⟨Z820,(R u63 (R u15 Z1572 15) 63),Z2331,Z3603⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),(R u34 Z1906 34),Z2690⟩,⟨⟨(R Z507 u66 66),Z4040,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1316 82),Z2065,Z2969⟩,⟨⟨Z652,Z4159,Z652,Z652⟩,Z1445,Z2228,Z3434⟩,⟨Z922,(R (R (R Z1657 u88 88) u95 95) u128 128),(R Z2380 u126 126),Z3682⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),Z3907,(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,(R (R (R (R Z1179 u71 71) u88 88) u95 95) u119 119),Z1955,(R Z2749 u119 119)⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,(R Z1363 u59 59),Z2106,(R Z3094 u59 59)⟩,⟨Z722,(R u125 Z1492 125),Z2256,Z3496⟩,⟨Z961,Z1778,Z2459,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1023,(R u98 Z1828 98),Z2594⟩,⟨⟨(R u1 Z411 1),Z3937,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,Z2021,(R Z2883 u55 55)⟩,⟨⟨Z598,(R (R Z4113 u62 62) u126 126),Z598,Z598⟩,Z1403,(R u98 Z2152 98),(R u63 Z3236 63)⟩,⟨Z792,(R Z1548 u126 126),(R Z2299 u61 61),Z3579⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,Z1063,(R Z1875 u33 33),Z2655⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,(R Z1282 u81 81),Z2051,(R u125 Z2943 125)⟩,⟨⟨(R u15 Z620 15),Z4135,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1429,Z2200,Z3327⟩,⟨(R Z824 u79 79),Z1618,(R Z2354 u62 62),Z3619⟩⟩,⟨⟨⟨Z275,Z3882,Z275,Z275⟩,(R u82 Z1119 82),(R u34 Z1917 34),(R Z2697 u114 114)⟩,⟨⟨(R u15 Z513 15),Z4046,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1325 82),Z2077,Z2995⟩,⟨⟨(R Z666 u79 79),Z4163,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1453,Z2232,Z3458⟩,⟨Z935,(R u98 Z1739 98),(R u63 (R u15 Z2392 15) 63),Z3696⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z3913,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1186,(R u7 Z1971 7),Z2769⟩,⟨⟨Z547,Z4069,Z547,Z547⟩,Z1369,(R Z2114 u97 97),Z3113⟩,⟨(R u15 (R u7 Z729 7) 15),Z1501,Z2261,Z3517⟩,⟨(R Z966 u81 81),Z1790,Z2476,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3803,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1037,(R u98 Z1838 98),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u1 Z423 1),Z3945,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2031,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z605,Z4119,Z605,Z605⟩,Z1411,(R u98 Z2160 98),(R u63 Z3270 63)⟩,⟨Z796,(R u63 Z1557 63),(R u125 Z2308 125),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3848,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1072 u81 81),Z1882,(R Z2670 u50 50)⟩,⟨⟨Z489,Z4025,Z489,Z489⟩,Z1288,Z2055,Z2948⟩,⟨⟨(R u15 Z630 15),Z4139,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1436,(R Z2218 u111 111),Z3337⟩,⟨(R u18 Z890 18),Z1629,Z2359,Z3635⟩⟩,⟨⟨⟨Z282,Z3886,Z282,Z282⟩,Z1129,(R u98 Z1937 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R u15 Z519 15),Z4053,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1332 82),(R Z2088 u33 33),(R (R Z3016 u114 114) u126 126)⟩,⟨⟨Z671,(R (R Z4167 u62 62) u126 126),Z671,Z671⟩,(R Z1469 u61 61),Z2240,Z3464⟩,⟨(R Z940 u17 17),Z1754,(R u63 Z2399 63),Z3718⟩⟩,⟨⟨⟨(R u7 Z323 7),(R (R Z3917 u62 62) u126 126),(R u7 Z323 7),(R u7 Z323 7)⟩,Z1191,(R (R Z2006 u71 71) u111 111),Z2783⟩,⟨⟨(R Z559 u79 79),Z4075,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1388 u95 95),(R u34 Z2119 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u15 Z778 15),Z1508,Z2267,Z3543⟩,⟨(R u18 Z971 18),(R Z1795 u97 97),(R (R Z2485 u111 111) u128 128),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),(R u34 Z1810 34),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z3928,(R (R Z400 u71 71) u88 88),(R (R Z400 u71 71) u88 88)⟩,Z1200,Z2011,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,(R (R Z1393 u95 95) u123 123),(R u34 Z2131 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u15 Z783 15),Z1527,Z2273,Z3560⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1046 u17 17),Z1854,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1262,Z2041,Z2912⟩,⟨⟨Z613,Z4124,Z613,Z613⟩,Z1421,Z2174,Z3317⟩,⟨Z817,(R u63 Z1568 63),(R Z2324 u111 111),Z3596⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3861,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R Z1903 u97 97),Z2680⟩,⟨⟨Z498,Z4035,Z498,Z498⟩,(R u18 Z1303 18),Z2060,(R Z2962 u123 123)⟩,⟨⟨Z643,Z4156,Z643,Z643⟩,Z1441,Z2223,Z3412⟩,⟨(R u82 Z910 82),(R (R (R Z1654 u88 88) u95 95) u128 128),(R Z2376 u126 126),Z3644⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3902,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R (R Z1176 u71 71) u88 88) u95 95),(R u98 Z1948 98),(R u125 Z2743 125)⟩,⟨⟨(R u15 Z529 15),Z4060,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1344,Z2100,Z3091⟩,⟨Z718,(R u125 Z1480 125),Z2253,Z3491⟩,⟨Z951,(R Z1768 u33 33),Z2453,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u82 Z1010 82),(R u34 Z1815 34),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R (R Z404 u71 71) u88 88),Z3934,(R (R Z404 u71 71) u88 88),(R (R Z404 u71 71) u88 88)⟩,Z1235,Z2017,Z2878⟩,⟨⟨Z590,Z4110,Z590,Z590⟩,Z1399,(R u98 Z2145 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u15 Z787 15),Z1534,Z2285,Z3575⟩⟩,⟨⟨⟨Z172,Z3829,Z172,Z172⟩,Z1053,Z1868,Z2652⟩,⟨⟨(R u65 Z450 65),Z3958,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,Z2045,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z617,Z4130,Z617,Z617⟩,Z1426,(R Z2195 u59 59),Z3323⟩,⟨Z821,(R u63 (R u15 Z1573 15) 63),Z2333,Z3613⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1107 82),(R u34 Z1910 34),Z2691⟩,⟨⟨(R Z509 u66 66),Z4041,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),Z2067,(R (R Z2990 u50 50) u62 62)⟩,⟨⟨Z653,Z4160,Z653,Z653⟩,Z1446,Z2229,Z3437⟩,⟨Z924,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2385 63),Z3684⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),Z3908,(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,(R (R (R (R Z1180 u71 71) u88 88) u95 95) u119 119),Z1958,Z2753⟩,⟨⟨Z541,(R (R Z4064 u62 62) u126 126),Z541,Z541⟩,(R Z1364 u59 59),Z2109,(R Z3096 u59 59)⟩,⟨Z723,(R u125 Z1493 125),Z2257,Z3498⟩,⟨Z962,Z1779,Z2460,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1025,(R u98 Z1829 98),Z2610⟩,⟨⟨(R u1 Z414 1),Z3938,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1245,Z2025,(R Z2884 u55 55)⟩,⟨⟨Z600,Z4114,Z600,Z600⟩,Z1404,(R u98 Z2154 98),(R u63 Z3246 63)⟩,⟨Z793,(R Z1549 u126 126),(R Z2300 u61 61),Z3581⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3837,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1064,(R Z1877 u33 33),Z2656⟩,⟨⟨(R Z484 u2 2),Z4018,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1283 u81 81),Z2052,(R u125 Z2944 125)⟩,⟨⟨(R u15 Z621 15),Z4136,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1430,Z2205,Z3328⟩,⟨(R Z825 u79 79),Z1620,(R Z2355 u62 62),Z3620⟩⟩,⟨⟨⟨Z276,Z3883,Z276,Z276⟩,(R u82 Z1120 82),(R u34 Z1922 34),(R Z2699 u114 114)⟩,⟨⟨Z516,Z4048,Z516,Z516⟩,(R u82 Z1328 82),Z2080,Z3007⟩,⟨⟨(R Z667 u79 79),(R (R Z4164 u62 62) u126 126),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1455,Z2233,Z3460⟩,⟨Z936,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2394 63),Z3697⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z3914,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1187,(R Z1979 u55 55),(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z548,Z4070,Z548,Z548⟩,Z1370,(R Z2115 u97 97),Z3117⟩,⟨(R u15 (R u7 Z735 7) 15),Z1502,Z2262,Z3521⟩,⟨(R Z967 u81 81),Z1791,Z2479,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3805,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u98 Z1839 98),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u1 Z424 1),Z3946,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1254,Z2033,(R (R Z2908 u88 88) u119 119)⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,Z1412,(R u98 Z2161 98),(R u63 Z3271 63)⟩,⟨Z797,(R u63 Z1560 63),Z2309,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3849,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1074 u81 81),Z1892,(R Z2671 u50 50)⟩,⟨⟨Z491,Z4030,Z491,Z491⟩,(R u18 Z1290 18),Z2056,(R u125 Z2955 125)⟩,⟨⟨(R u15 Z631 15),(R (R Z4140 u62 62) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1437,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨(R u18 Z891 18),Z1630,Z2362,Z3637⟩⟩,⟨⟨⟨Z283,Z3895,Z283,Z283⟩,(R u7 Z1132 7),(R u98 Z1938 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z522,Z4054,Z522,Z522⟩,(R u82 Z1334 82),(R Z2089 u33 33),(R (R Z3017 u114 114) u126 126)⟩,⟨Z694,(R Z1470 u61 61),Z2241,Z3465⟩,⟨(R Z941 u17 17),Z1763,(R u63 (R u15 Z2401 15) 63),Z3719⟩⟩,⟨⟨⟨Z353,Z3918,Z353,Z353⟩,Z1192,(R (R Z2007 u71 71) u119 119),Z2795⟩,⟨⟨(R Z560 u79 79),Z4076,(R Z560 u79 79),(R Z560 u79 79)⟩,(R (R Z1389 u95 95) u123 123),(R u34 Z2122 34),(R Z3121 u123 123)⟩,⟨(R u15 Z779 15),Z1512,Z2268,Z3545⟩,⟨(R u18 Z972 18),(R Z1796 u97 97),(R (R Z2486 u111 111) u128 128),Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
