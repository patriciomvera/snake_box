import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 117658213859356) (lf 141838208024582) (lf 141838208024582)) (lf 792729753094504590) (lf 62128917192781) (lf 13577380161131920359472)) (node (node (lf 927837190414786694) (lf 128657893703776) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170901) (lf 16443482325) (lf 16242262234)) (node (lf 1946378251) (lf 4362575917) (lf 1810525) (lf 3522871)) (node (lf 127005875298439) (lf 15638012041) (lf 127558852821158) (lf 3359083))) (node (node (node (lf 13356032135) (lf 1917034) (lf 13356032135) (lf 13356032135)) (lf 62125695672337) (lf 123709085556881) (lf 1666395641519816754)) (node (lf 7674638247921714299016) (lf 101717107859607) (lf 119311441748167) (lf 8658034801)) (node (lf 121506840682645) (lf 11806492703664302850080) (lf 123709890928797) (lf 3227973)) (node (lf 15637815465) (lf 129206509461643) (lf 136904835915977) (lf 3424627))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 106114751766673) (lf 50033618214931) (lf 66528306159669)) (node (lf 14161436819) (lf 4362543157) (lf 6510288981) (lf 3547567)) (node (lf 53330676293649) (lf 47834058006599) (lf 106390194929471084095537184) (lf 3359063)) (node (lf 129204361715851) (lf 14832771277) (lf 15906726091) (lf 3375485))) (node (node (node (lf 1171471) (lf 133054732320846) (lf 1171471) (lf 1171471)) (lf 7717969971) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (lf 47832446984199) (lf 4093992987) (lf 1794139) (lf 3326247)) (node (lf 30239724216359) (lf 1646665) (lf 194621209395299) (lf 3408225)) (node (lf 15906250925) (lf 114912858300615) (lf 132507057873069) (lf 95667175669776)))) (node (node (node (node (lf 9799024774) (lf 128653330300956) (lf 9799024774) (lf 9799024774)) (lf 1450033) (lf 62127843385361) (lf 132506789224625)) (node (node (lf 44533509398543) (lf 128658296356966) (lf 44533509398543) (lf 44533509398543)) (lf 16443187381) (lf 1761367) (lf 7852499005)) (node (lf 10404368996933625331722) (lf 105565801316524) (lf 6241869909) (lf 3473723)) (node (lf 1035927981531652230) (lf 58829979639883) (lf 1908841) (lf 3539307))) (node (node (node (lf 92368641532038) (lf 100067235512366) (lf 92368641532038) (lf 92368641532038)) (lf 62126769446929) (lf 132505178546321) (lf 16443662547)) (node (lf 1812127763) (lf 828762948696850582) (lf 118761685926086) (lf 8657969217)) (node (lf 8117414157133615939724) (lf 106115288670369) (lf 1008927827197264028) (lf 3162443)) (node (lf 1400875) (lf 1679437) (lf 136904835670185) (lf 3309941))) (node (node (node (lf 13624369291) (lf 119859653066816) (lf 13624369291) (lf 13624369291)) (lf 132504104607913) (lf 12470512451469814947858) (lf 8121131061)) (node (lf 3557007381) (lf 66524816023593) (lf 8120967257) (lf 3490073)) (node (lf 123708011454609) (lf 118211393167559) (lf 123709890961617) (lf 3490135)) (node (lf 128654538793098) (lf 14832738445) (lf 15772442795) (lf 3473789))) (node (node (node (lf 43433863536651) (lf 126458199326806) (lf 43433863536651) (lf 43433863536651)) (lf 133602945179827) (lf 6241820755) (lf 136905641238745)) (node (lf 117657878806662) (lf 172626681348122) (lf 50033349713947) (lf 3440943)) (node (lf 56628540203047) (lf 7047094345) (lf 16242262243) (lf 3514795)) (node (lf 1433647) (lf 114363102478534) (lf 131957302050988) (lf 117657408552976)))) (node (node (node (node (lf 2617434119) (lf 1425454) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 114912858316945) (lf 132506722107568)) (node (node (lf 88520417992841) (lf 131957099724906) (lf 88520417992841) (lf 88520417992841)) (lf 31339772796967) (lf 52232775720983) (lf 1711438234930348092)) (node (lf 119857237680274) (lf 1581121) (lf 6510321693) (lf 3375425)) (node (lf 3825606697) (lf 12175328513094859710474) (lf 66527500755017) (lf 3408241))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 97318524526737) (lf 8855378520966094717072) (lf 134706483585203)) (node (lf 5570453523) (lf 35737953558581) (lf 1777753) (lf 3195139)) (node (lf 2214830097) (lf 106115489988768) (lf 6510338127) (lf 3359055)) (node (lf 3154468875) (lf 6241787981) (lf 1117024664621220008) (lf 3408249))) (node (node (node (lf 15944059559947) (lf 131954281152576) (lf 15944059559947) (lf 15944059559947)) (lf 8855234388183685070992) (lf 118211795902611) (lf 134706483601589)) (node (lf 117108525670547) (lf 136901614297269) (lf 123709622509769) (lf 3522845)) (node (lf 368681) (lf 118210990497927) (lf 123709823844560) (lf 3440987)) (node (lf 4094042157) (lf 44535523139599) (lf 1941613) (lf 3383707))) (node (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 133053122240658) (lf 7852499029) (lf 136905574121688)) (node (lf 5972959255) (lf 4362575901) (lf 121510733439179) (lf 3211569)) (node (lf 10847144912192706764806) (lf 14564270279) (lf 1612345848116297798) (lf 3342691)) (node (lf 1360113478899384334) (lf 113813011087502) (lf 1974385) (lf 128652524994576)))) (node (node (node (node (lf 11208351879) (lf 1753174) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 132506252353743) (lf 64329148555315)) (node (node (lf 114910844559501) (lf 136355548954736) (lf 114910844559501) (lf 114910844559501)) (lf 1396146674501730326) (lf 12617996333166656897046) (lf 1056889)) (node (lf 51129237069837) (lf 35737953509409) (lf 123709890977997) (lf 3506497)) (node (lf 12416524455) (lf 120410282221707) (lf 13282196226605859799080) (lf 3506545))) (node (node (node (lf 9597722763) (lf 119858981978166) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 1728595) (lf 133605898215603)) (node (lf 12013723795) (lf 4362543159) (lf 66526963769431) (lf 3416479)) (node (lf 53330676293661) (lf 1745097) (lf 12913153249393756520526) (lf 3490127)) (node (lf 10994736874783114616842) (lf 14027432139) (lf 1630362445917470762) (lf 3506553))) (node (node (node (lf 918820095555379338) (lf 123159127523406) (lf 918820095555379338) (lf 918820095555379338)) (lf 1466419) (lf 120410953375891) (lf 2039929)) (node (lf 5838659603) (lf 136902151184565) (lf 136904298930377) (lf 3309861)) (node (lf 1482921) (lf 127008023044231) (lf 1859683) (lf 3211615)) (node (lf 11611234445) (lf 12322785372643846045710) (lf 7584194637) (lf 3506559))) (node (node (node (lf 113811198697607) (lf 131956025983066) (lf 113811198697607) (lf 113811198697607)) (lf 4094107701) (lf 14295916693) (lf 136904768684216)) (node (lf 10330573028833030750216) (lf 4094009373) (lf 14698569931) (lf 3408183)) (node (lf 127005875314855) (lf 15638077641) (lf 128108608643271) (lf 3457383)) (node (lf 97318524477583) (lf 62127843434569) (lf 62129454063665) (lf 1277980))))) (node (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 96768768688270) (lf 62127843418129) (lf 132507057856721)) (node (node (lf 927837190347636870) (lf 131956428636256) (lf 927837190347636870) (lf 927837190347636870)) (lf 16443154611) (lf 14832803989) (lf 8657936445)) (node (lf 6107144219) (lf 4362575901) (lf 53332555817037) (lf 3359035)) (node (lf 819750800968704134) (lf 8560262142083443769480) (lf 1044962122311188646) (lf 3391851))) (node (node (node (lf 1140924423) (lf 1966192) (lf 1140924423) (lf 1140924423)) (lf 35737416572945) (lf 132505178579089) (lf 1666395641519685682)) (node (lf 7674638256168252850316) (lf 100617327796375) (lf 119311441748119) (lf 8658034785)) (node (lf 6936696433977169445004) (lf 106115557171377) (lf 123709890863261) (lf 3293509)) (node (lf 12416524425) (lf 981897982156300426) (lf 136904835915945) (lf 3473779))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 132504104607917) (lf 63227757748243) (lf 7852679253)) (node (lf 7748434236364146507923) (lf 66524816023605) (lf 8120901717) (lf 3383707)) (node (lf 106113677893777) (lf 56630687948871) (lf 106390194929471084095471648) (lf 3408215)) (node (lf 95669055742090) (lf 15906513101) (lf 15906726059) (lf 3391869))) (node (node (node (lf 25839664226315) (lf 136353267253326) (lf 25839664226315) (lf 25839664226315)) (lf 7717937171) (lf 1089990970954113170) (lf 13872528070710125199416)) (node (lf 118209782145171) (lf 172627352502314) (lf 52233044189267) (lf 3244331)) (node (lf 56628003282983) (lf 5973286983) (lf 133606435250403) (lf 3440993)) (node (lf 12684992653) (lf 114912858300559) (lf 130307900154029) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 35737416622125) (lf 62128917192721) (lf 132506990739664)) (node (node (lf 82209907429036952849072140) (lf 131956831289446) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 16443220149) (lf 52232775721043) (lf 7315628093)) (node (lf 120407060603027) (lf 105565801316508) (lf 6241869853) (lf 3506491)) (node (lf 3288670247) (lf 58829174300683) (lf 66528037642343) (lf 3244397))) (node (node (node (lf 109962438189190) (lf 105564793733166) (lf 109962438189190) (lf 109962438189190)) (lf 91880723694654925561987088) (lf 132506252353681) (lf 16443662515)) (node (lf 5570224147) (lf 101167352037526) (lf 118761685926038) (lf 8657838145)) (node (lf 8117414155484147122316) (lf 869298094524989600) (lf 995415378645057692) (lf 3244363)) (node (lf 3154485291) (lf 5436448843) (lf 1117024664621465768) (lf 3342709))) (node (node (node (lf 13624500363) (lf 123158187999296) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 12470512453668838203410) (lf 13724918087124272185396)) (node (lf 5704491029) (lf 8120705081) (lf 8120901705) (lf 3162395)) (node (lf 105563922071696) (lf 127007486189767) (lf 123709890961569) (lf 3539287)) (node (lf 1417261) (lf 15906480269) (lf 129207851638955) (lf 3506557))) (node (node (node (lf 43433863536647) (lf 128657222615126) (lf 43433863536647) (lf 43433863536647)) (lf 133602945163411) (lf 7852433491) (lf 136905641238713)) (node (lf 117659959222418) (lf 1548349) (lf 12765570287955625001034) (lf 3457327)) (node (lf 56628003266567) (lf 7047159881) (lf 1892455) (lf 3539297)) (node (lf 26941189349415) (lf 936862535504150670) (lf 1080994218401956012) (lf 119856431841296)))) (node (node (node (node (lf 9597689991) (lf 1490998) (lf 9597689991) (lf 9597689991)) (lf 26941189333009) (lf 123709085573321) (lf 1085497268139327664)) (node (node (lf 97317584773263) (lf 133056611369066) (lf 97317584773263) (lf 97317584773263)) (lf 30239992635415) (lf 52232641470535) (lf 1711438234393477180)) (node (lf 119857237680266) (lf 35738222010417) (lf 6241820701) (lf 3408193)) (node (lf 7046832169) (lf 120410416455883) (lf 66527500754985) (lf 3441009))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 8855446076609906966672) (lf 16309313747)) (node (lf 10134659219) (lf 3825655861) (lf 53332287348821) (lf 3293443)) (node (lf 4362346525) (lf 106115221553312) (lf 6376087639) (lf 3408207)) (node (lf 7181033515) (lf 7315529805) (lf 1925227) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 133053792796736) (lf 42333143965709) (lf 42333143965709)) (lf 8855301943827497320592) (lf 120410819158163) (lf 136905641074869)) (node (lf 116558702747794) (lf 106115288719529) (lf 136904298930391) (lf 3178789)) (node (lf 434221) (lf 127008023109831) (lf 123709823844512) (lf 3473755)) (node (lf 7315365933) (lf 44535523106831) (lf 7584194667) (lf 3408255))) (node (node (node (lf 113809185431687) (lf 123159932829786) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 14564368595) (lf 136905574121656)) (node (lf 5973155863) (lf 532541) (lf 14832853203) (lf 3244337)) (node (lf 100617059377319) (lf 15638012103) (lf 1612345848116297766) (lf 3359079)) (node (lf 1360112928808026126) (lf 1712209) (lf 62129722695761) (lf 131951059927056)))) (node (node (node (node (lf 13355835527) (lf 1785946) (lf 13355835527) (lf 13355835527)) (lf 62125695688721) (lf 123709085573265) (lf 64329148424243)) (node (node (lf 114910844690577) (lf 136355683172466) (lf 114910844690577) (lf 114910844690577)) (lf 1396146124410372118) (lf 12617969311018801217558) (lf 1056881)) (node (lf 85837127663781805736280084) (lf 11806492703664571351088) (lf 123709890977949) (lf 3522881)) (node (lf 11342766217) (lf 129206375243915) (lf 136905372803303) (lf 3539313))) (node (node (node (lf 10403029131) (lf 123157516910646) (lf 10403029131) (lf 10403029131)) (lf 106114751783057) (lf 63227757764691) (lf 1099011914909499570)) (node (lf 14161207443) (lf 66524816023607) (lf 6510288983) (lf 3449251)) (node (lf 4362346513) (lf 1745101) (lf 1843297) (lf 3539279)) (node (lf 96218878664843) (lf 14832738507) (lf 1630362445917274154) (lf 3539321))) (node (node (node (lf 918828891648401546) (lf 126457662455886) (lf 918828891648401546) (lf 918828891648401546)) (lf 3691421747) (lf 133605092909203) (lf 66528306077785)) (node (lf 5838659591) (lf 136902151184553) (lf 1008925627905638600) (lf 3326245)) (node (lf 1482925) (lf 963883583378350214) (lf 63229100089443) (lf 3318163)) (node (lf 15906218155) (lf 12322848423588720623630) (lf 7584194605) (lf 3539327))) (node (node (node (lf 783705509597364358) (lf 133055537627226) (lf 783705509597364358) (lf 783705509597364358)) (lf 7852204085) (lf 14832836821) (lf 1990891)) (node (lf 1269787) (lf 499757) (lf 14698569883) (lf 3424567)) (node (lf 100617059360903) (lf 14027399305) (lf 128108608643239) (lf 3506535)) (node (lf 96218744414351) (lf 62128917192783) (lf 13577380161132188991568) (lf 100066027552796))))) (node (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 96768768655502) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 1187857) (lf 133055940280416) (lf 1187857) (lf 1187857)) (lf 12685090997) (lf 16443416725) (lf 7852630109)) (node (lf 6107127827) (lf 106115557138589) (lf 6510321755) (lf 3391803)) (node (lf 1035923583082487942) (lf 1663051) (lf 127558852591782) (lf 3441003))) (node (node (node (lf 2751602697) (lf 1982578) (lf 2751602697) (lf 2751602697)) (lf 62126769446953) (lf 132506252353737) (lf 1666395090623021106)) (node (lf 7674638256168252833928) (lf 101167352135846) (lf 119311441649815) (lf 8658034753)) (node (lf 8117288054694580748428) (lf 106115557171361) (lf 1008927827197329612) (lf 3342661)) (node (lf 15637881001) (lf 1053955576194228362) (lf 136905372803273) (lf 3506547))) (node (node (node (lf 13624270987) (lf 113262583201856) (lf 13624270987) (lf 13624270987)) (lf 132503030833297) (lf 63228026183699) (lf 7852679221)) (node (lf 1220629) (lf 8120639541) (lf 66526963769417) (lf 3211535)) (node (lf 123705863938193) (lf 47834057990151) (lf 106390194929471083827036192) (lf 3424599)) (node (lf 128654538801323) (lf 14027432077) (lf 130307900137643) (lf 3416479))) (node (node (node (lf 25839664226311) (lf 119861129461846) (lf 25839664226311) (lf 25839664226311)) (lf 11289920813158069854226) (lf 1744981) (lf 13872528070710125068344)) (node (lf 118209782145159) (lf 172627352502298) (lf 52233044189211) (lf 3359023)) (node (lf 56628540153895) (lf 7047028807) (lf 15705358563) (lf 3473761)) (node (lf 15906349229) (lf 114912858267791) (lf 132507057627309) (lf 105562780467216)))) (node (node (node (node (lf 2617368583) (lf 133051376877596) (lf 2617368583) (lf 2617368583)) (lf 26941189365777) (lf 123709085573325) (lf 132506990739632)) (node (node (lf 82209907429036952849055752) (lf 133056342933606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9002857885867424759956) (lf 48934106587159) (lf 1711438234930479196)) (node (lf 120407060603019) (lf 105565801250972) (lf 6510321749) (lf 3522875)) (node (lf 3825541159) (lf 58829979607051) (lf 62129454243913) (lf 3309933))) (node (node (node (lf 1138699) (lf 123156980039726) (lf 1138699) (lf 1138699)) (lf 91882494649641645356941328) (lf 8855446076609906966728) (lf 134706483716307)) (node (lf 3422773267) (lf 100617260679318) (lf 118761685827734) (lf 3162371)) (node (lf 8117414157133615890572) (lf 106115490054320) (lf 6510338139) (lf 3293515)) (node (lf 58827026571307) (lf 6241755211) (lf 1080992019110232232) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 126456722931776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607889) (lf 120410953392339) (lf 136905641320661)) (node (lf 46732801187861) (lf 8120639529) (lf 123709622509781) (lf 3391773)) (node (lf 123156108116112) (lf 113812943986823) (lf 123709890896033) (lf 3359067)) (node (lf 3288703019) (lf 8707854109071898132620) (lf 15772246187) (lf 3539325))) (node (node (node (lf 9961593089371192508422) (lf 131955757547606) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 100067639189650) (lf 6241853525) (lf 136905641107641)) (node (lf 117659959222406) (lf 4362575925) (lf 12765570287955625000986) (lf 3506479)) (node (lf 56628540137479) (lf 99135754527527676485877768) (lf 57731273482279) (lf 3162467)) (node (lf 1360113478899417126) (lf 114363102478478) (lf 130307833036972) (lf 123154966773776)))) (node (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 62125695688745) (lf 132505178595529) (lf 1990771)) (node (node (lf 114909770817679) (lf 136355146301546) (lf 114909770817679) (lf 114909770817679)) (lf 1396146674501828646) (lf 52232641470487) (lf 1056863)) (node (lf 119857170497674) (lf 35738222010401) (lf 6241755165) (lf 3440961)) (node (lf 7046897705) (lf 129206509478091) (lf 66528037642313) (lf 3457393))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 106114751783081) (lf 8855446076609906933904) (lf 16309313715)) (node (lf 14161191059) (lf 66524279136309) (lf 66526426882133) (lf 3326211)) (node (lf 6509830173) (lf 178126521466952) (lf 6376087631) (lf 3440975)) (node (lf 58827026554891) (lf 7315628109) (lf 59930564976683) (lf 3449251))) (node (node (node (lf 95117487743115) (lf 136352327729216) (lf 95117487743115) (lf 95117487743115)) (lf 8855301943827497287824) (lf 133604958691475) (lf 134706416484532)) (node (lf 116560313360530) (lf 136902151184567) (lf 136903762043081) (lf 3195173)) (node (lf 160532187676712) (lf 118211393151111) (lf 123709823778976) (lf 3490139)) (node (lf 11879686315) (lf 52232104534087) (lf 7315742797) (lf 3441023))) (node (node (node (lf 113811198713999) (lf 126458467762266) (lf 113811198713999) (lf 113811198713999)) (lf 3825639475) (lf 14832804051) (lf 136905573990584)) (node (lf 5973155849) (lf 4094074909) (lf 14832853195) (lf 3162419)) (node (lf 127005338443943) (lf 13490512009) (lf 1612345848116068390) (lf 3408231)) (node (lf 97318524510375) (lf 53331750412365) (lf 62129722695729) (lf 133050571571216)))) (node (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 132505178595473) (lf 63228563054643)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 12617996333166656798742) (lf 1056865)) (node (lf 85837127663781805736280076) (lf 11806492703664571351072) (lf 121510733455517) (lf 3547567)) (node (lf 15637749927) (lf 129207314800843) (lf 132506789404873) (lf 3359091))) (node (node (node (lf 11476770955) (lf 126456051843126) (lf 11476770955) (lf 11476770955)) (lf 132504104607919) (lf 63228026200147) (lf 2007157)) (node (lf 12013756563) (lf 66524279136297) (lf 66526426882121) (lf 3482023)) (node (lf 6509830161) (lf 14228750536) (lf 53332690018385) (lf 3162451)) (node (lf 129204361732267) (lf 15906480331) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 128656685744206) (lf 918828892453707914) (lf 918828892453707914)) (lf 7717953587) (lf 981902380739747986) (lf 66528306077753)) (node (lf 5838921751) (lf 864792845495992488) (lf 1117012018962530504) (lf 3162407)) (node (lf 12081004712) (lf 1035941177416278150) (lf 194620672491619) (lf 3342687)) (node (lf 12685025453) (lf 12322848423588720590862) (lf 13429734148749316948012) (lf 85771570872336))) (node (node (node (lf 927820697673220230) (lf 136354072559706) (lf 927820697673220230) (lf 927820697673220230)) (lf 12416622771) (lf 16443449557) (lf 1990875)) (node (lf 1946378259) (lf 499741) (lf 14698504347) (lf 3473719)) (node (lf 127005875364007) (lf 15638143177) (lf 128108608413863) (lf 3539303)) (node (lf 792729753094504590) (lf 53331750412305) (lf 13577380161132188991536) (lf 105563585773596))))) (node (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 53331750363153) (lf 132507057660081)) (node (node (lf 26940249612303) (lf 136354475212896) (lf 26940249612303) (lf 26940249612303)) (lf 12416622741) (lf 9003002018649834406036) (lf 7852630077)) (node (lf 6107127819) (lf 106115557073053) (lf 53332555816989) (lf 3440955)) (node (lf 1035927981128999046) (lf 58829174317131) (lf 127008761233574) (lf 3457387))) (node (node (node (lf 4899086345) (lf 2031736) (lf 4899086345) (lf 4899086345)) (lf 62125695639569) (lf 123709085524113) (lf 16443662563)) (node (lf 1204243) (lf 101167352135830) (lf 118211661586583) (lf 8657969249)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 1008927827197329564) (lf 3424585)) (node (lf 15637749897) (lf 1053962173263995018) (lf 136905372803241) (lf 3539315))) (node (node (node (lf 11476885643) (lf 117660629778496) (lf 11476885643) (lf 11476885643)) (lf 106114751733905) (lf 12470404365078758055954) (lf 8121131093)) (node (lf 1946329107) (lf 4362543145) (lf 6510288969) (lf 3490065)) (node (lf 123708011454621) (lf 56630687883271) (lf 106390194929469984315408416) (lf 3473751)) (node (lf 128654404575370) (lf 15906611405) (lf 15772442827) (lf 3441021))) (node (node (node (lf 43433863553039) (lf 123159664394326) (lf 43433863553039) (lf 43433863553039)) (lf 100617462112403) (lf 5973385299) (lf 13872528070709319761976)) (node (lf 100065692762246) (lf 172627352436762) (lf 51133398278171) (lf 3408175)) (node (lf 30239724199943) (lf 5973352521) (lf 16242229475) (lf 3490145)) (node (lf 8707709976289488486540) (lf 113813078204559) (lf 131957302051020) (lf 113259361976336)))) (node (node (node (node (lf 4764852231) (lf 136349911810076) (lf 4764852231) (lf 4764852231)) (lf 62125695688749) (lf 132505178595533) (lf 132506990543024)) (node (node (lf 88520417992845) (lf 136354877866086) (lf 88520417992845) (lf 88520417992845)) (lf 1499191) (lf 52232775721031) (lf 1711438234930479164)) (node (lf 85772310036618) (lf 103915929829532) (lf 6510321741) (lf 3350935)) (node (lf 7046766631) (lf 12175256455500821782538) (lf 62129454243881) (lf 3375473))) (node (node (node (lf 1812062219) (lf 131953073193006) (lf 1812062219) (lf 1812062219)) (lf 106114751783085) (lf 8265082710607389065360) (lf 134706483716275)) (node (lf 5570256915) (lf 1515577) (lf 118211594469526) (lf 3187075)) (node (lf 1318945) (lf 106115490054304) (lf 6510338135) (lf 3342667)) (node (lf 7181017131) (lf 7315497035) (lf 1117020816129196200) (lf 3375481))) (node (node (node (lf 1155085) (lf 128655746220096) (lf 1155085) (lf 1155085)) (lf 7084346957107568115856) (lf 133605092925651) (lf 136905641320629)) (node (lf 99516339626131) (lf 106115288719541) (lf 136903762043093) (lf 3490077)) (node (lf 123158188531856) (lf 127008023060679) (lf 123709622460577) (lf 3391835)) (node (lf 4094009387) (lf 1695823) (lf 1062978719843958954) (lf 3359103))) (node (node (node (lf 96216999387275) (lf 133055269191766) (lf 96216999387275) (lf 96216999387275)) (lf 133052988022930) (lf 7852466261) (lf 136904835801273)) (node (lf 5972877333) (lf 4362575917) (lf 12765570287955624935450) (lf 3522863)) (node (lf 10847144907794660253702) (lf 14027399367) (lf 57731273252903) (lf 3309923)) (node (lf 1360113478899417102) (lf 114363102445710) (lf 131957301805228) (lf 126453501706256)))) (node (node (node (node (lf 10134610055) (lf 1687630) (lf 10134610055) (lf 10134610055)) (lf 35737416622097) (lf 114912858284177) (lf 64329148555347)) (node (node (lf 114910844559503) (lf 133057014022256) (lf 114910844559503) (lf 114910844559503)) (lf 1396146674501828630) (lf 12617996333166656897094) (lf 25636634718)) (node (lf 1286173) (lf 35738221944865) (lf 123709890978005) (lf 3473729)) (node (lf 11879653543) (lf 113813212455051) (lf 66528037642281) (lf 3482023))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 97318524493969) (lf 8855446076609772716176) (lf 16309182643)) (node (lf 10403111059) (lf 35737953558569) (lf 53332287348809) (lf 3350935)) (node (lf 53328528777233) (lf 1679561) (lf 6376054863) (lf 3457359)) (node (lf 7181000715) (lf 6241755149) (lf 1630362445917470794) (lf 3473785))) (node (node (node (lf 774704907479523466) (lf 119860592590926) (lf 774704907479523466) (lf 774704907479523466)) (lf 8855301943827363070096) (lf 133605361377491) (lf 136355885252788)) (node (lf 1237015) (lf 136901614297257) (lf 136904298930389) (lf 3227941)) (node (lf 1417385) (lf 127007486173319) (lf 123709555343520) (lf 3539291)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 7315742765) (lf 3473791))) (node (node (node (lf 113811198697611) (lf 128657491050586) (lf 113811198697611) (lf 113811198697611)) (lf 7852171315) (lf 16443416787) (lf 1121530463204868280)) (node (lf 10330573028833030750228) (lf 499765) (lf 14832853147) (lf 3359031)) (node (lf 100616656707719) (lf 14564335817) (lf 1612345298024710182) (lf 3424615)) (node (lf 97318524510351) (lf 53331750412361) (lf 62129722499121) (lf 136349106503696)))) (node (node (node (node (lf 13355901063) (lf 1884262) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 132506252353741) (lf 1666395641519816786)) (node (lf 7674566190327676371080) (lf 101717107957911) (lf 12617996332616565440534) (lf 1056833)) (node (lf 88521223397517) (lf 11806492703664571285536) (lf 121510733389981) (lf 3178821)) (node (lf 12416589993) (lf 120410416439435) (lf 132506789404841) (lf 3391859))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 63228026216531) (lf 8121131123)) (node (lf 14161240211) (lf 8120639543) (lf 8120901719) (lf 3514795)) (node (lf 6510092321) (lf 1630279) (lf 106390194929471084095537232) (lf 3342675)) (node (lf 129204227498123) (lf 13758980237) (lf 15906726115) (lf 3219847))) (node (node (node (lf 918828892453732493) (lf 131955220676686) (lf 918828892453732493) (lf 918828892453732493)) (lf 3691405331) (lf 1089988771796639890) (lf 66527500640313)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 1117015867454554312) (lf 3211559)) (node (lf 1368103) (lf 1035945575462789254) (lf 194621209362531) (lf 3375457)) (node (lf 11879686285) (lf 12322848423038629232654) (lf 132507057873101) (lf 1179664))) (node (node (node (lf 927837190414786698) (lf 126458870415456) (lf 927837190414786698) (lf 927837190414786698)) (lf 12685058227) (lf 14564368533) (lf 1925339)) (node (lf 50029725442067) (lf 4362575925) (lf 990912328639266970) (lf 3506487)) (node (lf 127005338427527) (lf 14564270217) (lf 127558852821190) (lf 3309929)) (node (lf 96768768688294) (lf 62127843434513) (lf 13577380161132188794928) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20b244ec4570951 0x20aa416c7ed0436 0x1f92415c21b0452 0x1f8641587e10432) (w 0xfb2415c3770679 0x1dca44fc3f106de 0x1ed437448a18fa2 0x221a452c7771147)) (q (w 0x1c42453c87f0b16 0x132444148a98fa2 0x10c03d48ab9132 0x1d420883ec915b) (w 0x1c6e360871a915f 0x22c644784c910fd 0x1c54459c7b50f65 0x1ecc3da8792916b))) (q (q (w 0x22e63e886e4916f 0x19823b1c7b50ec5 0x1f3c34b48bb8b16 0x1f443d748bd8d86) (w 0x1aec3d98664917f 0x23063e8875e8f67 0x1d7c461c7d10f9d 0x231e2a288c58d2e)) (q (w 0x15c4464c8a10f5d 0x1c0a465c58b1176 0x102c3f747038fa2 0x102c3ef48cd9116) (w 0x1af43bc48cf9046 0x1edc469c57711a3 0x230e46187ae91ab 0x236645d88d78d2e)))) (q (q (q (w 0x1bda372c8a90dc9 0x6742d848bf917e 0x237600b83ee91b7 0xfbc46fc3b91055) (w 0x238e3e8878e91c3 0x1a5c30088e58f9e 0x104420b833c91cf 0x23ae1cb833c91d3)) (q (w 0x7b2363c7690d8d 0x22e43c748ed82d2 0xc82478c1ed11df 0x1f6434b48f38432) (w 0x102c09e854491eb 0x238647083f091ef 0x23e640e852d1035 0x204447dc1b303dd))) (q (q (w 0x197e32f860091fb 0x1d7c3c783210a8a 0x1ef437a48ff8e22 0x9960aa82650da6) (w 0x1bd61b9857d0b5d 0x103c480c39707d1 0x2416179831a9207 0x1a3a32bc2890cad)) (q (w 0x241e34c864905ee 0x242630883c30c19 0x242e10a85970bf9 0x24361b783770959) (w 0x17ec3b9c8e30ee5 0x174c2c58575121f 0x22dc2fe49118d32 0x244e2e9858b0cce))))) (q (q (q (q (w 0x103c19e49158d32 0x9b248bc36f06ba 0x166c306426d84fa 0x246e23988de9233) (w 0x1d8248ec17d0b01 0x155a48fc7c30f8a 0x1b0c3e049218832 0x24963b487669247)) (q (w 0x24a62a189278e32 0xcca39bc7970e6d 0x10942ab492b8492 0x1ce63b48738925b) (w 0x1aec37d492f8dda 0x1f0c3e287129263 0x24d6299881a9267 0x42c49bc10d0011))) (q (q (w 0x1d363e8874c9273 0x1afc385493b8ebe 0x24fe3e28704927b 0x1f0249ec93d0ea9) (w 0x77418749418e9a 0x1c924a1c32f0666 0x1b6c19a89458d6e 0x2526209833c928f)) (q (w 0x25224a5c35307d1 0x1f5434b49498a32 0x25360d988208fab 0x204a4a7c1e10661) (w 0x5f40ff495184c2 0x255635e86ea92a7 0x4424abc71703e2 0xcf2088c113000e)))) (q (q (q (w 0x14dc40c4113881a 0x1f4437b4959902e 0x256e45a86648def 0x1bfa4aec6f70e21) (w 0x1ed43a246bf8d7e 0x1d063e8874092bf 0x258630086c10f35 0x1a5c37587970fad)) (q (w 0x1bba4b1c1f10dd7 0x6ec10149658d82 0x25a6117833092cf 0x210a4b5c17d0559) (w 0x20de41d88370972 0x1f0a4b6c7410ebd 0x684339496f8f8a 0x212c15d888692e3))) (q (q (w 0x8bc0ae49739076 0x25de38f833492eb 0x1ade0aa86b70db5 0x25d236dc52f1039) (w 0x249c18f4975846a 0x25ee22c84aa92f3 0x1be24bec23d0659 0x25fe14d82e5127e)) (q (w 0x1cc248fc91f0a8d 0x1f143a747318fa2 0x13b44c1c7431303 0x1a7c34c8854930b) (w 0x26261a983ee930f 0x262e34e8699110d 0xcc237dc8a30df5 0x11403d48a38486)))))) (q (q (q (q (q (w 0xcf24c6c3ef07d2 0x263e2aa83e90776 0x1aec3a2849d1031 0x9fc15249918dd2) (w 0x2656206898e9327 0xeec28c81110099 0x5f44c989748223 0x265e49a88189327)) (q (w 0x81a4ccc17d0b09 0xd7c025899b82fa 0x267603b83ef07da 0x267e446843f10e9) (w 0x1a5c18f88a90f9d 0x7fa4d0c3031153 0x1064119860f03b6 0x26962c585749347))) (q (q (w 0x208236dc6db1031 0x26a641289a78ab6 0x173a4d5c55b1101 0x178e1ca81bd0bc6) (w 0x12aa4d6c5e50c15 0xde42d749af88a2 0x9ba4d8c60f0c1a 0x8124d9c2830c56)) (q (w 0x1f624dac173046a 0xdf430847d98ed2 0xee421b49b786ee 0x26e61f783f106ee) (w 0x18044ddc6bd0f29 0x20142858872937b 0x27061e185ee937f 0x270e19c833b086d)))) (q (q (q (w 0x1ebc4e2c7d10f01 0x17ec45b8666938f 0x272e1ab83ee9393 0x273617e81b305cd) (w 0x273e0ab815b05bd 0x1e824e8c2170641 0xee41d347a18f6a 0x1e024e9c3ef07e2)) (q (w 0x1e723c0c5fd11c6 0x238e38887d18fa2 0x184430683c30bd9 0xc724ebc1a513ab) (w 0xc0c4ecc6911266 0x5a443a49db8a22 0x4e44ed49dd9072 0x27143e049db8d2a))) (q (q (w 0x1e3a4f0c5b713bf 0x1f1437c49e38fa2 0x1e724f3c79f13cb 0x188434889239246) (w 0x27a634a826105fa 0x199a4f5c285061d 0x162c4e449ed8f5e 0x1ec24e4c6950ba6)) (q (w 0x27be331868d12de 0xa524f8c26112fd 0x9840d981f30df6 0x27d63de86ac93e7) (w 0x27de0aa80010da6 0x19920d6c1ad036a 0x18fc41341b58992 0x27ee3e2879e93f3))))) (q (q (q (q (w 0xa5a4fec7d10f5d 0xa5a4ffc62113ce 0x1ebc37c86650922 0x1e743cf86c30d72) (w 0x22fc33244918d2a 0x188c24a848b052e 0x183a248c6950922 0x6cc0f944958412)) (q (w 0x28060af8576917f 0x1e7e3cf87c50ee9 0xc7a501c3850b6d 0xbcc502c1ef0dca) (w 0x2503c695042e 0xd7a356c6af0d5a 0x1ecc3e346af86de 0x282626485468f67))) (q (q (w 0x1e42505c93f0ee9 0x7c1f74a0d92de 0x284615f8490941f 0xfb2509c63f0c45) (w 0x71a357c3f10d5e 0x1f143734a1583aa 0x272250cc705142f 0xc3c19649c9857e)) (q (w 0x56450ec2491437 0x6cc4184a1f82ae 0x27fe13089fe9443 0xba2511c4150679) (w 0x5a40f94a2584c2 0x1b06360870c944f 0x1a42386c63f0d21 0x28a634a851105fa)))) (q (q (q (w 0x15da0dac2bf0369 0x1c0c3e04a2b82d2 0x28be35e86fc945b 0xfc2518c5d10d1d) (w 0x18fc2484a33873a 0xaec190449184c2 0x27b62c589ec946b 0x28de205821b0c01)) (q (w 0x162c3334a398d2a 0x1af635e87169477 0x28f640e8531102d 0x1e5251fc8f9073a) (w 0x1e5619086bd8d7a 0xa5a520c2bb1029 0x1e1a4aec31d12ba 0x1e5e38487878f2e))) (q (q (w 0x290e0eb81dd0405 0x1de2522c1970405 0x282c5124779945e 0x156c0b481b30aee) (w 0x28be13082e49417 0x1e0a523c1b30b75 0x292e37c8a498f8a 0x1e5e17387970b71)) (q (w 0x117a526c3290c21 0xb4c1964a4f88ee 0x294e20a83ee94a3 0x7ba52ac6c105c5) (w 0x57c2c148ef91de 0x285e50b87828b07 0x1cf252bc5bd03de 0x296638f873d8f7a))))))) (q (q (q (q (q (q (w 0x15c252dc335088e 0x1ef43944a5d8b12 0x252628b89488e53 0x154252fc5530aae) (w 0x16243334a618832 0xdfc0524a638c22 0x299e10485fe94cb 0x20be41782170fe5)) (q (w 0x20ba534c1e90432 0x1a5451d482f8fc2 0x29ae2e986929477 0xcf2536c2bf10a9) (w 0x12bc2558349099a 0x12ac1b8835c94df 0xd242564a71895e 0x641f74a7389a2))) (q (q (w 0x16f41ea857694eb 0x1ae435d87830eee 0x6cc0f986e70dd2 0x174c2ff46b98ab6) (w 0x1dde3da87768d77 0x1e0e0c28199054d 0xcf253bc35307e1 0x11ec19e4a798a32)) (q (w 0xf0448684ab14f7 0x29fe1a483e894fb 0x16ba48dc91b0959 0x2a06305860f0342) (w 0xcf2541c47d0679 0x12ba542c4cd09a2 0x1bec0f64a8786aa 0x106430746fb8532)))) (q (q (q (w 0x2a2e26c833c9513 0x1d3a546c9fd0cc9 0x174424a474f93ca 0x1b0c3ce861e93cb) (w 0x11d419e46c38ab6 0x19e414486548f3b 0x145c53c4a8f8ce2 0x2a4e25f86649523)) (q (w 0x94e12a815704a5 0x956426855b109d 0xa6237bc6f70f1d 0x19c254ac5750ef2) (w 0x16b254bc5890c7a 0x2a663388675034a 0x1a5430087730ae9 0x2a760d086789537))) (q (q (w 0x1a4a54fc1c1040d 0x16ea4f0c69513c2 0x15b42fe4aa18f0e 0x44e20981129547) (w 0x253e4e081e5129d 0x1bba552c41907d1 0x1e0c15646ef92c2 0xccc14283308f07)) (q (w 0x44fa871e92c3 0x11d42a949f5866a 0x109419e4aa78956 0x2aae0d987969553) (w 0x2ab62ab83c10aa5 0x2abe19b833b09ba 0x552558c2d3065d 0x7741974947928e))))) (q (q (q (q (w 0xddc2a94ab38666 0x40c4004ab58aaa 0xdc41ad4ab790ca 0x25e64bc85409573) (w 0x149e293833b0a51 0x1e62294c40b0a89 0xe741f447998ed2 0x19c40d286749577)) (q (w 0x5242108554957b 0x1a5c4618664957f 0x1502560c63f1187 0x26043e94ac3918a) (w 0x2b1e34b84eb158b 0x2b26296869d0a0a 0x984276874f052d 0x134c255474f887e))) (q (q (w 0x2b36181831c9597 0x256c18e4acf8d3e 0x514218495b8d4a 0xcec19c85510aa6) (w 0x2b4e1e385ec95a3 0x2b5625384a5090d 0xaa56bc5d30b6d 0x560d1801506ea)) (q (w 0x15120d1c59b0c21 0x18421bac49d12da 0x2b66104896d8b12 0x2b6e16583210cce) (w 0x2aa2545c4d71515 0x7845694aa9883e 0x57256ec6110c16 0xf0c2e74adf8376)))) (q (q (q (w 0x237e1bb88df067a 0x2b8633f867b08c1 0x29405180130055 0x2b961a984ae95c7) (w 0x81a573c50509dd 0x644c64a45948a 0x1041f64ae987de 0x24ec2a04aeb8092)) (q (w 0x1c3c3974aed89da 0x1cbe00083910d6a 0x17ea3ccc7990ecd 0x1d22577c58d080a) (w 0x2bc614b86bf8d7e 0x1d163a287630a81 0x1d8e0bc859f0b01 0x1502579c3f70a89))) (q (q (w 0x14045614af58992 0x2be60cb818495ef 0x1d2257dc0e9054d 0x1a5a3ecc6970fb2) (w 0x14445614afd8fa6 0x2c062828ac295ff 0x1f0e3e187c50fa5 0x2c0e34687d38d2e)) (q (w 0x1542392c7250669 0x24cc3494b0587e6 0x243e48785709267 0x1f3e3e788c10a7d) (w 0x1a4a3a4c7690e91 0x1f6a460c6970f86 0x2c1e34b82e90d82 0x162c45d88b70bf5)))))) (q (q (q (q (q (w 0x1c0638e87009613 0x2c2e34b82970fb6 0x12aa586c0dd057e 0xfa2587c4a9003e) (w 0x198a588c3ed0036 0x5c1f84b13855e 0x1a3a58aca8706aa 0xb923e1c6970f86)) (q (w 0x7c1f84b1785fa 0x2c6e15783329633 0x2c423ebc7d70d2d 0x1f2c3494b1d8832) (w 0x12a23b3c7670ed2 0x12a258fcb0f06ba 0x2c441af4b218962 0x7c1554b2387d2))) (q (q (w 0xb5c33c4b258042 0x2ca62698a98964f 0x1542595c4d30aa1 0x740c24b2d8962) (w 0x1542597c2a5054e 0x1a5a598c3c70786 0x1ef438f48e591ca 0x15c238fc3350eda)) (q (w 0xb4c1524b338b16 0x2cde05d82a6966b 0x168c59cc1790b01 0x1c8639083349677) (w 0x15fc2c0802106b5 0x2cf61ab858686b7 0x236e2bf88db0b0d 0x2bf259fc5890bf5)))) (q (q (q (w 0xb9c382c7050f8a 0x2d0e2cd86709683 0x2c8a5a2c75f0a85 0xcf40898b47872a) (w 0x2d2e0ce85ac9693 0x1b82391c7230669 0x2c7a4a2c335128a 0x1f3c34b4b4d89a6)) (q (w 0xcd652c83348f9f 0xb923aac7690ea9 0x23142a147058e0a 0x1a5c56284ec94b3) (w 0x155a5a7c103158b 0xf5a5a8c55508f6 0xd4c2544b538686 0x2d5e2cd860a96ab))) (q (q (w 0x19d25acc2b90641 0xc444174b5b85aa 0x22ee35088ba905f 0x2b9a0dac6a30369) (w 0x1a9c47b4ae78a5a 0x242e350890a91ef 0x14a2465c6a11195 0xc8c4c945298d4e)) (q (w 0x2b462908ad09327 0xdd2088c5230221 0x1aac4bc43758a5e 0x2c062968b0092f3) (w 0x2652576c52d15d9 0x1a7c4d04995866e 0x23fe35288fe9343 0x2359c6b30001))))) (q (q (q (q (w 0x1ac400046b58d6a 0x1ac636981548003 0x552369c6d502a9 0x1b640aa46d58dae) (w 0xdb6393836c82ab 0x14e236bc7590a71 0x1f6c34b45398eba 0x1b363e286cc8d2f)) (q (w 0x1b221b6c7b506d9 0x1da436746c98ed2 0x1b4638e86d08d9f 0x1b2a36cc7bd0ed9) (w 0x1ef436e46cb8f7a 0x63df80008dbb 0x1b52369c7bf0da5 0x1eb439046d58f5a))) (q (q (w 0x1c863ad872c8e3b 0x1c8a359c75b0d65 0x1c3c37047238eb6 0x1ad638786b48dc3) (w 0x241237ac19d0de9 0xf24088470f8d3e 0x1c9e001899c8223 0x1d3a396c69d1601)) (q (w 0x12d4391474f8a66 0xa340ae4759897a 0x1d761dd85508eb7 0x2d4a3b4c33f07d1) (w 0x2604399476d8712 0x55c2d786108e67 0x2a043d6c5ed03c2 0x1ef60818b168f6b)))) (q (q (q (w 0x2bf23dfc29f04d9 0xe2456347c59302 0x24161e3860e8fb7 0xd9c4a3499d8652) (w 0x16442c98946958f 0x1405d87828b23 0x2c0645e87108b27 0xa9a58bc8e50bfd)) (q (w 0x57c1554b538946 0x2d7e1c98b2296bb 0xe9a5b0c701052d 0xfbc1f48b63808a) (w 0x18440f085ec96cb 0xc0435b4b678c16 0x40c3e284ee8603 0x1a4c4a084ee96d3))) (q (q (w 0x250617e850b0206 0xcc25b5c64d1685 0x1af418f4b6d860e 0x113c5aa4b6f85e6) (w 0x2dce47285fa96e3 0x1172499c933063d 0x1ad43b84b758176 0x2de60a2855496ef)) (q (w 0x199a5bdc5230842 0x16245bec321116a 0x2dfe307860b0412 0x16245c0c15f0b09) (w 0x2e160d789469707 0x24ca5c3c59b15b9 0x182c30885d10412 0x174c58b49338b36)))))))) (q (q (q (q (q (q (q (w 0x2e260cb82a4962f 0x12ba5c5c45b095d 0x135c5b54b8d86b2 0x2e461758330971f) (w 0x1f4c3484b938412 0x13ac3aa877a972b 0x1dee1c483430ae2 0x2e5e16c82db02b9)) (q (w 0x183a5cccb010639 0x2e6e10486930ba2 0x198a58dc2091635 0xd7c1f74b9d857e) (w 0xe9c5cfc0450006 0x1ef430d84ec9743 0x37424c4ba38d22 0x2e9e00c8008974b))) (q (q (w 0x1dfa5d4c63d0c3d 0x1c8c3c6477f8e46 0x74e0e9878d8bba 0x225bbcb770ab9) (w 0x271c56b4bab808a 0x271e31f855b1176 0x15525d6c44d163d 0x17442e74baf87e6)) (q (w 0x1cbe1d7872e9763 0x251a5d9c30502b9 0x9422ecc5db0bb2 0x176e199832f03ba) (w 0x2ed616582f312b5 0x17ea5dbc6090665 0x10e42554bb98ba6 0xabc31e86749777)))) (q (q (q (w 0x22a25dfc691177b 0x40c5d14bc185e6 0x1af43004ba38a16 0xb5433c4bc38642) (w 0x164e0608592978b 0x12ba5e3c33f095d 0x16243054bc98036 0x2f3646b86609797)) (q (w 0x160219ac3350891 0x14fa224c58902be 0xfec3e74bcf924a 0x2f462ac86248f9f) (w 0x1a325e9c13f0639 0x10e42544bd58ba6 0x11825ebc4eb067e 0x2f6625684a90176))) (q (q (w 0x15fa2eec78b0bb9 0xcc23c5c34f0b3a 0x15a42bf4bdb849a 0x2f7e1a7857e97bb) (w 0xf5c018800b0d69 0x2ac2254be187ba 0x1cfa5f1c497093a 0x1274055844b17c2)) (q (w 0xef41d2444b892e 0x2f860a183308e7f 0x188430f80b1088d 0x111e12683328163) (w 0x3945c64be58286 0xed41d685b6971b 0xc744938540875b 0x2f5631f8bd4876b))))) (q (q (q (q (w 0x2f9e2c383730b01 0x12b25e5cbcb0ae1 0xd4419e4be986b2 0x2fb6388832097d7) (w 0x15525f7c0bd054d 0xdf45b34bf19552 0x894164870e97e7 0x2fde2e8861297eb)) (q (w 0xc6a5fcc343092d 0x191c2ec82c9044a 0x2fee34986910c92 0x2ff65f884cd0aa5) (w 0x2ffe19c836f17b1 0x300619c834f17b1 0x2d9a601c2f30639 0x2eea2cec3370b3a))) (q (q (w 0x10e43114bbb81ae 0x301e1c48b68980b 0x147628f851d0679 0x1a44157863d0ce5) (w 0x1d8438d896f063a 0x24cc1f985430ed6 0x1b5437181b88a3f 0x147e2cd851e8373)) (q (w 0x25da371c3fb14b1 0xb5419649338e52 0xbf43b385429813 0x840c14c0b8a22) (w 0x9ba606c5810afe 0x303e15682ab04fa 0x304615784b10ce9 0xcf2609c2af0ce5)))) (q (q (q (w 0x133c19e4c158b4a 0x16842bf4c1789aa 0x2f7e2d08bde9833 0xd6a60dc0e517d1) (w 0x195260ec57f06e2 0x12045474c1f8506 0x308e2cd8b431843 0x20ae23d83c11055)) (q (w 0x309619c85a5151d 0x572613c5df0c15 0xbcc18f4c29833e 0x30b600e80e69857) (w 0x2a3a02ec05d0141 0x187a617c33906f2 0x19d2618c7d50f42 0xa2c32a4c3385a2))) (q (q (w 0xee41dd8b2a986b 0x2dbe5b78600986f 0x30e62d681590ca9 0x30ee257857d0555) (w 0x2fe261ec2f312f1 0x2aa46134bf9887e 0x1f663ec8bf8984f 0x147a5fcc64f1865)) (q (w 0x35c257451f85e6 0x1c7e38f855e9867 0x30a25dcc3fb1771 0x158c5ef4c298bc2) (w 0x158436c86b097bf 0x1b6600180e68ac3 0x2e8a61fc3850ed1 0x30fc2754ba385fa)))))) (q (q (q (q (q (w 0x31063a0874d092e 0x15fa621c5df0679 0x30d41974c4586a6 0xfa41b88b22988f) (w 0x312e32986749893 0x23761aa88dd0959 0xe42626c4770679 0x612627c9770e52)) (q (w 0x2e92628c5a70b36 0x2eac1f74ba58976 0x2eae1a9894b11ba 0x17fa33bc2af0ced) (w 0x2ec2564c538f32 0x2eae5aa83531756 0x315619c834917b1 0x1ada62bc0e315c9))) (q (q (w 0x198a62cc21f044a 0x10fc6204c5b8522 0x9d613a82649883 0xcb42c482090bf9) (w 0x50c1974c5d8ce6 0x318616a832e98bf 0x1ea639187a90c95 0x199a631c3bb14f5)) (q (w 0xdcc1f44c659706 0x31a61d083ec98cf 0x116c635c0e30955 0x31be1de860a98db) (w 0x31c6207859b1296 0xfa2639c4a107d1 0x103c5114c75872a 0x10542d28b669447)))) (q (q (q (w 0x29fa63cc33d18ef 0xcdc5a34c7b882a 0x18ec05c826c968f 0x184263ec4ab0cea) (w 0x2d8c1f74c7f833e 0xa625b1c3531296 0xd245b24c6598ca 0x1eb2641c3371903)) (q (w 0x79419847ad877a 0x31be6378b66990b 0x2d9a3d6c7ad1501 0x19f433d8b6506e6) (w 0x1e72643c415066e 0xcfc24e4c898776 0x323646b86669917 0x2d9a647c59b1889))) (q (q (w 0xe4c2b88c918b12 0x324e1f783ed067e 0x325625783e709fd 0x325e179826112b9) (w 0x2cf264cc1b70b79 0xd5c2c24b3d8302 0x11cc2304c9b8302 0x12b405d8b54993b)) (q (w 0x2dc5724c9f86a6 0xdf446d40bf817e 0x1d243d24ca18afe 0x30661a58c188f4b) (w 0x1ada651c1970305 0x17e419041cf839e 0x22cc38885450cce 0x23d43ea88bd124a))))) (q (q (q (q (w 0x32963cc86008bf3 0xfba653c40b0a52 0x10fc24c4ca9869a 0x32b621f84969957) (w 0x256a657c58b0c01 0x116c254495b8c7e 0xbcc4ad4cb18692 0x27b2659c2cb12b7)) (q (w 0x24f417349ed917a 0x32de27a83e8996b 0x18546124cb98696 0x32f61b88b649977) (w 0x13b265fc2590549 0x10fc5a74cc18206 0x330e240833c969f 0x182a662c7010531))) (q (q (w 0x15c2663c33d078e 0x161a3bcc2970ef2 0x2a2a664c35315d2 0x19f45474ccb881a) (w 0x333e16d8678999b 0x19d419784811869 0x1d9e3b3854099a3 0x19cc669c47d0ca9)) (q (w 0x102c629852899ab 0x335e145867298a7 0x176266cc2fd0d25 0x16a66dc6490c8e) (w 0x2ec0044cdd877e 0xd542564cdf803a 0x30f62828c3c99c3 0x338e181851112f1)))) (q (q (q (w 0x1cb2672c2cb1085 0x24a46154ce78992 0x11cc47049298a0a 0x33a65438355095a) (w 0x33ae2ca85970bb1 0x99235ec6bd0d75 0x1dc1f64ced815a 0x132416583b499df)) (q (w 0x82c10886b0876b 0x148c290833c99e3 0xc7267ac55119e7 0x55267bc2ed0582) (w 0x22ba67cc20b0422 0x7e46514cfb872a 0x19f45b24ca38032 0x181c1014cfd8676))) (q (q (w 0x33fe11982028c0f 0xfc2680c67d0ad1 0x11cc22e4d0380ee 0x29140c382069a0b) (w 0x32b421f89849a0f 0x29e623d8a78930b 0x32b61028a15040d 0x2a2a684c1c703fd)) (q (w 0x812685c4d7184e 0x170c3074d0d847e 0x2dd62398b749a1f 0x1552688cab509b9) (w 0x9045b64d138836 0x345e1838bb29a2b 0x2df610c858b16f9 0x232633388c90ae9))))))) (q (q (q (q (q (q (w 0x2940d3838115c5 0x346e0ce81869a33 0x1cc68ec0710011 0x34860ba81fe9a3f) (w 0x49409381e300b5 0x349608189cc9a47 0x81a3d9c2af0f65 0x28541024d2782be)) (q (w 0x34a61038810942b 0x10400484fb1629 0x1b6c05f835307e2 0x1fe205fc8f9147a) (w 0xab44094d2b826e 0x34be03d83ec9a5b 0x209c46d89c7103d 0xf8425484b1182e))) (q (q (w 0x11344118a3d070a 0x209441086db067a 0x23e433f867d0ad2 0x2fc584881e9a63) (w 0x305c27f882713f2 0x1b6c34a84b11056 0x2052584c3f311f2 0x27a44ed881305aa)) (q (w 0x2408687f90a22 0x120415784ff016e 0x209c54c86790c7a 0x26a448785890b16) (w 0x12ac5aa833f103e 0x34c458a8b090952 0x19f441088250ba6 0xcf4411844d0cfe)))) (q (q (q (w 0xfcc2088417083a 0x23e451e86db0d2a 0x2dc0044417903a 0x120403889db89fe) (w 0x252c47c8a9907da 0x1b6c2558b0f147a 0x232c29e890e9613 0x162c34a855b13f2)) (q (w 0x19f4412453d904e 0x34ce2e9853d1a63 0x34cc69ac67f1041 0x252c40f881d11f2) (w 0x208c36d8417147a 0x1b6c2548b09067e 0x34ca584c33d082e 0x305c33f88210ed2))) (q (q (w 0x252c40f881d1612 0x208c36d8417147a 0xbf43fc476991f2 0x243cb810b1613) (w 0x2bac4d485d30366 0x19f441080fb1622 0x207c47c867f09fe 0x34ce36d8a3d1296)) (q (w 0x6cc53589df0b71 0x20844d482fd0ba6 0x23e434a867f0cfa 0x2aae17e8aaa9a6f) (w 0xbf44e68a2d14d5 0x147469b87f89a73 0x22bc4088d330a02 0x252c40f88f90ed2))))) (q (q (q (q (w 0x1b6c51e84171046 0x105c51e86db14fe 0x28f403883ec8ed3 0x1cc1f54a7f882e) (w 0x27942dc4d3386aa 0x1dd44b28a4903de 0x16240d985710efa 0x19fc56e88211352)) (q (w 0x252c40f867d09fe 0xfa41f68061067e 0x279647c86db147a 0x1c242e888d11795) (w 0x20844d489cd1556 0x1fe447c867f0cfa 0x20444f280fb0216 0xfa41f6833f00ea))) (q (q (w 0x207c47c84590ed2 0x1b6c20b8a3d1296 0x1da453f80088ed3 0x105c51e86db1a66) (w 0xd5403983ee8ed3 0x6a40d98d2894ff 0x292407185bd1a36 0x324c26787750956)) (q (w 0x19f44d487ad16ce 0xd4c1a4881f067a 0x20841c9838507de 0x29fc0048459147e) (w 0x28f43b4839f082e 0x161a5e5c6db11f2 0x15a43d689f302be 0xe4c19e8cfd104a)))) (q (q (q (w 0x18451f882117e6 0x209c15f80751022 0x204c1c984a9182e 0x2f2c1f384af01c6) (w 0x105c53f800908b2 0x23e43b4839f0db6 0x39400449f3947a 0x33f636d8bcb81c6)) (q (w 0x5a44088a151a0d 0x33f42bb881302be 0x133c3c284ab0eee 0x20944d4853d15ae) (w 0x2419e84590cfa 0xd541a483e7103e 0x207436d833f06a6 0x23e41cf8393070a))) (q (q (w 0x27cc41185d3147a 0x133e3b48a3f1042 0x305c41389c71a61 0x285622c84a90962) (w 0x1b6c50a8a7f0011 0xe7c1c98385082e 0x28fc4108a3d11f2 0x133c4f988230ed2)) (q (w 0x305c6808ca0942b 0x1b6c53f8009193e 0x207a53fc8f9147a 0x27cc2678a7f142a) (w 0x1da451f8393073e 0x105e47c8a3d082e 0x276a267cbf30f59 0x23e451e86db162a)))))) (q (q (q (q (q (w 0x26a44fc89fe8ed3 0x204c15f867d104a 0x12bc06b88f919fa 0x1b6c2548c17104e) (w 0x20ac02084fe93b7 0x27ce1cf83e907e2 0x12a447c8a3d13b6 0x20ac3b449db8db6)) (q (w 0x276c1c983e913e6 0x28f436d84a9095e 0x25bc53549db91f2 0x103c2a388230ec2) (w 0x247c53549ff87e6 0x17441e6491f8816 0x25bc08e8693009e 0x1a543b587610da2))) (q (q (w 0xf340ef8056809f 0x63c36a4a158c1e 0x15dc2b8871d019a 0x1b44450872b0236) (w 0x6bc3e687c1071e 0x27843cb8693036e 0x151c2038a150ba2 0xf3c1d489ff009e)) (q (w 0x4dc288891f1046 0x1a543ef87f905fa 0xab44508a00809f 0x27a451488130f82) (w 0x14440278c1713f2 0x42c41289a90ff2 0x13fc33e80fb017a 0x105c40e88f909c2)))) (q (q (q (w 0xd54004833f1042 0x276c25284b1147a 0x1c6c615404f8db6 0x8f42b888150efa) (w 0x182c30785890412 0x26a417e891f1046 0x1ec1e381370cfa 0x14741f6833d0ff2)) (q (w 0x13c2808a7d08f6 0x23e434a84b1094a 0x208420b87df103a 0x276c1aa8349067e) (w 0x1de2027ca3d0db6 0x19c433a8589055e 0x9844f4863d13f2 0x19f43fc88251352))) (q (q (w 0x1da440985010a3a 0x13c25580d719fa 0x276c1a4833f11f2 0x39a027c6db147a) (w 0xabc18e881505aa 0x28a431e89f90cea 0x1df43ba871b12de 0x19c2066c2fd0d2a)) (q (w 0xfcc504471d9842 0x208c3e58add124a 0x209c4fc858b1452 0x3342b885890e3a) (w 0xd5419f8695094a 0x14743fc81370a02 0x23e436d8a3d0692 0x209420b87df103a))))) (q (q (q (q (w 0x279440847699352 0xfb448f80771046 0x1da42558a7d0962 0x208434a867d05fa) (w 0x4dc280804f000e 0x276c1a4851d0ff2 0x207447c86db147a 0x23e427b84170fbe)) (q (w 0x1da631e8ad489ef 0x1f0408d8a29018a 0x1c2c38189170d9e 0x204469b89cd1046) (w 0x3342bb815f040e 0xd5419f856b094a 0x19f44128a3d0db6 0x1f7c09b88f905fa))) (q (q (w 0x33640e8511082e 0x305c4b789f91451 0x12c42a389ff0ec2 0x4dc28880cd0956) (w 0x26a43fc83f305fa 0x2bac0238041104a 0x13fc33e80fb021a 0x1a54027800709ee)) (q (w 0x207447c8a3d0db6 0x276c41084170fbe 0x2cc3b48a28809f 0x305c3ba84ab12de) (w 0x174c41187ad1926 0x15ac28882fd13c2 0xcf41f383e1070a 0x1882059c3490726)))) (q (q (q (w 0x18f440980cd84c2 0x12ac24389fb19fa 0x1eb46498c170eea 0xcf41cf856b0db6) (w 0x4de47c8a3d0726 0x86c243c2051021 0x15dc35d832902be 0x305c3bb878f0cf2)) (q (w 0x14f43c289c50b12 0x102c2e98ad7121e 0x348c0a781371046 0x26a405987f901a2) (w 0x19f427e84f5104a 0xf841f3833d0012 0x13c1c28393073e 0x276c19f83550692))) (q (q (w 0x23e451e86db0d2a 0x208420b87df103a 0x2a3c61c8a98809f 0x4de4f185fa8167) (w 0x209c4fc858b0c3e 0x98469644f78d2a 0x15cc312815f04b2 0x17ec3c788a10fa2)) (q (w 0x190c4a3453d8d2a 0x16e430f81af0c8a 0x222a3c9c50fa2 0x2044367c07700f2) (w 0x1e3c35d821b0ed3 0x14f42c7858d0a8e 0x2cc25084a311c2 0x28f434a833d0752))))))))) (q (q (q (q (q (q (q (q (w 0x13dc22684590ad6 0x1f7c20588210ba6 0x26a4411881d082e 0x1b6c47c8457104a) (w 0xfa229ec04f0872 0x14f41a484d5185e 0x208c20585d309ee 0x105c3ef881d147a)) (q (w 0x26a441284391042 0x23e427c86db08ae 0x10541f444f7809e 0x23f456c85708a7b) (w 0x1e243c289650eee 0x151c2e885b88a8f 0xe440883cd0366 0xcfc030800900ee))) (q (q (w 0x103c1f483ed1622 0x13e427b8c7b067a 0x11644108a3d09e6 0x13c22b89a9089a) (w 0x187a027c6db11f2 0x19fc02744f78f3e 0x17442ff404f91f2 0x187c4f382988a8f)) (q (w 0x19c433c863d055e 0xcf43c58ca08ef3 0x28fc1c98569182e 0x28f4027881f06a6) (w 0x23e436d844d08ae 0x12a466f84ac8f3f 0x1eec15f8cc4922f 0x35c67e86611026)))) (q (q (q (w 0x305c572882713f2 0x57c48b84b10f3e 0x15a42bf85870b12 0x207c1a98695104a) (w 0xe4c51f86db009e 0x19f451e88f9073e 0x116427f479f91f2 0x245c00c882b0012)) (q (w 0xd4c1f8894b11f2 0x1e7c05f8a3d0db6 0x15a205fc04f103e 0x276e2c3891f8cfe) (w 0x19f451e8353017e 0x1b6c47c804f103e 0x23e433e89da817f 0x13c40f86db06a6))) (q (q (w 0x28e441149db947a 0x22e419e878f1206 0x15fc0f9858906f2 0x19fc41085690366) (w 0x1844a584170fbe 0x204447c881d0cfa 0x1e7c1f880bf00ee 0x13c40f86db06a6)) (q (w 0x105e4ed815f147a 0x105c22689f316a9 0x13c40f8353017e 0x13e47c8a3d0db6) (w 0x26c205fc261052d 0x80a20bc1570466 0x27f430f46db8c12 0x7ac2dc479f9176))))) (q (q (q (q (w 0x23443c385fd0ae6 0x7c247cc6951376 0x6cc47746ef8dde 0x23e43e448ef8d76) (w 0x1a5415c895c93b7 0x3274256495d85e2 0x224f0c355150e 0x246c1f749e38172)) (q (w 0x27962eb868e9237 0x30aa4f3c45914e1 0x13fa35ec2290d7a 0x5f415549e9874a) (w 0x1760ad805c93fb 0xfb41a9804b1a0d 0x6740c149ff87de 0xb9a500c57f0b0e))) (q (q (w 0x11cc2564a099432 0x1fb250ac355150e 0x86410b8883083a 0x285e50b85ba9433) (w 0x2802514c3530b0d 0x9bc1534a3986a6 0x303c0c281590332 0x5ac0b189f6947b)) (q (w 0x29fe2ad861e947f 0x188a56ac2830ce5 0xd240594b1584c2 0x19ec2b385ce9843) (w 0x33161e084369873 0x7b267ec9fb0c45 0x98414a4d0192ca 0x2d6610c8b589a53)))) (q (q (q (w 0xd4c53b891b15c9 0x11cc25088e09237 0x1b9637281ec9a5b 0x12b2699c3530b09) (w 0xb7269bc37d06e6 0x19d455e8285064a 0xa5c5de86229a77 0xb8a5dec9310f42)) (q (w 0x646074d3d8d0e 0x10c0e44d3f947a 0x6400d85868393 0x281e0d98a069a83) (w 0x320619b890d1901 0x32fa6a1c2171855 0x1b040f682e302be 0x15a42c34cbf92ca))) (q (q (w 0x351e0b4887e9a8b 0xfba1a6c34d14a5 0x294e20a8b6706e6 0x25b26a4c59b0b01) (w 0xbdc171496d87e6 0x14840894d4b84b6 0x171c1d34d4d8aae 0x310e4db8c429a9f)) (q (w 0x154c6a8cccb0aa9 0x9844ae4d53809e 0x35561dd83a692bb 0x1a3a6abc37306bd) (w 0xdc41af4d598ba6 0x3fc063811a9ab7 0x3fe2ad8620818f 0x1f7a6aec5a50c15)))))) (q (q (q (q (q (w 0x25626afc81700ce 0xf726b0c04f09a6 0xffc3004d638686 0x1bae37581f29acb) (w 0x21224b1c16912c5 0x351c41d4d678e5a 0x35a657f880a9a8f 0xbcc6b5ca550d2d)) (q (w 0x35be0eb81c69adb 0x1045d34d7183fe 0x11825d3c20303fe 0x158c2c34d7388ea) (w 0x21341a188469aeb 0x67c0cc81fe908f 0x35e6256845c9aef 0x35ee10381bd1959))) (q (q (w 0x35f61fe840b10bd 0x25026bfc5e11361 0x13244074d818712 0x361669b85ae9b07) (w 0x12ba6c3caa90c21 0x1dc42af4d8987ca 0xe241eb4d8b8d6e 0x15541e2812c87af)) (q (w 0x6641024d8d8a46 0x5ec1564d8f833e 0x364e0bd82069b23 0x200a6cac4510679) (w 0x224a6cbc5050a22 0x18fc3fa4d998c7e 0x21ee31f887a8feb 0x366e2a98aad0a55)))) (q (q (q (w 0x20f23a2c7451955 0xce42184d9d8ab6 0x14aa6cfc5571b36 0x26fa6d0c3370672) (w 0x368455a49bf9b2e 0x368e16d83329b2f 0x154a6d2c5d31041 0x39a6d3c5010962)) (q (w 0xcf26d4c4ab161e 0x8126d5c421084e 0x5726d6c017003a 0x2d2a6d7c2390466) (w 0x19cc33a8db186fa 0xce45a586789b67 0x2d2e6d9865508fa 0x64413c83b1158d))) (q (q (w 0x1a3c34685fb03a2 0x10d2563c69b0bfa 0x10ba219c433066e 0x7d415244358676) (w 0x36de1fd85429b6b 0x35dc1028043038d 0x35de0cf819902ae 0x8646dcc58b0bf9)) (q (w 0x914125815c9b77 0x36fe25789589b7b 0x370619c8aa90b39 0x5326e1caa90aa1) (w 0xe2440d4dc5883a 0x37261c484ee9b8f 0x37126e5c4290679 0x37363078dc58832))))) (q (q (q (q (w 0x373e2a984811b35 0x1d0a6e8c4770225 0x13dc2b84dd392de 0x2f64002835c89ef) (w 0x174c5b94dd588c2 0x13c61e4b738d36 0xdf42d84c3d8a76 0x16e26ebc66f034a)) (q (w 0x141440d4dd98366 0x377609a87f89bb7 0x1405d82a71a35 0x9c01289469bbf) (w 0x9e1ce83ec804b 0x378620d807507d9 0xc326f1c679104d 0x206a185c30b02b6))) (q (q (w 0xeec5b2430d9a6a 0x212a6f2cb2306be 0xa926f3c69d0d3e 0x234c3eb4de985aa) (w 0xde42d848d38ab6 0x37b60f289b09bd7 0x221a6f7c4f30951 0x219a6f8c4bf0976)) (q (w 0xb4c1994df38992 0x9ba6fbc2351beb 0x18c614186310182 0x1b6e1bc86db0b59) (w 0x37e619c833b0861 0x37ee6f88df310e1 0xa9a6fec2830549 0x1e3c2fd4dff8c62)))) (q (q (q (w 0x380e07180089c03 0x13fa702c9230d1d 0x2c7a703c5190732 0x2202704c4a906e6) (w 0x7940ae4e0b8976 0x10c0ff4e0d8c1e 0xa9405c826e9c1f 0x5f44d84e118556)) (q (w 0x55c0eb81e503fe 0x27fe03b89fe9c27 0x572707ce0f0409 0x385e1248e158486) (w 0x386620c842b1abd 0x209270dc2d902b9 0x11f46214e1d8cf6 0x310e33c89d50ce6))) (q (q (w 0x10fc65587a50c49 0x6840ce82048f4b 0x355c36d83ee9c3f 0x294e19b8a528db7) (w 0x388619b83a7113d 0x19e2711c5a713a9 0xdd2712c4a906e6 0x50440e43758686)) (q (w 0x13340894e278fbe 0x2a142ab4e298aaa 0x96431e828c9c57 0xb9434880c51c5b) (w 0x1b3449f896f0236 0x134453c40c585fa 0x2dd62518b748d9b 0x205266ec03f19b9))))))) (q (q (q (q (q (q (w 0x12fc6f94e2f9c4e 0x30ae34f8c2a9be7 0x357235dc69b0d75 0x1a643864415882a) (w 0x38c634d8a6a8e1b 0x33fa655c5331955 0x3946c84e33837a 0x1db629a876c9b23)) (q (w 0x36da5ffc37717fd 0x1a846dd4db78d4e 0x2f4e3558bd29b77 0x2652712c4d51c49) (w 0x1a9c5dc49958676 0x1f6629a87d89773 0x34e24ffc00313fd 0x1aa435e4d398d36))) (q (q (w 0x2576099895c8d7b 0x35fa671c13919c5 0x55c7114d7f82ae 0x236635088d89c47) (w 0x2d7a560c6991581 0x1a9c3e74b5f866e 0x276634f89d88f9f 0x24a271ac69b16dd)) (q (w 0x1a8c1da49298a5a 0x314e3538c52876b 0x2dfa3bdc5370ef5 0x1a9456d4b7f8d4a) (w 0x1fc00180808d4b 0x3ac00280ec80ff 0x3ae3538aee8103 0x3152076c52f1749)))) (q (q (q (w 0x14c46db4adb89aa 0x2e963508bd495df 0x2d625eac69f1a85 0x14c43e74b598d52) (w 0x1f6e29a87da8f9f 0x24a2605c69d1815 0x4fc1da49298d56 0x26162998984876b)) (q (w 0x35b26a1c69f1781 0x1aa45be4d6d8d3e 0x23be34d88ee96fb 0x310236dca450db5) (w 0x1aac28f4c418a66 0x17ae0ed85ea8a3f 0x303a5e4c0171791 0x140874db782f6))) (q (q (w 0xc0c4ec410f8006 0x35be6b781fc9c6f 0x38e616c8cd7065d 0xcb271dc55b0ae5) (w 0x15f468d4e3d939e 0x24942a04e3f8042 0xff43ff4e418a22 0x76c0e34e438fba)) (q (w 0x391e0ff8e0f1c8b 0xcb2724c67d1035 0x170c0ff4e4b859e 0x393e6ab83e89c9b) (w 0xb4c728c2cf02b9 0x39565458b5a9ca7 0x2aec72bcda11b85 0x396e19b85ec9cb3))))) (q (q (q (q (w 0x15d2726ce4d0c1d 0x57c1024e5d8686 0x39862e682029cbf 0x384413780050309) (w 0x12b2732c27f1cc7 0x151440e4e6786ba 0x39ae31a8d409cd3 0x39b60be81731361)) (q (w 0x16ba737c0170555 0x2540a64e5b9cb6 0x1d844b78e309ce3 0x39d60be8db29ce7) (w 0xaaa73bce2106bd 0x11c5d34e799cea 0x39ee2e48568974f 0x39f62c08be70b61))) (q (q (w 0x39fe40e81490fbd 0x2eba740c3fb07fe 0x19f443e4e838a02 0x11d421885509d0b) (w 0x2092743c3390676 0x19fc40d4e899c92 0x3a3603a83ee9d17 0x3842747c1d50385)) (q (w 0x166c3394e91832e 0x3a5603b80089d27 0xa9a74bc2670549 0xcba74cc6730506) (w 0xbf43864e9b9a2e 0x3a7e33f887c9d3b 0x3a86446858b1135 0x25d2751c23502b9)))) (q (q (q (w 0x3a9e4268ea5859e 0x1a4a2a3c9bb0a8d 0x21ba754c69119b6 0xe242de4eab8c7e) (w 0x1946328863a9d5b 0x25f2757c63d0c75 0xe040154eb185d6 0x3ace27a8a608703)) (q (w 0x9245284eb587d2 0x3ade2918a8494a3 0x176275cc19d1c21 0x1640f34ebb8812) (w 0x12ac6f240598bce 0x5f473e45e78aa2 0x3afe23b86549d7b 0x21f2760c63f112d))) (q (q (w 0x210a761c80f0a16 0x27e44124ec58c7e 0x3b2624080b29d8f 0x319e2d6837918cd) (w 0x198a765c54f1891 0x841f74ecd8b16 0x3b4622b8b0e9d9f 0x572506ca0d0d75)) (q (w 0x12c45e24ed385a6 0x1e663cc86ba9dab 0x3a276bc4d301d1 0x1040044ed9894a) (w 0x3b7628587f89db7 0xdc453d4edf9036 0x380a53dc4ab095e 0x647374ee19b22)))))) (q (q (q (q (q (w 0x3b8e2f2860e9cdf 0x188276dc0171db5 0x86c3ef4ee593f6 0x1dee21f877a9dcf) (w 0xa9a72dce5b13a9 0x5f41524ee981c6 0x10c02583ec9dd7 0x1a643e9870c9ddb)) (q (w 0x26a42c585729ddf 0x3bce20c86109de3 0x169c77accd51789 0x348611a8d209def) (w 0x112a77cc343102d 0x19ec410444b8686 0x19e277ec8251df7 0x168c3398cd399a6))) (q (q (w 0x12f43304eff85b6 0x3c0634c85d919d6 0x18fc2c589db0d1d 0x19ca4edc5d30d36) (w 0x38143104f0385b6 0x19cc7818e1a9c0b 0xb4416b815c9c37 0x146465c833c9e07)) (q (w 0x18543404cb98a2e 0x3c1e4ab831a9e0b 0x3c2642d81691069 0x2172785c8a503e1) (w 0x156c3bd4f0d87da 0x3c3e126814c8ef7 0x285e0d98a1711f5 0xa52788c59b1819)))) (q (q (q (w 0x156c0b48dd91496 0x11ac3bf4a4b84c2 0xd940c98599075e 0x15dc2de86250c42) (w 0x6cc52581ed0ae6 0x1e1c46889550ab6 0xa5437c89fb0dfa 0x7fa1b2c16904c2)) (q (w 0x11ae0af83af8352 0x2a522ccc79d161d 0x35c255477f82d2 0x292e3518a588f3b) (w 0x2a563f681311009 0x4b4093803b00b5 0x3c5635188c69e27 0xc00c81c70405))) (q (q (w 0x3c6608187f89e2f 0x14fa78dc535102d 0xf6a78ec4c90d46 0x7b2497c1ef125e) (w 0x39945974f1f929a 0x340668086969e43 0x1f5a791c41d0c21 0xabc1954f258d36)) (q (w 0x8643ca8dba9e4f 0x3ca623e86568f2b 0xa6a795c219063d 0x9ec0aa425f84be) (w 0x168c6674f2d831a 0x2c5621f8b149e5f 0x29a653487e110a1 0x23ec41f81691111))))) (q (q (q (q (w 0x1c3c4274f3183e2 0x3cd62e98dd89e67 0x12aa79bc23b0661 0x9041984f398172) (w 0x1a6c1ff8b169e77 0x32d665a84ee9e7b 0x198a79fc15f1cf9 0x143439148d791ae)) (q (w 0x2f4e1658bd29e83 0x71a17fc2ff0601 0x31643d541d983b2 0x3d0e28785908603) (w 0x3d16118823702b9 0x3d1e287850d0e49 0xc0613d83010c95 0x3d02262c4c515e5))) (q (q (w 0x18547084af38a1e 0x3d263b7855e9e83 0x3d2e31f86491b15 0x7b40f7800d02e1) (w 0x1c7e202871e82e3 0x5ba7a4caf31e91 0x387c73e40118022 0xbec35b4f4d8b02)) (q (w 0xaf415a86b69e9f 0xaf66fd88c2856b 0x3d462fe865d0d1d 0x3d4e35886dd02e1) (w 0x138e271846914b5 0x16e252dc0731395 0x14142a14f558f0e 0x3d6603b82029eaf)))) (q (q (q (w 0x8127adc0791959 0xe7c66f4f5d82f6 0x3d866fd8ac29ebf 0x3d8e038839f07d9) (w 0x17727b2c39d1639 0x76c4ea45dd8daa 0x3d547924f679232 0x277c3474f698ba6)) (q (w 0x3dae2c8857293bf 0x3db64ac839d132d 0x13727b7c41b0aad 0x14846d54f7188e6) (w 0x29827b9c5570aa6 0x8a46b24f758a02 0x1a4c2da84ee9eef 0x3de65c78aa88b6b))) (q (q (w 0x2d7a7bdc30702b9 0x57c0ff4f7d881a 0x3e0620c81a29eff 0x3e0e32782d90ce9) (w 0x3d5e34d840b1ead 0x219c205851114b1 0x265a7c2c69b009e 0x9f44be4f878cfa)) (q (w 0x6468d4f8984fe 0x3e3608985509f17 0x1ac27c7c5071981 0x18f460246dd8dba) (w 0x3e462d28d86980b 0x3e4e5f884d70aa5 0x4b215ec04f0579 0x984382412d88fe)))))))) (q (q (q (q (q (q (q (w 0x3e5617c86b088ff 0x331644f8cc507d9 0x350a7cbc50714b1 0xf1c19e4f998432) (w 0x3e7630789b71f37 0x3c8a68ccd190c25 0x174c2fe4f23849a 0x3e8628c8a8a9f3f)) (q (w 0x3e8e0a48f6f1aa6 0xcba7d2c2bf0531 0x6cc6b54fa785b2 0x3ea64e789ea9ad7) (w 0x155a7d5ca8b1259 0x148c0898fad9516 0x148c5454faf8a42 0x7b27d8c5550aae))) (q (q (w 0x5246894fb38356 0x3e7623d8f9c9f6b 0x30527dbcd6b10d5 0x305630786110bca) (w 0x372e60a84231b95 0x1e347dcc1b305c5 0x11bc3d4815304ee 0x25bc34986910766)) (q (w 0x1c4438983670e06 0x1aac18f8929187a 0x9d20a9c50505e6 0x9d617382e3015a) (w 0xa947078dad13c5 0x3da213bc17d13fa 0xa0c5a5446f8ab6 0x156c312478d9b66)))) (q (q (q (w 0x34267078d089f77 0x239a59cc1a51671 0x29242de4fbd8b16 0xa927dfc55b15fa) (w 0x2de27e0c27f050a 0x2a5c3474b798a36 0x291e1c48a46952f 0x154a7e1c1731c21)) (q (w 0x2aa47d84fc59516 0x282447d4fc78a42 0x310c3064a098366 0x345c79d815c9887) (w 0x166c11e8b2e9e77 0x18fc4064fc985aa 0x3f36396881a9f97 0x33e439183b30d25))) (q (q (w 0x234c44a4cf98562 0xf40954fcf8686 0x28ae1a18a2a9fa3 0x3f4e0f281dd1231) (w 0x1fca7eac079040d 0x1f9e6be87e707f6 0x150420584b91131 0x168c0ae4d7d8a86)) (q (w 0x11ec1be84da9faf 0x2e527ecc6750ce6 0x8c41014fdb8a0a 0x339615c8ce48463) (w 0x812536c2b914d9 0x22a211bc23702e6 0x19c5024fdd8432 0xaec3f14fdf842e))))) (q (q (q (q (w 0x171439f4fe18fee 0x3f3c447473f8096 0x32945774fcf9136 0x14143f54ca587f6) (w 0x5a478585748fd7 0x215c08187fe9e17 0x3f960bc8e109fc7 0x209c40982bb1731)) (q (w 0x3f9e2cd86789733 0x1a3434883b303a5 0x26041d584ee83a7 0xece2818afd14b2) (w 0x45600180050229 0x16ea510ca211129 0xda43d44fe9871e 0x3fae67586008f53))) (q (q (w 0x20227eec6a91fb9 0x39727f6c7ff0712 0x297433c4fef82d2 0x20d415d886294bb) (w 0x98421f86249fe3 0x18340f289d49fe7 0x41408386b29feb 0x3fde3278672820f)) (q (w 0x18327fcc43b13e9 0x7540ae4ffb83ca 0x3f3e7e788629ffb 0x3ffe40b8d63103d) (w 0x198a800c1691c75 0x2062801c82713f2 0x3b9c4114fff9ffe 0x203c692887c9dcf)))) (q (q (q (w 0x6cc4485005912a 0x1dac0d98a54a00f 0x5640ad825094ab 0x34ae69587dea013) (w 0x292a805c8ef1045 0x1f047184a4b87fa 0x9041238e50a01b 0x231a807c331065e)) (q (w 0x3c3c19650118816 0x13244314f0f865e 0x40561fd88c6a027 0x404c1fe84c90fed) (w 0x2314809c5410a86 0x4066288880ea02f 0x209a80dc5111015 0x50c6d14ce799ce))) (q (q (w 0x50c199501d848e 0x3d864df8f60a03f 0x24aa810c13d0fbd 0x4d4405492b85a6) (w 0x40967e08e10a047 0x409e4388eab0d21 0x48c094848301a9 0xa9c0c080e8a053)) (q (w 0x1f9a815cb2f054a 0x208a816c2410486 0x1f7c3fc8143088e 0x144440b83fd07f6) (w 0xc1c5f0502f8a8a 0x5743ef902d17c3 0xb3c40b83fd0ff2 0x23142888545205e)))))) (q (q (q (q (q (w 0x50c120832a918b 0x18c3458fe8a05b 0x20840d988fd197e 0xf3c27081e90cfe) (w 0xbec518406392ca 0x19842c485910c16 0x2bf452480628d17 0x101c4bb87290d2e)) (q (w 0x2f9419687df0412 0x143c28687f91a2e 0x1f7a394c511118a 0x345c411840b18be) (w 0x231c28887290ff2 0x20245f0815c8e53 0x19f45608824918b 0xabc16a88271463))) (q (q (w 0xb3c79d47298e52 0x4f43ef8be19d36 0x1ca6394812f1bba 0x17cc3304c5f9586) (w 0x17ce3ea88b31606 0x174c718890b1e9d 0x2f8c19f8abb1042 0x192439289770e7a)) (q (w 0x10142f989f90c8e 0x1d7c29f83f30802 0x205c4dd896f12be 0x3c9457e87d5117a) (w 0x209c5ed88230f9e 0x4f468b87df18c2 0x1ca462f812f1bba 0xd2c574440189c2)))) (q (q (q (w 0x194c1528a2309b6 0x2f9477a8bc50506 0x3c3c16a8e930b36 0x3a4c2cd8ef50516) (w 0x11f425545f385aa 0x38c4f980088e53 0x2e34572835316aa 0xcb4123814c97c7)) (q (w 0x55c0ac830f065e 0x3cee0f1832c98bf 0x2d6a7a7c3072059 0x2d4e314863716a6) (w 0x3fa6339857b0c75 0x40b625486690afd 0x40b4252857d1789 0xa9c6f48fe90c4e))) (q (q (w 0x12942c34fe996a6 0x2d6c3398c3b0546 0x2d4c7f486350c56 0x90c7fd832c96a7) (w 0xa8425385869877 0x40b61248e229fd3 0x317e123901f18bd 0xc1c817c1e51b99)) (q (w 0x252c1de860ea063 0x2ecc197503396c6 0x3d3e7a78143206b 0x149281bcca10959) (w 0x50c68a50398782 0x320431988da9a2b 0x320633d8ae506a6 0x36ca02ac0550141))))) (q (q (q (q (w 0xc14725503b8c56 0x176c128814d207b 0x305c5e2425182b6 0x27ca81fc59b18e2) (w 0x19540048b5b0946 0xb544c682511386 0xe1427f49f3803a 0x410e08684fea083)) (q (w 0x411616a8e991de9 0x21b44348eab11b1 0x225a823c8711bf6 0x2b0443050499582) (w 0x40de1a9903690c3 0x412e46185111f95 0x41367e588bb100d 0x412e2a0904b2031))) (q (q (w 0x2d546008f5f1295 0x311465088db1bd6 0x22627afce7d06a6 0x223c44a8a2108de) (w 0x1cb443e446f9136 0x34fc7678a3ca09f 0x8451e4ecf981e 0x41462568593181e)) (q (w 0x218a7f2c1591fc9 0x412444c486190c2 0x1fcc3fa88baa0a7 0x3f923fac7f7119a) (w 0x56477b505585a6 0x39cc2a04ef785a6 0x39ce449880d0a22 0xd4c5aa847717b1)))) (q (q (q (w 0x41661a984aca0af 0xcb282dc5891919 0x41761528b2f032e 0x9ba82fc35311c1) (w 0x390438550618506 0xbac68b8fb90ff2 0x9641348e171812 0x208416a81e9165e)) (q (w 0x2f943fc4e418cf6 0x418e1fe85110fbe 0x205c16a88c71586 0x39263968e48a0cb) (w 0x231c56182af20c5 0x209c72488251582 0x1fe2831c81720ca 0x302c1048ee7203e))) (q (q (w 0x407e41185d30d76 0x208a832c5891de9 0x418e40b9063202a 0x2f945ed82d31a2d) (w 0x318480e8d16a0cf 0x3da42ca8f48a0d3 0x3d261fd8b730f9e 0x41ae1978c5f1a2d)) (q (w 0x19ec41081b31e91 0x209c83388230ad6 0x38027a4c61520d2 0x23643e788bd0d0a) (w 0x207a700c3fb0b16 0x41a44138e011e92 0xcaa7a4d0671046 0x198468b8ceb14ce))))))) (q (q (q (q (q (q (w 0x14343c787af1fca 0x1f3c45e82af058a 0x3d2441289f91582 0x41a44138e01103e) (w 0x1f7c833882307f6 0x418c0978ddd027a 0x18c458f4a67902e 0x169c2d2859b165e)) (q (w 0x380437188229c03 0x209c16a8bc50cea 0x12c425d88190992 0x3d2640b81e914ce) (w 0x239a831c14320d1 0x14443fc90631dce 0x208c1fd85891e92 0xb545e286751c02))) (q (q (w 0x12ec40c84c9104e 0x205c0f48a670962 0x3d2683187de9c03 0x3804834cddd027a) (w 0x299e53384c9104e 0x11f426d8c870be5 0x166c749903f178a 0x40b472045f385aa)) (q (w 0x101c4994e018cf6 0x418c10487df00c6 0x206c287850d1492 0x1a5c57e8f0f1812) (w 0x399439688c71586 0x17cc7008ef7165e 0xb54533853b03d2 0x1fe42058f4880c7)))) (q (q (q (w 0x1b044dd8d25203e 0x376c2a0876b0eca 0x19ec33e88211036 0x329a499c82305aa) (w 0x3b9c3ef825120ca 0x208c16a853b03d2 0x38c45d1830c84a3 0x1d84360874d12de)) (q (w 0xbf42a0876b0ebe 0x94483187f90a22 0xb5449988251fca 0x1f7a128c0631046) (w 0xc364118ee718a6 0x144417e8a550a81 0x418c59787f904b2 0x7a42e9830d18be))) (q (q (w 0x18c41182d50a76 0x19fc7e6406384a2 0x18e031882104a3 0x2cbc3188c6b1365) (w 0x19d45e285f30b4e 0x10444f9430d85aa 0x13e46f4833d1296 0x2d544d984ad089a)) (q (w 0x16845a9835320ae 0x19d45e28c9f1e5e 0x239a208c30d05aa 0x162477387df0816) (w 0x20641868823178a 0x41a403184b10976 0x17ce0f4853b14ce 0x2cbc2d686311c49))))) (q (q (q (q (w 0xc3420885f318be 0x12ec5e286751032 0xb5483480630962 0x18e533853b03d2) (w 0x924186c59f13a9 0x1324724441182ae 0x9422cfc063104e 0x2ba451445f38992)) (q (w 0x20641f98cc88c63 0x15a434084011e2a 0x7a42cf90550be6 0x299c03188270992) (w 0x19f46ed8ac28803 0x20944fc8bcc8b3f 0x100479185890b3e 0x18c41384c914ce))) (q (q (w 0xb144fc868a8803 0x1f0433e8a31104a 0x206c287850d0f5e 0x1cb456188bd07e6) (w 0x1324200881f1e2a 0x1f7a200c063104e 0x4bc6ee813d20ce 0xbec7a544018802)) (q (w 0x3cd44858e310d1a 0x1d844e289bb12de 0x174c2a0875f0eca 0x17ce22b8be28b3f) (w 0x143478a871f1ed1 0x20840d9859f0a1e 0x208c41386150cf6 0xbec0aa459f8ad6)))) (q (q (q (w 0x1f0457985d90d1e 0xb3416284050a1a 0x2b0478a8ac3117a 0x143641384c913f2) (w 0x36e4579820f02a9 0x1a14202878f059a 0x2b0c45e8c8d0c92 0x207c2c588d91e2a)) (q (w 0x132428688250b3e 0x394a286c823104e 0x4f43ef906b1a2a 0x1004286812f1bba) (w 0x2ae2031c53b00c6 0x3cfa200c01f094a 0x6cc7b48d010ab2 0x167e7f585fe8a1b))) (q (q (w 0x3022345c59b1789 0x384238fd0090516 0x162c51b48e79696 0x27ce01081849267) (w 0x1fc2518ce63165d 0x9a40ae4a379ad6 0x299e6b5888894ab 0x3fa55ccd6b1129)) (q (w 0x2ba644b88911d82 0x35625a9c5d31b31 0x22344448bcd8c7e 0x6842c04be39116) (w 0x102c80d4c5f82f2 0x1ebc56188c70fea 0x3e144004c6b917a 0x31ac25c87e910da)))))) (q (q (q (q (q (w 0x1a5a635c6590a76 0x55c50e4ca7997e 0x33261d08008943b 0x226ccc67f1ec1) (w 0x14447214e01873e 0x360a720cac3118e 0x34ac72090130a22 0x317a6c1c8bd0ebe)) (q (w 0xccc59a8e418c6a 0x21b20bcc5db02f2 0x382c4354e438976 0x392625d88009c17) (w 0x19ca729c93d0f79 0x2362731cef50e3e 0x291c3ff4e658c7e 0xab277bc8031012))) (q (q (w 0x3fec1984f0f8c6e 0xdec0154f2f8486 0x298a051c09d0146 0x231c3d7901907e6) (w 0x228a1bdc8bd1586 0x69c1c048a3860e 0xe060f48a68834f 0xf5a531c5371ac5)) (q (w 0x1aa47bb43d78a6a 0x358e2968f8e94d3 0x3bfa74cc2d11d31 0x1aa44794eff82b2) (w 0x131629884c491e7 0x36e2298c5a71f91 0x14b47ab4db98d42 0x24ce35089329e7f)))) (q (q (q (w 0x3e42743c4731d0d 0x1aa43ca4f498672 0x3d5e7d1804e8f2b 0x35f27bbc69d1fb5) (w 0x14b43a2452f8a5e 0x35f616a8ef48e8b 0x167a4edc55b13b5 0x9c649459f8d32)) (q (w 0x2fee3548bfa804f 0x1312649c0b71db5 0x14d46e444c58d46 0x30be1bb8c2e8a6b) (w 0x32926e4c0c11bbd 0x14cc3d24ca58d4e 0x1e9634d8b168a67 0x3dda58bc2451b95))) (q (q (w 0x14dc225452d8a5a 0x14de34f8cf88897 0x222a21ac3390869 0x1fd2574c89915d2) (w 0x174c3f847f58816 0x33e630085fd0816 0x22644368ec11525 0x377e0ed815c9b97)) (q (w 0x3ae26fac2471be9 0x3b6e6c2815905a6 0x1a3a77ac5d31101 0x25bc289866119d6) (w 0x2bf477782c51166 0x18fc17e8ac10faa 0x191c1668eba9eef 0x199c2fe86010c92))))) (q (q (q (q (w 0x30ec4ea4ebb8cc2 0x16243094f858412 0x298c2b8820907e6 0x3e3e033834311f6) (w 0x175c21d825d0b21 0x376461886210baa 0x1f5c3c3863f0ab6 0x20727c8c7d50f42)) (q (w 0x3ddc3fc4fa380c6 0x3f2641388251046 0x209c7e484bf1031 0x20847c8881e9f93) (w 0x36406d81ac9f23 0x275424e82091a02 0x15fc61d815f067e 0x15a44108f910b02))) (q (q (w 0x162415787d512be 0x22f43d78661032a 0x206a06cc8c3058a 0x36433f81ad9746) (w 0x1a5c36088bd0f82 0x27e43fc8afd1302 0x206425f88251f92 0x3e8c0a3882701b3)) (q (w 0x3be677c881e9f23 0x208433e8d251035 0x1a5c360867b1f93 0x51c7c88fcd8ff2) (w 0x3e3c40b4f919f46 0x1f7c1048ee71b9a 0x2c162808b049b9b 0x376465f85d11b99)))) (q (q (q (w 0x373641089a90366 0x3e3e72a871f11cd 0x2e8c40d867f1b99 0x1d5436087c105fa) (w 0x255439b88d10f0e 0x22f4412881f0ff2 0xb543eb88f50d2e 0x3e8c7c88149028e)) (q (w 0x208c2c48f9e9b9b 0xb540f48e631dce 0x32fc2cd8f849cc7 0xb5441081b31cc6) (w 0xbf45d1881b0cfe 0x26ec3aa86c10f82 0x1a5c45e88250ff2 0x51c6e687d711ea))) (q (q (w 0x20647d18f910292 0x398e685868a9b9b 0x3f327c2cfc90ff1 0x37367d18dcd028e) (w 0x6cc803821b0fe1 0x174c4728db89f23 0x3e7e7f285da91cb 0x13727edcba310e5)) (q (w 0x3a427f5c55716a2 0x373419985db2012 0x369c5604e9183d2 0x26ec2cf4da79dde) (w 0x3b0c5a74ffb9e4a 0x13fa5a7c80f10fa 0x11427f501388e6 0x407e28b8aa8a037)))))))))) (q (q (q (q (q (q (w 0x154a816d0130aa5 0x3bba096c521025a 0x40fe40d88251dba 0x369a831c3f30b3d) (w 0x419e1999065855e 0x155c26182f720c5 0x372c6d38ac10962 0xcbc19882af0412)) (q (w 0x209c45e87af0f1e 0xbac8328e90a0c7 0x37347d1882720c6 0x206478088229d23) (w 0x11940ca815d04e6 0x2ad425884dd0cc2 0x3bbc34785010aa6 0x1f043d7863f1b4e))) (q (q (w 0x419c0ee82eb117a 0x37d47d1900f05d6 0x2eca6d3cdcd1d22 0x369c4134e919a2a) (w 0x90c7284da7904a 0x24ac831c32f0662 0x345c5d187f8a0cb 0x345c06c50679036)) (q (w 0x209c6d38dcd1256 0x3666e68da720ca 0x20145d1867f10e5 0x35f47eb88e690e7) (w 0x6cc4408873060a 0x1f0449f8981197e 0x221445e8afd0d2e 0x77410482eb00c6)))) (q (q (q (w 0x36463082d50666 0x6846be48739b9a 0x3d3c1874da782b2 0x2654041809e9e9f) (w 0x39546d58abf0792 0x19cc0d3902b000e 0x15f416a867509ae 0x3f0459786730302)) (q (w 0x176c7a7827f0516 0x31840ee81e910e6 0x373416a83331b4e 0x14c4339408381b2) (w 0x27e16a827f0516 0x27c6be859b1461 0x31841998da70106 0x37340f480d905aa))) (q (q (w 0x3660cb815c8107 0x2512439cdcd1561 0x1aec2dd81710756 0x3faa0b8c5d30366) (w 0x5c21d5c557197a 0x165c2c585950c8e 0x22f43c78c8d1186 0x1f5c4aa8afd1492)) (q (w 0x3cd2558c4bf128b 0x2ac444785d31546 0x22f43c781b31a02 0x27b2551cafd1492) (w 0x22544448ab1897e 0x174c6dc4aa39546 0x2a8c438886910d6 0x362a551c8bd0f1e))))) (q (q (q (q (w 0x174c79a890b120e 0x16246458584997b 0x1f544af84bf191a 0x167c20187229917) (w 0x191c2cb859502aa 0x12fc5498c8d0c92 0x143444a886b0fe2 0x1ebc3c7828f1546)) (q (w 0x19ec286c823117a 0x82472881cb0482 0x3734198832f055e 0xeaa2cfc08310e6) (w 0xffc47743ab955e 0x35f665e888091df 0x373443990630b3d 0x1ebc25f8eba8b3f))) (q (q (w 0x299c2c588bd0f1e 0x28dc55c82091f6e 0x2cd412c8dcd1bea 0x39042cf82eb032e) (w 0x21ce0418197166a 0x21cc51bcd6b1121 0xbac0cb8b3504b2 0xf4478648738b3e)) (q (w 0xe143238ffb07e6 0x142c08184ef0d22 0x19f40f8887700c2 0xc147e0880902be) (w 0x28840d9815d04e6 0x1f044c08955197e 0x22f457e87d70d2e 0xc8c439820905d6)))) (q (q (q (w 0x20c2cf81dd03d2 0xf448038ca687a3 0x167c191820905d6 0x2ad42808ea88647) (w 0x19ec19143d186c2 0x35f444343238106 0xfcc1e88ae28d23 0x191c6468ffb0b2e)) (q (w 0x21ac54984bf0c92 0x1f043d7878f197a 0xf4657e8a49117a 0x1a42439c67d2009) (w 0x1e3c551856b07a2 0x2bf452488bd0f82 0x18c147850d10e6 0x78c0e582af0c2a))) (q (q (w 0x24fc1698e51060e 0xc8c199808315fa 0x208c6e6859f05d6 0x1fc45588cbc87a3) (w 0x22f43e0878f0fd2 0x33b2286cafd1492 0x35ac0d982e7120e 0x145466c46918ba6)) (q (w 0x1654675872314cf 0x19243238c8d02aa 0x21ac4628a93097e 0x1f043d7850d0d22) (w 0x143657e893f117a 0xb4c0ae830710e5 0x86c10a820f0a1a 0x25841758615051e)))))) (q (q (q (q (w 0x2bf449f82d3055e 0x20c2cf8dcd0666 0x32340c982648a1b 0x72c25f8649015a) (w 0x28dc0ae8a9305ce 0x143444c886d200e 0x2bf43d7893f07a2 0xbac30a828f117a)) (q (w 0xccc16982af12c2 0x20c2cf8dcd0646 0xc8e0818d3884cb 0xf466f988a71919) (w 0x14362ab8a6515c5 0x21ce0aa85150e45 0x996041867b04c9 0x2da466c84410e5d))) (q (q (w 0x142c03380651982 0x19f40af887703e2 0x1fc41828fc11012 0x6cc0d8886b02ba) (w 0x1f044c08955197e 0x22f457e87d70d2e 0x77410482eb0106 0xccc1268dcd0666)) (q (w 0x3734495867b0b3e 0x21aa032c08304ca 0x12fc55b4441897e 0x323422081b31682) (w 0x228c79790050b12 0x2bf449f867d02ba 0x19ec6e6892b05d6 0xb3c157808304ca)))) (q (q (q (w 0x21d2032c59f00ca 0x2042041c8070206 0xb4c03281591f86 0x36e445b88ba84cb) (w 0x14bc20587988b3f 0x21c444c88950fee 0x18fc2cf452f910e 0x220c440887f0ba6)) (q (w 0x156c3cf472f910a 0x1ebc3fa88228f33 0x37ec39788bd118e 0xcb411d8209025e) (w 0x314a3cfc0651022 0x22543fb85d31be2 0x1e7c44388711132 0x4bc19682090476))) (w 0x3cfc0651022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(8,10847144907794660253719),(10,13356179593),(18,3099395306545140080649),(19,886437913989574825051809439842),(39,1835103),(42,62870636653077122505597064),(44,39881586462531092713983585345520926858),(46,4219246331805963177450369021198472),(49,7121267441558950232111),(50,74961296891865898507026479),(63,113261375783055),(64,14362787991),(65,1035947771532460059),(79,75264524470952838343073969),(81,53198934889708114599313542),(88,916177787583101432530488442964),(89,75264561576132710451806408),(95,1396179110161997846),(98,8458230325794783869908322737168410),(99,85837127803408787548905491),(102,1666395641519816759),(108,98967926177959),(117,13577312604388663763017),(118,1540284404713799735),(127,13651113095330943262770),(131,222657211752454),(135,10470252679),(136,8302030241398298624139),(137,123709286916303),(138,14631002247),(150,8301994203254759858316),(155,13688060625574446301264),(169,2434171436620659544999567139659808),(170,222104838832168),(184,4103829895577585195053453084324327401227411496),(188,4929219814728800250271368796700816),(209,1121528813870252208),(211,15637487750),(214,940939013525822807731774144541),(218,1693419988130209847),(220,32038452888361113923944458),(228,128654538793103),(231,1842005786189193256),(233,7707632597100673135379230344486984),(236,128654337220746),(280,788225053955334286),(283,824254950418817166),(296,129199126544416),(297,1080969475564880016),(298,8634112159971199967296),(303,1396146123604934675),(306,614091407393711060307462324318),(310,101717040849042),(314,777460801270943853281802534952),(315,1040432681274704047),(346,1842038771873669164),(350,74961665921292727833493560),(383,224854490456104),(384,297140974715081595626671513649),(389,12886450332),(390,8892384612846214152361),(401,4169446096402129477661),(410,34457559077345613054541842),(422,1085481323139809415),(429,8560329705974331457736),(434,297140370178357800864238198831),(438,127243279833567804797796360),(442,2596403474235204747070761100115990),(445,41210956365848918770812401175008575520),(448,1080969473349263407),(469,614088989948012807706455433376),(470,1630361895557636173),(471,96768768655403),(473,38689205319406831163146266),(474,4464548966684787482684),(488,41210733378203051798326753105548132408),(491,12322906976431257542726),(512,119310837670039),(520,1085496168560468137),(522,1121528814205788361),(523,9150670557827942441133),(537,1080987069898670224),(538,1008923428546789520),(544,1053959968669909081),(547,1085473625417711761),(548,127008760471591),(549,56831271426894235342291427456484769871),(565,96768767647783),(567,614091408353126425563939930206),(575,4722884448507866308634),(579,96768164479022),(584,4464630032027500347447),(586,132506990542897),(610,12987052816778052313120),(615,614091105900292571479078961355),(625,28715419697600355663151122),(635,35063091988392191936053318),(646,68009751991583458383241356),(654,121510733349021),(655,616566985867583821208428748832),(659,123160135155868),(660,106389641527148872540094481),(662,63778184716348),(663,337599989572083012306790042553552457826336),(664,75264524651099022461124785),(665,34760233285634986286137366),(666,12765628834750780792858),(667,517244485545700965753035444333808472956975),(668,15052975561944064507982),(670,1085481323207401670),(675,15680799886141133815856),(688,4206335084795594637352),(705,1044962122311188519),(712,36573880323514957748928556),(713,1035943925054292115),(716,8154433776310325674119),(718,1085496168560591049),(719,36574286196933771584536624),(730,63145347830451359732031829871780257818),(748,4169455099202062680104),(749,72542670448848202592682128),(750,33853944816841031007174696),(753,8670987641972487217325),(755,318542515306959186101561716760574478696582),(757,1080994218401956011),(761,8966158071747718013111),(764,2596448044912654372142095438118944),(771,8892398111550401233038),(792,571996610391690727782109003920),(808,8966135550450710519986),(811,136355885252793),(815,911162559004888571988586995760),(827,1121530463204868153),(837,9187564043225643098295),(840,34714165277849792364601977638008853691406179729448),(843,28992077918),(850,931027632500442595834974445600),(854,213856219643910),(855,8486466158039661658246),(856,213308745809960),(857,222652312666118),(858,224851335921670),(859,224853617901608),(860,284758551601769319139853516814),(861,1657386792460615728),(862,4169446089803314757649),(863,2810167),(864,3547451),(865,15237533085669964701778),(867,3514641),(868,3514649),(869,3186971),(870,1013431426891849943),(871,113811198722191),(872,3547421),(873,216057524879400),(874,218256548134952),(875,14462679751585358856270),(876,100065692762251),(877,576949579437753854169768378502),(878,162181455118376),(880,3350823),(881,38689795628729639025369120),(882,1445681871819456550),(885,4722789847075960176654),(887,316946806048744545341571121166),(890,136355079839911),(891,3023159),(893,16926990832651539952484374),(896,3547447),(897,3383611),(898,576512433376870426),(902,1711434386572542012),(903,175926222979120),(909,3547457),(910,1121529363693281496),(911,616568195125877223662843969680),(912,3318091),(913,222656742391880),(914,224306009833544),(915,64685206127272410331078795),(916,1103500120501665942),(918,53332421574688),(919,4908937406033208183729742932541488),(920,3383631),(921,2842959),(923,3481935),(924,3514703),(926,3187027),(927,130305953980587),(928,3383639),(930,2596433184796295188168745448374294),(932,3514711),(934,3383643),(935,284754017687187865070553219094),(938,3514715),(940,1824024375511933004),(941,73751411801024293963628692),(942,1013428677374484683),(945,1085494518957400233),(947,316945294633278684609959657504),(948,113809252540462),(950,100949254004974105169363023),(953,3023207),(955,3449191),(956,5050894460773731803735194545209366),(957,284758551638698843234070356047),(959,31435871654542306642878486),(960,13392912720395093475376),(961,8486326530506415587462),(963,3481963),(965,1085494518957662409),(966,75264561576132708304052391),(970,299615645646426766220542205984),(971,3984978658961488429082),(972,299616552599090953313529299026),(974,118761685925911),(975,185597739790401325187430359902389239737978846520016990),(976,3449203),(978,508965588073840688),(980,297140974715045566830726447156),(982,74962293200719307437859016),(985,14057252220474607173720),(986,74962293200719307437867208),(990,172629432877085),(991,101716839293074),(993,576524531226361916),(994,23287824478),(999,508960090381549647),(1000,3383667),(1001,25569525854),(1002,28186771550),(1003,28455207006),(1004,38689869442725882091987023),(1005,4722848418613416312911),(1008,864786795631353905),(1011,1080977169931051089),(1013,981863890114289680),(1018,62478746438708274690195855934805966929),(1045,14832836817),(1046,8264925050529462878257),(1047,1080959577744744497),(1051,9150593984536427307062),(1059,8486466149785069477952),(1072,74962329968031890445811768),(1081,28110624683332274942705693),(1085,1089990964712218714),(1102,1094495120471548102),(1103,113813011112078),(1104,3383655),(1105,1085473624679514269),(1106,2941231),(1107,9150621011627119288416),(1108,4722789856972772868128),(1109,1117024664016519257),(1110,783720353071489158),(1111,932357836364963985),(1112,1117019166458298457),(1113,3449209),(1114,3088705),(1116,3383599),(1117,13872496542763753201752),(1118,27717009502),(1119,1360145914492403726),(1120,576520132240310332),(1121,4722911482202540408888),(1123,4722803383716452892704),(1124,316949223900487379383126261798),(1125,36574286196931022469922886),(1126,8855473062466563088465),(1127,131951059804241),(1128,3481959),(1129,38689869460746878073749542),(1130,1697913690944749606),(1131,4722911482203211546680),(1132,4464634545523806421080),(1133,9150666051479267770566),(1134,972895730972352647),(1135,8670987647470515396778),(1136,977397681265098894),(1137,3039553),(1138,38690090848699559980023856),(1139,75264561576132708304085172),(1140,116562259992721),(1141,954876934080757899),(1142,11142297321521979711530),(1143,34156102363155810025086990),(1144,1661854653933240358),(1145,11806425149669892284448),(1146,28723642462),(1147,12987016787982040104977),(1148,8620303888645783627377463232553007),(1149,1360145914559586318),(1150,1360182752158547982),(1151,8356652372349728772538716756770848),(1152,936862535705477259),(1153,1085481323408703627),(1154,1085489020191482032),(1155,208915330334773),(1156,132506722082992),(1157,13577348635934796931113),(1158,118211527385238),(1159,316946806196426614562297086022),(1160,36574175489444981240283174),(1161,316949224232546795355952840752),(1162,36574175489444981777039408),(1163,972895730300936330),(1164,1121528814205984944),(1165,1040449725315334286),(1166,1044962122311065775),(1167,16242204891),(1168,1085491219751624864),(1169,3121523),(1170,3514721),(1171,2892097),(1172,3579078221850571309088),(1173,1085473625350676640),(1174,1085491219751575712),(1175,232756908816962640674497576974),(1176,3449143),(1177,111225640025575111036100625),(1178,14630510679),(1179,986374640459989126),(1180,120407060603014),(1181,2892123),(1182,2842939),(1183,3416379),(1184,4722852923312555245597),(1185,869295895233167516),(1186,21270102383927486931137077454070743087),(1187,3099395317540793450536),(1188,1013431426891784399),(1189,1040449725382910154),(1190,15703859243),(1191,1080994216724144288),(1192,12214755379),(1193,1040432131049119914),(1194,3481903),(1195,1445681871819423758),(1196,14362984543),(1197,4464630028177733255200),(1198,4243179014655616196630),(1199,3449175),(1200,106115020226720),(1201,38689426680315922522431502),(1202,3547439),(1203,792729753295634571),(1204,869298093920985248),(1205,1040432131183337622),(1206,132502963167313),(1207,3416445),(1208,1121530459983323305),(1209,9150593972441799458873),(1210,106114953126063),(1211,213310893555784),(1212,240188780772721979183956623392),(1213,986407080079573139),(1214,1085473625686343855),(1215,2213857014314992615446),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1219,16644571265),(1220,1040449725382910094),(1221,16644833409),(1222,7674777888649368436870),(1223,68009899709672679297040544),(1224,11179690730671198224406),(1225,8523265060698026549423),(1226,1013423729370775712),(1227,14631485535),(1228,1044962120432017583),(1229,1040432130981970062),(1230,72845935029523422786298017),(1231,8929260079443331440723),(1232,423374102322216989),(1233,8892344067255361183910),(1234,13208413754460270542886),(1235,128650578813027),(1236,133056611278947),(1237,8634085096041432768608),(1238,1085495067505434797),(1239,972895731307430035),(1240,9150670557827942449320),(1241,16443138194),(1242,869295345141883022),(1243,132505715417264),(1244,72543814295617704243101838),(1245,3481969),(1246,15680308985534809243696),(1247,123159933321309),(1248,131957301846188),(1249,1080987070167130256),(1250,3383659),(1251,36574249303445074409619530),(1252,299615645609533294567945273399),(1253,1040445877024571527),(1254,1414189110020775962),(1255,136351858475181),(1256,96718788228417968880746513),(1257,8634058125027579117706),(1258,1085496168627437740),(1259,8892384587557446713513),(1260,4280058992004488953888),(1261,299616250293822049564072837167),(1262,8486484158686758821927),(1263,1634877041265180732),(1264,73148055835488931839885447),(1265,98416425255046),(1266,14020102020550418202669),(1267,69521315270132641979064454),(1268,579422437386256546727319519370),(1269,103916265373852),(1270,38690090848697360352739384),(1271,38690090862210908685041720),(1272,4243021383169959215126),(1273,1035937327380496551),(1274,3099395317538511470598),(1275,1918659564040838266886),(1276,16643956851),(1277,3416435),(1278,1040432681274695830),(1279,7933036814229268979851),(1280,8523413684433464967302),(1281,1630414672786972770),(1282,316932297315451575566866841614),(1283,32342270848825151688155150),(1284,3947873474142919671822),(1285,34760565381061610834354202),(1286,1715933587616432176),(1287,936862532081139847),(1288,36574286205933822939684914),(1289,1666398390298755122),(1290,968391031765778567),(1291,3984978645766543630350),(1292,67707557569739948162424879),(1293,7121271973751182164124),(1294,8892199939423237120156),(1295,1085473625417785500),(1296,1117021362126258219),(1297,132505379938511),(1298,1414193508604264474),(1299,11142297321521912561678),(1300,1040455773166624934),(1301,108202661326189092844003375),(1302,3121467),(1303,1414193508939915290),(1304,73148498417721920294600872),(1305,1058466322848465038),(1306,96718788480624496352821280),(1308,69823804979453883109982342),(1309,113643491664804369251631160),(1310,73148498413213370851410054),(1311,31131758528153741401669642),(1312,105561236906039),(1313,103915594293390),(1314,96218677321870),(1315,13355929156955451023407),(1316,3416427),(1317,36573585135081779997442065),(1318,8892375593003716649121),(1319,1103514963975757970),(1320,1085473625686335657),(1321,1085496166949920910),(1322,1094475326778867880),(1323,32342381569822541354450958),(1324,4722803383716721328160),(1325,1040445877024596103),(1326,108208048306936699987705926),(1327,1013430327178813600),(1328,1085491220020134095),(1329,12322888959833724805134),(1331,1711438234393354269),(1332,13577312602188029632529),(1333,14020102018901151023164),(1334,136352327213111),(1335,8302003222551797006486),(1336,8486470663288824971398),(1337,1013428127551529110),(1338,936862535235461255),(1339,1040449725315760270),(1340,1013431426891849928),(1341,995413729243398294),(1342,995413729243439254),(1343,13651113095330943262802),(1344,9150670557827942711496),(1345,134704738697416),(1346,123709622509772),(1347,968389382498336903),(1348,1085497267669557424),(1349,136904298930380),(1350,13688060629973029552184),(1351,1121529363693240532),(1352,123709890977992),(1353,13872528070710125060152),(1354,1008892088102420513),(1355,114857140314786374458613820),(1356,9187577558973267247304),(1357,279805884750263087619675389990),(1358,1121515066820534441),(1359,1058442130840731787),(1360,1914089222441615402),(1362,1085491219147604166),(1363,8302007728900605739158),(1364,132506252378321),(1365,3984978658960615907354),(1366,123709555318944),(1367,1117016417008984224),(1369,106115221528736),(1370,123709823721632),(1373,1058466322915647686),(1374,136905573990569),(1375,1013430876196315281),(1376,544998783139381304),(1377,4722803383716721393696),(1378,4722789871818260496410),(1379,7708226808319567020413126003294265),(1380,53332421525578),(1381,1121520016703504534),(1382,11806492703664302719005),(1383,1441187618644819997),(1384,8855450584058294812829),(1385,130307833176236),(1386,1121523862913589427),(1387,1630365194696540234),(1388,132505110650929),(1389,9187568539678377894089),(1390,1085496168627806416),(1391,810744151671111819),(1392,129206845071506),(1394,1040449725517127830),(1395,1558298803491651610),(1396,916150591401302634678472015922),(1397,114363102093451),(1398,316941969902793790644325449754),(1399,12987016787981905813536),(1400,1544765462205054998),(1401,222657614946376),(1402,106390195037559124554121248),(1403,8154037394664548139040),(1404,1035925232752582790),(1405,7896035226496384778374),(1406,27918336094),(1407,4722803383716452499485),(1408,21542994014),(1409,576524531226361948),(1410,123709554401361),(1411,576512432705716250),(1412,1278013),(1413,4722789852024635015190),(1414,4722911470107442470962),(1415,118761685926023),(1416,114363102478471),(1417,13872784779737511657576),(1418,13651113095329869389879),(1419,1121528812594897041),(1420,932356183674699911),(1421,106113609965617),(1422,1085491219147604103),(1423,8486475169637500305608),(1424,118211594469465),(1425,8486466158589753508040),(1426,109413756493959),(1427,1121523865061089449),(1428,75264635363109005894017224),(1429,1121520017039089872),(1430,123709823778905),(1431,8486331036855090659496),(1432,130307229155533),(1433,13208413754460270772294),(1435,950360688727310483),(1436,1040455771153162409),(1437,1121523315976364201),(1438,1040455772629557383),(1439,13577853047339735679056),(1440,576512433376804890),(1441,1121530463808970968),(1442,124524082223690521716064288),(1443,8671005660219488985293),(1444,71032878418060948539039944),(1445,75264561576132708304060583),(1446,75264118786712700272099528),(1447,614084151698678291368086585431),(1448,123709354016928),(1449,8929278040516533821549),(1450,1040450275608510671),(1451,1121528814205984976),(1452,11806425149669825175584),(1453,1121530462130938039),(1454,101167351906343),(1455,8486488679886492393677),(1456,1950089428668399638),(1457,70730683825120790760251596),(1458,8634058125577939419334),(1459,1085496168627699916),(1461,9187573055923462799573),(1462,869291496716894365),(1463,38689795660247138023374880),(1464,8966158070098450620623),(1465,508965588745044048),(1466,119861331779735),(1467,3911169165215450349574),(1468,1013430326641533073),(1469,123708816728209),(1470,299615645461891771489036132384),(1471,596758433233301074223644999712),(1472,127558852591655),(1473,127006881423399),(1474,32341865070008871216832552),(1475,9187564044875917402320),(1476,828762948696940713),(1477,1094492920239800467),(1478,1040449725516931207),(1479,9187573055923462873301),(1480,106114684551229),(1481,106113609998385),(1482,576524530286821436),(1483,136902151184556),(1484,74960116007462272821067808),(1485,114856845130852397012713521),(1486,13872528070710125199415),(1487,69521130771167260804972683),(1488,4746653365566915466453483746058440),(1489,940939013525417476617075908637),(1490,14020070494803673833564),(1491,792729752087707787),(1492,1666466560019808338),(1493,1040450275608494287),(1494,69521315274641193637101768),(1495,123709823385681),(1496,1058470170803388525),(1497,869298643475431581),(1498,544999332492353568),(1499,8892380097153099825312),(1500,13577312603838975057999),(1501,118761684885527),(1502,1042420776680072601014530097174),(1503,114857140314786373384503353),(1504,576512433712398368),(1505,316946806048744554688024018976),(1506,1121523865061171383),(1507,118211594076231),(1508,118211594018951),(1509,118209782145162),(1510,114852675774871425656905788),(1511,129662016957052695708631120),(1512,1666456664415027250),(1513,1441218407722131516),(1514,1441187618040840209),(1515,856719797112265680849350508615),(1516,8929206035155875692742),(1517,1085473625686147217),(1518,1089999768255258822),(1519,9187573052624927908041),(1520,7121267463553411162257),(1521,7707914884910832174155544377737276),(1522,1085473625417687185),(1523,127008761258150),(1524,1040450275608019079),(1525,968390481809039495),(1526,15200693613226860347424),(1527,828762947153215635),(1528,1085491220020101280),(1529,8892384605151780503753),(1530,1441218408795873321),(1531,1085495067505197165),(1532,1121529912375042229),(1533,940931148387079202435282509884),(1534,1085491220020125856),(1535,1089990971021205705),(1536,8929264583050610270409),(1537,1441222253865271328),(1538,1666466566462398514),(1539,38689574254288856049901597),(1540,1121502422705299632),(1541,3984933620767533563933),(1542,8560329705972183711912),(1543,1089971726278901906),(1544,136905572950073),(1545,136905574121529),(1546,9187564032779745624237),(1547,136903762043084),(1548,1121523315976560841),(1549,1040450275608289415),(1550,8560329705974532849870),(1551,134706416484531),(1552,5050919226832315711663304863244487),(1553,9187568552323835470040),(1554,1121529364297220297),(1555,8892389116998885998797),(1556,8892398125844723564721),(1557,175926222913568),(1558,100066766545042),(1559,136905439715529),(1560,4722888963654916227154),(1561,118211594469399),(1562,134706416484541),(1563,1121520016703463627),(1564,1062978720112394410),(1565,1085495066498629805),(1566,3579078226248617820192),(1567,114363101438023),(1568,1022601344229814078840305811543),(1569,9187564043773251289260),(1570,1044962122311327951),(1571,9039994583788690014368),(1572,8486479672687237652682),(1573,1121515068766748853),(1574,134704336044232),(1575,32039633624114613744893962),(1576,9187564044322335940742),(1578,8929206035155875651785),(1579,8523364151436311453843),(1580,1842034374364004401),(1581,930969599633468175430514532391),(1582,7464543302034975121872213387386988),(1583,1040455771018895529),(1584,1121502422705299616),(1585,121510599155912),(1586,62480003920856322745138433435445420054),(1587,8855486620551492485288),(1588,1058460275534053515),(1589,329433212684826074438852278262330091618336),(1590,1094493471136735379),(1591,1085496168627699915),(1592,9187564043225576104141),(1593,8006855317922267128010),(1594,1058460275534569670),(1595,9187564044874306650313),(1596,9187564044874642219212),(1597,1085485721589465289),(1598,616567893005251421379734683830),(1599,1085495067505270953),(1600,614091710584567811828033904790),(1601,8634058129426297249993),(1602,1067459226371465376),(1603,133606837706953),(1604,121510196502728),(1605,571978473294271164221588176918),(1606,4722911475605470642232),(1607,9187564043226314367183),(1608,1085496167017054313),(1609,10403111055),(1610,544759813907237043329574289551),(1611,38689869271569852583378966),(1612,1630361895557480459),(1613,1044962121035997319),(1614,1089990971155439762),(1615,1040450275608486035),(1616,9150666051479267909830),(1617,100067437764751),(1618,34155991763780352463994912),(1620,936862535436583047),(1621,12618090910408166268950),(1622,1053938531213361290),(1623,111225898316026437949849648),(1624,8966090515553747280019),(1625,544998782736539680),(1626,28413151371721600210911258),(1627,995415928132460742),(1628,8523409193480704622799),(1629,1121528812863561843),(1630,63145794622822810432672123905678630956),(1631,130873009199294453656182826),(1632,12765570287955625000989),(1633,134705007132872),(1634,72543814313632103021019278),(1635,8892375600151817486536),(1636,1058459725509836934),(1637,1121520016837714127),(1638,1121523865262686420),(1639,1121523865061171369),(1640,75264561490556619406639264),(1641,9187582063672540201140),(1642,9187568547375093317812),(1643,1121523863249158325),(1644,1711438234393477149),(1645,4464639049123836264488),(1646,111611974123661),(1647,116009685147786),(1648,972895730904776839),(1649,3579091737047499931677),(1650,136351656190009),(1651,136345952149536),(1652,968387729405624455),(1655,936862535503962251),(1656,1747432393037717551),(1657,123709890822301),(1658,1013428677374443677),(1659,1441222253865246752),(1660,911194596387726154242517114928),(1661,1058459725644292241),(1662,1878064824006098994),(1663,1085463729074946190),(1664,4722789847626051567654),(1665,932356186829086859),(1666,981904030141407378),(1667,8486322025257252274310),(1668,1053939081573400742),(1669,9187564045425740357849),(1670,1085463728604979342),(1671,1085496716772638891),(1672,74961702841851407526166688),(1673,1013430876330262673),(1674,106114483200145),(1675,106115557032093),(1676,72846488431829688939323532),(1677,1049465169229701254),(1678,932325396946477190),(1679,113809252556943),(1680,1040437628540108969),(1681,544755278406032920444406988938),(1682,1414189112973713437),(1683,96218677100583),(1684,1396179110161997862),(1685,85771571437601),(1686,977399330801049742),(1687,62871780481830024744353926),(1688,1794162),(1689,1044962121573064870),(1690,1794154),(1691,128107534688406),(1693,9187577545776375972001),(1694,1414194611739836458),(1695,73148498413213370851410063),(1696,127008760782983),(1697,51681408974880),(1698,1089999768187879590),(1699,8486511180284925698087),(1700,1121528813870399654),(1701,172627016982570),(1702,8302030247448095752349),(1703,1022436975872401546),(1704,9187491979584358441120),(1705,1121517267387154527),(1706,1053963823470960778),(1707,1049465171377447046),(1708,14020102020550821240892),(1709,1035947225669755014),(1710,1121528814205796553),(1711,113259361722383),(1712,136903761969247),(1713,1558298803491717149),(1714,111225898279992691517685777),(1715,8043645160598039691296),(1716,594258371686818441849926778912),(1717,4722848419710847303727),(1718,51681408991274),(1719,70729134109445421756694666),(1720,8633927503594411835530),(1721,1089992620489990290),(1722,1094503917571063974),(1723,128655277023401),(1724,65894427117316265315844242),(1725,788225053686874250),(1727,9150670557278186635437),(1728,38689611206324898136449053),(1729,74961001577306092464775262),(1730,9150634525731381903510),(1731,1085495068646342832),(1732,7933045822529712865423),(1734,8301958174457740894356),(1735,101716571005070),(1736,968374537145409671),(1737,824254950485901447),(1738,968389932053233811),(1739,1013429776415981724),(1740,5030619481231820201382819503259680),(1741,8302016736649549185180),(1742,8486321992267675230262),(1743,4868335443788506413161861625381008),(1744,121510666248348),(1745,1121502421899878560),(1746,15704399981),(1747,9187568525932334817449),(1748,972895731106365586),(1749,123709286916241),(1750,96768768532615),(1751,132503232192687),(1752,1080992019110371495),(1753,9187577558973266985127),(1754,6789226075725338370219),(1755,8929048386624566739079),(1756,13577348635934797389872),(1757,111225640025577860217970735),(1758,132503232192657),(1759,945869184734249055),(1760,1085496168560730313),(1761,1085491220020134100),(1762,1085482423054246044),(1763,119853948723275),(1764,8597218682273772396691),(1765,931005871872727186975300124728),(1767,9039918025895102906524),(1768,1103505617925578959),(1769,3121495),(1770,4908912642396202648349303235002568),(1771,131957033476281),(1772,1630362445917470767),(1773,14630527069),(1774,10469777441),(1775,130304208887976),(1776,1013423729169260689),(1777,127557845844088),(1778,4746653366473757432139193024839814),(1779,15033958529),(1780,1121502422369714342),(1781,1117024664621293736),(1782,74962293182682366792278184),(1783,995415928669397190),(1784,136354474958935),(1786,869295344739156113),(1787,869295345141883040),(1788,1080981022584717456),(1789,136354475982937),(1790,1103483076057931942),(1791,1103497919532032150),(1792,986402131471908998),(1793,968374535333167238),(1794,38689906390266571559239730),(1795,8302021236950171861131),(1796,8597218685024632193230),(1797,1053965472469172313),(1798,8892267496166426804392),(1799,96768768655499),(1800,1089972277175812262),(1801,74962292998031483535220909),(1802,1085473625149415592),(1803,132504104632497),(1804,1085491219280551951),(1805,1121530463204679852),(1806,1925234),(1807,128104850071694),(1808,8634058125027780444298),(1809,1121528814071316649),(1810,1121514518809747640),(1811,123154966519841),(1812,8302025744398761451680),(1813,1013428127618662560),(1814,6936804533561962962995),(1815,123158188392481),(1816,1711429987989159996),(1817,1085496714558021774),(1818,4169432579004432777248),(1819,4280058992004220321821),(1820,1121523863517569184),(1821,13208386729564038815782),(1822,9150454358654328373421),(1823,128106460790951),(1825,1080981565830078553),(1826,130307832766602),(1827,1067481766359851174),(1828,963856088674541596),(1829,869298094457921712),(1830,8892389103801457828006),(1831,70428415458710739180142726),(1833,190771374735389),(1834,9187577550725185020087),(1835,72846082648518057325568156),(1836,40047760296415756308813478763324555420),(1837,614091106010991057464523587752),(1838,13208337187767973437478),(1839,96768768458791),(1840,1058457524674879630),(1841,616566986015765835073273209015),(1842,4464630041924179050584),(1843,69521204589668203077222534),(1844,106393736843944824509431840),(1845,1094501715057696903),(1846,74962293209700666021634215),(1847,101167351849095),(1848,1008921226301898895),(1849,329432214262717986700101959915046850494496),(1850,75264635363083714307678375),(1851,4746653365566915461945481910894726),(1852,75264635363083714307678358),(1853,16242204843),(1854,9150666051479267508390),(1855,106113677393936),(1856,869283246352506959),(1857,123705796304977),(1858,136355750281306),(1859,8855450582408893153424),(1860,933978),(1861,1925210),(1862,936862535235526801),(1863,97318457401482),(1864,869298643206906001),(1865,1121530463808970936),(1866,932341339932188806),(1867,828762948898177171),(1868,1121523862846480534),(1869,869295894427861149),(1870,1711434386572541981),(1871,136355213410394),(1872,9150675058121249792105),(1873,869293696008708268),(1874,869296445190447279),(1875,69520060747404500412448832),(1877,1089988765688963158),(1878,13355924648408021327914),(1879,1094498968359288949),(1880,1085473625417834557),(1881,8892344073855182692555),(1882,72846082653021656684552390),(1883,1013431426757615773),(1884,8929273571555952459945),(1885,7627097173532032967984401944543249),(1886,74962256293718160435437736),(1887,134706416476340),(1888,1090003059340124272),(1889,1117012564825276509),(1890,1116992770998689846),(1891,16644980853),(1892,616568195199875894981376540872),(1893,69521536640073127620591777),(1894,113643749955257346237980728),(1895,599232499923529774631753007250),(1896,1094495120471548039),(1897,869296445190471852),(1898,1121523863517585497),(1899,9187491977930661314694),(1900,977390530680995974),(1901,614091408094853985888435101846),(1902,10469744731),(1903,14631010397),(1904,7932924208295196156042),(1905,1085481873164337325),(1906,1878064824006230066),(1907,131951059410991),(1908,968375087236792467),(1909,1040432681274720431),(1910,114363102224523),(1911,544998783139414076),(1912,108207790133549827401506854),(1913,1085495068646301872),(1914,1053965465691201632),(1915,896339318646771018263444185116),(1916,126457662332999),(1917,1990762),(1918,933994),(1919,1121529363625943209),(1920,7626485627525553365355790273511464),(1921,136901614297260),(1922,15705260147),(1923,316932297315487604913977212942),(1924,8486430115490425069607),(1925,31435871654541756417302542),(1927,1094490720210043030),(1928,75264524642109965081100456),(1929,544755279439118145865691332752),(1930,4464548966684519170080),(1931,8633868956249298886791),(1932,10469728283),(1933,13825204315),(1934,12987052816779059101776),(1935,1360215733547950118),(1936,73148498440240468388593832),(1937,1085495067438227601),(1938,28455084126),(1939,869298093987987513),(1940,136355885293753),(1941,96718788444595699669393440),(1942,1819518574713471015),(1943,1085495066498539680),(1944,91282533493058971835424782),(1945,11806970155047147995184),(1946,1630365194696540207),(1947,869298093920878737),(1948,972895731106341011),(1949,869295894964838541),(1950,4169446097500835807249),(1951,12987016787981838319633),(1952,828762948831068275),(1953,299613227610293090022374932524),(1954,98967926202513),(1955,224306882388040),(1956,1121528813467541680),(1957,4464639043075850993704),(1958,74962256293718159898493070),(1960,7708226811946639649682388093968432),(1961,6125540256393235927987932551790632),(1962,1914089222441812010),(1963,9187464950838157516895),(1964,932341891634380939),(1965,8634008567837344481415),(1966,824255500577259655),(1967,5030636817228700979763500968902807),(1968,5030592244737567193594827960467488),(1969,986402681496150155),(1970,8892389113150192607367),(1971,75264524655624065786445995),(1972,508965588342390826),(1973,7261402250730260869058943500255270),(1974,129206979223647),(1975,1013428677307007121),(1976,1117012018962522312),(1977,1013428674152865937),(1978,1085491219751624797),(1979,38690090857710057165619229),(1980,9187573055923462873297),(1981,869298644012302493),(1982,8486515704233438339277),(1983,96768768688167),(1984,9187564043226247192752),(1985,1121529912375124149),(1986,1414263889361862703),(1987,16309207135),(1988,1085473625216540847),(1989,1049465169229701263),(1990,1013430876934668495),(1991,338961451468475028618753120040268533710992),(1992,8855491076861515391019),(1993,1121528813467697312),(1994,1747430194014388253),(1995,38689205319406831364472861),(1996,508958439301832736),(1997,130306960687304),(1998,1085489020795486384),(1999,4908937405125148579847421545414800),(2000,1121520017106231513),(2001,8265010640363866275887),(2002,1396182408629633046),(2003,1121502422705283232),(2004,1116996623853338780),(2005,9187564039926302974112),(2006,1121520016233693344),(2007,9187491980133442781341),(2008,1121520016233332893),(2009,1360113478899441702),(2010,1013430876330533009),(2012,1414189110893363247),(2013,13651108587333000773682),(2014,38690090848697360352673840),(2015,38689869460746878073782314),(2016,103916131229862),(2017,8929052894624254124201),(2018,1121520017038999712),(2019,9187564039927443488925),(2020,1414263889360969757),(2021,1089956879851757596),(2022,1094460479948701743),(2023,41210976791881934985081509031482941478),(2024,66497856824778177679360139),(2025,1121528813870096557),(2026,932341341542989959),(2028,9187577550176570228920),(2029,63145348291000420001371693100724633629),(2030,4169387534761486311456),(2031,316936528740341710701602275345),(2032,9150404794861318774800),(2033,981897978934050843),(2034,1089998115766198441),(2035,1121528813870317752),(2036,69823804979456082334638231),(2037,9150598488137800417440),(2038,8634004053787322966044),(2039,108202698242195238399959087),(2040,9150512902143969075257),(2041,13651108582384393183287),(2042,1085496168627544240),(2043,1121529913448792245),(2044,284752506234715910802440798214),(2046,98967926169768),(2047,100953792403979018745544718),(2048,108203104088588605979025455),(2049,13873068506513633247288),(2052,1080963428250927248),(2053,8854919084524400140302),(2054,1855545176065015868),(2055,869298094457749649),(2056,38689795628729638756548625),(2057,8117553800061904306330),(2058,38689795628729638756933664),(2059,614080524478497577065740206112),(2060,1116978477548707933),(2061,8117553796209653702795),(2062,1121502421430018193),(2063,1085491220087267537),(2064,9664471073),(2065,1080949679992872993),(2066,1089975026022015142),(2067,940909392186893088302765359164),(2068,56826155070416369027793036),(2070,68010194907120753219731610),(2071,72845418435105021737836700),(2072,72845418453126567274324129),(2073,596757829619378413292138127536),(2074,7121271969352598683805),(2075,74962256293718162583183510),(2076,1008927827197329617),(2077,75264598469620855723155623),(2078,869295345544593565),(2079,8929206002164217659452),(2080,990912328638873675),(2081,8117553796212875042955),(2082,9187568547373482696854),(2083,614091408353108407869579706454),(2084,73148867068837579526438968),(2085,58491062451328135865925056876096454688),(2086,931004058040897553765512183836),(2087,9150566911255912316960),(2088,599232500218713724001891762326),(2089,74962330121164173783793720),(2090,1089998116370178217),(2091,74055635715979087561023695),(2092,1040450275608486038),(2093,8596759265627716911160),(2094,69520355917831526730317998),(2095,8523373161384681005198),(2096,134706416214162),(2099,63145348290998605690579816187960385630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c82487af0fe9 0x37ec157812f117a 0x22f43af904a916f 0xabc09788b70286) (w 0x2b0444248b79bf6 0x37ec15788b7118b 0x40640a187f4916f 0x22f456188c70f5e)) (q (w 0x37ec45b88871132 0x15a475e812f0f3e 0x1e7e032881104ca 0x1ebc28287f510f1) (w 0x4bc45e8ac3118e 0x399443f48b79bf6 0x22dc51bc8851106 0x231a532c67f1bf6))) (q (q (w 0x22643fb840b1be2 0x8ec532888710e2 0x22da532c12f065a 0x50c6cc48b78cfe) (w 0xabc09788c5116e 0x20443cf8a651bf6 0x1cb474f48b780ca 0x4bc6fd88b7110e)) (q (w 0x3a5c07448b78f3e 0xca40ae89fd1cde 0x17244cd81ff045e 0x22dc532c17d1cfa) (w 0x99403288110f3e 0x22de25f886c8f3f 0x2a8e6468ac11d41 0x2092434c4bf10d1)))) (q (q (q (w 0x12fc7554ab18c7e 0x21a42c58663156f 0x2f8a55ccdcb1546 0x1ebc55c4ae385fa) (w 0x82419682af117a 0x207c55888d89573 0xbf48134b359046 0x154428084bf1002)) (q (w 0x1e3c3e0860107e6 0x22dc258858b117a 0x2ae445bcb3510d2 0x1e7e3cf8147104e) (w 0x15a455ccebd1021 0x2cd45328810966b 0x1e7e13280650f3e 0x22144418f771009))) (q (q (w 0x2212532cdfb18d6 0x2cd646c89f91ce6 0x37ec59a8d691105 0x4bc45e87c117c6) (w 0x230259ac2eb1a2e 0x174c68b88872032 0xbac59a8899112a 0x2bfc7bb88849183)) (q (w 0x208c45e87af209a 0x2cd668b812f1bf6 0x21c444d867f169d 0x230459a8d1716d3) (w 0x2cd60be90249183 0x99403288111182 0x2362132c79f064a 0x3ddc44648c19d8e))))) (q (q (q (q (w 0x22f43d7904d1182 0x130c26585d89183 0x1a3c3318227058a 0x162c25f8eab0fd2) (w 0x1ebc3e088c110d2 0x209c45b8823117a 0x9dc408422785d6 0x51c0a482270fd3)) (q (w 0x1e7c192832704ca 0x3f3c438426580ca 0xfcc46388c48f3f 0x209c64685890c22) (w 0x20444be823d055e 0x1941328dfb025e 0x22de72d89b090e3 0x1d9e44390190ecd))) (q (q (w 0x2bfc3e08fcb0d1d 0x4bc2e8881d117a 0x4bc4d885d10ece 0x287c6fd832705d6) (w 0x1d9e1328871064a 0xc141838fc302b9 0x1944088b350ece 0x35023b3c871064a)) (q (w 0x6f403e84170ad2 0x81470789a303b6 0x13d46e1487183fe 0x1bd419c89b7154a) (w 0x23066e286110f6a 0x2232462d05b0c21 0x257c39b886f0896 0x1f543eb8ac110c2)))) (q (q (q (w 0x23141f98aa908ca 0x12fc17e88008897 0x119455b868e88cb 0x1e7c22588bd0f82) (w 0x178434084e11182 0x39b40be85d10bca 0xabc0ae887102be 0x51c528897d1c96)) (q (w 0x194408823d0292 0x1842225c2650ece 0x2a946e2879f9aae 0x383c2e28e6f00fa) (w 0x395a2e2c1ff040a 0x16bc55d8339136e 0x20066e286110dea 0x1a4c347850b1f95))) (q (q (w 0x2bea430c68f10f6 0x170c101807d000e 0x3e242e2817b1002 0x26c40f2830f116e) (w 0x112c1928b35143e 0x51c0a48811047a 0x99603282650ece 0x37ec5328d2b0e5d)) (q (w 0x203c09a852e8897 0x112e22588872032 0x2da451b8d2b18d5 0x37ec11d82090896) (w 0x14be167832e8897 0x8bc11a815d1326 0x1cbe6958a948b8b 0x29aa225c5c50895)))))) (q (q (q (q (q (w 0x2a8c44388952032 0x1d9e45e90530f82 0x37ec51b8ddd1ec1 0x20045a7889a9003) (w 0xbac82387670cfe 0xabc0eb89531bf6 0x25841988333061e 0x3a9481a444b8896)) (q (w 0x1d9e11782350896 0xcc419983071da5 0x2044225876712c2 0x89a225c26500ca) (w 0x1714752832f0476 0x99422580651022 0x8d4752832f1a2e 0x89e13280651022))) (q (q (w 0x409a3b3caa320a5 0x154c28087d3097e 0x209c17587670962 0xccc15783310896) (w 0x7fa225c265044e 0x112c75e817d1cf6 0x2044113833305a6 0x572113c26500ca)) (q (w 0x204411e844b92c2 0x384c40848019256 0x89c40082430662 0x3aea113c06504ca) (w 0x1fb43c787af114e 0x26fc56188bd1106 0x37ec408823b0cfa 0x9961048065044e)))) (q (q (q (w 0x207c437c58b1045 0x22f431e87af0cc2 0x5ec07480cf051a 0x25d413482a5054e) (w 0x2044194812f04ca 0x33e6fd8065044e 0x221c44c90110fed 0x8ec0978dfb019e)) (q (w 0x208a067c0651022 0x1104438c68f0ba6 0x1f04437866108ca 0x18ec45e863d0f5e) (w 0x3a433d80bb0aca 0x9a415282a702f6 0x209c437c81f02ba 0x8d419480cf028e))) (q (q (w 0x1941138811045e 0x5f431a82a4819f 0xca411a80cf1d7a 0xc9c03282271022) (w 0x23340a18806819f 0xf4443dc8c715fe 0x37ec646812f0b16 0x72c7a18ac2918b)) (q (w 0x57444186490c8e 0x323446188c51116 0x1fda462cdfb025e 0x2b0c29490190286) (w 0x1d7c46288871132 0x23160978dfb117a 0x23365b98b051c61 0x110622084b108ca))))) (q (q (q (q (w 0x209c4a9c9ed0b16 0x22f43e0881f1046 0xabc16988c5028e 0x33c33d832d1c96) (w 0x2ec07448c5844e 0x1fe457f881c94a3 0x29ae204872294cb 0x2a5611081550762)) (q (w 0x1f7a532c12f14c9 0x207445e875f0a52 0x37ec0978a650286 0x1cb433e887894cb) (w 0x2aee0978ab79106 0x21ee097887b10fd 0x29966fd8a651575 0x38c45b98a951d75))) (q (q (w 0x1e3c16688210fbe 0x191c45e87c10f5e 0x27b446c827b0b16 0x208c413858b0882) (w 0x29940a38149103e 0x89c33d88bd0f82 0x209a220c8c505d6 0xab406b88191916)) (q (w 0xabc1698ebd0c6a 0x33c220817d04ee 0x33e11380651022 0xbac7188e830bf5) (w 0x1edc198896f1376 0x245433382090f62 0xcca220c58b0ba6 0x201a132c0cf04ca)))) (q (q (q (w 0xabc4f683d115fe 0x2b0a132cdfb04ca 0x37ec13288872032 0x8d41178bb284cb) (w 0x552462c333065e 0x2b0c579815d0396 0xf4432485970b2a 0xb3c16982bd0cce)) (q (w 0x22f43d788c5055e 0x1cb474242bd9bf6 0x204413282bd110e 0x37ec067822700ca) (w 0x9966fd8227156e 0xccc44382af07a1 0x229c2e985fd0412 0xaf645e878f1102))) (q (q (w 0x3a9c1e8cb6d02b9 0xabc16782d313da 0x23666fd8311118a 0x29968078df51d21) (w 0x377446c88f70fee 0x1d7c0328811057a 0x33c33d8dfb117a 0x112a15ec265044e)) (q (w 0x1fcc11d8df51a2a 0xaf4441813d2046 0x33c032881104ca 0x8d4117886e84cb) (w 0x19440880cf0666 0x72c43942bd844e 0x201c66d815d19b2 0x165c2ca86490c8e))))))) (q (q (q (q (q (q (w 0xb4c333866513da 0x1ebc15e82af059e 0x3b0a225c8bd0f82 0x174c3f9ccd90cfa) (w 0x21a2437c895101e 0xaf422582af12a6 0x22f43e0867b10de 0xf42132c265044e)) (q (w 0x231416782d31d4a 0x19440882650897 0x17545334265819e 0x192432381cb0b22) (w 0xb4c549815d0cce 0x202c15e82af059e 0x222c45e87c10f5e 0x12fc113867b1122))) (q (q (w 0x996132886d1132 0x99215ec30712d1 0x33c03288110896 0xcc47078d7084cb) (w 0x994225c5c502fa 0x194408867b019e 0x37b445b40cf844e 0x99611e897d143e)) (q (w 0x26fc1bd8cd91009 0xdee45e87c11bf6 0x18441f984191ffd 0x1f5c39b8c8d0b12) (w 0x119476f869290d3 0x1f041bd882710d2 0x18411e812f117a 0x17440ed8203190a)))) (q (q (q (w 0xb3c169815d1362 0xdee11e8265055e 0x22dc232c19d1a11 0x231c40e486993aa) (w 0x32342c4861107e6 0x221a437cdfb025e 0x37ec157886f209e 0xc1c097814712fa)) (q (w 0x8f4434837b1146 0x19ec03288110cfa 0xab21bdc227019e 0x5f41028dad1cd6) (w 0x2494734486f847a 0x199c41347b98f72 0x1f44d18dfb0f72 0xcc4097809510de))) (q (q (w 0x16241f982af03ae 0x18343078277038e 0x391c0ff8e0f040a 0xdec408823d02fa) (w 0x89c067867b00ca 0x994183886880cb 0x19ec408823d12fa 0x207c4728820819f)) (q (w 0x824113c8271046 0x146c5ff833c86f7 0x2ab42ab85530a42 0x220c5e688808f73) (w 0x5247734873910a 0x1f04113806310e6 0x86c3fb48d9917a 0x236444388990292))))) (q (q (q (q (w 0x18c113832d05d6 0x23662c5881e844f 0x23642fe8b530cc5 0x239645e87af0f1e) (w 0x221c31f88a711ad 0x15da453c8851106 0xfcc19f86bb0ee6 0x38123b9c3ed07e2)) (q (w 0x207a46bc63f0ab6 0x204247bc8231de2 0x28c2113c333044e 0x89a4a9ce11032e) (w 0x22c443d422786f6 0x36e467c8ef486f7 0x22f43c7837b0b16 0x25a6571880690f7))) (q (q (w 0x51c4b48da51b71 0x22f43e0878f10f6 0x96457e89fb15d2 0x23da43dc23b0412) (w 0x299e15288f782be 0x1f543bb822710f6 0xcbc47b8fc090f7 0x25d43ea877710f6)) (q (w 0x13841c7487b844e 0x163c36a86810e56 0x16dc20181af036e 0x3da43c787870bfa) (w 0x174c3d28f3d04e6 0x1fdc2ad88bd1e4a 0x2264447889502ba 0x8ec117887b1136)))) (q (q (q (w 0x6de1138209046a 0xa8c0608bc70ae9 0x9fc708826f02be 0x1ddc2c58a67044f) (w 0x57c7b5438f8faa 0x97461882a508d2 0x17542eb855b04b2 0x22445748eef0d1e)) (q (w 0x2f8c1c788971d82 0x1f543e089fb0eee 0xe3e17588bd15fa 0x15cc2c7858d128d) (w 0xeb40d7902502be 0x1a4c2dc86450c86 0x1f0446887870d1e 0x22f479285d30ab6))) (q (q (w 0x226c44c888f112a 0x19419682eb071e 0x239441141b7836e 0xe3e0db8209055e) (w 0x6dc1c78ea508dd 0x1cae0a387b8871f 0x51c46682fd1f95 0x13241f988a70aae)) (q (w 0x18fc5a988930bf6 0x1d9c25887c10f1e 0x162c45e87af0cc6 0x25a243dc1b7055e) (w 0x22f43e088b10e56 0x145458148938962 0x1cac2c8880b0baa 0x22ac33184c304ba)))))) (q (q (q (q (q (w 0x225c760889115d2 0x5740e5889310f6 0x1d9c3d789fb0962 0xabc03288bd15fa) (w 0x17560db82d3059e 0xeb42388645128d 0x1cae17e8cd90d1e 0x55439e86450161)) (q (w 0x29641d68af312ee 0x14a479f840b0982 0x1fdc0978147110e 0x203c1838d150662) (w 0x174c2c7858d0e56 0x1f043af81cb0ab6 0x27ec7928787117a 0x3dfc2b940b195fa))) (q (q (w 0x1e1c2dc81a90162 0x3c942e9855b11a2 0x223c44a846f02ba 0xe3c2ea889b1132) (w 0x12240db82cf05a6 0xbac34840b180ca 0x242c104820f065a 0x208430a85d31b72)) (q (w 0x1e3c34b86c1051e 0x8aa0dbc8bd0f82 0x55437987230812 0x12c44f681910daa) (w 0xc3c4df81cb119a 0x11c42c58b730762 0xbac34786491c62 0x102c3f5422b8ba6)))) (q (q (q (w 0x8ac0a18147103a 0x38c42c58b730622 0x2dd4466422b85d6 0xc14153863b137e) (w 0x18f433e822b04d2 0xcb41758e310d1e 0x174c6dc82090666 0x1f040db88210b16)) (q (w 0x2c42b288bd0f1e 0x19f443a41b7903e 0x32fa115ccd90a16 0x208a1c7c8110366) (w 0x155c77a41b7836e 0x36e430084b107e6 0x22f43c7858b13da 0x130c0a881708813))) (q (q (w 0x22244a28cbd0996 0x1e3c3e08a490812 0x1a5c45e8afd12ca 0xa3c4ba881100c6) (w 0xb3c15780b10c2a 0x5460db83290412 0x20720b8c40314d5 0x51c58444038992)) (q (w 0x100e2588403119a 0xbac7188f7b137d 0x19f420183310aae 0x2dcc3e084b107e6) (w 0xabc05888bd13da 0x5440db82d3059e 0xdea201c8210b16 0x201c1e8837b828e))))) (q (q (q (q (w 0x174c45e87c10456 0xb3c05884031112 0x208c0a881b705a6 0x6de3f9880e82a3) (w 0x1fdc115cf3f1d09 0x4bc0a38143110e 0xf4645e875f1132 0x23141758209071d)) (q (w 0x1a5c1e8832f0666 0x51c1158886871f 0x57468a87f7025e 0x3402115c2cf05a6) (w 0x20445108f350ada 0xcc4104822f0bfa 0xb4c0ae83070456 0x1f040db838f059e))) (q (q (w 0x22f44dd87870ebe 0x226444a85d31e4a 0x2c60588151111e 0x54661c81f707d9) (w 0x6de4428fdb1009 0x2c433f89bf15ea 0x1d7c34b86c1025e 0x2bf44c088bd0f82)) (q (w 0x8ae804895283ef 0x2cbc0ac8157061d 0x89e115832d044e 0x142c08180c502b9) (w 0xc9c11782351036 0x419c41240c5825e 0x314196902502e6 0x162c113867f0ff2)))) (q (q (q (w 0x1a5c3608f2511a2 0x2bf44c088bd0f82 0x1940fb8149103e 0x2a146cf40c58162) (w 0x246c1839b036e 0x21842e885cf1992 0x2bf436087c11302 0x7d433f8697117a)) (q (w 0x3ba45978d910476 0x7740cb830f04fe 0xcbc19982eb204a 0x6de2b380b100ca) (w 0x3bbc285867f10f1 0x225c40582fd1016 0x2c40db80c503ef 0x198a062c0b10cf6))) (q (q (w 0x22f43d78ab111b2 0x2c40fb80c5055e 0x6de2808eee818b 0x316058867b0189) (w 0xcb20fbc1591f85 0x1fd2115c307045e 0xcb410486010992 0x7dc115815d060a)) (q (w 0x1ebc2c580631022 0x1764563438f917a 0xb3416284cb0986 0x229c4428a370c7e) (w 0x26ec2c587c1071e 0x50c792837b117a 0x132445342c5828e 0x51c16282af1546)))))))) (q (q (q (q (q (q (q (w 0xc147518952858b 0xb141978333060e 0x132455142cd818a 0x229c25887b886f7) (w 0x314162837b1546 0x208c16682af00ca 0x2c641380b10cf6 0x28a481b819d1ebd)) (q (w 0x3cf440b40c5988a 0x6764108ee70fbe 0x201417e87d310e5 0xb140a4819c858b) (w 0xb160318569018a 0x260441281ad0ff1 0x22f457e86c10f82 0xb140d6c67f0d2e))) (q (q (w 0xb1640880b100ca 0x15a2166c21b11dd 0x41541628ebd035a 0x402a0d6c8230162) (w 0x3b9c3ef881707fe 0xc8a162cd5f1042 0x20843fc881b0a16 0xc8c2f982c48647)) (q (w 0x18c33d881d0292 0x19405881ad1022 0x8d473e437b9046 0x5f415282770c6a) (w 0x18d45e582ac871f 0xb4c1948ebd1c1e 0x6b41bd817d071e 0x208a0d6c0b100ca)))) (q (q (q (w 0x6762b480c5033a 0x174c4fc82fd0f85 0x208c41088250ff2 0x36ac5428aa686f7) (w 0xbf481f439b8842 0x100e33f83d18ff2 0xc8c411437b86f6 0x204433d867d0813)) (q (w 0x16141508c808843 0xdea237c3530be6 0x75c4f5437b8842 0x1714199833103fe) (w 0x2c40d6837b02fa 0xdee0a3881c835b 0x10864088063035a 0x2c4408819d00c9))) (q (q (w 0x2ab4600833c833b 0x2b040ef84b1025a 0x2074412815d0662 0xb3c15780631a2e) (w 0x41547cf819d0cfe 0x2c40d684211022 0x14bc0ae412d80ca 0x2f84096419d9a2e)) (q (w 0x10840d680b120aa 0xb161628822825b 0x16c46f5833716c5 0xb1433d85f308de) (w 0x19ec408817905a6 0x4b453280650162 0x9da096c1ad0842 0x205a0bcc2d3046a))))) (q (q (q (q (w 0x140440e87df1496 0x1dc02080390256 0xa947088bcb0502 0x8ec097814713fa) (w 0x7fc2e28329064e 0x6b42b485c91336 0x1940be81791d7a 0x2f2a0d6c12d0162)) (q (w 0xab422583291c1e 0x6b42b18635071e 0x4b40be81791d7a 0x2c641380b100ca) (w 0x5641248eb90c21 0x3ec21c9040825b 0x273461885bd035b 0x1a5c360855b0366))) (q (q (w 0x20421c7cafd1492 0x6dc1c744219f46 0x1fe441083d105fa 0x2094408863f103e) (w 0x51c2018421028e 0xe3e4088063103a 0x209417e81b717f9 0x3e8c05881b78ff2)) (q (w 0xf46032838f1022 0x2c4451892b0339 0xe3e413838f07a2 0x18470c89891abd) (w 0x112e1a98aa487a3 0xcfc01184cb06d9 0x1acc39183f30b12 0x554307860d0b0e)))) (q (q (q (w 0x144c28a85d102be 0x84c056825d0202 0x1a3c0f98209041a 0x23ec6b589cd1dde) (w 0x20843ef82fd0366 0x22f43e087d50ff2 0x18fc34b86c112ca 0x2b62268d868047)) (q (w 0x20940a483d10045 0x18c2011c4030ad2 0x3a72106c3530832 0x8c21042138a16) (w 0x2044058838f00ca 0x209c408806306f6 0x8c0db84208047 0x6720dbc0b100ca))) (q (q (w 0x41540db819d9146 0x8e058838f0046 0x145c28c8dc10679 0x8c41341b78cfe) (w 0x5641698a1c8047 0x8c7e6881084bb 0x2044031837b0047 0x24ac0ce802286db)) (q (w 0x205a011c0b106da 0x32d41c283890896 0x6cc17e8f190a16 0x6763fc88211036) (w 0x53476d80950c21 0x391c0ed82a10406 0x9744d8886904ca 0x1bc004436d847a)))))) (q (q (q (q (q (w 0xb3c0bd8ee9029a 0x5740ff82031f12 0x26c41b685e10b86 0x194011823d04ba) (w 0x2b4538436d8162 0x5ec15088c11db6 0x21a41328e470bca 0x8f412e89b10d02)) (q (w 0xbac81f8826815b 0x19fc6bf815d1c96 0x8f412e836d015a 0xdb603280b10046) (w 0xcf4217844d1b11 0xa8476d8611121a 0x76c2f28e470406 0x1a0443484170456))) (q (q (w 0xb4c0fb438f847a 0x178481e815c87a3 0xdb40a38143071e 0x8f403283d11362) (w 0x20021b6c0b10046 0xf444d8836d190a 0x2c4011823d03d2 0x113c394863a86db)) (q (w 0x3614308890d067a 0x179472382a1053a 0x159443482d3082e 0x1941b6867b019e) (w 0x2c4011823d03d2 0x28a46a0807c819f 0x116c62b436d9cf6 0x21bc004807d071f)))) (q (q (q (w 0x183c198809506da 0xb3c0ae8ddf03ae 0x814707817904ee 0x8f4067817d03fe) (w 0x8e03280b10046 0x2082032c1491039 0x33e6af80b191fa 0x1f7a1b6cb89165d)) (q (w 0xb8a201c7f90262 0x14d220bc2eb0352 0x40c2838aef1276 0x10be78c881a8843) (w 0x3ba2225c1731c1d 0x13243b3446f84d6 0x144e071897a8987 0x2df228ac3fb14c5))) (q (q (w 0x4fc40a452f8596 0x214473288528b63 0x2f4a2e2c2cb109a 0x130a2eac85105e6) (w 0x2702261c4c90b8a 0x80c61c83ed03c2 0x17160e083a100ee 0x27b2261c0230985)) (q (w 0x141443a88490596 0x2b0c38885d50cfa 0x130c01185b1117a 0x30460744c38992) (w 0x1b9418f45d5855a 0x18c630a8a3c8be7 0xf3231ac07118d1 0x3a5c0ae4691872a))))) (q (q (q (q (w 0x205409c87f88dab 0x1b9601185b08273 0x1e72261c4c3104d 0x3ca431d46f38962) (w 0x1cf658089d08e53 0x118419c84731ccd 0x17e207805e8ecf 0x213a3cec43f1f75)) (q (w 0x1ee6426885311a6 0x1f5445986a51029 0x3c541f988bd0e22 0x1f0e26484c30046) (w 0x49a3b3c76714e1 0x181c2e74127829e 0x7041d0807707da 0x112e11c844a8c0f))) (q (q (w 0xfa419b83bd1501 0x30459b47d396ca 0x1fce2c98a3c8fd7 0xfa23fac8471089) (w 0x14443fe48019446 0x12402086ae908f 0x1ca63948ee890c3 0x205a1f1c3e30745)) (q (w 0x1f0a437c8210a6a 0x107431a46e58dca 0x1f0e2218ff88c6b 0x32b2439c41d1ec5) (w 0x19f433f8c0f002e 0x306a43dc0050006 0x21ea449c04f09a6 0xc2c02c487b82f6)))) (q (q (q (w 0x25bc54b88f880b3 0x174c18f87130e2e 0x26a410c86950606 0x207c3fc88211046) (w 0x230652f804e914f 0x2a2a466c67d181d 0x3d5c7c748d98726 0x1e02472c04f05aa)) (q (w 0x1e0634a8f350ba6 0x15443ef83f30d79 0x229c28d81451046 0x208440888e5102a) (w 0x256454588c1025e 0x3acc58e48a7809e 0x21ec7be8a8b114e 0x19fc33e804f12b2))) (q (q (w 0x19f433f8569167a 0x370c05948a792b2 0x11341a8833d0a32 0x224c2558ed1095a) (w 0x13c45380e509a6 0x206a449c99706a3 0x12b41aa88a79e36 0xd4444980e509a6)) (q (w 0x98c1744351809e 0xbe417a893f147e 0x23ec504838b0dce 0x1ae40d9855b14ae) (w 0x10641a687ac85f3 0x1e021a6c04f163a 0xd3441182190b16 0x209c4ac881f0ab6))))))) (q (q (q (q (q (q (w 0x2cf4410882506a2 0x205433e867f0ad2 0x276a35cc81112b2 0x19fc41087f905fa) (w 0x3b9c3c04893904a 0x156c449851b1f6a 0x208c40f88250b16 0x19fc4108351104e)) (q (w 0xd441a68959009e 0x256435c867f1022 0x19f42b48b3d0cfa 0x23321a6c9590cfe) (w 0x141a68019002e 0x123c27b434d90f6 0x34fc1f5448b8916 0x2a14027448f8726))) (q (q (w 0x13dc206848e89ef 0x12b4027867d000a 0x123e1a680e506aa 0x123c35cc17b1eb5) (w 0x11345f5448f8006 0x13c5428b0f095a 0x14be29788228f03 0x4bc2aa839b0589)) (q (w 0xe6e02784b10a5e 0xe6c40a8abf0589 0x4144587439b809e 0xd4441380e50736) (w 0x14646db8811103e 0x14027848f0f02 0xe6e33e834d01ca 0x20844088ee71225)))) (q (q (q (w 0x3fa247c6951046 0x14be412882113f2 0x36da449cbc31029 0x13e458e48cd800a) (w 0x13c1a680e5150e 0x1b9c4fd852e91cb 0x357c15381f104b2 0x8240278abf0652)) (q (w 0x191c0d5859091df 0x22cc0f686650cce 0xc8438887151172 0x9cc47788150596) (w 0x2a0410485e502ba 0x57c0bb8d851212 0x209c0028695181e 0x107c1d48337103e))) (q (q (w 0x19f45f8812f0962 0x146419d8dc306a2 0xd3402780e50f02 0x21ec1cd88e51022) (w 0xd6422b8d4486a3 0xd341a88181171a 0xd464cb834d8cfe 0xd440728f0f150d)) (q (w 0xe6c00c8d2c8737 0x3941aa84ad150e 0x14543846106a2 0x3941a688a7142a) (w 0x144f0434d86a2 0xe6e1aa87d286a3 0x18e42c28dd70551 0x44c1f445919452))))) (q (q (q (q (w 0x13c26684a50c73 0x1c5602283ee8c8f 0x13c22784a70c71 0x162c1658bc28c73) (w 0x13c0a383228f03 0x1c5431c487b9022 0x33d40a54639894e 0x113c089863891cb)) (q (w 0x24045424639809e 0x21ec0a548ef894a 0x23de453807700e2 0xa8c10383231021) (w 0x44429584810c76 0x155c1a48cf511ee 0x3bb447784a90aa2 0x2431c867b009e))) (q (q (w 0xc8e453834d01c6 0x23be4ba896702b9 0x23ba328c2690ca1 0x1e0247bc87b136a) (w 0x193459447818d2a 0x80c0b98ade91f3 0x1e0410487e11c1e 0x23de09788f7102a)) (q (w 0x1e041048e0f0fc1 0xa8c14f8943102a 0x148424084030c76 0x23e441388f70aa6) (w 0x2a1425483e50ca2 0x106c209840d0226 0x159431c832307e6 0x229c00488230cf6)))) (q (q (q (w 0xd3402780e3103e 0x250a14fc67d132e 0x1554291848f055e 0xc8e411804f10f6) (w 0x1034089844f14dd 0x134c26686568c73 0x116c636846f0c76 0x33ba328c04f04d6)) (q (w 0x18dc19e8783072e 0xb2c2474637889e 0x1e0c1348323102a 0x209c1f6807700e2) (w 0x29bc25884d3072e 0x194400486370956 0x207c31c867b0aca 0x13c14f8a73069a))) (q (q (w 0x19f4453867d132e 0x20944e38822853f 0x174c3ca4323903e 0x1ebc24986c2891f) (w 0x27e424588bb1196 0x209c2c588251352 0xd34004448b9042 0x29cc6ca8a6e8927)) (q (w 0xcfc21c8b208c6f 0x22cc5998a7f0cc2 0x1f043e388a10fa2 0x1b0e2c5855b0d2a) (w 0x10e453f4795974a 0x242e5d680b291ef 0x134c413863f0f31 0x1e523ccc04f0962)))))) (q (q (q (q (q (w 0x248c53f47958c7e 0x89a486c6950d1a 0x198c40a82af0292 0x22844dd88b31b76) (w 0x1a343e087c90f8e 0x162c14f804f0d2a 0x244e2688c548f93 0x206247bc8f70951)) (q (w 0xa7c40f88230916 0x57c464448b8cfe 0x2f415382ad055e 0x128427f80410012) (w 0xfb432383e9067e 0x13c34a8a850726 0x232a491c4b1069a 0x162c4914945987e))) (q (q (w 0x209c02784cd0226 0x248e02784d114f2 0xabc0af88d50cc9 0x2405e82a7055a) (w 0xcfc2508c950082 0xe4c1f683e90c8e 0xd340278695150a 0x156c53c81130962)) (q (w 0x22644488ec1112e 0x1344266867f1246 0x1ecc15348d5809e 0x2408580bd12d2) (w 0x191c2508c950082 0x2a141c983ed07d2 0x19fc1a6804f0d2a 0xa7c446863f0962)))) (q (q (q (w 0x23544478a790226 0xa7c02784cd09a2 0x80c40847b38916 0x1b044e68810911b) (w 0x156c3cd8207101a 0x244448785fb02be 0x20362c586950ba6 0x2236104821b1119)) (q (w 0x208c33f880d1041 0x3ec249810d008e 0xcfc1f083e509fe 0x144c14f844d0952) (w 0x13c2a883f30916 0x13c2a881130f66 0xd2419e44938f66 0x146428b84f30952))) (q (q (w 0x204246ac04f101b 0x223455587731a4e 0xf9407d8047101e 0x215425484ff028e) (w 0x156c1cf86bd089a 0x243fb81130ba6 0x4bc44c88951136 0x154c24983f30836)) (q (w 0xd3402788d50aa2 0x1ecc289867f053e 0x223450644938916 0xf94086804712d2) (w 0x1fbc22684a909fe 0x15441f9841b0226 0x19fc444804f0d2a 0x24406839f1116))))) (q (q (q (q (w 0x1ecc2898493111e 0x122c14f834d009e 0x24e417e87fe8927 0x10e41ea838509fe) (w 0x12c43cc88cb138e 0x23da1eac63f0ab6 0x243c3c7833f0fa2 0xf542a883f30bf6)) (q (w 0x174c36185010d1e 0x162c2ad863f0f2a 0x208c4108825104e 0x1a542458493103e) (w 0x19fc14f834d009e 0x205435e87de87ab 0x2a6432988e705aa 0xfcc20d84130226))) (q (q (w 0x354c545812f0aa2 0x13c4118f7d1042 0x122e1ea867f053e 0xb5427f89370295) (w 0x194c25488e707c2 0x104c0898b29089a 0x2cac28988c10836 0xd34027848b09a6)) (q (w 0x2a3a245c3d5053e 0x13c0898a8b1c9e 0x134c61084a88927 0x145c27984f50926) (w 0xd34027848b0a32 0x3822245c3d5053e 0x2a3c2a8849389e6 0x35844858339185e)))) (q (q (q (w 0x13c1ea848b12b2 0x380c25743d5853e 0x229c4cb834d1202 0x29fc63a88208917) (w 0x229c4cb84390942 0xb4c4ad8814895f 0xd3403d85e302ba 0x2042361c007055e)) (q (w 0x5246f0881516fa 0x9f460783ed0d86 0xaac1568395055e 0x26942ad815f1042) (w 0x122c19f84a51196 0x1ebc45087d1095e 0x1554097863f0cc2 0x12c42668a850226))) (q (q (w 0x265c2b3804f0d2a 0x207c2c58825114e 0x28c44598b128917 0x17ec0ad81570f26) (w 0x22b461c85d10bde 0x1a041d085c507e2 0x207c2c5834d0d2a 0x1544206841b07e6)) (q (w 0x13c45388230916 0xa7c1ea88250c7e 0x174c09b8a7e895f 0x129c51e41378d2a) (w 0x4dc41085c5095e 0x265c21c84510012 0x44c1f9881f0b16 0x229c411848b0aa2))))))))) (q (q (q (q (q (q (q (q (w 0x209431f834d009e 0x89a09bc29f07aa 0x228445981471626 0x1e043c78793102a) (w 0x17144088ee70c02 0x207c2c586950d02 0x229c2a8841b07e6 0x18fc0278553025e)) (q (w 0xd340718009104a 0x208c24581370956 0x4de1ea8997053e 0x292113c4030d85) (w 0x9f41138de11d1e 0x57c15582ad002a 0x22840218009134a 0x191c3d7833f1872))) (q (q (w 0x148c1e383c907da 0x2a146318661132a 0x1a5425885490a96 0x18fc2c5834d009e) (w 0x17540fd8c38814b 0xcf407185931662 0x322423a8ae107da 0x17443e44227809e)) (q (w 0xe842e28c391022 0x12ac07180091dda 0x18fc2ab8cf5044e 0x14043ca8821014a) (w 0x13c489834d026e 0x207c4538823104a 0xa7c2b383d5132e 0x25bc584870c8793)))) (q (q (q (w 0x204477386010f22 0x12ac07180090b8a 0x106c08984750a42 0x208405283c907e6) (w 0x162c09b85010f2a 0x208c40f85670d2a 0x265c4538913104a 0xd341ea804f053e)) (q (w 0x4de2a38c38814b 0x57447981bf0e2e 0xb5c40888150fc2 0x239c2e282af05aa) (w 0x194c41186950d02 0x354c097841b07e6 0x120459584a907c2 0x11dc25580e30012))) (q (q (w 0x229c4898b290166 0x29441384d3053e 0xd341ea8997009e 0x6fe6178430814b) (w 0x2a2c7658f6d099d 0x265c027841916be 0x29e47b68bf2853f 0x2d7c49085551892)) (q (w 0xf264cb804f0832 0xf246ab829f1d69 0x265c5af867f16ce 0x2940278419069a) (w 0x2a041e387b48793 0x22b21eac7d30692 0x21a2245c60f0126 0x12be3c182ad03f2))))) (q (q (q (q (w 0x32540208009017a 0x191c54084a10bca 0x1eb428c8aa507da 0xd3426984d10f6a) (w 0xf24052804f0832 0x31ec19e44cf8cfe 0x298428c851709ea 0xf24052804f099e)) (q (w 0x9a412e815c899f 0x4b6169812c8a8f 0x151e3c185470d01 0x2445b86510259) (w 0x51c2a38077047a 0x15542ef85650bca 0xef432383ed078e 0x134c20c84d11502))) (q (q (w 0x133c052804f150a 0x52a2a3c3c9069a 0x35457580710256 0x9ac13480090612) (w 0x164e0278555069a 0x209431f8a8d01fd 0xb2c34a82590b26 0x191c2a384af102a)) (q (w 0xef41e5882107da 0x2a042ef85e5078e 0x13342688a85104e 0x13c20c84b109a6) (w 0xd3440f83c9014a 0x5741228054895f 0xb440a5800900e2 0x19d472a80e3002a)))) (q (q (q (w 0x14ac23a84810956 0x33d42d3892116ca 0xd345308add0b4a 0x307a00ac04f0832) (w 0x52c5ad85310c56 0x2cc41f6860f0126 0x33d400a833b186e 0x10641ea8add0b4a)) (q (w 0x298449084cf0792 0x5602780a5095e 0x27dc36984450dad 0x188c0d5816b02c6) (w 0x25943e881ef03e2 0x18fc34687cd0f82 0xcb441382590412 0xb3c7e08e55054a))) (q (q (w 0x14ac0ae848104e6 0x177c2f08061030a 0xfb4408812d0ba2 0xe84303814b0b9e) (w 0x2401686351dda 0x33d411384ab01c6 0x19ec2b38913104a 0x24845308501002a)) (q (w 0x1224267881f095e 0xd3429d86950792 0x2940278419079e 0x279a016c959002b) (w 0x7e4026405581c6 0x28f4607886903ea 0x4b61cc8e070946 0x205c10482f90ff1)))))) (q (q (q (q (q (w 0x52412e8d5f116e 0x208440f804f014a 0x54453867d104a 0x5ae659882482c7) (w 0x205405681631021 0x4b407d810d02d6 0x2a142588827014a 0x4bc1a680550012)) (q (w 0x54453867d009e 0x177c2f283cb005a 0x15542688a851502 0x13c0528b2b0aa2) (w 0x382456e4055805a 0x1464542867f09e6 0x13c05288a700aa 0x2eb202ac02d002a))) (q (q (w 0x544538aa9150a 0x15420f8425005a 0x16ea00ac04f014a 0x6cc4fc82fd13be) (w 0xb634a88250ff2 0x204202ac16b1029 0x41540a38ebd005a 0x2dc27f838500aa)) (q (w 0x13c26e80e908e6 0x4bc2588997069a 0xd2c41185d3104e 0x29600a89591942) (w 0x2b61cf8aeb09fd 0xe14016814700a9 0x209c09784b1009e 0x13c0a48054805b)))) (q (q (q (w 0xb41f6412d825e 0x4b44ac881100f6 0x3af2016c4b1104e 0x2b401689fd1672) (w 0x174c1a580a51ee2 0x19f42b488211942 0x54411834d0cfe 0x15542a8899712b2)) (q (w 0xbcc78340a5809e 0x5f440a88110432 0xab415782d502be 0x117c05d80c10fd6) (w 0x265c33e80610d2a 0x8644ab4163802a 0xb54408881511e6 0xa9c0af817d055e))) (q (q (w 0x2405b80bd055a 0xd340b180ad09fe 0x18426b8555025e 0x1544545839307da) (w 0x256400a8997009e 0x13c65c8823014a 0x29600a8959132e 0x15412183290da9)) (q (w 0x1744637860f0afa 0x263403d802d07da 0x12c40968821025e 0x242b48763104e) (w 0x19fc2ce8f71015a 0x294530867d0aaa 0x25644cb8015009e 0x8f402a402d869a))))) (q (q (q (q (w 0x5f44d181c703fe 0x16747b880ad005a 0x265c00a867f0cfa 0x4bc4ac8a610962) (w 0x209c02780a50aaa 0x1c22f80ac805b 0x1562b4891d00f6 0x18441f680930cfa)) (q (w 0x135c5458d0b077a 0x15540168b570b36 0x25644cb834d14c2 0xb602780a5002a) (w 0x37041a58f6d0a79 0xb428c8517067a 0x13c4ac8997014a 0x327c004402d802a))) (q (q (w 0x245e58b8a814b 0x24c106412d8ad2 0x2ff4514817d2066 0xe4c63a812d11b6) (w 0x134c2688a8518c6 0xd4c1f78045014a 0x541a6804f1296 0xb1455c412d805a)) (q (w 0x52433e856920aa 0x58e0968015009e 0xb2c33e895b1049 0x12c44138163102a) (w 0x13c2a88555025e 0xd3c6f741638cfe 0x145c542820d867a 0x5402781630a32)))) (q (q (q (w 0x227438e4163805a 0x145c19e834f0b42 0x58c2698b2b0a32 0x229c0168015009e) (w 0xf2c0264163825a 0x7cc10481a90c1e 0x19843dd896503e2 0x381c250857f0b12)) (q (w 0x12c459588270d2a 0xb42a88a850732 0x229c0b18015009e 0x2c243474227825a) (w 0x8240f886e712de 0xf342be85d10c22 0x89c27d803b1b7e 0x5f4408807f1abe))) (q (q (w 0x1c1cc8c0f02be 0x15a4412863f0d2a 0x5ac40a81490cfe 0x2a1409784b1104e) (w 0x2ff44538b2b0aa2 0x58c00a812d005a 0x2fbc27f403b809e 0x11643088c6f0652)) (q (w 0xca4771815c844f 0x15f415682ab04ce 0x2422c8dbf044e 0x209c0b588150076) (w 0x2a142588bfd025e 0xb4595834d0aa2 0x13c33f85690ec6 0x58c00a812d114e))))))) (q (q (q (q (q (q (w 0x6cc4b281f28077 0x198440887bb1abe 0x16240af817d02d7 0xec252857f0b0e) (w 0x2ed440a81470292 0x1a5433f88210ad2 0x18fc2588bfd025e 0x229c0b180150aa2)) (q (w 0xb40278b2b104e 0x229c33e812d104a 0x58c45381b7025a 0xb600a804f025a) (w 0x22c4e681190e19 0x24fc4b786c705fa 0x1b9c37687f90fbe 0x38640d9820903e6))) (q (q (w 0x15f44088c3b13aa 0xfcc0af817d0542 0x19fc410812f0952 0x154c0a5868b104e) (w 0xcf422684ab0a2e 0x2a1421588a7084a 0x106400a8959083e 0x410201dc02d009e)) (q (w 0x1cc44e683d901f6 0x22e3dd87af0d82 0x400c15790250659 0x386440b87f90116) (w 0x16243048e0f1022 0x52c345803b0b02 0x2421583f30d2a 0xcfc28b85530a26)))) (q (q (q (w 0x109419e844d0952 0x25641a6841f150a 0x19fc2b48821104a 0x13c20c88a7002a) (w 0x3864503403b805a 0x114025899b1022 0x434410881509fe 0x5401d867f028e)) (q (w 0x4bc2898009089a 0x145c4ac8a850aa6 0xd3420f8425067a 0x106421587df114e) (w 0x229c33e802d009e 0xee016804f0832 0xca46f489b30ce9 0x247470783d11bd6))) (q (q (w 0x1af4408881502fa 0xfcc00a87df058a 0x15a4410803b1046 0x144c004812f0cfe) (w 0x2564027802d0a9e 0x17ca045c34d114e 0x5f440882190366 0x208c00a869502be)) (q (w 0x229c33f88210076 0x204410c8e348233 0x4642c08e0f0b12 0x52404d881505e6) (w 0xec41183f3002a 0x153c2898009025e 0x229c4ac804f005a 0x19fc2b4808b069a))))) (q (q (q (q (w 0x375c4fe408b914e 0x12941628811123a 0x134c2668ca11b56 0x19fc2b4808b0aa6) (w 0xec0168015009e 0x229c33e88a712b2 0x146428b820c8117 0x2564453808b0a92)) (q (w 0x22e0168015009e 0x2d5408cc44d0225 0x19fc2b480c509a6 0x5401d802d009e) (w 0x3fa433a412d8116 0x18020b1cb55018a 0x25944dd81f11706 0x5434a87a70f46))) (q (q (w 0x224a106c02d07e6 0x19d472a8589055e 0x187c31f88270ce2 0x1844088ee7041a) (w 0x15a42e38a771a06 0x10e409781630ab2 0x415c0528553095a 0x208c4128a8516aa)) (q (w 0xd3434a8353025a 0x106c00a803b07e6 0x13c016808b081a 0x58e47886ba825b) (w 0x57c106cee70366 0x3a44cd8c0f1022 0x541a68007008e 0x13c045841b07e6)))) (q (q (q (w 0x89e01d8823005a 0x57c0be820d1021 0x2405b80bd055a 0xf941f084ff044e) (w 0xd346658ca108e6 0x265c20d801507e6 0xb4089803b1046 0x2052106c08b009e)) (q (w 0x10411342459856 0x265c045839f09fe 0x13fc05e8de8844f 0x16ec0af83851cfa) (w 0x174c00a803b02c6 0xfcc35d878f138a 0x41541138009005a 0x1aec3cd871b048a))) (q (q (w 0x541a68ee70366 0x13c045841b07e6 0xec4118997005a 0x11c27f40bd825e) (w 0xf941f0899b195a 0x2f4408817d0b0e 0x265c00a808b005a 0x175205ec5691042)) (q (w 0x58c0af822781d2 0xfcc1a68ee70366 0x114c01d88230836 0x22c027802d0226) (w 0x5f4113403b932e 0x2f4229803b1022 0x20842b4820d0aa6 0x4b44cb867f0226)))))) (q (q (q (q (q (w 0x22c016834d009e 0x25246b9403b802a 0x152400a8c9f16aa 0x265a05ec02d009e) (w 0xb402780bd1292 0x2dc201dc03b0116 0x103400a8113150a 0xec027802d0116)) (q (w 0x3f9200ac03b1f0e 0x27343fd402d9672 0x1eec07d86c1144a 0x162425086611c0e) (w 0x20446068a010366 0x18fc25880150d2a 0x13c4ac8a850006 0x98417e87fa8077))) (q (q (w 0x1f444b78a130d1e 0x36fc3d787b10872 0x17442c48e3f0cc2 0x8f430786111c1e) (w 0xc00380e70076 0x18fc25880150d2a 0x3ec51287fa8077 0xef434784ff05fa)) (q (w 0x23ec104860f0ba2 0x1ec44b286c112de 0x6cc2c486610f76 0x1a544088c0d1abe) (w 0x20540a48147002a 0x1544258812f176a 0x256459588270c7e 0x183a045c04f0aaa)))) (q (q (q (w 0x22c11e82031c8a 0x2403e8a8508b2 0x20540a3803b0292 0x12c42aa812f176a) (w 0x256459588270c7e 0xee410804f0aa2 0x16240af817f02d5 0x1a541ac857f0b0e)) (q (w 0x104401d408b92b2 0x2ed440a81490116 0x12c431f8555025e 0x13c59588270aa2) (w 0x204a01dc82112b2 0xbf4438408b802a 0x3fc40f87f90076 0x1ebc3d887d112de))) (q (q (w 0xafc40a8665028e 0x12c4097863f176a 0x2cac2a88555104e 0x20844ac804f0d2a) (w 0x27a201dc08b04c2 0x39c05ec007016e 0x4b62268b0f0956 0x256400a854f1b86)) (q (w 0x13c5fe804f083e 0xee427f416392b2 0x12ac6d480b7017a 0x17ea05ec959002a) (w 0x1c044dd82950892 0xafc50987a70f46 0x6ec0f3416b8d2a 0x2fa45cb83290012))))) (q (q (q (q (w 0x34ec33a83c51662 0x188c31e81bf01ae 0x1e3c3c987d1177a 0x209c66685890bf6) (w 0x2f421c845902d6 0x5241628df91022 0x9844ac80150d2a 0x208c2e983f30116)) (q (w 0xec2a7882102c6 0x13c412867f0ad2 0x36ac22680bc83cf 0x79c40a86bd0fbe) (w 0x2564027812f0a9e 0x58c41183f31042 0x209433f85690076 0x2ac2ca84e283cf))) (q (q (w 0x26ec05f8ba50bf6 0x1ec43db870112de 0xafc0b586650f76 0x2a1441383a90c7e) (w 0x79c2a984b109a6 0x2564244804f0d2a 0x174c1f9808b04c2 0x15a401d81631046)) (q (w 0x2ae33f8821104a 0x8842c6872b0ff1 0x1f0435d85fb0326 0x1e8c3e889bb0f0e) (w 0x1f7c05e84390c4a 0x98434a81470292 0x156c2e983f30116 0x2f6027854f1042)))) (q (q (q (w 0x209c31e84271651 0x1af446b8e050fbe 0x4bc05e881505e6 0x9844ac804f0d2a) (w 0x208c2e983f30116 0x2f6410881f0ab6 0x12c426989c9104d 0x2ac40f80bd0aa6)) (q (w 0xec1f981631046 0x13c33f88210ad2 0xee045882512b2 0x2052055c5890b05) (w 0x238c30f40bd8292 0x5ae15f808a82c7 0x21a20f3c3931509 0x2aac414820d847a))) (q (q (w 0x42c5da87fb102a 0x20fc004883d0ab6 0x18fc07d867f002a 0x524132807a844f) (w 0x9961578a6d028e 0x19943d787d10a5d 0x89c130881f04ca 0x19fc02786950c7e)) (q (w 0x13fc4128827025e 0x13c58e8555015a 0x1794250803b07da 0xfa454087b50ba2) (w 0x19fc01d81e71296 0x13c26884d30962 0xcb45da8814844f 0x17a40f289cf03c2)))))))) (q (q (q (w 0x77c79d4265802a 0x23c02b814b139e 0x13fc54283cd023e 0x155400a81e707da) (w 0x23e056804f09a6 0x4bc258863f04ca 0x19fc01d82270aaa 0x20c208fc04f09a6)) (q (w 0x78450581871c8e 0x17a419f80fb02ae 0x23c58883e909fe 0x210c447889503ce) (w 0x89c0628015023e 0x134c33f85690076 0x31ca047c825009e 0x23e01d808f09f2))) (w 0x5440982bf0921 0x24246518580823f 0x2a2c00a829f0b36 0x1e7809e))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,216055242899462),(8,10847144907794660253719),(10,1499231),(17,1116998822741934174),(18,3099395306545140080649),(19,886437913989574825051809439842),(22,1089998118584770729),(29,1089992070801244255),(39,1835103),(42,181107275920495060127087587652744062708840032183115910),(44,39881586462532301639803199974695633034),(46,4219246331805963177450369021198472),(47,72845492303143909704466573),(49,7121267441558950232111),(50,106113677795424),(63,113261375783055),(64,14362787991),(65,1035947771532460059),(69,778294),(71,73148129640485127108296799),(79,75264524470952838343073969),(81,53198934889708114599313542),(82,8523368657784717525126),(85,1040455772024938535),(86,8117553796213278105739),(88,1360215742003675150),(89,75264561576132710451806408),(94,123705863839808),(95,1396179110161997846),(98,74962330121229603585056975),(99,85837127803408787548905491),(102,1666395641519816759),(103,91282533384968189174480943),(108,98967926177959),(117,13577312604388663763017),(118,1540284404713799735),(127,13651113095330943262770),(131,222657211752454),(135,10470252679),(136,8302030241398298624139),(137,123709286916303),(138,14631002247),(140,8302021239699354034383),(143,66528171778135),(147,554663635604325655115828723856),(150,4746628607068435032256433956159670),(155,8620605982891111937036053570519088),(156,105563586043937),(168,584378731421040985658298343599),(169,2434171436620659544999567139659808),(170,222104838832168),(177,1445719259778662482),(181,8120950841),(184,1824019977129828369),(188,1040437629077020841),(206,4888640140242206229620871224082479),(209,1121528813870252208),(211,15637487750),(214,990912320115400731),(218,1693419988130209847),(219,1085494518890602715),(220,32038452888361113923944458),(223,75264561576121164908560528),(228,128654538793103),(231,1842005786189193256),(233,7707632597100673135379230344486984),(236,128654337220746),(243,5050916746720517147894035780853855),(251,1089972277175771305),(262,74962293200719306430996652),(265,1711434386572533789),(277,869295894897729693),(280,788225053955334286),(283,824254950418817166),(290,175934745739296),(296,129199126544416),(297,1080969475564880016),(298,8634112159971199967296),(302,1085473625350676636),(303,1396146123604934675),(310,101717040849042),(314,777460801270943853281802534952),(315,1040432681274704047),(346,1842038771873669164),(350,869290946961080477),(358,4169446089252350861326),(383,224854490456104),(384,297140974715081595626671513649),(389,12886450332),(390,8892384612846214152361),(401,73148867559734887584563274),(410,34457559077345613054541842),(424,8929206034605582499975),(429,8560329705974331457736),(434,297140370178357800864238198831),(438,8486331036855090684078),(442,2596403474235204747070761100115990),(445,106113677893728),(448,1080969473349263407),(455,8966158069548157690003),(461,5030634339535196750064063037956231),(469,614088989948012807706455433376),(470,1630361895557636173),(471,96768768655403),(473,38689205319406831163146266),(474,4464548966684787482684),(488,1089977224978096297),(490,5030634339535196763576511657279695),(491,12322906976431257542726),(497,8043721780623295242378),(512,119310837670039),(513,10470162465),(516,1080992568060379183),(520,1085496168560468137),(522,1121528814205788361),(523,172636010537010),(528,34156102444244244965359645),(535,14631010331),(537,1080987069898670224),(538,1008923428546789520),(544,37388452282683766359981782917582618680),(547,1085473625417711761),(549,1085468127255666827),(562,8634125661978016186537),(565,96768767647783),(567,1094492919300546707),(575,4722884448507866308634),(579,96768164479022),(581,596758433233539810640071352454),(583,299615645609533278073123102752),(585,70428415490241984489775310),(586,132506990542897),(609,74962256289190917616443486),(610,12987052816778052313120),(635,119311441690719),(646,68009751991583458383241356),(650,100949475365906288218857486),(654,121510733349021),(655,616566985867583821208428748832),(659,123160135155868),(660,106389641527148872540094481),(662,63778184716348),(664,75264524651099022461124785),(665,34760233285634986286137366),(666,12765628834750780792858),(667,517244485545700965753035444333808472956975),(668,15052975561944064507982),(670,1085481323207401670),(688,4206335084795594637352),(712,330794342172799683370721218246018749218966),(716,8154433776310325674119),(719,36574286196933771584536624),(728,12885696545),(730,63145347830451359732031829871780257818),(738,8855495627750747005067),(746,1089987120582672534),(748,4169455099202062680104),(749,72542670448848202592682128),(750,33853944816841031007174696),(753,8670987641972487217325),(755,318542515306959186101561716760574478696582),(757,1080994218401956011),(764,2596448044912654372142095438118944),(792,69519986919880963575038067),(795,8302003220902327795859),(796,8966131047950527881366),(811,136355885252793),(815,911162559004888571988586995760),(827,1121530463204868153),(837,9187564043225643098295),(840,71335294317884045920936076),(843,28992077918),(850,931027632500442595834974445600),(854,213856219643910),(855,8486466158039661658246),(856,213308745809960),(857,222652312666118),(858,224851335921670),(859,224853617901608),(860,8634008572235994972295),(861,1657386792460615728),(862,4169446089803314757649),(863,2810167),(864,3547451),(867,3514641),(868,3514649),(869,3186971),(870,1013431426891849943),(871,113811198722191),(872,3547421),(873,216057524879400),(876,100065692762251),(877,576949579437753854169768378502),(878,162181455118376),(880,3350823),(881,38689795628729639025369120),(882,74961887142610023899471966),(885,4722789847075960176654),(887,316946806048744545341571121166),(889,118211593576471),(890,136355079839911),(891,3023159),(893,16926990832651539952484374),(896,3547447),(897,3383611),(898,576512433376870426),(902,1711434386572542012),(903,175926222979120),(906,936862535571259531),(909,3547457),(910,1121529363693281496),(911,616568195125877223662843969680),(912,3318091),(913,222656742391880),(914,224306009833544),(915,64685206127272410331078795),(916,5030639288877022623496438497558675),(918,53332421574688),(919,123155772473377),(920,3383631),(921,2842959),(923,3481935),(924,3514703),(926,38689094508318756245340177),(927,130305953980587),(928,3383639),(930,2596433184796295188168745448374294),(932,3514711),(934,3383643),(935,284754017687187865070553219094),(938,3514715),(940,1824024375511933004),(941,73751411801024293963628692),(942,1013428677374484683),(947,599232500292500697545736077446),(948,113809252540462),(950,100949254004974105169363023),(955,3449191),(956,5050894460773731803735194545209366),(957,284758551638698843234070356047),(959,31435871654542306642878486),(963,3481963),(965,1085494518957662409),(966,75264561576132708304052391),(970,532350791142016963281033093212),(971,3984978658961488429082),(974,111829881547431942942285874),(975,72846267097939996992471174),(976,3449203),(978,508965588073840688),(980,297140974715045566830726447156),(982,74962293200719307437859016),(988,4908922549542408554641803662852134),(990,172629432877085),(991,101716839293074),(993,34759827421229969580310534),(994,23287824478),(999,508960090381549647),(1000,3383667),(1001,614091105900292572028834799814),(1002,28186771550),(1003,28455207006),(1004,38689869442725882091987023),(1005,4722848418613416312911),(1008,864786795631353905),(1011,1080977169931051089),(1012,1040432681274703918),(1017,73148498539319109830754438),(1018,8486466157489234174016),(1024,1085484072322023622),(1045,14832836817),(1046,8264925050529462878257),(1047,1080959577744744497),(1051,9150593984536427307062),(1059,864776896872423488),(1072,8486466158036507517062),(1076,74962293200719305290145964),(1079,12766200854575686836250),(1081,1085487920612253835),(1085,70730204097162340484391007),(1103,113813011112078),(1104,3383655),(1105,1085473624679514269),(1106,2941231),(1107,14631419999),(1108,4722789856972772868128),(1109,1117024664016519257),(1111,932357836364963985),(1112,1117019166458298457),(1113,3449209),(1114,3088705),(1115,74962293200719305290121384),(1116,3383599),(1117,13872496542763753201752),(1118,27717009502),(1119,1360145914492403726),(1121,4722911482202540408888),(1122,869295894897623197),(1123,4722803383716452892704),(1124,316949223900487379383126261798),(1126,1089971726882881671),(1127,131951059804241),(1128,3481959),(1129,38689869460746878073749542),(1132,9187491979034602627275),(1133,9150666051479267770566),(1134,972895730972352647),(1135,8670987647470515396778),(1136,977397681265098894),(1138,68010047283621420145582224),(1139,75264561576132708304085172),(1140,116562259992721),(1141,954876934080757899),(1142,11142297321521979711530),(1143,7121253956603356496011),(1145,11806425149669892284448),(1146,28723642462),(1148,616567590663134072626495529160),(1149,1360145914559586318),(1150,1360182752158547982),(1151,8356652372349728772538716756770848),(1153,1085481323408703627),(1154,1085489020191482032),(1155,208915330334773),(1156,132506722082992),(1158,287236849716500806077986340946),(1161,8929237561452778873033),(1162,36574175489444981777039408),(1163,972895730300936330),(1164,1121528814205984944),(1165,1040449725315334286),(1166,1044962122311065775),(1167,16242204891),(1168,1085491219751624864),(1170,3514721),(1171,2892097),(1172,3579078221850571309088),(1173,1085473625350676640),(1174,1085491219751575712),(1175,232756908816962640674497576974),(1176,3449143),(1177,111225640025575111036100625),(1178,14630510679),(1181,2892123),(1182,2842939),(1183,3416379),(1184,4722852923312555245597),(1185,869295895233167516),(1186,4219253741310097792545858974842955),(1187,3099395317540793450536),(1188,1013431426891784399),(1189,1040449725382910154),(1190,15703859243),(1191,1080994216724144288),(1192,12214755379),(1194,3481903),(1196,14362984543),(1197,4464630028177733255200),(1198,4243179014655616196630),(1199,3449175),(1200,106115020226720),(1201,38689426680315922522431502),(1202,3547439),(1205,1040432131183337622),(1206,132502963167313),(1207,3416445),(1208,1121530459983323305),(1209,9150593972441799458873),(1210,106114953126063),(1212,240188780772721979183956623392),(1214,1085473625686343855),(1215,2213857014314992615446),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1219,16644571265),(1221,16644833409),(1222,7674777888649368436870),(1223,68009899709672679297040544),(1224,11179690730671198224406),(1225,8523265060698026549423),(1226,1013423729370775712),(1227,14631485535),(1228,1044962120432017583),(1229,1040432130981970062),(1230,72845935029523422786298017),(1231,8929260079443331440723),(1232,423374102322216989),(1233,8892344067255361183910),(1234,13208413754460270542886),(1235,128650578813027),(1236,133056611278947),(1237,8634085096041432768608),(1238,1085495067505434797),(1239,972895731307430035),(1241,16443138194),(1242,869295345141883022),(1243,132505715417264),(1244,72543814295617704243101838),(1245,3481969),(1246,15680308985534809243696),(1247,123159933321309),(1249,1080987070167130256),(1250,3383659),(1253,1040445877024571527),(1255,136351858475181),(1256,96718788228417968880746513),(1257,8634058125027579117706),(1258,1085496168627437740),(1259,8892384587557446713513),(1260,4280058992004488953888),(1262,8486484158686758821927),(1265,98416425255046),(1266,14020102020550418202669),(1270,38690090848697360352739384),(1271,38690090862210908685041720),(1272,4243021383169959215126),(1273,1035937327380496551),(1274,3099395317538511470598),(1275,1918659564040838266886),(1276,16643956851),(1277,3416435),(1278,1040432681274695830),(1279,7933036814229268979851),(1280,8523413684433464967302),(1281,1630414672786972770),(1282,316932297315451575566866841614),(1284,3947873474142919671822),(1287,936862532081139847),(1288,36574286205933822939684914),(1289,1666398390298755122),(1290,968391031765778567),(1291,3984978645766543630350),(1292,67707557569739948162424879),(1293,7121271973751182164124),(1295,1085473625417785500),(1296,1117021362126258219),(1297,132505379938511),(1299,11142297321521912561678),(1300,1040455773166624934),(1301,108202661326189092844003375),(1302,3121467),(1303,1414193508939915290),(1304,73148498417721920294600872),(1305,1058466322848465038),(1306,96718788480624496352821280),(1308,69823804979453883109982342),(1309,113643491664804369251631160),(1311,31131758528153741401669642),(1312,105561236906039),(1313,103915594293390),(1314,96218677321870),(1315,13355929156955451023407),(1316,3416427),(1318,8892375593003716649121),(1319,1103514963975757970),(1320,117661905379462),(1321,1085496166949920910),(1322,1094475326778867880),(1324,4722803383716721328160),(1325,1040445877024596103),(1326,108208048306936699987705926),(1327,1013430327178813600),(1328,1085491220020134095),(1329,12322888959833724805134),(1332,13577312602188029632529),(1334,136352327213111),(1335,8302003222551797006486),(1337,1013428127551529110),(1338,936862535235461255),(1339,1040449725315760270),(1341,995413729243398294),(1342,995413729243439254),(1343,13651113095330943262802),(1344,9150670557827942711496),(1345,134704738697416),(1346,123709622509772),(1347,968389382498336903),(1348,1085497267669557424),(1349,136904298930380),(1351,1121529363693240532),(1352,123709890977992),(1353,13872528070710125060152),(1356,9187577558973267247304),(1357,279805884750263087619675389990),(1358,1121515066820534441),(1359,1058442130840731787),(1360,1914089222441615402),(1362,1085491219147604166),(1364,132506252378321),(1366,123709555318944),(1367,1117016417008984224),(1369,106115221528736),(1370,123709823721632),(1374,136905573990569),(1375,1013430876196315281),(1376,544998783139381304),(1377,4722803383716721393696),(1378,4722789871818260496410),(1380,53332421525578),(1381,1121520016703504534),(1382,11806492703664302719005),(1383,1441187618644819997),(1384,8855450584058294812829),(1385,130307833176236),(1386,1121523862913589427),(1387,1630365194696540234),(1388,132505110650929),(1389,9187568539678377894089),(1390,1085496168627806416),(1392,129206845071506),(1394,1040449725517127830),(1395,1558298803491651610),(1398,316941969902793790644325449754),(1399,12987016787981905813536),(1400,1544765462205054998),(1401,222657614946376),(1403,8154037394664548139040),(1404,1035925232752582790),(1405,7896035226496384778374),(1406,27918336094),(1407,4722803383716452499485),(1409,576524531226361948),(1411,576512432705716250),(1413,4722789852024635015190),(1414,4722911470107442470962),(1415,118761685926023),(1416,114363102478471),(1418,13651113095329869389879),(1419,1121528812594897041),(1420,932356183674699911),(1421,106113609965617),(1422,1085491219147604103),(1423,8486475169637500305608),(1425,8486466158589753508040),(1426,109413756493959),(1427,1121523865061089449),(1428,75264635363109005894017224),(1429,1121520017039089872),(1430,123709823778905),(1431,8486331036855090659496),(1432,130307229155533),(1437,1121523315976364201),(1438,1040455772629557383),(1439,13577853047339735679056),(1440,576512433376804890),(1441,1121530463808970968),(1442,124524082223690521716064288),(1443,8671005660219488985293),(1444,71032878418060948539039944),(1445,75264561576132708304060583),(1446,75264118786712700272099528),(1448,123709354016928),(1450,1040450275608510671),(1451,1121528814205984976),(1452,11806425149669825175584),(1453,1121530462130938039),(1454,101167351906343),(1455,8486488679886492393677),(1456,1950089428668399638),(1457,70730683825120790760251596),(1458,8634058125577939419334),(1459,1085496168627699916),(1461,9187573055923462799573),(1463,38689795660247138023374880),(1465,508965588745044048),(1466,119861331779735),(1467,3911169165215450349574),(1468,1013430326641533073),(1469,123708816728209),(1471,596758433233301074223644999712),(1472,127558852591655),(1474,32341865070008871216832552),(1475,9187564044875917402320),(1479,9187573055923462873301),(1480,106114684551229),(1481,106113609998385),(1482,576524530286821436),(1483,136902151184556),(1484,74960116007462272821067808),(1485,114856845130852397012713521),(1486,13872528070710125199415),(1487,69521130771167260804972683),(1488,4746653365566915466453483746058440),(1489,940939013525417476617075908637),(1490,14020070494803673833564),(1491,792729752087707787),(1492,1666466560019808338),(1493,1040450275608494287),(1494,69521315274641193637101768),(1495,123709823385681),(1496,1058470170803388525),(1498,544999332492353568),(1499,8892380097153099825312),(1500,13577312603838975057999),(1501,118761684885527),(1502,1042420776680072601014530097174),(1503,114857140314786373384503353),(1504,576512433712398368),(1506,1121523865061171383),(1508,118211594018951),(1509,118209782145162),(1511,129662016957052695708631120),(1512,1666456664415027250),(1514,1441187618040840209),(1515,856719797112265680849350508615),(1516,8929206035155875692742),(1517,1085473625686147217),(1518,1089999768255258822),(1519,9187573052624927908041),(1522,1085473625417687185),(1523,127008761258150),(1524,1040450275608019079),(1526,15200693613226860347424),(1528,1085491220020101280),(1530,1441218408795873321),(1531,1085495067505197165),(1532,1121529912375042229),(1533,940931148387079202435282509884),(1534,1085491220020125856),(1535,1089990971021205705),(1536,8929264583050610270409),(1537,1441222253865271328),(1538,1666466566462398514),(1539,38689574254288856049901597),(1540,1121502422705299632),(1541,3984933620767533563933),(1542,8560329705972183711912),(1543,1089971726278901906),(1544,136905572950073),(1545,136905574121529),(1546,9187564032779745624237),(1547,136903762043084),(1548,1121523315976560841),(1550,8560329705974532849870),(1553,9187568552323835470040),(1554,1121529364297220297),(1555,8892389116998885998797),(1556,8892398125844723564721),(1557,175926222913568),(1558,100066766545042),(1559,136905439715529),(1561,118211594469399),(1562,134706416484541),(1563,1121520016703463627),(1564,1062978720112394410),(1565,1085495066498629805),(1566,3579078226248617820192),(1568,1022601344229814078840305811543),(1569,9187564043773251289260),(1570,1044962122311327951),(1571,9039994583788690014368),(1572,8486479672687237652682),(1573,1121515068766748853),(1574,134704336044232),(1575,32039633624114613744893962),(1576,9187564044322335940742),(1578,8929206035155875651785),(1580,1842034374364004401),(1581,930969599633468175430514532391),(1582,7464543302034975121872213387386988),(1583,1040455771018895529),(1584,1121502422705299616),(1585,121510599155912),(1586,62480003920856322745138433435445420054),(1587,8855486620551492485288),(1590,1094493471136735379),(1591,1085496168627699915),(1592,9187564043225576104141),(1594,1058460275534569670),(1595,9187564044874306650313),(1596,9187564044874642219212),(1597,1085485721589465289),(1598,616567893005251421379734683830),(1599,1085495067505270953),(1601,8634058129426297249993),(1603,133606837706953),(1604,121510196502728),(1606,4722911475605470642232),(1607,9187564043226314367183),(1608,1085496167017054313),(1609,10403111055),(1611,38689869271569852583378966),(1612,1630361895557480459),(1613,1044962121035997319),(1614,1089990971155439762),(1615,1040450275608486035),(1616,9150666051479267909830),(1617,100067437764751),(1618,34155991763780352463994912),(1620,936862535436583047),(1621,12618090910408166268950),(1622,1053938531213361290),(1623,111225898316026437949849648),(1624,8966090515553747280019),(1626,28413151371721600210911258),(1627,995415928132460742),(1629,1121528812863561843),(1632,12765570287955625000989),(1633,134705007132872),(1634,72543814313632103021019278),(1635,8892375600151817486536),(1637,1121520016837714127),(1639,1121523865061171369),(1640,75264561490556619406639264),(1641,9187582063672540201140),(1642,9187568547375093317812),(1643,1121523863249158325),(1644,1711438234393477149),(1645,4464639049123836264488),(1646,111611974123661),(1647,116009685147786),(1648,972895730904776839),(1649,3579091737047499931677),(1650,136351656190009),(1651,136345952149536),(1652,968387729405624455),(1656,1747432393037717551),(1657,123709890822301),(1658,1013428677374443677),(1659,1441222253865246752),(1661,1058459725644292241),(1662,1878064824006098994),(1663,1085463729074946190),(1664,4722789847626051567654),(1665,932356186829086859),(1666,981904030141407378),(1667,8486322025257252274310),(1668,1053939081573400742),(1669,9187564045425740357849),(1670,1085463728604979342),(1671,1085496716772638891),(1672,74961702841851407526166688),(1673,1013430876330262673),(1674,106114483200145),(1675,106115557032093),(1676,72846488431829688939323532),(1677,1049465169229701254),(1678,932325396946477190),(1679,113809252556943),(1680,1040437628540108969),(1681,544755278406032920444406988938),(1682,1414189112973713437),(1684,1396179110161997862),(1685,85771571437601),(1686,977399330801049742),(1687,62871780481830024744353926),(1688,1794162),(1689,1044962121573064870),(1690,1794154),(1691,128107534688406),(1693,9187577545776375972001),(1694,1414194611739836458),(1695,73148498413213370851410063),(1697,51681408974880),(1699,8486511180284925698087),(1700,1121528813870399654),(1701,172627016982570),(1702,8302030247448095752349),(1703,1022436975872401546),(1704,9187491979584358441120),(1706,1053963823470960778),(1708,14020102020550821240892),(1709,1035947225669755014),(1710,1121528814205796553),(1711,113259361722383),(1713,1558298803491717149),(1714,111225898279992691517685777),(1715,8043645160598039691296),(1717,4722848419710847303727),(1718,51681408991274),(1719,70729134109445421756694666),(1722,1094503917571063974),(1723,128655277023401),(1724,65894427117316265315844242),(1725,788225053686874250),(1728,38689611206324898136449053),(1731,1085495068646342832),(1734,8301958174457740894356),(1735,101716571005070),(1737,824254950485901447),(1739,1013429776415981724),(1741,8302016736649549185180),(1742,8486321992267675230262),(1744,121510666248348),(1745,1121502421899878560),(1746,15704399981),(1747,9187568525932334817449),(1748,972895731106365586),(1749,123709286916241),(1750,96768768532615),(1751,132503232192687),(1752,1080992019110371495),(1753,9187577558973266985127),(1754,6789226075725338370219),(1758,132503232192657),(1760,1085496168560730313),(1761,1085491220020134100),(1762,1085482423054246044),(1763,119853948723275),(1764,8597218682273772396691),(1767,9039918025895102906524),(1768,1103505617925578959),(1769,3121495),(1770,4908912642396202648349303235002568),(1771,131957033476281),(1772,1630362445917470767),(1773,14630527069),(1774,10469777441),(1775,130304208887976),(1776,1013423729169260689),(1777,127557845844088),(1778,4746653366473757432139193024839814),(1779,15033958529),(1780,1121502422369714342),(1781,1117024664621293736),(1783,995415928669397190),(1784,136354474958935),(1786,869295344739156113),(1787,869295345141883040),(1788,1080981022584717456),(1790,1103483076057931942),(1791,1103497919532032150),(1792,986402131471908998),(1794,38689906390266571559239730),(1796,8597218685024632193230),(1797,1053965472469172313),(1798,8892267496166426804392),(1799,96768768655499),(1800,1089972277175812262),(1802,1085473625149415592),(1803,132504104632497),(1804,1085491219280551951),(1805,1121530463204679852),(1806,1925234),(1807,128104850071694),(1808,8634058125027780444298),(1809,1121528814071316649),(1810,1121514518809747640),(1811,123154966519841),(1812,8302025744398761451680),(1813,1013428127618662560),(1814,6936804533561962962995),(1815,123158188392481),(1816,1711429987989159996),(1817,1085496714558021774),(1819,4280058992004220321821),(1820,1121523863517569184),(1821,13208386729564038815782),(1822,9150454358654328373421),(1823,128106460790951),(1825,1080981565830078553),(1827,1067481766359851174),(1828,963856088674541596),(1830,8892389103801457828006),(1833,190771374735389),(1834,9187577550725185020087),(1836,40047760296415756308813478763324555420),(1838,13208337187767973437478),(1839,96768768458791),(1840,1058457524674879630),(1841,616566986015765835073273209015),(1847,101167351849095),(1848,1008921226301898895),(1850,75264635363083714307678375),(1851,4746653365566915461945481910894726),(1852,75264635363083714307678358),(1853,16242204843),(1854,9150666051479267508390),(1855,106113677393936),(1856,869283246352506959),(1859,8855450582408893153424),(1860,933978),(1861,1925210),(1862,936862535235526801),(1865,1121530463808970936),(1866,932341339932188806),(1867,828762948898177171),(1868,1121523862846480534),(1869,869295894427861149),(1878,13355924648408021327914),(1879,1094498968359288949),(1880,1085473625417834557),(1883,1013431426757615773),(1886,74962256293718160435437736),(1887,134706416476340),(1890,1116992770998689846),(1892,616568195199875894981376540872),(1893,69521536640073127620591777),(1894,113643749955257346237980728),(1895,599232499923529774631753007250),(1898,1121523863517585497),(1899,9187491977930661314694),(1900,977390530680995974),(1902,10469744731),(1904,7932924208295196156042),(1906,1878064824006230066),(1907,131951059410991),(1908,968375087236792467),(1909,1040432681274720431),(1910,114363102224523),(1911,544998783139414076),(1913,1085495068646301872),(1914,1053965465691201632),(1915,896339318646771018263444185116),(1916,126457662332999),(1917,1990762),(1918,933994),(1919,1121529363625943209),(1920,7626485627525553365355790273511464),(1921,136901614297260),(1922,15705260147),(1924,8486430115490425069607),(1925,31435871654541756417302542),(1928,75264524642109965081100456),(1929,544755279439118145865691332752),(1931,8633868956249298886791),(1932,10469728283),(1934,12987052816779059101776),(1935,1360215733547950118),(1936,73148498440240468388593832),(1937,1085495067438227601),(1938,28455084126),(1939,869298093987987513),(1941,96718788444595699669393440),(1942,1819518574713471015),(1943,1085495066498539680),(1944,91282533493058971835424782),(1945,11806970155047147995184),(1947,869298093920878737),(1948,972895731106341011),(1950,4169446097500835807249),(1951,12987016787981838319633),(1952,828762948831068275),(1954,98967926202513),(1955,224306882388040),(1956,1121528813467541680),(1957,4464639043075850993704),(1958,74962256293718159898493070),(1960,7708226811946639649682388093968432),(1961,6125540256393235927987932551790632),(1962,1914089222441812010),(1964,932341891634380939),(1966,824255500577259655),(1970,8892389113150192607367),(1971,75264524655624065786445995),(1975,1013428677307007121),(1977,1013428674152865937),(1978,1085491219751624797),(1980,9187573055923462873297),(1982,8486515704233438339277),(1984,9187564043226247192752),(1985,1121529912375124149),(1986,1414263889361862703),(1988,1085473625216540847),(1989,1049465169229701263),(1990,1013430876934668495),(1992,8855491076861515391019),(1993,1121528813467697312),(1994,1747430194014388253),(1995,38689205319406831364472861),(1996,508958439301832736),(1997,130306960687304),(1998,1085489020795486384),(2000,1121520017106231513),(2002,1396182408629633046),(2003,1121502422705283232),(2004,1116996623853338780),(2005,9187564039926302974112),(2006,1121520016233693344),(2007,9187491980133442781341),(2008,1121520016233332893),(2009,1360113478899441702),(2010,1013430876330533009),(2012,1414189110893363247),(2014,38690090848697360352673840),(2015,38689869460746878073782314),(2016,103916131229862),(2018,1121520017038999712),(2019,9187564039927443488925),(2020,1414263889360969757),(2024,66497856824778177679360139),(2025,1121528813870096557),(2026,932341341542989959),(2028,9187577550176570228920),(2030,4169387534761486311456),(2031,316936528740341710701602275345),(2032,9150404794861318774800),(2033,981897978934050843),(2035,1121528813870317752),(2037,9150598488137800417440),(2038,8634004053787322966044),(2039,108202698242195238399959087),(2040,9150512902143969075257),(2041,13651108582384393183287),(2042,1085496168627544240),(2043,1121529913448792245),(2046,98967926169768),(2048,108203104088588605979025455),(2053,8854919084524400140302),(2054,1855545176065015868),(2057,8117553800061904306330),(2058,38689795628729638756933664),(2059,614080524478497577065740206112),(2060,1116978477548707933),(2061,8117553796209653702795),(2062,1121502421430018193),(2063,1085491220087267537),(2064,9664471073),(2066,1089975026022015142),(2068,56826155070416369027793036),(2070,68010194907120753219731610),(2071,72845418435105021737836700),(2072,72845418453126567274324129),(2076,1008927827197329617),(2077,75264598469620855723155623),(2081,8117553796212875042955),(2082,9187568547373482696854),(2092,1040450275608486038),(2094,69520355917831526730317998),(2095,8523373161384681005198),(2096,134706416214162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f43cb8209075d 0x126c34785890c2e 0x1d243e0858100f6 0x1c0c0af81491376) (w 0x25fc40a87090e16 0x1fe417e895d145e 0x13fc00480fb0216 0x9840278695015a)) (q (w 0x2c441f680151026 0x2b62e983e9067e 0x17ec11081711e59 0x5242c487df0bfa) (w 0x57c32188150b02 0x2fc14d86230572 0x1d0c38089bb13f6 0x10e424d874b0e8e))) (q (q (w 0x208c19f85d3015a 0x3740f38c4907d2 0x47c41388d907da 0x2084409882504c2) (w 0x1a542aa808f1032 0x15a401d8015009e 0x13a047c4b10cfe 0x2b602784cd0226)) (q (w 0x27e441382611421 0x20646658813104a 0x54027808f015a 0x2dc6d4408f8076) (w 0x12ac25483e109fe 0xec2a88015089a 0x1544089804f011e 0x2b6027803b011e)))) (q (q (q (w 0x160205bc0b709fd 0x1c240af89bb167e 0x5c634a82e512fe 0x57c2fd86f70535) (w 0xf842bf85870b12 0x1a540b880fb09fe 0x18f4702417187e6 0x1a5440f8a991352)) (q (w 0x209441088230ba6 0x19c43c98b3e83cf 0x10e42298a4f177a 0x37417e81e702e2) (w 0x209c40a81470ff2 0x1f7c130811f0d7a 0x44c2e98813104a 0x2b440c88211046))) (q (q (w 0xfcc20d8413025e 0x23c2a8855314c2 0x13c34a867f0ad2 0x209201dc03b002a) (w 0x183a047c819023e 0x417c5b183bd1946 0x3fa056c94b1452 0x2b440f811f84c2)) (q (w 0xafc33287af0fa2 0x1a5453084b1099a 0x229c4cb8015009e 0x2094413863f0116) (w 0x5c62b4803b1042 0x18fc45389450645 0x209440f855b1046 0x13c0b880c5165a))))) (q (q (q (q (w 0x208441388a7132e 0x3fa0b8c5690076 0x1f44459857318b6 0x17ec3c787931142) (w 0x174c40f858b0ab6 0xfcc20c8823018a 0x1a54410856902e2 0x22c4538997009e)) (q (w 0xec41288270c7e 0x5c61ca8a8481ff 0x252c54085df1509 0x79e53084d102e2) (w 0xe840b888dd0149 0x7fa113c04f1296 0x17442e1859f0412 0x20540a38057079a))) (q (q (w 0x1554097804f176a 0xcfc4d2815f009e 0x22ec3d788a107d2 0xfb403b85e319f6) (w 0x2a144d281691022 0xfa43d7833f1142 0x13c25881711176 0x1544453808b132e)) (q (w 0x208c113881f0ace 0x229c4cb804f03ce 0x3fc41288270c7e 0x13dc4cb40578076) (w 0x99600b80e683cf 0xd4c2568c9f002a 0x2e7214fc997114e 0x1a5448b85850b12)))) (q (q (q (w 0x265c45383530116 0xa7c53b42ad83ce 0x1f443d782ad0742 0x2d542ac84390c3e) (w 0x209c4128997018a 0xa7e01d81e7114e 0x12a414c83e51cbd 0x103431b845101ae)) (q (w 0x2852156c04f0226 0x44c15680091b5a 0x204402784190b8a 0x26ec30082091dce) (w 0x198c3dd87b70e02 0x22c4cb869502d6 0xa7c40f858b03ce 0x3fc1f9841b081a))) (q (q (w 0x208c41388250c7e 0x229c02780570832 0x30b425640578076 0x541a98c9f1452) (w 0x265c02784d3114e 0x5c2e38a7681ff 0x327c07f84ad01ce 0x13c269801506a6)) (q (w 0x2a6a07fc8a7132e 0x387c40881691dce 0x22c453858918ce 0x4da0f3c81f1046) (w 0xa6437d86fd0352 0x22c34a81691dce 0x57209bc81f1046 0x204468381bd1b1e)))))) (q (q (q (q (q (w 0x79c33c82af026e 0x265c02784d3002a 0x35c19f83e507c2 0x194c53784a9161e) (w 0x1a0407f8a9908ee 0xfcc20d840d0226 0x134c5958c2f14c2 0x229c4cb804f00ae)) (q (w 0x15e33e803b8076 0x263207fc0dd1031 0x2dfc0498815047a 0xef43198bc90c1e) (w 0x252c1a980ad20be 0x12c401d88a7002a 0x209c15f8a85099a 0x15c04589971656))) (q (q (w 0x2b60278555025e 0x199414a8e2d02b9 0x24c412483270652 0x162437486111166) (w 0x1c4648a2701a6 0x204403d81690366 0x133425888210d2a 0x1840458997057e)) (q (w 0x8340278149028e 0x229c1cd881f104e 0x139440d40d3932e 0x1c0c4b782e50d26) (w 0x18ec388871304b2 0x2ed4179863d063a 0x17941f680d3102a 0x1eb419f84a10ba2)))) (q (q (q (w 0x2b42b287d31502 0x134425888a70d2a 0x2cac41382bf150a 0x1554097808b132e) (w 0x2b602b803b009e 0x35c38088b318c9 0x2b5c57287890f0a 0x32841c285590c66)) (q (w 0x12c434a894b06a6 0x7fc0ec83cc81a7 0x5a440889ff1c8e 0xfa419f89a502be) (w 0x30cc14c4137802a 0xf9c004815f08b6 0x2044101807903fe 0xe5c2dd81a90366))) (q (q (w 0x22844e28137070a 0x1eec3d782090e02 0x34c40f8a3b122a 0x229c05688230ba6) (w 0x2a1425888210076 0x13c5958827057e 0x2b602b808b132e 0x252c5b183970149)) (q (w 0x13c056855081a7 0x198c12c8eae815b 0x22cc0b58695052e 0x17ec3cd87930e02) (w 0x23e42e988270b16 0x35c5aa881f0aca 0x18e44118a85089e 0x1064209840d0226))))) (q (q (q (q (w 0x1a5441080ad07e6 0x265c04588a7009e 0x29202bc03b00ae 0x29646e894b0742) (w 0xee01d867b00ad 0x16842e9890d103d 0x19e441184390c7a 0x209c6128e250cea)) (q (w 0x209401d850102d6 0x2ac3314057855e 0x1f1c38088b30532 0x12b45d280d70f9a) (w 0x1a546e0834f1046 0x22c01d8501009e 0x2d9a055c63f1042 0xec28c8a851c12))) (q (q (w 0x324433140ad809e 0x10e453f87d10f5e 0x1a543ca8823015a 0x13c31f85190a02) (w 0x2ac410881f0076 0x14645428517067a 0x124a055c04f0076 0x2ac4138a8f0b42)) (q (w 0x208402b8569104a 0x14645428517067a 0x15e33f803b009e 0x1164278826507d5) (w 0xcf41a48a730952 0x13c366803a8157 0x146400a80aa815b 0xec02b80ad0a2e)))) (q (q (q (w 0x37ba02bc67d009e 0x146419e836f0a92 0x15c027803b0a2e 0x319a047c08f00af) (w 0x168461285a909ea 0x23c4138a8b151e 0xec28b8519067a 0x15e02b804f12b2)) (q (w 0xfaa047c2190179 0x19f402b40ab89e2 0x252c1dd8b6280af 0x13c20c83d5015b) (w 0x15c45389970076 0x3143ca881e817b 0x20842b480bd1046 0x229c41288270a02))) (q (q (w 0x31602b803b132e 0xeec1e3894b1501 0x76638080be826f 0x35c2e8868d0f9a) (w 0x29453d816b1502 0x4dc19e8a8508ea 0x265c28086950832 0x13c01d863f0116)) (q (w 0x4de02b88a7104e 0x1eec360842f05d1 0x79e02b84b11176 0x1f4414b8bbb1425) (w 0x198c3dd87af0e02 0x6a413081e702d6 0xeec1e385231872 0x18fc04589970d2a))))))) (q (q (q (q (q (q (w 0x207c2c5804f0076 0x1eea0f3c0571046 0x7660b5866303b2 0x29ec06b808b0d2a) (w 0x162c0f3833d08ea 0xec31f8227103e 0x31409b8823104e 0x13c4cb88a71226)) (q (w 0x7620f3c057104a 0x2d5406b881f0b16 0x1524089847514fa 0x31409b882303ce) (w 0x13c34a89130c7e 0x22c45389970076 0x31602b8825104e 0x38c409bc2f31029))) (q (q (w 0x28ec3d8896f0882 0x318c4a582bf103e 0x140434a84b10a96 0x265c413808b114e) (w 0xec05e88231042 0x20520ecc057009e 0x2084408887b091e 0x79e02b816b025e)) (q (w 0x18ea106c69513dd 0x2422d85e713c6 0x159400a81e713fe 0x162c0b5820d0c7a) (w 0x229c06280d3103e 0x208c41085d3132e 0x15c413804f017a 0x76446e803b0a02)))) (q (q (q (w 0x155c02b8997114e 0x265c641804f03b2 0x2d8205ec057114e 0x17ec12c879b02d6) (w 0x207c2b2858b0c76 0x120406b8b550ba6 0x44c31c8823089e 0x2f41f985490832)) (q (w 0xec02786951042 0x314413808b114e 0x31205ec057132e 0x47a05ec0bd0cf6) (w 0xcfc2b8877513f6 0x19d431e848117b2 0x20942ad808b055e 0x2f4269871d0b12))) (q (q (w 0x13c01d8057132e 0xf1c24a81f0818b 0x11d41f6833d00c2 0xa6406b84ab1912) (w 0x15cc3be89650e02 0x22c453803b02d2 0x265c02780bd09a6 0x8f40a5411f80ae)) (q (w 0x268c569860f047e 0x229c67a803b0aae 0x265c02780bd09a6 0x47c0b5c81100ae) (w 0x207c412855b018a 0x1c7468d85891042 0x134c46e80d30076 0x265c45380bd009e))))) (q (q (q (q (w 0x2a62062c01500ae 0xec062811f9d92 0x13c26988dd01a6 0x15c4cb88a7017a) (w 0x824785816a818b 0xfb4307833f00c2 0x22c1dd83c7154a 0x2b7468d8589103e)) (q (w 0x134c46e80d30076 0x265c45380bd009e 0x31f20b5c01500ae 0xec00a844f0902) (w 0x265c02780bd09a6 0x23c77341d980ae 0x22c027816903e2 0x8d450d408f9046))) (q (q (w 0x79e33c8c6702ae 0x27dc35b838d0a71 0x96c0e581a90b76 0x5740ff816502da) (w 0xca414c8297030e 0x52c0f382af05b6 0x29c22d84ab01ae 0x204445780770012)) (q (w 0x259438089c5011e 0x193c34687cd0f82 0x2a6403085d30c7a 0xeec0b583ed1046) (w 0x159406281d9067a 0x1a5446e80d3103e 0x24d428080150a76 0x155c45383cf0116)))) (q (q (q (w 0x265c05e84d319ea 0x15c410804f0076 0x173c77681c2811f 0xcf40ad83bb078e) (w 0x173a062c4810caa 0xeec1e383ed0916 0x35c19f877e81a7 0xcf423a84ab0952)) (q (w 0x31433a82af01a6 0x23742ab808b1022 0x23c0528567103e 0x134c38e8589114e) (w 0xec02b8997017a 0x544307408b809e 0x3932069c3bb078e 0x8fc02e4165847a))) (q (q (w 0x5940a582dd00ea 0x19d407381a7000e 0xcf423a84810956 0x346c2d3808b01a6) (w 0xec2ab80150e3a 0x23c46e80a519ea 0x13c05e84d3114e 0x23c33d8057132e)) (q (w 0x120433d80b280bb 0x23c052805d1532 0x265c26988a70076 0x17602780bd00ae) (w 0x32c453988dd01cd 0x229c00a805d18aa 0x265c02780bd09a6 0x2d5454c401580ae)))))) (q (q (q (q (q (w 0x104c08984750902 0x2f426980150832 0xec02b8997114e 0xffc35e4015809e) (w 0x13e03382cc8077 0x15e099813b0fb9 0x38c202ecfe305cd 0x324012408b8606)) (q (w 0x34ea012c0f701f2 0x166c60e408f986a 0x2f62e985ba814b 0x166c2c081971c45) (w 0x18a425440c99e22 0x34e1bc836f0ce2 0x134c5b5844f1699 0x11d4240863a81ef))) (q (q (w 0x12045aa8b2881f3 0xfc20b2c4d308ea 0xdbc254416b874e 0xccc7d48330834f) (w 0x72e00a88bc8387 0x301a0ecca6d1065 0x1ff442788450d32 0x79e00a88551092)) (q (w 0x1c44106c69f0639 0x245a113c2e70e06 0x2cc4540429f9c7e 0x11d4319852b0b0e) (w 0x2042156cda10952 0x36841ae819d833a 0xab400a801f0cf6 0x19ec2a68add053e)))) (q (q (q (w 0x2a045f48008858b 0x116c23a852b1662 0x183a166cda10956 0x1f404982e99c8e) (w 0xb3400f82c5195a 0x19ec56e829f055a 0x350c40a429f8a9a 0x82419482ad802a)) (q (w 0x2cc4314860f0cea 0x3dc5c3852b163e 0x4bc6d0867b053e 0x545cc429f8a9a) (w 0x174c34d8d80858b 0x205c41087f91046 0x19ec166c0151036 0xb1214fc29f05f3))) (q (q (w 0x4bc162c2f30d3e 0x75411e81c48647 0x14ac59881110c1e 0x1c2a68da908ea) (w 0x44419181e68223 0x383a088c67b0a02 0x1fc256823d1c7e 0x1c001814901ce)) (q (w 0x1fc16281e680ff 0x2b7409785010222 0x12b203fc54d0cf6 0x19ec5c3835d01ce) (w 0x75634c87c48223 0x15346d0811100fd 0xbe414f80070006 0x3c640ea853480ff))))) (q (q (q (q (w 0x206c40b8821104e 0x52a088c0150cf6 0x5743148b1716b6 0x2e1c5fc85a7163e) (w 0x153433d8add01ee 0x140403f8da10222 0x1a6434d889880ff 0x1fe03f82f883ab)) (q (w 0x4420f3c0071b51 0x1ccc29a411181ee 0x366c08882cc853f 0x19ec2808da100fe) (w 0x4461798b9880ff 0x33cc2d28987102a 0x4bc2a6814715ba 0xbe600a807f0cf6))) (q (q (w 0x148417c8aa90aad 0xec40a42f980fe 0x205c41088230fbe 0x4bc0a381450077) (w 0xbe403f867b0647 0x205c3ed8820869b 0xd6621c834f9036 0xdbc06984a903aa)) (q (w 0xd342ab8cf30cf6 0xbe617c807f0a02 0x1694254898706b1 0x51c56e8cf306e6) (w 0x2aa42ab85010a9a 0x1fc191834d8a42 0x4ec40a43238cf6 0x34c3ef80230076)))) (q (q (q (w 0x208c6798dab0d36 0x155c00a85210cf6 0x1fc1a682f90646 0xbcc1da403b8cf6) (w 0x1fc41fe892880ff 0x34e3ed8881109e 0x8240698bc11091 0x11d429283c70c1e)) (q (w 0x2e1c2d28b1f0872 0xbe621a903881a7 0x1cc43a68bd707ad 0x442191c0150712) (w 0x53a088c815002a 0x5447a434d8076 0x5480b881c86b3 0x14944ce8674871b))) (q (q (w 0x2e1c70484750c52 0xe6633d8add0076 0xe641c6c98b0719 0xbe4280812f069a) (w 0x34c088434d8076 0xbe456e8501102e 0x34e00a8e2f1bce 0x207440a807f104d)) (q (w 0x54c40a407f802a 0x824408881b103a 0x57423a8c150466 0x2e1c2d38bf91c12) (w 0x38bc069807f0cb2 0x2b742f886150a02 0x34e33d803b05f2 0xc1419782d90719)))))))) (q (q (q (q (q (q (q (w 0x408440e41119c2e 0x2b4c307811102a7 0x14041a680d31146 0x19ec01d82f90a4e) (w 0x20843ed881a81a7 0x1fc5c38e090872 0xec40b8de70a02 0x1fa088c67b15ba)) (q (w 0x11d42408b1f1686 0x4441e084290a4a 0x1fe069803b0a02 0x25844ea81a502b9) (w 0x93468a8be50286 0x34c03f81118cf6 0x2d1203fc03b0a4e 0xc8c80640d38646))) (q (q (w 0x34e00a80d285f3 0x34c1a6c3fb1045 0xe36371887881a7 0xbcc41183fb05f1) (w 0x205c40d8821102a 0x1fc33d8501103a 0xc147d342f98076 0xe3428080d28733)) (q (w 0x208400a869d0a02 0x34e33d8817103a 0x17fc1c6cb931c61 0xe6e2e9878f0f82) (w 0x4bc41183fb0646 0x2074410881b0d3a 0x19ec28080d3102e 0xee01d807f05f2)))) (q (q (q (w 0x1c4c3a6896f0b69 0x3f8c1138c030e22 0x1a7c4318cf30596 0x211426984d105e6) (w 0x140442c885d10ae 0x546a1407f802a 0x1c6c104824481a7 0x208478c85350eae)) (q (w 0x13447ce8cf31036 0x1fc40e85010a92 0xb3203fc67b0076 0x19ec113c4d119e6) (w 0x1fe03f881d0076 0x134467981330ffd 0x32d2166c859108a 0x206c00a83891e32))) (q (q (w 0x205441081b305e6 0x33cc201823f1022 0x14042a484d11f3a 0x2072166c2cd103a) (w 0x1fc1668227844e 0x32d203fc03b0cf6 0xb3600a810305fa 0xb8471842f98712)) (q (w 0x1d543e085bb0a6a 0x3c9447a88bd0f0e 0xb8600a85d30d36 0x92411e819d0b5d) (w 0x134456e8f9d19e6 0xec33d854909a6 0x89c40e801500fe 0x100a03fc03b0cf6))))) (q (q (q (q (w 0x13447ce8cf3049a 0x4440a9419d8a92 0xb820cec19d0a4e 0x12c457b42278712) (w 0xc8e5e787ca85c3 0x15043b5871b0489 0x82434e85b1002a 0xf042808f9d0962)) (q (w 0xec23d853b0a4a 0x54561424580fe 0xfec1918e30875f 0x205400a82f31046) (w 0x1a7412288171042 0xec258867b0a02 0x1a742a0424580fe 0x9a479886ed124a))) (q (q (w 0x19a41978121051a 0xc1426f8b870cde 0x8f44088d5f1c2e 0x44456e8f9d0412) (w 0x12c433d8501033a 0x14941e083370a4e 0xec23d807f0a76 0xb82088c015048a)) (q (w 0xe3435d4121802a 0x1d844dd896f033b 0x208c1fd853f0eca 0x4844108015025e) (w 0x1a7440b84b10a02 0x19ec03f82450222 0x193c5a1403b8076 0x4461248da280ff)))) (q (q (q (w 0x183c090c20901a5 0x540b486ea848b 0x169c2f0815c85c3 0x2412191c6110c1e) (w 0x169c593438d8782 0xf1e2138556876b 0x208a1e4c0b90f7d 0x51c7d843cb9b4a)) (q (w 0xb6c54e8da287ab 0xf8600a8a5887b3 0x368a214cef51105 0x174c5234435846a) (w 0x11261c48ad68883 0x207209cc1391039 0xd3440b44538b62 0xf1e0a483c6869b))) (q (q (w 0x122e0978f3702a5 0x123e40a81330ff1 0x2e52248c69f1091 0x3ce46d44493802a) (w 0xc360ab830c892b 0x126e23a847b163d 0x1f52257c4811531 0x5456244cf802a)) (q (w 0x137e6e3882089bb 0x15a271cb75054d 0x139609785570856 0xec58f849b1ba9) (w 0x84c51687bc8937 0x33cc75b8c008427 0x125e00a849689e3 0x150227bc0150a89)))))) (q (q (q (q (q (w 0x5427744fb802a 0x13b600a84ec89df 0x150a275c01509d5 0x5424e4513802a) (w 0x127e00a849e893b 0x23fa24cc0150931 0x541ed4525802a 0xf7600a83dc87b7)) (q (w 0x26421efc01507bd 0x544d04527802a 0x14e600a89788a5f 0x2b02294c0150a51) (w 0x54585453f802a 0x150e00a8b0c8a83 0x1a5a2a2c0151185 0x5457e4547802a))) (q (q (w 0x164e00a87d68b07 0x2e8a2cec015160d 0x544a0459f802a 0x147e00a851e8b53) (w 0x231a2d8c0151815 0x546b645e3802a 0x17be00a8ce28bcf 0x2dca2f9c0151981)) (q (w 0x544694607802a 0x18a600a892e8c2f 0x3bba319c0151605 0x543824635802a) (w 0x18e600a8f1c8c6f 0x3c92323c0151e79 0x542da4651802a 0x199600a8d6a8b6b)))) (q (q (q (w 0x3e62346c0150f49 0x544544695802a 0x1b0e00a8f968d2f 0x3402366c0151f7d) (w 0x544b146d5802a 0xece00a83b28daf 0x3f72371c0151681 0x5423f46eb802a)) (q (w 0x18e00a806288ff 0x323237bc01513d9 0x5457f46fb802a 0x8e00a80228e0b) (w 0x1cf2372c0150dc9 0x543dc470b802a 0x130e00a84c28e57 0x17e2398c0152029))) (q (q (w 0x547de45f9802a 0x3a4c2cd8cd2802b 0x1cf600b8d928e67 0x183c59183bd1741) (w 0x2a4424d47618832 0xe661cc815c8ec7 0x312a3b2c5a7199d 0x33543b2476b85b2)) (q (w 0x1dce0ac85a705b6 0x204a3bac7490939 0x25940f8881f02d2 0x204a3bec4990e96) (w 0x2364624478181fe 0x12623c1c4d30832 0x794307478595e2 0x90c1998c090a9e))))) (q (q (q (q (w 0x138c31d478985aa 0x169c3c48a5509c7 0x1e4633e82d50ce6 0x17444088fc91ded) (w 0x19f43b0860f05d2 0xc9c3ad47938cf6 0x169c0a387930486 0x19cc6e48aa917e2)) (q (w 0x1e1c3a586c1016a 0x34143c084990e8e 0x19ec2b287910c76 0x136433e88190962) (w 0x153c52640b589a6 0x1e4e3378bf10eb7 0x8f440840b5816a 0x1e5e5db85548f2b))) (q (q (w 0x25f23ccc67b1f09 0x1e6e11e8f891c1a 0x1d2c36087991022 0x153c0a387810932) (w 0x1e4c33985a70f2e 0x134c2588819016a 0x2d633d85650f22 0x5a478c82fd12fd)) (q (w 0x207c409881b0ff2 0x51c3c0879b1022 0x19cc2d387970a9e 0x10e431d82590f26) (w 0x134c2b28791016a 0x57205ac67b0cfa 0x10443ad82d91e5e 0x19ec05a859b1d26)))) (q (q (q (w 0xb3628582cc816b 0xfba3adc69f1029 0x247378793964a 0x23b23cbc4e304d6) (w 0x2d43ad47998366 0xe240338a16816b 0x1f9462485d1108a 0x92c637860b1022)) (q (w 0x213c0ae8aa90472 0x92e4ea82090922 0x2754125824902b9 0x2aa44d68a8a8497) (w 0x92c06c85808923 0x189c34f849113aa 0x193c269867d0cf6 0x305205ac0b50cd2))) (q (q (w 0x2d46e140d98486 0x3be43bf8812816b 0x135c2a8424b903e 0x142c14f4491816a) (w 0x206c3fc83d71e32 0x206441088171df2 0x51c33d867d053f 0x298407b8b8f0aa6)) (q (w 0x135c24883f30672 0x2d6412875b016a 0x18470c815f090d 0x1cdc4688a630aea) (w 0x355207bc34307e6 0x12466f28b230006 0x1dfe2d2867b15b9 0x6e00d80130705))))))) (q (q (q (q (q (q (w 0x209405a84250efd 0x80412588108eff 0x14003818700fa 0x1e04157849104da) (w 0x302419680f91032 0xe346ef81e50a56 0x15940ad82430c1e 0x19ec56e8589170e)) (q (w 0x373c5a1829e8403 0x572125c8250cf6 0x20943ad8f830eca 0xccc0a3852a84db) (w 0x19341368243071a 0x209405a875b0cea 0x159424a863a84db 0x14ac5c3864d08ea))) (q (q (w 0x51c2a681490402 0xb5433d877f0eca 0x1d6c121838d04da 0x92a100c0b5104a) (w 0x155c451803b07e6 0x2d43ad82011242 0x3e0c3b2815d104a 0x2d454888250eb6)) (q (w 0x357c3be42018efe 0x9fc31d84390f02 0x206419784b11286 0x33cc40883330412) (w 0x1e44199824d047a 0x31242b286690cde 0x19ec5c38add18c6 0x136426988250eb6)))) (q (q (q (w 0x2d410085490a96 0x127c30e8a2a816b 0x92e54885508403 0xa6c40c8ef90401) (w 0x1cd4380895f0eee 0x8060b483db0e76 0x3dc1a18747093d 0x9b600c818681ef)) (q (w 0xa7e1948a911f89 0x19cc26b854f188d 0x107c304829f0cf2 0xd0c293429f884a) (w 0x357c40b8f31103e 0x12c426988190f02 0x1256612824a884b 0x934104867f084a))) (q (q (w 0x109605a8615053e 0xa7c21287830929 0x28aa14fc0b50c2a 0x1cd43bb88131352) (w 0x206440b881f14c6 0x5241f98d5f175a 0x154c6e18a610aa2 0x204a212c6151522)) (q (w 0x12743a388d11fde 0x1e0440b881f0686 0x1e0c40c8d870b12 0x109425884d709a6) (w 0x15a4064829f1e92 0x204405a86150cfe 0xb8c3418dd8853f 0x23ec373893f1492))))) (q (q (q (q (w 0x207c410855b0366 0x3024104824d1abe 0x2945978f2104b2 0x185433f85690ee6) (w 0xa7c16a8811016a 0x2cbc1418a30884b 0x125616a868b16b6 0x6041f6824d00a9)) (q (w 0x3e042cd8581036e 0x109420c878311b2 0xa7c24a84d709a6 0x185433f85690ee6) (w 0x2a445304055816a 0x6de7a48f810f06 0x5ec03e80412035 0x2d6c7088a4308ee))) (q (q (w 0x81214fc2d51812 0x10960c38e0f00fa 0x206440b80f7103d 0x19c42c4844d0f02) (w 0xe9427f843908ee 0xa7c2128003021e 0x52419d876b02ba 0x154c6e18551028e)) (q (w 0x18543b9867f1522 0x8f40db8f49016a 0x372405b40f780aa 0xa9c2f680e9077a) (w 0x153c2a5827f0c1e 0x40940ae89d51e2e 0xb5460487890666 0x134c11e87730cfe)))) (q (q (q (w 0x153c3378332816f 0x8f472382e90c1a 0x3c5c55480d8821f 0x135c05b810f030e) (w 0x18543b9867f01ee 0x2de02a823d016a 0x2a446c38a8b0259 0x16040be890906b6)) (q (w 0x3d240db80b70b36 0x19fc2b48055047a 0xd6a02ac0b50c2a 0x15a40bf807d03ce) (w 0x11dc2f081ff0406 0x1dac5a1815d1bbe 0xf0c6c3842b1516 0x3bfc48c8f810c22))) (q (q (w 0x19d205bcf490b36 0xc3c1458d0f0a9e 0x1a044be8333028e 0x36605a861500aa) (w 0x80c00c8773030d 0x2dc5cb80d903fe 0x80a06cc0b50c2a 0x183407bc1ff1f16)) (q (w 0x1a0406c85e1037a 0x15405a8615016e 0x205c1008812816f 0x39c3b38781103e) (w 0xe8c00180071abe 0x10ac20c841f070a 0x183c48c8c3907e6 0x15405a86150bc2)))))) (q (q (q (q (q (w 0x1a0206cc0b71022 0x2d430a80d900aa 0x21947f7883881b3 0x12c424a410f90ea) (w 0x4b624f84970f02 0x26040bfcedd09d9 0x10fc78c812d0e86 0x206c0f486150ee6)) (q (w 0x2bea096c8191df2 0x39bc03e800704de 0x5744be80b71486 0x51c0968811047a) (w 0x18543b980550292 0x183c2ef8680825b 0x2d6c26b854f067a 0x25f47a480b70516))) (q (q (w 0x1ad20f3c055047a 0x1a2c392881f068e 0x126424f84b106c6 0x204c16a82a701ae) (w 0x14402980cb04b2 0x31c08d82e5145e 0x1b44360895f023a 0xbf42f987570ea2)) (q (w 0x1fe421f8f190a16 0x51c097881b0fbe 0x14602a80b50292 0x37fc5ad40539032) (w 0x25f469740c785aa 0x14003849b1912 0x11845548dc3011e 0x19e433a859b08ee)))) (q (q (q (w 0x23e2698c250292 0x32e6e1838d0a55 0x1cdc0f983dd1e11 0x3c640bf411d92aa) (w 0x357c0d4811d0ea6 0x2dc5cb881101b2 0x11d45958a6107e6 0xca475f8b430196)) (q (w 0x10e4063808f05b2 0x134c25684ab067e 0x1540a4814700a6 0x27c2029c0b50c2a) (w 0x1fe440982fd02d2 0x2dc4088f19103e 0x2d6c5a186710c12 0x118423a84771656))) (q (q (w 0x51c5ba80bb08c6 0x35c05a861500aa 0x172406c408f80a6 0xa242b4815d0652) (w 0x1a2c5a18f110cf2 0x1dcc612835d0b36 0x2d430a8b0f0952 0x2062063c0511032)) (q (w 0x7a4063811d89a6 0x79c09640c780a2 0x1854604902502fa 0x8f405b82d5016a) (w 0x4b426984a8825b 0x3024812817d06ba 0x36b47a480b705aa 0x18540638811047a))))) (q (q (q (q (w 0x31e0478053016a 0x2dc065848116b5 0x2de02a8a61047a 0x5741948d0f01b1) (w 0xcf4062876b0cea 0x1ec1f68c37074e 0x2dc24a80e7000e 0x14c0a48b0f0ee6)) (q (w 0x1540a38da1011e 0x10645308c230ace 0x206405a8615018e 0x206c028811d00a2) (w 0x26a4299405180aa 0x3f9c1448ebe80a7 0x146c27840559686 0x13042638724811f))) (q (q (w 0x31614482dc816f 0x31e1c481b30c51 0x44a065c92709ed 0x1fa206cc41302ca) (w 0x1fa208ec2af0412 0xc72096c2090436 0x47618f8f2b023a 0x5961688dfd0ce9)) (q (w 0x155a0bfc07107dd 0x99c77441e79f3a 0xa2607189ae8403 0x313214fc0e519c1) (w 0xb7633c86750b4a 0xd1e1fa85030a25 0x8ac0f28e710c1d 0x26412b435b9486)))) (q (q (q (w 0xd8e69b85ac86bb 0xe8e1688dfd1d25 0xe96001800701d1 0x2be23480af13e9) (w 0x68a212c18d03d9 0x2742231cb5703c2 0x178448c40cb8196 0x10962128f5288d3)) (q (w 0x55415882ed0635 0x59c0d581b10d66 0x25940f881ef02c2 0x2f1401144958e36) (w 0x1c6c3e08bfa898f 0x1a7c17985470396 0x140e4b7858289e3 0x151a293c007174d))) (q (q (w 0xdfc015452b8e36 0xdfe0d9859c8057 0xf8a299c3031e55 0x17c02643e38772) (w 0x5f42c3405f87da 0x152e20c84628a93 0x18762cd8d0b1685 0x257c08d80ef093d)) (q (w 0x26143ab87510da2 0x185438e40ef8be6 0x18a60f888108237 0x20ea341ce3302b9) (w 0x21fc440888506ca 0x1ad677681c686cb 0xa1455e81d702b9 0x2d5c5a346d18cea))))))))) (q (q (q (q (q (q (q (q (w 0x1cd620a8a23067a 0x155a39dc1ff1021 0x1e0424f47438296 0x1d4606e88328e8f) (w 0x1e120eccce503b1 0x98414d475384c2 0x1dae48e88108eaf 0x2fb23bece090ce1)) (q (w 0x169c0ae477f8396 0x156c130883c8f0b 0x188e410861f0c46 0xc723c4c43f093d) (w 0x2b34402431d8a56 0x212a3c8c75b1096 0x5aa3cdcd2b1c4e 0x1e8e62880210006))) (q (q (w 0x133a3d2c13b0e15 0x1e3a3d8c6210f42 0x21123d9c6010396 0x26ec32f47b59fe2) (w 0x8c232fc5930efe 0x1d2424f4231837a 0x1ee6281868e8f6f 0x1dfa3ddc52b0239)) (q (w 0x33f42c147bf8432 0x5cc707807c8f8b 0x1cdc2c947c9936a 0x1f5620e860e8f97) (w 0x13ea3ebcaa10b25 0x108441047db8a0a 0x205c40e88231036 0xa1466b44218ff2)))) (q (q (q (w 0x1fae16c8ff68fd3 0x31633880c50cf1 0x1ee62e9869b0f71 0x9b6101826d03fd) (w 0x20362b988d10b25 0x13ba414c40b0a25 0xafc2a244ef8a0e 0x20ee0e587ae9063)) (q (w 0xf823ebc3890fad 0x1a6441348598a0a 0x21c6281869290cb 0x164a43dc3bb07d1) (w 0x3e440f9488d92aa 0x1f2c3b641f383e2 0x1c443d786a48edb 0x224e0cf8ffc8d4b))) (q (q (w 0x226e34e851107c1 0x1a5a277c10309dd 0x1dd41ac489d8452 0x21c2450c3430eeb) (w 0x18fc319487185e6 0xfbc1b88c628c67 0x2acc3ad437187da 0x1d4e21f87529147)) (q (w 0x229e59584d30ec5 0xa2454c5b505cd 0xfbc0cc80910026 0x155c33c83830b0a) (w 0x4e26c85a10696 0x22843bb84b114b9 0xa61a1855b099e 0x2022048c75b0b05))))) (q (q (q (q (w 0x1dfc40a43838a16 0x22340f848ad8eb6 0x167245dc15f111b 0x3b9c0f7459d84c2) (w 0x1a6c1ac48bd92ca 0xdde1bb84369183 0x564461c37d0b59 0x1cd2463c8e70ce6)) (q (w 0x11c432547358bbe 0x1f0417988710d1e 0x6cc36a464b8396 0x10b6568842c9193) (w 0x3e721f1c04507c5 0x19f427148cb9056 0x235634b881491a7 0x1a323d8c55b0f61))) (q (q (w 0x35943ef48d787f6 0x26ac43f48dd9046 0x205c5dc882291c7 0xa444048f19042) (w 0x3f12014c88510ce 0x219e6798b7b028a 0x23d641183cb0bf9 0x126247bcc1701d1)) (q (w 0x26e247cc8a1133e 0x220a47fc3ef0a9e 0x11dc23049019c86 0x208a482cc9d0cea) (w 0x3b5c33a490b8dd6 0x243e6ed881c921b 0xe0446a491187c2 0xe842b448d580e2)))) (q (q (q (w 0x242489ca2914ee 0x209440f89a91dca 0x245e252835e922b 0x118a1e2c3c507d5) (w 0xffc1ee49239ef2 0xb443278e9287bb 0x193c2718bf8925f 0x138a49ac2d104d2)) (q (w 0x8ec19949378cd2 0x12724a0c1491273 0x251625d894381ba 0x254e0898ca91691) (w 0x21824abca8b0cf1 0x3b6447f48618006 0x2cc56d86da92b3 0x7e411d8959098e))) (q (q (w 0x2576011801d02fa 0x39e44fe862b0f19 0x8c16a82ab054e 0x5740b98d088c57) (w 0x1f046ac882092c7 0x3b8440c49678396 0x18f44b3882292d3 0x258c0eb81ff1cea)) (q (w 0x19ec33e8565126a 0xb5419682eb04ee 0xa2c47349678046 0xcb44b390251cea) (w 0x259e01182d504ee 0x1b6c2638d5b11c1 0x25747008c6692ef 0x25dc7748959098e)))))) (q (q (q (q (q (w 0x239c145865318c2 0x5f473a81f503f2 0x8c16a801d0546 0x25624aec2350476) (w 0x3a524bbc8ff003e 0x31840b28977002e 0x37a48128e110172 0x8ec01182d512ba)) (q (w 0x39d4327897492bb 0x8bc4ae8a551bd2 0x18ac40b8967046a 0x131a315c02305aa) (w 0xe5c1f8857d12b2 0xe5e00e8009067a 0xee61f883b907dd 0x131c26d81470811))) (q (q (w 0xe5c07183b90afa 0x19343138c19067a 0xe5e33e867b0046 0x2d6c339857b09c5) (w 0x8c16a867d072e 0x23fa1cbc2a31022 0xb545ad86730afa 0x1dd440c44098046)) (q (w 0x11f447f905f067e 0x208a23ec0d70962 0x138e0e5878f0c02 0x15f41f788ff87e6) (w 0x102423e84c70b12 0x5740ee824118c2 0xb54104836d032e 0x39fa23ec2a30046)))) (q (q (q (w 0x1e3c41186010436 0xfcc19988110396 0x131c2c4857d07de 0x8c16a881100c6) (w 0x10241cb8654898f 0xccc263814909ae 0x207401182d508fa 0xc3a1cbc81100c6)) (q (w 0xe5c597815706f6 0xb5423e8333065a 0xa8c40880630046 0x1c7c20485da86f7) (w 0xe5e0ac802305aa 0x15f41f783f30f65 0x25843f482090b12 0x18c032802318c2))) (q (q (w 0x3ed41b88f6e80cb 0x19444181490836 0xdec0ac8185072e 0x19600e881100c6) (w 0x220c41688c91101 0xc3c33d81471022 0x2cbc199815711ce 0x18c16a905d15f2)) (q (w 0xa8c00e815f1022 0x252c6e88b5486f7 0x207476b890d074a 0xb5403d8007008a) (w 0xa2c1bd4397803a 0xb541cb905d1b66 0xdee151881100c6 0xe5e604809318c1))))) (q (q (q (q (w 0x102604280631cfd 0xfa463185551039 0x15f42048961012e 0xa2c3f48b5b06fa) (w 0x20440318159030a 0x1941bd8397003a 0x7740ae40978046 0x10246fa833308fb)) (q (w 0x1941bd8397012e 0x196408802305aa 0xccc81281dd14a9 0x37a416a8df518c2) (w 0x20721bdce7f012f 0x7c470439780c6 0x2d6c48684d71cde 0xb541cb84099366))) (q (q (w 0x1940118de90172 0xb5420440659022 0x2082204c0b90046 0x3c7c373893f1f72) (w 0x1c7e0a48ee7098f 0x1c7c199819708f9 0x11f612c815f05d6 0x51c3fc82fd098d)) (q (w 0x131e6048c610412 0x2044263827f08f9 0xa9c12c82ab02be 0x11f6032802305aa) (w 0x16242be88ff1319 0x41140c088111dce 0x11f4153867b0f1a 0x8c16a80650556)))) (q (q (q (w 0x106c5a8898e898f 0x16842be84c70292 0x11f433d878d208a 0xb5403282a70556) (w 0x2044031881d0046 0x11f633d8e1080cb 0x1963158065102d 0x3e0c3f58db11bd1)) (q (w 0x1a6c41144c784d2 0x2072032c0650c57 0x3184028871f8d3a 0xcb2416c0651f82) (w 0x57412188a32062 0x20b603282d5105a 0x228e1678fc1065d 0x2072416c82d10c9))) (q (q (w 0xb546f482ab0812 0x1026416802300c6 0x3a6474986091d9d 0xa8c13382690506) (w 0x12944c6426785aa 0x31ba416ca2301d2 0x1c03d83ed0b82 0x194c5118b57105a)) (q (w 0x14c400e868b1d26 0x93413382a706da 0x3a4c597426785aa 0x99c604827f0516) (w 0x103c3d1426785aa 0x183c737867b0cfa 0x3f4c0f28c511e42 0xb54604815d1876))))))) (q (q (q (q (q (q (w 0x8a133c2671c2a 0x102413387a390ca 0x29d2133c0651022 0x8a204c18513e6) (w 0x19ec711482d9316 0x24ac0a3882d0ee6 0x194133825d0492 0x1a644314267902e)) (q (w 0xccc04f8e148ee7 0x27e16a892b18c2 0x1f4c27a89b714c1 0x5f42f08aa50b5e) (w 0x3bcc4d1860f0dea 0xb4c0ae82d50832 0x8c4c5823d059e 0x3a340a6402385aa))) (q (q (w 0x16945ad89171b8a 0xa2c182817b054e 0x25f47e08f890fd2 0x8f401182770666) (w 0x8ac81742cf905a 0xccc4be82cf02ba 0x258a167c23d0046 0x5640ab817308fa)) (q (w 0xb3e11e8023059e 0xce44db83731cb1 0x3bcc2ef8e550b5e 0x1a02169c4190c1e) (w 0x22dc0db8b5b126e 0x3e2414582d30aca 0x183c0f2825d02ba 0xb3c20c8ef3028e)))) (q (q (q (w 0x8c4be833304ee 0x194133823d102e 0x288c38a88008047 0x1961a98b55089e) (w 0x1f943ee84bb0bdd 0x1aec41041b78fda 0x1ec4429425d9046 0x99e3ad884f109a)) (q (w 0x1842167c4b909f5 0x5fc4c642d38b4e 0x5de0bb840888fb 0x1d6a2f0c33b184d) (w 0x104c009405180a2 0x17be34f8c028027 0x20a2340cb970eb5 0x1a743ed46f58d4e))) (q (q (w 0x1a8e35186e48f63 0x14ca17cc50b05f1 0x2e7c59145338d52 0x30606084aa8dcb) (w 0x11f23e9c69f192d 0x1a74382447d8006 0x5635080148e0b 0x10b208ec6a90239)) (q (w 0x9a4469442d8672 0x17e635585f88d53 0xe6a2c8c59115c9 0x19bc49b439b8d36) (w 0x9609880248d57 0x14da098c75b11a9 0x1d6c18f43138626 0x1a040ea45378622))))) (q (q (q (q (w 0x1a0632c86a283ab 0x1caa350c6a10ded 0x56c39946a38eb6 0x30605c80c082b7) (w 0x21c2319c6990c65 0x1a9c398469f8d3e 0x10b619d842c8d4f 0x1642354c64f0d51)) (q (w 0x8d43e4459186a6 0x1cae2cd8c428def 0x21744448e0b06e9 0x1cc61de83a686eb) (w 0x12a2399ca411025 0xbec4f2462d8c5a 0x1f6e0a385528f93 0x1fda3eec69910f9))) (q (q (w 0x290c19847e58d32 0x79468c47ed845e 0x1a6440747f783c6 0x202a407c7dd0206) (w 0x1f0c24c480b8d36 0x164c1e989bc9053 0x82431588190eea 0xa9c06b80230b12)) (q (w 0x1fa426984b104fe 0x7740ae828b16b6 0x1e8c63082d50666 0xa2c73a8811111a) (w 0x7740ae88a302be 0xb54199820918c2 0x20a21e9c62b0f46 0xd141a087490362)))) (q (q (q (w 0xea43ba83590daa 0xf4c44b833d10da 0x135c2bd88110d52 0xdf406b84b109a6) (w 0xa9c5ad8db31cea 0x9fc14587e902be 0x18ac011815d1146 0xb5419981dd0412)) (q (w 0x222a1a0c7a318c2 0x12621a2c86d1142 0x1cdc3a483db09d2 0x21d432883590c6e) (w 0x13c1ff88890cfe 0xbac45087ef00ce 0x8c3d184b118c2 0x37dc4088df51032))) (q (q (w 0x18bc59d834504b2 0x369c6f481a10ce6 0xccc0cb82ab01ae 0xf6425884d305aa) (w 0x8c31587a30682 0x207c45088188683 0x12c4011862b068b 0x1e321e9c7a309a6)) (q (w 0x35c15382ab2076 0xf4e3d182d507a6 0x684274c30f1811 0x16b4263863782ae) (w 0xf3c6fc83790166 0x1e8c16a86790046 0x18de31b87a28d53 0x18dc2d6867d1b41)))))) (q (q (q (q (q (w 0x1e8c16a8679098e 0x5240a386a90aa2 0x207a31bc3d30682 0x164c0af88d11cba) (w 0x8c31588e702ca 0x1e8c16a86790b12 0x368231bc3d30c6e 0x2cac4538e0909e6)) (q (w 0xb5433c83cf1032 0x51c1e986a90c6e 0x8c3d183410292 0x26042cf8e8a87a7) (w 0x72c2c187c1127e 0x1fe4315867b104a 0x1a344104637828e 0x1e8c16a812d0c6e))) (q (q (w 0x208c1ff83d30682 0x1724656412d8046 0x39fa1e9c73d0b0e 0x4b61a0853b025a) (w 0x4b41a0c3971021 0x25c0a943978c56 0xd063158340812f 0x278c737801f07a5)) (q (w 0xb540be8eeb13fa 0x231c0b2401f8f46 0x19ec6d689751366 0xaac05c8397003e) (w 0xf4e3d182d51bd2 0xa0c0b288c30ce5 0x7c16a88e707a2 0xf463d18de9072e)))) (q (q (q (w 0xf4c4ba8d6f1811 0xf4426382d51cde 0x243d18397003e 0xb546f482ab0172) (w 0x19f421040b98f46 0x4bc4b18b4b0456 0x7e460483330516 0x2e46d98023079e)) (q (w 0xe5c096801f05aa 0x174c2d8422b8f46 0x8bc5218c0887a3 0x5cc3d184c702ba) (w 0x8ac1cb801f0172 0x1a341ba886a8457 0x21fa1bac3cf0fce 0x3ba441183750052))) (q (q (w 0x4bc104823b0012 0xa9c630832d01ae 0x8ac5a5878d0516 0xb546d980230c56) (w 0x5ec3d1812d003e 0xf82014c3970172 0x1f9c097822b9bb6 0x18ac33f8c61103a)) (q (w 0x239c145832d0476 0x2e46d980290cf6 0x1e8c16a812d003e 0x7e01183cf072e) (w 0x3922014c9810b3d 0x207205cc5e31136 0x162476a4375825a 0xf4e3d186070bc6))))) (q (q (q (q (w 0x34d2115c62b0455 0x18ac411822b07a6 0x8c1e783750fce 0xdd614588ee8457) (w 0x7c0378db302e6 0x1e8c16a823b1812 0x6ec18741738456 0x50c0b98fc103fa)) (q (w 0x8ec0378c090666 0x8ac00f87a305aa 0x2141bd87a282e7 0x55c80e84e883fb) (w 0x7f40c28af902b2 0x8ac0b9881100c6 0x7c001862b0f46 0x7e40cb837482e7))) (q (q (w 0x25c0018db315f2 0x5cc0978c610666 0x7c09687a305aa 0x20746528822812f) (w 0x23dc01c83cd0a02 0x15a42df85c7153e 0x4bc20085890b0e 0x318421981650ce6)) (q (w 0x8ec4ba89b314aa 0x5e4104822f1326 0x37a4155839704ee 0x1e8c16a8023079e) (w 0x7c0038003025a 0x5f41a0401f812e 0x7e096801f012e 0x18a04bcfd30e55)))) (q (q (q (w 0x2f72031c81d0d3a 0x14c4345892f0802 0x8c1e782a706da 0x9240ae87a305aa) (w 0x25f2096c01f0486 0x204411e833306b6 0x7c3d182d500c6 0x18c4b4881082e7)) (q (w 0x5e63d182d5054e 0x1a7447c8dd30d25 0x17b433d867f137e 0x5e424484db0676) (w 0x1bc04a860f0ba2 0x2d6c06b84b1029a 0x1fa414582a70b4a 0x9dc011830f1f12))) (q (q (w 0x8f4199897d05d6 0x1e8c16a80631022 0x1be0b9801f103a 0x2f9418286f702b9) (w 0x8c1e78e6f00de 0x7c031881112fa 0x1be0b987a305aa 0xf460b84230141)) (q (w 0x26fc1d74095874a 0x53404a81c70cfe 0xa9c5ad84b10056 0x1a747c483050516) (w 0x80c4da817b02ba 0x25f40b9806f040a 0x204411e8333025e 0x1e8c16a801f00c6)))))))) (q (q (q (q (q (q (w 0x19345ad402b903a 0x794307854f1552 0xac7c4826f02ba 0x7c11e833312fa) (w 0xb72031c7a305aa 0x229c5a6806f883e 0x18c1538ed701d2 0x9dc37b807d000e)) (q (w 0xf3c11e89411e92 0x39bc015801f0046 0x111a031c7a305aa 0x27c3d1407d8292) (w 0x398c0964095803e 0x1e8c16a836d0a62 0x27e00f823d0056 0x59425884d30689))) (q (q (w 0x8c06b82a30746 0x90c0ae87a300a2 0x7c01580950492 0x22ec155409f813e) (w 0x8f44088d5f013e 0x1f401183cf0412 0x2543d1805105aa 0x33fa011c01f0056)) (q (w 0x30240eb801f00c6 0x208203ec7a30046 0x206c36087f91a4a 0x19ec40880510a8e) (w 0xb5450f807d1462 0x302413f8147061e 0x7c01580950046 0x1f4518867d0f46)))) (q (q (q (w 0x51c18782d5143e 0x2540118c0904fe 0x3f4c3d1801f0056 0x51c00f827f061e) (w 0x8c604802b012a 0x153c308409f8f46 0xac04a801f178a 0x71a050c7a30046)) (q (w 0x24342a780071a1e 0x18c145820316b6 0x2842d38c5102ba 0x30240158095003e) (w 0xa9c152801d0046 0x763d182d5013e 0x740ab807d165d 0x8c604809f012e))) (q (q (w 0x763d182d5003e 0x21fc44288e31019 0x8e00e8812803f 0x339c40e402b902a) (w 0x65c18640639036 0x24a440a407d8306 0x6f413640959036 0x207c7668826813f)) (q (w 0x4b678c86e28143 0x17ba0a6c83b0141 0x8a43ef41738576 0x60e40a81799046) (w 0x244440e4095812a 0x209c26486a6830b 0x4f609e85e2832f 0x127a0fec5cd040d))))) (q (q (q (q (w 0x1542115c29b0d7e 0x187468580131986 0xa8e2cd84190bc2 0x159c312825912d5) (w 0x331a16ac6150ab2 0x2112186c47b1056 0x12ba1a0c85107f6 0x8e4169434588f6)) (q (w 0xd6e417869685a7 0x13ec27b83f71e8d 0xcc0e681b886db 0x209a0dcc2e505c6) (w 0x1c5463d41cd8596 0x22821bac3491446 0xdee40c8781097e 0xe5e7d8842710cd))) (q (q (w 0x106c6d5842b0859 0xf365bd8e2b150a 0xa941dd866f14c1 0x15cc19f815f07d2) (w 0x156c2c988d10ae2 0xf4e00e875b0b12 0x33d45568dbd0295 0x209433e86ab126a)) (q (w 0x1594410881f07a6 0x139429743d3803a 0xf4c5458cf50ff2 0xf4e104801d102a) (w 0x31bc21c86690c75 0x1e0440c8b230932 0x19ec2b284b109a6 0x3c6417e88a887ef)))) (q (q (q (w 0x154467a85010ff2 0xae41ea88148803 0x9643de82970ff2 0x100426983f70f02) (w 0x24fc4c087491262 0x133c410881b0f82 0x19f40e5858306b2 0x204c41280b50cf6)) (q (w 0x2d1c029881a87ef 0x134c3c187811032 0x14e30a881f0962 0x204411e852f1029) (w 0xfb410480610dae 0xe343fc812f00a2 0x154467a8aad0776 0x14a1c6c337103e))) (q (q (w 0xfdc409838d12a2 0x321c1fb4053866e 0xbf423f438d904a 0x2a443fc881b1e32) (w 0x18546128cf507ef 0x15444908051071a 0x14e40980531516 0x31bc3ce825907a5)) (q (w 0x2cac76588190ec2 0x27ec4108cf319ea 0x14c00e881f0122 0x2e6c297438d9036) (w 0xe343fc850b0606 0x2444b788150eb6 0x206c0978053003a 0x92e3c1824a871b)))))) (q (q (q (w 0x24842aa84d30921 0xe36125838d083f 0x96438887031f71 0x36bc1e9831f1022) (w 0x2084307860b0412 0x24d420f812f0eb6 0x2094179824b0aca 0x14c00e8815071a)) (q (w 0x29ec1e4867487a7 0x305423a80f90902 0x57459584d30bca 0xf4c0908e230ec2) (w 0x4bc1c68825126a 0x20542b2824b083e 0x31da029c053003a 0x1e0424e40f9866e))) (q (q (w 0x20446d781f90746 0x1c4445c874111f6 0x18440c82091856 0x743c087748243) (w 0x14419f8121102a 0xfb42588819025e 0x29845958555154a 0x2d5c2318ad318de)) (q (w 0x3e402981a30b36 0x386c15640539042 0x29409785690c4e 0x2b4c2a88b2b0aaa) (w 0x166c5ab84630412 0x52c0530346 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,216055242899462),(8,10847144907794660253719),(9,1121523315909451977),(10,544997684231667760),(13,8560262142083443318919),(14,1581239),(15,599233709661082659456545456166),(17,1581110),(18,5679292591859628314865799461519377),(19,886437913989574825051809439842),(20,126044537634521770179125277),(21,524342),(22,1089998118584770729),(29,1094496220117393614),(39,508965587066937361),(40,1121528813467213953),(41,9187564044875514642639),(42,9187568552323835429075),(43,85771571175457),(44,39881586462532301639803199974695633034),(46,94908720547991817959211050),(47,40047192331988312521137636160897663115),(49,136354476015648),(50,73451135912682525975765131),(55,75264524615082871705182392),(62,72846414748439485005226118),(63,9187573055923462799541),(64,14362787991),(65,1035947771532460059),(69,14020034461607198728221),(71,8929264586899236511901),(72,3408064),(74,72543592822064187649425440),(75,9187564043223831085232),(79,71032878224385271357874344),(80,113648177664733993184927800),(81,53198934889708114599313542),(82,9187564044875917435088),(85,66801232157986431163744398),(86,70730683838633239379574991),(87,28110587807869520008265734),(88,1360215742003675150),(89,75264561576132710451806408),(90,1121528813466951794),(91,224306882355276),(92,7895909095464812281888),(94,1630365194696343594),(95,1396179110161997846),(96,118761685672083),(98,9187523502581048852648),(99,32342123342444149682331662),(100,75264524655623515695136942),(101,2596388616234354981376979225542673),(102,1666395641519816759),(103,91282533384968189174480943),(105,4362469408),(108,75264487721597473333584079),(117,13577312604388663763017),(118,1540284404713799735),(119,19109518646423085938768370904617689114),(123,8597218666330316988586),(127,14361747479),(131,222657211752454),(135,7261672156419722481872720093634607),(136,1121528811319795872),(137,123709286916303),(138,14631002247),(140,8302021239699354034383),(141,1121523865396904051),(142,96722588789153246367678496),(143,75264561576132710787383496),(147,554663635604325655115828723856),(150,702631916721373226),(152,594273787852341404482637520928),(155,1572925),(156,123158188490785),(158,576514084523606033),(166,9150620958850762547256),(168,584378731421040985658298343599),(169,15033565217),(170,222104838832168),(173,9187568552323835166893),(177,1445719259778662482),(178,1121515066753458342),(181,70730204160229230425260170),(184,8670983143871089336523),(185,1441218405574565920),(187,69520909405721580577022087),(188,131951059542065),(191,936862535235281035),(193,131954281414705),(194,1008926171889008672),(203,1116954836505059360),(206,940945658153457405329261953104),(209,1121528813870252208),(211,972895731106586825),(214,990912320115400731),(218,1693419988130209847),(219,67706930150784250797228048),(220,777458383419282103826628591656),(223,75264561576121164908560528),(225,9150454355355390705820),(228,128654538793103),(229,3383424),(230,16643530809),(231,1842005786189193256),(233,7707632597100673135379230344486984),(234,131953811882113),(236,136352328237113),(243,8892344074954157195424),(249,91282754871981364071415822),(251,1089972277175771305),(254,1058457524607697038),(256,968375087236817043),(262,1441187618913452064),(265,544998782937743389),(275,508965587939713103),(277,26297162157928486757777430),(280,1058442131310518414),(283,824254950418817166),(290,1085497266527543328),(293,616566985831266862540575596744),(296,129199126544416),(297,1080969475564880016),(298,8634112159971199967296),(302,1657456619971805232),(303,1396146123604934675),(306,100065692762255),(307,73148646198845036336513074),(310,8486322025807343861928),(314,777460801270943853281802534952),(315,1040432681274704047),(324,972895731307700371),(335,972895730905047175),(337,9187564045425673248975),(346,1842038771873669164),(350,869290946961080477),(354,136351656189984),(358,50032745463837),(359,106390195037559124419862560),(361,1121528812326477993),(362,111834013960417611940257874),(366,9187564034978970435768),(368,4722830383870988599310),(372,8892384600201830457510),(380,481935193209651229),(383,224854490456104),(384,297140974715081595626671513649),(389,12886450332),(390,1085495068377948360),(393,63140195989465449921024832864002646063),(398,576496490458316832),(401,9187564045424129376432),(410,34457559077345613054541842),(416,8855365002463449587776),(418,9187559539076595622088),(419,106390194929469433955590176),(422,131955220553809),(423,8634058124473125273682),(424,8929206034605582499975),(428,3506304),(429,72541969292404120854429728),(430,72543260780689007853240461),(433,8855486620552029077654),(434,40213893525861084278548049282317353007),(438,123323420685034151867965472),(440,995414828620832910),(442,8892299034010014261387),(443,8855446081008154804368),(445,7896026189056734715983),(447,576519579531337754),(448,1080969473349263407),(449,1053928081825964123),(455,8966158069548157690003),(459,1121520013012082833),(460,9187347838004714799261),(461,124526480584157326849310800),(465,9187564043223428407462),(466,14362534027),(469,614088989948012807706455433376),(470,1630361895557636173),(471,576514084792107040),(473,4722803382066446860314),(474,1121528812863414441),(476,113813212414094),(482,7637875395503328444557),(483,1013428676904624273),(485,16108044397),(486,1013428124397052049),(488,4169446099150170226717),(490,1121520016233603229),(491,12322906976431257542726),(492,1121515067424448672),(493,1504246261309063182),(494,12322933991431280402446),(495,1504245711217672206),(496,576514084792041504),(497,119860794843279),(507,68010231715009166670979127),(512,63145348291000722159399955164761514075),(513,10470162465),(516,8486439136440018600103),(520,1085496168560468137),(522,1121528814205788361),(523,172636010537010),(530,6125540257300004097690147737665578),(532,1080992568462647392),(535,14631010331),(538,1121502421832769696),(544,13355951674953587875887),(548,13355951674954057736271),(549,1085468127255666827),(553,15033958433),(561,1121528813870252205),(562,8634125661978016186537),(564,9187564045425672847533),(565,96768767647783),(567,1094492919300546707),(574,936862535235518603),(575,576523978249003034),(579,96768164479022),(581,1008912432020971553),(583,12886179873),(584,579425459774628592790428836040),(585,70376529559612),(586,1072094762045691440149412593678),(587,1540279456911474758),(588,1540279456911474710),(589,69521389070625237620080840),(590,1540279456911376406),(591,1540278906820018198),(609,9150666050926625685601),(610,12987052816778052313120),(615,3440768),(622,576511335945879578),(623,128657490829387),(625,1080934286293073968),(629,1558296054712647754),(630,1558296054712647706),(631,1558298803491651613),(632,544997683493404737),(635,12987084341976047943712),(637,12987084341976316444704),(641,3121280),(646,68009751991583458383241356),(649,12987084341976316379168),(650,100949475365906288218857486),(654,121510733349021),(655,75264524642039040540418080),(658,1020099166546597742856454406176),(659,96768768565387),(660,12987016787981636993041),(661,2629760),(662,63778184716348),(665,11806425149669288181789),(666,12765628834750780792858),(667,1441187618913386528),(668,29319845722916825407553568),(670,1085481323207401670),(671,66528171720760),(672,576491542320398358),(673,576527278595825714),(674,576527280542253112),(675,3539072),(676,1040455772025577647),(677,9187564043226247192749),(688,4206335084795594637352),(705,3408000),(712,4929219814729685833611690047226006),(713,3473536),(716,8154433776310325674119),(718,576523977913352218),(719,114860719424489438063583261),(724,576520132038836253),(730,7708172342584394489531290641326106),(738,8855495627750747005067),(746,1089987120582672534),(748,4169455099202062680104),(749,72542670448848202592682128),(750,33853944816841031007174696),(753,576514084523606048),(755,4362485802),(757,1080994218401956011),(759,175926222979104),(761,1558296054712647709),(764,36574175444400737622622240),(771,62129588469840),(779,4722884455657577693222),(785,111834272426507672369389650),(788,1360182748199043086),(789,1966209),(790,9039999095636198351046),(792,69519986919880963575038067),(793,66528171884636),(794,66528171753532),(796,1585333595798208592),(803,508965587066945553),(805,112434824131138017588420660),(808,3473521),(811,136355885252793),(815,316949224232465717916732882976),(818,576519580202450991),(827,1121530463204868153),(832,126456119107681),(833,8892389088408227872910),(838,62129588273200),(840,71335294317884045920936076),(842,62126769430560),(843,576496490458251296),(847,7248511041),(848,544997684231733304),(849,73148646198845033249505318),(850,124528251687765581851271200),(851,508960090113040416),(854,213856219643910),(855,8486466158039661658246),(856,213308745809960),(857,222652312666118),(858,1053956675906928811),(859,224853617901608),(860,8634008572235994972295),(861,1657386792460615728),(862,4169446089803314757649),(864,3547451),(865,4722803382066648186909),(867,3514641),(868,3514649),(869,3186971),(870,4722884455657577725994),(871,113811198722191),(872,1121530462130905259),(873,216057524879400),(874,576487143736950822),(875,4722830383871055749134),(876,100065692762251),(877,576949579437753854169768378502),(878,162181455118376),(880,3350823),(881,70372771053594),(882,8486466158589753491595),(885,508942496047685664),(887,316946806048744545341571121166),(889,118211593576471),(890,12987016787981905428497),(893,576527279736946744),(896,3547447),(897,3383611),(898,53332219789341),(901,4722659247634904252433),(902,1711434386572542012),(903,175926222979120),(909,3547457),(910,1121529363693281496),(911,1835137),(912,3318091),(913,222656742391880),(914,224306009833544),(915,64685206127272410331078795),(916,5030639288877022623496438497558675),(918,53332421574688),(919,123155772473377),(920,1067481769178652810),(921,105565331071033),(922,75264524660117768534352077),(923,3481935),(924,3514703),(925,96768433111086),(927,130305953980587),(928,3383639),(929,8302007725050905723024),(930,2596433184796295188168745448374294),(931,12618536816798987862086),(932,3514711),(934,3383643),(935,284754017687187865070553219094),(936,864791189852258327),(937,34759975017706603634155542),(938,3514715),(939,1396179110094749718),(940,1824024375511933004),(941,1572993),(942,1013428677374484683),(944,4888640139939974774716667598012592),(945,69521536658088626178605256),(946,1121528812863496361),(947,599232500292500697545736077446),(948,113809252540462),(949,1044962122311065646),(950,38689574294820702671994959),(953,136353267327054),(954,576509136654090262),(955,3449191),(956,5050894460773731803735194545209366),(957,284758551638698843234070356047),(958,75264635318065312367788238),(959,576496490189815840),(960,14362787863),(961,75264524637605818181296335),(962,1121528814004240556),(963,3481963),(964,12618090910408099020822),(965,1085494518957662409),(968,96722330575292252660629536),(969,7674777880953391005831),(970,132504104607790),(971,40546383056588413700463806589280116874),(972,11142315362309238030383),(973,1008911880117420065),(975,72846267097939996992471174),(976,3449203),(978,576496490189807633),(980,297140974715045566830726447156),(982,74962293200719307437859016),(984,1585320401255989280),(985,576522881690370096),(986,9150512907648506642489),(987,1932092074401251350),(988,63779258589244),(989,69822218167598691608133664),(991,4722875425365424463904),(993,34759827421229969580310534),(994,576524531696025650),(996,1711438234930470957),(997,2744448),(999,508960090381549647),(1000,3383667),(1001,4243043901718992781334),(1002,1085497266461343889),(1003,4722852930459380867114),(1004,38689869442725882091987023),(1005,1013430876934512797),(1006,136354072633434),(1008,864786795631353905),(1010,136349106577424),(1013,1121529913448865973),(1014,869290946961080462),(1017,73148498539319109830754438),(1018,8486466157489234174016),(1019,72845455328593169156931729),(1024,1085484072322023622),(1029,131951865372700),(1031,1117012564825350171),(1045,14832836817),(1047,1080959577744744497),(1048,576527280542253111),(1051,9150593984536427307062),(1059,864776896872423488),(1068,576514084724932640),(1072,1035945575932190859),(1074,2031745),(1075,1121520015696437393),(1076,74962293200719305290145964),(1079,12766200854575686836250),(1081,1085487920612253835),(1085,995409880751382726),(1097,101716906614955),(1101,53331682918429),(1102,4722875425365692776465),(1103,113813011112078),(1104,4722830402015615115286),(1106,2941231),(1107,75264118786712700137881800),(1109,1117024664016519257),(1110,105556874756128),(1111,932357836364963985),(1112,1117019166458298457),(1113,3449209),(1114,3088705),(1115,74962293200719305290121384),(1116,3383599),(1118,15975961310911032279054),(1119,1360145914492403726),(1120,3506289),(1121,1080992019110371496),(1122,869295894897623197),(1125,132505983983792),(1126,1089971726882881671),(1127,131951059804241),(1128,3481959),(1131,508965588275159088),(1132,9187491979034602627275),(1133,9150666051479267770566),(1134,111230030490289986723242032),(1135,8670987647470515396778),(1137,8634112177563386011744),(1138,68010047283621420145582224),(1139,75264561576132708304085172),(1140,116562259992721),(1141,954876934080757899),(1142,11142297321521979711530),(1143,7121253956603356496011),(1144,13577884630817484636257),(1145,11806425149669892284448),(1146,13577884630812250144816),(1150,1360182752158547982),(1152,1080987070233444441),(1153,1085481323408703627),(1154,9187568539678109270162),(1155,208915330334773),(1156,132506722082992),(1157,1080899648723738656),(1158,75264635295529717749399686),(1159,15034171485),(1161,73148535450834849361936523),(1162,8929278100444950724658),(1164,1121528814205984944),(1165,1040449725315334286),(1166,1044962122311065775),(1167,16242204891),(1168,1085491219751624864),(1169,9187573055923462873261),(1170,3514721),(1171,2892097),(1174,1085491219751575712),(1175,9187573055923462529205),(1176,3449143),(1177,111225640025575111036100625),(1178,9187573047676252905653),(1180,869295894897623185),(1181,2892123),(1182,2842939),(1183,3416379),(1184,1013416031379906705),(1185,1540279456911376439),(1186,1540284404713701431),(1187,3099395317540793450536),(1188,1013431426891784399),(1189,1040449725382910154),(1190,15703859243),(1191,1080994216724144288),(1193,581901340000755290431814746247),(1194,3481903),(1195,1121523865665241272),(1197,4464630028177733255200),(1199,3449175),(1200,106115020226720),(1201,8633900484195738050732),(1202,3547439),(1205,1040432131183337622),(1206,132502963167313),(1207,3416445),(1208,1121530459983323305),(1209,9150593972441799458873),(1210,106114953126063),(1214,1085473625686343855),(1215,2213857014314992615446),(1216,3416411),(1217,2842967),(1218,34760011924706101771681818),(1226,1013423729370775712),(1228,1044962120432017583),(1229,1040432130981970062),(1231,8929260079443331440723),(1235,128650578813027),(1241,16443138194),(1245,3481969),(1247,123159933321309),(1249,1080987070167130256),(1253,1040445877024571527),(1255,136351858475181),(1257,8634058125027579117706),(1258,1085496168627437740),(1259,8892384587557446713513),(1260,4280058992004488953888),(1262,8486484158686758821927),(1265,98416425255046),(1275,1918659564040838266886),(1276,16643956851),(1277,3416435),(1278,1040432681274695830),(1280,8523413684433464967302),(1281,1630414672786972770),(1282,316932297315451575566866841614),(1284,3947873474142919671822),(1287,936862532081139847),(1289,1666398390298755122),(1292,67707557569739948162424879),(1295,1085473625417785500),(1296,1117021362126258219),(1297,132505379938511),(1300,1040455773166624934),(1303,1414193508939915290),(1305,1058466322848465038),(1306,96718788480624496352821280),(1308,69823804979453883109982342),(1311,31131758528153741401669642),(1314,96218677321870),(1315,13355929156955451023407),(1316,3416427),(1319,1103514963975757970),(1320,117661905379462),(1321,1085496166949920910),(1325,1040445877024596103),(1327,1013430327178813600),(1328,1085491220020134095),(1329,12322888959833724805134),(1332,13577312602188029632529),(1339,1040449725315760270),(1344,9150670557827942711496),(1345,134704738697416),(1346,123709622509772),(1347,968389382498336903),(1348,1085497267669557424),(1349,136904298930380),(1351,1121529363693240532),(1352,123709890977992),(1353,13872528070710125060152),(1356,9187577558973267247304),(1362,1085491219147604166),(1364,132506252378321),(1366,123709555318944),(1367,1117016417008984224),(1370,123709823721632),(1375,1013430876196315281),(1380,53332421525578),(1381,1121520016703504534),(1383,1441187618644819997),(1384,8855450584058294812829),(1385,130307833176236),(1386,1121523862913589427),(1387,1630365194696540234),(1388,132505110650929),(1389,9187568539678377894089),(1390,1085496168627806416),(1392,129206845071506),(1394,1040449725517127830),(1395,1558298803491651610),(1398,316941969902793790644325449754),(1399,12987016787981905813536),(1401,222657614946376),(1416,114363102478471),(1418,13651113095329869389879),(1420,932356183674699911),(1421,106113609965617),(1422,1085491219147604103),(1423,8486475169637500305608),(1426,109413756493959),(1427,1121523865061089449),(1428,75264635363109005894017224),(1429,1121520017039089872),(1430,123709823778905),(1431,8486331036855090659496),(1438,1040455772629557383),(1441,1121530463808970968),(1443,8671005660219488985293),(1444,71032878418060948539039944),(1445,75264561576132708304060583),(1446,75264118786712700272099528),(1448,123709354016928),(1450,1040450275608510671),(1452,11806425149669825175584),(1454,101167351906343),(1455,8486488679886492393677),(1458,8634058125577939419334),(1459,1085496168627699916),(1461,9187573055923462799573),(1463,38689795660247138023374880),(1467,3911169165215450349574),(1468,1013430326641533073),(1471,596758433233301074223644999712),(1472,127558852591655),(1474,32341865070008871216832552),(1480,106114684551229),(1483,136902151184556),(1492,1666466560019808338),(1493,1040450275608494287),(1495,123709823385681),(1496,1058470170803388525),(1503,114857140314786373384503353),(1509,118209782145162),(1512,1666456664415027250),(1514,1441187618040840209),(1517,1085473625686147217),(1519,9187573052624927908041),(1523,127008761258150),(1524,1040450275608019079),(1530,1441218408795873321),(1531,1085495067505197165),(1532,1121529912375042229),(1534,1085491220020125856),(1535,1089990971021205705),(1538,1666466566462398514),(1542,8560329705972183711912),(1543,1089971726278901906),(1544,136905572950073),(1545,136905574121529),(1546,9187564032779745624237),(1547,136903762043084),(1548,1121523315976560841),(1553,9187568552323835470040),(1554,1121529364297220297),(1556,8892398125844723564721),(1557,175926222913568),(1559,136905439715529),(1566,3579078226248617820192),(1568,1022601344229814078840305811543),(1569,9187564043773251289260),(1570,1044962122311327951),(1572,8486479672687237652682),(1573,1121515068766748853),(1575,32039633624114613744893962),(1580,1842034374364004401),(1582,7464543302034975121872213387386988),(1583,1040455771018895529),(1585,121510599155912),(1590,1094493471136735379),(1591,1085496168627699915),(1592,9187564043225576104141),(1594,1058460275534569670),(1596,9187564044874642219212),(1597,1085485721589465289),(1599,1085495067505270953),(1603,133606837706953),(1607,9187564043226314367183),(1609,10403111055),(1612,1630361895557480459),(1613,1044962121035997319),(1614,1089990971155439762),(1621,12618090910408166268950),(1622,1053938531213361290),(1623,111225898316026437949849648),(1627,995415928132460742),(1629,1121528812863561843),(1634,72543814313632103021019278),(1637,1121520016837714127),(1640,75264561490556619406639264),(1644,1711438234393477149),(1645,4464639049123836264488),(1646,111611974123661),(1647,116009685147786),(1652,968387729405624455),(1656,1747432393037717551),(1657,123709890822301),(1658,1013428677374443677),(1659,1441222253865246752),(1661,1058459725644292241),(1665,932356186829086859),(1667,8486322025257252274310),(1669,9187564045425740357849),(1670,1085463728604979342),(1672,74961702841851407526166688),(1673,1013430876330262673),(1674,106114483200145),(1675,106115557032093),(1677,1049465169229701254),(1678,932325396946477190),(1679,113809252556943),(1680,1040437628540108969),(1681,544755278406032920444406988938),(1684,1396179110161997862),(1686,977399330801049742),(1688,1794162),(1689,1044962121573064870),(1693,9187577545776375972001),(1694,1414194611739836458),(1695,73148498413213370851410063),(1699,8486511180284925698087),(1700,1121528813870399654),(1701,172627016982570),(1702,8302030247448095752349),(1703,1022436975872401546),(1704,9187491979584358441120),(1709,1035947225669755014),(1710,1121528814205796553),(1711,113259361722383),(1713,1558298803491717149),(1715,8043645160598039691296),(1722,1094503917571063974),(1723,128655277023401),(1724,65894427117316265315844242),(1725,788225053686874250),(1731,1085495068646342832),(1734,8301958174457740894356),(1739,1013429776415981724),(1741,8302016736649549185180),(1742,8486321992267675230262),(1745,1121502421899878560),(1749,123709286916241),(1751,132503232192687),(1754,6789226075725338370219),(1758,132503232192657),(1760,1085496168560730313),(1761,1085491220020134100),(1771,131957033476281),(1772,1630362445917470767),(1773,14630527069),(1774,10469777441),(1775,130304208887976),(1776,1013423729169260689),(1777,127557845844088),(1781,1117024664621293736),(1784,136354474958935),(1788,1080981022584717456),(1796,8597218685024632193230),(1799,96768768655499),(1802,1085473625149415592),(1803,132504104632497),(1804,1085491219280551951),(1805,1121530463204679852),(1806,1925234),(1807,128104850071694),(1808,8634058125027780444298),(1809,1121528814071316649),(1812,8302025744398761451680),(1813,1013428127618662560),(1815,123158188392481),(1816,1711429987989159996),(1819,4280058992004220321821),(1820,1121523863517569184),(1821,13208386729564038815782),(1822,9150454358654328373421),(1823,128106460790951),(1827,1067481766359851174),(1833,190771374735389),(1840,1058457524674879630),(1847,101167351849095),(1851,4746653365566915461945481910894726),(1852,75264635363083714307678358),(1853,16242204843),(1854,9150666051479267508390),(1855,106113677393936),(1856,869283246352506959),(1859,8855450582408893153424),(1860,933978),(1865,1121530463808970936),(1867,828762948898177171),(1869,869295894427861149),(1878,13355924648408021327914),(1880,1085473625417834557),(1886,74962256293718160435437736),(1890,1116992770998689846),(1904,7932924208295196156042),(1907,131951059410991),(1909,1040432681274720431),(1916,126457662332999),(1917,1990762),(1918,933994),(1920,7626485627525553365355790273511464),(1921,136901614297260),(1922,15705260147),(1929,544755279439118145865691332752),(1932,10469728283),(1937,1085495067438227601),(1939,869298093987987513),(1943,1085495066498539680),(1944,91282533493058971835424782),(1945,11806970155047147995184),(1947,869298093920878737),(1951,12987016787981838319633),(1952,828762948831068275),(1954,98967926202513),(1955,224306882388040),(1956,1121528813467541680),(1957,4464639043075850993704),(1958,74962256293718159898493070),(1960,7708226811946639649682388093968432),(1962,1914089222441812010),(1964,932341891634380939),(1966,824255500577259655),(1970,8892389113150192607367),(1971,75264524655624065786445995),(1975,1013428677307007121),(1977,1013428674152865937),(1978,1085491219751624797),(1982,8486515704233438339277),(1988,1085473625216540847),(1990,1013430876934668495),(1993,1121528813467697312),(1994,1747430194014388253),(1997,130306960687304),(2000,1121520017106231513),(2002,1396182408629633046),(2005,9187564039926302974112),(2006,1121520016233693344),(2007,9187491980133442781341),(2008,1121520016233332893),(2009,1360113478899441702),(2012,1414189110893363247),(2016,103916131229862),(2019,9187564039927443488925),(2024,66497856824778177679360139),(2025,1121528813870096557),(2026,932341341542989959),(2028,9187577550176570228920),(2031,316936528740341710701602275345),(2032,9150404794861318774800),(2035,1121528813870317752),(2037,9150598488137800417440),(2038,8634004053787322966044),(2041,13651108582384393183287),(2042,1085496168627544240),(2046,98967926169768),(2048,108203104088588605979025455),(2053,8854919084524400140302),(2057,8117553800061904306330),(2060,1116978477548707933),(2062,1121502421430018193),(2063,1085491220087267537),(2064,9664471073),(2068,56826155070416369027793036),(2070,68010194907120753219731610),(2081,8117553796212875042955),(2092,1040450275608486038),(2096,134706416214162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16243378b5d0ae9 0x205406982090c22 0x234406b8781003a 0x14477c85931142) (w 0x15542588819025e 0x207c40b85511656 0x1d5478c853481f3 0x206c3bd80b506b2)) (q (w 0x148c28c88190b12 0x2a2c26c84d3061a 0x140440f88171042 0x2a44200881a8243) (w 0x72c3e088210b4a 0x160c4c085470d82 0x3e4090855700a2 0x3e456e8053014a))) (q (q (w 0x18ea029c053014a 0x31b4135846f0cda 0x116c1c785650e52 0x2812052cc6d04d6) (w 0x1f7c0d982170276 0x1843678d1f1022 0x1a5a07cc3110eb6 0x2d4432412182f2)) (q (w 0x205417980f883f3 0x3e6410801d014a 0x20543fc848f159d 0x22c4b78090855b) (w 0x33cc3fc85011046 0x2c9c0ae408b902a 0x24bc2cd8923061a 0x22e00e8efb0116)))) (q (q (q (w 0xe362cd830d1845 0xc0c3ad848f0f75 0x33cc3fc801d102a 0x22e045838d1046) (w 0x1c6c40a82cb0559 0x2054181870d0f9a 0xb2c40a43c9803a 0x22e00e808b104e)) (q (w 0x1d6c045852b0559 0x16d2045ccf3003a 0x160c09687c11302 0x7e417e8f190396) (w 0x1fe4548881b0a02 0x4b677d861519e6 0x1a6c0e587c119b1 0x19ec09688230796))) (q (q (w 0x4b667987f90a02 0x3c642f9893d145d 0x98410942ad85fa 0x209401485828427) (w 0x2a4440d81cb0f82 0x208c34d85470d82 0xa667987f9025a 0xa41c68213104d)) (q (w 0x22c409812d104a 0x33cc3fc8a911036 0x18cc2e88a808053 0xa4280854d0117) (w 0x18d2109c825104e 0xf4e413833105d6 0x22c4088e190dad 0x84c1e98209047a))))) (q (q (q (q (w 0x2194014881f0a02 0x22e4098825104e 0x1fe440a848f1c6d 0x22c0a688228427) (w 0x33cc28082bf0426 0x27e443288270052 0x209c1e48813104a 0x209467987f90a02)) (q (w 0x140431e84928117 0x1fe440a83030eb6 0x312440b414d99e6 0x20ac63188190fb2) (w 0x2a4440d84b109a6 0x22c4128029103e 0x19d4157831c8427 0x22c0a6848f0426))) (q (q (w 0x7440a83030eb6 0x167a0a6ccf30ff2 0x151c3aa87c10d82 0x208c34d88c10396) (w 0x33cc3fc8a911036 0x33cc1fb4213904a 0xc0e0a68813104a 0xf2626989210ec5)) (q (w 0xf2440c843f0559 0x206c280830300a2 0xa467987f91522 0x534409808b104a) (w 0x53633d808b8426 0x84e2a6805380a6 0x106440b876d1df5 0xf2440c805307e6)))) (q (q (q (w 0x207c548881b0426 0x22c30a81f90052 0x84e78c886e80a7 0x14042c18981029a) (w 0x7e46798a911036 0x2a020a6c08b0c2a 0x53420c8b511f36 0x33620a6c0530052)) (q (w 0x7e467987f90a02 0x2a042e8808b0c2a 0x140c2a6802900a6 0x534045861503f2) (w 0x14e096808a8053 0x4b633c82af1159 0x213c41f8a351129 0x21346578854829b))) (q (q (w 0x127a0fcc75b10a2 0xab621f85f31306 0x1a92181c38907b5 0x6cc37143d3897e) (w 0x209477c878887b7 0x48440a43f79036 0x12fc41341218eb6 0x33c47d986b08803)) (q (w 0x97a20fc2b1056e 0x6342b9425f81be 0x15547174195832a 0xf0c0d14421825e) (w 0xcec39a44239232 0x10ce2088e14885b 0x1b5438882910e1d 0xbcc0d981cb0cca)))))) (q (q (q (q (q (w 0x11be6ce883e888f 0x151a23dc4b90bc5 0x10641c044938eb6 0x30a45b3449f8836) (w 0x2aa419b8d5d1b0e 0x19c432786790672 0x12be26c8c250b4a 0x114a09ec3fd0279)) (q (w 0x7440a44c7803a 0x16bc1be892089cb 0x27e405044e98b56 0x3ebc66585528a57) (w 0x572298cfb10a5f 0x1e40bd80031af6 0xbcc29c881c8a9b 0x22744804539937e))) (q (q (w 0x1d6c0db82f30a72 0xf1402d41b79032 0x4540db902919ba 0x2c940a78a330612) (w 0x15340cf8239046e 0x35ec00284e5003a 0x8141048003195a 0x16e263807902f6)) (q (w 0x16c1688ad50549 0x264091419f82f6 0x2cf446140998136 0x2641f585cb02ca) (w 0x8147ea801d04ae 0x2c947e0815900f2 0x5ec16882a50502 0x34347ec81268133)))) (q (q (q (w 0x3f046bd801d0132 0x45415282810506 0x5ec6568b251466 0xc02d82d100f2) (w 0x14e425d881c8133 0x2064272819f0132 0x28cc26382050412 0x32b402d82d1164a)) (q (w 0x16e03c800302f6 0x34a04cc3bb1621 0x183c1048dbd1c5e 0x2661e08098824f) (w 0x208a0cfc6951105 0x743ad877f0432 0xfcc3c941b79022 0x39bc00e875b0bc6))) (q (q (w 0x8de40e88190976 0x139411b82af036d 0x166c64d423780b6 0xa0e15785ee8503) (w 0x1d6c2a3871b09ca 0x1d2424c43bb803a 0x2cf433e891e878b 0x2fa42c883508a73)) (q (w 0x15360c080031796 0x2d9421b807307e1 0xc26d833b074e 0x153464d85a106ae) (w 0xd6a21bc2810a72 0x9a406a812b05d6 0x13943ad8e790552 0x26426b8539022a))))) (q (q (q (q (w 0x744ca814b025e 0x19a400282811bae 0x332c58883bf14b6 0x6046ba84371516) (w 0x272c00b8c9b06ae 0x6046ba84371996 0x1c6c61540d586ae 0x1d6c10c8b6e822b)) (q (w 0x20442728c9b0b12 0x153400e845300b6 0xa0441182810a72 0xa94317867486b7) (w 0xa9606a8b3d0302 0xd6e1ad83f31395 0xd6c030894d03dd 0xabc47987111172))) (q (q (w 0x35d42728219054a 0x16c40883570302 0xa0429c854d098e 0x2d92152c2811046) (w 0x1dfa04cc5510132 0x1642908553025e 0x1e40e48253105e 0xe9c33a83f1055e)) (q (w 0x106c089840d0c9a 0xa945fc815d0132 0x743ad8d7501aa 0x326c2d183570302) (w 0xa0429c800309ca 0x162441784e280b3 0x6f40b2815c8133 0x326c2d181811faa)))) (q (q (q (w 0x26459e80590ad2 0x743ad8ccb0836 0xfcc14084e51936 0x208c10c87b28133) (w 0xfcc04c805b1022 0x326c2c4801d0eb6 0xa0429c854d09ca 0x35608a85468133)) (q (w 0x114c02d88110432 0xa0429c854d09ca 0xa04411801d0eb6 0x2a2c4728b50822b) (w 0x45463a8a5b067a 0x168402c85690132 0x741ab8c9b167a 0x26600289b280b3))) (q (q (w 0xaa208ac1130f25 0x26408a80170032 0x6c47240198c9a 0x124200dc55700e6) (w 0x254c04cc0031c42 0x19b433585510036 0x7432681130032 0x31bc0db401980b2)) (q (w 0x4bc65682af0037 0x15540108b250cde 0x2641f78b110aa2 0xc272805912a6) (w 0x19bc00d40218226 0x2c443cb8421055e 0x13645a485650922 0xc2728059003a))))))) (q (q (q (q (q (q (w 0x1e403981130032 0x16940db401b8042 0x4bc0a582af19e6 0x19c42ab85510cea) (w 0x8403980790036 0x64272801d0226 0x2c7433d83a68037 0xce419d84d71532)) (q (w 0x6402c80030036 0x32b42e68b188033 0x1e40bd8fd5119a 0x3dd434f401b8006) (w 0x183c5a485d109ae 0x82424f8f490ec2 0x1c6c1798c2b1216 0x16400e875b0a8e))) (q (q (w 0x6400d881109ca 0x6e298848e8033 0x7400c8021825e 0x266269829e8033) (w 0x236458840198032 0x8247ae882e822b 0x1d6c247831e8297 0x60620d8b7905e6)) (q (w 0x45600c81150aa1 0x194c3bf82af11cd 0x154c54c812f0c9a 0x743ad8a8b067a) (w 0x6de4a4840d0826 0x146c1798057063d 0x1c6c0c081b7022a 0x16400c84e50a8e)))) (q (q (q (w 0x2c4202bc01d0eb6 0x2a2a08ac01909ea 0x6408a85511efa 0x20ba08ac09900b2) (w 0x45420d814b00f2 0x31e202bc4e500ae 0x1e0c5308f7d0a2e 0x26400c80571eca)) (q (w 0x5c507401980b2 0x169c20482ab00af 0x164588839d18de 0x131c1dd801900b6) (w 0x1cc409340798032 0xb5c2048c0f0cf6 0x139402c801d05a2 0x6402d8003000a))) (q (q (w 0x1e602b8b1100f2 0x15c03c81770555 0x15e00c805b00b2 0xe4c63a80f91939) (w 0x2a1c6748b11182e 0x15c14f80e506aa 0x305c14f4005800a 0x206202bc005081e)) (q (w 0x286406a40598976 0x16600e875b00b2 0x1642f18a1901a5 0x139402d8811098e) (w 0x1d6c00283f300ae 0x233c002c019003a 0x12c400e875b0bc6 0x1400c8237053e))))) (q (q (q (q (w 0x1cc0728ce880af 0x1400c8057046e 0x15e00e8492800b 0x131c00c80051039) (w 0xc35c40058032 0x16600e848e8033 0x34c1f085f70d3d 0x16040d28e7c80b7)) (q (w 0xc6c2fa868e80e7 0x266303882280f3 0x35641186bd1029 0x1e2a07cc9270bdd) (w 0x2d9c19e836f0c5a 0x2dac5a1833d17be 0x4562cd8423182e 0x49e2d38c7f0cf1))) (q (q (w 0x13aa0a5c1a7163d 0x10fc07741779276 0x366c240867081df 0x3f4c07b41818aa6) (w 0x1a7442c40f783ae 0x69e3d5864a834b 0x16e42f38c590c32 0x19443c385d31a96)) (q (w 0xbcc3dc85470d82 0x69e62c81a6836f 0x6dc30c87a90bf9 0x26ec6a585b90bce) (w 0x151c36086510f0e 0xec417987b908e2 0x2e120dbc5d30d3e 0xadc1d881b706d2)))) (q (q (q (w 0x26ec387868d0bfa 0x11c42a3871b0ca2 0x174c34f82f30f72 0x7260a283cc836f) (w 0x8de2a98abf1515 0x3e4c28c8fab1521 0x19d4060906084a7 0x1dfa060cfe7165e)) (q (w 0x232140c211058e 0x178c07a80b7076e 0x2361ac86c707c2 0x4fc16584c90195) (w 0x3d60f385548197 0x27520f3c4c90bf1 0x12fc4a142a583ea 0xb1e1b885568553))) (q (q (w 0x25aa1aac15708c9 0x12c4e9435784fa 0x9ec18e404b87e2 0x9ee62c82ff0f72) (w 0x15fa17fc59b1ecd 0xd6e0d1859b07ca 0x70a1b4c40d18e9 0xf8c2e741c3803a)) (q (w 0x12c415f86a086df 0xe7671c815c86e3 0xc443ad865d0639 0xeee3438620876f) (w 0x3bac13b82691b5d 0xf3631f87b8877f 0x8f47fa8e3d13a9 0x113c0a543e3803a)))))) (q (q (q (q (q (w 0x52e53085511b86 0x2eaa1bac33906e9 0x1f2c1eb44098832 0x10861b98adc87af) (w 0x108e1798bbf0bdd 0x1a3c4dd83b70bf9 0xc7e18f85030e2e 0x1f120dfc3c1037d)) (q (w 0x98431a847f09ce 0x11ac17143b78c7e 0x1c0436083c19a52 0x3146f8443784c2) (w 0x7ac17144658962 0x179a235c2611a52 0x3fc4bf449184c2 0x365c08182fd0792))) (q (q (w 0x5a47c98fc71012 0x15a443b80c91112 0x14430a826104a6 0x7441f81e9016a) (w 0x224434e88810eb6 0xf2601d8bfc81ff 0x1d6c00e869b1081 0x23b445290008927)) (q (w 0x136e34c8842893f 0x1432271c05110c9 0x7426d44e79b56 0x2c6c69444db8eb6) (w 0x1c1c4aa893111da 0x1d6c13082e30e12 0x1fac2b4450382d2 0x143600e859b0192)))) (q (q (q (w 0x7416f89cf13ad 0x2a2441a42df8eb6 0x7943fd883905f2 0x140c0ae8d1704a6) (w 0xb7c05a82db01fe 0x1c7c2f8894d003a 0xa143ad832505d6 0x138c3ad833303cb)) (q (w 0x232c7c942df8e3e 0x140e34c888e864b 0x146602889610eb5 0x184a192c3251241) (w 0x17441f983070f0a 0xbe45238303100e 0x1464192885b00ce 0xb8c38487370f0e))) (q (q (w 0x2224129826110ea 0x15a406487ef107a 0x7402880b50c2a 0xb7c175894d0eb6) (w 0xb7e43281e90e3e 0x2582181c7f702b9 0xc0a192c75b0292 0xc94215875b0292)) (q (w 0x223a181c71f05be 0x524199811103ca 0x104434c871f05be 0xcc20f2c75b0606) (w 0x79438f875b09c6 0xb7e20c83ec83cb 0xb34030885b070a 0x20c4038a0905f2))))) (q (q (q (q (w 0x222419782eb060a 0x90c124815d05b2 0x79410484e304a6 0x18542b480c9129a) (w 0x1d6c00e871f016a 0x94c4ee830383d2 0x18542b480c909c6 0x7a400e871f016a)) (q (w 0x18416f43258eb6 0xb345048835070a 0xc143fd810305f2 0xb644ee832f05d6) (w 0x5a441f8e1704a6 0x79410484e3064a 0x18542b480c9129a 0x1d6c00e871f016a))) (q (q (w 0x2a9441a42cd83d2 0x20e41c28389067e 0x11bc12985bd0aee 0x1d6c00e883f107a) (w 0x38e43ad4325816a 0x2d424f858902ba 0x94c181887488df 0x1ddc19280ff08de)) (q (w 0x7b437386e91492 0x18542b480c9059a 0x17c40f4801d016a 0x82427182430492) (w 0x25343ad81e50e3e 0x3fe34c8894816b 0x10642748add0aa9 0x20941e4881883db)))) (q (q (q (w 0x3ab41ef855b0686 0x2062166c4e10712 0x15545fe83f314c6 0x155c1be860a8607) (w 0xc0c80f8a9115a6 0x1dcc03382cd0fba 0x1bb4524873903da 0x92428188ed0dce)) (q (w 0x253438f820909c6 0x9343f2824309b6 0x2d407f875b03ca 0x1f74407853483db) (w 0x90e2808a9119e6 0x3032063cbaf018d 0x1554304867d0ad2 0x260412180c70fba))) (q (q (w 0x7403381ef0dce 0x824271824903d2 0x79412687e5129a 0x370405a80ff0eb6) (w 0x2aba033c71f03da 0x155419e8a91015a 0x19c3b9841916a2 0x138c05a81ed1b82)) (q (w 0x84c40d40678e3e 0x2d634d8878815b 0x18aa063c0dd0925 0x10fc115406780ce) (w 0x60207fc0dd0686 0x43c24e85890962 0x3e4c46887491f8e 0x3fc14d86fd0dfe)))))))) (q (q (q (q (q (q (q (w 0x209433f81690686 0x206406e80670cf6 0x13b207fc75b003a 0x140440380831ca6) (w 0x267c2578f9319e6 0x17cc3ff408390ea 0x3e4c3aa85011f8e 0xa6c42b86ff087e)) (q (w 0x984041816901fe 0x19ec412867f01ba 0x3ba041c81900ce 0xab417e898501e2) (w 0x14047e387fb0206 0x20e441e8f930686 0x209433f8083106a 0x7440c80670cf6))) (q (q (w 0x308c7c940838eb6 0x19c33d859b1a16 0x24845a38a8a81df 0x3bc03380830832) (w 0x24b424d85528107 0x3bc04184d31242 0x28a041c0670cfe 0x75c0f1857906de)) (q (w 0x90423a83310952 0x16b40df833d0b32 0x253c06c8c2f03aa 0x155c1ec8cd10e3a) (w 0x1d6c2698553155a 0xb9408180b48147 0x1be4198893f05d6 0x33cc14b82411016)))) (q (q (q (w 0x30bc21882af03aa 0x154c556855719a2 0x209424982610eb6 0x3be081880a81b3) (w 0x1b041cb82eb05ca 0xabc3a585db065e 0x9843ad87531956 0x3bc3a740ff8926)) (q (w 0x36428082af1f5e 0x20943ad855319a2 0x25c206cc0b50926 0x56416d8da30caa) (w 0x36425884d701fe 0x28c40c80c7016a 0x19fc33d88250106 0x19e03381e90eb6))) (q (q (w 0x219403380510c55 0x32ac40c40678e3e 0x18aa041c4b109a6 0x1d6c0338811047a) (w 0x2e5c7e9826c8147 0x7419983310222 0x18ac05188650eb6 0x1c7a051c0671022)) (q (w 0x18ac051805180a2 0x75c5cb40a390ca 0x28c43283330662 0x19c408875b047a) (w 0x146432862b00a2 0x19e02880dd0a81 0x22b2051c0510a8d 0x76405ac81502f2))))) (q (q (q (q (w 0x118c03f815c818f 0x180418c86fa80ff 0x72c3c7859507f2 0x17647a840d980a2) (w 0x14418d82c30592 0x3fe3928c5901df 0x3bac13b82691e89 0x5e63878814821f)) (q (w 0x20543ef813b01a9 0x606028835881ab 0x1f7a0dfc0510f65 0xac40dc413b8276) (w 0x410a0dcc19104c2 0x357a0eac39f0a3a 0x132441341e58482 0x84e22b882483db))) (q (q (w 0x2092115c61504dd 0x193c412424184d2 0x9a631d88248487 0x15a2137c5631049) (w 0x14419042778c2a 0xb26028831a855b 0x13da166c61508c1 0x14427d42db80a2)) (q (w 0xc6e02886668607 0x198a190c0510cc1 0x113c412432580a2 0xdbe22a882486b3) (w 0x20921c4c61508bd 0x1442ff43c988b6 0x113e02885fa87f3 0x1a3a22ac0510d25)))) (q (q (q (w 0x144289445780a2 0x9c630a827088b7 0x209222fc64d1049 0x144300426b84d6) (w 0x11be30a8a4e88c3 0x2a3a249c6150acd 0x1441d7449b8c2a 0x127e0288540875f)) (q (w 0x2bb2257c0510a85 0x1440e544c980a2 0x136e02885448397 0x160a267c051099d) (w 0x1442c944e180a2 0x13b6028859e89c7 0x30ba27bc0510b51 0x18545ff44fb8c2a))) (q (q (w 0x144e30a8ada8a07 0x209228cc05119ed 0x18546074521990e 0x14d602885e28a63) (w 0x34fa059c6150165 0x14430b45398c2a 0x150e30a8b4a8a83 0x39ea1f0c05107c1)) (q (w 0x14454945458c2a 0x153602885b48a8f 0x1a5a2a7c0510cc9 0x144361456380a2) (w 0x15a602886cc8acf 0x1b5a2b9c0510da9 0x1440e9457980a2 0xece02883b283a7)))))) (q (q (q (q (q (w 0x1d122c1c0510dc5 0x1447ef459180a2 0x11fe028847e8b27 0x33622ccc0510df5) (w 0x18540fb459f80a2 0x1686028870a83ef 0x130a2d3c6150d45 0x18543f944c380a2)) (q (w 0x16ae30a85d48b53 0x1d9a1a8c61506a1 0x185401645b18c2a 0xee01d8824805b) (w 0x1372170c05105c1 0x1441a744dd80a2 0x47e30a811e869f 0x1522dac0510ddd))) (q (q (w 0x18540ad40558c2a 0xd1e028834682b7 0x12522dec0510efd 0x18541b2449580a2) (w 0x16fe02887a486cb 0x197a2cec0510b39 0x14445045c780a2 0x173e3f588248b93)) (q (w 0x31722eac0510fad 0x1443b645db80a2 0xb3e02882ce8bc3 0x20922f1c0510ee9) (w 0x185448245e5925e 0x99e30a82668bef 0x20922fdc9231049 0x14405c406580ca)))) (q (q (q (w 0x17f602888dc8173 0x32722ffc05111e9 0x185400f46018c2a 0x185448a401f80a2) (w 0x184602887c48c0f 0x1f22309c6151225 0x24d4412461780a2 0xe3e1c788248c3b)) (q (w 0xdea18ec0510639 0x1441bf437b80a2 0x28602880a086ff 0xdb2313c0511061) (w 0x1854045436d80a2 0x61602881848117 0xfda052c0a51049 0x1440a643f78c2a))) (q (q (w 0xa060288280829b 0xf6a1c6c6150719 0x14406543db80a2 0x18ae02887be8197) (w 0x6da02dc05100b5 0x185446641b780a2 0x14ae028852a8c5b 0x30203cc05100f1)) (q (w 0x45441240c18c2a 0x111e0288446822b 0x69a09ec0510279 0x14404641a780a2) (w 0x9ee028827a811b 0x2092047c615011d 0x14423d43bf877e 0x52e0a5882488f7))))) (q (q (q (q (w 0x3d421ebc05107ad 0x144211461580a2 0xc7e028831e8847 0x1f2a1dbc051076d) (w 0x1fc412405180a2 0x43e087882480ff 0x212a314c7e10c51 0x25c4be419f833e)) (q (w 0x3a1c1664097847a 0x18be0ab89d6859b 0xc7231bc1cb0f81 0x1534173463b8572) (w 0x40e081850b05fa 0x3f42173c261093d 0x175441a454d808e 0x138c2ad8f548c97))) (q (q (w 0x383c68d89d48c9b 0x193e001801d047a 0x179c179861908ad 0x16e42ad864f109a) (w 0x72c27187c10f0e 0x17440e381c50bd2 0x18660ed85c30352 0x17b427f833b0711)) (q (w 0x1c0ed85c315a6 0x170c4104655808e 0x59475e46198c32 0x14c42528ddf0c0a) (w 0x24742a4802d040a 0x10c003827702fa 0x10e2e181db038a 0xbfa0b2c2af1d61)))) (q (q (q (w 0x210a252cd4903ea 0x1f0422b44918922 0x1602298c2f30396 0x18fc29842a5854a) (w 0x3ac442a44918922 0x34a450982e3055e 0x59422b453184c2 0x3b144218833064a)) (q (w 0x22cc3d087c10a62 0x133c0e587010d82 0x383c0af84910146 0x129415285890c0a) (w 0x195427f80430872 0x17447828ad30bd2 0x186413b873f0352 0x170c0ed81c5008e))) (q (q (w 0x391c30285808087 0x12462ea887c82cb 0x76c2e18043038d 0x211417c87fc8087) (w 0x17543ff42f9909e 0x186628583830a63 0x1f3438d848f0419 0xbe4179861908aa)) (q (w 0xa1456982870a9a 0x71c0e28d771bbe 0x17440d485c303b6 0x17cc7f684ea85f3) (w 0x167c298880889d7 0x10e4275874d0f82 0x1864707857b04d2 0xbe4327823d07c6))))))) (q (q (q (q (q (q (w 0x195c2f481a90ba2 0x153413e85ed0676 0xa140e38ad3050e 0x76c0e28d771bbe) (w 0x160a13ec0430b86 0x9f440182fd085e 0x377c14282870a9a 0x2b4c0e281a91aee)) (q (w 0x34c40ed85c3038e 0x9046da427d8086 0x112c1df8ddf116e 0x170c2f481c5038e) (w 0x824434424183b6 0x193c424870f05f3 0x35c256881887c7 0xc6c14c87590962))) (q (q (w 0x16240af8e3f0ede 0x15ac15281650abe 0x1e1c2dc855907c6 0x138c38887af0e02) (w 0x21dc41c81cb0146 0x7140e381a90ba2 0x76c2f683a90bd2 0x9f41208d310b86)) (q (w 0x192c41f41658086 0x35c6bc826887c7 0xf8c14a829904b2 0xc6c380863d0962) (w 0x1c69880a3064a 0x383c0af8e3f0af6 0x6a42e885890c0a 0xcec0e385e9038a)))) (q (q (q (w 0x9042e181db0bda 0x1ebc0b2804304fa 0x1754387884484b3 0x82411e827d9e66) (w 0x1744388825913aa 0x170c2f481c50352 0x9660e5816503b6 0x28c38d82f904f9)) (q (w 0x17440b282590c9e 0x17a40e281c70352 0x213a0b2c1db0b86 0x17212cc7b50baa) (w 0xe0c275405d8baa 0xc14134843900ba 0x377c2bd8f890516 0x383c4ea83551a36))) (q (q (w 0x17a40e281a90ba2 0x76c2e181c70006 0x1d5405186c105d6 0x8f40218d310302) (w 0xf8c15d825912fa 0x17a40e281a90ba2 0xabc12085c303b6 0x20e202ec04302ca)) (q (w 0xabc120805d057e 0x1760218d3102ca 0x17443184911129 0x34c42e181a90ba2) (w 0x159430e405d8086 0x72c38841658bca 0x824157827d0483 0x166c17f8e931c36))))) (q (q (q (q (w 0x7141698ddf0486 0x17a402e85ed0786 0x6a42e1804303b6 0x304c13e42598ba2) (w 0x391c38d82090c0a 0x96432781870146 0x71c00181a90ba2 0xb4c6ef81650486)) (q (w 0x1742f683c3038a 0x10c69881db0bd2 0x304c16442598b86 0x391c17982090c0a) (w 0x129432781871092 0x1c6c3c385b90ab2 0x96443b80a309c6 0xb4c6ef824302ca))) (q (q (w 0x17a400183c300ba 0x34c40e381c50bda 0x170c0d485d10086 0x103c35a404383b6) (w 0x10c0ed85c30bda 0x17ac1e186b480bb 0x170c0ed804300ba 0x207446783f88087)) (q (w 0x269c6ec405d9046 0xd520e2c81f1042 0x1d240c041a18342 0x20cc130826683b7) (w 0x213c80088328487 0x4d44044259909a 0x9f6130837e84cf 0x316209ac1350e09)))) (q (q (q (w 0x76c655428b8a32 0x7760ee83088577 0x236a17cc1451ee5 0xf5c224833f0ab2) (w 0xc26179831c860b 0xc6e0a38e290fb5 0x33cc29184131c55 0x154a18dc1470636)) (q (w 0x14bc1ea43559a9a 0x146c01d4383828e 0xf5621f86108787 0x1e421ebc1bb1eb1) (w 0x22d410643e392e6 0x249422d4449864a 0x215444382ad0e32 0xa5c00882948923))) (q (q (w 0xa5e6ee881c8023 0x3b2245c48b1021 0xc5c23540ed887e 0x12b670f815c862f) (w 0xf02275c2bf0a7d 0x1edc0c043c184c2 0x90612082c88a5f 0x18b2164c6371c61)) (q (w 0x1e0404140e581ca 0x15e4299802a8107 0x3b9c3fc8823103e 0x3474717402b8806) (w 0x2340e788bc8a63 0x4c414088cf0582 0x113440085bf0146 0x50410b804500c2)))))) (q (q (q (q (q (w 0x23600e88150fbe 0x1f7c2df82af0bed 0x252098c01d102a 0xd6440081cf919e) (w 0x114253808d0262 0x1f7c0a088110012 0x1a04413801d102a 0x3a400b80bb0d9e)) (q (w 0x2942046c0bb002e 0x270c57040e9802e 0x32c413853b00aa 0x1144a583f30fbe) (w 0x128c40888150012 0x1b3c046801701d2 0x16d2098c01d0176 0x31140af88230b12))) (q (q (w 0x9da140ca29191e 0x32c41382810262 0x24022894b07e6 0x85c046801701d2) (w 0x20443ef801d102a 0x32e03080bb0d9e 0x32c10980650129 0x3a4251894b07e6)) (q (w 0x7440a8141011a 0x5c00480450fbe 0x1420040458176 0x76c24c40658012) (w 0x10e406b83a500ca 0x108a032c8190176 0x4bc0e587110f82 0x23659585010aae)))) (q (q (q (w 0x132c2a8850109e1 0x370a04ac8230d42 0x252065c3750052 0x20540468827039a) (w 0x44c5d5881f003a 0x2ec14f80090196 0x732046c0650946 0x22b204ac2af121a)) (q (w 0x4ec0c18095003a 0x11d453085510836 0x7440a808d08ee 0x2ec03284a3053e) (w 0x19d41508612811b 0x32e03880959532 0x3a641381cd03cd 0x3a406580450129))) (q (q (w 0x114c40e88151046 0xce41ac8477003a 0x2ec14f8009011a 0x116a04ac0650946) (w 0x4943fc850702ee 0xe1401f804907e6 0x1140a783f107de 0xa7c00484a70872)) (q (w 0x114c40e80bb0946 0x11d423c801d011a 0xfe032844d1036 0x129c01f841d02fd) (w 0x194251829f0012 0x5fa01fc0950176 0x23ac400404991d2 0x233c06a409586ea))))) (q (q (q (q (w 0x20741d088210092 0xfc04a801d011a 0x2ec251829f0012 0xfc2024c065094e) (w 0x124046881d008a 0xfaa022c065094e 0x114046c07111d2 0x129c004803f0092)) (q (w 0x2ec03284a3053e 0x38bc0898556807f 0x2ac2a84045825e 0x1fbc80087f08093) (w 0x11ec42a40658fc6 0x102c40e40959096 0x20843ef88230132 0x20601f80808157))) (q (q (w 0xfc440d83851591 0xfc05d80e7002e 0x207421c8081094e 0x356773805c8197) (w 0x22065c67f0195 0x1de2074c0bb002e 0x3a41f841318b12 0x209a074c081094e)) (q (w 0x6fc2ad81690262 0x233c773881f1266 0x20843ef881d1046 0x28e40e5878f1026) (w 0xc0468d031022 0x10e406b880101d2 0x113425384a3007e 0x32c040821304ee)))) (q (q (q (w 0x5c4e9408d89f2 0x23425380bb0012 0xfc36c80cb0102 0x44c024408d8176) (w 0x1d741d34049889a 0x5441340cb87d6 0x10340b540159dce 0x2ec13280490196)) (q (w 0x20425384a3007e 0xfc0734049811a 0xfc2065c0bb002e 0x353c51440e783fa) (w 0x208c00a881e81d3 0x39c40880e91652 0x106c089841908ee 0xfc41dc83f30826))) (q (q (w 0x1240658a3307de 0x23404084a719be 0x5605d803f0db2 0x158a01fc3891a61) (w 0xfc22e4049826e 0x213c1e88850807f 0x1262040c7fd1096 0x5a43ab408d9be2)) (q (w 0x133c498881f1026 0x38742b282688177 0x39e1308d308197 0x153c35682f51f29) (w 0x9f4130810101fa 0x3e92074c16102ce 0x35dc0ae40fd81ba 0x71a080c9610666))))))))) (q (q (q (q (q (q (q (q (w 0xf32098c2030fda 0x11c418041419722 0x1ee4164831d0ac6 0x16242c2881e82d7) (w 0x16640af833f0ade 0x1c0415f80fd0552 0x3f60c087490146 0x5de40a81830a6d)) (q (w 0x196440c840101f9 0x5fe2508d5a81fb 0x71e48c850d0865 0x4162080c2bd0201) (w 0x305c0edcb55002a 0x30aa0fecc7103cf 0x6e617985ef0372 0x10e307804304d9))) (q (q (w 0x2a12109c4d303b5 0x12c4211426586d2 0x14602883de84d3 0xa060ed882b1295) (w 0x30420b8c1711295 0x184424f82bb0c7a 0x27e0ab809e853f 0x2b3a154c13b1029)) (q (w 0x5cc44c41338266 0x1ab20b9c8511082 0xb6a034c06b00d2 0xb2c3c8406b8976) (w 0x3a5c7a042bb9096 0x1c454283768593 0xbd61f883e90952 0x14dc106819104e9)))) (q (q (q (w 0xb8a0c8c71b0d82 0x105c195427585d6 0x24e4408430183fe 0xc5e18c831686b3) (w 0xda651c843917a1 0x3e4a1bac0d11a45 0x1f40c443779f8e 0x76c3008ae480fb)) (q (w 0xe861a5847c8313 0x2474707860907d9 0x410a1d3c17d00ee 0xe3442384b100aa) (w 0x212c04a83e105b6 0x1c6c0c0892517aa 0xfcc40c8e2f0146 0xb7c44f83ed14ee))) (q (q (w 0x21cc698801d073e 0x18fc25f8320812b 0x160442a88190b12 0x85c0af835b1452) (w 0x1840f788bf0412 0x6cc698801d012a 0x1ebc05189651022 0x20841cf83a70396)) (q (w 0x14ba04acd3104ee 0x21cc3ef41ef8872 0xf8440e4095812a 0xfa429883f3071b) (w 0xd7a1d3c01d154a 0x14041d383e50842 0x1dc318801509fe 0xc24488610d5e))))) (q (q (q (q (w 0xe9e698839f000e 0x20543ef82170161 0x1dc05189651022 0x2c6439801d00c2) (w 0x305c16d82bb110d 0x149c06042bb8962 0x8341da8209055e 0x211c80c84ff0ac6)) (q (w 0x7434083e10a02 0xaec40e80a30e36 0x60405189250e36 0x1e6c00e8137089a) (w 0x288c207844d03aa 0x7416f83ed07e6 0x206463d88731a62 0x2c41cf8095074e))) (q (q (w 0x242c40a40958cfe 0x57c2b185a68163 0x81c19f85c50412 0xe7c681899b0a4e) (w 0x11c04a8d31003a 0x25448540418082 0x7409b80411022 0xf6c33f884e8183)) (q (w 0x10440880c1003a 0x123c07d801d026e 0x4dc0584041803a 0x16404a80771022) (w 0xfcc34640b1803a 0x482060c84f07da 0x4dc02c8095003a 0x211c1f04121803a)))) (q (q (q (w 0xfcc20d819f0dd6 0x1641cf83ed1046 0x2044090801d026e 0x1aba15dc0b1012a) (w 0x20721d3c39f0006 0x13fc1a283b58986 0xcf41cf83a7089a 0x383c1048562868b)) (q (w 0x227c1a284e502fa 0x48415d88af1bc2 0x4dc02080590162 0x10604a801d073e) (w 0x11347c680b30769 0x16ac0be83a702fe 0x227c0ea851d002a 0xe7c00180771a06))) (q (q (w 0x16602080951a62 0x75419b834905e9 0x542d440b1873e 0x48669880030162) (w 0x4841d383a50a71 0x15fa090cd31000e 0xd2c60c83e91bd6 0x18403881f28577)) (q (w 0x4ec2e38a2083e7 0x20441c080c10ae6 0xbe46f840c187e6 0x15f424b86710182) (w 0x7cc1f883ed067e 0x11bc2d5847302be 0x75421c80150712 0x28c3a489650576)))))) (q (q (q (q (q (w 0x9dc01688230302 0xe7c00388190cfe 0x4844088d31003a 0x30604a804100b2) (w 0xa9c094827f0455 0x9dc6228dd7029e 0x11cc33f8113002a 0x252c05880710072)) (q (w 0x30453b81db0502 0x10408680590242 0x34c400e839f000e 0x11fc4194015812a) (w 0x11c68340418ac6 0x1dc1cf8a770006 0x18d42484047802a 0x120c08d828d055e))) (q (q (w 0xc2c280882b0902 0x5740ea84ff026e 0x18243278e2f089a 0x227c4398a230472) (w 0x1c13883ed07e6 0x341c0dd8d310cfe 0xe7c53b8015008e 0x16610480770006)) (q (w 0x8ec0fc848f0091 0x14744158cc5023e 0xe7c1f683f3113e 0x1dc0e5878f0412) (w 0x16342c785d88093 0x22ac45883f908c2 0x54c1f082db08da 0x8244ba881d04e6)))) (q (q (q (w 0x72c3c78181124a 0x5cc35d814c812b 0x23a40598095008a 0x12427f844d02fe) (w 0x28c0e5871b0f1e 0x227c681800300b2 0x34c433f83ed07e6 0xe7c023801514ee)) (q (w 0x13fa022c20900ee 0x227c5488113089a 0x1261cf807707da 0x4bc19683e107c5) (w 0x13fc04e830f0a02 0x227c22689c303aa 0x66c01e83ed07e6 0x61c0ac81990a86))) (q (q (w 0x38fc4ea80a30e36 0x341c0dd8d031c1e 0x19fc02480450006 0xe7c53b80471a62) (w 0x3f8202cc01500ee 0x1c6c2b1820d0452 0x5cc2d382f30146 0x20fa04ac0a30e36)) (q (w 0xb8c45882610a82 0xcb440e82eb05b6 0x1644748153012a 0x60405189250d82) (w 0x6640ac89d50a86 0x383c0af81871c7e 0x6a40dd8049008a 0x11c698867f1a0e))))) (q (q (q (q (w 0xfcc681833f0006 0x1dc1cf8a7707da 0x4dc0204045802a 0x34c408680fb091e) (w 0x1062938209002a 0x8f40e5878f04b9 0x19fc29382090082 0xe7c03b83ed07e6)) (q (w 0x2a4481681128083 0xe7c02083ed113e 0x404187404780ee 0x12611d8f3712c2) (w 0x4bc3f6804702a6 0x13fa02cc0770cfe 0x1c4e18cc5007e 0x1141cf807707da))) (q (q (w 0x50c05c403f8082 0xfc11d83d70092 0x19fc1f683f3103a 0x1640228077073e) (w 0x13fc3c081ee8093 0xcfc44f80491522 0x1dc1cf80411a06 0x12600a80451032)) (q (w 0xf5c02cce3f13a9 0x54024823d1c1e 0x1261cf867f1a06 0x5e202cc0591c1d) (w 0x284c41340958e36 0x1e9c24b883704c2 0x25204ec8190e96 0x11cc02a809d03b2)))) (q (q (q (w 0xa9402f81d50872 0xcfc02c82090c12 0x34c413b80151a06 0x1abc1f68a230cfe) (w 0xb7c001889f008a 0xe7c02088730092 0x8cc1eb405580ee 0x77c026405580aa)) (q (w 0x29141ae40598376 0x13603b8059009a 0x20202fc82b2025 0x48c24781370ac6) (w 0x17c3688675050e 0x3784474809b0ca6 0x3d342d184ad04ae 0x13401e81f50b02))) (q (q (w 0xfb41f9820900b2 0x9dc02280030d5e 0x10433f839f1a62 0xf602a804900ee) (w 0x20643c084650bc5 0x38fc024833f1bc2 0x383c0ba8d03002a 0xf400180450d5e)) (q (w 0x31a026c077073e 0x17c097846f0ce2 0x2a44089804709fe 0x383c71f804d007e) (w 0x34c40248055007a 0x227c1f680450082 0xe7c00380771a06 0x1e04297403d802a))))))) (q (q (q (q (q (q (w 0x113440c83f1067e 0x5428b84ff0872 0x44c1f6403f873e 0x1aea01fc39f007e) (w 0x208c4108ee7119e 0x1e0429788188083 0x27e431140458872 0x288c26780b30f42)) (q (w 0x19fc53b844d1a5a 0x34c41cf889f07da 0xcfc0228439002a 0x11600a839f07e2) (w 0x754280872f0719 0xfcc01f804509fe 0xfe1cf889f07da 0x116214859f1009))) (q (q (w 0x4e4411839b04cd 0x1f0402283e1025e 0x2a441f683f30396 0xe7c27f81d50a02) (w 0x11633f803f10e6 0x11343a487471031 0xfb419f88e90302 0xfc00a839f07e2)) (q (w 0xe7c44f80450872 0xfc0388152807f 0xe0c23c8d10808b 0xaa427f81250fb6) (w 0xe4038839f0a36 0x100c022812f007e 0xe82023c03f00e2 0x12601e8a911292)))) (q (q (q (w 0x100a026c4730711 0x4642aa40558a36 0x11c022805509fe 0xfc038839f025e) (w 0x25947738f30808b 0xf9420c8a010146 0xf440880150006 0x9dc01f807100c2)) (q (w 0x132023cd310cfe 0x11c23e85510942 0xe7c00384ff1a62 0x2b740154047807a) (w 0x32dc05183730e36 0x18401e88110cfe 0x2524548851b00e2 0xae01f80470092))) (q (q (w 0x11e2708a490389 0x11a024c0711dcd 0x124511860f0ba2 0x28c4b28f310412) (w 0x113433f82771472 0xf440880150006 0x11e698803f00c2 0xf9430785d10389)) (q (w 0x82402488cb0952 0x13844b28a491e62 0x19fc27f82810146 0x541cf8d31008e) (w 0xfc030803d1022 0x1361f2879e808f 0x140408d8633104d 0x1744400805f09fe))))) (q (q (q (q (w 0x82402683e90c06 0x3cc4024839f0006 0x34c4051896500c2 0x204401f867f008e) (w 0x187a02ac015007a 0x209c31f847b11c6 0x15421c846f0ce2 0xac02280070c06)) (q (w 0x200402f84cf0f42 0x12402683e907e6 0x28c4b28f310412 0x18400a88191a62) (w 0x11c33f803d1022 0x1561cf8003007e 0xd9202cc62f143d 0x196416e82af0172))) (q (q (w 0x2062f880590b5e 0x4943c08d3b0119 0x13cc23c80810256 0x6043a4843908de) (w 0x20640c8d310cfe 0x140422d8d47003d 0x85c12c808109fe 0x154306858900ca)) (q (w 0xfa4481805f07e6 0x12402688010a7a 0x25943bb8f310412 0x60405184cf124a) (w 0x20441cf80070006 0xe40388061007a 0x19fc0158045007e 0x1e00a80471a62)))) (q (q (q (w 0x57c2c085890155 0x2044051896503e6 0x12e4190401f80e2 0x1ebc40e89f9104e) (w 0x3242c085890396 0x9dc003801f00fa 0xf4001867f1a62 0x11c40c802b007e)) (q (w 0x226c3fc4003802a 0x9f46984007903a 0x19fc4098821003f 0x3ec01e8811002a) (w 0x32b440840038006 0xae0be83a2802b 0x127c0c0861b0789 0xe615f80dd0c4e))) (q (q (w 0x5e201ec2c70aa9 0x2b64387403f8306 0x1c4420081cd0b32 0x2062022c8270396) (w 0x5c316404787ee 0x34c27240179c3a 0x5ec00b82050412 0x1360e681788093)) (q (w 0x13940e58711003a 0x4bc154848f072e 0x814104801d0092 0x326200bc17b002e) (w 0xcc17240498716 0x2fdc22a403385c6 0x22cc267405587e6 0x1461a1805080bf)))))) (q (q (q (q (q (w 0xabc25885891bc5 0x16f435381bf0a4a 0x7b429a40658396 0x1f62b6862080e3) (w 0x2062cd815b1885 0xa52046c35713f9 0x204204ac2af02be 0x13ac409409b9332)) (q (w 0x2f6c1a6409d803a 0x1d7c698890f0c72 0x14ec0a9812f0396 0x2c641381ed013a) (w 0x205c3e78d311bb5 0x18e205cc82303da 0x1624698890f00aa 0x166405c875f0f82))) (q (q (w 0xbac68b82470396 0x7b415f809d0162 0x14ec0a98ddd104e 0xf2202ac01d1026) (w 0x1a8440f8ae50a7e 0x16642c48f231046 0xafc0f6853b02a6 0x744098055104e)) (q (w 0x16247918822813b 0x207c058c5990d42 0x54c04e8d1f1236 0x209c15f81ed0a76) (w 0x27600e881300aa 0x207c14c815f1a65 0x166405887010b12 0x54c04e80d70146)))) (q (q (q (w 0x209c15f81ed0a76 0x15600e881300aa 0x2760a98d15172d 0x274058d01d1d35) (w 0x2c204ec1531bba 0x152058cd15172e 0x15629d812f013a 0x318c124894b09d1)) (q (w 0x3d426884d3061a 0x27620c892117fa 0x19c4254857d03fd 0xf1c3b1848108ea) (w 0x134c27382371ede 0x70c0ab81d703c6 0x3cdc142823b061e 0x2e609781c91282))) (q (q (w 0xf0c047805f0a55 0x208c1438d8d1e26 0x8f41578b9702ba 0xaf4198832f046a) (w 0x3c4173405f8636 0xc1477e408f8a7e 0x1a84698881f1036 0x2ff425883f31046)) (q (w 0xf0c55a85530aaa 0xabc271808f0f0e 0x8d46d18333104e 0xc6c40b805f1a2e) (w 0x204c09780b90806 0x23e02a881d003a 0x1560e480551039 0x13445428053157d))))) (q (q (q (q (w 0x154c1e380528173 0xa5c09780b98172 0x140c715405580aa 0xf0c67985230a36) (w 0x54c201831b025e 0x2e0440f40c180aa 0xf7435081f1067e 0x1f7c4118ee7102e)) (q (w 0x28c2c4873912ca 0xafc6af85990302 0x2ff425884d3104e 0x54c18d80c10aa6) (w 0x23c40880550806 0x15600e8813025e 0x23e29f86f3017d 0xaa2060caf302a9))) (q (q (w 0x154229848f0392 0x31e295882280ab 0x3c61028893040d 0x11fa086c4b103b5) (w 0x117c0654113885e 0x46603a88108197 0xc9208fc23f1021 0xa44171407980f2)) (q (w 0x1a4358841f0356 0xadc1588315092a 0x80a034c9650632 0x48611e84a506b6) (w 0xafc29a896d0b31 0x3400785408247 0x3e1198810801b 0x1092092c2f30c75)))) (q (q (q (w 0x3e43d8412985de 0x136c344831c81f3 0x27a09cc2cb075e 0x204204fc01d045e) (w 0x41c1d9414d85a6 0x3fcc2ae876f0e46 0x3af20abc4e113f6 0x1c440dc402d805a)) (q (w 0x566270893f0396 0x3c44fe415b8d2a 0x5ae179816a82e7 0xf820bac90f00b5) (w 0x5ac420417b919e 0x6da0bfc833107e 0x60c0694187834e 0x69e36e80108337))) (q (q (w 0x28c0c8c20b0321 0x6de17980d30366 0x2360be808d02e5 0x2062099c2cb0265) (w 0x5c420441738392 0x43440c41718832 0x6e643d8b64821b 0x2403b804b1335)) (q (w 0x12c45bf41bb8032 0x2a945b28a61077a 0xc820dfc4190372 0x8242c48c2b116a) (w 0x70e31f860f0c16 0x22cc6158ad90641 0x115c3e687c70e36 0x18fc17981c30ba2)))))))) (q (q (q (q (q (q (w 0xd4c1c781ba8387 0x28c0c880d28377 0x9dc2e5899a8323 0x7566f0802d00ea) (w 0x12e40ebc1db1031 0x7be2fc81e38962 0x7c60ed835304c9 0x5f404683a51959)) (q (w 0x143c22d41f380ea 0x2dc1b641f587ea 0x7e60fa82c10d6e 0x2042016c02d1021) (w 0x129c2d541ff8a92 0x5f416480088407 0x4bc68982a8841b 0x12e02582068453))) (q (q (w 0x2042103c263147d 0x175c2dc404b8096 0x3ac7a341af835e 0x8ce59681c28457) (w 0x116c181836703a5 0x6600c881083a7 0x106452987ad05bd 0x8e61d8844e846b)) (q (w 0x15440c84bd01b1 0xb0c324807881b3 0x1fe093807e80f3 0x8fe15b82250559) (w 0x202100c2d10401 0x30ac2f78209055e 0x80e10185868103 0x7da123c4d51975)))) (q (q (q (w 0x10e45d441f785ae 0x8aa124cb1f1532 0xf1c548422b84f6 0x2ff212bc1490aa6) (w 0x51c1d5425d828e 0x48406442638832 0x3542090c01d04ee 0x54a132ca5f1522)) (q (w 0x54e09783330476 0x8240f582750655 0x95c7d0823684cf 0x155455a843084e3) (w 0xabc0af830084e7 0x133c498849f0536 0xa6213ac0a30d82 0x1e640b482091e4e))) (q (q (w 0x3fac1be8adc84f7 0x27452f82530aaa 0xc6c131427f8832 0x3122131c14706ee) (w 0x15540dc82c707ce 0x27620c809d1242 0x1b120dcc0b100c5 0x2e005806d0002)) (q (w 0x19fc0dcc1b9085d 0x3845bb8ff28503 0x2b941a88368850f 0x15ac06b82871032) (w 0x8ec098428784c2 0x2a4005413180ea 0xd405e428d805e 0x55437886b3045a))))) (q (q (q (q (w 0x3ee40e88d4b0da6 0x22fc0c581670526 0xc44054828d11fa 0x28c3608965079e) (w 0x6cc04284e11492 0xabc13340359022 0x39c05186c1093e 0x28c4b288fd117e)) (q (w 0x1b1403640bd9022 0xbec0b081670da6 0x352c3808fb90536 0xbc07386c10366) (w 0x21440880a3017a 0xc0988035079e 0xbe14081b91042 0xd644b0819902b9))) (q (q (w 0x1d411d82050462 0x6c4170403583d2 0x119c1f68c4f00c2 0x13741f98367070a) (w 0x243c0c28ae70f62 0x24943aa83cf103e 0x20741d985b30302 0x2044017867f1036)) (q (w 0x62440c406d806a 0x35c14380a701be 0xe442228ac8810b 0x9e40aa87210d66) (w 0xa6c05f8167031a 0x16740d581b1010a 0x1b477e847f04c2 0xf3c00e80351022)))) (q (q (q (w 0x133c3d080a30e02 0x206c40e83b30b66 0xf2a01ac02f0cfe 0x7a036c5d1038e) (w 0x4c44088821005e 0x23ba00fc0350006 0x4c479b8d77050a 0x1d6408835900ea)) (q (w 0x18435b8161117d 0xd9c23383ed0e4a 0xbec26e838507e6 0x243c57387b1034a) (w 0xecc1bf83db04b6 0x24943aa881d1036 0x208405189650302 0xd4017801f00ea))) (q (q (w 0xba40fd826c803f 0x233c1ec8027047a 0xebc1f084b107e6 0x20442678777003a) (w 0x280c27f4027903e 0x10e401385010d0a 0x156c310862513f2 0x292426787a1103e)) (q (w 0x27e40da402789c2 0x824080402f904e 0xf2c02e8007006b 0x9c0178121119e) (w 0x72c3d7878f1022 0x9e1308821103a 0x207c0e2855b0775 0x72c3d7802e810b)))))) (q (q (q (q (q (w 0x48403680d4814f 0x7a47dc8085014e 0x28c3608261004e 0x133c3d081cb0f1e) (w 0x208440e84e11492 0xb3c086402781f6 0x2f60c08925075e 0x7c33f80271a61)) (q (w 0x233c5cb8070804f 0xcc4197823d045e 0x9f423f881105d6 0x19fc41080271a62) (w 0xc8a013c01f103a 0x208c1f9823d12c2 0x20440178f3f034a 0x72c3d78181124a))) (q (q (w 0x34a2038c7df1036 0x207c05d816901e6 0x3840ab40bb803a 0x206421f829f0966) (w 0x15ac05e81db104e 0x69425884070176 0x984038890f0f62 0x28c3808181124a)) (q (w 0x1f7c013881b103a 0x209a038c5b3003e 0x1c470e40bb81fa 0x1fe411e810080e3) (w 0x2044487810302f6 0x28c36081810eaa 0x206c40e81cb0f82 0x22417040d59042)))) (q (q (q (w 0x209a073c1b30f32 0x39c40f80bd00fe 0x6940bd84b107e6 0x3c1406a890f0f62) (w 0x206c3ef80711042 0x25940c08925103a 0x7e013801f0146 0x206c3ef8f3f1045)) (q (w 0x1ae1f9806a804f 0x7c40940719032 0x3be44a2401f803a 0x13b405887f880ff) (w 0x1d5436087c10fbe 0x28c0e580a707fa 0x206c40b81850302 0x35600f867f103a))) (q (q (w 0x3ee1a6890f07c1 0x15743b882b5011d 0x188417d84391032 0x18fc1db8a1307aa) (w 0x28c38082610ad6 0xe72080c4cf0f42 0x446088859b1e5e 0x1f0a098c1971045)) (q (w 0x206428a84b7001a 0x189431e84390efa 0x12c402483ad0c42 0x9843538aef134e) (w 0x1ce440b881f1046 0x133c3d08181124a 0x205a006c4e11492 0x68473e41318262))))) (q (q (w 0x4c20abc15f0b02 0xd446b4131803e 0x402a01ac821000e 0xcbc1048b9703ca) (w 0x20447dc82eb0662 0x28c3608821006a 0x205c411834d04c2 0x58625d86a6806b)) (w 0x35400f80350261 0x29c40e4035903a 0x263 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,216055242899462),(1,14698537099),(2,136903090692231),(3,123155771949088),(5,2877795668186798088202),(6,41377089726535842165795083077735079968),(7,132503030833198),(8,767611684168065468537604784168),(9,1121523315909451977),(10,1053933581800390702),(11,1058469619772547207),(12,1053956124540198958),(13,9187491972435854753825),(14,1581239),(15,1008920128937787424),(16,1121520016166486049),(17,1581110),(18,5679292591859628314865799461519377),(19,12987588811658525155360),(20,132506252452040),(21,9187564043223428407471),(22,74962256293718160434946094),(23,1693489807051464759),(25,172627352502283),(26,72543814187505469092192288),(28,544998782736719927),(29,995415378846400626),(30,1013424279260496014),(31,1441283835039973432),(32,13577884630813323829295),(33,72846267070904104033575080),(34,1117025212698386497),(35,103371644061227081167429654),(36,1630361895557521419),(37,70730204160225929742893102),(38,1441288233085837360),(39,508965587066937361),(40,463918595677175822),(41,15101305032),(42,1761313),(43,3539127),(44,8892384591955493200028),(45,508960090381361184),(46,13577884625315765780528),(47,557138004562515395422585069712),(49,136354476015648),(50,34155733432794979099869216),(51,47832514355250),(52,8783060808604527783235723383283730),(53,1585381974309789728),(54,9187532518026707845229),(55,75264524615082871705182392),(56,1585384730605133856),(57,9150666051479267647654),(58,8634008577732546535470),(60,940948080690393988921551192117),(62,111829918476949987696984103),(63,12618608887587836452919),(64,96723253133213552840548384),(65,846826250805483350645522980955),(66,7505387892670207139882008169562159),(69,123709890822259),(70,1040432130981806222),(71,93699684065907906066186295),(72,3408064),(74,1396217600518053938),(75,9187564043224099520687),(76,131948576833616),(77,1044962120432017454),(78,596757829582516451991310835872),(79,1058472369222705325),(80,13873068562588793446456),(81,432),(82,8634044614227690414194),(83,136347160158263),(85,1080992568462934120),(86,12766200861180407545948),(87,28110587807869520008265734),(88,1121502420826038417),(89,75264487744112722489966707),(90,1080969473349320736),(91,224306882355276),(92,1013428126611669137),(93,16644751415),(94,8523328073703642333216),(95,1396179110161997846),(96,3579087224650907090984),(98,9187523502581048852648),(99,13873068568094002012216),(100,75264524655623515695136942),(101,9187514493733734596722),(102,1666395641519816759),(103,91282533384968189174480943),(105,4362469408),(106,71032656912987182623809568),(108,4464621016031213133857),(114,968374536943755379),(115,91277847448051572065820689),(116,4243233052353049714717),(117,13577312604388663763017),(118,12618090913706902478903),(119,63145794518835847095676069033602940976),(120,833264898855452814),(122,1085491219214500000),(123,616566985941785177053134708909),(124,3579078226248617885728),(125,8855446081557708415008),(126,14362288183),(127,517290348698303259407778375541522428297268),(128,8522940760837757558839),(129,14021083914120836374557),(131,222657211752454),(134,127007485272150),(135,8523224525002308198514),(136,1121528813870129312),(137,981870488391745591),(138,9187564043225575850098),(140,113809185431598),(141,1121523865396904051),(142,96722588789153246367678496),(143,132503030603822),(144,75264524655623514420158579),(145,72844274430684240670023712),(146,4362526752),(147,1121528812863619241),(148,50180425807610790001522565350305423402),(150,9187523502581047754784),(152,136354475171895),(153,175929981149213),(154,6510280733),(155,1572925),(156,544988887131889696),(157,9664208929),(158,53332220174353),(160,58337164770962271992946795),(165,72846267147486191104483442),(166,1121528812326428718),(168,584378731421040985658298343599),(169,1008912431752536097),(170,222104838832168),(171,74962256307231710982299687),(172,4243228554251517411360),(173,4243260101989568536608),(176,508960090045931552),(177,1445719259778662482),(178,75264524655616365983866994),(181,4427732050177400774688),(184,8892389116449130209487),(185,123705595404374),(186,8265123191869562953760),(187,11806997176647462387744),(188,175934745804848),(191,594281948101799433173297709088),(192,428),(193,131954281414705),(194,123159932698656),(195,297140067983800891153618231348),(200,34456784205992181331476512),(202,1612345298024603689),(205,1080969473349394464),(206,940945658153457405329261953104),(207,8855446067256674869280),(209,1121528813870252208),(210,53332421509152),(211,6287799533827022899667315317899304),(214,990912320115400731),(215,199018786078765),(219,4206339569703658577952),(221,579425761895389517356614410354),(223,40047740014006756935540338109163438112),(225,72845455022314853686059040),(228,123709487816849),(229,413),(230,16643530809),(231,8855419045662132281376),(233,7708187194238272985745134468104224),(234,5030631862748239297594613960941683),(235,127008090218582),(236,136352328237113),(238,105565801316529),(241,1040445321497026649),(243,1121523315238363340),(246,16643792985),(247,571990864525631769989467275296),(248,1058472921126330575),(249,70730683807101992526274705),(250,1585320400450592800),(251,1121496924274630771),(252,871539107022911697247392825376),(254,1121528813870309583),(255,1040455772025577518),(256,1121514516997644435),(257,69823804979456082200281203),(259,284757340794183633016312881162),(262,69822255308818908292628595),(265,1121523315909517519),(275,508965587939713103),(276,1013430876330524705),(277,500914421643827067650998607876924482322464),(281,596755109130410823075322404896),(282,74962293200719308578742414),(283,9187491979582747443345),(284,13577312604388730839117),(287,11806425149669825126432),(288,35738154893360),(289,70730646814520904912887872),(290,1085497266527543328),(291,1121528812796452979),(292,61481845719324408449308839558192717922),(293,616566985831266862540575596744),(296,129199126544416),(297,1121528813467689120),(298,8634112159971199967296),(299,1013430327178698897),(300,7261682063566002567025611843829807),(302,8892344074404871282845),(303,1396163716931960851),(305,72846414721437680665108637),(306,9187491979033931481248),(308,114859759901043836433473568),(309,100617327632498),(310,8486322025807343861928),(311,129208120270962),(312,9187491979032991629457),(313,72543851202616101191286928),(314,58337164838537702853197846),(315,15705333875),(317,51513710602267473460609274713750233110),(319,72846414721438230420922528),(321,175934276116512),(324,972895731307700371),(325,15090877866301941227552),(331,15033663521),(337,9187564045425673248975),(340,12886081569),(350,869290946961080477),(354,136351656189984),(356,828762947891388531),(358,594279228978066643760893263987),(359,12987052816778924843040),(362,111834013960417611940257874),(367,1085491219147604110),(383,9187564044875917033643),(388,4362534944),(393,63140195989465449921024832864002646063),(395,777520040665282847566524178465),(397,1013428127551463581),(398,35738154893344),(399,36574175493927688804368416),(401,9187564045424129376432),(402,1693419988130267192),(410,34457559077345613054541842),(416,8855365002463449587776),(419,12986944727088460570656),(422,131955220553809),(423,1053962173397303378),(426,1013428677307007133),(433,8855486620552029077654),(439,117112149532786),(440,977347647177023543),(442,4462657536921223530864991035064458),(443,1121528813467205789),(445,963870383936430159),(449,1121520016166494365),(459,1121520013012082833),(460,9187347838004714799261),(461,124526480584157326849310800),(466,14362534027),(470,1630361895557636173),(473,436899196801646618),(479,8892371076209278574706),(480,777520042916281053504187334711),(485,16108044397),(489,124528251687765581784162336),(490,522480784801194034),(491,932341891634405515),(494,12322933991431280402446),(496,53332488618016),(512,16643727447),(520,1085496168560468137),(522,1121528814205788361),(527,117276946628804866067521574),(529,114859759901112006355722272),(532,1080992568462647392),(534,9187564045424532250829),(538,1121502421832769696),(539,130872714015390714659536951),(544,13355951674953587875887),(547,481920897947926575),(548,36574286156377732552261664),(549,1085468127255666827),(553,15033958433),(555,208914994790460),(561,1121528813870252205),(564,9187564045425672847533),(565,777520040665260330118545809455),(575,63225945579546),(579,96768164479022),(581,1008912432019914785),(583,12886179873),(585,15436898419),(589,1121523865061326963),(590,1540279456911376406),(591,30790016974870),(599,66526292402226),(610,12987052816778052313120),(611,15033884705),(612,29319845736440270149648410),(615,420),(621,66528238829624),(623,128657490829387),(624,416),(625,424),(626,1499200),(630,14021083914121373245469),(631,1558298803491651613),(632,544997683493404737),(635,59379735412765),(637,136903225057395),(649,9187460451637516640371),(652,175926222954528),(654,121510733349021),(655,75264524642039040540418080),(656,132505044328562),(660,12987016787981636993041),(661,13873068562588726337592),(662,63778184716348),(671,66528171720760),(672,517972787932479526),(674,15235113075),(675,1693419988130127928),(677,9187564043226247192749),(679,58827899027503),(688,4206335084795594637352),(689,35738154827808),(691,436899197002973213),(692,517972787932512298),(700,463901001410535438),(712,284755528881373903497283764246),(713,23878683284360327426474001),(716,66527433523256),(718,63225609928730),(719,208914457788445),(720,292764765259038737),(728,569518312461471699435135221875),(734,35737886392352),(738,8855495627750747005067),(740,463919145969901590),(743,1121523863517569138),(746,486447589735653418),(749,911199133549191299056666550380),(750,33853944816841031007174696),(752,3948067152569081397327),(754,9187564043223428407410),(755,4362485802),(759,175926222979104),(765,9187564043226246914162),(766,13577884581332616077360),(767,1657456619972001840),(771,8634112159971267207218),(778,940945655496914586780666634288),(779,208914994782253),(787,66528238829623),(788,91280983714334314741415950),(789,508942495779250208),(794,66528171753532),(803,508965587066945553),(806,517973337956999210),(808,3473521),(827,1121530463204868153),(832,126456119107681),(833,8892389088408227872910),(840,71335294317884045920936076),(842,62126769430560),(847,7248511041),(848,544997684231733304),(851,508960090113040416),(854,213856219643910),(855,8486466158039661658246),(856,213308745809960),(859,224853617901608),(864,3547451),(868,3514649),(869,3186971),(873,216057524879400),(877,576949579437753854169768378502),(880,3350823),(882,8486466158589753491595),(885,508942496047685664),(890,12987016787981905428497),(896,3547447),(897,3383611),(902,1711434386572542012),(903,175926222979120),(909,3547457),(914,224306009833544),(915,64685206127272410331078795),(918,53332421574688),(920,1067481769178652810),(921,105565331071033),(923,3481935),(925,96768433111086),(928,3383639),(929,8302007725050905723024),(932,3514711),(934,3383643),(936,864791189852258327),(938,3514715),(940,1824024375511933004),(944,4888640139939974774716667598012592),(946,1121528812863496361),(948,113809252540462),(949,1044962122311065646),(955,3449191),(960,14362787863),(961,75264524637605818181296335),(963,3481963),(970,132504104607790),(972,11142315362309238030383),(976,3449203),(984,1585320401255989280),(988,63779258589244),(1000,3383667),(1001,4243043901718992781334),(1002,1085497266461343889),(1005,1013430876934512797),(1018,8486466157489234174016),(1075,1121520015696437393),(1079,12766200854575686836250),(1107,75264118786712700137881800),(1119,1360145914492403726),(1120,3506289),(1122,869295894897623197),(1128,3481959),(1131,508965588275159088),(1132,9187491979034602627275),(1135,8670987647470515396778),(1138,68010047283621420145582224),(1144,13577884630817484636257),(1155,208915330334773),(1156,132506722082992),(1159,15034171485),(1168,1085491219751624864),(1170,3514721),(1183,3416379),(1187,3099395317540793450536),(1194,3481903),(1195,1121523865665241272),(1197,4464630028177733255200),(1199,3449175),(1201,8633900484195738050732),(1202,3547439),(1205,1040432131183337622),(1207,3416445),(1216,3416411),(1229,1040432130981970062),(1235,128650578813027),(1245,3481969),(1257,8634058125027579117706),(1260,4280058992004488953888),(1265,98416425255046),(1275,1918659564040838266886),(1276,16643956851),(1277,3416435),(1289,1666398390298755122),(1297,132505379938511),(1300,1040455773166624934),(1316,3416427),(1321,1085496166949920910),(1327,1013430327178813600),(1328,1085491220020134095),(1332,13577312602188029632529),(1345,134704738697416),(1349,136904298930380),(1352,123709890977992),(1356,9187577558973267247304),(1370,123709823721632),(1380,53332421525578),(1381,1121520016703504534),(1383,1441187618644819997),(1384,8855450584058294812829),(1387,1630365194696540234),(1390,1085496168627806416),(1399,12987016787981905813536),(1401,222657614946376),(1418,13651113095329869389879),(1429,1121520017039089872),(1446,75264118786712700272099528),(1452,11806425149669825175584),(1455,8486488679886492393677),(1483,136902151184556),(1496,1058470170803388525),(1514,1441187618040840209),(1523,127008761258150),(1530,1441218408795873321),(1538,1666466566462398514),(1545,136905574121529),(1546,9187564032779745624237),(1547,136903762043084),(1557,175926222913568),(1566,3579078226248617820192),(1568,1022601344229814078840305811543),(1573,1121515068766748853),(1575,32039633624114613744893962),(1580,1842034374364004401),(1583,1040455771018895529),(1591,1085496168627699915),(1596,9187564044874642219212),(1609,10403111055),(1629,1121528812863561843),(1637,1121520016837714127),(1645,4464639049123836264488),(1658,1013428677374443677),(1661,1058459725644292241),(1669,9187564045425740357849),(1675,106115557032093),(1680,1040437628540108969),(1684,1396179110161997862),(1688,1794162),(1694,1414194611739836458),(1700,1121528813870399654),(1701,172627016982570),(1711,113259361722383),(1713,1558298803491717149),(1715,8043645160598039691296),(1739,1013429776415981724),(1745,1121502421899878560),(1749,123709286916241),(1751,132503232192687),(1758,132503232192657),(1760,1085496168560730313),(1772,1630362445917470767),(1773,14630527069),(1788,1080981022584717456),(1796,8597218685024632193230),(1799,96768768655499),(1803,132504104632497),(1806,1925234),(1809,1121528814071316649),(1815,123158188392481),(1816,1711429987989159996),(1821,13208386729564038815782),(1840,1058457524674879630),(1851,4746653365566915461945481910894726),(1855,106113677393936),(1856,869283246352506959),(1860,933978),(1904,7932924208295196156042),(1907,131951059410991),(1916,126457662332999),(1918,933994),(1920,7626485627525553365355790273511464),(1921,136901614297260),(1922,15705260147),(1932,10469728283),(1945,11806970155047147995184),(1955,224306882388040),(1956,1121528813467541680),(1957,4464639043075850993704),(1982,8486515704233438339277),(1990,1013430876934668495),(1993,1121528813467697312),(2006,1121520016233693344),(2007,9187491980133442781341),(2008,1121520016233332893),(2012,1414189110893363247),(2041,13651108582384393183287),(2042,1085496168627544240),(2046,98967926169768),(2064,9664471073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387281 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xcc47fa80f7172d 0x3de00e823d0666 0x3dc40880851f71 0x1e84524813104c2) (w 0x28c26784e10d82 0x44409840f79042 0xd601a80d501ee 0x1e8413080850a9d)) (q (w 0x2162708a49099e 0x55206ac0351c39 0x196c57989070c2e 0x131457785d30b2e) (w 0x208c41388f10d4e 0x1e3c0c08925102e 0x209a07bc1cb0f82 0x1f7c19a80b1059e))) (q (q (w 0xd9c1fe8467020a 0x1cb4056834f10de 0x34c440d8ddb034a 0x6043aa892503ea) (w 0x7c06a881d102e 0x352c4a3401f806a 0x11b41b58215041e 0x26446b86c10a1e)) (q (w 0x6cc05186a707c2 0x7c01140359046 0xdc21e8c4e803f 0x358c2ce83b3080a) (w 0x1fe478c856709de 0x9a011c1810eaa 0x60449280230286 0x20742d983cf003e)))) (q (q (q (w 0x8e33f881b1046 0xf0201bc5110b3d 0x204435b82f70566 0x3b9c0c982211e8e) (w 0x1bd4294836b0412 0x50c3ef80ab00ba 0x1f041e580370ff2 0x249438086c10f1e)) (q (w 0x208c0c080a30396 0x8e011801f103a 0x3ea02ec5d3006d 0x356011881d0cfe) (w 0x15ac37082af0021 0x64c00680b70cf2 0xd446b850f0b12 0x35441088f101ee))) (q (q (w 0xf8425887010f1e 0x98435380a30396 0x207440b8823069a 0x4670e800d8046) (w 0x1fe40a18d31004d 0x24943e0882300ba 0x3400f81810396 0x3640e80111042)) (q (w 0x19d419482d90645 0x6140e983f30c7a 0x12c4260867f1bb6 0x60449285b30be2) (w 0x29c12881cb0f82 0x4670e801f001a 0x9b40d48d3d0c99 0x188411e802f1c46))))) (q (q (q (q (w 0x2144d382611022 0x28c360881f003a 0x133c3d081cb0f5e 0x20443ca80428047) (w 0xfcc07384b10eca 0x206c03181850e5a 0x259400e87df1a62 0x3441080230146)) (q (w 0xda013c011103e 0x50c3ea87f90ba2 0x72c3e08027049a 0x612013c00d003e) (w 0x34c4056402f9a62 0x1f7c0a187f90a22 0x1d54011802f07fa 0x3400f88170302))) (q (q (w 0x7e00880271042 0x8f400e805904d9 0x8e0d481b31022 0x9e12681ed0245) (w 0x2f448780a71a61 0x68a017c01f104e 0x173c40c8e1700d6 0xbc090859b03fa)) (q (w 0x4400f8181124a 0x4f43ef402f801a 0x9e413802703da 0x3246a48095012d) (w 0xd600e827704c2 0x385c0d1811500e1 0x9c2cd80350b9e 0x60405189250e02)))) (q (q (q (w 0x4400f802f102e 0x1f4192400d801a 0x3874130863f1a52 0x36006881c8023) (w 0x7e7738d5f0af1 0x1ebc41382bf018d 0x332013ce1d0396 0xbe40f89a713f2)) (q (w 0x10e69884cf0f42 0x1fe40a3837106a9 0x209c410881b0206 0x6043aa8823103e) (w 0x72c3e080a30d82 0x2e41bd40438086 0x26474083ff0fbe 0x209c41088170b16))) (q (q (w 0x10c00e8823103e 0x9e00680270087 0x19fc02cc1131c39 0xe0c02ec7f905fa) (w 0x27c5cb88c480c7 0x1fe41cb801f1022 0x19fc40d881f09da 0x23043aa80631c3a)) (q (w 0x72c3e080a30d82 0xbf402c401f9046 0x51c02e40598ff2 0x99200fc01f00bb) (w 0x167c40d8501156a 0x18e1c187f90206 0x134c23887810049 0x1ee43fc83a90962)))))) (q (q (q (q (q (w 0xbac68b82730aa6 0xcc46d18501055e 0x824110819d0666 0x743ef864707fe) (w 0x2b2012c8171046 0xe5c11b82710a02 0xf2c4108063004a 0x2b5c0d68624804b)) (q (w 0x1e844d3826108fe 0x20842708a49099e 0x167c40d85011a62 0x51c3fc810305fa) (w 0x207c41083cb004a 0x6043aa86c91046 0x1f043c780a30d82 0x99200fc01f0396))) (q (q (w 0x9a012ca5f09b2 0x42013c00d003e 0x1c043d787a1057e 0x209c05181cb099e) (w 0x9fc04e4011903e 0x1fe40818e8880c7 0x6043aa8063028e 0x1f0405186c11042)) (q (w 0x133c3d0802f0396 0xdec01d825c80d7 0x34c440d81030ff2 0x1e84017806b102e) (w 0x133c3aa86c10f82 0x20840c080a30396 0x1ae00e881f104e 0x1c6013800d0022)))) (q (q (q (w 0x3e4c1298d9700a5 0x25602e807d86ee 0x25e20c842d1f59 0x92c2a885a515b9) (w 0xb8a04ec4190f06 0x1b0441082610046 0x34c43fc82fd0146 0x1f043fc81031036)) (q (w 0x72c0a387550d82 0x208403e81810146 0x9c0388023812a 0x40440d4027801a) (w 0x38742d988270cfe 0x14fc6984071804e 0x297c25882bf00fb 0x204477380ce812b))) (q (q (w 0x8240a08d30813f 0xe469840a78c8e 0x2e412b88190962 0x25440b80a70fbe) (w 0xe641088271046 0x40c3fc831b01f9 0x36ac68b805e812b 0x155469080fd099a)) (q (w 0x1fe428081a90fb6 0x40c11385d51022 0x25440b83cb0882 0x209c41180391036) (w 0x1b040c087551042 0x29240e587c10146 0x151c086403989c2 0x34c202fc2bf0c4e))))) (q (q (q (q (w 0x72c3d7805f13f2 0x55c694405f904e 0x17c04f8d3104ee 0x524051870112ca) (w 0x17e4138039057e 0x1fe402f81031035 0x1b043e08039028e 0x60405181cb0eaa)) (q (w 0x3403880399042 0x7044084071804e 0x29e0de8810813f 0x93a03dc1e900f5) (w 0x5f440840ad83d2 0x1de03b8810816f 0x204205cc7271021 0x36bc40840bd99f6))) (q (q (w 0x3367078810818f 0x2042067c99b1021 0x3b8440840d58db6 0x3de0a8881081cf) (w 0x204207dc2bd1021 0x398440841018b8a 0x4362258810820b 0x2042064c1e90191)) (q (w 0x25ac40841118d06 0x48e4b18810822b 0x2042098c2d51021 0xefc408413d886e) (w 0x43e08788108283 0x20420a1c1e90c51 0xf5c40841498782 0xae015881082a3)))) (q (q (q (w 0x2042078c0f11021 0x7a40364017802e 0x55e0fb881080db 0x20420b3c2751021) (w 0x834408408d811a 0x5f60ea881082f7 0x20420c4c1bb1021 0x54c40840e581ca)) (q (w 0x6360f9881082a7 0x20620c9c4351021 0x27e458a419780aa 0x3402a80ba8333) (w 0x387407681968177 0x133c4af867f1036 0x4082076c00d103a 0x1d640e812f00ea))) (q (q (w 0x21641080851a61 0xbac018800b04f5 0x243c2e98e310b76 0x22fc12f821b010a) (w 0x1d40b481b30f32 0x208440f812f079e 0x1c044b281cb0f82 0x3b42708a490146)) (q (w 0x1fc411800d032e 0x65c267895f103a 0x1cc41f6400b801a 0x10743ea80850dca) (w 0x21c03087df14a6 0x5a43cc88bf0412 0x208440f805500ea 0x3407680a312ca))))))) (q (q (q (q (q (q (w 0x133c4af807f0016 0x2e0068197103a 0x2e5c14b83070915 0x1540a980fd104e) (w 0x2c40204031801a 0xdc2ac87f90192 0x4bc00e806d1bb2 0x1f043c78821103a)) (q (w 0xc42708a490396 0x2c05d800d01da 0x15647f9826e8017 0x12c425d81d6801b) (w 0x7400588128063 0x176c193873a8017 0xa6c15781a902be 0x98405f854f05c6))) (q (q (w 0x1b0438081cb0f1e 0x1ee431e8d310146 0x20643fc80dd05fa 0xf2c1098383004a) (w 0x2084005805f1046 0x189c41340258cfe 0x12c4698812113f2 0x946e08a9114c2)) (q (w 0x9c012c00b0cfe 0x6641c18058806f 0x1e8440d81f11032 0x9c0058e1d099e) (w 0x1f042cf4027806e 0xe0c3fc81cb0a16 0xdc40d80710796 0x40a020c00b004e)))) (q (q (q (w 0x1fe43e087550d82 0x98c0e581810146 0xdc410881b0082 0x1fe2013c00b004e) (w 0x206c27681990706 0x1b043d0867f1dfa 0x28c26787c10eaa 0x65c00581cb0302)) (q (w 0x10a01bc5b3004e 0x7e0058063003e 0x2543fc8383104d 0x7c012881b0206) (w 0x72c3e0812f1042 0x28c36081810eaa 0x7e013800b006e 0x12bc15f808f1031))) (q (q (w 0x38741308a130872 0x28c26787010f42 0x134c0414025904e 0x3ec427d808b0aa6) (w 0x7433f881b00b2 0x2c70e81810e92 0x9e005805d004a 0x2c013806b0085)) (q (w 0xdc01c800a806f 0x12c403e4039804e 0x1e5409e40418aa6 0x34c43808d2901d2) (w 0x1040a387f905fa 0x28c4108827057e 0x2c01c8dc11522 0x1fe2020c037004e))))) (q (q (q (q (w 0x206c08180fd04ba 0x1f0441088270052 0x1b040c087550396 0xe46e080410146) (w 0xde01b800b004e 0x59c2a984d30f01 0x191c1cd82090a02 0x13c69881cb04c2)) (q (w 0x7413887df07fe 0x64c07d83988073 0x1fe41cb87df009e 0xe440d84df09ee) (w 0xe61e588231042 0x162431e8c130291 0x1ee438086c10412 0x13c05186470132))) (q (q (w 0x137c27b40419046 0xbf40208d311036 0x51c73f8e810ff2 0x205c41183cb0072) (w 0x9c00f853b1042 0x57200fc0370016 0xe62cd85fb0b9e 0xe405187010069)) (q (w 0x9c00f80230822 0x7440980370016 0x7608381548017 0xa3c00582c51029) (w 0x336c11c80fe803f 0x89427880a100f2 0x26ec4b787110f5e 0x72c12084b5097a)))) (q (q (q (w 0x162c35086510122 0x8e40a82f3103e 0x82407a842b0275 0x9e179812f0482) (w 0x382201ac7511031 0xde33c8675180a 0x1ab201cc00b1029 0xda020c25f01c2)) (q (w 0xabc01a803789a6 0x21340b48d290536 0x16cc0ac8038806b 0x13e34a88228087) (w 0x3cc14d40598072 0x21346b381691a52 0x1c445ac405d84c2 0x49402e405f8396))) (q (q (w 0x28c380800b0cfe 0x1760058043033e 0x1a7c0d483851761 0x207448785e71592) (w 0x65c40d843f102a 0x2c33f806184c2 0x17602e80638926 0xaa2035c145072d)) (q (w 0x16cc0ac406d872e 0x4bc7d7822880e3 0x1d600582f30226 0x4402e800b0035) (w 0x19da00dc043025e 0x14c01f863d06f2 0x37e446f83d50aa6 0x2c1cb8fb11036)))))) (q (q (q (q (q (w 0x6a403ec1cb0e22 0x19fc17985e70226 0x17424982610036 0x65c09780390022) (w 0x1fe02c801b8086 0x97c07080330d59 0x11a041c41f0536 0x90440b806901be)) (q (w 0x205410c807505e6 0x17400588230cfe 0x6043a480a30d82 0x65c02a80110036) (w 0x212200dce1d00fe 0x1a7a023c341034a 0x2c229405d8bba 0x1d61cb848e80d3))) (q (q (w 0x14b41b386430625 0x20746ed81850e5a 0x2a408b86cb0212 0x44c019829b0d62) (w 0x82c10882b108fe 0x34c2f782f302d2 0x984038867f103e 0x1c040e587c10e22)) (q (w 0x1c601c80a30d82 0x1c4428282690e59 0x387203fc1cb0f82 0x3dc307407180e2) (w 0x2162ef840f072a 0x18e70e806300e1 0x2a2c5308cbb0051 0x4400d8063010a)))) (q (q (q (w 0x219c3ef40719c3a 0x82410b81131e92 0x18c01c80d305e6 0x1c433f80110036) (w 0x4bc02a809680e3 0x4400d806300e2 0x3743e940719c3a 0x1fc40d40878572)) (q (w 0x107c020829a80ff 0xa3c00580348083 0x1e84051870100c6 0x9840088071099e) (w 0x1c441418036806b 0xde26787a10396 0x17bc01981eb0081 0x206417980d30bce))) (q (q (w 0x1b041308035006e 0x28c38889650e02 0x1c400880430396 0x44a01ace1d00c6) (w 0xd40978253026e 0x2c008801b00c6 0x18c01a812f06ee 0x4670e801b0022)) (q (w 0xbbc176818b034d 0x1c0418e85bd1a52 0xca00dc2610146 0x1b7c00086d305de) (w 0x165c3208d2902de 0x24fc38080e101be 0x28c24f859909b6 0x6130800b0122))))) (q (q (q (q (w 0x44fd848d1425 0x1ccc0cb8091093e 0x9840058815051e 0x1b04235870e8003) (w 0xce179871b0e02 0x206a01ac69510bd 0xde030800d801a 0x1e84008800b0086)) (q (w 0x79c40c867f099e 0x212a020c011004a 0x2c0ac8047808e 0x10433f80618b66) (w 0x1e8401b81968083 0xde008800b099e 0x2072020c0410cfe 0x10a031c00b039e))) (q (q (w 0x10400580bd1c5e 0x10401b80608083 0xc46b340418cfe 0x1860ad88788063) (w 0x2c0cf81250061 0x172018c0370022 0x14140d582110562 0xd1c2f380d30066)) (q (w 0x98401a80610d2a 0x16cc005819f008e 0xc40e5875f0146 0xc633f8041006e) (w 0x31201ac5050a3d 0x1cb41f984b1024e 0x166c4258849034a 0x72c3888080806f)))) (q (q (q (w 0xa3c00580370083 0xc433f80250022 0xe2018c00b08a6 0xc41098819010e) (w 0x8201bc011004a 0xc401b80478016 0x13c0214037804a 0x10401240438072)) (q (w 0x10e01c80110086 0x6a4089800d00f9 0x133c2f387a105e6 0xe4130812f0022) (w 0x65c01280310cfe 0x3e4a006c0370086 0x342cd8d0b0236 0x940188043025e))) (q (q (w 0x2052006ce1d0022 0x302008c00b024a 0x16c32281af01d6 0x20744d386070796) (w 0x1e3c388823f103e 0x9842708a490396 0x2c40a882302b2 0x5d44114025801a)) (q (w 0x92018c81d102a 0x6a012c00b08a6 0xbcc0bb401b8572 0x2c010802e806f) (w 0x5b44fb402f801a 0x15042b88443031e 0x6bc02486250c8a 0x213c12a82430fea)))))))) (q (q (q (q (q (q (q (w 0x1ddc147884d108a 0x1e8413084e11492 0x16340574043899e 0x11fc718838702da) (w 0xbcc56b85410ae2 0x189440b8ef90092 0x1ddc0e587c10ab6 0x9840cb84e11492)) (q (w 0x207c41184cf0f42 0x1540cb80431042 0x133c3d08025005e 0x96005800d0022) (w 0x9643cc85f51bb1 0x2134428884f04aa 0x2d64448402f851e 0x9401781cb0e22))) (q (q (w 0x133c3bb84e11492 0x2c00680a312ca 0x2594005802e8087 0x292426787770146) (w 0xbe012800d09c2 0x13e13081b30bcd 0xbcc0b48083032d 0x13c44480430066)) (q (w 0x1b04012802f04c2 0x3405189650e02 0xe42b5801a804b 0xbe034801b804a) (w 0x15ac4118001104d 0xaa2000c01b004a 0x154c2aa84d71b56 0x208c1798e310a02)))) (q (q (q (w 0xbc01c80011042 0x1f0400d812f0016 0x208a000c00d0396 0x6e000803900be) (w 0x1c4400582b91e65 0x111c01c800d0396 0xe418b80010072 0x28c38086c10036)) (q (w 0x34c426f40018002 0x7e034801e8037 0x61c158825b00cd 0x208409f88830852) (w 0x7c32c8039032e 0x6008800d0002 0x7e411816b1041 0x1d6439285950b31))) (q (q (w 0x5542388f4b075a 0x15ac10f87b918b2 0x2fd417980791c62 0x208c410802302f2) (w 0xa3c0ec8827102a 0x2c048896f1492 0x65c0e587af0e22 0x1b2006c00d0022)) (q (w 0x2c247800d025e 0x3052000c0110002 0x2d7c63c400d801e 0x114c00840259446) (w 0x764013402f8016 0xe4000828f0016 0x123c1bb802f0022 0xbc008812f0016))))) (q (q (q (q (w 0x47c07a40018002 0xe4c1f640118856 0xbe0058030804f 0x1a0440e40318cfe) (w 0xce0008813104e 0x205440e81cd03dd 0xcc0058823104e 0x13e00088128087)) (q (w 0x34c02d81950455 0x20844d383090ba6 0x208c40f8815103a 0x72c267878f0eee) (w 0x48a02dc0310016 0x34c4017405d82a2 0x5ea02dc05b005f 0x121c04f8ffd05a2))) (q (q (w 0x17e05b8157019e 0x17c08c867f00c5 0x10c02d804f000a 0x2341d2801480c3) (w 0x2dc13b8a2900cf 0x1b408c80aa80db 0x18413b85810b12 0x18602d804f016e)) (q (w 0x3874005865902fd 0x10e000804300c2 0x3874698818900cd 0x18402d8043016e) (w 0x10c08c80628087 0x10e03480611a62 0x208c40a81cd0a55 0x16e00581cb0f5e)))) (q (q (q (w 0x134c28982890165 0x82406a812c80c3 0xe5408285cd1516 0x2c00480610d5e) (w 0x10c080867f002e 0x2052030c04f00b6 0x184031c1190336 0x8a030ce1d0016)) (q (w 0x209c40a8823039a 0x2c03081970042 0xc02540238086 0x73405a404b802a) (w 0x57c19f804b0232 0x156c3bb8e3b0ae2 0x207c41184cf0b16 0x2c41388151042))) (q (q (w 0x1164565404b8046 0xa84061406181c6 0x2a644ab8485053a 0x15447c684fb0b5a) (w 0x236427e84f909ea 0x2403086af1efa 0x647828003002a 0x18c02181570046)) (q (w 0x56027800b0096 0x2c40a81cd0611 0x18673b89d28097 0x12c32c801f1029) (w 0x5600a80230016 0x208c2c581830bfd 0x106c08c803c80c7 0x207c0e5878f00c6)))))) (q (q (q (q (q (w 0x540978021104e 0x56021800b0046 0x206c01b843f02c5 0x19fc4fc817d0ab2) (w 0x13940058e1d005a 0x13c02181f11032 0x324c0984023802a 0xf9406885870256)) (q (w 0x1da405b8cf51f1a 0x2a2c6658690807b 0x7740ef81e1007a 0x13b405387f90e76) (w 0x14c40d815d087e 0x1c0c3a687d112de 0xb442f787110e26 0x55c03b817b055e))) (q (q (w 0x4c33f8e1d00be 0x5c272800b0046 0x2dc02181f11032 0xb2011c015009e) (w 0x464243403d84ee 0xbcc18f82090306 0x2c41388230796 0x5402784e5016e)) (q (w 0x33d43a140538046 0x1dc1f2817b0cde 0x1b40ff876b0232 0x8c00c800b04ee) (w 0x10c0298013009e 0x14c32c801f002a 0x4e027802309ca 0x8470e817d0275)))) (q (q (q (w 0x204c27280430016 0x8e00a80010026 0xf2c17981830c29 0x1e3c3e0818d007e) (w 0x28c0e588230e36 0x10c0058021104e 0x4c40984e500aa 0x4e01180150002)) (q (w 0x564138681009d 0x8cc28081cd13b1 0x207420c89f905e6 0x2c4138815002a) (w 0x312c19e40158026 0xcf2011c247182e 0xfe1238c170512 0x10543398a830cf1))) (q (q (w 0x1abc2e685c101aa 0x1408882d10046 0xfc0044023810a 0x13c0098077000a) (w 0x36c160801c8087 0x3e42648223043a 0x10fc25d8c3d0b22 0x205440d890f0fbe)) (q (w 0x21400580431032 0x55c01181190cfe 0x2074009804f002a 0x3eb465d88e4803b) (w 0x46400e84191516 0x5404281570046 0x7602780130016 0x10740a78375000d))))) (q (q (q (q (w 0x13d427e83ef07e6 0x31e401f86af06be 0xc0048a530016 0x6400980151e0a) (w 0x9a003c04f003a 0x747828007081e 0x14741ba40078026 0x4d2011c3390216)) (q (w 0x8c40e87f90976 0x31e401f814f1032 0x572011c0030016 0x103c012800d0402) (w 0x4643b480230676 0x747828157000e 0x2740278013002a 0x4c00e80151e0a))) (q (q (w 0x34c40528760800f 0x8d410487690a42 0xbcc70e80330ac6 0x4c003800b102a) (w 0x3c02e4015809e 0x76009810d02ba 0x8e03080a50011 0x572012c36f0195)) (q (w 0x94511800d029a 0x3874698816504d6 0x59400e80230ed2 0x540028e1d1a62) (w 0x1e0278013000e 0x12c42808a61121d 0x36179895b13b2 0x209c4fc867f039a)))) (q (q (q (w 0x56027801309ca 0x5ec17982af0891 0x64272800313f2 0x5413b876b0b12) (w 0x764138007009e 0x5ec15789f90019 0x5400c84e50026 0x744138007009e)) (q (w 0x33430480b8801b 0x1dac5148be7001a 0x2dc009801504ee 0x11a2006c04f000e) (w 0x35240ae8277001e 0x4c006802b02ae 0x360278007016e 0x127440e833f037d))) (q (q (w 0x45406b84010f62 0xabc272800904d6 0x206c4138e1d0282 0x1dc1d2808c801f) (w 0x1c643a08925001e 0xabc27285ef0e22 0x62440c80190282 0x4c0068e1d1a62)) (q (w 0x118a007c007009e 0x3c0c04d80f107ca 0x504007859b0056 0x13c00380b7001a) (w 0x4409d40078026 0x4c0978815098e 0x2c00080071026 0x360148554800f))))))) (q (q (q (q (q (q (w 0x3e005802108a5 0x1a006cdc10019 0x864026401180b2 0x1c440058823102a) (w 0x18aa009c0070396 0x2c4118815039a 0xf4c0b987de802b 0x205441381cd0b42)) (q (w 0x1fe200cc1cb0016 0x1c20c80190266 0x72c3888815104e 0x4c01980198016) (w 0x131c20c8044803b 0x65c009800b102a 0x76000801d1026 0x209c40e81e304a1))) (q (q (w 0x10040e14021803a 0x208c20c81711032 0x209c40a8e1d0d2a 0x840058007003a) (w 0x259417681288043 0x86405186eb0c56 0x20840d9856b1046 0x78c09c88148047)) (q (w 0x960058827003a 0x8c01280191039 0x400e80070042 0x114c00cc00b102a) (w 0x142478040218016 0x1e45fa84570c6a 0x19fc40d89f905e6 0x72c38887af0f82)))) (q (q (q (w 0x640cb8815104e 0x1c32011c00b1c3a 0x14041798c410f82 0x19fc2aa84b11036) (w 0x208c01084191242 0x20544138e1d0046 0x640cb812f0016 0x8420c800c8047)) (q (w 0x6409780230026 0x114c008400d803a 0x3400880470016 0x1ec01f86ae8023) (w 0x4e002841d081e 0xe142b48bd50fdd 0x1420e80090026 0x19fc03f40058366))) (q (q (w 0x20740058815001a 0xc00282448027 0x174403f81cb0e22 0x34008804f0c9a) (w 0x207c40e800b102a 0x1c00988210366 0x16698807e8007 0x2c40a800d0006)) (q (w 0x10440a4003903a 0x34c401a881a8027 0x207400180130033 0x44006800b102a) (w 0x1e0c65d824a8007 0x24c05640138832 0x31bc13b8c5f05be 0x166c2a582a30346))))) (q (q (q (q (w 0x4e20c82530026 0x1f7c3fc8f4910cd 0x2f544c084ed0412 0x1f0404886c11856) (w 0x72c02b881b0e22 0x642009c8150026 0x6dc410401d85e6 0x1c00080131c3a)) (q (w 0xc008800b102a 0x34007800d009e 0x1e10c80648007 0x36413802d0d01) (w 0x9241b0828b0e49 0x208c40f89a7075a 0x12c40e587111042 0x278c073400f88da))) (q (q (w 0x2dc10180cd0956 0x27ec2588209001e 0x1a9c1f080651492 0x205c1fd800b0122) (w 0x9dc00688230006 0x13c01c881d01ca 0x58440c400d8062 0x20744118817001a)) (q (w 0x20741fd80070006 0xc01c88171046 0x7243fc4007805e 0xc40b400d8266) (w 0x2cac2808422801f 0x20842ad8249084e 0x1f04051871b09a6 0xdc26787a10396)))) (q (q (q (w 0x2c051871b0072 0x16c00380030cfe 0x114424d4011903e 0x55c56583630b62) (w 0x16c02780e509a6 0x4e00880070006 0x863fc84ed1035 0x2b441668e090935)) (q (w 0x1c26980210392 0x1d5400980e30006 0x28c0c087c10d82 0x4402d804f0396) (w 0xabc09b831c8023 0x1fe2009c00b0556 0x12c433c82af159e 0x162400980d70b92))) (q (q (w 0xd0c2a0857102be 0x1ac410855b001e 0x28c38d84e311a2 0xda007c04f0cfe) (w 0x3c051871b0016 0x16c00888190072 0x1fe2007c81f000e 0x1c40d806b09da)) (q (w 0x72c3e080a30d82 0x3c02d81810eaa 0x3c01b8814801f 0x3e051871b0016) (w 0x1c6c005800d1029 0x1004350400d8146 0x2064008c827039a 0x26ec53487df001a)))))) (q (q (q (q (q (w 0x205c41184e30b16 0x1c0058827102a 0x196400f400d8006 0x3c0068e1d0072) (w 0x3e00a800d903e 0x17f40a1856f07b9 0x1fe40358d5f0fbe 0x208c10c86eb05e2)) (q (w 0x1cdc01c881f102e 0x3c27189bb12aa 0x3400180070016 0x1c44179811c800f) (w 0x204c41188150396 0x1e003800b0002 0x65a006c00b08a6 0x2c40f88150022))) (q (q (w 0x151439d400f800e 0x440980b70412 0xbcc21d80ee8023 0x156400889f90c3e) (w 0x44098197005a 0x205440b882701b2 0x72c3e0878f0e22 0x3c70e84cf0f42)) (q (w 0x46003800b0006 0x4410c82cb02f1 0x205441381cb0e22 0x6c2db40118016) (w 0x43c03983cb0ab2 0x204c40b80b7007a 0x138c3c388210002 0x13440a40138006)))) (q (q (q (w 0x86400581cb0e22 0x2c40a80110026 0x191c410400f801e 0x3c0c187df0022) (w 0x208c0058003102e 0x2c03a800c801f 0x36003800f025e 0x34003800b0551)) (q (w 0xaa42158044800f 0x65c40a800708a6 0x52a006c00b0096 0x7e2007cd310076) (w 0x269c2f781af032a 0x1d7c388867f1042 0x1fc27188d10396 0x20540488a49000a))) (q (q (w 0x207c00188170016 0xabc0374005801a 0x91c2f788a7169a 0x20742698815000e) (w 0x2c0e58711000a 0x3a008c00d0006 0x4426980070006 0x3e0068005103a)) (q (w 0x153c2a08049040d 0x4e48489568023 0x5c16480cd0011 0x15c42ba89a702be) (w 0x82415780130b12 0x2c40a80d30bde 0x1c4440c8ef9103e 0x3c27188d10396))))) (q (q (q (q (w 0x204c002881d0006 0x2600680070002 0x2243fc806b0fbd 0x1784081805101a6) (w 0x34c441084df1036 0x205c40a80091c3a 0x72c3e08819103e 0x2444c080a30d82)) (q (w 0x34001800b001e 0x42004c005103a 0x206c33f8821134e 0x1ac3fc84ed0a32) (w 0x34c5ea820b0fbe 0x207c40b881505e6 0x1f0438888191df2 0x260405186c10396))) (q (q (w 0x2c00780911492 0x1440e800d0006 0x15842bb40058012 0x8440d981eb0a32) (w 0x14069801d0416 0x138c38888d10012 0x3c40c8ef90396 0x40058815103e)) (q (w 0x10400340058006 0x2c40a800d000a 0x31c17f873a8013 0x3e2f28e1d016e) (w 0x68c21580191039 0xbcc2c987df1b7a 0x3bf42f2800f0366 0x204c40a88170012)))) (w 0xc000800b000a 0x114a000c00d000e 0x4097848f06ee 0x3800b001a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h29 h31 h55 h59 h61 h76 h79 h95 h97 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3950,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1178 u119 119),Z2025,(R Z2884 u55 55)⟩,⟨⟨(R Z351 u79 79),Z4136,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u82 Z1322 82),(R u98 Z2160 98),(R (R u125 (R Z3175 u93 93) 125) u126 126)⟩,⟨(R u29 Z626 29),(R u62 Z1515 62),Z2329,Z3579⟩,⟨Z963,(R u98 Z1841 98),(R (R Z2642 u119 119) u123 123),Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3976 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1198,Z2052,(R (R Z2934 u59 59) u61 61)⟩,⟨Z402,Z1375,Z2198,(R u63 Z3269 63)⟩,⟨Z710,(R Z1631 u31 31),Z2368,Z3635⟩,⟨(R u82 Z1009 82),Z1894,Z2681,Z3837⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1222,Z2077,Z2969⟩,⟨(R u65 Z452 65),(R u12 Z1406 12),(R u12 Z2236 12),Z3339⟩,⟨Z797,Z1751,Z2458,Z3716⟩,⟨Z1065,(R u98 Z1942 98),(R u125 Z2734 125),Z3873⟩⟩,⟨⟨⟨Z300,Z4111,Z300,Z300⟩,(R u29 Z1248 29),(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨Z532,(R u29 Z1455 29),Z2276,Z3506⟩,⟨Z922,Z1799,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3759⟩,⟨(R u82 Z1115 82),Z1985,Z2783,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3956,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1182,Z2030,Z2904⟩,⟨⟨Z363,Z4153,Z363,Z363⟩,(R u82 Z1329 82),Z2170,(R u62 Z3196 62)⟩,⟨(R Z640 u15 15),(R (R Z1548 u93 93) u126 126),(R u62 Z2335 62),Z3594⟩,⟨(R Z969 u81 81),Z1866,Z2647,Z3809⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4017,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1202,Z2056,(R u125 Z2944 125)⟩,⟨(R u1 Z417 1),(R Z1391 u123 123),(R (R Z2217 u111 111) u123 123),(R u63 Z3273 63)⟩,⟨Z721,Z1649,(R Z2379 u126 126),Z3661⟩,⟨Z1023,Z1905,Z2693,Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4069,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1226,(R Z2088 u33 33),(R u62 Z2978 62)⟩,⟨(R u12 Z471 12),Z1412,(R u12 Z2242 12),Z3437⟩,⟨Z823,Z1777,Z2472,Z3722⟩,⟨(R (R Z1075 u81 81) u93 93),(R u98 Z1949 98),(R u125 Z2744 125),Z3877⟩⟩,⟨⟨⟨Z316,Z4118,Z316,Z316⟩,Z1265,(R u34 Z2122 34),Z3111⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2294,Z3539⟩,⟨Z935,(R u34 Z1811 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3763⟩,⟨Z1129,(R (R Z2005 u111 111) u119 119),(R (R Z2801 u114 114) u126 126),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3963 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,Z2041,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z384,Z4158,Z384,Z384⟩,Z1343,Z2177,(R u62 (R Z3200 u61 61) 62)⟩,⟨(R (R Z667 u79 79) u93 93),Z1606,(R u62 Z2345 62),Z3614⟩,⟨(R u18 Z981 18),(R Z1875 u33 33),Z2655,Z3827⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1211,Z2060,Z2948⟩,⟨(R u1 Z426 1),Z1395,Z2223,Z3319⟩,⟨(R u12 Z788 12),(R (R Z1656 u95 95) u128 128),(R u63 Z2390 63),Z3680⟩,⟨(R u29 Z1037 29),(R u34 Z1916 34),(R Z2699 u114 114),Z3859⟩⟩,⟨⟨⟨Z249,Z4075,Z249,Z249⟩,Z1231,Z2094,Z3001⟩,⟨Z492,Z1424,Z2254,Z3458⟩,⟨(R u18 Z890 18),Z1781,(R (R Z2482 u111 111) u128 128),Z3737⟩,⟨(R u18 Z1087 18),Z1962,Z2753,Z3881⟩⟩,⟨⟨⟨Z330,Z4122,Z330,Z330⟩,(R (R Z1287 u81 81) u93 93),(R u34 Z2134 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u12 Z572 12),(R u29 Z1503 29),Z2307,Z3546⟩,⟨(R Z941 u17 17),(R u98 Z1827 98),(R (R Z2615 u55 55) u59 59),Z3774⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),Z2859,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z3970 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2045,Z2921⟩,⟨⟨Z395,Z4163,Z395,Z395⟩,(R (R Z1366 u31 31) u59 59),(R Z2193 u59 59),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z680,Z1623,Z2357,Z3618⟩,⟨(R u82 Z998 82),Z1887,(R Z2673 u50 50),Z3831⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4040,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,Z2064,Z2958⟩,⟨(R u65 Z446 65),(R u12 Z1400 12),Z2229,Z3331⟩,⟨Z793,(R u98 Z1736 98),(R Z2404 u15 15),Z3686⟩,⟨(R Z1046 u17 17),(R u98 Z1932 98),(R (R Z2722 u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4105,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1235,Z2103,Z3071⟩,⟨(R u12 Z516 12),Z1433,Z2266,Z3495⟩,⟨(R u82 Z907 82),Z1792,Z2488,Z3752⟩,⟨(R u82 Z1108 82),(R Z1981 u55 55),(R u62 Z2767 62),Z3885⟩⟩,⟨⟨⟨Z345,Z4129,Z345,Z345⟩,(R u18 Z1299 18),(R u98 Z2152 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u12 Z590 12),(R u29 Z1508 29),(R u125 Z2319 125),Z3574⟩,⟨Z952,(R u98 Z1837 98),Z2623,Z3789⟩,⟨Z1161,Z2017,Z2878,(R (R Z3940 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1179 u95 95) u119 119),Z2027,Z2897⟩,⟨⟨(R Z352 u79 79),Z4137,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u82 Z1323 82),(R u98 Z2161 98),(R u62 Z3192 62)⟩,⟨(R u29 Z628 29),(R u62 Z1516 62),Z2331,Z3589⟩,⟨(R Z964 u81 81),Z1850,(R Z2643 u119 119),Z3803⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z3977 u15 15) u79 79),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1199,Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨Z403,Z1381,Z2200,(R u63 Z3270 63)⟩,⟨Z718,Z1643,Z2370,Z3639⟩,⟨(R u82 Z1010 82),(R Z1900 u97 97),Z2682,Z3839⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1223,Z2080,(R u62 Z2971 62)⟩,⟨Z455,Z1407,(R u12 Z2239 12),Z3341⟩,⟨Z817,Z1763,Z2459,Z3718⟩,⟨(R (R Z1070 u81 81) u93 93),(R u98 Z1943 98),(R u125 Z2735 125),Z3874⟩⟩,⟨⟨⟨Z303,Z4112,Z303,Z303⟩,(R u29 Z1254 29),(R Z2116 u97 97),(R Z3093 u59 59)⟩,⟨Z554,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2277,Z3521⟩,⟨Z924,(R u34 Z1801 34),Z2525,Z3760⟩,⟨(R u82 Z1119 82),Z1988,Z2789,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1184,Z2031,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z377,Z4154,Z377,Z377⟩,(R u82 Z1332 82),Z2171,(R u62 Z3197 62)⟩,⟨Z651,(R (R Z1549 u93 93) u126 126),(R u62 Z2339 62),Z3595⟩,⟨(R u18 Z971 18),Z1868,Z2652,Z3813⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4019,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1203,Z2057,(R u125 Z2945 125)⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),(R u63 Z3274 63)⟩,⟨Z722,(R Z1653 u95 95),(R Z2380 u126 126),Z3665⟩,⟨(R u29 Z1025 29),(R u34 Z1906 34),(R Z2695 u114 114),Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4070,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,(R Z2089 u33 33),(R Z2989 u50 50)⟩,⟨(R u12 Z472 12),(R u12 Z1413 12),(R u12 Z2243 12),Z3441⟩,⟨(R (R Z824 u76 76) u79 79),Z1778,Z2474,Z3724⟩,⟨Z1076,(R u98 Z1950 98),Z2745,Z3878⟩⟩,⟨⟨⟨Z319,Z4119,Z319,Z319⟩,Z1277,(R u34 Z2125 34),Z3112⟩,⟨(R (R Z561 u76 76) u79 79),Z1500,(R Z2297 u61 61),Z3540⟩,⟨Z936,(R u34 Z1813 34),Z2594,Z3764⟩,⟨Z1130,(R Z2006 u111 111),(R Z2802 u114 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z3964 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1188,Z2042,(R Z2911 u128 128)⟩,⟨⟨Z387,Z4159,Z387,Z387⟩,Z1355,Z2181,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R (R Z668 u79 79) u93 93),Z1617,(R u62 Z2348 62),Z3615⟩,⟨(R u18 Z983 18),Z1880,Z2656,Z3828⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4035,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,Z2061,(R u125 Z2955 125)⟩,⟨(R u65 Z434 65),(R u12 Z1397 12),Z2224,Z3325⟩,⟨(R u12 Z789 12),(R (R Z1657 u95 95) u128 128),(R u63 Z2394 63),Z3682⟩,⟨(R u29 Z1038 29),(R u34 Z1917 34),Z2700,Z3860⟩⟩,⟨⟨⟨Z262,Z4076,Z262,Z262⟩,Z1232,Z2097,Z3007⟩,⟨(R (R Z507 u66 66) u76 76),Z1425,Z2255,Z3488⟩,⟨(R u18 Z894 18),Z1789,(R (R Z2484 u111 111) u128 128),Z3738⟩,⟨(R u18 Z1094 18),Z1965,(R u62 Z2755 62),Z3882⟩⟩,⟨⟨⟨Z333,Z4124,Z333,Z333⟩,Z1288,(R u98 Z2145 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u12 Z575 12),(R u62 (R u29 Z1504 29) 62),(R u125 Z2308 125),Z3547⟩,⟨Z948,(R u98 Z1828 98),(R (R Z2616 u55 55) u59 59),Z3784⟩,⟨(R (R Z1155 u31 31) u55 55),Z2011,Z2871,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z3971 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1192,Z2046,Z2922⟩,⟨⟨Z399,Z4165,Z399,Z399⟩,(R (R Z1367 u31 31) u59 59),(R Z2194 u59 59),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z694,(R Z1628 u31 31),Z2359,Z3619⟩,⟨(R u82 Z999 82),Z1888,Z2678,Z3832⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4041,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1216,Z2067,(R Z2962 u123 123)⟩,⟨(R u65 Z447 65),Z1401,(R u12 Z2230 12),Z3333⟩,⟨(R u12 Z794 12),(R u98 Z1739 98),Z2435,Z3688⟩,⟨Z1052,(R u98 Z1936 98),(R (R Z2724 u55 55) u61 61),Z3864⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4108,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1236 29),Z2106,Z3085⟩,⟨(R u12 Z521 12),Z1438,(R Z2271 u76 76),Z3496⟩,⟨(R u82 Z910 82),(R Z1794 u97 97),Z2499,Z3756⟩,⟨(R u82 Z1109 82),(R Z1982 u55 55),(R u62 Z2768 62),Z3886⟩⟩,⟨⟨⟨(R Z347 u79 79),Z4130,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1303 18),(R u98 Z2154 98),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z618,(R u62 (R u29 Z1509 29) 62),(R u125 Z2321 125),Z3575⟩,⟨Z960,(R u98 Z1838 98),Z2624,Z3791⟩,⟨Z1167,Z2019,(R Z2880 u55 55),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3952,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1180 u95 95) u119 119),Z2028,Z2898⟩,⟨⟨Z353,Z4138,Z353,Z353⟩,(R u82 Z1325 82),(R u98 Z2163 98),(R u62 Z3194 62)⟩,⟨(R u29 Z637 29),Z1538,(R u62 Z2332 62),Z3591⟩,⟨(R Z966 u81 81),Z1852,(R (R Z2645 u119 119) u123 123),Z3805⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z3978 u15 15) u79 79),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1200,Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨Z405,(R (R Z1389 u95 95) u123 123),Z2205,(R u63 Z3271 63)⟩,⟨Z719,Z1644,(R Z2376 u126 126),Z3641⟩,⟨(R u82 Z1011 82),(R Z1901 u97 97),Z2690,Z3840⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4067,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1224,Z2083,(R u62 Z2972 62)⟩,⟨Z459,(R u12 Z1410 12),Z2240,Z3384⟩,⟨Z818,Z1764,Z2460,Z3719⟩,⟨(R (R Z1071 u81 81) u93 93),(R u98 Z1944 98),Z2736,Z3875⟩⟩,⟨⟨⟨Z306,Z4114,Z306,Z306⟩,(R Z1259 u17 17),Z2117,(R Z3094 u59 59)⟩,⟨Z558,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2280,Z3536⟩,⟨Z926,(R u34 Z1802 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3761⟩,⟨(R u82 Z1120 82),Z1991,Z2795,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3958,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1185,Z2039,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z379,Z4155,Z379,Z379⟩,Z1337,Z2174,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z653,(R (R Z1550 u93 93) u126 126),(R u62 Z2341 62),Z3596⟩,⟨(R u18 Z972 18),Z1872,Z2653,Z3816⟩⟩,⟨⟨⟨Z194,Z4025,Z194,Z194⟩,Z1208,Z2058,Z2946⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3317⟩,⟨Z723,(R (R Z1654 u95 95) u128 128),(R u63 Z2385 63),Z3668⟩,⟨Z1027,(R u34 Z1910 34),(R Z2696 u114 114),Z3854⟩⟩,⟨⟨⟨Z244,Z4073,Z244,Z244⟩,Z1228,Z2091,Z2994⟩,⟨Z478,(R u12 Z1414 12),Z2250,Z3452⟩,⟨(R (R Z825 u76 76) u79 79),Z1779,Z2476,Z3733⟩,⟨(R u18 Z1077 18),Z1955,(R u125 Z2746 125),Z3879⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4120,(R Z322 u15 15),(R Z322 u15 15)⟩,(R (R Z1282 u81 81) u93 93),(R u34 Z2128 34),Z3113⟩,⟨(R (R Z563 u76 76) u79 79),(R u29 Z1501 29),(R Z2299 u61 61),Z3542⟩,⟨Z937,Z1824,Z2598,Z3765⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),(R (R Z2804 u114 114) u126 126),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z3966 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1189,Z2043,Z2912⟩,⟨⟨Z388,Z4160,Z388,Z388⟩,(R (R Z1363 u31 31) u59 59),Z2183,(R u63 Z3235 63)⟩,⟨(R (R Z670 u79 79) u93 93),Z1618,(R u62 Z2349 62),Z3616⟩,⟨(R u18 Z985 18),Z1881,Z2664,Z3829⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1213,Z2062,(R u125 Z2956 125)⟩,⟨(R u65 Z441 65),Z1398,Z2226,Z3327⟩,⟨(R u12 Z790 12),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z2396 63),Z3683⟩,⟨Z1039,(R u34 Z1922 34),Z2710,Z3861⟩⟩,⟨⟨⟨Z276,Z4077,Z276,Z276⟩,Z1233,Z2100,(R (R Z3016 u114 114) u126 126)⟩,⟨(R (R Z509 u66 66) u76 76),Z1427,Z2257,Z3489⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1790,(R (R Z2485 u111 111) u128 128),Z3739⟩,⟨(R u82 Z1103 82),Z1969,(R u62 Z2761 62),Z3883⟩⟩,⟨⟨⟨Z336,Z4127,Z336,Z336⟩,(R u18 Z1290 18),(R u98 Z2148 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u12 Z585 12),(R u29 Z1506 29),(R u125 Z2310 125),Z3553⟩,⟨Z950,(R u98 Z1829 98),(R (R Z2619 u55 55) u59 59),Z3786⟩,⟨Z1156,Z2013,Z2872,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z3972 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,Z2047,Z2932⟩,⟨Z400,Z1369,(R Z2195 u59 59),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z695,(R Z1629 u31 31),Z2362,Z3620⟩,⟨(R u82 Z1000 82),Z1892,Z2679,Z3833⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1217,Z2070,Z2965⟩,⟨(R u65 Z449 65),Z1403,Z2231,Z3335⟩,⟨(R u12 Z795 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2440,Z3697⟩,⟨Z1053,(R u98 Z1937 98),(R (R Z2726 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4109,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u29 Z1242 29),(R Z2112 u97 97),Z3086⟩,⟨(R u12 Z522 12),(R Z1441 u76 76),(R Z2273 u76 76),Z3498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1795 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3757⟩,⟨(R u82 Z1113 82),(R Z1983 u55 55),(R Z2776 u50 50),Z3896⟩⟩,⟨⟨⟨(R Z348 u79 79),Z4131,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1316 82),(R u98 Z2157 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u29 Z624 29),(R u62 (R u29 Z1510 29) 62),(R u125 Z2322 125),Z3577⟩,⟨Z961,(R u98 Z1839 98),Z2630,Z3792⟩,⟨(R Z1176 u95 95),Z2020,(R Z2881 u55 55),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),Z2029,Z2901⟩,⟨⟨Z361,Z4139,Z361,Z361⟩,(R u82 Z1328 82),Z2166,(R u62 Z3195 62)⟩,⟨(R u29 Z638 29),Z1540,Z2333,Z3593⟩,⟨(R Z967 u81 81),Z1855,(R (R Z2646 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z3979 u15 15) u79 79),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1201,Z2055,(R u125 Z2943 125)⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),Z2211,(R u63 Z3272 63)⟩,⟨Z720,Z1646,(R Z2378 u126 126),Z3654⟩,⟨(R u82 Z1012 82),(R Z1903 u97 97),Z2691,Z3841⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4068,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1225,(R Z2086 u33 33),(R u62 Z2977 62)⟩,⟨(R u12 Z460 12),(R u12 Z1411 12),(R u12 Z2241 12),Z3397⟩,⟨Z819,Z1766,Z2461,Z3721⟩,⟨(R (R Z1074 u81 81) u93 93),(R u98 Z1948 98),(R u125 Z2743 125),Z3876⟩⟩,⟨⟨⟨Z310,Z4115,Z310,Z310⟩,Z1264,(R u34 Z2119 34),(R Z3096 u59 59)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2283,Z3538⟩,⟨Z934,(R u34 Z1810 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3762⟩,⟨Z1126,Z1997,(R (R Z2800 u114 114) u126 126),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1186,Z2040,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z381,Z4156,Z381,Z381⟩,Z1341,Z2175,(R u62 (R Z3199 u61 61) 62)⟩,⟨(R (R Z665 u79 79) u93 93),(R (R Z1551 u93 93) u126 126),(R u62 Z2343 62),Z3613⟩,⟨(R u18 Z974 18),(R Z1874 u33 33),Z2654,Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1210,Z2059,Z2947⟩,⟨(R u1 Z424 1),Z1394,(R (R Z2222 u111 111) u123 123),Z3318⟩,⟨Z777,(R (R Z1655 u95 95) u128 128),(R u63 Z2388 63),Z3670⟩,⟨(R u29 Z1032 29),(R u34 Z1911 34),(R Z2697 u114 114),Z3858⟩⟩,⟨⟨⟨Z247,Z4074,Z247,Z247⟩,Z1229,Z2093,Z2995⟩,⟨Z491,Z1421,Z2252,Z3456⟩,⟨(R (R Z828 u76 76) u79 79),Z1780,Z2479,Z3735⟩,⟨(R u18 Z1081 18),Z1958,(R Z2749 u119 119),Z3880⟩⟩,⟨⟨⟨Z329,Z4121,Z329,Z329⟩,(R (R Z1286 u81 81) u93 93),(R u34 Z2131 34),Z3117⟩,⟨(R u12 Z569 12),(R u29 Z1502 29),(R Z2300 u61 61),Z3543⟩,⟨(R Z940 u17 17),(R u98 Z1826 98),Z2604,Z3773⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),(R (R Z2805 u114 114) u126 126),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z3969 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1190,Z2044,Z2920⟩,⟨⟨Z389,Z4162,Z389,Z389⟩,(R (R Z1364 u31 31) u59 59),(R Z2191 u59 59),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z671,Z1620,Z2356,Z3617⟩,⟨(R u82 Z997 82),Z1882,Z2665,Z3830⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1214,Z2063,(R u125 Z2957 125)⟩,⟨(R u65 Z443 65),Z1399,Z2228,Z3328⟩,⟨Z792,(R u98 Z1735 98),(R u63 Z2399 63),Z3684⟩,⟨(R u29 Z1043 29),(R u34 Z1923 34),(R (R Z2721 u55 55) u61 61),Z3862⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4104,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1234,Z2102,(R (R Z3017 u114 114) u126 126)⟩,⟨Z512,Z1429,Z2261,Z3491⟩,⟨(R u82 Z906 82),Z1791,(R (R Z2486 u111 111) u128 128),Z3741⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),(R u62 Z2762 62),Z3884⟩⟩,⟨⟨⟨Z342,Z4128,Z342,Z342⟩,(R u18 Z1297 18),(R u98 Z2151 98),(R Z3121 u123 123)⟩,⟨(R u12 Z588 12),(R u62 (R u29 Z1507 29) 62),(R u125 Z2312 125),Z3572⟩,⟨Z951,(R u98 Z1836 98),(R (R Z2620 u55 55) u59 59),Z3787⟩,⟨Z1158,Z2016,Z2875,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),(R (R Z3975 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,Z2051,(R (R Z2933 u59 59) u61 61)⟩,⟨Z401,Z1370,(R Z2196 u59 59),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z699,(R Z1630 u31 31),Z2364,Z3632⟩,⟨(R u82 Z1007 82),Z1893,Z2680,Z3835⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2076,(R u62 Z2966 62)⟩,⟨(R u65 Z450 65),(R u12 Z1404 12),(R u12 Z2233 12),Z3337⟩,⟨(R u12 Z796 12),Z1746,Z2456,Z3706⟩,⟨Z1059,(R u98 Z1938 98),(R u125 Z2731 125),Z3868⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4110,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u29 Z1247 29),(R Z2114 u97 97),Z3091⟩,⟨Z528,(R Z1444 u76 76),(R Z2275 u76 76),Z3500⟩,⟨Z917,(R Z1796 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3758⟩,⟨(R u82 Z1114 82),(R Z1984 u55 55),Z2782,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z350 u79 79),Z4135,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u82 Z1319 82),(R u98 Z2158 98),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z625,(R u62 Z1513 62),(R Z2324 u111 111),Z3578⟩,⟨Z962,(R u98 Z1840 98),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R (R Z1177 u95 95) u119 119),Z2021,(R Z2883 u55 55),Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
