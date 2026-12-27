import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2398164 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 7852236853) (lf 1859683) (lf 3440993)) (node (lf 79724190736521) (lf 98531217821732469624815622) (lf 68727060930637) (lf 119856431841296)) (node (lf 121506572230797) (lf 62127843434513) (lf 1693423836756607080) (lf 16241279011)) (node (lf 15637815465) (lf 16711950537) (lf 3162407) (lf 14362124374))) (node (node (lf 11208351879) (lf 136901614182553) (lf 1612345848116297798) (lf 3457387)) (node (lf 14161207443) (lf 1646791) (lf 62129454063665) (lf 113259898847256)) (node (lf 2214830097) (lf 120410953392339) (lf 139104127525053) (lf 16107044910)) (node (lf 4094009387) (lf 12765570287955624935450) (lf 3359035) (lf 126458870415456))) (node (node (lf 2885902347) (lf 68723570860061) (lf 66528037642281) (lf 3506547)) (node (lf 10256777027746147745798) (lf 129207314800843) (lf 1666395641519816754) (lf 113260167282716)) (node (lf 319523) (lf 7852499029) (lf 8657969249) (lf 16912449590)) (node (lf 25841409253391) (lf 68725987057749) (lf 3227973) (lf 138553901154406))) (node (node (lf 94567664820362) (lf 680003) (lf 58830516477995) (lf 3539325)) (node (lf 50031738707987) (lf 44535523139599) (lf 112434528969722038816768052) (lf 1335354)) (node (lf 30239724216359) (lf 12617996332616565440534) (lf 3162383) (lf 15033172035)) (node (lf 132503030800529) (lf 1135030266232520916) (lf 3293523) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 16443154611) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 720655664502898824) (lf 127008023060679) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 8117414157133615939724) (lf 1728595) (lf 16712114409) (lf 16912449571)) (node (lf 32438747504683) (lf 1117015867253227720) (lf 3359023) (lf 133055269191766))) (node (node (lf 13356032135) (lf 33539064422427) (lf 128108608643271) (lf 3244397)) (node (lf 7748434236364146507923) (lf 1646729) (lf 13577380161131920359472) (lf 10201374744)) (node (lf 6509830161) (lf 120410819158163) (lf 139104060407996) (lf 475190)) (node (lf 7315365933) (lf 120410684874907) (lf 3522875) (lf 136354475212896))) (node (node (lf 13624254603) (lf 8389107741) (lf 136905372803303) (lf 3342709)) (node (lf 14429659287) (lf 128657491869899) (lf 134156727894226) (lf 10469810204)) (node (lf 1368227) (lf 14295916693) (lf 3187075) (lf 14630469690)) (node (lf 1360112928808026126) (lf 68725987057693) (lf 3162439) (lf 138554169589866))) (node (node (lf 43433863536651) (lf 696397) (lf 1630361895557480490) (lf 3441023)) (node (lf 10537361555) (lf 12322848423588720590862) (lf 136905641320661) (lf 14362632278)) (node (lf 56628003266567) (lf 118211594469526) (lf 3293463) (lf 117661569302606)) (node (lf 32439284441139) (lf 6510338135) (lf 3424599) (lf 32439284441139)))) (node (node (node (lf 1105927) (lf 16443220149) (lf 133056612294818) (lf 3457383)) (node (lf 1812127763) (lf 127007486173319) (lf 139104396091565) (lf 138548129792016)) (node (lf 1319063) (lf 63227623530515) (lf 68727329366109) (lf 548910)) (node (lf 58827026554891) (lf 1794139) (lf 3506479) (lf 14630559834))) (node (node (lf 110510650499207) (lf 1414163272302936090) (lf 127558852591782) (lf 3441009)) (node (lf 99516339658901) (lf 58829174317131) (lf 16175136944) (lf 133051108442136)) (node (lf 15100813469) (lf 133605092909203) (lf 25636634718) (lf 14630469686)) (node (lf 15906218155) (lf 120960977551514) (lf 3408193) (lf 16107044965))) (node (node (lf 11476885643) (lf 138551150149804) (lf 136904835915945) (lf 3424633)) (node (lf 84122774184073) (lf 5436448843) (lf 133605831098546) (lf 133051376877596)) (node (lf 434217) (lf 16443482325) (lf 3285391) (lf 15704342586)) (node (lf 62125695688745) (lf 123709890977949) (lf 3162443) (lf 136355683172466))) (node (node (lf 113809185431691) (lf 1630279) (lf 129758144315562) (lf 83572547584016)) (node (lf 120407060603019) (lf 13893189774) (lf 134706483601589) (lf 15033720928)) (node (lf 1384489) (lf 15101255881) (lf 3178785) (lf 126457662455886)) (node (lf 63225878470707) (lf 6376054863) (lf 3359067) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 170427993702422) (lf 958565) (lf 3342697)) (node (lf 5570256915) (lf 1035945575462789254) (lf 1974385) (lf 10200924184)) (node (lf 1237135) (lf 63228026183699) (lf 14020102025498824769596) (lf 15033172014)) (node (lf 94569476931722) (lf 52232909840411) (lf 3408183) (lf 133055537627226))) (node (node (lf 1138699) (lf 4094124077) (lf 62129454243881) (lf 3539313)) (node (lf 47830433718291) (lf 58829979607051) (lf 64329148555315) (lf 10940022812)) (node (lf 88521223381137) (lf 1089990970819895442) (lf 1056893) (lf 15704342582)) (node (lf 12684992653) (lf 53332555817037) (lf 3522881) (lf 128658296356966))) (node (node (lf 1155085) (lf 1441222253529661472) (lf 1117020816129196200) (lf 3375485)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 66528306159669) (lf 1335342)) (node (lf 1482921) (lf 1540282755446358086) (lf 3449251) (lf 16912449594)) (node (lf 7583703085) (lf 139103322218709) (lf 3457359) (lf 7583703085))) (node (node (lf 13892706443) (lf 47834057990151) (lf 62129722712141) (lf 9664118800)) (node (lf 1286173) (lf 62127843434573) (lf 1135043461982863540) (lf 15704342563)) (node (lf 12416524455) (lf 16711868569) (lf 3227941) (lf 136353267253326)) (node (lf 98968060313746) (lf 12987084341976450695200) (lf 3244381) (lf 98968060313746))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 63229100089443) (lf 3490145)) (node (lf 97316511015053) (lf 118211393167559) (lf 68727060930605) (lf 123154966773776)) (node (lf 6936696433977169445004) (lf 62128917192781) (lf 1693423836756607080) (lf 16241680498)) (node (lf 15637881001) (lf 15101141145) (lf 3244331) (lf 126458199326806))) (node (node (lf 13355835527) (lf 136351858458792) (lf 1612345848116297766) (lf 3506539)) (node (lf 12013756563) (lf 15638012103) (lf 13577380161132188991568) (lf 117657945423896)) (node (lf 6509830173) (lf 133605092925651) (lf 139104597410012) (lf 16241279022)) (node (lf 7315234859) (lf 12765570287405265141786) (lf 3391803) (lf 128657893703776))) (node (node (lf 5033385995) (lf 4094074909) (lf 108807456308923179341512744) (lf 3539315)) (node (lf 10268893331) (lf 120410416439435) (lf 1666395641519685682) (lf 117658213859356)) (node (lf 352291) (lf 1745107) (lf 1056881) (lf 548922)) (node (lf 1360113478899417126) (lf 53332555767837) (lf 3260741) (lf 131957099724906))) (node (node (lf 94568470126730) (lf 811075) (lf 1630362445917470794) (lf 3359103)) (node (lf 50031738707979) (lf 52232104534031) (lf 112434676543674628493180980) (lf 13825064995)) (node (lf 56628540153895) (lf 14430134471) (lf 3211535) (lf 15435874371)) (node (lf 97318323159184) (lf 1008927827197329564) (lf 3342675) (lf 97318323159184)))) (node (node (node (lf 1335435) (lf 12685090997) (lf 133606435250403) (lf 3342691)) (node (lf 792721505079378060) (lf 118210990497927) (lf 139104396091627) (lf 131951059927056)) (node (lf 8117414155484147122316) (lf 50033618231379) (lf 16712114361) (lf 16912769148)) (node (lf 58827026571307) (lf 1008923978503880856) (lf 3408175) (lf 136353804124246))) (node (node (lf 7305658333200028598407) (lf 32439015923739) (lf 127558852821190) (lf 3342701)) (node (lf 86321931657363) (lf 15638012041) (lf 16175169768) (lf 126454038577176)) (node (lf 10625756950164750401552) (lf 133604958691475) (lf 1139544861982818492) (lf 548918)) (node (lf 90673421238059478307651596) (lf 120960977617098) (lf 3277117) (lf 138553498501216))) (node (node (lf 10403045515) (lf 95509714816837451367415836) (lf 132506789404873) (lf 3252619)) (node (lf 14429642899) (lf 119860593516682) (lf 134156727894194) (lf 126454307012636)) (node (lf 1400995) (lf 1810645) (lf 3195139) (lf 15033172026)) (node (lf 1450033) (lf 105181121517887267174711324) (lf 3211591) (lf 133057014022256))) (node (node (lf 43433863536647) (lf 11953940565911115726914) (lf 130307900334283) (lf 3473791)) (node (lf 10537361547) (lf 12322848423038629232654) (lf 136905641320629) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 15101255893) (lf 3162395) (lf 119860592590926)) (node (lf 63225610018867) (lf 6510338127) (lf 3473751) (lf 63225610018867)))) (node (node (node (lf 1543626759) (lf 16443154581) (lf 827491) (lf 3539303)) (node (lf 3422740499) (lf 127008023044231) (lf 131957302050988) (lf 85772107743256)) (node (lf 1319055) (lf 63228026216531) (lf 68727329235005) (lf 13825065006)) (node (lf 58827831861259) (lf 51133398278219) (lf 3522863) (lf 126458467762266))) (node (node (lf 92919001391241) (lf 1414162721943142426) (lf 127008761233574) (lf 3457393)) (node (lf 954862087250813074) (lf 58829979639883) (lf 132506990739632) (lf 136349643374616)) (node (lf 10805780625) (lf 133605361344659) (lf 8658067577) (lf 15033172022)) (node (lf 12685025453) (lf 120410617757850) (lf 3440961) (lf 16241279077))) (node (node (lf 13624369291) (lf 4094042145) (lf 136905372803273) (lf 3449251)) (node (lf 10268893321) (lf 6241755211) (lf 2007157) (lf 136349911810076)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3293443) (lf 16107044922)) (node (lf 3288719377) (lf 139103053766869) (lf 3244363) (lf 138554706460786))) (node (node (lf 9731956871) (lf 47834058006599) (lf 129207784521898) (lf 85771570872336)) (node (lf 14698111123) (lf 13893157006) (lf 139104933028053) (lf 1335397)) (node (lf 3288670247) (lf 16711950551) (lf 3244321) (lf 128656685744206)) (node (lf 63225610002451) (lf 1843297) (lf 3391835) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 170427993604118) (lf 1892455) (lf 3359083)) (node (lf 14161191059) (lf 1646665) (lf 62129722695761) (lf 10200989720)) (node (lf 87971266216078) (lf 102157552558725185994768402) (lf 14020102025498287898684) (lf 827438)) (node (lf 128654404575394) (lf 50033349713947) (lf 3424567) (lf 136354072559706))) (node (node (lf 1812062219) (lf 4094124061) (lf 66527500755017) (lf 3359091)) (node (lf 47832447000599) (lf 99739700883462732043010058) (lf 64329148424243) (lf 10469359644)) (node (lf 123705863938193) (lf 1744981) (lf 8658034801) (lf 16107044918)) (node (lf 15906349229) (lf 68725987057755) (lf 3547567) (lf 131956831289446))) (node (node (lf 86321394720907) (lf 175930450772000) (lf 1117024664621220008) (lf 3391869)) (node (lf 1269787) (lf 7315628109) (lf 68727329415221) (lf 442403)) (node (lf 1482925) (lf 1540282755446358038) (lf 3482023) (lf 13825065027)) (node (lf 7583703081) (lf 123709890928797) (lf 3490127) (lf 7583703081))) (node (node (lf 13892706439) (lf 56630151012359) (lf 62129722712109) (lf 9664151568)) (node (lf 121506840682651) (lf 53331750412361) (lf 1117027414004367540) (lf 15704809578)) (node (lf 15637749927) (lf 16711950549) (lf 3260709) (lf 138552290541646)) (node (lf 133052988022946) (lf 106390194929471084095471648) (lf 3342685) (lf 133052988022946))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 97316511015049) (lf 127007486189767) (lf 110016382146554406048989228) (lf 9664503824)) (node (lf 8117288054694580748428) (lf 62128917192777) (lf 206716776947828) (lf 16643981347)) (node (lf 15637749897) (lf 16711950489) (lf 3309867) (lf 128657222615126))) (node (node (lf 11208417415) (lf 33539064487979) (lf 1612345848116068390) (lf 3539307)) (node (lf 14161240211) (lf 13490512009) (lf 13577380161132188991536) (lf 119856968712216)) (node (lf 2214797329) (lf 118211795902611) (lf 139104597409980) (lf 16643981358)) (node (lf 4094042157) (lf 121510733439179) (lf 3440955) (lf 131956428636256))) (node (node (lf 5033517067) (lf 8389107765) (lf 108807751456828358694338600) (lf 3277173)) (node (lf 118207768879251) (lf 129206509461643) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 417827) (lf 14832804051) (lf 1056865) (lf 13825065018)) (node (lf 1360113478899417102) (lf 68725987057741) (lf 3293509) (lf 133056611369066))) (node (node (lf 1171471) (lf 630857) (lf 1630362445917470762) (lf 3383707)) (node (lf 10404224881745549475850) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 13825761358)) (node (lf 30239724199943) (lf 14430036119) (lf 3490065) (lf 15704342595)) (node (lf 131953275011240) (lf 1135030266232471708) (lf 3359063) (lf 131953275011240)))) (node (node (node (lf 1335443) (lf 16443187381) (lf 128658297348258) (lf 3359079)) (node (lf 792721505079378056) (lf 127008023109831) (lf 132507057873069) (lf 133050571571216)) (node (lf 8117414157133615890572) (lf 63227757764691) (lf 136905574121656) (lf 442414)) (node (lf 32438747488267) (lf 1117010369560772760) (lf 3440943) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 1414163272303001642) (lf 127558852821158) (lf 3285391)) (node (lf 99516339626131) (lf 1663051) (lf 132506990739632) (lf 128653061865496)) (node (lf 10805813401) (lf 133605361377491) (lf 1139544861982818492) (lf 13825065014)) (node (lf 11879686315) (lf 990912328639266970) (lf 3350935) (lf 15435874405))) (node (node (lf 11476787339) (lf 139100905971869) (lf 132506789404841) (lf 3375481)) (node (lf 14429642887) (lf 128656686538890) (lf 134156727763122) (lf 128653330300956)) (node (lf 1466531) (lf 2007253) (lf 3227907) (lf 827450)) (node (lf 3288719405) (lf 123709890978005) (lf 3293511) (lf 136355548954736))) (node (node (lf 9961593089371192508422) (lf 1745097) (lf 129758144512202) (lf 3506559)) (node (lf 14698127515) (lf 113813078204559) (lf 139104664576213) (lf 14631067738)) (node (lf 92370185240710) (lf 16711868629) (lf 3244315) (lf 123159127523406)) (node (lf 63225475784723) (lf 6376087639) (lf 3490135) (lf 63225475784723)))) (node (node (node (lf 2617368583) (lf 30239992635415) (lf 860261) (lf 3211625)) (node (lf 5570224147) (lf 963883583378350214) (lf 138554371817644) (lf 10200834072)) (node (lf 1269911) (lf 50033618214931) (lf 14020102025498824900700) (lf 14362001454)) (node (lf 90067113590792198824411146) (lf 51133398278171) (lf 3277107) (lf 128657491050586))) (node (node (lf 110511187435657) (lf 1548349) (lf 1908841) (lf 3482023)) (node (lf 1237015) (lf 50033081278475) (lf 1990771) (lf 138548666662936)) (node (lf 15100813465) (lf 981902380739747986) (lf 8658067569) (lf 827446)) (node (lf 11879686285) (lf 1810525) (lf 3473729) (lf 16643981413))) (node (node (lf 13624500363) (lf 175930450870320) (lf 136905372803241) (lf 3187075)) (node (lf 12416393367) (lf 7315497035) (lf 68727597867123) (lf 138548935098396)) (node (lf 1417379) (lf 52232641470487) (lf 3326211) (lf 16241279034)) (node (lf 7583703087) (lf 121510733455517) (lf 3342667) (lf 138555109113976))) (node (node (lf 113809185431687) (lf 56630687899719) (lf 1941613) (lf 10939924496)) (node (lf 14698111115) (lf 113813011087502) (lf 139104933028021) (lf 15435874339)) (node (lf 7046832169) (lf 16711868617) (lf 3178789) (lf 131955220676686)) (node (lf 92487031319405306755432466) (lf 53332555735073) (lf 3440987) (lf 92487031319405306755432466)))) (node (node (node (lf 13355786375) (lf 1396146124410372118) (lf 57731273482311) (lf 3391851)) (node (lf 10403111059) (lf 7047028807) (lf 62129722695729) (lf 10201022488)) (node (lf 1318945) (lf 102158438002440724053245970) (lf 139104664527069) (lf 15435874350)) (node (lf 1417261) (lf 12765570287955625001034) (lf 3473719) (lf 138553095848026))) (node (node (lf 2885804043) (lf 8389107771) (lf 66527500754985) (lf 3391859)) (node (lf 47832446984211) (lf 99740291179273090748661770) (lf 63228563054643) (lf 10469425180)) (node (lf 123705863905425) (lf 6241820755) (lf 8658034785) (lf 16241279030)) (node (lf 15906218125) (lf 53332555816989) (lf 3178821) (lf 133056342933606))) (node (node (lf 95117487743115) (lf 581699) (lf 1925227) (lf 3416479)) (node (lf 32437539397643) (lf 1695823) (lf 68727597867093) (lf 1335350)) (node (lf 98967590600866) (lf 1540278906820018198) (lf 3547567) (lf 14362001475)) (node (lf 7583703057) (lf 139103322218653) (lf 3162451) (lf 7583703057))) (node (node (lf 927820697673220230) (lf 56630687883271) (lf 68726792478765) (lf 113259361976336)) (node (lf 86322065875085) (lf 62128917192783) (lf 1135043461982617780) (lf 16107044899)) (node (lf 12416589993) (lf 15101239449) (lf 3309861) (lf 119861129461846)) (node (lf 4094074931) (lf 12987084341976450596896) (lf 3318163) (lf 4094074931))))) (node (node (node (node (lf 1335431) (lf 12148170901) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 6493974569610265067656) (lf 113812943986823) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 206716776947816) (lf 16644333688)) (node (lf 1400875) (lf 16711753881) (lf 3457325) (lf 131955757547606))) (node (node (lf 13355901063) (lf 33539064487963) (lf 1612345298024710182) (lf 3178861)) (node (lf 14161436819) (lf 1908937) (lf 13577380161132188794928) (lf 123155503644696)) (node (lf 6509830169) (lf 133605361361107) (lf 139104597278908) (lf 16912449582)) (node (lf 7315267629) (lf 121510733439131) (lf 3473723) (lf 133055940280416))) (node (node (lf 10403029131) (lf 8389107757) (lf 108807751488355205353373736) (lf 3309941)) (node (lf 10268893319) (lf 129207314768011) (lf 134706483716307) (lf 123155772080156)) (node (lf 811043) (lf 16443416787) (lf 3162371) (lf 14362001466)) (node (lf 1360113478899384334) (lf 53332555702301) (lf 3342661) (lf 136355146301546))) (node (node (lf 43433863553039) (lf 696393) (lf 1630362445917274154) (lf 3408255)) (node (lf 10404368996933625331722) (lf 12322848423588720623630) (lf 139104933028083) (lf 14362001443)) (node (lf 56628540203047) (lf 118211661586583) (lf 3162391) (lf 16241279043)) (node (lf 1466419) (lf 6510338139) (lf 3408215) (lf 1466419)))) (node (node (node (lf 89070240874630) (lf 12685058197) (lf 133056343859362) (lf 3424615)) (node (lf 1204243) (lf 118211393151111) (lf 139104127639725) (lf 136349106503696)) (node (lf 1319067) (lf 63228026200147) (lf 2072701) (lf 475182)) (node (lf 58827831894059) (lf 1117015867118911640) (lf 3457327) (lf 123159932829786))) (node (node (lf 92918464454791) (lf 1414163272303001626) (lf 1044962122311188646) (lf 3375473)) (node (lf 117108525670547) (lf 50033081294923) (lf 16175169712) (lf 131951596797976)) (node (lf 10805813393) (lf 120410953375891) (lf 1056863) (lf 14362001462)) (node (lf 12684992683) (lf 120960977617050) (lf 3375425) (lf 15704342629))) (node (node (lf 13624270987) (lf 139100905906333) (lf 136904835915977) (lf 3408249)) (node (lf 963853893275631750) (lf 128657491845258) (lf 1099011914909499570) (lf 131951865233436)) (node (lf 1859747) (lf 1745045) (lf 3260675) (lf 15435874362)) (node (lf 3288719401) (lf 139103322218715) (lf 3342663) (lf 138554572243056))) (node (node (lf 9731956875) (lf 1736904) (lf 129758144512170) (lf 3539327)) (node (lf 120407060603027) (lf 13893189830) (lf 139104664576181) (lf 15033172003)) (node (lf 126455112851618) (lf 14430150809) (lf 3277083) (lf 13825253454)) (node (lf 32439284424723) (lf 6376087631) (lf 3539287) (lf 32439284424723)))) (node (node (node (lf 4764852231) (lf 170427993702438) (lf 893029) (lf 3309929)) (node (lf 3422773267) (lf 1035941177416278150) (lf 138554573168812) (lf 10939990040)) (node (lf 1269903) (lf 63227757748243) (lf 14020102025498824900668) (lf 14630469678)) (node (lf 90068884532266470469812234) (lf 51133398212635) (lf 3359031) (lf 131956025983066))) (node (node (lf 900812294652502150) (lf 4094124085) (lf 66528037642343) (lf 3506545)) (node (lf 30238247673875) (lf 58829174300683) (lf 64329148555347) (lf 10469269532)) (node (lf 15100813457) (lf 1089988771796639890) (lf 8658067553) (lf 15435874358)) (node (lf 15906250925) (lf 53332555817045) (lf 3506497) (lf 16912449637))) (node (node (lf 7453250302387237781643) (lf 175930450870304) (lf 132506789159081) (lf 3219847)) (node (lf 12416393365) (lf 6241787981) (lf 66528306159701) (lf 376867)) (node (lf 1417385) (lf 47834326425623) (lf 3350935) (lf 16643981370)) (node (lf 62125695688721) (lf 139103053766813) (lf 3359055) (lf 62125695688721))) (node (node (lf 13892722831) (lf 56630687948871) (lf 68727060930667) (lf 9664053264)) (node (lf 981870491076804746) (lf 53331750412365) (lf 139104664330421) (lf 15436374118)) (node (lf 11879653543) (lf 14430052505) (lf 3195173) (lf 133054732320846)) (node (lf 133602810945683) (lf 12987084341976450695248) (lf 3490139) (lf 133602810945683)))) (node (node (node (lf 10134610055) (lf 136901614280857) (lf 57731273252903) (lf 3441003)) (node (lf 12013723795) (lf 7047094345) (lf 62129722499121) (lf 10201096216)) (node (lf 2214830105) (lf 102158438020455122562727954) (lf 139104664395965) (lf 15704342574)) (node (lf 3288703019) (lf 12765570287955625000986) (lf 3522871) (lf 15033213024))) (node (node (lf 5033287691) (lf 68723570860085) (lf 66528037642313) (lf 3424627)) (node (lf 47832446984199) (lf 99740291233316286277107722) (lf 1666395641519816786) (lf 10469457948)) (node (lf 1335331) (lf 7852433491) (lf 1056889) (lf 16643981366)) (node (lf 26941189349415) (lf 68725718605853) (lf 3195205) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 614467) (lf 59930564976683) (lf 3441021)) (node (lf 50031738724379) (lf 44535523139655) (lf 68727597867061) (lf 475171)) (node (lf 1368103) (lf 1540282755446259734) (lf 3383707) (lf 14630469699)) (node (lf 132503030833297) (lf 139103053717661) (lf 3277139) (lf 132503030833297))) (node (node (lf 82209907429036952849072140) (lf 98531217785703672605851654) (lf 59930564993069) (lf 117657408552976)) (node (lf 103914386186381) (lf 53331750412305) (lf 2039929) (lf 16107462768)) (node (lf 11879653513) (lf 16711852185) (lf 3326245) (lf 123159664394326)) (node (lf 7852171315) (lf 15101296800) (lf 3375457) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5e0ee81d50ced 0x1f6617e83eb05c9 0x16323edc6650c19 0x10dc3d447dd8ca6) (w 0x19942d747df8f42 0x16e62ae85b88fc3 0x194c32847e384b6 0x18c23f3c5b30fcb)) (q (w 0x10aa318c6510ca6 0xddc13747e98816 0x1fb633285888fd7 0x1402300c6530c01) (w 0x198c29847ef886e 0x199432647f18abe 0x156432885048fe7 0x1fd633286628ca3))) (q (q (w 0xff43fbc5310bfe 0x1fee3ed864c8ff3 0x18422d0c6650b41 0x1ffe21387fd8ab6) (w 0x14c43fac7f50c99 0x16263f085889003 0xeaa3f9c7f30b2d 0x5ec22d48038582)) (q (w 0x2016332862e88b7 0x121c2e0864b0c51 0x18142b2448784d6 0x201e0b381c28acb) (w 0x1b3a404c1d504b5 0x14c2405c797077a 0x8ec367480d8cda 0x20461388358901f)))) (q (q (q (w 0x204e1f383e90ef9 0x204c3bf83ed0f1d 0x20560c781c49027 0x162440bc23d04a9) (w 0x145a40cc1d50386 0x206e29984df047e 0x7460e884410949 0x183625188050c19)) (q (w 0x149240ec20303f1 0x16ba40fc1af0362 0x122c25548218b42 0x209627384cc9047) (w 0x180a413c6e9001d 0x20ae2db88298c0a 0x176a2ecc6350bb1 0x20b62c885db8c0a))) (q (q (w 0x16c22acc5590b35 0x17c2417c65b0cba 0x20c62ff85f18cca 0x1d2a2d1c65d0b45) (w 0x14e43d548338a8a 0x20de2a2878e906b 0x3a376c6ed001d 0x1bc4007470b8e16)) (q (w 0x1b86370800e8de3 0x171a41cc0e901d6 0x20ee2bf826b0aae 0x14c241ec28d05dd) (w 0xdf4137483f8cd2 0xf6413748418706 0x1fae1b787ea9087 0x21161f783f10ef9))))) (q (q (q (q (w 0x211e37680790ed5 0x71c424c55b0b1d 0x1e43b6484b8b6a 0x1e4007484d8de2) (w 0x21341f486e90ed2 0xfac1f8877e909f 0x1c52427c84f10a3 0x3a429c71907d2)) (q (w 0x1e7242ac0f301ea 0x165a42bc7ab07ce 0x1f9c28248598cca 0x217642c85ae90b7) (w 0x79c117485f8436 0x218e1e783fe90c3 0x1792432c6530bd1 0x219e32685e58cca))) (q (q (w 0x19aa36ec6dd001d 0x14c42c788698c6a 0x164a435c1c70b1f 0x21b60e385938aba) (w 0x17942ff486f8bde 0x21ce32e865a90e3 0x15ec0fa85510b29 0x1546374815c83eb)) (q (w 0x15fa2cac5bd04d5 0x9622abc1530aae 0xfa43a3457f9056 0x168c2cc46e98e96) (w 0x21de27384ca90eb 0x96243cc40b08dd 0x19942eb487b9096 0x17ca43fc5ff10fb)))) (q (q (q (w 0x22062f385f38cba 0x1e2a441c28305e5 0x210c1ff48858a7e 0x1e1c2248782910f) (w 0x14ec2a087a89113 0x151429f87a89117 0x166e3ee859a911b 0x210a3eec21b038e)) (q (w 0x8ec36a488f8896 0x1f843314891847a 0x1b2a449c53104b2 0x1c9a44ac74f0476) (w 0x3a44bc6bb0492 0x1b9400748998db2 0x5dc0bd84b08dcb 0x19b6302866c9137))) (q (q (w 0x222c3d2853d0f99 0x227615384b09117 0x11c244fc55b0c65 0x186a450c1af0376) (w 0x18c428348a38cca 0xa4417946318946 0x229e0e9825a914b 0x14bc0e9884b04b5)) (q (w 0x18fe329863e9153 0x12b2455c6650c75 0xa3c17948ad88ea 0x95c3f0861a915f) (w 0x1f860be81e28c37 0x1dc0b388a90d01 0xfac1f3876b0e2e 0x20bc12b48b180ca)))))) (q (q (q (q (q (w 0x59c45448b38a32 0x22de3268506916b 0x22e606680cb001d 0x208612b8821045d) (w 0x1e3a45dc1291151 0x151a45ec76d07de 0x42ba88bf8caa 0x62c0c888c182a6)) (q (w 0x231621a85029187 0x19ea463c4d70a09 0x18f2464c74500ee 0x1934282463d8cba) (w 0x14bc31d855f1197 0x8643f985048c77 0x14bc31d84c306aa 0x18ee0c781c886ab))) (q (q (w 0x1fce0e2858904b1 0x233629781d3047a 0x151e2a485470001 0x8622a4c6510cbd) (w 0xbca2cbc55f0b2e 0x3cc3784651804e 0x233e32e858a8cbf 0x1dda0b7c14902dd)) (q (w 0x1cb2468c7a707d6 0x1eaa469c73307d6 0x1daa46ac77b07d6 0x22f645e83e707d6) (w 0x72246bc04d0331 0x15742d448d982ce 0x236e23a851a8abb 0x103a46ec167084d)))) (q (q (q (w 0x156c2ce440f829e 0x238616082f491bf 0x1da21aac4d506a9 0xb04471c76d07d2) (w 0x141a472c8511026 0x122c23748e7886e 0x175e40285d691d3 0x148a2adc55b0b69)) (q (w 0x8ec410480589a6 0x156c31948218a5e 0x134c11a85268ab7 0x23b643a821691d7) (w 0x2082477c48b0a45 0x7c426248f183e2 0x23d61e9826e91e7 0x214447148f78756))) (q (q (w 0x238e1a684fa90a3 0x23e612b885d0431 0x201625f84751009 0x8b247dc4d30a4d) (w 0x18d4310487590ea 0x148a47ec5a70c43 0x184247fc5290422 0x237e213821711be)) (q (w 0x119a480c1f1045d 0x23f41184903831e 0x11d429148fd88ce 0x241e32e861c920b) (w 0x242e23489098b32 0x243637883eb0dc9 0x14a2487c347066d 0x244e11a891188ea))))) (q (q (q (q (w 0x12aa48ac55d0459 0x233c30e49178896 0x21341f388468c3b 0x211e45e82dd00f6) (w 0x118a467c167042d 0xf9c3a5491988ea 0x11d4255491b8e92 0x247e0e584b0923b)) (q (w 0x24863d083e70f25 0x1dc2491c3510a51 0x1772492c7a107d6 0x249e2de85dd8caa) (w 0x22622e8c6550ba1 0x74c345492980f6 0x24b60ea892b8e42 0x239a495c7d71255))) (q (q (w 0x11dc28d492f8a5e 0x24ce14282f29263 0xdac137493584de 0x9ba49bc3690506) (w 0xcb41d949398686 0x24f623b84a69277 0xbc2307c6530c1d 0xa41b4404b8096)) (q (w 0xd2c137493f804a 0x250e42a83b29283 0x12ac257818108b1 0x251e08783fe928b) (w 0x25261b5837104dd 0xffa4a5c28f06d1 0xd2c1d7494d8262 0x70a4a8c26f129f)))) (q (q (q (w 0x254e10d859b8b36 0x9ba4aac38104dd 0xf3413749578542 0x256e08982f092b3) (w 0x2014231495d87fe 0x257e42c862e900b 0xbca4b0c62108cd 0x1a5c00749638232)) (q (w 0x157c32c851a8d2f 0x445f85bc8abf 0x7bc46045bd84d6 0xfbc39648bf83d2) (w 0xfbc35249658e62 0x100426549678d42 0x1dac1f6876892d3 0x20ec0a94845908a))) (q (q (w 0x25ae1a685229077 0x25b63b983f10f09 0x25be33f83f10cf9 0x25c638983f10e29) (w 0x25ce3c383f10ee9 0x8724bac55d045d 0xfb43c9459b8b36 0x59c2cd49778f06)) (q (w 0x1c541f687168b37 0x1a8c1f686a492f3 0x1e1c1f6879692f7 0x1ccc0ea859a92fb) (w 0x1e8a2cdc7190f4a 0x1c624bfc77307d6 0xa524c0c71307d6 0x15fc1fc49838542))))))) (q (q (q (q (q (q (w 0x261618383fc8aff 0xc9c1d783510991 0x262616082ee930f 0xda24c5c3cf0a4d) (w 0x217412d498d8542 0x2646386898f8432 0x124a0fac1f502a5 0x148c26481bb08d6)) (q (w 0x1fd428249938a4e 0x265626a87f58a62 0x199a4cbc7f707f1 0x14c41ce89998be6) (w 0xf9c29b83bb1337 0xabc15a85bc933b 0xeac02982cc933f 0x92412b49a1875e))) (q (q (w 0x216c12b49a38a72 0x8ac262485b8a7e 0x134c28049a588d2 0x10ac26489a7886a) (w 0x26ae23b84629353 0x26b600e82a5006d 0xff24d7c4490961 0x16f24d8c35f10e2)) (q (w 0x12c24d9c3150616 0x141c0e589b5886a 0xdec4aa49b784b6 0x12ac0db849492ab) (w 0x181440649b98962 0xc8416549bb8bee 0xa341b449bd84de 0x27061dd83a0937f)))) (q (q (q (w 0x1412025c0530095 0x16b42ea49c389aa 0xaf600082bd0aaa 0x13324e2c07705e5) (w 0x21fc17249c783ce 0x134c4e3487f87fa 0x27262458726938f 0x1c824e5c0bb0d31)) (q (w 0x272629d85331392 0x18062f4860107f1 0x1c824e6c2fd0945 0x122c4e7c3fd05fa) (w 0xeec33287270bfe 0x274629889970cc6 0x19b6298866d0bd9 0x265a4e9c6670a61))) (q (q (w 0xeec4cb49d58792 0x196c32e866693af 0x171e2e3826a8cb7 0x108429888690c21) (w 0x141a308c721086e 0x1c8421b84210ff6 0x20bc28d465d8e3a 0x8f409382570ccf)) (q (w 0x122c39383bb0e1e 0x11d41b482710cba 0x3c03c82f4905f 0x1a64417809f06ca) (w 0x100426686d906de 0xdb4392834d0992 0x1834210482f8e2e 0x3c03c82f08c1b))))) (q (q (q (q (w 0x20bc38c8937013e 0x20be36c834d099a 0x14c2434c23d0e1d 0x18cc31a866b8cd6) (w 0x20bc14c82ee8c67 0x10dc17e8630905f 0xfbc09389d08c63 0x25241b787190d32)) (q (w 0x2ec09389b0926f 0xdfc4e5835e9363 0x14c433486530bd2 0x1c7413b83ef0e1a) (w 0x194e1bd87188bd3 0x183621b82fd0c19 0x157a334c6050bd9 0x14c43878663047a))) (q (q (w 0x1c9c1dd83ef0abf 0x9dc30687210916 0x196c28d460d88ea 0x25d4337465b8a62) (w 0x14c42af8395047a 0x1c9c2f683590e1e 0x1974406848b0c0a 0x1324266840103ce)) (q (w 0x9dc1f78475069a 0x1c942f6c71d0e26 0x1c4c49b87150bd2 0x19ba2f4c717105e) (w 0x14c4119865d8aba 0x20be36c88548467 0x17a636c89430bd1 0x1c84400c8010fdd)))) (q (q (q (w 0x24de36c81f890ab 0x11ac4a1c34d0991 0x16ec2cf45e98bd2 0x14c410c866f0b3f) (w 0x1aea4e5c0bb12eb 0x11d42af49d18482 0x252438c855f8776 0x27664a4871907ce)) (q (w 0x265a4edc27105dd 0x8c17749dd824e 0x1fdc1fb49df85e2 0x278e0ad81f893c3) (w 0x277c2f6837b0e49 0x1c544bc855f0e32 0x157e2f4871713b2 0x252c147801f05e9))) (q (q (w 0x1c6431887248bdb 0x17b44a4836d0e26 0xdfc4d886988bdb 0x9dc30682fd0e4a) (w 0x1c7438689df0e26 0x1c5438c848b0e42 0x13b426484010bda 0x1c742f4848b0e42)) (q (w 0x8140fc460d88ea 0x183436c88430a4e 0x17a427684cd000a 0x122c39085ed12f2) (w 0x1c7423a855f0e4e 0x24da2afc7170bd2 0x11ac26484d109e2 0x17a4002855f09e3)))))) (q (q (q (q (q (w 0x17b61a583aa8abf 0x17a400284f10abe 0x157e08e83fe89e3 0x250a2f4c59f0439) (w 0x1c62278c4f10816 0x1c842a0860d92aa 0x1c9c29b86528c63 0x272439286310916)) (q (w 0x1dc33b44f189e2 0xbbc4ef82988ca7 0x272617e84a6926f 0x14c43318665116d) (w 0x13c6278826e916f 0x13c24ecc66d06b1 0xc9c13744f19272 0x279e1a1833493cb))) (q (q (w 0xbc22e0c5c104d5 0xbf44f049e980ee 0x10b4014829493c3 0x27b621a89eb8856) (w 0x116e215845b0865 0x148a4f7c02105e5 0x13417849f189ce 0x22e636c88b893e7)) (q (w 0xfda4fac1290ced 0x9aa438c35f10e2 0x100426445c58b8a 0x13f24fcc4d313ef) (w 0x27ee26484d10412 0x194a4fec11f04ad 0x249c13549ff8252 0x1c9c1dd89dc924f)))) (q (q (q (w 0xd2c1bf89f10d32 0x21a412c46318c62 0xfe430186050b6e 0xdfc34c4a018776) (w 0x12bc0e58a01024e 0x13c41c889790c62 0x280610c870c8c63 0x1084501c4350955)) (q (w 0x17de30285f6940b 0x18c2503c34b13e1 0x13c450387270a6e 0x9bc1b689550e32) (w 0x16a4434822e8c63 0x1c3c298866f0b76 0x79c1a583af01b6 0xf4e1e989f08b53))) (q (q (w 0xb044b885390b51 0x14c22d4c36d0bda 0x16a439345bb8cba 0x13c4318871707a6) (w 0xf4e13784e9099a 0x1c722d4c9450e41 0x18408545ed8c22 0x18c64a285ec8c23)) (q (w 0x146232ec8550e39 0x200c38b485590d2 0x28261a6826e940f 0x16dc505c86904ad) (w 0xeec1fc86030c0a 0x16a22dbc127140e 0x19942ff83fd05fa 0x1c4c09385310cc6))))) (q (q (q (q (w 0x1fac38c86990b6e 0x148c39383d306d6 0x13c4504826f0696 0xc1c32982f28b53) (w 0x198c33285ff07ee 0x1c842f6853104e2 0x1c9427889450776 0x1a644e5870c8b6f)) (q (w 0x16dc38c837d0c07 0x132420088030e2e 0x16a438a84cd03ce 0x13c41a585230e4e) (w 0x16de13783d31412 0x16dc38982770c61 0x1c9427885a90e2a 0x1324200871d07a6))) (q (q (w 0x37c38745a99412 0x16ee2dd822e8b6f 0x662302c10f075d 0xecc02880a313c6) (w 0x25c2318c2c108e2 0x2082329c98106d6 0xdac38c4663823e 0x18c438b897907ce)) (q (w 0x282426685a90ca6 0x16a613784f10db2 0x11bc23680550595 0x194e4ff82f08c63) (w 0xfa440183cd0e31 0x148a332c71512f2 0x278e27686d987b2 0x14cc29e87270e32)))) (q (q (q (w 0x28262918726940f 0x16a2506c3b50776 0x9bc1e98725140e 0x26641cf43d389e2) (w 0xd2c1ff45a98a62 0x281e13b87d89333 0xf4c205894304dd 0x1c9446289ea87a7)) (q (w 0x250e22484aa918b 0xf4a507c2310e1d 0x53c20649399272 0x5b60a4816c881b) (w 0x662208c14f0821 0x52c0cd41998296 0x7ee0a681fa8337 0x20720fcc14d03f1))) (q (q (w 0x1e4494481d829a 0x1fbe29d87ee9253 0x138a221c4150885 0x97414044e38832) (w 0xafe12f82be8503 0x65a15dc25f0575 0x105422241978286 0x111e20a8446888b)) (q (w 0x1382272c41909c9 0x105c24444e18832 0x121620b84848913 0xc6a18fc261063d) (w 0x98418e431b84c2 0x6560a18194863b 0x9fa0b5c14102d5 0x51c203427f84ba)))))))) (q (q (q (q (q (q (q (w 0x10160a38404880f 0x1412204c1470811 0xf9c4e04a118a7a 0x74629d81d09383) (w 0x235a4c2c5411309 0x97c15e48d78296 0x20662a18818857b 0x267a461c1431185)) (q (w 0x15142bf499f84be 0x21fe1f5887e8aff 0x26ca4ebc3e713ad 0xfa443849b384c2) (w 0x154e2a9800090e3 0x22aac5550001 0x1534000454b8a96 0x62a780008a9b))) (q (q (w 0x54a2a7c57502a5 0x15e40a945758aee 0x15e62bd81528aef 0x6aa0a9c57d02a5) (w 0x16fc13541ab8b0e 0x9ae2e1826a8af7 0x6aa298c66f0a61 0x195430341ab8c6a)) (q (w 0x161e32a85c88afb 0x159a2b0c6550ac1 0x19542b545678caa 0x160632a85808ad7) (w 0x15d22a5c6570a95 0x195c2bd45758cae 0x1536325854c8af7 0x17022bbc64b0aed)))) (q (q (q (w 0x18b400045bf8c96 0x15e631685788003 0x15a2135c62d04d5 0x17f42e645698bfa) (w 0x170e2fe85e08b83 0x17122a9c5fd0aa5 0x16b42aa45c58bfa 0x5260a4800e8aab)) (q (w 0x3a0a7c14f001d 0x52c007413f827e 0x5360a6800e8297 0x3a0aac155001d) (w 0x1bdc00745ad8de6 0x1736381800e8b93 0x3a2f0c6ff001d 0x1c1c00745fd8d72))) (q (q (w 0x18b637d800e8c0f 0x572007c675001d 0x2c0ae4007800e 0x36006815c8017) (w 0x10120aec263080d 0x98c204440584c6 0x576209815c880f 0x101a202c4130809)) (q (w 0x14e440b44078826 0x18d629b89d68813 0x16a2325c30913b1 0x14fc39246558b6e) (w 0x55c22c84b08caf 0x19be4a28495036e 0x53233ac40d0991 0x95a0a6c00b000e))))) (q (q (q (q (w 0x24a417946b98476 0xcd405384ca8de7 0x4dc3eb825a8def 0x1bfe4e885188df7) (w 0x129a381c7f10b5d 0x8a423346338c66 0x1c1e3fa87248453 0xd6c3ebc0bb0e19)) (q (w 0x1a644068669102f 0x1414433835a93a3 0x275e2cf821890cf 0x1342509c03b1365) (w 0xe8250ac4cb068e 0xacc40685f70b6e 0xbbc02782ce8b6f 0x3840ca4a1785e6))) (q (q (w 0xdf430187149433 0xd3426681e706d6 0x1884335460384de 0x286e38f87211356) (w 0x151a50ec20503f1 0x17142ca85851432 0x9e413981a305b6 0x11a41ce83a3007a)) (q (w 0x17dc17382e508c6 0x19ac40685d90c42 0xacc36b87110e36 0x287e0dd84929433) (w 0x1b6636c8a218a4e 0x180e13783430c05 0x288e193832312f1 0x36c35d86630e1d)))) (q (q (q (w 0x13341d780ed03ce 0xdf41a689790d32 0xd2c3018a2306d6 0x91c2ab460384de) (w 0x9e413985bc8cc7 0x289618489f69447 0x962513c40108c5 0x10044f64a298cce)) (q (w 0x28ae2aa860a93db 0x155a516c13b07fd 0x1c0c12d4a2f82ea 0x3400388989463) (w 0xc242664a338016 0x10c251bc1e7146b 0x28e6138843502be 0xffa51dc0b50235))) (q (q (w 0x79c4b44a3d826a 0x1c8423b865a92d3 0x11244dc465b8e3e 0x11d40e58a28947f) (w 0x28a622484ab0962 0xaea319c4770c65 0x290e2328a41808a 0x291608f80ed0d75)) (q (w 0xc241d74a0b9416 0xdec32b4a4781b6 0x267a301c60304de 0x16e412b4a498632) (w 0x219e05d88669497 0x95a32ac3130ca9 0x11d42574a4d8e06 0x1c32528c51b149f)))))) (q (q (q (q (q (w 0xa641794a5383e2 0x2956167804f0006 0x204422d4a57926e 0x18f433484bf0802) (w 0x125a408c9d3101a 0x1c7252cc4730362 0x2ec1ad4a5b88b6 0x148c23a84a294bb)) (q (w 0xb9c01d83a294bf 0x298e4a083fe94c3 0x299613c8273133d 0x140230bc5c50c2d) (w 0x1c324f6c4bf13da 0x2932533c4d510ce 0x299c3938527046a 0x95c475850494d3))) (q (q (w 0x17bc2f285b90c9a 0x1a645338727102e 0x15d430a844294cf 0x29b6515840494d7) (w 0xd6423186210bd5 0xc4c15982770806 0xbcc03c82ce94df 0x1a641898a6894e3)) (q (w 0xdac1be834d0e2a 0x25041378a63023a 0x29a630187230e4a 0xbd2505c7031415) (w 0x294c3874a7380ca 0x9c413b8a5a94eb 0x12c4ef889894b7 0x29145264a778752)))) (q (q (q (w 0x282c393898b046a 0xdf41a68699075e 0x9bc53487170686 0x24142314a0b9282) (w 0x16bc26a88a30e4e 0x208412b885b0972 0x1c941ff811d0476 0x1aec15686030e46)) (q (w 0x36c076871f0e1e 0x25c41d583af0cca 0xdac1a1834d12f2 0x19964a0826f1416) (w 0x16bc482c23d04ad 0x474522c7f11417 0x120c240883a94d3 0x20ee23b84a28907))) (q (q (w 0x1996137837b0cc9 0x13cc510ca210a45 0x29ee15683aa94f3 0x282626984d51411) (w 0xda253ec21109f5 0x280c2804a7f8046 0x18fc3f289ec9503 0x14a24f6c65d107e)) (q (w 0x287a53ec52314fa 0xed4506852709e2 0x26ca50fc26f09da 0x1f641738279007a) (w 0x1c6c1598a1908d2 0x274c48382fd0dae 0xbaa50cc80d0bb6 0x102c4a24a8380ca))))) (q (q (q (q (w 0x3845114a8589e2 0x79c184822f06b2 0x64c2008a150992 0x8d4233846304de) (w 0x283429384750e1e 0x1c6c1da83b90682 0xacc26986d70e22 0x118c0d18488950f)) (q (w 0x100431481a388d2 0xbec17b84c90b7e 0xe741fb83090616 0x17cc4838829150e) (w 0x274c406855d10ca 0x1c6c1598531107e 0x134c24c87270e22 0x13c45428630950f))) (q (q (w 0x1c543838a870e3e 0x2a1639187170e26 0xc722bfc1230afd 0x102c52d4a89924e) (w 0xc241ac82770e3a 0x28244f64a5b87a6 0x104048855493db 0x2a2e15984670746)) (q (w 0x24c4cf8a610aa9 0x11d45458405098a 0x17142e3860913da 0x9e41da83b9076e) (w 0xd6c1fb827704e6 0x241c2ed882906b2 0x2034432863f0be6 0x1c8417e883f13a6)))) (q (q (q (w 0x1c4c36b87110e36 0x266a4f6c7150626 0xb7c1fb499b8566 0x17cc4148359073a) (w 0x20fc4e9880d10ca 0xa0600b828094c3 0x2a3617e82e70fb2 0x1c3c11a819f0461)) (q (w 0x134c26c852702a6 0x2a3e1da86d70e36 0x10145478393097d 0x182454682b3072e) (w 0x10fc2bd85c50b96 0x128c25384370882 0xedc1dc87110e36 0x18fc298855d05fa))) (q (q (w 0x18bc40685db107e 0x57c2164a8d8fe2 0x7c42838217086a 0x100c38e870d0e1e) (w 0x1044159847508c6 0x1fd2547c4b508ba 0x16fc31481a3096e 0x241c159899b061e)) (q (w 0x100c23141a393a6 0x11d4245871f0566 0x2a4e1898a609523 0x14a454ac3df04dd) (w 0x2a6620084c4952f 0xe7254dc3090739 0xc242368a9d855a 0x1c6254fc3d30816))))))) (q (q (q (q (q (q (w 0x18aa550c72113c2 0xd4c4f64aa38aae 0x1c843928719151a 0xd3453e49ed8e26) (w 0x12d44f68475141a 0x1c8a4f6c3b50e32 0x1c6455089ed143e 0x2a3a4f6c7270e26)) (q (w 0x274c2cf87e5120e 0x122c38f8531107e 0x2a363928727143f 0x134c35d824d0a49) (w 0x10d451985010246 0x12bc25581e103be 0x1f941fb82ff0cee 0x203441f89971052))) (q (q (w 0xd2c4b54a8f8e4e 0x1c645468a8e92d7 0x27dc2314a8d8e4a 0xd0c15989d3120e) (w 0x13c438f826f09da 0x2a7c4a249f788ea 0x46c1388a82953f 0xe8418480db06d2)) (q (w 0x2a7c38f82b31336 0x20342f985db0192 0xe3c1c489f713a6 0x2a3439189f712d6) (w 0x1c5c4f687270e26 0x2a0e4b58a7c93ef 0x287e39284b5143e 0x1004093861b08c5)))) (q (q (q (w 0x2a143f584c90d32 0x13b41a18527046a 0x13c438f826f0566 0x1c8c38b871308ea) (w 0x134c3fa461b8e4e 0x287c30d8a85941a 0x1c644f689f7076a 0x1c9c38b87130e4a)) (q (w 0x26964d283a28c37 0xfdc17d82f70345 0x27b609382568347 0x27824fbc4770a29) (w 0x13643fa4a1f8776 0x10fc0ec85c502a6 0xbf425184a70882 0xedc1dc866b113e))) (q (q (w 0xfcc16e861a951b 0xff2550ca1f0722 0x11d45464aa5823a 0x2a8413684b514fa) (w 0xbf44068829154a 0x287c39389e1076a 0x1c6c38886d70e4a 0x12163148484943f)) (q (w 0x2a36144844b0855 0x2a3e393848b151d 0x140428a84351239 0x20fc3f28a8f09aa) (w 0x68a547c9d310e6 0x20a4547871f132a 0x1c94388871b101a 0x21520d1ca1f0e42))))) (q (q (q (q (w 0x4744db485590e6 0x1c745468a8f8c36 0xb742458a910822 0x1c9c25a839107e6) (w 0x9b453e4a918e4a 0x474553c61b1543 0x2a9a554c72707e6 0xff417f86770272)) (q (w 0x1c9c1f982dd1552 0x1a6409389b6954f 0x12d41c88a91154e 0x2a46392880d1052) (w 0x11d42458a8b0e3d 0x2a3a545c6d70e22 0x9cc2e38a8b1542 0xc4c1ad835904f2))) (q (q (w 0x1f944838a910e2a 0x274c33485f70b72 0x1c6c4068531107e 0xe441f982dd0e22) (w 0xee41da8725096a 0x1c9c1de86bb076e 0x287c39081a30776 0x287e144842a8347)) (q (w 0xacc38f4a8b8816 0x2a462058a8c951f 0x12aa18ec0990639 0x2a442784aa18546) (w 0x270418e839c9523 0xb9c14082e4863b 0x10f412381528503 0xc7420382df0842)))) (q (q (q (w 0x9ac2e285df0c12 0xfdc26f84dd05ee 0x21cc41485150a36 0x274c406860f0be6) (w 0x1c9c38e829b107e 0x11742458a9109e2 0x1c8c36b87110e36 0x9ba18ec47506a6)) (q (w 0xddc34c4aa78676 0xbdc5448aa7024e 0xe841fb809905f6 0x20344cb85f31052) (w 0x1c7c159899b13a6 0xd4c388871b063a 0x274c2f98a9e863b 0x68c3918725063a))) (q (q (w 0x12aa54fc9e10e42 0xc7454f8aa9854e 0x1c940d189e10e42 0x2a2419f8a80953f) (w 0xfdc04c82fb05ee 0x1f942f988290742 0x266c41f89d3101a 0xc7454f871f0566)) (q (w 0x1c94388871b06a6 0xc764f087210346 0xbaa544c40b13f5 0x267c2a383a10076) (w 0x101c1af84270032 0xbdc2e285950c12 0x17cc2ed882907ee 0x274c40688650c1e)))))) (q (q (q (q (q (w 0x29841858315107e 0x2aae38e8a9f84ee 0x13c4136829b1512 0x1c4438d845d0916) (w 0x1c840d187230dae 0x1c54530830913c2 0x4c1754aad863a 0x26cc557c27906be)) (q (w 0xfdc02082fb05ee 0x176c41483a108ce 0x203443285f3120e 0x1c7c159883f13a6) (w 0x1b5c38d8475155a 0x2ab618e871514c2 0x18c454f840b0e39 0x1c6c22e83d30536))) (q (q (w 0xe4416e86d70e22 0x2a7e53083090e46 0xbac234827702b9 0x151c01d80411563) (w 0x17142ca8609155e 0xe841fb82fb05ee 0x17cc48385db1052 0x20fc4e9880d10ca)) (q (w 0x2ab454f871f0566 0x1c5453083150616 0x1b5c388871b063a 0x1fa438f43158346) (w 0x2a7e205846c863b 0xacc38f8a8b09e1 0x10fc2bd85cb0502 0x1c6c23a84a3086a)))) (q (q (q (w 0x2a2e38e83530e22 0xb74556c40b0c61 0x1c745458281151e 0xbf41a983910e4a) (w 0x1c6c2bd85cb0e42 0x186c14d88e70e22 0x176c414889f154a 0x20fc406866b0fca)) (q (w 0x1c9416e872105fa 0xedc1dc839107e6 0x68c39183150776 0x2a2e19184c88c37) (w 0x1004546826f069a 0x2a4438f82b308c6 0x274c4838a8508ea 0x186c0d187230e4a))) (q (q (w 0x13b45454a8f862a 0x138c10082569517 0xfd429885b90fea 0x1914283841d05ca) (w 0x2a2c137829b04d6 0x1c7c20682b308c6 0x1c4438d84750916 0x1c9c1db83b90e46)) (q (w 0x241c41f87e50776 0x1c7440685db13a6 0x1c9430d8a8f150a 0x1f6220ec1a3062a) (w 0xc7230dc3590726 0x1c8c38e815d1432 0x1c4438d85c50c12 0x9cc283843504ee))))) (q (q (q (q (w 0x1f942ed861b04e2 0xee441f880d10ca 0x2a1c462431d876e 0x57430485c50536) (w 0x1c7c15984630802 0x1c4438d84750916 0x1c9c1db83b905ba 0x1c8438e87230776)) (q (w 0xc5420e8715063a 0x20fc3f287250346 0xc5454289d3120e 0x119c38f48c58e4a) (w 0x283a50cc4750916 0xf450c8529046a 0xb9417582fb1366 0xd641c98395155e))) (q (q (w 0x157443289070bb6 0x14c441f89d3101a 0xc7439088c504ee 0x1b5c38d841d0e2a) (w 0x1c9c1dc83b50e4a 0x68e0d183150776 0x268218ac2890861 0x141a18ec2dd0916)) (q (w 0x1c4438d826b0876 0x265418f441d8fca 0x1c9c1e2841d0bbe 0xc241da8717063a) (w 0xd641af8095067a 0x231613b883f10ca 0x283e16b82d305c9 0x1c9429184d31501)))) (q (q (q (w 0xfc00985549433 0x2a02542c2e905ca 0xc7c50c872709aa 0x2314507841d0bbe) (w 0xd641af833d012a 0x203443287e50bb6 0x68c3928277107e 0x1fd220ec715076a)) (q (w 0x141c221815109c6 0x15ec2e286150c8e 0x10aa0a8c83f0fca 0x112c13882df144e) (w 0x185621a85068af7 0x16e44db48c58962 0x289e41f87e50a62 0xd641af8095063d))) (q (q (w 0x1c941fa8a269503 0x9bc193831c944f 0x1c4438d81510536 0xc76391850f0932) (w 0x1fd2543c0bd0e19 0xed418e8a8f8682 0xd7c18b8a84863b 0x17ec2df827306b2)) (q (w 0x231c2fdc3cb0bf2 0x1b5c388871b063a 0x20fc3f288650e2e 0xff4091850f0bb6) (w 0x10aa18ec80d1052 0x2a46200871d0c2a 0x2a42552c0ed0235 0xb4c507846304e2))))))))) (q (q (q (q (q (q (q (q (w 0x1f94245871f063a 0x176c4e98907107e 0x178a18ec80d08ea 0xd7c04a831f150a) (w 0x29ec231431f86b2 0xc244d4840b0e3e 0x274c483883f0fca 0x178e13887230e2e)) (q (w 0x26a6278844b0fd1 0x26a438f82b708c5 0x178c1ad8a870aaa 0x17142e3860902ba) (w 0xc7c138827304f2 0x1b5c388871b0e46 0x241c41f88650e3a 0x11d440685db13a6))) (q (q (w 0x1c9c1e283c1132a 0x68c3928a27063a 0xc7620e8715076a 0xb7c4d484630e3d) (w 0x17740ae8a8104e2 0xbec2e285950c12 0x11d438e87110e36 0x9cc18f49a98e46)) (q (w 0x144c12c4a2785f6 0x12bc21a81cb0a02 0x14c42dc83f50956 0x2a92559c83f0fca) (w 0x2a9605a811d00ca 0x155255ac0ed0761 0x2a7c38f82b7150e 0xd6c55282e7055a)))) (q (q (q (w 0xff43fa85110bc6 0x2a0435d82791566 0x18242ee83c902ba 0x17142e3859502a2) (w 0x1c7424c83b50e36 0x289c38b87231052 0x20fc432880d0bb6 0xd6a559c7110dae)) (q (w 0x9c45528a910bc6 0x283c35d83fd05ce 0xf1c16d82d705a6 0x1c741da87171566) (w 0x176c41f87e510ca 0x1c9a2f1c80d1052 0x178c50c8ab3932a 0x1c541da81a30e4a))) (q (q (w 0xc7441f87e5083a 0x10c40bb8a328bc7 0x10d4256824f049a 0xd64280852904e2) (w 0xcf41a086bb0e4e 0xc742f183c30782 0x1c9441f88650fca 0x107438e8715076a)) (q (w 0x113455087e8863b 0x8442768a3304de 0x14a42918879035e 0x249c54042118916) (w 0xf4c14d826a867b 0xd6454083090bbe 0x9ae39187110e36 0xf0e137832707a5))))) (q (q (q (q (w 0xc2420ec0ed075d 0x178e05088988bbf 0x249e25185110a01 0x1c8c13582710fd1) (w 0x1c7441f8865132a 0x54c40d819484d7 0x286c23282b7033e 0x11dc253899502ba)) (q (w 0x1b5c38d826b0e3e 0x227c4e98873120e 0x10dc30487210cd6 0x10fc2df85c50b06) (w 0xf0449384350882 0x1f94388871b078a 0xbf4335889f107e 0x48c2fd41958e42))) (q (q (w 0x67e36b87110e36 0x2a941ad84bb1401 0xf1c16986bb05ce 0x167c38b87f5033e) (w 0x176c41f88650a62 0xbf4406882907fa 0x296c153842a84d7 0x1c8c18f840b04e2)) (q (w 0x219436b871104d6 0xbf440685db107e 0x1c5418e81950e42 0xd6a135c1a30e4a) (w 0xb9c2318aa5096e 0xf1c16d82d30d76 0x219438b87f5033e 0x176c4e98907107e)))) (q (q (q (w 0xbf4406882907fa 0x16fc2fc83ca833f 0xb4c5488462856f 0x1c6c09182b705b6) (w 0x289c18f82710e22 0x1c74135871f033e 0x1f9443286d70e22 0x176c4e98907107e)) (q (w 0xbf4406882907fa 0x1c5418e81950e42 0xc7a0cac1a30e4a 0x1fbc2f68359096e) (w 0x1c440ca841b04ee 0x1c540d187250dae 0x20fc3f2886505fa 0xc74390880d0bb6))) (q (q (w 0x10120cac725151e 0xfc15f419f8c12 0x1072135c2e905ca 0xf2435d83b5065a) (w 0x1c8c4ca8724857f 0x68c38b8195057e 0xf1e4ca8722863b 0x1cc14580310055)) (q (w 0x109c0af882f019a 0xff417f82df0cee 0xac41d882b70246 0x12fc23184d7055a) (w 0xa6c546871d0806 0x2684184832104de 0x11d4245871f0822 0xb74388871b1432)))))) (q (q (q (q (q (w 0x183c0ca83b50e4a 0x241c41f87e50c7e 0x1c9c406882913a6 0x12d40d18717063a) (w 0x10dc2e082808063 0xadc16981d902a6 0x129c220843f0246 0x136450484750946)) (q (w 0x1b5c388871b0fea 0x19ac44f85db076a 0x203441482fd07fa 0x1c940188721118e) (w 0x20fc3f2819506a6 0x2682018c1a3063a 0xed428384351046 0xbf439087270e2e))) (q (q (w 0x1c8c196872505ba 0x22e41b442818e2e 0x14c14082e504e2 0xcb41d583af055a) (w 0x176c18e80310e46 0xed441f880d0fca 0xc60d18717032a 0x11bc0d782c70331)) (q (w 0x656245852908da 0x171c2aa81930e1d 0x231c36b87110e36 0x9e416f8467150e) (w 0x2684184835906b6 0x286423a848b0e3e 0xbec17b89c30e4e 0x1f94483882907ee)))) (q (q (q (w 0x20fc4e9880d10ca 0x68c38b872505ba 0xc44f087210e2a 0xa0609186ba84f3) (w 0x270c39382ff87ae 0x9e441f89970fca 0xc40d187170e4a 0x26a430a84aa84f3)) (q (w 0x68c39287f509ba 0x9e44f087210e2a 0x241c41f87e510ca 0x20a41fb82f713a6) (w 0xcf218ec031101a 0xc7413b87f509ba 0x68c39287110e36 0x20fc43282790e2a))) (q (q (w 0x20a41fb82f705f6 0x15ea18ec031101a 0x148c1ac826f08ea 0x1c7c3fa84d3067e) (w 0x1c740a882110676 0x219439187110e36 0xbec4e98907107e 0x203441483f705ee)) (q (w 0x5464f087210e4e 0x1aec5528a7b05d5 0xd641af83090246 0x21944cb815104ee) (w 0xbfc40685db107e 0x9e44cb831d0e4e 0x68c38b87250e2a 0x215432741518062))))) (q (q (q (q (w 0x49c3f586988347 0x12aa13cc9970423 0xc413c42ff8a3a 0x9b41e9403182a2) (w 0x5dc0b641519512 0xcee26a89f6863b 0xf2e2058a59153d 0x46a25bc20903f1)) (q (w 0x19dc06380ed00e6 0x48c09486990d76 0x10b22bdc11d024e 0x15fa2c1c4330546) (w 0x1474264457f8476 0x170615388228a3b 0x2a22fcc5af04b5 0x29419b45fb8156))) (q (q (w 0x29a41ff464f8762 0x1bfa3f7c0310e32 0x1c643f783b507a2 0x1c9439184d50062) (w 0x130a37fc9d310e6 0x1bfc38b831314a6 0x135438a883f0c7e 0x1c3c39287270e46)) (q (w 0x215608e89048dff 0xebc26680db10c1 0x249e0ed84089173 0x2aa24e1c89b02d9) (w 0x274c439851b08ea 0x1aec1da86030482 0x1c6437f87ef07a2 0x27de38787270062)))) (q (q (q (w 0x280638e82770bd9 0x137c26e89270905 0x16e4439851b0a32 0x27dc390853113a6) (w 0xed41e886bb0482 0x1b5c388871b0fde 0xa6c38787270e4a 0xc438c86ff0c06)) (q (w 0x249e11e88928fdf 0x112c4fbc2a10fd1 0x1f5c34c4a198c06 0x21941c1835f0faf) (w 0x286438e8277107e 0xc438c86030e2a 0xa9c4dc4a198dfe 0x1c6437f860314a7))) (q (q (w 0x2a6a50cca190062 0x29661e58151055a 0x12940ce81730aad 0x18c423a84971036) (w 0x100420384250c16 0x1c745008277086e 0x1b5c38d845d14b2 0x1c54393872505ba)) (q (w 0x1c5c37f84b50e1e 0x17cc41f860f0fde 0x19ac44f89d310e6 0xe820b9ca190e42) (w 0x196c15984770452 0x1c3c39381730e3e 0x241c2f987ef0e2e 0x5ce50c872113a6))))))) (q (q (q (q (q (q (w 0x21540b983b507fd 0x1c6438785310b72 0xd620b9c7270062 0xc241ac422984ee) (w 0x1aec44b89fc8cb7 0x120c0ed82548dff 0x146c28c84df09ba 0xbe424084a28907)) (q (w 0x1c941e3872685f3 0xf1c1b88602878f 0x5ce018871902e6 0x1c521e3c44b1371) (w 0x1aec38b865506e2 0xed442183dd079e 0xc438c817307fe 0x199438c44818e46))) (q (q (w 0xb341d846558062 0x268419b8009014a 0x134c11a898a8fdf 0x14c42dc87f504ae) (w 0xc438c881b8e4a 0x2156240811d02e6 0xc4c08e838314cd 0x1c5c01887190e4a)) (q (w 0x1204391871510aa 0x1c6432a83710caa 0x112c20746558062 0x18c624588230c62) (w 0xf7435d83b50b6d 0x1c6432a83cf0e2e 0x1c6242ac1730062 0x16e408e80310df6)))) (q (q (q (w 0x1c7c31887210a62 0x195442183cf10aa 0x1c640b982dd0902 0x16dc38f44818062) (w 0x1aec1da85c10b6f 0xffc1e7871707ba 0xc438c84810c06 0x239c38e463182e6)) (q (w 0x1f9424087250fd2 0xa9c2db8721107e 0xf7435d83b50542 0x180c1ff83cf0e2e) (w 0x5cc01887190902 0x23ac12b44818c62 0x16de29885b90fea 0x120408e81730e4a))) (q (q (w 0x95c11d870e8c63 0x16e41ee86bb023a 0x1c6424086310a62 0x1aea018c1730062) (w 0x12ac1e4846b156a 0x5ce2248a2913d6 0x5ca240c37f04dd 0x177c35d417390d2)) (q (w 0x265c43283c906b2 0x1c72318c277107e 0x5ce16e863102e6 0x16bc0f880bb0b2d) (w 0xe1c12c870d0d32 0x165e391872710d2 0xc41a981730e4d 0x165c38741738e32))))) (q (q (q (q (w 0x72c44e45978062 0xff20b9c1730b2e 0xbf43fc45979052 0x1c640b987210c63) (w 0x12061c3848082e7 0xc432ac1270d32 0x46c06385e28df7 0xab416382e700ca)) (q (w 0x1a6407683af0762 0x47409181270d76 0xbf433585d90bc7 0x1bec0b948558e42) (w 0xe1c13741738e32 0x48c34c86bb07aa 0xf5413746fb824e 0x265c37d803091d7))) (q (q (w 0x1c640b986fb876a 0x1c9c4348a4c82e7 0x49c1bc869893fb 0xfea4fec03113fa) (w 0x27f438a4a018fee 0x250a0b9c71902e6 0x72c12c49fd8916 0x122c2948235095e)) (q (w 0x14c441485b9139e 0x27f442a49cf901a 0xbf42f148558062 0x19ac2ec81950e42) (w 0x1c5c4e78855081e 0x1c842298822832b 0x48c1fd45e385fa 0x1aec40688290bc6)))) (q (q (q (w 0x6541da88f507ae 0x1c5c38c803102e6 0x10b401489c282e7 0x11120cac4490856) (w 0x291c26244458c2e 0x1c3c38681f1045e 0x1444231485590d2 0xec418482ad097e)) (q (w 0xf2435d80ed075e 0x18fc2d188548a23 0x1c74201883f13a6 0xbf439081951387) (w 0x273e393871f0062 0x1c3425c815f042d 0x21a442a842d0a2e 0x21cc44f84a3086a))) (q (q (w 0x19ac2ac863f0b46 0x1c8423b883f13a6 0xc40ca871f0973 0x1c7c4e189cf0e4e) (w 0x1c6438b87230e4e 0x5b242ac1730822 0xc244d040298052 0xab44024869898a)) (q (w 0x20161d783b10612 0x20fc31f8a7510d1 0x1c840ca871d0806 0xc438f82dd05fa) (w 0x10b4014842a90d3 0x1c8c43487f88053 0x1432434c7170822 0x28cc24984550442)))))) (q (q (q (q (q (w 0x149c291824d0376 0x1aec18484c309a6 0x20bc34c8123075e 0x18fc2bd812714ea) (w 0x21a43918031107e 0x5cc38b871910aa 0x5ce38b87190df6 0x9ba37dc45304dd)) (q (w 0x66242ac37506da 0x113c215405180a2 0x270e2278a1e90d3 0x27aa4e7c3c107ed) (w 0xeaa50cc42b0542 0x2284294464f8c9e 0x1442394a1f891e 0x5d42224051943e))) (q (q (w 0x287e07783ae888b 0x297a523c23d04b1 0x1c32526c4350a12 0x26c611086991362) (w 0x28ca028c0510761 0x18fc25f49b19362 0x25540b94a59907e 0x10d421241738062)) (q (w 0x297e127852894b7 0x10d44114a67891e 0x29ee136866494d3 0x1c82543c2210fad) (w 0x93c5194a898956 0xc642aa4a8f849a 0x171c38789a50326 0x1c4438d83b9076e)))) (q (q (q (w 0x292218cc4690dae 0x49c31a430f861e 0x1c544d2c3790d32 0xeec39180311526) (w 0x299c35d4a4982e6 0x14b2548c3b5077a 0xef423a86bb151e 0xbf44f084a3076a)) (q (w 0x11443f887210c5e 0x5cc21a85090892 0x128e0188a490e4e 0x2a6e17e88230e41) (w 0xde434c81270ff1 0x16f254dca9b0062 0x24405f827301c6 0x17dc1ad83590746))) (q (q (w 0xedc26286410cd2 0xc4c54984010772 0x1c3c54d87151432 0x1c4438d8a750e1a) (w 0x1c8c0b982dd0dae 0x19062518a490e4e 0x5dc3ec84b10e41 0x10ac216802904e2)) (q (w 0x1904208880d0bb6 0x18f44e946418946 0x28641898401098a 0x1c7c53a8a9b0e2a) (w 0x5cc16e86410566 0x128c52487270e46 0x215401844a38e32 0x8a618982288c83))))) (q (q (q (q (w 0x19a411486410e29 0x5cc251871d101a 0xe144e844a38e46 0x128c1b987150626) (w 0x5ce0b987230062 0xa8450c836307a5 0x2ab2251c7e90816 0x27c23ecc44f09e2)) (q (w 0x13c627889d191ea 0x28a2259c1df0965 0x2a3c35d4a29847a 0x29261da83bd0a4e) (w 0x1aec31b81230b2d 0x1c8454782fd149a 0xc22cbc44908a2 0x284a31bc719134a))) (q (q (w 0x270417582fb05ee 0x9dc15983f7155e 0x17fc2ed86690bee 0x1fc4406871d0e3e) (w 0x1c6c153844907a6 0x1c840b980310dae 0x1c54530830913c2 0x269638c83bb0c6e)) (q (w 0xf4c251829b1555 0x1b5c388871b08ba 0xc240b984b505ba 0x2ac2509c71914c2) (w 0x1714020803b0c12 0x270417d82f71366 0x17dc48383f7155e 0x274c2ff85db0cd2)))) (q (q (q (w 0x1c7c15987f1101a 0x298418589a51426 0x1c6c1dd86370e2a 0x5cc25a86d70e22) (w 0xafc4ee46378e32 0x1c6401883790d32 0x26960b986370e2e 0x20ea4e0c3c30e2d)) (q (w 0x196c264483b85fa 0x112438e840d04ee 0x18bc334883b0e42 0x270438f87f1101a) (w 0xc421a82a70a12 0x1c540b986370e32 0xf0418f465b934a 0x20344f085db0cd2))) (q (q (w 0x1f5a4e0c2fd04ee 0xd7c18483d3070e 0x1c7413b866d06b2 0x5cc01882dd0946) (w 0x1f5e32d89a50e2a 0x129c1e28a270889 0x20ec4e089e1139e 0x18bc2ff82fd08ee)) (q (w 0x203433485db0fe2 0x8842bd816c888b 0x49c26386990a1a 0xc7c13884311342) (w 0xfdc1fe89cf076a 0x12d416e86d70e22 0x2a9c4d4483b8e2e 0x286441d82f70956)))))))) (q (q (q (q (q (q (q (w 0x12d416e871d078e 0xc7a41dc7270e2a 0x247428a49a9939e 0xcf248ec7f10cb2) (w 0xbec17b891d0782 0xc2426484d31352 0x106c13b840d06b2 0x241c22287211076)) (q (w 0x274c2ff85db0cd2 0x1f5c38f87f1101a 0x18dc4d287150cb6 0x1b5c388871b0e4e) (w 0xc40b984b509fe 0x1ff4210433d8e32 0xd6426585eb0802 0xd0c19a8277014e))) (q (q (w 0x1f641e9871d0612 0x139c16e8435054e 0x19a430d44458e2a 0x1c644068a130bb6) (w 0x1114251871d04ee 0x5cc018833d0722 0x186e320871505ba 0x186c1da88ef0e41)) (q (w 0xc427384451426 0x190438a8173067a 0x9a413544458722 0x1794542831f0baa) (w 0x21c42ff80b910fa 0x82c4d840b987ee 0xed44f88527091e 0x128c38e82770172)))) (q (q (q (w 0xa9c2f186990a1a 0x111438b84f1070e 0x1c4422e86410e2a 0x1c6425a82dd0dae) (w 0x5cc19e803109ce 0x9a632a89968173 0xc7e018826b8e32 0x179410c8a3706b5)) (q (w 0x49c12b85af10b2 0x88454386990e1a 0x165c286820b1466 0x27c429382350376) (w 0x139c38c831f076a 0x5cc19e88550e2a 0x192c264431f8062 0xc7c38e840d04ee))) (q (q (w 0x139c05c88550e2a 0x2e60188173067a 0x149218fc05f010d 0x1bdc264433d8922) (w 0x128e0488552888b 0x180a278c40b1385 0xc40b980b90702 0xe7415689da8063)) (q (w 0x17942f880b986b2 0x200c1a1864e82e7 0xc2408b83b28b2f 0xfe42ff85e506b2) (w 0xbbc178827113fe 0x178e38a80310e26 0x24da30dc28d0855 0x200a31bc2ef0542))))) (q (q (q (q (w 0x17dc05c46418686 0xc4389880d0cd2 0x9fa325c3130173 0x155415e85cf04ca) (w 0xe7c00d80430122 0x9961ad8359073a 0x226215ec1b10331 0x139232ac07500e2)) (q (w 0x196e25f84c503fe 0x27a237bc4f304dd 0x27fc17947d7855a 0x20ee16281988fb3) (w 0x1952438c1db0aad 0xbc432783ab0652 0x247653c826e90fb 0x6c446bc8d705e1))) (q (q (w 0x6c6160846d08e6 0x9fa4d2c8eb0761 0x26a61ad83590036 0x1c52132c31304c9) (w 0x1c8c32589970422 0x11ca325c7170e32 0xe224d8c2c513e6 0x270624585c112d6)) (q (w 0xc4389883d0cb9 0xb04392872309aa 0x1424e1c0310e26 0xbbc207828311ea) (w 0x270c39382c1107a 0x19024e1c0310e26 0xa1417746418696 0x1c4c16085e2939f)))) (q (q (q (w 0x270c38c89db8062 0x20f24e1c64b04d6 0x27a601887130582 0x11cc24682c111ad) (w 0xb044f4840f08da 0x270c01887130c96 0x192e38c864b13b6 0x235e401832f1251)) (q (w 0xec44e1c0a514ed 0x5b24edc2c11006 0x27ce17989e98042 0xa342198a1382f6) (w 0x1c4c32584110c36 0xa344f94a278062 0x9c453849f382f6 0xe742fa886506b2))) (q (q (w 0xfe43298313055a 0xc438981730bfe 0x27a2329c7170626 0x178c32949e982f6) (w 0x10aa2f1c7230e2a 0xa02509c4331426 0x23d418483af01de 0xa4414283591132)) (q (w 0xcec3938a1304e2 0x1fc440686590cd2 0x1c4c38f8721132e 0x1c4a077c6530062) (w 0x1402140c0311426 0x26e426a84350346 0x3cc1d741a38e4e 0x9bc19481a311ea)))))) (q (q (q (q (q (w 0xa0414882851132 0x1c4c2f182c301de 0x104438a86530062 0x1c9438c8a270e46) (w 0x1c82077c64b04d6 0x68e3f8864d11ce 0x1142de42818e3a 0x11d4231846505a2)) (q (w 0x6421a843b0956 0xd7c210830d062e 0x1f64138842706b2 0x1c544cb83f70502) (w 0x1b5c388871b04f2 0x17fc20180310e26 0x183c40686690fe2 0x1c744e98907107e))) (q (q (w 0x3bc391871f0e4a 0x3be13587190c96 0x108a0ecc1d910e1 0x1c620b1c43d02c6) (w 0xa141e9426b84f2 0xf4c195826e84f3 0x10ee14882851132 0x178e4d58a250739)) (q (w 0x9ba325c2711389 0x102c27886539516 0x21c647a891c89e3 0x1c924ecc27113b1) (w 0x2e2134c71904d2 0x289638a81510612 0x134c33b87d70bc5 0x241c1fb8515060e)))) (q (q (q (w 0x274c2ff86590bee 0x1c7c23b87f1101a 0x1c4c3938721144a 0xb041e545e38062) (w 0x5745218a1a8797 0x13742ca857d0ba2 0xfdc28a8303060a 0x274c2ff8659120e)) (q (w 0xf2c38f84770fe2 0x106c13585e30e2e 0xc438987110e36 0x1c9c27f8721096a) (w 0xf2e38c80ef04d2 0x1c7428ac437116d 0xf2c14082688bc7 0x1fa4153845a8797))) (q (q (w 0x284a50dc28d0816 0x1c4c20589b10876 0x1f5c2314a258062 0x15f40ae85070936) (w 0xc0c18286770b2a 0x193448383f7060e 0x1fc44e9830b0bfe 0x1c6c512871f0172)) (q (w 0x106c39084b50e22 0x2e638a80310e26 0xf0e16089cf0785 0x13343ebc0a3075d) (w 0x9bc44c84ed064e 0xa4414282c311ea 0x19dc03b82f305e2 0x1c5c3fb83f7060e))))) (q (q (q (q (w 0xc4389826b0172 0xf2c13487210e32 0x27e42f640b981de 0x2e414043cb8cba) (w 0xb1417840b984d2 0x17b632a88990503 0x24e24fcc34307a5 0x26e249cc7e9050a)) (q (w 0x9ba512c26f08a6 0x122c2e08a2792d6 0x290e0be84b0946f 0x293644c80210865) (w 0x29861468a711079 0xe22538c9970e31 0x54449c8343054e 0x285c3eb865482a3))) (q (q (w 0x1334264842905e6 0x1f5e1a6834b0686 0x19dc3eb83c70711 0x1c640a889b90252) (w 0x1f5e4fc838882a3 0x19d23ecc2a10fb1 0xe243eb834d0686 0x1c4c53881510fb2)) (q (w 0x2e407787190062 0x546135826909fe 0xbca135c283142d 0x9bc21d832b149a) (w 0x25141e9840b1362 0x10ee20686528713 0x149a1c4c48b0711 0x3141b4465387be)))) (q (q (q (w 0x31617986550662 0xe24062828d0875 0x1aec10286528877 0x12440f081231466) (w 0x132421484ab0962 0x2a72329c4ed099a 0x1c5c2f382f10be6 0xcac19383590caa)) (q (w 0x194c206432b8612 0x9bc276832b0992 0x10ec38a89c504e2 0x4a434c86770712) (w 0x1c4c27f8997024e 0x7dc266432b8062 0x84519889909de 0x12ac21884911136))) (q (q (w 0x1f644cb41f78896 0x2e413481510656 0x3bc38c80310e26 0x17942f882648173) (w 0x10ca077c3f90bfe 0xbd20a8c61b13e6 0xed44ed426591ae 0x9a601887130172)) (q (w 0x2612195c329075d 0xe2639087f10bfe 0xcbc13789291105 0x1aec07683af0642) (w 0xc438983b50792 0x2e439383bb0e2e 0x28ec1ad443b8e32 0x19dc3348077025e))))))) (q (q (q (q (q (w 0xc43898389101a 0x130a1c4c71701da 0x135446588ab14ea 0xe2420881950e4a) (w 0xebc184843b0e2a 0xed407683b10582 0x1c8c01887130e2e 0x2e41dd83c90d76)) (q (w 0x14421c4c7190e4e 0x100c4e989070c7a 0x3b41d882c10e3e 0x1c5c1da83c90d76) (w 0x1c4c38c80b90776 0xe2438e443b8062 0xe2639387230876 0x1c9c1dd8717057e))) (q (q (w 0x287a15fc7190172 0x27bc21845118666 0x226413782910896 0xec41d782c3064e) (w 0xd6413886f28be3 0x1c5440686690bbe 0x1c4c1c48511057e 0x1c5c1e486bb0062)) (q (w 0xed438c87270776 0xd0c19c42bf8172 0x226400f89bf0713 0xa3441e82f3009e) (w 0x29f2329c0310e26 0x9bc153861b08d6 0x215406589bf0686 0xafc05c83b5107a)))) (q (q (q (w 0x1c5432980310e26 0x1c54018871314c2 0x194e0bb84308c37 0x276052809d137d) (w 0x17b62f68655115d 0x9bc1b688e70e49 0x1c4c03b82f30506 0x19dc326871d0062)) (q (w 0x1c843f885ff130a 0x11ba33ac7150e32 0x122c548846d1076 0xd9407480a88de7) (w 0x131419280af03ce 0xab41c982f11252 0x12ac23a846304de 0x9c41418421086a))) (q (q (w 0x241c31e860f142e 0x1c7c20189d3107e 0x1c7420786750de6 0x1aec38a87230c36) (w 0xafc38c8717077a 0xd9601887130172 0x142622885091491 0x134c25f8a4b0c85)) (q (w 0x11ac2948a0d046a 0xed4284842b0802 0x134c32685008a13 0x5ec4d48a490bca) (w 0x10cc2158587086a 0x29f414d846b0b2a 0xed4388871b04de 0x1c8c18983b70772))))) (q (w 0x204230dc7250836 0x9b422d846b1412 0x1c6405c83b50c36 0x1c5c39183650626) (w 0x142439282bf0062 0xc4c018871305de 0xafc391871706ca 0x22dc7190172))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(20,127558852821160),(24,70375053058094),(37,13892804747),(40,9335110971469044867274),(78,1040449725315375251),(92,1008876691584155694),(98,73450176573894402256281646),(119,11693295535792812055510775241630531557625881182240),(159,80273610948643),(164,91819019944070),(165,94018043199622),(166,810746350761476242),(167,124804368777350),(168,1040455773166624966),(169,14905419600110310195234),(170,95117554827398),(174,194621209362531),(177,13208413748962376736809),(181,10847144907794660253702),(182,11275657350),(183,15436415143),(185,124829228250645926658105426),(202,136905372786914),(203,10994736881380184383498),(204,11544125578),(205,15704883371),(207,222108463186019),(209,8855013682660254662702),(213,128452353101016640017219596),(216,129207784661199),(232,13577348635934796931113),(236,15089945614031377539106),(250,2312442300355490579888528234397714),(251,42041764588988573986669798144007553070),(252,12081062034),(253,16241819827),(264,118204009922593),(276,103367400792110192407535695),(281,4722789853673566847002),(306,581898317464849825824876576814),(308,8670978641365134196782),(309,1053962174002225353),(316,73450914551750342389325870),(319,12027736546106405347334),(320,129206508961931),(347,2515266406971510306941989988876316),(349,12175256455500821782538),(350,15906201738),(351,9298167889841197793312),(380,111225898334040836526432333),(383,1139545412074275037),(391,2332724719933924086383570313297926),(394,1044962121573015718),(396,276899940508696327518024208211173748053474071068131334),(397,12470404365078758055954),(398,11879637126),(399,53199119357155448965939336),(405,990912328840200339),(413,940873120095347694268727517276),(414,1139544862318100653),(426,37783396492989189209907250),(434,599230686903379400857445842976),(452,133055538421906),(481,8966176092743565697070),(483,1135039612953878729),(485,4929219814427195732430548265123886),(489,1094503916161794094),(514,194620672491619),(515,194621209395299),(516,175930249535536),(518,15705358563),(519,16242229475),(520,16242262243),(526,120960977617053),(541,67704568827915285681651758),(545,13282160193960348811304),(546,9003105606939157643476),(547,13282196226605859799080),(557,329433212786280232972915700138839906828320),(576,2039961),(577,4237577170420660731499775367793933014593404962),(578,14610325769466728251436),(579,2515288693821595292415957181939756),(580,13429788193594314162220),(593,122406174359336165880971270),(601,1085497268139040913),(603,16443138194),(604,2676403882285863277417630573309107936871186478),(624,13724918087124272185396),(625,13724936101522781667380),(626,13724936103172250435636),(632,9335174031210683621591),(648,1094495670428213395),(650,576527280341049438),(654,9335147006313780453586),(664,28992077918),(675,14351864145614343323654),(676,209465556017268),(677,14499438098204019736582),(678,14647012050793696149510),(679,14315123789751604543522),(680,963869287847886934),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3449143),(685,3023169),(686,3547451),(687,15101296673),(688,3186959),(690,3514641),(691,3186967),(692,3318039),(693,3186971),(698,14499591230488700059682),(699,14647165183078376472610),(700,14794739135668052885538),(701,986362541938950177),(702,3187043),(703,3579091739246120534045),(704,3186983),(705,127008761258150),(707,3187015),(708,2629935),(711,20335034462),(713,3547439),(714,14315123807345938333762),(715,73148683047312037466726602),(717,72543813782146313894576150),(719,3547447),(720,3383611),(721,3416379),(724,4722789871818260496410),(726,80273610948709),(731,9335043363591919747104),(732,3547457),(733,4722789854223926706202),(734,2028448957264014187361744988487686),(735,14647165200672710262850),(736,139104396075209),(737,3318099),(738,14942313105852063088706),(739,15052993570294320398402),(740,1035908187906162790),(742,1089951383434608754),(744,3187019),(747,3023183),(748,3481935),(749,3514703),(750,3187027),(751,120960977182803),(752,1080944184179867760),(753,8486078801186734719022),(754,3383639),(756,1950088878576943126),(758,8670938102372626473006),(760,4929222290609875102851078665945134),(761,3416411),(763,3514715),(764,226507985649696),(765,63475173277808086433841299),(766,702641815480746012),(768,12655042948649678766112),(769,133605763907630),(770,120960977617057),(771,1116972981198831736),(774,16710893614),(775,3449191),(776,544750443145476319696737403018),(778,206723823435897),(779,13318999627365622546498),(782,2973999),(784,3481963),(790,1053922586415644778),(792,4722875442960160907296),(793,38690238422652149052342320),(794,68725987041312),(795,126458200187082),(797,11142315338119445266446),(798,3416435),(799,3449203),(800,129207314849999),(805,13892722759),(807,8929215044004330766538),(808,113809588076679),(809,1044962120431968425),(810,932325396946477102),(811,16644055086),(813,921139219441970303187357958226),(814,72544035255678937418416174),(815,8265127718561686536288),(817,123617277192007761833295906),(818,123708480946222),(819,11843386224800560807996),(820,3514711),(821,28455207006),(822,23019389022),(823,9298276038364058403016),(843,684627416971264024),(860,1441222253462421533),(876,76473561182725834092019925),(878,80273610948662),(880,80273610948666),(882,927821796849270862),(884,123159664386106),(886,981864992377716826),(888,1008886590141939808),(889,5132046387855538933530392106065966),(891,139104933028040),(893,136905372803284),(895,11807051200050707677209),(897,21542994014),(899,1116963084117458990),(901,1134987379708313724),(1005,3383655),(1006,2029358046731238031374),(1007,9150621011627119288416),(1008,101716705247376),(1009,238052857741344),(1010,3449209),(1011,3088705),(1012,1094503917638443206),(1013,1761433),(1014,3383599),(1015,73148646153823890047664334),(1016,27717009502),(1017,38687840053155602192662542),(1018,70376865300574),(1019,23690477662),(1020,576514084926259232),(1021,3088743),(1022,3481959),(1023,1914086473058533414),(1024,4722911482203815600222),(1025,1058466873409683663),(1026,7505387898412236316570225952514146),(1027,11142297321521979711530),(1028,1441222257086423072),(1029,8855419025868775497821),(1030,28723642462),(1031,1080949679992578107),(1033,123159933796447),(1034,11142315338119512449038),(1035,12617996332616565243929),(1036,4612194957624028250150),(1037,626472621581239717970533793824),(1038,12416606354),(1039,139104596893867),(1040,3505147113872768081946),(1041,139104396075240),(1042,1139547611231568050),(1043,963850593868234838),(1044,3514721),(1045,2892097),(1046,2744623),(1047,120406926213166),(1048,2892123),(1049,15033442362),(1050,138553498542176),(1051,123159933100122),(1052,86322065752122),(1055,28186771550),(1056,1843353),(1057,139103322218696),(1058,119861130412127),(1059,1008926173097484383),(1060,3481903),(1061,1445681871819423758),(1062,8264798949191549976654),(1063,8265105195616082903135),(1064,123159665295455),(1065,123159664386094),(1066,2040023),(1067,1135030266030424159),(1068,3383607),(1069,66528238600224),(1070,2629943),(1071,176475307556886),(1072,1414228693312036890),(1073,139103322202272),(1074,3449175),(1075,316949224343168704206558650393),(1076,1121523315976511686),(1077,4722789847626051534862),(1078,1950085030084919310),(1079,1544761063621574670),(1080,9335174029561348972744),(1081,3416445),(1082,1400652473420890154),(1083,1139547611231699122),(1084,1094504467595583658),(1085,38687840053155601924227086),(1086,599229478014840646073836511278),(1087,38689205256349839109177376),(1088,2842967),(1090,136353804197974),(1091,139103322046624),(1092,9187528005075795230806),(1093,136355549806721),(1094,16644833409),(1095,9335137996915838034141),(1096,138548934582331),(1097,576512433376854048),(1098,126454307012669),(1099,138548934582318),(1100,80273610948654),(1101,16174620839),(1102,16174882992),(1103,3481969),(1104,129206173802669),(1105,3383659),(1106,127007485706375),(1107,1441222252657115153),(1108,3505093064080169771022),(1109,3383667),(1110,132506721845357),(1111,118211392684167),(1112,65891733401726465262149664),(1113,4722929496600915443744),(1114,31133344984174526239744014),(1115,70376865202270),(1116,777500098112323837167787278395),(1117,3579096218105326739470),(1118,123159933730911),(1119,16616688732438838669006218255830958086),(1120,2028404384168011861222355525255174),(1121,2170465435547780508135207559380998),(1122,1693485962854662265),(1123,1693423836756598869),(1124,78620316352528),(1125,226507986247796),(1126,309513723986488409139785637902),(1127,1396172513025081391),(1128,1089994268951330911),(1129,123159127515190),(1130,1135030265225117791),(1132,11142297321521912561678),(1133,14020592919508079575100),(1134,13208332681418425950255),(1135,3800470670434248310822),(1136,1058466322848465038),(1137,136355885498548),(1138,1058469072097337439),(1140,1139543212648317098),(1141,121510733349021),(1142,173176772771878),(1143,1139544862318485724),(1144,34760122461037210319953946),(1145,13651108582383788974135),(1146,139103053766856),(1147,1139531116342493384),(1148,4722636729087212912662),(1149,139102986403957),(1150,32644945066126123295129626),(1151,139104060407989),(1152,11585073225236054728730),(1153,13355929156954310008879),(1154,1441222257891827744),(1155,3416427),(1156,2974007),(1157,1400678314561585194),(1158,8265069166818728394847),(1159,1103514963975757970),(1160,139102986403949),(1161,139102985756733),(1162,1950091627960090666),(1163,132506990731465),(1164,1630433364417462346),(1165,123159932821562),(1166,9335174029561348980936),(1167,16175136817),(1168,1035951074228093023),(1169,1139545411738575036),(1170,1035951073422786655),(1171,4722929484504072847392),(1172,113809252540462),(1173,16107307057),(1174,131951059410991),(1175,1693419987928932447),(1176,114852675792884724251983932),(1177,127007486189710),(1178,127007821783182),(1179,1035945575932575944),(1181,1094495120404332698),(1182,111225898334040836727767088),(1183,118211594215559),(1184,1810632),(1185,136905372827879),(1187,15101296795),(1188,1843415),(1189,968389382498336903),(1190,15101296797),(1191,120410819149978),(1192,120410617741466),(1193,2029358046731506597910),(1194,2040033),(1195,1736903),(1196,123709890977992),(1197,13893189793),(1198,123709823770826),(1199,3023159),(1200,1914089222441615402),(1201,13893157015),(1202,119860592631862),(1203,981897978665754648),(1204,134156726853683),(1205,16980476117),(1206,1053959974374162527),(1207,963883579619401744),(1208,117661569376302),(1209,1080981572138434655),(1210,576512433041326102),(1211,1035947775424774239),(1212,119861129502766),(1213,981902376712265752),(1214,1080983771698561119),(1215,1053965471932301407),(1216,123159127515182),(1217,117661570228358),(1218,12987016787982039646225),(1219,1094498968963555482),(1220,129207314800838),(1221,1139544861244612796),(1222,118211594494102),(1223,4722614208340162773014),(1224,4722591689242380075030),(1225,76473561196239931173388491),(1226,576529479901274206),(1227,576514084926357536),(1228,15101239456),(1229,38689574254288856049926223),(1230,563003285842837578),(1231,2028466290842674116885172300431366),(1232,1053963273782313166),(1233,175930249314333),(1234,986399382491603098),(1235,1693488165703123065),(1236,846849518089057877544720253000),(1237,13356005721448725102666),(1238,109412682498185),(1239,136905372786864),(1241,2028466291749516060052333485178886),(1242,16174678121),(1243,13873392827810083446816),(1244,138554640253160),(1245,23287824478),(1246,7933050324479804768394),(1247,1040449725517127830),(1248,9335169526511544565974),(1249,986404330763673646),(1250,13893157009),(1251,133604756594739),(1252,111225898279994891749154864),(1253,4722789869067065245721),(1254,111225898279994892219064399),(1255,127007486197961),(1256,9335174031210750632136),(1257,27918336094),(1258,4722929486155688968221),(1259,238047958810646),(1260,896286700899852370),(1261,1058466873409658926),(1262,576514084926357529),(1263,13893189767),(1264,4722875442960161013839),(1265,1139544312227045589),(1266,133605361344712),(1267,119861130453138),(1268,15637733519),(1269,8560329705974331457736),(1270,1441222256012787737),(1272,1139547611231781084),(1274,79171347136545),(1275,1094503917638443209),(1277,9298276039463033012434),(1278,1139547611097555175),(1279,932323744457015329),(1280,4722803383716721328160),(1281,16175169641),(1282,13208954254035520340038),(1283,100949475365906288218857546),(1285,1855553423609913376),(1287,12322848430735546228806),(1288,206716307144801),(1289,127008761307334),(1290,133605831123122),(1291,128657491878086),(1292,1044962122311319758),(1293,74962367014719950362960079),(1294,12685041810),(1295,990912328638898323),(1296,1139544862251368668),(1297,16617114724944771795730637837180223498),(1298,1135044011470176468),(1299,16980476104),(1300,616566985867723449839307415584),(1301,13097485548602093813766),(1302,123709823361169),(1303,123616539322239865447612450),(1304,70375052804128),(1305,98967590600750),(1306,134156727500883),(1307,16980517099),(1308,127000640020519),(1309,87971266150423),(1310,15101296793),(1311,1135044011470176487),(1312,12175256455500821782571),(1313,132506721919145),(1314,576529478088876064),(1315,11806492736649853009952),(1316,76473560858391335515414574),(1319,16174678125),(1320,114856844986737211151712316),(1321,138554640253129),(1322,70730646931632093518192840),(1323,8634112174271495790792),(1324,4722888963654916227154),(1325,1612416766616059942),(1326,12617996332616565317657),(1327,1139540462862180509),(1328,1053969321029198031),(1329,15101132960),(1330,2028466291749552967052931537059858),(1331,1139539913106366621),(1332,139104396075113),(1333,2271889873848535090615370251567138),(1334,262474119589653374185372729350),(1335,284758853980834212433132970063),(1337,113813011087375),(1341,123709353361454),(1343,968389378673074311),(1344,846853145309238580850876645446),(1345,1139547061408858332),(1348,129757942251566),(1349,1139544311555875029),(1350,1085494518957662409),(1351,1139514620849135662),(1352,76473228839516006880337966),(1354,139103053611165),(1355,1139540461520126109),(1356,1666456664415027250),(1360,132506990485703),(1361,13466573562360965169186),(1369,9297735540430089207854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398164,get4 s2398164 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398164 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14262ca85871351 0x116a2c3c23504b1 0x1c8c1b2831313b2 0x134c261445b8e2e) (w 0x16e40e585868c37 0x12fc2268643095a 0x100429484d3151e 0x116c379848b11de)) (q (w 0x2e41de86bb076a 0x1c8c1b283130e32 0xafc01887130e2e 0xd64325867688b7) (w 0x20342ff8669130a 0x103c37987210fe2 0xafc018871308b6 0xd9418987190172))) (q (q (w 0x142222dc7170e46 0x17fc33483fd060a 0x1c6c39087f1101a 0x12c233ac0310e22) (w 0x10ac2168291063a 0x113448f47d78892 0x134c2938a490b0e 0x17bc2f285b91196)) (q (w 0xed450b827106b2 0x106c33a87d70e4a 0x104405c83b9076e 0x1c8c38b831308b6) (w 0x1c4c38c82bf06ca 0x124451946758062 0x2924137852909ee 0xed4226844b151e)))) (q (q (q (w 0x155227bc3bd0d76 0x24c2e383190572 0xd64262801b04ea 0x17dc483863d06b6) (w 0x100c40689d30cd2 0x116c38f86750e3a 0xee436b87110e36 0xc4c38c80b9076e)) (q (w 0xae638b872306ca 0x2e41da82c104c9 0x9960188713051a 0x54218cc93f02d9) (w 0xae414682650822 0xae20a8c0310e26 0xa14434426584d2 0xc2408b83ae86cb))) (q (q (w 0xbcc15c80b9076a 0x20ba22dc0310e26 0xc241d7845b0522 0x1c4c15c80b9076a) (w 0x3cc494445b8062 0x10cc4f4842a8ceb 0x1c4c17982650822 0x54438a89d90062)) (q (w 0x126c544415188b6 0x11d41388421086a 0xff433a846305e6 0x20fc2ff89070c1e) (w 0x1c7c20187f113a6 0xeac1d78803055a 0x1c4c05c83b50e32 0x54438e82b90062))))) (q (q (q (q (w 0xb0402842658e46 0x18f44e1880480a3 0x1c7c20189d3120e 0xafc05c83b500a2) (w 0x103c01887130572 0x99439181510e3a 0x5462788a1a80a3 0x1dc184827905e5)) (q (w 0x261418286770a12 0x20342ff866907fa 0xee4388871b0fe2 0x1bcc390841b076e) (w 0x2e415f80510816 0x1c5401887130e32 0x1c4c20586f302a2 0x1c6438b80b90062))) (q (q (w 0x26320a8c2bf00a2 0x9961e9828312c6 0x1c8437984c711dd 0xcc42f68677060e) (w 0x1c92132c3b504ca 0x264c13884e70796 0x19dc03b82f105e6 0xc43898721130a)) (q (w 0x2e415f8051076a 0x115c54742798e32 0x9e424585290956 0xafc02883b507a6) (w 0x1c6405c83bd0d76 0x24a404d810484f3 0xb1403081170226 0x9c417982ef00ee)))) (q (q (q (w 0x1c5413c830906b2 0x17fc33483fd04ca 0xc438987f1101a 0x2a441de86bb076a) (w 0xafc02887190172 0xf4c22b882284cb 0x23bc29484c7151e 0x1aec1da86f30916)) (q (w 0x5441324279877a 0x161c29441518e2e 0xab42318475093e 0x1dc2be82f102ba) (w 0x261418286770b2a 0x20a42d7890707fa 0x1c8440687f113a6 0xc438987110e36))) (q (q (w 0xafc02884b5076a 0x1c6405c83b70772 0x298438942658e3e 0x133215cc1510062) (w 0xd64184839510c2 0x1c3c2d785a10bca 0x13b429382350b0e 0x9c414281cb04de)) (q (w 0xc43898a170962 0x106c13284f7076a 0xafc38b805102a2 0xae438a87190172) (w 0x2a2c135826e84cb 0xae652b826b881a 0xf2e26984e70e0d 0x9ac15c826d088a)))))) (q (q (q (q (q (w 0xc43898265081a 0x5460a882bf00a2 0x134c273865d0e49 0x141c250825a84cb) (w 0x20a43f285af07fa 0x9ae406883f0fe2 0xeba15cc3c31441 0x19dc32a83330cea)) (q (w 0xa1417987f7130a 0x2e41da871904de 0xc4389815100a2 0xed439082b909da) (w 0x54402882bf0172 0x287215cc0310e26 0xf0e1d784cd0146 0xf0c19989c30be1))) (q (q (w 0x131c0fb43c38a4e 0xbbc179842b0586 0x13b413782850896 0x2e41da82b90786) (w 0xc43898151057e 0xccc50e41f780a2 0xed429384c90996 0x144134840d0172)) (q (w 0xf2c0fb8151057e 0xbca028c2bf00a2 0xfd425c4151850e 0x1c5c1da89db0e3e) (w 0x1c6402880b90776 0x287a0fbc0310e26 0xb0c44c826f0652 0x4a4148867710fa)))) (q (q (q (w 0x276c20882111426 0x276c20881f7078e 0x1441e486bb076a 0x2e439383bb0e2e) (w 0x1c8c01887130e32 0x7dc21d871c83ef 0x10720fbc7270e46 0x2264143826f064e)) (q (w 0x24a417882f30586 0x1c4c1da81f70a22 0x1c5c1e486bb0062 0x1c6405c87270776) (w 0x846189835a83ef 0x2d4134c0e90235 0x2240bf8a8e8573 0x12c02d81090116))) (q (q (w 0xf0e1898358857f 0xa0c1e5c36f04dd 0xbcc13883c30e2a 0x144093869900ee) (w 0x19a401887130e32 0xf4e38b8723101a 0x107638c805113ea 0xd7a062c28d0189)) (q (w 0xa4444c82b90cda 0x47417982bf04e2 0x49c34c80c50e2a 0xed40fb871900a2) (w 0x27fc01887130172 0x1c641de86bb00a2 0x31601887130172 0x129c0e589ff0119))))) (q (q (q (q (w 0x292431784750066 0x1a6413287f10a46 0x4741da80c5024e 0x1c6402880b907ea) (w 0x7dc39080310e26 0x1c5c028841d13ea 0xafc16740c58e32 0xf4c13c89ff05e2)) (q (w 0x1aec06281290cee 0xc43898717077a 0x2e4028811d076a 0x2262062c1f70e32) (w 0x15ec1d880c30586 0x1a6408e80ed0236 0x3140188713024e 0x1c6402880b9076a))) (q (q (w 0x1c4c38c805113fe 0x14409186bb0062 0xa844e240518e32 0x14401887130cca) (w 0x31626a885a8173 0x219a0fbc94d00a1 0x1c92132c4d50626 0xc240b941a38346)) (q (w 0x96c27e85af099e 0x78c4c8815903ce 0x12c4246846b0396 0x1fa438e81a30956) (w 0x1c3405d82650e46 0x1c9c38b83b50172 0x210434c8725054e 0x285c4aa89490e2a)))) (q (q (q (w 0x199415082ef07a2 0x1c4c0288a7b03ee 0x210434c81250062 0x2e602880b90cee) (w 0x1444aa8ab30e49 0xa8408982f282b3 0x1bfa0d1c3ff02e7 0xe0c34c85310b72)) (q (w 0x56439186030172 0x10344fd40b980a2 0x1c4c0d1805082b3 0x219440b41f78062) (w 0x7dc1da839d0bea 0x1a641778313055a 0xdc41c182a10e2a 0xc43898a7b04de))) (q (q (w 0x7de38b872300a2 0x285a132c95500a1 0x178a13cc2a10b82 0xc43898a170fd2) (w 0x1c9415082a70e42 0x1440fb86030702 0x1c4c0fb860304f2 0xc602880b90062)) (q (w 0xffc08e82651035 0x14405c8031079e 0xffc1c088428063 0x2e6277852680a3) (w 0x8c20fbc4ef0a49 0x167c10d42658aba 0x18342a280308573 0x1492018c0310cae))))))) (q (q (q (q (q (q (w 0x152428c42bf836e 0x107606f839e87a7 0x10ee01280a10291 0x1cf222dc0e90db9) (w 0xbb41d9448d899a 0x102224dc32f06d2 0x90428d44a18e06 0xa3c1d482f48973)) (q (w 0x3ac22d43a99296 0x134c26a848c88b7 0x131e2ad893c891b 0x13c60e681cf0a9d) (w 0x122227bc3db04dd 0x8dc12b44fd85b2 0x7340e781528a13 0x3400586dc8a93))) (q (q (w 0xc76010831c8ab7 0x13222adc0070ab5 0x102c2bdc34d0686 0x178e10285268b0f) (w 0xeaa2cbc2c10b2d 0xd622f6c3b1014a 0x26b22f8c3a31102 0x17d6044808b02fe)) (q (w 0x180e28387fb0849 0xa9c137460d886e 0x102c2c38a190cab 0x6ce0d984ae8caf) (w 0xbf433c80770e59 0x6e4030465d860e 0x9ba332c105020e 0x1ff4502466d850a)))) (q (q (q (w 0xa3c03a82f28ceb 0x1aee47a83ae8cef 0x174a36bc1f10981 0x90446a45d38aee) (w 0x22f447588f50d8e 0x1bfe29788f88de7 0x217c12d47078476 0x1c6e06686f08e1f)) (q (w 0x12de26884b70991 0x14bc11d885f04ad 0xa5e15082968e3b 0xcb4268472586d2) (w 0x79c0f887a70faf 0x132410484d08fb3 0x68446047e9865a 0x1fa40fc84d08fef))) (q (q (w 0x14bc4c747e9865a 0x3d4079890c8ff7 0x131c5234805917a 0x32c37644c783ba) (w 0x5ec0b64811819a 0x190a0bdc42b0866 0x5ec20084c50fc6 0x1e6409481d303e2)) (q (w 0x1dc03d83310d02 0x26fc18482f3108e 0xa3438b878f0a5e 0x190e3988813117a) (w 0x15240f781650aa5 0x96c28482190436 0x11a431285b90b3e 0xab41628795031e))))) (q (q (q (q (w 0xe417a8401024e 0x204408c817b0d4a 0x190c05a80cd0192 0x14bc14687310e92) (w 0x1c5c3c78813117a 0xb163af86eb0f22 0x1dc34081291169 0x190e39882f300ca)) (q (w 0x24c0f4843d1181 0x10940c4818d0026 0x70c0e3821b042e 0x16bc3f688590fb6) (w 0x1f8e0b3852f04b6 0x1a0422c81850119 0x1f8c0e581d30962 0x14bc3cd860d0f2e))) (q (q (w 0x59c3af86eb0f22 0x1a9409388b110aa 0x9c439887490fd6 0x101a22cc6430506) (w 0x4c04981f11456 0x85c213818f031a 0x1f6c0e181c70436 0x96c2d787ed10b2)) (q (w 0x22f2306c1670a5e 0x1c5c3c7881308b2 0x1a92162c2c51242 0x12c43d24459824e) (w 0x47c38e4643886a 0x8ec09082588dd7 0x1a9c19885fa8ebf 0x79c0f881250f4e)))) (q (q (q (w 0x1d7c36382171152 0x16343f685590b5e 0x1d2c399852f038e 0x45c03288130196) (w 0x22f403b868303a6 0x163616283e70e32 0x26fc21883430ca9 0x57c0b387a1051a)) (q (w 0x1ccc38c88bd0b1a 0x204c06582c507ce 0x47c3f586a68b1b 0x1c6437787610c1a) (w 0x6f403145fb84e2 0x1e9434184af0116 0x17ec0e581d503a6 0x29449086c706d2))) (q (q (w 0x163408d809d01d2 0x204c45e80090196 0xf9c3a587330e32 0xa3c378409d858a) (w 0x211c08d82f30096 0x22f416283e7013a 0x494306404b9026 0x1242fa428f83a6)) (q (w 0x2484147868305e2 0x1d8445e8271051a 0x211c3a587190dde 0x1a9c04e80cd0de2) (w 0x1ccc409804b0192 0x211c17982c507ce 0x197a025c8bd013a 0xca4137409d81ea)))))) (q (q (q (q (q (w 0x26241d98285058b 0x16360c787a30582 0x41c3d5858311e9 0x131411a823d0802) (w 0x26c3d381f1045a 0x17ee02583090666 0x10cc306c40108d1 0xab416082ed0f46)) (q (w 0x1d7c36385fb0766 0x168c483863d0b5e 0x16340e2858b0fda 0x1a0c42681d30e96) (w 0x14bc032807700f6 0x1e840af82dd0096 0x163638c873302ce 0x47c3d381f10dfd))) (q (q (w 0xd443638891099a 0x1a9c1d786bb11d6 0x9bc061809f0142 0xa14161874b0de2) (w 0xbcc17880b50522 0x1e84025858d0236 0x163638c873302ce 0x2742fdc07b1149)) (q (w 0x12c0b387a10b1a 0x190a2c6c7330e32 0x70c21281cb03aa 0x8c42d388490ffa) (w 0xb0413887a3031e 0x163438c89df05e6 0x3b4363823b01b6 0x1ec45287a10e96)))) (q (q (q (w 0x28ea321c04b013a 0x197e0e3821b00ca 0x2323f1c7ed10b2 0x124c03d803503c2) (w 0x9bc059800700c2 0xd2410981bd0de2 0x14a416082c30136 0xec408381090a4e)) (q (w 0x1eac36383d7075e 0x95420482350476 0x186321804b0a5e 0x31c06182c30de1) (w 0xd26025811b05e2 0x1c6403087e30b5d 0x186321858d0e66 0x61417983491359))) (q (q (w 0x1a0c2588077011a 0x72c0ea81d30f4a 0x1d2c321871900c2 0xd264c6895080c3) (w 0x1bc378858d865e 0x190e08c885100e6 0x2344184840111e5 0x214449d83b308e6)) (q (w 0x10c415389bc8fc7 0x13c03e802306d2 0x61c0c787a30fc6 0x1e843f688ab038a) (w 0x96c45a815f0b5e 0x214429781251152 0x464032874b11a6 0x1c64321868303a6))))) (q (q (q (q (w 0x1a9c3f588508c87 0x190e02580610c86 0x166c11e848b11a9 0x11b43f18187045a) (w 0x249420187a3058e 0x18f4262840102f6 0x7c410c85990b46 0xc24196836711a2)) (q (w 0x32c48680b50e96 0x166e4698851019a 0x1bcc3d0828902f5 0x168c234822d0806) (w 0x8642ce85990c42 0x2144468841103e2 0x1c644bf818f11a6 0x8e412a46f38e96))) (q (q (w 0x7a42a9854902a6 0x8640b0816503de 0x18942dc859f0436 0x1bcc3f4840108d2) (w 0xab4163897f031e 0xe42cd83b3075e 0x2d406680cb121a 0x12c29786430236)) (q (w 0x1c64377879f0ec2 0x1d2c03088d310a2 0x15240c685528b37 0x16e42ae82550462) (w 0x237c30981ef03d2 0x184e0b3852f084e 0x10043ec88ed045d 0xa4c49281670c26)))) (q (q (q (w 0x1e7c3b0836904e2 0x234c42887190dde 0xa4c21946438022 0x85c0af81670f42) (w 0x156431f84c50802 0x23440f8822f0b4a 0x8ec3218309065a 0x3b440281150d8e)) (q (w 0x234c3a5859b01b6 0x18442887190096 0x11cc15e846c80c3 0x166e30e8466857b) (w 0x16960c7823b0fe5 0x9bc321c2a70861 0x2492379c473081e 0x26f41538431116a))) (q (q (w 0x61c0c7897f0de6 0x23ea3ecc321065a 0x18f436084c307ae 0x162c3bd82350476) (w 0x1f640e288cd0fe6 0xc2419688d103e2 0x19f41b4812903a6 0xc03980210046)) (q (w 0x1da4032804b0a5e 0x1d14469871307d2 0x1b023ecc06107d6 0x1fcc3bd823b07ae) (w 0x1f8e0e9852f119a 0x103c13782890de5 0x1f8c0c7897f08e6 0x13433e83b10252)))))))) (q (q (q (q (q (q (q (w 0xcbc372806f009e 0x1da4032804b0642 0x45c3a2871307d2 0x1363ec806107d6) (w 0xfac389815f1175 0x1bcc196804c8de7 0xcbc372806f0cfa 0x19402587d90692)) (q (w 0x1841f483eb0ed2 0x74c3fd404d822e 0x13608c804c8de7 0x1da635180cb0d2d) (w 0x22d42e4828d0865 0x213c0a7800f0292 0x1dc03c80651252 0xde430347d980f6))) (q (q (w 0x18409487d88fc7 0x1e403d8077001e 0x13403d80790dba 0x22d43368782801f) (w 0x17b41d983450e5e 0x1b0a3ecc06505da 0xb0433287850b4a 0x74c29782ef074a)) (q (w 0x1b0a2d2c09b0cfe 0x1fcc3c6823b07ae 0xb043c2818f119a 0x74c29783b3075e) (w 0x19943ec85a48ccb 0x214c33f86e90252 0x12c00780f30936 0x1e4032806107d2)))) (q (q (q (w 0x3e08c804d00ee 0x23c2026c7e30d2d 0x53c3f485cd0246 0x126e36e86e10bfa) (w 0x9c414986131249 0xcb43f483690802 0x234c00888f111a2 0x1d1436081230476)) (q (w 0x1dbc3ad86e30e26 0x1841f5849b0752 0x46c07a80ed01b6 0x109a1d4c00f0096) (w 0x10043c1816104e2 0x11cc205815305ea 0x6343c285530582 0x8c40c3818f0312))) (q (q (w 0x7bc2d785a10fb6 0x208412b878903d2 0x44091823b11e2 0x1c5439786e90d86) (w 0x1b9c3ae8781104e 0x3b407a83a910a2 0x12c297811b01b6 0xea6007806107d2)) (q (w 0x126e428800f0ca1 0x209a2d2c2c305e1 0x12c42885a50936 0xea4007806107d2) (w 0x86c201890a8937 0x1b843f4818f0b9a 0x18b436e8167029e 0x10cc15682c10b92))))) (q (q (q (q (w 0x16940a4814f05ea 0x1c7447585fc85eb 0x45437083af024e 0xa0c1b385c902ce) (w 0x1da405a82f5051a 0x169436e83e90192 0x3342d28899019a 0x59c2188924822b)) (q (w 0x19f40e9895302be 0x63c15382a90112 0xb1c1a5897f04de 0x2d41d983af0092) (w 0x33440286e50e26 0x45446983eb0e8a 0x126c0258061001e 0xf5c08440498752))) (q (q (w 0x8f433e805b0ef6 0x1bfc37986c1046a 0xa2413742f58e0e 0x124163840d06a2) (w 0x24ec3f484cd075e 0x79c0f888d1065a 0x1a843a2812705ea 0x1c4c372880511a6)) (q (w 0x126c06480cd022a 0xfac02583a9016a 0x24d2024c00f00c2 0x1344266840d06a2) (w 0x8f41eb878c822b 0x7c438386ff0d86 0x49c16081150f12 0x1cbc35183b3075e)))) (q (q (q (w 0x27c05086e910a2 0x46c05a80cb0186 0x12c007804901e6 0x5ea007c06107d2) (w 0x75438c4049851a 0x186087800e8097 0x3a08ac47508e1 0x18f426142f58222)) (q (w 0xea62c981c286a3 0x126e38c83e70e2d 0x1cc2261c1f1042d 0xbca309c73307ce) (w 0xd8c179428d851a 0x1c4e2c481c28dff 0x1bfc38bc98d04dd 0x1e9c1f387988e33))) (q (q (w 0x79c0f88401099e 0x21643ed8217084e 0x215a24dc49b02ce 0x95c11a823d0a4e) (w 0xd2c1a6849b0b5e 0x1bfc1b482710e32 0x184c007811d0a5e 0xa3614689211236)) (q (w 0x126e13184131181 0x44600781110519 0x44417a86ff0691 0x216410b406180c2) (w 0x10b449241118b5e 0x13140af81670802 0x16bc42c88ab042e 0x3c08e852f04b6)))))) (q (q (q (q (q (w 0x234c3a581f11302 0xc84184828d8caa 0x43c1a4832d11a2 0x8b2267c8bd001e) (w 0x168410b8613837e 0x8ec12b85af10b2 0x1a0c09786c70dff 0x1d2c0f884cf03a6)) (q (w 0x234c4c0811d0a5e 0x43c1a4832d11a2 0x1b02267c8bd001e 0x74c33e812f0dfe) (w 0x2a34137467d823a 0x85c4c08167124a 0x216445584c50802 0x1dd40f8867d0bf2))) (q (q (w 0x14bc26783eb0e8a 0xc244698981023a 0xd2419688d10642 0x18445e800f021e) (w 0x19f608e8808899f 0x59c492858304dd 0x1314200821702be 0x19f42d788591156)) (q (w 0x14bc1f5874503e2 0x2344190830911a6 0x3c0878349065a 0x1844c084cf117a) (w 0x234426781d5051a 0xd24184832d0642 0x260445e800f021e 0x3cc2c6406180c2)))) (q (q (q (w 0x18617a8060851b 0xa5e1b48023052d 0x8601080230865 0x2332011c2ed0579) (w 0x227413742ed831e 0x133e0e98a4685eb 0x1c843e182ed0f9d 0x182176c7530d16)) (q (w 0x214c030c00f0226 0x45608a84a68cfb 0x61c3c2889f11ca 0x133c46684c70b6a) (w 0x184007811d0a5e 0xc1c1f4867d03ae 0x26c10980b2898f 0x1994295810b068e))) (q (q (w 0x4b41eb847500b2 0x1b0c233807f01da 0x8d411d89070aca 0x7143f9858b0b22) (w 0xab41608785031e 0xec203fc11d0a5e 0x1e12085c0ed07ae 0x61c0c7889f022a)) (q (w 0x8ec3af87f30b6a 0x1e3403f810b0d86 0x47429786e9098e 0x1844098851001e) (w 0xc1c33e81d707d2 0x45647282f080ff 0x8ec3f9818f0f0a 0x2144007811d0a5e))))) (q (q (q (q (w 0x1d1c33e81d500c2 0x19fc03b812f0d86 0x184428800f00fe 0x24067407f87d2) (w 0x23944ef40cf8006 0x1684118818f0f0a 0x209c11d82590b5e 0x3b407a80f30d86)) (q (w 0x214408e852f01b6 0xfa40ea86e91026 0x84e030800f0cfa 0x456030811510a1) (w 0x22943368329104d 0x19fc1d7828f0f06 0x4b409783d70d46 0x8ec11e86c30f1a))) (q (q (w 0x1cbc138875d0dce 0x7a423d849a851f 0x58404bc03b012e 0x8b42338469002a) (w 0x168445181c30462 0xa3c12c85af0fda 0xab416182f30e5e 0x214408e852f05e2)) (q (w 0x1e140c786e71026 0x1fc0328213022a 0x19f41f481d50dd2 0x202203fc061001e) (w 0x19f4007811d0a5e 0x228c48884668427 0x1e8c0c782130b5e 0xf5c08582ad0582)))) (q (q (q (w 0x8ec11e86c70f56 0x1fc33e881310a2 0xd52109c23500c2 0x4543d1428f83e2) (w 0x70c0e3818f00ca 0x9642d787ed0cfa 0x3c08e807f0096 0x119a194c52f0426)) (q (w 0x8b41188469012e 0x1fb42d088a3038a 0x16bc0b28161031e 0x96419482ad0f46) (w 0x1ccc08982f1022a 0x2144007811d0a5e 0x12c377867d00c2 0xcda025c21300fe))) (q (q (w 0x12c374407f868a 0xfa43d2404b80c2 0x12e02580610f0e 0x95a04bc1670f41) (w 0x8b42d082138b5e 0x1842194c1f1023a 0x14a448784910136 0x4bc1eb8527075e)) (q (w 0x8f411d878d0d86 0xca63c48329046a 0x13bc24880b30c21 0xebc2948511068e) (w 0x4b409783d70a4e 0xd5611a823b0d86 0x3c08e852f04ad 0x9bc0a888268937))))))) (q (q (q (q (q (q (w 0x100426889870666 0x228c116846903ce 0xca424d85af0b42 0x4543c2867d031e) (w 0x44c17882ad0586 0x214408786e90e5e 0x3c03088130096 0xd543c6449b8a5e)) (q (w 0x63c194849b047a 0xbc408a82c30f0a 0x12c33e852f0e5e 0x43c374811310a2) (w 0xca60308813001e 0xd5613783270d75 0xccc206851d075d 0xbcc378866d1542))) (q (q (w 0x4541aa826d02a2 0xca41f482f10586 0x3c08781130096 0x54603088511026) (w 0xd564dc82a305e5 0xd541378327129d 0x454428804b02a2 0x204c007810f0226)) (q (w 0x72c257410f80c2 0x119c12c847502a3 0x169c2d086210b5e 0xab408e852f045a) (w 0x63c428804b05e2 0x3c08981150f46 0x43c3d381f10cfa 0xfa439980610dd2)))) (q (q (q (w 0x2ec379404b8652 0x4b409786a70d06 0x7c4025823b0d8e 0xfa4399810f0f4e) (w 0x3c08e86e90652 0x10b2007c67d00c2 0xd34286404b8892 0x7a411f822c80c3)) (q (w 0x14bc05d870e821f 0x1a044bd81d30227 0x3c08e8137026a 0x494089411587da) (w 0x30c06386ec847f 0xd56420800e8653 0x3c11f88410d49 0xf6c4ab449b87da))) (q (q (w 0x1b1400783ff05e6 0xd544bd8113023e 0x211424d868100ee 0x26b2089c11507da) (w 0x12c404682f3030a 0x1a044be807706aa 0x44c0e581d303aa 0x44e08a83ed108a)) (q (w 0x190a08aca63001d 0x57c08a8355850a 0x2114089816712ee 0xf6e4aa800e822b) (w 0xc2425d84cd0f31 0x10d4218827106ba 0x14bc282850709a6 0x1e6a1aec1e707da))))) (q (q (q (q (w 0x1fec1f6835d07b6 0x1f942d785e50176 0x4d44bd825b0b66 0x74c08e800f0a5e) (w 0x25dc08a81370d02 0x3c089815f02ce 0x44e1f6873107da 0x1c1a08ac3ff001d)) (q (w 0xa8c14c435d83e2 0x126e1a5895687b7 0x25e214cc2a10531 0x114c25541138226) (w 0x207432a850c898f 0x133e26584c9014e 0x133a28ec57b09ce 0x25c39944cf8af6))) (q (q (w 0x15964678030812f 0x1dd43dd827705d5 0x16460ea84a48b17 0x14c22d3c5411399) (w 0x184611e85e5922a 0x190e00580070b99 0x3400580070dc1 0xe9c1a283388cab)) (q (w 0xe9e2c18294868b 0x13e627c892309f5 0x57227dc48b0959 0x1c922c1c5570c16) (w 0xb341d946658662 0x1a4426a868c8cfb 0x1bce27385248dd3 0x1cda300c6010421)))) (q (q (q (w 0xabc4d946ff8806 0x134c51a4707856a 0x1c6624985248e1f 0xfea088c11104a9) (w 0x10dc252471d85fa 0x10b23adc1d50e43 0x131222bc4571136 0x15144ee475f8c7e)) (q (w 0x1f661f9800f0edf 0x149a3f1c2b30741 0x21544f347f3849a 0x71401d82308ff7) (w 0x20160c787ed0b42 0x27da409c18f08c9 0x20b40e34817854e 0x208632484e29037))) (q (q (w 0x20d2413c2c105e1 0x1514518482d8a8a 0x1ffc335482f824e 0xb3c17847ff8806) (w 0x20ee1b88958906b 0xb741f889650e5e 0x31c36e483d801e 0x4dc1ff48458186)) (q (w 0x44e1a98112908f 0x291a1a2c0a50689 0x14d449e484d8a72 0x536006814c909f) (w 0x842428c5351261 0xfbc114421187da 0x1c762a0871c8453 0x27b23adc53b0eb5)))))) (q (q (q (q (q (w 0x47c1ae48538a8a 0x200629d880086bb 0x278242bc5331329 0x14e4459485b8a82) (w 0x17c61f685f090bf 0x3ba430c53f136d 0x14d417c40ef87ce 0xfa61f48a5c85f3)) (q (w 0x1c721e1c3ed0785 0x14ec19d43ed87d6 0x1c762a188088677 0x266a1f5c3eb10b5) (w 0x14e4493485b87de 0x184629c861090cf 0x28a2434c3f114dd 0x7c53f487d8a8a))) (q (q (w 0x217e124885e9103 0xfe2441c4030845 0x9dc21248999052 0x22ce30584069163) (w 0x1f5245ac87310a1 0x66245dc7c1086e 0x156237846d00aa 0x1f42236c49708dd)) (q (w 0x1f1a45ec7bd086e 0x181a460c7b9086e 0x232e003800b001a 0x1e321d3c3a70865) (w 0x11a2219c78909aa 0xaac01b48cd8566 0x12fe18984be8557 0xcf624884f90679)))) (q (q (q (w 0x1c005800d029d 0x2346006814889f3 0x234e3e784d50f95 0xda22d5c5790b55) (w 0x1c3c28c449b8936 0x1fc42fb8659073e 0x7c410c470f901a 0xe9c22b816c91ab)) (q (w 0x25ea46bc17b052a 0x59c43648df9292 0x75c252869b0c72 0x1abc338843708ee) (w 0x26e403280770d32 0x14cc28786ab05e6 0xfc435089890d5a 0x90434e41d78d46))) (q (q (w 0x11dc299851b0c73 0x14cc31c825490db 0x21b433085b903aa 0x25ea31cc699076a) (w 0x18e434983d114c2 0x3a31cc00f0d5a 0xe0435946619292 0x26241e386af0c72)) (q (w 0xf3c13786b5050a 0x3c330897b079a 0xa9c0eb86b28c73 0x9bc31c89550542) (w 0x3c1e786b5079a 0x3a0ebc00f1292 0x210a0ebc1d711be 0x20ec351463986e2))))) (q (q (q (q (w 0x75c4b386a107e2 0x3343b441d7801e 0x212c12a435386a6 0x2c00686969097) (w 0x162412a486d800e 0x59c3964589838a 0x187440948df8ee2 0x166c40a48e58386)) (q (w 0x139c286459b831e 0x23b60c788fc91cf 0x23be3b682b30f1d 0x59c4098909042d) (w 0x185a478c1f10806 0x5d422382d5067e 0x11a426284c1053a 0x23c40e18423084e))) (q (q (w 0x1ff44248403031e 0x166431e859d0c42 0x16660b381f1042e 0x185e394818f0e71) (w 0x3c3a5853d132d 0x3400386f091e3 0x14f43fc48f98016 0x190e006864291f7)) (q (w 0x1efa1d4c3a90a61 0xd2247ec73f02ce 0x14d43354909865a 0x70c01e87f69217) (w 0x1c4c12a47f7838e 0x108c2698968921b 0x15643078503042e 0x7bc10e490f8fca)))) (q (q (q (w 0x223248dc091122b 0x41a48fc82d09ea 0xf5c293492187c2 0x248e3c6877d0d86) (w 0x205439c81670f71 0x10243e44925838e 0x102429c8666924f 0x24a629c84a08ccf)) (q (w 0x1f320f2c17d03c9 0xba2498c5430a7e 0x6dc045493984ee 0x91433141bd837a) (w 0x1f9e3f382548cc7 0x24ee1e283c10b8d 0x135626a84df0b05 0x1b5a00cc01902d5))) (q (q (w 0x22920b5c7890866 0xb6c243407580ea 0x121e310846485b7 0x1432010c021074d) (w 0x15dc24243a78892 0x11dc243890a890b 0x99613285308b07 0xcd236bc0c50f11)) (q (w 0x1e2a19ac4d1142a 0x22963bf800f11f6 0x23ee126824f0aa1 0x12ba485c44d09f5) (w 0x2e42a8493d8922 0xcfc27240b991f6 0x15462c0854e89cb 0x149a2c0c0e30465))))))))) (q (q (q (q (q (q (q (q (w 0x222425848fb89ce 0x100440948898f0e 0x109c0c78406927f 0x304009801b0392) (w 0x7bc278857d0ace 0x85c10d84c303d2 0x215c3c4456782ce 0x11d41dd851a928b)) (q (w 0x253e0d884af0efa 0xc24076899d0ef9 0xaf425b811b055a 0xc0028073018e) (w 0x2514205894f11ae 0x1e1c0e587f10cb2 0x4740e9867f03aa 0x95c09186c30d46))) (q (q (w 0x16e442985670f06 0x20fc307823d0efe 0x14e429885930b3e 0x1b9c007878d1252) (w 0x1cbc38a878b0f02 0x293c40948d78e8e 0x7c4278857d02ba 0x1e140c78611021e)) (q (w 0x214c3c3856711ae 0x183c48381cb03aa 0x16e42c9859f0aba 0x14c441f89d31252) (w 0x1c5439786e70f02 0x1e343a3823d0a72 0x111a46bc77f001e 0x111e2118427053a)))) (q (q (q (w 0x16ea4a2c5391489 0x14c42cf81ef1236 0x49c2b389289237 0x164c3738781128a) (w 0x20fc30785310b3e 0x22224a7c5390f06 0x1022444c1cb03aa 0x2224494495183aa)) (q (w 0x235c3c6894f0836 0x1cbc3a3800f0efe 0x15ec33648898e2a 0xf4a336c40b02f6) (w 0x1b5c08e83ff076a 0x1e3429c878b0866 0x1824203816287a7 0x4c2a385530a9e))) (q (q (w 0x70c10d818d0312 0x7bc3f688590fb6 0x212c2d781f103d2 0x8f429c84090222) (w 0x266417a443382ce 0x19fc46bc1370daf 0x7540e987871253 0x17ec336494f8396)) (q (w 0x6342aa43d387a6 0x8b40b280910c16 0x130c46a8901080a 0x1d743c4816b03e2) (w 0xf4c32b416b8dce 0x1684455816b0f06 0x10cc20485af10b2 0x1e043738889129e))))) (q (q (q (q (w 0x8f43c5845d0eba 0x1d1c39787150f1a 0xf4e389840882d7 0xf4c0e581d31251) (w 0x1e340b388190f0e 0x204a219c785031e 0x153c304847d02ba 0x7c40f785470aa6)) (q (w 0x228c402822d021e 0x16bc0b281610b42 0x63c11e840907a6 0xf1c09b8a6287a7) (w 0x7540e987870cfe 0x1e14219878307a6 0x1b9c3c0875d02d6 0x1e3444487150e5e))) (q (q (w 0x5ae44489550e8e 0x85a1e9c875042d 0x63c3c2443382c2 0x5940b088be88fb) (w 0x1792336c189031a 0x22cc0b145e5831e 0x58e0f788bf0aaa 0x183c429856704a9)) (q (w 0x20fc2dc85930b3e 0x12ba389c5450a62 0x7543c388198916 0x151412a88758396) (w 0x1b9c3c087129113 0x1c4e397877f001e 0x1d1a27dc4fb0f0d 0x21e2389c7150e26)))) (q (q (q (w 0x61c0c787850916 0x15a406080130392 0x7340f4878702a6 0x85c10d81d5039e) (w 0x164c2cf885304aa 0x1e04298891b0b72 0x1c5439787470dce 0x1dfc2a2800f02d6)) (q (w 0x130c2cf853090a7 0x1cbc3a388530f12 0x214e3bf8545001e 0x57444484690f09) (w 0x22fc27880430afa 0x6fc116823103d2 0x241c2dc8255039a 0x12d44e985310b46))) (q (q (w 0x1d1c37387810eba 0x1dfc2a2800f02d6 0x1c54397816102ca 0x8b40df82549113) (w 0x274c29885a30b72 0x214c444878903e2 0x3c38a872f0e8e 0x1c4c3c1877f0a8a)) (q (w 0x130427284c48e27 0x15f4324840509cb 0x138a429c54f0aae 0x159c508876f0682) (w 0x70c0e785570c92 0x183c10b84c3044a 0x20fc2c9859f0fca 0x8e42a281670a62)))))) (q (q (q (q (q (w 0x21843c34567846e 0x8940e181d504a6 0x269c2164889842e 0x2052459c40b0996) (w 0xb5401f848903aa 0x22cc3c2846908ca 0x1d740f38225117e 0x8e43c085570c56)) (q (w 0x10b2232c2370dce 0x1dfc2a2840b0c2a 0x10c25146158f16 0x1e140c784690466) (w 0x57423289750c2a 0x5840a9854f0afa 0x1f94444815f02ca 0x241c2dc85930b3e))) (q (q (w 0x12d44e98531107e 0x1e0c11b82390a8a 0x1dfc389878b0ace 0x1c540b5850f001e) (w 0x1e0437387470e5e 0x6342c044658eba 0x135c04a831b0aa6 0x274c31e84c1098a)) (q (w 0x13f423340958b86 0x49c02188a50e3a 0x8cc04880c10aa6 0x18ac04a8405031e) (w 0x153c2ab85690afa 0x130c219816502a6 0x25d448385b90b3e 0x1e240f889d30a62)))) (q (q (q (w 0x1e043ae856708ca 0x143c38a872f0dce 0x1dfc2a2800f02d6 0x1d1c38982370472) (w 0x257c10b40958f16 0x1a8a060c1670eb6 0x1e1c0ea8481105e 0xf5c222840d0916)) (q (w 0x139c37988fb07be 0xc6e20d877f001e 0x167c18d84c30f11 0x151400781670a62) (w 0x8ec36182350efe 0x49c44c86228637 0x12043c286a31026 0xf5c22284010816))) (q (q (w 0x23ec23a83b507be 0x151400784e70de6 0x2442219c7830efe 0x10c3be846707ae) (w 0x186c491446581c6 0x11942a980e10132 0x1394202818f0466 0x153c2ab857d0c92)) (q (w 0x130c0b2816102a6 0x14c4483863d0b3e 0x10cc3c481f113a6 0x1b9c3c0875d0636) (w 0x1dfc2a2800f0a1e 0x1b0c11b8239046a 0x1c4c04a84ff0476 0x5ac38a872f0e8e))))) (q (q (q (q (w 0x10d421b84fa812b 0x6c0e384250396 0x11ec409431b8026 0x10d42528786884b) (w 0x21e421688e908ea 0x136426044338816 0x10163048153080a 0x7e2232c013117d)) (q (w 0x13b429344a3814e 0x58c18d821a89cb 0x6243f688590fb6 0x95448685af031a) (w 0x1e043ae878510ea 0x58e0b3853f0dce 0xffc04682a91085 0x1b5a18dc065026e))) (q (q (w 0x1fb42d78257023a 0x1e1c33f831b11b2 0x24340e581d503a6 0x59c29f8163031e) (w 0xf4c43a847c82c7 0x7c40b141118222 0x58e0b3853f0222 0xc6e0e98a2d0cfd)) (q (w 0x1fb42d7855f04b5 0x14fc112831b0386 0x8ec36183dd02ce 0x3043c3431b82c6) (w 0x30629484750916 0x70c0e988470cfd 0x21240608785031e 0xf7418d82170b3a)))) (q (q (q (w 0x58c11a823b0d86 0x110423240c182ce 0x23a4281821b0f0e 0x62426988590fca) (w 0x16bc2d98187031a 0x954425890d0996 0x1e043ae88750816 0x1e240f3853f0dce)) (q (w 0x210c423416383e2 0x19fc18dc4b10896 0x72c0ea81d30f0e 0x58c3c2818f121a) (w 0x1e2c06087830a7e 0x1cbc38a816b012a 0x1f9c45941638e8e 0xaea1e9c53f10ea))) (q (q (w 0x11a423f839905c6 0x18242ea815d1026 0x8c445f85530aaa 0x168445188050fe2) (w 0x7c412a85890b5e 0x37411842e383de 0x2e431286c30aba 0x112c22688131086)) (q (w 0x12bc25884750922 0x1e1c45f857d02ba 0x72c0ea81cd09e2 0x19b41e9878505c6) (w 0x58c0af816502c2 0x79c0f881e90f12 0x14fc37387810eba 0x2543c580c10f06))))))) (q (q (q (q (q (q (w 0x1d1c397871502d6 0x101421987888173 0x61c0c681890aa6 0x864117822d0122) (w 0x21642d088ab113e 0x21d412a85af0b6a 0x1b9c3c0875d0f0a 0x5940af80c10f06)) (q (w 0x37629f811102c2 0x1e1c258888f07fd 0x95c0e581d5023a 0x8b42d085af04aa) (w 0x14fc05c80dd031e 0x2543c580c10f06 0x1d1c397871502d6 0x3061ee894c8173))) (q (q (w 0x1d1c05c823b0d86 0xbd205cc09502d6 0x47402840dd8696 0x2e44aa80948223) (w 0x2e637d84b0812b 0x22a0b1c18f0459 0x2a8c244416b80be 0xb8e22584b08463)) (q (w 0x11a21ccc917152d 0xf4e20189d3120e 0x10162ab8619088d 0x240a219c1d510cd) (w 0x9e452a44478566 0x4f609e83fe88cb 0x12c223ec0670389 0x115439d444d889a)))) (q (q (q (w 0x16ac125447f8ab6 0x13ee13b88dc8497 0x14341a582a70715 0x11540f084b08717) (w 0x157e0ea889289fb 0xa22b3c16710d5 0x7544e4456982ee 0x1b3c12487ce8b03)) (q (w 0xfb441588088b13 0x16762a2877e87db 0xe841ce80990a8d 0x266035806905c2) (w 0xb860b3881b1271 0x14022d0c1e70b75 0x5aa2d5c419082a 0xb441d0416b83be))) (q (q (w 0xee44e98a010be6 0x175602f81088b6b 0x1752304c6631275 0x2c406c45d5849e) (w 0x2c412681068c2b 0x5de0bb808c8c37 0x188e247824f0de5 0x18ae29f81d51461)) (q (w 0x222226c1e10899 0x150c2af466d80b6 0x19fe0f885ba8abf 0x3962a6856d01c9) (w 0x153609181290ce5 0xc3e1d0830f073d 0x141a2b6c1671161 0xf5c29446e78a8a))))) (q (q (q (q (w 0x1c4e09186c08df7 0x1c560f883130989 0x1cbe3e483bb0f29 0x1d1e12881b90209) (w 0x38607080e30aa5 0x1d7617b82fb1365 0x220a2dec30d0b79 0x63c3e3477d82ce)) (q (w 0x53419a477f8eae 0x1d4c0c787c2829b 0x1e1609386ae8f07 0x53600684f90299) (w 0x1523c4c2770f75 0x3c41d647db8916 0x1f3c42b87ca81e3 0x1d640c787c8875b))) (q (q (w 0xeb61d687cc8fcf 0x2e005800711a1 0xe3a15fc2bf0e31 0x1a82402c3690542) (w 0x19c3bc480985fa 0x614155481b8d1e 0xaae0648352830b 0x1c821a9c3f11271)) (q (w 0xf6436c47218a76 0xcf60ad833c8db3 0x121226ac14709a9 0x105c16d4485882e) (w 0x8c620b823085b7 0xfb2425c145117d 0xf9c30043ed8a8a 0x2661f7809887cf)))) (q (q (q (w 0x1f8a241c5430905 0x13b436c460187de 0x135620c84d48db3 0x1602333c23d0ccd) (w 0x14fc45345818a86 0x216629f8a308fc7 0x2e2319c5350c65 0xfbc187486b83be)) (q (w 0xfbe1c48880861f 0x1e8a43ac7210f2d 0x26641c6487988ee 0x22dc42b88ba9113) (w 0x1b2c06f8792911f 0x22dc44788bc9133 0xcb41d543ad875a 0x1e4c43a879a911f))) (q (q (w 0x180606f860090eb 0x1a72236c14b08d9 0x11d4295489f824e 0x229603882808a57) (w 0x22ae055813901b1 0xeba458c1390205 0xd404448b387ae 0x22f61de89969177)) (q (w 0x1312381c703114d 0xcf245fc145028e 0x6be3ed88e9035e 0x1dc2104c2090bc5) (w 0x294268433d8566 0x49c33840a38146 0x48c2fe45e38252 0x16f618b85bc8bfb)))))) (q (q (q (q (q (w 0x238415e8291081d 0x312148c0030582 0x1f6e3918727112e 0x262a1f7c00507dd) (w 0x2a0c0ad81bb11c6 0x165c2494897879e 0x3c1e78a83112e 0xcae079832a8927)) (q (w 0x165e3c583f10ef1 0x1f043de88950189 0xb04529866e912f 0x1e4140466f8c6e) (w 0x22440e9887a8503 0x14bc3ac86910e4e 0x21ee0c384708e4f 0xa844c483c70cdd))) (q (q (w 0x27ec1d282ee8cdf 0xf1c4dc840d0546 0x1d621e6c3cd079e 0x48433848d18492) (w 0x20f641e872c8ce3 0x1dea193c3271341 0x49433948d987e2 0x233c3dd48e1823e)) (q (w 0x19c434948cf8e76 0x1a2c09286ae8ce3 0x1a4442f867291c7 0x55423646e98dd2) (w 0x1984089809488db 0x240e00182ce90bf 0xe341a1860510bd 0x198400783ff026a)))) (q (q (q (w 0x1816007885f12b2 0x1b4c05d835d0ead 0x10342fd814e86bb 0x18141b8800e8cc3) (w 0x44e089809510bf 0x1f3c2c488d30a31 0x11b60a7846c8b13 0x1b023c6c8d90f19)) (q (w 0x237a360c6c307e2 0x10c446f46578cae 0x1cb4350823f02be 0x2544b883f103a6) (w 0x4dc4b782a70542 0x217c302800f026a 0x25cc45a85b0826b 0xa9c08f89b91346))) (q (q (w 0x1e34302838303ae 0xf4436083b512da 0x8fe42f8113001e 0x22404681b500c5) (w 0x8fc32b877680c7 0x1d14124828f0dd6 0xf441f880bb0d82 0x2544b881d7107a)) (q (w 0x3c3c6838307fe 0x217c2cb81130c0a 0x3c09a8863026a 0x5cc30241358226) (w 0xa145094173826a 0x225a0dac1350c0a 0x26ac38f423f925e 0x57c1768727038e))))) (q (q (q (q (w 0x194156840106aa 0x16bc45187ed079e 0xf440eb88e104b6 0xccc1d783cd1256) (w 0xbbc161866101e6 0x1dc0078989036a 0x4d4302828505e6 0x3a0dac1130a5e)) (q (w 0x6d60da86050706 0x3c1ff83cf0cdd 0x217c09a81130c0a 0xe940ac424982e6) (w 0x9b415086371312 0x6d442f81350c0a 0x5cc08a41598226 0x4541e78158822b))) (q (q (w 0x162208ac113001e 0x21cc3f2842f047e 0x22a42d885b302be 0x24ac37487db04b6) (w 0x19403b841111c2 0xa9c15082f31312 0x4d408986050a5e 0xf441da81150492)) (q (w 0x1f420acc113001e 0x5643c5873f06ba 0x3c1e8811510be 0x3c1ff81d70226) (w 0x124c089415982e6 0x454124885f026a 0x44c1c181588227 0x3c4aa800f0c0a)))) (q (q (q (w 0x44e2248a18801f 0x29b208ac95907fd 0x2384338413584c6 0x14ec29987ce82b3) (w 0x14cc29a87cc82e7 0x75e0948680836b 0x166a11fc1290d11 0x47c362424983aa)) (q (w 0x49c356428f8d4a 0xd564dd841c85db 0x37c00785a10e1d 0xe96007894486bb) (w 0xf821e6c00f10cd 0x8fc3d143f184da 0x1a9c0928682847f 0x163c0e4442f8bc6))) (q (q (w 0xd72249c00f02ce 0x75401842418482 0xc40ea84a086bb 0x14be29c84a1801e) (w 0x14ce4a4834b07c1 0x11c229ac8790f49 0xbf43cb45898332 0x14fc3bc458f8ed6)) (q (w 0x168629f879a8b2f 0x1e3a2d8c00f0fe1 0x1a822f1c00f132e 0xbb43d146058ede) (w 0x180630086c685db 0x13422f1c4590bc5 0xf8a32bc4b7013e 0xc2337c40b1516)))))))) (q (q (q (q (q (q (w 0xd5436343ed87da 0x48c3624355801e 0x1a060ea82548ce3 0x14cc1a5863907c5) (w 0x13240c7860c8d83 0x241c18484d30062 0x1db44e9885b0fea 0x1ea400787a311de)) (q (w 0x1b041ee888d076a 0x1f64350460d8a66 0x100432b849a8d87 0xacc42d84690612) (w 0x1fac176818f0d86 0x274c48383b5132e 0x3c4468031001e 0x1b04299860d07ba))) (q (q (w 0x195e45188128c1b 0x18343c787eb0bc5 0x1b041ee888d146e 0x1db22f1c533076a) (w 0x18e42f987a30c02 0x14cc00783b513a6 0xfac09186ce8c03 0x183600789970e26)) (q (w 0x178c49883b50c02 0x20044e385ba8c03 0x1e8406f823b0612 0x1ea436387a506aa) (w 0x19bc306800f1262 0x178c49883b50c02 0x15fa1aac5330c72 0x1e3c362879706ba)))) (q (q (q (w 0x14cc1da863906aa 0x1cca1aac00f0bc6 0x133405a81e712ea 0x1fd418484d30936) (w 0x1e8c3b683b510b6 0x1e821aec7a9001e 0x2a541ae88170a2a 0x178c49887a90f4a)) (q (w 0x3c299835507ba 0x1e141f5860486bb 0x1fac0078931132e 0xd762f183b506ba) (w 0x1e5c3f5845907d9 0xf741ae876b0f1e 0x14cc1da85e306aa 0xd2c1f14355801e))) (q (q (w 0x1e121aec35506e6 0x2a541ae437385fa 0xd561aa83750a66 0xd7629c853f0fa9) (w 0xdd60ef81e10ca9 0xba415982fd0f85 0x1eaa1f1c00f05d6 0x227c47843ed8a6a)) (q (w 0x59c39d449b8e96 0x18e429945358f76 0x1d5c3f5849a8a67 0xd542998855076a) (w 0x126e0f384d086ab 0x1e92299c7130ed9 0x16a22f1c6cf0246 0x3c1ac45a9801e))))) (q (q (q (q (w 0xff600783fc86b3 0xe821fcc00f07f1 0x3c1cf43a1801e 0xe76007839c873f) (w 0xfda1fdc00f07f5 0x3c1af43f7801e 0xd86007836086bf 0xe8a1adc00f06b5)) (q (w 0x3c17343a3801e 0xba600782e885cf 0xbaa172c00f05c9 0x3c4cb42eb801e) (w 0x181600788568c03 0x272a306c00f12e9 0x3c3fa466f801e 0x14c600785308d83))) (q (q (w 0x274a361c00f107d 0x3c40646c5801e 0x19ae007866a8dd3 0x2a02119c00f0465) (w 0x3c50746eb801e 0xc600780308e1f 0x162a389c00f1351 0x3c3fc458b801e)) (q (w 0x159600785648e3f 0x1072308c00f0c21 0x3c3ff441d801e 0x1dbe0078a588e4f) (w 0x15fa3c5c00f105d 0x3c500457f801e 0x16ee00785ba8f1b 0x160a3ecc00f10b1)))) (q (q (q (w 0x3c2f24583801e 0x18ce00786328bcb 0x224a219c00f0865 0x3c1e947db801e) (w 0xea600783a887a7 0xb822b3c00f0acd 0x3c2da42e1801e 0x99600782648b6b)) (q (w 0x157a315c00f0c55 0x3c33f455f801e 0xeb600783ac8cff 0x22da28ac00f0a29) (w 0x3c4ea47ed801e 0x1c0e00787028fe3 0x9aa318c00f0c61 0x3c45e426b801e))) (q (q (w 0x3e00785b68feb 0xd7a2dbc66906bd 0x1fe605d816710de 0xfea3ffc05b0209) (w 0x6ca400c2f70772 0x6dc4d7480d8922 0x8dc12a41b79286 0x6240c6855302a6)) (q (w 0x71c0e2816102ca 0x190a417c5b90b26 0x93445584b10306 0x2ac08281070102) (w 0x20f644e893d152a 0x204128820b1155 0x2ac082810700be 0x9441da8a5084a3)))))) (q (q (q (q (q (w 0x16c432c883d0fa6 0x72c12981d50f96 0x46c0328531105e 0x1d9c3d9808f01d2) (w 0x1d5439e85450e02 0x1b44094868d0e46 0x47409386b10246 0x1cc03785cc84a3)) (q (w 0x40608080888e03 0x1d9e1fb85b10bfd 0x12ac3f284350dcd 0x120423a85b30fa2) (w 0x2340e586670812 0x3f404446678eaa 0x199e1dd8666907b 0x3fc321820d0a4d))) (q (q (w 0x2340b5808903c2 0x20f406c86670fa6 0x79404646678202 0x95411a810d00be) (w 0x16e4080883d01b2 0x199c3e581d50a62 0x3b42e68799005a 0x944380811b01d6)) (q (w 0x4a434685450e46 0x49c35881230da2 0x34404441e5823a 0x94645d8a9481a3) (w 0x173402d80d30111 0x79406180c70e02 0x4a435886d10d1a 0x79608e81270246)))) (q (q (q (w 0xffa2e6c53d0ecd 0xe0c421466787ba 0x1d9e1c184f68e03 0x1022038c0710cd9) (w 0x1e9a336c5310b72 0x1b1241ec1e51082 0x235c3e5483f90e6 0x1e9c0e5872303aa)) (q (w 0x1ac4092868d03ca 0x10243aa4723907a 0x215e29c85b10b5e 0x47442b86670fa5) (w 0x47c36881e50f4e 0x796391883d0d62 0x1c8e02d80eb0209 0x8ca42bc2a9006d))) (q (q (w 0x14fc0074859831e 0xdec3e881e510bf 0x49c00748678696 0x219c3d385450696) (w 0x20f42a2800e90df 0x1e9c1a5886f0d62 0x16c4109400f90ce 0xdfc35881270427)) (q (w 0x1e9c2a2800f0fa2 0xd34293823510ce 0x1dc346400f8696 0x18c438f8777060e) (w 0xdfe2a081e505e6 0xd940bc806104dd 0x9ba030c451085a 0xa84177468d801e))))) (q (q (q (w 0xa844c446b18d1a 0xdfa346c68d0eef 0x1e9c4fe87cb0542 0x20c41d0437f92aa) (w 0x1b441de80df07f2 0x184321824d0eaa 0x25ac293848f08d6 0xdfc4a0826f069a)) (q (w 0x1f2c2a086b1055a 0x25543d381e513fa 0xe72030c68d0f32 0x16a21bfc5e70be6) (w 0xc4c1d146438626 0x20b44aa835c8d1b 0x1ac62a288f886bb 0x150e2a285430f49))) (q (q (w 0x1cca368c80d0d61 0x1e843d187a70b32 0x16662a2879f0ec2 0x1e6642a89491119) (w 0x1f42416c53f0ead 0x15143d048318a7e 0x219e2a287a2907b 0x295a22ac4551485)) (w 0x20644d784b108a6 0x203410586b090df 0x23fc368480d86ba 0x368c35d0a52)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600871),(6,98967590600851),(7,139104463003762),(12,10847144907794660253719),(16,8523413693231168536719),(17,8670987641972084301962),(20,127558852821160),(24,46),(36,1040455773166624902),(37,1121528813870399654),(38,7932757553115999174680),(40,139104932864160),(42,129758144512172),(48,76473745659174320600637554),(49,5903660744853049917576),(56,7637672708777528352904),(58,127007485730951),(63,1089992620221554834),(74,1753174),(75,1035951066040360999),(76,64640729236572871077548868048787881999),(78,1008926723457204320),(81,133605830647955),(92,136905372631216),(96,16980385949),(98,563016481592803360),(103,117657945956491),(104,48362678168397189192204428),(110,16175046832),(112,122407096840672632358789126),(114,163425615864559321056148537350),(119,1427404240209083502869363181041787187656671264),(120,8117553796212875042955),(128,66799055198962212339302536),(133,139102919409821),(135,11585118260682304167978),(136,139104932864033),(137,9187564043226314358990),(138,123709756604576),(154,32040297801453765893636102),(158,123709823328401),(159,80273610948643),(164,91819019944070),(165,94018043199622),(166,8966099522201434030248),(167,124804368777350),(168,16175169585),(169,14905419600110310195234),(170,95117554827398),(172,85772108693537),(174,194621209362531),(177,11585037196439035723823),(181,8892109854235006476430),(182,11275657350),(183,15436415143),(185,138554572284025),(187,6235751686022261489800),(189,127008761233542),(194,128103306305670),(202,136905372786914),(203,10994736881380184383498),(204,11544125578),(205,15704883371),(207,222108463186019),(209,123709823770825),(213,128452353101016640017219596),(215,9335169527061703123170),(216,129207784661199),(217,132506990387373),(218,136355549028477),(219,136905372786861),(222,1067448230181216398),(232,13577348635934796931113),(235,981863890114265121),(236,15089945614031377539106),(242,16241279009),(250,2312442300355490579888528234397714),(251,1139544312226742453),(252,12081062034),(253,16241819827),(260,139102986346675),(264,1540294300586926102),(265,8590426144),(276,12618090917005437362255),(280,307042983687456028022492430370),(281,576493191252230170),(287,1053965467771551777),(288,73446966471072129072193565),(292,34156139382759041467277326),(293,2515266397298923014271456770277404),(296,626464458933601380211784532108),(306,576493741612023834),(308,720662262109593742),(309,576527280341000224),(316,1139543211507310793),(319,12027736546106405347334),(320,15772278923),(326,120410952876179),(327,981870490875019297),(328,8929282597998270988423),(331,8486470663288824971407),(332,126458200121478),(341,118207634554904),(347,2515266406971510306941989988876316),(348,238047958712342),(349,12175256455500821782538),(350,129207784521866),(351,9335151511563211866289),(354,120410684850323),(365,307042076882487431396084695084),(368,255041945181199821217651351566),(369,132506654941360),(370,1504246261309063238),(371,1504246261309063182),(372,1504246261309030414),(373,1504245711217672206),(374,1053965468308422689),(378,16174973104),(380,13577366650333038239821),(383,1139545412074275037),(391,57491443542417847953778846112267059206),(394,1044962121573015718),(396,118211594223783),(397,9335137995815923351697),(398,11879637135),(399,53199119357155448965939336),(403,8966171583096624423118),(404,981868841540862042),(405,120960977641619),(410,8966135553199758000274),(413,114852565094406983399596124),(414,8486430074260350001227),(418,133055739748507),(420,986406529988247702),(424,1878064824006098994),(425,12322888959833724805134),(426,1094496220117393614),(428,188022327492678),(429,188022327492630),(430,2064513),(431,188022327394326),(432,1540278906820018198),(434,1121523315976560841),(441,8855121755855695503393),(442,1085466478122246202),(447,1544785255830536266),(452,133055538421906),(453,75264635291046463315312792),(460,9335137998565105172637),(462,1558296054712647754),(463,1558296054712647706),(464,1558296054712582170),(465,1558295504352788506),(466,8389091360),(467,1121530463808970936),(468,576487143736950822),(470,76171477310785264599171193),(481,1540294300586926150),(483,1135039612953878729),(485,14430044313),(486,68723436552224),(489,4722884455657577725994),(493,1049465171377447046),(497,827016490425324027076103684110),(499,316947410253454002461937500182),(500,12618009843415447429145),(501,62128917282895),(502,9298240005718076661856),(503,1089990971020664967),(504,1135030266232520905),(507,1585337444088905808),(508,1585337444088905760),(509,12987084341976316379168),(510,1585337444088807456),(514,487304290122605574901487157182466651111458),(515,194621209395299),(516,175930249535536),(518,15705358563),(519,16242229475),(520,16242262243),(526,12765561280206010277917),(530,109411956121223638827786285),(535,123155504037921),(537,563012079788089376),(541,116009685147786),(545,13282160193960348811304),(546,9003105606939157643476),(547,109411771653779054783848495),(550,132506654679185),(554,136905372410025),(555,1085494518957547689),(556,981868288160776225),(557,86322065752118),(562,626470506293146374778228695243),(566,9298240006262598221958),(574,11142189231282564972561),(575,9187527986388124172342),(576,2039961),(577,517282369375258677201055587897399556145186),(578,277331515939561726010775109666),(579,1914089222441812010),(580,13429788193594314162220),(582,7748434220419281494070),(585,4722830383870988599310),(589,133605831098419),(592,70377133711419),(593,14161445043),(601,1085497268139040913),(603,133605831098514),(604,114852675792881974466011165),(607,13651113095330339184727),(609,1396179110363324454),(611,136905372827849),(615,136905574211810),(618,37783396502000237560561704),(624,13724918087124272185396),(625,13724936101522781667380),(626,1139544311153205436),(632,14315123789751940145186),(635,123709890822301),(636,124806650757288),(637,108202661326189092844003375),(638,136905372278929),(644,1441222253462593568),(648,1094495670428213395),(650,70376865276007),(654,139104933011682),(661,1139544860908814445),(663,8389533755),(664,3539072),(665,1008919576698273825),(666,1080990361922691111),(673,16107962497),(675,14351864145614343323654),(676,14905419600110645796898),(677,14499438098204019736582),(678,85771571437601),(679,14315123789751604543522),(680,10884029392041627942946),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,3449143),(685,98967590600758),(686,3547451),(687,62126433886240),(688,3186959),(690,170431214968882),(691,4722830383871055749134),(692,1044962122311016615),(693,3186971),(694,108202698242195238399959087),(698,14499591230488700059682),(699,14647165183078376472610),(700,14794739135668052885538),(701,16309305557),(702,3187043),(703,436899745349632029),(704,13577312604388260962351),(705,563012083009732650),(707,133606435250389),(708,1062978718233100426),(709,827016490278240978391219650574),(710,986406526230118547),(711,8855419053355559501905),(712,13577380161132188991535),(713,3547439),(714,14315123807345938333762),(715,136353267327054),(716,4908922549543589150780417171218479),(717,32644945066125572801159182),(718,123159664664662),(719,3547447),(720,136354072633434),(721,3416379),(722,120410415939723),(723,13577312604388730871887),(724,576511335945879578),(725,206716776947813),(726,80273610948709),(728,3383424),(730,4722803382066446860314),(731,235851083202582),(732,3547457),(733,576493741612089370),(734,19109680895795185690677187267669344262),(735,14647165200672710262850),(736,139104396075209),(737,3318099),(738,14942313105852063088706),(739,15052993570294320398402),(740,1035908187906162790),(742,66526963794000),(744,3187019),(745,12212194965348715659298),(746,76472675437228434505547921),(747,3023183),(748,3481935),(749,3514703),(750,3187027),(751,120960977182803),(752,1080944184179867760),(753,1080987066341130273),(754,4722848401019082522671),(756,1950088878576943126),(758,120960977551507),(760,3357699279667662995482),(761,3416411),(762,7342524800849396482188),(763,3514715),(764,226507985649696),(765,15503843463),(766,5756041752418271895585),(768,70375254491168),(769,4722911475606074474534),(770,8389599347),(771,1116972981198831736),(772,2535548817784198423396314847182882),(774,70372435574806),(775,3449191),(776,68723436568618),(777,94902890714777104454901799),(778,55617266144289887205113992),(779,128646484713515),(781,76472675473257231524511897),(782,2973999),(784,3481963),(785,9335174031210683146397),(789,66528037167136),(790,1053922586415644778),(792,576522881220599840),(793,563012083009585200),(794,68725987041312),(795,126458200187082),(796,139103322218711),(797,11142315338119445266446),(798,3416435),(799,3449203),(800,129207314849999),(801,4722884447410435317786),(805,13892722759),(807,8929215044004330766538),(808,113809588076679),(809,1044962120431968425),(810,98967590600762),(811,15237497052474294886447),(813,921139219441970303187357958226),(814,644076875631173686),(815,767614104159968363109610283046),(816,1053967121267179658),(817,15089999657227509891106),(818,73450730012249808406995078),(819,139103321718941),(820,3514711),(821,3473536),(822,70377133269040),(823,576508584750628889),(824,981870487184031777),(826,15680817959912600256582),(827,118211392708743),(830,8634062630277010899082),(831,4722884429816101527578),(832,1441222257086529583),(838,12765664862997775466522),(843,684627416971264024),(856,1008905284121591937),(860,1441222253462421533),(861,1139531116342476954),(864,8590925940),(865,3440768),(866,3408000),(872,8892393616200130953345),(875,132506252083360),(876,9335147007963584798933),(878,80273610948662),(880,80273610948666),(882,927821796849270862),(883,206716307046497),(884,3506304),(885,103375628089504463476916294),(886,981864992377716826),(888,1008886590141939808),(889,1139547611231781052),(891,139104933028040),(893,1139540462795194525),(895,1035891143395270710),(896,139103322218649),(897,70371898556433),(899,2028466291749516073564784185065478),(901,1134987379708313724),(903,1504253408134668358),(905,103375185313601849316196424),(906,111829881506892948957519927),(907,118211728785558),(908,9335151511563211866284),(909,8265109701964690702432),(910,175929444130848),(911,70375254392864),(912,13577348635934797389872),(913,8117288054694178070667),(914,8486470663288824971398),(915,4722884455657577693222),(919,9298212975316300472413),(931,623988277693590458920372224148),(941,13577348635934797389871),(942,16617317566374386972368890591663177734),(943,1896078671618916402),(947,123709890470041),(948,5608490317826732245016),(951,576524531696156754),(955,129207314800841),(958,108203104088588605979025455),(959,1117021358501781547),(961,1080992560945946667),(962,1080947480969617441),(964,8855473044873370263623),(965,6509953049),(966,576514084792041504),(972,1761409),(1003,1094498968963571890),(1004,8120565792),(1005,70372771102752),(1006,2029358046731238031374),(1007,9150621011627119288416),(1008,101716705247376),(1009,1441218404366417937),(1010,3449209),(1011,1135035757279698987),(1012,1094498968963571858),(1013,1761433),(1014,8590925928),(1015,73148646153823890047664334),(1016,576529478289981469),(1017,1139544860908757149),(1018,576514084724539421),(1019,3367548648892260790728930442054176270729756678),(1020,255041944812156849504045441038),(1021,136903829119122),(1022,3481959),(1023,66496823744058005491163275),(1024,106390194929469433955590176),(1025,1058466873409683663),(1026,74961665925842512922214550),(1027,11142297321521979711530),(1028,7600743167640612773912),(1029,8855419025868775497821),(1030,8892339553760800211073),(1031,1080949679992578107),(1032,981902926401323098),(1033,13355929156955920621615),(1034,11142315338119512449038),(1035,133606435250377),(1036,139104396075184),(1037,9150512881256066572303),(1038,12416606354),(1039,139104596893867),(1040,15053101674829869383732),(1041,139104396075240),(1042,1139547611231568050),(1043,129207314800782),(1044,3514721),(1045,2892097),(1046,16644055098),(1047,589390329183402363656569190938310137233422),(1048,136355683246194),(1049,15033442362),(1050,1053962173464821898),(1051,123159933100122),(1052,86322065752122),(1053,123709890978007),(1054,126458870636646),(1055,3121280),(1056,1843353),(1057,139103322218696),(1058,84122774093878),(1059,15101296785),(1060,3481903),(1061,2028404386284037923462673126735878),(1062,1441220604195110944),(1063,13577366650333239574576),(1064,14020088508102268911676),(1065,4125806661722910743014263376384913609589063714),(1066,2040023),(1067,92369178402950),(1068,4722848400468722704410),(1069,4722848418613416312911),(1070,2629943),(1071,139102985855008),(1072,1693529397925978144),(1073,139103322202272),(1074,3449175),(1075,128657893892202),(1076,34760602292582301121044559),(1077,1121528812594897041),(1078,810742502202212376),(1079,76473745654661373983580336),(1080,9335174029561348972744),(1081,3416445),(1082,911198831170329092483483123760),(1083,1139547611231699122),(1085,129758144315435),(1086,616566985867709923647262515232),(1087,38689205256349839109177376),(1088,118211594018951),(1089,13208386729564038815782),(1090,136353804197974),(1091,139103322046624),(1092,9150598488137263218840),(1093,136355549806721),(1094,16644833409),(1095,1094495670428688586),(1096,138548934582331),(1098,126454307012669),(1100,8486484144393913065499),(1101,16174620839),(1102,16174882992),(1103,83569393745953),(1104,129206173802669),(1106,129206508986507),(1107,1441222252657115153),(1109,55616380669045303061651592),(1110,132506721845357),(1111,118211392684167),(1112,56825306493165181198278796),(1113,1139531116342124698),(1116,777500098112323837167787278395),(1117,7416311777693990502540),(1119,203417369329699),(1120,9150639029324163661929),(1121,2170465435547780508135207559380998),(1122,1693485962854662265),(1123,1693423836756598869),(1124,78620316352528),(1125,1116991675178483832),(1126,13355924648408021327914),(1127,11438062316061844717615),(1128,138542559215645),(1130,1396179110363324438),(1131,132506252083345),(1133,14020592919508079575100),(1134,13208332681418425950255),(1135,1035941169227751463),(1137,1080947483117223969),(1138,267427390867144407925154725926),(1139,1139547611231748280),(1140,1139543212648317098),(1141,121510733349021),(1142,32644945066126123295170586),(1143,8265123242997524987979),(1145,13651108582383788974135),(1146,139103053766856),(1147,1139531116342493384),(1149,1139547611231649980),(1150,1117019159478525991),(1151,139104060407989),(1152,11585073225236054728730),(1153,128657491845255),(1154,1441222257891827744),(1155,3416427),(1156,1094495120403939478),(1157,9335137998015349260457),(1159,1042418960044743255793500348454),(1161,139102985756733),(1162,11437247068317056942099),(1163,132506990731465),(1164,1630433364417462346),(1166,9335174029561348980936),(1167,134705208270977),(1168,5111721883152100232447106416328852),(1170,91282533492991351870316558),(1171,11807051242930184871984),(1173,16107307057),(1174,131951059410991),(1176,16644964481),(1177,127007486189710),(1178,127007821783182),(1179,1035945575932575944),(1181,123315045737123898500644930),(1182,139104395591853),(1183,13356465085861937504303),(1184,1810632),(1185,136905372827879),(1187,15101296795),(1188,1843415),(1189,968389382498336903),(1190,15101296797),(1192,1441220607819079727),(1194,2040033),(1195,1736903),(1196,123709890977992),(1197,13893189793),(1198,123709823770826),(1200,1914089222441615402),(1205,16980476117),(1217,117661570228358),(1220,129207314800838),(1222,118211594494102),(1228,15101239456),(1230,563003285842837578),(1231,2028466290842674116885172300431366),(1232,1053963273782313166),(1233,175930249314333),(1234,986399382491603098),(1239,136905372786864),(1241,2028466291749516060052333485178886),(1242,16174678121),(1244,138554640253160),(1247,1040449725517127830),(1248,9335169526511544565974),(1250,13893157009),(1255,127007486197961),(1256,9335174031210750632136),(1259,238047958810646),(1265,1139544312227045589),(1266,133605361344712),(1267,119861130453138),(1269,8560329705974331457736),(1272,1139547611231781084),(1277,9298276039463033012434),(1278,1139547611097555175),(1281,16175169641),(1283,100949475365906288218857546),(1285,1855553423609913376),(1291,128657491878086),(1292,1044962122311319758),(1294,12685041810),(1295,990912328638898323),(1296,1139544862251368668),(1297,16617114724944771795730637837180223498),(1298,1135044011470176468),(1299,16980476104),(1303,123616539322239865447612450),(1307,16980517099),(1308,127000640020519),(1310,15101296793),(1311,1135044011470176487),(1312,12175256455500821782571),(1322,70730646931632093518192840),(1325,1612416766616059942),(1327,1139540462862180509),(1328,1053969321029198031),(1330,2028466291749552967052931537059858),(1331,1139539913106366621),(1332,139104396075113),(1333,2271889873848535090615370251567138),(1337,113813011087375),(1345,1139547061408858332),(1350,1085494518957662409),(1354,139103053611165),(1356,1666456664415027250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398164 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a3d3c5450f4d 0x68a43cc9310702 0x1f1a0d1c35d079e 0x166c01848938a7e) (w 0x11d444e81cb1066 0x166e2cd8832912f 0x19415388970955 0x219c156887905e6)) (q (w 0x68e0d182a11312 0x115644684551019 0x21e417781a304f1 0xc20d1c35d0542) (w 0x228e419889791da 0x219a454c9471119 0x36c454837b1146 0x149c23a86bb046a))) (q (q (w 0x9bc1a6896b0686 0xab41ae81a311ea 0xdec13748a38582 0xcda454c9310a86) (w 0x23dc2f6834313ca 0xd740d1879911ea 0x210c4ae45ed9146 0x228e44681a306ba)) (q (w 0x9bc1a687e1074d 0x17b449b886f036e 0xd743cc81a31146 0xd744ad80508fc3) (w 0x1f863f085431262 0x68c1ae8a371151 0x68c3cc8a5510df 0x149a451c7e10bda)))) (q (q (q (w 0x9bc1a683a708aa 0xd7444685431282 0x1b4a451c8a30346 0x4c606f81310a7e) (w 0x25441683130be2 0x133410481f88be3 0x9c42f888310686 0x244cc804f05e6)) (q (w 0x21bc2f685a1059e 0xdec3cc87e1055a 0xd341a5835d1146 0x1e64420838c8bdb) (w 0x25542f688a30346 0x245c51341a39146 0xeac15688968bdb 0x211c0d145f188ea))) (q (q (w 0xebc06d85f08f33 0xc2432583588be3 0x1f842f884648fc3 0xab4231861f10ca) (w 0x11d442a859d0c6e 0x1e9c20182351066 0x219c104840d10ee 0x11541d3883d0916)) (q (w 0x1244358891f0a4e 0x150c27e835d0da2 0x68e3cc888d0346 0xbcc15680650b35) (w 0x9bc43382a105de 0x72c1ae84750916 0x68c06e80310696 0x131c4a042ef8a86))))) (q (q (q (q (w 0x68c446854305de 0xe9e13c884285df 0xd740d182ef079e 0x119643c826e88ab) (w 0x68c17783d908aa 0x240c31b41a386ba 0xa6650b88550532 0xbbe0d185450ed9)) (q (w 0x8a423a86750bd5 0xf66201827710d2 0x150c1ec88550b39 0x1112177c2ef111a) (w 0x1e9c273857b10aa 0x22341ae883705de 0x2074153850c85df 0x21dc26489e5014e))) (q (q (w 0x166401840a789ce 0xbbc053849909fe 0x150c206883d10ce 0xd7451b835d111a) (w 0x2392053c8330a86 0x57c0188833031e 0xd2c13782a10862 0x239c0be880d0a4e)) (q (w 0x2864200841109ce 0x72c23a886710aa 0x11244d789431046 0x22340d1835d014e) (w 0x255444940a78a86 0x25542cb42ef814e 0x20c21ecc0a70346 0x25543df445592aa)))) (q (q (q (w 0x8ba2a1c0a70a7e 0x18942ae882d0262 0x26642bd840108c6 0x68c4d085a10566) (w 0x278c23a82ef07b2 0x79c1a58527046a 0xd7451b834d099a 0x16661a180a706f6)) (q (w 0x14fc35980bb0e7d 0xe8c098882c8b37 0xacc4cc85e70be6 0x115418982ef07b2) (w 0x16841b588850b32 0xd2c1a18a371342 0x29c1bd835d0346 0x4c42cd82108263))) (q (q (w 0x26842d0859908aa 0xdec1be8a37110a 0xd741b5834b0686 0x2862098c0a70346) (w 0xdae1378949054e 0xe721bec3cf0fdd 0x11d42f98a83076a 0x8a443483130bce)) (q (w 0x22141be85a10566 0x29c1ae89490a86 0xdf644981a30b2e 0xdaa1ecc53f0e7d) (w 0xd7451b837d0822 0x29c22a81310346 0x1fe21bec0a712aa 0x57c3ee445584ee)))))) (q (q (q (q (q (w 0x165c22a85430862 0x9bc15082a70346 0x22142cd83d90262 0x29c4aa88411292) (w 0x68c423881a87b3 0x74c423868e88ab 0x115442086b307b2 0x14fc01880a712aa)) (q (w 0x70c0c7882c87b3 0x118c01886250b26 0x11d420081cb02be 0x17b41b5889d0862) (w 0xacc15082a70262 0x170417783cf0b42 0x165c1ae83d91086 0x68e0d180a712aa))) (q (q (w 0x68c20682ff0889 0xf3c31c85c1054e 0x4c41be83d91086 0x1192098c0a706ba) (w 0x4c4053893106f6 0x4c605d873a814f 0x9ba0d1c49114bd 0x16c42fc42ef86ca)) (q (w 0x1d3c2b3872885ff 0x23d4293435d924a 0xdee189836086d7 0x10821bec1250e05) (w 0x774253427584ea 0x9061df824083bb 0x1b121dfc66906c1 0x2584335435186a2)))) (q (q (q (w 0x10861dd83f887b3 0x836285820d0445 0x19aa222c0ab0209 0x1dc41344558c42) (w 0x142e380813c88cb 0xff22a1c09303e9 0x13d438c459785fa 0x5d453544f582b6)) (q (w 0xf6615983d88b33 0x21822cdc83f0a35 0x1f6a2cec5af0c9a 0xab443d45a1814e) (w 0x9dc2db86e88bcf 0x166e11e859a8b6f 0x109a2f5c9b306b1 0xdfa2f6c40702d2))) (q (q (w 0x11a21bfc3c30626 0x148424a445588aa 0x7c411944958376 0x70e0ea81c28a43) (w 0x17c646a885d1209 0x1f2a2fcc0a70751 0x187e01881e50c56 0x1b0c0e587e51189)) (q (w 0x187c05381e50fb2 0x145c1a084e08c3f 0x16c432c823d0b36 0x7942d88a0a89c3) (w 0x18963e980a70eaa 0x186030841105dd 0x112420888551431 0x1f44312800f00c2))))) (q (q (q (q (w 0x189422488230c3e 0xbd2030c61f0fa2 0x1f140c783a90396 0x1843de8167146e) (w 0x29c3aa873d001e 0xbfa007c0310c4a 0x1f2c0ea80a703ca 0xbfa007c031001e)) (q (w 0xbbe0ea8061814e 0x250230fc1d50951 0x242a312c0d90552 0x3ec08046758396) (w 0x1434279895681f7 0x143617e86328203 0xdea358c1d5109d 0x29c374437b84ee))) (q (q (w 0x1e941f685908da3 0x49c40443ed814e 0x1c060ea87ce8b23 0xd7a02ec05d0115) (w 0xe9c1ff473d8176 0x13cc1b543a790c6 0xc8435d436b84da 0x139c26444f384da)) (q (w 0x1d5629c89048d77 0x1082391c12f0e45 0x15042cb44218a6e 0x166620a85988b2f) (w 0x1fc22f8c5390be1 0x9842de45378a6e 0x9ae2a2826a8b7b 0xeb2128c13904a1)))) (q (q (q (w 0x14fc487417382e6 0x14fe09187f4875b 0x145212cc0a704b1 0x14e42cd45158a76) (w 0x14ee2a086308a73 0x14fa0b9c4ff02e5 0x7342cc453f8a8a 0x9fe20f827e8a83)) (q (w 0x1d222cdc0df0d8d 0x227c3a546318566 0x1d1e3a381068f33 0x1e943d487df0a05) (w 0xeec3bd45039116 0x224446886be8f4f 0x1f1627787f28f7b 0xd623b5c7a70ed5))) (q (q (w 0x1fc1d947a784ee 0x9c41bf407f8762 0xdfe17882f3055a 0xfda1d8c7890ee9) (w 0x1aaa1b9c3f906e6 0x1e9c1ad87370176 0x1b1c09086828f13 0xbf43a9454d8a9a)) (q (w 0x15fe0e5857e8d07 0x1f6a275c4eb099d 0xbec49d47cb9256 0x12a23e8c3f907fa) (w 0xd4e21b83530bae 0x190a254c0a70d89 0xacc17345d7814e 0x1f4e24889168c87))))))) (q (q (q (q (q (q (w 0x7723edc18f04c9 0x75425341dd8602 0xc2424d85ba894f 0x17dc06f841d0476) (w 0x142c3d440df8dd2 0x48409186b30d1e 0x4a4347441d823e 0x14332449b8f52)) (q (w 0x1b4c097868e8ccb 0x63403484928fbb 0x1fc605e89148fc3 0xb4616882d908c5) (w 0x16ba16cc3df09c9 0x29841aa44e58cae 0x195c19683188caf 0x226c27c84ef0a4e))) (q (q (w 0x112c54687d30862 0xa261378a370512 0x29c12d84090f31 0x1a4c09186a68633) (w 0x195e08f86c689df 0x1a4e3a884030e9d 0x201a37fc6ff0e71 0x1ddc13747d3831e)) (q (w 0x13dc4a646418c82 0x1fce2ed82ea8eef 0x25623fac32d1101 0x25541c543838706) (w 0x9ba1c5c4e70902 0x17322c3c587102e 0x31c08d47f98776 0x83c084480980e6)))) (q (q (q (w 0x83e004805b0166 0xb540d485d30575 0x12fc3c045d3882e 0x106420987910f66) (w 0x1e9421987aa897f 0x19a41ad47818e96 0x7e00f86508f23 0x198c2e384dd0d81)) (q (w 0x10fc2d885af04aa 0x19462d8862f094a 0x1ece38e882b0b2d 0x2036075806f0235) (w 0x12a40bc82b0ea9 0x2032005c00b09f2 0x27c1b4404b825e 0x132626484cd0852))) (q (q (w 0x13860ec864909c1 0x1d5c24c81b50941 0xedc17d85c6836b 0x20a440086010e3e) (w 0x73c17f44a18dd2 0x13e61c982e485ff 0x84a400c3b510bd 0xa7c2cc481b8cc6)) (q (w 0x6060c08652905b 0x1312109c0a70425 0x151c2df81ed0622 0x122411886270c52) (w 0x5c0d38175093a 0x7241d4829d007e 0x1ff429885931106 0xb54362863d0cd6))))) (q (q (q (q (w 0x22e200bc40308aa 0x18140f284d3065a 0x15742dc87550d82 0x1aba0f2c23d0a62) (w 0x191c32d41ed8a2a 0xd1e1a38a208623 0x187a244c475127d 0x1acc22486af0b22)) (q (w 0x164621884350dce 0x16dc317864d0d56 0x15142c845bf8b62 0x99412983a88b23) (w 0xedc1dc85948753 0x13e627c83f6876f 0xbac15985ed0e0d 0xfd42ca857d0132))) (q (q (w 0x1ff427c82fb05ee 0x1b4433585f71052 0x176c13b830b0626 0x1a7c34a86990da2) (w 0x26635385450d52 0xfd425b830f001d 0x109c27c840105f6 0x36c1b4816704e2)) (q (w 0x334039811b0d36 0x4743548695000a 0x59c10d430f8612 0xc24392869b016a) (w 0x14c42cf841b05ba 0x1a8c18786a70a8a 0x20a42fb85db0132 0x10bc33587fd0da2)))) (q (q (q (w 0x1ad204cc6a70a8a 0xdcc40c847111b6 0x72c12981870d5a 0x72415682b30726) (w 0x5a413d82eb038e 0x164c32c809900d6 0x14c42d885db1052 0x1a6435385450da2)) (q (w 0x5a610787228133 0x16c037811d0be9 0x83a13dc4ef085e 0x83e0758723069e) (w 0x224045818110ad 0xc037805b04f6 0x10bc27780990d56 0xe6c2dd4181823a))) (q (q (w 0x176c41782eb04a6 0x9ee0f886d10a62 0xacc356840b0579 0x1b442ed82eb055a) (w 0x19413d800f061f 0x1a5c04780e90236 0xaac1b482710526 0x1e6434c869b0302)) (q (w 0x1514354869f0d2a 0xc2408e86a709de 0x12a0c0c0990d56 0x1d7427c427b819e) (w 0x1a54187806b00d2 0x17fc189800f0d52 0x151437485db0b62 0x57c10d430f8d32)))))) (q (q (q (q (q (w 0xc3c13883570b22 0x26435582dd0d32 0x193431785310b3e 0x1514351869b0b62) (w 0x1a9c277818104f6 0x94c1324099885e 0x1a40c680e3105e 0xee417b83f68303)) (q (w 0xe7416f83f6861f 0x6c1398547076e 0x19a42fb835b06b2 0x16c437481810bfe) (w 0x190a00dc5450a62 0x2064356885b07ea 0x20bc0e581d50d5e 0x1aa434f86950a62))) (q (q (w 0x19437485db0a8a 0x23c00d87690236 0x1aa434f86950d2e 0x1a8a0c0c545023a) (w 0xaac01380250b7e 0x604039811b016a 0x1a6416e869b0a8a 0x7c43064025823a)) (q (w 0x2d40848355001e 0x94025805b04f6 0xe4408e869b0a8a 0x1604357402585ba) (w 0x14a434c84750916 0xed41d182b30d5a 0x1ba42d4862f0bee 0x9406d85450b62)))) (q (q (q (w 0x14c42dc8680804b 0x111c35640278a8a 0x78425784750916 0x19ac31080270d5e) (w 0x93443682350a8a 0x1e640128699049e 0x10bc35384ef0132 0x7340e78484804b)) (q (w 0x61c336810f03aa 0xabc356847508e2 0x216c29c855d055a 0x151434a8531133a) (w 0x1ad43cc86990776 0x1a9c34d8099004a 0x9bc14189c4804b 0xaac1348696804f))) (q (q (w 0x271433b85f500b6 0x102c41a409980ee 0x59c32584268213 0x1c5400781090d56) (w 0x1a8403b83910802 0x1b0c31f866b0ffa 0x147400741098d32 0x6f41bf84970303)) (q (w 0x129c39083f50d66 0x61c356846f08ea 0x12640ea81c30fa6 0x59c03b8545023a) (w 0xeec29c41bd8d36 0x23a423786b508ea 0x5ac1788199059e 0x2d41af41998722))))) (q (q (q (q (w 0x9c434b80e90236 0x47403b89c500ea 0x66435781bd0d56 0x264351827b0212) (w 0x1dc34d87990d32 0x16c431785310b26 0x9435086e90cd2 0x151408e842f09de)) (q (w 0xd1c49a40258d4e 0x1ad435583d71166 0x12640ea84770fa6 0xcaa04cc8270d5a) (w 0xa8c34b826f11d6 0x1abc25589c5003e 0x188423384750132 0xab4298866b0b26))) (q (q (w 0x1ab41788799031e 0x151403b88270236 0x9435280ed0d32 0x1a9c277869b04f6) (w 0x1aaa00fc11d085e 0xd8413882770b22 0x2d435083090876 0x12bc0e584088133)) (q (w 0x1ad41da853908ea 0x19a404c88b3075e 0x1ba42dc862f0c9a 0x1a642a285310b62) (w 0x184c261409981da 0x11d429c410983e2 0xed41eb84af0d6a 0x94c084800f0a22)))) (q (q (q (w 0x1a5c047882f0396 0x157408d806500e6 0x1a5429880990b3e 0x1a642a286a90d3e) (w 0x26608e869b01da 0xc6411a86fb0d69 0x11d4353854504aa 0x16c42dc862f0b02)) (q (w 0x75435385450a62 0x1a643cc80990d5e 0x1a8c13d80250d4a 0x1a8421786a709de) (w 0x1cc34b401f803e 0xaac1a4811b065e 0x1abc0c284b08133 0x19b40e581d5010e))) (q (q (w 0x5a2043c0030d6a 0x16c04383d709e6 0x7c3cc809900de 0x9435280ed0d32) (w 0x474217854509de 0x1f5c007401f8d4e 0x26609886ae810f 0xffa098c53d07f9)) (q (w 0x134400741858c72 0x6f6189839c8333 0x66213dc84b0459 0xa0e1848401097a) (w 0x10c2151c5690859 0x209400742a18542 0xa8622782a0855f 0x1fb2167c665001d)))))))) (q (q (q (q (q (q (q (w 0x95218cc0a7087e 0x171c0ec8255814e 0xcae05d801e83b3 0x38e17d80e31365) (w 0x1d443a2850d0ea5 0x29c340432f8eb2 0xd8646087c2868f 0x3c21b9ca6505cd)) (q (w 0x3a078c2c311d6 0x132c00742c3865a 0xdfe266800e865b 0x10421c9c40b001d) (w 0x29c12d439b896a 0xce625a833884b7 0xfe21dbc0a707f9 0x139c00743f9814e))) (q (q (w 0x102e276800e87fb 0x141a208c0a70a09 0x29c280443b814e 0xc8e191800e88e3) (w 0x3a19bc4b5066d 0xcc400743338666 0x1216053851a8663 0x145a252c0a70949)) (q (w 0x29c1fd44bd814e 0xfde05383f687f7 0x7ea265c0a70a31 0x13a400741fb896a) (w 0x95e0538256899b 0x231a207c4b5081d 0x29c30044d1814e 0x13a64fd800e89cf)))) (q (q (q (w 0x1832276c0a710fd 0x27c400744ef814e 0x1406053866e89e7 0x16c2282c6d9001d) (w 0x29c3604507814e 0x145e05385308a23 0x19aa28cc0a70d85 0x29c119451b814e)) (q (w 0x147625a87ee8467 0x1422298c4b50c9d 0x29c0774509814e 0x14f63f4800e81df) (w 0x1c7a267c4cf001d 0x12d41a24545814e 0x15a60538726868b 0x3a2c8c0a70edd))) (q (q (w 0x21dc007457b8af6 0x16fe053878c8b63 0x3a2f6c6f3001d 0x274400744b7896e) (w 0x16ee05385ba8beb 0x1792300c909001d 0x23ec00745e5814e 0xcd619a800e8c1b)) (q (w 0x16aa1e9c0a707a5 0x29c45345ab814e 0x159e05385668c27 0x9922dac0a70b69) (w 0x29c1f34265814e 0x180e053860287cf 0x5ca30fc0a70cfd 0x29c3f64173896a))))) (q (q (q (q (w 0x12e605384b88c4f 0x6ba314c0a70e05 0x12d41f741af896a 0xa4625a829087df) (w 0x3a051c0a3001d 0x29c249435586aa 0xc9e193800e8927 0x3a31cc88f001d)) (q (w 0xeb400746238c46 0x16a605385a8875b 0x90600780a70481 0x20ba0a6c14d001d) (w 0x29c1ae4643814e 0x193e35d800e86bb 0x14821bec0a706f9 0x29c35c4521814e))) (q (q (w 0x16de05385b68ca7 0xf6222ac0a708a9 0x12d41c443d9814e 0xd4605383508713) (w 0x3a03fc4b500fd 0x13ac007465b8f8a 0x199605387ca89d7 0x7721a9c0a706a5)) (q (w 0x29c42c41dd814e 0x19be05387d08cd7 0x37e05380df001d 0x3a33bc0a70fc1) (w 0xb6400742898512 0xbfe05382fe85b3 0x1f6a1c5c38b001d 0x1324007467f814e)))) (q (q (q (w 0x161e2c3800e8993 0x128225ac4b5097d 0x29c25344a1814e 0x12fe0538650894f) (w 0x1382328c0a70cd9 0x1fd400744e1814e 0x1a06053881a8cdb 0x79200bc0a7002d)) (q (w 0x29c1d441e5814e 0x13e605384f88753 0x3a053c0a7061d 0xe0c09e400f83ee) (w 0x7de4078752827b 0xe3c1b182a90055 0x100c243402b900a 0xf64396430f8a36))) (q (q (w 0x15a43a743638e72 0x1df439443838ea2 0x921c7c7510e9e 0x14ec3a24025824e) (w 0x13ba201c7530e96 0x15a639d848783e2 0x1442335c1f10cd5 0x1a661bf869789a6)) (q (w 0x84a34fc6050e7d 0x1aa639486a38476 0x84a359c3b509cd 0x8ec4a487330246) (w 0x14da35cc7290d7a 0xd0c28e46bb8246 0x200439f451d9342 0x131c37f89188d83)))))) (q (q (q (q (q (w 0x14c413782ad06ca 0x1bfa263c39b0e72 0xab423181cb135e 0x8d447b847504b2) (w 0x9b41b5834312d6 0x146c2d78621098e 0x1ae432087390a0e 0x131c35c851c898f)) (q (w 0x1cc439d86c1146e 0x131e1da86bd077a 0x127c29482350b41 0x1bfc156846308ea) (w 0x247413683650a62 0x18841cd87390932 0x9ac39f449f8a36 0x165c3968641093e))) (q (q (w 0xed435c83b7098e 0xede35e83bd0e62 0xedc1dec5070bfd 0x139a1dbc6bd0246) (w 0xede1db86bd0246 0x1a6c24fc50b0cf1 0x1ccc354811f0242 0x14c21dbc6bd076e)) (q (w 0x1cca1d5c3ab0686 0x131e3a086bd0d76 0x16bc35e811f1345 0x131c1c2869b0a0e) (w 0x1d0434f83b70e82 0x219428c4385876e 0x25341c242118422 0x255434f8740876f)))) (q (q (q (w 0xede1c283b707ba 0x171c11c8a2f00c1 0x131e26b84d90426 0x1ccc1ee811f0d79) (w 0x1cca28ec69b024e 0x127e0918121093e 0x4a439945318a3a 0x171e29886bd07ba)) (q (w 0x1ae6404807301f5 0x46c044805b1089 0x22740e588148d77 0x197439d8a370e72) (w 0x116c38686bb00ca 0x173428b85930d72 0xed439483870e7e 0x2a5401a83dd0e66))) (q (q (w 0x14c435e85c70cf2 0x8321c3c11d0a3a 0x211406c852702fa 0x1aec02d80fd01fe) (w 0xd4a07fc08d0112 0x1cec39b82fd03aa 0x12c439f80950862 0x5e40c187eb1306)) (q (w 0x22ac2ad817d0442 0x116c36e85d50c36 0x1cc386872d108a 0x3fc032807700de) (w 0x156a07fc50b0e66 0xcc22d85d50c36 0xe1c08e80ff005a 0x3fc24f86bc81ff))))) (q (q (q (q (w 0x49c423873281ff 0x3fe07f869b070e 0x47409483ff0e65 0x3fc33c838702fb) (w 0x83628385ae81ff 0xedc120422184aa 0x4f439887410e52 0x19e407f811f0d36)) (q (w 0x1af409187330242 0x47442280d88483 0x36407e86ba81b3 0x90408e808900b6) (w 0x1bc03986dc81fb 0x3621c3c0ab06a7 0x3f41c380fd00de 0x207424640d98482))) (q (q (w 0x41c10280a881fb 0xd0c07e80e90e8e 0x35c07f87410696 0xbd412080d5023a) (w 0x9541a381cb0e76 0x8f428385110b5e 0x120439f870d0e52 0x35606c80ff0e82)) (q (w 0x30c05586250209 0x4740ad822306a6 0x30c31240d78482 0x22c4082820b06a6) (w 0x47406b855b0162 0xb4120845b0482 0x2c606a80810066 0x1cec23b82b30491)))) (q (q (q (w 0x6ec45084af0e72 0x156c10f862481af 0x23ac165873101ae 0x1ca439688b1020a) (w 0x116c06180ab0e1a 0x2c41a9806f00ee 0x90407f8741023a 0x194019802d006a)) (q (w 0xce06a8081010a 0x47422d80d30235 0xcc06a802d0482 0xcc0be86788067) (w 0x2c62048728810b 0x90409487670e65 0xce04280330cf2 0x902042c1e706fd))) (q (q (w 0x2c43a040d3929a 0x22b439d40b181fe 0x72c1298483090a 0x1cac36d87350162) (w 0x196439f80ff0e82 0xa9c1c085070b5e 0x34c1da84f70536 0x49c39940b18482)) (q (w 0xce019869b0162 0x11c2058c41d0da5 0x134c28c87e51406 0x34e24d84910a4a) (w 0x34c06ac1df1279 0xf7428880b081a7 0x14a429284d301a6 0x34e24881b30922))))))) (q (q (q (q (q (q (w 0x1d2a06ac0d50a99 0x12ca06bc6bf0246 0x2a540d140d988a6 0x10ba06cc49101b2) (w 0x34c06a80d90902 0x1efa069c0d30222 0x146a06ac7570fa6 0x3f621180d98ffa)) (q (w 0x1e3a07fc1cf0809 0x72c03041118b36 0x34e24880d3095e 0x6610c8019042d) (w 0x121a0adc59f0a2d 0x1e6401980950656 0xaa4044417d87ba 0x203405a84ee8367))) (q (q (w 0x77e065871a8377 0x87e0ef83391319 0x190c111c2530211 0x145c2cf855d0483) (w 0x3a408d803100ca 0x6ec0ef821f011e 0x1e7c377811d03e2 0x1e6401981270ec2)) (q (w 0x5f400f842f04de 0x5f61ee83df07ae 0x6ee00f81270cad 0xe7434a899f0d41) (w 0x2fc05d841509ae 0x189c28885f7017a 0x87e18986d10422 0x22406780470235)))) (q (q (q (w 0x1dc10f406380c6 0x13fc444829b00c6 0x4744aa80b10552 0xcc04a81590376) (w 0xf3c421828f1292 0x18e0be83b50376 0x33e3d081230d95 0x21c051809f0c01)) (q (w 0x7943a040878a7a 0x1cfc17e873b146e 0x2524399885509da 0x9c4149872d081a) (w 0xb0c01983691296 0x1ca431c82ad010e 0x3cc36e40a3819a 0x18e41d780530146))) (q (q (w 0x134c04240538586 0xed401984e6810b 0x14e029883b0e66 0x28e24585c10be9) (w 0xf4a0bec8550d3d 0x5f431b82ad0c2e 0x5f632087390e6e 0xe6c39d81950d3d)) (q (w 0x1b720bec64102fa 0xc1c33c8075143e 0x9bc1a180f10a8a 0x1ccc27383b5070a) (w 0xaea078c033076e 0x1bfc18784630326 0xe4439480f10e6e 0x241c320873908ee))))) (q (q (q (q (w 0xc142ca85d10952 0x151427382d70782 0xedc39982dd0066 0x118a078c72b0e6a) (w 0x1cdc37f830f1482 0x1cec2e884770e72 0xa6c1b28a250b2a 0x143c395873504da)) (q (w 0x64e1cd87390e5a 0x64c078817d0e19 0x151416b872d0c82 0x139c1e084a9120e) (w 0xedc39986350e62 0xbfc30440f18066 0x26bc0e5870d04b2 0xcc39586db0e6a))) (q (q (w 0x1e220bec5070b5e 0xbec39d817d0bbe 0x18d439880f105fa 0x151427383b5070a) (w 0x21941db87330066 0x120442a80950a32 0x8a418682b681e3 0x1cac39a87370f12)) (q (w 0x1cec51b839b0226 0x3e416e82fd05f6 0xb5c1db8733070a 0x1d0442a80950902) (w 0x11241cd82a282fb 0x1d0451b8193935e 0xd9448e419581e2 0x192c1e141e58736)))) (q (q (q (w 0x79410fc6410e62 0x65439d83070cf2 0x1d0442a8095076a 0x2194078817d0e5a) (w 0x1ccc27385450a32 0x2520cac033076e 0x5f43968855043e 0x151428c886501e2)) (q (w 0xcc1db873309ce 0x87e1c8829883cb 0x8a618683410b21 0xadc2e283130621) (w 0x19e40f286ff0452 0x1cac39a8305060e 0x139c16b838501f2 0xedc39980330a8a))) (q (q (w 0x25427f85190c7e 0x7960ca80f110aa 0x8a415b829f04e9 0x1cec51b821f0dfe) (w 0x1cb40ca873703ca 0x254078874102fa 0x3e4395873510aa 0x151427382d7070a)) (q (w 0x21941db87330066 0x131a078c5190c1e 0x1cd43138511053e 0xee42a2872b0db6) (w 0x139c07887290e7e 0x1cc401983b70e66 0x189c14f82b682fb 0x1cac39a869f09a2)))))) (q (q (q (q (q (w 0x14643f2838501f2 0x1ccc273854505ae 0x3c439f8033076e 0x7ea078c17d0722) (w 0x18fc28c417d840a 0x7963cc8402832b 0x13bc19582ef0131 0x87e18983e883f7)) (q (w 0x8a642888730951 0x92612b882b07f1 0x14b2136c477061d 0xbbc3a94275876a) (w 0xa661df86d0851f 0x96209cc1390ffd 0x17dc1d1429b9256 0xc2405a82988547))) (q (q (w 0xbcc1b3809504e2 0x164c28b42bb8232 0xc1e05d821a860b 0x79c1ad8309055d) (w 0x2ec36884ef0cd2 0xc4605f835e861b 0x16a41d0870705be 0x17dc33483f505f6)) (q (w 0xdcc17442df8da2 0xc40c784548657 0x97e3a1826304be 0x96c19cc1cb1031) (w 0x98413188f286a7 0x97c2c3876484c3 0x97c0ca826084bf 0x36421341958e86)))) (q (q (q (w 0x974388816701b3 0x1cac0ca876304c6 0x9764c1817a832b 0x10ec20884d90b31) (w 0xbbc0fd873a84bf 0x7540e7823083f7 0x7f42ab41a7834e 0x13bc10982ff039a)) (q (w 0x654093878b0942 0x98608f86528463 0x1d4a131c1250c25 0x1dd21b3c7cf0eaa) (w 0x1a42a3437385de 0x1d4a1c0c19500d6 0x13c41c081c9044a 0x85c3ec809303fa))) (q (q (w 0x1cec29a87cd0436 0xdcc17787b10dfa 0x146c42485190ab2 0x4bc13441c98426) (w 0x128417f855683fb 0x6545114269832a 0xa9e153831485ff 0x180218ac1f70425)) (q (w 0xa6a1c2c0f30196 0xa6e099812d03ee 0x3cc3d286b3075d 0xe764aa83878666) (w 0x25543d284810f09 0x178c1c3439d873a 0x3cc1d788b3079e 0x4f434543878666))))) (q (q (q (q (w 0x178c08f81210d5e 0x17642c5413d8d9e 0x13a433e83930a36 0x1a2c08d806500ee) (w 0x1e943c281290186 0x47409e83d507a2 0xecc15683af0012 0x8f410980f30666)) (q (w 0x1e1c3a983870f9e 0x110a09ec39d070a 0xc1440a43338c32 0xe1601887c3060b) (w 0xb1647582c5075d 0x46c03282410061 0x41a120c195023a 0x2ac09687cf07ae))) (q (q (w 0x84c18a8755046a 0x3cc3a985070b5e 0x1ec437e808f0482 0x12a42d187530a2e) (w 0x30c09e85190ab2 0x1821c3c73b01e6 0x16343c3439d925a 0xe1c2b480b50132)) (q (w 0x3ce09e875301e6 0xfe209ec5690ea5 0xe1e367880b0246 0x3cc1c388410f49) (w 0xe4c011817a870f 0x24ac1c285670f76 0x1cec004800500ee 0x8e01880650ea6)))) (q (q (q (w 0x1eea12ec39304b9 0x5ea1d0c7750b6e 0xf8c46682710802 0xe8412e87c30f06) (w 0x1b4428d85db0c42 0x21043d280230eea 0x4b408d80650062 0x3cc3cb8005070e)) (q (w 0x4b609e87870186 0x4b209ec11d0535 0x1dc08d412d877a 0x4a430941338266) (w 0x141c2d788410f4a 0x30c099868b0062 0x29c07182de84bb 0x2fc00d830b0656))) (q (q (w 0x29e0ca86d10bb6 0x95c11a86b3020d 0x2ac42087a5014e 0x46c3a98065070e) (w 0x141c2d785ff027a 0x23c018825d0eea 0x3cc3cb87b10dfa 0x4b439d87870186)) (q (w 0x28f43d240a78fd6 0x3a407983b51016 0x7dc12440e3814e 0x29c07485e301d2) (w 0x29e42087a501c6 0x124071c3091531 0x14d4261412d937e 0x14018812d027b))))))))) (q (q (q (q (q (q (q (q (w 0x18f428b859f03e2 0x1b3a096c73b0952 0x98c130868b03fa 0x141c2d780310046) (w 0x4b605386af025a 0x7de01885350435 0x29c35782610d9d 0x1a2a124c5070b5e)) (q (w 0x15a4131802303fa 0x16bc05380990d5e 0xc409687870a0e 0xe4c41a40238492) (w 0x7dc08c85690332 0x27c39d85170b3e 0x2401180b50142 0x1a643e6402381e6))) (q (q (w 0x1a2c0fe89550142 0x8c41be81e70f4a 0x1e1c04c856909de 0x3cc3cb87b10dfa) (w 0x1cec01880230eea 0xe7204fc0a70d5e 0x32c08d81fd023a 0x27e01880e9013e)) (q (w 0x10ec13981e90b31 0x2641af85b70a02 0x25244aa87870f9a 0x193439d86af0dfa) (w 0x28636886690a0e 0x1e1408cc50904d1 0x190c0e680a10f4a 0x19428385170b5e)))) (q (q (q (w 0x1cec0188249013e 0x29c3d886fd011e 0x8c3ba80f30f2e 0x59c1834023832a) (w 0x8e0118752813f 0x230a050c23d0f9d 0x65400040a7832a 0x4b60ca85528003)) (q (w 0xada0ccc1950aa9 0x6542e241f7832a 0x9760ca85948493 0x152a131c1950a8d) (w 0x6540774269832a 0xa6e0ca87f681df 0xb6a15bc1951095 0x65407042db832a))) (q (q (w 0x3960ca80e481c3 0x19ba185c1950c85 0x65425f432b832a 0x6e0ca801a86fb) (w 0x9ea00bc195002d 0x6540ec427b832a 0x14d415c8516832b 0x13ba0ecc73b0062)) (q (w 0x92042c511010a 0x1e42d2402587e6 0xae616183ae80f3 0x1e421c3c1d308f9) (w 0x144427786d10976 0x12ec10c439d8176 0x10411743a18822 0x98c2a7422d845a))))) (q (q (q (q (w 0xece06181fc875f 0xc3a1dbc3bb07cd 0x1fcc3684017802e 0xb4c2df430f84ee) (w 0x1b442ed82f705ce 0xf8c2c782e885a7 0x98c20c854e8773 0x7c40c4818d0982)) (q (w 0x63415b43bd8286 0x157411782650312 0x17a428b422f8a2e 0x2d410d43bf812e) (w 0xf3e04b85f88787 0xc163d183050e95 0x1f603e866d06a9 0xf4634881290f55))) (q (q (w 0xda21e9c9b50c4d 0x18540fc43898712 0x4a43d043d5903a 0xffc0dd43df8d0e) (w 0x47408d834501da 0xf8e4a4842e868b 0xda43f5834500e6 0x1406682930712)) (q (w 0xe8c2f984a8868b 0xbb4093878f11de 0x45c4578949003e 0x161c18487eb01b6) (w 0x33414983690586 0xffc2174117868a 0x46c039807b00fa 0xc08e8345022e)))) (q (q (q (w 0x45203ec7eb019a 0x10bc08ac11d06e2 0x45e1f787eb00e6 0x25243cc866b05d9) (w 0x46c06d80330fd6 0x47406681170062 0x6ec07682ca8587 0x22bc16182bd1292)) (q (w 0x47420781170236 0x1f43f580cd0006 0xaa40bb816e822f 0x143fd826f0056) (w 0x25240dd80ed00fa 0x1cc08e811b0fd6 0xae06683690686 0x6fc3d680b70615))) (q (q (w 0x159427781430382 0xdfc0f38233042e 0x167c0188323069a 0xac145826f0a2e) (w 0x252406d801f0f32 0x474039811b0066 0x45c03e87eb019a 0xa32015c7eb07c6)) (q (w 0x1fac00f407d8196 0x1f401586f1024e 0xddc4d240b7822a 0x474064811b009e) (w 0x12c05a8486809f 0x6cc4754117885e 0x16c01981170572 0x13c217879900de)))))) (q (q (q (q (q (w 0x13e08a811d016e 0x46c03785fd0de1 0x13c0dd854d0192 0x45408e807d0056) (w 0x3b42fe809c809f 0x1f408a804f01ea 0x15fc366404f8056 0xee415983f50962)) (q (w 0x27633882eb05d2 0x6ec064898d0795 0x29602780f7014a 0x187c3d18587059d) (w 0x1b1c088823b0cfe 0x324018802b0de2 0x37c36640b78376 0xba421482b307ea))) (q (q (w 0x161c138809d05d6 0x19c419882cf06d2 0x1adc3648240813b 0x2742ae859f0246) (w 0x23c36885170bb6 0x14cc03280b70bfa 0x294099811b0066 0x35c027802b023a)) (q (w 0x2760dd80c90a9a 0xdbc044803504dd 0x274037811b008e 0x4740dd80c90a9a) (w 0x77c0fe86f0806b 0x121c1aa820e808f 0xcc02580b50192 0x161a04ec11d0e96)))) (q (q (q (w 0xa5c08380a902fa 0x3a419280af0696 0x2740ef86f1008e 0x11a04ec11d0056) (w 0xac04e8077114a 0x1ea204ec035009e 0xaec243836d010a 0x1dc023804b016a)) (q (w 0xd43a580330056 0x66c0d6805c808f 0x3ac037805b00ae 0x8d40f385e480af) (w 0x2bc1a581070152 0x77c37880e9064a 0x1e8c02382c900ae 0x4743a58031013a))) (q (q (w 0x11e01a804f0056 0x13c1b7802508b1 0x944084047808e 0x5fc01b40578192) (w 0x5a201bc0890116 0xfc401b405d81d6 0x16c02e835500c6 0x474064805700de)) (q (w 0x3a422240578056 0x167c2ae8240810b 0x1be43d780898a2e 0x1d7a045c1f10bca) (w 0x22c15e85190802 0x26c0f88107046a 0x263401883090662 0x47404780e904de))))) (q (q (q (q (w 0x12c02782cb0066 0x1bb43f580248117 0x9c027802b0116 0x1fac3cc409d8096) (w 0x11c0138057013a 0x18a02bc035009e 0x15c1aa83e10fd6 0x15e023804f004e)) (q (w 0xfc4198837700c5 0x13c13787170116 0x1bc402380270e96 0xd402b802b0096) (w 0x9c24383548057 0x2d406481df00ba 0x11c02b874b0056 0xd4027811d0066))) (q (q (w 0xac3f5842e8057 0x49433d402b9292 0x11e0ea8650806b 0x21a027c1b50fa9) (w 0xaac1188811090e 0x16bc08c4057816a 0x63c1ec405d8a0e 0x23a43168237034e)) (q (w 0x178410987550e16 0x53c018802b03aa 0x16bc372813f0296 0x1e2c02640638a0e) (w 0x1bb42da80630fb2 0x13601580db01da 0xbd2043c02b00c1 0x178437683490642)))) (q (q (q (w 0x21c0e581d500c6 0x13408d806505a6 0x4bc01586e500ae 0x53c37086dd0062) (w 0x9a026c13f0b5a 0x145c2cf84c30af6 0x13402485c902ce 0x1b7437886e1029e)) (q (w 0xd3c05940278062 0x8d418f810d005a 0xac12d82570396 0x83402f8073025e) (w 0xe042a74049800e 0x73c3bd87b70926 0x18411e8239044a 0x7bc0f481450426))) (q (q (w 0x1840e5808c809b 0x13432d8049005e 0xac261821706aa 0x4bc066811b01da) (w 0x22bc0ad816700e6 0xbe018802700e6 0x168439d83390c2d 0x18d43a0855f04ca)) (q (w 0x8e402e40498056 0x1cb436d87350092 0xac01787310e66 0x46c07680db115e) (w 0x9c039812f019a 0xa241b9402f8062 0xacc33f876b046a 0x1a024c02b11de))))))) (q (q (q (q (q (q (w 0x196c3e1816b089a 0x1e8c3b9872f0a76 0xac1cf83a30092 0x1b442fb80db0062) (w 0x46c07688af06aa 0xc241918073025e 0x126066829306d2 0x8d411e82890f39)) (q (w 0x1e542a2867f0b1e 0xda419180490f1e 0xc401582930712 0x46c07680db115e) (w 0x126039812f019a 0x19fc3e083551225 0x18d4335818f07b2 0x1e843b887930f72))) (q (q (w 0x3b4018802b0092 0x22bc097811b01b6 0x722026c0cd00e6 0x8d4294860d0916) (w 0x299c0038171045e 0x4401583550cb6 0x15e16582bc800f 0x18d43e08007081e)) (q (w 0xac3d087ad0f26 0xe242c340078062 0xbc02680070526 0x4bc08d80db01da) (w 0x9c0668073115e 0x1240788586800f 0x9c01780070e6e 0x1b4415982a2800f)))) (q (q (q (w 0xda42c383090ea2 0x1d2406682930712 0x1d4c1ba82f4805f 0x18d43ac87b30cb6) (w 0x12601583690686 0x136145832304dd 0x13425b840101b1 0x1d241aa804904e2)) (q (w 0x1d14017874f02ce 0x46c06d80ed115e 0x1ca4039812f019a 0x15c1c140498062) (w 0x1241c4840f04e2 0x1d14017874f02ce 0x3b400387290e96 0x334457811b01b6))) (q (q (w 0xc4097802700e6 0xbd40ea8022800f 0xb2c15e835d0396 0x103c19285170b26) (w 0x1401882cf0e4a 0x7f403b806500fa 0xa9c54a40278196 0x8d40af81071242)) (q (w 0x164c0ea855f038e 0xc401580230a2e 0x194074812f00fa 0x26c19280cb03fa) (w 0x12611a8212805f 0xbc17a80830206 0x4bc01583250136 0x9c06581fd01d2))))) (q (q (q (q (w 0x784005402f800e 0x2bc40289af10d6 0x12c2005c0ab015a 0x4140be80830992) (w 0x1c5c1a5834d020e 0x7f4097800b0152 0x8a005c0cb01d2 0x9c017800b05de)) (q (w 0x1e00380310056 0xc09781b3006d 0x12c064805b00de 0xac4f34007800e) (w 0xabc34c87c68017 0x1be416f83f70e5e 0x1dcc3ca87390f5e 0xac04a86d11052))) (q (q (w 0xc19a8661004f 0x3b400580db07aa 0x1b3408e802b1012 0x31c11f802d0246) (w 0x130a001c3f305da 0x1ee40b385170b3e 0x121c05e801a805f 0xc4c01780750ee6)) (q (w 0x202407687950006 0xc439c87af0df2 0x8fc09186cd0ea2 0x474015809505da) (w 0x73415b400387e6 0x89c0b0816504aa 0x141c2d784ef0436 0x9a017c5170b3e)))) (q (q (q (w 0x6c18484ef03ce 0x1d443ca8773090e 0xac04a87390062 0x86200dc6f90f5e) (w 0xbc00d802783de 0x1ce43d785170b3e 0x2d401c87510062 0x8fc09186cd0096)) (q (w 0x167c013401b87e6 0x81c45840278a2e 0x1f22017ca1d03f2 0xed4269851f0996) (w 0x8441bf4037846a 0x34409c88b1006e 0x6c15d84a910e6 0x12c05a806f0f2a))) (q (q (w 0x18b4075805b005e 0x47401580950006 0xbb411f81230d9a 0x22ec475401b87e6) (w 0x1bc0688138805f 0x18b4075805b0096 0x8fc09186cd0006 0xbc1f9811d05da)) (q (w 0x18b402d806f0036 0x8fc09186cd0006 0xe1f9811d05da 0x3a405580dd020d) (w 0x82c0c1800c8037 0x6e404088ab0962 0x21424a84ae801b 0x7543e1801b001a)))))) (q (q (q (q (q (w 0x19428b830b0396 0xc04780c30766 0x1b3439c80310ea2 0x1be4176823f0246) (w 0xe08e83f30f5e 0x191c27181ff09dd 0x10c22a400d8492 0x79c141401b8082)) (q (w 0xbe0b384fb043a 0x31201bc80109cd 0x205c2104041847a 0x21941d0835a8087) (w 0x1d62026c7e50ab2 0x26ba02bc749076e 0x177412e405b8396 0x1c3c1e082fb0dd6))) (q (q (w 0x139c2a288650bb2 0x1d2a02fc5190a36 0x9dc27c405780ae 0x1f343df82fd0f4e) (w 0x17a031c7790f36 0x62037c72d0e6a 0x66430540198aa2 0x16ac3da4073880e)) (q (w 0x206245839880fb 0x93c12c86751195 0x2060408235049a 0x1dea041c2d904dd) (w 0x1d62042c7450eaa 0x1952043c7570c0a 0x2a52045c1a30cb6 0x10843a5408f84f2)))) (q (q (q (w 0x27614f825e8137 0x1d2a052c13b0ccd 0xfea054c75704d6 0x1612055c2f7078a) (w 0x76c00c40ad825a 0x169a00cc239046e 0x95a057c415082e 0x187431d40198032)) (q (w 0xbcc0af846900ca 0x112c4e78431055a 0x166431340b3850a 0x30e200832c816f) (w 0x3160a081c30df9 0x8d4293840b04dd 0x32e219877a8193 0x62054c0a90ea5))) (q (q (w 0x1cdc0f887d90c56 0x16bc3dd87ad0dea 0x6628c85590a0e 0x1e84355850b0d0d) (w 0x106420b84bc819b 0x36642086b481a3 0x19ec34e850b0eb1 0x3a6341874481bf)) (q (w 0x1f02075c05b0799 0x160c38440f78c22 0x40e0a181470df2 0x41640a80030609) (w 0x1e8a083c39d0d39 0x51c03940038006 0x5e136801680e7 0x7ac00b827d014d))))) (q (q (q (q (w 0x8741c1843903e6 0x1b7c3a68167071e 0x15643a887290e9e 0x1d1200bc5190c1e) (w 0x4363a7874906f6 0x4460b383070d39 0x1d3c3a985150ead 0x1b41348562822b)) (q (w 0x1c5208cc013022f 0x462092c0bf026a 0x1d6209ac03b0122 0x14aa09cc7490c6a) (w 0xe5c1a8846709a6 0x12a448383b5072a 0x4fe189899c8277 0x51e38a80e1033d))) (q (q (w 0xe3c0a5c4351371 0x1d2404d8758829f 0x3d4163807e8137 0xbc14c40098012) (w 0x19dc3f88073017e 0x11740b3827709f6 0x146430785170b3e 0x17e31a805e805f)) (q (w 0x193a07ac3c90971 0x1d5a0adc5b10946 0x87c3ce41698876 0x107c313416f8d6a) (w 0x23720bbc73d060e 0x2fc039417d8762 0x41e083875682ff 0xac04a4183812a)))) (q (q (q (w 0x23400e83da8337 0x13ec33b817e803b 0x6c4071880282ff 0xb044e788ea81c7) (w 0xfc08c40e381c6 0x100438a8392833f 0x1cf451c83068347 0xeba0b4c69d02d2)) (q (w 0xc241bf41ad817a 0x2ec0f384d306b6 0x193404a85010822 0x1ab436886690a0e) (w 0x6d620781b08367 0x145c00c859f0ac9 0x1d4a00cc0a903e2 0x21d2054c74f0a2a))) (q (q (w 0x11cc23a82ad0d1a 0x24040c3825308de 0x50412080db0a42 0x2d405e8217096a) (w 0x17dc2cf855d0c7e 0x145c28c84ef0c5e 0xac20785070da2 0x2a40dcc1f10336)) (q (w 0xc200cc1b50032 0x6d628385af0e3a 0x8743f8803d0231 0x7540b38567100e) (w 0x6d40cd81290062 0x7c428b85930b3e 0x1ea438287cd0f7e 0x6616e80190eae)))))))) (q (q (q (q (q (q (w 0x2220edc1c90061 0x59c3d680cf01da 0x76c0cd80bd0062 0x85c0a084ef016a) (w 0x2260f885170b3e 0x2a404481b903b5 0x42c03140898032 0x66c0588a07055a)) (q (w 0x17fc2ed866903b6 0x1f343df85070da2 0x6404487a90ef2 0xc200cc40f035e) (w 0xeb42d940638c56 0x59c3ab84370e3a 0x2a613882f28113 0x22409488c90c06))) (q (q (w 0x1d5c21b803102ce 0x643a5874f0ea6 0x18ac3d2408985ba 0x1c4a067c031006e) (w 0x19142e584e3067e 0x8dc0d7c5790aea 0x11041a386f50472 0x6e620a8515087e)) (q (w 0x20241bf80ed0015 0x1a2c46785e103ce 0x134c0dc80230bc6 0x144433485af0b3e) (w 0x1b4428385170c4e 0x66c094811d05ba 0x143c005c127003e 0x14543d241db8502)))) (q (q (q (w 0x33c0ed81df8f42 0x33e04480190062 0x85a0edc2ef0f99 0x62421c81f3856e) (w 0x17e407e859f031a 0x3b419a84010a2e 0xb440480c707aa 0x7c1d986070022)) (q (w 0x2c4093828100ee 0x76c08e802b0936 0x1efc01888fd03aa 0x33c3d487b50f9a) (w 0x724016c0190112 0xd0416d40898062 0x6e411c858107d6 0x5fa063c43f068e))) (q (q (w 0x14d43ba81d90fe2 0x167c30780c70f76 0x144433485af0c5e 0x141c28b85190c4e) (w 0x143c063c1150da2 0xb401880890336 0x180a067c45d0032 0x25c3b687df04ee)) (q (w 0x66c06787a10f4a 0x226018802d0112 0x183c3f8807309f5 0x1a428b85190b3e) (w 0x7240cd82e100d6 0x1efc47e82fd03aa 0x1d5c3d487790f9a 0x117401680310112))))) (q (q (q (q (w 0x8341a940198032 0x189a039c019005b 0xac4e0408994d2 0x84a00cc01900e6) (w 0x45431580738142 0x8ba050c0190062 0x11b405f880901b6 0x24b40e7802303b2)) (q (w 0x2c11e8409068e 0x49c00f81730b56 0x16bc140819b023a 0x77c01885070c9a) (w 0x2e0508019022a 0x1fc433b80bf0259 0x14d43ba81d902a6 0x7340e786fd0f76))) (q (q (w 0x8f420484df068e 0x14442d58031018e 0x2840cd845d02e6 0x19342d781150032) (w 0x2c28b859f0a0e 0x137426f81948143 0x140c18c82f9047a 0x1e943b687df0f56)) (q (w 0x193405086ef0f3e 0x45428385af0c5e 0xc2005c00b0032 0x14bc3ea40a1868e) (w 0x6400587570f9a 0x182c20388dc8017 0xbcc2ab84c304e2 0x73c2cf860f046e)))) (q (q (q (w 0x14641098077039a 0x59c34887d90a2e 0x1c243db87c10c52 0x209c04d40c78eb2) (w 0x18a446485070bfe 0xc406383a505ba 0x189a04dc01908ba 0x17fc1958681087a)) (q (w 0x1d3c3ac87450a0e 0xada063c6df0e9a 0x86c10b8095017e 0x1a4433b8167000e) (w 0x8f404287b70f82 0x73c2d7859f0f7a 0x141c28b8213039a 0x31c01886290fb2))) (q (q (w 0x1eaa042c09b0032 0x2143a5809b874a 0x19424940858032 0x31e06d822b0236) (w 0x31c1d48225045d 0x85c10d80b5017e 0x145c313859f087a 0x1d643db87c102ce)) (q (w 0x882067c19b023a 0x24c0fa8247039a 0x10f426f82170436 0x189c30285110b3e) (w 0x1d343a781670a2e 0x31c11741538dbe 0x86c05a80bf02e7 0x145c2cf8167042e)))))) (q (q (q (q (q (w 0x1baa0bfc221039e 0xa7414f85c30ff2 0x5fc37a85990a92 0x105426e84df039a) (w 0x181428882210cd2 0x62611e86d10c4e 0x126400c80cf02a6 0x214018819b023a)) (q (w 0x5fc018400b8016 0x1e7c3d087ab047a 0x4740cd800b0e96 0x5ca005c019010a) (w 0x85c05a80bf039e 0x145c2cf821b0442 0x33e08e819b010b 0x8f401888fd074a))) (q (q (w 0x1d5c3da87d50f7e 0x217a005c0190016 0x18ac18a401987ba 0x141c2d783530182) (w 0x19ea0b9c0310016 0x235c348419591ae 0x72c0ca87550393 0x18c1b386290fb2)) (q (w 0x2c28385af0062 0x47c066406382e6 0x21040f640cd8242 0x66c28b859f013e) (w 0x5ce005803100c6 0x8d41ee86970a4d 0x1eec06683470d96 0xfcc28385af02e6)))) (q (q (q (w 0x336018800b00c6 0x2c06685c1110d 0x1a82066c063023a 0x19a428b859f02ee) (w 0x25443e041778da2 0x16bc0b9874f0f76 0x5ce01880cd0a0e 0x3640e584090221)) (q (w 0x33408e86d71082 0xc404f800b02e6 0x16bc2cf80630336 0x1b5a06cc5070a2e) (w 0x77e11081d98396 0x1d3c0f6c7c1047a 0x334031811d01b2 0x2c2031c00b02e6))) (q (q (w 0x75412d80cd8182 0x16bc3e6800b0062 0x282005c0630a0e 0x16bc00587d5047a) (w 0x18c3e687570a0e 0x8f406787548017 0x141c2d78a370faa 0x1ed43ab803111fa)) (q (w 0x2e00580630f7e 0xbbc031c13d0ea5 0x2a2050c5170b3e 0x1eec2f088dd00f6) (w 0x100414082ef0046 0x146430780a10302 0x1302054c00b0062 0x1eea067c4190826))))) (q (q (q (q (w 0x25417780d982fa 0x2840c0840110aa 0xc428c860f0152 0x24c05640a98016) (w 0x4c0a181a1032e 0x130c10b821b007a 0x4e0b38567100e 0x130c11b816110a5)) (q (w 0x1d3c37a81f10472 0x2b60ea83470026 0x141c2d7850f08ba 0x12d428b859f0b26) (w 0x2a401585190c7e 0x13fc018840f0362 0x145c2cf80630016 0xc3400f413d8062))) (q (q (w 0x3f20b9c19b0902 0x120400f40fd82ce 0x65e3d0817d824e 0x5ca07ec43501fa) (w 0x4f6054800b027a 0x4e0ea8013068d 0x1eb405641f988ba 0x2c27f845d03f2)) (q (w 0x141c2d780630a1e 0x18fc28b859f0b26 0x45a031c0310a32 0x9f401e87f10252) (w 0x201c3a2876d0dc6 0x59c27d88dd0ace 0x183c28b859f0b26 0x7540cb819b0a32)))) (w 0x36400581810802 0x4f403181810802 0x146430780a90336 0x1ec00b0062))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,128657893703713),(3,123159732002961),(4,1058466323317743731),(5,136355214311479),(6,2515308503280075497729613917249558),(7,1139540460714762354),(9,6491138687271034112440052677533743),(11,579425455863445901374073987094),(12,1139534411319943200),(13,58830448975883),(14,576949579437717825921834164366),(15,123155503128600),(16,8523413693231168536719),(17,16107331696),(18,83569394016289),(19,32439284187155),(20,127558852821160),(21,1761313),(22,139104396075040),(23,581866276650408881920485548079),(24,46),(25,442401),(26,79168729784345),(27,139096341880864),(30,9335133494415655174199),(32,563016481592795168),(33,563003285842649120),(35,68727060521007),(36,1548320),(37,86321730297995),(38,15532703508846111809558),(39,138555109081201),(40,139104932864160),(41,120410952581174),(42,129758144512172),(43,623989487689028455710102650902),(45,136905372786737),(46,2028481148238765653702734883602464),(47,309519467896989797396083425312),(48,393248),(55,4178485897820030385140889595330592),(56,7637672708777528352904),(57,1135039055009374240),(58,127007485730951),(60,14698537099),(62,25234964581),(63,8080637785666051260531),(64,6490997545790706143305672766193696),(65,1139520669505265778),(66,3245440582458715550251161181610022),(67,138555109040186),(68,139104396075129),(69,76473450412153110839312442),(71,9335137990317895704733),(74,1753174),(75,1035951066040360999),(76,1080947480969535511),(77,1135030257842610208),(78,62476170258213150711462569468779397154),(79,11437445244293988343833),(80,8855473046520489959456),(81,9335174030111171895410),(82,139103321694353),(83,264949393471234821048244518918),(85,12987070831176561827872),(86,33800793904509212887228686981919120856212499259439),(87,1657386792058101839),(88,1139547055636545569),(89,4888632705347529655972022144327722),(91,299615343193471314942990057506),(92,136905372631216),(96,16980385949),(97,134152364900451),(98,1360219032015683619),(99,396186151089852258363946426395),(100,1139531665426497597),(101,76169927203229649147912224),(102,1139547060267057185),(103,203417369485362),(104,208915598712892),(105,16980517037),(106,747790745615228557737144483887),(107,123155771768865),(110,16175046832),(111,1013378089771794448),(112,14942272559708702466054),(113,916146661986465927071563407410),(114,17530678889124769464139782),(116,1080977166776803386),(117,9187564043219535093792),(119,19109802627395240610011180699713028128),(120,942134),(121,131956093378672),(122,14020088505352818483229),(123,9298194897142962077738),(125,8154168030943002083464),(126,616564567979623063151876366369),(127,3991996744684384869592982791661288652735299618),(128,1139547610493280440),(129,138554169499683),(130,747786514153224225637118779406),(131,9150269670931055460407),(132,777520040665260331767813251119),(133,139102919409821),(134,846820508149536170096906944534),(135,11585118260682304167978),(136,93697359294250763011153967),(137,9187564043226314358990),(138,136355549855802),(139,23575307942155871548686342),(140,23575307964674969264316426),(146,4125794409231288888138392282597397246993645578),(150,1823976541990764550),(152,1585333595798110240),(153,932329795529916561),(154,2877845212730971258895),(156,1135026959374827552),(157,5131915129939209256279175743225883),(159,4612203985716957077578),(163,503637012845616319352831089184252593659910),(164,91819019944070),(165,138554640253033),(166,8043744285425212391538),(167,886441239347352610758143197231),(168,16175169585),(169,8486065290384161300527),(170,95117554827398),(172,85772108693537),(173,1139547610090471538),(174,194621209362531),(177,11585037196439035723823),(180,7627032855660800925121601107083319),(181,8892109854235006476430),(182,11275657350),(183,6937208072120736654353789046415415),(185,9335174020757201543201),(187,62265288065343995800830007),(189,127008761233542),(190,136904230838305),(191,396171946100917425567768698927),(192,139104932872306),(193,9150548914450796593207),(194,139103322169504),(196,38218550373874499573148265308091768879),(201,1121528814071767155),(202,1085491217066049552),(204,1841990940500246534),(205,704545),(207,23576820647231358261919759),(209,916146661986501892092209881143),(211,37480722140563735369343010),(213,128452353101016640017219596),(214,16617114653136088087164933247317655558),(215,31240980303421450062231068343233701551281568808994),(216,129207784661199),(217,70730056338533025873477687),(218,925728),(219,136905372786861),(220,31243165930260197831965736066169017514976118005807),(221,123155772538913),(222,12765664863547799822410),(225,1360149213027319846),(228,9298244504366680604688),(232,13577348635934796931113),(235,981863890114265121),(236,132506251952177),(237,1117024657036664864),(238,1657386792527716369),(239,132506251952188),(242,1080987069696901178),(246,76171219002316786101960763),(249,6287794582973560086822892488179718),(250,2312442300355490579888528234397714),(251,307039356319764441765379637276),(253,72543814002817747833446432),(260,139102986346675),(264,63228026216470),(265,491552),(272,491568),(273,777520040665255825968759955489),(276,563012083009683516),(278,1414163272303001611),(281,32438948806682),(288,4828538781645441308013817529345676446766735378),(293,2515266397298923014271456770277404),(296,76472712258655138790621324),(298,21475328048),(299,21475328032),(301,21475229728),(302,1747451636638908488),(304,175925820104729),(305,1751918947952836614),(314,1139544861982556253),(317,52174227224088951577941800193437548550),(319,98531328466168114862940166),(320,15772278923),(327,131945288032288),(328,8670956116770867437683),(333,411077715827796721407849408258558233034758),(336,136904701452454),(347,247605841542286926641138581510),(350,129207784521866),(351,9335151511563211866289),(354,986398280094269587),(360,1630361895557537869),(364,1139527816330846322),(369,132506654941360),(370,1504246261309063238),(371,1504246261309063182),(373,1504245711217672206),(375,7583686688),(383,2028456387322359838346022978994186),(389,8782530964222715566986650928168974),(391,463918595677175822),(392,1540278906014588935),(394,131951865233440),(397,9335137995815923351697),(398,11879637135),(403,8634067138824910782578),(404,981868841540862042),(405,123323420671525002857275424),(407,76171182126832587603656752),(409,15053047625036465766440),(411,963886882650996851),(413,114852565094406983399596124),(414,8486430074260350001227),(419,175929444237359),(425,1441290985154633760),(428,188022327492678),(431,188022327394326),(432,9150666053128802877545),(433,8634004027399043727402),(434,1121523315976560841),(435,1441290435330703392),(437,1139547609620979900),(442,1085466478122246202),(446,2535600816102105216254874847871010),(448,14351922699557398528015),(450,8855491059270000443406),(451,1360130521329647633),(453,9335174019114646044786),(455,108207494967626950399967279),(461,15705333875),(466,8389091360),(467,1139543211977072800),(469,990912328907702387),(471,247603725516224686323537100806),(473,707149264002883726),(478,503637012683250568798615480422418822086662),(479,69521499201562003577888790),(481,170434436194342),(483,1135039612953878729),(486,68723436552224),(487,8486511133002704478250),(488,1135030261064368161),(489,16174678137),(495,1035951069262037025),(501,62128917282895),(502,911200040096166724809433808943),(507,193520556802128),(510,139104933027954),(513,1080987069696131104),(516,175930249535536),(517,139104664330354),(518,15705358563),(519,15436898419),(520,25233924212),(530,109411956121223638827786285),(535,123155504037921),(537,563012079788089376),(541,25233924200),(545,13282160193960348811304),(547,109411771653779054783848495),(550,132506654679185),(554,58830449360938),(555,1085494518957547689),(556,981868288160776225),(562,129207314800785),(575,9187527986388124172342),(576,2039961),(579,63225878470678),(580,13356510187279153061935),(585,463901001343385614),(589,1117015862554853409),(594,1657386792527921200),(595,1657386792527724591),(596,416),(602,1666451723256750181),(609,1396179110363324454),(614,136905641074802),(615,136905574072434),(618,37783396502000237560561704),(624,20771621605576233810990787261303758882),(625,13724936101522781667380),(626,11843296142911737389103),(627,6510313504),(629,136904365744242),(631,3691397142),(632,14315123789751940145186),(633,1139547610761887858),(634,9335174029561348718773),(637,108202661326189092844003375),(638,136905372278929),(640,47832447205401),(642,9335133493865563725938),(643,413),(645,139103321661585),(646,4612194984015663063088),(648,991348),(650,8121098343),(651,432),(652,420),(653,424),(656,517946396431958042),(665,1008919576698273825),(667,68725986557981),(668,68726725247035),(669,62128917176352),(671,6510305309),(672,277330306866150144393750110242),(673,2312442300355490579888528234397719),(674,6510215200),(676,14905419600110645796898),(678,123155772473377),(679,14315123789751604543522),(683,15089887040847405711394),(686,3547451),(688,3186959),(691,463901001410535438),(693,3186971),(694,108202698242195238399959087),(699,14647165183078376472610),(702,3187043),(704,13577312604388260962351),(707,15772475506),(708,1062978718233100426),(712,63779392733266),(713,3547439),(715,1585329197751590944),(716,277330306866150144393750085666),(718,226515569549344),(719,3547447),(720,4026925088),(728,1139547610090455154),(732,3547457),(733,32989308665882),(734,2332724718724998253256490438705158),(737,3318099),(740,1035908187906162790),(742,66526963794000),(745,2211005499581924213504224828604426),(747,517964540790104090),(749,3514703),(752,1080944184179867760),(753,1080987066341130273),(754,481918149437308975),(755,129758143275051),(757,56826525286096902824425371630515077126),(758,1139547610761625714),(760,4612203964823819780118),(763,3514715),(764,26391433527334),(765,15503843463),(770,8389599347),(775,3449191),(776,68723436568618),(779,128646484713515),(783,517946946456313882),(784,3481963),(785,9335174026808475754610),(787,991336),(788,3154378769),(789,66528037167136),(792,981843547941068858),(793,563012083009585200),(794,68725987041312),(797,11142315338119445266446),(799,3449203),(800,15772377295),(805,13892722759),(808,8389091376),(809,175925820129309),(813,1139531664151781490),(815,767614104159968363109610283046),(817,15089999657227509891106),(818,131951059501088),(820,3514711),(821,4243233054552609906714),(827,3800385095994014294027),(831,481918149437284378),(838,12765664862997775466522),(841,1053968764360220730),(844,115460667285618),(849,3959685149),(852,3624140829),(856,13577366650333239574575),(857,14831853600),(872,428),(880,80273610948666),(883,206716307046497),(885,103375628089504463476916294),(891,139104933028040),(896,1135039055814598703),(901,1134987379708313724),(906,111829881506892948957519927),(908,9335151511563211866284),(910,175929444130848),(938,175930249535520),(941,13577348635934797389871),(955,15101132957),(959,1117021358501781547),(960,9298240000211928080416),(961,1080992560945946667),(965,6509953049),(972,123155503333409),(979,1540287703248683087),(990,16912711741),(1001,91277847448039477437923375),(1004,8120565792),(1006,1116981226327212048),(1007,9150621011627119288416),(1009,1441218404366417937),(1011,1135035757279698987),(1016,11437373171306787553299),(1020,563016480385097808),(1027,11142297321521979711530),(1028,720660613043462279),(1033,13355929156955920621615),(1034,11142315338119512449038),(1039,139104596893867),(1040,15053101674829869383732),(1041,139104396075240),(1046,277330306866190676790396420130),(1052,86322065752122),(1056,1843353),(1057,139103322218696),(1059,15101296785),(1062,1441220604195110944),(1066,2040023),(1073,139103322202272),(1080,9335174029561348972744),(1086,616566985867709923647262515232),(1098,126454307012669),(1100,8486484144393913065499),(1101,16174620839),(1113,1139531116342124698),(1119,203417369329699),(1124,78620316352528),(1125,1116991675178483832),(1126,13355924648408021327914),(1130,1396179110363324438),(1134,13208332681418425950255),(1135,1035941169227751463),(1137,1080947483117223969),(1150,1117019159478525991),(1151,139104060407989),(1155,3416427),(1163,132506990731465),(1171,11807051242930184871984),(1174,131951059410991),(1177,127007486189710),(1184,1810632),(1185,136905372827879),(1194,2040033),(1220,129207314800838),(1230,563003285842837578),(1244,138554640253160),(1250,13893157009),(1259,238047958810646),(1269,8560329705974331457736),(1278,1139547611097555175),(1283,100949475365906288218857546),(1292,1044962122311319758),(1296,1139544862251368668),(1307,16980517099),(1311,1135044011470176487),(1325,1612416766616059942),(1337,113813011087375),(1354,139103053611165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398164 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b2031c0a10061 0xf2050c1f1019e 0x4ca01ec00b12aa 0xbbc03940a981b6) (w 0x2b60188073851e 0x4c3a940d9807a 0x141c2d7845d0e9e 0xc428b859f0b26)) (q (w 0x16bc05087ce827b 0x145c2cf85930a0e 0x902050c5190c7e 0x167c0cd80b5017a) (w 0x36c27781978aba 0x8f4308861f0286 0x4f40f880cf0142 0xc428b85190c7e))) (q (q (w 0x2c27f845d01b2 0x36c0cb40a1807a 0x1f3c29d877a827b 0x159c1388a7283f3) (w 0x183c3e0870111ba 0xbbc3e741fd8a32 0x10cc31a8796840f 0x9c44c4420b840e)) (q (w 0x59c0d88401084e 0x1464307874f041b 0x4740bf420f8062 0xf7a10fc19b0433) (w 0x8f4068821f08ca 0xb0420081fd041e 0x196406c803d0362 0x179a0fec0310a0e)))) (q (q (q (w 0x281c0e1820f88ea 0x1d4c3a281670b02 0x141c317874b0e9e 0x1b442ed85170b26) (w 0xc406c819b03fa 0x1f04017877a844b 0x8f40688218844f 0xc40fe8225044e)) (q (w 0xf405080d90336 0x1eea10cc5070cb2 0x89c11e8219068e 0x28401e81fd044a) (w 0x141c2d780d90336 0x12043cc41fd8062 0x89606c800b0433 0xecc08b80110e15))) (q (q (w 0x9436a87f1031a 0x59c403856700ee 0xf443ce853f0252 0x1c243d587c10e02) (w 0x145c2cf85930336 0x87c3d0401185ba 0x4411e80d102fa 0x36401e8281044a)) (q (w 0xc400585070cb2 0xeec1fb401183fa 0x1e4c3b882fd004b 0x3442ff821f0f76) (w 0x8ae2838659047a 0xbe3d0802f0ed9 0x4411282270456 0x28401e803103fa))))) (q (q (q (q (w 0x2c4aa80d90336 0xf631a87488023 0x28dc3a587590362 0x130a050c011081e) (w 0x7f63e080d982ce 0x1d54112c5170b3e 0x28dc05080310457 0x28628385af0022)) (q (w 0xf428c860f0419 0x1d2c3a787590062 0xbc2106c011146e 0x1dc25784cf08d6) (w 0x74c05c8691099a 0xc451b80610396 0x8343aa800b0022 0x28628385af0142))) (q (q (w 0x25434e80bb00ad 0x17bc05d89d680af 0x1d2205cc16f0d6a 0x4fe3a58759027e) (w 0x4a415688c905e1 0x66c16e874b027e 0xca4054861e82df 0x2a622c81d7047a)) (q (w 0x18444ce820f0a71 0xeec0cd831303e2 0x5bc11282810152 0xc42078a370362) (w 0xefa054c0110142 0x8f430f8517027a 0x89405486ef0f3e 0x28dc0d8816f03e2)))) (q (q (q (w 0x440508031081e 0x11ac07e84aa8153 0xbc40a684eb0802 0x6ec27e807702d6) (w 0x2a43208481085e 0x28408e802b0062 0x2c4aa800b0022 0x2a605d85f08143)) (q (w 0x2ee1e6878b0d69 0x2fc07380010add 0x13bc2dd822d017a 0xcaa000c5170aba) (w 0x3f63f880bf0332 0x1a417d85bd0f4d 0xc3c05582e500d6 0x1d3c3a2875904ee))) (q (q (w 0x141c2ff86df0e9a 0x2ae36886690bb6 0x141c2d7875503f9 0x1d2a0a6c5170b3e) (w 0xaf4156814d0156 0x2c42a80950012 0x442078a370142 0x8ac09c40ab8062)) (q (w 0x1eaa09cc5070b5e 0x2ac09c874b0eaa 0x4451b85070b5e 0x1941d940ab8062) (w 0x202415686e105d6 0x2413b80ed057a 0x1d3c06b87450cf6 0x66c015811d081e)))))) (q (q (q (q (q (w 0x70417388de8273 0x65c29c821d07ea 0x187c23780db08ea 0x184411e8143030e) (w 0x2415e82ad03fa 0x167c09c81f1019e 0x18fc36885db0a2e 0x7c094802b0a32)) (q (w 0xc42078a37024e 0x4e605580110142 0x2fc05e80e50bad 0x4fc08683bb056a) (w 0x1b7c3a287490eb2 0x36c0cb88d481cb 0x184411e81430c3e 0x12d407281f1044a))) (q (q (w 0x145c2cf81230272 0x146431f86d10cd2 0x28dc055819b0056 0x2ae00880a10062) (w 0x2ac3a580970985 0x25e01885170b3e 0x17a055c8550015 0x1d3c3a2875904ee)) (q (w 0x89a02fc74d0e96 0x141c2d7805f0eaa 0x25404b80a10062 0x5442d0405f8156) (w 0x17c24585ed046a 0x17e04b800b0022 0x2ae3a784fb0e89 0x10d427583750961)))) (q (q (q (w 0x4a42b684010cf6 0x1d2c3a787450156 0x2c28c860f0022 0xc404b805f0336) (w 0x5f401740118142 0x25c02f819b0022 0x2554050800b0062 0x18ac3a9400b8016)) (q (w 0x1e92008c0310eae 0x18ac02087cf006e 0xc40ed80110062 0x16bc06083668023) (w 0xc43158507062a 0x4601881db0022 0x4d407185d70e91 0x129c0e2874507ea))) (q (q (w 0x6a40d082150b02 0x2fc05e824b0536 0x18fc02682010882 0x1444313862f0b26) (w 0x141c28b85190442 0x75430281290246 0x1d343a9874b01ae 0x66c018800b0dbe)) (q (w 0x704185402f8022 0x36c2dd852104a6 0x130c06781410482 0x157431f80b5017a) (w 0x145c28c84ef0b3e 0xbc020c1f10336 0x60a017c0110062 0xbc008802b1082))))) (q (q (q (q (w 0x15740848408805f 0x17e11e85b90b3e 0x440188041005d 0xbc0208756805f) (w 0x21a008c0310022 0x2742a2402d805a 0x7343d587090876 0x106c3ec83530eaa)) (q (w 0x19342d784990062 0xbe005802d0a0e 0x20404bc6530da5 0x1f52040c5070b5e) (w 0xbc040809d8eaa 0x2c01685070b5e 0x72c0ca402d8022 0xc43ab87d90c52))) (q (q (w 0x722017c02d0022 0xd4c3aa87e30396 0x28dc3ea40818fb2 0x141c2d780810eaa) (w 0x44018802d005e 0xbe03d8290805b 0x1ee3ab8089010d 0x20605f81650439)) (q (w 0x44018804100f5 0x8dc05b4011805a 0x1f6410986fd039a 0xa7c313402d85de) (w 0xbbc01687a50a8a 0x1ee2c3800a805b 0x22642a80118022 0x190420181f103f5)))) (q (q (q (w 0xc404480950902 0x1c743a940a18022 0x38e0ea84a4816f 0x1e5c24080990421) (w 0x18bc014843501c6 0x5e408040998a0e 0x38e228842d0856 0x15407184750131)) (q (w 0x26604a800b0022 0x11bc22786f7103d 0x2640ab848f0052 0x44005803110aa) (w 0xbbc3cb40998142 0x22404a80b70346 0x28404c800b0062 0x146431f85070b5e))) (q (q (w 0x26635988fe8113 0x2c00889fd0111 0x2240be80108113 0x2de02080308143) (w 0x2554050874b0112 0x125c02a40898022 0x215408940558112 0x2c00880550c82)) (q (w 0x1e4160858880ab 0x32e06587748143 0x213430881cf0779 0x32c2cb87cf09b6) (w 0x141c2ff85af0f02 0x130428b859f0102 0x18fc0f884c5062e 0x12040f240e38a32))))))) (q (q (q (q (q (q (w 0x10407140e58022 0x100401880a101ca 0x15442a8095092e 0x250c050c0110112) (w 0x1fa071c00b0022 0xf940b680fb000a 0xaa444d81e3063a 0x250406e834b0542)) (q (w 0x2154071846b0756 0x2c04480110142 0x2e43d5400580aa 0x1fe1dd80ee80ab) (w 0x2243c0820b051d 0x284020816e8143 0x3a401240b98112 0x1043a587590e92))) (q (q (w 0x141c2ff80a1004b 0x1404480310172 0x22424080568143 0x15e0088855000a) (w 0x1fa06ec3bb10f9 0x2a435286a70d2a 0x2540f8848100aa 0x117416e885500ae)) (q (w 0x4400280890836 0x73402e40558016 0x15e3db87090176 0xde404a81a30225) (w 0x1e7428c863f00ae 0x2c3ac87ab0ef6 0x28400280890022 0x1d2a02ac0550062)))) (q (q (q (w 0x2c02a80eb007a 0x1605080050022 0xc400280410431 0x10cc10340058022) (w 0xa3c017815501e6 0x22401880b900f2 0x2c00881b7000a 0x14dc367402f800a)) (q (w 0xc42198665000e 0xbc20181f9047a 0x3f410e403d8112 0x17fc2cf81bf031a) (w 0xf3430886fd0f62 0x10cc06585070a2e 0x7e401e80950062 0x22420181f10136))) (q (q (w 0x2c00881b7005e 0xa84162402f800a 0x19ec404816d0dc2 0x35c094800901da) (w 0x4740ab874b0f32 0x1400880b70056 0x2e2004c00b005e 0x2c0088031036e)) (q (w 0x9201ec009000a 0x22401885070bfe 0x6dc01e8009005e 0x25540058011000a) (w 0x1b32002c07b0022 0x612004c6ad04c2 0x2104083400b826e 0xc2008c19b12aa))))) (q (q (q (q (w 0xbbc3e14025851e 0x13140ff8590805f 0x2f40e18357014e 0x59c46e8439017e) (w 0xe3c3a88753002e 0x164c3a6874f0d26 0x146431f860f0a2e 0x1ee200bc031000a)) (q (w 0x141c2d787c30026 0x1428b859f0b26 0x31409e40138062 0x4c0c7866b090e) (w 0x66c00b81f1019e 0x18fc28b859300c6 0x3da009c0310a32 0x5e0f8818f01b2))) (q (q (w 0x11405e84610249 0x17dc29084870d1a 0xc4c45f87150da2 0xf628c863f0336) (w 0x1f32022c1430189 0x15620d82ef005a 0x21c43cb813b09cd 0x22ca02bc39b06ca)) (q (w 0x6f202ec36b066e 0x1743cb82b30276 0xe1c3458007012a 0x1b3c01180570eea) (w 0x8d411d82ef0f4a 0x63c33585e501b6 0x145c2c98055005e 0x1560f886d10bee)))) (q (q (q (w 0xbbc11d80c10d9d 0x4c02a802f0bca 0x940f880050062 0x1561d287c8805f) (w 0x63c308871d0f9d 0x940f8802f00aa 0x1401885070b5e 0x119c2c0819e805f)) (q (w 0x92c053847b038a 0x110426c80bf017a 0x1b9c1a38411009a 0x18bc2d785190eae) (w 0x145c2c985070c9a 0x1d443a684a9120e 0x1563a581d5000a 0x1a3403a82b30e89))) (q (q (w 0x36c41c80ed0e92 0x120402a40578ea2 0x1d2c3cc81230252 0x1d4c008850f0336) (w 0x145c2c98045005e 0x5841d740118062 0x70c11b8239017a 0x179401dc03b090e)) (q (w 0xc082818f0cd6 0x146431f80cf0b26 0x145c2cf81f10102 0x1560ea819b000a) (w 0x18fc3ca81470079 0x205201ec19b0a32 0x63c33585e50076 0x75402a8863007a)))))) (q (q (q (q (q (w 0x18fc067811d0b26 0x167c0f880810a32 0xee0cd80050a2e 0xf6335813d090d) (w 0x7c4067803b0f86 0x4c20d80450022 0x146431f85170b26 0x4601780050062)) (q (w 0x10b41d980790291 0x19ec03b85fb02de 0x1e6406b8129065e 0xbc009839b0e96) (w 0x11dc0ea84a5086a 0x18bc3a880110eb2 0x1d4c00280310a0e 0x74416b837c8027))) (q (q (w 0x4c4aa87570676 0x1d640ea86b108ee 0x18bc3a687510ea6 0x11400885070cb2) (w 0xc400285170b26 0x141c2d789268027 0xf40098011000a 0x145c2c98045005e)) (q (w 0x18fc00981f1019e 0x4c11180310a32 0x145c2cf855d005e 0x81427a40118062) (w 0x4400285b102b6 0x85c04981188027 0x1f9c0c8850d0436 0x4542b385f90026)))) (q (q (q (w 0x1b7c206874f02ce 0x4a43a9803103aa 0x1d443a585170b3e 0x1c62017c025000a) (w 0x8d4287824b033a 0x18cc181837c8077 0x80401d875908ee 0x884288844109a6)) (q (w 0x1d3436f87570dce 0x48c3a9803103aa 0x1d443a585070c9a 0x4ca01dc025000a) (w 0x9c441c835f016a 0x5cc19789c50bf6 0x1b44334802f0076 0x1e6406b81290cf6))) (q (q (w 0x66c00280110e96 0x1d4c01881d5004a 0x10340098114805f 0x25543ab403b800a) (w 0x141c23b862f0eb6 0x1d443a7803b0eb2 0xbc3a98031000a 0xf642081688077)) (q (w 0x19c180845f05cd 0xea02ac38703ba 0x167c283864d007a 0xbc36886690a2e) (w 0xbc4aa80250336 0xd8431387c6804b 0xbc0ea80d4805f 0x1428b85930c56))))) (q (q (q (q (w 0xdc3e6402f8062 0x9d2017c02f0f4a 0x8d42c083eb08ea 0x14441a384d30372) (w 0x7541e780d50dce 0x18bc2d7850f0022 0x145c2c985070c9a 0x63c0cd86d10cd2)) (q (w 0xbc00180250062 0x94c3e94037800a 0x1ec43dd803b82fe 0x66c0018031006e) (w 0x145c2c9802f023a 0xc2017c005004a 0x940da87cd005a 0x2882016c02f0836))) (q (q (w 0xde03b8933152a 0x15f42bb815d0849 0x7da01ec5710ae6 0x63c22384670562) (w 0x18e05e838080bb 0x1274006825d102a 0x10fc1a0805d08f2 0x145c2c986270a22)) (q (w 0x6ba006c4a9120e 0x1b9c03e8511087e 0x1b4433485070c9a 0xfc2f585d280bb) (w 0x11a421f827f08f2 0x173c0ae843b1026 0x1743cf85570c16 0x241c36886690c9a)))) (q (q (q (w 0x5840ea88150952 0x164c0c781c302ca 0xd1c11c82370a2e 0xfaa02ec5070b5e) (w 0x141c31780af001a 0xadc280812a801b 0x1a4006879f007a 0x8dc11c805d00aa)) (q (w 0x20540b081650476 0x1140ea81c3068e 0x16bc0cd841b0a1e 0x145c2c985070c5e) (w 0x12a448386d10bb6 0x1e6a01ec003031e 0xfc085806d119a 0x15840ae8469055a))) (q (q (w 0x8e42ab854f0c16 0x15638287b5046e 0x20540b08165068e 0x1ea40ea81c30252) (w 0xc40c7803d0162 0x12a42d78593120e 0x106c01285070a2e 0xb40018011005e)) (q (w 0x9cc1ac403d800a 0x7a434c85990612 0x94c0e6816303ce 0x145c2ae86270336) (w 0x153c03184ee80cf 0x8dc11c8063856e 0x884035806902c2 0x1dd403383850bf2)))))))) (q (q (q (q (q (q (q (w 0x144433484d3006e 0x1a2c01886d10f06 0x1e942f187cd0252 0xc01e86fd0f62) (w 0x94002802d0336 0xb6008802f0836 0x204c23a80490bd9 0x12a448382ef0f86)) (q (w 0x4c2008011004a 0xbe0028031005a 0x5140f481a704a9 0xb542f6823502c6) (w 0x1574483881308ea 0x145c25484550b5e 0xbc001818f0a0e 0xb400984010062))) (q (q (w 0x9400880050a1e 0x1f02016c0ad0027 0x13c28a81d50ca2 0x1f3c0c487cc805f) (w 0xfb2017c025005e 0x47401787a50fbe 0x141c317802d0336 0xbe00280130062)) (q (w 0x754328800d00b9 0x164c022819b009e 0xbc20d81230a2e 0x4c00280030062) (w 0x360168011004a 0x6c096829d0621 0x15240f784d50b32 0x10440e681cf0cfe)))) (q (q (q (w 0x8f408786110dce 0x1ec43e787cd0ca2 0x19a40c7819b001a 0x1142ae864d0da2) (w 0xc283802f0836 0x145c2c98025005a 0x3601880050026 0xbe3d280470f55)) (q (w 0x4c0128031001a 0x13840f48000801b 0x8a41fa83bb0c66 0x344091810308ee) (w 0x66c2838659047a 0x45c05a80268003 0x1d438580390096 0x9e03283b305ba))) (q (q (w 0xadc11b81ad09dd 0x1604034847b04f6 0x5943e080270ef6 0x70c08287d302c2) (w 0x1f3c38083d10daa 0x18bc001818f0f6e 0x164c022855d0a0e 0x4c018819b0a2e)) (q (w 0x48c0948005004a 0x9e0168127003e 0x2d401bc1650435 0x178401c804b04f6) (w 0x178c06d80231012 0x34449681cd039e 0x8f432880010cfe 0x474093801f004e))))) (q (q (q (q (w 0x141c32c8003031e 0xc428b855d0b3e 0x44012800d09fe 0xbc01680050026) (w 0x601280130062 0xbbc49680a50d9d 0x16bc109823b04b6 0xc400080250a0e)) (q (w 0x1b32006c03100e6 0x232009c6890242 0x8d403284d3057e 0xd1c15488150a22) (w 0x2941c680b10012 0x16bc015811d0a16 0x75428b85930a0e 0x3040ac40238a0a))) (q (q (w 0x4401280231082 0xc4002800d0002 0x34000811d00a2 0x1abc08f86ce8047) (w 0x238a013c50b014a 0x401180271082 0x2441194001801a 0xfc15b826309de)) (q (w 0x153c305815d08aa 0x70c00a81610aae 0x1edc3f387d3102a 0x102449382370472) (w 0x9400881d5068e 0x164c02285070b5e 0xc400280010a2e 0x9e05f80368047)))) (q (q (q (w 0x15f40ae801b056e 0x19fc0e681cf09e2 0x1944087861102fe 0x1f3c3e18783047a) (w 0x9400880230f62 0x1142ae859f023a 0x66c00085170b26 0x60188005001a)) (q (w 0x2712006c4890859 0x23a008c4b1003a 0x72c1e9401d87ae 0x9600080238fb2) (w 0x9ea008c0770021 0x19dc03584f1046e 0x443f887790702 0x1ed4003812f012a))) (q (q (w 0x72c3df88fd0e0a 0x74c34781cf039a 0x23f431d8097005b 0x1dfc3e3875701aa) (w 0x164c28385af0062 0x9428b855d0b3e 0x1a3a017c001000a 0x8201bc0070c52)) (q (w 0x57c05a811b00ee 0x130c46a868f0fba 0xdc28b859f0c52 0x1d5c1cd866b01b6) (w 0x1401280310f8e 0x20a010c0f9005e 0x18411a81cb05c6 0xbc00080210426)))))) (q (q (q (q (q (w 0x8435186d28043 0x19ea010c0250eae 0x4a446e80ab0c96 0x1043a5874f0d26) (w 0x17e2012c0050336 0x2fc0fa80a7039a 0x85c10d81ff0126 0x1b9c0b38511087a)) (q (w 0x1b7c3a6874b0e9e 0x145c2cf85070c9a 0xf7c342817e805f 0x8840e581d30022) (w 0xde0cd802b023a 0xa9414380710b91 0x1944e2826f0766 0x20543c583df0d56))) (q (q (w 0x94c16c83cf0fa6 0x164c08e8037046a 0x94017818f0a2e 0x66c00085190c1e) (w 0xc400280210006 0x5fc03387708073 0x19340cd811d00fa 0x17940a282210a0e)) (q (w 0x584031403d8006 0x1dc401fc01500d2 0x20542fc86f50f5a 0x94c11c82370fa6) (w 0x145c2c9819b007a 0x225201ec003031e 0xe4022c2530fa6 0x94017803d006e)))) (q (q (q (w 0x146433485930c1e 0x424c86d10a2e 0x1401080030336 0x115c014402f8062) (w 0x2024099817b052a 0xe6c0268057016a 0x22a01bc001000a 0xe6000844d003a)) (q (w 0xc9c01ec63108c5 0x27ac13784750802 0x1417184ad152a 0x11e01c87450002) (w 0xf5c23a84010079 0x196c126800f0052 0x1d14023837503c2 0x19ec21a80370072))) (q (q (w 0x1e6406b81290dce 0x66c015811d0e96 0x1b442fb85190006 0x12a448385070c9a) (w 0x8401780050002 0x204c0f380c2806f 0x148c11a84750bca 0x134c20840398a4e)) (q (w 0xd6201ec01d0072 0x1a642cc8309053a 0x11e283864d0dce 0x7a402380670ed9) (w 0x17940e6814503ce 0x11e001819b0442 0x57c225800d122d 0x94c16c85f904de))))) (q (q (q (q (w 0x126401e8047046a 0x12a448385070c9a 0x36001818f0836 0x11d425584350875) (w 0x1dc17882ad08ce 0x12a448385070c9a 0x106c24c8046807b 0x1b2435b803e808f)) (q (w 0x8ec11b88150bf2 0x14cc02382530472 0x104006854d007a 0x66c0178037031e) (w 0x164c36886690006 0x1401080010a2e 0xb431d400d8062 0x167c2c980d511fa))) (q (q (w 0x1d5c00085170aba 0x232a016c0050efe 0x7600e844d0cb6 0x2a54137840b0071) (w 0x1640d5402f85c6 0x3c13d825108ea 0x58432d8055049a 0x232c032801500d2)) (q (w 0x72c0f088150bf2 0x10400e8779005e 0x4a400f802d0836 0x1dfc24d80b1024e) (w 0x343ab87b50f52 0x146c2c9855d120e 0x8400185170952 0xc400080d3000a)))) (q (q (q (w 0x27c0058094801b 0x143c3a780df0cf6 0xada007c00d0062 0x2540bb806b00d2) (w 0x142c0088493042e 0x63c0b3800b026e 0x1b3444a86c90ce6 0x18a400786530032)) (q (w 0x167c28385af0426 0x73c0e681cb0a2e 0x4002800d0fb2 0xc6c33d400b8062) (w 0x6418d8672801f 0x72c005800f0ca6 0x141c3ec86290b5e 0x2e000800d0062))) (q (q (w 0x84c11d80c10da5 0x2e0058757001a 0xc43a788410221 0x145c2cf800b0336) (w 0x8d40ef400f801a 0xf7428884d30a4e 0x4c2858008802b 0x59c1e180c68013)) (q (w 0x1142f2867f1132 0xc400780150012 0x16bc005811d10c6 0x145c2cf85930a0e) (w 0x3e0008005001a 0x210442380350d39 0x48406f401387ba 0x143c00986bf023e))))))) (q (q (q (q (q (q (w 0x210401c81b28027 0x56254890707ba 0x204c4218475122d 0x100400a80090072) (w 0x144421a84d31432 0x3c02083a70c4e 0x141c25485af120e 0xac08e80050062)) (q (w 0x4006800b0026 0x26006800b019a 0x6940e781eb0495 0x167c1098061042e) (w 0x734403400b8a2e 0x90c07f400d8316 0x1a4c10980610016 0x13fc28780010932))) (q (q (w 0x183c0b3874d0dbe 0x145c2c9800d0a32 0x143a8874f0012 0x56c35982088017) (w 0x14206800b0b62 0x16c030400b8012 0x1d2c018800b001f 0xb32005c0090002)) (q (w 0x4bc025810b0022 0x14840708793000e 0x8dc0e581bf0a92 0x59405a86870d96) (w 0x84c030814102ce 0x130c46a86290ca6 0x145c2cf85070b5e 0x146431f81f1019e)))) (q (q (q (w 0x1400580010062 0x24002840d0302 0x1e0048001001e 0x400480050325) (w 0x244aa80068017 0x183c0128030800f 0x4a007c0070a32 0x3e003800f016e)) (q (w 0x56c101838b0411 0x14206800f0b62 0x2c003802b0012 0x2c4aa81728017) (w 0x1f22003c009000e 0x2004c01700be 0x1c28c860f029e 0xc40048031000a))) (q (q (w 0x1400385170b3e 0x1d640a987568013 0x73c2a1400b800e 0x18410b821b048a) (w 0x167c28385af04ae 0x296c4dc400f8a2e 0x3a009c2f304e2 0x1d640188167001a)) (q (w 0x1b7c3a687510e9e 0x1c28b85930012 0x1ac0f9400f800a 0x167c009877b0cee) (w 0x1edc00085190c1e 0x1f4c0e7800d02ce 0x145c2c9800f0f92 0x1f9c3e0849300ca))))) (q (q (q (q (w 0x1d540188005000e 0x3600785070b5e 0x146430780770025 0x1d3c0008005000e) (w 0x1d140a5856c801f 0x59c094867b001e 0x4018874f0e96 0x66c00385190c1e)) (q (w 0x1f02007c00d000a 0x66c08e87b70076 0x115419e80e68027 0x57409180110036) (w 0x15f42b587a10d0e 0x5140f784f1043e 0x43c33f81cb03a6 0x8f406886510c22))) (q (q (w 0x3c018818f0026 0x196400480010006 0x145c2ae85930a0e 0xac08e8005000e) (w 0x2c0184009801a 0x1f2411e817e8017 0x344042400f8f5e 0x59c0078013047a)) (q (w 0x19640f6819b023a 0x47428b85930a0e 0x1400380010016 0x25540188009001a) (w 0x8c3ab40098012 0x20b4098400b8002 0x1eac11c82370876 0x1d5412b87d90e12)))) (q (q (q (w 0x2420d80010932 0x141c32685ff0b5e 0x16bc005809d000e 0x1ef2005c0070a0e) (w 0xf1c12b800d8eee 0x141c2d780090016 0x2e00280070002 0x58431381750bf1)) (q (w 0x170c14e86ea801f 0x4e0e685490b32 0x197a00ac6630665 0x173414f801502c2) (w 0x3b400982210a26 0x145c2cf85930722 0x137c37386d10cd2 0x141c326841109ba))) (q (q (w 0x17ac17f81168027 0x100405f80bd05a2 0xa410d81c70322 0x540b88161001e) (w 0x1fe414f85410442 0x137c26e80130e92 0x1b9c0438411086a 0x1d643a580d70252)) (q (w 0x106c24c86df0e9a 0x164c283864d0012 0x1b4433485170b3e 0x1c00084a9120e) (w 0xc018819b023a 0x2082009c00b000a 0x7342a0855704ce 0x562f2822103d2)))))) (q (q (q (q (q (w 0x1924221826709c5 0x8e411b85570c32 0x1b9c208800f002a 0x193438487b70f56) (w 0x9ea007c18f0a0e 0x560ae801b004e 0x3440a285570c16 0x43c0e681cf0cfe)) (q (w 0x3c328823d0c22 0x1264009818f0082 0x141c32c80090836 0x428b855d0b3e) (w 0xc018819b000e 0x52007c00b000a 0x7340e7867f0afa 0x8f4087804109e2))) (q (q (w 0x1f54382877f0ca2 0xc00787570f6a 0x15742cf80090836 0x66c00280070a2e) (w 0x882001c0310016 0xf1c08e81d9001a 0x2c00380050006 0x1451f80010012)) (q (w 0x60008009000e 0x401982ef0e75 0x167439f40038062 0xcc00080030a0e) (w 0x6d439d40058002 0x407840078002 0x4bc07a86bc8013 0x19e4257801108ea)))) (q (q (q (w 0xf3432c81cb03a6 0x1904398400b8a0e 0x2a006c74101ba 0x28dc3a0800d10aa) (w 0x439480050062 0x95c23a84e4801b 0x2cc4a084f30192 0x3c40c08401081a)) (q (w 0x1ce430b8729000a 0x1cc2007c0310002 0x1d0407880530086 0x4451f800a8023) (w 0x1ccc006800f0e82 0x1c01880010e52 0x25540024007800a 0x1e0008033000e))) (q (q (w 0x1cdc3a0827700dd 0x1cb401985870146 0x14c04a8391000e 0xc00480050002) (w 0xff41eb80388017 0x146c1d286210e82 0xc400587390066 0x1ccc3948009000a)) (q (w 0x11fc411400b8002 0x1d0424580990c46 0x401984990c6a 0x1cc400280090006) (w 0x8140ad40038002 0x11d420085b10bda 0x18d41b184550e82 0xacc0198009000a))))) (q (w 0x4003872d0e72 0x1cc401880030c2e 0xe00087330016 0xc35e80330d51) (w 0x289550002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h28 h32 h55 h59 h61 h79 h95 h97 h102 h104 h108 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398164 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1306 18),Z2488,Z3760⟩,⟨Z380,Z1770,Z2767,Z3908⟩,⟨Z706,Z2021,(R (R Z3092 u44 44) u59 59),Z4011⟩,⟨(R u82 Z1009 82),(R u108 Z2266 108),Z3498,Z4116⟩⟩,⟨⟨(R u65 Z126 65),Z1440,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨(R u65 Z447 65),(R u108 (R u98 Z1827 98) 108),Z2878,Z3928⟩,⟨(R u32 Z791 32),Z2091,Z3223,(R Z4030 u87 87)⟩,⟨(R u18 Z1081 18),(R Z2300 u61 61),Z3589,Z4135⟩⟩,⟨⟨(R u1 Z211 1),Z1510,Z2665,Z3840⟩,⟨(R Z534 u15 15),Z1892,(R (R Z2934 u59 59) u61 61),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2134 34),(R u63 Z3272 63),(R Z4049 u91 91)⟩,⟨Z1141,Z2341,Z3635,Z4157⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u34 (R u1 Z1668 1) 34),Z2719,Z3879⟩,⟨Z637,Z1962,Z2989,(R Z3986 u93 93)⟩,⟨Z922,(R Z2196 u59 59),Z3382,Z4085⟩,⟨Z1227,(R Z2376 u102 102),Z3704,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),Z2513,Z3773⟩,⟨(R Z401 u104 104),Z1780,Z2779,Z3913⟩,⟨Z721,Z2064,(R u108 Z3111 108),Z4015⟩,⟨Z1025,(R u108 Z2270 108),Z3536,Z4121⟩⟩,⟨⟨(R u65 Z130 65),Z1455,Z2623,Z3813⟩,⟨Z455,(R u108 (R u98 Z1840 98) 108),(R Z2884 u55 55),Z3932⟩,⟨(R u32 Z797 32),Z2097,(R (R Z3227 u125 125) u128 128),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 Z1094 18),Z2320,Z3596,Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R u32 Z1516 32),Z2678,Z3849⟩,⟨(R u79 Z545 79),(R (R Z1899 u97 97) u102 102),(R (R Z2959 u123 123) u125 125),Z3953⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2152 98),Z3318,(R Z4055 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2345,Z3642,Z4161⟩⟩,⟨⟨Z316,(R u34 Z1723 34),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u79 Z645 79),(R Z1983 u55 55),Z2994,Z3996⟩,⟨Z936,(R (R Z2222 u111 111) u123 123),Z3428,Z4103⟩,⟨Z1236,(R u63 Z2388 63),Z3719,Z1236⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1332 82),(R (R Z2539 u97 97) u114 114),Z3789⟩,⟨(R u1 Z417 1),Z1791,Z2794,Z3917⟩,⟨(R u95 (R u79 Z756 79) 95),Z2074,Z3194,(R Z4020 u87 87)⟩,⟨Z1039,Z2276,Z3542,Z4125⟩⟩,⟨⟨Z174,(R (R Z1471 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),Z3828⟩,⟨Z497,Z1855,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3937⟩,⟨(R u79 Z807 79),Z2106,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4040 u91 91)⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3615,Z4145⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1548 u93 93) u96 96),Z2682,Z3860⟩,⟨Z593,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3958⟩,⟨(R u18 Z891 18),(R u98 Z2160 98),Z3324,(R Z4060 u93 93)⟩,⟨Z1189,Z2359,Z3661,Z4165⟩⟩,⟨⟨Z330,Z1746,(R (R Z2750 u119 119) u125 125),Z3895⟩,⟨Z653,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3001,Z4000⟩,⟨Z970,(R u108 Z2254 108),Z3469,Z4108⟩,⟨Z1248,(R u63 Z2399 63),Z3733,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3800⟩,⟨(R u1 Z424 1),(R Z1796 u97 97),Z2859,(R Z3922 u87 87)⟩,⟨(R u95 (R u79 Z767 79) 95),Z2083,(R Z3200 u61 61),(R Z4025 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),Z2291,Z3574,Z4130⟩⟩,⟨⟨Z194,(R u32 Z1502 32),Z2654,Z3832⟩,⟨Z516,Z1872,Z2921,Z3942⟩,⟨Z814,(R Z2115 u97 97),(R u63 (R u32 Z3268 32) 63),(R Z4045 u91 91)⟩,⟨(R u82 Z1119 82),Z2331,Z3619,Z4153⟩⟩,⟨⟨Z247,(R u32 (R Z1630 u31 31) 32),(R Z2697 u114 114),Z3873⟩,⟨Z612,(R u34 Z1917 34),Z2969,(R Z3982 u87 87)⟩,⟨(R u82 Z907 82),(R (R Z2191 u44 44) u59 59),Z3333,(R Z4064 u93 93)⟩,⟨(R u32 Z1197 32),Z2367,Z3684,(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z341 79),Z1764,Z2756,(R Z3901 u91 91)⟩,⟨Z671,Z2014,(R Z3013 u114 114),Z4007⟩,⟨(R u82 Z998 82),(R u108 Z2259 108),Z3491,Z4112⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z2458 u44 44),Z3745,(R (R Z1282 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),Z2499,Z3762⟩,⟨Z382,Z1777,Z2768,Z3909⟩,⟨Z718,Z2025,(R (R Z3093 u28 28) u59 59),Z4012⟩,⟨(R u82 Z1011 82),(R u108 Z2267 108),Z3521,Z4118⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1442 u91 91) u96 96),(R (R Z2616 u55 55) u59 59),Z3808⟩,⟨(R u65 Z449 65),(R u98 Z1828 98),(R Z2880 u55 55),Z3929⟩,⟨(R u32 Z793 32),Z2093,(R (R Z3224 u125 125) u128 128),(R Z4031 u87 87)⟩,⟨(R u18 Z1083 18),(R Z2302 u61 61),Z3591,Z4136⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1512 32),Z2670,Z3841⟩,⟨(R u79 Z539 79),Z1893,(R (R Z2935 u59 59) u61 61),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 (R u98 Z2145 98) 108),(R u63 (R u32 Z3273 32) 63),(R Z4051 u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2342,Z3637,Z4158⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z638,Z1973,Z2990,Z3993⟩,⟨Z926,(R u108 Z2198 108),Z3384,Z4091⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z2377 u102 102),Z3706,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1325 82),Z2525,Z3774⟩,⟨(R Z403 u104 104),Z1781,Z2781,Z3914⟩,⟨Z722,Z2065,(R u108 Z3113 108),Z4016⟩,⟨Z1027,(R u108 Z2271 108),Z3538,Z4122⟩⟩,⟨⟨Z139,Z1464,(R (R Z2641 u119 119) u123 123),Z3817⟩,⟨Z486,(R u98 Z1841 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3934⟩,⟨(R Z799 u15 15),Z2100,(R Z3228 u125 125),(R Z4036 u91 91)⟩,⟨Z1100,(R (R Z2323 u111 111) u125 125),Z3602,Z4140⟩⟩,⟨⟨(R u65 Z231 65),Z1525,Z2679,Z3854⟩,⟨(R u79 Z551 79),(R (R Z1900 u97 97) u102 102),(R (R Z2960 u123 123) u125 125),Z3955⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z2154 98) 108),Z3319,(R Z4056 u93 93)⟩,⟨Z1182,Z2354,Z3644,Z4162⟩⟩,⟨⟨Z319,(R u34 (R Z1729 u2 2) 34),Z2732,Z3884⟩,⟨(R u79 Z646 79),(R Z1984 u55 55),Z2995,Z3997⟩,⟨Z940,(R u108 Z2250 108),Z3441,Z4104⟩,⟨Z1239,(R u63 Z2390 63),Z3721,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1334 82),(R u34 (R u18 Z2551 18) 34),Z3792⟩,⟨(R u1 Z420 1),Z1792,(R (R Z2802 u102 102) u114 114),Z3918⟩,⟨(R u95 (R u79 Z758 79) 95),Z2076,Z3196,(R Z4022 u87 87)⟩,⟨Z1043,Z2281,Z3543,Z4127⟩⟩,⟨⟨Z184,(R (R Z1473 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),Z3829⟩,⟨(R Z509 u66 66),Z1866,(R (R Z2911 u104 104) u128 128),Z3938⟩,⟨(R u79 Z808 79),Z2109,(R u63 Z3265 63),(R Z4041 u91 91)⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3616,Z4147⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1620 32),Z2690,Z3861⟩,⟨(R u108 Z600 108),(R u34 Z1910 34),Z2965,Z3959⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3325,(R Z4061 u93 93)⟩,⟨(R u32 Z1190 32),Z2361,Z3665,Z4166⟩⟩,⟨⟨(R u79 Z331 79),Z1751,(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R u79 Z657 79),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3003,Z4003⟩,⟨(R u18 Z971 18),(R u108 Z2255 108),Z3471,Z4109⟩,⟨Z1251,Z2435,Z3735,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2594,Z3801⟩,⟨(R u65 Z441 65),Z1799,Z2871,(R Z3923 u91 91)⟩,⟨(R (R u79 Z772 79) u111 111),Z2086,(R Z3201 u61 61),(R Z4026 u87 87)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2294,Z3575,Z4131⟩⟩,⟨⟨(R u1 Z205 1),(R u32 Z1503 32),Z2655,Z3833⟩,⟨Z522,Z1874,Z2922,(R Z3943 u87 87)⟩,⟨Z818,Z2117,(R u63 Z3269 63),(R Z4046 u91 91)⟩,⟨(R u82 Z1120 82),Z2332,Z3620,Z4154⟩⟩,⟨⟨Z275,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R Z2699 u114 114),Z3874⟩,⟨Z618,(R u34 Z1922 34),Z2972,(R Z3983 u91 91)⟩,⟨(R u82 Z910 82),(R (R Z2193 u44 44) u59 59),Z3335,Z4079⟩,⟨(R u32 Z1200 32),Z2368,Z3686,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1765,Z2757,(R Z3902 u93 93)⟩,⟨Z701,Z2016,(R Z3015 u114 114),Z4008⟩,⟨(R u82 Z1000 82),(R u108 Z2261 108),Z3493,Z4113⟩,⟨(R (R Z1283 u91 91) u93 93),Z2459,Z3749,(R (R Z1283 u91 91) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),Z2511,Z3763⟩,⟨Z385,Z1778,Z2776,Z3910⟩,⟨Z719,Z2028,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4013⟩,⟨(R u82 Z1012 82),(R u108 Z2268 108),Z3524,Z4119⟩⟩,⟨⟨(R u65 Z128 65),Z1452,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u65 Z450 65),(R u98 Z1829 98),(R Z2881 u55 55),Z3930⟩,⟨(R u32 Z794 32),Z2094,(R (R Z3225 u125 125) u128 128),(R Z4032 u87 87)⟩,⟨(R u18 Z1087 18),Z2307,Z3593,Z4137⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1513 32),Z2671,Z3847⟩,⟨Z542,Z1894,(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),(R u63 (R u32 Z3274 32) 63),(R Z4053 u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2343,Z3639,Z4159⟩⟩,⟨⟨Z300,(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R Z639 u15 15),(R Z1979 u55 55),Z2991,Z3994⟩,⟨Z934,(R u108 Z2205 108),Z3397,Z4093⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z2381 u102 102),Z3716,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1329 82),(R (R Z2537 u97 97) u114 114),Z3784⟩,⟨(R Z404 u104 104),Z1789,Z2783,Z3915⟩,⟨Z723,Z2067,(R (R Z3119 u123 123) u128 128),(R (R Z4017 u87 87) u91 91)⟩,⟨Z1037,(R u108 Z2273 108),Z3539,Z4123⟩⟩,⟨⟨Z172,(R (R Z1469 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3823⟩,⟨Z491,Z1852,(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨(R u79 Z804 79),Z2102,(R Z3229 u128 128),(R Z4038 u91 91)⟩,⟨(R u82 Z1103 82),(R Z2324 u111 111),Z3613,Z4141⟩⟩,⟨⟨(R u65 Z232 65),Z1545,Z2680,Z3858⟩,⟨(R u79 Z556 79),(R (R Z1901 u97 97) u102 102),(R (R Z2961 u123 123) u125 125),Z3956⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R u98 Z2157 98) 108),Z3321,(R Z4057 u93 93)⟩,⟨(R u32 Z1184 32),Z2356,Z3649,Z4163⟩⟩,⟨⟨(R Z322 u15 15),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u79 Z648 79),Z1997,Z2997,Z3998⟩,⟨(R (R Z964 u87 87) u91 91),(R u108 Z2252 108),Z3445,Z4105⟩,⟨Z1245,(R u63 Z2394 63),Z3722,Z1245⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1355,(R u34 (R u18 Z2557 18) 34),Z3794⟩,⟨(R u1 Z421 1),(R Z1794 u97 97),(R (R Z2804 u102 102) u114 114),Z3920⟩,⟨(R u95 (R u79 Z762 79) 95),Z2077,(R Z3198 u61 61),(R Z4023 u87 87)⟩,⟨Z1044,Z2283,Z3559,Z4128⟩⟩,⟨⟨Z185,Z1500,Z2647,Z3830⟩,⟨Z512,Z1867,Z2912,Z3939⟩,⟨(R u79 Z810 79),(R Z2112 u97 97),(R u63 Z3266 63),(R Z4042 u91 91)⟩,⟨(R u82 Z1114 82),Z2329,Z3617,Z4149⟩⟩,⟨⟨(R u65 Z239 65),(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2691,Z3866⟩,⟨(R u108 Z601 108),(R u34 Z1911 34),Z2966,Z3960⟩,⟨(R u82 Z902 82),Z2183,Z3327,(R Z4062 u93 93)⟩,⟨(R u32 Z1191 32),Z2362,Z3670,Z4167⟩⟩,⟨⟨Z333,Z1754,Z2753,Z3899⟩,⟨(R u79 Z659 79),(R (R Z2010 u111 111) u119 119),Z3004,Z4005⟩,⟨(R u18 Z983 18),(R u108 Z2257 108),Z3488,Z4110⟩,⟨Z1260,Z2450,Z3737,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1367 u31 31) u59 59),Z2597,Z3803⟩,⟨(R u65 Z443 65),(R u34 Z1802 34),Z2872,(R Z3924 u93 93)⟩,⟨Z777,Z2088,Z3220,(R Z4028 u87 87)⟩,⟨Z1076,(R Z2297 u61 61),Z3577,Z4132⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1504 32),Z2656,Z3835⟩,⟨Z528,Z1875,Z2932,(R Z3944 u91 91)⟩,⟨Z821,(R u34 Z2122 34),(R u63 Z3270 63),(R Z4047 u91 91)⟩,⟨(R u82 Z1121 82),Z2333,Z3632,Z4155⟩⟩,⟨⟨Z276,(R u34 (R u1 Z1663 1) 34),Z2700,Z3875⟩,⟨Z626,Z1958,Z2977,(R Z3984 u91 91)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2194 u44 44) u59 59),Z3339,Z4081⟩,⟨(R u32 Z1202 32),Z2371,Z3697,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z349 u87 87),Z1766,Z2762,Z3906⟩,⟨Z702,Z2019,(R Z3017 u114 114),Z4009⟩,⟨(R u82 Z1007 82),(R u108 Z2262 108),Z3495,Z4114⟩,⟨(R u18 Z1293 18),(R Z2460 u44 44),Z3756,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),Z2512,Z3765⟩,⟨Z400,Z1779,Z2778,Z3912⟩,⟨Z720,Z2031,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4014⟩,⟨Z1023,(R u108 Z2269 108),Z3531,Z4120⟩⟩,⟨⟨(R u65 Z129 65),Z1453,(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u65 Z452 65),(R u108 (R u98 Z1839 98) 108),(R Z2883 u55 55),Z3931⟩,⟨(R u32 Z796 32),Z2096,(R (R Z3226 u125 125) u128 128),(R Z4033 u87 87)⟩,⟨(R u18 Z1089 18),Z2309,Z3594,Z4138⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1515 32),Z2673,Z3848⟩,⟨(R u79 Z543 79),Z1898,Z2946,Z3952⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3317,(R Z4054 u93 93)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2344,Z3641,Z4160⟩⟩,⟨⟨Z310,(R u34 Z1720 34),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R Z640 u15 15),(R Z1982 u55 55),Z2992,Z3995⟩,⟨Z935,Z2211,Z3422,Z4097⟩,⟨Z1235,(R u63 Z2385 63),Z3718,Z1235⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1331 82),(R (R Z2538 u97 97) u114 114),Z3787⟩,⟨Z406,Z1790,Z2788,Z3916⟩,⟨(R u95 (R u79 Z753 79) 95),Z2070,Z3177,(R (R Z4018 u87 87) u93 93)⟩,⟨Z1038,(R u108 Z2275 108),Z3540,Z4124⟩⟩,⟨⟨Z173,(R (R Z1470 u31 31) u61 61),(R Z2643 u119 119),Z3826⟩,⟨Z492,Z1854,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3936⟩,⟨(R u79 Z805 79),Z2103,(R u63 Z3235 63),(R Z4039 u91 91)⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),Z3614,Z4143⟩⟩,⟨⟨(R u65 Z233 65),Z1546,Z2681,Z3859⟩,⟨(R Z562 u91 91),(R (R Z1903 u97 97) u102 102),(R Z2963 u125 125),Z3957⟩,⟨(R u82 (R u65 Z866 65) 82),(R u108 (R u98 Z2158 98) 108),Z3323,(R Z4059 u93 93)⟩,⟨(R u32 Z1187 32),Z2358,Z3651,Z4164⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z651,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2998,Z3999⟩,⟨(R (R Z965 u87 87) u91 91),(R u108 Z2253 108),Z3446,Z4106⟩,⟨Z1247,(R u63 Z2396 63),Z3724,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3799⟩,⟨(R u1 Z423 1),(R Z1795 u97 97),(R (R Z2805 u102 102) u114 114),Z3921⟩,⟨(R u95 (R u79 Z764 79) 95),Z2080,(R Z3199 u61 61),(R Z4024 u87 87)⟩,⟨Z1048,Z2285,Z3572,Z4129⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1501 32),Z2652,Z3831⟩,⟨Z515,Z1868,Z2920,Z3941⟩,⟨(R u79 Z812 79),(R Z2114 u97 97),(R u63 Z3267 63),(R Z4044 u91 91)⟩,⟨(R u82 Z1115 82),Z2330,Z3618,Z4151⟩⟩,⟨⟨Z244,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z2692,Z3868⟩,⟨(R u108 Z607 108),(R u34 Z1916 34),Z2968,(R Z3981 u87 87)⟩,⟨(R u82 Z906 82),Z2185,Z3328,(R Z4063 u93 93)⟩,⟨Z1192,Z2365,Z3680,Z1192⟩⟩,⟨⟨(R u79 Z335 79),Z1763,Z2755,(R Z3900 u87 87)⟩,⟨(R Z669 u93 93),Z2013,Z3010,Z4006⟩,⟨(R u82 Z997 82),(R u108 Z2258 108),Z3489,Z4111⟩,⟨Z1271,(R Z2456 u44 44),Z3739,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1436,Z2604,Z3805⟩,⟨(R u65 Z446 65),(R u34 Z1811 34),Z2875,Z3926⟩,⟨(R u32 Z789 32),Z2089,Z3222,(R Z4029 u87 87)⟩,⟨(R u18 Z1077 18),(R Z2299 u61 61),Z3579,Z4133⟩⟩,⟨⟨(R u1 Z207 1),Z1507,Z2664,Z3837⟩,⟨Z532,Z1877,(R (R Z2933 u59 59) u61 61),(R Z3945 u93 93)⟩,⟨Z830,(R u34 Z2125 34),(R u63 (R u32 Z3271 32) 63),(R Z4048 u91 91)⟩,⟨Z1130,Z2339,Z3633,Z4156⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1666 1) 34),Z2710,Z3876⟩,⟨Z628,Z1959,Z2978,(R Z3985 u93 93)⟩,⟨Z917,(R (R Z2195 u44 44) u59 59),Z3341,Z4083⟩,⟨Z1224,Z2374,Z3703,Z1224⟩⟩,⟨⟨Z377,Z1769,Z2763,Z3907⟩,⟨Z705,Z2020,Z3071,Z4010⟩,⟨(R u82 Z1008 82),(R u108 Z2265 108),Z3496,Z4115⟩,⟨(R u18 Z1297 18),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3758,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
