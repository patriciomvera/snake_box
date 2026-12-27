import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1761367) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1044962122311188646) (lf 1318945) (lf 1318945)) (node (lf 132504104607919) (lf 3318163) (lf 132504104607919) (lf 132504104607919)) (node (lf 811075) (lf 105565599039546) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 66526963769431) (lf 13624270987) (lf 13624270987)) (node (lf 106113677893777) (lf 129207784521898) (lf 106113677893777) (lf 106113677893777)) (node (lf 828762948696850582) (lf 123155503644696) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8486430125394151096454) (lf 131954281152576) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 114909770817679) (lf 1810525) (lf 114909770817679) (lf 114909770817679)) (node (lf 127005875298439) (lf 63779392733234) (lf 127005875298439) (lf 127005875298439)) (node (lf 16711688377) (lf 15033171998) (lf 16711688377) (lf 16711688377)) (lf 14832771277)) (node (node (lf 118209782145159) (lf 15101304993) (lf 118209782145159) (lf 118209782145159)) (node (lf 102266259726474) (lf 66528238960696) (lf 102266259726474) (lf 102266259726474)) (node (lf 532535) (lf 11677769774) (lf 532535) (lf 532535)) (lf 132506252353741))) (node (node (node (lf 1597579) (lf 47834259308566) (lf 1597579) (lf 1597579)) (node (lf 35736342749209) (lf 66528037642343) (lf 35736342749209) (lf 35736342749209)) (node (lf 132504104607889) (lf 95667175669776) (lf 132504104607889) (lf 132504104607889)) (node (lf 1859779) (lf 12482986042) (lf 1859779) (lf 1859779))) (node (node (lf 112159850864778) (lf 66526963769369) (lf 112159850864778) (lf 112159850864778)) (node (lf 123708011454609) (lf 16175177933) (lf 123708011454609) (lf 123708011454609)) (node (lf 100617260679318) (lf 10469228572) (lf 100617260679318) (lf 100617260679318)) (node (lf 14564335817) (lf 131956428636256) (lf 14564335817) (lf 14564335817))) (node (node (lf 14161207443) (lf 15101304989) (lf 14161207443) (lf 14161207443)) (node (lf 1908903) (lf 134156727894226) (lf 1908903) (lf 1908903)) (node (lf 103916399648923) (lf 16241279006) (lf 103916399648923) (lf 103916399648923)) (lf 43985767317518)) (node (node (lf 963870386017198214) (lf 63229100089443) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 97318524510351) (lf 136905574121688) (lf 97318524510351) (lf 97318524510351)) (node (lf 483375) (lf 136351119769646) (lf 483375) (lf 483375)) (lf 8265082710607389065360))) (node (node (node (lf 11208351879) (lf 14564384919) (lf 11208351879) (lf 11208351879)) (node (lf 53328528777241) (lf 16712016073) (lf 53328528777241) (lf 53328528777241)) (node (lf 133603213631667) (lf 123154966773776) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 136351925076026) (lf 1745097) (lf 1745097))) (node (node (lf 96216999387275) (lf 136904298930389) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282355879) (lf 62129655382064) (lf 12282355879) (lf 12282355879)) (node (lf 66524279136281) (lf 11677319198) (lf 66524279136281) (lf 66524279136281)) (lf 1663051)) (node (node (lf 30238650343447) (lf 1843415) (lf 30238650343447) (lf 30238650343447)) (node (lf 1908921) (lf 2007157) (lf 1908921) (lf 1908921)) (node (lf 103366643761306) (lf 102266258800686) (lf 103366643761306) (lf 103366643761306)) (lf 936862535504150670)) (node (node (lf 50029859676187) (lf 133056343859394) (lf 50029859676187) (lf 50029859676187)) (node (lf 96768768655502) (lf 16443613405) (lf 96768768655502) (lf 96768768655502)) (node (lf 385055) (lf 113261912113206) (lf 385055) (lf 385055)) (lf 963886882651390098))) (node (node (node (lf 13356032135) (lf 14430036119) (lf 13356032135) (lf 13356032135)) (node (lf 53328528744465) (lf 59380809154602) (lf 53328528744465) (lf 53328528744465)) (node (lf 133053390676114) (lf 100065759117336) (lf 133053390676114) (lf 133053390676114)) (node (lf 56630687948871) (lf 12885639232) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 783705509597364358) (lf 9150593986187708924056) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 15503646887) (lf 132506990739632) (lf 15503646887) (lf 15503646887)) (node (lf 136902151184567) (lf 1597470) (lf 136902151184567) (lf 136902151184567)) (lf 1679437)) (node (node (lf 100615582834835) (lf 53332488683600) (lf 100615582834835) (lf 100615582834835)) (node (lf 102816082649227) (lf 16712114389) (lf 102816082649227) (lf 102816082649227)) (node (lf 12685107357) (lf 113261375242286) (lf 12685107357) (lf 12685107357)) (lf 62127843434513)) (node (node (lf 121506840682651) (lf 57181517660230) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953460911) (lf 16376496316) (lf 12953460911) (lf 12953460911)) (node (lf 106115490054320) (lf 128655075131446) (lf 106115490054320) (lf 106115490054320)) (lf 14832836821)))) (node (node (node (node (lf 1204359) (lf 48384350765126) (lf 1204359) (lf 1204359)) (node (lf 18144022470673) (lf 127558852591782) (lf 18144022470673) (lf 18144022470673)) (node (lf 12953460881) (lf 3309923) (lf 12953460881) (lf 12953460881)) (node (lf 1630403) (lf 13087752250) (lf 1630403) (lf 1630403))) (node (node (lf 11476885643) (lf 53332287348761) (lf 11476885643) (lf 11476885643)) (node (lf 123708011454621) (lf 1941613) (lf 123708011454621) (lf 123708011454621)) (node (lf 101167352135846) (lf 126454038577176) (lf 101167352135846) (lf 101167352135846)) (node (lf 8486466154191170060422) (lf 133053792796736) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 12013707411) (lf 53332555816989) (lf 12013707411) (lf 12013707411)) (node (lf 1450151) (lf 63779392602162) (lf 1450151) (lf 1450151)) (node (lf 1116998273120780440) (lf 15435874334) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15906513101)) (node (node (lf 819738705199775878) (lf 15101272225) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 128654538793098) (lf 66528238829624) (lf 128654538793098) (lf 128654538793098)) (node (lf 532527) (lf 126455514972206) (lf 532527) (lf 532527)) (lf 132505178579089))) (node (node (node (lf 1597587) (lf 14564384979) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 136904835915977) (lf 53328528793625) (lf 53328528793625)) (node (lf 1466419) (lf 100065222246416) (lf 1466419) (lf 1466419)) (node (lf 11953940565911115726914) (lf 123157785346106) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 1171471) (lf 136903762043093) (lf 1171471) (lf 1171471)) (node (lf 1008894837687255184) (lf 131957302051020) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 15638077641) (lf 136354877866086) (lf 15638077641) (lf 15638077641))) (node (node (lf 12013756563) (lf 14832803997) (lf 12013756563) (lf 12013756563)) (node (lf 1515697) (lf 134156727894194) (lf 1515697) (lf 1515697)) (node (lf 102816351084699) (lf 16643981342) (lf 102816351084699) (lf 102816351084699)) (lf 43985767284750)) (node (node (lf 119307817394327) (lf 106994141370980030466244642) (lf 119307817394327) (lf 119307817394327)) (node (lf 792729753094504590) (lf 136905574121656) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 483359) (lf 102266795671606) (lf 483359) (lf 483359)) (lf 63228026216531))) (node (node (node (lf 13355835527) (lf 119311441649815) (lf 13355835527) (lf 13355835527)) (node (lf 53328528777233) (lf 1925227) (lf 53328528777233) (lf 53328528777233)) (node (lf 133602945163411) (lf 85772107743256) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745101) (lf 13087801408) (lf 1745101) (lf 1745101))) (node (node (lf 96216999387271) (lf 136903762026649) (lf 96216999387271) (lf 96216999387271)) (node (lf 11745419399) (lf 62129386946608) (lf 11745419399) (lf 11745419399)) (node (lf 66524816023577) (lf 12214255646) (lf 66524816023577) (lf 66524816023577)) (lf 58829979639883)) (node (node (lf 47830836387863) (lf 1843407) (lf 47830836387863) (lf 47830836387863)) (node (lf 1044936280432230536) (lf 16712114419) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 102816283967642) (lf 105564793733166) (lf 102816283967642) (lf 102816283967642)) (lf 1712209)) (node (node (lf 102814874558611) (lf 133056612294850) (lf 102814874558611) (lf 102814874558611)) (node (lf 96218677297294) (lf 16443613373) (lf 96218677297294) (lf 96218677297294)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (lf 14564368595))) (node (node (node (lf 7305658333200028598407) (lf 972895731106496662) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 53330676293657) (lf 129758144512202) (lf 53330676293657) (lf 53330676293657)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (node (lf 113812943986823) (lf 123158187999296) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 927820697673220230) (lf 50583642456090) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 15503515783) (lf 132506990543024) (lf 15503515783) (lf 15503515783)) (node (lf 12416639129) (lf 13825064990) (lf 12416639129) (lf 12416639129)) (lf 14027432139)) (node (node (lf 100615582834823) (lf 53332488683552) (lf 100615582834823) (lf 100615582834823)) (node (lf 129205167055019) (lf 136355885498580) (lf 129205167055019) (lf 129205167055019)) (node (lf 12953559197) (lf 117659421818926) (lf 12953559197) (lf 12953559197)) (lf 62128917192721)) (node (node (lf 121508719763613) (lf 127008828350631) (lf 121508719763613) (lf 121508719763613)) (node (lf 11879702673) (lf 16376365244) (lf 11879702673) (lf 11879702673)) (node (lf 106115490054304) (lf 131953610063926) (lf 106115490054304) (lf 106115490054304)) (lf 16443449557)))) (node (node (node (node (lf 1597575) (lf 48384350765078) (lf 1597575) (lf 1597575)) (node (lf 53328528793629) (lf 127008761233574) (lf 53328528793629) (lf 53328528793629)) (node (lf 16174817457) (lf 83572547584016) (lf 16174817457) (lf 16174817457)) (node (lf 1663171) (lf 113262180548666) (lf 1663171) (lf 1663171))) (node (node (lf 13624369291) (lf 66526426882121) (lf 13624369291) (lf 13624369291)) (node (lf 106113677861009) (lf 16175177963) (lf 106113677861009) (lf 106113677861009)) (node (lf 101167352135830) (lf 131951596797976) (lf 101167352135830) (lf 101167352135830)) (node (lf 14027399367) (lf 136352327729216) (lf 14027399367) (lf 14027399367))) (node (node (lf 10403111059) (lf 15101305045) (lf 10403111059) (lf 10403111059)) (node (lf 1515687) (lf 134706483716307) (lf 1515687) (lf 1515687)) (node (lf 1531963) (lf 15704342558) (lf 1531963) (lf 1531963)) (lf 15906611405)) (node (node (lf 963853893275631750) (lf 15101206689) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 128655344099466) (lf 66527433523256) (lf 128655344099466) (lf 128655344099466)) (node (lf 532511) (lf 131953073193006) (lf 532511) (lf 532511)) (lf 132506252353737))) (node (node (node (lf 106662426919046) (lf 119311441748119) (lf 106662426919046) (lf 106662426919046)) (node (lf 53328528793617) (lf 16712016103) (lf 53328528793617) (lf 53328528793617)) (node (lf 63225878470707) (lf 102264245534736) (lf 63225878470707) (lf 63225878470707)) (node (lf 1646787) (lf 128655343566906) (lf 1646787) (lf 1646787))) (node (node (lf 43432789811215) (lf 136904298930391) (lf 43432789811215) (lf 43432789811215)) (node (lf 1008911880453062800) (lf 1974385) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 15638143177) (lf 136355548954736) (lf 15638143177) (lf 15638143177))) (node (node (lf 116558702747794) (lf 14832738461) (lf 116558702747794) (lf 116558702747794)) (node (lf 1450121) (lf 134156727763122) (lf 1450121) (lf 1450121)) (node (lf 103366643826858) (lf 11677319203) (lf 103366643826858) (lf 103366643826858)) (lf 14027448463)) (node (node (lf 6789122479188201341064) (lf 133606435250403) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 96768768688294) (lf 136905573990584) (lf 96768768688294) (lf 96768768688294)) (node (lf 450607) (lf 105565330604086) (lf 450607) (lf 450607)) (lf 133605092925651))) (node (node (node (lf 11208417415) (lf 14430134471) (lf 11208417415) (lf 11208417415)) (node (lf 53330676293661) (lf 59380809351242) (lf 53330676293661) (lf 53330676293661)) (node (lf 133603213598867) (lf 10200793112) (lf 133603213598867) (lf 133603213598867)) (node (lf 116561924391106) (lf 113262583201856) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 113811198697611) (lf 136904298930377) (lf 113811198697611) (lf 113811198697611)) (node (lf 15503581351) (lf 132507057660081) (lf 15503581351) (lf 15503581351)) (node (lf 12953526455) (lf 12482723870) (lf 12953526455) (lf 12953526455)) (lf 129206509478091)) (node (node (lf 47832447000599) (lf 1761487) (lf 47832447000599) (lf 47832447000599)) (node (lf 1400875) (lf 136905641320661) (lf 1400875) (lf 1400875)) (node (lf 106115557187741) (lf 11677491246) (lf 106115557187741) (lf 106115557187741)) (lf 62128917192783)) (node (node (lf 102814874558603) (lf 827491) (lf 102814874558603) (lf 102814874558603)) (node (lf 1450033) (lf 16443482301) (lf 1450033) (lf 1450033)) (node (lf 106115557171361) (lf 12214550582) (lf 106115557171361) (lf 106115557171361)) (lf 14832804051))) (node (node (node (lf 10403045515) (lf 1777753) (lf 10403045515) (lf 10403045515)) (node (lf 53330676293649) (lf 129758144512170) (lf 53330676293649) (lf 53330676293649)) (node (lf 101717107957911) (lf 105563317338136) (lf 101717107957911) (lf 101717107957911)) (node (lf 127008023044231) (lf 126456722931776) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 927837190414786698) (lf 50583642390554) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 100617059360903) (lf 132506722107568) (lf 100617059360903) (lf 100617059360903)) (node (lf 16711622839) (lf 14362001438) (lf 16711622839) (lf 16711622839)) (lf 14832738507)) (node (node (lf 118209782161559) (lf 53332488618016) (lf 118209782161559) (lf 118209782161559)) (node (lf 129204361715851) (lf 2039929) (lf 129204361715851) (lf 129204361715851)) (node (lf 105565801365660) (lf 11677679662) (lf 105565801365660) (lf 105565801365660)) (lf 132505178595529)) (node (node (lf 8117414155484147122316) (lf 127558852821190) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16174686383) (lf 15839494332) (lf 16174686383) (lf 16174686383)) (node (lf 106115489988768) (lf 133053121708086) (lf 106115489988768) (lf 106115489988768)) (lf 16443482325)))) (node (node (node (node (lf 1204363) (lf 48384350666774) (lf 1204363) (lf 1204363)) (node (lf 18144022437905) (lf 1908841) (lf 18144022437905) (lf 18144022437905)) (node (lf 16174686353) (lf 9663922192) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 117660227125306) (lf 1728707) (lf 1728707))) (node (node (lf 13624500363) (lf 66526426882073) (lf 13624500363) (lf 13624500363)) (node (lf 123708011454617) (lf 15906726093) (lf 123708011454617) (lf 123708011454617)) (node (lf 101167352037526) (lf 136349643374616) (lf 101167352037526) (lf 101167352037526)) (node (lf 14564270279) (lf 126458870415456) (lf 14564270279) (lf 14564270279))) (node (node (lf 12013723795) (lf 15101305037) (lf 12013723795) (lf 12013723795)) (node (lf 1368201) (lf 134706483585203) (lf 1368201) (lf 1368201)) (node (lf 103916399648939) (lf 16107044894) (lf 103916399648939) (lf 103916399648939)) (lf 1695823)) (node (node (lf 963870386017198226) (lf 1859683) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 97318524510375) (lf 136905641107641) (lf 97318524510375) (lf 97318524510375)) (node (lf 483383) (lf 133052584837166) (lf 483383) (lf 483383)) (lf 132505178546321))) (node (node (node (lf 10134610055) (lf 14564384967) (lf 10134610055) (lf 10134610055)) (node (lf 53330676293663) (lf 16712081641) (lf 53330676293663) (lf 53330676293663)) (node (lf 102816619585683) (lf 105562780467216) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 131953878499386) (lf 1679561) (lf 1679561))) (node (node (lf 43433863553039) (lf 136903762043081) (lf 43433863553039) (lf 43433863553039)) (node (lf 811043) (lf 62129655578672) (lf 811043) (lf 811043)) (node (lf 66524816023607) (lf 102265050841116) (lf 66524816023607) (lf 66524816023607)) (lf 14564270217)) (node (node (lf 1237015) (lf 1008927826794610844) (lf 1237015) (lf 1237015)) (node (lf 1908913) (lf 133605831098546) (lf 1908913) (lf 1908913)) (node (lf 103366643826842) (lf 100067235512366) (lf 103366643826842) (lf 103366643826842)) (lf 13893165199)) (node (node (lf 1269787) (lf 128658297348290) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 136904768684216) (lf 96768768688270) (lf 96768768688270)) (node (lf 450591) (lf 13087719478) (lf 450591) (lf 450591)) (lf 133605092909203))) (node (node (node (lf 13355901063) (lf 14430134423) (lf 13355901063) (lf 13355901063)) (node (lf 35736342700049) (lf 59380809351210) (lf 35736342700049) (lf 35736342700049)) (node (lf 133053122240658) (lf 95667712540696) (lf 133053122240658) (lf 133053122240658)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279))) (node (node (lf 113811198697607) (lf 136903761928345) (lf 113811198697607) (lf 113811198697607)) (node (lf 12282290311) (lf 132506990739664) (lf 12282290311) (lf 12282290311)) (node (lf 106115288719513) (lf 12885426206) (lf 106115288719513) (lf 106115288719513)) (lf 927853687049044106)) (node (node (lf 47832447049751) (lf 15034138830) (lf 47832447049751) (lf 47832447049751)) (node (lf 58827831894059) (lf 16443662549) (lf 58827831894059) (lf 58827831894059)) (node (lf 12953559227) (lf 13087653934) (lf 12953559227) (lf 12953559227)) (lf 53331750412305)) (node (node (lf 85772310036618) (lf 1892455) (lf 85772310036618) (lf 85772310036618)) (node (lf 62126769446929) (lf 16376496348) (lf 62126769446929) (lf 62126769446929)) (node (lf 106115288670369) (lf 123157516910646) (lf 106115288670369) (lf 106115288670369)) (lf 16443416787))) (node (node (node (lf 11476787339) (lf 66526426882133) (lf 11476787339) (lf 11476787339)) (node (lf 106113677893785) (lf 129758144315562) (lf 106113677893785) (lf 106113677893785)) (node (lf 100617327796375) (lf 117657945423896) (lf 100617327796375) (lf 100617327796375)) (node (lf 7896134315035445444742) (lf 128655746220096) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 927837190414786694) (lf 50033282596890) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 127005875364007) (lf 1990771) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953526425) (lf 737310) (lf 12953526425) (lf 12953526425)) (lf 15906480331)) (node (node (lf 118209782145171) (lf 53332220182560) (lf 118209782145171) (lf 118209782145171)) (node (lf 129205167022219) (lf 66528238960728) (lf 129205167022219) (lf 129205167022219)) (node (lf 532539) (lf 123156980039726) (lf 532539) (lf 532539)) (lf 132506252353743)) (node (node (lf 144132232251097102) (lf 127558852821158) (lf 144132232251097102) (lf 144132232251097102)) (node (lf 106114751783057) (lf 3293509) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115221553312) (lf 136351656640566) (lf 106115221553312) (lf 106115221553312)) (lf 16443416725)))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc92191c2290645 0xc961d683a90452 0xe9a1d4c01f0071 0x8e2191c3ab0646) (w 0x31409243a78352 0xa6a1d7c1290757 0x3ca1d8c1850312 0x2f409343b381b6)) (q (w 0x26412f43b580b6 0x5bc19b43b783b6 0x45400643b986da 0x3bc010829e8777) (w 0xefe15282b6877b 0xcd21e0c0bf04fd 0xe4c006416782ce 0xf161c1800c8787))) (q (q (w 0xf1e12382450329 0x57e0af816b066d 0x3ca1e4c36f0019 0x3ca1e5c0d9006a) (w 0x58419943cd803a 0xf3e16982ec82c3 0xf460a780230299 0x5e21e9c0db053d)) (q (w 0x9b414e43d58202 0xd1c0f283c687af 0xf6e0c181a287b3 0xd46198816b06a1) (w 0xd440b881690669 0xf760e5833a82d3 0x3ca1efc0bf0505 0xf2c00643e1817e)))) (q (q (q (w 0xcc21f1c339066a 0xd4a0b1c33702c6 0x58e0b1816502e2 0xf960c181890509) (w 0xf3606c83cd02a1 0xd121f3c3570019 0x3ba134c34904d2 0xaf21f4c03501b2)) (q (w 0x3e407843eb8192 0x164087812487db 0x6a40d682bc80b3 0xd6c110836887df) (w 0xfc611382e28443 0xc9a1f9c22905c5 0xa82096c12d025e 0xa82097c023004a))) (q (q (w 0x3ba193c01f0042 0x4d40bc43f58186 0xfe60ab82fa87ef 0xb82098c1310749) (w 0x33c15d42e18512 0x6bc0ca43fb856e 0x8d40ca41af83f6 0xba406882ec83f7)) (q (w 0xffe16882e287fb 0x10060be80cb02f5 0x4a20f2c1e50329 0x76415844038222) (w 0x10160d3819e8563 0xeba203c1db04bd 0x8bc17443af8222 0x44416742e98522))))) (q (q (q (q (w 0x8ee0f5823a8813 0xae2205c2d105bd 0x27c0bd440d820a 0x7ee11881fa881f) (w 0x8f20f0c1e103c9 0xb920f2c1b300e2 0x3ca172c2890452 0x44416543f587ea)) (q (w 0x104e06482848823 0x89c103441584fa 0xcc220bc199040f 0x72220cc34f02de) (w 0x96a20dc02d03ae 0xb5c164441d8486 0x8a412d441f84da 0x44416b82cc8843))) (q (q (w 0x5fa211c41902d2 0x75c12f44258206 0x10a6042832a884f 0x16c05b813b024d) (w 0x4fc0aa840e8857 0x10a6214825a82ab 0x9e20adc15b081d 0x103e1b183650512)) (q (w 0x4fc0bf442d84ce 0x103c0cc8358885f 0x9540d181d08863 0x5bc088834e8347) (w 0xa9c0ca443382d2 0x80a211c3570846 0x21412e42038332 0x58c0ab8168886b)))) (q (q (q (w 0x7dc0fa82fb086f 0x108c1ab82a7032a 0xc5c084842e8847 0x23404583530612) (w 0x962084c081011e 0x314177435383aa 0x9fa217c28d04fe 0x67a21cc28d0172)) (q (w 0x6613e827f0032 0x96221dc09b04bd 0xb4c17b443d8482 0x400f81a2887f) (w 0x51c1a980e106b2 0x91c10e829f06be 0xff412081bd0382 0xb4c21f82f9059a))) (q (q (w 0xd941ab81950846 0x76e0ed83088347 0xb22123c2ff0315 0xd8c14482670816) (w 0xd640cc840f06ca 0xd4e14482de8613 0x103e02e81370249 0xc5a21ec43d05f9)) (q (w 0xd3c1148111081e 0x5a40b1816f087a 0xcc41ac81d5086e 0xda4128825506be) (w 0x51c17c440f86ca 0xa7c0b4840b059a 0x8841848289036a 0xd6c1b4836506c6)))))) (q (q (q (q (q (w 0x9ac13c41b5881e 0x62c17f83010606 0xb441a98225043e 0xd640cc83c705ee) (w 0xd540da835f04a6 0xa4c15f8361069a 0xd941b482890372 0x68c207835b06c6)) (q (w 0x62e2118357032a 0x5ea0d1c08b04b5 0x10dc17e41b584c6 0x65421183fb0382) (w 0xff20c5c18b06ae 0xb54211843f03f2 0x89c16f41c18316 0x9e6053816284b7))) (q (q (w 0xbda16ac4330661 0x10b41644245848a 0xbda16fc3630332 0xfec0e982590482) (w 0x9141af822105be 0x9161ad836906b2 0xbdc120824b0851 0x94c198835f0442)) (q (w 0x108c0c581c1048a 0xcaa0e0c18b05ae 0xbdc1258241086a 0x972122c36503aa) (w 0x74c08482f70482 0xb5c198824507f6 0x94412a835f06b2 0x426211818b0382)))) (q (q (q (w 0x3820c5c3c705ed 0x107c08440e1828e 0x9c07082fc8383 0x6540de83d7059e) (w 0x9b414d83570382 0x48a070c1090846 0xbb2084c125002a 0x62413841c18272)) (q (w 0x966021804c848b 0x67a0f8c18703e1 0x6140db419f8306 0x6860c181a0830b) (w 0x9aa0dbc1830809 0xce41ec40af815e 0x91e180824684d7 0x2be13a8181015d))) (q (q (w 0x320c0c18904dd 0xce4006426f8312 0x6540fb818a84e3 0x9d61ab842301c2) (w 0x62e21183570315 0x87e112821f048d 0x9441ad82530861 0xc0c057422586c6)) (q (w 0xd941a9821f044a 0x9441ad835506c2 0xb4c1fd836906c6 0xb44162829b0376) (w 0x108c14982bf0316 0x2be07082750372 0x7c4001819f0825 0x94c00c81850326))))) (q (q (q (q (w 0xf5c14d802704a2 0x108c07080af04da 0x8c071401986ae 0x2be0118076804f) (w 0x38c0a940e1829e 0xb2c0fb82ce8317 0x6ee02481f08373 0x9e0a780270299)) (q (w 0x9a0fbc0b90805 0x640b482d5086e 0x9e0ab82fc8033 0x87e02f806107cd) (w 0x812112c25106b5 0x1002123c22700a6 0xc5a136c163086e 0xcc41368279048e))) (q (q (w 0x641b381eb06d2 0x440064019844a 0x80e0f58202844b 0x1fa00cc01906b9) (w 0x9b6016824780e2 0x6411882d907f9 0x92c12681948033 0x92e13382c08463)) (q (w 0x7b616b81ed0591 0x100a126c15702a1 0x1d40a842758756 0x444091427981be) (w 0x7260d981c88527 0x5e212ec1d504b9 0x8ac0ca42c58272 0x8cc0ca422b845e)))) (q (q (q (w 0x32c1774233846e 0x12c08b42378572 0x4a208bc14d02a2 0x4f417742cb821e) (w 0x8da16fc28d05af 0x6211bc2a5051e 0x83c13e40198322 0x9f6088814e841f)) (q (w 0x93a152c2d105d5 0x64c15541918322 0xbfe0f5820485ef 0x50417582f302f1) (w 0x90c11e4301820a 0xa3c180840c847b 0xc0e16a83668603 0xc2600a80490019))) (q (q (w 0x97a099c13306fd 0x88c12f434d8452 0xd5601980f086a7 0x9fa036c0ad00d9) (w 0x7cc0dd40ad816a 0xa740df81848377 0x2d407641858542 0x544025814c83e7)) (q (w 0x35e06b82968097 0x49a14bc0470019 0x6741424361817e 0xbe40e2824e833b) (w 0x4c142436385f6 0x76415943698022 0x5c40b683328567 0xc0e0b8830282db))))))) (q (q (q (q (q (q (w 0x9c20b3c1670665 0x3b4008801d0096 0x8921d5c15101de 0x89607780ed003a) (w 0xf5e0b7816b06d5 0x5b420c416782ce 0x544025822482db 0x5860b2816087b3)) (q (w 0x7ac16143b98772 0x7f416d42c3867e 0xee21fdc2fd05f2 0x722202c13f0276) (w 0x6641cb41c983ae 0x31407641d7873a 0x314075440b8196 0x90c11d440d8196))) (q (q (w 0x104e17283a0881f 0xeda20cc1d90395 0x2f409443b78452 0x76401781ca8253) (w 0x714155402f8332 0xf240b782708333 0x107e06d81848397 0x108e1a0816f06ed)) (q (w 0xdee1bd816f068d 0x66617c819905f5 0xee4214c15702f9 0x10b61dc816d01f2) (w 0xcf4218c2510681 0x3405983548867 0x321aac33901b2 0xd5407780330062)))) (q (q (q (w 0x5407843558672 0x70c0d74435801e 0xbbc15c82eb01a6 0xad409e828f0162) (w 0x10d414b40d38672 0xad60938123035f 0x5e221ec0c905d5 0x30c15e443f82ae)) (q (w 0x110e0e4833e8883 0xee2222c141087d 0xbac223c141027a 0x9a41604449851e) (w 0x48c1a1810b0897 0xae406982bc889b 0xa3c0b0816301fa 0x41421f40d382e6))) (q (q (w 0x112417380d3066e 0x34c22382ee81a7 0x43422540d3851e 0x4f413f83330686) (w 0x8dc1778273018a 0xd24168828f0672 0xff4069833505a6 0xbac0a0815e821b)) (q (w 0x9a406b4161866a 0xa8c07e83430662 0xadc15e844104fe 0xd140b082d304e6) (w 0x35e19a8339077e 0x7841a0809d04bd 0xc1c19b82eb05b2 0xce408381050196))))) (q (q (q (q (w 0x27606b81d3043a 0xbac0a0843b066d 0x65418a834105b2 0xae4154823303f6) (w 0x74c10e8339013a 0x43406980d70352 0x79c0ca409d851e 0x35e110835e81a7)) (q (w 0xbba086c14502cd 0x4d40bf41618272 0xb3a110c0f903c3 0x7c07642338302) (w 0x8de07c8178803f 0x49c09180470231 0x2c409341198162 0x37606e83bc84bf))) (q (q (w 0x3c200fc01f01e1 0xd12064c0cf0192 0x624139428f82de 0xb9e0c3830884e7) (w 0xf5a0ddc20d0375 0x184094420d885a 0xf4000803e8253 0x19c0018068807b)) (q (w 0x72c05983ec807f 0xee40b6815101b2 0x9c400582b480cf 0x57c09a810c80d3) (w 0xce600781268613 0xc24078801f00d2 0x5140b5810d02d2 0x5140b4810d0162)))) (q (q (q (w 0xce4023827080d3 0x5a2086c1270246 0x10f40934145828a 0x43608680f082d7) (w 0x7641a080a9060d 0x7ac11f430983aa 0xdc01a8270847f 0xefe17f833e877b)) (q (w 0x57c03480f90289 0x3b40a3812080d3 0x40409a83d50162 0x10fa090c069066a) (w 0x1a419a81458202 0xeae06d83aa82bf 0xbea1ebc0d907b1 0xd54055807907fe))) (q (q (w 0x8a403483350256 0x101418a84230696 0xdc221833a87ff 0xd5403383070056) (w 0xd14001814107fe 0x108c08081750756 0x1f2001c069066a 0xa405581dd0462)) (q (w 0x3c415480410076 0x2c02182b9057a 0x3640e580d1018a 0xa62028151029e) (w 0xffc02080730155 0x34406282bd01e2 0xa42028069066a 0xcd40ba81010282)))))) (q (q (q (q (q (w 0xa62001c00300d2 0x102c19f80d50366 0x34415e81df0676 0xc1d583450546) (w 0x57c080812102ea 0xaea014c069066a 0xc014802704d6 0x404156812102be)) (q (w 0x10a2014c069066a 0x94401f403b8202 0x4d400184050052 0x51403483350076) (w 0x48a001c069066a 0xa605880ed028e 0x5d401dc0b10245 0xfe023810107ee))) (q (q (w 0x59c0a28175029d 0xfe01f8047008a 0x1060808405087d 0x4040bf81350419) (w 0x19e058801e8087 0x40421a8069078a 0xa40018043007e 0xa6080813507aa)) (q (w 0xb403f807106e9 0x27c1b8830b065a 0xf2403183e9014a 0x10d401f802902ce) (w 0x2040b78101009e 0x59a014c0030086 0x55c0b3403f8082 0x1f613282bc8083)))) (q (q (q (w 0x74c03e834d06ed 0x504068837f057a 0x204080804107aa 0x5bc01f83190086) (w 0x7412640038006 0x49c0588002807f 0xc09a80290006 0x106022814e8053)) (q (w 0xfda021c21100c9 0x4d421f4065820a 0x414014816d02d2 0x1f614783788053) (w 0x1fe194816f0659 0x27e19f816f06e9 0x1da052c141046d 0x3560258151004a))) (q (q (w 0x4061b8816f0675 0xc240ec816f0615 0xa41bd8167085a 0x15420b41058772) (w 0xc54199834b067a 0x41405484228243 0xdec0b3842d03aa 0xc1a082c3b90052)) (q (w 0xcdc0408093084a 0x4440a64093812a 0xa4c00a8124812b 0x101c1a041458222) (w 0xefc19e415f84c6 0xa407e816282ff 0x756159830683a7 0x11320ecc01d04e1))))) (q (q (q (q (w 0xbec16882db0872 0x9cc1558193038a 0x1a419a82930692 0xd1c07a82b08327) (w 0x776151816301fa 0x36c1d9804b0779 0xcec0c98069066a 0xee406580b103ba)) (q (w 0x48a0c9c16301fa 0xda4068800d021e 0xd2a0eec27f07ca 0xb34168813d07e2) (w 0x9c402f8049067a 0xee40888403086a 0x1a419a816301b2 0x12620283150256))) (q (q (w 0x77603481dd0669 0x13c19e8227077d 0x101418a82cb00be 0x1a419a83b90692) (w 0xcfa0efc34b0092 0xd02106c33b0406 0xc1c04b8251084e 0x3c41de80330676)) (q (w 0x36419b8271017a 0xc540b18069066a 0x12204bc3b9080a 0x1260b183b90162) (w 0x58a132c2290861 0x25a135c3b90162 0xc541a581df04ca 0xee409e826b080a)))) (q (q (q (w 0x89c1de820c812f 0xd0c09e834b03be 0x3641dc80f103ba 0xafc1398405062a) (w 0x58c034833501b6 0xee40588097067a 0x8a4219409782c6 0xd220eec315044e)) (q (w 0x3140768049012e 0x12609a81630196 0x40412982e50845 0x101418a812b0242) (w 0xee40b6800306f6 0x40204bc34b0092 0x73c01583dd020a 0xd0c14180f1032e))) (q (q (w 0x5040688177012e 0x1241dc816d085a 0x25e0628069066a 0x10b40bb80ed02d9) (w 0xbdc16d41058772 0x108a090c19907f6 0xc5409580a307e6 0x12421683b9080a)) (q (w 0x108a0bbc069066a 0x27c0ee8251083a 0xb440bb807f0102 0x25c08280db0332) (w 0xc2168175080a 0x1a419a83b902da 0xee40a080490696 0x10fa001c0c50092)))))))) (q (q (q (q (q (q (q (w 0xcd41dc816d01f2 0x9c2024c00300d2 0xbb204bc0050012 0x122082c2d903f2) (w 0x112c1a1417585be 0x12404a834902ea 0x5d603483350216 0xa7c0ba821d0839)) (q (w 0x71404982f905a2 0x65419480d5067e 0x12c04b814d0462 0xc0828069066a) (w 0xcf411d833e8127 0x2541a4822f020b 0xcd40a8806f0092 0x5d6049824100d2))) (q (q (w 0xc0ba829105dd 0xa7c22540938126 0xa2c16882f10686 0x35411a82ef05da) (w 0x24c1a083c70492 0x12404a83490006 0x12c04b814d0216 0x112a049c069066a)) (q (w 0x5de1a48175854e 0xa440ca41dd8216 0x25400182ef03ba 0x12c04b814d0092) (w 0xbf417d82d905a2 0xd0c03483350126 0xcf4207833e83bb 0x12404a8349045e)))) (q (q (q (w 0xcd4194815100de 0x5d40ca41df80d2 0x534085834903be 0xb64168804b012e) (w 0xd0c04982fd05f6 0x1a419a8049012a 0xf6c0e8417583ba 0x80c000801d0676)) (q (w 0x70c19e833f00ee 0x7ec1168235037e 0x77410e81750682 0x12404a834902a2) (w 0x24c17e804b012e 0x5d61a18069066a 0xbba008c0110671 0x7420d4c1ab0352))) (q (q (w 0x80c19e419b8336 0xd240ee821d0456 0xcfc0258177012e 0xbf417d82d10686) (w 0x2540a6810b0126 0x6ae0248069066a 0x66c19e81b1047d 0x6a40d5833b04aa)) (q (w 0x9c40bb81950022 0xd0c0ba8075067e 0x12404a83490006 0x544037814d0216) (w 0xb4417e804b012e 0xcd404982fb05b2 0xb0c19e407580d2 0x101c183417584aa))))) (q (q (q (q (w 0xb141a380810206 0xf7c0b1802902f6 0x8740fd81a70682 0xc0ca828b05de) (w 0x84c0cf41778092 0x2e40938281002e 0xa9c139828d05be 0x1d40ba8177031e)) (q (w 0xbec17e82d105b2 0xd2408580970126 0xc04a814d0096 0x12e03483350092) (w 0x3c1418211036d 0xf8414682df077a 0x2c40918127008e 0xc024804b086e))) (q (q (w 0x24e06780ec80eb 0x12c21b80b105de 0x24a0bac0030092 0x12402584370162) (w 0x841e9844a8127 0x861a48069066a 0x9c401083b30895 0x49c02382930692)) (q (w 0x10dc05881230216 0x1d41a18069066a 0x24c17582f305a2 0x8602580490006) (w 0xa4c1a4806102fd 0x49c0278069066a 0x87401080030092 0x12c21b80b102ea)))) (q (q (q (w 0x3f407640218092 0x54c02281248097 0xcd4024810f0006 0x3c0ec407580d2) (w 0x48c05884368127 0xc1a0bac0490006 0x3d407b80eb0062 0x5de01881d481ef)) (q (w 0x5dc07580fb03a9 0x1a400083e30676 0x12405880f700ea 0x1a419a824d066e) (w 0x841a583430512 0x9c400883f481d7 0x124001807501d6 0xc1c0cb841881d7))) (q (q (w 0x33c07d833b07be 0xf840f9802b077a 0xd1c024807501d6 0x52402480b10096) (w 0x10dc034833502ea 0xcd407e83d881d7 0x58c075809700d2 0xd1c07bc0750052)) (q (w 0x526010834b0512 0x1a419a80eb0299 0xfec15182ae82eb 0x84001843f01ea) (w 0xcd402480eb012a 0x52407b834700d2 0xc0bc40f5866e 0x3ec0c9830681ef)))))) (q (q (q (q (q (w 0x1d404b829d044a 0x3ac034833502a2 0x5cc225814982c6 0x9140ba810b01ea) (w 0x3ac04a834904ee 0x3d603483350092 0xc1f0809306c1 0x96a049c0750092)) (q (w 0xcf41408315050e 0x49c030801700b6 0x841a580030182 0x5ce02480f50686) (w 0x3ac04a80210241 0xab403483350092 0x58c05f804a82eb 0x9c2025c0490052))) (q (q (w 0x1d41508173004a 0x12c1a3817502a2 0xd0c0758069066a 0x534085824b01ea) (w 0x12407580950692 0x412012c069066a 0x91409382830432 0x90403780030542)) (q (w 0xb4417d807901aa 0x2541a4802502a2 0x1a419a804901d6 0x4840bd80c3019e) (w 0x8404a8003087e 0x1a419a804901d6 0x5240904025855a 0x940b18093048a)))) (q (q (q (w 0x8404a8151055a 0x1a419a804901d6 0x74c11281628043 0x54401083470052) (w 0xcd403a809701d6 0x114138402180d2 0x52c0918125002a 0xc03483350046)) (q (w 0x32200ac0210092 0x43c0a740258022 0xc0128271008b 0xcd40b180d90092) (w 0x9600a802100d2 0x1a419a80450091 0xa941604045802a 0x42c0e981210006))) (q (q (w 0x2f4008812301e2 0xd0c134804504e2 0x12400180250782 0x36c139834901b2) (w 0x84034833502c6 0x124001803a804b 0xcd40b18025028e 0x492012c02100d2)) (q (w 0xb9c119403b80be 0x4441498125017e 0x58c06c80db004a 0x1240018069066a) (w 0x55c19a40258042 0x540a7802500d2 0x43200ac069066a 0x2dc012800301f2))))) (q (q (q (q (w 0x12400a810f04e2 0x92022c069066a 0xcd400a814701ee 0xd02025c02100d2) (w 0xbc19d8253076e 0x1141988029068e 0xc540128103060e 0xd0c030833d0856)) (q (w 0xc09380170506 0x540878271016e 0x33c03483350092 0x2040af40178096) (w 0xd2c0b0817b043a 0xa41a38003002e 0xc1c0678021028e 0x54012804b0206))) (q (q (w 0x560248069066a 0x10dc0a781110241 0xb7401180df0092 0xcd4010801501b2) (w 0x5e012802900d2 0x10a010c0c3087d 0x30c0b0812700d6 0x55c162817b019e)) (q (w 0x1c00b834b005f 0x12401280150002 0xe03483350006 0x532003c13b04bd) (w 0x14418f401582ae 0x108418d401780ae 0x14c1c340258716 0xdca021c31b066a)))) (q (q (q (w 0x5e00b831900a6 0x116043808b0621 0xa024c1650005 0x55c1c2404b82e2) (w 0x146024839500d2 0x15e05480ff02f9 0x144035c135046d 0x12c080839506b2)) (q (w 0x44416640518092 0x1d60d9829480df 0x21e16781b903e1 0x34a049c0170679) (w 0x7c0d7409783c6 0x2f605f83610246 0x3ca064c01f0569 0x1e40a740d3806e))) (q (q (w 0x4cc18c407b80f6 0x4c418e40d5825a 0x15418a40eb825a 0x96202ac201002e) (w 0xfac09340f583fe 0xd1a07bc13b020e 0xf44137409d813a 0x21e0888145010e)) (q (w 0x3fe1e881090019 0x41606880c504fd 0x49a05dc0bb0339 0x4dc02e80218042) (w 0x58c0b6816904ae 0x42e025835a820f 0x3fc038840f0605 0xcac1ae843700b2))))))) (q (q (q (q (q (q (w 0x12c1a883570662 0x58c0b6813702b6 0x16608382550216 0x16602c804b06bd) (w 0x3fe047808b0639 0x41e047809b0629 0xc4a085c20f085d 0xca2042c08b010a)) (q (w 0x21604283150122 0xe42048c13502f5 0xc52086c31b0452 0xc12046c08d0132) (w 0x22e04683070116 0x23602f806104dd 0xb4c1e781bb0591 0x14612980508133))) (q (q (w 0x152096c04b05a9 0xa3408540558236 0x10602380408217 0x82023c10303c1) (w 0x61c164411b826a 0x4d407c80bc8263 0x2460ab8090817b 0xcda01dc10f0075)) (q (w 0xc6a07fc0ff020e 0xe0204dc3810136 0xa4a083c0690092 0x54c00e80b1081a) (w 0xb2a00ec11101b2 0x3f4033413380be 0x4ee06580f080cf 0x44c0a2c1ef059d)))) (q (q (q (w 0x15602a80928227 0xd02049c0eb06d9 0x1160458321008a 0x642045c05d000d) (w 0x79419a40eb831e 0xe341c283890482 0x320a4c069065e 0xeec0c5407380e6)) (q (w 0x30403084028297 0x9f401180728183 0x85c2014073812a 0x920a6c06f0172) (w 0x1ba012c38b0136 0xe3a04dc1f503fa 0xba4118414f84ba 0x56e00f83ba82a7))) (q (q (w 0x560ab80e10029 0xf62070c1ef058e 0x55c06d815f81f2 0x6f40e2829a82c3) (w 0x1f20b9c1ed049e 0x1c40b0823d0366 0x5b408080030846 0xee4128807f013e)) (q (w 0x6cc20d407182ce 0x5bc06d83790616 0x4040018423049a 0x1e4050809f02da) (w 0xee421680710492 0x17407b407182ce 0x106c18681e7004a 0x53c1c58391066a))))) (q (q (q (q (w 0x6cc1c08335011e 0x924118838b071a 0x9041c483850292 0x252012c07100d2) (w 0x104417a827d015e 0x8c04a40798226 0x23420a402384fa 0x2fc00e84030432)) (q (w 0xf4417a814c803b 0x17c03b407f8222 0x7403f814b03ee 0x60403c401d8182) (w 0x760388025003a 0x254011812901c5 0x44400e815900e6 0xeba00ec071004a))) (q (q (w 0x6f414f80df011a 0x26c0b9824f038a 0x100a011c25100e2 0x5640398061016e) (w 0x1c400e81070046 0xc6c08681a2803b 0xcd402583510116 0x1c412082510716)) (q (w 0x8e410d402580d2 0x4dc0c0827b00ef 0xec02f81130596 0xd8c075801501c2) (w 0xee0ab809b0222 0x94401d807b0121 0x1c40128111003a 0x1cc030811a8077)))) (q (q (q (w 0x940ab803b0046 0x54a00ec071003a 0x5741b1402385a6 0x8c12883fd03f2) (w 0x492011c01d05a6 0x1bc09e83cf0376 0x602012c2d30222 0x3e404c808d01ba)) (q (w 0x12c1a8816b017a 0x4e40e0822b038a 0x7416980250046 0x10240e5401d80e2) (w 0x61c004800b0706 0x1a400e8189000a 0x2c42058126800b 0xb5c067801e8013))) (q (q (w 0x624098400b8162 0x5c02a8332803b 0x8e07c8444802f 0x4ea012c0a9008d) (w 0xb2c093800d006e 0x101c1d0403781b2 0xe94187822900ce 0xc7407f800b0062)) (q (w 0x3c108805d0786 0x4cc0b1800901e6 0x1a41c083b904d6 0xcc0e4830e8013) (w 0x184093813b0056 0x36c06c800d073e 0xe4c13581330012 0xee40b180690702)))))) (q (q (q (q (q (w 0x32004c255072a 0xdc09d80d3006a 0x812005c1270596 0xe8c18e81eb0446) (w 0x47414b8111076a 0x58c03483810726 0x13c00483970772 0xaf4209839c8057)) (q (w 0x73c0e683df074a 0x4ec068813d0196 0x48c0958405063a 0xee400583990056) (w 0xe4c034838102c6 0x2412b826b0796 0x58c03483810732 0xf7c0eb40098736))) (q (q (w 0x7ac104400b832e 0x81a015c3a30016 0xc7400583a500a6 0xcdc20280d1027a) (w 0x24128839700a2 0xaa005c3b902c6 0x49c14980cf009e 0xe64058800b0192)) (q (w 0x241288051072e 0x58c03483810726 0x35404940098772 0x3fc044839a8017) (w 0x2602480088057 0x882019c1b505dd 0x20c13640358146 0x13c0038042806f)))) (q (q (q (w 0x94186400784a2 0xd41978007006e 0x1a40b481670712 0x1aa003c0510006) (w 0x91a012c00702ae 0x29c016832d002e 0xc2c04f80810146 0x55c02b8025085a)) (q (w 0x144001816f04a2 0x33c16b4017800e 0x1041fc808705b6 0x5ec010826104c6) (w 0x5b41288135087e 0x12c00b81570032 0x3e40044007800e 0x5bc001401781e2))) (q (q (w 0x3bc06183b28033 0xfc01c402581b6 0x3c22281030752 0x2940a380ec801f) (w 0x2408f800f01f2 0x9c40b883e6801f 0x47c00b810f005b 0x47c00b4035801e)) (q (w 0x4608e80350022 0x55c21f80cf0065 0xd0200bc11d0012 0x109407f83210056) (w 0xd4a015c081008a 0x10fc1b2810303b6 0xc5c1ad81630602 0x44030804b06be))))) (q (q (q (q (w 0xd402d80170056 0x47c0794011823a 0x3e007801101b2 0x43c007802f02c5) (w 0x3e08e80110002 0x22008c2190509 0x35c17f401782ae 0xd9c10f835d06b6)) (q (w 0x2ac09082790096 0x84081804f001e 0x19402c817b02f2 0x4440ab806b026a) (w 0xf44020802c801f 0x55c0078109024a 0x4d400781230162 0x1612a8004801f))) (q (q (w 0x3b406483b101c9 0x3e40588135003e 0x74064401f801e 0x3e405881350232) (w 0x3c00f806b05e6 0x7e0078169003b 0xdfa00ec2530039 0x10140a0831907e6)) (q (w 0x8607481790256 0xfb407380c502f1 0x36c0cc82d10042 0xdac00481570052) (w 0x1440af837700d2 0xd3c1b5836f02ae 0x240b8816f00d2 0x14400740218006)))) (q (q (q (w 0xe12007c0210012 0x840078169003a 0x22007c0690012 0xb4c164401d8052) (w 0x6e01e801a8043 0xd2a00fc007003d 0x97404e83410842 0xca4121833b0682)) (q (w 0xd04042833f0682 0xa61288255062a 0x2400f83f902cd 0x107c19380248057) (w 0x6140978150804b 0x33c1f2815a805b 0xf5a017c0b5015a 0x24181815701f2))) (q (q (w 0xe15f83bb0006 0x6340c3818300ed 0x18c0f682510006 0xe08581150222) (w 0x944001802f00b1 0x85420a40038176 0x49a001c003059e 0x59c08280b90022)) (q (w 0x51402640038006 0x454167401181ea 0x7c004402f83de 0x82c1fe403382ce) (w 0xaa010c2d30042 0x55400a402b800a 0xb1c019802f0012 0x5400440358056))))))))) (q (q (q (q (q (w 0xc7200ac033005e 0xe6c1ce83a50826 0xb8c1708322806f 0xe400c837e8073) (w 0xeb419282e28073 0x33400d40398072 0xe200dc0f90186 0x6c0bc812b003a)) (q (w 0x3400484010142 0xd400a815907a2 0xbc12a800304a2 0x85c0c380210066) (w 0xac16382d1042a 0x85c01582c704ea 0x6940f4400d8066 0xae415e82a9012e))) (q (q (w 0x102c02c40158306 0xbf401381470286 0xaac06f802c8037 0xae00081a1031e) (w 0x4c167813b0259 0x60c00a802b0776 0x95400181ed04a2 0xb241798033059e)) (q (w 0xb3c21a812c8027 0xbc0e580130436 0x18a00ac0330812 0x5400083cd00b2) (w 0x6c17980130436 0x94406580c501a2 0xb3c010802f000a 0xcc00684090592)))) (q (q (q (w 0x102401781ca8003 0x8dc00440138066 0x4b40008033002e 0x1b2000c00d059e) (w 0x3b407780c70062 0x33407d806c801b 0x340598012802b 0x55c108801501da)) (q (w 0x51c0f681590022 0x102416482f30036 0x84000820b059e 0x3612880050066) (w 0x6b415b8165006d 0x8e41d380290016 0x3402c400b84a2 0x5640ab82f30016))) (q (q (w 0x8400181ed04a2 0x82c01984090592 0x4fc11b40038002 0xfba005c0030012) (w 0x8e40c782ab01fa 0x94412a80250016 0x4010803303da 0x4b4002800305fa)) (q (w 0x6000820b059e 0xca001c01f02cd 0x24000818902c2 0x3600f816c8017) (w 0x1f2005c00b0012 0xa8c007809f00ea 0x7c1338005004e 0xcc000800b0012))))) (q (q (w 0x95c00380088003 0x7c00c837c800b 0x36c08b40078012 0x4003400b803e) (w 0x1e15f81208003 0x22005c2bf0015 0x71c00240118046 0x1a000c00f0002)) (w 0x2c0ab801d0022 0x4001800d02ae 0x12 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h136
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2170,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z777,(R Z2644 u123 123),Z777,Z777⟩,⟨Z1217,Z3756,Z1217,Z1217⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4050,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z233 65),Z2229,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z817,(R (R Z2752 u119 119) u125 125),Z817,Z817⟩,⟨(R Z1388 u95 95),Z3931,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1795,Z4075,Z1795,Z1795⟩⟩,⟨⟨Z388,Z2329,Z388,Z388⟩,⟨Z963,(R (R (R Z2934 u59 59) u61 61) u185 185),Z963,Z963⟩,⟨(R u84 Z1438 84),(R Z3972 u79 79),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u98 Z1942 98)⟩,⟨⟨Z558,(R u111 Z2465 111),Z558,Z558⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4026,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2051⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z783,Z2652,Z783,Z783⟩,⟨Z1228,Z3900,Z1228,Z1228⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z4055 u109 109),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z2242,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z823,(R u126 Z2793 126),Z823,Z823⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3940 u79 79),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z4137,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u65 Z447 65),(R u126 Z2371 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2959 u123 123) u125 125),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1479,(R Z3978 u79 79),Z1479,Z1479⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨(R Z563 u79 79),Z2499,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1158,(R (R Z3118 u123 123) u128 128),Z1158,Z1158⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4032,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,Z2059⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u111 Z2203 111),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z790,(R u84 Z2693 84),Z790,Z790⟩,⟨Z1274,Z3909,Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z4063,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z329,Z2261,Z329,Z329⟩,⟨(R u84 Z948 84),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1404,(R Z3963 u79 79),Z1404,Z1404⟩,Z1852⟩,⟨⟨Z518,(R u127 (R u111 Z2414 111) 127),Z518,Z518⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2965,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨(R (R Z1497 u95 95) u125 125),Z4018,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R Z2007 u119 119)⟩,⟨⟨Z622,(R (R Z2538 u81 81) u114 114),Z622,Z622⟩,⟨(R (R Z1180 u95 95) u119 119),(R u126 Z3220 126),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4038,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩,(R Z2112 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u111 Z2214 111),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z795,(R (R (R Z2724 u55 55) u61 61) u181 181),Z795,Z795⟩,⟨(R (R Z1286 u81 81) u90 90),Z3923,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z1763,(R Z4069 u109 109),Z1763,Z1763⟩⟩,⟨⟨(R Z347 u79 79),Z2275,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 Z952 84),(R (R Z2907 u119 119) u128 128),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1427,(R Z3968 u79 79),Z1427,Z1427⟩,Z1905⟩,⟨⟨Z541,(R (R (R Z2456 u47 47) u64 64) u176 176),Z541,Z541⟩,⟨Z1063,(R u126 Z3003 126),Z1063,Z1063⟩,⟨(R u126 Z1536 126),Z4022,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2021⟩,⟨⟨Z701,(R (R (R Z2615 u55 55) u59 59) u179 179),Z701,Z701⟩,⟨(R u84 Z1213 84),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4045,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z2191 u47 47) u59 59) u171 171),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,(R (R Z2645 u119 119) u123 123),Z779,Z779⟩,⟨(R u84 Z1225 84),Z3773,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4052,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2230,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z819,Z2753,Z819,Z819⟩,⟨(R (R Z1389 u95 95) u123 123),Z3934,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1796,Z4076,Z1796,Z1796⟩⟩,⟨⟨(R u65 Z440 65),Z2333,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R Z1443 u90 90),(R Z3975 u79 79),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u98 Z1943 98)⟩,⟨⟨(R Z559 u79 79),(R u111 Z2468 111),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1562 31) 63),Z4028,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,Z2053⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u111 Z2197 111),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z2681,Z784,Z784⟩,⟨Z1235,Z3901,Z1235,Z1235⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4056,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z300,Z2252,Z300,Z300⟩,⟨(R Z825 u79 79),(R (R Z2802 u86 86) u114 114),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨Z1394,Z3943,Z1394,Z1394⟩,⟨(R u98 Z1837 98),Z4156,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u65 Z449 65),(R u126 Z2374 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2960 u123 123) u125 125),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1490,(R Z3979 u79 79),Z1490,Z1490⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩,⟨⟨Z598,Z2513,Z598,Z598⟩,⟨(R Z1176 u95 95),(R (R Z3119 u123 123) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4034,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2076⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2205,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z792,Z2700,Z792,Z792⟩,⟨Z1277,Z3918,Z1277,Z1277⟩,⟨(R u98 Z1739 98),Z4066,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z332,Z2265,Z332,Z332⟩,⟨(R u84 Z949 84),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1413,(R Z3964 u79 79),Z1413,Z1413⟩,Z1866⟩,⟨⟨Z519,(R u127 (R u111 Z2416 111) 127),Z519,Z519⟩,⟨(R u84 Z1021 84),(R u126 Z2992 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1499 u95 95) u125 125),Z4019,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2011⟩,⟨⟨Z650,(R (R Z2539 u81 81) u114 114),Z650,Z650⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z3221 126),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1606,Z4039,Z1606,Z1606⟩,(R u98 Z2145 98)⟩⟩,⟨⟨⟨Z139,(R Z2220 u123 123),Z139,Z139⟩,⟨Z796,(R (R Z2747 u119 119) u125 125),Z796,Z796⟩,⟨Z1341,Z3924,Z1341,Z1341⟩,⟨Z1779,Z4070,Z1779,Z1779⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R Z2299 u47 47) u61 61) u173 173),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u84 Z953 84),(R (R Z2909 u119 119) u128 128),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u84 Z1428 84),(R Z3969 u79 79),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u98 Z1932 98)⟩,⟨⟨Z546,(R (R (R Z2458 u47 47) u64 64) u176 176),Z546,Z546⟩,⟨Z1064,(R (R Z3015 u90 90) u114 114),Z1064,Z1064⟩,⟨(R u126 Z1542 126),Z4023,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2031⟩,⟨⟨Z713,Z2636,Z713,Z713⟩,⟨(R u84 Z1214 84),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1655 u95 95) u128 128),Z4046,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z781,(R (R Z2646 u119 119) u123 123),Z781,Z781⟩,⟨(R u84 Z1226 84),Z3895,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z4053,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z238 65),Z2231,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z820,(R u126 Z2781 126),Z820,Z820⟩,⟨(R (R Z1390 u95 95) u123 123),Z3936,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1826 98),Z4077,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u65 Z443 65),(R u126 Z2367 126),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2946,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1447,(R Z3976 u79 79),Z1447,Z1447⟩,(R u98 Z1948 98)⟩,⟨⟨(R Z560 u79 79),(R u111 Z2470 111),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1563 31) 63),Z4030,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2054⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2200,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z786,(R u84 Z2682 84),Z786,Z786⟩,⟨Z1248,Z3902,Z1248,Z1248⟩,⟨(R u98 Z1730 98),Z4060,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z309,Z2255,Z309,Z309⟩,⟨(R Z827 u79 79),Z2859,(R Z827 u79 79),(R Z827 u79 79)⟩,⟨Z1400,Z3944,Z1400,Z1400⟩,⟨(R u98 Z1839 98),Z4163,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u126 Z2375 126),(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2961 u123 123) u125 125),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3981,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R u111 Z1993 111)⟩,⟨⟨Z612,Z2525,Z612,Z612⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z3120 u123 123) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4035,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2093⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u111 Z2207 111),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z793,(R (R (R Z2721 u55 55) u61 61) u181 181),Z793,Z793⟩,⟨Z1280,(R Z3919 u79 79),Z1280,Z1280⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z4067,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z342,Z2266,Z342,Z342⟩,⟨(R u84 Z950 84),Z2901,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u84 Z1425 84),(R Z3965 u79 79),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z1881⟩,⟨⟨Z522,(R u127 (R u111 Z2425 111) 127),Z522,Z522⟩,⟨Z1023,Z2994,Z1023,Z1023⟩,⟨Z1529,Z4020,Z1529,Z1529⟩,Z2019⟩,⟨⟨Z652,(R u34 (R u18 Z2551 18) 34),Z652,Z652⟩,⟨Z1182,(R u126 Z3222 126),Z1182,Z1182⟩,⟨Z1644,(R Z4040 u109 109),Z1644,Z1644⟩,(R u98 Z2148 98)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2223,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z797,(R (R Z2748 u119 119) u125 125),Z797,Z797⟩,⟨Z1370,Z3925,Z1370,Z1370⟩,⟨Z1792,Z4073,Z1792,Z1792⟩⟩,⟨⟨(R Z350 u79 79),(R (R (R Z2300 u47 47) u61 61) u173 173),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z960,(R (R Z2910 u119 119) u128 128),Z960,Z960⟩,⟨(R u84 Z1429 84),(R Z3970 u79 79),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u98 Z1936 98)⟩,⟨⟨Z548,(R (R (R Z2459 u47 47) u64 64) u176 176),Z548,Z548⟩,⟨Z1065,Z3071,Z1065,Z1065⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z4024 u109 109),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2043⟩,⟨⟨Z722,(R (R Z2641 u119 119) u123 123),Z722,Z722⟩,⟨(R u84 Z1215 84),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4047,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z782,Z2647,Z782,Z782⟩,⟨(R u84 Z1227 84),(R Z3897 u79 79),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4054,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2233,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z822,(R u126 Z2787 126),Z822,Z822⟩,⟨(R (R Z1392 u95 95) u123 123),Z3938,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1827 98),Z4135,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u65 Z446 65),(R u126 Z2369 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 (R u82 Z999 82) 84),Z2948,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1478,(R Z3977 u79 79),Z1478,Z1478⟩,Z1958⟩,⟨⟨(R Z561 u79 79),Z2488,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1156,Z3113,Z1156,Z1156⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4031,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2056⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u111 Z2201 111),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z787,(R u84 Z2691 84),Z787,Z787⟩,⟨Z1273,Z3903,Z1273,Z1273⟩,⟨(R u98 Z1735 98),Z4061,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z310,Z2257,Z310,Z310⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1401,Z3945,Z1401,Z1401⟩,(R u98 Z1840 98)⟩,⟨⟨Z512,(R Z2377 u109 109),Z512,Z512⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2964 u123 123) u125 125),(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R Z1496 u95 95) u125 125),Z4017,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R u111 Z2002 111)⟩,⟨⟨Z618,(R (R Z2537 u81 81) u114 114),Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z3122 u123 123) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z4037,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,Z2106⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u111 Z2209 111),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z794,(R (R (R Z2722 u55 55) u61 61) u181 181),Z794,Z794⟩,⟨(R (R Z1285 u81 81) u90 90),Z3922,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1746,Z4068,Z1746,Z1746⟩⟩,⟨⟨Z345,Z2269,Z345,Z345⟩,⟨(R u84 Z951 84),(R (R Z2906 u119 119) u128 128),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1426,(R Z3966 u79 79),Z1426,Z1426⟩,(R Z1900 u109 109)⟩,⟨⟨Z531,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z531,Z531⟩,⟨Z1038,(R u126 Z2997 126),Z1038,Z1038⟩,⟨(R u126 Z1530 126),Z4021,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2020⟩,⟨⟨(R (R Z666 u79 79) u109 109),Z2594,(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1202,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1202,Z1202⟩,⟨Z1649,Z4041,Z1649,Z1649⟩,(R u98 Z2151 98)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z2226,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z815,(R (R Z2750 u119 119) u125 125),Z815,Z815⟩,⟨Z1381,Z3929,Z1381,Z1381⟩,⟨Z1794,Z4074,Z1794,Z1794⟩⟩,⟨⟨(R Z351 u79 79),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z961,Z2912,Z961,Z961⟩,⟨(R u84 Z1437 84),(R (R Z3971 u79 79) u109 109),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u98 Z1937 98)⟩,⟨⟨Z554,(R (R (R Z2460 u47 47) u64 64) u176 176),Z554,Z554⟩,⟨Z1069,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1069,Z1069⟩,⟨(R u63 (R u31 Z1557 31) 63),Z4025,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2045⟩,⟨⟨(R (R Z746 u47 47) u143 143),(R (R Z2642 u119 119) u123 123),(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,⟨Z1216,Z3639,Z1216,Z1216⟩,⟨(R (R Z1657 u95 95) u128 128),Z4048,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R u98 Z2163 98)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
