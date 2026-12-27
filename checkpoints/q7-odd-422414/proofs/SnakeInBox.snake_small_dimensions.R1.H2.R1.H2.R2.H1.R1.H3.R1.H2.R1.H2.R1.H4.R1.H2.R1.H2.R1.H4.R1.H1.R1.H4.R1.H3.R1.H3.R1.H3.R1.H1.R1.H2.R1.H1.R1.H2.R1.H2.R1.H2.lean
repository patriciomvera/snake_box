import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2518804 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 3825639475) (lf 66526426882073) (lf 3506497)) (node (lf 116560313417877) (lf 103366643826842) (lf 12986944728738600517664) (lf 3506547)) (node (lf 15100813469) (lf 5973286921) (lf 129758144512170) (lf 15369207836)) (node (lf 12550791339) (lf 53331750363153) (lf 1974497) (lf 16643981379))) (node (node (lf 1269903) (lf 1499191) (lf 136903762043033) (lf 3359055)) (node (lf 101715631349911) (lf 1135011022027194524) (lf 860261) (lf 3408255)) (node (lf 1876141) (lf 12175328519691929477186) (lf 62129722695729) (lf 2064419)) (node (lf 12685025453) (lf 1728595) (lf 3293449) (lf 126458199326806))) (node (node (lf 1215997189231337478) (lf 100617260679318) (lf 120410617757850) (lf 3244381)) (node (lf 1794203) (lf 811075) (lf 127558852821158) (lf 126453501706256)) (node (lf 127005875314855) (lf 7315628109) (lf 203417436569650) (lf 12214362166)) (node (lf 96768768655502) (lf 6241820755) (lf 3309861) (lf 128657893703776))) (node (node (lf 114910844690577) (lf 136901614297241) (lf 139103053766813) (lf 3309929)) (node (lf 87971266216078) (lf 56630687883271) (lf 132506789404841) (lf 15369175064)) (node (lf 15637815465) (lf 114912858300615) (lf 1693419988130136120) (lf 123157785346106)) (node (lf 132503030849681) (lf 103366625961301253300994070) (lf 3359031) (lf 16913317990)))) (node (node (node (lf 4764852231) (lf 3825639445) (lf 66526963769417) (lf 3195205)) (node (lf 47832447000599) (lf 1548349) (lf 15101305041) (lf 3342709)) (node (lf 88521223381137) (lf 13490512009) (lf 1941613) (lf 136349911810076)) (node (lf 1053944579064430763) (lf 132505178595533) (lf 3195139) (lf 123159127523406))) (node (node (lf 1663131) (lf 11437260579666835947558) (lf 51133398278219) (lf 3539279)) (node (lf 7969822186296669536392) (lf 4228309039) (lf 1908965) (lf 3539327)) (node (lf 30239724216359) (lf 14698520779) (lf 1657386792527724592) (lf 113261375242286)) (node (lf 1433647) (lf 6107619411) (lf 3490065) (lf 16913186902))) (node (node (lf 13892722831) (lf 3825655833) (lf 53332555816989) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 1745097) (lf 1908841) (lf 16912613392)) (node (lf 126456052383911) (lf 14832771277) (lf 8121131093) (lf 123157516910646)) (node (lf 3288719401) (lf 5973385237) (lf 3309863) (lf 15435874405))) (node (node (lf 5570207763) (lf 33539064487979) (lf 9298167940976408625308) (lf 3457387)) (node (lf 10335993998) (lf 118211393167559) (lf 8855486620552901755048) (lf 136349643374616)) (node (lf 32438747504683) (lf 114363102478478) (lf 16980484317) (lf 128655343566906)) (node (lf 3691421747) (lf 119311441748119) (lf 3522871) (lf 136355548954736)))) (node (node (node (lf 9740205152083657170950) (lf 12685058227) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 10256777027746147745798) (lf 4094074909) (lf 1013430876934635680) (lf 3449251)) (node (lf 417827) (lf 14564270217) (lf 13429734148748914294828) (lf 12482723875)) (node (lf 7315234859) (lf 114912858284177) (lf 3326211) (lf 128656685744206))) (node (node (lf 11611021453) (lf 101717107957927) (lf 12765570287955625000986) (lf 3424599)) (node (lf 50031738707987) (lf 3825606689) (lf 56631493189671) (lf 100065222246416)) (node (lf 56628540203047) (lf 15772377291) (lf 16175145169) (lf 11677769774)) (node (lf 34637770711055) (lf 102157552558725185994768402) (lf 3277083) (lf 126458467762266))) (node (node (lf 1433743) (lf 3825541145) (lf 123709890978005) (lf 3162467)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 66527500755017) (lf 100065759117336)) (node (lf 3825606697) (lf 14832738445) (lf 1135041811574325428) (lf 128655075131446)) (node (lf 3288702993) (lf 16443416787) (lf 3244331) (lf 16108003440))) (node (node (lf 3422773267) (lf 11584834534455804051498) (lf 6376087639) (lf 3285391)) (node (lf 2214830097) (lf 117661570236615) (lf 59930565173323) (lf 100066027552796)) (node (lf 10994520702001000833058) (lf 53331750412365) (lf 1139544861982818492) (lf 13825065027)) (node (lf 32439284424723) (lf 118761685926038) (lf 3506491) (lf 32439284424723)))) (node (node (node (lf 1171597) (lf 12685058197) (lf 123709622509769) (lf 3342663)) (node (lf 14429905047) (lf 103916399599773) (lf 15436906723) (lf 3219847)) (node (lf 1417385) (lf 50033081294923) (lf 139104127639757) (lf 1876003)) (node (lf 7315365933) (lf 123709085556881) (lf 3482023) (lf 119861129461846))) (node (node (lf 25839664226311) (lf 828762948696850582) (lf 121510733439131) (lf 3211609)) (node (lf 14698127515) (lf 1441185969377509408) (lf 1612345298024710182) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 7315497035) (lf 7852548179) (lf 131953073193006)) (node (lf 11142112669538808283150) (lf 14631469267) (lf 3178789) (lf 16913219674))) (node (node (lf 1187857) (lf 101717107974297) (lf 139103053766869) (lf 3424615)) (node (lf 10805797007) (lf 56630687899719) (lf 108807456308923179341512744) (lf 117657945423896)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 66528305946681) (lf 12482797626)) (node (lf 7583703057) (lf 48934106587159) (lf 3457327) (lf 2064613))) (node (node (lf 10182981059645284720658) (lf 103916399648939) (lf 53332555800657) (lf 3482023)) (node (lf 6509830169) (lf 5973286983) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 11745468587) (lf 62127843434513) (lf 2072817) (lf 1876035)) (node (lf 102816619602099) (lf 53332287348821) (lf 3375425) (lf 102816619602099))))) (node (node (node (node (lf 2617319431) (lf 4094074931) (lf 66526963769429) (lf 3522881)) (node (lf 1237015) (lf 103366643761306) (lf 12986944728738600452128) (lf 3539315)) (node (lf 10805780625) (lf 14027399367) (lf 1062978719843958954) (lf 126454307012636)) (node (lf 129205167055019) (lf 62127843385361) (lf 138555110064352) (lf 2064451))) (node (node (lf 1400975) (lf 31339772796967) (lf 123709622493337) (lf 3440975)) (node (lf 119309428072601) (lf 516155) (lf 893029) (lf 3441023)) (node (lf 1876149) (lf 120410416455883) (lf 62129454063665) (lf 100067235512366)) (node (lf 15906250925) (lf 50033618231379) (lf 3162383) (lf 128657222615126))) (node (node (lf 1216014781417381894) (lf 1515577) (lf 1810525) (lf 3342685)) (node (lf 14698373275) (lf 630857) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 127005875364007) (lf 14027432139) (lf 203417436438578) (lf 113261912113206)) (node (lf 96218677297294) (lf 7852433491) (lf 3326245) (lf 131956428636256))) (node (node (lf 7674566190327676371080) (lf 833265998702641304) (lf 123709890928797) (lf 3342697)) (node (lf 10738679958) (lf 98530627489893313900199942) (lf 136904835915977) (lf 126454038577176)) (node (lf 15637881001) (lf 114912858267791) (lf 1693419987324829752) (lf 12483076154)) (node (lf 1080961228892078224) (lf 12617996333166656897046) (lf 3408183) (lf 131957099724906)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 53332287234073) (lf 3227973)) (node (lf 47832446984211) (lf 4094124085) (lf 123709890896033) (lf 3252619)) (node (lf 1008894837687255184) (lf 14564335817) (lf 62129722712141) (lf 16912711708)) (node (lf 3288703019) (lf 114912858316945) (lf 3227907) (lf 13825253454))) (node (node (lf 1663147) (lf 11437260579666835947542) (lf 51133398212635) (lf 3162451)) (node (lf 7969822190145161576584) (lf 4094107697) (lf 1941733) (lf 83572547584016)) (node (lf 56628003282983) (lf 129207314800843) (lf 1657386792259289136) (lf 117659421818926)) (node (lf 26941189349391) (lf 50033618214931) (lf 3277077) (lf 123159932829786))) (node (node (lf 11745239183) (lf 8120639543) (lf 53332555767837) (lf 3490145)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 66528037642343) (lf 85772107743256)) (node (lf 1384489) (lf 15906513101) (lf 8121131061) (lf 12214640694)) (node (lf 3288719377) (lf 7852499029) (lf 3326247) (lf 15436914790))) (node (node (lf 1812127763) (lf 33539064487963) (lf 6510338139) (lf 3178861)) (node (lf 1318945) (lf 127007486189767) (lf 9150634525732254580904) (lf 16912678936)) (node (lf 58827026571307) (lf 114363102445710) (lf 16980484285) (lf 131953878499386)) (node (lf 32439150206995) (lf 119311441649815) (lf 3326265) (lf 16913399920)))) (node (node (node (lf 110511187435657) (lf 12148170901) (lf 123709622509781) (lf 3162439)) (node (lf 12282175639) (lf 11658617006051033448476) (lf 1859683) (lf 3506553)) (node (lf 811043) (lf 15638012041) (lf 139104396091627) (lf 13825064995)) (node (lf 4094042157) (lf 132506252353743) (lf 3350935) (lf 131955220676686))) (node (node (lf 11611119757) (lf 101717107957911) (lf 12765570287955624935450) (lf 3473751)) (node (lf 1270064574820999186) (lf 1441185969646010416) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 56628003266567) (lf 1679437) (lf 16175145137) (lf 15369355310)) (node (lf 11142112670088899674150) (lf 120410953392339) (lf 3375389) (lf 128657491050586))) (node (node (lf 1695887) (lf 8120639529) (lf 123709890977997) (lf 3342691)) (node (lf 8117414157133615939724) (lf 1630279) (lf 66527500754985) (lf 102264782405656)) (node (lf 7046832169) (lf 1695823) (lf 2039929) (lf 131953610063926)) (node (lf 7583703085) (lf 14295916693) (lf 3309867) (lf 16643981413))) (node (node (lf 5570453523) (lf 11584834534455804051482) (lf 6376087631) (lf 3375473)) (node (lf 6509830173) (lf 126457663258823) (lf 59930564976683) (lf 102265050841116)) (node (lf 10994736874783114616866) (lf 53331750412361) (lf 778303) (lf 14362001475)) (node (lf 3959873587) (lf 118761685827734) (lf 3522875) (lf 3959873587)))) (node (node (node (lf 1269901) (lf 16443220149) (lf 123709622509721) (lf 3162443)) (node (lf 117659959230615) (lf 139100906021037) (lf 15705342179) (lf 3416479)) (node (lf 1482921) (lf 58829174317131) (lf 9298240007367613317292) (lf 15435874339)) (node (lf 11879686315) (lf 123709085524113) (lf 3514795) (lf 123159664394326))) (node (node (lf 43431850270727) (lf 101167352135846) (lf 120960977617098) (lf 3359067)) (node (lf 12550643867) (lf 581699) (lf 128108608413863) (lf 119856431841296)) (node (lf 88859811120682653817520134) (lf 6241787981) (lf 7852548147) (lf 136351119769646)) (node (lf 792729753094504590) (lf 14631485651) (lf 3195173) (lf 15033213024))) (node (node (lf 44533509398541) (lf 136901614297269) (lf 121510733455517) (lf 3457383)) (node (lf 10805764239) (lf 56630687948871) (lf 108807751456828358694338600) (lf 119856968712216)) (node (lf 11342766217) (lf 12322848423588720623630) (lf 66527500640313) (lf 113262180548666)) (node (lf 97318524526737) (lf 52232775720983) (lf 3506479) (lf 128658296356966))) (node (node (lf 99516339658901) (lf 103916399648923) (lf 53332555800609) (lf 3506545)) (node (lf 6509830161) (lf 7047028807) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 129204361732267) (lf 62128917192781) (lf 2072801) (lf 15435874371)) (node (lf 12215287987) (lf 53332287348809) (lf 3408193) (lf 12215287987))))) (node (node (node (node (lf 1543626759) (lf 7852171315) (lf 53332287332377) (lf 3547567)) (node (lf 30238247673863) (lf 846779546229620890) (lf 12986944728738332016672) (lf 3277173)) (node (lf 15100813465) (lf 14564270279) (lf 129758144315562) (lf 128653330300956)) (node (lf 15772016811) (lf 62128917192721) (lf 3162371) (lf 117661569302606))) (node (node (lf 1663119) (lf 31339772796951) (lf 123709622395033) (lf 3457359)) (node (lf 6789122479188201341064) (lf 516151) (lf 958565) (lf 3473791)) (node (lf 125356406571176) (lf 13893214411) (lf 1657386792527921232) (lf 102266258800686)) (node (lf 15906349229) (lf 6107603027) (lf 3211535) (lf 131955757547606))) (node (node (lf 1187983) (lf 3825655861) (lf 53332555817045) (lf 3318163)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 127558852591782) (lf 131951059927056)) (node (lf 100067236446375) (lf 14832738507) (lf 203416228479026) (lf 117659958689846)) (node (lf 1450033) (lf 6241853525) (lf 3162407) (lf 136354475212896))) (node (node (lf 7674638247921714299016) (lf 1116994424628740264) (lf 123709890863261) (lf 3359083)) (node (lf 10738679950) (lf 98531217785703672605851654) (lf 136904835915945) (lf 128653061865496)) (node (lf 15637749897) (lf 114363102478534) (lf 16712016057) (lf 15369453626)) (node (lf 1466419) (lf 12617996333166656798742) (lf 3424567) (lf 136355146301546)))) (node (node (node (lf 4764917767) (lf 93091568025198314593337364) (lf 66526963769369) (lf 3260741)) (node (lf 47832446984199) (lf 4094124077) (lf 15101304993) (lf 3375481)) (node (lf 319523) (lf 15638077641) (lf 62129722712109) (lf 11677319203)) (node (lf 4094009387) (lf 123709085573321) (lf 3260675) (lf 15369617486))) (node (node (lf 909820593553129612) (lf 11437260579666835849238) (lf 50033349713947) (lf 3359063)) (node (lf 1269787) (lf 4094107681) (lf 2007269) (lf 85771570872336)) (node (lf 56628540153895) (lf 14698537163) (lf 16175177937) (lf 119858445107246)) (node (lf 26941189316623) (lf 5839151123) (lf 3162391) (lf 14630559834))) (node (node (lf 13892722831) (lf 3825639449) (lf 53332555702301) (lf 3514795)) (node (lf 121508719763613) (lf 1745101) (lf 62129454243913) (lf 10200834072)) (node (lf 3288670247) (lf 14027432077) (lf 66528305913909) (lf 15369420854)) (node (lf 7583703087) (lf 14564368595) (lf 3162411) (lf 15705350250))) (node (node (lf 3422740499) (lf 33539064422427) (lf 6510338135) (lf 3244397)) (node (lf 2214830105) (lf 127008023060679) (lf 9150666052578913616040) (lf 10469269532)) (node (lf 58827831877675) (lf 113813011087502) (lf 16980353213) (lf 136351925076026)) (node (lf 3959857203) (lf 118211661586583) (lf 3359035) (lf 16913465464)))) (node (node (node (lf 109962438246537) (lf 16443154611) (lf 136903762043093) (lf 3211591)) (node (lf 14429659287) (lf 103916399665309) (lf 7181492323) (lf 3539321)) (node (lf 368681) (lf 8560262142083443769480) (lf 132507057873101) (lf 14362001443)) (node (lf 3288702989) (lf 123709085573265) (lf 3416479) (lf 136353267253326))) (node (node (lf 13758603405) (lf 101717107859607) (lf 12765570287405265141786) (lf 3490135)) (node (lf 1286299) (lf 1441185969646010400) (lf 1612345848116297766) (lf 9664225296)) (node (lf 56628540137479) (lf 5436448843) (lf 132506789224625) (lf 126455514972206)) (node (lf 11142112670088899674126) (lf 119861130461395) (lf 3490077) (lf 131956025983066))) (node (node (lf 13892968591) (lf 8120639513) (lf 139103322218715) (lf 3359079)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 66528037642313) (lf 10201096216)) (node (lf 7046897705) (lf 44535523139655) (lf 66528306077785) (lf 136351656640566)) (node (lf 3288670225) (lf 14832803989) (lf 3359023) (lf 16644874360))) (node (node (lf 46732801122323) (lf 11584834534455803985946) (lf 6376054863) (lf 3441009)) (node (lf 2214797329) (lf 126458200129735) (lf 1630362445917470794) (lf 10469531676)) (node (lf 10994736881380184383522) (lf 62128917192783) (lf 25636356158) (lf 14630469699)) (node (lf 3691405331) (lf 118211594469526) (lf 3277117) (lf 3691405331)))) (node (node (node (lf 1400973) (lf 16443154581) (lf 136903762043081) (lf 3244363)) (node (lf 1253401) (lf 139100906021021) (lf 1876069) (lf 3359103)) (node (lf 1876137) (lf 58829979639883) (lf 1974385) (lf 16107044899)) (node (lf 12684992683) (lf 8855378520966094717072) (lf 3547567) (lf 14362124374))) (node (node (lf 43433863553039) (lf 101167352135830) (lf 120960977617050) (lf 3391835)) (node (lf 14698127515) (lf 614467) (lf 127008828350631) (lf 123154966773776)) (node (lf 100617059377319) (lf 7315529805) (lf 7852417075) (lf 16912859182)) (node (lf 96768768688294) (lf 1744981) (lf 3227941) (lf 15369764960))) (node (node (lf 82209907429036952849072140) (lf 101717107875993) (lf 139103053766861) (lf 3506535)) (node (lf 10403111055) (lf 47834057990151) (lf 108807751488355205353373736) (lf 123155503644696)) (node (lf 15637749927) (lf 12322848423588720590862) (lf 1693419988130267224) (lf 117660227125306)) (node (lf 132503030849709) (lf 47834326425623) (lf 3522863) (lf 131956831289446))) (node (node (lf 117108525703317) (lf 846779546229620890) (lf 53332555735073) (lf 3391859)) (node (lf 10805813401) (lf 5973352521) (lf 129207851638955) (lf 123155772080156)) (node (lf 12550774955) (lf 62127843418129) (lf 2040049) (lf 15704342595)) (node (lf 12483723443) (lf 66526963769431) (lf 3440961) (lf 12483723443))))) (node (node (node (node (lf 2617368583) (lf 4094107701) (lf 66526426865689) (lf 3178821)) (node (lf 47830433718279) (lf 102816283967642) (lf 15101305049) (lf 3309941)) (node (lf 15100813457) (lf 15638012103) (lf 129207784521898) (lf 131951865233436)) (node (lf 15772115115) (lf 123709085573325) (lf 3187075) (lf 119860592590926))) (node (node (lf 1400987) (lf 30239992635415) (lf 1794139) (lf 3490127)) (node (lf 7969822190145161576596) (lf 516143) (lf 1876195) (lf 3506559)) (node (lf 1368103) (lf 129207314784459) (lf 1657386792527921200) (lf 11677491246)) (node (lf 15906218125) (lf 5704933395) (lf 3244303) (lf 136353804124246))) (node (node (lf 11745239183) (lf 3825655849) (lf 53332555817037) (lf 3375457)) (node (lf 1286173) (lf 1679561) (lf 127008761233574) (lf 136349106503696)) (node (lf 126455515512999) (lf 15906480331) (lf 2007157) (lf 119858981978166)) (node (lf 3288719405) (lf 7852466261) (lf 3211559) (lf 16913268832))) (node (node (lf 7674638256168252850312) (lf 1116994424494424216) (lf 9298154428528259072156) (lf 3391851)) (node (lf 10738647182) (lf 98531217821732469624815622) (lf 128108608430249) (lf 131951596797976)) (node (lf 1400875) (lf 936862535504150670) (lf 1121530463204868280) (lf 126456320278586)) (node (lf 32439284441139) (lf 12617996332616565440534) (lf 3473719) (lf 16913350762)))) (node (node (node (lf 4765048839) (lf 12416622771) (lf 66526426767385) (lf 3293509)) (node (lf 10256632912558071889926) (lf 4094124061) (lf 15101206689) (lf 3424633)) (node (lf 352291) (lf 15638143177) (lf 13429720636300764741676) (lf 12214255651)) (node (lf 3020251149) (lf 132505178595529) (lf 3293443) (lf 126457662455886))) (node (node (lf 1155085) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3408215)) (node (lf 50031738724379) (lf 4094042145) (lf 1892455) (lf 95667175669776)) (node (lf 30239724199943) (lf 15772278987) (lf 16175177905) (lf 123156980039726)) (node (lf 25841409253391) (lf 6107586579) (lf 3277079) (lf 15369715802))) (node (node (lf 113811198713999) (lf 8120639541) (lf 12839352759550854397980) (lf 3539297)) (node (lf 121508719730837) (lf 1876173) (lf 62129454243881) (lf 95667712540696)) (node (lf 3825541159) (lf 15906611405) (lf 13724918087123332661300) (lf 126456051843126)) (node (lf 62125695688721) (lf 14832804051) (lf 3195179) (lf 16107044965))) (node (node (lf 5570224147) (lf 32439015923739) (lf 6510338127) (lf 3342701)) (node (lf 53328528777241) (lf 127008023109831) (lf 1925227) (lf 95667980976156)) (node (lf 58827831894059) (lf 1712209) (lf 139104664395965) (lf 16912957498)) (node (lf 3557187603) (lf 118761685926086) (lf 3391803) (lf 3557187603)))) (node (node (node (lf 109962438312073) (lf 12685090997) (lf 119311441764505) (lf 3293511)) (node (lf 118209782161559) (lf 139100906021045) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1663051) (lf 132507057873069) (lf 15033172003)) (node (lf 7315267629) (lf 132505178595473) (lf 3449251) (lf 16913121358))) (node (node (lf 1171471) (lf 100617327796375) (lf 121510733439179) (lf 3539287)) (node (lf 12550643867) (lf 1441185969645944864) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 88858040197222780681601030) (lf 6241755211) (lf 16174948529) (lf 128654538260526)) (node (lf 11142112670088899641358) (lf 14363033811) (lf 3522845) (lf 136354072559706))) (node (node (lf 13892968591) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3408231)) (node (lf 10805797015) (lf 56630151028807) (lf 66528037642281) (lf 113259898847256)) (node (lf 11879653543) (lf 44535523106831) (lf 66528306077753) (lf 16912924726)) (node (lf 7583703081) (lf 1761367) (lf 3408175) (lf 2064485))) (node (node (lf 29139004497941) (lf 11584834533905444192282) (lf 1843297) (lf 3457393)) (node (lf 53328528744465) (lf 5436416071) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 102816082665643) (lf 53331750412305) (lf 2072825) (lf 15033172035)) (node (lf 3959840787) (lf 1777753) (lf 3350935) (lf 3959840787)))) (node (node (node (lf 1663117) (lf 9002857885867424759956) (lf 119311441666201) (lf 3342667)) (node (lf 48932092846101) (lf 139100905971869) (lf 827491) (lf 3383707)) (node (lf 1482925) (lf 12175328513094859710530) (lf 62129722695761) (lf 16643981347)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 3383707) (lf 15369683030))) (node (node (lf 43433863536647) (lf 101167352037526) (lf 120960977551514) (lf 3490139)) (node (lf 1532059) (lf 680003) (lf 127558852821190) (lf 15369109520)) (node (lf 127005338443943) (lf 5436448781) (lf 203417436569682) (lf 102266795671606)) (node (lf 96768768688270) (lf 5973385299) (lf 3260709) (lf 126458870415456))) (node (node (lf 82209907429036952849072136) (lf 136901614297257) (lf 121510733389981) (lf 3211625)) (node (lf 87971266216078) (lf 56630151012359) (lf 136905372803303) (lf 10201374744)) (node (lf 12416589993) (lf 12322848423038629232654) (lf 1693419988130267192) (lf 119859250413626)) (node (lf 97318524493969) (lf 12617996333166656897094) (lf 3391797) (lf 136354877866086))) (node (node (lf 116560313385109) (lf 103366643826858) (lf 12986944728738600517712) (lf 3424627)) (node (lf 10805813393) (lf 7047159881) (lf 129758144512202) (lf 10469810204)) (node (lf 129205167038635) (lf 62128917192777) (lf 2040033) (lf 16107044931)) (node (lf 12483739827) (lf 53332287348761) (lf 3473729) (lf 12483739827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aba3f7c4a30a1d 0xd623f8c1d9039a 0x12d23f9c37508de 0xb423fac10d0226) (w 0xdbc1b447f78616 0xdb418183688ff3 0x1ff634f86548ff7 0x1ffe3df84cb0f89)) (q (w 0x17e2400c40d0dc5 0x103437348038d3e 0xda2402c7e90f86 0x180a403c04f0716) (w 0x20043df46038b3a 0x1a4434748018fbe 0x19d2405c5fd1013 0xae233ac68f0d22))) (q (q (w 0x107c168480d83b2 0x204634f85d4901f 0x204e15382a50e45 0x1a3c40ac6910c91) (w 0x132c2ae468f890a 0x167c34e8574902f 0x206e34f868c9033 0x1a7240ec69f0c8d)) (q (w 0x15d4323881f8d3e 0x1a32411c4851043 0x1a7c2f648258ffa 0x1f741c286c0904f) (w 0x20ae2cc865a9053 0x207c346482d8972 0x1752417c575103f 0x206c2f045d59006)))) (q (q (q (w 0x20c6195843a9037 0x13b2419c2430479 0xd0c3fb483582ba 0x1a7c33947f786d6) (w 0xb4241cc69d106f 0x19b241dc38b0722 0x143c2de883d8d16 0x143c41e860a907f)) (q (w 0x19342d4450f858a 0x20f60c181c28b53 0xae2420c1310365 0x11243834843839a) (w 0x1a9c2ba48458f6a 0x2126169836c908f 0x1cfa425c28f0e0d 0x1e62426c2a3054a))) (q (q (w 0x1eaa427c46b08da 0x213e427879b08e2 0x10fa3fbc7f706d9 0xcb4428c36d0042) (w 0x21560b781b490a7 0xa9c42bc2a30e49 0x216e2ad852a90b3 0x191c33982b9090a)) (q (w 0xbbc3d8485d8bf2 0x41c073485f8f32 0x218e04c80e890c3 0x13aa432c24b0451) (w 0xfca275c3070976 0x1952185c3030616 0xe241684655906e 0x6da41bc30305e6))))) (q (q (q (q (w 0x1302433c5990bb2 0x15e43e348698286 0x21b62bd86ea90d7 0x39a437c09501c5) (w 0x21bc3954871812a 0x24c04a874490e7 0x15c072487581c6 0x21e6028872290ef)) (q (w 0xada43dc0510e79 0x1934325487d8546 0x1892440c60110ff 0x193431346258cf2) (w 0x1792441c5db0c4f 0x1a7c31d45978b2e 0x166e2cd85f08bcb 0x18fa31dc69b0bdd))) (q (q (w 0x19c42df459b8b36 0x1e603c81170b56 0x170c16285930c21 0x22161c682d08b57) (w 0x2212443c2ef06c9 0x1a8c2ba488588a6 0x1174191843e8d47 0x105e20b880e9113)) (q (w 0x203e39680570f0d 0x222e23984750f31 0x1762446c0530f0d 0x219c2ff488f8b32) (w 0x2246029878890cf 0x224423680530f09 0x11bc23a879a9127 0xb2449c893112b)))) (q (q (q (w 0x1cba44bc789065a 0xb4244cc72b08da 0x11ac3dc489b870e 0x1a7c2f0489d8f8e) (w 0x8b4450c5f9113f 0x229634886309147 0x1a92316c69f0c59 0x15d42ec88a78cf2)) (q (w 0x1772454c1b70bb3 0x229431145dd8b3a 0x1d1412587a68c47 0x22b60a182409157) (w 0x1d52457c45d05a1 0x22c63a4874507fa 0x9ca459c62d0c8d 0x17b62fc859f0bda))) (q (q (w 0x92c3e248b590fa 0x39245cc749116f 0x22f605f88bb80a6 0x6fa45fc57b0ead) (w 0x1e7c09248c180ae 0x231630382c49187 0x170a463c7d90249 0x18442c9c1170b26)) (q (w 0x70a2e1c2c50412 0x19f42a148c980aa 0xcb421f48cb8b2a 0x233e2bd87ec919b) (w 0xdb2468c05101c9 0x9fa469c44107da 0x120a46ac281004e 0x220415b48d79042)))))) (q (q (q (q (q (w 0x236e06180e891b3 0x23763b0846d0eb9 0x1ca246fc1810e5d 0x3a2470c05300a2) (w 0x239605f88e380a2 0x191c2cf862106b9 0x23a602b80e891cf 0x9ca41fc83f022d)) (q (w 0x219c15b48eb83e6 0x188634f862091db 0x1a6c31e48ef8c8e 0x18ca478c62f0c7b) (w 0x23ce1f284b71056 0x8641ea80cf0101 0xdac0128364819f 0x23d6196843a87ab))) (q (q (w 0xac47bc1430385 0x1541b5836905ea 0x23ee1d487b091f3 0x1a7247ec28f0e15) (w 0x200e2ba82b71006 0x23fe3b3828f0e05 0x12da480c1810385 0x195429549038996)) (q (w 0x241e24a87c0920b 0x6fa040c2130101 0x242e02a89098302 0x19da353c64d0d4d) (w 0xff439d490d8b32 0x694282490f8e56 0xd2c28d4911833a 0xb341cf434b8956)))) (q (q (q (w 0x1a7c33249138592 0x1a7e0e582b88ccb 0x15cc0e588670571 0x19fe348867e90cf) (w 0x25448ac0fd01c5 0x1a0e2ce8682922f 0x13409888670d75 0x11bc2358787101e)) (q (w 0x334150480f806e 0x246e09888669233 0xa0248ec68d0ac5 0xad248fc20f042e) (w 0x11cc3d545ed8bda 0x1a5c2c249218f12 0x45c00085b91247 0x1582493c16b124b))) (q (q (w 0x1a6c33e49298a92 0x206e40d82289257 0x195a496c16f0371 0x151425c867d0d36) (w 0xc4618880148cfb 0x17560da85d5056d 0x16162c385850001 0x195a2c3c30305e9)) (q (w 0x7cc13846578c76 0xdb42c38368925f 0x24c624a84fa8b0f 0x8aa499c3cf08d1) (w 0x167c2f0893583e6 0x92c374459f8bf2 0x5bc39d45e18492 0x11bc3a149378eda))))) (q (q (q (q (w 0x11bc3ca49398e92 0x11bc3e3493b8f8a 0x11bc3c3493d8f2e 0x8b2490c92108d6) (w 0xe3c168493f8262 0x15cc0f98276871f 0x16762ce85f29283 0x12622f9c1310971)) (q (w 0x16642f34499894e 0x7cc14387609287 0xa4283494583ca 0x942834947804e) (w 0x11b43c249498046 0x213c195894b8f12 0x92c15c494d912a 0x25462658562929f))) (q (q (w 0x17fa289c5130a01 0xa3c2f645998b32 0x17bc4a045ed8ae6 0x16662cc86768bdf) (w 0x15122f6c1f30bd9 0x1164457467783e6 0x22be44a894a88b3 0x252e15a88a10455)) (q (w 0x6fa334c6790cd1 0x6fa33cc19d0342 0x250c32d495382ae 0x12e432b89409287) (w 0x199e34d86668caf 0x9c24a0c4950971 0x116421f49558b3a 0x2566026810a92af)))) (q (q (q (w 0x1d824adc0531271 0x22324aec75b08de 0x24841a9889108d6 0x1efc23587b0911b) (w 0x175c2ca85ee92bf 0x1efc237878e8b2b 0x2586125893a8bdf 0x186a315c6970c55)) (q (w 0x1144442461b8d2e 0x258e2648562910b 0x1b12406c5731019 0x7344b2c7390396) (w 0x1fc44b249678352 0xfc418282f292cb 0xba41f9496987ea 0x1a4432c496b8832))) (q (q (w 0x51c0ac823c8cb3 0x25b6177836c8d23 0xda24b7c453087d 0x114c16849718042) (w 0x25d602b836892e7 0x12542f486830a89 0xd1421e4683845e 0x25de08f81e2868b)) (q (w 0x25e6209841905a1 0x99a4bdc1e50481 0x11444b9497d8232 0x25fe24680e492e7) (w 0xda24c0c36107dd 0x26164bf89838052 0x12da4c3c3cf0771 0x70a32ac52b0caa))))))) (q (q (q (q (q (q (w 0xe3444d4989830a 0x262e02b836c9137 0x181a348c6910481 0x181e16280011246) (w 0x248e0f381f11249 0x132c09889050969 0x263602280e4920b 0x263e36b84730db5)) (q (w 0x222c3c384710f09 0x16ae2d581169117 0x264635c84750d6d 0x264e3d284750f25) (w 0x3922cfc59f0571 0x1f024cac045020e 0x1cba4cbc79108de 0x12024ccc72908de))) (q (q (w 0xe1424248d991b2 0x19ee326867a9337 0xd9245ac28f1169 0x228415c499d8656) (w 0x6fc4b248a18456 0xd14220499f838a 0x268625e8498868b 0x207e2ba881f0ac1)) (q (w 0x1a824d1c8210901 0xc6430349a58c7a 0x10f4014843a934f 0x13ec13785449353) (w 0xf9445984849357 0xeac1d18606935b 0x109421182d08747 0x85410d827e8757)))) (q (q (q (w 0x103434785628847 0x15dc3e244258996 0xfd24d7c7c70d1f 0x254c0e149b185de) (w 0x26ce2bd82a092a7 0x15d24b8c02912e1 0x17dc30f46a18d42 0xc7e000831f0b22)) (q (w 0x39a28cc51909fd 0x26d6026861f8206 0xda2325c67b0c95 0x40c06f467b865a) (w 0x23bc1ac40df808a 0x205424049b7890a 0xdd429246318c62 0x26e622489a2902b))) (q (q (w 0x12024ddc3730909 0x1a9c31a49bd881a 0xa7437746a78aea 0x14924dfc4490e7a) (w 0x184416249c18c96 0x15d4453865a8c23 0x196e39c84cb0966 0x11fa453c0eb01c5)) (q (w 0x18d234ec69d103a 0x41404d46358c9a 0x270e2ce86a8903b 0x17a24e2c57504ee) (w 0x8ac35485e98c0a 0x9407249c78aea 0x1494325847e9393 0x273602686ae9397))))) (q (q (q (q (w 0x205a4e7c3750a51 0x20e42ba482f905e 0x274626584b29073 0x13944e9c1410981) (w 0x182e30582c493ab 0x131a4ebc2f1097d 0x1aba41ac4bf106a 0x57427449d981f6)) (q (w 0x183e30782c493b7 0x143a4eec09d011d 0x3ec4e649df832e 0x1a7634e8574939b) (w 0x3cc43980b50ddd 0x1212439c3d701d6 0x193431f48e791ce 0x278606284408c7f))) (q (q (w 0x1ce24e1c9c30ae9 0x196c39a49e3905e 0x278e4f187348cb7 0x2796280802b09fd) (w 0x204a4e1c9c304e5 0x269421849e78132 0xb6c1ac49a58aea 0x27ae16d87f293d3)) (q (w 0xfba4f6c4c90ab9 0xb4c1ae49ef85de 0x27ce12482b893e3 0x15424fac15b002d) (w 0x12a42754551895a 0x13a625484e889d7 0x146a276c4a909d9 0x43c0b9451b8956)))) (q (q (q (w 0x136625084d882e7 0xc82173c2bb05cd 0x43c0ba4321857a 0x136e25084da82eb) (w 0x153a26ec4a109b9 0x43409b454f894a 0x14462518510826f 0x5c21d8c2bf0761)) (q (w 0x43409d4171821e 0x4e608681388277 0xb8a172c2bb05c9 0x44c24b42e38576) (w 0x26260288988892f 0x2612432c2a510c9 0xaf418f498580a6 0x249e0878926863f))) (q (q (w 0x269a4d6c46d1359 0x11bc4db49a7857a 0xe8e15f83a2936f 0x22c7c58f0001) (w 0x162400045918b22 0x162e2c580008b13 0x45a000c58d0001 0x16ec08b458d8b72)) (q (w 0x16ee2de81168b73 0x45a2dec5bf022d 0x177c10641178b82 0x16fe30482c4841b) (w 0x15d2162c60d0589 0x1a942ba45c18d52 0x83634d820c8aeb 0x16da2dac64d0b69)))))) (q (q (q (q (q (w 0x1a5c32845b78c0a 0x181634b86128bbf 0x16b22d1c6970b45 0x1a5c2e245ad8d2e) (w 0x173634b85cc8b8b 0x16222e7c6990b9d 0x1a642dc45898d32 0x16fe34c85be8b73)) (q (w 0x16ea2c5c68b0b15 0x1a2c30545bb8d16 0x633880008c13 0xb122dec6710b79) (w 0x19142d042c58ce2 0x182e32286168b43 0x183a2c7c6450b1d 0x17dc2e5460d8c8a))) (q (q (w 0x17ae2fb85ea8b97 0x125a2c8c5f70b21 0x126a24bc49f0582 0x574275449b894e) (w 0x17de18e89e889d7 0x16aa307c28f0569 0x17e2268c4d109a6 0x180c15b46139032)) (q (w 0x1916093823e8c2f 0x10d2326c62306bd 0xb54303465191e2 0x64068460785ba) (w 0xae2338c0b501ca 0x86403f468b8c26 0x158a068c0d101a6 0x20ca069c2b91016)))) (q (q (q (w 0xe8421e421983ca 0xec16f835c8d2f 0xb7e1d789a68077 0xad21d7c2d306b1) (w 0x20c1f346998c06 0x1a9628489e48d37 0xfba354c57b0e79 0xebe1d08429075e)) (q (w 0x141c405c19f0a35 0x2241f1483389fe 0x269e16a89a693d3 0x197c26c49f785ba) (w 0x272421f44d98b72 0x2726061843e8cbf 0x26a24fcc1fd0475 0x41443849fb8766))) (q (q (w 0x27fe06080e493fb 0x14aa419c32b1065 0x4922ccc2b90b32 0x3cc46c4a018e66) (w 0xb9e00482e691b3 0xfc2501c3750d39 0x124c2a24a05812a 0x28262c9866e940f)) (q (w 0xd6c1ac861505cd 0x282e20484790b7e 0x1b3a506c0f90569 0x243c2068a0f90e6) (w 0xdd439d8a030906 0x284e01080e29423 0xf8c0418a1581ce 0x1b3c439872b0752))))) (q (q (q (q (w 0xad2439c48501f2 0x152c12785430406 0x21740e981d7022e 0x102423d83af0c1a) (w 0x111443983f7121e 0x20641ba8a11088e 0x211c43f86350c4e 0x1a8c33f85c10c06)) (q (w 0x1cc4393870d0e76 0x4243f8885c875f 0x112420686ef0d9e 0x21ce0758483090a) (w 0xeba508c3a107dd 0x2064423887f10e6 0x45a1d7c73b06ea 0xee41f74873829a))) (q (q (w 0x28662bc873c942f 0xebe1d78a1b8e72 0x10ba50ec0970289 0x3e45074a1f874a) (w 0x288617684be941f 0xd62511c09507e5 0xfca173c35b05ce 0xcdc1ac4a25812e)) (q (w 0x142c84a278676 0xf941d68a2986ba 0x190c30482d507be 0x382321c44f0c82) (w 0x20c07580370172 0x28b6012843e9457 0x190c1a082b10a51 0x1c34393873101e6)))) (q (q (q (w 0x3cc3214a2f86ea 0x190e38687270e62 0xf8c1d083310875 0xcdc377835b1456) (w 0x1cb43218443089a 0x121431386a3114a 0x1ce41ba884710fe 0xebc395890f1432)) (q (w 0x28ac29c83e29463 0xcdc377835b09ea 0x207c321844d0682 0x1a8c452872d145e) (w 0x243431386a10cce 0x211c43f84850aea 0x1904227453986ea 0x14e439b444f8c12))) (q (q (w 0x243c50c87391462 0x14e61d7873b0e56 0x794112823d0e45 0x207c12180830a86) (w 0x14e41e083cb07c6 0x243c35188a50cfe 0xec2112c73b0e56 0x1ce2a0853f00e6)) (q (w 0xec628a832709fd 0x10fa28aca0f0909 0xc841ac40bd817a 0x1ce41ba85148a73) (w 0x211c43f82251432 0x19062bc87388a2b 0x1824505861d0641 0x1bba190c4030812)))))))) (q (q (q (q (q (q (q (w 0xcc4190844d017a 0xf5c393873109de 0x10fa05ec4430e5a 0x282c18b83218182) (w 0xf5c22187270e62 0x187642386270806 0x173c08b81ed02e1 0x1854305818b0a86)) (q (w 0x13e41d0855509ae 0x26a4292852905ce 0x1cdc30e8341066e 0x1cc42bc8739017a) (w 0x11e420483d70e1a 0x1a8433386a30cfe 0x15d448688470c4e 0x89439d85150e7a))) (q (q (w 0x2f61d7872d0886 0x1494295834113bd 0x13bc32082e78996 0x1cf439d87270e62) (w 0x187616983f28b9f 0x19061a0833709e9 0x1494295850d10e5 0x155425a85790e72)) (q (w 0x231431580730a96 0x1cdc24a86410c1a 0x199c48680bd0b9e 0x1a842ba86590cfe) (w 0x1c9c398873d0d46 0xebc11283d70e1a 0x145423c84030812 0x280c50d40738e76)))) (q (q (q (w 0x164c33140bd80e6 0xad44408480844b 0x2f4507890e875f 0x1cc423887f0906) (w 0x1ce50c873906ea 0x2a205ec331087d 0xc1c26040818102 0x258c2624515898e)) (q (w 0x18ae14788d88b9f 0x190e141821103f5 0x17e415c4873850e 0x258e16d83de91b3) (w 0x26a616482ed142d 0x1ce03986a90e5d 0x1a224efc29b1401 0xe8434d4a0b8b26))) (q (q (w 0xb4234dc43d01c6 0x202a22dc45f08b6 0x117e27f8507069e 0x5ce2dd85d102e5) (w 0x23122ddc0c10179 0x1cf229cc5390c36 0x1ce03985d18aee 0x186e05c80ff0cbd)) (q (w 0x7f2405c1450981 0x286e120823f041e 0x28ae176841d07e5 0x3a41f9803713e1) (w 0x107420a82d093e3 0x138e2718a20945f 0x9fa28cc3270a31 0x17340b84a2183f6))))) (q (q (q (q (w 0x19fc29f41718b1a 0x86c2a84a318d46 0xb7e1d282de8437 0x1a9c1d2c3a912c5) (w 0x28ce325848292c7 0x277a51ac34905a1 0x3fc07249df842e 0x2b40714a37809a)) (q (w 0x18fc1f184310106 0x12fa51cc0eb0c6a 0x1340724a3b85de 0x211c51c89a2947b) (w 0xb0c1724a398752 0x1ac2c8831f0c32 0xf7c2178431001a 0xcbc1b642c387c6))) (q (q (w 0x1514102854e863f 0xffc4f44a3f8a7e 0x1c8c0fa859093d3 0xe8404b86190a8a) (w 0x3c1f783f305c6 0x12cc25a82d305f2 0x1646395870d0e4e 0x221c30cc02506d5)) (q (w 0x2d40724a4185de 0x273407986ef1487 0x341724a4581d6 0xb0a172c3e307be) (w 0xba450b42c38752 0x8c1b44a478592 0x1ca2524c32f0a0e 0x244a525c0731482)))) (q (q (q (w 0x285e1778a170092 0x1ca450b83f70d39 0x1cbc525836f00e6 0x292c197896c9497) (w 0x1ca2525c0730e52 0x293624c80731492 0x29341b78a0f0905 0x1cbc525884710fe)) (q (w 0x14c4b64a4b9432 0x292c03987290656 0x14945078a32949b 0x142439a87390996) (w 0x13fc524852d06de 0x292c1958a4d0932 0x1ca42e8873b0e5e 0x25c421f4a0f80e6))) (q (q (w 0x116439e4a4b8656 0xcac1b282eb1496 0x1ca43998a390e5a 0x2122526c72b00e6) (w 0x20c41d083df00a6 0xdbc34e48498656 0x132c4e5469d949a 0x29241b7852d0e72)) (q (w 0x1cb419584ff0a12 0x1a7439a84991472 0x1ca4507872b121e 0x174439d872f00e6) (w 0xfcc50e86ce8a5b 0x221a34ec3f7081a 0xc3441a49cb865a 0xbbc51d8a410a62)))))) (q (q (q (q (q (w 0x29144d14a0f8e66 0x283c48780730e52 0x174439780730e52 0xb8a507c52d0936) (w 0x12d42df800f0c2a 0x132c1bf837b0a92 0x1cc439c865b13c6 0x196439a80730e4e)) (q (w 0x62c27b4a1d8d46 0x53c08b850d0a4e 0x152c2b184b50c1a 0x132c1bf837b0a92) (w 0x1c9c398873913c6 0x1a3433984950e1a 0x199c35186591032 0x2872386c7350d42))) (q (q (w 0x2064323847f1432 0x18562df861493c7 0x1cc39c84cb0b21 0x1a8c33f86590e6a) (w 0x286420686cf07ee 0x1c322c8c3d713c6 0x1644487847f1432 0x1cd424a88190c8e)) (q (w 0x1cbc2968737141e 0x164a296c5d10e76 0x12d22c8c1d303ae 0x12ca4f1c4d3025a) (w 0x14c0744a0f85a6 0x28e61978368943b 0xe241c74a458092 0x293601480e4871f)))) (q (q (q (w 0x17941614a4f86da 0xb0e24086470c5a 0x28ea528c3fd0909 0x138434e44df89be) (w 0x13861778a3b098e 0x1214323862d1091 0x110c525836f0e5e 0x1a7603987290a5a)) (q (w 0x137e26f84e10e75 0xee2270c3a111e9 0x21264d883cd879a 0x23d6242836f1481) (w 0x23d24d8c5771069 0x1ca439788190c8e 0x1cea47ac72b00e6 0x1cbc3868a538aee))) (q (q (w 0x2954522873694ab 0x12144cd836f0d5e 0x1cf439c88190c8e 0x15e403987290e5e) (w 0xc7a47ac73d11ea 0xbbc5208579142e 0x1024173431f87ee 0x20643398a5308f2)) (q (w 0xc7c39a85790e72 0x1114393873109de 0x1ca4296872f0e5a 0x137c4d8431f80e6) (w 0xfdc39982ef1352 0x1cf432d8a5289bf 0x28fa4d8c735092a 0x3c25a84cb1422))))) (q (q (q (q (w 0x1834302868705c6 0x26c416982f9118a 0x111c39387310e72 0x1cac397852d088a) (w 0x24ac24a83f700e6 0x1cd435186590d42 0x1cdc24d84df0af2 0x1ca439588f5063e)) (q (w 0x1cbc396873d00e6 0x12fc1878834863f 0x231430282e489bf 0x1a0631a86808d0f) (w 0x1abc169804906d5 0x12144cd83df06de 0x206442386470c6a 0x1cc39485790e72))) (q (q (w 0xc7c1d4872f0e7a 0xdfc34348f58e5a 0x211c3238635090a 0x1c9c39887391032) (w 0x1744487468780e6 0x1cbc18f83d711ea 0x1746010836c863f 0x14b4221832b10a1)) (q (w 0x1cc6039872905de 0xb4419185d11111 0x28ec4e5830d13f6 0x1ccc17787310936) (w 0x1cf418f852d0886 0x243a191c0730e52 0x1cbc34e85d18aee 0xc8c395873d063e)))) (q (q (q (w 0x14b422184e08d3b 0x13860398729063e 0x1a1c25f854913d9 0x12141ef833b05a6) (w 0x211c323868d0c6a 0x15dc2bc873b1032 0x1cf4296872f09c2 0x126c191872b095e)) (q (w 0x1cbc19185d10d3a 0x14244e043238e7a 0xcac1b784ff090a 0x1c3441144e19496) (w 0x1ce426584e10e6e 0x1ca42bb85790e76 0x14b4221872f00e6 0x1cd424c873d063e))) (q (q (w 0x25418544e18646 0x1ccc525851905a2 0x146603987290886 0x125432d82d310a5) (w 0x27ec36785190e6e 0x15e439d890f081a 0x1cc39484430aee 0x126439a873d063e)) (q (w 0x14b4270872f0646 0x158c29182b8863f 0x21fc40485f9090a 0xc8e42386a31032) (w 0x266c270c64b0a55 0xea41f14519870a 0xb4c35383de8ba3 0x2734395836b0752))))))) (q (q (q (q (q (q (w 0x1cb4296847b1482 0x1cc394872f063e 0x196e20b8a228c97 0x3e4367807d0ce1) (w 0x1ccc1c5839105a2 0x1bbc32580eb0886 0xc7c296872d0892 0x276403987290e5e)) (q (w 0xf7a039c72f063e 0xac42b1438b8752 0x15dc39d84cb0a56 0x1a8c40c88090ce6) (w 0x11f423d80730e6a 0x1cbc296873d063e 0x1ce39e85790e72 0x1cc079861b0ddd))) (q (q (w 0x1cbc2968443063e 0x1ce18f872f13b2 0xea421788f107cd 0x1ce3548072863f) (w 0x39a23dc59d04e9 0x134073452d8126 0x192e05784308c37 0x5d2338c3ff0e55)) (q (w 0x1d1a2e6c58d0b9a 0x304378884d1372 0x492343c0b5017e 0x6fc33c821102ae) (w 0x60414182870386 0x1d5a34ec813109a 0x1aa61ba87530af2 0xcb434e87431046)))) (q (q (q (w 0x1d34221843f004a 0x15b4141470d8d0e 0x1d3434e89a28e63 0x268a428c70d0d0e) (w 0x1c344288879054e 0xa9c43c869c8e1b 0x20844cd469d8e9a 0x15e43a980450d62)) (q (w 0x2086343869d0eae 0x266c37880ff0d61 0x20644d186470892 0x15e43a9882101ca) (w 0x1c343a3869d0eae 0x234c07446878d0e 0x1d14060869d865a 0x24e4235846d0e8e))) (q (q (w 0x1a1c386c47712b6 0x82403480788d0f 0x5440ca809f0792 0x21f406580c90862) (w 0x180c2db85e5056a 0x1a6147864f0c8e 0xdbc4b886a90e85 0x112434380690906)) (q (w 0x1bc439f884d0e8e 0x2b405a80bf0182 0x1e6386874b0e1e 0x65419f83c90b85) (w 0x27e06580c902a2 0x1bc40cac0451485 0x3ac07d80f30d62 0xf5c4588686867f))))) (q (q (q (q (w 0x1d5a1e4c33f08ee 0xf261e485b78aee 0x1d222e1c1670369 0xf261e486a9917e) (w 0x1c36147861310f9 0x1b42410c2550ea9 0x10344f88851812a 0x2174343862107ee)) (q (w 0x15dc2bc87550ea6 0x1d14153833f0eae 0x72c010895b0792 0x1d24029874306ee) (w 0xf2602286b1117e 0x21e2429c183050d 0x103442843c98792 0x214623b87551162))) (q (q (w 0x1e6354833f00f1 0x1a1a19fc187050d 0x3a43ab857710a2 0xf2403c80e501d6) (w 0xeba03cc8bf0e92 0x16321d7c40d04aa 0xb421e4c1c70392 0x18aa343c46508c6)) (q (w 0x93415a462b8892 0x72408b424d8516 0x84414346a9838e 0x1d3409248898506) (w 0x23d614e828291e3 0x141a4adc1e1037d 0x5240e149b18932 0x26e60c2814992a6)))) (q (q (q (w 0x7024e0c2550ac1 0x40407241e183c2 0x276602b836a939b 0x26da4f6c62d1239) (w 0x19341d249fb86ee 0x19441d2464d85b6 0x18d42e846518752 0x13c0e04a11908e)) (q (w 0x34e26580d2942f 0x209425b4a23839a 0x209612a84cb0ac6 0x92445c84210db9) (w 0x292e09381c2947f 0x159a529c4590879 0x79446a4a558a8e 0x12e252cc28914af))) (q (q (w 0x14d40df49439286 0x29762ee81b494b7 0x3ac2b981c51169 0x297e0608920916b) (w 0x252e2b982491295 0x684530c2110541 0x2996147894a94c7 0x39407580830dfa)) (q (w 0x25436e80991272 0x22bc0288a5f01d2 0x15e440687c294cf 0x8ac44f893d0bf2) (w 0x299c07f86bd0492 0x39407580830ae6 0x25436e80991272 0x22bc0288a5f01d2)))))) (q (q (q (q (q (w 0x3a404c893903e6 0x299e457805114be 0xa24534c1e51295 0x1d8446f8283050e) (w 0x3ac49c86dd14ce 0x3940418099012a 0x6a44578a5f01d2 0x14dc1cf4a6780a2)) (q (w 0x225c4ba87fb069a 0x40c46f832d1216 0xd3606183530352 0x252c0f288df050d) (w 0x1b7404180eb0352 0x1d8406180e9069a 0xa1a1a6c05114ce 0x252e0e18897846e))) (q (q (w 0x3a41a6807911be 0x1d8402881a90186 0x1b745348286869b 0x26404a874911be) (w 0x3ac0d4808301ae 0x29ae05f80e894d3 0x1441a6884f14d2 0x29ac3b0434d8ec2)) (q (w 0x35c46f828294d3 0x1d8402881a914d2 0x228612488a091bf 0x237a534c1810505) (w 0xae21a6c34d0512 0xf341f948df9146 0x29be05f80e494db 0x1441a68a718ec2)))) (q (q (q (w 0x10fc1e78a34869b 0x29ce1818a358882 0xcb4060898b12ea 0x3a253aca670f7a) (w 0x9c0a44a778182 0x29ee130823c94f3 0x19540f2810b0ffe 0x71403088b50f86)) (q (w 0x262c0df82d3106e 0x25c4014802706de 0x3a405680e7069a 0x1bf43de805114ce) (w 0x25b232aca7512be 0x14dc48948378052 0x9c32a81bf00c2 0x3a441b8a7912e2))) (q (q (w 0x29d4427812701ce 0x3a405a805114ce 0x201c085465580a2 0x98408540a38146) (w 0x20de01381c2900f 0x195602880e90caa 0x39407582490b3d 0x7040e181c5004e)) (q (w 0x25436e80830ae6 0x29d442780990e92 0x167e028834d0caa 0xb4c177894112bd) (w 0x61401587c11316 0x17e415c81c5037e 0x8b42f3889f1056 0x2d407280eb0492))))) (q (q (q (q (w 0x25436e80830ae6 0x29d442780990e92 0x49c0288a670caa 0x228c15a49418b3e) (w 0x15cc14782491147 0x1b7404180eb14fb 0x195404c8749012a 0x1bf42cf8127109e)) (q (w 0xd361a68a751282 0x9c4c582ef0291 0xd342cfc0e50052 0x29d442786550132) (w 0x24821a6c05114ce 0x2506028865593fe 0x21ca533c18d1249 0x15cc4504a758302))) (q (q (w 0x20c04a86d71143 0x70c0e2802701d2 0x11b423787850382 0x1444a080eb069a) (w 0x30c53a4a7f83e6 0xd342378a7f0eb6 0x1bda53fc2211242 0x2a0607580ff14fa)) (q (w 0x17e415c81c5037d 0x8b421f889f0056 0x15cc085824908c2 0x29fc093894101d6) (w 0x3a404a86d70106 0x11b43c28a5f00a2 0x1e5c490834d08de 0x25436b875b1502)))) (q (q (q (w 0x3a4041846d0f0a 0x297c53f812700a2 0x29d41a6846f1282 0x218a4a0c22114be) (w 0x24e452f8a7f80a2 0x11b423787851282 0x50c11f4941869a 0x28d63cf8a349503)) (q (w 0x228a541c1f31141 0x1102451c5730bc2 0x262c02b80e907da 0x25d41818a35065a) (w 0xd34236832d1316 0x3a251ac0c11282 0x2a164a080570052 0x7941cf80a30479))) (q (q (w 0x1d7c05688b50a6e 0x2d437d82e9017e 0x1e644c582ef0292 0xd342358a3508da) (w 0x3a401381bf00c2 0x15c0738a8512ea 0x2a408540a39282 0x2fc11881fd0426)) (q (w 0xbbc0a481c3016a 0x25d40df8061002a 0x2a144c582e901ce 0x15c074802712a6) (w 0x28d43cc80a31282 0x28e1a6846d08d6 0x77425b84cb0f69 0x9642fc81250ffa))))))))) (q (q (q (q (q (q (q (q (w 0x201c08587b70572 0x184051823d0486 0x5240df8127038a 0x2d401381c312a6) (w 0x25d4169885f05de 0x3a40758a851316 0x1e6402b857301ce 0x11ac51a87af08da)) (q (w 0x522051c941069a 0xdac1b482ef0056 0x201e2be81e28427 0x25436d80831505) (w 0x5240c0875f0e8e 0x28c4a080570132 0x11b42358a350f32 0x22d60e280eb069a))) (q (q (w 0x49c542c24911bd 0xbbc4c5802b0386 0x15c2b981c5116a 0x1d1c04a86db0106) (w 0x11b43cc80a30132 0x25041a6846b146a 0x250c11748b581d6 0x217c0f98943892a)) (q (w 0xac3d9898b05a6 0x6fc3af8127030a 0x15cc45a890b0382 0x2643a3808300ae) (w 0x28d423687990146 0x167c4a0834d08d6 0x28d43cc80a30132 0x11b4235894100ae)))) (q (q (q (w 0x14c52740a3869a 0x167e44680e6869b 0x213c49082ef0699 0x131c0ae8144916b) (w 0x7cc1144941897e 0x1b6c04a859e946b 0x1bea527c84f0492 0x1b6c05a875f14fa)) (q (w 0x3940418095017e 0x1b6a407c80f01ce 0x167c04a880f01f2 0x1eac4278131149e) (w 0x22d44af80a30e5a 0x213c04c859e901f 0x167c40787468b3f 0x1bf40768a7c8b3f))) (q (q (w 0x1b743a480b50262 0x29c404180950132 0x213c44680e701ca 0x28c2cf846b0e5e) (w 0x21f22cfc8b512be 0x1d22407c28f01e2 0x3d4406488d947e 0xd4c44880e4916b)) (q (w 0x13ea51fc59f0182 0x25144504a4f8926 0x8c35e81cb01ea 0x25449c86dd008a) (w 0x297c07180830132 0x1cbc51f88af0caa 0xd3c28d46558146 0x7cc143875a869f))))) (q (q (q (q (w 0x297c071494583ca 0x25140e588a0947f 0x11401186b701ee 0x26404a80790dae) (w 0x1ca452f8a3f0106 0x11bc23680a30f0a 0xbbc26346558caa 0xa3c23086f8928b)) (q (w 0x1e8c0b785d50f52 0x15cc220843d0656 0x14c32a4a3f8396 0xdb453983688cab) (w 0x19544ff859e94e3 0x195617789408b3f 0x4c40b784950cad 0x195c28387b28caf))) (q (q (w 0x195e051846b0e5a 0x46c0ac81fd0479 0x1d1c539ca1b028e 0x217c17784990cae) (w 0x2b41eb836d05a6 0x11ac3af8029004e 0x167c06b80c1017e 0x29b41fa46578146)) (q (w 0x2fc2578a7287eb 0x217e051859f01ae 0x29b605181cd0e5d 0x1d2409885950365) (w 0x2b42b9816f10be 0x28c05f87610e5e 0x165632b87c314da 0xa401384af1361)))) (q (q (q (w 0x165632b85950f82 0x249232bc5791139 0x165242fc1330256 0xa44b6895f0cae) (w 0x142428245958182 0x140e24c8502913b 0x185615d861505c5 0x2a1253ec0c70215)) (q (w 0xd241cf4a87839a 0x165443180789513 0x24160e789049517 0x234e2ca832d11a5) (w 0x2a1a546c5dd0365 0x167c04180eb0ae6 0x1b6a543ca8b0262 0x1cb2545c6dd08d6))) (q (q (w 0x2a2c543872f08d6 0x3a404a80a311a6 0x28ec3e548d38b2a 0x25b2543c4a70952) (w 0x7345414a8b865a 0xdb41f689e10ece 0x1cd43a7808301d6 0x2a2c19680950dc6)) (q (w 0x234c07480a310c6 0x27ca545c5950b3e 0xcbc24d49f3839a 0xbbc2ca88631282) (w 0x2a2c4af896d0146 0x11ac3da48d391a6 0x1a7446986570f86 0x11bc3de45958b2a)))))) (q (q (q (q (q (w 0xc1c1f946578f1a 0x79c492430f861e 0x258440d895083cf 0x3a234ec5731276) (w 0x24f240dc59514be 0x248417688d394a6 0xfbc40d859f01ae 0x24962ca8657145e)) (q (w 0x24942f781311285 0x15cc51783ef05a6 0x20c32b80a31332 0x206c04c893903e6) (w 0x234c49049258b2a 0xbb44a048d38cae 0x13ec24a85ef11a6 0x258411585e70cd2))) (q (q (w 0x5bc24d81f3124a 0x20c05189990ae6 0xc5c1a280991272 0x35c2208331132e) (w 0x1654490881b0b3e 0xd14439895c868b 0x35c49084410056 0x165440d80990b3e)) (q (w 0x15cc0988682868b 0x1a0c4a085ee8d07 0x61c341c9970936 0x7940fd82110506) (w 0x35c04180a31332 0xe8404c89390b3e 0x16541a2881b07da 0x227c2fc82b483f7)))) (q (q (q (w 0xa242cf80eb0ae6 0xa5c273812491a7 0x49c261893d08b2 0x15cc4b088d3045a) (w 0x86a273c6571242 0x24fc2f7421b8ade 0x15cc4b084e711a6 0x159a273c0a31332)) (q (w 0xa8408d821709d2 0xb1c273857d1282 0x33410d856d08d2 0xac0be849b087e) (w 0x7ec1438281030e 0x167c06b80830146 0xfb41f480991272 0x24841a283b31036))) (q (q (w 0xcc434141fb8b2a 0x20c0518999087e 0xfb41d0859f01ae 0xd140fd895d03e6) (w 0x206c04c89391242 0x69c016421b8b2a 0x12544cb419f833e 0x15a44a084ff0bde)) (q (w 0x24ac2a28493127a 0x15cc4b0822b0bc6 0xfb41d080830146 0x24e40fd895d03e6) (w 0x86c21b881b0132 0x69e2ca8921068a 0x16540d385771279 0x1f0c2378792834f))))) (q (q (q (q (w 0x86e1fb861c83f7 0x7ec265869d096e 0x8a42f3882b0af2 0x24f42b9893b12c2) (w 0x7cc4cc85ef0262 0x36c0518a731272 0x15dc4ae81a70b3e 0x1cc421f41fb927a)) (q (w 0x167c06c80250046 0x7ec490893d034e 0xbb432d810a83f7 0x24f422c845d08c2) (w 0x10fc02281fb0cae 0x94490859f01b2 0x69e0d38053034e 0x28e0d380a31131))) (q (q (w 0x16aa0fdc89d0a51 0x87403f42ed8406 0x28fc2b880d507a2 0x3f42308509005e) (w 0x1be427c805d0172 0xa2414786670b52 0x6d42ea85d70bb6 0xc5c19587a302de)) (q (w 0x10fa017c0eb0ae6 0x1e8a10ec0b908c2 0x59c0b7890d03f6 0xa3c40785d50bfe) (w 0x1ea4017821d0df2 0x167c075857311ba 0x11b40d3884f115e 0xbe1c280a3039e)))) (q (q (q (w 0x10fc0fdc3cf076d 0xcb41f4c9e1068b 0xbc273c0c308bb 0xbe0d3884f115e) (w 0xda4284836f0a51 0x24343d1894d0a0a 0x17542ff816702de 0x3ac2b9828f10fa)) (q (w 0x7340d388af0b3e 0x170c143456d8146 0x22842fc81e51022 0x15be0e6857313e6) (w 0x1be42b684e70eb9 0xbc35c804d01fe 0x69c42788af0b3e 0xcb4538402f88da))) (q (q (w 0x69c060884e8adb 0x213c2b688ae8b2b 0x1e7c01780370b2a 0x29f2017c1a708da) (w 0x16c402180b300b2 0x162400080930b4a 0xae412a89ae8167 0x29b42cf80eb0ae6)) (q (w 0x10044e04595805e 0x14242b889af0a8e 0x17f4332880909f2 0x1f040b785950bf2) (w 0x87436e83170656 0x1bf43e380fd08c2 0x213c457859f051e 0x69c017879b0146))))))) (q (q (q (q (q (q (w 0xd1422045958512 0x1e6c0448a82868b 0x167c0758a6d034e 0x22c0f345b1805e) (w 0x8b411481690072 0xe62b981b310ce 0x1f042c1894d12ad 0x28c0d3884f02de)) (q (w 0x24bc01787bd0a3a 0x49c26282eb0182 0x1efc26484d70072 0x22bc2b98a230ac6) (w 0x1eec3bb80a3109e 0x20440d3879b0e2e 0x20242fc8827113e 0x3ac536887d0bfa))) (q (q (w 0x1af445b87c50b2a 0x167c2d886dd0206 0xf6c49a4039805e 0x1e6c2b988b70072) (w 0x21f42fc889f034e 0x3ac0178a6d0e92 0x26ba01cc5950b3e 0xe601c8553005e)) (q (w 0x2b403880b301d1 0x6cc13a8037000e 0x22542b981b504e2 0x28c0d3884f084e) (w 0x204401c87170eee 0x29b443e85f9104e 0x16542cf80eb005e 0xdbc44983688073)))) (q (q (q (w 0x253428285090a52 0xe40b3816f0f82 0x3ac43e85ff121a 0x28c0d388af0b3e) (w 0xbe2ca802f14da 0x237406188cd115d 0xe60d3884f005e 0xe419681fb13c1)) (q (w 0xbc46e884f115e 0x11b43e1402f834e 0xbe01781a70f4a 0x1f1a01cc1310f7d) (w 0x1ea4017857908da 0xbe0d3802f0af2 0xba038c03701cd 0x7cc53240a38af6))) (q (q (w 0x69e093897a8167 0xba0f3c30705e9 0xc1417a41fb8b02 0xbc2bd87b884eb) (w 0x100406942f588e2 0x141a069c57304aa 0xd721a3c501068e 0xde429543db85b6)) (q (w 0xe601c87488b2b 0xd6a193c32712dd 0x25542e0459f86ea 0x12dc0d888188b63) (w 0xb6c31087fd06ba 0x170e3b281248363 0x6fa2eac0c3050d 0x2fc14145d78042))))) (q (q (q (q (w 0x178e2eb82828bb7 0xbc22f3c439130d 0x5640de45ef8a2a 0x1124519461d82be) (w 0x195e14d8a208c43 0xa0a332c3cf0769 0x173a0bbc1770cf2 0x1cb22e7c6491012)) (q (w 0x19262218449087e 0x5f414189df10f5 0xa9c12c8a0110b2 0x1a0e07488e304ba) (w 0x1a0c34ec2a500f1 0x28443c80e48d07 0xa9415386830126 0x57c0ac81ba8143))) (q (q (w 0xddc1c2879282b3 0x1cc6224870a8d07 0x39a408c0bf0ec1 0x18843af481b820a) (w 0x2d4060852b0de6 0x1acc265838501f6 0x15cc3b6876b0ece 0x204405f86218546)) (q (w 0x7740ed81431036 0xa8c0df81c3038a 0x1a7404982610142 0x2fc42c481180a2) (w 0x170a408c0a11022 0x204412c825d017e 0x9c34e80a10546 0xb241dc40a18142)))) (q (q (q (w 0x9661e683f305e6 0x21640a189690182 0x123c08542f38132 0xbcc4b885d700c2) (w 0x2d401380a110b2 0xbce04c802101ce 0xf36384840d0d95 0x170e3db840d0db5)) (q (w 0xbce04c82f31435 0x239a408c57b0edd 0x29fa413c57306ee 0xe1421242f385e6) (w 0xbce1798858909f 0x1ce407bc0f7109d 0x1b3c35787350e5e 0x1124379484f8e76))) (q (q (w 0xc741ac48678ec2 0xbce179884c90f3 0x98c107821704f9 0x604179415982b2) (w 0x144431815884c7 0x2841798263017e 0x98e1538a0082b3 0x8c4449c0bf050d)) (q (w 0x8c60ac881305e6 0x98c14c857f0215 0x225640980a104be 0xa7444cc2a70e79) (w 0x26ca450c0a10216 0x99c08c88a10202 0x38c1078045112a 0x904179827b01d2)))))) (q (q (q (q (q (w 0x56440980990142 0x9ee05f886284cf 0xa0a44ac0d50215 0x99c2ed48a18186) (w 0x9ea118c2f30462 0x8c07442678046 0x99c11848af8132 0x56617981591026)) (q (w 0x1f82118c7310f71 0x12842a5872109a2 0x394011828284cf 0x18c42e842f3817e) (w 0x18c624a874e89a3 0x9fa398c3190745 0xa9447848b7852e 0x237615286f091a7))) (q (q (w 0x275a473c1830a0d 0x248625382cb0952 0x6fa492c2310f8d 0x24e60c0892f808e) (w 0xe661cc839b05a1 0xe18080030021 0x63c00185a1022d 0x120a001c05d00be)) (q (w 0x132c293401186ea 0xd6202fc1cd00bb 0x13da0c7c3df0c46 0x1394260430182de) (w 0x139644181b68737 0x168607c82490d15 0x188e24a882d0ae9 0x1b4a416c90f0e5d)))) (q (q (q (w 0x13b2487c76d0802 0x100436e493b861a 0xffc3e2493d87fa 0x1b6249ec93d0dd2) (w 0x13a249fc79b081a 0xe724a1c30d14b6 0x1e9a4a6c2c9059a 0x1f9a49fc93d127e)) (q (w 0x8c0de4955863a 0x84e02a821292af 0x15124abc9570381 0x1a061d485d10d02) (w 0x79e0f3894306d5 0x25c40138537037d 0x242602889088a6f 0x23ea4a1c2db1359))) (q (q (w 0x25761f183e505b6 0x24924afc2a50e89 0x276a4b0c443087a 0x12244c2496f8952) (w 0x174623885d092f7 0xe922fbc4730bed 0xa8c12643a588e6 0x258e2398962849b)) (q (w 0x27ca315c2a30c55 0x3b40594985854a 0x194623986508167 0x217a4c3c2a51509) (w 0xbc427485f821a 0x63e23a818e909f 0x99a2d0c2a50b41 0xa9c51142678a92))))) (q (q (q (q (w 0x1a61518068932f 0x27a2161c46b0585 0x11c41c5499988da 0x107620e8a468717) (w 0x422cfc46f0b3d 0x11ac315401188de 0x26be2378a028c57 0x19321d7c0f9075d)) (q (w 0x11c418f464d88ea 0x6c623a81b0863f 0x1a20f3c95303cd 0xf41ae4069815e) (w 0x26ce23682db06ee 0x16aa4e0c4430879 0x125425a49d78332 0x143428585aa93b7))) (q (q (w 0x27a6007813693bf 0x27ce3cb83770d91 0x280635683770ded 0x280e3cb82db0fc1) (w 0x175a510c02b0b0d 0x15cc47945d7804e 0x130428a84ec91e7 0x132c4f683e489db)) (q (w 0x250a4f6c57305b6 0x132c3f64a2386ea 0x1445214a338fc2 0x291e04980e2947f) (w 0x4da529c14113f1 0x89426d4a5b8b8e 0x29960a3823e94bf 0x1e2216cc2d90745)))) (q (q (q (w 0x8e21d1c6bd06f2 0x12c430423983fa 0x29f631685d094db 0xd1c28d4a838c8e) (w 0x1f5409243478a02 0x17be2f784c6950b 0x1e6a545c32f0b0d 0x250a547c7ab0ba2)) (q (w 0x56411e494386ee 0x5e18980169523 0xc4e0e084eb06d5 0x14fa275c0970479) (w 0x11944bc4a938752 0x2a5e2038614952b 0x154254cc1f90249 0x6340b843d187a2))) (q (q (w 0x15462de85f482e3 0x12622fac4cb0abd 0xa6454c4a9b91ee 0x9f214cc2870506) (w 0x184214ac29503f2 0x841414a9d8b22 0x15cc4de4a9f8386 0x2a8620085d0937b)) (q (w 0x140205dc0bb0529 0x13b214ac3470346 0xe844e04aa382c2 0x8c0158368954b) (w 0x8fc0a08a98954f 0x2645404aa9847a 0x2ab614b82809557 0x1baa557c97b005d)))))))) (q (q (q (q (q (q (q (w 0x10dc1b24ab188aa 0x15cc46f43ef87de 0x237e244802e886f 0x2abc0178ab1131d) (w 0xc4e02b8312931f 0x2ac63c781310e85 0x1eaa42bc85700e5 0x1d42559c789063a)) (q (w 0x28d255ac73f02de 0x1ef40924a358546 0x2ae63e58124956f 0x170255dc31709f1) (w 0x4c43ef4a8d951a 0x299c0d94abd8eaa 0x270e15189c294cf 0xada4d8c1871361))) (q (q (w 0x14bc14a4abf839a 0x7c411742958a02 0xb6c18e87da83e3 0x1a2a297c35d06b6) (w 0x12c4ad468b8496 0x25f608f897c92b7 0x2b062bc805f0f49 0x142427884ff0f45)) (q (w 0x2192278c3170926 0x1140734ac38bd2 0x15e43d44ac58126 0x24c02b80e6958f) (w 0x2b1e56387a49593 0x1e12565c2551419 0x22ac07586d91592 0xacc15b8acb06ea)))) (q (q (q (w 0x170448686030a56 0x287a564c7a70aea 0x19b43cc8609088a 0x1e1427f87ef0656) (w 0xdd428484f10332 0x14ac293837f06f6 0x15d4423890d0c7e 0x1e8c249879d0ee6)) (q (w 0x1ea42bd879b005e 0x287e0258a4289e3 0x3ec07986b90df2 0xdec4eb4acd81d6) (w 0x1ea24ebc52b0a4e 0x2b3e40c802f0af6 0x2b1435c4ad18bf2 0x1ea42bd879b01f6))) (q (q (w 0x22ac12a80eb0db2 0x1e9c56882b3056e 0x1e9c56384cb09e2 0x1704566869895a3) (w 0x1ea42bd802f0f36 0xdec173848295a7 0x2b5620184090c22 0x15241bf837b0c21)) (q (w 0x202456a88171046 0x211c351890d10fe 0x15ec017879b0aea 0x93c15885910f52) (w 0x1c543ce877315a6 0x2b440e6872b0f4e 0x82c2c942b1958e 0x20242b1855f15aa))))) (q (q (q (q (w 0x211c351890d10fe 0x15ec017879b0aea 0xac415782ab0f52 0x132c38a879d0ee6) (w 0x2b440eb81d30f4e 0x15ac2f142b1958e 0x1832568c1830a02 0x178a569c4030812)) (q (w 0x14041a38295034a 0xa9c39542958306 0xa8c3ae851d052a 0x14042b585da852b) (w 0xa54153872b0306 0x2b1c15882a30eba 0x2aea14ac4930f46 0x13c0df836902ce))) (q (q (w 0x205c1e589a28563 0x81c12989d70806 0x1dcc5668ac90572 0x170430187150f3a) (w 0x14ac1bf86a31012 0x15d448687a70996 0x208c2858ad2868f 0xf2e2ba890d0a4a)) (q (w 0xae414480eb05e5 0x2dc4c6456b8566 0x3ac07988178df2 0x125414a4abb856a) (w 0x2b262bb87a8852b 0xdbc1584295852a 0x10244dd42b18f0a 0x2b4e05a88749377)))) (q (q (q (w 0x3ec07988170d71 0x50c4ab481781d6 0x1be256bc8ab15ab 0xac42414ad395a6) (w 0x50c55142b18022 0x4ea551cad510d2 0x2b660d981b5000e 0xa543d084931545)) (q (w 0x28d256dc5770af2 0x2c09c4add824e 0x71456e895695bf 0x22ac351868b0b2e) (w 0xbc5668adb0e8a 0x15dc3d3857b0f36 0x1b6256dc75d0f52 0x3cc1258ad395a6))) (q (q (w 0xadc1598acb01d6 0x15ec3cd8acf0bf2 0x1cac0e685770f4e 0x1ea42bc87a515b6) (w 0x164c26b84f095bb 0x194c56e828d0516 0xa5438a879d092e 0x7343ae85770f4e)) (q (w 0x15e43d28adb0e56 0x7c03244f18f52 0xe143c286b906d2 0x594295836f06ea) (w 0x130427684c902c2 0x21540d98037024e 0x20642e086730bba 0x1cac0e684f102de)))))) (q (q (q (q (q (w 0x1e84249875d15b6 0x15ec3cd802f052a 0x1ea42bb85790f4a 0xdd4524878482c3) (w 0x2b3c278c85d06de 0x15e43d2802f0926 0x58440b85770f4e 0x1e8c3d4857b0f36)) (q (w 0x734568872a9493 0x124c3d18a49038a 0x5843d485790f4a 0x2a8c34587449493) (w 0xbc14a87a10926 0x58440b85770f4e 0x1ea42bc857b0f36 0x100c2a4855c95a3))) (q (q (w 0x25c414149d793ae 0x130409381b302ce 0x17042ee89d70992 0x93c12982890f0a) (w 0xadc1b7837f06ea 0x19cc346885d0ad6 0x2b443958acf0bf2 0x124c38a879d0ee6)) (q (w 0x1e9c01782950f42 0x1e6c0b088170aee 0x1ea42bc87a50af6 0x8ac2e28ade95a3) (w 0x82c29d858d10ca 0x75c0e681d30abe 0x100c17688648a77 0x13e44118127066e)))) (q (q (q (w 0x148429184c10562 0x19a429d84c909aa 0x1dcc2e085750bd2 0x205c01787150f3a) (w 0x1d140eb81d31492 0x178c0b3868d0c8e 0x2b3c2fc8abb0512 0x1e8455188ab0f4e)) (q (w 0x1ae42bb8493052a 0x7142bd879b03b2 0x2b440e6872b02c2 0x5863d485790f4a) (w 0x3ac07980f915a5 0x14405f81768563 0x50c2b2823b1532 0xa9c4ea872b10d2))) (q (q (w 0x1e84249879f12be 0x584151875d052a 0xa9c551872a85db 0xa543d0849312be) (w 0x13e628e82ed02c2 0x14cc29883130bdd 0xa9c39588690286 0xbb427c87a512be)) (q (w 0x124c14a87a102c2 0xa5621d879882c3 0x15ec01783470f35 0x2b2455187a10f52) (w 0xbc34542ed8a3a 0x1ea42bd879b159a 0xbb43a28ac90f4e 0x88415884f085db))))) (q (q (q (q (w 0x1e9c2bd879b005e 0x13403343138aee 0x202c3c2815702b6 0x13241b783750982) (w 0x2b0429385290f42 0x1e9c2bd879b0e56 0x3ec35c86a50aee 0xc4c455884301d6)) (q (w 0x1cac56785f90ce6 0x15ec3cd857705da 0x2b62033c7a30f52 0xa52189c58d0b8a) (w 0x110c1d08429062e 0x24ac4d1853f09ea 0x156c2ab851f0cd2 0x1dcc4eb85750d42))) (q (q (w 0xbc0b087150f3a 0x210c129824f056e 0xdfc2bb87a70562 0xac442e857b0f36) (w 0x1e9c2bd879b005e 0x1a3433985f90aee 0x215401b8a42852b 0x1d7437c85c10bba)) (q (w 0xae42b580eb01e6 0x2b3c2fc82950496 0xbc3cd87a700ce 0x1cac3d4857b0aee) (w 0x614464406785da 0x23dc27e8368852b 0xdbc1c286b9009e 0x126a176c3750f0a)))) (q (q (q (w 0x16b42c6434789de 0x2c03781290122 0x15042a2820b051a 0x7cc1598935146a) (w 0x3e4158872b0496 0x58438a879d159a 0x28c41e089a28123 0x45c2ab855b0c1a)) (q (w 0x81c146825313ae 0xadc15c837b06fe 0x17a4495809110ba 0x1e743b985c10d42) (w 0x19cc2fc81610e2a 0x1e6c0178acf0d1a 0x1ea42bb87a70af6 0x1e1452286b88123))) (q (q (w 0x21741b78375070a 0x1e9c048875d102e 0x15ec2bb802f0f36 0xd1c3d18acf0f52) (w 0x12c072406780ce 0x27444f484b48123 0x285c3c242b18996 0x274425a82d7024e)) (q (w 0x4e21a3c4cb02c2 0xa2c005858d0b8a 0x180c2f482b5146a 0xf060f985c1138e) (w 0x2b2455187451156 0x1e6c56684af0a3a 0x1ea42bd802f0e56 0x19c0e981cd03ae))))))) (q (q (q (q (q (q (w 0x143a249c79d0e2a 0x6140df44f18682 0x13f620184f089f3 0xdd440a80111046) (w 0x49c0e0804f0f0a 0x19cc41584b5068e 0x1dcc40c85750c8e 0x74c0e281610f3a)) (q (w 0x2b3401781d90d72 0x1cac3d4857b0f36 0x1e9c2658067039a 0x13f4241450f9592) (w 0x21fc1a385630a4a 0x18043fe8809121a 0x1dcc2fc85fd0bfe 0x1e8227ec4cb0f3a))) (q (q (w 0x124e249850f8a1e 0x1e1430883370b3d 0xdc02784030812 0x16440e0882311ae) (w 0x1d14145814305da 0x1e743b983c1056a 0x75c0e981c50e2a 0x1cac56681d90d72)) (q (w 0x180c2578067039a 0x2b5c2ba86250b82 0x19c0e6872b038a 0xdd417142ed8f4e) (w 0x124c176850e85c7 0x1e6c0178ac90f46 0x2aea176c7a90af6 0xdd43d088ab09fa)))) (q (q (q (w 0x230c3c2813f027a 0xa2414d8297009e 0x60c2f181bd037e 0x1e6c56682ed0eba) (w 0x1e9c3d4857b005e 0x1cac0e981c51592 0x19c0ec86b9039a 0x13c17842978f46)) (q (w 0xbb60e08515098e 0x172430582e30795 0xd1c15884b5001e 0x15d4566882b13a2) (w 0x1ea42bd802f0f36 0x7140b0879d0ee6 0xa5c0ec86b903ae 0x2a8c3d084cb0442))) (q (q (w 0x147403381cd0e56 0xf020b0cac90f4e 0x15ec017879b159a 0x74c38a879d0f52) (w 0x19c0e6872b03ae 0x2b240b088ab0e8a 0x18441bd83ca8563 0xb8e2a48591022e)) (q (w 0xad41a3855f0516 0x2b34301882b1012 0x1e6c2e085750d46 0x132c3d4857b005e) (w 0x1c543ce87730562 0x1cac0eb81d3038a 0x19c0ec86b9039a 0x58445587a7052e))))) (q (q (q (q (w 0x112446b42b19592 0x2aec52c886485e3 0x1e9c2e086030bd2 0x2b240b088ab0e8a) (w 0xbb409382b10eba 0xbc0e281d90d72 0x1cac3d4857b0f36 0xb8a158c067039a)) (q (w 0x20241a3855f0a96 0x1dcc2ba86a31056 0x74c0e287150f3a 0xa5c0ec86b903ae) (w 0x1e8426581611156 0xbc56487a70562 0x1ea42bd879b159a 0x126c03381cd0e56))) (q (q (w 0x13da033c29709de 0xcc44d841618cd2 0x19e0338ac6852f 0x224a158c181050d) (w 0x1cac151875d0302 0x1caa171c067054e 0xa8c3ae82a70302 0x1440e142ed80ce)) (q (w 0x176a1e0c13d068f 0xbb41e08a990536 0x257c153872b05c6 0x19c151875d0f3e) (w 0x4fc1cd40678f52 0xbb623d85c085c7 0x16521cdc0ad01d1 0xddc35c43c183b2)))) (q (q (q (w 0x11ee1bd8a9c8797 0x153a249c4490c95 0x17142c644fd8786 0x147e15188ea8a1f) (w 0x148e3fd8a8906d1 0xbc2298c1f31385 0xbec26e42f18546 0x16c2299c4b50972)) (q (w 0xaca29dc2a302de 0x13f42a2453f8bf2 0x1a2424b84fd8a82 0x15262c685930bbe) (w 0x29c22adc1690365 0x157e2838949004e 0x10462df86390821 0x15122b2c16f04e1))) (q (q (w 0x58c4e9456b892a 0x167e50485108b2b 0x21521b3c31706cd 0x1c62ee82a300e2) (w 0x1254350866709f5 0x16c609e89f88b5b 0x84610882170475 0x206a2e4c2a31031)) (q (w 0x92c37845e38126 0x18e653182828c17 0x185a325c1cb129d 0x1214141864f0512) (w 0xa1c0ce82a08c2f 0x75415c419d8502 0xa4e2a882928543 0x26b22a8c05512a5)))))) (q (q (q (q (w 0xb5616a83fb06e6 0x1a263f689f314a1 0x1a0c35b83750d89 0xe141fe87e88d07) (w 0x1e1a352c4830902 0x76c0df471586ee 0x178441086d08e8b 0x1fee15386ce8da3)) (q (w 0x4f60ef813d0381 0x14aa405c1cd1005 0x4c445448179072 0x1b1c12586b09043) (w 0x224e0e689ce9073 0x1cba454c3310a09 0xe9439a48ab854e 0x42464c72d0e52))) (q (q (w 0x1842270c37509c2 0xf6a475c44d0896 0x16aa272c13109ca 0x12842ae495f888a) (w 0xa3408b455d894a 0x200c306824f04a6 0x8fa1c0c3810d3e 0x6dc15c81270486)) (q (w 0x18f419a84329363 0x18f622386a111ae 0x1faa4e7c6131085 0x2a6455649d39086) (w 0x111c2d549d7824a 0x24de49b87e493d3 0x1a2a2ecc5d90371 0xb7c2184a09839a)))) (q (q (w 0x3ec35642df8866 0xff42b1443381e6 0x3ec4014a178496 0x182c3844a45854e) (w 0x1d0c12587948c17 0x23c41258a849493 0x2946122859291e3 0x23b252cc0df12c9)) (w 0x111c4af48ed854e 0x257e4d784d709aa 0x4d7c0f30e19 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(1,203543699398976242476939802418115188018589915515330574),(8,12987016787981905813536),(11,128104380170377),(23,1835103),(28,8486511180284925698087),(29,100949106390483070995275783),(46,13577348635934797389872),(47,13577348635934797389871),(51,1753174),(52,58654213787730314096133783631901753373),(56,130872123606985967155937327),(57,95663820357678),(60,1490998),(64,534854176828931903333271257224),(72,96218006110353),(79,212523165492200682788326650029407069528578917757329434),(80,12416393279),(81,2072671),(89,3505147116621345792022),(93,842273747780321437),(94,129207382007962),(103,14832607381),(104,66498742218954119836795020),(105,299615645461923308780518637593),(111,84672664223889),(123,299615645461932319828600889361),(139,14905419600110310195234),(155,10846928735012546469894),(156,10847144907794660253702),(157,10847144912192706764806),(158,824254950418817166),(164,1035927981598785678),(172,14429921343),(176,1914089222441812010),(184,247606446115881703097323814946),(185,262473513392659557448776220706),(186,1342130966965354539),(187,842269349196808334),(199,26599578134329822517215302),(202,10738704529),(206,9298001285247925452954),(207,1067464173972308110),(211,100615380688935),(216,124825428261896389619474479),(240,1085463728604979342),(243,70428415458710187276583054),(248,93694038682141518159069203),(253,1974367),(262,126034796609696959604080660),(264,103916131229862),(265,968388282986971311),(268,100615380738099),(269,118207567044679),(270,139102919409821),(274,13318999609771288756258),(280,1135026963334570077),(284,6863017558368784269462),(294,1441184319908610073),(300,8486484176836822155414),(305,810743601982406719),(307,623991297499098544450279325740),(314,126458401571015),(317,118210050842766),(329,247606446115881701997610811420),(330,129206509232294),(331,129208053096635),(332,68915671624569631903293594),(336,11806195461140087308305),(344,102816284008602),(353,144296673199045706213600313230392679481376),(354,14794739153262386675778),(362,3579060206902842753046),(364,2089335804690251633263741172465670),(367,57491139291418512707297923604708278278),(369,1121523315976298665),(370,6937391252185562137352696987500616),(371,500915750973232424705161973518060919259202),(374,3468267142023601274906),(376,29319919523412165397839901),(377,12617998496),(378,14630510679),(384,13355929156955920621615),(389,118211527385238),(391,128107534688406),(392,119308287082633),(393,3367551376800435427685103380448792050972033058),(399,3394610784962370650134),(400,14765744330),(401,299615645240557876847072182304),(403,1058469622188712090),(415,129205167079578),(418,120410886193306),(419,11745444006),(421,1135039063399211180),(422,13893157024),(423,1135039063399309484),(435,936862535235256395),(448,16070122245269427078894987040542846904117840071812376382668817),(453,1540281106246066246),(455,1085492868750647503),(460,1026944424327389329),(461,10067492891),(465,8265069165717538734161),(466,12618036867212637823055),(469,1026944424662892697),(471,36573585135081778856820761),(472,1085496717980950733),(480,1657386792259280913),(484,14315123789751940145186),(485,7895855035226115416143),(486,9150287705671201398812),(488,138554908500148),(490,13960339654),(493,100949106390486919353589774),(500,986405979695833242),(503,66801232180508277658476742),(506,119861197455510),(520,2434136767347830231678982132613144),(523,1026940026482163865),(526,1121516168412782793),(529,134702725243050),(530,2454451367624149564049094705676313),(537,85771571437601),(539,28714054498908068703895574),(551,247616118703174372530829410332),(556,1139536064883155144),(557,1026942225773822109),(558,986405980031377562),(559,9298240006267967611082),(573,18777373921608059924081185396179214370),(585,104575662488404121520398365),(587,194620672491619),(588,1884387),(589,1917155),(616,240188780772735502629034262550),(620,2271889873848535090615370251567138),(621,13282196222757367775272),(622,13282196226605859799080),(623,74962256293719262833090758),(624,34155991763780352463994912),(625,1121523315976626377),(626,17115717207659283387569644421469560846),(627,120410886234299),(628,1080992019110232232),(629,968375087236792473),(630,9150666051479267508390),(632,269902968788200383292715319340),(636,129204428857486),(638,13726043988679308247090),(641,1062978720112394410),(647,10884029392041627942946),(648,1639371844329504812),(649,1139543212648317098),(650,127008761258150),(652,279805884528897659532103385105),(653,1135039063399170220),(655,1414163272303042586),(657,72543814313632103021019278),(662,100616052613262),(663,6774904233074746505169469876854798),(664,423371354281533466),(665,891425031574052344718489354278),(667,1085481321395085454),(668,3724368744495445259213762556098501381221564482),(669,3948026603128125538351),(671,1855517135364096048),(676,61479228956678916948735770943967002658),(679,1675405039931916340),(680,113811198918825),(685,91276187042908412123127846),(686,206716307021912),(687,8670996659618042208458),(690,94904624722236330264117295),(693,1666390692912054322),(694,1026941125456511118),(695,31073828172354533782437102365253484558),(698,28454928446),(706,1751936541212688390),(707,1035945575932575886),(708,1769950939722170374),(709,1787965338231652358),(710,14315123789751604543522),(711,1823994135250616326),(712,15089945614031377539106),(713,15089887040847405711394),(714,1040455771153162409),(715,3449143),(716,34155991687202664580775968),(717,2842939),(718,3547451),(719,277331515718200797126260490274),(720,436900844592824345),(721,3186959),(724,3514641),(725,2028448957264014187371642338213922),(726,3948067154217476276266),(728,6863017558368784343209),(730,3514653),(731,16711598134),(732,14499591230488700059682),(733,15772385499),(734,14794739135668052885538),(735,14499591248083033849922),(736,28991799358),(737,9150566928848098377817),(738,3186983),(740,27716730939),(741,3350823),(742,262473513614047507931055063074),(743,106696226868557072286023736),(744,1540281106246066198),(746,120409074057386),(747,11812593819),(748,3468267134875634810894),(749,12617998506),(750,3547439),(751,3187043),(752,136349642858551),(753,123707340300430),(754,3383643),(755,14832787611),(756,3547447),(757,3350841),(758,28714165183879958476595226),(759,1040455773099507878),(761,13208332681418425950255),(762,13872496542763753201720),(763,100949254004974105169363023),(769,3547457),(770,3187015),(771,2028456387322359838346025126608914),(772,14647165200672710262850),(773,1116992773615460380),(774,14942313105852063088706),(775,11806195462790361382941),(776,15052993570294320398402),(777,21542715454),(778,247614002861602096447494873094),(779,31074152792419881332505587102419124256),(780,114363102486726),(781,113810192122001),(782,101716571013289),(783,84122707042446),(784,5030631862444568762444580987068464),(785,3948067154217207840806),(786,3481935),(787,3514703),(789,3579078226248215167005),(790,3383639),(792,1035927977034801206),(794,3514711),(796,76169226524246856866955418),(797,3416379),(798,29319919523410516331724826),(799,3514715),(800,1630361895557636173),(801,842273197890289818),(802,101167351906343),(804,61057174051084099417128989),(805,96718529960489588309098513),(806,31133197558862717653696526),(808,31133197558862717653696538),(810,8523413693780991590574),(811,9334894774494990540970),(812,3449191),(813,1026938926232289433),(815,120960977207450),(818,121510666354899),(819,3416427),(820,3481963),(824,7895990143215137570841),(826,3088753),(827,1666385743700254775),(828,103915594293390),(829,120410483581070),(830,3800470677032324710438),(831,3449203),(832,29622150978320222617223190),(833,1080977169931051089),(835,1026944424931295389),(836,7140032177226189344125037742579744),(837,4464535438291236159520),(839,139103254282336),(840,1035928531555958934),(843,120960977158227),(844,1950092727538876448),(845,846817485871673477529476980806),(846,1491007),(847,11806195461140489961489),(848,27918057534),(849,28186492990),(850,7140022271284001806462780900114449),(851,23019110462),(852,14905419600110645796898),(872,136351656902713),(902,3468267141473107181597),(906,8043708210992957235217),(920,2028466291749516073564784185065478),(930,788225053955334286),(1015,1639370194860736556),(1016,95667176218673),(1017,12322934001327489499206),(1018,196819561537571),(1019,8412692695292820635790),(1020,113813010628689),(1021,95667712679960),(1022,3383655),(1023,9150621011627119288416),(1024,9150621011629736509529),(1025,423372453860212768),(1026,9150666047626010296409),(1027,1121493625538412688),(1028,3449209),(1029,4169387533112218869792),(1030,11806425166162566578193),(1031,1441184319573041169),(1032,15101018170),(1033,12215238719),(1034,13577312604388730871887),(1035,4169432586702020919344),(1036,27716730942),(1037,123705327009934),(1038,1013427576117665943),(1039,4464634535077439062072),(1040,31133308122215975332732942),(1041,3579091737048506679328),(1042,36574175471422335722242073),(1043,240186966904296145429062623246),(1044,8855473062466563088465),(1045,3481959),(1046,9150593984535890436142),(1047,36574286196931022201487422),(1048,1058466873409683663),(1049,76171182131347190535807180),(1050,74962256293719262832951494),(1051,96218408771726),(1052,1116992772810154000),(1053,1026937277300465809),(1054,1058448728514674830),(1055,269902968788123804504984715298),(1056,91277699689437103546294314),(1057,11806425148020624842784),(1058,8855419025868775497821),(1059,28723363902),(1060,8523377666084021330070),(1061,1080949679992578107),(1062,12483739711),(1063,5030631862445970800566977033601070),(1064,9150404798711757217846),(1065,1058448728716075162),(1066,91277847263391892245962766),(1067,102266259095598),(1068,12483674175),(1069,111225640025567413313937456),(1070,8356652372349728772538716555444256),(1071,255045873673483133110347685906),(1072,123705125642382),(1073,118209782169742),(1074,1396182408629731366),(1075,8264979100320718872634),(1076,1044962122311065775),(1077,16175071328),(1078,15100739608),(1079,118208238665881),(1080,118208238657678),(1081,102816552403098),(1082,720660613042978870),(1083,113811198836890),(1084,100949253964441708053258310),(1085,16912605230),(1086,1441184870067208224),(1087,3514721),(1088,2892097),(1089,2744623),(1090,8412728729038447321295),(1091,1040449725382910154),(1092,102816485294234),(1093,119861130412127),(1094,8265118744350733107257),(1095,3481903),(1096,123154899664974),(1097,13577312604388260962351),(1098,4543804501660713809402361021595788),(1099,6899906535768877908119),(1100,16912859199),(1101,1026944424327389391),(1102,129206173646957),(1103,3383607),(1104,120409141239978),(1105,614064202171845592480181649430),(1106,3449175),(1107,10335993889),(1108,129758144454826),(1109,123156980039743),(1110,1040432131183337622),(1111,118209782309018),(1112,9150593984536427307062),(1113,2892119),(1114,11806425166162566520849),(1115,1139513522210095274),(1116,1117015865104793657),(1117,13892845722),(1118,13893066912),(1119,15100985398),(1120,113811266068650),(1121,963869287847886934),(1122,14315123807345938333762),(1123,138550546104488),(1124,846820508149536202532567310382),(1125,229255959691314),(1126,120960977592474),(1127,16644841592),(1128,11745362074),(1129,819754099772031039),(1130,12617998514),(1131,3579091739247529934880),(1132,1855517135095595040),(1133,120409073827982),(1134,100066027626524),(1135,14832771167),(1136,9597206574),(1137,11745312918),(1138,12550791318),(1139,1058470170803527855),(1140,113811198787734),(1141,123314123386407213708361757),(1142,2213825487468333629454),(1143,2892111),(1144,9150404814659709632569),(1145,257522661258232982507863982102),(1146,1139513521471725722),(1147,1040432130981970062),(1148,7896143326083057901743),(1149,1035947767908458579),(1150,138548934582331),(1151,1035930179346415677),(1152,102816082608270),(1153,13208413754460270542886),(1154,299615645461936815731579936785),(1155,1053965465020031072),(1156,12550799535),(1157,113812004274351),(1158,3481969),(1159,9150422813659485626426),(1160,129206173802669),(1161,1080987070167130256),(1162,86321998798998),(1163,118208037339289),(1164,9298154412583192723617),(1165,255044362147287244147764895758),(1166,1855549573910167608),(1167,102816753819802),(1168,127008962691278),(1169,2028404386284037923462673126932486),(1170,1135030266030686301),(1171,2170465435547780508135207559380998),(1172,1693419986251063352),(1173,3416435),(1174,91277847263391892178780174),(1175,96768768688273),(1176,1630361895893024810),(1177,9298167940976341516444),(1178,11437260581316170539030),(1179,9150639005139001606187),(1180,102816149790865),(1181,1117024664621293736),(1182,1117015863091470423),(1183,1117015867252736089),(1184,1040455772025569454),(1185,255044967790932804960025493521),(1186,1040455773166624934),(1187,15772434587),(1188,15772434575),(1189,56524034363538295227605134),(1190,1080981022584717456),(1191,11806461176817576706080),(1192,13872496541113814548536),(1193,96218677321870),(1194,1135035755065368651),(1195,11812593830),(1196,8265073678665901080719),(1197,132502896590993),(1198,846820508149031752095234646038),(1199,11053866267353881723483392659172812368235955847202),(1200,9298167934925336166493),(1201,3800439155134609088574),(1202,131953073455153),(1203,131951059410991),(1204,1035946125889749142),(1205,1013428127551529110),(1206,1040449725315760270),(1207,1080992019110232231),(1208,13960339611),(1209,1026944424931451080),(1210,114363102478511),(1211,1080963428250878096),(1212,1026944424662982860),(1213,15101305039),(1214,136351858401432),(1215,123709890445454),(1216,7969961829225159319755),(1217,114363102093454),(1218,11806425144171730042905),(1219,2029358041783033077782),(1220,15772016806),(1221,113813011087535),(1222,10738679953),(1223,121506236194840),(1224,963883579619401744),(1225,1080981572138434655),(1226,15100756113),(1227,36574175471422334782791712),(1228,12618009843415447429145),(1229,106389641527148872540094481),(1230,1058466322915647686),(1231,1080957378722119729),(1232,15235342503),(1233,3579091739248066805792),(1234,3468402267056396288026),(1235,16617195862012337906097615151594356742),(1236,1040451375187288265),(1237,916185040805901156987932467227),(1238,29319698144468883111936022),(1239,3579091722753446117405),(1240,6491118844266153455190125421264910),(1241,100949106403997718168330257),(1242,113809722359953),(1243,29319698112943136233275424),(1244,1058472368484507790),(1245,106389936675054051289276448),(1246,106389936675052950703570969),(1247,57128644842754463595454510),(1248,120410617364573),(1249,423371354281492506),(1250,3468267141473241481242),(1251,3468267139824309649430),(1252,120960977551547),(1253,1040451924875935951),(1254,123705595478158),(1255,4169387533111950434336),(1256,13208413754460270772294),(1257,96723363809081482778370080),(1258,1121523315976364201),(1259,76472970648196654032027802),(1260,114363102445743),(1261,1612347497450889254),(1262,10257078785413855985670),(1263,18777556488058129388781529378379333666),(1264,120410617757883),(1265,13208413748962376736809),(1266,15839617250),(1267,118209178165311),(1268,136129065544313701107162930590431700123682),(1269,100949475365906288218857546),(1270,2454451367623817491130021256298518),(1271,1040450275608510671),(1272,827009236169686802115452338255),(1273,1135020365459497041),(1274,109962371203209),(1275,2028466291749552967052931537059858),(1276,837770698043064486),(1277,29319698108436787558088721),(1278,123709487784078),(1279,14698152078),(1280,7600761199081552486428),(1281,1135033563759697991),(1282,118761685926041),(1283,203424885522482),(1284,36574175430875644418187296),(1285,13761721467540317995042),(1286,11806353090426855424025),(1287,1612398074985767010),(1288,3468397761807837020182),(1289,10738647183),(1290,1310870),(1291,13872496536165609562167),(1292,16174661678),(1293,102266863665302),(1294,13892796566),(1295,96218006134929),(1296,1035945575932321934),(1297,279805582297415733729370046486),(1298,972895730301067417),(1299,12322848430735546228806),(1300,67963555842068352477073370509482319890),(1301,1121523315238314134),(1302,120960977158287),(1303,1121521666105204940),(1304,522471439153643582),(1305,1135043460975173737),(1306,1396148323836420134),(1307,113809990828177),(1308,129206576603278),(1309,1044962122311327951),(1310,113810192154769),(1311,11745362077),(1312,127008023118031),(1313,10738704526),(1314,3579091721653196283921),(1315,100616052621465),(1316,1117005969499996217),(1317,96218677100583),(1318,13624410254),(1319,1630427866859126826),(1320,123616354661145993307029538),(1321,8523233532751855911081),(1322,1121523865061097589),(1323,12617998387),(1324,8855220866388411465777),(1325,14462490573459618586630),(1326,15975159617400802197518),(1327,2434149150677748454006948261855266),(1328,1135011021960085660),(1330,8486331036854822174870),(1331,27586958531725566733702461551460960173513735553030),(1332,103366643802266),(1333,12550586510),(1334,123706803404945),(1335,12550668430),(1336,8412701699742960402574),(1337,1035930181158944918),(1338,102816552444058),(1339,14698070158),(1340,1035927981598662798),(1341,1121496924475826326),(1342,1860036679789371414),(1343,118209782341786),(1344,1040432681274695830),(1345,1589820702147141654),(1346,1116991675178483832),(1347,125908511481958),(1349,1058472370632253582),(1350,3468267135425726201894),(1351,103371422700298189270614038),(1352,968374537145204799),(1353,1666395640378908759),(1354,8412728729038313152669),(1355,20106601897586539520666268628722851846),(1356,8412557571359201657000),(1357,1022417732472488078),(1358,2292159898610742275262896285294626),(1359,846779546028294310),(1360,12618117932005862875158),(1361,9150666051479267631279),(1362,120406858768467),(1363,13960339627),(1364,69823878640316744065187990),(1365,1040449723772100783),(1367,14832754783),(1368,8486430115490425069607),(1369,8265123242997524987979),(1370,8633913996085943459883),(1371,1008905284121591904),(1372,1035926881885814886),(1374,9150620988537844391975),(1375,11806425148020893278240),(1377,1950125162796302374),(1378,100616052613265),(1381,11806461196059500052505),(1386,127005875372207),(1391,10847144907794660253719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518804,get4 s2518804 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518804 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c743e7877f0b55 0xdd44af852a94c7 0x56e0ad814692bf 0x19f616d84950cf9) (w 0xf92544c0b10b1d 0x49216cc3e305b2 0x4c44ed419b8336 0x1dac2fa876c955b)) (q (w 0x5bc3f24abb8ece 0x5bc3f14ac18eda 0x2042754ac78ed6 0x12ac4f24081812e) (w 0x2b2607c86e689d7 0x1f72566c7d10249 0x10343ca4acf85b6 0xdd44114ad18dae))) (q (q (w 0x2b5e3d7812495a7 0x1aaa56cc40d0ed9 0x1afc0924adb881a 0x1bac20687ec95bb) (w 0x2b6656c86d295c3 0x1ea2571c9f30909 0x2b8a572c6eb07fe 0xdd44024ae795c2)) (q (w 0x11dc240848315a2 0x1b9c077870695d3 0x2bae4a48a8a81df 0x1dbc576c16f0fcd) (w 0x24ec4e589a895df 0x2a1c51d84df106a 0x294a26fc4af05de 0xbbc1f9493b8236)))) (q (q (q (w 0x247640c891c9353 0x272e3c384490ded 0x1aca529c4cb1239 0x1db43b3876b01ee) (w 0x219e433875e81ef 0xdd424281b10c8d 0x205e26588168363 0x1e920e7c1cf0a31)) (q (w 0x1c1a578c6e707fe 0x22ea579c6ad070a 0xffc3ae4af5816a 0x1144ff4af78da6) (w 0x29360228a4c95f3 0x2bee022809901cd 0x38a07bc0f70da5 0xf43ca4afd816a))) (q (q (w 0x59400b4aff8d8e 0x59604c8a90802f 0x9da139c2a304e5 0xa8c13842778546) (w 0x2156151885484e3 0x21e21edc47507b5 0x11ac249487988e6 0x65607f81948927)) (q (w 0x1a7a237c46f1375 0x128452f469f854e 0x5c608781709377 0x192a278c4a309e1) (w 0xaa4410464b854e 0x28261548a089043 0x27122cfc4a30b3d 0x11c429749c58546))))) (q (q (q (q (w 0x1a2e152868a8a5f 0xbb2491c1111245 0x11b435242ed8546 0x11ae23584d08d4b) (w 0x1a22268c2a30e19 0x11c416c446d88da 0xe087800285b3 0x24d229bc0550a6d)) (q (w 0xa9c42146898546 0x159615185648e1b 0x1392238c4710d01 0x11cc16f44e58552) (w 0x1a061bb835a85bf 0x9ea421c02507d1 0x1743da40d981b2 0x1aec22486ac926b))) (q (q (w 0x2a46265851894bf 0x11c2580c0991429 0x79413e4b03892a 0x243e487875c960b) (w 0x1ec2583c0af0e15 0xde41ed4b0985b6 0x1f7c57f87951617 0x10043724aff8d8e)) (q (w 0x50c2764b0d8f46 0x1acc5488760961f 0x2a46151876b0ece 0x1d763ae83fd0ec1) (w 0x1b8a588c4010dcd 0x188a589c7a10802 0x1ea43f387e11406 0x2c5e02a8a8a962b)))) (q (q (q (w 0x1f1c58cc3fd0f51 0x12d400786149637 0x2c76028827a896b 0x16ae26784cd0b55) (w 0x1bf258fc3850d91 0x46c2d84b21879a 0x25140ae84de8b63 0x24d43db44df9476)) (q (w 0xff455b49358f62 0x1f0a542c8c3150a 0x2c8e3f487a507fa 0x1eda592c75d0ed9) (w 0x49c4814b278892 0x15140d384b89653 0xfc41f983a105a6 0x1de03b820c834f))) (q (q (w 0x13e20d3c495034d 0x95442744f9808e 0x213e3fd8477054e 0x1c32595c1cd0365) (w 0x2cb6242864f0c06 0x160a597c0f90da5 0x68c1a5458388ee 0x1540df850306d2)) (q (w 0x294a0d1c185065e 0xd2e3d886db04aa 0x39a281c09311c9 0x2cc6075809300a2) (w 0x69a599c2a70e71 0x12c30f41a7812e 0x2cd61f280668c3f 0x2a4635981d91521)))))) (q (q (q (q (q (w 0xf8c05f86970e59 0x1cac53580831542 0x26f4026844304f6 0xdd4316887f0e52) (w 0x158c212868d0d26 0x1fec07c8255109e 0x1a4e15387350996 0x14663f885190d5d)) (q (w 0x213e08180bf148d 0x213c35780fb0a31 0xa9c39a84cb0d26 0x138432486ee8a33) (w 0x9407580fd0fe2 0x2c0442788e10042 0x103441687fb04f6 0xa9c39a84cb0a32))) (q (q (w 0xa6c4eb44e188ee 0x1ff450745198506 0x1a4e224846a8c93 0x2fc427c0511295) (w 0x13840c088e5137b 0x49c01581c289c3 0x27644ba82d3104a 0x12c1b783750eb6)) (q (w 0x1b4c12a80f7084a 0x2a4207bc2a30ece 0x11dc07b80930c3e 0x3de15184e110b2) (w 0x187c35981d90c41 0x2b64592809314fe 0x2cba212c2a308ee 0x216421280f71662)))) (q (q (q (w 0x6ea07bc2a309c2 0xa7411b810b03be 0x29a414380e50a32 0x1f440c080bf00a2) (w 0xa9c39c850311ca 0x11dc15180f70ed6 0x11407440f78b06 0x14640be89d68377)) (q (w 0x73c12a86aa884b 0x2cb20e7c4cb132e 0x73c371882904aa 0x1b5c22e86da839f) (w 0x1b2c36c81b10d26 0x6c6265899704aa 0xdd41f4832d0f1d 0x9543498b2d0f62))) (q (q (w 0x6c437187a10e06 0x20c04c81cf032a 0x3a402281ce8363 0x6c607b80730362) (w 0xa2402f85090ae1 0x200c33985470886 0x73440c882f1346 0x6c605f81b080bf)) (q (w 0x117623b8099127d 0x11401188f50215 0x11dc270c0e901c6 0x160c0d8845d017e) (w 0x1b2c14e82f28363 0x6c407580f301f2 0x1a0c30b41b18b06 0x3a408180530046))))) (q (q (q (q (w 0x1cc0e68093148e 0x1ae450886ba88bb 0x185e144880a8a33 0x117607b845d0361) (w 0xa0c0b386451519 0x117605f845c8c43 0x273a322c09700cd 0x185c0e686210486)) (q (w 0x6c407b80730c8a 0x117605f845d07fa 0x11740758a470361 0x1a9c55041b1817e) (w 0xa242fc8a0c88bb 0xfa401582831032 0x9543d2845d0f6a 0x1b9c27080830132))) (q (q (w 0x6c42c180f708ee 0x18841448a4488bb 0x1cc06f8a590d8a 0x1f44212825d01ee) (w 0x117404985830362 0x23fc40541b1817e 0x24fc0e7819500be 0x1cc2c184770132)) (q (w 0x29cc04981b101ee 0x2634355405f8362 0x3ac07d80f9148e 0x1b2a22ec05f039f) (w 0x39c2c1c0b50126 0x17c07c80f301d6 0xe0202fc45d0042 0x11140ca86c512ce)))) (q (q (q (w 0x208c4d1833b108a 0x17e43e7877f0e3a 0x1c1a1c0c7b51032 0x24c52c80fd135e) (w 0x8841fe880510ea 0xf8c033445d88ee 0xe8407488630106 0x110c21f843d004a)) (q (w 0x1cc22e89a30702 0x3dc42386350ed6 0x1aa222ec05f0362 0x32430682b50412) (w 0x100c204828f135e 0x2d41c08707108a 0x17e43e7877f0e3a 0x1ed431e88190b66))) (q (q (w 0x3043b58073015a 0x6c402f80f708ba 0x1c1c0ca86c48193 0x17c06480f301f6) (w 0xd2c34b83e280bf 0x268c50886350886 0x24c49f8067108e 0x14407488630106)) (q (w 0x32602f80f708ee 0x6c656989cb1345 0x71448189af0e05 0xb4c0e181bf024e) (w 0x1541b4836b0056 0x196423b81b110ce 0x208c1b789a30d46 0x240c0938a1a8363))))))) (q (q (q (q (q (q (w 0x120a104c6a30cb2 0x40c224882900d2 0x1d9c40087030f62 0xb4c104871b0f92) (w 0x19c04c80e707e6 0x3040d883f707fa 0x8423b80bf016a 0x1a6064805f01ee)) (q (w 0x1a402f80eb11a1 0x3cc07c86ca8193 0x2920d8cb31016a 0x322052c0a70622) (w 0x29e034805f0362 0xb6c1b789d90f25 0x2c8c1f2882305a6 0x218c31a80830f4a))) (q (q (w 0x11dc028884701d2 0x29c02f80f70fba 0x16cc02d80ca8193 0xa3c40c89af05e2) (w 0x1b9c049861f0d8a 0x1ed4422828f075e 0x2d4060876b0e0e 0x3dc06480ad017e)) (q (w 0x18a02dc0a700be 0x2b22009c1090026 0x17c053805b1662 0x13f42868a0a80b7) (w 0x61c3f2849509ee 0xa0c10381e502ce 0x24ac144870d0502 0x1a8440585f90cce)))) (q (q (q (w 0xa9c3e9871f1032 0x1f543f684250296 0x17e3f4873b0fbe 0xf1426784cd13d1) (w 0xe144cd852b11ae 0x18e40c86730c8e 0x18c36380ff1319 0x1f4c3c0871f0f6e)) (q (w 0x1c24405828b051a 0xa9c0e6876d135e 0x2a32031c73b0fd2 0x24dc3f984fb0962) (w 0xcb419887950fca 0x18c230843f062e 0x26bc31386670e12 0x73415388470d42))) (q (q (w 0x1fb43b687e90e76 0x17e02d805f0fbe 0x20c049893f0d25 0x11dc58e88e50f4e) (w 0x1e52031c05f00b6 0x23d43f640a79446 0x60402d80630e12 0x24fc053406380be)) (q (w 0xfa40418093065a 0x11dc58e88e50f4e 0x1fa43ef80630f6e 0x2a72031c05f00b6) (w 0x270c1bf83bf0402 0x124c15a89a30c7a 0x11244d780af05e2 0x18fc40c85f9051e))))) (q (q (q (q (w 0x266a053c2a3108e 0x28dc07e86c7127e 0x2064323847711a2 0x1edc05387090546) (w 0x1c7c3c087d30eda 0x1fa402f805510c6 0x16aa064c05b00c6 0x442958447088a)) (q (w 0xa2c064879506ea 0x1e0438f8803051a 0x206433986470fa6 0x1db415187e90fbe) (w 0x32602d87b700c6 0x764065c1950d8d 0x1edc05387090192 0x1db43e987810e3e))) (q (q (w 0x32602d87e900c6 0x17c3ea80550ad9 0x19a02fc0c900b6 0x944f580f790c6) (w 0x44221843f062e 0x189c064805f0f2a 0x1f7c40c88470c8e 0x18c3b682a30fd2)) (q (w 0x18e05f805f80b6 0x1edc05380b50e11 0x1db43e987810e3e 0x1fa402f80630182) (w 0x32c384405f80b6 0x16c02f80f301f6 0x18b41698b3480b7 0x12041cb864706d6)))) (q (q (q (w 0x20c049893f0216 0x11dc02980e501d2 0x120445988c880bf 0x18e23b882d0e56) (w 0x1e1404980df0795 0x235c4d183fd127e 0x11dc02f8063054e 0x256c049810a80bf)) (q (w 0x18e0c088e511a2 0x18c02f85790461 0x26fc582405f88ee 0x1cac24a846b08e2) (w 0x1b62031c7350e6e 0xdac12a82d30716 0x180c452836f0d3e 0x170435188230a32))) (q (q (w 0x20c49f8063054e 0x290c074802b01fa 0x65423b80530b0e 0xb6c18e89fa80c7) (w 0x1cdc39587290d5e 0x11dc1538735105a 0x191c2bc8ae28193 0x3f452340cb9032)) (q (w 0x3a4015894a8213 0x14c2c380630297 0x32a031c05b00be 0x213c47240c98192) (w 0x65403180c90302 0x16c02f8109127e 0x29f4033406388ee 0x3a457380830c8e)))))) (q (q (q (q (q (w 0x61c4a48aeb0a26 0x24fc0ca849900c6 0x11dc02d805f0212 0xa9c309869e80c7) (w 0x2ec0ee8ad68193 0x604028890912a6 0x2ec064872c8177 0x18c36d86bb04aa)) (q (w 0x16c02f81950212 0x18e12c896880bf 0x17c431809900a6 0x444089854480bf) (w 0x16c2bc87b88177 0x4462bc87e68197 0xad2089c3a90ad5 0x1e0c13382b90326))) (q (q (w 0x247440f85f9088e 0x1dba0c9c8191346 0x77615181b18af2 0x167c0cc842b05d9) (w 0x94c24a830109f6 0x1f9c39087e1049e 0x199c3b78aef0326 0x64e4d184470d42)) (q (w 0x29ca100c09914e5 0x18d42e882098106 0x80403383fd108e 0x96602d805f03ba) (w 0x18d42e8808311c5 0x99e03383fd108e 0x99a150c2530541 0x16c02f81dd14fe)))) (q (q (q (w 0xa8c3b7405f84b2 0x17e02f80ca84b3 0x32e450802b07d1 0x52a133c33107d1) (w 0x17c44c83e9004a 0xbc61f187a88297 0xcb43d48a0307bd 0x10fc1d088470c6a)) (q (w 0x52c4d18443087a 0x2c7444c414b80be 0x15ac3f3414b8296 0xac14381e50fc2) (w 0x19fc21e843f0742 0x17c4d186a30886 0x52e02f82970296 0x8fc1d9815b0101))) (q (q (w 0x56404c8109140a 0x11dc15387fb105a 0x69c570408187ee 0x19fc58c87e10fce) (w 0x17c04086a30cb2 0x2060a5840d07ee 0x11dc0408a7f1635 0x15e402f82970296)) (q (w 0x824178408180b6 0x218c1d088470c6a 0x10fc0408859004a 0x21644d18443087a) (w 0x283a0a5c05f0102 0x25c51883f30aaa 0x1f843f386eb092a 0x19641fb84410742))))) (q (q (q (q (w 0x24c43f341a78d46 0x69c18b87e115de 0x19c20686a10cce 0xcc422041a787fa) (w 0x1bac00989f28413 0x29c416888d706de 0x74255844308d2 0x141c27f843f1292)) (q (w 0xcc41d8840d08ee 0x19c0d382090766 0x215c24c814b07fa 0x16c02f808110b2) (w 0xad4129859e8027 0x13d42a5826902da 0xc5c518854509f6 0xcec21e843f0742))) (q (q (w 0x17e433f86670886 0x1a844d18823092a 0x1dbc3f388190d46 0x147412c87e10e42) (w 0x268c22180bc8297 0x17c040814b04b2 0x29fc033405f80b6 0x15e4009805f07fa)) (q (w 0xc24054401380b6 0x2fc009405f860a 0x2a60c987b88103 0x2a41fe820100cd) (w 0x1474040885910ae 0x96458a40a980b6 0x49c01480810b0e 0x9c05480210386)))) (q (q (q (w 0x26403140818026 0x2a40408537017b 0x4c060805b0026 0x4e0098499128e) (w 0x161a040c7150d75 0x4a054c0290042 0x1aaa009c05b0af2 0x4a0a5c0fb01f2)) (q (w 0x3e42c14193839e 0x3ac01080e701e6 0x1fb2009c1930026 0x4c02d81938af2) (w 0x32c45788a0834f 0xad410c8272839f 0x39a100c6010be2 0x2a5c2b142098202))) (q (q (w 0x17f43fe88090966 0x20341be83830bf2 0x15cc26581d90b32 0xbd403342f184aa) (w 0x1e5c23987b88603 0xc2625384ea860b 0x2872188c8fd0ac9 0xca421f434b8182)) (q (w 0xdf606283e88653 0x110421f8451076d 0x260421d4381805e 0xec624a89d0875f) (w 0x23321dfc7d905a1 0x34c36b43cb8182 0x30451680e881a7 0xe02215c09907d3)))))))) (q (q (q (q (q (q (q (w 0xd2a21dc0c1065a 0x1e5221dc43b0132 0x19c23a878f01a6 0x39404980eb03b2) (w 0x26544c8899301d2 0x34e21d802f0182 0x30406980250701 0x4644be8a6481a7)) (q (w 0x29cc34881cf14c2 0x38c082810114fe 0xbc06980990182 0x34e017857f0146) (w 0x123c4ba43818602 0x9ec073802914e6 0xe0404c805310c6 0x86c4a8427b805e))) (q (q (w 0x17e43fe84cb096e 0x222a10dc5fd1012 0x1604069827b017a 0x30419440d3805e) (w 0xca655783ca84f7 0xc021c0c0531471 0x11d43cb43298652 0x1176060865e8877)) (q (w 0x15ec21dc43b00cd 0xca61948471805e 0x34e1948a4101a5 0xca2239c1cd0a4d) (w 0x304071848d0856 0xca6194802f0132 0xbc2bd80d3060a 0xbc04c8a15091e)))) (q (q (q (w 0x11d62ca893a81a7 0x34e06983290601 0x10da180c1270985 0x25e2194c24b0262) (w 0xba41df44b18fb2 0x114c22a848707de 0x1dba1f7c02f08a2 0x130e14488fd05e6)) (q (w 0x12c2275c0f10d55 0xc1227fc02f04f6 0x13fc28cc02f0af6 0xbc243802f0af6) (w 0x34c1258078890f 0x14a42a589de89ff 0x135c26a85611252 0x17fc2cc8809121a))) (q (q (w 0x76445a83790bfa 0x1e0c3eb86c90f2e 0x15cc3f587e70e42 0x1356017810701d6) (w 0x183408b81e910c9 0x1304285850d024e 0x132451984d70a52 0x17fc2cc889f121a)) (q (w 0x76445a83790bf2 0x1f5c3f586c90f2e 0x103c3f387210f06 0x3ac2b984d5080e) (w 0x1bac24d802f020e 0x10f22b5c02f020a 0x15ac03c456d81ae 0x34c01784910b02))))) (q (q (q (q (w 0x38a2b5c48709fe 0x11441df44398872 0x15ec017856b08a6 0x28c3f643bf805e) (w 0x15b41f843bf877e 0x30c2f6876e8ad7 0x1c2c1688327015a 0x34c03c84ff0fb2)) (q (w 0x15ac1d9810101d6 0x121c1df802f0922 0x114418482d0864f 0xefc017832708a6) (w 0xecc13d82d08613 0x1f5401784910ad6 0x28c18487d512e6 0x187a13dc487005e))) (q (q (w 0x179c0714309812a 0x1462193c095140a 0x1b5a13dc47104f6 0x3d435643bf8802) (w 0x20c10d445381da 0x34c109421b8652 0x4d40428986890f 0x1b8435f81d905e2)) (q (w 0xbc0758105020e 0x216069874d093a 0x4c44b3821b0e19 0xbc06980790b02) (w 0x276432485f88437 0x1b2439e8495116a 0x1f84265821b0dd6 0xbc2bd85810fd6)))) (q (q (q (w 0x86e017857b0fce 0x41c2f08a410fda 0x15ec13d80eb020a 0xbc601780d300f2) (w 0x1e412584530435 0x260c072421b81a6 0x13410d87ec89ff 0x1a1c193898f09fe)) (q (w 0x137c178857b0922 0x126c017858104f6 0xc9e27586ca8437 0x15ec2b18a330fd5) (w 0x1b9a275c02f0b02 0x1b222b5c6c501ea 0x15ac375856d916a 0x15ec2b989650572))) (q (q (w 0x1fda2c1c02f0b02 0xbc20980e707d6 0x1a54301858287d7 0x126c2c084df09d6) (w 0xbc06980790bc2 0x1cec07a891a8b07 0x160c37486c70fbe 0x17841f58037009a)) (q (w 0x86c1fb841b090e 0x160413d849b09be 0xbc401780d300f2 0xe04017857b0fb2) (w 0x25cc1e5421b84f6 0xbd413d802f05e3 0x15ec3ec821b00ce 0xba41ea421b805e)))))) (q (q (q (q (q (w 0x146417a821b00ce 0x1cec55e843684f7 0x1e5a1eac0d30eaa 0x1b243f584cb0782) (w 0x15cc15c85ff121a 0x1cf419487e087d7 0x49c28a81c307aa 0x10fc015899f086e)) (q (w 0x3ac04180d701b6 0x160408286d1020e 0xbc24680d300f2 0xbc24683e90936) (w 0x9ec051848d0b76 0x1f8206bc02f0436 0xfb44a087ed07d6 0x1c2c4b2844101da))) (q (q (w 0x126c57c8051004a 0x1b444c780c112fe 0x115c0698581012a 0x10e41f84329805e) (w 0x243429387ea87ab 0x132422982b90bfe 0x146c08c8145098a 0xfb424c85050a12)) (q (w 0x110422f89650046 0x2be419888d112fe 0xca4368898f0182 0x160422b83d5012a) (w 0x106405180d70922 0xb1c069802f0ae6 0x15ec21d827b0436 0x36c4b54145805e)))) (q (q (q (w 0x514174802f06d6 0xfbc24840db8436 0x86c017841901b6 0x250206dc14504f6) (w 0x86c06982eb13b2 0x267424d42e9828a 0x9ec10d82eb05d2 0x15b43f542e9828a)) (q (w 0x1a5427f8603009a 0x19c20082e909d6 0x7ec06b80db028a 0x15c2b7873a85d3) (w 0x1db406180e5006e 0x1c2404480b301da 0xba43d387550fd2 0x36c0a280d30da2))) (q (q (w 0xbc22b81fb01ae 0x9ec1e5898f04f6 0x25ec24840b3828a 0x35c05180b30756) (w 0x86c16382cb028a 0xf0436140a3805e 0xbc2bf80a28167 0x27f206bc8df0147)) (q (w 0x1faa06dc0951426 0x28c01785190726 0x7645198598828b 0x1b44051836f0ae6) (w 0x86e07a80d3013a 0x126c26f83950d92 0x28c01785190726 0xe1c2584145828a))))) (q (q (q (q (w 0x1baa13dc0a3005e 0x1baa163c02f020a 0xd8c4fe42e9828a 0x28c1c382e90cb6) (w 0x2aa174c02f0a32 0x1b841328015012a 0xb1c1748123023a 0xe54069827b028a)) (q (w 0x1464051802f071a 0xbd4033802f0af6 0x28c1b78904802b 0xbc2bf80148157) (w 0x5160fd87ea802b 0x86a0fdc45d0029 0x20c4c788a30602 0x1b2407884c30cb6))) (q (q (w 0x1c2c18683030616 0x114422b89730732 0x28c017848b0692 0x86e0698757002a) (w 0x164c0f4829100ed 0x14a4286850b0c22 0x166448684d70aaa 0x76420385fb0bfe)) (q (w 0x1b2426a88b5081e 0x414083870b0dd6 0xbc2b980eb0202 0x1f9c28e80a306de) (w 0x92c3eb87830e42 0x7ea03bc0d30eae 0x1fb403b849b0436 0x41c57c4077828a)))) (q (q (q (w 0xb3c1ce802f03f7 0x51428e80770596 0xbc2bd80150146 0x28c442802e80ef) (w 0x25e41d983ae828b 0xbc1c6838705a2 0x1dc00a81450146 0x15c53c80e4828b)) (q (w 0x21405587330437 0x1afc51d87cb092a 0x1f543a687cd0fa2 0xe540a284a70952) (w 0xbc03b83530726 0x15fc1eb80a301a6 0x541e58471005e 0x123c22e401581ae))) (q (q (w 0x35c18280a3005e 0x25b424c894680ef 0x54029832f01ca 0x19c051802f091e) (w 0xbc2042c07705ea 0x540428833094e 0x1dc1c68393070e 0xbc2bd80a3005e)) (q (w 0xbe2298326802b 0x1de36980ed0de5 0x1ee2042c0151031 0x3ec36140a3960e) (w 0x3d435e40ab8f82 0x1762069c14b0dba 0xf0206bc0150262 0x3cc37d41458996))))))) (q (q (q (q (q (q (w 0x9960e682b28297 0x2b2213dc6d10571 0xa9c55f429186ea 0x1b0409886b0858f) (w 0xba605b8916859f 0xbc63ee81310ea5 0xf7a17ac0151349 0x542424301802a)) (q (w 0xc1600a84808607 0x10ba193c0150861 0x542414329802a 0xd8e00a847e8693) (w 0xf9a1c3c01507c9 0x541f14393802a 0xe7600a84348733 0x21721d5c01507c1))) (q (q (w 0x541ad43af802a 0xd7600a835c86b7 0xd7a1acc01506b1 0x544d1435f802a) (w 0xf7e00a899a87ab 0x207a1f0c015138d 0x542e043e3802a 0xf9e00a86a287cb)) (q (w 0x211a1f4c0150d41 0x542ba43eb802a 0x101e00a8a2887df 0xea207c0151389) (w 0x54513403b802a 0x10be00a89f08833 0x14e2218c0150d35 0x542e44435802a)))) (q (q (q (w 0x1ce00a8072886f 0x208a172c01505c9 0x543114439802a 0x114600a8a308877) (w 0x1342229c0150b41 0x5446b445d802a 0x11c600a885688bf 0x1a2a23fc0151385)) (q (w 0x5429d4481802a 0x121600a88028907 0x2a32243c0150b59 0x54410448b802a) (w 0x12c600a84e4891b 0x2ba2176c01505d9 0x544d744c3802a 0x135600a8a0889a3))) (q (q (w 0x14c2272c0151015 0x5452944eb802a 0x146600a895c89ff 0x2b9a298c0150d01) (w 0x5448e4539802a 0x4e00a80128a77 0x16a064c0150191 0x54034405b802a)) (q (w 0x15b600a8ad280d3 0x205a191c0150645 0x54053456f802a 0x5600a81a6814f) (w 0xe1a0d3c1bf00e5 0x70403945738c6a 0xc7429787a28aeb 0x101420586108a5f))))) (q (q (q (q (w 0x160e4408302880b 0x19cc1a483410a51 0xd222cac37b0c8e 0xf422ccc371088e) (w 0x15dc11e83f1042a 0xc3e18784e8842b 0x6ca1e8c15f0b61 0x160c34f414f829e)) (q (w 0x138605f84e08367 0x1fba274c0ff01c5 0x5544dd458382de 0x53e0a783128b43) (w 0x16ae30185dd1361 0xaca10ac2150acd 0x163c08b82450516 0x6d4094812f02d2))) (q (q (w 0xa9430185dd036e 0x170616983868b5b 0x14fa19fc0bf067d 0x180c1f2453f810a) (w 0x139615384e48b93 0xd722ecc16f081d 0x179e1ba830311de 0x17b6074895901c5)) (q (w 0x4922f8ca9b128d 0x5de0c0817712a6 0x8521cfc061073d 0xea417a45fb8842) (w 0x17f61d4839c85eb 0xa0a2ffc1b700e5 0x7cc3b546138536 0xdf6015837c8c2f)))) (q (q (q (w 0x193432880370735 0x18861d483928737 0x23620c4c37d0311 0x2fc212437d810a) (w 0xc7e18f875e884b 0x1bf2311c0530cf5 0x1ca31ec7610c1e 0x19fc1f346459026)) (q (w 0x14ac04286728c93 0xb961d482e48c9b 0x216a328c1d90a51 0x196e1f7837d121a) (w 0x1ee03d829f043d 0xdf20bdc17b0e89 0x14bc1ad421f839a 0x14be46583e8853f))) (q (q (w 0x1a641f2467b8752 0x1a1e4a680d08d03 0x29ba345c66907dd 0xe141a446938206) (w 0x1a5e1ba83028d2b 0x136234cc04b0381 0x88c29944d982a6 0x14ce31383ea8447)) (q (w 0xd2234dc0eb0909 0xfec308469f86de 0x14cc2fb46a187f2 0xffc54183028bef) (w 0x3c414784848d47 0xb6c2b983ea8d4f 0x1afe540805a8d5f 0x15dc2bd805b0f85)))))) (q (q (q (q (q (w 0x8fc36bc7eb0286 0x18740d08acc8e2b 0x60436b8217037a 0x1b5c0c08a9f0e2a) (w 0x6f618e839a8343 0x255c0e1804703c5 0x6044de81a0808f 0x85e31a83ea8343)) (q (w 0x1a2c27d431d8602 0x1876125876c8737 0x190e19f81870c85 0x141a207c1f3081d) (w 0x157a345c32f030a 0x55c41e455f8656 0x176a0abc183037e 0x92411645db830e))) (q (q (w 0xdbc16989ac8daf 0x7140e685748e2b 0x10fc49984408aeb 0x1e3c08987848e8b) (w 0x1efa3d0c7870f22 0xffc35547a3920e 0xf5455283988fdf 0x17423fbc3e7114a)) (q (w 0x1882401c7b915ca 0x2c0c396462185b6 0x202e39587370e6a 0x203635788fb0731) (w 0x1fec45582a70ce1 0x204e02989008ce3 0x205e169838700cd 0xdbc21c857f151d)))) (q (q (q (w 0xf9c452881706d6 0x14c07280eb054e 0x204c04c880b017e 0x205e0f28083046e) (w 0x1f1a40cc2a707d5 0x2bc43e1481f95ca 0x207e2bb881e9043 0x205c04c80930afe)) (q (w 0x15ce2b98818902f 0xc601980310215 0x394085863900c9 0xa6200bc0bf002e) (w 0x5c0be80bf0952 0x15fc018802d06c2 0x12a4212812502fa 0x205c26384c113aa))) (q (q (w 0x8dc0fc805301ca 0x5e24d80bf0126 0x19fc3d0880d00cd 0xa9c40c83e70c6a) (w 0x126c2f7881f1016 0x5c04980990106 0xd1a00bc1e5046e 0x8dc00b80318302)) (q (w 0x25941538484802f 0x5a019c7390ad6 0x26fc23540178afe 0x1cc397867101f2) (w 0x15fc14cc6cf0e56 0x34a1a3c5db0e5a 0x176c14484e50afe 0x1394075898c86c3))))) (q (q (q (q (w 0xa2405f834706c2 0x20842e843478bb6 0x20640198635132a 0xd1c3da87390f4a) (w 0x26242ed8289017e 0x15f411b8083002e 0x1e4a00bc0930132 0x13943ee88210d5e)) (q (w 0xa9c2bf80670bde 0x126c04982370106 0x39407580cb0512 0x99c2be84e71086) (w 0xce05f8099002e 0x1ca439a83ff1445 0x17bc39787390d9e 0xcc2bf80670386))) (q (q (w 0x210c07284e701d6 0x99c065849b04f2 0x26404980bf002e 0x5e2be82370106) (w 0x1faa019c44908bd 0xe8c3e14279839a 0x2fc39243478d06 0x1fe435143618546)) (q (w 0x32c367802b0e5a 0x218c04180930e56 0xa0c075805301d2 0xa8c392836105e6) (w 0x20c2f640cb8e52 0x24c50e42998532 0x11ae4f384e08747 0xa7423b83a30532)))) (q (q (q (w 0x139a14cc2a30e4a 0xe8c151872508d6 0xd8423b82990e5a 0x1cba065c7290196) (w 0x1cf406582998af6 0xa9c065c2a50e46 0x9f433c81e286c3 0x11ae2c0876a8747)) (q (w 0x26458b818511ed 0x8dc1d144e180ae 0x2fc0c0881312a6 0x160402b88e51216) (w 0xe8c15188108747 0x204a1d1c3610d3a 0x1a7405f8181112e 0x1c544ba45ed86c2))) (q (q (w 0x15dc3b746399316 0xac47b80150cf3 0x1d840338af70c72 0x26404980d30bda) (w 0x15c34e82a30106 0x23a22f6c3a306c2 0x2a040544639816a 0x23a431c810b0142)) (q (w 0x1afa31cc05701ce 0xfc420b84210712 0x191c2f283270742 0x219c085836f0692) (w 0x30405a89710ebe 0x1d943b0863902b2 0x3ac47480ad0546 0x17b4472805701ce))))))))) (q (q (q (q (q (q (q (q (w 0xc9e1d183610d3a 0xe2601388f70151 0x50c55380610381 0x108c18f43a391ee) (w 0x15dc2b3806712c2 0x1ffc479431f8546 0x543cd87bf0f86 0xed4092831f127e)) (q (w 0xb4c13a82c90596 0x49c11a89d911f2 0x79c4ad81db00c2 0xac19688c10386) (w 0x26541d18587062e 0x24c0ca838910ee 0x15c09e80830132 0x175c0308970827b))) (q (q (w 0xc9c09e88e901ce 0x4f634e836100ae 0x4f43ad88e506c1 0x24043ad41db8546) (w 0xd840d488e10546 0x2fc0c08897027a 0x1a7409e875b03b6 0xdaa09ec2a306c2)) (q (w 0x25ba0edc36d0686 0x5c11f41e78976 0x9d608f8656846b 0xc0a165c3fd0609) (w 0x8d411d431f87fa 0xc9e0e68ac6846b 0x2102065c0cb00e5 0x209c09e43438552)))) (q (q (q (w 0x99e061826686c3 0x2caa1d1c2a30c1d 0x27b409e4417854e 0x12ee15184d08847) (w 0x5ca268ca230279 0xa8c3534173821e 0x136625084d88bcb 0x73a1c4c0210711)) (q (w 0x2fc0bb41cf817e 0x17b615389d282ef 0x8022c1c1910b05 0xa9c2d542018546) (w 0x29e07980a68b57 0xe561ca804d06d1 0x35a009c5530025 0x31442140d78552))) (q (q (w 0x5de02881768c1f 0x2452034c55300d1 0x230403946398172 0x195e15c870d038a) (w 0xa7c1ae8b090f31 0x79e18381e68d07 0x2c2a183c03d0d89 0x72c35e46a38a66)) (q (w 0x1afe04286468d4f 0xc0a367c9f30871 0x1d8238ac3d715ca 0x9543b64723965e) (w 0x25543dc47258da6 0x1cbe0ec865a8e53 0x1fa230ec61d0e7d 0x1fa23fcc7530496))))) (q (q (q (q (w 0x1afc261480b8ada 0x1afe47e876e8987 0xa52406c2db0601 0xdc06b42958286) (w 0x205e56787929027 0xa46182829106c5 0x10cc37e80f10d79 0x10ce1ba876a81e3)) (q (w 0x207e34b88b31019 0x1212023c185008d 0x62c0b9482392ca 0x26411e417384e2) (w 0xbf404f418b8486 0x20962f483e4813f 0x1f922cdc59b0a3d 0xec2413c751129e))) (q (q (w 0xa3c37b43b185b6 0x20b60e585e49053 0x1942417c16f05d9 0x44c3ee483386f2) (w 0x21063d287b50fc6 0x1ec2421c1cd0a51 0x1edc3d987990762 0x12d625a84b28f33)) (q (w 0x1ec63ca880b0f89 0x202e079857b0f89 0x211e3e280fb0d8d 0x10e450084490101) (w 0x954365408187aa 0x142c17c8610909f 0x125429283c713a2 0x4e427f84cb0bea)))) (q (q (q (w 0x2c2c8858d0b8a 0x17a451a86890516 0xf9c32c880907ca 0x74c15280850ce6) (w 0x156c2c6400b83ae 0x4e612282470792 0x13d20f8c08b03e1 0x283217cc335067a)) (q (w 0x1b7219ac6e90bc2 0x1bf227ac6cb01e6 0x156e27a80f901da 0x17163b484950ecd) (w 0x10e22fac6310ea1 0x15c0a4463187fa 0x216e0b7834290af 0x256a42ec9711439))) (q (q (w 0x262a43ac091004e 0x7942ec4877865e 0x19242a24881815a 0x2a12445c1e5110b) (w 0x2a4c3ce48978aee 0x1e76252849f0f5a 0x1eb636081130d85 0x179244cc96506f9)) (q (w 0x291c27a489f83b2 0xe4a450c0eb01f2 0x15dc38548a3842e 0x110c21f8230915f) (w 0x21c60228870887f 0x3ac07c80f109ea 0x7140e681a6916b 0x1cc2eb88d0834f)))))) (q (q (q (q (q (w 0x3ac15981c5039a 0x182c1f286810c06 0x46c4bb42b3915e 0x5dc08d84249197) (w 0xa9c46e86f30dde 0x5da466c7010546 0x5de0c080bf1112 0xacc009849b1545)) (q (w 0x714450848491af 0x50c47b89570042 0x22bc38482b30026 0x1c2c466857b0dfa) (w 0x1c240c288d69143 0x15ec37e851d115e 0x2286450870b119a 0x3e40788ac50d95))) (q (q (w 0xacc27286cb81d6 0x233445080730dfa 0x257a159c70b0af6 0xa3414580850ce6) (w 0x1be437d86f307fa 0x3c445a8af905e6 0x1bfc23b84d501d6 0xa2438486f50dda)) (q (w 0x1bc40e682a70566 0x15ec38548a1915e 0x228645088d78dfa 0x10e2365c6cb0df9) (w 0x734153865b8cb6 0x15ec37e86cb11b3 0x22bc38488a10e16 0x22841ba88d69143)))) (q (q (q (w 0xf940938ac29143 0xa0c0f280210386 0x1c2435f818111aa 0x22bc46e86f10512) (w 0x5de380817691bf 0x1be437d83fd12bd 0x3c445a867315f2 0xa2c240808501d6)) (q (w 0x1bfc0bb86f3051a 0x1bc438486f50dda 0x15ec37e88af11ba 0xacc45086ef11be) (w 0x1bcc005870482ef 0x764356893909f2 0x1bf41ba8177038a 0x1bc430588df0af6))) (q (q (w 0x1c2437a86ed0dfe 0x228437782b3115e 0x255c0e2865a8017 0x1b2c1ba80130286) (w 0x1c242bd88cd0dfa 0x2c45086ef115e 0x2bcc46c400b8e16 0x154024807301e2)) (q (w 0x4f428e88af0e12 0x15ec37e800b0dee 0x20ac59485748093 0x182c45a83ef06fa) (w 0x1c24381805b0b0e 0x1bf409e851d115e 0x1bdc1b682d30af6 0x20c4da40558016))))) (q (q (q (q (w 0x156c45280f1070e 0x1be41fe83e70872 0xdbc169805512da 0x22bc384836906da) (w 0x1bf400586f7027a 0x12638580490af6 0x235a02ac1a70a55 0x1cc09886f10026)) (q (w 0xb4c48181270386 0x20ac02a836f06d6 0x132c04283ef0ce6 0x15645787090e06) (w 0xff41c380831439 0x229401488af0e12 0x1be41b582d307ce 0x9402a836f1482))) (q (q (w 0x1bdc024813d0056 0x39202ac8d70016 0x15ec37e83af01d6 0x21402a81a70e16) (w 0xa409e88af0e12 0x2c02480250056 0x12628b85048017 0x2c38385790e15)) (q (w 0x156075837c8017 0x3820bbc5ab07c9 0x76c16841a7808a 0xb460ec86c88567) (w 0xace1778a870565 0x2aaa27cc1430bdd 0x4f41a984f902b2 0x145e0a189890936)))) (q (q (q (w 0x291a28ec1070121 0x4144874575820a 0xd4c05e872a8cb7 0x1b2e1538645027a) (w 0x59c0e28051037d 0x59c49741bf926e 0x244151869a8ddf 0x2b436386ef038a)) (q (w 0x1a6e49b876d04da 0x1c2407d89cd0f89 0x14415185e5090a 0x2b449b869b037e) (w 0x108a0dfc76d04da 0x245a136c2550802 0xdcc308469b8172 0x10141ea8439088a))) (q (q (w 0xdce1f5887f0b32 0x7260e4825106f9 0x3e412a840d0365 0x94619e883e8367) (w 0x22b2202c42906b1 0x24c540420f841e 0xce07980328853 0x1a022ccc02b06d9)) (q (w 0x50c00946118496 0x262c4d085068ddf 0x15ce20085728df3 0x151237dc96710a9) (w 0x161430481ef074e 0x14442cf866b0cda 0x240cb81530a42 0x276c0dc848b05f6))))))) (q (q (q (q (q (q (w 0xfbc41583e50bba 0xe6c19c83e91256 0x14cc43c41ef892a 0x3ac2d586288673) (w 0xe9e04c80e3085e 0x144617682af0915 0x148622284471189 0x13d21b1c40506c5)) (q (w 0xd72202c0d3032a 0x10043db44f58c52 0xe1c1c983a90db6 0xd9e16983668727) (w 0x1522299c4550879 0x304468459f8cfe 0x18a602580e88c13 0x5ca335c9f706b5))) (q (q (w 0x5ce0a881f3048a 0xb3e167803d1561 0x17fa183c3070f25 0x6441a145ff8fe2) (w 0x1834330811709b6 0x210c295834105fe 0x1e0438f890d111e 0x1daa0c8c1cd0fa6)) (q (w 0x5bc20b43419096 0x136e3af87b50f66 0x1f12330c7ff0781 0x924340466d964e) (w 0x1b2429887c68db7 0x1842298c7970e52 0x29fc53a4611854a 0x1444dc4703817e)))) (q (q (q (w 0x1fc605a88e28f67 0x230241fc8251469 0x228602b896d0056 0x1db2457c8250459) (w 0x20c45748b58afa 0xdf40e285d711c6 0x1da457c127054a 0x39c51f8095107e)) (q (w 0x14438188af01d6 0x234241fc127054a 0x70c0e2802700aa 0xa94028883f12ae) (w 0x20fe368837c80ab 0x29fc457c5770da1 0x92437588e3012a 0x9c02a88e3012a))) (q (q (w 0x209411781270386 0x924369805103e6 0x26442680950106 0x7cc1f048258e06) (w 0x1564128054909b 0x5861f7849502c1 0x20963b4843b0ecd 0x7b42b2820b0a5d)) (q (w 0x276a2b2c3e50b3a 0x136c23848c58996 0x1cfa238c1270286 0x136e3b48767155a) (w 0x101223dc37f08f5 0x235e55b88cd81f2 0x219e3b0886707a9 0x26da46ec68509f9))))) (q (q (q (q (w 0x15b43ad48df86ea 0x1762470c76b0ec2 0x85c2e848e983e6 0x4fc0ef8698842f) (w 0x6fe0df8270827f 0x1c220efc1cb0961 0x3cc3b044b19016 0x1d7443346998de6)) (q (w 0x88c27e46f38eda 0x16f42c986850cc6 0x18f2111c245048e 0x2b7c11444fd9172) (w 0xff427f463d8456 0x11fc105854e8cc7 0x2c60fb80b10a86 0x8a22a1c0fd147d))) (q (q (w 0x103c15681671496 0x18ec1f385970a3e 0x29d22a7c1f307d2 0x20f424d463b817e) (w 0x202e14685488ebb 0x124a41ec8b30605 0x1fbc35e44938b36 0x1fbe12a80c88b37)) (q (w 0x24ea477c3a91331 0x1cb2479c141046a 0x18b4074838b0186 0x26b432380370106) (w 0x3e41ba86970bce 0xb4c14c88f58196 0x58c39d84c50802 0x1ce4395825f0282)))) (q (q (q (w 0x2843fd86450af2 0x1914399842500e6 0x1a5c16985ce82c7 0x100406580f911ea) (w 0x8d439d829904aa 0x24c3fd84250282 0x15e439c81631552 0x191403987330e56)) (q (w 0x2a8c4c4849a8197 0x18ec2bc81430aee 0x92c15a40cb8196 0x15c0c088f682c7) (w 0x3ac53742998c76 0xa2448481c5090a 0x11b43a445cf8d3a 0x2142cb8647045e))) (q (q (w 0x41408181e507ce 0x26c13e808301d6 0x60447280bf11a2 0x240434e8067024e) (w 0x32c02882990b9e 0x1d5c36b86ea84fb 0x26c08188068b9f 0x29ac48480bf11a2)) (q (w 0x2222171c49b05c6 0x60c0ab8125017e 0xa6413e892105c6 0x1d7427c415780a2) (w 0xa6402881570286 0x231a065c0cb0e7a 0x1ef400987d50aee 0x48425384a910d2)))))) (q (q (q (q (q (w 0x1f620abc123023a 0x98c0ab827d8af6 0x484091811d11a6 0x48c08e88c682af) (w 0x65456e42998242 0x191604188a685c7 0x1a0234ec41b1409 0x42437046d782ae)) (q (w 0x7cc05680f90e9a 0x120c41784850e02 0x1cc13e87bd0976 0x15e414c473382ae) (w 0x198c12189f88533 0x2ae42bb87d50dde 0x474253812310d2 0x1ef40ab84a90242))) (q (q (w 0x1ce614c87d104fa 0x1d7612583fd0645 0x12a4253886900b5 0x201e14c827d0f7a) (w 0x120423dc47b08bd 0xa2414585710886 0x12b419186d70806 0x1de438c84ab093a)) (q (w 0x1f4413e87bd02ae 0x48c47887d50532 0x12760908221023a 0x3ec46b830915b9) (w 0x1ef40908123023a 0x15dc24e46d784fa 0x1d342bb8806893b 0x1d943cf86d7093a)))) (q (q (q (w 0x1d742bb87d4893b 0x1f4413e87bd02ae 0x287c56e46d78532 0x3ac07980fb0e02) (w 0x47439c874d0dae 0x9f43de81210246 0x9ac17a449d893a 0x118455c87af0226)) (q (w 0x49c2b884c10886 0x122c38082890cfe 0x129c25d873307ce 0x1ef425584a9095a) (w 0x48c08e81cd04fa 0x5bc14c87d10242 0x16a135c15700e6 0x122c098874d0aee))) (q (q (w 0x73413e87bd095e 0x1cc0b782990fa2 0x220c43c46d782ae 0x49c1698375082e) (w 0x2a1c26084bf0f1a 0x129c3d786d70f96 0x1f4413e87bd0952 0x55c039816f0532)) (q (w 0x15c2135c26b0f3e 0x1ccc380828908c2 0x7343e6826b0976 0x129c24e807313ca) (w 0x1ef40ab84ab095a 0x1d9414c87d104fa 0x484091811d118e 0x1b84174870084d7))))) (q (q (q (q (w 0x9f43de80f901e6 0x9842fd42e984d6 0x1c0c135449d812e 0x13064348068897f) (w 0x28ec3ea806911e1 0x441fb878d0ace 0x12a425684a707aa 0x87c121827d0f7a)) (q (w 0xba40908123023a 0x12fc03980850c8e 0x1a60ab82990fa2 0x1a422185710fb1) (w 0x12fc03984e50512 0x55c25584ad05d2 0x1ca034c2990fa2 0x1d74272874d0982))) (q (q (w 0x15dc38087d501e6 0x129c2b88289053a 0x55c25584a9095a 0xa643e8827d0f7a) (w 0x48403488c304d6 0x1942135c11d0246 0x9ac4634299870a 0x47409181210886)) (q (w 0x474091889684d7 0xf54034827d0242 0x9f43de81570fb2 0xb8c380406984d6) (w 0x47403480f301f6 0x9f43de81210246 0x47619683ba80d3 0x1daa090c4e70775)))) (q (q (q (w 0xfb41dd4123843e 0xd4c09e88a282af 0x9f658d87ec84d7 0xeda14ec83d0731) (w 0x16640e142e39226 0xfb4247834c85d3 0xf2e1e583ba891f 0x1a444d83cf091e)) (q (w 0x26c1f6834c891f 0x3941f6881c869b 0x123c029897106d6 0x1afc47c8822891f) (w 0x26544e682c901d6 0x4844b883b501ca 0x15ec2c0862300a6 0x123c04c8353027a))) (q (q (w 0x129e1e783ca8243 0x19a254c0691136 0xf440f144ab8132 0x264254812083c7) (w 0x2641e54121891e 0xb8c034883b079e 0xeaa171c0990242 0xeea1d5c3031166)) (q (w 0xb8c04c83cb8c46 0xf462be893e85c7 0xf2c07d836f0606 0x2252247c60110fe) (w 0x1994072801f07a6 0x188c4b88369076a 0x129c1c7436980a6 0x123c15b828906d2)))))))) (q (q (q (q (q (q (q (w 0x4f402c80fb0396 0xa721b4c06906a6 0xdbc1cb80d30b36 0x48404183cb0742) (w 0xb8c25580990126 0x47608e836c853b 0x47416983d10755 0xedc16488f906de)) (q (w 0x4f407d836900e6 0x4841d0808306a6 0x14c17184ab0126 0x9aa14ec29d0132) (w 0xb4c25583a10106 0x26414e8891023a 0x26a08ec12106a6 0x195a135c11d07ae))) (q (q (w 0xa761a9813d0b92 0x9a42a581d502e1 0x114441f868107c2 0x1eec3d180c90736) (w 0x1d243e086dd0492 0x1544a041718f8a 0x126c35e857d02e2 0xa743e1836b072e)) (q (w 0xfb4448832f0056 0x1b74124826b00ce 0x20c1a9813d0e92 0xc5c08e81210742) (w 0x5c608e809a80ab 0x170c22480d50799 0xad418183490512 0x7c04285f90c8e)))) (q (q (q (w 0xf4c1e783b30052 0xd4c09e836f071e 0x5c41f6861900d2 0x1b4200fc0550afa) (w 0x7e08e801f0afa 0x8b436885770b9d 0x261437140558106 0x15602a813105e2)) (q (w 0x1d4c10f85b70da1 0x17e41f3859700aa 0x5240394055810a 0x4741a9813d00aa) (w 0xe7c468405580a6 0x28ec32a830d1142 0x48402a8a410936 0xa4192802b023a))) (q (q (w 0x47404d801f065e 0x1bc42248694803f 0x1d243a986b10e8e 0x48604a83ba80ab) (w 0x29c400fc32d003e 0xdb20a4c05300d2 0x3760a480dd003e 0xb4c1f688a300cd)) (q (w 0x20c1a9813d01ba 0xdb206ec1570742 0x7e00f80dd00a6 0x7c075811d0699) (w 0x3ac4ff40dd8242 0x7e06e8053003e 0x122c1f282cf14b9 0x476034845881bb))))) (q (q (q (q (w 0x20d2090c06912f1 0x1a4092414980d2 0x55e0348a2e824b 0xe3a0b8c06908b5) (w 0x1a454c426b80d2 0xb260348aa8853b 0x1092167c0691529 0x1a40cd42e380d2)) (q (w 0xc36034883a8337 0xd72034c0690abd 0x7c4d443258cd6 0x15e43c1434993de) (w 0x55e0ab8348869b 0xd7615f82c10ced 0x15121b4c5770f05 0xb041f3867f14ae))) (q (q (w 0x14fa1b6c2a9057e 0x1e04125836d0512 0xd343bf81cd0552 0x17321b4c72706d2) (w 0x19241ae436d831a 0x1d6439382a906bb 0xa8c1ae42a986d2 0xa941f5435d8eb2)) (q (w 0xe74062877486d3 0xafc15e8853015a 0x9d445b8124818b 0xe6c0b387830aa2) (w 0xb0415e80c50efa 0xda431f82a50442 0xafc160888b0552 0x1e0a062c35d054a)))) (q (q (q (w 0x1fcc3bb82758af6 0x3143b883690c4e 0xaf415d834d0efe 0x1c9c0e583a6818b) (w 0xddc4db83f714fe 0xdc07580ff0d6a 0xaf415d886301c6 0x2d406287410132)) (q (w 0x1c9c0e581768553 0xaa409e877100ae 0x1ad40758863006e 0x26405a80e301fe) (w 0xc0202bc0c50e82 0xfac36a863507fe 0xd4c57a813d01fa 0x15c3b982bf0576))) (q (q (w 0xafc15d831c82ef 0xc7602b87730553 0x1b54049888b14f5 0xc741fe83ff0f02) (w 0x3143a082bf0582 0x1b5218ec0570ee6 0xa8c3ac83ff0a06 0x3143a082a70e4e)) (q (w 0xda607f809086bb 0xd740c783770d6a 0xa9c3ac8727016e 0x5dc3b8831d0546) (w 0xaf415d80570ee6 0x1df202bc777057e 0x256c0b3818309f6 0x18cc3bf86b50cd2)))))) (q (q (q (q (q (w 0x63c18088df06ee 0x1c9c58e877306ba 0xa8c09e82a70eb2 0xafc16082bd0576) (w 0xaa40bbc0c50e82 0xb04442418381e6 0x29ec0c7c1e5057e 0xffc3c086d50126)) (q (w 0x3cc0bb818307fa 0x63a0c1c0c50e82 0x15c37a80f302ee 0x20ac1f7418f8eee) (w 0xaa616082bb0972 0x1c9c10f834d0efd 0x49c154877b115a 0x63c11e82410486))) (q (q (w 0x5dc0c187730132 0x1d0402b86f501e6 0xd2202bc777018a 0x9d402b40c59092) (w 0x5de0d0876a80af 0x158c2b0854b09b1 0x3fe07f8afa8307 0x191c1818b1f0fd5)) (q (w 0xe142cd418f810a 0x191c0c787151042 0x3ec240418f810a 0x6863f487530d8a) (w 0x112402b82af08f5 0x9d60e981d70526 0x1a02154c0ed0745 0x2142fc82c70ff2)))) (q (q (q (w 0x292410f42bb854e 0xf140c842bd8f26 0x22e43d883750022 0x1e426a8247119e) (w 0x21fc1f7821f040e 0x64615e82bb07d6 0xafe02b803f0b09 0x59c134827f0ed5)) (q (w 0x80c1e482bf0372 0x8a424081e500da 0xbc43f487f9045a 0x6443e7871d0ea6) (w 0x223c1f38597057a 0x64615d828907de 0xa9c1b981c90b25 0x1b9c38e87cf00ae))) (q (q (w 0x4ea13fc7c31592 0x114c24580870b96 0x71c0c6821706e6 0x1e943e782a7022a) (w 0x15c57884af0dce 0x80c105867a810f 0xa9c23b808704fe 0x5dc59940878f4a)) (q (w 0x11ac3b041158546 0x23dc3b380130846 0x1c944878083004e 0x2c04033852d01ce) (w 0xa9439f88d10eda 0x216402882a310b2 0x1aca09dc2590aee 0x207c1e08761020e))))) (q (q (q (q (w 0x1cfc0ee81150996 0xea409d80eb054a 0x4f41d28633121a 0x9620bbc2a30ece) (w 0x5dc3b681dd8aee 0x1bbc45a41778546 0xddc359804b03c2 0x4f431686470606)) (q (w 0x216415182a50e7e 0x2164060862883c3 0x16bc4ee810a8407 0x1407480010172) (w 0x80c3598361006e 0xc041c383ad0106 0x1c44152876103c2 0xa8c3b382db01d6))) (q (q (w 0x1d7c2c08057027a 0x19d41e041e18546 0x1db439284cb0ac6 0x1acc2bf813d0546) (w 0x4543b38107020a 0x1cfc09d817703c2 0x42a101c2a50546 0x1040478059013a)) (q (w 0x3a42d385af0172 0x20c002858b0002 0x179c26883ad006e 0x4541018761103e) (w 0xb6c0bb875f03c2 0xa9439f82a7027a 0x1d9c09d80eb0e22 0x238a000c0570546)))) (q (q (q (w 0xd4c04c80630182 0xa94151873f027a 0x196c592404190b2 0x19c00081dd0546) (w 0x1cfc28b813b0082 0x642c82a50546 0x1cf2020c25f0b61 0x32c02cc11905c6)) (q (w 0x23e28b82a70002 0x26438180590591 0x16600082a7011e 0x107c185805f0629) (w 0x298422a811d0216 0x4640ae80cf019a 0x1140a3842b039e 0x3640ad88630d96))) (q (q (w 0x2c040b28703047e 0x16400083d70132 0x430788da80bf 0x1cdc4a480e8811f) (w 0x23c39683a90cfa 0xa9c39a805f0e56 0x405f8499027a 0x23e02c869103ca)) (q (w 0x188439681890ba9 0x125425c865d0c6a 0x20c11b833f0e6e 0x40a38119011e) (w 0x1cd402f872b05b6 0x49c09e8059054e 0x33e0c38512811f 0xe8429980131155))))))) (q (q (q (q (w 0x125408985450e5a 0x24ac39e80cf0e6e 0x100408a83870c5e 0x2fc0f287fb04da) (w 0x8ec39d80830126 0x12640478235047e 0x17c39582db0002 0x4f402c82a70e6a)) (q (w 0x16600088e50027 0x8dc00982b10001 0xc400080bf00b2 0x2009c0130002) (w 0x15ec3384031817e 0x16600980a102b2 0x17e009815900cd 0x32a047c1810001))) (q (q (w 0x40be801302b2 0x1ff41d840cf854e 0x4f426585630d1a 0x17c20080130486) (w 0x36450c811481b3 0x2843fd80cf0e6a 0x40c387370026 0x492067c08f054e)) (q (w 0x33c39d825f04b6 0x4c00082a702fa 0x1a344a8408f811e 0x23242bc862d022a) (w 0x90c09e83530e7a 0xa9c39a805f0026 0x97c39d840104ce 0x2843fd815904c6)))) (w 0xc448f805f054e 0x50c0130002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1523775),(1,24846642993039092099235815724867576661325478240270),(5,1277980),(8,12987016787981905813536),(9,12349530175),(10,136354878382177),(11,1121499123834839191),(15,14161666199),(23,85772108693537),(24,1269823),(25,436899197003218973),(28,8486511180284925698087),(29,12322888955985366491143),(32,1121498574078992553),(35,8855495597511828373670),(36,1085496716369961130),(42,7140002459412134470337658932871200),(43,67),(44,1139511322716348479),(45,1117024664419754081),(46,13577348635934797389872),(47,12281626687),(49,1035947775492735126),(51,1753174),(52,129207784661199),(56,130872123606985967155937327),(57,11677450286),(59,837755302798901281),(60,1490998),(61,76473560930495114746503321),(64,539804122564168675934457020448),(66,3383358),(67,326709458043291237177571974322561625743392),(71,12282323007),(72,96218006110353),(79,25942769225122153660669548427196984680334556897306),(80,8671005643174776766527),(81,1135026963334258715),(82,55616786528941771532173456),(83,279804675603064522010156875805),(84,126458200187035),(85,1053965467771551777),(88,921139219294265729164983623699),(89,111229809129352856005836879),(93,24830951459),(94,1035947775492735159),(98,1040451375120113814),(100,30789479956497),(101,1040449174217523246),(104,66498742218954119836795020),(105,123155504037921),(107,463901001343385614),(109,123709487841433),(110,569514684466248475120794722346),(111,84672664223889),(119,8855139800492855271457),(120,123155772473377),(123,100615649869910),(127,118209782194321),(132,100615851294873),(136,16175153258),(139,14905419600110310195234),(142,139103053766856),(144,123709622509772),(145,72542411644928236928229408),(146,12081004712),(155,10846928735012546469894),(156,64473683330875471024555292341729280034),(158,639039),(159,127005338443921),(162,13577348635934461648913),(164,9150666051479267770566),(165,981870487184031777),(167,3367551376800435435113348226649338853659590690),(171,1121523315238363340),(172,14429921343),(176,486447590540820522),(177,11806461176817912307744),(184,121510733349021),(185,6368939089060312379136007819632686),(186,1342130966965354539),(189,1058442131310518414),(193,62476170250782487533876831007606669346),(197,118209782366265),(199,41875550200191547137030185640991899680),(200,614090803521155609589799313440),(201,16644972664),(202,1286289),(205,98967926169768),(206,9298001285247925452954),(207,1067464173972308110),(208,74962256072996693952176176),(209,9298240006268235931823),(211,87971266216081),(216,16174759994),(217,4464548958985185861649),(221,10335994001),(222,45338666302701163200045135),(223,6369290704535133238451958136061979),(228,279249018171949081),(231,120409141239991),(237,113813212414094),(239,255041945181199821217583996942),(241,72542412189929220768891024),(243,131957033328807),(247,148380892491308591964679094607644648063010),(248,93694961032858202682998803),(253,15101288593),(256,129361814882669232803545114),(260,123705595445390),(262,126034796609696959604080660),(263,8523229028602338467990),(264,103916131229862),(265,968388282986971311),(266,75264192533156596718952598),(268,100615380738099),(269,1035941725963935904),(270,139102919409821),(271,508940846511808544),(273,503677388429966783051636885695758470578210),(274,13318999609771288756258),(280,1135026963334570077),(282,1121499123901980838),(284,6863017558368784269462),(294,1441184319908610073),(296,269902968788146322503121567778),(306,11806425148020893351983),(309,132505379938511),(312,1414163272303001642),(313,1414163272303001626),(314,153824247165830558964948473404147001335842),(315,1414162721943142426),(316,138554571628591),(317,96723215973969593140379680),(318,1135043460573347929),(328,106394327247843223807918159),(329,247606446115881701997610811420),(330,1058472919918108847),(331,129208053096635),(332,1657386792527863825),(334,842273747646120104),(335,827014676889547573699134742542),(336,11806461176816637050897),(340,1441184320109912089),(345,69823399137573463825432678),(349,9150666024530091565088),(350,614090802635603750486079299616),(353,144296673199045706213600313230392679481376),(354,14794739153262386675778),(355,1441214007192444960),(357,12987052816778924843040),(359,1013431426757615773),(360,138548129701937),(362,3579060206902842753046),(364,56826586155609843855182518111602655238),(367,7017961338679986557122570189225990),(370,846849518089044367295929499720),(371,500915750973232424705161973518060919259202),(372,932353986262253710),(374,32989308600346),(376,8855473083357954695207),(377,12617998496),(378,414381199336128538),(380,1630361895557537869),(385,1585320401054597152),(386,1585320401323098144),(387,8855364976076176875535),(388,118209245290641),(390,116562259992721),(391,8855486620552029077654),(392,94909974701381909530165295),(393,3367551376800435427685103380448792050972033058),(399,12987052816778589241376),(400,14765744330),(401,36574175444400737421295648),(402,55497297290311987246705503494408912910),(403,8855491099951259574315),(404,1558296054712647754),(410,792356584151810166637734625335),(412,3948013103325702045758),(416,1080966175620202557),(417,11142297321521979711530),(418,120410886193306),(419,1080987069696835665),(420,127008090284239),(421,14698537110),(423,1135039063399309484),(428,1504246261309063238),(429,1504246261309063182),(431,1504245711217672206),(433,7140235153751439452691640003190854),(435,936862531476611143),(436,96217804783761),(438,262473513724754998369123106850),(441,8275470735617547397922289581555737),(446,34088618950688),(448,15772287183),(451,1540279456911376406),(452,963884131993116827),(453,1540281106246066246),(457,103372308143979641864503318),(458,123708951314577),(460,1540279456911474710),(461,481939041164967978),(462,1558295504352788506),(465,1441184320109936669),(471,1020099166546597742856253079584),(472,108203325476540737525571663),(479,7600743172038122463310),(490,436899747295903776),(493,12322888959833724805134),(495,12987016787981636993041),(496,279253966913945622),(497,544999332492329016),(498,3539006),(499,3440702),(500,3407934),(501,3506238),(503,3473470),(506,119861197455510),(514,123155503128600),(515,8296332496021207130562548075782162),(519,32439284351002),(520,2434136767347830231678982132613144),(523,1360149213027319846),(524,1504253408134668358),(526,1121516168412782793),(532,1040432681274695833),(535,100953275899619970961244239),(536,103371275130819516299927622),(537,8855274878243026100282),(538,454634856505781752285016908601761049657410),(539,3383355),(540,436897547735777312),(541,481941789675601958),(543,9298068826046585380957),(551,247616118703174372530829410332),(552,63778251751486),(553,53330005327897),(558,32438814507037),(559,436899746759032864),(566,871585959134056316421513338912),(567,12987052816778052313120),(568,6125881982252345275668867631603802),(569,1657386792527921199),(570,1040455771220271273),(575,32989308665882),(576,66524144861216),(577,481918149437308975),(578,34088887386144),(579,481941789944037418),(581,279249568330498086),(582,463901001410535438),(585,240187873709296282649447604250),(587,194620672491619),(588,1884387),(589,1917155),(590,1121523864993980569),(600,1139547055636545569),(602,59485062437019639940397353020015870024),(605,53330273763357),(609,614090802635468652944632037408),(618,544997681010171936),(621,886435798775119776134115835951),(622,13282196226605859799080),(623,9150666051479267893455),(624,1058459724167897239),(625,1121523315976626377),(626,62126433886240),(628,86321998774417),(629,32989308706842),(630,9150666051479267508390),(632,32947139713123221101887532),(634,1945599024791339022),(636,8523413693231168676015),(638,6490985159134728991235024645242912),(639,4464621029226359275576),(647,10884029392041627942946),(648,18740527131519724716040218),(650,127008761258150),(652,103371644061157803948630038),(653,1135039063399170220),(654,123706803437713),(655,1414163272303042586),(656,117269494288334069109948482),(657,72543814313632103021019278),(662,100616052613262),(663,63777177845810),(664,827020117203354897943815651342),(667,132505044115611),(668,871585959134056320822714048544),(669,544992735422562360),(671,34088887451696),(673,11745337497),(676,61479228956678916948735770943967002658),(679,52895743762712576087302170),(685,123155772538913),(686,206716307021912),(690,3947972561032108744751),(693,1080947483117223969),(694,4169401058206027333664),(695,4464621029225822404656),(697,4464503917491354017814),(698,123707340308633),(705,13429720619805338624043),(706,1751936541212688390),(707,1035945575932575886),(708,1769950939722170374),(710,14315123789751604543522),(711,1823994135250616326),(712,15089945614031377539106),(713,15089887040847405711394),(714,15200626076826045120544),(715,3449143),(718,3547451),(719,69953057429807755638497540953254199330),(720,297137347494716231541116469282),(721,3186959),(724,3514641),(725,130872972157180921396854798),(726,71946493676244855658828510660783128590),(728,837770698043023529),(730,3514653),(732,14499591230488700059682),(733,15772385499),(734,14794739135668052885538),(735,14499591248083033849922),(736,1540340479873966102),(737,9150566928848098377817),(738,1053968769124950074),(744,1540281106246066198),(746,120409074057386),(747,11812593819),(748,481917599077490714),(749,15772123323),(750,3547439),(751,3187043),(752,136349642858551),(753,123707340300430),(754,32438814482449),(756,3547447),(757,3350841),(758,11807051246225364213792),(759,1040455773099507878),(760,8670793969593975267470),(761,13208332681418425950255),(762,1053968768856514614),(763,32342566113845914806902846),(766,1558295504688332826),(767,91280319496422626523660302),(769,3547457),(770,3187015),(771,2028456387322359838346025126608914),(772,14698274976),(773,1116992773615460380),(774,14942313105852063088706),(775,120410886070415),(776,66524480462880),(777,1139513521673158810),(778,247614002861602096447494873094),(779,1080966172666945587),(781,113810192122001),(782,1116994974383554617),(783,96217536315537),(784,12618036867212570648598),(786,3481935),(787,3514703),(789,3579078226248215167005),(792,4464548962835691454496),(794,3514711),(796,120407060586646),(797,12550848687),(798,6288274916705013683695291581448232),(799,3514715),(800,1630361895557636173),(801,129205167112346),(802,10335035415),(805,11806461172968749006865),(806,508963937866727472),(810,8523413693780991590574),(812,3449191),(815,120960977207450),(816,911198830801367131686362013713),(817,36574175471427284665614392),(819,3416427),(820,3481963),(822,9150593986731289845789),(828,16711630906),(829,522467590393020466),(831,3449203),(832,34088887451680),(833,827014676889565655717609332750),(835,39881302521181481559271841915175305356),(836,1396148323836420118),(837,129207784562863),(839,139103254282336),(840,1035928531555958934),(841,102814606041230),(842,12987016787981905428497),(843,12987016787981637378080),(844,1008908581581832225),(845,120410952933529),(846,123709488251033),(847,1585381974309830688),(848,123314123386405015691821122),(849,34155954825249060804501518),(850,871584749912597875665628561425),(851,1008885487811043375),(852,14905419600110645796898),(855,3800425643785434152982),(863,138550948626493),(871,76169927342851684903141408),(872,136351656902713),(877,279256165937053721),(887,824254950284402785),(889,5030592244737567328718207595266080),(892,8670902070828774801575),(893,91282754466637057448337422),(902,1441214006924009504),(906,106394769969700992501547040),(913,1008908581313396769),(914,1116994972370288697),(916,1135035763588194379),(919,36574175408367542355623953),(920,2028466291749516073564784185065478),(930,76170591763467142023053466),(942,36574175444400187665473568),(972,7261716727097430492021553135042639),(974,203424282624101),(976,916146359718113035518801985586),(977,1053968771675086944),(982,916146359717779701518425276432),(984,614090803299794646622169186336),(985,129208052793519),(1015,544961395582771217),(1016,11745337494),(1018,196819561537571),(1019,542264284430116438528821035030),(1020,1117024661197946937),(1023,9150621011627119288416),(1024,9150621011629736509529),(1025,846827157241580099696023232534),(1026,9150666047626010296409),(1028,3449209),(1029,503637843613113687644375517503099821686818),(1030,12618036865563303231567),(1031,1441184319573041169),(1032,15101018170),(1033,644071375254183978),(1034,13577312604388730871887),(1035,8855473096552094556231),(1036,3506223),(1037,123705327009934),(1040,8855446079355061403737),(1041,8855220860884745682976),(1042,70730646787437730873163814),(1043,792356587177355422850800287776),(1044,927827290380279867),(1045,3481959),(1046,32438747373585),(1047,481918149437284378),(1048,1058466873409683663),(1049,1657386792527716369),(1051,96218408771726),(1052,1116992772810154000),(1055,9150404799259163885600),(1056,916148173254470455447329308722),(1057,1657386792527724591),(1058,8855419025868775497821),(1059,1117015862554853409),(1061,1080949679992578107),(1062,279255616248537110),(1063,702645112874147868),(1064,9150404798711757217846),(1066,11142315338119512449038),(1067,1035941725963935914),(1069,91277847448039477437923375),(1070,13960339606),(1071,255045873673483133110347685906),(1072,123705125642382),(1073,118209782169742),(1074,1396182408629731366),(1075,554663030919910765789324984352),(1076,1044962122311065775),(1077,16175071328),(1078,15100739608),(1079,118208238665881),(1080,118208238657681),(1081,102816552403098),(1082,132502896509073),(1083,129206509420719),(1085,16912605230),(1086,1441184870067208224),(1087,3514721),(1088,806229552631603247),(1091,1040449725382910154),(1094,8265118744350733107257),(1095,3481903),(1097,13577312604388260962351),(1100,8855220860884745650208),(1102,129206173646957),(1103,62126366629905),(1105,391858252256100374),(1106,3449175),(1107,10335993889),(1108,129758144454826),(1111,139100435972153),(1112,9150593984536427307062),(1116,1117015865104793657),(1117,13892845722),(1118,13893066912),(1119,15100985398),(1120,113811266068650),(1122,13208413754460539248678),(1125,131953543487632),(1126,123155503652897),(1127,16644841592),(1128,11745362074),(1130,12617998514),(1132,4464621025927287398432),(1133,120409073827982),(1134,14759061656807043137586),(1136,594278926303777227467062198304),(1137,11745312918),(1138,12550791318),(1139,1058470170803527855),(1140,481917599413035034),(1141,123314123386407213708361757),(1142,2213825487468333629454),(1143,12618009845614806229017),(1145,1121523313157791913),(1147,1040432130981970062),(1148,7896143326083057901743),(1151,1035930179346415677),(1153,13208413754460270542886),(1158,3481969),(1160,129206173802669),(1161,1080987070167130256),(1163,118208037339289),(1164,9298154412583192723617),(1167,102816753819802),(1169,247607957310063223078939590662),(1170,1135030266030686301),(1171,2170465435547780508135207559380998),(1173,3416435),(1174,91277847263391892178780174),(1178,911198831170329092483483123760),(1181,1040433780853498025),(1182,1117015863091470423),(1183,1117015867252736089),(1184,1040455772025569454),(1185,255044967790932804960025493521),(1186,1040455773166624934),(1188,15772434575),(1195,11812593830),(1201,3800439155134609088574),(1203,131951059410991),(1206,1040449725315760270),(1218,11806425144171730042905),(1220,15772016806),(1222,10738679953),(1226,15100756113),(1235,16617195862012337906097615151594356742),(1237,916185040805901156987932467227),(1241,100949106403997718168330257),(1242,113809722359953),(1248,120410617364573),(1252,120960977551547),(1254,123705595478158),(1256,13208413754460270772294),(1260,114363102445743),(1264,120410617757883),(1265,13208413748962376736809),(1269,100949475365906288218857546),(1273,1135020365459497041),(1274,109962371203209),(1276,837770698043064486),(1281,1135033563759697991),(1283,203424885522482),(1291,13872496536165609562167),(1293,102266863665302),(1294,13892796566),(1296,1035945575932321934),(1298,972895730301067417),(1301,1121523315238314134),(1302,120960977158287),(1306,1396148323836420134),(1307,113809990828177),(1310,113810192154769),(1311,11745362077),(1313,10738704526),(1315,100616052621465),(1318,13624410257),(1319,1630427866859126826),(1320,123616354661145993307029538),(1322,1121523865061097589),(1325,14462490573459618586630),(1327,8043483056850581823504),(1329,594245071879327059109264850984),(1331,27586958531725566733702461551460960173513735553030),(1334,123706803404945),(1337,1035930181158944918),(1339,14698070158),(1344,1040432681274695830),(1348,122407096840672632358789126),(1349,1058472370632253582),(1351,103371422700298189270614038),(1360,12618117932005862875158),(1363,13960339627),(1366,13208350699117684908079),(1369,8265123242997524987979),(1370,8633913996085943459883),(1373,931005871798895159290219675704),(1376,9150639005135377129515),(1379,8855491099955487432747),(1381,11806461196059500052505),(1384,9150512885652569923662),(1386,127005875372207),(1388,9150422813660022513722),(1389,5608458783281008812048),(1392,1135043455740551257),(1394,1135024764042879065),(1398,1135035752917622827),(1402,13892845725),(1404,14698152081),(1405,118209782218897),(1406,10738704534),(1407,6774938895399978805198602399047727),(1408,14429905056),(1414,8634040080387332194393),(1415,74962256293718160435437736),(1416,8855121769051915493463),(1417,8486466127797655748697),(1424,9150593952648576835612),(1425,9150666047630171045977),(1426,9150593984536695742522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518804 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c050829b0e79 0xa9c0188001011e 0x1cb402c81bc8143 0x409e860f0e7a) (w 0x1cdc02f801302b2 0x1cd401880e9054e 0x202cc2a70142 0x184c39e405f850e)) (q (w 0x17c11980590196 0xc40478159054e 0x239202cc0010026 0x23c00982870466) (w 0x1e402c80310002 0x18c43ca4001854a 0x41f540138002 0x16600083e48063))) (q (q (w 0x10e202fc3ff0605 0x15c303408f8002 0xd2421084de8143 0x41a086808197) (w 0x1f0c4108290819f 0x44e00083e881b3 0x1faa08ac0010db5 0x404241198af6)) (q (w 0x4ee00083d4810b 0xc1209ec00105e9 0x281a077c84501de 0x86423f41598742) (w 0x1f0c41080ee82b7 0x57600081b681df 0x6e20b2c0010369 0x415c41778002)))) (q (q (q (w 0x6d600082b68313 0x8b20dbc0010455 0x415a41b98002 0x77600083ae837b) (w 0x8ba0f0c0010451 0x15c49342038002 0x86600083e0842f 0xf9a114c00107c5)) (q (w 0x41f7422b8002 0x8be02b858e845b 0x113a119c05705cd 0x15c162423b80ae) (w 0x96e02b860c84b3 0x1612131c0570b7d 0x15c2c4426780ae 0x9fe02b840684db))) (q (q (w 0x258a148c0570869 0x4039429b8002 0xa8e02b82c280e7 0x10ea152c05710bd) (w 0x422842a78002 0xad6000845e8563 0xade000805714cd 0x121215cc0011595)) (q (w 0x15c49142bf8002 0xb0e00084868583 0x122a162c05709e1 0x15c47542c98002) (w 0xb9e02b8a8885c7 0xc4a17ac00109fd 0x429d43018002 0xc2e000856c8607))))) (q (q (q (q (w 0x15ba189c0010645 0x15c05343158002 0x9ee000827a814f 0xdf20a7c001029d) (w 0x15c2d6431d8002 0xa8600082a08647 0x104219fc0010d5d 0x15c350434d80ae)) (q (w 0xd86000839a86bb 0x1fda1bec0010bed 0x4367438f8002 0xe7e000852e8737) (w 0x2021d2c0010d45 0x43d840818002 0xeae00084c2874f 0x1a021d7c0011045))) (q (q (w 0x439743b58002 0x27e02b809e876f 0x209a0f8c00103e1 0x409c43bb8002) (w 0x72600081c88273 0x226210fc001043d 0x41b943c18002 0x419a437380ae)) (q (w 0xf26000864c866b 0x1442019c0010065 0x40f743cb8002 0x15c29041ef80ae) (w 0xce6000833880af 0x18c21e6c0010bfd 0x413243d18002 0xf4e000883e84cb)))) (q (q (q (w 0x1d7206ec00101b9 0x40b143d58002 0xf86000866282c7 0x21321f1c0011145) (w 0x42a743e58002 0xfa6000886687cf 0x5821f5c00111c1 0x449641618002)) (q (w 0xffe000882487df 0x14fa203c0010ac9 0x431e44118002 0x108e00086f2883f) (w 0x13f2091c0010245 0x40c744258002 0x9d60008274831f 0x64215ec0010579))) (q (q (w 0x433d41918002 0x1642f481b88003 0xbc63a9807305e2 0x1762215c4771199) (w 0x7c22041f783ee 0x7e19680c10696 0x1d4c3a486950d61 0xd2e3138030865b)) (q (w 0x10d60e5803d02c9 0x10e63d48ae51285 0x10ee3d486eb0112 0x1ca20efc03d03bd) (w 0x1cc07287b30182 0xf6c1ac80371366 0xb6c25783770696 0x1ee2227c2210f52)))))) (q (q (q (q (q (w 0xddc07e870b0066 0xd440c0802c88a3 0xb606189c90e8a 0x7440ea8a5106b9) (w 0x117418d83b5011e 0xddc39087d70fce 0xb435f87b30ede 0x11dc1ac831708a2)) (q (w 0x1c2c16d8221095e 0x113c0ef807301fa 0xd2c3d483770876 0xdc1a583da805b) (w 0xb63d48377005a 0xc5c46d88e70e51 0xf6c1ac8073006e 0xddc24c834b1366))) (q (q (w 0x7463d482db095e 0x2c20eaca770e51 0xf6413f82590d0a 0xd7433f83fb07f2) (w 0xc6411583d1011e 0xd6401b8a770f72 0x7443b7834b07b6 0xddc39087d70106)) (q (w 0x752058c7a905b6 0x1cc401b829109de 0xf6c01d83590832 0xfe41a582b507c6) (w 0x10e416a89430126 0xb6c01687570162 0xddc3d487210fae 0x158429e81b6805b)))) (q (q (q (w 0x2d435f403b8496 0x49c15340b1817e 0x2643d483891406 0x23dc3f387e101ce) (w 0xafa0e8c02700a2 0x2c40e181d101d6 0x175c0e2802700a2 0x9c02885f083a3)) (q (w 0x2c4275402783a2 0x1d5c05f876f015a 0x7ac1064027804e 0xa2c127854d00ea) (w 0x171c13682630b72 0x19fc1114075826e 0xc7424a828d1056 0x120415f822d0456))) (q (q (w 0x4de38e87cf0fc6 0x9c20e8c2670b19 0x165c2ce8689055a 0x7560f9822b00b2) (w 0x18820efc1ef02c1 0x61445441eb8106 0x8362f4805883df 0x1440cf8569069d)) (q (w 0x16ec0f783310182 0x7be30b8752833f 0x1a5c10382ff0b41 0x17e432381b50312) (w 0x96617e834c8447 0xad2107c20f1501 0x189c1b8835b066e 0x66411142638062))))) (q (q (q (q (w 0x1ca148c52b0a52 0xbf60e286a915aa 0x6e20bdc17b00e5 0x83451a42ff8262) (w 0x104c16780d0841b 0xbb40b482c0859f 0x9ce02c859d04e6 0x6e201cc0390371)) (q (w 0x3ec3e342c18106 0x57c0cd431b8d92 0x2a0afc1c10386 0x2be4017419b81da) (w 0x197a19bc0eb10de 0x3ac060833708ae 0x3ac57c80d2866f 0x69a1a5c3370d36))) (q (q (w 0xd2c2ad80f1012a 0x69e060833701d6 0x3c219bc6bf09d5 0xd2e075855b10e2) (w 0x3ac57e4351832a 0xd2c1a880d3012a 0xf3c34e802e8697 0x3d4364435188ce)) (q (w 0x21b41dc869c86b3 0x12441a8846306b2 0x486075857b0242 0x106c05a8035059d) (w 0xd607584650922 0x3ac06dc0db005d 0xb3c01a8120859f 0x245c2c08686806b)))) (q (q (q (w 0x2bd452180190912 0x36c01a80eb016a 0xd61a581a701d6 0xd40ca819b10d9) (w 0x25443040db8696 0xd4022834b01b6 0x13ac15683e4806b 0x13c03940db8106)) (q (w 0x4861098072809f 0x1c120cdc19501a5 0x11dc05580f3032a 0x69e2f481b68157) (w 0x1e0038009054d 0x53a004c25b05f9 0xa3443e414f851a 0x229401d8398836f))) (q (q (w 0x6e201dc8090b2e 0x181402b4213824e 0x18d41c582f705ca 0x15e018813b011e) (w 0x2c3a0b9c2ab02e5 0xf543da425b88ea 0xb9640581b4859f 0x44c49581ef1081)) (q (w 0xbde1bf808e83df 0x2a0217ecb2507d5 0xdd41be415f82be 0x1edc3f487df0fca) (w 0xb6c1b1434b8f2a 0x1fa43ef8375101a 0x10a21a8c7950f6e 0xb2c3ca426184c2))))))) (q (q (q (q (q (q (w 0x143c20f43598022 0x5dc193815c86c7 0xc9e2ae87d282ef 0x57e0a1820f02bd) (w 0x286a107c2550551 0x1af2154cad1012e 0xdc1f7437d94be 0xdfe263836b024e)) (q (w 0x25c1c4c1431435 0xf442e1807300ce 0x1eac1ba830b11b2 0x25e3c387b70f6a) (w 0x7721ccc57b0f2d 0x2c920eec1d9070a 0x19a1dcc3f70692 0xf3e1fb83fd0692))) (q (q (w 0x1db430e83130ec1 0x14aa1edc3b907b3 0x149a111c3750446 0x174a1f2c4a10946) (w 0x19cc11143ef845e 0xff415480668827 0x47c02342a98f2a 0xc4c12189f90b62)) (q (w 0x1e543c981430552 0x47e1ba88d8808f 0xd8a12dc25b00e5 0xaa6146828b03ae) (w 0x6de2fc81b70825 0xbae175839106c9 0xb2e16583590fd1 0x1e5c3f580110f8d)))) (q (q (q (w 0x1daa189c0850c8e 0x47e3ad8761023e 0xd9625084a31029 0x1daa154c2a902c5) (w 0x105c38e439187b6 0x92c3f643db821a 0x100c2a582748833 0xf6424081631576)) (q (w 0x8ca13ac73f0c3a 0x106e33984030812 0x4423784030465 0x8ce1b283750616) (w 0x1db43b582750ebd 0x1a342fc87630e22 0xba40394275810a 0x92c26a82a885d3))) (q (q (w 0x1c6c3a781f30902 0x2142fc87dd0f92 0x1852154c22b0b2e 0xad41de84090c82) (w 0xdbc186808f07a2 0xb4364430d86a6 0x5b40cb84f686cb 0x14ac0cc825082db)) (q (w 0x93c12982ab00ba 0x1bb437f81978996 0x3c52d42518682 0x5b40e685b913a2) (w 0x1b343718495118a 0xef637286e70dbe 0xbe617c850b0a49 0x214185841b0569))))) (q (q (q (q (w 0x1f7c31087b68807 0x75e0eb81888837 0x1d6a20fc3750f2d 0x91c0eb44298866) (w 0x10ce2bb879683af 0x1f0a21cc5770f8d 0xcc41a2443b90d6 0x114600887ea889f)) (q (w 0x2143398291057d 0xd2420a82b28523 0xefc3ca42b3895e 0x2ae05587c0877f) (w 0x85a17bc40905ed 0x7d40f481df05c2 0x136c10183ff099e 0x1d9c38887630262))) (q (q (w 0x19642cb87690e7e 0x9b42d243ff8456 0x1ac136c0050086 0xe3e1c780668813) (w 0x7b4203842d04ed 0x7da13bc0590b3a 0x9dc08b82a505ce 0x17d40b084fb0a1a)) (q (w 0x44c333870f0e96 0x4ae3a781330256 0xeac15a8309068d 0x7de56c83ea82c3) (w 0x12d213bc0c1089d 0x132c223844505ee 0x1e1c3c98795092a 0x8ac32c878f0f16)))) (q (q (q (w 0x21fc1188450854b 0x2b641f442e78062 0xfdc1a4880085ef 0xfa620e82b28757) (w 0x1ee21f5c4970a89 0xe6a203c6eb11de 0xeac49f441595c2 0x1ee41bc83388757)) (q (w 0x1fac36487971406 0x6160c28072883b 0x1ca0e0c1c100e5 0x60403941c38386) (w 0x50e0a180728303 0x1ca028c05100e5 0x5e4039404b8096 0x10b647c807282f3))) (q (q (w 0x29ca223c98900e5 0x6a4348444f8352 0x11660d4894088ab 0x1ca22dc1a90ca9) (w 0x14dc039445f92ae 0x11964ec807288c7 0x1ca233c8f700e5 0x21a4039446b94da)) (q (w 0x68e0d1807288ef 0x1ca23dc8d100e5 0x244039448591ca 0x51e0d481468123) (w 0x1ca243c8c100e5 0xc2403944898d16 0x122e30f80728613 0x1ca247c4e100e5)))))) (q (q (q (q (q (w 0x6a41d74295852a 0xf060d483c0875f 0x1ca248c85700e5 0x21d403944a789f2) (w 0x12ae51f80728953 0x1ca256c51d00e5 0x6a41e644b58df2 0x12e63778072879b)) (q (w 0x1ca25fc54300e5 0xf9c03944c191c6 0x4fe09f807287cf 0x1ca261c87700e5) (w 0x18ec03944c78f66 0x13663f8807289a3 0x1ca270c83700e5 0x78c039436986d2))) (q (q (w 0x9e013807283c7 0x1ca0d4c1a905e1 0x67c039426184c2 0x5860b08072833f) (w 0x1ca178c38900e5 0x57c03940418082 0x86e10d807282bf 0x1ca023c04700e5)) (q (w 0xd403340738c12 0x139e0298a8a8713 0x1a603481591061 0x1a419582eb02e1) (w 0xf841c4840280d3 0x5c613a876082b3 0x49c09880530381 0xaa42f481c510ca)))) (q (q (q (w 0x7cc11080590902 0x1daa0b8c22102e2 0x9d63b0876707c2 0x142418b85fd1269) (w 0x59c15785010a0e 0x229c056840f0a3e 0x19cc31f859d0106 0x10dc01880590432)) (q (w 0x7cc1c4824b0932 0x5c41c4827505d7 0x7020b8c01f0496 0x28d418e8127038a) (w 0x2bd2195c0590bd2 0xcac2f083e181fa 0x142414c440380a6 0x59c2d185010086))) (q (q (w 0xd0c1018139000a 0x7343868131091a 0x17e40f983530806 0x17a42ee84370ce6) (w 0xf84215404380b2 0x1f7c05387090086 0x1c7c3e987b70fd2 0x7c0b8876d0f8a)) (q (w 0x5643ad40438932 0x1d843b3876b0852 0x131a053c24b0ec6 0x9da09cc2210322) (w 0x4e20acc139006a 0x13bc053815905d6 0x12c36340a78086 0x4e618e832b03b2))))) (q (q (q (q (w 0x14a414684cd0589 0x5660b982bf0792 0xe9c15a83c50272 0x1f4c27782210322) (w 0x1f143ca83750fbe 0x167421b86730fd2 0x22c13f417180b2 0xd4420d831906ba)) (q (w 0xb6c18b821d0f6e 0x5c41c484b113d6 0xc432386270c6a 0x1fa43ef843706ea) (w 0x1f1438f87d30f2a 0x15e402180a70eda 0x29e18486b28087 0x19c0ee8ad909aa))) (q (q (w 0x9d404282f50712 0x1db43b587670ec2 0x2a0b8c2210c3a 0x6641624275851e) (w 0x59c0e2848684ff 0xbae11084c6858b 0x1dbc3f081310419 0x654359420d8496)) (q (w 0x92c43d832a85eb 0xd46021876f0633 0x10ae35f81950d91 0x10c1a880c9076a) (w 0x204c07043518496 0x9ca137c0ad04de 0x23413783cb04d2 0x134c43281b90106)))) (q (q (q (w 0x4c402c83030bd2 0x3ac3b787d70fc2 0xff4021824b0712 0x8841a884c70712) (w 0x10c3f680430f8e 0x3ac03940438af6 0x10c10682ea80e7 0x83402187ec841b)) (q (w 0x1b4a106c5770087 0x6e404180890916 0x7640e086b3024e 0x1642f4831d038a) (w 0x9ce0b981b684df 0x7c4087808d056d 0xd4609883430406 0x1c443b3836d0685))) (q (q (w 0xd4438d854886db 0x81c1b681f3051a 0x73427281d7043e 0x17a42ee80850bf2) (w 0xd46115867f00b2 0xf2e252849f0a81 0x6340ba806d07dd 0x7840dc8005021e)) (q (w 0x4c42468343146a 0xa2c094854880db 0x1c6c0f9828d146a 0x734132806d0ece) (w 0x734036826482eb 0x76402586b280db 0xdb2137c31d04de 0x73427281d7048a)))))))) (q (q (q (q (q (q (q (w 0x17e43b1876b0246 0xd0e02c85dd010a 0x7c4101800504cd 0x15242c68131091a) (w 0x914138810f02d2 0x7340ba82ad048e 0x160f983cb0712 0x12dc1cf84c914a9)) (q (w 0xfcc1f882d30742 0x1642f482030106 0x1dba0f8c22b0cb2 0xf8435f436d841a) (w 0x5cc12486eb057e 0x83427780530656 0x19fc1e580590b3a 0xfbe1b681f30456))) (q (q (w 0xcac0ec804b0d91 0x441e28159063a 0x1fac3cb83750616 0xf2c1f787c70fc2) (w 0x191c339859d0cfe 0x13bc04280590456 0x5661b681f3041a 0x7c6033842103e1)) (q (w 0x1f841a886eb0262 0x154c10f89850486 0x19fc1e580850bf2 0xd0c3f581f30456) (w 0x83402184ef02b2 0x1acc05a836882b3 0xd0e3b0869901f6 0x1faa1f3c0ad07cd)))) (q (q (q (w 0x177404285f9000a 0x19fc02c859d0bd2 0xeb41f543ef8456 0x164c2c682670ca6) (w 0xbac1f7836c84cf 0x10c2a984ef02b2 0x566021857f041a 0x18dc1248089034d)) (q (w 0x124a044c4070dd6 0xf8435f870b0146 0x1f1c3dc83a90112 0x10a044c76f03e6) (w 0x12a2021c1590afa 0x4b42c941598206 0x4541268a35051a 0x2142fc83730492))) (q (q (w 0x19fc1e580590bd2 0x1baa08ac1f30456 0xbbc261412d88a6 0x8361fe8056834f) (w 0x10940b984bb0c15 0x19fc3ce84030656 0x16411585f90b3a 0x14c11084ef010a)) (q (w 0x1eac16787b6849b 0xe4400f824c859f 0x10c0d382210086 0xbf41db80a6834f) (w 0x1dac3b683d903ee 0x2b6a053c7610852 0xf4c402813903b2 0x88404784bf0da2))))) (q (q (q (q (w 0x76418e41f7832a 0x22e43e186bd049b 0x6541a381f705d7 0x227c00541f78442) (w 0xd1c15a884506fa 0xc24368832a85fb 0x7dc21282fd0096 0x29c0cf84370bf2)) (q (w 0x4e20cfc1a70442 0xf4438f87e904e6 0x10dc25784ef0026 0x19fc1e580590b3a) (w 0x69c05381f30456 0xbac009c0430442 0x4e60d383470442 0xe9a0fbc0b906d2))) (q (q (w 0xcac00984790496 0x191c02584250596 0x29c21b81390bf2 0x7dc009c1a70442) (w 0x1ec3f641f780ce 0x90c2f0824b03fe 0x151c0bd832b024a 0x4e4000813f0096)) (q (w 0x19c0fb82cf03e6 0x88402181a7014e 0x60cf80670026 0xed2009c1010955) (w 0x15ec00986bf0832 0x4341b140018002 0x28d4146828b029a 0x1642f483b5063a)))) (q (q (q (w 0x7cc115867f0796 0x5cc38f82e480f7 0x1ec1258247048a 0x17e42ce867f0796) (w 0x7cc21b80590456 0x4fe09384468273 0x7cc02c85e910ca 0x12c1f38090829b)) (q (w 0x536075814d108e 0xa40c284b5088d 0x40a6834282f7 0x3ac255414d9022) (w 0x2b413a847e830b 0x7cc12582190c8a 0x67c25887ec833f 0x60a68001030a))) (q (q (w 0x21fc29c414d8362 0x4e40a6419f8c02 0x4e602184af09de 0x61407881590ab5) (w 0x209cc0010272 0x1daa000c1390b02 0x4e6000876d09aa 0x5363e189670341)) (q (w 0x8840a68195019d 0x53600084d50496 0x91c122828d0b3d 0x1fa410f84e50456) (w 0x5340c2c71f0fa6 0x402184af09de 0x4620a6c13903e6 0x6140a6800109aa)))))) (q (q (q (q (q (w 0x12bc277813903e6 0x1d7a09cc0010086 0x11f42048069027a 0x224c42181650eb6) (w 0xadc0cc818d044e 0x135c046808b0526 0x177433f803b0416 0x1acc11483030ce6)) (q (w 0x21402c822b0822 0x1a640e680fb01e6 0x1d8c3b58b250ec2 0xd400080430e22) (w 0x1a612581390712 0x103c15781af0645 0x43445380ad08fe 0x20c0458a350796))) (q (q (w 0x8ac10c85e90cfe 0x5360f9838900b2 0x92c09c800100d2 0x4125814d1022) (w 0xeb42a240698272 0x177c0978497045e 0x191408b858d0406 0x11fc13880ad02d2)) (q (w 0x9142f4859d0cfe 0x16411582ad048e 0x1c7c3e981f3029a 0x4e41c480690eda) (w 0x402184af09de 0x58c325842a80d3 0x10dc2fc80010af2 0x45e03481930362)))) (q (q (q (w 0x80a09cc57900d1 0x532097c08d025e 0x5a413341858496 0x4e40c287ec82d3) (w 0x45c03480010362 0x1a6081809a8003 0x20c1c382d308b1 0x4e62bb8000822f)) (q (w 0x10a40c2c1cd0521 0x64e388876b0eb6 0x1c843e381b70fd5 0x167433f83cb02e6) (w 0x164115879700f6 0x2420b9c1f3010a 0x246075831b004e 0x5a20d0c36f0701))) (q (q (w 0x9141238271021e 0x4bc1e5814d055a 0x8ac2f4859d0cfe 0x1dbc0f9838900b2) (w 0x10c02983e882d3 0x19a0d3c01f0002 0x4e400f81a70112 0xdd40c28172834f)) (q (w 0x13bc39087eb0f2e 0x69c25785530ede 0x1f1c02180010272 0x5ce000857d0272) (w 0x5a40b981390121 0x4e402184af09de 0x6000857f02e6 0x10e3b7857702e1))))) (q (q (q (q (w 0x2b405c827509d5 0x288404a88ae8123 0x2b450e80830d12 0x14c2488167081e) (w 0x4e602c85e90442 0x1f943c882330fb5 0x19cc32387c10fc6 0x24421e4169810a)) (q (w 0x58416580668123 0x15141d0809082c3 0x2460f9822b0cfe 0x10920b8c2a90fbd) (w 0x244221846102c2 0x8840b48171092a 0x4e404286470bf2 0x2462bb80010086))) (q (q (w 0x1bc0e9828b03a1 0xc741da810d026a 0x1642f48a350d12 0x8ac33f81f30796) (w 0x1be04285f903ae 0x1edc1a682d70671 0xdd403785590492 0x21432382a50d2e)) (q (w 0x15042a283c30796 0x19040f9822b0cfe 0x5c424a81130cce 0xf541a5410d8442) (w 0x5b4531410d821a 0x1e4c4f1854b08de 0x190408687e9026e 0x1964042864702c2)))) (q (q (q (w 0x15141e181130cce 0x8840b884950a82 0x4360f9822b0cfe 0x43445c806f0f85) (w 0x5a40b884950a8a 0x7cc115867f0442 0x409c80910aee 0x2e419b40918086)) (q (w 0x2704008410d815a 0x15141d080850c8e 0x7cc115867f092a 0x1fac3f387e10f2e) (w 0x4048810d003e 0x4d604887c70086 0x148c06a88cb00fd 0xac00e81c11226))) (q (q (w 0x80c51081270242 0x28741f083690106 0x9c405682890d7e 0x14c2488167081e) (w 0x1642ce85e90442 0x76048804303e6 0xb9c08a84bf0dd5 0x1c843f087970f72)) (q (w 0x10c0488135003a 0x36a00ec0910f8e 0x3ac07380e5015a 0x12c1a386828087) (w 0x189c3d08043006e 0xd4115867f0062 0xd0c10d807303e6 0x4110801d01d6))))))) (q (q (q (q (q (q (w 0x1dbc039c57b003b 0x151420c806e80ff 0x7cc115867f092a 0x58c0df84ea80df) (w 0x1642ce80850bf2 0x5c2048c1f30002 0x742bf822100de 0x1fc00080730fce)) (q (w 0x1eb2037c0730fd6 0xdc025829f06f2 0xc431387990086 0x19fc01a83890cb2) (w 0x12e0f980010456 0x35607582210435 0x1064344810d0c89 0x1cc03f80590bd2))) (q (q (w 0x1ce00e857f00de 0x7cc3d0857f0095 0x8ac33f801d01aa 0xd411081ef00fe) (w 0x76000806f00e6 0x85c2de81f511b9 0x105c0c680070097 0x133c163824502ee)) (q (w 0x1dac09181310996 0x1d9c2e284db0ed2 0x17e411087110ec6 0x196402c85dd010a) (w 0x74000822b0cfe 0x4c412181f080df 0x1f6c0ba86e506a2 0x17a404285f90fc6)))) (q (q (q (w 0x1bc33f81f30796 0x1642ee822b003a 0x26143f285530002 0x2142fc87e309aa) (w 0x28d2039c001003a 0x120c098885b0556 0x15dc0b8407f83e6 0x884037807300fe)) (q (w 0x7402c85e90bba 0x151410282b080df 0x22c20b83dd042e 0x4c42f984cf011a) (w 0x136c3b4876b07fe 0x8843b187670b8a 0x19fc32c80590bba 0x1ce00e80010456))) (q (q (w 0x1f6c002824b00d9 0x177404285f90fc6 0x19fc02c859d0bd2 0x1cc00e80010456) (w 0x1912002c06f0712 0x1b647481d5015a 0x1cc00280d582de 0x1600e806f0712)) (q (w 0x1fc3f0406f8ede 0x74002806f0fce 0x402c85dd0bd2 0x137c2bd80a6800b) (w 0x88430e826f00ce 0x1dac00280010936 0x12fc384401d8aee 0x92c04885e1051e))))) (q (q (q (q (w 0x1aaa037c4af00f6 0x2234373804f07be 0xd2406582b307ee 0x15dc037404f89c6) (w 0xd0a00ec005003a 0x14402140738af6 0x7600e80730087 0xc2416840738ede)) (q (w 0x1f1c3cb86eb036e 0x92412580850e42 0x88402787eb00f6 0x1ec12480850c8e) (w 0x222027c49b095e 0xb8c385407f803e 0x6dc25f83fb0b22 0x1e5c37586970022))) (q (q (w 0x1c8403f86470f8e 0x19fc0f983cb010a 0x924122824b0456 0x13c03387eb00f6) (w 0x7400284af00de 0x1ba008c0730002 0x1403980110afe 0xf6a008c0730086)) (q (w 0x15dc30e401d821e 0x2142fc876b0e1a 0x10e00882210ede 0x13e3f181cd0775) (w 0x392037c35d022d 0x9ec305803701fa 0x17e40e6870d10aa 0xa3c02c85dd010a)))) (q (q (q (w 0x259a039c2210576 0x1c1c3f48481032a 0x13c47480ad00e6 0x17e411082bb051e) (w 0x442bb804f810a 0x19a039c0430002 0x3f406580e100de 0x88c2ca812d0f2e)) (q (w 0x8843e3804f0aa6 0x19cc00284af0936 0x167418880310c6a 0x75c2c988e9015a) (w 0xf2c04285f90fd6 0xa34145822b0cfe 0x215401b801d0906 0x1cc3f381f304f2))) (q (q (w 0x402c85dd0086 0x15fc20c40058022 0x1cc3f5870d000a 0x1600880850bf2) (w 0x14340b2889304d9 0x2340458293042e 0x158401d84d70a96 0x18745928a1704ca)) (q (w 0x17e411582210eda 0x1774042868d0ce6 0x43b4876300b2 0x3ec2bb8761039a) (w 0xe2401a876101e6 0x74002876b0af6 0xee00880590bba 0xa34045812903a1)))))) (q (q (q (q (q (w 0x120c0ea84170516 0xf2c2ee80ab02de 0x7cc097822b0cfe 0xe2400080590bd2) (w 0x2b1c03640438af6 0x7401d80430fc6 0x400880590bba 0x10e3b7803b800a)) (q (w 0x35401d80010fcd 0x160088043000a 0x4617781db02ad 0xee041821309c1) (w 0xf41bc84f306b5 0x392021c4351066 0x3ac02880e70076 0x1f9c02186c88077))) (q (q (w 0x1b2407a86ea809f 0x1be2bc800480db 0x1dba039c22509b9 0xc643f6407b80de) (w 0x1203fc06f00f6 0x56442340898b02 0xee01d824b0bc2 0x58c32582f50d7d)) (q (w 0x1bc04285f90eda 0x20c274408b80fe 0x92c32586890d92 0x23a435f80ad0fda) (w 0x1f9c02c85e90122 0x403780850bf2 0x12037c08b00fe 0x1642f485810076)))) (q (q (q (w 0x1ea01dc00500de 0x1bc01d824b029a 0x1ec06a876c80f7 0xec03780010156) (w 0x6002857d0112 0x1636180f50dc9 0x1d5a01dc4990911 0xc34232406f8002)) (q (w 0x12cc358800f05a6 0x17d40ee88c50996 0x1d243aa874f0ea2 0x214000874b0ea6) (w 0x44c333822b0cb2 0xb4c174400f8076 0x1ffc46284b3024e 0x1efc3e287a30f82))) (q (q (w 0x14c007805b0f86 0x3e01d822b0cb2 0x57a01dc00100f1 0x3c029803b091e) (w 0x15c00f874680f7 0x1d2c3a480671162 0x1ec24d825b09be 0x3c25783530002)) (q (w 0x3c2bb806e801f 0x18fc4d585fc80df 0x199c115867f0062 0xbb203dc3a90226) (w 0x2b435f82bf058a 0x14c04c886309b2 0x20c049880280ff 0x19c3e380a9143a))))) (q (q (q (q (w 0xc43b7863500fe 0x1bc007801f0aee 0x2a9c03081e2801f 0x13840e081791176) (w 0x14c037814308ce 0x2a423d400f801e 0x3c030c03501d6 0x14427088ba80df)) (q (w 0x3ac03c806f0286 0x68a007c001001e 0x3a037c00f0af6 0x1c94126407f8afe) (w 0x22fa044c76b0d66 0x236007808b8002 0xef2048c57b001d 0x54412782550bc6))) (q (q (w 0x1dbc1da87ed057e 0x196433380910d7e 0x4c03f822b0226 0x234007800100a6) (w 0xa54030c06100de 0x126c12d406f811a 0x1bc030808d00ff 0x1f02007c00f0afe)) (q (w 0x1d843d187ab00f6 0x19c2c38317002a 0x123c0bd8a1c80c3 0x118c431406f8076) (w 0x1bc2c0801f00c2 0x15f4029803b001e 0x14d42164061801e 0x11dc4a2851508be)))) (q (q (q (w 0x50c007806f0936 0x113a007c03b00c2 0xec27380618132 0xdbc1b3406f801e) (w 0xc544e8816f0586 0x1efc3d187c1039a 0x1bc3b087c30f8a 0x1ee007822b0cb2)) (q (w 0x259c1e0845d109d 0x82440d81070112 0x954436408981ce 0x2a84373408d843e) (w 0x24c00f808d0f6a 0xc431a80890106 0x18402d807b00ce 0x2732044c00f0076))) (q (q (w 0x73422e8709016a 0x1ec044876d0fd2 0x14c01d805b001e 0x226440845480f7) (w 0x3a2046c09910c6 0x13437d40898112 0x29341ca404d806e 0x3ac29680050123)) (q (w 0x1da002c7c100a6 0x65437e4077816a 0x24401740a781a6 0x20bc14780a71486) (w 0x14b407280ad00ee 0x3c02d800501d6 0x14c037803b00f6 0xcc04f8304800b))))))))) (q (q (q (q (q (q (q (q (w 0x12ec1d18449015e 0xc443f85b5051e 0x1c24019c0850bf2 0x1400a886a80ef) (w 0x1600285810076 0x2b0436381cb02c9 0xf2419e858280f7 0x125c2a0855708e6)) (q (w 0x164c13486530cde 0x19cc2ee867f0602 0x8ac145828d04a6 0x139410f808500b2) (w 0xa2c0a74091839a 0x164272821f0bba 0xc5c52740a9839a 0x5bc177888706fe))) (q (q (w 0x1c3c048873e8197 0x13bc25780010e96 0x43a98755001e 0x26d435940d5800a) (w 0x23c39283850126 0x1dac1dc8761043e 0x23a06dc005001e 0x38600283cf0342)) (q (w 0x1f0c3dd87170121 0x12bc007800101c2 0x35406d84ef000a 0x3ce0e486e881c3) (w 0x9a405a85490212 0xa2c14687090cfe 0x139425d822b0152 0x1fa438f87c5039a)))) (q (q (q (w 0x406d80e10fa6 0x1427784af001e 0x26406240d581aa 0x292062c01f000a) (w 0x24c07e807d1276 0x180c0c486eb0486 0x1b2432781cb0366 0xdbc1cb826b063e)) (q (w 0x24941c08005001e 0xd4c39087b90546 0x7c2bc84ef095e 0x141e780c500ce) (w 0x15e43e380d50076 0x2d4084407d81aa 0x15e403e87ec814b 0xc9c02b407d81aa))) (q (q (w 0x19c2ee868d08e2 0x137c2768059010a 0x126c23a84af06a6 0xf3c00f803b00fa) (w 0x1f408880c5800a 0x3162bc80c481ab 0xb4c1c3808310b9 0x1dbc065837f00ce)) (q (w 0x18d4333836f018a 0xc4089808f0bba 0x3c1e780d500b2 0x316002807d0936) (w 0x1ec02b803701ed 0x2d40528a370756 0xcc02c87090bba 0x1db43e9871f0f6e))))) (q (q (q (q (w 0x3c1a9801f018a 0xec002807d095e 0x5bc054843a80af 0x1d843dd87170f82) (w 0x12bc007800100ae 0x170202bc00500fa 0x14c42e836b0106 0x1f6045805680f7)) (q (w 0x31637380530bc5 0x1fac39087d70121 0x12bc00780010ede 0x1402b857b09de) (w 0x1c92065c0570b02 0x5dc10f80370bc6 0x35602c85dd0ed6 0x10040b780a90189))) (q (q (w 0xe341b540c5961a 0x178c06240db8292 0xdc06d82d30716 0xea405d80d502ee) (w 0x177433f84710f3a 0x8ac03381270c6a 0x137c276803100b2 0x12bc0078001003e)) (q (w 0x32c24d847500ae 0x15c2c0807d000a 0x144678056800b 0x1c8c0528698800b) (w 0x186a02bc00100f2 0x3ac078855b0126 0x14b203ec0eb15ea 0x2ee2ba80218042)))) (q (q (q (w 0x2bd400580ed0dd6 0x1e403e857b01d6 0x19e4002c001000a 0x32e2bb8004818b) (w 0x1d1a06ac57f0009 0x1bc40958317043a 0x73422e82c906c2 0x17d43ab8ab50ea2)) (q (w 0x36e00780010ea6 0x1ee4572813305b1 0x18d420b80a906f6 0x21fc38a80590bba) (w 0x7c3ce87eb0062 0x22403380830126 0x1f9c026816f011a 0x1f1c2ee867f003a))) (q (q (w 0x3c00080590456 0x32c062806f01b6 0x1c841fd85a0809b 0x23c1e48207051a) (w 0x1fac0e6821f09ca 0x14c4b6836f00ce 0x154c3b7832f0702 0x15dc00787c7095e)) (q (w 0x2a2037c04d000a 0x1c3c3a58753156a 0x13425780010e7e 0x63a037c00f00de) (w 0x1afc05881950212 0x14c008806709ca 0x3c3e38005009a 0x32c3f5806f0196)))))) (q (q (q (q (q (w 0x3e06a80050afa 0x403c857f00f9 0x8ea002c005001e 0x264178400f878a) (w 0x11c02d404d80b6 0xafa023c03b000a 0x1b1c0ec829904fe 0xfe41fd80930916)) (q (w 0xdd418583d1127e 0x191c3398359008e 0x1340338005010a 0x16a023c4ef0076) (w 0x1be002849b094e 0x11c3f484b9088d 0x11e01d804d00de 0x1afc0ec80ff0d91))) (q (q (w 0x85412183b5063a 0xc3c04c808f07ee 0x26402385770082 0xec04c82f10076) (w 0x11c2bb8005083e 0x24c24586c88083 0x1e5c3f086eb005a 0xb6042864700be)) (q (w 0x2b92026c005083d 0x134047802d04c2 0x15dc0208067000a 0x1302016c03b008e) (w 0x10603180990182 0x122a026c0050865 0x50c02040638126 0x10600280991436)))) (q (q (q (w 0xcfa037c5770fd5 0x1f604180931042 0xb6023802d00dd 0x11e00080410e91) (w 0x24f436e82550ac5 0x19843ff86bd00c6 0x111c03f40638f8a 0x1d24031806f8286)) (q (w 0x1a3433987890002 0x1f0c0238067010a 0xb421c802d000a 0x90c0a3823e805b) (w 0x20a2023c099043e 0x2b0446c811f06ea 0x2d41fa84bd0a0e 0x46c02380c10052))) (q (q (w 0x218c20b816703fa 0x16ac11f8037024e 0x164121818b0bba 0x264002821f09ca) (w 0xa601681cd0076 0x20a2023c11b028d 0x12bc0c98413016a 0x105c0fe818d008e)) (q (w 0x8fc11e8863024e 0x16ac00e8243006e 0x17740e6821f09ca 0x14016808500b2) (w 0xa42a9803b0132 0x11e08e8a2c8053 0xea03fc5ab09e9 0x5bc048408980b6))))) (q (q (q (q (w 0x1e54389878b0152 0x23600280010eb6 0x73446c871f0521 0x12bc04680c586ea) (w 0x95a046c02d0112 0xa441ae84cf0bd6 0xdd418583c900be 0x87c27282070b2a)) (q (w 0x734042867307ca 0x21fc2ee801d009a 0x2342a9881900b2 0xb4000802900ce) (w 0x1144b385aa8053 0x1c1a026c099006e 0x30405a80970066 0xec044804d10c6))) (q (q (w 0x1643b587cf0e3a 0x17e002802d0052 0xafc225824f0011 0x6544258707019e) (w 0xb2c1a3837100b6 0x11bc02f806707a2 0xec3f484370c8e 0x1e4c3b587cf0e3a)) (q (w 0xb2004c029000a 0x17e01d8099089e 0x30443180470fd5 0x19443f869e808f) (w 0x2114056801b0402 0x11407f88631096 0x6e04c81c512ce 0x1e4c1a3830700fd)))) (q (q (q (w 0x18fc20582de80cb 0x23b4100862b007e 0x212c3838845015a 0x19402280ff10c6) (w 0x127437389f50036 0x1ed41fa82d303ce 0x49c02f8a2b008e 0x1c7401680991436)) (q (w 0x143c9876b0f9e 0x2601d80090052 0x1e4c3ee807d089d 0x298a00dc00500ce) (w 0x71c0f6844d0896 0x120c0a880d905aa 0x33c0818083057e 0x2be4074884b0e0e))) (q (q (w 0x10d43628045032a 0x9dc06087e3158e 0x1dac21b86470f26 0x1403380590bba) (w 0xfe014802d0012 0x6540848087075d 0x1ed40198707016a 0x1e4c004801b007e)) (q (w 0xa438e87cf0ed6 0x26002802d0076 0x3f403881970121 0x1d2412a86dd0126) (w 0x1640e687170f76 0x1bf421b8673043e 0x1f1c34784e5051e 0xb400487610f86))))))) (q (q (q (q (q (q (w 0x1440af40098002 0xa606081ba8037 0xc2437e820f0db9 0x18c35e806701fe) (w 0x2434301868d0cc2 0x1f141168059010a 0x1e243b080010e92 0x65c18e402d800a)) (q (w 0x2044004403f857e 0xec0208276808f 0x20ac1d8879680bf 0x1f843f387ed045a) (w 0x14004805f0af6 0x17e01d804100ce 0x1402f80bd0075 0x1d9c0a286b280c7))) (q (q (w 0x196002876d0eb6 0x132c3fa890d007d 0x240a01fc22d1056 0x76435b82db027e) (w 0x8b441584ef007e 0xe0c1708074807f 0x14ac4e882f90332 0x1254462805d057e)) (q (w 0x1adc3c881d90542 0x243408980050002 0x1fd402c86030cd2 0x176116882b0996) (w 0xfc02e83b10165 0x20ac48680050996 0x824384403f845a 0x7641d285e5006e)))) (q (q (q (w 0x1401f87950d8e 0x12fc371403f88d6 0xc7415f825511fe 0xfc3ef86c103b2) (w 0x8b4486846b00ca 0x1e1c1df85d0807f 0x106c589851880bb 0x24c1c9805d05b6)) (q (w 0x19c3ce803f0106 0x8ac31a867f00c6 0x14004805f0062 0x90c11c403f8076) (w 0x117c0e288cb063a 0xcfa02ec00908d6 0x17404180931622 0x9dc3f182a7024e))) (q (q (w 0xec0208067102e 0x1fa43ee80050f26 0x14440d405d807e 0xa6c04184010dce) (w 0x1ed402080670c42 0x1fa4018863500ba 0xec01f87930fba 0xe6201fc0050012)) (q (w 0x56c1d1405d800a 0x1aec356828f015e 0x242bf803e80bf 0x18e0458008807f) (w 0x22032c57f0011 0x184031407583f6 0x1740044061807e 0x115c05c843080bb))))) (q (q (q (q (w 0xec4128407d8202 0xb6c03e8709010f 0x2242bd87e08113 0x10dc339800900ba) (w 0xc431a822d1056 0xebc147806100ce 0x11c01f8967063a 0x205c03e83408113)) (q (w 0x18d403080670112 0x1403a8031075e 0x242bf8009007e 0x1c2404388fe80c3) (w 0x174023828f032a 0x139410f8b0100ce 0x24083803f00c6 0x11e116882b121a))) (q (q (w 0x11403381eb01cd 0x1e4c3ee87b515f6 0x140188635008e 0x18c004810700c2) (w 0x17600280bc808f 0x24343f0841d032d 0xf9410f857b045a 0x223c00e8967121a)) (q (w 0x19c2728005045a 0x2401f806300ba 0x189402e806715fe 0x18c01f8005045a) (w 0x18400480470232 0xec037803f80ca 0x2ea023c0090afe 0x3cc2a4405d820a)))) (q (q (q (w 0x19fc10f82070122 0x9a40b7828d0456 0x8b448683e50152 0x17439284e5039a) (w 0x87c116888f003a 0xfc25780090002 0x2201fc04700c6 0x1da2004c03f0232)) (q (w 0x2201fc6b30086 0xfc3ad400980ca 0x24c1c9403f800a 0xd422782770106) (w 0x11e00080790712 0x1efc16d80310c6a 0xb41c480050f12 0x4004807900b6))) (q (q (w 0x24c2b9840480c3 0xb6c0e680710106 0x1f143df802d00b2 0x16c02b80ab0f12) (w 0x1e41c480eb00c2 0xb600480050002 0xb4256857b004d 0x15ec5018046804f)) (q (w 0x141c480310c6a 0x11e013802d0012 0x2403c80eb0175 0x2c441740578002) (w 0x215401b80e5015a 0x223c2bd876f0fce 0x73400480eb045a 0x9e0238027005a)))))) (q (q (q (q (q (w 0x242bd805700d9 0x291a013c02d004e 0x1e407580218042 0x156c016c0090002) (w 0x1baa023c009032a 0x15ec00580ed00ba 0x2403c8047032a 0x29406940478002)) (q (w 0x4004807901e2 0x24c00d4057808e 0x149a009c013005e 0xb4c26284c9113a) (w 0x243401a82770726 0xe240188635045a 0x2bb401f401b8012 0xf340b281270036))) (q (q (w 0xdc01280230106 0x15ec05a8a4301c6 0x24344478625005e 0x4c4b380eb045a) (w 0x403c802700ae 0x4e01680470012 0x1b9a00dc0210ad5 0x114383852d01da)) (q (w 0x4c00d80eb032a 0x4004807901d6 0x31c07c80a68027 0x8400dc4050ab6) (w 0x403c802181d6 0x2600480130afe 0x160400440138af2 0x4c00a87c6804f)))) (q (q (q (w 0x14e43e340138076 0xa2016c0050c8e 0x93c00140358126 0xa8421a815d011e) (w 0xf40e583770192 0x143b1875b0d66 0x2142fc88190b52 0x1bda001c0590bba)) (q (w 0x111a01fc6b7105a 0x10425340478286 0x1401d80470936 0xd437540138026) (w 0x65435f83b504aa 0x1fb4004803b0af2 0x3a020c0090af2 0x203c04782b508de))) (q (q (w 0xddc2fc864704c6 0x1ac421b803d0396 0x1d2c3a487430eaa 0x3e00280010e7e) (w 0xfdc06089f3085d 0x11b41cd803f00ce 0x191c00280930c72 0x8b4312876f086e)) (q (w 0x109c0078005082a 0x4c02080090af2 0x3e00485790f8e 0x108c17b810315f5) (w 0x1b3436f80328083 0xce20685c31642 0x1f5c39080a3013d 0x12ec1d1813b056a))))) (q (q (q (q (w 0x15e400582310d7e 0x2142d985f90012 0x3c01d81950082 0x1c7c03b87b68017) (w 0x2c43540418fa6 0x15e4016400b8012 0xec00480b50212 0xa016c0850016)) (q (w 0x1fa001c76d081a 0xb4c01e81cb06ee 0x19c0498a2500be 0x2142fc83fd0066) (w 0x204001803f07ee 0x2040018041000a 0x3c0098005005a 0x24435800b0076))) (q (q (w 0x66a001c0090b02 0x40018079014a 0x4f40a54005804e 0xd42bc89250f8e) (w 0x2b407883890012 0x1e4075855b148e 0x9c00280030002 0x1f82000c0090afa)) (q (w 0x604000400386ca 0x264398000800b 0x2005c1f90001 0x61c000400f82fe) (w 0x9e06180008027 0x2016c0bf0001 0xa0c0004033816e 0xf614280008077)))) (q (q (q (w 0x201fc2810001 0x5f40004041850e 0x15e46a8000808f 0x202ec9e10001) (w 0x247c000405f85e6 0x18e14e800080c3 0x2032c2970001 0x1214000406d8c1e)) (q (w 0x1c60ce800080df 0x203ac6930001 0x176c00040778c86 0x1fe11a800080fb) (w 0x200bc0170001 0x73c00040818baa 0x2262688000810f 0x1e5a000c8bd0001))) (q (q (w 0x4ea001c7c70006 0x1554158408b927e 0x20ac1d4829b0966 0x1eac3e0822d092a) (w 0x2363cd87bf05b6 0x102048c1670011 0x8dc0e14097800a 0x1404b806f00a2)) (q (w 0x782002c02d0112 0x1ca028c1e9048a 0x123406b815302d6 0x8b4447816480df) (w 0x2260ef82a680e7 0x120418e81550095 0x2ab433f80070356 0x2240b5822b0cb2)))))))) (q (q (q (q (q (q (w 0x1642f4813100a2 0x7d4006822e800f 0x1bc12588650372 0x1c0ae81cd0d52) (w 0x1642f485dd00a2 0x8ac32c8aad05f6 0x1742003c131054e 0x1baa006c7b904fa)) (q (w 0x12e3dc87ed1542 0x492028c25f11e5 0x1040308141001e 0x1f3a007c23d0482) (w 0x18625084a308e6 0x1ca037c0150f89 0xcec19440898122 0xb7405089a7064a))) (q (q (w 0xfc0238062812f 0x27e016898c808f 0x17602e83ed08b1 0x1e5c12483750dcd) (w 0x1f1c2f68757056a 0x24015805d124a 0x1d402c86030936 0x15dc002804501d2)) (q (w 0x1760338077032a 0x114074806901c9 0x17602e83d700d3 0xc1c3e382910f2d) (w 0x154c004816700e6 0xd1c4b384af0aee 0x1642ee801d00ba 0x10fc228405d800a)))) (q (q (q (w 0x65401587970f8e 0xc443f85770012 0x17404880dc80e7 0x176002807312ce) (w 0x9c01989250625 0xce2bb805d004f 0x164026c04d10c5 0x49c20b80ee80bb)) (q (w 0x59c0158211068a 0x5c020803f00e2 0x1144c680e90206 0x11c01d403f832a) (w 0xfc4b381b50512 0x1774301803110fe 0x15dc028805d00b2 0xa020c0050066))) (q (q (w 0xc443f805d007e 0xcc02080590bba 0x15dc01380050aee 0x4602980108007) (w 0xea43d586950d75 0x249416987eb07c6 0xc407e845910fe 0x1a4041809b0936)) (q (w 0x287403b8001003e 0x15dc002801100ce 0x92437540118006 0x287404a87570bda) (w 0xc02c8603000a 0x1c19640278aee 0x1f843f38925092a 0x400f809b01fa))))) (q (q (q (q (w 0x1840348a1d00ee 0x21fc2ee8673003a 0x9c0188059010a 0x4400180050aee) (w 0x26450e4011805a 0x105c0b3803c804f 0x1fc50e8127046e 0x139410f82890486)) (q (w 0x1fac02c85dd000a 0xb400880030aee 0xdc0e680888007 0x1b12008c0eb01ca) (w 0x443e180fb008a 0x4600280eb01ca 0xc01680210006 0x87c06288b88007))) (q (q (w 0x860c884af057a 0x27c0c181031009 0x11bc18e8967038e 0x843e187f90fd2) (w 0x21fc0c882bd095e 0x74042868d0062 0x1400180590bba 0x116c10f81a8803b)) (q (w 0x20c04a849b0da2 0xc0028a1d00ee 0x19b43524021803a 0x1fe445c883909aa) (w 0x3f418e80550c16 0x4034809b12ce 0xc443f8067143a 0xc0028021003e)))) (q (q (q (w 0x21a00ec02d003a 0x7400284e50512 0xae401a86e68043 0x21c3018289075e) (w 0x843e187e900b2 0x8600e8003000a 0x1e543c3820d0f09 0x18402d84af018a)) (q (w 0x37a019c0850ce6 0x10c36e86bd0126 0x1e243e287c104aa 0x19cc144807d0066) (w 0x87c27286270bba 0x1740188059010a 0x8400e8003000a 0x1ac1ab80968067))) (q (q (w 0xe2c2228355073a 0xb2c1e883a90ba2 0x21fc02e87a51646 0xc431386350c7e) (w 0x1c743e187e90f6a 0x8401987930f9e 0x8600e8003000a 0x23c1b78aa70075)) (q (w 0x20c049893f151e 0x18d4144804d143a 0x14018805909ca 0x74010801f0006) (w 0x16c257820c8067 0x1f0c3f487b50f4a 0x164019804d0f9e 0x140108353003e)))))) (q (q (q (q (w 0xe016801d0006 0x46001802d0021 0x440758a470035 0x15f4001c003005a) (w 0x214417f88008023 0x1642f480830276 0x6c01c87488037 0x16436885e908b2)) (q (w 0xfb42218083012a 0x110419080e90936 0xac0118077068a 0xcd200dc0050012) (w 0x79402b82890c22 0x20c04a86d10432 0x24011807901d2 0x7600880590c06))) (q (q (w 0x1140d682c101d1 0x192c55986bd06be 0x22e43a487c10902 0xb4c00e87890f8a) (w 0xc4313800508b2 0x6c02c85e90c06 0x6e03b849b0022 0x1efc3d180070f81)) (q (w 0x7438b87bb0e92 0x1e03b80050036 0xc034857908d9 0x19c008803110fe) (w 0x10d435e401b800e 0x6c0b380690f12 0x1642ee80050012 0x15e40014007800e)))) (q (q (q (w 0x16ec48889188037 0x3c00580870662 0x15e4032809901c6 0x2e13b80070006) (w 0x90c12e819f0379 0xa24024823f00c6 0x4c03e8025097a 0x3c1fa80451292)) (q (w 0x542bc809910c6 0x2494045400f8afa 0x760ca898d0206 0x19c018887f08da) (w 0xc2be8579001e 0xc435800b000e 0xf1c2ac82588017 0xed41cd82b5094a))) (q (q (w 0xccc04e87c7073e 0x3340f284690216 0xa241d083b30886 0x21c22083210102) (w 0x38c01480250046 0x3e1eb809910c6 0x5c49f838f0f8d 0x3a404080830126)) (w 0x3c1a2806d0056 0x7c0070036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695904),(1,1966304),(2,46),(3,1008919578443726880),(4,12215206042),(5,1058469071560065056),(6,846827158348429816406605488150),(7,1008926726879920160),(8,2040032),(9,1925291),(10,136354878382177),(13,2072800),(14,5111781306087596138141420821946400),(15,1794255),(19,118211393020058),(22,155),(23,85772108693537),(24,428),(37,103372455853076508607963158),(39,7464753769373254943875358618411055),(44,432),(47,1540256),(51,1753174),(55,1117019166458962040),(59,15772074138),(61,1540345435662254167),(62,1925308),(66,413),(69,74961665921305920362217504),(70,579425459885309057226846765135),(71,53332220182560),(100,30789479956497),(104,66498742218954119836795020),(105,123155504037921),(174,1360113478899384334),(202,1286289),(423,1135039063399309484),(471,1080943079433035808),(566,871585959134056316421513338912),(589,1917155),(653,1135039063399170220),(664,827020117203354897943815651342),(668,871585959134056320822714048544),(698,123707340308633),(750,3547439),(758,11807051246225364213792),(759,1040455773099507878),(769,3547457),(787,3514703),(794,3514711),(851,1008885487811043375),(872,136351656902713),(1015,544961395582771217),(1036,3506223),(1073,118209782169742),(1087,3514721),(1170,1135030266030686301),(1183,1117015867252736089),(1226,15100756113),(1294,13892796566),(1310,113810192154769),(1315,100616052621465),(1351,103371422700298189270614038),(1363,13960339627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518804 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x11401886270a61 0x3c2bc8863006e 0x5e00180070016 0x24fc547801d0a71) (w 0x21fc31a80830126 0x11b4033401d8062 0x17bc093815d0d4e 0x1bc04687888043)) (q (w 0x126c0104015802a 0x1642ee803110fe 0x22c3e34015802a 0x540ca8103124a) (w 0x7407480e3006e 0x15e400280170022 0xc003800b001e 0xe5c5538008800f))) (q (q (w 0x1b4406486c88017 0x15e400580950022 0x28740038003000a 0x44006400b800e) (w 0x1c00f80310c6a 0x2c04180670036 0x1ea2005c007143a 0x2a3c047836f00f6)) (q (w 0x15f449f80310c6a 0x20c04c80930af2 0x2c003801f0006 0xe0168007143a) (w 0x22003c04501a5 0x3ac004c0e50046 0x291c003400b8006 0xc07580e50016)))) (q (q (q (w 0x1e2bd8003805a 0xeba005c9950005 0x1403e82890b02 0x28f2006c00b0006) (w 0x15fc001400f820e 0x180c2c085ec8023 0xc00886d100b2 0x1b6200ac007000a)) (q (w 0x5e3d386b90fde 0x6e3cb804f0fd5 0x17740188627132a 0x1604042867300b2) (w 0x14001800d000e 0x18d40258016801b 0x7c50e80830062 0x540138011000e))) (q (q (w 0x14001800d001e 0x15d40828008800f 0x342003c0070006 0xbc1a7851b059a) (w 0x14142c081a50af6 0x4c00c8025148e 0x2c072800300ee 0x2600380eb00be)) (q (w 0xc2c0857b0035 0x177440c86270016 0x14042867300b2 0x1c07580010012) (w 0x5a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h69 h73 h79 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518804 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u18 Z1290 18),Z2233,Z3618⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1496 u95 95) u125 125),(R Z2458 u64 64),Z3840⟩,⟨(R u79 Z807 79),(R u34 Z1814 34),(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u69 Z1063 69),Z2029,(R u128 (R u127 Z3298 127) 128),Z4099⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1341,Z2259,Z3680⟩,⟨Z597,(R Z1552 u96 96),(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u82 Z912 82),(R Z1877 u5 5),Z2872,(R Z4015 u62 62)⟩,⟨(R u82 Z1113 82),Z2064,Z3357,Z4118⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R (R Z1393 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨(R u79 (R u69 Z659 69) 79),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3912⟩,⟨Z952,(R u34 Z1922 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4036⟩,⟨(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3495,Z4136⟩⟩,⟨⟨Z399,Z1430,Z2365,Z3799⟩,⟨(R (R u79 Z772 79) u111 111),Z1766,Z2680,Z3933⟩,⟨(R u82 Z1009 82),Z1985,(R (R Z3094 u59 59) u64 64),Z4056⟩,⟨Z1218,Z2192,Z3572,(R Z4157 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1302 18),Z2240,Z3633⟩,⟨Z522,Z1500,(R u128 Z2475 128),Z3849⟩,⟨Z814,(R u98 Z1829 98),Z2753,Z3959⟩,⟨(R Z1071 u81 81),Z2040,Z3319,Z4105⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1363 u59 59),Z2281,Z3688⟩,⟨Z615,(R u63 Z1571 63),(R u98 (R u82 Z2583 82) 98),Z3886⟩,⟨Z922,(R u69 Z1887 69),(R (R Z2883 u55 55) u64 64),Z4022⟩,⟨Z1129,(R u57 Z2076 57),Z3397,(R Z4123 u62 62)⟩⟩,⟨⟨(R u69 Z330 69),(R u32 Z1400 32),Z2333,Z3760⟩,⟨Z694,(R u98 Z1736 98),Z2647,(R Z3917 u62 62)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1942 98),(R u57 Z2968 57),Z4041⟩,⟨(R u32 Z1187 32),(R u34 Z2132 34),Z3505,Z4141⟩⟩,⟨⟨(R u1 Z415 1),Z1452,Z2381,Z3806⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1777,Z2696,Z3938⟩,⟨Z1025,(R (R Z2008 u111 111) u119 119),(R u128 Z3217 128),Z4060⟩,⟨(R u57 Z1239 57),Z2200,Z3579,Z4163⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u82 Z1319 82),Z2247,Z3641⟩,⟨(R Z534 u15 15),(R u32 Z1512 32),(R Z2483 u111 111),Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R Z2779 u62 62),Z3985⟩,⟨(R u18 Z1083 18),Z2044,Z3327,Z4109⟩⟩,⟨⟨(R u69 Z276 69),Z1369,(R Z2299 u61 61),Z3719⟩,⟨Z637,(R u32 Z1623 32),Z2610,Z3901⟩,⟨Z935,(R u69 Z1898 69),(R u128 Z2902 128),Z4026⟩,⟨Z1146,Z2086,Z3446,Z4127⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u32 Z1411 32),Z2356,Z3765⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2655,Z3923⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R Z3016 u121 121),Z4045⟩,⟨(R u32 Z1196 32),(R u98 Z2151 98),Z3521,Z4146⟩⟩,⟨⟨(R u1 Z423 1),(R Z1469 u61 61),(R u63 Z2394 63),Z3823⟩,⟨(R u32 Z791 32),(R (R Z1794 u67 67) u97 97),Z2706,Z3944⟩,⟨(R Z1044 u5 5),Z2013,(R Z3228 u125 125),Z4079⟩,⟨Z1247,(R (R Z2219 u111 111) u123 123),Z3595,Z1247⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u82 Z1331 82),Z2254,Z3651⟩,⟨(R u79 Z557 79),Z1534,(R (R (R Z2538 u81 81) u97 97) u121 121),Z3868⟩,⟨(R u82 Z906 82),Z1854,Z2787,Z4002⟩,⟨(R u18 Z1094 18),Z2052,Z3335,Z4114⟩⟩,⟨⟨Z306,(R Z1388 u95 95),Z2309,Z3726⟩,⟨(R u79 Z648 79),(R (R u32 Z1631 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3907⟩,⟨Z940,(R u34 Z1911 34),(R u57 Z2920 57),Z4030⟩,⟨(R Z1155 u55 55),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3488,(R Z4132 u62 62)⟩⟩,⟨⟨Z353,Z1423,Z2361,Z3787⟩,⟨(R u79 Z752 79),Z1754,Z2670,Z3929⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3087,Z4051⟩,⟨(R u32 Z1202 32),Z2174,Z3540,(R Z4152 u62 62)⟩⟩,⟨⟨(R Z483 u2 2),Z1478,Z2446,Z3830⟩,⟨(R u32 Z796 32),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨(R u69 Z1052 69),Z2021,(R u128 (R u127 Z3292 127) 128),Z4088⟩,⟨Z1262,Z2224,Z3614,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u18 Z1293 18),Z2235,Z3619⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R Z2459 u64 64),Z3841⟩,⟨(R u79 Z808 79),(R u98 Z1826 98),(R Z2749 u119 119),Z3955⟩,⟨Z1064,Z2030,(R u128 (R Z3316 u96 96) 128),(R Z4101 u62 62)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1343,Z2262,Z3683⟩,⟨Z610,(R u63 (R u32 Z1557 32) 63),(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u82 Z914 82),Z1880,Z2878,Z4017⟩,⟨(R u82 Z1115 82),Z2065,Z3382,Z4119⟩⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z1394,Z2329,Z3749⟩,⟨(R u79 Z660 79),(R u34 Z1719 34),(R Z2644 u123 123),Z3913⟩,⟨Z961,(R u98 Z1932 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4038⟩,⟨(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3496,Z4137⟩⟩,⟨⟨Z401,(R Z1441 u96 96),Z2368,Z3800⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1768,Z2681,Z3934⟩,⟨(R u82 Z1011 82),Z1991,(R (R Z3096 u59 59) u64 64),Z4057⟩,⟨(R Z1234 u96 96),(R Z2193 u59 59),Z3574,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),Z2241,Z3635⟩,⟨Z528,(R u32 Z1501 32),Z2476,Z3854⟩,⟨(R Z829 u96 96),(R u98 Z1836 98),Z2756,(R Z3960 u62 62)⟩,⟨(R u18 Z1077 18),Z2041,Z3321,Z4106⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1364 u59 59),Z2285,Z3697⟩,⟨Z616,(R u32 Z1617 32),(R u98 (R u82 Z2586 82) 98),Z3895⟩,⟨Z924,Z1892,(R (R Z2884 u55 55) u64 64),Z4023⟩,⟨Z1132,Z2077,Z3417,Z4124⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1401 32),Z2342,Z3762⟩,⟨Z695,(R u98 Z1737 98),Z2652,Z3918⟩,⟨Z970,(R u98 Z1943 98),(R u57 Z2969 57),Z4042⟩,⟨(R u32 Z1190 32),(R u34 Z2134 34),Z3506,Z4142⟩⟩,⟨⟨(R u1 Z417 1),Z1453,(R u63 Z2385 63),Z3810⟩,⟨Z777,Z1778,Z2697,(R Z3939 u62 62)⟩,⟨Z1027,(R (R Z2009 u111 111) u119 119),(R u128 Z3218 128),Z4061⟩,⟨Z1241,Z2205,Z3587,(R Z4164 u62 62)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1322 82),Z2250,Z3642⟩,⟨(R u79 Z544 79),(R Z1525 u62 62),Z2488,Z3863⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2781,Z3993⟩,⟨(R u18 Z1087 18),Z2045,Z3328,Z4110⟩⟩,⟨⟨(R u69 Z281 69),Z1370,(R Z2300 u61 61),Z3721⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u32 Z1628 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z936,Z1905,(R u128 Z2903 128),Z4027⟩,⟨(R Z1151 u55 55),Z2091,Z3451,Z4128⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u32 Z1412 32),Z2357,Z3774⟩,⟨Z721,Z1746,Z2656,Z3924⟩,⟨(R u18 Z983 18),Z1958,Z3071,Z4046⟩,⟨(R u32 Z1197 32),(R u98 Z2152 98),Z3524,Z4149⟩⟩,⟨⟨(R u1 Z426 1),(R Z1470 u61 61),(R u63 Z2396 63),Z3826⟩,⟨(R u32 Z793 32),(R (R Z1795 u67 67) u97 97),Z2710,Z3945⟩,⟨(R Z1046 u5 5),Z2016,(R u63 Z3246 63),Z4081⟩,⟨(R u57 Z1248 57),(R (R Z2221 u111 111) u123 123),Z3596,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u82 Z1332 82),Z2256,Z3661⟩,⟨(R (R Z562 u67 67) u73 73),Z1535,(R (R (R Z2539 u81 81) u97 97) u121 121),Z3875⟩,⟨(R u82 Z907 82),Z1855,Z2805,Z4005⟩,⟨(R u82 Z1103 82),Z2055,Z3337,Z4115⟩⟩,⟨⟨Z307,(R (R Z1389 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1663 1) 34),Z2630,Z3908⟩,⟨Z941,(R u34 Z1916 34),(R u57 Z2921 57),Z4032⟩,⟨(R Z1176 u95 95),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3489,Z4133⟩⟩,⟨⟨Z369,Z1424,Z2362,Z3789⟩,⟨(R u79 Z755 79),Z1763,Z2671,Z3930⟩,⟨(R u82 Z999 82),(R Z1982 u55 55),Z3091,Z4053⟩,⟨Z1211,Z2177,Z3542,Z4153⟩⟩,⟨⟨Z497,Z1479,Z2448,Z3831⟩,⟨(R u32 Z797 32),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨Z1053,Z2025,(R u128 (R u127 Z3293 127) 128),Z4091⟩,⟨(R (R (R Z1285 u73 73) u81 81) u121 121),Z2228,Z3615,(R (R (R Z1285 u73 73) u81 81) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),Z2236,Z3620⟩,⟨Z520,(R Z1498 u125 125),(R Z2460 u64 64),Z3847⟩,⟨(R u79 Z810 79),(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3956⟩,⟨(R u69 Z1065 69),Z2031,Z3317,Z4103⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1344,Z2267,Z3684⟩,⟨Z612,(R u63 (R u32 Z1560 32) 63),(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u69 Z1882 69),(R (R Z2880 u55 55) u64 64),Z4018⟩,⟨(R u82 Z1120 82),(R u57 Z2070 57),Z3384,Z4120⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R u32 Z1395 32),Z2330,Z3756⟩,⟨(R u69 Z664 69),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3914⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1936 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4039⟩,⟨Z1182,(R u34 Z2128 34),Z3498,Z4139⟩⟩,⟨⟨Z402,(R Z1442 u96 96),Z2370,Z3801⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1769,Z2682,Z3935⟩,⟨(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),(R u128 Z3115 128),Z4058⟩,⟨Z1235,(R Z2195 u59 59),Z3575,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1311,Z2242,Z3637⟩,⟨Z532,(R u32 Z1502 32),(R u128 Z2477 128),Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1837 98),Z2757,Z3981⟩,⟨(R u18 Z1081 18),Z2042,Z3323,Z4107⟩⟩,⟨⟨(R u69 Z244 69),(R Z1366 u59 59),Z2294,Z3716⟩,⟨Z618,(R u32 Z1618 32),(R u98 (R u82 Z2587 82) 98),Z3896⟩,⟨Z926,(R u69 Z1893 69),(R u128 Z2899 128),Z4024⟩,⟨Z1135,(R u57 Z2080 57),Z3422,Z4125⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1406 32),Z2344,Z3763⟩,⟨Z713,(R u98 Z1739 98),Z2653,Z3920⟩,⟨(R u18 Z971 18),(R u98 Z1944 98),Z2981,Z4043⟩,⟨(R u32 Z1191 32),(R u98 Z2145 98),Z3517,Z4144⟩⟩,⟨⟨(R u1 Z420 1),Z1455,(R u63 Z2388 63),Z3813⟩,⟨(R u32 Z789 32),Z1780,Z2699,Z3941⟩,⟨Z1032,(R (R Z2010 u111 111) u119 119),(R u128 Z3219 128),Z4063⟩,⟨(R u57 Z1242 57),Z2211,Z3589,(R Z4167 u62 62)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1323 82),Z2252,Z3644⟩,⟨(R u79 Z545 79),Z1532,(R u57 Z2499 57),Z3864⟩,⟨(R u18 Z890 18),Z1850,Z2782,Z3995⟩,⟨(R u18 Z1088 18),Z2046,Z3331,Z4112⟩⟩,⟨⟨(R u69 Z282 69),Z1375,(R Z2302 u61 61),Z3722⟩,⟨(R u79 (R u69 Z646 69) 79),(R (R u32 Z1629 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3904⟩,⟨Z937,(R u34 Z1906 34),Z2904,Z4028⟩,⟨(R Z1153 u55 55),(R (R Z2112 u73 73) u97 97),Z3456,Z4129⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1413 32),Z2358,Z3784⟩,⟨Z722,Z1751,Z2664,Z3926⟩,⟨(R u18 Z985 18),Z1959,Z3085,Z4048⟩,⟨(R u32 Z1199 32),(R u98 Z2161 98),Z3536,Z4150⟩⟩,⟨⟨Z469,(R Z1471 u61 61),(R u63 Z2399 63),Z3828⟩,⟨(R u32 Z794 32),(R (R Z1796 u67 67) u97 97),(R (R Z2721 u55 55) u61 61),Z3947⟩,⟨(R Z1048 u5 5),Z2019,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4083⟩,⟨(R u57 Z1251 57),(R (R Z2222 u111 111) u123 123),Z3602,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u82 Z1334 82),Z2257,Z3665⟩,⟨Z565,Z1536,Z2541,Z3880⟩,⟨(R u82 Z909 82),Z1866,Z2859,Z4009⟩,⟨(R u82 Z1107 82),Z2060,Z3339,Z4116⟩⟩,⟨⟨Z310,(R (R Z1390 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨(R u69 Z653 69),(R u34 (R u1 Z1666 1) 34),Z2636,Z3909⟩,⟨Z948,(R u34 Z1917 34),(R u57 Z2922 57),(R Z4033 u62 62)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2117,Z3491,Z4134⟩⟩,⟨⟨Z377,Z1428,Z2363,Z3791⟩,⟨(R u79 Z761 79),Z1764,Z2673,Z3931⟩,⟨(R u82 Z1000 82),(R Z1983 u55 55),(R (R Z3092 u59 59) u64 64),Z4054⟩,⟨Z1212,Z2185,Z3543,Z4154⟩⟩,⟨⟨Z498,(R Z1494 u95 95),Z2450,Z3835⟩,⟨(R u79 Z804 79),(R u34 Z1810 34),Z2745,Z3952⟩,⟨(R u69 Z1057 69),Z2027,(R u128 (R u127 Z3295 127) 128),Z4093⟩,⟨(R (R (R Z1286 u73 73) u81 81) u121 121),Z2229,Z3616,(R (R (R Z1286 u73 73) u81 81) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u18 Z1299 18),Z2239,Z3632⟩,⟨Z521,(R (R Z1499 u95 95) u125 125),(R u128 Z2473 128),Z3848⟩,⟨(R u79 Z812 79),(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3957⟩,⟨(R u69 Z1069 69),Z2039,Z3318,Z4104⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1355,Z2276,Z3686⟩,⟨Z614,(R u63 (R u32 Z1562 32) 63),(R u98 (R u82 Z2577 82) 98),Z3885⟩,⟨Z917,Z1886,(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨(R u82 Z1121 82),(R u57 Z2074 57),Z3385,Z4122⟩⟩,⟨⟨(R u69 Z329 69),(R u32 Z1399 32),Z2331,Z3758⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3916⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1937 98),Z2965,Z4040⟩,⟨(R u32 Z1184 32),(R u34 Z2131 34),Z3500,(R Z4140 u62 62)⟩⟩,⟨⟨Z404,(R Z1446 u96 96),Z2380,Z3803⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1770,Z2683,Z3936⟩,⟨Z1023,(R Z2006 u111 111),(R Z3121 u123 123),Z4059⟩,⟨Z1236,(R Z2196 u59 59),Z3577,(R Z4161 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1316 82),Z2243,Z3639⟩,⟨(R Z533 u15 15),(R u32 Z1503 32),(R u128 Z2481 128),Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R Z2778 u62 62),Z3983⟩,⟨(R u18 Z1082 18),Z2043,Z3325,Z4108⟩⟩,⟨⟨Z247,(R Z1367 u59 59),(R Z2297 u61 61),Z3718⟩,⟨Z628,(R u32 Z1620 32),Z2594,Z3900⟩,⟨Z934,(R u69 Z1894 69),(R u128 Z2900 128),Z4025⟩,⟨Z1141,(R u57 Z2083 57),Z3427,Z4126⟩⟩,⟨⟨Z336,(R u32 Z1407 32),(R Z2354 u62 62),Z3764⟩,⟨Z716,(R u98 Z1740 98),Z2654,Z3922⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),(R Z2991 u62 62),Z4044⟩,⟨Z1192,(R u98 Z2148 98),Z3519,Z4145⟩⟩,⟨⟨(R u1 Z421 1),Z1464,(R u63 Z2390 63),Z3817⟩,⟨Z790,Z1789,Z2700,Z3943⟩,⟨Z1038,Z2011,Z3222,(R Z4064 u62 62)⟩,⟨(R u57 Z1245 57),(R (R Z2217 u111 111) u123 123),Z3591,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u82 Z1325 82),Z2253,Z3649⟩,⟨Z548,Z1533,Z2511,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2783,Z3999⟩,⟨(R u18 Z1089 18),Z2047,Z3333,(R Z4113 u62 62)⟩⟩,⟨⟨Z300,Z1381,Z2307,Z3724⟩,⟨(R u79 Z647 79),(R (R u32 Z1630 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨Z938,(R u34 Z1910 34),(R u128 Z2905 128),Z4029⟩,⟨(R Z1154 u55 55),(R (R (R Z2114 u73 73) u97 97) u121 121),Z3458,Z4131⟩⟩,⟨⟨(R u79 Z346 79),Z1418,Z2359,Z3786⟩,⟨(R u79 Z751 79),Z1752,Z2665,Z3928⟩,⟨(R u82 Z997 82),Z1965,Z3086,(R Z4049 u62 62)⟩,⟨(R u32 Z1200 32),Z2170,Z3538,(R Z4151 u62 62)⟩⟩,⟨⟨Z471,(R Z1473 u61 61),Z2435,Z3829⟩,⟨Z795,(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨Z1051,Z2020,(R u128 (R u127 Z3291 127) 128),Z4085⟩,⟨(R u57 Z1254 57),Z2223,Z3613,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1337,Z2258,Z3670⟩,⟨Z581,Z1545,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R u82 Z910 82),(R Z1875 u5 5),Z2871,Z4013⟩,⟨(R u82 Z1109 82),Z2063,Z3341,Z4117⟩⟩,⟨⟨Z319,(R (R Z1392 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3739⟩,⟨(R u79 (R u69 Z658 69) 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3911⟩,⟨Z950,(R u34 Z1918 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4034⟩,⟨(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),Z3493,Z4135⟩⟩,⟨⟨Z378,Z1429,Z2364,Z3794⟩,⟨(R (R u79 Z771 79) u95 95),Z1765,Z2678,Z3932⟩,⟨(R u82 Z1007 82),(R Z1984 u55 55),(R (R Z3093 u59 59) u64 64),Z4055⟩,⟨Z1214,(R Z2191 u59 59),Z3564,Z4156⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z1495 u95 95) u125 125),(R Z2456 u64 64),Z3837⟩,⟨(R u79 Z805 79),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨Z1058,Z2028,(R u128 (R u127 Z3296 127) 128),Z4095⟩,⟨(R (R (R Z1287 u73 73) u81 81) u121 121),Z2230,Z3617,(R (R (R Z1287 u73 73) u81 81) u121 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
