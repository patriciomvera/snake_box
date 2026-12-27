import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2545478 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128657222615126) (lf 141838208024582) (lf 141838208024582)) (lf 1089973376486105234) (lf 16443416725) (lf 210015311609918)) (node (lf 1243039680132456466) (lf 103366643826842) (lf 778327) (lf 3440961)) (node (lf 100616656707719) (lf 1630279) (lf 1630361895557480490) (lf 3375473)) (node (lf 15906349229) (lf 12322848423588720623630) (lf 2007157) (lf 2064508))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 34638441930803) (lf 66526963769431) (lf 3293443)) (node (lf 1946378259) (lf 68723570745373) (lf 1859683) (lf 3408207)) (node (lf 12416524455) (lf 1035941177416278150) (lf 68727060930605) (lf 3375481)) (node (lf 1450033) (lf 62128917192781) (lf 1117027414004367540) (lf 105564793733166))) (node (node (lf 13624500363) (lf 12282290327) (lf 6241804315) (lf 3195173)) (node (lf 10478164998020038606860) (lf 139100905971869) (lf 128108608413863) (lf 3490139)) (node (lf 58827831861259) (lf 15638143177) (lf 1974385) (lf 3441023)) (node (lf 97318524493969) (lf 132506252353741) (lf 13872528070710125199448) (lf 131953610063926))) (node (node (lf 5570207763) (lf 1116998273120780468) (lf 53332555767837) (lf 3277107)) (node (lf 1417385) (lf 96718788228421268288241712) (lf 13282196226605859799080) (lf 3506535)) (node (lf 1053944579064422538) (lf 6241755211) (lf 132506722107568) (lf 133050571571216)) (node (lf 1466419) (lf 133055269986450) (lf 14020102025498824900668) (lf 126456722931776)))) (node (node (node (node (lf 9799024774) (lf 138552827412566) (lf 9799024774) (lf 9799024774)) (lf 7852171315) (lf 48934106488855) (lf 8658067521)) (node (lf 116560313360530) (lf 1548349) (lf 53332555800657) (lf 3547567)) (node (lf 1035927981531660455) (lf 56630687948871) (lf 129207851638955) (lf 3482023)) (node (lf 26941189316623) (lf 114363102478534) (lf 68727329415253) (lf 105563585773596))) (node (node (node (lf 109962438189190) (lf 133057014022256) (lf 109962438189190) (lf 109962438189190)) (lf 31339772698647) (lf 12691900403601495457864) (lf 3482023)) (node (lf 3959644171) (lf 106115557187741) (lf 133606435250403) (lf 3244369)) (node (lf 11879653513) (lf 5973286983) (lf 139104396091627) (lf 3506553)) (node (lf 62126769446959) (lf 62128917192721) (lf 2039991) (lf 126455514972206))) (node (node (lf 43431850270731) (lf 66524279136309) (lf 1558297154291384346) (lf 3326245)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 15503777959) (lf 3408225)) (node (lf 102816082665643) (lf 5302231115) (lf 62129454063665) (lf 1179664)) (node (lf 132503030849681) (lf 132506252353681) (lf 16712114409) (lf 113262180548666))) (node (node (lf 3422773267) (lf 1531963) (lf 139103322218709) (lf 3506487)) (node (lf 1368103) (lf 11806492703664571351088) (lf 136905372803273) (lf 3342697)) (node (lf 3020251149) (lf 5436448781) (lf 64329148555315) (lf 1425454)) (node (lf 32439284424723) (lf 7852433491) (lf 139104664527037) (lf 136352327729216)))) (node (node (node (node (lf 4764852231) (lf 133055940280416) (lf 4764852231) (lf 4764852231)) (lf 12416622771) (lf 12617996332616565440534) (lf 8657969249)) (node (lf 1252030384766599174) (lf 68723839311931) (lf 12986944728738600517712) (lf 3293509)) (node (lf 1384489) (lf 12027736546106405347334) (lf 1062978719843958954) (lf 3424627)) (node (lf 11142112670088899641358) (lf 13893189830) (lf 139104933028083) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 138554706460786) (lf 1812062219) (lf 1812062219)) (lf 11437260579666835849238) (lf 136904298930391) (lf 3162383)) (node (lf 12550643867) (lf 103916399599773) (lf 1892455) (lf 3473751)) (node (lf 8560118009301034123400) (lf 7047159881) (lf 139104127639725) (lf 3375485)) (node (lf 35737416572945) (lf 132505178595533) (lf 1892567) (lf 136351119769646))) (node (node (lf 43433863536651) (lf 66524816023593) (lf 6510321749) (lf 3244331)) (node (lf 1581213) (lf 4228341815) (lf 62129454243913) (lf 3514795)) (node (lf 129205167038635) (lf 58829174300683) (lf 13577380161131920359472) (lf 102264245534736)) (node (lf 106114751733905) (lf 63227757764691) (lf 16712016057) (lf 128655343566906))) (node (node (lf 12013707411) (lf 11584834534455804051482) (lf 139103053652125) (lf 3391803)) (node (lf 56628540203047) (lf 12953526449) (lf 1117024664621465768) (lf 3457387)) (node (lf 7315267629) (lf 15906480331) (lf 1666395641519816754) (lf 1687630)) (node (lf 11289668611578937106450) (lf 7852499029) (lf 139104597409980) (lf 126457662455886)))) (node (node (node (node (lf 11208302727) (lf 131956831289446) (lf 11208302727) (lf 11208302727)) (lf 16443187381) (lf 1777753) (lf 3187075)) (node (lf 14429642887) (lf 68723839311925) (lf 12987084341976316444752) (lf 3342663)) (node (lf 3825606697) (lf 127008023109831) (lf 62129722712141) (lf 3277173)) (node (lf 96768768688294) (lf 44535523123217) (lf 139104933028021) (lf 136349911810076))) (node (node (lf 5033385995) (lf 12416639143) (lf 1008925627905638600) (lf 3391773)) (node (lf 837755303000948874) (lf 139101174472885) (lf 1612345848116068390) (lf 3359067)) (node (lf 58827831877675) (lf 13490512009) (lf 139104127393965) (lf 3539325)) (node (lf 106114751783085) (lf 114912858284177) (lf 2039929) (lf 113261912113206))) (node (node (lf 44533509398543) (lf 136902151184567) (lf 6241820701) (lf 3457327)) (node (lf 1843393) (lf 1581121) (lf 66528037642313) (lf 3359079)) (node (lf 129205167022219) (lf 113263389532298) (lf 132506789224625) (lf 123154966773776)) (node (lf 8855234388183685070992) (lf 5839151123) (lf 1121530463204868280) (lf 138550948364346))) (node (node (lf 12013756563) (lf 103916399583387) (lf 1135028616360984732) (lf 3162431)) (node (lf 10847144907794660253702) (lf 1679561) (lf 59930564976683) (lf 3244397)) (node (lf 11611234445) (lf 1695823) (lf 16443662515) (lf 1917034)) (node (lf 102816619585683) (lf 14832836821) (lf 1139544861982818492) (lf 136353267253326))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 9003002018649834406036) (lf 8658067577)) (node (lf 99516339626131) (lf 103366643761306) (lf 778319) (lf 3473729)) (node (lf 100617059360903) (lf 47834058006599) (lf 130307900334283) (lf 3408241)) (node (lf 1433647) (lf 12322848423588720590862) (lf 68727597867123) (lf 95667980976156))) (node (node (node (lf 891803995751907463) (lf 133056611369066) (lf 891803995751907463) (lf 891803995751907463)) (lf 31339772796967) (lf 66526426882121) (lf 3326211)) (node (lf 1946378251) (lf 95509714816837451367415836) (lf 63229100089443) (lf 3440975)) (node (lf 11342766217) (lf 1035945575462789254) (lf 13429734148749316948012) (lf 3408249)) (node (lf 35737416622125) (lf 53331750395921) (lf 2040051) (lf 113261375242286))) (node (node (lf 42333143965709) (lf 828762948696850582) (lf 6241738779) (lf 3227941)) (node (lf 12684861595) (lf 139100905906333) (lf 15504007367) (lf 3539291)) (node (lf 10994520702001000833034) (lf 14564270217) (lf 62129722695761) (lf 3473791)) (node (lf 132503030849705) (lf 132505178579089) (lf 13872528070710125199416) (lf 136351656640566))) (node (node (lf 1812127763) (lf 1116994424628740264) (lf 68725987057741) (lf 3408183)) (node (lf 1482921) (lf 11806492703664705601592) (lf 136905372803303) (lf 3211625)) (node (lf 1417261) (lf 7315497035) (lf 1085497268139327664) (lf 136349106503696)) (node (lf 32439284441139) (lf 1744981) (lf 14020102025498824769596) (lf 128655746220096)))) (node (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 4094107701) (lf 12617996333166656897094) (lf 8658034801)) (node (lf 1237015) (lf 35738222026805) (lf 70925010313297) (lf 3178821)) (node (lf 1035923583082487942) (lf 47834057990151) (lf 129758144512202) (lf 3506545)) (node (lf 11142112670088899674150) (lf 114363102478534) (lf 13724918087124272185396) (lf 113260167282716))) (node (node (node (lf 109962438246537) (lf 136355548954736) (lf 109962438246537) (lf 109962438246537)) (lf 30239992635415) (lf 123709622509781) (lf 3514795)) (node (lf 10404224881745549475850) (lf 139101174472891) (lf 15705358563) (lf 3359063)) (node (lf 15637815465) (lf 7047028807) (lf 132507057873101) (lf 3539321)) (node (lf 62125695688721) (lf 101553310987325458780586000) (lf 1990887) (lf 128654538260526))) (node (node (lf 25839664226311) (lf 35737953558569) (lf 1558297154291318810) (lf 3162407)) (node (lf 1269911) (lf 4362592315) (lf 1044962122311188646) (lf 3440993)) (node (lf 96218878664843) (lf 7181279307) (lf 13577380161132188991568) (lf 85771570872336)) (node (lf 106114751766673) (lf 8265082710607389065360) (lf 16712114393) (lf 117660227125306))) (node (node (lf 5570256915) (lf 33539064487979) (lf 139103322218701) (lf 3522871)) (node (lf 56628003282983) (lf 106115557171377) (lf 136905372803241) (lf 3359083)) (node (lf 7315234859) (lf 7315628109) (lf 64329148424243) (lf 1490998)) (node (lf 63225878470707) (lf 6241853525) (lf 139104664395965) (lf 138551351017536)))) (node (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 12685058227) (lf 14564384967) (lf 8657969217)) (node (lf 12282159251) (lf 68723570860085) (lf 12987084341976450695256) (lf 3342661)) (node (lf 3288670247) (lf 118211393167559) (lf 129207784521898) (lf 3506547)) (node (lf 11142112669538808283150) (lf 1712209) (lf 139104664576213) (lf 128653330300956))) (node (node (node (lf 2885804043) (lf 138555109113976) (lf 2885804043) (lf 2885804043)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3277077)) (node (lf 102814874558603) (lf 139100906021037) (lf 57731273252903) (lf 3490135)) (node (lf 1400875) (lf 14027399367) (lf 139104396091597) (lf 3391869)) (node (lf 62126769446953) (lf 114912858316945) (lf 1892535) (lf 138550143057966))) (node (node (lf 43433863536647) (lf 11511056563710617616424) (lf 6510321741) (lf 3309867)) (node (lf 1843357) (lf 4228341807) (lf 62129454243881) (lf 3539297)) (node (lf 102816082649227) (lf 12175328513094859710474) (lf 132507057856721) (lf 105562780467216)) (node (lf 132504104607913) (lf 7718215763) (lf 16711884985) (lf 131953878499386))) (node (node (lf 10403111059) (lf 11584834534455803985946) (lf 1008927826794610844) (lf 3506491)) (node (lf 56628003266567) (lf 106115490054320) (lf 1117020816129196200) (lf 3506539)) (node (lf 7315365933) (lf 14832771277) (lf 1666395641519685682) (lf 1753174)) (node (lf 11289920815357093109778) (lf 14832804051) (lf 139104597278908) (lf 128656685744206)))) (node (node (node (node (lf 13355786375) (lf 133056342933606) (lf 13355786375) (lf 13355786375)) (lf 16443220149) (lf 53332287348821) (lf 3227907)) (node (lf 14429905047) (lf 68723839311917) (lf 15101305041) (lf 3162443)) (node (lf 7046832169) (lf 118211393151111) (lf 62129722712109) (lf 3309941)) (node (lf 11812593834) (lf 62128917192783) (lf 136905641074869) (lf 138548935098396))) (node (node (lf 11476770955) (lf 100617327796375) (lf 1117015867454570708) (lf 3490077)) (node (lf 1286173) (lf 106115557073053) (lf 1612345298024710182) (lf 3391835)) (node (lf 32438747488267) (lf 14564335817) (lf 1080994218401956012) (lf 3359103)) (node (lf 97318524526737) (lf 132506252353743) (lf 66528306077785) (lf 123157516910646))) (node (node (lf 14027202705) (lf 136902151184565) (lf 6241755165) (lf 3506479)) (node (lf 12953297041) (lf 35738356260921) (lf 66528037642281) (lf 3408231)) (node (lf 837765199746654346) (lf 128656552321162) (lf 132506990739664) (lf 126453501706256)) (node (lf 8855301943827497320592) (lf 7718199315) (lf 2072701) (lf 113262583201856))) (node (node (lf 14161240211) (lf 102816351084699) (lf 794719) (lf 3350935)) (node (lf 100617059377319) (lf 1745097) (lf 1630362445917470794) (lf 3309933)) (node (lf 15906218155) (lf 44535523139599) (lf 134706483716275) (lf 1966192)) (node (lf 133603213631667) (lf 16443449557) (lf 1056863) (lf 138552290541646))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 3825639475) (lf 1761367) (lf 8658067569)) (node (lf 98966516703378) (lf 846779546229620890) (lf 6376054863) (lf 3506497)) (node (lf 127005875364007) (lf 56630151028807) (lf 130307900334251) (lf 3441009)) (node (lf 26941189349415) (lf 12322848423038629232654) (lf 66528306159701) (lf 100066027552796))) (node (node (node (lf 92918464454791) (lf 136355146301546) (lf 92918464454791) (lf 92918464454791)) (lf 31339772796951) (lf 66526963769429) (lf 3350935)) (node (lf 3959660571) (lf 106115557187765) (lf 194620672491619) (lf 3457359)) (node (lf 15637749927) (lf 1646665) (lf 13429788191944845393964) (lf 3424633)) (node (lf 35737416622121) (lf 62128917192777) (lf 2040039) (lf 117659421818926))) (node (node (lf 918828892453707914) (lf 1515577) (lf 5570650139) (lf 3260709)) (node (lf 14832345243) (lf 7084401006900703232156) (lf 15504007335) (lf 3318163)) (node (lf 10994736874783114616842) (lf 15638012041) (lf 62129722695729) (lf 3506559)) (node (lf 106114751783057) (lf 132506252353737) (lf 13872528070710125068344) (lf 138550679928886))) (node (node (lf 3422740499) (lf 1116998273120780456) (lf 53332555702301) (lf 3424567)) (node (lf 1482925) (lf 11806492703664705601584) (lf 132506789404873) (lf 3260777)) (node (lf 3288703019) (lf 6241787981) (lf 1990771) (lf 138548129792016)) (node (lf 63225610018867) (lf 5973385299) (lf 14020102025498287898684) (lf 131954281152576)))) (node (node (node (node (lf 1543626759) (lf 128657893703776) (lf 1543626759) (lf 1543626759)) (lf 3825639445) (lf 12617996333166656897046) (lf 8658034785)) (node (lf 47832446984211) (lf 35738222026797) (lf 70925010280529) (lf 3195205)) (node (lf 1035927981128999046) (lf 56630151012359) (lf 129758144512170) (lf 3359091)) (node (lf 11142049619144025096206) (lf 13960339658) (lf 13724936101522781667380) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 11437260579666835947558) (lf 136903762043093) (lf 3547567)) (node (lf 10537361555) (lf 103916399665309) (lf 16242229475) (lf 3408215)) (node (lf 15637881001) (lf 5973352521) (lf 132507057873069) (lf 3187075)) (node (lf 62126769446957) (lf 101553901283135817486237712) (lf 1990871) (lf 131953073193006))) (node (node (lf 43431850270727) (lf 66524816023607) (lf 1558297153620230170) (lf 3211559)) (node (lf 1261718) (lf 4362592311) (lf 1908841) (lf 3473761)) (node (lf 129204361732267) (lf 7181295691) (lf 13577380161132188991536) (lf 95667175669776)) (node (lf 132504104607917) (lf 8855446076609772716176) (lf 16712114361) (lf 123157785346106))) (node (node (lf 10134659219) (lf 32439015923739) (lf 139103322218653) (lf 3211577)) (node (lf 56628540153895) (lf 12953559225) (lf 132506789159081) (lf 3391851)) (node (lf 4094042157) (lf 14027432139) (lf 63228563054643) (lf 1523770)) (node (lf 63225610002451) (lf 7852466261) (lf 139104127525053) (lf 117661569302606)))) (node (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 16443154611) (lf 14430036119) (lf 8657838145)) (node (lf 14429642899) (lf 68723570860061) (lf 12987084341976450695248) (lf 3162439)) (node (lf 3825541159) (lf 113812943986823) (lf 1941613) (lf 3178869)) (node (lf 97318524510375) (lf 53331750412365) (lf 139104664576181) (lf 131951865233436))) (node (node (lf 5033287691) (lf 101717107957911) (lf 136904298930389) (lf 3162391)) (node (lf 12550627475) (lf 139100906021021) (lf 1612345848116297798) (lf 3539287)) (node (lf 32438747504683) (lf 14564270279) (lf 139104396091565) (lf 3416479)) (node (lf 62125695639569) (lf 123709085573321) (lf 1761463) (lf 102266795671606))) (node (node (lf 9961593089371192508422) (lf 106115288719541) (lf 8389402717) (lf 3326251)) (node (lf 1581201) (lf 4228309039) (lf 66527500755017) (lf 3162467)) (node (lf 129205167055019) (lf 129206509478091) (lf 132507057856689) (lf 113259361976336)) (node (lf 132503030800529) (lf 63227623530515) (lf 136905641238745) (lf 133053390143546))) (node (node (lf 12013723795) (lf 11584834533905444192282) (lf 1135030266232471708) (lf 3522875)) (node (lf 56628540137479) (lf 630857) (lf 1117024664621220008) (lf 3539307)) (node (lf 11879686315) (lf 15906513101) (lf 1666395090623021106) (lf 1835104)) (node (lf 102816619602099) (lf 16443416787) (lf 139104060407996) (lf 131955220676686)))) (node (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 9002857885867424759956) (lf 66526426882133) (lf 3260675)) (node (lf 963870385950048390) (lf 68723839311901) (lf 15101272273) (lf 3342667)) (node (lf 7046897705) (lf 127007486173319) (lf 68726792478765) (lf 3342709)) (node (lf 11812593830) (lf 53331750412305) (lf 139104664330421) (lf 100067235512366))) (node (node (lf 11476885643) (lf 12282388647) (lf 1117012018962530504) (lf 3522845)) (node (lf 51131384569883) (lf 139101174472877) (lf 15638257891) (lf 3440987)) (node (lf 58827831894059) (lf 15638077641) (lf 1135037413930401964) (lf 3383707)) (node (lf 132503030849709) (lf 123709085573265) (lf 66528305946681) (lf 126456051843126))) (node (node (lf 936845489248239752) (lf 136902151184553) (lf 8389369885) (lf 3522863)) (node (lf 123158188490896) (lf 35738222010417) (lf 13282160193960348811304) (lf 3424615)) (node (lf 1053937981860438154) (lf 1679437) (lf 132506990739632) (lf 128652524994576)) (node (lf 8855301943827497287824) (lf 117661972979858) (lf 68727329366077) (lf 117660629778496))) (node (node (lf 14161436819) (lf 846779546229620890) (lf 6510338135) (lf 3375425)) (node (lf 96218610196615) (lf 1745101) (lf 1630362445917470762) (lf 3342701)) (node (lf 12685025453) (lf 43435743043599) (lf 16309313715) (lf 1982578)) (node (lf 133603213598867) (lf 16443482325) (lf 1056831) (lf 123159664394326))))) (node (node (node (node (node (lf 1204363) (lf 136353804124246) (lf 1204363) (lf 1204363)) (lf 4094074931) (lf 48934106587207) (lf 8658067553)) (node (lf 116558702747794) (lf 102816283967642) (lf 1843297) (lf 3522881)) (node (lf 127005338427527) (lf 56630687899719) (lf 130307900137643) (lf 3457393)) (node (lf 26941189349391) (lf 114912858300615) (lf 66528306159669) (lf 102265050841116))) (node (node (node (lf 109960827576454) (lf 138554169589866) (lf 109960827576454) (lf 109960827576454)) (lf 34638441930775) (lf 66526963769417) (lf 3449251)) (node (lf 3959644179) (lf 106115557187757) (lf 194621209395299) (lf 3490127)) (node (lf 12416589993) (lf 5436416071) (lf 13429788193594314162220) (lf 3449251)) (node (lf 35737416622097) (lf 53331750363153) (lf 2040023) (lf 123156980039726))) (node (node (lf 25839664226315) (lf 35737953558581) (lf 1558297154291384394) (lf 3309861)) (node (lf 12684861589) (lf 9298010295745849426076) (lf 127008828350631) (lf 3375457)) (node (lf 10994736881380184383498) (lf 1663051) (lf 62129722499121) (lf 3539327)) (node (lf 132504104607919) (lf 132505178546321) (lf 13872528070709319761976) (lf 105565599039546))) (node (node (lf 5570224147) (lf 1116998273120764072) (lf 68725987057693) (lf 3473719)) (node (lf 12081004712) (lf 11806492703664705568816) (lf 132506789404841) (lf 3309929)) (node (lf 4094009387) (lf 7315529805) (lf 64329148555347) (lf 1277980)) (node (lf 63225475784723) (lf 6241820755) (lf 139104664527069) (lf 133053792796736)))) (node (node (node (node (lf 2617368583) (lf 131956428636256) (lf 2617368583) (lf 2617368583)) (lf 7852204085) (lf 12617996333166656798742) (lf 8658034753)) (node (lf 47832446984199) (lf 35738222026781) (lf 106390194929471084095537232) (lf 3227973)) (node (lf 1035927981531652230) (lf 12027664488512367419398) (lf 129758144315562) (lf 3391859)) (node (lf 11142112670088899674126) (lf 13960339654) (lf 13724936103172250435636) (lf 123155772080156))) (node (node (node (lf 2885787659) (lf 136355683172466) (lf 2885787659) (lf 2885787659)) (lf 11437260579666835947542) (lf 123709622509769) (lf 3383707)) (node (lf 10537361547) (lf 139100906021045) (lf 16242262243) (lf 3424599)) (node (lf 15637749897) (lf 7047094345) (lf 139104127639757) (lf 3219847)) (node (lf 62125695672337) (lf 123709085573325) (lf 1990839) (lf 133052584837166))) (node (node (lf 43433863553039) (lf 66524816023605) (lf 1810525) (lf 3162411)) (node (lf 1286289) (lf 4362592303) (lf 66528037642343) (lf 3490145)) (node (lf 102815948431499) (lf 5302214667) (lf 13577380161132188794928) (lf 100065222246416)) (node (lf 132503030833297) (lf 1728595) (lf 16712016089) (lf 126456320278586))) (node (node (lf 10403094675) (lf 11584834534455804051498) (lf 139103053717661) (lf 3359035)) (node (lf 30239724199943) (lf 12953559217) (lf 1117024664621465800) (lf 3441003)) (node (lf 3288702989) (lf 14832738507) (lf 1666395641519816786) (lf 1572928)) (node (lf 63225878437907) (lf 5973385237) (lf 139104597410012) (lf 123159127523406)))) (node (node (node (node (lf 4765048839) (lf 128658296356966) (lf 4765048839) (lf 4765048839)) (lf 12685090997) (lf 972895731106496662) (lf 3162371)) (node (lf 12282159239) (lf 35738221977629) (lf 12987084341976450662480) (lf 3211591)) (node (lf 7046766631) (lf 118210990497927) (lf 68727060930667) (lf 3228021)) (node (lf 96768768688294) (lf 53331750412361) (lf 139104933028053) (lf 133051376877596))) (node (node (lf 2885902347) (lf 12416639155) (lf 136904298930377) (lf 3244315)) (node (lf 12550627467) (lf 106115557138589) (lf 1612345848116297766) (lf 3211609)) (node (lf 58827026571307) (lf 15638012103) (lf 132507057627309) (lf 3441021)) (node (lf 62126769446929) (lf 132505178595529) (lf 1117025763931635894) (lf 105565330604086))) (node (node (lf 1187857) (lf 106115288719529) (lf 6510321693) (lf 3359023)) (node (lf 1843345) (lf 11732417495893935570990) (lf 66527500754985) (lf 3342691)) (node (lf 129204361715851) (lf 129206509461643) (lf 132507057660081) (lf 117657408552976)) (node (lf 7084346957107568115856) (lf 7718232147) (lf 136905641238713) (lf 136351925076026))) (node (node (lf 14161207443) (lf 103916399648923) (lf 1135030266232406172) (lf 3277117)) (node (lf 10846928735012546469894) (lf 178126521466952) (lf 1925227) (lf 3178861)) (node (lf 12684992683) (lf 15906611405) (lf 16443662563) (lf 1884262)) (node (lf 133603213615283) (lf 14295916693) (lf 1139544861982818492) (lf 133054732320846)))) (node (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 1499191) (lf 53332287348809) (lf 3285391)) (node (lf 1269787) (lf 68723570810909) (lf 123709823844560) (lf 3359055)) (node (lf 11879653543) (lf 1035945575865450695) (lf 68727060930637) (lf 3252619)) (node (lf 11745444006) (lf 62127843434513) (lf 1135043461982863540) (lf 102266258800686))) (node (node (lf 13624369291) (lf 12282388631) (lf 1117015867454570696) (lf 3178789)) (node (lf 10478164998020038606868) (lf 139101174472861) (lf 15638257831) (lf 3473755)) (node (lf 58827026554891) (lf 14027399305) (lf 1135039063399170220) (lf 3408255)) (node (lf 106114751783081) (lf 132505178595473) (lf 66527500640313) (lf 128655075131446))) (node (node (lf 1204243) (lf 864792845495992488) (lf 68725987057749) (lf 3162419)) (node (lf 160532187676712) (lf 11806208975238779568176) (lf 13282196222757367775272) (lf 3457383)) (node (lf 1053944578930204810) (lf 5436448843) (lf 132506990543024) (lf 131951059927056)) (node (lf 8855301943827363070096) (lf 133055135768722) (lf 14020102025498824900700) (lf 123158187999296))) (node (node (lf 7748434236364146507923) (lf 103366643826858) (lf 6510338127) (lf 3408193)) (node (lf 127005338443943) (lf 14228750536) (lf 1630362445917274154) (lf 3285391)) (node (lf 15906250925) (lf 12322848423588720623686) (lf 1099011914909499570) (lf 2031736)) (node (lf 1089971177462849682) (lf 14832803989) (lf 778303) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d60d581b70f41 0x20d43a681a90ea5 0x20de19d82fe906b 0x20e61c883330719) (w 0x154241dc3010969 0x1cf436c483d906a 0x202c26788128db3 0x210639e867c907f)) (q (w 0x1c92343c62d0d0d 0x211634088438e4e 0x154439287270e09 0x21260db82e6908f) (w 0x212e16782cd0f39 0x1c94426c7270d95 0x213e2e284970e4b 0x1802428c4cf0b81))) (q (q (w 0x1cea429c62f0e76 0x180436388558e7a 0x19ba42cc49710af 0x216e363866f8e7a) (w 0x217640c83a90eb5 0x12ec36fc6290dbd 0x215642a872090bf 0x195a430c8510c02)) (q (w 0xcf427a46579082 0xe3c1b6883689eb 0x219639e870090c7 0xee417f48678e76) (w 0x1c7c37c43b38766 0x37c292864310d3 0x1494434868e90d7 0x5540cf452585ee)))) (q (q (q (w 0x21b6078818a90d3 0xb9a423c84710a1 0x115c3ca486f8352 0x21ce3a2860090e3) (w 0xe3a43ac28f0f29 0x47c08648778602 0x1e8243cc19b033e 0xb343da487b85a6)) (q (w 0x218c1c8487d8596 0x20f6267883c90c7 0x1e7a43fc13d031d 0x1dca3cfc2cf0596) (w 0x1542440c4970842 0xb9c24b85bf8b7e 0x220e33e86c70e02 0x33232fc72d0cbd))) (q (q (w 0x93411648858136 0xcdc26084f2910f 0xb8614882e09113 0xbfa00cc0190051) (w 0xa619983210762 0xc860bb817b0be1 0x37a337c66f0cf9 0x18cc445c61f0c8a)) (q (w 0x2236294855a8c67 0x142a447c71f0d1d 0xaa43ec48918a52 0xad43e342a98fd6) (w 0x22154c2a9057e 0xa0c0fc889382a6 0x1cd436448958502 0xb2c17248978e66))))) (q (q (q (q (w 0x226e36886ce9133 0x227e24a889d8d0a 0x1dd2352c7090d49 0x1a9a450c76f0c2a) (w 0x196e32d86a78da2 0x1992451c2b901cd 0x1cd433f46278c4e 0x1cf435c46658e66)) (q (w 0x19ca453c6c7114b 0x1cd433846738c56 0x19ce33986c08ce3 0x22a63e386150f99) (w 0x1cc2455c6091029 0x227c17248ad914a 0x22be0578008913f 0x1a4a040c6330101))) (q (q (w 0x18ce32482f70c4a 0x1802458c3b505fd 0x11a417f47418e82 0x18a432c48b388d6) (w 0x22de1d782fe916b 0x1aba45cc8450b89 0x1cf435548bb8e4e 0x196438487428d57)) (q (w 0x22f60c886598c02 0x1a8a32ec62d0cb9 0x1aac36348bf9176 0x230e39a87329183) (w 0x1eec3ef824d1025 0x18ac3678494918b 0xa940df80e68c57 0x23260dc80e6918f)))) (q (q (q (w 0x19140f9861f0cc1 0x187e34582f683e7 0x1922322c241033d 0x1a4c312c0df0c4a) (w 0x2322324c2f7041a 0x190406f48c9837e 0x232e15582808c83 0x22466c89d05c9)) (q (w 0x234605b88cf816a 0x332469c1550331 0xb543d048d5816e 0x1f7c16687ba8f43) (w 0x23660e382f291af 0x1dea46dc5b10eed 0x225c24c48dd838e 0x23860fc800891bf))) (q (q (w 0x1daa254c4a90a19 0x11f424a48e38b52 0x239e39e869e91cb 0x23ae1c188e98d8e) (w 0x1ab435dc7350d75 0x127a477c44911db 0x13a445982ff0782 0x183c40348f18b2e)) (q (w 0x182c30987e891e7 0x182c308881291eb 0x1f7c30687e891ef 0x1854307881291f3) (w 0x1b7c35848f991f2 0x23f620788fb8972 0x222247fc40f0ee5 0x4140cf4889824a)))))) (q (q (q (q (q (w 0x240e1eb881a9203 0x2416148828f0f35 0x180417288410e75 0x1e42420c29d0e77) (w 0x1f9a483c7cf051e 0xa74413490987ae 0x133c25c490b8f26 0x243e251880c921b)) (q (w 0x1582488c1530335 0xcf427940298052 0x672489c55f0aba 0x1d1248ac0fb037e) (w 0x183441547458da2 0x9fa47bc8f7101e 0x158248bc2a503ea 0xf3248cc33b0682))) (q (q (w 0xe3c1c8833b06da 0x247631487069237 0x247e3d284210f61 0x24863c7845d1029) (w 0xf32491c3750a7d 0x1baa492c2fb05fa 0x24a639089278e7a 0x982495c31d071d)) (q (w 0x98a130c26501c6 0xb9a132c0e101ca 0x1e40ff492d834e 0x1c42497c27f0506) (w 0xdb41ad49318e4e 0x1baa499c38f0722 0x1cf438646eb90ca 0x24d628a855c8e7b)))) (q (q (q (w 0x15842ae83750a79 0x24e62798560926f 0x244c29e82f906ea 0x24f60fc82809277) (w 0x8a49fc12703ad 0x199417149418636 0xc6c1c846658bc6 0x251639085c69287)) (q (w 0x1bae2a786eb09fd 0x251e04c80950011 0x252610882170501 0x66a391c8c30e45) (w 0x5d4073494b8292 0x253e33e82e2929b 0x5724a8c12701cd 0x254e140828702ee))) (q (q (w 0x18fc4aac72d0c2d 0x4fc4abc0df0002 0x16142e24959826e 0x257639a870e92b7) (w 0x1c36317870d0ae1 0x1c3e38787350db5 0x257e40e85b1100d 0x257c2d285a70ffd)) (q (w 0x25862d3877292bf 0x258e412824d0fc5 0x25962d185a71009 0x259441785ad100d) (w 0x259e2da876a92cb 0x195e0c7865705c9 0x24b4c1e10485 0xc8a30bc6190c2e))))) (q (q (q (q (w 0x24c00446198666 0xbca4b6c09712d7 0x5840ae82a702ea 0x1c0e461870282c3) (w 0x15ca4b7c01f071d 0x18641c649718b06 0x57a4b9c3910c33 0x804121497582ea)) (q (w 0x67c4ba819c92ef 0x25e6126877e92eb 0xaa337c66f04e5 0x4260848941067e) (w 0x38c0e982c705e5 0x84c0ff42c781c2 0x250623d8774867f 0x19d24bdc3b705fd))) (q (q (w 0x160c2f1462d8c5a 0x1fb42d387f88ceb 0x25fe04a80cc92fb 0x12ea4c0c08b0199) (w 0xfc289498381e2 0x9341734985807a 0x262639285c6930f 0x262e1d481ab0aa1)) (q (w 0x14324c6c4cf0b8d 0x219434f498f8a52 0x18a631486828d3f 0x66a341c0210339) (w 0xabc073486582aa 0x18a631487069323 0x1c1e2c082890be5 0x3724c9c5290bdd)))) (q (q (q (w 0x16a440949958162 0x16d43b949978f76 0x16942d184ac9333 0x26762d984ac9337) (w 0xfec2d0499f8b5e 0x268e15980e69343 0x21420149a5855e 0x26a638486f0934f)) (q (w 0x26ae2fa821b0bdd 0x26b60bd817f0335 0x26be0bb817d0335 0x4324d8c11f0335) (w 0x66c0cf811f003a 0x17bc10d85a09367 0x7ac13849b58bea 0x1bb639a86ec936f))) (q (q (w 0x95c17949b98cc6 0x26f61db838e9377 0x14ea4dfc21503fd 0x128c4b249c18aae) (w 0x1c9c377496592be 0x1c462b784fb0e22 0x156a4e1c62d04dd 0x145427d49c589ca)) (q (w 0x27261fe85f4938f 0x1fea34dc72d0d35 0xeec24f49cb8b06 0x17fc2fd8848939b) (w 0x273e15585f29093 0xce619c83370261 0x27463d681a70ebd 0x27424e9c1830352))))))) (q (q (q (q (q (q (w 0x17ec4c649d1906a 0x275628b85e4931b 0x153a4ebc01d0199 0x1c9c36e49d98a2e) (w 0x1c9e14a87888dbb 0x13ca4edc0e503bd 0x27762ad855f0256 0x277e215842f05fd)) (q (w 0x76a4f0c43705fd 0x1f8a0edc1dd01c2 0x67a0eec7e10946 0x26a427f49e382ae) (w 0x17cc0c0853a93cb 0xed445b49e78bde 0x27a62418770916f 0x18be31787310bc9))) (q (q (w 0xbdc00089550d15 0x25561e282fe8d17 0x27ae3b884850ee5 0xa0a4f6c1fb050d) (w 0x18cc06f49ef854e 0x27c61fd85ee8c67 0xc8a4f9c4810ee5 0x3c43bb43398672)) (q (w 0x181c30a87ea93eb 0x2336466849293ef 0x11d623a82fd08ed 0x1c2a23bc3a9092d) (w 0x48407349f98da2 0x7ce0f980de93f7 0x1712263c4c70959 0x160c42ac60110aa)))) (q (q (q (w 0x215e42b849293fb 0x111c4ffc6bb0e7d 0x181c22a8a018c02 0x16c42564a0388f6) (w 0xd3c3454a058b5a 0x6042f743498692 0x182414e82e2869f 0x183c45c82e2940f)) (q (w 0x140413685749173 0x111c31786b89413 0x1ae60e9855c8c5f 0x1582505c51709f5) (w 0x230424b4a0d89c6 0x223c3544a0f881e 0x15821d5c3ab05ee 0x2782447c1a1099a))) (q (q (w 0xf044aa49e1886a 0x1bc438486be92ab 0x1bc61a68501088e 0x1c2610a821b04fd) (w 0x67a508c4550895 0xfc1c649b19362 0x112445384929427 0x188c33d869c942b)) (q (w 0x142a50bc00106a6 0x1b3a50cc3550a5e 0x1adc21446cf93f2 0x10a617b868d0e5e) (w 0x1ade24b88e906fd 0x124a4fcc25d01cd 0x152a357c6af109a 0xe5c24b484d8736))))) (q (q (q (q (w 0x18043a286b29437 0x287639f86008e8b 0x215a50fc17b02b5 0xad43c14a2188ce) (w 0x288e22a84570f66 0x1cfa512c45510ad 0x1cce30087330e6a 0x1a4c17b473f8bbe)) (q (w 0x289e08080e68d27 0x1aca514c7310bc1 0x18b43a346b38da2 0x9d630082751457) (w 0x1d1c335c6890cd5 0x9c2516c601045e 0x7c1c84a2f852a 0xeec1c64a31819a))) (q (q (w 0x28d6218849e9467 0x163251bc8a70929 0x219c3004a39841e 0x28ee26784b490cf) (w 0x28f636588bb0819 0xe32347c68f05ed 0x16442f74a3f868e 0x290e1aa838c9483)) (q (w 0x123a522c2ff116e 0xbda523c40f1182 0x5c429246918d22 0x292639285c08a4b) (w 0x1382525c71b0b15 0x45e25a84bb022e 0x29361c088e90929 0x1b02475c8eb092d)))) (q (q (q (w 0x28ac30046c18da2 0x293e26684b49457 0x1434285804106b1 0x28ae515827094a3) (w 0x164c529c4690bdd 0x18044ff844894ab 0x295e45985ee93ff 0x2252cc30906fd)) (q (w 0x138c2ad4a5b80ea 0x66091801894bb 0x2142091c2d913a1 0x11ec50848518c16) (w 0xb8616582e093a3 0x11da443c2cd110d 0x11ec44044778c22 0x283e23e8a0e9103))) (q (q (w 0x1ada466c6151199 0x11ec51246b788fe 0x289623e8a469423 0x210250ac47b1429) (w 0x183c44148418c12 0x188631080009107 0x2311c6230001 0x1874000461b8c36)) (q (w 0x187631f80de8003 0x37a31fc64301bd 0x19e416b40df8c8e 0xbde34682f685af) (w 0x1802321c7470c01 0x1cd431c46018e86 0x18ee368863a8c73 0x1b5231ec6890c79)))))) (q (q (q (q (q (w 0x1cb434a46478e5a 0x18c639686308cf3 0x192a31ac72d0c69 0x1cb4327464b8e5a) (w 0xb5e39682d68c9f 0xbda320c72f0c81 0x1c7c38b42f78e5e 0x186e38f861a8d13)) (q (w 0x1a3a31fc71f0c7d 0x1bfc372468d8e3e 0x637f80008d1f 0x1a42310c6c50c41) (w 0x19ec32a46918d8a 0x188e33d86228cab 0xb8233dc3751381 0x183444042e18c12))) (q (q (w 0x1b16305883c8d2b 0x1a42368c6071421 0xe2236ac423083a 0x8400446e58602) (w 0x1c5e1a68a588dff 0x24e238fc6bb0d41 0x1cb629e817f01c2 0xb8a397c0a5145d)) (q (w 0xddc2af4735851e 0x135426b86328e87 0x20f601e815c8e8f 0x153a440c8530cf9) (w 0x74c073493990ce 0x284629989dc9383 0x156c2b0817f0a79 0x291e0588280945f)))) (q (q (q (w 0x2252cc29b0c49 0x22b42254a5f816e 0xa5422e80a50bca 0xc2c181868a94c3) (w 0xc2e35d8a1c8607 0x171a531c88105cd 0x68426682e7108a 0x2e2532c55f0ab6)) (q (w 0x4e43194a67800a 0x29ae15585f494d3 0x1a8a49cc5171271 0xe0a351c56f1262) (w 0xd22536c04d061a 0x1c7c2234a6f87b6 0x29c646186da8e3f 0x27e2539c8ad0891))) (q (q (w 0x29cc2f149f984b6 0xba2539c295014a 0xe3a53ac7390d0e 0xd6c53bc0030646) (w 0x112253dc38d14f3 0x29f62f1872f0ad6 0x29fe2a5869f06fd 0x1b9a540c5150a15)) (q (w 0x14a452846e78d22 0x1bee34886fa9507 0x1b8e32086e309b9 0x102c27d89a90d61) (w 0xf5c1a683090946 0x21444948a0a950b 0x29ca494c5830946 0x147c3194a7388ba))))) (q (q (q (q (w 0x85c073451f8a42 0x279e2cb89e68a43 0x29f622e80a514f9 0x18a617386290aa1) (w 0x1af210dc21b0be9 0x13342ad4a879262 0x2a2e1b7850a9513 0xbfa500c34d1401)) (q (w 0x17d4238c46f08e2 0x2a3e0be85f4951b 0x27c2548c6250df9 0x2a4e4da89f187f2) (w 0x148a54ac5170bbd 0x16c44ee45238df2 0xcdc199855a952f 0x157c19e855c8667))) (q (q (w 0x170451c85c69533 0xd941b0837e9473 0xd400686229537 0x149254ec38306fe) (w 0x133c2a5855106d6 0xdac1b084fa8a4b 0x2a7e31286e886c3 0x2a862f188970925)) (q (w 0x57254ac5831529 0xa0a551c2870566 0x28f42494aa58556 0x2a9e54484b4947b) (w 0xa0a554c3930ab5 0x2ab61438aab867e 0x2abe19d83411119 0xa0a558c67d05cd)))) (q (q (q (w 0x2262559c1590166 0x102a55ac2911102 0x13942564ab78612 0x2ae6294888d14a2) (w 0x2aee42a870705c5 0x59431f86510289 0x18ae315887282cb 0x1792328c25905e5)) (q (w 0xa5424a8897912e 0x14cc2f74abd88ce 0x2b06295850a957f 0xbfa561c4e905fd) (w 0x20da219c433085a 0x156a41bc3f906e6 0xa441714ac58a56 0x2b261488898958f))) (q (q (w 0x2b2e29882b30be9 0x2b362cc82af0be5 0x2b3e30e864f0285 0x2b463a089310add) (w 0x17d249ec93d0011 0x16640734ad38586 0x2b5e0ba81d695ab 0x29ba56cc9551119)) (q (w 0x7d40734a6f87a6 0x2b761c9856095b7 0x2b1255bc3d7156d 0x1d1455b4ac592aa) (w 0x2b7e0e785628e8b 0x10e2570c5150be1 0x17c221cc2f905fa 0x14cc5204ae38a6a)))))))) (q (q (q (q (q (q (q (w 0xa9c1794ae585fe 0x2ba61a386e495cf 0x111a53ec29514f9 0x1aac452840b15d2) (w 0x2bb61aa82fe95d7 0x285c34c82f50621 0x5401c80630c46 0x103420584470892)) (q (w 0x1a6625184b485eb 0x2bbe30f869b06a5 0x15bc2ba82090b1d 0x2bce2cb82fe95e3) (w 0xbfa57ac5310be1 0xea424a49e793ce 0x2bbe01c8aee95ef 0xc4257cc6cf0a9d))) (q (q (w 0xc46206840b002a 0x2bee17f852f1369 0x2b0217ac3d705e9 0x1c942494ac186aa) (w 0x5c34b830e8e4b 0x1a5a57ec4b705ee 0xaf4451469785ee 0x2bfe17d84729147)) (q (w 0x2c060d681b30c49 0x3b626b80ed096d 0x292a26bc3d715d5 0xdc42ad4a4b8d22) (w 0x25ee1d8897a95d7 0x14a455789f105fd 0x1cb61b8872c955f 0x28ba581c9dd071a)))) (q (q (q (w 0x1cb44ee4b0595d6 0x2c1e27386b88e5b 0x1b1c35588a505e9 0x19840f842f58926) (w 0x2c26348871a8cc3 0x1402585c421092d 0x2b403f4b0d8282 0x2926524849680ff)) (q (w 0x26d2587c6b30e25 0x14ea588c2fd0a66 0x15241734b1385fa 0x210c33e84970b8e) (w 0x21cc3a088531136 0x11dc3678550962b 0xc541c74b178752 0x2c6e1eb840c9633))) (q (q (w 0x154258ec3d70815 0x160c45c4b1f899e 0x111c47684109643 0x2c9633982729647) (w 0xe3a57dc8b315f5 0x1c7c38b4b27866a 0x1a9c379471f869a 0x2cae31682729653)) (q (w 0x2cb617f83770ab5 0x1c6a597c53513f1 0x17542ad471b8c42 0x17c2598c5330bde) (w 0x225c2494b3382fe 0x39a59ac467112f 0x2be423b4b37854a 0x119c5504b398752))))) (q (q (q (q (w 0x211e26788469677 0x15c41ea822103e1 0x1b5c32f84a50ade 0x136428f86250c3a) (w 0xa8414f829509b6 0x177c2e285c110a2 0x17f42c185e3152a 0x1b2446186c70e7a)) (q (w 0x11220f8c6cb1086 0x193c0a34221814a 0x18404044d98c3a 0x4640b783ef041a) (w 0x226406080bf0892 0x1a1c31e88a505c6 0x18614786d30d8e 0x5bc1b483ef0c91))) (q (q (w 0x20606080bf0232 0xa1a05fc155050d 0x54310416f82b2 0x93c14c82e2841b) (w 0x68c0d2861c86d3 0x136e1b3852687df 0x177e0d181a501bd 0xa0c324c213050d)) (q (w 0x2a5622b8a148cbf 0xade15b82bb01cd 0x67215dc1550505 0x6f40cd4b3d8ab2) (w 0x12fe25f8b3c967f 0x17ca59ec4c90339 0xf5c4774b418426 0x3fc07348ef963a)))) (q (q (q (w 0x2d1642185c09687 0x111a35bc39d0d6d 0x102a5a3c493114e 0x9fa476c44d11da) (w 0xdc41ac4b4983ee 0xe025a5c5130a1a 0xbec21f48e991d2 0x2c2451c443b8876)) (q (w 0x7f60fe8280887f 0x17d251cc4c90219 0x2725a6c17d02fe 0x4325a7c01f082a) (w 0x3fc0cc4b51824a 0x2cde1538b3696a7 0x2d56141807904fd 0x2a9a5abc17d0abd))) (q (q (w 0x237c4ea4aa78dbe 0xedc1c448df8752 0x1c3e387856e96b3 0x2d6e07081bd1225) (w 0x20525aec65d031d 0x19bc44c4b5f9416 0x84e10982c88cdf 0x71c06e4b6182fa)) (q (w 0x434070815e96c7 0x39a5b2c97510f2 0x59c4ab4b6782f6 0x2dae0a98aac96d3) (w 0xe3418c804110f1 0xefc3ac4b6d871e 0x2dbe0d481a7101e 0xa0c14382a503fd)))))) (q (q (q (q (q (w 0x144c50f850a96e3 0x2dce18084ba943f 0x3ae07980eb12ad 0x3ce4ec86cf0931) (w 0x17cc2f8837708e5 0x2dd60f585728933 0xc3a327c64f0c39 0xdcc1e646978d2e)) (q (w 0x2de64ae857296ef 0x8b25bdc65d0315 0x7345734b7d83d6 0x2e060c0853e96ff) (w 0x2e0e00180070139 0x1782551caa30501 0x3c440547238e46 0x26f618a89bc970b))) (q (q (w 0xedc5178337071d 0x2e1e1db8322945f 0xb440f1829304dd 0xa4e29c85f483c7) (w 0x178229cc3370645 0xcd41914b898a2e 0x2e3625185709717 0x144a5c7c4e90ab5)) (q (w 0xe0a5c8c50d06e2 0xc7c0114b938612 0x2e5e1cf8550972b 0x1eda32cc6590325) (w 0x22f23d0c84b0f42 0x2e143dd484b81e2 0x2e1616a876a917b 0x2e664168a210f29)))) (q (q (q (w 0x1e025cdc29d0f1d 0x119c2494b9d88aa 0x2e86296850c973f 0x152a5d1c3a90e91) (w 0x31423c4ba58c0a 0x18444264ba7893e 0x14345c08282909b 0x270c3214b819722)) (q (w 0x112a5d4c2911387 0x17fc2fe8457146e 0x50c3108652946f 0x14542278a6a8287) (w 0x2eae2108a148ca7 0xf7a5d6c3d71429 0x1a7c1c04baf87e6 0x1a7e1cf834d13b2))) (q (q (w 0xa7422e8a7513a9 0x17c41fe85a094eb 0x2ece0a480e69763 0x1a7e2ff85fd0d3d) (w 0x2ed61a6839d146d 0x1c942e24bb7814a 0x2ee621087dc8e4b 0x17f41ce834d1499)) (q (w 0x21ec3e34a4d8bfe 0x14340c0827e90f7 0x2eee0a8899f046e 0x2ef63f083090fb9) (w 0x29ca5dfc5ab0b5a 0x85c13f4bc187ae 0x49c09081989787 0x14c45d88aca978b))))) (q (q (q (q (w 0xf5c5d54bb18566 0xacc4974bab8bfa 0xf761f983dc978f 0x25d21f9c9c90b41) (w 0x29324e4c19f029a 0x14d45ad4bc988ae 0x534298850c9797 0x5244d78282979b)) (q (w 0x2f0e1088bc2979f 0x1fd21f9c3f30b3d 0x1e6a5e8c39d0752 0x1e1a5e9c45508ae) (w 0x1f443e48751176a 0x2f5e04f80b717ab 0x2404f80b517a9 0x23443e64bd597ae))) (q (q (w 0x2f6612a80e697af 0x17fc2fe81ab1671 0x2f76169876897b7 0x21ea54ac5fd1529) (w 0x25542b0479f8f3e 0x17f41ce88ea90f7 0xb443db48eb8bfe 0x1e1a43ec87d0f8e)) (q (w 0x1daa5efc7cd08ae 0x1db42da8be185a2 0x2f96473838097c7 0xdfa5f3c5290ab9) (w 0x169c1304be9869a 0x2fac06a874897d7 0x2640664bed8b6a 0x2fae2da8bea97df)))) (q (q (q (w 0x2fbc5f8c97f0011 0x125a5f9cbe302a6 0x105c4908419073a 0x113422783cf0be6) (w 0x17f4360889b0896 0x128c3be4bf58bfe 0x1e445da880a97ef 0x2fd4379850117ee)) (q (w 0x1dc42d885ad069a 0x98c49982190ef2 0x169c0ce81210042 0x54c0998bed0b6a) (w 0x3640048be302aa 0x2d413c8beb05e2 0x54c5f9809f0196 0x3445f54be397c6))) (q (q (w 0x2a543c54be397c6 0xbc40cd4bed8fde 0x1dba5f1cbe317d6 0x2fce3b48beb859e) (w 0x296c0664bf597c6 0x2fe61a6877897ef 0x2fee2d385b504c9 0x1da25ecc25717b1)) (q (w 0x2f645f18bfd970a 0x1eea5f1cbf517f6 0x1d8a5fac7a705aa 0x207a5fdc7f9073a) (w 0x2ffe2c185870e8e 0x1d82600c5831045 0x1c92601c7650b06 0x17c2392c5ff0bfa))))))) (q (q (q (q (q (q (w 0x1abc58d4c058b22 0x301e25187bc8d5f 0x28f62ff85fd1479 0x30263a682d50e9d) (w 0x55429dc3770a75 0x9fa605c5f30be2 0x4840ce4c0d855e 0x27ee4a489fa981f)) (q (w 0x144a608c1551695 0xe7c3754c1382aa 0x1f12375c5fd069a 0x11e260ac7eb059a) (w 0x248223cc2f905f6 0x14ec2f9492197a6 0x16b41ee453b8be2 0x41c0ce43dd8afe))) (q (q (w 0x306600e819c982f 0x11ca60dc1bd01cd 0xff423883731166 0x307e0a68ba0983b) (w 0x1572610c2fd0795 0xe6c24a4c23824e 0x309e0938c0e984b 0x6a4614c4cf0a99)) (q (w 0x102c45f837e9857 0x30be15582f2985b 0x86e294821b1325 0x17d2618c4e90ac5) (w 0x157260ec5f1183a 0x1a9c1c04c3389c6 0x30d6241834d10e6 0x30de2cc82af0be1)))) (q (q (q (w 0x127a12ec25d185d 0x14a42f84c3992aa 0x30f62a985ee9877 0x112a61fc5990bdd) (w 0xf1c17f4c41869a 0x1c3e38784b49887 0x642622c13d09f9 0x113c2fa465b8cb6)) (q (w 0x312601d8044988f 0x22ae4fb88ab0fbd 0x217e251885f0c01 0x1daa48fc91f0f4d) (w 0x3643ba49f79332 0x1dbc3bf84211897 0x313616882cb13ee 0x3132627c3d70441))) (q (q (w 0x244a471c2d111c6 0x40c0114c4d8302 0x10843ba4c51812e 0x1dba62ac77f18a7) (w 0x31543b94c578596 0x29c653884b698b3 0x316e0dc82bd05e5 0x16a42da8bb90fd1)) (q (w 0x2c6c58785749773 0x4940ce4b0f87ae 0xbe45174c5d8256 0xbe41ad8838945f) (w 0x112c45388e498bf 0xe441c783470726 0x24c06648e58902 0x318e46880cc98c3))))) (q (q (q (q (w 0xa04141815314b5 0x195632a869c98cb 0xd6a34ec28f113d 0x19ea21ccb830872) (w 0x1ec5d7467b82fe 0x2ebe166876a913f 0x1dca51cc0211471 0x18245644c5398a6)) (q (w 0x276630289d89593 0x19d2633c3b7171d 0x18144ea46758c06 0x2c6e2408b1a93ab) (w 0x2ada38bc4830e2d 0xcec5934ab78906 0xda63018368964f 0x2ec2612c6111849))) (q (q (w 0x182c6154bb181ca 0x1d1624187449857 0x21825b6c00316d9 0x180c4fe48618c16) (w 0x1bc624186f093fb 0x23b2332c6090cc9 0x184459c48ed8902 0x2c8e2408b229673)) (q (w 0x195a634c6071675 0xb2c55a4657859e 0x2ea61658ba8956b 0x3ca46fc61111bd) (w 0x184c53a40f38c0a 0x30b62428c2c94eb 0x2ffa524c60d1491 0x183c5324bff8b0a)))) (q (q (q (w 0x186471806094cb 0x2c7217ac47b05e9 0x11fc6124b1d8902 0x2dae0038b6a984b) (w 0x2af2500c4831401 0xbe455c4abd8c0e 0x23be24088ee9573 0x2ad238fc4850e3d)) (q (w 0x18245d44ab58c12 0x29d60db8a749753 0x135a542c4851509 0x182c2924c6b8902) (w 0x18605280608a4b 0xe0a636c28f0e75 0x11f4184839d009e 0x13142be84ac8707))) (q (q (w 0x31c61328ae698df 0x1992639c03f06b5 0xf5c54a4665853a 0xc6618c887898eb) (w 0x39a63bc1730c65 0x2945d64c7998ba 0x12da63dc8e30bfa 0xc5334c7d8946)) (q (w 0x31fe28c863294cf 0x2d42640c26505e5 0x124a260c0210982 0x1ecc39484671136) (w 0x39c3d885350b8e 0x91412b825904aa 0x238c16985ff0bfa 0x17f459a472997c2)))))) (q (q (q (q (q (w 0x28fc27d47b18bfe 0x17f424986c7124e 0x1ea425188e30bfe 0x5c07b4b3585a6) (w 0x1bbc36e84b7096a 0x19341c6834709f6 0x128c59a846105ee 0x4442d787a90f5e)) (q (w 0x14a445185b30f56 0xbcc14487b10f66 0xe8c1d387a30e52 0x1d343d38783073a) (w 0x3445f082d111c6 0x157c28a8561099a 0xe4c16980d501b2 0x95415c82f281ef))) (q (q (w 0x14d417bc91501ce 0x1fec1ce87648c9b 0x1d2c1ce878a8e53 0x1ecc14a87b08f67) (w 0x57a59ac8e30e52 0x320e283804102f6 0x13ca642c38d0336 0x1c8c2e04c878b52)) (q (w 0x16bc40889970b06 0x2f8416888e30bfa 0xa5440a8515099a 0x321459a88150f1e) (w 0x157c28a80f70c9a 0x35406c80d10ac2 0x3de1c98be104d2 0x39c326c25505e5)))) (q (q (q (w 0x2cd623c8c388e47 0x1e7c644c15f0335 0x9040664c8b84d2 0x66c647c03d191b) (w 0x322c134879f17c2 0xe4c2af819d0a6a 0x322e07b82690f3e 0x14f402e82f90031)) (q (w 0x66c0bd815f0076 0x4146434019833a 0x2f84134879f01f6 0x128c53886748a7b) (w 0x16bc3c487e7052a 0x30e43f480d3089e 0x14f417d834109d2 0x643a9839d0fbe))) (q (q (w 0x1f6c07481050fc2 0x157c2668c85033a 0x1e7c1c98be10ac2 0x322c3f587e304d2) (w 0x312200cc0f70596 0x17417c8179019e 0x1d4c0cd84f3068a 0x22241c787db073a)) (q (w 0x6741c9810501f6 0x9a40ce879e82f3 0xc2425c434181ee 0x1cc43ee86d9068b) (w 0x1e2414a85e50b6a 0x246461c80d3089e 0x3ec3f084f305f6 0x1fac1a080e9020a))))) (q (q (q (q (w 0x145464285290fb6 0x17f40bc87df0abe 0x9a43cf839317c2 0xb2c07b84cd0032) (w 0x665f08add0b52 0x2adc25d86d7094d 0x239c35586d9153a 0x17f42478a250d8e)) (q (w 0x20c03f40f78bfe 0x1fc5e0878880ff 0x39c29487eb0b06 0x17f407d823d1226) (w 0x307c2d980930bfe 0x1f9c134879f133e 0x1f742d487e90b5e 0x6741658be10b6a))) (q (q (w 0x33203fc2690f3e 0x2f84049807f00f6 0x57c0bd891280ff 0x16a40ce819b01f6) (w 0x1c134879f0b66 0xe4203fc07f17c2 0x22041c38d170e 0x6740cd8103191e)) (q (w 0x2f84134879f00fe 0x2f84120819c80ff 0x19444894179819a 0x24540cd817b135e) (w 0x2f721a0c19d020a 0xf5c3f6417982f2 0x3642da87f717da 0x238c00485af015a)))) (q (q (q (w 0x674081807f013e 0x5e40cd803d17c2 0xc2407b8810894f 0x202229ec90307ae) (w 0x19463c687fd157a 0x202c40888bb156d 0x14f42248a150d7a 0x248402f85ff0bfa)) (q (w 0x27c47182690172 0x244c15c85150ca2 0x3a400c85ff01ce 0xbcc2d485af020a) (w 0x13dc03f8be10472 0x364134803d02be 0xd0425380d10b6a 0x2f840ce819b122a))) (q (q (w 0x665ee817900fe 0x5e64448553071d 0x20c0bc8507126d 0x66c2d485b51226) (w 0x40c0828341122a 0x39c17982b9033a 0x2f7448a834117b2 0x6603f8be10032)) (q (w 0x1fe3fd8309103d 0x5e608280fb1225 0x8e62ff85fd1675 0xd0636488c313a9) (w 0x129e4998c5f0645 0x31ea29ec04112e5 0x16a45f0465188ae 0xc041a388ec8daf))))))))) (q (q (q (q (q (q (q (q (w 0x23ec55b4889871a 0xf40cd48fb8612 0x23f62ff88fc942b 0x289620585670969) (w 0x5c4320866d04a5 0x152c2a8820f0232 0x133c41942538b8e 0xc243b8454b903e)) (q (w 0x16d458e87fc8c83 0x1b842d786b31022 0x1fbc1c783010972 0x20fc4058759073e) (w 0x41407486d711c6 0x35406c8be1033a 0x124a336c39318ae 0x12e4370889b08ae))) (q (q (w 0x1d2c267838f0602 0xe6c1d487630eaa 0x17fc2fe866d10ba 0x3a436b801911c6) (w 0x3445f0819d020a 0x19b61c98c5701aa 0x200c32885af1051 0x19b43ca880f0b6a)) (q (w 0x34406c8be10032 0xd1c30c466d98ae 0x200c22b8a3711ca 0x17f4066809f0b6a) (w 0xc2407b46198126 0x2edc22b85b51006 0x41440c80e911c6 0x18643fa80f797c2)))) (q (q (q (w 0x674082810300be 0x1d7c068879517c2 0x315c06c880f01aa 0x200a30cc66d0032) (w 0x2a5407b83d90b6a 0x2f8447187f5014a 0xc8a07bc75f101e 0xf41c88839110a)) (q (w 0x3dc0cd83d98082 0x643ca86190012 0x2f840ce81050206 0x315c06a80d101b2) (w 0x23bc40840f78cda 0x135c3cb46198ffa 0x125c51b86c70f1a 0x16bc4da89210c32))) (q (q (w 0x321417c82fb08e6 0x17f418083870646 0x1b5c47182690bfe 0x19b462b80d101b2) (w 0x16d44b98347013e 0xf640048093019a 0x67408181050336 0x23943c7461997c2)) (q (w 0x19d2472c5fd0f1a 0x204440a844b115a 0xa244728a371026 0x16bc4da82f31242) (w 0x534283847317b2 0xe3c499836d124a 0x16d44b983470c32 0x2404980cd013e))))) (q (q (q (q (w 0x642ff819b07b2 0x67408281030dae 0x35406880d917c2 0x31a200cc66d18ae) (w 0x238c2ff82950b06 0x24744218252829b 0x125c52486cd0d96 0xb2c47185ff0bfa)) (q (w 0x1ff2129c4cf05a2 0x16d43ff43d98b6a 0x18665f0819d020a 0x186412985b5100d) (w 0x3645f086d707b2 0x94e07b866d18ae 0xf664098651105d 0x1b1c36c86411219))) (q (q (w 0x1864328881a8c33 0x238c2ff85fd092e 0x18665f0810501d2 0x202c3f788fb1021) (w 0x94c1ec8619107e 0x1b5c08280e911c6 0x3dc3368be1033a 0x16bc62b80d90032)) (q (w 0x315c068876717c2 0x56a00cc2d30ed2 0x3de286850b0082 0x137a129c2eb0be1) (w 0x19443c442d3953e 0x1f742d787e7019e 0xbae1658be10b6a 0x284c02086450199)))) (q (q (q (w 0xb2c175875287b3 0xf661ec838c85d7 0x1d5c06886510e95 0x2f842d785b50ec2) (w 0xbac5ee8019038a 0x16a43f442eb8752 0x1f8407488fd099e 0x24040cf808b0fba)) (q (w 0xc0402080cd110a 0x1f6c1c7838d1426 0x1f7c06b8753073e 0xe4c5f082cb11c6) (w 0x1fba26fcbdd05d6 0x36430cc759073e 0x2f841ec84df038a 0xbac1c98bdd0032))) (q (q (w 0x137e1eb88ec87b3 0xc041a380cd013e 0xe3c1c6896d0cdb 0x36440887fd0c32) (w 0x2f7400c88e3038a 0x16d42d782eb0726 0x25da36bc3d917c2 0x35c0ef80e3024e)) (q (w 0x2408180971392 0xe3c336838c915b 0x35c3a9839f0fb6 0x1f9c3ee88ad0126) (w 0x16d41ec86d70fbe 0xb2c47182690b5e 0x15045ee801917c2 0x11ca175c2eb0726)))))) (q (q (q (q (q (w 0xf6649285f306e6 0x15442c18b450e09 0x20fc4cb8811102a 0x68416888e30bfa) (w 0x16bc2d982eb0032 0x1e42336cbe10b52 0x16cc267881b029a 0x1e620a6cbe10b5e)) (q (w 0x53441788070ca2 0x1b3448e85510a96 0x17f41ec866d092e 0x640d088e30bfe) (w 0x16bc2d982eb0a82 0x1b5e5f085b50b52 0xa5428f85890471 0x20bc3cc84d309a2))) (q (q (w 0x17c42a5814d103a 0x24742a8854f0a2a 0x17fc2fe84970d9a 0xbac00c81a111c6) (w 0x2f842d485af0b66 0x1fbc1848a24829b 0x1b6442185c109ae 0x1c04382844f0d56)) (q (w 0x1ff433685510be6 0x20fc4cb880b1022 0x17f417786d7029a 0x68416888e30bfe) (w 0x16a42d785b305d6 0x640e28be10b6a 0x2e4429f414d97ba 0x80c0a642d18a1a)))) (q (q (q (w 0x133c417414d81a2 0x3640a644d79036 0x35c24b87de829b 0x133c2a8870b1136) (w 0x5343f087e903be 0x17fc2fe80e301ca 0x640d082cb11c6 0x16a42d982eb0a82)) (q (w 0x113c627414d97c2 0x2d3416285f28a3f 0x34c3f587890a3e 0x125c42887df0b06) (w 0x1c14452889b1086 0x133c2a887010e16 0x1f843f387e90fba 0x238c13485ff0bfa))) (q (q (w 0xbac00c81a10596 0x16d42d485af0b66 0x2f7400c88c917c2 0x211c3f4414d829a) (w 0xb2c47185fd0fc2 0x16cc17580190342 0x211a162cbe10b52 0x640d088e30bfa)) (q (w 0x25c12142cb85d6 0x194440542eb8206 0x1ffc068879101b2 0x16d42d782cb1036) (w 0x16cc0a68581058a 0x194440942cb97c2 0x201c068879901b2 0x160416282cb105e))))) (q (q (q (q (w 0x16d42d485af029a 0xd5c4b9414d97c2 0x2c6c3fe42c58006 0x113228fc8110597) (w 0x160c404453f869a 0xd342804589900a 0x2be05780dc8ca3 0x315a336c5570a15)) (q (w 0x53400c8bdd11ba 0x53620983888033 0xa02209c0190ed9 0x20f414046d780e6) (w 0x1c1615280e5122e 0x26ea423c52914d5 0x14d42fa48ad83a6 0x14d41f98ae291bb))) (q (q (w 0x239648b80e691c7 0x23be41685831051 0x1e5a47dc45d0f31 0x65417948fd88ba) (w 0x2b3a486c2a5122e 0x222c33b491782ce 0xfdc1fa821c8cef 0xfde341839087eb)) (q (w 0x2bda341c4cf0b85 0x90a4bbc5ff0bfa 0x27624dac1d90202 0x66a381c9d50e06) (w 0x7d413e49bb8392 0x7c42494a25855a 0x7ee0fd827e946f 0x22524cb010d25)))) (q (q (q (w 0xfcc2f84a719832 0x5440fd8bb0952b 0x2c4c2d041fb854e 0x86455ec53b152a) (w 0x2ce0598a24959f 0x289655e817f1529 0x2bde168817f0a19 0x1cce30187330ce9)) (q (w 0x2c4e0aa81bf16a5 0xa0259dc1eb045d 0x16ac3be4b45855e 0x2e1e06c876e96a7) (w 0x1dca5dbc0d91281 0x16943bf4bc18b62 0xc4e189838e97b3 0x1d9a5eec5a713e5))) (q (q (w 0x34c2c189790cca 0x16b406c877d0ede 0x1dfc4a085ff13ee 0x113c24089f317ba) (w 0x2f7618988b28ccb 0x25044f986650f02 0x2f862d6877c8ccb 0x126c3324bed8b06)) (q (w 0x17ca332c9e91282 0x14cc1e5434f869e 0x1ee260cc55d0ac2 0xbca624c7f101e2) (w 0x30742af4c4f83a6 0x23a42484c578a66 0x332248c04f069a 0xfe423948e980ea))))))) (q (q (q (q (q (q (w 0x31ee141876c98d3 0x27842f980d118d1 0x17c429985550bb2 0x7346278ad505e6) (w 0x313e4518ad585e6 0x9c0988b65021d 0x354003800517ce 0x15742f485d91232)) (q (w 0x13ac15585a90b4a 0x9e62781d315aa 0x334087cb4f0721 0xc4b94b4f8172) (w 0x10e40664b4f969e 0x169c5a7835b007e 0x17a42d285d90b52 0xaac2b083b10aba))) (q (q (w 0x13ac0138be7057e 0x9e62781d315aa 0xafe2ec89191831 0x1d443e484570921) (w 0x25043e887870f9a 0x12461a687ee8873 0x9c15f85e90d71 0x313c27581d315aa)) (q (w 0x12742ec402781aa 0x9c2ae85610bd2 0x2b5462781d309d6 0x157215fcb2f004f) (w 0x17442e682bf04a6 0x26e41164027804e 0xb5425180f1188a 0xaac13f425383d6)))) (q (q (q (w 0xd8c1f486e6857f 0x15c4195811b09c2 0x12dc25d85010aea 0x128c09e82530316) (w 0x199c4d486df116a 0x7ac116866312ba 0x17c2129c2d501e2 0x13c3fb45d18556)) (q (w 0x1ed409e87be8cc7 0x1b9e306862a8d73 0x2df24dcc60d10b1 0xc6444ad58032) (w 0x14541a384fe965f 0x2d965bd8642969f 0x2dee3e180f11039 0x121c3e4839d0871))) (q (q (w 0x181430044398ea2 0xcc5b44b7d8032 0x28aa5b4c1910316 0x6a41724a2b8032) (w 0x313e0f482329833 0x22ae455859911f1 0x2dd228fc6b30a3d 0x20d43f24b7587ae)) (q (w 0x183c415483593a6 0x9345314c698c26 0x2c96592844a94c7 0x1a42642c0fd0339) (w 0xa6452c445f88be 0x2966580871c8d23 0x39a0a3c033028d 0x162a644c1bb0382))))) (q (q (q (q (w 0x64252cc20f14b2 0x286a0a3c18b028e 0x118c22f4a1b884e 0xb4e08e82d288bf) (w 0x12da009c01301f1 0x55c0cd40f981e2 0x322e4d484fc88c7 0x672647c4550929)) (q (w 0x316442b4c918206 0x148e31f85229927 0x18fe619817b126d 0x24d2595cb2b0c85) (w 0xcdc2ad4935899a 0x6dc5cb4c9593ba 0x179427c844a992f 0x18141d48c8e89f3))) (q (q (w 0x32660d08898991f 0x311a64dc4e717cd 0xe845244c478a2a 0x327e00c8852993b) (w 0x882650c8b7093d 0xfa42c74ca388ae 0x192e325861c994b 0x17ca4dbc019136d)) (q (w 0x2ddc1c64ca78b22 0x115c3154b779072 0xcac2704ca98032 0xbfa655c4b70976) (w 0x24662af891906ee 0x270a656c4550bc5 0x25ea4e1c019027a 0x32942ba4caf8b2e)))) (q (q (q (w 0x1c742528ca58ae2 0x129630e86250c8e 0x17ca09ac1350315 0x14a42af46478b26) (w 0x24661fc89189963 0x1ee2bf807b07b9 0x177a1eec04f0fd9 0x5fc287445f88be)) (q (w 0x14dc561457f82ea 0x310a29bc55f0ac2 0x14de29b8ac38786 0x17c2621c13d04dd) (w 0x39c659c219042e 0x32de2518574996b 0x32e62af8a991839 0x32ee22782890bf1))) (q (q (w 0x163265ec3c71389 0xfb62e185c707da 0x149a2c6ca910a4d 0x32f45464a9186c6) (w 0x28743768500951b 0xd943a34cbd8946 0x6a455a4cbf87e2 0x13b627682fe9983)) (q (w 0x1e6a661cb2714f1 0x25c23cdc7970b06 0x52449b497187ae 0x331e0d38986998b) (w 0x1254210839d0ff1 0x5dc1644cc98926 0x1da2665c281050e 0x3a40c48ccd833a)))))) (q (q (q (q (q (w 0x6c417341898342 0x19dc1514ccf8496 0x19de1d4882c8547 0x260a668c29d0f15) (w 0x5f46194cd38612 0x10843b14cd58302 0x2c2a664ccc90926 0x2c2a66bc7990f66)) (q (w 0x335c23388330e52 0xe6c3af4b0b9992 0x1d6a5e8cbd10eaa 0x18144074cd9873a) (w 0x337622a86ae99b7 0xefc27581d50ac1 0x5240dd819a99bf 0x338e4bc876a99c3))) (q (q (w 0x672672c9790edd 0x7060e08ce781f6 0x142a674c1a90e75 0x219c2a84aed95da) (w 0x1d8459c882890cf 0x3c4184885e99d7 0x69c027865699db 0x237615988dc8caf)) (q (w 0x3326664845719ad 0x69c3b1824d0e9d 0x2b7266bc2e505c6 0x13c3a94add899a) (w 0x2adc3d44cef8fb6 0x2132678c7a30f5e 0x1d92367cc250d9e 0xa74416484d88aa)))) (q (q (q (w 0x185c37b4cf38f2a 0x1194230869299eb 0x33de14b862488c3 0x33e63fe86150fb9) (w 0x196e078865b1725 0x18ac35d835f0895 0xeb267dc453143a 0x2bba1d6c68d0d52)) (q (w 0xe41a946a986be 0x292e1978a4a8073 0x2bbe30781a914c5 0x28aa674c61319d1) (w 0x18dc0554cfd83d6 0x186e03580ab8c36 0x112231bc3831039 0xd1267fc44b14de))) (q (q (w 0x10842e3434581e2 0x1fe2680c615049a 0x31b2681c7b9049a 0x11544134c6d8c2a) (w 0x29c05486209a0b 0xbfc2978aec8c43 0x2bb622b87888a5f 0x31f2683c12b1299)) (q (w 0x270455e4d0981e2 0xaf44714d0b8556 0x205c1c1875c9a1b 0x1f4c34187d68707) (w 0x4f441246838f9e 0xae429d4d0f8fae 0x181c4164d1181ca 0x4f44104d138c22))))) (q (q (q (q (w 0x3940ec4d158fa6 0x128c6224d1781c6 0xbca68dc7911a33 0xea442c41cd839a) (w 0x2c1e2948b069a3b 0x1dc468fc39d0e91 0x1d22691c4951a43 0x119c3cc4d25809e)) (q (w 0x124c22a87289a4f 0x119c3ca4d29892e 0x2e746914d2b905a 0x349e69388329a5b) (w 0x1dea697c92110ad 0x324a698c7710736 0x237c4124d339242 0x209246fc7631056))) (q (q (w 0x34ba079c82b01e6 0x31d43fb4d2f890e 0x201a3fbc7ed0f16 0x178a31bc7630c6e) (w 0x34d640488070b12 0x210c39f85430b81 0xfc421f45438e82 0x34360728d0c887f)) (q (w 0x12b469bc52901ed 0x20a269cc5b31a1a 0x216266ec82d19ba 0x115433b4d3b8736) (w 0x19de24b8493109a 0x34f641689fd1051 0x34fe3cd88510f21 0x35063ec813d104d)))) (q (q (q (w 0x2142382c1f50e09 0x1d8c42e875f1806 0x119c1a084929a87 0xd0641888230f2e) (w 0x2f96363839d17c9 0x7326a2c1590a25 0x214c4a241cd857a 0x2cce599853a928b)) (q (w 0x251257ac2bd15e9 0x8541004d47899e 0x14c41f98af49a93 0xe9421f42bd857a) (w 0x215c43087210742 0x10fe26788531372 0x262a57ac17f03b1 0x133c433498b899e))) (q (q (w 0x20844778b8c90cf 0x145c6004d4b9052 0x205c2c18b889803 0x2e2640c881f1036) (w 0x1df26a6c3a913b1 0x6ac58b4d4f8b5e 0x350c1d48d2a9aa3 0x214c390885710b2)) (q (w 0x2b9c0a88af69a57 0x354e11b827e95cf 0x34420984871a65 0x1eca6aac5b50b52) (w 0x215c42c872908ce 0x1d2c1d487949aaf 0x356e42c8a211ab3 0x34763b28d1d1059)))))))) (q (q (q (q (q (q (q (w 0x35444164d5b9ab6 0x152e416854b0eca 0xbfa6a8c58310c1 0x13c3fc4d5d8806) (w 0x198c3b04d5f8ec6 0x1abc1ee87568cc7 0x190448143dd8cc6 0x28f651e8641881e)) (q (w 0x1e344008bc90fd9 0x1aac1ee8a3d0eae 0x31ca1eec4930d8e 0x60c41a4a3d86de) (w 0x9c600c8270906b 0x9ba139c01904e5 0x6416b426f8032 0x1cbe00c872e85af))) (q (q (w 0x2e4a43fc01910fd 0x120c5f44b93890a 0x2fa63098c969793 0x3432639c47b1945) (w 0x39415e4c97804e 0x1b5e03a86d6857b 0x286a437c61310dd 0x182c614447f88fe)) (q (w 0x30a623d8c8e9437 0x333a496c2cf1259 0x182c4c54c8f859a 0x238e07288e29317) (w 0x2c92651c0b518c1 0xb3c6634b258032 0x212e16a884a998f 0x9d2577c2d515dd)))) (q (q (q (w 0x183442742758032 0x1a7630a869c909f 0x298a58bc611162d 0x645954a63859a) (w 0x11ee23d86ae9657 0x29f2242c48519d9 0x645ea46af8032 0x11f623e8b0a94fb)) (q (w 0x21ba585c0191675 0x183423f486f859e 0x2cee3038cac88ff 0x310a5eac4831881) (w 0x183c6634c418032 0x243612a890c9887 0x2c3a34ec0190d39 0x183c5314b0f8902))) (q (q (w 0x24e6302893894c7 0x121229bc1cf0a6d 0xb5432d448585aa 0x120e2418cfe8cb7) (w 0xe446ab892107b9 0xce400481590082 0xa0417782a501ce 0x16cc120823f050e)) (q (w 0x16a462c80d501a2 0x32c04584870b5e 0x35545bf8093012e 0xbb411a82808127) (w 0x24e6aa80cb0126 0x33211ac6370ff1 0x2eac3ab43398126 0x3a40c6804f0cc6))))) (q (q (q (q (w 0x1fdc099827b0486 0x12b442b8b4b046a 0x1b1c47386d30cba 0x27c24389210926) (w 0xe441a3844a831b 0x9ec121810b0042 0x6840e9818d11ca 0x24c06a85b305e6)) (q (w 0x124c36388a516fe 0x16a462c80d11242 0x27c24381830b5e 0x42e6aa8339016e) (w 0x6360048a270485 0x24c0858277054a 0xce405a80b716fe 0x2704179410b9aaa))) (q (q (w 0x9dc0c643dd96fe 0x2d4085870507ba 0x35545bf8339016e 0x3082049c0930306) (w 0x2eec073410b85f6 0xe0c0278a4c831b 0x8d439285891806 0x8d624389210fee)) (q (w 0x8d462f897b1605 0x1b1c473818d10ae 0xf8404284930806 0x2dc05a892108ea) (w 0x9542cf8339013e 0x16cc049824504ae 0x316421d80d501a2 0x121c6aa85af0b52)))) (q (q (q (w 0x337440140858b6a 0x5644b680cc8127 0x35542d784ad1702 0x23ba11ac0850b66) (w 0x237c2f185e51802 0x20ac6a588188673 0x1d8c1d480f28707 0xf761d48d4281e7)) (q (w 0x27642a884cf102d 0xe0c1eec0f307ba 0xa041c1c1a103c2 0x210c19c828905e6) (w 0x1b2c39e891d1186 0x19dc36386cd0d92 0x8d42a584871242 0x16bc2d48c590b66))) (q (q (w 0x21406880d5090e 0xe0c13f42359aaa 0x210c19c828905e6 0x1b2c39e891d1186) (w 0x152c36386cd0d92 0x16a40b08c590926 0x248405b85af01aa 0x121c0688d55046a)) (q (w 0x5862d98183010a 0x9ec00489b505e5 0x12b457382d104f2 0x2dc05a81610b66) (w 0x16bc06a82350196 0x5860c18d55010a 0x1d9c3b081f10ec5 0x1b3448e83dd0356)))))) (q (q (q (q (q (w 0x1dec2a586cb1086 0x16cc2438c591ab6 0x121c62c89210cee 0x2142d780d501a2) (w 0x95c0c6816104b2 0x16d46aa816104aa 0xa0411f80cc810b 0x342a0b0c0850556)) (q (w 0xaac3828a9502fe 0x1b1c452844a831b 0x137c3ab41f18926 0x7c60f888711672) (w 0x7c211ac4570e95 0x8c2898301068e 0x90c675800904f6 0x2a5408f81290a2a))) (q (q (w 0x31640d08d1703b2 0x766256809f090e 0x17c41b7859d08e5 0x14a442380e70a16) (w 0x16cc25681d903a6 0x2dc05a818d03f6 0x121c0c181610196 0x30bc06a80d10556)) (q (w 0x1d8a0b0c5a9010a 0x6363b087571756 0x20a44018c750f29 0x1d2c22b818c83b3) (w 0x35620c6c1d917b6 0x76642b885908ae 0x2b6c04f8535031a 0x14545b3827f0506)))) (q (q (q (w 0x95412c8a9518b2 0x34406a816104ae 0x58604282ab090e 0x27720c6cd171449) (w 0xff423982f906e6 0x10e20f8c5f50be2 0x643e587d518d6 0x7ee24988570d8e)) (q (w 0x115c3cb8d1b0f25 0x6450e86ed04b3 0x145433d81fb17be 0x6342d9848703e2) (w 0x316406a80d10306 0x58404282f3090e 0x1f4c59c8750831b 0x7c400c81d883e3))) (q (q (w 0x34e44cf80f70a2a 0xbcc0d0818d057a 0x3440b080850306 0x3de2438c5901aa) (w 0x6ac0c6c4cf162d 0x1f4c3e787d70ea2 0x7c60ec80190b66 0xe4c2af851504b1)) (q (w 0x287442c8bdf0dda 0x121c62c841310ae 0x3dc0f882ef0b66 0x34406a848718b2) (w 0x34e40f840f782c2 0x7620f8c0850306 0x238c07341fb8826 0x95c12a82ed03f6))))) (q (q (q (q (w 0x58404281f101ee 0x121c62c80d501a2 0x3de0748242810b 0x16d42d785a90109) (w 0x58628b880c810b 0x158a042c0851895 0x160c3c041f1899a 0x9660f0827c83f7)) (q (w 0xf5c11080190615 0x1e6441988fb0fae 0x205449087328673 0x2e4a1c1c8131022) (w 0x357c3fc83dd873e 0x251221cc763103a 0xb4221dcc53107e 0x2943c841818302))) (q (q (w 0x21448a876888eb 0x167607d88d28a97 0x3322cfc23b04f9 0x54c4b6824304f6) (w 0x32c2cf45e3832a 0x178c0cf810318c6 0x150a2cfc41305e2 0x203c40689390b06)) (q (w 0x167c695877d102a 0x34449080d50342 0x10ec69e454398b2 0x39c4a584131a56) (w 0x150c32682f3048a 0x35404287690a96 0x18722a1cc5901a2 0xa8414f81b505ae)))) (q (q (q (w 0x1d8c0798d5b11be 0x204c419882b0f32 0x3544908c590a86 0x21416c821f01a2) (w 0x55447240f38b66 0x1d440c687cc836b 0x63600c87d30f9e 0x316442b84551a39)) (q (w 0x203c6a8880a8543 0x63415088151022 0x10843e6418d98b2 0x6840c642d78f96) (w 0x315442c418d85e6 0x20ac3b180190752 0x6343eb8813100e 0xbcc0dc81c5036a))) (q (q (w 0x39c5dd8412831b 0x27f4408454384aa 0x36c699459f902a 0x9142a1859f0542) (w 0x3cc2a5818d18b2 0x1b4206dc0850ed2 0x1f5c40988330032 0xbc462c886501b6)) (q (w 0x2143b4854b031a 0x198206dc5b301e6 0x36406d40018002 0x108428b87b081b7) (w 0x1f643e987cd0f0e 0x3ce00c87d10f96 0x21840fd83411021 0x6345cc880e831b))))))) (q (q (q (q (q (q (w 0x214c3988b8918b2 0xa2459b82b701e6 0x214c62a87b081e7 0x349c3cc85e50e62) (w 0x145c15b88331026 0x201c419882b104a 0x8e2079c28901e6 0x1f343c384210b06)) (q (w 0x2cdc3e587d90faa 0xb420c6c2890032 0x1dd20fdc2a702aa 0x1c8469f87811442) (w 0x63462c877b10a6 0xce4417418d856e 0x7ec0c682b7100e 0x1da42d984ad01e6))) (q (q (w 0x36406d854b010a 0x39c0bd819a81b7 0x71c12a891301e7 0x2143b488ad11b2) (w 0x1fc42f418d81b6 0x63203fc827103e 0x245459b418d8b66 0x7ee0c680850ed2)) (q (w 0x204c4198d27112d 0x1cc43cd85e08473 0x104c3ba88531442 0x145411c87810a2a) (w 0x316417782891226 0x63417681fb058e 0x36e2d980d101b6 0x1fe418807f1011)))) (q (q (q (w 0x1da206dc0d901b5 0x10844044085810a 0x313449d418d902a 0x36e2d780da83f7) (w 0x8e640c81ab0eb5 0x213206dc5b501b5 0x4cc13942558752 0x197443f42a78336)) (q (w 0x95c0798a94856f 0x3ce1558c2f0c9a 0x2d1448680cb0485 0x6e40df8a2515b6) (w 0x21415580f305e2 0x6fc2ce40f381b6 0x21407982bd036a 0x2f2c39140f381b6))) (q (q (w 0x3ca0dac8ad038e 0xaac04281b50b5e 0x3440ec40f381b6 0x36406a841318b2) (w 0x2b8450d41b581e6 0x39a12bc1a105de 0x95c17982b9122a 0x327c43087010b02)) (q (w 0x1f34407880b1026 0x316406d8c5b036a 0x3cc04280d90826 0x203c21d8812836b) (w 0x3164068824503b2 0x3640da80d50826 0x108440740f381e6 0x1f5a0dac82b1006))))) (q (q (q (q (w 0x229c5ea41d985ae 0x95e0528457184a 0x2f52079c5b501e5 0x2f2c17b42bd988e) (w 0x36c0798085038e 0x119c51b40858b66 0x1f943f587e70f12 0x3ce24382a081b7)) (q (w 0x2fcc07980cf1a5d 0x3ce042848718b2 0x9f2150c08517e5 0x67c0ef823b0562) (w 0x2dc0a989111362 0x2405b80cd01ba 0x3ce0798487010a 0xb6c3c086750ef9))) (q (q (w 0x162458d84d68563 0x210c15885c50b8e 0x1b2436586ab1186 0x36c49084930d8e) (w 0x3164066808b019e 0x22c04940db890e 0x316446880cd01b6 0x328c04280f3090e)) (q (w 0x1df42c188508127 0x1c843bd87810eee 0x36e2438c5910a6 0x6406d40938126) (w 0x16d42d780930eda 0xe340bf89228127 0x55c1ab819b0a1e 0x3ce22a8aa081b7)))) (q (q (q (w 0x65a158c45708f5 0xabc11d80dd1912 0x2dc6328287056a 0xb1e243815311aa) (w 0xa841638ca30011 0xa862098093010a 0xb1e128824f18ed 0x3092168c4211331)) (q (w 0x5cc50d42d788ae 0x1a4c58086250e76 0x2184128824f07e2 0xe9442987011a8e) (w 0xb444dc88570742 0x159c205899885db 0x1f6c1c783011476 0x10fc4dc8d3b0726))) (q (q (w 0x1b7443986b310c2 0x1ddc1768bb90e82 0xa8404985db010a 0xa8657688568127) (w 0xbb63f1853f0fb5 0x1dea153c62d054d 0x2922049c77f0126 0x28ac1d283e5040a)) (q (w 0x31cc171885719f6 0x115c63680a51952 0x1b04429867d051e 0xac2102c01910e6) (w 0x9f2158c7e71302 0x11ec0f084550552 0x334020808b161e 0x30b2178c26912e6)))))) (q (q (q (q (q (w 0x1f6c5de839d069a 0xf5c3f084a305e2 0xbc606787530fba 0xaa41a384550c5d) (w 0x2acc28985150512 0xaa613481590a1a 0x1e2415482f10fc5 0x1f741eb84210562)) (q (w 0x23fa154c4ad0fce 0x1b1c1c786ab0602 0x316406e8493077e 0x121c04280cd0116) (w 0x124c4608cf08563 0xbc6243891f0f4a 0xac417882cf1925 0x26ec06e42b1890e))) (q (q (w 0x21dc58e42f182a6 0x1d1435983930f16 0xb3c21088731372 0x1e0c3c8878d0f2e) (w 0x16bc15882f788ae 0xac6042848705e2 0x11ec5878a2304b1 0x1ebc3d587a50946)) (q (w 0x2c743b942598f52 0xe4c1c783010efa 0xb3c3a089b91176 0x1040458c5904b2) (w 0x9662438973019a 0x1d34184834d0d6d 0x247c3d587a50f46 0xbc624382cf0f52)))) (q (q (q (w 0x168401d84010191 0x17cc1418281042a 0x215c694844f056a 0x39a19cc8530d8e) (w 0x26c40de80b38166 0x96448880410683 0x16bc15482b112e6 0xce212cc093010a)) (q (w 0xd0448842f185e2 0x33c12c82f102a6 0x16bc15482b118b2 0x9662438093010a) (w 0x1dcc35586410819 0x334696808b0d8e 0x9640ac82c5131e 0xac462c80cf095a))) (q (q (w 0x24c04285af0552 0x22044964259890e 0x16d412c42a9859e 0xac6368878084b3) (w 0x32da178c0410719 0x25ac066433987ae 0x1faa12cc2590683 0xb8a1f2c7e713fa)) (q (w 0x20c45ff82e702da 0x251442a867d08a6 0xf9442988570da2 0x1ddc55b877087cb) (w 0x1df458e8301071e 0x21cc4dc83930d66 0x96420987730842 0x5cc2218b2a84b3))))) (q (q (q (q (w 0x128c62285010b1a 0x1fac40f824f04a2 0x350441883e51a0a 0x1b4450e86ed0fb2) (w 0x9621f2c85708a6 0xbfa12cc5af0b6a 0x14a464a44019422 0x10ee0e18ce6881b)) (q (w 0xc9c30f86350121 0x24658d8b1d002a 0x34dc4c7817711c5 0x3cc16d87248887) (w 0x1f543ec858308aa 0x1002079c0190f8e 0x66216dc2fd0762 0x2aea07dc1c301f6))) (q (q (w 0x34da26bc8530cfa 0x39a29fc98f02ee 0x8545a04543979e 0x16265de87da8a97) (w 0x9621c4c97b0711 0x167612c80b7119e 0x1e7c3b482d107c9 0x24c2a080850b3a)) (q (w 0x3cc368807e87cb 0xfc2ce808512e6 0xf41f2819f01d2 0x1fe16885b504b2) (w 0x2407980ad1a5d 0x964042859d00fe 0x2614467407f85a2 0x1fe12c84ad00fe)))) (q (q (q (w 0x21403f80f30561 0x1b645b9407f85a2 0x29f407486c70722 0x26ec0cf84a30926) (w 0x1f3c3ea87d117be 0xfc24380190f3e 0xe3466440f3807a 0x24c3b982f71376)) (q (w 0x167405c803d007e 0x1b1c1c985b504b2 0xa84429885710b2 0x24c12c80b901e6) (w 0x96445780850b3a 0x31d43c340f385a2 0x1e5a150c0190faa 0x1dcc22b84510122))) (q (q (w 0x215c42c86b306ca 0x16d43b982a110e6 0x17c04f821f015a 0x167412c80f305a2) (w 0x39c65982428123 0x1cc21d8913032a 0x26145ad800900f2 0x244294898f0886)) (q (w 0x24c03f84ad04b2 0xfc4b940738b3a 0x1f1c68c87e680ff 0x1ca048c7e30fc2) (w 0x128c32840738b5e 0x1dfa12cc7db01e7 0x91407b42a180e6 0xac609381de81ef)))))))))) (q (q (q (q (q (q (w 0x2c82168c10312e9 0x199424f42f7853a 0x1676459849e87cb 0xf944a0459f9282) (w 0x7e60fc8aa28b43 0x27ca2e3c19b0ed1 0x10bc20045e38b6a 0xeec218862f8856)) (q (w 0x18de0aa81d68c6b 0x1da2320c23f050d 0x684666464d82aa 0x18a60db86288cc3) (w 0x207a331c35513bd 0xbde40d879105ee 0x17fc4778cf31171 0x250406c876f01a6))) (q (q (w 0x17fc6718a068cef 0x2c0c4f446b78bc6 0x1d9449487608d97 0xe3442483470eba) (w 0x19dc4c6872b0d0e 0x10642d882f70d96 0x1dbc6718665093e 0x17fc06980d701b2)) (q (w 0x16b44f485e31282 0x179428a8a9685ef 0x29d433f882b1186 0x1dbc672829d0d6e) (w 0x3643cc88fb0ec6 0x25042fd80d301ae 0x209441985e30f86 0xdc454942f785ee)))) (q (q (q (w 0x22cc2cf89df071a 0xbdc2d689e91282 0x536331814c85ef 0xbdc2d0894113d2) (w 0x2e0c06642f793e6 0x16861ad8a130b3f 0xbdc4a0842f07c9 0xcd443143e593d6)) (q (w 0xbdc17d8665093e 0x27ca17bc94107ca 0xbdc4a08665146a 0x4ac0ba863685ef) (w 0xf962af850d0ab6 0x1dea31bc9050ed9 0xbdc4a089e90776 0x1d2426786288cc7))) (q (q (w 0x338c331877f0eee 0xe4c2f185ff0bf6 0xbdc4a089e9077a 0x2edc3b742f78b62) (w 0x21e217bc9f305ee 0x169c17b45e382a6 0xa1a17bc4810ee6 0x16b43b94481867e)) (q (w 0x55457b88648bf7 0x18a667287b68bff 0x198e4138bd50ff5 0x199630186051055) (w 0x2ad233bc019158d 0x7243a946b785ee 0xbdc18546cb8ed2 0x13c5f284948617))))) (q (q (q (q (w 0x196236cc2f7073a 0x1d0a32cc2f701e2 0xddc4ee470586e6 0x15fc382437786e6) (w 0xbdc64f470586de 0x5860b0880e8e47 0x1f92392c34d1415 0x672395c8f518d2)) (q (w 0x14a454c473d8392 0x1d3617c8afe8e87 0x1f923b0c1570ed1 0x1dfa3c1c6110c2a) (w 0x1f923cdc7750c1a 0x31443b4479f90ea 0x1e9667182e68f47 0x30623d7ccd10ff5))) (q (q (w 0x3c43a747b1859e 0xd3436c47cb8eb6 0x1fde0fb8bb28fab 0x2f54018804d0c35) (w 0x239c4528381088e 0xd341ce84950d8e 0x1fdc140461b85ee 0x70c64247f78506)) (q (w 0x218e0b088149093 0x66a43ac0b117dd 0x3c43e048778342 0x336c40a48819032) (w 0xbdc3a048979a26 0x229e166876e8e83 0x31c243bc87705cd 0x22b6155853b1666)))) (q (q (q (w 0x27fa429c2f710a5 0x30744ee48af85ee 0xb543d548b98a52 0x2306275855a8f57) (w 0x125a205c2f70815 0xbdc249449785ee 0x112e17b844a8927 0x111a224c2f70891)) (q (w 0xbdc24a444785ee 0x123e17b848e892b 0x1042207c2f7081d 0xbdc226441185ee) (w 0x220e17b8882889b 0xdfa1c0c2f70701 0xbdc1c2437f85ee 0x210617b8840870b))) (q (q (w 0x233242bc2f710ad 0xbdc23b48cd85ee 0x234e17b89fc88ef 0x29fa46fc2f71459) (w 0xbdc53948e585ee 0x215617b885491df 0x2872321c2f70c85 0xbdc43948f585ee)) (q (w 0x180617b860090e7 0x9d247dc2f71539 0xbdc357427585ee 0x23fe17b8a608d5f) (w 0x2a6a482c2f714d9 0xbdc030490d85ee 0xc4617b831080c3 0x2ea242cc2f710b1)))))) (q (q (w 0xbdc110491585ee 0x217e17b885e8443 0x213a48fc2f715a1 0xbdc34e484f85ee) (w 0x18ae17b862a8d3b 0x1cfa430c2f710c1 0xbdc399473f85ee 0x248e17b8b248e67)) (w 0x494c2f714c5 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,10847144907794660253719),(12,516155),(19,139104932995265),(20,72846340956976084891861126),(28,12175328513094859710491),(48,106692426361853992661114909),(57,614087779472288341232139903070),(61,9003105606939358675099),(63,8486466158036507517062),(64,47189460052425859839010432891090083866),(65,8892366589103936454790),(66,1116998822741934174),(72,7342831510231565632045059540516911),(73,614090803521052000414520320094),(85,2139948428184489377798),(87,1008911880050311307),(89,56524034350027497285066891),(95,1058448728716075162),(109,9298240006266692165771),(111,222104838832168),(117,31131758528153741401669642),(118,13208413748962376736809),(121,13355960682153647923242),(123,824256598410469415),(124,13208337187768711438383),(125,1085468127255675049),(132,38219666114402621502978175144194867335),(133,1008923428546789520),(135,932356185755148434),(139,891425031574052344718489616454),(145,1080959577744744497),(154,91276187042908412123127846),(161,17531121683048928624328710),(163,6126025544605040431963892701560870),(166,8670983143871089344719),(176,8855491120847081283680),(178,32038452901873012317683722),(183,1058448728715903115),(188,74962293209700666021634215),(192,76171182140359338062487722),(196,3288653839),(198,9298167937122211668057),(218,9150666047630171045977),(224,100617059377297),(230,1139543209829400749),(236,9150593984536695742522),(237,1080969475564880016),(238,8634112159971199967296),(241,11585118260682304167978),(248,1085497266528452713),(249,34456525915544702910005266),(252,626468388938756412872705859722),(253,623996742093032377855321178280),(254,1094478076094660755),(258,38689795628729637213265949),(262,1823996883291488266),(265,9298023808193931870364),(269,1139543212648267957),(272,1558296054108479517),(282,702640713217318928),(284,8855473062466562695215),(297,2434173912501107104681488659439663),(298,9297807593624872656977),(299,4169446099150103339037),(300,896330855206393169521863557162),(302,9335174003719671251113),(304,136352328261814),(306,136351858475181),(311,1414163272303001642),(312,1414163272303001626),(313,1414163272302936090),(314,576493191252230170),(329,1139531665762648237),(336,74961887142613322904117342),(337,37478951172067865624117276),(339,15975673097578183352346),(340,4722789856972504424465),(344,8855301948225745158288),(347,15975362285431414972430),(349,1058449279075868826),(350,104581418295903381155864602),(351,1139516821147631786),(354,1058472370632253579),(355,299614435835041842712264810553),(357,103371422682229364935557142),(360,8633913996643820191879),(361,36271648864101102483046444),(363,1585329197751590941),(365,76473708761179823164465352),(368,11806479192865622130736),(373,828762948696924295),(374,856725236946853907216254631962),(376,114363102224523),(378,2596433187516747244206932137533518),(379,95),(385,26297235985448724523532298),(389,23287824446),(392,846849518089030855946956030024),(393,118211460325577),(396,64987400652649227045126278),(400,139104596893867),(409,132506990485703),(412,13651108587333000814642),(415,1089975025887764626),(416,100615649837190),(418,108202698242195238399959087),(420,3099408829990284967942),(423,139104597278893),(432,1630361895557636173),(436,11806479223652350410805),(443,9150670554528803823816),(447,1504246261309063238),(448,1504246261309063182),(449,5111781311527983426095468975210556),(450,1504245711217672206),(452,1085484072322023622),(469,29017319088589939268976656),(470,33853022367048455967801360),(473,116562259992721),(492,626471413208844988087312547984),(494,100949475365900790123339790),(498,596758434229898198144056254608),(502,7627107077052457967525339045756980),(503,1747432393037717551),(505,9150688575525389566132),(506,7859263338288086687922),(507,932356185352691847),(512,76473708761179823500034248),(517,1540279456911474758),(518,76473708761182573487063239),(519,1540279456911376406),(520,1540278906820018198),(521,1523775),(532,4427619445341766123592),(537,136903762043084),(540,6774938895399978805198602399047727),(541,132503433502889),(543,21270163250965454835942610633312895038),(545,626472622208528154501192302766),(547,190221686292554),(548,190221686292506),(549,190221686226970),(550,190221015138330),(559,309514329703889416103032922159),(560,1837521980522823709),(561,129204428857483),(568,139103053611165),(570,1035913683047768091),(571,1585329197751664657),(572,138553297805468),(573,38689869415704834083577878),(574,7140032177226189398194074076061783),(575,1585333595798102089),(576,73146985798218124566413458),(577,104576326562176978068389894),(578,316947410622438421332469669935),(583,12987084341976316444752),(584,1008919573410086987),(585,1585337444088905816),(586,1585337444088905808),(587,1585337444088873040),(588,9335151502765642449052),(594,61479310120983581885907971940762877992),(595,8634112172072002207878),(596,1094504467595583658),(607,1085495618804785327),(608,128106460790951),(611,133056142303399),(619,5131994362031248947700329339142200),(620,32038674276311596202786826),(621,13429788193594314203180),(623,4243147501554127912986),(630,1085495617529675945),(634,1117024664621293736),(636,63145347830456800377844449368525332506),(655,129666223386724625128554518),(656,103916265373864),(657,33853944816841031007174696),(658,61147003124512628533347499552801423432),(663,9335110971468507898056),(667,1121528812594897041),(668,1049465171377447046),(669,9335151511563211866284),(670,8486466158037581258886),(671,76473450479738993235148974),(673,842272098110210202),(677,139102986346675),(703,129206173704365),(708,8486466157489234174016),(710,37480832969660159670714408),(718,1139534415280079048),(719,117659959246987),(720,70730056590781890046812342),(735,911162559004888571988586995760),(739,11812552750),(744,1139544861982597307),(751,1819489987075645487),(753,8486344547104015343750),(765,1990742),(767,9298240006267967332527),(768,28455206974),(779,213856219643910),(780,8265069165717538734161),(781,316944992401814766604572131345),(782,213308745809960),(783,213310893555784),(784,222655064268806),(785,224851335921670),(786,224853617901608),(787,3449143),(788,1116998272918487097),(789,576514084792041534),(790,3547451),(791,626472622171585121259710243024),(792,3186959),(793,3099395317540793450536),(794,76473450457220447221768399),(795,1135009371148263485),(796,3416349),(797,3514653),(798,3547421),(799,623997044324487282614945054891),(800,842273747041992855),(801,28992077886),(802,100617059385495),(803,1139544311153205436),(804,851283146058317978),(805,162181455118376),(806,129205167022126),(807,164380478373928),(808,1630361895557521450),(809,1139516821147066461),(810,2711851),(811,38688541105998743982129169),(812,38689426536200734379425806),(813,2089320948200596116642836349575182),(814,3547439),(815,102816485294234),(816,11140472878),(817,104581381609634144050708506),(818,136355549028477),(821,3547447),(822,8892389113699277291697),(823,316932297389292601654705995802),(824,3416379),(825,2842939),(826,14020088512500852293692),(827,11806492736650255753272),(828,3187015),(829,130307833077937),(833,7626800101776549144912080545464376),(835,3547457),(836,3252597),(837,3099395317538511470598),(838,218258695880776),(839,3285353),(840,1842040971433844776),(841,224306009833544),(842,1585384724699553872),(843,25995004526041467670028294),(844,13208386729564038815814),(845,3187019),(846,29319845686888028321480733),(847,309519165923708232781210460174),(849,1508769654561849426),(850,3481935),(851,3514703),(852,32039633637626512138633243),(853,3383639),(855,940939013525417482116043071517),(857,3514711),(859,68723839295536),(860,8633913996085943459883),(861,3416411),(864,3514715),(866,911181903773496907051444265040),(869,8892195431967533416464),(871,4169450606599229636687),(872,68725987016766),(874,1824024375511933004),(875,103366643605651),(876,38689205310393034637434897),(878,3449191),(879,3481959),(881,33853797224871843798024232),(882,114363102478407),(883,4464548966684787605566),(885,279807093823584587897163300881),(886,3416427),(888,3948044635120364806186),(893,200666509836360),(895,109412615340170),(897,37783101309053563100954672),(898,1085496717645291693),(899,139102985822269),(900,134702725243050),(902,1860050425496748082),(903,35063091988392191936053318),(904,35063092006408789468790858),(907,12322906983028797079631),(909,205060126621702),(911,32342566118349514568499279),(913,27717009467),(914,13356005721448725102671),(915,7084252354570109820987),(916,9298086833846011830353),(917,136355549544577),(918,623996742093032377856596467912),(919,1414199006430904349),(921,4612231017210392854588),(922,96718788228421268221132829),(925,4722789856972907184176),(926,132502896558225),(927,4722929496601989447742),(928,28186771518),(929,1139543212648112304),(930,38689869442724232757370942),(931,36573880323514957748928556),(934,123160135016604),(944,129204093018158),(961,131954281291873),(973,16644833409),(975,8855301932278463569979),(976,105565331505215),(977,891813340661211182),(978,96723215973956399202287664),(981,1053937977430368311),(983,9298086840439994327101),(984,11806492730053185994799),(985,7600761199081552486428),(997,8486322008206566809616),(1002,38689574267799654126444561),(1019,8965964399368870363290),(1050,1080969473349263407),(1051,14832836817),(1052,13893189833),(1053,1612398074985767010),(1054,1053937981860438171),(1055,9150621011627119288416),(1056,562985691710357533),(1057,3449209),(1058,3088705),(1059,9335137998014611202235),(1060,132502896582791),(1061,38689426680315922522431502),(1062,1134986277444886544),(1063,4464634536726706651192),(1064,13872496542763753201752),(1065,27717009470),(1066,4722911482202137542712),(1067,576514084792107070),(1068,576514084523606078),(1069,2892091),(1070,8855473062466563088465),(1071,38689869460746876463071270),(1072,4464634545523806371902),(1073,9298240005718076661856),(1074,129205167063215),(1075,316949224232528776009104212016),(1076,129205167055014),(1077,37480722275684918531293224),(1078,91277699689437103546294314),(1079,1441214007528063023),(1080,1080949679992873053),(1081,28723642430),(1082,118210050629767),(1083,96720522695278442079305784),(1084,1035927981598785670),(1085,1085495068646342832),(1086,105565600006207),(1087,11142315338119512449038),(1088,8855473083357954695207),(1089,1020099166546597742856454520880),(1090,14429905050),(1091,11437526296992653131814),(1092,62871780468271943036583962),(1093,220455571390504),(1094,1139543212648366288),(1095,132505110650929),(1096,1139543212648317130),(1097,842269349062525062),(1098,6936818045462168944774),(1099,138554573062273),(1100,11806492703664571375664),(1101,3514721),(1102,2892097),(1103,133055739748507),(1104,15033958529),(1105,139101174472872),(1106,3383643),(1107,12885418039),(1108,1008911882130563130),(1109,1103505066894467201),(1110,626472622282310626644432740534),(1111,576511335341735962),(1112,1013426478418354380),(1113,139103322218696),(1114,3481903),(1115,123709286916303),(1116,76473708761182573486997692),(1117,3449175),(1118,8486511180284925698087),(1119,2810191),(1120,1121528814205796521),(1121,3416445),(1122,9150593972441799458873),(1123,7121294495597676847276),(1124,106114953126063),(1125,1139516821147631770),(1126,29319845722916825541869616),(1127,102814740201606),(1128,12550627462),(1129,4612231017210124419128),(1130,12550586507),(1131,1008911881861857343),(1132,1085473625686343855),(1133,1761382),(1134,1139543211641364653),(1135,4722645736836559159318),(1136,842273747645841542),(1137,9335169527061702738093),(1138,316946806196426601916638249030),(1139,3383631),(1140,12013748371),(1141,29319698108434588064948238),(1142,3247018815225405685786),(1143,4722929496600244346909),(1144,76473745672688418151997656),(1145,1117010363989803073),(1146,27918336062),(1147,136355549806721),(1148,136354475802753),(1149,123624987840968476690931730),(1150,1089956880120168541),(1151,4722929492201660964893),(1152,127005875364010),(1153,1089997560506671187),(1154,12322888955985366491143),(1155,8486340029205837258813),(1156,1089976668779077696),(1157,9298212941231439749181),(1158,1504253408134668358),(1159,8634085096041432768608),(1160,102816149790859),(1161,9150670557827942449320),(1162,562985691509047338),(1163,18438258805648117498970122),(1164,1085489020795486384),(1165,8855446081008020537488),(1166,3481969),(1167,4722888963654916128830),(1168,138553498763357),(1169,3394534208924291514394),(1170,1080987070167130256),(1171,3383659),(1172,66524816007216),(1173,127007553347719),(1174,11806492703664302841873),(1175,8929070911221921120426),(1176,3449203),(1177,128656753606794),(1178,132502963200105),(1179,9298244509318241452204),(1180,37783101309054662612598832),(1181,623996742093032377854448730280),(1182,6936818045460759527558),(1183,7084382987553988771984),(1185,118211393175687),(1186,38690090808160015501213752),(1187,14429642890),(1188,102816753819802),(1189,102816149790893),(1190,98967926169768),(1191,15200693613227263098936),(1192,101716906614956),(1193,8633918497494601515146),(1194,132506252378321),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1197,113643749955256794804297784),(1198,3416435),(1199,8053899350),(1200,2039894),(1201,9150639008432972570679),(1202,65977879126102),(1203,1761334),(1204,828762947891413043),(1206,12282159242),(1207,114363102060679),(1208,13651153631026661220402),(1209,1035945575932575878),(1210,1053944579131490442),(1211,12987016787981905682449),(1212,136343804387383),(1213,132505379938511),(1214,113257751429198),(1215,14429667475),(1216,1261591),(1217,13208332681418425950255),(1218,129207784136843),(1219,96718788480624496822640688),(1220,13023977843318680387640),(1221,111225640025575111036100625),(1223,1139543212648317098),(1224,1139514622124327080),(1225,1139544862318485724),(1226,1008911882197885072),(1227,123153356161078),(1229,2040035),(1230,16242204855),(1231,1859767),(1232,1117027414004408500),(1233,1139514622124392616),(1234,139100906021032),(1235,604181238061297200779339464850),(1236,3481963),(1237,139104060407989),(1238,15906234541),(1239,12685009069),(1240,11745444009),(1241,1035927981598785687),(1243,11585073225236054728730),(1244,4464548966684519170110),(1245,132502896590993),(1246,132505044328583),(1247,1103514961828012178),(1249,38689574254271261716135983),(1250,1085497268072218825),(1251,1630433364417462346),(1252,837765749569536138),(1253,9298086821201158496334),(1254,1085491220020134095),(1255,1139544860908855483),(1256,1558314197057093658),(1257,1080943079768596527),(1258,14020088508102268911676),(1259,11208441991),(1260,13577366650333239574576),(1261,8855301946026721869968),(1262,9150670557827942711496),(1263,123709622509772),(1264,136904298930380),(1265,129204361674891),(1266,1914089222441615402),(1267,76473745650166570851860680),(1270,1094477526070542490),(1271,869297544030929050),(1272,139104060383445),(1274,126447528566823),(1275,704566),(1276,136902151184556),(1277,842274846687944858),(1280,4722848418612812308542),(1281,563003285238792254),(1282,1859799),(1283,11806479192865823457309),(1284,7505387856700126030729720984199195),(1285,13356005721448725102666),(1286,1121528813870252208),(1287,38689205292383034577305622),(1288,76473708761179823231574216),(1289,114363102093451),(1290,96768768565387),(1291,32039412254177976394006534),(1292,1139539913509298381),(1293,13577348635934797389872),(1295,8670987639222433071242),(1296,38690238350587407786033181),(1300,15200693646216236204092),(1303,1135039612953682121),(1304,113813010727047),(1305,132506252337354),(1308,109413622153383),(1309,13208413754460270772294),(1310,128657693171867),(1311,13960339531),(1312,1139547611231781084),(1313,129206576603341),(1314,1058469621718966472),(1315,103366643826845),(1317,297140974715045566830726447156),(1319,1612416766616289350),(1320,1062978719843991756),(1321,1139544861982859477),(1322,1139544312227045589),(1323,1139544861982859464),(1324,297140974715081595626671513649),(1325,98416425255046),(1326,1121528814205984976),(1327,102814740267142),(1330,596758433233301074223645048888),(1331,102265051635847),(1332,264944558653512676857186967592),(1333,1139540462862344379),(1335,4243124979158011674630),(1336,792729751819272330),(1339,8486466158589753491595),(1340,579425459516329135913662243016),(1341,70730646913614396473835720),(1344,129207784521837),(1345,9335137998015013961932),(1346,34760602292582300919717967),(1347,3039579),(1348,132506990542953),(1349,1062978719844114637),(1350,76473450484245341574242449),(1351,1139540462862213293),(1352,13429788193594314154028),(1354,9335169527061367193780),(1356,132506990485680),(1359,198465338834984),(1361,76473192009122789901680778),(1362,1139516821147566234),(1363,128457260727661745998151750),(1364,132506990739537),(1365,73146911988722182323912850),(1366,8929066404872709161106),(1367,1139543212648243404),(1368,15200693613227263066160),(1371,12618090917005236035663),(1372,76473487400253687496032457),(1374,626472622208523650349258932396),(1375,1139544862318362829),(1376,1085496717980852429),(1377,132505379938449),(1378,8892389116998885998797),(1380,1441220604597854256),(1381,1139539913106481325),(1382,1139547609687875765),(1383,5132063722038993922395282962063532),(1385,1139540462862180509),(1386,11437499272096421175334),(1387,7084346957107501006992),(1388,9335137998015416770772),(1389,842273747646120104),(1390,132502963167313),(1391,8892393620597372199057),(1393,1139544862318100653),(1394,76473745663681218024734920),(1396,114363101438023),(1397,1085495067505434827),(1398,864776896872423488),(1399,4464621024277013389359),(1400,921139219441970303187357958226),(1401,1139547611365736648),(1402,8855504605810728960144),(1403,9298240006267967250602),(1404,13023977838920902246448),(1405,76473708765686172778922184),(1406,59485062437019035034756677438475403335),(1408,1842034374364004401),(1410,9298244509318241714379),(1411,9335137998015349399721),(1412,205064556347464),(1413,11437499272096421175318),(1414,13355924648406880313355),(1415,4243192538101029683222),(1416,9335169527061703000269),(1417,8671010152272834715817),(1418,2596448044912654372142095438168120),(1420,114363102470279),(1421,1540294300385599510),(1422,1540294300385599558),(1423,111225898316026437949849648),(1425,3394592767815082098710),(1427,14564319433),(1428,2974031),(1429,4722789854223926640666),(1430,8892375600151817486536),(1431,8633913992795529773191),(1432,76473745654662473696542925),(1433,9335151511563211866289),(1434,76171218979793843653255324),(1435,106115557187752),(1437,1711436585662947388),(1438,127006949114031),(1439,132502896615594),(1441,1040430481714544807),(1443,38689205319407381657567306),(1444,1094478076094881962),(1445,1058470171071824010),(1446,139102986313901),(1447,1630433370859986986),(1448,1049465169229701254),(1449,1892466),(1450,103366643761299),(1451,1085497266528559277),(1452,1085481323207401670),(1454,15975159617400802197518),(1455,896344759033901351275193958474),(1456,9298023808193931911324),(1457,8892339547163059257488),(1458,38689094494803559316799526),(1460,50179614501320403205255507223513284614),(1461,8929066404873044705419),(1462,7933036814229268979851),(1463,67707557569739948162424879),(1464,73147133372170714242826386),(1466,13651113095329600725047),(1467,8855446083207043825808),(1468,1878064824006098994),(1469,9150620988537844391975),(1470,1909594969065898043),(1473,117659959222411),(1474,12214329391),(1475,1843264),(1477,1035947225669755014),(1478,13651113095330943262770),(1479,1121528814205796553),(1480,129207784546474),(1481,12322888959833724805134),(1482,569517103203583678677785837703),(1483,111225898279992691517685777),(1485,8264843975289668640829),(1486,16912228445),(1487,106390195055573523063570461),(1488,1085496717980573866),(1489,79172421296209),(1490,13577366650333306880080),(1491,76170628643448889009602715),(1494,38689869415704834083577882),(1495,12214345791),(1496,9335169527061300076717),(1498,32342344698860637201317905),(1503,1094480267869478976),(1504,1892438),(1505,102816753819818),(1506,101716571013289),(1507,76473487157030168680571050),(1508,1504261104783188038),(1509,9335169526511208620205),(1510,1139539913509036205),(1511,102816082665626),(1512,1080977169931051089),(1513,138548934877277),(1514,1558304301116940314),(1515,1008891537675518010),(1516,1892472),(1518,9335065932723656458447),(1519,1008908581582118970),(1520,1761394),(1521,14429921343),(1523,1139543212648366256),(1524,13577312602188029632529),(1525,12885418031),(1526,118205889585269),(1527,14429667463),(1528,118207835881606),(1529,12886327359),(1530,1008906383766847551),(1531,98416626581638),(1532,15704121419),(1533,9150512881256066981969),(1534,12215238719),(1538,1139547611231781052),(1539,8486321992267675230262),(1540,819750799357239312),(1541,626471413208682846405227020459),(1542,1139513522210095274),(1543,101716638163113),(1544,8670987641421523443850),(1545,1058470170803527855),(1546,1135012671428460607),(1547,127005405601927),(1549,1085466478122492072),(1550,1139540462124204220),(1551,1085496717980590253),(1553,1085497268139139241),(1554,1585329197751697487),(1555,12416573609),(1556,1585335795895246865),(1557,111225640025577860217970735),(1559,1139516821147680944),(1560,9187564045973885362352),(1561,1121528814205984944),(1562,4722848412015541075982),(1563,1139547610761617589),(1564,1085491220020134100),(1565,1139544862318485692),(1566,9335151512112900833489),(1567,1139547610761887925),(1568,11585037196439035723823),(1569,11806461178466844139537),(1570,13355929156955920621615),(1572,8486430115490425069607),(1573,1581152),(1575,93694038682141518159069203),(1577,123159664599129),(1578,136354474958935),(1579,9335137981520594567344),(1580,136354475982937),(1582,15637799081),(1583,128656753631370),(1584,12282183827),(1585,12550586502),(1586,6936818041062713122950),(1587,1121528814205788361),(1591,15235178663),(1596,128105185665196),(1597,103365502779450),(1598,13208386729564038815782),(1599,279807396055062014500664606760),(1600,9150454358654328373421),(1601,130305752514731),(1603,1049465170437791912),(1605,1914089222441812010),(1606,12282290330),(1607,11806492703664235683857),(1608,100617126535303),(1610,9150670557827942711495),(1611,1139543762806513837),(1612,11806713414681264357435),(1613,9335137998015349260457),(1614,279803768429039432424491483185),(1616,1013430876934668495),(1617,12550856851),(1618,921139219441970303187357696050),(1619,1139547611231649980),(1620,4722803383715915849757),(1621,891425031574052344718489354278),(1623,9335174032310597722319),(1624,1139543212648169648),(1625,139104060121269),(1626,1139540460513362088),(1628,1139543212715114672),(1629,1139544861981777981),(1630,316947410622438425180424880170),(1631,299616854461565931802300153900),(1632,4612194976866689835055),(1633,579425459627036622503640924363),(1634,623994626214584604382704558251),(1637,76169411027718040785748122),(1638,11812519982),(1641,108202661326189092844003375),(1642,1121528813870096557),(1643,6490985146439458115534816769703983),(1644,8486150848334338334799),(1647,1121528812259319953),(1648,102816082665617),(1649,136351656190009),(1650,136352327213111),(1652,4169387534761620635695),(1655,7600923328665922953231),(1658,200662080110598),(1659,15089729419808250069021),(1660,1008923977161121878),(1662,38689869402176441069002778),(1664,113643491624268673533354039),(1665,9150512902143969075257),(1667,128105185681579),(1668,108203104088588605979025455),(1671,9150639005135377129515),(1672,9335151511563211907253),(1674,8855491099955487432747),(1679,79171347423311),(1680,113259362132049),(1681,106393072833234457305268316),(1682,79170139185167),(1686,106394770212921213654409310),(1688,131955220553809),(1690,7707939646129764596837884078243900),(1691,76473450479738993033724076),(1693,38689795628729638756933694),(1698,1058470170803527819),(1699,316949224232528776009641082936),(1700,1103514962096447634),(1702,111225787599529899735777297),(1703,1499250),(1705,846779546699489450),(1710,73752592536777793784578196),(1711,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2545478,get4 s2545478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2545478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a4a0c2f71371 0xbdc5be46e785ee 0x13e617b84f892d7 0x24e24c6c2f71385) (w 0xbdc660493985ee 0x1cee17b873a9333 0x32f24dac2f71951 0xbdc5b249b985ee)) (q (w 0x212e17b884a9383 0x2caa32dc2f70cb5 0xbdc69149c385ee 0x27ae17b8aee93d3) (w 0x33f24f9c2f719d1 0xbdc21f49fd85ee 0x27fe17b8d46887f 0x2e7a1c1c2f70705))) (q (q (w 0xbdc6964a1d85ee 0x251617b89449447 0x212510c2f71441 0xbdc039408585ee) (w 0xaa617b82a880e7 0x24a176c2f705d9 0xbdc69d409385ee 0x289e17b8b14944b)) (q (w 0x812433c2f710cd 0xbdc26b420585ee 0x28ae17b8b4689af 0x29e2150c2f70541) (w 0xeec2af838d06e2 0x28b62e585ee85ef 0xeec4f085cf15d5 0x28de02785c6946b)))) (q (q (q (w 0x29263b786090f01 0x1e22526c3090eed 0x168c3be4a6181a6 0x1f1c14a8c4094c7) (w 0x29b63f587e30f12 0x882539c0a51245 0x29d613986738ce6 0x104253ec5070719)) (q (w 0x96c4974a7f87ae 0x30ba549cc2f0556 0x2a4e549814913f2 0x1c0424a836b0a9d) (w 0x12521d0c3a10d8e 0x2d5a1cac39508a6 0x226c2474a978a6a 0x123e306842110e6))) (q (q (w 0x23d20b7c0b702dd 0xb3c4f94a9b9186 0x2a7609e827493e7 0x3032550c29d0f61) (w 0x5ba559c0e715b6 0x267c60888d5047e 0x2ad60818868847f 0x2aee2ba8a870899)) (q (w 0xa1a563c0730fd1 0x2d840cb4237846e 0x2f3c4d880e695a3 0x22fc55b4ae182a6) (w 0x41c63148bf9726 0x2bae0818c6295cf 0x22ba577c49b071d 0x139c2004aff87ae))))) (q (q (q (q (w 0xbe417e83c1158a 0x10062768ad88783 0x39a276c3d70899 0x17ca562c9ab152e) (w 0x184c3bd4ad9842e 0x1dfa58ac76f1607 0x33d42934b178c1e 0x2c961b783589643)) (q (w 0x1da2595c0eb0285 0x184c3ef4b3996da 0x1eda3c1c783101e 0x1f843f187e704a6) (w 0x204412987ba9683 0x2d02129c80b101a 0x17c2129c2530c2a 0x268e5248c371346))) (q (q (w 0xeec31a8bdd1399 0x16c42d388f90e56 0x183c3e346359492 0x183c4174b418fae) (w 0x2c5c3b74b458fce 0x2d1e1ad838c962f 0x11ac4588b5785e2 0x32d2458ca4908d2)) (q (w 0x25ec2cb85d9024e 0x2d6e0ba85590aae 0x2d6c5ab836f0719 0x22c652488b10f06) (w 0x14cc2ad85c9157d 0x292424f8b570f06 0x2d965ad8a4896c3 0x31740938af30bb1)))) (q (q (q (w 0x76c0ef83b5075e 0x22c45b08b650f06 0x2bce58b8a4902ea 0xebc17f846913cd) (w 0xebe5248783076a 0xf5c14780a514e9 0x1dbc30a88110f1e 0x5dc4d18c051152)) (q (w 0x165c09980e10a6a 0x14f21dac44f1492 0x29d60af853d8006 0x15745b0c4eb1345) (w 0x14f629e815c96cf 0x24441ad83f712e5 0x11c41da8a750a7a 0x18d467c83b1076e))) (q (q (w 0x2bcc1dd897b0b4a 0xed658b83af1492 0x2db640586150fc1 0x2dce29a81770bf1) (w 0x24441ad83f70105 0xed45b98a750a7a 0xec44bd85970b4a 0x2c5c31a8a49075e)) (q (w 0x14cc5a3408395e6 0x2d5a1d7c55f05e2 0xebc3c1849f08d6 0x20e5248af30106) (w 0x319c4bd8a4305fd 0xf945b28b66875f 0x142c1a38a731152 0x22cc144878f1336)))))) (q (q (q (q (q (w 0x264c2f8844f08e2 0x319c09983af0b2e 0x14a458b876f0c2a 0x20e0418a49162a) (w 0xed640686150fc5 0x2282521c1990ed1 0x2f0c4974a738776 0x168c12988a915e7)) (q (w 0x94e12285b90b52 0x2d5e2ec85531839 0x2d9627581270ac1 0x158429984e914f5) (w 0x2836658855f141a 0x14865248a970a41 0x28342aa85d70be1 0x16a451c819e8baf))) (q (q (w 0x156c29a81d7071e 0x283404185210bae 0x29cc5b28a490c6a 0x185440845d7962e) (w 0x2db427e80910946 0x24645483b5027a 0x29ee3dd86150f6d 0x1bd432e818b01e2)) (q (w 0x70c3b4813d0122 0x22a407383b516da 0x179c2f4892f093e 0x17642d485a50b32) (w 0x145429a85290aaa 0x29242d181a10bfa 0x292456285f48123 0x263c1ad836f158b)))) (q (q (q (w 0xe3425684eb14ee 0x2446338a5d0ab6 0x29cc50685d70b46 0x20c58b86351492) (w 0x48a041c76f1606 0x1f4a048c1a10336 0x18543f345d783d6 0x2c9c0414a5d9022)) (q (w 0x209430787e294e7 0x23e45b285209607 0x2d962d18a5c8a43 0x1da25b3c3bb071d) (w 0x28cc4504b73833e 0x10d43c14b7d962a 0xd5455782ff0e56 0x2df453980831492))) (q (q (w 0x2dfc16d8a7896ff 0x292447c872b0776 0x2e065be8a730c6a 0x2df45c08a350105) (w 0x22843b786130ef6 0x28d62d288f89143 0x183c3c44b819142 0x2e2605280d30f32)) (q (w 0x29242f985b30901 0xf5c5c488ec8903 0x159424087731682 0x12042d58b448903) (w 0xfc1dd838f0602 0xd6c39580070082 0xfec1fc843516fe 0x20c20c863505fa))))) (q (q (q (q (w 0x2e044508b7d068e 0x20c31a843c87f7 0x22842d283fb14e6 0xe321fdc0d70107) (w 0x14a429984331986 0x337c5248ac50b4a 0xfec47c80830f06 0x15542d38a0c8903)) (q (w 0x17cc29084810bb2 0x2b1429a80e71156 0xfec47c878319be 0x1e0a1fdca490106) (w 0x120604183bf077a 0x155445882530bb1 0x1da42a085290bda 0x39c45585a50392))) (q (q (w 0x29242408a0d039e 0x23e43c1808319be 0xd6c0ad898e84a7 0x168c53b836f095a) (w 0x94c6338c37071a 0x73c0e480e70b4a 0x12041fd8a49141a 0x23e4041878319be)) (q (w 0xbfa0adc8f90b4e 0xfe45248533164e 0x1e0c24083fb02b6 0x94c2e7855a84a7) (w 0x120447c878302b6 0x1f72041c08301ae 0x1b045ea415b91e6 0x1f6c30a87ee84a7)))) (q (q (q (w 0x2a9c35843fb8106 0xc245428ab70a2a 0xe643ac44818946 0x11341f3848b0d1a) (w 0x80c652826d17aa 0x7240de868901ce 0x4f429387690df2 0x25745e486510272)) (q (w 0x1b6c35386c10dda 0x29242ed84b50dc2 0x1e0c2a088f90b72 0x80e25183fb069a) (w 0x9b61ed81ef1575 0xe660a081391641 0x122e1398cbb17a9 0x1bd4379862d0d82))) (q (q (w 0x176c13683990ca2 0xfc42b74521869a 0xf4c37786f11262 0x185c1cc861f0ca2) (w 0xc3429080a9014e 0x29242ed8203060a 0x128c1fd87830a82 0x2bc41f887108407)) (q (w 0x13ec37789310882 0x2a40a0848a8733 0x29e053826c8283 0xf4c2268399088d) (w 0x29c311871d0d26 0x12d400b83050282 0x18b436e86c1096e 0x13ec37a86ef0de6))))))) (q (q (q (q (q (q (w 0x13342ea84eb0406 0xd74299855f0ab6 0x128c2408cf90866 0x1e0c20c8a490bb6) (w 0xfec1a688f90b72 0x2db41da88f916ca 0x29c2e7888c814f 0x29e3c188f91492)) (q (w 0x223446085d51345 0x1e0c47c8a490a52 0x156c2ea8b608283 0x2d92101c78311f2) (w 0xfec47c8419150a 0x14cc219826d99f2 0x5041da82030a2a 0x29245b680a71152))) (q (q (w 0x23e42d2878311f2 0x33bc30a8758814f 0x5061fd8083009e 0x292441b85571459) (w 0x80e05388f90f06 0x29045b688bf14b9 0x1e0c47c8a491866 0x2db2219c39307f6)) (q (w 0xed413684418b4a 0x145452483c3155e 0x2b0c2168cf90866 0x106441b820311f2) (w 0x1402136c0a70f06 0xd3409e83811652 0x22a429f83b50946 0x60c1fd87831492)))) (q (q (q (w 0x7942da8a7a8867 0x13ec2b881370b1a 0x1a84376895d0a02 0xed4251834d0702) (w 0x16042ea811117ce 0xabc15985ef01ce 0x22fc67c85f50866 0x29746198b6d095a)) (q (w 0xf2c572835d06ea 0x176c101826d0216 0x23e420c80831492 0xe4c1fd87830a82) (w 0x42e053833b106e 0x106428a8a850881 0xed42168cf907f6 0x168c52e83c3155e))) (q (q (w 0x23e43c180a71586 0x29c56189f11492 0x504088c7831492 0x30fc073410b8216) (w 0x23e452481bd0386 0x175455f41418f06 0xf2c1ba81410aba 0xcec08587690222)) (q (w 0x23e43c180a7106e 0x1274053c0831492 0x1f0c671822e8217 0x18a2088c5fd0fd2) (w 0x11ac588414199c6 0x1f0c30787b68407 0x29c4f08b1684db 0x11ac0858b308677))))) (q (q (q (q (w 0x29c58b833b1492 0x42e0418770814f 0xcee40e860f0fc1 0x2c521baca63162d) (w 0x128c35140a7814e 0x1da21e1c3d70e2e 0x12434543cb90d2 0x24141bf8381060a)) (q (w 0x113c22d849f0726 0xd3435386c117aa 0xb4595823086ff 0x240a081eb03ca) (w 0x22c04a80990222 0x17f4180830d082e 0xb613683cf014e 0xf1407388b31355))) (q (q (w 0x15742ad8bcb0386 0x12d45bd84cd0ed2 0x14540b5802d0976 0x19a4370850109f6) (w 0x1e643b1837f0de6 0x2c0c307834d12ca 0x34c06b8a830ede 0x281447c82030676)) (q (w 0x29242d385b50b62 0x159458a80a70106 0xb61ed83d307ae 0x142c541836d07c9) (w 0x4460418a490a52 0xb61eb802d0ee5 0x26a428081331559 0x1da407882310cce)))) (q (q (q (w 0x25404c800916d6 0x33413685fd0116 0xcec0888b030946 0x16d42d88a050282) (w 0x56c06b8b891682 0x27c2b28b1511f2 0x30e42f3855a8223 0x56e2cb85c912aa)) (q (w 0xb422289610221 0x1572016c37507ae 0xcb408b411182fa 0x2a1418487170d1e) (w 0x169c1cc8cf90e32 0x1a9c360844d088e 0x13ec37786f30dba 0x2c542a085db0946))) (q (q (w 0x168c52e834d0b72 0x2b1208bca4911f2 0x2a0c1b6836f1182 0x23e40418a490a16) (w 0x5f40f8870e8107 0x33e42c080e70612 0x169c2fa85ef1356 0xed4251802d1492)) (q (w 0x2db42b284ad0106 0x2c5447c8a63146a 0x33e42c083c283e3 0xe4c136c5a70bde) (w 0xed45b68a4903e2 0x159451a84ad0106 0x7c658a88f914c6 0xed45b6826d1491)))))) (q (q (q (q (q (w 0x159451a84ad0106 0x2aa458a88f914c6 0x2c5447c81f109d6 0x1234115899683e3) (w 0x24c458e84bb0aea 0x1c7c59186df1176 0x33e435f86bd0612 0x7c422785a7088e)) (q (w 0x20c1da834d0946 0x12b45b685b9005a 0x23e45318565146a 0x45c1da4083962a) (w 0x2db404185150a52 0xb458a8a49146a 0x13a42a9859c8107 0xc340188616822f))) (q (q (w 0x127c1c98bc90702 0x1a41cc844f0e2a 0x1b042ba844d088e 0x1bbc37989310d4e) (w 0xd342dc84a309f6 0x2f24181895e80d3 0x116422d849f0726 0x111c05080a3089e)) (q (w 0xd3435386c1089a 0x3572050c0d30f22 0xcfc2f4807d00e2 0x1f3c14382830b52) (w 0xe02038c09f08ea 0x113435f86a5146e 0xe4c1e2855700e2 0x34c06b849f0eb6)))) (q (q (q (w 0x241a038c5a50a66 0x49c16f825f1786 0x16a4122887b0342 0x1c423485e70bb2) (w 0x1a1437984ff0266 0xd3403487e10142 0x16e406985db0bfa 0x15942d281170a2a)) (q (w 0x2c54016808314c6 0x14a43bc8a49014e 0x294a016ca49162a 0x2a1c22440698b2e) (w 0x1c60f0809f0ae6 0x20c053815b1629 0x4444a8407d9492 0x176465985f10aba))) (q (q (w 0x2c540538a4900fa 0x13a452b407d805a 0x20c016807d11e2 0x2c5c52480a7162a) (w 0x22cc24d8ab8805b 0x20e60780e680fb 0x2b4a050c4e90ac1 0x30f42ec40a38a6a)) (q (w 0xb6016810a814f 0x1122085c8531561 0x299c066411187ae 0xe3c29c801f022f) (w 0x11c454b80e7186e 0x17242aa85ef0be2 0x169c50684e909d6 0x16a42d0838c82b7))))) (q (q (q (q (w 0x22342ad85330b4e 0x1f320adc5a502b6 0x1a1444d84950e46 0x1cd43c741f18cfa) (w 0x8ae01687df0f9a 0x18ac429894f0fbd 0x18ac5b7425f805a 0x29d4172819b0ed2)) (q (w 0x15641dd839303e2 0xb8c429867c83e3 0x13ac61185d884db 0xe4c016862a85bf) (w 0xd1c491430390fa 0x263c28580a50266 0x1f7c3c787cd03e2 0x21f425685a70606))) (q (q (w 0xb0415785a30bb2 0x16a401680e7042e 0x17ac16f82890776 0x27f440841f18bda) (w 0x1e3c3e680a50b46 0x21f4315802d0f76 0xa240f882c30566 0xe4c1dd85a9005a)) (q (w 0x2405c8a3083e3 0x1fc2cf42df86b6 0x144b943038006 0x2bcc181835b05be) (w 0x32bc2388b570b4e 0x263c2d483b1076e 0xb7e0f885a3095a 0x24ca186c5291839)))) (q (q (q (w 0x67418181211472 0x169c6578b5b16ae 0xcee1db830d0b52 0x32bc57185a70a79) (w 0x7c416f830d0676 0x32bc2f941f1876e 0x60c3d0825e85bf 0xa241c983bb048a)) (q (w 0x16a465782df014e 0x169c181425f83e2 0x155c04143038b52 0x85c2e685ef0a6a) (w 0x1da2041ccaf014e 0x7c416f808304be 0x29e1ad89728107 0xf8420180c701b9))) (q (q (w 0x168c2d380a7000a 0xc0c657899312f6 0xefc041844f05be 0x16940ad83b10776) (w 0x142c1b68a508107 0x31e0de894a814f 0x263c38281770be9 0x20c3b8415b8a6a)) (q (w 0x7c628a8c1c8107 0x1f6a12fc91d0c01 0x6dc2a742df9a06 0x42c48e85be8607) (w 0x6dc494433b8c02 0xd4c32a814486eb 0xd4e3598410828b 0x23d21bfc1a90215)))))))) (q (q (q (q (q (q (q (w 0xefc2af439996f2 0xf0e4f28600876b 0x15821e2c4550925 0x6e40cd43db89ce) (w 0x26a430043fb8292 0x18144298a28885b 0x316423b44338a2e 0x11161d484948883)) (q (w 0x1206579817b1529 0x21da0f9c06503e5 0xe6c24b448b82aa 0x126e22b844a891b) (w 0x153a24ec107033d 0x139e1d484450ca6 0x13a607285990a75 0x17c2275c1b71a99))) (q (q (w 0x2a52285c2af0e12 0x139443d45219966 0x1b8a272c8b308d2 0x3fc0ce45398236) (w 0x88e1118caa8aa7 0x7322aac6a710e5 0xd341e1426584ca 0xa0441e827e8787)) (q (w 0x16864c48a1c8b3b 0xbb22dfccc50335 0xd3422645c99212 0x179e3dc87bf07ae) (w 0x29e22f4ca9b0bc9 0x1f822f5c38d06de 0x140c1c645ed9476 0x140e4cd84ab13ba)))) (q (q (q (w 0x181620d841f0d25 0x296a311c5550e2d 0x7643480bf003a 0x54c5b585ab1365) (w 0x16ac25784ca817f 0x156462e84f48c53 0x18aa31ac5a50996 0x67a329c60708ce)) (q (w 0x126a264c8790992 0xb439d449b814a 0x23ba32ac2d9051e 0x6dc35b46678b06) (w 0x1a2600c88588cd3 0x1cfa2f4c2910bd1 0xe9c30f468b8b06 0x354c12143a78746))) (q (q (w 0x209c22e87928d1f 0x10b621685008d43 0x14063eb824d0f8d 0x2aaa1b5c36b0a45) (w 0x244a291c16f02b2 0x9d2351c0e10a6a 0x6a40c5427583d6 0x174428282be8317)) (q (w 0x16ac2bb857d0956 0x15f655780828a0b 0x162a1d7c52b075d 0xa442f485e107e2) (w 0x144a2c5c8530e62 0x22322d5c35702ae 0x21a2358ccb10256 0x1b6e0aa819b023e))))) (q (q (q (q (w 0x291a370c1a11935 0x20dc48c46e3856a 0x3ec60d81988ddf 0xce43f646f183ea) (w 0x202a379c7f30fe2 0x2c3c3fe46f5921e 0x6a44ec47059022 0x1c461848a7e8e1f)) (q (w 0xa4a38ac46b06b5 0x1542149c46b0566 0x2e343c9425f84be 0x204437a870488d7) (w 0x1c7e0a9819e8e0b 0x1cae0168beb10e5 0x18aa39fc3d70ae5 0x6a43f5478388ae))) (q (q (w 0x2e6c3ef47a1905a 0x2f4430c880e907b 0x21ee0d0810a8c33 0x143243ec29d0e95) (w 0xcbc16948a182aa 0x54c18c8b829153 0x169462a4319803e 0x2543b98323141e)) (q (w 0x22c00f83190012 0x87c06c83010bfa 0x1e0218cc2cd0ede 0x24743bc877b13b2) (w 0x17d449084950d9a 0x6840e3867b16ee 0x67c0ce886904f2 0x235405a80090042)))) (q (q (q (w 0x20e42fe8319019a 0x3541c683930722 0xb343b780d901a2 0x31941778b3c8633) (w 0x27e417948ab803e 0x22c60cd8b370292 0x104c06c83190ee9 0x24ca18cc2cd0ede)) (q (w 0x3194001801f003a 0x244453848bf8196 0x230417788be9183 0x24cc45584a6917f) (w 0x1c04a80cb003a 0xb343b788bf000a 0x1d244bb877a803b 0x1dd422588a50d8e))) (q (q (w 0xd6c1b88a6b1242 0x67443481c7147a 0xd1c166876f0042 0x152c57b48ab813e) (w 0x55413f8c6f1192 0xbbc1e6874d038e 0x554434819b038e 0x22ac1c7893306da)) (q (w 0x33446a80b50012 0x35406880d9003a 0xc6420982cd0ede 0x32c5738868803b) (w 0x7600e87708633 0xec41c484c30a05 0xbe417e8ac106aa 0xb5400e87688713)))))) (q (q (q (q (q (w 0x22dc58c8a44803b 0x140e01089328987 0x17f4455c5a90109 0x743b4876b17d6) (w 0x9f44d781de917f 0x7600e876a84fb 0x2e9a476caeb10d1 0x23be5c5832305f6)) (q (w 0x25b416281571201 0x16d425348f18136 0x77c09382ea91e7 0x6744ba814904f6) (w 0x25b40668103033e 0x23e42d988f291f3 0x26c411d827c91e7 0x230405b81530e3e))) (q (q (w 0x10f213ec00711aa 0x28f417e89cd0b52 0x23cc62f8a3306b6 0x1db406685b511da) (w 0x16d4191443d8032 0xf41c888391202 0x33421e8003007e 0x2dc0a98640807b)) (q (w 0x36401e896d0826 0x37201ec8bf003a 0x9f40de89b10166 0x25b401e891102a6) (w 0x643b688bf003a 0x1fe001807e8167 0x104a13ec55703bd 0xf405980cd132a)))) (q (q (q (w 0xf600e85fd1156 0x414178805b0339 0x10432240b39202 0x26c4b680b312e6) (w 0x16c50940b3812e 0x318c3b64105942a 0x24a21ec0190206 0x17f400c8bd70b52)) (q (w 0x1b1c452844a8c8b 0x23b429d89210926 0x99c05c8219042e 0x17f417585a918b2) (w 0x140668347013e 0x204462c84de8e3f 0x9ec38f85a90ffa 0x67c04f80b90b5e))) (q (q (w 0xd1c21e8645000a 0xc04322831b019a 0xe341c785b3019a 0x7040dd805b0392) (w 0x41406780d501ae 0x6720ddc0b3019a 0xf405981bb087a 0x763b8801d117e)) (q (w 0xe3a01ec67b1839 0x212059c39106da 0x85c13340858f36 0x85e50a87688377) (w 0x1f843ee83390fcd 0x3945e342678fc6 0x10f6210849286db 0x33226fc421092d))))) (q (q (q (q (w 0x1b5c0664645812e 0x1e6e0d48d148e3f 0xb2041c0270105 0x5445d047e781b2) (w 0x19de30486769073 0x2cfa3d8c6130f61 0xb54436414b8296 0x1116308844490db)) (q (w 0x12321e2c6070789 0x2ed400e448d8c22 0x22fe475801c9157 0x2a82039c60d00e5) (w 0x18441d046138c26 0x7e600381f88743 0x62a39ac0190e69 0x180c333418b859e))) (q (q (w 0x1bae375801c8ccf 0xdda34fc69f0039 0xb4563437785f2 0x195600c86549183) (w 0x15f22f4c0190bd1 0x181c510457d804e 0x219e305886691d7 0x335a479c0b715c1)) (q (w 0x18342d042cf859e 0x154e0e185528b43 0x289a291c0070a45 0xacc24048f98c2a) (w 0x135e30784d68903 0xb92307c3bd0719 0x1ca172c2d9005a 0x182c4ff40738b72)))) (q (q (q (w 0x196616a86589203 0x17a2345c6030d15 0x184451245e98c12 0x120607284808c13) (w 0x65a102c6150409 0x6842e3419781fa 0x241619786328c2b 0xa044e7850500f5)) (q (w 0xdc42fa45058556 0x243e052878e9213 0x2446226856d0ca1 0x1132042c0d90109) (w 0x1aec110491997f2 0x88647a83d7089e 0x1d9a042c5a90109 0xf72491c7810ca6))) (q (q (w 0x69c3a443dd8aaa 0x257e0d38758929f 0x1cfa4bbc8590f99 0x2143b7498992ba) (w 0x265e5ce8494932b 0x66a4d1c54b01cd 0x341c2ad49b195ee 0x2e4429580a70abe)) (q (w 0x203443183c29367 0x1ed244bc8970fde 0x93441545018a02 0x2a0a4f2c7c10fca) (w 0x93433b49b39366 0x27e609e865093e3 0x12e24ffc31b1265 0x3c42a4838b0602))))))) (q (q (q (q (q (q (w 0xbc22a4c39310da 0x10bc24f4a0d8776 0x264c3f54a0f93ba 0x267250ac44f08aa) (w 0x2d437f499d8aca 0x320c2ae46ff90d2 0x18d250ec8650336 0x143231ac509032a)) (q (w 0x155c31a819f098a 0xe3c25f8391143a 0xe1e1c3866c897f 0x2cb231ac8fd1061) (w 0x1f6a336c3f9106e 0x1f4a418c7e50736 0x48c39d48fd8736 0x9bc01b8164943b))) (q (q (w 0xcb4040416584e2 0xbfc29985f48103 0x10842fd453388e2 0x2896042876a9443) (w 0x196e02781ab0cb5 0x2092513c0031265 0x261e3f187bf130e 0x1f943f08b1f0fd1)) (q (w 0x31fc4124a29805a 0x153c26784d309a2 0xa0c3e844d18aa2 0x1df2269c09f014a) (w 0x5f40bf8a2d980a 0x2d3423687669463 0x28d400c8220946b 0x2d3451880d9005a)))) (q (q (q (w 0xd3428784d28443 0x134e2248447068e 0x15cc0f0827f0ed9 0x7426986bd1262) (w 0x22bc04f8c7a89a7 0xf5c042802d09a6 0x17c42c0844f02ea 0x134e0be817f169a)) (q (w 0xa0c13f83d700e1 0x113c0ba84d30f0e 0x2d342f8858108da 0xdb2038c17d02fe) (w 0x5f40bf8c0502ea 0x28c411080710eda 0x28a2038c5a70ee6 0x1f943a987db073e))) (q (q (w 0x134e1858bd48443 0x2e921c0c34d0701 0x14d44e245738a2e 0xb418585c89453) (w 0x172609e89c28617 0x2dd20e9c1d307b5 0x257433889b70e0e 0x14a452a840087b7)) (q (w 0xb8c3d889e48803 0x1b6c3b44707805a 0x18044d484fa8f63 0x28c601687e3069a) (w 0x2062181c39f0605 0x200c41488210672 0x28de0d4854e946b 0x1804498891d146a))))) (q (q (q (q (w 0x1da43b78beb0e82 0x214016894b0b66 0x9fc0f0817f0a2a 0x17d429a8acb02f6) (w 0x268424f83930566 0x16d4072834f0b52 0x153c1c9838c9297 0x99c51a860f0122)) (q (w 0x1d043008931123a 0x74042802d0b6a 0x9fc0f08a3d06f2 0x14540bd82b30506) (w 0x2a52048c94b0b66 0x39404889a18b52 0x16a45d840918566 0x2682048c0911473))) (q (q (w 0x1d224d0c2b301ca 0x24c448e82670606 0x2fcc01687410c02 0x35c3b885b5010a) (w 0x1eb45f58afe84cf 0x66413388031052 0x21401685b5047a 0x27c13f81e1089e)) (q (w 0x14540bf817b0506 0x28e44a582b31342 0x30c20ccc5b30122 0x1c423488b312aa) (w 0x252c0cc88e30a6a 0x12d2038c5af0566 0x86456c419995fa 0x216422b87b2847b)))) (q (q (q (w 0xca4349426790ae 0xfbc09a861c8607 0x313a09ac2470496 0x10dc52247ad811a) (w 0xd9c27d4435886a 0x45425b435f86be 0xbf41d74115823a 0xbfc4bd80a0875f)) (q (w 0x10de23786468143 0x191e3e884a30f9d 0x21623d9cc070f7d 0x84513494b8842) (w 0x21b24d0c19f10f2 0x284c0664a27827a 0x32c435881d69427 0x14a45458a829473))) (q (q (w 0xef41dd88349483 0x29161528b48877b 0x672523c30d1119 0x133441d417982f2) (w 0x1f9441a89d89077 0x203437a8b5e9493 0x2b6c1214a51901e 0x1e42529c10b048a)) (q (w 0x2f0a52bc81f053a 0x20e41f280e70a0e 0xc541db8b5906b6 0x1da21f2c00305f2) (w 0xf9464348399922 0x4b42d784ad010a 0x16a427843e58b66 0x4b62d9812d07ca)))))) (q (q (q (q (q (w 0x13bc18a833d071d 0x19400043158b52 0x240c2ba40018412 0x2c72104c4b51036) (w 0x102a1f2c81d0842 0x128c2b388250842 0xf9637a83e50e7e 0x20443cb84570879)) (q (w 0x82610483e5105e 0x1ffc40286991001 0x2c418081e10412 0x25c32280230486) (w 0x1acc44d86df12ba 0xbdc439860111ea 0x13cc0958125025e 0x214016801d18be))) (q (q (w 0x16a426683790b5e 0x4b400185b3062a 0x1d8c4b887648413 0x494097802285ef) (w 0x16a404b89bd09e6 0x2102097c5b3062a 0x1d5c3c68809034e 0x13b431a844a87cb)) (q (w 0xd1c1f288730d82 0x2c413d898f0a26 0x2140168645013e 0x16bc2d984ad132a) (w 0xde400e8ab50ed2 0x7c205c24307cb 0xc54104812f0042 0x42a096c12d0b66)))) (q (q (q (w 0x214016801d106a 0x4be1228379132a 0x67c0ce81490561 0x21409787690206) (w 0x8264c488f4825f 0x7c121827b0c89 0x40c0cf8ab51266 0xe32158c12f0006)) (q (w 0x14ec51e809107b2 0x2c44f982890be6 0x20ca048c5af0c8a 0x153c43385dd0b52) (w 0x295c1a3838d0726 0x2c404f89f309da 0x8242c080910c8a 0x265409187690ee6))) (q (q (w 0x214c38088730d82 0xac447a895d146a 0x16cc042802d003a 0x16bc3be83790b5e) (w 0x9fc09989c08123 0x214016824301d2 0xc00f8932862b 0xf64281824287b3)) (q (w 0x4bc001809103c2 0xc54144873a8123 0x21401681230ed2 0x19121ecc379003a) (w 0x27c276427784ee 0x13be2898283068e 0x206c4148c2b105d 0x200c615880689e3))))) (q (q (q (q (w 0x145427884ef0ffe 0x9dc322827b0a1a 0x1b044ca8769095a 0xac4429870110e6) (w 0x74042802d0b66 0x2442d483790b5e 0x24404b83d88123 0x2464ca812f0562)) (q (w 0x316443988590a3d 0xe3c1c983bb0b52 0xb400e808b003e 0x2441bc85af010a) (w 0x207426f880a825f 0xf941ad42778ffe 0xc041448391062a 0xaa458e873b048a))) (q (q (w 0x21643ac881116de 0xe4c0978003132a 0xeec43986b30762 0x214016801d0122) (w 0xc52158c3790b5e 0x9141cc828903c2 0xaa41eb85bd0e76 0x1d64408881316de)) (q (w 0x2140168379003a 0x1e640588644862b 0xc54315842108ae 0xe4c09789950562) (w 0xb400e80910776 0xac61bc85af010a 0xac440386950ff9 0xb400e88731136)))) (q (q (q (w 0xeec1c98379010a 0x102a158c5a90122 0x24fc0eb835b023e 0x15842ad817f06e2) (w 0x1da409782b1071a 0x2440968003010a 0x2140168a52825b 0x4be1bc8995003a)) (q (w 0x70c0d0819f0292 0x24cc00f8103033a 0x2440968ab50006 0x48e091810a8123) (w 0x30ac47c83a5058d 0x1dfc3bd845113e6 0x1dd442c885706ca 0x744298701132a))) (q (q (w 0x3164042802d06f2 0x16141d5412d8eee 0x30ac428830706ce 0x1dec58e81a910ce) (w 0x15c3bf87730efa 0x1c84380872b0d66 0x244096848710a6 0x74042802d0eee)) (q (w 0xeaa158c99506f2 0x6a44338c2b06ce 0x1dcc3bd8423083a 0x1ddc158877f003a) (w 0x214c3808057132a 0x2140168379003a 0x1da4048812d090e 0x35c048412d8b5e))))))))) (q (q (q (q (q (q (q (q (w 0xd9422883ac8563 0x2c7442c8857060e 0x1acc1588c590eea 0x1dcc3bb877d0e56) (w 0x2140168379003a 0x4b42a0809100ae 0x15e2d985af0ed2 0x6740d08ce1025d)) (q (w 0xc499801f0382 0x24402b810310d2 0x26643c040578b52 0x4b615487588123) (w 0x1f92097c5af0401 0x7063ef875308ee 0xb42097c12f0485 0xc2f142018006))) (q (q (w 0x18ac2a385e88563 0x1b0422542c78d6e 0xc5607189da85a3 0xb645f5833b1281) (w 0x604286433b8352 0xd3405284ec8303 0xeae44e867686e3 0x319447981530c91)) (q (w 0x1d740db87e2875b 0xf965d7876e87b3 0xa84382440b8b66 0x8ec2d4886918b2) (w 0x334143808b03c2 0xc0a980d313da 0x10762da80b10bfa 0x25b420980b10199)))) (q (q (q (w 0xf942058413083a 0xa1c11d8ad08817 0x25c0a980b7112a 0x107620585db12da) (w 0x108e20e88cf0199 0x112469a83d71045 0x19fc45288c317aa 0x6740d082e90cfa)) (q (w 0x17f412185a9048a 0x16bc2da876f003a 0xba604f88ed0206 0x1174174827b033d) (w 0x108c081876f053a 0x107406685db083a 0x102c20e88d50ece 0xba65f9841307ca))) (q (q (w 0xba4205c0851709 0xc64141441d8ed2 0x5545898b370633 0x1ddc20e82e90826) (w 0x26c452284ac8847 0x55443281c71192 0x108c25884130893 0x108e20e82e90bb6)) (q (w 0x50c223806b0895 0x1c040268049114a 0x276434f86eb02ce 0x5843ac834d0e06) (w 0x10740c18019101a 0x186406889210846 0x741bc80d50a82 0x12617485db01b2))))) (q (q (q (q (w 0x2ac08d829f122d 0x1794008803300d6 0x2f5422384ff0a9e 0x24744618bc90702) (w 0x1b2447388a5124e 0x17f400c86c70d9a 0x344490841d0306 0xde406a85410c32)) (q (w 0xd3417485db01b2 0x50a026c517003a 0x13fc008803300d6 0x6bc1c08bd5088e) (w 0x12447388a5124e 0x239436787010eb2 0x641a685170ae6 0x248420e81830bfa))) (q (q (w 0x3542a0861901a2 0x176c06c801d06f2 0x1de424a804d05d2 0x248421185fd0eea) (w 0x3542a0861901a2 0x176c06c801d06f2 0x186c3c9404985d2 0x314c2d0404d8e96)) (q (w 0x23643bf824517c6 0x24dc62e8b371162 0x1d9c0e3819b0292 0x108c20e87750ef6) (w 0x176c20980d101b2 0x16fa055c04905d2 0x1243bd41438bb6 0x5840e3814282c3)))) (q (q (q (w 0xba42098423083a 0x1fba055c0ab099a 0x18aa0a1c80d09a6 0x162a0b0c60708aa) (w 0x245458085690e3a 0x26a428b81e309fa 0x10cc321862d12d6 0x15320d7c0190522)) (q (w 0x24540d785691496 0x26a448e81e309fa 0xfc4321862d12d6 0xd9400c82910866) (w 0x29a20f1c5170bd2 0x92c1b281e3065e 0x247417089390a9a 0xfc4321868712d6))) (q (q (w 0x17a400c82910866 0x4cc0cd41e38a2e 0x6840d481af0ed2 0x20942a0866503c6) (w 0x91c33b41af8fae 0x19943218687035e 0x6be3eb80190a82 0x109c21287010a49)) (q (w 0x32c45478a3883c7 0x2a5c471429f8a52 0x18ec04042e19472 0x21cc475865304da) (w 0xd9c435408188ce 0x67439e8b6285d3 0xbc021814486cf 0x304139844b02d2)))))) (q (q (q (q (q (w 0xbe31c86710d76 0xc320a2c1550e11 0x1c41b641698e86 0x166c20143818292) (w 0x23ec48686048807 0x113c42b44098812 0xe440208932883b 0x25cc0208c5e8847)) (q (w 0x138c31f44678646 0x674260838e890f 0x5a60b48cb08983 0x131e1c884c70a25) (w 0x2842260c4c10ac1 0x2943c444d385f2 0x79c1ea857489bf 0x1bdc37c86170d1a))) (q (q (w 0x46c2a285270b1a 0xcac01a801102e2 0x197463e81931382 0x257430086df0c86) (w 0x128c216836311ea 0x5360a68770806b 0x180436f86e51475 0x1dc445b801d0c16)) (q (w 0x79e218877f0856 0x13f410581670e8d 0x1cc44d485c10bc2 0x214c30083e70e42) (w 0x180c469868b123e 0x27743c085150b06 0x128c3bf835d05b6 0x61452143638eee)))) (q (q (q (w 0x3a419384d10342 0x28ec27d813302d6 0x26a40cc842d096e 0x16141a387010dbe) (w 0x79c42986010b0e 0x1dec30584cf10c2 0x16b43be84a306c6 0x10bc20c84050eee)) (q (w 0x277c1ae84310efe 0x10ac3b888b7003a 0x22dc0a685b10ef2 0x21820a6c42b0ee2) (w 0x2bec3c085830092 0x10642d6877f0efa 0x10c43bb842b085e 0xddc2958a0e8093))) (q (q (w 0x10c4024877b12aa 0x1262d8842b13be 0x2fca0f3c0ab0f01 0x32621b1c7690816) (w 0x1454361855f0d0e 0x117447f80a50896 0xb345c343778522 0x10141f3c9f707ab)) (q (w 0x1dbc580873a8817 0x14ec4e786930512 0x1e0418288b30526 0x16042c185851476) (w 0x251443086dd041e 0x10bc20c840b0e82 0x182c0a689df06ba 0x10c43bf877b099e))))) (q (q (q (q (w 0x1ddc2d6877d0946 0x10be02487790b62 0x189428d813909f9 0x26a451d83050d26) (w 0x1b7410781150b0a 0x1d044a288610c02 0x128c217876d0032 0x182c26785ad0efa)) (q (w 0x277c1ae84190ef6 0x1ddc0a680490ef2 0x126218877f0b62 0x18ba08ac2490e8d) (w 0x1244aa84310b62 0xb3442a40498856 0x1dbc2da876b0282 0x3643bf87810c06))) (q (q (w 0x2fb421880490832 0x10c43bf80490f02 0x281c2da81408093 0x190c34380d30ece) (w 0x1dfc30180d90ede 0x169c20283e70f02 0x9262aa8bc8829b 0xa40d08929170d)) (q (w 0x10144fb8317066e 0x30e445985a70efe 0x2802014c14d0092 0x23d2166c3cf0fce) (w 0x1da218bc6bb0fce 0x1dbc0a080bf0552 0x251c3b68749005a 0x27c05280d701b2)))) (q (q (q (w 0xb3420b83170896 0x2ae43bc834d0052 0x22cc22789550ee2 0x30e423687670b5a) (w 0x169c2da814d0092 0xc4c20289f707aa 0x5344aa8c391166 0xa5c48b40298092)) (q (w 0x10b40d88033051e 0x24a461a82a904da 0x27dc3bf814107aa 0xe4c20285a70b6a) (w 0x1d9c24f83c90e92 0x3643b7802d01a6 0xd343be87770946 0x16b42568a830ef2))) (q (q (w 0x11a44e6877105fa 0x16c4024814d0052 0x42c2d381408053 0x35c3a481b7005a) (w 0x259c10f80290ef6 0x1df2024c40b0ede 0x19543b340bf8952 0x1e020d8c0d3029b)) (q (w 0x128c39242978522 0xc4e06c8048859b 0xc5e22884530c3d 0x18443bf80270ef5) (w 0x181c3c083378c1a 0x1c0436384e68793 0xcdc3f38774879f 0x98c2a98abc87ab))))))) (q (q (q (q (q (q (w 0x22ac3b343e78902 0xa04429809f01a2 0x1de45998215079e 0x1dd43bd81a10556) (w 0x2be4222440b8626 0x142c4e78515089e 0xea42058155028a 0x6841ea83130eea)) (q (w 0x39c0e287490ef6 0x102e0e381b9037e 0x111436388a50221 0x10ae04f87490efa) (w 0x5144e7844f1896 0x1dec0e282ab0576 0x71c0dc81bf01ce 0x2c6a0a2c40b0ee6))) (q (q (w 0x250442786ab044e 0x1dd462c83a9079e 0x13a42c0877f01b2 0x102c3b981451666) (w 0x7143bd80e70e92 0x6840e381bf0372 0x1dac3be83d50556 0x2b3c29d4145810a)) (q (w 0x22ac1e18770844f 0x1d2405a800907ee 0x1d9c04f88650ef2 0xc4c27285b6879f) (w 0x28f406a83cf0eea 0x252410c89cf018a 0x4cc290851507aa 0x12041138af302a6)))) (q (q (q (w 0xbcc43280851526 0x16da1e7c2ab028a 0x13f437688f517c6 0xf3c1f387770946) (w 0x2bcc3bc85150266 0xbcc4328a930a42 0x2143be83d5028a 0x165428241458556)) (q (w 0x27ec090827b01ce 0xbcc1fd819b033a 0x165460541218556 0x6fc0dc80e7148a) (w 0x6e61558121038e 0x126449286ff071d 0x261406c8c13164a 0x273c15582bb018a))) (q (q (w 0x6e60dc81448577 0x34c43bd86110c55 0xf261e48774879f 0x1ee43dd87d50f39) (w 0xc821eac7bf0e9e 0x3940bd8a950b9a 0x2141b6817505e6 0x1644640436d8556)) (q (w 0xaac042832102ea 0x329c57a8c808643 0x384155808514d6 0xfde42b877487cf) (w 0x1341ea88ab0f55 0x745fa8c0906f2 0x11cc1b7851107ee 0x164c2bd8c5911ee))))) (q (q (q (q (w 0x17c4602844f018a 0x7340e5817f07ce 0x6e41348085185e 0x9fc4f7809f01b2) (w 0x136155836d0642 0xdb402685a304c5 0x13604280e501c2 0x5fe18f80230011)) (q (w 0x1be1ff806f010d 0x1762043c25b0439 0x974093812b07f2 0x49e06c80e70932) (w 0x344140806f010e 0x344093406f8556 0x35457a40878556 0x21c0718211185e))) (q (q (w 0x1be01385d100de 0x21e4df827b11d1 0x1d342d2852f02fd 0x16740b780b50196) (w 0x4a406c80870502 0x39c497825d023e 0x344037859907fa 0x6e415580851336)) (q (w 0x10aa037c5a3009a 0x1dcc3bd876708ae 0x9c06880d90eea 0xa04073825d03a2) (w 0x168c0378acd009a 0x196c3f740878556 0x202c3dd8759101e 0x1c7a08fc6190f4e)))) (q (q (q (w 0x24bc04389bf04f6 0x168c03789cf159a 0x1412037c2ab010a 0x1ef2043c59503ee) (w 0x1da2093c7a905aa 0xc2460488bf009e 0x745fa812701aa 0x115c42b4127810a)) (q (w 0x31640938767066e 0x6e43b980d900de 0x49e06c877501a2 0x268a094c60d092d) (w 0xe4c42c416f883a 0x16720bfc33703a6 0x27c5d6416f82de 0x30ec22782150502))) (q (q (w 0x21c3be816f108e 0xcdc16a817f01ce 0x1dcc62c87750ed2 0x1bc02681b90556) (w 0x13606c8a25024e 0x21e23b82350925 0x226c3ba849310e2 0x1da416a8872824f)) (q (w 0x28940dc80d1024e 0x36447b8c5901aa 0x26fa026c04d00de 0xb2037c0790af2) (w 0x315a016c7e70792 0x17ec3be412785f2 0x9c042826482df 0x72e155859c82ff)))))) (q (q (q (q (q (w 0x298a0e6cc970b39 0x24c425241d18ada 0x87622783da83a7 0x1df212dc1b90ed1) (w 0x1b6c2a1425d8aee 0x21ca131c1550cbe 0xb412f431f805a 0xc862f687e484bf)) (q (w 0x4640f5824702c9 0x59669287708233 0xcde016808b11bd 0xdb63e5804f1891) (w 0x1df20b2c0d502c9 0x16543be41f783ee 0xf562b284ae8793 0xb9a1edc57b0ef9))) (q (q (w 0x15940ff42e7805a 0xf7e2b283de83ff 0x124a1f3c02d092d 0x164c3be43f9805a) (w 0x102e01685c487ff 0x170a20ec02d0b81 0x15941f0442b805a 0x10be016854e87c3)) (q (w 0x1532218c02d0bc9 0xb42f04481805a 0x125601684948927 0xb8a24bc5650b6d) (w 0xb42a842e3805a 0x127e01688988933 0x256a254c5650959 0xb442b44ad805a)))) (q (q (q (w 0x134601688de895f 0x214a271ca550ef9 0xb442a44e7805a 0x13c6016864289df) (w 0x23d2279c02d0e81 0xb430044ff805a 0x144601686ae8a0b 0x182289c02d0e89)) (q (w 0xb43914061805a 0x146e2b28b108a2f 0x216217ac02d05e9 0x15945b8451f805a) (w 0x149e2b28b6a8a43 0x227a1f9c56507e5 0x1ec3be452b8aca 0x14be016885e80f7))) (q (q (w 0x247a0fec1fd0ef9 0xb45cb4543805a 0x15365df877c8a8f 0x238a2a7c02d0c55) (w 0x159454a45518aca 0x159e2b28abc8aab 0x263227cc02d09f1 0xb439d4569805a)) (q (w 0xfb601683ec8adb 0x26e22b9c02d1369 0xb44e04577805a 0x15ee016892c8af3) (w 0x270a2c2c02d1095 0xb4647458b805a 0x11ee016847a8b1b 0x11f22c8c02d0cad))))) (q (q (q (q (w 0xb4242447d805a 0x164e01689e8890b 0x27f22cac02d0d05 0xb421f4599805a) (w 0xe0e2b28382887f 0x25122cdc02d1445 0xb415445a1805a 0x24e01680928553)) (q (w 0x28aa221c5650885 0xb415045a3805a 0x16b601686d88543 0x1e922d7c02d0cb1) (w 0xb443b45b7805a 0x17063fb877c8b7f 0x22ba19fc565067d 0x159410145c3805a))) (q (q (w 0xe5601683948407 0x24ba2e2c02d15fd 0xb408545cd8aca 0x1f62b2807c8217) (w 0x9d22e8c565137d 0xb439a4275805a 0xb3e01682ce8bbb 0xf0a216c02d0859)) (q (w 0xb424543c3805a 0x148e2b285228917 0x188a2f0c02d0d11 0xb421e45e3805a) (w 0x17960168996887b 0x25da2f4c5651559 0xb41cc45ed805a 0xf7601683dc8733)))) (q (q (q (w 0x99a2fdc5651469 0x15941854267805a 0x1006200877c8617 0x9b22fec02d1439) (w 0xb454e426d805a 0x180e510877c8c03 0x21ea303c02d130d 0x10dc3be460b805a)) (q (w 0x172601685c8886f 0x50a096c02d0259 0xb413b4143805a 0xdfe016837e84ef) (w 0xb1a091c02d0245 0x159417042c7805a 0xcee016833a85c3 0x28da104c02d0411))) (q (q (w 0x15946a4460d805a 0x20601680808c23 0xe0230dc02d0cdd 0xb43c143818aca) (w 0x131e2b284c68c3f 0xd2311c02d1295 0xb41bb4035805a 0x926016824886ef)) (q (w 0x512113c565044d 0x4843be41458aca 0xfde01683f68243 0x732016c02d010d) (w 0x1e7c3e940878aca 0x2ac6178814839b 0x1aec27f8be311ae 0x27c4068491089a)))))))) (q (q (q (q (q (q (q (w 0x15960558c14889b 0x2052315c54f0285 0xf3c44b462f8156 0x115c40946359242) (w 0x18ee00189fe8c73 0x16dc12cc2590fc1 0x141433e89a90c0e 0x4cc0d0863b09ce)) (q (w 0x169c0cf819d10d2 0x16d43b588a70b62 0x2594328463f97c2 0xd34488464392fa) (w 0x116c22c87468c93 0x19243f8878b18fa 0x1d1c215445982da 0xf4c2b587f10696))) (q (q (w 0x11642e186490896 0x1b0427387210c86 0x14144d486df063e 0xfd41ef434b82da) (w 0x208409389df082e 0xd2c1ec890b01ce 0x4cc0a4819504f2 0x10142df810b04da)) (q (w 0x19f407485b1013e 0x49e0f08be109ce 0xd84518816b0e8d 0x31f412c83d317aa) (w 0x1fa417687db0946 0x79409387e10fc6 0x35c1308141045a 0x26404f8875000a)))) (q (q (q (w 0x8407485b10b4e 0xc7c360863f01fa 0x189c28289a90dbe 0x16d43b588a709e6) (w 0x49e5f7863b17c2 0x1f6c0b5caed17a9 0x39a176c5bf0fbe 0x24121a5c3df07ea)) (q (w 0x1b1c1fc894106ca 0x15ac08d844d09ce 0x106420585a1095a 0x5b4130834b082e) (w 0x964321810b04da 0x4cc0a4819504f2 0x16c404f840505da 0x139c390867d01fa))) (q (q (w 0x14144d4831f0d82 0x50411681e503c2 0x169c010863b024e 0x189c002809910ea) (w 0x3a44538bef09e6 0x2f842da876b0c7e 0x98623f848284b3 0x20343c987f308ae)) (q (w 0x18ec0938259104a 0x169c04f88750016 0xc7c36084e70d8e 0x2f842da876b114e) (w 0x16c13e412797de 0x3044450838f135a 0x8407e812710ca 0x49e0018a050c7e))))) (q (q (q (q (w 0x273c29586ef082d 0x4840738c2f0432 0x41c5f781c71276 0x841fd85a701fa) (w 0x18aa07ec1270132 0xbcc5f182271242 0x66c13c8be1013e 0x18641fd85a710ea)) (q (w 0x2fbc31d80d501fa 0x198a090c12701b2 0x166c36388a50156 0x866490862b0c5e) (w 0x65413f806f115a 0x3f430c812105de 0x3542da809f0b4e 0x49c06c8bef0c76))) (q (q (w 0x186410c40fd90ea 0xd9c5f081450243 0x27c43a863b01fa 0x49c06a80d917de) (w 0x17fc03782ba81fb 0xbbc0e3827f140a 0x35407e815510ca 0x1be5f785b5024e)) (q (w 0xa0a07ec62f0705 0x1f12093c1fd1126 0x124452841458156 0x7f62738730832b) (w 0x2ac22e8253063d 0x2d40378a5e8157 0x94e03780088433 0x94e129821912fd)))) (q (q (q (w 0x94c46a806f0759 0x1b1c0e0406f8432 0x9b20e0c4e70ada 0x8660a0876f175e) (w 0x117414a84f904e5 0xe742a74253814a 0x9f6339872e84b3 0x55e001815710f1)) (q (w 0x1b4a12cc2590fb5 0x23341fc81a1054e 0xa9e671810a852b 0xaee28284a31915) (w 0x1dd2176c85b0929 0xbb4139434b84ce 0xbb6052828f08ae 0xd9e3e8852f0f9d))) (q (q (w 0x163a1c1c4cf18f9 0x22a424043ad8e36 0x34243da43d3885e 0x32721ecc7d10f9e) (w 0x34243db43df874a 0x1f345ef84ae87eb 0x105e38c8ca487f7 0xfd63f083f50fc5)) (q (w 0x982226c1eb0c01 0x98618f86c11136 0x50222cc0a50b89 0x22ec279445b81b2) (w 0x163467b44819636 0x1fa43b1860505ca 0x12bc33e84210f32 0x153c409448389ce)))))) (q (q (q (q (q (w 0x13e65a986a2895b 0x1612295c535171d 0x6840de8769009e 0xf1e1e38ade8ad7) (w 0x163e3e3850104d9 0x16fe07282b30aa9 0x17d2315c9550abd 0x18ee161853508da)) (q (w 0x14ae051852b08e1 0x2034405871712c1 0x2904282854f0d4a 0xb0c29a8a2d0952) (w 0x16940418379089e 0x9c453852b0726 0xfda295c0a30c76 0x28c227852b0832))) (q (q (w 0x28e01388a70c76 0x1542295ca270fc1 0x14aa31dc0a30586 0x182c27c452b9252) (w 0x229c31d876f049a 0xd143b9463f8146 0xf1c3fc8be1099a 0xa8a1a2c1cf076a)) (q (w 0x69c2c68247144e 0xd1416787630af6 0x13cc343865d0dba 0x209440e853309e2) (w 0x2f2c3b4863f0fd2 0x2ec0b1821f0bb6 0x14d431d84370146 0x12b205dc8a70586)))) (q (q (q (w 0x10dc29989c50726 0x14d42fa846d089e 0x153c3ef43c78586 0x2a641c981a11252) (w 0xf1c29988a7138a 0x113c21b80a30176 0xb0c31d85f508da 0x1d4a05dc8a70a6a)) (q (w 0x229c49487df04b2 0x1b7407c87e084b3 0x133445384f31252 0x2fc12c897b0ab6) (w 0x1b7c28240f98942 0x25ec2ad84cd096e 0x1d8c5bd85ad0ff2 0x128407c881d1026))) (q (q (w 0xd1c3b4898f017e 0x6840e781bd129a 0x229c05d81690afe 0x28c07080e5043e) (w 0x17d4236844f086e 0x5fc29a82c30c76 0x87c01382648147 0x42c24187de8177)) (q (w 0x18e43cc40bf914e 0x5fe2a7862301f3 0x329212cc5dd0ecd 0x189438c86e90446) (w 0x88e123824b1116 0x182c13682891971 0x58c2ed85410446 0x13cc49886dd0a6a))))) (q (q (q (q (w 0x15f2132c0bb114e 0x56e0ad8a8306f2 0x1fcc2ea8c670cd9 0x1d721e3c5350106) (w 0x14d465c85370ad6 0x17d42f88597078e 0x99425186470566 0x12a40ad85b90a6a)) (q (w 0x194409985cc84cb 0x20dc2ad43c78fc6 0xfd426683c70106 0x17d425180c70ed2) (w 0x9943e387e30566 0x14d4072821f02b6 0x26a427986dd0952 0x99605d88a70a0a))) (q (q (w 0x1404144826d0f8d 0xf1e29a85510b7e 0x87c1e382650eed 0x1662132c0bb114e) (w 0x11d43c887e1051e 0xa3c05289b6878f 0x99445384f10c5a 0x29605d876f0176)) (q (w 0x11aa21bc4a30f25 0x17c42a8858102b6 0x10dc111415b8a6a 0x5dc136898f049a) (w 0x2943c4815b0512 0x13cc36e8931078e 0x1504254826503d6 0x229c05181630bb6)))) (q (q (q (w 0x16942a840a58176 0x5de462822a82b7 0x13c434388b30455 0x99445988c484cb) (w 0x229c10f844f0a9e 0x10ac12684de84cb 0x1dfc132834f0b02 0x157454c8393099a)) (q (w 0x33540be8a97136e 0x14d4134815b0512 0x13c431680a50146 0x2ec45384f31086) (w 0x139424a87cc82b7 0x10ac2c085ef089e 0x1a0434288431136 0x1f5c28087c705c6))) (q (q (w 0xe4c0ad855d099a 0x16fc144817d152e 0x87c05285a50aa2 0x29605d88a70a6a) (w 0x56e0528a6309f2 0x28b41b98b5313b9 0xff423980a50e9a 0x56c0be85f50be2)) (q (w 0x1dca0adc0a30a6a 0x1a8a132cbe10906 0x2940ad8a6309ca 0x7a40258a16869f) (w 0x16142b5813b0086 0x21b406082710896 0x137c3f087530a56 0x18b435d87890fd2))))))) (q (q (q (w 0x13fc2b6865d0c7a 0x298c45380a309e2 0x73c0d0844f014a 0x2ec1a781bd0ed2) (w 0x10c51488b28087 0x14d4271895502b6 0x18aa021c0a502b6 0x138c02185f502fa)) (q (w 0x10e052815b0a6a 0x13cc4218a890855 0x163c15985f10b02 0x138c4aa88a70086) (w 0x2940ad8a630a6a 0x298c67280bb043e 0x9b2021c0bb014a 0x298c02187e919ca))) (w 0x10e05d88a7014a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35363220289262872636243974),(9,10847144907794660253719),(12,516155),(14,639039),(19,139104932995265),(20,16175079639),(22,12987210468605815431256),(23,69288159443511270448043363789969768465),(26,20605366681673887102344423472401563686),(28,12175328513094859710491),(30,9335106458522226229425),(33,1139543208486207543),(36,15101255872),(38,139102583791803),(43,963884132261617799),(48,13023815696137291522077),(52,1139547610761928917),(55,14429937839),(56,1139534413333717165),(57,1035928528602734689),(61,9003029042994028437618),(62,76473450479738445626982515),(63,1035945575932190859),(64,309514328670826709230043766810),(65,1139547611097399374),(66,1581239),(67,5132046387552089907998960790126707),(72,1134969232866893871),(73,9150666050926625734753),(80,9187564032779678744752),(81,1139543208487002167),(82,1139543208486658103),(83,1062978719844016334),(85,563008782595235866),(87,1008911880050311307),(89,13893214406),(93,1139543209829310519),(95,2765597329523194741704382677850589738113040428),(99,132503701938349),(109,9298240006266692165771),(111,222104838832168),(117,31131758528153741401669642),(118,13208413748962376736809),(121,13355960682153647923242),(123,824256598410469415),(124,1117015863360159837),(125,1085468127255675049),(126,76171477229674284100354108),(130,932341340536184971),(132,38219666114402621502978175144194867335),(133,35738289111088),(135,932356185755148434),(136,1558308699163516954),(138,299613227610234533879558365228),(139,102265051594887),(140,52174531574125303540517569615538561070),(143,4868347825001918953402195382108247),(144,623994323983093682372409950234),(145,8855220860884947025976),(147,6936818041062712983666),(148,1585333595798175824),(150,8264789916149141143599),(151,56221839838157080735432850),(154,7870322661647908724924154431004710),(160,136352328237113),(161,70730425516595134570414106),(162,138550679429174),(163,6126025544605040431963892701560870),(165,132502896615563),(166,85766269526064),(171,1058472368484507787),(176,68725986951230),(178,113262650056719),(180,1139543212648005808),(181,856712541380690741919704678426),(183,933974),(187,6490985159134950370192605347315774),(188,9150670557824788332719),(191,74961665660066904733777982),(192,9298240006267967348906),(196,3288653839),(197,11142342363015744405542),(198,9298167937122211668057),(202,60152678570769512973785285423650398304),(203,792729753094529159),(204,7261360160768925175141195976376392),(215,614088988508747883508341940279),(216,123699420684336),(218,9150666047630171045977),(220,139101174456495),(221,1116998273389240488),(224,594278925787079242218845208624),(229,76473192036149335736828076),(230,8855301948774091194429),(232,136895842115635),(233,69953138594112420575669741950050074664),(236,9150593984536695742522),(237,1080969475564880016),(238,8634112159971199967296),(241,68457757101329665834318440583970627664),(243,2064447),(248,1139525618113151085),(249,34456525915544702910005271),(251,102816485367922),(252,76473192009125538680750227),(253,623996742093032377855321178280),(254,3121214),(255,819754100241612915),(256,1053944579668435079),(257,9335169526510873321587),(258,508960088569372701),(260,522480784532553778),(262,1823996883291488266),(265,9298023808193931870364),(267,96767426256942),(268,136352328237116),(269,1139543212648267957),(270,1032518461565267794112427778074),(272,7464540824947335871627681333772336),(273,4126125166683064173642484422395012804478689324),(275,626472622134709627167687671923),(277,792349332072929274772731707448),(282,702640713217318928),(283,842274847426166938),(284,8855473062466562695215),(286,139102986379445),(287,1058459174680584367),(292,481929145895927870),(297,114860719424487788259008541),(298,9297807593624872656977),(299,4169446099150103339037),(300,1441237647028084792),(301,139101174456366),(302,16443531378),(303,508963937866727472),(304,299616249703458672014602223622),(305,129205167055002),(306,2765553767398459417358803102407765161656320044),(307,7600761199081552543806),(310,35738289143864),(311,1414163272303001642),(312,1414163272303001626),(313,1414163272302936090),(314,517946396431958042),(315,106394622747099001271402576),(318,4612100394677042561053),(329,1139534414541709485),(330,3549661868815204458825607971037210),(331,138542827675707),(335,626470506329994821430339289232),(336,1117019163707097185),(337,37478951172067865624117276),(339,1116992767508594736),(340,35737886384145),(344,1035930730847658123),(347,15975362285431414972430),(349,4243237584543737692202),(350,104581418295903381155864602),(351,1139516821147631786),(354,1058472370632253579),(355,37783101264017565820633147),(357,103371422682229364935557142),(358,109412398879118454434881615),(359,96723215973965195295293487),(360,235851418779674),(361,36271648864101102483046444),(363,1585329197751590941),(365,76473708761179823164465352),(367,9150512907648506642489),(368,5132063720829809704225343093735539),(369,1441187619047702584),(370,1441187619047702576),(371,1441187619047669808),(372,37480722275687667310362664),(373,828762948696924295),(374,3579028674007930322973),(376,114363102224523),(378,284758249333429941683972923470),(379,916151800548050767197394845712),(385,1837517581872365639),(389,579418205149335808149954215962),(390,9335137998013873062076),(392,846849518089030855946956030024),(393,1843415),(394,1080969475833340048),(395,213311766110280),(396,8671010149524055646378),(399,3506238),(400,886437612163876186140134916160),(409,132506990485703),(411,680077632351952946),(412,13651108587333000814642),(413,4464621025927287545903),(415,851280397144834163),(416,100615649837190),(418,3992170990692747632681888888379347497268994095),(420,3099408829990284967942),(421,8265069172316688810046),(425,1932092074401251350),(431,1630361895557537869),(432,1630361895557636173),(433,1425471),(435,579425458482892557694504747046),(436,11806479223652350410805),(437,33853944816850376856010792),(438,69520835506133846053937167),(440,104576326629735370995490845),(442,544997681681326097),(443,72845455040306710663618589),(447,508942496181977135),(448,9335065914029274144883),(449,108203325485551235583762470),(450,1504245711217672206),(451,72846451619424479909306545),(452,132506923425997),(458,193520556695629),(460,522480784197009458),(464,1855545175393804336),(467,1747449987371507729),(469,1589839392301080632),(470,307045401834279191255468556294),(471,1121528814138679501),(473,116562259992721),(474,1085497266461343889),(478,8301976199303757439023),(480,76473708761182573151494313),(481,486447588930207786),(482,193522435891288),(484,139104664068210),(485,129205166981166),(487,1080977166776893502),(489,7464223873909382567510261274902572),(490,15705333875),(492,7261682063565781206096727329161263),(493,134705409581170),(494,34155954825249060804501518),(495,34155733450810477121011761),(496,117661905338483),(498,12886392895),(499,193520556769360),(502,931043344219167655751412285492),(503,1747432393037717551),(505,9150688572223633391731),(506,7261682063566002567025611843829807),(507,123151477047358),(508,193520556802136),(509,8264979100320383090746),(511,139104664330354),(512,76473450479738444485828722),(513,75263749811297729922900116),(516,6774564996098088503714114319867922),(517,1693419988130136120),(518,76473708761182573487063239),(519,1540279456911376406),(520,1540278906820018198),(521,1523775),(523,990463861641951598581708652594),(526,1693419988130267224),(529,128656753606827),(532,4427619445341766123592),(533,1693419988130267192),(534,481939041164967978),(535,1657386792527724592),(536,1711436585126035516),(537,4612208498113751007292),(538,1121525514932789455),(540,6774938895399978805198602399047727),(541,132503433502889),(542,1585333595798208599),(543,307045703955184262902547415102),(544,106394622720071899171004433),(545,626472622171607639805522198643),(546,1585329197751697425),(547,190221686292554),(548,9298217485518836818095),(549,190221686226970),(550,4243233054552609906714),(556,4243165515951831998493),(557,136354542829625),(559,309514329703889416103032922159),(560,1837521980522823709),(561,129204428857483),(563,70730646913613846180880518),(568,139103053611165),(571,1585329197751664657),(572,138553297805468),(573,4243188036700492980246),(574,871585959134056323021737304151),(575,1585333595798102089),(576,517962341498208278),(578,34760565381070958293868591),(579,76171514199766513923522731),(581,96722736381154319414050872),(582,1585329197751664719),(583,4464548965584940433470),(584,1008919573410086987),(585,1711436585663037500),(586,193520556802128),(587,1117019165787865203),(588,1657386792259289136),(589,1558298802350678045),(590,127005338452103),(591,1441187618913476656),(594,61479310120983581885907971940762877992),(595,8634112172072002207878),(596,15436898419),(599,53332488683582),(607,8892389116447922110639),(608,8892267506062165672111),(609,1058469621718966407),(611,8670902070828439232627),(612,896316393150300294),(616,279253966913945622),(617,9335169526511208890573),(619,76472675203001665288912952),(620,32038674276311596202786826),(621,13429788193594314203180),(623,864776894657552411),(625,1139540463198052466),(627,3383358),(628,9335174029561348718773),(629,111225787599529899735916561),(630,1558308698827866138),(631,544999332492329016),(632,3539006),(633,3440702),(634,1117024664621293736),(639,3407934),(640,9150449853955188408377),(641,1053956123466481799),(642,3473470),(645,1139540460647653546),(648,114860719424487788795879453),(649,4243215056099166773310),(651,3383355),(653,9335169526510537777267),(655,53332220182590),(656,58337570698438026057629811),(657,8670811987839701573747),(658,61147003124512628533347499552801423432),(659,6899902034917157068915),(663,4243233078742872473638),(668,33853797224871843798065196),(669,9335151511563211866284),(670,70730646913613844503167147),(671,76473450479738993235148974),(673,522480785270915134),(675,13577312602188029493265),(676,59489078611643519304379446552884011050),(677,139102986346675),(678,864753805920100416),(679,53332488618046),(680,9335169526508390031475),(681,132506654728361),(682,9335169523759611019379),(690,138551351492671),(691,626472622134709627167352127603),(692,481918149437308975),(694,35738289143856),(697,53331683139613),(699,4243233078743140909098),(700,279249568330498086),(702,9335174030111171772494),(703,129206173704365),(706,463901001410535438),(708,8486466157489234174016),(709,32989308600346),(712,2914878330610391531537),(713,1585380328196546652),(714,931005871798895159290219675704),(716,517946946456313882),(717,1585405621125120097),(718,8633923006042299809964),(719,117659959246987),(720,544992735422562360),(721,436899747296067658),(725,1058470171138973835),(727,463901001343385614),(731,11807033199941621628976),(736,6936818041063652671602),(737,50583038312474),(738,517964540521463834),(739,11812552750),(740,481918149437284378),(742,6936818044912748806259),(744,1103481976277581939),(747,8855274888140710928435),(750,1441187618846343197),(751,1819489987075645487),(752,53332220182587),(753,3948067150369588371518),(754,193530958717008),(755,856725236946808882765188481050),(756,6899902032168378056819),(757,70730646945142892467445960),(758,8264979062936450875450),(765,916148173254470453241662275634),(766,8855220860884947025980),(767,9298240006267967332527),(768,481917599077490714),(769,66528104685657),(770,1837521980254511180),(771,792356587177400500631468752944),(772,508960090113040446),(773,97311141642296),(774,13577312604387119996975),(775,123708951314577),(776,1103484175300837491),(777,11806479219254303776797),(778,11408908334),(779,213856219643910),(780,1080987069696835665),(781,19647332235251280530194458),(782,213308745809960),(783,53331683164189),(784,222655064268806),(785,544988887064903742),(786,224853617901608),(787,3449143),(788,1053969871657287846),(790,3547451),(791,138553498271807),(792,3186959),(793,3099395317540793450536),(794,623994323983093682372409278506),(795,1135009371148263485),(796,1117015860944019485),(800,842273747041992855),(802,12282183815),(803,8634112156672665083962),(804,896373164769245049998035730458),(805,162181455118376),(806,129205167022126),(807,164380478373928),(808,1630361895557521450),(809,563003285104476189),(810,35738087718941),(814,3547439),(815,102816485294234),(816,11140472878),(819,4612231017209721741341),(820,563012080190840849),(821,3547447),(822,1085495068377948360),(824,3416379),(826,14020088512500852293692),(827,1441220604597854264),(828,3187015),(829,130307833077937),(835,3547457),(837,4612231017211466842174),(839,56826413428427738337034390),(840,1842040971433844776),(843,25995004526041467670028294),(845,3187019),(846,29319845686888028321480733),(848,1135035759427666013),(850,3481935),(851,3514703),(852,32039633637626512138633243),(856,1139543212648169641),(857,3514711),(859,68723839295536),(860,8633913996085943459883),(861,3416411),(864,3514715),(866,911181903773496907051444265040),(869,8892195431967533416464),(872,68725987016766),(874,1824024375511933004),(875,103366643605651),(878,3449191),(879,3481959),(880,9335137998015349202993),(881,139100771729565),(883,544988887400448062),(886,3416427),(888,72844680538322124993282214),(889,916146359718095016716139085874),(890,8634112177563386011744),(893,200666509836360),(895,8670866033785418506378),(899,6490985163970653630572395797905455),(902,1860050425496748082),(903,111225787599529898595065903),(904,12618090917005168861206),(906,9335106467319728660618),(911,103366643630227),(915,7084252354570109820987),(916,9298086833846011830353),(917,28724166703),(918,623996742093032377856596467912),(919,1414199006430904349),(921,4612231017210392854588),(926,132502896558225),(929,1139543212648112304),(931,36573880323514957748928556),(934,123160135016604),(944,129204093018158),(973,72544183090809514660061227),(976,9298239982621621100591),(977,891813340661211182),(982,93694961032858202682998803),(983,9298086840439994327101),(984,129205167005742),(985,8634112154473641828406),(997,8486322008206566809616),(1048,8855365002463449587776),(1050,1080969473349263407),(1052,100617126207534),(1053,1612416773058781282),(1054,8265006121920630620221),(1055,9150621011627119288416),(1056,562985691710357533),(1057,3449209),(1058,3088705),(1060,132502896582791),(1062,1134986277444886544),(1070,8855473062466563088465),(1072,4464634545523806371902),(1073,9298240005718076661856),(1074,129205167063215),(1075,4464621029225822404656),(1076,129205167055014),(1078,11142297321521979711530),(1079,1441214007528063023),(1080,1080949679992873053),(1086,5756032738067560767504),(1087,11142315338119512449038),(1088,8855473083357954695207),(1089,1020099166546597742856454520880),(1090,14429905050),(1091,11437526296992653131814),(1092,62871780468271943036583962),(1093,220455571390504),(1094,1139543212648366288),(1095,132505110650929),(1096,1139543212648317130),(1097,842269349062525062),(1099,623994323983093682368382746666),(1101,3514721),(1102,2892097),(1105,139101174472872),(1107,12885418039),(1113,139103322218696),(1114,3481903),(1116,76473708761182573486997692),(1118,8486511180284925698087),(1120,74961887183172657987985472),(1121,3416445),(1122,9150593972441799458873),(1123,7121294495597676847276),(1125,1139516821147631770),(1128,12550627462),(1129,4612231017210124419128),(1130,12550586507),(1132,1085473625686343855),(1133,1761382),(1134,1139543211641364653),(1136,842273747645841542),(1143,5111736740548265718408485721563270),(1144,1058459724167897239),(1148,36574175444400737622671416),(1150,8855274878243026100282),(1152,4464621029226359275576),(1155,8486340029205837258813),(1156,1139531665762771132),(1159,1008892084880891931),(1161,9150670557827942449320),(1162,562985691509047338),(1164,1558374119434215450),(1165,8855446081008020537488),(1168,138553498763357),(1169,1134992874514546750),(1170,1080987070167130256),(1172,66524816007216),(1173,127007553347719),(1176,3449203),(1177,128656753606794),(1178,132502963200105),(1179,9298244509318241452204),(1181,623996742093032377854448730280),(1182,6936818045460759527558),(1185,118211393175687),(1187,14429642890),(1191,79169199677487),(1192,101716906614956),(1193,8633918497494601515146),(1194,132506252378321),(1195,1918659564040838266886),(1196,32340684347767820887670790),(1198,3416435),(1199,8264789916149141086255),(1200,2039894),(1201,9150639008432972570679),(1204,828762947891413043),(1206,12282159242),(1207,114363102060679),(1209,1035945575932575878),(1210,1053944579131490442),(1212,136343804387383),(1213,132505379938511),(1215,14429667475),(1216,1261591),(1217,13208332681418425950255),(1218,129207784136843),(1221,111225640025575111036100625),(1223,1139543212648317098),(1224,1139514622124327080),(1225,1139544862318485724),(1226,1499200),(1228,563012080190840879),(1229,2040035),(1230,15235211379),(1231,1859767),(1232,8634112168222034092202),(1234,139100906021032),(1235,604181238061297200779339464850),(1236,3481963),(1237,139104060407989),(1238,15906234541),(1239,12685009069),(1241,9335137998015013961908),(1245,132502896590993),(1246,132505044328583),(1250,1085497268072218825),(1251,1630433364417462346),(1252,837765749569536138),(1253,9298086821201158496334),(1254,1085491220020134095),(1256,1558314197057093658),(1257,1080943079768596527),(1258,14020088508102268911676),(1259,11208441991),(1262,9150670557827942711496),(1264,136904298930380),(1265,129204361674891),(1266,9150666030035837517881),(1267,76473745650166570851860680),(1269,544997681681326127),(1272,11806479223652350386231),(1273,62126769537071),(1274,126447528566823),(1276,13355924648407215857711),(1279,1053960524197347463),(1281,563003285238792254),(1282,1859799),(1283,11806479192865823457309),(1284,7505387856700126030729720984199195),(1285,13356005721448725102666),(1286,1085491219147350155),(1289,114363102052491),(1290,73753367385587379719610432),(1292,1139539913509298381),(1293,13577348635934797389872),(1295,8670987639222433071242),(1299,91277847448039477437923375),(1302,1139547610761625714),(1303,1135039612953682121),(1305,132506252337354),(1309,13208413754460270772294),(1310,128657693171867),(1311,13960339531),(1312,9335137998015014084814),(1315,9335137998015416565948),(1316,7464521003396424265348751452274735),(1318,126449676312647),(1319,1612416766616289350),(1324,297140974715081595626671513649),(1328,123707943551004),(1329,2039922),(1330,596758433233301074223645048888),(1331,102265051635847),(1334,6369300608055669179713394143805487),(1335,4243124979158011674630),(1342,1067482318263410859),(1343,1540294300318351382),(1344,129207784521837),(1350,76473450484245341574242449),(1352,13429788193594314154028),(1359,198465338834984),(1361,76473192009122789901680778),(1362,1139516821147566234),(1364,132506990739537),(1369,9334894775044209459368),(1375,1139544862318362829),(1380,1441220604597854256),(1381,1139539913106481325),(1382,1139547609687875765),(1386,11437499272096421175334),(1387,7084346957107501006992),(1389,842273747646120104),(1390,132502963167313),(1396,114363101438023),(1397,842273747377643670),(1398,864776896872423488),(1399,123709890879686),(1408,1842034374364004401),(1410,9298244509318241714379),(1411,9335137998015349399721),(1412,205064556347464),(1413,11437499272096421175318),(1414,13355924648406880313355),(1422,1540294300385599558),(1426,121509860958346),(1431,8633913992795529773191),(1434,76171218979793843653255324),(1436,7933036814229268684846),(1437,1711436585662947388),(1441,1040430481714544807),(1443,1053956675907190922),(1445,1058470171071824010),(1447,1630433370859986986),(1448,1049465169229701254),(1449,1892466),(1450,103366643761299),(1454,15975159617400802197518),(1459,132506252337350),(1460,50179614501320403205255507223513284614),(1463,67707557569739948162424879),(1465,11409866798),(1466,13651113095329600725047),(1467,8855446083207043825808),(1469,9150620988537844391975),(1473,117659959222411),(1477,1035947225669755014),(1478,13651113095330943262770),(1482,569517103203583678677785837703),(1489,79172421296209),(1491,76170628643448889009602715),(1504,1892438),(1506,101716571013289),(1509,9335169526511208620205),(1510,1139539913509036205),(1511,102816082665626),(1513,138548934877277),(1514,1558304301116940314),(1515,1008891537675518010),(1516,1892472),(1520,1761394),(1521,14429921343),(1523,1139543212648366256),(1524,13577312602188029632529),(1525,12885418031),(1527,14429667463),(1528,118207835881606),(1531,98416626581638),(1533,9150512881256066981969),(1534,12215238719),(1544,8670987641421523443850),(1547,127005405601927),(1550,1139540462124204220),(1551,1085496717980590253),(1554,1585329197751697487),(1555,12416573609),(1556,1585335795895246865),(1564,1085491220020134100),(1565,1139544862318485692),(1569,11806461178466844139537),(1570,13355929156955920621615),(1572,8486430115490425069607),(1580,136354475982937),(1583,128656753631370),(1584,12282183827),(1585,12550586502),(1591,15235178663),(1596,128105185665196),(1598,13208386729564038815782),(1606,12282290330),(1610,9150670557827942711495),(1613,9335137998015349260457),(1616,1013430876934668495),(1617,12550856851),(1618,921139219441970303187357696050),(1624,1139543212648169648),(1631,299616854461565931802300153900),(1637,76169411027718040785748122),(1638,11812519982),(1641,108202661326189092844003375),(1644,8486150848334338334799),(1650,136352327213111),(1655,7600923328665922953231),(1664,113643491624268673533354039),(1668,108203104088588605979025455),(1671,9150639005135377129515),(1672,9335151511563211907253),(1679,79171347423311),(1680,113259362132049),(1688,131955220553809),(1691,76473450479738993033724076),(1698,1058470170803527819),(1703,1499250),(1711,9150512881256066572303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2545478 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20741a282a90ec5 0x229c27986dd0fd2 0x158c305876e8097 0x210c025842b099a) (w 0x1da42c088a709e6 0x255445989c51796 0x28b42fa85f107fa 0x29429a80430512)) (q (w 0x28b405d8ce50176 0x14d40218289014a 0x229c0b182648097 0x23140d0835d089e) (w 0x157c05d81cf043e 0x17c41fe847306e6 0x28b405185f50096 0x29429a80430512))) (q (q (w 0x2f8405f87728183 0x157c0d081cf0182 0x12c239835d06e6 0x17c4516844f07fa) (w 0x29402182890bea 0x58c29a80a30176 0x12e0e381688087 0x4e11780130459)) (q (w 0x28e1e883f10a85 0x29619783070969 0xc5c33c83d70621 0x2fe31788968177) (w 0x30644d847d0ee9 0xe6209dc2d50289 0x12042c188d3044a 0x1dac3c0877f07ae)))) (q (q (q (w 0x1db422b8458828b 0x149a0adc7670eea 0xa34252417d816e 0x73e2668546837b) (w 0x1c7a0f4c49d0011 0x244c88225816a 0x16cc07f810702fa 0x996494876e845f)) (q (w 0x1daa159c24d05c5 0x6740d085b304ca 0x1fa2132c04d045e 0x6844538265054e) (w 0x8bc2d2876b033a 0x13d2117c04d0b66 0xc7426585590256 0x8bc3b4412b9256))) (q (q (w 0x1a1c159876e845f 0x24cc1808a7f0d6a 0xa240458379003a 0x1dac05a871f019a) (w 0x41c095426582fa 0xf541328009182e 0x4ae2d9817d0b4a 0x132426284bf0bfd)) (q (w 0x16cc0aa8869093a 0x5f40958bd882fb 0x2e0c46a412b8ee6 0x18a42d284f482fb) (w 0x41c0df81c702aa 0x305c495849d063a 0xbbc5a1819c837f 0x2405a871f054a))))) (q (q (q (q (w 0x16cc095817d037e 0x55411281e88257 0x48604f8120837f 0x1c2c38981cf05ed) (w 0x1dec0f08629003a 0xa0400f86350182 0x1dcc2d28121019a 0x41c042817d037e)) (q (w 0x272060c49d0266 0x30409080cd0e3e 0x231c06c80d1037e 0x4ac0d081c5038e) (w 0x306042817d045e 0x344090c1e71245 0x4cc06c8619017e 0x4ac06a88650336))) (q (q (w 0xd2c23d862e817f 0x34406a8c591242 0x22c05f848701b2 0x21940cd810718c6) (w 0x8bc09580c1033a 0x84417940bf8ee6 0x1e2422e87328183 0xa24136819b8fd6)) (q (w 0x9b43f441bf8aca 0xa242b28141037e 0x6840e041bf855a 0x316407f819d0aa6) (w 0xb2406980cf01ce 0x3fe1f28289037e 0x220aac1550631 0x41e0be8107044a)))) (q (q (q (w 0x13440f080cb0501 0x32e1f281410ed6 0x181c276834d0f5d 0x33404f80b10616) (w 0x13c434384ff0d76 0x5f404580ca82fb 0x6840aa83e50ee6 0x3fc10c8107033a)) (q (w 0x169411780bf0256 0x1faa05fc7690b66 0x442065c6370e4e 0x7f44ea40ff88ba) (w 0xacc44e843c820f 0x93421088f88257 0x5f61ef854e82ab 0x6fe1d481b7085d))) (q (q (w 0x7063e9837f0f8d 0x20ca0e2c353063d 0x18dc3e3418d831a 0x115c22240cb8196) (w 0x1eec3e0874f0f0a 0x7a62cd8774839f 0x15e4278836d16b9 0x4ee09d814483fb)) (q (w 0x9b42b683f114b1 0x42a083c433020e 0x16c402641458452 0x68414481688423) (w 0x89612682e70566 0x1f72114c16709b1 0x152c0ff422f8616 0x12bc12a882c84cb)))))) (q (q (q (q (q (w 0x139c36383e70da2 0x17945d1877a84ab 0x5f2152c4e70d8e 0x6b40d982a308ae) (w 0xa8e22b84ae82fb 0x2fac273867d0e0d 0x1fd416f837e855b 0xb640a0837e8593)) (q (w 0x14c028861685ab 0x9ac13f87d280a3 0xfbc02881930266 0x24a40f08065040e) (w 0x20ac4f28231045a 0xb2416a87c11102 0x141445a84f30c4e 0x14616c82ad0512))) (q (q (w 0x104c037808517f9 0x14c026841280a7 0x6e4224405383ce 0x79e520821a8373) (w 0x263a037c06f0ed1 0x9ec121420782b2 0x3341b18413033e 0xb261b1841315d6)) (q (w 0xd8c65188930c81 0x234416480970826 0xb2620982c9012e 0x216ac8d10825) (w 0xce41c2856f0066 0x641a684a30ca2 0x741848053114e 0x1a944d4893107ae)))) (q (q (q (w 0xd3427686bf0d7a 0x2c04f8779003a 0x12c42548c1105aa 0x741bc8413016e) (w 0x1ab435d89188003 0x27c1eb80010e22 0x2dc25884a91822 0x353c00e83790826)) (q (w 0x60298beb0ed2 0x1dcc00085b30eed 0x1914000c2c917c6 0x54c00083408033) (w 0x8dc1b184130032 0x600082c90826 0x6000805307c9 0x660008d1f1245))) (q (q (w 0xc7a00ec4210251 0x427840538002 0x54e20d83488253 0x9b211bc1e71365) (w 0x73600087e5039a 0x2082164c6e909b9 0xf5c13e42d58946 0x646000819084fb)) (q (w 0x64a0c7c001031d 0x417341938002 0xb9600082e485b3 0xb8a118c0010461) (w 0x444142e38002 0x8b6000822c85cf 0x2102119c0010465 0x425742f38002))))) (q (q (q (q (w 0xc1e0008a0285ef 0x234a185c001140d 0x436843118002 0xc6600084e6862f) (w 0x13ca18fc00109dd 0x427f432f8002 0xd260008504868b 0x144a1a5c00114c9)) (q (w 0x41b4434f8002 0xd76000851e86a7 0x150a1b1c0010a5d 0x42a743698002) (w 0xdce000886086db 0x2da20a3c001028d 0x439943858002 0xf4600086e6878f))) (q (q (w 0x15da1eac0010ad9 0x42bc43df8002 0xf9e000843e87cb 0x16821f7c0011201) (w 0x430444138002 0x10de00088f88867 0x135a21fc00110cd 0x42db44458002)) (q (w 0x117600085c288b3 0x123a235c0010b89 0x408544738002 0x8ae000822a8217) (w 0x10b223ac0010d15 0x41e1442d8002 0x11ee000848a8787 0x178a23ec0010ca5)))) (q (q (q (w 0x42f644838002 0xe660008398890f 0x99a1eec00107b9 0x41e742678002) (w 0x122e00085fc879f 0x1eb2136c00104d9 0x409a448f8002 0x50e0008142826b)) (q (w 0x48a1bfc00106fd 0x416341238002 0x8260008208858f 0x20212fc00104bd) (w 0x41fb40818002 0x12b6000861e87ef 0xd2257c0010c35 0x419b40358002))) (q (q (w 0x9260008248866f 0x66a25fc0010c45 0x40bf419b8002 0xa9e00082a682ff) (w 0x4aa0fec00103f9 0x40aa412b8002 0xace00082b282ab 0x12020e2c0010389)) (q (w 0x41fd44818002 0x586000816087f7 0x56a130c00104c1 0x415d415b8002) (w 0xd9e00083668577 0x4a14ac0010529 0x405140138002 0x70600081c08147))))))) (q (q (q (q (q (q (w 0x512083c001020d 0x411241458002 0x8be000822e844b 0x9520bbc00102ed) (w 0x415242558002 0x5f6000817c854b 0x142151c0010545 0x21429040018002)) (q (w 0x131637f826280a3 0xb62043c2ab010d 0x38408644c9848a 0x31f436f834881c3) (w 0x135e144826c89a3 0x1d22046c08d0811 0x9144b444098552 0x4ba26cc2e304e2))) (q (q (w 0xc52097c19d12a2 0xc4e4812f01ae 0x21a40ce8085000a 0x42c3b744dd8206) (w 0xeec2ab80a689cb 0xd0c19a8022814f 0x8c5d380cc8047 0x12a405382f905f6)) (q (w 0x13746a7819d0b66 0xac5ca40238206 0x272409780e30046 0x16d42d9873d0006) (w 0x40c434800509ba 0x26f428389dc8047 0x29c01183359466 0x16cc2d4819d0952)))) (q (q (q (w 0x40c0cf84dd1a9e 0x67c053833503ce 0xc4e4812f033a 0x353c2d485b30952) (w 0x40c434800509ba 0x29e35b87808047 0x8a0f3c2891839 0xd445864023812e)) (q (w 0x9bc01b8270866b 0x1b7c4988222806f 0xcbc08584a3051a 0x24a435b83d50692) (w 0xd415d42719042 0x57c07089748687 0xa7404083d481c3 0xa762eb87c08103))) (q (q (w 0x1234105833105a5 0x19f436382e505b2 0xd4614484ae85a7 0x1f62257c5390855) (w 0x137622784550436 0xb4a222c44f0889 0x10be24c842f02e6 0x4a223ac45508e9)) (q (w 0xade40687cd056e 0x20d212fc25f0ef5 0x1da2273c1a10abe 0x6bc41944ef9376) (w 0x13c63438128835f 0x11d424982910fbd 0x7243b444758b06 0xd7456e841289e7))))) (q (q (q (q (w 0x13e6354830689eb 0x3e007801106c5 0x1da2008c1490ed1 0x12845274149979e) (w 0x334c0e8823289ff 0x111417b41d181e2 0xd2e1c9834a888b 0xf1224fc28d093d)) (q (w 0x98c3b443ab8756 0x14160aa877a84c7 0x2ea23dc47b0ed1 0xd743598b1d064e) (w 0x42a05dc05305ee 0xb7408c43278342 0x144e0de82e48233 0x147e0ec83170fb1))) (q (q (w 0x2062290c421062d 0x17ea293c7f10866 0xa761a2895d053a 0x19da1d2c3a506b9) (w 0xc6433e86b70232 0x2664295c3450ce2 0x14ce1eb86668a5f 0x30ea083c291020d)) (q (w 0x120a29ac3c90582 0x20ac40e88250736 0x192c00944838ff2 0x64c3cd81908027) (w 0x14e614885c88a6f 0xdee1b6837b0895 0x2a341f980e303ad 0x14a42a881691876)))) (q (q (q (w 0xb9437080e683af 0x75c14482c10586 0xb0e14d84ae8583 0x1f621f9c1130025) (w 0xc463eb85010622 0xf12257c889071d 0x10721e2c7cd03b2 0x6842668ac9108a)) (q (w 0x150e2c1855f0ab6 0x210c564888f0839 0x124c39c87370d0e 0x160c14885430a2a) (w 0x6dc1d482e6883b 0x124e2108bc085cf 0x1f5c28084370f99 0xe6c1698498886f))) (q (q (w 0x109c14c82c285a7 0xc64188826d0e42 0x1f5c3ec85830a02 0xb4e38082d28587) (w 0xa3414581b30025 0x19f424f82d28027 0x1f5c21e87cc85a7 0x1ed416189288623)) (q (w 0x4c15942c38f9a 0x127e09c826e8027 0x6ba0bcc1790ed1 0x13b20d7c9e5049a) (w 0x150e40684918922 0x1f5c278c4f10449 0xf5c26e85a28a8f 0x21243b981d901ce)))))) (q (q (q (q (q (w 0x110c60f80730b6a 0x1f5c2548891068e 0x12fc3b944dd8f9a 0xe441c9831b0a97) (w 0x26f416d835b071a 0x161c0be454f8006 0x24a41598595084a 0x5f63da8501086e)) (q (w 0x309423f84250a49 0x1f4a21bc39b0866 0x1c8433e87d702fa 0x108c0cf417d8632) (w 0x3ae0f780ea833f 0x4a0cfc19f0ed1 0x7ac494824d13d6 0xc6433e88190f7a))) (q (q (w 0x1a5a009c32f0c4e 0xf441f1842706c2 0xe4c1d9835d097e 0x147427e41ef86f2) (w 0x2a4421643b38272 0x1c74652826b09fa 0xa2c14686250dfa 0x13f2135c32f1262)) (q (w 0x13420b8c13902e2 0x42c135811b0226 0xba2089c4a304da 0xb7450d849902e6) (w 0x5ce267824f04a2 0xdca174c77b0eee 0x14642fc86d50b02 0x1dcc06f846d0a2a)))) (q (q (q (w 0x1243bb87671436 0x1bea1b9c7790ef6 0xd7c19684db084a 0x10021afc36d05ee) (w 0x5cc1bf43c18782 0x16443b2417393e6 0x1b0422b837a87c7 0x1c741f6437b80a6)) (q (w 0xe4c4ee43ed8c4a 0x1006039801d137a 0x2232212c54f00e5 0x1da2216c23709fe) (w 0x1cb451942018402 0x9b2236c3bb145e 0xffc4c944fd8282 0x1ac43a1897b08e2))) (q (q (w 0x70e29a80e70386 0xf420e4c1c90769 0x78e18c843303c6 0x1f6216cc1b305b1) (w 0x23f43e443b582c2 0xb6612582d887a3 0x263c69b817502d1 0x5c411141698a7e)) (q (w 0x209a0bac4a30226 0x245440f44718a56 0x1c0421783d489ff 0x5d4138442f8632) (w 0xe662c0839882eb 0xdb21d2c4270749 0x17943ba4427889e 0xd601a89828a33))))) (q (q (q (q (w 0x207a28eca3f13a1 0x3c43e588811852 0x108461487628a4b 0x226c12a818d036a) (w 0xf143ec425580a6 0x14d662c8432878b 0x114c22883a50331 0x1fd43fc84a3099e)) (q (w 0x66619786dd0fe2 0x1fc43fc89cb1719 0xd601a8c44874b 0x482229c1a103f9) (w 0x33c30c41219a62 0x94c3ca453f82c2 0xdb461283d1105a 0x14c44d86c117a6))) (q (q (w 0xc6439881290c5a 0x169c0ad877284a7 0x153e397878082b7 0x2f4c3b3827d0f01) (w 0x126c1c98a3e84fb 0x1b043b687670ae6 0x1dd424dc0d100a6 0x1ddc21b877e8aa3)) (q (w 0x1dc462c877b0b62 0x14c44d85db09ee 0x18641ae83190e02 0x6ac07881908aa7) (w 0x1e543a58791009e 0x56c2a941ab8f16 0x4842a880d501a2 0x4863ba855101a2)))) (q (q (q (w 0x1d9c3b882570ef5 0x4843bc80d10eda 0x11f43c041218aa2 0x486090877482b7) (w 0x56a12bcbe118b1 0x56e3bd87671746 0x11dc42e83e70ec5 0x14c44d825706ba)) (q (w 0x1dec09085db01aa 0x56e06a80d102b6 0x298c0ad812116a5 0x2f9a090c7750242) (w 0x12c0e382b918f2 0xe4c0bf404b82d2 0x30ec3b982ef1962 0x12c254825d140a))) (q (q (w 0x3440908043004e 0x7ac2a7876682b7 0xfe215cc1290c5a 0xbbe029889b1242) (w 0x1db21f3cbd30b25 0x316417742b98572 0x34415c8be105df 0x14443b343f982b6)) (q (w 0x169c13e877288ef 0x56c068876d03d6 0x11dc3c0415b87f2 0x6600c877084fb) (w 0x56e1fc815b14c5 0x12f42fa874d148d 0x14a4583804b1146 0x316417a43f98086)))))))) (q (q (q (q (q (q (q (w 0x12c427b85b10ee6 0xfe45e9837916a6 0x169409080d102b6 0x7ac38642f582b6) (w 0x16042c9876d0d8e 0x128410d8c3b089e 0x2c1c02580e71146 0x56c5a980d50086)) (q (w 0xae2025c2f50242 0x56c5a9804b01a2 0x2140e384c08097 0xaec0d0893482b7) (w 0x86e09e8a271a12 0x1dfc26884650229 0x1ddc3b383eb0272 0xe4c144835d04de))) (q (q (w 0x2b54613856111b2 0x2cbc074810d16a2 0x1de404281c7033a 0x18b4335804301a2) (w 0x14c44d85930252 0x484013876d03d6 0x43624d804b01aa 0x15a410d80bd0f21)) (q (w 0x1de40868769089a 0x1b74094865d01a2 0x14c44d8593065e 0x354090876d03d6) (w 0x99a086c49b0096 0x35424d810d04ae 0x64090802701a2 0x43624d80d501a2)))) (q (q (q (w 0x1dca08ac8db18b1 0xde408a85b10176 0x4345a980270962 0x16c462c41398242) (w 0x674690835c833b 0x43406a80270272 0x2f43b340278242 0x7ac3b4844d0ad2)) (q (w 0xd741c98b5302b6 0x1de408a876d05ee 0x484025810d0962 0x6408685a501a2) (w 0x1dd406880d5004e 0x12e10e846a804f 0x57205ec1030ed1 0x60c0ed41038306))) (q (q (w 0x4560c186c4821b 0x1da2084c1830211 0x26bc3b44121935a 0x56e4f187688273) (w 0x2a8a0aec183143d 0x2f2c3b4419d8306 0x76e4e48768838f 0x1da210dcc110ed1)) (q (w 0xbac3b4421d978a 0xae6597876884af 0x1da2175c1830885 0x36c3b440fb81f6) (w 0x5a60c1816881b7 0x1da217ac43b0ed1 0x17043b443eb88c6 0x10ee0c1895287f3))))) (q (q (q (q (w 0x1da2221c18315ad 0x60c29e423f847e 0x52e0a5876888c7 0x16720fcc18303f1) (w 0x2f343b444658306 0x11f62d5876888ef 0x1da224dc8490ed1 0x4143b44197832e)) (q (w 0x13064328768820b 0x1da2268c6f10ed1 0x60c245453d91e2 0x131626287688917) (w 0x48a14fc183053d 0x60c17041238306 0x153e4d0876885c3 0x1da2158c2b10ed1))) (q (q (w 0x11243b445518bfe 0xe061c087688893 0x47a043c183010d 0x60c0e5411f8306) (w 0x154e44987688397 0x1da214ac2950ed1 0x49c3b440c7818e 0x55e0ab8768824f)) (q (w 0x1da224ec49d0ed1 0x4bc3b441b98372 0x3860708768825f 0x1da22acc73d0ed1) (w 0x60c16040238046 0x60e0c181d68583 0x1da20e1c1c30ed1 0x9c3b541c98392)))) (q (q (q (w 0x14a013c0d9010a 0x9c3b741d78d82 0x9c0be87cc8ab7 0x3a40788ccc82fb) (w 0x4c33581a1110e 0x7ac10f81291252 0x176c2ad821f02fa 0x1576074866082fb)) (q (w 0x4a43358ad50216 0x6fa2b1c9790abf 0x18c428680550a2a 0x4d400680330266) (w 0x3c42c2886d0466 0xde42b181a910de 0x145c380867d03d6 0x2074094866b0cba))) (q (q (w 0x1f5c3f488131056 0x36254802702fa 0x1f9441881e30fb5 0x15601387e10fbe) (w 0x1f4c1e881e30f91 0x157a0bec7cd0f9e 0x5f4126821f0002 0x342ed84f700aa)) (q (w 0x27c06640018efe 0x1f1c006c94704ea 0x263c0998157004e 0x12a410f82eb092e) (w 0x34000854700ab 0x263c0ab8133092e 0x87c254800105d6 0x1dec0aa816e8003)))))) (q (q (q (q (q (w 0xfb2006c55b0002 0x1c840d981ad0516 0x93418c892904da 0x1dfc006877482fb) (w 0x6ce206838e801b 0x28543c484df005d 0x1f7c3a9801d0d92 0x6fe27b80270f8e)) (q (w 0x1d643c7890f005d 0x113c33f812b0f9a 0x264c23781bf0566 0xedc60e83ff0512) (w 0x7240d9839312f6 0x1dcc29484f706f2 0xbe000800d17c2 0xe4c1ce86cb1961))) (q (q (w 0x1f7c3ed84210bc2 0x72095c0270f8e 0x226c3ba84210696 0x9340dfc2250d0a) (w 0x1dcc294802f0256 0xbe000800d17c2 0x1a74095c1330c29 0x1e641c982ed0c72)) (q (w 0x1fa43eb81c30366 0x264a0e1c813004e 0x10b412e8393084e 0xc2419786dd046e) (w 0x204c40e81c30ff2 0x45f08773005e 0x156a017c00d0086 0x22e20e1c00d09e2)))) (q (q (q (w 0x6841db83d50512 0x12dc2668be7111a 0x72640e832f0dba 0x5ba0f1c28907a9) (w 0x1fe419786dd19a6 0x70c40e8b7b0392 0x1284000821f0ab6 0x6006802f02d2)) (q (w 0x2234227839308e5 0x104c2c084cd1326 0x1e02006c421063e 0x160c59d40018002) (w 0x1dcc21083aa805f 0x19fc461802f17c2 0x43b689f10522 0x1d42000c55b049a))) (q (q (w 0x43ba402f819e 0x35c3a840018efe 0x19f411287d3036e 0x9c3e383191252) (w 0x7261dd81b28387 0x1d2a0e1c1c30001 0x1e540db825d81ae 0x93449485dd01a6)) (q (w 0x70c00080270ede 0x10b20e1c3190cfa 0x1542a684e312aa 0x8943f081c90fb6) (w 0x19f436e81c30a52 0x40138319065e 0x9b406980ca80ab 0x9c2ad824d0387))))) (q (q (q (q (w 0x1e62000c0550002 0x19f42ee805581a6 0x43bf42ed8632 0x6dc06b87628003) (w 0xe7622d86768697 0x12c310808f0901 0xa3431280df0c0a 0x91c08c83d50742)) (q (w 0xd1416c876d0abe 0x4a431683190cfa 0x298c2d387730ab6 0x1dd43bd84f70002) (w 0x123c04783848757 0xeb21c2c0f10466 0x111c1f8820f011e 0x8b4119848f0152))) (q (q (w 0x3c402583d716ea 0x9c3e387e103d6 0x4a433583450bb6 0xcbc49880530d82) (w 0x21b401982288097 0x1292019c7cf0b0a 0xcc0f5828d070a 0x27cc16c837f0416)) (q (w 0x197418c867d0352 0xcbc49881290cd6 0xd1c025877b0153 0x169c3b982c502ba) (w 0x176c2dc84f70952 0x41d58a630002 0x8cc04689608097 0x7ac0788433184a)))) (q (q (q (w 0x1f7c3f287db1062 0x1b1c01387c70fc2 0x1a9c094866b0632 0x2a43b9408d80a6) (w 0x176c054c5b90b4e 0x23c30b408d811a 0x2343bd415d891e 0xeac27b804b14c6)) (q (w 0x4640d8404b8002 0x4a431684f70abe 0x298c025855b0eda 0x91c019404b8002) (w 0x7040d489f305b2 0x19f401387c70fa6 0xce094865d0632 0x9c3b780a90ef5))) (q (q (w 0x402585db09ee 0x1e02025c00114c6 0x13dc2ad808d8a56 0x1dea054c76d0096) (w 0x12c013876f0122 0xce05484f70066 0x582025c0270091 0x2054c7eb1062)) (q (w 0xce019816194c6 0x6c61bc8a190af9 0xf5c235841b09f1 0xc5c19685a70ee6) (w 0x1f343ec83b508aa 0x12a40d8837909ee 0x25820e0c0010066 0x8cc0318617011e))))))) (q (q (q (q (q (q (w 0x166401b81850c3a 0x24540d181a5048e 0x1e0435b86770522 0x6c40e081eb011a) (w 0xcc27b84a90ab6 0x18b433583190cfa 0x18e0b080010252 0xc8a08bc96f022d)) (q (w 0xe3c23c81170b4e 0x27342be83bb01a6 0x41bc838913c2 0x8ca031c03300c6) (w 0x23208bc13502ba 0x18c27b876d046e 0x18e2ad80330952 0x19dc01b8185022d))) (q (q (w 0x1e0414886b7122a 0x7ac2ad85a70ee6 0x1974335862d0eda 0x5a418c81290cfa) (w 0xcc00084a900c6 0x2ea000c00114c6 0x1fa43ef80338842 0xa3414583f2806f)) (q (w 0x19ac136810b15aa 0x144a031c1eb0252 0x93412582470232 0x18b4498852b00c6) (w 0x145c094832f0cfa 0x13dc3b6876f03d6 0x23601380010962 0xfc3b084c702b5)))) (q (q (q (w 0x1f1c4f587d2807f 0x2ee013808d0fae 0x2342ad89eb0ef5 0x91c14681d2822f) (w 0x26644f9832f0496 0x156c08b882b06fe 0x23400084b109ee 0xb0a05dc0bb03d6)) (q (w 0x87c2a387d7004e 0x45e2a080010962 0x310c06580cf0ec9 0x23411282b313e2) (w 0x9c08b85170cfa 0x45e2ad80bb0efe 0x1f5c2ad84f10175 0x9c10f85010386))) (q (q (w 0x1e0208cc1170ab6 0xb3a09ac22513e2 0xb043cc828f01ae 0x19f409a839d1066) (w 0x87c08b81190a2e 0x2ec04680270002 0xefc1c7408d8ab6 0xeec06b82e08177)) (q (w 0x2345a98000822f 0x2a605487de811b 0x27cc16c82470379 0x1694046411986fe) (w 0x105423340018002 0x9d404f80cd003e 0x87c2a781330846 0x10dc40b408d8002))))) (q (q (q (q (w 0x203441088250fe6 0x4d618c87010d8e 0x255a009c0131039 0x3d403381ad0516) (w 0x2b54585810b04da 0x19f416c81290cd6 0xc1412440678632 0xcd403385bd0852)) (q (w 0x1b1c0cc848d0736 0x15c42ba83e90632 0xd840f5832f1262 0x4c25183450dda) (w 0x554241415b843e 0x5c4319415b82b6 0x1fd4076858708fe 0xd840ad882b04e2))) (q (q (w 0x1b7418c86c7079e 0x15d41f483450dda 0x87c00984a30ae2 0x3b60f5832f1262) (w 0x1fbc0adc33500cd 0x15d407688c5101e 0x87c09a80130946 0xd14376832f1262)) (q (w 0x169c37940ed83d6 0x2c2209ac32f1262 0x91c3b98ca5083e 0xcd41b080670b4e) (w 0xfa409a848d184a 0x1b1c25185750ae2 0x7ac1a286ed0632 0x4d62dc832f1262)))) (q (q (q (w 0xe5412484510605 0x91c1cd8c251602 0x18c29387f105a6 0x16e418c86c7026a) (w 0x5d440c41358ef2 0x24c41a286ed0dba 0x4d43ba415d865e 0x3b42dc877902ba)) (q (w 0x9c2ed808d0ede 0x222076c76d0002 0x24945bb80c9062a 0x2ce4020803b199a) (w 0x119c07080e9012a 0x33c045801f0466 0x27c14480cb019a 0x4cc211827504de))) (q (q (w 0x19ac10f80270a9e 0x7ac00081290c5a 0x248201dc0ed0eda 0x13ac163884d019e) (w 0x11c418c87010f02 0x3b4013803b0152 0x94a044c76d0002 0x22441687f50a7e)) (q (w 0x9c01d80a908e2 0x6543b6800101da 0x3b401d80a908e2 0xd1437680270eda) (w 0xb5440c403b8002 0x207c334875a8113 0xe940d7815a812b 0xd14376821f004e)))))) (q (q (q (q (q (w 0xcbc49884a30aea 0x1db2064c1eb0002 0x43bc408d811a 0xca419a830e81c3) (w 0x28ec1f7806701ea 0x1c64652824d0706 0x1b7430e888b0cf2 0x19f416c83450dda)) (q (w 0x24c425185750632 0xa3414581eb065e 0x19f4159877e80cf 0xce403340ed8632) (w 0x24c410f801301da 0x1dca033c1eb065e 0xcbc49885a70672 0x19c3bb80f583d6))) (q (q (w 0x1db43b785db01c2 0x1f8a033c77b004e 0x1fac3f287db059a 0x32400941358fc2) (w 0x35c04a4013843e 0x11c401d801301ea 0xd14376808d026a 0x1db40008067004e)) (q (w 0x4c025829c8027 0x4e01d8001043e 0x256444581ed082d 0x289c2a28c448077) (w 0x1f943f181dd07ea 0x2b52025c21f0fc2 0x15a40788a2705ba 0x12c3e3408d83d6)))) (q (q (q (w 0x1b74094865d004e 0x41a286ed065e 0xe2c3e4404b8026 0xc041a3837d0726) (w 0x260c505870f0a6e 0x1f443e987d901e2 0xc6438087cf0c8e 0xcbc36e81290cba)) (q (w 0x4c00083450dda 0x208204ac0670096 0x12c00980010122 0x13fa048c09500ce) (w 0x3260f5813d011a 0x12c03380950122 0x4a432e866b0026 0x12c44bc80628027))) (q (q (w 0x19e5f487488097 0x4c3b685a50095 0x6a422c40918ab6 0x87c04ac3190cfa) (w 0x24a406789d281eb 0xa3c07a87951056 0x208207ac21f055a 0x7ac18c867d0232)) (q (w 0x17c208cc32f1262 0x145430b806b0732 0x18741e980ef0062 0xb64437818b10fe) (w 0xc64380867d0352 0x113409e81290cba 0x15a4146828b0512 0x16e408c877b03d6))))) (q (q (q (q (w 0x156c2ed84b101ea 0x40488013004e 0xea452440138eda 0x1f7c06787e50ea6) (w 0x18b453683190e02 0x4c3f581eb0252 0x43b680270fc6 0x9c53680d30122)) (q (w 0x404881290c5a 0xc6009876d03d6 0x1ae410852f104d 0x4f448a87a1014d) (w 0xc4035802703d6 0x244000876d0026 0x5f2018ca630027 0x6dc3ad806b899e))) (q (q (w 0x4c0b740919252 0x2440678176814f 0xc6433e821f02aa 0x1dfc01380130eda) (w 0x2462ed855b014e 0xc7a053c01317c1 0x10f400e8d01197e 0xa2c0538773036a)) (q (w 0x279449482b302da 0x20643f2880f1056 0x19f43b6821f0122 0x9c18c87210d8e) (w 0x29e06787488123 0xc40098b530121 0x6dc05380ca8123 0x1dbc0d7810b04da)))) (q (q (q (w 0x4048821f0ef6 0x2443c040a7804e 0x16e408387788123 0x29c00080130ef6) (w 0x2462ad876d0122 0x34c0e6806b120d 0x2d4c0a0826d05da 0x176c2ad876d004e)) (q (w 0xc4048821f0026 0x6bc14b826c8063 0x156c0188027043e 0x1dea035c0010eda) (w 0x16e43c08779020e 0x1db42ad803100d6 0x24a2009c0010026 0x44a018c8870aba))) (q (q (w 0x209440e84a30446 0x1504076828d0062 0x4a4335855b0bb6 0x24c41a286ed0dba) (w 0x43b681eb065e 0x1db42ad804b0026 0xe4c00e87748063 0x333415c8b510ac2)) (q (w 0xc6449486c70342 0x1dcc5a980430002 0x87c009803117c2 0x96200ec77f0ab6) (w 0x19f42ad824d01a6 0xc63b6801d0632 0x34c3cc89790bb9 0xc6433e876d0062))))))))) (q (q (q (q (q (q (q (q (w 0x9d200ec01d0ab6 0x3bc0c280df0c42 0xaa4017828b15aa 0x6940d181290cd6) (w 0x934136801d1252 0xd7c15d402f8ab6 0x135400a846112b2 0xd9c03281e50c4a)) (q (w 0x1f44323878707b2 0x3c456a8231110e 0x1504000821f120e 0x19ac126826d0026) (w 0x1bb419786dd0252 0x24a40d281a3068a 0x5424984f4802b 0x9342ed802f0456))) (q (q (w 0x4c18c867d004e 0x156c00e89290342 0xbe3018444802b 0x1d62018c55b049a) (w 0x9341548031019e 0xc600a855b003a 0x8aa025c4210889 0x19f40138031005e)) (q (w 0x542ad824d0632 0x34c12e40158efe 0x934154876d0bba 0x7400a83190cfa) (w 0xa3c02a401d8ab6 0x1f5c00a855b01da 0x2a7c2704015803a 0x9ac24f8222803b)))) (q (q (q (w 0x1b74094862d0946 0x24c40f583450dda 0x1ddc017c24b065e 0x542dc85db0a82) (w 0x156c070855f0026 0x169400a8a630eda 0x3c401a4031802a 0x1f8c3f081dd027a)) (q (w 0xcbc1a286ed0dba 0x19740468778806b 0x1ddc032c1290cd6 0x176c0008027006a) (w 0x5453180310eda 0x2afa00ac0150b4a 0x3b2018c2f90cda 0x9c3b6876f052e))) (q (q (w 0xbc40f4035802a 0x1adc0958914805f 0x44c031402f805e 0x1bb418c867d0cee) (w 0x156c238802f068a 0x4c2a0876d03d6 0xd42dc8001002a 0x32403288168027)) (q (w 0x1974013876d0ede 0x400a81290cd6 0x6940f940018026 0x42c11682310532) (w 0x19ac18c867d05c6 0x298c01a40138252 0x1a4416440018002 0x42d28034802b))))) (q (q (q (q (w 0x95c11e812e8003 0x17cc0048611017a 0x33406180c5015a 0xd1c0eb84ec805f) (w 0x1dcc0178a6712e6 0x12a423e84770b6a 0x1dac29e80cd013e 0x1154163402f8002)) (q (w 0x1ed43e087bb0f8a 0xd600080270f6e 0x20e40ed8315025d 0x33c0568009017a) (w 0x3f2031c0cd004e 0x18c0658a670126 0x36c01a853d019a 0xe3a017c027005e))) (q (q (w 0x1d3c00b830103de 0xb9c1c184cf096a 0x1f0c3de87bf0f66 0x9c3db87c10f76) (w 0xcbc36e83190002 0x5e01783450dda 0x12d40748301033d 0x1bd4406883f0706)) (q (w 0x24c407880b1026 0xcbc36e80170402 0x353c3b54017805e 0x1daa00bc0170002) (w 0xd62d9802f8002 0x16a40174017802e 0x13b200bc01700c7 0x24c402986c11412)))) (q (q (q (w 0xf5c1a286ed065e 0x1ae1a384ec80cb 0x1b04189877312e6 0x33404f802300a6) (w 0x353c01780170a7a 0xc4c00b408d805e 0x2461208b72802f 0x129c03f8041019a)) (q (w 0xbc100801712e6 0x325200bc035011a 0xe3c1a384fb0a2a 0x156a03fc3bb1466) (w 0x27c0d088b906a2 0x5e426e83b70266 0x7240d9898f019a 0x12a4017853d0a52))) (q (q (w 0x414057408d802e 0x13bc06e40a7910a 0x240af80ad015f 0x5c0138885014e) (w 0x19440640a78402 0xd1c15087cd0dea 0x196100877312e6 0x29e00b81c7014e)) (q (w 0xd6c50680911425 0x29c1dd8a3309a6 0x2360178017011a 0x1e62048c51f0f99) (w 0x1cc14a849500c2 0x2054299878e80c3 0xe4c1bb40a79026 0x1cc03088330f32)))))) (q (q (q (q (q (w 0x32c490855b014e 0x244b980ad068e 0xfc04f8017004e 0x2443b9853d019a) (w 0x12ba01fc02f011a 0xac3d1838707ae 0x26f42ac849b18b2 0x1dcc01f80bd1072)) (q (w 0x334254809f002e 0xbc2da802f0a7a 0xd542da88ee8057 0xeec0118a33071e) (w 0x5c29e80cd0056 0x192015c08d005e 0x234015846d0b6a 0xbc2d4802f002e))) (q (q (w 0xbc2d9802f1a9e 0x3340678a66802f 0x24c3a9802b812e 0x1f843f487df1316) (w 0x5ca01fc0270fca 0x203c40580619332 0x19618c87010f9a 0x48c24585db05d1)) (q (w 0x16d43b980cf04aa 0xc04b80cd0172 0xfc0328093000a 0x5c27b83190e02) (w 0x11043b14065805e 0x8143cc85b5019e 0x1943eb882b1026 0x1c04029889b007e)))) (q (q (q (w 0xfe01780170632 0x24276809f18c1 0x1dcc1628973068e 0xbc02986c10b6a) (w 0x33406980b880cb 0x1940018005012e 0xbc6a7803f005e 0xf7c1c98ae8807f)) (q (w 0x6a421f8a3b027a 0x204c40586f5101a 0x9c3ef87cd101e 0x5c19786dd007e) (w 0xe2c1c9811480cb 0xc841a383010c1e 0x1fa40ee813d07be 0x1f1c3f287e30fc2))) (q (q (w 0xc64380803f004e 0x1ce00b832f0dba 0x1f444108061102d 0x532030c3190e02) (w 0x34c06b876d106a 0xdcc3c0408d804e 0xa24145828d04a2 0x27cc1bf89990caa)) (q (w 0xc6438080270352 0x1cc01f876d0ef6 0x5c017809300ca 0x6a432a80548123) (w 0x1cc04887d71056 0xbc049801700ca 0xdfc07b818a80ab 0x29437d84da80e7))))) (q (q (q (q (w 0x206404482bb0146 0xa4414681e100e6 0x1db409e82730c02 0x19421e84bf06ca) (w 0x18404685b50ee6 0x1974029889b007e 0xcbc36e81290c5a 0x25c066809f002e)) (q (w 0x18602a855b005e 0x209430081e100e5 0x1843eb882b1a1e 0x25c066809f0ab6) (w 0x5c094865d00aa 0xbc6a7802f007e 0xe345a789dc807f 0x1fac2888a6080ab))) (q (q (w 0xfc3e38d4f022e 0x14c36088c10fbe 0x4a431683190e62 0x1860178027002e) (w 0x1bb403f81dd1a9d 0x1f7c03087e3068a 0xbc01f80271182 0x9440d1836a80c3)) (q (w 0x2b241a98475078e 0xbac40a82910cee 0x13dc2a080270952 0x5c6a780659026) (w 0xa8418c87310cfa 0xbc030876d007e 0x2e2c17d8b3480c3 0x34c08b85b50646)))) (q (q (q (w 0x1841dd8d4f071e 0xbc01f8017004e 0x1fc3238d4e80c3 0x1ce01f87d1005e) (w 0x25cc1a383df1a9d 0x2034405813d0b6a 0x29fc0458a1280ff 0x1dcc5c589cd0e2a)) (q (w 0xe3c6a783010b6a 0x1fc1dd846d1466 0xa8402986b3007e 0x5c01780610eda) (w 0x1fe4af82b680c3 0x343c3b181a7031d 0xf14067829e8113 0xc441fd8393089e))) (q (q (w 0xfc01381d9090e 0x14c44d85b50ee6 0x299a046c02f002e 0x12fc3bf409181a6) (w 0xa5c26c40a58726 0x27c1c7840d0042 0x334048808d132a 0x19f401f8061012e)) (q (w 0xbc094862d0632 0xa2445c8814814f 0x2945b783d50d6e 0x1dcc4de8017014e) (w 0x24404685b5132a 0x1840178097019a 0x191c4e3408d807e 0x14c44d8d4f0802))))))) (q (q (q (q (q (q (w 0xe4c1c683470fa2 0x1f5c2da8773097e 0xd1437680730f9a 0x1ce01f808d005e) (w 0x2340178425007d 0x2941c689bd0e5a 0xfc2da808d0ee6 0x2092048c061005e)) (q (w 0x2940488d0f00aa 0xfc2da8773137a 0x2341a286ed00c2 0xf92048c02f002e) (w 0x11c127828d01d6 0x4b41ea813d0c02 0x9dc406875900fe 0xe4c1dd83bf16de))) (q (q (w 0x265404b80cd013e 0x226c030803f0b6a 0x5c046802f00a6 0xb6c5a3809100e6) (w 0xc01f89bd1a9e 0x11e017808d00c2 0x11b440a85391019 0x204c1dd805480ff)) (q (w 0x1fc0238d0f104a 0xd1437680730122 0x25c066809f137a 0xfc4ca8017011a) (w 0x18c01a8061005e 0xde41d7857c802f 0x11e582838c807f 0x1dc202acaed08d5)))) (q (q (q (w 0x16d429a8061802e 0xbc2d4877b005e 0xcec21740738eea 0x12e203fc39b0352) (w 0x1c0436f84990312 0xd24267839f07ba 0x1fa43a985890a2e 0x9c3e387db0fc2)) (q (w 0x19a046c773002e 0x19543cc4067899e 0x19c3b840918696 0x1cc06980910eee) (w 0x2343b685170e02 0x35c00b802f0b6a 0x29343b8406780e6 0x22c046ca7f00e7))) (q (q (w 0x8e01180088123 0x16cc03180670ef5 0x9f43b64067805e 0xa4422f8674814b) (w 0x1db2053c6b706a6 0x27c11b80cb0b16 0xfac4b680cf019a 0x4cc2548017004e)) (q (w 0x19c279802f09de 0x57c10b8c8c815b 0x2e60338ccd038e 0x33c06582a101f9) (w 0xbc05e80ad0172 0x9c27784f3199a 0x5c11b40ad80ce 0x1b1c0f440b980ce))))) (q (q (q (q (w 0x2e418c80c3802e 0x2dca05cc0ad0952 0x31600180bd02be 0x71c06282a10ee9) (w 0x31605c802f00ce 0xe4c394841d17f5 0x31643b6835d0ede 0x16d400b8067004e)) (q (w 0x1d1c25a40c9805e 0x19d41d983610146 0x203414883530612 0x204c40588150dea) (w 0x3243e687df0fde 0xbc01385b50ee6 0x1b7c18c87310cfa 0x31400b83491352))) (q (q (w 0x3ca051c0ad0172 0x1f1417587bf0d72 0x1cc44d4847f014e 0x145c1a4867d0d8e) (w 0x1eec3dc87bd0f86 0x401387b70f6a 0x600b84a900ce 0x9c3f48d5f0111)) (q (w 0xac1504089802e 0x27e4406402b8002 0x1f7c3f780650dea 0x19f403380270f9a) (w 0xd244d483190e62 0x5a40614027802e 0xac18c84a900ce 0xd3c66c4065804e)))) (q (q (q (w 0x22421084bf0ee2 0x1974013802b00ca 0x42da87730252 0x34c01a80170146) (w 0x5c11b80a48003 0x425481290c5a 0xc6439880530d82 0xdc43b3401780ce)) (q (w 0x1de43b685b50ee6 0x14c3608061002e 0xbc2d9802f0002 0x5e01487728003) (w 0xbc6a780630001 0x52c17a80e68003 0xa61348000804f 0x13f2015c5d10a75))) (q (q (w 0x218c15d402f8512 0x18640680359016 0x2031c1f50001 0xabc000406583ee) (w 0x2260a8800080cf 0x2051c1590001 0x2dc00040a58c9a 0x2b613d8000814f)) (q (w 0x2058c0b10001 0x9fc00040b5816a 0x2e61418000816f 0x2061c2850001) (w 0xad400040c58502 0x32e14380008193 0x2008c0110001 0x53c00040db8556)))))) (q (q (q (q (q (w 0x38613c800081bf 0x2075c8d10001 0x2b3400040ed9596 0x3d65aa800081df) (w 0x2028c0510001 0x67400040f7954a 0x41e0148bd6820b 0x2089c21b0001)) (q (w 0x52400041158796 0x4ae56d80008233 0x2096c029028d 0x2694000412f857e) (w 0x4f646a8000826b 0x20a3c93d0001 0xfe400041499946 0x53666580008297))) (q (q (w 0x20a7c43b0001 0x35140004151847e 0x5662e6800082ab 0x20adc6410001) (w 0x142c000415d83f2 0x586232800082bf 0x20b4c68f0001 0x1b5c000416d8f62)) (q (w 0x5c623d800082df 0x20bac5230001 0x130400041778526 0x5f6268800082f3) (w 0x20c2c71f0001 0x1b8c00041898bd2 0x1c60388000832b 0x20ccc4c50001)))) (q (q (q (w 0xac4000419d9196 0x68e2a88000833f 0x20d6c4490001 0x15c00041af91ba) (w 0x136026800080af 0x20d8c3810001 0x197c0004087810e 0x6d60e580008367)) (q (w 0x20dec5530001 0x49c00040c7818e 0x1be0378000824f 0x205fc0bf0001) (w 0x84400041c184b6 0x71e47080008387 0x20e4c2630001 0x81c00041b98372))) (q (q (w 0x655980008397 0x1e52009c0290025 0x1f94407882d0102 0x2062da80568053) (w 0x8620e6c2270485 0x20f440a41d38512 0x7662818ccc83af 0x44a0edc2a70edd)) (q (w 0xac05b41dd930a 0x10cc3c5402b81ea 0x1a1c0b840f58546 0x20cc3f58129049a) (w 0x20415041718f8a 0x11c41d838e83d3 0x115c23540478946 0x7be06a859a83d7))))) (q (q (q (q (w 0x12a0f9c06f092d 0x7d63fc87db05be 0x20943f189630095 0x1dfc037854a83ef) (w 0x55c0cc838f0726 0x2c942fb41f98eea 0xf6c07385310afe 0x4d609a80b700ca)) (q (w 0x101c36f84bb1039 0xc5c22e83490842 0x2314085417182e2 0x24840d681710fbe) (w 0x4540b680e9026a 0x6840fc81dd0942 0x72404f80b10b8e 0x1bc3b980a502ae))) (q (q (w 0x24241ad40e983e6 0x317c037838d0bd6 0x129c0ec8c5f007a 0x14740c6403d80de) (w 0x14c17b83930d82 0x1dcc490806f02fe 0x38401e80b1013e 0x1bc253801f019a)) (q (w 0x3a40cf854f1266 0x135c06241358eea 0xcdc20781e10b12 0x33462c81410116) (w 0x1bc02986b30ee6 0x4d43b581c102e3 0x7d415e83c2831b 0x1dcc09980e103ee)))) (q (q (q (w 0x6b604f80530d82 0x99c57684ef0a09 0xc643638421087a 0x7de22b8bd483eb) (w 0x7d441287f90f32 0x63404f80b1035a 0x1dcc02986c10ed6 0x704074813500de)) (q (w 0x7bc0b840e98eea 0x4d407483190d8e 0x4d405882ee826b 0x1dd403780e90ed6) (w 0x22c62c848081d3 0x7a43fe8107019a 0x41e03780811a9e 0x1e3209ac6450541))) (q (q (w 0x5c640087ed03ee 0x3720c6c1eb0f15 0x6341cd877b0ab2 0x14c360817102fe) (w 0x2405e8d4f022a 0x27c05880a7016a 0x41c042806f026a 0x12d42dd8368826b)) (q (w 0x128c36f83d7069e 0xc2440683491a9e 0x1fbc0a887fd1016 0x1bc08381351026) (w 0x1cc0e240e981d2 0x7c25340738ee6 0x67c06681c91266 0x244066410780de)))))))) (q (q (q (q (q (q (w 0x4d602986b30123 0x298c0378773020e 0x77a0d6c0e902a3 0x143409085570372) (w 0x5e40b680a50952 0x5e41c7805b14c6 0x29c01e405b8332 0x1bc23587728243)) (q (w 0x384090892114c6 0x27c074805b0a9e 0x16e0d680a70162 0x1d9a090c2f30f01) (w 0x2c40dcc77b05ae 0x11aa0f4c3190d8e 0x39a0f5c0ef089e 0x440f581e90936))) (q (q (w 0x3ac058809f031a 0x5620f4c06f0ee6 0x21c407781b703c6 0x18641b6844f046a) (w 0xc6436381b8836f 0x3a40e081e9015e 0x16c058809f031a 0x16e0378773035a)) (q (w 0x16c057c92108d5 0x6b4058809f0ee6 0x1dd40748a6300de 0x333202dc0e90b52) (w 0x3a649b893b024a 0x30619f80c103fd 0x27842e785cb0061 0x1dfc1ba87488063)))) (q (q (q (w 0x1dac092c77b0ede 0x31bc05b41ad81ae 0x77c07681390346 0x5e41c78aef0776) (w 0x2940cc811502da 0x492076c0d701b2 0x153c070803d08da 0x1dac06c80d701da)) (q (w 0x41e02d819f020e 0x36463781d3016d 0x2940ab8113022a 0x6b205bc10700b6) (w 0x52a083c05b01b2 0x862089c1270936 0x16c089828901b2 0x17ca089c1f3020e))) (q (q (w 0x68407483c900f6 0x39c032876f0216 0x86414480090936 0x31c05a80a70956) (w 0x44c08380d90282 0x19602d81f3016e 0x266c0e480ed03b9 0x1ee02d806502ae)) (q (w 0x1acc048c0910ee5 0x54403240b780a6 0x3a606c805a818f 0x1dbc0a283630eed) (w 0xf5c23581c50d42 0x76407081a1007a 0x153c531876b0602 0x1bc3b98933094e))))) (q (q (q (q (w 0x1ec05380b1013e 0xf606380e900ca 0x1fcc25183d706d1 0x19243bc40ed8fe2) (w 0x14ec2c0820901da 0xd244d4813301c2 0xf404f80530d82 0x1bc3b980c700f6)) (q (w 0x65a076c05b0362 0xb9407380090342 0x1a1c015828900ce 0x29c0d880ed0252) (w 0x3a404f822f016a 0x1bc063807b007a 0xd34350402b80b6 0x1b043b8846b09da))) (q (q (w 0x7ac07340e980a6 0x6c401580090936 0x27c02d877301d2 0xf405a80a70162) (w 0x1bc032807b018e 0x1e2405587ea8057 0x298a01ec7e30fb6 0x32a015c0650056)) (q (w 0x2f400440658256 0x196038806480f7 0xa241ea81a103f5 0xc9453787ec8157) (w 0x22cc088844b08ba 0x2f602986c1089e 0x333412181a10991 0x19140a481bc818f)))) (q (q (q (w 0x41e06580ed8056 0x71c09e823b16e5 0xac32280ed020e 0x3334193803c820f) (w 0x353c0408245039a 0x3844b681bd04ae 0x2140528011015a 0x2d403d80b1013e)) (q (w 0x2960158107014e 0x8e05a80a70045 0x29c0378081094d 0x5a410e81ba8227) (w 0x456042809704ae 0x2d403d80a516e5 0x2960158107014e 0xa2406980ab0335))) (q (q (w 0x7246a780850186 0x3ec02d80650efe 0x19601580a501da 0x1940318027038d) (w 0x9e052802b0c8a 0x1ec056896d018d 0x27c11780a7016a 0x44c0948687010a)) (q (w 0x353c013806f0046 0x3aa011c02b00b6 0x1ec011817d022a 0x29401380a7016a) (w 0x8e01585a90056 0x39a013c0ff0fd5 0x442015c52902be 0x24841fb405b9242)))))) (q (q (q (q (q (w 0x205441e80fc80c7 0x4424e800880cb 0x4605a80a70046 0x440378119017d) (w 0x2d4c0378023017e 0x149445e40118046 0x1be4fa822c8047 0x1ee2aa817b0acd)) (q (w 0x2960b3864f0259 0x2ae0f282470459 0x5205fc34306c5 0xacc215840b0662) (w 0x56126867d0e42 0x16bc08d81370039 0x2940c5401d8b0a 0x6a44f9886f0496))) (q (q (w 0x6d410a8d10814b 0x3c41f240c381ca 0xd2445a818e818f 0x3ee0c0815881db) (w 0xe3a00ac5830029 0xff417f897b0666 0x17d42f8836f164a 0x14a40e5889101c2)) (q (w 0x4ba07ec4a9131e 0x64c0d081330182 0xe340b240ff8322 0x3040af8a3d0cf6) (w 0x1e405681ff04ca 0x47401d4079810e 0x3c0c389290216 0xcbc36e8d091262)))) (q (q (q (w 0x3c405580bf026e 0x832007c1290cd6 0x934443823103da 0x6440d485df003a) (w 0x19ac32e80ab001e 0xcac05f813f0252 0xd8c19786dd1a12 0x14843f4400f81e2)) (q (w 0x19c274401d8fbe 0x19e1ab81548077 0x202c40781731025 0x1faa055c3190e02) (w 0x3240c1401d803a 0x140ff8104815b 0x167c00440bf8006 0x1c5fb8104820f))) (q (q (w 0x4405f8011020e 0x1d9c0fb8774817f 0x2fc04f87710ef2 0x14c3608405019e) (w 0x3b42458cee817f 0x62406281330512 0x2fda062c83503fe 0x3140038105000a)) (q (w 0xa240c240c58022 0x169409a89608217 0x258401d80be8227 0x31241bd8766817f) (w 0x19740c580ed117a 0x2d2a08ac1a90252 0x1dec3b781150266 0x2fc089809f014e))))) (q (q (q (q (w 0x16942548011019e 0x2fdc0ca80dc817f 0x62409981fc8227 0x440ba8113000a) (w 0x44c01d80c48227 0x4405f88350b4a 0x4cc0db8aec818b 0x31405881fd06da)) (q (w 0x2fc41a8619023e 0x16a42d289610022 0x7fc0728102817f 0x2fc2062c14f0312) (w 0x2fdc0a740e582ea 0x27ca08ac0110227 0x42e3bd876f0216 0x167a05bcbef016d))) (q (q (w 0x42c08cc0090b4e 0x1214406411b8022 0x169405b811a823b 0x1ebc61281d6816f) (w 0x14c014889b13e6 0x2c4014c9210152 0x2fc00880b7013e 0x184c3b340a98b52)) (q (w 0x118a05bc7810ef6 0x240c4817501be 0x169405480110b4e 0x27ca05fc0110216) (w 0xd6c3bd850703ce 0x176206fc0110772 0x654122833d0ba2 0x374091891b079a)))) (q (q (q (w 0xe440c4801101be 0x1a1c05b40df8166 0xa9445e410b8252 0x42c067883507ca) (w 0x1dbc099896f01be 0x14066801f0312 0x442d280bf0006 0x1543ef40bf8152)) (q (w 0xee40f8860c80ab 0xe3206fc0110726 0x27cc14480df00d6 0x14c36080110ef6) (w 0x1dcc02a83190e02 0xea4256879080d7 0x29445e87cb01e2 0x296094865d0d0e))) (q (q (w 0x18941d086050059 0x7fc0b081630eea 0xb6405284f70076 0x4a434387730632) (w 0x122c10582890b4e 0x226c0e785a50246 0x21c4235402d80a6 0x1ac01640a5901e)) (q (w 0x2940d480b50152 0x2c42d3877300aa 0x2bc00880bf013e 0x27c05885a70ee6) (w 0x16c5a9017e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139511322582794408),(6,76473450479681262699864120),(7,307043890308155385179651104815),(8,46),(9,309519466605533047057358880806),(10,8356662278288558858673715763666984),(11,16175079510),(12,1135020366265188449),(14,9298276029015389823040),(17,58491143576037158985285797811373596711),(19,856730676596186557962866892826),(20,623994323614077728408344059930),(21,9335137998011389788328),(22,1121528263644545139),(23,1116998273389215809),(24,1139547611097473241),(25,4464630035876462387278),(26,5111761502069724887965917648781354),(27,614085966415514729926296715328),(28,12175328513094859710491),(29,1139547611030438069),(30,76170960639795220900741146),(31,1139547611097555151),(33,139104395567159),(35,7261726632733512488302098630140007),(36,15101255872),(37,9334597490184097898552),(38,16980295873),(40,869288196906827891),(41,428),(42,67706930150768307878756378),(43,117661637206151),(45,104581381564570659382288410),(48,623994323983120713863026966570),(49,138553498763352),(50,76171477229694078061273184),(51,129207784562827),(52,1139547610761928917),(55,11438017184404234190895),(56,139103321907373),(57,1035945575864483862),(60,5132046387552089880959766610960399),(61,626472622134709627167352119411),(62,76473450479738445626982515),(63,4169423581151966535727),(64,13893034119),(65,1139547611097399374),(66,1581239),(67,76473450475217250927140911),(68,15772000427),(70,12618608887589044412438),(72,12618608891993198379123),(73,9150666050926625734753),(74,1116992770729844783),(80,9187564032779678744752),(81,15771984011),(83,1269899),(85,5030631862445970575361703676485679),(86,5132063720829809807808133382168623),(87,9298167905235770204186),(88,1286299),(89,13893214406),(90,1269907),(91,11807051246232075247663),(92,12617859226),(93,132505044304017),(94,626465670110180506147328573446),(96,7121262966002171396211),(97,9335133493863415980079),(98,70728875755933253222948911),(99,463901001410535466),(100,16980091037),(101,11946770586),(109,16980123837),(112,12684976283),(114,8670938088629267906675),(116,76170960639775426940166170),(117,1269894),(118,26391433527310),(119,139104932823221),(121,13355960682153647923242),(122,927827292729385048),(123,139101174317210),(124,1117015863360159837),(125,623994324019996164526555086963),(126,9335137998015281979507),(127,6125914156300068939288627470712846),(129,1053936882281431087),(130,9335106441476708581423),(131,963870386151374982),(132,38219666114402621502951143650423267375),(134,1080969475564634159),(135,932356185755148434),(136,1558308699163516954),(137,1053926984462155823),(138,128653196345478),(139,5132063720829809780794784303964207),(140,1121496373109342342),(142,4746638479152508505159982834442287),(143,4868347825001918953385699486392367),(144,138542827569181),(145,1080943079768653871),(148,432),(151,139101174382762),(157,76171477040500557950410799),(160,136352328237113),(161,8634085146068742012954),(163,846777345595490438),(166,9298023803246062305434),(167,1053940179675463727),(169,240187269430939493262109589510),(172,846776797584769139),(173,100616723710103),(174,9335106444225487724591),(176,1053945678844493871),(181,856712541380690741919704678426),(183,12617703571),(184,856725237242064896876257919002),(186,1058445978326098035),(187,139103322087597),(191,9150593952644885831760),(194,12617728147),(196,819748601005752435),(198,62265435612271689178136602),(201,1360112928808026126),(205,76169410888074012515631164),(206,139101174382746),(213,6125881981042496839604277747245084),(215,139104395952301),(217,12148097178),(223,42041724011791175732443247195235745847),(225,16980435137),(231,106394327572149130518200374),(232,59489240974877389944358554225391034390),(237,136352328237104),(241,12684107824),(251,12765628837498754146330),(254,69520835506133846121111594),(255,819754100241612915),(257,9335169526510873321587),(260,63779392643122),(265,9298023808193931870364),(268,136352328237116),(272,7464540824947335871627681333772336),(274,96723400707168341942870071),(279,70730056581766438481035290),(283,1139543212648317134),(284,8855473062466562695215),(303,131948375310384),(304,36574249231379232423362566),(306,9335043393282626437235),(307,927827294809759832),(310,4362567736),(336,1117019163707097185),(339,136351656190000),(340,35737886384145),(357,103371422682229364935557142),(359,96723215973965195295293487),(360,235851418779674),(370,175926223011888),(372,7464521014880481663909830957965369),(376,114363102224523),(377,68723839205405),(379,6510313560),(387,68725986967626),(389,1441220604597829661),(390,9335137998013873062076),(396,413),(407,420),(416,100615649837190),(418,416),(423,517970587902730319),(430,6510280784),(438,6510313552),(447,62126769504303),(452,132506923425997),(467,1747449987371507729),(471,1121528814138679501),(478,8301976199303757439023),(480,76473708761182573151199346),(496,117661905338483),(497,623965305704486135588133920810),(498,26391433527334),(499,12987642848257789526113),(513,75263749811297729922900116),(516,79169199734831),(520,1540278906820018198),(536,1711436585126035516),(538,1121525514932789455),(540,6774938895399978805198602399047727),(545,7084346955458032042031),(547,190221686292554),(553,69520835506151994505420842),(565,63228093325338),(576,63227824889878),(578,34760565381070958293868591),(581,1080943079768686639),(584,856722214631958100619775631386),(586,193520556802128),(587,1117019165787865203),(588,1657386792259289136),(596,15436898419),(598,6510215197),(609,1058469621718966407),(626,12885360688),(627,8707800057076181770287),(630,1558308698827866138),(652,193530959757392),(653,9335169526510537777267),(673,856725237610999755810393481242),(676,59489078611643519304379446552884011050),(682,9335169523759611019379),(702,9335174030111171772494),(713,1585380328196546652),(717,1585405621125120097),(719,117659959246987),(727,463901001343385614),(754,193530958717008),(755,856725236946808882765188481050),(780,1080987069696835665),(802,12282183815),(814,3547439),(821,3547447),(835,3547457),(845,3187019),(851,3514703),(857,3514711),(864,3514715),(878,3449191),(886,3416427),(889,916146359718095016716139085874),(917,28724166703),(1048,8855365002463449587776),(1050,1080969473349263407),(1080,1080949679992873053),(1086,5756032738067560767504),(1088,8855473083357954695207),(1101,3514721),(1113,139103322218696),(1118,8486511180284925698087),(1133,1761382),(1161,9150670557827942449320),(1168,138553498763357),(1173,127007553347719),(1176,3449203),(1185,118211393175687),(1191,79169199677487),(1206,12282159242),(1207,114363102060679),(1209,1035945575932575878),(1215,14429667475),(1216,1261591),(1226,1499200),(1229,2040035),(1230,15235211379),(1231,1859767),(1235,604181238061297200779339464850),(1237,139104060407989),(1246,132505044328583),(1259,11208441991),(1267,76473745650166570851860680),(1273,62126769537071),(1279,1053960524197347463),(1305,132506252337354),(1329,2039922),(1342,1067482318263410859),(1343,1540294300318351382),(1344,129207784521837),(1364,132506990739537),(1398,864776896872423488),(1426,121509860958346),(1445,1058470171071824010),(1449,1892466),(1459,132506252337350),(1513,138548934877277),(1514,1558304301116940314),(1520,1761394),(1527,14429667463),(1531,98416626581638),(1550,1139540462124204220),(1564,1085491220020134100),(1572,8486430115490425069607),(1580,136354475982937),(1583,128656753631370),(1584,12282183827),(1613,9335137998015349260457),(1616,1013430876934668495),(1655,7600923328665922953231),(1703,1499250)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2545478 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1dea035c1750011 0x256008876f012a 0x2a64ca80a5805a 0x1fc3fc80330fd9) (w 0x16d43ba80930962 0x2a4052802d0022 0xa240a3407f8ef6 0x2e205fc01113e6)) (q (w 0xb2c1ae839305e2 0x2fc066808b18b2 0x27cc35982890b6a 0x1fc016801100a6) (w 0xca054c0a50152 0x20ac40180930962 0xde405485b5101e 0x1914052802d00fe))) (q (q (w 0x2bb41b64033814a 0x3d203fc7df1062 0x1244055409398b2 0x176c2d980930ffa) (w 0x16d402980290d82 0x1fc052809f0022 0xa601680330162 0x203c415887104c1)) (q (w 0x2c404f80290fea 0x29c05a80090016 0x24040802d0066 0x29401980a7016a) (w 0x1ddc07987788053 0xb61a286ed0ee2 0xf5c22a8153088d 0x1e040478397069e)))) (q (q (q (w 0x17943b587710eee 0x226c36086b3011a 0x8dc3ba803380a6 0x1de203fc5a51336) (w 0x2363b58777090a 0x1dcc19789310de6 0x1eec08e880a811f 0x41401980938fde)) (q (w 0x1fc2d2808f03c2 0x1c02f85a70ee6 0xce01480110232 0x1e043b3830b0edd) (w 0x226c0a0859b019e 0x23e094868700a6 0x1ac0c481330059 0x3e2016c1070b62))) (q (q (w 0x4ec17b800d015a 0x25fc62c87730282 0x4401680330052 0x125c0168007022a) (w 0x1dd4016803312fe 0x1ddc0e8876a801b 0x19ac3b980730ee2 0x260419786dd0252)) (q (w 0xb62d385a50022 0x5fa019c5af0fc1 0x14a405684bd1552 0x1ce0148011046e) (w 0x2963b98c590275 0x29411b80730951 0x440168bef0ee6 0x44062800d0052))))) (q (q (q (q (w 0x1dd400680050006 0x16a42d982a0801b 0x267c11b402d801a 0x34322802c8153) (w 0xbc0b7400d8eea 0xdc017c0cd005b 0x25fc3b984970962 0x1ac1bc83890afa)) (q (w 0x1d2201bc029001a 0x28417d83230176 0xa2417281a1034e 0x34008816f0ede) (w 0x28609486870052 0x332055c1e30309 0x1ac2d283af0142 0x2860728029001a))) (q (q (w 0x1dcc050802f0039 0x76035803701ca 0x226c28c80c90619 0x2ec1c980dd00a6) (w 0x26f4066801f12de 0x76014800d003a 0xbe05d84150199 0x169c0a084090edd)) (q (w 0x340148011005e 0x1c03a814e805f 0x740178011013a 0x14062402f819a) (w 0x740178003006f 0x1040ad401d8022 0x25b4017c5b312e6 0x33400e800d0136)))) (q (q (q (w 0x192006c01d0c8a 0x169c2d880fd011e 0x76014800d0162 0x1cc3dd82251025) (w 0x1a1c058809f00aa 0x3400e87730252 0x27c02d80290b4a 0x1dcc02986c10162)) (q (w 0x2ba02dc00d003a 0x743b9805b01fa 0x34058809f0052 0x1dd4025877e803b) (w 0x3a411787730282 0x27c2d285b10ee6 0x12e00e800d0162 0x1f7c3ed816b0fc5))) (q (q (w 0x1ddc251800e80b7 0x1ce2ed800f8ef2 0x1ee43c281f70f7d 0x1cc02d40758f76) (w 0x2c402986c100ea 0x169c047405b813e 0x2c402d89210286 0x2340c6405b813e)) (q (w 0x14c36087730a86 0x4400e804b00b6 0x7600680b1013e 0x19417b85b518b1) (w 0xa405485a91242 0x12e00e800d0162 0x5c202dc5b50039 0x14c360814308d6)))))) (q (q (q (q (q (w 0x940ea805c80e7 0x5fc1c9848904ce 0x9602986c102e2 0x17640684910ff9) (w 0x428d80450049 0x2f4c0d785a90206 0x3ac039844f00ba 0x12c02d80530d82)) (q (w 0x27c0148011003a 0x7600680b1014e 0x192012c0eb0019 0x226c07e8921092a) (w 0xe3c029835b0726 0x169c18d80b30722 0x2c405380250b62 0x96014801d001a))) (q (q (w 0x30741df8289059d 0x3f4294803f1256 0xe42022c9bd0022 0x24ac18e83b106b6) (w 0x12c007876a8097 0x29c00885db008a 0x3ac05781290d0e 0x27c014877300aa)) (q (w 0x9400e800d0162 0xa402b80ea8053 0x36006801d004a 0x29200ec08501c9) (w 0x9604285a50386 0x3400e80298022 0x35400c811e808b 0x2143b9804d01a2)))) (q (q (q (w 0x125a025c011001a 0x1dcc022804b00fe 0x214035805f003a 0x7fc0ce4045801a) (w 0x32025c0850186 0xf9c030405581aa 0x226c02880d10266 0x44006804b00a6)) (q (w 0x12e2d8804500aa 0x30409980d508a5 0x214008808701ee 0x3441f3877480a3) (w 0x35400680531136 0x1142d8804b00a2 0x32025c97f001a 0x166c04940298052))) (q (q (w 0x1b1c02680d50052 0x21402587730632 0xa600680450022 0x13c0c9404597de) (w 0x1d6445e865d0097 0x9400c81290fde 0x1406881890266 0x3540428045009a)) (q (w 0x6600680110052 0x1d6445e804f01fd 0x73c0d584ad0fde 0x2d405882370c32) (w 0x1974029889b0952 0x642d880110252 0x9600680d5010a 0x1fbc3ac88bd0095))))) (q (q (q (q (w 0x24845a581330b26 0x12a405880a7004a 0x4a432e80531136 0x21400c85b10022) (w 0x562012c00d01aa 0x21406185a700f6 0x113c5ea402981b6 0x21c07f82651892)) (q (w 0x1b0404f802900f2 0x214094865d00a6 0x24842c981428053 0x35401287790052) (w 0x442d880531136 0x2d4058809f001a 0x2bc3b940258032 0x27c0588025009a))) (q (q (w 0x3200cc00d0032 0x43a00ecbef003a 0x21400480cd0082 0x6406d818501ee) (w 0x15243af4025801a 0xf941b680590472 0x4cc01180350326 0x62449081cf0082)) (q (w 0x14c44d80d10012 0xcbc36e81290cba 0x35404280110ef2 0x16c4012800d0032) (w 0x11a011cbef003a 0x1b741b688db0726 0x24840118775065e 0x2fbc012877901a2)))) (q (q (q (w 0x25fc0068019003a 0x4bc2838554803b 0xb44029402381b6 0x38c0ff80231242) (w 0x250c1c783470212 0x16c404c831b01aa 0x21400885a701d6 0x2c404f8019001a)) (q (w 0x3aa011c01d016a 0x74053802313fe 0xe4183401d8032 0xe9c1eb81110d36) (w 0xdb43c0841b0746 0x1d243ba80530d82 0x13dc3b9837900c6 0x35400e804d1242))) (q (q (w 0x6600680d10032 0x44c011c0850b3d 0x3400e80190022 0x4400c8023006e) (w 0x6600e800d010a 0x6404f80b1015d 0x3400e804d0ee6 0x662da80e4801b)) (q (w 0x1fea00ec0d70019 0x1fa2011c7eb07c6 0x20d2012c02d0336 0xa625481fd046e) (w 0x4401485a50431 0xb62018c388053 0x113c5928a810861 0x7f420c8835005a))))))) (q (q (q (q (q (q (w 0x1cc42d284a90902 0x22c0068319004a 0x44011806d00ee 0xa240998029029a) (w 0x2fdc06681850196 0x1ac0ba8773003a 0x56c06640198032 0x6463080090146)) (q (w 0x84a00cc00d01a6 0x56428680fb0a5a 0x1dba011c1b30196 0x50408b877b06fe) (w 0x1dba012c00d0022 0x9401f88350156 0x9600680d70022 0x1d3c3b280150ec5))) (q (q (w 0x2ac1bf82a9034a 0x12c42d281410ede 0x31c3f040158632 0x139a014c76b0156) (w 0xb600883bd14fa 0x12a401181330052 0x35c0088025002a 0x34c00c806b001a)) (q (w 0x26740334015801a 0x5600c80150682 0x661538cef01d9 0xaa4136887d0ec9) (w 0x41c024800c8047 0x940038114804b 0x16cc0484007802a 0x1dba012c0530d66)))) (q (q (q (w 0x253c17940238046 0x92014c7810ece 0x9600680070092 0x574004802f0199) (w 0x9400385b50022 0x4844ca4009802a 0x2d9a00ac8350ece 0x34c53f80150602)) (q (w 0x14c35980cd0116 0x1c2da87730012 0x44006802501ae 0x7f2004cbef000f) (w 0x33bc0194015929e 0x4400ac0150f6e 0x4cc00685a501ae 0x9600380050312))) (q (q (w 0x1a425980b70fc1 0x220424c83d70822 0xf9435986870e02 0x141c02981290632) (w 0x25bc1c883930776 0x130c016808b003e 0x4cc01280cd01a6 0x1400885a50312)) (q (w 0x243b9800701ae 0xc00880c5001a 0x62012c007000a 0x68400c402d906a) (w 0x125c4d580e71936 0x24016852900fa 0x6240448133004a 0x3400380d7000a))))) (q (q (q (q (w 0x50401140198022 0x4406980190047 0x66012800d01ae 0x125c26584cd04bd) (w 0xe4c1dd83bd0a12 0x33400f896f0722 0x440c4801913ae 0x240038005001a)) (q (w 0xc00880c5004a 0x1c3228007000a 0xc06c800c8007 0x52002c0eb0007) (w 0x16942548b4b0266 0xc05380110b52 0x20d42724007803a 0x38428740098282))) (q (q (w 0x1f41ac89ab0aaa 0x4400482030a52 0x1c00e8003014e 0x10e44154015801a) (w 0x48c2da82e90ee6 0x1a9c38082210916 0x2a441a872b0632 0x442ed80150b66)) (q (w 0x56003801d09ee 0x1e2200cc0b10045 0x1b04014801f804e 0x642da87730e56) (w 0x4400e8007002a 0x1e00180b1013e 0x169c3b9800f0bcd 0x1b043b785db0b4a)))) (q (q (q (w 0xc04f80070e56 0x3a400b400f8022 0x1a1c3b7800f016e 0x1c04f800d0252) (w 0x16a400180b10022 0x5842278264801f 0x1d3c1448bd50086 0xaa4136875d0eaa)) (q (w 0x1cac36080090ede 0x1c05a809f0282 0xc00e800f0022 0x160405e85f2801f) (w 0xa2412181e10412 0x69c15482e5048a 0x1dbc2da87730e92 0x408081290d0e))) (q (q (w 0x40c002800b012e 0x27c006800f00e2 0x740088007014e 0xa401e40018006) (w 0x74000809f0162 0x60018011000e 0x2003c01f0fb9 0x269a000c00d01b2)) (q (w 0x130c234859701de 0x169c21a83e101d6 0x3400180b50162 0x2040ed400b8002) (w 0x45c07580d7106a 0x3400180110016 0x2e00680d90002 0x842e985cf0261)))))) (q (q (q (q (w 0x2cc65080e70036 0x22cc4f382fd02ee 0x29c01d810d18be 0x3400080d701d6) (w 0x3e00880030016 0xde400680310105 0x22007c00f0002 0x560078011003a)) (q (w 0x34101835b1465 0x5e0008003014e 0x5400cc0810009 0x2c000800f002e) (w 0x1a005c00d01b2 0x1b0434380b70b4e 0x2c404f872b0252 0x1e001800b0022))) (q (q (w 0x1dcc39586c109d9 0x4451985a7068e 0x340038003013e 0xe00680d90002) (w 0x22003c37f0ef5 0x34008801901ae 0x125a004c0030002 0x24ac1c7831b00ae)) (q (w 0x241dd8003000a 0x3406c8001001a 0x2f82001ca630003 0x45a940058002) (w 0xa6c07880128013 0x2e13687810eee 0xac48980d70885 0x4429483c10086)))) (q (q (q (w 0xc04a400d8002 0x5840f0806e801f 0x4a433580110086 0x46a7800e8027) (w 0x1dcc0df877e801f 0x5045f0800d0a52 0x46a780090006 0x50400880070ede)) (q (w 0x1dbc0008d4f0006 0x1e0008d4f0ed6 0x3c13682890025 0x46a780030282) (w 0x1dac00480070ede 0x42003c0011a9e 0x2400181410016 0x1c3b780011a9e))) (q (w 0x60008d4f0ed6 0x140268c5900c5 0x36400080d10006 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  intro h12 h55 h59 h61 h71 h76 h79 h80 h95 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u45 := (R (R (R Z3930 u12 12) u76 76) u109 109)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2545478 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4119,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1286 u81 81),(R u98 Z2163 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R (R Z483 u2 2) u12 12),(R (R Z1496 u95 95) u125 125),(R u63 (R u45 Z2394 45) 63),Z3616⟩,⟨Z951,Z1746,(R (R Z2726 u55 55) u61 61),Z3826⟩,⟨(R u82 Z1120 82),(R Z1982 u55 55),Z2965,(R (R Z3939 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1342,Z2229,Z3325⟩,⟨(R u45 Z625 45),Z1520,Z2488,Z3682⟩,⟨(R u82 Z998 82),(R Z1795 u97 97),Z2768,Z3858⟩,⟨Z1182,Z2025,(R Z3015 u114 114),Z4019⟩⟩,⟨⟨(R u65 Z239 65),(R u123 Z1387 123),(R u45 Z2283 45),Z3489⟩,⟨(R Z695 u16 16),Z1545,Z2630,Z3739⟩,⟨Z1043,(R u98 Z1839 98),Z2859,Z3883⟩,⟨Z1214,Z2051,(R Z3092 u59 59),Z4046⟩⟩,⟨⟨(R u1 Z415 1),(R Z1443 u76 76),Z2342,Z3559⟩,⟨(R u82 Z906 82),Z1628,(R Z2673 u50 50),Z3791⟩,⟨(R Z1075 u81 81),(R u34 Z1910 34),(R (R Z2910 u119 119) u128 128),Z3915⟩,⟨Z1235,(R (R Z2116 u97 97) u109 109),(R Z3199 u61 61),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4123,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u18 Z1297 18),Z2179,(R u63 Z3268 63)⟩,⟨(R (R Z509 u66 66) u76 76),Z1500,Z2446,Z3620⟩,⟨(R Z965 u81 81),Z1763,Z2745,Z3830⟩,⟨Z1135,(R (R Z2005 u111 111) u119 119),Z2971,Z3946⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4162,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1349,(R Z2247 u12 12),Z3335⟩,⟨(R u45 Z638 45),Z1529,Z2525,Z3691⟩,⟨(R u82 Z1008 82),(R u34 Z1801 34),Z2781,Z3863⟩,⟨Z1191,Z2031,(R u127 (R u123 Z3051 123) 127),Z4028⟩⟩,⟨⟨Z304,Z1398,(R (R u45 Z2299 45) u61 61),Z3496⟩,⟨Z722,Z1552,(R u123 Z2640 123),Z3759⟩,⟨Z1051,(R u45 Z1854 45),Z2878,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1218,Z2057,(R u123 Z3099 123),Z4053⟩⟩,⟨⟨(R u1 Z423 1),Z1447,Z2367,Z3578⟩,⟨Z917,(R Z1632 u16 16),Z2690,Z3800⟩,⟨(R u18 Z1082 18),(R u34 Z1918 34),Z2921,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1247,(R u34 Z2125 34),Z3221,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4138,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1316 82),(R Z2196 u59 59),(R u63 Z3272 63)⟩,⟨(R (R Z533 u12 12) u15 15),Z1504,(R Z2457 u16 16),Z3639⟩,⟨Z970,(R Z1769 u33 33),(R Z2751 u125 125),Z3837⟩,⟨(R Z1154 u55 55),(R (R (R Z2010 u71 71) u111 111) u119 119),Z2992,Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4166,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1366 u59 59),Z2255,Z3382⟩,⟨(R u79 Z647 79),Z1534,Z2594,Z3721⟩,⟨Z1021,(R u34 Z1813 34),Z2788,Z3873⟩,⟨Z1199,Z2040,(R u127 (R u123 Z3061 123) 127),Z4032⟩⟩,⟨⟨Z316,Z1412,(R u45 Z2330 45),Z3521⟩,⟨(R u80 (R u79 Z806 79) 80),(R u63 Z1566 63),Z2653,Z3763⟩,⟨Z1058,Z1868,(R Z2884 u55 55),Z3902⟩,⟨Z1225,Z2067,(R u123 Z3106 123),Z4060⟩⟩,⟨⟨(R u65 Z440 65),(R Z1470 u61 61),Z2375,Z3591⟩,⟨Z935,(R u80 Z1649 80),(R Z2695 u114 114),Z3806⟩,⟨(R u18 Z1089 18),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z1256 u17 17),(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1329 82),Z2223,Z3318⟩,⟨(R u79 Z556 79),Z1513,(R Z2461 u16 16),Z3651⟩,⟨(R u18 Z981 18),Z1789,Z2756,Z3847⟩,⟨(R (R Z1177 u95 95) u119 119),Z2018,Z3004,Z3959⟩⟩,⟨⟨(R u1 Z212 1),(R u123 Z1376 123),(R Z2271 u76 76),Z3452⟩,⟨(R Z669 u109 109),Z1539,(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨Z1032,(R u98 Z1829 98),Z2799,Z3879⟩,⟨Z1210,Z2044,Z3071,Z4038⟩⟩,⟨⟨Z363,Z1427,(R u45 Z2336 45),Z3540⟩,⟨(R u80 (R u79 Z813 79) 80),Z1606,Z2664,Z3784⟩,⟨Z1069,(R (R Z1900 u97 97) u109 109),Z2904,Z3909⟩,⟨Z1231,(R u45 Z2077 45),(R Z3123 u128 128),Z4064⟩⟩,⟨⟨(R u65 Z449 65),Z1481,(R Z2380 u109 109),Z3606⟩,⟨(R Z940 u17 17),(R u98 Z1735 98),Z2710,Z3813⟩,⟨(R u82 Z1108 82),Z1958,(R u123 Z2942 123),(R (R Z3935 u12 12) u76 76)⟩,⟨Z1273,(R u98 Z2154 98),(R Z3229 u128 128),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1288,Z2166,(R u63 Z3265 63)⟩,⟨Z491,(R (R Z1497 u95 95) u125 125),(R u63 (R u45 Z2396 45) 63),Z3617⟩,⟨Z960,Z1751,Z2732,Z3827⟩,⟨Z1129,(R Z1983 u55 55),Z2966,Z3943⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4159,(R Z139 u71 71),(R Z139 u71 71)⟩,Z1343,Z2231,Z3327⟩,⟨(R u45 Z627 45),Z1525,Z2499,Z3683⟩,⟨(R u82 Z999 82),(R Z1796 u97 97),(R Z2776 u50 50),Z3859⟩,⟨Z1184,Z2026,(R u127 (R u123 Z3045 123) 127),Z4022⟩⟩,⟨⟨Z262,(R Z1388 u95 95),(R u45 Z2285 45),Z3491⟩,⟨(R u80 Z700 80),Z1546,(R u123 Z2634 123),Z3741⟩,⟨(R Z1044 u17 17),(R u98 Z1840 98),Z2871,Z3884⟩,⟨Z1215,Z2053,(R Z3093 u59 59),Z4048⟩⟩,⟨⟨(R u1 Z417 1),(R Z1444 u76 76),Z2343,Z3574⟩,⟨(R u82 Z907 82),(R Z1629 u16 16),Z2678,Z3794⟩,⟨Z1076,(R u34 Z1911 34),(R Z2911 u128 128),Z3916⟩,⟨Z1236,Z2117,(R Z3200 u61 61),Z4074⟩⟩⟩,⟨⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u18 Z1299 18),(R Z2191 u59 59),(R u63 Z3269 63)⟩,⟨Z512,Z1501,Z2449,Z3632⟩,⟨(R Z966 u81 81),Z1764,(R (R Z2747 u119 119) u125 125),Z3831⟩,⟨(R Z1151 u55 55),(R (R Z2006 u71 71) u111 111),(R Z2989 u50 50),Z3949⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4163,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1355,Z2250,Z3337⟩,⟨(R Z639 u15 15),Z1530,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3716⟩,⟨(R u82 Z1009 82),(R u34 Z1802 34),Z2782,Z3864⟩,⟨Z1192,Z2033,(R u127 (R u123 Z3055 123) 127),Z4029⟩⟩,⟨⟨Z306,Z1399,(R (R u45 Z2300 45) u61 61),Z3498⟩,⟨(R u80 (R u79 Z751 79) 80),(R u63 Z1557 63),(R Z2643 u119 119),Z3760⟩,⟨Z1052,(R u45 Z1860 45),(R Z2880 u55 55),Z3896⟩,⟨Z1222,Z2059,(R u123 Z3100 123),Z4054⟩⟩,⟨⟨(R u1 Z424 1),Z1452,Z2369,Z3579⟩,⟨Z924,Z1643,Z2691,Z3801⟩,⟨(R u18 Z1083 18),(R u34 Z1922 34),Z2922,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1248,(R u34 Z2128 34),Z3222,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4139,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1319 82),(R u123 Z2204 123),(R u63 Z3273 63)⟩,⟨(R u79 Z550 79),Z1507,(R Z2458 u16 16),Z3641⟩,⟨(R u18 Z971 18),Z1777,(R (R Z2752 u119 119) u125 125),Z3840⟩,⟨(R Z1155 u55 55),Z2011,Z2997,Z3956⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4167,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1367 u59 59),Z2257,Z3417⟩,⟨Z652,Z1535,Z2604,Z3722⟩,⟨Z1023,(R u98 Z1826 98),Z2793,Z3874⟩,⟨Z1200,Z2041,(R u127 (R u123 Z3062 123) 127),Z4033⟩⟩,⟨⟨Z319,(R Z1415 u12 12),(R u45 Z2331 45),Z3524⟩,⟨(R u80 (R u79 Z807 79) 80),(R u63 Z1568 63),Z2654,Z3764⟩,⟨Z1063,(R Z1875 u33 33),Z2897,Z3903⟩,⟨Z1226,(R u45 Z2070 45),(R u123 Z3107 123),Z4061⟩⟩,⟨⟨(R u65 Z443 65),(R Z1471 u61 61),(R Z2377 u109 109),Z3595⟩,⟨Z936,(R (R Z1654 u95 95) u128 128),(R Z2697 u114 114),Z3808⟩,⟨(R u18 Z1094 18),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z1260 u17 17),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4155,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1332 82),Z2224,Z3321⟩,⟨(R u79 Z557 79),Z1515,(R u80 Z2476 80),Z3661⟩,⟨(R u18 Z983 18),Z1790,Z2757,Z3848⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2019,Z3007,Z3960⟩⟩,⟨⟨(R u65 Z226 65),Z1381,(R Z2272 u76 76),Z3456⟩,⟨Z671,Z1540,(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨Z1037,(R u98 Z1836 98),(R Z2802 u114 114),Z3880⟩,⟨Z1211,Z2045,Z3085,Z4041⟩⟩,⟨⟨(R u80 Z399 80),Z1433,(R u45 Z2338 45),Z3542⟩,⟨(R u80 Z817 80),Z1607,Z2665,Z3786⟩,⟨(R Z1070 u81 81),(R (R Z1903 u97 97) u109 109),(R (R Z2906 u119 119) u128 128),Z3912⟩,⟨Z1232,(R u45 Z2083 45),Z3177,Z4067⟩⟩,⟨⟨(R u65 Z450 65),Z1490,(R u63 (R u45 Z2385 45) 63),Z3613⟩,⟨Z948,(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3816⟩,⟨(R u82 Z1109 82),Z1962,Z2947,(R (R Z3936 u12 12) u76 76)⟩,⟨Z1274,(R u98 Z2157 98),(R u63 Z3235 63),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1290 18),Z2170,(R u63 Z3266 63)⟩,⟨(R (R Z506 u66 66) u76 76),(R Z1498 u125 125),(R u63 Z2399 63),Z3618⟩,⟨Z961,Z1752,Z2733,Z3828⟩,⟨Z1130,(R Z1984 u55 55),Z2968,Z3944⟩⟩,⟨⟨⟨Z173,Z4160,Z173,Z173⟩,Z1344,Z2235,Z3328⟩,⟨(R u45 Z628 45),Z1527,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨(R u82 Z1000 82),Z1799,(R Z2778 u50 50),Z3860⟩,⟨Z1187,Z2028,(R u127 (R u123 Z3049 123) 127),Z4023⟩⟩,⟨⟨(R Z298 u66 66),Z1394,(R u45 Z2294 45),Z3493⟩,⟨(R u80 Z701 80),Z1547,(R u123 Z2635 123),Z3756⟩,⟨(R Z1046 u17 17),(R u98 Z1841 98),Z2872,Z3885⟩,⟨Z1216,Z2054,(R Z3094 u59 59),Z4049⟩⟩,⟨⟨(R u1 Z420 1),(R Z1445 u76 76),Z2344,Z3575⟩,⟨(R u82 Z910 82),(R Z1630 u16 16),Z2679,Z3797⟩,⟨(R u18 Z1077 18),(R u34 Z1916 34),Z2912,Z3917⟩,⟨Z1239,(R u34 Z2119 34),(R Z3201 u61 61),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4136,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1302 18),(R Z2193 u59 59),(R u63 Z3270 63)⟩,⟨Z528,Z1502,Z2452,Z3633⟩,⟨(R Z967 u81 81),Z1765,(R (R Z2748 u119 119) u125 125),Z3833⟩,⟨(R Z1152 u55 55),(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z2990 u50 50),Z3950⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,(R Z1363 u59 59),Z2252,Z3339⟩,⟨(R u79 Z645 79),Z1532,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u82 Z1011 82),(R u34 Z1810 34),Z2783,Z3866⟩,⟨Z1197,Z2034,(R u127 (R u123 Z3056 123) 127),Z4030⟩⟩,⟨⟨Z307,Z1401,(R (R u45 Z2302 45) u61 61),Z3500⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R u63 Z1560 63),Z2647,Z3761⟩,⟨Z1053,(R u45 Z1866 45),(R Z2881 u55 55),Z3900⟩,⟨Z1223,Z2063,(R u123 Z3101 123),Z4056⟩⟩,⟨⟨(R u65 Z434 65),Z1464,Z2371,Z3582⟩,⟨Z926,(R u80 Z1644 80),Z2692,Z3803⟩,⟨(R u18 Z1087 18),(R u98 Z1932 98),Z2932,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1251,(R u34 Z2131 34),Z3223,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1323 82),(R u123 Z2216 123),(R u63 Z3274 63)⟩,⟨(R u79 Z551 79),Z1510,(R Z2459 u16 16),Z3642⟩,⟨(R u18 Z972 18),Z1779,Z2753,Z3842⟩,⟨Z1156,Z2013,Z2998,Z3957⟩⟩,⟨⟨(R u1 Z207 1),Z1370,Z2261,Z3422⟩,⟨(R u79 Z656 79),Z1536,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z1025,(R u98 Z1827 98),Z2794,Z3875⟩,⟨Z1201,Z2042,(R u127 (R u123 Z3063 123) 127),Z4034⟩⟩,⟨⟨(R Z322 u15 15),Z1421,(R u45 Z2332 45),Z3525⟩,⟨(R u80 (R u79 Z811 79) 80),(R u63 Z1571 63),Z2655,Z3765⟩,⟨Z1064,Z1881,Z2898,Z3906⟩,⟨Z1227,Z2074,Z3111,Z4062⟩⟩,⟨⟨(R u65 Z446 65),(R Z1473 u61 61),(R Z2378 u109 109),Z3596⟩,⟨Z937,(R u34 Z1719 34),(R Z2699 u114 114),Z3809⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),(R (R Z3931 u12 12) u76 76)⟩,⟨Z1262,(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1337,Z2226,Z3323⟩,⟨(R Z562 u76 76),Z1516,(R u80 Z2479 80),Z3670⟩,⟨(R u18 Z985 18),Z1791,Z2762,Z3849⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2020,Z3010,Z4017⟩⟩,⟨⟨(R u65 Z237 65),(R u123 Z1382 123),(R Z2273 u76 76),Z3458⟩,⟨Z681,Z1541,(R u123 Z2622 123),Z3737⟩,⟨Z1038,(R u98 Z1837 98),(R Z2804 u114 114),Z3881⟩,⟨Z1212,Z2046,Z3087,Z4044⟩⟩,⟨⟨(R Z402 u71 71),Z1438,(R u45 Z2339 45),Z3543⟩,⟨(R u80 (R Z829 u76 76) 80),Z1617,(R Z2670 u50 50),Z3787⟩,⟨(R Z1072 u81 81),Z1905,(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨Z1233,(R (R Z2112 u97 97) u109 109),Z3195,Z4068⟩⟩,⟨⟨(R u65 Z452 65),(R Z1494 u95 95),(R u63 Z2388 63),Z3614⟩,⟨Z949,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3817⟩,⟨(R u82 Z1113 82),Z1971,(R u123 Z2953 123),(R (R Z3937 u12 12) u76 76)⟩,⟨Z1280,(R u98 Z2160 98),(R u63 Z3236 63),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4122,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1293 18),Z2172,(R u63 Z3267 63)⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1499 u95 95) u125 125),Z2435,Z3619⟩,⟨Z962,Z1754,Z2736,Z3829⟩,⟨Z1132,Z1985,Z2969,Z3945⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4161,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1347,Z2240,Z3333⟩,⟨(R u45 Z637 45),Z1528,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u82 Z1007 82),(R u34 Z1800 34),(R Z2779 u50 50),Z3861⟩,⟨Z1190,Z2029,(R u127 (R u123 Z3050 123) 127),Z4025⟩⟩,⟨⟨Z303,Z1395,(R (R u45 Z2297 45) u61 61),Z3495⟩,⟨(R u80 Z709 80),Z1551,Z2636,Z3758⟩,⟨(R Z1048 u17 17),Z1852,Z2875,Z3886⟩,⟨Z1217,Z2056,(R Z3096 u59 59),Z4050⟩⟩,⟨⟨(R u1 Z421 1),(R Z1446 u76 76),Z2345,Z3577⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1631 u16 16),Z2680,Z3799⟩,⟨(R u18 Z1081 18),(R u34 Z1917 34),Z2920,(R (R Z3918 u12 12) u76 76)⟩,⟨Z1245,(R u34 Z2122 34),Z3220,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4137,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1303 18),(R Z2195 u59 59),(R u63 Z3271 63)⟩,⟨Z532,Z1503,Z2456,Z3635⟩,⟨(R Z969 u81 81),(R Z1768 u33 33),(R (R Z2750 u119 119) u125 125),Z3835⟩,⟨(R Z1153 u55 55),(R (R (R Z2009 u71 71) u111 111) u119 119),(R Z2991 u50 50),Z3952⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4165,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1364 u59 59),Z2254,Z3341⟩,⟨(R u79 Z646 79),Z1533,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z1012 82),(R u34 Z1811 34),Z2787,Z3868⟩,⟨Z1198,Z2039,(R u127 (R u123 Z3057 123) 127),Z4031⟩⟩,⟨⟨Z310,Z1407,Z2329,Z3517⟩,⟨(R u80 (R u79 Z805 79) 80),(R u63 Z1562 63),Z2652,Z3762⟩,⟨Z1057,(R u45 Z1867 45),(R Z2883 u55 55),Z3901⟩,⟨Z1224,Z2064,(R u123 Z3105 123),Z4059⟩⟩,⟨⟨(R u65 Z437 65),(R Z1469 u61 61),Z2374,Z3589⟩,⟨Z934,(R u80 Z1646 80),(R Z2694 u114 114),Z3805⟩,⟨(R u18 Z1088 18),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R (R Z3925 u12 12) u76 76)⟩,⟨Z1254,(R u34 Z2132 34),(R (R Z3224 u125 125) u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1325 82),(R Z2218 u111 111),Z3317⟩,⟨(R u79 Z555 79),Z1512,(R Z2460 u16 16),Z3644⟩,⟨(R u18 Z974 18),Z1781,Z2755,Z3845⟩,⟨(R (R Z1176 u71 71) u95 95),Z2016,Z3003,Z3958⟩⟩,⟨⟨(R u1 Z211 1),(R u123 Z1371 123),Z2266,Z3445⟩,⟨(R u79 Z658 79),Z1538,(R (R Z2616 u55 55) u59 59),Z3726⟩,⟨Z1027,(R u98 Z1828 98),Z2795,Z3876⟩,⟨Z1202,Z2043,(R u123 Z3068 123),Z4035⟩⟩,⟨⟨Z353,Z1425,(R u45 Z2333 45),Z3536⟩,⟨(R u80 (R u79 Z812 79) 80),(R Z1574 u15 15),Z2656,Z3774⟩,⟨Z1065,Z1894,Z2901,Z3907⟩,⟨Z1229,(R u45 Z2076 45),Z3112,Z4063⟩⟩,⟨⟨(R u65 Z447 65),Z1479,(R Z2379 u109 109),Z3602⟩,⟨(R Z938 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2700,Z3810⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),(R u123 Z2940 123),(R (R Z3934 u12 12) u76 76)⟩,⟨Z1268,(R u98 Z2152 98),(R Z3228 u125 125),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1341,Z2228,Z3324⟩,⟨Z618,Z1519,(R (R Z2482 u111 111) u128 128),Z3680⟩,⟨(R u82 Z997 82),(R Z1793 u97 97),Z2767,Z3854⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2021,(R Z3013 u114 114),Z4018⟩⟩,⟨⟨(R u65 Z238 65),(R u123 Z1383 123),(R Z2274 u76 76),Z3488⟩,⟨(R Z694 u16 16),Z1542,(R u123 Z2629 123),Z3738⟩,⟨Z1039,(R u98 Z1838 98),(R Z2805 u114 114),Z3882⟩,⟨Z1213,Z2047,Z3091,Z4045⟩⟩,⟨⟨Z406,(R Z1441 u76 76),Z2341,Z3553⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1627 u16 16),(R Z2671 u50 50),Z3789⟩,⟨(R Z1074 u81 81),(R u34 Z1906 34),(R (R Z2909 u119 119) u128 128),Z3914⟩,⟨Z1234,(R (R Z2115 u97 97) u109 109),(R Z3198 u61 61),Z4070⟩⟩,⟨⟨Z455,(R (R Z1495 u95 95) u125 125),(R u63 Z2390 63),Z3615⟩,⟨Z950,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3823⟩,⟨(R u82 Z1115 82),(R Z1979 u55 55),(R Z2963 u125 125),(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1285 u81 81),(R u98 Z2161 98),(R u63 Z3246 63),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
