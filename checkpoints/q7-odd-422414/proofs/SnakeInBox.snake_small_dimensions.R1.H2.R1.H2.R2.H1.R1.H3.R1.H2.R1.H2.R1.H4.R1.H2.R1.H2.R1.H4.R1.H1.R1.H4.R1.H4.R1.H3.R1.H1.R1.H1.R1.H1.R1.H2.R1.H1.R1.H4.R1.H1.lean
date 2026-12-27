import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 1117012018828214424) (lf 95667980976156)) (node (lf 9731956877) (lf 279256166205636650) (lf 495455339819909162) (lf 136351656640566)) (node (lf 33537051025429) (lf 1745097) (lf 9150688575524852891828) (lf 1876058)) (node (lf 837764100167843978) (lf 62128917192777) (lf 8657838145) (lf 837764100167843978))) (node (node (lf 13355835527) (lf 12416622741) (lf 121510263619740) (lf 11678277678)) (node (lf 7748434236364146507923) (lf 68723570860061) (lf 7584211023) (lf 13087801408)) (node (lf 12953264273) (lf 7896134315035445444742) (lf 4722911483303528431672) (lf 16241279077)) (node (lf 4058562945784431853582) (lf 118211795902611) (lf 3342667) (lf 4058562945784431853582))) (node (node (lf 13624270987) (lf 101167352135846) (lf 1089996469384528034) (lf 16643981347)) (node (lf 100615582834823) (lf 139100905906333) (lf 132506789224625) (lf 1597530)) (node (lf 1876141) (lf 112163810721930) (lf 2072701) (lf 1876141)) (node (lf 62126769446959) (lf 1761367) (lf 105562780467216) (lf 62126769446959))) (node (node (lf 96216999387275) (lf 136902151184567) (lf 15168225446) (lf 133052584837166)) (node (lf 14563877015) (lf 12953559217) (lf 16309313747) (lf 13825212494)) (node (lf 12416524455) (lf 4058707078566841499662) (lf 974959) (lf 12416524455)) (node (lf 132504104607913) (lf 53332287348809) (lf 100065759117336) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 6863008549520194945170) (lf 423388398255423514) (lf 10469531676)) (node (lf 14027202705) (lf 103916399648939) (lf 62129722712141) (lf 13087752250)) (node (lf 1269903) (lf 1876181) (lf 8121147479) (lf 16643981402)) (node (lf 11879686315) (lf 114912858316945) (lf 3178789) (lf 11879686315))) (node (node (lf 7305658333200028598407) (lf 9002857885867424759956) (lf 6510338135) (lf 1335363)) (node (lf 954862087250813074) (lf 106115557187765) (lf 7449731119) (lf 12885688384)) (node (lf 1368227) (lf 15638012103) (lf 136905641107641) (lf 16912449637)) (node (lf 97318524510351) (lf 1089988771729391762) (lf 3342697) (lf 97318524510351))) (node (node (lf 7453250302387237781643) (lf 1515577) (lf 1908965) (lf 102266258800686)) (node (lf 14429642899) (lf 4362592315) (lf 132506722107568) (lf 868419)) (node (lf 100617059377319) (lf 14027432139) (lf 576529479028670524) (lf 100617059377319)) (node (lf 106114751783085) (lf 4353854988144777773078) (lf 117657408552976) (lf 106114751783085))) (node (node (lf 11745239183) (lf 106115288703129) (lf 16175145161) (lf 105565330604086)) (node (lf 1269787) (lf 581699) (lf 1099011914909499570) (lf 133054732320846)) (node (lf 12416524425) (lf 114912858267791) (lf 909375) (lf 12416524425)) (node (lf 8855301943827497320616) (lf 53332287332377) (lf 13087473688) (lf 8855301943827497320616)))) (node (node (node (lf 1335443) (lf 1482805) (lf 68725987057755) (lf 10469720092)) (node (lf 12013707411) (lf 102816351084699) (lf 139104396091565) (lf 12483035194)) (node (lf 1286297) (lf 12027664485213765386246) (lf 7986667575) (lf 16107044960)) (node (lf 12685025453) (lf 132505178579089) (lf 3326259) (lf 12685025453))) (node (node (lf 900812294652559497) (lf 4353710855362368126998) (lf 6376054863) (lf 1335386)) (node (lf 30238247673863) (lf 103916399665309) (lf 62129856716849) (lf 133053792796736)) (node (lf 10773348927599370633250) (lf 15638143177) (lf 136905573990584) (lf 16643981418)) (node (lf 96768768688294) (lf 14832804051) (lf 3277175) (lf 96768768688294))) (node (node (lf 112710479093899) (lf 66524816023607) (lf 15638225063) (lf 113261375242286)) (node (lf 14429905047) (lf 4228341807) (lf 531488535422451794) (lf 16241279043)) (node (lf 12282355879) (lf 14832771277) (lf 16980484285) (lf 12282355879)) (node (lf 97318524493969) (lf 119311441649815) (lf 9664544784) (lf 97318524493969))) (node (node (lf 13892706443) (lf 136901614182553) (lf 136905372803273) (lf 117659958689846)) (node (lf 10537361555) (lf 1630403) (lf 139104933028083) (lf 14362083414)) (node (lf 58827831894059) (lf 113813011087502) (lf 8658067569) (lf 58827831894059)) (node (lf 8855301943827363070096) (lf 119311441764505) (lf 10201333784) (lf 8855301943827363070096)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 68725718556701) (lf 131951865233436)) (node (lf 14161207443) (lf 846779546229620890) (lf 1135039063399366828) (lf 133053390143546)) (node (lf 1581209) (lf 14430101703) (lf 66528440393785) (lf 868453)) (node (lf 8707709976289488486540) (lf 1728595) (lf 3293509) (lf 8707709976289488486540))) (node (node (lf 11476770955) (lf 101717107957911) (lf 576514084926357584) (lf 1335402)) (node (lf 118207768879251) (lf 106115557073053) (lf 4722875450107657584688) (lf 13826023502)) (node (lf 1417385) (lf 58829979639883) (lf 2072819) (lf 138554572243056)) (node (lf 1450033) (lf 16443449557) (lf 10939924496) (lf 1450033))) (node (node (lf 918828892453732493) (lf 101717107974297) (lf 15571108006) (lf 11677769774)) (node (lf 252215324504653832) (lf 576496490592567352) (lf 16443662547) (lf 16912449603)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 1056887) (lf 7046766631)) (node (lf 132503030849681) (lf 118761685827734) (lf 138548129792016) (lf 132503030849681))) (node (node (lf 113811198697607) (lf 9150418326558640242840) (lf 61030211084363) (lf 15369420854)) (node (lf 12550627475) (lf 11953940565911115726914) (lf 139104933028021) (lf 133055269191766)) (node (lf 102815948431499) (lf 62128917192783) (lf 8658034785) (lf 102815948431499)) (node (lf 102816619602099) (lf 136903762026649) (lf 133051108442136) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 423388948615282762) (lf 100066027552796)) (node (lf 11879456911) (lf 279256166205636634) (lf 495454789460115498) (lf 138550679928886)) (node (lf 414364153013288972) (lf 1876169) (lf 9298262528114529304756) (lf 868442)) (node (lf 837765199679471754) (lf 53331750363153) (lf 3162371) (lf 837765199679471754))) (node (node (lf 11208417415) (lf 16443187381) (lf 138553297895580) (lf 12215148598)) (node (lf 99516339626131) (lf 68723839311901) (lf 7584210991) (lf 113262583201856)) (node (lf 105563586494608) (lf 7047159881) (lf 4722911483302723125304) (lf 16242221170)) (node (lf 4058562945784431820814) (lf 133605092909203) (lf 3277139) (lf 4058562945784431820814))) (node (node (lf 11476885643) (lf 101167352135830) (lf 860261) (lf 16644333688)) (node (lf 118207768879239) (lf 9298023808194401697964) (lf 132506990739664) (lf 786499)) (node (lf 1876149) (lf 113263322349706) (lf 576529479565672540) (lf 1876149)) (node (lf 62125695688721) (lf 65426915254355) (lf 9664225296) (lf 62125695688721))) (node (node (lf 113809185431691) (lf 101717107875993) (lf 1908841) (lf 136351119769646)) (node (lf 14564139161) (lf 12953526449) (lf 16309313715) (lf 15369617486)) (node (lf 15637749927) (lf 4058707078566841466894) (lf 974943) (lf 15637749927)) (node (lf 132503030800529) (lf 66526963769431) (lf 102264782405656) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 1810525) (lf 13087506460)) (node (lf 7674638247921714299016) (lf 12685107379) (lf 68726792478797) (lf 113262180548666)) (node (lf 1237135) (lf 1026937276964864194) (lf 8121147447) (lf 16912449626)) (node (lf 12684992683) (lf 132505178595529) (lf 3309861) (lf 12684992683))) (node (node (lf 13745036271623) (lf 1499191) (lf 6510338127) (lf 1597603)) (node (lf 954862087519248530) (lf 106115557187757) (lf 13503521126143666798638) (lf 15369502784)) (node (lf 1400995) (lf 13490512009) (lf 136904835801273) (lf 16913309820)) (node (lf 97318524477583) (lf 1744981) (lf 3162479) (lf 97318524477583))) (node (node (lf 42333143965709) (lf 35737953558581) (lf 1941733) (lf 105564793733166)) (node (lf 118209782145171) (lf 4362592311) (lf 1085497268139327664) (lf 1597546)) (node (lf 11745435815) (lf 14832738507) (lf 16980549869) (lf 11745435815)) (node (lf 97318524526737) (lf 4353854988144777674774) (lf 9664413712) (lf 97318524526737))) (node (node (lf 13892722831) (lf 136902151184565) (lf 16175145129) (lf 12214362166)) (node (lf 32437539397651) (lf 614467) (lf 2007157) (lf 136353267253326)) (node (lf 15637881001) (lf 114363102478534) (lf 778303) (lf 15637881001)) (node (lf 8855234388183685070992) (lf 53332287234073) (lf 113259898847256) (lf 8855234388183685070992)))) (node (node (node (lf 1597587) (lf 7852171315) (lf 53332555816989) (lf 10469769244)) (node (lf 14161191059) (lf 12550824107) (lf 132507057627309) (lf 15369453626)) (node (lf 1286289) (lf 118211393167559) (lf 13798705064518622036022) (lf 16241279072)) (node (lf 11879686285) (lf 132505178546321) (lf 3350935) (lf 11879686285))) (node (node (lf 2885787659) (lf 4353710855362368028694) (lf 4722803383716721393744) (lf 786467)) (node (lf 47832447000599) (lf 103916399599773) (lf 4722875450107926216784) (lf 136352327729216)) (node (lf 1384611) (lf 14564270217) (lf 1121530463204868280) (lf 16912449642)) (node (lf 96768768688270) (lf 16443416787) (lf 3187075) (lf 96768768688270))) (node (node (lf 112711552966797) (lf 66524279136281) (lf 15637995687) (lf 117659421818926)) (node (lf 118209782145159) (lf 4228309039) (lf 531488535422320690) (lf 16241942642)) (node (lf 11745419399) (lf 15906513101) (lf 16980353213) (lf 11745419399)) (node (lf 132503030849705) (lf 118211661586583) (lf 131951059927056) (lf 132503030849705))) (node (node (lf 113811198697611) (lf 7084382990303170461848) (lf 136905372803241) (lf 12214550582)) (node (lf 10537361547) (lf 1663171) (lf 136905641320661) (lf 15369683030)) (node (lf 90068884478223274941366282) (lf 1712209) (lf 8658067553) (lf 90068884478223274941366282)) (node (lf 1466419) (lf 136903762043081) (lf 15369175064) (lf 1466419)))) (node (node (node (lf 13355786375) (lf 12148170901) (lf 139103053717661) (lf 133051376877596)) (node (lf 12013756563) (lf 1548349) (lf 1080994217999302828) (lf 136351925076026)) (node (lf 1581201) (lf 118211393151111) (lf 66528440295513) (lf 1876074)) (node (lf 1433647) (lf 63228026216531) (lf 3342661) (lf 1433647))) (node (node (lf 13624254603) (lf 101717107859607) (lf 576514084926324816) (lf 16107462768)) (node (lf 10268893319) (lf 139101174472877) (lf 132507057856721) (lf 14362001475)) (node (lf 1482921) (lf 99740291179273090748661770) (lf 2072763) (lf 136355683172466)) (node (lf 35737416622125) (lf 14564368533) (lf 95667175669776) (lf 35737416622125))) (node (node (lf 1171471) (lf 136901614297269) (lf 127558517047462) (lf 15369355310)) (node (lf 396330512580509704) (lf 576496490592567344) (lf 16443662515) (lf 16913031292)) (node (lf 7046832169) (lf 1695823) (lf 1056879) (lf 7046832169)) (node (lf 106114751766673) (lf 118211594469526) (lf 85772107743256) (lf 106114751766673))) (node (node (lf 13892968591) (lf 9150449853405433495704) (lf 59930565173323) (lf 12214681654)) (node (lf 12550627467) (lf 1679555) (lf 136905641074869) (lf 136353804124246)) (node (lf 102816082649227) (lf 53331750412305) (lf 8658034753) (lf 102816082649227)) (node (lf 100617462112403) (lf 136903761928345) (lf 136349643374616) (lf 100617462112403))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 423388948615282714) (lf 102265050841116)) (node (lf 14026940559) (lf 279256166205571098) (lf 1941613) (lf 105565599039546)) (node (lf 8117414155484147122316) (lf 1745101) (lf 9298276040562678857908) (lf 16107044954)) (node (lf 4094009387) (lf 62128917192721) (lf 3187075) (lf 4094009387))) (node (node (lf 13355901063) (lf 16443220149) (lf 138553297830044) (lf 12483584058)) (node (lf 117110136348821) (lf 68723570810909) (lf 7449960527) (lf 117660629778496)) (node (lf 352291) (lf 14027399367) (lf 136905641238745) (lf 16643981413)) (node (lf 4058562945234340462606) (lf 963886882651390098) (lf 3318163) (lf 4058562945234340462606))) (node (node (lf 13624369291) (lf 101167352037526) (lf 958565) (lf 16912769148)) (node (lf 118209782161559) (lf 9298010295745849426076) (lf 132506990739632) (lf 1597536)) (node (lf 1026919682631073954) (lf 7315497035) (lf 576529479565672508) (lf 1026919682631073954)) (node (lf 62125695639569) (lf 4353854988144777773126) (lf 13087408144) (lf 62125695639569))) (node (node (lf 9731956871) (lf 136901614297257) (lf 13282196222757233557544) (lf 138550143057966)) (node (lf 119309428007049) (lf 106115490054320) (lf 16309182643) (lf 13825294414)) (node (lf 12416589993) (lf 4058707078016750108686) (lf 974911) (lf 12416589993)) (node (lf 132504104607889) (lf 53332287348761) (lf 105563317338136) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 53332555817045) (lf 113260167282716)) (node (lf 5570256915) (lf 12685107371) (lf 68726792478765) (lf 117660227125306)) (node (lf 10403111055) (lf 1630279) (lf 7986896983) (lf 1876064)) (node (lf 11611234445) (lf 114912858284177) (lf 3326245) (lf 11611234445))) (node (node (lf 900812294115631238) (lf 65424633258023) (lf 6376087639) (lf 13825761358)) (node (lf 954862087519273109) (lf 106115557187741) (lf 1974385) (lf 12885770304)) (node (lf 1466531) (lf 14564335817) (lf 136905574121688) (lf 16107044970)) (node (lf 96218744414351) (lf 6241853525) (lf 3285391) (lf 96218744414351))) (node (node (lf 95117487743115) (lf 35737953558569) (lf 2007269) (lf 11677491246)) (node (lf 12282159239) (lf 4362592303) (lf 1990771) (lf 16107044931)) (node (lf 12282306727) (lf 15906480331) (lf 16980549821) (lf 12282306727)) (node (lf 132503030849709) (lf 4353854987594686316566) (lf 9664462864) (lf 132503030849709))) (node (node (lf 113811198713999) (lf 136901614280857) (lf 16712016073) (lf 13087719478)) (node (lf 50029725442059) (lf 680003) (lf 68727597867123) (lf 138552290541646)) (node (lf 15637749897) (lf 114363102478478) (lf 576525630872207422) (lf 15637749897)) (node (lf 8855301943827497320592) (lf 66526963769369) (lf 117657945423896) (lf 8855301943827497320592)))) (node (node (node (lf 873787397950750854) (lf 4094107701) (lf 68725718605853) (lf 15369207836)) (node (lf 10403111059) (lf 12550824091) (lf 139104127393965) (lf 12483117114)) (node (lf 1581213) (lf 13893181639) (lf 2039929) (lf 16643981408)) (node (lf 15906250925) (lf 941365585509941392) (lf 3178821) (lf 15906250925))) (node (node (lf 9597722763) (lf 4353710854812276670486) (lf 436900847076180048) (lf 1335392)) (node (lf 10268893331) (lf 106115557138589) (lf 4722875450107926216752) (lf 138551351017536)) (node (lf 1417379) (lf 15638012041) (lf 136904768684216) (lf 133057014022256)) (node (lf 96768768655502) (lf 14295916693) (lf 83572547584016) (lf 96768768655502))) (node (node (lf 918820095555379338) (lf 66524816023577) (lf 15235342503) (lf 11677679662)) (node (lf 7896026202252887867526) (lf 1581121) (lf 531487984525656114) (lf 16643981379)) (node (lf 12282290311) (lf 15906611405) (lf 139104664527037) (lf 12282290311)) (node (lf 106114751783057) (lf 118761685926086) (lf 133050571571216) (lf 106114751783057))) (node (node (lf 11745222791) (lf 9150449853405433594024) (lf 9150666052578913616040) (lf 12214599734)) (node (lf 12550643867) (lf 1728707) (lf 136905641320629) (lf 14362165334)) (node (lf 102816082665643) (lf 53331750412365) (lf 8658067521) (lf 102816082665643)) (node (lf 63225878470707) (lf 119311441666201) (lf 10201415704) (lf 63225878470707)))) (node (node (node (lf 10134610055) (lf 16443154611) (lf 139103053652125) (lf 136349911810076)) (node (lf 14161240211) (lf 35738222026781) (lf 1135037413527748780) (lf 138550948364346)) (node (lf 12953297049) (lf 13893165191) (lf 66528440164409) (lf 16107044965)) (node (lf 61026184060971) (lf 102158438002440724053245970) (lf 3162439) (lf 61026184060971))) (node (node (lf 10403045515) (lf 100617327796375) (lf 576514084792107088) (lf 16241279011)) (node (lf 12282175639) (lf 139101174472861) (lf 132507057856689) (lf 14362894422)) (node (lf 1876137) (lf 113813212455051) (lf 1990843) (lf 138554706460786)) (node (lf 35737416622121) (lf 16443416725) (lf 100065222246416) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 106115288719529) (lf 127558517047462) (lf 11677810734)) (node (lf 10268893333) (lf 576496490592534576) (lf 134706483716307) (lf 117661569302606)) (node (lf 7046897705) (lf 4058707078566841499718) (lf 1056863) (lf 7046897705)) (node (lf 132504104607917) (lf 1777753) (lf 10939990040) (lf 132504104607917))) (node (node (lf 7600842263877932630150) (lf 9150449853405299277976) (lf 495455339820105802) (lf 131953610063926)) (node (lf 837755303000948874) (lf 1745091) (lf 139104664330421) (lf 138552827412566)) (node (lf 837765199746654370) (lf 62127843434513) (lf 8657969249) (lf 837765199746654370)) (node (lf 133602945179827) (lf 1117012018962530504) (lf 138548666662936) (lf 133602945179827))))) (node (node (node (node (lf 1335431) (lf 133603213598867) (lf 423388948615217178) (lf 105563585773596)) (node (lf 14026940553) (lf 279255615845777434) (lf 68727060930667) (lf 12482797626)) (node (lf 1269911) (lf 1876173) (lf 8121147507) (lf 16241279066)) (node (lf 3020251149) (lf 132505178595533) (lf 3350935) (lf 3020251149))) (node (node (lf 13356032135) (lf 16443154581) (lf 6510338139) (lf 12886237248)) (node (lf 954848893111279762) (lf 68723570745373) (lf 7449960495) (lf 12885639232)) (node (lf 417827) (lf 14564270279) (lf 136905641238713) (lf 16644874360)) (node (lf 97318524510375) (lf 1089987672217763986) (lf 3309929) (lf 97318524510375))) (node (node (lf 13624500363) (lf 100617260679318) (lf 1876195) (lf 100067235512366)) (node (lf 12282159251) (lf 9298023808193998979228) (lf 132506990543024) (lf 1876163)) (node (lf 1368103) (lf 7315529805) (lf 576529479565541436) (lf 1368103)) (node (lf 62126769446929) (lf 3468384250458863616022) (lf 113259361976336) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 136901614297241) (lf 16712081641) (lf 102266795671606)) (node (lf 7969822186296669536392) (lf 1597507) (lf 133605898215603) (lf 131955220676686)) (node (lf 15637815465) (lf 114912858300615) (lf 909407) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 66526426882073) (lf 10201096216) (lf 7084346957107568115856)))) (node (node (node (lf 1597579) (lf 8929061901273685835922) (lf 53332555817037) (lf 117658213859356)) (node (lf 10134659219) (lf 12685107355) (lf 139104396091597) (lf 12482986042)) (node (lf 10335993998) (lf 12027628456416746422278) (lf 7986896951) (lf 868448)) (node (lf 15906218155) (lf 132505178595473) (lf 3326251) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 4353710855362368127014) (lf 6376087631) (lf 14362632278)) (node (lf 1237015) (lf 139101174472891) (lf 62129856946225) (lf 131954281152576)) (node (lf 1859747) (lf 15638077641) (lf 136905574121656) (lf 16241279082)) (node (lf 792729753094504590) (lf 14564368595) (lf 3342709) (lf 792729753094504590))) (node (node (lf 95118293049483) (lf 35737953558553) (lf 15638225095) (lf 13087653934)) (node (lf 14429642887) (lf 4228341815) (lf 64329148555315) (lf 16107724912)) (node (lf 100617059360903) (lf 13758980237) (lf 16980484317) (lf 100617059360903)) (node (lf 106114751783081) (lf 119311441748119) (lf 15369109520) (lf 106114751783081))) (node (node (lf 11745222795) (lf 136902151184553) (lf 16712016041) (lf 113261912113206)) (node (lf 50031738724379) (lf 811075) (lf 112434528969722038816768052) (lf 14362034262)) (node (lf 1400875) (lf 114363102445710) (lf 8658067577) (lf 1400875)) (node (lf 8855301943827497287824) (lf 136903762043093) (lf 10201284632) (lf 8855301943827497287824)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 68725987057693) (lf 10469851164)) (node (lf 12013723795) (lf 12550758555) (lf 1135039063399366860) (lf 131953878499386)) (node (lf 1253521) (lf 14430052551) (lf 66528440393817) (lf 16912449632)) (node (lf 15906349229) (lf 1080978823225868432) (lf 3260741) (lf 15906349229))) (node (node (lf 10403029131) (lf 101717107957927) (lf 576514084926357592) (lf 1876131)) (node (lf 100615582834835) (lf 139101174472885) (lf 4722875450107926020144) (lf 13825065027)) (node (lf 1482915) (lf 1663051) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 96218677297294) (lf 14832836821) (lf 85771570872336) (lf 96218677297294))) (node (node (lf 918828892453707914) (lf 106115288719541) (lf 15571108038) (lf 11677728814)) (node (lf 1253401) (lf 4722659250934311747632) (lf 16443662563) (lf 16644595832)) (node (lf 6715398561535624495238) (lf 15906480269) (lf 1139544861982818492) (lf 6715398561535624495238)) (node (lf 132504104607919) (lf 118761685926038) (lf 136349106503696) (lf 132504104607919))) (node (node (lf 13892706439) (lf 9150449853405433594008) (lf 61030211084387) (lf 12214640694)) (node (lf 102814874558611) (lf 1859779) (lf 139104933028053) (lf 131955757547606)) (node (lf 96218878664843) (lf 53331750412361) (lf 8658034801) (lf 96218878664843)) (node (lf 92487031301390908245950482) (lf 136903762043033) (lf 131951596797976) (lf 92487031301390908245950482)))) (node (node (node (lf 11208351879) (lf 12685090997) (lf 138553297895628) (lf 138548935098396)) (node (lf 14161436819) (lf 68723839311931) (lf 7584211051) (lf 12885450816)) (node (lf 12953297041) (lf 14430036103) (lf 4722911483303528562744) (lf 16108003440)) (node (lf 4058562945784431853606) (lf 133605092925651) (lf 3260743) (lf 4058562945784431853606))) (node (node (lf 11476787339) (lf 828762948696850582) (lf 1859683) (lf 16241680498)) (node (lf 14429659287) (lf 139100905971869) (lf 132507057660081) (lf 737347)) (node (lf 1482925) (lf 927853687049044106) (lf 16913416378) (lf 138555109113976)) (node (lf 35737416622097) (lf 9003002018649834406036) (lf 102264245534736) (lf 35737416622097))) (node (node (lf 9731956875) (lf 106115288719513) (lf 15570878630) (lf 131953073193006)) (node (lf 12416393367) (lf 12953559225) (lf 134706483585203) (lf 13825163342)) (node (lf 11879653543) (lf 3468348217263261270030) (lf 1056831) (lf 11879653543)) (node (lf 132503030833297) (lf 53332287348821) (lf 95667712540696) (lf 132503030833297))) (node (node (lf 1187857) (lf 1531963) (lf 495455339820105770) (lf 133053121708086)) (node (lf 1286173) (lf 1679561) (lf 9298276040563618513108) (lf 786522)) (node (lf 783720904639398026) (lf 53331750395921) (lf 8657969217) (lf 783720904639398026)) (node (lf 102816485367955) (lf 977398781112287384) (lf 10940022812) (lf 102816485367955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d062e681c30cad 0x1d0e0e181c70c95 0x1d0c2dd81c10b81 0x1284215835c8e87) (w 0xcb4185474586f2 0xdc4192836c8e8f 0x1d2e0df82dc8e93 0x1cdc38883ed0bed)) (q (w 0x93c0e382dc8e9b 0xfd61fa830a8e9f 0x1d4616682cb0c8d 0x8ba3a9c25505b9) (w 0x90a3aac2cb04a2 0x58c23a47578492 0x1d6e00e836e8eb3 0xdbc3aec3490e8d))) (q (q (w 0xe241c6830a8ebf 0x1d8618683c4871b 0xb723b1c3730875 0x104c30c47658382) (w 0xa7430c47678e0a 0x1dae1f185208ed3 0x192a3b6c3850875 0xb2c333476f85a2)) (q (w 0x10a437747718592 0x10b437f4773884e 0x1a023b9c7730de2 0x19c23bac5090a22) (w 0x1dd63ba86fb0a16 0x6823afc75f06e1 0xb24324477782e2 0xf8c21d4779859a)))) (q (q (q (w 0x1df6068810e8ef7 0x14123bfc29f05ad 0x7040cf45058446 0x13241a984c48f03) (w 0xc9419683d88f07 0x82610b82088f0b 0x11623c3c29f05b1 0x19a4233878982a2)) (q (w 0x1e2e35986af0c96 0x523c6c3f70a69 0x19ba3c7c6bd0c5e 0x523c8c64700f6) (w 0x19b4311879380de 0x1e4c33247958c8e 0xb6a3c9c6450db6 0x160434847978592))) (q (q (w 0x15d438b47998d0a 0x1bfc2c086a68f37 0x1b0431880148f3b 0x191436d80148c63) (w 0x1a8431380148f3f 0x18d436280148c4f 0x1a2431280148c6b 0x1e8618c836a8c4b)) (q (w 0x1b7a1fac3f107e9 0x1b823d1c65500f6 0x195a3d2c63500e2 0x523d3c6e100f6) (w 0x1c0231bc30b0c6e 0x1c2a3d4c70d084e 0x1cfa3d5c717084e 0x19ba3d6c6fd0a12))))) (q (q (q (q (w 0x19a23d7c6eb0a16 0x523d8c6a50a22 0x6ca311c66d0c46 0x94437d47b382ee) (w 0x91a3dac6a50ce2 0xf8c34047b782a2 0x14c23dcc6750ce2 0x101435347bb87ee)) (q (w 0x94438a47bd8732 0x1c523dfc6750d52 0x90a3e0c6f10a12 0x7240a247c384ce) (w 0x1f1639586450cca 0x19923e3c07b0365 0x5123e2c7c5039e 0xbe2317c6f30c5e))) (q (q (w 0x19140a245958b2a 0x142434d46458e56 0x161c2c647c98d1a 0x13c429845878262) (w 0x18d421386308b1b 0x1f3603886268f97 0x1f3e038806f0ca1 0x1f46094812d048d)) (q (w 0x1f4e07d80f90c61 0x43a3eac48f0985 0x1f6607d87d780de 0xf6a3e6c7cd0d45) (w 0x192a3edc2f105ea 0x19a403d87dd85a6 0xb2c3c847df8d46 0x188a3efc7df059a)))) (q (q (q (w 0x19d23f0c6270596 0x43a3f1c6a90596 0x141c35847e580f6 0x142c35947e78d66) (w 0x142c38a47e98cd2 0x143435847eb8cea 0x75c17247ed8d4a 0x1fc621484388fdf)) (q (w 0x1ce23f9c31906dd 0x14b23fac66503ae 0x119c37b47f789e2 0x15cc2b787148ff3) (w 0x15dc2be87148ff7 0x1aa42bc86b28aef 0x16042bd87148ffb 0x15e434047fd8ffa))) (q (q (w 0x54422f47ff8cea 0x200e0a881b69003 0x1cc1b68805808e 0xa7c14e861e900f) (w 0x186c14e86989013 0x20360bd81b69017 0x14f4353839b0d61 0x18041518664901f)) (q (w 0x185c15187329023 0x205625486a29027 0xbdc23048178c96 0x193c00a481985e2) (w 0x1f4400a46218c42 0x18b400a47d18fb6 0x86c055462d8d72 0x206e0bd81b28437)))))) (q (q (q (q (q (w 0x7343c1481d80e6 0x10741608104903f 0x208e1d083d69043 0x209610e84db0419) (w 0x209e0a481cf0369 0x15dc38885790e6d 0x1124226852e9053 0x2dc10082429057)) (q (w 0xcb419884c8905b 0xcb41a48396905f 0x197a418c36f06e2 0x1972419c72d094e) (w 0x20ce41984a3093e 0x20d632983e30cc5 0x195c41bc4a70e1d 0x1c5c20a86fe9073))) (q (q (w 0xc141cb483b8c26 0x13b4290483d8602 0x210618e836e907f 0xa12421c2a305b1) (w 0x9da422c2a102e2 0x9e213bc27b0276 0x148213dc139027e 0x7d4141484787ce)) (q (w 0x212e243847e9093 0x132426283530939 0x3f2426c13d02d6 0x5940f3484f800a) (w 0x214e1f6852090a3 0x127242ac1b90341 0xa842a448578896 0x216e0fa823490b3)))) (q (q (q (w 0x1bfa42ec1710349 0x147a42fc6e1085e 0x94c2f8486188c6 0x8ac38a87bf0232) (w 0x21960dc81a290c7 0x219e39882510d59 0x62c285830001 0x160e172829b0a91)) (q (w 0x151a2c2c25310a5 0x121c2a4486989da 0x21b6012836e90d7 0x8ca437c4eb0a89) (w 0x93c119487184a6 0x21d60c4818090e7 0xb7243bc1b905b5 0x9442fd48798372))) (q (q (w 0xb14172487b849e 0x21f609c813b03c2 0x21fe34d81710cc5 0x217c213842b0dbd) (w 0x2206129852090bf 0xc2a441c4170a8d 0xa842a348858716 0x222612882dc910f)) (q (w 0x12e2117c1f5045d 0x94436b488b870a 0xee4280488d8d42 0x22460578232911f) (w 0x224e0c581910365 0x17b244ac15f0365 0x8ac3da82530232 0x226612e82e4912f))))) (q (q (q (q (w 0x130a44dc4bf0935 0xe1421e489d88d2 0x227e14d82da887b 0x228634784270d21) (w 0x109c38148a381f2 0x13b437648a58e1e 0x1dc03d8620914f 0x22ae23185229153)) (q (w 0x22b632f81bf0ba5 0x22b2457c19b0382 0x5c40cf48ad8e86 0x94e12986b29163) (w 0x28411083bb0159 0x2b618c83da8143 0xdc2459c487096d 0xa8430348b58632))) (q (q (w 0x22e618c83d4916f 0x22ee011802707b5 0x1e141eb83b70615 0x1ec1b648bd86a2) (w 0x1a8c03b87cc917f 0x230609f81f08f9b 0x1342461c31b07b5 0x4e413e48c589da)) (q (w 0x23262428542918f 0x140a465c1710d09 0x233629685350446 0x7b60f7813903d9) (w 0x6820f7c18b035d 0x7d426948cf80ba 0x1a9c21386a891a3 0x235624384b291a7)))) (q (q (q (w 0x5246bc07b06e1 0x522eec5e90bba 0x113446641338266 0x21ac37245e98a5a) (w 0x91a46cc6e70dda 0x3bc30748db8406 0x10542a448dd8dde 0x23862ae848711bf)) (q (w 0x238e2b985810d69 0x1092472c3270641 0xdc2211c423060a 0xa743cb4425808a) (w 0x14b40b5853091cf 0x1616285858491d3 0x15b2475c1fb0485 0x15cc2b648ed8a0e))) (q (q (w 0x23c61cd840491df 0xb62421c5751085 0xd5424e48f38af6 0x23d60f084c4893b) (w 0x23de250837906c1 0x23e624f848708f9 0x6e00d832b005d 0x127247dc4670991)) (q (w 0x23f626484c3032a 0x51247fc3390905 0x54c0a5801502ee 0x1314249830a9203) (w 0x10442034903905e 0x225644a81b6920b 0x241e022803d06d9 0x12ca484c06b06dd))))))) (q (q (q (q (q (q (w 0x2cc1e5490b86f2 0x243e1bd8360921b 0x1162488c413086d 0x10da489c14d08d6) (w 0x104421b491587da 0x24661bd843a922f 0xbe248dc417086d 0x1c4087459b8b36)) (q (w 0x247e1b98438923b 0x10ca490c4bb0a59 0x941eb49238822 0xdcc219492587aa) (w 0x24a6124851e924f 0xb92495c3e71101 0x94122492d83c2 0xde425b492f804e))) (q (q (w 0x242e2be890a9263 0x912499c4270805 0xf9421b493582ca 0x20d421b49378bbe) (w 0x24ee1bc84329273 0x14d249ec0990485 0x24fe237845902c2 0x11bc4a0c14d08b1)) (q (w 0x116401383209287 0xc74230494588ae 0x115c3ac8460928f 0x2526233852c8eb3) (w 0x1012499c4111265 0x314200494b81d2 0xbe24a6c3d507b6 0x104432a45998b32)))) (q (q (q (w 0x254612a82d8929f 0x10e24a9c5750ad9 0xf7421b49558822 0x2566077840692af) (w 0x3f24adc2cf0c91 0x102c21c495d8222 0x25860b582e492bf 0x43a4b1c4670985)) (q (w 0x954479496580fa 0x25a6186836292cf 0x14c24b5c24f05b9 0x24410d496d84c2) (w 0x836096820c8437 0x13fa0abc12902ad 0xbd41d244ff889a 0x14062268500874b))) (q (q (w 0x1102281c44d0a05 0xbc41904441825e 0x82e096820a8643 0x5f21d3c2f5074d) (w 0x4ac0c0417d8256 0x5fe095817e8303 0xea219fc2f3067d 0x4b410743a985ea)) (q (w 0x14162268504841f 0xd020c1c12b0305 0x112c24d434185e6 0xd0e17983428937) (w 0x11d23aec2f30eb9 0x112c24b44758892 0x12662258498892f 0x2092104c12d0411))))) (q (q (q (q (w 0xb544564825825a 0x22a603888a8915b 0x21d2447c44d111d 0xbc447248758256) (w 0x496092817291cb 0xcea0b9c2e90621 0x110c232431185d6 0x111622284ee8677)) (q (w 0xe72093c12703ed 0xba418741f785da 0x14e0298820861f 0x226a1cec5790b09) (w 0x109c48244658896 0x16162be876c89df 0x1bea3b6c2c90efd 0x1f6c45e477f912e))) (q (q (w 0x225e09589009043 0xf2a44dc2cf0469 0x160421b48bd8852 0x2416215843a9203) (w 0x12ca4b7c427122d 0x109c20249718afa 0x1ef646987bc92e7 0x15b2486c3e51219)) (q (w 0xb243c349758a22 0x10f62be843c8f0f 0x4c22c4c5890261 0x165c17c41318b16) (w 0x12ae2d584aa85f3 0x1672289c5b10a25 0x16cc255458b8b66 0x165e2d6859e8957)))) (q (q (q (w 0x166217cc5ad05f1 0x164c2c745998b4a 0x16462c985908b1f 0x52094c1290029) (w 0x4bc00a4137826e 0x4ae0958014825f 0x52096c12d0029 0x18a400a4135826a)) (q (w 0x167631f80148b27 0x522cfc63b0029 0x190c00a45a58bfe 0x16b631c80148b57) (w 0x51200ac5b90029 0x340a24007800e 0x460088144801b 0x11020a2c62b0289))) (q (q (w 0xbdc0974441888e 0x164e1738592825f 0x11920a2c6c70289 0x1b4c2ce446586a6) (w 0x167e367859e8b3b 0x16aa2d2c60b0b49 0x1b2c2d645ab8dae 0x562e280148b5b)) (q (w 0x1d522d8c5750ed9 0xb4442245b38a16 0x171621588f68b73 0x1ef22ffc57312dd) (w 0x10b4478462981d2 0x18e6288890c8c57 0x191a31dc30d06d5 0x18fe167864b04c2)))))) (q (q (q (q (q (w 0x4b2104c2390411 0x100a321c00d000e 0xd5426347558672 0x1ef614f87968edb) (w 0x15b2422c4a50ad9 0x1041a048f19066 0x24361b7836b11ef 0x215a4bbc30d06b9)) (q (w 0x25e626184c9032a 0x197246fc2a111bd 0x13cc4a4497b908a 0x25fe04c83a492fb) (w 0x19424c0c1550489 0x260e19b83390f42 0x15b24c2c879098d 0x1c31049878a16))) (q (q (w 0x10224c4c00d0022 0x31c121498b81d2 0x23f24c7c205131b 0x7cc3ab499188ce) (w 0x119c43b84c88eaf 0x265618f83da9327 0x26224cbc0c90255 0x266632d826b04de)) (q (w 0x100c268847b0a85 0x19243bc863e88f7 0x266e07784048c7f 0x12ca4cec4a10965) (w 0x31c310499f890a 0x7c09449a1819a 0x269602086209347 0x39a4d3c24905b9)))) (q (q (q (w 0xce41ae49a9805a 0x13b433249ab894a 0x26be2338944935b 0xf6a4d8c29d05b5) (w 0x141c4bd49b38042 0x6e43cb49b58cc6 0x262632d8988936f 0xf5a00bc01702e5)) (q (w 0x10741854173817e 0xe640b9441d8836 0xe6420149b98806 0x197419c89b89377) (w 0x26f60ef89889373 0x100c186839907a9 0xe9a4e0c745137f 0x270e1ec83d50132))) (q (q (w 0x11a422b49c5862e 0x55a4e4c317138f 0xc5c22b49cb818a 0x20d41ee89b8939b) (w 0x26e633183ed0bbe 0x130a0fbc08d03ed 0x13124e7c329064a 0xf624e8c4c7065e)) (q (w 0x7dc20149d3817e 0x5c1ae41f789de 0x168c0fb401786c2 0x19642a1848b05f2) (w 0x10da0fbc3390c9a 0x3141ec435d9372 0x104429c86648917 0xd764da866106ba))))) (q (q (q (q (w 0xcfa277c3790875 0x20d421d433f869a 0x196606989948b47 0x19522d4c5870b51) (w 0xca422c435d86ba 0x92416c499588c2 0x26e618f83d8936b 0x2e606180b90c41)) (q (w 0x270a061c09b0485 0x27124eac301064a 0x11a44bc49c58602 0xce41b049d785fe) (w 0xd761ae865693b3 0x264a4edc4170871 0x33c4dc4993923e 0x277e1bc843893bb))) (q (q (w 0x98417249e18cbe 0x115c013815693c7 0x85c10649e588b2 0x5544f3c247048a) (w 0xfcc1ec49e9819a 0x16c4b44317862e 0x1d724b4c10f07b2 0x26f41ca49eb875e)) (q (w 0x26f626284c302ca 0xc2a4f6c4710615 0x115a4f7c3f307de 0x11b44e649f188da) (w 0x115c1938944939b 0xfec1fc830a93e7 0xedc1a8874687f7 0xc0423888cc8e8f)))) (q (q (q (w 0x13e412d852e93eb 0xc0419788cc93ef 0x27ee100824693f3 0x11bc4fec2650a69) (w 0x28060c481e693ff 0x119c32f837911a9 0x12941ae84631407 0x26f44f04a058cba)) (q (w 0xc1427584fb1192 0x233429685350602 0x10441ae835b0cb6 0x195c3328a050caa) (w 0xafc16089889193 0x1974252899e857f 0x2092466c65f06f2 0x114c12282410196))) (q (q (w 0x155c27b85271386 0x180415f88cd0a76 0x194c231840b0826 0x119c28786470a1a) (w 0x197c4e0866108de 0x25ec286865308ce 0x195432e83390cc2 0x23361ae88c90cae)) (q (w 0x130c22b837312ed 0x274049805292ef 0x116411d83d7074e 0x27fc4c489c50616) (w 0x194c32384f709f2 0x1434287852d0a6a 0x196c209860112f6 0x193c22086550cc2)))))))) (q (q (q (q (q (q (q (w 0x23341ae88c90cae 0x262424a8976937b 0x13dc18584f913fe 0x2784327865b0a5a) (w 0x143c3298647138a 0x1104330897b0a1a 0x197419c84a50c9e 0xd7446486570caa)) (q (w 0x17fa464c9bd119a 0x195446488cd87ba 0xafc4cf855692ef 0x24ec20584130c02) (w 0x119c237865f06f2 0xf7432a84630a4a 0x158432b89770cca 0x241249dc8c906ba))) (q (q (w 0x1f5432f499f87ba 0x24ec4cf837306f2 0x27bc32b89770cca 0x2324330850d0ca6) (w 0x25ec327865b06ba 0x232649f89e48fab 0x24ee1bc848712e1 0x245a4b8c3cf0485)) (q (w 0x77c265497787ba 0xa7c4c944cb8926 0x267e19689d692f7 0x25de32b89770cc9) (w 0x195a4dec5390fa9 0x26f44bb49c192ae 0x1584501835c92ef 0x26224dec4630cba)))) (q (q (q (w 0x245c33249d78926 0xfac1f481f6922f 0x7de20887d5099a 0x9c44f284dd02e5) (w 0x245c0fb85df04ce 0x14b427585350782 0x1f5432e8665137a 0x121c4ce41f786ba)) (q (w 0x118c233865f06f2 0x14d4133893684e3 0x191c138841106ba 0x19940fb86530a22) (w 0x25dc29c865d06ba 0x26020fbc6570faa 0x7dc32a40c18182 0x7de32e84a50ada))) (q (q (w 0x18ea138c2ab05c9 0xd761e28403066e 0x115a31dc4671065 0xe6c1e247d58632) (w 0x24de21b8656922f 0x14c411d844108c1 0xc644e183d90766 0x143c32986471172)) (q (w 0x25de330864f0a1a 0xf624c0c4fb0a61 0x1f523adc31b0eb6 0x193c2b684410c76) (w 0x19444bb81f70ca2 0xf124cec9c103ee 0xc3413385df07ca 0x18ec29a84571192))))) (q (q (q (q (w 0x194c1cd856d0882 0x19443278977133a 0x2704330865703ee 0x14d413388c88c77) (w 0x25de1c284389193 0xdba31dc63b0ca9 0xc643d0875b134a 0xf1400c830e933b)) (q (w 0x2641ec40198792 0xc3e45c8319133a 0x267618083131385 0x177a4d2c03f06d9) (w 0xf741f683d90172 0xc144dd894c8173 0x10400f834102ae 0x1e841b789830662))) (q (q (w 0x58c32e863b061e 0x11043ea831908c2 0x19540fb86510c9e 0xdcc21986569307) (w 0xc4e549839306 0xfb405c83d90bbe 0x58c4c180b987ba 0x195c18c87d508c2)) (q (w 0x193c220863b0cc6 0x19424c1c1f70ca2 0x19541cd81f706ba 0x198432989270a0e) (w 0x198c32b8983106a 0xadc4c4435d8c76 0xc04210463b8576 0x260e00f8156924f)))) (q (q (q (w 0xb9423181b90969 0x47c30049bd8a5e 0x192414f82a10c96 0xc3a4e5c5490a7a) (w 0x272c2dd49e1923e 0x14d423184b3070a 0x121c288864704ce 0xf942ef856d0cba)) (q (w 0x197c41989e10ca6 0x19940fb865107ba 0x32c1eb44b38cc6 0x12cc32b49cb8746) (w 0xd7429c893706ba 0x191c18c848a8967 0xfb42ef88f10a16 0x19441ee8515106a))) (q (q (w 0x195c49b84b303ee 0x12ce1a684c28917 0x27861c384670f42 0x25e2442c3871109) (w 0x27fe185838b08e2 0x275a501c3a307ad 0x13244bc84f502ca 0x119c4a485350986)) (q (w 0x24dc48f866307ba 0x24de245835d0cae 0x24da4ebc1650991 0xdba49bc35d0a72) (w 0x23de18c87a111ee 0xff617f830507f9 0x22e4187839f1109 0x2432502c65b0c9e)))))) (q (q (q (q (q (w 0x281432843138626 0x145449c4a0583ee 0x12ce2598978940f 0x23d2504c0bd0485) (w 0x28145034a0b88d6 0x122c1ae86571382 0xc341e5435d926e 0x24de0f984d48917)) (q (w 0x2e24e0c4670fa9 0xc643ea846108d6 0x117a05cc9c10cc6 0x1992502c155063a) (w 0x281e1ae8657129e 0x2b4506c3af074d 0xdbc0208621003a 0xc3e18c87a1061e))) (q (q (w 0xc641ec80991171 0xdcc48485ba941f 0xc6432f843b0b0a 0x195c0fb86510ca6) (w 0x55c049894c9423 0xd3c00f8305020a 0x1e841b788f7061e 0x110422b846102c6)) (q (w 0x22e24a6c3190c9e 0xc2c2ab83b30772 0xafc4a683870976 0x115c4e089c902c6) (w 0x193c508844108c2 0x1804503840b0cb6 0x195c1ae86550826 0x194c0fb86510632)))) (q (q (q (w 0x27404a80ac929b 0x28443b1830e9423 0x19443298657129a 0x8ec298430f83ee) (w 0x1d640b1802302ae 0x2e44e183d90766 0x22e44e2846108ae 0x11041ee865b0632)) (q (w 0x19443278653061e 0x1d6205cc65703ee 0x115a187c4570662 0x4124a6c4670ec2) (w 0x155c28082271316 0x123c19b834f057e 0x24341b5846b060a 0x193c220865508ae))) (q (q (w 0x36e01580da844f 0x18042058761044d 0xd74478894d0826 0x19541cd864f0882) (w 0x281c05c86610a1a 0x1d8c0fb86510cae 0x119c47841f78cae 0x177c32784411192)) (q (w 0x7dc1ee883507ca 0x195c05c83c10a1a 0xc544f840b98cc2 0x89e0af815683ef) (w 0x2e215fc3530615 0xdaa05cca070a72 0xc1424d435d869a 0x1d8e2c285ba8ec3))))) (q (q (q (q (w 0x274a41ac39b0791 0x13b444048f187ea 0x2536193890c9103 0x25324c5c3e70cc5) (w 0x14942ab494d85fe 0x274e26384c305c2 0x266429784bd05c9 0x27c62a584910aa2)) (q (w 0xf744e9840b0869 0x198c2b9866513e2 0x197c2c0864b0af2 0x13e429844358afa) (w 0xdec21a899913a7 0x7740f289890b76 0x27c426384c302ce 0x15e433185810c96))) (q (q (w 0x15cc332857d0cbe 0x262427c8536886b 0x132424881e11332 0x18ec17245378986) (w 0x281e260852b08e6 0x18ec4c484f90aad 0x281c26288f503ba 0x27c432d864f0e8e)) (q (w 0x281e08d839491eb 0xb94293855706a2 0xcbc26084730c76 0x7744cc4a1393e2) (w 0x23d450984c50a6a 0x192c328843513e2 0x197c2bc86630b02 0x195c2b986650afa)))) (q (q (q (w 0x262427c852e886b 0x284e0ee81e11332 0x18aa50ac413080d 0x13dc4a44a1781de) (w 0x286e1cd84029433 0x130a21ac4350171 0x258a50ec30b06aa 0x198c2c0864b13e2)) (q (w 0x197c2b986650af2 0x160432588f50afa 0x15cc33285790cc6 0x262247ac57d0cbe) (w 0x131c0ee899913a6 0x14de29b89f108e6 0x27c4474863b0aad 0x2084057823093e3))) (q (q (w 0x287e31586529043 0x3bc32381f51042 0x1984324824904c2 0x196c29c853b0a62) (w 0x106c1d886010816 0xe2c18584f713e2 0x199447a8537070e 0x15cc32586630cbe)) (q (w 0x193c2c085790afa 0x195405c85590cb6 0x115a05cc657086a 0x9bc29a441b88ce) (w 0x14de1dc8502886b 0x89429748218a5e 0x27c62af843a91eb 0x90412280c70419))))))) (q (q (q (q (q (q (w 0x15942af883e9443 0x288e2af8868907f 0x10da512c9770b75 0xf943294a278abe) (w 0x157c08d8a249453 0x253c32b865f0172 0x4a24a7c6570cca 0x6d2512c0230132)) (q (w 0x2240914a2b82a6 0x19ec252866e945b 0x28c62088900945f 0x2402519c0f10c45) (w 0x9543404a35882e 0x28e605f85e0946f 0x19d251dc4130871 0xfb42ff4a3d8876))) (q (q (w 0x1ee41f68a38947f 0xebc3af47b98d02 0x28e6461831b07b2 0x28ca459c49f1165) (w 0x10a421d4a3381e6 0x21dc0d94a4187ca 0x290e0e082da90ef 0x4c2522c4131201)) (q (w 0x188a098c1bb037a 0x6ee33c8011001a 0x89a0dec37b0b79 0x2b2113c01f0356) (w 0x75c0d84a478746 0x129c3c8836e9493 0x292e33d84a50cde 0x6ea526c41312e5)))) (q (q (q (w 0x19c0da41bb800e 0x293e0ec81b280cf 0x1ef2491c9230d05 0x13040da4a51837e) (w 0x7340d94a5388a2 0x156c1ee843a94ab 0x292c33a83730ace 0x295e48b867e9497)) (q (w 0x296633e849f0cf5 0x159c2ad83dd1245 0x14e452b49238ce6 0xdb41b98a3c94af) (w 0x1cc2b3855b07ba 0x114c52b897894b7 0x19f418c8671036e 0x11c339867b093e))) (q (q (w 0x1cc52d8367067a 0xc342b3856107ba 0x129c33d4a5b9496 0x6da52dca5b0c8e) (w 0x116252ec1b510ea 0xc641fe4a5f844e 0x6040d843fd9496 0x1a0c248853b14c3)) (q (w 0x132422984370822 0x296c2b3855b07ba 0x127c33e84a70c8e 0x298e3398a4b0cf6) (w 0x14e41b6844114bd 0x298c0e684bd10ae 0x127c33e866d0682 0x296c33d84a70c8e))))) (q (q (q (q (w 0xff41a088be94bf 0x19ec253864714b6 0x19d41b9892287fb 0x159c2b083dd14ae) (w 0x292c18c8671061a 0x297c33a49238ce6 0x248c1fe8963091e 0x292e33d849f0cfa)) (q (w 0x292c4bc834d117d 0x248c1fe846712c6 0x129c24f86470cfa 0x7640da43fd8cf6) (w 0x292e0a584589247 0xdba1fec3fd145d 0xebc4bf4a5780f6 0x296e1a4834092ff))) (q (q (w 0x188a52fc37b1209 0x6ea531c0fb01f2 0xb442b641bb8cf2 0x10ac2be843294cb) (w 0x52c0d84a6786f2 0xaac15481ba94d3 0x16f41bd867494d7 0x29be0c884c694db)) (q (w 0x191c3c880690379 0x20d62868834837b 0x16f2538c0ef0b71 0x101a539c67d06fa) (w 0x5a40184a758672 0x5c423f40e581ca 0x29de0a381a282d3 0x82a53cc43f0905)))) (q (q (q (w 0x28941ec4a7b843a 0x5c42414a7d87aa 0x2a0603d885e94ff 0xb62541c1150d51) (w 0xa742b5855d049e 0x93c43c881c950b 0x32433a85f10c6a 0x157406880cf017e)) (q (w 0xf62543c85f0ad6 0xc6c4618a89941a 0x228c07d86351517 0x14f43b98a87021e) (w 0x234c348885f1502 0x2a3619e8396950f 0x235c1b7853d138a 0x20740eb83191062))) (q (q (w 0x217c06780c90c6a 0x2a04543811b0d22 0x14f45454a878ee6 0x43c45180fb0c6a) (w 0x217c5408773150e 0x25c09648a38d22 0x2a3e0678772950f 0xdba548c85b0e25)) (q (w 0x2a4e46b8a5b94b6 0x2a043b9885f0632 0x2a5e18c88d6952b 0x1dcc42f8a95008a) (w 0x297254aca81021e 0xf6254cc1b70086 0x2a6e1b789eb93d6 0x2a7618d88c311ae)))))) (q (q (q (q (q (w 0x6dc54bc047152d 0x2a3c3b980c90c6a 0x2a3e540885f152a 0x234a54fc96b11a5) (w 0x158c2b5811510e6 0x19d405f85f1015e 0x51c54a877301a2 0x23843d548d3951e)) (q (w 0x75c388870f0a72 0x15ac142816f0366 0x17c454286a91502 0x226c0fa8713017e) (w 0x2a3c0a38563015e 0x1bfc469861301de 0x2a5406886751146 0x14e454847ab8ee6))) (q (q (w 0x15ac3d582a10e2e 0x34433a80af0ac6 0x2a3c0a38773152a 0x1eae45188d30c26) (w 0x1ef244dc0e30801 0x53c52e48a3838e 0x23860a8824491a7 0x8d2540c4ed0739)) (q (w 0x4a40db4a85828e 0xbcc46b4a8f8256 0x33c54e4a9185e2 0x2a5c0d94a9d80f6) (w 0x14b2550c07b152f 0x13843ea4aa38982 0x20c44ea832f07aa 0x1fcc04481d7072e)))) (q (q (q (w 0xc6446b833d00f6 0x2a7454a80c90c62 0x109c38084290dde 0x6e454f885f0f56) (w 0x2fc2f7856b0aba 0x1bbc54a80d10ce6 0x2a5c3d584270852 0x2a54064863100f6)) (q (w 0x1c0421486ef153a 0x157642f87ab084e 0x1eae06780c90c61 0x115c230816302ad) (w 0x2a5e458870e952b 0x173254fc1710e1d 0x7040df8711071e 0x2a7e54f8690954b))) (q (q (w 0x2a52553c31908c1 0x2a241ed4aa98632 0x1f2c02288b49557 0x1ea451c47cb9422) (w 0x1f2e08387cb0fb6 0x12d2556c1c10f2d 0x20ac3934aaf88c6 0x2ace1a883969563)) (q (w 0x2ad62e684270b95 0x2ade32b84270ca9 0x2ae622384490fa9 0x159c29e8a7f1141) (w 0x1104452843f066e 0x1f2c3be80cf152a 0x22d4179855d0632 0x15762ae8ab68f97))))) (q (q (q (q (w 0x15743e589eb0159 0x2ae418c88b506de 0x22d454d80ac8f97 0x109c38248a18632) (w 0x77413848a58e22 0x117e18c845e93d7 0x2a6e198832907b1 0xc255bc05d0345)) (q (w 0xb7c1394031810e 0x21e29888e9043e 0x217a474c1710501 0x8423047cb8f96) (w 0x7040d04abb803e 0x2afe04f83d6957b 0xc4a560c40107ad 0x131a189c2ff0f0a))) (q (q (w 0x70c452838706ba 0xc2a1aec55d0372 0x70c1ae88a5105e 0x15743d487db0372) (w 0xebc42f806b156a 0x1f2c08583d907b6 0x1184270844086bb 0x42c3ed8319015a)) (q (w 0xd723d4c7cb10be 0x15ac0d1885f0632 0x1ea40a3805b0ace 0x1e3a1aec7cb0aba) (w 0x3522aec0cd018e 0x43a2b3c0030016 0x51c0cf47a98aba 0x9040668a868f97)))) (q (q (q (w 0xca41b7485f848a 0x1162194c38b12f2 0x13b442948a588ce 0xd761ae877290a7) (w 0x21023b9c0b310e1 0x2abc22c487180ee 0x2b0e1a08370956b 0x2a4a562c1990019)) (q (w 0xa441234ac7804a 0x11c42614ac9836e 0x2b362b8856c9597 0x1f763a887dd0cd1) (w 0x13ba567c5ff0d4d 0x128448544ef8afa 0x1bba568c6751217 0x2852569c6730a22))) (q (q (w 0x7543584a158ad6 0x1c2ce4ad58baa 0x1a56bc723001a 0x190a56cc1cf0392) (w 0x189256dc1cf0392 0x2b76349800d000e 0x2b7e00680070c61 0x2b8631182cf0c49)) (q (w 0x2b8e34782cf0ce5 0x6c24adc2d312b5 0x34003812b0252 0x157c21c4ae5828a) (w 0x104c3394ae78ad6 0x6c401e89a295d3 0xe6c4b949a38366 0x2bb60088adc95d7))))))))) (q (q (q (q (q (q (q (q (w 0x82a577c3391429 0x2b92578c2990a7a 0xe6c2694ae58022 0x2bce1d883a689a7) (w 0x1c57ac0110c4d 0x2bde355817502f6 0x1aac003800d15e9 0x2be603a862695eb)) (q (w 0x215a511c4171445 0x2bee26284c906a6 0x43a57ec28d0361 0x2c0605a8aff81f2) (w 0x91a581c3390d4d 0x1bc57c4b058136 0x2c1e03a812a95f3 0x7340d881b502ee))) (q (q (w 0x2c2e07181729613 0x1aa4586c0ef15dd 0x1a92587c1110c0e 0xf8c352476b8ed6) (w 0x3e407d86269623 0x2c4c16886849627 0x2c560a881550c96 0x54c1678b130d09)) (q (w 0x2c5658a87dd0cd2 0x1f7c58bc37b0871 0x1704354810f082e 0x44408b80df0c0e) (w 0x46458a856b0abe 0x15a41bd89d89633 0x283c3b549d98ad6 0x13b44ec86a30f9a)))) (q (q (q (w 0x1a1429e86b10d4e 0x38c16885c10d52 0x43c325805b022e 0x99c05e81510d66) (w 0x15942af8b151632 0x1a123b5c1190492 0x192c12382d10402 0x1a8c3ef807b0f9a)) (q (w 0x1dbe3b786849633 0x21c44838b1314ba 0x1a8c58c810f123e 0x247e20b856b0abe) (w 0x118412382050881 0xb44334864b15f2 0x247a58cc6a1059e 0x17043548417162e))) (q (q (w 0x44408b80df0c0e 0x1dac08c856b0abe 0x247e4ca83208ed7 0x1ab258dc9d90d4d) (w 0x6c23b5c1190ed6 0x2c6258ec16502c2 0xce41b24b1f923e 0x2c8e1bd877a9643)) (q (w 0x2c962b5856906c9 0x2bac352862902e5 0x3a430386a90826 0x464087811101c6) (w 0x1ec58786a28c53 0x192c05e86ad0c52 0x1ac4353811905a2 0x1ad429d85390d0a))))) (q (q (q (q (w 0xe92314c1190ed6 0x14ec3424b0f8762 0x18a433482cf164f 0x18a608c876b0d6a) (w 0x1a2c1bd877b0d19 0x1ec2df869102e6 0x157c087811701c6 0xb24133869b0ad6)) (q (w 0x80404f86290ef2 0x13b4441476b848e 0x199440886611107 0x1de42af853b0a7a) (w 0x44416686010cc6 0x99c31482cd0cae 0x1bb44ec87329023 0x5444084b298e16))) (q (q (w 0x1d4087476b8ed6 0x1e3c59186349023 0x18b42d580150fa2 0x1d403780691152) (w 0xb342b5855f021e 0x2c8e3b582670c52 0x25a42b5855f0b45 0x195c1bd856b0ad2)) (q (w 0x45c2dd88a90ca2 0x2cae20986548b47 0x1dac13380e30b45 0x168e5918629059a) (w 0x43a3b5c413162d 0x27642de45a38b46 0x15ac2af8a3a9647 0x18a416582cd037a)))) (q (q (q (w 0x43c08886030ce6 0x19d431482cb0b46 0x37c31482cb0b46 0xb2414b86668b47) (w 0x2cb631482cb0b46 0x9c53e8aeb0ce1 0x3a429e81b70cfe 0x38c03a80fb0cda)) (q (w 0x298c3a887e30826 0x19cc07a86030232 0xb2c2d182c90cce 0x6ba3a8cb2d0c52) (w 0x1b9a596c16502c2 0x187a597c37b070a 0x6da598c4110826 0x2bbc3474b33829e))) (q (q (w 0x2cd634a868b0c0a 0x2cd259bc0e901f6 0x1f4a59ac0e901f2 0x18b42d2862515de) (w 0x3a459b8b350b5a 0x3ec07c8634966b 0x200c3a84b378d22 0x24e259cc5a30212)) (q (w 0x15ac2af83991616 0x195c32a841304ce 0x1de407a86010ea2 0x25cc31482cd0b46) (w 0x180449cc6570826 0x2ce43bc865501ea 0x168c0748629059a 0x3e434980109673)))))) (q (q (q (q (q (w 0x2bae2098aea9677 0x185438687010e46 0x2f40a7800711b6 0x2b7407a82cd1312) (w 0x51459d862f0256 0x2cee02180e90592 0x180432a80e91271 0x2cec0ba82cd01ea)) (q (w 0x1d4412c82631672 0x6d249cc6290b46 0x24e43bc814f00ea 0x9641318b3b0312) (w 0x2ce431485a30ea2 0x2cdc1f189109273 0x1a3434d856b0abe 0x3c4302875104ce))) (q (q (w 0x10c49c86250d1e 0x18a416485a31672 0x3e40ba8620967b 0xb3459d8939167a) (w 0x1d4413182590c52 0x98e2d18b390086 0x91c01380e314f9 0x10c07c82910256)) (q (w 0x2572314c0bd0fb6 0x2745854939800a 0x98c31489390fa2 0x1d4405e8b390086) (w 0x26c3db42638b46 0x2cda2d1c0d10fa2 0x1972314c65705a2 0x1804328875195de)))) (q (q (q (w 0x15ac2c249398caa 0xb442df869712bb 0x13243148aef9272 0x46c2008305072a) (w 0x2844229826105c6 0x98c2d18779162a 0x26c12380f101d2 0xf6c1eb832707ba)) (q (w 0x168e06887d1013a 0x2c52508c15100f9 0xe52585c1510ef2 0x100259cc3050632) (w 0x29343474b3b875e 0x22d449c82d10c0a 0x101259ec0e90c52 0xfb42ed4b3f8ad6))) (q (q (w 0xfb42f74b418c3a 0x54459e4b438e12 0xf407980450732 0x13245774b3d8b46) (w 0x2ce40a88629116a 0xf7419384530802 0x46c59e83d707b6 0x98c585826105c6)) (q (w 0xf4079804501d2 0x24e2022c0d10b46 0x18a40748b3505a2 0x1dbe3bc876e9273) (w 0x24e62d180f31271 0x1a3c34d83ed1221 0x15ac2af85e30c0a 0xdcc4ed4aef84c6))))) (q (q (q (q (w 0x197c24889070cca 0x66420983ed087a 0x195430085df0b76 0x2bbc16889890cc6) (w 0x46c16f86291272 0x1dbc130825d05c6 0x10c131856b0abe 0x85c2d1803701e6)) (q (w 0x6dc0688045048e 0x168c01e8043008a 0x15ac2af8918808b 0xf5c1ee8691087b) (w 0x3440a88247013e 0x1a42df807b0d16 0x1df403787d10efa 0x29322d1c0d1008a))) (q (q (w 0x27c3db462981de 0x1df403787d107ae 0x18a42e5493981a2 0x155c29f4a4d8732) (w 0x63c1dc83b715df 0x91c0d88401040a 0x29341ed8a11064e 0xb8c16f85b70022)) (q (w 0x454130825704ba 0x98c2e085cd0b9e 0x1bc3e8807b00d2 0x24e416480d10efa) (w 0x2bba526c0450b46 0x440d883b7031e 0xb8c16f888f0802 0x1a8c371826104ba)))) (q (q (q (w 0x27c1ed8327087a 0x5441238217040a 0x1ec06883dd04c6 0x131a577c2c90efa) (w 0x100423a8305072a 0xf6c220832708b2 0x6c4102809f031e 0xb8c0088151048e)) (q (w 0x1aa4130825704ba 0x24e45268aef0e1a 0x1ec03487db04c6 0x1143be806f0fa2) (w 0x168e2d182c901a2 0x195430086290cad 0xfb421e493985a2 0x16fc34d8691149b))) (q (q (w 0x1f3a577c5e30d16 0x177c2dd8657149a 0x1f457782d10cc6 0x2c2e06883d90632) (w 0x24e605683991271 0x195c2dd843d0ca1 0x24e6068893905a2 0x1a5a59cc0ad15dd)) (q (w 0x10044178b3d8b0a 0x16fc3488b39075e 0x46c58583dd1272 0x1dbc08a826105c6) (w 0x15ac022877d0b46 0x1182022c0d104c6 0x196418f824709ce 0x1406889e902aa))))))) (q (q (q (q (q (q (w 0x53c10b824689cf 0x168e131876f04fa 0x11232cc9190d15 0x3f4087404589ce) (w 0xa41f980e489cf 0xb3c33440e587b2 0x2b8248cc7710d0a 0x3f249cc07500de)) (q (w 0x6bc585c1150086 0x24e448c810f05c6 0xb3c0dd4b39808a 0x33c59c4add95ba) (w 0x7240d7817715c2 0x9ac137893915ba 0x2972570c0451232 0x2c8c33a4b398016))) (q (q (w 0x16fa591c67b0cde 0x1a2c348869513b2 0x18125a2cb23059e 0x2b8a5a3c6910826) (w 0x2ce402d807b168a 0x2b8402289190236 0x6ec167869295c3 0xf7421e4b398022)) (q (w 0x104c2024b4987ae 0xe6457180ef080b 0x45430186751692 0x1e4406489190ad6) (w 0x6cc03485bd059e 0x6ca5a5c2cf0336 0x72449ccb4b1272 0x9ac13782cf0376)))) (q (q (q (w 0x139a5a5c0451232 0x19ba5a6c12b0046 0x32457188a1161a 0x4543018675169a) (w 0x2d2c0bb81ad0cf6 0xb3c33c866d0376 0x11448c826b04de 0x228459a4b0d95c2)) (q (w 0x1a4c00280c9021e 0x6cc0bb8b4c9697 0x9ac3488b4b15ba 0x2b84344811504de) (w 0x2c34022891905c6 0xdec51d8ae295c3 0x1a44570807b0d16 0x45408d86050b7e))) (q (q (w 0x2c3448c856b0abe 0xb443334a3b808a 0x11451d895b0c7e 0x157c4888ae29477) (w 0x19d41f681150c06 0x178451d86811232 0x15ac02282cf04c6 0x2bbe03d8aee95c3)) (q (w 0x157c0c08aa10cb1 0x199c4ad827b0ad6 0x28ec34d83ed008a 0x19661318ae10bc6) (w 0x256c32c8aef0365 0x28ec03f80450cce 0x2cf232cc26315c2 0x24642b5865903ae))))) (q (q (q (q (w 0xfb4022866712b6 0x2b842f18a3b0d36 0x1966570869104c6 0x2b8432c811b0b7d) (w 0x5232cc0451232 0x256e03a806900de 0x54165811b0c4d 0x87c14c4a3b8c46)) (q (w 0x6cc1718273042e 0x28ec0bd8ae1965a 0x98c06780d1020e 0x2a22577c95b0cb2) (w 0x6dc586c8bb004e 0x28ec14b8b3d8a7a 0x256c577810f01f6 0x285433a4a3b8cb2))) (q (q (w 0x180c339867b0672 0x53c5644b4b8cde 0x3ec51d87d11593 0x19644ad8aef021e) (w 0x2bbe10087b69477 0x172c1ee8415086d 0x27c29d83d70bb2 0x2d362b5855f0532)) (q (w 0x26ec050c0a107ad 0x17642e584150672 0x98c2b5853b0526 0x24424ddc5d10b6e) (w 0x2d325a7c56b0abe 0xb7c2db85cd1376 0x16f416585c1022a 0x1ec03485c715de)))) (q (q (q (w 0x28ec07c80c9021e 0x33c40849bb8cb2 0x1c4c4ec86e89477 0xdec5734b4d8e0e) (w 0x2d46526870895cf 0x32413182930141 0x19640bd8a3b0256 0x9e40b5845896a7)) (q (w 0x27643804b5584c6 0x48c13780110dc6 0x425abc07f04c6 0x2d663f1870d04de) (w 0x9bc5ab871b0021 0x98c5aa812316b2 0xb2c33d4b5580fe 0x9ac0914b578d5a))) (q (q (w 0x19ca5acc07f04c6 0x214c3754b239646 0x15942af89d90bd6 0x1d525adc2630492) (w 0x15ac5ad86e11076 0x1c2454086fe96bb 0x16c1318b5d0bde 0x2ca659487169503)) (q (w 0x2a0602d8a811699 0x1cbc276839d0e1d 0x2ca454087310bea 0x14ec5aa8b591646) (w 0x5d44dd807f04c6 0x6b403d805b0cb2 0x32408781ad048e 0xe8c220809f0732)))))) (q (q (q (q (q (w 0x5ec51d812b16a6 0x1dac362439d8cb2 0x1ae4305856b0abe 0x1f42305c6c11522) (w 0x182c1ce476b81a2 0xb2c531439d9376 0x182e07c87d10c4e 0xe72540c14f048d)) (q (w 0x1f821cec659052e 0x1f863be810f0192 0x1f7c58d82cb1645 0x16c03f89fb0fc6) (w 0x1f6c09589fb16ae 0x1f8403d810b035a 0xe7407a81151476 0xe7632c817b1376))) (q (q (w 0x1d457c82cb0f29 0x1df457047958336 0x182a3f0c0fb00de 0x87c14c8107167a) (w 0x1e545968273042e 0x98c32c839d0fc2 0x2b8603a8b328c17 0x1f8430580d10fa2)) (q (w 0x182e1318659073a 0x1f4403a814f035d 0x85c5784b1b81a2 0x2c6c0d981090532) (w 0x1f8430582e305be 0x182e1318659073a 0x157c3d389110c19 0x43c03d819b0ad6)))) (q (q (q (w 0x27c1eb83dd022a 0x3e416f82990192 0x1e9e3058659073a 0x1e9c5a48b210e1d) (w 0x43c02d856b0ad2 0x27c1ed830d1376 0xb7c06480f90532 0x1e9e3058659073a)) (q (w 0x1e9c3d18b490dfd 0x66c16f8299013e 0x3e4087839d1376 0x1e8e30580c90cb2) (w 0x1e9e3ef8b490fc5 0x1e9c0028a1113f5 0xe743f089bb00fe 0x196407c810f00f6))) (q (q (w 0x98c3d1860b0192 0x2c7457782728f4f 0x1e9c04f8299043e 0x182c07c80c90f46) (w 0xe7632c8263073a 0x182e507852b0fa9 0xd6405083a10615 0xb1c2118141032e)) (q (w 0xd0c0898081010a 0xa644e6860b00fa 0x1400580f9021e 0x1f6c29e84410a76) (w 0x2622040c16104fa 0x48a3d1caf5059a 0x43c00f812900be 0xa3e3ed828f0566))))) (q (q (q (q (w 0x3ec3d3cb0d0fa1 0x1e8c14782990fc3 0x58406882630102 0x14f41ce87dd046e) (w 0x3e43d340818cb2 0x20410f829901f6 0x8dc06886590a7a 0x1f42040c39d0fba)) (q (w 0x196068805f00ca 0x344123828b0cb1 0x181a147c39d0fba 0x1e8e35386a91222) (w 0x195430089110cad 0x1e8a3d3c56b0abe 0xf5c1ee87a7059a 0x181a3d1c56b0abe))) (q (q (w 0x15ac35386a9080a 0x180420286568f4f 0xe643d382cd0caa 0x1df407480f50f46) (w 0x1f7406886590ad6 0x4140914405873a 0x1f4407d80350f47 0xed41d883d90042)) (q (w 0xe9c03280d1075e 0x5ac295827c8f4f 0x1e9c1eb844108b2 0x27ec10b828f080a) (w 0x196404088db048e 0x1f7406882630fb6 0x843e84081873a 0x22ec123428f807e)))) (q (q (q (w 0x1df407d82910fa2 0x101606883db051e 0x43c05681131421 0x3e410089fb0142) (w 0x34420280050016 0x2142118358880b 0x182c03e83430226 0x9f44e6830b031a)) (q (w 0x5fc09f8141031e 0x43c0b0853b0882 0x3e44fd83a10746 0x3443ed80050016) (w 0xe743ee8081080a 0xe9a1a1c2630cb2 0xf6400f83af11b6 0x43c01f828f0fa2))) (q (q (w 0x1f74040840501a2 0xd0c1318659073a 0x1f440aa8246851f 0xd0c14780fb0522) (w 0x19643ee80d10102 0xb4c4cc4081873a 0x9bc13582610376 0xd0e02e8b22851f)) (q (w 0x2bc21acc53d074d 0x19f2202c299013e 0xb4c2de867512ba 0x14ec3c187a7929e) (w 0x15ac1ee852b13de 0xa3c0a082610cb2 0x20408d82e3073a 0x2aa403e495d85ea)))))))) (q (q (q (q (q (q (q (w 0x3241d1810f0882 0x43a4ccc2f5000a 0x33c1ec89bb8042 0x10140bc89990256) (w 0xd0c337440585ea 0x195a1a1c2d30b7a 0x195432886010ea2 0x1d441698b4a8ea3)) (q (w 0xf6409a831b0ea3 0x3a408380fb01f2 0x98432c895d080a 0x46c1ce828f04d6) (w 0x101617a808105be 0x26ea4aeca8712c9 0x2d3c31a4999819e 0x2bc40bc87ab0b4a))) (q (q (w 0xf5406480cf07ba 0xa3c16f840507b6 0xe74040826104d6 0x32405047ab8cb2) (w 0x5e4149812b0143 0x14ac48187a69377 0x3241eb83dd07de 0xbc44cc89bb15e2)) (q (w 0x98c2b5853b0f56 0x50413582610cb2 0x46c171839d051e 0x1e9e202808105be) (w 0x1f6c09a88c30ea1 0x3a408380fb01f2 0x98432c84050f4e 0x4541ce8081051e)))) (q (q (q (w 0xe9c560428f8102 0x1ba2202c2ff060a 0x2d2436f86e516b6 0x148c2eb47519652) (w 0x9242b2855f0ea2 0x1c523a8c3d707ba 0x116423187510a46 0x15942af83d707ba)) (q (w 0x1f6c220805b0492 0x1b8459086fe8ea3 0x1e9e2b585690e1e 0x17442fa8a4d0e61) (w 0x1bb23d5cb250672 0x171c37286e916b6 0x172a3d5c2630f56 0x230e36f85ef16a2))) (q (q (w 0xf6418687a70f56 0x14ec3a883a7075e 0xa6402d8071046e 0x3ec0bc877d0a7a) (w 0x98c13d80d10fa2 0xb7c08d828f0cb2 0xb4c33947518102 0xd641eb47a78caa)) (q (w 0x3418183090802 0x34412e82570fa2 0x1eae0b0845886b3 0x199433188530cc1) (w 0x9242b2855f0bbe 0x2aa41a1485384c6 0xe7429e844110a6 0x98c14783590236))))) (q (q (q (q (w 0x196400780810ea2 0x188416986228687 0xa3c3a883590686 0x19641ce82630102) (w 0x195c16986748687 0x26ec29d83429377 0x1964131875106b2 0xd0e040828f073a)) (q (w 0x1a0c1acc4171229 0xb4c2f086030d02 0x1d46131856b0abe 0x283c1d083130801) (w 0x32407c82010142 0x26ec3a888528143 0x1f429d853d0142 0x2c07c80c9021e))) (q (q (w 0xe7432c82630686 0x20408d8115051e 0x19941ac86628143 0x15ac2af85df0c02) (w 0x454147839d04c6 0x55446d43438102 0x184420b870a90a7 0x25cc46148db9662)) (q (w 0xf644cc80e911b6 0x46c13183a7075e 0x1d440678853000a 0x28414781150686) (w 0x230e1cc86590102 0x10da453c8a70dd1 0x24941ee8a1191b6 0x4542b5855f1186)))) (q (q (q (w 0x20fa461c0810142 0x2a2c461483f87da 0x19641a1875110a6 0x140408115051e) (w 0x14821a1c0a1019e 0x252c4cc475187ba 0xe641d383af07b2 0x230e06780050ad6)) (q (w 0x20ec46187511249 0x214c38984ed0dfe 0xd0c38a87171376 0x196412485650abe) (w 0x20408a828f073a 0x1082040c0a1019e 0x14ec04040a1876e 0x6240bf40818cb2))) (q (q (w 0xd0e29e8aaa851f 0xf9c2b2855f1101 0x19f4169865e8843 0x19c416986528ea3) (w 0xa6404b8af09103 0x24962b58a269187 0x98c16985df07ca 0x252e04088811376)) (q (w 0x252c513c4130f4d 0x26ec08a82d30c02 0x289c21b494b8fba 0xf942af81150c06) (w 0x1f744dd894b0bc2 0x98c04088810ad6 0x15a42af84b89297 0x29364348680944f)))))) (q (q (q (q (q (w 0x2aae2dd82d30b79 0xa62560c297036d 0xe144aa4b0d83fe 0x2bd416581ba92ab) (w 0x180c16586069637 0x2c8e05988bc9643 0x2c9633982cb0d4d 0x2ca635a82cb0d05)) (q (w 0x2cb62de82cb0b81 0xd6241dc8db1075 0x28aa1acc56b0abe 0x110422c4b319576) (w 0x8c0da4b338a7a 0x128c25c4b3d803a 0x2d2e18283949693 0x2d360da803f0301))) (q (q (w 0x5940b08139163a 0x2d4e15782e496a3 0x23b25aac4670989 0xd744804b57885e) (w 0x2d662c082d89203 0x25aa5adc21f0a5d 0x9bc2974b5d8b02 0x13e45ad855696bf)) (q (w 0x2d861c9830a96b7 0x28c246ac57111a9 0xcc423a4a3186ba 0x11625b1c52b02d6) (w 0x9841384b6588de 0x1c5c2bc873e96cf 0x1e6c3544b698ff6 0xb042ab479b91c6)))) (q (q (q (w 0x9841204b6b883a 0x75c445867c96db 0x46c2de86750372 0x14d423781ba9117) (w 0x19c432c8531044a 0x24e25b7c2cf04fe 0x222c1728b6f0316 0x19c432c853508c6)) (q (w 0x157c1ee867507ca 0x191c16486690ad2 0x1966167827f05a2 0x19d2445c32f08e9) (w 0x178432c868107da 0x98429a4659859e 0x2dbe094885e9273 0x2dc61f183e70be1))) (q (q (w 0x2dc42fd83e50e29 0x1bc41f685ec96e3 0x137c04f820c96e7 0x54412044df843a) (w 0x2dde16486a896eb 0xb242f286a507ca 0x34402288e096f3 0x11632c827f16f2)) (q (w 0xbd404e8b0b1345 0x2dc45b986fa9617 0x90c5bcc26116e7 0xf5c02180fd0136) (w 0x45408481070366 0x2382585cb0b07ba 0x196458582e3020e 0x1cca585c04504fe))))) (q (q (q (q (w 0xf9436e4b7b8672 0x8741204b7d8bd6 0xf5c26f824296ff 0x2e0e3e8878e9703) (w 0x2e1638783e50be9 0x2e1e2fc83e50e25 0x1f421cec39d16f1 0xf5c121806f013e)) (q (w 0x2de6068877d1476 0x7be17081ef0589 0x73c0e4814515b5 0x83427881ef05ca) (w 0x42c5ba823d043a 0x45413f88e1018e 0x2de45b9896d1056 0x19640228b0b073a))) (q (q (w 0xaec172404587ba 0xfc0d841ef8392 0x25b40688b80873b 0xf9433186530c7e) (w 0x1dbc2ef865707da 0x9fc1ee8659008a 0x4643b7404585a2 0xf8c47886a48c7f)) (q (w 0xcd419585350d66 0x5240a7802d05fe 0x1a8435583dd048a 0x2c44359432b817a) (w 0xed41de81730a62 0x44419580e70436 0x2f412183dd022e 0x46413189190d52)))) (q (q (q (w 0x114164827f0c7e 0x86e03987f2808b 0x2942195c39d0369 0xa2c120439d8ae6) (w 0x58c0da43bd9442 0x3e45c1463f82ce 0x1966068877d01f6 0x2bea194c2ff0651)) (q (w 0x71c25b48f188e6 0x206e037881a94a3 0x2cd2585c0fb021d 0x18d4548810f01ea) (w 0x9fc57f8b0b0252 0xf7429a8b7295ff 0x11241ff852c9617 0x2c46181844d0612))) (q (q (w 0x2cd60948a910c59 0x2de633882cb0d49 0x6ea2c7c58f0b41 0x19ba2d0c1e103ba) (w 0x15a5c0c67d06f2 0x129c2b640578076 0x1dde25387769713 0x2e2e05a80bb0c45)) (q (w 0x2e3617f830507fd 0x1192220c2f70881 0xbd45124465832a 0x25fe1e7897e944b) (w 0x1272579c09d15e5 0x3442ae449d8896 0x2e2e05e8b8a8abb 0x132a5c7c5750f79))))))) (q (q (q (q (q (q (w 0x15c445944cb8722 0x190e00886429167 0x21a2565c38b1595 0x15c44354b918ade) (w 0x2e5621688349727 0x2a023cac7950fb9 0x2ce456e4a8181a6 0x275619689d495bb)) (q (w 0x27d259cc3f31389 0x143448b49f58606 0x2536196894c922f 0x1ea24a7c35d129d) (w 0x15f44ef47a98efa 0x18e6214863893bf 0x228a4f4c00513d1 0xb3455e48a38afe))) (q (q (w 0x2dae0a08b6a957b 0x23c2495c5111255 0x15bc47648f18272 0x240e0a08902972f) (w 0x25425ccc5750a8d 0x10b420449518af2 0x2e6e21684028813 0x25aa5cec2cd0341)) (q (w 0x2451c496b8596 0x21ae2be886a9473 0x10ea218c4310789 0xb2c5ae4b9f8af2) (w 0x2e86166876496bb 0x25ea4c2c57b1309 0x109c21b497b8592 0x190e0a286429747)))) (q (q (q (w 0x267248bc42d122d 0x10ac4ef499d87e6 0x5a6253816893bf 0x291249dc4a51275) (w 0x10ac2774a45884e 0x13be2518abc8857 0x211255ec4a511fd 0x15cc4ed4845885e)) (q (w 0x1ef62c087bc93b7 0x2a4a509c1d71425 0x10b450d4ba580f6 0x286e2bf8ba0885b) (w 0x264a4bdc58112f5 0x14342b649938b02 0x2e9e0c7849a9743 0x26ca576c69315d9))) (q (q (w 0xa8c5cc49b3803a 0x15ac2af8a3c9733 0x131251ec2cf008a 0xc4274ba98a56) (w 0xb925d5c10f109f 0x11c43a4bad84f6 0xdcc1b681b5036e 0x7540eb8a72975f)) (q (w 0x24645d7866f036a 0xb3c13f82d10c8e 0x46c5364a73947a 0x28f4167827f1232) (w 0x16f41c2867494db 0x2ec633e8baf8236 0xdbc22989190992 0x29b43378a3d06e6))))) (q (q (q (q (w 0x29b6539827f059e 0x246453681d71761 0xb3c168864704fe 0x6f433a4a6d947a) (w 0xb3c1688a3d14da 0x15ac2af891a859f 0x2cac0228924947b 0xb4408a86570c02)) (q (w 0x5240378a60924b 0xadc1724a61904e 0x2b94539c25714db 0x29862488a611657) (w 0x2ec6376837b0bb1 0x2ece2db837b0c19 0x2ed60228bb1147a 0x11c5dbc18f0301))) (q (q (w 0x1ec45f81b31773 0x157c46f86fe9777 0x131c24287170c26 0x29845dd8bb506e6) (w 0x13242638449124a 0xb3c13f811b022a 0xcac5db4a6186e6 0x95c1724bb58362)) (q (w 0x97412b8ae4976f 0x2ef60a882ce9777 0x131c5da827f0ede 0x298413f876f06e6) (w 0x2efe0a88bb494c3 0x1a9a475c0c711d5 0x5440da4bc1922e 0xb3c13f876f1787)))) (q (q (q (w 0x8142208994978b 0x54458c82470642 0xb241e08bc500f6 0x31c002827f0ede) (w 0x54442f4b19859e 0x2c58c86a50102 0x1dbc16782c90026 0x2be45e14b1984fe)) (q (w 0xb2413f876f1632 0x15941e54b19859e 0x8641214bc58ad6 0x1bc44ed86fc978f) (w 0x95c4c44bc98c1e 0x15ac4f84bcb84ba 0x195c53089f1808a 0x112c2624a6185a2))) (q (q (w 0x2f0c5304bcd8892 0x42c5e34bcf859e 0x2f3c167825705ca 0x5440d84bd19632) (w 0x2f4457282cf0316 0x138c2204bd1979a 0xc840a8824708c2 0x42c0408bbf13a2)) (q (w 0xb3c13f8bd105ca 0x2f3c03a807b1632 0x2f460858244977f 0xb3c5df825d0292) (w 0x29865308b19179e 0x9125dfc36908c1 0x9940084bcf803a 0x217c57c818b04b6)))))) (q (q (q (q (q (w 0x20640da81b10656 0x9fc3b786ab02a2 0x6d25e9c2cf0592 0x253a5e8c15117a2) (w 0x2f4c1308bd10a72 0x2f4e1678a6105a2 0x31c5eac205048d 0x6d45eccaf917af)) (q (w 0x278c13f876f02a2 0x2f4e16482cf17a6 0x2be45edc0c70f6d 0xb2413f876f059e) (w 0x2c7e2208b1e97bb 0x1ec5e88081046e 0x2f7416780c700ea 0x9fc3b78af917a6))) (q (q (w 0x2bc45e4bdd8592 0xb2435280450aca 0xb3c5ee8bc297bf 0x2f425eec27f0ede) (w 0x58c2974be184c2 0x18ec15b854d1442 0xb4413f8be1129e 0x9844f18bd314c2)) (q (w 0x195a2a6cbdd059e 0x268a31dc11b0ec6 0x265423a47638086 0x8145834bd388b2) (w 0x91c12e8bd30882 0x2c642a68a61048a 0xcac0d882cf1032 0x31c095454d836a)))) (q (q (q (w 0xcac2a6801d160f 0xb3c40c81b50362 0x2f7647580108a9b 0x153616781510a99) (w 0x2c64022856b0c75 0xb442a68a610cbe 0x16a62d4833a8a9b 0x29d231dc1b91165)) (q (w 0x119c2974a6181de 0xb24492864a9633 0x46c0f542d185a2 0x15340dc8a26924b) (w 0x217c0a78128944f 0x181c48886a697c7 0x1142b5855f0226 0x3342d14be58592))) (q (q (w 0x2a3a2d1c2cf04fe 0x17025f3c0c7019a 0x172a5f2c2c917ca 0x157c08a85b71222) (w 0x15340ea80450ad6 0x24461c28be505a2 0x2a441718bdd17c5 0x7240e7870d0dc2)) (q (w 0xb242e6837d0d52 0x2444168854d059e 0x2f940ea86a897cb 0x2444168854d0592) (w 0x2dde4888b7697cb 0x1df40578bc50de1 0x295c483830d0fca 0x7542e6837d0dc2))))) (q (q (q (w 0x1145f2806f16ee 0xdcc168854d059e 0xdf437049119222 0xe6c2044b778b9a) (w 0x2f960fd8240978b 0x2fa6297821d0485 0x2dd25f5c1fd0481 0x24444f84bed83fa)) (q (w 0x2fbe0088a8e93e3 0x73c0a28ad9001a 0x24445134bf18392 0x53c066823e9223) (w 0x2fce12b8010944f 0x1c00680110b55 0x9845fbc72717eb 0x2fe60b281c904ae))) (q (q (w 0x6241688af91005 0x594167825b15ea 0x43a5fdc54d0592 0x1ec58f4bfd960a) (w 0x118258fc2c905a2 0x20458f491f923e 0x31c1238205000a 0x2fec13f800b14ba)) (q (w 0x1acc0a882d1059e 0x153416782c917f2 0x31c0614b1f85a2 0x2f8c5f387e50187) (w 0x5fcca9100f6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,807170154542482580947650297928),(12,807172572394130821253746507848),(13,109412682498185),(24,941362284558745737),(34,5973205051),(41,9334975834338937225364),(43,918845935957803149),(50,968374534997680271),(51,792729752825897095),(64,14429921343),(67,9187577545776375971992),(80,121510599164060),(86,118211594543254),(92,95663820357678),(96,101167351931015),(97,101167351947411),(109,3246739559059535568903),(114,5050852365374812762992500056113287),(146,10994736874783114616842),(147,11289920813158069854226),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,122105197422654854925770786),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(162,107214464712872),(171,819750800968704134),(180,486447590205251631),(185,118761685926041),(190,102266259734699),(191,95669055742090),(192,102266125508746),(193,102266259726474),(221,819754099772031030),(222,6715258910908740976686),(246,1080969475564880016),(247,1139516820946280621),(251,136904365957321),(260,837771247530205330),(261,1089971177462849682),(262,1089973376486105234),(263,1089973376620322962),(269,968388282986913931),(275,100067437764751),(279,35667554709024130099240998),(297,9150449786876590481433),(305,12416393279),(312,869297544769175725),(315,1116998273120780440),(317,1116994424628682904),(327,97318457401482),(351,8744783628215627874498),(359,12214329403),(360,11677458491),(380,14794739153262386675778),(391,9150666049830000468166),(392,12175328513094859710474),(393,118211393167510),(395,136903627710614),(400,963883583378350214),(404,1135039611141693582),(405,96768768655499),(413,1621361843598065704),(415,130305953980554),(416,13691871370),(417,968382784086392978),(428,4612231007312841777177),(430,95),(454,8412670175645416308881),(462,4612122903329330552849),(466,117661972979858),(467,133055135768722),(468,133055269986450),(478,8929075413172348158118),(506,8412692696941886718105),(509,9187505488733100589209),(510,119309226336310),(514,74962330008625314283045010),(516,409875400350056474),(525,136905372745926),(526,9335079443521531822237),(528,37783396492984789552783385),(529,16913244316),(530,932353984919879819),(533,62128917250127),(534,517964540790104138),(536,4353827965996922167366),(538,1121523865061171369),(542,436897547668676625),(544,1982691),(546,13724918087124272185396),(559,127557778923686),(562,15906513073),(570,1117024664621220008),(573,21270183525948022788615549289702842450),(581,7342335617775384059926),(587,138554573168844),(588,138554573168812),(589,131957301805228),(590,138554371711148),(597,14352071353534306172974),(601,1135039612819472587),(613,1085495067303846033),(617,4353954082180255375410),(623,134704335896755),(627,6862891439434994139274),(631,508942495175229454),(639,1135043461982863572),(640,1117027414004367540),(641,1135041812513849524),(642,1135043461982617785),(649,14757935756351518720054),(667,1135041812513890484),(678,11811676219),(686,100615448510550),(691,963870386017198219),(699,16644055153),(705,58337459990928894345445468),(706,508960090515767313),(707,15089887040847405711394),(708,14315123789751604543522),(709,3187015),(710,1139547611231617208),(711,2711851),(712,3350835),(713,80273610948675),(714,14315123807345938333762),(715,3285319),(716,14942313105852063088706),(717,15052993570294320398402),(718,1089951383434608754),(719,1080944184179867760),(720,8892199938323725557814),(721,74960485199089612400091195),(722,702641815480746012),(724,297137347420929252496962289698),(725,1116972981198831736),(726,80273610948714),(728,562985691509096496),(729,544971292731129894),(732,4612167936026263920666),(738,508960089509019662),(750,684627416971264024),(756,9298280542513307254996),(767,68725987041368),(773,9187496480434535473299),(784,783706608773414958),(785,819735405792378934),(786,837749804301860922),(787,864771402066083904),(788,436899197137412125),(789,517964540790104090),(790,927821796849270862),(791,963869287847886934),(792,80273610948698),(794,80273610948704),(795,64080595611984007657504902),(796,436896997308817433),(797,797205861105492048),(799,128104850071694),(801,1026919683100868776),(802,1135006073687965820),(812,7932942225440269975638),(928,783705507583754289),(929,864786795631353905),(930,508960089509019718),(931,1026942225639678146),(932,113813011112078),(933,4722659250934043238417),(934,1117024659184681049),(935,38689795484596856279998481),(936,1080963977804906559),(937,4722911454162846089241),(938,3948026620722459328591),(939,100615380738099),(940,9150666049830000328902),(941,972895730972352647),(942,1026940026280878283),(943,68916778559838786648817806),(944,131957301878956),(945,7158129430351393734795),(946,4722875425365827190831),(947,1080949679992873053),(948,8855139778499468304443),(949,968374534997622918),(950,1085489020191482032),(951,105565599940671),(952,102266795728959),(953,36574359866791184122036249),(954,136353804632183),(955,3947882487389555646478),(956,102266258858047),(957,4722911471757179936848),(958,118209782169742),(959,1117010361103884343),(960,34156212980577554080808998),(961,132506722082992),(962,118211527385238),(963,576529476142719032),(964,127558516924591),(965,68311392898444385069744174),(966,1121523864993988761),(967,963850593868234838),(968,819733752497750062),(969,9297816617319285096494),(970,864791193812328511),(971,576496490458341424),(972,105565599572026),(973,16913006721),(974,12885958746),(975,1134987379708313724),(976,118211460325578),(977,544751652661578232786224021644),(978,657604169670852686),(979,100067235807295),(980,824243403734728790),(981,127558516940969),(982,1135043459901522039),(983,1117005969500332110),(984,963875885588340800),(985,792729753295634571),(986,9150548936445525671993),(987,100617260753046),(988,9150404798711757217846),(989,1121530462063755417),(990,563003284097818672),(991,1116998272918749241),(992,136353804116064),(993,1121496924475826326),(994,9298028306845622304814),(995,113811266068650),(996,1117010367815278650),(997,6161707950666083065898),(998,864771402401169472),(999,78624410157102),(1000,7932924192900087103622),(1001,102814740168794),(1002,127558517186767),(1003,96217603424395),(1004,102816082477195),(1005,14430003350),(1006,105565331505215),(1007,864791193610469439),(1008,599227965676834873488121708690),(1009,105565330866239),(1010,113811198787734),(1011,1117025761380720704),(1012,1116998272918937664),(1013,136351656632416),(1014,1089988770453708864),(1015,1085473625686343855),(1016,576514084792098896),(1017,118211460325518),(1018,9298028305192797995054),(1019,1139547611231748312),(1020,1121524414682103894),(1021,16644055165),(1022,16644571265),(1023,136351656714294),(1024,127556637876399),(1025,100617059385486),(1026,914331341415366795),(1027,936862534228893835),(1028,1134992872366907451),(1029,8929061886975671803965),(1030,842269348726947979),(1031,864793938631483456),(1032,96217603424391),(1033,1134992875118403645),(1034,927847083804196911),(1035,927847088032440384),(1036,1597606),(1037,102816149790859),(1038,932347939015483531),(1039,1085495067303862445),(1040,76171514204269013099806900),(1041,972895731307430035),(1042,134702658117778),(1043,869295345141883022),(1044,16644964481),(1045,16711983288),(1046,842274297670213779),(1047,132505715417264),(1048,8855414550312466382990),(1049,16107552879),(1050,4243174525351855054870),(1051,7449870383),(1052,11677851744),(1053,16912711773),(1054,131955691233424),(1055,37783396492990287110930457),(1056,114363101986951),(1057,562985691710423069),(1058,4722897966455654572094),(1059,38690090871222504845148185),(1060,4243030393119402549274),(1061,4612194985665601749034),(1062,9298244482376448442537),(1063,102265051635847),(1064,7084382987553988771984),(1065,1094477526070378631),(1066,6530642832140206948366),(1067,138554371571884),(1068,4722929492202868924445),(1069,35667554709024130031992854),(1070,33249407921889691792883726),(1071,873799495061913738),(1072,8596759265629327753272),(1073,136345884762167),(1074,6530642832140206915598),(1075,1116998267818156087),(1076,4722929499351238279228),(1077,4612194984015663169596),(1078,936862532081139847),(1079,1103452285839441980),(1080,13960339591),(1081,35665710034614558912618518),(1082,102266461053066),(1083,52896777140706607834316860),(1084,797207507151339576),(1085,1116976274834137143),(1086,76171218835662161023672476),(1087,9150422825756194070571),(1088,963870387493060671),(1089,38690238458685344318980125),(1090,8892357580805304344770),(1091,4722929496600915435549),(1092,4722911454162846146608),(1093,1117024664621293736),(1094,1116999922856960055),(1095,1117027414004408500),(1096,5571448169104933314598),(1097,103915594293390),(1098,96218677321870),(1099,68915929865478613935382674),(1100,869298094457880745),(1101,1117012018828214457),(1102,132506990543049),(1103,851250702679785520),(1104,1026938926433222798),(1105,563012080190840849),(1106,136905372745894),(1107,9298248997517256466510),(1108,113809252540462),(1109,8596759265629327523896),(1110,1080959577744744497),(1111,1080943079768596527),(1112,33249407921889691860066342),(1113,563012083009585200),(1114,118211393175694),(1115,7084252354570109820987),(1116,118761685926095),(1117,118211594215559),(1118,4353868498943659786262),(1119,114363102478511),(1120,8855301946026721869968),(1121,56826413423925238221193367),(1122,4612231018861204095058),(1123,9150449853405299318936),(1124,9187523508080217538713),(1125,7084387452663326171179),(1126,119305401016411),(1127,33248374904215516744073233),(1128,4353954082179651166263),(1129,6863013050368560021639),(1130,4612194985665601798224),(1131,113813011087535),(1132,76171182000688916748419132),(1133,138548934877277),(1134,963856087936098331),(1135,4722929492202801815581),(1136,101167352111254),(1137,138551351058529),(1138,977398780709625990),(1139,576496490391142429),(1140,3947882487940049682479),(1141,101167352160403),(1142,4722911481653858385982),(1143,4612217503663067480126),(1144,1135044011469701289),(1145,544971293200973880),(1146,1121523863249158325),(1147,118211460325580),(1148,563012083009732682),(1149,136905372598448),(1150,9298244508218461757648),(1151,4058765635258407313450),(1152,53332488683585),(1153,72846340898429289400500397),(1154,576514084523606095),(1155,114363102093451),(1156,114363102445713),(1157,508966138500882511),(1158,114363102494918),(1159,33249039131134402605752334),(1160,62129386807355),(1161,132506319249577),(1162,4722911471757179977753),(1163,517963990832963654),(1164,105565600006207),(1165,4722929486155689426973),(1166,113809789468811),(1167,1017931177355690118),(1168,9187577559523492823249),(1169,1085463728604979342),(1170,8855306447427124691112),(1171,121509726724252),(1172,6825871834553210798184),(1173,4722911482202070376473),(1174,1085473625686343849),(1175,109413756493959),(1176,38689795687284131098124336),(1177,563003285842837578),(1178,824256049930616982),(1179,806209212203679826),(1180,1121523865061171383),(1181,4612194984016132972623),(1182,950360688727310483),(1183,136904366031017),(1184,127558516924585),(1185,136904365760681),(1186,8560307181378587918530),(1187,124258706833543),(1188,136905574195416),(1189,101717040807999),(1190,14564319433),(1191,1135039060446134318),(1192,4464548950739855573017),(1193,4612217503662865915966),(1194,38690238422646651494293521),(1195,977351494393905244),(1196,3468402267055859392541),(1197,96217066496016),(1198,510089935692546072168654520454),(1199,995365892903387216),(1200,1049444828667314345),(1201,136905372827856),(1202,62266099870727869073277062),(1203,544971293200973849),(1204,534855082416361340200658010191),(1205,576496490122706969),(1206,1121530462130938039),(1207,576529478290464856),(1208,8006855317920656318642),(1209,436899747497394202),(1210,4722861930511541452855),(1211,4722875442960161013777),(1212,1135039612819472588),(1213,616566981956874077582003806267),(1214,1121529914053034197),(1215,14564352151),(1216,1121515068766748853),(1217,819750800968704143),(1218,72846488431799445993537592),(1219,4722911478904005312567),(1220,810743601982406702),(1221,9150368735829206351897),(1222,101167352135827),(1223,133603012305043),(1224,9298280541963283046608),(1225,616566980923842897554063212604),(1226,15168250022),(1227,7932973744041195815046),(1228,118210855911559),(1229,3468402267056396263453),(1230,1121529362552316105),(1231,138554640113865),(1232,824254399454986286),(1233,7158129430352400441490),(1234,936862535503929483),(1235,833236304170303536),(1236,4381495706021261461097490666356870),(1237,3948026620171965292614),(1238,9297942706013082640430),(1239,75264524619585371485307074),(1240,4722659250934244573213),(1241,118211594018951),(1242,833236304170303548),(1243,797207507151323195),(1244,118761685434503),(1245,100067235856447),(1246,5050924164386044802047296578371692),(1247,65289926782530619156545607),(1248,1121528813534765263),(1249,1089989871509602502),(1250,133055404237001),(1251,132506319397062),(1252,132506319511753),(1253,1094493471136735379),(1254,136904366022857),(1255,132506990485703),(1256,132506990485680),(1257,1139547609419415733),(1258,133055337078985),(1259,1085495067505270953),(1260,32342344752912631104413710),(1261,563003286044147741),(1262,14497276039),(1263,62128917282895),(1264,1121528812796502221),(1265,1121502422705299632),(1266,1044959370579132584),(1267,8929061901822569136274),(1268,133053390708871),(1269,1085473625619234989),(1270,75264524651118265860980930),(1271,9187505488733838868674),(1272,62128917045307),(1273,8560307183028392280258),(1274,9298280542513911234761),(1275,1139547610493149365),(1276,76171514204266814009647305),(1277,842273746773524627),(1278,1121523865061089449),(1279,623997044324460250020454170818),(1280,7084346957107501006992),(1281,1094493471136465043),(1282,127557241856135),(1283,941365585509941441),(1284,101167352135833),(1285,132506990420137),(1286,133055471313042),(1287,118761685901459),(1288,9297861645066738319448),(1289,76473745654669069155442734),(1290,3579078218551902052378),(1291,4243165518152532975645),(1292,1139547611097399509),(1293,62126769504303),(1294,596757225045801650684908077250),(1295,64683951334284852560511002),(1296,8929061902373466046630),(1297,37783396492990287110963229),(1298,116009685147786),(1299,828762948696924295),(1300,7895990143215137570841),(1301,96768768458887),(1302,941357887116247192),(1303,113261912383542),(1304,563003285842886721),(1305,819741454247182390),(1306,4612122919274195460125),(1307,9150404751430072582169),(1308,8412683685340961161351),(1309,118209245298823),(1310,563003285641355293),(1311,563016480385097753),(1312,576514084456497177),(1313,4722875425365827223599),(1314,436899197540114461),(1315,1094492920843780243),(1316,1085473624813813926),(1317,127558516859049),(1318,614073270333270578028574375990),(1319,1085463728873414798),(1320,38689795687284129957158929),(1321,8892380107049778143374),(1322,1085463729074946190),(1323,114363102445743),(1324,131953610055734),(1325,932356736584630410),(1326,837765749099577482),(1327,576514084523597841),(1328,32342234076958386618327069),(1329,842273196279382070),(1330,4722897968105123176495),(1331,508960090381549647),(1332,96768768688297),(1333,7121294495598012334134),(1334,1139516820946329776),(1335,1085497266528559277),(1336,4612167953619255418909),(1337,1139516820879220912),(1338,3948026620722459303962),(1339,6161707950666083065870),(1340,1022377595733884970),(1341,1103514961828012178),(1342,7969961822627082592394),(1343,4058765635257266298927),(1344,968374537145409671),(1345,10536878144),(1346,6161743979463571816470),(1347,873796744135131270),(1348,8929192521607073153170),(1349,8929192519404828639367),(1350,72543260848257297793810571),(1351,7158124910807975280774),(1352,13893132463),(1353,932353986262057098),(1354,1017922379652120710),(1355,33249002093520070249930790),(1356,837765749099683982),(1357,128107534688406),(1358,1026938926433427591),(1359,102261024219179),(1360,968387731150725259),(1361,9187577559522083479729),(1362,7711671320714378879023),(1363,124259244040358),(1364,8338896709048270700678),(1365,819750799357239312),(1366,4722875425365692997679),(1367,8596759261230744305712),(1368,15369437304),(1369,1080985420631179408),(1370,68310433703781902035288112),(1371,33248374904215516744040465),(1372,15369691343),(1373,15167774855),(1374,481939042305957930),(1375,972895729025728659),(1376,842269348727054478),(1377,932357286340444298),(1378,4787213223945863495938016134922379),(1379,7637740259473202692231),(1380,56524034363530048621887623),(1381,1121528814205788361),(1382,4612217505313207337022),(1383,864759854442152000),(1384,6715123808968777523254),(1385,117659958960218),(1386,8929021365024385925136),(1387,8929034874177625145458),(1388,8412584591307564245127),(1389,564559297937638673671957897362),(1390,6863008549519725232191),(1391,8412526040113757700186),(1392,100617059385479),(1393,102266795933759),(1394,8412526042313250930856),(1395,436899746691932177),(1396,819708464736944157),(1397,4243188036150669582362),(1398,837768498281513018),(1399,842273747377504403),(1400,56826413423925238221193362),(1401,133055739748507),(1402,864790096045736000),(1403,58035339234529919429312576),(1404,864787345521631296),(1405,1135039612819210412),(1406,851283145722814630),(1407,56523739179593322934091839),(1408,102814606057614),(1409,864749957629435968),(1410,824250001677009043),(1411,7158160953349493571718),(1412,8892204438074592379026),(1413,1044952773643403353),(1414,6936818044362321772691),(1415,121510397894802),(1416,136904567341208),(1417,864793943195304000),(1418,864782948078452799),(1419,4722803383716721319953),(1420,136905574195384),(1421,7084369478404239851583),(1422,101716571013289),(1423,101712879149115),(1424,864791194482761756),(1425,35666890743346460969328665),(1426,105565330817087),(1427,139101106339898),(1428,1135012671428460607),(1429,626466575771387920914379538600),(1430,864791193677455376),(1431,1080977166776803345),(1432,124256626532487),(1433,127556369473702),(1434,6457112607209724887118),(1435,85221144526906),(1436,136905439764681),(1437,1117012018761105560),(1438,96768768532615),(1439,414381199000592410),(1440,9150287705671201398812),(1441,1116976276981891161),(1442,62266542718683125576622094),(1443,837755298839748666),(1444,4722875446807511826479),(1445,959381633421082768),(1446,6862981525173181964454),(1447,436899197540098077),(1448,102266997956777),(1449,1139516821147680944),(1450,136905372827824),(1451,38690090857708407696777278),(1452,436884902144081976),(1453,9335174027362191507637),(1454,436884901674221593),(1455,1121530463204679849),(1456,72846193301957052991029393),(1457,131957033476281),(1458,136904365645990),(1459,9187347846252058771629),(1460,16913465473),(1461,76473561164692741804105885),(1462,1121502422369714342),(1463,7158165463545855164550),(1464,136349643120727),(1465,136353804386393),(1466,101167352135855),(1467,927820695659610193),(1468,963875885588070463),(1469,1134975281925840971),(1470,7896134288640320413774),(1471,1103483076057931942),(1472,8855364996965891448886),(1473,6752183951195412414550),(1474,83569997979735),(1475,1089954680358510679),(1476,4722897966455855759407),(1477,84122774093878),(1478,119311374590104),(1479,68723839295536),(1480,563016481593065532),(1481,563012083009683516),(1482,517963990832963606),(1483,4612231017211601076286),(1484,563013731270271005),(1485,414381199336292426),(1486,4058576456583313965070),(1487,544988887534731344),(1488,4722884457306241294398),(1489,576514084792131672),(1490,113812742463626),(1491,131957301805227),(1492,9187564045974489211056),(1493,837755302665371783),(1494,74960522106096258035064984),(1495,869294791224598582),(1496,9298086833846011830353),(1497,7600761199081552486428),(1498,1067455378080784550),(1499,869298094457921712),(1500,130305752514731),(1501,68915892994512863035252908),(1502,96218475126843),(1503,1017928428643729551),(1504,7084067686645966094400),(1505,100617126535310),(1506,517963990765748250),(1507,851281496925184150),(1508,9298122869238087204944),(1509,7121276478999942758446),(1510,16175112368),(1511,828762947891355783),(1512,101167352119471),(1513,1117024664151195814),(1514,1094475325906272403),(1515,133602945056915),(1516,73449327915567977048694848),(1517,100617260753043),(1518,8412544060559849750675),(1519,64684615579203840059629627),(1520,1121502422369697967),(1521,7158165463547801387146),(1522,828762948898177171),(1523,7158160955548516860042),(1524,9187523484988258820246),(1525,1094475876803190950),(1526,1094475876803190959),(1527,4624869764775942602002249773301894),(1528,8412584591307564245134),(1529,68915892994512862766760083),(1530,9150611980242568675448),(1531,1116991675178483832),(1532,932346290217803914),(1534,824250001341440142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6c19c8a79123d 0xb4416781510ad2 0x29e60b782c90d5a 0xdc41868bdf0d51) (w 0x200c0238a790d46 0x217c06680d100de 0x1a9c0a8881911c2 0x29e616882cf0592)) (q (w 0x29e25efc0c7021d 0x242d54a79963e 0x2fee3938bdd17c6 0x243c7855d0fb5) (w 0x2cfc209863497ff 0x16940778bff0736 0x18c45f681150b3a 0x2f745f18009028a))) (q (q (w 0x2c7c1678bfb1056 0xb4453c81cf0392 0x2e543784b3f8a9a 0x1144f887130dfe) (w 0xb3c5f680d1015e 0x2cfc0e4882b001a 0x2c7c2a682d1039e 0x161438a49f194f2)) (q (w 0x1142b589f10bae 0xb442a68a7903aa 0x27c447082d093e3 0xb3a4f8cb1f059e) (w 0xb8c53cc2d111c2 0x85c3db4b1f8a9a 0x98c0b2827d167f 0x15341678b1f14f2)))) (q (q (q (w 0x29e64f8851505a2 0x1aa458fc30d1179 0x2444231880117f7 0xb4405780450aca) (w 0xb3c53c80d10d4a 0x2ef416849118592 0x1be427686fc977b 0x95c5f584409803)) (q (w 0x2f4c223812f001a 0x24440e481cf177a 0x145453c80c7019a 0x153416784ad13e2) (w 0x20f41ff491185a2 0x247c4b688bf13e3 0x7f4220899517a6 0x9043be80bd043a))) (q (q (w 0x95c023804311c2 0xc037800d036e 0x95c56c4a7982a2 0x75c38f859f17c6) (w 0x2b645f9885e95b3 0x7240e7871f14f2 0x54440c81d503ae 0x2b66063813694f3)) (q (w 0x85c12d82470b46 0x73457a82cf10be 0xb4448886af03a6 0x22fa2d1c2c90a9a) (w 0x2ef622c891f0982 0x1142b585650915 0xb24167877d0d4a 0x122c45588008917))))) (q (q (q (q (w 0x92402285650abe 0x91c057825b0d66 0x74c0e68af5042e 0x168c03781b70086) (w 0x29e435781511032 0x153416889110592 0x11040fe8241059e 0x11c021877d177a)) (q (w 0x168c001806f036e 0x1abc0e681d315ea 0xb240a8881914f2 0x2444168854d059e) (w 0xb26057810e808b 0x1ad2167c0810485 0xa2411f42d18822 0x122e1d983d6847f))) (q (q (w 0xba2a6c3390901 0xfbc4b645a3866a 0x6d4229836e9003 0xaac1548ae49157) (w 0x29e60ee8b669223 0x90a44cc1e11131 0x288c3324beb818a 0x22ca511c6010cae)) (q (w 0x13b43954bf386fa 0x2b5a601c7270e46 0x442d5879f09da 0x300e6018007001a) (w 0x125c02ac0550331 0x34008812e980b 0x190a603c447000e 0x440944c0983f2)))) (q (q (q (w 0x30360a2800d1817 0x140a607c1c904e1 0x10543834c118766 0x73c1724c138c36) (w 0x15941e64c1584de 0x10545c94c178ad6 0x306e2088b929833 0x25da60ec41713bd)) (q (w 0x2e4a2b5c56b0abe 0x7e414c49778546 0x3dc14c4c1f8562 0x30861f28a3c81ef) (w 0x2fca611cb73086d 0x7c5e74c25838e 0xcbc1968534979f 0xa6404a8242984f))) (q (q (w 0x59c5e94c298402 0x30b606582429857 0x90c122814d1811 0x30c64108938985f) (w 0x30ce29785370a69 0x238261ac26f08de 0x11c5de4c3781a2 0x1ec40181b514ba)) (q (w 0x11044f48151123e 0x158e2b18a60977b 0x14bc5af826b180d 0x96c1328c0694c3) (w 0x31c06685dc96bf 0x30ee03d88aa9873 0x17cc00680110bb9 0x16b261ec5f3000e)))))) (q (q (q (q (q (w 0x1c6c008800d000e 0x44003812a987f 0x34003862c9883 0xa12621c6e30022) (w 0x1143244285808a 0x3441ff4c458172 0x1dde0228776988f 0x2792624c2410b41)) (q (w 0x31241158c4b88ce 0x7740a28129180e 0x190c008800d000e 0x1fbc58c844d09f2) (w 0x24b617281dd125a 0x7d4474c04511d1 0x312452489889893 0xabc576829b187e))) (q (q (w 0x4a429c8ad70256 0x2ac4008800d000e 0xadc15d81450a2a 0x9040dd4a49925a) (w 0x4400381291492 0x1454558800d0c86 0x24b415b82bb028a 0x14bc2aa8a0a9493)) (q (w 0x1556524892d08e6 0x199a278c4f10a5d 0x1312496c04505a6 0x284c0d84a0b85c6) (w 0x1c09581291312 0x12440088145001a 0x1554137826b0896 0x66c4f24a1388ce)))) (q (q (q (w 0x301c2338a131493 0x9bc130826b0922 0x66c6254a138aaa 0x9bc603826115db) (w 0x2b92624c55504d6 0x31244c481d7179a 0x15562aa826f04d6 0x2e52624c07b0729)) (q (w 0x60c02a4c4d87ca 0x60e02e86e880ab 0x8c60fa850f0461 0x284c2aa81dd16a9) (w 0x284e2bc856c8aab 0x2fd4627c25713c9 0x15e448a4bf58882 0xd7434885e318a3))) (q (q (w 0x315622089e498a7 0x440038c510c69 0x97c12b8c3d001a 0x31461ae8bf518aa) (w 0x169431a84130c61 0x313c0068011000e 0x1c31a4c558882 0x2e7a62bc00d0022)) (q (w 0x1c61e863507da 0x313c1ae800d0022 0x31445fa8c55023a 0x1eae22087ab0882) (w 0x2fd6022850f045d 0x30f639d869b0d02 0x30f2117c045045d 0x313e1ae8249173e))))) (q (q (q (q (w 0x1784628c507045d 0x30f41f685e30bf2 0x30f60a38249189e 0xc00f81810365) (w 0x1c546288674989f 0x9a461e86910e26 0x2d445da8ae5028e 0x112c12487ab1776)) (q (w 0x124417184c906e6 0x14e429d85551416 0x282e2a884c48f57 0x525ddc5071425) (w 0x1c3462b4c3d801a 0x1eac50582e498a3 0x31142208a489417 0x4456b4a4986ba))) (q (q (w 0x14e429d8a4895af 0x292650581d703c2 0x34458588350de1 0x67c0a38245015e) (w 0x195c02281710232 0x1bfc348870f1072 0x14ec524835d0e26 0x75c0dc87ab0a72)) (q (w 0x1f2c1204a499416 0x129c022828703e6 0x2eec30d4c5582e2 0xd7462a80ef0c3a) (w 0x2eee4f284a7008a 0x104c08c89150be9 0x2eec39886170af2 0x6e429c84410aaa)))) (q (q (q (w 0x29241ae8c4503c2 0x45450581d70a76 0x46462947ab8f56 0x15543d5869b168e) (w 0x284a3d5c1150a76 0x1c242538507008a 0x1eac38187070d1e 0xd7462285390aaa)) (q (w 0x282c0eb853b1492 0x24561ae856c8f57 0x2b32505c38f0991 0xa7c5c94a49808a) (w 0x1141414acd8e1e 0x5660ac833a8507 0xcee3cd84f90ff9 0x23425ddc0c717c5))) (q (q (w 0x16442d748d18736 0x49e1098127088a 0x84e28785110df1 0x111622684490a59) (w 0x164601f80351589 0x16be45787430d5d 0x1d0e39985b10d59 0x2b1625484a70dc9)) (q (w 0x217a629c48702d1 0x4fc4634c558656 0x257e2c0895e918f 0x315e0e581d10c5d) (w 0x288262cc4110ddd 0x54c4a34c5b899a 0x1e240a88c2a98bb 0x116431f8bd29857))))))) (q (q (q (q (q (q (w 0x31861248a1a98bf 0x247a524c49f1491 0x146416c4c639576 0x98c50445198a8e) (w 0x319620b886a9413 0x2e3a633c0f90f1d 0x6e42d84c698372 0x2d960a58b6498d7)) (q (w 0x15d4636c04505b1 0x63c57d4c6f853e 0x1bdc3fc8c7196aa 0x74c0e6862e98e7) (w 0x31de022856c98eb 0x245263cc5ff0ddd 0x3a43f24c7b808a 0x264c37b4c7d815e))) (q (q (w 0x3206074828298ff 0x31fa641c25118dd 0xd7437884111726 0xa7c0228c6f0f6a) (w 0x1a3437a86ef0d4a 0xd7447786f098ff 0x1b7425286f4990b 0x322624f86f4990f)) (q (w 0xa843778c190de9 0x1bdc346811d0c1e 0x2e7a60ccc7f03ae 0x1bc41ae86fb16e6) (w 0x13d413585309917 0x161464583dd191b 0x30641ae86f1070a 0x72431781d50b92)))) (q (q (q (w 0x31fc0eb86f7039e 0x25562b889549833 0x75c645cc890ded 0x15c448a4c8f98fe) (w 0x324e46e82829923 0x1bdc64ac0451921 0x30641098c7f03ae 0x3066647868d0ce2)) (q (w 0x1fbc26287f904f1 0x1bdc317818b031e 0x114c02388d6991f 0x323c09f8afb0302) (w 0x1ec0d981b50296 0x1bdc37a84a50dba 0x31fc2a08c890232 0x1146424c899832))) (q (q (w 0x158c36e4c858d1a 0xe145e4456380f6 0x1bd42b181b318e6 0x183c3ba84170dde) (w 0x32141ae86f10b92 0x1a342a0811b022a 0x158e6448c1918fe 0x2f261fd897d0615)) (q (w 0x306610c82170fdd 0x26de3788581136d 0x227e2c08045113d 0x1bc4639c58105b5) (w 0x15fc16e4c7f808a 0x26c62c089b0990b 0x21e2644c5810de1 0x93c6448c8f808a))))) (q (q (q (q (w 0x14e437e4c978bda 0x51c1174c998ac6 0x321c03d81b5045f 0x93c64c86f90426) (w 0x1a940888c970bda 0x84c63d868d0ce2 0x1a9464486711932 0x1144244c878d1a)) (q (w 0x1be40fa8c929093 0xa743388c991913 0x1a943468c870c1e 0x324e4a48b72990f) (w 0x31b2644c5391911 0x127c5094c6d853a 0x2acc1b64a138dea 0x284c37d4ab38e92))) (q (q (w 0x1bdc02286f106ba 0x128425b4a1383ae 0x321c509868c992f 0x8bc37c4a138eea) (w 0x88c2ab8539176a 0x1a3415b82e50efe 0xa6c15e8c88845f 0x158c37e8c870d1a)) (q (w 0x2d4413c477f8ce2 0x8bc3bf82e50232 0x321c2b186fd0ce2 0x308a117ca130eea) (w 0x1bc42bc877f8232 0x102c37d8c8706ba 0x11bc278422f845e 0x15b42aa8c8a9427)))) (q (q (q (w 0x1bdc109857d008a 0xd7437885390aaa 0x1bf4643822f0ce2 0x2e3a117c68d0ac6) (w 0x31644bd45638382 0x258a62cc4a30dee 0x8b41404c8786e6 0x1144da422d833e)) (q (w 0x322614f8575136b 0x2bec29a83b91205 0x1af437b87f91632 0x322e25386f49207) (w 0x10fc0b44c998ca6 0x8b6022822c82d3 0x1143ba8c990ad9 0x1a343528575045e))) (q (q (w 0x194a64cc35d0dfa 0x254c37e4c5998b2 0xa7c1164953808a 0xe4c5e48272845b) (w 0x2bec2648353027e 0x1fe42e48b5511e2 0x7040df89030dee 0x1bd40b8822d0372)) (q (w 0x326462c89530426 0x1af4379835d0de2 0x8bc32986710d1a 0xc2a4a9c6a50dfa) (w 0x2f26263882f06aa 0xa060fa80450501 0x15b262cc2130ad9 0x194c64cc0451916)))))) (q (q (q (q (q (w 0x45446e4c9b845e 0x1bd246ec9530d1a 0x237408a860f0b72 0x1bf411786530d1a) (w 0x1145c448dd92a6 0x2e2629c88dc92a7 0x221264ec48f0615 0x84c64c4c9f89ee)) (q (w 0x194c338868d1712 0x1bc42c0835d045e 0x326c3464c998d4a 0x1bec2bc877506ba) (w 0x2e2462c4c9b8de2 0xd74338868d008a 0x15f411786530946 0x237464d85550dee))) (q (q (w 0x2f22117c6f11932 0x110422e48dd876e 0x2e2614d884888bb 0x17b408888430c1d) (w 0xa7c378804512a2 0x254637e86fb0d1a 0x1be437784111721 0x316628c856c9793)) (q (w 0x2f8c0378c81021d 0x7cc346829f0d7a 0x320611780bd0486 0x322c377841118b1) (w 0x1144c78c810ca6 0x1bc42c0835d045e 0x92434686fd053e 0x1bec4a882550bda)))) (q (q (q (w 0xa7c37886fb1792 0x18ba2f6c68d0dfa 0x144a4a8c25b04ca 0x124c4f642f985f2) (w 0x2d82249c4c70992 0x124e24983918722 0xa7c37885811369 0x1e5a4dac68d0dfa)) (q (w 0xa7c4db49ed8b02 0x240a4dbc68d0dfa 0xa7c63f4903936a 0x31525b0c68d0dfa) (w 0x2d840dc8bc982a2 0x194c11786bd136a 0x240c4db86a4936b 0x160455686a50bda))) (q (q (w 0x1a3437e829f0de2 0x1a322f6c6a5136a 0x1be2481c5810f2e 0x14e45de49b591da) (w 0x26de37b85ed045e 0x2ab62c08c8f0d19 0x11025b0c5070df1 0x5445e98c558a72)) (q (w 0x12b42f6822f16a2 0x161262cc653136e 0x315c2e482dd0a3a 0x30ac2208bed18ee) (w 0x11435e8bc90372 0x1bec25685810d1a 0x316411786f5093e 0x26dc378835d0d4a))))) (q (q (q (q (w 0xe144af451d8ca6 0x247c2ab806d0b92 0x11043c48abb0a4e 0x6c45da818b0a72) (w 0x25440a88aad036a 0x17224a8c22f0492 0x163462b83dd0b0a 0x224403495f97da)) (q (w 0x9419081f1150e 0x250c4ca8461027e 0x9044af84411442 0x25440a888e11792) (w 0x194c4db84ad0a3a 0x1bc41ae822f0d7a 0x250228ec5ed0d4a 0x14e44da494182d6))) (q (q (w 0x1bc42c0835d008a 0x254634684a70df6 0x131422c848502d1 0x13220b4c46b029a) (w 0x1bd21c9c4690726 0x14742f686a512a2 0x12440b4862e92a3 0x1a343cb81b916aa)) (q (w 0x1bd4117846713ee 0x251464f8b6a82d3 0x18bc2488963139e 0x14e4220894308ae) (w 0x27dc0b4829d0c1e 0x1a3435e86f308ce 0x5a611786f10b02 0x227a481c1c11205)))) (q (q (q (w 0x27b244fc68d0382 0xdb436e495f8382 0x242c1a9834d00b6 0x155c242849b09de) (w 0x13e4231846d083a 0x11044a1862f13ee 0x240c14e860f0a72 0x1bd40b886bd0de6)) (q (w 0x8bc0b486f7113e 0x116224dc68d0de2 0x128c34680450f96 0x13be0b486f70382) (w 0x2dac29387cb1441 0x11435e84ef08da 0x1bdc0e084a3045e 0x1a3429c813f02d2))) (q (q (w 0x67c0a38ab489df 0x14e422084ef090a 0x126c4af829d0c1e 0x128c0e086f502e2) (w 0x14744a881690dee 0x1bc42c0868d008a 0x9020b4c5ed0d4a 0xa1210cc219043e)) (q (w 0x524510449b853e 0x68c0a38a2089df 0x149e02e8b9c8a3b 0x17b639784a50dd1) (w 0x180a44fcacf0d69 0xdec3f8490384a2 0x1fc621b83e30dd6 0x242e284850d0e75)))))))) (q (q (q (q (q (q (q (w 0x254639f84110e11 0x282a4afc5ff0ce5 0x129c5d049b588d6 0x134e27684d2936f) (w 0x27b617482ed0799 0x2252556c0791455 0xe40824ab580e6 0x2fb6151860c959f)) (q (w 0x30ae0cb819116a9 0x6da62bc4110d4d 0x127c3824c5980f2 0x251e220894698ff) (w 0x1fc421b83e30bad 0x129424f86e68fe3 0x18745d9877a9903 0x1cfc5d8877a991f))) (q (q (w 0x1dee3f88c8f082e 0xb23f8c4670cf9 0xde42e94335866a 0x2512597cb2f0b8e) (w 0x111c18184490d8e 0x323e2b887108d8f 0x10ec208837b0dbd 0xcc41ff4c99886e)) (q (w 0x326e298852f076e 0xe3c23981e30991 0x5d40e581b29943 0x21ec51b85e09947) (w 0x21ec12985e4946f 0x21ee25285f484a7 0x119c29a4ca58bd6 0x179416685de994f)))) (q (q (q (w 0x5140068c409953 0x27960af89e49883 0x32ae30b84131745 0x1d92656c30d122d) (w 0x1c8c56b476584a2 0x24c60e0893095af 0x255a657cb2f0875 0x6fc29349578816)) (q (w 0x32c6422870e8a4f 0x32ce25484a30dcd 0x90219fc047067d 0x32d6003800d0252) (w 0x32de351805d0b81 0x32e635482cd0cad 0x32ee39c84110e09 0x32f62ec84110b95))) (q (q (w 0x1ce265fc3510729 0x1a92660c6190546 0x186a661c6f10b02 0x3bc3064cc58a1a) (w 0x5345104cc78dbe 0x180c285861c9993 0xbdc17884569997 0x1c1c209861a999b)) (q (w 0x33461f185fe999f 0x1cc438183e31955 0x1c0088c3c9957 0x334e2ff8682987b) (w 0x1cc265ac6431969 0x141c374487f90fe 0x1d962bd876499ab 0x4c24dac1e31369))))) (q (q (q (q (w 0xce430b41318422 0x2d8437d42118c1a 0x121c373490b9216 0x240c30e4b618dca) (w 0x19bc12886ea9207 0x6ec1288bf699af 0x336e20989de99b3 0xb6a662ccc50c1d)) (q (w 0x442cf4cdd859a 0x2bea66fc00d000e 0x1c0a670c4c5032e 0x2c62671c7330822) (w 0x1f2c1224ce589ea 0x32d65ee8cb499cf 0x1a9a674c4f50a5d 0x123c4b14ceb972a))) (q (q (w 0x33be0cb84c499db 0x1672678c1891881 0x1c00680110a1e 0x21541724cf38376) (w 0x1cb42aa873090ab 0x7746034cf58e66 0x1a6c0b8873099ef 0x1c24285867299f3)) (q (w 0xaec15b8bf699f7 0x1874538870899fb 0x33fe34d87310e7e 0x34062be85730e71) (w 0x340e34b81710e59 0x3416341850b0e7d 0x912683cb771165 0x51465a4d09817a)))) (q (q (q (w 0x4ec09f81ea996b 0x34361bc88b29a17 0x1a6a687c83b1725 0x1baa688c6670a16) (w 0x32ac37a4d138a12 0x34560ee82e49957 0x337a56fc01115bd 0xfb43754cdf8e3e)) (q (w 0x1c0456f4d178bd6 0x34661f6869a95bf 0xdec2eb83ed0b69 0x346e21b84391a2e) (w 0x1cfa61ec5cf1879 0x178a68ec5fd07da 0x105c30e4d199a32 0x183420b86ec9a3f))) (q (q (w 0x10dc2088bb09a43 0x105c30c4d238876 0x161465d4d258e72 0x347265dc437197a) (w 0x1bf2693cd1b0822 0x1cfa694c5fd07ca 0x349c6914d1f9a3e 0x32ae2538caa9a47)) (q (w 0x308a693c83b1721 0x22cc61f4d2b9076 0x344e68986dc9a5b 0x34be38485090ddd) (w 0x2b5a5b0cb610dd9 0x142439b4d31972e 0x8645104d338dee 0x315e62b86b49a6b)))))) (q (q (q (q (q (w 0x190a69bc4fb07fd 0xe144594d399562 0xe140e188b29a77 0x1c2c5a18c989a7b) (w 0x326668d8d23197a 0x1364272897112d9 0x14bc22884e892e3 0xf5429284569a7f)) (q (w 0xf4422989388a4b 0x2db469f84d70a4a 0x1182292c9710486 0xf6a69fc23d07a2) (w 0x34fc1228d4188a6 0x138c26d896d0a5e 0xb92292c9710a4a 0x13a24b8c1dd19de))) (q (q (w 0xc3c1ec4cef8772 0x350e1a8841e9a7f 0x2ae418984e10eb1 0x4ba189c0ad0632) (w 0x2fda6a2c0cb01a6 0x175a698c6451a62 0x2fa46184d478a0e 0xdec2ea4d4984c2)) (q (w 0x2dcc63c4d4b8dd2 0x2ae469f4c798dfa 0x5c43994d3f8632 0x27143ac4d4d8d3a) (w 0xc3e18c8ab9061e 0x27164f381551705 0x31e2664c13b1991 0xef263cc4411a7e)))) (q (q (q (w 0x784172813b029a 0x58c1de4d3f84ba 0x354628387369a9f 0x270a66accd50dd5) (w 0x354e18c88b90766 0x34526aac31907b1 0x1c6054d158576 0x1eaa605c00d028a)) (q (w 0x2edc10e8557097a 0xc9c2004d57856e 0x1d7a6acc3d707b6 0xc6445a8d5b85e6) (w 0x137c40083a69abb 0x2d1c3474801813e 0x223c24585009abf 0x358613085248917))) (q (q (w 0x7846b1c46b15f5 0xf444724d658272 0x5c43e548e5804a 0x356e6ad83708f97) (w 0x119c49c80e11a91 0x35a6476873c9acf 0x278a6b5c4671271 0x1c1a6b6cd0b044a)) (q (w 0x59c22c4d6f8826 0xed40734d71829a 0x267c27983fe9ae7 0x35866b58b191ac2) (w 0x139432183091ab1 0x35d6068824303fa 0x9144b884e51a81 0x35d60688d750486))))) (q (q (q (q (w 0x35d46bbc1151a55 0x10f26bacd611aca 0x30c4ae443d87ca 0xffa6bcc20d0016) (w 0x35246bdc3b907a2 0x119c58c841b133e 0x14fa6bec4411ad6 0x105c5d94d759aea)) (q (w 0xf9437b4bb39762 0xe1430c4d7f8bee 0xdbc5974d818b6e 0x2e1437a4d8386e6) (w 0x114c6c184389b0b 0x136c12182410216 0x32ec1ee8b0b0a62 0x4546ba85251076))) (q (q (w 0x34ac068831289b7 0x90c27283d68a4b 0x32bc1ee8b7301a2 0x4546ba84db0a4a) (w 0x178c1f2868c89b7 0x10ec48d8d809617 0x176c1f2860e995f 0x35244008d408bb7)) (q (w 0x20060688243048a 0x13ac2ed88871615 0x28441ee8d290a62 0x45441d84db1002) (w 0x30c46b6852e89b7 0x1ce41c28b9e9003 0x221e65785d90e7e 0x3441ec83191a35)))) (q (q (q (w 0x34745a08b73082e 0x45426d888707ba 0x217a26dc11b1aea 0x136a443cb6f02aa) (w 0x9846bb44db8232 0x32be26d8a1184be 0x11546774cbb81a2 0x272c12383db1ab2)) (q (w 0x34ac3e882050746 0x136c08a826104be 0x1c445049cb9976 0x9845e68c9919df) (w 0x32ec26d82e304be 0x32624e5ccaf1396 0x97c08a82610a4a 0x139a292c9cb09b6))) (q (q (w 0x3264002800300ee 0x98412f8525019a 0x14fc08d811509b6 0x283c04e896489b7) (w 0xf5c1e089e9138a 0x206409a44e781a2 0x35f2292c0c70476 0x20d431849c584c2)) (q (w 0x31c057859d0aba 0x175c02e86ea9397 0x60e0c185d4995f 0x308a65dc0fb1239) (w 0x20ec29e8119138a 0x3562611c11509b6 0x30bc1008309074e 0x326268ec9eb0486))))))) (q (q (q (q (q (q (w 0x10dc1ee83d90632 0x45441d8c2301a2 0x136c29e8119138a 0x168e0b685a29847) (w 0x16ba167c0d1059d 0x2f461c45af8336 0x34ae08c87dc9873 0x2ffa143c045050d)) (q (w 0xf0432c4bff801e 0x26ae21789aa8cb3 0x211a5f4c25b17d1 0x4ec61a48478a12) (w 0x25562138954986b 0x27e23a5c2cd0e95 0x87c5e349f98606 0x16a622185a8978f))) (q (q (w 0x8b23b9c50b0ee5 0x12a4498422d8ac2 0x149e25485269263 0x14923b2c2d30ec9) (w 0x15e42904525819a 0x35d625481a09a83 0x147a16bc2cd05ad 0xb2c4444d778ade)) (q (w 0x124e0a084929113 0x2172213c4271069 0x9846184835894e 0x14662ac851890bb) (w 0x2ffa214c4290ef5 0x114118477b8026 0x10be2178a748463 0x23424fcc32d13f1)))) (q (q (q (w 0x15fc49848d18a22 0x26c602289b09263 0x23722bdc57b1111 0x77c2494889979a) (w 0x14662b285188927 0x308a46ecd671389 0xc045a549c58236 0x1ea41f289ca94eb)) (q (w 0x2c1a4e5c0cd1872 0x20ec3bf4b07819a 0x121c2e8477f822a 0x35fc25c84b5070a) (w 0x46408d84371a52 0x20ec0cd89c51066 0xaa40064b4b822a 0x2d2c0dc827113c6))) (q (q (w 0x464588810b1396 0x200423184411286 0x271426d853d0efe 0x2432138c19b0236) (w 0x140c5be8305107a 0xf746bf896d13be 0x9140fc8453086e 0x1dfc40082710486)) (q (w 0x271429e81190236 0x45426d883b0336 0x41c14a824284e3 0x9c650884db04e2) (w 0x2f3c09480711931 0x46c1e0877b0efa 0x90c10082450232 0x3443f0450381a2))))) (q (q (q (q (w 0x90c10085030eff 0xd0a281c0d1048a 0x804281880108a6 0x46c0688243048a) (w 0xfc0cc8d308a07 0x125c4cc8b83006a 0x3441e084050686 0x31e403e47e18efa)) (q (w 0xf040cd80050016 0x974068877d0fc2 0x20cc130808104ae 0x301469847e18336) (w 0x1dfc20282470522 0x20cc3f080fb01f2 0x46c08a80d10336 0xb8c12b825d0232))) (q (q (w 0x140c16f82610102 0x9c44e284db0336 0x26cc0108a8884e3 0x136c29e82708a07) (w 0x172c20985b684e3 0x136e21b87670b0a 0x9c23f0c18f1881 0x31dc6af49c58a76)) (q (w 0x242c4e28cab086e 0x272e08c8b73022a 0x136a508c491098d 0x332226dc11b022a) (w 0x155426d4a8984c2 0x36125a5c2711396 0x2d2c58580451162 0x32d415d82e50372)))) (q (q (q (w 0x9844158a21028e 0x2a242aa88330232 0x66c13889c51396 0xadc6858bb69163) (w 0x66c08d88b1138b 0x14e413889cb0aaa 0x2b44ae48b184e2 0x834005809b013e)) (q (w 0xe643148b4292bb 0xf745a08d1907ae 0x46408a80d109b6 0x136e13888b10a76) (w 0x33bc0568b3b09cd 0x2841ec49cb81a2 0x32d46ab8453080a 0x90c68a824517ba))) (q (q (w 0x34fc08c811501a2 0x2863d584490a72 0x114c1ec8b3b07b5 0x28412b895d048e) (w 0x14e43d589e91536 0x9c40cd84db0a76 0x22c41e0877b01a2 0x2572050c1190236)) (q (w 0x1dec29d820d000a 0x34413082430782 0x14e408d8555138a 0x22c4138819b0142) (w 0x9c6243870e8143 0x10160cd87411a0d 0x1bfc41d839b08f5 0x1c4c27686f10e1e)))))) (q (q (q (q (q (w 0x28408a84db8e2e 0x22c605087c10e2a 0x20e44aecc770d21 0x1f040cd88b10a7a) (w 0x14ec4ae48b18142 0x2a6e38884a31513 0x1f040cd88391511 0x2fca458c0a11162)) (q (w 0x1d0455741c38386 0x23743888801090e 0x66c41c871704c2 0x22c408d80a10e1e) (w 0x20042aa8a9a9003 0x2572400c0a11162 0x28440088370a7a 0xa8468787109003))) (q (q (w 0x45408c86131ac2 0x98429e86910e1e 0x143438985390e2e 0x22c405086f11002) (w 0x22c625181a29003 0x237634784150c09 0x1c5a4aec04511d9 0x2a2638a87131a4e)) (q (w 0x2a6e15582a917ed 0x2cee09d816710b9 0x340088129123d 0x253a5a0c145000e) (w 0x42c0d74b4b839e 0x9041228289035f 0x4ec4a781491442 0x9744008b4b05ca)))) (q (q (q (w 0xb1608a82c48513 0x2f4a5a5c2010259 0x2ffe2208bdd82a2 0xa26400894f0512) (w 0x1a3634683e30d21 0x262210cc2190779 0xef662282a90556 0x136a4c4cb970e25)) (q (w 0x5d457244db886e 0x5440eb82570362 0x2e5e39386630fde 0x2e5c08a883b09b5) (w 0x4645b988991216 0x247a26dc2891002 0x2aec263846106d2 0x2f34572818f0882))) (q (q (w 0x75c12b81b1036a 0x136c62287ef02a2 0x136e14488011132 0x288e3308a230171) (w 0x209c0d8810b047d 0xb7c5e689110292 0x288c331423f85c2 0xa6c1448801047e)) (q (w 0x86211fc4db055a 0x200411f8c4502a2 0x90210cc4db05be 0x2f7411fc15109c6) (w 0x14f462282e3039e 0x91a144c8010432 0x2f7427182ad8a4a 0xcac5e4818104ba))))) (q (q (q (q (w 0xa240a888190362 0x864400853d188a 0x2c1c5ea8b088513 0x2064195818109b7) (w 0x31140eb81510362 0x86414488010a7a 0xa263a087108433 0x1bc32c48018236)) (q (w 0x8041228be3029e 0x1dec06882cf0102 0x25542df4a238782 0x2e5e0d4836c92ab) (w 0xa8438284150a8d 0x13be09d84ee8a8f 0x2f5615c81c905c9 0x1c344438cef0809))) (q (q (w 0xb3c08d82010e1e 0x2841e080d10ef6 0x30164768712880b 0x8642028c238142) (w 0x1c5a202c94f1066 0x1014618c6650142 0x2840408988880b 0x31de04080b89313)) (q (w 0x31dc04089891ad1 0x10164198219080a 0x101432f80a10e21 0x9746b88bc8880b) (w 0x10140a88bdd1032 0xa8454444058882 0x28438b86130d22 0x2a262028989988a)))) (q (q (q (w 0x2a2263bc25d1991 0x10162028c7717fe 0x1c4438783131a0d 0x284068811b1002) (w 0x864202853d188a 0x14f462280a10e2e 0x73c5e94313880a 0x20641208bc909c6)) (q (w 0x3514123480182a2 0xb8c5ee832b09c6 0xc4c0a8880104ba 0xc4e08a8219080a) (w 0x2f22202cd070e1d 0x3512544c25d039e 0x200412382e30656 0x28438a480189c6))) (q (q (w 0x32ae1898c798cc6 0xc4c36b8a8917fd 0x2a245e988011956 0xc4c36b8cab02a2) (w 0x46468e43138432 0x308c400c08101a2 0x28441c82190626 0xc4c10c88010172)) (q (w 0x86663c81151312 0x184c3878a710dfd 0x28408a86911862 0x6e43bb4801988a) (w 0x86429e88009313 0x200612e84ee8433 0x2b940ba84db0a7d 0xcac5448bc904ae))))))))) (q (q (q (q (q (q (q (q (w 0x2f340a881b11032 0x866189821903ae 0x3142189cb4d0361 0x136e3178bf707c6) (w 0x1cdc37b83e30e21 0x1a36346869a94e3 0x10ba5a6c4130e11 0x14ec10c4bff81de)) (q (w 0x11460287149847 0x301662280a10d22 0x3012618c05d1ae9 0x8644198c230a72) (w 0x11044008bdc980b 0x86460285390a76 0x20e44ae8714980b 0x28429c87130d22))) (q (q (w 0x257610c853b188a 0x91c04f8a751ab1 0x2141b483210196 0x2844010813504be) (w 0x118419581b51442 0x5445398ae51032 0x1124234895d03ae 0x14ec3d58d3f0882)) (q (w 0x86610c8c050a72 0x30b24aec3590bbd 0x5d46204c058402 0x8040fc8ada9847) (w 0x31e60a882411792 0x32ae123809f13cd 0x181a687c5ff0d1d 0x2a445474d1d95d6)))) (q (q (q (w 0x34c603481229a4f 0x169269fc06b021d 0x169607d80f901ea 0x7042b6851b1691) (w 0xf8c1eb81689693 0x32c4fd4d5787ba 0x10ec25882dc9ab3 0x1bc3be44b18ada)) (q (w 0x3e407d85aa8adb 0x1661c380589ac3 0x293a4d2c0471349 0x1f343be4a4f80c2) (w 0x104414f85189acf 0x35f62ff869c9ad3 0x24f26c0c10b17cd 0x22141b5493d813e))) (q (q (w 0xb643ab82829b0f 0x362612a874a8eaf 0x6d40db81651845 0x2a2e0028a8a9847) (w 0x349a281c0050a05 0x1ecc0064d2780f6 0x2a408247b397e2 0xbc4179836a9b17)) (q (w 0xbd417883d486d7 0x91c05e827c9b1b 0x4cc094812d16de 0x26c3be4b6f826e) (w 0x112422584c29b1f 0xd542a789789b23 0x29f40978aa686ab 0x91a6c9c319141e))))) (q (q (q (q (w 0xf5c1ec84e508a6 0x33264a08cc889cb 0xd2e3d0834b11ed 0x1a0c2de88a30ccd) (w 0x280e0648a0291ef 0x27ca4d6c9ad0cc1 0x25dc34e4d9588ce 0x365e30286950d2e)) (q (w 0x11646ccc15f11e1 0x2fd26cdcc4b08ce 0x11041874d9d828e 0x3e407d859e9b3f) (w 0x368e0b882849b43 0x43a6d2c0711169 0x142c33d4da780ee 0x261e1ae89869b53))) (q (q (w 0x1cb2129c2530cd1 0x35d26d5cc810942 0x2ed42634dad82e2 0x8400e83d89b5f) (w 0x36ce51b82d89b63 0x36d62b785710e6d 0x172c38288a30d4d 0x179451f86a89b6f)) (q (w 0xa7c6d94a3f8d66 0x28fe3cd8045147e 0x2402272c0d109c9 0x28fc37f86a71686) (w 0x1ab2272c53909ca 0x139251fc70f0f7a 0x102c6c888fd1322 0x14e421181150222)))) (q (q (q (w 0x139453a8d4289cb 0x139629c84230226 0xd7419c89bf1355 0x1c5c2058bb111fb) (w 0x44c38586ed0e66 0x139629c842309ca 0x1e6c351829f11b1 0x264645185cc91b3)) (q (w 0x23f24dfc6a90e22 0x28fa4dfc9bf165e 0x1ab439685d1038e 0x23640898db7137e) (w 0x1aa4566871091b3 0x28fe1bc88fc937f 0x1394211840b11b1 0x28fc39c48d98a72))) (q (q (w 0x1c5c39986ed0e16 0x139429c840b11b2 0x14e408a842289cb 0x23f2272c4e511b3) (w 0x44c2df48fd86f6 0x1a3c211840b11fa 0x139434886950d16 0x2222211c53d0a72)) (q (w 0x1c5c354835118d2 0x14e421183b7083e 0x102c4df871689cb 0x2562272c4e50a72) (w 0x2364272488986ba 0xd74471895689cb 0x139629c84e50846 0x1cc2471c35d086d)))))) (q (q (q (q (q (w 0x236427248fd9b52 0x255e0678a8689cb 0xf7420584370d21 0x1a7434285750846) (w 0xd7429e853909ca 0xbec20f442391b2 0xbf629c842305fa 0x2c5a20fc1710a4d)) (q (w 0x13d44a4442386ba 0x139608985c0886f 0x149e35184a50d59 0x15d638184a50dbd) (w 0x23ba1a8c3510ed9 0x11cc4fe476d86ba 0x1d561ae875491b3 0x23be6408dab0dc9))) (q (q (w 0x2faa104c0970411 0xd7421c495984ce 0x9c613887108873 0x1c3a4dfcbff0c25) (w 0x249a4fec6e1094a 0x26fc370492785fe 0x1aba4dfc70f0dfe 0x2af251fc57d0b02)) (q (w 0x15e43754acd82e2 0x15e45fb4b178dc2 0x15e43874b4398a2 0x9fc622817110fe) (w 0x15e437f4beb86ba 0x9444c24c818e12 0x1da63b486ae9a87 0x1bb26c8cd970d09)))) (q (q (q (w 0xb345214bed97da 0x121c2b885429487 0x358e09c8d629b2f 0x19a64cc35d1931) (w 0x108c2e0406782a6 0xd742014da98d46 0x1b842b986ec8807 0xc7c0a984609b57)) (q (w 0x36de13887169b67 0x1ad2686c1c11a19 0x47413c4db99726 0x36ee0bd812a823b) (w 0x323e6808c8f0e2d 0x43a658ccb10dfd 0x15e43484d019a62 0x36f64bf82429a63))) (q (q (w 0x1cea453c8a70dd5 0x1a026dfc50b0a1e 0x37066df867f0a0e 0x370e37584a50e61) (w 0x371637684a50e65 0x91c54080cb0255 0xf161ae83c49503 0x161221dc35d0875)) (q (w 0xd74203458586ba 0x10ce1ae8432880f 0xf321e5c35d0795 0xd741e443cd86ba) (w 0xf1e1ae83c68793 0xd8a1b0c35d06c1 0xd741af436386ba 0xd961ae836486bf))))) (q (q (q (q (w 0x5a4bac35d12e9 0xd74476401786ba 0x25ee1ae897a91db 0x276a4b4c35d12d1) (w 0xd744c949db86ba 0x2e61ae80b89327 0x28d200cc35d0031 0xd745324a3586ba)) (q (w 0x266e1ae899a94cb 0x2e825cfc35d173d 0xd746224ba186ba 0x29261ae8a48988b) (w 0x26da4a9c35d12a5 0xd744f649b786ba 0x346e1ae8d1a93db 0x282691c35d1a45))) (q (q (w 0xd7448740a186ba 0x246e1ae891a921f 0x11ea1dec35d0779 0xd7410c447b86ba) (w 0x12c61ae84b08433 0x1cf21aec35d1691 0x15f42b987350aaa 0x10d623984349693)) (q (w 0x10d24c0c26b1301 0x4ec239826f1042 0x1ddc34c48218aaa 0x37262ac83c89b8f) (w 0x13a26e5c1fd1a71 0x10544444dbd9b7a 0x3bc1424dcd8672 0x37260598dc89b9f)))) (q (q (q (w 0x3746137826b15c9 0x374e2af855b0341 0x281a6eac53b0df9 0x27040eb84c90f06) (w 0x119c2208c4b1672 0x84c6df822b1042 0x140e00e85029673 0xc64545801d14b5)) (q (w 0x2a526ebc0030426 0xfbc3ae844114ae 0x84c18c8dbf0e46 0x6ca3aecdd70456) (w 0x156425c8dd98372 0x2a5402080470ac2 0x1cd422087d508c6 0xdcc6df8d531292))) (q (q (w 0x375c3698d93121a 0xc643ae89c3060a 0x1eca3aec22b0426 0x1d746d249819302) (w 0x36c46c94d538426 0x375e2c285d49b4b 0x1c4c6c383890e6a 0x1c8c1ee83ef13de)) (q (w 0x1e8418c8dbf0da6 0x36921c4c2130eba 0x1d7445a83891aa6 0xd8a1c4c2130da6) (w 0x35bc21c475d861a 0x45c2ea871306f6 0x1ba42ac81110c36 0xdec1b14d538712))))))) (q (q (q (q (q (q (w 0x329c1118c109b0f 0x10443834da59292 0x37762208c4a9bb7 0xc2c24a8b55039a) (w 0x252427c84f719e6 0x8ac6df86d30e46 0x377e2ac843a99e7 0x37862b2855905b9)) (q (w 0x9ca6f1c7870d31 0x44c2ea4de58446 0x210c16e861b038e 0x17e42b28559049e) (w 0x15643a74de79aa6 0x1044211474f8aca 0x186c66d86e89bd3 0x1c1c3898389022a))) (q (q (w 0x14ec089880a9bd7 0x156416c8de70e7a 0x1d3c2ea824f0aca 0x354c2fc8deb0d62) (w 0x1d3c59c87348e9f 0x1a46518afa9673 0x312c21185d503b2 0x10444bd86990882)) (q (w 0x119c1c486e90ab2 0x8ac6df874f0e6a 0x1c1c39e8b390d62 0x24142478c869947) (w 0x321e2ac83dd13de 0x328c22089c919e6 0xe2437486d30e46 0x84c6df874f0e6a)))) (q (q (q (w 0x1104643893e9947 0xe2437486d30e46 0x84c6df874f0e6a 0x366459943899946) (w 0x376c4bd4c8788ce 0xe2439e8c870d32 0x1b4c59c86b11946 0x1c4c3a787351b7e)) (q (w 0x1d3e19c83608713 0x2ce612d8b7f0a61 0x19c651c441123d 0x2e3c39e4cf38396) (w 0x9940e88bc89aa7 0x5443698cf315ae 0x269a679c3890cfe 0x71c6ccc5650ab2))) (q (q (w 0x19840c181a29b7f 0x36fc12288e1028e 0x19fc2b08565038e 0x11820d1c5d50712) (w 0x5544a34dbf8882 0x379e22089409bb7 0x30b2031c06306dd 0x32c4114deb83f6)) (q (w 0x2840e086b09047 0x1c4c1c4867f0ab2 0x37be1338ca69bdb 0x28826f8c90b170e) (w 0x31e60a88c791672 0x1b4c5e4858515a9 0x1c4c2ac80a10172 0x19fc35882610aca))))) (q (q (q (q (w 0x31e256ac3dd0712 0x28405c86d30e46 0x9842b287130ab2 0x2b541c4867f0d62) (w 0x156410c86b095ab 0x2b5463cc3890cfe 0x37ce1b9843895ab 0x75c63c82611791)) (q (w 0x28405c8ad50e6a 0x15942ac86d30d62 0x2b5638983890cfe 0x2f2263cc3d10a69) (w 0x2f261c4867f0da6 0x37d61c488e10cfd 0x22fc233808903e1 0x11c3c48b65123e))) (q (q (w 0x1bc0db84410312 0x31c066859d02a2 0x2b5416a8df501a2 0x2f265e483890cfe) (w 0x1b4c39189ef07ad 0x2f2411c82371956 0x33ca6fac3890cfe 0x19fc5e4825b00da)) (q (w 0x2e1c52e8dd70712 0x1c4c1338df50df2 0x2f241c4867f046e 0x375e29583d699e7) (w 0x37d60e6849116a9 0x33cc029880b16b1 0x26c0488df50e6a 0x2b543898565041a)))) (q (q (q (w 0x99412d8ad70492 0x2d661c4867f1792 0x99412d82ad15ad 0x5441c4867f1792) (w 0x14ec1c4867f16b2 0x15942ac8878855b 0x21e656a8bc90492 0x2b5c0bb806f0365)) (q (w 0x19fc5e4826504b6 0xab443cc8790712 0x3de10080f6855b 0x3dc2ce801f0361) (w 0x186c34c829b02ea 0x210c3c382d90372 0x9242b2855905ba 0x2f24132825b15ae))) (q (q (w 0x1cf456a83890cfe 0xb72421c879055a 0x9242b285591bb2 0x210e4218ad51792) (w 0x1cf442181751bc5 0x2b5c1248559055a 0x19fc5e4826504b6 0x13ba156cad50712)) (q (w 0x30dc48544ef82ca 0x269c1c4867f055a 0x15942ac81b10372 0xe2433f815115aa) (w 0x41420e873c9087 0x5446f3824490f3 0x21e24d3c3890cfe 0x1e1c048809b132a)))))) (q (q (q (q (q (w 0x1a644f3880b0882 0x269c56b8175031a 0x1b4c39182d90536 0x210c56a85650ab2) (w 0x91412382170492 0x3441c4867f02a2 0xe2433f82ad1216 0x96c5bf8b18831b)) (q (w 0x1e1e02388b4855b 0x333a421c3730875 0x161447185d50226 0x1be45c387130ab2) (w 0xe2433f80bd01a2 0x26566b7890090f3 0x2e1c56a87130c36 0x19fc06880bd0df2))) (q (q (w 0x11046b849a78712 0x13244b1819503ce 0xb541c4867f06e6 0x10ec233818d15aa) (w 0x1c4c2ac89a70226 0x1cd405e86f9170e 0x19fc068890b10f2 0xfa417c48798712)) (q (w 0x61467342f987da 0xe2433f85610aca 0x61643c818d0cc2 0x4c21f4cddf0e25) (w 0x11ac1d58ad70b32 0x1324248848f0616 0x1b4c39184c70726 0x2b5431e86d10e42)))) (q (q (q (w 0x4c60dc818d0cc2 0x2b5a1c9c49114dd 0x12444fb84411286 0x1be21d5c96308ce) (w 0xf741c4867f1be2 0x186c20b8b98934f 0xfb428b85f90222 0x269c1eb8da50e76)) (q (w 0xf7443c8ad50e26 0x2c27345178a82 0xeac50c8391074e 0xf5c0c686d30e46) (w 0xe2433f853b10f2 0x60c0df8dc689cf 0xfb42fc81170baa 0x1cbc29d84e70e76))) (q (q (w 0x1cf44d383d90632 0x2b5438983dd0a2e 0x139e43c818d0cc2 0x241430d81131a95) (w 0x1c1c37486990c52 0xf5c18c83990a76 0x21e4389855907b2 0x210c1d5451789ce)) (q (w 0x19fc2ac85171216 0x145e27387130712 0x6564b1819511f5 0x23645f48ad71086) (w 0x21e4389855908ce 0x236627383890cfe 0x186a4d3c4e707d1 0x269c6a58113146a))))) (q (q (q (q (w 0x236448583d90632 0x139c43c8ad50e26 0x36b228bc5170e7a 0xeac1c8872f0306) (w 0x19fc2b286d30e46 0x1ba40c686610712 0x1e0c4f081b91aa6 0x1c8c23389ef07de)) (q (w 0x236628b8ad50da6 0x2b543898d690e0d 0x269e34c88d90e76 0x272c37481831ae9) (w 0x291430d81130222 0x2b5438985650e46 0x19840b883890cfe 0x4c20c1c699031a))) (q (q (w 0x24141b9837706ea 0x1c4c2ac80ad0dd2 0x60c0df85d510f2 0x1cbc38384411392) (w 0x1a6446c89a70e7a 0x2b540c6866109ce 0xebc08b84008263 0x60c0df85d50262)) (q (w 0x110439787071392 0x198456a869911b2 0x4c628b84e7031a 0x105c28c89930e75) (w 0x2b5438985650546 0x15643a9873a8307 0x6fc08885f90aca 0x60c30d81130baa)))) (q (q (q (w 0x1984098853b0e7a 0x1ba21bacad5031a 0x27bc4f087071bd2 0x186c08985d506ea) (w 0x4c429d873d0306 0x1c4c2ac86d30e46 0x11046ca41318a2e 0x2b5a0c1c90b0da6)) (q (w 0x60c4da8a0b03be 0x2c620c1c90b08ce 0xeac0ca853710a2 0x2fa40c1884311f6) (w 0x145c098890b08ce 0xe2433f855909ce 0x63456a82d50e26 0x355437c413190f2))) (q (q (w 0x4444058cdc8307 0x1cd46f68ad50ab2 0xdd60c686610262 0xdd44168cbb0b39) (w 0x2e1c133824502aa 0x60c43c83890cfe 0x21e4389858507ba 0x60e09885d50e6a)) (q (w 0x15942ac835d0875 0x21e40d143758ac2 0xe141ba873b0306 0x4c439a87130baa) (w 0x60e56a818d0cc2 0x14ec39784870e79 0x16a20d1c1310e6a 0x6140d184b502ba)))))))) (q (q (q (q (q (q (q (w 0x156431e8249042a 0x6343308ded0ac2 0x1cd438983e90702 0x198456a8a1b0262) (w 0x5760988735031a 0x1594397817119cd 0x21e41c4867f0ac2 0x1a640c686611bda)) (q (w 0x1cd40c6866118c2 0x290c56a815d0262 0x4c439a8ad50ab2 0x1ba20aec18d0cc2) (w 0x10ec48583791b3e 0x1c4c2ac815d0a2a 0x1ba20aec1310e6a 0xd7448583791aaa))) (q (q (w 0x15842b285590a2a 0x6343308ad50e26 0xf74098873510f2 0xd1400b418582ba) (w 0x17e41f582f91262 0xf042898597022e 0x2b542b086d10e42 0x63433081850306)) (q (w 0x1cd4389837902ba 0x2e1a098c3890262 0x4c40c2c6f9022e 0x612098c15d0306) (w 0xf7409886e91aaa 0x4c643c818302ba 0x24520aec4a31229 0x12a448a41838262)))) (q (q (q (w 0x2ec05a859c830b 0x63649c82188177 0x24520d1c06f14a9 0x2c3b14215893e) (w 0xbe199802e85f3 0x60a199c5ff0e0d 0x2d2439d4345808a 0x3d468e435d8af2)) (q (w 0x1f645f1437581d2 0xdde13180bd105a 0x17941c0c3e511c5 0xeae039812c8713) (w 0x2a4a1f4c39b0799 0xf32273cc17061a 0xdf41b14513815e 0x165e14d8db88a2f))) (q (q (w 0x1661b680590091 0x139a2d4c2b301ed 0x1aba273c6a70736 0x1204242848716aa) (w 0x1a8c48f8339034e 0xa640b786ad09ce 0x9cc29d821f0d6a 0x1f741e0856916ca)) (q (w 0x1a9c13b80450d0a 0x2bc29e86b10882 0x25c07c800b000a 0x1a14063810b016a) (w 0x308435444e7808a 0x2bd415886070bca 0xa3444986b5112a 0x11434287dd0a76))))) (q (q (q (q (w 0x1b4620886a88c7b 0x2bd411484eb08f6 0x1ad421086b316ca 0x110429d880f0d62) (w 0x18f414c853d02ea 0x42c27386a70d5a 0x2d433487dd0bca 0x3e40638097011e)) (q (w 0x11434285650abe 0x6dc0b788fe8843 0x8c3568569087e 0x8c012846088f7) (w 0x1a8c353879508f6 0x10843138025174a 0x14f4342447b8fba 0x360c46a44e7808a))) (q (q (w 0x329c23184530d5e 0x6dc35a86b30a6a 0x1ac4213853b07c6 0x45c07086a909ce) (w 0x11ec0bd856704c6 0x2bc1e085690d4e 0x1a1421087950fba 0x1aa2210c6ad008a)) (q (w 0x108405e85e507ca 0x139c35880af19d6 0x11ee13282428843 0x2bfa273c3dd122d) (w 0x2b04087463d82a6 0x2e9231ec63d0e43 0x25bc35a4753863a 0x98c2f283e50a76)))) (q (q (q (w 0x43c3e682010486 0x1a9c21080450d0a 0xd6c3ee855f0d52 0x2c4c58a89468ec7) (w 0x133402286850ec6 0x1141ba86848ec7 0x10f42f243758d4e 0x1a8c08981110b82)) (q (w 0x157c1c4443d8d52 0x1aa435386070826 0xe2408b8da88713 0x1d8c21e86070826) (w 0xe262af86a90d4e 0x1ab21bac3750d51 0x16c21ec6a713b2 0x1aa435180690b82))) (q (q (w 0xe2421083750fca 0xdd62108375021e 0x2b041c4c0271525 0xdd429e86b08843) (w 0x2e7a1bac0450d0a 0x2241cb476386e6 0x33c06486268f2b 0x1aca407c3750d4a)) (q (w 0x94c41f482d9722 0x20fe2f286a90d66 0x2244ef80630d45 0x14bc35781f108a6) (w 0x4fc208883f1632 0x29ec10586b50d4e 0x6cc0db88950d62 0x1f740bd853d0a76)))))) (q (q (q (q (q (w 0x32405f810b12ae 0x1a9404086a101a2 0x1aa4022868506ea 0x170421e86a880c7) (w 0x1f7402d87df00d2 0x82c14a810e8417 0x10f603180450d0a 0xd6c35384111b51)) (q (w 0x1dfc0878d6700ca 0x10f46028203048a 0x1a94040855f0d6a 0x1aa4022868506ea) (w 0x114593406380c6 0xcdc50a406380c6 0xc6c30386a711ae 0x1a140748b1301ea))) (q (q (w 0xb3c3ee86a9008a 0xc6e1ba86a500c6 0x22458d82b10245 0x207410d82990322) (w 0x2fc407817b156a 0x1a8c3ef831b021e 0xb3c3ee80450d0a 0xc6e1ba86a500c6)) (q (w 0x1b4421ec53b0d69 0xc6c354855f0846 0x11434281130b82 0x18c167820a8eff) (w 0x165a105c3750d4a 0x293c14c86af0a76 0x2fc407812302f6 0x181c209820b021e)))) (q (q (q (w 0x1a1435686a70efe 0xb3c3ee86a9008a 0x18e1ba86a500c6 0x104c074842f0635) (w 0x18c35380f50c0e 0x1ab435480450d0a 0x82e02d8a5480c7 0x2fba18dc39b0c51)) (q (w 0x26aa1bac00d000e 0x24c055459786e6 0x48c0b980bf01ce 0x14c04983d68157) (w 0x1dfe07880110192 0x41c029837503cd 0x2a41d383d70216 0x1e6c05581110efe))) (q (q (w 0x160462840ab9b1a 0xcec055477f95ea 0x11cc3ad830b005a 0x14d4298888508e2) (w 0x36343cd84450b1a 0x14b419d877e805b 0x2b2c23880ab8922 0x2784185458d8f36)) (q (w 0x363422281650b1a 0x3272016c7fd005a 0xb426484c708e2 0x1e6c3fe8445110a) (w 0x15fc354402d9b1a 0xb42c6ca3f0e22 0x163450c87fc805b 0x1dfa016c79b005a))))) (q (q (q (q (w 0x1f7e0a1813d0282 0x1f7c2c689e113dd 0x1604350402d805a 0x14ec3cd480f8d8a) (w 0x1ff4407802c907f 0xd045cb817e805b 0x14b243cc189134a 0x2366260888509ee)) (q (w 0x203c46c8ced10f1 0x1ff43cd858d0fbe 0x1c4c50b861290f3 0x285c35848d98b02) (w 0x286444248ff8c0e 0x1e6c2c68bcd101e 0x163249cc8790ffa 0x1ff443c893911f6))) (q (q (w 0x1c3c2c086ac90f3 0x1ac418d86069273 0x368c05c49478d52 0x160430980ef0f8e) (w 0x87c3bf8b6b128e 0x11cc3cc85390a62 0x21e42af84c5107e 0x2a8c3ce802d1986)) (q (w 0x203c1c3830b09ee 0x1ff43ef838b0f36 0x13dc490829b1272 0x1f7c1c583870616) (w 0x21e63cd87fd101e 0x1e64205841d11b1 0x248441f85390aae 0x203c1c3830b09ee)))) (q (q (q (w 0x23fc3ef838b0f36 0x155c3cc840b083a 0x21e4490883f0a72 0x13dc3ce802d1986) (w 0x1f7c1c583870616 0x20fe3cd87fd101e 0x1dfa43cc47313ad 0xe4e3cd8393043e)) (q (w 0x1e6c23380ab0985 0x2ae3fe883f10f2 0x2ac4b184bd0a69 0x16343fe883f11f6) (w 0x1c4c2c086b08157 0x1ff443c8392907f 0x21e61cd8dc88727 0x23662338c5508ad))) (q (q (w 0x20fa47fc5390f35 0x236418688ff122e 0x1e740168cc307ba 0xb63fe80ab0f36) (w 0x1632055c0b31729 0x3bc204402d805a 0xe3c2c644098736 0x258c3fe48d9805a)) (q (w 0x163446c879b0a9e 0x14c41c985569243 0x131c0ef877f0676 0x24843fe8ca10f36) (w 0xb62c6802d11b2 0xb419dc54b1291 0xb62c6879b0ffa 0x27bc18689171985))))))) (q (q (q (q (q (w 0x23641b5848f121a 0x1e7401683dd0fbe 0x1ff43cd8539107e 0x23643fe89630b1a) (w 0x1604370402d8b1a 0x27ca1b5c02d0d46 0x258c24789ef18aa 0x1ff4016879b08ce)) (q (w 0xe4e40787df0b1a 0x17465b85810b99 0x1e7241fc36b005a 0xdcc1b5855b0e9e) (w 0x36523cec3931272 0x203c1c8802d07de 0x1ff43ef858d0726 0x236447f844091b3))) (q (q (w 0x1e763ce883f11b3 0x2d945ad81cd0efd 0x1ff43cd846716aa 0x14e41a984410b1a) (w 0x1e7405c88d9072a 0x203c1c98747065a 0xb43cd855f0fbe 0xe4e2338ccc805b)) (q (w 0x1e762f280b30cd1 0x2122129ca3704a5 0x99461748d9853a 0x1e745ca48ff9812) (w 0x24366c686bc8f3b 0x36b43cd853b0f31 0x2e441f81b91272 0x14d40b2877f039a)))) (q (q (q (w 0x2d544a484f908ce 0xcec4b183910abe 0x1e6c3fe8a19101e 0xb63ef858d005a) (w 0x119c19dcccd1289 0x1fdc220893e8b1b 0xdcc1b0477f88e6 0xb6016836a8f33)) (q (w 0x171c0e6874b0ca1 0x310c248849316aa 0x333450c802d0d46 0x252427c877f08ce) (w 0x18da1b5cca70492 0x34003848f03ee 0x6544b18c070022 0x113427c836b110a))) (q (q (w 0x28642338ccd0efe 0x113464f40079292 0x3bc19b840686d7 0x171e3ee80b88927) (w 0x18de4a2832508ad 0x4923cdccd70d45 0x131a092c3110b1e 0x1e42104311871e)) (q (w 0x163e23584c88843 0x1f7e37b89df0db9 0x1ff637a85110cf5 0x14b2407c21f11e9) (w 0xe1421c444f889e 0x23d61358ce8907f 0x18ba490c0210641 0x84a49cc2a90556))))) (q (q (q (q (w 0x84e11786710a7a 0x24fe2968de50a69 0x24524a2c26b05c9 0x2de448a49478426) (w 0x104c21c49578426 0x2206440894692df 0xb410982150de9 0x54c62c494796f2)) (q (w 0x26d62be86f0934f 0x37544da8417107d 0x46c2e481150c1e 0x251e4a3822f0de2) (w 0x116a4dac49f1921 0x272e0da84c906d2 0x18bc63a846b0296 0x285e25e84589417))) (q (q (w 0x248251bc53b045d 0x163c0da845b064a 0x319a490c46b0296 0x2bec0d3829901f6) (w 0x28fe09f880f042e 0x23ec0ba83690365 0x119c22b8c751416 0x27cc51f8a0b8df6)) (q (w 0x9c35e852f1292 0x1bec233845908ae 0x27d450589ae947f 0x1bec35e85290446) (w 0x12cc113836c935f 0xee409f888515f6 0x26bc65389f30a6e 0x1bcc35e822f147e)))) (q (w 0x1bec2338459146e 0x1a924d7c9470dee 0x15ee0dc81d70af6 0x27ce4a386f70ce2) (w 0x145410987b50a3d 0x7b58ade 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14351864145614343323654),(3,9335174030109896605774),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,98531512969642047561089096),(12,98531808126558274660712520),(13,109412682498185),(22,1572993),(23,977373488317800582),(24,941362284558745737),(34,516155),(41,9334975834338937225364),(42,39216363952735839507381492535377657994),(43,918845935957803149),(44,40047192331988312521137636160897663115),(49,12885426239),(50,968374534997680271),(51,96768768483463),(64,14429921343),(67,9187577545776375971992),(80,869295341987176495),(85,4243161012903638130713),(86,118211594543254),(92,11677450286),(93,1089955232597753970),(96,101167351931015),(97,101167351947411),(109,3246739559059535568903),(114,5050852365374812762992500056113287),(123,6936818045461833425043),(142,74960522092585459421347997),(146,262466865186225998015146319882),(147,36272091640008663909163026),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,16241320050),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(162,107214464712872),(171,819750800968704134),(172,1621361843598065703),(174,576525631073271855),(180,117660630597718),(185,118761685926041),(190,102266259734699),(191,95669055742090),(192,102266125508746),(193,1089941486219149374),(194,576525628791570479),(198,1044953873759264896),(202,136905372598445),(209,1085463729074946187),(215,792729753094504599),(221,819754099772031030),(222,6715258910908740976686),(225,4612194984014454841361),(246,1080969475564880016),(247,1139516820946280621),(251,136904365957321),(260,102266997989527),(261,1085463729074946063),(262,1089973376486105234),(263,1089973376620322962),(264,927827291252809756),(265,117659958960214),(266,576525631073640510),(268,136352395354240),(269,968388282986913931),(275,100067437764751),(278,309520977762821076142776508458),(279,117660227911766),(280,517946396499173398),(287,1094499516370313391),(297,1116998272919207993),(305,12416393279),(312,131949784834144),(315,1116998273120780440),(317,1116994424628682904),(320,517946946456313898),(321,32989308665882),(322,32989308600346),(323,32438948806682),(324,1080959577744998449),(327,97318457401482),(342,1121528810648805542),(351,8744783628215627874498),(354,9298028311794029068460),(356,10335928343),(359,118209782366271),(360,9298023757610624966720),(363,4722659249834531618863),(380,873795096478441611),(382,133605495595214),(391,9150675063626324959439),(392,1085497266461343889),(393,837766299459616934),(395,136903627710614),(397,4243188036150669828125),(400,963883583378350214),(404,1135039611141693582),(405,96768768655499),(409,1089939836951601240),(410,1049431081818857606),(413,1044959372726878408),(415,130305953980587),(416,13691871370),(417,968382784086392978),(418,1089941486219149371),(421,121510464979151),(424,132505983885488),(426,1085497817895248080),(428,4612231007312841777177),(430,1089977221353717857),(431,360331405865566222),(432,495439944778072078),(433,495439944778039310),(434,495439394686681102),(437,76473745672688416541237442),(442,68915929865478614002499726),(443,7158178974346683555903),(448,576514084792098841),(452,7637740268269295714439),(454,8412670175645416308881),(456,8892357580805304238225),(457,16712081603),(462,4612122903329330552849),(466,117661972979858),(467,133055135768722),(468,133055269986450),(469,62569069307998209462886534),(478,869298643609649198),(482,531473140380483654),(483,396364601467912214),(484,531473140380483606),(485,531473140380385302),(486,531472590289027094),(500,4353949565386219896854),(506,8412692696941886718105),(509,9187505488733100589209),(510,119309226336310),(513,50583642456138),(514,7600707145441737441328),(515,50583642390554),(516,4243161012353009934365),(525,136905372745926),(526,9335079443521531822237),(527,3947959051882494025745),(528,7637794315863743086727),(529,576514084792033297),(530,932353984919879819),(531,4243188036150737166358),(532,623996740801408964641623384151),(533,62128917250127),(534,517964540790104138),(535,481935743771074586),(536,4353827965996922167366),(537,576514084792107088),(538,1121528812863496361),(539,1121529914053034165),(540,70375254491216),(541,70375254458448),(542,105565666639936),(544,1982691),(546,16711983320),(551,1121530462869323975),(558,133056477839526),(559,127557778923686),(562,15906513073),(570,1117024664621220008),(573,1121496924475957398),(581,9150688575523980214422),(585,914281307998478365),(587,138554573168844),(588,138554573168812),(589,562985691508981786),(590,138554371711148),(597,14352071353534306172974),(600,316948317538137040139917443128),(601,1135039612819472587),(613,1085495067303846033),(617,37783396506510983476994098),(621,9150548929847785488473),(623,134704335896755),(626,105563652882448),(627,977344347165614150),(631,8929061901823307538601),(632,1139547611231748280),(639,1135043461982863572),(640,1117027414004367540),(641,133055336538247),(642,1135043461982617785),(649,680108420758126662),(651,4169459600052776476686),(652,4612231019409416134716),(654,40212919856297233820629624792371552270),(658,833266547988553866),(659,113262583472192),(667,1135041812513890484),(675,72540272106374352739983389),(678,4058770143805837008938),(682,139104932995265),(686,100615448510550),(689,563012080190840879),(691,963870386017198219),(693,508960090381344785),(694,968374536943911051),(698,13825335386),(699,16644055153),(701,72845676635478304897024055),(705,58337459990928894345445468),(706,62128917250065),(707,15089887040847405711394),(708,14315123789751604543522),(709,3187015),(710,9187564040476729917640),(711,132505111232681),(712,584376614251204040031361687691),(713,80273610948675),(714,14315123807345938333762),(715,941311152100073542),(716,14942313105852063088706),(717,15052993570294320398402),(718,1089951383434608754),(719,1080944184179867760),(720,8892199938323725557814),(721,128103306305670),(722,102814740168732),(724,6899906537418346700947),(725,1116972981198831736),(726,80273610948714),(727,1080969473349263407),(728,562985691509096496),(729,544971292731129894),(732,4612167936026263920666),(738,508960089509019662),(739,105565331505198),(749,7895909108658951888924),(750,684627416971264024),(756,9298280542513307254996),(758,133054732320879),(767,68725987041368),(773,9187496480434535473299),(784,783706608773414958),(785,819735405792378934),(786,837749804301860922),(787,864771402066083904),(788,436899197137412125),(789,517964540790104090),(790,927821796849270862),(791,963869287847886934),(792,80273610948698),(794,80273610948704),(795,8560307181378789294274),(796,436896997308817433),(797,797205861105492048),(798,842269347653206079),(799,128104850071694),(801,1026919683100868776),(802,1135006073687965820),(812,968376736503939206),(838,1117010367815032890),(867,15369683150),(872,864759854173741120),(912,842269348727013518),(928,783705507583754289),(929,9298023762556145303600),(930,508960089509019718),(931,1026942225639678146),(932,113813011112078),(933,576496490189807633),(934,1117024659184681049),(935,4058765631409378418702),(936,1080963977804906559),(937,113811198656647),(938,481935743771099215),(939,453131393819343980141442719770),(940,9150666049830000328902),(941,972895730972352647),(942,896276804355612686),(943,68916778559838786648817806),(944,131957301878956),(945,114907086069848),(946,544997681681326127),(947,1080949679992873053),(948,8855301932278463569979),(949,968374534997622918),(950,563014831990120510),(951,105565599940671),(952,102266795728959),(953,4464503913093844484121),(954,136353804632183),(955,481917598943272974),(956,102266258858047),(957,13087727702),(958,118209782169742),(959,1139547611097399465),(960,34156212980577554080808998),(961,132506722082992),(962,118211527385238),(963,968387730814910603),(964,127558516924591),(965,68311392898444385069744174),(966,1121523864993988761),(967,963850593868234838),(968,819733752497750062),(969,9297816617319285096494),(970,1080978823225868465),(971,576496490458341424),(972,941312800562167822),(973,9150512907648506642489),(974,475423986818706653587249487936),(975,1134987379708313724),(976,118211460325578),(977,544751652661578232786224021644),(978,657604169670852686),(979,100067235807295),(980,824243403734728790),(981,139104396050625),(982,1135043459901522039),(983,1117005969500332110),(984,963875885588340800),(985,68915892971990466314748043),(986,529896371968662119169148125270),(987,100617260753046),(988,9150404798711757217846),(989,1121530462063755417),(990,563003284097818672),(991,1116998272918749241),(992,136353804116064),(993,1121496924475826326),(994,9298028306845622304814),(995,113811266068650),(996,1117010367815278650),(997,50476711734526233094258735),(998,864771402401169472),(999,78624410157102),(1000,7932924192900087103622),(1001,102814740168794),(1002,127558517186767),(1003,96217603424395),(1004,102816082477195),(1005,14430003350),(1006,105565331505215),(1007,8855401038957050036310),(1008,1067478468093370536),(1009,105565330866239),(1010,113811198787734),(1011,1117025761380720704),(1012,1116998272918937664),(1013,136351656632416),(1014,1089988770453708864),(1015,1085473625686343855),(1016,1121524412534620214),(1017,118211460325518),(1018,9298028305192797995054),(1019,1139547611231748312),(1020,1121524414682103894),(1021,16644055165),(1022,117659958960234),(1023,136351656714294),(1024,8929093428670369226921),(1025,100617059385486),(1026,914331341415366795),(1027,936862534228893835),(1028,1134992872366907451),(1029,8929061886975671803965),(1030,842269348726947979),(1031,136904768463029),(1032,96217603424391),(1033,1134992875118403645),(1034,927847083804196911),(1035,927847088032440384),(1036,1597606),(1037,102816149790859),(1038,932347939015483531),(1039,1085495067303862445),(1040,1121529364297031849),(1041,972895731307700371),(1042,134702658117778),(1043,869295345141883022),(1044,16644964481),(1045,16711983288),(1046,74960484928844494814052412),(1047,132505715417264),(1048,8855414550312466382990),(1049,16107552879),(1050,3947882487389488463886),(1051,7449870383),(1052,11677851744),(1053,16912711773),(1054,131955691233424),(1055,576522881220706321),(1056,114363101986951),(1057,114907555831896),(1058,4722897966455654572094),(1059,4722911482202070384665),(1060,517946946456313882),(1061,4612194985665601749034),(1062,9298244482376448442537),(1063,102265051635847),(1064,7084382987553988771984),(1065,1094477526070378631),(1066,477901681466575922854413811726),(1067,138554371571884),(1068,4722929492202868924445),(1069,35667554709024130031992854),(1070,76171514204269011489185972),(1071,873799495061913738),(1072,8596759265629327753272),(1073,136345884762167),(1074,6530642832140206915598),(1075,1116998267818156087),(1076,4722929499351238279228),(1077,4612194984015663169596),(1078,936862532081139847),(1079,1103452285839441980),(1080,13960339591),(1081,35665710034614558912618518),(1082,102266461053066),(1083,52896777140706607834316860),(1084,38992100843584694522404889),(1085,83570333442072),(1086,76171218835662161023672476),(1087,1116994973847191595),(1088,7896026214345971974230),(1089,38690238458685344318980125),(1090,8892357580805304344770),(1091,873799495061749898),(1092,414381198463688733),(1093,1117024664621293736),(1094,1116999922856960055),(1095,1117027414004408500),(1096,5571448169104933314598),(1097,103915594293390),(1098,96218677321870),(1099,68915929865478613935382674),(1100,1085473625686335657),(1101,1117012018828214457),(1102,132506990543049),(1103,1135012665723912256),(1104,1026938926433222798),(1105,563012080190840849),(1106,136905372745894),(1107,9298276038911934242894),(1108,113809252540462),(1109,8597119600882410184846),(1110,1080959577744744497),(1111,1080943079768596527),(1112,4169243410226689130510),(1113,563012083009585200),(1114,118211393175694),(1115,7084252354570109820987),(1116,118761685926095),(1117,118211594215559),(1118,4353868498943659786262),(1119,114363102478511),(1120,8855301946026721869968),(1121,56826413423925238221193367),(1122,4612231018861204095058),(1123,1116998273120706712),(1124,9187523508080217538713),(1125,7084387452663326171179),(1126,119305401016411),(1127,33248374904215516744073233),(1128,4280162589091381600311),(1129,6863013050368560021639),(1130,4612194985665601798224),(1131,113813011087535),(1132,4243043903368260198426),(1133,138548934877277),(1134,837755300987248698),(1135,4722929492202801815581),(1136,101167352111254),(1137,70375254491224),(1138,119310837670039),(1139,576496490391142429),(1140,481918149437308975),(1141,101167352160403),(1142,576527280475324478),(1143,16107815023),(1144,1135044011469701289),(1145,544971293200973880),(1146,1121529913448865973),(1147,76169189644251362562154550),(1148,563012083009732682),(1149,136905372598448),(1150,136351656632426),(1151,75264044828582025327116438),(1152,53332488683585),(1153,9150404801458388541468),(1154,576514084523606095),(1155,114363102093451),(1156,114363102445713),(1157,136355683942519),(1158,14497112150),(1159,4058720588815631785998),(1160,68915893012529460567990440),(1161,132506319249577),(1162,70376663924798),(1163,517963990832963654),(1164,105565600006207),(1165,576529478290440221),(1166,113809789468811),(1167,1017931177355690118),(1168,72846119523986306260918441),(1169,1085463728604979342),(1170,8855306447427124691112),(1171,14832705692),(1172,6825871834553210798184),(1173,4722911482202070376473),(1174,102266795712559),(1175,109413756493959),(1176,4169450602749730758703),(1177,563003285842837578),(1178,824256049930616982),(1179,806209212203679826),(1180,7896075762192170156118),(1181,4612194984016132972623),(1182,116010826260627),(1183,75264192533143952200892568),(1184,124257230577833),(1185,136904365760681),(1186,1121502422705283248),(1187,117659958911062),(1188,136905574195416),(1189,101717040807999),(1190,14564319433),(1191,1135039060446134318),(1192,1135043453593067613),(1193,576525630670594095),(1194,56220363837385567313289274),(1195,7896071254740292190294),(1196,1121514516997619865),(1197,96217066496016),(1198,430849077464688698886375981085),(1199,819723858168447030),(1200,1049444828667314345),(1201,136905372827856),(1202,62266099870727869073277062),(1203,544971293200973849),(1204,65289927052778483911098447),(1205,576496490122706969),(1206,1121530462130938039),(1207,576514084724932637),(1208,1085495066498629805),(1209,436899747497394202),(1210,576521231281930295),(1211,4612194984015327404061),(1212,1135039612819472588),(1213,75264524164657480039145531),(1214,1121529914053034197),(1215,14564352151),(1216,5050884557257033510424541899374731),(1217,819750800968704143),(1218,72846488431799445993537592),(1219,576527280139386935),(1220,797195961876471822),(1221,9150368735829206351897),(1222,101167352135827),(1223,133603012305043),(1224,5313225305310622130235),(1225,75264524038553939881738300),(1226,8928737595365163278365),(1227,7932973744041195815046),(1228,118210855911559),(1229,414381199000559645),(1230,1121529362552316105),(1231,138554640113865),(1232,824254399454986286),(1233,7158129430352400441490),(1234,114363102224523),(1235,113811198918791),(1236,4381495706021261461097490666356870),(1237,481935193277063238),(1238,9298248979925070422062),(1239,73148350978876769347502166),(1240,436884901942657053),(1241,118211594018951),(1242,563014832191529022),(1243,4722884455656503885871),(1244,118761685434503),(1245,100067235856447),(1246,5050924164386044802047296578371692),(1247,927827291588493371),(1248,1121528813534765263),(1249,1089989871509602502),(1250,76473413397076021429518480),(1251,132506319397062),(1252,132506319511753),(1253,72846340938958936059797670),(1254,136904366022857),(1255,132506990485703),(1256,132506990485680),(1257,1139547609419415733),(1258,133055337078985),(1259,1085495067505270953),(1260,32342344752912631104413710),(1261,68725986951197),(1262,14497276039),(1263,62128917282895),(1264,1121528812796502221),(1265,1121502422705299632),(1266,8560307163784455504039),(1267,8929061901822569136274),(1268,133053390708871),(1269,1085473625619234989),(1270,64877025058838),(1271,9187505488733838868674),(1272,72543556027690973073178768),(1273,7896026215998393622614),(1274,9298280542513911234761),(1275,1139547610493149365),(1276,1135044011537080521),(1277,842273746773524627),(1278,13825335392),(1279,623997044324460250020454170818),(1280,7084346957107501006992),(1281,133605160050835),(1282,127557241856135),(1283,941365585509941441),(1284,100617260572735),(1286,133055471313042),(1287,118761685901459),(1288,1139543210835968173),(1289,1139547611231355049),(1290,3579078218551902052378),(1291,1085497817492234406),(1292,1139547611097399509),(1293,62126769504303),(1294,596757225045801650684908077250),(1295,64683951334284852560511002),(1296,8929061902373466046630),(1297,968376736504209471),(1298,116009685147786),(1299,828762948696924295),(1300,7895990143215137570841),(1301,96768768458887),(1302,941357887116247192),(1303,113261912383542),(1304,563003285842886721),(1305,819741454247182390),(1306,563003285641371677),(1307,139102583701590),(1308,8412683685340961161351),(1309,118209245298823),(1310,563003285641355293),(1312,576514084456497177),(1313,576522879072960559),(1314,436899197540114461),(1315,1094492920843780243),(1316,563014832191529019),(1317,127558516859049),(1318,614073270333270578028574375990),(1319,1085463728873414795),(1320,38689795687284129957158929),(1321,8892380107049778143374),(1322,1085463729074946190),(1323,114363102445743),(1324,131953610055734),(1325,932356736584630410),(1326,837765749099577482),(1327,576514084523597841),(1328,9187577554575019221164),(1329,842273196279382070),(1330,576525630871920687),(1331,508960090381549647),(1332,96768768688297),(1333,7121294495598012334134),(1334,1139516820946329776),(1336,1117024663345430617),(1337,1139516820879220912),(1338,117112015798416),(1339,6161707950666083065870),(1340,9187564022332975931565),(1341,1103514961828012178),(1342,7969961822627082592394),(1343,4058765635257266298927),(1344,532372856547274895651708911754),(1345,10536878144),(1346,6161743979463571816470),(1347,873796744135131270),(1348,873804442864312489),(1349,1089989321216409735),(1350,72543260848257297793810571),(1351,7158124910807975280774),(1352,13893132463),(1353,932353986262057098),(1354,1017922379652120710),(1355,33249002093520070249930790),(1356,837765749099683982),(1357,9150454359204419666040),(1358,1026938926433427591),(1359,102261024219179),(1360,968387731150725259),(1362,7711671320714378879023),(1363,124259244040358),(1364,8338896709048270700678),(1365,819750799357239312),(1366,113811266068615),(1367,8596759261230744305712),(1368,15369437304),(1369,8855432564711244300430),(1371,33248374904215516744040465),(1372,15369691343),(1373,15167774855),(1374,481939042305957930),(1375,972895729025728659),(1376,842269348727054478),(1377,932357286340444298),(1378,13825335343),(1379,7637740259473202692231),(1380,56524034363530048621887623),(1382,3948044634570407501871),(1383,66497856824778177679360139),(1384,6715123808968777523254),(1385,117659958960218),(1387,1089970077414260850),(1388,7158160958847051710598),(1389,564559297937638673671957897362),(1390,6863008549519725232191),(1391,98967590600794),(1392,100617059385479),(1393,102266795933759),(1394,8412526042313250930856),(1395,436899746691932177),(1396,819708464736944157),(1397,4243188036150669582362),(1398,9187564040474582122543),(1399,842273747377504403),(1400,56826413423925238221193362),(1401,133055739748507),(1402,864790096045736000),(1403,58035339234529919429312576),(1404,864787345521631296),(1405,1135039612819210412),(1406,851283145722814630),(1407,56523739179593322934091839),(1408,102814606057614),(1409,864749957629435968),(1410,824250001677009043),(1411,873798944500670602),(1412,8892204438074592379026),(1413,7896044216647773003834),(1414,6936818044362321772691),(1415,121510397894802),(1416,136904567341208),(1417,864793943195304000),(1419,136353267327054),(1420,136905574195384),(1422,101716571013289),(1423,7342335619424651501590),(1424,864791194482761756),(1425,35666890743346460969328665),(1426,105565330817087),(1428,1135012671428460607),(1429,626466575771387920914379538600),(1430,864791193677455376),(1431,1080977169931051089),(1432,124256626532487),(1433,127556369473702),(1434,6457112607209724887118),(1435,85221144526906),(1436,1121515066753458342),(1437,76171514204247570341306537),(1438,96768768532615),(1439,833266548525621398),(1440,68917110610238761711534248),(1441,1116991675178483841),(1442,62266542718683125576622094),(1443,837755298839748666),(1445,7158178974346951868550),(1446,1116958684795871261),(1447,436899197540098077),(1448,102266997956777),(1449,1139516821147680944),(1450,136905372827824),(1451,38690090857708407696777278),(1453,9335174027362191507637),(1454,436884901674221593),(1455,1121521114201645228),(1456,1135039061318017102),(1457,131957033476281),(1458,136904365695145),(1459,9187347846252058771629),(1460,16913465473),(1461,76473561164692741804105885),(1462,1121502422369714342),(1463,74960559017599351705911430),(1464,136349643120727),(1465,136353804386393),(1466,101167352135855),(1467,927820695659610193),(1469,1134975281925840971),(1470,7896134288640320413774),(1472,8855364996965891448886),(1473,6752183951195412414550),(1474,83569997979735),(1475,1089954680358510679),(1476,851243555451494426),(1477,84122774093878),(1478,119311374590104),(1479,68723839295536),(1480,563016481593065532),(1481,563012083009683516),(1482,517963990832963606),(1485,414381199336292426),(1486,4058576456583313965070),(1487,66526963761232),(1488,576523981604708414),(1489,576514084792131672),(1490,113812742463626),(1491,131957301805227),(1492,9187564045974489211056),(1493,837755302665371783),(1494,74960522106096258035064984),(1495,869294791224598582),(1496,9298086833846011830353),(1497,76169927396920719559073873),(1498,1067455378080784550),(1499,869298094457921712),(1500,130305752514731),(1501,7158165463547801428106),(1502,8929309616845847191727),(1503,1017928428643729551),(1504,7084067686645966094400),(1505,100617126535310),(1506,517963990765748250),(1507,103916131229846),(1509,7121276478999942758446),(1510,16175112368),(1511,101167351849095),(1512,101167352119471),(1513,1117024664151195814),(1514,869295894897729693),(1515,133602945056915),(1516,73449327915567977048694848),(1517,100617260753043),(1518,9150666048727602815144),(1519,100615649910926),(1520,1121502422369697967),(1522,828762948898177171),(1523,7158160955548516860042),(1524,1121523862846480534),(1525,1116988373757026347),(1526,9298086840439994327101),(1528,8412584591307564245134),(1529,4612194984014454849553),(1530,517946396499173414),(1531,1116991675178483832),(1532,932346290217803914),(1533,60151143607025246289788950),(1534,824250001341440142),(1535,3948017612972643278877),(1536,9298249001915302977622),(1537,76171477310752275358351477),(1538,968376736571383955),(1539,124806650757288),(1540,8412557571359201657000),(1541,1026919682631073959),(1542,8412526040113757872262),(1543,869297544769167533),(1544,1135041812513841332),(1545,1089956880120168541),(1546,1121502422705234089),(1548,1085473625216540847),(1549,4612194984015663161404),(1550,563012082338488349),(1551,6899906541816393212058),(1552,4612122915424226746393),(1553,68915671633582329186009230),(1554,4612194984014454988817),(1555,136903225057464),(1556,6936818046012461760659),(1557,136905372442797),(1558,968375087236792467),(1560,2914864813214439653393),(1561,9298280542513306992820),(1562,1135044011536949417),(1563,118209849516207),(1564,100615448510488),(1565,1049453076279591087),(1566,810742502202146832),(1567,98967590600810),(1568,1026919682631098536),(1569,927840490828922958),(1570,12483674158),(1571,8006841801074392891543),(1572,7711657867097484165263),(1573,9187564040474582171816),(1574,4243188036150669549590),(1575,6862981525173181931655),(1576,98967590600800),(1577,4612194984015730008111),(1579,1135012665723953216),(1580,932341341542989959),(1581,6863017558368784269427),(1582,124258706907271),(1583,9150666048727065870478),(1584,101712409403439),(1585,1017931177355690127),(1586,4612194984015662907421),(1588,97315168198715),(1589,797205857883873336),(1590,576496490391207965),(1591,68723839295544),(1592,9298280541963551113387),(1593,436884902144081968),(1595,1089977225179488425),(1596,9187523502031762817175),(1597,70376663924795),(1598,113811197747223),(1599,131948845293658),(1600,16644055130),(1601,563016478237351991),(1602,508942496181977136),(1603,9298280541961001066665),(1604,101713214709819),(1605,117655193960495),(1606,1121529912375124149),(1607,16913399937),(1609,9003096594242075820121),(1610,563014832191553595),(1611,4722875449006535335984),(1612,76171477148607293730848865),(1613,9187577548526832779416),(1617,1089988771393618054),(1618,113259899117592),(1619,136905372663992),(1620,864786796167815192),(1621,8929174493463661822102),(1622,896279553872953431),(1623,9150512881256066572303),(1624,576525629932560446),(1625,131955220668463),(1626,8412544060560386654376),(1627,7600923328665922953231),(1628,105564793995327),(1630,1134986277444886544),(1631,995410430440046736),(1632,9298239962829606625341),(1634,1089988768037789724),(1635,927827290380263451),(1636,1089995367121346729),(1637,1116992773615968284),(1638,1900739),(1640,563016480385097815),(1641,9297978721614217019446),(1642,1117025762320244814),(1643,9150512902143969075257),(1644,74960116241692341310070841),(1645,508960090314367005),(1646,576496490458251311),(1647,1080962878159519856),(1648,1135039612819316912),(1649,138545579434077),(1650,1121529914052772021),(1654,1139547611097333965),(1655,1026938926433222795),(1656,1026919682966642856),(1658,869262905857409130),(1659,8892353066758370107560),(1660,1116994970222714923),(1661,136351656632410),(1662,9335169500120178032760),(1663,9298276008122253246511),(1664,7084337940011500634262),(1665,1080966172666880043),(1666,1135043457754038391),(1667,62264992935458713857949744),(1668,101167352037529),(1669,1080963428250927248),(1670,37783101309056311812956207),(1671,837738256677929018),(1672,1116994974384054330),(1673,1117010369157455950),(1674,1139543209829400749),(1675,9150512885652569923662),(1676,9150422813660022513722),(1677,74961001559291693955293276),(1679,9298275991627162722397),(1680,9298086840441269624910),(1681,623996740801390950243113902171),(1682,9298239962829606887517),(1683,932341339932147846),(1684,9298122867041077305433),(1685,100067236323391),(1686,54408008319293133406470192),(1687,136353804116058),(1688,102263239417914),(1689,1117024663345487984),(1690,8929075414271926919334),(1691,75264672153005564112576664),(1692,6789212565475876470904),(1693,4612194984015662809105),(1694,4612194984015662800913),(1695,113809789468817),(1696,4464643554371925901368),(1697,72846488431799445993537591),(1698,1022435325195247754),(1699,1116971880411979792),(1700,76171514204269011489185942),(1702,1135009369000632363),(1703,73148609120704910645952681),(1704,1117024656970113136),(1706,118761685901462),(1707,63475689917244338323857497),(1708,968376736504135827),(1709,8412692695292820635790),(1710,8412692696942423695502),(1711,102265051127866),(1712,1116995522328051832),(1713,138554639777961),(1714,138554639917225),(1717,1121528812863496375),(1718,616568195125877223662843969680),(1720,124257096310953),(1721,65289853522526062416937096),(1722,2914864813214439653390),(1723,4612231018861271253048),(1724,329427562735607926636652138084053699133574),(1725,9039881987201338376343),(1726,9297996736012726501434),(1727,8855401009271242760281),(1728,873798944769106058),(1730,117657945587801),(1731,4058720588815363350542),(1732,4722911454161839267857),(1733,4462655056206179551408873255616652),(1734,14497276099),(1735,968374537212289166),(1736,76171181937670412097519674),(1737,7969961827574884679814),(1738,75264524619587021289668802),(1739,563013732679901276),(1740,101712812056624),(1741,9298280541963148509358),(1742,752164363649351735),(1744,1080966725309087856),(1745,481918149437284378),(1747,113809789468807),(1749,138552290582606),(1750,32341680539510592244146190),(1751,8892267494516890919078),(1752,118761685377159),(1753,124259243778183),(1754,136355549028477),(1755,138554572120160),(1757,7158178969948368552070),(1758,73753441132045027646038194),(1759,16241967270),(1760,136355683680375),(1761,136353267253359),(1762,138552290541679),(1765,73449032767664997121982584),(1766,4612167953620597694493),(1767,409860555399315485),(1768,75264044855604722401665196),(1769,580990743364321294),(1771,9187528005632128393366),(1773,133054799995015),(1774,9187568552320546750632),(1776,65425304387632),(1780,4722929486155488026641),(1781,968375087236817043),(1783,1121528812863414425),(1785,114907555831900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24a649c89290fdd 0x1bf42b782130f6a 0x1ed64a386f7045e 0x132422b83690c6d) (w 0x6cc53487b508c6 0x15ec4a386f70d7a 0x15ee4a386f70ce2 0x1ec0da84531749)) (q (w 0x1bdc57d817b0f6b 0x24e61178175128e 0x1b74252892912ad 0x358c57d84631272) (w 0x1bd42bd817513e6 0x84c4d7856f1802 0x1bf44a386f7045e 0x329a109c441146e))) (q (q (w 0x23ca29bcb190a6e 0x84c440456f84a2 0x84e10986531916 0x24522bdc22706dd) (w 0x15cc3784881894e 0x1bec2bc86f091e7 0x1bdc47986fd0aaa 0x14f4109802d128e)) (q (w 0x11e42034213845e 0x9a43f7422f8a92 0x1a04441867484d3 0x2da4301867f0d06) (w 0xacc1588ae488f3 0x23ce4a582e49107 0xf7e1ef83e10b35 0x22221f0c5731235)))) (q (q (q (w 0x22cc341459b8826 0x24a620a842e9167 0x2e7a49cc42f0cf5 0xe0c2ca494786f6) (w 0xa9c2c4437f86fe 0x64466f42a5854a 0xa9e10f81b1163a 0x167a2c4c2610431)) (q (w 0x91c3ec820115c2 0x20442cf495782a2 0x91c3ec82010522 0x200a408c15112ae) (w 0x206c2cf49579576 0x59440880c7019a 0x1840f849af99be 0x27ce0bd832b036e))) (q (q (w 0xa62505c0c71021 0x282c09b817b007a 0x204411c86cf003a 0x4ec4f9403d843e) (w 0x27cc58381b693e7 0x1b3c4d78257007a 0xa6201ec8110476 0x1c7c61182a7021a)) (q (w 0x4fc40882390476 0x2eea01ec03d02ea 0xf601e88110d9e 0x5ec086c06f1005) (w 0xe64201403d807a 0x1ccc20a8616854f 0x1a6c12886849023 0x27ce21686a6935f))))) (q (q (q (q (w 0x7a609a813303d1 0x1f02505c5091229 0x6ca51bc7eb01a2 0x1f5445a84c1008e) (w 0x31ea51fc06f0436 0xaa45db4a6f8a1e 0x26ec348814d001a 0x1f92551c70d008a)) (q (w 0xe5a55ac0430ace 0xf8c4714acb865a 0x1cec1fd8ca695ab 0x92412782510bf2) (w 0xb74570c6d30e46 0x2c6e2f68914962b 0x11409882150e5d 0x9445c54b1d8d32))) (q (q (w 0x58411b8156964f 0xf74215401f803e 0x1c5c2e286ec9693 0x2d660e686428b8b) (w 0x4b436283791481 0x2de6100855d1872 0x4b45bc857d0d89 0xe4c3674b798402)) (q (w 0x8040968b7916ff 0x2de41b886b896f3 0x80409682f305e2 0xf942da4b798216) (w 0x2e662868130972f 0x15a52dca5b06e1 0x3345bc4057869e 0x2de641d88e2869f)))) (q (q (q (w 0x24545ddc2cd00c5 0x32e45dd8a289793 0x34a438b4a299952 0x7e4101853697c7) (w 0x2f2211cc53b0472 0x1c44064537805a 0x14ec64780a0901b 0x2fbe6bf87109793)) (q (w 0x183a600cb990a6d 0x1bd435286fd12ee 0x1fe6600860f8ff2 0x198432989170ca9) (w 0x26dc5c347f98ff2 0x361451480b90c1e 0x7b4089883b0ff2 0x1bc2307cc8f1066))) (q (q (w 0x20ec37f8713085a 0x183c08a894f1792 0xec19e84970332 0x48a24bc179066e) (w 0x64c027804d16ce 0x48c307808a809b 0x125a027c0030b46 0x134024853b0566)) (q (w 0x168e0bc807101f6 0x168c02782ab092d 0x5e4026804906ce 0xc34224853b0c86) (w 0x203423084591286 0x8e411e81f900e2 0xd3c07d80bd01a2 0x328a024c2030882)))))) (q (q (q (q (q (w 0xd3c02480d10006 0x662024c203047a 0x2ddc388404d82f2 0x12447f404f965e) (w 0xd3e2bc80a08473 0x2f2a24bc1d71799 0x95c6288bf7069e 0x109c382434f84ba)) (q (w 0x183e19c87988b47 0x17623ccccb10dc1 0x255434747f98b0a 0x32d247fc6970d3a) (w 0x245e28a82611562 0x1734387805d1069 0x26fc34849558d22 0x2fac69849b79076))) (q (q (w 0x15546d549bf90fe 0x96c6724a29962e 0xc55d8a5c962f 0xffa5e4c151123e) (w 0x2c6465383b9105e 0x84c1f28b229797 0x46437f85ef0632 0xb2c031822b0aca)) (q (w 0x1a42591c8d7061a 0x11408a8d5f0872 0xdcc16580630abe 0xc642b34beb917e) (w 0x22f44b785da9803 0x300454780c90426 0x15942af80af004a 0x454186807b1522)))) (q (q (q (w 0xb2c031822b0232 0x25be0138ac08bb7 0x43c3ec80f9151e 0x235c03d8a910bb6) (w 0x176e59188bf06e6 0x1ec022896f166d 0x3744172496f91ae 0x6cc48881751583)) (q (w 0x14f41f48712982f 0x300454780c90426 0x25bc3f280af004a 0x2c8c5f581190bb6) (w 0x8ac2b288d7061a 0x1ec54882cb00c6 0x20ec21686fe8bb7 0x45429e853b0e26))) (q (q (w 0x2c8e6db848092df 0x32419b896f0425 0x25be16580630456 0x14f40eb89d5072d) (w 0x35440d833d0436 0x2fae03d8a91151e 0x1ec5f58003158d 0x25bc563c1190236)) (q (w 0x25be16580630456 0x6d440e8b3d1669 0x3084385481d80f6 0x186a5f5c6110bde) (w 0x10b42fc873d1842 0x14f429d883b17d6 0xb2c0318119022a 0x2b1c11580c90426))))) (q (q (q (q (w 0x18c115833712de 0x10b4389496f8596 0x3e42108a8e958f 0x2a444b7810f0fb2) (w 0x357c21c496f80f6 0x1a5c34883850abe 0x75c08a80450b7e 0x2fae165806303aa)) (q (w 0x1140748a150d1d 0x324585843a942b 0x2e9250aca150fca 0x6d40228625004e) (w 0x1ec5f581b3008e 0x30be22984c89847 0xdcc1c2836f0d2e 0x4642df8605142a))) (q (q (w 0x308c348811b022a 0xcdc4b78beb036a 0x157c022807b0bb6 0x10e22edc2cb00c6) (w 0x1a2c2af853b1a42 0x46c5978115008a 0x25be16580630dc2 0x14ec2af891b0dd9)) (q (w 0x1b8408a860d1a2e 0x1a2c16580630232 0x109c36f4a15808a 0x84c5be86e90166) (w 0x24443f780810a7a 0x1b8c50a855511e2 0x8ac08c85eb0dc2 0x1a2c165806303ae)))) (q (q (q (w 0x176e2ed896f008a 0x132423983590cc5 0x177c2af8df3077a 0x18c11582d31a56) (w 0x180447984170596 0xb4c1158657022a 0x25721acc2cb00c6 0x195c08a86011a56)) (q (w 0x199416580630456 0x14f46ee43bd85a6 0x198c4a7835903c2 0x1143248665077a) (w 0xb4c16580630456 0x11429d864886b3 0xb4c2ed8359077b 0xfa618683e886b3))) (q (q (w 0x199420a8a8b143d 0x3d430088530cc2 0x195407d89a10c42 0x192432380e901f2) (w 0x262c5ca45db808a 0x2f402486530bbe 0x22a448e877d015e 0x1143248201025a)) (q (w 0x954423464f8c9e 0x9564d680630abe 0x2d5432f88ad1a75 0x16a465c8a010fc2) (w 0x198c12d80110246 0x114324806304aa 0xb3c32986650cb6 0x5842c485bb0bbe))))))) (q (q (q (q (q (q (w 0x90c123862100d6 0x19742af891d021e 0x19546ed864f1412 0x114324853d0cc2) (w 0x2bc626865684ab 0x194c50485df04aa 0x19546ed864f059e 0x114324853d0cc2)) (q (w 0x19441de85db0c8e 0x4645dd425586b2 0x2cdc1018dda877b 0x11412186e10d22) (w 0x41c2af821904c2 0xb841558aa28407 0x22141dc8b188b13 0x5344d281eb1ad6))) (q (q (w 0x162414c82e502f2 0x46c36286e10c6a 0x31c34880490482 0x14545588045019a) (w 0x80c2af821904c2 0x1a4410087a48b13 0x16240878243179e 0x11410c82610406)) (q (w 0x2eec2af80a10abe 0x14ec5d788b28407 0xb940dc85a10cfa 0x21ac33e45898cf6) (w 0xabc41086831076 0x7fc2c4829b14d6 0x19d40228667040e 0x19f2103c67b022a)))) (q (q (q (w 0xa6c53588211726 0x19d408a8603082e 0xa6414782e48bb7 0x14ec341853d0bb6) (w 0x1143338bbb040e 0x81e4a5867b0016 0xb942c4828f1619 0x162600580450cce)) (q (w 0x21a42edc53d0cfd 0xabc34184170bbf 0x81c34085890536 0x45430186750abe) (w 0xd6402286671296 0x81e12a8bbb0406 0x19d408a8c650c05 0x23c42ef86808b13))) (q (q (w 0x1a0c20b85890ea2 0xa6c53582e1055e 0x45430186750abe 0x114333867b1776) (w 0x177e29d86668b13 0x15ac33a4621808a 0xa62324c11b0b7a 0xdcc29889a5043a)) (q (w 0x246c21c83dd0f72 0x199c574891d0abe 0x19243a885a1008a 0x162417286210d06) (w 0x180c3118ae91296 0x81c5dd8675022a 0xd6412a82030cde 0x19cc213867e840f))))) (q (q (q (q (w 0x33c33883e50a7a 0x81c03b810f015e 0xef42f080450cce 0x80c1ac86750cde) (w 0x2bac338420784aa 0x199c29e8a390cfe 0x4543018679008a 0x41c3398bbb0cea)) (q (w 0x81c0748a630212 0x95410186670cde 0x25ca101c359008a 0xf941cd842718fa) (w 0x275451f8a8c840f 0x300410d88d70112 0x1f940648623103a 0x81c1098a9d14c6))) (q (q (w 0x110433f867901ae 0x14ec34184110a7a 0x199c33782030ce6 0x298a06bc359008a) (w 0x81e3f287d90842 0x329c14c889303e1 0x5ec298889514f6 0x11e45c580e1103a)) (q (w 0x2c0433486030546 0x46413181170222 0x66c3c880d70bc2 0x41c29d86830a7a) (w 0x114333866f040e 0xd6433a83590406 0x81e0bd880281af 0x1ec54880d717ce)))) (q (q (q (w 0x20145f342558406 0x235a1acc07b1522 0x2c2c1ac8565163e 0x2f412a869102d2) (w 0x35c02280af01a2 0x98c47042558406 0x3c44698a8e86b3 0x2a441ac812301e6)) (q (w 0x289a1acc07b0fca 0x53c62c82630522 0x3e407a8a8f0246 0x9543f283590fb2) (w 0x80c03d8a9101ae 0xab43a489f084ab 0x54402389a51672 0x238406880bd1006))) (q (q (w 0x9844158bf90f66 0x157c12a88270432 0x956101807b01ae 0x5444d280890369) (w 0x1ec5488be71006 0xbe40448906855b 0x2d3c1678b0a86b3 0x2cdc302868f0136)) (q (w 0x1140a78aff0252 0x11e65828a8e8843 0x1ec3f28421048d 0x6dc07e82911522) (w 0x1f942108479000a 0x44c08b8a9100f6 0x2a4415687e506b2 0x3f606b820304aa)))))) (q (q (q (q (q (w 0x1ae407c8ac9151d 0x80c06b80450d16 0x80a12ac10f01fa 0x3f434582010f6e) (w 0x1d431680d7008a 0x1f6410180fd04aa 0x11407e868b0406 0x114103868a84ab)) (q (w 0x334063862d0f9e 0x80c0cd80d704aa 0x52460440d781fa 0x3f61228243181e) (w 0x80e10c826111c1 0x2db20d7c23d035d 0x62c0d7825582a2 0x86413081c905ca))) (q (q (w 0x35c48a41af8406 0xab64728dbe8523 0xd6656d8dcb1672 0x9844158515039e) (w 0x8645b680970d72 0x9840d7815117a2 0xc4a0d7c2030432 0x862210cae50292)) (q (w 0x27c44d2447997c2 0x20c401283190256 0xeaa2c4c0e1036e 0xcc440c8589003a) (w 0x25c59c821d0a5e 0x9840a88b6d1442 0x16221d5c1d50432 0x372c12a458980f6)))) (q (q (q (w 0x11e40e781c90756 0x98428a8203035e 0xbcc1b841af8432 0xd241b7420385e2) (w 0x114c418425586e2 0x864130896d0a5e 0x357418a83fe8693 0xc5607083b91062)) (q (w 0x114c1b78255072d 0xd2418a818d08da 0x20ac0af8c0d03b6 0xe5e011821904c2) (w 0x186434b85470e71 0x2e6437843ab8946 0x13cc45c83ab122a 0x13ac12a830b0766))) (q (q (w 0x6344b6846d08a6 0x80c05c80a11056 0x98417282b90576 0xc541a4418d8432) (w 0x534606818d0236 0x864130882b0046 0x35b41a4418d872e 0xfbc37842b98432)) (q (w 0x114c6de875f1732 0x20ac4b6852f08a2 0x1bc218ac20304c2 0x13ec5cc838d0fe6) (w 0x20ac48a831509ea 0x128c101821904c2 0x63415c87110142 0x42c11e80b90142))))) (q (q (q (q (w 0xa6c474870e831b 0x21bc4de42b98d22 0x184c38b8db70542 0x9843488711022a) (w 0x288441985390142 0x86413089e31a16 0xae405c818d0236 0x8645b681f30142)) (q (w 0x1f2a0c6c0b9031a 0x1d0438787110946 0x864130818d048a 0x2e405087110d22) (w 0x284370418d8236 0x35c0d780b9031a 0xeec04780a6831b 0x13e415b89d30452))) (q (q (w 0xaec0ed89e2835f 0x5345098a2083b7 0x63215cc25d0276 0x63441482b9191e) (w 0xd26414818c862b 0x5441988be50b11 0x27144fb89d311c2 0x340c0cf438d84c2)) (q (w 0x51c4f180b90372 0x337c51082bb03de 0x9842ad8539071a 0x35c3738c8f0d9e) (w 0xd2418a811b031a 0x2e454b8690833f 0x9844e28a21028e 0xaec4f181b90a72)))) (q (q (q (w 0x14e45108155181a 0x35c13089c51056 0xd2418a811b0ab6 0x67e0c6819f0afa) (w 0x23840a885390559 0x7bc62182ad93a6 0xe34510439784c2 0x14e413081511032)) (q (w 0xc5408d819f072e 0x6360c68c8f0692 0x91404b88251631 0x6340cfc26116da) (w 0x67c10c431596d2 0x2c620cfc18d062a 0xffa18ac261043a 0x38408580d10652))) (q (q (w 0x90c6b58b1909f6 0x303218ac261062a 0xca612180231856 0xca469c846712e1) (w 0x984415851513c6 0xca40ee8c0a8653 0xc5618a82611056 0xc54194cb690431)) (q (w 0xca20cfc18d033e 0x6340cf81e111e2 0x17342bc85d6833f 0xd262aa887e862b) (w 0x8642ad8cfd10a9 0x10b437d438d8aaa 0x114c19b824501a2 0x1304209836f06da)))))))) (q (q (q (q (q (q (q (w 0xe3402d87ab0e12 0xd742bc8cfd05ca 0xe362aa82190a72 0x226409d8d4f0f55) (w 0x18741a4838d072f 0x45429c80b90af2 0xd262aa834f0432 0x226414d8dcf0dfd)) (q (w 0x2eaa1c6c18d0d22 0x1bc21d5c077019a 0xdb418c83370812 0x1bfc3d284c106de) (w 0x29cc1d588eb0f56 0x1c4c309838d18a2 0x14e41a783490d22 0x8644df80d7022a))) (q (q (w 0xd260c6819f0aaa 0x1bc41c6cb731959 0xec3be83ab86e2 0x22d41d54037806e) (w 0x1bfc01b8199008e 0x50409f85910e26 0xe3437d40378272 0x6621c6c8b506e2)) (q (w 0x1c241c6803b008e 0x164401b857906ba 0x97c188838700aa 0x77424882bb1422) (w 0x4fc09c81411a2a 0x86429c81150692 0xde0c6819f0aaa 0x28202ac1dd1885)))) (q (q (q (w 0x2e401b86e11452 0x90a01bc18d01ae 0x5bc0f981b30216 0x45466382850506) (w 0x8644f1829b04c2 0xdc34581d71452 0x2efc0da4199831a 0x14e450881510882)) (q (w 0x97410c8ae516d2 0x75c5e6825704c2 0x95e0f78b2a833f 0x75c0cc819f17a1) (w 0x14ec01bc18d006e 0x9040b1885c831b 0xaac14582a918a2 0x66629e832904c2))) (q (q (w 0xa6422984250251 0x62442e810b1852 0x90c0aa8925027e 0x278c59d82610482) (w 0x1245578d48833f 0x6644f181b9033e 0x1c5c25182710a7a 0x28438886c50dc2)) (q (w 0xca464780d70172 0xa620ccc037031a 0xaa45db81a7020e 0x9040a4814f181a) (w 0x66460780fd0472 0x63419482611056 0x12412240fd806e 0x5261308b6d0093))))) (q (q (q (q (w 0x35ea0c6c53d006d 0x2c6420d899f01c2 0x90c0c684411ad6 0x20ac2aa8a790472) (w 0x3f607e803704c2 0x3f401b853b0651 0xe8c06583da806f 0x12412040fd8632)) (q (w 0x63623984c88093 0x35020ccc44b0fc1 0xd74016419f87c6 0x1e2aa800684bb) (w 0x290a12fca290059 0x3c17c42838afe 0x68e0bb81a28517 0xd3a17cc57d107d))) (q (q (w 0x128428b431184c2 0xd3e6c68a7c8693 0x20d21aec9d901ad 0x14ec643438d808a) (w 0x102657380d68757 0x36b2212c2cd0f01 0x333431b4479808a 0x5160a2837489f7)) (q (w 0x24821bac5791235 0x1604258451783a6 0x6be13581ae8963 0xb6a2a3c0450ead) (w 0xeaa16dc2d5005a 0x128c21243ab8726 0x15fe1c98d94884b 0xc640018d5d069d)))) (q (q (q (w 0xd3e5548aa71576 0xafe3a482bf06d9 0x17322c0c4dd07a9 0x3bc3094589919e) (w 0x6e40f285888b23 0x1626622803714e6 0x14e468a839718a1 0x284408d8a74872f)) (q (w 0x12442ab850105c6 0x16241cb831105be 0x14e42af855b137e 0x8642bc88290a76) (w 0xc4601b835b0652 0x155c1958d810915 0x168624881511792 0x29cc12b842105be))) (q (q (w 0x1104188880103ae 0x20a42bc870d0d8a 0x86419485390a76 0xe5212bc03706b6) (w 0x274426381b5010a 0xd6c0eb815106a2 0x153c10c8829006e 0x274450342df8652)) (q (w 0x31441718a1106a2 0xb7c4df8589072e 0x95c2a785531132 0x14ec01b835b0e2a) (w 0x864414855f0ab6 0x46c2eb42578652 0xce42bc855b121e 0xc4408d8cae8623)))))) (q (q (q (q (q (w 0x2b92188c57906b6 0xb7c67e8a730b42 0xc4405c880103ae 0x15e43848cf50dae) (w 0x1eac220844904ae 0x157c2bb87fb1052 0x86419485390a76 0x271210cc03706b6)) (q (w 0x1ddc3fa42578236 0x15f438b42df8372 0x13c463b43118ae2 0x984628853b08de) (w 0xae410c43298432 0xca62be83288573 0x155a1cbc9170431 0x48464d83ff0ec2))) (q (q (w 0x36fa090c21904c2 0x2dd4210c8e503fa 0x4844e288e102a2 0x27dc4e982b708da) (w 0xdc1ad832909f2 0xc441e0821904c2 0x98453b80488243 0x14742af855b0432)) (q (w 0xb9405c81b90a72 0x157c2ad82bb03de 0x8641308121027e 0x4862b8857d0e2e) (w 0x35e2188c53b191d 0x4fc0f7853913d2 0x344121803706b6 0x7aa194c21904c2)))) (q (q (q (w 0x1b140af832902a2 0x98406882450236 0xae469c43298432 0xca44f18a730576) (w 0x98428a80d10486 0x15f464786f10432 0x48609083110653 0x76c05c805d0b99)) (q (w 0x864130803703de 0x1104066891e83b7 0x195c0a888e10a72 0x1c5c08d85cd00ba) (w 0x864130803706b6 0x15c42be83290782 0xca429d87168653 0x4862be85710242))) (q (q (w 0x337a194c05d0ba5 0x2e40f782b9055a 0x98401b835b00ba 0x174a156c53b0432) (w 0xab62af82ad0236 0x2ffa278c2b9072d 0x1c4467a87050ece 0x3fc10c8515006e)) (q (w 0x3fe09086970a82 0x2d4c0a388650171 0xab407f8049007a 0x157c2ad821904c2) (w 0x186201ecc8f0242 0xf601e8121022a 0x98409f85391441 0x52427882190292))))) (q (q (q (q (w 0x10844e940ff8432 0x9145b6803706b6 0xe5a090c21904c2 0x8645b389e30552) (w 0x5440908396855b 0x1d0455b412183de 0xaec27844218b9a 0x9845a98a7313c6)) (q (w 0x98409044f18432 0x95c090c2b90432 0x51c0ed88b084af 0x11412b839701fe) (w 0x311405087110d22 0x6e401e82b90242 0x217a07fc53b09e2 0x284362821904c2))) (q (q (w 0x48607f803d129e 0xf6c3788b991929 0x8046a4869108a6 0xdc254823d040a) (w 0x253c05087170e22 0x98449e80ff007a 0x55431a898d0432 0x9844a780a10242)) (q (w 0x48607f803d0432 0x20645438bcf14b9 0x5445ba88e10292 0x486090821904c2) (w 0x52621d876d1a51 0x1c5c08d87410809 0xd6c4a780a10e22 0x76e07f803d006e)))) (q (q (q (w 0x2f4454481c906b1 0xd6c5b6824503b6 0x98428a8ab1006e 0x484005800f0432) (w 0x12a40a384208243 0x1a440228711006e 0x4840a8894f0142 0x49a0edc03d01fe)) (q (w 0x15140758419099e 0x16e44748c531726 0x184c138870f0542 0x8ac34881db023e) (w 0x1c5c38882190a2a 0x4840a8894f0142 0x325a075c0ff007a 0xdc1ad811b16ee))) (q (q (w 0x28438b82710e22 0xf407f8151129e 0x4840a682ad0372 0x15544cf403d81d6) (w 0x311a075c219007a 0x38429780eb0772 0x8e41218d6b08ce 0x98428a8ab114f2)) (q (w 0x1762075c03d0432 0x1cca07fc05d0236 0x155434e80ff071a 0x86401b80eb007a) (w 0x2862b980a08243 0x11401b811b12a9 0x51c09080a10d22 0x3fc16f412181d6))))))) (q (q (q (q (q (q (w 0xdc2568d3505ca 0x284399869d04c2 0x3fe10c803d0aaa 0x14540ee81e11b95) (w 0x49e01e821904c2 0x49c4f1829b11d1 0x1a7439980ff024f 0x3ac01e85550142)) (q (w 0x8640908b6d03e6 0x2db40f981268143 0x48410c80eb0d22 0x262417240ff8142) (w 0x1a4413080ff1a6a 0x46c2e6805d01d6 0xdc05081210432 0x14fa050c0a10e1e))) (q (q (w 0x131a07fc129040a 0xffc1828a7510ae 0x90c238896d01a2 0x310460c880f044a) (w 0xdc1ad81b31126 0x46c3f785151562 0x75c08a887d0232 0x155407580a1188a)) (q (w 0x48601e821904c2 0x27441ca82fb01fd 0x30641cb8197098e 0x42c0378243048a) (w 0x45443e8121179e 0x31140eb87ef0236 0xdc1ad80eb0142 0x86401e855504c2)))) (q (q (q (w 0x10ec5d988e2806f 0x34a420885ee807b 0xf0421d843907ca 0x34c06581348143) (w 0x3ae0a884608197 0x3fe0ab815f1ac5 0x486525816714d1 0x16fc2e087bd0bb1)) (q (w 0x55e0af8934824f 0x1e620cbcb7b0e15 0x65c2e241db991e 0x199a10cc6ed0e72) (w 0x94439b4239935e 0x173211ec67d0d5e 0x2e3c38b4127824e 0x98620886ec84af))) (q (q (w 0x1a72138cabd0d29 0xab640486050546 0x2d62130c2610dbd 0xde45b042b983a6) (w 0xe9216fc4b9096a 0x3843f24359907a 0xe36609873c81c3 0xe5e0ea826b14d9)) (q (w 0xede1db87471439 0x5a60b480370425 0x1a8a1dcc3dd1201 0x10ca20cc6af06f2) (w 0x74c0c6442186f2 0x11c6027843a831b 0x83a25ac16f1579 0xd542614097812e))))) (q (q (q (q (w 0x12e643084c886ab 0x133e34b849f0d29 0x13c630684a50c2d 0x1476306829d0d45) (w 0x163a2a9c8171229 0x129461f457183c2 0x16261be8a508aef 0x1e841b780411b25)) (q (w 0x99c06040418eb6 0x143c29e81308183 0x174a2dcc9150b43 0x17162e6841713be) (w 0x16fa310c4cd13e9 0x12942b9859b0b72 0xdc2de83390b9a 0x172404087ee8b73))) (q (q (w 0x238c0c683e51222 0x16d421c83731a46 0x2aac2df81d70232 0x173c01b85b9008a) (w 0x105c2b9854106b6 0x29522dac5c50b9a 0x10b42ea45b982ea 0x288c2e483390a7a)) (q (w 0x2eec59685bf0b76 0x17522e2c415008a 0x16fc2de850f0a7a 0xb425289151b9a) (w 0x23ea2e2c5b50b8a 0x5622e7cb5506a6 0x2d7434141598a36 0x359467b451b8bfa)))) (q (q (q (w 0x5c411689148c6f 0x19262b98542845b 0x154e031802d0aa5 0x143c2a984411551) (w 0x43c26685030cd2 0x193e29389148aa7 0x154c3f28063005a 0x6922a9c6690a1e)) (q (w 0x6b405c86ad094e 0xfc0958d59028e 0x16c350806302de 0x43c26685530a06) (w 0x1aa460d86ae834b 0xa6c5c886b31856 0x2bd435a86a70da2 0x58414c821f0a76))) (q (q (w 0x1ab43588c050402 0x108c35445038a7a 0x10f401686a70da2 0x10f63e680650b82) (w 0x10f2281c77d0a06 0x3443be850313f6 0x34429e86b1034a 0x2d540af8c4a834b)) (q (w 0x5b419a415f914a 0xcd61f1876282db 0x315a21ec0751455 0xc401445038a72) (w 0x1f3406688710182 0xc740aa803706b6 0x1acc502846d08de 0xdc31386a50a12)))))) (q (q (q (q (q (w 0xc61f18b9e8053 0x2202060c07911a5 0x1ab4016835b01ae 0x30405c4553806e) (w 0x189c1ad80d70aa6 0x3346d340c1806e 0x194629e8dda8aa7 0xdc31380290182)) (q (w 0x3061f183c48053 0x1c5a32dcd7d0d1d 0x197e34887110ac6 0xc74001807714b5) (w 0x19c600e886c8cc7 0xb42bc857319e9 0x1d2625485368df7 0x23023a8c4230b6d))) (q (q (w 0x129430647578276 0x11640b58bd28eb7 0x1d7e24f861682d7 0x12be2b984af0a91) (w 0x1d8606780c90b55 0x22823b1c25318dd 0x10bc398476d80d6 0x1f2e19c859a8f03)) (q (w 0x8ac67d850b0e62 0x18fc51f888a8f9b 0x33c3ea8aa90436 0x4440898d1a8f9f) (w 0x156437587cd0c3a 0x37cc1b747cd8a16 0x25442ac87cd0632 0x84c28781310a72)))) (q (q (q (w 0x1f36285822b0a22 0x142c3e6853d0d35 0x8ac3f5850f0262 0x143c29c81308f9b) (w 0x1d8452385aa8fc3 0x26ca3f9c07700e2 0x4c43e68abb09c2 0x8ac28882130a1e)) (q (w 0x15644a884228ff7 0x1f343f986eb0fd6 0x1444109850f0262 0x200611587e10a16) (w 0xe8c1ed830d06c9 0x175c02f87610b56 0x16c2b087fb1002 0x1f343f986eb0672))) (q (q (w 0x1444109850f0262 0x8ac67d850b0e62 0x17440e386ac8ec3 0x12b402783608fe7) (w 0x181a1b0c35b0ac2 0x2e41168dcd0226 0x15942ac81e503b2 0x2b323fdc1b90ac2)) (q (w 0x140c2194801887e 0x143c09885590d52 0x12144b183730b62 0x135c58c824908fa) (w 0x143c098856103ae 0x10fc19c81b907ba 0x10cc40080b88867 0x3c409444338aca))))) (q (q (q (q (w 0x75c087812301e6 0x366c113802711ca 0x1fec219845908ae 0xfdc1ad84670726) (w 0x10ce11585110426 0x11f62ac8bb10875 0x11f40f2851b0d69 0xfdc1ee84330e2e)) (q (w 0x4c41ad85390372 0x8ac28882130a1e 0x28c435641e58ec2 0x77461f44338e1e) (w 0x1ccc2198d6511ea 0x119c1ee853903ca 0x79628781310ec2 0x10ce0dc8b8f0d4d))) (q (q (w 0x359447a81dd15bd 0x79429c870b0866 0x143c098876108ce 0x359447a805483cb) (w 0x28c4351405588ce 0x1b7c29c86ed00aa 0x27ba02ac3dd0dc2 0x10ce1c989e11572)) (q (w 0x1b8c23ec5cf13dd 0x11f202ac39300aa 0x10cc02a81e5179a 0x4c411585110426) (w 0x1563b083930a1e 0x173c18584d71391 0x16044e441e58726 0xc964bc830b064a)))) (q (q (q (w 0x18dc26e8173127d 0x119c3fb84371292 0x302a219cca702ca 0x10cc22c8d9b039a) (w 0x1fdc21b8ca702ca 0x11140f2844508ce 0x1d8402a897d1292 0x4c411585110426)) (q (w 0x1fdc19240558a1e 0x173c4f7897d1292 0x7962338393179a 0xc966058c071149) (w 0x1f5455384c10af5 0x8c51c44338632 0x11f65538aa91306 0x13a228dc2550615))) (q (q (w 0xf5c104c5310412 0x14d22bdc39f09e6 0x10e2239c47313ae 0x32405645818ab2) (w 0x2de236fc4e1025e 0xf7429c87f78ab2 0x1b7a3fdc50f0262 0x111c6ae807700e2)) (q (w 0x156408984708dbf 0x1fec1ee880180aa 0x84c3b083ef0dbe 0x143c098822b0a22) (w 0x1ce40e385d88ff7 0x15942ac8c6f05ba 0x2ae403d8d5c838f 0x202614f8c1a900b))))))))) (q (q (q (q (q (q (q (q (w 0x201429c88010fed 0xfbc1ee850f0262 0x8ac28882130ec2 0x167c2b186269003) (w 0x44c3fb48178f3e 0x2ae41a747f787ba 0x4c429c87f6869f 0x20041a784710a1e)) (q (w 0xf7402a85590ff6 0x1444109876107de 0x228c54144718456 0x237c30981130b9a) (w 0x1bfc29c87171b6e 0x1c4428781310ab2 0x1c5a238c47100aa 0x44c4c847f78a72))) (q (q (w 0x1c4437087551076 0xc6412a47558dfe 0x1c3c354830b0eaa 0x146a3aac70d0fee) (w 0x172a28dc3191572 0x228c4ed86110226 0x172e14f83791836 0xd823fdc6290c2d)) (q (w 0x18c402d80690672 0x4542814361951e 0x4c42e589df11b6 0x20f428d45cb8a1e) (w 0x44c6c980730436 0x20064ee88db04c2 0x13c08988590c19 0x144410985590436)))) (q (q (q (w 0x86e1b980550456 0xe1410d895b151d 0x121c2e588010b02 0x280c4ee890d00aa) (w 0x4c43b089cd08e2 0x8ac28882130a1e 0x22e41cf851a8437 0x5dc22981b68ab3)) (q (w 0x13d43d98145127e 0xf5c1ea820902e6 0x826037844516ca 0x8222c0cc8d0f65) (w 0x15643738339054e 0x1c142cf841100de 0x277448680550436 0x4c413f89cd1406))) (q (q (w 0x8ac28882130a1e 0x41210dc76108e2 0x21c13982a78442 0x3cc0288111022a) (w 0x1bb42988cdb0c3e 0x8242ac84d905fa 0x1ce4385879f0f26 0x280c4ee80550436)) (q (w 0x15ec1858b650336 0x1d844e6844504fe 0x14441098471121a 0x14628781310456) (w 0x1bc2ac89df0dc9 0x1443968ce30b5a 0x15448689dd1406 0x84c2878131139a))))) (q (q (q (q (w 0x1d84238822b0a22 0x1bc2c0875480a3 0x9fc2bd8b6500aa 0x14448689cd088a) (w 0x84c28781310732 0x11c43b0822b0a22 0x16b41b0862c810f 0x280c0438d930437)) (q (w 0x4c4238890d13ba 0x8ac28882130a1e 0x14602880550e22 0x22e4104821b0b3d) (w 0x24344ee8a0300a2 0x9fc02a876108e2 0x1444109850f0262 0x113c1ea40518456))) (q (q (w 0x14e402884e109ae 0x143c09884710ec2 0x14611585110426 0x944f38293048d) (w 0x11046df891f000a 0xce420a8402810f 0x27a2104c65d0c02 0x247c01080250e42)) (q (w 0x246210dc15101d6 0xd8603182cb0bb6 0x200c0b7817b04e1 0x114066812f00de) (w 0x11045eb843f01ae 0x138c3db427182a2 0x9c61b0844104e2 0x113e330853d0edd)))) (q (q (q (w 0x113a138cbbb04e2 0xd6c5e4444f9776 0x20461b44d981ae 0x1edc10b8cf08ab3) (w 0x840128941036a 0x156448f892f12ae 0x54407587890892 0xd6c1b08271089e)) (q (w 0x156410d427181ae 0x35a1b0c0d706b6 0x2eec329839b0412 0x82613884cd06c2) (w 0x19745dd835d0cad 0x196402d80650b76 0x344602824502aa 0xd843b782090102))) (q (q (w 0x110413884cd1776 0x19d2104c271099a 0x16c0348b2d06ba 0x18c16587dd0cf6) (w 0x24643ee863d0412 0x265c48f444f8412 0x11840db802502f6 0x115c472893e8af7)) (q (w 0x1fc460d86748b03 0x157c05f8a4d0b02 0x19ec59082a3082a 0x113c085857b0296) (w 0x19b413884cd0882 0xd6c48c80630596 0x113e10487dd01ae 0xce4227842d0425)))))) (q (q (q (q (q (w 0x82459084150cf6 0x18c16580d704e2 0x1f8c6f48b2c8413 0x82406b855f0226) (w 0x3604085820684e3 0xd82103c1511032 0x10b629e83618882 0x113e097807514b9)) (q (w 0x113c03784b51005 0xd845eb84d9087e 0x1140a880d70d2a 0x16ea25ac42d0ab2) (w 0x2eec0898cb90812 0x8261388209096a 0x104465c842d0d21 0x82602282710412))) (q (q (w 0x3112138c9df0d21 0x108c5554409925a 0x45408d89bb1076 0xdc06b85410abe) (w 0xb84488442d8412 0x43c08a884e896b 0x2042b344d9819e 0x24ec23386968ab3)) (q (w 0x1a4434a80d708c6 0x82c5a24581808a 0xd6c262811b031e 0x82e0e4803701ae) (w 0x160410584210d2d 0x2b7434884111616 0x9bc040826304d6 0x11401b842d0abe)))) (q (q (q (w 0x1a42105c20901ae 0x237408d85c50ad6 0xdc06b8bd50c0a 0x1a541058209085a) (w 0xb1460a4263808a 0xb92162c03715ba 0x35c1bc863b101e 0x82c13182c50d2a)) (q (w 0x1141048541085a 0x1fba131c0450d22 0x98c34b81d719c2 0x82421680450a82) (w 0x2374138420b8416 0x82c2338697022a 0x82e022820901ae 0x1a443028d191479))) (q (q (w 0x82402281150232 0x46c202420b8416 0x98e10480d706b6 0x45441d81b913be) (w 0x9c6104854101ae 0xfb404085350e61 0xb161ee870f1b0a 0x4058802b01b1)) (q (w 0x2340768101054a 0x71421784030a92 0x19d431986c304c6 0x121c4ef85cd0c26) (w 0x110c23182c50672 0x46408d80d70abe 0x150401b81151076 0x15a446a402b8412))))) (q (q (q (q (w 0xd6c08d84ad009e 0x174206cc20901ae 0x3640e2c70f0ad6 0x45441d811b01b3) (w 0x160a202c2090a82 0xac1628249090e 0x4642af840508c6 0x8242a081151076)) (q (w 0x10e42f8402b84e2 0x45441d81190abe 0xd6c08d84ad009e 0x9c6104854101ae) (w 0xa9400080b101b5 0x56c04680ed0202 0x98c21784030a92 0x184c33a86330d86))) (q (q (w 0xce424389df0b9a 0x20ec08d80d70abe 0x8242a08037022a 0x71422182710056) (w 0x150408d81151076 0x20ec08d80d90412 0x61048541022a 0x46c06b85b50ba1)) (q (w 0x35c2af84230412 0x8242a081151076 0x46c06b855f0ea2 0x8242a081151076) (w 0x20ec29e8ac68057 0x35c3878339022a 0x8242a0820b0056 0x2c60b18afc811b)))) (q (q (q (w 0x27ac3f78afb096a 0x75c04682130102 0x10b4015870d0e22 0x8242a080370416) (w 0xda41ca40018002 0x14f422089f90836 0x9ea015c17514aa 0x2954042802b0232)) (q (w 0x2bec1a98175181e 0xae01b84c50992 0x2f3425a826915c9 0x2362a08d22810b) (w 0x1ed404687eb0f31 0xdc0008b691036 0x119c08c85410056 0xae08d85410056))) (q (q (w 0xa2c55a87cf1239 0x1ec3e387b514a6 0x36d448a408d9876 0x1cc424f8045095a) (w 0x4c458d40d98d36 0x3b6000891481b7 0x4060a98075036d 0x1cf20adc0f90b39)) (q (w 0x71629d87070002 0x1a62104c53b0e79 0x60c0e2c045038a 0x4c412e89148307) (w 0x129c3974263838a 0x9c60e28131122a 0x1c4a152c31d0b39 0x198413882c584ba))))))) (q (q (q (q (q (q (w 0x101603b84d884e3 0x1752104c3330411 0x10ac52f87351246 0xcce12e82710dd2) (w 0x2e1c19988430ce1 0x1d406780230df2 0xcce05d825d04e2 0x32437c8b870411)) (q (w 0x2ee199859d0176 0xf8c06f8ca70e75 0x1cd451f86f90ace 0x11041ee849f040e) (w 0x4c448a82710e5e 0x2ec104825d038a 0x36e0e280da8177 0x272a05dc0bb04ba))) (q (q (w 0x81e235814b03a6 0x2bea015c1d70055 0x130439a4209834e 0x17b424f867108b6) (w 0x8c012872f0882 0x1c4a011c271167a 0x73456b40bb8176 0x17b424f8735040e)) (q (w 0x81e13884410e5e 0x714142816f10ed 0x1c1a199c2710542 0xb14199842181de) (w 0x1ec39e86990c36 0x30bc1b7433384e2 0x1c4c1c6843906e6 0xccc35881d7036a)))) (q (q (q (w 0x1cd4138807b058a 0x1c1c1c688888667 0x9c403d836d066e 0x12c092442d8c36) (w 0xa1420381870066 0xd6c0cd87070206 0x17541c682710842 0x60c24f842d0112)) (q (w 0x1cf430d82a1058a 0x5bc21082848067 0x1ec19980330366 0x1a6430d82a104e2) (w 0xb1406d40338e7a 0x1ec13840338066 0x9fc08a80328097 0xce24d86b10a82))) (q (q (w 0x36bc2f6845314ad 0x364a06dc2710992 0xf8c55686f90f0e 0x12c00381b30e76) (w 0xf7413886d306b6 0x49605986f88207 0x2bc08888a10bf2 0x54433f8ae10466)) (q (w 0x12c1c381b5028e 0x4c439180db0bda 0x36e4058271038a 0x17e411987d50249) (w 0x148c08c814708c6 0x4c40258103036a 0x92401b867f038a 0x17b438984410fde))))) (q (q (q (q (w 0x1ac413885550e76 0x155a025c29b01b6 0xe2c442841d09fa 0x40e58a867e81b7) (w 0x1c8c25f80db0bd9 0x74c0e68ad70da6 0x350c33f40db84e2 0x13e410e8b750e76)) (q (w 0x9c40e285570446 0x49444e841c824b 0x75c35886d30e46 0x9c40e981cd15ae) (w 0x11043c48102824b 0x36c09284bd091e 0x6e40eb86b11016 0x714142829b0096))) (q (q (w 0xcc39e827f04e2 0x12e16283450067 0x36e09c81630625 0x9fc389825d1639) (w 0x329a081c04b0e6a 0x2e1c1f1873b04da 0x119c27d412587ba 0x2f44704183832a)) (q (w 0x8762338c70830f 0x1ac437c81251329 0x1cd440181d70866 0x17b424f807b040e) (w 0x98c13884410e5e 0x19fc4b586b0824b 0x1ec39a880303ae 0x9c439785ed093e)))) (q (q (q (w 0x17e40dc826304ba 0x49430d8111040f 0x2a4a081c10302de 0x1ec3f280f9054a) (w 0x9c405d87d90bda 0x2ef42b3412584c6 0x28fc077861b0222 0x1a6408180e90fca)) (q (w 0x17b42208271024a 0x98c397849f0e6a 0x1f94011859d0e0e 0x1a6408180e90bda) (w 0x8e1318271024a 0x2c05a8875040d 0x9c42f687e50046 0x1a6408180e904c6))) (q (q (w 0x10840254023824a 0x186c13887c702de 0x206c0ad87e48207 0x132205dc2710176) (w 0x21cc358415b9156 0x40c07482c9022a 0x19fc05d86990096 0x127c55681510e6a)) (q (w 0x5bc0da81470e5e 0x71409887c700f6 0x17e4011826304e2 0xca025c2630bda) (w 0x127c3e3873502de 0x974138872f0bda 0x49434c802304c6 0x186c09286990842)))))) (q (q (q (q (q (w 0x115a011c04b0222 0xce47d846706d2 0x692011c0230e25 0x1a8a025c0371626) (w 0xda426340bb80f6 0x2f440a8816b01d6 0x1104031802d0c9e 0xd92081c0370c96)) (q (w 0xc3435686a31606 0x49601b864b01d6 0x40c28a82150f15 0x1ab4031802d0456) (w 0x492081c0370882 0x40c2b087ed154e 0x54402d81a9176a 0x40e01b864b0882))) (q (q (w 0x3ac0a888e51671 0x2a9c5d086a4824b 0x14543c5849f024a 0x1ab4031802d0456) (w 0x192c0a884410046 0x22fc3274125806e 0x2f4c3f381318982 0x2c02389e7024a)) (q (w 0x40c0da8a5d19e2 0x1aac031802d1992 0x192c220878902a2 0x2f02081c293006e) (w 0x1a9435985e507ce 0x2bdc540825b04b2 0x49601b86a102f6 0x60409a80b7118d)))) (q (q (q (w 0x11c09840b7806e 0x5ac3f380b70656 0x1e243508063005a 0x2dd40128941024a) (w 0x3ac18681030f6e 0x192c0a880230882 0xcac2924125806e 0x1aac12d8cf115ea)) (q (w 0x2dd44a087b702a2 0xdc32584410206 0x192c0868103824a 0x73457a8ad9006e) (w 0x5440d886a117a6 0x40c22089570242 0x1702086c0370c96 0x1cc03086a30692))) (q (q (w 0x14543c580c70c4e 0x3ac186822b021a 0x200c02d844112ae 0x43601b864b0206) (w 0x1abc2e083490175 0x85c57a82b90396 0x16c08688e10f6e 0x40c40181b10242)) (q (w 0x1aac22080eb061a 0x2ee01b864b02a2 0x54405d803717b1 0xae2081c0370c96) (w 0x4365ba8bd103fa 0x7c46b88165047d 0x6d440181890176 0xdc32581510206))))) (q (q (q (q (w 0xf9c5fd88d68243 0x179445a86a50a12 0x120a092c047015e 0x1df448f843f1606) (w 0x10c09285270d46 0x1acc0b786ad0006 0x1aac0868259162e 0x74c57a81fd0f6e)) (q (w 0x6d440181890242 0x192c05d81510206 0x7f43db8b07006e 0x62409081d315ea) (w 0x1a840818803036a 0xdc05d864b02a2 0x1a9c55e86a28207 0x200c0b78047116a))) (q (q (w 0x1edc3568d4500c2 0x96c0a8816b087e 0x2bd405d81fd16ea 0x192c0ec81cb03a2) (w 0x1a92030c103006e 0x96c35980611416 0x2bd424f81fd16ea 0x7640e581d10d5e)) (q (w 0x1ab43258063005a 0x18608180bb006e 0x1ad205bc53d016d 0x2d5429c86af1096) (w 0x1ab405b825b0332 0x1edc293816f17a2 0x814540891f087e 0x6c419580bb0c4e)))) (q (q (q (w 0x5440da806d0d42 0x192c081806100ce 0x282c35940b7806e 0x2a0435280b704ca) (w 0x1b43138527040a 0x6c40da832b00ce 0x2ec081806117a2 0x18c016864b02a2)) (q (w 0x14da030c0370d42 0x30ac1614067894e 0x2ee0778606816f 0x2bea081c5af0eed) (w 0xdc0eb8ce1175a 0x10618c80408243 0x36c45c18a0f00f9 0x3444b441258782))) (q (q (w 0x103420785948263 0x17ec2aa85f68313 0x15cc2fe85790afa 0x6a62c285bc834b) (w 0x71633e857d0ce9 0x30c20d2c1a50be1 0x173438886e10e82 0x9ac11441cb8172)) (q (w 0x1c142be86fe83a3 0x17dc059867c83fb 0x17bc1f38708840f 0xc341e583cd0736) (w 0x1c4410385a2842b 0x340c2be8a9e847f 0x96662289bf0aaa 0x976387857d0df5)))))))) (q (q (q (q (q (q (w 0x96434885731a99 0x9740b8819b005a 0x31442b9864484b3 0x9c629e802284c7) (w 0x98a152c31104b1 0x14ec5b442b98552 0x14f412c42c584b2 0x9642208d9a84b3)) (q (w 0xb142aa819b006e 0xae212cc02d054a 0xb2152c02d0556 0x15cc34141a5834a) (w 0xae601680370cea 0xf5a162c1b91ba5 0x15e434d431189be 0x15cc34e43338d22))) (q (q (w 0x23d422043458d22 0xd2601b84671b36 0xd960168b690336 0x13121b4c46716d1) (w 0x9742ad847f090a 0xdc6cd8637087e 0xb45b482590336 0x14fa1b2c36906ca)) (q (w 0x47468a4369899a 0x155401b813f0272 0x1b142bc86d6823b 0xe3629c80228717) (w 0x1ffc0d28b7310f1 0x69601680370426 0xb21f3c2b71685 0xaec1f344078232)))) (q (q (q (w 0x101455442bb805a 0xdc13f825f0336 0x97e2668441005a 0x155412f81a51901) (w 0x6961b28407005a 0xcca12fc53906c9 0x97c01181a50a76 0x6961b2802d0aaa)) (q (w 0xb402e811b0629 0xc562ad848084bf 0x96418a83391901 0xb42aa825d034a) (w 0x964162431586ca 0xd942aa81a504be 0x183c64042c5805a 0x155412f855b098e))) (q (q (w 0xc5424282c5005a 0x6960d2836504ba 0xb40f089610f55 0x1a5c2be869083c3) (w 0x18642be861284bf 0x337c2be8c50858b 0xd964f28458862b 0xf9e370857d0dcd)) (q (w 0xa1a202c0ef03f9 0x1014143440f81de 0x7d408a8287858a 0xb412c85390046) (w 0x69429d825f034a 0x6940168037038a 0xb920d2c1a5191e 0x9ac18a4259842e))))) (q (q (q (q (w 0x9bc13582628843 0x9bc210442d805a 0x23453a426f805a 0x155c1a8830b0236) (w 0x1fbc01b82690446 0x13144e884c7179a 0x2e441481d70716 0xd46016855f034a)) (q (w 0x7841a8840704f1 0x2e441487ef006e 0x786016855f034a 0xccc5da8d9d0045) (w 0xdc3ff853b0a72 0x7843f781d70492 0x157c0d280b9005a 0x9ac4e941e19052))) (q (q (w 0xe2e08a802c86a3 0x9240e28d9d0361 0x72401b855503de 0xb42af81a50172) (w 0x155412f802303c2 0x72629c802d03c2 0x7140fa838b050d 0xb401b81e10aaa)) (q (w 0x7240b785390046 0xb40f0855504be 0xc344d583e68393 0x2014049804f07b6) (w 0x6bc1dd83ff014e 0xe5c2aa838b03a2 0x157c0d280b9005a 0xf9a053c1e109f2)))) (q (q (q (w 0x1f9402d804f0e9e 0x25c107809b021e 0x14bc0fe8331014e 0x13e429c83510232) (w 0x7241378315072e 0x2e460a80370ab6 0x155412e855f034a 0x25e29d802d03c2)) (q (w 0x84a053c3dd0795 0xb8404b41c991a2 0x52c5da41d1805a 0xabc41480db098a) (w 0x69405c81d1005a 0x36e04b82bb0abe 0x25c29c8b890045 0x36c2aa82c5080a))) (q (q (w 0x36e0168097057a 0xdc3ff85550389 0x97a06dc0db005a 0x25c15780db0aaa) (w 0xabc06d8333005a 0x2da404bc02d012e 0x7160eb8c8e81b7 0xb42af81a50172)) (q (w 0x25c64741d1812e 0x10b426b818283c3 0x20bc61387850a5a 0x173c47d839513f2) (w 0x1f1c06d809708ce 0x7840d9811b0216 0x157c0d280b903a2 0x10d413141ef805a)))))) (q (w 0x78404b802d191a 0x23c415241fd81b6 0x2e401681d7012e 0x97606d855f034a) (w 0x97612e82810689 0xa6c0c581fd0046 0x25c15c81ef02de 0x1fd83c2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(3,1139547611097399374),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,98531512969642047561089096),(12,98531808126558274660712520),(13,109412682498185),(15,833264349032538255),(17,1982578),(20,7896138809285666750528),(21,8892199941072168656987),(22,1572993),(23,977373488317800582),(24,66526963753040),(25,9187564040476259909775),(27,1581239),(30,76169927396920721639481432),(32,972895730972352706),(34,516155),(36,1121499123901980838),(37,968376736503873600),(38,71333560175304735051579531),(39,131955220938833),(40,96215253868599),(41,9334975834338937225364),(42,132499137585207),(43,111611974221965),(44,40047192331988312521137636160897663115),(48,12281446446),(49,12885426239),(50,968374534997680271),(51,105561035989039),(64,14429921343),(66,596745436506224711679658492057),(67,8929188015257660252326),(70,614091105863295481296629129368),(75,2072705),(80,9297843630668228780112),(83,977345996164481046),(85,4243161012903638130713),(86,118211594543254),(88,8597034021494373867689),(91,76171514199743421360849076),(92,11677450286),(93,7084252335878412132379),(96,4464643543925894299718),(97,101167351947411),(101,7932973750639742083210),(107,639039),(108,9150422798818159280241),(109,2031745),(112,977394930338185369),(114,5050852365374812762992500056113287),(117,124258102993071),(118,576529479699906651),(123,6936818045461833425043),(126,1094492920844050579),(127,9298244480727046742150),(128,11745443975),(129,72542633375179229123436558),(134,8966203112689713471663),(142,1139543209829310621),(144,76171477306277264442646680),(146,534855083486380604860457410698),(147,9298023806542314602512),(148,873790146729820294),(149,873792345753075846),(150,873796743799586950),(151,124804368777350),(152,65289927183385072128098383),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(162,8412526041763293757582),(164,5111697104400939132916378112753726),(171,100617193595030),(172,13282191719156867989543),(173,8892267506061763010702),(174,576525631073271855),(175,9187564045975093166254),(180,14362820694),(181,1117024664151335078),(182,128102769434758),(185,118761685926041),(190,102266259734699),(191,95669055742090),(192,102266125508746),(193,9187564040476729917613),(194,576525628791570479),(195,101167352111257),(196,117269494288334069109948482),(198,1121528812326477993),(202,136905372598445),(203,138546787246155),(204,130304208887976),(207,4464643554371925893176),(209,132502896615563),(210,1056815),(212,6715263423305535389750),(215,626472922631931891616528400535),(221,819754099772031030),(222,6715258910908740976686),(225,4612194984014454841361),(226,1135013220849148033),(227,76171181721460790237028408),(228,64684246486706275924533303),(229,72543150019141625260261418),(232,1450113),(237,9298239990317800226878),(240,1966209),(242,1121529914053025968),(244,594269858843580798572375916678),(246,1080969475564880016),(247,1392769),(251,136904365957321),(254,14497063041),(257,13893132430),(259,8855256894083166822423),(260,76171219011296498371879079),(261,102262970736703),(262,1089973376486105234),(263,1089973376620322962),(264,927827291252809756),(265,14362787926),(266,74960743304860367497912342),(268,1135039061318139918),(269,8929242062852778811567),(270,1135044011469701291),(275,100067437764751),(278,21270183506138260232078243377550065711),(279,316950433084579427643176747034),(280,517946396499173398),(284,9150449853955188408377),(286,9150666030035837517881),(287,72542264476330953554985047),(297,1116998272919207993),(298,113813212414094),(299,1134959887018057776),(300,869298094323687600),(302,623994624553913727397021540394),(304,1135020362305347662),(308,8892199941622327533721),(312,1532018),(315,1116998273120780440),(317,1116994424628682904),(320,517946946456313898),(321,62126769537071),(322,32989308600346),(324,1080959577744998449),(325,96768768565387),(327,97318457401482),(328,70376663924814),(339,66497856887841766803456140),(342,1135009371148263485),(348,16912490550),(351,71637267482341324170477710),(356,10335928343),(359,118209782366271),(360,9298023757610624966720),(363,4722659249834531618863),(365,35738289143856),(367,5111761493603480514970169058795568),(380,62128917282833),(382,133605495595214),(391,9150675063626324959439),(392,9039877491847176020118),(393,837766299459616934),(395,136903627710614),(397,4243188036150669828125),(400,963883583378350214),(402,9187564041573959565480),(404,8855085735304879267855),(405,96768768655499),(410,114907086069847),(413,1044959372726878408),(415,130305953980587),(416,13691871370),(417,968382784086392978),(420,9298280541960933908654),(421,121510464979151),(423,8338896711798727557294),(426,132506722214096),(428,8855401041713345740944),(430,3948040130969706045454),(431,360331405865566222),(432,133053189316671),(433,495439944778039310),(434,1044959370579157166),(436,16912957555),(437,76473745672688416541237442),(442,563016480385073181),(443,7158178974346683555903),(447,117269494288329120636485649),(448,576514084792098841),(452,7637740268269295714439),(454,2072690),(456,8892357580805304238225),(457,16712081603),(462,4612122903329330552849),(466,117661972979858),(467,133055135768722),(468,133055269986450),(469,136905372426409),(475,72846340947973834647601346),(476,119303521927233),(478,10268172335),(482,531473140380483654),(483,396364601467912214),(484,531473140380483606),(486,531472590289027094),(495,123314123386405015691821122),(496,68725987016733),(500,7342335629320457478166),(506,8412692696941886718105),(509,9187505488733100589209),(510,119309226336310),(513,50583642456138),(515,1253505),(516,102266796621887),(519,409860005039521821),(524,8855365002463449587776),(525,136905372745926),(526,9335079443521531822237),(527,3947959051882494025745),(529,576514084792033297),(530,508942495175229478),(531,4243188036150737166358),(532,623996740801408964641623384151),(533,62128917250127),(534,1135044007711572097),(536,4353827965996922167366),(539,1121529914053034165),(540,70375254491216),(541,70375254458448),(542,11812593799),(544,1982691),(546,16711983320),(551,8375659575213236043914),(558,133056477839526),(559,127557778923686),(562,15906513073),(568,119304998051895),(569,1121528812863619241),(570,1117024664621220008),(572,3947959048583220944910),(573,1121496924475957398),(574,68917110614742911228952744),(581,9150688575523980214422),(585,914281307998478365),(587,132506520658095),(588,138554573168812),(590,138554371711148),(597,14352071353534306172974),(599,37783101327070711194812465),(600,35667481079689765741641784),(601,1135039612819472587),(602,8412584596256037658792),(604,596749969572003694444901466168),(613,1085495067303846033),(615,131953878491194),(617,37783396506510983476994098),(621,9150548929847785488473),(626,105563652882448),(627,977344347165614150),(631,8929061901823307538601),(632,113260167553052),(637,1044959372726902990),(639,1135043461982863572),(640,1117027414004367540),(641,1094480269077618752),(642,1135043461982617785),(649,680108420758126662),(651,8892348574705359642793),(652,4612231019409416134716),(653,7933054828628986577038),(654,7600923335263932358715),(659,113262583472192),(667,105561036013615),(675,55313890847087888066633754),(678,4058770143805837008938),(681,113811735658631),(682,139104932995265),(684,6826115045977733816383),(686,100615448510550),(689,563012080190840879),(691,963870386017198219),(694,968374536943911051),(695,544971293200973879),(696,132505111371945),(698,13825335386),(699,810742502201876559),(701,559611164594881007604934566030),(703,9187564040476931309774),(706,62128917250065),(707,15089887040847405711394),(708,38689795687284129890050065),(709,3187015),(710,9187564040476729917640),(711,132505111232681),(712,702614324535320603),(713,80273610948675),(715,941311152100073542),(716,14942313105852063088706),(717,436899196600541213),(719,1080944184179867760),(720,12550332471),(722,102814740168732),(724,6899906537418346700947),(725,1116972981198831736),(726,80273610948714),(727,1080969473349263407),(728,562985691509096496),(729,544971292731129894),(732,1085470326278955150),(739,105565331505198),(743,136905372573872),(750,684627416971264024),(751,139100435202102),(756,9298280542513307254996),(767,68725987041368),(773,9187496480434535473299),(784,9298280541962477576307),(785,819735405792378934),(786,837749804301860922),(788,436899197137412125),(789,517964540790104090),(790,927821796849270862),(791,963869287847886934),(792,80273610948698),(794,80273610948704),(795,9298244505467333542065),(796,436896997308817433),(799,128104850071694),(801,1026919683100868776),(802,1135006073687965820),(804,563013732344275036),(808,113812004331655),(812,968376736503939206),(813,1135009367189028922),(815,9298239979321207300143),(817,1695879),(838,1117010367815032890),(867,15369683150),(872,864759854173741120),(879,8966140056249696944335),(912,842269348727013518),(929,9298023762556145303600),(930,508960089509019718),(931,1026942225639678146),(932,105561035759663),(933,576496490189807633),(934,1117024659184681049),(935,4058765631409378418702),(937,113811198656647),(939,1080969475833340048),(940,9150666049830000328902),(941,927827292595249180),(942,896276804355612686),(943,85769491177500),(944,16643973175),(945,74960485185570016753885243),(946,544997681681326127),(947,1080949679992873053),(948,8855301932278463569979),(949,968374534997622918),(950,1026938926433222801),(952,102266795728959),(953,4464503913093844484121),(954,136353804632183),(956,102266258858047),(957,13087727702),(958,118209782169742),(959,1139547611097399465),(960,9150125543098864492570),(961,132506722082992),(964,127558516924591),(966,1121523864993988761),(967,963850593868234838),(968,819733752497750062),(969,9297816617319285096494),(970,1080978823225868465),(971,576496490458341424),(973,9150512907648506642489),(974,475423986818706653587249487936),(975,1134987379708313724),(976,118211460325578),(977,544751652661578232786224021644),(978,657604169670852686),(979,100067235807295),(980,824243403734728790),(981,139104396050625),(982,1135043459901522039),(983,1117005969500332110),(984,963875885588340800),(986,1049452524443394186),(987,100617260753046),(988,9150404798711757217846),(989,1121530462063755417),(990,563003284097818672),(991,1116998272918749241),(992,136353804116064),(993,1121496924475826326),(994,9298028306845622304814),(995,113811266068650),(996,1117010367815278650),(997,3948040130970780131357),(998,136348972277815),(999,614086571727389139782002131083),(1000,7932924192900087103622),(1001,102814740168794),(1002,127558517186767),(1003,96217603424395),(1004,102816082477195),(1005,14430003350),(1006,105565331505215),(1007,8855401038957050036310),(1008,16979517495),(1010,113811198787734),(1011,1117025761380720704),(1012,1116998272918937664),(1013,136351656632416),(1014,1089988770453708864),(1015,1085473625686343855),(1016,1121524412534620214),(1017,864770300876505137),(1018,9298028305192797995054),(1019,16308469856),(1020,9297807599673260384344),(1021,5755861585890302902331),(1022,117659958960234),(1025,100617059385486),(1027,936862534228893835),(1028,37783101309056312618262587),(1030,932347938948300939),(1031,136904768463029),(1032,1134992875118633051),(1033,1134992875118403645),(1034,927847083804196911),(1035,623994322433215862025000280111),(1036,1597606),(1037,102816149790859),(1039,1085495067303862445),(1041,972895731307700371),(1045,16711983288),(1046,74960484928844494814052412),(1047,132505715417264),(1048,8855414550312466382990),(1049,16107552879),(1051,7449870383),(1052,11677851744),(1053,16912711773),(1054,131955691233424),(1056,114363101986951),(1058,4722897966455654572094),(1060,517946946456313882),(1062,9298244482376448442537),(1064,7084382987553988771984),(1067,138554371571884),(1069,35667554709024130031992854),(1073,136345884762167),(1075,1116998267818156087),(1083,52896777140706607834316860),(1085,83570333442072),(1088,576525630670618671),(1089,68915745429563624255717533),(1090,8892357580805304344770),(1091,873799495061749898),(1093,1117024664621293736),(1094,1116999922856960055),(1095,1117027414004408500),(1096,5571448169104933314598),(1097,103915594293390),(1098,96218677321870),(1099,68915929865478613935382674),(1101,1117012018828214457),(1103,1135012665723912256),(1104,1026938926433222798),(1106,136905372745894),(1107,9298276038911934242894),(1111,1080943079768596527),(1114,118211393175694),(1115,7084252354570109820987),(1116,118761685926095),(1117,118211594215559),(1118,4353868498943659786262),(1119,114363102478511),(1121,56826413423925238221193367),(1122,4612231018861204095058),(1123,1116998273120706712),(1124,9187523508080217538713),(1125,7084387452663326171179),(1126,119305401016411),(1128,4280162589091381600311),(1131,113813011087535),(1132,4243043903368260198426),(1135,4722929492202801815581),(1136,101167352111254),(1137,70375254491224),(1138,119310837670039),(1139,576496490391142429),(1142,576527280475324478),(1143,16107815023),(1144,1135044011469701289),(1146,1121529913448865973),(1147,76169189644251362562154550),(1148,563012083009732682),(1149,136905372598448),(1150,136351656632426),(1151,9298239979324428787770),(1153,9150404801458388541468),(1154,576514084523606095),(1155,114363102093451),(1156,114363102445713),(1157,136355683942519),(1160,68915893012529460567990440),(1161,132506319249577),(1162,70376663924798),(1164,105565600006207),(1166,113809789468811),(1167,1017931177355690118),(1169,1085463728604979342),(1171,14832705692),(1172,4612167953620597448730),(1173,4722911482202070376473),(1176,4169450602749730758703),(1177,563003285842837578),(1179,806209212203679826),(1180,6715029224029075980314),(1182,116010826260627),(1183,75264192533143952200892568),(1185,136904365760681),(1186,1121502422705283248),(1187,544988887132004369),(1188,136905574195416),(1190,14564319433),(1193,576525630670594095),(1196,1121514516997619865),(1197,96217066496016),(1199,819723858168447030),(1202,62266099870727869073277062),(1203,544971293200973849),(1204,65289927052778483911098447),(1205,576496490122706969),(1210,576521231281930295),(1211,4612194984015327404061),(1212,1135039612819472588),(1213,75264524164657480039145531),(1214,1121529914053034197),(1215,14564352151),(1216,5050884557257033510424541899374731),(1218,72846488431799445993537592),(1219,576527280139386935),(1223,133603012305043),(1225,75264524038553939881738300),(1228,118210855911559),(1229,414381199000559645),(1230,1121529362552316105),(1231,138554640113865),(1233,7158129430352400441490),(1234,114363102224523),(1235,113811198918791),(1236,4381495706021261461097490666356870),(1237,481935193277063238),(1240,436884901942657053),(1242,563014832191529022),(1243,1135020368278552672),(1244,118761685434503),(1248,1121528813534765263),(1249,1089989871509602502),(1251,132506319397062),(1252,132506319511753),(1254,136904366022857),(1255,132506990485703),(1261,68725986951197),(1262,14497276039),(1263,62128917282895),(1264,1121528812796502221),(1267,8929061901822569136274),(1268,133053390708871),(1269,1085473625619234989),(1270,64877025058838),(1271,9187505488733838868674),(1273,7084067688844989382720),(1275,1139547610493149365),(1276,1135044011537080521),(1277,842273746773524627),(1278,13825335392),(1279,623997044324460250020454170818),(1281,133605160050835),(1286,133055471313042),(1291,1085497817492234406),(1292,1139547611097399509),(1293,62126769504303),(1297,968376736504209471),(1298,116009685147786),(1302,941357887116247192),(1303,113261912383542),(1304,563003285842886721),(1305,819741454247182390),(1306,563003285641371677),(1307,136349576257632),(1309,118209245298823),(1311,8892348575255182565515),(1312,576514084456497177),(1314,436899197540114461),(1316,563014832191529019),(1317,127558516859049),(1319,1085463728873414795),(1322,1085463729074946190),(1323,114363102445743),(1324,131953610055734),(1325,113812742193290),(1326,837765749099577482),(1327,576514084523597841),(1328,9187577554575019221164),(1329,842273196279382070),(1330,576525630871920687),(1331,508960090381549647),(1335,576523981604479031),(1336,1117024663345430617),(1338,117112015798416),(1343,4058765635257266298927),(1344,532372856547274895651708911754),(1346,6161743979463571816470),(1347,873796744135131270),(1349,1089989321216409735),(1351,7158124910807975280774),(1352,13893132463),(1353,932353986262057098),(1354,1017922379652120710),(1356,837765749099683982),(1357,9150454359204419666040),(1358,1026938926433427591),(1360,968387731150725259),(1362,7711671320714378879023),(1363,124259244040358),(1364,8338896709048270700678),(1366,113811266068615),(1369,8855432564711244300430),(1372,15369691343),(1375,972895729025728659),(1376,75264044855606371669106860),(1377,932357286340444298),(1378,13825335343),(1381,1080983221607956624),(1383,66497856824778177679360139),(1384,6715123808968777523254),(1385,117659958960218),(1386,576527279267217495),(1390,6863008549519725232191),(1391,98967590600794),(1393,102266795933759),(1394,8412526042313250930856),(1396,819708464736944157),(1398,9187564040474582122543),(1399,842273747377504403),(1400,56826413423925238221193362),(1401,133055739748507),(1402,864790096045736000),(1404,864787345521631296),(1405,1135039612819210412),(1408,102814606057614),(1411,873798944500670602),(1412,8892204438074592379026),(1413,7896044216647773003834),(1414,6936818044362321772691),(1415,121510397894802),(1416,136904567341208),(1419,1121529914052763829),(1420,136905574195384),(1425,76171181568331807917162538),(1426,105565330817087),(1427,5645383805973278761017),(1428,1135012671428460607),(1432,124256626532487),(1433,127556369473702),(1434,6457112607209724887118),(1435,85221144526906),(1436,1121515066753458342),(1439,833266548525621398),(1440,68917110610238761711534248),(1443,837755298839748666),(1444,119304595710031),(1445,7158178974346951868550),(1446,1116958684795871261),(1448,102266997956777),(1450,136905372827824),(1451,38690090857708407696777278),(1453,9335174027362191507637),(1455,1121521114201645228),(1457,131957033476281),(1458,136904365695145),(1461,76473561164692741804105885),(1463,74960559017599351705911430),(1464,136349643120727),(1465,136353804386393),(1466,101167352135855),(1470,7896134288640320413774),(1471,16711704688),(1472,8855364996965891448886),(1473,6752183951195412414550),(1474,83569997979735),(1478,119311374590104),(1479,68723839295536),(1480,563016481593065532),(1481,563012083009683516),(1483,5608458770086332391440),(1485,414381199336292426),(1486,4058576456583313965070),(1487,66526963761232),(1488,576523981604708414),(1489,576514084792131672),(1490,113812742463626),(1491,131957301805227),(1492,9187564045974489211056),(1498,1067455378080784550),(1500,130305752514731),(1501,12885418031),(1505,100617126535310),(1506,517963990765748250),(1507,103916131229846),(1509,9187564033877646639256),(1510,16175112368),(1513,1117024664151195814),(1515,133602945056915),(1517,100617260753043),(1518,9150666048727602815144),(1519,100615649910926),(1521,1135024764043100249),(1523,7158160955548516860042),(1524,1121523862846480534),(1526,9298086840439994327101),(1527,1080981568514555993),(1528,8412584591307564245134),(1529,4612194984014454849553),(1530,517946396499173414),(1531,1116991675178483832),(1534,824250001341440142),(1537,76171477310752275358351477),(1538,968376736571383955),(1541,1026919682631073959),(1544,1135041812513841332),(1546,1121502422705234089),(1547,616563055457122893113695993998),(1548,1085473625216540847),(1549,4612194984015663161404),(1550,563012082338488349),(1551,6899906541816393212058),(1552,4612122915424226746393),(1554,4612194984014454988817),(1557,136905372442797),(1558,968375087236792467),(1561,9298280542513306992820),(1562,1135044011536949417),(1563,118209849516207),(1564,100615448510488),(1566,810742502202146832),(1567,98967590600810),(1568,1026919682631098536),(1569,927840490828922958),(1570,12483674158),(1572,7711657867097484165263),(1573,9187564040474582171816),(1575,6862981525173181931655),(1580,932341341542989959),(1581,6863017558368784269427),(1582,124258706907271),(1583,9150666048727065870478),(1584,101712409403439),(1585,1017931177355690127),(1588,97315168198715),(1589,797205857883873336),(1590,576496490391207965),(1591,68723839295544),(1593,436884902144081968),(1596,9187523502031762817175),(1597,70376663924795),(1599,131948845293658),(1601,563016478237351991),(1602,508942496181977136),(1604,101713214709819),(1607,16913399937),(1609,9003096594242075820121),(1612,76171477148607293730848865),(1618,113259899117592),(1619,136905372663992),(1621,8929174493463661822102),(1623,9150512881256066572303),(1625,131955220668463),(1627,7600923328665922953231),(1630,1134986277444886544),(1631,995410430440046736),(1632,9298239962829606625341),(1634,1089988768037789724),(1635,927827290380263451),(1636,1089995367121346729),(1637,1116992773615968284),(1640,563016480385097815),(1641,9297978721614217019446),(1642,1117025762320244814),(1643,9150512902143969075257),(1644,74960116241692341310070841),(1645,508960090314367005),(1646,576496490458251311),(1647,1080962878159519856),(1648,1135039612819316912),(1649,138545579434077),(1654,1139547611097333965),(1655,1026938926433222795),(1656,1026919682966642856),(1660,1116994970222714923),(1661,136351656632410),(1663,9298276008122253246511),(1664,7084337940011500634262),(1666,1135043457754038391),(1667,62264992935458713857949744),(1668,101167352037529),(1670,37783101309056311812956207),(1671,837738256677929018),(1672,1116994974384054330),(1673,1117010369157455950),(1674,1139543209829400749),(1675,9150512885652569923662),(1676,9150422813660022513722),(1679,9298275991627162722397),(1682,9298239962829606887517),(1683,932341339932147846),(1684,9298122867041077305433),(1686,54408008319293133406470192),(1687,136353804116058),(1689,1117024663345487984),(1691,75264672153005564112576664),(1693,4612194984015662809105),(1694,4612194984015662800913),(1695,113809789468817),(1696,4464643554371925901368),(1699,1116971880411979792),(1702,1135009369000632363),(1704,1117024656970113136),(1706,118761685901462),(1707,63475689917244338323857497),(1708,968376736504135827),(1709,8412692695292820635790),(1711,102265051127866),(1712,1116995522328051832),(1713,138554639777961),(1714,138554639917225),(1721,65289853522526062416937096),(1722,2914864813214439653390),(1723,4612231018861271253048),(1727,8855401009271242760281),(1730,117657945587801),(1731,4058720588815363350542),(1732,4722911454161839267857),(1733,4462655056206179551408873255616652),(1735,968374537212289166),(1736,76171181937670412097519674),(1737,7969961827574884679814),(1739,563013732679901276),(1740,101712812056624),(1741,9298280541963148509358),(1742,752164363649351735),(1744,1080966725309087856),(1745,481918149437284378),(1747,113809789468807),(1753,124259243778183),(1755,138554572120160),(1757,7158178969948368552070),(1760,136355683680375),(1761,136353267253359),(1762,138552290541679),(1766,4612167953620597694493),(1768,75264044855604722401665196),(1771,9187528005632128393366),(1776,65425304387632),(1781,968375087236817043),(1783,1121528812863414425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc135819916a9 0x75c0f781fd182a 0xb42af81a50172 0x1fba0fec0db03c2) (w 0xb40c5818f1752 0x36c2af81a50172 0x2f2a0fec1fd03de 0x36c04b81fd085a)) (q (w 0x74404b8407191e 0x323c0eb81e483a3 0x157c0d280b903a2 0x74606d8097005a) (w 0xae4172829b04b9 0x25c01681fd085a 0x8c0f7816f01b6 0x2e40e281e103a2))) (q (q (w 0x25c016855f034a 0x358204bc915005b 0x35c43b40db934e 0x2a6c359829b06b6) (w 0xa620d2c07b005a 0x1e42d580f90402 0x7160d2880300e6 0x35c03d8a85036d)) (q (w 0x7cc0e2868106b6 0x31620d2c1a50532 0x6920e2c0790712 0x1ec44a40db81b6) (w 0x43c05780da834b 0x74607c81a500f6 0x222a0e2c1c50b55 0x78622b836f0982)))) (q (q (q (w 0x69406d80af0fb1 0x1a0206dc1d1038a 0x36c03988030f9a 0x36c29e8dc080e7) (w 0x5446ac85aa834b 0x14f4401890b00f2 0x1ce06d8073034a 0x1c2203cc02d01d9)) (q (w 0x1cc402d871506ba 0x3b61008bda81b7 0x36e03480db0bad 0x1bc03a80ed0b55) (w 0x1d84422870881db 0x36c39880ed0d02 0x36e016807b0dd6 0x3b60ca84370649))) (q (q (w 0x6120d2c02d045d 0x82c34e4185805a 0x746250874e838b 0x29ba0f7c02d12e9) (w 0xca437341fd805a 0x8be0168c7a8417 0x261a12ec02d0521 0x1334106425f805a)) (q (w 0x98e27a8022841b 0x13fa135c4e90045 0x1334280426f899a 0xa462668440850f) (w 0x8a152c4e10045 0x135c01142af89c6 0xaee26e80228573 0xe9a15ec02d05b9))))) (q (q (q (q (w 0xb421d42c5899a 0xc5601688e285bb 0x148a194c02d0a41 0xb428f4333805a) (w 0xd461cf8022868b 0x8a1aec4cd0751 0xb425b43898746 0xe5e01685428717)) (q (w 0x15121cfc02d0a91 0xb421c43a3805a 0x83e266820e874f 0x8a1d4c4f30045) (w 0xb416c4205840a 0xeee016879685b3 0x1f9a1e5c4cd0fd9 0x133444743e7899a))) (q (q (w 0x101e26685e8880b 0x270a210c02d1209 0x25f4011442d899a 0x10ce0168844885f) (w 0x24aa21ac98f0045 0xb446f4439805a 0x10fe01688ec8877 0x27e2220c4cd13d1)) (q (w 0x13344ce4443899a 0x11fe0168ba288b7 0x25aa241c4cd13cd 0xb4473449b805a) (w 0x12fe2668af2896f 0xb5a26bc02d14c9 0xb45d042d7805a 0x13762668c0289b3)))) (q (q (q (w 0x2d5a26fc4cd1869 0xb44a944e1805a 0x13a6016874a89c7 0x242a214c02d0851) (w 0xb466e44f3899a 0x13f62668cc489eb 0x122a187c4cd061d 0x133466a448b899a)) (q (w 0x14060168c9889ff 0x32aa28fc02d0a8d 0x13345454521899a 0x14962668cc88a47) (w 0x108a29cc4cd1b81 0xbf40114423805a 0x10de21b802285fb 0x229a29eca030045))) (q (q (w 0x133422e453f899a 0x13be26684ee88bb 0x31b22a0c4cd1821 0xb45204543805a) (w 0x151e47a80228a8b 0x2822a4c02d15a9 0x2c5c01140a1805a 0x157e2668c328ab7)) (q (w 0x28320a4c02d0291 0xb401e456b899a 0x12e601684b8807b 0x8a2b9c02d0b11) (w 0xb416f40fd81fa 0x15e636f802285bf 0x36221b0c4cd06c1 0x1fdc011457d805a)))))) (q (q (q (q (q (w 0x576016815c8b03 0x8a2c1c02d1101 0xb41c045038a06 0x86e266821a8703) (w 0x8b20f2c1e50045 0xb452f422d805a 0x21e2668086805b 0x8a266cbd70045)) (q (w 0x3b4011410d821a 0x3b63b486968047 0x1c122c4c65f0d51 0x10922cac7391462) (w 0x1a3c382870302e2 0x3141fb83108b3b 0xc4613387bb12b2 0x1bc31a80c711c1))) (q (q (w 0x31c5fe45a380ea 0x16a468045ab82a2 0xdc3488b3702ea 0x71a2d4c0c7000a) (w 0x14ac4f78053103e 0x143437883d71a02 0x133404d809f0122 0x31c00981510f6e)) (q (w 0x16a401b86a90492 0x1c34132825b0022 0x16ac03485a304ce 0x71c4fe822e838f) (w 0x99412d80110b52 0x16ac03d85a304ce 0x27bc6c940118e1a 0x71e0058013000a)))) (q (q (q (w 0x14ae02a82710d21 0xd0a2d1c07b1141 0x33c0028721004e 0x2c940008b288b53) (w 0x1bfc00087168b57 0x16a2280c5010b6b 0xb2c03145a980ea 0x16ee5a687148597)) (q (w 0x33822e2c2cb012d 0x2f34058c9110162 0x4e442645cb83ae 0x305c2218c488bab) (w 0x1324262812106a6 0x175408c811b179a 0x17560eb85cb0fde 0x176e2ba802b1b89))) (q (q (w 0x119c29c87b5012e 0x1fbc04082710baa 0x75c40d80370b96 0x434145cb8a76) (w 0x46428045d58ce6 0x172c148830f0236 0x23bc04b853b04e2 0x9c41488539061e)) (q (w 0x25a280c5cb006e 0x23bc04b45e98a1e 0x143c1d386748bdb 0x17b41d385b48bdf) (w 0x45441d80370bde 0x172c29d811b009e 0x1c0c00087328bdf 0x17be2f782708bf3))))) (q (q (q (q (w 0x2ae428d88311301 0x273426f8319151e 0x9c406482910236 0x17bc548807b0fca) (w 0x16a42e5853b0a02 0x1e625280788a03 0x18b429d89290f3d 0x16943e985ad1a4e)) (q (w 0x140407480f901f6 0x1e43cf45018b52 0x298c138853b0a1e 0x349c31685ad0ed6) (w 0x16a407c80fb0fa6 0x172e25280968b4b 0x349c31685010596 0x17be2d485ad0b52))) (q (q (w 0x1322300c5010b89 0x2ccc1138783072a 0x43c03487e50026 0xa444e485a50192) (w 0x13b41a2422784e2 0x140435680db04a2 0x89c23184670e66 0x9c429d860111de)) (q (w 0x3243f2810f0456 0x23ba300c5a50bde 0x183e165809708ce 0x1a8c66b853f0689) (w 0x118c30780db0b96 0x9c408787e50596 0x169411580c90a76 0x89c47743458a02)))) (q (q (q (w 0x25c2d280c90fca 0xd14280822b0596 0x89e2d085ef0c02 0x19d21a2c76b0c45) (w 0x104433a453f8846 0x14ec34186730a7e 0x1a42de819b0f22 0x14fe06485a5021e)) (q (w 0x6b414c829b05b1 0x288c10089fb0492 0x43c29f8c050096 0x16a411383450192) (w 0x31cc2f842278b4a 0xf741f0453f8936 0x89415885310c0e 0x92414c88931816))) (q (q (w 0x20b411a823303e6 0x1a9c35a86a90da2 0x2bc287853f0d56 0x9c444a87d9017e) (w 0x15b4280853b0b56 0x51c40d81b90b4a 0x89c037817b036e 0x14fc16d86688a7f)) (q (w 0x15b4280853b0b56 0x89c40d81b90b4a 0x28fc211866e8a7f 0x180c08987570b7a) (w 0x1a0c33a82a30822 0x14ec28086690ce6 0x2bc413882911036 0x16942b6853f0536))))))) (q (q (q (q (q (q (w 0x16a6113817b0016 0x7cc2d4850f0469 0x51c29f829b0532 0x9c429d81b70b56) (w 0x1bc3ec856d015e 0x14042d2822702f6 0x14fe48c80968a03 0x1f5a2d2c373074d)) (q (w 0x11c3e345a981e6 0x17be03d88b51a4e 0x17c634584a50d29 0xa2c300c8910fad) (w 0x143c16582bd0372 0x6e415e460f828e 0xb2c307832b0c37 0x189e29c80968c1f))) (q (q (w 0x140416a856d0a7d 0x2fc12785f70942 0x183c12785eb0fae 0x14fe3eb80bf05aa) (w 0x2bc05f885b0bc5 0x17b22f5c50f0596 0x18ce28782d50596 0x48c04b878d1b85)) (q (w 0x16a40218633149e 0x93c0a385eb021e 0x11643ea824904a2 0xb54165806f0c1e) (w 0x14fa2f5c5010a1e 0x51c0db8aa70086 0x17ac0fa8467046a 0x94c2ee85e300de)))) (q (q (q (w 0x3240578db3049e 0x3443b882d5017e 0x189211ac50f0a02 0x36cc11a860f0462) (w 0x140416a80c9015e 0x93e219866e846b 0x252216ac043159d 0x19bc219853913de)) (q (w 0x14fe33d8143116a 0xd741df83fd09b1 0x19cc022853f0426 0x21a1dfc00b0cce) (w 0xb4c3fa408782a2 0x1e9c2ea82e50002 0x20428082cf0fba 0x17e412f42cf8a76))) (q (q (w 0x8d433d425f8a76 0x14fe14887d70ada 0x66425e8b3917b9 0x14940da848307a2) (w 0xa440a8878901d6 0x63c0be803f0016 0x5f4021853e8adb 0x8a229fc53b031e)) (q (w 0x1f5c2b380dd01be 0x21c48f820f112e 0x1b2c148844b0a7e 0x1544021800b0006) (w 0x63c29d817d0a96 0x454207861681bb 0x1ab433d81f50e06 0x1a540cd80dd00c2))))) (q (q (q (q (w 0x63c0b7853b02fa 0x366c12f873081bb 0x1bd212fc2910cf6 0x2b1412f865909b2) (w 0x12642fc817b0172 0xc01f80dd06d2 0x2a0404340dd831e 0x28c082408782a2)) (q (w 0x2cc4113891e8147 0x12641488459097a 0x63c0bf81810a76 0x20441cb422781ba) (w 0x66439884ed0146 0x52c0a98129043a 0x1ccc1ab8227034e 0xa3424e88570932))) (q (q (w 0x6040bf853b052e 0x63c242870301ba 0x69c10e40dd8d96 0x82422c4227914a) (w 0x9a42ac87d68413 0x1a3c34284330fde 0x2fd41df425f8d16 0x11a412482210616)) (q (w 0xcfc22587ab0fde 0x63c0be803f001e 0x123c2a5854f0aa2 0x10cc351433f86d2) (w 0x97c022833f0d4e 0x3742258147112e 0x1544021800b001e 0x5f40cd806106d2)))) (q (q (q (w 0x285c5da425f831e 0xe5e29c85ca867f 0x2fd2052c0a50209 0xe5e1cb866f19ae) (w 0xefe34584330d1d 0x14e412f8771072e 0xcfc0a8814701ba 0x97e0c7817d0522)) (q (w 0x23ec4a489ef09f5 0xcfc0d3825f08ce 0x3c148844b091e 0xda42a5818f02fa) (w 0x14b41e887d684bf 0xa442a5804308ae 0xcfe1b4818f02fa 0x103e3378ad10fe1))) (q (q (w 0x103c11a82dd0d51 0xbc172808b009e 0xf6c1ee8b6307ee 0x121419f8453085a) (w 0x154401f80390006 0x2e9c18282c506a6 0x2d94005836904be 0x5f40d381510522)) (q (w 0x2b0448c402f831e 0x69c017816909b2 0x63c0be844b02a2 0x97c47783690aa2) (w 0x45408c81ae805f 0xefa0d7c9190fae 0x6bc207850f03fa 0x116448f856d041e)))))) (q (q (q (q (q (w 0x12145b28199005e 0x10c00180dd0522 0x97c477818f02fa 0xb92017c00b06d2) (w 0xc8431389190102 0x317c3ac8151034e 0x23bc5d382ff005e 0xc148844b04be)) (q (w 0x15440c7817d007e 0x1564172402f86d2 0x20648c87d70232 0xb944778dd10c4d) (w 0x1e242a8844b0f56 0x5f41488459034e 0xe5c29341af831e 0x7f629c8627077e))) (q (q (w 0x7f429688e50fad 0x51c22b854b01ba 0x11640d38081035e 0x5f42a882910f12) (w 0xbc2318043031e 0x2b1404b402f86d2 0x14e448f82cf0172 0xc1488d9b01fe)) (q (w 0x12b40bd8293051a 0x63c017853b0932 0x329c4728be88103 0x3fe233841b04b6) (w 0x120406b83390ca9 0x2e20d7c0970a6e 0x19520fec569094e 0x83e33280b90002)))) (q (q (q (w 0x1c220d7c1fd035d 0x6bc28384ff0a9a 0x244c0cc80ff03fa 0x5ec24c8081006e) (w 0x5bc242802f0a76 0xbe06e8291031e 0x189a040c1ad123d 0xbec1498087044e)) (q (w 0x215c24c829102fe 0x63c01781810a76 0x13b43cd8d7681ff 0x3fc6e284a51b86) (w 0x21c113853901ba 0x82417d84630526 0x215c24c829102fe 0x63c01781810a76))) (q (q (w 0x370c27684b881bb 0xb9412480971b8a 0x89c29c835301ba 0xbec25e8293010e) (w 0x1264148817f0412 0x604146853b10ae 0x16d206ec18f005e 0x16ac08d82130852)) (q (w 0x4ac05180dd059e 0x11ac25e81991662 0x12b41138209010e 0x215c24c82fb06ae) (w 0xa5c1468293093a 0xbc0c0817f0a76 0x1a3a017c18f0522 0x1532043c045038a))))) (q (q (q (q (w 0x28e34a868b0be2 0x5440308c6b1769 0x5f405180dd8336 0x5bc0178271031e) (w 0x373430340ff890a 0x10ca095c6ad0d46 0x1054408860d1996 0xab40e2c39f035f)) (q (w 0xb5405180ff0256 0x66410f849d0442 0x5f41c6808716a2 0xbc138818f0302) (w 0x100a07fc48502de 0x9ac1cc899b0422 0x4840d7832b08a2 0x3fc01b81d704d2))) (q (q (w 0x12640b784850146 0x215c1828505010e 0x127411082d5042e 0x66410f8181071a) (w 0x9c40c7817d16a2 0x65c24040a3805e 0x28c6e287330dda 0xbc1c6816f090a)) (q (w 0x1a3c06e870a8147 0x63c0be838d0146 0x25a06ec02f04e2 0x15d406e80ff99f6) (w 0x9c41c680870146 0x112c08640dd805e 0xe3424c827102fa 0x15d407f4121831e)))) (q (q (q (w 0x484138838d010e 0x19ea07fc02f01ba 0x16c435141af849e 0x8263a184330dda) (w 0x824108c3bf0d29 0x15343d74209810e 0x149a110c56111fa 0x93e0dc81d70b62)) (q (w 0x5f212fc1470c01 0x17c40c78499049e 0xbc1c68dc504e2 0x93c12f832a849f) (w 0x12141108097035e 0x604021817d02de 0x9c41c68087031e 0x3fc01780dd0242))) (q (q (w 0x1e6c21986ac81bb 0xe34043809681ff 0x712127c02f04e2 0x93c0cc8dc5056a) (w 0x3fc3f7829b0ae2 0x5f424281af04a2 0x63c42b83530932 0x484138838d010e)) (q (w 0x88401780dd0492 0x924090816f090a 0x8ba07fc02f01ba 0x3fc2ba868f19f6) (w 0x9c406e82490242 0x92405140dd805e 0x10cc02a86810242 0x1bac398869b0e12)))))))) (q (q (q (q (q (q (q (w 0x21c0c7849901ba 0x28e0178271071a 0x119c58c880f054d 0x19ec3378dcd0c06) (w 0x10c24e80550d06 0x156c13181810072 0x9c40be818d0332 0x1264051885706a6)) (q (w 0x376017818f071a 0x10dc1ee85ff0d21 0x6340cc80dd0d3a 0x215c1a9827102fa) (w 0x63c1c684990146 0x92410440dd805e 0x87458c8a610372 0x374131822708ce))) (q (q (w 0xd4c0be818d0332 0x63c24c80a310ae 0x3760178271071a 0x1a3c3398055012d) (w 0x6642ad80dd0aea 0xd4c04380a3031a 0xe340be88570932 0xbe0c7802f04e2)) (q (w 0x26941b6807b02fd 0x63c42b8387069a 0xa7414040a3805e 0x1a3c30886a70ce6) (w 0x1c54314861c81bb 0x104c2a440ff8d36 0x19d407788d88243 0x66609086910d52)))) (q (q (q (w 0x180c30381f50b65 0xe6c07f81990c0a 0x3fc273800681ff 0x225c0b480a501ba) (w 0xd6c0b788b502a2 0x2c2a78551071a 0x112c15f80390086 0xfc1b8830d001e)) (q (w 0x51c25d87ab1772 0xbc4d284650656 0x28c29d817d0302 0x26940c04043831e) (w 0x2e9c24c83530a76 0xbe0c7802f0086 0x3112021cc7f0e05 0xdc0a886a70b3a))) (q (q (w 0x10fc38440a3828e 0x1a3c0228043071a 0x17a41c640a58a76 0x1a3c022804301bb) (w 0x8bc34740ff8a76 0x32c55f416f8a76 0x6c41958a810c62 0x6e464240cb8d82)) (q (w 0x2d8c34780450196 0x5bc2868169063e 0x29412d8adf08b2 0xdc35382490a4a) (w 0x1c1402180ff0ce6 0xe3414884610a76 0x32c50d8c448197 0x14ec12486a70e0a))))) (q (q (q (q (w 0x28c07f8673006e 0x32e07f86730a76 0x3fc339853b0145 0xf4426c81688147) (w 0x11841228c5b1672 0x3fc33980cb0146 0x1a3c0218045014a 0x28e1c682910a76)) (q (w 0x19f2052c49516d5 0xff404b40cb8bd2 0x5be01685bc81ff 0xc520bec4130629) (w 0x180c33a83dd15d2 0x6661fe8626831f 0xb0a0d7c4d90425 0xd6c12e41b18322))) (q (q (w 0x7d602a8d10838b 0x8262ba841309e1 0x25a110c9fd012d 0xb2c06e42459072) (w 0xcb41aa855681bb 0x12445b582c10662 0x312a127c13f080a 0x97609c8b55039a)) (q (w 0x12441c6822b0522 0x102c18a86c484bf 0xf7412784050aae 0x97c1608491027e) (w 0x2a542198b34849f 0x4c36086cb1032 0x8ac00482f1001e 0x273c4e342698fc2)))) (q (q (q (w 0x504134841c8503 0xa44140811d0596 0x94411842698922 0x2bc45c85c50a4e) (w 0x1a2c2cb89848463 0x8c434282390d2a 0x8c645c82cb0456 0x22e41188575012d)) (q (w 0x3502118c2cb07ae 0x234411c86910d1a 0x47429d87e10456 0x9a42ab825f09d6) (w 0xa061e084910582 0x1a9c128819f0dfd 0x13ac08e87e10502 0x124416082690aae))) (q (q (w 0xf541868230833f 0x1f84115819f0426 0xecc127811d0a76 0x155c12f813f050e) (w 0x67e24882c104d2 0x22e4118cdc3012d 0x68c3da42818596 0x1a6c14081c88527)) (q (w 0xa1c1d9819f0e12 0x8ac134855709d6 0x124429d87e1027e 0x93c12f82c1023a) (w 0x46413c411d871a 0x8ac2aa8d15033f 0xf5a0e4c139027e 0x93e4dc816d1ae6)))))) (q (q (q (q (q (w 0xb14049816d01cd 0x2fc0b989dd049e 0x25c1998dc281cf 0xf741fa838702db) (w 0x131c262846301ce 0xb2c3f084910282 0x72409c822b04ea 0x2fc3ed838d027e)) (q (w 0xd2c231816c81cf 0x249c1ee8747076e 0x12fc4cc89a882db 0xf641d882c50126) (w 0x155c493816d02e6 0x122c3ed80e70322 0x12440a08117017e 0xe34165811d0fc2))) (q (q (w 0x4e4115813f04ea 0xc6c34a40938392 0x20e40fe87030c2e 0x1f8411582130b8a) (w 0xe3429d81c9023a 0x367410840e78126 0x13140d187b5123e 0x1f8424881cd1662)) (q (w 0xa4429d81c90596 0x24e0738093071a 0x25c25282930f35 0x138c2e381cd098a) (w 0x8ac049823910ce 0x72416587e10922 0x72406e40938a76 0x149c2a1860c81bb)))) (q (q (q (w 0x734262808d0be2 0x124406e84a503fa 0x24c129853b023a 0x1a52046c1c90456) (w 0x23430b86ad0a86 0x474115809304a6 0xcca046c53b0392 0x974046409388c6)) (q (w 0x1244115838d0522 0x2ee05d86a6811b 0x1c2206ec5910dfd 0x1512073c61d01de) (w 0x7f429b411d86e6 0x6460ae80b882db 0x84a0d1c37305b9 0x19b4286853913de))) (q (q (w 0x177c2ea42118cf2 0x8441fe8097008a 0x14341de80fe8423 0xc1417f821307fe) (w 0x19f207fc2110c8e 0x84433a837919da 0xa441a7423986e6 0x8e43378211060a)) (q (w 0x1a0c07f84090332 0x14ec33a83dd05ba 0x19d41ee895f0d06 0x19bc089816e81ff) (w 0x19d433c83dd153a 0x295a0b7c18f01fe 0x6f4337810f07a2 0x16f416e802d06e6))))) (q (q (q (q (w 0x66c33a83dd0226 0x63c0b78a3301fe 0xb408883fe805b 0x84418282ff031e) (w 0x3fe2948404805b 0x8fa0b7c63f0289 0x16d40ed418f9afe 0x6f65fa85f08333)) (q (w 0x17520edc8ef035d 0x334c33a421185a6 0x128433e42398ce6 0x4dc4468622849f) (w 0x1a5c314861884bb 0x27f41f18dc284bf 0x9d65be86e084d3 0x13a13ccb970b99))) (q (q (w 0xc92140c37311f6 0x73465389490446 0x2d7c5a0422383a6 0xa1e363826504b6) (w 0xa4e62f807b123d 0x310a14bc49f012d 0x23bc0e982a78aee 0x16b419c862c856b)) (q (w 0x3a407c87d3178a 0xad615a8096857f 0x1c22160c7531ac1 0x2bc2868ba507d2) (w 0x2e92160c2c1021e 0xa5c6604215842a 0xa5e28682db1026 0xcdc14b883b13e5)))) (q (q (q (w 0x7c40898089117e 0xa5e0dc835b01ae 0x59c14b84670581 0x1ec40681b508b2) (w 0x94c11941678522 0x36ec0878b01015e 0x2a4434080731ac2 0x14341ad80d700f6)) (q (w 0x127c213870e80e7 0xa5e26c823f0086 0x52c28680a7127d 0x3e4580810f015e) (w 0x29e229830d00f6 0x159c07080df0a69 0x29c69387d901f6 0xa4462e845300e6))) (q (q (w 0x1d5a039c167028e 0x295c40d84c10112 0x115c224816f1526 0x1ce03d829100e6) (w 0x20345838aef1b75 0x2a440a886511006 0x143410a40a780f6 0x2bc28a8b0101c3)) (q (w 0x1ec07c810f0016 0x59e053821300e6 0x25e20b7c29118b9 0x78419e836708a6) (w 0x44414881f100b2 0x3ec44a8567022e 0x36ec406881b0fb2 0x14540b3816f1a4e))))))) (q (q (q (q (q (q (w 0x84c03d8a9100e6 0x4642b34059814e 0x2c446e840738fb2 0x1cc10982e501c2) (w 0x2fbc6cb8be281c3 0x8a427582971b0a 0xb8c5e98b111882 0x3840e781d7034e)) (q (w 0x84c1ad80d7051a 0x23c54380af1602 0x3e4548810f0522 0x5bc69381151076) (w 0x1ec02c80a700e6 0x6cc170829881c3 0x3e40878a8701c2 0x164039816f1a4e))) (q (q (w 0x166548807b014e 0x30f466f8bf30e35 0xaa43e28c4317e2 0x75c0ea81cf0372) (w 0x54c2bd8720814f 0x43a070c2910012 0x2c3406a4167857e 0x302c0d38167020e)) (q (w 0x84c03986c7123e 0xa4408c81cf006e 0x14ec02c80a701c2 0x13c0508198814f) (w 0x46c01b82130a1a 0x1c22070c0590232 0x9242da8333084e 0x118c3f785db035e)))) (q (q (q (w 0x2dcc5e68afb096a 0x2bc070821d010a 0x6cc0a5815302ce 0x14ec02c80a7036a) (w 0xdc109850d00e6 0x3064040829880e7 0x4241488d6315ca 0x75c5e6807500b2)) (q (w 0x2060eb8bcd0162 0x137c0a582910525 0x744380408580ea 0x30f466f837d187e) (w 0x1640428ae51886 0xaa4040806900b6 0x337c1be8d2c810b 0x73c3e28c43187a))) (q (q (w 0x16415480850372 0x14ec039808100d2 0x42412c82988103 0x52c0d681ab1816) (w 0x1d414886c7123e 0x14ec02c80730102 0x1e4c269863080e7 0x164148891e8103)) (q (w 0x202042c53b00ea 0xafc14c81f303fe 0x30945bf40818a1a 0x2be431681290b5a) (w 0x36c0ff879312b6 0x1d415f80810532 0x54410981ad00de 0x2c642d581da8103))))) (q (q (q (q (w 0x1d6a053c21f044a 0x2e446e28811082a 0x25c14d8dc50aea 0x16ac05380db0163) (w 0x1b1c60580811106 0x5440d582130a1a 0x14ec02c80850296 0x2c0412e408180e6)) (q (w 0x1434058408584a6 0x14342d582310b56 0x29e02c82130562 0x2fdc0a289670be5) (w 0xad40da40b195ea 0xb1c08880b10296 0x143402c829b014e 0x1362053c5ab0426))) (q (q (w 0xe6c2ba40b18b56 0x13b423b850d09a2 0x13b41d18dc31b8a 0xca2070cdc31b8a) (w 0x370c276850d04d2 0x3714070867b10ce 0x2c610980590162 0x3860a382330c45)) (q (w 0xdcc04b80a113f9 0xc0419d8475098e 0x8a40d3802f04de 0x7fc04782770532) (w 0xafc05780e11602 0x84c2868167010a 0x54c09d82910b56 0x27f41348426805f)))) (q (q (q (w 0x1f6405780970aea 0x16ac109850d005e 0x2162d581ae805f 0x2fb2047cb2704a5) (w 0xaf2070c813094a 0x38407a810f011e 0x6e40428dc30a4e 0xbc0db81b502f6)) (q (w 0x145c153402f8b56 0x2c401784d911de 0x20402c80a70522 0x14ec03985ab0426) (w 0x16342bf8620805f 0xa4404288ef0103 0x1cc29d8059005e 0x1cc148821a80e7))) (q (q (w 0x14ec107853b00b2 0x1a444a385be80b3 0x22dc35a40738236 0x125c38f4085855a) (w 0x29e2088700811f 0x1c04000853b0e55 0x3362058c0450d26 0x2bd2070c2491056)) (q (w 0x5040a1813d0c36 0x8ac0708bcd0162 0x5040a1813d15ea 0x41e3c4867881c3) (w 0x386224844701c2 0x1c6a09dc0b1012d 0x2334203414583fa 0x51409d85070e4e)))))) (q (q (q (q (q (w 0x191438684490612 0x1c040a18141027a 0x2f32070c27101c2 0x4f43228af518d2) (w 0x38434981430282 0x4ee27180b881c3 0x6e427a41538162 0x4f457a80b9179a)) (q (w 0x59e05881410286 0x25c2868ab90de5 0x130c5e681d9072a 0x1124183830302ce) (w 0x1b8a0b3c0b10896 0x252455c83dd0842 0x141c28687270de6 0xd541b98097089a))) (q (q (w 0x11340b3829b0aae 0x1c34058844b0892 0x59e070838d01c2 0x112422387890289) (w 0x26c430a416f82ce 0xc3431c85f30222 0xe5455c84570c5e 0x111c349814503b2)) (q (w 0x4f457a83070606 0x130c38681410286 0x2f340dc844b0892 0x59e0b7867902ce) (w 0x3860b3853b01c1 0x59e12883e30961 0x148a0b7c50d02a5 0x8bc34940d381a6)))) (q (q (q (w 0x38438f871b093e 0x41e287810682f7 0xe34224844702f6 0x11145a486e282f7) (w 0x1c3428387271572 0x1bcc0a980e10e3e 0xe3438d817b02de 0x111c08341538d26)) (q (w 0x306c38041078892 0xa7c070871f0e1a 0x4f457a81530c8a 0x1c6c34981410286) (w 0x5be133878c82a7 0x11242268c610a65 0x5040a1813d15ea 0x1b8c5a480e10e3e))) (q (q (w 0x143439386f30faa 0x112422382710a0e 0x38438f81530e1a 0x9c20bdc0b10172) (w 0x41e0a9817b020e 0x1c7c0c8850102a5 0x2c6058810701c2 0x1912070c53b02a5)) (q (w 0x50438680e1014e 0x136a053c13d0286 0x4f40a183dd088a 0x1c0423f80b10282) (w 0x1c6a053c70d014e 0x11243d5871f093e 0x14ec56e8097014e 0x4f40a180370282))))) (q (q (q (q (w 0xdc33c87e1014e 0xf7453340b1814e 0x111437184110e3e 0x2ae4349870100aa) (w 0x142c13886f30e4e 0xdc33c850f0a22 0x4f40588645014e 0x25c070c1430282)) (q (w 0x29c01b814115ba 0x7f2083c13d0286 0x1c6c083849f011e 0x125c053408f814e) (w 0x29c0a28096814f 0x1914380800101c2 0x50c0a0813d0162 0x137446684448003))) (q (q (w 0x1044000871f1b2e 0x23c13887010e36 0x50409e80b10c8a 0x9c2000c70d0286) (w 0x104c1d3408f86ba 0x2141568684814f 0x2c6242838a810b 0x34404c808f02d1)) (q (w 0x41e03d8bc281c3 0xc041828795100d 0x1ec5478107074a 0x344066809905ea) (w 0x2a9412f8704820f 0xd6c06b82db0506 0x1aa44ed86b4827b 0x21409e81418c0e)))) (q (q (q (w 0x35c05c8399071a 0x344047837306b6 0x41c01b81130132 0x4f604c80d106ba) (w 0xd620a1cb71078d 0x4f60688099027a 0x26461c85450c69 0x17920a2c0e1019a)) (q (w 0xf945858d290ac6 0xd741c683c717de 0xe64057836f061a 0x2e407080bd006e) (w 0x23c038835b01ae 0x41c09e809901a2 0xcdc1c68b2282a7 0x20cc038836d06ba))) (q (q (w 0x344047869102e2 0x35c08380b90132 0x4f40a9870f06b6 0x22c0898056811f) (w 0x1ac1b7836d0036 0x7a40a28385002a 0x18d409a81330b3e 0xbd4083813d011e)) (q (w 0x33405e80370132 0x15e12482408037 0xe64057830d078d 0x22e61c80e107ca) (w 0x22c48484e90029 0xd6c06b8d270172 0xa417a8a8700ae 0x2640668a2501a2))))))))) (q (q (q (q (q (q (q (q (w 0x38461c83e50346 0xebc1d98c92802b 0xbd41b9888505ba 0xed43d140298002) (w 0xdb41d28b0f0076 0xa6c0148071120e 0x35c03f81bf05b6 0xb72014c03706b6)) (q (w 0xee1b9838f04f2 0x15e1d989490285 0xdbc4bf83a5061a 0x2641cc80af0076) (w 0x6c07080d1017a 0xb7201dc01500e2 0xecc40383731926 0xa405c83a5075e))) (q (q (w 0x6c05e835b01ae 0xec04c80d1002a 0xe341688380802b 0x179401b835d0d4e) (w 0x2f401b8099002a 0x15a00ac0e101a2 0x2bc1b68885075e 0x6c070839905ea)) (q (w 0x5405e835b0f4a 0xa60008099019a 0x20e44a48a37012d 0x25fc1d283b3100e) (w 0x3441ad80d706ce 0x26400a86350036 0xa61868029019a 0x25245b88a370791)))) (q (q (q (w 0xdbc44283af0766 0x6c00a87a50052 0xd6c05e80cd01c2 0x2641cc82f5015e) (w 0xc141a040158002 0x17ba00dc567074a 0x1f54554832f0f2a 0xee24d85fc8053)) (q (w 0x6a02bc3050749 0x184a00dc0150132 0xa203fc1150876 0x42c12a836f110a) (w 0x33c00a809905ea 0x10b4152800107a6 0x22e00d83cf07a6 0x1f543e784670051))) (q (q (w 0x5404c82f50082 0xa4403883cf019e 0x22c18283510682 0x14c43ba401b8036) (w 0x2e6c4bc80428053 0xa940f0836708a6 0xe641c685311076 0x1c444a81b7066e)) (q (w 0xecc1a080470f8e 0x185c09087308117 0x20e40fe842f0e06 0xa40e2808b1066) (w 0x54109811101be 0xe941d9835d12fe 0x26400d80bf00ae 0xdc400e8a948037))))) (q (q (q (q (w 0xf341094029802a 0xe64057830d07a6 0x16941b64057802a 0x1a0c311841100e2) (w 0x2b4c288838d0cea 0x94109835d00ae 0x6c00a809907a6 0x74038812e802b)) (q (w 0x235c04c802906e2 0x356a00ac01b002a 0x6e00083d107e2 0x192200ec22f0ccd) (w 0x11fa014c4850822 0xc2a02bc70319c6 0x41fa408b8002 0x36000800c811f))) (q (q (w 0x27ba04cc00113fd 0x41fd40df8002 0x41e0008a9c81c3 0x190a085c0011141) (w 0x4442413d8002 0x5160008c408287 0xe420a9c00119dd 0x4678417b8002)) (q (w 0x68e0008c0a8323 0x11f20d3c001076d 0x419241ab8002 0x6be00084b4835b) (w 0x4320dfc0010ed9 0x4011410d8002 0x71e00081c68047 0x88a0e7c0010b45)))) (q (q (q (w 0x75c12240018002 0xdc33a8055008a 0x4ec38741d18d22 0xdc33a8055008a) (w 0x19d402a822e8277 0x8743e341d5806e 0x72413d81d513fa 0x72609d80370cea)) (q (w 0xa2c3eb8aa101a9 0x6d40c08c4f0016 0x88406ac07b0f8e 0x15402281190392) (w 0x1a4409d80370cea 0x1f1c11041c983a2 0xdc33a8055008a 0x1a440e8813b03ab))) (q (q (w 0x7862aa821c83b7 0x51c0f088630465 0xa2c195803f0592 0x15402281db0302) (w 0x1a4409d80370cea 0x62c0ea41db83a2 0x4ec0e482e503b6 0x25a09dc69103a2)) (q (w 0x19d4348804500a2 0x4ec388849f006e 0x8bc348418b8e1e 0x1bfc03f85808393) (w 0x84c28086910a1e 0x36dc01b86750a22 0x19d4287838d0a56 0x26d438b407f806e)))))) (q (q (q (q (q (w 0x1c441ad80d700fe 0x14ec0c541d18e1e 0x4ec01586fe8317 0x62c38b81d103ab) (w 0x1c5c0ea819883a3 0x1fe0c581d100fe 0x62e17682ef1189 0x142c138853b0db2)) (q (w 0x312c01586be8333 0x359411582710522 0x66436a85550db2 0x31140fe8a7e8333) (w 0x74634382ef05d6 0x78436a80c10d85 0x75c17682e90f8e 0x23a060c68700aa))) (q (q (w 0x1043d084c7069a 0x22e400a8d548083 0x73c06485ee802b 0x2ab406086bb011f) (w 0x172c35b40c183ae 0x11402a81d10182 0x1714060c1990d0e 0x16843434199894a)) (q (w 0x66635b819900aa 0x520b6c16d0b8d 0x76e4f081d581be 0x142c28886d50d76) (w 0x62c36a41e985ce 0x1ec2dc80588317 0x66c13881990782 0x1aec4e0818a83ff)))) (q (q (q (w 0x7a429d86d903fe 0x5b413882910332 0x6640f480c10456 0x1b0c31486be82db) (w 0x2cc2f381110c12 0x27b40b6868705da 0x179a059c19903d2 0x73c0dc80bf0936)) (q (w 0x2cc35d8107011e 0x30434f816d03a2 0x24ca059c6c90332 0x182205fc2ed05d6) (w 0x1aec36c85e71842 0x14ec08c81150d86 0xe3436c40c18a02 0xbbc17588f882db))) (q (q (w 0x17a40b680b30d9a 0x2cc36684a305a6 0x1d120b6c64d0d92 0xb2a0c5c2eb05d2) (w 0x114343816d0182 0x25c24f86c88183 0x2ce06080b30d9a 0x143c1c680bf0db1)) (q (w 0x2ce36186bf0166 0x30617682e90789 0x6d205fc0bf0d85 0x1294364416d83a6) (w 0x74620885188333 0x2fe35f80bf0db1 0x2fa0e9c0e304f9 0xf7409840bf871a))))) (q (q (q (q (w 0x44c2e1837b0842 0xf62098c0b30cd6 0x164c45d80270ad6 0x3d407980f10906) (w 0x2cc33580d1017e 0x1b32098c131004f 0x71c1ee89e10b0a 0x25c28386d5002a)) (q (w 0x1adc03880770b26 0x1df405f813101ae 0x19ac01381130b86 0x7f436441318166) (w 0xd7a0ffc07b03d3 0x4c40ff86b706f6 0x1df402d81130b86 0x19ac17582e9004e))) (q (q (w 0xf941e240278166 0xbb417481110bce 0x1b0c01386bb0a1a 0xddc2f34027817e) (w 0x11434382e707ca 0xdc34f82cd0c9a 0x1aec21880b30cd6 0xb34343864d1446)) (q (w 0xba4022856501ae 0x19ac01b869f05da 0x143406041318166 0x1d1436640c1817e) (w 0xbb417784d483ff 0x1f0c0f98215817e 0xf9436a85e7017a 0x2fc28680c107c6)))) (q (q (q (w 0x1df2060c0b30cd6 0xa54599855f003e 0x62c36684670a76 0x2fc17381f90a02) (w 0x173a00fc0b30cd6 0x340406f807d0106 0x27c04d83d70efa 0xc445f4820d0016)) (q (w 0x9c01b82e708ce 0x19ac05f844101a2 0x1adc00f81ff0166 0x30435d82eb05d2) (w 0x7cc10a85070daa 0x164a00fc0bf0d86 0x198c0568153013e 0x30435d80d1003e))) (q (q (w 0x7e059866b0d86 0x6fc32684e90b85 0x92401b869f0f6e 0x2cc33580d10486) (w 0x105c15189928107 0x62c366853b0db2 0x19ac01b869f0262 0x150c343409f8166)) (q (w 0x25c28386d5013e 0x90c12480830d6e 0x30435d80d1003e 0x9c30480bf0262) (w 0x2cc33580370d3e 0x28b44d2401f8d86 0x200c5f380bd0656 0x7a403d87b702a2))))))) (q (q (q (q (q (q (w 0x9c17381990d6e 0x7c059866b006e 0xbbc00f8561126e 0x5b200fc0bf05da) (w 0x104421140278296 0x1ad204fc5c10107 0x2ce1ad812b071a 0x2fe23782650abd)) (q (w 0x2c002811312c9 0x35a060c0c701e2 0x46468c869b00e6 0x11434880450aaa) (w 0x75c4784073810e 0x1fa095c0730a76 0x35c1ad812b0852 0x84c08a811b0a76))) (q (q (w 0x4ae01b80730a02 0x66c13d802f04e1 0x110c1ca402f8a02 0x119c26485cf04e2) (w 0x4ac0d787ef005e 0x464039853b0236 0xdc06b835b03ae 0x1ce108820e805f)) (q (w 0x1022095c037005e 0x4ac01b802f0a76 0x1a445a389de805f 0x11434b8ae3022a) (w 0x4ae017803701ae 0x140403941318a76 0x1ce01b812b0262 0x46402780a10b69)))) (q (q (q (w 0x1cc10981310236 0xbc01b80d706b6 0x199c1b0838c805f 0x18c3bc82cb008a) (w 0x99c6844045805e 0x116022808680c7 0x114039c53b041d 0x9c41b0802f1776)) (q (w 0x14040394087808a 0x21c29d85d480e7 0xbe022802f0596 0xdec13c4045812e) (w 0x21e0178149007a 0x2e206bc3dd0125 0x14f437b412b8f6e 0xc52098c51108e2))) (q (q (w 0xbc26c414994e2 0xbc659812a82db 0x20cc3f288ee8257 0x25a0c5c02f012e) (w 0x66601780b91966 0x1bdc28880b50315 0x1d9c1d3418b8cfa 0x45c0888711009e)) (q (w 0x6640d7c0b50fca 0x143c1fb853c8333 0x2d46aa41e98ec2 0xfdc11e84e883e7) (w 0x66408b85d303e6 0x62c0d780b903d2 0xbc08c86af0cfa 0x1d9c1dc86ae8317))))) (q (q (q (q (w 0x5220ccc7111aaa 0x97a0a4c7110ece 0x1f0c1028b4b0736 0x140cc86f70292) (w 0x464382800b0026 0x62c3888111016a 0x52402783a68293 0x44408b87110ece)) (q (w 0x1d9c6ab83148293 0x1f0c3888737006e 0x2746d080f10136 0x27605a80050292) (w 0x1c4205ac8ef0089 0x62e0a480f10ece 0x1a5a0ccc1ef0ded 0x6be4198511045e))) (q (q (w 0xc541ee88490a79 0x1a5c074811901da 0x1c440c580051b42 0x19f437b814901e2) (w 0x124c45f41f3813a 0x1c140d783a706e6 0x18640028da10d2e 0x1c4407881f30cfa)) (q (w 0x5260a4809d0316 0x62e01785110bd9 0x62c37b81e90169 0x2760a4809d0cfa) (w 0x22f20a4c1510999 0x81c38886f71afe 0x2e9418683190dee 0x158404e800b11de)))) (q (q (q (w 0x15120c5c8330292 0x1bdc2fb8113009e 0xdfc2c58018835f 0x10342a2801f0706) (w 0x17dc38e85d308fe 0x1bdc6bf839b0ac2 0x2740c581af06b6 0x6638881130e0a)) (q (w 0x3e41008d3f0255 0x109c12f823f015e 0xe6c04e871117de 0x64382818b0dee) (w 0x8fc01b81228257 0x4ac04e86f717de 0x13a200cc18b0032 0x73c419412b8492))) (q (q (w 0x6647780190192 0x174a065c02f0196 0x2b40df893d0256 0xdc35781cf0172) (w 0x2b2065c02f0196 0x25a065c0cb0712 0x28c2095c02f0032 0x274382871117de)) (q (w 0xe3439c80370d5e 0x32c37b812b0a1a 0x62c0f7867c8317 0xbc00c80cb0dee) (w 0x3240cc867c8197 0xbc00c80cb018e 0x4c628781308197 0x29439c412b8256)))))) (q (q (q (q (q (w 0x31bc66f80df01fe 0x92412d826507ae 0xc5c0a88c370a42 0x4c06081491aa2) (w 0xdc35780c704fe 0x296065812b0cfa 0x13c05285450ded 0x2742fb81130e22)) (q (w 0xbc00c80970196 0x1abc076851e814b 0x3bc13f8037018e 0x29638280a50c32) (w 0x29433e81310089 0x168404b40a58032 0xbc05286970032 0x1a5c29d8cc0812f))) (q (q (w 0x16bc08982d9014a 0x12c12480451bc2 0x25c33e8037180a 0x6400285010172) (w 0x6601780a50d2e 0x1c142ff853b0e71 0x2fbc38880a50d2e 0x15ba00cc09d0032)) (q (w 0xbc0d04097805e 0x29601782bc813b 0x8ca065c02f05b5 0xbc16c40ed805e) (w 0x4ae017843281ff 0x10fa098c01f0b31 0xbc4c9418b805e 0x2e601780b88333)))) (q (q (q (w 0x35d20d0c02f0ee5 0xbc27041af805e 0x7be01784b083d3 0xf7a0f9c02f1369) (w 0x7c1bf41f9803e 0x8160178c7283ff 0x160a0aec02f02b9 0xbc1164207805e)) (q (w 0x72e01781ca841f 0x6220c2c02f0309 0xbc313401f803e 0x59e01781668313) (w 0x7d2017c02f0bd1 0x12842b941f58456 0x8562aa83488423 0x59a10fc03716dd))) (q (q (w 0x15ac05641678a12 0x37bc3984221802a 0xdc27781f08447 0x2fa412d8c7883e3) (w 0x8a60b68168844b 0x8b633e88f70cd1 0x84a118c49f0089 0x320c398423382da)) (q (w 0x1ccc33d86ad0d2a 0x24e04984c88483 0x169a07fc24901fd 0x3cc04241318262) (w 0x6e4052424581f6 0x976562804484b3 0x1832137c8cb0d59 0x185c0fe84a50f8e))))) (q (q (q (q (w 0x9e63af861884ef 0x252213dc16d0f1d 0x2382145c5cf01be 0x78c2c7428d967e) (w 0x2d54014868283c7 0x24fc27581650efe 0x19f43f88949194e 0xa4e0c587148053)) (q (w 0x3b6076814708bd 0x11214accb30089 0x6c00a42978ec2 0x15ac1ed401b8216) (w 0x297405c42a587b2 0x6dc0b28190854f 0x141c1174191836a 0x36606c873e855b))) (q (q (w 0x14a15ac1d90171 0x2440fd813d0136 0xac3814053825a 0xc52015c53b0e66) (w 0x12ac0ff40918412 0x103408f85d1070a 0xc54381819b0e32 0x185a04dc2dd008a)) (q (w 0x26e381809b02fa 0x26c1ad80910089 0xda40f24091822a 0x1cc40eb85550056) (w 0x36142fa83ed016a 0x361400a80910232 0xae08c809107ba 0x143c13880510d29)))) (q (q (q (w 0xae01b867b0056 0xfbc1a782910af1 0x2460158037002a 0x24401b87fd0089) (w 0x18dc08e88fa8137 0x20cc2aa8d9b042a 0x24437a802b0136 0x24601b81190bea)) (q (w 0x143c02a82710d29 0x185a04dc0370cf6 0xde43818115014e 0x244372809b0e5a) (w 0x2e40488ac5008a 0x45430b402b8056 0xfb40be87028123 0x17d4048802b0e62))) (q (q (w 0x6e4049402b8232 0x1cb416e8373014a 0x143c01586ad03de 0x24e0e680b88123) (w 0x329a04dc1750171 0x13cc02240a59912 0x2c6469b8ca6814f 0x47e52a80b8823b)) (q (w 0x2f7209ec18d0171 0x59c38241758a4a 0x63618d821282fb 0x1120e6cd3b0b79) (w 0x64447041fb899e 0x1ce424f87328323 0x61e133818683ff 0x19bc3018c1d0cf9)))))))) (q (q (q (q (q (q (w 0x32e14d80ca8413 0x6420d9c1b30171 0x1faa0c8c151051a 0x1a04682829f03a2) (w 0x98428c41d18fd2 0x35c3ea42158dda 0x5434640d7802a 0x540b4426187ba)) (q (w 0xaf61ee83e30537 0xa4418741ef83de 0x161c0fc42bf89e6 0xb06118870e83f3) (w 0x612118c2310d59 0x21404b41858a12 0x93e127866e812f 0x1482075c0eb0171))) (q (q (w 0x11c52e42c387a6 0x12340fc40479006 0x7e61d3839f068e 0xb16398849f0e6d) (w 0x712163c4a70315 0x94406c42c989e6 0x2924357423d847a 0xb2e34286ad0d6a)) (q (w 0xb3638187fb0e1d 0x2142167c7bf18dd 0x15fc47d8ca70002 0x60e23384fb0306) (w 0x6b40ec89f71895 0x119c0ca88fb03c6 0x13ec1f78a1883b3 0xe4c23381d902f6)))) (q (q (q (w 0x8e239802282f7 0x766131826d0a5d 0x20ec0428199136d 0x78e27b808a8333) (w 0x37aa131c2910f11 0x15041eb425b84b6 0xa2e2e7828b01be 0x1882168c2c308c1)) (q (w 0xa440bd42d387e6 0x2d5424881ba82f7 0x329c000893f04da 0x6ee233802d0efe) (w 0x29601680a50d05 0x80c00a83ef0a35 0xb400a82288407 0x75c19a815a85ab))) (q (q (w 0xdc33d8a5903fa 0xb6e03f883885b3 0xb8637084a10e21 0x22d43d0806d1595) (w 0x10420042e3802a 0x2b43ed83af0286 0x692020c015105e 0xe4c0ed42a18542)) (q (w 0xb96015870e83b7 0x1b61c7806d02b5 0xb9e016850d0535 0x5a174c1d70879) (w 0x34f42df40178b16 0x1c146e6861885d7 0xbbe2aa829685db 0x80a17ac3dd0029))))) (q (q (q (q (w 0x31742cf42fb88b6 0xc3c11f81688603 0x63c0b4423f8e9a 0x127c03d823f05f6) (w 0xdc02282911066 0x63e08c82e50a1e 0x143c0c782db0089 0x8fe5b982dc831f)) (q (w 0x63e287818f0169 0x70c30642dd871a 0x11c402880150172 0x5a4302861f0b6e) (w 0x105c17c42fb8a22 0x1c2a17cc69d0b7e 0x13c4ed86ed19b6 0xbec17c8471002a))) (q (q (w 0x454022851102d2 0xbe617282dd0236 0x11c400a84230dcd 0xbe434b85d31a4a) (w 0x454022851102d2 0x7fa17cc2dd0236 0xe3413c80ef0542 0x133c08a80430ece)) (q (w 0xb940c782f9093e 0x1444238829a831f 0xb7438b8d070392 0x1fc16d811b0512) (w 0xb940c786910e22 0xf4043827480ff 0x21e0eb87c6807b 0x56e0eb807b02b5)))) (q (q (q (w 0x2dca0c7c2ef00fd 0x3540de41c985ea 0x68c15b87ef0492 0x75c18981470296) (w 0x4641c6818f03fa 0x1fc04682e5006e 0x7940ee81ac81ab 0x144428781690a8e)) (q (w 0x359414b8467008a 0x8fa0a5c07f01aa 0x56c047821d06e6 0x75c08c80d5010e) (w 0xb940a581fd05d2 0xdd46e1415b80fe 0x276a0c7cdc51a2e 0x3714306818f0502))) (q (q (w 0x12940fe81d702b6 0x46408d81150296 0x4ec03f82e501aa 0x53c05c407f80fe) (w 0x1d603a80b881ab 0x2e203ec19b00f9 0x75c05c413b836a 0x53e0cd817e8297)) (q (w 0x2e20adc19b03cd 0x54405c417f836e 0x1be03780b882a3 0x2e2034c0690171) (w 0x66c0f6407b80f6 0x6d60cd81ea831f 0x20ca0bbc1770171 0x201c05c41b78336)))))) (q (q (q (q (q (w 0x75e44980b8837b 0x2e20eec19b1191 0x2e9405c4107820e 0x7ae0cd8a9483cf) (w 0x2e20f6c19b1551 0x268c05c41fd9522 0x8fe58480b8843b 0x2e213ac32b0171)) (q (w 0x295c05c42818fca 0xa6e40180b88513 0x2e2150c7890171 0x66c6cd42b7986e) (w 0xb765b280b885b7 0xa3a174c7b70171 0x292c05c428f8336 0xbd65ba80b885df))) (q (q (w 0x57a17cc19b069d 0x66c0d5415f8336 0x14602880b88357 0x2e210dc21b0171) (w 0x113c05c42fb9246 0xc1e51d80b88607 0x72a184c19b06c9 0x36c05c41cb8336)) (q (w 0x43608680b881b7 0x2e2092c19b0249 0x73c05c40018002 0xc2e62e80b8839f) (w 0x2e211ac2350171 0x40405c4227844e 0x4600880b88203 0x2e218dc5a90171)))) (q (q (q (w 0xc4c05c43219532 0x23e04780b88627 0x302013c0270171 0x52405c40c18336) (w 0x66e0f880b88293 0x2e20c3c1870171 0x98c05c41f1851a 0x1b603680b884c7)) (q (w 0x2e2043c0870171 0x64405c4047808e 0xa3618080b88323 0x2e2171c2e30171) (w 0x6ec05c417582ea 0x11b40f185308173 0x1fc01b867a8377 0xe34173822e83c7))) (q (q (w 0x8be01b807f0cce 0xf741f280150425 0x19d4117868307c2 0x4642f081150c06) (w 0x1a02117c03700fe 0x52c10981e105b2 0x129c00a8791010e 0xd6c11783fd14b2)) (q (w 0x78c01b807f0cea 0x19bc3e58672810f 0x45430181e3010e 0xdc03f86670cea) (w 0x2e3a043c53700ff 0x2fbc2ff414b895e 0x1b615a806c83c3 0x1c220f1c1b90935))))) (q (q (q (q (w 0x159c18d417d82fa 0x5f60be86fe845f 0x97c31481670c39 0x8ac109817d0736) (w 0x184c06e88d882fb 0x39c31540dd82fa 0x6ec29a417d8e12 0xbcc17140e181c2)) (q (w 0x10444bd41bb83aa 0x1fc11886ae84bf 0x59c38742318a1e 0x4441174167893e) (w 0x6414680dd056b 0x84c16284cf02ce 0x8ac4778291061e 0x80a06ec02f0462))) (q (q (w 0xa4447781f700f6 0x17d46c280aa82cf 0x84c1cd82cd0222 0x18a413c40ab8456) (w 0x6414682b5099e 0xe6c055849f0e22 0x84c47782910146 0xbc26780dd02ce)) (q (w 0x127c35640ab8456 0x105c0a540dd8d5e 0x2ae05583688297 0x2ac0b3c1b70089) (w 0x8c61c680ab8a1e 0x1ec18c82550375 0x95660d868e8377 0x21408982110b7d)))) (q (q (q (w 0x1a440dd868b04aa 0x1a74243807f0d0a 0x344434a86970462 0x8ac0fd85110426) (w 0x8461ee8d0e83f7 0x54182857905f1 0x24c4345425583aa 0x574288821304aa)) (q (w 0x1a743b284870d36 0x2ac11586910462 0x1fc34286950d12 0x520fdc1fb0d2e) (w 0xaf444f428d87ee 0x1fc162c6a90d66 0x3640f782c0859b 0x17fc02140d98ec2))) (q (q (w 0x1c4439b8297057a 0xb3411e80d90e72 0x1fc3b082310456 0xb2a06cc761016a) (w 0x7ec028807f0462 0x70c272814083df 0x1ec412a86a30832 0x364055822b008a)) (w 0x37435686af0d42 0x1fc35482310d6a 0xdd83de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1121528812863365166),(3,1139547611097399374),(6,98967590600843),(8,1121496922394984494),(10,14497276111),(11,117572094628572457062711368),(12,16107331696),(13,118211392774286),(14,837769594168786998),(15,14315123814493904920648),(17,1121528812863619186),(19,132502493708334),(20,5050854839441391860795375176343606),(21,12952879201),(22,119309226369078),(23,7718420535),(24,66526963753040),(25,9187564040476259909775),(27,1581239),(29,9297843628467057778736),(30,41875022812958481354941072539472633943),(32,9150670546281526853782),(33,16107036762),(34,966766),(35,7490215864073224044590),(36,1121499123901980838),(37,968376736503873600),(38,71333560175304735051579531),(39,131955220938833),(40,65424901726254),(41,5131957243779634189048558698709126),(42,132499137585207),(43,138545579434072),(44,963873136138149934),(48,12281446446),(49,136901479940249),(50,968374534997680271),(51,105561035989039),(52,9731956782),(54,132505043869742),(55,9597706286),(57,14429937710),(58,9597673518),(60,563014831788744783),(61,13892706350),(62,7600707155339020124207),(63,1581242),(64,76171514199762114736406643),(65,563003285842812945),(66,1135012671697158205),(67,102262501130287),(69,116561924391106),(70,139104395567159),(71,968387731150389294),(72,36574249271914378452992055),(73,132503030833198),(75,76169411023201243192893495),(76,76171514199754417685233858),(77,102815948431406),(78,495422350444281870),(79,58033752566798714579574848),(80,1134990675491348560),(81,16980508762),(82,623997044324253031101750534198),(83,136353804083310),(85,131953878523959),(86,118211594543254),(88,1067415241476407344),(89,58034195239113588367425595),(90,16107815030),(91,76171514199743421360849076),(92,626472924402868864484817420334),(93,864776894657552411),(95,9298280510074224189555),(96,927842139089559599),(97,101167351947411),(101,12684107824),(105,968387731620159603),(106,100616522227758),(107,8338896709044176601144),(108,136355549495351),(109,1116995521522630702),(110,131953878106167),(111,1121515618656944322),(112,9335174009767455031449),(114,5050852365374812762992500056113287),(115,1116978477548396571),(117,124258102992942),(118,70125630569910185050431510),(123,6936818045461833425043),(126,968387731620257906),(127,12415672380),(128,11409612846),(129,72542633375179229123436558),(131,118211392626734),(133,118211392749710),(134,1085468677547900974),(142,75264524565534477898915992),(143,1085462629361762350),(144,544988887333396509),(146,534855083486272515170798485551),(147,9298023806542314602512),(148,873790146729820294),(149,64878367432783),(150,873796743799586950),(151,124804368777350),(152,1625854446699905096),(153,873791246241448070),(154,873793445264703622),(155,873797843311214726),(157,96768164479022),(158,1121528812326428718),(161,1085484072456282306),(162,98967590625448),(164,100615179878446),(165,309519166071363251264496820253),(167,94569476735023),(168,12282290222),(169,118211392749707),(171,100617193595030),(172,13282191719156867989543),(173,7084346956007787855919),(174,7919771695),(175,9187564045975093166127),(179,16107094063),(180,14362820694),(181,1117024664151335078),(182,7718420567),(183,1121523864993980569),(185,118761685926041),(186,74962256271178172065538094),(187,95119232557102),(189,9335174030109225132147),(190,74959156740753189589671995),(191,93469629595694),(192,102266125508746),(193,75264524619585371485241488),(194,66526292598831),(195,136901479833646),(196,136351656599662),(197,8121114734),(198,64684246482192780692512797),(199,1080969475564634159),(200,100615381434414),(202,136905372598445),(203,138546787246155),(204,623997044324361159832126062657),(205,594267440659900174887608541230),(207,9150454357005060964520),(208,544983387358937113),(209,98967590600871),(210,37783027522077269000945690),(211,8892375600152152965314),(212,6715263423305535389750),(213,8338896709048270651439),(214,1121528810447405224),(215,355810761995796494),(216,9298023808194401697969),(217,96768432914478),(218,8855234387083904811055),(219,16107036719),(221,1121528263040688174),(222,936862534228598830),(223,118211392749713),(226,13892501614),(227,1121514518608445587),(228,136353334624345),(229,8855364976075103133738),(230,450653700241579530729233498160),(231,118211392749614),(232,623996740285017210421688885302),(233,9150562447244609880232),(234,1121514518608445634),(235,103915459821614),(236,1121523862712033394),(237,136905372655823),(238,9187523508080217366575),(240,72543445067957168524501083),(241,97311141584921),(242,1121528812796248178),(243,113812742160430),(244,544998784213147727),(245,1017922379651792943),(246,8338896709048270372911),(248,100617461874734),(249,68727396507755),(250,1117025211222253623),(251,136904365957321),(252,170158963913394003522853561731118652522530),(253,131953878057015),(254,13893132334),(255,138554572243055),(257,1121514518608412814),(258,53330676514864),(259,7919722543),(260,72543150055177021295435830),(261,8855364976076176875535),(262,837768498751094899),(263,309518259229280469215993004079),(264,977383382110183482),(265,14362787926),(266,623984043944189859476573528124),(268,1135039061318139918),(269,8338892204898954141742),(270,7158129427602614665262),(271,9150458859502760444038),(272,968387729405657203),(273,8892303521663098486890),(274,9187523502031762809013),(275,9298280541963148419118),(276,117660227362926),(278,76171181937670413842776118),(279,7896026205001733988398),(280,139104328564791),(281,117659958927470),(282,68312241588285013492162606),(284,138550679633974),(287,8892204436974610825262),(288,9298276011422801903722),(290,1135012669616644157),(295,1080977172481302582),(297,1116998272919207993),(298,75263565303314148940988463),(299,1134959887018057776),(300,11878801464),(301,1121514516997644435),(302,13825392687),(303,75264524164657479972036667),(304,1117006519524335674),(305,127555630686254),(308,1117005964735357015),(309,1099002567986659442),(311,864793387331870763),(312,1532018),(314,96768164454446),(315,792727003375460380),(316,131951865225244),(317,7895864064968580030574),(320,113809789468718),(321,62126769537071),(322,32989308600346),(323,9187442432289728290988),(324,114363102445614),(325,5111783787105498671742005539946611),(326,136903627759769),(327,97318255804463),(328,1859699),(329,136347160264800),(330,131955220725807),(331,16643899447),(333,100616723611694),(336,127558516924462),(338,968382781603332211),(339,837760799686606894),(342,66528171900987),(343,15235178610),(346,963870386352644142),(347,118209849516078),(348,16443531378),(349,134705409843314),(350,932347385568043097),(351,1117024662875725939),(353,64987548226604016281632883),(354,9298276019669541797952),(355,66528171876399),(356,1117010369224532078),(359,74960485185555171400753211),(360,68312241858540031716933747),(361,9298280541962410467443),(362,7637789816109721829430),(363,292766964886405167),(365,9298280541963148509231),(366,136904365645870),(367,623994322949576061905988755504),(368,131955220668512),(370,1581162),(371,7637789816109990305846),(372,100617260548142),(373,460557220555862572928426524719),(374,72541305124040281116237883),(375,127558516809774),(378,101167352135726),(381,1085458779393343534),(382,121510464962674),(385,8375659570264091476014),(387,118207835856942),(388,1044959370579157039),(389,124258706579502),(391,9150666048729750560883),(392,1121514517198987417),(393,837766299258241070),(394,6510313560),(395,136903627710614),(397,86321730248750),(400,837760800559054894),(417,968382784086392978),(418,968354193495605302),(433,495439944778039310),(436,16912957555),(437,76473745672688416541237442),(454,2072690),(457,16712081603),(462,4612122903329330552849),(467,6510313552),(468,136905641074802),(469,136905372426409),(477,35738154917936),(485,963875881360449600),(496,68725987016733),(499,1116998268691046464),(527,3947959051882494025745),(529,53332488609809),(530,508942495175229478),(533,62128917250127),(535,1121528812863660146),(538,101167351881842),(539,1121528812863398002),(540,544999332425162777),(544,102266863411315),(545,1135044009322422387),(558,127556637737075),(572,3947959048583220944910),(573,1121496924475957398),(575,53332488708184),(577,6863013045421294633075),(589,35737819283481),(601,1135039612819472587),(603,35738087718941),(613,1085495067303846033),(614,100616455217266),(619,64878568497199),(623,1135044008248418419),(633,136353804116083),(634,35738154827823),(638,963856090151149596),(639,1117005965272440910),(641,864753807128240192),(649,680108420758126662),(652,4612231019409416134716),(654,7600923335263932358715),(655,6752183906659956383770),(659,113262583472192),(667,105561036013615),(668,136351656632435),(673,35738087784477),(681,113811735658631),(685,1121528810648805490),(686,100615448510550),(687,9298280537012527595635),(689,563012080190840879),(691,963870386017198219),(698,13825335386),(702,544971292194054161),(708,9298239982625782235183),(710,9187564040476729917640),(714,9298239938639344369729),(717,436899196600541213),(726,80273610948714),(727,1080969473349263407),(733,136347495669789),(743,136905372573872),(760,113262180819002),(767,68725987041368),(773,9187496480434535473299),(785,819735405792378934),(786,837749804301860922),(788,436899197137412125),(790,927821796849270862),(794,80273610948704),(796,436896997308817433),(802,1135006073687965820),(808,113812004331655),(813,1135009367189028922),(815,9298239979321207300143),(817,1695879),(932,105561035759663),(939,1080969475833340048),(942,896276804355612686),(945,74960485185570016753885243),(948,8855301932278463569979),(949,968374534997622918),(957,13087727702),(958,118209782169742),(959,1139547611097399465),(960,9150125543098864492570),(974,475423986818706653587249487936),(980,824243403734728790),(982,1135043459901522039),(988,9150404798711757217846),(990,563003284097818672),(992,136353804116064),(993,1121496924475826326),(996,1117010367815278650),(1000,7932924192900087103622),(1001,102814740168794),(1002,127558517186767),(1007,8855401038957050036310),(1017,864770300876505137),(1020,9297807599673260384344),(1028,37783101309056312618262587),(1034,927847083804196911),(1035,623994322433215862025000280111),(1036,1597606),(1041,972895731307700371),(1051,7449870383),(1053,16912711773),(1054,131955691233424),(1056,114363101986951),(1075,1116998267818156087),(1085,83570333442072),(1091,873799495061749898),(1101,1117012018828214457),(1106,136905372745894),(1111,1080943079768596527),(1121,56826413423925238221193367),(1123,1116998273120706712),(1143,16107815023),(1149,136905372598448),(1151,9298239979324428787770),(1153,9150404801458388541468),(1161,132506319249577),(1166,113809789468811),(1167,1017931177355690118),(1176,4169450602749730758703),(1180,6715029224029075980314),(1182,116010826260627),(1185,136904365760681),(1186,1121502422705283248),(1188,136905574195416),(1190,14564319433),(1204,65289927052778483911098447),(1211,4612194984015327404061),(1212,1135039612819472588),(1228,118210855911559),(1231,138554640113865),(1234,114363102224523),(1237,481935193277063238),(1243,1135020368278552672),(1252,132506319511753),(1262,14497276039),(1263,62128917282895),(1269,1085473625619234989),(1275,1139547610493149365),(1277,842273746773524627),(1278,13825335392),(1293,62126769504303),(1303,113261912383542),(1305,819741454247182390),(1306,563003285641371677),(1314,436899197540114461),(1324,131953610055734),(1325,113812742193290),(1329,842273196279382070),(1338,117112015798416),(1362,7711671320714378879023),(1363,124259244040358),(1369,8855432564711244300430),(1377,932357286340444298),(1378,13825335343),(1398,9187564040474582122543),(1400,56826413423925238221193362),(1408,102814606057614),(1420,136905574195384),(1435,85221144526906),(1444,119304595710031),(1445,7158178974346951868550),(1453,9335174027362191507637),(1455,1121521114201645228),(1457,131957033476281),(1464,136349643120727),(1471,16711704688),(1472,8855364996965891448886),(1473,6752183951195412414550),(1474,83569997979735),(1478,119311374590104),(1479,68723839295536),(1481,563012083009683516),(1486,4058576456583313965070),(1487,66526963761232),(1507,103916131229846),(1509,9187564033877646639256),(1519,100615649910926),(1524,1121523862846480534),(1527,1080981568514555993),(1530,517946396499173414),(1538,968376736571383955),(1551,6899906541816393212058),(1557,136905372442797),(1558,968375087236792467),(1584,101712409403439),(1585,1017931177355690127),(1591,68723839295544),(1601,563016478237351991),(1618,113259899117592),(1619,136905372663992),(1623,9150512881256066572303),(1625,131955220668463),(1627,7600923328665922953231),(1630,1134986277444886544),(1631,995410430440046736),(1635,927827290380263451),(1640,563016480385097815),(1645,508960090314367005),(1649,138545579434077),(1660,1116994970222714923),(1663,9298276008122253246511),(1670,37783101309056311812956207),(1673,1117010369157455950),(1675,9150512885652569923662),(1679,9298275991627162722397),(1682,9298239962829606887517),(1684,9298122867041077305433),(1687,136353804116058),(1689,1117024663345487984),(1694,4612194984015662800913),(1699,1116971880411979792),(1702,1135009369000632363),(1704,1117024656970113136),(1708,968376736504135827),(1711,102265051127866),(1731,4058720588815363350542),(1733,4462655056206179551408873255616652),(1735,968374537212289166),(1736,76171181937670412097519674),(1740,101712812056624),(1742,752164363649351735),(1745,481918149437284378),(1747,113809789468807),(1761,136353267253359),(1762,138552290541679),(1771,9187528005632128393366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x50611881ff0089 0x126a0a5c29f0295 0x4442fa81130fe6 0x1fc24f814b04f2) (w 0x1140a080dd03f6 0x349407781a48297 0x7820d2c29f0c32 0x6ec02181a50222)) (q (w 0x114477814b0e5a 0x36411881fb0282 0x10e0fd805101ba 0x1c3c38b805103e5) (w 0x8c40fd80430e22 0x952028c1670087 0x52e36d81418456 0xeb4212813102b1))) (q (q (w 0x10ac4ef84890646 0x52c37682df1262 0x2ac39987291a9a 0x7040db80d90462) (w 0x1444109804301ba 0x7045c7822b00a2 0x14602180dd03f6 0x1b3c06c80ab0281)) (q (w 0x1b9c08982ec8157 0x14dc28882130156 0x1ce4396820f115e 0x7ec115807f00a2) (w 0x10c0db80dd0462 0x8c403f80430b12 0x1ec19082808087 0x6c0c6860680a3)))) (q (q (q (w 0x84a055c07b0222 0x2ac12980d70f3a 0xa5c29382bd0d4e 0x1acc34281f50456) (w 0x1aa4148804300fe 0x1ab4033838d00fe 0x19e02181f500fe 0x181410981210d1d)) (q (w 0x1a4411581110036 0x8d40e740ab80f6 0x6040f181b281af 0xc5415a8d5e81b3) (w 0x2ac2f180d701b2 0xa5c2f8826100f6 0x10c046822b0d22 0x2ae34d829100ce))) (q (q (w 0x10c0468d9d0625 0x96403382510156 0x5f206ec06704a2 0x486088861d0b76) (w 0x150c06c82b50c39 0x84c09082530bf6 0x3746e1807b01ae 0x10c046822b00fe)) (q (w 0xa5c055829100ce 0x7d40434067871a 0xe32043c0670086 0xaf439888670122) (w 0x129c56288370e62 0x19e033807f010e 0x2f2a043c2070e61 0x1dfc0b080e101be))))) (q (q (q (q (w 0x57c5768309091e 0x2c62055c46708b2 0x51c27c8bf50492 0xa4416e8459035a) (w 0x178a06bc467011a 0x84c06b86910c72 0x69c5ad848f01be 0x252458c832704da)) (q (w 0xbbc18681ad09f2 0x8ac14880ab08ae 0x119c2568b7f011a 0x19e1c6804300ce) (w 0x1a440f282110001 0x144402a82130d3a 0xa5c033822b008a 0x9ca000c02f0086))) (q (q (w 0x10dc0b282bb02e6 0x8440f28ca71292 0x154109869d0d22 0xa4403f80450a22) (w 0x19c021800105b6 0x149a000c2970456 0x1fc0008067058a 0x984033865a80ab)) (q (w 0x23600085f10d22 0x23c00d81b90075 0x25a01dc07b020e 0x25e033807f0222) (w 0x51c0288567054d 0x84c04b85fd0342 0x371439f807b0076 0x15400080670456)))) (q (q (q (w 0x94c26080ec8077 0x23c00d80af0512 0x1ec0e78319020e 0x345a00dc5610456) (w 0x1466e183ed10f6 0x6e00d8c831b85 0x347c51a829f03f1 0x219c48187250c82)) (q (w 0x31bc128824b049a 0x84c3b1822b0222 0x154046803b0036 0x1fc02180670002) (w 0x23401d82cf0456 0x6e115807f00aa 0x8ac00d84a70481 0x6e03f800100ce))) (q (q (w 0x50c05083f9085d 0xee2568b7f06e6 0x15609781291149 0x25e40d681d91719) (w 0x119c0ca8023027a 0x17c412f85748047 0x2366e2852713fa 0xa9a047c06706d1)) (q (w 0x25e03d81e708aa 0x9ac04b822f0245 0xebc58c8273042e 0x50c21783a907f2) (w 0x1b4013808f0046 0x8ac03f81db00f6 0x10c2568b7f00ce 0x19c03f808d0036)))))) (q (q (q (q (q (w 0x8e021801b0002 0x1a54399825f0e05 0x8c25388370d5a 0x6c000806700fe) (w 0x29640c440018086 0x6e000829102ea 0x1a0415e838d0471 0x8e000801b0cea)) (q (w 0x20f405480cb0209 0x2240918ab30eae 0x2f401c89a50372 0xa9c19080470276) (w 0x1840a481910536 0x6c03d802302a2 0x2024341402380fe 0x9e339838d0cf6))) (q (q (w 0x19a4333867d0cea 0x8ca021c00100fe 0x4016801514b2 0x2694044819a80cf) (w 0xa6c09d82a702ee 0x19e03d806702a2 0x1b60ea82ff0405 0x236000807f0459)) (q (w 0x412021c0670085 0x2acc09180a90362 0xe4044883d0eae 0x4ec1538047134a) (w 0x61c0a4832102fe 0x10c0a8838d00f6 0x8e03f802300ce 0x79c140830d0a25)))) (q (q (q (w 0x18a430182b51466 0xb9c33a86730736 0xc2c016801502d2 0xe614880010cce) (w 0x17fa021c25f0ce5 0x1a043418675057a 0x1a0c33a825f0002 0x199c01c838d0ce6)) (q (w 0x8c000807f0cd2 0x37c411808a8073 0x13040de404785a6 0x1ec153406784ea) (w 0x8c14882a100ce 0x4ea033c03902a2 0x544030807b04b2 0x8c033810d0492))) (q (q (w 0x1fc13740238072 0x16c03581028073 0x76000801c80cf 0x8c253800105a9) (w 0x22e10380228113 0x23e339838d03a1 0x199c33d80890116 0x1ab2044c00100fe)) (q (w 0x22e011807f058e 0x4442e8857d0be9 0x11fc20986170226 0x1c0c04582bd0046) (w 0x8c0438023058e 0x22c41b82928117 0xe8444d408b8046 0x27241ed8221127a))))) (q (q (q (q (w 0xc6400a80d1061e 0x224148808b09e6 0x25e0b380228117 0xe3410382bd00ad) (w 0x11202bc08b0046 0x15c04340a1906e 0x1f4202bc0230142 0x3f40a9810b00ee)) (q (w 0x44467f408781a2 0x17fc28480230392 0x1f041c687ad1a5e 0x22c02b808702d2) (w 0x21414140578112 0x22e02d836c8113 0x654615836b0aad 0xdb2050c1a30922))) (q (q (w 0x22c5ce40af8966 0x173c1c381b90966 0xb9c1c6408b88ce 0x19f42b180450d06) (w 0x403f86690cce 0x2b2065c023036e 0x34411040ad81a2 0xe3404b850d02d2)) (q (w 0x205c31240d78196 0x2ec6d140d980fe 0x34f42e08113010a 0x1abc35686a90d6a) (w 0x8c06b807f0d0a 0x10440898d908177 0x1a7434a868f05d6 0xeea06ec02300fe)))) (q (q (q (w 0x44c3fc40df848a 0x2f46948a450c3e 0x1fc38580df123a 0x2e3c06e80230382) (w 0x37601181c101ba 0x186431483c307c1 0x1ce43de88af0226 0x8c06e86970e0a)) (q (w 0x25c05d865f02d2 0x364007807100da 0x32c331802301ae 0x14c091406d80ae) (w 0x71c0df860b185a 0x2c0098663051a 0xa441148943018e 0x6dc02b807f071a))) (q (q (w 0x14e03680cb0046 0x3a407880850509 0x1ab401c806717be 0x19e011807f0d0a) (w 0x2b4148860b1279 0x318421a4087810e 0x6dc03380450a1a 0x5a402980190046)) (q (w 0x15c065806d010e 0x1c016838c80a7 0x19e000805706b6 0x19d403380430d05) (w 0x403f86690cce 0x282021c05700a6 0x22944a189f7034e 0x253414884670726))))))) (q (q (q (q (q (q (w 0x14c1ad8007071a 0xda4003c0570086 0x1561c9805480cf 0x154038803b015d) (w 0x119c03380070cc6 0x15c02981db02d2 0x68c01d819480ab 0x15421a84cd04ca)) (q (w 0x19c2ad81db02d2 0x15c0218053000e 0x6e455288fa800f 0x9241d48b188077) (w 0xa7c04582d70132 0xec0b6838d0e2e 0x20dc0b881db02d2 0x1a4436286a90e1e))) (q (q (w 0x8c03f8053000e 0x5c00f400780ae 0x4442f083eb074e 0x19dc66d83390c06) (w 0x41e080070cde 0x2340898208802f 0x7e00380010d06 0x5c30181130351)) (q (w 0x19bc00f80a319b6 0x1c1278b810cf6 0x93c11480010cfa 0x375a00bc0070002) (w 0x54415b82a105a2 0xa4400d801701a2 0x6e00388ef0452 0x8e06881510905)))) (q (q (q (w 0x19d401180110525 0x6c17082290002 0x6e0ae8011800e 0x16c2418d8f048d) (w 0x33e4212809d028e 0x6c28383e70382 0x1c0088cb300fe 0x4200dc01701a2)) (q (w 0x6ba011c007052a 0x181c08985af196e 0x1a8c01c86a719b6 0xe6008807f000e) (w 0x8941068c610485 0x34424182a508a6 0x1a2c28e83ba8077 0x30a021c00700fe))) (q (q (w 0x2d244b4405398c2 0x10c1bc805300ab 0x1c659803b0182 0x22201dc1c101a2) (w 0xec01c404380fe 0x6e00b80110036 0x6c0b4850d0045 0x1da4074851e8037)) (q (w 0x22bc03281130efa 0x8e06880190d5e 0x32cc027820b06c5 0x1da427a40398dce) (w 0xc3401180390226 0x1abc00880d1054a 0x1c00c869700fe 0x8a200bc0170036))))) (q (q (q (q (w 0x4400b80071966 0x173402e8362802f 0x6e3708cb3009e 0x6a011c4b70c25) (w 0x30408982a5061a 0x1c34880d10046 0x1aa40e080010cea 0x4400b871100fe)) (q (w 0x1c0088cb30452 0x1fc03086688023 0xe3400f40178002 0x1bc181401b8022) (w 0x52415b819102d6 0x2e0a00fc0d102a2 0x5240c8807500de 0x441e0801b01a2))) (q (q (w 0x401386668037 0x344a013c0170022 0xabc631403b8856 0x14e0a8819105d2) (w 0x2f45b8803b0089 0x5a400388ef00a6 0xee00880270036 0xba403a806f0259)) (q (w 0xabc17a40538322 0x1bc14d817716be 0x14c066891f0606 0xec0a881491032) (w 0x44003801b004e 0x16bc65b84788037 0x1ab435380b30226 0x1c03f86850d46)))) (q (q (q (w 0x158c1c686ec804f 0x23fa01dc0070d16 0x49c02e82190f7a 0xec1c680430226) (w 0x6c03f80270382 0x2d200dc011000e 0x44003801f1a66 0x7e000801b0cfa)) (q (w 0xe340688bef0b29 0x1b3c00f8053030e 0x19f400c807f0d5e 0x7e00880010036) (w 0x44c2d7820b08f1 0x1cb419c859b0c32 0x1b9c34b807f0e0a 0x6e00d801f000e))) (q (q (w 0x9d40dc838d04ad 0x54402980cd0c6a 0x1aa436286910292 0x400d867500fe) (w 0x44c01140118022 0x70438781710396 0x1fc35480110e22 0x46003801b0d22)) (q (w 0x1a9a00dc3070ed5 0x98c05c401f8166 0x44233800100fe 0x405286668047) (w 0x98c01180170022 0x2912011c01108ce 0x19cc2f0860307da 0xbec0a886750d02)))))) (q (q (q (q (q (w 0x403481170226 0xf6200bc0170022 0x2e7c18681690f72 0xdec33d89ab0062) (w 0x1a0401685bd0ce6 0x1c00086750cde 0xf5c0f881d2804f 0x86c06882b70586)) (q (w 0x544148891308c2 0x1c03f8017004e 0x14e43a440178022 0x1c000807f0cde) (w 0xf9c26b4027802e 0x1c03f8685102a 0x187420987808063 0x13fc34d870901ce))) (q (q (w 0x81201dc0070a0e 0x331c28e8285033a 0xec02284a90d16 0x5c003807f0062) (w 0x12a415640318226 0x10e34886e10e2a 0xc600b80070062 0xa9202bc05d1b0d)) (q (w 0x3441bd80c10eba 0x13fc6a3803b195e 0x1c022850709e6 0x2b140188027002e) (w 0x5c0218017000e 0x45174017800e 0x8c00b4027800e 0x119c14881dc8047)))) (q (q (q (w 0xc60088001005a 0x1fc01880290ce5 0x5c33a8023095a 0xa6000802d0022) (w 0x30ac53a8cbf1b15 0x2fa401a81ad032a 0x119c18b814d021e 0x3443b5848301e6)) (q (w 0x1c06080110226 0x44c14881828063 0x4403f81110062 0x8c0038029002e) (w 0x329a014c0290882 0xb4301829d01fe 0x403f86690cce 0x1fc09140318022))) (q (q (w 0x8c003825c8077 0x2fc0ef81ac8047 0x2fa4003817b0516 0x8c286816901a2) (w 0xa4018801108ce 0x5a4188803b002e 0x5c01880230a1a 0x35419040178052)) (q (w 0x87c00dc01b00ea 0x72011c0d10636 0x1fc333808f004e 0x17fa00ec0170002) (w 0x27f46e280bd00a2 0x52402280530aea 0x7400b838d000e 0x1f22013c00704ba))))) (q (q (q (q (w 0x18412487ad18de 0xe3408681490046 0x740138011002e 0x1a9c04f86b4803b) (w 0x1c03f86a30d52 0x8e0898017071a 0x1bac376829f0429 0x16fa014c0070d16)) (q (w 0xc6347869d0106 0xee399841f0bb1 0x10e671841f1979 0x10c28c839d0bad) (w 0xa4018803b053e 0x173420f870e8063 0x8c01886910dc2 0xe340038113003a))) (q (q (w 0x1a8a00ec027002e 0x1c03f8685003e 0x1a72011c017003f 0x166a018c69b0a32) (w 0xee30f870b032e 0x146438480e70f01 0x26dc01480310076 0x74042883b0046)) (q (w 0x1c03f838d004e 0x108c2de401d802e 0xe3434184110226 0x19d4003866f002e) (w 0x24e2011c0010ce6 0x180c339841301de 0x19bc33386750046 0x108a011c001000e)))) (q (q (q (w 0x7c08985c10a06 0x1c03f86a30d52 0x6c1a2401f802e 0xc6c0a480230002) (w 0x6e011801701a2 0x5240a8823f050d 0x5c1c64027821a 0x5c00380268053)) (q (w 0x6c0088023003a 0xc7c0aa80e48037 0x42407987d1110e 0x65453a80a9020a) (w 0xc440ab815b0326 0x2dc06882fd03ca 0x5c2ad802900fe 0x3040898011003a))) (q (q (w 0x6e01180070036 0xa1c5c683950329 0x252458c899f04ce 0x44c00d81830572) (w 0x74003807f0052 0x5e00880170046 0x7c00b80290331 0x4400e800700fe)) (q (w 0x3ac0c286d6802f 0x443b581690726 0x3c178800905ee 0x1ae4000866d0026) (w 0x9fc000c007002e 0x4629d8000800f 0x200bc2a90001 0x3ec000401b8562)))))))) (q (q (q (q (q (q (w 0x7e07a8000803b 0x2011c0f90001 0x9c400040278532 0xc604d80008053) (w 0x201dc2ab0001 0x5e400040438402 0x14e159800080a3 0x202dc7d30001)) (q (w 0x1c59b405d94c6 0x1861a18000800f 0x2033cb010001 0x2bc400040699186) (w 0x1be4fd800080db 0x2038cc1f0001 0x3014000407593d6 0x20e6ac800080ff))) (q (q (w 0x2042c0f70001 0x12400040898756 0x13602680008093 0x2045c6510001) (w 0x36c000404b8096 0x1ce0398000811b 0x202cc0590001 0x4ac37f40019696)) (q (w 0x16c03c862c811f 0x68a02dc023003a 0x28d200dc0530036 0x149c6e289fd04d2) (w 0x1a0c0e6867480f3 0x87204bc67d0cf6 0x16341458069012a 0x24c08f84430066)))) (q (q (q (w 0x2240d681951856 0x440148291044e 0xa040eb80688113 0x40409a406980f6) (w 0x256011801d0062 0x1a4109850d0169 0x16409f8031012a 0x1d204cc02900e6)) (q (w 0x4fc0448139033e 0x44413b40758132 0x13b421c8ca500f2 0x84c0c58a2f1b8a) (w 0x23409f80690022 0x1640188093023e 0x254044807500e6 0x2640398059027e))) (q (q (w 0xa4463140698052 0xc414d807b00eb 0x1a40a8807300b2 0x5c4a240318052) (w 0x1f540b181aa802f 0x81c1724059954e 0x1e66a8804480d3 0x126132814d0091)) (q (w 0xf6203dcd9900fd 0xfdc0b780c508a6 0x23611b80268113 0xa92049c02f00b9) (w 0x105c4bb4095863e 0x180c341867d0cf6 0x11428786750cd2 0x188a04cc0110226))))) (q (q (q (q (w 0x1f408780c9005e 0x143c04b402f8062 0xc400885af008a 0x22403140978132) (w 0x134058803880c7 0x340308053061a 0x13c031812300e2 0xfc01a818f0b5e)) (q (w 0x3443be876b00be 0x343437a40358092 0x1bc437e86dd0dee 0xd628680350796) (w 0x92450d804b0795 0x10c00c80c70486 0x277403a4019806a 0x1ea4010845d16c6))) (q (q (w 0xc0028155110e 0x25c00880310032 0x1bc200cc0450a1a 0x15745c180950fbe) (w 0x8c022883b0a1a 0x25c00c801d003e 0xb400a40198022 0x114286850f0426)) (q (w 0x21c3b540158032 0x7e33180d1123a 0x1724151811309f9 0x104437a8d3d1726) (w 0x1bf437786f10dee 0x440e2850d0796 0x5400c8031003e 0x8c3b5827a805b)))) (q (q (q (w 0x54331802d003a 0x5601881b70032 0x2c08b807d00cd 0x1c541bc80548033) (w 0x344022850709fe 0x1e404b8015014e 0xafc022402d802a 0x252016c015005a)) (q (w 0x29c06680358046 0x25c00e8023043e 0xc40db8015005a 0xc405582da802b) (w 0x62400a8291005b 0x33c4cc82a48073 0x2342af404d800a 0xfc0918be90036))) (q (q (w 0x12403188a508ce 0x1df4115834500ca 0x132c0d6403f81a2 0x11c03e847b08ce) (w 0xfc005804304b6 0x1df406880150062 0x13fc02b8d46807f 0x7a437f4047808a)) (q (w 0xc3402386e10e2a 0x11e06882a500ca 0x53c0d18bc7004d 0x20c03f88c71226) (w 0x11c00580430032 0xc4068877d007e 0x5401c80110522 0x9e14880808033)))))) (q (q (q (q (q (w 0x29c00c80150022 0x9c05340198032 0x3340878021054a 0xe40088019000a) (w 0x7b40184005802a 0x661198291000a 0x1dc6d3802514b5 0x1400c80038006)) (q (w 0x8ec08e855e8033 0xb2445281f708ce 0x5406880bd0022 0x8600c80050522) (w 0x10402281b900f5 0x91c094801f0096 0x212012c91d0002 0xcc091828f0036))) (q (q (w 0x9405389130f86 0x403582470252 0xa44010891d021e 0x1400c80150062) (w 0x600280190aa6 0x622002c0cf0069 0x2541a24019805a 0x8ac011801d01a2)) (q (w 0x6c04080a68037 0xe400080150022 0x24c000401b8522 0x1daa010c001000a) (w 0x8c00e802101a6 0x2b0a010c01b0002 0x96420831d070e 0x8401c808b04f5)))) (q (q (q (w 0x400e80230036 0x6e0188ac50003 0x6c018829103d9 0x1cc41f180908043) (w 0x20dc33d802d10ce 0x5401082130522 0x860188001094e 0x9f4091814f00e1)) (q (w 0x1fc0a680e3118e 0x1ac1a2812500de 0x7c068877d123a 0x2e1200fc22b0062) (w 0x11fc66883dd0446 0x1c0c0088ce30e66 0x8400f88370dea 0xc400084a7002a))) (q (q (w 0xe00d80030036 0x7e011801d0b59 0x7400f80770049 0x4253801b0006) (w 0x512000c0150062 0x14426f81b5002e 0x4fc01d806c8007 0x5c0064015806e)) (q (w 0x137c0018015036a 0x4408d802f0312 0x40188ac5006e 0x2b1414880370032) (w 0x1f2001c0010062 0x2c064810f0236 0x8cc00080310006 0x401b8031158a))))) (q (q (q (w 0x23c3704003809a 0x45456282e5007a 0x84c286811b0232 0xdc01880030022) (w 0x16c01540038002 0x4d428780110c8a 0x1c02e8133026e 0x8c00e8001006e)) (q (w 0x1400140078006 0x143412e4003800e 0xdc01880030426 0xa4402c40038002) (w 0xc00080370062 0x143403480308007 0x400180370426 0xe17b80018052))) (q (q (w 0x2002c0090001 0x3c000400785e2 0x2e00980008013 0x3635e816d0051) (w 0x7aa007c50d0051 0xc002800f0ef6 0x12940228001000e 0x1e00086cb0d72)) (q (w 0x129400380730019 0x1e00086b90d96 0x1c35e876b00b1 0x2c00180050002) (w 0x129c36540038012 0xc00780450002 0x40fe80068007 0x6)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h80 h95 h109 h111 h112 h115 h117 h119 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u61 := (R u125 Z3124 125)
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R Z2275 u112 112),Z3943⟩,⟨(R u80 Z381 80),(R (R Z1469 u61 61) u157 157),(R (R Z2724 u61 61) u181 181),Z4048⟩,⟨Z677,(R u98 Z1736 98),Z3015,(R Z4126 u109 109)⟩,⟨(R Z1074 u117 117),Z2028,(R u63 Z3274 63),(R Z1074 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1328 82),(R (R Z2377 u109 109) u112 112),Z3982⟩,⟨Z455,Z1510,(R u63 Z2814 63),Z4066⟩,⟨(R u80 Z820 80),Z1794,(R Z3094 u188 188),Z4147⟩,⟨(R Z1153 u151 151),Z2094,Z3670,(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1389 u95 95) u123 123),(R Z2539 u117 117),Z4013⟩,⟨Z546,Z1546,Z2904,(R Z4084 u109 109)⟩,⟨(R u82 Z912 82),(R (R Z1903 u109 109) u117 117),Z3177,(R u82 Z912 82)⟩,⟨Z1191,Z2170,Z3903,Z1191⟩⟩,⟨⟨Z329,Z1427,(R (R (R u115 Z2646 115) u119 119) u123 123),Z4031⟩,⟨(R u80 Z598 80),(R u80 Z1646 80),(R u125 Z2955 125),(R Z4105 u112 112)⟩,⟨(R u82 Z998 82),(R Z1982 u167 167),(R u63 Z3241 63),(R u82 Z998 82)⟩,⟨Z1226,Z2228,Z3923,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1282,(R (R Z2302 u61 61) u173 173),Z3947⟩,⟨(R u80 Z399 80),Z1478,Z2756,Z4052⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1742 98),(R u63 Z3024 63),(R Z4131 u109 109)⟩,⟨(R u82 Z1103 82),Z2041,Z3488,(R u82 Z1103 82)⟩⟩,⟨⟨Z139,Z1337,(R u63 Z2388 63),Z3991⟩,⟨(R Z509 u66 66),Z1527,(R u63 Z2826 63),(R Z4070 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z3113,Z4151⟩,⟨Z1158,(R Z2116 u109 109),Z3800,Z1158⟩⟩,⟨⟨Z244,Z1394,(R u98 (R u82 Z2583 82) 98),Z4018⟩,⟨(R u79 Z551 79),(R u63 Z1557 63),(R (R Z2910 u119 119) u128 128),(R Z4093 u117 117)⟩,⟨Z948,(R u98 Z1932 98),(R (R Z3201 u61 61) u190 190),Z948⟩,⟨Z1210,(R Z2193 u171 171),Z3907,Z1210⟩⟩,⟨⟨(R u79 Z334 79),Z1432,(R u115 Z2679 115),Z4035⟩,⟨Z618,(R u34 (R u1 Z1663 1) 34),(R Z2962 u123 123),Z4111⟩,⟨(R u82 Z1010 82),Z1991,(R u63 Z3245 63),(R u82 Z1010 82)⟩,⟨Z1230,Z2236,Z3927,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1288,Z2332,(R Z3951 u109 109)⟩,⟨(R u65 Z440 65),Z1490,Z2794,(R Z4056 u112 112)⟩,⟨(R u80 (R u79 Z804 79) 80),(R Z1770 u51 51),(R u63 Z3037 63),(R Z4137 u112 112)⟩,⟨(R u82 Z1113 82),Z2053,Z3561,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z193 u66 66),(R Z1364 u155 155),(R u63 Z2399 63),(R Z3998 u109 109)⟩,⟨Z520,Z1532,Z2869,Z4076⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z3120 u123 123) u128 128),(R Z4160 u117 117)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3855,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z282,Z1401,(R u115 Z2624 115),Z4022⟩,⟨(R u79 Z557 79),(R u63 Z1568 63),(R (R Z2933 u61 61) u185 185),Z4097⟩,⟨(R u115 Z961 115),(R u98 Z1942 98),(R u125 Z3212 125),(R u115 Z961 115)⟩,⟨Z1214,Z2205,(R Z3913 u117 117),Z1214⟩⟩,⟨⟨(R u79 Z341 79),Z1440,Z2690,Z4039⟩,⟨(R u79 Z645 79),(R u98 (R u65 Z1689 65) 98),Z2992,(R Z4115 u112 112)⟩,⟨Z1038,(R (R Z2010 u111 111) u119 119),(R u63 Z3266 63),Z1038⟩,⟨Z1234,Z2253,(R Z3931 u112 112),Z1234⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),Z2348,Z3957⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),(R Z2801 u117 117),Z4062⟩,⟨(R u80 (R u79 Z809 79) 80),(R u115 Z1789 115),Z3075,(R Z4143 u117 117)⟩,⟨Z1126,Z2064,Z3639,Z1126⟩⟩,⟨⟨(R u65 Z226 65),Z1370,(R (R Z2459 u16 16) u176 176),(R Z4008 u117 117)⟩,⟨Z542,Z1540,(R Z2884 u184 184),Z4080⟩,⟨(R u82 Z906 82),Z1866,(R u127 (R u125 Z3151 125) 127),Z4164⟩,⟨Z1182,(R u98 Z2157 98),Z3899,Z1182⟩⟩,⟨⟨(R Z299 u66 66),Z1423,(R (R (R u115 Z2642 115) u119 119) u123 123),Z4026⟩,⟨(R (R Z586 u16 16) u140 140),(R (R Z1629 u16 16) u160 160),(R u125 Z2944 125),Z4101⟩,⟨(R u18 Z974 18),Z1955,(R u63 Z3233 63),(R u18 Z974 18)⟩,⟨Z1218,(R (R Z2221 u111 111) u123 123),Z3917,Z1218⟩⟩,⟨⟨Z345,Z1444,Z2703,Z4043⟩,⟨(R u79 Z656 79),(R u34 (R Z1729 u2 2) 34),Z3004,Z4121⟩,⟨Z1057,Z2019,(R u63 Z3270 63),Z1057⟩,⟨Z1262,Z2265,Z3937,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R (R Z2297 u61 61) u173 173),Z3944⟩,⟨(R u80 Z387 80),(R (R Z1470 u61 61) u157 157),(R (R Z2726 u61 61) u181 181),Z4049⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1737 98),Z3016,(R (R Z4128 u109 109) u117 117)⟩,⟨(R Z1075 u117 117),Z2029,Z3317,(R Z1075 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1329 82),(R (R Z2378 u109 109) u112 112),Z3984⟩,⟨Z491,Z1516,(R u63 Z2815 63),Z4067⟩,⟨(R (R u80 Z829 80) u112 112),(R u34 Z1813 34),(R Z3096 u188 188),Z4148⟩,⟨(R Z1154 u151 151),Z2106,Z3703,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z4014⟩,⟨Z547,Z1548,(R (R Z2906 u119 119) u128 128),(R Z4085 u112 112)⟩,⟨(R u82 Z914 82),(R (R Z1904 u109 109) u117 117),(R (R Z3198 u61 61) u190 190),(R u82 Z914 82)⟩,⟨Z1192,Z2173,Z3904,Z1192⟩⟩,⟨⟨Z330,Z1428,Z2647,Z4032⟩,⟨(R u80 Z610 80),(R u80 Z1649 80),(R u125 Z2956 125),Z4107⟩,⟨(R u82 Z1000 82),(R Z1983 u167 167),(R u63 Z3242 63),(R u82 Z1000 82)⟩,⟨Z1227,Z2229,Z3924,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2329,Z3948⟩,⟨Z402,(R u125 Z1480 125),Z2761,Z4053⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 (R Z1745 u66 66) 98),(R u63 Z3025 63),(R Z4132 u109 109)⟩,⟨(R u82 Z1107 82),Z2043,Z3495,(R u82 Z1107 82)⟩⟩,⟨⟨Z146,Z1341,(R u63 Z2390 63),Z3992⟩,⟨(R Z510 u66 66),Z1528,(R Z2829 u51 51),Z4072⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),Z3117,Z4152⟩,⟨Z1161,Z2117,Z3818,Z1161⟩⟩,⟨⟨Z262,Z1395,(R u98 (R u82 Z2586 82) 98),Z4019⟩,⟨Z554,(R u63 Z1560 63),(R Z2911 u128 128),(R Z4094 u117 117)⟩,⟨(R u115 Z950 115),(R u98 Z1936 98),(R u125 Z3208 125),(R u115 Z950 115)⟩,⟨Z1211,(R Z2195 u171 171),(R Z3908 u109 109),Z1211⟩⟩,⟨⟨(R u79 Z335 79),Z1433,(R u115 Z2680 115),Z4036⟩,⟨Z624,(R u34 (R u1 Z1666 1) 34),Z2965,Z4112⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3246 63),(R u82 Z1011 82)⟩,⟨Z1231,Z2241,Z3928,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1297 18),Z2333,(R Z3952 u112 112)⟩,⟨(R u65 Z441 65),(R u125 Z1491 125),Z2795,Z4058⟩,⟨(R u80 (R u79 Z805 79) 80),Z1777,(R Z3042 u51 51),(R Z4138 u112 112)⟩,⟨(R u82 Z1114 82),Z2056,Z3613,(R u82 Z1114 82)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1366 u155 155),(R Z2456 u176 176),(R Z3999 u112 112)⟩,⟨Z522,Z1534,(R Z2880 u184 184),Z4077⟩,⟨(R u82 Z901 82),(R u98 Z1840 98),(R Z3121 u123 123),(R Z4161 u117 117)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3866,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z293,Z1404,(R u115 Z2630 115),Z4023⟩,⟨Z558,(R u63 Z1571 63),(R (R Z2935 u61 61) u185 185),Z4098⟩,⟨(R u115 Z962 115),(R u98 Z1943 98),(R u125 Z3213 125),(R u115 Z962 115)⟩,⟨Z1215,Z2211,Z3914,Z1215⟩⟩,⟨⟨Z342,Z1441,Z2691,(R Z4040 u109 109)⟩,⟨(R u79 Z646 79),(R u98 (R u65 Z1692 65) 98),Z2994,Z4117⟩,⟨Z1046,Z2011,(R u63 Z3267 63),Z1046⟩,⟨Z1235,Z2257,Z3933,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1322 82),Z2374,Z3958⟩,⟨(R u65 Z449 65),Z1500,(R Z2802 u117 117),Z4063⟩,⟨(R u80 (R u79 Z811 79) 80),Z1790,Z3079,(R Z4144 u117 117)⟩,⟨Z1129,Z2076,Z3641,Z1129⟩⟩,⟨⟨(R u65 Z227 65),Z1375,(R (R Z2460 u16 16) u176 176),Z4010⟩,⟨(R u79 Z543 79),Z1541,Z2897,Z4081⟩,⟨(R u82 Z907 82),Z1875,(R u127 (R u125 Z3154 125) 127),Z4165⟩,⟨Z1184,(R u98 Z2158 98),Z3900,Z1184⟩⟩,⟨⟨Z300,Z1424,(R (R u115 Z2643 115) u119 119),Z4027⟩,⟨(R (R Z587 u16 16) u140 140),(R (R Z1630 u16 16) u160 160),(R u125 Z2945 125),Z4102⟩,⟨(R u18 Z983 18),Z1958,(R u63 Z3234 63),(R u18 Z983 18)⟩,⟨Z1222,(R (R Z2222 u111 111) u123 123),Z3918,Z1222⟩⟩,⟨⟨(R u79 Z346 79),Z1445,Z2706,(R Z4045 u117 117)⟩,⟨(R u79 Z658 79),(R u98 Z1731 98),Z3007,Z4122⟩,⟨Z1063,Z2020,(R u63 Z3271 63),Z1063⟩,⟨Z1264,Z2269,Z3938,Z1264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R (R Z2299 u61 61) u173 173),Z3945⟩,⟨(R u80 Z388 80),(R (R Z1471 u61 61) u157 157),Z2753,Z4050⟩,⟨Z722,(R u98 Z1739 98),Z3017,(R Z4129 u109 109)⟩,⟨(R u18 Z1081 18),Z2031,Z3318,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1332 82),(R (R Z2379 u109 109) u112 112),Z3986⟩,⟨Z504,Z1519,(R u63 Z2820 63),Z4068⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1826 98),Z3111,Z4149⟩,⟨(R Z1155 u151 151),(R Z2112 u109 109),Z3756,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z4016⟩,⟨Z548,Z1551,(R (R Z2907 u119 119) u128 128),(R Z4086 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),(R (R Z3199 u61 61) u190 190),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1201,(R Z2191 u171 171),Z3905,Z1201⟩⟩,⟨⟨(R u79 Z331 79),Z1429,(R Z2671 u51 51),Z4033⟩,⟨Z611,(R (R Z1654 u95 95) u128 128),(R u125 Z2957 125),(R Z4109 u117 117)⟩,⟨(R u82 Z1007 82),(R Z1984 u167 167),(R u63 Z3243 63),(R u82 Z1007 82)⟩,⟨Z1228,Z2230,Z3925,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2330,Z3949⟩,⟨(R u1 Z424 1),(R u125 Z1482 125),Z2762,Z4054⟩,⟨(R u79 Z761 79),Z1746,(R u63 Z3030 63),(R Z4134 u112 112)⟩,⟨(R u82 Z1108 82),Z2044,Z3496,(R u82 Z1108 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1356,(R u63 Z2394 63),Z3994⟩,⟨(R Z511 u66 66),Z1529,Z2859,(R Z4074 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),(R (R Z3118 u123 123) u128 128),(R Z4158 u117 117)⟩,⟨Z1167,(R u34 Z2128 34),Z3823,Z1167⟩⟩,⟨⟨Z276,Z1399,(R u98 (R u82 Z2587 82) 98),Z4020⟩,⟨(R u79 Z555 79),(R u63 Z1562 63),Z2912,Z4095⟩,⟨(R u115 Z952 115),(R u98 Z1937 98),(R u125 Z3210 125),(R u115 Z952 115)⟩,⟨Z1212,(R Z2196 u171 171),(R Z3909 u112 112),Z1212⟩⟩,⟨⟨Z336,Z1436,(R u115 Z2681 115),Z4037⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),Z2966,Z4113⟩,⟨(R u82 Z1012 82),(R (R Z2008 u111 111) u119 119),(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 Z1012 82)⟩,⟨Z1232,Z2242,Z3929,Z1232⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1299 18),Z2339,Z3954⟩,⟨(R u65 Z443 65),(R u125 Z1492 125),Z2799,(R Z4060 u117 117)⟩,⟨(R u80 (R u79 Z806 79) 80),(R u115 Z1778 115),Z3071,(R Z4139 u112 112)⟩,⟨(R u82 Z1115 82),(R Z2059 u112 112),Z3632,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1367 u155 155),(R (R Z2457 u16 16) u176 176),(R Z4000 u112 112)⟩,⟨(R u79 Z539 79),Z1538,(R Z2881 u184 184),Z4078⟩,⟨(R u82 Z902 82),(R u98 Z1841 98),(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3895,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z295 u66 66),Z1413,(R u115 Z2636 115),(R Z4024 u109 109)⟩,⟨Z562,Z1606,(R (R Z2938 u61 61) u185 185),Z4099⟩,⟨(R u115 Z963 115),(R u98 Z1948 98),Z3221,(R u115 Z963 115)⟩,⟨Z1216,(R (R Z2217 u111 111) u123 123),Z3915,Z1216⟩⟩,⟨⟨(R u79 Z343 79),Z1442,Z2699,(R Z4041 u112 112)⟩,⟨(R u79 Z647 79),(R u98 (R u65 Z1694 65) 98),Z2995,(R Z4119 u117 117)⟩,⟨Z1051,Z2013,(R u63 Z3268 63),Z1051⟩,⟨Z1248,Z2258,(R Z3935 u117 117),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1323 82),Z2375,Z3959⟩,⟨(R u65 Z450 65),Z1503,(R Z2804 u117 117),Z4064⟩,⟨(R u80 Z815 80),(R u115 Z1791 115),Z3081,Z4145⟩,⟨Z1133,Z2088,Z3642,Z1133⟩⟩,⟨⟨(R u65 Z231 65),Z1381,(R (R Z2461 u16 16) u176 176),Z4011⟩,⟨(R u79 Z544 79),Z1542,Z2898,Z4082⟩,⟨(R u82 Z909 82),Z1882,(R u127 (R u125 Z3163 125) 127),Z4166⟩,⟨Z1187,(R u98 Z2163 98),Z3901,Z1187⟩⟩,⟨⟨Z310,Z1425,(R (R u115 Z2644 115) u123 123),(R Z4029 u117 117)⟩,⟨(R u80 Z592 80),(R (R Z1631 u16 16) u160 160),Z2946,Z4103⟩,⟨(R u18 Z985 18),(R Z1979 u167 167),(R u63 Z3235 63),(R u18 Z985 18)⟩,⟨Z1223,Z2223,Z3921,Z1223⟩⟩,⟨⟨Z349,Z1446,(R (R Z2721 u61 61) u181 181),Z4046⟩,⟨(R Z669 u109 109),(R u98 Z1732 98),Z3010,Z4123⟩,⟨(R Z1071 u117 117),Z2021,(R u63 Z3272 63),(R Z1071 u117 117)⟩,⟨Z1265,(R Z2270 u112 112),Z3939,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1280,(R (R Z2300 u61 61) u173 173),Z3946⟩,⟨(R u80 Z397 80),(R (R Z1473 u61 61) u157 157),Z2755,Z4051⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1740 98),(R u63 Z3019 63),(R Z4130 u109 109)⟩,⟨(R u18 Z1082 18),Z2040,Z3328,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1334 82),(R u63 Z2385 63),Z3988⟩,⟨(R Z507 u66 66),Z1520,(R u63 Z2821 63),(R Z4069 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1827 98),Z3112,Z4150⟩,⟨Z1156,(R Z2115 u109 109),Z3799,Z1156⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4017⟩,⟨(R u79 Z550 79),Z1552,(R (R Z2909 u119 119) u128 128),Z4090⟩,⟨Z917,(R u34 Z1917 34),(R (R Z3200 u61 61) u190 190),Z917⟩,⟨Z1202,(R Z2192 u171 171),Z3906,Z1202⟩⟩,⟨⟨Z332,Z1430,(R u115 Z2678 115),Z4034⟩,⟨Z615,Z1659,Z2958,Z4110⟩,⟨(R u82 Z1009 82),Z1985,(R u63 Z3244 63),(R u82 Z1009 82)⟩,⟨Z1229,Z2233,Z3926,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1287,Z2331,Z3950⟩,⟨(R u65 Z434 65),(R u125 Z1483 125),Z2793,(R Z4055 u109 109)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z1769 u51 51),(R u63 Z3031 63),(R (R Z4136 u112 112) u117 117)⟩,⟨(R u82 Z1109 82),Z2047,Z3525,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1363 u155 155),(R u63 Z2396 63),Z3996⟩,⟨Z512,Z1530,Z2863,Z4075⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),(R (R Z3119 u123 123) u128 128),(R Z4159 u117 117)⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3849,(R Z1176 u95 95)⟩⟩,⟨⟨Z281,Z1400,(R u115 Z2623 115),Z4021⟩,⟨(R u79 Z556 79),(R u63 Z1566 63),Z2921,Z4096⟩,⟨Z960,(R u98 Z1938 98),(R u125 Z3211 125),Z960⟩,⟨Z1213,Z2200,Z3911,Z1213⟩⟩,⟨⟨(R u79 Z340 79),Z1438,(R u115 Z2682 115),Z4038⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),Z2989,(R Z4114 u109 109)⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),(R u63 Z3265 63),Z1023⟩,⟨Z1233,Z2252,(R Z3930 u109 109),Z1233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),Z2345,(R Z3956 u117 117)⟩,⟨(R u65 Z446 65),(R u125 Z1493 125),(R Z2800 u117 117),Z4061⟩,⟨(R u80 (R u79 Z808 79) 80),(R u115 Z1780 115),Z3074,(R Z4140 u112 112)⟩,⟨(R u82 Z1120 82),(R Z2063 u112 112),Z3637,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,(R (R Z2458 u16 16) u176 176),Z4004⟩,⟨Z541,Z1539,(R Z2883 u184 184),Z4079⟩,⟨(R u82 Z903 82),Z1852,(R Z3123 u128 128),Z4163⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3896,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1421,(R (R (R u115 Z2641 115) u119 119) u123 123),(R Z4025 u112 112)⟩,⟨Z565,(R Z1628 u160 160),(R u125 Z2943 125),Z4100⟩,⟨Z964,(R u98 Z1950 98),(R Z3229 u128 128),Z964⟩,⟨Z1217,(R (R Z2219 u111 111) u123 123),Z3916,Z1217⟩⟩,⟨⟨(R u79 Z344 79),Z1443,Z2701,Z4042⟩,⟨Z650,(R u98 (R u65 Z1695 65) 98),Z3003,Z4120⟩,⟨Z1052,Z2016,(R u63 Z3269 63),Z1052⟩,⟨Z1259,Z2259,Z3936,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1325 82),(R (R Z2376 u109 109) u112 112),Z3960⟩,⟨(R u65 Z452 65),Z1504,(R u63 Z2808 63),Z4065⟩,⟨(R u80 Z817 80),(R u115 Z1792 115),(R Z3093 u188 188),Z4146⟩,⟨(R Z1151 u151 151),Z2093,Z3647,(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1388 u95 95),Z2488,Z4012⟩,⟨(R u79 Z545 79),Z1545,Z2901,(R Z4083 u109 109)⟩,⟨(R u82 Z910 82),(R Z1900 u109 109),(R u125 (R (R Z3175 u109 109) u117 117) 125),Z4167⟩,⟨Z1190,Z2166,Z3902,Z1190⟩⟩,⟨⟨(R u79 Z328 79),Z1426,(R (R (R u115 Z2645 115) u119 119) u123 123),Z4030⟩,⟨(R u80 Z597 80),(R u80 Z1644 80),Z2948,(R Z4104 u109 109)⟩,⟨(R u82 Z997 82),(R Z1980 u167 167),(R u63 Z3236 63),(R u82 Z997 82)⟩,⟨Z1224,Z2224,Z3922,Z1224⟩⟩,⟨⟨Z353,Z1447,(R (R Z2722 u61 61) u181 181),Z4047⟩,⟨Z671,(R u98 Z1735 98),Z3012,(R (R Z4124 u109 109) u112 112)⟩,⟨(R Z1072 u117 117),Z2026,(R u63 Z3273 63),(R Z1072 u117 117)⟩,⟨Z1267,(R Z2271 u112 112),Z3942,Z1267⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
