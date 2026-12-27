import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577541 : Store4 := (node (node (node (node (node (lf 1138823) (lf 106115288719541) (lf 549498535348551722) (lf 15435874371)) (node (lf 945853788350218387) (lf 1745097) (lf 139104664576213) (lf 945853788350218387)) (node (lf 811043) (lf 62128917192721) (lf 8658034753) (lf 811043)) (node (lf 11745452175) (lf 16980353237) (lf 11678277678) (lf 11745452175))) (node (node (lf 11208417415) (lf 9150449853405433594024) (lf 139104127639757) (lf 131955220676686)) (node (lf 118209782145171) (lf 8486466154191170060422) (lf 7986667575) (lf 118209782145171)) (node (lf 1368103) (lf 16309182611) (lf 83572547584016) (lf 1368103)) (node (lf 132503030833297) (lf 1859683) (lf 16912769148) (lf 132503030833297))) (node (node (lf 86321394720907) (lf 16980123829) (lf 1892559) (lf 16107044960)) (node (lf 1286173) (lf 13758980235) (lf 8389615731) (lf 1286173)) (node (lf 12416524455) (lf 119311441748119) (lf 138548129792016) (lf 12416524455)) (node (lf 8929043885775664726162) (lf 531481937547378726) (lf 105565330604086) (lf 8929043885775664726162))) (node (node (lf 13892706439) (lf 12953526433) (lf 4501537042520552914994) (lf 131957099724906)) (node (lf 53328528777233) (lf 423382350740144142) (lf 1056887) (lf 53328528777233)) (node (lf 15771984011) (lf 136903762043081) (lf 136349643374616) (lf 15771984011)) (node (lf 101717107957911) (lf 136904835915945) (lf 117660629778496) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 106115288719513) (lf 15772442827) (lf 16107044931)) (node (lf 1237015) (lf 1876181) (lf 9150688575524852891828) (lf 1237015)) (node (lf 1859747) (lf 941365585509941392) (lf 3350935) (lf 1859747)) (node (lf 35737416622097) (lf 16980353181) (lf 13825761358) (lf 35737416622097))) (node (node (lf 92919001391241) (lf 1466539) (lf 139104396091565) (lf 14362083414)) (node (lf 118209782145159) (lf 15638012103) (lf 4722911483303528562744) (lf 118209782145159)) (node (lf 100616656707719) (lf 16443416787) (lf 100065222246416) (lf 100616656707719)) (node (lf 7084346957107568115856) (lf 8634112179769926238370) (lf 13087653934) (lf 7084346957107568115856))) (node (node (lf 43433863553039) (lf 16980025501) (lf 1974385) (lf 15436914790)) (node (lf 990879889489035404) (lf 8634004080183119200394) (lf 68727732084829) (lf 990879889489035404)) (node (lf 11879653513) (lf 118761685926038) (lf 100065759117336) (lf 11879653513)) (node (lf 16443154611) (lf 15638257831) (lf 117659958689846) (lf 16443154611))) (node (node (lf 114908697059469) (lf 581699) (lf 134156727894226) (lf 133057014022256)) (node (lf 53330676293657) (lf 114912858300559) (lf 1007711) (lf 53330676293657)) (node (lf 1417357) (lf 136903761928345) (lf 100066027552796) (lf 1417357)) (node (lf 101167352135846) (lf 136904835670185) (lf 128655746220096) (lf 101167352135846)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 1062978719843958954) (lf 16643981379)) (node (lf 118207768879251) (lf 118211393167559) (lf 8121147495) (lf 118207768879251)) (node (lf 1482915) (lf 12470512450370236071954) (lf 3342661) (lf 1482915)) (node (lf 62126769446953) (lf 6510338127) (lf 1876131) (lf 62126769446953))) (node (node (lf 5033287691) (lf 1581213) (lf 9298240007367613317292) (lf 131955757547606)) (node (lf 119307817394327) (lf 15638143177) (lf 136905641107641) (lf 119307817394327)) (node (lf 127005875298439) (lf 16443482325) (lf 117657408552976) (lf 127005875298439)) (node (lf 12282405043) (lf 860261) (lf 11677769774) (lf 12282405043))) (node (node (lf 9731956871) (lf 4362592303) (lf 576522881690370096) (lf 16242221170)) (node (lf 1310862) (lf 14832738507) (lf 576529479968391260) (lf 1310862)) (node (lf 15637749897) (lf 66526963769431) (lf 113259898847256) (lf 15637749897)) (node (lf 1482901) (lf 15503777959) (lf 126456051843126) (lf 1482901))) (node (node (lf 7674638256168252850316) (lf 1630403) (lf 133605831098546) (lf 138554706460786)) (node (lf 12953329821) (lf 936862535504150670) (lf 778303) (lf 12953329821)) (node (lf 279249568330498062) (lf 14765670602) (lf 117658213859356) (lf 279249568330498062)) (node (lf 1515577) (lf 1925227) (lf 138551351017536) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 136902151184553) (lf 68727060930637) (lf 13825212494)) (node (lf 100615582834823) (lf 118211393151111) (lf 7986896983) (lf 100615582834823)) (node (lf 1482925) (lf 14295916691) (lf 3162467) (lf 1482925)) (node (lf 106114751783081) (lf 4722803383716721393696) (lf 16107462768) (lf 106114751783081))) (node (node (lf 11476787339) (lf 1417373) (lf 1974447) (lf 827488)) (node (lf 119309428072601) (lf 12175202411205714526218) (lf 136905573990584) (lf 119309428072601)) (node (lf 8486322021408760414342) (lf 4353854988144777773126) (lf 128652524994576) (lf 8486322021408760414342)) (node (lf 12282388627) (lf 1941733) (lf 131953073193006) (lf 12282388627))) (node (node (lf 13892722831) (lf 576496490592469024) (lf 1990771) (lf 131956831289446)) (node (lf 18143888220177) (lf 15906611405) (lf 16980549853) (lf 18143888220177)) (node (lf 11611234443) (lf 66526963769417) (lf 126454038577176) (lf 11611234443)) (node (lf 4353710855362368126998) (lf 62129454243913) (lf 136351656640566) (lf 4353710855362368126998))) (node (node (lf 14161191059) (lf 11953940565911115726914) (lf 68727597867093) (lf 14161191059)) (node (lf 88521223381137) (lf 53331750412305) (lf 8658067553) (lf 88521223381137)) (node (lf 11879702699) (lf 1810525) (lf 131951865233436) (lf 11879702699)) (node (lf 31339772715033) (lf 59930564976683) (lf 14362894422) (lf 31339772715033))))) (node (node (node (node (lf 1204359) (lf 101717107974297) (lf 15906726115) (lf 15436636262)) (node (lf 86321931657363) (lf 1876169) (lf 139104664576181) (lf 86321931657363)) (node (lf 1368227) (lf 114912858284177) (lf 8657969249) (lf 1368227)) (node (lf 11745419407) (lf 14832803997) (lf 12215148598) (lf 11745419407))) (node (node (lf 13355901063) (lf 9150449853405433594008) (lf 139104127639725) (lf 133054732320846)) (node (lf 12282159239) (lf 7047028807) (lf 2039929) (lf 12282159239)) (node (lf 56628540203047) (lf 8929188018558074372242) (lf 85771570872336) (lf 56628540203047)) (node (lf 106114751733905) (lf 63229100089443) (lf 100067235512366) (lf 106114751733905))) (node (node (lf 95117487743115) (lf 12953428125) (lf 1892527) (lf 16241279072)) (node (lf 10805813397) (lf 15772278987) (lf 8389615723) (lf 10805813397)) (node (lf 11342766217) (lf 119311441649815) (lf 85772107743256) (lf 11342766217)) (node (lf 12416622771) (lf 531481937547149350) (lf 12214362166) (lf 12416622771))) (node (node (lf 13892968591) (lf 12953460897) (lf 4501537041969656250418) (lf 133056611369066)) (node (lf 53330676293661) (lf 423382350740111374) (lf 1056863) (lf 53330676293661)) (node (lf 8633859947400709554314) (lf 119311441666201) (lf 138548666662936) (lf 8633859947400709554314)) (node (lf 101717107859607) (lf 128108608430249) (lf 12885688384) (lf 101717107859607)))) (node (node (node (lf 1335435) (lf 136902151184567) (lf 15772442795) (lf 16107724912)) (node (lf 47832447000599) (lf 1026937276964864194) (lf 9298262528114529304756) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 1080978823360118928) (lf 3195173) (lf 10773348927599370633250)) (node (lf 62126769446959) (lf 139103053652125) (lf 14362632278) (lf 62126769446959))) (node (node (lf 110512261243017) (lf 1458346) (lf 132507057627309) (lf 15369683030)) (node (lf 7896026202252887867526) (lf 13490512009) (lf 4722911483303528431672) (lf 7896026202252887867526)) (node (lf 127005875314855) (lf 14832836821) (lf 105562780467216) (lf 127005875314855)) (node (lf 8855301943827497320616) (lf 8929260084949279064226) (lf 113261375242286) (lf 8855301943827497320616))) (node (node (lf 9731956875) (lf 16979959965) (lf 576522881959002192) (lf 15705350250)) (node (lf 10805764239) (lf 6241755211) (lf 68727732019293) (lf 10805764239)) (node (lf 15637815465) (lf 118761685827734) (lf 105563317338136) (lf 15637815465)) (node (lf 1515701) (lf 128108608413863) (lf 12214599734) (lf 1515701))) (node (node (lf 97316511015049) (lf 614467) (lf 134156727894194) (lf 136355548954736)) (node (lf 53330676293649) (lf 113813078204559) (lf 1007679) (lf 53330676293649)) (node (lf 1941677) (lf 977398781112287384) (lf 105563585773596) (lf 1941677)) (node (lf 101167352135830) (lf 9150666052579048063176) (lf 131954281152576) (lf 101167352135830)))) (node (node (node (lf 873787397950750854) (lf 106115288703129) (lf 1941613) (lf 16644595832)) (node (lf 10268893319) (lf 127008023060679) (lf 8121147479) (lf 10268893319)) (node (lf 1417385) (lf 14430150867) (lf 3162443) (lf 1417385)) (node (lf 62126769446929) (lf 6376054863) (lf 15436374118) (lf 62126769446929))) (node (node (lf 5033517067) (lf 2072769) (lf 1974507) (lf 133055269191766)) (node (lf 119309428007063) (lf 15638012041) (lf 136904835801273) (lf 119309428007063)) (node (lf 6715398561535624495238) (lf 14832803989) (lf 9664462864) (lf 6715398561535624495238)) (node (lf 133602945179827) (lf 958565) (lf 15369355310) (lf 133602945179827))) (node (node (lf 96216999387271) (lf 4228309039) (lf 16175145169) (lf 16644874360)) (node (lf 10738647182) (lf 15906480331) (lf 576529479968325724) (lf 10738647182)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 117657945423896) (lf 8560118009301034123400)) (node (lf 2007221) (lf 1044962122311188646) (lf 128655075131446) (lf 2007221))) (node (node (lf 5570224147) (lf 1663171) (lf 2007157) (lf 138555109113976)) (node (lf 10805780625) (lf 1712209) (lf 576527830432333886) (lf 10805780625)) (node (lf 279249568330465294) (lf 1802450) (lf 10469769244) (lf 279249568330465294)) (node (lf 31339772813337) (lf 67627280851043) (lf 13825065027) (lf 31339772813337)))) (node (node (node (lf 10134610055) (lf 136902151184537) (lf 68727060930605) (lf 15369617486)) (node (lf 118209782161559) (lf 127008023044231) (lf 7986896951) (lf 118209782161559)) (node (lf 1876141) (lf 16309215443) (lf 3211625) (lf 1876141)) (node (lf 97318524493969) (lf 4722803383716721328160) (lf 16241279011) (lf 97318524493969))) (node (node (lf 13624270987) (lf 2072749) (lf 1925351) (lf 1876064)) (node (lf 7969822186296669536392) (lf 12175328511995280900106) (lf 1121530463204868280) (lf 7969822186296669536392)) (node (lf 8486322024707295297670) (lf 4353854988144777773078) (lf 131951059927056) (lf 8486322024707295297670)) (node (lf 16308953267) (lf 2007269) (lf 133052584837166) (lf 16308953267))) (node (node (lf 11745222795) (lf 4722659250934043246624) (lf 63228563054643) (lf 133056342933606)) (node (lf 35736342732825) (lf 14832738445) (lf 16980484317) (lf 35736342732825)) (node (lf 15772000427) (lf 66526963769369) (lf 128653061865496) (lf 15772000427)) (node (lf 4353710855362368028694) (lf 108807751488355205353373736) (lf 138550679928886) (lf 4353710855362368028694))) (node (node (lf 12013723795) (lf 1646787) (lf 139104933028083) (lf 12013723795)) (node (lf 106113677893777) (lf 62127843434513) (lf 8658067521) (lf 106113677893777)) (node (lf 97318524477583) (lf 68725987057749) (lf 133051376877596) (lf 97318524477583)) (node (lf 66524279136281) (lf 58830516477995) (lf 786499) (lf 66524279136281))))) (node (node (node (node (lf 1335431) (lf 136901614297269) (lf 15906726091) (lf 15704342595)) (node (lf 954862087519248530) (lf 1745101) (lf 139104933028053) (lf 954862087519248530)) (node (lf 1400995) (lf 132505178579089) (lf 8657969217) (lf 1400995)) (node (lf 792729753094504590) (lf 16980353229) (lf 12886237248) (lf 792729753094504590))) (node (node (lf 13356032135) (lf 9150449853405433495704) (lf 130307900154029) (lf 136353267253326)) (node (lf 14429642887) (lf 14027399367) (lf 66528306077785) (lf 14429642887)) (node (lf 100617059377319) (lf 14564368595) (lf 10939924496) (lf 100617059377319)) (node (lf 132504104607913) (lf 106994141352965631956762658) (lf 105564793733166) (lf 132504104607913))) (node (node (lf 918828892453732493) (lf 16980123821) (lf 1695919) (lf 16643981408)) (node (lf 14832378013) (lf 13893197963) (lf 8255332459) (lf 14832378013)) (node (lf 15637749927) (lf 118211661586583) (lf 10939990040) (lf 15637749927)) (node (lf 1482931) (lf 531481387455791142) (lf 13087719478) (lf 1482931))) (node (node (lf 7600842263877932630150) (lf 106115288670369) (lf 134706483585203) (lf 136355146301546)) (node (lf 35736342700049) (lf 423381800648753166) (lf 1056831) (lf 35736342700049)) (node (lf 1417387) (lf 136903762043033) (lf 10940022812) (lf 1417387)) (node (lf 100617327796375) (lf 136905372803273) (lf 15369502784) (lf 100617327796375)))) (node (node (node (lf 1597579) (lf 101717107875993) (lf 15772246187) (lf 16241279043)) (node (lf 10268893331) (lf 1630279) (lf 9298276040562678857908) (lf 10268893331)) (node (lf 1384611) (lf 1080978823360086160) (lf 3326245) (lf 1384611)) (node (lf 62125695688721) (lf 1135028616360984732) (lf 786467) (lf 62125695688721))) (node (node (lf 900803498022609030) (lf 1581237) (lf 8855504637150434525356) (lf 126458199326806)) (node (lf 1253401) (lf 14564335817) (lf 4722911483302723125304) (lf 1253401)) (node (lf 100617059360903) (lf 16443449557) (lf 13087408144) (lf 100617059360903)) (node (lf 8855234388183685070992) (lf 8929278099347788546210) (lf 117659421818926) (lf 8855234388183685070992))) (node (node (lf 96216999387275) (lf 1135012671294636188) (lf 576522881959002160) (lf 16107044965)) (node (lf 10738647182) (lf 6241787981) (lf 4722929499901061333084) (lf 10738647182)) (node (lf 12416524425) (lf 118211594469526) (lf 10201096216) (lf 12416524425)) (node (lf 12416622741) (lf 15504007367) (lf 12214640694) (lf 12416622741))) (node (node (lf 7674566190327676371080) (lf 680003) (lf 134156727763122) (lf 138554572243056)) (node (lf 10805813401) (lf 13893197967) (lf 974943) (lf 10805813401)) (node (lf 1433647) (lf 1117012018828214424) (lf 13087506460) (lf 1433647)) (node (lf 101167352037526) (lf 8855486620552901755048) (lf 133053792796736) (lf 101167352037526)))) (node (node (node (lf 9597689991) (lf 136902151184565) (lf 68727060930667) (lf 16913031292)) (node (lf 12282175639) (lf 118210990497927) (lf 8121147447) (lf 12282175639)) (node (lf 1482921) (lf 133605092925651) (lf 3162451) (lf 1482921)) (node (lf 106114751783085) (lf 1576312652513853518) (lf 15704809578) (lf 106114751783085))) (node (node (lf 11476770955) (lf 1482909) (lf 1974503) (lf 136353804124246)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 136905574121688) (lf 119307817394325)) (node (lf 8486322024707362447522) (lf 1761367) (lf 15369109520) (lf 8486322024707362447522)) (node (lf 12148170899) (lf 1876195) (lf 126455514972206) (lf 12148170899))) (node (node (lf 113809185431687) (lf 1581121) (lf 16175145137) (lf 16913309820)) (node (lf 1228942) (lf 14832771277) (lf 139104664527069) (lf 1228942)) (node (lf 1400875) (lf 66526426882073) (lf 10201333784) (lf 1400875)) (node (lf 1499191) (lf 1908841) (lf 131953610063926) (lf 1499191))) (node (node (lf 10134659219) (lf 1728707) (lf 68727597867123) (lf 10134659219)) (node (lf 12953329817) (lf 53331750412361) (lf 8658067577) (lf 12953329817)) (node (lf 279249018239107086) (lf 1802442) (lf 15369207836) (lf 279249018239107086)) (node (lf 35737953558553) (lf 67627280851019) (lf 13826023502) (lf 35737953558553)))) (node (node (node (lf 11208351879) (lf 136901614182553) (lf 139104396091627) (lf 126457662455886)) (node (lf 12282159251) (lf 7896134315035445444742) (lf 7986798679) (lf 12282159251)) (node (lf 1876149) (lf 14430134419) (lf 3187075) (lf 1876149)) (node (lf 106114751766673) (lf 4722803383716452892704) (lf 16241680498) (lf 106114751766673))) (node (node (lf 13624500363) (lf 2072733) (lf 1925327) (lf 15435874400)) (node (lf 7969822190145161576584) (lf 13893214411) (lf 136904768684216) (lf 7969822190145161576584)) (node (lf 1384489) (lf 4353854988144777674774) (lf 133050571571216) (lf 1384489)) (node (lf 133602945163411) (lf 1892455) (lf 136351119769646) (lf 133602945163411))) (node (node (lf 13892706443) (lf 576496490189815840) (lf 4501537042520553046098) (lf 136354877866086)) (node (lf 53328528777241) (lf 1695823) (lf 139104597410012) (lf 53328528777241)) (node (lf 11745452171) (lf 136903762043093) (lf 131951596797976) (lf 11745452171)) (node (lf 4353710854812276670486) (lf 136905372803303) (lf 13087801408) (lf 4353710854812276670486))) (node (node (lf 14161207443) (lf 1745091) (lf 136905641320661) (lf 14161207443)) (node (lf 106113677861009) (lf 62128917192781) (lf 8658034801) (lf 106113677861009)) (node (lf 96218744414351) (lf 68725987057741) (lf 136349911810076) (lf 96218744414351)) (node (lf 66524816023605) (lf 67627146371115) (lf 1597536) (lf 66524816023605))))) (node (node (node (node (lf 1597575) (lf 106115288719529) (lf 130307900137643) (lf 15705071722)) (node (lf 954862087519273109) (lf 1876173) (lf 139104933028021) (lf 954862087519273109)) (node (lf 1466531) (lf 132505178546321) (lf 8657838145) (lf 1466531)) (node (lf 1450033) (lf 14832738461) (lf 1597603) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 9150449853405299277976) (lf 139104396091597) (lf 138552290541646)) (node (lf 14429905047) (lf 14564270279) (lf 4722911483303528562776) (lf 14429905047)) (node (lf 96218610196615) (lf 14832804051) (lf 95667175669776) (lf 96218610196615)) (node (lf 132503030800529) (lf 133606435250403) (lf 11677491246) (lf 132503030800529))) (node (node (lf 1171471) (lf 16980123805) (lf 1080992568866095278) (lf 16912449632)) (node (lf 14832345237) (lf 15772246155) (lf 2072701) (lf 14832345237)) (node (lf 12416589993) (lf 118761685926086) (lf 95667712540696) (lf 12416589993)) (node (lf 12148170901) (lf 128108608643271) (lf 113261912113206) (lf 12148170901))) (node (node (lf 1187857) (lf 106115221553312) (lf 133605898215603) (lf 138554169589866)) (node (lf 53328528744465) (lf 14027448523) (lf 1007735) (lf 53328528744465)) (node (lf 1450157) (lf 136903762026649) (lf 95667980976156) (lf 1450157)) (node (lf 828762948696850582) (lf 136905372803241) (lf 126456722931776) (lf 828762948696850582)))) (node (node (node (lf 1335443) (lf 136901614297257) (lf 129207851638955) (lf 16241942642)) (node (lf 100615582834835) (lf 56630687948871) (lf 8121147507) (lf 100615582834835)) (node (lf 1417379) (lf 1728595) (lf 3178821) (lf 1417379)) (node (lf 62126769446957) (lf 6510338135) (lf 1335392) (lf 62126769446957))) (node (node (lf 900812294652502150) (lf 1581229) (lf 9298226494919463764140) (lf 128657222615126)) (node (lf 101715631349911) (lf 15638077641) (lf 136905641238745) (lf 101715631349911)) (node (lf 127005875364007) (lf 14564368533) (lf 113259361976336) (lf 127005875364007)) (node (lf 1466419) (lf 827491) (lf 11677728814) (lf 1466419))) (node (node (lf 113809185431691) (lf 4362592311) (lf 576522881958805552) (lf 16108003440)) (node (lf 1310870) (lf 14027432139) (lf 576529479968391276) (lf 1310870)) (node (lf 15637881001) (lf 1777753) (lf 13087473688) (lf 15637881001)) (node (lf 16443187381) (lf 15504007335) (lf 15369420854) (lf 16443187381))) (node (node (lf 7674638247921714299016) (lf 811075) (lf 1099011914909499570) (lf 136355683172466)) (node (lf 10805813393) (lf 13893165199) (lf 974911) (lf 10805813393)) (node (lf 279249568330498086) (lf 14832787659) (lf 113260167282716) (lf 279249568330498086)) (node (lf 100617260679318) (lf 9150666052578913616040) (lf 136352327729216) (lf 100617260679318)))) (node (node (node (lf 10134560903) (lf 106115288604825) (lf 68726792478765) (lf 117661569302606)) (node (lf 14429659287) (lf 127008023109831) (lf 7986896999) (lf 14429659287)) (node (lf 1876137) (lf 16309199059) (lf 3342687) (lf 1876137)) (node (lf 97318524526737) (lf 4722803383716721393744) (lf 16107044899) (lf 97318524526737))) (node (node (lf 13624254603) (lf 2072757) (lf 1974479) (lf 138552827412566)) (node (lf 119309428007061) (lf 1663051) (lf 136905574121656) (lf 119309428007061)) (node (lf 8486285992611741450374) (lf 48934106488855) (lf 126453501706256) (lf 8486285992611741450374)) (node (lf 16308936883) (lf 1908965) (lf 128654538260526) (lf 16308936883))) (node (node (lf 11745239183) (lf 576496490592534560) (lf 1085497268139327664) (lf 128658296356966)) (node (lf 1318945) (lf 15906513101) (lf 16980549869) (lf 1318945)) (node (lf 11745468587) (lf 66526963769429) (lf 15369175064) (lf 11745468587)) (node (lf 4353710855362368127014) (lf 66528037642343) (lf 133053121708086) (lf 4353710855362368127014))) (node (node (lf 12013707411) (lf 1859779) (lf 68727329415221) (lf 12013707411)) (node (lf 12953329809) (lf 62128917192783) (lf 8658067569) (lf 12953329809)) (node (lf 97318524510351) (lf 1720522) (lf 128653330300956) (lf 97318524510351)) (node (lf 66524816023607) (lf 67627280850987) (lf 14362001475) (lf 66524816023607)))) (node (node (node (lf 13355835527) (lf 7084382990303170461848) (lf 132507057873101) (lf 128656685744206)) (node (lf 14429642899) (lf 8486430125394151096454) (lf 7986798647) (lf 14429642899)) (node (lf 1026919682631073954) (lf 133605092909203) (lf 3219847) (lf 1026919682631073954)) (node (lf 132504104607917) (lf 4722803382616941264928) (lf 16644333688) (lf 132504104607917))) (node (node (lf 909820592747806859) (lf 12953493661) (lf 1925295) (lf 15704342624)) (node (lf 7969822190145161560200) (lf 15772262603) (lf 1121530463204868280) (lf 7969822190145161560200)) (node (lf 11879653543) (lf 4353854987594686316566) (lf 136349106503696) (lf 11879653543)) (node (lf 16308920467) (lf 531481937547378758) (lf 138550143057966) (lf 16308920467))) (node (node (lf 11745222791) (lf 12953526449) (lf 4501537042520553046066) (lf 138553901154406)) (node (lf 35736342732817) (lf 423382350740144198) (lf 1056891) (lf 35736342732817)) (node (lf 15772016811) (lf 119311441764505) (lf 133051108442136) (lf 15772016811)) (node (lf 101717107957927) (lf 136904835915977) (lf 113262583201856) (lf 101717107957927))) (node (node (lf 14161436819) (lf 1679561) (lf 136905641320629) (lf 14161436819)) (node (lf 864779649611399312) (lf 62128917192777) (lf 8658034785) (lf 864779649611399312)) (node (lf 11745452199) (lf 68725987057693) (lf 138548935098396) (lf 11745452199)) (node (lf 66524816023577) (lf 549498535348551754) (lf 1876163) (lf 66524816023577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ba33ac31b068d 0x169233bc533031a 0x14aa33cc18d0326 0x19e633c85270316) (w 0x19ee17b839105bd 0xefa33ec2ad0515 0x62412d467f8922 0x1a0e09183c48d03)) (q (w 0x1a1631e83d70c89 0x1572343c35b0ab1 0x1a26335864106b6 0x1a1e32e86870c79) (w 0xa2a345c2ad06d9 0x1244253468d86c6 0x93c2d1468f87ae 0xc0429b469184a2))) (q (q (w 0x5040f546938cb2 0x1a5e24884f28d2b 0x1a6612781f703ad 0x96a34dc28d0671) (w 0x39c1ce469d8316 0x124c316469f8602 0x127431a46a18922 0x16b2350c6a10cba)) (q (w 0x1762351c5bd0926 0x1722352c4930942 0x1a963528635092a 0x1a9e24884950ba1) (w 0x1a9c2ec849f0cb9 0x1aa61a8839c8d4f 0x1aae08381bf0025 0x1232356c0a701a9)))) (q (q (q (w 0x62c0b746af839e 0x1ace00c802e8d63 0x1ad615282ad0695 0x13d435bc3d70959) (w 0xd9425e46b98922 0x1af611885f08d77 0x1af235fc213023d 0x25c06746bd847a)) (q (w 0x1722361c5ad0d83 0x1b160678095012e 0x4a363c06301a1 0x171a364c5f90b16) (w 0x4a365c5a300c6 0x168c2e2858300b6 0x1b3e0d282668d9b 0x191a368c23d0c8d))) (q (q (w 0x185400946d389f6 0x161400946d58b42 0x17f400946d78bba 0x85c35f458f8b1e) (w 0x1b6616285de8d7f 0xe1436dc2bd06e9 0xd7e1af868c8dbb 0x1a362c7805d0c31)) (q (w 0x162c30b805d0025 0x1b7e346838f0bf2 0x1b861c883930c51 0xe3c2f046df8dbe) (w 0xe3c2d746e38bc6 0x11142d246e58b5a 0x164400946e78bbe 0xee41dd84dc8b23))))) (q (q (q (q (w 0x178425085c08dd3 0x17142c180128dd7 0x17240fb86348ddb 0x12842ed46ef8bc2) (w 0x1bce1c2828a8de3 0x172c2e483510bb1 0x1bde0a2811e8deb 0x172c2f181f70c89)) (q (w 0x18a424986448df3 0x1bf610881ea8df7 0x1afa37fc05d01a1 0x8bc11986550b42) (w 0x16fc0ca811e8d7f 0x4a380c6550b42 0x17142c185c70dfe 0x1c1626084d08e07))) (q (q (w 0x1c0638081990b7d 0x162e315858b023d 0x47a383c50f04f1 0x14322d0c6550b42) (w 0x342284c10b0a12 0x94c2d2850d80b6 0x33a384c5c10dae 0x1c26384870b811a)) (q (w 0x1b5a386c47b0971 0x11fc37b470f8e16 0x40c25c84bd0776 0x1c461dd846a8def) (w 0x17436b4713876a 0x17402d85aa8e2b 0x40c08381ee8e2f 0x35405780d08e33)))) (q (q (q (w 0x1c7602d80d48e37 0xd3238ac7150bbd 0x169238fc27104ea 0x1704031872184a6) (w 0x93c36547238bbe 0x172a391c72304a2 0x352392c5e3049e 0x123c2f6472780c6)) (q (w 0x12542f747298bde 0x1254322472b8b82 0x12642f6472d8b96 0x11ec235472f8bc2) (w 0x1cce23d84b48e63 0x1cd631883dd0c59 0x1cde27c84f50c89 0x1ce627e85030c89))) (q (q (w 0x1cee2f184ff0bdd 0x1cec28385010c89 0xccc06380848e77 0x9c415040c783a2) (w 0x1d603a80c68543 0xcce2c085a90025 0x1c6638f87190025 0x16262fa85890025)) (q (w 0x11a2042c1c70109 0x4da0e3c3b50776 0x125c31941378206 0x13fc335473d893a) (w 0x12da39cc7390c82 0x7aa39fc3b70776 0x1d0e04787418372 0x1d162d683510b79)))))) (q (q (q (q (q (w 0x76a3a3c4750955 0x45411147498116 0x138c3404223844a 0x3b4067422589e2) (w 0x8823a6c0970e97 0x6a2110c1130232 0x50409a41a9828e 0x1d3e0308012826b)) (q (w 0x12aa3a8c30f08b9 0x1054266475386b6 0x1d5e16a838c8eab 0x4a3acc1af08bd) (w 0x10ba3adc0a5013e 0x5940b1442f8772 0x184346475d8456 0x177c07a85508ebf))) (q (q (w 0x1d4e0fd87528ec3 0x11823b1c41509a5 0x7ec0ed476588ea 0x1da6193838c8ecf) (w 0x1dae0fa81f70ac1 0x1db62d181f70b49 0x1dbe32183910c45 0x1dc62e583910b8d)) (q (w 0x1dce32283910c49 0x1dd631383910c8d 0x5d23bbc12303b5 0x18436f47798246) (w 0x4241da83aa8ef7 0x1df603080d28757 0x8aa3bfc37f0999 0x3d42aa4781835e)))) (q (q (q (w 0x19140ea86f903f6 0x18641c786168f07 0x1e1e0fb825a8f0b 0x1e26180818d08a1) (w 0x13723c5c12303ad 0xe04379478d88e6 0x17f41c885f48de7 0x1e1637087848beb)) (q (w 0x1de23c7c31d06ed 0x1f4067479189e2 0x48c0b9479386ee 0x1174209878c8f2b) (w 0x1e5e14886f28f1b 0x1e662c783910b11 0xe7a3cdc3290645 0x16407f479d8602))) (q (q (w 0x1dc402e874e8f3f 0xdda2c1c5c50b06 0x18723a7c27304ea 0x1d823d0c63d0722) (w 0x1e0c0fb81fb0722 0x147428a47618ee6 0x144e28e85128a2b 0x143e13c82b90a1e)) (q (w 0x1e8e03080630665 0x1d723d2c2c306ed 0x1e9e115875d820a 0x1ea62dc81890a75) (w 0x1ea23d5c16d0316 0x138c35b47a98cf2 0x7ec2f746b789da 0x18401080d48f5b))))) (q (q (q (q (w 0x73419780868f5f 0xe442f147b18102 0xc6c1bb47b38bbe 0x1ede20a844e8f6b) (w 0x4da3dcc1130499 0xf5c25446958d2a 0x1ef6195828a8f77 0x1efe00e802505e1)) (q (w 0x1c562ef80610e29 0x11cc23a84b50bdd 0x1f0e1c886d88f83 0x1d9a3e2c2990699) (w 0x3523b3c4f109da 0x6bc0f747c785da 0x1f2e18e87148f93 0xdca3e6c113044d))) (q (q (w 0x1f1c3d947cf85a2 0x12f40e7848a8f67 0x11d425447c7896a 0x3543e583768953) (w 0x1b8c2f183910f66 0x1f043a985ee8f67 0x3fc1c485f10f8e 0xa2c06882af0606)) (q (w 0xd0419382f105aa 0x179427684e3068a 0x152c02e80a70b82 0xdd43da85ed012e) (w 0x16142ee875b0f86 0x1ecc2f183910bbe 0x178c3ad87c306ee 0x16163d985850bba)))) (q (q (q (w 0x17ba3a9c1230781 0xaf417847b38972 0x1e363c683fe8f83 0x1f0e0f883d50979) (w 0x1d9a3e5c3d70899 0x53c1f647678246 0x11423e8c4b50972 0x52c25e47d389c6)) (q (w 0x1f5e16383768fab 0x112a2c2c5850dc5 0x50409b46e3882a 0x1f6e34a81ee8fb3) (w 0x4a3eec09d019d 0x99a2a2c54f0a8a 0x10fc1d447df8396 0xf5c3a947e18886))) (q (q (w 0x13640e9848c8ea7 0x1d4e27687528fc7 0x1f1a086c10d0025 0x3423f2c4b50776) (w 0x6ec0f747e78096 0x1fae1eb84508fd3 0x1fb6298818d02e5 0x13723f7c1bb0455)) (q (w 0x74c12647f188f6 0xed41d447f389b2 0x187c1c8863e8753 0x16ac1c885ae8feb) (w 0x1ed403e80aa8fef 0x141c2f847f986ee 0xa9c14e47fb89f2 0x1ffe180839c8ffb))))))) (q (q (q (q (q (q (w 0xdd2400c31b0691 0x11a2401c385057e 0xc5c1b988058662 0x13ac26f8256900f) (w 0xfa41b084b49013 0x12d40a784b89017 0x16f43b681d8901b 0xde41cc476d8b46)) (q (w 0x1f3e3e78376901f 0x13ca408c1bb08e1 0x13e42794813891e 0x7242328488902b) (w 0x20662808256902f 0x8aa40dc50509e5 0x207e1bb881d881e 0xffa410c2f705c1))) (q (q (w 0xe721ffc4c3082a 0xd6c256482385f2 0xa5c1a6482587ae 0x20a60ff84ac904f) (w 0x11aa415c0f301a5 0xbfc225482d8376 0xbdc22543d987b2 0x20c6045833c905f)) (q (w 0xcf2419c04b1055 0xbe417048358112 0x20e60b087ee906f 0xcf241dc1a304cd) (w 0xdfc1cc483d851e 0x4a410681ec907f 0x9e628882789083 0x19fa288c68f0b71)))) (q (q (q (w 0x210e2da85b907ae 0x95a422c05d01a9 0x100c234484781d2 0xb601681528807) (w 0x342288c5110b69 0x342424c0d50162 0x8c1a4484b81ae 0xcc4201484d868e)) (q (w 0xd1a201c40506e2 0x1332427c84d053e 0x164293485188e6 0x215617b844e90a7) (w 0x13ca42bc34f072d 0xf542254859893a 0x7ac010813690b7 0x216c25e485d83d2))) (q (q (w 0xb4c1b8485f843a 0x100c145886185b2 0x20ba201c5b30b52 0xa3c19c482f8a06) (w 0x21961c7833890c7 0x151c23f885f023d 0x21941a783530fa2 0x10f42d582f7051e)) (q (w 0xc3c20985b30b02 0x16e42da849d0806 0x107c212831b0b5a 0xa2c21085bf09f2) (w 0x16cc2d48403062e 0x10f42d544258b5e 0x16f41eb882f10bf 0xa2c20f85b9084a))))) (q (q (q (q (w 0x16a42d985af062e 0x100e2da84030826 0x7a220fc14703d9 0xbdc1cb4425840e) (w 0x219603e81ea905f 0x12d2201c43b0805 0xbdc42b486787ba 0x21ae074839c90d3)) (q (w 0xde41cb486d8b4a 0x16a42c0875a90df 0x159c06e83988b03 0xe2e3f883790716) (w 0x16cc2d487cf0515 0x21c637987f08eb7 0x12f4439c14507d9 0x11c40e4848c90eb))) (q (q (w 0xa3c33f487788d2 0x21e606d82568cff 0xf5c24884fd094d 0x214e075885290f7) (w 0xd6c1a480910a8d 0xcac1b84091869e 0x21f621984090fa2 0xb0c2d5828f0cf5)) (q (w 0x16cc43e487f856e 0x21f63ad847d08d2 0x16e21dfc28f077d 0xa3c33d88818866) (w 0xb0c2d5884f0b5a 0x16d42d48371056e 0x16bc3ad8331065a 0x106620c844a9107)))) (q (q (q (w 0xcac234840906e1 0x19fa3adc8830eb6 0x213c2dc85ad07ae 0x16a421e84330b56) (w 0xe8443e85bd0b6a 0x19fe3ad888308d2 0xe623adc1bb0d21 0x29c348487d81c2)) (q (w 0x221627f85ae9107 0xdda443c3790735 0x1ec067487f90fe 0x222e14b83469113) (w 0x218a33fc43b0cfd 0x7fc40c488d893a 0x144628885bc911f 0x96a448c28d05c5))) (q (q (w 0x21642da489383ea 0x225610584b890b3 0x1aca1d5c2770755 0x1dc04246b38286) (w 0xea608483a8810b 0x4ea099c1030265 0xeec244413b8206 0x122e1dd848a8913)) (q (w 0xa721d6c1090759 0x41c0e0429d84e2 0x58e08281628383 0x4e2191c2750645) (w 0x9c414f41398206 0x1abe1dd86ae853f 0x10b2246c3bb0919 0x9cc164442d8772)))))) (q (q (q (q (q (w 0xfae1db83ea8593 0xfba1f6c3b707d9 0xee421843ef876e 0x1ea612a87a88863) (w 0x4d23d1c05d0f45 0x9d43cd41358206 0x1f8608487e08f37 0x205a3fec2710ff9)) (q (w 0xcc43f148178776 0xaee13582ba8fc7 0xf6a15cc26b0571 0x9b418843b18762) (w 0xe9608083a48623 0x1a7a04cc0991081 0x140c3ff43db8a06 0x1a3e280868e8d3f))) (q (q (w 0xe62420c38f0679 0xe441ce48978a0e 0x226e281844a9133 0x20c2412c4ff1049) (w 0x1284279483186a6 0x1e76281879c913b 0xe52085c50b0215 0x147428c43958a2e)) (q (w 0x42e28f810a8a17 0x4a081c1030025 0x42400941118222 0x41608280128213) (w 0x4a083c1070025 0x164c009410f821e 0x14662ce80128a2f 0x4a28ec5990025)))) (q (q (q (w 0x167c009451f8aca 0x164e2ca80128acb 0x47a009c5250025 0x2c08f4005800a) (w 0x3e007811e8017 0xe9208fc587023d 0x16421d2c3af04de 0x9dc1d445258bfe)) (q (w 0xeb61da83ac8b0f 0x205a2c8c3b50fc1 0xeec3f145958652 0x42613b81088b33) (w 0x145a08fc5ff023d 0x183c28c45178c06 0x1476305851c8a33 0x159228fc56d0a3d))) (q (q (w 0x181c2c945658c26 0x4e29680128adb 0x2082296c4950d31 0x124441245938722) (w 0x167e25088308b3b 0x7ba00cc019026d 0x140834699803a 0x6c05547e18016)) (q (w 0xc03e87da8fc7 0x20960b28162902f 0xcea418c0090f4d 0xc9c402489f8116) (w 0x11ac1948470900b 0x228e21a85b89143 0x16e2452c1ff04ad 0x16aa1ffc5b707fe))))) (q (q (q (q (w 0x5ac21648a78882 0x22ae26184f29153 0x58a351c6a309e5 0x8ac11788ad8072) (w 0x1419948af81a2 0x7aa458c00b001e 0xb82459c1bd013a 0x2a419948b5856e)) (q (w 0xcc15c48b78142 0x4fc0f442b98802 0x6ec3ae87ee9173 0x22ee1d1845c8ebb) (w 0x22c245ec43b0b6d 0x22fe2d982150432 0xcca460c4130895 0x1372461c0a3013a))) (q (q (w 0x11cc22e48c59182 0x232621d85b4918f 0x21ea465c05101a5 0x11042da48cd88ea) (w 0x23461878338919f 0xdca469c4370b55 0x7c412d48d58626 0x236621a85b491af)) (q (w 0x34a46dc415099d 0x59c0d648dd8146 0x39412d48df84ce 0x238e45484dc91c3) (w 0x121426e48e5890a 0x23a623984b891cf 0x122240bc07f102d 0x7c1a6448983a6)))) (q (q (q (w 0x122624484dc91d7 0x225a458c5b31161 0x20bc2dc48ed81c6 0x23c604b834891df) (w 0x3742d282470acd 0x25c1a548f381d2 0x120418a846891eb 0xb3416582de8903)) (q (w 0xcf403983108597 0xb4c16440738672 0xc463a2839c859b 0x235620e88d50911) (w 0xb8c16f80310575 0xaee18d83728063 0x16f4279848f0b76 0x2362351c6a306f2))) (q (q (w 0x13cc35188ef0922 0xb1c3da46a38b7a 0x1d5623a875491b3 0x168c2dd809b1001) (w 0x151c2798495091e 0x1a8c1a7874506b6 0xde41b946a38b7a 0x23e6163837491ef)) (q (w 0x16ec45ec4c51179 0x10cc2db48fb8d46 0x23da47fc4c511fb 0x16e417b839711a2) (w 0x23ec2da828f11fe 0x16ec3a285ad09ce 0x21405d48fb8d46 0xdd402388b4810b)))))))) (q (q (q (q (q (q (q (w 0xbdc1ce48b581aa 0x8ac11d81629203 0x24160b1822a9207 0xb4c26e84651205) (w 0x130c2df83750592 0x6bc3b649078b6e 0x8ac04480ab01ea 0x1fbc27380d501a2)) (q (w 0x41ba803d0076 0x10ec16e8321120e 0x1db647d83730d46 0x1d1447dc43511dd) (w 0x11b23b6c76d06f2 0x24260dd89078b32 0x35c2738835019d 0xdcc1bc828f0732))) (q (q (w 0x16b43a2876d0b6a 0x74c24648358d46 0xa3c46888349217 0x1a8c273876d0b6a) (w 0x12223b6c7450b5a 0x16d41eb82f71182 0xc4c45e85bd0b72 0x13142db88d506e6)) (q (w 0x1db42dd84c10b7e 0xa6c1a548358d46 0x23060e281c0917b 0xbdc44048d58456) (w 0x1db415d8834921b 0x1a8c47f85ba906b 0x16e417b886e91ff 0xe6c06b86c290df)))) (q (q (q (w 0xbdc437835b0a8e 0xde419a88ff0b72 0x21be2de876d106a 0x23fe14a86ab0455) (w 0x23f62df84c311f9 0xd8c2a388f30731 0x11a2479c379068e 0x10cc14983a909b2)) (q (w 0xd3c479490f8636 0x23f4379890f068e 0x23ce18d85b30b52 0xd8c2a381fb0b39) (w 0xe84421828d068e 0x10ec14085b510ee 0x130c2d185b70cfe 0x16f42d985bf1212))) (q (q (w 0xd1a47ec5b90636 0x215e17b837910ae 0x210c22583f30b6d 0x24419987b5058e) (w 0xa4c2da83d711de 0x1bcc42b828d052a 0x23cc2dc82f711fa 0x20d41bc886f0636)) (q (w 0x1a8c2de85b30b52 0x6dc23540918eda 0x1fc41843f38906 0x2fa351c3230907) (w 0x118203ac0bd00ea 0x122205fc1af061e 0xb241ba476d884e 0xdcc19180091063))))) (q (q (q (q (w 0x210e0dd81e8906b 0x22c242bc1f10959 0x2442d7486f8476 0x23be1bf839a8123) (w 0xe0e1c383830515 0x13ca479c0a51179 0xe6a47ec5b5092e 0x39c293490f85ee)) (q (w 0x3442c085470096 0x35c2d680cf0d86 0xc428987068b03 0xa5614a834a8063) (w 0x2342d683530a8d 0x6c0258333013e 0x1372488c0cf01a2 0xadc3c64913884e))) (q (q (w 0x1e361b98375061e 0xbdc2dc843511f9 0x168c05388b4922b 0x13cc24c849b0b5a) (w 0x16bc2dd89150b76 0x245617b88a2916b 0x13cc24c8581110d 0x16ec45a88fd122a)) (q (w 0xd8414a48878b5e 0xc8c0e0828b014e 0x71403f84850666 0x1034202822b09ba) (w 0xdcc1ba85b30b52 0xa56048880311f2 0x3541a580471121 0x38448885269123)))) (q (q (q (w 0x159c1cd839701ae 0xa541bc8389121a 0x130426285bf0b6e 0xa562d785bb110e) (w 0x221e1b0835d0515 0xa2a45ac0a91179 0x99a1b3c36906ce 0xcc43e348fd8436)) (q (w 0xcac16a867c9223 0xa041f287c68cfb 0x245e24584b8922b 0x7b248cc1cb1161) (w 0x26c25e834b0796 0x5040f181328797 0x78e1a583d30042 0x23161ea84af1189))) (q (q (w 0x246e2438205096d 0x78e14981e30979 0x83c2a3859f0b45 0xeaa48ec8b1043a) (w 0xabc3e3491f8876 0x6e40f749218502 0x249610284b89247 0x22c2493c1d30915)) (q (w 0x83c25e4929841e 0x2f2496c3e11257 0x454245492f8052 0xbdc371493187da) (w 0x22c2371c3dd0b72 0x2322499c2490496 0x19fa49ac5ad093a 0x12742d683610636)))))) (q (q (q (q (q (w 0x24414a843b0b6a 0x24e61548346926f 0x168a492c47f1249 0xd242da88b7093e) (w 0x22de18d88d90876 0x24d249dc32108e1 0x22de14a8937116e 0x16cc2d4840310e1)) (q (w 0xbdc20a889a8807 0x24d607488969137 0x10ae21581a108ad 0x159c12280e30b49) (w 0xe6c0e589331162 0xf741d4493385ee 0x12bc44d84690b72 0x226e2db85a907aa))) (q (q (w 0x24de23484350751 0x149c0d3842b1161 0xe5c17982f908ae 0x20bc2dc893708fe) (w 0x221c430834f1136 0xc6c2d485b30122 0xe143f8482f852a 0x218441785bf1137)) (q (w 0x16cc2d4831b110e 0x228a417c2950122 0x16b424e85b510d2 0x20be2d788b7105e) (w 0x10542d782f710b5 0x11b242dc8b70b6e 0x23dc41748698376 0x82c4368546926f)))) (q (q (q (w 0x12842d1834f0422 0x20bc1bc82bb0b5a 0x16bc17b8091052a 0xdd401e87ee90db) (w 0x11940f481310666 0x24dc190886d096e 0x12742da84a10b46 0x20bc1bc82bb0b5a)) (q (w 0x228c42d8091052a 0xaec2d6849d0b6a 0x20bc1bc82950b7e 0xc6c430888690b7) (w 0x16e417b88c490c3 0x24a425b486d87ba 0x168c2da886d1236 0x21842d684a1093a))) (q (q (w 0x216c23d87f102d6 0x16cc2d4882f06f2 0x20be14a85af0122 0xf5415486e3109d) (w 0x16fc2db82dd0b52 0x214425a485b868e 0x16fc20a82bb06f2 0x231616a828a90a3)) (q (w 0x127c23881e10b45 0x12f421a85b50752 0xd2442d88510b72 0x16dc27385a90636) (w 0x16941a9886a90a3 0x216e108820b0a8e 0x16d404883d50dc5 0x12f442d80908dc7))))) (q (q (q (q (w 0x12842d186e305ee 0xa5442885ad093a 0x228c2db85bf0122 0x21442d6849d0b6a) (w 0x1bca371c091052a 0x16a415d831b1272 0x5ac3f848518b66 0xf7c45886f310b7)) (q (w 0x12742d185b5124a 0x203442885ad0942 0x20bc371847b096a 0xa542d985a9116e) (w 0x16da371c5af0122 0xd8433f882f9156 0xa5437180910636 0x16bc468887e90a3))) (q (q (w 0x16d4147834f0dc6 0x220442885ad0876 0x214637185bf105e 0xd94210838b0a8d) (w 0x16bc2d985a9110e 0xa544288091069e 0x21ae37184f28717 0x1fc421181cb1239)) (q (w 0x16d4147839706f2 0xac448684b70876 0x16bc1c585ad0806 0x2144048847b069e) (w 0x218444d438b852a 0x23ec2d74403910e 0x211c2a34423869e 0x22fc45885a5043a)))) (q (q (q (w 0x21b425b81f10396 0x108c1bc87f102d6 0xa54428847b0b5e 0x234423444238122) (w 0x108c2da83a9051e 0x11ec1c584030b5a 0x16cc2d4834f10a2 0xe2e3718091052a)) (q (w 0x23fa211c28f1191 0x1aac3da8471081e 0x2364426867f068e 0xe6a33fc5a90636) (w 0xbdc17180471096 0x16dc33f85ad0846 0x16bc43585bf0986 0x16dc44082950716))) (q (q (w 0x19fe43585bf0986 0x16c401883d91191 0x132c17b85b70b4e 0x16b4211837d06f6) (w 0x16dc33f83790576 0x16bc43585bf0986 0x130c2db8881052a 0x16ba018c5bf10d6)) (q (w 0x11ec25c880d1266 0x24401882950716 0x132e0e5886e8847 0x1bcc14584270fe1) (w 0xea4234867f862e 0x16e41ee83e50866 0x12d42d985a90846 0xa541c5803108f6))))))) (q (q (q (q (q (q (w 0x5ac48c44238122 0x12e421183790fe2 0xe2c018847b101a 0x2172018c091052a) (w 0x3c42b340918376 0x16407780d0852b 0x108e018885e8717 0x143a371c05901a1)) (q (w 0xcd42c040338066 0x15402783328a1f 0xf9c1ee8136809f 0x16ac24b88ce8b03) (w 0xc445348518062 0x21861a9889e90bf 0xa2a435c8e50515 0x13ca436c6f311ce))) (q (q (w 0x16ec2db84c510a2 0xc04070839a90a3 0x16ac21e885090df 0x214c42548518062) (w 0x21fe23a870490a7 0x220612282411161 0x63e0c781910a11 0x143c2d6844110b1)) (q (w 0x108c2db84c30732 0x16bc01885ab0b7e 0x16bc28783988323 0xb4616887bc8a1f) (w 0xaf41b788a90fe1 0x216434d82f090b3 0x11ac187807f009e 0x16d41d4849d08d2)))) (q (q (q (w 0xbcc180852710be 0x108c28785ad072e 0x16a42de819108f6 0x21442d780310b56) (w 0xae41ff404f8b72 0x1c1c2858513074a 0x133417e82ff08f2 0x16dc2618415072e)) (q (w 0x169c2d883bd0876 0x16fc2dc84590062 0x6462d78851009e 0x124415cc423105d) (w 0x13c2df81910b6a 0x214c11985a4809f 0xc42d5804f0732 0x2841a4404f8b5e))) (q (q (w 0x11f42344191863e 0x16da1d2c31505ff 0x139c21e83a98ec6 0xc841bb44798b72) (w 0x16fc23c82b88a17 0x132a23cc0310b56 0x132e23d84b9101a 0xd3c42885bd08f2)) (q (w 0x1e5c15d450f809e 0x11e42d985a90cea 0xd3c28784a30e8a 0x16bc01885ab009e) (w 0xc4469404f90a2 0x8aa027c04f08f3 0xf64019450f837e 0x16c41d183ff0802))))) (q (q (q (q (w 0x105426080310b4e 0x108c46785b70b72 0xdf41bd80310b56 0x16fc2dd85af009e) (w 0xde415d403388f2 0xce02780330577 0x217c2da849d0571 0xce2df80330b5a)) (q (w 0xa5c1a5807d1115 0xae6142876c852f 0xf661f0821d0979 0x1442099c13f0265) (w 0x13a1ffc47308f6 0x149a15dc8510576 0x132c3a244798d3e 0x1b7421644cb869e))) (q (q (w 0xc42d584dd02d6 0x132c211843707fe 0xcc42882bb10be 0xde42d780310b56) (w 0xd7c47a4031809e 0x13e3aa85b68067 0xd1a15dc6a109e5 0x2202148c31b0522)) (q (w 0x121c25b43ff87ce 0x67c0d288bf1162 0x22fc26b84b6833f 0xffc0cf84570852) (w 0x13fc2de85070b4a 0x13e42df85030b72 0x108e1928372833f 0x22ea214c4270516)))) (q (q (q (w 0x16d42db842d861e 0x10cc2dd847306e2 0x1fc426e82cf086a 0xab433e842910da) (w 0x16f42dc85bf033e 0x16a427f850309f2 0xc427084df0b66 0x13e42d7419f8b5e)) (q (w 0x12f2214c0310b7e 0xffc44084cb8432 0xa943a8834687ff 0xffc2d244d78b76) (w 0x16e4214819f0a0e 0xffe2d780310a06 0xc41ff88850b79 0xffe11688b08063))) (q (q (w 0x12cc133814b02ce 0x8c441f85668853 0x35c01884e50a23 0x16bc2df84290a27) (w 0x35c2884429869e 0x52c0a782670a23 0x16fc01884e507de 0x10a4158834f0b5e)) (q (w 0x16c6196848a8853 0x74c25b469b896e 0x159c1bf887c8edb 0x1e5e0d185270462) (w 0x22c2289c5130b7d 0x144c13381670f2e 0x1db41a785bf09ca 0xdfc26845138062)))))) (q (q (q (q (q (w 0x1e5e11885668edb 0x10a621485130b5d 0x10a4289c22f117d 0x16d417b87ea8853) (w 0x139421e843b0b56 0x1fae0188267030e 0x8c42b3837f09a5 0x13943f585b7082a)) (q (w 0x1394288803109d6 0x16f41a785af0062 0x139425645118b72 0x7c41a7803109de) (w 0x20be272887e8fd7 0xf5c2da843b0751 0x8c42b3837f0fd6 0x144401884eb09ca))) (q (q (w 0x16fc2dc84290b7a 0x68c1ff43a98b5e 0x13941cb83010a4e 0xffe018826702ce) (w 0xe6a214c37f0f2d 0x22c2288c5270602 0x59c25c81d30faa 0x1ac46f479784ce)) (q (w 0x25c05e80d30292 0x16f43a2835b0a8e 0x99c21483ff0f2e 0x13941cc406b8b72) (w 0x1ac06b803107ff 0x1e5e2df85af0752 0x14423f5c3d508a1 0x3f4288485181ee)))) (q (q (q (w 0x14462de835b0a8e 0x13ac27288e909a1 0x13943cb85110062 0x1ac06b85b90062) (w 0x10a42df85af0752 0x1c2035c5af0b7e 0x85c02c88b102d2 0xbdc29385470b56)) (q (w 0xe5c07080dd05e6 0x72c11885670732 0x10a401884e504be 0x1b0c2a340718b72) (w 0x144c2de835b06a2 0x1394428407180e2 0xa521d4c0d70062 0x1ac03883a906fe))) (q (q (w 0x1ae2d785bf0b72 0x1c6010807d0205 0xd2a14ac0a501a9 0x207c23843a98532) (w 0x144640783748853 0xdda361c15502e1 0x1e5e18e834d05d6 0x1522428c1ff0bb1)) (q (w 0x57c1154853812e 0x1bd41ad885290b3 0xe3c1ce48538bb2 0x584115485f86a6) (w 0x22060c9825890fb 0x9623b1c4c30ec5 0x7f412b48858316 0x226e0e2822a83fb))))) (q (q (q (q (w 0x173c007800b0dd9 0x228e17c8528913f 0x4ce00e817b0265 0x11a20bdc005113d) (w 0x174244fc32d064a 0x23406a48a78876 0x5ee2e7817a9153 0x13ca455c21704cd)) (q (w 0x8fc0bd48b78a0e 0x140c1cb48c98486 0x11fc235439789d2 0x3dc13348cf836e) (w 0x8bc116817a91a3 0x2366361822a91a7 0x168c36580571145 0x228e27c83988d97))) (q (q (w 0x237e109821702f5 0xb2417582e90569 0xdcc379838506ee 0xa6402a82f085d3) (w 0x2396379837285d7 0x1e32473c12102e5 0x12d23c6c4e909da 0x24c43e848e99222)) (q (w 0x7240e047c78f8e 0x23ee26c84b491eb 0x231c25a48ff910e 0x24360c98450918f) (w 0x1612488c32b06e5 0x1a142284919844a 0x247621b86409237 0x892492c8c70c89)))) (q (q (q (w 0x13b4231422583ea 0xc22494c30f09d2 0x244414542cf859e 0x24c604f80d49223) (w 0x13c427181f504ad 0x24de0e2824c9267 0x7d40ec493982ce 0x24fe0f2822a927b)) (q (w 0x23124a0c07b020d 0x23161bb8375064e 0x246a4a1c3a30789 0x224c2c24945897a) (w 0x252604f80ce928f 0x34402d805f0f32 0xa9c14f494b8f0a 0x253e1a68349129b))) (q (q (w 0x17c0658799063a 0x252c3c2844300b6 0x1a141e14951888a 0x48409c8141097a) (w 0x9944a243c389da 0x138c07b853305f6 0x10e432086190886 0x251c0c384451296)) (q (w 0xf41e18185030e 0xd141a182a906ee 0x13c4271828d053e 0x10e432084430f42) (w 0x25c2aa894b01ae 0x1e6406a80a70ee2 0x11143c289511262 0x13b43c084628787))))))))) (q (q (q (q (q (q (q (q (w 0x10fc3fa83a309d2 0x57422284430f42 0x19d41a3876f061e 0x1e144a889310f32) (w 0x1ada1e1c3c3088a 0x1f3c44387730f06 0x1dc41e1834f0682 0x17f431d80d5014e)) (q (w 0x10e432084430f42 0x11143c289511296 0x1ade18d84708787 0xc6c23481c908e1) (w 0x254414a83c2928b 0xa521e1c4450f0a 0xe4430b894780be 0x23524a9c3c3071e))) (q (q (w 0x24c42c4895582ba 0xe3c1c8861712a2 0x255e4a981d50786 0x24f627684f11279) (w 0x24424acc7b70ee9 0xd341a487cf054e 0xb224adc09f063a 0x10a63e786ab0852)) (q (w 0x98c06287f308d1 0x5740c2859102ce 0x1ed41b984290076 0x252c4a989570636) (w 0xe3c1c886170bea 0x1f3c48849578786 0x186c4ad81029223 0xf0c1c783910c2e)))) (q (q (q (w 0x254e4a989570bea 0x201a3cec35b0f39 0x1614119838d0b22 0xdcc3e78933018a) (w 0x25c2a889550636 0x254c004805b01aa 0xe3c1c8861703aa 0x252c06b85f50786)) (q (w 0x29c4a880d49297 0xe4430b894b0ee2 0xf0e22283c3071e 0xd2a4a5c0b901fd) (w 0x254614c87c5064a 0x254e27684f103b5 0xb743ee875f01a1 0x237603088dc8ebf))) (q (q (w 0x2342aa81f511c1 0x172c27884e3019e 0xb74030868d0ebe 0x16bc02c85330312) (w 0x24f23afc0d10786 0x1e643c0c0390f02 0x25c04f87710aaa 0x33c04480a7014a)) (q (w 0x1d7e3af878501a2 0x2386115822d0381 0x1e6401c803b0f6a 0x29c04f80d1014a) (w 0x1d7c2f18785019e 0x255e17683768ebf 0x1842c780cf00fa 0x1d7e3af80d100ba))))) (q (q (q (q (w 0x17421e8107115d 0x23824adc0cf0036 0x256c2c4895d8072 0x1f436f87b5014e) (w 0x1d7c1c883c306ee 0x256e067801b0e9e 0xec30b809f0f31 0x33c00d895b05da)) (q (w 0x256e3af8391071e 0x29c2a282250b05 0x1b7c07580cf012e 0x1743af87a30026) (w 0xbb43c9806100b2 0x1542112c95b0b0a 0x25c2c485830f02 0x33c044801b014e))) (q (q (w 0x185c4a4895b0b0a 0x1d7c1c78391044a 0x154c04f8544844b 0x89611280d085db) (w 0xa2a2c1c12312a5 0x3dc2c246df8526 0x62c07b85e28ebf 0xf0c2d782250cee)) (q (w 0x1e4e34284a88f03 0x11324adc7670c89 0x258625e895f87aa 0x106c4b0834106ed) (w 0xb140fc81f30a12 0x25c052858f0aaa 0x7c43c180d5013e 0x163431c822509c6)))) (q (q (q (w 0xb741ca86470f02 0x2244a941f3866a 0x16bc09181f301aa 0x7ce35685cb0786) (w 0x1f4a0fcc73f0ca5 0xc041a784bd07aa 0x138c2c181f1073e 0x1edc2db43958602)) (q (w 0x10f418084e3072a 0xdd41a088e8872b 0x1ed422583d506ee 0xccc2db82c5082a) (w 0x10f41ca818d0b66 0x89406b83c309c6 0xc04052809f0112 0x10040aa88e0872b))) (q (q (w 0x1ed420a853d0746 0x4c21e82c50a72 0x62c449440181ee 0x138c20085850837) (w 0x112e06b84e909e2 0x149c07b89330b09 0x35c1e183950896 0xe56052809f044a)) (q (w 0x142627884e31109 0xc040c687b70ab5 0x14242c28401087a 0x13a427183950a8e) (w 0x27c11280d70786 0x224a1cac0a5012e 0x13c4271844b031a 0x3c42c2833301ae)))))) (q (q (q (q (q (w 0xdd416285450a3e 0xf0c1ca837906fe 0x27c0f986ad044a 0xe5606a80a5012e) (w 0xd14189875705e1 0x1614078840186ee 0x112e16283750836 0x138c36a85bf0ac6)) (q (w 0x89406b83c309e2 0x3540528097013e 0x158422585bc8b07 0xf0c27884e30aca) (w 0x25c04f822501ae 0x160c1ca80d5014a 0x100620083748897 0xb1419987670a89))) (q (q (w 0x8941e180f10802 0x29404b809f0112 0xcca2c6c44b01aa 0x13c2dd46398d3a) (w 0x1ed41ba83790a12 0x1dac21e8639058a 0xe54225858d0b0a 0x27c04b80a50b06)) (q (w 0x13a427884e301aa 0x13e11280d70786 0xe561ad81ff0d71 0xc4c17889210f8d) (w 0x17641bb8341068a 0x173c1de8449072a 0xe562ed82c50f6a 0xe542c280f10801)))) (q (q (q (w 0x2943768549058a 0x7cc112809f012e 0x13e06a86ad009e 0xe7a0f9c8c70bad) (w 0xbcc15781f310a6 0xd041a283a305e2 0x175c1bc86f3061e 0x174c3da837506ee)) (q (w 0x294376843d058a 0x173c2e580d5013e 0x13a427684e30b8a 0x13c356822501ae) (w 0xe561d188c683e7 0x138c20d82330b09 0xef611280d709e2 0xabc46387530ac1))) (q (q (w 0x156c2af86f30746 0x13a427683bd0aae 0x12d423984d6877b 0xc0c293879d0b7a) (w 0x16dc37983a3055e 0xef42d985470b76 0x35c1e184e909da 0xef61bc8225012e)) (q (w 0x1d9c1d182af1249 0x1554321863f0de6 0x10f41de863b0b5e 0xc3c1a0834505e2) (w 0xb143da837506ee 0x13c1e184e909da 0x3404b808903e6 0x4144a0822a809f))))) (q (q (q (q (w 0x294027874f03e7 0x1922027c0d5013e 0x8cc07f43bd8882 0x231418180c50802) (w 0xdd41bb834505e2 0x110428b8603058a 0x3544988097014a 0x13e02783bd044a)) (q (w 0xabc1ca8689073d 0xd1417882f3118a 0x19a41bc830f0682 0xb143da837506ee) (w 0x193c32c851d0cc2 0x138c3a784370c82 0x110404b84e909da 0x13c21e809f014a))) (q (q (w 0x13e06a822501ae 0xc0e30d83910c75 0xe5615882a90695 0xe7e2a883910aa9) (w 0x201433a83cd0b0d 0x1614119838d0656 0x71406281c11266 0x1f3c163803d0456)) (q (w 0x89406b837706e6 0x2943cc80a70ee2 0x35404b839f013e 0x29c460439f809e) (w 0xe7c18d80d5013e 0x8dc1f1800a877b 0x21fc3ba43cd8de6 0x76c09083d3079a)))) (q (q (q (w 0x13c427187730ec2 0xc0c2fa822509da 0x98410f43cd86f2 0xf8e25c880d0396) (w 0x1e82200c4d9124d 0x13c43b083cd0eee 0xf0c3fb822509da 0xeb41ba840107c6)) (q (w 0x8ac0b0803d02b2 0x25c04485f5077a 0x1e640538771044a 0xd141a0809f014a) (w 0xc6c3b7831301aa 0x1882027c04f073e 0x1dc21a2c6410722 0x7c4a6439f8f22))) (q (q (w 0x24a41dec34d0692 0xe8c02782250196 0x20921e6c76f0f42 0x6bc11583e38072) (w 0xfc402783c3079a 0x112e0f7839e879b 0x55401c8799003a 0x1fdc02381af0456)) (q (w 0xef418e87a10786 0x135e02782250196 0xf0c3fb80470895 0x1e6400e81550f42) (w 0x32c1de831d0072 0xe7a225c225009e 0x1e841e187f7008e 0x1d1c3b9439f809e))))))) (q (q (q (q (q (q (w 0x6c40f88005041e 0xd3c225839f03da 0x1e6400e801f0696 0x138c0aa803902b6) (w 0x1dbc18e830309da 0xc6c1e687f50eea 0x13c11280cb077a 0x13a42768764873f)) (q (w 0x135c3ba876f061e 0x13c06583bd0636 0xb64208444b844a 0x10c216cc2bf06ea) (w 0xe543f244d782d6 0x1dcc16c828b110e 0xc0c38f839f0896 0xf343fa83ab0626))) (q (q (w 0x89406583bd0636 0xe143c6439f809e 0xec2008374879b 0xd2c25a801f0f32) (w 0x1c7c1458887072a 0xc6c18e83130606 0x13c11280cb077a 0x1fd41d183cc8897)) (q (w 0x1dbc3d0844b1006 0x89406583bd0636 0x111a1e6c39f009e 0xf0c40183850572) (w 0x89406583bd0636 0xae61e6839f009e 0xcc1ba838901fd 0x4028801f0592)))) (q (q (q (w 0x89402780cb0e3e 0xf3615c839f0606 0xd1411988850b09 0x1fdc06b84f109c6) (w 0x112e112839f0786 0xd7c0d481490175 0x8ec07f84570016 0xe2406384db038a)) (q (w 0xec01c83750456 0xf0c1e687990096 0x1ad42258433063a 0xc0c15c828b072a) (w 0x32c38f83bd0626 0x8cc1cf8225009e 0xae621a81a9873e 0xe7e29983910a5d))) (q (q (w 0xd341a482931221 0xbec34643cd8e3e 0x239c1e9444b8602 0x13c437983950526) (w 0x1fdc0c68303008e 0xd14025839f0786 0x10ec1d683750572 0x1c7c01d87b50352)) (q (w 0x2564112804f0196 0x6a4271843b0fea 0x112c1e187f7031a 0x4004804b073e) (w 0xa4e02782b9068a 0xeb420a895f07a5 0x138c3ba843b0fea 0x7c00e831b0e3e))))) (q (q (q (q (w 0x1e64028839f031a 0xc0c0d483cd063a 0x13c14982250196 0xf0c3fb82b9068a) (w 0x122425784dc8573 0xa2c379837505a6 0x1c7c1d683d3072a 0xd1645e801f003a)) (q (w 0xc743cc82b90876 0xa4c1e6831b0626 0x13c06583030352 0x41411541a9844a) (w 0x1c7c3cb8293820e 0x18402e82250196 0x1b92027c04f0352 0x3520d4c04f0786))) (q (q (w 0x27436442b980fa 0x10f43c243038146 0x138c12c439f809e 0xdd2225c0d709e2) (w 0x13a61bb8323064e 0x1edc31b44ed858a 0x2405545098466 0xc0428445838002)) (q (w 0x112c2c280f70a62 0xe7c317822509c6 0x14c2225c04f071e 0x14260c6818b0ebe) (w 0x112a2c6c30301a9 0x13c112838f0a12 0xde41ba444b8352 0x7a405189408a13)))) (q (q (q (w 0x1fc0f545f583da 0x17d43d780710b1e 0x1e141ba8373058a 0x180e027844b0bfa) (w 0x11c11581e501a9 0x4840b7817302aa 0x5ce193832282df 0x2740dd82c506ee)) (q (w 0x5bc0f681e90bea 0x13c3c285fd0c06 0x13c40d4844b0f02 0x7843bd80d482df) (w 0x180e02787850372 0x166431cc58708d5 0xc9c10784410646 0xb141bb800b06ea))) (q (q (w 0xe7c06a8163013a 0x5540b28171008e 0x5bc301822b0396 0x6a43c283c309e2) (w 0x13c22587810c76 0x44c0d7890482df 0x72c2c2821f127a 0x2bc2aa858304c2)) (q (w 0xf0c1cf80d50112 0x5bc2e5804f044a 0x1fc4ab46038896 0x14cc13089188d73) (w 0x35c0f8860300b2 0x13c0d48785044a 0x1ae434646038896 0x13c370878500c2)))))) (q (q (q (q (q (w 0x13c402388d90896 0x1ae622587810352 0x110419187f30c71 0xdd419380ed01ea) (w 0x2416283770b06 0x354115816502c6 0xb6c0b480448c73 0xfc1ba80ed01e6)) (q (w 0x2582022c2c50b06 0x54c20a83e906d6 0x14323895b100e 0x8cc131863d0b0e) (w 0x24cc2c28441045e 0x24c01080170aaa 0x7140e080451282 0x138c31c807b0452))) (q (q (w 0x1e1411280d70786 0x5bc2e587810352 0x17f41cf863f0c06 0x354044844b0c76) (w 0x1902022c04f0d72 0x1140278631071e 0x5a6091863c808b 0x1e120b7c38301fd)) (q (w 0x116022804f086e 0x1f22027c18904b1 0xaa415041a98242 0xa8615382a0844b) (w 0x20b21c1c3a308bd 0x8a4208439f88f6 0xdd21e1c4dd06de 0x11a41e1840509b6)))) (q (q (q (w 0x24321e1c47b08d6 0xb8a202c50505f6 0xbdc297444b851e 0x1fec228830108bf) (w 0x1616022803089c7 0x180e34887210b81 0x172a35cc22908d5 0x140c480416982d2)) (q (w 0xac416c828a8dc3 0xedc2348275113e 0x2cc06746b98d72 0x1b961b580b38172) (w 0x2182390c34f1119 0x17442ac87478942 0x15423a9c62d0c7a 0x127c21e861910c2))) (q (q (w 0x67a3abc5c70c2e 0x94c035419f8f16 0x172424f819f0c06 0x10f43a987570e42) (w 0xc6c3728369087e 0x227c18781af0786 0x1ae425b804503e2 0x1f820cfc46b08d2)) (q (w 0x1ae60e1822f0432 0x12da0cfc43b033d 0x10cc0cf46e5828e 0x138e33c84e2833f) (w 0xb92390c31b08d1 0x188432c8753851e 0x185a271c4e30eaf 0x11427186311042))))) (q (q (q (q (w 0x18643a9862889c7 0x11c02884e30c7a 0x87c0228093004e 0xadc16386b9020e) (w 0x9d41db81c307aa 0x1042013c13500fe 0xacc390802702d6 0x10f421d87d10552)) (q (w 0x1f840ad8433087e 0x203425a81c3076e 0x9d41e1819f0972 0x9e235846900fe) (w 0x194400580050a31 0x6640ca8004826b 0x6640ca87e0833f 0x24c02f80d28387))) (q (q (w 0x614221813889c7 0x1ae60ae805b0273 0xa4a3a9c1070455 0x138a35cc11f0d72) (w 0x1c2a35cc6b901ea 0x82411786b901ea 0x22c235cc2170426 0x1ae4469822f04a6)) (q (w 0x97c10b82130412 0x1d7e00786d68d73 0x1d8627784e50f75 0x1794002800b0ebd) (w 0x1aba3b2c23b0ebf 0x17a2357c46b1142 0x17c36b4767887e 0x1dc604a87e88edf)))) (q (q (q (w 0x13bc275875903dd 0x17b41d18475012a 0x1dc62f785e70ee2 0x3523b9c37f105d) (w 0x17ac21c8137003a 0x1abc2f684750ec2 0x83404a877103be 0x161c2f384c703e2)) (q (w 0x1d8635c85ef07e2 0x93407684e30e11 0x131c3b086030442 0x352110c6b90396) (w 0x23ba263c05f0126 0x1c2c17d85e301ae 0x10e436b852b0bd6 0x4e402d80570e46))) (q (q (w 0x59c11c856b098e 0x874301875f02ca 0x13940e582210422 0x12a2110c6b909e2) (w 0x17c08844a987ae 0x16c3b744e380b6 0x1d8617c839a8e13 0x1dbe00e8063026d)) (q (w 0x177a3b8c1650455 0x110c2d247758882 0xdfc3b087748eef 0x3cc2b5852b0bc6) (w 0x13c427280d701da 0x33c3bac2210d72 0x1e0622186028ef7 0x25404687090c05)))))))) (q (q (q (q (q (q (q (w 0x1e023bdc6b90ef6 0x1dd43bd80d3012a 0x8aa110c6b90442 0x1db42f1477583be) (w 0x8e42b584eb09ca 0x17bc3f485ed08ea 0x17a40ad87750422 0x834101875f0442)) (q (w 0x17823bdc6b90c06 0x1d9a3c0c5e7051e 0x1d9e3bd86b90442 0x1d9c04a843f0c05) (w 0x88635c82210bd2 0x180c101820d0ec9 0x1ae411085f1087e 0x1d9e07988ca8ecb))) (q (q (w 0xb22354c2f90d51 0x1dee1bb87cf00c6 0x1c2c03f80b905d1 0x8ac0c281c100b6) (w 0x53c3b285dd0bca 0x5041068603029a 0x17c411d875f028e 0xba635c81cb0442)) (q (w 0x22a406a80930dad 0xba43c1c18102ba 0x8ec3af820d0c06 0x1ae411085f10396) (w 0x1d7401c80d48443 0xba63c18603012a 0x1fbc30187090e35 0x1d9435c82e90a1e)))) (q (q (q (w 0x56c24142218442 0x1dc445842e98456 0x834101822104a2 0x22a2101c92303be) (w 0x77c101822b02fa 0x1aa42c742039246 0x33c38c80d70d92 0x1e8c2c485650026)) (q (w 0x35402f805b00ae 0x88412884f109ca 0xc42354c2030422 0x13c444884f109ca) (w 0x16ac2d782f901ae 0x33c07985270f46 0x80c10880cf0172 0x354354822104a2))) (q (q (w 0xc460c0822a8407 0xb8415b837700fe 0x1b2c366804709e2 0x1ae406a805f0e46) (w 0x93c101869104a2 0x93c10185cb0442 0x1b3406842038442 0x254049808d015e)) (q (w 0x88412782510406 0x51c0a081848407 0xbe41808620828f 0x1a4602f87188443) (w 0xe72354c59d0bd5 0x13c4272869f08be 0xef4097806488bf 0x1b2e413876e8d73))))) (q (q (q (q (w 0x150a38dc59108d5 0x208a3b2c57d06b6 0xef23b7c4f109ca 0x16742dc4783863a) (w 0x16f42a385b50b5e 0x110c222894e8f0b 0xd241a7876e8f17 0x1e461ad83da8f1b)) (q (w 0x17c02b805b0025 0x1e764a480d10f33 0x4c12780f70dad 0x72c10f47a18dda) (w 0x51c09c82650f5f 0x29c3d0815d04cb 0x1e643ce8203014a 0x8aa3d0c79901aa))) (q (q (w 0x1f1e0dc81ef02fa 0xb223d8c7b10691 0x14aa3e4c3770f9e 0x1f1c294824f04c2) (w 0x1e8404f80d500ae 0x1dec498479d8f3a 0x1d3c4a38105063a 0x174a3d0c15f02ba)) (q (w 0x1c623e3c5e9049e 0x4b40f747d3814e 0x1c2412786cc8fcb 0x344366c16d00be) (w 0x34a3fbc9490feb 0x4e2348c0a70d22 0x51c05280a704be 0x21da410c7a101a6)))) (q (q (q (w 0x9d413e811f0432 0x8ac11789410382 0x1a4406782330396 0x17c02d81090a4a) (w 0x14964a487a11042 0x1fdc348c0a7019d 0x1ab413245258a4a 0x1eba132c00100b6)) (q (w 0x80c3d086cd028e 0x29c4a387188f5f 0x1e8429282650f5e 0x1ebe29282610406) (w 0x1c923fbc2610a49 0x248a391c7230f1a 0x19c39180030d72 0x149413280d70f3a))) (q (q (w 0x27c06a80630f42 0x99610187f70f5e 0x994292c07f0455 0x22c2132c7a10f5e) (w 0x180a391c75f04a2 0x1c623bac2650eea 0x1e36053804b00a2 0x14ac2f188230e29)) (q (w 0x16ba3cec4f109ca 0x94429385ab1046 0x7c1a5834f0f3a 0xdd401d871900c2) (w 0x13c427280ff018a 0x3543c680cf01ae 0x180c10180a71246 0x1dd63ba879d84ca)))))) (q (q (q (q (q (w 0x1ab401c801f0e31 0x1ae23d7c0a7069a 0x3540a086cb01de 0x25240dc89230f62) (w 0x29c3d780030012 0xba40e587228d73 0x248c0a086030372 0x180c3ba86b9014e)) (q (w 0x1e72174c20304ca 0x35401c8719003a 0x9943018775014e 0x94c45f42e985d2) (w 0x86410a820b02f6 0x1b2e00f80d48d73 0x1dd64a0806501a9 0xba2365c0a50d95))) (q (q (w 0xf4c22342e984c2 0xccc12986ec8f3b 0x16bc12985ca8f5f 0x1fde20585868f63) (w 0x14f2410c4750cc5 0x12aa411c54108ea 0x33a413c4ef09ca 0x1f4c3d74853814a)) (q (w 0x10cc21a858690c3 0x214e1748852911b 0x702449c1c10455 0x80c0e5822b0ff2) (w 0x29c06880390076 0x9944298861019e 0x16e2174c2e91292 0x16b23fcc5d504a6)))) (q (q (q (w 0xb8a429c5c904a6 0x13c41ff48618092 0x22f614785d087ff 0x103c417846f0bad) (w 0x8ac45783790b32 0x1f42ec837306ee 0x2ac4a085db0d72 0x160c00d8233045e)) (q (w 0xba430180cf01a2 0x16ea207c5c50406 0xde42cc882f08de 0x1f44578373103e) (w 0x2ac4a085bd0b7e 0x160c00d85130466 0x94c2d480cf01a2 0x180c10182e9081e))) (q (q (w 0x180c4ae87ae881f 0xb0c41d806488df 0x1f403d8377115e 0x6c207846f0012) (w 0x8bc45880cf01a2 0x10a2289c603045a 0x6fc28588af0586 0x6c3a7800900fa)) (q (w 0x10c2214c0cf01a2 0xe416c84110866 0x12e43a244318076 0x16bc07083ff069e) (w 0xddc293837908ca 0xec025822b06ea 0x144c21487af0072 0x103c30182310ace))))) (q (q (q (q (w 0xcd406780d10036 0x10a601d87b487ff 0x6c4a487af08de 0x1e72289c0cf01a2) (w 0x1d423387fd0862 0x11bc115837506ee 0xe401d805d0b06 0x524117801b0012)) (q (w 0x52c0d280d10266 0x94c469840f04ce 0x8cc289885307fe 0x22ba03ac0cf0c06) (w 0x2504032807d0f4a 0x99c0d180750dda 0x214c1ff825311a6 0x3443a7801b0a26))) (q (q (w 0x1d62078603019e 0x52629382530a51 0xffe03a805f01a1 0x5dc116811f0ea5) (w 0x99c02d81950332 0x1d410186cd02ef 0x1f220cac0d10e16 0x11be067840f80fa)) (q (w 0x18c02d822b02be 0x144c4a080ce8a27 0x153c03a805b0a8a 0x65606883ff032a) (w 0x5da1ffc8bd1081 0x17c06780ab04ca 0x3440ca80ad00ea 0x179c12785d082ef)))) (q (q (q (w 0x1d7c127817a832b 0x1d40bb87f484cb 0x144e045884082ef 0x153e294824f0a55) (w 0x34235cc3531081 0x11ba03ac0750622 0x222403a446f8012 0x864133407582ee)) (q (w 0x14e029818482ef 0x21ca3cec19b024e 0x1ebe25b84b90562 0x122c196828110e9) (w 0x9fc18647f58f5e 0xa14184430b8616 0xd4c0228934861b 0x211e2838846905f))) (q (q (w 0xfba183c3070515 0x53e259814f0562 0x19ca1f7c4f711b5 0x12ce39b864709fe) (w 0x1b4e3fd86d30bc5 0x16ba39bc20b03d1 0x82c25e47fb8e8a 0x18ec1a881f890eb)) (q (w 0xd441aa85549113 0x15841a98644915f 0xd6c2a948af915e 0x22f645786350c52) (w 0x22fe2a883530c2d 0x213a463c7190d91 0x156a46cc3470552 0x190a473c63f06a6))))))) (q (q (q (q (q (q (w 0x113a474c55f06a6 0x2743a049058326 0x243614788408e83 0x24461a784bd1179) (w 0x171a48cc28f1285 0xdac25a4921849e 0xa0c1dd8289076e 0x1b9c2228920924b)) (q (w 0x93c2f046e782da 0x68c0bd49218b92 0x24c376419d833a 0x9dc1d64929811a) (w 0x164613b8590875b 0x1002038c27500e1 0xedc43944018662 0xc0e053830290e7))) (q (q (w 0xb4246fc20911bd 0x25449442d184e6 0x10ae182842a9253 0x1f823dbc4f70f6d) (w 0x13d443f47e1801e 0x24ce27b876290ff 0x180a3b3c0930ecd 0x2a43f246cd8d9a)) (q (w 0xa0e14189148fcb 0x7f2035c04500d5 0x1ab42c641fd89ea 0x243e281890e8b1b) (w 0x167a43bc1c710ed 0x13143aa459f871e 0x19fe13a867e8eab 0x106a462c74f1189)))) (q (q (q (w 0x1cfc3d7441b849e 0x204e27a88128f5f 0x229227dc4fb09a1 0x13e43b648a589fe) (w 0x24d61288170922b 0xce23b1c5030ec5 0x13fc1ce493d8726 0x254e128869c929b)) (q (w 0xd124abc4f5099d 0x47c3f043458036 0x1d1e1c787468fc3 0x1d52487c391121d) (w 0xe44370475589fa 0x1b8600489548723 0x204a20dc5050835 0x13e447748138982))) (q (q (w 0x229607488a491df 0x21824a9c50512a5 0x21861c7828f05f2 0x2556450848d08d5) (w 0x171a475c01b11d5 0x139441f4959888a 0xbe42a0495b89e2 0xbe42b7495d8c4e)) (q (w 0x1dec06a49618a46 0x258e0e281ea8ef7 0x197a49ec28f1279 0x7b24b2c627051e) (w 0x13943b649678036 0x4bc3d7476d89d6 0x25ae17b889892d3 0x15aa42bc85703cd))))) (q (q (q (q (w 0x1dbc29f496d81ba 0x25c602f851c92df 0x25ce27884ef1079 0x19ca4bac4ef1219) (w 0x33a4bbc65f07ae 0xf3c2354979812a 0x25f61ee84b692f7 0x25fe2fa812d0205)) (q (w 0x260629982fb0c31 0x260e32d83d70cdd 0x14005800f0ac9 0xc0c38f49858ca6) (w 0x7aa4c3c0070d92 0xd6c413498985d2 0xace159802e904f 0x21d425b832d124d))) (q (q (w 0x7aa4c6c3e71317 0x1dcc2df498f8136 0x1aba3b9c5670b5e 0x4ac2c346af8376) (w 0xd544b9499192aa 0x264e1ea83d292e7 0x210a4cac2fb0f6d 0x11324cbc091027e)) (q (w 0x11d432a4999882a 0x4d24cdc6530ca2 0x3c2b286d508ea 0x266e4cd80050016) (w 0x14005800f0211 0x6c43f0499d876a 0x26860078102933f 0x268e116811f0016)))) (q (q (q (w 0x188a4d2c3290915 0x118a4d3c53d05f6 0x11d433449a98746 0x110c2c349ab8cda) (w 0x213618d884c935b 0x21ba4d7c37f121d 0x267a278c4f109ca 0x1042437c22b0472)) (q (w 0xd4c4ad491f923e 0x210c01081ea9363 0x267c0f549b38376 0x9e24dac0210252) (w 0xa9c3de49b7831e 0x1c7e1a4834d0e3e 0x259a3dec5910e41 0xab425e4967803a))) (q (q (w 0x6c424549b9855e 0x2840f5448b8376 0x26f609781e89377 0x267a4dfc30f11ed) (w 0x27060f581ed0256 0x7b24e1c69b10e9 0x16c425e49c58152 0x8641f089c7896e)) (q (w 0x13dc23a84ce9393 0x7ec3a444cf882a 0x814107899c8e93 0x27360e9882c9397) (w 0xbb24e7c03d0f69 0x1512176c335014a 0x15124e8c09d0146 0x142ab800b001e)))))) (q (q (q (q (q (w 0x120c23649d38aae 0x2c002856c93ab 0x4124ebc64b001e 0x25524ecc00f000a) (w 0x276e1058207133a 0x3c00580050b11 0x48c2e349dd8c36 0xe6432149df8c3a)) (q (w 0x278602284df098a 0x188a4f1c47b096d 0x127c32d49e58092 0x27a627f84f293cf) (w 0x2c00780050b1d 0x147c070801293d7 0x38406e852093db 0x27c6005801293df))) (q (q (w 0x145a4f5c63b13d5 0x1924005800f000a 0x4d6007813493e7 0xdca4fac04509e5) (w 0x27de18d87cf0e3e 0x27e615482b10ce9 0x27ee15282ad0ce9 0x1ec08382c511b1)) (q (w 0x213433a846d078e 0xa2c1688331100a 0x1d3c4fb87b513f2 0xb4618d83730f9e) (w 0x33a4fcc1230e91 0xf8426549fd8036 0x1b4c243873a93ff 0x280604e897e890f)))) (q (q (q (w 0x280e24d84a10c65 0x28161dd83b70969 0x19e63d586790bd5 0x9dc13a827d10ed) (w 0x164420581628f57 0x1f3608c87cc940f 0x162a17ec2fd0831 0x9e220cc1970336)) (q (w 0x7a213cc37d06f6 0xc841b9437d933e 0x282e02b80d09413 0x15c2506c2c306e9) (w 0x283e118893306fe 0x1d8a508c75106e5 0x10e43184a1386fe 0x285e21d862e942b))) (q (q (w 0x286623f82150971 0x96250dc8bd0955 0x38c3144a1d8a0e 0x22ae07a88aa943f) (w 0x18c2510c4450c2d 0xa8c1d84a23886a 0xf4a151c3c1078a 0xc1a1d8c43b075a)) (q (w 0x7243fa4305860a 0x123c31941c98f5e 0xf061bc890e860f 0x28960e281cb03d1) (w 0x24d249dc1bd1275 0x7dc12b4a278092 0x124c24c866e9453 0x8ac0b2824c9457))))) (q (q (q (w 0x130c2608662945b 0x28c61478682945f 0x28ce2328467004d 0x14ea51ac3e90979) (w 0x886110852f05ee 0x19aa51bc4c10a31 0xe6c1cc830106a2 0x13c61bf84f09473)) (q (w 0x176a51dc4c30c7d 0xcc42454a3d8986 0x290627b8640947f 0x290e250849d0ba1) (w 0xdaa522c1f51011 0x12e425b832b0562 0x1dac4288548948f 0x1dac3d6854a90a3))) (w 0x1eb61ee84bc8ed7 0x29262a582510a8d 0x276608f800b13b1 0x292e014821d0175)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(12,1035923583082487945),(19,9187577560622870315190),(22,4706014259679983407852216439144582),(24,95663820357678),(25,8412683683694915371161),(34,95),(39,4722659250933439135761),(41,6494042137350181625991),(53,1135039060446134318),(56,116009685147786),(57,836883134074876732947563184198),(58,12215124031),(66,534854176828931903333271257224),(72,8966153548904489402536),(76,100616656593031),(89,14564139161),(95,7785332210516859191411),(99,14832279698),(129,873790146729820294),(130,873792345753075846),(131,873796743799586950),(132,124804368777350),(133,14499591230488700059682),(134,873791246241448070),(135,873793445264703622),(136,873797843311214726),(143,107214464712872),(153,100067437764751),(154,8929251051358054056050),(155,1035923583082487942),(156,55012618834602977764950150),(157,1035927981531652230),(163,833262149740863630),(164,819750799357239312),(167,131957033476281),(177,1053937981860438154),(180,1035927976296177703),(183,564567458445238546991355723920),(185,1089992620221554834),(187,1121502421899878560),(189,819754099772031030),(199,123616834470152191827386402),(200,1094493471136735379),(202,1035933479626129471),(206,7121262966551994310710),(207,8412584591307564245127),(212,100615380688935),(224,1089971177462849682),(225,564559297937638673671957897362),(227,16309330130),(228,5111783787408652626005323712716967),(241,616564265785070719723181252782),(249,873781350636798086),(252,15369437304),(254,4612230989720588820512),(257,12416393279),(272,1080977169931051089),(273,1116998273120780440),(274,1049465171377447046),(306,7084369478404239851583),(316,123315045737123898500644930),(321,9298280542513911234761),(328,1094493471136932041),(329,106662426919046),(330,14429569159),(331,1040450275608486035),(334,963883583378350214),(335,1035941177416278150),(336,1035947225669755014),(337,891353100413998297987756130342),(345,1049431082355728518),(348,14161174670),(349,74961887282221612415041598),(356,1053955576194228362),(357,423389497565749318),(358,1067481768373346442),(359,941365585442832528),(360,133606301008087),(364,129207784546474),(372,14429921343),(373,7933036814230610911367),(374,968357492902936600),(382,4722929494952453611597),(383,1121529913046376658),(385,100615448510550),(386,8892357580805304238225),(387,1089988765688979542),(389,131955422773392),(390,959381633421082768),(392,11946811535),(401,1089988771796639890),(409,783706608773414958),(418,5132048863433570611468493053354119),(431,8412692696941886718105),(435,9187505488733100589209),(446,8412544060559849750694),(449,36876591452328371157786674),(453,13892821137),(456,508960090113040416),(458,128107534688406),(459,4538408002222931247184),(463,1139547611231699127),(466,1121529913046393045),(468,972895730904776839),(469,16242229475),(470,16242262243),(472,1089998668676251814),(478,8486470663288824971407),(479,4353900032388126924879),(480,995357646566055968),(481,1139547611231772898),(485,75264155639668449299849369),(486,1040456872678277270),(492,1121523315305160857),(493,4169401061505165893649),(497,128654538793103),(501,1117024664621465800),(502,1080992019110232232),(503,563017031416160363),(505,139104530219189),(511,4665404854681074819274392650301462),(512,16443654365),(513,76473745663674070997852354),(514,508963937799643153),(519,1053955572636999818),(524,7896017208799139078230),(525,4169256924873861890073),(527,824256049930616982),(529,14765727957),(530,869295345343209638),(532,133605092352139),(533,1085495067303846033),(534,63775338521714209518870631),(535,1135037413930401964),(536,9298217483318403915915),(549,3800452665383265624078),(559,62264992881406720961142816),(567,128656686186643),(572,430846659170219523820350717984),(576,1139544311555875029),(577,128657021845651),(579,134703060787329),(580,9335169527061367455956),(581,1135041810500346035),(582,1135043461982617780),(596,316950433453563861359129321528),(601,16913465473),(611,11745304711),(613,1121523865061171369),(615,4612235524110099030123),(619,138554573168844),(625,873797845257437327),(628,133055269912722),(630,1089988771460563083),(632,4612194978515822813201),(637,563017031415988289),(644,1654877),(645,16309108883),(646,11745362059),(647,16308846739),(648,7453061119863585177632),(649,35666890743346460969328665),(650,3187027),(651,1035908187906162790),(652,1089951383434608754),(654,1080944184179867760),(655,702641815480746012),(658,14161363091),(662,544971292731129894),(674,684627416971264024),(679,864791193677455376),(690,1116972981198831736),(694,1053922586415644778),(704,9187564044322335940742),(705,963870386017198219),(706,11677450286),(707,15705358563),(708,927821796849270862),(709,963869287847886934),(710,100614844530774),(711,80273610948704),(712,1859759),(713,508960089509019662),(714,136355885244595),(716,16645005533),(718,4464621029226963206169),(719,436896997308817433),(720,1135006073687965820),(728,1135041812513890484),(762,873799495061913738),(769,105565331505215),(796,579420623554679150829785849998),(826,133605160050886),(827,783705507583754289),(828,8855301942176215605295),(829,508960089509019718),(830,1026942225639678146),(831,76473745663681218561597640),(832,38688024583651682209234961),(833,4353895526037841174575),(834,1117019159009239136),(835,1117019161626460249),(836,1117024659184681049),(837,1117012018828288152),(838,657604169670852686),(839,4464634545523806371905),(840,14429905056),(841,8855473062466563088465),(842,69519986937908557633470598),(843,4722915988551550877758),(844,824256598411174023),(845,76171514204269013099806900),(846,38689795484596856347287584),(847,4169401061505165950993),(848,136354878636151),(849,8929278091650200658094),(850,136353804632183),(851,136354878374007),(852,594269251760900024081905549337),(853,1094481374092542086),(854,14429905038),(855,9298276039463032791223),(856,4169256928722152669222),(857,109962371203209),(858,118211527385238),(859,133605831139506),(860,4353868498392762753046),(861,1121523864993988761),(862,10537107520),(863,106115288473724),(864,14429716633),(865,770149624362426382),(866,87971198582838),(867,13892968608),(868,963850593868234838),(869,14430036103),(870,864791193812328511),(871,1085473625417785504),(872,10537107552),(873,16913006721),(874,1134987379708313724),(875,864771402066083904),(876,914336286801248320),(877,14765646029),(878,16980238541),(879,69823878766432928203858114),(880,133053122207883),(881,13892845713),(882,1121530463204548777),(883,864791195757953087),(884,16980418780),(885,963875885588340800),(886,819735405792378934),(887,9150548936445525671993),(888,1135007169977966679),(889,1139536064882999490),(890,1117010367546597430),(891,9187573042176412975271),(892,1116998272918749241),(893,136353804116064),(894,1121496924475826326),(895,13892845707),(896,9298028306845622304814),(897,6715335499043998122038),(898,576529479565729884),(899,14315123807345938333762),(900,864787345521631296),(901,10738671763),(902,1139547611231617208),(903,7084270384366748745792),(904,133606032556210),(905,16309330098),(906,864771402401169472),(907,78624410157102),(908,7932924192900087103622),(909,1099011912761753775),(910,11745280139),(911,8412710711340798935190),(912,134156727894231),(913,7084360467906450227263),(914,105565330866239),(915,13892968598),(916,1117025761380720704),(917,1116998272918937664),(918,136351656632416),(919,1089988770453708864),(920,1139547611231699122),(921,1139547611231748312),(922,9187528005075795230806),(923,1121502422369714342),(924,16644964481),(925,16644571265),(926,133055269232743),(927,16711983288),(928,12349530259),(929,101167351931027),(930,9150548926544216793134),(931,436896998114123801),(932,36574359866791184122036249),(933,10537345174),(934,14429692057),(935,195),(936,7785075503138941591650),(937,873791795997261958),(938,4612231017211802509404),(939,594280739692173386338611576846),(940,6604483882421530288226),(941,1094473127419191359),(942,1094503364593827978),(943,864790096045736000),(944,38689205319407381053177873),(945,563012083009724508),(946,9150287705671201398812),(947,10268844167),(948,1135028616293875868),(949,1116998270905163831),(950,563013731605798941),(951,3579064710501799034897),(952,1458349),(953,76168746805287358971764782),(954,62266837853094002279137414),(955,127006478434350),(956,3800308532600788828174),(957,1053957773270892682),(958,113810192121991),(959,38690238463189494440665117),(960,8486466149785069477952),(961,8486470661086043594895),(962,74962256289185971424395310),(963,38690090632502035633012768),(964,4722875446808652668945),(965,968389380350853254),(966,968374534997680271),(967,14430060691),(968,4464621025928226742289),(969,41210733140491665397779388095615729720),(970,3800308532600855977998),(971,968387729405665423),(972,96217066496016),(973,1103514963975757970),(974,788223404620783751),(975,7637816826165365768335),(976,14429839531),(977,113809252540462),(978,15772303567),(979,128654807253130),(980,1080959577744744497),(981,138555110088899),(982,1121528813870317752),(983,9187577558973266985127),(984,100067235856447),(985,9002983991055238496320),(986,16309215434),(987,563012083009585200),(988,1135012671294611612),(989,38690090871222506590363704),(990,134156727804079),(991,936862535503896711),(992,936862535705477262),(993,136903694032953),(994,968389382498336903),(995,1053947878135644223),(996,128656954998922),(997,4722911480554212614192),(998,1116998273120706712),(999,1720525),(1000,75264635363109006095352008),(1001,968374534997622918),(1002,1121515066820534441),(1003,15772303499),(1004,1035929630799093894),(1005,8486326530506415587462),(1006,12282232979),(1007,106115020226720),(1008,1026919683100868776),(1009,7896026202252887867535),(1010,968374537145409671),(1011,10738606219),(1012,133602945056918),(1013,1049409089505460272),(1014,529881862313000388621442007054),(1015,16308953258),(1016,1139547611231781084),(1017,1103503417626951836),(1018,5111783787408652626005323712725159),(1019,15436898475),(1020,1080963977804906559),(1021,1117010367009726510),(1022,977398780709625990),(1023,38689795628729638756548625),(1024,133605160050838),(1025,16980467917),(1026,133605831188693),(1027,16309305557),(1028,67624327643168),(1029,1121530462063894697),(1030,136905573990569),(1031,8154037394664548139040),(1032,133605831098551),(1033,563016481593081918),(1034,4612235522459623473214),(1035,1035943925054292115),(1036,544971293200941088),(1037,4501537040869876047934),(1038,129207851638962),(1039,129207851696306),(1040,8929278042715825545322),(1041,9298248963432396005392),(1042,128654538793098),(1043,4464634536725028732953),(1044,38690090871215907842564121),(1045,84122707042446),(1046,134156727894199),(1047,436899747228819481),(1048,1053963272909848714),(1049,84122707042443),(1050,73148646153821141134328012),(1051,3579091732100301332494),(1052,133606434857099),(1053,869295894494970001),(1054,35667112131297494145032214),(1055,38690238350587407785787421),(1056,4353868498943659786262),(1057,133603012305062),(1058,13892763787),(1059,436884902144049177),(1060,14563877006),(1061,1163297),(1062,133605160050823),(1063,69521204589670402503540930),(1064,1116992773347090489),(1065,963870387493060671),(1066,4722875449007676186672),(1067,3712121714298197396716715365957720),(1068,15772041391),(1069,1139547611231649965),(1070,8486331036855090659496),(1071,4722803379867624931353),(1072,3800466176182080364561),(1073,35667112131297494145056847),(1074,950360688727310483),(1075,1121530463808970968),(1076,134156727763127),(1077,5132066196407620016681475903127746),(1078,76473745632148872733720770),(1079,1026921331764297885),(1080,76473745663678469782438082),(1081,1080992019110232231),(1082,1121523865061171383),(1083,9298276039463033012434),(1084,4722659250934043090969),(1085,544999334170386520),(1086,15772041355),(1087,68727597850716),(1088,4722875425365826994193),(1089,968369587530244159),(1090,4722875425365827117088),(1091,9187505488733838868674),(1092,125906430140503),(1093,1040450275608510671),(1094,1974499),(1095,544971293200744473),(1096,7969961796232091926607),(1097,1089971177462775954),(1098,1121530462130938039),(1099,3579091739248066830368),(1100,4722803380417381130272),(1101,1482922),(1102,4722915973707069898807),(1103,133605831155925),(1104,133605831123122),(1105,4612122919274464084000),(1106,544988885588361241),(1107,129204830912566),(1108,10268860558),(1109,106114684625049),(1110,1053937981860438159),(1111,136349643120727),(1112,810743601982406702),(1113,133603012305043),(1114,1040450275608289415),(1115,4501537032073783025726),(1116,828762948696940713),(1117,36876591452328371157786706),(1118,136353804386393),(1119,7896134288640320413774),(1120,133053122240658),(1121,824254399454986286),(1122,125358352974024),(1123,6752183951195412414550),(1124,869294794916208694),(1125,87970997739655),(1126,4612231017211802476632),(1127,136905506963637),(1128,106115221553297),(1129,106115087269942),(1130,133053122166930),(1131,6825871803763126566944),(1132,70428415467721786926940354),(1133,4722929499901061374059),(1134,113811735707783),(1135,869296444452053046),(1136,1089977224910946450),(1137,9335151511563212128460),(1138,1139536064144801986),(1139,1053925882802675799),(1140,1089954680358510679),(1141,118211594018951),(1142,3579091739248066830365),(1143,4612122919273658318877),(1144,118761685926041),(1145,127008090284167),(1146,1103514961828012178),(1147,1720413),(1148,15772385419),(1149,1139547610493460696),(1150,1121502421899804825),(1151,626472924070989622191819686082),(1152,38689795628729638756933664),(1153,1139539360531988618),(1154,4722875449006535221265),(1155,1117026313083437234),(1156,1117026313083437239),(1157,138555110105300),(1158,35667112144808293027143702),(1159,508960090381475872),(1160,1044952773643403353),(1161,1139544862318362829),(1162,563017031416029213),(1163,76171514204260216671240372),(1164,35667554911710304667295782),(1165,74961886894903796379025456),(1166,13892452448),(1167,1090000867967975594),(1168,963875885588070463),(1169,100616455241875),(1170,136904567341208),(1171,138554908754132),(1172,84122774093878),(1173,1121523865061089449),(1174,1121523315305275561),(1175,65288783422205408773849233),(1176,14429610126),(1177,68727060914268),(1178,292760367212609550),(1179,1135012671227527324),(1180,1135012671227568284),(1181,133605830877331),(1182,4353895520541424107599),(1183,100616723816599),(1184,873796744135131270),(1185,4353949574183386660902),(1186,133605831139509),(1187,14429839495),(1188,14429716627),(1189,8006751720834031911056),(1190,4464548966684519170080),(1191,8486470663288824971398),(1192,968391031765778567),(1193,508942495779250208),(1194,9298276039463032750258),(1195,563017031751729260),(1196,100067302817846),(1197,4612122915973982584861),(1198,9298086833846011830353),(1199,1049409089505689648),(1200,7600761199081552486428),(1201,101167352160406),(1202,9298194954321929101383),(1203,101167351849095),(1204,75264635363083714307678375),(1205,4722875442959758254112),(1206,7084252339176946802713),(1207,614061785242710218238216101920),(1208,8855225365589321138288),(1209,36573806464478319221088278),(1210,31133418919791602168225814),(1211,9298276032309361516649),(1212,12282232985),(1213,1099011915244781735),(1214,1121530463808970936),(1215,7158165463547801387146),(1216,927820695659610193),(1217,9150675058121249792105),(1218,1116991675178483832),(1219,878302542450212950),(1220,968374537145204799),(1221,76171514204269011489194167),(1222,623997044361412274516124950697),(1223,968375087236792473),(1224,5111781311830583937523975525310631),(1225,1040455772025438313),(1226,4612194984014454849553),(1227,8966153548904489427118),(1228,4722929494952654995504),(1229,76171477310752275358351477),(1230,124806650757288),(1231,1026921332368310440),(1232,564559297457987292910505246854),(1233,8412584586908913688710),(1234,1135041812513841332),(1235,8929151952371149840465),(1236,36876591447820373215297586),(1237,9298249016208954138736),(1238,15705333935),(1239,4612194978516896579613),(1240,37782510923155265707810841),(1241,133603012305031),(1242,8412544060559849742471),(1243,18777373889419200718953653516160606242),(1244,136903225057464),(1245,968375087236792467),(1246,1040432681274720431),(1247,761939),(1248,8523422683936205406358),(1249,623997044361371742119478616244),(1250,968375087236694151),(1251,9298280542513306992820),(1252,76171514204268461733347497),(1253,1121521114201645228),(1254,133605830877365),(1255,133605092581515),(1256,824242304827080728),(1257,810742502202212376),(1258,9003105611334519472275),(1259,1053941280395296874),(1260,1026919682631098536),(1261,623995229164649726271867469996),(1262,927840490828922958),(1263,8486430115490425069607),(1264,8928778133259636375584),(1265,1139547611231748280),(1266,8929151935873978343439),(1267,1089997561647743031),(1268,4501550554417738793022),(1269,98967590600800),(1270,47153494062834282639663137),(1271,684626314707345437),(1272,564555065922452710034360025104),(1273,1035926881885814886),(1274,70376932425790),(1275,133605965357206),(1276,299617156619161784526542594073),(1277,133605092892873),(1278,10738589831),(1279,1121523315305357481),(1280,7158165463547801428106),(1281,133055269232695),(1282,16711983320),(1283,124806113878154),(1284,16309256339),(1285,11745362065),(1286,15772385487),(1287,64684652355607195743428694),(1288,8117116896465713520738),(1289,563012083009724445),(1290,117659489140822),(1291,127007955173462),(1292,1121529912375124149),(1293,614082942625284724699192787000),(1294,436884902143983648),(1295,963817603619627037),(1296,117659488927822),(1297,127007955222614),(1298,12282405030),(1299,2914878324013321764881),(1300,4722911454162846146592),(1301,136355683164247),(1302,1135012671294685340),(1303,133056611459195),(1304,35667112149311342361632815),(1305,9187573052623585460403),(1306,1121515067961442473),(1307,8928881733096315003003),(1308,5030631831613676567078251488608273),(1309,128651250065504),(1310,1135007169910759478),(1311,1135041811104325811),(1312,131950053400672),(1313,126456051982423),(1314,553978491985723417),(1315,9187577548526832779416),(1316,864786796167815192),(1317,75263602025642968384438417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577541,get4 s2577541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6860d081a70fc1 0x188a0e3c1c70ca1 0x4d2526c61f098a 0x62c42a41358ca2) (w 0x289e0c48a26949f 0x294629f81f70a51 0x294e12c82570312 0xb3601e84070599)) (q (w 0x7a2203c4c50cd1 0x140058a558206 0x177c024852a94af 0x296e262864a94b3) (w 0x29762f182510b5d 0x297e19982510dad 0xd443fd82510bdd 0x1782530ca5d066a))) (q (q (w 0x27a2531c6290a0e 0x4ac42149e9898a 0x299e4cf885c94cb 0x24d2534c2370015) (w 0x3c4f8493582aa 0x1f8452b49f1800a 0x29560838a5494af 0x1aea535c14303d9)) (q (w 0x123c3114a6d87ce 0x24be106892e94df 0x148a245c48b0971 0x18d2538c0e301d6) (w 0x1982183ca2b060e 0x28c2515c66d0986 0x1bc431b4a318942 0x18b424f85c88de3)))) (q (q (q (w 0x3c28f4a739486 0x12da53ac00b000a 0x287253bc21d07c2 0x126432d4a1d81c6) (w 0x96239ec73d0c5a 0x3c28e4a7984a2 0x6253dc00b000a 0xf9c4f140198286)) (q (w 0x26a624c89a894fb 0x12da05eca6b0179 0x126c28c447f88fe 0x5ec002800b001e) (w 0x126c24b85d094d7 0x29fc4f385d694ff 0x18cc262862e93cf 0x2a0e26286669503))) (q (q (w 0x1992542c2330ccd 0x1eee32b86610f76 0x2582543c1d308d5 0x2a261ce895d107e) (w 0x2a2e28184f90cd9 0x295a546c9810f6d 0x263a52bc11f001e 0x6b2042c09b010a)) (q (w 0x1eda0d6c1150232 0x3d403a4a8f85ee 0x9cc163810c9523 0x2a5614080849527) (w 0x2a5e2ae80e90bd5 0x2a662ea84950cd5 0x189253dc64f14f5 0x148254dc55106b6))))) (q (q (q (q (w 0x2a6c17c853f06b6 0x20ea54ec3990736 0x14d44f8483b81ee 0x150c073852293e3) (w 0xd6c33949ef93de 0xdfc2be4a9f8ac6 0x15bc1bf86269543 0x19b41bf85789547)) (q (w 0x2a961cc8aa31202 0x2a9e2b183530c6d 0x5da550caa10ce5 0x270a07dc1a301f6) (w 0x45409f814b1086 0xbdc3444aa9840e 0x2a6e1cc839b1536 0x1562555c2070d9d))) (q (q (w 0x204c09a4aad86a6 0x18c4249866a955f 0x2ace21a86689563 0x1cc255ac1f90fc1) (w 0xfa41b54ab78fc2 0x227e4f1870d113e 0x143c408840b0eb9 0x19c2205c009102e)) (q (w 0x13cc517ca2f1506 0xd34012894e9507 0xf3c2384ab983da 0xf461e8834c9577) (w 0x1eda55dcabb03d1 0x22342384abd8602 0x1a4c248866a957f 0xdb2560c39d0d3e)))) (q (q (q (w 0x26442124ac3850a 0x8044ed4425822a 0x2554117899c9323 0x1abc1e7858693b7) (w 0x6ec0f587e90416 0x16845578984958b 0x123c248865a955f 0x1a4c248853e958f)) (q (w 0x2b06279839d1582 0x14fa564c4970cdd 0xbe429e4acb891e 0x204c3344acd8c46) (w 0xb4c1ba4acf8cda 0x1cfc1178a6685a7 0x10cc5174a678416 0x2b1c564865c95a3))) (q (q (w 0x2b4e117899e9593 0x82c11683c91385 0x2b3e567866a95ab 0xfb414082b1122d) (w 0x82c42e81b11386 0x270e56484f2922f 0x19aa4c6c2071319 0x2b663348ad7891e)) (q (w 0x1962537ca6f0c49 0x2b763348adb892e 0x2b7e30e84970c45 0x2c08f80051341) (w 0xd34153836c9343 0x2b64279434d8692 0x2b864c68a6695b3 0x2b8e00781030e6d)))))) (q (q (q (q (q (w 0x2b9601183430ff9 0x21d2573c2f70aa1 0xf5c3c44ae987ba 0x9601281368f13) (w 0xe0a575c4150f95 0xe0e33486611356 0x236a410c4151041 0x197c32d865708ea)) (q (w 0xd941e54aed8cb2 0x2aec00580708797 0x7ac0fc822f045a 0x2aee421812b0376) (w 0x210c11683cf12a9 0x8b44ed4aef8376 0x276e0dd843b084a 0x5ce47c81730fad))) (q (q (w 0x2a5414f4af1945e 0x2bce26085a0952b 0xd2a53ac57514e9 0xb1452a4af5804a) (w 0xdfc4b04af784e6 0xdfc3b2495d92ba 0x27bc5448a9d153e 0x15741a986308ecb)) (q (w 0x148c180857892c3 0x239e473862e8a47 0x2a2632c849d0c61 0x148a57cc16d088d) (w 0x19b2291c39d107e 0x148e29185410ffe 0x1ffe2a183530ae1 0x2bee2a0869f0cd9)))) (q (q (q (w 0x2bf652a81310be9 0x21fa57fc0a31195 0xec0324b0186fe 0x3c421b87649607) (w 0x2c1621784568ecb 0x1bdc1b5827f1372 0x8bc39b899707ce 0x29c04a820b14ce)) (q (w 0x223456289551142 0x6ec21a8433045a 0x2b1621a8ae09143 0xaca4f2c9e50a79) (w 0x29c4c4415182a2 0x1b9e37386028567 0xbb233cc16d0cf1 0x2544e842ed812e))) (q (q (w 0xb461db82d09313 0x261a4e8ca910c05 0xe4c2254987801a 0x112e07787e68727) (w 0x1a724e4c1151391 0x13dc17e469d8a0a 0x1dfe27c877e85fb 0x1a023e5c4fd0f95)) (q (w 0x8cc4c6468184a2 0x1e2627e8788931b 0x258a548c00915e1 0x12543a449638396) (w 0x27560df89d48e93 0xf2a3cac2530f29 0x13fc25543cb8422 0x1e1e12787868957))))) (q (q (q (q (w 0x28e2570c25302e9 0x94c0ee438f871e 0x26a626289a89473 0x7223fac73f0fe9) (w 0x12441c141c98e7e 0x2bb65178aec8707 0x342578c5051109 0x444c34b0781e2)) (q (w 0x293e2828a4e930f 0xe0a280c5010f0d 0x94457843839456 0x2b1407b87648f0f) (w 0x1d9607a816d1142 0xc32578c03b09d1 0x2c0453a430d8502 0x6942d08135130a))) (q (q (w 0x8bc1338231045a 0x26144cd8a1a9613 0x7c4103820111be 0x10d456481d51612) (w 0x8bc0b688a1158a 0x8063b286910eca 0x20e401e82f1088d 0x9ec15389b914aa)) (q (w 0x2aec3d7847d06d6 0x210c4d984a30dee 0x1d960dd822f0456 0x1d9457787f712a9) (w 0x22cc065822b045a 0x9840dd80f503d6 0x272456a837c8ecb 0x1fde54984e886fb)))) (q (q (q (w 0x1fdc2238af709d1 0x5140f680a3013a 0x262c117837d122e 0x8043b280f5124a) (w 0x10543bf437d82da 0x29ec2d0899b14ea 0x148a3bfca2f13ae 0x22f407b80f101ae)) (q (w 0x8041be852381ea 0x28c04e810486fb 0x19ac1c186588fef 0xc9c14288308707) (w 0x148a48bc7c90646 0xdf61be82010416 0x6c57887f70ea5 0x1d3c06880cf0fba))) (q (q (w 0x10923a9c37d0a47 0x276c52a80911072 0x22cc4d981bb0f56 0x2aec4cb8266924b) (w 0x5b43a989250946 0x8bc4c8437d86fa 0x1d4c4edc1bb124b 0x142454d437d86fa)) (q (w 0x259c081805d0076 0x35c19a89870d5a 0x7ac0dc81ed01ea 0x2b543fa4753814e) (w 0x7ac0f681b10ea6 0xdf41008261014e 0x8061be80a7019e 0x8040dd892503d5))))))) (q (q (q (q (q (q (w 0x806119837d014e 0xdf63228685094d 0x129e0b686771519 0xdf421d863f0882) (w 0xdf6322864708ea 0x18a4457864301ee 0x190410080f50df6 0x1d4e0b687650402)) (q (w 0x18a421b883d0c31 0x24578483d8112 0xce418787c9124b 0x10dc30c828f01aa) (w 0x18f4219883d0c52 0x22bc37d84350402 0x1d4c100862901ea 0x8cc0b687531142))) (q (q (w 0x1d4e4c0891a8df7 0x14e241ec43d0c45 0x265248dc5410986 0x19dc4af4a1b831a) (w 0x2b14320898b082a 0x18fc0b686470416 0x257e37d80f70402 0x262c4c086770fd5)) (q (w 0x5b4219843d0c82 0x257c07b82010416 0xe4a37dc2330df6 0x22843b247eb8092) (w 0x1bee11986fb02da 0x1f2a3b2c27508d1 0xdf432048a1882a 0xc1c4bc88bd0402)))) (q (q (q (w 0xdf610086fb0c86 0x3443ee804b0b1d 0x112c2c7495f95fe 0x8bc11689ea9317) (w 0x257c1be82011556 0x25da1bec6fb0402 0x26124afc4ad1026 0x4d24bbc22f045a)) (q (w 0x2b8a546c22f045a 0x47c55a80050016 0x1cfc251822d1552 0x82c13381670416) (w 0x8cc37d837d023f 0x2a4e17d839286fb 0x28924cbcaef132d 0x97c4cb4aa992f6))) (q (q (w 0x99a4cbc16d06fa 0xdf437d899713b6 0x1d4c320437d8466 0x1d4e0cc806a8df7) (w 0x7b411480cb0309 0x1d4c035812503d2 0x41a3a9c20706fa 0x209c4e949978372)) (q (w 0x257c4c148279336 0x1db4279495f895a 0x27ac53a899b0b42 0xc1c118822d045e) (w 0xdf4035843f145e 0x236c53d47538ea6 0x1db64eb899b0b42 0x236e517822d045e))))) (q (q (q (q (w 0x260e116822f1161 0x1dce2dd87730061 0x1d4c1be84390b7a 0x10fc46d47538462) (w 0x209c55748db8332 0x7c410389eb130a 0x236c3ef8267045e 0x1dfe3bf89ea904f)) (q (w 0x8bc0cc822d087e 0x1ac413820904ce 0x8261be87530462 0x260a413c95f159d) (w 0x1d4c1048aab0872 0x8b44aa420986fa 0x6ec03585910ea7 0x191c1a8863691b7))) (q (q (w 0x8241be88da92bf 0x10e4212885c86fb 0x10cc2c381bb0d5e 0x10d4104837d084b) (w 0x228431f420986fa 0x190431e86450c8e 0x2bac2db437d8402 0x16e42de85bf0b6a)) (q (w 0x1902450c18706fa 0xdf433bc0f70cee 0x1e4c323437d8402 0x236e51789c28f27) (w 0x99c11782070ed9 0x2284517837d0fbe 0x8bc3f0437d80d6 0x18ec0f681eb027e)))) (q (q (q (w 0x6b607b80a7035a 0x19a43b6c4c10cd9 0x8040d682088fbf 0x1bea0d6c2090d22) (w 0x6b413380f70cee 0x6b6100837d087a 0x190c32087930c89 0x6b40f882011592)) (q (w 0x161c3a941ad80d6 0x20e4081437d8376 0x26444d988431376 0x6ec3d5837d045e) (w 0x1ab20d6c209035a 0x6e44bf837d80b6 0xcd44c382b305d2 0x6c4092877e8cef))) (q (q (w 0x98411781eb03da 0x82434880a701e2 0x6ec3a946fb835a 0x6b421f85870df6) (w 0x1bee1008644835b 0x129a3a9c2010c8d 0x10ec31f844101ee 0x129e03581ad0402)) (q (w 0x129c3a9c7530b7d 0x16e41008640894f 0x6b60d68443094e 0x1a42253c31b06e1) (w 0x16f20d6c209035a 0x10dc0d646fb8df6 0x29c3a88ab88eff 0x18f4219863f0746)))))) (q (q (q (q (q (w 0x1d4417484f28ea3 0x80432184750efe 0x8240d68ac915a2 0x16bc23a89148ea3) (w 0x2b443a885670b76 0x1a440788753035a 0x6b421a86fb0412 0x82421281ac8413)) (q (w 0x6b421c81ad086a 0x22e442e41ad8466 0x26141a889ea8413 0xd4432044258b16) (w 0xf1237dc66b0c62 0xc3c14684630352 0x26ea0d4c3490696 0xe8c0d447518372))) (q (q (w 0x1d4e0de89ba8353 0x2a7c34484a90abd 0x2b24413835b0d0e 0x11b4196834c8953) (w 0xc7c0c881bd0142 0x1dfe17b83928d0f 0x254a3c9c44b1271 0x14742a288a183fe)) (q (w 0x7fc2a248b98dae 0x209e41389158dae 0x14aa4c2c80f06e5 0x264612885eb0d3e) (w 0x26442d281ff0f09 0x20fc2b547859492 0x9443b9499b8be2 0x1dce3c2844b1336)))) (q (q (q (w 0x3a4068804b0a55 0x29243b980d701ce 0x2a4451b477394be 0x266e45e8afb1582) (w 0x13b622584ed1549 0x17b20a1c143026d 0x22e24ddc5f1119a 0x1dcc018899b09da)) (q (w 0x14aa276c1ad117a 0x35c291499b81ce 0x8844a644ed89da 0x8ac0b28163087a) (w 0x4543dc45238012 0x1f740f380ef026e 0x148c0f3c1b9013a 0x6b427688bd0372))) (q (q (w 0x1ee603e89848a47 0x13b429180d70fb9 0x148e162837489db 0x26162f389bb0bd5) (w 0x15644ddc8cd0abd 0x26140ff855d0ac6 0x934077878493a7 0x1dcc3ee81cb01ae)) (q (w 0x7c425481ad0f9a 0x117a276c8bd09da 0x4a22fc4e9058a 0x22f422f89db8d3e) (w 0x15740ff84aa88bf 0x6b422f85eb1356 0x61222fc8bd0d42 0x57411581e50f26))))) (q (q (q (q (w 0x25fc3c9c05701aa 0x13b40d6845f0e9e 0x1d3c0868226946f 0x28dc22f81cb0f26) (w 0x26aa22fc1ad09da 0x15c25588230d3e 0x1d0404e81f101aa 0x13b445e86a108be)) (q (w 0x1c24075879888bf 0x1f7406b80d10957 0x26ec2b1479381ae 0x6bc0ff8aed0706) (w 0x8ac4c284a9058e 0x209c45e815d09d2 0x2a0a1c1c8bd0d42 0x6e4350822b02be))) (q (q (w 0x6b43c9845f0706 0x2734126438389da 0x1fbc41c81590b0e 0x1f643f4445f8896) (w 0x117c52f88b3013a 0xe0c45e81ad0f0a 0x1c6c0e9895488bf 0x13b63d581bb0b22)) (q (w 0x20e42c389cd12a9 0x1a543f447998376 0x1e6445c48238376 0x13b422f80310816) (w 0x111a205c383035a 0x1f7222fc2c7058a 0x3a436b482781de 0x208c04e87991312)))) (q (q (q (w 0x6b41c1840b0f26 0xacc0dc87728707 0xe0c0d68a4906b6 0x12a2205c3830cee) (w 0xb6426b44a993a6 0xeac22f8161123e 0x6e405087da85b3 0x135e16c8a2e8757)) (q (w 0x157c2a584c11035 0x12a41ad8a9f0d12 0x102e2058ac9035a 0x6ec27680a70fb5) (w 0x16e21c1c3830816 0x149c2b385bf09e2 0x20cc205c0ed1322 0x79c20544a9819e))) (q (q (w 0x80c2548a5f0e16 0x35c06741e7812a 0x79e04a81e70817 0x1a3a254c0950e39) (w 0x146428b86d508ea 0x2543a0871d0dae 0x1472278c1e70406 0x80c04a87410e3a)) (q (w 0xe0c0f384f10d13 0x12ac06941e7835a 0x24da069c0d7012a 0x4dc08980bd01da) (w 0xd3c10181eb03da 0x9442dc40bd812a 0x12a436444f18bd6 0x2f410187430cee)))))))) (q (q (q (q (q (q (q (w 0xe0c0d681e706a2 0x145c46686d4817b 0x1f6449141e78a32 0x2b2440d44a98e86) (w 0x23c25444d789ae 0x261426b81e68953 0xe0c25481ad017a 0xde422f837483cf)) (q (w 0x112c29d44d78732 0x135c07180eb0af2 0xe0c25481e70a3a 0x1c2a0f3c1ad130a) (w 0x10fc46d44d781e6 0x34a0f3c0bd03ce 0x2fc3ed40d38e16 0x11d405fc09b0692))) (q (q (w 0x206c2f885ed0bc2 0x231a347c351069e 0x12a416c86c90136 0x2b2434742d9945e) (w 0x2fc37d468f835a 0xb6434789ab0cd2 0xd3c05e8ac90706 0x17a205fc1e706a2)) (q (w 0xb662f885ed099e 0x183432d89b70f95 0x11d441082fd0b36 0xd641ab83b3094a) (w 0xd5e20a895685fb 0xd5c33143b38c5e 0x63c13c875486af 0x263c0f8825b0f76)))) (q (q (q (w 0x40413783af035e 0xc3c1ab845d08c2 0xbf41d9809b0692 0xd641a8834f03fa) (w 0x26c0d441019592 0x197c338895f0cce 0x6b421f82d90202 0x28ba080cac9069e)) (q (w 0x35c069418f887e 0x34e0d6818f0202 0x26c1a4842d0cc1 0x26ac33486fb087e) (w 0x2fc0c780d30cb2 0x2b2405e81e7069e 0x1abc52a40bd8706 0x2fe3cc87ab0212))) (q (q (w 0xe0c05e84ed0952 0x34e02b882a817b 0x248a080c379112d 0x297c0c7c1b90d2a) (w 0x13a20d4c0d50096 0x178445c89750db2 0x6a404480a7013a 0x6b42f385a50f0a)) (q (w 0x14ac0258a5e83cf 0x35c07387dd01a2 0x79e0d68a4903ce 0x26420fec9010bbd) (w 0x79c4bc80d701e6 0x2a520f3c1ad0b4a 0x7b4076805d0286 0xd2c17486910e32))))) (q (q (q (q (w 0x9e6254809b0d5a 0xd441ad85e10a96 0x79e0d681e7069e 0x6b427788291491) (w 0x79c12885b507ae 0xbf6079897885b3 0xbf429380eb08f1 0xb660f3825105b2)) (q (w 0x35c1abc509121d 0x1a4438c87170076 0x2924254809b0d5a 0x94416c835b0ff6) (w 0xdd20f3c1ad03ce 0xf441682d989b2 0xd6641c822b0b0e 0x6ec411809d14be))) (q (q (w 0x79e05e81ad03ce 0x27ca1c1c23b14d1 0x10640cd89dd12ea 0x79407f8185088a) (w 0x34411e82370476 0x1c7402d80890456 0x145a1d7c67702ba 0xece2a289150b3a)) (q (w 0x33c11e805701fd 0xecc04e841981aa 0x34c4ed43af875e 0x80c04a87410e3a) (w 0x1c7436443af875e 0x22f410180950e82 0xeba1d9c67706a2 0x8aa1d7c3b30f26)))) (q (q (q (w 0xebc0f343b382ba 0x6120f3c0bd035a 0x8f40f280ff0336 0x16c11580d10706) (w 0x193c04e851d02ba 0x9442dc86890832 0x2f40d681e70bd6 0x13a416281fc83cf)) (q (w 0xd660dd8358875f 0x29c20cc6d7075e 0x10b62a5835b013a 0x1b5c230c04b01a9) (w 0xd6c34f852b085a 0x10f4481442d8a96 0x240dc89010bbe 0x10b62a5835b085a))) (q (q (w 0x10b406e823d0ad5 0x1e24295442d8a96 0x26c047841888f3 0xd7c06380ba811f) (w 0xb1436e837506bf 0xe0c106802903fa 0x17742f286d7075e 0x12a434f852b011e)) (q (w 0xc2047c08f1046 0x3e404241fd88f2 0xe0c1068029125e 0xd2436b81fd0626) (w 0xd442f084a90136 0x179c2f2808f069e 0x23c06b8978811f 0x79c05e81ad085a)))))) (q (q (q (q (q (w 0x79c0188885011f 0x3e611e80fe8063 0x7f606a80cf0096 0x38c074823d0a85) (w 0x23e04780bd0062 0x111a1d7c96b1499 0xe41ba84db123e 0x106606a805d0076)) (q (w 0x212216ca5b0ca1 0x23a23cc20d0056 0xc601880d712f2 0x17ac0f388a50ab9) (w 0x2b62047c031035a 0x13a41638661098a 0x2404d83590cd2 0x208c20c80bc894b))) (q (q (w 0x133e26286608833 0x79c04784a50831 0x1572047c031017a 0x23c28e88a50952) (w 0xc40d685eb03ce 0x177c3c088408063 0x10664cd854a811f 0x129606b89790fce)) (q (w 0x1962254c9790a89 0x27a42f444ed8d2e 0x8ac0dd85ed087e 0x26c290459b82ba) (w 0x6140268af103da 0x9640f881870326 0x6ec00488a504ae 0xe0c092815d0456)))) (q (q (q (w 0x166c279843f085a 0x57411581bb1592 0xc40f380bd035a 0x9660508922809b) (w 0x1d4c34380b70101 0x2b1c0de831f0322 0x145c15d80a109e6 0xaee02681e70d2e)) (q (w 0x57c2cdc1b90455 0x1a1e3a782928c1b 0xeec491812513b1 0x1a26408882d00fa) (w 0x1a3e2f484c50bd9 0xd440dc87b910ad 0x2a0421689d9024a 0x8dc2c3823b0d12))) (q (q (w 0x139c0dc860d0456 0x1a24216469587ae 0x161c11d812513b2 0x1834491822b046e) (w 0x196a34bc0a10372 0x195c11d84c50d12 0x183411582370b0e 0x1a1c34b86950372)) (q (w 0x13401880bd0576 0xaee1c48372809b 0x132254c0e90951 0x13601881ad0f26) (w 0x133a0f3c1e709da 0x8ac0dd8669087e 0x1a2420344cf82ba 0x8ec11585870cc2))))) (q (q (q (q (w 0x14740dc860d046e 0xc405e81e7099e 0x62c53c4031809a 0x17bc33585bd009b) (w 0x189205ec031035a 0x25416288bd12ea 0x1c7431a84e90112 0x8ac0dd80090cee)) (q (w 0xc432e84f302ba 0x1fbc56441e7817a 0x2f40ae81e7080f 0x189402b896e83cf) (w 0x80c39380d5117a 0x133e33b8741013a 0x72c0ab8125001d 0x2843a8850f0fd2))) (q (q (w 0x133c27986a11592 0xc432981e70aca 0x2dc11340bd817a 0x7bc0408125039a) (w 0x6f418f87530322 0xd643cc40b78142 0x131416386648323 0x240c8866f09d2)) (q (w 0x6f644285bc8323 0x19cc33782370d11 0x161c33284c3098a 0x8ac0b281bd0c1a) (w 0x6442b284eb0372 0x19ac0d685ef017a 0x10f433241918062 0xb143da866f098a)))) (q (q (q (w 0xc6c262866e837b 0xf0447c83730cca 0x28ba0dec1bd0c4a 0xeac3068697016e) (w 0x2f40c881bd0aca 0x2de0d680310cd6 0x14fc3ee844b0ac9 0x35c07180eb0afa)) (q (w 0x6b401885ef016e 0x2de07689788063 0x2f62ef88610a55 0x17a20c8c7150d59) (w 0xde450841bd8866 0x17a41d18399039b 0x6b42f685e71592 0x17b423a80310866))) (q (q (w 0x22ec2f441e7835a 0xd2418784330bce 0xd6c2f0854b0136 0x11d40f3834f06a2) (w 0xc40d685ed0be2 0x73426841e79592 0x16fc2da83a308ea 0x10e412885bb0b6e)) (q (w 0x13cc0f38ac90062 0x240b941cd9592 0xc421981cc82e7 0x292413c87fa839b) (w 0x25d20f3c34f04a2 0x3542ef82798112 0x242748af1058a 0x1b5a23ac5e10bce))))))) (q (q (q (q (q (q (w 0xd7a267c9030372 0x7f41ba8143070a 0x1ab4053803b03da 0x133c004847505d2) (w 0x16aa0a1c5e50e9e 0x2bc416280d504f2 0x9442d6800909d2 0x240c0dc8a5e84f3)) (q (w 0x1c5c3b7852686bf 0x9e444186ad0352 0x50c12885b506be 0x41c48141438866) (w 0x7340a184f28353 0x50e0d680311592 0x10dc04282ab053d 0x2dc47883130696))) (q (q (w 0x29242f0809b0406 0xd6c4e1834f03ce 0xc40d6814306a2 0x2192042c0310872) (w 0x1c9c164414380fe 0xaac05d41cd8e3a 0x1e042ef41e7854e 0xa9e19080be84f3)) (q (w 0x24221afc08506e6 0xd7c04280bf0642 0x10cc1ac8902817f 0x2fc1afc0310376) (w 0x2160188439010a 0x2fe0428ad10061 0x240c23ac1b90d0d 0x156c262855e899f)))) (q (q (q (w 0x2a041a4809b09a3 0x4041a7835106b6 0x6b41b984330d1e 0x195a080c0850062) (w 0x2a02276c65b098a 0x1ab418784e710c6 0x1ab454044f3949a 0xb1427684f306a2)) (q (w 0xdd408084cf0076 0xc42198085017e 0xd6c23c84d089e7 0x13a41c1880f069e) (w 0x10b426784830de6 0xe041c480850e9e 0x404279836f017e 0xc421c80310866))) (q (q (w 0x161c1538876810b 0x161c042880706be 0xc421980310872 0x3ac0748520810b) (w 0x129404a87e7017f 0x12a436b410181ae 0x35c3ee80cf0202 0x14aa042c085035a)) (q (w 0x406538856b01c2 0x1012153c0a113ed 0x1ea446b435f87ae 0x129621e858688f3) (w 0x238a254c1b91205 0x2427444cf8f36 0x9d4138834689e7 0xc7401d871884e3))))) (q (q (q (q (w 0x29c4a780d506ea 0x7bc04a82268a1f 0x434081810714aa 0xb041ba45278222) (w 0x9343f98aa88c1b 0x6ec3ae87ef02b2 0xdca32ec43b0886 0x2c0c1ba4687863a)) (q (w 0xb1427946898886 0x1a5e05288ca8d2b 0x352357c7a10455 0x24c3be46d98b06) (w 0x1c66428825a8dbb 0x1b7e33a82710dbd 0x47408b821f0e7d 0x193c305828a8ea7))) (q (q (w 0x1d7610f84be8eab 0x2943b9c06101a9 0x1e1624a85d28efb 0xd2a3b5c76b0b81) (w 0x18723c4c01f0036 0xa7a3c9c6250922 0x29c356834b0f12 0x177c075852e853f)) (q (w 0x3ac29c47998c32 0xe6e022839a8f53 0x1ee62f480e90ab5 0x19921ccc0450731) (w 0x2944a047858f0a 0x1f2e24f89f48f77 0x1d823d4c7a90c7d 0x3942994761808a)))) (q (q (q (w 0x163a05fc0bf0aaa 0x6940bb40e581d2 0x1fee02288148fb3 0xf9c495480f893e) (w 0x195c24f85d2902b 0x1f4650287d09043 0xf1e25a83c708d1 0x208e32c849f0ba9)) (q (w 0x1f5610c87d502ed 0x18fa414c0490025 0x11454d47b98f72 0x140c28385ea9067) (w 0x2fc20c85e290af 0x218624f85ca8833 0x218e30c84ff0c49 0x14aa432c1a302ed))) (q (q (w 0xf9c5334885932a 0x13dc266489790ea 0x48c29444cd882a 0x1aac3d344f78a6e) (w 0x2186430863c9173 0x232e30c84f90c4d 0x254a466c44b0a89 0x3a420d48d783e2)) (q (w 0x236e31085c70aa2 0x7a2478c6190bbe 0x24060dd89cb0256 0x412484c18b151d) (w 0x11943e8491582ba 0x2454115492f909e 0xc9c195884e92af 0x196409185d4864f)))))) (q (q (q (q (q (w 0x2a2c520864692bf 0x20ae04b882a92df 0x26162bc80e30c81 0x19ba4c7c99d156d) (w 0x17624c8c4950936 0x26564c885d7091e 0xe7219cc0450671 0x1141ed439d808a)) (q (w 0xcf6022833c87b7 0xcea19fc045067d 0x114170433b808a 0xb8e02282e285c3) (w 0xb9216fc04505bd 0x11434f42e5808a 0x204e02288128d3f 0x1ca44ec0451139))) (q (q (w 0x1141654073808a 0x224602288908597 0x1d5a477c04511dd 0x1144a64757808a) (w 0x1e460228790929b 0x228a476c04511d9 0x11454e48a3808a 0x22de02288b69337)) (q (w 0x80240dc0451035 0x1145674201808a 0x20de02288369357 0x6b241fc045107d) (w 0x11404241ad808a 0xc60228030810b 0x19c2022c0450a21 0x132a288c4f90466)))) (q (q (q (w 0xe4c32d44cb87ce 0x86434d84ca936f 0x1a6e119811507ce 0xa2c13bc2770ec9) (w 0x1ba43f8847b084e 0x1d9618783388dd3 0x28e24ddc08b0679 0xc3c19f49c38246)) (q (w 0x276e21c858493a7 0x5600f80150569 0xe4a4f4c2b705c1 0x11044f34a11808e) (w 0x1b045014a3783aa 0x279414682e29473 0x25c079834b134e 0x280c1b28a370c46))) (q (q (w 0x16ec21a86691322 0x28e40ea89e70886 0x28e61bc839a851b 0x87a520c4430b09) (w 0x106c2f641cf839e 0x344146855f01ee 0x7544f384430b76 0x296c4f28a4094b7)) (q (w 0x28dc0ea89e709de 0xde434449e5808e 0x1a7c321468981a2 0x19c3448789069e) (w 0x34451b81d513ce 0x14428c40679406 0x344033853d0fce 0x190a033ca031292))))) (q (q (q (q (w 0x243c3114689921e 0x190c0338a5b946e 0x296e52d864280cf 0x188c17082b706e9) (w 0x269c52d8379146e 0x279451b806701ee 0x13bc20d8a4080cf 0x19c2f681d513ce)) (q (w 0x190a033c28d0abe 0x90c53549e581d2 0x14f42bd823f01f6 0x17b432180e701ba) (w 0x2644328806713ca 0x2acc146855f03aa 0x2902033c1d513ce 0x1ff41e940fb809a))) (q (q (w 0x2b2211fc3e1125a 0x2a41d442438886 0x80402685ec851b 0x190c03385d709c2) (w 0x1ff612281348753 0x2902496c4430e79 0x13bc32184e10402 0x264603385d70bda)) (q (w 0x12dc0e987fd0b61 0x264439e836107da 0x175c2f6820b0892 0x111446c47fd80ce) (w 0x16143078233134a 0x13bc32184e10402 0x19c2eb8875112a 0x138410085850886)))) (q (q (q (w 0x19c2eb84ef0c86 0x175c2f6889503a6 0x8042c2892d00ce 0x17b4277864309c2) (w 0x7b243ac0670bae 0x2644092873d014e 0x161410588750ffa 0x175c27085ed0402)) (q (w 0x90c277864300ce 0x13842f682010b0a 0x13bc32180670bae 0x21d621c86688ffb) (w 0x17b410085850ffa 0x19c2eb84ef09c2 0x24fc0c247fd8c86 0x29c39e489582ba))) (q (q (w 0x24b603385d70886 0x10e432883830391 0x7b4092844303d6 0x264603385d7125a) (w 0x264408181430f15 0x183c221873d025a 0x19c2eb892d03da 0x190c2778846925b)) (q (w 0x8442af81f10ffa 0x90c03385d7125a 0x3a404a855e8487 0x1ff432180670bae) (w 0xbdc2208622908f 0x211c32184e1073a 0x29c31988e90e7a 0x2acc03385d7012a))))))))) (q (q (q (q (q (q (q (q (w 0x19c2eb80a70e7a 0x1ab4177829e908f 0x7bc11d899e853f 0x2b2440a834b004a) (w 0x211c12186510e7a 0x9621a80670bae 0x2b24141829f0695 0x211c01284350e7a)) (q (w 0x253a012c0670bae 0x1a0214fc003102e 0x1e344b3853d03e2 0x90c2dd87fd09c2) (w 0xa5614a80670bae 0x1ab4306878d02dd 0xa7c14a80cf0a32 0x90c3fe8255086e))) (q (q (w 0xd9403385d7108e 0xd843078651110e 0x9639e80251592 0x920b7c0ef019d) (w 0xea42dd4025886a 0x9601286690486 0x12f4154887303d9 0x90e1b282110696)) (q (w 0x38c2af80b70af5 0x190c3fe802501d2 0x1462012c0670bae 0x1462033c0510096) (w 0x102c04680930896 0x3ac2af857b0a7a 0x17b205bc0e901c6 0x146205bc0b70462)))) (q (q (q (w 0x14f43f38093011a 0x15ec06e80e10abe 0x190c20580d7016e 0xa56206822a816f) (w 0x161214fc4330cd1 0x94440d42a9887e 0xcae195842285df 0x33a1d4c0f5019d)) (q (w 0x25fa205c0d50f3e 0x80c04a87430e3a 0x1ff602382e48f3f 0x5ca40dca930bd5) (w 0x27405186d71072 0x80c4b34847814e 0x14ac3b783530a96 0x6e4083871500a2))) (q (q (w 0x1a643ed48e98bba 0x1ece1a887b28d33 0xb8a3edc3550679 0x2142f7492d85f6) (w 0x4b40dc8102929f 0x178a081c1ed03d6 0x1114207497f810a 0x1ec004822b02be)) (q (w 0x179a4c8c09d0c06 0x180c22186e712ea 0x279622289168dcf 0x180c4c883350dc2) (w 0x296e2228602946f 0x13bc2218279067d 0xc3c0448603066a 0x1b9a52dca5b0f92))))) (q (q (q (q (w 0x11ec1c647b38f66 0x11942f787cf06e6 0x1b9c3d9880706a2 0x3b405885e30b22) (w 0x5742c1822b0406 0x22419a8a3714b6 0x180c21f80750c06 0x93406283748dcf)) (q (w 0xcd4578435986b2 0x28c3f789910dae 0xcd434a47b38dce 0x28c3f789910dae) (w 0x10041b94a378dce 0xd3c4068a5b8f36 0x28dc13c833d066a 0x2644044833509de))) (q (q (w 0x17ba19ec6e70fde 0x139419e897f92fe 0x178a19ec6e70146 0x8fc2f783550722) (w 0x10d422085eb0bbe 0x2542a58335067a 0x79442387ef075a 0x1ecc06880d70456)) (q (w 0xe4219ec6e70146 0x26c42f14a3786a6 0x34406b80950a96 0x21bc1c1856b0be2) (w 0x1b5c3d985e5067a 0xcf64c886e70146 0x15ae2c389cd06b1 0xcd43d9c45909e5)))) (q (q (q (w 0x264436b833d007a 0x1124d8c6e70146 0xe0c2f1890114c2 0x3143f9865d08d6) (w 0x17b40dd856b06ea 0x56406880d71362 0xcf40ae8039007a 0x1b9c05188470dae)) (q (w 0xcf627285e51322 0x4ac4b181650e45 0x19763f487ef025e 0xb74373c43b122d) (w 0x4ac491871515e2 0x17944e081cb0ebe 0xcf406a865d066a 0xc03086e6908f))) (q (q (w 0x2bc408346e78002 0x24060b2822b0372 0x177432e88470dce 0x197619e80d5066a) (w 0x1b9e29584331035 0x1840288715122e 0x177448080010006 0xcf406a8047066a)) (q (w 0x178a40dc65d0bce 0x33c06b822b11d2 0x211e000833d01aa 0x211c474c22903dd) (w 0x211e19e80d5003a 0x7aa4c8caf10dad 0x1d7c4bf89b1841e 0x211c4c881b912c6)))))) (q (q (q (q (q (w 0x35419a84e51036 0x1a6240dc65d067a 0x6ec3f487ef02fa 0xcf406a865d1036) (w 0x197418886028cbb 0x1f22188c33d01aa 0xc4403f8699887e 0x1c9c06a805b0d9a)) (q (w 0xc4619e865d0c06 0x1d219ec12b047d 0x27c36b465d8d22 0x44c09c481b814a) (w 0x167209cc9371272 0x25c2a585ef0ed6 0x10e42f584430bce 0x178405385e30c06))) (q (q (w 0x100c386459d8622 0x17841a08372908f 0x28d449749398622 0x31411c82651272) (w 0x11142ce88470272 0x1b840e284430872 0x32c05282e90bca 0x17743dd815d0cba)) (q (w 0xc442f080a70c06 0x110c3c188c0838b 0x180c0e280d50e4e 0x3522cec3110bc2) (w 0x7142ce81bf0d9a 0x139451c83748b3b 0x259c3ba803b01ae 0xbe433b82dd0bba)))) (q (q (q (w 0x64406a878d0a56 0xba43a8865d038a 0x178c2ce83110bc2 0xacc35786028323) (w 0x64618885e10322 0x71627084df08b9 0xc463af850713d5 0x215c32085050bc5)) (q (w 0xc42282c43708bb 0x167608e81170236 0x19762fe85070bb9 0x1b4c11b823b0621) (w 0x20340b289d88d9b 0x1b32393c4b90396 0x141c2f3477587ce 0x141c2f447838c7a))) (q (q (w 0x141c2f648478c7e 0xe8c0e248578c86 0x177c2838618838b 0xf427945078a0a) (w 0x135441a492f82c6 0x136c41a44d588f6 0x1b4c282845d0866 0x24e43b284689273)) (q (w 0x141436984e109aa 0x2234219873b069e 0x10d43c18a63051e 0x1b3226ac50708ba) (w 0x20d2366c73b0dca 0x1b4c366847b09b2 0x1174219873b0a0a 0xac41b084d508ae))))) (q (q (q (q (w 0x117439d827f0502 0x1bcc30687a689ab 0x10e4219865d0b3a 0xe8c3ac86d308ba) (w 0x121423d828b10ae 0x1b4c27084df08e6 0x1e0c32e859d0e76 0x11742198847086a)) (q (w 0x1154366448589aa 0x1dd422b46cd88ba 0xa2a372c45d0e76 0x1b3437284270656) (w 0x167436984d5090a 0xc12242c45d0cba 0x121433e845d0846 0x22ea211c59d0cba))) (q (q (w 0x1374423830f08e6 0x138426f843306e2 0x215c18482d7059e 0x1174282830d0dd2) (w 0x1e0c167c73b0da6 0x19f422e8423086a 0x1214156859d0cba 0x152c04585c085af)) (q (w 0xc36428876a8613 0xdc643388d90969 0xb5c24381cb097d 0x2401e88928847) (w 0x121421987c8890b 0xddc11d8311102a 0xf9439985050846 0x19742ce83730de6)))) (q (q (q (w 0x1174187873b05ae 0x10cc22e44878da6 0x121440a831089ab 0x1bcc1f287330476) (w 0x1b4c16b865d0b3a 0xf94211873b06e6 0xb2432e859d0de6 0x1cec1b9838509aa)) (q (w 0xddc28286d308ba 0x1e0c23981c489ab 0x215c4238435096a 0x107439d82d70e66) (w 0xefc53141c58da6 0x1e0c18988570746 0xf941ee828b0cfe 0x107442381c507aa))) (q (q (w 0x121c22e84e1084e 0x1b4c32e859d0e76 0x22ec42341c589aa 0x244c219885708e6) (w 0x21b4379867f0f06 0x138426f83e507ba 0x1b4c32e859d0e76 0x1e0c1678456877f)) (q (w 0xe14215843502ce 0x87a167c6d304fe 0xd2c25e8033014e 0x115c21982a5106a) (w 0xb5c399850502ce 0x21b414081130846 0x197439d86d3059e 0x23d43d342a58b3a))))))) (q (q (q (q (q (q (w 0x121421984390906 0xa941ba8311102a 0x108c16b873309ba 0x117424384d5077e) (w 0x23ec39d86d3038a 0x1b4c26a81c5077e 0x1cec243845d05ae 0x12744fa41c58a0e)) (q (w 0xb3e0e289f4854b 0x85c2a980dd0c51 0x135c36442d78ae2 0x1782188c7670896) (w 0xc442a9434b943e 0xb5a188c62901d2 0x162c0d182670462 0xb5e06b822f045a))) (q (q (w 0xc442b8434b8696 0xb5e16b85e10696 0x178407082310ae1 0xb5c314853101d6) (w 0xc464a985e085af 0x174a041c0830191 0x18da064c62f0942 0x6aa1a5c4150476)) (q (w 0x154a0d5c1150232 0x22b436c43bf8836 0x1fc431b43dd82c6 0x293c3db83790826) (w 0x32430b82f7121e 0x10d421d86310882 0x280c3528a7305ae 0xe6a20ec6290b92)))) (q (q (q (w 0x8dc2c544238602 0xd2e20a834b0c6e 0xf541f08735089a 0x13bc20e8a40884f) (w 0x85423f441d94e6 0x185c42a8628842b 0x10d43188441082a 0x138410c89e30de2)) (q (w 0x1724501841d0bc2 0x215220eca730d4a 0x10d431886290696 0x29cc220861709c2) (w 0x8bc2c5434b883a 0x109c1a5441d845a 0x127c3528a7309c2 0xd2e5398a170b92))) (q (q (w 0x2444213c96b0c51 0x14c410c817701fa 0x62c0c686170bc2 0x161421a86310882) (w 0x61c27784e105ae 0x29cc35283e10696 0x12f207eca730886 0x4120c6c4b5039e)) (q (w 0x110c53941cf8642 0x62c20e85e08857 0x10ac2c280fd0696 0x3f65398a2309de) (w 0x18dc1a5c4c313e9 0x8dc0e289210857 0x233c1d3862f045a 0x8ec215444d81fa))))) (q (q (q (q (w 0x8bc0e2862f0b16 0x130c1f7442b8226 0x8cc25b863708e6 0x1342f0445d8432) (w 0x162c1f0845d038a 0x16b421d862f0856 0x3f416b844310a6 0x3f44fa442b889a)) (q (w 0x10ac31a84fd089b 0x14c222ec62f0986 0x3dc31485530f22 0x1174490807501ea) (w 0x8cc21586350c6e 0x110c4a985ac88bb 0x117437785e105ae 0xefa215c43b0856))) (q (q (w 0x3cc06843bf85ae 0x1b2451c852288bb 0x12430b80d50126 0x22a422e85310602) (w 0x16b42e482d7077e 0x18da1dfc503008e 0xe6c1bf845d8466 0x15c407b85310602)) (q (w 0x140c16b8b0701a2 0x121e0d1841c88ff 0x11c1df847f0bc1 0x11fe54089f4877f) (w 0x18a2243c48704cd 0x62c3ca43bf877e 0x13562d685c90bc2 0xefc26a80f7090d)))) (q (q (q (w 0x172409183bf0fda 0x11fa1dfc5ad10a6 0x214c07e85030876 0x18a41df862d0856) (w 0x121e16b8952877f 0x16b226ac07f0381 0x121e1df81f1090e 0x121e24382330bc1)) (q (w 0x17240ed8089019d 0x9840f8885301fa 0x204c3194505877e 0x1414091862d0856) (w 0x98420e81770c6a 0x16b442985c904be 0xc442438637077e 0xb5c2d683bf03e2))) (q (q (w 0xb5c1a7842682ef 0xc4621f817684bf 0x5de0bb825f1441 0x8cc31b8a0f0c51) (w 0x113212fc3110c5e 0xefe12f8921038a 0x7c437781770e19 0x18dc12b825f038a)) (q (w 0xb5c1df84c31502 0x97c2f08921038a 0xb4c471417787e2 0x18ba12fc47b0fe2) (w 0x28540bbc1770622 0x25f42d887ac8623 0x10760fb8818877f 0x18c407e843308fd)))))) (q (q (q (q (q (w 0xc46188885302ee 0x1174213c4f90c51 0x1bba188c311038a 0x5dc31881f114fa) (w 0x162c12b82330622 0x18c416b888d07e6 0x24840e2831102ee 0xc4611d82330bc2)) (q (w 0x10e431788530695 0x18dc21380fd0866 0x3f60bb86310622 0x5de0db888d150d) (w 0xc4618e831b0381 0xc21a5c4f9107d 0x8ec53d44278886 0x7aa215c125046e))) (q (q (w 0x193c4cf8a7b0396 0x2b744fa444d824a 0x240406a445d8fbe 0x7143f7845d0cee) (w 0x182c226822f02ca 0x10ae215812f025a 0x614226c92312e1 0x10ac53d816702ca)) (q (w 0x51a22ec1cb0e3a 0x23a438e842b089a 0x182c081842b08ba 0x1ce40d6442b8e3a) (w 0x28c1d9851c889b 0x10ac0f0842b013a 0x28c213864088bb 0x1136215844d038a)))) (q (q (q (w 0x11fe05080a90a39 0x70e0e182290309 0x1174215860b1401 0x1fd40e98968890f) (w 0x117432781250706 0x57422187ef089a 0x296c25b4505890e 0x6c40b38a7b0296)) (q (w 0x1fbc28281e9030a 0x117421580a700b6 0x121c0ae8009089a 0x113618d89e68857) (w 0xdca22ec8c110f9 0x11c3ca44878b32 0x4ac116800a8a0b 0x26ea283c63b0f62))) (q (q (w 0x125c012457186aa 0x16c61a883988b3b 0x18ca2e4c2ef0cd1 0x120c3e4465d936e) (w 0xd441c846cd8012 0x1f403c80ba8da7 0xd9c10e86bb0646 0xfa4140827f0056)) (q (w 0x1e607483908057 0xe4205dc4df0099 0x1c2c2b146bb869e 0x191c2bf80d701ba) (w 0xdd43b483768dcb 0xa04158848a8dd3 0x6c40dd89c707da 0x122e4c68a6687db))))) (q (q (q (q (w 0x12e2377ca3f148d 0xc964d28323064a 0xcea39ac3530a41 0x157a39dc399137e) (w 0x923acc5630982 0x28c23a47698932 0x1da63b489f488eb 0x191a3b5c2510321)) (q (w 0x24040684775954e 0x404a800d01fe 0x11d421c848b014e 0x1cfc4e383e70fc2) (w 0x7840dd81b1077e 0x10c229806e877f 0x2540a881a10096 0x10e0d887e10002))) (q (q (w 0xefa229c76b13e9 0xf9c3f082390086 0x1cfc0d881bb138e 0xdca021c47503c2) (w 0x1e6c119823d0fe6 0xe0c08983e7096e 0x6ec39f80a70086 0x10e23a81e10372)) (q (w 0x19021dfc1c508a5 0x70c223445392c2 0x6c40dc811f0196 0xcf4021800d03ca) (w 0xeb423a800115a6 0x3611980a70376 0x52c0cd80f9138d 0x17b417785ba8387)))) (q (q (q (w 0x3a4573433d8cd2 0x78439f800c8917 0x6ec053869502e6 0x1bbc1b9400d88ea) (w 0x117c11f8383064a 0x7840d881b90e7e 0x254021800103ca 0x1a542798173075a)) (q (w 0x10e23a81bb014e 0x22540b381c30fc1 0x344006873f0086 0x6ec053809515e2) (w 0x11d40f081b10372 0x19b40c585f0801b 0x8844c086408087 0x47e119811e8387))) (q (q (w 0x156c2b1818b1331 0xf9c4e3423f8aba 0x27040e44325841e 0x1f84107832503da) (w 0xc9600681b10376 0x128c10581f914ad 0x11d611988ca88bf 0x2762279c20f14c9)) (q (w 0xdca377c1410396 0x8cc0c84783871a 0x2a8c1cd47df849e 0x3c406b84e50fbe) (w 0x1d430c80f70442 0x10e4127819103aa 0x10dc0354221888a 0x93c0c882530fbf)))))))) (q (q (q (q (q (q (q (w 0x88411982530b56 0x41a110c24f0322 0x1ab43a881fd00c2 0x64444182e90566) (w 0x1a54461840a83fb 0x7f611985a903fa 0x6e44d880850b79 0x270406a80610f46)) (q (w 0x13940fe8203012a 0x8ec458823d0b66 0x7f62d785ab046e 0xd6601e835901a1) (w 0x10f422087a7115a 0x1fbc0b281bb046e 0x7f60fe85ab0466 0x29c205c4590d29))) (q (q (w 0x15aa34ac5a31186 0x20e40b2803d0882 0x34434a85bb0fde 0x168c04e88c30f46) (w 0x21409589228ad7 0x3c52e89b10b7a 0x6e44b1822b02ca 0x15ac06a80610f46)) (q (w 0x1f7c2d185b309ca 0x8842d185ab03fa 0x148c33e82f083fb 0x12f43f782a1007a) (w 0x141c4f58145138e 0x7e4119822f045a 0x6b42fe820b0946 0x32c30c858f09ca)))) (q (q (q (w 0x29c00681e9023e 0x6b410580a3013a 0x6e434640cb89ca 0x32c06a81eb12ce) (w 0x80427281ad0416 0x15a2065c76b09ca 0x172c07885079426 0x15ac21b87f88ad7)) (q (w 0x1dac03a82330bb6 0x8842e3843d0ba6 0x2562065c1fd0196 0x32a110c0cb0442) (w 0x248c2c4456b888a 0x32c06a805f0306 0x3520c1c56b0442 0x32c0b681830e2e))) (q (q (w 0x3421386188307 0x57427284390456 0x60c051809d0b12 0x32e2b580cb0442) (w 0x267a0c1c3430541 0x7b40f5822f024a 0xa8623983ee8443 0x21ca1a1c49d0e75)) (q (w 0x286410a87370562 0x12cc0d641b38366 0x7a415087ae842b 0x1cfc220822f064a) (w 0x130c32082150416 0x804323843d0c7e 0x80430c896f0b0a 0x8cc4b780cb0b0a))))) (q (q (q (q (w 0x49409689a28543 0x8bc192812d83d2 0x854105873f0542 0x3409642a18466) (w 0x82c39f822f0442 0x88600681ec825b 0xd0a158c20b0e6e 0xd0430b861908ea)) (q (w 0x223421a88110c3a 0x22408f80d7086e 0x1cfc119832503d6 0x8bc15886f7069e) (w 0x268a1a1c20b0542 0x8bc4da8343131a 0xa84105873f0562 0x6b421b88628687))) (q (q (w 0x13ea0d6c2a10686 0x189c26182391546 0x1864219861f0476 0x11cc0d684370bbe) (w 0xa860dd888d08d6 0x185c40a83411361 0xd0e30e849d0f26 0xd04488873b0c2d)) (q (w 0x7ac1f388150112 0x95c45281f10c4a 0x27741a181c50196 0x223440881770542) (w 0x3a405681bb086a 0x10dc30c81ad0bbe 0x83404a81ea815b 0xa844ee80ad0aa2)))) (q (q (q (w 0x2b60dd843702ee 0x166a150c03d0089 0x2674388434382ca 0x1fbc0b286ef07df) (w 0x5060e581410376 0x41408482751021 0xd0c503881088eb 0x13ee004859b00fa)) (q (w 0x6ec0f5814103dd 0x28b227dc4fb0283 0x6b408c823b0472 0x25ec09b456b8376) (w 0x74c51282770e36 0xe41ac4277822a 0x22fc34f43598fde 0x18643cc86210a5e))) (q (q (w 0x11d422583590882 0x13ec0d6824d0fde 0x25405380ad0ad6 0x6ec0a080a304ee) (w 0x36c45086248a5f 0x27742b7855109e6 0x11042c286210bbe 0x15ac0d680cb0886)) (q (w 0x28c13b8095015a 0x14bc11e81bb0282 0x1fbc1ac8474815b 0x6b40518277015a) (w 0x5042b584fb0376 0x36c4bc855a815b 0x2ec347435981ae 0xf4460890289e7)))))) (q (q (q (q (q (w 0xdcc1ba848311aa 0xb2401e88d489f7 0xf9447f452f8d9a 0x157c033882a87cb) (w 0x27841cd835b159a 0x19bc32180b709be 0x14bc1bb86a307ca 0xde41c286f30702)) (q (w 0x198c307842d09f6 0x10e421b86cd145e 0xff441b864287cb 0x11c3c6853d144e) (w 0x21432143fd8d5a 0x19bc1fe89170002 0x13ac2c2866309be 0x10dc3668a4d086a))) (q (q (w 0xf94119868f0872 0x259c28743fd945e 0x10041b986a30d5a 0x2054107832b096e) (w 0x8ec09a83fd07ce 0x10e451783e5046e 0x4d2195c437086a 0x11142c241358476)) (q (w 0x245c1a2844687cb 0x28c06a806100be 0x7021a2c0030002 0x448181630232) (w 0x1e844f243fd8006 0xa041a288d507fa 0x4195842d145e 0x28a434743458006)))) (q (q (q (w 0x137c435866f0466 0x1bcc05b832b09d6 0x183c517842d068a 0x1b6c48b44fb8bae) (w 0x1bcc001800109f6 0x183c517842d068a 0xc1fe88d489f7 0x28bc11984f287fb)) (q (w 0x13ce05b832b0cd2 0x2352297c4eb0b0a 0x14bc27d80030f42 0x1bcc169848889f7) (w 0x4d2169c60f050a 0x40c0d882d3041e 0xd1400080a90fca 0x13ec3078a2f085a))) (q (q (w 0x11140018001122e 0xdcc18984ce826b 0x1bcc001832b0516 0x183c517842d068a) (w 0x8043214135826a 0x4d42c284fb09be 0x2ec33442d389d6 0x4d42c280b70656)) (q (w 0x2ee169868f09d6 0x2dc33483790d11 0x342ca88e2826b 0xdd401d814703da) (w 0x293409a83730c1a 0xe0c1158125088a 0x10b451786e102ba 0x13ac27985850656))))) (q (q (q (q (w 0x8ac0c082b8826b 0x1fc27584f30b0a 0x2ec09a851906e6 0x11144878a4c8177) (w 0x161405b832b0cd2 0x190c1bc84eb09e6 0xe4c27640bb8176 0x51e11081e8826b)) (q (w 0x1e6a110c0090951 0x29541b9860d110e 0x12f425b84010442 0x51c09289b5028a) (w 0x275c303842d041e 0x8dc05d84c50476 0x3ec33042d3945e 0x137c31f8085086a))) (q (q (w 0x4169866509d6 0x131411e857706b2 0x28bc119868f0176 0xcae44784d081f7) (w 0x15dc11983590d1d 0x2ec2628a2f047a 0x2643a1810c868b 0x275c106860701f6)) (q (w 0x8dc05d84c50476 0x13ac1a2832b145e 0x199451782330d1e 0x26605d84c505a6) (w 0x13ac26f81f510f1 0x8f42bb82330d1e 0x131404c85d3145e 0x12140d440fb8176)))) (q (q (q (w 0xff41b983750906 0xcae071863e85a7 0x13ac33281f71032 0x8f42bb82330d1e) (w 0x131404c85d3145e 0x11141d743458176 0x38c26f84390cc2 0x8cc347823d0aee)) (q (w 0xd6651780bb098a 0x12dc1d7c40105a5 0x8741f386070132 0x28bc11b823b13ae) (w 0x2ec26280fb0ab6 0x19821a2c359068a 0xd642c28345009a 0x1a3c27584df01c6))) (q (q (w 0x28bc11e85770466 0x131431f80bb098a 0x137c514404d8176 0x22a4049810c868b) (w 0xf6409a435981aa 0x28bc11b823b13ae 0x2ec26280fb0ab6 0x2a04526804d069e)) (q (w 0x2a0417c83510cca 0x1f2429c831d0c7e 0x18c02b856d149a 0x1b841ac804700be) (w 0x8dc11d89d70c0e 0x3ec2ad8099145e 0x4d602680bb098a 0x174a195c32b0aed))))))) (q (q (q (q (w 0xcac2758099068a 0x131411e82330d1e 0xb4a195ca2f0176 0x8dc04c81350de6) (w 0x10b405d84c50c0e 0xebc25f42d3945e 0x199410e82d307d2 0x4d404c86070656)) (q (w 0x3ec2ad804d069e 0x131411b823b13ae 0x352026ca2f0176 0x51a04cc05f0146) (w 0x9da05dc129041e 0x3ee02681cb1366 0xdd409ac0c501a1 0x21e42bb421d849a))) (q (q (w 0x8342ad821d047a 0x137c095884303e2 0x1340b289d709d6 0x87213bc5e9007a) (w 0x161c235837509b2 0x22b407d804d04ee 0x3ee3d3803d02ca 0x137c07d82010c7d)) (q (w 0x1343f784eb0b0a 0x1fbc0ae87f681f7 0x181c02680fb0282 0x166c1a1816281f7) (w 0x20442c38109025e 0x2762097c04d00e2 0xf3c23589cd0776 0x1340b288430256)))) (w 0x4ef 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(6,136901480046743),(7,1026919682631073939),(9,657604719695413264),(10,8560262142083443318919),(12,126455515504777),(18,16241320050),(19,9187577560622870315190),(21,616567287988871729611703394457),(22,4706014259679983407852216439144582),(24,74962256289190918019350625),(25,8412683683694915371161),(33,9298239982621621100591),(34,909797499983298592),(38,16242262139),(39,4722659250933439135761),(41,6494042137350181625991),(51,1089951383904444530),(53,1135039060446134318),(56,116009685147786),(57,102158585702496302587871302),(58,12215124031),(60,4169401058206027358233),(65,8117288054694513631372),(66,74961887142613322904313953),(71,38219645824560841782241852097319927830),(72,8966153548904489402536),(76,12282355847),(86,16308953166),(89,14564139161),(91,16241279009),(93,136901479964807),(94,510089329938044392780948045871),(95,83572547919905),(99,14832279698),(100,1053959972763656298),(101,639039),(105,96217536315537),(114,5387070839943407607833),(124,1139516269646774416),(125,1053942930065023082),(126,14362787926),(128,864776900026572833),(129,7158165463547801419914),(130,873792345753075846),(131,873796743799586950),(132,124804368777350),(133,14499591230488700059682),(134,873791246241448070),(135,873793445264703622),(136,873797843311214726),(143,136902151168160),(150,136902151168175),(151,70728912707970944577093755),(153,100067437764751),(154,14832345230),(155,1035923583082487942),(156,5111642644108036047927687804731526),(157,1035927981531652230),(160,16308953238),(161,116010826260627),(163,136901547188390),(164,819750799357239312),(167,131957033476281),(168,128103306305670),(177,1053937981860438154),(180,1035927976296177703),(183,10537320593),(185,133056679297163),(187,16309428405),(189,819754099772031030),(193,1035947224662728838),(198,75264192533143952200892568),(199,8486326528305781694598),(200,12885426239),(202,1035933479626129471),(206,7121262966551994310710),(207,8412584591307564245127),(208,8892357563211104788625),(212,76473192040645786390839430),(213,1080969475833340078),(214,12953509966),(217,75264598469620856327168181),(222,132504036917312),(224,1089971177462849682),(225,131955220938833),(226,1572993),(227,15369650290),(228,623997044361407791257462661287),(230,1053954476615262358),(231,8966067986008321900678),(241,616564265785070719723181252782),(243,7416487435122425118868),(249,873781350636798086),(252,15369437304),(254,95662746624046),(256,869295341987176495),(257,12416393279),(260,8486331036855090684078),(266,138555109679287),(270,9298068845839540125838),(272,1139539360867532947),(273,1116998273120780440),(274,1049465171377447046),(287,5111761502066846763538804598235160),(289,75264487744112170787610774),(300,118209782268051),(303,9335174031211019190492),(306,7084369478404239851583),(312,14497276099),(315,70730683671980809230049403),(316,8486466157489234174016),(321,9298280542513911234761),(326,972895730905047175),(328,1094493471136932041),(329,106662426919046),(330,15772246194),(331,1040450275608486035),(334,963883583378350214),(335,133056678477936),(336,6309412543932125610016),(337,891353100413998297987756130342),(338,576527829425643582),(339,1094500068206502035),(340,15771090990),(344,136902151168166),(345,118209782366271),(348,14161174670),(349,16980263069),(356,1053955576194228362),(357,51132592922694),(358,130305953980587),(359,105561304514622),(360,16309362903),(363,14362001441),(364,16980549834),(367,43985767317574),(368,43985767317518),(369,43985767284750),(370,43435675926542),(372,14429921343),(373,7933036814230610911367),(374,118207634554904),(375,549504033309073455),(382,12282175633),(383,1121529913046376658),(385,100615448510550),(386,8892357580805304238225),(387,136355683942519),(388,7084369463005371957271),(389,131955422773392),(390,1116998272919207993),(392,968389930576674995),(401,1089988771796639890),(402,9298280534813437223084),(403,69521389057112788866498754),(409,783706608773414958),(412,531473140380483654),(413,531473140380483606),(414,73148867388627239809499250),(415,531472590289027094),(421,563003285641101341),(422,9150553451042148909206),(427,909789253646016544),(431,4464621029225755320337),(435,9187505488733100589209),(440,616567892931419408538531381442),(446,118209782341771),(449,139103523111051),(453,13892821137),(455,614090799757528876717321748497),(456,508960090113040416),(457,463918595744325646),(458,128107534688406),(459,4538408002222931247184),(460,576514084792107040),(461,576514084792041504),(462,576514084523606048),(463,1139547611231699127),(466,1121529913046393045),(468,12953264278),(469,8486470648443270488198),(470,16242262243),(472,1089998668676251814),(473,11946811531),(478,8486470663288824971407),(479,105561304514607),(480,995357646566055968),(481,1139547611231772898),(483,75264635376620353927921863),(485,1121523315238166681),(486,1040456872678277270),(488,1040449725516800150),(493,508960090112598033),(494,70730056473670155645575320),(497,128654538793103),(498,13892042798),(501,1117024664621465800),(502,623997044287575753677516202152),(503,8966149043105503215784),(505,139104530219189),(511,4665404854681074819274392650301462),(512,16443654365),(513,76473745663674070997852354),(514,508963937799643153),(515,1117019163707392119),(517,117661636845683),(519,1053955572636999818),(524,105563317993505),(525,4169256924873861890073),(526,544971293200932896),(527,824256049930616982),(529,4722875442960026304529),(530,9150548929847785488473),(531,74962256077517337486426209),(532,133605092352139),(533,131953677688944),(535,1135037413930401964),(536,9298217483318403915915),(549,10537279627),(550,1035946125956661367),(553,1080981568514555993),(558,1090000314654933131),(559,9187347844052834156712),(560,10067517579),(567,128656686186643),(570,8965941872572694085766),(572,594267138096255234921281863712),(575,8855405529915917942896),(576,1139544311555875029),(577,128657021845651),(579,16645005522),(581,62265288029311899844223009),(582,1135043461982617780),(594,15436898511),(595,133605428486346),(597,7084337934513203847201),(601,16913465473),(611,11745304711),(613,1121528812863496361),(614,4612235521361185693788),(618,1089987120515678387),(619,10268860561),(625,873797845257437327),(628,133055269912722),(632,1080969475363045439),(635,8486322008206566809616),(640,544971292731113504),(642,644071375254192175),(643,55011880739628707838959670),(644,1654877),(645,16309108883),(646,11745362059),(647,8486493184035741163654),(648,1089977221353717857),(649,35666890743346460969328665),(650,3187027),(651,1035908187906162790),(652,1089951383434608754),(654,1080944184179867760),(655,702641815480746012),(657,14765645963),(658,14161363091),(659,74960559017599351705911430),(662,544971292731129894),(674,684627416971264024),(679,864791193677455376),(690,1116972981198831736),(694,1053922586415644778),(696,4464643538427195088921),(704,9187564044322335940742),(705,963870386017198219),(706,11677450286),(707,15705358563),(708,927821796849270862),(709,963869287847886934),(710,100614844530774),(711,80273610948704),(712,1859759),(713,508960089509019662),(716,16645005533),(717,12282314899),(718,16241320039),(719,436896997308817433),(720,1135006073687965820),(728,4722911471757045719072),(740,73148867073344479030681647),(762,873799495061913738),(769,105565331505215),(774,14765629579),(796,579420623554679150829785849998),(814,73148498552791969252892686),(826,133605160050886),(827,118209782341695),(828,1080969473349263407),(829,508960089509019718),(830,1026942225639678146),(831,76473745663681218561597640),(832,4722659247634904252433),(833,4353895526037841174575),(834,1117019159009239136),(835,14765711507),(837,1117012018828288152),(838,657604169670852686),(840,14429905056),(841,8855473062466563088465),(843,118208238592135),(844,115462546776202),(845,1121529364297031849),(846,4169256928722756689952),(848,136354878636151),(850,136353804632183),(851,136354878374007),(852,594269251760900024081905549337),(853,1094481374092542086),(854,14429905038),(855,14429864111),(856,4169256928722152669222),(857,109962371203209),(858,118211527385238),(859,133605831139506),(860,4353868498392762753046),(861,977343248056573984),(862,10537107520),(863,106115288473724),(864,14429716633),(865,770149624362426382),(866,87971198582838),(867,13892968608),(868,963850593868234838),(869,14430036103),(870,128656686301331),(871,1085473625417785504),(872,10537107552),(873,4464621025927757422624),(874,1134987379708313724),(875,864771402066083904),(876,963870386017124491),(878,113810192146567),(879,73450766964290252902662348),(880,133053122207883),(881,13892845713),(882,1134992877870350369),(883,581889852216596443227002241038),(884,138552156962972),(885,963875885588340800),(886,819735405792378934),(887,1026922431410167975),(888,1135024766056366199),(889,1139536064882999490),(890,1117010367546597430),(892,1116998272918749241),(893,1117024663345430617),(894,1121496924475826326),(895,13892845707),(896,9298028306845622304814),(897,6715335499043998122038),(898,576529479565729884),(899,14315123807345938333762),(900,864787345521631296),(901,10738671763),(902,1139547611231617208),(903,7084270384366748745792),(905,16309330098),(906,864771402401169472),(908,614073271218727776875710906400),(909,1099011912761753775),(910,11745280139),(911,8412710711340798935190),(912,134156727894231),(913,7084360467906450227263),(914,105565330866239),(915,1121530462936432811),(916,1117025761380720704),(917,1116998272918937664),(918,136351656632416),(919,1089988770453708864),(920,1139547611231699122),(921,1139547611231748312),(922,5608458770086332391440),(924,16644964481),(925,38689980096167077250072598),(926,133056343752823),(927,16711983288),(928,12349530259),(930,9150548926544216793134),(931,436896998114123801),(932,4464503913093844484121),(933,10537345174),(934,14429692057),(935,195),(936,118209849516179),(937,1121522214183026840),(938,1080980472493310064),(939,72544035606954758604668942),(940,1135040157205880856),(941,1094473127419191359),(942,5050924176174104597016547096330392),(943,864790096045736000),(944,4722803382616336891921),(945,563012083009724508),(946,950324398467506246),(947,10268844167),(948,1089941486755831870),(949,12885418031),(950,1135039055748030576),(951,3579064710501799034897),(952,1458349),(953,13892763783),(954,1135024764043100249),(955,127006478434350),(956,3800308532600788828174),(957,1053957773270892682),(958,14430101639),(959,4169428084752130891790),(960,8486466149785069477952),(961,1135023668424442012),(962,1117021362663121002),(963,62126769430560),(964,118761685377159),(965,968389380350853254),(966,968374534997680271),(967,14430060691),(968,544997683828563985),(970,463901001410535438),(971,968387729405665423),(972,927847086018904097),(974,788223404620783751),(975,873798944769122367),(976,14429839531),(978,15772303567),(979,128654807253130),(980,1053921484755968033),(981,138555110088899),(982,1121528813870317752),(983,9187577558973266985127),(984,100067235856447),(985,117661301301363),(986,16309215434),(987,563012083009585200),(988,1053947876122378273),(989,968380584526274698),(990,134156727804079),(991,936862535503896711),(992,936862535705477262),(993,136903694032953),(994,968389382498336903),(995,1053947878135644223),(996,128656954998922),(997,576527829425438775),(998,1116998273120706712),(999,1720525),(1000,9187577558973267247304),(1001,968374534997622918),(1002,1121515067424448672),(1003,15772303499),(1004,1121528811319795872),(1005,4464643538427194843158),(1006,12282232979),(1008,1026919683100868776),(1009,7896026202252887867535),(1011,10738606219),(1012,133602945056918),(1013,3800421136337515962385),(1015,16308953258),(1016,1139547611231781084),(1017,1103503417626951836),(1018,623997044361407791257462669479),(1019,873798944500670602),(1020,1080963977804906559),(1021,563017031550246974),(1022,78620383592518),(1023,7895909108658951888924),(1024,133605160050838),(1025,16980467917),(1026,133605831188693),(1027,16309305557),(1028,67624327643168),(1029,1121530462063894697),(1030,136905573990569),(1031,4612235514213286002743),(1032,133605831098551),(1033,68727597850686),(1035,1035943925054292115),(1037,968379483135492160),(1038,129207851638962),(1039,129207851696306),(1040,1053968768856678506),(1041,1080990366620901488),(1042,128654538793098),(1043,100615851237521),(1044,44131105699797614385815567),(1046,134156727894199),(1047,436899747228819481),(1048,1053963272909848714),(1049,614090802635468669987398058016),(1050,73148646153821141134328012),(1052,133606434857099),(1053,106115221495953),(1054,133056678477902),(1056,4353868498943659786262),(1057,133603012305062),(1058,13892763787),(1060,14563877006),(1061,1163297),(1062,133605160050823),(1063,69521204589670402503540930),(1068,15772041391),(1069,1139547611231649965),(1070,8486331036855090659496),(1071,4722803379867624931353),(1072,126456051982432),(1074,1121502421430042769),(1076,134156727763127),(1077,5132066196407620016681475903127746),(1078,76473745632148872733720770),(1079,1026921331764297885),(1080,76473745663678469782438082),(1081,1080992019110232231),(1082,133052651946096),(1083,9298276039463033012434),(1085,544999334170386520),(1086,15772041355),(1087,68727597850716),(1088,4722875425365826994193),(1090,475412501027287136226008105008),(1091,9187505488733838868674),(1092,125906430140503),(1093,1040450275608510671),(1094,1974499),(1095,544971293200744473),(1096,972895727078998095),(1099,75264524637600868633862318),(1100,4722803380417381130272),(1101,1482922),(1102,576527828351696951),(1103,626472924476808980763803721880),(1105,563003285909995552),(1106,544988885588361241),(1107,129204830912566),(1108,10268860558),(1109,106114684625049),(1110,1053937981860438159),(1111,136349643120727),(1113,133603012305043),(1114,1040450275608289415),(1115,549504032235331646),(1116,8966171568799952748678),(1118,136353804386393),(1119,7896134288640320413774),(1120,133053122240658),(1121,824254399454986286),(1122,125358352974024),(1123,6752183951195412414550),(1124,869294794916208694),(1125,138552290582606),(1126,5792962266562240233496),(1127,136905506963637),(1128,106115221553297),(1129,106115087269942),(1130,133053122166930),(1131,833228057832972320),(1132,70428415467721786926940354),(1133,594273485251992128659263070255),(1134,113811735707783),(1135,869296444452053046),(1136,1089977224910946450),(1138,1139536064144801986),(1139,1053959970750283865),(1141,118211594018951),(1142,436899747295928349),(1143,563003285104230429),(1144,72543150100227313032085551),(1145,127008090284167),(1147,1720413),(1148,15772385419),(1150,1121502421899804825),(1153,1139539360531988618),(1154,4722875449006535221265),(1155,1117026313083437234),(1156,37783101309056311812956207),(1157,138555110105300),(1158,35667112144808293027143702),(1159,508960090381475872),(1161,1139544862318362829),(1162,873794546454118534),(1163,8929278091649797472394),(1164,35667554911710304667295782),(1165,1135035758622498832),(1166,13892452448),(1167,1090000867967975594),(1169,100616455241875),(1170,133055269429387),(1171,138554908754132),(1172,84122774093878),(1173,1121523865061089449),(1174,508950193299922958),(1175,8929278091647650201771),(1176,14429610126),(1177,68727060914268),(1178,770151273629868046),(1179,1135012671227527324),(1181,133605830877331),(1182,4353895520541424107599),(1183,100616723816599),(1184,873796744135131270),(1185,4353949574183386660902),(1186,133605831139509),(1187,14429839495),(1188,14429716627),(1189,8006751720834031911056),(1190,544988887132012576),(1191,614087779804550414239657631808),(1192,968391031765778567),(1193,508942495779250208),(1194,9298276039463032750258),(1195,873796195989995654),(1197,4612122915973982584861),(1198,76169927396920719559073873),(1199,8855473083357954695207),(1202,9298194954321929101383),(1203,101167351849095),(1206,7084252339176946802713),(1207,16913399937),(1209,36573806464478319221088278),(1210,31133418919791602168225814),(1211,136352395231352),(1212,12282232985),(1213,1099011915244781735),(1216,927820695659610193),(1217,106114550399022),(1218,1080949679992610849),(1219,13087727702),(1220,100615448510488),(1221,707145415577878624),(1223,76473745663674068514472104),(1225,1040455772025438313),(1226,136355683680375),(1227,873798945037435014),(1229,614080524773717556881762517024),(1230,124806650757288),(1231,1026921332368310440),(1232,1026919682631073959),(1235,8929151952371149840465),(1236,4243233078744013488178),(1237,9298276038914215903294),(1238,15705333935),(1239,4612194978516896579613),(1241,133603012305031),(1242,8412544060559849742471),(1244,136903225057464),(1246,1040432681274720431),(1248,8523422683936205406358),(1249,4353895502396998934550),(1250,968375087236694151),(1252,9298280542513239957673),(1253,1121521114201645228),(1254,133605830877365),(1255,133605092581515),(1256,100067236323391),(1257,950324398400258070),(1258,1099011915446075539),(1259,1053941280395296874),(1260,1026919682631098536),(1261,16173744174),(1263,8486430115490425069607),(1265,1139547611231748280),(1268,111605799575566),(1269,98967590600800),(1270,47153494062834282639663137),(1271,702645114417979425),(1272,810742502202146832),(1273,1035926881885814886),(1274,70376932425790),(1275,133605965357206),(1276,299617156619161784526542594073),(1277,133605092892873),(1278,10738589831),(1279,1121523315305357481),(1282,16711983320),(1283,124806113878154),(1284,16309256339),(1285,11745362065),(1286,15772385487),(1288,644071377401937999),(1289,563012083009724445),(1292,1121529912375124149),(1293,4612194984014454841361),(1294,436884902143983645),(1298,12282405030),(1299,355820107844632593),(1301,1135039063197180016),(1302,1135012671294685340),(1304,3800470679781707800623),(1305,9187573052623585460403),(1307,4169401057656271274009),(1309,128651250065504),(1310,1135007169910759478),(1313,126456051982423),(1314,553978491985723417),(1315,9187577548526832779416),(1316,864786796167815192),(1317,75263602025642968384438417),(1320,9150404794861318774800),(1321,614073270923579871696358072352),(1322,7158165463545855164550),(1324,7600923328665922953231),(1326,105564793995327),(1327,7084333430913241235519),(1334,9187564034427402395801),(1335,1117025762320244814),(1337,126458199982199),(1338,810742502202245148),(1339,1121530463137374361),(1340,576496489652936736),(1341,1080962878159519856),(1343,126456051982451),(1346,128655813476458),(1348,1080990368768385136),(1350,133053860348018),(1353,4169428079254035374094),(1355,8855301930079440609313),(1356,1117024661198004336),(1360,9298275991627162722397),(1363,9298122867041077305433),(1366,8486186877131357364311),(1368,1117024663345487984),(1374,4612194984015662809105),(1375,133606837731506),(1377,1117012018358452376),(1381,1116971880411979792),(1387,1117024656970113136),(1389,1080990362393010288),(1391,1089997567486255182),(1392,247723820847513614),(1394,119310837670039),(1396,9187564043225643098295),(1401,9297969755651815989363),(1402,69521204589650608743833750),(1404,1080992568866095151),(1406,8523269561548874596490),(1407,100616052547719),(1408,563016481593106461),(1410,623994626214584615929455706284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x137c11982010c8d 0x872169c4eb0b0a 0xb4c4e6803902ca 0x57401e82770b0e) (w 0x7ac4d98843025e 0xb6407d84c3009a 0xf413b858708d6 0x26cc42181eb025e)) (q (w 0x3ee02687ef009a 0x2762097c7ef0099 0x1142f1427787de 0x34406b88bd04ae) (w 0x27423a8039007a 0x13ac26f8233014e 0x9dc106820f03e2 0x4bc05181cb02ca))) (q (q (w 0x872169c0fb009a 0x5943fb8039007a 0x83c16982070f56 0x4bc0e5816504ee) (w 0x1340a080fb009a 0x4be1a7833a81f7 0x22b408286c708dd 0x33c06880390036)) (q (w 0x35c11d822b0e9e 0x66426189d6840f 0x14e20ccc16d0e02 0x85c2ad80d91416) (w 0x8b406b857713ae 0x150210ec231045e 0x1afc2b180d91416 0x99c10e84c30afe)))) (q (q (q (w 0x8bc11680d70332 0x1f9c3d341998462 0x158c06c8541043b 0x8c406b857f0d7e) (w 0x36410e853885a7 0x15dc4eb82170ab6 0x81c06b82d30986 0xb4e118822f045a)) (q (w 0x68c29c80e10c7d 0x191a16cc57713ae 0x16840d1854101c2 0x99c16c84c30afe) (w 0x8bc118819905a6 0x66610380d7045a 0x37c2a08a0b0439 0x11bc08641a381ae))) (q (q (w 0x22b403180390036 0x168410ec0d1019e 0x15fc11a82390456 0x35c30a85f10346) (w 0x275a0d1c199040e 0x8d411c822b043a 0x68c261860701ae 0x8763f3856c840f)) (q (w 0x14e4169c70b0ece 0x15dc06d80df0ab6 0x68c26185e9040e 0x1b520ccc19901ae) (w 0x7120d1c56d0986 0x7f42c242078a22 0xb6623d846883fb 0x1c2a195c0030755))))) (q (q (q (q (w 0x140c211434381da 0xd663b780ca868b 0x63a042c4ff0109 0x3cc505418f8006) (w 0xebe12886b08757 0x213a1e7c439084d 0x9c446c43d984e2 0xfbe4ba80ca84e3)) (q (w 0x225a1fec9730195 0xa04193442395d2 0x109e0e2894e864f 0x294a015c1170055) (w 0x2422e425184a2 0xf4c572892a885b 0x4ac220820f03da 0x8c0c1445d87c2))) (q (q (w 0x21625180848307 0xc9a234c2530ef1 0x2814393427d84fa 0xae13d802a864f) (w 0x174a04dc09b0485 0x110c3d34243947a 0x11ae553839084f7 0x1343d089cf0f4d)) (q (w 0x5c0a944758456 0x35415c89d90346 0x74c25784b108e2 0x16440c0817902fe) (w 0x1c4c0b2874f0e36 0xf74115815d009a 0x11d4115816501f6 0x57426381a282ff)))) (q (q (q (w 0x12144568848890b 0x5fc1b387cf0642 0x1c4c11581650e9e 0x1fcc193417f809a) (w 0x3441ba80ed01ea 0x12143d388ad007a 0x5fe115816502fe 0x142c3d387cf0399)) (q (w 0x5fc0048321011a 0x26b4238417f809a 0x3ec0bf83dd009a 0x736115847502ca) (w 0x2432193ca3b0c8d 0x121630f865711ce 0x130c55389651081 0x139c1938445090a))) (q (q (w 0x17c06a84430112 0x7340ae83210346 0x11d407e817f07ba 0x134115816501f6) (w 0x134483837282ff 0x130c33941cd82fe 0xa843d344858cca 0xd44115819909be)) (q (w 0x11d407e817f090a 0x242c38d832701f6 0x1d3c0bf81cd062e 0x1c6c026417f809a) (w 0x54c13f83ea839b 0xdd422281790592 0x13644ec84430872 0x7340ae823b0776)))))) (q (q (q (q (q (w 0x8ac11b80fb0446 0x84003817f0466 0x1cc2010c0d5002e 0x8ec0268021140e) (w 0x2ac115815d02fe 0x8606a80fb066a 0x11b40a9c4d906e5 0x13406a802100fa)) (q (w 0x73c3e4402182fe 0x84031805f0e9e 0x86115815d009a 0x84115823b07b9) (w 0x8619a817f01f6 0x17bc2f183510089 0x2c4057870d04a2 0xf406a80d101e6))) (q (q (w 0x137c2c28903115a 0x66407d804d09d6 0x5fc119823b0042 0xc843bd41798456) (w 0x5742638105011a 0x1343a7822b02f2 0xf842c340218042 0x17c093818482f3)) (q (w 0x8ec11b899c824f 0x11b40a9817e8333 0x13401080fd0636 0x1240ba402181f6) (w 0x54e119821481f7 0x8cc4b7417588be 0x736024853a82ff 0x8bc0e7c22d02e9)))) (q (q (q (w 0x88e1e484bc842b 0x24ec2c3840906ed 0x4a43fa858f0286 0x54c1058233022a) (w 0x4a41f6885c8253 0x1ac10081530416 0x82c2fa817f0466 0x1ac10085fd02a6)) (q (w 0x54a094c23302fe 0x4ac10a42018562 0x4a609482158402 0x54c0d9822f02e9) (w 0x4a42218201024a 0x1fd40e987ae82eb 0x804094844302ea 0x4a60a9820b0466))) (q (q (w 0x5d61ce87fb154d 0x6ce1178125039d 0x111a096c12d02a5 0x4dc08a87f51072) (w 0x411981ad05ba 0x54c10581470252 0x54c10581470366 0x82422b4129842a)) (q (w 0x9fc4dc8435085e 0x54c09482330416 0xd0455f8926835b 0x12dc19681ad06d6) (w 0x4b421185810162 0x26d4219832503d6 0x7e40a3822f023e 0x54c119820b0946))))) (q (q (q (q (w 0x3dc2a0411f8252 0x25741cc41298092 0x11f41e3412d873a 0xc7c0df847082a7) (w 0x4fe09f841e835b 0x1cc43f8816b0fc1 0x17ac0fb866a8367 0x1aa42a541cf8baa)) (q (w 0x7de2f185e70bde 0x189432283910cd5 0xb842c989808403 0x171c20d85508413) (w 0x8560778afe8417 0x132128c191059d 0x10f402642a18866 0xc9621f804c8563))) (q (q (w 0xcec2e8808b0ab1 0x37c29943c7927a 0x37e08085730bc6 0x4062f582f70bbd) (w 0xf2631083930cb1 0x20321eec04d13e9 0x106c2c243e188f6 0xfb61f0898e87d7)) (q (w 0xc1a20fc2fb1209 0x11641414423828e 0x1340db80208507 0x28140e5898e836f) (w 0x152a217c70d07c2 0x111e2a1855501c6 0x1bba06dc0db0ae5 0x24cc2f5445f82b6)))) (q (q (q (w 0x17c41ba8379086a 0x17940898383026e 0x7436b803b0bd2 0x11b6356859b0e12) (w 0x202c213c4270bc5 0x77c4cf86f31382 0x8ac0628401126e 0x5042ee85e506ea)) (q (w 0xec00e80a7019e 0x1b5c23684758d5a 0x11b6356801d0b36 0x8ec4cf820d01fd) (w 0x11f62f285f10d7a 0x64410788130bdd 0x17bc10880fe8913 0xec1ba837910fe))) (q (q (w 0x21bc4a587890dae 0x7b43c6847d0912 0x1794236892303de 0x5042f680cf0d5a) (w 0xec36b446d814e 0x5ac4a5891f0f12 0x17944cf815b10de 0x17ac3c885e288fb)) (q (w 0x8342f7854b037a 0x504067847d041e 0x14ac0f681ef07e2 0x1ab405389230f1a) (w 0x11d40b5891e837b 0x50435680390076 0x8aa106c1bd014e 0x1b5c3a881b908be))))))) (q (q (q (q (q (q (w 0x17940de801d041a 0x1e8441241bd8d5a 0x1ab40de846d0072 0x11a41fd8a30837b) (w 0x1b5a106c28f05ca 0x129c18d803b11d6 0x97c489883087e3 0xe4448985ea84bf)) (q (w 0xdd406782c901ae 0x177c12f85ef06a2 0x17a426185f100c2 0x1b5c00d83f10bc2) (w 0x178c0108465037e 0x18401d837480c3 0x7143b0406186e6 0x12c29580df0e2a))) (q (q (w 0x1841bc85e30712 0x242f484c30be2 0x1c5419087a480c3 0x10d413c425f8bbe) (w 0xb742c982e50bd6 0x1ed421d827887e3 0xbe402382e305ba 0x1d2a1fdc5e30a56)) (q (w 0x37c2a5870f0036 0xec3b080d701ce 0xde40e2852b07f6 0x206c4fb40e78bc6) (w 0xddc15b83f107f7 0x14402586d70642 0x178c02385e501ce 0xfc62f283fa81cf)))) (q (q (q (w 0x11c21d878105c9 0x179a172c2b704be 0x1b5c028843b0dce 0x11c17283770642) (w 0xb96000825f0bc2 0xdd21f8c42907e1 0xfee12f803b01ce 0x1b5c19080e706e5)) (q (w 0xfc412f82e507f6 0x97e42d842e81cf 0x179a172c9fd01a1 0x47c2f0849d0882) (w 0x10a606b88dc87f7 0x32c217c43d07b9 0x47c1fd81c505ba 0x117e16e80ac87f7))) (q (q (w 0xd444a643fb87f6 0x17ac33c87b688d3 0x47c0e283dc88db 0x10f416e80cb015a) (w 0x11f63df81ec88eb 0x11d2244c2f10046 0xb7405684410e7a 0x122400d847c88eb)) (q (w 0x1d54180853488fb 0xbcc23e82bd0516 0xd840548951000e 0xe7421b8475051a) (w 0xa341a7811f038a 0xb74065847908ea 0x10dc0b6811f038a 0xbcc3e0875488f3))))) (q (q (q (q (w 0x32c12d839d0316 0x25441a7836105ba 0x71414680a90532 0x11e402a8437023e) (w 0x1cfc02ac1f108ea 0x26d411d81c884b7 0x2ec4d9814710ba 0x15412d84370882)) (q (w 0x1674217405582da 0x47c0e282dd0196 0x18f405487c50636 0x11142c280550882) (w 0x15623a82dd0196 0xbcc18082eb0a55 0x17ac0e2839d057a 0x221c1a785e3086e))) (q (q (w 0x1c08f85e5051a 0x1e214805507f6 0x147a02ac45f0561 0x27c2b240a98fce) (w 0x166439041c9814a 0x1cb212dc31b06e6 0x34406b84351066 0xdcc1bc809709c2)) (q (w 0xc6c1bb82c50076 0x125432989f70392 0x3f424d80250d4e 0x3320e4c1d50942) (w 0x25c1d4428d8096 0xd7418a83d88533 0x3bc14642b18502 0xa2c0a98346851b)))) (q (q (q (w 0x2ab431e4153910e 0x15543a4864485d7 0xf3c32243158b96 0x13401282ce868f) (w 0x110c33b865c859f 0x269c167824f0bae 0x11c03180570c46 0x175c3fb80d50bda)) (q (w 0xcf412788590766 0x13ac012860f0bda 0x198a031c22b0892 0x190c42c837f0ec6) (w 0x175c2bd825300d6 0x19c4031811f0462 0x1fdc0f740638892 0x16ec2eb815d024a))) (q (q (w 0x27642f6876b049e 0x59403182370466 0x18e30786510456 0xb3e02f805b0a31) (w 0x196c33783fd0abd 0x110c0448095001a 0x6e431982cf01aa 0x93c2dd85d70cee)) (q (w 0xb3e03185ed0ed6 0x1fc46a87a1122d 0x16ec21f86e10f92 0xb3c08f85d704a6) (w 0x21d406582dd00c6 0x1dac08f85d680c7 0x18e03185bb04a6 0x27d2167c7a50099)))))) (q (q (q (q (q (w 0xd441a542a18542 0xdfc487883c867b 0x19c402680b70c86 0x9427e89f50466) (w 0xa821d4c66f00c6 0x13d4150c063004a 0xea433482330ce2 0xea6118857b0cde)) (q (w 0x19e385806701a1 0x272432d850501a1 0x23f40c38233151a 0x47c2eb85bb01ea) (w 0xd2c33843a98752 0xd6c118857b0466 0xea42af866f0c86 0xd1441d853c8753))) (q (q (w 0x2a34338821906fe 0x190c118857b0466 0x190a1a2c6690752 0x2dc1a243a9840e) (w 0x941ee42a18542 0xea4150434580c6 0xa840e283448543 0x16ec01285c90866)) (q (w 0x29e2012c2a10bda 0x17b40c580e9038a 0x13414f85bb0542 0x96321855f004a) (w 0x9601280f300cd 0x18c012804f0a79 0x17b405b81c50b76 0x81c1a240258542)))) (q (q (q (w 0xb8a012c025087e 0x13543d24063866e 0x190a033c04d00aa 0x47c0de4025804a) (w 0x81e08f8776816f 0x6440e287690bc1 0xcaa14fc04d023e 0x1e244638065052e)) (q (w 0x1ed40124297866a 0xb8e05388908543 0x151219bc43b0ab1 0x112c1a2c6971292) (w 0xf3e12a83be8753 0x2332146c5830519 0x921eecaff0fba 0xe2c22343c38786))) (q (q (w 0x156a1c5c0bf04aa 0x62c3db8393066e 0x154c50585470916 0x344023838b0aa2) (w 0x151403e82bb0ac6 0x2fc1ee828d05ca 0x111c2aa80d7019e 0x103c2a2433784aa)) (q (w 0xe2c19b855d0866 0x2fc1ee828d05ca 0x95422380d7019e 0x95405f84470752) (w 0x1adc01240bf81ae 0x2fc118854a851b 0x27bc3f38344866f 0xcde2aa80d7066e))))) (q (q (q (q (w 0x1ce429f838f0c89 0x14cc3f58618868b 0xe2e0e185af0c7a 0x175218ac1690629) (w 0x5221c7c55d0116 0x47c3d880f706b2 0x1241e443a981ae 0xb821e4c2dd0a76)) (q (w 0x13e42d043dd87f2 0x103e11683f993d6 0x71411782330fb2 0x10be11984b28853) (w 0x7140bf81c50852 0x111e0bf81c48853 0x197a151c3a30545 0x7121d1c63d09f2))) (q (q (w 0x10d41d1445f8466 0x150427c85328747 0x10be21781c488eb 0xb21dec3bd01a9) (w 0x11941de80a50276 0xf9c26584b706c2 0x47c11783f904c2 0x10d407b80f50466)) (q (w 0x5b40e28437045a 0xb621784470852 0x71444d822f07f1 0x554016869b0277) (w 0x714223842f0466 0x9fc1568b04805b 0x132c25b832d06d6 0x8bc09d826107ce)))) (q (q (q (w 0x55401681c50466 0x111c217842901ea 0xb60aa822b038a 0x4ee0e2822f081d) (w 0xb40e282630851 0x172c27c85da805b 0x11d2131c1c5023e 0x10dc46888cb01f6)) (q (w 0xb427281a50432 0x98c09181c50966 0x92016c3a30276 0x117c01640fb88e2) (w 0xe8422d80fa805b 0xb4223413b861e 0xf24310402d8866 0x714016817e8433))) (q (q (w 0x92016c4e513b6 0xb4223417f92aa 0x110c20386a6805b 0x1c841888486838b) (w 0x14fc44085ee84c7 0x19ac2c180f301ea 0x10e43f7825b005a 0xab638e850d0b22)) (q (w 0x64407a825b0b05 0x1c7428682ad049e 0xab62c887ef0bb2 0xab615680d70a19) (w 0x25da196c02d13e9 0x49e329819f024e 0x27d4263830d1011 0xb42ec85ef049e)))))))) (q (q (q (q (q (q (q (w 0x1aac02f81271096 0x1fbc115889b055a 0x2302093c1c50c26 0x67e00181270132) (w 0xc9401681c513e9 0x2a844cd41c5824e 0x8c411980f50c8a 0x1d40c880d701ee)) (q (w 0x6e42ec81c5049e 0xb40cf84450aca 0x67c1a386e0838b 0x8ac0168127038a) (w 0x15e02b80d4824f 0x1320cfc5250f91 0x2400180210d56 0xab64928916838b))) (q (q (w 0xc962ad84c30ac5 0xd1e31384c30c3d 0x25941b5c4c30cad 0x152a1d0c347051e) (w 0xb444e40bf817e 0xa9601682a48747 0x1d821e4c02d08a1 0x20a42c443e7805a)) (q (w 0x7360e6862087f3 0x9218dc31b0049 0x1aac01243a7874e 0xeb622c83ac880f) (w 0x972207c4670049 0x11640e0425d805a 0xe76016839c8383 0x921ccc02d0731)))) (q (q (q (w 0xb4256442988f6 0xc5e18b8024885f 0x92191c4590645 0xc7c01243218642) (w 0x111e2328024863f 0x134a227c02d089d 0xb41cd4451805a 0x6ee0dd80248737)) (q (w 0x95a0dfc1bf0049 0xb43824257805a 0x117e22c872e88b7 0x92232c4590e51) (w 0x201c01244679022 0x11d643b802488e3 0x9223cc75b0049 0xb444c447b9072))) (q (q (w 0x121e3f8802488fb 0x92244c7e90049 0x22cc01244818902 0x128e40280248917) (w 0x921d2c3a50049 0x116441a44a78cea 0x100e20180248953 0x92256c67f0049)) (q (w 0x142c01240918122 0xa461488024895f 0x92258c9450049 0x9c012439f873e) (w 0x12ce4678024804f 0x1b8225bc45911c1 0x116420044bf88b2 0x131639880248803))))) (q (q (q (q (w 0x92267c84d0049 0x26cc01244d18e42 0x137e416802489a7 0x2722270c8430049) (w 0x21a401244e588b2 0x13ce4f1802489db 0x9227ac9cf0049 0xb4401244f990e2)) (q (w 0x13ee4fd802485a3 0x9227ec9f70049 0x275401243f387e6 0x140e22c891e89ff) (w 0x92282c70d0049 0xb4340450b9412 0x146601688328a23 0x29e2183c459060d))) (q (q (w 0x116439e451f805a 0x14d622c89aa8a5f 0x29ba29ec45915bd 0x25ec012454588b2) (w 0x157e44f80248aa7 0xc22b5c4591249 0xb40224031805a 0xa9e1538024808b)) (q (w 0x1c622b7c4591329 0x1b7c012457b805a 0x160651980248aff 0x5ca2c8c8b90049) (w 0x116434d417388b2 0xec622c83b08b2b 0x24ba2cdc7ef0049 0x116448b459d88b2)))) (q (q (q (w 0xb6616c80248b57 0x922ddc7330049 0xb442f45c99432 0x5de0bb80248baf) (w 0xaa216c4590859 0xb42d8402b88b2 0x1776016873a8b63 0x179622c802d0ed1)) (q (w 0x5d2056c0ad0049 0x9dc0124175805a 0x5060a0802484ef 0x235211fc02d047d) (w 0x116402645ed88b2 0x17d622c8758809b 0x13a096c02d0259 0x1c4c012404f805a))) (q (q (w 0xbfe17f80248c1f 0x108a274c45909d1 0xfb4012442388b2 0x6ce0d9802487db) (w 0x9220fc02d083d 0x6b401243e187c2 0xb601687ca835b 0x920a9c1530049)) (q (w 0x97c012406180c2 0x184e400802484bf 0xb3a26ac45909a9 0xac401242cf88b2) (w 0x96e12d80248563 0x921f8c3f10049 0x116403340e781ce 0xa7e22c829e80cf)))))) (q (q (q (q (q (w 0x92311c7bd0049 0x1164156402584c6 0xab6528852a84c7 0x64222cc6850809) (w 0x18ce196824f849e 0x110c2c3802502fd 0x8cc21f811f045a 0x12dc25f819e8c87)) (q (w 0x67e21f811f0f42 0x145a25bc643088a 0x1bb403a8443101e 0x126c1964643823e) (w 0x1b54321858e8ca3 0x251c28689490346 0x1e0a321c233087e 0xa8418d81070582))) (q (q (w 0x6b44a386af0e9e 0x67c22185870562 0x8cc21f864301e2 0x18cc0cfc445096e) (w 0xb0618d87c8835b 0xcbc06181d1010d 0x2061a48081016a 0x21e0c085250f15)) (q (w 0x25240df831f0101 0x110c28b4081813e 0x6b424f849b0102 0x1f4c37640b5928e) (w 0x3544a380868187 0x251c05a80c3013e 0x10fc02682c0810f 0x188a043c087088a)))) (q (q (q (w 0xdcc062813909b2 0x16c0cf89470636 0x8ac1be84bf0a1a 0x2a043c08702ba) (w 0xf3205ac19b032e 0x1a5c4c5419b863a 0x74649480ce835b 0x172a18fc0dd0695)) (q (w 0x2c042b4432f8732 0x12de13f8ac286fb 0x1bb226cc04d0659 0x14a43b3870b0fce) (w 0x149606e80e10a92 0x188e2b480dd0b95 0x3741c4c3890ad1 0x672319c5490b96))) (q (q (w 0x91446f88d10482 0x90607085ca833b 0x916319819d0a52 0x1702319c0e30b95) (w 0x9161c48633048a 0x33403680411251 0x14404186ec8083 0x10406880690096)) (q (w 0x10402581d08083 0x92c124817a8083 0x91406b80410052 0x18cc0ce85c08053) (w 0x1522014c0290ad2 0x172a020c0290c46 0x152412385c101d2 0x172a014c0410052))))) (q (q (q (q (w 0x91c020c5c101d6 0x15a2034c0290a52 0xa429480690482 0x35c29285ca8053) (w 0x229c2e940698ad2 0x12c02886ec80db 0x212c06b870b0107 0x1b650d806c819b)) (q (w 0x10606680410a51 0x35c36e86ff0dd9 0x1b20bdc0690686 0x22ac0d285d51526) (w 0x168c36280471192 0x176c06b850d01a2 0x1040bd85c70052 0xa6066852900d2))) (q (q (w 0x1a401489290e95 0x3a411885c08053 0x1a401485490b96 0xb74065832c8053) (w 0x1a62208a728083 0x2a036c4330099 0x1b5a066c213042e 0x5ee4a4844b0d2e)) (q (w 0x178a06dc0e901b5 0x36e05f80db12da 0x1a5c3f389490b1d 0x155406c8572833b) (w 0x29d20d2c9ef0a66 0x14e20e8c9f101c2 0x13a2070c57701c2 0x12240de821393d2)))) (q (q (q (w 0xbec00e801b008e 0x6f638a80510a56 0x9060c886c30bd9 0x17a40b883f7089d) (w 0x11c0c8824101ce 0x1c242d284490cf2 0x1c54028852b05f6 0x103c4c983c88483)) (q (w 0x416e87c90f4e 0x14ac17d801d003e 0x1e542f380e70e2a 0x14433c80470b82) (w 0x194438485a50892 0x6f40c885c10482 0x113c209850281cf 0xbec05b859b053e))) (q (q (w 0x17b421d8060837b 0xfc437540618072 0x170403082510936 0x14ac2248679037a) (w 0x1b5c01d80390096 0x1c5438485a501ce 0x1843ca85e680c3 0x14ac33c81bd0b82)) (q (w 0x1b5c025803b0072 0x1c2438a85a501ce 0x1662030c0470892 0x173c26885c5110e) (w 0xc6c1b987cf0b0e 0x14a40d0806e81cf 0x173c17b82f90baa 0xdc2e580290736))))))) (q (q (q (q (q (q (w 0x1bb415585c70076 0x39c26784a70522 0x1f3c145837909f6 0x171423883730542) (w 0xa340df84b10636 0xdca01bc5cf0b0e 0x1f5c01b40e78636 0x221c267857f0dda)) (q (w 0x6fc18d85c50f9e 0x128c12d85cf051a 0xa4197403781ce 0x6860738379069e) (w 0xdc18d888b0949 0x243c2e541a18342 0x6842e3888d0baa 0xa401b80e706f2))) (q (q (w 0x17c255858e806f 0x3ac36b41a180b6 0x1862009c0130b1e 0x1cd429941bd917e) (w 0xd5403c81fc8483 0x160c07a850c80f3 0x13343ba42458e3a 0x32a123c8e708a6)) (q (w 0x1e452e42498722 0x2542dc85bd1492 0x47c103843508ba 0x98c2f6899f01aa) (w 0xeb42ce86cd0456 0xb742d685b30b0a 0xd2a03cc44303fa 0x10ec03c41fd86a6)))) (q (q (q (w 0xde4417855680f3 0xa1c31d84a90f3e 0x32c16e85ff0512 0x137c21f86770b16) (w 0x45c08d83b50776 0x1d7c1328723023a 0x81e08d811d022e 0x110c324424b865a)) (q (w 0x77404480d484a3 0x27cc1c98123008e 0x6bc2e7858505ee 0x10fc30d843b0b16) (w 0x10f4268860f09be 0x45c1dd83b515e6 0x18ec103811b023a 0x15d212dc64f09ce))) (q (q (w 0x45c3af823d143a 0x18ec103811b023a 0x1d7c21f85850316 0x81c08d811d022e) (w 0x15d212dc25b0c9e 0x8f41a7837911da 0xee41db85bb090e 0x18ec08d81170ebe)) (q (w 0x130c32a811d009a 0x1072132c25b0c96 0x81c11e857501c6 0x192c26186550c76) (w 0x137c3af86530b9e 0xeec026811d04ca 0x45c08d83b504b6 0x155c05985ba84b7))))) (q (q (q (q (w 0x1074522865303f2 0x8f42e7857501c6 0x81c3af83b709be 0x47408b811b0c76) (w 0xeec12d806d076a 0x130c219864a80db 0x45c12d806d0b42 0x2222036c11b023a)) (q (w 0x48c49e81d703e2 0x10dc2c289f30c36 0x162c2508439086a 0x13440d7830f0b9e) (w 0x47430781c709be 0x46c1dd8117076a 0x1b412540b3840e 0x10d44f9849700db))) (q (q (w 0x47408d81170166 0x28141b287528167 0x7e624b825083af 0x194a125c4d10c55) (w 0x128424a862b03ae 0x1d342ba41d78b9e 0x1d7c07480e30aae 0x18ec08d811d022e)) (q (w 0xeec46b84ba84a3 0x47408b875f076e 0x1aec059864f0236 0x1924220861b04a2) (w 0x126424b86530c56 0xeec1da84df091e 0x75c059864f0c76 0x75a059c2070b0a)))) (q (q (q (w 0xed405981f909be 0x8cc036c06d0776 0x21ec26483968167 0x10ec30d89f305ee) (w 0xc4421e8653084a 0x183c0e3864b0b02 0x1b408f8af30986 0x46c08b80b30b42)) (q (w 0x71e327832d023a 0x21c12282c90dd1 0xb742d980f1087e 0xa1c065825300ea) (w 0x2cc036811f0b9e 0x126c250824a83af 0x47c2e783bb076a 0x75c0e341f980da))) (q (q (w 0x130c19641c783f2 0x1684219864b03af 0x10d44f9849f0166 0x94c08e81170236) (w 0x173c0e384390b66 0x1b631d806d023e 0x9d400d805d03e5 0x102c05640b380fa)) (q (w 0x784262411785ba 0x46e01885870a0a 0xcea08ec1f10d39 0x4640e041c7917a) (w 0x7ce2f687a702c6 0x1020fcc0210659 0x1062208a7f009a 0x81e05381170605)))))) (q (q (q (q (q (w 0xe7208bc0a7022d 0xfec2c7835301d2 0x29c051807d1312 0x45e1798117040e) (w 0x1f42125c2a50c79 0xe62128c2810652 0x46c25a8473048e 0xde40c1822501ae)) (q (w 0x148c27482f101a2 0x2542208031058a 0x29c02e80550146 0x17608b843d00fa) (w 0x15402e84410495 0x17616e80cb040e 0xb74065811d14a9 0xfec2c7851d01d2))) (q (q (w 0x11142c2805d1312 0x1f413a82dd0196 0x17621b80a70146 0xb74065869d07c9) (w 0x172c2f181f5123a 0x1bb208bc55500ba 0x206c176844507d6 0x1f416e80cb0a3a)) (q (w 0x10dc16280a500ba 0x1a602e80688237 0x17741a9823f0a95 0xa2c12f82b507aa) (w 0x1b407e82750646 0x3f4187812f04a2 0x11141738585038e 0xc3c04482dd0196)))) (q (q (q (w 0x8c1b780fd022e 0x1f40558069002e 0x17408d84370882 0xc9200bc2bd0586) (w 0x8cc19382430e8e 0xb0c034832d01fa 0x17418782dd0196 0x11143d34017802e)) (q (w 0x5c13a82c50f76 0x12840fc4017887a 0xb0c16286ed1282 0x5c04b809301fa) (w 0x1f413a82dd0196 0x1134539401780ba 0x22f4022831480d3 0x231433e82af096a))) (q (q (w 0x3f4011809305e2 0x1e9c18d8591088e 0x10f41ba807d03e6 0xb7406584450b0a) (w 0x17413a80170882 0xd441a2402380da 0x3f41ba8379008a 0x1be428885e2822f)) (q (w 0x111c25c81170a66 0x3d407980b1015e 0x1f405584e90c72 0x161421b843d01a2) (w 0x5c16e80cb088a 0x5e011800100ba 0x10f400b84d90635 0x110403482dd0196))))) (q (q (q (q (w 0x143200bc0b300ba 0x2cc068402381da 0x1b3a00bc01701ae 0x124106405d842e) (w 0x2ae036828a80d3 0x3a059c06d0de5 0x1b4005400f80da 0x1603680048017)) (q (w 0x221a08bc06d10d9 0x1b4435411b80da 0x4be0368402823b 0xd9a0c1c06d0959) (w 0x1b401941c780da 0x7ce03687e08067 0xf32103c06d11c9 0x1b4437420d80da))) (q (q (w 0x89603689b4842f 0x270211fc06d0e3d 0x1b427c424780da 0x94603684fc8497) (w 0xe0a12dc06d13b1 0x1b4153426580da 0xa26036857e850f 0x2682145c06d0609)) (q (w 0x1b4377429180da 0xa9e03683ec853f 0x54a0d9c06d0365 0x1b405a415380da) (w 0x66e036819a816b 0xcb2036c06d0199 0x17c2c78075038a 0x34408f85fd00b6)))) (q (q (q (w 0x47c2218860819b 0xaac4e987c88557 0x67c07e828f048a 0x22c31e8619023e) (w 0x172c221819f01fa 0x33407a8555023e 0x51a066c4450556 0x67e08c8205044a)) (q (w 0x169a112c4330c09 0x9bc13484390d06 0xaae21a8601093e 0xabe13782690d05) (w 0x17cc15ec67b0bf5 0x9a415786010882 0x169c155860904d6 0x9ac13482bc855f))) (q (q (w 0x180422082bd8be6 0xaac30482af093e 0x9ac134867a855f 0xaac15e86088587) (w 0xaac22282ae8557 0x9b413483388557 0xaf621a8608855f 0x169c3b581bb03f1)) (q (w 0xb2615585c3023e 0xaac2e182c30159 0xe0408e42e78bf6 0xb9e1738608823b) (w 0x170c176c0a704a1 0x10d430042f18556 0x10e416442f3893a 0x17dc17382f30866))))))))) (q (q (q (q (q (q (q (q (w 0xd3c17142c985e2 0x126415742e388fa 0x26a411242af8592 0xb2413687ad0c02) (w 0x19ec3044225835e 0x9ac134822505cf 0x9b41378462844b 0x8942f9426d8592)) (q (w 0x1bf40d7826d00aa 0x18442a680950422 0xabc1a7835106a6 0xaac2e182c90932) (w 0x17cc21982e6844b 0x9ac1348055009a 0xabe15585c30592 0xb9a15ec2c30579))) (q (q (w 0x9ac13485f3086a 0xabc13684970c02 0x110416485fb035e 0xabc13684970c02) (w 0x9ae2fd82c9035e 0x1804136c4970789 0xb2413782690882 0x170c05381ef0242)) (q (w 0x9a413642af8556 0x1802134c2c904de 0xabc2f98269057a 0x29c13581ef0242) (w 0xaac2e182250bee 0x8cc2f141ef8bf6 0x112c36b42258c8e 0x1210ac827042a)))) (q (q (q (w 0x65c02942698176 0x147c219804280a7 0x134260811f0be2 0xaa405380cf01ae) (w 0x1a1a0cbc04d09d6 0x17b403d84d5047e 0xafc0cb822b1136 0x65c2f6423f809a)) (q (w 0x197a11fc23f0f1e 0x2b82135c1230876 0x55405280d5008e 0x414275815f0b0a) (w 0x1340b086150f1e 0x13040cb85db047e 0x9be02880d484db 0x9ac13642a9814a))) (q (q (w 0x134275815f0b0a 0x13040cb85db047e 0x65c206823e832f 0x11c06a4197809a) (w 0x9ae08285ec847f 0x1ec14a426d8e9e 0x1f4c13642ab8f1e 0x29411f804d0556)) (q (w 0x136c281426d847e 0xaae163816111f2 0x9b60cb804d04da 0x5e62af817909e5) (w 0x175429d80eb0a01 0xf3a157c66b0bd6 0x10ac27842bd8d4e 0x22f41d442c3823e))))) (q (q (q (q (w 0x151c12985488593 0x47c46942e793a2 0xbc4129898285e3 0x2c042de42f18872) (w 0x176a179c5670b7e 0xbcc12985d906fa 0x1d43d880f10b2a 0x47c21c82f10466)) (q (w 0x123426882c885e7 0x11c408a807513a2 0xbc4119888d05e6 0xea2164c11f0872) (w 0x1d416484cb069e 0xb2608f843905e2 0x94c2ed88ef0ad1 0x70c07880d700d6))) (q (q (w 0x3dc16480cb05ba 0x8cc08f80750f62 0x26bc3ff406b810e 0xd62124c0cb0492) (w 0x11aa129c53b08a6 0x32c06682530492 0x3dc06b82330592 0x47c03a80f101ea)) (q (w 0xf6a078c43f00d6 0xb9c0a487b106a6 0x3f416480f10ff2 0x1ac08f807501ee) (w 0x9dc0e9855280d7 0x13842cd812b02b2 0x9d40a18afd0376 0x35c3a2895a81e3)))) (q (q (q (w 0x16fc2b38a5d001a 0x28b422180d501a2 0x46411d82390076 0x2bf407880790f66) (w 0x1ac3b582750286 0x16dc1bc893281e3 0x9942df817306e6 0x44c07881b915fa)) (q (w 0x1ac3b585a900f2 0x230c0ac822a8287 0x1dac03c814303d6 0xa4203cc44300d6) (w 0xccc0e9893f02b2 0x134c0f589bd0256 0x13b40dd84e10916 0x1ac3b580f100f2))) (q (q (w 0x3c621a82c280f3 0x24cc078407980f2 0x5ac1bc85030b6e 0x1ab42df803b06ea) (w 0x2bf4089815904ca 0x1d444c3824708f2 0xcd405382b3010e 0x1ac0c8876b00f2)) (q (w 0x1ad40f382b480f3 0x24dc05980ff06c6 0x44c0a280c7018a 0x743c681370a1e) (w 0x261c0f680190d5a 0x1a4415980870ea2 0x32c16e8335014e 0x35200cc07900d6)))))) (q (q (q (q (q (w 0x16da063c0190ad6 0x31c0f2887d1286 0x642d6828f09de 0x1e4035876b0b6a) (w 0x352063c1210196 0x31c4618a5f12ce 0x2922063c06b0ed6 0x16f404480950fb6)) (q (w 0x13bc063814703da 0x16d400c85ad051e 0x32c03c806b0ed6 0xdd406287f2818f) (w 0xe401e84df01a2 0x44c23d859b0b0e 0x1dac26980910666 0x352048c07900d6))) (q (q (w 0x3c606582dd04c6 0x63a048c0c70121 0x24603c8091013a 0x40c063c2750d31) (w 0x24406582dd0e3a 0x15b448c84668207 0x13bc03883030a2e 0x48405187410196)) (q (w 0x79404888590b0e 0x2441d980790206 0x1f22090c10303ca 0x31c4a0414384ea) (w 0x28c04880cb05ba 0x31e09081e90206 0xf5c1fe84050a41 0x51603581910196)))) (q (q (q (w 0x5142ac81ff04b9 0x35c0c3806b0322 0x18b41af8530828b 0x34405a82c3028a) (w 0x16c0c28439024e 0x7a40d880c702ba 0x6440658121028e 0x224048801900f2)) (q (w 0x660358103012a 0x1b2203cc19f04d1 0x7844ab40919246 0x2642fc80d5013a) (w 0x64174876b0b5a 0xc0c04840b580d6 0x16b404c80b500b6 0x1ac00c82e90ed6))) (q (q (w 0x16c4cb822a8123 0x16b404c85f9016a 0x1ac00c82e90ed6 0x31c0be8090818f) (w 0xba43b585ad016a 0x412048c06b0032 0x2d606582dd0286 0x26405a809d1245)) (q (w 0x16ba05ac15f02ba 0x83c2de8355008a 0x35c0ac803d0016 0x35406881cb1186) (w 0x80c52480910ed6 0x31e05a806b0032 0x1dac06583910b5d 0xb0a081c0d700d6))))) (q (q (q (q (w 0x40e06781030866 0x48605a83e3018d 0x1c8c1aa820f0b79 0x4840ad81038206) (w 0x641018a490122 0x1dac06380391186 0x640e580b500d6 0x80c0818a48816b)) (q (w 0x72c048806b0ed6 0x6405a822b03c2 0x35415b87fc818f 0x784063816b0a06) (w 0x2d42cd80190456 0x1ac3b585b5051e 0x98a048c0cb0122 0x6417480cb05ba))) (q (q (w 0x2d4491859b01aa 0x10ec13140918122 0x6e40f0809101aa 0xba406582dd0456) (w 0x24600c80b50b36 0x6e40f0843f01e1 0x166c00c82e90456 0xa7a048c091016a)) (q (w 0x2440ef822b02ca 0xd4c1f740198032 0x3f402b87250112 0x180c2218195010e) (w 0x64202bc01900d6 0x93c21c85d5083e 0x32c00c806b0c06 0x3cc02b85488123)))) (q (q (q (w 0x1ac127801900ea 0x24b402388a880af 0x1bd428284bf0b56 0x65414782dd069e) (w 0x32c04380fd0886 0x153c04884150bb6 0x1f1c21c85d500ae 0x93c1018603087e)) (q (w 0x1c941c8801900d6 0x93c21c85d50052 0x32c00c806b0c06 0x24420a85db01f2) (w 0x1f1c2ea80570a9e 0x93c03a843f0872 0x6600c806b0c06 0x641964057854a))) (q (q (w 0x1d600c83a280d7 0x902048c2eb0c59 0x640ba812d05f2 0x31e2348624816b) (w 0x112065c01903ad 0x3c6320833508a6 0x82081c01903b1 0x184a090c04d0376)) (q (w 0x11fc106414386ca 0xa1a0a2c631063a 0x526544882315b6 0x126c24c81450ba9) (w 0x1e9a0a2c1490012 0x110416041598856 0x5642ea84a10c62 0x101c19080fb074e))))))) (q (q (q (q (q (q (w 0x240088003028a 0x52619681458292 0xc203881d01f5 0x2419083770022) (w 0x3ec13d858682b3 0x44001840702b2 0x17920acc0090642 0x6429a415f8032)) (q (w 0x257c28d82a282d7 0x11dc272810b0cb2 0x114422d866b082e 0x165c53d813d10fe) (w 0x198433685850c9a 0x5640a2822f0032 0xde411984450f4a 0x6d403381b906e6))) (q (q (w 0x1612085c15900fe 0x19c0858445077e 0x640da8159028a 0x42e00c814880cf) (w 0x157433581c71495 0x8ec53d8a45083a 0x1f3c00c876d0baa 0x15e42f5864101c6)) (q (w 0xf9c29d876d0576 0x15e432085eb01c6 0x42c3b682bb0466 0x6d41bc80670c42) (w 0x250403f83730372 0x24008800300ee 0xa540e2406782b2 0x1de03383770022)))) (q (q (q (w 0x10742ea843b0109 0xac07840e38032 0xae1b780e30cd6 0xdd450682cd09b9) (w 0x18c40ac80030056 0x4418c80ab063a 0x56c53d86411006 0x17ac033822b046e)) (q (w 0x440e280770466 0x17aa015c1590eda 0xac119823d130a 0x7e2015c1590eda) (w 0x6403f8145087a 0x514167806a80cf 0xdca033c06702b2 0x564085802b0802))) (q (q (w 0x11c15b875680ef 0x19c15c83750876 0xac200831d0c62 0x56400881c500ee) (w 0x4600c8145065a 0x1072015c01913f1 0x1d42ea40678032 0x1fe00c817080ef)) (q (w 0x95a071c01903b5 0x640ee40f18032 0x4f60f787068217 0x16120a2c0191149) (w 0x642bd41498032 0x5c600c87fa82b3 0x13a0bac01902e9 0x64016404f8032))))) (q (q (q (q (w 0x61600c888e805b 0x22da0c8c0190629 0x6432841958032 0x67e411806a8033) (w 0x10ec03582331455 0xd043e7811a836b 0x2a641178a7b13fe 0x8b408f860b036a)) (q (w 0xb1413e838c836b 0xddc1b987cf0466 0x8c428e81b50636 0x40a0dac2510022) (w 0x29412841cb835e 0x1d720dac1b503af 0xa2449b83310226 0x19ac0cf811b0b76))) (q (q (w 0x3140fa81451012 0x8ac44d855d152e 0x17ac305809701a2 0xb443e78641036a) (w 0xdcc1bb803b04a2 0x13d42cd85d50636 0x44e0eb80110a3a 0x15c20a2c4450291)) (q (w 0x47c10a41b58926 0x76608f824483af 0x149a015c4910055 0x290c1e341db823e) (w 0x77e16e820883bb 0x6520f2c49d1219 0x15c2f341958926 0x79e297806a80af)))) (q (q (q (w 0x1aa0f4c15f01f9 0x29fc03541ef809a 0x80e21e81ee83f3 0xb141bb80171089) (w 0x83621f81488413 0x79210ac1f101e1 0x22c0f2c637154e 0x342120c6370ac6)) (q (w 0xbe4122c393008e 0x245401f42478c6e 0x131c37482db0daa 0xadc454861506ea) (w 0x524076828f05be 0xbe412082470fd6 0x18dc17c8a110c6e 0x8fe11f8392807f))) (q (q (w 0x8fa120c63705f2 0x8fe31b82f90112 0x8fc0f280950481 0x42a01fc03f0bb6) (w 0x10e40a441e58112 0x9063a78104847f 0x1aa123c4c100d5 0x27c0cd424994e6)) (q (w 0x93e2b7806a8337 0x8c44f786970151 0xcdc06e80d71292 0x6b64a481ac8153) (w 0x14ca129c86100d5 0x8c42b980d9033a 0x2a6054855501ae 0x1aa06cc74f0f75)))))) (q (q (q (q (q (w 0x110c0a4419d8392 0x95e0cb806a8393 0x5fa054c2990151 0x191a084c109020e) (w 0x98e2f8854101d6 0x179c29b80eb0c79 0x9a6353806a81d7 0x2a406b86c101b5)) (q (w 0x6b4074817a84ef 0x9dc3a680bf0832 0x8aa054c0d70152 0x252406cc24101b2) (w 0x112c0b780a501de 0x426088810881df 0x632071c1f501c5 0x4460a884bd029a))) (q (q (w 0x35c11887e701c1 0x33c049855a81c3 0x15dc07080dd0ada 0x8406b81bf0462) (w 0xb9410e40dd809a 0x3742f487a9037e 0x37606b8021009a 0x17a43dc82d30f51)) (q (w 0x37403540e181ae 0x384054811f0192 0x38607a82d281bb 0x1b7438582090ad9) (w 0x3741ce82f90c3e 0x386070853901ea 0x12e43ea81d313ad 0x3d410d88fd02ce)))) (q (q (q (w 0xd4414c862e829b 0x3841a7814d0cca 0x5361bc80e681c3 0xe620a8c1710ccd) (w 0x8c42bb416781ba 0x59e0b38a8506fe 0x5be18e809f0691 0x57a0b8c1cb0041)) (q (w 0x98425e415f809a 0x15b401d80d105a2 0x239c18884cf06ee 0x6dc010811f069e) (w 0x5ee0268607038a 0x199c118834b0aed 0x38406e817b0466 0x27fc11789d682f7))) (q (q (w 0x174c24d88210b92 0x59c1a7806b023e 0x1e14035416782f6 0x9420bdc11f02ce) (w 0x22c317817b009a 0x156c08f85d30112 0x7ec0b8417b81c2 0x1e140bd806b02e3)) (q (w 0x3842ad81670cca 0x522070c11f0ba6 0xf7c059415782ae 0x4ea0b3c25f0b76) (w 0x48c518810b035e 0x5ee183806a8277 0x167a0d6c9530ba9 0x8cc19241cb84f2))))) (q (q (q (q (w 0x7ee18b82fe83a7 0xbd403985150279 0xe641ce82cb06f6 0x15940ae812680e7) (w 0x18741c88658824f 0x86e55e8528827b 0x64e12e81930a65 0x87648785b10c49)) (q (w 0xda40e384210495 0x92e03a80fc8483 0x19aa0c3c1870a3d 0x7ba10ec5b1043a) (w 0x224081425f8876 0xfe01f854084c3 0xa220f1c36103c5 0x9de13f828106c2))) (q (q (w 0x9ee189835d07b1 0xc6c214812f06e1 0x4bc13884b484fb 0x522097c31b0852) (w 0x37431f40cd819a 0x386070863e81bb 0xe720dac1b50aa9 0x6f2048c0910d26)) (q (w 0x5c205ac12d016a 0x7742a8412d8116 0x4940a441bd8e8e 0x17e02f8148824b) (w 0x58a032c16d00c9 0x5740a4416382da 0x16e02d814882bb 0x5220c0c1810291)))) (q (q (q (w 0x5b409b417d82fa 0x9c60b68482826f 0x522143c16d102d 0x5b44814289897e) (w 0xa8e3ce8148853f 0x13fa152c4e30291 0x5b445642b382da 0xaee0b6832a856b)) (q (w 0x6a20c7c16d031d 0x1c740a441a982da 0xb160b687a68587 0x522164c16d0b21) (w 0x4e40a442cb9416 0xb3e1d581488273 0x522168c6c70291 0x5b436642d38856))) (q (q (w 0x6ae0b681aa85b7 0x52204cc0990291 0x131c0a440d381a6 0x8860b6822085bf) (w 0xe2a172c16d15e9 0x5b414b42e782da 0xba648a8148852f 0x522011c0230291)) (q (w 0x7640a44087810e 0x6860d0814883b3 0x522029c0530291 0x5b40f14127824e) (w 0x526286814882db 0x3420f1c0a905ad 0x2a406b80cf0fc6 0x6d60da862885af)))))))) (q (q (q (q (q (q (q (w 0x46c141827b0155 0xa0e0fa80f084f7 0xbae2f586d30bbd 0xaba178c5ef0bc6) (w 0x3cc2c142af8cf2 0x476140811c85e7 0x17ac295830108d9 0x12417d83dc8503)) (q (w 0x199c2a08a27083e 0x1ce147807285eb 0x15ca08ec2850239 0xa1620c858f0896) (w 0x5b20c2c1850aa9 0x254069416d87be 0x15540ff842e81a7 0x1a1429980d3115e))) (q (q (w 0xf22069c64508b2 0x7fe0c589530f86 0xdd418e803b0185 0x2242103c0b3040e) (w 0x2b5c03542f98d76 0x171c37a839085f7 0xc16095829085ff 0x209c0eb80e90509)) (q (w 0x25e405f80db0182 0x7b2060c0d715fe 0x8441b28a6d05ca 0x2bfc22580e483af) (w 0x39606b8419017e 0x7b61bb828709d1 0x1f2201fc03f0cbd 0x226c115828909aa)))) (q (q (q (w 0x8a611484c4850b 0x51a143c2ff0ba9 0x189a092c20f024a 0x51a01fc647007e) (w 0x55c0be825b040a 0x60415c4125824a 0x5143e482850b56 0x55e043820d0512)) (q (w 0xd4445e82df024d 0x654100417d810e 0x8741bc850b02fa 0x3f4119823f05e2) (w 0x17c0844181810e 0x177404480d50586 0x60423a832102fa 0x3f40a284710d42))) (q (q (w 0x55c1068587010e 0xc3c16f81bc8213 0x21c07e87c9080e 0x19c0474181841a) (w 0x416181270112 0x8cc11f82870302 0x5f401081450d42 0x55c1068109038a)) (q (w 0x1d92033c08701fa 0x5f403384750742 0x1a842388109038a 0x8342c3808701fa) (w 0x6d2033c14502ae 0x8fc3208193059e 0x178c37c8619051e 0x172c31e80cd0c8a))))) (q (q (q (q (w 0x21c07e814500ce 0x8c40e84067841a 0xa942c7810d021e 0x344237805f0342) (w 0x35c0a482d10596 0x34a033c20d00ce 0x178c04386290d42 0xb4c0188619023e)) (q (w 0x19c04c8145047e 0x19e07280da8063 0x1412047c0870491 0x8c09c80b1015e) (w 0x76402d81490b06 0x71420382e90586 0x21c0478021009a 0x7ca011c20d0062))) (q (q (w 0x3fc11480530546 0x34416f8233047a 0x17c06a87c900e2 0x21c00185ab0966) (w 0x1ae419240538002 0x92401080530742 0x17c16f80d50112 0x51410685870046)) (q (w 0x21c53980fd0062 0xc9c029802080b7 0x8342c3802300d6 0x29cc018805b028a) (w 0x8e412d4023810e 0x352029c217046a 0x574092805b8fee 0x34161899680bf)))) (q (q (q (w 0x8c04c805f0456 0xc9403540238062 0x17e26185f08063 0xa42011c1c90045) (w 0x3f2038c22d045e 0x22142f8408788d2 0x23e2f485eb0bbe 0x17542e5890f0b8d)) (q (w 0x176c10d85ca8133 0x1862057c5d50ba6 0xc2408540b185c2 0x1e1c01140cd8b82) (w 0x39609d833e81a7 0x243c084c2b70a11 0x4ac0a3410d8b26 0xfa4439410f841e))) (q (q (w 0x496107892b028e 0xd3c0f88223028d 0x1e2093c39112a6 0xf4412c40798476) (w 0x18a2050c0a104e2 0xa6c1d84127824e 0xf411541398262 0xb1209dc7c906ee)) (q (w 0x5160118209132e 0x97a0a4c11f084d 0x8440a341578932 0x46c0b7826a828f) (w 0x231a08dc0fd0552 0x46c181826f031e 0x6c032411b8046 0x1920aec0d1019e)))))) (q (q (q (q (q (w 0x25c01980d50d96 0x259c09b40338046 0x8440a3858d024a 0x3fc0e3803301fa) (w 0xaac21d811b02ba 0x8c026823d1006 0x6a401e83748067 0xb6c15480b30bda)) (q (w 0x12c0d4411b8046 0x46a092c02301a2 0x10ec01183ad02da 0xaa40d4411b81fa) (w 0x4de01182210b56 0x185c31881270bc1 0x43c1328136824f 0x7e208dc11b0876))) (q (q (w 0x35209bc11b0066 0x51e15d80a70f1a 0x5be1c8834f03fd 0x18c42f0862905ee) (w 0x46c09b81470c2e 0x1834055411b8046 0xb6c08e80b30352 0x8c1d6816d0046)) (q (w 0xa7a055c0fd0876 0x2ac00080030382 0x2ae21d82370046 0x4e445a814f15f9) (w 0x99409380a10fa6 0x8c21d80ab021e 0x26c07c80ce8143 0x5bc314409b814e)))) (q (q (q (w 0x26c30b86310bc2 0x46c0e180a103f2 0x1b62019c0230066 0x4940d480f30096) (w 0x250406a409b8046 0x1fa050c02300ca 0x55c01940ab808e 0x152c18486b88167)) (q (w 0x3e619a85e304f2 0x3e208dc9350455 0x9ac00884d70f0e 0x2cc01984990046) (w 0xa0c2ea411d885a 0x1d9c07c87870aba 0xcc24c8023023a 0x57c019411d8166))) (q (q (w 0x22a407f411d823a 0x574032826b047a 0xfa412d41378046 0x8dc08b80d5002a) (w 0x3fc1668093038e 0x56c11e880309d2 0x57409b80030bda 0xcd40f78023085a)) (q (w 0x47418580330932 0x7b44cb8294802b 0x8c57c80230556 0xcd4059801500f2) (w 0x3f412b80158066 0x175450985d28067 0x126c2e585690bb6 0x3f4077843b0066))))) (q (q (q (q (w 0xbcc0684033802a 0xca03cc04b01aa 0x4640b1403382ae 0x2ce16285ed0382) (w 0x8c032893104d5 0x28416240ef885a 0x126c05740a18046 0x54026867900d6)) (q (w 0xce21d80330046 0x25942ed8aa70a25 0x29fc26085f50c8e 0x3e417780af81fa) (w 0x4426b825701fa 0x2bc035411794fe 0x45c13587670552 0x29fc00a8023085a))) (q (q (w 0xcc53f81ef0066 0x4660cb81f8822f 0x5408c8247007d 0xce08b803314fe) (w 0x2a9a08bc0610bd5 0xfc17b847d05fa 0x1db40cb86270c8e 0x5412f806b0982)) (q (w 0x85c07f41198066 0x1f4c02580390796 0x12e08786ad0d22 0x18c421d89090c5d) (w 0x117c31486370c2e 0x117a025c4990096 0x7ac0f88953016e 0x12c0dc8011013a)))) (q (q (q (w 0x53c47981268097 0x2bf42c6801f0762 0x12c00080030262 0x126401980150046) (w 0xbdc17140158232 0x14f42978adb0c7a 0xcc08c8497002a 0x5200fc441002b)) (q (w 0x7e00f8a7f0406 0x21143e984410575 0x1e0038023014e 0x1c02a844103cd) (w 0x9aa003c015003e 0x37c06d807909ae 0x34400d80a9047a 0xdda00ac0d7019e))) (q (q (w 0x1f416d822b081a 0x8c2b5826b1282 0x33c068801b0152 0x4a00fc00701ae) (w 0x1bfc02c8419011a 0x34400d801f0067 0x7e00380d7019e 0x7c04a80c10831)) (q (w 0x1e00380d7019e 0x15bc135842d03dd 0xef2025c007003f 0x15604f819b063a) (w 0x562060c00705e1 0x194454410f8316 0x30208cc00909ae 0x4640088007021e))))))) (q (q (q (q (w 0x15407e40c18046 0x21a025c04b0182 0x17bc03080d5014a 0xc2f585e30202) (w 0x24c05580d480ab 0x8c02a818b021e 0xc2f68155000e 0xaa415740558096)) (q (w 0x1904003804b0046 0xe3c2ee406180aa 0x1fa055c56f010f 0x2ac3b38679039a) (w 0x190403080fd0df6 0x8c2f6815500aa 0x12e003804b0006 0x80a02ac7971261))) (q (q (w 0x12e003804b0ade 0xc12030c953033d 0x27449182370476 0x1342f8817303b6) (w 0x52403580b70982 0x1fe025800708ca 0x9b415589970235 0x2760268023032e)) (q (w 0x46c115804700b5 0x8c04e8173132e 0xaac28e405b809a 0x16c0c580430022) (w 0x10e01184c1009a 0x151432282f705f1 0x5ec053806b091e 0x1fc021800700b7)))) (q (q (w 0x1c02182fb0096 0x512021c07f0096 0x10e0258043087a 0x1e244e2823d1295) (w 0x185a00ec01d032e 0xb841ce862506a2 0x7427482b70162 0x9bc06787730006)) (q (w 0x16c05180d5008e 0x28c3b9826f0386 0xc00e821280b7 0x1ac31081c3008e) (w 0x33c137805b15ae 0x10c051877301aa 0xec04b000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,98967590600839),(3,1121528261631279219),(5,98967590600843),(6,136901480046743),(7,98967590600851),(8,16107331696),(9,7084207329024163233825),(10,9334926305190074015777),(11,14161666199),(12,8188223543),(14,1080970576082657312),(15,9150458858953004597363),(16,15704932475),(17,1589294),(18,74961739712802313072959602),(19,9187577556224219463794),(20,12214255649),(21,4464575984431777832985),(22,8188125239),(24,1135035759159328792),(25,62568995435440327363706913),(27,118209714733110),(31,9298194958725479006332),(32,128656753475699),(34,111057184686112),(38,15704481907),(39,35737282281489),(41,12282298525),(42,118211392749715),(43,1035933475599474752),(46,1085473624411078809),(47,1135012667468898368),(48,594280738806774690851827605536),(49,3283912302273648320526),(50,7600707155339020124207),(51,7084373966608958758945),(52,32342566095827116572925969),(53,999542),(54,869296444452053131),(56,12953387175),(57,20771581040754003897939502760897142816),(58,8187994167),(59,1080963974315245655),(60,117659959173259),(64,14429610098),(65,819735406262214710),(66,1035928528602734689),(67,4868228960994235861581198168612896),(71,623994323983012609881729925168),(72,594280739987501462991856738336),(76,8855364996965555683360),(77,626468389934930136846432346246),(80,8634004074681601179782),(84,1761313),(86,12281856078),(87,623991300930593804863390310515),(89,8633895961901862379567),(90,343040186883755879259677284262156373254176),(93,136901479964807),(94,510089329938044392780948045871),(95,105563317084184),(97,968354193495605302),(99,74961001311562375147143200),(100,1053959972763656298),(101,8389574763),(102,475423986818720162185497428006),(105,106660211728416),(108,968356942811578502),(109,105563586494497),(110,15704342561),(111,105563586428961),(112,15705055338),(113,4353724365610353369110),(114,292184982321294113260064595990),(115,14765711474),(117,1035933477075992609),(119,581896805827865372281996886131),(120,4362534944),(124,569514684835354542863547031616),(125,124258908258418),(126,14362787926),(128,8855365002463449587776),(129,531455546046693398),(130,873792345753075846),(131,873796743799586950),(132,761931),(133,531454995955236886),(134,508960089508675598),(136,75263602129241702866690182),(137,131955824672880),(139,1080969473484251200),(140,927825645743947823),(141,801676471021461518),(143,1581239),(144,15704973435),(146,76473192040638089809502342),(148,76169447804081804922970127),(150,70726698891498371206799385),(151,76473745605120128278085746),(153,100067437764751),(154,14832345230),(157,128656954998962),(158,72544035606949261717733408),(159,100617193595030),(160,12282151026),(161,1121514514984124530),(166,14429339741),(168,9298212922540547719265),(169,616563962963247941515067539570),(174,927829493833351215),(179,9335174024612338483314),(180,1035927976296177703),(181,1135043461646278768),(184,70726698891498369059069974),(186,623986462939540743649944535072),(187,16174719090),(188,626472924144713527747822157938),(191,9298276030114096889970),(193,9335174030109561127026),(194,684613670256779296),(195,97311141519392),(198,75264192533143952200892568),(200,74961887138119616733831215),(204,16980402344),(206,16643997751),(209,9298212935736029659259),(210,85772108693537),(212,76473192040630392691146799),(213,1080969475833339951),(214,72542264084485346488082464),(217,76473745587108476802629746),(219,15704957051),(221,12282388594),(223,12013690994),(225,131955220938833),(226,128655880773755),(227,1121515617918664857),(229,4665484109443462037040228492304409),(231,9150666030035837517881),(233,1053948425878331416),(235,616566985831221806749401137199),(238,69519949927279535533473871),(239,648580474050527246),(241,704545),(242,680108418610380838),(243,126458199490675),(244,117659958984819),(247,15704440947),(251,74962256289195867029110840),(252,126456052007027),(253,136904366006386),(254,4612122915422146371609),(259,76472491091403578107019318),(260,1695883),(261,510086307918688286936800813088),(266,12415672352),(268,594280739692317511422292131887),(274,8322285632),(288,76473745627639225120923762),(289,1135035761172635702),(290,720632571067236431),(292,126458199982202),(293,117659958984759),(295,136351656657011),(296,14429634674),(297,126456052007008),(299,138552894472307),(302,35737886392352),(304,680108418677530674),(305,1135012668878323745),(306,16979918987),(308,136354878374010),(309,7158156436005098406003),(311,10067517575),(315,1121523315238314098),(317,5111783787106052168654104531845235),(318,76473745654659724179161202),(320,594269252609549336164119871535),(323,614090802930859799233442529312),(325,1085484072456175761),(326,124259243802738),(329,106662426919046),(331,534855083486272515170798485551),(332,14429986969),(334,963883583378350214),(336,14430060658),(339,9335174016363585175666),(342,9150449851753615007760),(344,9187514494833447780466),(345,1099006961804787759),(346,1053936882281472047),(350,9150620988537978757167),(352,1053960524130238578),(354,128654806958127),(356,8633950000699075870767),(363,100065759871009),(364,1139547610090717298),(365,128656686080047),(368,43985767317518),(371,72544035606972351394799663),(373,594273485620787398545609588768),(374,14429905010),(375,549504033309073455),(378,623992507273499916065732829231),(390,1116998272919207993),(392,968389930576674995),(395,14295916658),(397,14430134386),(399,563003285641076761),(402,1135035759159369752),(403,138554169581664),(414,4612231007314452414493),(417,10537345171),(419,1135035762783248462),(422,9150553451042148909206),(427,909789253646016544),(437,1053968765031506022),(455,8855256894083166822423),(456,508960090113040416),(458,128107534688406),(461,53332488618016),(463,1139547610090496114),(464,76170960747889306324623431),(466,1121520566459342962),(471,508942495175229478),(479,105561304514607),(480,995357646566055968),(481,1139547610694828146),(496,1139547609419292786),(499,436899746691678225),(505,139103388999794),(508,62265066808017147323080719),(511,4665404854681074819274392650301462),(515,873796743262683250),(519,124808731189362),(524,105563317993505),(525,4169256924873861890073),(529,7896035226495579250803),(532,139104933027954),(534,129204831215731),(536,9298217483318403915915),(547,134704335839346),(551,62129655382064),(560,10067517579),(573,129204898324594),(576,1139534964968824946),(578,1135043461243691128),(599,13557194866),(601,136904365744242),(603,136354006147224),(616,134155586953330),(619,10268860561),(623,134155586691186),(624,101167352037490),(626,9298280536463375671411),(628,117661301358707),(635,8486322008206566809616),(643,55011880739628707838959670),(647,8486493184035741163654),(651,1035908187906162790),(652,74962256181087482048905248),(654,1080944184179867760),(655,35737349513248),(662,544971292731129894),(674,1117005965272440910),(693,117657341878387),(704,9187537010630480781426),(707,15705358563),(708,927821796849270862),(711,80273610948704),(713,508960089509019662),(716,16645005533),(719,436896997308817433),(725,8634040110075824128115),(747,436896997979717657),(750,4353868498943659474966),(758,100066967830643),(828,1080969473349263407),(837,1117012018828288152),(838,657604169670852686),(850,136353804632183),(851,136354878374007),(854,14429905038),(857,109962371203209),(858,118211527385238),(872,10537107552),(881,13892845713),(882,1134992877870350369),(884,138552156962972),(885,963875885588340800),(888,1135024766056366199),(895,13892845707),(897,6715335499043998122038),(901,10738671763),(903,7084270384366748745792),(917,1116998272918937664),(947,10268844167),(952,1458349),(953,13892763783),(958,14430101639),(959,4169428084752130891790),(961,1135023668424442012),(970,463901001410535438),(972,927847086018904097),(987,563012083009585200),(996,128656954998922),(998,1116998273120706712),(999,1720525),(1003,15772303499),(1006,12282232979),(1011,10738606219),(1017,1103503417626951836),(1019,873798944500670602),(1037,968379483135492160),(1039,129207851696306),(1074,1121502421430042769),(1086,15772041355),(1087,68727597850716),(1094,1974499),(1105,563003285909995552),(1109,106114684625049),(1118,136353804386393),(1133,594273485251992128659263070255),(1144,72543150100227313032085551),(1147,1720413),(1148,15772385419),(1165,1135035758622498832),(1178,770151273629868046),(1183,100616723816599),(1184,873796744135131270),(1188,14429716627),(1193,508942495779250208),(1199,8855473083357954695207),(1203,101167351849095),(1212,12282232985),(1249,4353895502396998934550),(1253,1121521114201645228),(1263,8486430115490425069607),(1270,47153494062834282639663137),(1298,12282405030),(1301,1135039063197180016),(1302,1135012671294685340),(1307,4169401057656271274009),(1315,9187577548526832779416),(1324,7600923328665922953231),(1337,126458199982199),(1339,1121530463137374361),(1343,126456051982451),(1363,9298122867041077305433),(1368,1117024663345487984),(1381,1116971880411979792),(1404,1080992568866095151),(1410,623994626214584615929455706284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x164c322887f0da1 0xdcc15b837911e2 0x46403e80db06ee 0x1c011856b04d6) (w 0x34400d80470152 0x5ac00e80d7019e 0x1e00e8007002a 0x1f744bc8067022d)) (q (w 0x1a00ac0d701a2 0x34400d80150066 0x1e00e80d7019e 0x1bc0d384550319) (w 0x8f41c3827a803b 0xa2c00e4033886a 0x25c088803301fe 0x35406883410626))) (q (q (w 0xe4274837706ea 0x17b4135803d006a 0x38c2a8401d800e 0x10cc16d403393be) (w 0x7400380230087 0x12e216826a803b 0x1a00ec01d003d 0x76011801d0086)) (q (w 0x2cc00fc433000d 0x7400180010046 0x1ad41ca8456803b 0x143c103813f09b6) (w 0x10d40ea80a70d5a 0x2142ee86348087 0x99402181e680b7 0x8c16d804d0352)))) (q (q (q (w 0x2e44b34043886a 0x354067829701fe 0x4051826f0b56 0x74003823d0086) (w 0x10e011801f05b6 0x2b2a03fc43503ad 0x134035854507ce 0x191443f8646810b)) (q (w 0x31407f807f010a 0x118401d837506f2 0x29c35680c3019e 0x16a03fc2db03aa) (w 0x614322405b886a 0x22f4211805b0bc6 0x25449f81e1001a 0xf406a822b0112))) (q (q (w 0x1fc2d584e90ad6 0x2ec029400d85b6 0xe5409f8b0480a7 0x1a2c1b682270f9a) (w 0x2e407f8053096e 0xa5c18981b112ce 0x16ac16280d5019e 0x4051826f0f92)) (q (w 0x8c16d8043001a 0x3600f801d000e 0x8c10489410589 0x3421b8006803b) (w 0x3614780e4800f 0x78c24c801f03dd 0xd0c0094007800e 0x6c02c80df0832))))) (q (q (q (q (w 0x35c37f80cf01a2 0x3bc07b89488027 0x64200fc11f0096 0x23dc00788650a32) (w 0x3dc067807d045a 0xb9a021c023023e 0x8c40578043016a 0x47c07e84990466)) (q (w 0x10ec2198023000e 0x12c1178119003e 0x7e003811f0046 0x3dc06880190105) (w 0x8b40054019823e 0x93c272822f0087 0x47c11980190142 0x7e4003801f009a))) (q (q (w 0x1c00f804d023e 0x35407b80648033 0x64004809f1292 0x1340f480070046) (w 0x26003811f003e 0x10ec53f823304ad 0x8c00180010166 0x66003811f0012)) (q (w 0x7e07b805101a1 0x10ec17380af02e9 0x3f424c82330386 0x3d400c8433023e) (w 0x24000801f02ba 0xc05980070046 0x47c01180090002 0x6621e8009800e)))) (q (q (q (w 0x741628055020d 0x1363be80230412 0x102028c0f70dc5 0x24003811f0032) (w 0x15f418f85608013 0x22f4372887f0c8a 0x8b447b800f10ca 0x8c40ae811900fa)) (q (w 0x8c216822f0096 0x6c0548233023e 0x35c00380cf01a2 0x4cc455400f8012) (w 0x66068811f00e2 0x78c24c800f03dd 0x8c40d2400f8012 0x8c44f6868c8083))) (q (q (w 0x1bfc0288041011a 0x34400d800f05ba 0x2406b8007019e 0x189c17a866c800f) (w 0x8bc43280048013 0x342ac4005845a 0x6ca006c02303ea 0x5e4523800f8332)) (q (w 0x4bc1a6401b8852 0xfcc24080210622 0x206a020c0070b0e 0x1c18d82510fae) (w 0x2a41e080e68097 0x177c029c0070226 0x9440d781e480ab 0x127c0654059851a)))))) (q (q (q (q (q (w 0x9f421a85f10bce 0x1c02585e900aa 0x10cc21d81f68097 0x177c1c8811280ab) (w 0x178c2f7835b0152 0x534451405b8a96 0x19605480070be2 0x1ac020808902e1)) (q (w 0x15402d8065086a 0xc3439585ef06b6 0x17042a580070096 0x10ec07c40418bc6) (w 0x12e02080fd0dd6 0x1562a585d70bc5 0x1e416b80030591 0xe00380230832))) (q (q (w 0x15408084350395 0x3f42e0804b0006 0x1062a585e30082 0x12e33c8a590f29) (w 0x10202ac11701a1 0x50202dc00705da 0x1c0dd822b0fee 0x6c3b889ca80cb)) (q (w 0x1c0dd839f046e 0x5401e835680e3 0x1c0dd822b00ca 0x178c02085df0bd6) (w 0x10d4090805680ff 0x16c2f0807f0866 0x29406c40418082 0xc6c04082510fae)))) (q (q (q (w 0x8ac023893480af 0x15a02dc02301aa 0x3a405f4057800e 0xeba03fc04101a6) (w 0x8ac0aa807f02d2 0xffa03fc0410046 0x254a040c3530836 0x8c0408549001a)) (q (w 0x172a006ca7301fa 0x34040c5550836 0x10403f807b05ae 0x38a03dc0890046) (w 0x17542ae807f92be 0x104011808900f6 0x18c1c8407b94e6 0x35c07e82f7001a))) (q (q (w 0x35402380230102 0x1fa006c0cf01ae 0x342ea855d071e 0x3f4020802300f6) (w 0x236c30c400d94e6 0x104011843b001a 0x14c040400d80ae 0x1c08980a90046)) (q (w 0x44c054820b0082 0x14e0118041000e 0x1f3c01d81350f05 0xc6c15080e70582) (w 0x8dc10a801a80c7 0x14c00180070082 0xc9403a407b801a 0xbba03aca370a92))))) (q (q (q (q (w 0x172c193807f8942 0x171c1a3807e8103 0x1da03ac08100ea 0xc03d80751456) (w 0x3f40118041001a 0x21c320407580a6 0x1a9400188bd12a6 0x1d4186805301fa)) (q (w 0x360208023001a 0x10cc13e82b100c5 0x772029c007086a 0x87c18783e1069e) (w 0x6e07e801b05b2 0xc403583a10b3d 0x176c1a980728063 0xc42e685490ba2))) (q (q (w 0x3f40bb888d0036 0x14c53984330006 0x6e0068007086a 0x15442e3808b0065) (w 0x29cc07e80230036 0x3421a804100a6 0x5a404580e28037 0x29cc00d85550b96)) (q (w 0x8c21a805301fa 0x3200dc00d0082 0x6dc0124031886a 0xce03580258042) (w 0x10cc01886a70b0e 0xc600d800d000e 0x1554322802b0c79 0x10cc00640538046)))) (q (q (q (w 0xc340788040801b 0xc400680030036 0x1ac4a98ab08007 0x99409584e103e2) (w 0x484011800700e2 0x6ac017806e801b 0x93413f82d5022a 0x137c2c3800d071a)) (q (w 0xc5c06280ff0fe6 0xd409d837501a2 0x11ec0b2803d056a 0x8ac00a82ed0002) (w 0x6ec020802300ca 0xdd2006c0070006 0x194115803d0b32 0x10d42c384df073e))) (q (q (w 0x1c00181bb0866 0x1acc0c3806e802b 0x28b413f82d5144a 0x344062838d01fe) (w 0xad401a831706ea 0x8ac09d8165007a 0x8c00381bb00ca 0xc00680150866)) (q (w 0x1f74033400d8082 0xc020800d01ae 0x3440b282b48007 0x10f4001400d8456) (w 0x179c01585ee802b 0xa00dc54b0b82 0xb42f3402b8882 0x10a4268402d8b82))))))) (q (q (q (q (q (q (w 0xc60d68022805f 0x33201ac4370005 0x16416280fd035e 0x2b42e080230412) (w 0x48c003800305ba 0x2b42e085e7093e 0x542c3802305ba 0xf600380030056)) (q (w 0x8c10487730351 0xb6415980170083 0x1c2c380230852 0xc9420d8a2a802f) (w 0x29cc03580598486 0x2b410482c90efa 0x1c21b802305ba 0xac00a803d002e))) (q (q (w 0x1df420340178006 0xf600380210412 0x1a9c00d80fd00d6 0x1c00182dd015a) (w 0x54011802b002e 0x6bc13080408037 0x8c0308021038a 0xac00b86a7061a)) (q (w 0x1c00182dd015a 0xd601a80150036 0xd400d830d0061 0xc16e80ad002e) (w 0xc60018437000e 0x2b4011843700b1 0x6c003800305ba 0x5c13480150062)))) (q (q (q (w 0x1c16e80ad0056 0x6fc16b40178006 0x2b4006c023001a 0x35c003800305ba) (w 0x197a001c015002e 0x1f3c0a9401586d6 0x5e00382770636 0xb84023812901a1)) (q (w 0x28ac02282f7056e 0x8cc1128aa70c4e 0x10d407084c3002e 0x95401184410876) (w 0x111c1b9401b8006 0x7ec013838d0456 0x9e20482bf081a 0x7c0e1839b05cd))) (q (q (w 0x160443e822b020a 0xdd41bb84af06f2 0x10f41188023004e 0x3f411980070866) (w 0x6c02b8003023e 0xf40978062803f 0x9e003858703f6 0x74c00a808b1385)) (q (w 0x6bc013823301fa 0x8c00d801f0042 0x562738003023e 0x5fc00dc1af0215) (w 0x1c11684090116 0xc011813d0246 0x10ec2738433008a 0xc08f80fd0466))))) (q (q (q (q (w 0x7e00a8057117a 0x158c2b0833d0a85 0x3f41198231003e 0x5402b8003023e) (w 0x47c07e843b00a6 0x10f400a80570006 0xc940b88484803f 0x1c12880890466)) (q (w 0xc00f801509ce 0x74c0968484804f 0x139c08f823301fa 0xc00a801f004e) (w 0x10ec02b8248802b 0x7e00a8003023e 0xc08f80170495 0x1340314017802a))) (q (q (w 0x161c01783a5000e 0x9e003801f002e 0x14cc31e80690c31 0x2c164402b816a) (w 0x3dc002822f10ca 0x5411880230056 0x7c2c384b301c2 0x29cc07e8233000e)) (q (w 0x5c001811f004e 0x42c0918090800b 0x1dcc0d7808904a6 0x82402882c9058a) (w 0x5c08f802714e6 0x10dc00a8023003e 0x6740038003000a 0x1c01b4005802a)))) (q (q (q (w 0x2e0028003023e 0x8cc07e81fd0bb5 0x15a42a485cb0016 0xc08f8231000a) (w 0x1f440f80fa800b 0x35c16b80cf037e 0x1c001811f000a 0x47c003800c8017)) (q (w 0x2c00280d70006 0x1c1f081988007 0xc00383c30482 0x29dc1c2800e800b) (w 0x8dc0b38429038e 0x60a005c003000e 0x8ec16c82a706d2 0x3600384b30006))) (q (q (w 0x3e4ef852d0c49 0xe6a00ac05f0bd1 0x12400bc1df0212 0x24c3b9401f8602) (w 0xae10481a3004f 0x7e193801f1235 0x3cc3b387e70345 0x28ac0158347003e)) (q (w 0x71400180230016 0xbaa00fc43b086a 0x25c04980fd003a 0x178c2f7811701aa) (w 0x94200ec1c50006 0xae0018007012e 0x18fc0ef83f5089d 0x972017c18b002e)))))) (q (q (q (q (q (w 0x62c0178049055a 0x10ec069801c805f 0x19e412e4031803e 0x40c04480cf01e6) (w 0x8c01885d5039e 0x840d784e70006 0x10d400f843b003a 0x1d9c3f3870e803b)) (q (w 0x17a42f8828101e6 0x7e01180030bc6 0x1ac250810d0e05 0x33c0688093008e) (w 0x22018c0fd0006 0x260c581510f6e 0x128406485070de1 0x3cc07681c30012))) (q (q (w 0x3f400180810062 0xb22004c02305b6 0x24013c209004e 0xac07e801f00ee) (w 0x7400180070046 0x1472004c43b0016 0x2e008876700f2 0x7401586a5077d)) (q (w 0x8a004c0230012 0x460018007004e 0x68a004c4350011 0x130c13180790ece) (w 0x37406b870b0152 0x37c3b3809a803b 0x35c38580a9047a 0x7e21d80030012)))) (q (q (q (w 0x10ec00f801d00d5 0x240f180290942 0x4457c40098006 0x160048023000a) (w 0x145c2c480470efd 0x1d9c079807901a2 0x163c07e800309ae 0x135c02b800b00f2)) (q (w 0x7600480030ece 0x7e2e0804b0bcd 0x1c1fc84070235 0x9e01180030232) (w 0x58420784db0821 0x21f43eb82c711f2 0x11c00b80c68057 0xac013809301aa))) (q (q (w 0x70c33c8003000e 0x15c07e82e7003e 0x2400e8023000a 0x70c02b80fd0432) (w 0x5e0048023003a 0x16c115808d0209 0x7600384070006 0x49200bc43d002d)) (q (w 0xc079876709ae 0xa1c017800e804f 0x6bc07e82e70432 0x7c15e8021004a) (w 0x242c380070386 0x8c0028017004e 0x2a002c0170022 0x2e00180070226))))) (q (q (q (q (w 0x1d9c07987e70039 0x86407e400f8006 0x62c00740178226 0x3cc26b800b00aa) (w 0x862005c0230006 0x7c02b80fd01a6 0x8c00580090386 0x34c00b400f887a)) (q (w 0x2400381c3011e 0x2c33c800f000a 0x1600780110046 0x3ac3cc81c30489) (w 0x35c0f180130016 0xb22002c009000a 0x3cc00380230fce 0x1421980030ece))) (q (q (w 0x3e21980048017 0x1c00180970285 0x5600a802c8023 0x54035804f1235) (w 0x340088a730046 0x24002800f0b0e 0x1c019400d8016 0x34353800f0b0e)) (q (w 0x2f42f340118012 0x13dc29640158bc6 0x3f400a85290a7e 0x24005800d0022) (w 0x3c01081af0046 0x62428f8022801f 0x4407e8015001e 0x1ac01180090016)))) (q (q (q (w 0x10dc004800d0d4e 0x6c1154005800a 0x57406880890072 0x4c24e8123019e) (w 0x3ac06b81e30052 0x8c004800b000a 0x1404a8140800b 0x8cc002c003000e)) (q (w 0x2e02180048013 0x33c049870b0525 0x36001800501ea 0x99c00c814b07a5) (w 0x3e001800501ea 0x128400780cb007d 0xa74218809901c2 0xdd413f840f06f2))) (q (q (w 0xec11586e906ee 0x1f9c005806d0072 0x8bc04980fd001a 0x47c067829901a2) (w 0x3d400382310012 0x2be2008c003000a 0x9fc218829d001e 0x8ac3748377081e)) (q (w 0x2c03680390076 0x34068822f0002 0x3d400382310012 0x1405480230006) (w 0x2c00640018022 0x3d4000805d045e 0x32000c003000a 0xc00080f50dfe)))))))) (q (w 0xe13a8001800a 0xdda000c2730001 0x10006 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577541 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1421,(R (R Z2722 u55 55) u181 181),Z4091⟩,⟨(R Z455 u77 77),(R u98 Z1736 98),Z2997,(R Z455 u77 77)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,(R u63 Z3271 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1171 119),(R u109 Z2361 109),Z3982,(R u119 Z1171 119)⟩⟩,⟨⟨(R u65 Z128 65),Z1442,Z2787,Z4110⟩,⟨Z554,Z1796,(R u63 Z3037 63),Z554⟩,⟨Z917,(R u109 Z2109 109),Z3895,Z917⟩,⟨Z1224,Z2488,Z4016,Z1224⟩⟩,⟨⟨Z275,(R u94 Z1539 94),(R u127 (R u119 Z2849 119) 127),(R Z4137 u112 112)⟩,⟨Z671,(R u109 Z1887 109),(R u63 Z3125 63),Z671⟩,⟨(R u82 Z998 82),Z2200,Z3917,(R u82 Z998 82)⟩,⟨Z1285,(R (R Z2616 u55 55) u179 179),Z4035,Z1285⟩⟩,⟨⟨(R u79 Z344 79),(R u94 Z1644 94),(R Z2935 u185 185),Z4158⟩,⟨Z792,(R (R Z1982 u55 55) u167 167),(R u63 Z3233 63),Z792⟩,⟨(R u93 Z1069 93),Z2257,Z3938,(R u93 Z1069 93)⟩,⟨Z1370,Z2682,Z4068,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1426,(R u119 Z2738 119),Z4095⟩,⟨Z512,(R u98 Z1742 98),Z3015,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2059 u112 112),Z3328,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,(R u109 Z2365 109),Z3994,Z1190⟩⟩,⟨⟨Z184,(R u94 (R u93 Z1478 93) 94),Z2794,(R Z4115 u112 112)⟩,⟨Z558,(R u98 Z1828 98),(R Z3093 u188 188),Z558⟩,⟨Z951,(R u98 Z2151 98),Z3901,Z951⟩,⟨Z1229,Z2537,Z4021,Z1229⟩⟩,⟨⟨Z310,(R u94 Z1545 94),Z2859,Z4142⟩,⟨(R Z719 u77 77),Z1901,Z3183,(R Z719 u77 77)⟩,⟨(R u82 Z1008 82),(R (R Z2219 u111 111) u123 123),Z3923,(R u82 Z1008 82)⟩,⟨(R u82 Z1323 82),(R u119 Z2627 119),Z4039,(R u82 Z1323 82)⟩⟩,⟨⟨Z383,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z4162⟩,⟨Z796,Z1988,(R u63 Z3239 63),Z796⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2269,Z3944,(R u94 (R u82 Z1119 82) 94)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2693,Z4074,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R Z2751 u125 125),Z4099⟩,⟨Z542,Z1777,(R u63 Z3023 63),Z542⟩,⟨(R u82 Z903 82),(R Z2089 u45 45),Z3641,(R u82 Z903 82)⟩,⟨Z1200,(R u63 Z2390 63),Z4004,Z1200⟩⟩,⟨⟨(R u1 Z207 1),(R u94 (R u93 Z1529 93) 94),Z2805,Z4120⟩,⟨Z598,(R u98 Z1839 98),Z3113,Z598⟩,⟨Z963,(R u98 Z2160 98),Z3907,Z963⟩,⟨(R u93 Z1262 93),(R u34 (R u18 Z2557 18) 34),Z4026,(R u93 Z1262 93)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1562 63),(R (R Z2884 u55 55) u184 184),Z4148⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R u98 Z1936 98),(R (R Z3200 u30 30) u190 190),(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1012 82),Z2229,Z3928,(R u82 Z1012 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),(R u119 Z2639 119),Z4044,(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z403,(R u98 (R u65 Z1689 65) 98),(R (R Z2964 u123 123) u125 125),Z4166⟩,⟨(R u79 Z806 79),(R Z2006 u111 111),(R u63 Z3246 63),(R u79 Z806 79)⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3950,(R (R Z1153 u55 55) u151 151)⟩,⟨Z1394,Z2700,Z4078,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1438,Z2767,(R Z4105 u112 112)⟩,⟨Z546,Z1790,(R u63 Z3030 63),Z546⟩,⟨(R u82 Z910 82),(R u109 Z2097 109),Z3765,(R u82 Z910 82)⟩,⟨Z1213,(R Z2458 u176 176),Z4010,Z1213⟩⟩,⟨⟨(R u65 Z232 65),(R u94 (R u93 Z1534 93) 94),(R u127 (R u119 Z2841 119) 127),(R Z4133 u112 112)⟩,⟨Z610,(R Z1874 u45 45),(R (R Z3120 u123 123) u128 128),Z610⟩,⟨Z967,(R Z2191 u171 171),Z3913,Z967⟩,⟨(R u93 Z1273 93),(R u98 (R u82 Z2586 82) 98),Z4030,(R u93 Z1273 93)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1630 u30 30) u160 160),Z2912,Z4154⟩,⟨Z788,(R u98 Z1948 98),(R u94 Z3222 94),Z788⟩,⟨(R u93 Z1057 93),Z2240,Z3934,(R u93 Z1057 93)⟩,⟨(R Z1364 u155 155),Z2653,Z4048,(R Z1364 u155 155)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),Z2977,(R u65 Z441 65)⟩,⟨Z814,Z2020,(R u63 Z3267 63),Z814⟩,⟨(R u119 Z1159 119),Z2329,Z3957,(R u119 Z1159 119)⟩,⟨Z1402,Z2710,Z4082,Z1402⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1423,(R u119 Z2727 119),Z4092⟩,⟨Z486,(R u98 Z1737 98),Z2998,Z486⟩,⟨(R u82 (R u65 Z859 65) 82),Z2044,(R u63 Z3272 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1174 119),(R u109 Z2362 109),Z3984,(R u119 Z1174 119)⟩⟩,⟨⟨(R u65 Z129 65),Z1443,Z2788,Z4111⟩,⟨(R u79 Z555 79),(R u34 Z1802 34),Z3071,(R u79 Z555 79)⟩,⟨Z935,Z2114,Z3896,Z935⟩,⟨Z1225,Z2499,Z4017,Z1225⟩⟩,⟨⟨Z276,(R u94 Z1540 94),(R u127 (R u119 Z2850 119) 127),(R Z4138 u112 112)⟩,⟨(R u94 Z709 94),(R u109 Z1892 109),(R u63 Z3126 63),(R u94 Z709 94)⟩,⟨(R u82 Z999 82),Z2205,Z3918,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),(R (R Z2619 u55 55) u179 179),Z4036,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u94 Z1646 94),(R Z2938 u185 185),Z4159⟩,⟨Z793,(R (R Z1983 u55 55) u167 167),(R u63 Z3235 63),Z793⟩,⟨Z1072,Z2258,Z3939,Z1072⟩,⟨Z1375,Z2683,(R Z4070 u112 112),Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1427,(R u119 Z2739 119),Z4096⟩,⟨Z522,(R u98 (R Z1745 u66 66) 98),Z3016,Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2061 u112 112),Z3489,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1191,Z2375,Z3996,Z1191⟩⟩,⟨⟨Z187,(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z2795,Z4117⟩,⟨Z562,(R u98 Z1829 98),(R Z3094 u188 188),Z562⟩,⟨Z952,(R u98 Z2154 98),Z3903,Z952⟩,⟨Z1230,Z2538,Z4022,Z1230⟩⟩,⟨⟨(R u79 Z328 79),(R u94 Z1546 94),(R (R Z2880 u55 55) u184 184),Z4144⟩,⟨(R u79 Z755 79),(R u34 Z1910 34),Z3185,(R u79 Z755 79)⟩,⟨(R u82 Z1009 82),(R (R Z2221 u111 111) u123 123),Z3925,(R u82 Z1009 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2630,(R Z4041 u112 112),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z385,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z4163⟩,⟨Z797,Z1997,(R u63 Z3240 63),Z797⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2271 u112 112),Z3946,(R u94 (R u82 Z1120 82) 94)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2694,Z4075,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1432,Z2753,Z4100⟩,⟨(R u79 Z543 79),Z1780,(R u63 Z3024 63),(R u79 Z543 79)⟩,⟨(R u82 Z906 82),(R u109 Z2091 109),Z3661,(R u82 Z906 82)⟩,⟨Z1202,(R u63 Z2399 63),Z4006,Z1202⟩⟩,⟨⟨(R u1 Z213 1),(R u94 (R u93 Z1530 93) 94),(R u127 (R u119 Z2834 119) 127),Z4121⟩,⟨Z601,(R u98 Z1841 98),Z3117,Z601⟩,⟨Z964,(R u98 Z2161 98),(R Z3909 u112 112),Z964⟩,⟨Z1265,(R u34 (R u18 Z2561 18) 34),Z4027,Z1265⟩⟩,⟨⟨Z332,(R u63 Z1571 63),(R u119 Z2891 119),Z4150⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1937 98),(R (R Z3201 u30 30) u190 190),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1021,Z2230,Z3929,Z1021⟩,⟨(R u94 (R u82 Z1332 82) 94),(R Z2644 u123 123),Z4045,(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1692 65) 98),Z2965,Z4167⟩,⟨(R u79 Z808 79),Z2011,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u79 Z808 79)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),(R Z3952 u112 112),(R (R Z1154 u55 55) u151 151)⟩,⟨Z1397,Z2705,Z4079,Z1397⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1439,Z2768,Z4107⟩,⟨Z548,Z1792,(R u63 Z3031 63),Z548⟩,⟨(R u82 Z912 82),(R u109 Z2102 109),Z3794,(R u82 Z912 82)⟩,⟨Z1214,(R Z2459 u176 176),Z4011,Z1214⟩⟩,⟨⟨(R u65 Z233 65),(R u94 (R u93 Z1535 93) 94),(R u127 (R u119 Z2843 119) 127),(R Z4134 u112 112)⟩,⟨Z615,(R Z1877 u45 45),(R Z3121 u123 123),Z615⟩,⟨Z969,(R Z2193 u171 171),Z3914,Z969⟩,⟨(R u93 Z1274 93),(R u98 (R u82 Z2587 82) 98),Z4031,(R u93 Z1274 93)⟩⟩,⟨⟨(R u79 Z340 79),(R Z1631 u160 160),Z2932,Z4155⟩,⟨Z789,(R u98 Z1949 98),(R u94 Z3223 94),Z789⟩,⟨(R u93 Z1058 93),Z2242,Z3935,(R u93 Z1058 93)⟩,⟨(R Z1366 u155 155),Z2673,Z4049,(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1730 98),Z2992,(R u65 Z446 65)⟩,⟨Z817,Z2021,(R u63 Z3268 63),Z817⟩,⟨Z1161,Z2341,Z3958,Z1161⟩,⟨Z1404,Z2719,(R Z4085 u112 112),Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1424,(R u119 Z2729 119),Z4093⟩,⟨(R Z510 u66 66),(R u98 Z1739 98),Z3003,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,(R u63 Z3273 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),(R u109 Z2363 109),Z3988,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1445,Z2789,Z4112⟩,⟨(R u79 Z556 79),(R u98 Z1826 98),Z3085,(R u79 Z556 79)⟩,⟨Z948,(R u98 Z2145 98),Z3899,Z948⟩,⟨Z1226,Z2512,Z4019,Z1226⟩⟩,⟨⟨(R Z299 u66 66),(R u94 Z1541 94),(R u127 (R u119 Z2852 119) 127),(R Z4139 u112 112)⟩,⟨(R u94 Z713 94),(R u109 Z1893 109),(R u63 Z3135 63),(R u94 Z713 94)⟩,⟨(R u82 Z1000 82),Z2211,Z3921,(R u82 Z1000 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R (R Z2620 u55 55) u179 179),Z4037,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z349,Z1649,Z2948,Z4160⟩,⟨Z794,(R (R Z1984 u55 55) u167 167),(R u63 Z3236 63),Z794⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2259,Z3942,(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1381,Z2690,Z4072,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1428,(R u119 Z2742 119),Z4097⟩,⟨(R u79 Z539 79),Z1746,Z3017,(R u79 Z539 79)⟩,⟨(R u82 Z901 82),(R Z2062 u112 112),Z3496,(R u82 Z901 82)⟩,⟨Z1192,(R Z2381 u112 112),(R Z3999 u112 112),Z1192⟩⟩,⟨⟨(R Z189 u66 66),(R u94 (R u93 Z1527 93) 94),Z2802,Z4118⟩,⟨Z565,(R u98 Z1836 98),(R Z3096 u188 188),Z565⟩,⟨Z960,(R u98 Z2157 98),Z3905,Z960⟩,⟨Z1231,Z2539,Z4023,Z1231⟩⟩,⟨⟨Z329,(R u94 Z1552 94),(R (R Z2881 u55 55) u184 184),Z4145⟩,⟨(R (R u79 (R Z772 u77 77) 79) u111 111),(R u34 Z1916 34),(R Z3198 u190 190),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u82 Z1010 82),(R (R Z2222 u111 111) u123 123),Z3926,(R u82 Z1010 82)⟩,⟨(R u82 Z1328 82),(R u119 Z2632 119),Z4042,(R u82 Z1328 82)⟩⟩,⟨⟨Z401,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),Z4164⟩,⟨(R u79 Z804 79),(R u119 Z2000 119),(R u63 Z3242 63),(R u79 Z804 79)⟩,⟨Z1129,(R Z2275 u112 112),Z3948,Z1129⟩,⟨(R (R Z1392 u95 95) u123 123),Z2696,Z4076,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1433,Z2755,Z4102⟩,⟨(R u79 Z544 79),Z1781,(R u63 Z3025 63),(R u79 Z544 79)⟩,⟨(R u82 Z907 82),Z2093,Z3697,(R u82 Z907 82)⟩,⟨Z1210,(R (R Z2404 u15 15) u45 45),Z4008,Z1210⟩⟩,⟨⟨(R u65 Z226 65),(R u94 (R u93 Z1532 93) 94),(R u127 (R u119 Z2837 119) 127),Z4122⟩,⟨Z604,Z1850,(R (R Z3118 u123 123) u128 128),Z604⟩,⟨Z965,Z2170,Z3911,Z965⟩,⟨(R u93 Z1267 93),(R u98 (R u82 Z2577 82) 98),Z4028,(R u93 Z1267 93)⟩⟩,⟨⟨Z333,Z1606,(R u119 Z2892 119),Z4152⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u98 Z1942 98),Z3220,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1023,Z2233,(R Z3931 u112 112),Z1023⟩,⟨Z1341,Z2647,Z4046,Z1341⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R u65 Z1694 65) 98),Z2966,(R u65 Z434 65)⟩,⟨(R u79 Z809 79),Z2016,(R u63 Z3265 63),(R u79 Z809 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3954,(R (R Z1155 u55 55) u151 151)⟩,⟨Z1400,Z2708,Z4080,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1440,Z2781,Z4108⟩,⟨(R u79 Z550 79),Z1794,(R u63 Z3035 63),(R u79 Z550 79)⟩,⟨(R u82 Z914 82),(R u109 Z2103 109),Z3866,(R u82 Z914 82)⟩,⟨Z1222,(R Z2460 u176 176),Z4012,Z1222⟩⟩,⟨⟨(R u65 Z239 65),(R u94 (R u93 Z1536 93) 94),(R u127 (R u119 Z2846 119) 127),(R Z4135 u112 112)⟩,⟨Z616,(R u109 Z1880 109),(R (R Z3122 u123 123) u128 128),Z616⟩,⟨Z970,(R Z2195 u171 171),Z3915,Z970⟩,⟨Z1277,Z2594,Z4032,Z1277⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1632 u30 30) u160 160),(R Z2933 u185 185),Z4156⟩,⟨Z790,Z1958,(R (R Z3224 u125 125) u128 128),Z790⟩,⟨(R u93 Z1063 93),Z2252,Z3936,(R u93 Z1063 93)⟩,⟨(R Z1367 u155 155),Z2678,Z4066,(R Z1367 u155 155)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1732 98),Z2994,(R u65 Z447 65)⟩,⟨Z820,Z2025,(R u63 Z3269 63),Z820⟩,⟨Z1167,Z2343,Z3959,Z1167⟩,⟨Z1407,Z2720,(R Z4086 u112 112),Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1425,Z2736,Z4094⟩,⟨(R Z511 u66 66),(R u98 Z1740 98),Z3004,(R Z511 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,(R u63 Z3274 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u109 Z2364 109),Z3992,Z1182⟩⟩,⟨⟨Z139,Z1446,Z2793,Z4113⟩,⟨(R u79 Z557 79),(R u98 Z1827 98),(R Z3092 u188 188),(R u79 Z557 79)⟩,⟨Z949,(R u98 Z2148 98),Z3900,Z949⟩,⟨Z1227,Z2525,Z4020,Z1227⟩⟩,⟨⟨Z300,(R u94 Z1542 94),(R u119 Z2855 119),(R Z4140 u112 112)⟩,⟨(R u94 Z716 94),(R u109 Z1898 109),Z3177,(R u94 Z716 94)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),Z3922,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),Z2623,Z4038,(R u82 Z1322 82)⟩⟩,⟨⟨Z353,(R (R Z1657 u95 95) u128 128),Z2958,Z4161⟩,⟨Z795,(R u119 Z1987 119),(R u63 Z3237 63),Z795⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2265,Z3943,(R u94 (R u82 Z1113 82) 94)⟩,⟨(R Z1388 u95 95),Z2691,Z4073,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1429,Z2745,Z4098⟩,⟨Z541,Z1763,(R u63 Z3019 63),Z541⟩,⟨(R u82 Z902 82),Z2064,Z3632,(R u82 Z902 82)⟩,⟨Z1197,(R u63 Z2388 63),(R Z4000 u112 112),Z1197⟩⟩,⟨⟨(R Z191 u66 66),(R u94 (R u93 Z1528 93) 94),Z2804,Z4119⟩,⟨Z597,(R u98 Z1837 98),Z3111,Z597⟩,⟨Z961,(R u98 Z2158 98),Z3906,Z961⟩,⟨Z1235,(R u34 (R u18 Z2551 18) 34),(R Z4025 u112 112),Z1235⟩⟩,⟨⟨Z330,(R u63 Z1560 63),(R (R Z2883 u55 55) u184 184),Z4146⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),(R u98 Z1932 98),(R (R Z3199 u30 30) u190 190),(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1011 82),Z2223,Z3927,(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),(R u119 Z2633 119),Z4043,(R u82 Z1329 82)⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1669 1) 34),(R Z2963 u125 125),Z4165⟩,⟨(R u79 Z805 79),(R u119 Z2003 119),(R u63 Z3243 63),(R u79 Z805 79)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u109 Z2307 109),Z3949,(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2699,Z4077,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1437,Z2762,Z4103⟩,⟨(R u79 Z545 79),Z1789,(R u63 Z3029 63),(R u79 Z545 79)⟩,⟨(R u82 Z909 82),(R u109 Z2096 109),Z3757,(R u82 Z909 82)⟩,⟨Z1211,(R Z2456 u176 176),Z4009,Z1211⟩⟩,⟨⟨(R u65 Z227 65),(R u94 (R u93 Z1533 93) 94),(R u127 (R u119 Z2840 119) 127),Z4123⟩,⟨Z607,Z1852,(R (R Z3119 u123 123) u128 128),Z607⟩,⟨Z966,Z2179,Z3912,Z966⟩,⟨(R u93 Z1268 93),(R u98 (R u82 Z2583 82) 98),Z4029,(R u93 Z1268 93)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1629 u30 30) u160 160),(R Z2911 u128 128),Z4153⟩,⟨Z777,(R u98 Z1943 98),(R u94 Z3221 94),Z777⟩,⟨(R u93 Z1051 93),Z2235,Z3933,(R u93 Z1051 93)⟩,⟨(R Z1363 u155 155),Z2652,Z4047,(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1695 65) 98),Z2972,(R u65 Z440 65)⟩,⟨(R u79 Z811 79),Z2019,(R u63 Z3266 63),(R u79 Z811 79)⟩,⟨Z1158,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3956,Z1158⟩,⟨Z1401,Z2709,Z4081,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1441,Z2782,Z4109⟩,⟨(R u79 Z551 79),Z1795,(R u63 Z3036 63),(R u79 Z551 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2106,Z3868,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1223,(R Z2461 u176 176),Z4014,Z1223⟩⟩,⟨⟨(R Z244 u77 77),(R u94 Z1538 94),(R u127 (R u119 Z2847 119) 127),(R Z4136 u112 112)⟩,⟨Z617,(R u109 Z1886 109),(R Z3123 u128 128),Z617⟩,⟨(R u82 Z997 82),(R Z2196 u171 171),Z3916,(R u82 Z997 82)⟩,⟨(R u93 Z1280 93),(R (R Z2615 u55 55) u179 179),Z4033,(R u93 Z1280 93)⟩⟩,⟨⟨(R u79 Z343 79),(R u94 Z1643 94),(R Z2934 u185 185),Z4157⟩,⟨Z791,(R (R Z1979 u55 55) u167 167),(R u63 Z3232 63),Z791⟩,⟨(R u93 Z1064 93),Z2253,Z3937,(R u93 Z1064 93)⟩,⟨Z1369,Z2681,Z4067,Z1369⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1735 98),Z2995,(R u65 Z452 65)⟩,⟨(R Z829 u112 112),Z2028,(R u63 Z3270 63),(R Z829 u112 112)⟩,⟨(R u119 Z1168 119),Z2345,Z3960,(R u119 Z1168 119)⟩,⟨Z1413,(R (R Z2721 u55 55) u181 181),Z4090,Z1413⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
