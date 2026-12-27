import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2387278 : Store4 := (node (node (node (node (node (lf 1138823) (lf 1414163272302936090) (lf 133605831098546) (lf 1138823)) (node (lf 936845489248239752) (lf 14564335817) (lf 3350935) (lf 936845489248239752)) (node (lf 1946361873) (lf 999917878962176198) (lf 95667980976156) (lf 1946361873)) (node (lf 1360113478899417126) (lf 7047274567) (lf 136351925076026) (lf 1360113478899417126))) (node (node (lf 11208417415) (lf 106115557187741) (lf 991347) (lf 11208417415)) (node (lf 100615582834835) (lf 14027432139) (lf 3514795) (lf 100615582834835)) (node (lf 1417385) (lf 1794139) (lf 12483584058) (lf 1417385)) (node (lf 62125695688721) (lf 1630361895557480490) (lf 1876163) (lf 62125695688721))) (node (node (lf 10403045515) (lf 9298010295745849426076) (lf 16712007896) (lf 10403045515)) (node (lf 6107144219) (lf 6510223377) (lf 3539325) (lf 6107144219)) (node (lf 11879653543) (lf 68725987057755) (lf 13087653934) (lf 11879653543)) (node (lf 132503030800529) (lf 130307900154029) (lf 14630518874) (lf 132503030800529))) (node (node (lf 3154255887) (lf 1679561) (lf 3547567) (lf 3154255887)) (node (lf 990895282651873428) (lf 8043744303020015894674) (lf 136349106503696) (lf 990895282651873428)) (node (lf 129204361715851) (lf 1135028616763637916) (lf 12214599734) (lf 129204361715851)) (node (lf 12685058227) (lf 132507192074417) (lf 15705350250) (lf 12685058227)))) (node (node (node (lf 1204363) (lf 102816351084699) (lf 112434528969722038816768052) (lf 1204363)) (node (lf 12013723795) (lf 15638012041) (lf 3457359) (lf 12013723795)) (node (lf 6509764625) (lf 999917878962077846) (lf 13087506460) (lf 6509764625)) (node (lf 97318524510375) (lf 66528037642313) (lf 119859653066816) (lf 97318524510375))) (node (node (lf 84122371432583) (lf 139100906021037) (lf 942183) (lf 84122371432583)) (node (lf 118209782145171) (lf 14832771277) (lf 3539307) (lf 118209782145171)) (node (lf 1876141) (lf 122610379350219) (lf 14631067738) (lf 1876141)) (node (lf 132503030849709) (lf 131407411765419) (lf 16107724912) (lf 132503030849709))) (node (node (lf 13624369291) (lf 1581244) (lf 1711436585662906428) (lf 13624369291)) (node (lf 120407060603027) (lf 131955422757064) (lf 10939924496) (lf 120407060603027)) (node (lf 15637815465) (lf 68725987057741) (lf 15369355310) (lf 15637815465)) (node (lf 63225878470707) (lf 9298226494919463764140) (lf 131956025983066) (lf 63225878470707))) (node (node (lf 79174434898054) (lf 1876173) (lf 3309861) (lf 79174434898054)) (node (lf 221199) (lf 14832804051) (lf 95667712540696) (lf 221199)) (node (lf 8633913990596238000266) (lf 1585320401323098192) (lf 131953610063926) (lf 8633913990596238000266)) (node (lf 16443220149) (lf 1085498367919390896) (lf 16913309820) (lf 16443220149)))) (node (node (node (lf 1597587) (lf 102816283967642) (lf 139104664576213) (lf 1597587)) (node (lf 14161436819) (lf 129207314784459) (lf 3473755) (lf 14161436819)) (node (lf 811043) (lf 119311441764505) (lf 15369207836) (lf 811043)) (node (lf 792729753094504590) (lf 132506789159081) (lf 128655746220096) (lf 792729753094504590))) (node (node (lf 92919001391241) (lf 106115557073053) (lf 843831) (lf 92919001391241)) (node (lf 119307280507029) (lf 14832738445) (lf 3482023) (lf 119307280507029)) (node (lf 88859811120682653817520134) (lf 122610245066907) (lf 15704809578) (lf 88859811120682653817520134)) (node (lf 106114751783057) (lf 1062978719843958954) (lf 14362083414) (lf 106114751783057))) (node (node (lf 95118293049483) (lf 1630403) (lf 139104597410012) (lf 95118293049483)) (node (lf 981870491076804746) (lf 1728595) (lf 105562780467216) (lf 981870491076804746)) (node (lf 102816082665643) (lf 139103053766861) (lf 133052584837166) (lf 102816082665643)) (node (lf 133603213615283) (lf 16040943791) (lf 835680) (lf 133603213615283))) (node (node (lf 97316511015053) (lf 6912811079) (lf 3457327) (lf 97316511015053)) (node (lf 532509) (lf 14564368533) (lf 119856968712216) (lf 532509)) (node (lf 15906218155) (lf 1089996469384528034) (lf 105565599039546) (lf 15906218155)) (node (lf 12282380454) (lf 7852679267) (lf 16643981414) (lf 12282380454)))) (node (node (node (lf 13355786375) (lf 68723570860077) (lf 9298276040563618513076) (lf 13355786375)) (node (lf 99516339658901) (lf 981896882577490058) (lf 3375457) (lf 99516339658901)) (node (lf 1859747) (lf 136903762026649) (lf 136349911810076) (lf 1859747)) (node (lf 1071952929991475342) (lf 1117020815994978472) (lf 138551351017536) (lf 1071952929991475342))) (node (node (lf 900812294652502150) (lf 139100905906333) (lf 136905641238745) (lf 900812294652502150)) (node (lf 118757524684936) (lf 183623811153934) (lf 3375485) (lf 118757524684936)) (node (lf 100617059360903) (lf 999920078253867162) (lf 16912769148) (lf 100617059360903)) (node (lf 132504104607917) (lf 132507057873101) (lf 131955757547606) (lf 132504104607917))) (node (node (lf 112711552966797) (lf 11953940565911115726914) (lf 1958111) (lf 112711552966797)) (node (lf 121508719730843) (lf 133605361377491) (lf 15369109520) (lf 121508719730843)) (node (lf 129205167038635) (lf 139103053652125) (lf 105565330604086) (lf 129205167038635)) (node (lf 133602945163411) (lf 1657386792527921200) (lf 16643981408) (lf 133602945163411))) (node (node (lf 936828446616682632) (lf 14027399367) (lf 3391803) (lf 936828446616682632)) (node (lf 794649) (lf 119311441748119) (lf 133051108442136) (lf 794649)) (node (lf 12684992653) (lf 1908965) (lf 12483035194) (lf 12684992653)) (node (lf 1531963) (lf 133605898215603) (lf 136355548954736) (lf 1531963))))) (node (node (node (node (lf 1204359) (lf 1414162721943142426) (lf 2007157) (lf 1204359)) (node (lf 10403094675) (lf 15638077641) (lf 3293509) (lf 10403094675)) (node (lf 6509797401) (lf 8191327264458147414166) (lf 100066027552796) (lf 6509797401)) (node (lf 1360113478899417102) (lf 6913024071) (lf 12885450816) (lf 1360113478899417102))) (node (node (lf 13355901063) (lf 139101174472891) (lf 991335) (lf 13355901063)) (node (lf 118207768879251) (lf 14832738507) (lf 3342691) (lf 118207768879251)) (node (lf 1482921) (lf 1558296054712647754) (lf 12886237248) (lf 1482921)) (node (lf 62126769446929) (lf 131407546245347) (lf 835651) (lf 62126769446929))) (node (node (lf 11476787339) (lf 9298023808193998979228) (lf 2072701) (lf 11476787339)) (node (lf 50031738724379) (lf 7583965201) (lf 3383707) (lf 50031738724379)) (node (lf 11342766217) (lf 53332555816989) (lf 117659421818926) (lf 11342766217)) (node (lf 132504104607889) (lf 139104396091597) (lf 15369715802) (lf 132504104607889))) (node (node (lf 385039) (lf 1745097) (lf 3383707) (lf 385039)) (node (lf 990895282651873420) (lf 8929206032956583854226) (lf 138548129792016) (lf 990895282651873420)) (node (lf 129205167022219) (lf 1135028616360984732) (lf 15369420854) (lf 129205167022219)) (node (lf 12148170901) (lf 132507057856689) (lf 16108003440) (lf 12148170901)))) (node (node (node (lf 1335435) (lf 103366643826858) (lf 139104933028083) (lf 1335435)) (node (lf 14161207443) (lf 8560262142083443769480) (lf 3490127) (lf 14161207443)) (node (lf 6510092313) (lf 999917328870719638) (lf 117658213859356) (lf 6510092313)) (node (lf 97318524477583) (lf 66528037642281) (lf 12885688384) (lf 97318524477583))) (node (node (lf 92918464454791) (lf 139100906021021) (lf 942167) (lf 92918464454791)) (node (lf 118209782145159) (lf 15906513101) (lf 3375473) (lf 118209782145159)) (node (lf 1876149) (lf 121510733439179) (lf 1335392) (lf 1876149)) (node (lf 106114751783081) (lf 1071986469458690250) (lf 16241942642) (lf 106114751783081))) (node (node (lf 13624500363) (lf 12953551024) (lf 1711436585126035516) (lf 13624500363)) (node (lf 102814874558603) (lf 114912656949392) (lf 95667175669776) (lf 102814874558603)) (node (lf 15637749897) (lf 68725987057693) (lf 11677777966) (lf 15637749897)) (node (lf 102816619602099) (lf 9298240007367613317292) (lf 136354072559706) (lf 102816619602099))) (node (node (lf 95667176464522) (lf 1876181) (lf 3326247) (lf 95667176464522)) (node (lf 157231907782670) (lf 16443416787) (lf 100065759117336) (lf 157231907782670)) (node (lf 11879686315) (lf 1859683) (lf 133053121708086) (lf 11879686315)) (node (lf 16443154581) (lf 1085498367650955440) (lf 15704342630) (lf 16443154581)))) (node (node (node (lf 873787397950750854) (lf 1548349) (lf 139104664576181) (lf 873787397950750854)) (node (lf 7748434236364146507923) (lf 120410282221707) (lf 3490139) (lf 7748434236364146507923)) (node (lf 1368227) (lf 136903762043081) (lf 10469818396) (lf 1368227)) (node (lf 1071953480082866342) (lf 136904835670185) (lf 131954281152576) (lf 1071953480082866342))) (node (node (lf 110511187435657) (lf 139101174472877) (lf 712759) (lf 110511187435657)) (node (lf 84122707067016) (lf 15906480269) (lf 3506545) (lf 84122707067016)) (node (lf 100617059377319) (lf 122610245001371) (lf 16107462768) (lf 100617059377319)) (node (lf 132504104607919) (lf 1071985919098699946) (lf 15369683030) (lf 132504104607919))) (node (node (lf 112710479093899) (lf 1663171) (lf 139104597409980) (lf 112710479093899)) (node (lf 981886983818403986) (lf 133605092925651) (lf 13087408144) (lf 981886983818403986)) (node (lf 96218878664843) (lf 121510733389981) (lf 136351119769646) (lf 96218878664843)) (node (lf 133602810945683) (lf 131957436268718) (lf 15704342624) (lf 133602810945683))) (node (node (lf 114910844559503) (lf 5839052807) (lf 3506479) (lf 114910844559503)) (node (lf 794653) (lf 16443482325) (lf 10201333784) (lf 794653)) (node (lf 12685025453) (lf 827491) (lf 13087752250) (lf 12685025453)) (node (lf 12282380438) (lf 134706483716307) (lf 16912449638) (lf 12282380438)))) (node (node (node (lf 10134610055) (lf 68723570860061) (lf 9150688575524852891828) (lf 10134610055)) (node (lf 117108525703317) (lf 1053954476615417994) (lf 3408225) (lf 117108525703317)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 138548935098396) (lf 10773348927599370633250)) (node (lf 1450033) (lf 1630362445917470794) (lf 14362894422) (lf 1450033))) (node (node (lf 10403029131) (lf 9298023808194401697964) (lf 136905574121688) (lf 10403029131)) (node (lf 118757524668552) (lf 183623408467982) (lf 3391869) (lf 118757524668552)) (node (lf 819750800968704162) (lf 999920078253801626) (lf 100067235512366) (lf 819750800968704162)) (node (lf 132503030833297) (lf 132507057873069) (lf 133055269191766) (lf 132503030833297))) (node (node (lf 918828891648401546) (lf 1646787) (lf 1949918) (lf 918828891648401546)) (node (lf 103914386137229) (lf 120410953375891) (lf 9664512016) (lf 103914386137229)) (node (lf 129204227498123) (lf 1135028616763703500) (lf 13087719478) (lf 129204227498123)) (node (lf 133603213598867) (lf 1657386792527724592) (lf 16912449632) (lf 133603213598867))) (node (node (lf 7674638247921714299016) (lf 14564270279) (lf 3473723) (lf 7674638247921714299016)) (node (lf 532497) (lf 122610110881943) (lf 136349643374616) (lf 532497)) (node (lf 15906349229) (lf 1941733) (lf 15369453626) (lf 15906349229)) (node (lf 33539064422427) (lf 134156727894226) (lf 136355683172466) (lf 33539064422427))))) (node (node (node (node (lf 1335431) (lf 103916399648939) (lf 68727597867123) (lf 1335431)) (node (lf 12013707411) (lf 14027399305) (lf 3359055) (lf 12013707411)) (node (lf 6510092317) (lf 999917878962176150) (lf 102265050841116) (lf 6510092317)) (node (lf 1360113478899384334) (lf 1908841) (lf 13087801408) (lf 1360113478899384334))) (node (node (lf 13356032135) (lf 103916399665309) (lf 991319) (lf 13356032135)) (node (lf 118207768879239) (lf 15906480331) (lf 3359083) (lf 118207768879239)) (node (lf 1876137) (lf 1558296054712647706) (lf 1597603) (lf 1876137)) (node (lf 106114751783085) (lf 130307900334251) (lf 1597542) (lf 106114751783085))) (node (node (lf 13624270987) (lf 12953551024) (lf 1711436585663037532) (lf 13624270987)) (node (lf 6107389979) (lf 132505178579089) (lf 83572547584016) (lf 6107389979)) (node (lf 15637749927) (lf 68725718605853) (lf 119858445107246) (lf 15637749927)) (node (lf 8855234388183685070992) (lf 139104396091565) (lf 14630568026) (lf 8855234388183685070992))) (node (node (lf 96216999387275) (lf 1876169) (lf 3408159) (lf 96216999387275)) (node (lf 8117414155484147122316) (lf 7852466261) (lf 85772107743256) (lf 8117414155484147122316)) (node (lf 6862972516324592599178) (lf 14967070935) (lf 12214648886) (lf 6862972516324592599178)) (node (lf 16443154611) (lf 1085498367919587536) (lf 16242221170) (lf 16443154611)))) (node (node (node (lf 1597579) (lf 103366643826842) (lf 136905641320661) (lf 1597579)) (node (lf 12013756563) (lf 1663051) (lf 3359067) (lf 12013756563)) (node (lf 6510092305) (lf 1777753) (lf 119857237147676) (lf 6510092305)) (node (lf 131403519221927) (lf 136905372803273) (lf 15369502784) (lf 131403519221927))) (node (node (lf 92919001325703) (lf 106115557138589) (lf 942135) (lf 92919001325703)) (node (lf 819738705199775878) (lf 14027432077) (lf 3408241) (lf 819738705199775878)) (node (lf 1026919682631073954) (lf 121510733373595) (lf 835619) (lf 1026919682631073954)) (node (lf 97318524493969) (lf 1071986469458690218) (lf 16644595832) (lf 97318524493969))) (node (node (lf 86321394720907) (lf 1581232) (lf 139104664527037) (lf 86321394720907)) (node (lf 120407060603019) (lf 131955422757008) (lf 100065222246416) (lf 120407060603019)) (node (lf 1400875) (lf 139103053766869) (lf 128654538260526) (lf 1400875)) (node (lf 133602945179827) (lf 16175194347) (lf 138553095848026) (lf 133602945179827))) (node (node (lf 95667109314694) (lf 1026937276964864194) (lf 3359023) (lf 95667109314694)) (node (lf 237593) (lf 14832836821) (lf 105563317338136) (lf 237593)) (node (lf 12684992683) (lf 106994141352965631956762658) (lf 136351656640566) (lf 12684992683)) (node (lf 1499191) (lf 1085497268139327664) (lf 16107044966) (lf 1499191)))) (node (node (node (lf 9597689991) (lf 68723839311931) (lf 134706483601589) (lf 9597689991)) (node (lf 86321931657363) (lf 129206375243915) (lf 3539291) (lf 86321931657363)) (node (lf 1400995) (lf 119311441666201) (lf 128653330300956) (lf 1400995)) (node (lf 1071953480082866318) (lf 1117024664621449384) (lf 133053792796736) (lf 1071953480082866318))) (node (node (lf 110512261177481) (lf 139101174472861) (lf 2039929) (lf 110512261177481)) (node (lf 972861642219094152) (lf 8707854109071898132620) (lf 3539313) (lf 972861642219094152)) (node (lf 96218610196615) (lf 999920078253867210) (lf 16241680498) (lf 96218610196615)) (node (lf 132503030849681) (lf 1941613) (lf 14362132566) (lf 132503030849681))) (node (node (lf 95118293082253) (lf 1728707) (lf 139104597278908) (lf 95118293082253)) (node (lf 981886983818403978) (lf 118211795902611) (lf 117657408552976) (lf 981886983818403978)) (node (lf 129204361732267) (lf 139103053766813) (lf 138550143057966) (lf 129204361732267)) (node (lf 102816619585683) (lf 1974385) (lf 16107044960) (lf 102816619585683))) (node (node (lf 114910844559501) (lf 118210990497927) (lf 3522863) (lf 114910844559501)) (node (lf 204817) (lf 122610110882003) (lf 15369175064) (lf 204817)) (node (lf 11879686285) (lf 958565) (lf 117660227125306) (lf 11879686285)) (node (lf 12282282134) (lf 134706483716275) (lf 136355146301546) (lf 12282282134)))) (node (node (node (lf 11208351879) (lf 106115557187765) (lf 9298262528114529304756) (lf 11208351879)) (node (lf 954862087250813074) (lf 1053962173196812426) (lf 3473761) (lf 954862087250813074)) (node (lf 1384611) (lf 977398781112287384) (lf 11678277678) (lf 1384611)) (node (lf 35737416622121) (lf 1630362445917470762) (lf 14631329882) (lf 35737416622121))) (node (node (lf 11476770955) (lf 9298023808194401697948) (lf 16712106216) (lf 11476770955)) (node (lf 1269787) (lf 1712209) (lf 3416479) (lf 1269787)) (node (lf 783718705347707014) (lf 999919527894007962) (lf 102266258800686) (lf 783718705347707014)) (node (lf 106114751733905) (lf 139104127639757) (lf 136353804124246) (lf 106114751733905))) (node (node (lf 1171471) (lf 1679555) (lf 3482023) (lf 1171471)) (node (lf 846763051944411276) (lf 133605092909203) (lf 128652524994576) (lf 846763051944411276)) (node (lf 102816082649227) (lf 995415378645057692) (lf 117659958689846) (lf 102816082649227)) (node (lf 6863008549520194945170) (lf 1657386792259289136) (lf 835685) (lf 6863008549520194945170))) (node (node (lf 936845489248256140) (lf 15638012103) (lf 3506491) (lf 936845489248256140)) (node (lf 794641) (lf 122609976631495) (lf 138548666662936) (lf 794641)) (node (lf 15906218125) (lf 2007269) (lf 12483084346) (lf 15906218125)) (node (lf 1414163272303001642) (lf 134156727894194) (lf 138555109113976) (lf 1414163272303001642))))) (node (node (node (node (lf 1597575) (lf 103916399648923) (lf 68727597867061) (lf 1597575)) (node (lf 10403111059) (lf 15638143177) (lf 3408207) (lf 10403111059)) (node (lf 4362280977) (lf 972895731106496662) (lf 105563585773596) (lf 4362280977)) (node (lf 1360112928808026126) (lf 66528037642343) (lf 117660629778496) (lf 1360112928808026126))) (node (node (lf 7305658333200028598407) (lf 103916399599773) (lf 991287) (lf 7305658333200028598407)) (node (lf 118209782161559) (lf 13758980237) (lf 3457387) (lf 118209782161559)) (node (lf 1482925) (lf 1558296054712582170) (lf 14362632278) (lf 1482925)) (node (lf 97318524526737) (lf 131407411962027) (lf 15705071722) (lf 97318524526737))) (node (node (lf 11476885643) (lf 12953551024) (lf 1711436585663037500) (lf 11476885643)) (node (lf 102814874558611) (lf 132505178546321) (lf 85771570872336) (lf 102814874558611)) (node (lf 11879653513) (lf 68725987057749) (lf 11677728814) (lf 11879653513)) (node (lf 1466419) (lf 132507057627309) (lf 128657491050586) (lf 1466419))) (node (node (lf 96216999387271) (lf 1745101) (lf 3490079) (lf 96216999387271)) (node (lf 990895282651824268) (lf 14564368595) (lf 10939990040) (lf 990895282651824268)) (node (lf 8633859947400709554314) (lf 14967062742) (lf 128655075131446) (lf 8633859947400709554314)) (node (lf 12685058197) (lf 1085498367919587504) (lf 16644874360) (lf 12685058197)))) (node (node (node (lf 1335443) (lf 103366643761306) (lf 136905641320629) (lf 1335443)) (node (lf 14161240211) (lf 7181393995) (lf 3391835) (lf 14161240211)) (node (lf 319523) (lf 136903762043093) (lf 10469769244) (lf 319523)) (node (lf 131403384971431) (lf 136905372803241) (lf 12885737536) (lf 131403384971431))) (node (node (lf 110511187370119) (lf 139101174472885) (lf 843863) (lf 110511187370119)) (node (lf 963870385950048390) (lf 15906611405) (lf 3457393) (lf 963870385950048390)) (node (lf 1368103) (lf 122610245066955) (lf 1335398) (lf 1368103)) (node (lf 132503030849705) (lf 1071986469458493610) (lf 16913031292) (lf 132503030849705))) (node (node (lf 95117487743115) (lf 811075) (lf 139104664395965) (lf 95117487743115)) (node (lf 120409073885339) (lf 131955422724240) (lf 102264245534736) (lf 120409073885339)) (node (lf 58827831894059) (lf 121510733455517) (lf 131953073193006) (lf 58827831894059)) (node (lf 102816485367955) (lf 16175194287) (lf 1876064) (lf 102816485367955))) (node (node (lf 1187857) (lf 1630279) (lf 3408175) (lf 1187857)) (node (lf 237585) (lf 16443449557) (lf 13087473688) (lf 237585)) (node (lf 11611234445) (lf 1053967672365564066) (lf 138550679928886) (lf 11611234445)) (node (lf 100617327796375) (lf 1990771) (lf 16241279078) (lf 100617327796375)))) (node (node (node (lf 11208302727) (lf 68723570860085) (lf 139104933028021) (lf 11208302727)) (node (lf 117108257235091) (lf 129207314768011) (lf 3318163) (lf 117108257235091)) (node (lf 1466531) (lf 136903762043033) (lf 131951865233436) (lf 1466531)) (node (lf 1071953480082833550) (lf 1080992018976014504) (lf 136352327729216) (lf 1071953480082833550))) (node (node (lf 900812294115631238) (lf 139100905971869) (lf 8121131113) (lf 900812294115631238)) (node (lf 118757524684948) (lf 183623811153990) (lf 3309941) (lf 118757524684948)) (node (lf 100616656707719) (lf 8191345281055680184474) (lf 16644333688) (lf 100616656707719)) (node (lf 106114751766673) (lf 68727060930667) (lf 128657222615126) (lf 106114751766673))) (node (node (lf 112710479126669) (lf 1859779) (lf 139104060407996) (lf 112710479126669)) (node (lf 981886983751221386) (lf 133605361361107) (lf 9664462864) (lf 981886983751221386)) (node (lf 102815948431499) (lf 139103053717661) (lf 102266795671606) (lf 102815948431499)) (node (lf 133603213631667) (lf 1657386792527921232) (lf 16241279072) (lf 133603213631667))) (node (node (lf 792713258540826760) (lf 109964519030918) (lf 3359035) (lf 792713258540826760)) (node (lf 532505) (lf 119311441748167) (lf 10201382936) (lf 532505)) (node (lf 15906250925) (lf 1876195) (lf 119859250413626) (lf 15906250925)) (node (lf 100617260679318) (lf 134706483585203) (lf 133057014022256) (lf 100617260679318)))) (node (node (node (lf 13355835527) (lf 106115557187757) (lf 9298276040562678857908) (lf 13355835527)) (node (lf 1237015) (lf 1679437) (lf 3490145) (lf 1237015)) (node (lf 1417379) (lf 1117012018828214424) (lf 12215148598) (lf 1417379)) (node (lf 62126769446959) (lf 1630362445917274154) (lf 1597536) (lf 62126769446959))) (node (node (lf 13624254603) (lf 9298023808194401632412) (lf 16712106200) (lf 13624254603)) (node (lf 3959660571) (lf 7584096337) (lf 3473789) (lf 3959660571)) (node (lf 819747502366670982) (lf 1810525) (lf 105564793733166) (lf 819747502366670982)) (node (lf 132504104607913) (lf 139104127639725) (lf 138552827412566) (lf 132504104607913))) (node (node (lf 139279) (lf 1745091) (lf 3514795) (lf 139279)) (node (lf 990878240020267148) (lf 8929206034056162730178) (lf 131951059927056) (lf 990878240020267148)) (node (lf 129205167055019) (lf 1135028616763703452) (lf 119858981978166) (lf 129205167055019)) (node (lf 8929061900174174208146) (lf 132507192074449) (lf 1876070) (lf 8929061900174174208146))) (node (node (lf 936845489248256136) (lf 13490512009) (lf 3522875) (lf 936845489248256136)) (node (lf 794689) (lf 122609976631447) (lf 10940022812) (lf 794689)) (node (lf 1433647) (lf 7047274595) (lf 131953878499386) (lf 1433647)) (node (lf 1414163272303001626) (lf 134156727763122) (lf 1414163272303001626) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151a2ffc2d90601 0x14fa300c4d70342 0x13420d0c1a10346 0x6860d084cb033e) (w 0x9b20d1c2bf056d 0xc5413646038502 0x11b6261846c8c0b 0x1264303c4c308ed)) (q (w 0x182e16c83348c13 0x9b2306c2a10c05 0x11b4255460f856a 0x184e05283088c23) (w 0x185621184250b69 0x18542f8842f0b79 0x1094219856c8c2f 0x16f4213855c8c33))) (q (q (w 0x109c2b245bd8c32 0x10c42f846198846 0x60a30cc6190ada 0x3ec26b461b829e) (w 0x76c00940fb81fe 0x85c223461d822e 0x9409e4407880e 0x188613c82768c3f)) (q (w 0x188e0ca8045075d 0x1222312c3170881 0x6fc12644898962 0x11cc250848a8c4f) (w 0x32406680128917 0x18ae261848c8c53 0x117c23e462d8932 0x18be25e847888fb)))) (q (q (q (w 0x11f4249446588ca 0x1484314857688fb 0x14a400944938ae6 0x31c06585298b3a) (w 0x12e2249c493019e 0x16bc009459d8c56 0x148c00946298a72 0x167c00945238b0a)) (q (w 0x1484009452b8a56 0x5cc12045218ae6 0x18122c2c249049a 0x117423846058622) (w 0x35400480d288e3 0x94c12a833481a7 0x18c60e381fe81ab 0x18ce1bd837d08a1))) (q (q (w 0x147e2ad851f0025 0x65223ac46108e9 0x694125463582a6 0x9b231cc2330c6f) (w 0x12f425d463b86a2 0x117e22f84668c7b 0x4b2233c317087d 0x694096463f828a)) (q (w 0x16cc293812c8c83 0xdec1be84528a4f 0x17a429c812c8b67 0x15d421285808a73) (w 0x17a602081988aeb 0x1902321c40b087d 0x5ac10546418356 0x18fa322c21f048e))))) (q (q (q (q (w 0x10fc220837d081e 0x11c105463f8226 0x9541854647841a 0x57c1d7464984a2) (w 0x193621385d88c97 0x102c1fe464f8ac2 0x121626184848ca3 0x10ea329c4bd091d)) (q (w 0x6e412546558816 0x44c08b81f08caf 0x196e0f081f08cb3 0x190632c8641031a) (w 0x11640ae85e9041d 0x14742a080128bd3 0x19761a980de8cb3 0x197e1bb837d07f5))) (q (q (w 0x198618882d50609 0xe6209ec1130279 0x198e1f483e70506 0x16ee21784290b75) (w 0x199610e81cb0415 0x199e1bc837d0879 0x19a6140828707d5 0x170222ec45d095d)) (q (w 0x12be28785db068a 0x19ae0b6817b075d 0xf62336c4c30949 0x10c03b466f8c22) (w 0xdec1e4403d807a 0x1296252839e8793 0x1292338c63d0959 0x5ac0b444a588c6)))) (q (q (q (w 0x11e425e846e8ce7 0x4ee089813a88f3 0x19d62c0814f0aa5 0xdc2230c46108fd) (w 0x12e21b8c11906ee 0x1241d9447f8c0e 0x1141d94607808e 0xd3431d46778086)) (q (w 0x18ee3378182869b 0x4430280a30605 0x19be25884a68607 0x19e60b681730329) (w 0x7fa33dc1410329 0x18440c1467d8392 0x19fe17984568c23 0x1a0612982550679))) (q (q (w 0xcf2341c3b70895 0xedc1ed468585b2 0x1a1e176826c87b7 0xf941f481490731) (w 0x1a260a484408733 0x139e27784e70025 0x118e23184b90895 0x1a2e0ee81e10491)) (q (w 0x107a346c3d106dd 0x4a347c44f03d2 0x75c0fb411d823a 0x1a4e0eb82108d23) (w 0x1a5612681730491 0xdba34bc2ef08a1 0xd4136436f86ee 0x99c1b04035824a)))))) (q (q (q (q (q (w 0x1284259435f86be 0x128616c830486c3 0xfea259c6050c25 0xc4c21d461385e6) (w 0x9ec18246998726 0x2ac009469b8616 0xa8c19c469d8152 0x75c200469f867a)) (q (w 0xcd4024829a8d43 0x118c246429b8672 0xedc1cd44638646 0x129c25884908737) (w 0x1f400a8038894f 0xd0419344b18102 0x19ee33d81988d47 0xff21b0c361093d))) (q (q (w 0xc3c21f449f83ae 0x10c429d46a5881a 0x1aa60b186928d4f 0x1aae2a984230a95) (w 0x4f2356c1bd0499 0x8d412446af8282 0x1ace21785428d63 0x1aca35ac4230aa5)) (q (w 0x92235bc54b0d4a 0x1adc35a46b98442 0x58c30e46b78a96 0x1af613b83008d77) (w 0x1afe18080230609 0x152a360c21b03fd 0xda2361c543085e 0x91a1b0c3d706c2)))) (q (q (q (w 0xc3422046c5837e 0xafc1eb8369070a 0x1af635f86bc8d8f 0x13a2364c6a70a95) (w 0xc04365c31701f2 0x9401181f48d9b 0x126c25686c68047 0x107c22284bb097a)) (q (w 0x15242aa83fb0806 0xc341c283608d8f 0x1ad4367c43f087a 0x73436383f5057e) (w 0x152c2a783b50d92 0xef42aa83410772 0x15242a086b704da 0xe1c22085528d8f))) (q (q (w 0xda41eb830d070a 0x12f424d84ad057e 0xffc20184450976 0x153c1da83410d8e) (w 0xef42aa83b90a96 0x15242a086b704da 0x1b1e010813c895b 0x1b1a368c1f103e6)) (q (w 0x1b1e0f881f30246 0x1aca256c4ad0a8d 0x12b42a2833506ca 0x9b42a582af054a) (w 0x12b62a485410d6e 0xda235bc3f70d9d 0x7c431f849b061a 0x100c22284bb097a))))) (q (q (q (q (w 0xe8c15f86b707fa 0x116c2a784ad076a 0xf042aa83410d92 0xb4c35943a3877a) (w 0x15241d183c184da 0x1ad42a584ad0a82 0xf021d1c5470a96 0x15042a483a30772)) (q (w 0x1aca1d1c54b095a 0x12b41d1854505b2 0xf3422d43a38a96 0x10fc1fb81f28783) (w 0x154c29d82ff05ea 0x10bc21184310a86 0xe8e1d1854b095a 0x12b607f824b0a7d))) (q (q (w 0xff235bc08b03e5 0xda2364c40f039a 0x12ec25e849b057e 0x1b3401182768977) (w 0x8e2a586a70a82 0x14f2366c0ab03e9 0x102c22846cf818a 0x8e01185468da7)) (q (w 0x7ca36ac1d703e5 0x14f40628203038e 0x14ec1b285450daa 0x80e0a6854b0862) (w 0xc1c13b802503e9 0x130c24c8369061a 0x14ec2a0820308ee 0x151c1a0854b0862)))) (q (q (q (w 0x7c2101c3650a8a 0x56c1fa84778c7e 0x80c17d869d087e 0x150428e83ab075e) (w 0x151c15f84590746 0x152c218853b0a9e 0xc3413783068407 0x126424383690346)) (q (w 0x123424784c3097a 0x1b5429e80c5064e 0x80c14682950d3a 0x15142a0851d0682) (w 0x153c2a382bf06ca 0x68e2a584310a76 0xda40a6860903f9 0x75c18683af0a7a))) (q (q (w 0xcfc1518213038e 0x1b4c22983ff087e 0x14ec0d185550816 0x11642a583a30862) (w 0x8c2a78547057e 0x1acc2a4854104da 0x5141cb40238a96 0x103c0e683fe8347)) (q (w 0x9be0d181f48407 0x962246c0c5064d 0x79420f42598906 0x1ad2241c3fb0802) (w 0xfa2011c54b0046 0x3f4265448f858a 0xe3c09681bb097b 0x152428e83e507d2))))))) (q (q (q (q (q (q (w 0xb1425e44c3879a 0x10c429d82030986 0xe8c2a0826d0046 0x1ad42a3854b0a92) (w 0x70c26540238a96 0x12f607f80fd0a7e 0x152c35986a50045 0x11da011c54b0d6a)) (q (w 0x14ec0f9869d02b6 0x147421184310aa6 0x7c223bc54b0a82 0xdc2261c1f30042) (w 0x4641b7437184ae 0x77e08b81de86df 0x106a170c25505c1 0xdf420e441b86fa))) (q (q (w 0xb8e12a82e2883b 0x5a20b2c11502c9 0x4540b34169822a 0xa66129829882cf) (w 0x4fa16fc25505bd 0x94413b413f8226 0x10661be841884ef 0x107a0eec11703b9)) (q (w 0x94c14e441f86fa 0x1476129860c853b 0xe5a1cac3790729 0xdec1e5439786f2) (w 0x154e1b286848797 0x1a32304c1150ce5 0xbcc347460d8232 0x187e089861e8ce7)))) (q (q (q (w 0x4c2204c3750811 0x4441b6410f821e 0x4c605186608223 0x1a2a1b6c2510c41) (w 0x11a408d4621822e 0x96624b82588237 0x4a234c48108d5 0x46400941138226)) (q (w 0x45608a80128233 0x4a08bc1170025 0x14bc009411f823e 0x120629a801288d7) (w 0x4a24bc5330025 0x14dc00944ff89fe 0x14c629880128a5f 0x4b2009c4c90025))) (q (q (w 0x2c0964005800a 0x3e007812c8017 0x442096c5250259 0xdba088c373049e) (w 0xddc306424f84ae 0x13261be867286e7 0x4b208cc2570231 0x1694235412d8b42)) (q (w 0x12062d5848088d7 0x13fa24bc5a9092d 0x16b429744ff8a12 0x14962d385308a13) (w 0x121a009c4d30025 0x30c36044878ca6 0x14be00b813c89a7 0x14c60058005022d))))) (q (q (q (q (w 0x59a299c2af07d1 0x7ec1cf4167808e 0x14de17486128a6b 0x16861fe82eb0801) (w 0xf941f581770791 0x169e04582e08793 0x1962170c09105c1 0x16a6005800f000a)) (q (w 0x115a306c2d107fd 0x2ac32c46138446 0x5040f846618152 0xedc14784628ce7) (w 0x1544214854a88c7 0x1a1614783228aa3 0x1962345c01d0225 0xcd419c80870092))) (q (q (w 0x712346c3050d7e 0x716126824902e6 0x6e4347c21f0495 0x3041a283248d3b) (w 0x1ad604886b68183 0x1a122d4c5490b51 0xd64136468585a2 0x52c05c435786ae)) (q (w 0x1a5e17686968d6f 0xb8a360c2f508b5 0x22e18483010116 0x8d436bc1c30495) (w 0x40c29f84cb0a02 0xf9a081c10b0212 0xfea36cc3e90506 0xc22208c41105a6)))) (q (q (q (w 0xa441d546db814e 0x8b400546dd8772 0x1b860e1824c8dbf 0x1a32371c2a700f1) (w 0xd8a346c36505b2 0x9841318553019a 0x1b9616c8023052e 0xff2373c0cd0aa5)) (q (w 0x88c10746e98806 0x1bb6363841e8dd7 0x83a377c1e9083d 0x1bce0b186f18196) (w 0xce41ff80bd0c61 0xeac0ac83ca8c63 0x75c0f846f58766 0xdae1b586e88def))) (q (q (w 0x1ba61a9834f04d9 0x9b237cc38d04d9 0x9b237dc313061e 0x180a18cc31b0632) (w 0x10fa301c2ed0552 0xef413646fd883a 0x1c0620b843c8dff 0x1102381c1e90839)) (q (w 0xc405c4705871e 0x1c261c985a88e0f 0xc9a1cdc66d0735 0xf34137462d8c5a) (w 0x150c29d82f90d82 0x15242a5842f0862 0x10f2137c2870046 0x8c17c81f307ee)))))) (q (q (q (q (q (w 0xfe40f9470b8626 0x10c4385853a87f3 0x9bc2a5842f0a86 0x1c222a1c5510d56) (w 0x1984011820302b6 0x9f4183420385fe 0x80c1fc87098046 0x1aa4330420388b6)) (q (w 0x2f406287090a7a 0xfe6191832705a2 0x66c07f824d0a7d 0x14fe248845d07ba) (w 0xc021fcc38507f2 0xfe2384c02304fa 0x123c26543f9857e 0x17e15c805f097a))) (q (q (w 0xeba25ec40f087d 0x80e14683ab0406 0x6ec26543f987f2 0x1c2e15e82c107d2) (w 0x17e248848900bd 0x1c2c101870d8646 0x8c16882d304da 0x153c1c7838d0b52)) (q (w 0x12f42a4854107f2 0x5dc0bd84ac8047 0xe8c130838d0796 0x14ec2aa83410046) (w 0x1a4a011c54b0862 0x10c429d81d708ee 0xc9405e86cf0a96 0xafc38482d10a7e)))) (q (q (q (w 0x8c22c83cd0a9e 0xe142aa83410a86 0x152c35986ab0aa2 0x75c0ac820a8047) (w 0x1aac01184408407 0x198435340238a86 0xd9437283050a96 0x1514361868d05b2)) (q (w 0x15442a385430046 0x102c137843c8047 0x1544011840b087e 0xedc1b040238d56) (w 0xbe40f9426f857e 0xfe636083fa86c3 0xb0402c84b10995 0x126c26983690a02))) (q (q (w 0x16a424a865308c2 0x75c0e683230a7a 0xfec1fe82d1038e 0x14ec1fc83e107be) (w 0xc5c2a5843106de 0x15442a485410df6 0xe3c21c8287051e 0xd041c2826f0a9e)) (q (w 0x1b0c355854d061a 0xdfc1cd849887c3 0x9be15f826f06d2 0x11241c181fb0741) (w 0x19b431e82b7064e 0x126424d84850c56 0x7ee1a0828f06d2 0xfb21cdc43d0d55))))) (q (q (q (q (w 0x12321fcc3c70376 0xed422284b90c56 0xfe42d481c107da 0x7ec15e82c10996) (w 0xa3c1a0826f0a9e 0x1a840eb836083f7 0x100c20781fb0a7a 0x152437d85510736)) (q (w 0x152c218853b0a82 0x15041b7830d0d56 0x155436183e10a9a 0xf4a0fdc5470046) (w 0x116a081c6c10206 0x40c1fd426f87a6 0xc5c274854106de 0x1b0c2a886ab0816))) (q (q (w 0x40e2a3802303f6 0xc9a0fdc43f0d55 0x121431582b901d2 0xafc1db83d70956) (w 0x1a8a074c341051e 0x1a8429e80c500be 0x17c168870c80bf 0x10c429d83410e16)) (q (w 0x4f202fc3c70a96 0xfdc0f981f10156 0x9b402f84590d7a 0x12f42d481fb081a) (w 0x152c1b784310a76 0x3a42a7838f071a 0x1aac2a885490a82 0x17e1c2854d051e)))) (q (q (q (w 0x155402f84410d55 0x1aac2a886430d86 0x8e01185470206 0x17e15782a50669) (w 0x1b0a074c3510da5 0x40e2a386ab0d96 0xb641b2805f0df5 0x7ee13e86bc80bf)) (q (w 0x9b21a8c3010a82 0xd4422043618552 0x8321a8c2d906ca 0xd44361436f83ae) (w 0x151408186ab0aa2 0x17c07440238046 0x15403b405f8df6 0xfec17083fc81d3))) (q (q (w 0xb860eb86d08207 0x24a1a8c149072d 0x10142244097812e 0xf86131835c8737) (w 0xfe612c84b70811 0x922202c2a30d0d 0x2a418244098446 0x10341fd447785ba)) (q (w 0x7840ee448585a6 0x12de0ed8210895b 0x832265c1c707f9 0x11f410044d38c3a) (w 0x13a60e381f088fb 0x140621e82ef0839 0x112a29dc2bf07b9 0xa3c193453d8436)))))))) (q (q (q (q (q (q (q (w 0x3c005851e8a7f 0xfea2a0c0050ac6 0x65a2a1c2ef05ce 0x6d40ca454580ce) (w 0x31431683688a8f 0x152e0d481948a93 0x15360cb86090331 0xa622a7c2e70b4d)) (q (w 0x15461d983ad054a 0x9222a0c5630a81 0x8b42a04555845a 0x20c07345a78462) (w 0xa1c136408381c6 0x74420783fc8b53 0x83c046820a8c13 0x3840bc805a8c5b))) (q (q (w 0x84c100466181be 0xf6c0a786108d1b 0x1a8e15082ca8c23 0xd82353c089022d) (w 0xcf619e833b05d2 0x10041fd81e503b9 0x1aae13d827686c3 0x1002359c30b060a)) (q (w 0x79420046c185b2 0x1002361c2d907f6 0x1b0e16c86c303ba 0x1b2e08a81130331) (w 0x10f2367c47903f9 0x199c2f346e5872e 0x1c0e22787028e13 0xc2c182801f0d55)))) (q (q (q (w 0xcec15783b08d57 0x5ec1e5470b8522 0x61e36781868e1b 0x6040fe812f09d1) (w 0x10f20c0c47508c2 0x77409584758b52 0xec410281dc89d3 0x114422982a303c2)) (q (w 0x95423a45a9877a 0xff41fd80910b52 0x10d438485430816 0xeca23ac40b087e) (w 0x40a152c3ad054a 0xea4148845b05ea 0x18ea1d4c54307f6 0x10bc2c745a9833e))) (q (q (w 0x16a62d4863b8b0e 0x16e62dc842f0bd9 0xe8c2dc80630b51 0x116c1d582f5076a) (w 0xe8e14383fb070a 0x163c2d4c4310ab1 0x1704060850e8b73 0x12ac1ee82bf0bb6)) (q (w 0x60c237846d0ca6 0x1742060c5b9033e 0x372387c5610862 0x154c04e80c100ae) (w 0xac40404711862e 0xb4438881030676 0x48c1c283fd0122 0xe5c0a5814900c6))))) (q (q (q (q (w 0x9542a1828704da 0xf72158c37907f6 0x12ac29d84d70586 0xac40d0818308da) (w 0x6860118063070a 0xac62b484310bd9 0xea41d184590342 0x57c1048205048e)) (q (w 0x150c1368475029a 0x7740a4837904aa 0x24414383970246 0x90a0d0c3fd07f6) (w 0xacc121c0df049a 0xb0c26b43a3855e 0xa8c15382428587 0xc5c04e83a30762))) (q (q (w 0x11d4385820f0206 0x48c0ee81490242 0x11641fe8091072e 0x150c143826d054a) (w 0x90e1bc83fb04aa 0x1ac06880570101 0x3ec2dc406b8082 0xfec048806b00fe)) (q (w 0x3f4268406b87fa 0x20407dc0fb0b16 0xa441d882b30747 0x81c123814b00d6) (w 0x24409181dd0486 0xf441cb814907fa 0xa1c13681a1054a 0xde41fd82550a86)))) (q (q (q (w 0x10bc218855c80d7 0x16d421985648343 0x3e427841a18342 0x90e07c84fc840f) (w 0xafc1b482070682 0x1ae035843c8753 0xf762bf80bf0a2d 0xb22268c4330b61)) (q (w 0x40c19783ab0556 0x150c1fd845905ea 0x8240ee45178502 0xe5c19e83b10246) (w 0x10f433382910556 0xa0404882550592 0x1ac28b83fd07f6 0x17406082b0867b))) (q (q (w 0x68c0a48027048e 0x394015843d070a 0x8240ac8531013a 0x11d430486bb040a) (w 0xff404882d104aa 0xfec17b82f9062e 0xab41548269059e 0xaac15083b1029a)) (q (w 0x150c19e81030592 0x1b92013c06b0502 0x8a015c1dd0246 0x116c1e8802b004e) (w 0x24403582810a2e 0x10f2013c3fd07f6 0xdec298826d0726 0xeac1d9860902b2)))))) (q (q (q (q (q (w 0x40c36e832f09d2 0x9c1e083cd05ea 0xfec04882550a86 0x10c42b7402787fa) (w 0x10bc2d8402b8be6 0x9e013843e80bb 0xa941d6870d041d 0x2c002848080d7)) (q (w 0x69400240c18bca 0x69406042ab8356 0x69429842f78356 0x5b40b4432f8356) (w 0x2c0028520867b 0x44c0c943858af6 0x4b40058005022a 0x64c020868a8727))) (q (q (w 0x3c1c244e9832a 0xe4e0078392870b 0x14005800f0a45 0xf3c0c945178b1a) (w 0x106e33f841a8a43 0x1062017c02f0169 0xd0c28d44198836 0x99c16543438682)) (q (w 0xade14782b68837 0x7da29dc2dd0d65 0xf442a845698272 0x14341a585cc8adf) (w 0xf3412743438686 0x15fe20584528a1b 0x4b22e6c21d0491 0x57c2b7467f8356)))) (q (q (q (w 0x1836201860c8adf 0x15121a1c343095d 0x19c0c844af826a 0x65a09ac1ad026a) (w 0x1a9c22c801b0042 0x68a2a2c1f503e2 0x1a2e21e843f050e 0xbbc13181a30881)) (q (w 0xcea0d1c68b083a 0x98c20d433b819a 0xb3413082ce8837 0x5c40bb8192859b) (w 0x10c0b442cf88b2 0xe1c1ec4169832e 0x1aee1fa8370870f 0x91a36ec0330169))) (q (q (w 0xb1c13646e58446 0x22c00182768e17 0x8dc22a408b85c6 0xe760a7839c8e1b) (w 0x8f611e8127047d 0x93211fc6410499 0x2440ef46418356 0x7c2388c1e507ee)) (q (w 0x7ec180471383ca 0x1c56021819283f7 0x7d40f8808903bd 0x1c661e8845a8e2f) (w 0xc1a38dc2770611 0x29405c471d84ee 0x584311471f805a 0x1c5638a81968c47))))) (q (q (q (q (w 0x1c86180827d0881 0x1502391c27f006d 0x1502392c1bf0372 0xdca393c1b7037a) (w 0xbe42a7437384ae 0x1c0e17987028a9f 0x192a2ffc3650bfd 0x94c202464b87a2)) (q (w 0x14c60078530880b 0x188a2b4c0ab0ad1 0xc4c390462387a2 0x12ce00384b28e43) (w 0x120a06ac0d50535 0xdd41fc429b8cbe 0xfe6333868a86eb 0xa62241c01b0d55))) (q (q (w 0x1a2e1d583ad0096 0x146a298c12d0a61 0xe1228dc5db01e6 0x107c1fe43858af6) (w 0xcf40c846ab8b42 0xcf611782468323 0x7ca394c2a10531 0xdec345472b83c2)) (q (w 0x1cbe1bb872d84d2 0x1cc60ef80030279 0x1cce1bc837b07cd 0x7d239ac01b03e9) (w 0x11c274473787f2 0xeac025816489d3 0x4e4089404b875a 0x103c1fc81f08e73)))) (q (q (q (w 0xa941e5473b839a 0x3c365473d875a 0x6ac09682ab0016 0x3c235473f834a) (w 0x6ac0d282ab0016 0x2c00785088e83 0xe2284c5e7000a 0x21c10647438512)) (q (w 0x59e0b3820c8e8b 0x1d1e10e81270cca 0xe823a4c0a703e5 0xd9422d44a7894e) (w 0xb840a086f68e97 0x2c00781188e9b 0x14c23a7c377000a 0x3c08947518396))) (q (q (w 0x1d560d2868e8ea7 0x172a175c2eb0839 0x91a20ec519068a 0x12406847578356) (w 0x1bd2316c62d041e 0x1bd612b825304ba 0x1afa3acc2d907f5 0x1d443a3475b85b2)) (q (w 0x1a0c33883da8ebb 0x151e1e785468ce3 0x1d421b8c3710761 0x82a3afc1b7037a) (w 0x840f9476183ae 0x114a010c1d70dee 0x9ec34344198832 0x1926182830b0c92))))))) (q (q (q (q (q (q (w 0x1cd2316c32d0c59 0x5cc38a4687803a 0x1cf40bb83ac8e6b 0x1d9605481f28ec7) (w 0x1836192860d0891 0xe3c280c5010881 0x2c00784e68ecf 0x139e27a800509ea)) (q (w 0x3c00580050a49 0x4cc0fa45258bc2 0x3c00281148bc3 0x1dae3a786aa8ed3) (w 0xf8e22983e30879 0x15ac2b2c4290ac9 0xf8e1f182468edb 0x44c21681f10e49))) (q (q (w 0x1406081b9025a 0x105c298800f0016 0x1b141f1837d0816 0x3021f1c2470372) (w 0x1d3c2988651085a 0x8cc21a8709001e 0x1502362c3e3045e 0x1408986c503e2)) (q (w 0x1c240058531001e 0x8bc119812d086a 0x10f21f1c62707c6 0xa3c2e046c58816) (w 0x1dbe111820a8e4b 0x15023b8c43108d5 0x88c22947738862 0x1dd61e7802288a7)))) (q (q (q (w 0x10ae215842f0bdd 0x17ba3b8c7710a3d 0x1db43bbc42d0862 0x1de621885b48edb) (w 0x17123bdc43109ed 0x14295477d8862 0x16a3bfc00b001e 0x16e07380e10076)) (q (w 0x1e062fd842d0ad9 0x1e0421084270ad5 0x175c21085d88f03 0x3d407c84d68f07) (w 0x1e16005801281eb 0x11aa3bfc5cf0efd 0x1e1e005800f000a 0x8bc12447898bbe))) (q (q (w 0x30600780c08f17 0xae60c1848b0571 0xb6434f86490671 0xa1c2ff448b86ca) (w 0xa042ff478d84fa 0x10140fd45ff84f2 0xce434085530f1a 0x16c2340c2d906ca)) (q (w 0x10c421785610156 0x1e3e15983ca8f1b 0x1e4605180a50229 0x1762363c1e50d8d) (w 0x10b421385d7081e 0x10ea363c6c70ac2 0xe7221dc37d06f2 0x240ee4793876e))))) (q (q (q (q (w 0x95412f829a8f2b 0x75c1ff479784ae 0x1e6e0db824a8f33 0x962193c47d064d) (w 0xafc1ed4259868e 0x11f620184ca868f 0x65212cc34904b1 0x1de42ae434982c2)) (q (w 0x1576019826c8997 0x18323bcc0ff0b61 0x149a306c63d0ca6 0xf3c22d45278462) (w 0x149e11685268ca7 0x1196100846501d5 0x10fc3cec287072d 0x64c00e813e8f3f))) (q (q (w 0x1e8e18c84408f43 0x9b222ac40b08a9 0x1e961f48669055e 0xdae1ce836b088d) (w 0x7723d3c3410891 0xbb43d247a98122 0xd04062860c8f4b 0x1eae14783268c1b)) (q (w 0x1eb60b58177075d 0xfa41f583c70df1 0x1be6162870a878f 0x53c0fe43c7878e) (w 0x1ebe0e686d08e17 0x1ec61fc81e50345 0xd422a2c7150a89 0xd4632186c5050e)))) (q (q (q (w 0x1b1422a828706ad 0x105c3cf47b38c86 0x1de42c347018e02 0x1e7e09987168ef3) (w 0x8021bfc37f07b1 0x11e60a7861b08f2 0x92412681bd0a4d 0x57437845278ef2)) (q (w 0x1ed621485f08de3 0x137a01bc289006d 0x65a160c2c1057e 0x179a3dbc1ad0266) (w 0x2c3b447b98842 0x2c0684769825a 0x59c10547bb801e 0x3062f280c082cf))) (q (q (w 0x7c21f5c39107d5 0x1400587bd8226 0x9ac1ae86328f7f 0x10a42e847c184d2) (w 0x8423e2c5d70f87 0x14623ddc7690f76 0x108c2e847c7884e 0x163a3e5c5d90f93)) (q (w 0x10bc26d47cd8846 0x1f4621785f28f9f 0x1f4e270842309b5 0x140a3eac4310af9) (w 0x7440b347c78f8e 0x1f660ab820e8faf 0x1e123ddc5310f75 0xfa23c2c005001e)))))) (q (q (q (q (q (w 0x35a351c6d90d46 0x37a36cc0010006 0x2ca1a7c34f0136 0x51438b47db8132) (w 0x1efa3eec4410c86 0x10bc23547bf8a62 0x1f8608b87bc8fbf 0x157a33ac6750be9)) (q (w 0x514297455f8efa 0x1df60fa86250172 0x17ba2fdc7b50bf5 0x1df22f7c4210846) (w 0x1d223bec0a7062e 0x10bc2e847b5839a 0x3fc2d880ff0fc7 0x191c26181148fcb))) (q (q (w 0x13403c47e78416 0x1f8e3f185b08fd3 0x1f2a3f5c0ff0e1d 0x3fc3f287eb0efa) (w 0x154622c85508fcb 0x10ae2dd842b0b69 0x123e22c83b9091d 0x2c002800f09fd)) (q (w 0x16d60eb842a89ff 0x2c002800f092d 0x50e0a1852e892f 0x14be11d817901bd) (w 0x11641d6816d0095 0xfec3d483fc8097 0x1ea60bd83ac8b77 0x10f23f5c7e50b71)))) (q (q (q (w 0x108c2cb47ed881e 0x10bc3be85868fdf 0x115a2c3c7eb0fca 0x11641d5804b0652) (w 0x163c2c387ee8653 0x3cc28345878fca 0x53c253848c8efb 0x1f960ec8116894f)) (q (w 0x1da23f5c59d0889 0x1fc60a487ef82d6 0x1592240c42d0901 0xd942d84565885a) (w 0x84410f87688fe7 0x6f41c247f5841a 0x1554124824d02e6 0x16ec09183968fef))) (q (q (w 0x190c20586c50636 0x1db4127861907c6 0x8bc3a7431b8b0e 0x3f426347f98466) (w 0x14c40b344c781e6 0x1f5c3fdc1bf0372 0x88c2d986e50372 0x1f5c1a886188faf)) (q (w 0xc6c2c386e50eda 0x1e1e21887868637 0x1f5e17f82f5016d 0x1c9a3fec4670341) (w 0x13323ffc24d0866 0x132c3ff843301fa 0x11ba3ffc5870aaa 0x18c30d85290c1a))))) (q (q (q (q (w 0x3c00285310016 0x5241c285250a72 0x15543ff83650c4a 0x199c18d876d0046) (w 0x84c12681730336 0x1ff2306c5870492 0x1db43068241081e 0x161c124824d02e6)) (q (w 0x184426f431b8636 0x137e26784dd09c6 0xf2218dc31b0c31 0x99413483790596) (w 0x1836298876a8793 0x14c420083310421 0x131a198c74f0ed2 0x17341b38331037a))) (q (q (w 0x87c35c8667049a 0x5243dd43318492 0x87c19883650c4a 0x173433386b90492) (w 0x1db418d8619049a 0x12d41ed431b8b0e 0x84c05f84788663 0x155403082490a1e)) (q (w 0x6e40e1877f09ae 0x1dae126819b037e 0x1b1432647fd8af2 0x19323ffc24d0292) (w 0x1dfc11981770afe 0x1936126878b0ffe 0x79c1ff87d709a1 0x161c363824903c2)))) (q (q (q (w 0xb0c030861083cf 0x6dc3bf44d189ae 0x66c0f384d10d5a 0x175432685db049a) (w 0x8c2c385790ffa 0xc6c2b085d30eda 0x1a74313877e83cf 0x1fcc1a146118b9a)) (q (w 0x180410986710866 0x1ab435c82490586 0xb0e2c384090bb6 0x1dfc1a1c21f0491) (w 0x173430885d50586 0xc6c2b085d30b0e 0x2fc28841e783ce 0x71c0f980a10f7e))) (q (q (w 0x286096820103fa 0x11ec23880630305 0x14941c2814f0142 0x8cc109878b0d62) (w 0x286126819b0492 0x186a0c1c0fd09b9 0x60c2ba814f0d9e 0x29c0e386c500c6)) (q (w 0x5040fa81f10e2e 0x66c05086ad0292 0x924126878b0426 0x4b400787be8307) (w 0x8c0c181e683fb 0x9342c341838b0e 0xc6e22c83c88587 0x7f41e4c1e10da1))))))))) (q (q (q (q (q (q (q (q (w 0x6e40c186e10636 0x161c0f382c3037e 0xcc226ec5870492 0x53c2f18181057e) (w 0x1fdc0fe85250a72 0x5cc10986ad0aaa 0xcc6126819b0492 0xf7228ac0f30a29)) (q (w 0x12ac28d80eb068e 0x614239846d08be 0x1cac04f851500c6 0xcc4120865b025e) (w 0x92412681730336 0x60c2c381e70046 0x3f426f40eb89ba 0x8c126819b00c6))) (q (q (w 0x5040fa41858582 0x61e0a781868583 0x60c26e80eb0309 0x72c0b340eb8b0e) (w 0x1b942d981b90ff6 0x1d1c0fe41678446 0x9340dc81bf0ea2 0x79c37081670636)) (q (w 0x161a0b3c0eb0b0e 0x19c20c1c0eb0812 0x14442f1834b057e 0x66c0fe85390a4a) (w 0x9241268213043e 0x61635c86ad0b9a 0x131a18dc3650b89 0x1ae40b38183030a)))) (q (q (q (w 0x3ae2c381e701d6 0x6e40df875d0efd 0x8c3b58579049a 0x59e2e985cf0b0e) (w 0xdac22383f10bad 0xedc25484c1073a 0x84c0f085db0302 0x6dc124877f0142)) (q (w 0x9340cd814f0d5a 0x1a32050c5d30af2 0x143c124862f017e 0x176c30d86b108de) (w 0x28426b84d100c2 0x15e40a7824d0336 0x59c2ea85d30b0e 0x186075802303ce))) (q (q (w 0x1ab40db85cd0efd 0x59e07784d68143 0x1ae428782c30142 0x1862c380eb00c2) (w 0x1e1a050c37b0095 0x169c3a7804b06f6 0x131c0df81730aaa 0x924030824d0dc2)) (q (w 0x3bc28740eb8b0e 0x1dfc26b855501df 0x5cc37081bf01d6 0x3ae2c3824d0492) (w 0x3c00585bb0901 0x12c1bd844d000a 0x5cc35687270ff2 0x161c124822f049a))))) (q (q (q (q (w 0x60c35884c68307 0x59a0c1c58700c2 0x60c3bf850f0d5a 0x9240b986b1045e) (w 0x1da20b3c587049a 0x1d3c025873d06f6 0x3cc3e3418388b2 0x9242aa81e908ce)) (q (w 0x79e3128618830b 0x6840c281830292 0x934124817300c2 0x1c3c0b380eb0b0e) (w 0xeec351866a81d7 0xccc3fa416788b2 0x1da429887bb0766 0x92c399874f0442))) (q (q (w 0x70c35685cd0d3a 0x131c3bf418588b2 0x6e435c8249043a 0x3ac0c2824d037e) (w 0x1da20c2c58700c2 0x1d3c22c85510e5a 0x1da407985108343 0x87c3a7877f0e7a)) (q (w 0x92422c8223043a 0x3ac2c380610d72 0x1ae42634185830a 0x161c0c2870f0d5a) (w 0x59c0fe40eb81d6 0x14c20b3c4590e66 0x5cc050c74f0142 0x1b8436881e102ce)))) (q (q (q (w 0x59e2c3806101d6 0x1fe4194837b03f9 0xf240c14185845e 0x1840758367030a) (w 0x59e0b981670b0e 0x59c3a481e10141 0x934075806102e6 0x2862c382490b0e)) (q (w 0xdec1d682050da1 0x87410f81fd0e9e 0x184050824908b2 0x932030c58701d6) (w 0x29c0fa80a18282 0x161c075806106ce 0x3f43e784d481d7 0xd9435687e302cf))) (q (q (w 0x1862c3806101d6 0x3ae07f80f909d9 0x14a20c1c77b09d5 0x616007800b000a) (w 0xb0e07c80f309c9 0x612194c5e3092d 0x10a42c741858b86 0xd1e21080c08663)) (q (w 0x8b411880f909cd 0x9240bf80610586 0x52437b85008697 0x13121b5c1230282) (w 0x1ab41cec0fd01f2 0xd2e0bf80610696 0x16fa1d9c23103f9 0x196c38b43dd8fa2)))))) (q (q (q (q (q (w 0x1841a580ea87e3 0x1c24298434b82fe 0x80e10f820288bf 0x177a236c313072d) (w 0x14c4284846f8846 0x1206118879a88e7 0x125e2be84230b01 0x12ae05480ab0231)) (q (w 0x17ea268c2310dbd 0xa1c37e44dd8bde 0x72c280839704c6 0x2fc10042878da2) (w 0x2fe2c086750a32 0x2c09680050ea5 0x190c2a783fa89bf 0x9ec18f45158816))) (q (q (w 0x77a13dc3050616 0x51409e86d10006 0x110421f84170e2e 0x1ad4010811483bf) (w 0xf4c1d386a104aa 0x1d840eb820d008e 0x5043a844178446 0x16cc37281f303ea)) (q (w 0x3c3de45298446 0xece2aa83b28aeb 0x1ab4273822d0585 0x9241268173098a) (w 0x13642aa878489cf 0x92226cc0fd098e 0x59a2c3c6670766 0x161c12681490c4a)))) (q (q (q (w 0x1c5a0b3c39d098e 0x139a2c3c6670346 0xf24120406f80de 0x9240de81b70766) (w 0x5fc3338167049a 0xece21184f682cf 0xf260b380fd0fa5 0x9340de84730da1)) (q (w 0x139e0bf84810aaa 0x1a540de87af0481 0x59c2738249049a 0x1c5a1e4c17f0792) (w 0x1372273c6d10e62 0xe720b3c1670792 0x1eaa037c0f900de 0x1ac40b343c9818a))) (q (q (w 0x9322e1c2c30b7f 0x3f427045cd86a2 0x14622f1c3e30dc2 0x16fc2f185cd01e6) (w 0x3cc28945cd82ce 0x17342df84230bc7 0x10ac18b81de8b7f 0x170c0b3817f09ba)) (q (w 0x1ae416141678b7e 0x87c1b584fe83bf 0x199c124824d043a 0x1ae428c45bf8d72) (w 0x16fe0b380f30b7e 0x13fa1d9c0f90766 0x1d2430a44ff8a22 0x58c3f0451183ae))))) (q (q (q (q (w 0xecc28884dc8b87 0xece2df843502ce 0x59e1d9840902cd 0xece2f5842f0b6d) (w 0x17aa204c6830b91 0x108c2f945118846 0x108c2f645b78bfa 0xe22e6c5f90b7f)) (q (w 0xa1603b807d050a 0x1d0a2f6c2310cad 0x5f43c745ef8296 0x18061b2875a8bf7) (w 0x1d021bcc3790d01 0x2243a246118bbe 0x151622c85448c9b 0xf1a32bc7330cc5))) (q (q (w 0x18b410743c78252 0x68e33381a28c5b 0x1f72331c6670f61 0x1ccc3d2466b8246) (w 0x6ee0dd83c68ce3 0x1da21e3c6f50b85 0x9541fd45c382e2 0x1a0611685088ceb)) (q (w 0x117c002800b0ae9 0x10d410e836b025a 0xe1a096c1730cce 0x1e221b5c611076e) (w 0x3bc26b43878846 0x6cc12640ef898e 0x1492346c0230aeb 0x6ac0d2822d06d6)))) (q (q (q (w 0xdae12682490336 0x9240d581a50d01 0x8b41944681849a 0x93412481ab034a) (w 0x1a8e11886368653 0x1f2a35ac0ed0a1d 0x1b3e01186c782ce 0x1bdc0c786650d55)) (q (w 0x93c26e845b03ae 0x17420c7c6cf0e32 0x111410c811b04b2 0x10dc1c58389088e) (w 0x108c2ee85a30a5a 0x100c3ac411b880e 0xd1422385c50433 0x60212cc21b0a7a))) (q (q (w 0xe260118181829e 0x924109822d0c22 0xf6425a82590a26 0xedc211857d0236) (w 0x40427b411b8336 0x18440d887b509b6 0x66c10d81810046 0xdac109838884b3)) (q (w 0x117412c85130492 0x66c08d84c1097e 0x108c2f5857d049e 0x185c21185f3049a) (w 0x46e2df84dd031e 0x107212cc2310efd 0x86c29e84470432 0x40427d42198a32))))))) (q (q (q (q (q (q (w 0x9040d887b509c2 0x9241268173017e 0x130423085190436 0x17e42fa83b70432) (w 0x2fe30b85fd0b02 0x12a425a837f0f25 0x84c0cd80230302 0x1604124824d0d02)) (q (w 0x2fc2fe85f9076e 0x137408d85f10bea 0x1f2205fc18f049e 0x2fc38c802302ce) (w 0x46e091879e8203 0x17620c0c6a30f11 0x2fc38c802302ce 0xe1c28440bf8202))) (q (q (w 0x2fc32986ce8203 0x63e33986d0817f 0x4020b4c1690325 0x1b3c3c586390c82) (w 0x18e429840bf817e 0x8660ea87648203 0x1d440f881890415 0xdae21185ac8313)) (q (w 0xd221bfc1d90ec9 0x3fc3e6434980ca 0xe2e04a80b28713 0xce21ecc0ff0ef9) (w 0x3fc2c7440786aa 0x10de07f8522883b 0xae21c4c0bf0711 0xf441a442b980c6)))) (q (q (q (w 0x111e24382b68693 0xe24243c0ff0b2d 0xb9c38d4389817e 0x151a171c2e304c6) (w 0xb8c35944a980ca 0xa66151829885c7 0xa2a25ac1330325 0x100201ac391006a)) (q (w 0x1af2046c08d011e 0x42c26244bf85da 0x3fc28b44c5821a 0x142629b835a89f7) (w 0x2a28bc0ff0b19 0x1002291c73f0c6a 0x14f60ec852d85ba 0x94612a82510601))) (q (q (w 0x129213ec27d04ed 0xb5c06a44a5829a 0x441b040d584ce 0x45216bc25704aa) (w 0x111c29f454782c6 0x16063ea8556888f 0xc22204c4090b8d 0xc922d1c01f0036)) (q (w 0x3d42794325818a 0x10c42f540f5873a 0x3fc2c8439d8ace 0x3fc2c445678ba6) (w 0x111e06284468b7f 0x171e2c580f709e5 0x854246859d0d05 0x17542e085d30e4a))))) (q (q (q (q (w 0x3b427645dd8b16 0x3dc27240ed8a0e 0x30c10d832689cb 0x42c2dc40c3851e) (w 0x85420444ed8306 0x10262e484bb0b12 0x3fc2c982bf0a91 0x10262048567051e)) (q (w 0x18ac14785350a7d 0x109c28f44bb8cda 0x144628885f48a0f 0xf2229ac77508b5) (w 0x98c1ad43c9829e 0x41c26b454984c2 0x452083c4c509e6 0xd6a262c06703b2))) (q (q (w 0xfa41ff82a905d2 0x6d40e38403076a 0x8c0ff84490896 0x18ac0a784610972) (w 0xa3c29f8327092a 0x3ec19f8567018a 0x6413b4327842a 0x159a1dac3090172)) (q (w 0xc9c1e780230792 0x13ea193c33f042a 0x6ec0538707097a 0x108c21885970ab2) (w 0x3ac127858f0a6e 0xe0c15d43c98b16 0x163c0118063094e 0x124424483c9079e)))) (q (q (q (w 0x1644062828f0a7e 0xc9e07d833f064e 0xc9c1c1c5bf0b81 0xf26179843e864f) (w 0x6d4329848f06b6 0x29c03083b48897 0x17642b083b58896 0x174427984230862)) (q (w 0x152407d80ff01ee 0xed42ac40f7864e 0x3ac21185970862 0x3dc2c5858f01f6) (w 0x14ca07bc3270a92 0x1b5c26643278552 0x59c34643b58b4e 0x123e05f86188897))) (q (q (w 0xaa4157839908b2 0x93c29b835b04d2 0x12f412c44a78a92 0x136212cc2490c4e) (w 0xc9c0df81b90386 0x135e127853706b6 0xff420784310f11 0xb740b383b50c42)) (q (w 0x1af431385ed0046 0x3f426b8459079e 0x7e4253824f04b2 0x96607b854906be) (w 0x3dc3e5844b0c31 0xa8c3d68326894f 0xbcc1c7835b0efe 0xf3421f84bd0882)))))) (q (q (q (q (q (w 0x136a12cc4a704b2 0x112c1da84310dc2 0xed607e838f8c4e 0x3de07b835f04b2) (w 0x96600180890e39 0x129e193824f0a11 0x135e2ed80ff0b31 0xed41af450981ee)) (q (w 0x3de28480f70bb6 0xed60ff847d0891 0x108c23ec41d0ba1 0x121e24385d88a13) (w 0x19040c045098a12 0x17440b380230aaa 0x1904351860c8303 0x179c0b380230aaa))) (q (q (w 0x18640c084230bb2 0xc920c0c50906be 0x1fac29f453385a2 0x3fc2ee4589876e) (w 0x14ce19f85328b2f 0x8022dcc74901d5 0x11641d7814d018a 0x118431585330d7a)) (q (w 0x130425c82af0546 0x100c179844906b6 0xcfc07b85970a92 0x14fa100c181087e) (w 0x16e2299c6830b3a 0x130423081ff038e 0x10fc19f84030892 0x162c06284310ab2)))) (q (q (q (w 0x8060c082010b1e 0xd6c138829f06e9 0x14dc223858905ca 0xcfc12785910812) (w 0xafc2c7858307de 0x9c6062858b0b26 0xa7e0fc87110b71 0x58413b84ab060d)) (q (w 0xeac01183f50ad2 0x1af422c834b075e 0xd6c15782a3053e 0x10fc2c5854905e6) (w 0x163c218855904e2 0x3dc1008215042e 0x922100c181086a 0x85e1da82158426))) (q (q (w 0x1102138c6890499 0xa7e2a48271072e 0xe0c0c0820101ee 0x3de07b8181053e) (w 0x155429c418189ae 0x138c24082018d5a 0x6041af85db01fa 0x3c427240f781ee)) (q (w 0xa7e38c80228303 0x1772172c46f0bcd 0xc5c2e343758812 0x14241dac31701d6) (w 0x193a204c0f707eb 0x93c10b4447817e 0x125431584610972 0xa3c19f80c5091a))))) (q (q (q (q (w 0x102210bc5c10ba6 0x1dcc3c4446f891e 0xedc25d8682891b 0x126424d863d073a) (w 0x12ee15882bf06d2 0xf6a260c6e101e9 0x1d5c12385250336 0xda424e845d047e)) (q (w 0x1a8c3648329057e 0x8c19f845b06e6 0xcfc26084bb02ce 0xd6c134835f061a) (w 0x81c18b821705da 0x3dc10b846f062e 0x1ab407a42078812 0xc5c2aa86950efe))) (q (q (w 0x102407b835f091e 0x8fe2408788842f 0x60a14fc167053d 0xa7c18b832981f2) (w 0x81c07b848f042e 0x19043a742078812 0x142410bc5550d46 0xd7c18f829b00c2)) (q (w 0xbb4103854905ea 0x10e41fd429f81ee 0x14ca1b9c3e5049e 0x174c2ea80c5042a) (w 0x13c407c85c0842b 0x8c197824c87b7 0x7cc29e86c90696 0xf6c10a824f0976)))) (q (q (q (w 0xabc1b9837505f6 0x197c30182ed06b6 0xcfc186845905ea 0x3dc103829f062e) (w 0xdce075870e842b 0xdd60f986bb0e6d 0xa7a1edc0eb0b8d 0x1c3a1dac0f7076a)) (q (w 0xed426083750652 0xa7c18b82150756 0x15241ad8405055e 0x116417a82fb0cbe) (w 0x81e07b82ed040e 0xc5c12142158b6e 0x3dc10385db042a 0x81e13a84b281ef))) (q (q (w 0xf642c580f10a1d 0x25405180b481e3 0x90e13083e0842b 0x9d607b86430a11) (w 0x4040f9429f891e 0x40605387b50bc2 0x1f0408082c30f95 0xed607b82750c32)) (q (w 0xed4011834b0f95 0x1ac407b429f853e 0x190c13a829f076b 0xe2430c427581ee) (w 0x3ac3e5429f8f96 0x3c41ac86050713 0xa7c17a865f01ee 0x40430c429f84ea)))))))) (q (q (q (q (q (q (q (w 0xc7c134848f00c2 0xbb407b824306ba 0xa7c1da829f04ea 0xe7434283fa8203) (w 0x1ad42794243849e 0xc5c176c2c3053f 0x163218fc2750202 0x13d42d982350216)) (q (w 0xc4c18f83570b9e 0x3dc13a8101062e 0x97412f835a81ef 0x3400384368203) (w 0x92413ac59f0022 0x9541fd8101089e 0x1bb207bc0f704ae 0x186418fc49f03ae))) (q (q (w 0x3b60c080ec86af 0x7ca0c0c0f7092d 0x1bc426943b58a9e 0x11c063811487b3) (w 0xe621f0c76106de 0xaa41e78549055e 0x93c29b835b04d2 0xaa41ab84968553)) (q (w 0xaa6127853701ee 0xc9c0da810d099d 0x3dc2b8835b0af2 0x4361e7824f0a6e) (w 0x3c00580690d95 0x6bc0d481b5000a 0x18241ad8269064e 0x93c29b83cf021a)))) (q (q (q (w 0x3fc2bc410d8552 0xe6607b81b58ae2 0x1c3c20e80ff0b51 0xed438282e0880b) (w 0xe6420281d70d42 0x43612782a9021a 0x6ce0d983cf094d 0x8c2bc81670b01)) (q (w 0xd7c07b81b30d72 0x31c08c410d821a 0xaa617f86908367 0x187406381150415) (w 0x6ca1ecc6f107b2 0xed435041b38196 0x8430c440983ae 0x3dc1af849707b2))) (q (q (w 0x113e24f861887b3 0xd5a237c24f0992 0x14dc24b846f07b2 0x155a1abc0f7049e) (w 0x3fc2b843d98862 0x1a8c320838488df 0xf6436481670046 0x93c2be8579036a)) (q (w 0xf660ae8114836b 0x83a247c3f7087d 0x111405e84b9094a 0x83e1db828f0b12) (w 0x18ac38784990751 0x1aca121c30d0486 0x4d407d43a9815a 0x100425b85310752))))) (q (q (q (q (w 0x118c1cf82d1029a 0x12e410982270cda 0x1624222820f017a 0xac41db82430806) (w 0xe74015824f051e 0x4d61278609062e 0xadc1eb83810839 0xedc15f845d0912)) (q (w 0xa3c19182b10922 0xac168870f073a 0x9a42a481350d7a 0x6d4127853706b6) (w 0xd7c086835701ee 0x5240c94135867e 0x53429884410c7e 0x19b4168839f0802))) (q (q (w 0x84c11384b908c6 0xac41db820f088a 0xe741278609051e 0xdca107c43f0806) (w 0x1164015820f062e 0x14dc1ad8269026a 0xd5c07b81b5049e 0xae19f835f021a)) (q (w 0xdca09ac2f5087d 0x434015826f00c2 0x3641ec82108057 0x9bc0eb856907c2) (w 0x1b52107c24f0a7a 0x1a84107824385fe 0x4341ab81b50056 0x1ae412780f706be)))) (q (q (q (w 0xd5c1af80f7036a 0x15dc35c83828057 0xae1af80f70056 0x43615782a30c95) (w 0xba417987990c31 0x604015810d06b6 0x83e17484be836b 0x84411283a70d55)) (q (w 0x3fc2b0420d841a 0x9a4135835a8423 0x58c25586d484d3 0x3643b0426b875e) (w 0xa8c135820d074e 0x83c1ad831f055e 0x75c015854906be 0xba41798798841b))) (q (q (w 0x1e64121820c84df 0x8360eb826f0dda 0x186215bc2210fcd 0x6d60c081b5041a) (w 0x10fa106c0f70b01 0x832174c6bd07e6 0xbce1af84050d72 0x9a41ad86fb0791)) (q (w 0xf343a6832684d3 0x151c1d8410d821a 0x1b5417484770156 0x1d8406c869285d3) (w 0x116c1748409074e 0xa8c157854906be 0x6d4179826f06b6 0x8641e340d98056)))))) (q (q (q (q (q (w 0x36422c83af0042 0xd6c15782a3021a 0xbcc015839904de 0xdd40b084aa81b3) (w 0xabc15183ab075e 0x8c1e8844b04d2 0xada086c57902ce 0x3641bf810d03ae)) (q (w 0xd7c07b81b505e6 0xabc1d5402b8056 0x366208835d0546 0xabc086c6fb0c85) (w 0x3c411184530b66 0xac30c840b041a 0x8ac2d987b282c3 0xac106861902c2))) (q (q (w 0xdbc023876082c3 0x127c264836f01a2 0x5840c0824f0a7a 0x8ac01083e0808f) (w 0xac0c0804701a3 0x344078404782c2 0x34601581610302 0xd7415782a304d5)) (q (w 0xac0b0826f01b2 0xf0420b40d988b2 0x75c3b7815f08b6 0xf840558528836b) (w 0x11c10181b501b2 0xac06881810446 0x414282404782c2 0x34607b85790ae2)))) (q (q (q (w 0x11c06883590219 0x34607b857b0056 0x75c3cc83b50c85 0x188c12740d98816) (w 0x1cdc0d585150956 0x8bc1198023070a 0x15e4157857f02ce 0x3441f1843f0df6)) (q (w 0x11c20580d90af6 0xae07b802b02c2 0x3400886a10a0d 0x16b412b8255000e) (w 0x15cc08083fb0816 0x3dc015825704aa 0x1af4107808a8057 0x11fc1cd40478056))) (q (q (w 0x1cd42f440d183fe 0x95c33a40d988b2 0x102c1e1826d01ef 0x117a080c6330da6) (w 0x86c2be4105839a 0x13406f410d8a26 0x606389843e82c3 0x198c0f286390181)) (q (w 0x29c3a481f5036b 0x15ac2eb81670046 0x6d40f941cd8eee 0x175c0b3802303ea) (w 0x13e20dac7770ad6 0xf542eb81cd01f2 0x7362158595087e 0xc5c27c80f90bad))))) (q (q (q (q (w 0x46c06042038856 0x59c01186390dca 0x8362eb87770ad6 0x68c175854503f5) (w 0x16ac05482f7041a 0x10fc2eb81670046 0x2a63bb856b0882 0x8c0fa81330369)) (q (w 0x1ddc2b585d702ce 0x732054c43f0152 0x16541ea80a90246 0x2a626e82030856) (w 0x8c05485750bed 0x1ddc2b5859502ce 0xf3c2a540a98bae 0x175c07f80a8836b))) (q (q (w 0x73603a80e68153 0x19ea101c00909d1 0xdc2106c3d102be 0xd2c2c5420f8c5a) (w 0x22e04582de8433 0x86e1d582a10d15 0xe52115c1330a89 0x7841ff422f8292)) (q (w 0x5543d4423383d2 0x624123426988b2 0x8740c4c7550eae 0x3cc2d8421d8256) (w 0x16c2135c5270a16 0x9ae13584d501fa 0x652137c0610639 0xcb414c42a38f42)))) (q (q (q (w 0x924096824c8533 0xabe21480a8825b 0x372150c2a10dc5 0x180c33842b7818e) (w 0x7161f181c485bf 0xba62e880f909ed 0x3d41ed875f0499 0x29c2da42f38cce)) (q (w 0x58c10742f385e6 0xc7603b80fa841f 0x11640b1860700d5 0x4027828480d7) (w 0x58e17981f4809f 0x14c43b3866303e9 0xa1617981cb03ae 0x4840eb869d050d))) (q (q (w 0x59c3c142878eaa 0x1062191c023063f 0x1a3c0bb875f038a 0x4a409081cb03ae) (w 0x1e0a0e2c755043e 0x75c0118167050e 0x13720e2c1c50eaa 0x7140eb852905e6)) (q (w 0xbce0eb831e850f 0x8c0c487b905ed 0x72c0ea81d705e6 0x108422f4189848e) (w 0x6ac25a40c18182 0x72c0eb84590182 0x75c0c482050646 0x1c2414240c1838a))))))) (q (q (q (q (q (q (w 0x71414380c1086a 0x87409981fc8183 0x14ac0b386588313 0x4b411186470c9a) (w 0x19140f984c30312 0x30421a81f10e12 0x7140c486ce838b 0x62606081f10c8a)) (q (w 0xdf41bb849f068d 0x19142f381250256 0x3060e280c10312 0x49622c874b0055) (w 0x14620c4c1ab0455 0x131a0e2c0f30d02 0xe1a0eac24d0362 0x19040ea85550d46))) (q (q (w 0x75601181c50046 0x816211831b0c29 0x9320eac17f03a9 0xfe43e5421d834a) (w 0x1a34124865b03d2 0x167c0c4877f02fe 0xfe40ea8189843a 0x1a34124865b03d2)) (q (w 0x199c0fe41d582fe 0xa1e0ea821d050b 0x190414383870389 0x6260c4821d03aa) (w 0x7d40b382fb0fc5 0x8c138824d0282 0x10d438481fd0312 0x5041a88716838b)))) (q (q (q (w 0x3d40db824c83ab 0x7160e2818900c2 0x8760c480230d8e 0xa1e0c480610981) (w 0x4b2179c1b10499 0x5a2096c2490446 0x4120b4c3930266 0x92412683f102e6)) (q (w 0xbde0f884350d5a 0x63a18dc65b0491 0x7c20e5c33d0396 0x954350416382c6) (w 0x1fba18fc1150232 0x4dc0b14323835a 0xc9e1bd85c2826f 0x912196c40701e1))) (q (q (w 0xd94305433d837a 0xd2e20583fa868f 0x30a101c00d0405 0x98410340c3868a) (w 0xb7e39982de840f 0xbda027c121009d 0x94435e412d825a 0x7ee12881fa85ef)) (q (w 0xd2048c09104b1 0x944023403584c6 0x83e379820e808f 0xd2103c265040d) (w 0x59c14f4035858e 0x624011855500c2 0x114205fc0bf043a 0xdf41bd85e50056))))) (q (q (q (q (w 0x684397800a843b 0x75405f41a188b2 0xa1405f41238246 0x75431c84e683ab) (w 0x2fc1a881230e02 0x83c14c4123849a 0x5dc30983d306e2 0x1fbc0ea86eb0ec2)) (q (w 0x50422d818d0396 0x48c0b182230182 0x2fc21a8709049a 0x7bc185805c8183) (w 0x714368861f07ee 0x174409381210346 0xfe4060802302ce 0x414331405d817e))) (q (q (w 0x30405f84350da2 0x1a9a02ec05d0142 0x1740f881f50f1a 0x8c0b3859f0ba2) (w 0x1740c4871880bb 0x6043ce843c8143 0x3042c3811b03ca 0x2fc0b181f100ba)) (q (w 0xaac0c882468237 0x10d438486870142 0x17408d873b02c6 0x69433f40a1817e) (w 0x1cec05087e1049a 0x7c40fa80890236 0x1612050c05d017e 0x1cec0ea86a30eaa)))) (q (q (q (w 0x28409980c1017e 0x7a4124405d80ba 0xfe4060805d0346 0x148a02ec0a1017e) (w 0x6340c5814103d2 0x10d438483f90d5e 0xc5c2d840a18002 0x59c2e8842f01ea)) (q (w 0xcbc0ea802304e2 0x2840f8812d0636 0x1c24124824d02e6 0x2400680bf086a) (w 0x4143e2405d80ba 0x6fc0bf8435031e 0x2fc126805d0372 0x174143853502ce))) (q (q (w 0x167c08584ee80bb 0x184011805d0432 0x28437c81068143 0x103422d821900c2) (w 0x5ec0b983e90252 0x48409384e70046 0xbd413740a180ba 0x1ca205fc3fb0a86)) (q (w 0xbc406f80490666 0x2fc12783af0a3a 0x13e020804e817f 0xb2c17880df01ae) (w 0x5e40b9826d0632 0x3ec16281290c06 0x2fc22d40c180ba 0x5e40b681290c06)))))) (q (q (q (q (q (w 0x8f40bd817307d2 0x174090812709ce 0x3dc1c680a1087e 0x48409384e70142) (w 0xabc08584f68143 0x8c3e2805d0432 0x116c09082e100c2 0x35413640a18142)) (q (w 0xa3c2e286e9056a 0x43a05fc5a5051a 0x61c15d819d04e6 0x11ec24484710c36) (w 0x128c23480630e16 0x19bc05f83a10222 0x15f4385814f08f6 0x1de41d9842f0b1e))) (q (q (w 0x2fe1f7805d03da 0xa74022807d099d 0x1f601582b501fa 0xb6421c86bf0925) (w 0x1f4190875906f2 0x8f42b9857904da 0x12c407a407d80ba 0x61c09781f5014e)) (q (w 0x1434242817300fa 0x17411e80bf00c6 0xf341ef82e10046 0x71c1c680a108b2) (w 0x5e40bd81210da2 0x159a03ec1290426 0x2841e6807d00ba 0x1a1c03d80ee80fb)))) (q (q (q (w 0x58c1138143027a 0x2841ef807d09ce 0x4840bc8173024e 0x180c19a80c080fb) (w 0x8f4094851d0502 0x10dc2cf40a180ba 0xfb40508007001a 0x11640ec844105de)) (q (w 0xfdc0bd817307ce 0x140417086d1087a 0x174090812700fa 0x1434015810280fb) (w 0x1a5c1c682df069a 0x190c36286d301ee 0x1f411484e70816 0x5cc0948121024e))) (q (q (w 0x1be407d407d82f6 0x10e407b812900ba 0x5cc1e783e907ce 0x1943f240a182f6) (w 0x284173841b07fe 0xf9c21c83e901ee 0x4e40bd8173079e 0x1f40b681b50a42)) (q (w 0x1be403440a182e6 0x7bc20040bf8022 0x93c3ef859b060e 0x1f8412983af04aa) (w 0x10341b683cf017e 0x3ea05fc139087e 0x17405080bf0952 0x5b40da85210252))))) (q (q (w 0x5ec03e83cf07d2 0x174078407d82e6 0x15bc33b820c8143 0x306035856e817f) (w 0x65206ac3cb0d15 0xf92081c6770ec6 0xee410d83e90fe2 0xe41d14105854a)) (q (w 0x6540ee806100ba 0x1544000867700d6 0x17ec090817702e2 0x1a2c20883cb0592) (w 0x24422c826706ca 0x2462a182630b42 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(16,133603213631623),(17,1425454),(19,9187577560622870315190),(21,133605495619799),(23,7969898747490334834823),(26,596752388456989396940082192529),(27,1049431081818857606),(30,792727552393306248),(35,8191349784105954500808),(37,71335294344913888814252206),(39,6494033121903650152587),(45,66498447197157976588845200),(46,1581239),(47,626472924476817990714052501698),(48,14966702233),(53,76171182131347190804078731),(55,12953256033),(62,9187573055920643956909),(65,990895282651816076),(69,73148203422957272362016968),(70,133605830647955),(72,601711403312859342120708382900),(75,64383048328715367900954771),(80,1499292),(84,1982578),(95,71939757254718454488228009),(96,623994324019996187069093732527),(97,4612167953619255377949),(104,309521584070553912365539541018),(105,119859250954395),(106,623994324130717185557264957612),(108,8228090126223656927371),(116,6494033123002691993736),(117,12886147169),(118,12886179992),(119,1278096),(120,1573020),(122,1245328),(123,16376553667),(125,1573008),(128,76473745663681218024734920),(129,623994324130717185554378997899),(130,596759038692817022555247976628),(134,837755300987322429),(137,873790146729820294),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(142,873791246241448070),(143,873793445264703622),(146,133605629862103),(152,999917329071677587),(154,1121530462600880339),(155,1121499123834757255),(157,100067236446375),(158,95668787273862),(159,100066833784966),(176,8117274542246028517515),(178,837765199746654346),(180,4827792910523117849955081175556268),(193,12215058456),(194,981883686357368922),(208,8670974137219241312424),(217,1022419930287661190),(221,75264524673627466696597649),(230,66498631664601462463430801),(239,106115422683233),(243,127557778718873),(253,1049460773465284818),(254,1026921332435419304),(256,9298028302446233788540),(257,1071953480082743435),(258,14966267994),(259,999917328266371207),(264,12214345782),(266,7969961800084342595720),(267,124807523197085),(268,122608431923247),(269,8781713157805590659281),(270,1139536614437609586),(277,8228121655819296432297),(279,136355549880497),(281,133604757184693),(287,7121253952754327625830),(289,8966122040751407194295),(295,1917155),(296,122060287959235),(308,8670987650767506497709),(309,1753174),(314,1597632),(315,13423403142),(317,74961592138866218084008086),(318,15637995654),(333,9298276039463033012434),(334,128657491845258),(336,923349533773119624),(337,8781469930986696687784),(338,1071985919098724522),(340,73450471757835527735664806),(344,16107618416),(347,6936818031166705787020),(348,360328655341477930),(352,100617193595030),(353,10470228065),(358,16107839632),(359,1067475718978773158),(363,133603750527158),(369,73148203422956718444920966),(370,2031845),(372,1245286),(373,1135041812513841332),(374,1278104),(377,12953444497),(379,999917878962176200),(385,564567761230167837053526679699),(396,9187505488733100589209),(398,864787895008985224),(399,73449143448125039587704966),(401,8412526042863006736529),(402,1558296054712647739),(403,130304208887976),(404,12215058529),(406,9335052420824927043738),(408,12885844032),(413,8191345281055142944907),(414,106115489931409),(417,12953542829),(419,1094495670428688586),(420,1058442681200550027),(421,1139547611231699154),(423,8080633257327412322444),(431,138553297944732),(432,8966135548799832473746),(437,16644595815),(449,14631305306),(450,837768498281513018),(452,16644571288),(453,707149264204226696),(455,1085473623605256208),(457,71939498793112749145948328),(459,131957033337000),(462,15704965226),(493,1573016),(494,16913186940),(501,8892402614602017669289),(506,14564384960),(514,1573046),(526,12885737569),(527,1135043461982617780),(539,864771402066083937),(541,16711983320),(547,136354341593184),(551,1117026864315777211),(554,1139547611231649980),(560,3547451),(562,2213875024314650247182),(563,136905573982361),(565,80273610948710),(566,9187559540725594644648),(567,105565599309882),(569,1116991675648278696),(570,9335174031210683580598),(572,32340979549718945017839630),(574,1572966),(576,106114483200145),(577,999917328870269063),(578,1121529913046393045),(579,16644571256),(581,8966144560948835467414),(582,100067639132328),(583,1121529912375271603),(587,16644522042),(591,1099011914909311159),(592,8966117539351138853014),(597,1022435325195247754),(598,851282596369686674),(599,8781442908838773792903),(603,1094477525197996179),(606,136905506881717),(610,4929105909737559610537468450955402),(613,14362787926),(616,8412584596254762442891),(619,16913006716),(620,869289297357963361),(623,1026919682631073959),(630,105565331325025),(637,864790096045736033),(639,810742502202245148),(644,2031808),(646,16175194339),(648,16644915306),(651,15369502817),(653,16912711804),(655,819735405792378934),(661,80273610948704),(662,1094498968694833299),(663,5111711971772919562686222809907348),(664,1026919683100868776),(668,1135006073687965820),(669,8966117537147685855366),(670,1094498968694874259),(672,819754099772031030),(673,133605831155925),(678,71939720181062681064751242),(680,8670987650769452613770),(681,1094495120404332698),(682,12953493661),(686,68916594056362102688456841),(687,14631223386),(690,1491059),(691,15705047146),(692,968374537145409671),(704,12483739706),(720,133605831123122),(721,999917878961627271),(723,7121294492848293650486),(724,105565330923584),(731,16913465468),(733,9003105606937009897652),(734,16644751542),(735,119859653124186),(739,12886147168),(742,16644964464),(752,100617059377302),(753,10469818465),(759,128103306305670),(767,1094495120404390089),(768,1094495120471548039),(769,1026942225639678146),(770,8412692696941886718105),(771,1071985919098314891),(775,4787213233618450788608549353701516),(780,2031798),(782,8965991420966902775942),(786,136904768675993),(788,1134987379708313724),(789,3383643),(791,3416379),(792,6369280803736230665563365718851643),(795,106115489980589),(797,14362869824),(798,3416445),(800,12953444521),(801,139104933011672),(804,68916963067816319242567830),(808,1139547611231699122),(810,1139547611231748312),(811,9150670558927856730280),(814,8080597228530393317516),(815,16309330130),(816,66498447057536491931697290),(819,2040037),(820,1085498366644265136),(821,9335174016363987919017),(827,1071985919098216587),(828,1071960626908471438),(830,11585073225236054728730),(837,8781713157805590659276),(841,1094477526070542490),(842,1581229),(844,1121530462063894697),(845,999917328870744214),(847,999919527894032538),(848,1094498968359362743),(849,106114617548957),(850,136905506873557),(851,873796744135131270),(852,8966176068551893532811),(854,12953395345),(856,16980123805),(857,999917328870326406),(859,1049457471775776918),(860,12953542813),(863,999917878962176135),(864,1094498968963571890),(865,73450582456316567458594962),(866,139104933011688),(870,118209782268039),(873,1139547611231781084),(874,133603213631638),(876,119859250946183),(877,8191327264457341984921),(878,7969898747490334834833),(883,8966104026352293486731),(884,8412710713539151020189),(886,76171477324280667164786862),(887,1135043461982617789),(890,9298240007917838819515),(892,8892357580805304238225),(893,9187505488733838868674),(895,76473302905787504613982402),(897,134706416558269),(898,136905372663977),(899,972870438513459345),(902,1139544860908757149),(903,1491040),(906,1071953480082833547),(911,972895728354664583),(912,1121518367436062921),(913,896308694488260742),(915,7121262966551994310710),(919,130857656164570),(924,7158160955549590634634),(926,76171182144862937689718954),(932,118209782366361),(935,124806650757288),(945,76171182144862937689759914),(948,1026919682631098536),(952,100065357152390),(959,98967590600800),(960,16644980918),(964,98967590600806),(968,7932973744041330139274),(970,837769598330101899),(971,138555110088899),(973,106115489964177),(977,9187523509178924023961),(979,14020088509750865256508),(986,1094492919233421465),(987,8781474434036165386382),(990,7158160957197448724614),(993,942176),(997,2031712),(1003,1004420928564830356),(1004,846779545893945483),(1005,815237854485725320),(1012,7674552679528794251400),(1014,136905507012789),(1016,1049464069583937707)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387278,get4 s2387278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x86403080ff0b8d 0x8aa083c05d02fe 0x97c0838023035e 0x1a2c04883bb0342) (w 0x2461b2845904ce 0x1862076c0e101d9 0x1862048c4850122 0x42a64107890a)) (q (w 0xc1c13b801f004a 0x1f2c0758061014e 0x1164083805d03ae 0x1684242854304c6) (w 0x39a012c09105a6 0x24606b80d30076 0x3aa069c52f01c1 0x37c161410783be))) (q (q (w 0x3d402780d28217 0x154433b831c809f 0x5dc193817d048e 0x984144868b02f6) (w 0x43e22c8121072e 0x171a088c24d01d5 0x524088c111049a 0xd94030810f0342)) (q (w 0x6840aa82a2821f 0x44419187628237 0xd9422c872f01ea 0x11643f887628247) (w 0x46e22c811a824f 0xb5c09187910171 0x1cf438a83650182 0x46c09081450296)))) (q (q (q (w 0x1cbc21c810f024e 0x9e013845906ca 0x116415982a70755 0x46e3128122821f) (w 0x42a091c79502c9 0x76c104810b813a 0x110417a84010246 0x1cf406a810f0e1e)) (q (w 0x4941b284590242 0x35608d8061004a 0xd9400186d90215 0x42e0308025024a) (w 0x1b401c807b01e9 0x86c34582610216 0x56c0b781710e1e 0x18422c815902d6))) (q (q (w 0x110201cc3650342 0xa94006806d8df6 0x46c06a80390aa2 0x11641b2872f004e) (w 0x4dc3b440278c32 0x154408a86ed02b2 0x1ac37a81d7093e 0x3b201cc4590e5e)) (q (w 0x11640b2823b0c0e 0x18404e805d024a 0x94013853d0072 0x35c076406b86ca) (w 0x494035816d02b6 0xe4030809d00ba 0xd9401280270a7a 0x181c0bd80ec8073))))) (q (q (q (q (w 0xe439e8551075a 0xd9422c8061013a 0x17429e8025024a 0x8142e54039804e) (w 0x1ee09986cc80d7 0x8ea06ac60701ad 0x274076410b84d2 0x14f406a8025024a)) (q (w 0xd94060810b08b2 0x306013805d0072 0x6840aa81030aa1 0xe406080a70bc2) (w 0x9e1b28459004e 0x127c18f8137083d 0x76c20040398a7a 0x41c38740c185ba))) (q (q (w 0x942a881650072 0x41434583bb0342 0x1841b284590e5e 0x1b414d4039804e) (w 0xbf401a80f480db 0x9b4030803585ea 0xeec0d08025001a 0xd9439781050d16)) (q (w 0x1b401c8459004e 0xe4006826d0722 0x1a2c1dd81a1004a 0x9c22c872f020a) (w 0x19a4220403986ca 0x16ec136841f0722 0x2fc0d7802505ae 0x1a2c1dd81a10072)))) (q (q (q (w 0xd94013872f020a 0x6bc115806d88b2 0x1a2c1dd81a10072 0x9c1b2872f020a) (w 0x1b402e827508b2 0x7d40538110804f 0x1b604880ec8073 0x18409283650476)) (q (w 0x90c35040bf80ba 0x4cc030809d017e 0x2fe01281210a7a 0xe206ac2a90d41) (w 0xbfc14d84410292 0x7d405f802505f6 0xa2c3074039817e 0x5cc07380a0817f))) (q (q (w 0x1dfa076c12502ea 0x3b2081c5310a2e 0x3b60d48061013a 0x1b2082c04101ad) (w 0x35c330410780ba 0x14602a805100b2 0xe5c12d804f0d4d 0x494083807d02e6)) (q (w 0x27406a805d06ca 0xe432f85310a7a 0xa6c17d84010882 0x2ac053802505fe) (w 0x54c0cc404f83ea 0x13c050407d8a9a 0x7bc17f8400809f 0x3560a984728157)))))) (q (q (q (q (q (w 0x40c06bc1a701f5 0x3ea081c459032a 0x119c06a810300ca 0x14f407b83fd0226) (w 0x18409c803900ba 0x9f418340d5809e 0x1d2418b862507ee 0x18409c80d5083e)) (q (w 0x35602780ab004a 0x39c06981050cf1 0x41e21b852a8207 0xbd432f410b80ca) (w 0x144081410f8876 0x1b64069405180ba 0x43c26f8051027a 0x174092836508b2))) (q (q (w 0x274050804f0072 0xe2429e802501aa 0x2ac36a805d01aa 0x123c1834039809e) (w 0x5bc18e404f8df6 0x116433c86370546 0x4ec09f8017003a 0x18dc06b80390242)) (q (w 0x116409f801d0cf2 0x5e09080390276 0x41200ec45900f9 0x5b41234051811a) (w 0x116403081a50326 0x5c07882ed00fb 0x2ac24080f48157 0x100203ec01700fa)))) (q (q (q (w 0x5b416e80e5010a 0x15403381930216 0x1440928459034e 0x9c00e80fb06ca) (w 0x7603e80ab002e 0x21604e80850a59 0x1e204ec07d01f5 0x11042f783970506)) (q (w 0x234028836105ea 0x18409083650db2 0x16ec20f81bb003a 0xe416b8459004a) (w 0x34c055809d00aa 0x1f400e8061010a 0x7601281250156 0xe4387834301d5))) (q (q (w 0x13c117407d803a 0x1c15a8605017e 0x5400f820b059a 0x69c0d480690036) (w 0xa8c0cc817502e6 0xb3c06c8151053a 0x5c00e807d00c2 0x49422c81210252)) (q (w 0xe41b28027004a 0x5e01c8618802b 0x5c31281490919 0xe4a00bc0150072) (w 0x116408783170e3e 0x1c54034861900c2 0xe422c8017032e 0x1dc200bc061002a))))) (q (q (q (q (w 0x6b40cb871500ce 0x5c246806108b2 0x5e06080150072 0xca200ec43105d1) (w 0xe43878039002e 0x9342d4841c802f 0x1c3c24680ff0282 0x5e00a8039002e)) (q (w 0x5140a086250221 0x1c7c085401f89be 0xc418b8197042a 0x44407d80f100c2) (w 0x3aa013c459049a 0x52431280f50d5a 0x1c3c246801f004e 0x9e03080f4803f))) (q (q (w 0x16ec1be801f083d 0x9401c8015002e 0x16ec2058618802b 0x195a00fc015002f) (w 0x4841e280ed0da6 0x54012812508b2 0x31403540398a7a 0x14440a7806308ca)) (q (w 0x5140fa809f092e 0x115c1f386570426 0x14c2027c02308b2 0xff41fd826d006a) (w 0xf0c030844d01ee 0x116401c8169009e 0x49401283ef043a 0xfaa01ac01506ca)))) (q (q (q (w 0x1a622c826d0df2 0x16e092805b0141 0x16c034836b0b49 0x13c1e1803503fa) (w 0x11640b48061010a 0x5410e8025024a 0x7c01c836507de 0x70405380f4806b)) (q (w 0x87401a81fd0582 0xe41b283ef002a 0x1a642984035803e 0xd4328840b0202) (w 0x94092801f0072 0xd941f78015043a 0x3ac06285c0803f 0x14440cf806308f2))) (q (q (w 0x17410c85cd092e 0x5a40d680f4806b 0x48422c80350046 0x18405385e0806b) (w 0xd4109806c8073 0xfbc00a821d024a 0x17429e801f06ca 0x7e0128039010a)) (q (w 0xd2c01ac2f50cd5 0x14c200fc015003e 0x194422a86d302f6 0x17411c80f0809f) (w 0x14407180f080b7 0x394050405180ba 0x18409e80850db2 0xc9c0128459032a))))))) (q (q (q (q (q (q (w 0x16c22b817702fa 0x87400f812503fa 0x18e1b283ef002a 0x16c22b817d00a1) (w 0xfbc10e801f03fa 0x1461b28125002a 0x146028806303e9 0x144053808500d9)) (q (w 0x14f400f81fd00b6 0x874012812500ba 0x5c1b283ef002a 0xe41c44017802a) (w 0xd9434583bf0342 0x47200fc05d08b2 0x5b414a81a100f6 0xef422b83ab0096))) (q (q (w 0x14f400f825d054a 0x5400b81250c32 0x13a00fc45906ca 0x7c1a58475006a) (w 0x5410e8125002e 0xd2a00bc36507de 0x5600a840b026a 0x7e00a844f002d)) (q (w 0x7cc00ac0150c31 0x7e17f801f07ee 0x7c00b86a10029 0x9a00bc24f002b) (w 0x18200fc4810d46 0x5b402e84590546 0x7c07781b70496 0x7c17680150e9e)))) (q (q (q (w 0x1014012c0150e9e 0xf6c0ec8748804f 0xd2201ac025004e 0x9407d4039834e) (w 0xe439c81928097 0x95c0ec804b034e 0x1164030824f02aa 0x9c3a7802507b6)) (q (w 0xe4025404f802a 0x13c2b480350232 0x9c1ed824f00c2 0x9600a874f004a) (w 0x12ac0fb84c50325 0x95c22c81330f6e 0x9e01281ad002a 0xd60d68459095d))) (q (q (w 0x64c1d286d30c31 0x54013812508b2 0xe601281ad0692 0x1862025c0a30715) (w 0x9c01c81450d8a 0x9e01281ad0692 0xe60af81b3096d 0x20c10a80570c09)) (q (w 0xe411d83db0062 0x4841bb812501e2 0x5412b8035023a 0x9c01281ad0692) (w 0xe63028214804f 0x1b4c35286990dfd 0xddc12b81250816 0x13e30c8025002a))))) (q (q (q (q (w 0xf6a013c02701f5 0x5e00b802700c2 0x57c0c9814503cd 0x484120805d08b2) (w 0x6ac1238015042e 0x93c00b802500c2 0x13c1274025802a 0x5c02e8015004a)) (q (w 0x1c3c00b805d0652 0x92200ac01700ba 0x186425e82f50466 0xbec05d4017802a) (w 0xbfc05c40258166 0x7ac0f183ff05ea 0x24a012c015004a 0x5c07840278146))) (q (q (w 0x146209870c809f 0x74c02dc09101c1 0x540e881e303c2 0x18e1b28125009e) (w 0x1a600a840f08cd 0x105402b855d0049 0x4ac11983ff01ce 0x1e5c04c80fb00c6)) (q (w 0x14400b83db00d2 0x1f5c0928015009e 0x5c02783db0132 0x1ed41ed4017802a) (w 0x5600a801700ba 0x100200bc2970dcd 0xce435380870232 0xb6435f8297060a)))) (q (q (q (w 0x1862012c015068e 0x1bec177827b0956 0x93c01282910c0a 0x2f40ff81c70d82) (w 0xd1c19c86310092 0xb641b285a50bbe 0x186437d8600809f 0xa5c04484ab022e)) (q (w 0x2f42a9848b0d3e 0xffc12781c703fe 0xcfc224840307f6 0x177c1b282d9009e) (w 0x13e31e862f0b4a 0x3a2028c095056d 0x1e02031c0670052 0x154c01540678056))) (q (q (w 0xc00a853a80d3 0xb4c18883048007 0x5422d406b802a 0xde0a5803680db) (w 0x2a203dc1ed0c31 0x1ba2036c42d00da 0x16942ef80150e42 0x3cc2e8407d85b2)) (q (w 0x13c24d40838862 0x20c289404f821a 0x132c30c843100fa 0x10b405481ed0866) (w 0x2a421984cb0056 0x1e2203ec1ed085a 0x10b40548705097a 0x20e21881ed0c32)))))) (q (q (q (q (q (w 0x144c084838f09d9 0x60c16c855f0186 0xc3c08085f3062e 0xc4c03e842d0152) (w 0x10c430c84330996 0xe741e78023029e 0xa03ec1ed079a 0x2161b084010112)) (q (w 0x10cc265850d00fa 0x7b40fc842d0152 0x10cc26585d100da 0x1b6041843103da) (w 0x3f4289848109b5 0x10c42e8841d01e6 0x13c1b4406d80da 0x17cc1a3833f06a6))) (q (q (w 0xc3437d805f0522 0x10c415f85a50bbe 0x214127806d0562 0x2a40fc861905b2) (w 0x7b421984cb085a 0x11ac05182e8809f 0x98432a8363002e 0x180401282f703f6)) (q (w 0x214127804f0942 0x169430c81f9002a 0x7b421984cb05b2 0x10c42e8842d0152) (w 0x10cc26586190d4a 0x5e21680a903da 0x1074109833d047d 0x18ac26d84b90f4e)))) (q (q (q (w 0x17441a0832501fa 0x5c32185f30abe 0x2a420784030862 0x5e0f68619085a) (w 0x7ec13087a305d1 0x5400b82d105ee 0x10cc26585a50bbe 0x7b430c842d0152)) (q (w 0x10c42e885e30862 0x5e0f68619087e 0x132c30c83170039 0x5e00b81ed0866) (w 0x761168231001d 0x1762012c6c10151 0x2a2027c4e101fa 0xc054405f8802))) (q (q (w 0x69c0d684fa8007 0x1f616c80a880db 0x2a2041c3fd0151 0x1874054408587fe) (w 0x24e16e80a88123 0x2a204ec1d70151 0x1aa4054409f8aa6 0x2ae25e80a88143)) (q (w 0x1c0a05fc6c30151 0x8405440c187de 0x30e2ff80a88043 0x2a206ac48b0151) (w 0xfbc17140d78c86 0x23604680a881b3 0x2a2072c3ef0f01 0xd1c054402b8056))))) (q (q (q (q (w 0x3ae34980a881d3 0xbaa045c3ef0115 0x1fb405440ed87de 0x1a603480a881ef) (w 0x2a200ac0150151 0x1ac05441018942 0x3fc124855880d7 0x13ac07c85608153)) (q (w 0x42607985608207 0x140c10886b10ab1 0x424281410b8212 0x181418c85bc8213) (w 0x4362ad85630176 0x1c9c087c2110ab1 0x15c08681118132 0x1fe084807900fe))) (q (q (w 0x42406d8245021d 0x132c212856c81b7 0x36c05d86050632 0x1d4156855b0ac6) (w 0x436116872680eb 0x2ec30181cd021e 0x444084855b0ac6 0x42403f807500ee)) (q (w 0x844126855880eb 0x372039c07500e6 0x1fe0848081021a 0x156403f80710499) (w 0x1cc28f80870422 0x1c603a80b30036 0x2bc06f856500d1 0x2402680450082)))) (q (q (q (w 0x424059801b00e2 0x36c040401b80ea 0x422038c01b00e6 0x6e00d80710222) (w 0x43a038c1730475 0x6c01881090b4e 0x6c05485608037 0x133407e85608037)) (q (w 0x19042a0401b8036 0x1ce08485550d46 0x16f200dc01b0205 0x10b4085406780ce) (w 0xe6008803880eb 0x4a03fc43304d5 0x1d2009c52b01fa 0x35203ac0f100ba))) (q (q (w 0x2fc012808d0112 0xb601680b2804b 0x37a043c66705c9 0xfe078803f0092) (w 0x21200bc0170b01 0x16c11a84ad0dde 0x174072805d0056 0xc4418b80cb019a)) (q (w 0x17418b80668093 0x1814029865d01be 0x2c40248087001a 0x405680af05f2) (w 0x51c126404980ba 0x16e04384d080a7 0x2b405d80530492 0x14e024805d0002)))))))) (q (q (q (q (q (q (w 0x2c0a484410c31 0x26402482450d2a 0x17400080ad00a6 0x5c00d4001810e) (w 0x884024c05d002f 0x94408f40018002 0x21c1364053814a 0x216043860480cf)) (q (w 0x3a044c0870605 0x21c005400f810e 0x1604380048017 0x1922046c0870dd1) (w 0x21c06a40a9810e 0x2be0438768815b 0xe200ec0870039 0x21c0124039810e))) (q (q (w 0x18ec1988014804b 0x2c600a8366810f 0x6cc02f82550f79 0x8404e80cb018e) (w 0x25e16a80968043 0x2a204ec0f90bb5 0x24c01340a98146 0x8601080ea8177)) (q (w 0x205fc3650201 0xd941ee40018012 0x166400f820081ab 0x3f407f851b09c6) (w 0x1f419c401f8bb6 0x18a4064851a81b7 0x2b406a80410906 0xa4150404180fa)))) (q (q (q (w 0x32427180e90c52 0x176c28d80fd011a 0x2b405f869b010a 0x13f42d7807d0082) (w 0x14e2020c015013a 0x1dc0de81b70fb6 0x138c2cc802900ae 0x176c28d80fd01fe)) (q (w 0x16bc314820700ce 0x5404e84fd00d6 0x39c356801c815b 0x166402b802b012a) (w 0x146c07e80ff09c6 0x24c34d80670bb6 0x1ac2d780ad0127 0x10400a809d09fa))) (q (q (w 0x1ac2d78092815b 0x1ae00a809d09fa 0x18a42d183170b6d 0x13f402080ad00d6) (w 0x17f200ac015013a 0x3b2020c0150842 0xc1421f80b703d6 0x3e427e8041062e)) (q (w 0x5600a85db003e 0x1061b287c30161 0x3ea035c05d0ac9 0x12049c1a7034a) (w 0x10dc036803500c6 0xd603080f101f6 0x92c0d8809309b1 0xa405c40638c82))))) (q (q (q (q (w 0x18c07f80868053 0x121a031c04100c2 0x30421f80878842 0x24e1b280b100c6) (w 0x16a03ac07506bd 0xc5c043405b8c82 0x1d402d8093010f 0x18c03083650162)) (q (w 0xd9404380b080eb 0xc404c80ae8127 0x80c18e819501be 0x3c407d804d00ca) (w 0x121c0e480d0813b 0x11bc05e83410036 0x58400f8749087e 0x7840f48237044a))) (q (q (w 0x24c04e806d0132 0x3c407d80650cf2 0xd9405884590b7e 0x18c10980610082) (w 0xbcc077401f80ea 0x18c030801f00b6 0x1742168072803f 0x109c243405b80c2)) (q (w 0x7a43a484670036 0x2c4031805b03c2 0x21c05b406186ca 0x18401a80a3012a) (w 0x10402d80f1003e 0xf6a00fc3650162 0x7e00f804100de 0x3da012c42d0049)))) (q (q (q (w 0x10b422380ab08da 0x70c0de81b70efe 0x17400d801f049a 0x47201ac0f500de) (w 0x14e2020c0a50002 0x9202dc22d0462 0x9602e801b0e9e 0x19f43d384030105)) (q (w 0x125431584610972 0xe14062874f064a 0x184168805e80c3 0x940c2834100d6) (w 0x12b402d874f0efe 0x88411a822d003a 0x9340db82490426 0x7602e801b0d5a))) (q (q (w 0x9627f80f30efd 0x16e00e833d0f36 0x12410f86ad0049 0x2aa00ec05b003a) (w 0x6c03d8317085a 0x74012c03500ba 0x340088012803b 0x109c0274007800e)) (q (w 0x2940168004801b 0x28c0008012805b 0x12600e80ef006a 0x21405a80190611) (w 0x7c052802d00b2 0x2cc0a38244809f 0xe4391808880b7 0x23c02d800f00b2)))))) (q (q (q (q (q (w 0xec02780490026 0xd400f80e101ce 0x9400e800701de 0x2dc18b800c8077) (w 0x124027c05d0036 0x3bc01d8231005a 0xee01a8025003a 0xbe18a80a5005d)) (q (w 0x12405a827f0611 0x7c0468315005e 0x7400380ef006a 0x13c01a402f8076) (w 0x1b6201dc049003a 0xbc0ba80dd0d72 0x3bc012802d0462 0x91401a803b003a))) (q (q (w 0xd401d802d0462 0xb6012801d01de 0x16002800b0025 0xc5c22080410d6d) (w 0xc2400c80368027 0x14a00cc01f0172 0x4c00280190002 0x1c00f83170882)) (q (w 0xd40168095004a 0x6c006801d01de 0xf6c000c01d00ba 0x29401480fa800b) (w 0x121a002c001000a 0x1423e83170846 0xcda002c00107b6 0x1e00f82db0192)))) (q (q (q (w 0x7c003833b020d 0x1e00080f1000a 0x334034842908f9 0x40788005020e) (w 0x21436e400d800e 0x4e0518095011a 0x1c1a9800d0022 0x407d80f107b6)) (q (w 0x3241968014800f 0x7c00480a305b6 0x2600080f107b6 0x2e4006c0a70ac9) (w 0x26c04280670066 0xfc066829301b6 0x2426b810706aa 0x3c41ed8005003e))) (q (q (w 0x1c129800101f6 0x38c04c80708013 0xc02008c04d02c2 0x1dc13c80110656) (w 0x214033803300f2 0x1340228293069e 0x3ec07883db003e 0x5622182530002)) (q (w 0x34a009c3530025 0x9c00980e103c2 0x54083809505b6 0x3ec07883db000a) (w 0x4e22182530002 0x4c06680c9020d 0x407880070012 0x1413b4007800a))))) (q (q (q (q (w 0x41fa400984f2 0x5c00f86da8027 0x24000801307b6 0xe05180028013) (w 0x36200ac0010a11 0xcc01c800d801a 0x7c015804704c2 0xc5c07d80f1000a)) (q (w 0x3200bc00107b6 0x22a006c005003e 0x25409886b30dba 0x1400f800d0146) (w 0xf6c18b80fb01e2 0x3600380150002 0x6605384310035 0x20403c81050021))) (q (q (w 0x64184827704fe 0x35c0018107009a 0x1400f8017001a 0x11f407d80f1000e) (w 0x400483db062e 0x1143f44003802a 0x23408380330186 0x36c04f869f0152)) (q (w 0x1400f80cf00fa 0x9d407d80f107b6 0x2ea003c0030002 0x41c04880c7012a) (w 0x3c41ed8003000a 0x1012004c00104ea 0x3c400480cb0142 0x1012006c0030002)))) (q (q (q (w 0x400180f10042 0x26411280dc8023 0xaf414782b8802b 0xc401e80790336) (w 0x57402180230016 0x1c1c1814d02ae 0x13400a800d0ace 0x3c400480cb01f6)) (q (w 0x44001800107b6 0x41c06587d8800f 0x1402a822700a2 0x3ec07883db0006) (w 0x29c38340098002 0x1c07d80130aca 0x3c406580150016 0x24001800107b6))) (q (q (w 0x3c018804a800f 0x1c08380c7002a 0x3c41ed8003000a 0x1e004800101f6) (w 0x19c00781cf012d 0x28c04a86dd0062 0x41c0428039018e 0x24003804d00ae)) (q (w 0xf6c07880fb04ea 0x600180050002 0x1fa001c42f08f9 0x1602e801b0002) (w 0x14001800104d5 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h92 h95 h112 h115 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2387278 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1471 u31 31) u61 61),(R (R Z2964 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R Z405 u80 80),(R u98 Z1836 98),Z3613,(R Z405 u80 80)⟩,⟨(R u16 Z788 16),(R Z2217 u123 123),Z3943,(R u16 Z788 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u59 Z2602 59),Z4063,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z128 65),Z1529,(R u63 (R u59 Z3019 59) 63),(R u65 Z128 65)⟩,⟨Z541,(R u98 Z1932 98),Z3763,Z541⟩,⟨(R u82 Z906 82),Z2276,Z3986,(R u82 Z906 82)⟩,⟨Z1192,(R (R Z2726 u55 55) u61 61),Z4090,Z1192⟩⟩,⟨⟨(R u65 Z231 65),Z1551,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u65 Z231 65)⟩,⟨(R u15 Z622 15),(R u39 Z2020 39),Z3879,(R u15 Z622 15)⟩,⟨(R u82 Z997 82),Z2332,Z4021,(R u82 Z997 82)⟩,⟨Z1227,Z2789,(R Z4124 u112 112),Z1227⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1735 98),Z3339,(R u39 Z310 39)⟩,⟨(R Z720 u80 80),Z2112,Z3916,(R Z720 u80 80)⟩,⟨Z1065,(R Z2379 u112 112),(R Z4041 u112 112),Z1065⟩,⟨(R u82 Z1319 82),Z2892,Z4144,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1490,Z2989,(R u65 Z28 65)⟩,⟨(R u65 Z446 65),(R u98 Z1841 98),Z3684,(R u65 Z446 65)⟩,⟨(R u16 Z795 16),(R Z2221 u123 123),Z3948,(R u16 Z795 16)⟩,⟨Z1156,Z2664,Z4069,Z1156⟩⟩,⟨⟨Z172,Z1535,(R u63 (R u59 Z3029 59) 63),Z172⟩,⟨Z554,(R u98 Z1942 98),Z3809,Z554⟩,⟨(R u82 Z912 82),Z2304,Z3998,(R u82 Z912 82)⟩,⟨Z1212,Z2742,Z4096,Z1212⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R (R Z3200 u61 61) u64 64),(R u65 Z238 65)⟩,⟨Z651,(R (R Z2058 u103 103) u112 112),Z3899,Z651⟩,⟨(R u82 Z1009 82),Z2343,Z4027,(R u82 Z1009 82)⟩,⟨Z1248,Z2804,Z4129,Z1248⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1740 98),Z3495,(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z2148 98),Z3922,(R u16 (R u15 Z726 15) 16)⟩,⟨Z1074,(R (R Z2456 u47 47) u64 64),Z4046,Z1074⟩,⟨(R u82 Z1332 82),(R Z2909 u128 128),Z4152,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1499 u95 95) u125 125),Z2997,(R u65 Z32 65)⟩,⟨(R u65 Z452 65),Z1886,Z3738,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2253,Z3954,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1176 u95 95),Z2692,Z4074,(R Z1176 u95 95)⟩⟩,⟨⟨Z184,Z1540,(R u63 (R u59 Z3036 59) 63),Z184⟩,⟨Z595,(R u98 Z1949 98),Z3830,Z595⟩,⟨Z941,Z2315,Z4008,Z941⟩,⟨Z1216,(R Z2751 u125 125),(R Z4115 u112 112),Z1216⟩⟩,⟨⟨Z281,(R u98 (R u65 Z1689 65) 98),(R (R Z3224 u125 125) u128 128),Z281⟩,⟨(R Z666 u79 79),Z2064,Z3903,(R Z666 u79 79)⟩,⟨Z1051,Z2363,Z4031,Z1051⟩,⟨Z1268,(R u127 Z2847 127),(R (R Z4135 u112 112) u115 115),Z1268⟩⟩,⟨⟨Z382,(R u39 Z1752 39),Z3540,Z382⟩,⟨(R u16 (R u15 Z780 15) 16),(R u98 Z2158 98),Z3930,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u82 Z1109 82),(R Z2538 u115 115),Z4050,(R u82 Z1109 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u59 Z2914 59),(R Z4156 u115 115),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1509,Z3013,(R u65 Z118 65)⟩,⟨Z497,(R Z1900 u103 103),Z3758,Z497⟩,⟨(R u82 (R u65 Z866 65) 82),Z2265,Z3959,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1181 u95 95),(R Z2697 u115 115),Z4078,(R Z1181 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),Z1546,Z3111,(R Z191 u66 66)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3873,(R (R Z616 u80 80) u92 92)⟩,⟨Z960,(R Z2325 u125 125),Z4016,Z960⟩,⟨Z1223,Z2782,Z4120,Z1223⟩⟩,⟨⟨Z293,(R u34 (R Z1729 u2 2) 34),(R u127 Z3260 127),Z293⟩,⟨Z707,Z2102,Z3911,Z707⟩,⟨Z1058,Z2375,Z4035,Z1058⟩,⟨Z1277,(R (R Z2881 u55 55) u64 64),(R Z4139 u112 112),Z1277⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1826 98),Z3591,(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2200,Z3937,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u82 Z1119 82),(R u98 (R u82 Z2583 82) 98),(R Z4056 u112 112),(R u82 Z1119 82)⟩,⟨Z1447,Z2958,Z4163,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1473 u31 31) u61 61),Z2965,(R u65 Z25 65)⟩,⟨(R u65 Z437 65),(R u98 Z1837 98),Z3639,(R u65 Z437 65)⟩,⟨(R u16 Z790 16),Z2218,Z3944,(R u16 Z790 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u59 Z2608 59),Z4065,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z129 65),Z1530,(R u63 (R u59 Z3023 59) 63),(R u65 Z129 65)⟩,⟨Z542,(R u98 Z1936 98),Z3774,Z542⟩,⟨(R u82 Z907 82),(R (R Z2297 u47 47) u61 61),Z3988,(R u82 Z907 82)⟩,⟨Z1202,Z2727,(R Z4091 u115 115),Z1202⟩⟩,⟨⟨(R u65 Z232 65),Z1552,Z3177,(R u65 Z232 65)⟩,⟨Z628,(R u39 Z2021 39),Z3881,Z628⟩,⟨(R u82 Z999 82),Z2333,Z4023,(R u82 Z999 82)⟩,⟨Z1228,Z2793,Z4126,Z1228⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1736 98),Z3341,(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z721 u80 80),Z2115,Z3917,(R Z721 u80 80)⟩,⟨Z1069,(R Z2381 u112 112),Z4043,Z1069⟩,⟨(R u82 Z1322 82),Z2898,Z4146,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1495 u95 95) u125 125),Z2992,(R u65 Z29 65)⟩,⟨(R u65 Z447 65),Z1850,Z3686,(R u65 Z447 65)⟩,⟨(R u16 Z796 16),(R Z2222 u123 123),Z3950,(R u16 Z796 16)⟩,⟨Z1161,Z2665,(R Z4070 u112 112),Z1161⟩⟩,⟨⟨Z173,Z1536,(R u63 (R u59 Z3030 59) 63),Z173⟩,⟨Z558,(R u98 Z1943 98),Z3826,Z558⟩,⟨(R u82 Z914 82),Z2307,(R Z4000 u112 112),(R u82 Z914 82)⟩,⟨Z1213,(R Z2747 u125 125),Z4098,Z1213⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z3201 u61 61) u64 64),(R u65 Z239 65)⟩,⟨Z652,(R (R Z2059 u103 103) u112 112),Z3900,Z652⟩,⟨(R u82 Z1012 82),Z2345,(R Z4028 u115 115),(R u82 Z1012 82)⟩,⟨Z1262,Z2805,Z4131,Z1262⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u98 Z1742 98),Z3506,(R (R Z350 u79 79) u103 103)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2151 98),Z3923,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2488,Z4047,(R u82 Z1103 82)⟩,⟨(R u82 Z1334 82),(R Z2910 u128 128),(R Z4153 u115 115),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1500,Z2998,(R (R u65 Z34 65) u66 66)⟩,⟨Z455,Z1887,Z3739,Z455⟩,⟨(R u82 (R u65 Z859 65) 82),Z2257,(R Z3955 u115 115),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1177 u95 95),Z2693,Z4075,(R Z1177 u95 95)⟩⟩,⟨⟨Z185,Z1541,(R u63 (R u59 Z3037 59) 63),Z185⟩,⟨(R (R Z612 u80 80) u92 92),(R u98 Z1950 98),Z3831,(R (R Z612 u80 80) u92 92)⟩,⟨Z948,Z2317,Z4010,Z948⟩,⟨Z1217,(R Z2752 u125 125),Z4117,Z1217⟩⟩,⟨⟨Z282,(R u98 (R u65 Z1692 65) 98),(R (R Z3225 u125 125) u128 128),Z282⟩,⟨(R Z667 u79 79),Z2093,Z3905,(R Z667 u79 79)⟩,⟨Z1052,Z2364,Z4032,Z1052⟩,⟨Z1271,(R (R Z2855 u103 103) u115 115),(R Z4136 u112 112),Z1271⟩⟩,⟨⟨Z389,(R u39 Z1764 39),Z3542,Z389⟩,⟨(R u16 (R u15 Z781 15) 16),(R u98 Z2160 98),(R Z3931 u112 112),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),Z4052,(R u82 Z1113 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2946,(R Z4157 u115 115),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1510,Z3015,(R u65 Z125 65)⟩,⟨Z498,(R Z1901 u103 103),Z3759,Z498⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z3960,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R (R Z2721 u55 55) u61 61),Z4082,Z1182⟩⟩,⟨⟨(R u65 Z225 65),Z1548,(R (R Z3118 u123 123) u128 128),(R u65 Z225 65)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3874,(R (R Z617 u80 80) u92 92)⟩,⟨(R Z965 u115 115),(R Z2326 u125 125),Z4017,(R Z965 u115 115)⟩,⟨Z1224,Z2783,Z4121,Z1224⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1730 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z296 u66 66)⟩,⟨Z714,Z2103,(R Z3912 u115 115),Z714⟩,⟨Z1059,(R Z2376 u112 112),Z4037,Z1059⟩,⟨Z1280,(R (R Z2883 u55 55) u64 64),(R Z4140 u112 112),Z1280⟩⟩,⟨⟨Z402,(R u98 Z1827 98),Z3594,Z402⟩,⟨(R u16 (R u15 Z785 15) 16),Z2203,Z3938,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2586 82) 98),Z4058,(R u82 Z1120 82)⟩,⟨Z1455,(R (R Z2959 u123 123) u125 125),Z4165,Z1455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1478,Z2966,(R u65 Z26 65)⟩,⟨(R u65 Z440 65),(R u98 Z1838 98),Z3680,(R u65 Z440 65)⟩,⟨(R u16 Z793 16),(R Z2219 u123 123),Z3945,(R u16 Z793 16)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2647,Z4066,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z130 65),Z1532,(R u63 (R u59 Z3024 59) 63),(R u65 Z130 65)⟩,⟨Z547,(R u98 Z1937 98),Z3801,Z547⟩,⟨(R u82 Z909 82),(R (R Z2299 u47 47) u61 61),Z3992,(R u82 Z909 82)⟩,⟨Z1210,Z2733,(R Z4092 u115 115),Z1210⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1653 u80 80) u92 92) u95 95),(R (R Z3198 u61 61) u64 64),(R u65 Z233 65)⟩,⟨(R u15 Z634 15),Z2053,Z3895,(R u15 Z634 15)⟩,⟨(R u82 Z1000 82),Z2339,Z4024,(R u82 Z1000 82)⟩,⟨Z1231,Z2794,(R Z4127 u115 115),Z1231⟩⟩,⟨⟨Z329,(R u98 Z1737 98),Z3462,Z329⟩,⟨Z722,(R u34 Z2131 34),Z3918,Z722⟩,⟨Z1070,(R u127 Z2420 127),(R Z4044 u115 115),Z1070⟩,⟨(R u82 Z1323 82),(R Z2906 u128 128),Z4148,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1496 u95 95) u125 125),Z2994,(R u65 Z30 65)⟩,⟨(R u65 Z449 65),Z1852,Z3733,(R u65 Z449 65)⟩,⟨(R u16 Z797 16),Z2223,Z3951,(R u16 Z797 16)⟩,⟨Z1162,Z2690,Z4072,Z1162⟩⟩,⟨⟨Z175,Z1538,(R u63 (R u59 Z3031 59) 63),Z175⟩,⟨(R Z559 u79 79),(R u98 Z1944 98),Z3827,(R Z559 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2311,(R Z4005 u115 115),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1214,(R Z2748 u125 125),Z4100,Z1214⟩⟩,⟨⟨Z275,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),Z3221,Z275⟩,⟨Z653,(R (R Z2061 u103 103) u112 112),Z3901,Z653⟩,⟨Z1023,Z2361,Z4029,Z1023⟩,⟨Z1265,(R u127 Z2834 127),Z4132,Z1265⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u98 (R Z1745 u66 66) 98),Z3536,(R (R Z352 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z778 15) 16),(R u98 Z2154 98),Z3925,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u82 Z1107 82),Z2512,Z4048,(R u82 Z1107 82)⟩,⟨Z1341,(R Z2911 u128 128),(R Z4154 u115 115),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1504,Z3001,(R u65 Z115 65)⟩,⟨Z486,Z1888,Z3741,Z486⟩,⟨(R u82 (R u65 Z862 65) 82),Z2258,Z3956,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1179 u95 95),(R Z2695 u115 115),Z4076,(R Z1179 u95 95)⟩⟩,⟨⟨Z186,Z1542,Z3071,Z186⟩,⟨(R Z613 u80 80),Z1955,Z3832,(R Z613 u80 80)⟩,⟨Z949,(R Z2323 u125 125),Z4012,Z949⟩,⟨Z1218,Z2753,(R Z4118 u115 115),Z1218⟩⟩,⟨⟨Z287,(R u98 (R u65 Z1694 65) 98),(R (R Z3226 u125 125) u128 128),Z287⟩,⟨(R Z668 u79 79),Z2094,Z3907,(R Z668 u79 79)⟩,⟨Z1053,Z2365,Z4033,Z1053⟩,⟨Z1273,Z2859,(R Z4137 u112 112),Z1273⟩⟩,⟨⟨Z395,Z1781,Z3543,Z395⟩,⟨(R u16 (R u15 Z782 15) 16),Z2197,Z3933,(R u16 (R u15 Z782 15) 16)⟩,⟨(R u82 Z1114 82),(R u34 (R u18 Z2561 18) 34),Z4054,(R u82 Z1114 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z2947,Z4160,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1527,Z3016,(R u65 Z126 65)⟩,⟨(R Z509 u66 66),(R Z1904 u103 103),Z3761,(R Z509 u66 66)⟩,⟨(R u82 Z901 82),(R Z2271 u112 112),Z3982,(R u82 Z901 82)⟩,⟨Z1187,(R (R Z2722 u55 55) u61 61),Z4084,Z1187⟩⟩,⟨⟨(R u65 Z226 65),Z1549,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u65 Z226 65)⟩,⟨Z618,Z2011,Z3875,Z618⟩,⟨(R Z966 u115 115),(R Z2328 u125 125),Z4018,(R Z966 u115 115)⟩,⟨Z1225,Z2787,Z4122,Z1225⟩⟩,⟨⟨Z300,(R u98 Z1731 98),Z3335,Z300⟩,⟨(R Z718 u80 80),Z2106,Z3913,(R Z718 u80 80)⟩,⟨Z1063,(R Z2377 u112 112),Z4039,Z1063⟩,⟨Z1282,(R (R Z2884 u55 55) u64 64),(R Z4141 u115 115),Z1282⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1828 98),Z3595,(R Z403 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),Z2207,Z3939,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u82 Z1121 82),(R u98 (R u82 Z2587 82) 98),(R Z4059 u115 115),(R u82 Z1121 82)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2960 u123 123) u125 125),Z4167,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1479,Z2978,(R u65 Z27 65)⟩,⟨(R u65 Z443 65),(R u98 Z1839 98),Z3682,(R u65 Z443 65)⟩,⟨(R u16 Z794 16),(R Z2220 u123 123),Z3946,(R u16 Z794 16)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2652,Z4068,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z139,Z1534,(R u63 (R u59 Z3025 59) 63),Z139⟩,⟨Z548,(R u98 Z1938 98),Z3806,Z548⟩,⟨(R u82 Z910 82),(R (R Z2300 u47 47) u61 61),Z3996,(R u82 Z910 82)⟩,⟨Z1211,Z2739,Z4094,Z1211⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3199 u61 61) u64 64),(R u65 Z237 65)⟩,⟨Z650,Z2056,Z3896,Z650⟩,⟨(R u82 Z1008 82),Z2341,(R Z4025 u112 112),(R u82 Z1008 82)⟩,⟨Z1235,Z2795,Z4128,Z1235⟩⟩,⟨⟨Z332,(R u98 Z1739 98),Z3465,Z332⟩,⟨(R Z723 u80 80),(R u98 Z2145 98),Z3921,(R Z723 u80 80)⟩,⟨Z1072,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4045,Z1072⟩,⟨(R u82 Z1331 82),(R Z2907 u128 128),Z4150,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1497 u95 95) u125 125),Z2995,(R u65 Z31 65)⟩,⟨(R u65 Z450 65),(R u39 Z1866 39),Z3735,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2252,(R Z3952 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1168,Z2691,(R Z4073 u115 115),Z1168⟩⟩,⟨⟨Z176,Z1539,(R u63 (R u59 Z3035 59) 63),Z176⟩,⟨(R Z564 u79 79),(R u98 Z1948 98),Z3829,(R Z564 u79 79)⟩,⟨Z917,Z2313,(R Z4006 u115 115),Z917⟩,⟨Z1215,(R Z2750 u125 125),Z4102,Z1215⟩⟩,⟨⟨Z276,(R u34 (R u1 Z1669 1) 34),Z3222,Z276⟩,⟨Z654,(R (R Z2062 u103 103) u112 112),Z3902,Z654⟩,⟨Z1038,Z2362,Z4030,Z1038⟩,⟨Z1267,(R u127 Z2841 127),(R Z4134 u112 112),Z1267⟩⟩,⟨⟨Z353,Z1746,Z3538,Z353⟩,⟨(R u16 (R u15 Z779 15) 16),(R u98 Z2157 98),Z3927,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u82 Z1108 82),(R Z2537 u115 115),Z4049,(R u82 Z1108 82)⟩,⟨Z1381,Z2912,(R Z4155 u115 115),Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1507,Z3004,(R u65 Z117 65)⟩,⟨Z489,Z1898,Z3756,Z489⟩,⟨(R u82 (R u65 Z864 65) 82),Z2259,Z3957,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1180 u95 95),(R Z2696 u115 115),Z4077,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z190 u66 66),Z1545,(R u59 Z3073 59),(R Z190 u66 66)⟩,⟨(R (R Z614 u80 80) u92 92),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3848,(R (R Z614 u80 80) u92 92)⟩,⟨Z951,Z2324,Z4014,Z951⟩,⟨Z1222,Z2755,Z4119,Z1222⟩⟩,⟨⟨Z288,(R u98 (R u65 Z1695 65) 98),(R (R Z3227 u125 125) u128 128),Z288⟩,⟨(R Z670 u79 79),Z2096,(R Z3909 u112 112),(R Z670 u79 79)⟩,⟨Z1057,Z2374,Z4034,Z1057⟩,⟨Z1274,(R (R Z2880 u55 55) u64 64),(R Z4138 u112 112),Z1274⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z1795 u103 103) u115 115),Z3589,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z783 15) 16),Z2198,(R Z3934 u115 115),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2577 82) 98),Z4055,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2948,Z4162,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1528,Z3017,(R u65 Z127 65)⟩,⟨Z512,Z1905,Z3762,Z512⟩,⟨(R u82 Z902 82),(R Z2275 u112 112),Z3984,(R u82 Z902 82)⟩,⟨Z1191,(R (R Z2724 u55 55) u61 61),(R Z4086 u112 112),Z1191⟩⟩,⟨⟨(R u65 Z227 65),Z1550,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u65 Z227 65)⟩,⟨(R u15 Z621 15),(R u39 Z2019 39),Z3877,(R u15 Z621 15)⟩,⟨(R Z967 u115 115),Z2329,Z4019,(R Z967 u115 115)⟩,⟨Z1226,Z2788,Z4123,Z1226⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1732 98),Z3337,(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z719 u80 80),Z2111,Z3914,(R Z719 u80 80)⟩,⟨Z1064,(R Z2378 u112 112),Z4040,Z1064⟩,⟨Z1286,Z2891,(R Z4142 u115 115),Z1286⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1829 98),Z3596,(R Z404 u80 80)⟩,⟨(R u16 (R u15 Z787 15) 16),Z2209,Z3942,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1129,(R u59 Z2596 59),Z4061,Z1129⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2961 u123 123) u125 125),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
