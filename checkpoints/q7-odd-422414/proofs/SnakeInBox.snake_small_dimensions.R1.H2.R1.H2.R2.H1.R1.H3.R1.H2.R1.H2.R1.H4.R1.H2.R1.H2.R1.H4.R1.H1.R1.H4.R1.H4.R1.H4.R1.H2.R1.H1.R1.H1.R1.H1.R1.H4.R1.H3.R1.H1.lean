import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 96218744414351) (lf 48384350765078) (lf 3309923)) (node (lf 96216999387275) (lf 30239925518358) (lf 133056343859394) (lf 10469769244)) (node (lf 119307280507017) (lf 139101174472861) (lf 1974385) (lf 131953878499386)) (node (lf 417827) (lf 630859) (lf 68727329366077) (lf 16912449626))) (node (node (lf 4765048839) (lf 62126769446953) (lf 53332287234073) (lf 83572547584016)) (node (lf 3422740499) (lf 11511308765289750265880) (lf 1044962122311188646) (lf 786467)) (node (lf 10537361547) (lf 106115221553312) (lf 63779392733234) (lf 138551351017536)) (node (lf 127005338427527) (lf 43435675926542) (lf 3227907) (lf 133056342933606))) (node (node (lf 110511187435657) (lf 63225878437907) (lf 50033282596890) (lf 133050571571216)) (node (lf 10268876947) (lf 33539064422427) (lf 136905372803273) (lf 11677769774)) (node (lf 8117414157133615890572) (lf 1745097) (lf 68727597867093) (lf 16241279043)) (node (lf 32438747488267) (lf 63227757764691) (lf 3326245) (lf 32438747488267))) (node (node (lf 11476885643) (lf 2007219) (lf 138553297895628) (lf 126454038577176)) (node (lf 100615582834835) (lf 35738222026781) (lf 68727060930667) (lf 126456051843126)) (node (lf 53328528744465) (lf 860233) (lf 66528306077785) (lf 737366)) (node (lf 7315234859) (lf 7852499029) (lf 3227973) (lf 7315234859)))) (node (node (node (lf 1204359) (lf 96218677297294) (lf 53332287348821) (lf 3342697)) (node (lf 11745222795) (lf 101167352135830) (lf 893029) (lf 131951865233436)) (node (lf 7969822190145161576596) (lf 35738222010401) (lf 62129655578672) (lf 12885450816)) (node (lf 30239724216359) (lf 630797) (lf 68727262117948) (lf 16107044960))) (node (node (lf 13355786375) (lf 132504104607919) (lf 136903762026649) (lf 102264245534736)) (node (lf 3025491222364862709779) (lf 16711622839) (lf 66528037642343) (lf 16241279011)) (node (lf 12550627467) (lf 811075) (lf 134706483716275) (lf 1597526)) (node (lf 126455515504774) (lf 7583948873) (lf 3326223) (lf 133056611369066))) (node (node (lf 1812062219) (lf 12282388627) (lf 68725987057755) (lf 10200834072)) (node (lf 14295441557) (lf 32989308600346) (lf 1925227) (lf 133052584837166)) (node (lf 1269911) (lf 47834058006599) (lf 139104933028083) (lf 16912449603)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3309867) (lf 90067113590792198824411146))) (node (node (lf 86321394720907) (lf 1548437) (lf 6510321753) (lf 136349643374616)) (node (lf 12282159251) (lf 68723570860061) (lf 68727060930637) (lf 136351656640566)) (node (lf 10805813401) (lf 13490512009) (lf 66528238960728) (lf 15704342614)) (node (lf 1433647) (lf 16443416787) (lf 3211591) (lf 1433647)))) (node (node (node (lf 1597587) (lf 35737416622121) (lf 66526963769431) (lf 3342701)) (node (lf 97316510998665) (lf 35737953558569) (lf 57181517660230) (lf 11677319203)) (node (lf 1269787) (lf 35738154893344) (lf 16175169712) (lf 12885639232)) (node (lf 56628540203047) (lf 13758980237) (lf 139104597410012) (lf 15435874405))) (node (node (lf 11208417415) (lf 131954281685166) (lf 51133398278219) (lf 9664315408)) (node (lf 12013723795) (lf 12953526425) (lf 66528037642313) (lf 102266258800686)) (node (lf 51129505521691) (lf 1859779) (lf 134156727894194) (lf 1597536)) (node (lf 7046766631) (lf 7584096333) (lf 3244315) (lf 136355548954736))) (node (node (lf 5033385995) (lf 16308920467) (lf 68725987057749) (lf 105563317338136)) (node (lf 47830433718291) (lf 102816351084699) (lf 59380809154602) (lf 105565330604086)) (node (lf 1318945) (lf 98530627489893313900199942) (lf 16980549875) (lf 786510)) (node (lf 129204361715851) (lf 133604958691475) (lf 3309875) (lf 129204361715851))) (node (node (lf 112160656171146) (lf 1499191) (lf 53332488683552) (lf 100066027552796)) (node (lf 31338296188951) (lf 12953559227) (lf 110016824881924623227781164) (lf 13087752250)) (node (lf 12953329817) (lf 1663051) (lf 136905641238745) (lf 16912449622)) (node (lf 25841409253391) (lf 14564368533) (lf 3293523) (lf 25841409253391)))) (node (node (node (lf 2617368583) (lf 62125695688721) (lf 66526426882073) (lf 3342709)) (node (lf 792721505079378056) (lf 66524279136281) (lf 128108608643239) (lf 548899)) (node (lf 50031738707987) (lf 869298094524989600) (lf 64329148555315) (lf 128655746220096)) (node (lf 88859811084653856798556166) (lf 5302214727) (lf 1139544861982818492) (lf 16643981413))) (node (node (lf 1122313) (lf 1466419) (lf 50583642456138) (lf 9664503824)) (node (lf 14161436819) (lf 1116998273120780440) (lf 108807751488355205353373736) (lf 11677581358)) (node (lf 121506572230797) (lf 1646787) (lf 2007157) (lf 15704342595)) (node (lf 1400875) (lf 7584096273) (lf 3195173) (lf 138555109113976))) (node (node (lf 13624254603) (lf 133603213598867) (lf 68725987057693) (lf 10201251864)) (node (lf 47832446984199) (lf 103366643761306) (lf 129758144512170) (lf 12214517814)) (node (lf 35736342732817) (lf 1646665) (lf 16712114389) (lf 16107044942)) (node (lf 128655344099466) (lf 7852433491) (lf 3326269) (lf 128655344099466))) (node (node (lf 43433863536651) (lf 30239992635415) (lf 106994141352965631956762658) (lf 13087506460)) (node (lf 84122774184073) (lf 16980091067) (lf 139104396091597) (lf 12483035194)) (node (lf 106113677893777) (lf 58829174300683) (lf 136904768684216) (lf 15704342618)) (node (lf 25841342136334) (lf 48934106587207) (lf 3318163) (lf 25841342136334))))) (node (node (node (node (lf 548875) (lf 96768768688294) (lf 48384350666774) (lf 3342691)) (node (lf 9731956871) (lf 101717107957927) (lf 133056612294850) (lf 10469810204)) (node (lf 119307280490633) (lf 16980091037) (lf 7584194665) (lf 133053390143546)) (node (lf 811043) (lf 7315497035) (lf 68727329235005) (lf 827488))) (node (node (lf 2582715319200744800263) (lf 62126769446929) (lf 66526963769369) (lf 85771570872336)) (node (lf 5570224147) (lf 11511308769138242289688) (lf 127558852591782) (lf 15435874339)) (node (lf 12550643867) (lf 581699) (lf 63779392602162) (lf 639043)) (node (lf 127005875298439) (lf 6510207053) (lf 3293443) (lf 136354877866086))) (node (node (lf 109960827576454) (lf 11289920813158002606098) (lf 1810525) (lf 136349106503696)) (node (lf 117108257235091) (lf 32439015923739) (lf 131957033582792) (lf 126455514972206)) (node (lf 1319067) (lf 1745101) (lf 13724918087124272316500) (lf 16241942642)) (node (lf 58827831894059) (lf 63228026200147) (lf 3162407) (lf 58827831894059))) (node (node (lf 13624369291) (lf 1548473) (lf 121510263619740) (lf 128653061865496)) (node (lf 10268893319) (lf 68723839311931) (lf 62129722712109) (lf 128655075131446)) (node (lf 53330676293657) (lf 7047159881) (lf 66528306077753) (lf 786518)) (node (lf 4094042157) (lf 7852433429) (lf 3293509) (lf 4094042157)))) (node (node (node (lf 1597575) (lf 1450033) (lf 66526426882133) (lf 3178861)) (node (lf 11745222791) (lf 101167352037526) (lf 958565) (lf 133051376877596)) (node (lf 7969822186296669536392) (lf 35738221944865) (lf 132507057856689) (lf 13087801408)) (node (lf 56628003282983) (lf 7315628109) (lf 68726725247036) (lf 16241279072))) (node (node (lf 10134610055) (lf 132503030849681) (lf 136903761928345) (lf 105562780467216)) (node (lf 10134659219) (lf 106115288719513) (lf 62129454243881) (lf 16643981347)) (node (lf 837755303000948874) (lf 1630403) (lf 134706483585203) (lf 737347)) (node (lf 126456052375686) (lf 7584096335) (lf 3162391) (lf 136355146301546))) (node (node (lf 2885804043) (lf 16308953267) (lf 53332555816989) (lf 95667712540696)) (node (lf 954848893111279762) (lf 32438948806682) (lf 59930565173291) (lf 136351119769646)) (node (lf 1269903) (lf 56630151028807) (lf 136905641320661) (lf 16913031292)) (node (lf 90068884478223274941366282) (lf 102157552558725185994768402) (lf 3244337) (lf 90068884478223274941366282))) (node (node (lf 112709673787531) (lf 2007229) (lf 53332555800609) (lf 138548666662936)) (node (lf 12282159239) (lf 68723839311917) (lf 68727060930605) (lf 138550679928886)) (node (lf 10805813393) (lf 15638143177) (lf 66528238960696) (lf 16107044950)) (node (lf 26941189349415) (lf 14295916693) (lf 3162443) (lf 26941189349415)))) (node (node (node (lf 106662426919046) (lf 62125695688745) (lf 53332287348761) (lf 3285391)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 57181517660198) (lf 12214255651)) (node (lf 32437539397651) (lf 35738154827808) (lf 16175136944) (lf 12885688384)) (node (lf 56628003266567) (lf 15906611405) (lf 139104597409980) (lf 15704342629))) (node (node (lf 13355901063) (lf 131953275027600) (lf 51133398278171) (lf 9664380944)) (node (lf 14161207443) (lf 16711688377) (lf 66528037642281) (lf 105564793733166)) (node (lf 3394471143134332141588) (lf 598083) (lf 134156727763122) (lf 827459)) (node (lf 3825606697) (lf 6510190609) (lf 3326235) (lf 138554572243056))) (node (node (lf 5033517067) (lf 102816619585683) (lf 53332555767837) (lf 10201096216)) (node (lf 47830433718279) (lf 846779546229620890) (lf 58830449360938) (lf 12214362166)) (node (lf 18143888220177) (lf 98531217785703672605851654) (lf 16443662549) (lf 827470)) (node (lf 129205167022219) (lf 133055135768770) (lf 3277113) (lf 129205167022219))) (node (node (lf 1171471) (lf 31339772796967) (lf 1859683) (lf 102265050841116)) (node (lf 48930482233367) (lf 106115557187741) (lf 139104396091627) (lf 12482887738)) (node (lf 12953329809) (lf 50033081294923) (lf 136905574121688) (lf 786522)) (node (lf 26391433527334) (lf 16443482325) (lf 3178841) (lf 26391433527334)))) (node (node (node (lf 4764852231) (lf 35737416605713) (lf 66526963769429) (lf 3252619)) (node (lf 792721505079361672) (lf 35737953443865) (lf 128108608413863) (lf 639011)) (node (lf 50031738707979) (lf 106115490054320) (lf 64329148424243) (lf 131954281152576)) (node (lf 88859811120682653817520134) (lf 5302214671) (lf 3162371) (lf 16912449637))) (node (node (lf 84122371432583) (lf 32439284424723) (lf 414381199000682522) (lf 126453501706256)) (node (lf 7748434236364146507923) (lf 1531963) (lf 136905372803303) (lf 11677646894)) (node (lf 6936696433977169445004) (lf 1679555) (lf 68727597867123) (lf 15705071722)) (node (lf 32438747504683) (lf 12396716473472743178256) (lf 3227941) (lf 32438747504683))) (node (node (lf 10403045515) (lf 1515699) (lf 105181121517887267174711324) (lf 10201284632)) (node (lf 10256632912558071889926) (lf 102816283967642) (lf 129758144315562) (lf 12214550582)) (node (lf 53328528777233) (lf 598087) (lf 16980549845) (lf 16241279054)) (node (lf 1053944579064422538) (lf 6241853525) (lf 3350935) (lf 1053944579064422538))) (node (node (lf 43433863536647) (lf 30790016974886) (lf 106994141370980030466244642) (lf 10469621788)) (node (lf 119307280507029) (lf 139100906021021) (lf 131957302051020) (lf 12483076154)) (node (lf 106113677861009) (lf 99740291179273090748661770) (lf 1121530463204868280) (lf 16107044954)) (node (lf 97318524510375) (lf 48934106587159) (lf 3162467) (lf 97318524510375))))) (node (node (node (node (lf 9518817198302440800262) (lf 96768768688270) (lf 47834259308566) (lf 3211625)) (node (lf 96216999387271) (lf 100617327796375) (lf 827491) (lf 126454307012636)) (node (lf 6789122479188201341064) (lf 1581121) (lf 62129722695729) (lf 136351925076026)) (node (lf 1315106069726691362) (lf 761933) (lf 68727262249052) (lf 15435874400))) (node (node (lf 9597689991) (lf 91882494649641645356941328) (lf 103972048106303450790821912) (lf 95667175669776)) (node (lf 3422773267) (lf 12953526455) (lf 127008761233574) (lf 15704342563)) (node (lf 102814874558603) (lf 614467) (lf 63228495937586) (lf 1597518)) (node (lf 100067236438150) (lf 7583948877) (lf 3326211) (lf 138553901154406))) (node (node (lf 109961364447366) (lf 11289920815357025861650) (lf 53332555817045) (lf 138548129792016)) (node (lf 10537345173) (lf 32989308665898) (lf 136355080093896) (lf 128654538260526)) (node (lf 1319063) (lf 116561924391106) (lf 13724936101522781798484) (lf 16643981379)) (node (lf 58827026554891) (lf 63228026216531) (lf 3326247) (lf 58827026554891))) (node (node (lf 13624500363) (lf 1515669) (lf 138553297895580) (lf 131951596797976)) (node (lf 12282175639) (lf 33539064438813) (lf 68726792478797) (lf 131953610063926)) (node (lf 53330676293649) (lf 14564270279) (lf 66528305946681) (lf 827478)) (node (lf 3288702989) (lf 14564368595) (lf 3342661) (lf 3288702989)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 48934106603545) (lf 3244397)) (node (lf 2214731791) (lf 100617260679318) (lf 1892455) (lf 136349911810076)) (node (lf 7969822190145161576584) (lf 35737953509409) (lf 16175169768) (lf 12885540928)) (node (lf 56628540153895) (lf 14832738507) (lf 139104664527069) (lf 16643981408))) (node (node (lf 11208351879) (lf 132504104607889) (lf 136354006204616) (lf 9664225296)) (node (lf 10403094675) (lf 136902151184567) (lf 66527500755017) (lf 16912449571)) (node (lf 1286173) (lf 1663171) (lf 133605898215603) (lf 1597530)) (node (lf 3288670247) (lf 6510206993) (lf 3211543) (lf 138554169589866))) (node (node (lf 5033287691) (lf 12550824083) (lf 68725718605901) (lf 100065759117336)) (node (lf 1237015) (lf 103916399648939) (lf 59380809351242) (lf 138550143057966)) (node (lf 1237135) (lf 56630687948871) (lf 16712114419) (lf 704590)) (node (lf 102816082649227) (lf 102158438002440724053245970) (lf 3326257) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 2007189) (lf 6510321697) (lf 10469269532)) (node (lf 819738705199775878) (lf 68723839311901) (lf 110016382146554406048989228) (lf 105565599039546)) (node (lf 12953329821) (lf 14564270217) (lf 66528238829624) (lf 16241279062)) (node (lf 26941189349391) (lf 14832836821) (lf 3244369) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 35737416622097) (lf 66526426882121) (lf 3277173)) (node (lf 720655664502898824) (lf 66524816023607) (lf 57181517430822) (lf 12482723875)) (node (lf 32437539397643) (lf 35737886392352) (lf 1990771) (lf 12885729344)) (node (lf 56628540137479) (lf 14832738445) (lf 139104597278908) (lf 16107044965))) (node (node (lf 13356032135) (lf 1080969475564880016) (lf 51133398212635) (lf 9664413712)) (node (lf 12013756563) (lf 16711622809) (lf 108807456308923179341512744) (lf 11677491246)) (node (lf 3394471143134332141580) (lf 630851) (lf 1099011914909499570) (lf 15435874371)) (node (lf 7046832169) (lf 7584096329) (lf 3293473) (lf 136355683172466))) (node (node (lf 10403029131) (lf 133603213631667) (lf 68725987057741) (lf 13087473688)) (node (lf 47832447000599) (lf 103366643826858) (lf 130307900334251) (lf 13087719478)) (node (lf 35736342732825) (lf 126457260597442) (lf 139104933028053) (lf 15435874382)) (node (lf 102266259726474) (lf 116562394103954) (lf 3309881) (lf 102266259726474))) (node (node (lf 25839664226315) (lf 31339772796951) (lf 63229100089443) (lf 105563585773596)) (node (lf 48932092846103) (lf 139101174472891) (lf 132507057873101) (lf 12482953274)) (node (lf 88521223381137) (lf 58829979639883) (lf 136905574121656) (lf 827482)) (node (lf 26391433527310) (lf 14832803989) (lf 3293529) (lf 26391433527310)))) (node (node (node (lf 2617434119) (lf 62126769446957) (lf 53332287332377) (lf 3187075)) (node (lf 1204243) (lf 66524816023593) (lf 127558852821190) (lf 704547)) (node (lf 10404224881745549475850) (lf 106115490054304) (lf 63228563054643) (lf 133053792796736)) (node (lf 100617059360903) (lf 5302181903) (lf 3187075) (lf 128658296356966))) (node (node (lf 110510650499207) (lf 63225878470707) (lf 50583642456090) (lf 128652524994576)) (node (lf 15944596496403) (lf 33539064487979) (lf 132506789404873) (lf 11677679662)) (node (lf 8117288054694580748428) (lf 1745091) (lf 66528306159701) (lf 16107044931)) (node (lf 58827026571307) (lf 1728595) (lf 3260709) (lf 58827026571307))) (node (node (lf 11476787339) (lf 1548467) (lf 139103053717661) (lf 10201333784)) (node (lf 10256777027746147745798) (lf 1548349) (lf 129207784521898) (lf 12214599734)) (node (lf 53330676293661) (lf 7047028807) (lf 1135043461982863572) (lf 16643981390)) (node (lf 3288703019) (lf 7852466261) (lf 3178821) (lf 3288703019))) (node (node (lf 9961593089371192508422) (lf 30790016974870) (lf 133606435250403) (lf 10469687324)) (node (lf 119307817394327) (lf 12953559197) (lf 138554371817676) (lf 126456320278586)) (node (lf 319523) (lf 112163810721930) (lf 2072701) (lf 16241279066)) (node (lf 97318524510351) (lf 48934106488855) (lf 3228003) (lf 97318524510351))))) (node (node (node (node (lf 1138823) (lf 96768768655502) (lf 1777753) (lf 3309929)) (node (lf 11745239183) (lf 101167352135846) (lf 860261) (lf 128653330300956)) (node (lf 7969714099905612644488) (lf 35738222010417) (lf 7584161841) (lf 138550948364346)) (node (lf 1368103) (lf 893005) (lf 68727262249020) (lf 15704342624))) (node (node (lf 11208302727) (lf 106114751783057) (lf 103972048137830297449857048) (lf 100065222246416)) (node (lf 5570256915) (lf 12416639129) (lf 1908841) (lf 16107044899)) (node (lf 12550627475) (lf 680003) (lf 134706483716307) (lf 704579)) (node (lf 126456052433063) (lf 6510207049) (lf 3350935) (lf 131957099724906))) (node (node (lf 1138699) (lf 12550856883) (lf 53332555817037) (lf 85772107743256)) (node (lf 117108525703317) (lf 32989308665882) (lf 136355549880520) (lf 131953073193006)) (node (lf 1319055) (lf 1630279) (lf 13724936103172250566740) (lf 16644595832)) (node (lf 58827831861259) (lf 50033618214931) (lf 3162411) (lf 58827831861259))) (node (node (lf 7453250302387237781643) (lf 2007225) (lf 138553297830044) (lf 133051108442136)) (node (lf 100615582834823) (lf 68723570860077) (lf 68726792478765) (lf 133053121708086)) (node (lf 10625756950164750401552) (lf 15638012103) (lf 66527500640313) (lf 15435874390)) (node (lf 7315365933) (lf 14832804051) (lf 3162439) (lf 7315365933)))) (node (node (node (lf 1597579) (lf 26941189365777) (lf 53332287348809) (lf 3309933)) (node (lf 3288473615) (lf 1515577) (lf 57731273482279) (lf 138548935098396)) (node (lf 7969822190145161560200) (lf 35738154893360) (lf 132506990739632) (lf 12885606464)) (node (lf 30239724199943) (lf 15906480331) (lf 139104664527037) (lf 16912449632))) (node (node (lf 13355835527) (lf 105564995960976) (lf 119311240331416) (lf 13087408144)) (node (lf 10403111059) (lf 136901614297241) (lf 66527500754985) (lf 100067235512366)) (node (lf 33537319477275) (lf 1728707) (lf 134156727894226) (lf 786499)) (node (lf 3825541159) (lf 7583948817) (lf 3293463) (lf 133057014022256))) (node (node (lf 2885902347) (lf 16308986035) (lf 68725718605853) (lf 102264782405656)) (node (lf 30238247673875) (lf 103916399583387) (lf 59380809351210) (lf 102266795671606)) (node (lf 87971266216078) (lf 47834057990151) (lf 139104664576213) (lf 737358)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3162419) (lf 129205167055019))) (node (node (lf 112159850864778) (lf 1098981675520901268) (lf 6510288929) (lf 95667980976156)) (node (lf 1253401) (lf 11658900736126696652828) (lf 110016824868412175078228012) (lf 12482797626)) (node (lf 10805780625) (lf 15638012041) (lf 66527433523256) (lf 16643981398)) (node (lf 26941189316623) (lf 16443449557) (lf 3162451) (lf 26941189316623)))) (node (node (node (lf 1543626759) (lf 62126769446959) (lf 48934106505241) (lf 3309941)) (node (lf 792721505079378060) (lf 66524279136297) (lf 56631426072614) (lf 12885426211)) (node (lf 50031738724379) (lf 106115557171377) (lf 64329148555347) (lf 126456722931776)) (node (lf 88858040197222780681601030) (lf 15906480269) (lf 139104060407996) (lf 16241279077))) (node (node (lf 7305658333200028598407) (lf 131954281685136) (lf 50033349713947) (lf 9664462864)) (node (lf 14161240211) (lf 136902151184537) (lf 108807751456828358694338600) (lf 13087653934)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 133605831098546) (lf 15436636262)) (node (lf 7046897705) (lf 6510157841) (lf 3178789) (lf 138554706460786))) (node (node (lf 11476770955) (lf 133602945163411) (lf 53332555702301) (lf 10201186328)) (node (lf 47832446984211) (lf 103366643826842) (lf 129758144512202) (lf 12214452278)) (node (lf 53328528777241) (lf 109964519030918) (lf 16980582645) (lf 15704342606)) (node (lf 128654538793098) (lf 1744981) (lf 3277117) (lf 128654538793098))) (node (node (lf 43433863553039) (lf 31339772698647) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 48932092911641) (lf 12685107357) (lf 139104127639757) (lf 12482986042)) (node (lf 106113677893785) (lf 50033081278475) (lf 136905573990584) (lf 15435874394)) (node (lf 26391433494542) (lf 16443416725) (lf 3244381) (lf 26391433494542)))) (node (node (node (lf 4764917767) (lf 35737416572945) (lf 66526963769417) (lf 3219847)) (node (lf 1812127763) (lf 66524816023577) (lf 127558852821158) (lf 737315)) (node (lf 10537361555) (lf 106115489988768) (lf 63779392733266) (lf 136352327729216)) (node (lf 127005875364007) (lf 43435743043599) (lf 3195139) (lf 131956831289446))) (node (node (lf 110511187370119) (lf 63225610002451) (lf 50583642390554) (lf 131951059927056)) (node (lf 86321931657363) (lf 33539064487963) (lf 136904835915977) (lf 11677728814)) (node (lf 8117414157133615939732) (lf 1679561) (lf 68727329415253) (lf 16107724912)) (node (lf 58827831877675) (lf 50033618231379) (lf 3309861) (lf 58827831877675))) (node (node (lf 13624270987) (lf 1466517) (lf 139103053652125) (lf 10201374744)) (node (lf 10268893331) (lf 35738222026797) (lf 1941613) (lf 12214640694)) (node (lf 35736342700049) (lf 729161) (lf 2039929) (lf 16912449614)) (node (lf 4094009387) (lf 5973385237) (lf 3195205) (lf 4094009387))) (node (node (lf 9731956875) (lf 30790016876566) (lf 128658297348290) (lf 10469720092)) (node (lf 101715094462601) (lf 16980123837) (lf 138554573168844) (lf 128655343566906)) (node (lf 352291) (lf 1679437) (lf 68727329366109) (lf 16643981402)) (node (lf 97318524477583) (lf 48384350765126) (lf 3260771) (lf 97318524477583))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca277c48909dd 0x18aa3ddc2190446 0x1eee3dd8625042e 0x1ec43c683ab0eb9) (w 0x1e14254878c8f7b 0x1f0623e849c8f7f 0x16fa3e1c4a90ad1 0xcdc0c285e30bf2)) (q (w 0x1f1e0e782088f8b 0xc523e4c1b905b1 0x112c34447cb842e 0x33414447cd8ef6) (w 0x125c0c3828c8f9f 0x1f4e0e181f48fa3 0x173a3eac2590025 0x61412185b70c3a))) (q (q (w 0x173e14a827a8487 0x14223ebc2e3061d 0x112109c2130966 0x17c26d47d9804e) (w 0x13cc28647db840a 0x1f7e2a485328fbb 0x1c1a3f0c4f309ad 0x1bb23f1c72105e6)) (q (w 0x1f8e3f1830105f6 0x4a3f2c7290025 0x1d2c00947e78e5a 0x1fae38580128fd3) (w 0x4a3f6c7310025 0x1b5400947ef8de2 0x1b6414a876e8fe3 0x67c14647f38e1e)))) (q (q (q (w 0x1b6420886e88feb 0xa543c647f78dba 0xcda3fcc6dd0e26 0x169c2e047fb8bba) (w 0x15242bb45a7830a 0x1ff62a685768b83 0x1ffe16b806105a9 0x2006243856b0f31)) (q (w 0x200e35f81cd0fd9 0x201609481270fcd 0x14c2403c2290635 0x11f426c48098a92) (w 0x1e9425d87b29017 0x1b3411487b2901b 0x1dac25d8766901f 0x204e27c85109023))) (q (q (w 0x20560cf825d050d 0x82240bc19f0945 0xf143bb4819833e 0xb84347481b8f42) (w 0xbb4189481d85c6 0x1a2c1708702903f 0x1c441e2871c9043 0xcac19884a49047)) (q (w 0x209e2548494904b 0x1e1a414c7250025 0x734102482b88ea 0x20be1b58512905b) (w 0x20c635d84110d95 0x1a043c7844f0ee5 0x20d625385129067 0x70c16448378ade))))) (q (q (q (q (w 0xc5241dc2e91073 0x174049483d842a 0x48c340483f80ae 0x1442420c30f05da) (w 0x137c287484389be 0x6e411c82d4908b 0x21261dc876a908f 0x212e12d826305ad)) (q (w 0x16dc426c61d0b35 0x714427c185000a 0x129c2b541bd837a 0x214e29e856c90a3) (w 0x144242ac4230ad9 0x61c24b48578416 0x216e26f850c90b3 0x42442ec36d0085))) (q (q (w 0x166c002485f820a 0x3a4009459b8b3a 0x8a4289459d81d6 0x218e29c858690c3) (w 0x19a2432c53b0a45 0xc72433c293052a 0x14ec2c4486982da 0x21b614c885490d7)) (q (w 0x1372437c191092d 0x1e22031c06100c6 0x17c26e4871875e 0xee4318405f80ba) (w 0x21d614a831490e7 0x15ba43bc3b90eb1 0x13cc26c48798952 0x21f629c852090f7)))) (q (q (q (w 0x21fe29c82dd0b29 0x18ca440c4f30b21 0xa543a348499092 0x8f429248838e16) (w 0x1d444398758910b 0x221e29c859490e7 0x9ac2c848898886 0x8f4163488b8b2e)) (q (w 0x223e0e184d0911b 0x1fcc14c81710cb1 0x137c2cb489184e2 0x225625e850c9127) (w 0x144a250c1870941 0x18742f748978416 0x226629c856c8bdf 0x19722f5c61d0bd5))) (q (q (w 0x14ec3af489b81aa 0x227e253856e913b 0x18fa450c2f50b29 0x1eee3dd86c7042a) (w 0x162a451c18704fd 0xa6438f48a589c2 0x22a61748674914f 0x1432455c3ed0689)) (q (w 0x8e414648ad898a 0x22c61f38344915f 0x22ce2b982670af1 0x14ec45ac4190ad9) (w 0x22e611c82da916f 0xa3245dc1d10411 0x195400948bd8352 0xc84131831e917f)))))) (q (q (q (q (q (w 0x1442685dc9183 0x8ec42745dd866e 0x230e2398530909b 0x15d2462c2550519) (w 0x95416d48c7894e 0x232e1f785909193 0x23363b081170cf9 0x119a467c36506ad)) (q (w 0x14ba232c4650686 0x165436643f387e6 0x234612a853688cf 0x15b2124c2490511) (w 0x112421c48d38a76 0x235e1e2843c91ab 0x23661b983770bb9 0x15a246dc2ed0621))) (q (q (w 0x1b6246ec4a70a72 0x133246fc6db078a 0xda402248e189c2 0x12ec28948e38052) (w 0x239e0bb831c91cb 0x23a61e383bf0bb9 0x23ae2b7820b1069 0xb52476c29f062a)) (q (w 0x10fa477c26104d6 0x98429b48f18892 0x92c29848f38a5e 0x23de1d586be91eb) (w 0x154e23e85530a5d 0xc8411682ff09fd 0x5bc0a748f9863a 0x100a47ec07f11f7)))) (q (q (q (w 0x23fe35d88fd019a 0x100a480c3ad0c49 0xd3420c890381aa 0x154c361864b0d76) (w 0xe9c46c49058d5e 0x241447f8900920f 0x1b0c35c86bb069a 0x157c35f88310aa6)) (q (w 0x241612d857691ff 0x100c21480d50c95 0x101c35d834d1213 0x1abc2a58533120a) (w 0x23fc365490b8d86 0x23fe2a986b91216 0x13cc486c3ab0d8d 0xac447c490f8d9a))) (q (q (w 0x241420389089223 0x2426357854b0a66 0x19bc489c44b08e1 0x1aca48ac1210d7a) (w 0x56c0ae86251222 0x35432581210cde 0x484337491182a2 0x2444201491782ae)) (q (w 0x1afc35d8831122a 0xd0c35d834d1212 0x1b0c35c88ff0d5e 0xe9c19b48ff8aa6) (w 0x112448749098bca 0x1a404a490f88e2 0x55c312866f00fe 0x1af4487815102c2))))) (q (q (q (q (w 0x10a435f864b008a 0x152c2998905080e 0x243c35c49118d72 0x246e22184709233) (w 0x1afc41889190d79 0x53c03f89009233 0x1ae41a68403019a 0x20c40a886c30d76)) (q (w 0x180423d8490923b 0x246448e86be923f 0x1af2488c5531222 0x192c48b8919921e) (w 0x241420384290d7e 0x245248ec54b0a66 0x23e248ac6bf1062 0x57431286b30556))) (q (q (w 0x192c090866f02b6 0x245435f8151122e 0xd0c48886b9123a 0xd3420148ff91fe) (w 0x192c06a86b91223 0x241436184070852 0x14bc29986bb08fa 0x241c1d049158a96)) (q (w 0x33406c814f00e6 0x24640a886bd0806 0x1b0434886b51062 0x1afc35c86bb07ae) (w 0x4c04e86b9069a 0x241e35d86c30d6e 0x11c248bc4490b09 0x245c35e491988b2)))) (q (q (q (w 0x14e42a786cd0d7e 0x241c05a891d8a66 0x1adc47f801309be 0x1f540ea4907922a) (w 0x247248ac53709ba 0x11f448386af04ae 0x23fc00984df122a 0x1adc1be46af8d6e)) (q (w 0x1abe47f83430d5e 0x112c36682fb0cdd 0x112423388ff8892 0x1acc15688f888cf) (w 0x5440b081630c4a 0x1ae448786be91f3 0x242c35f88f90d7a 0x101c214864b0d72))) (q (q (w 0xd0c2a58533120a 0x241e224847091f3 0xcda233c44308cd 0x242e1d185e58bca) (w 0x14e42a789170d99 0x245e236843e922b 0x41248ec24b0a65 0x334312864b0076)) (q (w 0x1acc201816502c6 0x9744878151063a 0x2454299825b04be 0x1aec1a684df0d7a) (w 0x23e435f88310d72 0x127a357c6c30d5e 0x154c35748f9806a 0x1abe0e987d48aa7))))))) (q (q (q (q (q (q (w 0x11c2487c3ab0d71 0xabc2bb491582c6 0x248e17482c69243 0x13d4487c90f0d8d) (w 0x154e35b8553068a 0xa1c14480310351 0x154e2a986be924b 0x1ae4493c34d07fd)) (q (w 0x24ae25484909253 0x2452496c90f0d7d 0xacc32586b30826 0xfa41f28577056a) (w 0x13cc36684490d76 0x24b427a83450d7a 0x24a2497c5530d6e 0x1aec1de892f1062))) (q (q (w 0x24a635f86c30aa6 0xa22497c2b30aed 0x75426e49318166 0x23d62a688f49267) (w 0xd5a2f0c5e1066d 0x24d624e849f006a 0x131c24e4937894e 0x24ee25d85729273)) (q (w 0x129249ec37d1265 0x1c1ab893f834a 0x11f4125824f127a 0x13d41a283e90a62) (w 0x11f42a986b7125a 0x15242c845539252 0x247e2fc891e9253 0x247249ec5390b11)))) (q (q (q (w 0x11cc248491d8a9a 0x250e2f183369283 0x12e24a2c4730a5d 0x6c624884970362) (w 0xcdc253891f0bc5 0xffc1d383bf0a1a 0x1b0434886b5069a 0x1afc1bf84c90a2a)) (q (w 0x1aec2a986b7068a 0x181c23d81b0923f 0xcdc2f185f90c02 0xd3448f840f0812) (w 0x1ad435f86b90d76 0x132428a86c10d22 0x157c280837f0d86 0x22b435b8345125a))) (q (q (w 0x178e35e892d0aa6 0xd3424884a70a19 0x11cc2a9890f0d72 0x1aec2f1854b0a5e) (w 0x1b1a2f1c6bf0d86 0xdf2487c3ab115a 0x247e26c84d700ca 0x110c22485910d99)) (q (w 0x1ae448786be925b 0x135a2f1c5530bc6 0xb5a487c47306e2 0x143a4a3c12305e6) (w 0x129c2b44949894e 0x1b2c35b89351062 0x253623e88f29297 0x12ec28645e38bc6))))) (q (q (q (q (w 0x25461498314929f 0x254e1448031050d 0x15da4aac2c90d61 0xcc42404957855a) (w 0xf5619783d48903 0xd5a1aac32b06a9 0xcb41be43578656 0xf4e19783d286fb)) (q (w 0x233a3ddc3050f75 0x5fc0e548cf8656 0x12d624384b48397 0xdea2a2c48b0a89) (w 0x121c25b437b864a 0x12e624384b8896f 0x150a2a3c48b0a8d 0x60412245438916))) (q (q (w 0x65e0be8196848b 0x13b2278c48909e1 0xc9c1e744ed8912 0xf2e19383ca879f) (w 0x7221e6c3270799 0x5f40cd41c982fe 0x6660be81988337 0xd421a9c32306a5)) (q (w 0x60c23c43518646 0x11de0c1847688f3 0x22ea23dc18308f5 0x22443b748bb8112) (w 0x90e0c082429123 0x6f218bc3171029 0xc9446c41bd82fe 0x236619388e8902b)))) (q (q (q (w 0x122d1c5a30009 0x167c00245a58b4a 0x162d080048b3f 0x6122d0c5b70309) (w 0x16ec0c245b78b72 0x16ee2de81848b73 0xcda0c2c5bf0309 0x18742fd43378bbe)) (q (w 0x16fe30e85e68b7b 0x170a2d5c61d0b55 0x18742e345c38c3a 0x167e30f859e8b8f) (w 0xcda2dbc61f0b6d 0x186c2fe43378c3e 0x1630d80048bbf 0x17822dcc61b0b71))) (q (q (w 0x184c2ff45e18c36 0x16ee30985ba8bcf 0x16d22d7c5f90b5d 0x17e42f845b58bf2) (w 0x17d62fc85f48be3 0x250a2d1c5f90b45 0x176c2d445f98bf2 0x16ce2ed85b28b53)) (q (w 0x17322e2c5db0b89 0x176c2ec45cd8bb6 0x16962ed85a48bb3 0x11da23cc32908f1) (w 0xca423d44778652 0x11e6242847888f7 0x11ea23bc48508ed 0xcc423f447b890a)))))) (q (q (q (q (q (w 0x17ee19880128bb7 0x4a2fec7370025 0x1cfc00945ff8e86 0x186e33c80128c27) (w 0x4a30ec7470025 0x18bc009461f8e76 0x105420585f88c5f 0x1cfe05c83d48cf3)) (q (w 0xc42474c1171245 0xdd421c492385c2 0x25661af87c49287 0x256e25684af0f89) (w 0x22f24aec06103ad 0xb6a45ec0090166 0x168c2e8495f83ae 0x258602488d88ba3))) (q (q (w 0x14da1f9c3e707e5 0x14324b1c53107d2 0x48c16b496589fa 0x25a617585a692cf) (w 0x25ae174844f0b15 0x25b61a783490bb9 0x25be07580e90bf5 0x2512258c4b10f89)) (q (w 0x11cc2664971877a 0x24de239893692e7 0x180a4bac0b307a9 0x169a4bbc4790b4a) (w 0xef42994979836a 0x25f6004812a92f7 0x14324bfc1110881 0x3a414448dd91ba)))) (q (q (q (w 0x1264143498184ae 0x82c18949838aea 0x261e25d8513130b 0xc724c4c2f50b2d) (w 0x210c2c5498b851e 0x263e1748588931b 0x1624474851b0879 0x31e063813e9323)) (q (w 0x10024c9c28f0635 0xb4009499581aa 0x1f3e11c87ce932f 0x20524ccc2990ad9) (w 0x17e4303499b8692 0x13b42fc860e933b 0x268630284b4933f 0xf1449349a38b6e))) (q (q (w 0x263e227898e934b 0x269e27584e90f89 0xa3c4d4c5390aed 0x113c08b89909357) (w 0x26b61a684909323 0x165a45ec0b91179 0x8e416b49af84d6 0x26ce1c684d69363)) (q (w 0xb1c1ff811912d9 0x258c2978239077a 0x13341a281c708e6 0x13e435882dd09a2) (w 0x24b4233859509be 0x1adc221844707c2 0x14e434886b50d82 0x784278446786ea))))) (q (q (q (q (w 0x1834358c4d3099a 0xe8c29785e108e6 0x10e41de83bf074e 0x1ad4360837508ce) (w 0x119e29c85010d9a 0x11c2496c4df12e5 0x23fc2cb496d82ba 0x27c2d248ff8886)) (q (w 0xdd42688441009e 0x26d61cc843892e7 0x6dc25a49b787fe 0x11d428b856d0ad2) (w 0x1784302860d0d62 0xdd44a183c3066e 0x26e61e289b68d63 0x26ee22e845f0689))) (q (q (w 0xdc421c49bd8b2e 0x169c30849bf89ae 0x250c1e286ba9383 0x19bc18185929387) (w 0x1acc2b4815d0a72 0x1444286822d094e 0x1b3423883ad0c4a 0x232e1f688ca8c4b)) (q (w 0x25161ba89450999 0x1ac61d383a30d61 0x6124e2c1630621 0x183427649c7835a) (w 0x1b3427986248c1b 0x2726253885a8c4b 0x189429d85690b0a 0x6dc27381848c4b)))) (q (q (q (w 0x234c2fc85690b0a 0x250c35883c30a76 0xe9c1d186250d8a 0x1a4435a86c11062) (w 0xf0e1d586c70d96 0xc7a312c26105ad 0x11a41e146b1845a 0x13cc4b986c48d97)) (q (w 0x222c34886b509be 0xffc1a783490bca 0x1b0435d83c50802 0x111422384430d6a) (w 0x1b1c1e184490d9a 0xf321e1c6cb0756 0x1b2e46a88f1014e 0xe824b9c22d0a25))) (q (q (w 0x20542cd843f0092 0x11ec2018497003a 0xe8c2fc87fb0c02 0xd344db83bf078e) (w 0x25344e6c6c31397 0x1b04264855306b2 0xf0c36486910d6a 0x20c435d89b7077a)) (q (w 0x100c00b83a0939f 0xe8c46c89d1869e 0x10fc268804f074e 0x137c4e786c506ea) (w 0x1aec4db86910d82 0x11f436149cf9062 0xcfc1ac891f1396 0x1b0435b84c90bc6)))))))) (q (q (q (q (q (q (q (w 0xef436486910d6a 0xd3423c49cb936e 0x13c4e9c3a109a6 0x18044e8859b0092) (w 0xe9c1d185f90ff6 0x272c3628375087e 0x26dc1e383bf139e 0x1a4435a86c10d76)) (q (w 0x135a418c8310786 0x11a441849cb88fa 0xd64233894a939f 0x11cc23c86010bf2) (w 0x13cc3628375099a 0x111c35a86c109be 0x1b2422486cd088a 0x1aec1d586c70d86))) (q (q (w 0xf0e1e18831139e 0x110c1e183030b2d 0x1124366844b0cde 0x134436243c39062) (w 0x2552233c4df09e6 0x119c2cb88ff05ba 0xe841d388d90096 0xffc218843313a2)) (q (w 0xeac36383c3069a 0x110c34886c10d76 0x20c422486cd088e 0x154429843c3939e) (w 0x100c05183ce8863 0xe9c2fc43cf87fe 0x119e0bc831e8867 0x116e2f085f708b5)))) (q (q (q (w 0x21a22fbc3bd0a5d 0x8b419048318602 0x23fe1c8809490d3 0x1af24a5c5a70c11) (w 0x8e413e43c38786 0x273e29c853092ab 0xd9e2528367093d 0x100a4eac2f505b1)) (q (w 0xe3448f49d7873a 0xb624ecc47d1396 0x24324edc2db04ba 0xdac3ee49dd8fba) (w 0x2786127853093bf 0x74c092c12505b1 0x2796282856a93c7 0xffa4f3c2e30625))) (q (q (w 0x15942c449e9877a 0x27ae2de84788acb 0x1afa4f6c4ff09ad 0xd3c40a43c38786) (w 0x247c25e848093df 0xa1a48fc4f30fba 0x11cc4e749f184aa 0x15b443f8310939f)) (q (w 0x27d62d3861893e7 0x24344fbc4f3129d 0xab418d49f98786 0x27f601a81a493f7) (w 0x12724ffc4f90b21 0xa2a4fec49f13fa 0x68c500c28d04b6 0x101c2bb4a0381d6))))) (q (q (q (q (w 0xc44238828f140b 0x12741b28934940f 0x10ac21483449413 0x283615b83209417) (w 0x15d2507c2e30621 0x284e2ab8a118552 0x155c50ac2f90b29 0x16842e381c8942f)) (q (w 0x286e129828c9433 0x147c29c893b1219 0x18041e2848d08ee 0x1ad436083730bf2) (w 0x287e2538494943b 0x205429c801d0ae6 0x101426f809f0b0a 0x1b0c240834d09ae))) (q (q (w 0x23541b8843d143a 0xf144dc840f0812 0x1b241e186910d82 0x1af436684490992) (w 0xaa42bb4a1d8d7e 0xbdc12382d69443 0x287650e86ba9447 0x289650e89f90d7d)) (q (w 0xf141a6846907fd 0x1b2435e86bf0d76 0x1f72513ca250d86 0xeac24a86c7094e) (w 0x102404f8815003a 0x10f421c8405081e 0x1b041e2834d1372 0x1aec36486bd0d22)))) (q (q (q (w 0x287451286c3144e 0x11cc26c4a1d8d7e 0x289e25d890c944b 0x112436289c30d91) (w 0x287435f86cd0d7a 0x289e51383c29387 0xd3435d4a298d7e 0x28a436184750922)) (q (w 0x129c50e86c50d92 0x270c2ab8572943b 0x1aea4e1ca1d0786 0x270c20386c91372) (w 0xa2a4dcc6bd0892 0x27e43664a1d8932 0x28244e149b99372 0x26e435b8483144e))) (q (q (w 0x27e601988ce9373 0x334513c111029d 0x28b606b88149457 0x1aea4dcc9b90d7d) (w 0x101c4dc86c3134a 0x26e64e186c90d7a 0x270e35b847d1411 0x24a2510c54d1441)) (q (w 0x1adc25f855313b2 0x1654181866e8aa7 0xb5a337c4430896 0xe8c4b04a2f84aa) (w 0x274447883a1074e 0x1b0c362834d06ea 0x1b041b584bb0bc6 0x1b1c4dc83c30d22)))))) (q (q (q (q (q (w 0x1aec4db83bd0756 0x258620386bf0892 0x178c4e183591399 0x1a4435a86c10992) (w 0x26dc1de89b90a2a 0x274a4e1c4070d7e 0x17e402780490c02 0x23c41d383a311b2)) (q (w 0x270c362837513a2 0x1aec4db83bf12c2 0x1a4435a86c10892 0x101c35f89b90a2a) (w 0xd344f4852e92c3 0x14ca4dbc6c308fe 0x1af24e1c54d049e 0x249a4b0c6cd12c2))) (q (q (w 0x154c2f186c3077a 0x277435d840706d6 0x26e44b083c30d7e 0x1b1c42d89448aa7) (w 0x1afc4a183ab077a 0x26e44b083c30a92 0x19bc51485530d8a 0x25841e185490d7e)) (q (w 0x1adc35d89b71372 0x25841e18549080e 0x154e35e85531372 0x26fa337c3990921) (w 0x149e2f183bd0a4e 0x178e4dc854d0785 0x103c20483730bf1 0x18041de83ff0872)))) (q (q (q (w 0x1454264847b0a5e 0x642ee485b88e6 0xf1c1d383a30092 0x250c47883a1077e) (w 0x25161a6844906ea 0x137c48684c10a4d 0x1b1442d85390b0a 0xd342488495128a)) (q (w 0x1b042538a290d86 0xf0c4dc86910d6a 0xf0a293c6bf0892 0x149c2f185530ae6) (w 0x178e11c827a8a4f 0x1af436685270d75 0x11fc2fb89428a4f 0x1b1c25d86b70d8a))) (q (q (w 0x154c2a4857311ee 0x17de1e185271372 0x13cc348c2630b25 0x1adc2fb86bc8d6f) (w 0x15242bb88f70d8e 0xf0c4dc85530a4e 0x1ade13185948bef 0x15242bb85f70886)) (q (w 0xf0c4dc85530a4e 0x14bc39f85308787 0x168a2a9c4730a4f 0x35c13e45f7813e) (w 0x1b0617489908d7b 0x15da361c2eb109d 0x12ec0d446c58ab2 0x1b3620989948d8f))))) (q (q (q (q (w 0x1cfe2bc82af13f9 0x10041ff801f06a5 0xcde19b85e886a7 0x169a2f4c34108c5) (w 0x124a10ec21d0442 0x150a110c4af031a 0x22aa42dc5f90c2e 0xa3c13d48f7871a)) (q (w 0x25164fa8542921b 0xd124b0c3e5085d 0x232e27989df1196 0x264619f83430859) (w 0x1cfa4cac36b0859 0x8e4292473f8976 0x26e61478898936f 0x134a1e1c3c30d71))) (q (q (w 0x11e426949bf838e 0x15bc2838314939b 0x274e1e284008a0f 0x13324eec3c507fd) (w 0x15da4e4c4911392 0x155c2ca49df8aae 0x27d6159857493d3 0x164a514c5510b29)) (q (w 0x15c42864a318aa2 0xc6a519c4f90b22 0x11642c44a358416 0x28e61d885e4946f) (w 0x24e251dc1170879 0x2cc0094a3d88fa 0x68423f4a3f8062 0x1b5a23fc1cf040e)))) (q (q (q (w 0xeac36b4a41875a 0x291608f87f09487 0x1b72523c1b903e9 0xeac36e4a49875a) (w 0xeac3724a4b8dca 0x293e1d68626949b 0x189a528c29f0dd1 0x73c16d4a539482)) (q (w 0x295e23e84dc94ab 0x1b9252cc1b90409 0x4845224a5b9486 0x29760e982da948b) (w 0x168252fc29f0621 0x13c2530c20d0422 0x112c4b64a63870e 0x834108818494cb))) (q (q (w 0x29a612e82da94cf 0x169a535c53b0a3d 0x112c21e4a6d853a 0xfbc1f2852e94df) (w 0x29ce042820694e3 0x29c253ac1cf05b1 0x14ec2b44a7788fa 0x29ee1f283d494f3)) (q (w 0x82253ec25d0b29 0xf944ba4a7f83b2 0x2a0e12782d49503 0x137426c838f06f9) (w 0x2a1e158831c950b 0x96416b4a8985fa 0x2a3617e831c9517 0xd12471c8e30129))))))) (q (q (q (q (q (q (w 0x11f453b8a0906d6 0x93c2a6853094ef 0x2a460b98320951f 0x2a4e16c80b505a9) (w 0x144241dc1171075 0x61c1044a958452 0x2a6611e8520952f 0x1d4254dc4c31165)) (q (w 0x2a760438637075e 0x29fa54fc0b10025 0x18da550c20900c2 0x77c4274aa3875e) (w 0x2a9e0e689da954b 0xa2a554c4bb10c1 0x58c32d4aab833e 0x2abe0e181f2955b))) (q (q (w 0x2ac617081590625 0x134a559c3eb0211 0xb6c3794ab588e6 0x128a55bc239047a) (w 0x6442fe4ab986d6 0x2af61c984629577 0x148a55fc5950b26 0x6e445c4ac1847a)) (q (w 0x14e420385729173 0x2b1611e827a9587 0x213a563c21712a1 0xb12564c329090a) (w 0x26ac2c44acb83d6 0xb401784a49357 0x2b3e2538508959b 0x2b46003800d01d9)))) (q (q (q (w 0x2a7a569c89309a1 0x2b56145828701d6 0x1e2a56bc1910f09 0x14ec42a4ad98a66) (w 0x37c07187e690ab 0x2b7623a852095b7 0x241453885490a4d 0x137256fc5490a62)) (q (w 0x149a1c7c4d9071e 0xeac3864ae194e2 0x1c4a572c71315c7 0x6440fb4ae78756) (w 0x2bae1d5871a95d3 0x1b72576c9070e21 0xbb43404ad795ae 0x2b96572871a95df))) (q (q (w 0x1b5a578c3ab0ec5 0x24142984a4b9496 0x24fa570cae1120b 0xdf4579c00706ae) (w 0x2bde1d5874c95eb 0x172257cc2e30589 0x1b920e4c1c90b46 0xeac30945c98a22)) (q (w 0x80c02d899695f7 0x52c102405b840a 0x2bf61d68628932f 0x2a4c02d4aff8de6) (w 0x99c2984b0185b2 0x2c1604587ea9607 0x1c42166c2cd0a61 0xeb43864b0786ea))))) (q (q (q (q (w 0x22c0094b098e26 0x2245824b0b8112 0x2c26584862a960b 0x10443894b0d82de) (w 0xeb43154b0f8e1e 0x2c4e1b383569623 0x1c3a58ac4a5005e 0x127a58bc717069a)) (q (w 0x2c443864b1988fa 0x1c3c1a6870c9637 0x96c13182d4963b 0x2c8605b8532963f) (w 0xb5a591c3470949 0x2c9612d82630286 0x14cc593c3e707a9 0x1bca595c5951653))) (q (q (w 0x2cb631486f9075a 0x1be2597c3ad0eb5 0x1ae257ec16f15fa 0xeb443b46b99202) (w 0x1124225868e90ef 0x18bc1d688289203 0x4a409387ec9663 0xeac33d4b338df2)) (q (w 0x1dea59bc689166b 0x2cee3a78b398756 0x2cf63bf84230cb5 0x2cfe37c844b0ce5) (w 0x143a5a0c44b0ce1 0x180c23c4b4389e6 0x18ba5a3c5a7168b 0x18be04580870112)))) (q (q (q (w 0x18fa571cae30e35 0xeb431a4b498756 0x195a5a6c74f1697 0xeb43214b4f8756) (w 0x11643c04b518eba 0x1d3a5a9c9010cfe 0x22743ad4b55875a 0x2d5e2a48592913b)) (q (w 0xac45acc2f10639 0xddc1b988d896b7 0x2d661598b5896bb 0x195a27dc39309f5) (w 0x96c16b4b5f875a 0x4a45534b61863a 0x49c06f814e954f 0x48c1798b6096c7))) (q (q (w 0x4fc1ca806e85e7 0x73c5424b618276 0x2d9e0e784dc96cb 0x1e224bdc53912f5) (w 0x2da63a88aa39546 0x1d345b5c3ad0c65 0x21dc5a4863096db 0x89c5b7cb691693)) (q (w 0x2d4c4194b718452 0x2a2e5908a8a9067 0x2c862c984fb0b29 0x2dce56681a1040d) (w 0x2a7c0158031040d 0x15dc1b584c28057 0x18416b4b758aea 0x2dde130826b11de)))))) (q (q (q (q (q (w 0x2de6103805d03b1 0x85c5bdc4a90a11 0x2dfe294848096fb 0x22025c0c2f50635) (w 0x143a4d7c4f3135e 0xbe42c94b838976 0x25744254b858aae 0x2e262798592970f)) (q (w 0x16525c5c375087d 0x70c2674b8d8606 0x2e4620c8998971f 0x2e4e27a84bd0689) (w 0x25425cac4430b2d 0x11d424b495182c6 0x2e6608b843e972f 0x19725cdc2ad0af1))) (q (q (w 0x1e325cec4110832 0x2e7e5ce86690826 0x2e863b184230cb1 0x1d325d1cb9f0ede) (w 0xa1a5d2c6570826 0x104c3314ba784c2 0x104c3c54ba98f0e 0xeac3324bab8cce)) (q (w 0x2da42098ba5175b 0x2ebe130828896d3 0x1741014bb1828a 0x1f6e0e887da80bb) (w 0x1ba02ec05d040d 0x5042cb8055072e 0x93416b4bb3827e 0x15e45d14bb5824e)))) (q (q (q (w 0x91c1444bb7880e 0x2eee23484389773 0xb5c16c81cd153d 0x15b41848588953f) (w 0x165a5dec449120e 0x1640384bbf89ee 0x2f062ac834480b3 0xd125e1c0c5021d)) (q (w 0xad45e14bc58ab6 0x38c3f84bc79416 0xd0c2174bc981be 0xcc42414bcb867e) (w 0x28fe1978a3e8907 0x2e820bbc1771511 0xcb447b4a89973a 0x2e760728bc891ef))) (q (q (w 0x216a564c1831591 0x5fc0e4485b8916 0x2e860ae89188393 0x247a4d3c489134d) (w 0x121c4ad491f8672 0x1364032837c92b7 0x9645454bc989ae 0x247e19f891e84b3)) (q (w 0x11fa52fc16314bd 0xb84189447f8016 0x2f360ce8a009517 0x20525e7c22b0a25) (w 0x13cc3724bd1877e 0x11f447c835697a7 0x11d424948f98f82 0x25f6003897c97ab))))) (q (q (q (q (w 0x126e01a849b0355 0xa945ebc2ff0635 0x1d7c1d6864497b3 0x2f761d6867a97b7) (w 0x2de41014bdf8c46 0x2f86152831a96f3 0x125227ec33f09f9 0x3a41244be3869a)) (q (w 0x2f9e301847a97cb 0x13125f4c25d0511 0x67c5ba44c589fa 0x2fae05b853689fb) (w 0x2c1407482570519 0x13f627e828a97db 0x16a5f7c1570ce9 0x2b9c38d405b80c2))) (q (q (w 0x127c1b384c695cf 0x2fce0438b6e97e3 0x53a5fac3ad0eb9 0x2fde044820500c2) (w 0x7525fcc3f30a4d 0x2ff626b8bfb80ca 0x2fec4e54bff89b2 0x252c25b49cb9016)) (q (w 0x2fee152831c9297 0x4a600c16d1519 0x15d2601cad5033a 0x2ebc2ba4c0584d6) (w 0x13641c784fe980f 0x2c4e58984a49813 0x302e3b989d30ec5 0xdd42204c0d8f16)))) (q (q (q (w 0x1db429d8770981f 0x304e1ba84d29823 0x2596286839712c9 0x30c05d83e50215) (w 0x42e1b780448187 0xb5a057c0af05ad 0x13cc4c44c1592ba 0x305e12a8b029313)) (q (w 0x1eba60cc3c50a3d 0x286260dc7b30a76 0x14e0bf805303be 0xfa61f583e904dd) (w 0x27b250cc1cf1601 0xcee198832d0676 0x8224f6c22b0409 0x95416a4c1d810a))) (q (q (w 0x3086019828a983f 0x9544f880310511 0x308e29c859293e3 0x15da612c3a50bc9) (w 0x144a613c55507da 0x67c14344c5898a 0x25ee4bd85889853 0x35413f4c2b887a)) (q (w 0x8f413e4c2d8532 0x30c617c82d6985f 0xc6c2c9850b0ae9 0x30d625d89fc9867) (w 0x30ce17f85571865 0x1bd261bc5490ae9 0x30e637e86f7134a 0x1dca4cec99d0971))))))))) (q (q (q (q (q (q (q (q (w 0x30ca61dc75106ea 0x6445624c338566 0x30fe17a8592987b 0x11c2620c1910929) (w 0x1e2c3338c438846 0x1fb422587e6988b 0x55c3104c478c36 0x1540374c4982b6)) (q (w 0x812037c141027e 0x1c0168c4b83b2 0x313e17f831c989b 0x2a922eec3850bb9) (w 0x12e0fb81f30096 0x822552c173063d 0x93c2184c518116 0x315610b831298a7))) (q (q (w 0x27c62bc23b0501 0xe5e1cb84fe98b3 0x316e24581af0309 0x1e2a62ec8951375) (w 0x4a62fc78f0aa2 0xc41358b77015e 0x98413382870512 0x318e2a6878a98c3)) (q (w 0xc742b6829f0e25 0x3940a2865d1746 0xa2413585390f1a 0x4fa632c26704c2) (w 0x1a041a2813b072a 0x30345db898f097e 0x3940a281490ee6 0x155c2a685590f1e)))) (q (q (q (w 0x33463086f918ca 0x14e43988289124a 0x99c136826b04c2 0x110c09f8832872b) (w 0x263e3c782e30b12 0x155c3c587f9185d 0xc74389898f0aa2 0x9ac29c81450292)) (q (w 0xe5436e826704da 0x1fe413e498f819a 0x54418e4c658dba 0x1be40a482d698cf) (w 0x263e1358261131e 0x4fc09d806d08c1 0xf1c05e80a898d3 0x63c0c285a30476))) (q (q (w 0x7dc0e081bb0312 0x1dc06a811703ea 0x18dc32e86810df2 0x1d8c3a8877305ae) (w 0x50c0b981711802 0x98435087830e5e 0xc741ca86dd0d7e 0x9ac133831b0416)) (q (w 0x2f611e8c628153 0x15b42b583630969 0x1824472878d0ff2 0x6442d387890f0a) (w 0x82c0d6820d042e 0x1a843c181f503f2 0x2a438986bf0a72 0x1fe2635c3950dba))))) (q (q (q (q (w 0x1b7413f8281017a 0x31942908c62817b 0x168c301823b08ee 0x70c0dd81850b4e) (w 0x1a843c1872f0382 0x6440c781890a72 0x2be2631c6dd017a 0x15343c7878b047a)) (q (w 0x1f5c62f4c658aae 0x7bc63287f9185e 0x1afc05e8c6318d6 0x2a438983950dba) (w 0x5440848ba2817b 0x101c13f81ef062a 0x1e343fc8c6b0ada 0x1afc133826d0a72))) (q (q (w 0x1c4c4c783950dba 0x1be447781b90152 0x7bc4204c5f817a 0x13ac284484184fe) (w 0x180c3c484a70b4e 0x11cc23b8c35093e 0x64413987850a42 0x1a843c181f3030e)) (q (w 0x13b2275c6dd0d7e 0x16242c386110716 0x83410b83070b4e 0x31ac420829109d6) (w 0x155c2a6878f0f16 0x6e40eb84c918be 0x1be45bb88ef05ae 0x14e43508783017a)))) (q (q (q (w 0x1b7435f826b04c2 0x2f60548713072a 0x15e44a784f51415 0x5a446d86808717) (w 0x101c5d1810902a2 0x1e343fc878f0ada 0x9b429c854d0aa2 0x2a4389898f04ce)) (q (w 0x1dc31b40a9872a 0x2ccc63581050076 0x23bc16b81b90286 0x1974291823d0df2) (w 0x1d8c3a880d5078a 0x2f43b980a90f16 0x1afc1ca86dd131e 0x9b413582610a72))) (q (q (w 0x2ac434040a984ce 0x5c40b48713017b 0x13ae1e28ac0872b 0x123e2b5848f1589) (w 0x2812276c7dd0ab9 0x89c18f455d8a72 0xcc419788f28fbb 0x263e04389ec9083)) (q (w 0x17e2502c0e3029d 0x11b44524ac188a2 0x17925bbc2e313ce 0x2b0262fc45508a2) (w 0xe1c2c24ac188aa 0x2d1e29d8b4698c7 0x66a632c3610ad1 0x66e0f981f50032)))))) (q (q (q (q (q (w 0x14241d881e109dd 0x1f2c16f8a6c89df 0x169a536c2170626 0x30442b54c6b852e) (w 0x252e175894a98db 0x31be2d085c30335 0x11c40cd83e10f85 0x17942d0841b0b86)) (q (w 0xc4c0e18a6d05be 0x2a620cdc7cb053a 0x1d323e1c76d1822 0x170c0cc4a6d95e2) (w 0x74410241998b42 0x28e254cc05f0b87 0x204416421d843a 0x15962b28470905b))) (q (q (w 0xc441d385a718be 0x15962b283109473 0x1f920cec19d0fc9 0x12ec2ba4af1824e) (w 0x31ce27a851098e3 0x133a306c5b90c19 0x82c3eb4c759086 0x129c4224c778a26)) (q (w 0x81401681aa908b 0x137c4a74c798406 0x31f61d5876a98f7 0x28fa4c3c9870ed5) (w 0x176c103814f0fb6 0x18cc2988533010e 0x594088853909be 0x30ac2c4858b02a2)))) (q (q (q (w 0x1d8c10584490622 0x1c3c17187d70ec2 0x19bc46a4a3f8dea 0x15d423983bd094e) (w 0x162429c85310a66 0x1d843a687630892 0x1d9c51f828f0fe6 0x19be37a870f05c6)) (q (w 0x53a4c3c3ab130d 0xf5251fc0df023e 0x235263fc53712c6 0xdd44bdc44912f6) (w 0x28fc63f847d0ed2 0x3206319867d010e 0x58c0b2815d0cb2 0x1d34171831102a2))) (q (q (w 0x261a641c7610ec6 0x574640498785c6 0x19644c3815102ca 0x1d8c64187f30526) (w 0x1b6433787610e9a 0x19be37a870f05c6 0x812640c3ad0ec5 0x2be44f381b90416)) (q (w 0x1d8c0438b6a9907 0x8f43878c830e9a 0x2dae37a86d90eda 0x53c10480e30355) (w 0x59432c8633010e 0x1d8c08881b902c6 0x8f417182c715f2 0x2dac0a886f50db2))))) (q (q (q (q (w 0xa025b5c76d0e1e 0x53c10480cd030e 0x59431980871907 0x21ac3b7898702a2) (w 0x1d8c08881b90892 0xb1c57c874d0ec2 0x19bc3b6823d16d6 0x1bd438782e30db2)) (q (w 0x8a411388488cdf 0xd7c1f1885a9093 0x162c0998589070e 0x1d8a1f1c45908e2) (w 0xee43b148499092 0x261e424866e90b7 0x24ba4b0c36b12c1 0x113c3b0492f8a9a))) (q (q (w 0x2db65b6876296d7 0x321e4608c8582e6 0x321a644cba308e1 0x144a337c66f130e) (w 0xf742124987897a 0x1124483858906be 0xa440c285f50ec2 0x2be40ee8311052a)) (q (w 0x8e434e876513ce 0x1c3c36c80ef05c6 0x196414989c4884b 0x1c3c17186d9084a) (w 0x109637a866f0ec6 0x2be408881b91905 0x20422fac2e3058e 0x21c2fa4c838756)))) (q (q (q (w 0x1b6437a81650c66 0x544387866f0472 0x119a212c763084a 0x96c18e4467844e) (w 0x320664086328beb 0x321e12e825b100d 0x17d2642cc850849 0x10943378c8504ba)) (q (w 0x17d629c8850884b 0x2172337c36f0a25 0x9a40848105004e 0xafc13e485184c6) (w 0x32160da856a90bb 0x28ea645c3031451 0xf642a34c8d8896 0x740d6819887b3))) (q (q (w 0xb7c11e85cf185e 0x6b603982048333 0x1fcc43a848f0331 0x1c3c34e87650ede) (w 0x1b643b6823d0a42 0x323e13085948333 0x1fcc5c6c5491719 0x1c3c21287710622)) (q (w 0x1bd436c823d0eda 0xa0400f83a09923 0x1d34039818706ea 0x166c0e582050406) (w 0x6e40ee85a10b8e 0x46418882c50522 0x261418982c70236 0x1a743b287270ec2))))))) (q (q (q (q (q (q (w 0x1c3c0f486d90dea 0x5943b141cb9922 0x171e08882c683bb 0x1d8a648c0c5027e) (w 0x3244649c65902c6 0x322c3b68303047a 0x3340a74c9182a2 0x1c3c64881ca992b)) (q (w 0x1bd436c84250ee2 0x32462d3890a8397 0x107c20d856b036a 0x1dbc3f988750ada) (w 0x1a743b28727171a 0x1bd438782df0db2 0xb742ca85390ec6 0x10943b8874d0396))) (q (q (w 0x2e342ab8198971b 0x1dc40f485950a72 0x1bd40e582dd084a 0x2e3610583148333) (w 0x41264bc11b0595 0x16540a4809104ce 0x324c062813f0282 0x324e0ee863302a2)) (q (w 0x154464ccac50ed9 0x1b642ca8207030e 0x324c37a84250ee2 0x7741848633010e) (w 0x1dc40e582dd0332 0x19f20ccc70f084a 0x1bd40cc81cb9516 0x1d8a649c20b0e1e)))) (q (q (q (w 0x1c3c6498c9b82ba 0x1652649c1990cfa 0x1fcc1884c9d8a92 0x327e387815d05c2) (w 0x31341318c710355 0x31362a4888116f2 0x3134650c88d0ed9 0x10943b886d9193e)) (q (w 0x2334649867d05c2 0x1c3c3b186f50332 0x313464e8ca0989b 0x1d8c1d5876b193e) (w 0x19f4170874d119a 0x1dc436c86f50332 0x31f20ccc70f084a 0x31361d686330456))) (q (q (w 0xb0c2684c938ec6 0x61c1ba85cf087e 0x137c2798b790ed2 0x324c63e86f50a22) (w 0x1b643b787630886 0x66438784250ee2 0x15ca649c7610e9a 0x130441785110b1a)) (q (w 0x1ca44dd8c7d193f 0xe240f289589943 0x4d4238829107be 0x57418883130266) (w 0x328433e88cd05c2 0x1d343b18c93189a 0x1c9c38781990886 0x1b6437a869d0eca))))) (q (q (q (q (w 0x1652099c4250ee2 0x2a94640413584ce 0x21243a682ff0333 0x4ce21287710266) (w 0x7963b588110a25 0x218a1c4c21713cd 0xf7e4058ae109be 0x11ea212c4491319)) (q (w 0x7c0fc84970386 0x16f42d580dd002e 0x9fc562823b14c2 0x1d82424c19104f6) (w 0x82c3b182e3084a 0x85c3b587710fae 0x1c3c3f987710fae 0x218e37a81330d76))) (q (q (w 0x124c48383630971 0x157c28a847b0ec2 0x12541d384b892b3 0xa0462c80dd003e) (w 0x25643b6823d111a 0x169c2de85ab0c12 0x844106829314c2 0x1a743b289e70622)) (q (w 0x25660c8855f05c6 0x1d8411d8119058d 0x6ec03d85a10b36 0x7cc0fb82910382) (w 0x1a743b287270fae 0x2122626c19105c6 0x1d940b18c4d061a 0x85c4ac4c4d8d3a)))) (q (q (q (w 0x13243a68c4d13ce 0x1ec3a649598ece 0x8ec53080490b36 0x7cc57c82c903f2) (w 0x1c9c4ac87690386 0x644171869d0eca 0xd7425c49598ece 0xb1a1aec493092e)) (q (w 0x792626c23b18b2 0x279c0f2c20b042e 0x20441c54c598ee2 0xe2e24687290ed6) (w 0x7943eb828f0756 0x31640b186590e9a 0x7963b88959091a 0x2be43eb827303e5))) (q (q (w 0x11e426f8b8e98b3 0x29843b585bd1706 0x8f462c820b042e 0x7943b481c315f2) (w 0x2564246869d0eca 0x1bd43b188630ee2 0x1c3c09986bb0db2 0xf7e23e83de83cb)) (q (w 0x11f44e5850b13f9 0x2566116863290c7 0x272e14b818904f5 0x210c3b54c818b42) (w 0x2e3c4e785869927 0x328623d8492939f 0x7040c781891099 0xcc0a74ca38376)))))) (q (q (q (q (q (w 0x23341ab802f02da 0x44423e8367094a 0xb74273858a805f 0x5b42cd831f0b42) (w 0x2334224811b0232 0x1a743b287270ec2 0x82c3b1802f0ed2 0xc7c0b6867c994b)) (q (w 0x329416482dd05d2 0x6440c781890ece 0x7d40fc820b030e 0x19f45d18918994b) (w 0x1d8c0a8816d02e2 0x8e41cd897a994f 0xafc6404ca9858a 0x4642cd8ca905ce))) (q (q (w 0x1243a6876100f6 0x1d8c34e87650e4e 0x23c4026884c9903 0x7cc3b0818f0312) (w 0xb74173831f0416 0x329464082cb0592 0x1d8c34e87650e4e 0x17bc1e684389903)) (q (w 0x150426d85a106e2 0x4642c5858909be 0xb044e587610892 0x145434e87650586) (w 0x1da40dd81b90ec6 0x112461543cd8386 0xb1c11c8761194b 0x218c6044ca98ec6)))) (q (q (q (w 0x7dc0c8876708fa 0x32a416e831f0416 0x6e43b881e50db2 0x1aec37a81c30ed2) (w 0x8e46524ca98266 0x243418e4ca5858e 0x1d8465282dd057a 0xf34486cca903e2)) (q (w 0x1aec36c8ca71902 0x1d8c0f286f50266 0x28da1e6c76f0ee2 0x1d8c0b6867d05d2) (w 0x9f40c780dc946f 0x82c14785ab03e6 0xb9c18f831d0b42 0x1d82640c2c505ba))) (q (q (w 0x32a64358ca58892 0x1d940538c810582 0x8f43b189cb0d3a 0x16f424784769903) (w 0xb7418e85a1051e 0xb2c44681c30376 0x148c4e5886d1902 0x304411e8a370f86)) (q (w 0x1d943b783cd0eda 0x4cc35d86d90d3a 0x1dc43b181e50dea 0x123e0b688cc879b) (w 0xbf43e1c2b30639 0x32062478a37919a 0xba433e816d0f85 0x32b61648cab85ba))))) (q (q (q (q (w 0x5b433e82e907c5 0x32b4486872702a2 0x1d8c37a86d91902 0x14541e6855f0ee2) (w 0x243609986bb03ca 0x267a640c4490b11 0xecc2c582c50376 0x216c2388421083a)) (q (w 0x11643b287270992 0x70c162485b8ec6 0x19f442d8658933f 0x5cc0b681710c66) (w 0x216e4cf876902a2 0x7dc14080731929 0x8f442d8a36995b 0x137c5c1485b8eda))) (q (q (w 0x8f442d82c6946f 0xf344868cab0eda 0x4cc35d86d90dea 0x8820f2c1e50ee2) (w 0x8ec42685a517ce 0x297c424830e879b 0x2436279851090b7 0xc3c10582170ed6)) (q (w 0x1dbc3f9885a97cf 0x1c3c3b1869d0eca 0x2714424485b8db2 0x11cc56f4cab861e) (w 0x15242ba84a70926 0x1daa657c6d90322 0x85c2538cb19686 0x7c0fb84950416)))) (q (q (q (w 0x6ec0c285a3002e 0xb1414087690382 0x32bc3b6823d133e 0x3134655828f0522) (w 0x1d8c34e87650e4e 0x1bd442d86d90322 0x1c3c0f281330d76 0x1da4279880a90b7)) (q (w 0x5c0fc81b90386 0x1dac0c285af01ba 0x9fc10b8211041a 0x1d946268a5f061e) (w 0x1aec36c86f50d3a 0x32643b181e50266 0x1da264cc6d90dea 0x16f423c8be709a6))) (q (q (w 0xb244268a6100a2 0xc3c10681eb058a 0x1a743b287270a2a 0x6240c781e50dea) (w 0x2f9e09986bb0db2 0xb14655c1eb061d 0x32645f3876d047a 0x4cc35d86d90dea)) (q (w 0x1c3c3b787f30ece 0x2e0c3b54c9990b6 0x7cc26f820b042e 0x11f43b481c3099e) (w 0xd12659cadf08e6 0x32cc3b34cb589f2 0x1da427b880a9967 0x19644cf81b91416)))))))) (q (q (q (q (q (q (q (w 0xa4c13982c50b82 0x1b643948be7051e 0x1aec0f287671966 0x14925f3c6f50266) (w 0x11dc1ecc52107b2 0x169c2de8cb38c32 0x32e61488cb78b42 0x6ec65c8cab04f5)) (q (w 0x1db411e899f058a 0x1bd434e876517ce 0x15f409986bb0db2 0x2b7a5f3c55f03ca) (w 0x2f9c64c4cab88fa 0x151242dc70f10b6 0x108c436891507c2 0x8442d386191092))) (q (q (w 0x173c56282bd03e6 0x23b2424c2df0322 0x1dac2d580dd0846 0x5c10b8a610616) (w 0x8ec15e81f903e6 0x1a743b285cf04fe 0x14c42fa849e97cf 0x85c3e945f588fa)) (q (w 0x133c1c1804d09e2 0x21342fa876909a6 0x18443938239057a 0x1a7416f87650b4e) (w 0xd9c4dd8c8e9933 0xb74394847d0bea 0x1bd442d82e10cfa 0x7943f9876f0e1e)))) (q (q (q (w 0xb2c02885f6991f 0x323c3b481c309a6 0x16f423c8c9904fa 0x63c0c481850b42) (w 0xb7c28a8be7030e 0x1dbc3f988490ece 0x15f43b1870f10b6 0x1b6409986bb03ca)) (q (w 0x1c9c3b2869d0dea 0x168c0e08c968bef 0x149429e80a30796 0x13425f3c5f10a42) (w 0x58c0288ac714c6 0xb2c04f80dd0b46 0x18445f384770386 0x16842d385af0b7a))) (q (q (w 0x2b144e5818f030a 0x17dc3b6823d04fa 0x1a743b287271092 0x15f409986bb0db2) (w 0x216c16f876303ca 0x1fcc3b7870f0dea 0x282c4a886588bef 0x1dac2b982171093)) (q (w 0x176c24984f3094e 0x117422f852708e6 0x1ca42a48b57193a 0x298e0c8848d0ec6) (w 0x151c3b083e10879 0x5c2d180a30a46 0x7dc30c81c10582 0xc1c0c285a703e6))))) (q (q (q (q (w 0x8f456282810522 0x1c9c0c88a630eda 0xb742be869d0eca 0x157c170867d05be) (w 0x11f45c787688147 0x137c22e852708e6 0x1d9c2a48b57193a 0xc1c5578cb894c7)) (q (w 0x2abe11e82df04f6 0x1d82647c11b0ec1 0xb2c64785a30232 0x18641ec84770386) (w 0x6142d085a70b7a 0x8f4557818f0312 0x1c9c0518a630eda 0xb742be869d0eca))) (q (q (w 0x157c170867d05be 0x1bd4387885b0bee 0x79409986bb0db2 0x53c0b986328147) (w 0x33400b83cd041e 0x44434e87650e4e 0x2f5a107c04900e6 0x83c2fbc27f051e)) (q (w 0xb240f981f90416 0x12a4658420f8322 0x7dc24a820b094e 0x2d0a42dc017003e) (w 0x6c3b581f70416 0x124c24b84a70952 0x9fc635860308f6 0x7040dd83cd10b6)))) (q (q (q (w 0x1d943938769041e 0x53a00dc1910d3a 0x1cc08880cd091e 0x7e410585f7041f) (w 0x70c1e6c2c903e6 0x6ec42d884e891f 0xb144e582810382 0x64434e87650e4e)) (q (w 0x17dc11e801a8bef 0x644626848f0ed2 0xdc422087608037 0xf340dc82c314ae) (w 0x11f411c8537077a 0x6c3b3848f0ed2 0x7dc1058bd6879b 0x123e140828f041e))) (q (q (w 0xf361e682c704f6 0x138c2cb8c5d0ed5 0x180423c8b8f09be 0xc0464785a3109a) (w 0x17d41648769119a 0x8e411d82731946 0x1ca434e87650e4e 0x63c0c387670a2a)) (q (w 0x14243b545f78312 0x127c43d84df094e 0x7ac405c47d1016 0x267c16287690372) (w 0x1d9c1e681870bee 0x123c562401b8036 0xa3c41843cd847a 0x27c33e827d091f)))))) (q (q (q (q (q (w 0x63c0c285a30226 0x272c0e081bb079a 0x1db411e888d058a 0x1a743b287270036) (w 0x4cc35d86d90dea 0x6e3b780a303ca 0x1dac17f84f31461 0x18542a243cd8952)) (q (w 0x15bc23d841b0bce 0x18ca2f3c4930ad6 0xacc65745f7954a 0x23341808aa490b7) (w 0x7dc10582190c66 0x8f44468281041e 0x64442d876d14c7 0x216e619876b0db2))) (q (q (w 0xbfc5c784df16ad 0x8e41624aaf88e6 0x79465587690386 0x2f5e09986bb0dea) (w 0x1da45eb8aaf1011 0x28c42d87671956 0x1bd409986bb03ca 0x129c4fa4bd78036)) (q (w 0x29c2d1860f09de 0x11cc29085250a72 0x1dac2be869d0e4e 0x137c567460f9866) (w 0x7ac30784d9093e 0x7045318187031e 0xb1c3b482c50372 0x2f5c3b6823d133e)))) (q (q (q (w 0x1b6437a885b0ece 0x30cc3b581330d76 0x1d8c05181e50036 0x7cc0f18c6a8037) (w 0x11ec30182bd0bce 0x7ca2f3c1910926 0x216e0f1860f8376 0x1d9426483cd0bcd)) (q (w 0x179e28a857d0d3a 0xe4c1f3817708c5 0x2e8c2ca85930a6a 0x1dbc2b5856f0a72) (w 0x172c03a82248a6b 0x12a425785b9109a 0x1c9c13f80170a6a 0x644182869d0eca))) (q (q (w 0x176c4c982390ede 0x7e40f9820b0bce 0x1dbc24682dd057a 0x1d60c8885b0ec6) (w 0x145426483cd1941 0xb2c10781f8879b 0xf343b481c3095f 0x9ec1408c6b0c06)) (q (w 0x1d943b7885b00ea 0x30da03ac1910d3a 0x11cc24984a70566 0x79437a807515be) (w 0x1b640c8801b0146 0xc7203ac1330d76 0x2b141e6c28f1122 0x16fc1a8453585ba))))) (q (q (q (q (w 0x13bc1d583b50c16 0x33c1514351892a 0x12ac2dd804b0ba6 0x6440fb801706a2) (w 0xa3c25781c3146a 0x1dac42d8ac50502 0x8f429a855f1866 0x1c9c0c880750eda)) (q (w 0x1b6437a869d0eca 0x7942be81330d76 0xb7405183050ec6 0x134220404b8036) (w 0x15ac0da884d0ec2 0x14c429b8539077a 0x1a743b2872708fa 0x9fc00b81f30472))) (q (q (w 0x4cc35d81f90db2 0x14e464240758dea 0x137c0268593109a 0x372067cb8f09a6) (w 0x180429c85af10da 0x33c23984790a62 0x9fc00b80750ed2 0x7e40f9820b1326)) (q (w 0x8e411d82bf057a 0xb7434e87650e4e 0x14d43b6876f10b6 0x28c00d804b0ece) (w 0x1b6409986bb0ec6 0x9ea03ac1e50dea 0x28c36c8075079a 0x25da03ac01b05ba)))) (q (q (q (w 0x1f4c2688b8f009a 0x2792067c1e303ce 0x164c27887d30a72 0x134c26f8383009a) (w 0x16f43088479171e 0x33c42685a10b4e 0xaf413985f50ed2 0x1d9439382390476)) (q (w 0x1d9c16e857d0d3a 0x14540c4818f030e 0x15ac28284f0809b 0x164c2d285390c22) (w 0x134c26f838300a2 0x16945a2857d171e 0x83c04f87d3019e 0x323c34e872704fa))) (q (q (w 0x239c33e405185ba 0xbba067c2dd05ca 0x166c06ec5d70226 0x196406785a10b76) (w 0x14411dc28f0532 0xb2c0178769191e 0x15f434e87650e4e 0xbe28a8767060a)) (q (w 0x70c0f5880b0ed1 0x1d9c026802f0372 0xbe0c4818f030e 0x2f9c23b85a70c05) (w 0x7d40f1804d830a 0x1a743b28727041e 0xf2a028c23d0596 0x149408b81130a7a))))))) (q (q (q (q (q (q (w 0x175c23b82ef0a42 0x31ac2dd85f10c06 0xa6432c80cf030a 0x1324028885d051e) (w 0xc142be869d0eca 0x1682028c23d0596 0x27c3e9859b03c6 0x1d943938c2f041e)) (q (w 0x1da4647823b0d3a 0x1d9439382cb00a2 0x8f4182857d0d3a 0xf3413e40518eda) (w 0x1440e181bb009a 0x624017876d047a 0x1c9c3b78075031e 0x1b6437a869d0eca))) (q (q (w 0x28c0f281330d76 0xbe025801b05ba 0x32ac4048aaf0ed1 0x1b6411c823d0eda) (w 0x2d5c27d8c9c809b 0x30cc00d82dd1956 0x1d9c01780a303ca 0x180c65940518096)) (q (w 0xee400b807c80eb 0x169c0d981f70756 0x70c0e080750b52 0x216c13d8281095e) (w 0x17da00bc69d0eca 0x83c0fa820b0432 0xb94418867c80eb 0x1f634e87650b4e)))) (q (q (q (w 0x79c2848361096d 0x37456440cf83c6 0xf6464780cf0b76 0xa3c03e86090c32) (w 0x1d94165807510ba 0xc142be86d90d3a 0x30cc3b5855f05ba 0x32da03ac767009a)) (q (w 0x62403a81c30376 0x1443b68017031e 0x1bd434e8765009a 0x1d9c00d857d0db2) (w 0x4cc35d804b0abe 0x7940178c330ed6 0x168a00bc7630146 0x175c17781150226))) (q (q (w 0x1da200dc1850b76 0x11cc43e402f933e 0x1da4279887b0b26 0x12e16581b90386) (w 0x28fc3ed819d040d 0x18cc33e84df010e 0x5440ee815d0b16 0x19643eb85650416)) (q (w 0x1d8c37a82e314be 0x18bc52c404d802e 0x77411c825715f2 0x1f5c2b2897b0416) (w 0xb8c026876906ea 0x11243a680170dea 0x1363b787610ec6 0x82c10b8c930b15))))) (q (q (q (q (w 0xa22028c2e30fae 0x20c3f240759606 0x14203ec14f11fa 0x13435d87610892) (w 0x13637a87710ec6 0x134028cca90ed9 0x1bd43b882e30ec6 0x11f4589404d8ede)) (q (w 0x18cc2e3807c8147 0x11242b2815102ca 0x39414482390ec2 0xb8c3b180171302) (w 0x196414786f50ee2 0x1443b7804d053e 0x1dc417187630ede 0x8ac288404d8dea))) (q (q (w 0x33e154801680a3 0x5c48384071441 0x456125828881bb 0x1dc43b180dd0ec1) (w 0x92c49240dd809a 0x6764a285888267 0x196415780e50229 0x1343b180dd02c6)) (q (w 0x29b43b540dd802e 0x6ce0908c02822b 0xaa0eec93d140d 0x67c555828700ba) (w 0x112417181dc8057 0x1343b887630ec2 0x53a0f2c70f0dea 0x3940438a3f0366)))) (q (q (q (w 0x162c26f84d88367 0xe2c2408af90372 0x1d8c65286f505c6 0xabc07282890472) (w 0x1bd4171802f002e 0xabc07282890472 0x9845ba402f802e 0x8660398a26841f)) (q (w 0x6cc35d83ab005d 0x196431982af0e9a 0x5740b181650cfa 0x13406e81e502a2) (w 0x1c3c00b87290ee2 0x99c348402f8ec6 0x19645d188ec809b 0x5c15380dd8ede))) (q (q (w 0xa241f3897483cb 0x8ee12585510a66 0x92c2188c290bb5 0xb9623a85248547) (w 0x7440cf848110f5 0x26bc601823b1176 0xc521a8c72917ca 0x14842538563112e)) (q (w 0x61c3b384750926 0xa241458aab0472 0xa8c3b680dd01ca 0x1dbc00b83510ed2) (w 0x1dac017870f03ca 0x101c4b6867c83cb 0x13042bb84431376 0x1ca45098557135e)))))) (q (q (q (w 0xb7418942a3802e 0x110c16e859886a3 0x15dc20384710626 0x82c50985570a16) (w 0x2de21c5c0170ed6 0x1db423a8493030e 0x176c50988f5094e 0x1ca400b802b0ece)) (q (w 0x95c1ea43cb8ed2 0x14c42e0852f14e2 0xa8c3b142578a92 0xa8c1c583ca8547) (w 0x1d8c3b581e5019e 0x246a067c02f0e1e 0x33a0f2c5951746 0x26ea067c6bb14da))) (q (q (w 0x170461b8c9d06d6 0x129401983568547 0xa3c5c6438b86ce 0x22021e5c4f30a22) (w 0x1f2c3b543cd8886 0x5a1e5c28f0796 0x2ff443d41338266 0x7a409983d98902)) (q (w 0xbc279870f0796 0x92c2184133819e 0x72a257c47d0797 0x82c44a87291376) (w 0x26bc48684f30e1e 0x4ce099802f0dea 0x1d8c0998af70ed5 0x267))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(11,12483739734),(13,168796670681530297930579542634284970106886),(21,8523269561548874842287),(23,138551351525462),(37,5132046373646564830917687264010266),(38,16980476089),(40,132506990272657),(41,30225912776728251994562600),(44,112163810410637),(45,7158129430351393734795),(46,96768768655499),(47,129207784038539),(49,129207784136843),(55,66498447197151379519078544),(58,1094498966547349654),(62,48362715070893085688995926),(81,1094503917570801798),(84,16443097184),(87,846779546229465235),(94,5755816532299695390737),(97,527418073891008798754985894024),(99,66498779238544706291056793),(103,864793388808257568),(110,9150670511638789496864),(133,128103306305670),(138,1966166),(146,846779545692643467),(153,1058451478031286304),(154,139102986404025),(187,12953297049),(194,1819509227992186914),(203,10846928735012546469894),(204,869298093987381327),(205,741812408192726993117202841955650102755032391075051618336),(206,20771621605572304211709172312961253410),(214,96768768688143),(216,891353100192596835057327996998),(217,480376352582726368486849978513),(222,264949393987743655112111964166),(228,163425616307353245215308726278),(238,75260244393928839265746976),(242,76473708774667528610521120),(263,1121528264047132851),(265,544997684566941737),(268,87970996772879),(270,2292159902540046336915621328330786),(272,544992186337779753),(285,1139544311220076727),(289,34458075451054093767082002),(290,1378164162030886930),(292,101167351906451),(299,9335174031210079256759),(300,1099011912359174291),(337,76473745663655377353769117),(358,9003105606937211265195),(370,517972787932577842),(377,106115422748829),(395,8523265060698026549423),(411,12064621030353373036610),(413,138554573152451),(424,103908211294240),(425,98531217830747915955060808),(426,15436677319),(427,13423403142),(430,108807751488354105707266086),(435,127008761258150),(445,12175328513094859710474),(446,13691871370),(452,4612194960923368480800),(453,127008760971415),(455,129207784546474),(458,5940540695257981255697),(459,138554573168781),(481,1425454),(485,139104530219191),(486,1139544862318485597),(487,102158438020457321854566470),(489,16242082003),(490,14228807826),(492,626470808782882726412142723246),(495,75264598447103406402150460),(497,2535598340523852118897176235712538),(500,959382731724619954),(505,133605831188693),(530,8892123345788408127548),(536,139104530219186),(537,122407429021691294494851138),(557,2515266406971510306941989988876316),(562,16913244316),(563,869298093920854161),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,68613440138143526198296711),(576,16242229475),(577,16242262243),(583,139101174210617),(589,128106460790951),(592,1044962122311188519),(599,1139544312159985847),(600,20106865608529699711243525526040936482),(602,13282160193960348811304),(604,13282196226605859799080),(610,76171477306280015973630128),(629,4280162589091381600311),(630,74962440810706743259365588),(632,13429788193594314162220),(638,75264635363083714307678358),(643,4464621020978478514208),(659,134156727894228),(673,1675405039932162132),(674,1675407238955417684),(675,1675407239156768852),(681,134156727779427),(686,136901546647641),(690,37783396411922745173442592),(717,14351864145614343323654),(718,106664910053514),(719,14499438098204019736582),(720,1747451633954258978),(721,14942159955973048975366),(722,15089733908562725388294),(723,1842027226129039394),(725,3186967),(729,3350811),(730,3318049),(731,1769969632091111458),(733,1805998429110075426),(734,3187043),(735,3187015),(736,1139547611231617208),(737,1058442681200525451),(738,3350823),(740,1062949579429642294),(742,3350833),(743,544971292731129894),(744,11326598117525976858630),(748,3350845),(749,15705358563),(750,2028471242602572963435951522136070),(751,3252579),(752,14647165200672710262850),(753,98410049232934),(754,15052993570294320398402),(756,121509726724252),(757,3187019),(759,3187027),(760,3318099),(764,14942313105852063088706),(765,124804368777350),(766,1035908187906162790),(767,1089951383434608754),(774,277331515939669825595971534882),(775,265738769448411174),(777,1080944184179867760),(781,702641815480746012),(782,1116972981198831736),(783,1053922586415644778),(786,134702792401050),(791,96217066496016),(823,132504641470601),(828,122408203798455938494070850),(855,73450914385104509913620614),(856,1085473625686147217),(859,139104597278905),(860,95667176087598),(862,391843957598208019),(864,563013181447299101),(865,20771215838527408162086253723348189190),(866,136903694917816),(867,9187564044322335940742),(869,836885249695074570996701364298),(870,436896998114123801),(927,75264524642109967362801817),(989,1080959577744744497),(990,16644964472),(991,1117019159009239136),(992,1094503917638443206),(993,136902151209120),(994,247613398103517356856353030178),(995,1058448728514674830),(996,103366643630123),(997,508942495779250208),(998,1080949679992873053),(999,101167351095319),(1000,6752310054181652938822),(1001,481917598943272974),(1002,8965991420966902775942),(1003,562985691509096496),(1004,109962371203209),(1006,869298093920878737),(1007,1139547611231568050),(1008,1139543212648317130),(1009,851266649557827642),(1010,80273610948694),(1011,80273610948698),(1012,1134987379708313724),(1013,864771402066083904),(1014,80273610948704),(1015,837749804301860922),(1016,819735405792378934),(1017,1116998272918667321),(1018,1040432131183337622),(1019,136351656386614),(1020,1116998272918749241),(1021,14315123807345938333762),(1022,136905506881720),(1023,103366643826827),(1024,136347227299896),(1025,6899852479376994861102),(1026,102814740168794),(1027,1085473625686343855),(1028,1139547611231699122),(1030,9298280537558256320614),(1031,9298028305192797995054),(1032,1121524407836917846),(1033,139104395829424),(1034,2028466290842674116885172300431366),(1035,1044962120432017583),(1036,1040432130981970062),(1037,1089997560506671187),(1038,1134992872366907451),(1039,562985690770702365),(1040,8929061886975671803965),(1041,1089976668779077696),(1042,15503745190),(1043,544997684231585830),(1044,80273610948686),(1045,1053905541636317280),(1046,842269899086766219),(1047,132505715417264),(1048,139101174431901),(1049,16912711773),(1050,16174678121),(1051,1085464275340427320),(1052,481918149437284378),(1053,4612167953619255418909),(1054,292764765259038737),(1055,6494024117452704669832),(1056,1990851),(1057,16174678125),(1058,132502963200105),(1059,103366642786347),(1060,5050857318948690364545306223632432),(1061,12550873242),(1062,16616688732438838669006218255830958086),(1063,247607956756593337525648572422),(1064,6973621448971180490896),(1065,544998782736703544),(1066,4612231017210728349721),(1067,16175169585),(1068,91816133935174),(1071,55616491349509745386061958),(1072,132506721984687),(1073,601711705544336743432958910638),(1074,563016481592983602),(1075,1116976274834137143),(1076,1085473625417711761),(1077,563016481593065532),(1079,463924642386993199),(1080,131947838431249),(1081,16107307086),(1082,544971292731113504),(1083,16106922001),(1084,544997684231733304),(1085,1139543212648317098),(1087,139102985822269),(1088,1139544862318485724),(1089,1116999922856960055),(1090,517967838720778295),(1091,139102986403957),(1092,139100838338653),(1093,16980476124),(1094,517946946456313882),(1095,486447588594638895),(1097,139102986403949),(1098,132506990731465),(1099,16175136817),(1100,134698295296056),(1101,684599925757370391),(1102,1135040155125456974),(1103,128101225529400),(1104,1139544860908855483),(1105,91812979466262),(1106,563012083009683516),(1107,9150449786876590481433),(1108,7084252354570109820987),(1109,995414828352340162),(1110,1117025214578606280),(1111,100616455241779),(1112,995411529817456834),(1113,16712007896),(1114,544999332425170969),(1115,4612231017210057261081),(1116,102814672379947),(1117,129204361674891),(1118,1035943925054292115),(1119,684627416971264024),(1120,12953452704),(1121,134156727500899),(1122,1094477526070509718),(1123,136905573728361),(1124,1094477526070542490),(1125,9335137998014409965762),(1126,85767678812187),(1127,14564253830),(1128,1094498968359362743),(1129,563016481593032760),(1130,563003285842837578),(1131,517964540790104090),(1132,2028466291749516060052333485178886),(1133,562985691307573277),(1134,1103514415695601752),(1135,100063276326966),(1136,563012083009732682),(1137,7342524800849396482188),(1138,136905372786864),(1140,562999985160208413),(1141,1085434036555808817),(1142,8891875627465789669401),(1143,16443203754),(1144,563003285842771994),(1145,16309305554),(1146,136905506963639),(1147,121510599155912),(1148,1094503917638443208),(1149,693638465322098830),(1150,693638465322098827),(1151,7564079388915934544008),(1152,1134992874514653275),(1153,396364600662482969),(1154,1121530463943147736),(1155,563003285842886688),(1156,123314123386402266375880770),(1157,123314123386402266375848002),(1158,139104396075184),(1159,129758143471691),(1160,463919145969901590),(1161,436899197539844125),(1162,436899747295928345),(1163,436899196600328218),(1164,563003285641101341),(1165,121502545149984),(1166,136905506832567),(1167,1139543762806857929),(1168,1121530462130856089),(1169,292766415130460189),(1170,1035929081647349934),(1171,463919145969926223),(1172,1139547611231781084),(1173,544997684231815238),(1174,130307362480202),(1175,136905506881729),(1176,950360688727310483),(1177,8670987639222433071242),(1178,1044962122311205058),(1179,1040441478105342051),(1180,9150666051479267770566),(1181,1121530463808970968),(1183,8523413684433464967302),(1184,124801549918278),(1185,481935743771099215),(1187,106115422896285),(1188,132506990280809),(1189,20771621583289988262575999413108670498),(1190,133606435250386),(1191,136905372827879),(1192,436884901674221593),(1193,101167352135815),(1194,98410049232918),(1195,1121530462130938039),(1196,1085473624947343376),(1197,299613227610234533880162254882),(1198,128654538793115),(1199,8633918497494601515146),(1200,128107668988056),(1201,133605831123122),(1202,1135039612953886861),(1203,103366643826845),(1204,123617277192009961460531234),(1205,563009333156601885),(1206,436899747295928349),(1207,124806851911818),(1208,134156726853715),(1209,132506721984657),(1212,15089909585234157207586),(1213,73448811145482248806547516),(1214,102265051635847),(1215,85218258731082),(1216,133603012305043),(1217,75264635322574957228515506),(1218,97311141625888),(1219,132506654941360),(1220,9335137998014611202235),(1221,106115489857593),(1222,1085464275608895548),(1223,132502896590993),(1224,16644776141),(1226,136355079987412),(1227,96768768688283),(1228,544999332492271641),(1229,16617195862012337906097615151594356742),(1230,2434166482744992868098160277864488),(1231,481918149437308975),(1232,14462751814677760114728),(1233,277330306866276256178097160226),(1234,4243215057748501389391),(1235,309519165997517732023195992098),(1236,136903694680181),(1237,9187451394952519974969),(1238,468430992672743503),(1239,139104396075228),(1240,103366643630131),(1241,1062978719844114637),(1242,414381199000723527),(1243,98414009008210),(1244,134702590533720),(1245,1139532215182966941),(1246,9335115460773275992221),(1247,481939041164943371),(1248,1643868842524737570),(1249,136905506832571),(1250,436884902009831449),(1251,14905419598461042745378),(1252,8891812585319558627398),(1253,544965794837422121),(1254,13060808273374600577066),(1255,601692660903840130614291816495),(1256,396364601266618375),(1257,517963990832963606),(1258,1139516821147566234),(1259,396364601266192399),(1260,8966180598543021744322),(1261,12550750362),(1262,517963990832963654),(1263,139104932790456),(1264,134156727894203),(1265,1058449279075721355),(1267,562985691509030944),(1268,139104932823228),(1269,213862662848611),(1270,1085463728873414798),(1271,16617195862012337906097615703833329682),(1272,1094477526137757831),(1273,76472675203001665288863776),(1275,1139547611097555175),(1276,14564253847),(1277,1121502422705299632),(1278,1044962122311057582),(1279,1139544862318362829),(1280,12282282134),(1281,15503646855),(1282,720660613043437703),(1283,75264634719018382139031584),(1284,1044962122311344322),(1285,1121515617918664857),(1286,1121502421899804825),(1287,562985691509096480),(1288,136905574121655),(1289,139104932921527),(1290,139104597278907),(1291,139104932823227),(1292,8670843516337842946223),(1293,842273746773524627),(1294,8597223194669492920470),(1295,128100017422374),(1296,136905506881719),(1297,102816619405466),(1298,129758144053347),(1300,139104530170044),(1301,87970459901975),(1302,136128068501605072126751667837006543773702),(1303,1094478076094898330),(1304,139104530301116),(1305,9335174030110165246157),(1307,1121528813869989997),(1308,1393961288191071217219777170139925274085834784),(1309,414381199000559645),(1310,74962367014719950362837190),(1311,720662262310920334),(1312,100062068129809),(1313,100063142223926),(1314,819741454247182390),(1315,94011465785358),(1316,100060860170257),(1317,16107618358),(1318,1080963972637253686),(1319,819734303528837174),(1320,9150404751430072582169),(1321,100065222598710),(1322,1058448728716075162),(1323,1094503917571096746),(1325,131953609941046),(1326,1058448728715903115),(1328,14315123796898765725730),(1330,436899197540114461),(1331,14905419607257471377442),(1332,103916399575194),(1333,563016481593114706),(1334,925782),(1335,436899197137166362),(1336,133605831155925),(1337,792729752825897095),(1338,1058449279075868826),(1339,8966176092743431454914),(1340,563016481593163864),(1341,14564352146),(1342,139104597278899),(1343,8633913992245169733770),(1344,14564352151),(1345,133603280773290),(1346,129207784259722),(1347,106115489857689),(1348,10201538649),(1349,292766414593589277),(1350,106115221422237),(1351,136905506963643),(1352,106115221553297),(1353,103366643761299),(1354,132506990420143),(1355,96218677100583),(1356,1058470169058599051),(1357,1121528264047395016),(1358,96216864923744),(1359,58639839069350577686372486),(1360,8633913992245169840270),(1361,131951059796047),(1362,106115489988753),(1363,12550791307),(1364,1121528813870129327),(1365,1040432681274695830),(1366,684600475714592801),(1368,292766414593564689),(1369,65289853522526062886723734),(1370,124801751007274),(1371,6272586602631016144947),(1372,1040450824424702118),(1373,69518621698681120282239015),(1374,130306960687260),(1375,1139544860371943580),(1376,122408351372412926619615298),(1377,136904767873113),(1378,517946396499173414),(1379,4169256924873861890073),(1380,3652653506969536118790),(1381,2213875028714240466983),(1382,127008760782983),(1384,100065759912075),(1385,9335043396576328892458),(1386,873799495061913738),(1387,1035927976296177703),(1388,1098993769745629280),(1389,84122774093914),(1390,522480785875066930),(1391,139104933011682),(1392,136905574211810),(1393,131954281029696),(1394,16107700288),(1395,131954280882240),(1396,463901001410535438),(1397,1080969470195392576),(1398,7084112727590109184032),(1399,702630267789516861),(1400,842258351731556438),(1401,8523413685532976595083),(1402,69823804929912089393676462),(1404,562985691509047338),(1405,8855094756801476567119),(1406,837758051645251642),(1407,102264245854266),(1408,7158183480145401471146),(1409,133605830893746),(1410,864787345521631296),(1411,864749957629435968),(1412,12886081600),(1413,106664373141647),(1414,105563922047040),(1415,105561237168192),(1416,864770299802542144),(1417,127008760971398),(1418,127008760971407),(1419,1035933472713662528),(1420,1094503917638443174),(1421,105562780737600),(1422,105560029061184),(1423,12550873258),(1424,1139544862251368636),(1425,127008760971335),(1426,12550873249),(1427,14832787602),(1428,1099011914573693074),(1429,9335151513209392218258),(1430,12483428410),(1431,133048558166033),(1432,657604719695413345),(1433,85221144526906),(1434,85769491062812),(1435,131951865110556),(1436,131947905630287),(1437,16106922074),(1438,1116976276981891161),(1439,837755298839748666),(1440,6715317457704702402614),(1441,1139543212648366256),(1443,2535600817310809674953263623241762),(1444,16107307105),(1445,79171347497039),(1446,9664471130),(1447,83570467807256),(1448,136349106503777),(1449,138548934877277),(1450,6510297105),(1451,1139547611231781052),(1452,136902151200928),(1453,106115422748825),(1454,2028466291749516073564784185065478),(1455,83569393467409),(1456,56825417187140972093505674),(1457,842261101517365390),(1458,1058470169796796554),(1459,1058470170803527855),(1460,1080947483117035607),(1461,68725718564893),(1462,1179734),(1463,1966224),(1464,12953460911),(1465,1040455770549117063),(1466,1121530463741853880),(1467,37783101309056310873382960),(1468,1053944579198673062),(1469,544997684567400496),(1470,4464621031976145002543),(1471,134705611301043),(1472,1139516821147680944),(1473,1121528814205984944),(1474,139104932954299),(1475,1053945129558458539),(1476,1139544862318485692),(1477,481935743771074586),(1478,97311141593120),(1479,486447590205251631),(1480,544999332425162777),(1481,72846525446946367144100034),(1482,139104060145757),(1483,517972787932479526),(1484,414381198463688733),(1485,1121523865061171383),(1486,84122774093878),(1487,136349643120727),(1488,563003285641371677),(1489,16644243545),(1490,83569393999950),(1491,134702523932838),(1492,1053925882802675799),(1493,1089954680358510679),(1494,1080947479962837016),(1495,134702523932822),(1496,134702523932833),(1497,76472675504782428916056208),(1498,12617998483),(1499,127555698098265),(1500,102816686727318),(1501,436899197607362634),(1502,37783396497493888617611329),(1503,1139539913106628796),(1504,1121531011081502914),(1505,7969822190145430036616),(1506,1139545409590984898),(1507,75263159416379038799962248),(1508,129758144512204),(1509,14564303000),(1510,100617059221639),(1511,132506721837201),(1512,16617195862012035674642712044056494086),(1513,9335119983613550919734),(1514,517972787999858726),(1516,139101174423728),(1517,138548129792097),(1518,85768416755729),(1519,85771571437596),(1520,106115490046128),(1521,468430991934480422),(1522,12349530259),(1524,103916198355094),(1525,1094498966211616915),(1526,73449327915567977048694848),(1527,7084252339176946802713),(1528,1117024664487215270),(1529,16107561103),(1530,136347495702545),(1531,792729752423284875),(1532,134156727894237),(1533,106115490046112),(1535,1062978719843827886),(1536,12953518237),(1537,7158165463547801387146),(1538,136904768463032),(1539,1121523862913605782),(1540,1135039063265132714),(1541,63228361768982),(1542,133047350132758),(1543,481935193411280922),(1544,1135040155125456982),(1545,481939042305957930),(1546,8633923006042299809963),(1547,1094498966815842487),(1548,522480785270988887),(1549,9298249016208954138736),(1550,788223404419457159),(1551,1094478076094898346),(1552,896317493198766215),(1553,139104060145781),(1554,123314603015258981706301506),(1555,1139547609755197624),(1556,1040432681274720431),(1557,73448811145479500027363354),(1558,544983387358937113),(1559,517946396499173398),(1560,139100771729562),(1561,139104932995265),(1562,9187564043226314096814),(1563,1139547611231748280),(1564,8486340006664909479994),(1565,7181434955),(1566,4243215040154167599151),(1567,1139544861982597307),(1568,468430990793433135),(1569,544988887400054809),(1570,8928908745346887942176),(1571,702641815480746077),(1572,684626314707345437),(1573,8633913992795529527434),(1575,139101174431904),(1576,96218677297287),(1577,139104530219195),(1578,508942496047685664),(1579,265742617134940179),(1580,37781330205429361757511722),(1581,14905496164052754554914),(1583,123315045737123898500644930),(1584,134703195054263),(1585,68727262117965),(1586,66528238829641),(1587,106115490054177),(1588,623985859804967667872587481233),(1590,9298248950786871181368),(1591,2069053383902597123219543992631330),(1592,1121530463808970936),(1593,132506923409584),(1594,1085464274400985130),(1595,8892375547365393129528),(1596,1035927981665935530),(1597,136905372786797),(1598,131947905597519),(1599,133605830836370),(1600,563013731606028348),(1601,9187527943502137311311),(1603,132504104624303),(1604,1116976276981907488),(1605,139104530170013),(1606,436899197137412125),(1608,2028481146123145527934374344196130),(1610,87971266150423),(1613,47283362340893),(1614,1139547611231649980),(1615,9335174030110232223920),(1617,2028404386284037923464322595741730),(1618,68725987057750),(1619,1116998821265514582),(1621,1139547611231772903),(1622,48362714629485340047826982),(1626,9335137999113586016450)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac2b783dd0a89 0xf2e1e580168397 0xa7425bc9c109e1 0x215c189831505be) (w 0x2e3c26984df0706 0x14041e5876d08ea 0x1dbc2be869d0eca 0xf2e37a87670386)) (q (w 0x85c1d883b50335 0x176c1e5819b8ed6 0x9c434e87650e4e 0x1bd43b78763002e) (w 0xe0c27843cb8ed2 0x31ba277cb8f09a6 0xc4c16f8315053a 0x5c138869d0eca))) (q (q (w 0x123437a81c30ede 0xb24089824289f7 0x1d94181867d058a 0x1bd40e1801704e2) (w 0x13e445841138a2a 0x44c29985930b2a 0x5c394824b0aa2 0x153c1a24113930e)) (q (w 0x26ec2cb859509f2 0x1ca416e82e10cfa 0x44e4c386f50226 0x4fa121c8cd0de9) (w 0xc0c4dd8175018a 0x1ca416481110486 0x14d64c386f50386 0xd1411c855b04dd)))) (q (q (q (w 0x504088806d0096 0x1bd415380c5027e 0x5d439489bb002e 0xc0c12182c88097) (w 0x19f2121c6f505ba 0x90c29a82e10096 0x261c089876d01ba 0x854108820d0c66)) (q (w 0x1da40e184fb0416 0x1da40cd83cb0dea 0x1d94393876f0266 0x5c13886f50d3a) (w 0x33c01787630e1e 0x101c15485c08097 0x5c494844308e2 0x37627983d909e6))) (q (q (w 0x372089c20b1219 0xaa415140dd83d2 0x62c25b41338e52 0x2e3c26981f30706) (w 0x19f4099876d08ea 0xc4c16e82df05c2 0x15f400b869d0eca 0x62e37a81c30a02)) (q (w 0x5c12b828f0621 0xe0c30884f08337 0x11d45c784d30b4e 0x1a743b2819b0eda) (w 0x1bd40e185010afa 0x66e0c5820d0422 0x18443b6847509dd 0xb8433e85a70266))))) (q (q (q (q (w 0x844106819b05ba 0x1da42ed81c30316 0x1a743b2876701ba 0x14042be80170dea) (w 0x37425d8a1281bb 0x12c08a80170ec6 0x12e067870f005e 0x6ca067c5571641)) (q (w 0x247a06ec729054e 0x164c2cb89bb0aa2 0x31f4394811589e6 0xb2a099c74d0606) (w 0x61c0a78111115e 0x70c3e981f300e6 0x2fc45e80ba8317 0xb2411c811100fa))) (q (q (w 0x5440c5830b133e 0x594319815d0cfa 0x5c0b1865901ca 0x1aec37a81c30ec6) (w 0x6ce44a89bc8337 0x13e44dd80c70689 0xb240d989870222 0x82c10b830b0ed6)) (q (w 0x1da40e1819b0316 0x39437a87290266 0x18cc06e86bb0606 0x19f40b1865902ca) (w 0x1d8c00b815102ba 0x37623a84d2818f 0xbc38780c70095 0x97413182868097)))) (q (q (q (w 0x4ce1ba888e818f 0x2a3400b82a50095 0x8a4492419b8096 0x1a3a121c2ad0976) (w 0x1baa12bc68b0a76 0x1c821c1c7210b9e 0xa5433843cb95da 0x11c42088bf487b3)) (q (w 0x13be0a88833096f 0x912278c9070db5 0x11243bf42458ba2 0x86c0c244fb8f72) (w 0x14d618883130522 0x4922d4c21510e9 0xd1c2514125839a 0x13be0b484ee8b5f))) (q (q (w 0x5a42dcc83308e1 0x31fa2e3c41102a2 0x171c32145cb88fa 0x104448344ef89de) (w 0x174642187b08b8f 0x13ba2e9c5a314cd 0x1fe446d44ef82de 0x21ac3c545d78e26)) (q (w 0x212c14445e784aa 0x51441985d70bce 0x5a434082ed0286 0x1e3c3c6871302a2) (w 0xc9c20244ef89de 0x81c1e145d78646 0x82c039818703de 0x60405282448bcf)))))) (q (q (q (q (q (w 0x317c63185e4848b 0xc522fac40f0812 0x14d22fbc291043e 0x17dc2f285f912d2) (w 0x241c20784090766 0x17de1d587ae8a6b 0x1e9a305c2ed03b9 0x1a463ab86118756)) (q (w 0x15e23edc34d10dd 0x11c41d58407101a 0x216e1d5880c9017 0x281a1f1c2ed07c5) (w 0x73c4ed485d84d6 0x21f60e78c1c90db 0x14b6295852d15c1 0x5bc33f85350c45))) (q (q (w 0x54433b86830cda 0x15da305c1510c16 0x182c277488f9416 0x116433f460b82d2) (w 0x5bc52948919202 0x182e0b488910c16 0x182e305816f17b5 0x15da448c45903b9)) (q (w 0xb5c144826b01fa 0x13c0fc4895855e 0x50c1238894915f 0x2c6a305c4ef0c16) (w 0x148a305c60b02de 0x9f414784010aba 0x225610a83128abb 0xf1410f821b0339)))) (q (q (q (w 0x6764a18313077e 0xf0c0ce886d0f0d 0x20cc3b982ed112a 0x5a40a187510d02) (w 0x1c4c277855f02a2 0x18dc3c786a10f06 0x127a0cec16f0c16 0x190a10dcc710a52)) (q (w 0x87e25b84710822 0x87c5ef845917b5 0x1b8425d86e4896f 0xdbe1b7804289df) (w 0x182e3ad83ad0c81 0x2a3a10dc4bb0435 0x5c40ce486d88fa 0x11c42248b54833b))) (q (q (w 0xfb41b5842e9163 0x1d7a45ec5770aea 0x294432648cd8756 0x229c32848e790ce) (w 0xad42bb486790ce 0x165a480c557114f 0x2af45ab49299236 0x13dc494493d993a)) (q (w 0xd1427c85969253 0x15e42aa84c11376 0x291c16c49458aee 0x25de2798b9492eb) (w 0x264e3d884f30f55 0x2e5a4dec2a70511 0x27960c889c1869a 0x282a4facc1505a9))))) (q (q (q (q (w 0x282c4804a2789ee 0x75c27c800f146b 0x2d22528c2d9019e 0x296617c8a5109e6) (w 0x2e1252fc8950c69 0x1dc0fa4a5994b2 0xf144a14a63842a 0x190431e844b151b)) (q (w 0x1eea557c8950c46 0x2af6189820b121a 0x5bc0a18a590339 0xc5413b81f6833b) (w 0x93c3c583c50aba 0x85436e87730472 0x6e45314a5980ee 0x1d4431b8a5905b6))) (q (q (w 0x50c0b7819d0e26 0x2f7a0cec3c302a2 0x18c210fc21f0896 0x296636b875d0b52) (w 0x87e52c821f1695 0x18da52ccb1b0786 0x1c4c3c686dd0b52 0x5440b4816f14b2)) (q (w 0x1ec20cec19d0786 0x22242384a598756 0x5145dc4a638ada 0x297e5578a5e959f) (w 0x514557c2a71771 0x270430f419d833a 0x2baa4e0c5ff0bfa 0x112431a4af789e6)))) (q (q (q (w 0x6745b64b1b8c8a 0xe6c478419d82de 0x189617b8624968b 0x17925aac5f914cd) (w 0x1ce2229c45708a6 0x115e193872b1286 0x299a5c7c3a30bf1 0x29c2cd4b958866)) (q (w 0x1e41cd843f0872 0x14d437b4bd780f6 0x1bbc37d86290e0e 0x14d636786f90d2a) (w 0x20cc40e81dd17b5 0x22525f3c15102d2 0x2f9c3c7863705c6 0x14d602581510a6a))) (q (q (w 0x85418982e117b9 0x2af42a48a5e97bb 0x18c4170844b140e 0xf0c5ee86230c6a) (w 0x14d4596815102d2 0x14d60ce83c30096 0x14d431b82150729 0xe560ce83c3165a)) (q (w 0x20743af88910cf5 0x2246204890a8a6b 0x1e321cac16f0729 0x5a410f86370b52) (w 0x299436d421f82a2 0x1b743fb81690ce2 0x67402583c3043e 0x5bc584816f072a))))))) (q (q (q (q (q (q (w 0x5bc0ce8afe843f 0x10a41988526872b 0x242e2e085490546 0xb2a52fc239058d) (w 0x1b1c5a14abd8386 0x2d5c27986869613 0x2f7616e82e11042 0x19ea5f3c2e117bd)) (q (w 0xc4a5fac74f022e 0x45c1634be797ce 0x854311863505c2 0x514144823917ce) (w 0xe54157815102d2 0xe560b783c3043e 0x61c10a807703ed 0x5bc3a8828b0c6e))) (q (q (w 0xf0c1578395028a 0x1044532421f843e 0x2f9e1838a62872b 0x2ff624584870ad1) (w 0x5a433d8a650e9d 0x18d2532c75d0822 0xeb43218623072a 0x12c10f8a6502d2)) (q (w 0x114a10fc16f033a 0xe5623883a70b4e 0x1a0431b82e11129 0x87c37c816902de) (w 0x2c340ce83c302a2 0x61c147828a833b 0x17e210fc1f7062a 0x15e2229c447088a)))) (q (q (q (w 0x278c2fe48958976 0x6e40fc4a658f3a 0x1b8c4bb8470961b 0x12724bbc7f70dca) (w 0x27d260ac3310656 0x1b404a4c1d849e 0x1704214893c989b 0x111c1c0843e927b)) (q (w 0x27c42fd8c7e98bb 0x112c34549f184aa 0x318e12f810498bf 0x31ae16b89e30fa9) (w 0x318a637c41111a5 0x39c4a9828b004e 0x318e48386ea92a7 0x4c01d8c4d178d))) (q (q (w 0xcb426e873a989b 0x7546268c858662 0x1045e08576991f 0xcf45e0cbc71416) (w 0xad409d8c6900da 0x117c2ca4bc7818a 0xad42ab83031782 0xd1426085789927)) (q (w 0x2aec4e04c979416 0x24cc479893f0fe2 0xcac0078011065a 0xf0c198800b065e) (w 0x2aee06281049383 0x32660628303027d 0x39c14580271575 0x6140dd82c49943))))) (q (q (q (q (w 0xa3c14e82890472 0x1e5439e85d29953 0x9544de45d3842e 0x261c65a81b2995f) (w 0x159622485649963 0x1332659ccab0f3d 0xa9c4924cb59086 0xb741858974996f)) (q (w 0x85c47287889973 0x38463f4cbb8416 0x222421e4cbd8512 0x7d2444c3c50a46) (w 0x11cc5914cbf8376 0x330e3fc87d69983 0x331614880d70379 0x7cc11c827b0502))) (q (q (w 0x1ddc2ed819118fe 0x1de439587750ec2 0x19fc0ae83e2998f 0x1e0439581110246) (w 0xeac10d877a87c7 0x1abc1478187198e 0x38c11c827d0502 0x53c16b82d9019a)) (q (w 0x1cb42af807b07c6 0x86e28a807316c6 0x48c4f18adb029d 0x12ec504873e87c7) (w 0x1dec4f287770e7f 0x1d843bc84830756 0x207a663c77d0e5a 0x332e33f8cc982ba)))) (q (q (q (w 0x1e0410d8cc707c6 0x1d3c03986f70db6 0xb5c06689548437 0x19fc4aac123029e) (w 0xa542088ba1198f 0x1bdc36d87810efe 0x1b0c1874ba18ec2 0x1b0e14a827d01ae)) (q (w 0x86e039821b1741 0x6e416c81231995 0x86c37b878103ea 0x331210dc19d0786) (w 0x8e4140827b01b2 0x2e860f981b905aa 0x22941da894b0a11 0x38c414494b89c2))) (q (q (w 0x48c4f1814f198b 0x31ec2674ccb96c6 0x1d6425d849f08e6 0x6440c487551296) (w 0x157c5d0818703e2 0x252e3a9869b0e46 0x252c33d8ccb0ead 0x1a1a4a5ccc900e6)) (q (w 0x121416c8ba10246 0xd340f984970372 0x16c408e4c7b8322 0x48c5e34005800a) (w 0x2732665c63d0d0e 0xb642d881b90bbe 0xf141e38111023a 0x332c1ba894311e2)))))) (q (q (q (q (q (w 0x3324224845718f6 0xe3c094837c8b63 0x11cc16c85df89ba 0xd340f984970372) (w 0x281453249cd8322 0x28165b186850246 0x32b42fd81871625 0xb5c0a7823901c6)) (q (w 0x29965b1812313c6 0x53c0e980e30c35 0x29945a2811105b2 0x16c426489cd140a) (w 0x33244a5807900ee 0x16c6224807316c6 0x23c4053c0a70009 0xdd42248cc91286))) (q (q (w 0x1a7439387691297 0x38c3f24c7b8e9a 0x48c4f1807d1997 0x1f4664867c80fb) (w 0x1ec03b863318f6 0x2d8c2d8874d00f2 0x216c24f45b180e6 0x64426987a508e6)) (q (w 0xdd45d0818703e2 0x202a0f8c7490f36 0x1a3c0ae8315051e 0x27343d28a6516a6) (w 0x1dc43af81f10f5a 0x252a0f8c0730b62 0x1bac36b86d30d26 0x278c5ce814e8b63)))) (q (q (q (w 0x3324338480b8246 0x1ec2d886e31016 0x7c436b86eb00f2 0x3e404a41f180e6) (w 0x38c3f780690276 0x2d1451f8111029e 0x1dc66486290ce6 0xf0c0f886f30e0e)) (q (w 0x3e6039821b033a 0x1d7433d829512a9 0xa544a587aa83e3 0x334656827d02fa) (w 0x115c16b814f0472 0x16c666481f10892 0x23c442dc3750d0d 0x7c42d881110246))) (q (q (w 0x210435745b19992 0xb640a7825701c6 0x10440888bbd05ae 0x2814532868d168a) (w 0x1ec2d884c9139a 0x1cc66481f100f2 0x202c4a586e284af 0x1b5c338807900f6)) (q (w 0x332403986930da6 0x16c403e863298f7 0x1e403d80770cfa 0x332463d81f104ae) (w 0x1a3a03ec07316c6 0xa5443a815d12aa 0x1cc03e87b90dd6 0x9144e586c280fb))))) (q (q (q (q (w 0x104414a88d3168a 0x1c1c382807900f6 0x1bbc37d86f30d9e 0x3e403e804b0d2a) (w 0x1f610d819d0786 0x53c07cc0e30fd1 0x7c65b1812313c6 0xe8c1cd88d90875)) (q (w 0x432122c471081e 0xec2388407056a 0x53c0e980f884af 0x19ea07ccb6305b2) (w 0x44409188f110b6 0x33240fa81b905b2 0xdc452b868a8877 0x44421e88f1078a))) (q (q (w 0x29940dc867d05b2 0x11246648a0503ea 0x31aa2d8c4c915d2 0x1b0e091814f01c6) (w 0x25d22d8c5b10875 0x16c62d8885b8296 0x10ec405c80b0ce1 0xf0c2d8885b1992)) (q (w 0x10ee03e821b033a 0xeac1d0880d0b5d 0x2e8457481870f4a 0x16be3a4879b06ea) (w 0x5743f4825717b5 0x2d4c34781490252 0x1eb45b181f101f2 0x1dc4375875f0b5e)))) (q (q (q (w 0x48c65c40f990b6 0x21d40ae830f0d1e 0x1bac07c87b9052a 0x86c0ce83c30876) (w 0x7144a540f980fa 0xf1452b870283e3 0x1124478843d06e2 0x1c142ae870284af)) (q (w 0x10041b8841114ae 0xf1c06b80a511aa 0x1bfc12b804f000a 0x7dc0dc818f03e2) (w 0x2ba437e8cc903ea 0x1bbc36787070de6 0x1f407c804b0d2a 0xc5203ec3c30436))) (q (q (w 0x93c59540f982ba 0x2ce212bc5490437 0x95c241849f0976 0x2e840c381910eee) (w 0x1de439587750ec2 0x101c4948a0a84af 0x19fc0ae872d1202 0x1cc5b1825707c6)) (q (w 0xc540ae8cc687c7 0xf0c1f1877f052a 0xf8e039874f033a 0x95e12b8a471525) (w 0x2d5c56f84d51505 0x16be51389008877 0x1cb412b85b1970a 0x19fc091897484af)))))))) (q (q (q (q (q (q (q (w 0x1dfc14a831502ba 0x1d3c36d83e304ae 0x59431142578786 0x2d8c10d43e382ba) (w 0xb5a10dc549033a 0x86c0a5885b849e 0x9e408888888437 0xd1c0198405029e)) (q (w 0x6443aa84a51626 0x1d6c5d083c5030e 0x120c39187530eae 0x44452885969253) (w 0xdd44a184410886 0x9124aac79d1036 0x1a94343815d0896 0xf1462f42458f26))) (q (q (w 0x9141ba8441087e 0x2e12122c1110246 0x1e403d824514a2 0x118a122c0731252) (w 0x240450b83930852 0x24a616c8123170a 0x1d343b38c83093d 0x61c0c881f5048a)) (q (w 0x16c2122c48303e6 0x29bc34249758e4a 0x20942d849e39036 0x278e088812313c6) (w 0x38c2d888250bf9 0x27340c389e3029e 0x74c5b181b903e6 0x2c2d8497592ea)))) (q (q (q (w 0x27344ba87e4939b 0x2efa4bac1d316c6 0x278e2158a0b1376 0x25d4502c07303e9) (w 0x86c49481b9048a 0x9160ce83c304ae 0x19ec4bac15d10e9 0x25d43434a278eba)) (q (w 0x21d434649758f56 0xdd421f846d0896 0x4440918975144e 0xdd455a8b1292eb) (w 0xa543ae87ab0f46 0x7cc13e81870322 0x1cc0a780cd01c6 0x8e40dc81f50372))) (q (q (w 0x25d64ba82d705b2 0x137c2798b7d0c25 0x1d1c49f84d70bfa 0xcc4005832b065a) (w 0x2caa361cb630d86 0xb4654182d10aa2 0x1abc30d888301f1 0xb4416b814f01c6)) (q (w 0x2a0c0e98b630d86 0xf0c12b824512ea 0x2a0c0dc8a05033a 0xfc1a240f98786) (w 0xcc42fd839307da 0x164c2ca8109020a 0x97c4778b1f150a 0xb6454981490252))))) (q (q (q (q (w 0x112c46b403f85aa 0xb463b7868d0f6a 0x1044444827913a5 0x21d40ae867d0d16) (w 0x44409182d103e6 0x4c441827c84f3 0x53c11c80cd01c6 0x6e45b1827905ae)) (q (w 0x9e64ba803f03a6 0x9e2168c2610b25 0x25d401f81b9140a 0x6741e1824501f2) (w 0x110c50b40f984ae 0x1b5c37182459286 0x1fc213cc6e711be 0x2d8c13c81d3139a))) (q (q (w 0x24a40dc81f500e6 0xf0c07c82570436 0x2d0421f4279833a 0x275a357c1110246) (w 0x7d4039814f019a 0xdd435782d90372 0x1cc40546c38dae 0xeac4bb81f502ba)) (q (w 0x1b0c371803f0372 0x1b6436b82790fee 0x6741e1825701f2 0x13344b8894281f3) (w 0x2d5c64e84df0886 0x27a212bc3750a92 0xf144a182798886 0x1bdc37f82570e06)))) (q (q (q (w 0x16be2d78b568d87 0x13cc405c3ab0e01 0x147c487843892e3 0x164c2cb85390886) (w 0x16bc38183c512e2 0x12487c6f70d86 0x10fc26883c7038a 0x164c22184df1286)) (q (w 0xdd429c89d10b2a 0x1bbc34a86ff0ada 0x164a4bac6f30dee 0x25de2b6853912e2) (w 0x104418a815d12ea 0x27044878705052a 0x3e402586cf0de6 0x26f203ec3c300fa))) (q (q (w 0x17ea07cc8890472 0x49c63f85db0346 0x95446282d70ffe 0x243e0728aae918b) (w 0x7cc0f8807b03ed 0xabc1458187139b 0x39437786950786 0x1c1c37f86f70de6)) (q (w 0x7d24ebc07d121e 0x7c44a58a058092 0x1c1420889d1087e 0x12c383844913ae) (w 0xdd41e186ef0d2a 0x243c37986f70dfe 0xa3c65049d780fa 0x47c09089750fde)))))) (q (q (q (q (q (w 0x44421f8b3f0896 0x104437b86ff06ea 0x23644a149758de6 0xd241d1846d038a) (w 0x1cc10f83a103ea 0x10444e88975029e 0xdd44eb86c30e0a 0x1bec34a804b0dfe)) (q (w 0x243c37986f701ca 0x25d60ce83c300fa 0x1cc0a781111689 0xa9c14549d783ee) (w 0x39438389d7030e 0x23da513c6f30dee 0x24042cb84db0856 0x61c0f981b912e2))) (q (q (w 0xb4247bc2af0516 0x25dc147828912e2 0x104438286f301ca 0x1bcc07288f70e0a) (w 0x243c0258975144e 0x1f60ce83c300fa 0x7c44a58a0511e1 0x7c61ba89cd031e)) (q (w 0x7cc24981b91449 0x211c0f948f78322 0x20d424a48478b9e 0x20da4a5c191069a) (w 0x25d614a89718822 0x11c23fec2b50ff9 0x320418589690bea 0x134c239852f0a72)))) (q (q (q (w 0x23c408882d90372 0x250c1de83c50f5e 0x1e5439e844906ea 0x1dac3ac877b0d4e) (w 0x84410b87b30f4e 0x25de2ed8a8e8beb 0x26c429249cd91ca 0x1d5421e84750222)) (q (w 0x120c3ad8c35078a 0x1d7c3ab8449139a 0x6445f149b18e9e 0x273610589cc940b) (w 0x206c4a184490f49 0x129c502879d0eee 0x27342418c350a26 0x1b9a4e6c20b1362))) (q (q (w 0x1abc46f82d7049e 0x1bac22483751286 0x26c44e686db0dc6 0xe740fc46af8416) (w 0x64416c84950372 0x10fc25388110222 0x1dc42248375112e 0x1d843a686d90ed2)) (q (w 0x1abe2fa82170d5e 0x26c64a1844315a5 0x1dec3d78375078a 0x27363d3876b0eb2) (w 0x285c15a8c27192d 0x1dda512c7251026 0x1de43be89e5186a 0x204c51a4a278906))))) (q (q (q (q (w 0x2552528c73b148f 0xdd44a584d1146e 0x3743b34955944e 0x1d843b68375186a) (w 0xdd446f89b0944f 0x289c4aa86db0dce 0x6e44e68a2514a2 0x1abc10d89290906)) (q (w 0x86e1e182170416 0x252c357c4bb0df9 0x1b3c38086f3112e 0x85c105821b0096) (w 0x23aa10dc3c300fa 0x1d74475c2950822 0x1eaa4aac74d0dae 0x23ac3bf49b191d6))) (q (q (w 0x14e44b48c80939b 0x11e42978a258c06 0x134c2398183090a 0xef408882d90372) (w 0x289e28a88d511e2 0x129c287892d1269 0x10444c3856f146f 0x289c3dc87a5052a)) (q (w 0x21044e683751296 0x15ba528c2110416 0x235255ac2950822 0x1ee43da8375078a) (w 0x144c2538ab50efe 0x255410589b114a2 0xc3444f49b18bea 0x1ba44838a51912e)))) (q (q (q (w 0x2b4e36d86eb0fee 0x30442e78191144d 0x129c16b856b0472 0xdd447888970222) (w 0x1da43b8876f0fe6 0x255456989b10ec2 0x2c822fac5f50422 0xa54208856d0a72)) (q (w 0x26c637287b10ed6 0x289e1f683f5020d 0x137c08887c909a1 0x93c3da82d11112) (w 0x1eac1ba89f50472 0xb464ba875d0efe 0x11c41d3845314cd 0x1ba4229c837061a))) (q (q (w 0x1b4c36d86d70fee 0x1f2610586df0d26 0x134c1d08cc10ecd 0x61c0f581ef0322) (w 0xdd44fa82390b9e 0x1d843a687690ede 0x82c4d887c905a2 0x7be1e185f5042e)) (q (w 0x1b3c38088eb0e09 0x85c10d81ef0096 0x18320f7c3c300fa 0x152c2c2834506fe) (w 0x11f425f8ae10a72 0x8342538a050f3e 0x1e5435384c90422 0x86e10b86e50892))))))) (q (q (q (q (q (q (w 0x11cc23d8a2515c1 0x125a168c5150992 0x11f44fe45f5869a 0xb443ed879f1363) (w 0x1a9c3ac82110436 0x85c3b586e50f2a 0x36406b85d28437 0x44416b82390aba)) (q (w 0xf1446a843d06ee 0x1a9c224821b0f5e 0x1ecc3b587590ef6 0x174e10b86e50676) (w 0x12ec512ca050eed 0x2cae3a78897094e 0x137c2c282b51351 0x64424984731792))) (q (q (w 0x282c25384bb0eaa 0x1d7c2248c73112e 0x252a5a0c20b0e4a 0xfa41ea4b458416) (w 0x93c4e182d7016e 0x2d145a043e9856a 0xb5c23b89b6977f 0x10f453081110b7a)) (q (w 0x1a8c3d08449136f 0x12ec406881b0f22 0x2efc28984c9042e 0x174c1058b2b07d2) (w 0xe9c20485f887d3 0x1b9c53389a50746 0x13bc1a6849105a2 0x1b5c3758897094e)))) (q (q (q (w 0x1b7c34986d30db6 0x174c108821707d2 0xd142ac88a685a3 0x31cc44b8a0b0982) (w 0x82c2e982d10e52 0xfa65c78a6685a3 0x10442b68541074e 0x1a9c3ca873d052a)) (q (w 0x1ecc3d8876b0eb2 0x1d822e9c2170dca 0x258a40dc6db139a 0x1e8a453c47d049e) (w 0x20d44e6ca05156a 0x229c1a24b2b8416 0x24d2453c4bd18e6 0x229e23e88a7130e))) (q (q (w 0x29825c7c20b1082 0xf144db4bbf8b7a 0x1e6435587b50892 0x13242538ab50f72) (w 0x2cac5c78513091a 0xdcc36549b78416 0x150453385f10bf2 0xe9c253856b0a76)) (q (w 0x1dc43b787f3112e 0x26dc39387650d3a 0x174c40d895515a6 0x7bc1e1807d05a2) (w 0x17c6203890085a3 0x2c49f46cb934a 0x15c42c985b109aa 0x308c28f400b9202))))) (q (q (q (q (w 0x2c24e847309aa 0x240420389dd068e 0x1ebc1e286cb0f3e 0x10ec3b587590ef6) (w 0x2c2798b848017 0x127c3cf400b9252 0x13542e781870322 0x48c16b82d90472)) (q (w 0x2ad42c98689094e 0x15b4531853902ba 0x53a21dc411052a 0x1daa2b8c0e30106) (w 0x2c37287b10876 0xf0c168890d042e 0x2e0f7807d0416 0x2ad450286af0e09))) (q (q (w 0x85c3808897094e 0x12c36786f303df 0x2e1e1807d0016 0xb4618683071471) (w 0x1e9c4628a8d0f5d 0x10ee3bd87590ed6 0x53c12980830025 0x10f408882d711fa)) (q (w 0x32bc19d87af078a 0x1dac3bd84490876 0x85c38087bb0f66 0x254c0d4433b81ca) (w 0x3941578bb88353 0x104416888d28877 0x1a7c395877d0efe 0x173e3a787810eea)))) (q (q (q (w 0x1d6c3ae841114f1 0x1044168856e8d5f 0x1aa43cb87b50d97 0x1a9436587aa9253) (w 0x24a41e289430f26 0x112425386af08ae 0x4445114457912e 0xf144a184411066)) (q (w 0x1d7c3d687b706ea 0x179222bc5cf08ae 0x25a420f841b09ca 0x32944358bbd0b0a) (w 0x1dc43b7876d1822 0x1d9434e87610ed2 0x231421d84570e4e 0x6a4145441b81ca))) (q (q (w 0x227a0d4c2af11ca 0xb4644b841105a2 0x1c1c0d4841f8e0a 0x1a5437786fb0de6) (w 0x834105841b0096 0x2c19d80e50422 0x6a60ce83c300fa 0x42220dc07303f1)) (q (w 0x282c64b857707ee 0x31cc20f83f7855e 0x1bec37886f30e0e 0x243c02586950dde) (w 0x82c072833b0352 0xf0c03e8211041a 0x184a0d4c00b033a 0x53c47e82530106)))))) (q (q (q (q (q (w 0x1ebc07c811105ae 0x1eec3b5877b195e 0x3e607282170e02 0x1b0c382841108a5) (w 0x1bbc37d86f30dee 0x82c487804b0d2a 0x1f400581a901f2 0x3e4486819d0786)) (q (w 0x6741e1800b0352 0xc3a005c07d0416 0x13843ac407d852a 0xbdc33d40f98eae) (w 0xcee17b86888353 0xc4c0ae81a90756 0x22e4656441f85ba 0x57419d443b83e6))) (q (q (w 0x1ecc3bd844903ba 0xb741e1841f042e 0x107e17b867e8677 0x19c4229ca050d09) (w 0xbdc33e445785ee 0x15d425381a908ae 0x107c640853918e2 0xb74664830f051e)) (q (w 0x57417b868e883f 0xf0c16e841f0626 0x19c4229867c883f 0x57425384bb0352) (w 0xbdc5a981dd112e 0x57442e41a985ba 0x6a417b8b530d1e 0xcec1e1841f05ba)))) (q (q (q (w 0xcee1ec868c8353 0xf6636d82950efd 0x107e36b82950eb9 0x107c526829514b1) (w 0x115e2e982dd061e 0x173e664833b061d 0x1ee2357c2dd05ee 0x1abc361c6eb00fa)) (q (w 0x109440d46af85ba 0x1dc2365c20b05ba 0x1b2c3dc86eb11d6 0xf0c0d484570d5e) (w 0x31c437e41a98016 0x129c1d588f70e02 0xa5426f87050aea 0x1bfc187858b051e))) (q (q (w 0x320422481f10a72 0x1bcc37b870703de 0x12c34a86ef0d9e 0x2c16e83c30352) (w 0xc4c0ae8b368353 0x7c61d5868883df 0x25b222bc80b0de5 0x101c357c673167e)) (q (w 0x1b2e37b89010606 0xb74365807d0e09 0x1bc451a407d8d9e 0x1b2c4ba87048d97) (w 0x82c10b87011026 0xbe402586cf00fa 0x1f60d4800b0786 0x1f20d4c05f1509))))) (q (q (q (q (w 0xabc5f446cb921e 0x78462d46f181ca 0x2f5c0fa89d7061e 0x14442fc87fb0416) (w 0xe9c1d587010746 0x137c37887050a82 0xb742248c810b16 0x39437d86ef0d2a)) (q (w 0x1f234ac6f30dee 0xfda37dc00b0de2 0xc0c357485d9026 0x1bec38284110dee) (w 0x1b2c02586950e0e 0x1f4005819d0786 0x1f609088fc8017 0xd4a34ac15d1515))) (q (q (w 0x169c2df85e5077e 0x16fe25484b30b42 0x2ad41da83b105be 0xa54208874f061e) (w 0x1b2e1c488cc8d5f 0x23541e283bf0a85 0x704274837b0a87 0x32042c585eb0c2a)) (q (w 0x16842dd8b7718b2 0x1a6c3a9875f0892 0x70c609437b8e9e 0x17ae3eb88cc89d3) (w 0x1d7c1bd81bb18b1 0xc2414883ab06f7 0x1b2c2af82bb0096 0x290c1e1800b0bd6)))) (q (q (q (w 0x18341bf8a0a8bd7 0x14e42c586cb8aee 0x1dec64084490df7 0x14e436548b98f2a) (w 0x162c365c1c30376 0x11241718c590b12 0x1a6c3a987250ebe 0x231614782910e9e)) (q (w 0x18e458d86fb1901 0x47c64746fb8c6a 0x23365e3814b0242 0x5fc0e181bb0df6) (w 0xb8c4f38c5902ca 0x2c0ce83c30576 0x48408f8c4c8df7 0x2f6c475cbc70296))) (q (q (w 0xa4446289c10df6 0x2c15d804b051e 0x17ae2f5819d0786 0x2f6c37dc74b11d5) (w 0x2c2f587d711d7 0x44441c45eb833a 0xeb43138bc7119a 0x17ac36b86eb05c6)) (q (w 0x2c0ce83c30576 0x1d7c22481dc8bd7 0x1cac5aa48398e9e 0x114422a87750d3e) (w 0xe9c47581dd0892 0x1156183830d1072 0x30f411c85310eb5 0x176c29c8755133e))))))))) (q (q (q (q (q (q (q (q (w 0x2d042c484bb0eae 0x1d64224889705c6 0x233610b874f0ebe 0x25c081814b18d1) (w 0x10a4505806d0136 0x1dec64085390aee 0x281431d409b8c7e 0x85444b84a70976)) (q (w 0x1b40a580968207 0x26c0818bc1178e 0xad410a82170416 0x115446689c105c6) (w 0x2c15d804b0bd6 0x674475819d0786 0x1124171898c8207 0x1b6c37586e508ab))) (q (q (w 0x17ac10582170206 0x19ea081c00b0786 0xeac36545eb82ba 0x16242c582911382) (w 0x1a0c336867b18b2 0x574147868f0ce2 0x207415d8313061e 0x19ec0ae85348d97)) (q (w 0x2e0c25384528a6b 0x5743388689112e 0x82c2c581dd09be 0xe9c3e24453842e) (w 0x45c51d8c5d077e 0x1e6c3a487810d1e 0x84429a84530d5a 0x20745a986cb041a)))) (q (q (q (w 0xaec02583c30206 0x25542e941038016 0x114e3af841f0fae 0x185426d83710a85) (w 0x70c0dd85bb0f56 0x316414a817f0372 0xb8c640848b0522 0x2f5c65f85a68a6b)) (q (w 0x15041d187fb0bca 0x1b4c37483a7053a 0x122c26f85350d26 0xf642248c810b16) (w 0x268229ac2e30fae 0x272c1c185b70322 0xe0e3cd86ad0dd6 0xaf421f839b03e9))) (q (q (w 0xeac1d38383057e 0x8f41e285248707 0x259443187b70a87 0x27f423980c50282) (w 0x11144ad87a50a26 0x1ecc1c18443088e 0xc3c25382df0756 0x1e043dc8295156a)) (q (w 0x14d437586ad0e92 0xaec025810308a6 0xe0e0ce83c30016 0x1ee222ac20b08a9) (w 0x2b4c40d845512ea 0xe0c22ac20b0ba6 0x2c15d804b0206 0x57434743838786))))) (q (q (q (q (w 0x207422a85cf0626 0x12c1e181030706 0x13aa081c00b0576 0x1d6c30a84090a8e) (w 0xc2415185bb08e2 0x157c2be828f0522 0xb7c39287530d36 0x14e4275875a8707)) (q (w 0x59464986308a8f 0x1c943a783830f96 0x14e427543838eb2 0x32742a385948b77) (w 0xe0c15a8c968b9f 0x173c22f845d0886 0x15da1c1c7250e9e 0xc3c14782a30a8e))) (q (q (w 0x1c9422f8a0b0706 0x1b5c33d874f0b9e 0xe9c44843838d2a 0xa4418485a708e2) (w 0x174e64986348a8f 0x27042a3831502ca 0x1a7c3ba82df0576 0x9ea13cc2790e56)) (q (w 0x10f230ac1f3057a 0x17940fa83bf0582 0x17c4238468f97ae 0xffa365c3090be3) (w 0x1a3c40dc323064e 0x169c23783a3074e 0x324c31c468f8b42 0x5940be81890d1e)))) (q (q (q (w 0x270436583150c2a 0x18e613c82df0576 0x1ebc431c4f30f51 0x137c27581330756) (w 0x32742ca85970a72 0x9e613c86390886 0x4640dd80d91591 0xb142ae85250236)) (q (w 0x18e611e83c51112 0x174c31c8c930c81 0xa8e15d89c10546 0xc3c0b2828f0522) (w 0x1a3a13cc2790626 0x151c18a86150312 0x16ec34545d385be 0x1a2a448cc9d0b2a))) (q (q (w 0xa3c148893d0c72 0x224422185d3061e 0x19fc341866d0cee 0x189a13cc69504f2) (w 0x1b2c18a81651926 0xeac5e986e28ba7 0x325a365c4df0266 0x174c372830f051e)) (q (w 0x1554221845f0756 0x19c436585930b2e 0xe0c4e082790db6 0xf0c00582bb0d2a) (w 0xb845034279833a 0x118c33d855502ba 0x327c40984431376 0x1c9436b87590b9e)))))) (q (q (q (q (q (w 0x1cf43e243838e9e 0x17c2231c6a70f2a 0x291c3bd45558616 0x16bc12b87a68b9f) (w 0x17c610886388ba7 0xa8a2e9c5d30f5d 0x102464842a3856a 0xe9c35487410f2e)) (q (w 0xa3c186893d08e2 0x16bc12b86868c73 0x18e418845af8d16 0x17c415185af02ba) (w 0x173c108820d0aaa 0x8541c182bb1382 0x174a151c20b042e 0x137c275813310c6))) (q (q (w 0x32742ca85970a72 0x27042e782a30886 0x82c10b83830576 0xa8c36585c88547) (w 0x85c1c189c10b9e 0x6741e182790416 0xaec025800b0576 0x268a13cc1030016)) (q (w 0x1abc16f81910312 0x2ad41b0830f0c2a 0x85c4ba87588547 0x1d7420f82a30416) (w 0x1c8c34d87530dae 0x6241d389a28547 0xc3c30a82df0322 0x1a7c3bf83d9156a)))) (q (q (q (w 0x1aac2a343838eea 0xf6614a87450f32 0x624347848b1001 0xf6418a861502fa) (w 0x10442b643d985be 0x137c0998993052a 0x151e2ca85970a72 0x2f5c0d987d31325)) (q (w 0x16dc30284b9139a 0x1e643a282910b42 0x26ec1ac87b10d56 0x110c1ec830f052a) (w 0x9cc16241b38a8e 0xcec0d981bb03e6 0x151c22183d9061e 0x1a5415183ab0706))) (q (q (w 0x164c46e86e48367 0x1fdc37486cb0756 0x6ce15181b30db6 0xe0e3bf89750ef5) (w 0x1d143cc86ab16a9 0x10441ecc4090746 0x15561858471074e 0xa5423883a707b1)) (q (w 0x12e44e643d9861a 0x26ec3028cb106b2 0x1ec434685b708ba 0x249a25cc7990d56) (w 0x18142fc84b5077e 0x1cf453385b70746 0x25d41d38bfd0d4e 0x82c25c8411156a))))) (q (q (q (q (w 0x574108820d042e 0x110c2aa83d90622 0x85c10583830a8e 0xe0c3e486e48707) (w 0xa8c4e081b3042e 0xf0c08182790576 0x40e00582bb0096 0x26a20d9c4bb180d)) (q (w 0x137c27a85871416 0xa8e37d864484f3 0xb8c40e875f00ee 0x1cc0a78111058e) (w 0x8e4145818703ee 0xe0e15780e50512 0xa8e17182a31039 0x1dec474809b0d11))) (q (q (w 0x1b1c289409b8f66 0x4440a7802d0136 0xa2c1448239058e 0x6e464282af01ca) (w 0x854151899f058a 0x8e41c1820b042e 0xf0c15780e50512 0x26e081800b033a)) (q (w 0xa8e2c583a30c19 0x28fc0908ca10025 0x61c0fb8073029e 0xa9c3a580e50516) (w 0xb1a1c1c2e3103a 0x61c11c81f70432 0xc3c147828b0512 0xe0e072838307b3)))) (q (q (q (w 0xe9c22384450bc9 0x1e043af85a70aaa 0xb8c356879b0e92 0x294225ac211041a) (w 0x1d7c3ac85650822 0x1dea25cc74f0eba 0x1a7c395877f05a2 0x144423142d18eea)) (q (w 0x17441d385410746 0x1124640858b09be 0x20da168c20b05a2 0x15061058471061a) (w 0x111441b84331951 0x10ce2088541088e 0x1d243c087b90f66 0x12e416886ad0f36))) (q (q (w 0x85c1068211096a 0x26c07283830416 0xaec025819d0786 0x15ba04dc1030016) (w 0xc241da83b10b7e 0x12c2168c41108e2 0x14e426f85690426 0x111c22285950b2e)) (q (w 0xb4620882d10886 0x1d5c1c1c9e31201 0x39434a818b0cf6 0x21743ac43b18e4a) (w 0x1c941d8820b042e 0x242c3d743b181ca 0x12c63bd86891112 0x19fc3bc89e31289))))))) (q (q (q (q (q (q (w 0x17fa25ac2af0e5a 0x2f7448581211942 0xb1c25884b51112 0x1cc0a78111016a) (w 0x1a540c581f70756 0x8e414581870576 0x12d607282af0512 0x444160841b029d)) (q (w 0x184a258c2e10962 0x53c47e802d17ca 0x1eec25882c70222 0xa2411c828b030e) (w 0x12c610b80e5055e 0x217225cc72d10b9 0x1ec56445478e76 0x7e4269811b0232))) (q (q (w 0x151c0e183750596 0x8e41458187121a 0x83410582af0512 0x82c25884b90422) (w 0xec607283b1096a 0x11c2168c2df05a1 0x110c258c56d0612 0x13cc2c985970a72)) (q (w 0x1d5c20882d10eb2 0x1c8c34d87530eba 0x32842fd42d18e9e 0x53c51f8121150a) (w 0x7dc0f980730372 0x62c3d3828b030e 0x12d634482a701ca 0x53c51f81210c3d)))) (q (q (q (w 0x32840c381f700e6 0x1a1c15380e50516 0x14a429087b48973 0x26f423985390472) (w 0x394346845f1792 0x1044258456589e6 0x165c29c84430aca 0x12d425c84f30b26)) (q (w 0x62c1ec82d10756 0x3192168c0e50d2a 0x32a42ca85f90a72 0x110c2238445060e) (w 0x1d642088541106e 0x1c8c34d87530eba 0x12c610b820b0e9e 0xa2225ac30b17cd))) (q (q (w 0x137c11c85931372 0x17ea25cc133133e 0x23f40168a8517ca 0xb1408881b9029e) (w 0xa2c1448239058e 0x1e9c2a0c2a701ca 0x104425a84b90acb 0x3943dd87b10ef6)) (q (w 0x4cc3d544b5842e 0x165c26f89710efe 0xc1c2aa890d0886 0x1a9421944b98416) (w 0x1eac3bc87390f26 0x106a219c4b90416 0x444146814f030e 0x70c4cf82c90472))))) (q (q (q (q (w 0x106c48684328837 0x82c25884b50972 0x26c1d880e505a2 0x12c0ce83c30206) (w 0xdea04dc00b0576 0xc3c3ac86d70522 0x1eb422487788207 0x1e9c0e18c5885a3)) (q (w 0xdee1d586e50f66 0x316414881bb1171 0xeac37287b30d4e 0x40c4e0837b0992) (w 0xc3c147855f0576 0x231436b410385ba 0xa440dd82a286f7 0x1e4c35282d118b2))) (q (q (w 0xa8e18786e30f5a 0xa8436985a30ba9 0x6040528273035e 0xb240f9807900f6) (w 0xa860e187d3133e 0x14344a784a71449 0x162c245860c85a3 0x1124640817f0376)) (q (w 0xec6187829118b2 0x14342538a051019 0xdfc28082d10762 0x13bc23989ac8763) (w 0xec42868bff094e 0x140415182bb09ea 0x1b1464b42a385ba 0xa8415183b19416)))) (q (q (q (w 0x40c280837b1382 0xb74077830f051e 0x1eba081c55f0576 0xdd411c823d12f6) (w 0x7ac57c42a3933e 0x86c3d7823d158a 0x77418682a30f4e 0x1dec3ac84491382)) (q (w 0x85c15d86e50f66 0x1b5c18688cc83bb 0x28143ce421b9072 0x1b8c44b84a70976) (w 0x273c26f82d08547 0x11e2168c7810efa 0x252c2698489177e 0x8f416883750266))) (q (q (w 0x8e40c081c30416 0x25ec46f86e685a3 0x1b6c375837511aa 0xa8c4cf823905a2) (w 0x152c24042a38436 0x325c2bb8b831792 0x31cc15a8a0b04f2 0x109213cc2dd0f02)) (q (w 0x1eda168c20b05ba 0x15dc29c854b09d6 0x31cc15a8a0b192e 0x2704105827905a2) (w 0x25045e442798576 0x129c27784df069a 0x112444b8c730b16 0xa8c13c86db0dd6)))))) (q (q (q (q (q (w 0x82c10b81dd0436 0xaec02582dd0206 0x1b0a081c6f10786 0xb7422984550a6a) (w 0x3941538be883bb 0x12c1e1810303ba 0x40e04d800b0576 0x223a0eec15d0729)) (q (w 0x19ea10dc58f09ee 0xc0c34342798606 0x31c43ed86848547 0x7bc5ff855708e6) (w 0xa8c10d83030ce2 0xa3c13c89c10542 0xf0c0778695061e 0x7be2af82dd0576))) (q (q (w 0x7bc13cc0e507b1 0x1d620f7c2dd0786 0x1dea150c725148e 0x223a168c7a70266) (w 0x163c16884f9056a 0xb4615d89c109be 0x134c3d784731011 0x267c1ba8239047a)) (q (w 0x1e9c3bd86e50386 0xb7415082d10a22 0x31cc51a42a18416 0x32cc3d742d18416) (w 0xc3637285430fb6 0xb1414781eb1589 0x1ebc5ff823d0436 0x1b94186847315be)))) (q (q (q (w 0xaec4e081130ef6 0x1d620f5c21705ba 0xa840f5872505a2 0x151c3d341eb842e) (w 0x2c242a087ba8437 0x4440a7802d0436 0x85c105841b058e 0x39414482390516)) (q (w 0x12c0f781eb055e 0xb61e182dd0576 0x61c0f5c0cd04fd 0x8f45658ac483df) (w 0xa8612d85308437 0x1b2c09989750f55 0xb46105885709be 0x82c36d89750efd))) (q (q (w 0x1b5c4ba875c861b 0xb46105830d05a2 0x134c29c88c30f5d 0xdd42b6821b0472) (w 0x104414a81c3133e 0x1d643d3877b0dca 0x85c16e82d10f62 0x774181868885a3)) (q (w 0x1a9c3ca873d0822 0xb4408987b10eb2 0x44e108820d042e 0x1a9420881dd0545) (w 0x1eac3ab87390f26 0x1eea0eec20b121a 0x39420d81dd0aca 0x83410b82dd0226))))) (q (q (q (q (w 0xf0c15d804b0422 0x2c04d8103005a 0xc0c19d4113833a 0xb7434a830f04f2) (w 0x26c081802d0226 0x2e005819d0786 0x404505806b0125 0x1ae1d5875a805b)) (q (w 0x168a049c3ab1051 0xfcc2c8409b8236 0x4cc26984df08e6 0x1dcc3a88c3b0386) (w 0x4cc3c341018a9e 0x1444081c4df09e6 0x1d4410582170f12 0x44e00587730d7e))) (q (q (w 0xb745ff899f0f0d 0x77615d86bf0b26 0x13dc2538a0b0ae5 0x4cc3c487870a12) (w 0x11cc0ee84df0206 0x13ac2a1823d0a72 0x30da0eec6bf0e62 0x281423984a70542)) (q (w 0x134a150c5490fb6 0x30ec0e181010aa6 0xa843c28cab0f0e 0x1d8c0ee878b0a92) (w 0x1b743b986bf0ea2 0x7762798bfe8203 0x70415e86bd0b45 0x16d40b3807703ea)))) (q (q (q (w 0x18540c78189030a 0x21d418782e105be 0x1b74080878d0ff2 0x1cbc350878301de) (w 0x2c35f87510ec6 0x1cc41c141018226 0xa8e05485928543 0x17e423b853d0a3d)) (q (w 0x16841d483a50b7a 0x1e241098b7d030a 0xf1415184df0206 0x1cbc35087830f16) (w 0x1f42109c78d0d7e 0x2f241a6847316fe 0x165c4ec845f0f0a 0xaf63a887310b26))) (q (q (w 0x1e245be84af0f09 0x84c15e84df0206 0x1e1c34082a10f1a 0x62c16e82e105be) (w 0x1afc3a8876307b2 0x1e12081c0e50ee6 0x40c080418b8e7e 0x406005819d0226)) (q (w 0x6e43c381a9029d 0x267c2398111019a 0x150c446855d15f2 0xb8c3b183c5047a) (w 0x252c3c241038ee6 0x82c10b8cbb0f12 0x1f6a089c6dd0d7e 0xf7c2de878508f6)))))))) (q (q (q (q (q (w 0x6ec14887870b42 0x31643eb81b90386 0x1e0c081878b0226 0x1d4417187630d42) (w 0x299a081c6dd0d7e 0x85441d81670b6a 0x2bd457989328353 0x6a43c3847d18e6)) (q (w 0x1e2c5a28785130e 0x82c10b821b0f12 0x40c3fc8cc30622 0x1e0c0ce80ef0dba) (w 0xb8c15d87630d42 0x1d4408087730f1e 0x1832081c00b0d7e 0x14ec4358587089a))) (q (q (w 0x7b421a83a08353 0x137c57c82c70b16 0xb8c03a8bc90472 0x11cc41a84908377) (w 0x6ee105834d0376 0x1e1423e824b00e9 0x1e340d4878b0376 0x1e1c3c48c7307ee)) (q (w 0x82c10b820d0422 0x40c07282790836 0x1cc43508783033a 0x1dcc35f87510ec6) (w 0x2c080878f05c6 0x4060dc85de80eb 0x27940f9843b0f0e 0x1d443c284810322)))) (q (q (q (w 0x1e1a081c78b0ec6 0x1dcc3c583c5048a 0x10ea0d4c7630ea2 0x1572080c1f30202) (w 0x6a20ddc27304ee 0x95a0d4c7310b62 0x16c43c3421385f2 0x1dcc39881a90426)) (q (w 0x27940c541a98ea2 0x1afc39887870906 0x62e3c587510ec6 0x44e3b181130ea1) (w 0x138428484a713f9 0x120c0c582138f12 0x1a020c5c6dd0f0e 0xc3c16e82ed14ca))) (q (q (w 0x4040c381bb162a 0x6ee3b18773078a 0x269a10dc2b518e1 0x16041d4830f0522) (w 0xad42ba42458a12 0x86c3c48245094e 0x11cc28f85390a7e 0x40c1e2818b0376)) (q (w 0x44c39786a10f16 0x1d443b981a90f1e 0x40e3b186dd0d7e 0x132c09188330b15) (w 0x2e840f9843b05ba 0x84a0c5c1910fb6 0x10ea0ddc7310e7e 0x1e22109c8d912fe))))) (q (q (q (q (w 0x133447084df129e 0x62c3c281bb08e6 0x44c39787831876 0x1afc3a881a90f1e) (w 0x4020c5c7630dba 0x4060c887db08e6 0x1e1c080886d0f09 0x1d4408981030316)) (q (w 0x6743b186dd0d7e 0x40e00580750df2 0x110c2b582f9110d 0xf1449a8943094e) (w 0x1d8c398878b0906 0x32d2089c7870ea2 0x1e1c0898c5308e6 0x17e20c5c20b130e))) (q (q (w 0x2d1c53384cd09ca 0x15bc2b5840b082a 0x1e3c51b8211041a 0x252c3c289870316) (w 0x1a843c187871876 0x1d443b987310e5e 0x85c3c4820b0ec6 0x15ac49b851e8317)) (q (w 0x229c3c5853b078a 0x1e3c4a58785130e 0x85c3c4818b121a 0x1d443b987310416) (w 0x44a0c5c78d0ec6 0x1e343b9836718a6 0x14a42c941138ff2 0x13340dc84df05aa)))) (q (q (w 0x6a6239848309a6 0x44e3c38c3b0226 0x16d465c807702cd 0xbac34081850246) (w 0x1e14089878f05da 0x211c0c381910312 0x3bc43a830f05ba 0x1e343a886a10f06)) (q (w 0x44e36e87f90316 0x1d8c3a881010f09 0x135401f41678316 0x1e2428484a7093e) (w 0x61c15184df09e6 0x1e3418782dd108e 0x1afc36e81670316 0x7f)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,163425615864559321056148537350),(5,864786796235202625),(11,12483739734),(13,168796670681530297930579542634284970106886),(21,8523269561548874842287),(22,41376623132063432839050819002206109835),(23,138551351525462),(31,344406966158688358862375382653572280229944),(37,12886425686),(38,16980476089),(40,132506990272657),(41,30225912776728251994562600),(44,112163810410637),(45,7158129430351393734795),(46,96768768655499),(47,129207784038539),(49,129207784136843),(53,133048558297185),(55,66498447197151379519078544),(58,864786796234940475),(62,707149264204210315),(73,657601420891922529),(77,1002758937318790204283200618502),(81,1094503917570801798),(83,205517995937372217347250667526),(84,16443097184),(87,846779546229465235),(94,5755816532299695390737),(97,527418073891008798754985894024),(99,12685074598),(103,1139547611030438076),(110,517972787932512298),(124,1080992561818869838),(128,4766829294793668487571369462464559),(129,9187343339903048163393),(133,128103306305670),(137,5030616995679339066632590131208239),(138,9335137998012866330781),(146,846779546028187787),(153,3984978655114472939567),(154,139102986404025),(179,41210834805098191459300041729428086831),(187,12953297049),(194,1819509227992186914),(197,614074780309683227181913088047),(203,10846928735012546469894),(204,869298093987381327),(205,102265320087638),(206,105564794527897),(212,76473192189272273426669642),(214,96768768688143),(216,891353100192596835057327996998),(217,9187564043223495532694),(222,264949393987743655112111964166),(228,163425616307353245215308726278),(229,13724936103721805086776),(238,9335137998015013798062),(242,76473708774667528610521120),(245,83016886444070),(247,91819354816567),(248,1080949678986092572),(263,1121528264047132851),(265,1146426399917215049274672059819030113338735957998183727110),(268,87970996772879),(269,1121530463808970905),(270,2292159902540046336915621328330786),(271,55313890563351764820819982),(272,544992186337779753),(285,1139544311220076727),(289,75264524651099022461124785),(292,101167351906451),(300,1099011912359174291),(358,9003105606937211265195),(370,517972787932577842),(377,106115422748829),(395,8523265060698026549423),(411,12064621030353373036610),(413,9150404801458388541468),(424,103908211294240),(425,98531217830747915955060808),(426,15436677319),(427,13423403142),(430,108807751488354105707266086),(435,127008761258150),(439,128102769434758),(446,13691871370),(452,4612194960923368480800),(453,127008760971415),(455,129207784546474),(459,138554573168781),(472,9187564028380759654553),(481,1425454),(485,9298023757610289201184),(486,1139544862318485597),(487,102158438020457321854566470),(489,16242082003),(490,14228807826),(497,702640713217089569),(500,16617317549040808164838406173130874914),(527,1116992768381034553),(536,139104530219186),(555,131953878376506),(557,2515266406971510306941989988876316),(561,72539681625894416395108392),(562,16913244316),(563,869298093920854161),(571,194620672491619),(572,194621209362531),(573,194621209395299),(575,68613440138143526198296711),(576,16242229475),(577,16242262243),(583,139101174210617),(589,128106460790951),(592,1044962122311188519),(603,76171476923422911161360416),(610,76171477306280015973630128),(628,3948044634570407501871),(629,4280162589091381600311),(630,74962440810706743259365588),(632,6715177846115918069792),(637,1135043453593067613),(638,75264635363083714307678358),(643,4464621020978478514208),(659,134156727894228),(662,136905506840755),(673,4243192539750297198647),(674,1675407238955417684),(696,720660613043462279),(717,14351864145614343323654),(718,106664910053514),(719,14499438098204019736582),(720,1747451633954258978),(721,14942159955973048975366),(722,15089733908562725388294),(723,1842027226129039394),(724,4464404830053214715921),(725,3186967),(729,3350811),(732,1134992874514612256),(733,9039422560108445917239),(734,3187043),(736,1139547611231617208),(737,1058442681200525451),(738,3350823),(739,4612231007314721300512),(741,1094503917570900114),(742,3350833),(747,5839020054),(748,3350845),(749,15705358563),(750,2028471242602572963435951522136070),(752,14647165200672710262850),(753,98410049232934),(754,15052993570294320398402),(755,3288653839),(756,121509726724252),(757,702614873418768417),(759,3187027),(762,463924643528040486),(763,1090003058870198351),(764,14942313105852063088706),(765,124804368777350),(766,1035908187906162790),(767,1089951383434608754),(773,133050571571297),(775,265738769448411174),(776,1080992560543703119),(777,1080944184179867760),(778,18438295717155611565482022),(781,702641815480746012),(782,1116972981198831736),(783,1053922586415644778),(786,134702725046426),(791,96217066496016),(823,132504641470601),(828,122408203798455938494070850),(840,131957099675745),(842,436884901942657053),(856,1085473625686147217),(859,139104597278905),(860,95667176087598),(864,563013181447299101),(870,436896998114123801),(927,75264524642109965886406809),(990,16644964472),(991,1117019159009239136),(992,1094503917638443206),(993,136902151209120),(995,1058448728514674830),(997,508942495779250208),(998,1080949679992873053),(999,101167351095319),(1001,481917598943272974),(1002,8965991420966902775942),(1003,562985691509096496),(1004,109962371203209),(1005,3800470679781707800623),(1006,869298093920878737),(1007,1139547611231568050),(1008,1139543212648317130),(1009,851266649557827642),(1010,80273610948694),(1011,80273610948698),(1012,1134987379708313724),(1013,864771402066083904),(1014,80273610948704),(1015,837749804301860922),(1016,819735405792378934),(1017,1116998272918667321),(1018,1040432131183337622),(1019,136351656386614),(1020,1116998272918749241),(1021,14315123807345938333762),(1022,136905506881689),(1023,103366643826827),(1025,6899852479376994861102),(1026,102814740168794),(1027,1085473625686343855),(1028,1139547611231699122),(1029,1080966171660509242),(1030,9298280537558256320614),(1031,9298028305192797995054),(1032,1121524407836917846),(1034,2028466290842674116885172300431366),(1035,1044962120432017583),(1036,1040432130981970062),(1037,5906292803),(1038,1134992872366907451),(1039,562985690770702365),(1040,8929061886975671803965),(1041,1089976668779077696),(1042,15503745190),(1043,544997684231585830),(1044,80273610948686),(1045,1053905541636317280),(1046,842269899086766219),(1047,132505715417264),(1048,139101174431901),(1049,16912711773),(1051,1085464275340427320),(1054,292764765259038737),(1055,6494024117452704669832),(1056,1990851),(1057,16174678125),(1058,132502963200105),(1060,5050857318948690364545306223632432),(1061,12550873242),(1062,16616688732438838669006218255830958086),(1063,247607956756593337525648572422),(1064,6973621448971180490896),(1065,544998782736703544),(1066,4612231017210728349721),(1068,91816133935174),(1069,133603280773274),(1071,55616491349509745386061958),(1072,132506721984687),(1074,563016481592983602),(1075,1116998270905163831),(1076,1085473625417711761),(1077,563016481593065532),(1079,463924642386993199),(1080,131947838431249),(1081,16107307086),(1082,544971292731113504),(1083,16106922001),(1084,544997684231733304),(1085,1139543212648317098),(1086,8670811983992216232071),(1087,139102985822269),(1088,1139544862318485724),(1089,1116999922856960055),(1090,517967838720778295),(1091,139102986403957),(1093,16980476124),(1094,517946946456313882),(1097,139102986403949),(1098,1121528813870317752),(1099,16175136817),(1100,134698295296056),(1101,684599925757370391),(1102,1135040155125456974),(1103,128101225529400),(1104,1139544860908855483),(1105,91812979466262),(1106,563012083009683516),(1107,73451135930705169413005488),(1108,7084252354570109820987),(1109,995414828352340162),(1110,1117025214578606280),(1111,211690075019395083),(1112,563003285641101329),(1113,16712007896),(1114,544999332425170969),(1115,4612231017210057261081),(1117,129204361674891),(1118,1121530462466408600),(1119,684627416971264024),(1120,12953452704),(1123,136905573728361),(1124,1094477526070542490),(1125,9335137998014409965762),(1127,14564253830),(1128,1094498968359362743),(1129,563016481593032760),(1130,563003285842837578),(1131,517964540790104090),(1132,2028466291749516060052333485178886),(1133,562985691307573277),(1135,100063276326966),(1137,7342524800849396482188),(1138,136905372786864),(1139,1116992773347090489),(1140,562999985160208413),(1142,8891875627465789669401),(1143,16443203754),(1144,563003285842771994),(1145,16309305554),(1146,136905506963639),(1148,1094503917638443208),(1149,693638465322098830),(1150,693638465322098827),(1151,7564079388915934544008),(1152,139104932790425),(1153,396364600662482969),(1154,1121530463943147736),(1155,563003285842886688),(1156,123314123386402266375880770),(1158,139104396075184),(1159,12550856857),(1160,463919145969901590),(1161,436899197539844125),(1162,436899747295928345),(1163,436899196600328218),(1164,563003285641101341),(1165,121502545149984),(1166,136905506832567),(1167,1139543762806857929),(1168,1121530462130856089),(1169,292766415130460189),(1170,1035929081647349934),(1171,463919145969926223),(1173,544997684231815238),(1174,130307362480202),(1175,136905506881729),(1176,950360688727310483),(1177,8670987639222433071242),(1178,1044962122311205058),(1180,9150666051479267770566),(1181,1121530463808970968),(1183,8523413684433464967302),(1185,481935743771099215),(1187,106115422896285),(1188,132506990280809),(1189,72844274349613949215236143),(1190,133606435250386),(1191,136905372827879),(1192,436884901674221593),(1195,1121530462130938039),(1196,1085473624947343376),(1197,299613227610234533880162254882),(1198,128654538793115),(1199,8633918497494601515146),(1200,128107668988056),(1201,133605831123122),(1203,103366643826845),(1204,123617277192009961460531234),(1205,563009333156601885),(1207,124806851911818),(1209,132506721984657),(1211,1121529913583386811),(1212,15089909585234157207586),(1214,102265051635847),(1216,133603012305043),(1217,75264635322574957228515506),(1218,97311141625888),(1219,132506654941360),(1220,9335137998014611202235),(1221,106115489857593),(1223,132502896590993),(1224,16644776141),(1226,136355079987412),(1227,96768768688283),(1228,544999332492271641),(1229,16617195862012337906097615151594356742),(1230,2434166482744992868098160277864488),(1231,481918149437308975),(1233,277330306866276256178097160226),(1234,4243215057748501389391),(1236,136903694680181),(1237,9187451394952519974969),(1238,468430992672743503),(1239,139104396075228),(1240,8966176093294126612654),(1241,1062978719844114637),(1242,414381199000723527),(1245,1139532215182966941),(1246,100617260572822),(1247,481939041164943371),(1249,136905506832571),(1250,436884902009831449),(1251,14905419598461042745378),(1252,8891812585319558627398),(1253,544965794837422121),(1256,396364601266618375),(1257,517963990832963606),(1258,1139516821147566234),(1261,12550750362),(1262,517963990832963654),(1263,139104932790456),(1264,134156727894203),(1267,562985691509030944),(1268,139104932823228),(1269,213862662848611),(1270,1085463728873414798),(1271,16617195862012337906097615703833329682),(1272,8965959894120512241802),(1273,76472675203001665288863776),(1274,1053945679448522926),(1275,1139547611097555175),(1276,14564253847),(1277,1121502422705299632),(1278,1044962122311057582),(1279,1139544862318362829),(1280,12282282134),(1281,15503646855),(1282,3837386685927263756335),(1284,1044962122311344322),(1285,1121515617918664857),(1286,1121502421899804825),(1287,562985691509096480),(1288,136905574121655),(1289,139104932921527),(1290,139104597278907),(1291,139104932823227),(1292,8670843516337842946223),(1293,842273746773524627),(1294,8597223194669492920470),(1295,128100017422374),(1296,136905506881719),(1297,102816619405466),(1299,8154420235271450837128),(1300,139104530170044),(1301,87970459901975),(1302,136128068501605072126751667837006543773702),(1303,1094478076094898330),(1304,139104530301116),(1305,9335174030110165246157),(1309,414381199000559645),(1310,74962367014719950362837190),(1311,720662262310920334),(1312,100062068129809),(1314,819741454247182390),(1316,100060860170257),(1317,16107618358),(1319,819734303528837174),(1321,100065222598710),(1322,1058448728716075162),(1323,1094503917571096746),(1325,131953609941046),(1326,1058448728715903115),(1327,98410317701146),(1328,14315123796898765725730),(1329,76471494611385897223389216),(1330,319903810177616488525434751692747020042287),(1331,14905419607257471377442),(1332,103916399575194),(1333,563016481593114706),(1334,925782),(1335,436899197137166362),(1336,133605831155925),(1337,792729752825897095),(1338,1058449279075868826),(1339,8966176092743431454914),(1341,14564352146),(1342,139104597278899),(1343,8633913992245169733770),(1344,14564352151),(1345,133603280773290),(1346,129207784259722),(1347,106115489857689),(1348,10201538649),(1350,4243233072696968011855),(1351,136905506963643),(1352,106115221553297),(1353,103366643761299),(1354,132506990420143),(1355,96218677100583),(1356,1058470169058599051),(1357,1121528264047395016),(1358,96216864923744),(1359,58639839069350577686372486),(1360,8633913992245169840270),(1361,131951059796047),(1362,106115489988753),(1363,12550791307),(1364,1121528813870129327),(1365,1040432681274695830),(1366,684600475714592801),(1367,102816619372694),(1368,292766414593564689),(1369,65289853522526062886723734),(1370,4464580493531110973495),(1371,6272586602631016144947),(1372,1040450824424702118),(1373,6789122481387425939592),(1374,481917599077490714),(1375,1139544860371943580),(1376,122408351372412926619615298),(1377,136904767873113),(1378,517946396499173414),(1379,4169256924873861890073),(1380,3652653506969536118790),(1382,127008760782983),(1383,102816686727329),(1384,100065759912075),(1386,873799495061913738),(1387,1035927976296177703),(1388,1098993769745629280),(1389,84122774093914),(1390,522480785875066930),(1391,139104933011682),(1392,136905574211810),(1393,131954281029696),(1394,16107700288),(1395,131954280882240),(1396,463901001410535438),(1397,1080969470195392576),(1398,7084112727590109184032),(1399,702630267789516861),(1400,842258351731556438),(1403,76473302905767705686171712),(1404,562985691509047338),(1405,8855094756801476567119),(1406,837758051645251642),(1407,102264245854266),(1408,7158183480145401471146),(1409,133605830893746),(1410,864787345521631296),(1411,864749957629435968),(1413,106664373141647),(1414,94011398602766),(1415,105561237168192),(1416,864770299802542144),(1417,127008760971398),(1418,127008760971407),(1419,1035933472713662528),(1420,1094503917638443174),(1421,1134986277444886544),(1422,105560029061184),(1423,12550873258),(1424,1139544862251368636),(1425,127008760971335),(1426,12550873249),(1427,14832787602),(1428,1099011914573693074),(1430,12483428410),(1431,133048558166033),(1432,657604719695413345),(1433,85221144526906),(1434,85769491062812),(1435,131951865110556),(1436,131947905630287),(1437,16106922074),(1438,1116976276981891161),(1439,837755298839748666),(1441,1139543212648366256),(1444,16107307105),(1445,79171347497039),(1446,9664471130),(1447,83570467807256),(1448,136349106503777),(1449,138548934877277),(1451,1139547611231781052),(1452,136902151200928),(1453,106115422748825),(1454,2028466291749516073564784185065478),(1455,83569393467409),(1456,56825417187140972093505674),(1457,842261101517365390),(1458,1058470169796796554),(1459,1058470170803527855),(1460,1080947483117035607),(1461,68725718564893),(1462,1179734),(1463,1966224),(1464,12953460911),(1465,1040455770549117063),(1466,1121530463741853880),(1468,1053944579198673062),(1469,544997684567400496),(1472,1139516821147680944),(1474,139104932954299),(1475,1053945129558458539),(1476,1139544862318485692),(1477,481935743771074586),(1478,97311141593120),(1480,544999332425162777),(1481,72846525446946367144100034),(1482,16617317549040808312412358762807287842),(1483,517972787932479526),(1484,414381198463688733),(1485,1121523865061171383),(1486,84122774093878),(1487,136349643120727),(1489,16644243545),(1490,83569393999950),(1491,134702523932838),(1492,1053925882802675799),(1493,1089954680358510679),(1494,1080947479962837016),(1495,134702523932822),(1496,134702523932833),(1497,76472675504782428916056208),(1498,12617998483),(1499,127555698098265),(1500,102816686727318),(1501,436899197607362634),(1505,7969822190145430036616),(1506,1139545409590984898),(1508,129758144512204),(1509,14564303000),(1510,100617059221639),(1511,132506721837201),(1512,16617195862012035674642712044056494086),(1514,517972787999858726),(1515,963145159215540232415275663375),(1516,139101174423728),(1517,138548129792097),(1519,85771571437596),(1520,106115490046128),(1521,468430991934480422),(1522,12349530259),(1524,103916198355094),(1525,1094498966211616915),(1526,73449327915567977048694848),(1527,7084252339176946802713),(1528,1117024664487215270),(1529,16107561103),(1530,85767141941275),(1531,792729752423284875),(1532,134156727894237),(1533,106115490046112),(1534,8121000024),(1535,1062978719843827886),(1536,12953518237),(1537,7158165463547801387146),(1538,136904768463032),(1539,1121523862913605782),(1540,1135039063265132714),(1541,63228361768982),(1542,133047350132758),(1543,481935193411280922),(1544,1135040155125456982),(1545,481939042305957930),(1546,15571148995),(1547,1094498966815842487),(1548,522480785270988887),(1549,9298249016208954138736),(1550,1094503364929478830),(1551,1094478076094898346),(1552,896317493198766215),(1554,123314603015258981706301506),(1556,1040432681274720431),(1557,73448811145479500027363354),(1558,544983387358937113),(1559,517946396499173398),(1560,139100771729562),(1561,139104932995265),(1562,9187564043226314096814),(1563,1139547611231748280),(1564,8486340006664909479994),(1565,7181434955),(1567,1139544861982597307),(1568,468430990793433135),(1569,544988887400054809),(1570,8928908745346887942176),(1571,702641815480746077),(1572,684626314707345437),(1573,8633913992795529527434),(1575,139101174431904),(1576,96218677297287),(1577,139104530219195),(1578,508942496047685664),(1579,265742617134940179),(1584,134703195054263),(1585,76169041687463665823301664),(1587,106115490054177),(1588,623985859804967667872587481233),(1590,9298248950786871181368),(1591,4612231017210728603704),(1592,1121530463808970936),(1594,1085464274400985130),(1595,8892375547365393129528),(1596,1035927981665935530),(1598,131947905597519),(1599,133605830836370),(1600,563013731606028348),(1603,132504104624303),(1604,1116976276981907488),(1605,139104530170013),(1606,436899197137412125),(1610,87971266150423),(1612,9335043381186522202265),(1613,47283362340893),(1614,1139547611231649980),(1617,2028404386284037923464322595741730),(1619,1116998821265514582),(1621,1139547611231772903),(1627,1035928531555958937),(1628,56522963956926130497527822),(1630,8966135534505979953305),(1634,689133765914607694),(1637,689133765914607702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be20ddc47d18a5 0x1cc65c403f807e 0xbb4340812314ca 0x1e3c43a830f05ba) (w 0x62c0898167007e 0x1b74081878d0ff2 0x1d437c86bf033a 0x243c37c403f8016)) (q (w 0x2e0058075007e 0x82c1d5894b0e35 0x70c01fc19103e6 0x1d636887130dda) (w 0xe9c03d81ed0425 0xfc0e283a10746 0xdd438786970e2a 0x1d40c8870d0e22))) (q (q (w 0x1b443898717162e 0xfe38c870d0e1e 0x267c4e581e70035 0xf1411e88d50882) (w 0x100c1a3893e8037 0x26a03ac0cd01c6 0x23c4177409b8232 0xb2421f81e70896)) (q (w 0x180430185d90136 0x2c3c4e8801b08f2 0xeac38d873f0e3e 0x1c5409984d308e6) (w 0x1b4438587090d2e 0x1c3438883750e1e 0x6e35981c3091a 0x1c34385873f15d5)))) (q (q (q (w 0x44e26f8b848207 0x270a0b3c473099a 0x59c39088d5077a 0x1c641ba81030906) (w 0x53a0b3c70d0e22 0xd1c088893f159a 0x62e1e289dd0882 0x149c2978a711565)) (q (w 0x15bc2b4828f0a72 0x62c38e89fd094e 0x1c341ba870f00ea 0x2362109cb0f0e22) (w 0xe9c4a182458746 0x19d417d81a884af 0x95c224844b0e42 0x84c23984d3038a))) (q (q (w 0x59c38f8b0f13a2 0xdd401f801b0dda 0x1a5c38a819d0e32 0x1c3438786b30e26) (w 0x13aa00dc00b0e22 0x185201fc9a51586 0xb9c2d381b7036a 0x180c39085391902)) (q (w 0x1c7423d8adf15c2 0x132434b8715007e 0x129c3ed84730322 0xe8201fc6d1140a) (w 0x180c2d2881500f2 0x11ec1df83c701b2 0x12b44d283ff0806 0x281401f871f161e))))) (q (q (q (q (w 0x1c2434b87150fb6 0x1c5c264870f0da2 0x1bb4388870d162e 0x2c359801b0e26) (w 0x35c40a8bba807f 0x1014207840901b2 0x8920b3c3c5134a 0x32042c281e70a0a)) (q (w 0x1c8429c85cd0892 0x11ec56f8ae10c06 0x11cc0da81670e3a 0x4041d687db140a) (w 0x1c3c36886970e2a 0x40626487110e1a 0x18041d080790b45 0x36423d84ad17a2))) (q (q (w 0x100c3ed8a05078e 0x1c7c58789a507fe 0x1c2434b87150202 0x1324388870f0da2) (w 0xfc3868b170e2e 0x2c3598713033a 0x150c38e403f8036 0x2ffa080c47308fa)) (q (w 0x4220b3c70d15ee 0x14ec064871d14ee 0x15a427a8b93051e 0x27f42538bff0ade) (w 0x59c39083ab0e36 0x40c38f8b0f00ea 0x1b4438586ed0202 0x406388870d0e1e)))) (q (q (q (w 0x112c2ca87e30ce9 0x2baa0d4c57d0886 0x253c57541e793ee 0x10f408882db09aa) (w 0x8e40f387210892 0x11f438e83c50a4a 0x1c34387810308e6 0x62a081c1010e22)) (q (w 0x13cc38e84d706e2 0x2bac388870f0376 0x404386870f00ea 0xfc081871f161e) (w 0x2c0ce87130036 0x20540d4843880eb 0xd2406b85390a7a 0x27744e9851f069e))) (q (q (w 0x11cc23e871d078a 0x1b4434b871500ea 0xaec388870d0e1e 0x40c38f8b0f0202) (w 0x674389801b007e 0x278438e40758016 0x129c2b485390a76 0x29aa0c5cb0f13fa)) (q (w 0x11f438e81a9878a 0x1d4390818b08e6 0x1c7c08087110e1e 0x1c4c00d803f0206) (w 0x15d200dc00b033a 0xcfc51e403f8a9a 0x4060c38b2280eb 0x15e2081c9a50e21)))))) (q (q (q (q (q (w 0x26940c38407143e 0x2c7438787110516 0x6c38682af01ca 0x2c38e87170016) (w 0x1c5c20881028317 0x1c3c38f871d0e1a 0x40e00587130316 0x6c081824b196d)) (q (w 0x62e22586748207 0x39457182af0365 0x2c00d81030e26 0x36c2d587fa8367) (w 0x11044e88349013e 0x111422389d313ba 0x1c441e283751286 0x9c4384871501de))) (q (q (w 0x1c3c208870d0036 0x2c38981b30e3e 0x6ee00587190e3a 0x70c165821903f1) (w 0x8e412a81870dda 0x67407282890516 0x6ec00586b30036 0x127a0cec00b0e32)) (q (w 0x15bc29884a70506 0x6ee147856d0a72 0x67600d82a70339 0x274426981c504ad) (w 0x71620883750892 0x14ec3908bb902cd 0x8e4292852308e6 0xf1407282a70512)))) (q (q (q (w 0x1c740ce801b0e22 0x1c4c0d9871f0e1e 0x92c65e41678016 0x6740b3847d0036) (w 0x1c3c20881bb0206 0x6cc38f801b0e26 0x40c0b3847d0016 0x1f3c292400b833a)) (q (w 0x2f5200dc3c513a6 0x5c454341038322 0x313a0cec2f102cf 0xef447941b38562) (w 0x79e01881068377 0x84e12e826b0a61 0x165210cc2f11839 0x21a2112c5510476))) (q (q (w 0x5c4190417b82f6 0xc740728be88477 0x190213cc17104af 0x18d408b888d1856) (w 0x18a431386450c46 0x2234615875a8507 0x1b5c3a7875f17ea 0xa0c1d682a18de6)) (q (w 0x30ac3c542839066 0x1dcc151c117111a 0x1b7437c86810f1e 0x5dc12e88330506) (w 0x5ec18e82dd189e 0x313c00542838016 0xeac5cc877a857b 0x328c47442d18736))))) (q (q (q (q (w 0x1b943ca873d0ef6 0x7dc0bf83ab0f66 0x202c0f882d103ea 0x5dc12e88330542) (w 0xc84105831d05ba 0xaf4141800b0786 0x20cc151868083e3 0x1e3c16e817704ba)) (q (w 0x1be436e800b0ee6 0x2c18e82bd03e2 0x2c158800b02e2 0x7c40ce800a83e3) (w 0xa0e03b863283e3 0x7c413cc2ab04f1 0x1544590400b8016 0xa8645e859483e3))) (q (q (w 0xaf618182a38aae 0xb9e33281630e35 0x1d72177c1231095 0x1882186c6570846) (w 0xc341d686430846 0xaa44ef437b88e2 0x98461981e48707 0x5140b982890466)) (q (w 0xa9417f8be1063a 0x18ca0f2c1e90016 0x188a1cac65902c2 0xe96624864702c2) (w 0x5441ecc2a5189d 0x298c38f41e583ca 0x2c32884130552 0x794147870f03d2)))) (q (q (q (w 0x244c33a43df8606 0x194420983df07e7 0x7a4388870f0016 0x45438c43df83ca) (w 0x137c1d5871b0266 0x1c34177804d0dda 0x55c33a87110e16 0x7a4005865107be)) (q (w 0x55c33a830303ca 0x2c0f2865107be 0x3345d7411583d2 0x11c422189d30b2a) (w 0x104c38882250e3a 0x1272099c70f0ca2 0x11cc1a380f1113e 0x1c5c00d89dd13a6))) (q (q (w 0xaf438e871f134a 0x4cc0ab8675044a 0x194420987110e1a 0xc0c1f9401b8e1e) (w 0x55c18186748267 0x1c4408a801b0266 0x7a400586510826 0x288a00dc1e50e1e)) (q (w 0x108c3dc41158246 0x11245ed41338cd6 0x98412141e588e2 0x4ca112c9571736) (w 0x1dc2121c37b0892 0x79215ec66b0826 0x104c63e41e58486 0xa946004243975a))))))) (q (q (q (q (q (q (w 0x31c412e892487bf 0xb7415685890a72 0xfce1ef85b8855b 0x27ea1fbc4130cc1) (w 0x101c15e8225055a 0x20cc0f4800b07e6 0x7a40058c8907be 0x2472112c3df1066)) (q (w 0x1d7a156ca2114f6 0xf7e28483ab01f2 0xfcc121c2431749 0x89611281e90016) (w 0x1bdc3a782d10cfd 0x55c33d42d19066 0x2e6434443f38cae 0xfcc1d5839b0e02))) (q (q (w 0x31c0c381f705a2 0x30041d28833045a 0x54418e83210416 0xb460f4800b044a) (w 0x106e33281570d11 0xb42212c3f30756 0x48c16c42d1854a 0xbc40a88bfa85b3)) (q (w 0xc72112c22505a2 0x2fea168c2a5159e 0xbc4168443385fa 0x27741cc88d485a3) (w 0x71438c4435878a 0x31fc38f847308fa 0x1a5c5f28925055a 0x10d438e824b0e2a)))) (q (q (q (w 0x1c3400586510826 0x1c840f48711005e 0xffa0e2c01b044a 0x14cc1de88d50732) (w 0x1c7412581c504ce 0x1c84388870d086a 0x894328802f0826 0xbe0f4800b0036)) (q (w 0x45433a815715d9 0x194438784130e42 0x6c112802f0016 0xee458d401b83d2) (w 0x66e0bc819a805f 0x2c6c3c08b3d1161 0x1bda0e2c37b03ca 0x3841244225967e))) (q (q (w 0x18fc2708b7a81c3 0x2b72124c6450c7a 0xab63d787a71836 0x18ea1bdc3ab0ea9) (w 0x104c3b542498492 0x2ea43b444358cca 0x193c20986f48877 0x4c0d18ad4889b)) (q (w 0x1096212847088a7 0x12a22ac3050035 0x5a451f419b8336 0x12be1548c068913) (w 0x2fa2057c0b1015d 0x60465144b184c6 0x12e60c0884c896b 0xb607e800f0059))))) (q (q (q (q (w 0x3f63d882ad0f3d 0xc8c3a089dd0e4d 0x18d42258622855b 0xbfc1198be089cb) (w 0x1416270878689df 0x14ba294c4bb112d 0x20cc4354535865e 0x14fe3c6878b0f1e)) (q (w 0x100c4e9834d0eed 0x151e2eb87268a83 0x152e34281170eed 0x1be2129c2530025) (w 0xaa2a7c6f50822 0x1442015c19f104a 0x19bc02144c5898a 0xf0c11488c08aa7))) (q (q (w 0x1e3c20887708aab 0x159615583208abb 0x24e30980930fd9 0x1ec43b584110f11) (w 0x153e2a787048b1f 0x170a124c3b90491 0x58431540818102 0x2c140b2862e8b23)) (q (w 0x1bb40b1864e8b5f 0x16d64b485e48b63 0x1942129c25305ad 0x5d409d45918b22) (w 0x62e0c587108b6f 0x1c32129c2fb04a5 0x16fe38c8711181e 0x18722e4c2df0b4d)))) (q (q (q (w 0x1d6a2e6c1270252 0x60c29245cf869a 0xf1417245d18302 0x100c2e787a085cb) (w 0xa7c45a45cf93a6 0x175642c828a8ba7 0x29f205cc0b91261 0x2c5c38645d784c2)) (q (w 0x2d605a8bea8bb3 0x177e0b281630c41 0x304a2f8c15d0c35 0xf941a2460388ea) (w 0x19d40ad862a8c0b 0x85c28443e387c6 0x184e176886a8c1b 0x282230ac195109d))) (q (q (w 0x13cc5e446238976 0x18e643386d08c5f 0x1c6439084e112d5 0x19be38d86750e22) (w 0x18c2347cb4b0ee5 0x1a6e3a8870d02ca 0x1a7e31a81650e21 0x2e62353c1650c79)) (q (w 0xb0445246af86ea 0xdd427084d11716 0x1b0e55687108d7b 0x1b1638c81630cc5) (w 0x1be2363c2b31801 0x297c61546cb8756 0xcfc1a084608de3 0x1a9e353878688c3)))))) (q (q (q (q (q (w 0x18da37ac54d1275 0x57e2ef865d02be 0x1e1a0fcc19103f1 0x1dca2efc7511716) (w 0x45c37846fb9676 0xeac3b946f185d2 0xa5c0c6827e8e7f 0x141628287888ea7)) (q (w 0x1e1a3c9cb390ee5 0x8ac10346c58d8a 0x1eee11589868f43 0x19fa2f4c33f0bd1) (w 0xc3a3e2c71102ba 0x164438947c9842e 0x17ac386459182be 0x1c6c0ae86888bd7))) (q (q (w 0x1f3e23885eb0756 0x257a3e8c1a114e5 0x1b2c38047e38faa 0xdd430846cb8de6) (w 0x14143c746118742 0x204e0e680129003 0xc4410582dd1601 0x20e60dc8c12906b)) (q (w 0x1d4241ac8350629 0x5743c445eb8bd6 0x5cc551483b8d12 0x5cc43981731692) (w 0x28bc0308c1e908f 0x213e44e875c909b 0x308229ac3310a69 0x1a409e4857806a)))) (q (q (q (w 0x107421085e490b3 0x1ae035878a90bb 0x218e1548ba718e1 0x17fa09cc1390129) (w 0x2972433c0e301be 0x3402d48698252 0x1a4090813c80b7 0x6e00d871290db)) (q (w 0x1c6a439c9d30e21 0x1292315c62b0456 0x4042024889833e 0xf1456c41018502) (w 0x26943c2488f877a 0x22761e284409123 0x227e2ab86b70aed 0x422452ca170095))) (q (q (w 0xe341be48b184be 0x22d61318576871b 0x1b4245cc4bb1829 0x18e2461c65101aa) (w 0xaa4229463991ce 0x231611e828088a7 0x166a466c23d0595 0x305449a48dd8092)) (q (w 0x23ae1e2840491c3 0x1c4c37c89230d01 0x107e20f870c91ef 0x148a227c44f0de1) (w 0x97429946f1878a 0xec04c490b84d6 0x159400b4085810a 0x8b446045658096))))) (q (q (q (q (w 0x24a664d870e9227 0x1592498c00b0cb1 0x55c1e18659044e 0x66c33e801708aa) (w 0x19f20cdc76302a2 0x19643b1815705de 0x544178831d0562 0xbbe494819b8336)) (q (w 0x53c07182f7153d 0x19640058123010e 0xbbc33e876302c6 0x1ca40cd804b0e1e) (w 0x5dc33e419b82a2 0x5940ad83950e1e 0x66e0cd86330ec6 0x4942448ccb029d))) (q (q (w 0x5d4091800b010e 0x3012092c01705ee 0x49432c42ef84c6 0xfe159803e872b) (w 0x15962e08a0b1179 0x258c494c0b707a9 0x93c10982d70a6e 0x19f41498394926f)) (q (w 0x1b640cd881f062a 0x24f60e78834872b 0x21d249fc087029d 0x23bc2c949418336) (w 0x250436c494585f2 0x254e0e7887a9297 0x8a417a81990e99 0x1dac4a5870f0333)))) (q (q (q (w 0x1daa4a5c01714da 0x66600b8a6d0332 0x1f924aac1b51345 0xb740e68b73176a) (w 0x66c3948311106a 0x1c3c4a5820b002e 0x255e2af81990fe6 0x11d441a81b918e9)) (q (w 0x1c3c3f989570ece 0x157c4a5820b0332 0x1da43b6819b0e52 0x5c536876b12a6) (w 0x6e408984ce8333 0x1964505857a8227 0x5c0898c78906b 0x13e428588348227))) (q (q (w 0x155c5c2828f0526 0x44c1058315106b 0x1ca400b876708ea 0x1c3c3b486d90336) (w 0x44e536876b1866 0xad41b283ed085d 0x22942ab85751276 0x30cc08984bb093a)) (q (w 0x1db44a981990ede 0x44e536876b002e 0x7ec169812915e1 0x15d4177825b0a26) (w 0x12ec24f849d006a 0x282444a40358ede 0x1ca400b803504ce 0x29b43b5876f0976)))))))) (q (q (q (q (q (q (q (w 0x8a443a870e806b 0x1dac36c819b0416 0x1fcc2b5419994da 0xa3c2b542d38abe) (w 0x129c16982f1100e 0xd460881990a26 0x44c536876b002e 0x157c0e784c4806b)) (q (w 0x8a463c43ed8452 0x29b43b5801707da 0x157e25382d287db 0x2296536876b0a26) (w 0x1c3c452820b1281 0xd408986d907da 0x15ec424876287db 0x136458f88ef0a16))) (q (q (w 0x15ee1058729071e 0x1484304827306b9 0xc54189829112d2 0x1a743b2876908ea) (w 0x15ea139c7670336 0x1dac1058273039e 0xde43a642738ede 0x139c11f81850b46)) (q (w 0x133c2908021031a 0x37425384910926 0x73c3b4851308ea 0x1c3c1398c790372) (w 0x1b64393869d0eca 0x29b43b580170eda 0xd43b381130ee2 0xbc418d402187da)))) (q (q (q (w 0x9ce11480dd8566 0x5c1f6876f0042 0x5a010ca6d0ed6 0x9ce536876b04e6) (w 0x73c3b4847518e9 0x1dac00b8c790372 0x133a1aec76714da 0x1da423a83130b02)) (q (w 0x1d9c0cd81b9039e 0x133402984ce87db 0xc5418982910b02 0xfb42bd876908ea) (w 0x9cc387835d0416 0x1d9c010853b0ede 0x1d940898771006a 0x5c15d86d90336))) (q (q (w 0x7a43b68a6d0ed6 0xd60cc876e8043 0xbdc33e8b6b0b11 0x304401a8b0105ba) (w 0x31c43b787290ee2 0x1dac2408b1f11de 0x8424181cf14da 0x13cc4a24035802e)) (q (w 0x8424181cf006a 0x86536876b002e 0x155c28887f31719 0x13cc2c9870f0336) (w 0x5c17c8a6d0ed6 0x30c2029c483006b 0x13418e82610286 0x13cc02982f5187e))))) (q (q (q (q (w 0x29b43b58483002e 0x44e26f858480a7 0x2c32c8ba31331 0x1b644a7876f1822) (w 0x1204536876b0042 0x3004419419980a6 0x31c43b78c110226 0x1dac26a8b1f11de)) (q (w 0x1dc4241848114da 0x44e0cc801700a6 0x120453688e50ed5 0x6660898021045e) (w 0x18cc0cc85a90edd 0x8435d86d90336 0xe520ccc1130e1e 0x30442af85130416))) (q (q (w 0x1dc4536876b0ede 0x664089870f00a6 0x14c1ca877084e7 0x225c0cc81130e1e) (w 0x1dac24082730976 0x12843b3405394da 0xd403b89588227 0x24340dc820b03ea)) (q (w 0x14c536876b10f6 0x7d201ac0210d76 0x82c11681998506 0xacc636876e84e7) (w 0x129c178831b051e 0x9cc1f6c51306bb 0x139e60882d28943 0x33432c803b006d)))) (q (q (q (w 0x1f9413d82810526 0x18cc564809d047e 0x1ec03b8211041a 0x7cc249807300f2) (w 0x6440fc8355034e 0x1dbc40884bb0982 0x1dac36c84a709ce 0x1aec3a6876d14da)) (q (w 0x6620d3c70f0042 0x69c289820b072a 0x6e40e984a10e1e 0x1dc4536876b002e) (w 0x1d3401086bb006a 0x1464183827a8333 0x17e41c285850b16 0xa0c57441a794ce))) (q (q (w 0xf5c1a581a7072a 0x6441a284950926 0x139c3b788110982 0x1ca434e8765094e) (w 0x29b43b586d90e4e 0x1dc401086bb0eda 0xe5411741a78e1e 0x8be289820b03a7)) (q (w 0xd43b8870f034e 0x29b43b5874d0042 0x66426c84df071e 0x142c1ae41a780a6) (w 0x7dc5748112860f 0xa0a089c3a1068e 0x144c105811312e6 0x13641b881a7060e)))))) (q (q (q (q (q (w 0x5c01a819909ba 0x14c536876b0db2 0xd601086bb0e9a 0x1dbc43283c90ec1) (w 0x1d9c0de8c35047e 0x7dc5748189031e 0x8b4139863300ee 0x1b6439387650416)) (q (w 0x14c3b68a6d0ed6 0x1dc41f680210d76 0xd43b48a6d0ed6 0x2c7a029c0170e9a) (w 0x1d82089cb81170e 0x228408884431716 0x9cc0dc88ef13aa 0x1dac00b80530226))) (q (q (w 0x1d3401a876914da 0x1dba029c0210d76 0x82c43a8315106a 0x44e3b5819b0e52) (w 0xdd44a185170999 0x156c2ca87610886 0x1dbc1a282d305f2 0x40c3b38811097a)) (q (w 0x144425384df09f2 0x1ca400b81130a26 0x1db4536876b0db2 0x1aec3a680350ed2) (w 0x44e029870f0042 0x139c08188110edd 0x1db453686d9094e 0x1dc411780210d76)))) (q (q (q (w 0x1da4029870f0226 0x84536876b006a 0x212c279895c8043 0x2c9a01ac04d163e) (w 0x14e450853304b2 0x40e17a824f0aa2 0x44e12c824f1651 0x16520ccc37509a1)) (q (w 0x5c01085510226 0x24a20d3c01705f2 0x66c46d41bd87ce 0x19f4387822f8ee2) (w 0xa4c498427385ee 0x69c36c870f04e6 0x5c17881e9002e 0xa0e178801684e7))) (q (q (w 0x31c463c85db0599 0xc4c14787f30416 0x840cd84c90622 0xf0c16e8a6d0ed6) (w 0xa0c387801704e6 0x66c4c28c78859b 0x73c141870f05ba 0x9cc1e182cd0ed2)) (q (w 0x11f41094273802e 0xb343b4802104e6 0x329c18f427384d6 0xa0e13981a70ee2) (w 0x8be38781a7045d 0x19f409285a90c65 0x1c3c36c819b045e 0x129c5d1856e824b))))) (q (q (q (q (w 0x1dbc09287f30ede 0x52c10341258fe6 0x73c26289370932 0x4941e18b0110b6) (w 0x69c01087290506 0x9cc00b8a6d0ed6 0x8be2398492824b 0x129c010854d15c2)) (q (w 0x49440886d90322 0x28644bb428394da 0x49425d82830786 0x84536876b0e52) (w 0x176a092c273002e 0x93c54782d5039e 0x6441178a8e8507 0x12ec40882830d76))) (q (q (w 0x129c00b80210db2 0x8be536876b04e6 0x24da166c19103e5 0x6e4166876708fa) (w 0x7a412782d513ea 0x9cc00b80210db2 0xc52139c1250416 0xf0c114870f0fe6)) (q (w 0x494105822f04e6 0x496536876b0336 0x66c117c8750edd 0x29ea139c70f0db2) (w 0x1bd42a689c304b2 0x1dac114820b04e6 0xd4400b802114da 0x8a4387820b0336)))) (q (q (q (w 0xd42139ca6d0ed6 0x8a40cd870f0416 0x8ba169ca6d0ed6 0x1c3c13982d30506) (w 0x1dac36c819b0452 0x82c00b802114da 0x11c41db8ac0845f 0x15e43b18185080e)) (q (w 0x1dbc147829105d6 0x21d418a83130c66 0x1c9c34e8765072a 0x82c09286d90336) (w 0x1c3a139c1a70ee2 0x5c01082730432 0x26c43b34219845e 0x93c16a81b9059a))) (q (q (w 0x5c01086d905e2 0x8bc35d820b024a 0x74c3b840178432 0x1c3c117820b034e) (w 0x144c3b54017802e 0x5e00b812514da 0x16fa010c2b1100d 0x103c2f241259046)) (q (w 0xea461241a78812 0x45c17082c883a7 0x8be0d582088433 0xffa139c2e30b15) (w 0x64c24b428391b2 0x11f4542419388f6 0xb4e119831a859b 0x209a175c50516f5))))))) (q (q (q (q (q (q (w 0x85c0f9430787fa 0xca426687388697 0x212c4184351864a 0xbec16c435d8246) (w 0x4241b688aa85b3 0x1b0c3b94395820a 0xf2617d89668753 0x1d3209bc1370271)) (q (w 0x1d6c3ab875505ca 0x20ac3c241398e9e 0x124e4e9877287db 0x23aa250c4130c41) (w 0xe4402c44d1869a 0xe46439870e80b3 0x1c4c3c488010c19 0x145e21a878889cf))) (q (q (w 0x2d3a28cc5410e9d 0x2bbc389452182c6 0x1dcc46b87628abf 0x13622c0c78b0af7) (w 0x89c5a44589839e 0xbfc1528bd9100e 0x168e0a282888b17 0x16a6219817916a1)) (q (w 0x162c3bf817103c9 0x95a0f2c17302a2 0x24645d182578556 0x2a422dfc68d0f72) (w 0x19a432182ab044e 0x7942df815702b6 0x7962c585a90d1a 0x2a4212bc15104ad)))) (q (q (q (w 0xaae11387dd04c6 0x95e0a88257074a 0x16a61e181510866 0x11c22dfc24b1379) (w 0x182613c81e51512 0x1822306c41108e1 0x203a2d4c3c30b52 0xbf40bc831b005e)) (q (w 0x16a422488330866 0xbe1e1858b054a 0x14fa2d4ca9516e9 0x30a43b985a9089e) (w 0x974135878f0d02 0x1be416e82ff05fa 0x168a29fc2d1054a 0x2ec42c945a38496))) (q (q (w 0x3024175878c8b53 0xa2c14481fb041e 0x12042d4878f028a 0x82c2d187890f0a) (w 0x83c0a28aaa841f 0x14fc4038be1063a 0x2dec3c6420f854a 0x9ac18b8b750f0a)) (q (w 0xc8418e87890416 0x83c26f81e90aaa 0x82c5bd42eb854a 0x1e2427e8be10f1a) (w 0x321c130825d0f0a 0xbac0a282891556 0x83e10784df054a 0x7ec604824901f9))))) (q (q (q (q (w 0x162c0f2820b044e 0x92c27e8be10902 0x8e4643826104ba 0x83c14582891556) (w 0x1e0207ec145054a 0x9e433f8ba31232 0x9ac18b8b75005e 0x1554190831d04ae)) (q (w 0xa9407e83d90866 0x1602017c20f03d2 0x1dcc3408117089e 0x20cc22a86f90f1e) (w 0x3f6168802f0786 0x1e1c3a886af0d01 0x20cc37c877303cb 0xf0c1528c0108aa))) (q (q (w 0x1e2a107c2d1005e 0x1dcc3b187511122 0x142c19e893508aa 0x164c55f84830bd2) (w 0x2e8c130824b0bae 0x30cc0a2816d0512 0x83c1ec82ff17b2 0xa94017800b0786)) (q (w 0xa1c24c84ec841f 0x1544130855b0902 0xbfc61981dd1712 0x776168802f054a) (w 0x83c0ee8c0101f9 0xbfc15141dd854a 0x9262098902841f 0xb4a12bc239111d)))) (q (q (q (w 0xa9417e843302f2 0x17ec19788d082f3 0x98c51742798026 0x1e2a152c2550512) (w 0x6841b342d18822 0xbae123828685a7 0x16a070c2a701c1 0x5ac436400f801e)) (q (w 0xc5e60a8a0880b7 0xea2219c48712a9 0x73c10244ed81de 0x14fe45c862289fb) (w 0x1a02029c2f500a5 0x11540544555822e 0x5e407e44558b2a 0xf0a07ec1dd005e))) (q (q (w 0x3f401782ff08aa 0x13bc0b983d881fb 0xbc0bc8465005e 0x31fa017c1dd01fa) (w 0xbfc51440fd8472 0x7760c382ea82f3 0x1be43b9844f0d01 0x16c437c43d98f1e)) (q (w 0x1a2459a868088ab 0x13be27f8bc888cb 0x1d443c388010331 0xdd426644ff8ee6) (w 0x1d7c18689068b03 0x11243af430d8e9e 0x15342a887b88b17 0x9c01282068b47)))))) (q (q (q (q (q (w 0x16a62a98b6e804b 0x207433982ed0e0d 0x19ac47687b285db 0x162e2c5874e8c13) (w 0x5a311c95b0865 0x1982025c04b005e 0x249c20086e101aa 0x1c4c0ac86368c67)) (q (w 0x2b820acc3e30d02 0x22c01b43e38a9a 0x1814299403781c6 0x1a762a885d70a6a) (w 0x1abe38b89110e19 0x1aee42681d7183d 0xf144ee80f50809 0x434132810681eb))) (q (q (w 0x1da61a6892a8db3 0x23b210ac2151561 0x21fc27547f38832 0xa4c3884807911a) (w 0x2694330480f8cb6 0x1d6a408c65b0cce 0x20763a6874f0de2 0x1c443bf85d30cb5)) (q (w 0xbc33a45d38ec2 0x208e14c829f0ce2 0x190a35bc2670d6d 0x21c413c78d02ca) (w 0x2d32415c151029e 0x20d62388bdf0896 0x21260b6817317bd 0x73c198832d09b9)))) (q (q (q (w 0x298430785a08663 0x1e40fc42918522 0x35c62b41f98382 0xe041c384cc8b43) (w 0x2d623e80b48703 0x191c32e815d0ca1 0x21b60aa86808c1f 0x752439cc790015)) (q (w 0x11bc49341d583fa 0x13cc4d9862e912f 0x22ae1788a82914b 0x22e616384b50591) (w 0x13aa2b2c5490ac9 0xec0f348db8a76 0xf961f2810683cf 0x1dd43cb8c190ec9))) (q (q (w 0xffa245c48b090a 0x279c3c747658822 0xe243c748eb8df2 0xf921c4c6f90f12) (w 0x2cc15243e587d6 0x9544688c7f016e 0x2de0d08bf08167 0x15ba073c0e71799)) (q (w 0xa5c3a9818d060e 0x734534418d8952 0x29c21c4297953e 0x1e12053c44911e2) (w 0x96c3fa430787ee 0x2c4c42b803307d7 0x2c4a1fbc19f1112 0x27e445944a98066))))) (q (q (q (q (w 0x120c1fb4753893a 0x38c4be814e87ef 0x11cc58a48578116 0x23c60b988c091a3) (w 0x5fc0c18c130d49 0x86178802082ff 0x1b7432e8c2d0f19 0x334088882a8d4b)) (q (w 0x240e0d08c509057 0x1eba494c59d0519 0xbc4552493180d6 0x24c43c5860b045a) (w 0x9f416e898a9263 0x7d40fb84b51172 0xa3c45c827e83eb 0x82c18f832105ba))) (q (q (w 0x46c12241f583ea 0xd3c1ce81f583ea 0x35412486cd0692 0x1aa40a8800b0cce) (w 0xbc37387970e82 0x1df43c5875b0eda 0x7de36489310e06 0x112c1ce884903e9)) (q (w 0x1b3423883a7069e 0x199c5d580d50492 0x1b9c3cb87410d52 0x7d63c5876d005e) (w 0x182c3d782b102f5 0x1d6c0fb81f50756 0x1c0c364877d0f16 0xe8c311417b9262)))) (q (q (q (w 0x15bc0f183e106c2 0xc4462283150ada 0xa7c0b187410d52 0x7d633384230e3a) (w 0x111c3ad8b9512a1 0x1e5c3a086a9088a 0x7de0bd871d0d92 0x254420e842107d1)) (q (w 0x1e5c3a086a908e2 0x1c7433381630d92 0x1df40fb875b02f6 0x7740f941f78cce) (w 0x1b2416f81df0e06 0x24220eec17b0e3a 0xe8c42e8471088a 0x8340ee831283bf))) (q (q (w 0x7760bd871d0d92 0x1e5c0ef86a90b4d 0x1df415481dd0e82 0x1d6c28081f50f6a) (w 0x199c0b181f70dce 0xc520eec17b0e3a 0x17da0fac2110536 0x1b243ad81f503ba)) (q (w 0x5ec38e866702c6 0x1044201417b8f16 0x159c4ce41dd869a 0x5ea0dbc1b706c6) (w 0x23bc2ba417b8016 0x9ba0fbc1cf163e 0x73c4774211856a 0xc8617182c88537))))))))) (q (q (q (q (q (q (q (q (w 0xba434584670c15 0xc8438e82c905ba 0x2302174c78b02f6 0x5a4037432182da) (w 0x199c062826f0b1a 0x1b9c50987b5053e 0x842037c28f0472 0x1ed43338557018a)) (q (w 0x1ba108c2950526 0x844115850b09f2 0x8e40bd82290e3a 0x1ed4168856880df) (w 0x9bc3b685390aae 0x1662108c4a7018a 0x1ed42ab84c11376 0x1d0c1088667053e))) (q (q (w 0xc54037850d051e 0x82c114871d1042 0x8e416e817b0576 0x1d6c0cc877c80df) (w 0x144426f84f30f52 0x1edc16582c900de 0xabc144406f85d2 0xb462eb82888423)) (q (w 0x1e2a174c44313e5 0x39455543e9965e 0x8ee114823a883b 0xfa4320822b11e1) (w 0x6643d4442182f6 0x1edc288890d09be 0x2eac3be875b120e 0x263c0dc822b0eda)))) (q (q (q (w 0x58c1f4864102f6 0x1ac3d784210e3a 0x1ba035c6670f16 0x219c381814f0222) (w 0x5bc043808109fa 0x263c0dc822b00d6 0x1be1f4864102f6 0x108e3d488430331)) (q (w 0x8ac3be875b00de 0x19040bd898f0372 0x108c3ad406f87d2 0x263c0dc822b0efa) (w 0x108e1f4864102f6 0x108c04080850bfd 0x1bc0ae868b0912 0x1e2c11584210e3a))) (q (q (w 0x1ac0b7817b010e 0x1e2c2fb83e90c82 0x48c53a406b8eb6 0x68443e406f85ee) (w 0xfa62858c7882f7 0x108614f841913e5 0x30a2211c5630621 0x2c1440c4467963e)) (q (w 0x3a63fa80e9005e 0x1c2c07481d10b39 0x2b52074c7f5005e 0x67c38588bb04b6) (w 0x2802074c02f01d2 0x3a435944b581ca 0x67c58940e9805e 0x120c566802f0d66))))) (q (q (q (q (w 0x1c589450181d2 0x120c0cf850114fe 0x91c01786b301d2 0x140425487f48a03) (w 0x67c07484831112 0x2fb2254c02f0d66 0x1acc0cf84a9005e 0x2c1c2694501805e)) (q (w 0x1c3868b1308e6 0x206407481b90e32 0xbc359819f0a02 0x1c2c12587f50b3a) (w 0x3a601784a90d66 0x19d2254c02f0035 0x4bc4354501822e 0x26ac507412f8262))) (q (q (w 0xbec449413185c6 0xbae0cf82ea85f7 0x42a286c7d90131 0x1e842898099004e) (w 0x57c04381510456 0x42e1818460804f 0x2e7a057c2f7015d 0x1992230c4071166)) (q (w 0x197401385118a42 0x14862378910804f 0x2ad433484bb0a21 0x1984288c4a3094e) (w 0xc4019864d0a42 0x195c32c80cd01d6 0x3f440840338cba 0x129c148846104f6)))) (q (q (q (w 0x12542d0859b08e6 0xd340c881f90fb6 0x194c32485110cc2 0x192c32b86590cbe) (w 0x115400a8009004e 0x183c0a8814f0246 0xcc32e8083060a 0x280432640fd82be)) (q (w 0xb3207ec03301fa 0x2af416586630372 0x159e274866283f3 0x8e463f847308fa) (w 0x235a0fcc65703f2 0x1ac4ee856988d6 0xc14361866103f2 0x5440a781110cb2))) (q (q (w 0x1ac2b488108b33 0x11ac1fd843c8ad3 0x249c5ae89168b43 0x14841aa83590b42) (w 0x3f41a38599091a 0x1964361865f0c92 0x1c013864b0cae 0x115408880150012)) (q (w 0x544019814f0246 0xc14307815f0106 0x11cc0dd40158cba 0x15a42d08497124e) (w 0x1964246834d0a42 0x2b14184888c81fb 0x68c32681f900d6 0x540c380fd0cc2)))))) (q (q (q (q (q (w 0x53c088812308aa 0x1c00480830066 0x1b0c0a8815f0c1e 0x9c325865d0cae) (w 0x172c0354015860a 0x19c3318371113a 0x82c0f981b90386 0x53c0768285012e)) (q (w 0x22fc090807f00d2 0x198a019c1870cb2 0x3f60dc81c3059a 0x6ee164830b03e5) (w 0x11ac2a180db13a5 0x2a142d688d708e6 0x3f4331859f00d6 0x6ec0dc81c30382))) (q (q (w 0x1924019800d013a 0xc1436181510ca6 0xb62019c1870cb2 0x2774335839f161a) (w 0x227446b846b0892 0x2b4403f814e81fb 0x6ee16d88c90faa 0x229c3ec883f0fc5)) (q (w 0x7cc332820b130e 0x1ac0dd81b90696 0xcc2d8812301fa 0x1b0c0a88655030e) (w 0xc1432586570cb2 0x6ec41c86628067 0x3f632b86550146 0x112411c83c90cd5)))) (q (q (q (w 0x1ac1e288d70a4a 0x6ee32c812301fa 0x1114120899b13b9 0x227446b852508d6) (w 0x28c2b341c1878a 0x6ec22a81c100d6 0x19240198b1308e6 0x195c32c86c30cbe)) (q (w 0x183c01380150c96 0x19740a8815f060a 0x745868a568067 0x198c46b840300d6) (w 0xdc41ba846d08de 0xcc03d834f0742 0x197432b86590d86 0xce18280270c96))) (q (q (w 0x694589847301f9 0x22ba07ec111022a 0x27c0a7800500e6 0x27744e9834f019a) (w 0x29429240058222 0x16cc2de811d08ee 0xdcc1bb81a70ff6 0x102423589430872)) (q (w 0x4761e2815d081e 0x1fc3268a1b117d 0x3340c3814f0a22 0x27744e98005068e) (w 0xaec07e806b023a 0x57432f86530c92 0x1b0c0a8815f0c1e 0x9c32586570cb2))))) (q (q (q (q (w 0x444182865d002a 0x274a002c6610066 0x193414680cd08de 0x11cc29285430472) (w 0x1ac1e281871626 0xa4456240fd8cb2 0x166c2cf85ad01b6 0x11bc4ee89d3069e)) (q (w 0x194c324806b01fa 0x46432b86590cbe 0x111c3fd40fd8236 0x26d432b411d888a) (w 0xd3c2cd811d048a 0x197c32986490692 0x46c08c86570cb2 0x236403d83a0834f))) (q (q (w 0x192421b83a70746 0x196418286c30cbe 0xa1456841bb8cae 0x3403f8c7f029e) (w 0x198c051847d1266 0x70632b837106ea 0x69c0dd846d0871 0x192c07e81c10236)) (q (w 0xc1436186610222 0xcc002845502a2 0x54013815f0cc2 0x2d72002c3050cba) (w 0x2f5c1d083750326 0xe8c23687fb0b7a 0x225c1e283bf074e 0x9c3258005069a)))) (q (q (q (w 0x192436186590cae 0x1974182865f0ca6 0x561338b20800b 0x2dc418d8b25063d) (w 0x2b4065402785ea 0xacc137403387ea 0xbd41ae82d70066 0xc740b982328067)) (q (w 0xbd4019825b1702 0x285c01385571866 0x1dec43c877e8067 0x110c03588d70eee) (w 0x212c45080530222 0xa3c01a826704b6 0xbd40178017063a 0x14e0198ba3004e))) (q (q (w 0x32e33280d50dc9 0x14c0b98b5f0c41 0x189c0178a4081fb 0x5cc00b80fd01aa) (w 0x1b7207ec053005e 0xbc00b80fd1136 0x197414c827e81fb 0xf0c3c68ad70dba)) (q (w 0x3f4013802f0066 0x9fc14c875c8327 0x2e8c1e181911222 0x9c01780170066) (w 0xeb43aa419181fa 0x14c0b981910c76 0x244432b41918326 0x2e8c0c8866101fa))))))) (q (q (q (q (q (q (w 0x3f601780170066 0x64c07e817314a5 0x1b5a029c02f00a6 0xbc52440fd805e) (w 0x646017862701fa 0x1b9411680350635 0x3f40c886dd0756 0x3f601382f5005e)) (q (w 0x22820c8c91b0bad 0x1dfc4cc85391236 0x274c32d419393a6 0xbc00b8c0d0326) (w 0xcc5d1815101fa 0x27d20c9c10300d6 0x235c32d41a78322 0x110c13082d70222))) (q (q (w 0x1ac0d389891712 0x64c06a865d0206 0x9c17a80171746 0x54407e802f0066) (w 0xee427284708327 0x197406a8c0c834f 0x11c40d387cc8377 0xbc00b835d0376)) (q (w 0x2e8c0b9815101fa 0x3f608181930066 0xd742f484c713f9 0x75c26a88a1006a) (w 0x2c7c133884b00c2 0xbd418e802f009a 0x3f4019802700a6 0x120a013c2f502ce)))) (q (q (q (w 0xbc25d8c35007e 0xd629b806a8067 0x1aa029c5a300d5 0x147401a40fd9462) (w 0x33a081c3bd08e6 0x305439b416785fe 0x69e1de84008327 0x147a0e0c7df00d5)) (q (w 0xdd426689430afe 0xd0c2858bc883e7 0x2c6429683d5016e 0x2dcc0d08c7f11e6) (w 0x8120fcc47d0012 0x17c49c8bc90a16 0x4c1a0834303a2 0x11f413082510a4e))) (q (q (w 0x13ba119c0a30936 0x230a03ac47d00ea 0x1942122c0d5000a 0xbdc0ac4251800a) (w 0x29ec5b18259010e 0x15344e187fd02a2 0x37212cc15116b6 0x3764a383a5044e)) (q (w 0x19d409182f705ad 0x374128816302ae 0x29a06ec24f04b2 0x48c4af89d1008e) (w 0x1c84384867506ea 0x55c38687110d2e 0x1b1412881630826 0x11e00582bb0336))))) (q (q (q (q (w 0x37402382f113e9 0x25844974047849e 0x1092053c90b05de 0x20cc05386b108de) (w 0x2c0a886c7074a 0x1abc2398c3481bb 0x1af446184d305ce 0x1c8400d844906ea)) (q (w 0x104c0e1870d0e22 0x1b14128845502c6 0x66c1e1800b01ba 0x46c46c40dd808e) (w 0xe8c4e88b8b074e 0x1c84224894306ea 0x1c3438886970e2a 0x94422a81630826))) (q (q (w 0x1f7212cc19b0d8a 0x54436383a5014e 0x29e023825901ba 0x96605380e50b7d) (w 0x14e4297821b0bb5 0xb8c64083bd0c7e 0x191458d89430d7a 0x1a9c34d869f0c52)) (q (w 0x11c053830502ca 0xa16588869a8437 0xa14506822916dd 0x29c06e81510436) (w 0x89e1138a0c8437 0x24141de84070801 0x23942ed854d0a5e 0x112435e871a850b)))) (q (q (q (w 0x1bb43868711050a 0x15e2142c7190e42 0x4c2ed8499005a 0x53c06f803118fe) (w 0xc2411c82c90222 0x54413f8281051e 0x40c4a1402d830e 0xa042248c130472)) (q (w 0x1c1c37f86f30dee 0x61c0dc8285005a 0x21040cd8207040a 0x11c0a880a7044e) (w 0xb606e821b010e 0x29ec088890b18d1 0x3142448b8b0852 0x1dec41d84490ffa))) (q (q (w 0xc60a883ab0e36 0x3e4386858b04e5 0x8ac22b80870062 0x374053821b044e) (w 0xf7a018c04702a2 0x1ecc15a854d118e 0x3e4018869081f3 0x29c10d820b0456)) (q (w 0x11cc63f403181ba 0x19c411c84891826 0x1b3c36d86d715f2 0xb40ae86e30dd6) (w 0x8140dc819b050a 0x86c1138031010e 0x11c0a880dd014e 0x3c0ec402d84b2)))))) (q (q (q (q (q (w 0x81401680cd029e 0x37410d80870062 0x9f2016c151008e 0x233411e8111192a) (w 0x1d3406a86568063 0x11f41f140478016 0x376427856c814f 0x1aa07cc24b00d5)) (q (w 0x15340354103849e 0x89e2a8806a8437 0x1aa125c53100d5 0x14cc035424f8a5e) (w 0xa1623e806a84b3 0x1aa148c5150905 0xf4403542cd8a92 0xb6e28a83d285b3))) (q (q (w 0x1aa178c52b00d5 0x1454240425584aa 0xc1648e806a85eb 0x1aa185c94d00d5) (w 0x2604035431b8f82 0xd56293806a8697 0x247a1acca2100d5 0x29c403543778a2a)) (q (w 0xee6570806a873f 0x1aa1e8cb0300d5 0x305c03543d39012 0x11ae47c806a87eb) (w 0x1aa237cc1f00d5 0x10c4035447796ae 0x11f6420806a8863 0x1aa240cc3700d5)))) (q (q (q (w 0x23cc03544839386 0x139664e806a8937 0x1aa288c5c100d5 0x31fc035451d91ea) (w 0x14ae655806a8a4f 0x1aa297c9f100d5 0x7c403542138426 0xab628a82ac83e3)) (q (w 0x1aa298c5150b9d 0x216c0354533909a 0x152637a806a8a6f 0x1aa227c44f00d5) (w 0x14d4035452d8a5a 0x1536497806a8a6b 0x1aa2a8c93700d5 0x44c035403f807e))) (q (q (w 0x159e517806a8227 0x1aa2b4c90b00d5 0x145409c457f97f2 0x9e613c806a8273) (w 0x1aa152c2a500d5 0x145409243d987b2 0x5e60bc806a824b 0x1aa2cccc8b00d5)) (q (w 0x1aec03543e387c6 0x168628a881c8b3f 0x1aa2d1c69d00d5 0x22ac03545658aca) (w 0x2d605a806a8b5b 0x122a1fbc51507ed 0x2414035448b8a2a 0x2ce059806a8b63))))) (q (q (q (q (w 0x6ea051c0a300d5 0x1ff403541bb8a2a 0x16f62df806a8b67 0x1aa0fcc1f900d5) (w 0x1d403542338466 0xb6016806a80eb 0x372035c0a700d5 0x99c5d340a78a2a)) (q (w 0xe261c4871281bb 0x14563a88be30ec5 0xf622dfc2230629 0x1dcc37c812d0d82) (w 0xa4c13e43d98f1e 0x172e45184a48b83 0x13243b983ed03e5 0x173e483866a83e7))) (q (q (w 0x194438f863910a9 0x2240e8822e8bef 0x126445d45ff800e 0xa44589460b8522) (w 0x67c311c1d10c1f 0x18fe04480071032 0x165c2ca84f91789 0x133e23a84ce89f3)) (q (w 0x165e5d181c51815 0x19063c68c8d0d19 0x111410ec3b50439 0x12322c91512a2) (w 0x894238464b82c6 0x19dc32246678df2 0x191c33686710d06 0x30ba322c44b0f9a)))) (q (q (q (w 0x1c6c33286e50526 0x19de44c82588cdb 0x2462341c11711ad 0x112c36d468b82ae) (w 0x9c36846978ce2 0x1a0c23886cf02ba 0x19c420386970db6 0x292a34bc6dd002e)) (q (w 0x1b443138a0d045a 0x19340a8815d02b6 0x101c36e868b1232 0x1a2e34b86eb0ce2) (w 0x116409788d70db5 0x1bac33884071232 0x1a2c37480170d2e 0x221c2b6412f8dba))) (q (q (w 0x101c180831d051e 0x17942e4831288b3 0xc5210ec3b5043a 0x158c2f282df12f2) (w 0x1b72189c53d0846 0x296a1dac67102ae 0x189c33883010d62 0x58c0b081570da2)) (q (w 0x108e32686dd02a2 0x158e21181510365 0x1b422e4c15d0db9 0x20c22b1c5c90ac6) (w 0x108c0b286d10562 0x1a2e2b186710dba 0x2540a780691739 0x1040058087026e)))))))) (q (q (q (q (q (q (w 0x1a2c31386d51376 0x54421185630ce2 0xec5228c98812b 0x52435b8aba8847) (w 0x2540a884231932 0x17240d986d08847 0x108e0a884230ce2 0xed621183b50c99)) (q (w 0x4d618081351061 0x4d436881630db9 0xed4211864d012a 0x2543458626812b) (w 0xaae155800a812b 0x55c326815b0c4e 0xed60a886710dba 0x19c41da85c90da1))) (q (q (w 0x108e46b8258876b 0x1ba22b1c1770769 0x126423982ef0352 0x7442ff822b1812) (w 0x250c37180811176 0x2c9c09d856911be 0x29143f8805b00d2 0x112400b86d702a2)) (q (w 0x122404a86eb0db6 0x1b740b28627010e 0x31400585630da2 0x44421141a9876a) (w 0x23ec133825b14f6 0xec0718105020e 0x5c0a880c50352 0x25437586db0892)))) (q (q (q (w 0x59431380870912 0x2c2b186d10dba 0x8e412c41a9876a 0x158e142857e8847) (w 0xed40b183210da1 0x296a190c1a90c9a 0xc843688627045a 0x193436e816302c2)) (q (w 0xa3c18a41a98352 0x1b8c27085088643 0x209c38f44e18dd6 0x19cc0ae86f88b93) (w 0x248c37f468b8dda 0x223234bc6870e32 0x1fe447b469d85c2 0x140628087108d53))) (q (q (w 0x1dfa2aac5550ee5 0x21e2358c68d022e 0xd9455c46b38822 0x196c2a1864e86cb) (w 0x137402f81d48d77 0x53c1b884731642 0x33429c84390d76 0x235c13e85230222)) (q (w 0x8f418f865b078a 0x1f4a0eac28f0c9e 0x99c5c48663011a 0x8b411486210786) (w 0x193c04a820b03aa 0xbc1808831063e 0x7560a8825106ba 0x9f44e9823d0ded))))) (q (q (q (q (w 0x30bc20986f88603 0x25406a848f0602 0x66c0ea802f004e 0x3dc4e9431f8886) (w 0x302a07bcc2f101e 0x3da1aec39102c6 0x3de0cd8271048a 0x10e408c89ef0ea1)) (q (w 0x1e0c3508405087a 0x105c2068773078a 0x110c0cd81d50826 0x110c0cd81d506ba) (w 0xddc38c4391863e 0x1c341d5894305ce 0xf14173c3450d86 0xdde0b186c30e16))) (q (q (w 0x149415f8a67061d 0x24cc2bd84730136 0x47c0a780870786 0x1a8422187ed071a) (w 0xafe39787830ee6 0xafc03f8121029d 0x250c3c286c51406 0xf140af8751134a)) (q (w 0x3cc1bb87730e26 0xe4406680f101a6 0x54422a80f70352 0x117422f819b03aa) (w 0x170207bc31f0886 0x1fc1298095048a 0xf2411c81230106 0x2e8c1ae407f82be)))) (q (q (q (w 0x3344258261117a 0x192c398807f029e 0xc7c09183c902a2 0x66c22181d501ee) (w 0x1c2c173871280ff 0xc7c27683c500fe 0x1174221819b03aa 0x58c436407f88be)) (q (w 0x3dc5f7871281ef 0x57e03f80f784a2 0x9f20eac0d50601 0x54417f831d051e) (w 0x19cc11e802f012a 0x55c0cd802701aa 0x57c03f802f012a 0x1be43418772812b))) (q (q (w 0x57c221819b004e 0x25603f80950d02 0x9c32786830cb5 0x110c04a86470336) (w 0x1a0203fc15f00fe 0xe9431b865d02a6 0x69458585c2812b 0x57434241538026)) (q (w 0x4220afc7850e2e 0x14e421141a584da 0xafe1a0846a84a7 0x1b7420381a909e1) (w 0x26941e0845a85cf 0x1b4c36f86e10c66 0x1b9446582910a7e 0x4b420383ab074e)))))) (q (q (q (q (q (w 0x282c1c286dd025e 0x1b5c37586d5002e 0x101c0d4847105ce 0xf141a9412d8dba) (w 0x4bc2eb83c885cf 0x464165431f8886 0x61406d81bf0482 0x1b8c08e85f90b56)) (q (w 0x2774465801f06b6 0x87400b86e513a6 0x1a4c36f829f053a 0x111c22286d50da6) (w 0x1bac18f86cf0dd2 0x1b74238812d120e 0x1b4436d81a9080e 0x15b41b08312803f))) (q (q (w 0x1b7c368801f0ade 0x1ba422386d30d26 0x241c375831f0d9e 0x101c36e8471025a) (w 0x116200fc6db0352 0x110c097801f02da 0x1bac09686e908e2 0x101c36d86dd120e)) (q (w 0x28cc375401f8352 0x11c448386e50886 0x264436d86d70756 0x101c0d486dd003e) (w 0x25c0348012803f 0x1bca06dc22b010a 0x4b611c823d0792 0xc240dc8a9704f5)))) (q (q (q (w 0x4be11e888d119a 0x87616b825f027d 0x2c6c22481650e41 0x16bc3f642418d3e) (w 0x31a214ec0890116 0x156413581090292 0xc262bb80c513be 0xc4e07288b10421)) (q (w 0x7620d2c16f0349 0x16402b839709ae 0x16604381fb012e 0xf7c33786950d11) (w 0xf64340431f88ae 0x3024105831f06a7 0x225424c8059040a 0x15e425380870356))) (q (q (w 0x2c4c30585fa80b3 0xb5c02c87a11536 0x86c13089df04d6 0x38c136810f0082) (w 0xc4c0d280df0292 0x2c04385790aee 0x13fa02cc16f0556 0x1092087c8330f9e)) (q (w 0x101c1a98b6f0556 0x9ac4198c71116a 0xacc5ac86c705fe 0x11c405441a58f86) (w 0x2aa425d8c71176e 0x5b40a88833108e 0xacc10782b302e2 0x6ec36e420f82e2))))) (q (q (q (q (w 0xc4e00b88350377 0x5b40b98151005e 0x1b74646867082e7 0x5ca18fc6db11be) (w 0x83c5d1417382e2 0xc4a0b9c17102e6 0x1882107c02f1746 0x6941074377875a)) (q (w 0x2d6204ac09502e6 0x14ec5c841a582e6 0x1a0c37c81a50f1a 0x696340878f0cba) (w 0xed441980170ee6 0x244c20d420f805e 0x5cc10783f30756 0x90c238420f812a))) (q (q (w 0x8b44728c88871b 0x83c04a8833071a 0x1dcc0d286dc812b 0x20cc0178017012a) (w 0x696347874e812b 0x83e00582b10475 0x115c59d8683166d 0x2545ad820f06a6)) (q (w 0xbc0b980171066 0x1dfc14c88d2812b 0x83e06a89d30f02 0x14ec46982750a45) (w 0x19a41c8c3c513a6 0xe5e326865b0cd6 0x6a436d8c630db9 0x5c5d18397041e)))) (q (q (q (w 0x2540bb86c7072f 0xbfc3e14095805e 0x1a0a1d2c09502e6 0x196c32783b58896) (w 0x6ce0d986470cba 0x2e8c221807f08e1 0x5dc35b865d0783 0x5c1d281b31062)) (q (w 0x2540138173005e 0x7560ea8a4a8367 0x1b7437c80d5185d 0xa3c15986b70782) (w 0x6cc07782ff063a 0x9c0b9802f002e 0x2e243804095812a 0x110c4a183ab0dfe))) (w 0x1be413186b704ce 0x12c37b83c50de6 0x2e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,83567246057496),(5,1425561),(7,96768768565387),(10,1139542662825083065),(11,1491030),(13,105565397712943),(15,119309226369078),(16,1085473625619161241),(18,96768768417927),(19,16980123835),(21,1040432681274704047),(22,9298280538107340922913),(23,1581239),(24,48362272177848497000079402),(25,9187564044875917172910),(26,124258908258418),(27,7305698874393506152583),(31,136904768495730),(35,95662746558487),(37,1523798),(38,16980476089),(40,132506990272657),(41,134698496884850),(44,9187451427392408723601),(45,990878239617589387),(46,96768768655499),(47,129207784038539),(49,129207784136843),(53,136904970133618),(55,129205167055005),(58,76171477301775316633043058),(62,707149264204210315),(63,1139532211961094177),(64,1058442681200550027),(66,6494042131851751071879),(73,131951194357894),(74,15503728755),(77,122407096840672632358789126),(81,1058472917166243954),(83,76171476765780980680736824),(84,16443097184),(87,102814874525843),(89,124257364795506),(90,1058472916428152946),(91,9150666051479267565703),(92,116010826260627),(94,5755816532299695390737),(97,527418073891008798754985894024),(99,12685074598),(101,8855256894083166822423),(103,1139547611030438076),(109,4888541088111703573110825805815950),(110,16443170982),(112,12282175635),(115,100617059246215),(116,127005874454574),(122,4243161012352741482521),(123,105563586494497),(124,12282388594),(126,139104060145778),(128,69823804402924402805981206),(129,12550824050),(133,121509525299357),(135,76171182126824894981931050),(137,1098999817731268722),(138,12550856861),(142,117269494288334069109948482),(146,8633940980852282884122),(150,9334759629665683824691),(151,433321934859523318918655778842),(152,75263601827451043970506784),(153,9298275989428407902297),(154,139102986444957),(155,8154168030943002083464),(156,1053968764360048690),(169,71031550058811963733065862),(172,105563586428961),(175,1035933477881298977),(179,1139547611030438081),(185,1139512972722200634),(187,12953297049),(188,139102986444914),(189,8671010148973494280327),(191,128648968003619),(194,1819509227992186914),(197,864776896872423488),(198,4464621029226292109353),(200,1139509118525702176),(201,15570853990),(203,10846928735012546469894),(204,486447589735653418),(205,704545),(206,12953542809),(210,1179738),(211,116004383023126),(212,12214255649),(214,96768768688143),(216,891353100192596835057327996998),(219,277330306792439746886575341625),(221,6715299453201998872663),(222,14832787611),(224,1139547609016713330),(226,9298275989429750079520),(228,163425616307353245215308726278),(229,13724936103721805086776),(233,15053052125886106165314),(234,594267440622727417379978412057),(238,4464575989931483717654),(239,1010189298781438891347935494169),(242,8633778840820672847931),(243,65288156192370657376477319),(245,83016886444070),(247,91819354816567),(248,1139542662825082994),(249,69517846831832392396324943),(250,292759817054060569),(251,1121525515402305711),(252,1058472917770231922),(263,76171476738744539442241561),(264,1121496924475826326),(265,15168151666),(266,292766414526455825),(268,409863304178384925),(269,16712114290),(270,8117414171977224265882),(271,55313890563351764820819982),(272,544992186337779753),(274,102265051127866),(275,16980549746),(279,8486322025257252274310),(281,41210834812539131133794053560097357938),(285,1085473625417834649),(288,9298023783449416671265),(289,131951596675161),(290,58035154640940006470066199),(292,436896997308817433),(293,134155586650226),(295,134155586912370),(296,105563317084184),(297,115456573587507),(298,102816619585650),(299,9002443503568106971187),(300,134154512908402),(313,563009333223759931),(316,6899906522572792053874),(321,16617195864489124568339110882378334214),(322,129208120270962),(328,15705333875),(331,58639802121807689665306758),(333,134705946517679),(334,864787345521631265),(336,9335174031757284933784),(337,1139547607540367512),(338,842273745968218226),(341,106113610752145),(342,63228026224707),(350,1134990677303369817),(351,1058473471284781170),(358,139104933027954),(360,1139531664353321110),(361,1040455772226838663),(364,117112149532786),(365,14228807795),(370,4243233078744281964594),(371,807171665994927526810191773768),(372,76469022621574281231269920),(373,1040434330609311919),(374,1135009371148263485),(375,16712007869),(376,134704335839346),(377,106115422748829),(378,15436898419),(381,1139531664554434669),(384,56219293759581809543667734),(386,136903292018802),(387,1035911484024758359),(388,75263602093200811555496081),(389,129208120131698),(390,9298275989426595807264),(393,55011880861242940744990752),(395,127558852821209),(397,1058473471284658290),(399,819740901806399542),(400,101709188038688),(408,129205704024239),(411,12064621030353373036610),(413,9150404801458388541468),(421,101167351881842),(424,15704358979),(425,138550948626528),(426,134155586928754),(427,13423403142),(428,136903694671986),(430,7084067686642341847062),(434,127008157278374),(435,127008761258150),(439,128102769434758),(443,684626314707722264),(445,126451421331553),(446,13691871370),(448,7181451341),(449,139104932790455),(452,76171181937670408070619168),(453,127008760971415),(454,1080947479962943520),(455,129207784546474),(456,37783396492986990254022711),(458,547231159739103878495264227476),(459,1135043457754267763),(463,124259378307186),(468,105563317551137),(472,9187564028380759654553),(474,4243188036150669828125),(476,136905574072434),(481,1425454),(484,139100771729565),(485,9298023757610289201184),(486,1139544862318485597),(487,102158438020457321854566470),(488,124257230536818),(489,1139547610090455154),(490,14228807826),(497,16711958642),(498,7859263322892843270280),(500,72846525437937515333279914),(501,1040433231030509718),(502,1053968764360220768),(506,1017916332539568242),(507,1053969318680060019),(526,1040432681274695833),(527,1116998272918601785),(528,76472675203001115532853273),(530,8855139800491848597592),(536,139103388975218),(537,33853797224871843596697634),(538,1080947480969617497),(541,128653061865561),(550,837753100084912186),(551,563012631691485213),(553,9187518986886189301898),(557,2515266406971510306941989988876316),(560,127553550098519),(561,72539681625894416395108392),(562,16107405340),(563,8523238035801391882410),(565,1058473471284674674),(567,846779546565165170),(571,1139547610761625714),(572,194621209362531),(573,194621209395299),(574,1597554),(575,68613440138143526198296711),(576,1139547610493157490),(577,136903292051570),(580,86321931640974),(581,942181),(585,517966739612033046),(589,15168323698),(592,5608458770086332391440),(596,12281446447),(599,136904768413846),(600,12685074582),(602,12282282137),(603,76171476923422911161360416),(604,2028404386284037923462673126735878),(610,9298276038364058402992),(615,517973337956999210),(616,4243215057748434214934),(624,76170960531665395644809264),(626,1139547609687883890),(627,76171182126824891492335663),(628,3948044634570407501871),(629,4280162589091381600311),(631,1135039063265132748),(636,9335137989766931824828),(637,1135043453593067613),(638,1058448728581857422),(639,1135039063196958762),(640,864776894657552411),(642,1080992561818869856),(643,4464621020978478514208),(646,60452784986834513400307854),(648,1139547609419415666),(650,57181517643814),(651,131951596798041),(652,8486020237347470893078),(654,136904365760626),(656,3800466176182080249878),(659,124256760512626),(660,136905372786737),(661,1139547610694869106),(662,136903359094898),(663,6899911046513921441906),(664,8486020237897226706966),(665,846779546564911218),(666,16376160370),(667,103366643630194),(671,1121528813870399705),(672,8486020236247892090902),(673,4243192539750297198647),(674,1675407238955417684),(675,548886),(676,1121528813870317682),(677,1035913683047768091),(678,136903694753906),(679,136351924822074),(680,15168135282),(681,1085464276884332678),(682,85768349900827),(686,138546787590233),(687,864776898751496253),(689,1099007517198622834),(690,76473745564581683512410226),(691,846779546565034098),(692,14094409842),(696,720660613043462279),(703,134155587002482),(704,486447590205513807),(708,1062978719843836079),(709,138544975421518),(711,136355548889177),(712,105563317993505),(715,76171476905408513859387414),(716,139102986150002),(717,14351864145614343323654),(718,106664910053514),(719,8633923006042635354226),(720,63779392569394),(721,9335043412525758087282),(722,15089733908562725388294),(723,1842027226129039394),(724,96766688043142),(726,106115422830706),(728,1121530462802215026),(729,136903694426226),(730,20771215883096574528309364107185029154),(731,56825306493165181198278796),(732,1134992874514612256),(733,9039422560108445917239),(734,100615582826610),(735,508942495779127313),(738,3350823),(739,4612231007314721300512),(740,1116998270368808993),(741,8523413684425008275478),(742,1116995522328051832),(743,76167934882819243250024472),(744,7718191139),(745,1116998270905647194),(746,6789226060327208894534),(747,16980345011),(748,126456722677824),(749,15705358563),(750,2028471242602572963435951522136070),(751,1053895095537590298),(752,14647165200672710262850),(753,98410049232934),(754,15052993570294320398402),(755,3288653839),(756,14832705692),(757,105563585888289),(759,3187027),(760,47153494035810483368894497),(762,463924643528040486),(763,614076294640189577251183665216),(764,14942313105852063088706),(765,124804368777350),(766,1035908187906162790),(767,1058472368484507787),(769,4243233078744281899050),(770,977397131307974850),(772,623967723556314541871235342368),(774,544988887400505376),(775,1053969317538873459),(776,72544182690003443488702478),(777,4612231017210392879133),(778,17115838850115866569862451978368598026),(781,702641815480746012),(782,1116972981198831736),(783,1053922586415644778),(785,69821923213377438257037427),(786,134702725046426),(789,7084346957653296545808),(791,1139543212648317132),(793,69519949927279535533473871),(796,1116998272919207993),(799,1040432130981716083),(800,9150287688078612643899),(802,4868228962204415992236646360350785),(805,83569393803297),(819,837755298503933984),(822,594269254011623487355037900822),(827,7748434218219788238904),(828,122408203798455938494070850),(837,864793393505976353),(840,131957099675745),(843,70729244834935410900008992),(845,105562780581921),(846,4243043903368260198426),(847,864770299802632225),(850,9150404799261445906470),(851,1053921484755968033),(852,74960485203600910018412576),(855,8486367013419199496214),(856,1116978477548396571),(857,4464621029226963460152),(859,16980345017),(860,95667176087598),(865,864774697849143329),(866,1053947876122378273),(867,16711688349),(869,16107651130),(870,436896998114123801),(876,972865490711134344),(888,522480784801194034),(893,1966170),(927,7584038991),(937,1121523866068074647),(946,544988887064920134),(948,4464621029227030569039),(969,16106864719),(976,1085463728604979342),(989,1085494517279613073),(990,16644964472),(991,1117019159009239136),(993,136902151209120),(994,864776896872398881),(995,1058448728514674830),(996,508942496047759407),(997,508942495779250208),(998,1080949679992873053),(999,8855301932277457191000),(1000,1040428282691068039),(1003,562985691509096496),(1004,109962371203209),(1008,1139543212648317130),(1010,80273610948694),(1011,80273610948698),(1012,1134987379708313724),(1013,864771402066083904),(1014,80273610948704),(1015,837749804301860922),(1016,819735405792378934),(1017,8891875626916033855513),(1018,1040432131183337622),(1019,136351656386614),(1020,1116998272918749241),(1021,14315123807345938333762),(1023,103366643826827),(1024,1135039063197065312),(1025,6899852479376994861102),(1026,102814740168794),(1027,626464155041642236055568965658),(1029,1080966171660509242),(1030,9298280537558256320614),(1031,864774697379110967),(1033,7158178969948368552070),(1034,2028466290842674116885172300431366),(1035,1044962120432017583),(1037,5906292803),(1039,562985690770702365),(1041,702628066148712473),(1042,15503745190),(1044,80273610948686),(1045,74959857717000498802024471),(1046,842269899086766219),(1047,132505715417264),(1048,139101174431901),(1049,16912711773),(1050,702640713217277984),(1051,1085464275340427320),(1052,770174366729855055),(1054,292764765259038737),(1055,6494024117452704669832),(1057,16174678125),(1058,132502963200105),(1061,12550873242),(1064,6973621448971180490896),(1065,544998782736703544),(1067,6862977013326143496327),(1068,66496823744058005491163275),(1071,55616491349509745386061958),(1072,132506721984687),(1073,1121528813870047398),(1074,563016481592983602),(1076,129205167079563),(1079,463924642386993199),(1080,131947838431249),(1081,1035927981665894553),(1082,544971292731113504),(1083,16106922001),(1084,544997684231733304),(1085,1139543212648317098),(1087,139102985822269),(1088,1139544862318485724),(1089,1116999922856960055),(1090,517967838720778295),(1091,139102986403957),(1092,1040455772025577647),(1093,16980476124),(1095,9002812801486598889555),(1096,69517477811373728655401039),(1098,1121528813870317752),(1100,134698295296056),(1102,517963990765748250),(1103,139104932823256),(1106,1139543212648317149),(1108,7084252354570109820987),(1110,1117025214578606280),(1113,16712007896),(1115,4612231017210057261081),(1117,129204361674891),(1118,1121530462466408600),(1119,684627416971264024),(1121,7084369463005371957271),(1122,517946396431925270),(1126,517946396431958042),(1127,14564253830),(1128,127004734251107),(1129,563016481593032760),(1130,563003285842837578),(1131,517964540790104090),(1132,2028466291749516060052333485178886),(1133,37783396492986990186684471),(1134,117570471080877648846643206),(1135,100063276326966),(1136,127558852821192),(1137,7342524800849396482188),(1138,136905372786864),(1139,1116992773347090489),(1140,562999985160208413),(1141,9297996735461225529376),(1142,8891875627465789669401),(1149,693638465322098830),(1150,693638465322098827),(1151,7564079388915934544008),(1152,139104932790425),(1153,127005338452103),(1155,563003285842886688),(1158,139104396075184),(1159,12550856857),(1160,463919145969901590),(1161,132504104468625),(1162,436899747295928345),(1165,121502545149984),(1168,1121530462130856089),(1169,292766415130460189),(1170,1035929081647349934),(1171,463919145969926223),(1172,873798944970555530),(1173,544997684231815238),(1174,130307362480202),(1177,8670987639222433071242),(1182,71031550081329405268262944),(1183,788217906056052881),(1185,481935743771099215),(1188,132506990280809),(1191,136905372827879),(1192,436884901674221593),(1204,123617277192009961460531234),(1207,124806851911818),(1209,132506721984657),(1217,75264635322574957228515506),(1219,132506654941360),(1223,132502896590993),(1226,136355079987412),(1227,96768768688283),(1228,544999332492271641),(1229,16617195862012337906097615151594356742),(1234,4243215057748501389391),(1236,136903694680181),(1238,468430992672743503),(1239,139104396075228),(1245,1139532215182966941),(1246,100617260572822),(1247,481939041164943371),(1250,436884902009831449),(1251,14905419598461042745378),(1252,8891812585319558627398),(1256,396364601266618375),(1257,517963990832963606),(1261,12550750362),(1262,517963990832963654),(1267,562985691509030944),(1268,139104932823228),(1269,213862662848611),(1270,1085463728873414798),(1273,76472675203001665288863776),(1279,1139544862318362829),(1280,12282282134),(1281,15503646855),(1282,3837386685927263756335),(1285,1121515617918664857),(1287,562985691509096480),(1288,136905574121655),(1289,139104932921527),(1290,139104597278907),(1291,139104932823227),(1294,8597223194669492920470),(1299,8154420235271450837128),(1301,87970459901975),(1302,136128068501605072126751667837006543773702),(1309,414381199000559645),(1314,819741454247182390),(1317,16107618358),(1319,819734303528837174),(1321,100065222598710),(1322,1058448728716075162),(1325,131953609941046),(1328,14315123796898765725730),(1331,14905419607257471377442),(1333,563016481593114706),(1335,436899197137166362),(1341,14564352146),(1343,8633913992245169733770),(1344,14564352151),(1346,129207784259722),(1350,4243233072696968011855),(1353,103366643761299),(1356,1058470169058599051),(1358,96216864923744),(1360,8633913992245169840270),(1363,12550791307),(1367,102816619372694),(1371,6272586602631016144947),(1373,6789122481387425939592),(1375,1139544860371943580),(1378,517946396499173414),(1379,4169256924873861890073),(1384,100065759912075),(1386,873799495061913738),(1389,84122774093914),(1393,131954281029696),(1394,16107700288),(1395,131954280882240),(1404,562985691509047338),(1405,8855094756801476567119),(1406,837758051645251642),(1407,102264245854266),(1413,106664373141647),(1416,864770299802542144),(1417,127008760971398),(1418,127008760971407),(1421,1134986277444886544),(1422,105560029061184),(1423,12550873258),(1424,1139544862251368636),(1427,14832787602),(1430,12483428410),(1432,657604719695413345),(1433,85221144526906),(1437,16106922074),(1439,837755298839748666),(1441,1139543212648366256),(1445,79171347497039),(1446,9664471130),(1448,136349106503777),(1449,138548934877277),(1454,2028466291749516073564784185065478),(1456,56825417187140972093505674),(1457,842261101517365390),(1458,1058470169796796554),(1459,1058470170803527855),(1460,1080947483117035607),(1462,1179734),(1463,1966224),(1465,1040455770549117063),(1466,1121530463741853880),(1468,1053944579198673062),(1469,544997684567400496),(1474,139104932954299),(1476,1139544862318485692),(1477,481935743771074586),(1483,517972787932479526),(1486,84122774093878),(1489,16644243545),(1490,83569393999950),(1494,1080947479962837016),(1497,76472675504782428916056208),(1498,12617998483),(1500,102816686727318),(1501,436899197607362634),(1505,7969822190145430036616),(1508,129758144512204),(1509,14564303000),(1510,100617059221639),(1511,132506721837201),(1514,517972787999858726),(1517,138548129792097),(1519,85771571437596),(1521,468430991934480422),(1522,12349530259),(1528,1117024664487215270),(1529,16107561103),(1531,792729752423284875),(1534,8121000024),(1537,7158165463547801387146),(1540,1135039063265132714),(1541,63228361768982),(1545,481939042305957930),(1559,517946396499173398),(1560,139100771729562),(1561,139104932995265),(1564,8486340006664909479994),(1565,7181434955),(1568,468430990793433135),(1569,544988887400054809),(1571,702641815480746077),(1573,8633913992795529527434),(1578,508942496047685664),(1584,134703195054263),(1587,106115490054177),(1588,623985859804967667872587481233),(1591,4612231017210728603704),(1592,1121530463808970936),(1595,8892375547365393129528),(1596,1035927981665935530),(1600,563013731606028348),(1604,1116976276981907488),(1606,436899197137412125),(1634,689133765914607694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad4382854f11a5 0xa3c32781730e0e 0x235c469882a82e7 0x4a0d9c9d308e2) (w 0x1f4404083a58912 0x1f5c2e4820b010e 0x2052040c747141e 0x1eaa1e0c0d701b2)) (q (w 0x8f4474868d0102 0x2540d984110fee 0x2061e289430016 0x2540408c6f0e3d) (w 0x1e3411e88648103 0xa9c15a80810dba 0x150a040c3c5051e 0x20402543d988e6))) (q (q (w 0x27744cd84388103 0x148c08c80d90a7a 0x8f41e288d704fa 0xad43dc841107bf) (w 0xfce3cd86ad051e 0x1b7437584490101 0x61c468441b854e 0x33413d8543029e)) (q (w 0x8f4163827d0222 0x20cc389816905c6 0xa3c04a80810892 0xc2040c41b0096) (w 0x4c0d082090372 0x4fc02a811f0296 0xa3c13182650282 0x2d4c0b484430e96)))) (q (q (q (w 0x2043c7800b07e6 0x1a7a02ac04b0836 0x3340888151127e 0x1c4413e82c70622) (w 0x1c443c0823d05c6 0x25402a86db0ee6 0x156153800b051e 0x1d7c46d82b50eb9)) (q (w 0xa9c02a874f0dae 0x283c33540558096 0x25402a82510ca2 0x2eb202ac173051e) (w 0x197418a820b11ca 0x20614782510ca2 0x2020a0c30f15cd 0x1fda040c095056a))) (q (q (w 0x1b640668403158a 0xd1c2f4836902d2 0x12744708317030e 0x2e242858291093e) (w 0x98c35b8267009a 0x292a18bc28f054e 0x1e4c46b82c10062 0x110c0b780870282)) (q (w 0xa3c15386b7046e 0x25418b820b0016 0x80c26a8bf08063 0xc5e1f382da8283) (w 0x17a426a84c711c1 0x2ec0a5811f040a 0xce4263819286d3 0x54c06f83688673))))) (q (q (q (q (w 0x2c840a081a10672 0x265a0a0c00b091a 0x3406f80bb03b2 0x3c62541538016) (w 0x2a3434b400f8296 0x5440b481a506d3 0x76410088fd029e 0xf9e005804b012a)) (q (w 0x1b6451389950325 0x8142a981471616 0x110c24683e7131e 0x2c007829116e6) (w 0x6940ac836887cf 0x76441f80570276 0x5340a280ff040a 0x2de40a9800f07ce))) (q (q (w 0x110c18b8141121a 0x99c12d804d04ca 0xc415382630d6e 0x12c14780950016) (w 0x3fe48d89f28063 0x194432e8ba30cd2 0x254040803104a2 0xc602a8173051e)) (q (w 0x16dc47d80691989 0x4dc00580870912 0x2c043826304ca 0x1a6c2f589bb0082) (w 0x1d4439284430c1a 0x12c3ae86b7012a 0x1540188657056a 0x110c35b88328063)))) (q (q (q (w 0x204c2858b728083 0x2afc2f4833d11c2 0x98c00a86b7009a 0xa44425812704ce) (w 0x6ca00acb1f039e 0x17343f488050822 0x15609381e91006 0x2dc3d088d70349)) (q (w 0x10400a80550342 0x52c0e781250522 0x5c3ff81110246 0x98c12d884b163e) (w 0xa3c04a82a7056a 0x10421e40158016 0xf1442581110246 0xc400a865b0cb2))) (q (q (w 0x101c44a8ba2802b 0x19ac1d58665120e 0x191a018c65b0cba 0xb5c1e4811114de) (w 0x19741518ba30322 0xc432c865b078a 0x5404a82510cae 0x94432b803105f2)) (q (w 0x1eca018c015012a 0x1065ed880d179e 0x110c22483ab142e 0x156005848d08e2) (w 0x12ec29f81f70521 0x1543bd4081912a 0x50600580810f12 0x2ccc0d0803b006d)))))) (q (q (q (q (q (w 0x2dbc005808711f6 0x274c06689dd068e 0x107400b82bb00aa 0x50439f800b0102) (w 0x5bc1848058806f 0xdc2038b6f00ab 0x1d7a01bc00b0102 0x33a02cc74f120e)) (q (w 0x16417c8b8509ee 0x18c402a84071416 0xdc392875110ee 0x165201bc00b0102) (w 0x29c44c82f91236 0x1d4420f875d0822 0x10b20a0c017012a 0x524082810906da))) (q (q (w 0x9b42ad8c310286 0x2a343d5415384c2 0x5c23884110efe 0x2c20e80370282) (w 0x1dcc546878682e7 0x54c2ca844302e6 0xdc0a0801705f2 0x1fa20a9c00b083a)) (q (w 0x1f9c30e87ed0b8e 0x434064842c82e7 0x184c3d54191820a 0x250c3d686870e32) (w 0x5a441981a5078a 0x12943d080290322 0x22c07181a105a6 0x107404a8291002e)))) (q (q (q (w 0x154c06141918016 0x7ec10082db11f6 0x30412689db0176 0x2c4c0b9812701be) (w 0x50455380170322 0xa44005841d006e 0x4c44187f08177 0x2ee0a980ba8183)) (q (w 0x49c00981a10f8d 0xcc40e789db0296 0x2ee0058aa70176 0x2dc0d087c70521) (w 0x49c4ed40c38116 0x2c0e78b650bf6 0x54e5f9800a8283 0x37c0a988fb16dd))) (q (q (w 0x30c19c8013024e 0x2a9c24680370176 0x2d8c04940378016 0x2ee0a8800b154e) (w 0xa740ac82f71525 0x68405d80870402 0x43a05dc00b012a 0x9b40648407157e)) (q (w 0x4140868123059e 0x824014814f0372 0x2c54252838b1626 0x2c04a82910176) (w 0x502014c03702a2 0x2a9c01487c70116 0x6840a040bb8016 0x2c55380290176))))) (q (q (q (q (w 0x263c03781588053 0x48c4ed40bb839e 0x9f2061c98f02b2 0x53c06680e30182) (w 0x9bc11c824d053a 0x48c31280c505ee 0x3060a881a90016 0x200c064c5f10fd5)) (q (w 0x21c1158b6316e6 0xa4406180c102b2 0x54401480810176 0x7a420e8aa7006e) (w 0x5404a80310016 0xa0451588cc8053 0x1e844c781870372 0x2cec01bc087047a))) (q (q (w 0xa437b877302de 0x54005841d0db6 0x1d3c3b98b4b01de 0x1bcc10c867a8103) (w 0x22545b740bb8e1a 0x153a060c0ef002a 0x101c20880c10c82 0x12c04083c5106a)) (q (w 0x5a40a880ef0052 0x30e10c86808183 0x2bf2087c7130df2 0x26a42754141991a) (w 0x19cc338868d02a7 0x2ec20384110282 0x10740dc810f106a 0xf1404a80150016)))) (q (q (q (w 0x3bc014804b0102 0x18da05dc16902a2 0x30438986f9017a 0x5a405d82050416) (w 0x2c0148095028e 0x31c443840bb81de 0x18dc3a885230a72 0x3043fc830e8183)) (q (w 0x1c4c36e823d078a 0x2e243c340c18416 0x164c26f8199046e 0x50429c85228283) (w 0xf6436e41418ea2 0xa437c804b0102 0x3bc00a800b083a 0x3142218bb28323))) (q (q (w 0xb04438887b0bbe 0x1d441e281910282 0x82c31b80bd047a 0x304171878f05ba) (w 0x107436e87130176 0x12c04086f9002a 0x25400580ef0052 0x53c0668280817b)) (q (w 0x7fc2fd8b128183 0x2f7a0a0c08b0112 0xa40258191876a 0x69605e808101de) (w 0x42408283650085 0x5340ff8141017e 0x2cc20a0c00b0116 0x61c0d080c10242))))))) (q (q (q (q (q (q (w 0x6940a082090912 0x3bc00a800b047a 0x107452980bd0176 0x2f407780150016) (w 0x3bc01480bd15fe 0x20943118012817b 0x3bc0148b2c8183 0x69606281088283)) (q (w 0x4aa0d9c8cd003d 0x6cc08480ad034a 0x10740a7811100c2 0x6e40778029002a) (w 0x3020d9c00b03fa 0x5040d980df01c6 0x2ec00580bd03f6 0x4f40858042817b))) (q (q (w 0x15c0628bc30276 0x17ec11e81008087 0xf1400a8043173a 0x3bc014804b0102) (w 0x52406f80cd0176 0x101c4e9404381c6 0x323446286708217 0x5060dc83c5021e)) (q (w 0x231436a80db1495 0x25408581410086 0x51406680810096 0x3bc00a841d0052) (w 0x53407180c1030e 0x1c1a021c00b01be 0x101c2a788d51202 0x74437f89d306ea)))) (q (q (q (w 0x10c37986f90fde 0x2c06680df01c6 0xa40258081078a 0x941b7404381de) (w 0x15e405d80bd021a 0x3bc00a800b00aa 0x43c2088b50804b 0x64c5fb8013017e)) (q (w 0x2f4084810d06de 0x2c04a848d0176 0xa40258081002a 0x10c01281b901de) (w 0x5bc01d810c804b 0x22c0d08207017a 0x30607780150016 0x29140a0c8cd0fdd))) (q (q (w 0x184056812b0367 0x21c47d81090222 0x2b60dc800b02de 0x43e0ac8835021d) (w 0xdbc0c98013017e 0x94084810d17ee 0x2c24680bb017a 0x3bc0148095002a)) (q (w 0x10c06081b90102 0x107401480c1015a 0x10c07780150016 0x2334112843c804b) (w 0x4440308141023e 0x128a056c1b9078a 0x21c100810506de 0x2c0b48489017e))))) (q (q (q (q (w 0x42634586668183 0x43a095c08711f5 0x7c056812b0372 0x12c0408025080e) (w 0x3bc0148015083a 0x43e0058043012a 0x43c5fb80c10bf5 0x2f40a78201162a)) (q (w 0x233c056812b0176 0x10c04080290096 0x2c20e8025003e 0x215a012c0ef002a) (w 0x2f40b7803b1576 0x9404581a1040e 0xa400a800b0086 0x484049402581de))) (q (q (w 0x201c33840438912 0x110c59f844b16a6 0x1a74340409391ae 0x2b638986f90dba) (w 0x23ec08880430126 0x1b5c55b82808087 0x19c419d8c2e8177 0x42c02a81170a02)) (q (w 0x24e02580931016 0x1be4060c5550159 0x10e2049c0bb0126 0x19c09e83710886) (w 0x2f0c19c80910026 0x12c1e2810b00aa 0x2c102822b02de 0x37c0a48093018a)))) (q (q (q (w 0x2f41158043019a 0x12341048205030e 0x20404a8015083a 0x240c07780290096) (w 0x2d82021c00b004a 0x224033c851018a 0x51c0a682030296 0x2b2048c00b010e)) (q (w 0x24e2328117191a 0x24c41788e50859 0xf1420383f10212 0x16a408640ad8096) (w 0x2f442f8091015a 0x10c0438147029a 0x107404080251206 0x3bc00580150052))) (q (q (w 0xf140494043812a 0x104c1804081802e 0x1b6c32d880f01aa 0x5c36580c10102) (w 0x19fc17089c48103 0x1b6c388865b101e 0x24600b81bb0322 0x2cb2049c8e51745)) (q (w 0x24604080930122 0x16fa056c5910625 0x1c4c36e86370526 0x2b404984130a2e) (w 0x164400b80910062 0x1d42048c043012a 0x6c07440ad974a 0x2ee25086368037)))))) (q (q (q (q (q (w 0x2f65d188e516d1 0xac02e825b1251 0x67c412802b833e 0x524618859680bb) (w 0x16441238bb9019a 0x235a060c0950086 0x4440948805188e 0x524093828d0346)) (q (w 0x30606082471096 0x18dc34082150df1 0x1741e180c1106a 0x24405e801b0b22) (w 0x2dba048c0950086 0x2465b6809111ca 0x18dc3c6829f1079 0x274c39640c18cba))) (q (q (w 0x12f414484f9019a 0x144c2eb83030d6e 0x3042388443038a 0x6c2c88b6f11ca) (w 0x17435c40bd817a 0x1cc401586be80bb 0x10c5b680bd00ba 0x10d2015c091012a)) (q (w 0x24c05680bb075e 0x3544e9405d802e 0xeb431a86270123 0x1b5a05dc01706ee) (w 0x2ec3a786570122 0xac00b804300ba 0x1b7406a849280bb 0x145a05dc65d002e)))) (q (q (q (w 0x18dc05d8093075e 0xac021805d0ea2 0x274c066821e8057 0x1d4431b80bb00ee) (w 0x1762c887730e26 0xab4245833705cd 0xeb41db83b3088a 0xe7410f407788e2)) (q (w 0x1dc066863113ba 0x2d3400d848d13a6 0x196a049c05d0b22 0x2f636d871112a2) (w 0x1dc31086cd0c4d 0x17404980bd078a 0x22ca02ec591091a 0x101c5d180778976))) (q (q (w 0x7a411a8b6d00ba 0xac10580950086 0x2e8c03b823680bb 0xac0218095080e) (w 0x2e24501860e80ef 0x3743ae829f014e 0x1c340cf8863018e 0x24e0218657012a)) (q (w 0xf1404986cd0dad 0x10c3a787510cae 0x1741e18b6f00ee 0x155c14985ce8127) (w 0x2254638801f101e 0x2c4418a828f0c72 0x2b5205dc5910176 0xc840cf88250c7e))))) (q (q (q (q (w 0x164404980bb0036 0x1dc10580950086 0xac02e83c316de 0x1fd43ff859c8057) (w 0x12c0cf8247018e 0xf0c0158729002e 0x25bc589402b80ba 0x209456a83eb01d6)) (q (w 0x1761fb819f1176 0x1de0bd85fb16c9 0x2dc049c3390025 0x2ed403b8291019e) (w 0x8ac2468aa705f2 0x2b1432740778056 0xa445f881d5030e 0x2ee00b8ba31496))) (q (q (w 0x4da060c16b0101 0x135444589bb007a 0x2ec0098903016e 0x48404386390672) (w 0xac1158081023e 0xf624680950086 0x2de2fd84d51205 0x7ec41283671375)) (q (w 0x27a42c980b7150a 0x47c01e80cf0aae 0x53c04083030242 0x10c04a80770182) (w 0xf6015822b010e 0x7ec03688e30949 0x1de1158c0909de 0x1b4437581a913cd)))) (q (q (q (w 0x17ec48181b9119a 0xa4c56240b7812a 0x61c0d087f1117e 0x2dc03b812514fe) (w 0x48c090811f0d96 0x2540b5814f0222 0x82c04380170086 0x2de01e802b0456)) (q (w 0x1c4c3c7881f0d01 0x2dc07b8833071a 0x254105822b007a 0x13fa01ec02b0086) (w 0x24a05bc833071a 0x2dc17c8bb5019e 0x3dc040882d09fa 0x24e04382050372))) (q (q (w 0x444091811f0365 0x6e40b5814f17ee 0x42205bc087040a 0x2ee5d18639158a) (w 0x2e8c05d831f0211 0x2dc0438207030e 0x10c015803d0fa2 0x17dc39040bb812a)) (q (w 0x2ed461882dd0622 0x30631c80f7049a 0x3043f880910fcd 0x20b404c81430d4a) (w 0x23945d180bb0062 0x2dc04987bb008a 0xf43e88207030e 0x5c0218095091a)))))))) (q (q (q (q (q (q (q (w 0x1f6201ec02b010e 0x25c04c8071067e 0xa441c54045840e 0x276c0fd81cf00e3) (w 0x254022822b0102 0x5240a2802b010e 0x116021803d15a2 0x2cea037c06f00e1)) (q (w 0x101c038cc0b13a6 0x2e8c0384081802e 0x203c6174091802e 0x5c2398a4b0a86) (w 0x26ec4f440938d96 0xd9c05bc3030133 0x7640498bf100ee 0x254412820900de))) (q (q (w 0xf45688145019a 0x8ac04380450086 0x204459406f8056 0x16544dd84bf0103) (w 0x20205dc3030aae 0x231427040818932 0x1dc3a984a70cda 0x82c06680bb0102)) (q (w 0x3b400881870456 0x276c36580910342 0x254115806f03f6 0x514066802b010e) (w 0x114021803d0292 0x4fc2c6826e80df 0x24c27784d70606 0x2c40558149019a)))) (q (q (q (w 0x76404b806d06fa 0x1f440768045015e 0x21c0378205028a 0xae401e8ad10056) (w 0x143203bc0950086 0x262040c2070f76 0x13bc3a98303097e 0x764040809300ee)) (q (w 0x25c008806d015e 0x1bc3e8820501da 0x3340a28ad1008a 0x10c04a8087007a) (w 0xeac1c440118056 0xa8412280470196 0x13ac23985390202 0xa3c40783c50a86))) (q (q (w 0x5c525823d0786 0x25402180110d96 0x230c3e580ca807b 0x32a022c27d048a) (w 0x40412288c318aa 0xf142a182dd08e6 0x8f4022880f007a 0x4452583c30d96)) (q (w 0xf60218017012a 0x1161e286cd0e25 0x1c42023c80f0526 0x110c10e4045808a) (w 0x54407b82dd0222 0x2b1c3e4889d0872 0x105c2068517102a 0x6041e289d3015a))))) (q (q (q (q (w 0x9fc0c7827d047e 0x1bec00b8a4b01aa 0xf40188047008a 0x5c021848b1496) (w 0x4604a80110786 0xf63b985290179 0xf400b846113a5 0xf625d801701aa)) (q (w 0x196c32785bb18e1 0x10c01e80150052 0xf60088095002e 0x12ec01e801f1165) (w 0x246c21040118022 0x6a436e86e9003f 0x146c366403d8da2 0x274c13e87730ba6))) (q (q (w 0xf601e80d51746 0x193c33482e907bd 0x196c324865f0c9a 0xa412886510cae) (w 0xe5c31c8ba3002e 0xf402180950022 0x445d18639072e 0x460218095002e)) (q (w 0x1d443ae8163003d 0x1d1c4c384f8803f 0xc5421082dd0416 0xa4424e40298622) (w 0x15bc29c84a71102 0xa40b1878d0ada 0x1e34429899a807b 0x1fc23884390d42)))) (q (q (q (w 0x3441a3803d0886 0xf144e989dd01a6 0x24542218028807b 0xa601e87730d86) (w 0x15b201ec4210f79 0x1e243c687c910fe 0x1e2201ec03d02c6 0x110c03f84710f96)) (q (w 0xa600f8029007a 0x17e401eca67043d 0x11140668349073a 0x27740b189150746) (w 0x1e34355874513a6 0x7c014829f0efe 0x1e32014cba30916 0x1f2c304404589f6))) (q (q (w 0xa7c45b878f02c6 0x1e340228914808f 0xa65d18029008e 0x1dbc1d588ed0ed5) (w 0xa43b1819b0e9a 0x285c3b840299746 0x66c23889070886 0xaa444a40458096)) (q (w 0x114023c4070486 0x6c01487610ec6 0x11604a80430022 0x16e2036c0a91421) (w 0x5241f7826d18d2 0xbbc44a8c71028a 0x58c1548a13095e 0x8c425d806d0826)))))) (q (q (q (q (q (w 0x4400d802903d2 0x11404a80430056 0x104c054857680db 0x20cc212406f880e) (w 0x114c277805b09ce 0xa84217833d0686 0x98412f88bd0aee 0xa2425884a7097e)) (q (w 0x1bc03880cd095e 0x1b447281e917ca 0x6c01482a9008a 0x4404a80430056) (w 0x33450e84ae8057 0xaa4015806f00e2 0xa4022806d11ca 0x4400d804303d2))) (q (q (w 0x1740084029812a 0x19ac06682d08057 0x11c448389d30886 0x1140238ba2808b) (w 0x94432e865b0cb2 0x2541e18029002a 0x4601580110086 0x1c8200ac2950621)) (q (w 0x141a014c2ed1152 0x2162015c2950822 0x15743dc404582ea 0xa417686ec80bb) (w 0x81c0f7814e8053 0x1332036c6dd153a 0x1c6239806f9002 0x8e420083bd0381)))) (q (q (q (w 0xa3c03bc0d504fa 0xe4c50585650cba 0x1cc417c84e508ee 0x20620386dd002e) (w 0x197403b82a90db9 0xa3c2038a0b0ec6 0xb3439884810ae6 0x24627284770726)) (q (w 0x24425f89bb03c9 0x110c37c87730e62 0x364201409189ca 0x10f421f8b5d0732) (w 0x29aa049c46d074e 0x1bbc2d683270652 0xc9426981b90386 0x106420040998652))) (q (q (w 0x1ad4010865301aa 0x9c39387490132 0x21840194021864e 0x132401087450976) (w 0xf0c0e184d28043 0xce3778329064a 0x8a4264884306a1 0xe82010c0210066)) (q (w 0xc8c26981b9035a 0x1d12019c329064a 0x23426f8875129e 0xc9419183a106a2) (w 0x18b401087090992 0xce019820b0456 0x2c39789510ca5 0xc8c26983a103da))))) (q (q (q (q (w 0xf0c3848329064a 0x8639180210066 0x221200ac2e30029 0x1d12019c3270652) (w 0xc9c19183e30eca 0x1ce414287270e5e 0x1d12010c0110042 0x101c39784110b66)) (q (w 0x194c191832707fe 0x266393854701aa 0x59439740338066 0x8ac384862d062a) (w 0xfa4289820b0452 0xcc37781cf0b12 0x8404c82f504e2 0xcc43786b48067))) (q (q (w 0x8439a83290646 0x125c13b85468067 0x8439a83290646 0xc8c4e440338066) (w 0x8439a8329064a 0x1cba010c0330e72 0x235439740338756 0x1d9204cc327064a)) (q (w 0x1c8a054c3270646 0x86010873d0066 0x101c20989210ca5 0xd52019c0210da6) (w 0xb3401940ab873e 0x1cbc14180a90e8a 0xc8c39380990e92 0x434c8733066a)))) (q (q (q (w 0x639583330006 0x419383290a49 0x194c07282110472 0x206c20884130e8a) (w 0x1cbc39380210da6 0xe13082108003 0x126c293852d0465 0x16da010c47d050a)) (q (w 0x14da019c06100ae 0x10cc2b7406185ee 0x2a65d189148133 0x2be221864b1911) (w 0x32245d1820f0335 0x2bc38f802f0dd2 0x19aa057c4430cd2 0x2c6107865b0722))) (q (q (w 0x2a407888d30e41 0x6a4017825106ba 0x1fc0cd80af0162 0x1fe2218ba308e2) (w 0x130453d82d90689 0x98c17785690aee 0xb427f40a98436 0x14bc43485da815f)) (q (w 0x2c61a580b304aa 0x77c0fa820d0b4d 0x2ee000816312a2 0x2cea05ec1551245) (w 0x1c02060c4710896 0x1c6c37287b1002a 0x1e42cd40158f66 0x1e7a03dc00100f6))))))) (q (q (q (q (q (q (w 0x1d643bd8011134a 0x32e1a68248818f 0xa2412c81bd0d6d 0x26ba06ec22701f2) (w 0x11a44a140e9914a 0x54a076c3c501d7 0x17fc5b286fd056a 0xbd4330879d0f46)) (q (w 0x2052078c0170022 0x3642458bbb0ba2 0x3c41a6840501ae 0x104c2078411080e) (w 0x5c07683c50812 0xad402a8a4e81e3 0x101c07887f70c9a 0x65a078c0170826))) (q (q (w 0x12ac0be801d145a 0x11ec24884970362 0x17e42e286010c0e 0xdcc1ba834d0bca) (w 0x121424841018002 0x10145dd8101090e 0xd34204840f0822 0x406078801703d2)) (q (w 0x1244084c4a71165 0x5c1a6810b88e6 0xee41308034821b 0x176c24d410d821a) (w 0x6bc30a410f891a 0x9f414082df0236 0x8e40dc82c50596 0x154401a8a850a9e)))) (q (q (q (w 0x179c18a41258002 0xeac1d083a3036e 0x125c0ca88150a42 0x17fc09284730922) (w 0x1c7c3cc86ab021e 0xf1c1fd810d0dd2 0x12341a68101077a 0x10242078411080e)) (q (w 0x40600080f1002e 0x14e402982e31901 0xd5411982be80a7 0x153c0fc80530496) (w 0x10443a382850aa2 0x11e441c4053802e 0x17e43218601131e 0x1eac3de83a3075a))) (q (q (w 0x1e8c38f879900a6 0x5c204840f0822 0x14e000810101e2 0x2364147801904fd) (w 0x2dbc21a804900aa 0xe8c2348549087e 0x103c20383ab0742 0x6600b83f907f6)) (q (w 0x4361d585490f4d 0x6452d410f86ea 0x43c1d585490f2a 0x43200cc40702fe) (w 0x14c203801901d6 0x16cc330401981e2 0x104c203801901d7 0x3c40298101002e))))) (q (q (q (q (w 0x6403580ea8033 0x104c078810100a6 0xf8a00cc017080e 0x1ac3c2834d0216) (w 0x86c2d84053802e 0x33c03840eb8bb6 0x15dc12d82630496 0x3ac3c3821b0a92)) (q (w 0x14e029878706ea 0x1c65b781110255 0x9fc06683fb0882 0xdd45d18bf1030e) (w 0x8e429c824a81d7 0x61c253827b0ad6 0x21c3dd87a111c2 0x234047831481e3))) (q (q (w 0x172a047c3750742 0x18dc047834707fa 0x1e1c3c680eb01e2 0x13c16181c881d7) (w 0xfe413e8441014a 0x296000834f07fa 0x163c28285030395 0x18dc33c898f0c2e)) (q (w 0x784052808f0702 0x7a42668c130372 0x1e1c1ba878d0f06 0x2dec2c740a58002) (w 0x3c6102898f0416 0x169a080c1b90996 0x17b41dd818d09c6 0x6641c385e50bc2)))) (q (q (q (w 0x23c03986370202 0x3ac3c2834d0742 0x1e1c1ba80a508e6 0x102c20a87830d42) (w 0x19e2047c0010f1a 0x11ec5e4860106fe 0x29600084c908e6 0x1fb4218848906a5)) (q (w 0x23fc1aa803b04c2 0x13645e480650686 0x21c0b7855109ae 0x1e14495878c80cb) (w 0x61c3d0858e81d7 0x1e141a684971256 0x1e0c0528065050a 0x21c5d1878d002e))) (q (q (w 0x1354078878480cb 0x137c043878d050a 0x2be42ca805c814b 0x8e412e82f1164e) (w 0x1a0424485270936 0x3c62a78ba30432 0x340c385e30a4d 0x3c40dc8a850412)) (q (w 0x21c03280a50aa2 0x19600b86dd011e 0x82c31787d70ab9 0xebc1c782050b1e) (w 0x18dc3c680f10372 0x23c2a8854f00ca 0x8a052c0170dba 0x41c0ca80d90072)))))) (q (q (q (q (q (w 0x1a041d080bf102a 0x28c3c28219069a 0x1fb40dc8201013a 0x2240a68147150a) (w 0x1e0c35080730116 0x101c2a8854f014a 0x1e3420584151746 0x8e00b86dd011e)) (q (w 0x6943eb804d00b9 0x4c28780e30416 0x5a4244858f094e 0x864340892b0922) (w 0x101c0dc81cf0a9e 0x2e8c3c687310e26 0x3ac456858e8073 0x1242026c37d067e))) (q (q (w 0x7f41d7858f1292 0x18dc02684db0072 0x16d201cc785069a 0x15842c28587070a) (w 0x13600084910442 0x13cc2c7822316f5 0xe426f804d00ba 0xa142ff8785069a)) (q (w 0x19431b802308e6 0x1fe420a840b011e 0x1c4c20380530f1a 0x6436e87830d42) (w 0x1242ee4023802e 0x20541d084390882 0x41e284150816 0x110446e85f28073)))) (q (q (q (w 0x440a84270742 0x8e452a86f88093 0x1bc427581110f0e 0xf6c1ee88d71286) (w 0x36401c835f0092 0xd3420280d501ae 0x8c1e280110f0a 0x6436e86a10f06)) (q (w 0x4246204019802e 0x5c36e8785069a 0x25a423b878e8047 0x74c26f830f05ba) (w 0x85c13f85090312 0x22cc25384bb0f12 0x35420680230022 0x1a843c1865d0526))) (q (q (w 0xf0c20386dd0e26 0x640058ba3002e 0x281418340238002 0x129c1d584350976) (w 0x5c209864d1746 0x2c5d180231166 0x6620380190786 0x1d5c011caa716c9)) (q (w 0x147c11e84750de6 0x4417a87550b42 0xe600b86d7078a 0x2b2026c5b30eb9) (w 0x1d44208875d056a 0x14e401c405d802e 0x1d74026805d0aee 0x2b43a8800b0822))))) (q (q (q (q (w 0x6600b84070032 0x1d3c3b980551695 0x104c3bf865b056a 0x5c00c87730822) (w 0x17d43514019880e 0xd6201cc17d0306 0x1565d1804d880e 0x21ca02ec3070ecd)) (q (w 0x6e413a830f0416 0x662032c2c9058e 0x46c0278c3905f6 0x4743d286850b36) (w 0x1e4435188d50896 0x22741e289430886 0x27741a4837513a2 0x43b3879d0eee))) (q (q (w 0x22741e2809f1776 0x1ddc3b3878506ea 0x3b42a0404f8f3a 0x1ddc3b38785009e) (w 0x1c5a027c79d0eaa 0x1bf4139854b02ee 0x2c26b802309be 0x1b3446a866106e2)) (q (w 0x11243b383c511ae 0xbd407487a50eee 0x1692045c7850dc2 0x422d408f8002) (w 0x27e00085f8813b 0x1792051c0010ff5 0x42cd40a58002 0x2fe00084b8815b)))) (q (q (q (w 0xa5a000c0010135 0x94c13e409b8252 0xbc00d40d78ada 0x3ae61981668037) (w 0x26a076c01100d5 0x2b4051409b800e 0xaa405c8a7a815b 0x218a05cc359060a)) (q (w 0x142c2bc40f1833e 0x17c26c8407040a 0x1e040e8875f134a 0x2e407882f50f4a) (w 0x1d2c3b88be51806 0xb74188405f8552 0x19ac099891481e3 0x1c840918833054e))) (q (q (w 0x40638382a5005e 0xbc39080f10b3d 0x16743fa40f1851e 0x1d2c0788467039a) (w 0x1c1c1fa85db04aa 0x25bc080878e81e3 0x9541fa80f110d2 0x146c20040f18e0e)) (q (w 0xa6406a899904fa 0x41e1bc89be8203 0x19941d689130c41 0x42612881510756) (w 0x18c2085c28507a1 0x10c05a410d810e 0x4a021c0df0256 0x9432a40b588fa))))))))) (q (q (q (q (q (q (q (q (w 0x8f40c3828101aa 0xcac25240258026 0x2d400985fb004a 0x9613887ef0fe2) (w 0x12a087c93303b5 0x22240874025804a 0xcac2fd80250daa 0xd2012c013065a)) (q (w 0x17ec008832f0206 0x2692012c0250026 0x1fb43f288bf0826 0x17f4414800b0fce) (w 0x32c45f4035804a 0x1fc400587e50fda 0x4c196810f04f2 0x942fe80350bf6))) (q (q (w 0x32e3f08afa806b 0xd600980350e49 0x2eea087c1ab0f41 0x26941e287ed0736) (w 0x17f441480b50fca 0x1cc208ec7e7004a 0xe82064c0130192 0xdd43f28125869a)) (q (w 0x47441480250bfa 0xd400983310c3e 0xf143f240358fce 0x32c3f387e910ca) (w 0xb740b687c30e8e 0x8f408b82c50c36 0x17ec01787f1119a 0x2d4301873b065a)))) (q (q (q (w 0x20a43f380350fde 0x6e400980250bfa 0xcb42fd80ca822f 0x9cc26f84d68197) (w 0x1fac06587e90892 0x2d4301873b022e 0x17ec0dc80350fde 0x942fe8829065a)) (q (w 0x4c39880130fce 0xc0c4dd84f8804b 0x214c1d1809c806b 0xa7c62183a711a6) (w 0x1dd4077877f1746 0x2d63088b3a813b 0x32e133825b04b1 0x1c5c31d81650f09))) (q (q (w 0x23f404d800a822f 0x21c005409b8246 0x15c404d861f16c6 0x2a04dc73b0246) (w 0x2c9c2b4411d8256 0x31402285b70253 0x64488879d0022 0x37c072861f00d2)) (q (w 0x1163ab811d019a 0x114090811f0c3d 0x37e1f283d4808b 0x176c3ce89a50936) (w 0x6453f87790342 0xec3ab800b179a 0x1c00480e30106 0x37a003c09b008a))))) (q (q (q (q (w 0x1c343400982a2 0x1c6436286a702ba 0xbf4003c19b02a2 0xac46338006808b) (w 0x8b43484083808a 0x1c02281510632 0x26e00382b1008b 0x25406b82b30f55)) (q (w 0xbc371828f0f3a 0x10ec3ab8911008a 0x66c36683bd01aa 0x198c003802f0dc6) (w 0x20c33140458136 0x1c022863d02c2 0x18f41558662808b 0x114343815b02ae))) (q (q (w 0x271a022c151000e 0x31842bb4083813e 0x5c02587290552 0xaf42ab8ba2812b) (w 0x74268409b8cba 0x17440a834d092a 0x197c08c80110cae 0x197420784090c92)) (q (w 0x113206fc65911ae 0x44421c80df1096 0x129c2bb865d11ae 0x101c5d1809b0ae6) (w 0x110c32c865b078a 0x2e8c32e82bd113e 0x11c32e40df880e 0x26b402e40479746)))) (q (q (q (w 0x129c32c8657008e 0x37c2bf84730ae6 0x197415e809b113e 0x90a023cba3080e) (w 0x197415e80191866 0x2492023c0471746 0x10ec5b382470552 0xc432b82f51286)) (q (w 0x9443288131089a 0xdc45d18407005e 0x197422483c511aa 0xc632c80470cb6) (w 0x195c02e83c109a1 0x1024324865f0022 0x193432c865d081e 0x11c32e88d50062))) (q (q (w 0xc632d8659078a 0x153400c404780aa 0xc4203804700ab 0x2545d140319746) (w 0x11e0188413080e 0x10e408d83850159 0x3440698815113a 0x1d44008805d09a2)) (q (w 0x103420b87830d42 0x1d8c3b983c50062 0x101c1c14095808e 0x1ec530409b9746) (w 0xc5440a83c3024a 0x3d406880d3127a 0x7cc1a684d10876 0x1a843a8801100ba)))))) (q (q (q (q (q (w 0x103420b87310f06 0x1d8c3b983c50062 0x1e3c02380950df2 0x11c01787130136) (w 0xd34008805c80f7 0xf1420287630ea2 0x1b7406a805d8ee6 0x11c3b1803100f6)) (q (w 0x104c079805c808f 0xc6023819b0062 0x101c02a8ba3009a 0x262018cba30062) (w 0x141c18a831103c6 0xd242ec87a3053e 0x272023c9dd134a 0x1bdc388829f017a))) (q (q (w 0xe402387730efe 0x18ca026c04b0022 0x354026802f11be 0x12c01880110a82) (w 0x7e00f830c809b 0xc401787510e1a 0x1b5a02ac04d0096 0x13402a875d0202)) (q (w 0x1d42026c04b0062 0x17640b180559122 0xc41d4801113ba 0x4044e9877e80bb) (w 0x17401781a901aa 0x136018804b009a 0x11c414f82e90ee1 0x1d8c3b0870f120e)))) (q (q (q (w 0x274c28c407b8ede 0x11a04cc031012b 0x7c3a840478072 0x444ee85d9008e) (w 0x7e018802f00f6 0x14ec03f84210f01 0x174c3b9877f0e22 0xc4017807b003e)) (q (w 0x1b6c4d286e0803f 0x35404c40478dae 0x7c00b8011008e 0x83c0d4401f8062) (w 0x66c02e802f004e 0x7e018804d003e 0x110c22585990d19 0x1dfc48384710f72))) (q (q (w 0x110c2cc818a809b 0x134017829f08e2 0xeb4315883680f7 0x1c341e18ae50756) (w 0xbc03d80ff0952 0x1ee018801f009a 0xe9c0da883708c5 0x82c0f1838507c2)) (q (w 0x141c238856f0ada 0xc3414f83150622 0xc4026807b0796 0xa92026c02f003e) (w 0x954434896f01ba 0x160c188407b8166 0x1fe14f84710ada 0x15fc3c482850f7d))))) (q (q (q (q (w 0xb8c3c789f31686 0xc4425385390416 0x1be42b7856d062a 0x48c2af40998f1a) (w 0x3c44b782a50622 0xa14058807b10d2 0x26415d82550166 0x1e3414f801f0062)) (q (w 0x1ee026802f0e26 0x100421e80d30001 0xb8c2a283bf07c2 0x52c23f81d68003) (w 0x14cc2b3846f1666 0x186400086f90166 0x78c16e85a7030a 0xc5418881b50416))) (q (q (w 0x1dcc03d856f0ada 0x1e0c350801f0062 0x1c4c3c6829f0ec6 0x4a000c02f009a) (w 0x53c5e6811f0242 0x5440188911019a 0x1c3438580f70336 0xf0c043801b0e2e)) (q (w 0x6e01785910952 0xa14235834106a9 0x249c07c888e809b 0x11cc274407b8f0a) (w 0x26e40b849d0786 0x11cc083838111b1 0xffc1de8361049e 0x30ec4e8809b068e)))) (q (q (q (w 0x14e403d804d0f0e 0x1a842b7856d094e 0x1be43a8878d0f06 0xa7c1d4819b0062) (w 0xbc00d81630f1a 0x3dc08a801f0002 0x1eca000c02f0002 0x1fc07f87f30a0e)) (q (w 0x1ee422181788037 0x1dfc38f890708e2 0x208a026c01f0062 0x241c22586eb1062) (w 0xa3c14c86390db6 0x7144b98b3a80f7 0x15142be89070796 0xd841f0809f0c2e))) (q (q (w 0x1ec2b7856d094e 0xc4238838517fa 0x1360268001003e 0x92413f835b0105) (w 0x1aac374844501aa 0x6c0f1877f0f32 0xe1447383150622 0x5c0188471009a)) (q (w 0xa14074401b8002 0x1ee0d380d6809b 0x1e3436e829901aa 0x5c00f80310036) (w 0xc403d401b8002 0x20e14c807a80ff 0x1e8c36683bd0615 0x7c018875d1222))))))) (q (q (q (q (q (q (w 0x400b81a901aa 0x7c01880830036 0x400b81a901aa 0x27ac083409b8036) (w 0xd241df88d90146 0x92436683a313a2 0x1d7438283751222 0x1aac346871f05e6)) (q (w 0x7c018877f0f32 0x5c0d480d502a2 0x1140b181570002 0xc4041801b0136) (w 0x6c0d480d5003e 0x1fa022c001002e 0xa6400b80d5003e 0x6c0d480450f1a))) (q (q (w 0x4433040018002 0x195c32c8031134a 0x4d4323401b8cb6 0x6a00fc4430896) (w 0x166432340458002 0x196c23884430896 0x1432e80450062 0x196a002c0010ca2)) (q (w 0x143358031120e 0x944000865d0002 0x7c33540058002 0x197432d890708e2) (w 0x1600080050062 0x1432e81090cad 0x1605c80018002 0x86c28e80f91305)))) (q (q (q (w 0x112c33e401f8552 0x1d843b1811508e2 0x1e401e40458096 0x294601808f0786) (w 0xe8c1d3805b013e 0xeb42388b1b1066 0xf428a8784807b 0x1304217833d07ae)) (q (w 0x2dd42bb88bd0542 0x129c130825d04be 0x28042578289030e 0xe406680d101a6) (w 0xaa45f2848b0a82 0xf601880450002 0x3343af844305a1 0x1d444e9890708e2))) (q (q (w 0x17644ee40798e9e 0x11403c803d0e22 0xc400880010552 0x11c06a8094807b) (w 0xc401e8017008b 0x7c00b403d8022 0x246c35b401f8002 0x12fc5e585a280f3)) (q (w 0x1e42408511117a 0x1e6000821b0062 0x1b7403fc29300ed 0xf401880790e26) (w 0x2ec1e140798002 0xf2c3cd80410dd6 0x401883ab120e 0x100412b827c8083))))) (q (q (q (q (w 0x1c4c36e80d50526 0x5fc03c80408107 0x140358083091a 0xf400f80010436) (w 0x1fc2c540418062 0x11c4020870d0dae 0x86c00f80310106 0x7e000803d000a)) (q (w 0xeac4a885290ef5 0x1d3c38887730db6 0xf40008005003e 0xf3c2f780a2803f) (w 0x11c41c28451074e 0xf40024041869a 0x14d44ff80a880f3 0x2cea03fc9e90436))) (q (q (w 0x166403f8ae30c8a 0x401884710886 0x23e06a891080ff 0x5c3d286eb0ebe) (w 0x1dd40208776812b 0x1fc04a89070e9e 0x7c03c80170062 0x20c3b9401f807a)) (q (w 0x5c018821b003e 0x7e03c8001007a 0x1d443c2808f0db9 0x1dc14788bc807b) (w 0x1ac041802d0b32 0xea400080310436 0x4400281a901ee 0x66a016c01f0336)))) (q (q (q (w 0x405c801f00ba 0x1e1448887508083 0x6a412286af02c6 0x7c0cd80310082) (w 0x14ac075401f805a 0x20ca016c0010022 0xc423880418d8e 0xb600f802d0002)) (q (w 0x9c29582ff0121 0x1b1c2418352804f 0x35420083bd004e 0xc4008802d0dba) (w 0x7c01780170002 0x110c0bc8040804f 0x5c013804508e2 0x4018801f005e))) (q (q (w 0xbc00b8031007a 0x112013c027003e 0xbc00b80310022 0x12ec01f402d803e) (w 0xacc2b4831c807b 0x14d41b586048083 0x86c01f80411796 0x54400f80010a9a)) (q (w 0x6c00fc02d004e 0x19ac002807e8037 0x1974018865b120e 0x1600d801f04a2) (w 0x241c335891b02f1 0x6c002865d0062 0x2eb2013c01f0cb6 0x6c002865d007a)))))) (q (q (q (q (q (w 0xb600f80010cae 0xb431983bd0081 0xc401381510cae 0x1964002802f0002) (w 0x222a000c01b003e 0xabc175400589ee 0x1c9415a83b08037 0x241c383401f8002)) (q (w 0x12da013c6f70a9e 0x18c47e814f02d2 0x12c000800b0112 0x82c4758712805b) (w 0x3840b98a99005a 0x4417a80e901ca 0x400580e70096 0x2be44d28780805b))) (q (q (w 0x29a017c3cb0116 0x8f4017875d083e 0x6402380e9004e 0x17fc54281b90096) (w 0xbd401680010016 0x1543b940278022 0x4400c80270063 0x1dda013c02d0096)) (q (w 0xe3a016c90717c6 0x7e00f882903a2 0x7c01688910ee5 0x12bc49084a7080e) (w 0xa2c5f28261030e 0x39c072805f0512 0x12c000800b055e 0xba00fc2f501d2)))) (q (q (q (w 0x22c4d286f7047a 0xbd407480590096 0x6e4018804b008e 0x7c00c85ff150a) (w 0x4005801105ea 0x2a00fc0270096 0x7c013c0010046 0x8da00fc01105ea)) (q (w 0x39454c806311fa 0x94542402d8002 0x4070802d005f 0x2c00882f501ce) (w 0x221c2c5402d8002 0xeac23885a10886 0x6e416282dd0062 0x11c0638a85047a))) (q (q (w 0xb400c85ff0d96 0x7c17a80010016 0xbd4013804b0022 0x8e4172401f8022) (w 0x12c20887ab137a 0x175c4de40278002 0x11c44d284430b16 0xc490402d8002)) (q (w 0x12c0168407004e 0x1752001c00101ca 0x1de4153834d08ea 0x39402580030e9e) (w 0x4400f804f0002 0x61c25a80008007 0x1e1c3c2834d172e 0x7c00880030ea2))))) (q (q (q (q (w 0x243c00040038096 0x26945a540038006 0x4e4096858a804f 0x11c441a8027005b) (w 0xc602b81d8804f 0x21c4c7822b012e 0x64023802702de 0x44000800b009e)) (q (w 0xf60018017003e 0x1b741f685430ee5 0x7c008803d0df2 0x9201ec003002e) (w 0x263c115808516c6 0x11c013816f010e 0x7c00c8aa7009e 0xc000800b002e))) (q (q (w 0x1dca012c011007a 0x1d44013c019134a 0x1e14001803d802e 0x19ea012c011004a) (w 0x30423883ab005a 0x9400c8047018e 0xc00b801f0022 0x1e140138016803f)) (q (w 0x1d44001801f0022 0x18c0174003803e 0x39c070829d029e 0xc0a8801105ea) (w 0x5e000800b01ca 0x1a7a00fc22b16f1 0xa3400f823905ca 0x66c0058b97030e)))) (q (q (q (w 0x44027800101ca 0xe9200fc003000e 0x1c9434d810d00fa 0x2c741a681650bd6) (w 0x394001819b003e 0x2c0738011009e 0x2a840a7401f8002 0x2d45cb8073030e)) (q (w 0x12244144025869a 0x17ac34d807d010e 0x2c073801f004a 0xc003819b02a2) (w 0x44027800101ca 0x40728aaf002e 0x15841b18048803f 0x147c00e80a107b6))) (q (q (w 0x250c1728b970922 0xd341e284d1134a 0x407787510ee6 0x1e0c35080030336) (w 0x5c1f687870f0a 0x1a7a00bc01f0022 0x1bda00ec69b134a 0x7401b86f3134a)) (q (w 0x6a40cd81510116 0xbd401180190006 0x5c000800b0022 0x4bc088811c803f) (w 0x1c3437980cd004b 0x6a40cd89a50a62 0x5c00c80110006 0x9e000800b010e)))))))) (q (q (q (q (w 0x1c4456d80250ded 0xdec00e8087004e 0x17fc011801f018e 0xbd4000800b0032) (w 0x5c0d4819b0022 0x21145ea401f8006 0x1e840dc8187099e 0x8e043898f0456)) (q (w 0x274c09180cd0255 0xeac2f5874f004e 0x13c00e8023018e 0x44000800b0032) (w 0x7c00380170336 0x5c01e40038006 0xe00880030f0a 0x5c4155823b16dd))) (q (q (w 0x2c00180118562 0x3e414340038002 0xc000819f054e 0xad410d8c70802f) (w 0x7c200ec0030002 0x166418182270ac6 0x5dc000401f8006 0x25c4d780308047)) (q (w 0x5bc04389ed0456 0x2c23888350886 0xc02640258002 0x5c00c8024804f) (w 0x642dc80010016 0x1aa4000800b002e 0xb6000800b002e 0x137c239821301f9)))) (q (q (w 0x1c1ba819909a6 0x7aa013c003004e 0x1404358811d052a 0xa400082c90222) (w 0x1dca013c7c5004e 0x61c01387130186 0x21c4f687a10372 0x17ac0d481590d16)) (q (w 0x40058017005a 0x21c24480da804f 0x162c1d68b1b0053 0xc23884430b32) (w 0x11f4016c00102d2 0x5c017c0190006 0xc600080270016 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,152),(1,115),(2,139103993299149),(3,1053947873035296801),(4,7785215132321589559329),(5,1425561),(7,1053944579198673051),(8,12953444505),(10,623996742055949714333826416672),(11,15503646895),(12,12886392921),(13,9187518983037898842265),(14,16712081639),(15,139104328933533),(16,581902246916336794755075719282),(17,1581213),(18,76473450259024122412204064),(19,9150670555076613324956),(20,72844938756699913339478161),(21,36574175444400187866800160),(22,72844938756698260044972064),(23,72844865001257062229614624),(24,74962293187187616357556256),(25,56825823015510043947835531),(26,1139543210299244701),(28,126449676312611),(33,8671010142374948135057),(37,1523798),(40,132506990272657),(41,75263602084168319439167567),(45,990878239617589387),(48,102814874550386),(50,4665404865257995023165496177672215),(51,413520335947072874593417035914),(53,136904970133618),(54,450663373493022550155670061112),(55,76171182126778161845502026),(56,1080960128105234459),(58,76171477301775316633043058),(61,36574212297355938035589142),(62,707149264204210315),(64,76473745546557938348212320),(73,16617317566374689351388726445239181338),(76,5030619469743335295991130410647584),(85,134155586969714),(87,76171514195262906443317281),(91,1139547608345755805),(92,16711606386),(95,247605841542286926641138581510),(96,1080917242788708381),(100,7084252366119948566561),(101,14094377074),(103,1139547611030438076),(118,16712032487),(126,139104060145778),(129,12550824050),(133,1058472918441672818),(135,72846266953806663350599814),(137,1098999817731268722),(139,1035933477075992609),(142,84672664223889),(146,463918595677175822),(148,121508719640690),(172,105563586428961),(175,1035933477881298977),(191,128648968003619),(197,864776896872423488),(206,12953542809),(212,12214255649),(238,4464575989931483717654),(243,65288156192370657376477319),(248,1139542662825082994),(252,1058472917770231922),(265,15168151666),(268,409863304178384925),(269,16712114290),(275,16980549746),(279,8486322025257252274310),(281,41210834812539131133794053560097357938),(288,9298023783449416671265),(300,134154512908402),(322,129208120270962),(333,134705946517679),(341,106113610752145),(358,139104933027954),(389,129208120131698),(397,1058473471284658290),(412,136355549569126),(413,9150404801458388541468),(425,138550948626528),(427,13423403142),(458,547231159739103878495264227476),(485,9298023757610289201184),(486,1139544862318485597),(489,1139547610090455154),(490,14228807826),(551,563012631691485213),(574,1597554),(576,1139547610493157490),(580,86321931640974),(610,9298276038364058402992),(631,1135039063265132748),(639,1135039063196958762),(666,16376160370),(680,15168135282),(682,85768349900827),(692,14094409842),(703,134155587002482),(704,486447590205513807),(716,139102986150002),(729,136903694426226),(732,1134992874514612256),(734,100615582826610),(740,1116998270368808993),(749,15705358563),(757,105563585888289),(765,124804368777350),(827,7748434218219788238904),(845,105562780581921),(847,864770299802632225),(852,74960485203600910018412576),(857,4464621029226963460152),(948,4464621029227030569039),(976,1085463728604979342),(989,1085494517279613073),(990,16644964472),(994,864776896872398881),(998,1080949679992873053),(999,8855301932277457191000),(1000,1040428282691068039),(1003,562985691509096496),(1020,1116998272918749241),(1049,16912711773),(1064,6973621448971180490896),(1067,6862977013326143496327),(1071,55616491349509745386061958),(1076,129205167079563),(1082,544971292731113504),(1084,544997684231733304),(1093,16980476124),(1095,9002812801486598889555),(1132,2028466291749516060052333485178886),(1150,693638465322098827),(1160,463919145969901590),(1171,463919145969926223),(1174,130307362480202),(1185,481935743771099215),(1223,132502896590993),(1238,468430992672743503),(1256,396364601266618375),(1270,1085463728873414798),(1285,1121515617918664857),(1290,139104597278907),(1309,414381199000559645),(1317,16107618358),(1322,1058448728716075162),(1341,14564352146),(1343,8633913992245169733770),(1344,14564352151),(1360,8633913992245169840270),(1454,2028466291749516073564784185065478),(1457,842261101517365390),(1468,1053944579198673062),(1477,481935743771074586),(1531,792729752423284875),(1534,8121000024),(1565,7181434955),(1588,623985859804967667872587481233),(1595,8892375547365393129528),(1596,1035927981665935530)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x3c5fb811d00cd 0x1ec10580cd16f2 0x2c001809910ea 0x1e3400081690096) (w 0xc438986dd0ff2 0x400580170032 0x10c42f4031804e 0xc6c11980210216)) (q (w 0xffc2008347019a 0x418581f9077a 0x12c00b800308fa 0x1a6c2c0869e8043) (w 0x15fc3dd84df08e6 0x166401a830301fa 0x40058003044e 0x236408d8628806f))) (q (q (w 0xe9c4e8803d875a 0x250c5c583a317fa 0x1724120817f06ea 0xfe003869b0d3e) (w 0xcc24c826b0afd 0x1e840ec851300b6 0xfc04389ed0456 0x11f40108007006e)) (q (w 0x5c00c804b0006 0x406281690016 0x15fa018c031004e 0x166418180fd125a) (w 0x31dc3c740378006 0x843c38c3b006e 0x15bc2b684a70a72 0x406281690016)))) (q (q (q (w 0x1c4c3fc878d0df2 0x2c00b80190062 0x1a22010c0270002 0x3043de86750056) (w 0x15fc2ca40279496 0xc60018213044e 0x1d4277833f06ad 0xc14281f90062)) (q (w 0xc41ba892c806f 0x17ac00387c51116 0x1f3c01384431066 0x2fa003c04b0032) (w 0x36425981bf038e 0x15bc1708219058e 0x1e242aa878700f6 0x1dcc37c86810f1a))) (q (q (w 0x1c38987830ff2 0x640258a4b0006 0x1ef40158014800f 0x4a00aca4b0796) (w 0x47403e8aa10342 0xae00080870912 0xef403485690275 0x38c0a484010026)) (q (w 0x21c244802b019a 0x3140b4804b0006 0xfc00a402b8002 0x1fe40368788807f) (w 0xac11b800f007e 0xdc0038169003e 0x2c00b83390032 0x84246804b0002))))) (q (q (q (q (w 0x407285bc800f 0x942dc400f8006 0x860078019003f 0x56442b8087021d) (w 0x3c000800b02a2 0x860038021004b 0x24a015c00f005d 0x249c01c80d9007a)) (q (w 0x1a6c0ee83a3074e 0xbe5fe81170d3e 0xa600081690051 0x6a4017c02f0b91) (w 0x12c000800b0056 0xae0078019000e 0xc23e80210052 0x492010c0010016))) (q (q (w 0xa45ae8637011a 0x9425680d9124e 0x1e3404c856f00f6 0x1fe43a887730f0a) (w 0x1c4c35087830dba 0x12c000800b0042 0x64001847d000e 0x7c3544021801e)) (q (w 0x1c0078019004a 0x1be43eb878e803f 0x7c01587130ff2 0xc4262820b0456) (w 0x2c00780210bb6 0x1a3200fc0070002 0x57c0ae833b0d66 0x1f3c013818b0f9a)))) (q (q (q (w 0x1e343b487888043 0x9e01087510f0a 0x11cc018802106a5 0x7c003804b004e) (w 0xe52010c00f0032 0x8bc1ea80e30196 0x31e411b80870912 0x117c22e81f109aa)) (q (w 0x166418180310b26 0x5a40078003044e 0x412013c001018a 0x38c01d80090196) (w 0xca004c0030002 0x8bc009805b0252 0xbc04384890012 0x3140b4804b002a))) (q (q (w 0x11f401080271496 0x1c000800b0006 0x260078019003e 0x1e343c487f910f1) (w 0x3c00c80090f0a 0x2c008801f000e 0x11c427f40078002 0x33c63480af1066)) (q (w 0x23f41ea80fb0ad2 0x29fc55081b9001a 0x8dc0b780870412 0x15d4055849916f2) (w 0x1ac00e80190852 0x5c2d9821b056a 0x1c000800b0006 0x6441987ce8013)))))) (q (q (q (q (q (w 0x3e0128470801b 0x2dc00284c30886 0x10ac50584810bb6 0x16cc15a80310032) (w 0x14d400480010172 0x160018007059a 0x640028833001d 0xad42ba84c30172)) (q (w 0x42d9842b0436 0x160048003000e 0xb408b89ad0d35 0x129c23980190096) (w 0x176c27a8051000a 0x15d42618a0b0156 0x24215821b056a 0x1c05c847d0b66))) (q (q (w 0x16000800b0006 0x223c2ed83cd1475 0x1e3c11c82cd07a6 0x1554170844f058e) (w 0x1dcc38980030d02 0x24002804b0df2 0xc05c400f800e 0x14c21580348023)) (q (w 0x4600180010022 0x4e00180b9000d 0x10dc0a780730249 0x249c06680650222) (w 0x4c00c86dd1222 0x5a4008878f05c6 0x1cc43898001001e 0x1e1437c87730ea2)))) (q (q (q (w 0x1c00480050096 0x15541708064801f 0x1be438980010d02 0x4c00c89110dba) (w 0x2400287850ea2 0x1c403240118096 0x4405b878f05c6 0x14c488842b019a)) (q (w 0x3c00980190dba 0x1d443b987850df2 0x2400287130e62 0x12c000800b0006) (w 0x2a0442f4005800e 0xc742d9856904d2 0xaac15b802310ae 0xc003800502e2))) (q (q (w 0x2852002c0010016 0xc17c82270226 0x2d8c0e680c8800f 0x21c4c7822b0fa2) (w 0x4005815102b2 0x1c2dc4009800a 0x2c00b8019000a 0x32004c0090002)) (q (w 0x40058017000e 0x182004c009000a 0x24006c1230006 0x29ec0f34009800a) (w 0x9642fd885104d2 0x5240a1820905aa 0x73c14d81270296 0x40c2ed886914aa))))) (q (q (q (w 0x3e00180010aa2 0x400580050012 0x19dc1de89428013 0x643fc88330f0e) (w 0x40c00b8007050a 0x400580030aa2 0x1e343a88773000a 0x20403740078012)) (q (w 0xc2a8801d08e6 0x14005801b0f0e 0x14c3c38c3b0002 0xc003801b01da) (w 0x1dcc00280010016 0x1400680090ea2 0x14000800b001e 0x8005033a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h40 h55 h59 h61 h64 h79 h90 h95 h111 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u137 := (R Z3403 u207 207)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1167,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3773⟩,⟨Z329,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2538 u81 81) u114 114),(R Z3952 u112 112)⟩,⟨Z600,Z1542,Z2859,Z4061⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u34 Z1906 34) 40),Z3195,(R Z4132 u109 109)⟩⟩,⟨⟨(R u1 Z104 1),Z1200,Z2241,Z3895⟩,⟨(R u1 Z420 1),(R Z1418 u26 26),(R Z2643 u119 119),(R Z3999 u112 112)⟩,⟨(R u79 Z646 79),(R (R Z1657 u95 95) u128 128),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4078⟩,⟨Z962,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3321,Z4155⟩⟩,⟨⟨Z185,Z1254,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3915⟩,⟨(R u90 Z488 90),Z1455,Z2690,Z4026⟩,⟨Z723,(R u98 Z1736 98),Z2977,Z4097⟩,⟨Z1037,Z2067,Z3496,Z1037⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1323 82) 90),(R (R Z2376 u109 109) u112 112),Z3934⟩,⟨Z541,Z1503,Z2755,Z4044⟩,⟨Z795,(R u40 (R u34 Z1811 34) 40),Z3085,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3635,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1181 u95 95) u119 119),Z2224,Z3800⟩,⟨(R u79 Z340 79),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3957⟩,⟨Z614,Z1618,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4065⟩,⟨Z922,(R u40 (R u34 Z1918 34) 40),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1217,Z2265,Z3902⟩,⟨(R Z429 u137 137),(R u90 Z1424 90),Z2652,Z4011⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2947,(R Z4082 u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R u40 Z2017 40),Z3390,Z4159⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1264 90),Z2332,Z3920⟩,⟨(R u90 Z501 90),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2700,Z4031⟩,⟨(R u111 (R u79 Z763 79) 111),Z1751,Z2992,Z4101⟩,⟨Z1044,Z2083,Z3524,Z1044⟩⟩,⟨⟨Z275,(R u90 (R u82 Z1331 82) 90),(R u40 Z2446 40),Z3938⟩,⟨(R u79 Z550 79),Z1510,Z2767,Z4048⟩,⟨(R u79 Z804 79),(R u98 Z1829 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z4119 u107 107)⟩,⟨Z1129,(R u98 Z2151 98),Z3644,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1187,Z2229,Z3817⟩,⟨Z391,Z1399,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3981⟩,⟨Z618,(R (R (R Z1629 u31 31) u64 64) u160 160),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4069 u109 109)⟩,⟨Z935,(R u98 Z1938 98),(R (R Z3224 u125 125) u128 128),Z4141⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1230 u84 84) u86 86),Z2281,(R Z3906 u103 103)⟩,⟨(R u65 Z446 65),(R u90 Z1432 90),Z2664,Z4018⟩,⟨Z675,(R u98 (R u65 Z1695 65) 98),(R (R Z2960 u123 123) u125 125),(R Z4086 u112 112)⟩,⟨(R u18 Z974 18),(R u40 Z2025 40),Z3445,Z4163⟩⟩,⟨⟨(R u1 Z212 1),(R u90 Z1271 90),Z2341,Z3925⟩,⟨Z516,Z1490,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4035⟩,⟨Z777,Z1768,(R u90 Z2998 90),(R (R Z4105 u103 103) u112 112)⟩,⟨Z1065,Z2100,Z3560,Z1065⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1341,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3944⟩,⟨Z571,(R u90 Z1527 90),Z2779,Z4052⟩,⟨(R u79 Z809 79),Z1852,Z3111,(R Z4123 u107 107)⟩,⟨Z1141,(R u98 Z2158 98),Z3704,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1192,Z2233,Z3849⟩,⟨(R Z404 u104 104),Z1404,Z2624,Z3989⟩,⟨Z637,(R Z1653 u95 95),Z2921,Z4074⟩,⟨Z940,(R u40 Z1959 40),(R Z3229 u128 128),Z4149⟩⟩,⟨⟨Z141,Z1235,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3910⟩,⟨(R u65 Z452 65),(R Z1445 u84 84),Z2673,(R Z4022 u103 103)⟩,⟨Z706,(R u98 Z1730 98),Z2965,Z4093⟩,⟨Z1023,(R u40 Z2031 40),Z3489,Z4167⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2345,(R Z3929 u107 107)⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z4039 u107 107)⟩,⟨Z791,Z1799,(R u90 Z3007 90),(R Z4110 u103 103)⟩,⟨(R (R Z1074 u81 81) u86 86),(R u34 Z2125 34),Z3604,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z316,Z1355,Z2512,Z3948⟩,⟨Z593,(R u90 Z1533 90),Z2793,(R Z4056 u112 112)⟩,⟨Z817,Z1868,(R (R Z3122 u123 123) u128 128),(R Z4128 u109 109)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2172,Z3756,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1177 u95 95) u119 119),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3774⟩,⟨(R u79 Z331 79),Z1369,(R (R Z2539 u81 81) u114 114),Z3953⟩,⟨Z606,(R u90 Z1545 90),(R u40 Z2871 40),Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),Z3196,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z113 u131 131),Z1202,Z2242,Z3896⟩,⟨(R u1 Z421 1),(R Z1420 u26 26),(R (R Z2645 u119 119) u123 123),Z4005⟩,⟨(R u79 Z647 79),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4079 u103 103)⟩,⟨Z963,(R u40 Z2013 40),Z3325,Z4156⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1259 u26 26),Z2329,Z3916⟩,⟨Z489,Z1464,(R (R Z2696 u84 84) u114 114),Z4028⟩,⟨(R u111 (R u79 Z754 79) 111),(R u98 Z1739 98),(R Z2989 u26 26),Z4098⟩,⟨Z1038,Z2070,Z3498,Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1325 82) 90),(R (R Z2377 u109 109) u112 112),Z3935⟩,⟨(R u79 Z543 79),Z1504,Z2757,Z4045⟩,⟨Z796,(R u34 Z1813 34),Z3086,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u18 Z1087 18),(R u34 Z2137 34),Z3639,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2226,Z3810⟩,⟨(R u79 Z343 79),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3958⟩,⟨Z615,Z1620,Z2898,Z4066⟩,⟨Z924,(R u34 Z1922 34),(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),Z1218,Z2269,Z3903⟩,⟨(R u65 Z434 65),Z1426,Z2654,Z4013⟩,⟨(R Z669 u109 109),(R u98 (R u65 Z1689 65) 98),Z2948,(R Z4083 u109 109)⟩,⟨(R (R Z967 u81 81) u84 84),(R u40 Z2019 40),Z3422,Z4160⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1265 90),Z2333,Z3922⟩,⟨(R Z507 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2707,Z4032⟩,⟨(R u111 (R u79 Z765 79) 111),Z1752,Z2994,Z4102⟩,⟨Z1046,Z2086,Z3547,Z1046⟩⟩,⟨⟨Z277,(R u90 (R u82 Z1332 82) 90),Z2448,Z3939⟩,⟨(R u79 Z555 79),Z1515,Z2768,Z4049⟩,⟨(R u79 Z805 79),(R u98 Z1839 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z4120 u107 107)⟩,⟨Z1130,(R u98 Z2152 98),Z3661,Z1130⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1189,Z2230,Z3823⟩,⟨Z400,Z1400,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3983⟩,⟨Z624,(R (R (R Z1630 u31 31) u64 64) u160 160),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4070 u112 112)⟩,⟨Z936,(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4143⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1231 u84 84) u86 86),Z2283,(R Z3907 u107 107)⟩,⟨(R u65 Z447 65),(R u90 Z1433 90),Z2665,Z4019⟩,⟨(R Z694 u142 142),(R u34 Z1714 34),(R (R Z2961 u123 123) u125 125),Z4087⟩,⟨(R u18 Z981 18),(R u40 Z2026 40),Z3449,Z4164⟩⟩,⟨⟨(R u1 Z213 1),Z1273,Z2342,Z3926⟩,⟨Z521,(R Z1494 u95 95),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4036⟩,⟨Z788,Z1769,(R u90 Z3001 90),(R Z4106 u103 103)⟩,⟨Z1069,(R (R Z2111 u107 107) u109 109),Z3585,Z1069⟩⟩,⟨⟨Z300,Z1343,Z2488,Z3945⟩,⟨Z572,Z1529,Z2781,(R Z4053 u103 103)⟩,⟨(R u79 Z811 79),Z1854,(R (R Z3118 u123 123) u128 128),(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3725,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1196,Z2235,Z3854⟩,⟨(R Z405 u104 104),Z1411,Z2630,(R Z3993 u103 103)⟩,⟨Z638,(R (R Z1654 u95 95) u128 128),Z2922,Z4075⟩,⟨Z941,(R u40 Z1962 40),Z3317,Z4151⟩⟩,⟨⟨Z172,Z1247,(R (R Z2298 u47 47) u173 173),Z3912⟩,⟨Z455,Z1447,Z2678,(R Z4023 u107 107)⟩,⟨Z718,(R u98 Z1731 98),Z2966,Z4094⟩,⟨Z1025,(R u40 Z2037 40),Z3491,Z1025⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1316 82) 90),Z2354,(R Z3930 u109 109)⟩,⟨(R Z533 u15 15),(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨Z792,(R u40 (R u34 Z1800 34) 40),(R u90 Z3010 90),(R Z4111 u103 103)⟩,⟨(R Z1075 u81 81),(R u34 Z2128 34),Z3613,(R Z1075 u81 81)⟩⟩,⟨⟨Z319,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2513,(R Z3949 u103 103)⟩,⟨Z595,Z1536,(R (R Z2802 u86 86) u114 114),Z4057⟩,⟨Z820,Z1875,(R Z3123 u128 128),(R Z4129 u109 109)⟩,⟨Z1156,Z2174,Z3765,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1179 u95 95) u119 119),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3794⟩,⟨Z332,Z1381,(R u34 (R u18 Z2551 18) 34),Z3955⟩,⟨Z612,Z1606,Z2872,Z4063⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u40 (R u34 Z1916 34) 40),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z115 65),Z1208,Z2247,Z3900⟩,⟨(R u1 Z423 1),(R u90 Z1421 90),(R (R Z2646 u119 119) u123 123),Z4007⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4080 u103 103)⟩,⟨(R (R Z964 u81 81) u84 84),(R u40 Z2014 40),Z3327,Z4157⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1260 u26 26),Z2330,Z3917⟩,⟨(R u90 Z497 90),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2697 u84 84) u114 114),Z4029⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z2990 u26 26),Z4099⟩,⟨Z1039,Z2076,Z3506,Z1039⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1328 82) 90),(R (R Z2378 u109 109) u112 112),Z3936⟩,⟨(R u79 Z544 79),Z1508,Z2761,Z4046⟩,⟨Z797,(R u98 Z1827 98),Z3087,(R Z4116 u107 107)⟩,⟨(R u18 Z1088 18),(R u98 Z2145 98),Z3641,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,Z2227,Z3813⟩,⟨(R u40 Z362 40),(R (R Z1393 u95 95) u123 123),Z2594,Z3959⟩,⟨Z616,Z1623,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4067 u103 103)⟩,⟨Z926,(R u98 Z1936 98),Z3220,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1228,(R (R Z2270 u107 107) u112 112),Z3904⟩,⟨(R u65 Z437 65),Z1427,Z2655,Z4015⟩,⟨Z671,(R u98 (R u65 Z1692 65) 98),Z2958,(R Z4084 u109 109)⟩,⟨(R u18 Z971 18),(R u40 Z2020 40),Z3424,Z4161⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1267 90),Z2337,Z3923⟩,⟨Z512,Z1478,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4033⟩,⟨(R u111 (R u79 Z768 79) 111),Z1763,(R u90 Z2995 90),(R (R Z4103 u103 103) u107 107)⟩,⟨Z1063,Z2088,Z3551,Z1063⟩⟩,⟨⟨Z288,(R u90 (R u82 Z1334 82) 90),(R u40 Z2450 40),Z3941⟩,⟨(R Z562 u107 107),Z1516,Z2776,Z4050⟩,⟨(R u79 Z806 79),(R u98 Z1840 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z4121 u107 107)⟩,⟨Z1132,(R u98 Z2154 98),Z3691,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1190,Z2231,Z3847⟩,⟨(R Z401 u104 104),Z1401,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3985⟩,⟨Z626,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2912,Z4071⟩,⟨Z937,(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4145⟩⟩,⟨⟨(R u65 Z130 65),(R Z1233 u84 84),Z2285,(R Z3908 u109 109)⟩,⟨(R u65 Z449 65),(R u90 Z1436 90),Z2670,Z4020⟩,⟨(R Z695 u142 142),(R u34 Z1715 34),(R Z2963 u125 125),Z4091⟩,⟨(R u18 Z983 18),(R u40 Z2028 40),Z3473,Z4165⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2343,Z3927⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),Z2733,Z4037⟩,⟨Z789,(R (R Z1793 u103 103) u107 107),Z3003,(R Z4108 u103 103)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2112 u107 107) u109 109),Z3586,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z303,Z1344,Z2499,Z3946⟩,⟨Z575,Z1530,Z2782,(R Z4054 u107 107)⟩,⟨Z814,Z1866,(R (R Z3119 u123 123) u128 128),(R Z4125 u109 109)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3730,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1197,Z2236,Z3866⟩,⟨Z406,Z1412,(R (R Z2641 u119 119) u123 123),(R Z3995 u107 107)⟩,⟨(R Z639 u15 15),(R (R Z1655 u95 95) u128 128),Z2932,Z4076⟩,⟨Z960,(R u40 Z1965 40),Z3318,Z4153⟩⟩,⟨⟨Z174,Z1248,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3913⟩,⟨Z460,Z1452,Z2679,(R Z4024 u109 109)⟩,⟨Z719,(R u98 Z1732 98),Z2968,Z4095⟩,⟨Z1027,Z2064,Z3493,Z1027⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1319 82) 90),Z2374,(R Z3931 u112 112)⟩,⟨(R Z534 u15 15),Z1500,(R (R Z2752 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨Z793,(R u34 Z1802 34),(R Z3012 u114 114),(R Z4112 u103 103)⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3632,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2525,(R Z3950 u107 107)⟩,⟨Z598,(R u90 Z1538 90),(R (R Z2804 u86 86) u114 114),Z4059⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u103 103) u109 109),Z3177,(R Z4130 u109 109)⟩,⟨Z1158,Z2179,Z3769,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1180 u95 95) u119 119),Z2223,Z3799⟩,⟨(R u79 Z334 79),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3956⟩,⟨Z613,Z1617,(R u40 Z2878 40),Z4064⟩,⟨Z917,(R u40 (R u34 Z1917 34) 40),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),Z1216,Z2249,Z3901⟩,⟨(R u1 Z424 1),(R u90 Z1423 90),Z2647,Z4009⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1668 1) 34),Z2946,(R Z4081 u107 107)⟩,⟨(R (R Z965 u81 81) u84 84),(R u40 Z2016 40),Z3328,Z4158⟩⟩,⟨⟨Z194,(R u90 Z1262 90),Z2331,Z3918⟩,⟨Z498,(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z2699 u84 84) u114 114),Z4030⟩,⟨(R u111 (R u79 Z759 79) 111),Z1746,(R Z2991 u26 26),Z4100⟩,⟨Z1043,Z2077,Z3517,Z1043⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1329 82) 90),(R (R Z2379 u109 109) u112 112),Z3937⟩,⟨Z546,Z1509,Z2762,Z4047⟩,⟨(R Z799 u15 15),(R u98 Z1828 98),Z3091,(R Z4118 u107 107)⟩,⟨(R u18 Z1094 18),(R u98 Z2148 98),Z3642,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1185,Z2228,Z3816⟩,⟨(R u40 Z363 40),Z1394,Z2598,Z3960⟩,⟨Z617,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R Z2907 u119 119) u128 128),(R Z4068 u107 107)⟩,⟨Z934,(R u98 Z1937 98),Z3221,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1229 u84 84) u86 86),(R (R Z2271 u107 107) u112 112),Z3905⟩,⟨(R u65 Z443 65),Z1430,Z2656,Z4017⟩,⟨Z674,(R u98 (R u65 Z1694 65) 98),(R (R Z2959 u123 123) u125 125),(R Z4085 u112 112)⟩,⟨(R u18 Z972 18),(R u40 Z2021 40),Z3428,Z4162⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1268 90),Z2339,Z3924⟩,⟨Z515,Z1481,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4034⟩,⟨(R (R u79 Z771 79) u95 95),Z1764,Z2997,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1064,Z2089,Z3553,Z1064⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1337 90),(R u40 Z2453 40),Z3943⟩,⟨Z565,(R Z1526 u26 26),Z2778,Z4051⟩,⟨(R u79 Z808 79),(R u98 Z1841 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z4122 u107 107)⟩,⟨Z1135,(R u98 Z2157 98),Z3697,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1191,Z2232,Z3848⟩,⟨(R Z403 u104 104),Z1403,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3987⟩,⟨Z628,Z1643,Z2920,Z4073⟩,⟨Z938,(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4147⟩⟩,⟨⟨Z139,(R (R Z1234 u84 84) u86 86),Z2294,(R Z3909 u112 112)⟩,⟨(R u65 Z450 65),Z1439,Z2671,Z4021⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),(R (R Z2964 u123 123) u125 125),Z4092⟩,⟨(R u18 Z985 18),(R u40 Z2029 40),Z3488,Z4166⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2344,(R Z3928 u103 103)⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨Z790,(R (R Z1794 u103 103) u107 107),(R u90 Z3004 90),(R Z4109 u103 103)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2117,Z3602,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z310,Z1349,Z2511,Z3947⟩,⟨Z584,(R u90 Z1532 90),Z2787,(R Z4055 u109 109)⟩,⟨Z815,Z1867,(R (R Z3120 u123 123) u128 128),(R Z4127 u109 109)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u98 Z2163 98),Z3745,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1199,Z2240,Z3868⟩,⟨(R u1 Z417 1),Z1413,(R (R Z2642 u119 119) u123 123),(R Z3997 u109 109)⟩,⟨(R u79 Z645 79),(R (R Z1656 u95 95) u128 128),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4077⟩,⟨Z961,Z1971,Z3319,Z4154⟩⟩,⟨⟨Z176,Z1251,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3914⟩,⟨Z486,Z1453,Z2681,(R Z4025 u112 112)⟩,⟨Z720,(R u98 Z1735 98),Z2971,Z4096⟩,⟨Z1032,Z2065,Z3495,Z1032⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1322 82) 90),Z2375,Z3932⟩,⟨(R u79 Z539 79),Z1502,Z2753,Z4042⟩,⟨Z794,(R u40 (R u34 Z1810 34) 40),Z3071,(R Z4113 u103 103)⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),Z3633,(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2537 u81 81) u114 114),(R Z3951 u109 109)⟩,⟨Z599,(R u90 Z1539 90),(R (R Z2805 u86 86) u114 114),Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3194,(R Z4131 u109 109)⟩,⟨Z1161,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3771,Z1161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
