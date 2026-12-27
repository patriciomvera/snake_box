import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577750 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16913031292) (lf 155659) (lf 155659)) (lf 8633913990596238000266) (lf 132505178546321) (lf 3522833)) (node (lf 96217938927759) (lf 1482805) (lf 12765570287955625000986) (lf 3391835)) (node (lf 48932092846101) (lf 12685058205) (lf 1941733) (lf 3539327)) (node (lf 319523) (lf 58829174300683) (lf 132506990543024) (lf 16107421808))) (node (node (node (lf 4764852231) (lf 15704342614) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488486540) (lf 119860996235458) (lf 3440943)) (node (lf 10035389073414974177288) (lf 9002857885867424759956) (lf 68725987057749) (lf 3506535)) (node (lf 102815008776339) (lf 1663171) (lf 1925227) (lf 9664610320)) (node (lf 1876137) (lf 6241755211) (lf 16443416757) (lf 1335398))) (node (node (node (lf 1812062219) (lf 131956428636256) (lf 1812062219) (lf 1812062219)) (lf 26941189365777) (lf 16443449557) (lf 3506491)) (node (lf 10403094675) (lf 1515673) (lf 139103053717661) (lf 3285391)) (node (lf 10478164980977407000588) (lf 56630687948871) (lf 68726792478797) (lf 131951596797976)) (node (lf 7046766631) (lf 12322848423588720623686) (lf 14020102025498287898684) (lf 128654538260526))) (node (node (node (lf 918820095555379338) (lf 15704408170) (lf 918820095555379338) (lf 918820095555379338)) (lf 16174686377) (lf 53332287348821) (lf 3359055)) (node (lf 1677910035) (lf 1548349) (lf 12987084341976450662480) (lf 3252619)) (node (lf 1302685) (lf 14564270279) (lf 9298240007367613317292) (lf 10469916700)) (node (lf 58827831877675) (lf 62127843434513) (lf 3187075) (lf 13826023502)))) (node (node (node (node (lf 1335431) (lf 13825253454) (lf 1335431) (lf 1335431)) (lf 4094009387) (lf 8855446076609772716176) (lf 3490073)) (node (lf 113810124955787) (lf 7852204085) (lf 120410684874907) (lf 3318163)) (node (lf 12416393365) (lf 139100905906333) (lf 1612345848116297798) (lf 10939924496)) (node (lf 1368227) (lf 99740291233316286277107722) (lf 63228563054643) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 123159932829786) (lf 11208351879) (lf 11208351879)) (lf 1360113478899417126) (lf 1744981) (lf 3522869)) (node (lf 9731956877) (lf 170428060811286) (lf 68725718491165) (lf 3309929)) (node (lf 120409073901723) (lf 1646787) (lf 1630362445917470762) (lf 10200834072)) (node (lf 1026919682631073954) (lf 14027432139) (lf 2007225) (lf 1335410))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 62125695639569) (lf 9003002018649834406036) (lf 3547567)) (node (lf 12013723795) (lf 1414163272303001626) (lf 6510338139) (lf 3482023)) (node (lf 12684861595) (lf 98531217821732469624815622) (lf 110016824881924623227781164) (lf 10940022812)) (node (lf 11879653543) (lf 114912858300559) (lf 139104664395965) (lf 12482797626))) (node (node (node (lf 25839664226315) (lf 16912449650) (lf 25839664226315) (lf 25839664226315)) (lf 1466419) (lf 48934106505241) (lf 3490127)) (node (lf 5838659591) (lf 68723570860061) (lf 15101272273) (lf 3375485)) (node (lf 15100797081) (lf 15638077641) (lf 62129454063665) (lf 11678236718)) (node (lf 90067113590792198824411146) (lf 53331750363153) (lf 3293443) (lf 15033172035)))) (node (node (node (node (lf 1597579) (lf 131955220676686) (lf 1597579) (lf 1597579)) (lf 7315234829) (lf 63227623530515) (lf 3195173)) (node (lf 113811198697607) (lf 12416622771) (lf 990912328639266970) (lf 3490145)) (node (lf 50029725442067) (lf 1548465) (lf 1908841) (lf 113259361976336)) (node (lf 368681) (lf 129207314800843) (lf 1666395090623021106) (lf 1597603))) (node (node (node (lf 13356032135) (lf 128657491050586) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 6241853525) (lf 3473719)) (node (lf 14027202705) (lf 3825639449) (lf 123709890977949) (lf 3441003)) (node (lf 8043492070650799079562) (lf 1745097) (lf 129758144512202) (lf 13087473688)) (node (lf 3154436103) (lf 14832771277) (lf 134155989614776) (lf 13087653934))) (node (node (node (lf 11476787339) (lf 1876082) (lf 11476787339) (lf 11476787339)) (lf 132503030849705) (lf 52232641470487) (lf 3260741)) (node (lf 14161436819) (lf 103916399648923) (lf 6376087631) (lf 3391859)) (node (lf 14832607389) (lf 109964519030918) (lf 139104127639757) (lf 113260167282716)) (node (lf 12416589993) (lf 114363102478478) (lf 139104597278908) (lf 123157785346106))) (node (node (lf 43433863553039) (lf 3959840787) (lf 12691792317210304249880) (lf 3408215)) (node (lf 86871620378770) (lf 12685107381) (lf 106993846205060452603936802) (lf 3506557)) (node (lf 1286297) (lf 15638012041) (lf 13577380161132188794928) (lf 13825720398)) (node (lf 129205167038635) (lf 123709085573321) (lf 3449251) (lf 835651)))) (node (node (node (node (lf 1105927) (lf 15033172054) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 63228026183699) (lf 3326245)) (node (lf 7600842263877932630150) (lf 12685090997) (lf 53332555817037) (lf 3359079)) (node (lf 50031738707987) (lf 614467) (lf 16175145161) (lf 15369109520)) (node (lf 1417379) (lf 8043708269824413548682) (lf 13724904574675183108148) (lf 14631067738))) (node (node (node (lf 900803498022609030) (lf 15033213024) (lf 900803498022609030) (lf 900803498022609030)) (lf 96768768688270) (lf 14832804051) (lf 3359035)) (node (lf 3422740499) (lf 1515701) (lf 121510733389981) (lf 3178861)) (node (lf 33537051025429) (lf 1876181) (lf 1941613) (lf 123155503644696)) (node (lf 95668787273890) (lf 44535523139655) (lf 68727329366077) (lf 123156980039726))) (node (node (node (lf 13624500363) (lf 16107044966) (lf 13624500363) (lf 13624500363)) (lf 11879686289) (lf 12617996333166656897046) (lf 3211591)) (node (lf 810733705035423890) (lf 103366643826858) (lf 106390194929471084095537232) (lf 3539315)) (node (lf 10671546511) (lf 5973352521) (lf 139104127393965) (lf 15369207836)) (node (lf 8560118009301034123400) (lf 53331750412365) (lf 8658067569) (lf 128655343566906))) (node (node (lf 113809185431691) (lf 837768498751226002) (lf 14564270233) (lf 3539287)) (node (lf 1253401) (lf 103916399665309) (lf 893029) (lf 3408255)) (node (lf 1843353) (lf 58829979623499) (lf 132507057660081) (lf 1294437)) (node (lf 129205167022219) (lf 132505178595473) (lf 3383707) (lf 16107724912))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13825130574) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8633913991695749628042) (lf 132506252353681) (lf 3522835)) (node (lf 113810124972175) (lf 3825639475) (lf 12765570287955624935450) (lf 3440987)) (node (lf 48932092846089) (lf 16980091061) (lf 2007269) (lf 83572547584016)) (node (lf 352291) (lf 58829979607051) (lf 132506722107568) (lf 1294450))) (node (node (node (lf 2617434119) (lf 16107044950) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 981901281160872082) (lf 3457327)) (node (lf 10035389090457605750796) (lf 3825623079) (lf 68725987057741) (lf 3539303)) (node (lf 120407194820755) (lf 1728707) (lf 59930564976683) (lf 138548129792016)) (node (lf 1482925) (lf 7315497035) (lf 1135041811574325428) (lf 15704809578))) (node (node (node (lf 2885804043) (lf 15033319520) (lf 2885804043) (lf 2885804043)) (lf 26941189333009) (lf 14564368533) (lf 3522875)) (node (lf 12013707411) (lf 1531963) (lf 139103053652125) (lf 3375473)) (node (lf 10478164998020038606868) (lf 56630151012359) (lf 68726792478765) (lf 10201481240)) (node (lf 7046832169) (lf 12322848423588720623630) (lf 14020088509751603462204) (lf 131953073193006))) (node (node (node (lf 918828891648401546) (lf 138554169589866) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030800529) (lf 48934106603545) (lf 3408207)) (node (lf 1677910023) (lf 33539064504349) (lf 12987084341976316444752) (lf 3449251)) (node (lf 15100797085) (lf 15638012103) (lf 1974385) (lf 138548935098396)) (node (lf 58827831894059) (lf 62128917192781) (lf 3195139) (lf 704579)))) (node (node (node (node (lf 1597575) (lf 15369617486) (lf 1597575) (lf 1597575)) (lf 7315234859) (lf 1728595) (lf 3490077)) (node (lf 113811198697611) (lf 7852236853) (lf 120960977617098) (lf 3375457)) (node (lf 7969822186296669536392) (lf 9298010295745849426076) (lf 1612345848116297766) (lf 95667175669776)) (node (lf 1400995) (lf 120410416455883) (lf 1666395641519816786) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 14630559834) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417102) (lf 5973385299) (lf 3359031)) (node (lf 11879456911) (lf 170428060712982) (lf 123709890978005) (lf 3342697)) (node (lf 120409073868947) (lf 1679555) (lf 1630362445917274154) (lf 10939990040)) (node (lf 1368103) (lf 14832738507) (lf 1908953) (lf 16912769148))) (node (node (node (lf 5033517067) (lf 16107044965) (lf 5033517067) (lf 5033517067)) (lf 11879702701) (lf 48934106587207) (lf 3178821)) (node (lf 14161207443) (lf 1414163272302936090) (lf 6510338135) (lf 3506545)) (node (lf 14832345243) (lf 113812943986823) (lf 139104396091627) (lf 95667980976156)) (node (lf 12416524455) (lf 114912858267791) (lf 139104127525053) (lf 13087752250))) (node (node (lf 43431850270731) (lf 3959857203) (lf 53332287332377) (lf 3539279)) (node (lf 10256777027746147745798) (lf 68723570810909) (lf 123709823844560) (lf 3391869)) (node (lf 1302673) (lf 14027399305) (lf 13577380161132188991568) (lf 12483543098)) (node (lf 102816082665643) (lf 62128917192721) (lf 3326211) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 13825359950) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 63228026216531) (lf 3227941)) (node (lf 113811198828687) (lf 12685058227) (lf 120410617757850) (lf 3514795)) (node (lf 32437539397643) (lf 1515697) (lf 62129454243913) (lf 9664380944)) (node (lf 434221) (lf 120410416439435) (lf 2007157) (lf 13825761358))) (node (node (node (lf 7305658333200028598407) (lf 131956025983066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218744414351) (lf 7852466261) (lf 3506487)) (node (lf 7674638247921714299016) (lf 3825541145) (lf 139103053766869) (lf 3457387)) (node (lf 8043618172539944263826) (lf 1876169) (lf 129758144512170) (lf 113259898847256)) (node (lf 6912598055) (lf 15906513101) (lf 2072701) (lf 113261375242286))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 11879702673) (lf 47834326425623) (lf 3293509)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 6376054863) (lf 3424627)) (node (lf 8117414155484147122316) (lf 1646665) (lf 139104127639725) (lf 10469687324)) (node (lf 11879653513) (lf 114363102445710) (lf 139104060407996) (lf 12483076154))) (node (node (lf 43433863536651) (lf 7718002739) (lf 15101272277) (lf 3424599)) (node (lf 83573018345606) (lf 12685107373) (lf 125359560868002) (lf 3539325)) (node (lf 1286289) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 1294422)) (node (lf 102816082649227) (lf 132505178595529) (lf 3482023) (lf 1597542)))) (node (node (node (node (lf 1543577607) (lf 827478) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3162411)) (node (lf 7600842271574581174410) (lf 12416622741) (lf 68725987057755) (lf 3408231)) (node (lf 102815008792731) (lf 680003) (lf 16175145129) (lf 9664512016)) (node (lf 1482915) (lf 8634004080183119200394) (lf 13724936101521842143284) (lf 15033172003))) (node (node (node (lf 900812294115631238) (lf 15369764960) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768655502) (lf 16443416787) (lf 3391803)) (node (lf 5570453523) (lf 12416622745) (lf 139103053766813) (lf 3244397)) (node (lf 51131384569883) (lf 1026937276964864194) (lf 68727060930667) (lf 15369175064)) (node (lf 92370185240710) (lf 44535523139599) (lf 14020102025498824900700) (lf 11677769774))) (node (node (node (lf 15944059559947) (lf 933990) (lf 15944059559947) (lf 15944059559947)) (lf 16174686381) (lf 12617996333166656798742) (lf 3260743)) (node (lf 954848893111279762) (lf 103366643826842) (lf 12986944728738600517712) (lf 3178869)) (node (lf 87421510402190) (lf 7047159881) (lf 9298240007368016167116) (lf 10469818396)) (node (lf 1400875) (lf 53331750412361) (lf 8658067553) (lf 131953878499386))) (node (node (lf 87420906365063) (lf 102266662445218) (lf 1008925627771322520) (lf 3178841)) (node (lf 48929945346057) (lf 139100906021045) (lf 958565) (lf 3441023)) (node (lf 1843345) (lf 58829040082955) (lf 132506789224625) (lf 1876126)) (node (lf 6862972516324592599178) (lf 132506252353741) (lf 3326217) (lf 933955))))) (node (node (node (node (node (lf 1138823) (lf 119860592590926) (lf 1138823) (lf 1138823)) (lf 1417261) (lf 8265082710607389065360) (lf 3277079)) (node (lf 113811198713999) (lf 7852171315) (lf 12765570287405265141786) (lf 3490139)) (node (lf 10330573028832560988180) (lf 16980091053) (lf 57731273482279) (lf 85771570872336)) (node (lf 417827) (lf 99739700883462732043010058) (lf 64329148555315) (lf 16912728188))) (node (node (node (lf 4764917767) (lf 933974) (lf 4764917767) (lf 4764917767)) (lf 26941189349391) (lf 116562394103954) (lf 3506479)) (node (lf 10035389090457605750792) (lf 3422871575) (lf 53332555702301) (lf 3178857)) (node (lf 102815008776331) (lf 1859779) (lf 58830516477995) (lf 85772107743256)) (node (lf 1876141) (lf 6241787981) (lf 2007273) (lf 16107044899))) (node (node (node (lf 5033287691) (lf 138553498501216) (lf 5033287691) (lf 5033287691)) (lf 62125695688721) (lf 16443482325) (lf 3244349)) (node (lf 14161191059) (lf 32439015923739) (lf 8265136760400524181660) (lf 3408241)) (node (lf 10478164998020038606860) (lf 56630687883271) (lf 110016382146554406048989228) (lf 138548666662936)) (node (lf 7046897705) (lf 12322848423588720590862) (lf 139104664527069) (lf 11677876270))) (node (node (node (lf 918828892453707914) (lf 16107061360) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174686353) (lf 53332287348809) (lf 3440975)) (node (lf 5838675991) (lf 68723570860085) (lf 15101305049) (lf 3187075)) (node (lf 10671562897) (lf 13490512009) (lf 62129722695761) (lf 1294371)) (node (lf 58827026554891) (lf 53331750395921) (lf 3219847) (lf 1597526)))) (node (node (node (node (lf 1204363) (lf 13825261646) (lf 1204363) (lf 1204363)) (lf 4094042157) (lf 50033618231379) (lf 3522845)) (node (lf 96217938911367) (lf 7852171285) (lf 120960977617050) (lf 3440993)) (node (lf 1269787) (lf 12685090993) (lf 1612345848116068390) (lf 102264245534736)) (node (lf 1466531) (lf 129206509478091) (lf 1666395641519816754) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 15369715802) (lf 11208417415) (lf 11208417415)) (lf 1360113478899384334) (lf 7852433491) (lf 3408183)) (node (lf 14026940559) (lf 170427658059798) (lf 123709890977997) (lf 3359083)) (node (lf 120409073868939) (lf 1745091) (lf 1630361895557480490) (lf 95667712540696)) (node (lf 3154452519) (lf 15906480331) (lf 1908921) (lf 102266258800686))) (node (node (node (lf 13624254603) (lf 16108003440) (lf 13624254603) (lf 13624254603)) (lf 132503030849709) (lf 48934106488855) (lf 3195205)) (node (lf 12013756563) (lf 1414162721943142426) (lf 6510338127) (lf 3539313)) (node (lf 121508719730843) (lf 113263121064130) (lf 132507057873101) (lf 102265050841116)) (node (lf 11342766217) (lf 114363102478534) (lf 139104597410012) (lf 113262180548666))) (node (node (lf 25839664226311) (lf 7717953587) (lf 53332287234073) (lf 3162451)) (node (lf 87421443301523) (lf 68723570745373) (lf 1859683) (lf 3416479)) (node (lf 15100797073) (lf 15638143177) (lf 13577380161132188991536) (lf 1294403)) (node (lf 129204361732267) (lf 123709085573325) (lf 3350935) (lf 1597541)))) (node (node (node (node (lf 1597587) (lf 138552290541646) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 50033618214931) (lf 3260709)) (node (lf 6420178585566483398790) (lf 12148170901) (lf 1810525) (lf 3539297)) (node (lf 50029725442059) (lf 12617973936) (lf 62129454243881) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 129206509461643) (lf 68727329415253) (lf 704547))) (node (node (node (lf 13745036271623) (lf 14630666330) (lf 13745036271623) (lf 13745036271623)) (lf 792729753094504590) (lf 7852499029) (lf 3522871)) (node (lf 1204243) (lf 1405154423310975000) (lf 121510733455517) (lf 3506539)) (node (lf 8043618172539944263818) (lf 1745101) (lf 129758144315562) (lf 10201251864)) (node (lf 6912532487) (lf 15906611405) (lf 70926889558077) (lf 11677646894))) (node (node (node (lf 11476885643) (lf 16913309820) (lf 11476885643) (lf 11476885643)) (lf 16174686383) (lf 52232641372183) (lf 3342661)) (node (lf 15944596496403) (lf 102816351084699) (lf 1843297) (lf 3473779)) (node (lf 10671579287) (lf 5973286983) (lf 139104396091597) (lf 119857237147676)) (node (lf 15637815465) (lf 113813011087502) (lf 1056863) (lf 15369453626))) (node (node (lf 43433863536647) (lf 7717937171) (lf 14564368537) (lf 3473751)) (node (lf 86871620378758) (lf 12685107357) (lf 827491) (lf 3359103)) (node (lf 1843357) (lf 1663051) (lf 132507057856721) (lf 14631026778)) (node (lf 129205167055019) (lf 132506252353743) (lf 3514795) (lf 15705071722)))) (node (node (node (node (lf 1543626759) (lf 1876054) (lf 1543626759) (lf 1543626759)) (lf 15906250925) (lf 102158438002440724053245970) (lf 3359023)) (node (lf 7600842271574581174406) (lf 12685058197) (lf 53332555816989) (lf 3424615)) (node (lf 120407194837147) (lf 811075) (lf 15638012073) (lf 128652524994576)) (node (lf 1417385) (lf 8634058123378647646346) (lf 16980549845) (lf 15033720928))) (node (node (node (lf 900812294652559497) (lf 15033221216) (lf 900812294652559497) (lf 900812294652559497)) (lf 96218677297294) (lf 14295916693) (lf 3440955)) (node (lf 82814444134824463330082835) (lf 12416524441) (lf 139103322218709) (lf 3309933)) (node (lf 51131384569869) (lf 1630279) (lf 62129722712141) (lf 10201382936)) (node (lf 95668720124038) (lf 44535523106831) (lf 14020102025498824900668) (lf 15369355310))) (node (node (node (lf 24740957921293) (lf 16912449638) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3162443)) (node (lf 954862087519273109) (lf 103366643761306) (lf 12987084341976450695256) (lf 3277173)) (node (lf 10671595673) (lf 7047028745) (lf 8855504637150434525356) (lf 128653330300956)) (node (lf 32438747504683) (lf 62128917192783) (lf 8657969249) (lf 12483182650))) (node (node (lf 96216999387271) (lf 98968060313746) (lf 1794139) (lf 3277145)) (node (lf 48932092846103) (lf 139100906021037) (lf 1876195) (lf 3473791)) (node (lf 1008893188419813520) (lf 58829979639883) (lf 132506990739664) (lf 1294438)) (node (lf 8633913991695816810658) (lf 132505178579089) (lf 3457297) (lf 1597554))))) (node (node (node (node (node (lf 1204359) (lf 123159127523406) (lf 1204359) (lf 1204359)) (lf 3288703019) (lf 8855378520966094717072) (lf 3375385)) (node (lf 96217938911371) (lf 4094107701) (lf 121510733373595) (lf 3539291)) (node (lf 10330573028832560971784) (lf 16980091037) (lf 57731273252903) (lf 10604380176)) (node (lf 811043) (lf 99740291179273090748661770) (lf 64329148424243) (lf 11677319203))) (node (node (node (lf 10134610055) (lf 16912449622) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 119860928987282) (lf 3522863)) (node (lf 10035389090457605734408) (lf 170428060811302) (lf 68725987057693) (lf 3211625)) (node (lf 120407194820747) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 10604445720)) (node (lf 1876149) (lf 7315628109) (lf 2007257) (lf 16107462768))) (node (node (node (lf 2885902347) (lf 1876070) (lf 2885902347) (lf 2885902347)) (lf 62125695672337) (lf 14832803989) (lf 3350935)) (node (lf 10403111059) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3457393)) (node (lf 10478164998020038557708) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 10604478492)) (node (lf 7046766601) (lf 12322848423038629232654) (lf 139104664527037) (lf 138550143057966))) (node (node (node (lf 1171471) (lf 138554572243056) (lf 1171471) (lf 1171471)) (lf 8855234388183685070992) (lf 53332287348761) (lf 3457359)) (node (lf 5838659603) (lf 33539064438813) (lf 15101305041) (lf 3219847)) (node (lf 1302681) (lf 14564335817) (lf 62129722695729) (lf 1335454)) (node (lf 58827831861259) (lf 62128917192777) (lf 3285391) (lf 14631329882)))) (node (node (node (node (lf 1335435) (lf 128656685744206) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 63227757764691) (lf 3178789)) (node (lf 113810124955783) (lf 93091568025198314593337364) (lf 120960977551514) (lf 3473761)) (node (lf 32437539397651) (lf 1548473) (lf 1612345298024710182) (lf 13087408144)) (node (lf 1859747) (lf 129207314784459) (lf 1666395641519685682) (lf 1597475))) (node (node (node (lf 13355901063) (lf 14630568026) (lf 13355901063) (lf 13355901063)) (lf 1360112928808026126) (lf 5704933397) (lf 3424567)) (node (lf 11879456905) (lf 1515577) (lf 139103322218715) (lf 3391851)) (node (lf 6862900449933387776138) (lf 1679561) (lf 130307900137643) (lf 102264782405656)) (node (lf 6912548903) (lf 13758980237) (lf 16443580633) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 933989) (lf 10403045515) (lf 10403045515)) (lf 11879702697) (lf 52232641470535) (lf 3227973)) (node (lf 14161240211) (lf 103916399648939) (lf 6376087639) (lf 3359091)) (node (lf 14832345229) (lf 927851487757353094) (lf 132507057873069) (lf 13087506460)) (node (lf 15637749927) (lf 936862535504150670) (lf 139104597409980) (lf 12482953274))) (node (node (lf 43431850270727) (lf 63225475784723) (lf 12691792317210438565960) (lf 3359063)) (node (lf 87421443301511) (lf 11658617006051033448476) (lf 63229100089443) (lf 3441021)) (node (lf 1843359) (lf 14564270217) (lf 13577312604388730732592) (lf 1597598)) (node (lf 102815948431499) (lf 132505178595533) (lf 3416479) (lf 1876163)))) (node (node (node (node (lf 873787397950750854) (lf 14630469718) (lf 873787397950750854) (lf 873787397950750854)) (lf 11611234445) (lf 63227757748243) (lf 3309861)) (node (lf 7600770206283894702214) (lf 16443154611) (lf 53332555817045) (lf 3309923)) (node (lf 50031738724379) (lf 581699) (lf 13282160193960214593576) (lf 123154966773776)) (node (lf 1384611) (lf 129207314768011) (lf 68727329415221) (lf 1335382))) (node (node (node (lf 9740205152083657170950) (lf 138553095848026) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688294) (lf 14564368595) (lf 3277113)) (node (lf 1812127763) (lf 12416622745) (lf 139103053766861) (lf 3539307)) (node (lf 8043618171440365453450) (lf 1876173) (lf 129207784521898) (lf 119856968712216)) (node (lf 96218610196615) (lf 1695823) (lf 68727329366109) (lf 119858445107246))) (node (node (node (lf 13624369291) (lf 15704342630) (lf 13624369291) (lf 13624369291)) (lf 132503030849681) (lf 12617996333166656897094) (lf 3162439)) (node (lf 29139004497941) (lf 846779546229620890) (lf 53332555800657) (lf 3506547)) (node (lf 10671579279) (lf 7047028807) (lf 139104396091565) (lf 123155772080156)) (node (lf 15637749897) (lf 1712209) (lf 25636634718) (lf 12483084346))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 15101272265) (lf 3490135)) (node (lf 86871553228934) (lf 16980091067) (lf 860261) (lf 3383707)) (node (lf 1253521) (lf 50033081294923) (lf 132507057856689) (lf 15033679968)) (node (lf 129204361715851) (lf 123709085573265) (lf 3547567) (lf 16107044931)))) (node (node (node (node (lf 2617368583) (lf 835670) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 120410819158163) (lf 3408175)) (node (lf 1187857) (lf 16443220149) (lf 68725718605853) (lf 3457383)) (node (lf 120409073885339) (lf 1630403) (lf 1080992018976014504) (lf 131951059927056)) (node (lf 1482921) (lf 5436448843) (lf 16980549813) (lf 1335397))) (node (node (node (lf 1138699) (lf 128657893703776) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 14832836821) (lf 3473723)) (node (lf 10134659219) (lf 1515689) (lf 139103322218701) (lf 3342701)) (node (lf 10478020865789331144716) (lf 56630687899719) (lf 62129722712109) (lf 128653061865496)) (node (lf 1384489) (lf 43435743043599) (lf 14020102025498824769596) (lf 11677777966))) (node (node (node (lf 42333143965709) (lf 131957099724906) (lf 42333143965709) (lf 42333143965709)) (lf 11879653521) (lf 1777753) (lf 3342667)) (node (lf 1237015) (lf 102816283967642) (lf 12987084341976450695248) (lf 3309941)) (node (lf 10671595665) (lf 14027399367) (lf 9298226494919463764140) (lf 131951865233436)) (node (lf 58827026571307) (lf 53331750412305) (lf 3162371) (lf 138550948364346))) (node (node (lf 113809185431687) (lf 102266595197074) (lf 12765570287955625001034) (lf 3359067)) (node (lf 31337759285257) (lf 139100906021021) (lf 1908965) (lf 3506559)) (node (lf 1335331) (lf 50033081278475) (lf 132506990739632) (lf 15704768618)) (node (lf 8633859947400709554314) (lf 132506252353737) (lf 3490065) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ae38b82450f71 0xf022a3c4f90a8d 0xcea436c3dd099a 0xd7c1e8486f86ce) (w 0xcf4284487187aa 0x1a6637b869890e7 0x1a7443ac6e30c41 0x21e6028809490ef)) (q (w 0x1872063c0c705b5 0x1b8c346487b8dee 0x21fe37f85d690fb 0x22062fc86f50bad) (w 0x175c34586f70de9 0x1c6a441c4e10deb 0x1c1a442c85907d6 0x185a443c78107d6))) (q (q (w 0xc9c0ca86530d12 0x222e2f9869e9113 0xe44245488d8a1e 0xc841928530911f) (w 0xf4c1d4886e9123 0x225637b86c29127 0xdae1e4836b0065 0x8f22ffc6930bfd)) (q (w 0x6cc114489783ea 0x226e43d86c29133 0x2276419849d0ebd 0x138244fc33d07a9) (w 0x132c40b48a187d6 0x133c41448a38992 0xf52451c8a31032 0x13243ba48939126)))) (q (q (q (w 0x78c11548a58eee 0xd3c1f7833a914f 0x14c29a434f86be 0x8642e748a98472) (w 0x152c2be48ab842a 0xade15b81a8915b 0x22be3f28797002d 0x1e12458c5f90dd1)) (q (w 0x1a4c34848b3860e 0x199e3648666916b 0x189445bc6930cd1 0x22ee2f8862e9173) (w 0x19fa45ec4cf0ee9 0x22fe345867f8dee 0x18ea460c5f50c81 0x230434248c38dda))) (q (q (w 0x1f9c3cc80169183 0x1eac40080168f33 0x1e743f58016918b 0x1f2c3c68016918f) (w 0x12b41f8833a8f1b 0x1bee37d85d68f97 0x232625f84bd0675 0x1dc215bc2bd056d)) (q (w 0x17cc31142bd878a 0x231c04488069197 0x200c0448016919b 0x233426587e50f2e) (w 0x13342698818919b 0x1ee2466c8cd119f 0x1ed2468c8070126 0x234426588030126))))) (q (q (q (q (w 0x4d4006813291a7 0x4d61f6833a8267 0x23560088015025d 0x235e3b884d30ee5) (w 0x236619083230915 0x173246dc6f70c55 0x19ca46ec5010a06 0x1bdc33748df8dc6)) (q (w 0x15cc2fb86cc8cdf 0x188c36486fc91c3 0x238e11686238bae 0x8b4472c5f70c4d) (w 0x12dc19d48e78cf2 0x23ae337868a91d3 0x1bb437548ed88b6 0x23c6049815a91df))) (q (q (w 0x1ed4178824f0351 0x86c3e7881d0f2e 0x23d612581a891e7 0x6a247bc0930471) (w 0xc9a47cc81d0f2e 0x63416c48fb8c96 0x140c2e748fd8316 0x23f415b88ff8a02)) (q (w 0x21543d581a8856f 0x6542f686188f57 0x1866065848c8bdb 0x23d242ac4cb0eed) (w 0xbdc16d48f5849e 0x240637a84de91fb 0x1f3a481c12902b5 0x1e62482c7d10996)))) (q (q (q (w 0x241e09481250242 0x24260928121002d 0xc52485c1f50a69 0x230c316490d84aa) (w 0x244615682c9121f 0x1982489c26905b5 0x1a02330c68b0dee 0x245e33889158dda)) (q (w 0x18ba48cc4130ee9 0x246e116887590ea 0x18942fa86690579 0x17d618f8350857b) (w 0x122a334c8bd0ee5 0x1ec400b48bd8726 0x1e4c00b47898f12 0x21543b947938fc2))) (q (q (w 0x247e277877e923b 0x13bc41f49218f06 0x24960f982389247 0x1bfa1a7c34f0b05) (w 0xdb42c146ff8d26 0x17cc363492786ce 0x211424f88289253 0x87c29a492b8eae)) (q (w 0xecc2b0492d842a 0xcd4204492f8a02 0x1bdc35649318662 0x9cc16d87d09267) (w 0x33413e493584d2 0x1b4a49bc2d905ba 0x24e631e86d38dc6 0x210244ac8950d59)))))) (q (q (q (q (q (w 0x24ee29c853b0afe 0x15fa37bc6f70d9d 0x17dc36c493d8a72 0x72c0dc493f8b1a) (w 0x250e0d9882e9283 0x251629389330dd1 0x1b444a3c6ed0c59 0x1b3e45886ce9293)) (q (w 0x9cc174858d0b7e 0x47426348b18baa 0xcac19688d90926 0x157a4a5c3210646) (w 0x15fc1f7894d8a02 0xa6416d494f8b06 0x9542bf49518522 0x14ec0d988230f6a))) (q (q (w 0x18b42e082a70a72 0x18ec2fc85ef0dd2 0x9cc25382c90c72 0x474482875305d2) (w 0x228c2ea810d0252 0x1ba24a9c819123a 0x9cc2e082a911b6 0x86449b890505d2)) (q (w 0x8e246dc5d50a72 0xba43da87cf03d6 0x1ba42b885c1048a 0x1f3a4aac5d50d86) (w 0xaa4134827305b6 0x14ec4aa85f90c56 0x236c2bf882307d6 0x5843898753094e)))) (q (q (q (w 0x37c0b58313061e 0x208447c895302b6 0x209440c8797104e 0x24742d682af103e) (w 0x1ee246dc2bf0572 0x254e0d581b30476 0x143c4aac375113d 0x17cc357869f0a4e)) (q (w 0xaac31686310bde 0x394189893b12a6 0x210c403873909de 0x132c422883f107a) (w 0x16b415782c111b6 0x21d415348db919e 0x76c1348957845e 0x24de179893705b6))) (q (q (w 0x255a4acc875045d 0x24144abc27303c6 0xae415f81a9126e 0x22404780170246) (w 0x1e5c41088030366 0xabc40f8825103a 0x233c46980671146 0x113c2874937923a)) (q (w 0x17cc368869f0b22 0x113e31686310bde 0x8540ff495b854e 0x9a44aec2db05be) (w 0x48c4ab87d112b6 0x6cc044808f118e 0x20f4421880709de 0x24dc265879d107e))))) (q (q (q (q (w 0x236c03388d30446 0x233c451891d1296 0x2244ae48db855e 0x215445188070252) (w 0x257242ac79d09a6 0x2426044808f1212 0x183c4afc6e50bbd 0x7944b0c1950006)) (q (w 0x215440c496383be 0x19c42189570fa2 0x145a4b2c2690446 0x259e27b81950a7e) (w 0x16542c5842f020d 0x6440e385150a92 0xdec193846b12ce 0x3ac0f285290a5a))) (q (q (w 0x1ae42f186050006 0x179c307864b0d4a 0x196432d85e10bca 0xd5c01283470cae) (w 0x142c28784f7062e 0x1b44317869d0556 0x17bc2f886070d5e 0x187430f86210bf2)) (q (w 0x3ae27784cb099a 0x1f343b580830e19 0x241c03d8714820f 0x1fc00b407b8252) (w 0x1dbc3b887070256 0x13c03d88a50ece 0x1334264810705be 0x25400c896280f7)))) (q (q (q (w 0x13c0ab82230eda 0x76c134818505be 0x1de44848808820f 0x2414083879f0fda) (w 0x76c03d809f0486 0x9b4075822f045a 0x88c033895704ea 0x20942668269030a)) (q (w 0x1f6203dc9650996 0x9cc407877f1212 0x1fd43d18861099a 0x9a4111807b107e) (w 0x13bc4ad881880f7 0x27e03d8843107e 0x124c41183c90b05 0x142c20582450a22))) (q (q (w 0x20c27785910e26 0x228c40188250252 0x18b42f786d1047e 0x8b431885f30d3e) (w 0x188404f84cb099a 0x1ec153862f0be2 0x132c41040eb80ce 0x78c0758904820f)) (q (w 0x17c4310822f020e 0x19c03d82a70c5e 0x1b4203dc91d013e 0x233c468409f8dda) (w 0x3ac26688d281d7 0x1ee03d80eb923a 0x1ee03d81b301d5 0x9a413988550fa1))))))) (q (q (q (q (q (q (w 0x41e03d883c81d7 0x200c3e780931211 0x133448e87970fca 0x132c40f41918996) (w 0x8ba03dc07b020e 0x2524156410783c6 0x3ac40c41e58b1a 0x247446788d30446)) (q (w 0x1a6c28740eb9086 0x79436884550bde 0x1bb434d437b8b1a 0x11542c8850f0da2) (w 0x113c156442f88a2 0x6cc217c42f089f 0x206441f84ef01d6 0x210c48e88cf11a6))) (q (q (w 0x187c1174451907a 0x1b4407185ef12c6 0x644134858d03ca 0x5843a984a71162) (w 0x59c39a82b10566 0x2240d988af016a 0x200c4698795011e 0x247440d88270fc6)) (q (w 0x13bc266807b00ce 0x1ee22884cb103e 0x160c12d855f0af9 0xfac1e688230716) (w 0x16c422f84e307ae 0x143c285833d0a22 0x17e42f8868b0d3a 0x207c2ea861d0c42)))) (q (q (q (w 0x132c2668803103a 0x6a428d894e83cb 0x6443e7829305e6 0x9140f183151046) (w 0x236c116822f047e 0x234c3cb881d00ce 0x133440180830e26 0x115622884cb123a)) (q (w 0x1abc24783750a4d 0x7942f784950b6e 0x164c46d84550c3e 0x48c0418713104e) (w 0x200c044808f115e 0x228c22884cb099a 0x234c27781b3123a 0x208403d881f123a))) (q (q (w 0x209422884cd0996 0xa03dc4510996 0x207a0f2c5e10bbe 0xd7c2fa44518366) (w 0x1400680f288ab 0xb7410981fe89c7 0xb8417483150f9e 0x84c18a45958f2e)) (q (w 0x177e10181ff05e6 0xa4c2f0c0c904f9 0x178e3cb82dd05be 0x142c16388c30d35) (w 0x144441284ef04e6 0x14e429d88230afe 0x17962ea86e90b82 0x179e15682731049))))) (q (q (q (q (w 0x1884302c23f0451 0x18bc2fc85f10bca 0x24140f185e70c56 0x207c0d985df0bc6) (w 0x208446d82230b2a 0x5843a98827094e 0x59c27180df1032 0x24743cb807b02b6)) (q (w 0xb40e781ba8b2b 0x208c12a857f0476 0x178e3cb85390a76 0x8ec11e824b0401) (w 0x18ac2f381ab0c0f 0x178c2e086e90bf2 0x20842ea890505d2 0x209c0b08753094e))) (q (q (w 0x59c27180df1032 0x24743cb807b02b6 0x14a230ec5950f6a 0x1b0c27785f90d5a) (w 0x76c1f58571104a 0xc4412a82dd1046 0x14aa315c5d5047e 0x124c2fc83750d5a)) (q (w 0x18be2e080cb0dd2 0xb40ed82e1002e 0x18ac11d8239062a 0x207c3cb85d50bc6) (w 0x1c4c2ca87b50c3a 0x236c0ad84e302d6 0x129c4a581671042 0x228c48e81610ea6)))) (q (q (q (w 0x165640c882700f6 0x17bc2f2861f0c09 0xb2c31c863b0bf2 0x1b122f1c1e30366) (w 0x15c42e085e591de 0x954411853b07d6 0x802302c5d5047e 0x187611c8315042a)) (q (w 0x1c4c2f187b50c0a 0x129c410881f02d6 0x4a4093810d0f2e 0x5843a9882705d2) (w 0x20642ca8129120a 0x1ec451891d11b6 0x178e271815a8b2b 0x24ec317460580aa))) (q (q (w 0x6a401681cf118e 0x80409482f102b6 0xc540ed82150c0a 0x228c2ea823b0472) (w 0x20fc41d879d123a 0x8f401881ba8c57 0xf4c1ba852b03b6 0x1b142b883d707a2)) (q (w 0x1bac2fc85ef0d5a 0x210429d85c10dd2 0x18ac11f824f04aa 0x201c41f879d0baa) (w 0x1094246462b919e 0xf4c1c58931098e 0x9dc463802f07aa 0xb7416d815b0c0a)))))) (q (q (q (q (q (w 0x5ac12a88f50252 0xb8417483150fa2 0x5843ab88451076 0x18be4a5879d02ce) (w 0x24c432dc02f07a5 0x123413b8425118e 0x4a417882db02b6 0x1e740b386050402)) (q (w 0x1bac2c985bc8c0b 0x1b1413485ef0542 0x1f442b880db1222 0x4a418883d71262) (w 0x56c1e980e5021a 0x1754003802d0062 0x201c451891d02c2 0x23d411f8739119e))) (q (q (w 0x2104129883b0f3a 0x1a7e0d584cb04aa 0x1866091861902b5 0x18122f1c1270bc5) (w 0x8f412a88f50496 0x56c016816b0476 0x59c2f188c71076 0x8f2356c6190f3a)) (q (w 0x2104302853b0d3e 0x20ec12a88f50496 0x1864463816b107e 0x59c2f1862b092a) (w 0x1e7445188cf100e 0x4a430e891d0996 0x18bc31584950d5a 0x59c2f1884511b6)))) (q (q (q (w 0x132c403894b0f3a 0x228c48e88cf0b2a 0x6cc41e460580f6 0xb1c48782ac8c3b) (w 0x254c421862b84e6 0x78c26580e5107a 0x18fc46582288c5f 0x9cc41e82c70366)) (q (w 0x1a7e26582e903c6 0x1ab6094831105b9 0x1ab43e8869f1085 0x132c0b08757047e) (w 0x56a34fc8a3123a 0x4a416f82f10bc2 0xc54170862f0fa2 0x18143dc85df0d3e))) (q (q (w 0x20fc0b387390bc6 0x1654265879d108a 0x2474451807b11b6 0xf5422a83d080f7) (w 0x1656376861e88ab 0x10e426345e18c76 0x207c0d987b48c0b 0x6240c5823c8c5f)) (q (w 0x6240dc46078c0e 0x98418583148373 0x123234fc19d033e 0x8f43b446ad8252) (w 0xcea362c1ab0366 0x9cc166485587e6 0x236e0d9822e914b 0x14c22fbc5f70c85))))) (q (q (q (q (w 0xe4440e864389e6 0xba42e085391006 0x132c26685d5094e 0x252c0b08753104e) (w 0x228c48e84cb00f6 0x18e42fc86e90316 0x18e60b087528bf3 0xb1c41388f585d2)) (q (w 0x247426582730bf2 0xed432145f983b6 0x34416d8151098e 0x124c2478439084a) (w 0x200c3e783910252 0x1ec451881d0fca 0x190e48e84cb099a 0x190a483c0df02b5))) (q (q (w 0x24ba2fcc18b0bf2 0x2092321c23b04aa 0x14da2fcc4cb0bf2 0x24be1c8890989e6) (w 0x200a49dc1b30a1d 0x1ec40e8797125e 0x252c2fc84cb099a 0x13f427945f9923a)) (q (w 0x16ea4a4c18f125f 0x17e4451494b894e 0x9cc16f87d08bf3 0x15c29b495384d2) (w 0x233c403495780aa 0x190c0fd495b8722 0xe441ea46438432 0x14dc321853092cb)))) (q (q (q (w 0xf541e8803109e6 0x1ec46788070722 0x228c41d879d0fd6 0x233c403808f0bf2) (w 0x4a40918127118e 0x190e48e88a30bf2 0x259e02880530a6d 0x20ec3ce87eb1211)) (q (w 0x233c403807b0722 0xb6a484c5f91146 0xed40fd84c702a2 0x24244a485310432) (w 0x124c24780d1083e 0x23c1c88089119a 0x233c48e88070126 0x17e43ce87eb00f6))) (q (q (w 0x1092484c6431146 0x124c24784390196 0x56c45185f90fd6 0x256c3218909123a) (w 0x1ee03d85f91146 0x17e640384cb1005 0x190e46788a30722 0x1732484c54b0a65)) (q (w 0xc411d495b8b26 0x25ae0fa823892d3 0x17424b6c2f705b1 0x17324b7c59305c2) (w 0x252429b49718a96 0x228c32184930646 0x124c191892e92e7 0x7ea497c8a30c86)))))))) (q (q (q (q (q (q (q (w 0x14c42a985cb05b6 0x4c0688973125e 0x24c249848f119a 0x1ec0ab8089011e) (w 0x7ea466c8a30c86 0x178c094801712d2 0x594058848f0c32 0x154419d84090966)) (q (w 0x62c28085530a96 0xd7c18f85370a62 0x23a22f1c3d507a2 0x25242f148e98966) (w 0x1ec46683d5063e 0x17e22f1c8a30c86 0x24742f185f9919e 0x22bc26588c68bc7))) (q (q (w 0xa5c2e84643805e 0x24be2ca86d0919b 0x256e2c5853912b5 0x1aca4b9c12b0919) (w 0x25de31f89758d92 0x78c45289798a5a 0x17324bdc8430fa2 0x8e24bec5d3053e)) (q (w 0x8e24bfc219043a 0x174c4c0c2150436 0x72411c497f92fe 0x72401681ba9307) (w 0x8f24c2c239047a 0x1ee44c3c60700aa 0x17424c4c1ab0366 0x9cc164498b8606)))) (q (q (q (w 0x14ac4bb82ca931b 0x1bb4357498f83c6 0x20924c9c62d1323 0x1a6c287899589de) (w 0x78c166863b0bde 0x261c40f87b50366 0x22bc482803104e6 0x123c08681270252)) (q (w 0x208419e891d0c32 0x17e41ea88250bc6 0x25dc294469b9146 0x1a6a4cbc1e30596) (w 0x228c03d881d11d2 0xf541e8835f063e 0x13bc4cb469b8bf2 0x14e44c3883d0f72))) (q (q (w 0x17442e6803105c2 0x4a421d8017120a 0x123c212810d024e 0x23a4421848b0c32) (w 0x132c3ce883b107e 0xf4418f835f0d36 0x24742f1807b07aa 0x25ea34dc5f91146)) (q (w 0x20f434d837509de 0x20fc4c387b9021a 0x24740ad81290bc6 0x190c01888431146) (w 0x1e7448e8619002e 0xc8445185f90726 0xbdc2e8497b8d36 0x1234212843b132f))))) (q (q (q (q (w 0xb1a4ccc6190252 0x1acc2f9863f04e6 0x8e43dc81e30a56 0x87c100855d0af2) (w 0x17442e682e10a72 0xe4c1c5837500f6 0x20ec3ce88a30d36 0x25ec1e985e3107e)) (q (w 0x10924bdc9050bf2 0x13bc1bd499b8876 0x123441e82731312 0x24144bd85931336) (w 0x1ec30c88431332 0x228c34d8321123a 0xdee2f184cb107e 0x6ac0d986070f71))) (q (q (w 0x210c13984ef089e 0x178c41f8393107a 0xdec243815b01be 0x17e4451891d0d36) (w 0xf4a227c9050996 0x864321855d07e6 0x172c16d82dd0192 0x17e41c9838b0bc6)) (q (w 0xc84265883b11d2 0xdec243815b00f6 0x113c48e88a30d36 0x262617b85ce92f7) (w 0x25ee4bd844f00f6 0xb6c064829704f9 0x56c227897b0b92 0x132c3ce837b090e)))) (q (q (q (w 0x1a6c451891d00f6 0x113e2bc855c86f7 0xa5c0ff85cf0476 0xb41e9827d0346) (w 0xb7406480170c86 0xe2c2f1807b05b6 0x4a40ad881d0726 0x247434d83210f2e)) (q (w 0xbdc1bd85f91146 0x181c317464380f6 0x14b22f3c5e70356 0x207c412862f89de) (w 0x25ee4ca881e8f3b 0x18b42f786af0f39 0x78c4c287b4932b 0x20841ba899503b6))) (q (q (w 0x1e5c32189050bc6 0x178c2f3837b0d36 0xe4c06f8643120a 0xdec34d88a30bf2) (w 0x6a4227897c8bcf 0x8e401881b707a6 0x78c3da898712fe 0x1e5c40e882103b6)) (q (w 0x17cc359879c92fb 0x25f417082cb0c7e 0xe4c3cb8123002e 0x121c2fc838b0642) (w 0x179c0ad810d1146 0x20843218905123a 0x1a6c1ba85e306f6 0x2294412479d80f6)))))) (q (q (q (q (q (w 0x14ac35985f30c7e 0x25f43ce85d30a72 0x4340918487002e 0x190c48285e702b6) (w 0xe4c1bd88210f2e 0x1a6c19083750716 0x178c03d88a30bf2 0x24fc313437b923a)) (q (w 0x8fc482822d04e6 0x178c2ef831505ba 0x233c469822300ce 0x24741bd85f90112) (w 0x16c41b781d88bcf 0xc1418188f90a3a 0x207447485c90622 0x187c46d436f8fca))) (q (q (w 0x1b440f185f38bde 0x102c068858b0322 0x6f42f3836f091a 0x20944bd81b3126e) (w 0x2064033807b103e 0x234c11185e31042 0x23c00b8123119e 0xdec2fc80890f2e)) (q (w 0xdbe48e88a30fca 0x8aa2f3c5f7058d 0x114428746439136 0x8ac31085f10d3a) (w 0xa840d44451848a 0x172c2ab831304c2 0x1144411857d0b06 0x19c19e83cb06c6)))) (q (q (q (w 0x3141b785930e26 0x2094277881d11d2 0x20c03d848f103e 0x124c068819103c6) (w 0x23c00b88a30246 0x1f942fc80890f2e 0x234c2f188211032 0xdbe48e88cf06f6)) (q (w 0x17bc36882730b21 0x208c122822b0c3e 0x78c1b783cd07e6 0x23a4412819109de) (w 0x124c247840b01a2 0x233c469806700f6 0x48c40e85e31042 0x2243cb808f002e))) (q (q (w 0x1c4c40c88a30fca 0x24741bd85f90106 0x16543574191903e 0xf2e17b82dc86df) (w 0x1ec0ed81e30f9e 0x178c41088cf11a6 0x1e5c04780170246 0x1f941bd85f90112)) (q (w 0x208203dc91d1146 0x1aba228c5e312f6 0x1ec228852d0be6 0x19c40f819106ea) (w 0x233c46985e31042 0xb7a03dc91d06f6 0xc8c24941918252 0x1b9433644518642))))) (q (q (q (q (w 0x10ba2f7c64b0b2b 0x6cc075884309de 0x2474269837b11a6 0x178c03d84cb107e) (w 0xdee372865c81d7 0x1ec26580eb1079 0x3ae25587ca80f7 0x1e22217c3f509d5)) (q (w 0x124a2f1c08f0126 0x62c4ae45f18722 0xd8c0ec45f385be 0x6ac155436586ca) (w 0x197629d85c08bf3 0x1a72336c53b0ae1 0x13c1e8469b8dc6 0x1abe256833a8d3b))) (q (q (w 0xf42359c43f0675 0xeac24646d18126 0x1e5e43a82288dc7 0xcea3cec4770675) (w 0x251c34047cb86c2 0x1abe25586ae8d03 0x198a44dc26905bd 0x149a451c63b0dda)) (q (w 0x25142e048a592b6 0x25d429548cf8baa 0x4d61f8813491a7 0xf52321c6430ae1) (w 0xfd41e649058126 0x189e4708626923b 0x1cae398872b002d 0xc9c001895f0c95)))) (q (q (q (w 0x9ac13889608c97 0x65e0cb801684d7 0xb721ffc3ff0675 0x11042e648e185e6) (w 0x24fe0ea8266926f 0x251640b81170ea5 0xd423cbc7970559 0x1a4c365436586ca)) (q (w 0x251e1c883cc8d97 0x22224adc4af0ba1 0x1b8c24942118422 0x1bd637a84dc8dc7) (w 0x11fc4aec9150df1 0x176c24d895f8bae 0x1a04154497d8992 0x25fe20982730902))) (q (q (w 0xdfe1bb837f0c95 0x123424580570735 0x157e1da855e930b 0x16424c3c12905b5) (w 0x15fa162c52d058a 0x14ec293499584c2 0x1054206864a9333 0x1056239879c881b)) (q (w 0x157a1ffc3fb07fd 0x157e2c1857d043a 0x1e7614b829f05b1 0x2676207826d1111) (w 0x1a724c1c9830479 0x191c32f469d80ae 0x267e00183870bd6 0x1a424d0c5510a61))))))) (q (q (q (q (q (q (w 0x59438546918d96 0x21f426e46cb87be 0x15aa339c45b0ce6 0x59c396487d87ba) (w 0x175c37f86769347 0x269637c85d68dff 0x1d2a4d3c4a70de9 0x126c24e87c705fe)) (q (w 0x26ae24d86f49353 0x1bae37586ed0df1 0xc9a37cc5bb0bae 0x2240ad46558caa) (w 0x1bf637e85d6935b 0xf5c26f49af8d92 0x26ce0b4872c9363 0x170233bc6930ced))) (q (q (w 0x1da2375c5d70dd6 0x3944d949b582de 0xb342fb87009367 0x192431a49b78bae) (w 0x175c15487010c6b 0xf4401583cc9373 0x26ee17482c88057 0x15ac363c9af0d8d)) (q (w 0x26f61fa802a935f 0x26924dfc2af0629 0x39433946ed8dda 0x270613083148ce7) (w 0xd424e1c3dd09bd 0x11621a8c3cd0056 0xc9a346c68d11be 0x1bb431d464f8c9e)))) (q (q (q (w 0xb6a376c2cb0c77 0x13244d549c5853e 0x271e1c683509357 0x1da24e4c33b026a) (w 0x194c19349b39366 0x143c0e085168ca7 0x17bc19349cb8a12 0x1a1634986848bdf)) (q (w 0xb224e6c12d0925 0x20c204463b8c76 0x274637a87b8939f 0x12024e9c2e10629) (w 0x223a4eac5d712ba 0x257424149d78956 0xb6a4aec1170bae 0x14442bf49d985ea))) (q (q (w 0x27761a083c093b7 0x2522436c34110d9 0x6240de4949864a 0x108e1918422837b) (w 0xd322d1c5030b45 0x63413e434d863e 0x7ee0c581fa84fb 0x8020fec18b03f9)) (q (w 0x62c0ff42018316 0xe66190839883ff 0x1092210c3230841 0xc8c21344258646) (w 0x6ee0c481ba884f 0x9ea13fc18d04fd 0x63413c427b831a 0x80e0c5820284f3))))) (q (q (q (q (w 0x15721cec3210739 0xc841cd455d8a02 0x147e27f851e8737 0x156a2b0c5010ac1) (w 0x2242f1455b8a02 0x25060c489408bc7 0x13ca4cdc3231335 0xc5c1a444f3831e)) (q (w 0xe2618c83888693 0xe121c3c319070d 0x13dc28b43858632 0x166e27d859a8a2f) (w 0x15222ccc4fb0b31 0x13e42a2454989f2 0x106e18d841a8a8b 0x7a220ec31b0839))) (q (q (w 0xc5c1a341e98306 0x13c60c384f0868f 0xdaa227c501089d 0x1774450436b8696) (w 0x177e0c585de9143 0x267a1b2c31f06c9 0x60c4b1499f8632 0xdfe18c837e92c7)) (q (w 0xd3a206c31b0819 0xc6c4ce434f863e 0x17a62f48002933b 0x2f2001c5eb0005) (w 0x183c0ca40bd8c06 0x180e30881948bd7 0x652307c6130329 0x185c0ca46118c2a)))) (q (q (q (w 0xa3e314828e832b 0xc9a309c64d064d 0x1c042eb43278ca2 0x17f636485fc8baf) (w 0x182a304c6930c11 0x1924300460b8d26 0x1836324860c8c03 0xa3a05ec6490179)) (q (w 0x1b9432b428f8c92 0x185e372861a8c2b 0x184a301c6e70c05 0x1b8430746138dce) (w 0x186e370864e8c1f 0xc9a308c6c10c21 0x1a242f443278d82 0x18a634486528bd3))) (q (q (w 0xa2fdc6470bf5 0x62400b40038c8e 0x66e0cd80168313 0x5a0c7c18f002d) (w 0x62c00b417f82fe 0x6360c680168317 0x5a0ccc199002d 0x1d9c00b46478f3e)) (q (w 0x19363d080168c93 0x5a327c7a9002d 0x1d2400b46518f4e 0x195e3d180168ca7) (w 0x6a200bc709002d 0x3c0d440098012 0x4e00981a8801f 0x13c20d4c7910351)))))) (q (q (q (q (q (w 0x13ca278c4f5063a 0xc940c744f3864a 0x5fe3c7817e831f 0x6a2323c7ed0c8d) (w 0xecc22741a98fde 0x19263b78648889f 0x193a326c7f30c99 0x1fe4328464f8ffa)) (q (w 0x194e3a786528ca3 0x5a32bc7f50cad 0xbdc15b40178e1e 0x1a262ed89aa856f) (w 0x2672349c4cf12fd 0xdf44ee46c1830a 0x1b8608b89ba8d93 0x1b9600780090319))) (q (q (w 0x7fa373c37d12bd 0x33c2f9470180aa 0x1b1c2b84709801a 0x1c3e1c583508d8f) (w 0xe723a4c6350551 0x1d9e1e983cd00a6 0x15f42c1821d1299 0x26644ba86fc8f23)) (q (w 0x15723cfc7c10f86 0x7fa3d0c5d1043e 0x243c447a380a2 0x174a3d3c00f0026) (w 0xabc4e947a985ee 0x1b1e29d86c68fdf 0xd0e03783430789 0x1ef415c82bf0f4d)))) (q (q (q (w 0x25fe29c858092bf 0x14c00285f507a5 0x14e4298499d873a 0x26ee21d85d09357) (w 0x14dc4e9c2190ac1 0x39422c49dd8a62 0x2786014818893bf 0x1aa24f1c5930b15)) (q (w 0x18a435e49e58c52 0x25d433a45458a8a 0xd0427784570a4e 0x123a35ec41306fa) (w 0x19c1ea49e78252 0x1a74015878893d3 0xe8c4cf49eb8912 0x49c0918788933f))) (q (q (w 0x1e863d085cc824f 0x43424649ed8b3a 0x27c62ce85cc93df 0x15fa4eec39113b9) (w 0xa7c2e949f38a9e 0x244e086891293eb 0x1e9a4fbc3ab0a61 0x17bc20e47a78f7a)) (q (w 0x12544d485d2883b 0x11fc1dc84d88bdf 0x237c48a88b508ae 0xee637d89a510fe) (w 0xee21a4c0210691 0x130c19d43b98826 0x17b435f44c18982 0x136621f89368987))))) (q (q (q (q (w 0x1da2162c2c50909 0x137c1ef870b02ca 0xd8c1af857c8d7f 0xf0c1a483c0926f) (w 0x26a613285828693 0xf024fcc15d0ed1 0xa1d2c3a50742 0xf141e08045003a)) (q (w 0x27f61d6839a93f7 0x220a4ffc11d0919 0x2ec20d4a0187ba 0x14c205dc58d0b16) (w 0xe2220dc54d071e 0xe261e283c1008a 0x280e1d383a10a4d 0x123a355c5ed0d55))) (q (q (w 0x1372502c12d072e 0x129c26e468d8d1a 0xb74149827c940f 0x22b2505c2df1413) (w 0x1092506c36706da 0x115a507c48f019e 0x3443844a118682 0xb6c10987008e13)) (q (w 0x14c40f885609427 0x7c416e4a158a6e 0x102c2c74a1785e6 0x286e1cd848e9433) (w 0x2614212800d019e 0x287e25384de943b 0x115c3a5840b13fd 0x1bec37a88df094e)))) (q (q (q (w 0x119c4d149ff8682 0x1f1c3b487bf13fe 0x1b2c39649a38f72 0x1bd445a846709be) (w 0xcea365c76910fe 0x274a25cc4b9096a 0x274e2988537076a 0x1ee44d184950d95)) (q (w 0x14644ca46cb8f6a 0xe3c10a833b0f4e 0x14c4299859d0b3e 0x1ec42a589710ba6) (w 0xdec47d49a38f7a 0xd041d083898712 0x10c41ee886d08ca 0xf7426f84e10f6a))) (q (q (w 0x199c45a89a30f86 0x1efc4a486fd10fe 0x14843db87af0f76 0x1f0c28c88ac9347) (w 0x22d426f83d707ba 0x268c24a88e910fe 0x1ee43de87b10d96 0x16dc29346cb8f6e)) (q (w 0xf7c0b5870a9347 0xdd44d1858a93ff 0x474246848f0816 0x137a08ec4a70e96) (w 0x22d408e89a393fe 0x269443f86d31322 0x1edc3df84ef0df6 0x1f143e387c10ed2))))))))) (q (q (q (q (q (q (q (q (w 0x229208ec6cb0f72 0x1234247840b06ea 0xb244b7858c914b 0x43409487ad04e6) (w 0x1b4c4618991114a 0x1efc27786fb134a 0x4743db87c10f8a 0x268a08ec6cb0ed2)) (q (w 0x12543b4887f116a 0x268e160872c8d97 0x4763dc86cb0239 0xcea365c54d0a61) (w 0x21ba23ac47908ea 0x15f2437c43f0762 0x7443d349ff8a9a 0x283e507848a9443))) (q (q (w 0x24b62a9892d0ba5 0x17424d0c38f1341 0x9f2511c59f05f6 0x289616c82dd019a) (w 0x7a208ec9b50239 0x162a0f4c5eb0c2e 0x1afa30bc6fb0da6 0x119c39688810d16)) (q (w 0x1f1408e849b0772 0x1afe3da87b90f8e 0x168a513c5110a19 0xc242e94a29853e) (w 0x39c4fd43098aa6 0x117426b84650caa 0x1eec209834108ae 0x125c24c87870f5e)))) (q (q (q (w 0x19dc45b87b90f6a 0x1efc3e2811d10fe 0x1f0c28888ac9457 0x8c1eb83dd0a1a) (w 0xddc32a837f13f6 0x11742328461016e 0xd041dc848108fe 0x1e1c3d787bb0826)) (q (w 0x21fc3428677116e 0x1f1408e86fb0d36 0x2de2cf87a68047 0x1efc51580230f69) (w 0x1172011c7b90d7e 0xd0443f86771366 0x1f1408e84130f7e 0x1ed2011c7b50046))) (q (q (w 0xa1dcc6e70826 0x1eb416281e70832 0x126424b85ef0caa 0x14b43c387af0f76) (w 0xee2162c5270a72 0x8c3e087c51456 0x1d2a011c9b5023a 0x47624a849d0612)) (q (w 0x2742184c4131421 0xffc4ff43b988be 0xc2637f83088833 0x122a35fc3d70b01) (w 0xcea37fc3b5075a 0x4a416e49b38762 0x160c2a78a2093a3 0xbcc18a49ff8afa))))) (q (q (q (q (w 0x28860b087689423 0x27744e98335141d 0xf341b083509457 0x28be21b888e945b) (w 0x283a2f1c5e30ed1 0xe3419d4a318716 0x124c09387689467 0x8640fd4a358816)) (q (w 0x28e61eb8900946f 0x28ee47d837b070d 0x162c2c882850b35 0x28f62ce833a850b) (w 0x277a51fc5530b9d 0x19c44f49df88ce 0x27b64f6833a9483 0xcea521c3351461))) (q (q (w 0x268a4f8c8e913e2 0x28ea4d1c6f508ce 0x120402484df07c6 0x28ae1c88a2a948b) (w 0x11843458a4508fd 0x1bd4440891508ca 0x1ebc3dd87c3134a 0x2712522c4130046)) (q (w 0x16c43d38121052e 0x26a44af8261012a 0x1441a781fb0f12 0xac19885190a9e) (w 0x14c429b83cd07a2 0x27163de87b106a2 0x1da2523c0230f66 0x237c4ef872d02ce)))) (q (q (q (w 0x291c1ba847f0d06 0x291420987bd09e6 0x291651c87b50a42 0x7941a280e908b9) (w 0x9d41bc838311f6 0x1194230859108fe 0x1bd446f86d3122a 0x1f0427786fb134a)) (q (w 0x1ebc3dd8413148a 0xde63da87bf0f0e 0xbe44ff85a30b61 0xb6c2e589dd098e) (w 0x7ec095849301a2 0xd8c0288789141e 0xf44015832f0662 0x8643d88351079a))) (q (q (w 0xbe61c885370a62 0x123a348c6910ae1 0x28e417c44b98972 0x1ef427980230f66) (w 0x1f141dc83790f6e 0x278c2d842f98f72 0x1bec36989a3146a 0xd8c01187b30056)) (q (w 0x1ecc3d88351079a 0x1e263da87c50046 0xc9c22586dd0509 0x13742b284610a12) (w 0x14f44f8835309be 0x1e7c29387c70a72 0x1ec43c483750716 0x1ecc3d787bb0f7a)))))) (q (q (q (q (q (w 0x1a6c27787b50046 0x26944c886fb0da6 0x1f043df88810d16 0x16c229ec7c30f8a) (w 0x171410e86dd92be 0x24dc507834f0f22 0xac19783310a32 0x1ef43d88351079a)) (q (w 0x165c136858c869f 0x150431481950f13 0x6bc19f84290f8e 0x142c284833b13e2) (w 0x82c2be85110a32 0xe2c293852d0a72 0x1ec429e834f06ea 0x1e1c3d787bb0f7a))) (q (q (w 0x13bc3da80230f66 0x264437d86d30d36 0x1f143e087bf134a 0xbe4440868b1362) (w 0x1ee41dc83790f6e 0x1441e841af8f8a 0x28ba17cc3950a6e 0xe34365434f887e)) (q (w 0xe3606789ea86f3 0xee61c8888f091e 0x33c22b85e3113d 0xe44447848f0816) (w 0xc1418187a68a7b 0x1b2e19884c48a83 0x16623cfc5410ba1 0x1aca2ccc6290dbe)))) (q (q (q (w 0x10cc2cc46b38756 0xa2e2e085bb0516 0x215244fc3ad0af9 0x14643c8485587de) (w 0x271a49bc33b07e6 0x136419d49a3865e 0x9e226cc54b141a 0x227c3c842798526)) (q (w 0x26c631486de8f23 0x14f24e3c9491455 0x1ee4270868b0cde 0x6bc24a83b907ae) (w 0x14b21dcc0230f66 0x28843a5453d83ce 0x1ee43e381af094e 0x27ae041876893c7))) (q (q (w 0x14c4299839503f5 0x4762a5811d0bde 0xf4a2f7c6770dad 0xf5c385833d13d6) (w 0x19dc27088a108ae 0x1f0c440887f0d16 0x8c3d98949023a 0x104c3dc81af13c6)) (q (w 0x4763db87c50f6a 0x195416283830005 0x1644012833f0172 0x264404f845908ae) (w 0x21fc4d286770d0a 0x4743e087bf09de 0x278c3c387af0f76 0x1ee40d784970932))))) (q (q (q (q (w 0x1edc3e287b50826 0x12744fc874a804b 0x119c39681af0f72 0x1ee43db87b5004a) (w 0x178c0918768804b 0x15942be87c28173 0x14e419e85090a22 0x2e429383d707a6)) (q (w 0x1a2c4c8869b09c2 0x13bc44089a50df6 0x123444783750f82 0x6bc24a87b90916) (w 0x1efc01280230f66 0xf5c1c6411d8f8a 0x264404f84e1114a 0x13bc44089a50d16))) (q (q (w 0xee43da42c58f82 0x1ee408e82c5004a 0x944f181af092a 0x1f143df80230f66) (w 0xb4c4cd85d0823b 0x14dc4ab80cf03f6 0x223c1c8892d091e 0x9401187b3092a)) (q (w 0xb160d7894913c6 0x2ea1c1c3b30675 0x16542c5858d0d82 0x7042e688fb0b26) (w 0x143c105853906b6 0xcf429685270a12 0x1eec1e883d306ea 0x13bc01187b30f5e)))) (q (q (q (w 0x1a6c4d2809f1322 0x27b205dc7bf0df6 0x6ac2b180ef06d6 0x143c4e581270716) (w 0x102c22587690916 0x1cb435486df050a 0x1ed423284670c52 0x280c45280b90176)) (q (w 0x1bec4c8809f0d36 0xb143e084ef134a 0x1ebc3dd87bd0f62 0x11f42d984950f72) (w 0x278c01280230f66 0x47421887c50f7e 0x104c22c4023835e 0x2e62098456804b))) (q (q (w 0x2ee23f891708b9 0x8a08ec8c10595 0x12b45184023936a 0x25241c889c4824f) (w 0xd843b341af926e 0x173a142c32f09b2 0x152c28d85af0a82 0x16bc3cf42c5915a)) (q (w 0x167c2e8436b8a36 0x155c13087a70a82 0xdae1b5857d0b06 0xcec2a083b50b9d) (w 0x1ec41b6851b0b5e 0x1efa1c6c43f0f7a 0x15f429c87b50d7a 0xb143e0836b071a))))))) (q (q (q (q (q (q (w 0x1f1c2ee87c308be 0x155451e43b98bb6 0x146c2a085d30ba2 0x14263de87b10a32) (w 0x257c3d3859f0b61 0x15f42c1855704c2 0x173c12d80b68acb 0xc5205bc5410b02)) (q (w 0x2dc2ab857712be 0x2de2b2851b0a82 0x1f0c05b83b90f89 0xee62ed87c70bba) (w 0x15962e989950a81 0x1ed43df86bd0f89 0x159429c854b0f82 0x1ec422f886f0a12))) (q (q (w 0x1f1c2ee87c30f7a 0xcea2cac3b90bb6 0x15041d885cf088a 0xda42ba851b0a12) (w 0x173a284c7bd0f62 0x96c2a087a70b3e 0xc522d7c57f132a 0x257c2d885e38b8e)) (q (w 0x14242d785790aae 0x1f0c3d983b90b2a 0x1ee42ed87c70bba 0xee601189b50f6e) (w 0x17322cac5c50db9 0x18d415546a98aea 0xcec1da857c8d83 0x1ef43d88285071a)))) (q (q (q (w 0x176c3e3836b087e 0x277a36ec5dd0f86 0x1f1434584130cde 0xc1c3a5849d09b6) (w 0x1ed4396859d0ba2 0xfcc43784750676 0x117c36e83d707de 0x1f1c3db87bd0f62)) (q (w 0x1b762ee87c30bb6 0x17442d882bf0a81 0x155c4af45418a12 0x167428485af0b62) (w 0x2dc1f783f30676 0x176c3e187c70dba 0x8c3de87b10bba 0x26d43dc43b98772))) (q (q (w 0x23b21dcc3b90dbb 0x1efc26d834101ca 0x117c4d4870b07be 0x1f0c23c872d0f6a) (w 0x1254474838d0bba 0x1f0c3de87b106d6 0x1d2e2ed87c70bba 0x152c19d84371309)) (q (w 0x21bc28485af0aaa 0x1f0c3e3874b06ce 0x1ef43d885dd0bb6 0x1d2e3d983b90046) (w 0x1b723c3c0d10849 0x1c3c20a474b8e96 0x1ec42ed87b908ee 0xf944d8470f8f7a))))) (q (q (q (q (w 0x163426d840f0b36 0x237c36988b508b2 0x9cc29386b10d6a 0xa043d684ef01ca) (w 0x1e9c16e87c50f7e 0x14c1ba848703fe 0x98429c85cb0e16 0xf3439687b5043a)) (q (w 0x249c2be89a907a6 0xe341a9836108f2 0xdac3e0849511d2 0x1ec42ee87c3058a) (w 0x117c3d787bb0f7a 0x12bc51842c58f8e 0xb143dc841508e6 0x1ef43d8870f0f8e))) (q (q (w 0xb163a583b90046 0xb221a9c3ed0829 0x13bc139852712ee 0x4343df87ad0f8a) (w 0x123417082f706ea 0x110421b85d10916 0x136419d85390f82 0x1f0c3e383ef13e2)) (q (w 0xd4c3dc85dd0bb6 0x1ec4162836710de 0x1d2c1dc80230f7a 0x1f0c05b87c6858b) (w 0x1b7405bc5dd0bb6 0x1b721b5c2c50046 0xe3601187c70bb6 0x15942aa854b1439)))) (q (q (q (w 0x14243d885410b3a 0x16bc2ab85948883 0x17743e185090882 0xdac16280230f72) (w 0xdae4da83b9071a 0x15021c6c5e90dbd 0xfcc474833b0b3a 0x2dc3e187c707de)) (q (w 0x1ef43d885dd0bb6 0x17640d787c2816f 0x12bc25584ad0f8e 0x1ee43de87b109d6) (w 0x255c09741af816e 0xbdc20f848f09e6 0x27b44ad89d70722 0x1f1c2ce816f02ea))) (q (q (w 0xfd425587c30bb2 0x6bc1f6813507e2 0x1ef43d880b70f72 0x8c1dc82c506d6) (w 0x2de10e85ce8047 0x22820d7c23f0629 0x18a162c3eb0d22 0x45c240436b875e)) (q (w 0xb406581888773 0x11e60fa82de8883 0xb7a26cc2e90b81 0x4a424944f383f2) (w 0xb7414982de8a13 0x159612a82368a83 0x56a2cac1f505b9 0x108a2d7c12301da)))))) (q (q (q (q (q (w 0x6ec11e4691886e 0x33c24546b59306 0x80411b40cf891e 0x11cc20c84148dbb) (w 0x1afe29c86be8833 0x1b7e21f84370919 0xe72385c09307a5 0x1c2c1ea870f8752)) (q (w 0x14cc1d683988e5b 0xeac3e5474b8a6e 0x3ca3cfc3d107a6 0x73c0dd47ad805e) (w 0xb7406682d88f5f 0x1ede0d5823c8f67 0xaaa3ddc8e90919 0xa5c13e47bd9326))) (q (q (w 0x1f0e29c85708f7f 0x8b23e3c8e50455 0x266442246278c4e 0x23b61d484048f97) (w 0x26ca496c0c90319 0x25de249848f0872 0x674100435f86be 0x26c630386b50376)) (q (w 0x2582387c70f07a5 0x7cc50542098412 0x62c0c4823c9367 0xc7c1908904936b) (w 0x1f440f1883e938b 0x17862f082c69397 0x275e29b8a370a61 0xab24f1c36f0a55)))) (q (q (q (w 0x21d60d988db10ea 0x1c4a46dc91b0559 0xcf4287491b87d6 0xf541af83d093d7) (w 0x27e61c8853686bf 0x17442e783b50989 0x2836277858a93ff 0x226a510c2730b1d)) (q (w 0x226e11482ad03b6 0x8a2517c09f0b1d 0x9cc1534a3191ca 0x28de12d8a10946b) (w 0x15822e4c5c91451 0x17841174a29843e 0x28f61f588648bc3 0x56a522c4250925))) (q (q (w 0x123a523c1230196 0x27364e684250872 0x1eea524c4390849 0x114419884b31376) (w 0x1eee1f985f48967 0x25824ddc3610be9 0x163202ec05b00ba 0x14642be496189de)) (q (w 0x14cc1d685369497 0x293e0388706949b 0xd041e24a518ee2 0x29561a6803294a7) (w 0x238a311c623045d 0x153c29948e38366 0x29662ec856a94af 0xb7243ec5dd10f9))))) (q (q (q (q (w 0x28a652685331452 0x1c8252dc5e70bad 0x243274a5d84a6 0x1ea252fc851001e) (w 0x22530c539092a 0x1e32531c24f0496 0x29963ea800f0012 0x240c58189046d)) (q (w 0x2782533c1a9001e 0x278611c8237009e 0x2782532c01314c9 0x4c5334a698f66) (w 0x29a653482dc94cf 0x1dec004800f0c91 0x2532535c77b0026 0x25362bf85830766))) (q (q (w 0x29b6076812102b5 0x66e043808d0335 0xb62537c0d10925 0x9240ca4a718532) (w 0xbf451242498c52 0x29ce21c842285fb 0x29d60f685530a65 0xb7253bc08d02b5)) (q (w 0x29c253cc1eb1302 0xfac4084a718522 0x12743b14a7b87be 0x4844634a7d8936) (w 0x160a53fc7d1024a 0x152c2bf4a8187fe 0x2340e581ba9507 0xf020e5c239046e)))) (q (q (q (w 0x1b8c1cd4a8586fa 0xafc004439b8926 0x9f416d4a878572 0x24b404c815a9513) (w 0x2a264a88a889517 0x29f43aa84a7106d 0x2a3613e82de94fb 0x1572547c5a91155)) (q (w 0x9dc16b4a91876a 0x92c127801305e2 0x7d43a54a938462 0x2a5e0fa8536952b) (w 0x1dfa495ca7d1255 0x2a442e84a998a76 0x7d44a64a918b9e 0x1dc3244a9b846e))) (q (q (w 0x26444cc407780fa 0x232447484c480fb 0xec622284c10762 0x192254ec3350809) (w 0x29aa03cc07900fe 0xc5203fc25d04c6 0x27d44b8425d85ee 0xec42e942638a96)) (q (w 0x15c09743b18b9e 0x167c17d85ce93eb 0x2a863698590953f 0x160c551c5ad0629) (w 0xae42d842fb85f6 0x1dbc2ba886f154b 0x1af43b84aa78ef6 0x5f425d8775050a)))))))) (q (q (q (q (q (q (q (w 0x10fc23a833b1352 0x1df415c85b108be 0x1dec3b787730f06 0xa1626a807b0b3e) (w 0x1ddc46484771549 0x2a9c17d8577050a 0xed429c854b0efe 0x1dbc2cf8a23153e)) (q (w 0x9842c142fb8ef6 0x1dec3b7886f154b 0xafc2d84aa98a36 0x9842bf85c51557) (w 0x972554c51b1552 0xffc2754aad857e 0x2ac61308aac955f 0x29aa35ec6bd0ee9))) (q (q (w 0x178a17dc2fb1562 0x146c4ca8261057e 0x24622f1c51b1556 0x27c3bb859112b6) (w 0x24843168aa7050a 0x152c2aa82a90efe 0x1c9c07282730a72 0x1dcc3c185cf0ba2)) (q (w 0x16c415782990576 0xa662cf877d0ed6 0x248415dc54b0b9d 0x1b4c164859105c2) (w 0xee434386830bee 0x1dd43a38413022e 0x1dbc24a88e90982 0x132c4c587830ef6)))) (q (q (q (w 0x232435484ea8593 0x1e0c13982c90eee 0x1df414c85190ee6 0x1dbc2f18a6b0b3e) (w 0xa6617d876b0ef6 0x172c2be42c98b56 0xa1420a877685f7 0x1dfc2e785390aaa)) (q (w 0x21bc17d859f115a 0x29aa142c76f0ef6 0xb2414c82851552 0x1dc44c286bc850b) (w 0x1df43c1817d07f2 0x167421b85d11166 0x105419d877300f6 0x14e42aa877f08ea))) (q (q (w 0x1dbc130857f1506 0xd9c22f85b30ef6 0xb2414c8a6b154a 0x167c4c54299850a) (w 0xa1614282990593 0x123214cc37d0905 0x14ec4d742fb823e 0x78c29444c18bb2)) (q (w 0x1a0e24d87748bc7 0xf42354c8b90459 0x33c32446bd8722 0x4d404580910956) (w 0x1dec3b7894707aa 0x2141e848b38722 0x13bc44686fc9173 0x246620980ba911b))))) (q (q (q (q (w 0x218a4c5c16f1031 0x119c40149af86fa 0x119c39f4aa58e66 0x119c4214aa7907e) (w 0xc1418a4aa98e86 0x14411b4ab18496 0x1d1c1f58a1e9567 0x287e0bb81710e0e)) (q (w 0x8ea454c1f71151 0x96c5354ab39566 0x100c5284ab584c2 0xae45354ab787ea) (w 0x17bc2c84ab9857e 0x21c22f7c413004a 0x19ca55dc32f073a 0x20fc03d873f154e))) (q (q (w 0x2af628d894c8ce7 0xf3255fc16f0efd 0x1dfa359c86f0d66 0x141c1164ac182c2) (w 0x9142b9867310ae 0x24c38e87c107d6 0x2394494877f02d6 0x177426e86950d1e)) (q (w 0x19c41f807b10be 0x39413988da8a0f 0x215c43087d90366 0x9540ff87c10796) (w 0x141c2c1823f04b6 0x1cfc24a8ac1098e 0x19c1c9836d08be 0x1d9c243843f1126)))) (q (q (q (w 0x21bc1e686b3065e 0x139441087f51092 0x21e043892486db 0x141e0c489c50f25) (w 0x19ce24a848d1255 0x11ea032c04d00c9 0x138c1ce832f066a 0x113e10e844e8d1f)) (q (w 0x1722220c3230881 0x1341b545c9888a 0xdae01881ba809b 0x19b203cc08300f1) (w 0x4c372466d8bb2 0x1b961f98a4a8d67 0x9232ec5d90cb9 0x13443644025899e))) (q (q (w 0x1d9e2ee89c28d93 0x10723e0c8d91309 0x13ec2cc441d8636 0x224e18c8a3a8b33) (w 0x1e7a184c4d10611 0x11444bb479f887e 0x12ce19c84b291b7 0xb12492c19d1579)) (q (w 0x133c05d42c58bba 0x25de46c8a1c8177 0x2724c2c5dd143d 0x3d204dc09b000a) (w 0xe6204ec0f1000e 0x3c6298853300b2 0x277a07ac1a90d65 0x133c05c46b38996)))))) (q (q (q (q (q (w 0x133626687668173 0x26ca3b3c86f0f3d 0x1344373479f801a 0x1cb6049872c8dcf) (w 0x261248cc4cf1231 0x8642ae498582ce 0x5ac0bb809c9367 0x15c243839c9387)) (q (w 0x28763ea8a6493bf 0x123250fc067120d 0x13bc2854a3b892a 0x29961c8835e9497) (w 0x1c8a55ec0310f5d 0x1d42560c81507be 0x802561c70507be 0x14bc02c8ac58432))) (q (q (w 0x2b1e04986d10472 0x2b1611b8ab31589 0x2412564c3410a19 0x15fa3ddc6d10f76) (w 0x17d2565c4ff0a02 0x1544f045f59576 0x1ddc0bd8706959b 0x2b461ee83e1159f)) (q (w 0x29a569c08507a5 0x1640fd4ad580ba 0x2920fdc5330a62 0xc342e74ad780de) (w 0x1c5c1f08806861b 0x244045864895b3 0x2b76048865a95b7 0x102456fc39110e1)))) (q (q (q (w 0x14cc526856095c3 0x2b9600989b495c7 0x93c0d48a63001e 0xe5422a4a638496) (w 0x9440c4395800a 0x210a573c8431052 0xdf42964ae982de 0xfe41fa817c95d7)) (q (w 0x2ce04280b295db 0x2bbe17982f114cd 0x162a380c70105b5 0x35c147458b8826) (w 0x2bc60fa8532851f 0x240078013031d 0x92c5084af389fa 0x2bde21d85a295eb))) (q (q (w 0xf5257cc5110b61 0xc524b4c09112d2 0x4c257dc2bf049e 0x2bf63d982dd00ae) (w 0xf3257fc9490a6d 0xb6a516ca2d063e 0x2852537c12b14de 0x285619283210656)) (q (w 0x50c06a80d700b9 0x16c0a240d5828a 0x1794336405b8092 0x95c11c40d78cba) (w 0x5162438afc8287 0x1796571821d0a65 0x124a580c2450e0d 0x102c51d4b0386ea))))) (q (q (q (q (w 0x1df44b0877e9477 0x2c1e09589e0960b 0x28e2584c3410ee1 0x1e1425385db00f6) (w 0x1ddc17a874705ee 0x160429c86ea9473 0x176c03d82e11472 0x1d1c17b8785094e)) (q (w 0xbc4535826105ea 0x1bd2375c77705e6 0x1a2c4c24a398bb6 0x1dcc23388810e4e) (w 0x129c03d85db1472 0x1d1c17b87850eee 0x1bae375878105ea 0x28e62e484e50b61))) (q (q (w 0x1caa585c2730551 0x2439d800f0026 0x2432b4b0d8e76 0x2c3e4248013001e) (w 0x62a588c1eb0f65 0x1e4a589c0130012 0x202c009800f0012 0x9840db8236962b)) (q (w 0x160c2aa8404962f 0x6cc4064b198afe 0x143c43b822c901b 0x1e4c277834100e2) (w 0xf3432788af0366 0x152c22787f50c9a 0x4418f800b047e 0x173c3d88321002a)))) (q (q (q (w 0x2c0088015002e 0x8a41b785e28c9f 0x19340f181b309de 0x2450e8b0f14be) (w 0x9fc06d82a1001e 0x78c4f188a684ff 0x149c1b7822c8f63 0x1f743eb84ef0366)) (q (w 0xdb41ba80670f62 0xe6c1b6c49302b6 0x3415080c5017e 0xdb454540bf8246) (w 0x48c05f80c901a2 0x9fc003800d0026 0x291205fc43f0046 0x4a40ff800d00b2))) (q (q (w 0x13140be80bf13a2 0x10fc19d836100f6 0x2fc0b08284817f 0x16c423a84150ba2) (w 0x14e42a585550aee 0x243432785cf0a02 0x96c132823f1382 0x24bc11440bf862a)) (q (w 0x9cc27781b30b1a 0xb643c681e30c9a 0x297c0c58909161e 0x4c00780090f4e) (w 0x167c57980f50352 0x243405f85930a06 0xc5412d823f1382 0xab42298590817f))))))) (q (q (q (q (q (w 0x22ec36980c58a1e 0xb1c31f863d1116 0x15943d381e30366 0x19344848b0f09de) (w 0x2bcc17081890316 0xc1450e82730352 0x2b2a13fc30305ee 0xc0c004836d8622)) (q (w 0x3a327c0bf060a 0x23e452f827f06da 0x193c05f83050606 0x193c1b680128c9f) (w 0xdb605f8303060a 0x7640de80931361 0x2a0c58c817d0072 0x34a01cc00d000e))) (q (q (w 0x5ac4e187c10266 0x110c21b803907f2 0x249c27484750676 0x171c2aa85cb0b62) (w 0xbdc2bf858304f6 0x2a0c0d08303060e 0xdb413080bf0a36 0x171c4ca4039802a)) (q (w 0x2fc1828284837b 0x56c3d683d483b3 0x4de0cb8137011e 0x4dc002808908a9) (w 0xf24347815a8113 0x226044839d00ae 0x9cc0d980e51221 0x218442b88210e7e)))) (q (q (q (w 0x279428b4137931e 0x116c28584a5067e 0x183446f869b01aa 0x39429386b70d62) (w 0x1f3c39784ef0366 0x1d343e887d70e1a 0x1f743c587d30f92 0x6401181370fb2)) (q (w 0x8040cb810d13c2 0x122c45e848d06ea 0xcb421484370112 0x172c2d8845f08f6) (w 0xfcc2bf85390b8e 0xb842b1858307de 0x6fc183830505ee 0x59c03d80391506))) (q (q (w 0x98405f851b03b2 0x249c58c403986da 0xdf441440898b62 0x6f404440d5900e) (w 0x146c13080bf0072 0x5ac142403986da 0xe605f83050072 0x160c2e384e90b61)) (q (w 0x98428d80390afe 0x1ef201cc0bf06da 0x257c50e85e30366 0x3942b284ef05b2) (w 0x624326818b04fe 0x2c340d48a5f11f2 0x3d40098009161e 0x14e42a58557001e))))) (q (q (q (q (w 0xb0415c82af0a02 0x15fa044c039057e 0x16b42d48089061a 0x264c15340398072) (w 0x9cc27781b30bc6 0xe8c21689e48113 0x16341ab81c30a2e 0x142c287852d0b22)) (q (w 0x13bc0f180890452 0x18c44ba888b1196 0x9cc153862d013e 0x76c11b40bf8366) (w 0x23ac26d41378356 0x6260728467004a 0x194c463849d0f31 0x4c00488c6832f))) (q (q (w 0x80411c41bd801e 0x1d1a0ecc0050052 0x3c00b427f822e 0x6f641d81bc850b) (w 0x1932186c8bb0cc9 0x211c00780130012 0xdb60098a5e867f 0x160a1f7ca310bad)) (q (w 0x176437e43f387f2 0x8a4021820888f7 0x76c1144043845a 0x155e33b8ae68413) (w 0x2882327c0710e2d 0x2040a1468f8826 0x17641f086c68287 0x47608e84828f17)))) (q (q (q (w 0x18a23d3c1b70475 0x5ac38947ad8942 0x128c25086548f63 0xe5e1cb85368943) (w 0x151a251c4a30f59 0x15cc2b683e30416 0x151e0b987528417 0x33a3d6c9750a51)) (q (w 0x129c3a947bd8722 0x1f2617082f50cba 0xaa34ec69d115d 0x1eb423d47d38722) (w 0x144449e447b8a76 0x235c1c8866890ef 0xdd41eb86d0917b 0x17042918482925f))) (q (q (w 0x24f60bb87128a47 0x2402093c335024d 0x1ec40c83eb094e 0x5bc31c895f8bb2) (w 0x208c12987130ee6 0x2b1c2c0498f84aa 0xf7c41188031327 0x129c480895f07ae)) (w 0x206438987530bb6 0x5bc0b5816100f6 0x4c7c98f0ee6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725388294),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(17,11677712430),(18,12618090910408166268950),(21,114363102478471),(28,2072817),(33,3367548648892260790728930442054176270729756678),(38,111611974123661),(45,85837127731351193309552651),(46,16616688715103144019930474951534026758),(50,918845935957803149),(59,788216806007513231),(60,113809252556943),(61,1835103),(62,15385147569556775780426),(63,1085466478122352785),(67,842269899086880907),(68,34760602292582298973306927),(77,927837191354318991),(78,10604445847),(79,3416435),(89,62871780364736984255660168),(91,1139544858761240749),(92,12618090910408166268998),(93,27808651550416138681237526),(94,130869245464505973024653331),(95,2332754435331308178302276473389103),(98,7505378012115240624332668513173542),(99,846779546229465235),(103,120960977551507),(106,8265123242997524987979),(107,37783101309053563100954672),(117,68917073748282960456048834),(120,8707921672962785788108),(122,1026919683100868776),(131,11142315338119445266446),(142,232760536037143348928926007322),(147,123709756661965),(153,981886983952629915),(154,8412728724089973891266),(155,96768767647783),(161,1085463728873529489),(162,547230857286301562250231775387),(191,80273610948643),(196,284755528955165385041017176089),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,986391134678106271),(202,14905419600110310195234),(203,67707889381477186628796509),(204,873793445264703622),(205,7158151948349799022735),(212,107214464712872),(215,12617973809),(220,11678318759),(221,11275657350),(222,1008905284121591904),(229,833262699832230047),(236,70729023428980979902242951),(242,14351864145614343323654),(244,2028384577127457100133599765872650),(253,8707921672960638042284),(254,1053944579064430763),(255,1053937981860438154),(256,1053944578930204810),(257,1053944579064422538),(260,1360181098931675174),(261,61151870920151990288516444850930188331),(264,18112759891526742782501742838389424141),(292,153824246902122092289668271055942927532049),(302,139100771778736),(305,1139543212648267957),(309,2028404386283890317982686632820742),(316,103916332540050),(317,12483723443),(318,12081062034),(319,711654509138894875),(322,564555065922452710034360025104),(325,517250467903342506548398626695164291776578),(327,1072091135083769661873400815641),(332,104576031423286146071388186),(347,1139513522478481561),(349,1139544862318485692),(350,91583731605986951859585038),(354,34156139337734042256015377),(356,16980345013),(380,1058470171206344843),(381,990912328639144093),(382,1139513522142945450),(388,38689869442725882091987023),(390,2744631),(403,14794739153262386675778),(415,98967590600806),(417,100949106390483070995275783),(419,12027664488512367419398),(420,6775131975356348764950071230414920),(422,13826064583),(423,1058466323519676623),(424,936862535504167106),(425,8412728726838752960706),(431,68916852324294334302339214),(434,7342632900436203716742),(437,13356040359),(438,1026919682631073906),(439,2973999),(444,1085496717980852429),(445,3187019),(447,2028466290842674116885172300431366),(449,8744783628215627874498),(450,12175256455500821782538),(451,12175328513094859710474),(452,3724368744495445259213762556098501381221564482),(454,13761568335255637671942),(458,129206508961931),(459,1058470171944239243),(460,981897982156300426),(461,8634062630277010899082),(462,1053962173263995018),(466,12322848430735546228806),(472,76473265980763713637466300),(476,104575551798932480008347677),(485,139100771664026),(503,4722789847626051567654),(505,1085495067438088337),(511,8892357587952331268290),(518,2028466291749516060052333485178886),(522,1026944424662892738),(524,72846451646456524242100418),(525,1085496717980950733),(526,282280555275775397087943393298),(528,14631469267),(529,119860996235410),(530,14228807826),(531,14631461010),(535,1085491220020134095),(544,116009685147786),(551,130307833077937),(552,14698438810),(554,113813010628742),(570,1026940025743884441),(572,1058448728716075162),(573,4612194984015730294826),(592,123315045737123898500644930),(593,122408351372412926619615298),(601,1139531116543705242),(604,68916852301775236653883546),(608,4612194984016132948048),(609,13466573562360965169186),(614,1585329197751697487),(620,114852675792881974466011165),(625,10201784459),(632,194620672491619),(633,1058448728715903115),(643,52896666536813259746492494),(644,986403780672577695),(651,1621357445551554600),(655,131957033337000),(657,517286689427102108695301729244003095109658),(670,13355924648406880313355),(672,102816485294234),(674,2271899778577775247328590166507564),(675,9731489820),(676,13429788193594314162220),(683,15828315341412536877078),(685,1135039063399416012),(686,1080994218401956012),(687,76171219020335037466517712),(688,1135039063399170220),(690,132502896591014),(709,13651113095330339184727),(714,1058449279075868826),(716,35365286459720864111280180),(717,1675407238955171892),(721,138554908508340),(727,986375739837407374),(740,16443482301),(747,28992077918),(751,1053943479552794762),(752,18136064235225958058344462),(753,13355929156955920621615),(754,9298240006267967250602),(755,1950091627960090666),(756,14942159955973048975366),(757,14315123789751604543522),(758,15089887040847405711394),(759,284755831186615783449415794710),(760,1058466323049865370),(761,8633918497494601515146),(762,70730204160226477888061574),(763,3547451),(764,170435509944342),(765,3350793),(766,3481873),(767,3514641),(768,3547409),(769,14499591230488700059682),(770,9298167940976341516444),(771,8633913992245169733770),(772,3514649),(773,3514653),(774,3547421),(775,14647165183078376472610),(776,14794739135668052885538),(777,14499591248083033849922),(778,3187015),(779,4722888963654916227154),(780,990912325216264334),(781,14647165200672710262850),(782,123151745146919),(785,4722789847075960176654),(787,316946806048744545341571121166),(788,14942313105852063088706),(789,4243021385369251004438),(791,13355960682153647882282),(794,3547447),(796,10671013916),(797,4722789854223926706202),(801,316946806196318497931247566862),(803,80273610948709),(804,86871217619078),(805,2028448957264014187361744988487686),(806,80273610948710),(807,8264789916150080593935),(808,1080944184179867760),(809,702641815480746012),(810,15052993570294320398402),(811,1053922586415644778),(813,936862532081139847),(814,14020088508102268911676),(816,2892111),(819,3481935),(820,14631026783),(822,13577366650333239574576),(823,3383639),(825,9298167934925336166493),(827,3514711),(831,3383643),(832,2842935),(833,981871588574765149),(834,3514715),(836,68725987041368),(838,316941969976585270539126980630),(839,13651113095329869389883),(840,119861331779730),(841,284754017687187866719887769622),(844,3383655),(845,3449191),(846,7674777865007989309526),(847,9298244482926741102748),(852,1508732266602610702),(853,13318999609771288756258),(854,990912328639144095),(855,8412728729038447247554),(857,1540284404713799705),(858,96218677100678),(862,1058466322915647630),(863,132502963200081),(864,238048025821206),(866,765698807601881127),(867,38690238422652149052342320),(868,100949254004974105169363023),(869,8265136760399987286172),(871,3121523),(872,936862535503962271),(873,3449203),(878,70729023428980979902234762),(879,120411087610010),(880,11585118278274758623261),(881,120410617782426),(882,132506990534857),(883,4722848418613416312911),(885,123157987418270),(886,4722789854223926640666),(890,576514084926357592),(891,3383667),(892,4722929496601989464156),(893,28186771550),(894,28455207006),(895,130306826453197),(896,70729097265498520043225259),(900,1053958323832209555),(901,936862535235526815),(903,70730204160228680669446282),(917,684627416971264024),(918,70730204160225930347012234),(932,238048025919510),(933,8670987648019868237962),(947,8412710712440109154446),(963,14228807859),(964,1666400589322141749),(965,37783101309054662545375249),(966,837749804301860922),(968,9298244509318241714379),(969,927821796849270862),(971,1844890605994411081750),(972,981864992377716826),(974,134702725243050),(975,102816082509963),(976,9335151511563212128460),(977,1053937981860438159),(979,792729753027199111),(980,139104060407995),(981,1135006073687965820),(982,1914089222441812010),(983,15637733510),(984,10671013904),(985,103366643761299),(987,96218677100583),(989,8892262999713289330822),(990,1058466873409659027),(991,16443138194),(992,8634067138824709456076),(993,13577871061738244931632),(995,1950085030084952078),(996,940891558501511095802221305942),(997,896344759033901351275193958474),(1001,1058466322915647623),(1015,11811659833),(1030,113254932537383),(1066,8892357580805304344770),(1077,8264925050529462878257),(1078,100949475365906288218857546),(1079,1026942225639678146),(1080,113813011112078),(1081,1612398074985767010),(1082,3800254485006878162958),(1083,132502963200105),(1084,6420237140058287759494),(1085,3383599),(1086,13577312604388730871887),(1087,28723642462),(1088,27717009502),(1089,576514084926324816),(1090,1080943082252017745),(1091,1080950781651984465),(1092,2028448957264014187371642338213922),(1093,3481959),(1094,38689869460746878073749542),(1095,1058466873409683663),(1096,15839617219),(1097,262473514573395310948597170186),(1098,3023211),(1099,1058448728514674830),(1100,1360143715536330794),(1101,767614105156092539241568190486),(1102,8855419025868775497821),(1103,1085495067505434827),(1104,12987016787982040104977),(1105,2744635),(1106,7505387898412236316570225952514146),(1107,11142315338119512449038),(1108,1062978716488294539),(1109,139104596893867),(1110,1139543212648366288),(1111,80273610948694),(1112,309520072913306434920503533597),(1113,71032693923594764448817310),(1114,3514721),(1115,3514703),(1116,936862535503962257),(1117,3449143),(1118,129206240657503),(1119,2892123),(1120,2842939),(1121,3416379),(1122,1134987379708313724),(1123,1008886590141939808),(1124,9335079445721964413122),(1125,3481903),(1126,1139531664621740211),(1127,309517654766519300482801418300),(1128,8264857495984155508782),(1129,1914089222441615402),(1130,878304192523108507),(1131,13825720415),(1132,14765744323),(1133,8412701700842472407194),(1134,16980418780),(1135,3449175),(1136,102815948423322),(1137,4722830405311532490766),(1138,3547439),(1139,1544761063621574670),(1140,9335079443522806939842),(1141,2892119),(1142,8265082710607321956496),(1143,3416445),(1144,932341340804694166),(1145,851277642123919406),(1146,716141066000506939),(1147,932341891634380959),(1148,98967590600790),(1149,14315123807345938333762),(1150,139100771729562),(1151,16980418748),(1152,576514084926357584),(1153,986391133402873998),(1154,932356186829086879),(1155,87421510336535),(1156,1139543212648317098),(1157,1062978718233223343),(1158,132503769120943),(1159,2580791),(1160,2213875028713502097430),(1161,103366642786331),(1162,3416411),(1163,2842967),(1164,34760011924705551143452694),(1165,648580475258585169),(1166,1085491219147604166),(1167,1053929181941653603),(1168,128653464494179),(1169,8634085096041432768608),(1170,1135039612953428137),(1171,132505715417264),(1172,3481969),(1173,1135030266030686301),(1174,873796744135131270),(1175,932341340804096075),(1176,1080987070167130256),(1177,3383659),(1178,8264988106421938421811),(1179,623994626214566603730171035842),(1180,3039547),(1181,1612345298024710191),(1182,10268360720),(1183,8855486591412219510928),(1184,12416565415),(1185,119852807610407),(1186,981870486445580315),(1187,1058466322915647686),(1188,227),(1189,114852675792886373586575389),(1190,9298244509318241452204),(1191,76171219020335036056862892),(1192,102816753819802),(1193,8264907041628645752883),(1194,113808983547975),(1195,129207784136843),(1196,1400645325454360590),(1197,1139544861244612796),(1198,38689094629935189449990173),(1199,8264704357103479005201),(1200,13651113095330943262770),(1201,2170465435547780508135207559380998),(1202,1058466322848465038),(1203,129207784038539),(1204,932356185352691847),(1205,1058448728581857422),(1206,139100771729578),(1207,139102985822269),(1208,1139544862318485724),(1209,990912328639144083),(1210,3481963),(1211,8634067138824843673804),(1212,1418692713071067178),(1213,7181459542),(1214,563003285842837578),(1215,132505111232621),(1216,103915594293390),(1217,96218677321870),(1218,12987196947361572855902),(1219,986391685037965471),(1220,139104597409979),(1221,10671095894),(1222,1414193508939948058),(1223,102266326458454),(1224,3416427),(1225,72845455409663460209189023),(1226,132506990739625),(1227,139104597278907),(1228,13356005721448725102666),(1229,16443400338),(1230,70730204164734479723225288),(1231,269902967976462551764787347462),(1232,1139539913509396685),(1233,1058460275534569666),(1234,27918336094),(1235,4722929486155689426973),(1236,132506722107537),(1237,129207784521837),(1238,932332544376094859),(1239,9298212923638247186507),(1241,1080994218401956011),(1242,7158124910807975280774),(1243,4722789853673566847002),(1244,576512433108434966),(1245,14564253830),(1246,1085491219147604103),(1247,12617908281),(1249,1237137),(1250,113812541137055),(1251,1135039063265075407),(1252,71032804631083553853604034),(1253,8634085135073625366571),(1254,8080583734224185606283),(1255,594278926414552331282430550159),(1256,986391685037899935),(1257,9298240006267967611082),(1258,4722789871818260496410),(1259,8670987639222433071242),(1260,102816283861146),(1261,132506990280809),(1262,76171182131347190535807180),(1263,1053963822531436699),(1267,990912328102273183),(1268,113813011087375),(1269,1612398074918617126),(1270,626470204061682465020520759490),(1271,120960977616923),(1272,76473265980769211464089794),(1273,1085496718383251629),(1274,7490215850328657715346),(1275,1062978719844114637),(1276,1058470171944542378),(1277,67963555842068352477073370509482319890),(1278,1067481768373346442),(1279,76473561110659443088392348),(1280,4722875442960160981071),(1281,1630361895557636173),(1282,1058466873409495179),(1283,106390195055573523063570461),(1284,842271548018737298),(1285,102815746965650),(1286,13651113095330943262802),(1287,120960977633482),(1288,102816686669997),(1289,70729097265498520244568235),(1290,1135039063264878779),(1291,129205167038618),(1292,1666447868389384242),(1293,70730278001249820706291850),(1295,87421509361679),(1297,139102986395829),(1298,103366643843242),(1299,1612416766616059942),(1300,76171182131347188388020378),(1301,9298240006267967594703),(1302,119310971953354),(1303,1878064824006098994),(1305,71032804572534009650282690),(1306,1396179110363332646),(1307,132503702012077),(1308,1044958823440687288),(1309,120406858768467),(1310,1080926589241925649),(1311,1139544861915447469),(1312,113813010046991),(1313,120960977592525),(1315,986404327542382734),(1316,14832787602),(1317,13208386729564038815782),(1318,129207784546474),(1319,711647911263723535),(1320,927828394320977935),(1321,100949106390486919353589774),(1322,62267059155462897364172935),(1323,1085496717980573866),(1324,13577366650333306880080),(1325,4722789854223926706218),(1326,97318524043280),(1328,139100771164253),(1329,1026919682966675598),(1330,71032804604059206437519502),(1331,8412526042313250930856),(1332,7158183480145401471146),(1333,98967590600862),(1334,842260551761551502),(1335,986399381686542483),(1336,102816753819818),(1337,121510666330258),(1338,1139539913509036205),(1339,788217356300238983),(1340,842269349196808334),(1341,1080977166776803345),(1342,1135026963334570077),(1343,8264857502583775559738),(1344,72846340947976033335263408),(1346,100949253964441708053258310),(1347,125356742115463),(1348,846779546699251858),(1349,4178656753193337445729113929236614),(1350,842272097774551186),(1351,139100637470891),(1352,9335151511563211866284),(1353,68915671597550781978534031),(1354,71032730812578761746538634),(1355,1058470170803527855),(1356,1053929182612824173),(1357,623994626140594960057253593254),(1358,8265100726655300206736),(1359,139104060137653),(1360,1896078671618916402),(1361,15637905584),(1362,927825092632322126),(1363,8634085116382599127127),(1364,1008889887065841751),(1365,134155989614761),(1366,139100771713193),(1367,72846193360509896266252482),(1368,139100570378413),(1369,96768768655499),(1370,132503232192670),(1371,8892344068353730928655),(1372,12416549022),(1373,8634058125027780444298),(1374,15637995687),(1375,15705317482),(1376,9298086833846011830353),(1377,7600761199081552486428),(1378,8744810635517526139046),(1380,13208337187767973437478),(1381,16175112368),(1382,7158129430351393734795),(1383,10603986960),(1384,86869002559567),(1385,936862535235526801),(1386,24846642980786600741089406530492738447876611440646),(1387,82209907568657337390530567),(1388,8265069165717538734161),(1389,932341340737519759),(1390,936862533691826311),(1391,1058466322848489614),(1392,4868360204402791544166196729479310),(1393,9298240006267967209642),(1394,4624869764775942602002249773301894),(1395,12618581872587074895894),(1396,10671243360),(1397,13355924648408021327914),(1398,8892272009660182266008),(1399,8412566580757278351528),(1400,1062978719843836079),(1402,102816686661805),(1403,138554908500148),(1404,134154915610729),(1405,12617900201),(1406,65893947393870761792094364),(1407,15772237994),(1408,711647913545441327),(1409,120410617364555),(1410,13651644543727077056562),(1411,66195846802871445708161179),(1412,927828391569842247),(1413,1396179110363332630),(1415,1053941280395296874),(1416,846779546028318867),(1417,68915929865476964667949194),(1418,927840490828922958),(1419,1085463728873611399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577750,get4 s2577750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c614982911219 0x13aa4e0c0290f5d 0x12741dc49e1826a 0x10b6216859a93c7) (w 0x28622cdc2931199 0x2a02466c48d0b26 0x23342e849e58a32 0x1bec08689450da6)) (q (w 0x9cc31d48cd8c76 0xb9e17385ea8c77 0x93c12582c911f1 0x25161f589008593) (w 0xab250cc49d1201 0xc071881f036a 0x9cc4c68113021e 0x11ac2528655104a))) (q (q (w 0x240446188bb08da 0x1f8c4d286fb1106 0x1c4c1f587951036 0x1d4c0b3816b0e6a) (w 0x208c2ee82e1060e 0x92405340e38072 0x11ac252813d05c6 0x233407d85fd08da)) (q (w 0x26e437e88831202 0x17743ca881b0fc6 0xe441183eb0ea6 0x1cd4102882504e6) (w 0xabc15c871311f2 0x5ac57d816102ce 0x20643b980e3062a 0x263c41382c900f6)))) (q (q (q (w 0x5bc3b940a78f9e 0x16c2053c0a701c7 0x2514389413d8a3a 0x1ec40c85dd02d6) (w 0x1dcc0b780391046 0x263c41380a7092a 0x143c1ab8516814f 0x9941f942058a16)) (q (w 0xb1c0ee85448493 0x11b423583e50b82 0x1bd448086e91186 0x148444089a512be) (w 0x176c03d881b0fc6 0x296a164c819094e 0xb2439a43f383c6 0x5840b387130ea6))) (q (q (w 0x176c1f9882102d6 0x2094139807b1032 0x29c3da87cf11ea 0x1dcc0b78773104e) (w 0x163421685908593 0x37c0ad8772885b 0x1dca285c067021a 0x914389851d82d6)) (q (w 0x2634156850b045a 0x239431a882504e6 0x6cc4d285d71186 0x207c01c88230bba) (w 0x29c3da807b0f9e 0x8a239ac8190592 0x8ba0eec20d03ba 0x175c47289b70a16))))) (q (q (q (q (w 0x1ae430a8346841b 0x15cc10583dd07ce 0xad2105c5dd0a1a 0x1844021863701c2) (w 0x8b400e820b0a2a 0x78c0d782870366 0x28d415682af041a 0x18d434d86c303ba)) (q (w 0x175c37d888111ca 0x9cc01c88230bba 0x206c3f181b3104a 0x29c3da87cf0f2a) (w 0x206403d82c90b66 0x7640f873505c2 0x160a021c54b0b01 0x38c00e40a787ea))) (q (q (w 0x259c02a835e803b 0x95c2c041dd8a6e 0x8360f182c68417 0x1b7212bc4ef0b21) (w 0x130c2a442879566 0xb262cf8a90856b 0x13bc4d289910a59 0xf9e209858e868f)) (q (w 0x1172261c0910475 0x8a285c3170636 0x19c0d582270476 0x7d44924227847e) (w 0x18461a0893a8b1f 0xea30ac0910479 0xf7438f437186e2 0x6a231bca7b0e22)))) (q (q (q (w 0x176442046dd85e2 0x1cd607287268e23 0x2c4a466c1f114ad 0xf9a47ac1a9001e) (w 0x3c09843e7813e 0xc8451949458026 0x152c38e498f8a62 0xd044464a1d8e3e)) (q (w 0x1c0416c4a218366 0xdb6428836c8e03 0x27f602c852f13f9 0x28c6391849b0e29) (w 0xb7a341c6830f09 0x294a4a2c8f5128a 0x1a3a354c1b30d52 0x4c2519c98d1272))) (q (q (w 0x2512522c005000e 0x4c142494581ea 0xa5c07a42858012 0xe1e024838694b7) (w 0x20fa4acc9590559 0x6cc56440d581aa 0x29ee209897c94bf 0x3c00480130ca5)) (q (w 0x2400986509503 0x87c4a64a83801e 0x15444c74ac78afe 0x103c325498f8676) (w 0x164449c82cc8c97 0x2bce10988f49593 0x6cc5254b0d83aa 0x2c660b387829627)))))) (q (q (q (q (q (w 0x2c6e431803910bd 0x2c760d183031521 0x8b4580cb010f01 0x176c4334b1f91ca) (w 0x78c42f4b218bba 0xdd42484b238fb6 0x67c0d18266964b 0x17860f185e0964f)) (q (w 0x190a594c50103f5 0x2b22321c1db0a72 0x243cc4ac989de 0x2a0a595c013001e) (w 0xd0442c4a83909a 0x2cae4168b2a965b 0xa12597c8f512d9 0x119c41342858e32))) (q (q (w 0x2bb42c04b318e8a 0x2cce233873c95db 0xe5259ac39113ad 0xf7c390439592ce) (w 0x129c2a34b379026 0x1f7c0f188628a8f 0x2de05b8a9090c7 0x99a51fc305147d)) (q (w 0x62c29b4b39843a 0x1d663ac8a809677 0x181624786050925 0xcd41c789d3141d) (w 0x2b042538ac29503 0x1d0423388229583 0x1c141f5875e9587 0x2a9e5538820967b)))) (q (q (q (w 0x1f3e39784670f9d 0x2cfe39284670ea5 0x2b6a4efc3ab13bd 0x134c5294adb8126) (w 0x2a162688a8494a7 0x268a264c4c913c5 0x32406349a38656 0x252e2ed894a818f)) (q (w 0x15120f4c18303d1 0xcc44f2454589f2 0xad627c82b493c7 0x62225cc4510971) (w 0x61413541898996 0x132e2698a2084d7 0xa620a2c14505b9 0xca44f1429989a2))) (q (q (w 0x133e26785ee89a3 0x2a02269c5d90d8d 0xf7c1e145ef8836 0x278e1ef8a528d8f) (w 0x286a4f2c3311539 0xe6c2128439066a 0x1c5424e87048873 0x288610c88f49437)) (q (w 0x7fa540c0f5165d 0x14ec41f4a9d8426 0x2c26584877c965f 0x2d0617982f106d9) (w 0x116c0128341105d 0xf861f08a529687 0x2b8a285c50b0fc5 0x28545344b45843e))))) (q (q (q (q (w 0x21ac4204a1583ea 0x2d2602581e8968f 0x280c21a85971111 0x222617484d90b7a) (w 0x1e02518c3eb1461 0x23944534b4b82de 0x2d360ed82c6914f 0x22fc14c4b4f85c2)) (q (w 0xa6608b849d099a 0x2b8a45fc27f0ee9 0xf745294b518316 0x26d64e289b496a7) (w 0x123c20584950d19 0x7dc1cb468d8926 0x6140c3859083ef 0x95e2098256830f))) (q (q (w 0x2baa1cbc8d91675 0x105c3254aeb89de 0xe4446d89468c97 0xdce272837291b7) (w 0x14dc4ee82d312b5 0x4d40154b3b8722 0x2ca25aac00b00f6 0x26d2594c4fd034a)) (q (w 0x4b44e649b58126 0x1b3c50649cd801a 0xf32367c5d50b76 0x15aa5abc31f0642) (w 0x22562ea8527112a 0x2d6619a83ad141d 0x2d6e27f85010af9 0x49c3bd88d90829)))) (q (q (q (w 0x1ec275807b11ae 0x14ec2778894824f 0x2d761c989cc912b 0x1d1c2fb82e91319) (w 0x24844cc81750d6e 0x1dfc03d876b0f06 0x191425482ee96bf 0x91c0ca860f0c52)) (q (w 0x16ec18d818504da 0x28344b0866d0b7a 0x24cc36986c30dd2 0x13dc28a85130d62) (w 0x175427788951332 0x42406c42ef8a76 0x164c2d884490536 0x1e0c44a82ef0a22))) (q (q (w 0x2d7c161811f12e6 0x1234245810d06ea 0x10a41fa878107ae 0x1e141fb8707026a) (w 0x235c46c812706a6 0x1df43bf807b0ef6 0x15ac1578af881b3 0x1cd431a89290552)) (q (w 0x16440bc86d90daa 0x175400e876b04e6 0x1da2084c53b00f6 0xa6e11f8b0112d2) (w 0x197c06b8a030709 0x9d416c800305c2 0x60c0ed804b04d2 0x266429485910632))))))) (q (q (q (q (q (q (w 0x19b436189330dee 0x147c2d840d78a76 0x29e43d38a8705df 0xa6c3b483c90912) (w 0x6406b823f1602 0x13bc0848b5d0c92 0x102c20f899b0f06 0x11f43bf877d01b2)) (q (w 0x1e041f883d7076e 0x1e141fb813507ea 0x235c46c812706a6 0xfd44e3807b0ef6) (w 0x35e46b807b024e 0x9cc4c689390b21 0x4bc4ab878309da 0x2cea06cc10d0ed6))) (q (q (w 0xb840a480d91292 0x1744067848f0816 0x27b42ce88bd111e 0xfb43bd813501ae) (w 0x236409383f507e2 0x35e334807b11ae 0x1d1a06cc7350ee5 0x42606b807b0962)) (q (w 0x2ac093c2310129 0x1af45aa82f90a6e 0x12bc49b84d10722 0x2524255833b01d6) (w 0x235c3b780d7095a 0xf320a4c07b0ef6 0x16341ba82a313d6 0x1a6449986f71332)))) (q (q (q (w 0x13bc2ea85bb0dd2 0x6bc2b6429b8a76 0x233c49982e10d86 0xd8c1e683751332) (w 0xa6c2c985b10a22 0x14ec27785d5055e 0x124c09586488537 0x24cc4cc83750056)) (q (w 0x1dac374840b16ba 0x175445885bb0d9e 0x1dbc3bd80eb092a 0x1df43c184ef0212) (w 0x235c515877f0a76 0x1e140a487811292 0xa8e06b807b095e 0xb845ae8a6f0c91))) (q (q (w 0x175426c865d0ed6 0x1dfc29d8109092a 0x1e044a488d71456 0x1ec25787850292) (w 0x8dc3b4435381ae 0x6ac0d981db0626 0x1a64499850f0a52 0x1dfc29d84ef0dd2)) (q (w 0x5243c089491456 0x12bc3c287830efa 0xd8c2d8833d11ae 0x1dbc20a84ab0676) (w 0x1dec03d80d7095a 0x1d22151c2a30b26 0x5e435b826901b2 0xdd4243899905b6))))) (q (q (q (q (w 0x19741a9876b05c2 0x17541a582a309b2 0x1dfc14d853b09de 0x5243c089491456) (w 0x4243c184150efa 0x3ac25584ad0676 0x12bc3c2876f0ef6 0x35c24a88d700f6)) (q (w 0x9a406c82a88547 0x18d43b582db02f2 0x233c35b82e105d2 0xf341ba84871332) (w 0x13bc29d829b0546 0x5243c08a2b0efe 0x1e0c20a89490efa 0x3ac2578785092a))) (q (q (w 0x12b43bd833b11ae 0x1dbc03d80d70956 0x96c47a40d78212 0xbe4093853681d7) (w 0x49e57e85368213 0x1ec0b780d70cd1 0x63c0cc8b5080f7 0x5260f986b481af)) (q (w 0x3c20ccc08f02b5 0x6cc311429b8a96 0x153c53542a380f6 0xd2e2c185810a36) (w 0x24021a9ca990f01 0x2cbc420436380f6 0xfb60388016870b 0x176c1f8c07b0de9)))) (q (q (q (w 0x107e1be899887ef 0x1b2a254c07b1101 0xf743c0432f865e 0x1ec26e44ab8ee2) (w 0x12c60d9871a895b 0x137640385db1029 0x1e143bf841f0f01 0xe161c28844883f)) (q (w 0x242a28fc1f30315 0x8222b5c3b50756 0x6cc42c4209847e 0x2c8438888448adb) (w 0x16f603d86fa8b77 0x27522eac4a90d15 0x984075460f80f6 0x115e03d845681d7))) (q (q (w 0x2282270c07b09c1 0x1ec241462380f6 0x120603d84808907 0x137a23fc07b08fd) (w 0x1ec26d44df80f6 0x116e03d845a89b7 0x116222ec07b08b9 0x1ec242445980f6)) (q (w 0xf0e03d83c2890b 0xf021e2c07b0789 0x1ec1e343c180f6 0xaf603d82bc878f) (w 0x175a322c07b1371 0x1ec4d245d780f6 0x19a603d887e8cbf 0xd2234cc07b0df9)))))) (q (q (q (q (q (w 0x1ec4fd434980f6 0x1b3e03d89b68d97 0xe921a1c07b0685 0x1ec1c443a580f6) (w 0x8e03d80228713 0x220a162c07b0589 0x1ec4ae46f580f6 0xee603d83b88def)) (q (w 0x2232260c07b0981 0x1ec30b46fb80f6 0x1bf603d89848c2f 0x47237cc07b0df1) (w 0x1ec3c5411d80f6 0x11ee03d847a8e23 0xfca291c07b0a45 0x1ec26943f380f6))) (q (q (w 0x1c6e03d8a1889a7 0xfba1a3c07b068d 0x1ec47143ef80f6 0x1aa603d86a88e6b) (w 0x1bb2113c07b044d 0x1ec31d46ed80f6 0x1d2603d8b428c77 0x281a363c07b0d8d)) (q (w 0x1ec4d3476980f6 0x142e03d850a8f17 0x1a323d3c07b1401 0xe4434407b80f6) (w 0x21fe0b787828d1b 0xfd420a85ab113d 0x220e33b845a9103 0x3940d988e708b5)))) (q (q (q (w 0x6ac11d8022911b 0x294c2868067156e 0xd041eb86671116 0x47608b811c911f) (w 0x19e244ac34108b9 0x2c2422e81b30d82 0xba43eb46c18efa 0x2354228489f8eb6)) (q (w 0x2c5435488f89143 0x168452883d7067e 0x2364557842f09d6 0x22c612d8261047e) (w 0x22f622e85890c21 0x22ec46f869b055a 0xd040d9822d0c42 0x29443be87710ee6))) (q (q (w 0x1af44de8108919f 0x139c2af88cf0722 0xe443f85b11162 0xc5411f817b1292) (w 0x5bc06c890d0046 0x1dbc357410982f2 0x42428c857b09d6 0x1b72084c31502de)) (q (w 0x146c2c088a1043e 0x5bc51c84e70d5e 0x157e18884d102ea 0xab43b98b091179) (w 0x199431a88df0d36 0x1dc40d983c30cd6 0xdd43be80d914a2 0x146c2d8843b0916))))) (q (q (q (q (w 0x1172357ca3714d6 0x1b7644783410cea 0x144420587710efa 0x295c2bf87c1111f) (w 0x741858215043e 0xc444a480390d5e 0x13ac1eb833501b2 0x5ec2af88d9155e)) (q (w 0x4240b7817502f2 0x223c00e46af90fe 0xa7417885b10892 0x36418886af0b42) (w 0x2364557817902de 0x1abe084855f09d6 0x1dac20589ef1319 0x19942fb88df08ba))) (q (q (w 0x19ae1a08a530cd6 0x1124288840b0db9 0x23d42d0829d0b62 0x19ac03382391302) (w 0xb8401c801d0d3e 0xf5c46c8aaf02ea 0x13ac35780230efa 0xc440bc80d90abe)) (q (w 0x112643f810902de 0x25ac50281b7012d 0x2bbc28d89251536 0x1dc20dbc03915ea) (w 0x1abc01181b70892 0x157c188817b02de 0x4242af842f0212 0x23645ac84148213)))) (q (q (q (w 0x16ac27484e50afa 0x102c36041098212 0xabc55c854f0f82 0x15fc160816f01b2) (w 0x160c27383fb014e 0x6de00e85ad0626 0x8e4224c0290375 0x4b40c644e98aca)) (q (w 0xcc47087b305b2 0x26c4a08ab9036e 0xd3446c84e90046 0x29c01e84e71442) (w 0x27426885830afe 0x5bc0bd830f0626 0x16b415c82c1057e 0x1c4354403d8212))) (q (q (w 0xfd438c80231016 0x8fc132825507ae 0x211c5658b5b103a 0x1c4446403d807a) (w 0x25c11d409b8682 0x15fa084c1bb1566 0x63618a812d8b5a 0x24320dbc2150432)) (q (w 0x76454384e995de 0x6ec0148239036e 0x76601c89251596 0x299c10082b909d1) (w 0x7645598237036e 0x6de5658039124a 0x7661fd857501e1 0xb2c1fdc8c10771)))))))) (q (q (q (q (q (q (q (w 0x1dd43a3827f0826 0x76427584950ed6 0x76c43f85ab003a 0x2d5c297835083b3) (w 0x16c2274c3f515da 0x2c0ec84198832 0xc2c14f84e90212 0x5d40bc817b0d3e)) (q (w 0xe448682e102de 0x7d44a48acb09a2 0x299a084c03d036e 0x2a520ecc2bf0572) (w 0x1ebc34f80a712ce 0x8dc11c80290376 0xe40ec810902ea 0xf40db89491596))) (q (q (w 0x8dc4e082388213 0x153c0f6857f09a3 0x2632084c1b70212 0xba41dc86870bee) (w 0x1dac209827f093e 0xe43ba87470f0a 0xf40b7817510fe 0x248426741b7803a)) (q (w 0x133e3b987750efa 0x2c240d982bd045d 0x3454642bd8efa 0xaf40ed874b12ae) (w 0x29c2c18a5107ae 0x2b2c4a2851b124a 0x5ec0ba831105e2 0x5bc0db803d0072)))) (q (q (q (w 0xdf405d42bd9292 0x1dd4584877f0826 0x16c42bd84eb092a 0x14dc3b884cf08be) (w 0x4c4522804f08aa 0xb7457e8269052e 0x5d416c8a250f66 0x5bc43f80d9007a)) (q (w 0x2ee0db831502f2 0x6cc240891312b1 0x1d1c3be8413093e 0x187c48a87850eea) (w 0x24643ba44cf8456 0xdd4440842f092a 0xf4c5ad83d1067a 0x19c5288ab716ae))) (q (q (w 0x8fc05d81db099e 0x5ec0ba82bd062a 0x21fc06c803d0072 0x6dc51b817902de) (w 0x8c0b787731292 0x2b2c510857e807b 0xc3c05dc5ad144a 0xf415f82b90626)) (q (w 0x954084403d836e 0x17643d5403d807a 0x112411b41099506 0x17643c042bd8472) (w 0x2892267c7850893 0x97417b84e98572 0x15960b784ce8abf 0x16ae2af8575807a))))) (q (q (q (q (w 0x762335c2f31449 0x1a7e12e82f711fe 0xf42d581eb099e 0x7ac34f45ab82de) (w 0x7d4093455f8abe 0x2a442cf89448d3f 0x252434f878511fe 0x1abe0b787848d3f)) (q (w 0x256c2cf88f51449 0x5bc34f86af11fe 0x92c188803d02ea 0xf422485ab049e) (w 0x7ac110444982de 0x11ac23686548b57 0x137c1d3857088d7 0xe9e1f1868b0d86))) (q (q (w 0xf8e1ec849909bd 0x137a052c3eb0149 0x49427944998cc2 0x1986477865e89e7) (w 0x1b3a34fc00d1599 0xd844a346af83c6 0x1a34432436186ce 0x1652346c5dd0bb6)) (q (w 0x1c3c1ea46c1823e 0x4ac065839a8dbb 0x19c448a847e8e1f 0x108406e80d28e33) (w 0x14cc2a78a2881bb 0x183e209860e8843 0xff620083fd13e1 0xe623a5c4130909)))) (q (q (q (w 0x2457247c18756 0x268c19d4847801e 0x14ca440c6e510aa 0xdd43a5488d9292) (w 0x22c611e8022911f 0x1660ff80591399 0x14c245ec2730559 0x1040f248c19292)) (q (w 0x4400a8016919f 0x16602c81fc802f 0x17420fec4130901 0x104c22e48d591d2) (w 0x14c41d480f091af 0x239e494869891c7 0x197a480c67708b9 0x199c34c490b945e))) (q (q (w 0x234e46986989243 0x7ac179824b14d1 0xbc417988f89267 0x24e64ba8698926f) (w 0x226a4a0c88b0d31 0x209a44dc8e50c6a 0x125425385390f52 0x1a5436684df0ae2)) (q (w 0x1c4c12283eb1136 0x56c3a980df02d6 0x1a562ee812902c2 0x177426f849d0c71) (w 0x17742ea863987d6 0x7434a88170f62 0x1dcc03387b50366 0x38e07188188bab)))))) (q (q (q (q (q (w 0xd7401b45d58baa 0xfac0528627038e 0x91411686250bfe 0x17ec32a40378bba) (w 0xd7407d8431006e 0x188c31384df0036 0x17741f583a7014a 0x1f8c40d816f1032)) (q (w 0x21ec31288b50bfe 0x6cc3898245045a 0x10c4108401b8f6a 0x137c05181c706ba) (w 0x29431186270ae2 0x17fc2ee83eb074e 0x21ec3618625116a 0xa0c4c58245045a))) (q (q (w 0x1dcc00d82ab055a 0x91411686211176 0x6cc2ea851d0e26 0x1ed43f187951036) (w 0x126c266401b903e 0x296068827c806f 0x289207dc3eb09bd 0x167409a41c78432)) (q (w 0x120a09ac4eb0ba2 0x58406c4211893a 0xbdc4c3435d82e2 0x12744138817074f) (w 0x3ec3d8451d894e 0x24f228ec98b0a3a 0x29842b845d592be 0x1c4c2fdc3eb01f6)))) (q (q (q (w 0xadc12e823f04a6 0x1754413896d03d6 0x147406c81791032 0xaac134835d0ea6) (w 0x22ec00d801d054e 0x22d434c89290b7a 0x167c47c435d8cd2 0xbdc12e8a91049e)) (q (w 0x14761578af50ac6 0x8fc129891b0cd9 0x147441387c9062a 0xd7407182af1042) (w 0x1a6425489290dd2 0x2062071c01d0036 0x7400d85dd0892 0x2b8a071c0e306bb))) (q (q (w 0x7d417b84499292 0x112228ec7e51266 0x38c0fa87e51266 0x112600e85630036) (w 0xcbc01884090e15 0x1f040b78157047a 0x14dc4578487028a 0x52c2b5894912ae)) (q (w 0x289412984490b36 0x165416c87b314d2 0x1f9407181f50a3a 0x38e00e801b0ac6) (w 0x23e43d9819b0ee5 0x24cc11b824f11e6 0xb0c3f281f5112e 0x6ac00e801b0446))))) (q (q (q (q (w 0x76418a444981c6 0x206431c87128a3b 0x19a445a816f02d6 0x74094881706ba) (w 0x2bec47a456b8ee6 0x17560f58a91052e 0x14ec29484ef103d 0x1a644ba85d5104e)) (q (w 0xb740ed882506ba 0x158c40e856b05b6 0x1124410801d0036 0x209c2ec893886bb) (w 0x15ae00e835d05ee 0x8dc0ed897b0a51 0x208417b88270a76 0x15ac07181ab0892))) (q (q (w 0x6c111835d11e6 0xb2200dc01d0586 0xe441140e38346 0x24dc18a42c98036) (w 0x7d40f5892503b2 0x252a1aec255103a 0xf0c40c866311de 0x1d4c04b880302de)) (q (w 0xf5c1e4896706ea 0x14dc17a80ad0a72 0x2bec4ca858300ce 0x134411c8925162e) (w 0x7412a835d057a 0xb24413801b1046 0xf241b388ec8893 0x16c420c8537015a)))) (q (q (q (w 0x8e449282bf0b06 0x9541ae82bd09a2 0x208c00e881d0fca 0xb2422485930036) (w 0x289400e435d9292 0xe42a388268793 0x208c201881906c6 0x1242201c3d70036)) (q (w 0xbd408f82db0f0e 0x126c25388170ea6 0x20644f28363092a 0x279c3b9441987ae) (w 0xc9c33e846e8893 0x10a4224881706ee 0x106426a83ff09ce 0x1f8c3f2881b104e))) (q (q (w 0xf0c1ba8823103a 0x1c4c03883c506aa 0x200c1eb8669116e 0x207a193c8230072) (w 0x208429b81db0546 0x139c224881706fa 0xdd4401871300e2 0x206419386f486ab)) (q (w 0x1c4c03883c306aa 0x200c33488b70806 0xd743da801b003a 0x209a193c3d71292) (w 0x206424d83558072 0x4a43b9437787ea 0x7417b84b2878b 0x68c10b83c887ff))))))) (q (q (q (q (q (q (w 0x1d4c17a8153009a 0x1234413843d094e 0x205c22483c507fe 0x741b1849506ee) (w 0x1f9440e885507ae 0xc9c1fa881907f2 0xc52026c01b1046 0x23e449b83278572)) (q (w 0x207a1bbc5770a36 0x99438980710e6a 0x1ed400d8823047e 0x87c0e343c586ba) (w 0x160c2c083770346 0x13400d8823078a 0x1a720e3c01d1006 0xac3d182dd0f66))) (q (q (w 0x1e44130893707a2 0x8740e3835d003a 0x6c41185830afa 0xae1648521009a) (w 0x205c495810d0905 0x5840b782dd06ea 0x1dcc0ed83d10d7a 0x6cc39a822900ce)) (q (w 0x1ed41308937103e 0x742c1823f038e 0x239400d8823115a 0x208433486850bae) (w 0xae1ae804d0056 0x209441089411625 0x87604183d2838f 0x14ca164c54f06ed)))) (q (q (q (w 0x239416485810412 0x207c0d981c70bae 0x74026802b0a22 0xd743da801b1046) (w 0xf440c402b9292 0x208c01583550bb6 0xdf4469401b8036 0x13610a8a568057)) (q (w 0x3620e3c2550045 0x2672104c17902de 0x1952164c3510756 0x1b221aac46108ca) (w 0x59c271435d9242 0x1384475802486ef 0x129c1b143c588ce 0x45c10843c98bb6))) (q (q (w 0x139c1b988c88423 0xd04441866886e7 0xffe1d4897687f3 0x23ea201c40d08ad) (w 0x216220cc3e507d2 0x27d4246442989de 0x1a143a5443d8916 0x115e1d182b48893)) (q (w 0x11be05c84130e31 0x2822259c9390a59 0x8322a3c4f303f2 0x9cc3dc81e312f2) (w 0x1f4441e84ef057a 0xb8410d821505e6 0x210c1ba883f033a 0x14442bf85ba8a9f))))) (q (q (q (q (w 0x1a6c3dc8b130966 0x15ae277852d0d62 0x12cc16385b50b19 0x15ac2d587d104e6) (w 0x1b4c35b85f7108a 0x15ae277852d0d62 0x164c4ef89350b19 0x1b4c2b588ab0ba6)) (q (w 0x86410b852d0d62 0x13bc2a7837503b6 0x85e41f8843107a 0xc5431a82af1469) (w 0x78c0d9852d0d6e 0xaf451287b90fa2 0x20f4277819d0346 0x20fc4218375042e))) (q (q (w 0x15ae12582178a9e 0x78c296836f1131 0x1f44277856b0f72 0x8fc1098a25107a) (w 0xdd4421854f042e 0x289210bc83f0346 0x1a6c062436f8346 0x187c310809f1176)) (q (w 0x206413988990366 0xdbc3e881e3107a 0x84c10d823f107e 0x13bc41e40c59086) (w 0x20fc3dc80c51086 0x26fc05f40c58496 0x13bc41c87e908f6 0x16a418a421b83c6)))) (q (q (q (w 0x11ec0c6884086df 0x86c01182bd03b6 0x20f427785cf108a 0x1ee44df8088831b) (w 0x63429c8219057a 0x3140ce883d06de 0x276c5894089907e 0x18fc182888b0b76)) (q (w 0x9cc3dc83f3041a 0x87c10a82bd107a 0x20fc0ce808905c2 0x173c2dd4089818a) (w 0x289405d85a90432 0x6740d182f31422 0x1bec52088068177 0x1ee40d984cb0546))) (q (q (w 0x2ec33581db03d6 0x1f440d1883d1032 0x31410b883f0112 0x9cc36740899086) (w 0x2394580822a8177 0x6361b38408818b 0xe6a0eec39103b9 0x836006812b0e12)) (q (w 0x85e12d826106d9 0x86e02181d51159 0x7d411c81c9112d 0xbfc08d82dc843f) (w 0xdb621f89fe85ff 0xdbe3c085dd0eed 0x1c0a23dc9231079 0x28ec22c454f88ce)))))) (q (q (q (q (q (w 0x11662de88df07e2 0x1922b5c34111ad 0x239c2b94065875e 0x15ce5618840875f) (w 0x1dda2d5c7491009 0x2b6442045b58d06 0x16d41b145d58c6e 0x1766330865c8b6b)) (q (w 0x1e12312c03909b9 0x39422d46278bb6 0x7ac28e463988ce 0x246228ec23915de) (w 0x25241bc4661867a 0x198e01886dc86f3 0x51e0a3834500b9 0xf2c2cd814b0289))) (q (q (w 0xf520a2c2f712da 0xf4a335c31f0642 0x1dc21d4c3d50752 0x2c72336c80702de) (w 0x12dc521467d8b3e 0xbf60d182fc8d07 0x235234ac9b30aba 0x160a34ec3310b3a)) (q (w 0x31c0ad46b18a36 0x1b262808a208d6f 0x1a7a367c5db0ed1 0x177407d469f8022) (w 0x1a7619c869c81f7 0x1c3a1dac3b516b1 0x2d5c1a8470f801a 0xec647f83b08e27)))) (q (q (q (w 0x211a2f7c9a10bdd 0x1a542ad41a98352 0x1a562ed878a8ab7 0x151a325c31b0c95) (w 0xcb434e4547801a 0x77600881dc865b 0x108234ec5dd0f4d 0x3bc53b442183ea)) (q (w 0xeb61d6839c81df 0xe0e438838307a1 0x1d5a3a4c17b0eed 0x228c163474b822e) (w 0xbdc47f8a808ea7 0x2b640b78ad08ed3 0x1c438f4787876e 0x2cc41e48b3e8f17))) (q (q (w 0x24841f047958dea 0x1e140b587228f47 0x2b041f847a780e2 0x53446c47b18dea) (w 0x1cda0a6c8a108a2 0x137c2338b310936 0x166c07a47b589c2 0x1604586857c8b37)) (q (w 0x1f26526854d11c6 0xee08581770075 0x25a3f1c1ed0579 0x20da04bc007001a) (w 0x176c06a4803935e 0x3562dd86251006 0xaa313c6270eed 0x20a4403883f070a))))) (q (q (q (q (w 0x1f2414d402b8b76 0x16d62da87768f93 0x200e2478a490925 0x205e29886c90a6d) (w 0xf4c1ba833d08dd 0xc4283446f87a2 0x2042283c8970242 0x6cc4584819965a)) (q (w 0x944358481d8356 0xe8418c838884a3 0x1aa442c43198782 0x9fc34943a19022) (w 0x2e407e845c84ff 0x91435440b98826 0x1436e40fd80e2 0xee448b845c8d27))) (q (q (w 0x5bc3b546b18826 0x211e29d8a58904f 0x1a3a029c0530f81 0x27c461898d12de) (w 0x1e0c58488d690f7 0x244c48548838eea 0x143a44bc4130c1e 0xee244dc345036a)) (q (w 0x22862098025122e 0x7d419283210a6d 0x11cc23b89c8915b 0x11de2ed86f888e7) (w 0x1be63ec84ef0fad 0x8f435a80310d25 0x78c44c46938126 0xd3c1b0833a9163)))) (q (q (q (w 0xd8645b83c6869f 0xa6e2a589f70535 0x190e29886430a6d 0x1bd20ebc1d706e1) (w 0x1444439437187be 0x20fc23d87ca90e7 0x162c40d47cb9082 0x13ec27a882b109e)) (q (w 0x1dd412b877e8b17 0x1bd42ab481b8efa 0x9c32d45578cd2 0x20ae2ed8b1a8cb7) (w 0x22e002808b0291 0x1e020a4cb450a65 0x20f2464c7850982 0xd0448c48d39666))) (q (q (w 0x235e1888aee91ab 0x2b5a0ebc1d70b61 0x7ac15e4035806a 0x7ac0ec48d9833a) (w 0x249446b82bd121a 0x2852473c5b31596 0x25240fa81490bca 0x2641c889248bcb)) (q (w 0x27442848b4102d6 0x25fc14548ed8796 0xf2423683d707ca 0x1c8425483f70dd2) (w 0x5840b587430ec2 0x85c42787fb02ce 0x210c41a849b0d1a 0x85c47683cb10d2))))))))) (q (q (q (q (q (q (q (q (w 0x4840b7800d000e 0x9f409080c902b6 0x2aa44124217814a 0x210c34683f10517) (w 0x59c421849d07ef 0x27443b0883502de 0x85e10b82f102c2 0xa8c32280e5103d)) (q (w 0x2a24064815b00ce 0x76c13487c5055e 0xb540b788430d1a 0x85c16781670e86) (w 0xfbc0d9885a904b 0x209418a823f11db 0xb3c0b788430d1a 0x85e3e2821703b6))) (q (q (w 0xfac12e83c910d1 0x210c3b08721164e 0x21940b7816102d6 0xb3e10b827d0522) (w 0x3ec0b083cb0ce5 0x1c84122822b03b6 0x175c45a88e502d6 0x210c033868d0cd2)) (q (w 0x324068816f02b6 0x85c43282cf0242 0x21fc42142178f8a 0x85e10b8782859f) (w 0xb3a412c16b0e41 0xe9c43448ef8d1a 0xe9e24e84a7106a 0x2182479c1610ec1)))) (q (q (q (w 0x5ac3c145d98bb2 0x210c1d383f691f7 0x85c58c878302de 0x5843c142178ec2) (w 0x47c4ec4217842e 0xfac38d88f2874f 0xe443288251086 0x1e0c43f88ef106a)) (q (w 0x1a240b38aa891e7 0x20d447988691086 0x224a479c78310fe 0xfc4215841d0002) (w 0x1c6c26483e507d2 0x1d84390849d0dee 0x1a14427816102d6 0x9c420e40018cd2))) (q (q (w 0xfa435783f10856 0x127438d84c907ca 0x5ac3b08721022e 0x19a4342884f02c2) (w 0x1e0c47988350002 0x23bc10b87dd0f8a 0x2cda000c87f1086 0x5843b0871b02d6)) (q (w 0x210c0008783076e 0x641a88ef10fe 0x59c390828b06e1 0x1e0c34684d502d6) (w 0x77459a4271859e 0x85c428894903bb 0x600082711026 0x1a343ee81e311d9))))) (q (q (q (q (w 0xb1a138c8611086 0x9ac3b082cd0276 0xa8c036806902c2 0x9c4121824110b6) (w 0xfdc346865f1186 0x3e442787fb1086 0x5bc3ee886103c6 0x1f1410b87830002)) (q (w 0x1d0a000c783104a 0x1952000c0011632 0xfc437a849707b6 0x19a445a83e308d6) (w 0x125424c83c280d3 0x1b6249848d06ea 0x7d454b81451449 0x4ee12a823a81f3))) (q (q (w 0x210a10bc25511cd 0x90e1eb83f50792 0x90c12a89930001 0x21a43b0800110ca) (w 0x129c07d42438f06 0x1a2c52e816f1086 0x20d2135c0010952 0x2144086811714ca)) (q (w 0x23bc13542718ffa 0x1762135c8690ec2 0x210c25386ed04e2 0x9ac11c81db02de) (w 0x23bc00080930486 0x21a43ee876105d2 0x129c57442438f06 0x82a135c8690cba)))) (q (q (q (w 0x17041eb8b370a72 0x5bc42184a70792 0x12a4374826b10ca 0x23bc434800110c2) (w 0x15140c985988417 0x17041ed83d90866 0x1ba426f86cf0b7e 0x1fec25484a70d16)) (q (w 0x64e3b088431026 0x64c135c3dd0791 0x204c3b082e91086 0x90c105852110fe) (w 0x1f743b082e90f06 0xa1a0c9c8ef10d2 0x28f2105c19d039e 0x90e0008a5d04aa))) (q (q (w 0xaf2138c4d50515 0xa1e2ae89b3033a 0x1a3437a8b1904e1 0x204c569872084e3) (w 0xf5c00083dd07d6 0x5cc03280b28517 0x8ec1b5819d039a 0x1c82032c08507a2)) (q (w 0xc040c940b391f6 0x1b240ec890d11ae 0x9442c084d10432 0x2cc1f588650b06) (w 0xf5c00088510b66 0x1c82059c2710486 0xfac145881300ca 0x21a401c886507ba)))))) (q (q (q (q (q (w 0x90c1eb80010166 0x2af41e9400184e2 0x2ce2c180658476 0x3e2000c001059d) (w 0x13420c9c16f05ee 0x16e42c641cd8aee 0x9bc20885908487 0x1ae435d81e50c36)) (q (w 0x70c2b38549056a 0xd5c0228021041e 0x2394525822f07de 0x27c34c888b0bae) (w 0x13bc25983a30cbe 0x9be4908a84841f 0x4de51a8137058d 0x1d142ee80390e81))) (q (q (w 0x1a2c2fd42718bb6 0x1cda145c4a90d86 0x1a2c094867f03fa 0x426a80fb02fa) (w 0xf4a15ac10d0e06 0x27fc1db89310a0e 0x3e424387c102ae 0x52c4ab8193152e)) (q (w 0x25244cb82f70b2a 0x95412982f71522 0x157c12787690b3e 0x3e40f582fc81f3) (w 0x64e138873881f3 0xbf41098a8f0629 0xdbc44b421385ee 0xbdc0be84bb0eea)))) (q (q (q (w 0x1dd2138c4950002 0x9c425783730cc2 0x6c298889106ea 0x252424a80010072) (w 0x7542e2859301b2 0x1da4556825f03a6 0x167c17b88ff0426 0x7fc006827c84e3)) (q (w 0x167c51282710e02 0x9c610980f905ee 0x29bc1b785d50aad 0x25422f84e50ece) (w 0x1c00a825f0b62 0x7440ea852f03f2 0x1da4512827d155a 0x262406c80f911fe))) (q (q (w 0xbdc10982711522 0xcc32442cf8072 0x200c1e8832f069a 0x27429781f905aa) (w 0xcc0a285368067 0x2c405580af0372 0x97459c817b02e6 0xb3c0cf829104ee)) (q (w 0x2a444c480f91292 0xe417b821304e2 0x111c06080da8067 0x30615c82a0815f) (w 0x97c2d884e502f9 0x1da455681d103aa 0xb6c0a580af0182 0x84c17b82710066))))) (q (q (q (q (w 0x75421f85b08067 0x1da44ff8aad03a2 0x261c05780c102de 0x2be17b816105b6) (w 0x5bc2d8850906d9 0x2ab40e881d50a5e 0x5843b48a25014a 0xe417b8a911312)) (q (w 0x9740b58b3881b7 0x2bc06d819f0522 0x2a2a057c0391312 0x27dc26240db8be2) (w 0x5400681ff01b6 0x1efc05282d5000e 0x29540c54145888a 0x1314197832b131e))) (q (q (w 0x13cc090815702aa 0x51416d8701130e 0x7240e9816f02d6 0x11143b48a25155a) (w 0x584057859f0b8a 0xbdc47f89490066 0x250a019c21301f2 0x2be48583ef0826)) (q (w 0x48641985dd1051 0x2cfc39b849d0569 0x1d020a2c57308ce 0xfba0a5c703058a) (w 0x5562ee82c50962 0x22741c185d50311 0x52c0aa87f91066 0x14e400d8001028a)))) (q (q (q (w 0x19b42ea80fc828b 0x1fac420883d0706 0x55c01181450e2e 0x6c0b0816f130e) (w 0x76c4cb859d0072 0x2ab412f823f11fe 0x1c0429782db0ed2 0x28943d480f90426)) (q (w 0x51617b80331446 0x1c9c3c084670589 0x19e4441414b8e0e 0x5409a8a51018a) (w 0x1ddc0ba81310b4e 0x1ea429c89970296 0x289402a88ff03b6 0xe401182f71446))) (q (q (w 0x14bc0a280d9141e 0x3e400d82db0e02 0x28944cb859d0f52 0x2ab412f823f05ee) (w 0x84c0198a230ed2 0x210407e8806818b 0x17543dc883d0e2e 0x4841f3861e81fb)) (q (w 0x19c01180af0456 0x40be826902b6 0x294443a40af8036 0x10544f080d90efa) (w 0x54c057816f0046 0x14bc2a8849100c6 0x3406380c303fe 0x1efc05282d5002a))))))) (q (q (q (q (q (q (w 0x8fc12f80c504d2 0x1da45128aad03b6 0x1ea451185930b3a 0x23fc01c8033132e) (w 0xce10980f905ee 0x12b2031c0e50e81 0x2b9a057c6231436 0x1e02062c73901ca)) (q (w 0x1e0209ac52f0c86 0x294407e81350bba 0x2a7429784550baa 0x6c512805510f2) (w 0x156593823f0046 0x14bc24585c50b61 0xed454e842508ea 0x2c9c47f8a25065a))) (q (q (w 0xbdc0bb826703aa 0xcc15b825d01f2 0x1c0058a450426 0x9740b88055000a) (w 0xadc0b3817702f2 0xcc07c82f70426 0x3343df40558072 0xeac197833a826b)) (q (w 0x1c042988891090e 0x1ea42e78445026a 0x5e40b888ff00aa 0xcc07c82f70426) (w 0x177414540559292 0x8fc38387810eee 0x3dc21f803a826b 0x16400284c5065e)))) (q (q (q (w 0x262415d8555153a 0x166c14b8277052a 0x23f409a826101d6 0x5dc0b380550796) (w 0x5c415b825d02f2 0x23fc07c82130066 0x17744e5403385ee 0xee01180391646)) (q (w 0x20fa02ac5dd1055 0x218a075c055157e 0x88c01d87d10bb6 0xe8201dc0eb03c6) (w 0x3e61db871f00e2 0x6c413a826d12c5 0x4d615582a9035a 0x5160de85db0f55))) (q (q (w 0x20a5c0330b75 0xcc2b2415389de 0x209c01d41558296 0x55607581e302aa) (w 0x21720dcc4ef0409 0x6cc0e4c83d0bb6 0x1ffc2ed87e883a3 0x20e20e9c039007a)) (q (w 0x180a109c8530bb6 0x71410286a70506 0x6cc58984ef055a 0x60c000813510ba) (w 0x84c2b180eb03be 0x4d60aa8039007a 0x71639185db0e2d 0x552115c2f10289))))) (q (q (q (q (w 0x13a418a425d807a 0x23840a2427185a2 0x253c54542838a82 0x1c00a800d0a36) (w 0x9c44708a0b0506 0x5ac01d822303b6 0x55401c825d0c4e 0x1a6c308801a84e3)) (q (w 0xa0e00084ef0cca 0x6a115c2f30455 0xa0c1e3428b8682 0x137406a80710516) (w 0x7240b581c501d6 0xe431382710322 0x76c12e803b02aa 0x55c1eb846e8507))) (q (q (w 0x24ac41b82d70312 0x24940c880010456 0x58401d81db04e2 0x176c0b38b310326) (w 0x9740aa80390c4e 0x18d444581348517 0x401286790cea 0xec18889d1106e)) (q (w 0x76c0c980e503a6 0xe431381671662 0x4d62ed825d02aa 0x4d609a828b0505) (w 0x43415586810901 0xc5416b861d055e 0x8ac49588290826 0x9c449281910002)))) (q (q (q (w 0x64c07281610076 0x97401c862702ce 0x64609a81db02aa 0x143c23f806712a9) (w 0x232c4458685045a 0x29fa138c6310c66 0x9d416b89630032 0xaac15682b304d2)) (q (w 0x4209847b04e2 0x72449588290502 0x96c0e889d1028a 0x64411f831104c2) (w 0x58410981d30076 0x189c0b3819301ca 0x78c0aa825d0072 0x64609a81db01d6))) (q (q (w 0x20a406a88d50001 0xc444e881c91256 0x4d40c884dd0506 0x58401d81db01ca) (w 0xe431381670326 0xab201dc25d02aa 0xec00d40d5943e 0x15602a883e8077)) (q (w 0x164428784530035 0x1a6c30f809f09de 0x226431088bb055a 0x59c0c941358366) (w 0x646072862702ab 0x9a40e481350001 0xec02a8039047e 0x19c1e98a5083a3)))))) (q (q (q (q (q (w 0x9c62818a5a84bb 0x16ea0e8c03d03a1 0xa2e0e882838aca 0x28943df800d1539) (w 0x9ea14ac0b701c6 0x744111829501c6 0xcc13d41d18516 0xa2e0e883150522)) (q (w 0x15fc29c81530a51 0xa9c31889750b5a 0x1542dd81c90366 0x74418a82af0aea) (w 0x54e145803b04d2 0xa4c0e8c2f704f5 0xa2e01e81530aca 0x189a14ac8750ef9))) (q (q (w 0x1f7a14bc28b0072 0x16ea150c7d10bb6 0x17820e8c29303a2 0x334163890f01aa) (w 0xb8413482790542 0x9e61308924819b 0x7240d980cd0456 0x1540e882970072)) (q (w 0x33601d81530516 0x222c5898511158d 0x413982c70c7e 0xb8402a803b0622) (w 0x72413c822b0542 0xa8407288bc82a7 0x33400087010036 0x6cc0b381930346)))) (q (q (q (w 0x72444c86211176 0xae418a823f0446 0x2a8a0e8c03b02a6 0x54c28d814504b6) (w 0x13a4150428b83a2 0x74c15786c9017e 0x51412d83150afe 0xa2c0e4800104f2)) (q (w 0x1542b1815303a2 0x176c3ab41538426 0x54c31341d18ec6 0x24743f04153807a) (w 0x54a13cc31f0642 0x104c23f41538072 0xa5e509896c8517 0xaa63ed85dd0fa1))) (q (q (w 0xad63af85dd0ead 0x16ec0b78153099d 0x162400042b782a6 0x2a0c2ee81bc8577) (w 0x4d61398134858b 0xb3e41e85dd10b1 0xb4640385dd1021 0xb561b781610569)) (q (w 0xaa416bc135059d 0x54c000823f0076 0xd3611180cd052e 0x5bc3b581350ef9) (w 0xa5c000823f0076 0x336111834d019a 0xec3be8b010269 0x5ec0b7829782a6))))) (q (q (q (q (w 0xcc000816f0ed6 0x4142338088869b 0x230c16382cd0272 0x2c2c319862d0c12) (w 0xad400080e504e6 0x6c1b7813982c2 0xb140c980330552 0xafc15c82c1069a)) (q (w 0xec0668315055e 0x2066c0eb02a6 0x5bc3bf876b052e 0x1faa075c0cd05ee) (w 0x115a14bc7f90bba 0x14b429482410562 0xb3c2778135017e 0x1e9442587f70e3e))) (q (q (w 0x6fc02a81530076 0x177443582d6817f 0x54c01d8223017e 0x59c1b740bf80aa) (w 0x2fc0c98153026b 0x9cc163863f12ea 0x407582a9058a 0xb842d981530076)) (q (w 0x33417b8303060a 0x2fe0b5836e8077 0xea066c03b02a6 0xee15b80cd02f6) (w 0x69c0d081a50211 0x184415d845c819b 0x33425785cc81d7 0x101a066c5030a02)))) (q (q (q (w 0x105427585b106d2 0x172c2e385370642 0xa540fd81db0aa2 0x88c5948305061e) (w 0x9cc01d894901b2 0x133c019876b0002 0x5bc0bd8a51007a 0x1df4354866c8213)) (q (w 0xc54275823f07ae 0x6c2e885a90b4e 0x294426a803d099e 0xc520a9c16f02f6) (w 0x171455c85b1127e 0x12bc27280f10aa6 0x88c0848153097e 0xf4267803b1292))) (q (q (w 0x18ca084c17b02de 0x6cc15687750892 0x275c1ba88bf0efa 0x9cc084839503ba) (w 0x6c06c89490002 0xec0ba82231652 0xf426780330ed6 0xbc418a410982de)) (q (w 0x90624a887a82a7 0xb12084c1790211 0xd0407542958572 0xf440e4801b09ba) (w 0xb6c3ce81570a5e 0x1a6c15682730542 0xe401d88bb11be 0x3ae14f80010212)))))))) (q (q (q (q (q (q (w 0xade41b85db1051 0xdd419e801b1232 0x1af41e883d31256 0x8b403380710c4a) (w 0x189c0b080eb0c42 0x401d80390212 0x1fac2ed880081d7 0xaee12d89f2845b)) (q (w 0x42418581610c4d 0x21140c48836859b 0x2e408081468313 0x61413a826d018a) (w 0x22ec46f82ad0556 0x64c000801b0426 0x1bcc30686ef1052 0x24ac0c485db0b86))) (q (q (w 0x59c35681c50326 0x6c2c9862702d6 0x7440d983d70002 0x59c31340b98212) (w 0xbd40c880b8828f 0x6fc0e981c9059a 0xa7c2e4814515ee 0x6c084803905c2)) (q (w 0xafc15c81448173 0x8fc2bc80ea8427 0x42401c8265038a 0x7ec4c380f081d7) (w 0x168431380eb1102 0x644130814504e2 0x140c1168223062a 0x7240d989490036)))) (q (q (q (w 0xec2d282bb0426 0x2e2075c1090072 0x9844ca85830a72 0xaec075829f028a) (w 0xe401d81090b4a 0x3ae471857c8173 0x252420d85a506f2 0x2e601d80b90a9a)) (q (w 0x15341bc85ef01d5 0x1e5c13480c081d7 0x69c19d81910886 0x8fc1b381db0456) (w 0x15f444681fb028a 0x6cc11189950afe 0x3ac00d85b10392 0x8b405c82131292))) (q (q (w 0x30601d81090072 0x1b7c33984db1051 0x18cc0868117116a 0x74413982ad1222) (w 0x51411583010542 0x3c621b82e108be 0xd3c49584db0189 0x22d422d83410c4a)) (q (w 0x117c116803b0cee 0x42400d819301ca 0x79402d81c484c3 0x2454352816b08fe) (w 0x81444d86270c1a 0x16142c386790ce2 0x176c2e1882915ce 0x6c072892b0312))))) (q (q (q (q (w 0x413a818503a2 0x16c356862680b7 0x18cc35086f1055a 0x6fc16682f504c2) (w 0x74c21b80f1033e 0x21bc18a833b05c2 0x158c1eb857906ce 0x422f81c90366)) (q (w 0x11d40c980e50a72 0x252407580c10a02 0x6c11685b10076 0x42401c80b90426) (w 0x104c38c802480b7 0x5844958375056e 0x1894313834f145a 0x26a411f81c50136))) (q (q (w 0x64c072805b0b06 0x3ac060850108ea 0x117c4a4801b0002 0x724116803b0b62) (w 0x42401c80b90426 0x26e084862680b7 0x189419e88db056d 0x297c286810d022e)) (q (w 0x18c4170888b1222 0x9cc2bb82ad062a 0xec11182a103f6 0x13fc28881090366) (w 0xadc49584828173 0xb6c4c38915021a 0x1e5c11482690c3e 0x223429881db06ea)))) (q (q (q (w 0x8ac0a9823f0aee 0x26c0b081d10172 0x2524000801b0322 0x16c28c851b028a) (w 0xec10981c90366 0xc5202dc1090072 0x16c12d803b009a 0x16c15d85ad1292)) (q (w 0xafc14a404d8076 0x177407c881080b7 0x8fc12c85d501fa 0x6c02681090446) (w 0x177456184da8137 0x22d40b585d501fa 0xb0451a863306de 0x77404d8315055e))) (q (q (w 0x88c16789490366 0x69401982a90036 0x154c2e984950002 0x4242dd83050076) (w 0xee416a409b809a 0x104c34786d70d0a 0x424a809b0242 0x28fc2a985930ba6)) (q (w 0xaa400d803b060a 0x13408485bb0066 0x25242e281fa8137 0x1254450845f0b62) (w 0x1acc30e40b98002 0x21ec3168671055a 0x413984130172 0x64c08b81d501ca)))))) (q (q (q (q (q (w 0x5ac0b382b504ce 0x6c01d822302c2 0x16c2dd80330552 0xdbc084804d0136) (w 0x244205cc109009a 0x13240c980e50c3a 0x19041b7868502ce 0x6c1398413131a)) (q (w 0xc1c15a811705c2 0x26c02d80b9062a 0x4842dd80330552 0x26e000804d0212) (w 0x2e6084804d06dd 0x18e442681dd1031 0x26c01d82230bba 0xab431986771292))) (q (q (w 0x2e40b3819301ca 0xaa400082730036 0xb3c0d985bb0066 0x3f2060c109009a) (w 0x5ac060883b03ba 0xec11189490172 0x1342dd80330036 0xb1201dc09b0212)) (q (w 0x1564143404d81c6 0x16a42e78a91016e 0x26e01c803b0046 0x8c1258afb0579) (w 0x4e400d40b78076 0x59c0c98ab1055e 0xe41b7803b0046 0xe415480b703b6)))) (q (q (q (w 0xec0118afb009a 0x13601c814b0072 0xec011809b1561 0x2bec0718a6a8137) (w 0x26c01d80230072 0x762026c04d02de 0x23fc01d80230626 0x240b786488137)) (q (w 0x2bec162800f0026 0xe401d802311fe 0x50405e805c8013 0x1ac43068101068a) (w 0x1df415986871142 0x1d943938acf0e8e 0x9fc24087790eda 0x1dac2098273117e))) (q (q (w 0xcc06c80010eea 0x5e40b781750036 0x3e2e8849509aa 0x1314197843f05dd) (w 0x8c57d836f02c2 0x173c2a885d10076 0x167c0078039009a 0x2604d80090502)) (q (w 0xacc20b810315a9 0xd4585845d08b6 0x1b0c30086350cde 0x210438b856f0d9a) (w 0x39441c879b0fd2 0x136c4758638801f 0x3c2ee80b79586 0x1c5a007c01b0326))))) (q (q (q (w 0x64a05cca1d0bba 0x4d42ee801b016e 0x27e41188964816f 0x1af205ec33d1032) (w 0x18dc060c9f90462 0x177405e80b707ae 0x6c01d802304a6 0x30456c40b79292)) (q (w 0x8c443840bd87ae 0xe32060c9f90722 0x1142c8842d082e 0xab41f083c10a0a) (w 0x18d4333809f006a 0x19e433a86710c02 0x14442d8845f08b6 0x59c0c9800f01ca))) (q (q (w 0x304168834106de 0x1e6c3f48841017a 0x252416780b9016e 0x6c01982a904e6) (w 0x125425d88e9056a 0x173c2e882970a72 0x16cc140859f12b6 0x94c11f88ff0a42)) (w 0xec01183150002 0x2402680390136 0x1f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,15089733908562725388294),(4,1139530565110038657),(7,1139514071965859969),(9,1026919682631073939),(11,107212048482320),(13,86),(14,1523798),(17,1425454),(18,12618090910408166268950),(21,623994323983093688972834766890),(25,2072763),(26,82209907568657337927475207),(27,12987070839973862924367),(28,2072817),(29,1056815),(30,1974497),(33,1139543212648169648),(38,139103925928065),(41,995415378242396303),(42,128657893892202),(44,1053962721006289067),(45,1080987068287778945),(46,16616688715103144019930474951534026758),(49,1080947480969535511),(50,8597119600882410184846),(52,1010197761372883686390122430489),(54,542281211494700017224017109006),(59,788216806007513231),(60,113809252556943),(61,542278793643060787966204633110),(62,15385147569556775780426),(63,1085466478122352785),(67,842269899086880907),(68,128657894252640),(69,113812004266123),(75,927828394523099279),(78,10604445847),(79,3416435),(82,14161445043),(83,1085495068646301872),(87,871575679870109450539054669912),(89,8892267506061763010702),(93,576523978181787674),(95,131956428906625),(98,103371422700264104410153047),(99,103366643605651),(102,1080989819751587969),(103,120960977551507),(106,11437697482706425004047),(107,76171182131329593450250374),(108,10604445719),(109,319901816781853159335537000129040227582086),(110,4422090234580950779851825938088083),(119,788217356300263559),(122,1026919683100868776),(125,1585329197751697425),(126,72543814246059962775896151),(131,11142315338119445266446),(142,27808651491857247890653213),(144,1080987070502019162),(147,581900130816564151434016440476),(150,132506990354608),(153,981886983952629915),(155,6369444191570174390306302847287346),(157,132502896558222),(158,1098997069824589993),(161,1085463728873529489),(163,138553498738817),(164,9298240006267967348906),(166,986395533462945950),(170,123155973677080),(191,80273610948643),(195,203417369329699),(197,873792345753075846),(198,8855446081008154804368),(199,124804368777350),(201,123155503915032),(202,14905419600110310195234),(203,67707889381477186628796509),(204,932332544376094855),(205,7158151948349799022735),(212,8412526041763293757582),(215,12617973809),(219,16175079610),(220,891425031389584906180752637990),(221,11275657350),(222,1008905284121591904),(227,16174686254),(228,138553498542182),(229,833262699832230047),(230,1085497817961980074),(235,9002983986654507769990),(236,1026922431678636204),(238,71032804635591001771557038),(242,14351864145614343323654),(244,247605539200129040543652315146),(251,1058470171944280203),(254,12765664863547799822362),(255,1053937981860438154),(256,1053944578930204810),(257,1053944579064422538),(260,1843223),(261,8634125667475641458857),(262,8634062628076712738963),(263,11693395901397533929811390012770551132068507861026),(264,12765583798203610259485),(267,1085496165607530621),(269,1139543212648169641),(270,936862535235395729),(271,1058448728514699406),(275,3288653839),(277,9298167923382544564353),(278,138553499082881),(288,1032518461565267796313330114586),(289,111830250518345513156714546),(292,132506722099345),(296,132505111224489),(299,111829881547431942942285874),(302,7674737334260475486223),(305,1139543212648267957),(309,563012082338488349),(311,4722848418062922276934),(316,132506252238926),(317,12483723443),(318,12081062034),(321,16913399937),(322,810742502202146832),(325,12765664863547799822410),(327,1072091135083769661873400815641),(331,131956429316225),(332,34156102444244244965580829),(333,76473450479738995382894798),(336,1135030263882981434),(337,576517380306714638),(340,1080987068354535482),(346,1080987066341269532),(350,96768768688296),(354,8855446060664706367617),(356,70730314890235468211355842),(359,131956428775526),(360,1080987069696712782),(371,960671695881713977011655163933),(380,1058470171206344843),(381,990912328639144093),(382,139100771688618),(383,1139513521471742109),(388,38689869442725882091987023),(390,2744631),(396,55497419007054343473973257905663180870),(403,12617949360),(406,139102919499964),(415,98967590600806),(417,12322888955985366491143),(419,4722884455657577725994),(420,827042477460455760500823244872),(421,8892389103801726271646),(424,936862535504167106),(425,1080992564033593453),(426,123314123386405015691821122),(430,38689574294820702671994959),(431,68916852324294334302339214),(432,1932087675817869326),(433,70375254491216),(434,7342632900436203716742),(439,131956429013121),(440,576514084523597841),(443,10671546507),(445,3187019),(447,2028466290842674116885172300431366),(450,9298240005718076661856),(451,12175328513094859710491),(452,454634856505781752285016908601761049657410),(459,581900130890490747562029564038),(460,981897982156300426),(461,8634062630277010899082),(462,1053962173263995018),(466,1504253408134668358),(467,120409074057373),(468,113813212414094),(470,1067481769178652810),(471,576522881690370096),(472,9335115465721481019580),(474,15906595021),(480,1504246261309063238),(481,1504246261309063182),(482,316947410253449496662817054742),(483,1504245711217672206),(484,68725986951197),(485,139100771664026),(496,100949475365900790123339790),(497,12987084341976249262157),(502,44131105699797614385815567),(503,576487143736950822),(504,70375254491224),(505,4722848401019082522671),(508,4722830402015615115286),(509,11621863147636018077725),(510,626470506366924344423232323729),(511,70730278001253119577145547),(513,465522895143708307142464802077541291606022),(518,2028466291749516060052333485178886),(522,1026944424662892738),(524,117269494288329120636485649),(525,1085496717980950733),(527,896344759624742125226357907535),(528,76170997623352613364146330),(529,119860996235410),(530,14228807826),(531,14631461010),(532,1080927140004585571),(534,112443752373284640605503538),(535,1085491220020134095),(540,8634062628074497917066),(542,66499000698567076326113426),(544,116009685147786),(551,130307833077937),(552,14698438810),(554,113813010628742),(556,66194370797589734380724246),(558,1540278906820018198),(569,8670996659068152176834),(570,1026940025743884441),(571,563013732344275036),(572,1058448728716075162),(573,1053965465825337440),(575,1558296054712647754),(577,1558296054712582170),(578,1558295504352788506),(592,123315045737123898500644930),(593,122408351372412926619615298),(596,3383424),(597,1080977170870575185),(598,1585337444088905816),(600,79167991635984),(601,576519582752784426),(604,8412701696994047139994),(608,563012083009781840),(609,932341891634348167),(613,38689869460746877604061231),(614,1585329197751697487),(616,128104917229738),(617,563012083009585200),(620,114852675792881974466011165),(622,1135030265225158734),(623,1585337444088905808),(624,1585337444088873040),(625,10201784459),(632,194620672491619),(643,4766859013517517274544288597885006),(644,986403780672577695),(645,22951780374),(651,1621357445551554600),(654,8412557567510642491534),(655,7158178969948368552070),(657,63145347830456800377835441619514777626),(670,13355924648406880313355),(672,102816485294234),(675,1058448727440834699),(679,5608458770086332391440),(685,1080994218401956027),(688,1135039063399170220),(693,103367400792108542871592982),(694,131948911910951),(697,1080987066072694873),(709,24832065637),(711,76171218808635065097347241),(714,1058449279075868826),(721,138554908508340),(725,846816880928945627130434871318),(727,986375739837407374),(730,9298167939323516682320),(734,3440768),(740,16443482301),(746,1080987069696835665),(747,3539072),(751,1053943479552794762),(753,13355929156955920621615),(754,1135039063264813231),(755,1950091627960090666),(756,14942159955973048975366),(757,14315123789751604543522),(758,15089887040847405711394),(759,129207784661197),(760,1058466323049865370),(761,8633918497494601515146),(762,70730204160226477888061574),(763,3547451),(764,170435509944342),(766,3481873),(767,3514641),(769,14499591230488700059682),(770,76170591763467142023053466),(771,8633913992245169733770),(772,3514649),(773,3514653),(775,4722884447410435317786),(777,14499591248083033849922),(778,932341341542989959),(779,576524531696156754),(780,990912325216264334),(782,123151745146919),(785,1585329197751664657),(787,138553498779777),(788,14942313105852063088706),(789,4243021385369251004438),(791,13355960682153647882282),(794,3547447),(796,1540284404713701401),(797,576523978249035802),(802,70372502683670),(803,80273610948709),(804,86871217619078),(805,2332724718724998253256490438705158),(806,80273610948710),(807,8264789916150080593935),(808,1080944184179867760),(809,702641815480746012),(811,1053922586415644778),(813,114363102060679),(814,14020088508102268911676),(815,3408000),(817,70730204160208885702017159),(819,3481935),(820,3506304),(821,13893132430),(825,9298167934925336166493),(827,3514711),(830,139104328958133),(833,139102919450829),(834,3514715),(836,68725987041368),(840,119861331779730),(841,8634058125026035843231),(842,68725987016733),(844,3473536),(845,3449191),(846,62128917250127),(847,96768768565387),(853,13318999609771288756258),(854,990912328639144095),(855,4722848400468722704410),(857,1540284404713799705),(858,96218677100678),(859,6936818032266620067982),(862,1058466322915647630),(863,132502963200081),(864,8670956106328527200413),(866,765698807601881127),(867,12322861933837510909966),(868,130304208887976),(869,8296332496021207130562548075782162),(871,1585335794821431325),(872,936862535503962271),(873,3449203),(878,8634058125027579117706),(880,11585118278274758623261),(881,120410617782426),(882,132506990534857),(883,4722848418613416312911),(885,123157987418270),(890,70375254458448),(892,1053944575104409658),(893,4722884455657577693222),(894,1585351189863473249),(895,130306826453197),(900,1053958323832209555),(901,936862535235526815),(903,8634062628076712550547),(904,4612194984014454849553),(905,114363102478536),(909,576514084724932637),(917,684627416971264024),(918,70730204160225930347012234),(922,576517380373864462),(932,10604388448),(933,8264843959346414444571),(937,1508738864477782058),(940,810742502202245148),(948,1139513522142937256),(963,648580475191435343),(964,1666400589322141749),(965,8855085735304879267855),(966,837749804301860922),(968,9298244509318241714379),(969,927821796849270862),(970,9297861658262958252112),(972,981864992377716826),(975,102816082509963),(976,9335151511563212128460),(977,38689795655747387625971726),(979,1134975281120272399),(981,1135006073687965820),(982,1914089222441812010),(983,15637733510),(984,76169927396920721639481432),(985,103366643761299),(986,871585958027008468822969213008),(987,96218677100583),(989,8892262999713289330822),(990,1058466873409659027),(991,16443138194),(993,13577871061738244931632),(995,1950085030084952078),(996,626470506330030860124707995828),(997,896344759624742161511382515786),(999,837753100084912186),(1001,1058466322915647623),(1009,1058442681200779432),(1015,11811659833),(1025,120410080493714),(1030,113254932537383),(1035,1058470170803470504),(1036,1080977167783485511),(1037,111834272372451282634072114),(1038,93468018663463),(1043,15101018170),(1059,13577366650333239771216),(1066,8892357580805304344770),(1078,100949475365906288218857546),(1081,1612416773058781282),(1083,132502963200105),(1084,6420237140058287759494),(1086,13577312604388730871887),(1090,1080943082252017745),(1091,1080950781651984465),(1092,19084608424911073897227272737965378333444705984738815713230877),(1093,3481959),(1094,15839617194),(1095,12766061192959392145434),(1096,15839617219),(1097,262473514573395310948597170186),(1098,12618036865013211848726),(1100,1360143715536330794),(1101,1612345298024849415),(1102,8855419025868775497821),(1103,837755300987322429),(1105,2744635),(1106,7505387898412236316570225952514146),(1107,15975362285431414972430),(1108,1062978716488294539),(1109,139104596893867),(1110,129205704024239),(1111,80273610948694),(1112,11142315362309506465839),(1113,71032693923594764448817310),(1114,3514721),(1115,3514703),(1116,936862535503962257),(1117,3449143),(1119,981871590654828571),(1120,15839617226),(1122,1134987379708313724),(1123,1008886590141939808),(1124,9298239963928783028304),(1125,3481903),(1126,1085496717980688557),(1127,117570471080877648846643206),(1128,8264857495984155508782),(1129,1008889886260535383),(1131,1026924631440089256),(1132,102816149790893),(1134,16980418780),(1135,3449175),(1136,102815948423322),(1138,3547439),(1140,9335079443522806939842),(1144,932341340804694166),(1146,1026919682631098536),(1147,932341891634380959),(1148,98967590600790),(1151,16980418748),(1152,1932092074401251350),(1153,986391133402873998),(1154,932356186829086879),(1155,87421510336535),(1156,1139543212648317098),(1158,132503769120943),(1160,2213875028713502097430),(1167,1053929181941653603),(1170,1135039612953428137),(1171,132505715417264),(1173,1135030266030686301),(1174,873796744135131270),(1175,932341340804096075),(1176,1080987070167130256),(1177,106665178685613),(1181,1612345298024710191),(1187,1058466322915647686),(1188,227),(1190,9298244509318241452204),(1192,102816753819802),(1193,8264907041628645752883),(1195,129207784136843),(1202,1058466322848465038),(1205,1058448728581857422),(1208,1139544862318485724),(1209,990912328639144083),(1210,3481963),(1214,563003285842837578),(1217,96218677321870),(1220,139104597409979),(1222,1414193508939948058),(1224,3416427),(1228,13356005721448725102666),(1229,16443400338),(1231,269902967976462551764787347462),(1236,132506722107537),(1237,129207784521837),(1238,932332544376094859),(1240,132503299317935),(1242,7637740263871517638790),(1245,14564253830),(1249,1237137),(1250,113812541137055),(1255,594278926414552331282430550159),(1256,986391685037899935),(1257,9298240006267967611082),(1260,102816283861146),(1262,76171182131347190535807180),(1263,128657693171867),(1264,68917073743777711762563266),(1265,100949106403997718168084494),(1266,1008923428546789520),(1268,113813011087375),(1276,1058470171944542378),(1278,130305953980587),(1281,1630361895557636173),(1285,102815746965650),(1287,120960977633482),(1291,129205167038618),(1298,103366643843242),(1299,1612416766616059942),(1300,76171182131347188388020378),(1301,9298240006267967594703),(1304,76170370064718250629636177),(1305,35063091929836598136889370),(1306,1396179110363332646),(1308,1044958823440687288),(1315,986404327542382734),(1317,13208386729564038815782),(1318,129207784546474),(1319,711647911263723535),(1320,927828394320977935),(1321,12322888959833724805134),(1329,1026919682966675598),(1330,71032804604059206437519502),(1331,8412526042313250930856),(1333,98967590600862),(1334,842260551761551502),(1336,102816753819818),(1337,121510666330258),(1338,1139539913509036205),(1340,842269349196808334),(1341,4612203985716957077578),(1342,1135026963334570077),(1345,1080962878159519856),(1352,9335151511563211866284),(1353,68915671597550781978534031),(1354,71032730812578761746538634),(1355,1058470170803527855),(1359,139104060137653),(1360,1896078671618916402),(1362,927825092632322126),(1363,1053965468308422745),(1365,134155989614761),(1368,139100570378413),(1369,96768768655499),(1370,132503232192670),(1371,8892344068353730928655),(1372,12416549022),(1373,8634058125027780444298),(1377,1080947480969617497),(1378,8744810635517526139046),(1380,284758551601710761349782781978),(1383,10603986960),(1384,86869002559567),(1385,936862535235526801),(1389,113811198722191),(1390,936862533691826311),(1391,1058466322848489614),(1392,4868360204402791544166196729479310),(1393,9298240006267967209642),(1397,109412029908202684592807978),(1399,8412566580757278351528),(1400,1062978719843836079),(1401,1026919682966642856),(1402,102816686661805),(1405,12617900201),(1407,15772237994),(1408,1080950781651591215),(1409,120410617364555),(1410,13651644543727077056562),(1411,66195846802871445708161179),(1412,113260301574215),(1413,1396179110363332630),(1415,1053941280395296874),(1416,846779546028318867),(1417,13208386729564038815791),(1421,128651182866538),(1422,1139544862251368629),(1423,130875075122086897862885390),(1425,8855491099955487432747),(1426,990912328638873675),(1427,1080963428250927248),(1429,981883686357368922),(1432,1134990677303369817),(1434,71032730817082911062605962),(1438,8855139796093801996316),(1439,702645111263797276),(1443,8855446057364291846193),(1444,247610677356250354299502420008),(1445,16107970672),(1446,1414224295265525810),(1447,1414234198319259698),(1449,100949475365906288218857486),(1451,13960339651),(1453,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d425784250879 0xb143b4801302de 0x2bec004832d001e 0x23fc01d80230072) (w 0x2a41d580608013 0x22a429a85d3029e 0x7b42a982390442 0x8c02680090496)) (q (w 0xeac46040098076 0x2302007c0090b96 0x294a022c0090b96 0xb3c00d82730ea6) (w 0xe4415485d505a2 0x2417b82e1095e 0x27406e404d8072 0x62c1b78179097a))) (q (q (w 0x14c04980910266 0xe4000827b009a 0xc0c1838067008a 0x172c44888a905ee) (w 0x76c01d80230012 0x139c0328a38809b 0x24187803b0046 0xaa408e82b480a7)) (q (w 0xdd41cc80530242 0x125417b830705c2 0x8c00485cb1152 0xe40ed800f0076) (w 0xb1c45183c0801f 0xb3c00d82730682 0x415485d505a2 0xdd400784af0722)))) (q (q (q (w 0xbdc1708039008a 0x3e02681db0012 0x11600485cb1119 0x5ec0b5803906dd) (w 0x4fa007c045001e 0xf5c45f80a101fe 0x2d427588b300ba 0x130c56d847306ca)) (q (w 0xab43b882b1036a 0x1d9439383e11616 0x3643b787790eda 0x5bc567877d0f02) (w 0x6fc18384d502f2 0x199c2fe81d90072 0x18f445d860b0c7e 0x8dc0ed82c70c82))) (q (q (w 0x299c000827305c2 0x8c182800f11ba 0x19c00483030076 0x294c16840458036) (w 0xb3c1b780930baa 0xb1c31f8667008a 0xe4170823703b6 0x6c004803b0046)) (q (w 0x116000827300ce 0xb44156830d0785 0x5f438580e50baa 0x11d44dd818d0326) (w 0xdd419085b1082a 0x223452685370b8e 0x6ac0148233039e 0xe41838273008a))))) (q (q (q (q (w 0x23740ec830314ce 0x8c0048305001e 0x400d89490076 0x209c154400f80ce) (w 0xe417b800f0053 0x5bc3a3400f8012 0xe4183800f056a 0x5ec05f400f8012)) (q (w 0x1360aa836e808b 0x14e00d80e50412 0x76c029862b104d 0x3c11d81ab0472) (w 0x402282f705c2 0xe4004803b0046 0xb84029862b0552 0x76c11d81ab05ee))) (q (q (w 0x4022800f0472 0xec01180390012 0x22007c0090622 0x45c56440458622) (w 0x2cac19f81db0826 0xe406682bd0036 0x3c58783070eb2 0x24181830514ce)) (q (w 0x9cc01d80230002 0x2442030c0450002 0x2b141da81ab117e 0xec01187a10b9a) (w 0x2417b830705c2 0x41398045001e 0x22fc519877480cb 0x26e004830705c2)))) (q (q (q (w 0x53450789e107fd 0x16742d384eb0136 0x14c00d80650b26 0xbdc10580011472) (w 0x68401c800f0012 0x114030816f057e 0xb42029c03b0046 0x80429688f70702)) (q (w 0x1b6c0f2803f03ce 0x2c2c0c082b1085a 0x226c20b80e51222 0xc6c1b7804d0036) (w 0x25d445d86d30b22 0x263431f863d1116 0x11417b82e10b66 0x8c16784ef04e6))) (q (q (w 0xc1400080550076 0x3c00480530072 0x7842f386d8807f 0x79436d85eb085a) (w 0xb842d98181036a 0xb3c2778273037e 0xc14162800100aa 0x43c089800f0606)) (q (w 0xc1c01c82b5007e 0x792030c0530012 0x78435185eb1136 0xab431586350306) (w 0x9cc0df82e100c2 0x402a82cf09de 0x3940878113001e 0xc1c15a803f009a)))))) (q (q (q (q (q (w 0xc140298039058a 0x1fa2030c0090606 0x4f2032c7f70bba 0x229408288e908be) (w 0x18b44ba8609013e 0xa3458586310c66 0x16c27d80610512 0x15416784ef052e)) (q (w 0x43400781a10002 0x39403281170242 0xc1c15a803f009a 0xc140298039058a) (w 0x294a01fc0090606 0x23dc03388090baa 0xac40ed823500c2 0xab458582c70356))) (q (q (w 0x1b5431a85f70cce 0x413982e10db2 0x8c1b7816b059e 0x13407280650076) (w 0x11400480530072 0x16342c9803e808b 0xb3c2778273008a 0x14c01c800100aa)) (q (w 0xa2007c01b001e 0x2417b800f0072 0x240bc81468013 0x8c12a8282801f) (w 0xa0a014c0090076 0x249c2d8403f8012 0x27941d985a3080a 0x72c2c1857f033e)))) (q (q (q (w 0x5ac47b84d1057a 0xa401f803d0c4e 0xa6004803b0046 0xa4004858f0455) (w 0xf401d802304aa 0x13742058894808b 0x55c0ac809301a6 0x190411d86770336)) (q (w 0x26c414e82c70356 0xa8418582730c56 0x72400d80e5008a 0x76c17082150002) (w 0xec01182550052 0x243138161045a 0xfc01e800f0326 0xae4364812c8013))) (q (q (w 0x243412a802915f6 0xec011803f0012 0x18d4007c5d70013 0x56a01dc2ad0053) (w 0x241d7403d8102 0x1161f68792807f 0x13625880711019 0x1f0a029c78b1021)) (q (w 0x167c3bb85cf0956 0x243c0817b0606 0x12a4361826b0f4e 0x1dc43c0817b0eee) (w 0x5ac00481730e8e 0x1a5202ac23f04ca 0x5843a88815154a 0x16e52881670072))))) (q (q (q (q (w 0x1c0c34a84670035 0x16c03887a70e0a 0x29440b3803902c2 0x16c327880680b7) (w 0x88c5938a5102de 0x24270405580aa 0x18600484ac80b7 0x1702032c0090ae1)) (q (w 0x2426f409b8012 0x2de00485be8153 0x191205cc00907e1 0x2425440bd8012) (w 0x30600485bc817f 0x19a2066c0090cbd 0x2434c40d38012 0x38e00486e681bb))) (q (q (w 0x1bd2075c0090611 0x2437d40f18012 0x3fe004861681f3 0x148a080c00906c5) (w 0x241f941058012 0x476004871a8213 0xfba090c009068d 0x2439a41338012)) (q (w 0x4e600484ca826b 0x222209ec0090c75 0x2426c413f8012 0x1ee004807a8283) (w 0xf8a0a2c0090545 0x2430741478012 0x2ee00480ba8297 0xfe20a6c0090789)))) (q (q (q (w 0x24259414f8012 0x556004835c82a7 0x1ed20abc00908b1 0x243ca41858012) (w 0x63600487b08313 0x1aba0c8c0090f45 0x242da41938012 0x1a600480688337)) (q (w 0xdc2036c00900d9 0x2410741c58012 0x72e004826e8393 0x1ba2004c009015d) (w 0x41416540af817e 0x41608b849f05d2 0x2f20e7c3fb0dc1 0x13bc3d641d184e6))) (q (q (w 0x221c03241d381ba 0x178a0eac7810eee 0x79e3be877f123e 0x7b63ec8b130fad) (w 0x1f6c3e8869d0f99 0x64e139819283f7 0x54a102c1170295 0x12dc507420983b6)) (q (w 0x302105c335071e 0x402012c02511be 0x16dc080420f8936 0x8863a588288427) (w 0x3fa114c3d701e1 0x9ea115c40f086a 0x1274102422d8526 0x1c9439c87370e5e))))))) (q (q (q (q (q (q (w 0x4de13981368463 0x7ea119c1250f3d 0x201a0fdc7d10f9e 0x153c38b4259954a) (w 0x22d403080c484b7 0x240406940c58cee 0x99e24f81fc84c3 0xcfa057c0af0cb9)) (q (w 0x69c41d8467029e 0x9ae39d81a50342 0x74a137c16f0ef5 0x14ec4cc82ed1692) (w 0x13bc0668991015e 0x13fc114857c84e3 0x1f52114c83b0a02 0x2f41348273074e))) (q (q (w 0xce419b826f098e 0x1cec0728001055e 0x140c27f85b10582 0x334277807c817b) (w 0x8a41c8884d1092 0x20ec13584671016 0x69c00087ab067e 0xdd439d81a50342)) (q (w 0x1f40b78a6a80fb 0x1cec07280bd141e 0x13fc2d883390582 0x6940d081a70a06) (w 0x2f61ba83c080fb 0x213407d816b0509 0x1a2c1eb877b16b6 0x6840d380bf0202)))) (q (q (q (w 0x1254137883b034a 0x14ec0e9422991ba 0x277453d882c84d7 0x205c1ba886d1016) (w 0x9bc41d833709fa 0x8a406e86670f56 0x21340d281a1034e 0x117c03e882c84eb)) (q (w 0x9bc41d80f1041e 0x69447c82290f56 0x202a03ec1a1034e 0x26641ba83dd0e26) (w 0x213413a884909de 0x1eac137883b0666 0x3344c888f9067e 0x6940d081a70452))) (q (q (w 0x1f41eb8b5b07ae 0x102c592407d8002 0x6961ba897c8343 0x6c19e840b04c1) (w 0x5e404e41a781be 0x1dfc3628a4a8453 0x15ec26185df0efa 0x1a6c16085b10a22)) (q (w 0x11d401680050182 0x25944cd8323013a 0x196c21283310812 0xbc01383a90452) (w 0x9be03e80cb01ee 0x17cc0ff81a304f9 0x5dc13742759416 0xb1a04ec001013a))))) (q (q (q (q (w 0xfac3bb426f8b72 0x1dfc38387811192 0x8a4204865a84ff 0x108c19a833101ee) (w 0xf52114c0cb013a 0x9c0178005073a 0x1e140d283d48507 0xa0c4b887770eea)) (q (w 0xbc2058229085e 0x29cc34880f7004e 0x274211843b066a 0x5bc013c9c30196) (w 0xcd41c58422813b 0x32c1c8842681ef 0x11ec4a98aa0834b 0x80c01c81890182))) (q (q (w 0xf4c09d83d704ea 0xb4271809d0816 0x32c079808f005e 0x24c41e9402d804e) (w 0x23c04e8001005a 0x32c079802f004e 0x12240b0816b084a 0x138c07b81a5073a)) (q (w 0x9c0b380270196 0x69c0ac83d4805b 0x1f1a013c027005a 0xb6099800f009a) (w 0x4a026c07d11d1 0x1f423a401380fa 0x3ce03e835e813b 0x215207ac07d01e9)))) (q (q (q (w 0x1f454940f780fa 0x69603e8a6282b3 0x23d20d3c07d15dd 0x1f425c420380fa) (w 0x9d603e83fc8453 0x7620d4c07d0351 0x1f457941d980fa 0xa1603e851c8507)) (q (w 0x1f22143c07d14c9 0x1f446b428980fa 0x1f603e81dc851b 0x8c0f1861d0265) (w 0x1f4441f823f04aa 0x79417182e683bb 0x9cc089810f0212 0x44e0d681b10326))) (q (q (w 0x4220d6c61d0045 0x41398a350fde 0x22ec011883f035a 0x241c2fc41ad8182) (w 0x80434f8ab300a2 0xaac072801a80a3 0xe449282bc8363 0x7963e881dd035a)) (q (w 0x6ee01c89250375 0x79410080051566 0x2240ee87d1035a 0x8dc0d581b0835b) (w 0x30445d808900a2 0x14aa028c1670e72 0x8fc0ed84d3125e 0xaac0d5823b047a)))))) (q (q (q (q (q (w 0x22ec4c8801b01ca 0x21141c280c1019a 0x210404981670e72 0x7440004089907e) (w 0x6c01980e50fa2 0x6b20d8c1670e72 0x211404481d1842e 0x11040ad40898362)) (q (w 0x21c0ed802b0736 0x8fc26940878472 0xaa0eec8450363 0x8e404381db0252) (w 0x1754420883f03ba 0x2240b5884503a2 0x4a435b8438810f 0xc440ed81f30056))) (q (q (w 0x224043823b047a 0x1c42015c84503a2 0x21040158051047e 0x5ac38b883f03a2) (w 0xae4228089100e 0x201c38b81911079 0x2240b588410036 0x21140e8802b00ce)) (q (w 0x17a403580a28057 0x14fc0e0819500ba 0x2c2c0328a3501c2 0x1b0c1408001006a) (w 0xfc0de85ff1176 0x92c06980c1017e 0x21042ea823f049e 0xcc3e881ad00a2)))) (q (q (q (w 0x1c5c04488070056 0x59c0b587570e72 0x20e43f4879b02c2 0x19f40de402b907e) (w 0xabc558824f006b 0xfe01981ad0056 0x65441e83430bd1 0xb1c023810f03c2)) (q (w 0xfc18a82e1027a 0x1ce438b82b30562 0x1e6c0b3816b0f0e 0x5843ab88390fd2) (w 0x34c45b802b055e 0x6b4420800f0bee 0xcc3e88273107e 0x2bec5a78982807f))) (q (q (w 0x9cc01f88d1006a 0x6b400785f70002 0x88c0198ab10fa2 0xab201ac02b055e) (w 0xb1c48381db0f6e 0x4f445d85f7021a 0xba413980c1001e 0x1d5c01a88450fa2)) (q (w 0xfe11188d102c2 0x9c40ed89d11255 0x95441e884104d6 0xfc1618285051a) (w 0xd4422883f1072 0xac415981610eae 0x234401581670e72 0x6c201fc0010446))))) (q (q (q (q (w 0x243418a88410baa 0xabc57a81bd05e2 0xac0b58035108a 0x11e41f803f076e) (w 0x26441238513027d 0x1304374883d08f6 0xe142ea80cd0e22 0x1f440d680bf1082)) (q (w 0xfc1db8001008e 0x20fc41c87e90f36 0x5843ab8035108a 0x1ce4159816b0e2e) (w 0xe6a015c02b02ce 0x104c41481290466 0x201c1a082610816 0x76c1c281d2807f))) (q (q (w 0x20f401f88f7124a 0x6c072824f107e 0x6740b08afb0616 0x1ce4015819f006a) (w 0xae3bb800102ce 0x1c9c3b980d90299 0x6ac01482a6806b 0xb6403b8269046a)) (q (w 0xabc55c81eb1622 0xa63758253062a 0x134c0cd86c10efd 0x8fc3c088870f0a) (w 0x2ae418a890d0066 0x1ddc3b7893302fa 0x1e12014c0290dd6 0x221c019803f8792)))) (q (q (q (w 0x1bac18a890d04a6 0xa416081710e8e 0x142a014c7770ed6 0x1b4c2878591054a) (w 0xc5c06088df0d36 0x1fc4000831b063a 0x1460198844808f 0x17624780cf025d)) (q (w 0x87c53c85410351 0x6743f1407783ea 0x2e45188866810f 0x2fc345805b0d12) (w 0x15cc1f5825a8113 0x2fc3458089030a 0x28e01985e48113 0x19ea070c29b04c5))) (q (q (w 0x11c41e38485119e 0x207a087c04706fe 0xf7c12d412f91a6 0x16a09fc189031a) (w 0x384144405b88ce 0x1ecc277820881c3 0x15cc03d414d8002 0x18203dc84100c6)) (q (w 0x48c3c0417d913a 0x19c03688108247 0x5a40ad88410baa 0x24b40bb81230f02) (w 0x344003800d002a 0x22ec2b682ac80db 0x18c13480230182 0x1c7a031c82300da)))))))) (q (q (q (q (q (q (q (w 0x94c4208573038a 0x5a640883151696 0x676420857300c1 0x9ec148816900c5) (w 0x1e02031c06d045a 0x2c8c011806d91e2 0x5449688590242 0x17c442f8007001a)) (q (w 0x34424983750002 0x6e2031c0630246 0x180c42c856d0d4e 0x26c05b85430b2e) (w 0x7fc0df8a2505c2 0x1ba442587a51506 0x217c4338023017e 0x216205bc0dd1116))) (q (q (w 0x2dc179814d829a 0x17c442f8001001a 0xdd40a640b78246 0x1b405b414d90be) (w 0x54496855b1312 0x12543718007001a 0x9dc249837512e6 0x34409185f100c6)) (q (w 0x540b580da816f 0x1e040688007001a 0x344006839b03ea 0x285c2b0888d0246) (w 0x344006839b0dc6 0x5b40ce40d18246 0x18c05b80d081b7 0x36a031c0630066)))) (q (q (q (w 0x14c5368619092a 0x51403382870f02 0x8c42c80bf0d16 0xb7c0ed801508f2) (w 0x1172029c12300c6 0x2062068c0f9054a 0x32c2c880d100da 0xdd424988230816)) (q (w 0x3340a98677013e 0x17cc42c84ef01a6 0x4006805310be 0x48c03182df03b6) (w 0x32c478870880a7 0x36e214859080c7 0x1b6065812300d9 0x1c04a82870e11))) (q (q (w 0x1b4091800d002a 0x59c0b7807a812b 0x48c04a80630722 0x20c48140639046) (w 0x18e03180cb0f02 0x1b400689491669 0x9cc06d406d80c6 0x102c42f80cd013e)) (q (w 0x1b400080630fb6 0x44c06a810680c7 0x9cc3c081610ebe 0x37406088cb1176) (w 0x442587a50046 0x48c03185f110be 0xea036c0470fb6 0x24c06f86070356))))) (q (q (q (q (w 0x18c2f8800d11e2 0x1f6c139806d0246 0x53201dc7810002 0x25cc2f880b70b92) (w 0xec09180630926 0x25cc2e4805280db 0x48c03682db00c6 0x59c3c0403b8076)) (q (w 0x21042b981c480a7 0x14c01d88111696 0x5ac3c0403b8e3e 0x104c0e7403b8076) (w 0x21042b9817c80a7 0x1a2c0b3816102de 0xa01dc03b017e 0x11c3144003808e))) (q (q (w 0x1b6023861280c7 0xe2203dc0470d95 0x11c2514083808e 0x27e02384a0812b) (w 0x106205bc04706a9 0x11c03440d5808e 0x36e02381c880d3 0x1082023c0470225)) (q (w 0x141c03b410794ea 0x48e1eb84d28227 0x200a0a6c3d70201 0x1d1a0b4c393001a) (w 0x115201fc777007e 0x5a40278393000a 0x13c3de8396809f 0x33e067804f031e)))) (q (q (q (w 0x113403d83a5016d 0xe0429e407b81ce 0x1f4c1c880ce816f 0x5a608680ba819f) (w 0x74a0c7c2790ff1 0x5ac022419d81b6 0x8c0a280230ede 0x67c4f48144833f)) (q (w 0x8c326831f03b6 0x1120cfc18b0642 0x27143b741a982da 0x6ae0cf818b0fc2) (w 0x1caa0d8c46106fd 0x6d40ae800300d2 0x58c4638907055a 0x10408c81170ca6))) (q (q (w 0x1e3405d8273021a 0x22ec57587f503ea 0x406e80c112ea 0x191c0bf81db0ede) (w 0x1e64033864d0356 0x2020c18b033e 0x76c228810d0176 0x192408cc5090f1a)) (q (w 0x62c02083210646 0xc8419181188083 0x34a08cc6490316 0x22bc0aec34106c2) (w 0x1040d5864d06fa 0x67c0c588ad0cae 0x194a020c1190f32 0x192405d811702c2)))))) (q (q (q (q (q (w 0x1e64020878d0002 0x3a020c1db0232 0x45e41f87d1114e 0x4f208cc1430045) (w 0x64c3bf4143917e 0xe720b1c0230ed6 0x1dfa0bfc0570912 0x4b4486419382ce)) (q (w 0x4b610082150432 0x2c6c34a81610eb9 0xcf410e871d07d6 0x19dc1eb877f0c72) (w 0x208439f80d301e2 0x67e26a8193154e 0x2a9c072814f10ad 0x64c39f84d51042))) (q (q (w 0x3e20a7c19f101e 0x8a00fc01f0042 0xd04097402183d6 0x1de03b80228327) (w 0x39446f80250b55 0xefc4cc40258182 0x53e0a7883e833f 0x8a043c24b010d)) (q (w 0x2a5c01141ab84a2 0xc840208536836b 0x93446c41b9802a 0x60c0c0822e837b) (w 0x4041dd84828303 0x13dc27c887c8307 0x70607b83d2837f 0x34c342849d0305)))) (q (q (q (w 0x7261d685d28307 0x10a067c3d7019d 0x1732021c54b04ea 0x164c20587a10dfe) (w 0x8a0e7c58d0b22 0xdd409041d18056 0x77644f885c8243 0x6e20f0c90d0045)) (q (w 0x4020dcc00b0022 0x1e41eb87bd092a 0x1df203cc965128e 0x8c03e84ed1276) (w 0x79619e80c10d36 0x1dac05d81db15fd 0x13bc12141eb8722 0x24ea0f9c77d03ce))) (q (q (w 0x79c27781b301b6 0x2644060869b0efa 0x78c3b28779019a 0xcf43c883cc81b7) (w 0x7b43eb893b0a22 0x6fc18c41e78df2 0x11841ee84cd0682 0x7c32541ed88ca)) (q (w 0x164400d8b5308ca 0x133448f80b71406 0x1df43c082730d3a 0x1de43b2876b0ee2) (w 0x1b4c06988b5116e 0x7e06689910182 0x9cc08481f301b5 0x3344c880c10da6))))) (q (q (q (q (w 0x1c5c0388116816f 0x19aa06dc023168e 0xcac1948b57139e 0x123c08681ea822f) (w 0x2140f241eb8722 0x3ec56f870700f2 0x22d40f58495009a 0x274a026c77701a6)) (q (w 0xe440f580799292 0xd2026c781009a 0x2160b88173110e 0x1d1c24e82050035) (w 0x1dd43bb876b010a 0x1f3c078404d809a 0x2163ed870d07d6 0x1f40498ae10da1))) (q (q (w 0x7961c889490416 0x1b420f9c04d02d6 0x1f429889dd0766 0x7cc102c9490722) (w 0x240be41f3809a 0x6c23382308013 0x34c45a80098012 0x5f60b0816b02ce)) (q (w 0x119c59880530e6d 0x5f2029ca7d167e 0x8120bec04d03e6 0x14da0f2c16b03ca) (w 0x76c4a4801b111e 0x1f4406980bb0d0a 0x5840f282211052 0x136026817d0fa2)))) (q (q (q (w 0x13602681170edd 0xe2c3d085931609 0x1c1c07d849500ba 0x22d43c0817702e2) (w 0x13c06086d301a6 0x43456981628177 0x55c19e83d7110e 0x364233863900b6)) (q (w 0x9cc05d87270036 0x34c45a86770ed6 0x22e205dc04d0eee 0x8440b183d706ea) (w 0x5cc3a388bf023a 0x1dd406986850ed6 0x1d1c0b88034822f 0x1dd408b8887023a))) (q (q (w 0xd602687770176 0x4da05dc4a70281 0x8c2f682e50562 0x2c040e18247013e) (w 0x3ec311835b047e 0x5cc383827f03aa 0x1bf439380bb0e8e 0x1ba401a878506a6)) (q (w 0x22d431a85f70d86 0x1e04069800f017e 0x1de43b2876b0eee 0x22ac1004035809a) (w 0x24c0d288f6813f 0x2c4c2b388b0822f 0x27c08b80230bc6 0x13bc2c68593163a))))))) (q (q (q (q (q (q (w 0x1b4c34d800f11ca 0x13c06689910182 0x2214078409f84e6 0x12543d04117825e) (w 0x163456185930172 0x1a0c08b84ef013e 0x59c0a7808504e6 0x304369803502d6)) (q (w 0x1b440114085809a 0x22d40428008813f 0x5840b5816701a6 0x14ec05d4009806a) (w 0x1d341f583c8810b 0x4de3ed87df0e1a 0x2161f580850e45 0x2144338ac30d29))) (q (q (w 0x1ba409b8189167a 0x1340a780bf0012 0xd40b0816b02ce 0x78c02381328013) (w 0x1d5c0158023168e 0x2441c87d10f36 0x53c01a816b02c2 0x13c42c84009809a)) (q (w 0x18c04186970896 0x129400d81ed08ca 0x1de40b88747023a 0x1b0c06988b5116e) (w 0x10c406086d3017e 0x1e0434e84ab0202 0x7201ac5210ee2 0xd4393804788ce)))) (q (q (q (w 0x1e0434e876b04e6 0xd600487770ee2 0x1ddc01a801f029d 0x7b408b401f8012) (w 0x11f400d8aa51586 0x2fc36188b50a42 0x175407880d3116e 0x2400f816702d6)) (q (w 0x6c02d8230806b 0x59c06988b5006a 0x7c0b585d502c2 0x26ac03240358012) (w 0xab41e0822706ea 0x6c0c880e50682 0x59c39c8949107a 0x1f44139816b0e2e))) (q (q (w 0x3c31a80d3116e 0x210440380bf0d86 0x7c0b585d5006a 0x59c12c40358012) (w 0x7c0b585d501e2 0x5a4247404d8012 0x19641a483750a4a 0x1cf4252846d00da)) (q (w 0x73c27788d30eb6 0x30436980d3116e 0x18e1398431092a 0xa6439b805b0039) (w 0x22d40fd8063167e 0x6fc078810101a6 0x5840b380bf0d86 0x5ac2ea8035029e))))) (q (q (q (q (w 0x760268009003e 0x1f6c42580631139 0x5840b3804d003a 0xd408080f1029e) (w 0x2400f816b0baa 0x17540b081670312 0x76004801f02d6 0x7401580db100d)) (q (w 0x2400f816b006a 0x7601c80098002 0x1d1c01f86bf0175 0x1ba43c2826502e6) (w 0x7ac3b8401f817e 0x2e40e28775092a 0x1e1439380470d12 0x1dac00e801f0e0e))) (q (q (w 0xe441a8402b8012 0x14e40a187710dca 0x2ec17483d707be 0xac0b88747007e) (w 0x2fc37487850ede 0x1dac00e801f0e0e 0x24aa00fc0010012 0x1840788495019e)) (q (w 0x1f2015c0d3116a 0x14c1eb83910da2 0x1f3c139801b0312 0x7c0b081670056) (w 0x4ea015c949003a 0x1eec01880358126 0xc61c8807d120a 0x11e0c6813f04b1)))) (q (q (q (w 0x59c015804d8036 0x7400f816102d6 0x9bc0e9401f8002 0x95449282bd03b6) (w 0x247c13980230b1a 0x3c2fb877d016e 0x43c280c10da6 0x74004814f0ed6)) (q (w 0x95447b402b803e 0x102c581815280a7 0x16e06086d30b22 0x8c12a80930165) (w 0x1d341e483d703ce 0x186060869b0fbe 0x14c0dd80050259 0x21da01ac255006a))) (q (q (w 0x22c458981d3047e 0x8c08481dd03c6 0x53c0308273006a 0x239401581610012) (w 0x74060869b001e 0x13200fc001003e 0x59c0b58161003a 0x88200ec01f0056)) (q (w 0x1f444a4813d0062 0x211417481ad0002 0x5843ab87d10072 0x19c40e401f8eee) (w 0xdd4072815d055a 0xb1c0ed85370036 0x17dc000894904e6 0x7c403800f0c6a)))))) (q (q (q (q (q (w 0x20f401c884505d2 0x59c39c81ad0fa2 0x743bb81610eae 0x13c02e40098012) (w 0x294409a401d8722 0x2f402e401f9602 0x252400d81f71612 0x1dc4568801f0046)) (q (w 0x5ec2578175003a 0x1e043be80d3116e 0x4120814a8057 0xc60ba88bf0036) (w 0x1dac066802b0eea 0x9cc0e7402b82de 0x1dac2578001123e 0x1dac01880cc806b))) (q (q (w 0x1b4c3be80350eea 0x240b7802b0182 0xc60a180008057 0x5d41c880790039) (w 0x1d1c1748030803b 0x9cc5a68ae28063 0x8c04380011292 0xba4018801d003e)) (q (w 0x17dc0ba817b0e8e 0x1dac3be8785001e 0x4340d0401d82de 0x9cc09e89990b22) (w 0x264406086d3123e 0x1254000877f019a 0x41417481410eea 0x1dfc1a981750e8e)))) (q (q (q (w 0x1dac3c0877d0f0a 0x3c2fb80d30d0a 0x5bc00e80bf0dd2 0x240db80090056) (w 0x760fa80228013 0x8a00fc0910045 0x88c04c402b811a 0xd611188788063)) (q (w 0x7fa026c2370045 0x20401140538446 0x186049802280bb 0x8a031c2230e11) (w 0x1cb401140658d6a 0x1e63cf802280db 0x8a03ec9c50045 0x5640114081952a))) (q (q (w 0x21657d80228107 0x8a043cadb0045 0x1c2c011408d91e2 0x24e56e80228123) (w 0x8a04cc1a70045 0x185401140b3960e 0x2ee1118b26816f 0x8a05ec2230be5)) (q (w 0x88c02c40cf89a2 0x36e2ca802280b3 0x8a082c4790045 0x41c011410983b2) (w 0x45e5788022820f 0x83208ec2bd0045 0x25ac011412d8446 0x3be0778022826f))))) (q (q (q (q (w 0x8a089c1130045 0x22c011413b8d26 0x4f626180228117 0x3f209fc1cd0045) (w 0xf401140fd8446 0x50628f8022807b 0x8a0a1c1bd0045 0x8cc0114153936a)) (q (w 0xa6014802282b3 0x6e2011c0a30045 0x1ec00d40a3864a 0x13ec27a858c80f7) (w 0x5a60d982ac82c7 0x145a0bbc3911005 0x289c3c8417d8d56 0x3dc0e083d1067a))) (q (q (w 0x6262fa86dc81ef 0x1cf20c6c79107a1 0x646399870313c6 0x1ccc39b856b0e79) (w 0x69616180088343 0x6d2019c0330011 0x69e00483911292 0xe6a0d6c7bf1521)) (q (w 0x150416f8079014a 0x69401441b58012 0x6de13587848053 0x220dcc2f10011) (w 0x7e400441bb83e2 0x7600e8008837b 0x22095c12b0011 0x4a4004411f823e)))) (q (q (q (w 0x49609280088253 0x2208dc11b0011 0xb7400441bf85b2 0x71616d80088383) (w 0x220e6c2df0011 0xbdc00440218042 0x74e0f78008839f 0x220eac2d30011)) (q (w 0x18c00441d992a2 0x77650b800880c7 0x220f1c9030011 0x1ecc00441e592e6) (w 0x7ae514800883cf 0x220f6ca0b0011 0xf2c004407980f2 0x7c6536800883df))) (q (q (w 0x220f9c8e10011 0x2a7c00440818102 0x7de17d800883eb 0x220fcca710011) (w 0x31c00440838106 0x6960d281e8818f 0x2204cc0990011 0x2cc00441e98dd6)) (q (w 0x2f605e80088167 0x220fdca250011 0x41400440db81b6 0x7fe3568008820b) (w 0x22083c1070011 0xbfc00442018e1e 0x8264ec8008840b 0x2208bc1170011))))))))) (q (q (q (q (q (q (q (w 0x151c004412d825a 0x83628480088417 0x2209bc1370011 0x23340044127824e) (w 0x85617e80088423 0x22089c1130011 0x1504004408b8116 0x5060a08008842f)) (q (w 0x220a1c1430011 0x144004415982b2 0x1de03b800880a3 0x26a2004c0230011) (w 0x1dc0f68097015a 0x25e0e380b28047 0x7e00f86630279 0x6fa09ec9570101))) (q (q (w 0x2020d6c1e7035a 0x1e64a4813d00f2 0x2060a180cf1299 0x2494084809903c1) (w 0x13e423b4099838e 0x21cc1e9410989f6 0x52a09ec4ef031a 0xb240e4418d893a)) (q (w 0x7260308abb013e 0x2aec0e4844f0761 0x7e0308189003e 0x636402818d0ea1) (w 0x25d4553862f025d 0x400d80dd02ae 0x1940a981db0b5e 0xdd406f81a7009e)))) (q (q (q (w 0x4a4046806101e6 0x53404940f38052 0x9c246849501e6 0x9e0148129011a) (w 0x131c57189e50355 0x123407a85cb02a2 0x1740528107022e 0x36c10b89490bde)) (q (w 0x4a400e8077020a 0x59c0c840938052 0xf403386b301b7 0xe6c100840b148e) (w 0x6c0da81590282 0x34c33b88b70252 0xf601380930052 0x9840ab81931549))) (q (q (w 0x78c20580df0036 0x1401580ef0736 0x4a40138093007a 0x69c0e840058052) (w 0xe6c20580d0804f 0x11ec0ac81db00b6 0xd0441f8129036a 0x19dc41e801b100e)) (q (w 0x9c049800101a6 0x622002c0050052 0x23403b806d005e 0x42a013c0610116) (w 0x119c012403d83ae 0x19c02e80da804b 0x9406988b702b6 0xa400d8005004e))))) (q (q (q (q (w 0x3b40a081ec80b7 0x9402d80df0342 0x9c06986770036 0x16e0008029000a) (w 0x402ec0250341 0xac077815b01be 0x9c069805b0cee 0xae00280290036)) (q (w 0x252429985790011 0x44c0488137003a 0x7a02dc061076e 0x27a00fc029024a) (w 0xf5c41788310242 0x76c00d81010296 0x7c49580010276 0x1402d813b03aa))) (q (q (w 0xac092811b021a 0x59438a401f8052 0x4040a583df0e6e 0x63401280331256) (w 0x46c08680050036 0x4014801f0056 0xcc495814a803f 0x43400f88290036)) (q (w 0xa400280270236 0x8ac08740278002 0x3a407280e706b2 0x72c07188b70d0a) (w 0x20fc069847b04c2 0x20e403c841301d6 0x201c1a088290f36 0x7c0138001107a)))) (q (q (q (w 0x29a002c01b000a 0x6dc3bf401f819e 0x198c05b40278efa 0xae10b80128053) (w 0x16e0f781c70101 0x192013c0270f01 0x25a014c08b0052 0x7c0114061803a)) (q (w 0x2408b81c7027e 0x7e4a48005003a 0x840198099004d 0x7c011c1db0043) (w 0x1343d78a3880cb 0x294188830f091a 0x85c0e681c1000e 0x136002806503da))) (q (q (w 0x47405782e10109 0x1e043a38083093e 0x1dfc3ba80870f0a 0x5d402d81ef0052) (w 0x1dd448f841e8053 0x25d4014877d0ee2 0x8c0f7805b01ba 0x4002801f009a)) (q (w 0x76c00e8020803f 0x260308008803b 0x21c134881d0559 0x36418881bf0efa) (w 0x7400280b302f2 0x7c00786350256 0xbac2cb828e803b 0x12c0d2826d0562)))))) (q (q (q (q (q (w 0x134c4cc81c3040e 0x2b443a3891f108e 0x9c3c287810e4e 0x1de43be877f0ee2) (w 0x1b0c4ba801d02f2 0xcc00780bf01ba 0x7c004811f000a 0x50c01c8098803b)) (q (w 0x2600f8009003a 0x1e143a382670035 0x43400281750eea 0x7c06986850066) (w 0x12004c0010012 0xb2002c00902de 0x5ec0f440099602 0x7615f825f062a))) (q (q (w 0x26c08a8111133d 0x127c133847f030e 0x1e143a387750826 0x714104801905c2) (w 0x6f4290827d01ae 0x34c342801b076e 0x30436980bf0dd2 0x664a480331456)) (q (w 0x5d43ba80890eed 0x11fa00fc01b02e2 0x1d1c3ba8413093e 0x11541ba801f0f0a) (w 0x7400c8007006a 0x28ac00d80d30d0a 0x80c01980051292 0x7400440198376)))) (q (q (q (w 0x140dd82030032 0x76c019802703b6 0x7bc4a481ea8013 0x217406c81688033) (w 0xf200fc7810cba 0x7c3bf4021813a 0x1b8c24a85c90042 0x22ec05f86e903ca)) (q (w 0x1c17080050182 0x1b4c40d801a803f 0xafc00e801f0182 0x18c13480c30192) (w 0x7ec0f681cd01ea 0x2400c81ef03e6 0x97c18a4009800a 0xe40044019857e))) (q (q (w 0x29c4fc819a803b 0xf5c1ba83c30ee2 0x8fc0ed834b0a6e 0x146c3be8135028a) (w 0x7a200fc21114d6 0xafc55a8315014e 0x1ec07840218a36 0xf5c55b87770202)) (q (w 0x29443b8807f0696 0x29ac3bc87650042 0x34c45b801f0422 0x144a48009003a) (w 0x73429782288047 0x2adc200803f0336 0x1fc1a5857f07ae 0xab4134802114a2))))) (q (q (q (q (w 0x22dc45d801f0046 0x6cc28d80d30182 0x14108877d14d6 0x86004801d1292) (w 0x5140e181df02f9 0x102c07f4023826a 0x149c25a8213091a 0xdd40cd8777007e)) (q (w 0x4f41ea83d7156e 0x3744ba888b01ee 0x247c3c2877f000a 0x6a014c0670efa) (w 0x1e2401180291612 0x2c4c49d833d06ae 0x1dfc3c2891f0366 0x1b4c3b287790efa))) (q (q (w 0x8406e80c11116 0x2400e8563000a 0x1df40d788988013 0x6e410b81d903b6) (w 0x1406e88cb0012 0x760d981328013 0x27e4093817101b1 0x9a418a82ad00aa)) (q (w 0x4d40ed81bf03f2 0x6cc0dc8949003a 0x8600280c11176 0x1df4010823f064d) (w 0x2adc0f440218372 0xafc00f834b062a 0x22dc55a821114d6 0x2524010800501a6)))) (q (q (q (w 0xbe40f38130803f 0x5cc0ed80550d7a 0x7409a80ab0162 0x6e4193823f0176) (w 0x7c00489490efa 0x5240fd4021800a 0x80c00c8b008053 0x76c0ea81bb003a)) (q (w 0x7c01080290efa 0xcc0048949000a 0x1b4c3c480228033 0x6cc07c83570182) (w 0x7606e888b1626 0x7dc01f401f8ac6 0x15c4ef817f073a 0xf541d483d707ea))) (q (q (w 0x92400f806704ba 0x1e1448f87790eca 0x3744458b130a22 0x6cc3bf80f9067a) (w 0x1d2404a80a88043 0x3c09a8b1f0ad2 0x3e41ab80d3116a 0x9c0ef81950366)) (q (w 0x1e1448f87890ef2 0x14543b280c10da6 0x222c3bf8b130f02 0x143be801901ba) (w 0x89409183ce8047 0x26641ba802300ce 0x240108781004e 0x1e1448f80dd12ea))))))) (q (q (q (q (q (q (w 0x643bf80f9067a 0x26002877d0366 0x1d240b983c90e8d 0x158c00e8a4f077a) (w 0x6cc07c87790eca 0x67c011401d800a 0x243b8801d0f02 0x1e1448f80dd12ea)) (q (w 0x6cc00c877f01f2 0x3e2004c0050efa 0x8540d6401d833a 0x740ed8039039e) (w 0x1d943bc877f0366 0x1400485b30efa 0x74c02c40098032 0x760c581ec8033))) (q (q (w 0x7b413e81a300a5 0x8e0038021817a 0x1e4c3288037118d 0x20fa013c799118a) (w 0xc40f840298272 0x612016c00d02ca 0xd6399870307be 0x9d40fa821b0505)) (q (w 0xde021854b1212 0x160428d89fd0055 0x2b405586050b06 0x2524108803702be) (w 0xc40ad8005025a 0x36006800502b6 0x104c24d81b108fd 0x1d1407483db01d6)))) (q (q (q (w 0x1ca4399873d0e6e 0x19dc012805d030a 0xae06988b50d0a 0x1ce441e80e50ad5) (w 0x38401588071052 0xc606986771292 0xa640380291079 0xde004820b0039)) (q (w 0x14027892d0179 0x5ac02380fc8073 0x6c019800902c2 0x146c555403d800a) (w 0x4c263843f088a 0x31c06581b903fe 0x5840ee841b001a 0x214c0848838801b))) (q (q (w 0xf400680311256 0xb400d80331292 0x1401b8161016a 0x5ac004400d8012) (w 0x7b400c801c8027 0x59c01a4019800a 0x640098029004a 0x2fc34580330012)) (q (w 0x4e00680050036 0x38c0b080630ce5 0x53c40388290826 0x2409680330036) (w 0x4b42c5802b000a 0x1b4c00980b5005a 0x34019801b0182 0x8ba006c009000a))))) (q (q (q (q (w 0x1c5c30e88e500e2 0x76c023800f100e 0xcc003816103da 0x340b581670036) (w 0x1cda006c009000a 0x59c0a58829004a 0x46c019801b1256 0x24006810d0252)) (q (w 0x18144a485ee801b 0x34a009c0330722 0x25f200cc92b018a 0x104c0fe837b070e) (w 0x11841f2873701aa 0x1a140808b3108ce 0x304369858b01a6 0xe7c03380a0803b))) (q (q (w 0x224c081845500be 0x11fc02482ab06ea 0x7f4072846908c6 0x187441487390826) (w 0x96c2c5801d0eae 0x17fc34286350da6 0x34c00780c10032 0x24ac290801b076e)) (q (w 0xcc002801302ce 0x240b0800d02d6 0x1a1414588288027 0xf5c1ba80d30202) (w 0xbc32d892b07aa 0x1c047819902ee 0x3400481610026 0x26b2003c01b0066)))) (q (q (q (w 0x84002401386ee 0x240068013000e 0x13bc00f803a8033 0x2cc412d812f01f6) (w 0x2fc34580330172 0x53c00788e50302 0x7c3e5401d8036 0x74028883d08f6)) (q (w 0x19c0b183750302 0x56c134820d0ce6 0xe40b080bd00c6 0x3c472816b0066) (w 0x3344c880c10da6 0x4c0038005029e 0x2400c8167001a 0x20f412b8828801f))) (q (q (w 0x24b40ad8067003a 0x58405e892b04d2 0x34009816b0066 0x162c004801902ce) (w 0x53c06086d3001e 0x8c00d8007000a 0x2400280070026 0x119c3674005801a)) (q (w 0x20a441b87550e6e 0x59c05f814b0d16 0x434094811b1256 0x24019801b000a) (w 0x6000800902de 0xc8c00040058016 0x2618f8000800f 0x2005c0110001)))))) (q (q (q (q (w 0xc84000400d802a 0x463c78000801f 0x102009c7ed0001 0x560058005001a) (w 0x65a00cc0a30001 0x760808027040a 0x7200fc76f0001 0x22d43f583dd041a)) (q (w 0x1f84328801f01a6 0x34002800b002a 0x7600780070002 0x7600e816f003d) (w 0x2002010c15d0fe5 0x6a011c197040a 0x8343f3837d0042 0x643fa87e1003e))) (q (q (w 0x6e0078001000e 0x1a40c181110005 0x5940af87310e9e 0x7c10687e70fc2) (w 0x400980110fd6 0x38a001c00f000e 0xf6c206840309ae 0x51c3f9834102aa)) (q (w 0x19dc00f820d0fce 0x643fa80d3116a 0x4400987eb0fc2 0x4600780070002) (w 0x11403980750005 0x1400587e10036 0x6a001c001001a 0x2c00f80030352)))) (q (q (q (w 0x42001c00d000a 0x1fac363806f00d6 0x5c10687e706fa 0x1f9406988b70232) (w 0x643fa801f0006 0x5400087e1003a 0x5bc0078007000a 0x461db8003803e)) (q (w 0x1f9c10780230201 0x2c00a87eb041a 0x1c000800d000a 0xf5c5ab4007801e) (w 0x7c0008003000e 0x91409a87f2800f 0x63c00f816d002e 0x140088001000e))) (w 0x3c004800313d2 0x403e8002800b 0x1f000a 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h27 h31 h55 h59 h61 h80 h95 h96 h123 h124 h125
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2577750 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4102,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1074,Z2056,Z3399⟩,⟨Z334,Z1288,(R Z2299 u61 61),Z3735⟩,⟨Z581,(R u96 Z1538 96),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨(R u18 (R u1 Z833 1) 18),Z1868,(R (R Z2909 u119 119) u128 128),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4119 u107 107),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1126,(R (R Z2111 u107 107) u121 121),Z3539⟩,⟨(R Z375 u16 16),Z1337,Z2341,Z3791⟩,⟨Z656,(R u98 (R u65 Z1692 65) 98),Z2700,(R Z3915 u121 121)⟩,⟨(R u82 Z909 82),(R u34 Z1910 34),(R u124 Z3007 124),(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4137,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1185,(R u98 Z2157 98),Z3595⟩,⟨(R u65 Z437 65),(R u124 (R u96 Z1439 96) 124),Z2374,Z3823⟩,⟨(R Z693 u16 16),Z1763,Z2761,Z3936⟩,⟨(R u18 Z974 18),(R Z1979 u55 55),(R Z3201 u61 61),Z4029⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z4159 u121 121),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1226 96),Z2224,Z3680⟩,⟨(R u27 Z515 27),Z1500,(R Z2460 u16 16),Z3854⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1827 98),Z2805,(R Z3958 u121 121)⟩,⟨Z1032,Z2021,Z3318,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4106,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1081 18),Z2063,Z3437⟩,⟨Z341,(R u18 Z1303 18),Z2320,Z3756⟩,⟨(R u80 Z603 80),Z1546,(R (R Z2615 u55 55) u59 59),Z3899⟩,⟨(R u82 (R u65 Z859 65) 82),Z1877,Z2932,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u31 31) u55 55),Z2117,Z3570⟩,⟨(R u80 Z381 80),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2349,Z3799⟩,⟨Z660,(R u98 Z1730 98),(R (R Z2722 u55 55) u61 61),Z3920⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1932 98),(R u124 (R u123 Z3101 123) 124),(R Z4012 u121 121)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1201,Z2166,Z3620⟩,⟨(R u65 Z446 65),(R (R Z1470 u31 31) u61 61),(R u63 Z2385 63),Z3830⟩,⟨(R u80 Z700 80),Z1770,Z2779,Z3942⟩,⟨(R u82 Z997 82),Z1988,Z3222,Z4051⟩⟩,⟨⟨⟨Z303,(R Z4166 u121 121),Z303,Z303⟩,Z1235,Z2232,Z3686⟩,⟨(R u27 Z532 27),Z1510,(R u80 Z2479 80),Z3873⟩,⟨(R u80 Z810 80),(R u98 Z1837 98),Z2878,(R Z3963 u15 15)⟩,⟨Z1044,Z2029,Z3325,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4110,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1095 18),Z2074,Z3489⟩,⟨Z345,(R u82 Z1316 82),(R Z2327 u125 125),Z3762⟩,⟨Z625,(R u96 (R u80 Z1646 80) 96),Z2647,Z3906⟩,⟨(R u18 Z890 18),Z1892,(R (R Z2938 u59 59) u61 61),Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,(R u34 Z2128 34),Z3577⟩,⟨(R u80 Z399 80),(R u27 Z1397 27),Z2359,Z3805⟩,⟨Z666,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3927⟩,⟨(R u27 Z934 27),(R u98 Z1942 98),(R (R u124 Z3123 124) u128 128),Z4021⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4148 u121 121),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1215,Z2183,Z3637⟩,⟨(R u65 Z452 65),Z1479,(R u63 Z2396 63),Z3835⟩,⟨(R u80 Z713 80),(R (R Z1796 u107 107) u115 115),Z2787,Z3949⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R (R Z3226 u125 125) u128 128),Z4056⟩⟩,⟨⟨Z310,(R u27 Z1247 27),(R Z2249 u60 60),Z3718⟩,⟨(R (R Z561 u91 91) u107 107),(R u96 Z1527 96),Z2511,Z3878⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1841 98),(R Z2883 u55 55),(R Z3969 u15 15)⟩,⟨Z1058,Z2042,Z3333,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4115 u107 107),Z88,Z88⟩,(R u82 Z1109 82),Z2083,Z3496⟩,⟨Z349,(R u82 Z1325 82),Z2331,Z3784⟩,⟨Z637,(R u34 (R u1 Z1666 1) 34),(R u124 Z2690 124),Z3911⟩,⟨(R u82 Z902 82),Z1900,(R Z2989 u60 60),Z3998⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4133,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),Z3589⟩,⟨(R u1 Z420 1),(R u124 (R u96 Z1433 96) 124),Z2364,Z3810⟩,⟨Z677,(R u98 Z1742 98),Z2753,Z3931⟩,⟨(R (R Z965 u91 91) u115 115),Z1959,Z3195,Z4025⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4154 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1222 96),(R Z2193 u59 59),Z3644⟩,⟨(R Z506 u66 66),(R (R Z1495 u95 95) u125 125),Z2456,Z3841⟩,⟨(R u80 Z755 80),(R u34 Z1810 34),Z2799,Z3954⟩,⟨Z1021,Z2013,(R u63 Z3266 63),Z4060⟩⟩,⟨⟨Z330,(R Z1282 u91 91),(R u124 Z2269 124),Z3724⟩,⟨Z565,Z1532,(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨(R u96 (R u80 Z822 80) 96),Z1860,Z2901,(R Z3973 u15 15)⟩,⟨Z1069,Z2047,Z3341,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4103 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1075,Z2057,Z3410⟩,⟨Z335,(R u18 Z1290 18),(R Z2300 u61 61),Z3737⟩,⟨Z585,(R u96 Z1539 96),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨(R u18 (R u1 Z836 1) 18),Z1872,(R (R Z2910 u119 119) u128 128),(R (R Z3978 u15 15) u121 121)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4120 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z2112 u107 107),Z3540⟩,⟨(R Z377 u16 16),(R u27 Z1343 27),Z2343,Z3792⟩,⟨Z657,(R u98 (R u65 Z1694 65) 98),Z2710,Z3917⟩,⟨(R u82 Z910 82),(R u34 Z1911 34),(R Z3016 u121 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4138 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1188,(R u98 Z2158 98),Z3596⟩,⟨(R u65 Z440 65),Z1447,Z2375,Z3826⟩,⟨(R Z694 u16 16),Z1765,Z2762,(R Z3937 u121 121)⟩,⟨(R u18 Z983 18),(R Z1982 u55 55),(R Z3202 u61 61),Z4030⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4161,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1227,Z2227,Z3682⟩,⟨(R u27 Z520 27),Z1506,(R Z2461 u16 16),Z3861⟩,⟨(R u80 Z807 80),(R u98 Z1828 98),Z2859,Z3960⟩,⟨Z1038,Z2025,Z3319,(R Z4081 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1083 18),Z2064,Z3456⟩,⟨Z342,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3758⟩,⟨Z615,Z1551,(R (R Z2616 u55 55) u59 59),Z3900⟩,⟨(R u82 (R u65 Z862 65) 82),Z1880,(R (R Z2933 u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2119 34),Z3572⟩,⟨(R u80 Z387 80),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2356,Z3800⟩,⟨Z663,(R u98 Z1731 98),(R (R Z2724 u55 55) u61 61),Z3921⟩,⟨Z917,(R u98 Z1936 98),(R u124 (R u123 Z3105 123) 124),Z4016⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4145,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u96 Z1210 96),Z2172,Z3632⟩,⟨(R u65 Z447 65),(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3831⟩,⟨(R u80 Z701 80),Z1779,Z2781,Z3943⟩,⟨(R u82 Z998 82),Z1991,Z3223,Z4052⟩⟩,⟨⟨Z304,(R u27 Z1236 27),Z2236,Z3688⟩,⟨(R Z534 u15 15),Z1519,(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1838 98),(R Z2880 u55 55),(R Z3965 u15 15)⟩,⟨Z1051,Z2031,Z3327,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4111 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1103 82),Z2076,Z3491⟩,⟨Z346,(R u82 Z1319 82),(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨Z626,(R u96 (R u80 Z1649 80) 96),Z2653,(R Z3907 u107 107)⟩,⟨(R u18 Z894 18),Z1893,Z2965,Z3994⟩⟩,⟨⟨⟨Z139,Z4129,Z139,Z139⟩,Z1167,(R u34 Z2131 34),Z3578⟩,⟨Z402,(R u27 Z1402 27),Z2361,Z3806⟩,⟨Z667,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3928⟩,⟨(R u27 Z935 27),(R u98 Z1943 98),Z3177,Z4022⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1216 96),Z2185,Z3639⟩,⟨Z455,Z1481,(R u63 Z2399 63),Z3837⟩,⟨Z722,Z1799,Z2788,(R Z3950 u107 107)⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),(R (R Z3227 u125 125) u128 128),Z4057⟩⟩,⟨⟨Z316,(R u27 Z1248 27),(R u124 Z2261 124),Z3719⟩,⟨(R (R Z562 u91 91) u107 107),(R u96 Z1528 96),(R (R Z2538 u115 115) u121 121),Z3879⟩,⟨(R u96 (R u80 Z817 80) 96),Z1850,(R Z2884 u55 55),(R (R Z3970 u15 15) u107 107)⟩,⟨Z1063,Z2043,Z3335,(R Z4092 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4116 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1113 82),Z2086,Z3517⟩,⟨Z350,(R u82 Z1328 82),Z2332,Z3786⟩,⟨Z647,(R u34 (R u1 Z1668 1) 34),(R u124 Z2691 124),(R Z3912 u115 115)⟩,⟨(R u82 Z903 82),Z1901,(R Z2991 u60 60),Z3999⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4134,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),Z3591⟩,⟨(R u1 Z426 1),(R u124 Z1436 124),Z2365,Z3813⟩,⟨Z681,(R u98 (R Z1745 u66 66) 98),Z2755,Z3933⟩,⟨(R (R Z967 u91 91) u115 115),Z1962,(R Z3198 u61 61),Z4026⟩⟩,⟨⟨⟨Z249,(R (R Z4155 u115 115) u121 121),Z249,Z249⟩,(R u96 Z1223 96),(R Z2195 u59 59),Z3647⟩,⟨(R Z507 u66 66),(R (R Z1496 u95 95) u125 125),(R Z2457 u16 16),Z3842⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1813 34),Z2800,(R Z3955 u115 115)⟩,⟨Z1023,Z2016,(R u63 Z3267 63),Z4061⟩⟩,⟨⟨Z331,(R (R Z1283 u91 91) u121 121),(R Z2271 u107 107),Z3725⟩,⟨Z574,Z1533,(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨(R u96 (R u80 Z823 80) 96),Z1862,Z2904,(R Z3974 u15 15)⟩,⟨Z1070,Z2051,Z3359,(R Z4097 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1076,Z2059,Z3427⟩,⟨Z336,(R u18 Z1297 18),(R Z2302 u61 61),Z3739⟩,⟨(R Z588 u16 16),(R u96 Z1541 96),Z2598,Z3896⟩,⟨(R u18 (R u1 Z838 1) 18),Z1874,Z2921,(R Z3980 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4121 u107 107) u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1132,(R (R Z2114 u107 107) u121 121),Z3542⟩,⟨(R Z378 u16 16),(R u27 Z1355 27),Z2344,Z3793⟩,⟨Z658,(R u98 (R u65 Z1695 65) 98),Z2719,Z3918⟩,⟨(R u82 Z912 82),(R u34 Z1916 34),(R u124 (R u123 Z3099 123) 124),Z4009⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4140,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1192,(R u98 Z2160 98),Z3601⟩,⟨(R u65 Z441 65),Z1464,Z2377,Z3827⟩,⟨(R Z695 u16 16),Z1766,Z2776,Z3939⟩,⟨(R u18 Z985 18),(R Z1983 u55 55),Z3220,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4162 u121 121),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1228 96),Z2228,Z3683⟩,⟨(R u27 Z522 27),Z1507,(R u80 Z2474 80),Z3866⟩,⟨(R u80 Z808 80),(R u98 Z1829 98),Z2871,(R Z3961 u15 15)⟩,⟨Z1039,Z2026,Z3320,(R Z4082 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4108 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1087 18),Z2065,Z3458⟩,⟨Z343,(R u18 Z1308 18),(R (R Z2325 u111 111) u125 125),Z3760⟩,⟨Z618,(R u96 Z1643 96),(R (R Z2619 u55 55) u59 59),Z3902⟩,⟨(R u82 (R u65 Z864 65) 82),Z1881,(R (R Z2934 u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3574⟩,⟨(R u80 Z388 80),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2357,Z3801⟩,⟨Z664,(R u98 Z1732 98),(R (R Z2726 u55 55) u61 61),Z3922⟩,⟨(R u27 Z922 27),(R u98 Z1937 98),(R u124 (R u123 Z3106 123) 124),Z4018⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4146,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1212,Z2179,Z3633⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3832⟩,⟨Z707,(R (R Z1793 u107 107) u115 115),Z2782,Z3945⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4053⟩⟩,⟨⟨Z306,(R u27 Z1239 27),Z2241,Z3697⟩,⟨Z539,Z1520,Z2488,Z3875⟩,⟨(R u80 Z812 80),(R u98 Z1839 98),(R Z2881 u55 55),(R Z3967 u15 15)⟩,⟨Z1053,Z2039,Z3328,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4113,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1107 82),Z2077,Z3493⟩,⟨Z347,(R u82 Z1322 82),Z2329,Z3764⟩,⟨Z627,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2654,Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),Z1894,Z2971,(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z146,(R Z4130 u121 121),Z146,Z146⟩,(R Z1176 u95 95),(R u34 Z2134 34),Z3579⟩,⟨Z406,(R (R Z1420 u32 32) u60 60),Z2362,Z3808⟩,⟨Z668,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨(R u27 Z937 27),(R u98 Z1948 98),Z3190,(R Z4023 u107 107)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4152,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1217 96),Z2188,Z3641⟩,⟨Z460,Z1490,Z2435,Z3839⟩,⟨(R u80 Z751 80),(R u34 Z1801 34),Z2793,Z3951⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),Z4058⟩⟩,⟨⟨Z319,(R u27 Z1251 27),(R u124 Z2265 124),Z3721⟩,⟨(R (R Z563 u91 91) u107 107),(R u96 Z1529 96),(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨(R u96 (R u80 Z819 80) 96),Z1852,Z2897,(R Z3971 u15 15)⟩,⟨Z1064,Z2045,Z3337,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4117 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1115 82),Z2088,Z3536⟩,⟨Z351,(R u82 Z1331 82),Z2333,Z3787⟩,⟨Z648,(R u34 (R u1 Z1669 1) 34),(R u124 Z2693 124),Z3913⟩,⟨(R u82 Z906 82),Z1903,(R u124 Z3003 124),Z4000⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4135 u115 115),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3593⟩,⟨Z429,(R u96 Z1437 96),Z2367,Z3816⟩,⟨Z691,Z1746,Z2756,(R Z3934 u115 115)⟩,⟨(R (R Z969 u91 91) u115 115),Z1965,(R Z3199 u61 61),Z4027⟩⟩,⟨⟨⟨Z261,(R Z4157 u115 115),Z261,Z261⟩,Z1224,(R Z2196 u59 59),Z3661⟩,⟨(R Z511 u66 66),(R (R Z1497 u95 95) u125 125),(R Z2458 u16 16),Z3847⟩,⟨(R u80 Z804 80),(R u34 Z1815 34),Z2802,Z3956⟩,⟨Z1025,Z2019,(R u63 Z3272 63),(R Z4062 u121 121)⟩⟩,⟨⟨Z332,(R (R Z1285 u91 91) u121 121),Z2276,Z3729⟩,⟨Z575,Z1535,(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨(R u80 Z825 80),Z1866,(R (R Z2906 u119 119) u128 128),(R (R Z3975 u15 15) u115 115)⟩,⟨Z1071,Z2053,Z3395,(R Z4098 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1077 18),Z2060,Z3432⟩,⟨Z340,(R u18 Z1299 18),Z2311,Z3741⟩,⟨(R Z591 u16 16),(R u96 Z1542 96),Z2604,(R Z3897 u15 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,Z2922,Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4123 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R (R Z2116 u107 107) u121 121),Z3543⟩,⟨(R Z379 u16 16),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2345,Z3794⟩,⟨Z659,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),(R Z3919 u15 15)⟩,⟨(R u82 Z914 82),(R u34 Z1922 34),(R u124 (R u123 Z3100 123) 124),Z4010⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4142 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1198,(R u98 Z2161 98),Z3613⟩,⟨(R u65 Z443 65),(R (R Z1469 u31 31) u61 61),Z2381,Z3829⟩,⟨(R Z697 u16 16),Z1768,Z2778,(R Z3940 u15 15)⟩,⟨(R u18 Z986 18),(R Z1984 u55 55),Z3221,Z4033⟩⟩,⟨⟨⟨Z300,Z4164,Z300,Z300⟩,Z1231,Z2230,Z3684⟩,⟨(R u27 Z528 27),Z1508,(R u80 Z2476 80),Z3868⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1836 98),Z2872,(R Z3962 u15 15)⟩,⟨Z1043,Z2028,Z3324,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4109,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),Z2067,Z3488⟩,⟨Z344,Z1311,(R (R Z2326 u111 111) u125 125),Z3761⟩,⟨Z624,(R u96 (R u80 Z1644 80) 96),(R (R Z2620 u55 55) u59 59),Z3905⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,(R (R Z2935 u59 59) u61 61),Z3990⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4127 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3575⟩,⟨(R u80 Z396 80),Z1394,Z2358,Z3803⟩,⟨Z665,(R u98 Z1735 98),Z2736,Z3924⟩,⟨(R u27 Z926 27),(R u98 Z1938 98),(R u124 Z3111 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4147 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1213 96),Z2181,Z3635⟩,⟨(R u65 Z450 65),Z1478,(R u63 Z2394 63),Z3833⟩,⟨(R u80 Z712 80),(R Z1795 u115 115),Z2783,Z3948⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R (R Z3225 u125 125) u128 128),(R Z4054 u107 107)⟩⟩,⟨⟨Z307,Z1245,(R Z2244 u60 60),Z3716⟩,⟨Z543,(R Z1521 u32 32),Z2499,Z3876⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1840 98),(R Z2882 u55 55),(R Z3968 u15 15)⟩,⟨Z1057,Z2040,Z3331,Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4114 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1108 82),Z2080,Z3495⟩,⟨Z348,(R u82 Z1323 82),Z2330,Z3773⟩,⟨Z628,(R u34 (R u1 Z1663 1) 34),(R Z2673 u60 60),Z3909⟩,⟨(R u82 Z901 82),Z1898,Z2972,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4132,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),Z3585⟩,⟨(R u1 Z417 1),(R u96 Z1432 96),Z2363,Z3809⟩,⟨Z669,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3930⟩,⟨Z949,Z1958,Z3194,Z4024⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4153 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1218,(R Z2191 u59 59),Z3642⟩,⟨Z471,(R Z1494 u95 95),Z2446,Z3840⟩,⟨(R u80 Z752 80),(R u34 Z1802 34),Z2794,Z3952⟩,⟨(R u82 Z1012 82),Z2011,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4059 u115 115)⟩⟩,⟨⟨Z329,Z1267,(R u124 Z2266 124),Z3722⟩,⟨(R (R Z564 u91 91) u107 107),(R u96 Z1530 96),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R u96 (R u80 Z820 80) 96),Z1854,Z2898,(R Z3972 u15 15)⟩,⟨Z1065,Z2046,Z3339,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z4118 u107 107) u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2097,Z3538⟩,⟨Z353,(R u82 Z1332 82),Z2339,Z3789⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R Z2696 u115 115),Z3914⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),(R u124 Z3004 124),Z4003⟩⟩,⟨⟨⟨Z194,Z4136,Z194,Z194⟩,Z1182,(R u98 Z2154 98),Z3594⟩,⟨(R u65 Z434 65),(R u124 (R u96 Z1438 96) 124),Z2369,Z3817⟩,⟨(R Z692 u16 16),Z1754,Z2757,Z3935⟩,⟨Z970,Z1971,(R Z3200 u61 61),(R Z4028 u115 115)⟩⟩,⟨⟨⟨Z262,Z4158,Z262,Z262⟩,(R u96 Z1225 96),Z2223,Z3670⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R Z2459 u16 16),Z3848⟩,⟨(R u80 Z805 80),(R u98 Z1826 98),Z2804,Z3957⟩,⟨Z1027,Z2020,Z3317,Z4064⟩⟩,⟨⟨Z333,(R (R Z1287 u91 91) u121 121),(R Z2297 u61 61),Z3733⟩,⟨Z579,Z1536,(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z830,Z1867,(R (R Z2907 u119 119) u128 128),(R Z3976 u15 15)⟩,⟨Z1072,Z2054,Z3397,Z4101⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
