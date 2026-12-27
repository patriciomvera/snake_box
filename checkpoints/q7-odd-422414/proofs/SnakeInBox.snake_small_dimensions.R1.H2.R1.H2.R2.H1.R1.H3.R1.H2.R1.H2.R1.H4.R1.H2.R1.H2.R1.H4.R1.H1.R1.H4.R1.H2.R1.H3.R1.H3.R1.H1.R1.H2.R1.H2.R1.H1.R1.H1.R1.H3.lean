import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2076283 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 100617462112403) (lf 53332555800657) (lf 83572547584016)) (node (lf 5570207763) (lf 833265998702641304) (lf 925803) (lf 12483584058)) (node (lf 102264984453258) (lf 5973352521) (lf 139104060407996) (lf 16643981379)) (node (lf 7046766631) (lf 5973385299) (lf 3195205) (lf 7046766631))) (node (node (lf 110511187435657) (lf 7852171315) (lf 1876195) (lf 102264782405656)) (node (lf 7748434236364146507923) (lf 103366643826842) (lf 133605898215603) (lf 16912449571)) (node (lf 18144022470681) (lf 1679437) (lf 3244303) (lf 15704342618)) (node (lf 15772000427) (lf 14832803989) (lf 3424599) (lf 15772000427))) (node (node (lf 11476885643) (lf 1396146674501828646) (lf 127558852591782) (lf 102265050841116)) (node (lf 47830836371463) (lf 103916399665309) (lf 134706483601589) (lf 12482773050)) (node (lf 10805805200) (lf 15906611405) (lf 3227941) (lf 1876080)) (node (lf 7315365933) (lf 66526426882073) (lf 3490145) (lf 7315365933))) (node (node (lf 1187857) (lf 35737953558553) (lf 7181262891) (lf 524318)) (node (lf 7969822190145161560200) (lf 614467) (lf 136905641238713) (lf 786496)) (node (lf 1417385) (lf 14027399313) (lf 3506487) (lf 16241279088)) (node (lf 1450033) (lf 1810525) (lf 3309941) (lf 1450033)))) (node (node (node (lf 10872832138) (lf 133602810945683) (lf 1585320401323032608) (lf 9664380944)) (node (lf 5570256915) (lf 1116994424494424216) (lf 7584194609) (lf 1335382)) (node (lf 121508719763613) (lf 7047028745) (lf 3195139) (lf 827478)) (node (lf 11879653543) (lf 7852466261) (lf 3342661) (lf 11879653543))) (node (node (lf 1006739467) (lf 7852236853) (lf 1892455) (lf 10201284632)) (node (lf 99516339658901) (lf 35738222026805) (lf 133605831098546) (lf 12214362166)) (node (lf 35736342749209) (lf 6241787981) (lf 3424537) (lf 16912449626)) (node (lf 12550758539) (lf 1540279456911474710) (lf 3359067) (lf 12550758539))) (node (node (lf 86321394720907) (lf 101717107957927) (lf 66527500754985) (lf 10469720092)) (node (lf 12215058583) (lf 139100906021021) (lf 139104664330421) (lf 12483035194)) (node (lf 417827) (lf 1712271) (lf 3162407) (lf 16644874360)) (node (lf 15906218155) (lf 66526963769369) (lf 3309923) (lf 15906218155))) (node (node (lf 114908697059469) (lf 66524816023605) (lf 129758144512202) (lf 786462)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 136905573990584) (lf 15704342592)) (node (lf 1876141) (lf 63227757764691) (lf 3440955) (lf 138554706460786)) (node (lf 62126769446929) (lf 53332555816989) (lf 3424633) (lf 62126769446929)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 133606435250403) (lf 9664593936)) (node (lf 12013707411) (lf 1414163272303001626) (lf 1990771) (lf 1335392)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 3326211) (lf 917590)) (node (lf 12416589993) (lf 14564368595) (lf 3162443) (lf 12416589993))) (node (node (lf 5033287691) (lf 16443154611) (lf 6913024071) (lf 126454038577176)) (node (lf 17044108140563) (lf 68723570860085) (lf 112434528969722038816768052) (lf 12214640694)) (node (lf 53330676293663) (lf 7315496973) (lf 3391773) (lf 15704342624)) (node (lf 8633913990596238000266) (lf 53332287348821) (lf 3539291) (lf 8633913990596238000266))) (node (node (lf 1171471) (lf 101167352135846) (lf 136904835915945) (lf 10469900316)) (node (lf 84628054252200188107210772) (lf 1135011022429913260) (lf 2039929) (lf 128655343566906)) (node (lf 1466531) (lf 114362766901390) (lf 3326251) (lf 15435956326)) (node (lf 12684992653) (lf 136354006204616) (lf 3309933) (lf 12684992653))) (node (node (lf 7674566190327676371080) (lf 66524279021593) (lf 1941613) (lf 15704342558)) (node (lf 50029859659787) (lf 125358554317000) (lf 1711436585663037532) (lf 16912449600)) (node (lf 10847144904496058220550) (lf 102157552558725185994768402) (lf 3350935) (lf 10847144904496058220550)) (node (lf 97318323159184) (lf 68725987057741) (lf 3187075) (lf 97318323159184)))) (node (node (node (lf 4764917767) (lf 8929061900174174208146) (lf 827491) (lf 10200793112)) (node (lf 14161207443) (lf 103916399648923) (lf 1666395641519685682) (lf 1335408)) (node (lf 1288047087694594062) (lf 12175328511995280900106) (lf 3547567) (lf 786522)) (node (lf 1400875) (lf 14832836821) (lf 3162451) (lf 1400875))) (node (node (lf 10403029131) (lf 16443220149) (lf 128108608643239) (lf 136349643374616)) (node (lf 47832447000599) (lf 35738221912093) (lf 136905641320661) (lf 12214730806)) (node (lf 53330676293657) (lf 13758980237) (lf 3440927) (lf 16912449632)) (node (lf 7315234859) (lf 66526963769431) (lf 3318163) (lf 7315234859))) (node (node (lf 9731956875) (lf 100617260679318) (lf 1925227) (lf 286750)) (node (lf 6789122479188201341064) (lf 1441187618913452064) (lf 1693419988130136120) (lf 138550948364346)) (node (lf 10773348927599370633250) (lf 62128917192777) (lf 3309875) (lf 15704391786)) (node (lf 11812552870) (lf 1558296054712647754) (lf 3424627) (lf 11812552870))) (node (node (lf 7674638256168252833928) (lf 136901614297257) (lf 130307900154029) (lf 16912449566)) (node (lf 102814874558603) (lf 15436677319) (lf 139104664527037) (lf 15435874371)) (node (lf 15503646887) (lf 16242082003) (lf 3506497) (lf 15503646887)) (node (lf 63225610002451) (lf 139103053717661) (lf 3416479) (lf 63225610002451))))) (node (node (node (node (lf 1204363) (lf 133602945179827) (lf 53332555800609) (lf 9663922192)) (node (lf 1812127763) (lf 1116994424628740264) (lf 925799) (lf 524323)) (node (lf 1286173) (lf 7047094345) (lf 1139544861982818492) (lf 16912449603)) (node (lf 3825606697) (lf 6241820755) (lf 3227973) (lf 3825606697))) (node (node (lf 109962438246537) (lf 3825639445) (lf 1908965) (lf 10201071640)) (node (lf 10182981059645553156114) (lf 103366643761306) (lf 134156727894226) (lf 16912769148)) (node (lf 35736342749213) (lf 5436448843) (lf 3178773) (lf 917594)) (node (lf 102815948431499) (lf 16443416725) (lf 3490135) (lf 102815948431499))) (node (node (lf 13624369291) (lf 1396146674501828630) (lf 127008761233574) (lf 10469507100)) (node (lf 47832447049751) (lf 139100906021045) (lf 139104933028053) (lf 12482797626)) (node (lf 10805772432) (lf 14832738445) (lf 3260709) (lf 16241279077)) (node (lf 7315234829) (lf 66526963769429) (lf 3514795) (lf 7315234829))) (node (node (lf 44531361898509) (lf 66524816023607) (lf 130307900334283) (lf 548894)) (node (lf 1269787) (lf 680003) (lf 136905641107641) (lf 827456)) (node (lf 1482921) (lf 114912656949392) (lf 3522871) (lf 16643981424)) (node (lf 62126769446957) (lf 53332555817045) (lf 3342709) (lf 62126769446957)))) (node (node (node (lf 1006706695) (lf 102816619585683) (lf 1585320401054597152) (lf 9664413712)) (node (lf 5570453523) (lf 1531963) (lf 7584161873) (lf 737315)) (node (lf 121508719730829) (lf 14564270279) (lf 3227907) (lf 1876054)) (node (lf 12416524455) (lf 5973385237) (lf 3162439) (lf 12416524455))) (node (node (lf 5033271307) (lf 7852171285) (lf 7047274595) (lf 10201333784)) (node (lf 117108525703317) (lf 35738222026797) (lf 2007157) (lf 12214517814)) (node (lf 53328528793625) (lf 7315529805) (lf 3490073) (lf 827488)) (node (lf 15772115115) (lf 1540279456911376406) (lf 3391835) (lf 15772115115))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 66528037642313) (lf 10469769244)) (node (lf 12215050386) (lf 139100905971869) (lf 9150688575524852891828) (lf 12483076154)) (node (lf 811043) (lf 13624729743) (lf 3309863) (lf 16912449637)) (node (lf 12685025453) (lf 103972048106303450790821912) (lf 3342691) (lf 12685025453))) (node (node (lf 114910844559497) (lf 35737953443865) (lf 129758144512170) (lf 827422)) (node (lf 32437673615379) (lf 1679561) (lf 136904768684216) (lf 917568)) (node (lf 1876149) (lf 63228026200147) (lf 3506491) (lf 138555109113976)) (node (lf 11216124826914660876304) (lf 68725718605901) (lf 3449251) (lf 11216124826914660876304)))) (node (node (node (lf 2617368583) (lf 6863008549520194945170) (lf 1053968771944571042) (lf 133050571571216)) (node (lf 14161191059) (lf 1414163272302936090) (lf 64329148424243) (lf 15436374118)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 3350935) (lf 16241279062)) (node (lf 15637815465) (lf 14832804051) (lf 3260747) (lf 15637815465))) (node (node (lf 2885902347) (lf 12685090997) (lf 6913024039) (lf 128653061865496)) (node (lf 17044108140551) (lf 68723570860077) (lf 112434676543674628493180980) (lf 15369420854)) (node (lf 35736342732825) (lf 14027432139) (lf 3490077) (lf 917600)) (node (lf 1417261) (lf 66526426882133) (lf 3244381) (lf 1417261))) (node (node (lf 17043571204107) (lf 101167352135830) (lf 136904835670185) (lf 133051376877596)) (node (lf 84628054252200188107210760) (lf 1135011022027194524) (lf 66528305946681) (lf 12483166266)) (node (lf 1859747) (lf 1712209) (lf 3244337) (lf 133056342933606)) (node (lf 15906349229) (lf 119311240331416) (lf 3285391) (lf 15906349229))) (node (node (lf 7674638247921714299016) (lf 101717107974297) (lf 110016382146554406048989228) (lf 917534)) (node (lf 50031738740763) (lf 1630279) (lf 1711436585663037500) (lf 704579)) (node (lf 12282306727) (lf 102158438002440724053245970) (lf 3375425) (lf 12282306727)) (node (lf 1466419) (lf 68725987057693) (lf 3219847) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 8929061901273685835922) (lf 860261) (lf 10200834072)) (node (lf 12013756563) (lf 102816351084699) (lf 1666395090623021106) (lf 16241680498)) (node (lf 1288047087694561294) (lf 15772262603) (lf 3383707) (lf 827482)) (node (lf 10994736873683535806474) (lf 16443449557) (lf 3342675) (lf 10994736873683535806474))) (node (node (lf 13624254603) (lf 9002857885867424759956) (lf 127008828350631) (lf 138548666662936)) (node (lf 30238650327059) (lf 68723839311917) (lf 136905641320629) (lf 133053121708086)) (node (lf 53330676293649) (lf 14832771277) (lf 3490079) (lf 15436914790)) (node (lf 4094042157) (lf 53332287348761) (lf 3375457) (lf 4094042157))) (node (node (lf 9731956875) (lf 1515577) (lf 7315742819) (lf 1335326)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 1693419987324829752) (lf 548928)) (node (lf 1384611) (lf 62128917192721) (lf 3359031) (lf 133056611369066)) (node (lf 11812552846) (lf 1558296054712647706) (lf 3506547) (lf 11812552846))) (node (node (lf 1204243) (lf 136901614297241) (lf 139104127393965) (lf 12214255651)) (node (lf 85772310036618) (lf 1646665) (lf 139104597410012) (lf 15704342595)) (node (lf 1035927981128999074) (lf 14228807826) (lf 3522881) (lf 1035927981128999074)) (node (lf 92487031301390908245950482) (lf 139103053652125) (lf 3506557) (lf 92487031301390908245950482))))) (node (node (node (node (lf 1335435) (lf 102816485367955) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 5570224147) (lf 1116994424628740248) (lf 876647) (lf 1335360)) (node (lf 85837127663781805736280084) (lf 5436416009) (lf 3162371) (lf 737366)) (node (lf 3288670217) (lf 7852433491) (lf 3260741) (lf 3288670217))) (node (node (lf 109962438312073) (lf 7852204085) (lf 1941733) (lf 10201096216)) (node (lf 86321931657363) (lf 102816283967642) (lf 134156727894194) (lf 102266795671606)) (node (lf 53328528793629) (lf 6241755211) (lf 3277077) (lf 16241279066)) (node (lf 129205167038635) (lf 48934106587159) (lf 3539287) (lf 129205167038635))) (node (node (lf 13624500363) (lf 1396146674501730326) (lf 1908841) (lf 10469531676)) (node (lf 100615582834835) (lf 103916399599773) (lf 139104933028021) (lf 12482953274)) (node (lf 319523) (lf 15906480269) (lf 3309861) (lf 16242221170)) (node (lf 11879686315) (lf 53332287332377) (lf 3539297) (lf 11879686315))) (node (node (lf 44533509398543) (lf 66524279136281) (lf 130307900334251) (lf 704542)) (node (lf 32437673631771) (lf 811075) (lf 136905574121688) (lf 1876032)) (node (lf 1876137) (lf 1728595) (lf 3359035) (lf 16912449648)) (node (lf 35737416572945) (lf 53332555817037) (lf 3252619) (lf 35737416572945)))) (node (node (node (lf 2617319431) (lf 133603213631667) (lf 1859683) (lf 9664462864)) (node (lf 10134659219) (lf 33539064487963) (lf 7584161841) (lf 1335386)) (node (lf 6936696433977169445004) (lf 15638012103) (lf 3285391) (lf 15435874390)) (node (lf 11342766217) (lf 6241820693) (lf 3293511) (lf 11342766217))) (node (node (lf 1812062219) (lf 12416622771) (lf 7047274567) (lf 10201374744)) (node (lf 954862087519248530) (lf 35738222026781) (lf 68727597867123) (lf 12214550582)) (node (lf 35736342749201) (lf 5436448781) (lf 3522841) (lf 1876064)) (node (lf 15771984011) (lf 1540278906820018198) (lf 3440987) (lf 15771984011))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 108807456308923179341512744) (lf 126454307012636)) (node (lf 1253401) (lf 139100905906333) (lf 9298262528114529304756) (lf 15369453626)) (node (lf 1368227) (lf 1663119) (lf 3244331) (lf 16913309820)) (node (lf 11879686285) (lf 136903762026649) (lf 3309929) (lf 11879686285))) (node (node (lf 114910844690577) (lf 66524816023593) (lf 129758144315562) (lf 1875998)) (node (lf 50029859659795) (lf 1745097) (lf 2072701) (lf 16241279040)) (node (lf 1026919682631073954) (lf 63228026216531) (lf 3522875) (lf 1026919682631073954)) (node (lf 11879686289) (lf 68725718605853) (lf 3506553) (lf 11879686289)))) (node (node (node (lf 4764852231) (lf 8929061901273753084066) (lf 1089997568963535010) (lf 136349106503696)) (node (lf 10403111059) (lf 1414162721943142426) (lf 1666395641519816786) (lf 15704809578)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 3449251) (lf 16643981398)) (node (lf 15637881001) (lf 16443416787) (lf 3342667) (lf 15637881001))) (node (node (lf 5033385995) (lf 12416622741) (lf 6912794663) (lf 10201464856)) (node (lf 30238650343447) (lf 68723570860061) (lf 112434676557187076642734132) (lf 126456051843126)) (node (lf 53328528777241) (lf 14832738507) (lf 3359007) (lf 16241279072)) (node (lf 3288703019) (lf 48934106603545) (lf 3277149) (lf 3288703019))) (node (node (lf 17043571204103) (lf 828762948696850582) (lf 1049465172316979368) (lf 136349911810076)) (node (lf 84628054252200188107194376) (lf 35738222010417) (lf 1693419988130267224) (lf 133053390143546)) (node (lf 368681) (lf 62128917192781) (lf 3162419) (lf 136354877866086)) (node (lf 15906218125) (lf 51133398278171) (lf 3359091) (lf 15906218125))) (node (node (lf 7674638256168252850316) (lf 136901614297269) (lf 139104127639757) (lf 16241279006)) (node (lf 85232590957988797898440714) (lf 12027736542807803314182) (lf 1711436585662906428) (lf 737347)) (node (lf 15503532199) (lf 102158438020455122562727954) (lf 3408193) (lf 15503532199)) (node (lf 32439284424723) (lf 105181121517887267174711324) (lf 3375485) (lf 32439284424723)))) (node (node (node (lf 9740205152083120300038) (lf 1482805) (lf 893029) (lf 10939990040)) (node (lf 14161240211) (lf 846779546229620890) (lf 134706483716275) (lf 16643981347)) (node (lf 1288046537603203086) (lf 13758980235) (lf 3260681) (lf 1876058)) (node (lf 12550774955) (lf 14564368533) (lf 3359063) (lf 12550774955))) (node (node (lf 10403045515) (lf 1499191) (lf 127558852821190) (lf 10469228572)) (node (lf 47830836371475) (lf 68723839311901) (lf 139104664576213) (lf 136351656640566)) (node (lf 88521223381137) (lf 15906513101) (lf 3522847) (lf 15705350250)) (node (lf 3288702989) (lf 66526426882121) (lf 3408225) (lf 3288702989))) (node (node (lf 1187983) (lf 35737953558581) (lf 7315742795) (lf 12214255646)) (node (lf 7969822190145161576596) (lf 1441187618644951072) (lf 13872496542763149099064) (lf 704576)) (node (lf 1417379) (lf 12396716465226405969936) (lf 3408183) (lf 136355146301546)) (node (lf 11812520078) (lf 1558296054712582170) (lf 3539315) (lf 11812520078))) (node (node (lf 1812111379) (lf 136901614280857) (lf 1067481769849749676) (lf 12215148598)) (node (lf 102265051635858) (lf 5436416071) (lf 139104597409980) (lf 917571)) (node (lf 1384489) (lf 16242073746) (lf 3547567) (lf 1384489)) (node (lf 92487031319405306755432466) (lf 138553297895628) (lf 3539325) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1335443) (lf 133603213615283) (lf 1585320401323098144) (lf 9664200720)) (node (lf 3422773267) (lf 1116994424628641944) (lf 7584194641) (lf 704547)) (node (lf 85837127663781805736280076) (lf 7047159881) (lf 3187075) (lf 786518)) (node (lf 7046832169) (lf 6241853525) (lf 3293509) (lf 7046832169))) (node (node (lf 1138699) (lf 4094074901) (lf 2007269) (lf 10201251864)) (node (lf 99516071190675) (lf 1548349) (lf 134156727763122) (lf 12214337590)) (node (lf 18144022437905) (lf 7315497035) (lf 3375385) (lf 16643981402)) (node (lf 129204227498123) (lf 1540279456911474758) (lf 3293529) (lf 129204227498123))) (node (node (lf 7453250302387237781643) (lf 1396146124410372118) (lf 66527500755017) (lf 10469687324)) (node (lf 10201784466) (lf 139100906021037) (lf 136905641074869) (lf 12482986042)) (node (lf 352291) (lf 1712331) (lf 3326245) (lf 16643981413)) (node (lf 12684992683) (lf 66526963769417) (lf 3162467) (lf 12684992683))) (node (node (lf 79724190736521) (lf 35737953542169) (lf 130307900137643) (lf 737310)) (node (lf 50029859676187) (lf 630857) (lf 136905574121656) (lf 15435874368)) (node (lf 1482925) (lf 50033618231379) (lf 3391803) (lf 136355683172466)) (node (lf 62126769446953) (lf 68725987057755) (lf 3375481) (lf 62126769446953)))) (node (node (node (lf 4764803079) (lf 133602945163411) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 10403094675) (lf 1414163272303001642) (lf 7583965233) (lf 786467)) (node (lf 8117288054694580748428) (lf 14564335817) (lf 3293443) (lf 15704342614)) (node (lf 15637749927) (lf 7852433429) (lf 3342663) (lf 15637749927))) (node (node (lf 2885804043) (lf 12685058227) (lf 7047274535) (lf 15369175064)) (node (lf 1237015) (lf 68723839311931) (lf 66528306159701) (lf 12214599734)) (node (lf 53328528793617) (lf 7315628109) (lf 3244315) (lf 15435874400)) (node (lf 129205167022219) (lf 1777753) (lf 3490139) (lf 129205167022219))) (node (node (lf 918828891648401546) (lf 100617327796375) (lf 136904835915977) (lf 128653330300956)) (node (lf 48932092846103) (lf 851282596235411612) (lf 9298276040562678857908) (lf 126456320278586)) (node (lf 1400995) (lf 1630351) (lf 3309867) (lf 128658296356966)) (node (lf 15906250925) (lf 136903761928345) (lf 3244397) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 66524816023577) (lf 129207784521898) (lf 15435874334)) (node (lf 32437673615371) (lf 1745101) (lf 68727329235005) (lf 16643981376)) (node (lf 1368103) (lf 50033618214931) (lf 3277117) (lf 1368103)) (node (lf 11879653521) (lf 68725987057749) (lf 3539321) (lf 11879653521)))) (node (node (node (lf 2617434119) (lf 8929043885775664726162) (lf 1089999767986790562) (lf 85772107743256)) (node (lf 12013723795) (lf 103916399648939) (lf 1666395641519816754) (lf 917539)) (node (lf 1288047087694594070) (lf 1663051) (lf 3514795) (lf 16912449622)) (node (lf 15637749897) (lf 14295916693) (lf 3211601) (lf 15637749897))) (node (node (lf 5033517067) (lf 16443187381) (lf 128108608643271) (lf 133051108442136)) (node (lf 47830836387863) (lf 68723839311925) (lf 139104933028083) (lf 128655075131446)) (node (lf 53330676293661) (lf 15906480331) (lf 3408159) (lf 16643981408)) (node (lf 4094009387) (lf 53332287348809) (lf 3342685) (lf 4094009387))) (node (node (lf 1215980696489771014) (lf 101167352037526) (lf 1117020815994978472) (lf 138548935098396)) (node (lf 101715631349911) (lf 1441187618913452080) (lf 1693419988130267192) (lf 136351925076026)) (node (lf 434221) (lf 53331750395921) (lf 3277107) (lf 138553901154406)) (node (lf 11879637135) (lf 51133398212635) (lf 3391859) (lf 11879637135))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 139104127639725) (lf 16643981342)) (node (lf 102814874558611) (lf 15503794375) (lf 1711436585126035516) (lf 786499)) (node (lf 127005875314855) (lf 133604958691475) (lf 3440961) (lf 127005875314855)) (node (lf 63225878470707) (lf 105181121531399715324264476) (lf 3391869) (lf 63225878470707)))) (node (node (node (lf 92919001391241) (lf 4094074931) (lf 958565) (lf 100065759117336)) (node (lf 14161436819) (lf 103366643826858) (lf 134706483585203) (lf 16644333688)) (node (lf 1318945) (lf 15772246155) (lf 3211535) (lf 15435874394)) (node (lf 11611234443) (lf 16443482325) (lf 3408215) (lf 11611234443))) (node (node (lf 11476787339) (lf 11437233557518980268054) (lf 127558852821158) (lf 100066027552796)) (node (lf 30238650327047) (lf 95509714816837451367415836) (lf 139104664576181) (lf 138550679928886)) (node (lf 10805805208) (lf 14027432077) (lf 3178789) (lf 917605)) (node (lf 7315267629) (lf 48934106505241) (lf 3440993) (lf 7315267629))) (node (node (lf 1171595) (lf 35737953558569) (lf 7181459531) (lf 12482723870)) (node (lf 7969822190145161576584) (lf 581699) (lf 136905641238745) (lf 737344)) (node (lf 1482915) (lf 14027432081) (lf 3424567) (lf 138554169589866)) (node (lf 11409866894) (lf 1558295504352788506) (lf 3277173) (lf 11409866894))) (node (node (lf 3422724115) (lf 136901614182553) (lf 1135037413527748780) (lf 12482723875)) (node (lf 102265051635850) (lf 7047028807) (lf 139104597278908) (lf 16241279043)) (node (lf 3288670247) (lf 1744981) (lf 3178821) (lf 3288670247)) (node (lf 102816619602099) (lf 121510263619740) (lf 3383707) (lf 102816619602099))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14d23b6c30f05e1 0x1dc62b9876f8bfe 0x17fc2b94773822e 0x45c3b882da8eeb) (w 0x1de607981168eef 0x1c9c33b86d70262 0x15ee28c857a8ef7 0x14ec16e85170af1)) (q (w 0x1dfe07182a08efb 0x15dc3c0c5eb0bd1 0x1e16208843c8f07 0x16fa3c3c4830e5d) (w 0x17a62f487898bd6 0x19ba3c5c1310815 0x1dbc2dd478d8906 0x1e462ff85e68f1f))) (q (q (w 0x15923c9c4830ec5 0xd6c30745658bfe 0xd6c30147958ea2 0x16e42a247978ce6) (w 0xba43ccc1590b0e 0x1e763c387328f37 0x156a3cfc4830e19 0x10443cf47918f22)) (q (w 0x1e8e12d82528f43 0x1db23d2c18f08ad 0xd8417843338666 0x83c129436186be) (w 0x120c3aa47a7818a 0x14f23d5c7630f53 0x6ac0ef453d8a32 0x1c8c1f486508f5b)))) (q (q (q (w 0x1ec606187788f5f 0xab432847b38262 0x1ede24187328f6b 0x1b4a3dcc1ab0cbd) (w 0x5ea3ddc6cf0906 0x1ef60ed81df0312 0x1b9a3dfc0af04a5 0x1d423e0c6eb0906)) (q (w 0x4623e1c481090a 0x1f1e09887c581e6 0x1836098812d0c19 0x223e4c4810da5) (w 0x15523e5c1510422 0x7ec29f85558be2 0x98c12047cd82b2 0x1f4615782d68f9f))) (q (q (w 0x1dfa3e9c237099d 0x2d408d477f854e 0x8b410947d58256 0x71c0e484fc8faf) (w 0x1f6e2b285728fb3 0x4c415782d9051e 0x1f7e0bc843e8fbb 0x46a3f0c4b7094d)) (q (w 0x16f23f1c2db0ee2 0xa823f2c5f70bf2 0x1a2400447e78592 0x1fae28d85f48fd3) (w 0x15e43f6c5c30b81 0x157a3f8c4090fdf 0x1fac29a45158a2a 0x157e3c784088a6b))))) (q (q (q (q (w 0x1fae2fb85f90ae9 0x17fc2d447f385b6 0x15aa3fbc5bb0feb 0x17e42b347f98a2e) (w 0x16ba3fdc5370acf 0x1a3400447f98ff2 0x1ff63fa85f48d1b 0x223ffc7f105b5)) (q (w 0x1a4400446858d0a 0x1a0634080088d23 0xb6a400c17903b1 0xc07e48038fde) (w 0x17fc2ad40fd81fe 0x156e3c184d881ff 0x15ca402c57b05b5 0x7cc148480781fe))) (q (q (w 0x202e28b85609013 0x13ea406c53b048a 0x1682407c425084e 0x204e29c88118bd6) (w 0x17fc2ce48158756 0x14e240cc5e7102f 0x254065481b8a2a 0x19f633e8008903b)) (q (w 0x1b7435582630e29 0x20860bc8258903f 0x1abc35583b90d79 0x209640b85ba9047) (w 0x14ea2fbc5f90bed 0x63c0b645178a2e 0x16763ba859c8a77 0x1abc37082630e6d)))) (q (q (q (w 0x7f42868556904f 0x1a240b6450d8a86 0x15fc17445578e16 0x1d34351816c8d13) (w 0x56428985468d47 0xba411187988a27 0x6a402f81de8447 0x1d3601e81de8a8f)) (q (w 0xa7c04d82490012 0x13a23ccc19d0546 0x12ec29d4829896e 0x53427484eb084e) (w 0x20ae21384a48a77 0x10414f482d8842 0x20c60d581d8905f 0x1292419c1ab08d9))) (q (q (w 0x10442354835896e 0x20e62fc85aa906f 0x20f61ed883b8b3e 0xf6a41fc4110951) (w 0x12dc272484186da 0x211640a811a9087 0x19cc423c4810ce1 0x212e0bc81de9093)) (q (w 0x213615782ad0cad 0x213e32982ad0da9 0xa8a428c77d0235 0x1c623a6c1a90e9a) (w 0x128a429c64b01ce 0x1d6242ac421084e 0x139a3acc4850906 0x1c6242bc423084e)))))) (q (q (q (q (q (w 0x2166325873907da 0x216e0e381d308d9 0x2176212833d08fd 0x217e17682ef06c5) (w 0xa1614381630509 0x1752143c5eb0bb1 0x1fac16c45d98bfe 0x17e42ae45ff89ea)) (q (w 0x8cc15048618bae 0x1f6c1484863845a 0x1412433c2d910cb 0x429f88698be2) (w 0x12bc26c486b82b2 0x21b61e484d8895f 0x125a2ebc5f90bad 0x2b228dc51b0baa))) (q (q (w 0xc4c01145d5873a 0x141c282800090df 0x7740e281b08a0b 0x53c0ef450783be) (w 0x141e2838871829a 0x21ce13082630c71 0x1a923edc7db0525 0x14642b6487584c2)) (q (w 0x15b625684f48a33 0x1052436c26510d9 0x11ba20ac1530842 0x76a43bc0410086) (w 0xa9c27f48798356 0x98c330487b8956 0x201e403824290fb 0x21fe280823909f5)))) (q (q (q (w 0x22060e381cb03b5 0xa42441c18903b5 0x17c42cc488583ee 0x12ac26c45998afe) (w 0x16462f88590910f 0x912444c44509b5 0x994377488b82de 0x223e15a8642911b)) (q (w 0x7c2448c39905e1 0x72c167489382ce 0x13ac11b84cc912b 0xf0426c489789ca) (w 0x2244dc4ad1133 0x21a42bf461d8c3a 0x222bfc2e90002 0x109c44b415b82b6))) (q (q (w 0x83412c486989ca 0x227610682a4912f 0x104a44fc39b09f5 0x200c20344138842) (w 0x22861ad840a9007 0x13a2451c39f0945 0x562452c4e5032a 0x204c1d4450d8a1a)) (q (w 0x22a63c78406914f 0x2dc08b48ab822e 0x22be10684a8915b 0x14da458c20104a5) (w 0x104425148b38bf2 0x22de3fd8292916b 0x46a45cc0e5115a 0xb6245dc2431036))))) (q (q (q (q (w 0x156c16c48bd857a 0x16ae45985aa8ab7 0x22ce07983dd0ef2 0x5d4004819f02d9) (w 0x8c411c829e917f 0x230e3c7840a9183 0x39408b48c58232 0x2dc1dd8814918f)) (q (w 0xf9c1ee48c9915a 0x220e44181de9197 0x23361ed87f7080d 0x16bc24a85c30bb5) (w 0x14442b88594919f 0x11ba468c0010632 0x202c2d148d3863e 0x235615382a29017))) (q (q (w 0x90a46bc1f30485 0x236608b881b9036 0x16862d08789080d 0x1e261d488130235) (w 0x45a461c8c3022d 0x236e0618815902a 0xb4a46ec049008d 0x162417448df90b6)) (q (w 0x23863f284f08b13 0x22f22d1c5c30b45 0x158a471c5c50af6 0x17ec27b45638afa) (w 0xd422e0c5c10b86 0x30c08b45fb85f2 0x161c2dc85e091cb 0x94a473c2e90966)))) (q (q (q (w 0x62c27548e98132 0x10fa475c451087e 0x23be22888ed82ee 0x23c625d82030949) (w 0x110a2c1c58305d1 0xa823d2c43d0f4a 0x12dc27d48f38472 0x23de0c7845491eb)) (q (w 0x23e625d8203094d 0xba247dc0f307b9 0x8c426745878b0e 0xba247ec4a30952) (w 0x170c2d745998b32 0x16a63ba85a88b5f 0x101a3bac0c30485 0x38c15248e391c6))) (q (q (w 0x104e0a9841291ff 0x132a10cc1510431 0x109c26644cb884e 0x105e0a98416899b) (w 0x6c210bc151042d 0x5340bd41b1829e 0x86e0a8821a82f7 0x84a10ac1510429)) (q (w 0x109c3e9421382a2 0x133e21384ce8fa7 0x115223ec42508f9 0x108c22b44558846) (w 0x11fe212847e88af 0x66a3ebc1510fad 0x106c226419b828e 0x12ce20f84b2889b))))))) (q (q (q (q (q (q (w 0x12d218cc2e10631 0x107c25844b5883e 0x7f60a481fc8963 0x11ca0fdc14903f5) (w 0xb8c1ba4473883a 0xdc6171837086eb 0x5c21b9c2e306e5 0xb7c17a4145828a)) (q (w 0xbd60a5840e82e3 0x1f32207c8710f79 0x53c45f47bd8292 0x21c617088d08f9b) (w 0x23ccc15d0f31 0x1444000450f8a1e 0x142628480008a23 0x562000c50b0001))) (q (q (w 0x15040ac450b8a7e 0x15062a181588a7f 0xba20acc54502b1 0x161417445438b02) (w 0x14c62fc853085d3 0x14aa294c5eb0a51 0x170c299452b8b86 0x14b62be852c8a67)) (q (w 0x162a2a2c5f10b8d 0x17c42a4457d8be2 0x14262f985088a93 0x22a1c5f30a85) (w 0x179429f40018bca 0x16062f285828a7f 0x164a28ec5d30a39 0x174c2a045838ba6)))) (q (q (q (w 0xba62e982e88a83 0x169a2c2c5b90b19 0x16e4287458b8b72 0x161e2dc85868a1f) (w 0x14422a8c5710aa1 0x53400445118ae2 0x57e0af8008829b 0x220a9c1530011)) (q (w 0x544004414f829e 0x5760ae800882a3 0x222b8c65b0011 0x1a6c004458d8d26) (w 0x169e34c80088b27 0x222dcc69f0011 0x140b640098d2a 0x1e003816c800b))) (q (q (w 0x5b620c82e505e9 0x22e217ac421082d 0x4ac46444178242 0x171e2b382908b87) (w 0xb622e9c00502a1 0x11243cd45e5855a 0x16ac08c4447888e 0x156628785588893)) (q (w 0x17ae26c88190751 0x136a2e3c5c70a6d 0x39c47245f18f02 0x17e61c988a28be7) (w 0x196e25283950951 0xf7a349c83b07bd 0x74c23e46958b56 0x1ff41ee469989fe))))) (q (q (q (q (w 0xfb4074869b89ee 0x27c1bd42b5856a 0x13dc29a81188d3f 0x228e0f082da8a6b) (w 0x1e0e16e878309b5 0x1e8a45cc365094d 0x9ac3de47a383e6 0x12ac153855a8f7b)) (q (w 0x23263fe83da917f 0x2dc1ed883b0751 0x17aa468c36d0782 0x16ac1ed45eb8172) (w 0x232646484f49203 0xb62481c49307b5 0x1fcc27a49058ee2 0x241e16484fe8fe7))) (q (q (w 0x11bc484c1c908fd 0x243605c83a89217 0x17aa3dfc1f30f7d 0x2dc1d445eb84ca) (w 0xb6443d84d8921f 0x169440b857b0bce 0x11cc2c385d09223 0x125248ac1c11227)) (q (w 0x1a6427d49178862 0x13a248cc4c30d33 0xf6a48dc25b0956 0x132a48ec0e707da) (w 0x233c1ec491f8472 0x13ec48f8500919f 0xdce2cc8372923f 0xfe61fc83fb05e1)))) (q (q (q (w 0xb6244fc399113d 0x17dc27849218272 0x173e2e784729247 0xf6a492c2310541) (w 0x23f2493c0e306ca 0x104423449298822 0x136c11284b29257 0x12fc25244b389aa)) (q (w 0x24be0bb8256925b 0x24c62c085b307e9 0x125c24a808b06e1 0xdc63f284068117) (w 0x1fbc20347e589ea 0x1664045493385b2 0x110c186843e8117 0xa8c1178216861b))) (q (q (w 0x157c08b4599854a 0x24d607c82a28abf 0x6941514937835e 0x24ee10682509273) (w 0x11a423783411211 0x14fc2a6819a9213 0x17062e084088a9b 0x96412b822d0431)) (q (w 0x24fe1d784e8927b 0xbc24a0c44f0879 0x1db24a1c3cf079a 0xb6219dc3990676) (w 0x1db615784f51236 0x246e23b885b0a01 0x2516280847505e1 0xb6a4a3c2af05b1)))))) (q (q (q (q (q (w 0x9d42734949855e 0xb1c280494b898a 0xb0c27f494d88ee 0x26c10b494f898a) (w 0x96210bc29f0546 0x9d427449518416 0xb040ff82a092a7 0x11dc166850092ab)) (q (w 0x256613c84ea92af 0xf724adc2af1005 0x12ec4a9495d8fee 0x257e0e984fe92a7) (w 0x13a24b0c0b5022d 0x834150496384f6 0x12ec10384a692cb 0x128c34f84a492cf))) (q (q (w 0x25a60c984548d3f 0x21c42c782e702e1 0x6401a80830a22 0xea41d383d907b6) (w 0xb9e0bf879a8107 0x163e34485910631 0x12d22c8c41508d1 0x5b424a849b0442)) (q (w 0x161c2ef85c912d7 0xeec486496d85d2 0x246648c82f0921b 0x23ca4b7c0350b1d) (w 0x640b848f38462 0x20a00cc3a9074e 0x10a42c8408386da 0x123416e4171862e)))) (q (q (q (w 0x17a4203459189b6 0x78c0f385128bd3 0x25c6249824283c7 0xf624b9c0c30235) (w 0x11641b6808302e2 0xbc20b8c7f5102e 0x1784258497586ee 0xcd444849778b0e)) (q (w 0x25e62228440866b 0x8a6114838912ed 0x13c21c4c4b90945 0x1412114c4f70452) (w 0xf424bdc50b010e 0xa921e8c2eb05de 0x1fd4041497d8422 0x20e20385bb102e))) (q (q (w 0x20a224c44907b5 0x5c42dd497f8906 0x161c2f04171880e 0x260e1dc840a9303) (w 0x11024c2c2a705b5 0x15f400c49878312 0x168c2ed457d8d12 0x25b64b6857d1313)) (q (w 0x262e228827f09d5 0xea24a0c2f71281 0xdb41d3498d86da 0x2646256855a931f) (w 0x1e224c9c7cb0541 0xeb24cac0b706da 0xa4a4cbc3d91076 0x131427449998ff2))))) (q (q (q (q (w 0x267626284fe9337 0x13fa4cfc0b51175 0x73c27e49a1897e 0x139c1cd84cc9347) (w 0x1e9620887a4934b 0x1fca4d3c0990299 0xb2431f47f3895a 0x26a61f383e90d7e)) (q (w 0x1ae24adc3e712b5 0xc7c4d5c6b70902 0x26be0d6846c935b 0x1ad44d8c4830d71) (w 0x26d60d482a29367 0x6f4196838b0445 0x41608381050306 0x1af2111c3f311c5))) (q (q (w 0x6ac152438b84de 0xf9c3f8894891c7 0x26e6208846e936f 0xa4c4ddc19903b5) (w 0x26f62e281e10a32 0x26fe1e4826f1265 0x270607580ef0a21 0xadc16c822509e9)) (q (w 0xabc3ed8948844b 0x271602e88789387 0xb624e3c1310d4d 0xa92133c2a904ce) (w 0x19f24e4c2a3045e 0x272e3598007000a 0x15f24e6c3e70d59 0xdb41f183e5102e)))) (q (q (q (w 0x228435586ad0b76 0x17432e8605025e 0x15f624186b10d52 0xf8c1f284d112d9) (w 0x1aac356891f06da 0x1aa42be835108c6 0x1adc24183e10d62 0x10f435d86bf0902)) (q (w 0x120435a86b70f0a 0xebc4e686b90906 0xc2c18882fb05da 0x20c356457d861e) (w 0x4bc33d86a90d56 0x116432e805d0c0a 0x247e35a87850d76 0x1aac35689c702e1))) (q (q (w 0x247c1a884630cba 0x19ec35487850d76 0x10f42be830f075e 0x26ac35a830b0622) (w 0x23320b8c6af1362 0xe44251446387d2 0x137c34f457d8736 0x1e1420887a50afa)) (q (w 0x1a941648500923f 0x1afc31f87c508ea 0xf841f383e90a7a 0x4bc205897f0b8a) (w 0x1ab4357860506b6 0x14402e865d0d56 0x19ec354831b06a2 0x26a4352496d88b2)))))))) (q (q (q (q (q (q (q (w 0x14f435f87c509fe 0x22844bf85c507ce 0x14402e8605025e 0x1abc32e867b0d52) (w 0x220c4e549cd8d56 0x13fc4ab84670596 0xfa435f863f113e 0x1ab41cd839907ce)) (q (w 0x273c4e3897e939f 0x1abc35589cd06a2 0x116433d86a90cba 0xbc4356839b0732) (w 0x1ad448f86bb12da 0x1acc0b883af0906 0xa8a48fc6b91356 0x1054237496d8356))) (q (q (w 0x2736208857c92ff 0xa9c16584170c7d 0x272c1e684ff0c3e 0x7240cc845708fe) (w 0x110c234846f031e 0x247c19d8171087a 0xe6c177865d0d66 0x171440286a6882f)) (q (w 0x271c0ed840b03c2 0x227c27f8465054e 0x1acc19d8353075e 0x1fdc1ed48058736) (w 0x201435f4405880a 0x3cc20b840507ce 0x273435d836d06a6 0xd1c1a489b10d6a)))) (q (q (q (w 0xebc48f865d0d5e 0x201423f44058d56 0x76c237836303da 0x101435281ab1066) (w 0xbbc357865d02e2 0xd1e48f8349068e 0x2f41b6887107bd 0x15449586ab0d76)) (q (w 0x1f143bc80f300a6 0x20cc29e87f50d4a 0x228435a85c50b76 0x1ae43028483025e) (w 0xccc190833d06be 0xebc33d86b305e2 0x197422c891f02e2 0x1de202ac6af068e))) (q (q (w 0x1a94199c36d114e 0x26ac02a86ac867b 0xd1e1c8837a80ab 0x11bc02a843b03bd) (w 0x120435a86b7035a 0xd2602f86b90906 0x1a4a1afc22f09fd 0x26b41a4436386da)) (q (w 0x12ac28186be8693 0x125415383e107ce 0x20e42eb829307b6 0xdb42d2859f0a32) (w 0x1ab435780f3131e 0x103435d81990d4a 0x11a4495846d1066 0x101632e86ab05e6))))) (q (q (q (q (w 0x77a20bc59d1291 0x10ee232843b069e 0x16764c7836d1079 0x12ec21f8175000d) (w 0x167435d869f09be 0x1abc1e880f307ce 0xbcc1d786b30d5a 0x15433e86ab05de)) (q (w 0x11bc0d586a50692 0x11e423a86bf0876 0x26cc18d865d080a 0x1e2a1e8c055075e) (w 0xc5c202443b904a 0xdb435783e707b2 0x1ab44c7859f1072 0x1afc02a82f3075e))) (q (q (w 0x5c41e882f1113e 0x101635d89b30d66 0xfac060803110e1 0xf7c08b811900f6) (w 0x38c08f867d0b3a 0x7540e98113022a 0x13b448e863f08fe 0xe6422c83490cf6)) (q (w 0x169429e836d073a 0x1ab44c7859f1072 0x1acc0b883d105e2 0x15417986bb075e) (w 0xfda1f5c6ab080a 0x3042da87790262 0xdc18c88710b06 0x16741ef8293064a)))) (q (q (q (w 0xb2435286a701e6 0x14f41b6867b0206 0x167c41c85a50a32 0x101615386bf131e) (w 0x39c2ce83e90d5d 0x19f403d84050c7e 0x1aac1f586bf09fe 0xd2402a82f3075e)) (q (w 0xe6c1cc837f08b2 0x5c41e882f10d5a 0x15632e86bb0d66 0xbc402a89cd1365) (w 0x1561e886b302e2 0x21120b8c2cb09fd 0x1544d54349816e 0xdfe0ba843e80ab))) (q (q (w 0xf621e8c2af1321 0xe9a1f5c4070fee 0x12ca202c3df1076 0x84415044b39302) (w 0xb2407b811089bf 0x167602e81dc8b07 0x19f649584111215 0x1a4e10384bb0949)) (q (w 0xa7a3fbc17503b1 0x13a402c2a30136 0x746087811103a2 0x125a41ec0e70231) (w 0x50c0e8484583ee 0x125443082448287 0x139427584ab04b6 0x229e04b815083a3)))))) (q (q (q (q (q (w 0x84a3edc7db05b5 0x242e25484a30462 0x95a2ccc1a90b31 0x5340ef491f82f2) (w 0xd0423f4981829e 0x271e1888440935b 0x13fc27e834107fd 0x273e0fb849887ff)) (q (w 0x21aa4e8c1f70481 0x11a4e9c2e50832 0x942023c1c903aa 0x275e12b89d5914e) (w 0x1b7a4ecc4a70e69 0xbdc4e349db84c2 0x277625b869e938f 0xb1c27e49df8afa))) (q (q (w 0x8b421185d308ee 0x13a445284e50fae 0x1294251809f13be 0xcdc23749df896e) (w 0x30c1d4433788d6 0x1984097860693c3 0x120c39d412f8dc2 0x15f434f49e38e82)) (q (w 0xa8c021815093cb 0x69423581d308de 0x1f5c452822d0ba6 0x108c252809f09d2) (w 0x279625189e509ca 0x164a4f3c0c31175 0x1a024f4c745000a 0x762340c6cd000a)))) (q (q (q (w 0x27ae002814f029a 0x76c0ec803d0299 0x1a06003868093db 0x27aa4f7c80513d9) (w 0x27bc15149eb800e 0x15c24f8c19d13df 0x19b4003866d000a 0x13f41cf84ca93e7)) (q (w 0x1400386848997 0x196c3e949f58dca 0x17a426c47d3894a 0xa940e382a08bd3) (w 0x27e6208844293ef 0xa7a4fdc411087d 0x62c0ec49fd8466 0x132c4a649ff8322))) (q (q (w 0x110a265c2c708ee 0xb1c10b494d85e6 0x280e1c9837a9403 0x28160ef81a10a0d) (w 0x684503c47708d5 0x67444082a29413 0x27f611689fc9417 0x28361f383e90cad)) (q (w 0x283e36483e90c81 0x283432483f30e51 0x283625b84fc87e7 0x3622d0c5a11319) (w 0x11f22eac0df0baa 0x6ac2374a118682 0x22e625588b89427 0x27fa1f9c3f310b1))))) (q (q (q (q (w 0x27425348598356 0x284427f4a1589be 0x6a40a74a1189fa 0x76402c814c942f) (w 0x23da50cca1703b6 0x286e27384e90622 0xe6c17688f709d5 0xa821cdca1b099a)) (q (w 0x8c411c88c10082 0x7240e781d8943b 0x77401f81b0943f 0x62c0b089ff1443) (w 0x10e40ec4a238322 0x289e2428670944b 0x1e12514c3e70ccd 0x27ca515c3110616))) (q (q (w 0x104425184bb02ea 0x28be228837e945b 0x28c620884bb13e6 0x28ce20882ef0d3d) (w 0x277c10188ef13e5 0x15c418f8a330cfa 0x104451884a5013e 0x15c418d897491df)) (q (w 0x23bc0e481a71256 0x15c20d3c2f70cda 0xcdc18f82f106ee 0x104433681a708de) (w 0x114421f41a785ee 0x24ac23c8a2d13e6 0x12e425d82f10636 0x104433681a70946)))) (q (q (q (w 0xef44b741a785ee 0xe9c1ec83db0766 0x13c42fa88170fea 0x199c089863d07da) (w 0x19943358663013a 0x12ac267823906ca 0x23f41bd80930d3e 0xd041a284750cf2)) (q (w 0xc8418d892b08e2 0x104422c866d05de 0x6b423740938cee 0xddc2b883b3863e) (w 0x44c31e43bd8822 0x11fc15a81d503a6 0x77215ac67908e2 0x27cc0ba843f0326))) (q (q (w 0x197c15a88370342 0xc7c2b887cb0136 0x199c33e83170696 0x128c26083a3097a) (w 0xbc42fc865b077a 0x19b417b81a70126 0x17aa049c2f30822 0xbac33e41a78782)) (q (w 0x15c215ac4bf08ae 0xef625184a5013e 0xad41de44bd8976 0x72423389f3097a) (w 0x1e142088443031e 0x19a215ac1ad0126 0x135a233c3d907ce 0x119c2d6878110fa))))))) (q (q (q (q (q (q (w 0x269c129865d0cce 0x12fc47e867906ca 0x12ac2608231046e 0x19b425e83bd0cee) (w 0x1e1422284110886 0x24ac18b81ad0126 0x6844f942b5856a 0x1044221818f056a)) (q (w 0x140215ac0930f0a 0xc7c2b843bd87c2 0x111620882b508de 0x119e17684b90f49) (w 0x119c47e844f05e1 0x82425189f308ee 0x110c0c7866d013e 0xcdc23580930f0a))) (q (q (w 0x11162228411056a 0x119e4f98477099d 0x119c0b384bf08fd 0x129432d82f1089e) (w 0xad42358337088a 0x24c3c28443031e 0x140a049c66d0822 0x18aa15ac3f9059a)) (q (w 0x1cda222c3b90782 0x119e22286390776 0x12f638383c90c4d 0x8c424f809f0431) (w 0x119c25e8714893f 0x17ae118825088cf 0x19f639883bb0c65 0x1e9631b83bb0e69)))) (q (q (q (w 0x86201fc03f03b1 0x23be12b8251012e 0x13a01fc03f03b9 0x262424d404f868a) (w 0x77247ec36d131a 0x25824b7c193031e 0x15442ca49618242 0x180c09d86688aa3)) (q (w 0x2a4070413b8c1a 0xab409b87fe8b2b 0x250c13e85948c1b 0xbac17783d28b2b) (w 0x1ffe21188f685d7 0x12f2097c13b025d 0x1c2e94445888a 0x52e0a589d2897b))) (q (q (w 0xdca265c1670995 0x107c4bb437385c6 0x163e170858e8ba7 0xad247bc8571435) (w 0x5ac2ca42b582d2 0x111e20d84468b2b 0x1662108c2111429 0x4e44df45998006)) (q (w 0x25de0e4847c92eb 0x1486000852100ad 0x1292340c6cd0d01 0x17fa267c65b099e) (w 0x67c0ae4989857a 0x26fe101820f13ea 0xc3621f830d08ad 0x275a22bc5f90d3d))))) (q (q (q (q (w 0x17c2b849d3829a 0x11ac19b847e942b 0x260600389809437 0x1d2400280070b71) (w 0x1c644c68706945b 0x1c5a519c7351463 0x27ba51ac713095a 0x25407d4a378356)) (q (w 0x24743fe84f49473 0x9618a80248ffb 0xa8218ac05d00e5 0x8343e94a3b812a) (w 0x28f61b684948fa7 0x1084002800702a5 0x29060bc830c947f 0x532521c1ff0979))) (q (q (w 0x15ba522c005000e 0x10c07d456f8a82 0x2632021c8050546 0xd6c2044a47816e) (w 0x292e106829e9493 0x2632526c1e30b11 0x7fc2664a4f8782 0xf44404a51841a)) (q (w 0xfa529c29f054a 0x82c14f4a558396 0x286c0e7846a94af 0x296e0c9830c94b3) (w 0x290a52ec17904a1 0x297e129825702ee 0x22e61ed88b909e9 0x28fa530c1f70485)))) (q (q (q (w 0x28fa531c9fd13fe 0x1872532c27504f2 0x18be3178005000e 0x1cf400380050011) (w 0x299e0b982568013 0x6744024a6984ee 0x29b6003814e94d7 0x1f14537c0e50c91)) (q (w 0x12dc2734a718232 0x29be0798a6e94e7 0x29d606180b50c4d 0x29de00280070d21) (w 0x29e607480f30c79 0x1aaa53dc0e70c81 0x29d653a861f016e 0x27a2396c72d14ed))) (q (q (w 0x30c12249e9800e 0x29f6072896094ef 0x281a53fc2071259 0x6945254a07834a) (w 0x98409482d89503 0xa44019819a9507 0x12043994a85851e 0x28ec0a64a878e62)) (q (w 0x9441298239143a 0xff250ec231046e 0xff6088810d009a 0x24fa4e7c36d139d) (w 0x13d4203893f8956 0x109c21184e49513 0xaf41f687fc884f 0x2a2e10684a68ffb)))))) (q (q (q (q (q (w 0xf724ebc03f13ad 0x3c43549999332 0x34c1d584db030e 0x14b440b878105ba) (w 0x17142dd85bf0af6 0x2a364ba84070556 0x34420585290b7d 0x148c1fa80a30652)) (q (w 0x3cc4e085050b6e 0x16de07280ef01d6 0x34c08d876f0a4d 0xe0c2db800f002a) (w 0x1ca448883a90756 0x1a2c05b8a8d07c2 0x3bc079871b0dea 0x166a2dbc12901d6))) (q (q (w 0xeac00a83751382 0x1dbc40b811b0752 0xabc4c882d90ae6 0x4a454685b707de) (w 0x1bd438d80ef01d6 0xdd605b80f30d16 0x15dc115852901a1 0xdd415482670ab6)) (q (w 0x3cc3828719016e 0x8ae06684450252 0x45c057880904b1 0x15cc0c5876f0aca) (w 0x87415482670512 0xa1606682850252 0x148c18280a301a9 0xbc28885050b12)))) (q (q (q (w 0x1fb408c82930816 0xf8c3b785650a52 0x15dc2bc83e907ca 0x4a416c89750ae6) (w 0x1e6a06ac0b30162 0x1374144830302fa 0xf8c27f84ab046e 0x101c20583e107ca)) (q (w 0x15dc2bc87810fda 0x13fa1bac4d104b6 0x137612d83e1110e 0x142c28f81e500ad) (w 0x2cc01885050a12 0x45c08c88fb0162 0x17142dd853d0fea 0x772059c129080e))) (q (q (w 0x4640c5859b80a2 0x17bc11b853d0512 0x2cc1f084dd09fe 0x1c5c1ba82dd03c2) (w 0x96c15382af0556 0x1bcc09480cd09a2 0x45a059c6870e12 0x3543b943758ede)) (q (w 0x1c1c38280b305b2 0x4a437987090d0e 0x8ac14280cd088a 0x230a059c4d104b6) (w 0xba400e868f06ae 0x28c292851d0a82 0x20417182ad0556 0x61c1c78309001e))))) (q (q (q (q (w 0xeac16c82dd0836 0x136406980d10752 0x14a4408857309b6 0x22b429c876f0f02) (w 0x8ac14280b3016e 0x334268825b088a 0x1204388400f8252 0x2064ab870f003b)) (q (w 0x11ca059c179143d 0xfbc2c340d58ba2 0xa1624187108457 0x286c52c81d313dd) (w 0x162226ec1ab08d6 0x286a1f7c3f107de 0x6b4453451d8332 0x8ae1f8822a8a83))) (q (q (w 0xa822dbc49111dd 0x2a3607b8887840a 0x5c54281550289 0x3fc53081f713a2) (w 0x25bc18641558aca 0x6a45294a85887e 0x2a3e240870e94a7 0x2a4601f89d5123d)) (q (w 0x5e41868193032a 0x6842ab4a938fbe 0x2a5e07b87e8952b 0x211254cc05d0c11) (w 0x1c32422c713146a 0x1fac16b4a9b8822 0x142c2a4814485af 0x68441b4145802e)))) (q (q (q (w 0x2a760d681da8a93 0x76a54fc3e70811 0x59c2674aa180be 0x1c3c242870c899f) (w 0x2a9602f87e89547 0x22a1aec1e506b9 0xf1c1f383f10bb2 0x26442ff85730786)) (q (w 0x6fc489408b85b2 0x13dc1c083230602 0x17d41ed8409080e 0x15ac2b285af0fda) (w 0x3cc4e182931332 0x266609882af07ce 0x1c12553c7a10949 0x1c243798aa71332))) (q (q (w 0x2a9e38781990dba 0x1c42554c0f30e09 0x2aae1d7878b091e 0x1f7416d881f09d2) (w 0x15cc2b587ed0262 0x1b74157828f0aca 0x914009811a955b 0x159414989c1017e)) (q (w 0x15cc1f7876f01fe 0x156c16c85ff078e 0x1c243798715103e 0x4c415786ab0d0e) (w 0x104451743ef8dba 0x1c1424189988ab7 0x1c340cc87090de6 0xfbc25d85570ab6))))))))) (q (q (q (q (q (q (q (q (w 0x66436e8aa70956 0x173a1f7c70f0342 0x12241f885cf8a7e 0x12ac27984f5037e) (w 0x15cc2fa8aad05b6 0x159412d825f04ba 0x1c4c0fb828f0fba 0x1a1c384813107de)) (q (w 0x66436e82af0d56 0x1c321f7c6650e0e 0x741f74285850a 0x133c50d43ef8d8a) (w 0x133e27687110f42 0xbc23d0c31b08d9 0x104419b865b1282 0x1c3c38584cf050a))) (q (q (w 0x5b44e085ca866f 0x29841488845002e 0x3fc2b285d90f9e 0xabc27686870de6) (w 0x244a267c71303ee 0xe1c183832f0912 0x135c2b684f3037e 0x179c2fa87d109b2)) (q (w 0x207c51a84cf0ae6 0x13b438486f30e2a 0x1aac38986dd055e 0x152c2a78154860f) (w 0x5c05d80330a1e 0x15941208a610522 0x1f7416c857301fe 0x1c1c0fb82af0262)))) (q (q (q (w 0x10a438986870de6 0x2aa41484017850a 0x13ca197c56502ab 0x123c244878b127e) (w 0x15cc2dd85f505b6 0xabc0988711065e 0xc1c00b825b0e0e 0x7dc36e82850852)) (q (w 0xcdc33286ab0e26 0xf9c3824017803a 0x1b141f78016803b 0x12a432d837a802f) (w 0xcde0b78246860f 0x23221c3c30106e5 0x12a425283650956 0xc8c1c0838687df))) (q (q (w 0x232c1ed84070812 0x1dbc03d88390b76 0x17c3e287e90a6e 0xf9c079870900a2) (w 0x17dc41c88b8870f 0xa4c02889ba899f 0x14f428c854b8232 0xc8c22e88708a9f)) (q (w 0x13dc05d80bf0062 0x1de43e288cb0812 0x145c2d787ed0bea 0x3cc148856b0aca) (w 0xd6c54f47d187ce 0xb6c19785728fbb 0x21161308242865f 0x1c12438c1310e0d))))) (q (q (q (q (w 0x7cc35586870fa2 0x1b1436e82af002e 0x201c54140178e0e 0x1aac3138a7504c2) (w 0x5c43886dc8fa3 0xf9c2af40178cca 0x27ec386480781e6 0x1c4424084830e1e)) (q (w 0x155a45cc1930312 0xf6a464c2cb059a 0xf0c1ab80f306e6 0x102438282fb0e2a) (w 0xf841fc827d1006 0x12fc05484ff0476 0x1824248870b0e12 0x1fb42b987f5027a))) (q (q (w 0xd5e38382db0af2 0x1c4449fc3e11491 0xd5c2ab81cf0a02 0x15e43f688b91192) (w 0x4f430481e105b6 0x15942a543578e0e 0x7a4388454b8ede 0x152a4ccc6dd05b6)) (q (w 0x26642b989bb9552 0x21924ccc13d0c12 0xd5c16d80eb03ea 0x1b74355899903c2) (w 0x266609e889286af 0x1fc61ad87f105b9 0x1404388881f07c2 0x26642ab81cf141a)))) (q (q (q (w 0x4f430481e11172 0x1fc24ccc6dd0e0e 0xf8412d871103d2 0x12fc05484ff0476) (w 0x4f430480170e2e 0x11dc2a447f18e0e 0x1204241870f0e1a 0xd3c22145498e22)) (q (w 0x5d42088a9f83ba 0x1204241870f0e1a 0x15242ab8aa78e22 0xd5c15389990fe2) (w 0x5c38b86dd0d8a 0x73408643578cca 0xc1c04e8557014a 0x1c3420884a9125a))) (q (q (w 0x1c4424084830e1e 0x24b20e6c8b91192 0x11f4241870d0822 0x13fc27e83fb0e22) (w 0x23242a48557097e 0x5c38b81cd154e 0x18402b41cd86ae 0x41c031860c80af)) (q (w 0xab416d85750a62 0xd5c1f4870486af 0x147c02b86090e0e 0x2ec05f802f0a12) (w 0x159446381190526 0x1bcc16d85730ede 0x78407282ad0d0e 0x73432386dd0d56)))))) (q (q (q (q (q (w 0x207a02bc6c50cca 0x1c3416c8411106a 0x120424185730e1e 0x1c5c38886dd0a96) (w 0x39436e82ad002e 0x73402b86c50c8e 0x1de438240578cca 0xb742b9876f039b)) (q (w 0x199435581e104c2 0x1c5c55388c886af 0xf141b9447d802e 0xf6c121840703ea) (w 0xc8c41c85150b76 0x157c29b85390ede 0xbec07987791166 0x13fc1f083f90e0a))) (q (q (w 0x2a9c2a48557097e 0x1244362870b0e12 0x5c38b870708fa 0x1b74313826114ea) (w 0x199453a83570d56 0x1b1436e80570c4e 0x1dbc2b98a8283eb 0x191c15680e512c2)) (q (w 0x1b1402b862703ea 0x15e33286dd0d56 0x155a0fac1750509 0x22e4142c8c91342) (w 0x120c54d870e86e7 0xcbc36e43c58902 0x784355871303ee 0xe1425a432f8cca)))) (q (q (q (w 0xa9c27f8716870b 0x10bc0c0814488fb 0x207c26b87cf14c2 0x7dc34387090e2a) (w 0xaa415586ab0e26 0x255c38741458dba 0x64c38885570902 0x5bc219870d087e)) (q (w 0xbc08c4181881a 0x2fc0a580ef052a 0x91c12f814b8176 0x514262818113a2) (w 0x1e0423e84ab092e 0x1dbc07f85650bb2 0x7dc38b85730aee 0xaa415586ab0e26))) (q (q (w 0x52c123442f8dba 0x15942ec84970302 0x1c4c0fb876f01fe 0x18241d788a08297) (w 0x64c0f7871109d6 0x16ec04085570e0e 0x13fc25584c50296 0xb7412d881f04be)) (q (w 0x78438b86ab085e 0x1b7415482ab054e 0x2a620a5c32f0cca 0x7d438881dd03d2) (w 0x155a0c0c4ff1192 0x255c1d7832f9316 0x123c387870d0f16 0x131438884810906))))) (q (q (q (q (w 0xb6416d881f0302 0x1b144dd85730b76 0x1c1c36e80170e2e 0x1c344a089448303) (w 0x1c4424084830e1e 0x125c0a2840d0986 0x17643c084ff0956 0x1c2c2b9857701fe)) (q (w 0x1c4c0fb80170e2e 0x51615386c50d56 0x172c2f3816d0a35 0xb7424681e309ae) (w 0x1a1c3848715103e 0x10be24184810dba 0x10bc4a184c5065d 0x120c387870d08ea))) (q (q (w 0x1c2c04087110902 0x1c4c0fb80170e2e 0x140425586c50d56 0x5c38b814509fe) (w 0x1b740c082a9054e 0x5c362814b0d8a 0x1b720a2c0570cca 0x2aac383432f9146)) (q (w 0x724280442f89d2 0x10bc2628557038e 0x1c5c0ee81f503b6 0x96c40f8051002e) (w 0x1fb416c82db0232 0x145c2b28573065e 0x1c4c0fb82910ad6 0x191c15680e50d56)))) (q (q (q (w 0x5140fac6c50dba 0xdca0a2c0570cca 0x394323814b0102 0xb6c2b985650522) (w 0x199436e871703c2 0x207c25b842e8103 0x15cc16c82db04b6 0xa442b585650fda)) (q (w 0x60432381f501ca 0x5c38b86c50102 0x5140f986650dba 0x152455382848103) (w 0x140c09e804e8297 0x59c11881110226 0x854001809b0122 0x75402741818436))) (q (q (w 0x2440888113027a 0x127c48580030136 0x60427f8501093a 0x20415382ad0c8e) (w 0x5c38b86c5028a 0x15c389404f8dba 0x1aac36281f303ee 0x2063e8866480af)) (q (w 0x51607285c714f9 0x189c3328a7506ad 0x52c38b41818dba 0x1b7404082ad0c8e) (w 0x5c02b804f0302 0x145c0e640818d8a 0x1aac53a8a610ac2 0x98404087130d8a))))))) (q (q (q (q (q (q (w 0x1b74355804f0c4e 0xc8c2bf404f8cca 0x2fc01880818702 0xf6c20384090176) (w 0x1fb43bc87c511f6 0xa442b585170b5e 0x1c1417d870701e6 0x1c2c38486f307f2)) (q (w 0x52e1f086650d0e 0x14120c0c0e510c9 0x46405d80bf0052 0x6f428580e5118e) (w 0x15ac2998517020e 0xb6412f825d0522 0x1a1c38486f305b6 0x3941f086dd0d56))) (q (q (w 0x1aac0a586470302 0xbc04040298cca 0x101c20480bb017e 0x46414a88fb07b6) (w 0x15943fa87ed022e 0x3cc2b985790ede 0xa543fc88fa8103 0x2fc282802f0062)) (q (w 0x3cc08b81190176 0x101c1b583ca805f 0x1dbc41c85bb07b6 0x20a4389802f0a6e) (w 0xf3c28581590b16 0x96c40f826304be 0x1aac34387090de6 0x1b7407982fb019a)))) (q (q (q (w 0x142c0f387108177 0x1a1c38486f3005e 0x78c2cb835c805f 0x161c2c4854302b2) (w 0x101c20483810646 0x20e42dd88fb07b6 0xb7401785370ede 0x1c1c07980810176)) (q (w 0x191c1fc870505f6 0xa415582ad0552 0x1a1c38587090de6 0xf8433286dd0d56) (w 0xaac1c082e68053 0xc8c1ed823f080e 0x16ec541826705ba 0x2042af88390a2a))) (q (q (w 0x22cc29b85390ede 0xbec38380f30ef2 0x1c2437983f90e0a 0x9841f086870e16) (w 0x191c1568144805f 0xa43138a75005e 0x1aac3628057009e 0x199436e80170e2e)) (q (w 0x5e36e866510e2 0x2212014c4b709fd 0x126a017c5730aca 0x178c0b68497070a) (w 0x13e28585130a8a 0x84a02bc41113bd 0x29d43324081813e 0xf9c07984ce8177))))) (q (q (q (q (w 0x5163628705017f 0x15d40a281f302a9 0x4c416c85730aca 0x5163628707055e) (w 0x52e0f081991385 0x51638b81450cc9 0x172422d842b02d9 0x1e0411584f309ae)) (q (w 0x15d42bb83c70bee 0xb642ff89910116 0x1c4c51a86650262 0x1c1c38486f3028a) (w 0x1c543628717055e 0x212c0a581dc8117 0x1504425414582f2 0x120c1f7870d123e))) (q (q (w 0x5c1578711078a 0x12441c380f307ce 0x52e36287070262 0x1c3c24281450e19) (w 0x1c1407983870296 0x199409884910d8a 0x1c5c12d80170e0e 0x7842a7408b8116)) (q (w 0x3cc2b687f30bfa 0x1c1409882af07ce 0x1c5438986c50e0e 0x22e38b808b0cca) (w 0x2fe0798809017d 0x51613a82790aad 0x11b20a5c1a108d9 0x1c120aac1c5039e)))) (q (q (q (w 0x1c1c0f686090fba 0x7640bc879e8303 0x6842bc87ed0302 0xabc12d814505b2) (w 0x5c04586c50e2e 0x2bc3bc408b8e22 0x120c386891f0e0a 0x1dbc0c0c0170d8a)) (q (w 0xabc16d8573037b 0x13da0e6c6c50e2e 0x6f42fa8489003a 0xabc383808b039a) (w 0x199438886c50e2e 0x2a4200ec711151e 0x7436e408b82f2 0x6f60988664803b))) (q (q (w 0x7638386dd003a 0x15943bc87bf0521 0x3cc16d85730ede 0x8dc11984fc839b) (w 0x9cc54a81de83ab 0x3c3e2862700a2 0x120c38681790e0a 0xb742b9876f0322)) (q (w 0x5c362825b03c2 0x9dc2ab41e78cca 0x76431381a104e6 0x120c3868179001e) (w 0x1c540f380170d8a 0x3143f4400f8cca 0x1b740078a8e83cf 0x2a94425400f8e22)))))) (q (q (q (q (q (w 0x14dc2b382950332 0x7cc04b818101e6 0x247c52e86650e0a 0x5c36284830e1a) (w 0x3e388800f0303 0x28340fac34d1101 0x84e23b81a108da 0x84c20a834d1095)) (q (w 0x11dc0d0846b08da 0x25a2109c017028a 0x8564148a730622 0x29cc014831107f1) (w 0x84c0c0421b9052 0x74388800f151e 0x760ca88ec801f 0x1b7438381bd001d))) (q (q (w 0x8bc1198250801f 0x84e0b988ee8303 0x8ae3e187590e9d 0x7f211fc2630c7d) (w 0xf9c39342858ab2 0x13bc26c42e78ed6 0x1262197c5e705b2 0x6a449a435786da)) (q (w 0x140a6825886bb 0x19421b5ca43000e 0x3d21b9c64f0902 0x1942000c0010a5e) (w 0x2a2a07ac64d0906 0x3dc348438186ca 0x17dc544438581f2 0xe1e3b785bb0a6e)))) (q (q (q (w 0xf2e16f82e30759 0xa160a480870509 0x13c21f7c4810e45 0x79416e442b8656) (w 0x24c3c641e584be 0x2392049c8490ce6 0xafa217c0c31036 0x17c44142bf8ade)) (q (w 0x116e1f384f48867 0x11b223ec0c30c7d 0x123c204447988f2 0x126604e8346891b) (w 0x1baa24fc1a508f1 0xcda25ac6e90902 0x120439843378a2a 0x13be07388aa89af))) (q (q (w 0xf4a279c4510881 0x13a427383990622 0x142622982f08a07 0x76a28dc3e70b41) (w 0x14be0ce851f83da 0xe2e439838b0c3d 0x1506439888d0c45 0x150e53a80b90c31)) (q (w 0x15260f7817303b9 0x13a22a5c00514d9 0x1e822a7c4c504fa 0xfa4454455988ea) (w 0x1407d456d8be6 0x10c236456f800e 0x1cb2021c1a508ee 0x1d8a2c5c2c70586))))) (q (q (q (q (w 0xc7c236459784c6 0x172e17989788b8f 0x178e13b827306d5 0x10a2e3c1af0b8d) (w 0x178c1294043858e 0x13be1f484ee8bc7 0x27a22f9c8550e89 0xb1c49c45fd8e8a)) (q (w 0x140a682508bff 0x183651486788c13 0x1d3e32882bd0ec9 0x1c8a3acc03d01f5) (w 0x24923d0c65101ce 0x15bc15247bf8582 0x290c2f1456f8a96 0x1f4612d84ea8bc7))) (q (q (w 0x1f761dc82631265 0x13523f8c17711dd 0x1baa26ac41f0836 0x30c35647f39142) (w 0xcac48a48098e0a 0x85a195c4f109ea 0x68c15141a5834a 0x206e07c8a968347)) (q (w 0x68a2b7c4bd0add 0x3cc35241a3858a 0xfec23d850090ab 0x63c47743fb859a) (w 0x182223dc4eb1052 0xb345064609897a 0x2a406e486588ee 0x21ce13b892e90e3)))) (q (q (q (w 0x115a446ca5109d1 0x22a627e84ff08ca 0x22ae13e84bb09d1 0x22e613183b909b5) (w 0x232616282c113e5 0x155a476c33b021d 0x8fc32a490b8582 0xf3405580dc847f)) (q (w 0x1400385a6922b 0x7dc1b6849a924b 0x1a2c37a879a925f 0x1bf43cd49338e36) (w 0x1c823cdc6970e7e 0x1f5a49ac75f07ce 0x1f5e25184a5013e 0x24e625180810949))) (q (q (w 0x25324a2c1d308d5 0x14f408e496182de 0x25e6092864292d3 0x152a4c8c0f90d09) (w 0x12f41834999838a 0x8bc11c84a49343 0x18260038608894b 0x5324ddc125118d)) (q (w 0x27a61298251018a 0x28422b6c1250ad9 0x13fa514c167097e 0x4ac3114a518a06) (w 0x4e430c4a6d8262 0x28fc4d041398262 0x1434649a1800e 0x29cc477468d800e)))))))) (q (q (q (q (q (q (q (w 0x185a53ec17708a2 0x18f2544c12b024a 0x4d65448619026a 0x1a32492c7411249) (w 0x9d44cd468d8e3a 0xd5e25583569513 0x24ae4dc81c91255 0x2a4631d83bb0e2d)) (q (w 0x13d254ac3bb0c61 0x2a5e38b8715146a 0xf4a54cc4bd1069 0x29cc414857d08a6) (w 0x2a6e409877888a7 0x1ca2552c3171165 0x1fc2553c6d901e6 0xa9c08847f182c6))) (q (q (w 0x268e4d18a109553 0x1b1a508c4b711ed 0x39c3634a0f941e 0x3144584aab8c82) (w 0x215c1cd88ee9163 0x215e101862e8737 0x2ab646387790c91 0x10fa557c0f70c39)) (q (w 0x2ace0bb8ab18326 0x1c4255ac31f13a5 0x1c3a55bc6350776 0xeec3624ab98cfa) (w 0xeec3234abb8c42 0x113c1e94abd8c2e 0x960cb8024957f 0x150a546c2c11519)))) (q (q (q (w 0x3e40d14543847a 0x28ee04b8a3a8347 0x173a489c41d1225 0x9e423d45cf883a) (w 0x29f613c8a7c88f7 0x11ea259c4d50965 0x58c53e447b82c6 0x13be09284ee94fb)) (q (w 0xa92111c1370445 0x7242a54ac182a2 0x118e07484628393 0x20c21e5c3cb0de5) (w 0x82c0a84ac382e6 0x1b141dc86c8958b 0x2b1e04b80c68d8b 0x2b263af84850ead))) (q (q (w 0x2b2e3ad84850ea5 0x2b3639c83b90e2d 0x1b3e36884850d9d 0x193632684850c9d) (w 0x2b3e38f84850e41 0x84a568c1210c95 0x394148421382c6 0x288651081d895a7)) (q (w 0x1d8c38883b90e65 0x2b5e36286d695ab 0x29e653c8a6f0ccd 0x152a56cca3b018d) (w 0x16454e4adb833a 0x14e421685f0953b 0x2b760a78a1a8be3 0x2b7e53681390cc1))))) (q (q (q (q (w 0x16362d384830b19 0x116a4bac3e712e9 0x16821b8c3e706e2 0x3dc4c84ae187d2) (w 0x49633081250c86 0xa8c150820b029d 0x25e64bc86609323 0xa92469c8d30455)) (q (w 0x1642571c1ab0416 0x17142df857b0f02 0x123c24587828b23 0x96c2c8c5910816) (w 0x4dc098863c8f07 0x4c4337497992f2 0xb244c84ae58dce 0x37443780d895cf))) (q (q (w 0x2ba6098857090df 0x4964bc812501ee 0x1c2574cae90d09 0x105446940218042) (w 0x1b9c24286e895d7 0x2bbe1f2858895db 0x2b02578c14101b5 0xdc2560cae30356)) (q (w 0x1a543e24af3855e 0x26d64da89908f8b 0xd7a04fc09f11d1 0x289c33742318462) (w 0x26c04e84a886bf 0x25e407c812491d3 0x289e02e8076824b 0x15ac16c87a30521)))) (q (q (q (w 0x64456d47a38af2 0x1fc256dc1dd03be 0x150c05d47f1803a 0x54c0ae8adc8177) (w 0x103e0d4840e8a87 0x36c06f82350159 0x8d61f78720815b 0x18d21f7c5410d4d)) (q (w 0xf6a2a0c6330902 0x1de42d5872181e6 0x1cf6240873c8b57 0x2b7639881310dd1) (w 0x2bd633381310dbd 0x252257bcadd0ce1 0x4843304af98af6 0x185a090c6430c46))) (q (q (w 0x2d43b94afb8252 0x2bd438c4afd9506 0x183e0f4860e95eb 0x14dc05fc567017d) (w 0x2bee0918afa95ff 0x1b8432581230cd1 0x203408b497992f2 0xab448288c6901b)) (q (w 0x1ed63da86ea918f 0x2bec30c81330c79 0x1f2436841218242 0x81c0ce84bc8da3) (w 0x24161ae89928f93 0x1f2615187c90541 0x259402080f7029d 0x3dc0a949939496)))))) (q (q (q (q (q (w 0x496092838495f7 0xa7a279c17509e5 0x24143e580f7029e 0x3e457d490586ba) (w 0x68e0d1800495f7 0x27ba580c19303b1 0xb7416c81e1054e 0x194409b87329607)) (q (w 0x1cdc0988676826f 0x1abc098865c960b 0x8560c88214960f 0x292a54cca3f1531) (w 0x2a02584c9650082 0x7cc4334b0b858e 0x5e448f825904b6 0x290c4fe825290cf))) (q (q (w 0x29543a64b0d86d6 0x29d405d865c961f 0x2c4640983ac8177 0x29ee08b877914f5) (w 0x22a589c049021d 0xb6458ac25b03c2 0x9ac2894b1785b6 0x9d42f584e89633)) (q (w 0x1cc025813e8bd7 0x4fe09886ec80e7 0x15fa58dc003018d 0x15fa044c3830112) (w 0x1da1c6c38d00fa 0x1f408b407380e6 0x17f203ec0b101a2 0xd3c0ee40b184e6)))) (q (q (q (w 0xee42a787668aff 0x2c7639a83af0f4a 0x1dbc2dd878b0dd9 0xf9c1ec4b1f822e) (w 0x2c8e4c686de9643 0xa920a8c05f02a1 0x94c592c20b012a 0x206444c4b278416)) (q (w 0xe02527ca4f095a 0x9e412943818956 0x2cae0bc84429653 0xeb2596c27304a5) (w 0x1454408824712c2 0xd941b689d892c3 0x2cbe1b683de93b3 0x1314274823309fd))) (q (q (w 0x260600289809663 0x6e60e081b90525 0x1f121f7c38b07dd 0x121439847c581e6) (w 0x17943254b338e5e 0x1b1a59ac6e10d92 0x2bf253dcaad14f6 0x1b84357862b10a6)) (q (w 0x2ab6028888090a7 0x131459bc9fd09d1 0x2bf60948afc9673 0x275e13c817313ad) (w 0x243a59dc1ab1605 0x7cc217490f8782 0x2cfe0f9829e967b 0xc9418c85510335))))) (q (q (q (q (w 0x1c841ef81b7006e 0x14642d782950522 0x3cc24d85dd0bb6 0x6de1f684ce8337) (w 0x22b218cc1a10a3d 0xb643bf84cf8252 0x1466094857b0a7a 0x8e611c822f094d)) (q (w 0x2a5a28fc1a11289 0x10e4273881f05ae 0xb5e36e841502f2 0x11bc23883170d35) (w 0x38c1f682d708d6 0x8bc16182a50e2e 0x75c4c089fd1182 0x6ac153870b0312))) (q (q (w 0x199216bc1cb03c2 0x20f433245518246 0x154416d85730ede 0xa9c16b81df00a2) (w 0xb5e36e81e10356 0x15463f4881b110d 0x6f636e81bd0e0d 0x1fb434dc3e7080d)) (q (w 0x1df63be81188eff 0x5a485c2c51215 0x1a447649459036 0x12b4215858880d3) (w 0x10240fe83c70786 0x144c1f08555080e 0x6ec08882bf0a16 0x16ec16c82a7043e)))) (q (q (q (w 0x1dbc03d85f70ae6 0x22ec42880cb0a6e 0x9fc05787150236 0x1c2407080db04b6) (w 0x1aac0de86f30d0e 0x1b740be81030516 0x10ae0288665002e 0x22ee052805902b5)) (q (w 0x1c1c00f89450856 0x6f42c8442b827a 0x1344a18715103e 0xebc36e87070e16) (w 0x1a2476c7110856 0x1c2c47680791176 0x10ac4a2801f027a 0x2940ad406983de))) (q (q (w 0x9fc2c887148857 0x6f421580e104b6 0x2aa416c442b8dba 0x250c178881f0156) (w 0x15ec215833b061e 0x124026878b0b8a 0x7bc03b806f06a6 0x1c1c09e81bd0e16)) (q (w 0x19944a286dd003e 0x25ea026c71100d2 0x914009802d043e 0x14f42b1811b0486) (w 0xf84204855f0b8a 0xb6415381bb0222 0x1444577406f85ba 0x4c01680870002))))))) (q (q (q (q (q (q (w 0x45c12182450812 0x1dbc07f87ed0236 0xd4c03785730af2 0x1c5403b83c70786) (w 0x96c13f8191015e 0x1a1c38480e101b6 0xa2c35581bd0de6 0x5f4383813d0206)) (q (w 0x251400b86dd003e 0x1341d780690cca 0x2ac3858360809b 0x1240ad406f809a) (w 0x134052806f00e2 0x12600f813d00d2 0xd7429785510aad 0x13600b80491216))) (q (q (w 0x161c2a9835503d5 0x6ec0bf81590a7e 0xf0c16e82d9048a 0x207c2038409078e) (w 0x8742ca86dd0e2a 0xd0c02580670aae 0x16ec088810d07c2 0x1dbc05285150ae6)) (q (w 0x46c40d80cb0a72 0x1bcc3438709015e 0x4f43558061037a 0x12448586650e0e) (w 0x1a60268051002e 0x14fc2a9859103d5 0xb6426d81bb030e 0x16fc2bd878105ba)))) (q (q (q (w 0x1c5436e84070b8a 0x8742ca83af04b6 0x19c2ab80db01b2 0x4341f083430096) (w 0x6f434387090222 0x242c383813d00c2 0x1a402680170092 0x29402d87e88093)) (q (w 0x12602689450092 0xdea026c8e10d35 0x12a432d8061813a 0x19e10384a50542) (w 0x1a60e981cf146d 0x1be0ba8ab10fed 0x6ac41b80690aae 0x5c547841100ce))) (q (q (w 0x762043c79f00e3 0x250c41440ab82f6 0x61e248897e82b3 0x1c4a0f5c0e310c5) (w 0x14242ab4343810e 0x2ce427584c31402 0x1c2c0d5855909d2 0x15644a180170922)) (q (w 0x189c40f825b0e16 0x6ac36e86ab04c2 0x7c21e1c017151e 0x27bc32381630092) (w 0x13dc15382bd042e 0x20cc24f85f708e2 0x250c34d831b0b7a 0x207c38581bd075e))))) (q (q (q (q (w 0x1b7435582610c4e 0x1261f380170356 0x155c28f81cb1449 0x13a427588c1042e) (w 0x1c1438380491316 0xf0c38b84830e1a 0x124400b8a8f0356 0x984313881f04b6)) (q (w 0x216a024c6dd0d56 0x85c1e1c881069a 0xd0a1e3c1ab02ce 0x6ac59f40498092) (w 0x10ae07f8a8f0482 0x127e2b98b3b151d 0x12a60de82c90856 0x1b7402481bd093d))) (q (q (w 0x1fdc3cf449f802e 0x124454781ab05ae 0xb1c16185570e0a 0x12a4323849f0856) (w 0xd0c36e80170d56 0x240c4c4442b8092 0x1c1440d864707da 0x9040f988e301c6)) (q (w 0x2cec2b980ff0fea 0x10ac38b8a8f037a 0x1aac36e83430092 0x4643324049802e) (w 0xd3c27981f08483 0x1eb420a83c700ba 0x1240b781ab03b2 0xd0e00b84810e1e)))) (q (q (q (w 0xd0c1e3c34d08dd 0x120438787ad0356 0x21c024816f002e 0x191c16b8704810f) (w 0x5c0d581d90592 0x1204387804902de 0x201401e87e885af 0x5c0d587ad12da)) (q (w 0x1204387804902de 0x6f407182408687 0xb5c51a84968483 0xd0c12088e303e6) (w 0x5bc3d680510e26 0x17643b787150092 0x21c40f8b3b0ae6 0x6f436e84810e1e))) (q (q (w 0x21e20683c5002e 0x1c3403882d70685 0x7640438a590906 0x5bc240870f0356) (w 0x5e38880170092 0x8441038a03094d 0x1861c980608093 0x1c614f81ab0825)) (q (w 0x21e16282c113d5 0x278453084d3139d 0x20442d885630186 0x9061b685ad050e) (w 0xb5e1d883b70b11 0x26321a1c3bb0815 0xf161dd840b104a 0x21aa215c4850d6d)))))) (q (q (q (q (q (w 0x61400581bb044e 0x34c16e807d01a2 0x4c437544978236 0x169a254c733093f) (w 0x5e44028a4b15d6 0x134e0d5822a8987 0x2492261c1790986 0x130c284c2c3058e)) (q (w 0x8cc12944c382e6 0x5cc3a08a43124a 0x147e235822a8a23 0x15cc3b78aad0231) (w 0x48c129825b117a 0x1d9407182990ce6 0xb1432886eb0986 0x105428f42998a22))) (q (q (w 0x74c0e38299113a 0x26d414cc1790a22 0x26c46985a68987 0x292c0bc84150986) (w 0x3e42d345118532 0x67428840f981ee 0x144614c819d053e 0x20bc2d384d314ad)) (q (w 0x5e43a085111486 0xa66261829902e6 0x7644ff81cb1249 0xa642a344c38466) (w 0x134c10585a689a7 0x249214cc29904b2 0xb62269c27304ee 0xf041a44497892e)))) (q (q (q (w 0x110402882f30e22 0x19cc094822b15b6 0x6440ca86eb1586 0xa641268741124a) (w 0xd263b184d30c6a 0xfc0ef805903e1 0x134c56c82988a23 0x24921a4c3490466)) (q (w 0xd261a4827504f2 0xa7a28fc77305b1 0x92c1a4819d0986 0x1dda125c299049a) (w 0x27b40f086eb0246 0x19440718673054e 0x2c9405782a501f2 0x4b43f143498532))) (q (q (w 0x78430886eb0ce6 0x764562805100b2 0xa9c1a4824f03be 0x2b121a4c299015e) (w 0xf612781df007a 0xa641a4829f0546 0x92c52e822a8693 0xd261a482970356)) (q (w 0x5e44d38413115d 0x130e0d481ab1276 0x13aa29fcb250b4d 0x5e44ea4551934a) (w 0x154e14c824b0456 0x154c14c81ab0a7d 0x14fc0d484328a7f 0x154c52a8a428aa7))))) (q (q (q (q (w 0x92c128853f0e82 0xa7a125c53f0e9a 0x93c29f81a90692 0x1c7a125c24b0532) (w 0x120432742998906 0xeac40486668693 0x98c360453f931e 0x39c32745538dae)) (q (w 0x1d4c24187608b2b 0x1bbc09186548c23 0x1c8c07986d28c9f 0x1aae53686e08d0f) (w 0xeac35bc80b14c1 0x1d36240875a8e17 0x6ac0ed81890f59 0x13fc46082168ee7))) (q (q (w 0x1e2e02e87728eef 0x22423acc09b0eb1 0x1e7e06c80dd0626 0x223240fc8171219) (w 0x154422a82ed0622 0x1aaa412c1ff041a 0x2b7c31586690252 0xb6c3f5845a8d57)) (q (w 0x1fae59186dc88b7 0x2a4439c482f8dda 0x223655b873290d7 0x2246375874f05b5) (w 0x151a306c60d0cd1 0x20922a3cac5049e 0x10cc42581df0492 0x11aa412c1a900be)))) (q (q (q (w 0x45c33b48bb8356 0x23861018b2c91a7 0x1c1431480b70235 0x218c2a548ed8cce) (w 0x17c45349038316 0xeec05c83aa9217 0x25ee25b89a2928b 0x95a087c0e3021d)) (q (w 0x71c51d45478a8e 0x28fc415497f964a 0x83444e81c71206 0x19e2415c2330316) (w 0x464333863d036e 0x18f62b985750ede 0x1bc408c81b70a6d 0xb6433086430dbe))) (w 0x28ec0a7463d8c7a 0x9039496 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(2,1026919682631073931),(3,1026919682631073939),(4,1053941280395296874),(7,1523798),(11,1491030),(12,103375185313602399407587400),(14,1040455771153162409),(16,62871558931738411075223692),(18,15637610633),(20,1139547611231649980),(23,11843327642267988451354),(30,6899906540716881567895),(31,11812520075),(33,1139539910891774108),(35,8744666513181148037259),(36,9003105604188365086901),(38,309520072655047512639608127520),(39,4125806661722910743014263376384913609589063714),(42,14564114486),(43,9335174031210683621558),(48,14832787611),(51,133605830910133),(52,130307900006573),(55,127008761004201),(56,1035952721482965170),(57,62870636653080970997645448),(62,708186330525489717430808944659),(64,950361788171845811),(65,156547503123621811077211596800598703620128),(67,8412566580757278294173),(68,16617236416925606785221221818539524102),(69,127005942538416),(73,1990686),(79,116010826260627),(85,1035927981665894568),(86,534854175943384603354314457224),(88,73146838206245638688153714),(89,130307631538349),(93,12215058455),(95,1032515439619671655611281924127),(106,14905473674646081077292),(122,15436316700),(124,102814874558576),(126,12483526811),(127,3383607),(130,212523165492200682788326650029407069528578917757329434),(135,8117288054694178029595),(144,10470228001),(146,102814874558497),(151,1179681),(154,85772108308513),(155,85769423691809),(156,83569393803297),(157,9664208929),(159,1089933788496273439),(161,544755278295338944103755939978),(162,1121498024323154006),(165,129758144315565),(166,11208376458),(167,11476811914),(168,12013682831),(169,15234908298),(170,129206173704365),(172,76473745663674070125183129),(173,11342594186),(174,11611029642),(175,12147900554),(182,194620672491619),(184,1139544860908757149),(189,126456052383911),(192,103916131229862),(195,1058472369826644083),(205,284758249185828961997027688479),(209,8412557569709195894923),(210,73148682903179255057121453),(211,4464634531228745654297),(216,1053944578930204810),(219,1032515441575152628214060523546),(220,1414190210337841178),(222,704545),(228,1067478468093370536),(230,3732416480631746550397719739105311),(232,5050894460773731803735194545209366),(234,139104060121269),(241,123616834470152191827386402),(242,11806208971389213605905),(243,824242854582894678),(245,102816753819675),(250,13624647853),(253,11289920813158069854226),(254,11289920815357093109778),(264,1099011912359174291),(265,1089973376754573481),(266,9335174031210347634857),(267,8929070911221921120426),(268,1089973376486105234),(269,76473745663674069051441309),(273,4612122915974116999197),(274,114859759342597481028821024),(276,517249969341432039186687935647780430217282),(277,1917158),(280,139102986346675),(282,1917018),(284,133604757184693),(287,9150404801458388541468),(288,859166961513258265664530341919),(293,12550856816),(307,11806208973589042167833),(322,282270278373146871828672757766),(323,3449203),(332,15435964506),(346,9335151509361906786461),(351,2515266397298923014271456770277404),(363,123314123386405015691821122),(371,1135043453593067613),(372,14794739153262386675778),(373,14564303000),(378,16242262243),(387,133605830836370),(390,1117019716348870822),(394,936845489248239752),(396,129204227285134),(405,517249969260297448407461202620828797698114),(407,8357145076113027251948350610014240),(409,284753715345052498618726211606),(410,1026942225639629000),(411,1896107256035295254),(413,125359158403281),(414,30908242585300873994083168421199208470),(417,12986944724889504055321),(419,14564352146),(420,128653330358300),(427,13651694059681800183858),(430,103366643654795),(431,15705358366),(432,125358554357905),(433,12654984398555518156826),(437,68915671624575129729958038),(440,37783211944481459865616416),(441,15704752156),(442,1860004240370647062),(447,127558852821161),(448,1094477526070108243),(450,102814874558560),(451,710652844971044110869247524896),(452,1121529913046376658),(453,1116992773347090489),(454,16617236399593237087901235419493253126),(461,623997044361362731071933178036),(473,15772434571),(478,139104060145757),(481,15772131501),(482,284755528844462396549617623062),(483,129207784259727),(485,22951780374),(488,309521584070535900715809177632),(501,29319845736440270149992480),(503,136351656902713),(505,16912711773),(508,1139536064882999453),(509,139101979648157),(510,623985859804967667872587481233),(511,1139544860371943580),(514,27506309415048039130251290),(519,1035930730847387787),(521,15705358563),(522,16242229475),(523,12655029420256261439520),(531,16711983320),(533,128655075106870),(535,26296202859679909463449626),(537,11409891467),(541,12654903332112488210463),(546,10201538649),(547,2454431560583041301546289728946210),(548,27808651527870649867649038),(550,13282160193960348811304),(553,76473745663672969271255192),(554,128108541313192),(555,134156727894237),(557,309520072249192106574746091552),(561,29319808829438023770046493),(563,16644243545),(569,13429734148749316948012),(572,1058458625931321514),(573,9335174016363987919017),(574,6715317452202982998039),(575,138554371571884),(582,12987016787981905567776),(587,239478555724302879372056982676053456799775627191435274),(588,14564352155),(591,61579160985631),(594,133605830926517),(596,7516463135),(599,13872496542212319518776),(600,13724918087124272185396),(601,62476231120297846563851675032787419202),(602,1916992),(606,1026919683100868776),(609,8965959894120512446615),(613,9335169527061300076717),(614,1135041812513849524),(615,10551929459065653248025),(617,833266547921461360),(618,206716307021912),(619,15704399968),(622,138554237534395),(623,1094478076094660755),(631,3579078226246335963158),(633,136904701427881),(641,1121530462466408600),(642,14351864145614343323654),(643,1053944578527314058),(644,1139514622124294256),(645,14315123789751604543522),(646,2312442300355490579888528234397714),(647,14942159955973048975366),(648,774712605671735435),(649,15089887040847405711394),(650,3449143),(651,3514655),(652,1072112597870639041122626953241),(653,309519770017737215563647942678),(654,1135036313881641003),(655,19647258430245742634549270),(656,19948530483311984024567814),(660,3449113),(661,3514649),(662,3547417),(663,102815948218510),(664,3416349),(665,3514653),(666,309517654212945806846964482062),(669,9187573042176412975271),(670,3547423),(671,12618392664777339625542),(672,15704719384),(673,138554236878986),(674,3187043),(675,842274297670426790),(676,100616656527502),(677,1026919682631098536),(678,262473513392650549699564290058),(679,1139547609419391129),(680,9298280542513306992820),(681,1116994966062047287),(682,3186995),(683,98967590600790),(684,139103993176234),(685,1121529913650503849),(687,29319845686869884500394006),(689,3547447),(690,3383611),(691,3416379),(694,29319808829440772280672285),(695,8412557569709464420508),(696,9799024670),(701,3547457),(702,133605831155925),(703,13356105894),(704,14647165200672710262850),(705,76472675500278829288685715),(706,3318087),(707,14942313105852063088706),(708,15052993570294320398402),(709,1139514622124294240),(710,15436234890),(711,32040223946946570214768650),(712,36574175444400737622622240),(713,133050705985650),(714,8633778846318163386395),(715,1116954284601581623),(716,1089973926375932043),(717,11812519951),(718,11812520081),(720,284755528881373903497283764246),(721,3514711),(723,9799024752),(724,2842945),(725,27808651527885493341773846),(727,3514715),(731,6863017558368784269427),(732,136349240868984),(736,37782916796576829731733536),(737,3579060201952221806617),(739,129758144192651),(741,127004733939783),(743,277331515939561726010775109666),(745,297140974714950986839901093940),(746,455616342022563348727372857480),(747,3416435),(748,3383667),(753,68915671624570731414888598),(754,11806208973589243494429),(756,36574286124867380446691360),(757,1121515066753458342),(760,10588976090494949449784),(761,15369650290),(763,3416445),(764,133605831188693),(765,1035942277062131854),(766,1089970077414260850),(767,1139539910891774106),(772,8412544060560386654376),(774,16912195614),(775,8486150854381987700785),(776,16242229362),(782,83572682735640),(791,810742502202212376),(798,5111768912782268268897070068482062),(806,128658296766492),(807,1116978477548183583),(813,133605831123122),(830,1053925882802675799),(832,837768498281513018),(834,9799024704),(835,102262097829915),(836,14315123807345938333762),(838,98967590600794),(840,9799024736),(841,1121529913046163637),(842,1292583126337929242),(844,1139544861848600780),(845,12987070831177367224352),(847,134156727894228),(849,1135006073687965820),(853,1245217),(859,12654984380961251581974),(866,102262702284858),(871,128658297012282),(872,15704997946),(901,284752808613717738307371589654),(912,12765561280206010277919),(918,98967590600800),(926,15705350257),(934,133056611369073),(935,1134992875521056829),(940,98416760938639),(950,7708108006276379231926934898696224),(951,3383583),(952,2629919),(953,129205167005838),(954,11437373169657520209951),(955,76473487305652255388516522),(956,10551947470165694996502),(957,86447346525242053827764246),(958,19647110820264355939172366),(959,15827869418528638173216),(960,3449209),(961,55917283778202527154577440),(962,1094503917638443206),(963,15435964512),(964,26599578134303431016497166),(965,129205167005841),(966,15435964446),(967,2892063),(968,3088695),(969,16643981415),(970,1035907085978312785),(971,79171347423262),(972,846779546699489453),(973,33853022344527157685223464),(974,1884256),(975,564567458592767445992035500180),(976,85769423413275),(977,1059731987518848873676346228762),(978,1089954680358510679),(979,1094475876802961555),(980,136354877866097),(981,16644882552),(982,129205166981262),(983,85769423954013),(984,86441553801713007995387935),(985,708131022280062442320593084447),(986,85769423659067),(987,843872),(988,129204092354590),(989,15436562490),(990,18943527341844850648433164718503567378),(991,1103484725190959258),(992,1884224),(993,1884267),(994,27506087995559712257204238),(995,86441775180659589822799886),(996,8966144543904526303386),(997,133603213598858),(998,8523422681736376803474),(999,11437526296992653131814),(1000,136904768684089),(1001,76171477315281164759933111),(1002,10551974489564368805902),(1003,9003105606937009922230),(1004,139104596893867),(1005,19647258443765338347929626),(1006,299610809352780439751368302624),(1007,127558852821175),(1008,1139547611231568050),(1009,19647258394216945615552526),(1010,37783211944482009621430304),(1011,1139513522008596634),(1012,9799024726),(1013,1540294300385411094),(1014,3514721),(1015,2892097),(1016,8929264587446643253417),(1017,12986944725438186127377),(1018,3383643),(1019,127005405561001),(1020,2842939),(1021,2580767),(1022,37783211917454912755327005),(1023,128108541313191),(1024,127005875372202),(1025,29319845722916825407553568),(1026,103366643761299),(1027,309514329630138465305336471574),(1028,100061598179351),(1029,2810167),(1030,16926990787607296603275286),(1031,16980418780),(1032,3449175),(1033,2810143),(1034,26599578080260235488083990),(1035,3383639),(1036,3088727),(1037,102814874558550),(1038,12215083159),(1039,15237447501882203758617),(1040,127005875388566),(1041,136351656386614),(1042,9298280512273448853643),(1043,136351656443961),(1044,1139547611231617208),(1045,73449217253123432000053402),(1046,16309330098),(1047,1540364119373774870),(1048,129205167063206),(1049,129758144315579),(1050,1139547611231699122),(1051,1094504467595583658),(1052,3416411),(1053,2842967),(1054,10551947455322220896270),(1055,1094503917571162290),(1056,12765664863547799822362),(1057,1139547611231748312),(1058,11437274089915626496022),(1059,15704399902),(1060,1916958),(1061,127005875323022),(1062,1134992872366907451),(1063,8929061886975671803965),(1064,19647110820264355939139598),(1065,55011880861216548774477855),(1066,6863008500583537827867),(1067,73448995856158602634133528),(1068,129205167136937),(1069,129206173802669),(1070,138554371612844),(1071,14295900304),(1072,3039543),(1073,102816753819802),(1074,9335174031210683146397),(1075,571983612040409045366091284506),(1076,9298280542513307254996),(1077,138548666663001),(1078,13872496542762679066649),(1079,55616786528941771532173456),(1080,65288783476248604570755222),(1081,1040432130579177622),(1082,6863008486290155315225),(1083,129207784136843),(1084,129205167063182),(1085,139102985822269),(1086,66524279136286),(1087,139104060407989),(1088,12684992654),(1089,11409891470),(1090,11585073225236054728730),(1091,846779546430816403),(1092,1693481561116835896),(1093,1396207697464320022),(1094,10201464921),(1095,702630265642000443),(1096,11807051200049633951776),(1097,99517681959056),(1098,851282596235452572),(1099,1094477526070509718),(1100,13872496542762007986201),(1101,113643639274792352479641625),(1102,1094477526070542490),(1103,139104060383445),(1104,12987016787981636993041),(1105,1441249191900184608),(1106,136905573990569),(1107,12013723786),(1108,9335151513212546416811),(1109,1121529912375025817),(1110,10551929440923711389721),(1111,1094498968359362743),(1112,828762948898070675),(1113,27808651491856696322809878),(1114,1099011915513651410),(1115,1292566082363932698),(1116,113643491624268673533354039),(1117,129758144512187),(1118,11806479192865420607517),(1119,74053679865639836947251232),(1120,134702725243050),(1121,29319698112917294823981078),(1122,29319698112917294823981070),(1123,19647221536757595215470614),(1124,851283145185796126),(1125,12765709902292852490266),(1126,29319845736440270149648410),(1127,35063091961364546388115530),(1128,299616249518986732073845473305),(1129,10552654568842296770582),(1130,102815746965565),(1131,1396214294534086678),(1132,16926990841650492131721238),(1133,26599578080272879938953242),(1134,61057026490673648194666635),(1135,9298217470125405536412),(1136,1094475326912929942),(1137,129205167079578),(1138,10551929453568162258970),(1139,2515308503280075497729613917339700),(1140,133605830647955),(1141,1121523315976634537),(1142,1288113062351732750),(1143,8929061902373466046630),(1144,1121529913046130869),(1145,134702725243034),(1146,1139547611231781084),(1147,1121530463070388391),(1148,1121529911972389045),(1149,12765561280205473407007),(1150,34760233285634986286137366),(1151,102816283967515),(1152,1292583676697788442),(1153,8965964399369407094922),(1154,133603280773277),(1155,1139544860908806301),(1156,1135036313882042570),(1157,12013723791),(1158,12618009843415447429145),(1159,12618117929806504124441),(1160,849303339624973870246088081440),(1161,277331515939597768003812868140),(1162,75263491412736369298186390),(1163,13651113095330674655303),(1164,76473745623141674552754376),(1165,1139539913106604205),(1166,12765709898993713274909),(1167,127005942538390),(1168,11806353092076122865689),(1169,1878069771875745884),(1170,98967590600816),(1171,1558361479949549659),(1172,623996742166823858302160109778),(1173,1094503917571096749),(1174,1139544311555596466),(1175,111829881506892948957519927),(1176,2515266406971510306941989988876316),(1177,27203930336646697224339496),(1178,1135035756072149085),(1179,1058449279075721355),(1180,9003105606937009897652),(1181,1094477526137757862),(1182,8929061901822569136274),(1183,12987503185538090008593),(1184,136904701657289),(1185,1121521666105114777),(1186,12618009843414642122777),(1187,11806479192865622130720),(1188,11806479192865622065184),(1189,1139547610493149365),(1190,127008760971335),(1191,1139547609687875765),(1192,842273746773524627),(1193,1121529912375042229),(1194,842273747780214938),(1195,1139539913106366621),(1196,1121523865061089449),(1197,309514329630174497402702397472),(1198,1589821252104175642),(1199,1139544862049927341),(1200,1042415336882693115867868577814),(1201,1121530462130856089),(1202,1094478076094898330),(1203,1121529911972421813),(1204,1950075682826665998),(1205,61816607172050968150277726847409750098),(1206,129205234262170),(1207,15637749902),(1208,93696068076206599713513494),(1209,10551929453568162258958),(1210,37783396411922195417628697),(1211,130307833036971),(1212,1277985),(1213,9335174031210616160433),(1214,1094477525197996179),(1215,842273747243294867),(1216,1026919682631073934),(1217,12987052816778589241376),(1218,1441255788969852960),(1219,1044962120431968425),(1221,1121523315305160857),(1222,12618090910408166268950),(1223,12618090910408166268998),(1224,846779546565034122),(1225,1094478076094898333),(1226,284753715345052483775252078606),(1227,27808651550416138681237526),(1228,1026919682966642856),(1229,1139547609419415733),(1230,1139547609687883957),(1231,16926990841650492131713038),(1232,1094500065857601704),(1233,1139544861848338609),(1236,57128644878783260614418486),(1237,15704965174),(1238,138554371711148),(1239,129758144315531),(1240,12214657078),(1241,15436529718),(1243,309514329630138468605683433504),(1244,1094503917571096746),(1245,10551974491763392094230),(1246,13024040860175338709018),(1247,8965941876972418564160),(1248,123615100291544634567647238),(1249,37781330205425513064038426),(1250,129205167063185),(1251,127008157278374),(1252,102816485294234),(1253,819754099772031030),(1254,1094503917571219669),(1255,111829918476942290041921591),(1256,11437499272096421175334),(1257,101167351873674),(1259,136901480022185),(1260,9002812801486598889555),(1261,49481848905753),(1262,1139547611231699156),(1263,9335174031210683580598),(1264,12617969311018801094687),(1265,1884389),(1266,9187577560622870315190),(1267,26296202859679909463449614),(1268,828762948696744074),(1269,1026919682899542184),(1270,96768433021074),(1272,103366643810477),(1273,98967590600734),(1274,98967590600768),(1275,102816283992218),(1276,1094503917571063974),(1277,1094503917638443174),(1278,102816753819818),(1279,12416532649),(1280,76473487157030168680571050),(1281,14832787602),(1282,837764649587949706),(1283,1139539913509134509),(1284,139103993348269),(1285,102815948292238),(1286,1139547611231781052),(1287,102265051127866),(1288,9335174031210347692199),(1289,129207784521915),(1290,9799065630),(1291,12550758546),(1292,102816149553297),(1293,1135036313881641130),(1294,134702725259445),(1295,15906218150),(1296,1053944579198648486),(1297,128655344214185),(1299,936845490254913672),(1300,1139544312092524725),(1301,1094503917571219657),(1302,1116991675178483832),(1303,136904701657257),(1304,1540294300922478614),(1305,1540364119910842390),(1307,129205234262192),(1308,85772310077578),(1309,103366643605651),(1310,13651113095330339184727),(1311,124806650757288),(1312,1117019716348993704),(1313,8412557571359201657000),(1314,1026919682631073959),(1315,103367400738063698075312153),(1316,12987016787981905428497),(1317,1094478076094898346),(1318,18777373889419200718953653516160606242),(1319,309521584070549423609117614102),(1320,9335174031757284933784),(1321,102816283992203),(1324,1135036313881682090),(1325,9150634526281875988646),(1326,127005942538418),(1327,69823878640316744065187990),(1328,11437499272096421175318),(1329,1022419932166848682),(1330,1121521114201645228),(1331,101167352062102),(1332,100616656593046),(1333,103366643785875),(1335,85765866643483),(1336,10552240204141474078734),(1337,1139547611231748280),(1338,100065758928919),(1339,11437373169657520111647),(1340,10469466139),(1341,10552375365456609140758),(1342,9335174024610325127337),(1343,1139544311555645621),(1344,8966176069101918019757),(1345,11806208974138932191257),(1346,1117019716348854414),(1347,1917024),(1348,1139547609419407541),(1349,1099011913835569335),(1350,102816485187731),(1352,1134990677303369817),(1353,136354945843383),(1354,8486186877131357364311),(1356,76473745663674068514472104),(1357,12654876294568583880726),(1358,129204428611723),(1359,127008761053350),(1360,11812552843),(1361,15705358422),(1362,61356379956211997005307926),(1363,1135009369000501275),(1365,837755296490446875),(1367,6899789433931222302744),(1369,1040455771018895529),(1370,1058457525211816082),(1371,83570400698457),(1372,128653061865561),(1373,837753100084912186),(1374,702645111263797276),(1375,9187528014428691398808),(1376,1058448729051447434),(1377,1058448729051627689),(1378,102816619585674),(1379,12013731991),(1380,138554170458236),(1381,133056612319346),(1382,138546787590233),(1383,15705358426),(1384,702614320642777113),(1385,11584825526706189361181),(1386,16643915865),(1387,136351924822074),(1388,103366643613847),(1390,128649974259743),(1392,284755528844466903997535723542),(1393,1058448729051447443),(1394,126450683093025),(1395,9334894775043202695306),(1396,80273610645537),(1398,15705358400),(1400,65287750332474189107298440),(1401,309520072249192119219465445408),(1402,737313),(1403,15704342561),(1404,15975443353523980730400),(1405,124807120396443),(1406,2398346975798534291481),(1407,710651029405472784137509625887),(1408,128104514527398),(1409,11806758473767282212896),(1410,136347495440417),(1411,100059920646177),(1412,1094478076094898315),(1413,9335147005211651268781),(1414,68915671624570731549229206),(1415,102815948390539),(1416,1292580927314640918),(1417,66496823744058005491163275),(1418,127005874397233),(1419,11806956639297712128032),(1420,1012665177679264893948108488729),(1421,10201784459),(1422,9335142471920310231127),(1423,4908625403732359422215206635520022),(1424,12765709902292852555850),(1426,842273747041968275),(1427,842274297670353043),(1428,1121496924475957398),(1429,127008761233591),(1431,12765664862997775466522),(1432,1139547609688113333),(1433,15705358432),(1434,11806753962473153822752),(1435,9187577545776241746090),(1437,11806974655895244832800),(1438,54102640413455298880331802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076283,get4 s2076283 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076283 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c12c882b12c9 0x59c5004259841a 0x26261dc84069057 0x7222a3c54704a1) (w 0x25a42d241c9884a 0x22c613988b092d3 0x22ea481cb091205 0x51c2a6406980d2)) (q (w 0xf614d803c828f 0x104a044c2e30111 0x24441d4429b88a2 0x24461dc85e88a9b) (w 0x269616382c3147d 0x13fa43ec87d0cb9 0x5fc15f49a7934a 0x166a15fc21f0376))) (q (q (w 0x1e34339459b83c2 0x2a441f386288f1b 0x26d620584090776 0x4d609a8ad10c55) (w 0x1cba25ec2310979 0x2bfc3e349d595ca 0x44409047c7855e 0xe408a4111823e)) (q (w 0x241201cc10101fa 0x26dc33041018592 0x26de333865f0cf2 0x2aa4afc95f09f5) (w 0xce423449ef8342 0x2aac08c4345868a 0x67c0ef4a0194e2 0x12a43394a258a0e)))) (q (q (q (w 0x28d658286ee8953 0x1a9252ac87d0ced 0x165c37545538aa6 0x74c47a45978d72) (w 0x98c4a341d38052 0x295e1578afc91eb 0x198433981e90c05 0x64449d41e9936e)) (q (w 0x1752301c1731586 0x295c37045d58282 0x190415e86d8936f 0x12fc0b8484d909a) (w 0x5460a881de82e3 0x5e406288a7035a 0x11ba52bc91f14ba 0xeb20e4c4690392))) (q (q (w 0x274a405c2471016 0x1d5a4e9c2731162 0x29c63b28a6d8906 0x19be35a80c30cdd) (w 0x2792547c84d0d81 0x14424f2c4bb11e2 0x6fc2854511835a 0xb640c184f7044a)) (q (w 0x6d40a34a9785b6 0xce148828f0066 0x51e30c826f0ced 0x41242bc8570c6d) (w 0x7bc4f941058602 0x27fc06c4aa983da 0xa5e04b8091052e 0x160c06d833b144d))))) (q (q (q (q (w 0xb2433680a51476 0x7c55489791432 0xd7a2c1c11f0d56 0x238c4234a2782ea) (w 0x584169829701ee 0xa5e5548a19003e 0x19cc14b8a371091 0xa5e2c18aa9023e)) (q (w 0xb0455489c5144d 0xb04554859d1192 0x3dc2b845838242 0x1676424896d126e) (w 0xa5a090c1210b06 0x1672090c12102c6 0x4864bc81211192 0x69a049c0930ce9))) (q (q (w 0x120c30741a786da 0x28a4454829e852f 0xa7a2c1c2c3040e 0x2aaa2cec2a30eb2) (w 0x204c487460f94de 0x204e48081168eb3 0x12dc452484786da 0x474091847c9193)) (q (w 0x21ec4e7411d9402 0x11f62eb8567110a 0x1ab243dc9db0c51 0x5dc2a3485590aa) (w 0x1024082840682ef 0x15cc2dd82db05b2 0xab429b876f0a62 0x2140088520910b)))) (q (q (q (w 0x23ec204802b00c6 0x16bc3f6810707b6 0x20f405787a30a66 0xab4074888514f6) (w 0x1c04393873707d2 0x1b5c37787470d3a 0x2394007402b8caa 0x1b5c072802b0d7a)) (q (w 0x29a42f1402b8caa 0x3fc4b883a880c7 0x8cc54c40e5902e 0xa441488c9084e) (w 0x8ce20888e881d3 0x238a213c3050719 0x74c07445338f96 0x12dc0ac850281d3))) (q (q (w 0x273451582f082b3 0xf7e07983de91f7 0x18ca06dc39101b5 0x19c63878671099e) (w 0x1c2225ec80f0979 0x106438d8743147a 0xee41d34419883e 0x1d544c1872e883f)) (q (w 0x2c7c39a47098e1a 0x291c33b470f8cea 0x1c543b387270c72 0x203e241888c8e87) (w 0x24064a387710ef1 0x22b24c1c3af0665 0x271631d8679154e 0x1fce37087f30c0d)))))) (q (q (q (q (q (w 0x96206dc39701b5 0x22bc183809d0132 0xc7c4d748af841a 0x103e02f840e935f) (w 0xc32449c1631125 0x24424e6c43f032a 0x15ec19749db8956 0x76a197c5a5102e)) (q (w 0x10444dc8a59069a 0x122424785c09373 0x1fbe3f789468b83 0x212a500ca950e5d) (w 0xeec1f541a98352 0x289e10183069433 0x1d8a515c4810eb9 0x5e43aa4a3d8902))) (q (q (w 0x16e2523c48503b2 0xf242c84a6f80be 0x2a661318590952b 0x2a9e3ad84810ec1) (w 0x9f411d4aa98356 0x23060d588c08477 0x2aae02881190ce9 0x1d842e083e70e49)) (q (w 0x1cd437689c3055e 0x2ac652e86ba955b 0x18dc26280a90475 0x8ee13182610ece) (w 0x1aec561c27314ad 0x2b4605b80c30c6e 0x7cc12d823b1561 0x159c2b9829505ba)))) (q (q (q (w 0x2b4408b85370ede 0x19d438984830ea6 0xa2c3ed82a7109e 0x1bb43b08aad0ed2) (w 0x1d842fe874d0477 0x25745244ab183c2 0x255c392873507c2 0x1d8414587db109e)) (q (w 0x7b430986ed03c2 0x2a9c0e2846d062e 0x2ac40e78aad0ed2 0x77c232850092bb) (w 0x110417b834f07f2 0x213c241875306fe 0xa2c3a287db054e 0x7843b08aad0ed2))) (q (q (w 0x25740c481930dda 0x1c4a17bc7610e9a 0x9ec129474d8772 0x7740bc86108ea7) (w 0x46447280510d76 0x9dc05842f785ee 0x194c04386d48163 0x21e3a280e701e6)) (q (w 0xa8c36a80f30e49 0x1f6e07181c50396 0x3cc04389f10da9 0x1f6e0b087db0e4a) (w 0x2b2a427caa90545 0x1fdc1a684151426 0x213c0438aa903b6 0x1c9407986d501c6))))) (q (q (q (q (w 0x1aec058891e810f 0x2bc05b80c30c6e 0x166410285928163 0x1b5416089550542) (w 0x38c07380f30ca6 0x64c1a784408b27 0x1b542fe87730312 0x1d6c39280f30b26)) (q (w 0x21c3ed87610902 0xf1c0ed40878c22 0x230c247823a8313 0x2c40ba85fd163a) (w 0x1da43b086110342 0x1cd409f8713155a 0x66404381ab0daa 0x184c49f85008477))) (q (q (w 0x77454f805d08ca 0x16ec14982a70476 0x14dc3b787690ace 0x1b5417b8aad0ec2) (w 0x184404381990356 0x8ee39a813f0e26 0xee412d84eb0ecd 0x2284061880d075e)) (q (w 0x184c35d87610b76 0x5bc0bc84390ede 0x7640c48aab00ba 0x1844043823b03b6) (w 0x2a9c39a813f0e26 0x252446086d48477 0x2c743b3876909d2 0x12043ad83af0e9a)))) (q (q (q (w 0x15cc37682dd04b6 0x59c05881170ede 0x4fc04387130c22 0x8ec0f087610e6a) (w 0xf844ce876685ef 0xd541b387690966 0x1a6c20382fd0916 0xbdc40a88c30752)) (q (w 0x16ec37682db054e 0x1dbc3c088110ae6 0x59c05881170a72 0x78430880870dfe) (w 0x4fc38987250476 0x17f217bc7610e6a 0x212a1e3c1ed03de 0x2c402886bb0342))) (q (q (w 0x1cd438788c50186 0x30c3e8880c8163 0x77c35d816f0872 0x73c1a6846b1096) (w 0x262c2fe899902aa 0xebc3a687a50ece 0xf1c309835b0162 0x1cd4389813f05ee)) (q (w 0x8ec3b084810eb6 0x21e3a280870c22 0x19d2058c22d1041 0x5e44a84087810e) (w 0x25242d488ca827f 0xfc0bc80ca8477 0x9ec52b42f78006 0x11ae0c98986878f))))))) (q (q (q (q (q (q (w 0x297414f81cb14c5 0x5422c9c17903b2 0x16a60d581790416 0x164c04a88770d09) (w 0x6ac2d4882111c6 0x212c02f86848b53 0x1b7c1b687c48bfb 0x181c41b8127010e)) (q (w 0x5540f681cf062e 0x25a2303c66100a2 0x184636f882f01e6 0x8dc37784a70782) (w 0x188c30389f504ea 0x26406286610dba 0x7644ff80510bfa 0x16a436081791096))) (q (q (w 0x17f641080af14ba 0x1b74303c3bb0dc1 0x184c41f86108c27 0x26405785a90d82) (w 0x1a1406286230cc2 0x14441085fd035a 0xf8408887788c27 0x3cc2d288d10a7a)) (q (w 0xf0433086df105e 0x22d404386dd0c46 0x9d411b81810dde 0x184c0ee81910a96) (w 0x26404a80c5011a 0x17f40d081ad0d0a 0x16a436081790dca 0x44652e8821015e)))) (q (q (q (w 0x7420688fd0dbd 0x5e410088ef0512 0x21c08881f30b52 0x1a1200ec0b7019a) (w 0x5e400e893d1636 0x134406686dd0b52 0x2dc308401d8cc2 0x27d450280510cc2)) (q (w 0xc10088ef04f2 0x1b7408886c102f2 0x7600e86ef0b52 0x58c0b385110d09) (w 0x4440bc801d0432 0x7636e86070b52 0x198436f836d0335 0x23bc13d89cd081a))) (q (q (w 0x1b0422c81790402 0x16a4043811103e6 0x3345618218819b 0x7431186dd0222) (w 0x6544df401d8b52 0x3360bc808b03b2 0x26644fa81cf106d 0x27ec10180cd0326)) (q (w 0x7408881790dca 0xee440a401d896a 0x44600e87c0819b 0x86631884830c69) (w 0x151a144c4810c65 0xb0451d43c182f2 0x16a64fc80868a23 0x17f61f183e50d11))))) (q (q (q (q (w 0x188c303c1390c55 0x2fe05f80868c23 0x184e31580b91465 0x21a31bc0ff0a4d) (w 0xf842d5465392f6 0x1f84043447d88fa 0x1a161a688328ceb 0x216c3fb82c313d5)) (q (w 0x247418b81e10ed6 0xa9c1b68b2f05b6 0x1d2441f8805010e 0x1b5651e875c8d77) (w 0x20e42b986ef0d76 0x1af447285370ede 0x1e4c3aa88210e2a 0x19dc32a87270c9e))) (q (q (w 0x27404a809b01ee 0xb6c377409b81c6 0x91c0f9829f054e 0x14e43b785150ae6) (w 0x1b9607188d28d77 0x1bb6028811b0ced 0x15cc3b786e50549 0x78451682db045e)) (q (w 0x1bbc15381db1102 0x91c0f982a4845f 0x14540f081d902de 0x19dc29c809b0fc6) (w 0x14402f86ed0b72 0x1bbc15386bd045e 0x784523875c845f 0x19dc04d87e315c6)))) (q (q (q (w 0x1bfe028805f0b72 0x1d743b786e511c5 0x290c16d84850ae6 0x212c44081e10eaa) (w 0x1bbc11786ff03b6 0x1eaa117c749054e 0x82c14e44859096 0x121402f85b90136)) (q (w 0x8bc151429d845e 0x5bc35d88d2845f 0x784071829d0d7a 0xa76117809b13da) (w 0x26c14e8a6f03bd 0xa9c402422f845e 0x4b40f080510fc6 0x10cc2dc81d90dde))) (q (q (w 0x220c02e86150cee 0x1aee0618714853b 0x1eac48f86e58d7a 0x19dc4ff829d015e) (w 0x49c06c8638853b 0x158428b86ed023e 0x229c04886bb048e 0x19dc4ff82a503e6)) (q (w 0x6340b7805d0c2a 0x10cc44185b90136 0x36614e81730d7a 0x193c093c6bb045d) (w 0x28b435e82c50cee 0x201415289c90416 0x57204dc0d90136 0xa8c51681cb1542)))))) (q (q (q (q (q (w 0xa7604d80d91392 0x8bc0578b0d0dc9 0x72c51682c10c9e 0x26c4f680d90e92) (w 0x49e06c8126845f 0x49c327835d0b71 0x3643a48a430d7a 0x26c14e822f053e)) (q (w 0x49c24286bc81b3 0x7b43778615025a 0xa7c0a881d701b2 0x26c14e89ed045e) (w 0x3660d5809b8cee 0x1b52093c97d010d 0x6844dc40d981b2 0x27944c589df13ea))) (q (q (w 0xee41dd86ef0c46 0x1b7a096c4110dba 0x1f020ebc6430ada 0x1a9c0eb83af025a) (w 0x12d408886e10dba 0x73c4f8412d8cc2 0x75e51f89a509fa 0x8be0f781ed1301)) (q (w 0x69214ec40d12c1 0x22620d2c16710b6 0x16942f7890f0702 0xa96043820d0a32) (w 0xd7607982af0521 0xe0649484c11169 0x60c0fb825d0065 0x16602c88dc8067)))) (q (q (q (w 0x2792219c837010d 0x80c04344858822 0x81e10380868407 0x21a104c209010d) (w 0x12fc04344b58976 0x128e25180868977 0x21a253c4a7010d 0x124426644118822)) (q (w 0x13063e58086897f 0x21a17ac49105e9 0x1284043449d893a 0x12de25b80868943) (w 0xde21bbc377010d 0x12441be43798922 0x836106808686fb 0x21a25cc4b9010d))) (q (q (w 0x14ec043420f841e 0x10562488414899b 0x21a28cc49110d1 0x23e4043453b912e) (w 0x18563c280868b73 0x21a2fcc5f9010d 0x1a7c04346438cb6 0x196e4a980868c9f)) (q (w 0x24f22bec57d010d 0x1a4c043469f8922 0x166624885988d27 0x132a26fc4df010d) (w 0x84404344cb8922 0x1aee41a80868423 0x21a372c7d3010d 0x24ec04346ed9496))))) (q (q (q (q (w 0x1c3e50680868dff 0x21a389c92d010d 0x29cc04347259516 0x1d164b380868e6b) (w 0x21a3a4ca81010d 0xa4043474d94fe 0x1d6e41480868053 0x21a10dc21b010d)) (q (w 0xc1c043476191e2 0x15e02b8086860f 0x21a3b3c7a7010d 0x124410b455b8ab6) (w 0x1da63eb8086842f 0x21a3c2c939010d 0x22a404344a5894a 0x1e9649580868f27))) (q (q (w 0xe6a3d3ca29010d 0x22d4043439b8922 0x114e22980868f57 0x84a3e2ca11010d) (w 0x12443f842138922 0x1f4647480868f97 0x21a3e9c905010d 0x1f2404347d79326)) (q (w 0x1f6e43280868f93 0x21a3f0cb0b010d 0x22740434215842a 0x1fc64d080868fc7) (w 0x21a402c9dd010d 0x19c04348299086 0x130e261808680cf 0x21a3bbc4910eed)))) (q (q (q (w 0x259404340498092 0x8e611c8086905f 0x154222bc457010d 0x6dc04345518922) (w 0x96612c8086836f 0x21a41ac903010d 0x20b4043463d8c7a 0x20ae248882a905b)) (q (w 0x21a1c4c389010d 0x160c04341d383a6 0x40608080868b07 0x21a0b8c171010d) (w 0x180c04348379192 0x1f1e3e380868c07 0x21a0acc159010d 0x8cc043483f944e))) (q (q (w 0x210e47d80868467 0x1d0a20cc4910831 0x3a404347438922 0x14ce299808681d3) (w 0x184a427c8af010d 0x22ac04346138922 0x2196470808690b7 0x692096c12d010d)) (q (w 0xe0404341a58922 0x21e24280868703 0x1b4a0dac1b505b5 0x285c15144858f6a) (w 0x7b4002449189be 0x26f4203400583de 0x8c415044df9006 0x1c9a0d8c1670362)))))))) (q (q (q (q (q (q (q (w 0x1d62118c7190772 0x1a9a150c8ad06da 0xe843cf4759960e 0x104422b43a185de) (w 0x137420886b48f3f 0x1ad635c89ab0906 0x197a3dac41109b9 0x1b1c36486c50ada)) (q (w 0x1b1611e80170c82 0x2672434c19f1541 0x113c41448778596 0xde61c883789053) (w 0x21864e88861125d 0xee4027c2ab009d 0x102c0f282db1292 0x3fc3f685d70ae6))) (q (q (w 0x7960fb85610aba 0x15762d083e10a99 0x168c3f684070c25 0xdb448686e0912f) (w 0x1cda44ec87b04c2 0x120444648a985ce 0x113c28c48ab9572 0x223c378451985da)) (q (w 0x17d43b6488f909a 0x1f7c39d45f58af6 0x1d0421184210906 0x20b404085f28e77) (w 0x1642040c73b02d6 0x19b22f9c2630772 0x155c1b6880b0186 0x1f7c35981f70e3a)))) (q (q (q (w 0x10fc21e816f05e6 0x59436684230842 0x2044f1816b02d2 0x108445d873c8103) (w 0x2060408741084a 0x16c0b2cae90d21 0x206426d4169825e 0x6b4424416b8752)) (q (w 0x15c43c68a151096 0x51c54a44218132 0xd841a844238cee 0x3cc34a442580b6) (w 0x229c183443d8ef2 0x10fe04c837d02a6 0x14035827301c1 0x104c41f40058102))) (q (q (w 0x21a454e82f70a96 0x17c2a480051542 0xd1c42f80811636 0x2641be837b072e) (w 0x104c1834005887e 0x2a74045806b849e 0x35c42f806d007e 0xdf41bd8351000a)) (q (w 0x10fc58d805f0132 0x212c03581de800b 0x17c002831f008a 0x1604c837d087e) (w 0x2c4a01fc0810849 0x285c3f14045827a 0x45c071804514f6 0x1b60d4800e80d7))))) (q (q (q (q (w 0x25e402280411095 0xeb42d2853d00d6 0xd9402d806d00b6 0xdf41cb8a0305e6) (w 0x1061bd82ed05f2 0x7c42508a2314b9 0x7740cf81ad150a 0x1161a7884b02f2)) (q (w 0x112035c34f0351 0xbe4020806b12c6 0xdec1be82ed072a 0x31c21080af068e) (w 0x1fc2002c0050132 0x57c0ae815b06fa 0x160408099000a 0x2a3a020cacd0ed5))) (q (q (w 0xa643914045911e 0x1b63bd86ee80d7 0x32a06bc43b0751 0x1a92002c0050132) (w 0xbc20cfc6ad087a 0xfc18e803b0042 0x86040836100b6 0xbc201dc9850fe5)) (q (w 0x2043e6403f8102 0x1e040800680b7 0xcea0d4c0811231 0x2044a1424f8102) (w 0xbde04083f885e3 0x27aa17cc0810669 0x20452f431d8102 0x86e040821a866b)))) (q (q (q (w 0x178a19dc08106d5 0x2042b7436b8102 0xdf6040860886f7 0x68a1cac0810f91) (w 0x2044c041a38102 0xfe604087f0872f 0xd82210c0811331 0x20452243618102)) (q (w 0x18e0408062884b 0x210a0acc08102b1 0x204117443b8102 0xe060408380845f) (w 0x231a040c0810741 0x34a091c1230186 0xe8619480d1084e 0x198443e8a57028d))) (q (q (w 0xf120a3c25b09a2 0xf1630c86650176 0x1832090c1210275 0xf2a09dc3e1129e) (w 0x1dd2213c6f30186 0x98454184cf051a 0xb8c17083de851b 0xb8c1708b2087bf)) (q (w 0xf7e1ef8662887f 0x107a250c4b9007d 0x1be220fc2e305be 0xc322a5c6fd0906) (w 0x1d34503806f084a 0x10443da81ab00ae 0x1be213866280af 0x1bd41ef883b084d)))))) (q (q (q (q (q (w 0xd8c21343df8cc6 0xb8433186f50de6 0x126c0f988e301c6 0x176c11e854b00ae) (w 0x120437d82e305ca 0xd8e1ef86c30dfa 0x1be1b185a300dd 0x107a1b1c0af0ea5)) (q (w 0x1b921efc43f1076 0x258c312442794c6 0x1bc35483af0776 0x15be2be864e887f) (w 0x269a2b8cafb05a5 0x141f58b2907c2 0xb8425b8675087e 0x1bcc10686f505c6))) (q (q (w 0x1b6c3318131109e 0xfae37b806f0d52 0x28644cb83630c49 0x4c41f5870307ce) (w 0xb7c37986f70cc6 0x1bd436d82e305c2 0xd8e03786a9041a 0xd8c38083df0ded)) (q (w 0xf7e38186f30dea 0x20d427782c90c89 0x1bdc33186f30772 0x1c0437a806f0d52) (w 0xf7e05783df06c6 0x1bdc37983b90809 0x1c041ef825901c6 0xb8c17082df06c6)))) (q (q (q (w 0xb8637a806f0d52 0x1be437d84111525 0x1bc35484830902 0x28121b1c4d10dfa) (w 0x7241d983f90696 0x156c0bc8b2b0ec2 0x1be437d834b8822 0x1bc35484830902)) (q (w 0xd8c38082e10dfa 0x189413d891e85c3 0x107c05783bb0e02 0xb7c37983cb074e) (w 0xb7e03786a905c6 0x26421b1c2ad15a5 0x168c16f43a7926e 0xb940f9849b0bb6))) (q (q (w 0x152c37b82e105c6 0xb742cd811a85c3 0xb7a171c57b0a7a 0x2bc12d82e30b4a) (w 0x4c4170882114ba 0x5e437b86db0cc6 0x1be2a5806f0d52 0xb7e321820f0299)) (q (w 0x1542170c2c1110d 0xc1a172c45104f2 0xc1e10680f715f6 0x23521e5c24b0da5) (w 0x94412b82db007a 0x1df43b7825b0ae6 0x76402881e10232 0x5e400e81ab0f5a))))) (q (q (q (q (w 0xf7e263803e807b 0x53a1f5c1310de1 0x1dcc0bd41af835e 0x27241cb44058f5a) (w 0x107e0d587731416 0x21c0c481a10639 0x27ba18ec55b0822 0x22dc53d443f82c2)) (q (w 0x45a24dc28b14f2 0x156c38f44c7916e 0x152e3918483046a 0x37c046816903b9) (w 0x13ac0cb819301c2 0x9fc08f8161099a 0xd8403b408d8d56 0x4bc0f7801f00ba))) (q (q (w 0x1aac04683cd023e 0x16ec01d8490803f 0x169440b86d10af6 0x236c1d580e301e6) (w 0xebc04980550186 0x12741798a5d002e 0x139c1158a2f09e6 0x7840f7819309d6)) (q (w 0x13ca01dc01f0a96 0xec11581750afe 0xbc419c83148077 0xf3402e83610bf6) (w 0x9fc01d4077879e 0x1f9414b87648077 0xfcc426879d1006 0x30c461408d825a)))) (q (q (q (w 0x38c3ce81e900aa 0xb4404680a50226 0x17ec1a9833f049e 0x53417880770636) (w 0x3c1d783cf0956 0x139c39a818d02e6 0x7743b981ad09d6 0x5840b1888312de)) (q (w 0xec2ad827f003e 0x28dc2b8853280ef 0x2360b081631426 0x1f043dd87c714e1) (w 0x1e5c0f440df8126 0x23406f879c81c3 0x14401d855b0a96 0x1de03b834d00be))) (q (q (w 0x13f427d82f7059d 0x764418880508ca 0x12dc3e283cd079e 0x5840b18077106e) (w 0x1de01d855b04fe 0x1f043dd895b14e1 0x15c414f408d8f3a 0x137402f849d0a66)) (q (w 0xebc04687730356 0x64c10a84eb09ce 0xec2ad807703c2 0x7c2a5816102c6) (w 0x95c05d403b84fe 0x3cc2634077815e 0x114c14d873481bf 0xf4c1cc81a88227))))))) (q (q (q (q (q (q (w 0x62c41b82eb138e 0x2012089c03b0226 0x44c209414d8afa 0x27fa089c837029a) (w 0x534089889f08ca 0x1f140ec4169906e 0x53444f846502d2 0xbac089843b042a)) (q (w 0x1fca0b4c8370076 0x6362b985bb05b2 0x1eec05d87790125 0x42403c818d0ede) (w 0x13ec15382cf0216 0x27fc42c846509fa 0xc4c39a825b04f2 0x5a41e9830f0622))) (q (q (w 0x534089843b042a 0x20dc25b83af05d6 0x7c2a5816102c6 0x1ec404940798076) (w 0x1dbc00b87bb00aa 0x7c2a588590213 0x42e01d82eb0876 0x205c00b80bb0755)) (q (w 0x42c209844105e6 0x62c0ca83af0076 0x1d92085c4e30ade 0x101c34d89350902) (w 0xebc08585bb150e 0x44e2a5801f00f2 0xc141138a4d0ec9 0xf941f180d301a2)))) (q (q (q (w 0x102c05c892105ba 0x1ce431d86f1080e 0x5a603786a10e96 0x1b844a388590d91) (w 0x7c2a581690d36 0x96c03c80170076 0x62e34d86be82d3 0x16ec08981690d5e)) (q (w 0x152c08585730a4e 0x42e1d78079003e 0x1dca089c4f30455 0x44c21d81090d0a) (w 0x13c41e984710616 0x5a617584ab0972 0x63c20988310211 0x15bc27384510326))) (q (q (w 0x16ec2de85f702d2 0x42c1d783e70d36 0x4262a5801f0076 0x12e41e9830b09e5) (w 0x1e740b4c45109ce 0x42601d810b0212 0x29c401d810b02d1 0x299a084c0790212)) (q (w 0xec13c820f018e 0x5cc128410b8212 0x42608482790216 0x9e4275819313ad) (w 0x156c3af410b8212 0x1d9424184810eae 0xb7443a862082d3 0x1a6c2e2857b12b6))))) (q (q (q (q (w 0x1b9c2ad86e8831b 0x17dc2788489031a 0x1a6c24085bd0906 0x156c397419587ce) (w 0x65e24084830e62 0x116a0cac169032a 0x188c0d4c2af0b82 0x5c1f38abb0776)) (q (w 0x6560b48195032e 0x1ccc3758af30da5 0x5a60b48195111a 0x5a2026c3e70099) (w 0x1d7a0b4c8a50956 0x120c24087570f6a 0x104447541958eca 0x42c0ca8168832f))) (q (q (w 0x7c01d80790212 0x52428641e98a96 0x984486824306de 0x1f020f7c2b70172) (w 0xbcc08981ef032e 0x158c40b86b5128a 0x10740e085c50b76 0xeec026869b06e2)) (q (w 0x5c45284ab02fa 0x1ed431841138516 0x18cc0bec6350906 0x5a408986350902) (w 0xec03c81090216 0x44e2a581e9003e 0x6ac2668b0109d5 0x44c543816110b2)))) (q (q (q (w 0x1e4084810b02d2 0x7e2a5801f0076 0x1ce402085910de1 0x4262f987868077) (w 0x1d943998ad50efd 0x98c59d81090af2 0x1d92084c0170f82 0x110201dc2630076)) (q (w 0xeac02882f312de 0x16ec29e881712e6 0x42e06181750b8a 0x42c34d803b0de1) (w 0x5c1dc89ab0126 0xf8c473403b803e 0x1dca085c06f07ca 0x284c03483f9069a))) (q (q (w 0x4cc2f2411380ce 0xec4258832a8267 0x16ec204869b0602 0xf9c29b876f0bee) (w 0xa9c3e9416980de 0x13f41668924832f 0xbe423c41c183aa 0x1f640ac84130622)) (q (w 0x74c22b87350eb6 0x12ec3d54159896e 0x73c21941d58702 0xfe20f4c31d0342) (w 0x7be3eb82c1058a 0x38c465845d0ce1 0x16ec3fa85c50a7a 0x20bc4938724842b)))))) (q (q (q (q (q (w 0xa9c15784ab0da2 0x16ec3fa84f709e2 0x1c92127c5bd0bee 0x13d412bc4ab000a) (w 0x8544178259054e 0x7412785bd0bee 0x2c544a4421587ce 0x4e410a86d1128e)) (q (w 0x8562e2857b003a 0x4e410a88ab080d 0x2ada09cc3e7003a 0x280438642158906) (w 0x2cd210ac215049f 0x63c2a3427f84b6 0x107a0c7c27912b2 0x25cc472805101c6))) (q (q (w 0x4dc3a785348537 0x173a09bc7650ce6 0x4dc08382250662 0x17dc298874f0d2e) (w 0x1d9445e81830a6e 0x1dbc2b988910ca2 0x4dc0df86730232 0x4643b785731122)) (q (w 0x143c06a41378ce6 0x4419380310386 0xf7408384f7010a 0x14c42fb8117123a) (w 0x15cc2ba876f0fea 0x21e2008c06f07da 0x144008889103c2 0x1d943a783ed026e)))) (q (q (q (w 0x194433984590d2e 0x1e3c4c440118e46 0x3563c884d8810b 0xd8a09bc49f0ce5) (w 0x1e8a0c1c9bb0ff6 0x1b4a0dfc4070fda 0x1bac15382af0fae 0xc07b8ae68387)) (q (w 0xbcc17a844281ef 0xeb459d822b02de 0x1454408857314ee 0x2082112c5390ede) (w 0x111a15bc20f018a 0x136c1f283e30442 0x2b54148898909b2 0x1a5c3a883cb0e22))) (q (q (w 0x15cc2b287630e46 0x15e43f685770f02 0x4c4129825b05b2 0x1bc39986730dd6) (w 0x94c26981b31042 0x1cd2166c0c5041e 0xb3e3e286bb0872 0xb46062820f0ea5)) (q (w 0x1bac3b281c30e9d 0x7041f089da8387 0x8aa0e0c25b0a02 0x1c4441081c108ee) (w 0x19cc3758131041e 0x70c3b180c50e66 0x9dc16882cd054e 0x12120e0c76709a6))))) (q (q (q (q (w 0xb4416681c10496 0x223405b84ee8383 0x194431a87330e22 0x70e0e086730e46) (w 0x170c26d82ff0215 0x1cfc3b1826f1132 0x1a6c20385390f02 0x1c44267876f0b76)) (q (w 0xb3c12a42cd8262 0x74c35d809914ca 0x1b4c13382cd0cea 0x1a6c1f0876501ee) (w 0x1dbc2b985bb080e 0x70c388888d099e 0x1bac09881c10c6a 0x1ccc3398723041e))) (q (q (w 0x7cc1b286748133 0xebc369829113c2 0xa40748907054e 0x1ebc1f38765096e) (w 0x14dc2b3872307c2 0x143207bc5391022 0x87c0bf83650b56 0x7cc16c82dd0cea)) (q (w 0x29dc21786eb0366 0x1d6c2a7825b124a 0x30c39f8697106e 0x1dbc2b985390a2a) (w 0x55c0b4417f91ca 0x11742e885e108e6 0x232c19182290b0e 0xedc1d8817f0eca)))) (q (q (q (w 0x101c2af83af111a 0x20e42fb85bb01ee 0x1cfc47285370ede 0x1c4406187330e46) (w 0x127c0abc06f09a2 0x26435c873300f6 0x884085407b8ce6 0x16ec26c84070d36)) (q (w 0x14e43b782fd0f02 0x239446d88c3085e 0x165c09881698186 0x1d8c35c873f0dd6) (w 0x1c4403d8ad502ff 0x26439986730e46 0x884181810a80f7 0x136426d84070d36))) (q (q (w 0x14e43b787810b76 0x42e08b88c311b2 0x16020e0c06f1261 0x1bc17441c380de) (w 0x9560378586843f 0x1622166c06f0d11 0x1bc28242cf80de 0x8a6037822885a3)) (q (w 0x20a174c06f0ba5 0x1bc4e0408380de 0xbfe03784b285f3 0x2185c06f1225) (w 0x1bc142400180de 0xc3e037838c850b 0xb5a189c06f092d 0x1bc29042d780de))))))))) (q (q (q (q (q (q (q (q (w 0x4160378104862b 0x17f218ec06f1109 0x1bc1d0432780de 0x1e603c850880df) (w 0x17e441b874503ad 0x12dc1ff83990726 0x2c0a195c0790052 0xd043758b3b12ee)) (q (w 0x15ec195821b04b6 0xa41f084070b8a 0x1d9425b807909fa 0x541688a968053) (w 0xeac07880ed032e 0x30c47289730ca2 0xf9c34b873f0ada 0x205c2e2853d0af6))) (q (q (w 0x1a6c2de85f70b76 0xa442486eb0e22 0x1e612580570d72 0x150c29980e300f5) (w 0x13b403c840f0456 0x1f8a014c24b0052 0x1e840084079860e 0xa2c00740118ce6)) (q (w 0x86e40d800e832f 0x214a125c4bb0b05 0x183c08e4135826a 0xcae3098706823b) (w 0xcc60618b1111c9 0xce642480c31355 0xcfe39c83eb0cf1 0x12bc0fc82d10599)))) (q (q (q (w 0x27c1a341f98486 0x27e32d85b904ea 0x14e4408886b1319 0x2540948ac1138a) (w 0x94c31d8679015e 0x1bc400182011162 0xe38b837d0e52 0xecc02f884b0829)) (q (w 0x130c1294201835a 0x1f5a1a0c079041a 0x9cc13b86a3038e 0x25e431d80790682) (w 0x1c92094c6f10252 0x1441a8acd117e 0x8343b586f11042 0x1b64372825b0826))) (q (q (w 0x2204028863c838f 0x109c1a0c2a701c6 0x6ac14f88e300f2 0x71c12d86d9041a) (w 0x83441a8252838f 0x2dc277865686c7 0x9e431d8a9103de 0x1ca414581c704f6)) (q (w 0x237a0e3c7390e2e 0x2c9455a81ef0472 0x2b240b984c3000a 0x1bfc129836314ba) (w 0x71e33c820d038e 0x4a60e381290cf1 0x1ca41f980e7108d 0x25c426c41c78cae))))) (q (q (q (q (w 0x14641ef437184c6 0xe06178827d09d2 0x7c2017c02f05b5 0x1660d6815500b2) (w 0x6e615981b909ed 0x34c03e800b0001 0xf941874001805a 0x101c20583050016)) (q (w 0x14ac3f680d301a2 0x90c46c802d0ac2 0x1f605a812b133e 0x102c00580f100dd) (w 0x34c08b87d5080e 0x4ac29585170fda 0x124c466400b816a 0x87c0fe80f107ca))) (q (q (w 0x148c292855505a2 0x3403f838f0146 0x4ac06980d10612 0x7e4142400d8442) (w 0x3c400983e50606 0x45c3ea84070816 0x149c296876f0b8a 0x136c1228221001a)) (q (w 0x2c2f6856110da 0xf2409580b500fa 0x1dbc3bc83ca801b 0xf2a037c12b0a4e) (w 0x1e6a03fc67301e6 0x6ec0c283e507c6 0x15cc2dd82dd080e 0x147c182876f044e)))) (q (q (q (w 0x34403f88c3022e 0x19cc095806f01a6 0x197a037c6eb0792 0x210203fc6c10262) (w 0x183205ac2930ff2 0xa8a069c3e10a02 0x247a095c1c50396 0xb1c44a40b18162)) (q (w 0x1f6415a84fd1002 0xc520c2c179143e 0x9e40bb40318062 0x8bc0ee417794fa) (w 0x5de0bb82e48377 0x1b020e2c18f08f5 0x129a0f8c6df01e6 0x129a0fcc209096a))) (q (q (w 0xc620fec237045a 0x1fc364422180ba 0x77c0c8842080ff 0x120c09b419183ba) (w 0x121c491413793aa 0x30c3d888070a6e 0xbf400a8088844f 0x30c38589e10816)) (q (w 0x168c21789e7005a 0x7dc3ba85610fda 0x25cc0098246846f 0x4e061876f01fe) (w 0x12ac2b188d7094d 0xa1620389110b8a 0x18ec38b80b7038d 0x287427441c78cf2)))))) (q (q (q (q (q (w 0xa4e00b800f04ea 0x180424082211571 0x2ae2159c62b06b6 0xc5c22f840d0392) (w 0x18a41b683d9092a 0x16ec2ec87f50c4e 0x1aac15ac62b0812 0xacc0b084c507c2)) (q (w 0xb962558467096e 0x185c4ab84810cf9 0x18ac31482b507d2 0xacc0b08627098a) (w 0x18442558467096e 0x22343158a9105ca 0x14f43d8861885cb 0xc0e31389cf0bba))) (q (q (w 0x2234240896d1571 0x186405d881301c6 0x18a41b683031576 0xc1630f862b0c4e) (w 0xc0e31486110605 0xb2440980e71579 0x184418286190176 0x187c31583031576)) (q (w 0xdb41d78467038a 0xf12181c6270c52 0x273c2ee853d0f62 0x12040d58ab8860b) (w 0x2aec1648217111a 0x100c2008617060a 0x18ac314830307d2 0x119c0e2861f0c4e)))) (q (q (q (w 0x1314172862f075e 0x2a4423384ab096e 0x123416e41c58c56 0x1fd42bd85bb111a) (w 0x18ac30c87210b62 0x119c0e284e904b6 0x188c3088629075e 0xa040c2862e85cb)) (q (w 0x93c0d5844f13fa 0x223424084831572 0x18ac54882e51576 0x71445284e909ca) (w 0x18a41b683af08ce 0x257c31741858c4e 0x612181c8a51662 0x2a440e2830307c2))) (q (q (w 0x6161d784670c56 0x75c43180610e89 0x287c27e406188ae 0x147c33a82a70492) (w 0xb940798365074a 0xf8412d86270c32 0x184445280610c42 0x61422b8a650c52)) (q (w 0x13a43158a910606 0x188c1d78467038a 0x23640f986748493 0x2ec17280f306ca) (w 0x18841f0825b0c32 0x13a4452830300c2 0x2a440e281850c22 0x18a41d784670c56))))) (q (q (q (q (w 0x1e8a0c2c2490c3e 0xabc2d585af015e 0x2b120e2c0f30e42 0x1cc3004249904a) (w 0x26d40f0806506a6 0x1fd42bd85bb05ba 0x11241ed80510b62 0x9d431789f701c6)) (q (w 0x13a4452802504b6 0x18a4315862709ca 0x92431186110c32 0x68c55789f6804b) (w 0x1ffc2a340658c5e 0x1940bb895904f2 0x185c50e84bf05da 0x92401284ab0ffa))) (q (q (w 0x184431181c51576 0xf9c2768467075e 0x189c1b681850c56 0xa02012c6190c52) (w 0xebc27488a510c6 0xacc446406588ce 0x1efc25582b50c5e 0x16ac55d80e300ca)) (q (w 0xdb440980e70c2e 0x61431583e70c4e 0x186431480250176 0x171c3c5814280e7) (w 0xe8c17788ab08fe 0x1943df84bf073e 0x204c07180e70c2e 0x2ec2d58abb09da)))) (q (q (q (w 0x189c1b6818507ce 0x9431586190c52 0x96308807302c2 0x8541fc81e90271) (w 0x18ac31483af0cb6 0x119c012801f030a 0x1174243830a80cb 0x159c2fb82290372)) (q (w 0x22cc40385370646 0x186405d80f30f62 0x189c1db83b10c5a 0x1114032861f07ce) (w 0x940c286290c56 0x13a40f5881280cb 0x1ce3a284b506ca 0x19455d817d1155))) (q (q (w 0x940c284ed0c56 0x1e641e040258c22 0x10a032c00f002e 0x10e00785ff0436) (w 0x1863ad84b700c1 0x63c32d855703a6 0x45a09cc017001e 0x15d429b82d9019e)) (q (w 0x7bc55e82bd036e 0x38c36e81bd0cca 0x63c32d855713ee 0x2a440078017041a) (w 0x1c141d784670272 0x3a2067c0250776 0x1f6c543406180c2 0x10c0328aa281d3))))))) (q (q (q (q (q (q (w 0x2a8a021c00f058e 0x4fc1a684150392 0xa7c07d8a391102 0x27dc00b819d14a6) (w 0x27dc10d800f0aae 0x63c2ab80430492 0xeec00b800f0526 0x1960128467075e)) (q (w 0x17ac0bc880f049d 0xfda09cc467075e 0x16cc13589470266 0xb3c0e182670a26) (w 0x16ac3b783250ae6 0x4ce05b843d0ef2 0xaac2b981b501bd 0x1aac3bc81330ede))) (q (q (w 0x2dc395868f0dc2 0xed41df80df8cd2 0x1c1c012871906da 0x2b6448f413380ca) (w 0x1ccc241824f0f32 0xebc233818f0b16 0xe141f98812827f 0x4fc12489f701c6)) (q (w 0x63c09c86ab0e5a 0x1c641b68467075e 0x1c1c0128669016e 0x4e603281330d92) (w 0x85c15382c50269 0xa6a09fc669033a 0x1ccc2408ab9044a 0x1c641b682610e0e)))) (q (q (q (w 0x1c1c0128669016e 0x4cc36481390d5e 0x1aac03286e100ca 0x13a411689d880cb) (w 0x4ce38384b501be 0x3a63ad80e904fd 0x1ce44a387bd06b9 0x37c133836f01d2)) (q (w 0x6cc395823d0dc2 0x159c00f813307f2 0x1de43b785730a6e 0x1b2438c8707016e) (w 0x26dc39c40df8cd2 0x1dbc2b980f301d2 0x1c6438380b70ef2 0x19a406f86af0d92))) (q (q (w 0xed4364813307f2 0x33c38c8707077e 0x119c00f83af004a 0x218a06fc6ab00ca) (w 0x1cc27483f3070a 0x19a405b8719096a 0x37c0308707004a 0x33c1d78467003e)) (q (w 0x7a4127402580ca 0x119c24084831572 0x941fc888d00ca 0x1aac0328467003e) (w 0x218c47984e8804b 0xcc4218819a80cb 0x6ac4608b3680e7 0x37e19481c0819f))))) (q (q (q (q (w 0x1c42074c98d0e4d 0x1c1c36e826f0b22 0x7cc1ab41338e2a 0x22a432a87e7120e) (w 0x2b8403680e307c2 0x14f445685d70b42 0x19dc2d2859f016e 0x4cc39b87270e86)) (q (w 0xdb42ae4139804a 0x14f429683128287 0x50c391417d8af6 0x63e1378591030b) (w 0x63c3e041b5803a 0x293c3b241b5836a 0xf4439441b784de 0x9bc2c881b70d8e))) (q (q (w 0x6d408881b9804a 0x108c33941b5804a 0x6d40e0c0b70cc2 0x6d601281330272) (w 0x4cc0888025031d 0x22b20c7c139004a 0x14f429688ed0002 0x1ca444d82230bde)) (q (w 0x16440db868b0cce 0x1bc2000c02504de 0x63c00086df0a36 0xa2c09c80250266) (w 0x9409981c1036a 0x3c40be85a4831f 0x2dc150826f0752 0x1c6433486e106da)))) (q (q (q (w 0x4e40c7868f0e56 0x1f2099c0250266 0x1b5c3f381f307de 0x22a4472877901c6) (w 0x15b42d0853d0caa 0x1d0c33b80b90b4a 0x1c9c3a3869d0d7a 0x1f60998017004a)) (q (w 0x4e62c88185002d 0x4e40dc828b0001 0x2ec00b80250716 0x67c33f800c8003) (w 0x5ac1eb80f30836 0xdb42d08ae10542 0xd0c19482368273 0x29842b087ed112e))) (q (q (w 0x1a2c38d86ad0d8e 0x1adc4c641398272 0x4e432e86670cbe 0x1b8c570800c8273) (w 0x198436f86830d4e 0x1a843a5800c82d7 0x4e4145816a82fb 0x9405d800107de)) (q (w 0x603e8133002e 0x149c29e83130dc1 0x3c407285a50ae6 0x69c05d82650656) (w 0x19a439b86af0542 0x4347872b0e32 0x1aac0998017004a 0x1f616487d68003)))))) (q (q (q (q (q (w 0x342072c7ef0d35 0xa4405182ab1632 0x87c16781fb0a4a 0xd9c1b783290aaa) (w 0xea41338407064e 0x20442b985bb05fa 0x170c46185670a52 0x3cc29b85390ede)) (q (w 0x1d1c11e86d700da 0x2dc27786ef0d3a 0x1f92036c6770e4e 0xb9c12c82a704ae) (w 0x1f457d87d70ed6 0x13bc32a806d109e 0x1c9c38a8677016e 0x19cc05b806e80db))) (q (q (w 0x4441378591001e 0x1c8c012800100da 0x1b4088826f0b22 0x1c92037c001004a) (w 0x17a446684ab06ca 0x25d2051c3e901ce 0x1f43eb8717054e 0x199413780a30c8e)) (q (w 0xa92051c6dd0e0a 0x28c04980d184de 0x1e40d58aec8147 0x1bc051812d003a) (w 0x1b6012800100da 0xbcc3c088890c29 0x3cc3bc88150a72 0x1c1c037c669016e)))) (q (q (q (w 0x1c64370873704de 0x1de42f8881480f3 0x1cbc33480b701e6 0x1e454340a38e0e) (w 0x401286c90146 0x1c64370873704de 0x344334407980da 0x1cdc383800100f2)) (q (w 0x1b6355806d0dc2 0x5bc21a85a90ea9 0x3cc46d880d05e6 0x2e436a87270cee) (w 0x401286bd0dae 0x1e6036838b002e 0x197c006c1030019 0x1a9433f86cb0d8a))) (q (q (w 0x19cc343817e8173 0x4391801701a3 0xe2c01280790b22 0xd9440f407980da) (w 0x39e20382850b76 0x1734245842d0899 0xd9c1f2825505fe 0xbf41d484070d36)) (q (w 0x230c3c088110b76 0x3cc29c876f0b86 0x1ab4352865d0ef2 0x44613282710d62) (w 0x14e4085878109a9 0x1984099c77901e6 0x5c08886a70172 0x9405d86ef0dbe))))) (q (q (q (q (w 0x1e603c806d0002 0x19dc00585791675 0x1c9c3a3869d0d7a 0x164435c400b8716) (w 0x1dbc14d80928173 0x2e400b8b3b0ae6 0x1e400080250016 0x26ac005c06d0716)) (q (w 0x5fc04940b980da 0xf842c8854d07aa 0x5f433c4111802e 0xa2c1f383e90222) (w 0x2e411a801701ce 0x401280bb01b2 0x2c036838b00f2 0x2c03686a68017))) (q (q (w 0x4b400686608173 0xa2c13286830dc6 0x1e400086ef0172 0x2e00586df0016) (w 0x1c64364806f0145 0x2a1c3578265002e 0x2cec3b8829a801b 0x1abc00b866900df)) (q (w 0x9940068a870dc2 0x9400587370d5e 0xe52000c06d0002 0x1aac000400b858a) (w 0x188416483a68003 0x14f408b877901c6 0x50c4c6838b0b4a 0x13bc30b86270c72)))) (q (q (q (w 0x18d2006c001004a 0xd9c1f282ff0916 0x16ec17e83a9080e 0x205446187811022) (w 0x1de407985390ede 0x12ac06a406d89da 0xa8c0f987930486 0xfbc08580e30fce)) (q (w 0x1884164807d0c3e 0x18e4316800d00da 0x13bc30b86230c4e 0x3600080250c52) (w 0xa9c12d83630715 0x18841688a971676 0xeac07880ed002a 0x17dc08b811b0ef2))) (q (q (w 0x16f42bd853d102e 0x1a6c2d085c50b76 0x94006863b07ce 0x188c313861b0c5a) (w 0x12f2006c0010c52 0x185c1f089570426 0x18840798463119a 0x4313836d004a)) (q (w 0x2ad40d7818680db 0x1b4265820b066a 0x1864057825b04a6 0x18d2036c0bb0002) (w 0x9403680798b22 0x1b600086230c72 0x1f61f482ad037d 0x142c0d9817310ad)))))))) (q (q (q (q (q (q (w 0x1872051c61b0c5a 0x83c05182d1004e 0x9b4134807704a6 0x2bc31c861b04b6) (w 0x186406080bd0176 0x1e4013c0010c4e 0x188c31c802500da 0x245c4c7406d8002)) (q (w 0xf9c1b684ad0106 0x1a6c2dd85d9102e 0x185c183825880ef 0x9c07282230c42) (w 0x2ec036863b00ee 0x18ac303800d015e 0x18e4313861b004a 0x18a430c862308b2))) (q (q (w 0xdc41d4400d8002 0x9e3c085151022 0x342a0406d8a72 0x88c32340018002) (w 0x27dc129821b04b6 0x401287070492 0x3638b800f002e 0x46c0f0805103b5)) (q (w 0x1f642bd853d05ba 0x1cbc2088a8680f3 0x96c03c85c5080e 0x74c1f0850308ae) (w 0x1e60008025096e 0x247c051cac714b9 0x12dc1638a508173 0x5e422a40d58002)))) (q (q (q (w 0x252c52883110302 0x41be899b098a 0x1c063869e81b3 0x146c36c40e5884a) (w 0x28c05840e78d8e 0x4058c2750147 0xdb41f385aa81db 0x150c001806b0217)) (q (w 0x9407380ed0402 0x4072827501b2 0x1a62001c00f016e 0x1314544850305d6) (w 0x2b2206cc00104ea 0x39c0518acf0216 0x39413a800301b2 0x400780b7004a))) (q (q (w 0x28e13c82128007 0x28c438c8a9b0d91 0x3c05b80250006 0x1b3a001c0010146) (w 0x10545048acf0666 0x3c05b80250172 0x28c05c839a8147 0x28e00181670002)) (q (w 0x102c428848f0e45 0x1714028898d1462 0x5e417181910b4a 0x7412d8167004a) (w 0x39600780b701b3 0x3943dd833300d5 0x3c05b80250146 0x138425340038006))))) (q (q (q (q (w 0x5742208365041e 0x14402f834f0f12 0x9405c81790322 0x27c1fc800f0002) (w 0x29c2051c001003e 0x1a6c20383e103a6 0x1de43c78001004a 0x1eec3ce806b016e)) (q (w 0x400f809f07f2 0xc00780b70146 0x22b407883128007 0x15ec29e852d04c2) (w 0x1a94360867f0d96 0x2dc4c683330b4a 0x145c2b983128147 0x158407f80ef0a56))) (q (q (w 0x9840fb8a6111b2 0x1c6c36f86ad0d8e 0x28e05b80a30d16 0x4072c0870da1) (w 0xa540cc81508223 0x129c27381f30872 0xd940fe81f90946 0x14e42b388110752)) (q (w 0x44407987790a6e 0x12d400780b7004a 0x28c04382350002 0x4012800f0006) (w 0x4e644582e28223 0x13a40f9884500a9 0xea41b281fd094e 0x12d401285151022)))) (q (q (q (w 0x1de43dd416b8002 0xc4a0bec00f016e 0x1b1c43d828d0c6e 0xb4345871b0d5a) (w 0x5f405b811b115a 0x1f040b585770a72 0xc05180b70222 0x1b42016c025001e)) (q (w 0x1a6c3af411183d2 0x1204374873100f2 0x16ec1d4836f02ae 0x3cc29c876f1022) (w 0x9411a89ab0ef2 0x128203cc00f0002 0x1e943c289410636 0x10a408880790822))) (q (q (w 0x1e6000801f07f2 0x1b640c681e1087d 0x55e36486cf0d8e 0x2b22046c1e10119) (w 0x23421f8b330d36 0x1ac3bc876f0b76 0x1f040ac8157004a 0xa041fc80b700f2)) (q (w 0xc051801f005a 0xe0008025001e 0x1e00380c70675 0xb600080ed02ee) (w 0x3203cc97f018d 0x36405c400d8086 0xb403c800d016e 0x2c9c3f4400d803a)))))) (q (q (q (q (q (w 0x2a8c0a281ab0766 0x2b3c5708b32805b 0x2542888ac10c9a 0x7fc1298b1b018e) (w 0x10e000802504ea 0x2362a3817306f9 0x10c0468279000d 0x2dc0008415005a)) (q (w 0x3420a8001005a 0x1054034822a800f 0x1e001800d000e 0x15cc3f5889d1675) (w 0xa6c29c876f1022 0x401280cf00aa 0x1c53a80170006 0xe7410280a0801b))) (q (q (w 0x16640a7837907a6 0xb600089c900ca 0x14e4408898d0469 0x250401680e3115a) (w 0x4012800d05ea 0x1c0648a75002e 0xb2426e402d8006 0x220a021ca3f06f6)) (q (w 0x85c02184f3069e 0x1444ca40438356 0xbd4517868d072e 0x4012802d0086) (w 0xb600380170006 0xf841f3894f1591 0x345678b330b42 0x5c0018001004a)))) (q (q (q (w 0xe5a006c00714ea 0x1a6509834d0ee6 0x1054001800d0456 0xe1c08d400d805a) (w 0x22041f981c700a2 0x20ac10b82a7058a 0x59c53a8001033a 0x59c0b0813f0502)) (q (w 0x1e0038003001a 0x27c410807907f1 0x36000801f041a 0x218c1c88abf09cd) (w 0x14f445680e300ca 0x1d141b283a90b4a 0x5c0008025096a 0x72c14f402d94ea))) (q (q (w 0x67458781d90982 0xa9c57e812c80f3 0x27dc14f80e315f6 0x1e421c84e7093a) (w 0xcdc221408d833a 0x205445682f30a72 0xe5414f80e303e6 0x2862e08802812b)) (q (w 0x4d409683f30052 0x23404a82a7058a 0x3544d58235032a 0xfe4140819d03d2) (w 0x3400b8a75005a 0x1c00f8003004a 0x284008400d8002 0x1e741f982a70252))))) (q (w 0x7bc3a487e10f82 0x213c04f841307f2 0x46000801f004a 0x104c4718499019d) (w 0xa610387450d26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2031768),(1,837753095722360857),(2,1728663),(3,684610367426650137),(4,1053941280395296874),(5,6899861498672421486706),(6,1040415078954033177),(7,1523798),(8,8486344547652227448864),(9,124824800856404757194203143),(11,1491030),(12,103375185313602399407587400),(14,15503646784),(15,16711491698),(16,7822311287950268309643),(18,1245273),(19,1042382087327481035551121268758),(20,1121522763603288178),(21,86447346525261846580297759),(23,284745856294081232413839851546),(24,2767164743340441853958),(25,52174531574135881825911143057186021425),(28,66497856892333821424468114),(29,41875428523055414997531773833889669152),(30,71032915140395255606796314),(31,14228750536),(32,138555109113945),(33,616565172479259771615548113011),(34,138550948626493),(35,8744666513181148037259),(36,9003006506854553919602),(38,37783211994024354503131168),(39,276878198151856822737083150989925393887339331652485154),(42,14564114486),(43,1058472918575923314),(44,71031845184194746231505035),(45,1040430481446068370),(48,9335174016364054904946),(49,842273747176202390),(50,1121515067021893786),(51,124257364779122),(52,1058470169796837548),(53,1884250),(54,710614156798999121878155976726),(55,581888338956221946707763789855),(56,1035952721482965170),(57,1282437145754741668977888429077720854991986714),(59,20771641890459601515178760084308377632),(60,102815948390514),(61,80821755969562),(62,30409133005208372273917908122161356826),(63,12482723873),(64,8154420248466060157078),(65,19109802627395240610011181250072821792),(66,10588976087196683132960),(67,1121525515335147634),(68,2028471242300489109506482273075206),(69,127005942538416),(73,933918),(76,824239553564770330),(77,136351992594552),(79,136901480063090),(85,1035927981665894568),(86,534854175943384603354314457224),(88,1121523313090666648),(89,130307631538349),(90,284754017687187867269845041178),(92,127005942538392),(93,12215058455),(95,1032479775902164654429017956383),(102,299610809168236419676719235094),(103,1121525514328563893),(104,5030498150410559581172104707113047),(105,129754989305886),(106,9334894775594032234610),(107,240186967199498103152007438358),(109,7859263322892843270280),(111,307039356319764441765715181596),(112,9297996761851651948574),(114,9187518982488008310842),(115,5111627768575031486932458081091606),(116,103372307702606537484328982),(122,15436316700),(123,47691104951059348665462786344465195034),(124,102814874558576),(126,12483526811),(127,3383607),(128,139100771557490),(130,3166841946426044148029137236295895989476368410),(132,41875712486707894209393636923398348832),(133,2535585955985303265378411156332566),(135,8117288054694178029595),(136,9187518982487471439930),(137,129207784398962),(142,708157924237167049704187617294),(144,102808699543582),(145,26296534919090934823247901),(146,102814874558497),(147,842266599142613106),(149,102816216883354),(150,10469916736),(151,1179681),(153,164715609056293214607369159134857245483030),(155,15435833377),(156,1072149768170488413223773265942),(157,1121499123699916830),(161,344385862230143264171385650368692571340822),(163,1058472914145714206),(165,129758144315565),(166,1139547610090774642),(167,11476811914),(168,98417700552850),(169,15234908298),(170,129206173704365),(172,9335174024060435013746),(173,11342594186),(174,11611029642),(175,12147900554),(178,9799024673),(180,1349350269887736214376939605601358411091664922),(182,194620672491619),(184,1139531664151781490),(187,9187518980838674210931),(189,126456052383911),(191,41209759550164439123129315812410908698),(193,29318849468124207614500886),(196,129207784308906),(197,871585956698595177194806755360),(200,101716906524814),(203,704571),(205,284758249185828961997027688479),(209,842272097640358027),(210,8670879544584770527347),(212,2535588436701306498061954705743904),(216,626468390156264043585104724106),(221,98967187759246),(222,704545),(228,1058470170803470504),(230,3732416480631746550397719739105311),(232,5050894460773731803735194545209366),(233,1139547609687761010),(234,9150643533480057020530),(235,9335151504413232103592),(241,123616834470152191827386402),(242,15618134144918795098628340549300783997374550070572158332174353),(243,824242854582894678),(244,1121525515335082098),(248,102258876604443),(250,13624647853),(256,129204898324595),(257,100617462112370),(259,102816485367922),(260,99517816004722),(262,102816619585650),(263,100617327632498),(264,1098981675721973874),(265,837770698042974323),(267,6936818044912748806259),(268,15436283928),(271,1805998431794724936),(272,15772000401),(275,170160459558560586400756081001121018282015),(277,1917158),(279,98967925956750),(280,136345482371159),(281,1058472916428152946),(282,1917018),(284,115461405974642),(285,2535541388329872973888874172645402),(287,9150404801458388541468),(288,859166961513258265664530341919),(293,139100771754098),(323,3449203),(324,128653061922840),(331,1035907086716248113),(332,15435964506),(333,86446866914381592246091807),(334,1042415332197220121145642467350),(347,1040432129505386610),(351,2515266397298923009770605854867484),(358,1747451636638908488),(360,1751918947952836614),(363,15052993577442018517068),(367,8338887688653869498482),(368,842272646657949843),(371,1135043453593067613),(372,36272091640008665385730100),(376,136903761952921),(378,15705333875),(379,139103053611165),(380,15089702383366206349318),(390,1117019716348870822),(394,1254459670602641915910),(396,129204227285134),(398,47688082829932397421023843468236267546),(403,14315123814493904920648),(407,849264650346164774728439889952),(409,284753715345052498618726211606),(412,128655074975767),(414,30908242585300873994083168421199208470),(415,16912449569),(416,5111635215258653069525882644135968),(418,129207784546445),(419,14564352146),(420,128653330358300),(421,9187537021625865527410),(431,15705358366),(432,14228791441),(437,6899906536868456636566),(441,15704752156),(442,1860004240370647062),(443,117112149532786),(447,127558852821161),(448,76171514154714021619769459),(450,102814874558560),(452,1121520566325100658),(458,846779545558401138),(459,98967590600846),(473,15772434571),(478,139104060145757),(480,127006143873207),(481,15772131501),(483,1121525515335164057),(485,12281839674),(505,16912711773),(508,98967590600818),(509,139101979648157),(510,623985859804967667872587481233),(514,1058472368820109454),(519,126456388042891),(520,129208120270962),(521,15705358563),(522,15436898419),(523,12655029420256261439520),(524,24831221861),(527,129205166882958),(528,98967926169768),(530,98967590600871),(533,128655075106870),(535,26296202859679909463449626),(543,1058472368484516013),(554,128108541313192),(561,29319808829438023770046493),(565,127006882013353),(574,4650049758758457268843672161872494016852082710),(589,47150320839994852866514966),(590,134705409581170),(594,124257498996850),(595,134154512908402),(596,917537),(602,136905640812658),(603,139104933027954),(605,139104664068210),(608,102816350814322),(611,18136064199188913963876374),(619,15704399968),(623,2880342351894699334834249099640858),(631,3579078226246335963158),(633,136904701427881),(643,1053944578527314058),(651,3514655),(654,1135036313881641003),(655,19647258430245742634549270),(663,102815948218510),(664,3416349),(665,1058448727105159282),(669,842273746773524594),(670,3547423),(671,12618392664777339625542),(674,3187043),(675,102816686727334),(676,100616656527502),(679,1139547609419391129),(681,1116994974383554617),(684,139103993176234),(687,29319845686869884500394006),(689,3547447),(694,29319808829440772280672285),(695,134155586969714),(701,3547457),(706,3318087),(710,15436234890),(711,32040223946946570214768650),(712,36574175444400737622622240),(713,8523418181985845526698),(714,8633778846318163386395),(716,842273196212314227),(718,846779545692635279),(720,284755528881373903497283764246),(721,3514711),(723,9799024752),(727,3514715),(731,6863017558368784269427),(736,37783101264017565484982304),(741,127004733939783),(746,455616341874975883689278439560),(747,3416435),(748,3383667),(757,1121515066753458342),(761,36574175444400187866800160),(762,8783303496237146274366720655712288),(769,1058448729051570290),(774,16912195614),(775,102265050619931),(776,10200817688),(791,810742502202212376),(806,128658296766492),(809,9335174026259726737522),(823,1035927976699158551),(832,837768498281513018),(835,102262097829915),(838,98967590600794),(845,12987070831177367224352),(853,1245217),(858,1135009922649309238),(866,837755300718526519),(872,15704997946),(874,16644915320),(886,846779546565165170),(895,842274297670320242),(900,12987624847049795174432),(903,1139547610761625714),(905,1139534962686836850),(912,12765561280206010277919),(930,1121511768487010418),(940,12214255649),(948,9003029023753044934770),(951,3383583),(953,129205167005838),(955,76472675504797274000932979),(958,19647110820264355939172366),(961,55917283778202527154577440),(964,26599578134303431016497166),(966,1884190),(970,1035907085978312785),(973,33853022344527157685223464),(974,1884256),(975,1099007517198622834),(977,1059731987518848873676346228762),(979,1139539361203134578),(980,136354877866097),(983,85769423954013),(984,86441553801713007995387935),(985,708131022280062442320593084447),(987,843872),(988,129204092354590),(989,15436562490),(992,1884224),(993,1884267),(995,309519467786282299260091490318),(997,8523413677836462268531),(999,11437526296992653131814),(1000,124255217016946),(1001,103366643654770),(1005,9335174026808475754610),(1006,299610809352780439751368302624),(1007,127558852821175),(1013,1540294300385411094),(1014,3514721),(1018,3383643),(1019,127005405561001),(1025,29319845722916825407553568),(1027,309514329630138465305336471574),(1028,100061598179351),(1032,3449175),(1033,27808651527870649867649046),(1034,26599578080260235488083990),(1038,12215083159),(1041,136351656386614),(1043,136351656443961),(1044,9335174024612338540658),(1045,9334894774494520754291),(1049,129758144315579),(1052,3416411),(1054,10551947455322220896270),(1055,1017914133247574130),(1060,1916958),(1061,127005875323022),(1063,124257364795506),(1066,837769589873172507),(1069,1121515066619011186),(1070,138554371612844),(1072,284755831075917288663650066470),(1074,824258247879999602),(1075,571983612040409045366091284506),(1076,11812577419),(1079,55616786528941771532173456),(1080,65288783476248604570755222),(1081,1040432130579177622),(1083,1139547609687826589),(1086,100063678767134),(1087,139104060407989),(1088,12684992654),(1097,12148154512),(1098,851282596235452572),(1104,12987016787981636993041),(1105,1441249191900184608),(1108,138555109081181),(1112,100617461899411),(1113,27808651491856696322809878),(1116,113643491624268673533354039),(1120,134705946517685),(1122,29319698112917294823981070),(1125,12765709902292852490266),(1127,35063091961364546388115530),(1137,129205167079578),(1138,10551929453568162258970),(1146,96718677800160054364004384),(1147,1121530463070388391),(1150,34760233285634986286137366),(1151,102816283967515),(1152,309512515282083774287235506198),(1156,1135036313882042570),(1157,12013723791),(1158,12618009843415447429145),(1162,75263491412736369298186390),(1165,1139539913106604205),(1167,127005942538390),(1170,98967590600816),(1175,111829881506892948957519927),(1177,27203930336646697224339496),(1178,1135035756072149085),(1184,136904701657289),(1188,11806479192865622065184),(1190,127008760971335),(1195,1139539913106366621),(1200,1042415336882693115867868577814),(1205,61816607172050968150277726847409750098),(1209,10551929453568162258958),(1212,1277985),(1217,537300737024868226915453100054),(1220,12987052816778924843040),(1221,1121523315305160857),(1222,12618090910408166268950),(1233,1139544861848338609),(1235,9335151504415446753448),(1236,57128644878783260614418486),(1237,15704965174),(1238,138554371711148),(1239,15839617163),(1240,12214657078),(1241,15436529718),(1249,37781330205425513064038426),(1252,102816485294234),(1253,819754099772031030),(1254,1117019716349010086),(1257,100617461899402),(1258,15435874337),(1264,12617969311018801094687),(1268,828762948696744074),(1273,98967590600734),(1275,102816283992218),(1284,139103993348269),(1285,102815948292238),(1287,102265051127866),(1289,129207784521915),(1293,1135036313881641130),(1296,1053944579198648486),(1298,1053944578997272718),(1301,136355146301553),(1303,136904701657257),(1306,16643981345),(1308,85772310077578),(1311,124806650757288),(1312,1117019716348993704),(1321,102816283992203),(1322,136351656124446),(1323,1058472918374604953),(1324,1135036313881682090),(1325,9150634526281875988646),(1326,127005942538418),(1328,11437499272096421175318),(1332,100616656593046),(1333,103366643785875),(1334,138553901154417),(1346,1117019716348854414),(1347,1917024),(1350,102816485187731),(1356,36574175444400737622614048),(1358,129204428611723),(1359,127008761053350),(1360,11812552843),(1362,61356379956211997005307926),(1369,1040455771018895529),(1370,1058457525211816082),(1378,102816619585674),(1386,16643915865),(1387,136351924822074),(1390,128649974259743),(1392,284755528844466903997535723542),(1396,80273610645537),(1400,65287750332474189107298440),(1402,737313),(1403,15704342561),(1404,15975443353523980730400),(1405,124807120396443),(1409,11806758473767282212896),(1419,11806956639297712128032),(1431,12765664862997775466522),(1433,15705358432),(1437,11806974655895244832800),(1438,54102640413455298880331802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076283 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x38c14f82611679 0x4ac0e587c10d6a 0xa040ce80d50156 0x4400b802907f2) (w 0x4003801f0006 0x5418a4003801a 0x4ec530865e800f 0x24342d085a50ac6)) (q (w 0x2c432e80bb04c2 0x36332836d0cd2 0x6441a6814b1091 0x27cc0bc80b90166) (w 0x912008c00102ee 0xb745308243057e 0xf9c2bd856305b2 0x24342d08ae10b4a))) (q (q (w 0x4432e80bb04c2 0x199c334836d001a 0x199433586590cc2 0x1e340018001004a) (w 0x1aac00180930006 0x3619e865c8007 0x8d2008c0e70d91 0x21dc30b401583d2)) (q (w 0xf841f383e90c76 0x431a84810106 0x18a431384290c36 0x1882014c0250006) (w 0x5dc05d80430666 0x18ec30b89570c5e 0x20c1f083e707d2 0xa431a84810c66)))) (q (q (q (w 0x186c00080250c52 0x186431386110c56 0xc10c84290006 0x40438288804b) (w 0xa60018635004a 0x18bc24081e90c65 0x4012801f0052 0xc10c80030c6a)) (q (w 0xe036829a8003 0x194012ca0b072d 0x298416a80328053 0xce13e8870805b) (w 0x108417a820113a5 0x212c2a481dd061a 0x1b602e800102f2 0xbe2046c47510fd))) (q (q (w 0x252401785730026 0x4e15781f703c6 0x400781e700c5 0x1b5c3c185b6805f) (w 0x2b1447f406395ae 0xf2c03181ab007a 0x5e400e820113a6 0x296c54f403d8002)) (q (w 0x5e401e82f50fbe 0x30c0a186d8807b 0x19fc2a986a500ee 0x1b1c56b86d70d82) (w 0x30c0014063802e 0x14e440887ea8007 0xe061829b0006 0xf844d487770d7d))))) (q (q (q (q (w 0x1ab433d808300ee 0x6ac04d83b90006 0x5c214845900c6 0x50c0084003807a) (w 0x1b042a986a50186 0x5c3638ad70dae 0x204401380e88023 0x16640d889c8804f)) (q (w 0x45c20380e307c2 0x18e16185390b7e 0x9e40880270fd5 0xfcc4e482e1029d) (w 0x16642df840700c6 0x18e29c811701c6 0xee45154025804a 0x282c212409595aa))) (q (q (w 0x45c54280e302ea 0x1e2429c806300a2 0xce41b68095004e 0xbd400882351356) (w 0xe01e80170006 0x1ca2013c0510321 0x52a01ec3ab082e 0x64451f834d0166)) (q (w 0x295c4e98277139a 0x18e0bc80010402 0x18c17a87cb1481 0x258429c40a18516) (w 0x28e0fb836d0f62 0x65c41182310186 0xdb4206819a8163 0x208c11880b103ee)))) (q (q (q (w 0x14c16840b1832e 0xbec1ad8327118a 0x132409e803f0c0a 0x2a404684ff01ba) (w 0x19ec35880010596 0x11943fb403f87c2 0xbcc255846b09f6 0x2044143853f092a)) (q (w 0xc45974053881a 0x16fc2d681191142 0x253429f40318a72 0x5d4018881100a6) (w 0x96c4ab803f1396 0x30431f83e10d7e 0x1dc2c880af017a 0xdb400684630106))) (q (q (w 0x15433d88550d72 0x10a435686bd0d4e 0x3622c81970516 0x1b7c018c5f30e45) (w 0x3406183330e4e 0x2840cb84590162 0xccc11a400d8006 0x28400680950672)) (q (w 0x2a1a001c003032e 0x2c4199400d80c6 0x1c6422c806f0d92 0x2a1c38386af0186) (w 0xc370800d104e 0x8d44c186d08007 0x295c057800f0bd6 0x5e448f85470b6e)))))) (q (q (q (q (q (w 0x233a006c00104f6 0x3c42a2858f02da 0xf9c1908813059a 0x13a436c83810956) (w 0x10a4000827d0a9e 0x10e40e8403f8d96 0x552031c40d02de 0x6840ec81df069a)) (q (w 0x282452c818880df 0x684037806300ef 0xdb4061803f0d02 0xec422c86c70d4a) (w 0xebc4c58017076e 0xf0c021403f8002 0x6ac021c0cf042e 0x25aa01fc3af007e))) (q (q (w 0xc9c10f85450bbe 0x35c2cf83590bae 0x27841f283e307ce 0x1b4c1b680830186) (w 0x1b1c365867f0d4a 0x26a410b40638d82 0x15433d80cf0106 0x6ac22c80170d5a)) (q (w 0xae415d83f48143 0x87c49982db0b6a 0x97412f8329091e 0x102c1b482fd0e46) (w 0x26343f58b3b080e 0x16ec20c89e10a7e 0x1dbc2eb88110ae6 0x30c14d85370a72)))) (q (q (q (w 0x10a401f80630142 0x1164006801709a2 0x85c0fa81a4807f 0x27841d7804280c7) (w 0x6ac14d85391022 0x1c6436486af06da 0xc0068017007e 0x12ac1f381a8807f)) (q (w 0x9f42a784e90d7e 0x22041de40438002 0xc5c1a684ab119e 0x103421c846d09ca) (w 0x1bc0d08a0908ee 0x170457c85b08143 0x1afc1f382af0e42 0xdb402189cb0142))) (q (q (w 0x5c35686a70d72 0x10e000898b001a 0x1ec40cd829d0a71 0x2c60fb80c306da) (w 0x1ca4190801305ad 0x410e854f0702 0x4e38d868b075e 0xd6c16d82a903c9)) (q (w 0xc640ed860b03c2 0x145c2b9897300a2 0x5bc123856101fe 0x4c34681a100de) (w 0x1b7c345871b0e46 0x10c06181f70162 0x10a400083af1316 0x4e22c800d002e))))) (q (q (q (q (w 0x10e00680550085 0x1a059c2f710ed 0x14fc45080eb01de 0x168c3f6811712e6) (w 0xb6a003c0c30a2e 0x97412f8949009e 0x15ac2ed8a61005a 0x1c8c00385790ac2)) (q (w 0x2c436f868b0e36 0x4c02180c303ee 0x3400b84d10852 0x2c4357400788b2) (w 0x116401f80070e32 0x1e001800d002e 0x153c07189351025 0x204a009c00100ca))) (q (q (w 0x85c49a82c50b2a 0x4c004819d1056 0x204a004c01706da 0x4e07180f90f5e) (w 0xb1404b809115e1 0x17453589f70046 0x19401485a7124a 0x2424080130b32)) (q (w 0xbd451789410da2 0xdb400389ab0186 0x4001800d002e 0x38c01286d08013) (w 0x2044028853d022e 0xebc4c687890b4a 0xbd4517836d0012 0x5c00389ab0186)))) (q (q (q (w 0x1c11a8003001a 0x8d2004c007150e 0x5c4d583390146 0x34003800905ea) (w 0x164433940038006 0xee43308147000f 0x212400186690cca 0xf02004c0030cee)) (q (w 0x18c4f9400d84f6 0x343dc898b019e 0x1832009c0010cbe 0xebc17880830ab2) (w 0x10a400087b90026 0x199c33286690cb2 0xf1c000401388b2 0x19e425581a8804b))) (q (q (w 0x9f42a784e90c1a 0x382014c6690002 0xa44f980a10442 0xdb433486611316) (w 0x433986650cce 0xc00480130516 0x14c2b4828e8053 0x27cc0698469054e)) (q (w 0x156404684750332 0xc6c1f0860d1236 0xa41d782f10106 0x4c012865d03ee) (w 0x1964214800108b2 0x1994333836d0cd2 0xc42480090006 0x174092841e8007))))))) (q (q (q (q (q (q (w 0x26001812f12f2 0x25840cc85690529 0x66c18b840d08de 0x30c12081f7165e) (w 0x2bd43ac836d01e6 0x1164004807f00da 0xc51a812f037a 0xa624084a88027)) (q (w 0xc009802d95ee 0x2cc28e82948027 0x28bc4b083970ad2 0x7dc0cd840d1282) (w 0x1d641b680f30186 0x1740128af50632 0x6f422c800900fe 0x4c001812f12f2))) (q (q (w 0x22e2004c003005a 0x168c2f3853f0b96 0x21842ed85d902de 0x22e2009c3b9125e) (w 0x168c2f380190896 0x16143e7856101fe 0x5b454285c902de 0x7dc3398013081a)) (q (w 0x1b41dc887d0eb2 0x1fc3348429146a 0x17422c86610242 0x24333836d025e) (w 0xe02009c003037a 0xd42a7858f0642 0x262c1ec83db072e 0xebc20183b1076e)))) (q (q (q (w 0x660de836d0002 0xbc41b0831b06a1 0xe5c13e8033122a 0x14fc05782f309e6) (w 0x168c2d7801911fa 0x6f408f892f0bb6 0x7dc02e831908b2 0x6600080250eb2)) (q (w 0x664484810f0169 0x286c157831b068a 0x2a419f860d0702 0x28bc4a083970166) (w 0xc640098019081a 0x6f408f805d0cce 0x19a4335812f12f2 0x24330812100fe))) (q (q (w 0x2442480030002 0x2601780168007 0x1ca008c0110cbd 0xdb43ab86bf03ee) (w 0x17d4353401381e6 0x1c8406185b10fea 0xc00983e70216 0x84a009c36d08b2)) (q (w 0x1da00cc00104ee 0xd341cb40258342 0x274c03480190392 0x2b5200cc3b30002) (w 0x1a016c3b90f52 0x1e330867714aa 0xccc33780c31361 0x1ab2003c02d000e))))) (q (q (q (q (w 0x8c439387231532 0x4400386df005f 0x9400c83b30012 0x14da003c003082a) (w 0x26cc3d880c308fa 0xdb400c80f30026 0x10541d980250012 0x46001878d0006)) (q (w 0x1543c680c30665 0x243dd8011075e 0x105401280190766 0xc03580070006) (w 0x1012003c0030f3a 0x640038a13069a 0x1e0018415004a 0xd7c33780c30855))) (q (q (w 0xc003822a8013 0x1c0018136800f 0x1b62001c0030f3a 0x1e39486bf0f62) (w 0x5e4139820304a1 0x216a008c0030002 0x190436b856d075e 0x1b2436386a50d8a)) (q (w 0x4e00780030002 0x137c18e80510239 0x18fc41182ad07d2 0x183c00786b10cf6) (w 0x19541dc81328033 0x412019c0c3047e 0xb6c2af81490e8e 0xfa42b6818304c6)))) (q (q (q (w 0x15cc0198123055a 0x239429b876f0a62 0x3c00180190186 0x98c09140198c1e) (w 0xce35686490e4e 0x1abc41381230c95 0x6600780330032 0xb6c15386530089)) (q (w 0x1dbc510857303c2 0x15bc27388e50872 0x216c25a808700aa 0x44009801904fa) (w 0x4b4007800102ce 0x20f2019c0030c1e 0x2bc29e891f004e 0x2b5c4c484ef0b8a))) (q (q (w 0x1b240bc800f0dae 0x9c1a586d0804f 0xc3638a0f0c82 0x96c52b8348804f) (w 0x194432a83b90b22 0x4001812d001e 0xfe3a3858e806b 0x2b5401b846106aa)) (q (w 0x157c1dc83b1076e 0x2bc27784c71166 0xd415683e910ce 0x9c307812d001e) (w 0xdd201ac0030066 0x2c5c4338573015e 0x295a021c64b055a 0x8c42c8823504b6)))))) (q (q (q (q (q (w 0x3c01a87230e4e 0x183c01980270086 0x9e0008003025a 0x22c210820f02a1) (w 0x9c13d801f14ba 0xcc001800102f2 0x1a9436286d6804f 0xc09680358032)) (q (w 0xc0884043804e 0xcb4247879a809f 0x41c2af83b1076e 0x14dc29883e90ada) (w 0x97c16d8a8711ca 0xdcc09182ad04ba 0xce4472876f0ae6 0x7a402789ab002a))) (q (q (w 0x10c00f83f90366 0x4b40078033004e 0x228a00ac60f0006 0x1dbc0228aa10ae6) (w 0x54c08b84bb035a 0x2bc00284a70826 0x22c44328203107e 0x9e30780030002)) (q (w 0xd9c1dc8037007d 0x22cc26383010646 0xfa42af881309de 0x145c1dc802a8067) (w 0xcc05787a300fa 0x1f0c03582ad001e 0x1eec3ce860f01ea 0x17c18f80468057)))) (q (q (q (w 0x23dc24e89e9135e 0xc115802500de 0x7c1fc800104f6 0x9e00180270056) (w 0x12d41e7845509cd 0x64015c27d10b6 0x9c00081630026 0xc09680fd002a)) (q (w 0x5401380348027 0x66001812d01fa 0x2432682ad0935 0x26055843f0332) (w 0x11b406183f31549 0x73c4d9822b0e1e 0x1eec00488950842 0x6400f83f900d6))) (q (q (w 0x3c00a80270026 0x2607e8003025a 0x164412d8a570da1 0x1b2436b8ad70796) (w 0x572009c001003a 0x1bc512805f056e 0x5e4008800307f2 0x268c39c40158002)) (q (w 0x20544e182a7012a 0x73424e82f301e6 0x2acc23582350332 0x22c52b815103c2) (w 0x9dc05780c514ba 0xc009801510e6 0x40bc801d001e 0xfe44858a248027))))) (q (q (q (q (w 0x7c1a58a5d123e 0x5e4008801304f6 0x1b62009c0010006 0x1b243638ad7009a) (w 0x205415780408033 0xf200ec0f3039a 0x1bba00ec01d0462 0x7437081f1019a)) (q (w 0x21741a8401d801e 0x12ec00c801d05e6 0x129c23881e10956 0x17c18f81ad1542) (w 0x2bc0028413135e 0x2194101883f02a6 0xc0b382731162 0x6b40ad40198002))) (q (q (w 0x5cc062825102a2 0x76000827714d2 0x163455a815510d1 0x4062824d004f) (w 0x9a019c22b00de 0x8ac0018253041e 0x1e5438440278066 0x16343f680990906)) (q (w 0x73c16e89af0af2 0x1e7400181e103da 0xce013825b0456 0x17404c82970ef9) (w 0x21a40ed858d00a2 0x8ac0d080030066 0xa62019c02704b6 0xfe4019868701e6)))) (q (q (q (w 0x643dd822b003a 0x4c3e080030026 0x27c01383f88033 0x4c00c827b003e) (w 0x4e2009c0030002 0x17cc06840198ac6 0x1a9436086d715ae 0xc009800f0d92)) (q (w 0x9e15780be803b 0x1f1c157805109bd 0x3cc001876b1152 0x14f401380068067) (w 0x3c00185c50b7a 0x82438982e6800f 0xd940af88390e42 0x10440ea83b30a6e))) (q (q (w 0x208c04a83b90f66 0x1e7c3d340278006 0xc0b882cb0976 0x1c2f9818a806b) (w 0x3c013817f0066 0x1ec2003c0f30006 0x1a9c37783e7010a 0x3c01a80070de2)) (q (w 0x240401a8738800f 0x1b8435788270186 0x2a7a003c00f000e 0x9e0ba837f0326) (w 0x26ac20880251396 0x9c1fc40338006 0x960018411004a 0x12043ae85f30dd1)))))))) (q (q (q (q (q (q (w 0xcc012809502fe 0x1c0798003001e 0x1ccc01284d6804f 0x4c00e8007004e) (w 0x6c04440078012 0x2784122840b05fa 0x3bc07f87ed0756 0x15cc2bc832f07e2)) (q (w 0xabc47a87dd0a3e 0xbc38c401b84c6 0x4c00780070dbe 0x27841ea8988800f) (w 0x5a400c85a50b8a 0x1b5c2a98ad70186 0x1b2435286c10d96 0x1d5200ec00f0006))) (q (q (w 0x26cc3e084830be6 0x3c001802d02fe 0x4c00e80f3000e 0x37a003c0070f3a) (w 0x102c4c482fd0706 0x16942e283ab13c2 0x8c4131801b0032 0x1ab440486c70e4e)) (q (w 0x1b7c345871b0e32 0x24081800f000e 0xc07240078026 0x6408883f88033) (w 0x663dd8003003e 0x4f402e80210a0d 0x10dc21c8a211126 0x21c1e6856f09ce)))) (q (q (q (w 0x59c42d84b504fa 0x20a200dc0010006 0x74c1fd82f705e2 0x1d7a00ec0030002) (w 0x1baa010c7650902 0xabc15882e9044e 0x2fc18083b10646 0xf9c403869b1196)) (q (w 0x1dbc41c85bb0042 0x26ac06187b10a6e 0x8607984d10006 0x9400e8a87046a) (w 0x7c007801b07f2 0x2400980070032 0xac000401d8006 0x1da2013c003003e))) (q (q (w 0x56425b87db0826 0x8ec35f402b8006 0xf9c536402d8d4e 0x30c3d888b301ee) (w 0x7840aa8317005a 0x3cc0018021087e 0xfe4015879d00d6 0x7c00c801d004e)) (q (w 0x3c0048013000e 0x12ec4d640078006 0x16411c84a70072 0x104c4d7831f153a) (w 0x20fc05489d3000a 0x59c45888650406 0xd82004c0030002 0x3e03a841305be))))) (q (q (q (q (w 0x12c18c886903ba 0x5400483f9045e 0xc4bc811f0a92 0xff2004c12f00ba) (w 0xecc0a7823306ee 0x10440ea84a51436 0x405481670006 0xa456e4013806a)) (q (w 0x4bc4bc811f0026 0x2041b04013800e 0x43408a8075103a 0x294141804b1102) (w 0x77402d8175084a 0x47c009822f03b6 0x4097805d12f2 0x1f02004c0070012))) (q (q (w 0x244ea87b70262 0x120403d4009800e 0xfe456e886902ca 0x25e400d8025045e) (w 0x2bd4079812f00ba 0x2400f800700fe 0x3c0bd40138006 0x774025831910d2)) (q (w 0x4c013822f07f2 0x4bc02e8009003e 0xc003811f12f2 0x1c0018092800f) (w 0x2542b68234800f 0x3e019800986e6 0x164c062805f029d 0x83437f853b0322)))) (q (q (q (w 0x40bc8011109e 0x1244d340118006 0xc03382c30976 0x24c00486b48027) (w 0x15c00b81630026 0x2600180070022 0x6ea009c14110dd 0x3c00b401580ba)) (q (w 0xc003801100ae 0x1c00880571092 0x1f4a004c0030012 0x1f4a007c0030582) (w 0xc00cc3f9058a 0xc4356401b801e 0x40436a803b0dbe 0x6c0ba8015025e))) (q (q (w 0x5c0048057001e 0x2600380030022 0x774007c05d0025 0x10e4153880303c2) (w 0x139c1f98211014e 0x92c00283af068e 0x19c42d84b504fa 0x25e400f80070e8a)) (q (w 0x40048003025a 0x12dc0eb814c8027 0x56001801f00c2 0x12744fb8341053d) (w 0x25e427584e504b6 0x220200dc19d0006 0x28e407d808f001e 0x12744fb8a53053e)))))) (q (q (q (q (q (w 0x15ec581825b09ce 0x6c1d784070b8a 0x4b44bc80790872 0xc00f83f9033a) (w 0x4009801507e6 0xe22007c0070012 0x406580ad01b6 0x1f44093401b8006)) (q (w 0x138c2b7401d8006 0x504011801b0baa 0xfe40ce801d0196 0x1c0008003003e) (w 0x6c02e852e8037 0x4c1fc800f1282 0x7c0008007001a 0x216a006c0030012))) (q (q (w 0x43a28a8d068e 0x1c00680190006 0x260018009003e 0x1407d836b081d) (w 0x230447184a7013a 0x59c03382070826 0x6001800102c6 0x213c37683c30825)) (q (w 0x3ea002c19d0006 0x2ac09581cb14d6 0xfe40ce8005081e 0x104a006c0010006) (w 0x3e001884f0c06 0xb4c04e84f9094d 0x56c29984c11066 0x6ac3b9834d0b3a)))) (q (q (q (w 0x58400080030826 0x6006800f081e 0x4006c1130455 0x4e00480070006) (w 0x19c10382c100e1 0x42403540198006 0x13f400380030d6a 0xa7c0018413093a)) (q (w 0x67404d8013058a 0x340038009000a 0x68c1628a6b15d2 0x67400280ab039e) (w 0x24009801907f2 0x1ad200dc003000e 0x23dc12d8093085e 0x38c00b849d02a2))) (q (q (w 0x68c5358ae9072a 0x674162829f03e6 0xfe4002801b002a 0x2400180130032) (w 0x1c004800d000e 0x2bec29940058006 0x103c00680158826 0x240098005001e)) (q (w 0xfe2002c003000e 0x2a1a004c0030016 0x14003801100ae 0x44c599400b8006) (w 0xc0038001001b 0x22000c0050016 0x260038019070a 0x3c20780150019))))) (w 0xc00580010012 0x5000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h59 h61 h67 h87 h95 h96 h97 h103 h111 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076283 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1264,Z2446,Z3895⟩,⟨(R u1 Z415 1),(R Z1441 u96 96),(R u63 (R u55 Z2808 55) 63),Z3986⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1810 34),(R (R Z3227 u125 125) u128 128),Z4099⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),Z3633,(R u18 Z974 18)⟩⟩,⟨⟨Z185,(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),Z3924⟩,⟨Z455,(R (R Z1496 u95 95) u125 125),Z2958,Z4015⟩,⟨Z778,Z1905,Z3385,(R Z4128 u109 109)⟩,⟨(R u87 Z1053 87),(R u98 Z2161 98),Z3719,(R u87 Z1053 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1363 u31 31) u59 59),(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨Z530,Z1532,Z3001,(R Z4050 u96 96)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1948 98),Z3491,(R Z4146 u120 120)⟩,⟨(R u18 Z1094 18),Z2233,Z3762,(R u18 Z1094 18)⟩⟩,⟨⟨Z353,Z1400,(R u55 Z2716 55),(R (R Z3966 u79 79) u96 96)⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),Z3112,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u82 Z906 82),(R u103 Z2044 103),Z3578,(R Z4162 u120 120)⟩,⟨Z1182,Z2329,Z3848,Z1182⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u97 97),Z1271,(R (R Z2459 u47 47) u64 64),(R Z3907 u107 107)⟩,⟨(R u1 Z424 1),(R Z1446 u96 96),(R u55 Z2863 55),(R Z3996 u107 107)⟩,⟨Z713,(R u34 Z1815 34),Z3319,(R Z4116 u107 107)⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3641,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1306 18),Z2594,(R Z3930 u109 109)⟩,⟨Z497,Z1501,(R (R Z2964 u123 123) u125 125),Z4036⟩,⟨Z783,(R u34 Z1916 34),Z3434,(R Z4132 u109 109)⟩,⟨(R u87 Z1063 87),(R (R Z2193 u47 47) u59 59),Z3733,(R u87 Z1063 87)⟩⟩,⟨⟨Z275,Z1369,Z2656,(R Z3951 u109 109)⟩,⟨(R (R (R Z563 u67 67) u79 79) u107 107),Z1536,Z3010,(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 (R u103 Z1993 103) 111),Z3498,Z4150⟩,⟨(R u82 Z1109 82),Z2242,Z3773,(R u82 Z1109 82)⟩⟩,⟨⟨Z383,Z1407,(R (R Z2747 u119 119) u125 125),(R (R Z3972 u79 79) u112 112)⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),(R Z4074 u96 96)⟩,⟨(R u82 Z912 82),Z2067,Z3593,Z4166⟩,⟨Z1202,Z2333,Z3860,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,Z2525,(R Z3914 u120 120)⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u61 61),Z2912,(R Z4000 u112 112)⟩,⟨Z720,(R u98 Z1839 98),Z3327,(R (R Z4120 u107 107) u120 120)⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),Z3661,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R u55 Z2606 55),Z3934⟩,⟨Z513,Z1507,Z2989,Z4042⟩,⟨Z787,(R u34 Z1924 34),Z3452,(R Z4136 u112 112)⟩,⟨Z1074,Z2224,Z3741,Z1074⟩⟩,⟨⟨Z300,(R (R Z1389 u95 95) u123 123),Z2682,(R Z3957 u120 120)⟩,⟨Z588,(R Z1548 u96 96),Z3071,Z4060⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u103 Z2007 103) u119 119),Z3525,(R Z4154 u120 120)⟩,⟨(R u82 Z1119 82),(R (R Z2270 u107 107) u112 112),Z3816,(R u82 Z1119 82)⟩⟩,⟨⟨Z401,Z1414,Z2753,(R Z3976 u79 79)⟩,⟨Z633,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3198 u61 61) u64 64),(R Z4078 u96 96)⟩,⟨(R Z940 u23 23),Z2086,Z3613,(R Z940 u23 23)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2343,Z3866,(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1286,(R u34 (R u18 Z2551 18) 34),(R Z3919 u79 79)⟩,⟨(R u65 Z447 65),Z1479,(R (R Z2935 u59 59) u61 61),(R Z4010 u120 120)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1875 u39 39),Z3339,(R (R Z4124 u109 109) u112 112)⟩,⟨Z1023,(R u98 Z2154 98),Z3697,Z1023⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1332 82),Z2624,Z3938⟩,⟨Z522,Z1514,Z2994,(R Z4046 u120 120)⟩,⟨Z796,(R u98 Z1938 98),Z3463,(R Z4140 u112 112)⟩,⟨(R u18 Z1083 18),Z2229,Z3756,(R u18 Z1083 18)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z1393 u95 95) u123 123),Z2700,(R Z3961 u79 79)⟩,⟨Z612,(R (R Z1629 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4064⟩,⟨(R u18 (R Z900 u2 2) 18),Z2028,Z3560,(R Z4158 u120 120)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3837,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩⟩,⟨⟨Z405,Z1429,Z2789,(R Z3980 u79 79)⟩,⟨Z652,(R (R (R Z1796 u67 67) u97 97) u107 107),Z3221,Z4091⟩,⟨(R u87 Z961 87),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3618,(R u87 Z961 87)⟩,⟨Z1251,Z2374,Z3875,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1265,Z2448,(R Z3897 u79 79)⟩,⟨(R u1 Z417 1),(R Z1442 u96 96),(R u63 (R u55 Z2811 55) 63),(R Z3987 u96 96)⟩,⟨Z671,(R u34 Z1811 34),(R Z3229 u128 128),Z4101⟩,⟨(R u18 Z981 18),(R u34 Z2122 34),Z3635,(R u18 Z981 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R u18 Z1302 18),(R u98 (R u82 Z2583 82) 98),(R Z3925 u96 96)⟩,⟨(R Z484 u2 2),(R (R Z1497 u95 95) u125 125),(R (R Z2959 u123 123) u125 125),Z4016⟩,⟨Z780,(R u34 Z1906 34),Z3412,(R (R Z4129 u109 109) u120 120)⟩,⟨Z1057,(R u98 Z2163 98),Z3722,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1364 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),(R Z3946 u96 96)⟩,⟨Z531,Z1533,Z3003,Z4051⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1949 98),Z3493,Z4147⟩,⟨(R u18 Z1095 18),Z2235,Z3763,(R u18 Z1095 18)⟩⟩,⟨⟨Z357,Z1401,Z2732,(R Z3967 u79 79)⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z3113,(R Z4071 u96 96)⟩,⟨(R u82 Z907 82),(R (R Z2063 u112 112) u120 120),Z3579,(R Z4163 u120 120)⟩,⟨Z1197,Z2330,Z3849,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1273,(R (R Z2460 u47 47) u64 64),(R Z3908 u109 109)⟩,⟨(R u1 Z426 1),Z1447,(R u55 Z2865 55),(R Z3997 u109 109)⟩,⟨Z717,(R u98 Z1827 98),Z3321,(R Z4117 u107 107)⟩,⟨(R u82 Z998 82),(R u34 Z2132 34),Z3642,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z201 1),(R u18 Z1308 18),(R u55 Z2595 55),(R Z3931 u112 112)⟩,⟨Z498,Z1502,Z2965,(R Z4039 u107 107)⟩,⟨Z784,(R u34 Z1917 34),Z3437,(R Z4133 u112 112)⟩,⟨(R u87 Z1064 87),(R (R Z2195 u47 47) u59 59),Z3735,(R u87 Z1064 87)⟩⟩,⟨⟨Z287,Z1370,Z2664,(R Z3952 u112 112)⟩,⟨(R (R (R Z564 u67 67) u79 79) u107 107),Z1545,Z3015,Z4057⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1997 103),Z3505,Z4151⟩,⟨(R u82 Z1113 82),Z2247,Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨Z398,Z1411,(R (R Z2748 u119 119) u125 125),(R Z3973 u79 79)⟩,⟨Z630,(R u98 Z1735 98),(R (R Z3122 u123 123) u128 128),(R (R Z4075 u96 96) u120 120)⟩,⟨(R u82 Z914 82),Z2070,Z3595,Z4167⟩,⟨(R Z1205 u23 23),Z2337,Z3861,(R Z1205 u23 23)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1282,(R Z2537 u97 97),Z3915⟩,⟨(R u65 Z441 65),(R (R Z1471 u31 31) u61 61),Z2922,Z4006⟩,⟨Z722,(R u98 Z1840 98),Z3328,(R Z4121 u107 107)⟩,⟨(R u82 Z1009 82),(R u98 Z2148 98),Z3666,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1325 82),(R u55 Z2607 55),Z3935⟩,⟨Z517,Z1509,Z2990,Z4043⟩,⟨Z789,(R u98 Z1932 98),Z3456,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1076,Z2226,Z3745,Z1076⟩⟩,⟨⟨Z302,(R (R Z1390 u95 95) u123 123),Z2693,Z3958⟩,⟨Z590,(R Z1552 u96 96),Z3087,(R Z4061 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3547,Z4155⟩,⟨(R u82 Z1120 82),(R (R Z2271 u107 107) u112 112),Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z402,Z1423,Z2776,(R (R Z3977 u79 79) u120 120)⟩,⟨Z634,Z1746,(R (R Z3199 u61 61) u64 64),(R Z4081 u107 107)⟩,⟨(R u87 Z948 87),Z2088,Z3614,(R u87 Z948 87)⟩,⟨Z1235,Z2345,Z3868,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1287,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R u65 Z449 65),Z1490,(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨(R (R Z749 u31 31) u47 47),(R u103 Z1881 103),Z3341,(R Z4125 u109 109)⟩,⟨(R Z1046 u23 23),(R u98 Z2157 98),Z3706,(R Z1046 u23 23)⟩⟩,⟨⟨(R u65 Z227 65),Z1337,Z2636,Z3939⟩,⟨Z524,Z1515,Z2995,Z4047⟩,⟨Z797,(R u98 Z1942 98),Z3465,Z4142⟩,⟨(R u18 Z1087 18),Z2230,Z3758,(R u18 Z1087 18)⟩⟩,⟨⟨(R u103 Z330 103),Z1394,(R u55 Z2701 55),(R Z3962 u79 79)⟩,⟨Z613,(R (R Z1630 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),(R Z4065 u96 96)⟩,⟨(R u82 Z901 82),Z2031,Z3572,Z4159⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3840,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩⟩,⟨⟨Z406,Z1430,Z2799,Z3983⟩,⟨(R (R Z666 u79 79) u109 109),Z1799,(R (R Z3224 u125 125) u128 128),Z4093⟩,⟨(R Z967 u67 67),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3619,(R Z967 u67 67)⟩,⟨Z1259,Z2375,Z3878,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1267,(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨(R u1 Z421 1),(R Z1443 u96 96),(R u63 (R u55 Z2817 55) 63),(R Z3988 u96 96)⟩,⟨Z694,(R u34 Z1812 34),Z3317,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3637,(R u18 Z982 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1303 18),(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),Z4034⟩,⟨Z781,(R u34 Z1910 34),Z3417,(R Z4130 u109 109)⟩,⟨Z1058,Z2174,Z3724,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1366 u31 31) u59 59),Z2647,Z3947⟩,⟨Z541,Z1534,Z3004,(R Z4054 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),Z3495,Z4148⟩,⟨(R u82 Z1103 82),Z2236,Z3764,(R u82 Z1103 82)⟩⟩,⟨⟨Z363,Z1404,Z2733,(R (R Z3970 u79 79) u107 107)⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R (R Z3118 u123 123) u128 128),(R Z4072 u96 96)⟩,⟨(R u82 Z909 82),Z2064,Z3589,(R Z4164 u120 120)⟩,⟨Z1199,Z2331,Z3854,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1274,Z2488,(R Z3909 u112 112)⟩,⟨(R u65 Z434 65),Z1453,(R u55 Z2866 55),(R Z3998 u109 109)⟩,⟨Z718,(R u98 Z1828 98),Z3324,(R Z4118 u107 107)⟩,⟨(R u82 Z999 82),(R u34 Z2135 34),Z3649,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1316 82),(R u55 Z2600 55),Z3932⟩,⟨(R Z510 u66 66),Z1503,Z2966,(R Z4040 u109 109)⟩,⟨Z785,(R u34 Z1918 34),Z3439,(R Z4134 u112 112)⟩,⟨(R u87 Z1065 87),(R (R Z2196 u47 47) u59 59),Z3737,(R u87 Z1065 87)⟩⟩,⟨⟨Z288,Z1375,Z2670,Z3955⟩,⟨Z565,Z1546,Z3016,Z4058⟩,⟨(R u82 (R u65 Z859 65) 82),(R u111 (R u103 Z1999 103) 111),Z3521,Z4152⟩,⟨(R u82 Z1114 82),Z2265,Z3799,(R u82 Z1114 82)⟩⟩,⟨⟨Z399,Z1412,(R (R Z2750 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨Z631,(R u98 Z1736 98),Z3177,(R Z4076 u96 96)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2076,Z3596,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u87 Z1211 87),Z2339,Z3863,(R u87 Z1211 87)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1283,(R Z2538 u97 97),Z3916⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),(R (R Z2933 u59 59) u61 61),Z4008⟩,⟨Z723,(R u98 Z1841 98),Z3333,(R Z4122 u107 107)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),Z3670,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1328 82),(R u55 Z2613 55),(R Z3936 u120 120)⟩,⟨Z518,Z1510,Z2991,Z4044⟩,⟨Z790,(R u98 Z1936 98),Z3460,(R Z4138 u112 112)⟩,⟨(R u18 Z1077 18),Z2227,Z3746,(R u18 Z1077 18)⟩⟩,⟨⟨Z305,(R Z1391 u123 123),(R Z2696 u120 120),Z3959⟩,⟨Z591,Z1617,(R (R Z3092 u59 59) u64 64),Z4062⟩,⟨(R u18 Z890 18),Z2025,Z3553,Z4156⟩,⟨(R u82 Z1121 82),Z2283,Z3833,(R u82 Z1121 82)⟩⟩,⟨⟨Z403,Z1424,Z2787,(R Z3978 u79 79)⟩,⟨Z643,(R Z1769 u39 39),(R (R Z3200 u61 61) u64 64),(R Z4083 u109 109)⟩,⟨(R u87 Z950 87),Z2089,Z3615,(R u87 Z950 87)⟩,⟨Z1247,Z2354,Z3873,Z1247⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z1288,(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R u65 Z450 65),(R Z1494 u95 95),Z2947,Z4013⟩,⟨(R (R Z750 u31 31) u47 47),(R u103 Z1882 103),Z3355,(R Z4126 u109 109)⟩,⟨(R u87 Z1051 87),(R u98 Z2158 98),Z3716,(R u87 Z1051 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1341,(R (R Z2641 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨Z525,Z1516,Z2997,Z4048⟩,⟨Z814,(R u98 Z1943 98),Z3467,Z4144⟩,⟨(R u18 Z1088 18),Z2231,Z3759,(R u18 Z1088 18)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1395,(R u55 Z2703 55),(R Z3964 u79 79)⟩,⟨Z614,(R (R Z1631 u31 31) u64 64),(R Z3097 u64 64),(R (R Z4068 u96 96) u107 107)⟩,⟨(R u82 Z902 82),(R Z2034 u39 39),Z3574,Z4160⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3841,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z411 1),Z1436,(R Z2802 u120 120),Z3984⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1800 34),(R (R Z3225 u125 125) u128 128),(R Z4095 u120 120)⟩,⟨Z970,(R (R (R Z2116 u97 97) u107 107) u109 109),Z3620,Z970⟩,⟨Z1260,(R (R Z2376 u109 109) u112 112),Z3879,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1268,(R (R Z2458 u47 47) u64 64),(R Z3903 u96 96)⟩,⟨(R u1 Z423 1),(R Z1445 u96 96),(R u55 Z2862 55),(R Z3995 u107 107)⟩,⟨Z695,(R u34 Z1813 34),Z3318,(R (R Z4115 u107 107) u112 112)⟩,⟨(R u18 Z983 18),(R u34 Z2128 34),Z3639,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R u18 Z1305 18),(R u98 (R u82 Z2587 82) 98),(R Z3929 u107 107)⟩,⟨Z488,Z1500,(R (R Z2961 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨Z782,(R u34 Z1911 34),Z3432,(R Z4131 u109 109)⟩,⟨Z1059,(R (R Z2191 u47 47) u59 59),Z3730,Z1059⟩⟩,⟨⟨Z244,(R (R Z1367 u31 31) u59 59),Z2655,(R Z3950 u107 107)⟩,⟨(R (R (R Z560 u67 67) u79 79) u107 107),Z1535,Z3007,(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 (R u103 Z1986 103) 111),Z3496,Z4149⟩,⟨(R u82 Z1107 82),Z2240,Z3765,(R u82 Z1107 82)⟩⟩,⟨⟨Z380,Z1406,Z2736,(R (R Z3971 u79 79) u109 109)⟩,⟨Z622,(R u34 Z1719 34),(R (R Z3119 u123 123) u128 128),(R Z4073 u96 96)⟩,⟨(R u82 Z910 82),Z2065,Z3591,Z4165⟩,⟨Z1200,Z2332,Z3858,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1277,Z2511,Z3912⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u61 61),(R u55 Z2869 55),(R Z3999 u112 112)⟩,⟨Z719,(R u98 Z1836 98),Z3325,(R Z4119 u107 107)⟩,⟨(R u82 Z1000 82),(R u34 Z2137 34),Z3651,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1319 82),(R u55 Z2601 55),Z3933⟩,⟨Z512,Z1504,Z2968,(R Z4041 u112 112)⟩,⟨Z786,(R u34 Z1922 34),Z3445,(R Z4135 u112 112)⟩,⟨Z1069,Z2223,Z3739,Z1069⟩⟩,⟨⟨(R Z296 u66 66),Z1381,Z2681,Z3956⟩,⟨Z575,(R Z1547 u96 96),Z3017,Z4059⟩,⟨(R u82 (R u65 Z862 65) 82),(R u111 (R u103 Z2002 103) 111),Z3524,Z4153⟩,⟨(R u82 Z1115 82),Z2269,Z3813,(R u82 Z1115 82)⟩⟩,⟨⟨Z400,Z1413,(R (R Z2752 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨Z632,(R u98 Z1739 98),Z3196,(R Z4077 u96 96)⟩,⟨Z917,Z2077,Z3602,Z917⟩,⟨(R u87 Z1214 87),Z2341,Z3864,(R u87 Z1214 87)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1285,(R Z2539 u97 97),Z3918⟩,⟨(R u65 Z446 65),Z1478,(R (R Z2934 u59 59) u61 61),(R Z4009 u120 120)⟩,⟨(R (R Z747 u31 31) u47 47),Z1852,Z3337,(R Z4123 u107 107)⟩,⟨(R u82 Z1012 82),(R u98 Z2152 98),Z3690,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1329 82),Z2623,Z3937⟩,⟨Z519,Z1513,Z2992,Z4045⟩,⟨Z793,(R u98 Z1937 98),Z3462,(R Z4139 u112 112)⟩,⟨(R u18 Z1081 18),Z2228,Z3749,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R (R Z1392 u95 95) u123 123),(R Z2699 u120 120),Z3960⟩,⟨Z597,(R (R Z1628 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4063⟩,⟨(R u18 Z894 18),Z2026,Z3559,Z4157⟩,⟨(R u87 Z1161 87),Z2285,Z3835,(R u87 Z1161 87)⟩⟩,⟨⟨Z404,Z1428,Z2788,(R Z3979 u79 79)⟩,⟨Z650,(R u103 Z1778 103),(R (R Z3201 u61 61) u64 64),(R Z4085 u112 112)⟩,⟨Z952,Z2100,Z3616,Z952⟩,⟨Z1248,Z2355,Z3874,Z1248⟩⟩⟩,⟨⟨⟨Z184,(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3923⟩,⟨(R u65 Z452 65),(R (R Z1495 u95 95) u125 125),Z2948,Z4014⟩,⟨Z777,(R u103 Z1894 103),Z3384,(R Z4127 u109 109)⟩,⟨(R u87 Z1052 87),(R u98 Z2160 98),Z3718,(R u87 Z1052 87)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1362 u31 31),(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨Z529,Z1525,Z2998,Z4049⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1944 98),Z3488,(R Z4145 u120 120)⟩,⟨(R u18 Z1089 18),Z2232,Z3760,(R u18 Z1089 18)⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1399,(R u55 Z2712 55),(R Z3965 u79 79)⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),Z3111,(R (R Z4069 u96 96) u109 109)⟩,⟨(R u82 Z903 82),(R u103 Z2041 103),Z3575,Z4161⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3847,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z414 1),Z1440,(R Z2805 u120 120),Z3985⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1802 34),(R (R Z3226 u125 125) u128 128),Z4097⟩,⟨(R u18 Z971 18),Z2117,Z3632,(R u18 Z971 18)⟩,⟨Z1262,(R (R Z2377 u109 109) u112 112),Z3881,Z1262⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
