import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s2521673 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 63225610002451) (lf 123709890978005) (lf 3187075)) (node (lf 1187857) (lf 11806492703664705568800) (lf 59930565173291) (lf 105564793733166)) (node (lf 120956615032972) (lf 5436448843) (lf 7047159865) (lf 15033213024)) (node (lf 129204361715851) (lf 119860996235410) (lf 3359035) (lf 129204361715851))) (node (node (lf 13355835527) (lf 31339772813337) (lf 6510338127) (lf 102264245534736)) (node (lf 14161207443) (lf 125358554317000) (lf 59930564993069) (lf 15033172022)) (node (lf 1400995) (lf 12322848423588720623686) (lf 210015311609918) (lf 16107061360)) (node (lf 1433647) (lf 14564253847) (lf 3293509) (lf 1433647))) (node (node (lf 9597722763) (lf 1531963) (lf 15101296848) (lf 105563317338136)) (node (lf 10268893319) (lf 14027399367) (lf 1974385) (lf 12483182650)) (node (lf 3154452519) (lf 62127843434569) (lf 3293443) (lf 3154452519)) (node (lf 26941189333009) (lf 15101272217) (lf 3318163) (lf 26941189333009))) (node (node (lf 9961593089371192508422) (lf 16980123829) (lf 7047012391) (lf 12483584058)) (node (lf 1269899) (lf 58829174300683) (lf 1666395641519816786) (lf 16107044931)) (node (lf 12416524425) (lf 123709085556881) (lf 3309861) (lf 12416524425)) (node (lf 132504104607917) (lf 121510733373595) (lf 3342701) (lf 132504104607917)))) (node (node (node (lf 1204363) (lf 12416622771) (lf 139103053766869) (lf 3416479)) (node (lf 114908697059465) (lf 12953518256) (lf 1630361895557480490) (lf 123156980039726)) (node (lf 1261718) (lf 7315628109) (lf 1693423835615526968) (lf 15033319520)) (node (lf 8633913990596238000266) (lf 6241853525) (lf 3522875) (lf 8633913990596238000266))) (node (node (lf 9740205152083657170950) (lf 4362543159) (lf 53332555800657) (lf 119856431841296)) (node (lf 10268876947) (lf 12027628456416746422278) (lf 110016824881924623227781164) (lf 16107044918)) (node (lf 1384611) (lf 114912858300615) (lf 8658067521) (lf 1384611)) (node (lf 11142112670088899641358) (lf 1728663) (lf 3260743) (lf 11142112670088899641358))) (node (node (lf 11476885643) (lf 1414164371814563866) (lf 15302680738) (lf 123155503644696)) (node (lf 119307280507029) (lf 15638077641) (lf 62129454063665) (lf 119859653066816)) (node (lf 3154436103) (lf 62128917192781) (lf 3449251) (lf 3154436103)) (node (lf 62126769446957) (lf 1794139) (lf 3514795) (lf 62126769446957))) (node (node (lf 113809185431687) (lf 2072757) (lf 196819158614054) (lf 14631067738)) (node (lf 14698373275) (lf 120410416455883) (lf 2007157) (lf 13825253454)) (node (lf 32438747504683) (lf 132505178546321) (lf 3260715) (lf 32438747504683)) (node (lf 132503030800529) (lf 120960977617050) (lf 3441009) (lf 132503030800529)))) (node (node (node (lf 1105927) (lf 2007221) (lf 15101305045) (lf 3441023)) (node (lf 936845489248239752) (lf 811075) (lf 129758144315562) (lf 131953073193006)) (node (lf 35736342700049) (lf 14832771277) (lf 1711438235534524524) (lf 16107044965)) (node (lf 7315267629) (lf 14295916693) (lf 3473729) (lf 7315267629))) (node (node (lf 900812294115631238) (lf 4362543145) (lf 106390194929471084095537232) (lf 131951059927056)) (node (lf 14295441557) (lf 13893165191) (lf 139104127639757) (lf 12482797626)) (node (lf 1482921) (lf 114363102478534) (lf 8657969249) (lf 1482921)) (node (lf 96768768688294) (lf 6510288981) (lf 3359055) (lf 96768768688294))) (node (node (lf 13758472331) (lf 12953542837) (lf 893029) (lf 131951596797976)) (node (lf 972878684850667668) (lf 15638012041) (lf 13577380161131920359472) (lf 128655746220096)) (node (lf 3825606697) (lf 123709085573325) (lf 3383707) (lf 3825606697)) (node (lf 62126769446929) (lf 51133398278219) (lf 3457383) (lf 62126769446929))) (node (node (lf 11745222795) (lf 4362592311) (lf 860233) (lf 15704809578)) (node (lf 14698111115) (lf 129207314800843) (lf 68727329415253) (lf 13825359950)) (node (lf 58827831894059) (lf 1728595) (lf 3440943) (lf 58827831894059)) (node (lf 8855234388183685070992) (lf 53332555817045) (lf 3391859) (lf 8855234388183685070992)))) (node (node (node (lf 4765048839) (lf 11437260579666835849238) (lf 16980353237) (lf 83572547584016)) (node (lf 10134659219) (lf 1876169) (lf 62129722712141) (lf 12885426230)) (node (lf 319523) (lf 8707854109071898132620) (lf 139104597410012) (lf 16913309820)) (node (lf 1450157) (lf 16443482325) (lf 3178821) (lf 1450157))) (node (node (lf 5033287691) (lf 105565532881064) (lf 123709890961617) (lf 10939990040)) (node (lf 10268893331) (lf 5973286983) (lf 139104396091565) (lf 12483076154)) (node (lf 1876149) (lf 1712209) (lf 3187075) (lf 1876149)) (node (lf 1450033) (lf 6510288921) (lf 3277139) (lf 1450033))) (node (node (lf 43431850270727) (lf 16980074677) (lf 1941733) (lf 11678277678)) (node (lf 1269787) (lf 43435877294091) (lf 132506990739632) (lf 13825065027)) (node (lf 15637749927) (lf 132506252353743) (lf 3277079) (lf 15637749927)) (node (lf 106114751783057) (lf 12765570287955624935450) (lf 3457387) (lf 106114751783057))) (node (node (lf 13892706439) (lf 4228309039) (lf 132506789159081) (lf 1335410)) (node (lf 14832328853) (lf 981897982156300426) (lf 134705476960436) (lf 128657491050586)) (node (lf 90068884478223274941366282) (lf 12470404363979179180050) (lf 3408183) (lf 90068884478223274941366282)) (node (lf 63225878454323) (lf 68725718605901) (lf 3408249) (lf 63225878454323))))) (node (node (node (node (lf 1138823) (lf 63225878437907) (lf 123709890977997) (lf 3219847)) (node (lf 82209907429028706310520840) (lf 11806492703664705503264) (lf 1630362445917470794) (lf 11677491246)) (node (lf 10403111055) (lf 6241755211) (lf 1693423836420964440) (lf 15369764960)) (node (lf 129205167022219) (lf 1744981) (lf 3391803) (lf 129205167022219))) (node (node (lf 11208417415) (lf 3825655861) (lf 6376087631) (lf 105562780467216)) (node (lf 14161240211) (lf 1630279) (lf 68727060930637) (lf 827446)) (node (lf 1466531) (lf 12322848423588720623630) (lf 1056893) (lf 138554572243056)) (node (lf 26941189349415) (lf 1777815) (lf 3342661) (lf 26941189349415))) (node (node (lf 10403045515) (lf 32439015923739) (lf 15101264080) (lf 10201096216)) (node (lf 1237139) (lf 14564270279) (lf 62129722695761) (lf 138550948364346)) (node (lf 3691323431) (lf 62128917192783) (lf 3326211) (lf 3691323431)) (node (lf 35737416622097) (lf 14564270233) (lf 3375457) (lf 35737416622097))) (node (node (lf 9731956875) (lf 1581229) (lf 196819561496646) (lf 12885426211)) (node (lf 1532059) (lf 58829979607051) (lf 1666395641519816754) (lf 933955)) (node (lf 15637881001) (lf 132505178579089) (lf 3326245) (lf 15637881001)) (node (lf 132503030833297) (lf 120410684874907) (lf 3285391) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 1482931) (lf 139103053766861) (lf 3359103)) (node (lf 792713258540826760) (lf 581699) (lf 129758144512202) (lf 11677769774)) (node (lf 1261710) (lf 14027432139) (lf 2072701) (lf 138553498501216)) (node (lf 8633913991695749628042) (lf 14564368595) (lf 3350935) (lf 8633913991695749628042))) (node (node (lf 84122371432583) (lf 3825655849) (lf 53332555800609) (lf 123154966773776)) (node (lf 117108257235091) (lf 13893181639) (lf 139104396091627) (lf 933942)) (node (lf 1417379) (lf 114912858300559) (lf 1056881) (lf 1417379)) (node (lf 11142112669538808283150) (lf 1630359) (lf 3342663) (lf 11142112669538808283150))) (node (node (lf 13624369291) (lf 11584834533905444192282) (lf 1876069) (lf 10201374744)) (node (lf 119309428007063) (lf 14027399305) (lf 13577380161132188991568) (lf 123158187999296)) (node (lf 92370185240710) (lf 62128917192777) (lf 3482023) (lf 92370185240710)) (node (lf 62125695672337) (lf 52233044189267) (lf 3359079) (lf 62125695672337))) (node (node (lf 11745239183) (lf 2072749) (lf 1908841) (lf 15033172003)) (node (lf 12550627475) (lf 129206509478091) (lf 8389566579) (lf 15369617486)) (node (lf 58827026571307) (lf 132506252353681) (lf 3309867) (lf 58827026571307)) (node (lf 132504104607889) (lf 120960977551514) (lf 3457393) (lf 132504104607889)))) (node (node (node (lf 1543626759) (lf 31339772796967) (lf 139103322218701) (lf 3473791)) (node (lf 1204243) (lf 11953940565911115726914) (lf 129207784521898) (lf 11677876270)) (node (lf 53328528744465) (lf 15906513101) (lf 1711438235534524508) (lf 16108003440)) (node (lf 11879686315) (lf 14832836821) (lf 3506497) (lf 11879686315))) (node (node (lf 900812294652502150) (lf 4362543129) (lf 106390194929471084095537184) (lf 9664610320)) (node (lf 954862087250813074) (lf 113263121064070) (lf 139104127639725) (lf 113262180548666)) (node (lf 1876137) (lf 114363102478478) (lf 8657969217) (lf 1876137)) (node (lf 96768768688270) (lf 53332287332377) (lf 3457359) (lf 96768768688270))) (node (node (lf 13758505101) (lf 12953542829) (lf 958565) (lf 10201481240)) (node (lf 7969822186296669536392) (lf 1663051) (lf 132507057856689) (lf 131954281152576)) (node (lf 7046832169) (lf 132505178595533) (lf 3326217) (lf 7046832169)) (node (lf 106114751783085) (lf 52232909905995) (lf 3359083) (lf 106114751783085))) (node (node (lf 13892706443) (lf 4362592303) (lf 860201) (lf 16107044899)) (node (lf 14698373275) (lf 120410416439435) (lf 68727329415221) (lf 138552290541646)) (node (lf 58827026554891) (lf 63228026200147) (lf 3457327) (lf 58827026554891)) (node (lf 1466419) (lf 53332555817037) (lf 3424627) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 11437260579116744491030) (lf 16980353229) (lf 10939924496)) (node (lf 10403094675) (lf 1745101) (lf 62129722712109) (lf 548918)) (node (lf 352291) (lf 1695823) (lf 1056863) (lf 131957099724906)) (node (lf 15906250925) (lf 9003002018649834406036) (lf 3195205) (lf 15906250925))) (node (node (lf 2885902347) (lf 105565532881048) (lf 123709823844560) (lf 95667712540696)) (node (lf 10268893331) (lf 7047028807) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 1026919682631073954) (lf 53331750412365) (lf 3195139) (lf 1026919682631073954)) (node (lf 35737416622125) (lf 15101272277) (lf 3391835) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 16980074669) (lf 2007269) (lf 442403)) (node (lf 50031738707987) (lf 58829040082955) (lf 132506990543024) (lf 15033172035)) (node (lf 12416589993) (lf 123709085573265) (lf 3178789) (lf 12416589993)) (node (lf 132504104607919) (lf 12765570287405265141786) (lf 3178861) (lf 132504104607919))) (node (node (lf 113811198697607) (lf 1581121) (lf 131957033566376) (lf 16912769148)) (node (lf 1269901) (lf 1053955576194228362) (lf 7852597337) (lf 131956025983066)) (node (lf 102816082665643) (lf 14698586323) (lf 3424567) (lf 102816082665643)) (node (lf 63225475784723) (lf 68725987057749) (lf 3424633) (lf 63225475784723))))) (node (node (node (node (lf 1204359) (lf 98968060313746) (lf 139103322218715) (lf 3375485)) (node (lf 79724190736521) (lf 96718788228421268019740704) (lf 1630362445917470762) (lf 113261375242286)) (node (lf 10335993998) (lf 7315497035) (lf 1693423836420964408) (lf 128657893703776)) (node (lf 6862972516324592599178) (lf 6241820755) (lf 3440955) (lf 6862972516324592599178))) (node (node (lf 13355901063) (lf 35737953558569) (lf 1843297) (lf 9664225296)) (node (lf 14161436819) (lf 5302198343) (lf 68727060930605) (lf 1876022)) (node (lf 1859747) (lf 12322848423588720590862) (lf 8658067569) (lf 16912449650)) (node (lf 11142112670088899674150) (lf 1728711) (lf 3162439) (lf 11142112670088899674150))) (node (node (lf 11476787339) (lf 1414164371814629418) (lf 1859683) (lf 113259898847256)) (node (lf 1237127) (lf 15638012103) (lf 62129722695729) (lf 12885450816)) (node (lf 30239724199943) (lf 53331750412305) (lf 3350935) (lf 30239724199943)) (node (lf 62126769446959) (lf 123709622493337) (lf 3440993) (lf 62126769446959))) (node (node (lf 113809185431691) (lf 16980123821) (lf 196819561496614) (lf 12886237248)) (node (lf 1794203) (lf 99739700883462732043010058) (lf 1666395641519685682) (lf 119860592590926)) (node (lf 15637749897) (lf 132506252353737) (lf 3162411) (lf 15637749897)) (node (lf 106114751733905) (lf 120960977617098) (lf 3375473) (lf 106114751733905)))) (node (node (node (lf 1335443) (lf 1515701) (lf 16980353243) (lf 3383707)) (node (lf 936828446616682632) (lf 614467) (lf 129758144512170) (lf 15369355310)) (node (lf 1228942) (lf 14832738507) (lf 68727329366109) (lf 15704342629)) (node (lf 3288703019) (lf 14832804051) (lf 3375425) (lf 3288703019))) (node (node (lf 92919001391241) (lf 3825655833) (lf 53332555735073) (lf 15369109520)) (node (lf 14295408787) (lf 113812943986823) (lf 132507057873101) (lf 16912449590)) (node (lf 1482915) (lf 114912858267791) (lf 1056865) (lf 1482915)) (node (lf 97318524510351) (lf 118761350283414) (lf 3162443) (lf 97318524510351))) (node (node (lf 13624500363) (lf 12550758555) (lf 827491) (lf 15369175064)) (node (lf 828746454143238280) (lf 15638143177) (lf 13577380161132188991536) (lf 12885729344)) (node (lf 1384489) (lf 62127843385361) (lf 3514795) (lf 1384489)) (node (lf 62126769446953) (lf 52233044189259) (lf 3408231) (lf 62126769446953))) (node (node (lf 13892722831) (lf 1135012671697354924) (lf 925801) (lf 15033720928)) (node (lf 14698111123) (lf 129207314784459) (lf 7852679253) (lf 128656685744206)) (node (lf 58827831877675) (lf 8265082710607389065360) (lf 3359023) (lf 58827831877675)) (node (lf 7084346957107568115856) (lf 120410617757850) (lf 3482023) (lf 7084346957107568115856)))) (node (node (node (lf 4764852231) (lf 11437260579666835947558) (lf 15101305037) (lf 3506559)) (node (lf 3422740499) (lf 1679561) (lf 1941613) (lf 138550143057966)) (node (lf 53330676293657) (lf 14027432077) (lf 1711438235534458972) (lf 933989)) (node (lf 1417387) (lf 16443449557) (lf 3522881) (lf 1417387))) (node (node (lf 1138699) (lf 106115288703129) (lf 106390194929471084095471648) (lf 138548129792016)) (node (lf 1237015) (lf 1646665) (lf 130307900154029) (lf 119859250413626)) (node (lf 1482925) (lf 114363102445710) (lf 8657838145) (lf 1482925)) (node (lf 96768768655502) (lf 5973385241) (lf 3490127) (lf 96768768655502))) (node (node (lf 1171471) (lf 1581243) (lf 1876195) (lf 138548666662936)) (node (lf 972878684850667656) (lf 50033081294923) (lf 132507057660081) (lf 12885835840)) (node (lf 11879653543) (lf 123709085573321) (lf 3211535) (lf 11879653543)) (node (lf 106114751783081) (lf 12765570287955625001034) (lf 3391851) (lf 106114751783081))) (node (node (lf 113811198697611) (lf 4228341815) (lf 7584161865) (lf 16107462768)) (node (lf 120409073868947) (lf 129206509461643) (lf 8389566549) (lf 123159932829786)) (node (lf 58827831861259) (lf 63227623530515) (lf 3522863) (lf 58827831861259)) (node (lf 32439284441139) (lf 68725987057755) (lf 3252619) (lf 32439284441139)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 9298167940976811344076) (lf 95667175669776)) (node (lf 10403111059) (lf 1876173) (lf 68726792478797) (lf 13825065014)) (node (lf 417827) (lf 44535523139655) (lf 1056831) (lf 15704408170)) (node (lf 1417357) (lf 1777875) (lf 3227973) (lf 1417357))) (node (node (lf 5033385995) (lf 101716906541208) (lf 123709823844560) (lf 10200989720)) (node (lf 10268893319) (lf 7047094345) (lf 9298226494919463764140) (lf 128655343566906)) (node (lf 1368103) (lf 62127843434573) (lf 3219847) (lf 1368103)) (node (lf 26941189365777) (lf 14564368537) (lf 3490139) (lf 26941189365777))) (node (node (lf 43433863536651) (lf 2072763) (lf 7047241799) (lf 1335350)) (node (lf 50031738707979) (lf 58829979639883) (lf 132506722107568) (lf 1876035)) (node (lf 11879653513) (lf 132505178595473) (lf 3195173) (lf 11879653513)) (node (lf 132503030849681) (lf 121510733439179) (lf 3244397) (lf 132503030849681))) (node (node (lf 13892968591) (lf 35737953509409) (lf 128108407095464) (lf 11677384750)) (node (lf 1810587) (lf 1053962173263995018) (lf 7852597305) (lf 14630666330)) (node (lf 102816082649227) (lf 14295916691) (lf 3473719) (lf 102816082649227)) (node (lf 32439284424723) (lf 68725987057741) (lf 3449251) (lf 32439284424723))))) (node (node (node (node (lf 1335431) (lf 1482805) (lf 15101305051) (lf 3391869)) (node (lf 114908697059469) (lf 12953526449) (lf 1630362445917274154) (lf 119858445107246)) (node (lf 10335993998) (lf 5167996941) (lf 1693423836420833336) (lf 131956428636256)) (node (lf 8633859947400709554314) (lf 7852433491) (lf 3473723) (lf 8633859947400709554314))) (node (node (lf 13356032135) (lf 35737953558553) (lf 53332690051161) (lf 113259361976336)) (node (lf 7748434236364146507923) (lf 5302181895) (lf 110016824868412175078228012) (lf 15704342582)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 8658067553) (lf 10773348927599370633250)) (node (lf 11142112670088899674126) (lf 14161600663) (lf 3211591) (lf 11142112670088899674126))) (node (node (lf 13624270987) (lf 1414164371814629402) (lf 7718396003) (lf 119856968712216)) (node (lf 31338296188951) (lf 14564335817) (lf 62129722499121) (lf 113262583201856)) (node (lf 3691372583) (lf 62127843434513) (lf 3416479) (lf 3691372583)) (node (lf 62125695688721) (lf 123709622395033) (lf 3490145) (lf 62125695688721))) (node (node (lf 9731956871) (lf 2072769) (lf 196819561267238) (lf 13825761358)) (node (lf 14698111115) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 123159127523406)) (node (lf 1400875) (lf 123709085524113) (lf 3244331) (lf 1400875)) (node (lf 132504104607913) (lf 990912328639266970) (lf 3408241) (lf 132504104607913)))) (node (node (node (lf 89070240874630) (lf 1482901) (lf 139103322218709) (lf 3408255)) (node (lf 936845489248256140) (lf 680003) (lf 1062978719843958954) (lf 128654538260526)) (node (lf 10335993998) (lf 15906480331) (lf 14020102025498824900700) (lf 15705350250)) (node (lf 7315234859) (lf 16443416787) (lf 3440961) (lf 7315234859))) (node (node (lf 110511187435657) (lf 4362543157) (lf 53332287299617) (lf 128652524994576)) (node (lf 12147957909) (lf 13490512007) (lf 132507057873069) (lf 105565599039546)) (node (lf 1417385) (lf 113813078204559) (lf 1056833) (lf 1417385)) (node (lf 792729753094504590) (lf 1777753) (lf 3244363) (lf 792729753094504590))) (node (node (lf 9731940491) (lf 102816283967642) (lf 860261) (lf 128653061865496)) (node (lf 972861642219094152) (lf 14564270217) (lf 13577380161132188794928) (lf 15369502784)) (node (lf 3825541159) (lf 62128917192721) (lf 3547567) (lf 3825541159)) (node (lf 62125695639569) (lf 52233044189211) (lf 3424615) (lf 62125695639569))) (node (node (lf 113811198713999) (lf 4362592315) (lf 7584161865) (lf 1876131)) (node (lf 12550627467) (lf 120410282221707) (lf 7852679221) (lf 131955220676686)) (node (lf 32438747488267) (lf 8855378520966094717072) (lf 3408175) (lf 32438747488267)) (node (lf 8855301943827497320616) (lf 1810525) (lf 3359091) (lf 8855301943827497320616)))) (node (node (node (lf 4764917767) (lf 11437260579666835947542) (lf 16980386013) (lf 3539327)) (node (lf 5570453523) (lf 1745097) (lf 68727060930667) (lf 12482723894)) (node (lf 53330676293649) (lf 15906611405) (lf 16980484317) (lf 1876082)) (node (lf 15906218155) (lf 14564368533) (lf 3547567) (lf 15906218155))) (node (node (lf 2885804043) (lf 106115288604825) (lf 106390194929471083827036192) (lf 10200834072)) (node (lf 1252013892092182534) (lf 5436416071) (lf 139104396091597) (lf 123157785346106)) (node (lf 1876141) (lf 113813011087502) (lf 3162371) (lf 1876141)) (node (lf 96218677297294) (lf 6510288969) (lf 3162451) (lf 96218677297294))) (node (node (lf 25839664226311) (lf 16980123835) (lf 1908965) (lf 11677319203)) (node (lf 972878684850651272) (lf 58829174317131) (lf 132506990739664) (lf 138551351017536)) (node (lf 12416524455) (lf 132505178595529) (lf 3375377) (lf 12416524455)) (node (lf 132503030849705) (lf 12765570287955625000986) (lf 3441003) (lf 132503030849705))) (node (node (lf 11745222791) (lf 4228341807) (lf 7584161833) (lf 933923)) (node (lf 1269909) (lf 129207314768011) (lf 8389566517) (lf 15369715802)) (node (lf 90067113590792198824411146) (lf 63228026183699) (lf 3359031) (lf 90067113590792198824411146)) (node (lf 63225610018867) (lf 68725718605909) (lf 3375481) (lf 63225610018867)))) (node (node (node (lf 11208351879) (lf 35737953558581) (lf 6510338139) (lf 9664118800)) (node (lf 12013723795) (lf 1876181) (lf 68726792478765) (lf 14630469686)) (node (lf 1368227) (lf 44535523106831) (lf 778303) (lf 138554169589866)) (node (lf 1941677) (lf 1777863) (lf 3260741) (lf 1941677))) (node (node (lf 5033517067) (lf 105565532782744) (lf 15101296856) (lf 102264782405656)) (node (lf 1253527) (lf 7047159881) (lf 9298240007367613317292) (lf 131953878499386)) (node (lf 30239724216359) (lf 53331750412361) (lf 3285391) (lf 30239724216359)) (node (lf 35737416622121) (lf 15101272265) (lf 3244381) (lf 35737416622121))) (node (node (lf 43433863536647) (lf 1581237) (lf 7047241767) (lf 12482723875)) (node (lf 1269907) (lf 50033081278475) (lf 1085497268139327664) (lf 15704342595)) (node (lf 15637815465) (lf 132506252353741) (lf 3227941) (lf 15637815465)) (node (lf 106114751766673) (lf 121510733439131) (lf 3309933) (lf 106114751766673))) (node (node (lf 7600842263877932630150) (lf 11806492703664705568816) (lf 1925227) (lf 102266258800686)) (node (lf 1810581) (lf 1679437) (lf 7852466233) (lf 138553095848026)) (node (lf 129205167055019) (lf 14698569875) (lf 3522871) (lf 129205167055019)) (node (lf 63225878470707) (lf 12839492372788973043788) (lf 3539321) (lf 63225878470707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9e31581c70d11 0x1a02394c451094d 0x188a395c1c703a2 0x1cae395861d038a) (w 0x1342396c2c70541 0x18342e5472f8e56 0x1cce2fe85708e63 0x194239ac60d0b19)) (q (w 0x165239bc7070772 0x17f42fd45958a9e 0x17a22c7c58f0e73 0xa122f4c5fb0bfa) (w 0xf0c150473b83a2 0x1cfe306856c8e7b 0x1d0613982710cf9 0x10dc2fd85fd0b89))) (q (q (w 0x17ee23685028b8b 0x1d0e2a8860b0a41 0x182a3a2c60d0b85 0x14842e187478c1a) (w 0x17da3a5c4370e93 0x18342c047318e62 0x16842e085608b03 0x17423a6c293024e)) (q (w 0x1d46234874f8a96 0x14843a3c7470bed 0x1d5639a856c8ea7 0x3a3abc2f107c9) (w 0x1cb23acc01d008e 0x18342f2475b8616 0x17723afc60b0ebb 0xa4c253859d0bea)))) (q (q (q (w 0x1d860bf81b6894f 0x17923b1c1470349 0x1854290473f8e7e 0x1d9604e810a8c2b) (w 0x1a5a3b3c0bd0219 0x1cba3b4c26f04e2 0x5c40d3472f88da 0x1db628084d08ed7)) (q (w 0x170c2f28285086e 0x8a410a476f8b1a 0x1dce162847c8ee3 0x7140d2875504fd) (w 0x1d742e5475584ee 0x1dd625584d68b97 0x10fc220838b0eb5 0x4ea3bbc3eb07d2))) (q (q (w 0xf1c2214779846a 0x1df61ac84428ef7 0x4323bfc0bf0211 0x1f40854781817e) (w 0xf0405f80ce8f07 0x1e1e038800e8f0b 0x1a523c4c67d0cba 0x33a3c3c67b0f0e)) (q (w 0xa0a3c5c0bf0786 0x17242e3478d84de 0x16ce2f685b28f1f 0x16d23c8c3650885) (w 0x15242bd45b58b92 0x1e5630485828f27 0x3a3cbc669001d 0x199400747998cf6))))) (q (q (q (q (w 0x1e76336800e8f37 0x3843cfc661001d 0xd5415047a181be 0x110c209840f0f47) (w 0xdfc00747a5887e 0x1e8e20187a28f4f 0x14823d4c3c1087d 0xd4422046118c22)) (q (w 0xf1c1e282a10826 0x103c15047ab8f4a 0x8dc3bc47ad8826 0x1cf61de873c8ef3) (w 0x1ebe343807d0dc9 0x1ec63cb80730dc9 0x6a43d9c54b0ae5 0x1cc37345918b22))) (q (q (w 0x1f434447b58f3a 0x1e9c1f647b78dce 0x1ee61a882a08f4f 0x3a3ddc6cf0d8e) (w 0x1ef6150866f8cde 0x1efe07680f1001d 0x1f06381841f0ded 0x1f0e385841f0dfd)) (q (w 0x14623e2c60d0aed 0x14623e3c45908b6 0x1f2615084f90626 0x184a3e5c65d001d) (w 0x14842b987cd8bda 0x15d23e7c1a90ae7 0x102c15045758a9e 0x1f4e30486068fa3)))) (q (q (q (w 0x1f5635082290d95 0x15362a685c70869 0x3bc2e3c0730215 0x1f6612987788faf) (w 0x1f6e34b86a50cba 0xa4a3eec07d0365 0x19ec09d47df8b32 0x15142b147e18e32)) (q (w 0x1c40854545824e 0x9e407786810ac7 0x1f8e35786990f36 0x3ac3f2c0b90211) (w 0x1f8e35787e30fcf 0x1fa635787e70f35 0x1a123f5c0730f35 0x1e5a3f6c07300e2))) (q (q (w 0x1fbe07980ef01d6 0x1b1a3f8c17f0361 0x9e434047eb8fd6 0x1e6c13887ca8fe7) (w 0x3a3fac0ef01d6 0x12423fbc0ef01d6 0x1f408747f982fe 0x1ff607681088ff7)) (q (w 0x1b2a2ddc6090b75 0x15ea3ffc52f0a5a 0xc3415047338e66 0xd44400c4410662) (w 0xa0c39a860a9007 0x11b423347358a42 0x172e2e584d0900b 0x3a403c659001d)))))) (q (q (q (q (q (w 0x111c38248098cce 0x1364164847c9017 0x14b4383480d89b6 0xb3426e480f8a56) (w 0x152c2f54811858e 0x6540cf84908bd7 0x116418984be9027 0x17dc30685d2902b)) (q (w 0x132c2f48508902f 0x206e0b882489033 0x8ee11f81310475 0x8fe09781350479) (w 0xa1240ec1c30509 0x147c28d81c30b22 0x207e2fe85f28b23 0x208618981970979))) (q (q (w 0x1a2426e84d90362 0x11b409e81470e0e 0x15e4282821508d6 0x17c42a885470bee) (w 0x147c28d84e30bde 0x13ac38284470e06 0xc2c17e48238e16 0x209e19a8825866e)) (q (w 0x1a22414c3af0759 0x11b40a3870703b6 0x17dc2bc8505042a 0x17bc2f885510a8e) (w 0x147c28d84e31046 0x1c2c2758705088e 0x20b626c87069057 0x12f2417c495092e)))) (q (q (q (w 0xf9426e84d90622 0xdc423686f50e0e 0x138428282d307a6 0x174c2f785f90906) (w 0x181430385510a8e 0x8f40b1882f0a22 0x146c11f8287041a 0x13ac38284470e06)) (q (w 0x1f64384821d0e16 0x87441581ff0d6e 0x1c2435087030cda 0x121440b8504847f) (w 0xf4e28d849708da 0x8e2306c60d0bdd 0x20ae0ad87d9841a 0x125441781631019))) (q (q (w 0x8741e984850e0e 0x38c127482f8e06 0x137441084d89063 0x15442fb850508d6) (w 0xf4c41787070ba6 0x7fc35b883102ce 0x8fc415882303e6 0x1a84384844709d6)) (q (w 0x146c381870b0e0a 0x125426c423f843a 0x109c235850f07a7 0x17dc28d85070a0a) (w 0x3cc08444278c0a 0x136418984bc8ba7 0x2086099816309ba 0xa54189847d09b9))))) (q (q (q (q (w 0x8e409c880d097a 0xac419a482b9042 0x1fdc3d786e5105f 0x684210841f01e6) (w 0x1b9415888249067 0x20cc07987ef0f5e 0x107c02481870342 0x8fc3bf81210842)) (q (w 0x4d411c48258476 0xc3417d4833825e 0x20de1f483ed106b 0x6843d7883980fa) (w 0x209641988249077 0x20f61f683a5066d 0x11441fc0bf021d 0x20cc41281890092))) (q (q (w 0x7b2412c1210476 0x5c43aa41ed82b6 0x1acc37686ef028e 0x146c363869d0d0a) (w 0x4a409682388eab 0x3ac10482049083 0x8ea104c8411062 0x164431448318f02)) (q (w 0x1b243d7806d028e 0x154210841f0dca 0x211603c800e9087 0x20ac3aa48419082) (w 0x202403b806703da 0x8fc210821d1082 0x209410488310086 0x45c31441ed9066)))) (q (q (q (w 0x1b2434f806d1086 0x8740f680ed0dca 0x20c411f8421083e 0x826061810883db) (w 0x7b60f6877f0475 0x132a11dc73d0759 0xdec150475588da 0x17c43048578904b)) (q (w 0x20c615883369057 0x8f4420c0e50efd 0x1ec40078129025a 0x1cc11f8421083e) (w 0x37c084484380f2 0x210e42188478186 0x20d2424c5f70a11 0x93c1f683e9008a))) (q (q (w 0x7fc1b886b301e6 0x20d627184e103e6 0x1bbc3bc81e1084d 0x14141dc846d0c8a) (w 0x17bc2a885f70a0e 0x1bc42758447106a 0x1b9437586ed0d3a 0x87428d88430cce)) (q (w 0x7b411f8421083e 0x109e061800e83db 0x115c3b94779818a 0x210e22c84bc8ee7) (w 0x146c24b846d1031 0x3c4062800e9033 0x212e086810b013a 0x2136094812d0479))))))) (q (q (q (q (q (q (w 0x143c427c7d30bf1 0x213442548518a0a 0x21360f6878103da 0x43408580c50fdd) (w 0x138c0ff86b510a7 0x141c2fb85510bde 0x1e0432388558772 0x1a7c37e844709d6)) (q (w 0x146c0f6884d0df2 0x7b611f841f043a 0x1ff233dc67b1095 0x1e43cc87fd8186) (w 0x1bcc33d884d80e6 0x8fc21081ed0f86 0x8fe3fe800e83db 0x164233dc07300f2))) (q (q (w 0x1ccc10a4591822e 0x147c0ff81710356 0x215e0ca81868e67 0x1cc03c87f7049e) (w 0x93c022885690b3 0x1b9c21186f490b7 0x216c42c80f310bb 0x180429b485f8cda)) (q (w 0x49c000855b10c3 0x5ae0b5817310c7 0x1c24399885f0d6d 0x217e0f981a100aa) (w 0xecc432c4ed0a0d 0x5cc24482db0526 0x14ec2ac8001016e 0x14e429e853f0b32)))) (q (q (q (w 0xaa42d285a70b52 0x113c14582bb002e 0x173c10c846508d2 0x15242fb85d50af6) (w 0x15bc2b885510a8e 0x108428f851b0ada 0x1b43104017888e 0x19c31440b78d66)) (q (w 0x2dc12780f30fde 0x1b2205bc421083e 0x7cc12780f30512 0x198433d417382ce) (w 0x108420f86b30d6a 0x2dc2c8817305b7 0x6ac0d481670372 0x147c3998201002e))) (q (q (w 0x7cc08e805503da 0x19ec37e4017883e 0x108400b86790de2 0x1af200bc85f083e) (w 0x10840ff86ed10b2 0x5c38286710e3a 0x141a00bc1f30342 0x208c38440b78772)) (q (w 0x15242b881a90372 0x15400b82150af6 0xcac26e41738a3e 0x81404f81088767) (w 0x27e12781230416 0x20d229ec0790fde 0x1bc437284eb088e 0x151c2f8853d0de6))))) (q (q (q (q (w 0x108420f81670af2 0x15242b881ab02e6 0x147c00b82150af6 0x19ec37c453d80aa) (w 0x108420f86710dda 0x5c429e82da8a7f 0x15242b881ab0a7e 0x147c00b82150af6)) (q (w 0x17c200bc17300aa 0xdfc41b41738c12 0x1bd43ce80ed05b7 0xc6c211807100ee) (w 0x20ea29ec7b70d12 0x1dc40480ed06fe 0x15663f687af0d0a 0x1f403c8659047d))) (q (q (w 0x10843d787ed0ab2 0x5c11fc53d083e 0x138c4158216802f 0x51c11f45598a3e) (w 0x19ec34e4017802e 0x5c2c8c65d0d3e 0x6aa2d4c421083e 0x16a435047b782e2)) (q (w 0x8b43244017802e 0xf2c37a45a98efe 0x17c428980e509c2 0x15bc2a885470c0a) (w 0x4240dc81a90ada 0x14f405f81470512 0x1a8402a851f0a36 0x1c14384844709d6)))) (q (q (q (w 0x1a843ea822d0c92 0xf2e00b81ed0e16 0x57429ec2cf0061 0xa2404d80cd01a2) (w 0x40c03c806d001e 0x1b9433486c90c8e 0x107c0f6804301ca 0x8b411483cb0842)) (q (w 0x1dfc31c409b802e 0x19120f6c8090cf6 0x1ec40f680730efe 0x1cf406a41ed8412) (w 0x19ee00e81088be3 0x108420f809b03da 0x5e00b822d0796 0x13ac3e1884d0de5))) (q (q (w 0x108400b85908137 0x200bc3cb083e 0x42a1e5c5390a6e 0x8b410c453781ca) (w 0x16463e985e68a73 0x13922f3c0250669 0x3b43ce47ed89d6 0x20ae0c981889047)) (q (w 0x20d62c186090add 0x20ae0db882b0369 0x20ee08f8121036d 0x1c425482b9056) (w 0x216600b8536909b 0x217e33e82290d01 0x219e38484210de1 0x21a635084210d39)))))) (q (q (q (q (q (w 0x21ae37984210e15 0xfb2436c66d1095 0x1084372486f809a 0x215242ec85d083e) (w 0x146c3c08647045a 0x107c37e84eb0d3e 0x107c37c86fd088e 0x144c1e7824690ab)) (q (w 0x15442a486050b0a 0x7fc27185ef0be6 0x8121e7c51f0a36 0x43c12780c30416) (w 0xf3424480e302ce 0x13ac1e786b70cda 0x1c2437a8705088e 0x21643e188550d42))) (q (q (w 0x16a42ac43cd802e 0x1c24350810f016a 0xcd41a982fc8ab3 0x1fdc07782b1066e) (w 0x143c24b87070ab2 0x152430285d7079a 0x138c2f785f30aa2 0xf3c35b866d0a36)) (q (w 0x1bd4382844709d6 0x217442a86a10e12 0xf3600b88590f86 0x1fdc07782b1104d) (w 0xcdc026879c8ab3 0x93c1d580c50186 0xf340f98559021e 0x111c27583cf0d6e)))) (q (q (q (w 0x1c1435087090dea 0x1f0c42e88550cda 0x86200bc01710b2 0xd5c15043cd828e) (w 0xc5c19884bf079f 0xfb41f583a506f6 0x147c0ff824a8ab3 0x175e0a381aa8b53)) (q (w 0x144a2a7c54f0b11 0x314086458989d6 0x107c06f87970bdf 0x2156085804901ca) (w 0x15428f85d70f5d 0x8b403b81ec90b3 0xdc41f682f10d0a 0x107c00b809b09ca))) (q (q (w 0x1e43d3409b8842 0x2d408441ed85e2 0x7fc28f809b042e 0x16142a485f30af2) (w 0x151c2b7885510b2 0x107c21081670b06 0x1dc03c86848137 0x48404d80ed001e)) (q (w 0x15bc42a8859008a 0x10840b385830a8e 0x59c28f85d7083e 0x1542c185470ade) (w 0x8b405b409b90aa 0x17ce3bf8645016f 0x42400e80c31011 0x108400b804503da))))) (q (q (q (q (w 0x21bc00741ed8242 0x43c06280c30752 0x109a0f6c12103da 0x42c084804500f2) (w 0x36409081ed10ba 0x26e0b3809b0b52 0x109e17880791061 0x12407686b3001e)) (q (w 0x108400b81ed01e6 0x214a0f6c1210136 0x1e9e20f87ef00f2 0x864429c0b5021d) (w 0x15442b6857710b2 0x191c11680b70bee 0x1a1c0a387a70efe 0x217435a84eb02fe))) (q (q (w 0x146c04d81ed0f86 0x108420f80170a3e 0x1f4418409b82ce 0x1240768185001e) (w 0x122c0cb855901e6 0x1a740f6c44905e2 0x26c34f81210d4a 0x26e210841f002e)) (q (w 0x5c378871703d9 0x1bf404d81210842 0x124a04dc41f0136 0x1c5c33c82f10892) (w 0x51c23441ed8de2 0x5c0f686fc8ab3 0x7b604d8421083e 0x1e9e09284550891)))) (q (q (q (w 0x181c2a385f90be5 0xdfc1f483ef0a1e 0x21a424684950a36 0xbc4435842109d6) (w 0x5c04d87a70926 0x1d6408441ed83da 0xbc4210866703da 0x5c04d87a70926)) (q (w 0xbc43338779021e 0x1e9c24982f70842 0x7b607280170136 0x1e5c2f9c0790219) (w 0x107c334877901be 0x124c17a87790212 0x1f0442e86690892 0x5c20f809b03da))) (q (q (w 0x1ed417a83368137 0xeac06280c30ef2 0x124a0f6c31b0cda 0x1e722fcc0490096) (w 0x7b4086475981be 0x1e442e809b002e 0x7b408485f90eb2 0x26c00b885d0f4e)) (q (w 0x1f0e24a85108eb3 0x1e72418c2f1066d 0x3943ac4855818a 0x21ae3bc810890b3) (w 0x26c42c886f8cda 0x114023849290e3 0x5c3d3887110e7 0x21d61d483ec90e3)))))))) (q (q (q (q (q (q (q (w 0x2164438810f0eb2 0x21dc17b877890ef 0x1d6442c8871021e 0x5e00b809b0cda) (w 0x134204dc2290509 0x14223acc34f038e 0x199c435485988da 0x21c617882f70842)) (q (w 0x1c1c43bc4ab0919 0x6a40d5872702ce 0x8542bd85490ae2 0x5c28f8689028e) (w 0x16c63ae85b08e4f 0x1d7617b887110dd 0x1d7442e81ed0211 0x6e426e86fa90df))) (q (q (w 0x14240d4846b08da 0x15442a485f70ae2 0x21aa438c5770af6 0xbd4437841f0cd2) (w 0x19223aec75d10ba 0x1c9c1d6822d0e7a 0x15403380770042 0x19b43bc87030f4e)) (q (w 0x3b43ce83e305da 0x3cc35b81ff0096 0x21ae38486a10eba 0x6da437c4e90a31) (w 0x212a43cc13d02ce 0x6ca435c66d10d6 0x7fc35b487b82fe 0x1b403c87270fee)))) (q (q (q (w 0x1e9c086805500fa 0x19b43bc87090d42 0x21ac42e875d0096 0x1cf40ae80d48e4f) (w 0x98432482650276 0x8743ea822d0512 0x21ac42e82eb0e4e 0x19b438186a10ef2)) (q (w 0x1c9e3ae804b002e 0x8b4051823b0c8d 0xcbc3e0869f0f2e 0x12c17882eb00f2) (w 0x8ee393841f0eba 0x3c322801b0be1 0x1bac17680ed045a 0x43411d885d10d2))) (q (q (w 0x10843ae804b0ef2 0x19a211dc21d0e4e 0x21c22f8c66705e2 0x7fc1d68215075e) (w 0x1e5c0a386b50146 0x1a7c37e87af0fde 0xbc403c832b065e 0x15411d851f0a36)) (q (w 0x10842f88779021a 0x1d740258727083e 0x8ec072885c8477 0x160c123423b8eba) (w 0x15e628f85790a8e 0x14622f8c34f09a1 0x1dc00746678956 0x42407980ed030a))))) (q (q (q (q (w 0x12cc42580450ef2 0x1e9c249848b0242 0x1d760ff84e68e4f 0x21ae02480450215) (w 0x612224c1250891 0x43403c807d0fde 0x21c609080490ef2 0x42c08480730ef1)) (q (w 0x217420f812110e2 0x112424584b30926 0x21c600b823b0f82 0x1e403e87f70309) (w 0x21f6084810d0092 0x48442e887103da 0x112424584b30926 0x7b600b823b0f82))) (q (q (w 0x1f42259c12110f9 0x1f461f284098812 0x21c607a837f07d9 0x5a2ebc51f0bad) (w 0x7b60f6823b0e4e 0x8ee39e80bb0759 0x21ba393c1470e65 0x812399c4e1092a)) (q (w 0x102212cc85b04b2 0x21be19b83e50556 0x161c2f6c5ed0bb1 0x5c42d4848910fb) (w 0x2206108851890ff 0x220e0ca81990365 0x52a442c1550365 0x6cc0db81550046)))) (q (q (q (w 0x19b420f866882ab 0x20ac02481b68cd3 0x221e1d5810c8cdb 0xc3c28c821109f1) (w 0x1bac1f0829b1113 0x7b400b885d05f6 0xc34444488b8096 0x5c3e082fd0536)) (q (w 0x7fc12347c183da 0x6cc2a5867f0b0e 0x120c0c484d50bb2 0x146424a819f0976) (w 0x3141d6875b072a 0x3640f6851f000e 0xba400b87c701e6 0x21b4210888b066a))) (q (q (w 0x12c3e083e107c6 0x201a444c88705a6 0x3b4444800f1076 0x212a444c04b0f82) (w 0x364444887f0cc2 0xb4c02587c101e6 0x51c0d9868e9097 0x12ec10a818909aa)) (q (w 0x14641168579033e 0x1cf43ad83950c9e 0x1af43bc81ff075a 0x147c42585798ce2) (w 0x1f1c07980d903da 0x222c19a82e9002e 0xf841f1886d0842 0x212e443804b0f82)))))) (q (q (q (q (q (w 0x212a43fc171090d 0x7b428f8579088e 0x5c3e380f301b2 0x1084445833505d2) (w 0x1f041f083e310da 0x9222bcc8870096 0x1a4c0b8848710fa 0x12ec0c484d50366)) (q (w 0xe5428c8495033e 0x1b043bc83ad0eb6 0x7b428f871d0cf2 0x5c3e380f301b2) (w 0x1084445833505d2 0x1f041f083e310da 0x212e44382d30096 0x152c33e85871035))) (q (q (w 0x62426a85d90366 0x12540cf84bb0906 0xeb43ad83950a32 0x197434b8779088e) (w 0xcd442585790d4e 0x21b4210888b05d2 0x3cc1f083e30f8e 0x147c06c804b0f82)) (q (w 0xb4c44381ed002e 0x15e620f869e85d3 0x1752174c2e90215 0x21d408745d58c12) (w 0x1e7421088088bb3 0x176407880ed109a 0x221c174833710ba 0x17661ab833485d3)))) (q (q (q (w 0x69a3e0c54f0489 0x1fbc35a473f8e7e 0x1420f820901da 0x1adc3fb81088fdf) (w 0x30c00680050fde 0x21a403988448fdf 0x108435b465d8cba 0x10c03982590d66)) (q (w 0xba40f68017001e 0x1984079824e8fef 0x1ec2330c1230cd2 0xc6c03c87b5083e) (w 0x1e4359466990ba 0xba435b87f70842 0x3cc12c47b18cc2 0x7b400b86690f62))) (q (q (w 0x82400bc66105d2 0x1fbc00b42598342 0x107c35b46618342 0x1ec607680eb0d6a) (w 0x19860b381710cc1 0x7b4330853f0e09 0x125426b453f85d2 0x15e62bc86a08cc3)) (q (w 0x16a4384841f0df9 0x175c2b785470b06 0x82406c80ed0af2 0x15e629f82e900aa) (w 0x215c2bc87b104b1 0x6840f68009001a 0x216c09a820484b3 0x1140c5818701e6))))) (q (q (q (q (w 0x15bc2eb418b8242 0x219c2d485830a8e 0x1ec606c81088af3 0x3c06280790af2) (w 0x62c00b865d00aa 0x6840f682e90cd2 0x1ed61d481088af3 0xba4021804707da)) (q (w 0x1dfc06c85a88fdf 0x8b42a386390b06 0x19e42eb87270ade 0x5c3f785790ce2) (w 0x96432e86690316 0x1540f681a10a7e 0x18042db401785d2 0x8fa12cc5990317))) (q (q (w 0x5e17481ed002e 0xb942cc86010b59 0x13ac37941ed8526 0xba620087a2847f) (w 0x14fe03c807d100d 0x14fc34280771011 0x42402187af01da 0x1e43b34547821a)) (q (w 0x147c28d873a8af3 0x16b626e86d28b07 0x71434881c30c61 0x146c42c45b78342) (w 0x197609e82188baf 0x133a334c4970a29 0x17f42e74727892e 0x1b1c1aa87ba8b9f)))) (q (q (q (w 0x1cee02183328bfb 0xa823b3c4030541 0xaac19847a38726 0x1b1c03c87ea8f5f) (w 0x1fae076810e8f77 0x69423284810999 0x136c0af847c8903 0x108c36447ef89ae)) (q (w 0xefc15047f78d8e 0xb0c150481b8776 0xa5414d8802908b 0x200e086832f0d9e) (w 0x200c425c81b0885 0x200e086832b0d9e 0xf74426c81b0759 0x200e401801690b3))) (q (q (w 0x199401087bf0211 0x1b1c21186c9021a 0xc3442c485b9006 0x2134185844090b3) (w 0xe7421f485d90b2 0x216c42c885d10cf 0x108421186cb0d92 0x200e36788030d8e)) (q (w 0x5c401886707c9 0x1cc6398846490b3 0x1eec1be85fd0661 0x200c20f86cb066e) (w 0x216436484230d8e 0x21341a8833090b7 0x107c36386cb10b6 0x1b3c42c86c90846))))))) (q (q (q (q (q (q (w 0xe34426485b9006 0x5c18886cf0bfa 0x200c363833110b6 0x21341ef81088bfb) (w 0x108c36586c90806 0x216c36785fd0842 0x1d9e20087668bfb 0x200e2fe839f0885)) (q (w 0x108c363832d0219 0x17f442c885b8d92 0x100442d48599006 0xb0442c83110542) (w 0x5c2fe86cf1006 0x200e22386d08bfb 0x1202399c7330905 0x152c2f285710ba2))) (q (q (w 0x15ec2be85510a92 0x8b423682190aee 0x71c0a3851f0a36 0x124c17a87788903) (w 0x15442b681a502ce 0x1b4c0e3872f0bca 0x146c1ad83590c46 0x5c2fe86650a3e)) (q (w 0x1a640a381a10f4e 0xbdc1f645498672 0x1b243bc80c50f7e 0x17f41d486650846) (w 0x1b1c2a484428a97 0x17f41d180170a96 0x152620380168747 0x1204369454b8d92)))) (q (q (q (w 0xcd41ad83590c46 0x1de405f80730c82 0xeac00b80b50cca 0xe8c36886990bfa) (w 0x1efc2a583e88747 0x1b1c21186c9018a 0x17f41d486650746 0xcdc1f687f68747)) (q (w 0x1c40aa804d0092 0xea41d586650ef2 0xe8e1d186810bfa 0x1ee21d4c5ed090d) (w 0x67c40a454b86aa 0x15b603e83368aa3 0x1bda2bbc639001d 0xa222bdc6eb0846))) (q (q (w 0x21842cc457d841a 0x218a2ccc2930002 0x11922fec1f503fa 0x146c23681470b96) (w 0x4a6094800e8b97 0x18e63cb84231011 0x42a332c3650541 0x108c34e47b980c6)) (q (w 0x108c32347bf8d3e 0xc4421f47f78c8a 0x27408648158886 0x1104163843e90b3) (w 0xe561ca851890b7 0xcc242ec34f086d 0xd84220486185e2 0x14843a3850690cf))))) (q (q (q (q (w 0x10ca434c4eb0e8f 0x16ec30747498e92 0x1662436c52107aa 0xbea16ac2d505be) (w 0xb7e1f483e50096 0x139a17dc3170979 0xe6a25ec4890486 0x120a1d3c3a70742)) (q (w 0xf141504599892e 0x11ac26e4875878e 0x8cc14285090372 0x19961af866490fb) (w 0x137426b819b05f5 0xa84189848e910f 0x1422444c2c70eb6 0x171623683b90b8a))) (q (q (w 0x244047801b0065 0x22360fb874c9117 0x6da447c3f507b1 0x12c39d4885910a) (w 0x224603683348e77 0x224e237834b0995 0x132a082c0630209 0xcfc21b48958686)) (q (w 0x22663078520912f 0x226e1fa825d0d29 0x183a44ec3f50e91 0x143c29086070c12) (w 0x168e2d182928c0f 0x1742304c6050a21 0x11b423185210f9a 0x1d1421845d18d22)))) (q (q (q (w 0x153c30b460b8c16 0x1d16290824b0c1f 0x17a62fd85e90995 0x19fa3e6c69108da) (w 0x165c2bf489f84ae 0x148410b86170aff 0x2286023810a8b2f 0x228e19980210661)) (q (w 0xa22452c21d0511 0x79c26e88a782c6 0x1d4e3a985fa9153 0x118a3afc75f0a41) (w 0x167414948ab88da 0x132c2c8850e8b3b 0x22b632c87788b23 0x129a2d0c5a10525))) (q (q (w 0x182c29044a78322 0x37c033800e8c17 0x18740708779021a 0x196632c81170efe) (w 0x16f212cc2590525 0x183c29045bd8b92 0x183e3a986908b93 0xbe23bcc2750cfd)) (q (w 0x22be246848b009a 0x1a522e4c5c9048d 0xe4c22148b18a32 0x11ac28148b38882) (w 0x424021810c916b 0x116e22d84f8916f 0x612102c1230409 0x4840c441858242)))))) (q (q (q (q (q (w 0x61e09081868313 0x12ea0a5c11f0295 0x115c23d44bb88b2 0x12fe22c84be88f7) (w 0x14fa23ec45708f9 0x46c0bc44f980e6 0x14fe29585fa82f3 0xb92173c28d05cd)) (q (w 0x114425442e5851a 0xde614783788953 0xaa20bbc11b02ed 0x14b405b42a98516) (w 0x17ee20f888e816f 0x5523b8c2710ee1 0x14c442e41559076 0x2176208843e9077))) (q (q (w 0xb520b5c11b02d5 0x107c44e42d5851a 0x215e0908856911f 0x1dba2e2c52d0b89) (w 0x1f1c3e4476f8a5e 0x15062a080008f93 0x22a1c5430001 0x156c09340018a76)) (q (w 0x156e2ae81268a77 0x49a2aec55f024d 0x166c14941278ac2 0xa4e2cf82928abf) (w 0x14822b0c6170a41 0x18042d245218c26 0x159630085648b37 0x156a000c6030001)))) (q (q (q (w 0x180c2af455b8c06 0x15762fa855c8abf 0x15a22cec5f50b39 0x178c14945698bc6) (w 0x15062e085408527 0x154a2cfc5c10b41 0x162c2a145538b16 0x47e08f800e8a87)) (q (w 0x3a096c12d001d 0x4840074125824a 0x48e091800e8243 0x3a095c12b001d) (w 0x19d4007458b8cf2 0x1696338800e8b43 0x4ea007c61b001d 0x2c09d4007800e))) (q (q (w 0x36006813a8017 0x1cba09dc1590ee5 0x149c44745c18a56 0x17d615183308bc7) (w 0x180644c87d30a21 0x180e23884730e99 0x28c309c857049d 0x1d0c2c646178012)) (q (w 0x19c63af84ce8c37 0xbf233ac4b70fdd 0xbf619a8331008e 0x135c26e819b1085) (w 0x16642f685208337 0x12ea33cc68f0d22 0x10408044bb833e 0x2ca397c0e10216))))) (q (q (q (q (w 0x40404c80b3841e 0x105443340998212 0x223e30d82848ee7 0x2c0068007100d) (w 0x19c624b8670913b 0x22e606c837107d1 0xc9245dc30b07c9 0x16602c88bd854e)) (q (w 0xf6416ac37705a9 0xa8245fc42307ae 0x230e34688c18822 0x2292462c61b0501) (w 0x12542c848a58372 0xf243d3846d115e 0x12fa463c69309d6 0x122c24988c9832e))) (q (q (w 0x230e461843e9197 0x1f32466c4950995 0x47a3e6c4eb092e 0xeec46148cf803e) (w 0x1a42461c68d0542 0x19c08647cd8f9a 0x14fc40b859891a3 0x19f240bc4eb088e)) (q (w 0x234e074867f03fe 0x201a46ac48b0d1d 0xf8e1f1873b1146 0x201a46bc4eb0c1d) (w 0x10fa11dc23b0182 0x128c3a648d98776 0x6e426844a3894a 0x6640f848db8512)))) (q (q (q (w 0x1d7c26541f18512 0x237e24b84ca91bb 0x232a25dc4bb0a31 0x9340c248cb85e2) (w 0x13a427588b091c3 0x1f2644087c89163 0x1fba440c21108b5 0x205446148e3862e)) (q (w 0x1a3c16e881691cb 0x11243f7848b0d22 0x1a3418b830d0622 0x235240bc8c30d26) (w 0xc4c1af84490f9a 0x205c22083390616 0xebc46186930d1a 0x110418987c88f9b))) (q (q (w 0xa6c3e686950826 0x239434386851186 0x1f3644085188f93 0x12a240bc30d0915) (w 0x22062448483031e 0x21b244ec68d1139 0xd0c3aa48d585ba 0x217a472c7430bca)) (q (w 0x239e458874704ce 0x23a61f788e5092a 0x182a473c3ef11cd 0x111c440460b8686) (w 0x23541b9859d0bba 0x235644c85d505ba 0x1a3c16e84470905 0x239c475c4950956))))))))) (q (q (q (q (q (q (q (q (w 0x22642ea88e90d22 0x1fba473c6850d12 0xcec46a868f0956 0x1e3c2188339067e) (w 0x1a0c345868d0c2a 0x239c30586910d2a 0x1a1c34286890d26 0xa0434048e78d2a)) (q (w 0x15842ca826710be 0x106c15048e98856 0x99c34044198832 0x1a0442f82848837) (w 0x136c30e81b903d6 0x23b621a8339068a 0x98414482371139 0x19640dc868104ca))) (q (q (w 0x11b421a88ef89a2 0x22f445f48f18686 0x1dfc3c080d900aa 0x1a4447588ed085e) (w 0x16d43c785e511e2 0x1d0c2ca85bb0baa 0x1a2c2b088990c2a 0xec41db86850cae)) (q (w 0x1a1c47483b90c76 0x1a5434488e70d26 0x22f62a285e08b77 0x227245fc75d0cfd) (w 0x136c0f481e304d2 0x10c419c83450c3a 0x239e34a86150f1e 0x22721cac3930729)))) (q (q (q (w 0x1f320f1c1e903c6 0x12f41ed41e9872a 0xcfc19d88d4872b 0x54428244bd8862) (w 0x141246ac47709a2 0x1f4c28948e988da 0x23ce27588ed9132 0x23ca47ac4970a1d)) (q (w 0x196431d48f787ea 0xc6c2dd4659822a 0x23e647b83c9084a 0x23dc478c8f10d29) (w 0xee431d86150f1e 0x23ee29085eb0c16 0xa5c3e6849511c9 0x1a5447d83ef11f2))) (q (q (w 0x1e9c45748e591ee 0x16ec255829511ef 0x1f4c2c484250d2a 0x162434a48f99132) (w 0x1a4418d88f891f7 0x3643bf48f98d1e 0x18ec47c82dd07b2 0x16f447283c90772)) (q (w 0x12ac47348f98c2a 0x11ac33048e78d2a 0x13ac281850f11fb 0x1f4c308873911ce) (w 0x1e3c21883391132 0x162425e48e78c2a 0x1f4c47c88e70d1e 0x1a2c30a88990f1e))))) (q (q (q (q (w 0x12f647286910d06 0x1f32473c8eb0d29 0x109418d85bb052e 0x17541e488e70d2a) (w 0x12f41fa83ef1132 0x135a25ec8e50d22 0x13622ddc2c50582 0x1372164c4db0592)) (q (w 0x196434048e583d6 0x1a4a473c4db03d6 0x78c1b644bd897a 0xa5c14d84d709b2) (w 0x844281846b0f9a 0xfa20f1c51909d2 0x97c44e436d81ca 0x9840f2889c91d7))) (q (q (w 0x16742df83fe91f3 0x138404b837887ff 0x644141437989c6 0x16fe11781270a22) (w 0x1a0447fc1eb0511 0xd14216861d0b7e 0x10b610e86570d16 0xc94190803905cd)) (q (w 0xde422e844705cf 0x1f7c2d7818b085a 0x11cc238859d0b3e 0x1a2c43484eb0a06) (w 0x207c2b085950d06 0x22643e986110e72 0xfec1fe86150b6a 0x1a42216c4bd0d26)))) (q (q (q (w 0x1a4c275842d0a7e 0xffa216c6110e72 0x138424184ed05ae 0xdec15082b5088e) (w 0x12dc34782df06e2 0x1a340f184950956 0x109418d86830d16 0x184439c881f07de)) (q (w 0x10b434a88990baa 0x106a238c4bd0d0e 0xc2413ec4cf04fa 0x1d1c281847507fe) (w 0x184439c86830d16 0x10dc34a85210bd6 0x1d521ffc6150f1e 0xfbc1ff88b1092a))) (q (q (w 0xffe1a185210bd6 0x21943e6849504f9 0xd0c21b83ff0706 0x1ce41f784710d22) (w 0x17ac30a878f0c22 0x12f421686950a42 0x784475427d8d26 0x87442f828903ce)) (q (w 0x111c173845d0a0a 0x1a2c2ce85af0852 0xff41db83b10d06 0x88c33e42e789d6) (w 0x132c28284a5024e 0xb9c34888d508da 0x1ce42da85eb06f2 0x184430a8521103e)))))) (q (q (q (q (q (w 0x13ac2cf87df0316 0x195c341868b07fa 0xb9e21483b1076e 0x132c2688309094d) (w 0x23841f443ff88da 0x12341c7819505ee 0x12ac33387cd0916 0x1a2c23f83ff0d22)) (q (w 0x1e9c34a83ef0d06 0x1a040b6889e885b 0x50c2428281024e 0x13fc4588465092a) (w 0x62c1bc84ef09f6 0x1a0c345859f0fbe 0x120a22ec4470cae 0x19f2181c3090606))) (q (q (w 0x173c2b0859508ba 0x22642ea8611103e 0x1a3c22383030d1e 0x14842ea85eb085a) (w 0xfbc17386951132 0xec41db84bd0d0e 0x1a4c13e84290856 0x23b4275869284fb)) (q (w 0x78c25b82de85cf 0x10b625588e68613 0x139c16988d307d5 0xc2424a83710906) (w 0x1034347842503c6 0x207c216868f088e 0x22642ea86110e72 0x187417386950d26)))) (q (q (q (w 0x1e3c2188339068a 0x182c34886150e92 0x12f4343827d0636 0xc2612c837883c7) (w 0x612173c27d05cd 0x10b61f4824d032a 0x10242dd823b0759 0x1f3211dc68d085a)) (q (w 0xbdc11d837b07ba 0x1e9c245848d05da 0x1284241423b8956 0x5da176c53b05ae) (w 0x120c24484a1006e 0xa4c19d82d70646 0xde40ff85b90ad2 0xa4e341868b09c6))) (q (q (w 0xf2a176c2ed0fbd 0x165c4038201006a 0x1a0c05a80bb0182 0xf7c3e643dd8cae) (w 0x215c241824f092a 0xf2c33f803505c2 0x139c0f9820103fe 0xf741d6837106f6)) (q (w 0xa8c153814305da 0x13fc277846308ca 0x111c33e829309f6 0x173c40f85d50b6a) (w 0x1a3c30888990c2a 0x1a0c34586930476 0xec41db83af0cae 0x1a1c0f183b90c76))))) (q (q (q (q (w 0xd61738695097a 0xee431d88f311e1 0x1e3c29085eb03c6 0xd4348827d0c2a) (w 0x13ac47a40358d26 0x9f617b83ea83c7 0x93c149c20b0409 0xb1c166877485c3)) (q (w 0xbb63d3848a85cf 0x201a1eec58d0509 0x1102216c0c10176 0x186c3c6445d8cca) (w 0x129624a84de88e3 0x9fa052c0a50c2d 0x13d42518231039a 0x8c628a851309ee))) (q (q (w 0x117207fc0ff01ad 0xefc3c844a791b2 0x129a2b4c7c9097b 0x16e601a86890d1a) (w 0x230c2dc84030ad1 0x12f401a86890636 0x235a25ec0350d12 0xd4344843f075e)) (q (w 0x15a625e86950d26 0x230c2b484030f91 0x16e601a86890636 0x15a401a84070d11) (w 0x110c19c88c68b77 0x78c34785bb0d0e 0xa541df856907de 0x1a4444c87d30b72)))) (q (q (q (w 0x1a5418d8693097a 0x1f3225ec0350d12 0x110446183130536 0x2334457456990b6) (w 0x12f420b85688b73 0x1f3201ac0350d12 0xc5c46444bd896e 0x5e22b4c48b0926)) (q (w 0x18720bcc55d0ace 0x22b431d80630226 0x16ee084877f0216 0x120a2a6c54d0c29) (w 0xdc416984e10a1a 0x143607283e907d6 0x1cca2dfc0550215 0xfa41f5837105a6))) (q (q (w 0x185e256848a8c17 0x124c25a80490309 0xc4439644b58916 0x15940bb472d8726) (w 0x207c270453b8a76 0xa6c46145658c22 0xdcc16a4733852e 0xc5c18783e485ab)) (q (w 0x1e3618882a086e7 0x19823e4c34311bd 0x1814218850f0672 0x42a330c3f50b86) (w 0x22b4086485780da 0x16ec30e80e100da 0x39442b45bb8226 0x7b601f81ec90cb))))))) (q (q (q (q (q (q (w 0x201a44fc1970309 0x1d5a032c06900ca 0x1f321ccc399071e 0x1982258c2a10962) (w 0x18443a18739116a 0x124c02283328cc3 0xbac30b47cd85ea 0x61443888068c2f)) (q (w 0x124c0cb87cd1146 0xf8a3e6c2f10916 0x1d5c1f583e38146 0xd242af487185e2) (w 0x63424248a38b4e 0x53c093849b099a 0x13bc28484650b3e 0x11b41a5834909da))) (q (q (w 0x1a0c34586910c1e 0x17dc2f284470cae 0x175430885cf0e86 0x157c2d3414f9132) (w 0x10d445182a8915b 0x22c6130889c9147 0x22d614481df11f1 0x1a041a7821d0c3a)) (q (w 0x196434a84310a12 0x1d2427585c30bee 0x1a44236860f0e86 0x198627586609187) (w 0x1a54458c2651161 0x22a43e686870cc2 0x196421886810672 0x1a143a187490b86)))) (q (q (q (w 0x1a3422488c3006a 0x236a330c6890d26 0x217c45a861d069e 0x22c23e6c5e5043a) (w 0x151242fc8b5046e 0x1a0414281c9039a 0xd2430e85a310be 0x1a0c3458435069e)) (q (w 0x10bc47743498cae 0x14142778348885f 0x162434a842f0f9a 0x170c2f285f70c0a) (w 0xec41db87430b1a 0x1a4423683b90c76 0xaac19487ee8693 0x1f3647986948653))) (q (q (w 0xca41d6837110d9 0x1a1c16982f5085a 0x1f34255823b0916 0xd241dc863b075e) (w 0x112434486930cc2 0x8ee01a86850d1a 0x1a0445488b111f5 0x1d2421886590672)) (q (w 0x1d0c30285c31186 0x6421788a28653 0x11b40f184650d2a 0x1a0c34586910ba2) (w 0x17942e18447006a 0x18442e787430c0a 0xee431d83b1076e 0x50c23243498652))))) (q (q (q (q (w 0x1274446414388e6 0x13ac28784e3093e 0x11941098504885b 0x10be12b86808427) (w 0xce426e81b9050a 0x19642174449886a 0x84c23585010892 0x163427181ff0cfe)) (q (w 0x1a541a485f70b86 0xec42e78143085a 0x184440f8329076e 0x19f422387430c0a) (w 0x84e34586830cae 0xd7402a80830c39 0xc1c0c68331066e 0x120c24282d30602))) (q (q (w 0x156c2a984a10052 0xaa42d385ab0abe 0x118c23282a30032 0x50c10984ef09f6) (w 0xedc1d883b90692 0x155c2e785d50652 0x111c3a186111132 0x1a2c33e823b0d1e)) (q (w 0xd434286570d06 0x1e8a014c6930d12 0x3d427c4083861a 0x201c17a83328427) (w 0x64154423b80ca 0xd4c1e7430188ca 0xca61ab87ae860f 0x12e19b804b0215)))) (q (q (q (w 0x7b21a4c1170835 0x17542f584851126 0x111c44c85210cf2 0x125c01a86830d16) (w 0x118a0f6c68f0d22 0x12d446543cf857a 0xbc41f580e90f4e 0xff41fd83ef03da)) (q (w 0xa434a83f50d0e 0x1a4c01a86850d12 0xd4c1ab882483db 0xfbc34688710eae) (w 0x1a2401483f50d0e 0x96220dc0350d0a 0x13ac2818379057a 0x170c2fb8173086e))) (q (q (w 0x1a2c22387431132 0xfd41fe83fb0d06 0x1a3c34a86890052 0x13ac1db830884b3) (w 0x964223889902e6 0xff41fd86830d16 0x1a54344802907ea 0x1a4c0f6841b0d1e)) (q (w 0x5cc28641ed8d2a 0x1a3c22388990baa 0xfbc07283eb05e2 0x1a2401483f50d0e) (w 0x20ba12cc0350d0a 0xe6a032c23b00ca 0x2b430784e9073e 0xbac15582a106fa)))))) (q (q (q (q (q (w 0x1940368333066a 0x1a1401483ef0d1a 0x187421b8339006a 0x1a443a185c31076) (w 0x53c34440658d12 0x53c032868e829f 0x1a243a185c3086e 0x123417a818480cb)) (q (w 0x12ac135889b0916 0xddc00c8542829f 0x5d423284630bc2 0x19fc23584a9072a) (w 0x122444d84d7031e 0xbf416984b70906 0x142c32b86830662 0x111c260868707e6))) (q (q (w 0x37c05341758d1e 0x2b427481f3074e 0x13e427084e706fa 0xa8416983d10666) (w 0x135c24a84b70906 0xa8c155846308d6 0x173c21b833902ea 0x170c2de85d502e6)) (q (w 0x1d0c30a88990c22 0x1940a7868f088e 0x1a1c349868d0f4e 0xa41f781ed0d12) (w 0xffa032c0350d0a 0x1d0c2f28429076e 0x11fc3d3814f0d22 0xfc428586830d16)))) (q (q (q (w 0x1a1401486890d0e 0x111c2e840a7806a 0x642368464815b 0xae43ef859b0552) (w 0x1a0c3458691015a 0x1a2401483f107e6 0x18442e78447006a 0x226c45f867c815b)) (q (w 0x18ec05f83ad06e2 0x111c1d786870772 0xf44440414f8d1e 0x167c2ef84fb09c2) (w 0x53c1518463057e 0x5cc2e780ad0982 0x111c44c86110baa 0x1a2c03280a70d1e))) (q (q (w 0xfcc0f6850b0d06 0xa4343869307e2 0xa6c25e40658d12 0x2b607684f8814f) (w 0x11ac26184d70d21 0xcd424a82a308c6 0x10dc05684830672 0x18442e185d50b9e)) (q (w 0x1a3c22387431132 0xf941f4875705a6 0x1a1401483ef0d12 0x2b63498065006a) (w 0x10dc305833907c5 0x22642e185d502e6 0x53e34784470e86 0xe940c28213066d))))) (q (q (q (q (w 0x204c1f584930bf2 0x1a1401483ef05e2 0x2b43d38065006a 0xfbc34480ad029e) (w 0x1a1403281ed0052 0x2382056c693006a 0x204c1f584930bf2 0xd434283ef05e2)) (q (w 0x53e01487a700ca 0x118a0bac18b06f1 0x62c1bc84fb0602 0x1a2c1db87df0b36) (w 0x5cc2e783030d06 0x111c44c86110baa 0xf24344814f0d1e 0xe243498065006a))) (q (q (w 0xa12014c029015a 0x163421b85090992 0x18443a1878f0e72 0x96434940658c2a) (w 0x217c31d40ad8d2a 0x2b432c85bb0d02 0xd434286890052 0x62e23684d0829f)) (q (w 0xa40a783490c39 0x1102014c689015a 0x1a1401487330a96 0x212a056c68d006a) (w 0xd434287330a96 0xa405684150d1a 0xd61df843a8053 0x1102056c7ad0961)))) (q (q (q (w 0xb9c17e414f8f5a 0x1a220f6c2950586 0x148c34a42138a5a 0x14ac348423b8052) (w 0x19d440d42598052 0x206a15cc68d059a 0x1a3415c84d7096e 0x8ec01482130886)) (q (w 0xeec33242b984b2 0x1994207843f0d1a 0x1a3411d82590572 0x922014c0290426) (w 0x9d433e42138a9e 0x1b4086423b8cfe 0x13dc27a84a284b3 0xaf606f87ca8573))) (q (q (w 0x2fc31e42bf8086 0xb9e02481208587 0x128a17ec3b90585 0xaf2180c47508ee) (w 0x60c12742bd81c2 0x8be11782808613 0x49a1a4c4151181 0x93a0ddc1bb037e)) (q (w 0x2c3e541bf8416 0x82e00386a5001a 0x152a1bcc1dd0365 0x1e9c24943958776) (w 0xe9e0a581b68737 0x28c1f243d1910a 0x38c08543e387d6 0x103e03e833487cb)))))))) (q (q (q (q (q (q (q (w 0x106e07780eb0f95 0x124c246830f05f1 0x82e352820a885b 0xa22217c35b0881) (w 0x12860f28449846e 0x1f2a251c25f0415 0xcd439d809d004a 0x12c6036810b021a)) (q (w 0xccc19a830d1089 0x128e13184a2861b 0x2440b282d11115 0x5660ac814a85a3) (w 0x12d612982510415 0x12f611a82370415 0x1a615880690669 0x1cfa1f4c40907d1))) (q (q (w 0x1c2a261c72702e2 0x30c3f544c98b32 0x14060b385a889c3 0xfb41f5838d0f19) (w 0x52c09781888a1b 0xf44024882b07a2 0x154e24f85108a1f 0xb822abc1cb024d)) (q (w 0x47c0db455b82fa 0x55c0a5455f8242 0xccc02683d08b37 0x12e039804a8b4f) (w 0x160a2d4c8350491 0x3c441145838222 0x93c12882048b57 0x124c44f848a8b77)))) (q (q (q (w 0x177e06185768ba3 0xcdc19982c10a19 0x182e078810a8a1b 0x183e0a4814110c5) (w 0xaa230ec1c70c41 0x1392154c28b115a 0x71c2e544e582e6 0x6962ba81a48b97)) (q (w 0x12fa32bc1ff0429 0xd3c3904659833e 0x39420683ea8cc3 0xab615685d887d7) (w 0x110c2ecc4110a95 0x1bf427586fe8cf3 0x1a3e22384e28d17 0xc3e246830f0925))) (q (q (w 0x1a62348c34709a1 0x1a8234ac7410fe6 0x38c0844733828e 0x1cfe257848c8e77) (w 0xc8a3a4c5250995 0x14c444a47578686 0xc3c32c848c8f1b 0x1e8e3e085608cb3)) (q (w 0x15ae0bb85410ad5 0x1ebe31981d90da9 0x1c5c00580070b15 0x7540e980068f83) (w 0x1c09081b08f9b 0x2c003811f0016 0x2c003879e823f 0x9d43cf47eb8d76))))) (q (q (q (q (w 0x2f403887890fe7 0x204e0d081090216 0x2f4411c0770219 0x1fce3f987ca904b) (w 0x1de2417c0ed0fc9 0x9dc33e477984f2 0x6c23edc7790fb6 0x65441288358296)) (q (w 0x20ee12987db046e 0x21160be80710365 0x2094422866f023d 0x7c0a547e78fce) (w 0x5ec0a5c1b30362 0x6c402188ce908b 0x21143f3485f8366 0x22723f3c237046a))) (q (q (w 0x1f9c25a825304f2 0x1f6c25ac237046a 0x1f9e3f288128fb7 0x20d2409c83b0979) (w 0x6543f3885f000a 0x20d600687ea8fcf 0x204c13a86bb0fce 0x8dc11a84b50fb6)) (q (w 0x3408f4287850e 0xf7c1c68380823f 0x1c9c2d88322896b 0x1e6a2d8c34705ba) (w 0x5f400387db801a 0x1f6a0bdc6cf02f6 0x1f6e36780070016 0x16c628f851d0b61)))) (q (q (q (w 0x210a3f3c0770f35 0x204e26c84dd0626 0x5f40da80770fd1 0x56c0ab826d0362) (w 0x1a6411c883304ea 0xa1c106850b0d2a 0x1f9e03887e684db 0x1fa635782750d31)) (q (w 0x20ee0ad81570361 0x6dc0da815b02f5 0x55c12d87da82f7 0x1dc3f1417b82f6) (w 0x96e34c82750d2a 0x4c614381310fb1 0x1b5c098825b02f5 0x9d4357869504da))) (q (q (w 0x10b2098c2870d32 0x1e24085417b8f4e 0x9cc08480bd0172 0x1d0212dc13104e2) (w 0x9bc34b841b104a 0x4c6098827104b6 0x6be0ad8157035d 0x96e1a2834f0ddd)) (q (w 0x1adc07780eb0f39 0x4dc257880c84db 0x106e1dc8646850f 0x1fa2257c66509b9) (w 0x1c43f947418ed2 0x9d4105476980ee 0x9d435d47d98fd6 0xe9a3f1c00d0416)))))) (q (q (q (q (q (w 0x3143f98049035e 0x19f4086810b0186 0x13620d7c27504ee 0xafc08443a78956) (w 0x6bc03b87890186 0x6be13a82770cfa 0x6c215fc0770365 0x155a15fc2bf0b36)) (q (w 0xb7419045578b3e 0x1fa602481548b37 0x55c0da88470ed1 0x1de4098823d03aa) (w 0x8343a081af0d2e 0x1d060758208835f 0x1dc0358071001d 0x31403b810e8ed3))) (q (q (w 0xdfc41c84e08ef3 0x5f407987790242 0x9c43c4437f82fe 0x1de60d080770fce) (w 0x43408580c50fe9 0x4823bcc7410ef2 0x1fae0be874100ee 0x1fac08680c50241)) (q (w 0x1fae0d7817d0e82 0x83411e81d5057d 0x93a098c1310fd6 0x1de2106c20d040a) (w 0x1f2a098c1af0262 0x1a823f5c80704f2 0x1bc23f9c68904f2 0x13ac31947f5847e)))) (q (q (q (w 0x31439d48078c6a 0x1141064839835e 0x20e43f580ef0216 0x8360d787410262) (w 0x1a543f580450b75 0x424085801d0e82 0x1dc2f747eb81c6 0x42a422c7eb1073)) (q (w 0x218e3f5855f01de 0x1c40d68123049d 0x16c412b87868247 0x1e1e3bc87ea8b63) (w 0x1dc09881230511 0x1fac3bc810b0fd6 0x4c60bf84928247 0x1dc08680230ec1))) (q (q (w 0x10b427c855e8ec3 0x6840bf8761024a 0x13e441c85a489f3 0x48c07980ef0fd6) (w 0x2114081886289f3 0x16c440447618246 0x1684086805500fa 0x6e40ec81db001e)) (q (w 0x13e43c387eb0342 0x3bc07988450f2e 0x47a27cc7610246 0x16c612982511076) (w 0x3bc3378289049a 0x48c3c3884509f2 0xb6a091c7410fd6 0xebc21f424d8012))))) (q (q (q (q (w 0xd841b382a085b7 0x7401181b486c3 0x19be1a1843489f3 0x1d860da80450311) (w 0x56c0ab812f1076 0x1e1e23684cc8ef3 0x6ca108c2110ccd 0x207c27347eb80aa)) (q (w 0x211616e83d89077 0x23721b4c3690541 0x1212431c525092e 0x14b4385486d82e2) (w 0x1d4429048718a46 0x7542514751888e 0x90434c81af0512 0x9dc13a867d04de))) (q (q (w 0xa5c14d836e835f 0x9de02281b084eb 0x6d203ac0750b4d 0x21d43c8427784ee) (w 0x78410545a7852a 0xd0c34e467d83ce 0x101c3bb48818d52 0xe561ca84408eef)) (q (w 0x222e05c80bd0f95 0xbea051c0a30969 0x149439342fb88b2 0x16262918588896b) (w 0x2342334c5250cd1 0x1f8c3ec4727817a 0x7b616381ec8fb3 0x19ba117c523045d)))) (q (q (q (w 0x14c43e442c78a62 0x1d600180748cdf 0x15aa186c3930619 0x4bc143456b8236) (w 0x936076824c850f 0x21a23a9c52b0ea5 0x14942c847c98a46 0xc0622783008b23)) (q (w 0x11c215cc4510571 0x464307426f84de 0x180e227860288e3 0x21f2300c5230c01) (w 0x10843ab460f8a5e 0xb1e21082c68eaf 0x156a0f1c52b03c5 0x14a4137455b8012))) (q (q (w 0x130e29284c284df 0x20d21ffc52b07fd 0x8c08647e38d76 0x21a602483d0906b) (w 0x18d243ec44708c9 0x210a446c6f3068a 0x116426c4893852a 0x224c23e489588ae)) (q (w 0x217e024885e9127 0x1c444dc0e10215 0xb6616c8728913b 0x1234245804d0309) (w 0x18ac1a386e68e53 0x228e035810c913f 0x12fa03dc07b0bcd 0x157a25fc48d061e))))))) (q (q (q (q (q (q (w 0x7543e6800b001a 0xae428a45e783a6 0xb7424447cd8a26 0x22c621d86ca915b) (w 0x2032198c39f0661 0x4ec19a480d912a 0x105440d48b5836a 0x1c5c2758718917f)) (q (w 0x1e6427587c09183 0x2304003800b001a 0x2c00681249187 0x1bc2463c455000e) (w 0x1c82464c633068e 0x204a465c72309d6 0x148c47948939126 0x10fc0ae80fe919b))) (q (q (w 0x7fc10b40ff8512 0x6bc091863e842f 0x234e32688be919f 0x234c46ac443002d) (w 0x5c32685d9002e 0x3c445083ec8bb3 0x193442680c50bbe 0x21341ef87b4909b)) (q (w 0x100c20082a10582 0x17643fb80170c9a 0x1fdc201881b11aa 0xf7e32680170bb2) (w 0x22d2200c0c50bbd 0x342bb45d980fa 0x1934003864d0016 0x2c00385a48bbf)))) (q (q (q (w 0x4823dac70f001a 0xa2426c00d000e 0xb7437a423b8476 0x9e434b46f58dce) (w 0x59c0d848a1835e 0x234e02d86f0916b 0x235e34b81710d4d 0x1e7246cc52d0a99)) (q (w 0x236e005800d000e 0x195a46ec52d0e95 0x1c0c46d4657835e 0x1f0600687c091b7) (w 0x14820d2c1a50ac1 0x172246fc1af0a4a 0x71414145c9835e 0x2ec060812091c3))) (q (q (w 0xb2c04480308183 0x16dc39586d28063 0x1dac0a386a68597 0x56c0f745b78352) (w 0x1cae24b886c83df 0x1aca447c229111d 0xde2473c1af0246 0xd1c338437980d6)) (q (w 0xfec2cf48eb8a4a 0xff41fd85a28b3f 0xbde17b849291df 0x167a44bc3b7112d) (w 0x1ac1f2459f87fa 0x23ce0b4854491e3 0x23d611582230a89 0x144247cc0e310ad))))) (q (q (q (q (w 0x1f92288c4cd09fa 0x1ac08547e581be 0x240607087b891f7 0xf4a109c2130ac1) (w 0x10441b043d388d6 0x21d4481c443087e 0x74434849058ee6 0x24261648408920f)) (q (w 0x1d0a485c01f02b1 0x13a4333490d835e 0x11041e28360921f 0xe9c3bc4911887e) (w 0x14ac47443a782c6 0x204418b82a08ef3 0x4fc2fe481189b6 0x244e0b4816f028a))) (q (q (w 0x1e8a48ac3b70861 0x11023d1c1af02e2 0xe4c408491786d6 0x24663d6843e9023) (w 0x124c43980490a19 0xd8e1b183689237 0xe9a1b4c1710489 0x22f425443a783ae)) (q (w 0x24760e2826e917b 0x21fa48fc4790541 0x16a43b5487f85ba 0x70c04d45a982e2) (w 0x24861fa85128137 0x96c31383430c61 0xfd41a286e484b7 0x23b2491c433086e)))) (q (q (q (w 0x8cc31e48ed87ea 0x8b432049258452 0x2c42649278452 0x24a63af84d0909b) (w 0x1f023e7c1470f9d 0x8a430f47c18e2e 0xa0e14182810386 0x24ae31a83f50c51)) (q (w 0x24b6229844f0a05 0x223a497c8950e25 0x1342498c52f038a 0x7fc2e449338602) (w 0x245619f8914926b 0xb561ec82d507ad 0x1682082c0e10209 0x360058007001a))) (q (q (w 0x19cc38886e10e99 0x13640cf881287af 0x36c06e854087b3 0x1c460f9821a8ce7) (w 0x21322c8c4970b21 0x57e0af81938326 0x1c6a3a6c14710f9 0x1afa409c6bf02e2)) (q (w 0x228411d461d8c3a 0x1164394484d8246 0x36389800c9143 0x186249bc3b90c89) (w 0x10d449b83450772 0xee432a49398866 0x24f61dc863e9277 0x10dc21983f51119)))))) (q (q (q (q (w 0x24e41fa893a911b 0xd0c39b488d911a 0x10942198435126e 0x191c1fa86548e6f) (w 0x1f02323c92b0226 0x12ac394493b84be 0x24fe1a1874a8e53 0x24ac37f841b1245)) (q (w 0x18ca20dc939111a 0x1c82446c6f1068a 0x2122491c7230f92 0x24e623688498e86) (w 0x97c4a0c2630f69 0x24ce49984ce9287 0x1d7e0e3875f0d21 0x24a23acc46d0eb1))) (q (q (w 0x125c3c3492988da 0x18c631a862f0c62 0x1c8438d88cb0d1d 0x12d61a784b49197) (w 0x171a4a2c4970c0d 0x21ac0c2494781c2 0x182e031860a90d7 0xc2469c8d30c65)) (q (w 0x68416540318036 0x100605f84008597 0x922123c1af048d 0x6bc1254249835e) (w 0x9160d782448497 0x166a3b5c1af0ed5 0x14cc483459b8846 0x3fe11b80fe920f)))) (q (q (q (w 0x1e1a44bc421112d 0x6bc2d447878a56 0x2076139881c8b53 0x1d6248ac52d1229) (w 0x46c29d47598a56 0x130e0d784c28a77 0x26a489c11d1225 0x9e43e7409b84e6)) (q (w 0x24c613c89308f9f 0x1d1245ec4511179 0x6bc2db4745835e 0x223e138888e8b6f) (w 0x23b208ec11d0bf9 0x6bc10945fd8a4e 0x23b629189328427 0x2132118c5330461))) (w 0x84d8a3e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1080962878159519856),(7,657604719695413264),(11,1835103),(20,95663820357678),(24,114910240563337),(26,123709823779017),(37,13893157003),(44,12322848423588720156679),(50,2596428233036211820100495746727968),(52,114363102011527),(58,114363102257291),(61,936862533691826311),(65,1026942225639629000),(76,990908476590063756),(77,96718788228417419124932625),(79,12550750362),(81,14832787611),(82,1053958323832209555),(83,139104395952333),(86,9335110972568891982024),(89,116558434312338),(91,1693417238075727897),(96,94018513068170),(127,1013428676367556761),(130,10067517579),(142,2028404386284037923462673126735878),(143,8412526042313250930856),(144,94018043199622),(145,1531967),(146,124804368777350),(147,14905419600110310195234),(148,92918531571846),(149,95117554827398),(150,99515601338502),(152,1058470170803527855),(157,15637995687),(161,196819158491177),(165,96768768688296),(167,1139536065151500488),(170,96218677174414),(172,15637733510),(175,1049464069583937707),(181,2170465435547780508135207559380998),(185,3416435),(186,117581687070618017579352148),(187,10994520702001000833034),(188,2150183021712667094620374800023562),(189,1058465773025312906),(194,837765199746654346),(195,1053937981860438154),(196,1053944578930204810),(197,1657395039200477232),(201,1026919682966642856),(205,9298244509318241714380),(210,38689094494803559316799526),(215,516155),(221,122105197422654854925770786),(223,102816485294234),(241,14020088509202183315548),(244,139104060408025),(246,9335137988668561154249),(247,8855301948225745174700),(248,8855306451275415355536),(258,12081062034),(260,1261715),(261,98967590600758),(262,1515583),(264,1139543212648267957),(265,576512433309696026),(267,93695994050526330485137430),(279,11806479192865823432736),(280,517282369375238866231122870084985850150946),(285,102266259095598),(287,1135020363647705166),(290,172627285393450),(291,172627285393434),(292,172627285327898),(293,1414162721943142426),(294,128657558978707),(300,13892763793),(301,1080977169931051089),(310,1008891537675518010),(311,4612109392530448449568),(314,1080981022584717456),(315,96768768655499),(318,1058466873409224843),(321,96719378807960052919820320),(323,132506923172013),(329,1466514),(340,30226244894692669781499910),(342,1085481323139809415),(348,309520375071023889232731373602),(350,10402971702),(351,101716638163114),(353,10133880856),(355,12987016787981905813536),(356,132506990485680),(357,1080969473349263407),(360,8597119583838369095820),(362,470969905499491962500187657180306317983750),(364,901257829322032526695904673803),(365,15101296729),(367,8634067138824709456076),(368,102815746965650),(370,12175256455500821782538),(371,94018647244934),(372,8412728729038447321295),(374,15839617226),(379,1058470171944239243),(381,1135037413930541228),(382,83019638186038),(384,309519165997612314212440637474),(385,1630361895557636173),(387,1085492868750647503),(388,1058448728715903115),(390,8412710712440176369806),(391,129207784546474),(404,132505044336841),(408,119310971953354),(420,125359426871496),(432,1026944424327389329),(433,1085492868750647441),(436,11585037197538547351599),(438,14765744338),(441,130306826453197),(444,132502896590993),(447,120409074032811),(458,1026944424864325839),(460,1103511116020621519),(461,15772237994),(465,12885680192),(467,9335137971074227364009),(468,1914089222441615402),(473,8892375592454631850127),(485,14351864145614343323654),(486,11437260579666835922966),(487,1612342548104814662),(488,96218677100678),(489,132502963200105),(491,594245071879327059109264850984),(492,1135039612953886896),(494,124524082079557739037982752),(495,121506236194840),(497,120960977551507),(498,1532046),(500,9335079442422691332250),(501,16980336842),(511,61147003104703472063191119724500549698),(512,10134568984),(516,1139536064883155144),(519,114363102445743),(524,139103523545288),(525,58491143521560541045309085747474317344),(531,129207314800775),(534,8670987648019868237962),(535,123709823770769),(548,106114684625049),(557,16443408564),(558,1085492869623152852),(568,247607957051772773401360482314),(573,16108036264),(574,15638003880),(576,279806791149299731282146803729),(592,106114214731921),(593,12953387062),(594,1085495067505197165),(595,132506453811420),(596,13429788193594314162220),(599,8892375604000980631728),(600,114363102011446),(601,113810997600406),(602,111225787599529899735777297),(605,9335151511563212128460),(606,869296444452053046),(607,9298240006267967209642),(609,309519165923712734181814820878),(612,896344759033901351275193958474),(624,14698045582),(626,1878064824006098994),(636,96768768532615),(640,94906986144187786790887450),(646,8412701699742960402574),(647,8633913992244431536262),(648,940945655755223049760129097776),(656,233105055793214),(667,1794190),(668,11437260579115939078166),(669,247605539200129040543652315146),(670,977373487780929670),(671,206715971575896),(672,14942159955973048975366),(673,15089733908562725388294),(674,15089887040847405711394),(675,82469412519982),(676,14832853087),(677,1026944424327389391),(678,38689205319407381120532512),(679,3547451),(680,138554573168849),(681,14020102025498824892461),(683,153824246902122092289668271055942659096593),(684,1612342547366469679),(685,102816082509963),(686,14647165183078376472610),(687,788210208669253766),(688,237503102304318),(689,11745312907),(690,38689906390261073732845630),(692,9298240006267967611082),(693,163425616307353245215308726278),(694,113813011087535),(697,166584602312766),(698,3547439),(699,684627416971264024),(700,13892788359),(701,125908712800351),(702,12953493680),(703,3547447),(704,3383611),(705,96718234961208694821560337),(708,208915598827612),(709,80273610948722),(711,3088705),(712,37783212016547851070570576),(714,3547457),(715,38689094494807957900247062),(716,13356005721448725102666),(717,12322906976431257542726),(718,14647165200672710262850),(719,122408351372412926619615298),(720,1080944184179867760),(721,15052993570294320398402),(722,1053922586415644778),(723,1085492869622997145),(724,3947868970543292301326),(725,1008926723457204320),(726,8560226104488653357120),(728,68915893003521161801621674),(729,3481935),(730,3514703),(731,11142887295272188502030),(732,61149254731977780111262996990020878416),(733,869297543829471378),(734,3514715),(735,1261583),(736,13577668425045861343312),(738,34155733495845923034759193),(739,13892796555),(740,576512433309761562),(741,34155770393837670014246929),(743,3449191),(744,8670987639222433071242),(745,14698373270),(746,3416427),(747,1693415588674338872),(748,1049453076279591087),(751,810742502202212376),(753,4612122917624927993888),(755,8412584591307564245134),(756,38689906381259372707381328),(757,3481969),(758,3481963),(759,1163399),(760,111225898279992692725645329),(761,13892763783),(762,114363102478407),(764,129207784136843),(765,12765709902292852490266),(766,4612208489316785807422),(768,563013732344250430),(769,31737402160198258094604322),(771,38690238436163497690366014),(772,1855553423610380396),(773,14698029195),(774,3383667),(775,7626978365443625596448678370082841),(776,230906032537662),(777,8633918497494601515146),(778,235304079048766),(779,1085496717980852429),(781,176480206962750),(782,8855274904080005603375),(792,911200040096166680830578917392),(796,8043708237934213775455),(803,76170370100764090078830625),(811,11437499272096421175334),(812,1135039063265132714),(814,11437733460926311882774),(816,1080926589241925649),(818,1085492869623087313),(819,1139544862318485724),(820,1711436585461702748),(822,8633913992245169840270),(823,111225787599529900205940815),(824,316950433158366405036788400176),(825,122407096840672632358789126),(826,9335137994165515296968),(828,1026944424931426511),(829,10335936647),(830,1085473625149415478),(837,138553095790682),(839,1666395641519890482),(840,111225898279992691517685777),(842,12886327359),(890,8265123242997524987979),(904,11437787504121773080598),(915,10268844167),(916,76473450479738993033724076),(917,109412398870107956040917039),(918,125359158403281),(919,14765162635),(920,207264921960486),(921,123151745146919),(922,4722789856972907085856),(923,7140002453969533068627279159722016),(924,3449209),(925,1532054),(926,125358889861273),(927,1085496717980573866),(928,1532051),(929,227057741840446),(930,4722789853673566847002),(931,4722888952109372784696),(932,13577366650333306880080),(933,38689205319405182097276960),(934,13208386729564038422575),(935,3481959),(936,38689869460741928660746278),(937,522479685490901054),(938,1657395039200706640),(939,12322934001327489499150),(940,1657386791789256721),(941,1026940026280878283),(942,13651108582383788974135),(943,316946806048807612779791245329),(944,70729023428980979902275750),(945,11142112673937257521194),(946,10134642830),(947,1026944424931451080),(948,96217066496016),(949,11142315338119512449038),(950,111225898279984445247660080),(951,8356632560473286184472718092927008),(952,1396151622304153638),(953,15101173905),(954,1139543212648366288),(955,125359426855066),(956,206715971575864),(957,123709018415257),(958,132506252411087),(959,1261721),(960,1253518),(961,13892968602),(962,123705326993544),(963,202317723697200),(964,657604169670508590),(965,110511187460232),(966,13577312604388730871887),(967,3514721),(968,132506252411081),(969,3449143),(970,3416379),(971,981864992377716826),(972,1134987379708313724),(973,864771402066083904),(974,1008886590141939808),(975,837749804301860922),(976,102264984354874),(977,4722848419710780194863),(978,1139536065151566031),(979,227),(980,15101296793),(981,1139536065151492249),(982,1139536065151606984),(983,797233348962942992),(984,1228827),(985,3481903),(986,1053941280395296874),(987,91277847263391892178780174),(988,10335953035),(989,864771402401169472),(990,7822338331537795268742),(991,119860592631862),(992,98967590600818),(993,1711498159119638644),(994,3383607),(995,16980418780),(996,4612203984067488104504),(997,80273610948662),(998,7707632599820793059938902298918946),(999,4722789851474409414670),(1000,9335079442422691348680),(1001,3416445),(1002,123158187999289),(1003,13893066891),(1004,837768498281513023),(1005,864790096045736000),(1006,113811266068650),(1007,14315123807345938333762),(1008,1135006073687965820),(1009,837768498281513018),(1010,1253523),(1011,864787345521631296),(1012,788215157075591307),(1013,96768768688143),(1014,1666400589322010674),(1015,1085497267870892232),(1016,1058448728581857446),(1017,123156980039743),(1018,138552290484302),(1019,981897978665754648),(1020,1062978718233223343),(1021,113811198787734),(1022,1794195),(1023,15033958529),(1024,68917073707744516361486534),(1025,1053947873639292992),(1026,196820165247014),(1027,138548129734672),(1028,927821796849270862),(1029,1053965465825337440),(1030,132506990280872),(1031,16107962497),(1032,8892357585753643548848),(1033,8855491099955487432747),(1034,15101264077),(1035,1062978719844114637),(1036,37783101309055212905431096),(1037,125359426838732),(1038,96718788228417968880746513),(1039,3449203),(1040,76171219020309195453202601),(1041,11745280135),(1042,11745304711),(1043,8634058125027579117706),(1044,115462009700441),(1045,8633913992245169733770),(1046,8707908161061572706400),(1047,14698094739),(1048,1058466322848465038),(1049,12886417581),(1050,11208343687),(1051,8634062630277010899082),(1052,1433735),(1053,1896078671618916402),(1054,986402131404865678),(1055,10336018574),(1056,1794201),(1057,1135037413930401964),(1058,104576031423286146071388186),(1059,147),(1060,4722834908913844338744),(1061,125359426765004),(1062,1425471),(1063,3121529),(1064,38690238436163498361454648),(1065,10335928343),(1066,1008889339457912928),(1067,13892796561),(1068,10403078286),(1069,15101296841),(1070,15101264085),(1071,792729752087707787),(1072,1058466322915647686),(1073,37783101309060161110409278),(1074,14698537105),(1075,123709823754385),(1076,788215156471586950),(1077,102266259734699),(1078,13355929156955920621615),(1079,76472970792326687863947406),(1080,16913268865),(1081,129207784038539),(1082,1026944424662892697),(1083,1139543212648317098),(1084,96216797241383),(1085,1058448728581857422),(1086,1612351895698735142),(1087,109411771653779054783848495),(1088,1080977166776803382),(1089,11745468558),(1090,96218677321870),(1091,76171219020335037466517712),(1092,71032804635589902595661994),(1093,84122774093878),(1094,927820695726727249),(1095,4722789856972437323808),(1096,114363102445713),(1097,76171219033846932370194600),(1098,16175112368),(1099,12987084341975443906592),(1100,228707009282110),(1101,1163403),(1102,1433739),(1103,8265069165717538734161),(1104,8671001163215454716076),(1105,11745280145),(1106,12952477745),(1107,128106058088617),(1108,132505111371945),(1109,196820165476422),(1110,13355924648408021327914),(1111,8707921672962785788108),(1112,8117540284313809715264),(1113,15101239504),(1114,96768768655403),(1115,1228939),(1116,120960976576539),(1117,990912328639324365),(1118,307042983687456028022492430370),(1119,125359426871513),(1120,16913309813),(1121,1135006073687965813),(1122,4722789856972907151392),(1123,124806650757288),(1124,927820695726858321),(1125,13651725653608265285682),(1126,563013181648896062),(1127,10201063448),(1128,10067517575),(1129,927820695726317583),(1130,14497218655),(1131,1053944571010342955),(1132,3579091739247529934880),(1133,1008905284121591904),(1134,3579091737048506679328),(1135,1909594969065898043),(1136,96718788444595699803611168),(1137,8892357585753039544520),(1138,1085495067505336465),(1139,13825065023),(1140,1693423836421038136),(1141,309519165923775795572653817873),(1142,7464236253308889878523228207841314),(1143,123315045737123898500644930),(1144,12550791313),(1145,1012665177457881444316610887714),(1146,15089887043596923011106),(1147,1062978719307120844),(1148,13893066897),(1149,11745312913),(1150,132505110683753),(1151,132504104665233),(1152,1187979),(1153,125359426830481),(1154,125359426314385),(1155,13577312602188029632529),(1156,76473450484243694521901232),(1157,15637733519),(1158,227057741840443),(1159,1139543212648267893),(1160,1026944424863801489),(1161,247607957310063223079140941863),(1162,12986944728738600443977),(1163,132506252443793),(1164,1139536065151566024),(1165,71032804635591001771688075),(1166,37783101250491923128770592),(1167,8892380107599735521449),(1168,14020102025498824810587),(1169,76171181577331859809353784),(1170,10201079865),(1171,105563317280823),(1172,4722875441309953802288),(1173,9298140877039728304144),(1174,206716776783960),(1175,15369371760),(1176,4169387534761150767136),(1178,4722884448507799199770),(1179,927825092632322126),(1180,4722875441310490673208),(1181,106114416181362),(1182,837753100084912186),(1183,316946805790553200696800821280),(1184,1053948427757748330),(1185,128655813836906),(1186,316950433269073898224575283262),(1187,1695883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521673,get4 s2521673 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521673 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85a2d3c2990b4d 0x14b444b4217835e 0x10862108914912f 0x211248ac5271241) (w 0x6bc1b448458846 0x26e297809a86d3 0x19c2447c52f111d 0x225440846718a4a)) (q (w 0x107e20f85fc9023 0xc8a16ac42305a9 0x16fc3b545fd868a 0x125c38245bf81b2) (w 0x204c0e3862e9243 0x24043ce481382e2 0x252643a84429267 0x252e21f83c508b9))) (q (q (w 0x1e1a4a6c0550219 0xd1c261494f892e 0x254620284408987 0x248a449c8931019) (w 0x6415449239272 0x230c474401988ca 0x71c26142a9801a 0x1d863b081b08987)) (q (w 0x18c24a9c1d50511 0x12fa2f8c46d0be2 0x44c31146318242 0x1f9c08b876892ab) (w 0x1abc08a863e8ed3 0x25664aa864092af 0x17424adc0a90199 0x60417b495d85e2)))) (q (q (q (w 0x34429e80cc85ef 0x9cc30d881c8a7b 0x19d633a82a08c37 0x2076394819510ed) (w 0x257e14d83530ce9 0x186228bc5171211 0x22b2484c117022a 0x108c3774961888e)) (q (w 0x108c31449638df6 0x1fd4211868a92cb 0x115409b88a08d17 0x228603e855e8feb) (w 0x10ee00b87ad0875 0x1c6446084970bd1 0x17a6236851b0e1e 0x19d61dd83bf0ce9))) (q (q (w 0x116426b496786b2 0x259c21d445788ae 0x10ee00b835908ae 0x259e35984230d69) (w 0x25a637f84230de5 0x1a1634284230d0d 0x7a2343c9650c4d 0x10fc4b2c81b0626)) (q (w 0x22ee45d82de92d7 0x206c0f4839d06e5 0x17a62f4871283d3 0xbae19882eb1035) (w 0x1e92198c441002d 0x213c0f1496d9036 0x1c6438b870f0552 0x4e409981370e26))))) (q (q (q (q (w 0x1c3c23685908553 0x164638987191182 0x214238cc3bf0885 0x16c261484f8a36) (w 0x214606288d08987 0x1be2460c0df0131 0x22fa37cc6ed0846 0x5c19885490af6)) (q (w 0x23461bf824e8663 0x228a198c33111a9 0x28c084496f817e 0x22cc1cf880092e3) (w 0xe7e19880170886 0xf7c11684570551 0x110c22083c107de 0x5c28d839f0d4a))) (q (q (w 0x1fec075850e8553 0x1d415883a10abe 0x5a03ac07d081e 0x1422075c2a9029e) (w 0x1a3411681470e62 0xebc1e0807507be 0x111c23684430882 0x1c3c38b843b0e26)) (q (w 0x146c15480eb0d4a 0xeb203ac331002e 0x53e15880eb818a 0xaa600b82eb0661) (w 0x1b419a83a104b1 0x103c1d0810c873f 0x160c1d181f100fa 0x17fc2ca839f0c5a)))) (q (q (q (w 0x3411e822d0bae 0x4dc35284570c9a 0xf0415481390266 0x1d400b88d5075e) (w 0x4ac31840758662 0x18e415780ea8553 0x5c1df82970702 0x1bc421186fc81d7)) (q (w 0xaa609282a8855f 0x5a13ec0f104f9 0x3a03ac0750e32 0x241c35443318222) (w 0xc21cfc69d0c3e 0x1e043c280d102c2 0x1d400b8439017e 0x43401083ac82c3))) (q (q (w 0x15ec1a443a1818a 0x25c41d643a3802e 0xf7e03a80170872 0x108e03887e90ac5) (w 0x2fc34284810fed 0x2d406180eb0846 0xb044b1868707be 0x1be41d1836506ce)) (q (w 0x3ae03a80170f7e 0x20621d1c13d0cad 0x129c21f8963075e 0x1d419c8017045a) (w 0x108e4b487bf0af6 0x18e221dc7a9002d 0xeb2240c0c3018a 0x25ac211458386fa)))))) (q (q (q (q (q (w 0x1d400b843b0fee 0x3ae075857b0df2 0xce41d785e91035 0x1d400b835906a2) (w 0x175e21f80168847 0x206c2f4c349087d 0x1d400b835506a2 0x108c21f83ef0b22)) (q (w 0x5c07583590672 0x105c21f459180ea 0x206a37cc0170c63 0xd4437c84390f8e) (w 0x164400b86f980ea 0xce42e540eb81d6 0xe7445d459180ea 0x1d400b8549087e))) (q (q (w 0xba400b454981d6 0x108c2eb42e980ea 0x25b4075854905d2 0x1d400b854906a2) (w 0x3cc062850e85d3 0x1a3403e810b021a 0x18b43e084470b22 0x4dc352870f0e26)) (q (w 0xd6c17481390266 0x1d400b854906b2 0x154447b40eb81d6 0x3ac2bd834906ca) (w 0x101c03a8311002e 0x36428042e9802e 0x2d422281091112 0x153c306821709c6)))) (q (q (q (w 0x141c2ff85f70afe 0x7fc2eb83af0776 0x146c11682af0d16 0xba40758075002e) (w 0x259c3df857b0fee 0x175c1ce836c855f 0x42a157c2e9055e 0xdb62fc82e990e6)) (q (w 0x19941c683a10c72 0x1254427846d12c6 0xc443a087a7115e 0x1d400b83ef0872) (w 0x1efc116857b01d6 0x69c240894c873b 0x59c0c18575038e 0x17fc4b186870d0a))) (q (q (w 0xd8418987f90922 0x206c3ad85070cca 0x147c28d83af0776 0x15ec0758075002e) (w 0x1a2c1ce85d70d16 0x25a43fb87bf045a 0x60c090439d855e 0x30c0758293049e)) (q (w 0x3cc084810b003a 0xaa20c1c2af073a 0xcac17a810d0186 0x152c1c68569029e) (w 0x5c1ac80eb087e 0x1d41a8881b00ea 0x3143de414f802e 0x122c25982f50186))))) (q (q (q (q (w 0x4dc14f8459097e 0xd4407587a7029e 0x5c0c1835506b2 0x3142f9414f80ea) (w 0xabe21d814e8307 0x2fc08480f902c1 0x22ba0a7c14f055e 0x25ac03a41618956)) (q (w 0x1202157c14f002e 0x1e9c16083df06da 0x1d400b82af0f5a 0x1d62bd80eb029e) (w 0x53c20287c7055d 0x53a03ac075002e 0x5e00b80750df2 0x249c34c40758e86))) (q (q (w 0x14ac291872281d7 0x1b1c08b8626829f 0x45c36442af8dce 0x45c317432b8c52) (w 0xe760d78280871b 0x10721d0c7910691 0x1c121efc295052e 0x444315438d871a)) (q (w 0x6aa211c9090c92 0x10ee00b81470ae6 0x1362222c31111c5 0x7ac2be4481914e) (w 0x12fe0ca886a8967 0x1bea280c9210e0d 0x254a283c6e50686 0xd9c221451b846e)))) (q (q (q (w 0x14ac29786d28a3f 0x3ac2cb86988a93 0x18c0464573802e 0xb2625582c88af7) (w 0x164621189590d95 0x1c122e5c52b0e35 0x90411d81710a5a 0x14bc36b423b802e)) (q (w 0x9cc47045d78a46 0x17fe0a3861e8bf3 0x1c6a306c0e30efd 0xc9c19282dd0686) (w 0x14043854639802e 0x1e2c07c877e8a03 0x10de00b84368d0b 0xf52219c0170865))) (q (q (w 0x5c21a43d5802e 0x10c600b8430886b 0x1dba1edc01707b5 0x5c1914687802e) (w 0xc9600b83248647 0xc9a190c0170641 0x5c3e44327802e 0x171600b85c48d17)) (q (w 0x1d1a2cbc0170b2d 0x5c300468d802e 0x158600b85608c03 0x2262308c0170c21) (w 0x5c30a46f9802e 0x148600b85208c2b 0x16238cc0170e89 0x5c4864059802e))))))) (q (q (q (q (q (q (w 0xa600b80288e63 0x1d2a137c01704dd 0x5c4314743802e 0x1d1e00b87508e8b) (w 0x15322b2c0170ac9 0x5c3a9454d802e 0x181e00b86068e97 0x17223a8c0171199)) (q (w 0x5c44745c9802e 0x1dbe00b88ea8ea7 0x23623c2c01711b9 0x5c46f478b802e) (w 0x1e8e00b87a28f7f 0x2472338c0170ce1 0x5c39a47c9802e 0x69600b81a48e6b))) (q (q (w 0x84a3e7c0170f9d 0x5c39b4213802e 0x1fa600b89308e6f 0x248a3fbc0171269) (w 0x5c49c47f9802e 0x206600b89449003 0x17f23afc0170ebd 0x5c20d45fd802e)) (q (w 0x212600b88488837 0x24fa30dc0170c35 0x5c032484f802e 0x218e00b892880cb) (w 0x137a00bc0171189 0x56e097815b05f6 0xbee0d8890b0365 0x21ae06280c30b15)))) (q (q (q (w 0x110a439c89b021a 0x223e25388899022 0x1c9c08480df0b15 0x18c2c54899820a) (w 0x226431948a780ce 0x2fc08a8653022e 0x10c2459c1150ca6 0x194a218c6150f1e)) (q (w 0x24043198113017e 0x2f405c858a9177 0x18cc4538872918b 0x22ec46286530226) (w 0x79449d48bb8186 0x8d43e041df83be 0x1cb406b41e5846e 0x22ec08440d78202))) (q (q (w 0x149c1fa8430919b 0x99c06a8725075e 0x79613181e481ab 0x6c0d7888d01aa) (w 0x162c36086fd00f2 0x37c07180e51132 0x1b54466810d0086 0x43206ac8bb1166)) (q (w 0x18cc08480df114e 0x22ec06a86530226 0x1dcc40d890281ab 0x1c243b9c7170863) (w 0x22fc220489981aa 0x229e06a87090e2e 0x1dc18a88c10b15 0x21cc40d83bb00e2))))) (q (q (q (q (w 0x229c39680d50e12 0x1f3c35548a78e2e 0x71c43980550a56 0x226431988a70d26) (w 0x22ce38b84a6914f 0x35438488a70e42 0x3543848717117e 0x1a442308324914f)) (q (w 0x18cc0e388d30352 0x11b434848bb8de2 0x230620b87250a4a 0x181446081cf0f99) (w 0x19dc37180750bca 0xd2415a83ef0c66 0x105c39285250e2e 0x1f3637880d50e12))) (q (q (w 0x23060d781230d81 0xe841aa87210f9a 0x229c21f84430692 0x35438487171132) (w 0x15d448981a88f9b 0x22662b085c90426 0x229e371871511a6 0x1c5c466c3490881)) (q (w 0x35438485a711ab 0xf142f448d98f9a 0x1c5c2d388d90cca 0x23663e680d50e12) (w 0x3e621f80f9019d 0x3bc18448dd8782 0x1f341e080fe8613 0x34246fc0d50e12)))) (q (q (q (w 0x1f0410788e18782 0x1c24144819911be 0x1f340f287cd01aa 0x15d42f288ba91bf) (w 0x18542b080750b6a 0x23ae0f287cc9177 0xc5406b80d9114d 0x1054355844106a2)) (q (w 0x149443a80c90d26 0x6bc07f81d502ba 0x99c36087c10e4a 0x664482825504be) (w 0x237c47582890372 0x1f3406a87090e2e 0x1242064c8d90e42 0x105c38440d78626))) (q (q (w 0x181411840ff81aa 0x6bc2b080750b2a 0x7cc18442318a52 0x8a433885970e3a) (w 0x2d446286ab1182 0x8c436080e30212 0xfbc33b86e30e2a 0x3fc15a87250a52)) (q (w 0xd242d3872103a2 0x1b5406a87090e2e 0xd243bd83390192 0x18cc06a87090e2e) (w 0x1c2438b890481ff 0x3fe07f823181aa 0x1b5415ac2290d55 0x1f363e986f88ef7)))))) (q (q (q (q (q (w 0x1c8242fc00910bd 0xd7c1a8852f1176 0x110421f833910ea 0x3fc06a87090e2e) (w 0x1a4c07186c1035e 0x37c070858b104a 0x32436a82310efe 0x1b04478869281ff)) (q (w 0x162a118c1af04e6 0x228c47d809d09f2 0x3fc32981110c66 0xd4606486d50372) (w 0xdac48b88110741 0xd4434981c50e42 0x35438487170372 0x3fc32981110c66))) (q (q (w 0x9fa1a8c0c90daa 0x8c403a835f8b1a 0x3fc32981110c66 0x8cc06486d50a52) (w 0x32436a80ff0ca6 0x1d4119835e914f 0x105c48b87210a66 0x1c2411888a70e4a)) (q (w 0x194c088863301aa 0xd4406486d501fe 0x8c4027857a8463 0x240c1a48439059e) (w 0x3fc32981110c66 0x35438480c90daa 0x38408042cf8e2e 0xe5c1188351809e)))) (q (q (q (w 0x240c167844106c2 0x3fc32981110c66 0x35438480c90daa 0x51408e40c98e2e) (w 0x3fe0b8871881ab 0x1b5a118c2b30759 0x221400542b389d6 0xeb2005c17d1106)) (q (w 0x48c35742cf8146 0x30c3cd435f835e 0x6740484397818a 0x14bc3ed40918332) (w 0x63e0c782488af7 0x1ffa075c92501d5 0x4dc2bd42499036 0x29a2bdc1390266))) (q (q (w 0x15ec12488838826 0x1102124c7ff0bae 0x9242a4488586c2 0x1e463c889188493) (w 0x9242a487ff0af6 0x1d41ee42498bae 0x16dc3e7869687bb 0x122c18588ae8a93)) (q (w 0x138c40f86108917 0x16de2f585208af7 0x14841ee85eb0ed9 0x139627286f88baf) (w 0x5fc0ed85b10511 0xfb617883ec8b63 0x2621d4c3a90a41 0xd244a5427584ea))))) (q (q (q (q (w 0x2a4080476d8b4e 0x229e2f685208fff 0x125c29280750c11 0x22ee1a784348c13) (w 0x1eb41e3c3c70a3d 0xd0c21b48d99222 0x12d60e884b491bf 0xea2475c5b50c29)) (q (w 0xe7c34c43a985ba 0x14563e68514873f 0x1f360d781230d2d 0x6a40d588130c39) (w 0x12460b384909027 0x183e2c685f70c1d 0xcf61a0833d0b45 0x206a1a0c0c50ff5))) (q (q (w 0x12423c8c7911106 0x8243e5449185a6 0x42406187888413 0x20e40d082bd0216) (w 0x181e27586068f13 0x1222441c3650ecd 0x8a435748a7914e 0x240e2ba856091e3)) (q (w 0x21c2149c2930611 0x20b2184c24904ca 0x1d34235846d033e 0x1fcc290874f0d42) (w 0x1c140cc83090d12 0x6540cc812f0296 0x12e4406414b8e12 0x7fc38c412f825e)))) (q (q (q (w 0x10241cc86668613 0x246a183c357060e 0x29441b435785e2 0x21da052c00901ea) (w 0x105c22040f58f4e 0x102611386aa8733 0x204225cc3430b89 0x111c2bd45c58e5a)) (q (w 0x35e18580d68af7 0x1c1a344c27306bd 0x123212dc25b113e 0x17c4465471982fe) (w 0x148430885eb103e 0x8ec29686b68be3 0x7660ec82888477 0x27401288690abd))) (q (q (w 0x15b403e8783021a 0x1e7c01185f28fe7 0x1aec12f85e69023 0x6bc138835f00fa) (w 0x1f442c8782905b 0x6d40d78810906f 0x1f441681b3009a 0x239c3f98123106e)) (q (w 0x6bc091867e8fe7 0x19fe3e687f304f2 0x1fce19b830b0669 0x1f82006c52b0019) (w 0x148c39248118a46 0x11040f687ac905b 0xd6422b87a512a2 0x946128881083db)))))))) (q (q (q (q (q (q (q (w 0x1b523d2c35908ad 0x15ee12486d10af6 0x12ba42cc0f311a1 0x102c05344af923e) (w 0x7a60f4843e814f 0x17e21cec5290739 0x9e43b1440b8a66 0x17e629888ba8a67)) (q (w 0x17123b1c53111bd 0x95c12845c5912a 0x221e22b888684a3 0x111222bc4570fdd) (w 0x58c0ad4445852a 0x46e08d817882b7 0x20620bcc1af0a29 0x14ac43145158a4a))) (q (q (w 0x8c605f82308a4b 0xa4a139c2730505 0xd7c2bd42838012 0x19629a80648527) (w 0x1fe229ac2490ae5 0x14bc00b4573829e 0x15ee29685f08a5f 0x2002128c2510491)) (q (w 0x9e421d45f18a56 0x111614e84448877 0x5e2303c5230c0d 0x14c442741798a52) (w 0x2e038800a8a53 0x14d221cc43912c9 0x8d4003453186be 0x3940844007846e)))) (q (q (q (w 0x14c39e80ce846b 0x65e0cb880c8a6b 0x1b0a37fc5230dfd 0x14ac35f47f98a46) (w 0x20364ab86b69003 0x122c26d815f09ad 0x1a320afc30f095a 0x23c434b448b845a)) (q (w 0x1aa411486d29033 0x57e0af8160909f 0x1cde39b878f0c29 0x227a431c2290739) (w 0x256a3abc3230eae 0xfd4379489f8176 0x12e611684b89177 0x115a45dc8bb0dc9))) (q (q (w 0x2d41e648d1806a 0xd7c087869901d6 0x94418882a879b 0xd0407985f30046) (w 0x13843cd402380fa 0x3c4011c07d0046 0x8c179850c81e7 0x8e03e86cf01e6)) (q (w 0x20dc02580c50f35 0x1e6a025c07d021a 0x20dc025802510d2 0x9603e810d0216) (w 0xfbc1fa86670dad 0x1b4c1a186c68097 0xd061a186be81e7 0x10cc21b833f11dd))))) (q (q (q (q (w 0xec0c6811a867f 0x1d4208dc247048a 0xebc318418d87de 0x13860018826886f) (w 0x1d22286c2dd0645 0x5c41094749892e 0xa5c22d84ba90d3 0x17b4241445b852a)) (q (w 0x1b2436882dd0a42 0x6423148df8492 0x5bc02e843a8033 0x239e22386bc80bb) (w 0x1382477c4470d4d 0x1f40db83d1004e 0x6de0b88532804f 0x13861af82490ac1))) (q (q (w 0x16f41b8804b07a9 0xb4c30a83ad071e 0xcdc364873d0542 0x92415688310fe6) (w 0x1e415886cf06be 0x12b41a987ee8097 0x58c06942ad852a 0x6b426e847d02ca)) (q (w 0xeb4196843b0052 0x4841be80ab0d32 0x59c02280c10096 0xa8402a835f0492) (w 0x1e6a055c6cf055a 0xe6c023832f0b06 0x1b3c15682a10096 0x12e05f86c70156)))) (q (q (q (w 0xde441280b905cd 0x582055c8a311f6 0x1d9a069c4ab102e 0xb820b0c4a70b4e) (w 0x1b2435780a501d2 0x124c36882dd02e2 0x10ec0b387a705a6 0x29636381a10492)) (q (w 0x3a6235846d0b59 0x1b3c079884b0d95 0x10a445841658672 0x13ac1f78503075e) (w 0x59443b86d70c0e 0x1b44246830f092a 0xc8c19c80e90e9a 0x6e436a87a7014a))) (q (q (w 0x1b1c21d87cf02ce 0x17dc290874f0b66 0x296124835f00ea 0x3a608480df0f35) (w 0x86c0b2c0b50219 0x38c1e642ad83fe 0xab435782b18f02 0x51c36a80a500aa)) (q (w 0x9242b0857f0d32 0x15fc15840a586be 0x1d043dd42b189c2 0xab2158c31b0562) (w 0x13f43a642ad80da 0xb9e36a86d10526 0xeb4155804b0219 0x1fb43be83710d96)))))) (q (q (q (q (q (w 0x207430b86d70e7a 0xc6c0d087a70d9e 0x2d407586f902e6 0x15fc32b82e70436) (w 0x14843a781470ac2 0x1abc0ff835f0492 0x1a6436a80a50562 0xaae02a87808097)) (q (w 0xab402582cb0f9e 0x15842bf865701d6 0x51c05282b10d5e 0x1b5434c835f0492) (w 0x172448982128097 0xab6070877e814b 0x1d0a004c0090165 0x14da059c3450226))) (q (q (w 0x33a158c0e50cf6 0x202c26442e78716 0x1df2187c7070e0a 0xb3623d847d059a) (w 0xcb6392894f0e39 0xfb2173c39105cd 0x5e204ec0a1013a 0x286137854d098e)) (q (w 0x1e12197c1c507b9 0x71413d86890bae 0x2c0be81be86a7 0x1004089800e8017) (w 0x1e7a0bec0c3018a 0x6fe085856300ee 0xde61af82710f11 0x1a521c5c33911f9)))) (q (q (q (w 0xf36144837986f2 0x7540e9825f0fc5 0x6bc4268379079a 0xf360ed828886f3) (w 0x836091820d06f1 0x15f41298163023d 0x47e1ec88950512 0x212a0cbc19705f5)) (q (w 0xb821bcc4a71106 0x16dc47643d5808a 0x234c48181a687db 0x133c0ef88c88853) (w 0xc6c29085eb0372 0xa20efc8c1092e 0x21fc0ab847b8362 0x95413186c10f82))) (q (q (w 0x59c0ef857d0512 0x14842f684970752 0x20b439287211182 0x19c423a855683bf) (w 0xce41d7850909ee 0x10bc220843f0c66 0xfbc1fc83f7029a 0x98c33486090f82)) (q (w 0x19dc2be8289043a 0x1be43e987150dc6 0x20b446086110e72 0x6e419643a98e4a) (w 0x11fc0ef86f10752 0x20b446085210bd6 0x11b43a241df8e42 0x101c220832d8672))))) (q (q (q (q (w 0x1c8446081df0dfa 0x10c431941df8e4a 0xc6c3b988c88753 0x2404423858a87ef) (w 0x5fc32c43f990a2 0x1dc038858a885f 0xdfe1bf82e088fb 0x194a249c8c10ac1)) (q (w 0x99c41644c98772 0x13f6295872089c3 0x124c2ba81b70d55 0x51402b81aa8a13) (w 0x1e8c43480dd023a 0x1b8c28481c1037a 0x5c435588c10e2a 0x245a02bc4930aea))) (q (q (w 0x77c3e0836b02b6 0x15f4144826704c6 0x15e02b863308fe 0x6da0adc0d90215) (w 0x1bf435580570372 0x15e24985750d82 0xa2410e80a50431 0x15842bf88990372)) (q (w 0x10ec0b3842c83bf 0x3842c585f30f4e 0x77c05a810901be 0x230435587150dc6) (w 0x37c02a887281bf 0x15e36080570e3a 0x165c3398221024d 0x5a41218145027e)))) (q (q (q (w 0x15842ba81a70352 0x165c06a821881bf 0x7040de8289043a 0x2fc32980df0372) (w 0x56c0848055016a 0x15fc02b80d901ba 0x1c5437186770ac2 0x18cc37e86ab1182)) (q (w 0x1a4c12a86c109c2 0x794144405787f2 0x37e3f2858a81ab 0x1bc43c0857900e6) (w 0x5161338724827f 0x32446083b90bc6 0x1c2437e813f0ca6 0xfd40a2413f80ae))) (q (q (w 0xc6c1fc888d0a9a 0x1c2409f80c91182 0x15e37e84e100ae 0x3243a184c91082) (w 0x137a09fc8c10a5a 0x5160cf819d05a2 0x7ac144816311c9 0xac417858a82b7)) (q (w 0x56c3e08091028a 0x1c8430581eb0afa 0x4fc19c8343111a 0xc8a048c31b00ae) (w 0x16cc38e84290922 0x1efc2618551038e 0x110c31988d31192 0x21d41e38725105a))))))) (q (q (q (q (q (q (w 0x1ea42018767080a 0x584390831b1182 0x7a209fc6c10e2e 0xea20a2c717080a) (w 0x13dc27a83ed038e 0x10fc19c83af0916 0x1c9437186770882 0x230438b8145105a)) (q (w 0x1c2409f86530d56 0x1a4c12a80570122 0x24438484070e42 0x100c1bc413f80ae) (w 0x4fc2538717028b 0x1c5c02b80910e12 0x4fe1ab895c8123 0x1bc412a87170f4e))) (q (q (w 0x14220adc0570122 0x1c7436081c70a56 0x67602a853682c3 0x1aac384852d0876) (w 0x6f6360871d02e2 0x171441681b90a11 0xd6422181ed0882 0x1b040b08721037a)) (q (w 0x954349815b0e3a 0x56e04886f100ae 0x244378886500ad 0x5a02bc15b0c66) (w 0x8cc08a82491182 0x24632980570daa 0x444124861b0d25 0x18cc02b86d50ca6)))) (q (q (q (w 0x15c36a86530812 0x92446083dc82b7 0x6f6197872082c3 0x32402b81610da9) (w 0x706444844082c3 0x2443848717111d 0x1c241b581610372 0x23040de815b0122)) (q (w 0x1b5406482490d26 0x1b54329840900ae 0x15c3bd409180ae 0x92406488c107ba) (w 0x1a4c0e180570daa 0x37a02bc0570daa 0x18cc04887271202 0x1d4c355405780ae))) (q (q (w 0x60400183d08123 0x1c5c00540df80e2 0x2e43580ef00ae 0x24205dc0bb0ca5) (w 0x11b43a440918372 0x1c743df85eb02b7 0xd0c1fb870882c3 0x1b0439286f102c2)) (q (w 0x6e43c341bd8016 0xb4c24381670366 0x1efc2f685eb0666 0x77e02b8725092e) (w 0x5820f2c07d00ad 0x6f40f281df0672 0x2c36087250e3a 0x194c29c86aa82c3))))) (q (q (q (q (w 0x6d40c0813d118a 0x6f605a88c10366 0xfec2a641df80ae 0xc041c1854b0e12) (w 0x19dc19c875509a2 0x7b646087170dc6 0xccc17a87650b15 0x179c10381ed00f6)) (q (w 0x77c0dc826f0daa 0x17ac064871703ca 0x15842bf87250f7e 0x584460800b0d82) (w 0xed4245407b80ae 0x77c3c0865283bf 0x11dc23a83010572 0xd1c3488207099e))) (q (q (w 0x1b8c33b87af0bce 0x230439280570e2e 0x2ea0efc6d50d56 0x4f42c58219045a) (w 0x13e40d981b50302 0x32413786ab03be 0x1c943df85eb016a 0x2c36085610afe)) (q (w 0x6f2005c0571182 0x15842bf800b0372 0x11f2005c0571182 0x1ec378800b0186) (w 0x199a005c05702c2 0xc34221407b8a2e 0x5861aa884a8177 0x1b543d781db0cc1)))) (q (q (q (w 0x134413418180ae 0x8a4140404d866e 0x230403a858d0192 0x6cc06a86d48367) (w 0x1d0c1dc86530d56 0x35629680c91182 0x1c82048c0c90122 0x24436a81db0316)) (q (w 0x230403a85e500ae 0x24606a81b90a5a 0x5a06ac2a31009 0x230429680c9056a) (w 0x15f40cf87c0802f 0x1bc41a1872109b6 0xce400b81810daa 0x58c47f41b38122))) (q (q (w 0xd0c39084dd0366 0x60419c86f1111a 0x58e04880170daa 0x4ec26e88050e41) (w 0x6d419a813d0546 0x18442e7805700de 0x60419c88c10a5a 0x1be0b18091002e)) (q (w 0xd3c39085d909b9 0x6040b1806f0c66 0x15c0488339002e 0x7c0ac83b2802f) (w 0x7e3f8887b0262 0xe82037c349094d 0x1c5c1a440918b8a 0x1d4a098c0170e12)))))) (q (q (q (q (q (w 0x984392413b8192 0x74c39087c10ce2 0x4ec36a81db03aa 0x1c7402b88c10372) (w 0x17c439041598672 0x1f0421f83a7075e 0x1c5c13287ad04ae 0xa2410e857d1182)) (q (w 0x58e02b80170e12 0x21242b9846b07b1 0xa2410e88c1075e 0x1c5c0b185e9105a) (w 0x5660ac80170e12 0x5c3848131087d 0x56e19c815a8263 0x1cb40ad84a70e41))) (q (q (w 0x5c38487170262 0x92403a85e50e3a 0x1c220adc8c102b2 0x21220b1c0171166) (w 0x23041e2846d01d6 0xebc12480170e12 0x18cc0e8813a8303 0x58c390818106c2)) (q (w 0x56c39287ad087e 0x1b5400b87090e2e 0x2354384413b82b2 0x1d4a09dc13b002e) (w 0x3241fc863303a2 0x199420b803482b3 0x4ec14b81590e42 0xd638b80170e12)))) (q (q (q (w 0x6e40adc1971125 0xd40cd84790ea6 0x1c5c0ac87210cca 0x5c38480c900ae) (w 0xd609d8297052a 0x76c0cd84af02b5 0x32614b82950cca 0x8b42f883af0885)) (q (w 0x1c8400b87091182 0x252432980570192 0x4ec14a80350daa 0xcb438b80170e12) (w 0x1c5c39280c90e42 0x1c7400b870900ae 0xd436a88c10276 0xd413386d48193))) (q (q (w 0xa5442540358192 0x32638b80170e12 0x5c384836509f9 0x2c1f081088277) (w 0x5c38484050ad2 0x16e20acc7210f4e 0x11b40ac80750bca 0xce414a87a71182)) (q (w 0x4ec1aa83650e42 0xd400b870910b6 0xebc09880358192 0x1ba064c8c10be2) (w 0x5c38480350e2e 0x238201ac0c90e42 0x984107852b0016 0x76c0e987c10e42))))) (q (q (q (q (w 0x1b5432982890a36 0x15c10e8229045a 0x2e01a80170e12 0x115a00bc4d305f5) (w 0x1aaa01ac295096e 0xdd4273400b8016 0x17741e5859d03f6 0x131425488bd0bb6)) (q (w 0xe400a819102a6 0x21f40d581a50576 0x14843a785610aea 0x229c18286f902e6) (w 0x19341754015888e 0x17d445540398c8a 0x19fc29585210e9e 0xeec32686450a96))) (q (q (w 0x1254275860080af 0x19344af84570caa 0x6e40d1847a80df 0x59c09e82b70316) (w 0x6445384651156 0x13b416985e50e9e 0x1d2c02b80750a42 0x1bc328852b08da)) (q (w 0xebc325800b088e 0x19fc40d82ff077e 0xeec32686450a96 0x19142a580390c9e) (w 0x1d2a01cc3bb0c9a 0x2b432a84eb041a 0xefc1d7864d0016 0x12b446840578776)))) (q (q (q (w 0x15c3288665088a 0x15e1dd864d1036 0x19543d684390881 0xebc467874b09d6) (w 0x2c328864d077e 0x180c1c2851280df 0x140c2a984e303f2 0x15942fb8605103e)) (q (w 0x148c27580750c22 0x2c22380350caa 0x6bc17f86430c6e 0x193c40d83af0c7e) (w 0xeec037866500ae 0x199433a40358c9a 0x15e32683bb00de 0x18f407582710d19))) (q (q (w 0x2b632a85230c82 0x76c31d805b0f9d 0x137a02dc63d0372 0x11ac30c805b0f86) (w 0x181410e850311fe 0x48c03a868d0bee 0x199401c83af015a 0xd432683bb00de)) (q (w 0xd602b86550a46 0xd401cc4eb0015 0x129a01ac0570caa 0x19341d040578742) (w 0x16e01a843f006a 0x1c42037c8eb0b35 0x6a42b8824f0f26 0x13ac3188654815b))))))))) (q (q (q (q (q (q (q (q (w 0xd4308873911d2 0x249c0058249119e 0x32602d86510c7a 0x1954098c7510015) (w 0x147c21f83ef0f5a 0x4ee46780350c9a 0x10bc31d81c70a49 0x13ac28a864f0f4e)) (q (w 0x16c32a86510016 0xce421f83ef119e 0xd409d86190886 0x217209dc0c904ae) (w 0x22d40144153806a 0x8f40e3824502ae 0xd84144857d0c32 0x153c0ff864d02a6))) (q (q (w 0x32431e88cf0ac2 0x1cc42f284d10372 0x11b409d863f0016 0x16c328852b0672) (w 0x15da02dc0350886 0x4ee4808851108e 0x108a004c00906a1 0x22e427241538276)) (q (w 0x86a0abc1ff0612 0x15840ff857f028e 0x2c2dd85270c7e 0x2d431d82670caa) (w 0x15dc02281090ac6 0xac43fe853701ca 0x1904467863d0c92 0x16c324415982a6)))) (q (q (q (w 0x1c14387879082b7 0x1c7a0b1c71b0a5a 0x58e0b181818a46 0x58e0b184c10b95) (w 0x20020c5c1a10475 0x58c0b886bb0f22 0x20420cbc24904ae 0x129a0cdc1390266)) (q (w 0x66c40d866511c6 0xefc1dd814f04a6 0x1bca0d1c1970492 0x94c12841b38a46) (w 0x79c24041bd8492 0x94c40a8843037a 0x68e0d181970492 0x6f610081f702d5))) (q (q (w 0x1fe40cb81a3029d 0x58e0b18171032e 0x62c124825710e1 0x148c356416382c6) (w 0x14cc45286568317 0x161c2c287b30f26 0x51c12481ff048a 0x1fe40b1818b0016)) (q (w 0xa244108250832f 0x65e124819704a6 0xd6416688870881 0x22b4223800a8347) (w 0x1bfc0a284a683a7 0x17540d181b303a6 0x6e40f385330ade 0x66c0c5816310e2))))) (q (q (q (q (w 0x604124819703c2 0x17b42238484828b 0x924133814482c7 0x6061338248828b) (w 0x92413282610019 0x5140c0814e801b 0xd6426a88f6828b 0x129c22283791096)) (q (w 0x15f409c8145029e 0x984124418b8492 0xdac0e0418b8316 0x231c12b8728832f) (w 0x9940a281a10492 0x360c58249001a 0x53c40881e1050d 0x514124818b001a))) (q (q (w 0x24604884a6801b 0x340a781e70266 0x1ea2006c1810492 0x4dc0cd418b882e) (w 0x68e0f384488337 0x68412482571039 0x34438880f028a 0x66c048400d8f4e)) (q (w 0x6040a781db10e2 0x92428e800d0052 0x2460788562801b 0xa9c2ce83cf00dd) (w 0x229c0bb856b0ace 0x3430885cf05ba 0x5160a9864080df 0x5440ff821f0235)))) (q (q (q (w 0x53e00682848237 0x10ca0a8c00d04fd 0x342824177801a 0x66e00684ca8303) (w 0x10d20d9c00d0999 0x3414041c1801a 0x77e00684d083a7 0x1d20f0c00d0b2d)) (q (w 0x342b04075801a 0x79e006861083cb 0x18520f6c00d0df1 0x3429041fb801a) (w 0x81e00687308403 0x1592107c00d0e8d 0x343484221801a 0x8ee00687a28467))) (q (q (w 0x692124c00d0e69 0x3449641a5801a 0x94600687ce849f 0x1fda109c00d0425) (w 0x343af4253801a 0xa06006841a84ff 0x10ea142c00d0c35 0x341ee4287801a)) (q (w 0xade0068548856b 0x9ca15dc00d0611 0x344534273801a 0xb460068736859b) (w 0x122a07fc00d01fd 0x3419f42eb801a 0x176006805c85eb 0x29217fc00d10d1)))))) (q (q (q (q (q (w 0x3419740a5801a 0x28600680a08603 0x2ca182c00d06a5 0x3400a40b3801a) (w 0xc260068510802b 0x1e7a006c00d02ad 0x10c0d585a502e2 0x55e084810d00aa)) (q (w 0xd7a0d5c11512a9 0x11642d8427184e2 0x95c3d38719085e 0xc340ed811e861b) (w 0x1bd4187411f84ae 0x143442c879684af 0x7841a385b503e6 0x169440485a103f6))) (q (q (w 0x10043e5822d001e 0x1f40918741016a 0x23ec084805500e2 0x47c18688390216) (w 0x111c166411f81c6 0xb7417081670016 0x20e4450880901c6 0x1e5a0f9c11f04e2)) (q (w 0x38c41c81f306fe 0x16940bf82e083e7 0x1d04071883903e6 0xc36113852e83e7) (w 0x38c2ad81f30f11 0xcb6129800a83e7 0xa20b1c1630401 0x7e41b4432f841a)))) (q (q (q (w 0x21f20fcc1e50a9e 0x1d3434b433388da 0x4540a943358d7a 0x1a640ff829282a7) (w 0xd46428879c867f 0x1a621a9c8511265 0x1aca1aac6d10e9a 0xd5e35f86b70a52)) (q (w 0xaf21afc1ff01fd 0xdd61d6810d0042 0x2cc15e88510c3d 0xf0c31e86a10f9a) (w 0x1ab21bcc3af077e 0x1f34209837f8ea2 0x108416a438387de 0x440fd85bd0f1e))) (q (q (w 0x1a7c1c186a1057a 0x196c35182a101ca 0xfbc34e80d90f9a 0x28c1ba83930d4a) (w 0x28c34e837506f2 0xdd629486a885ab 0x2621bcc1b90511 0x1a9a18ac2a1062a)) (q (w 0xa40e385a905da 0x1d6c086805500ee 0x187c42d82a10626 0xeec22e86a9110a) (w 0x38c34b80d90882 0x1f3435282bd018a 0x216c22083bb062a 0xdfa0e3c3c10d4a))))) (q (q (q (q (w 0x1f340e383ef082e 0xdfe13184bc838f 0x214442389010f95 0x1a821c1c1130c3e) (w 0xe4e31e8383082e 0x1a8408b82670d31 0xbc34243a1882e 0x234027888a874f)) (q (w 0xe9c20c43a9820e 0xe4c1d0861f0d4a 0xaf43ff87ca8727 0x20fc043806300ce) (w 0xe8639382bc810f 0x3ec1d44087810e 0x402043c087011a 0xaf43e580a90a6a))) (q (q (w 0x21c03180671116 0x9a410540878d4a 0xe4c043802d04d6 0x18c40e3800a810f) (w 0x99c34c81150d42 0x18f2043c0870c7a 0x45c08886a10316 0x21c30f82670d32)) (q (w 0x3ee3d486a0810f 0x20fa0c5c3bf0a3d 0x19c3e542698742 0x227c3e5426b80c6) (w 0x18c13480cd003a 0x2a4135439384d2 0x7ba1c9c2690726 0x22e045808d06c6)))) (q (q (q (w 0x228c045884704d5 0x1cf4029837f1066 0xe4c06586a5077a 0x22e480888a80a7) (w 0x9a2065c18d0015 0x22c06780a904d6 0xbbc18c405380a6 0x2a40cf82a10f96)) (q (w 0xfd4080869f0162 0x21c35686a507de 0x1ab43e681308117 0x1a8404580a9810e) (w 0x4041f780a88117 0xaf4045820b015e 0x224016802b005e 0x1a944828053010a))) (q (q (w 0x222c066402b84d2 0x128c224872f02ba 0x45c07d402f86fe 0xac30f802f0d32) (w 0xaf42e387ca8057 0x2a017c7e50af2 0xab4445810905aa 0x42407b802b005e)) (q (w 0x10c2015c2ad1116 0x1a9445f402f8d4a 0x1aa2029c6a5094e 0xa2410e80530be2) (w 0x44434c83af0f9a 0x14e015863d0c3e 0xd342f282b90365 0x1d2c292846d00ea))))))) (q (q (q (q (q (q (w 0x1a6c32d84a3029a 0x21c35683af0f9a 0x14c33e86a90372 0xbc30f81110d32) (w 0x10fa029c02b0c7a 0x21c35687cd0196 0xe0c350405380a6 0xac31e8053010b)) (q (w 0x21e218861e80a7 0x21601580850c79 0x21a029c25f00a5 0x1a9402986990222) (w 0xae042802b0c7a 0x582029c395087d 0x14e0298349082a 0xc6c1198379073d))) (q (q (w 0x10fa040c0810d52 0x1a94040869d0cf2 0x1de410e846d0bca 0x1aa43e680750bee) (w 0x204017861e8103 0x18c435681c709d6 0x71c3528057038e 0xfd43c5402f8d56)) (q (w 0x2060cc812e80af 0x942042c0d904a5 0x163c0e9408780aa 0x5aa044c2290302) (w 0x6f43b8408b854e 0x113c0a384470286 0x11a414582a70e9a 0x15fc2238147115a)))) (q (q (q (w 0x17b40f385cf03ca 0x22c10740a98402 0x111c0a388ad0286 0xd7c387408b84f2) (w 0x2404428879a815f 0x1b2c0d580b1908e 0x1e72065c417028a 0x3362f7810d02fa)) (q (w 0x33e08280b503c1 0xd4207dc0c310a9 0x89c0ff80cf108e 0x203401581af022a) (w 0x514065842304ba 0x236a065c41704ce 0x12c34040cf84c2 0x1da43ce41018fce))) (q (q (w 0x1a82097c07100ee 0x586015869d06ea 0x1e6a0b5c81f03cd 0x5f6007879d022e) (w 0x5420c6c22903a5 0x1e7a0a8c1e50b2a 0x1f620ccc0ed01e2 0x4dc09981390246)) (q (w 0x4cc09887e0833f 0x4c61f78139026e 0x4e446182db0e95 0x6ae09881370266) (w 0x1aec0dec1f30051 0x22bc0b3800d0a66 0x116414e8455091a 0x7942ba86a50016))))) (q (q (q (q (w 0x1bdc04581bc801b 0x7dc0ff82df0d76 0x8842718371012e 0x1754006870f088e) (w 0x79c0f685cf103e 0x1bac00586a51186 0x1c4c44a87a50372 0x4cc09c81310356)) (q (w 0x1b74225829d026e 0x105c3e3400d833e 0x1e0c3fa400d801a 0x116414e8455115e) (w 0x1f1c07e87828117 0x1542fe862c812f 0x1bac16e810b11f6 0x16cc0068703012e))) (q (q (w 0x1bdc045870f0402 0x25e3e3840d01fa 0x1dac0dc81c5125d 0x25c014810b00aa) (w 0x22c38781e50aea 0x99c3ed80fd081a 0x4dc09981390d76 0x58a045c25d0f8e)) (q (w 0x2bc0144097892e 0x209435d80d9115e 0x18343bf85790562 0x193422c829d08aa) (w 0x1a940f38739016e 0x2c461800d0e06 0x4cc09b81390116 0x2bc02187bc815f)))) (q (q (q (w 0xa6442387810efe 0x2dc326829f053a 0x1c0c35281e70e72 0x4e404588c3001a) (w 0x360cf8133026e 0x2362045c5b30401 0x7fc41d40af801a 0x16943cf844703ce)) (q (w 0x4c629786ae81fb 0xa82099c00d0861 0x343d54137801a 0x67e006886e8273) (w 0x19920d5c00d1035 0x3425341bd801a 0x74e006845c838f 0x1f420f7c00d0831))) (q (q (w 0x341f4420f801a 0x89e00683608443 0x1d9a041c00d0105 0x3445f425d801a) (w 0x9a6006834884c3 0x212a135c00d0ed9 0x343bb4299801a 0x64e0068192853b)) (q (w 0x7a214fc00d060d 0x3400341e9801a 0x57e006815e800f 0x233205dc00d0175) (w 0x3409f42a1801a 0x1ee006807a827f 0xc5215cc00d0f21 0x3402942d5801a)))))) (q (q (q (q (q (w 0xa5413481d2801b 0x1ccc0d240538536 0x6e40ed802902e2 0x69635b81af0e0a) (w 0x8ea0e9c0d905fd 0x1c14005823b83fe 0xa635081af0052 0x9dc02288530cb9)) (q (w 0x2a0c4c18910be 0x6240d8813d0cae 0x8740a581e70f26 0x1adc01486a1035e) (w 0xa60d28289034a 0x1d5c3ce87fd0de9 0x154038807700d6 0x6bc38281fb0b6a))) (q (q (w 0x862038c6e70d6e 0x1e4c336813d02ca 0x1a8435b81af03ce 0x1c1c03e80708297) (w 0x52e08f80290296 0x1e0c01480710e0d 0x52c085811f0296 0x52e08f802880e3)) (q (w 0x99414481d5019d 0x596038821d019f 0x87414481b90611 0x6bc09186b68313) (w 0x1c2c0c480708247 0x1d430285e50a02 0x48c0b2814b0e0e 0x59c3f5832680e3)))) (q (q (q (w 0xa2c0fd82cd0b6a 0x222091c291051a 0xb2423581ef121e 0x1d72044c4ab09b2) (w 0x5ac0a5c28f0522 0x1b120b5c00b02cb 0x13740dc81db02a2 0x1ac40bf8719002e)) (q (w 0xc8200bc7a702d6 0x135400f86d90116 0x1e9c146828b0e32 0x594358401f8672) (w 0x5e0058017003e 0x11a4045c74f0401 0x5c3418151828e 0x54200bc2910516))) (q (q (w 0x13720b5c2910516 0x7e0bf82fb003e 0x7c0ed82290d89 0x7e00b816b0d06) (w 0x87411483cd0d89 0x52c0054017802e 0x51c23485cd02e6 0x7c35880170d06)) (q (w 0x1a0a00bc2910516 0x9e413886b1023e 0x48a00bc017035e 0x76c0f986b1035e) (w 0x120a00fc0170dbe 0x17b423183210716 0x79c10085cf0b66 0x9c4148828d0516))))) (q (q (q (q (w 0x7e00b86df003e 0x16541148117029d 0x189426c81b903ca 0x135c1ac86db06ba) (w 0x79c2e7846308d6 0x17b424184950516 0x1b7c148867f0402 0x7c36c828d002e)) (q (w 0x47c0ed86c4823f 0x120c235849509b2 0x8042e785ed08c6 0xa2c00f867f03ce) (w 0x5c36f8291051a 0x1a0c13c8150802f 0x5e148828b002e 0xa44145808b1155))) (q (q (w 0x1a0c00b86e104f2 0x2c0d78164802f 0x7cc00b401f8d62 0x1e6200bc69b003e) (w 0x67a00fc0c50186 0x22e1788337074a 0x47e09b837b041d 0xc32034c35d00d1)) (q (w 0x219c0d54123822a 0x1b4c0c686a88297 0x102c427852e82a3 0x9ec34480750b1a) (w 0x5ae072829c82cb 0x8420b9c40503d1 0x14ba069c15f01a6 0x5fe114815f841a)))) (q (q (q (w 0x1d20c4c20d0619 0x8340d44075841a 0x69610681a6833f 0x8620a7c20d029d) (w 0x83434341a7841a 0x6be10682148353 0x1a2a0eac20d0435 0x8342f141e9841a)) (q (w 0x78610681e083df 0x792107c20d0c01 0x8340f341e5841a 0x7b610681ec83cf) (w 0x8020fdc20d03f5 0x5c2a04201841a 0x86600b8542842b 0x1f7a10dc01707fd))) (q (q (w 0x5c2d14271802e 0x600b800084ef 0x1e12117c20d045d 0x5c2384279841a) (w 0xa2e106874484f7 0x167a146c20d0f15 0x8343a8428f802e 0xa56106876e8523)) (q (w 0x472124c20d0491 0x83420f411d802e 0xa7600b86728537 0x9fa16dc20d0be1) (w 0x5c476427f841a 0xbbe106852885bf 0xad2032c20d00c9 0x83440942b5841a)))))))) (q (q (q (q (q (q (q (w 0xc1e106860e85f7 0xb32184c0170679 0x8342bd42cd841a 0xb4610682d0861b) (w 0xbaa18ac20d11bd 0x5c17a42eb841a 0x29600b80a485eb 0x282180c20d0601)) (q (w 0x83405940a1841a 0x5c10680148167 0x2b610680ac802b 0x5e00b820d00dd) (w 0x632037c20d0151 0x83404b40a9841a 0x3f610680fc812f 0x15a0c6c20d06ad))) (q (q (w 0x8340b14057841a 0xc6610687b682c7 0x4c20fcc20d03f1 0x8340b04131841a) (w 0x55e106815682c3 0x48a044c20d0111 0x8340a84123841a 0x54e212815282a3)) (q (w 0x187a07fc20301fd 0x80e35486a10bf2 0x1af2106c2f31079 0x1c7c35386d110c6) (w 0x1ce039820c85e7 0x1ca106c35f0015 0x2ec220407381ce 0x39e41a88a08177)))) (q (q (q (w 0x251c2bc88371141 0x3a641280e88643 0x138a193c96f065d 0x21e4125433788be) (w 0x844361424b8ee2 0xc92108c3ef07ea 0x1e5a192c6390a0e 0x2404428879907ea)) (q (w 0xbaa19ec8471256 0xbaa1a4c8070772 0x24043cc83b909d6 0x211c133834910a2) (w 0x44e00581130056 0x7fc32b80c703a9 0x7660ec832e818f 0x99c32a86470521))) (q (q (w 0x44c09d842502b2 0x211c1a941138016 0x3ec2f9879c82b3 0x1c1a1a4c847128e) (w 0x1adc38280290986 0x15fc063800a869b 0x1dc197873303ca 0x38435b879d019a)) (q (w 0x211c0ad802b01c6 0xd32063c11302b2 0x1c2c0ac862b0736 0x42c023804504ce) (w 0x42407d889d065e 0x44c1a486e7018e 0x1ee43ce40c784aa 0x2144120874104da))))) (q (q (q (q (w 0x36419687a0819b 0x78207dc8510056 0x90600581ff045a 0x42405a80c30f3e) (w 0x44c0ad802b01f6 0x48404f40fb90a2 0x3ec07188510e82 0x98404c409f9202)) (q (w 0x51c17d40998776 0x110c20881bd0736 0x7942ba8099087e 0x154063809f0056) (w 0x42c0238041008a 0x13d416f404781c2 0x1b0c07dc6bf09ee 0x1540cf8119014a))) (q (q (w 0x7c40dc81290bde 0x1d42f281a10512 0x472052c1e50aea 0x91c109816902de) (w 0x3ea08cc1e50a9e 0x464361865f0c3a 0x8f40a681290022 0x179412782eb014a)) (q (w 0x99c12f80750bee 0x14c19c82d501b2 0xefc0d582610542 0x4642383af0776) (w 0xb041d68291003d 0x9a400584070702 0x110c31883ef0822 0x11c4238011087e)))) (q (q (q (w 0x31c089815b0056 0x7a2008c255013e 0x40c01083ad075e 0xa52023c1a100fe) (w 0x1f843da82890372 0x3c2478267047a 0x484404812d0252 0xc2c41c85a1024a)) (q (w 0x6ac15080530626 0x22740068847077e 0x78c2d2405384c6 0x1d42b487990c0a) (w 0x6f43d388390b42 0x2c208840705f2 0x2054221863107de 0x3444e8053087e))) (q (q (w 0xcbc0638053908e 0x4606381330022 0x1ca204fc14b087d 0x4f40ea40a58f4e) (w 0x146c07b853c818f 0x6e4128832f03b2 0x1e0402a80bf0512 0x10fc3ce40f78efe)) (q (w 0x7a41f7842b075e 0x1f943cc821d0522 0x3dc3bf87810086 0x4401582670016) (w 0xa24131800681ef 0x12fc21682b70372 0x1dfc02180550c1a 0x1dc19780bf0be6)))))) (q (q (q (q (q (w 0x802003c7a70f02 0x3dc42080070f66 0xb9c1c040078022 0x18d408b870a8023) (w 0xac1148011008e 0x1400180070096 0x19c412832f018a 0x42400580790036)) (q (w 0xaa008c0c5046a 0x18ac36581c304a2 0x10e003832f00aa 0xe32023c0870055) (w 0x3d4005804b00de 0x11c1658081030a 0xcac19782af0006 0x44021802b000e))) (q (q (w 0x209446e82350c1a 0x42403c801b00ce 0x6e415b4011818a 0x314008810c8037) (w 0xeb44b8843e8023 0xc5c1764043818a 0x11e0d583bf0106 0x6940b380d70881)) (q (w 0x15d402381c70596 0x16440d5805503ca 0x15415b4047800e 0xb2c2e98077065e) (w 0xefc062825d038e 0xcbc02381e50aea 0x1644010804300ee 0x20e003801100ce)))) (q (q (q (w 0x189c314806f0c5d 0x20c02581110056 0xcbc02d8043008e 0x1dc01080790b22) (w 0x434008800700ce 0xcba008c00b018a 0x59c12240219056 0x45420082348087)) (q (w 0x44003879d0f36 0x1642023c16b0ffa 0x1c02388410c16 0x834197404782d6) (w 0x3643d0812f0b4a 0x1c084810d108e 0xe5a033c02b0022 0x1be00380bf02a6))) (q (q (w 0xdf409281210859 0xa5c00883bd0462 0x20c0a980b08107 0x11c003806f00ce) (w 0x1ba033c90102b2 0x4340ac80839202 0x962033c06700da 0x57401940838106)) (q (w 0xf7c188808d011e 0x2400580cb083a 0x2fc0378063009e 0x51c0ab40098022) (w 0x11c0f28575085a 0xcbc0088121024a 0x20c01588471146 0x11c0338009020a))))) (q (q (q (q (w 0x211c0be400982b2 0x164415680070022 0x2a004c009000e 0xfbc08886350522) (w 0x38402880988067 0xcc43cd40478782 0x10f41e08035008e 0x440038415108e)) (q (w 0xc407c40358532 0x10041e0877f0f02 0x3c09481110192 0x211c00880070f36) (w 0x1dfc0e382748063 0x11c019804a808f 0x10402d80990c62 0x251c44d832f0efe))) (q (q (w 0x1c018889d01c2 0x8e2018c009006a 0xdf4068802d025a 0x89c118839105ce) (w 0x44003835b06ce 0xf0422180bf0782 0xc40998008805b 0xc6275820e8013)) (q (w 0xcba019c54504ed 0x17fc056403583ba 0x42c02a81f3065e 0x24084802b016a) (w 0x2fc02d81010222 0x42c08482cb008a 0x1d0400380ef0f72 0x10600481f3065e)))) (q (q (q (w 0x4ac08887810bbd 0x3c03f812d0252 0x243a0879b03e6 0x942007c011000e) (w 0x16840f9832f038a 0x1e6c1f280550f96 0x2400880070e82 0x7a400f40418082)) (q (w 0x2c1d780eb0e76 0xb448b8443082e 0x24003800f06d6 0xf54085400f8082) (w 0x243a0800f01de 0x23e41988400801f 0x3c3eb879b0e76 0x4400380090e82))) (q (q (w 0x56408a80b0801f 0x3c30681450b22 0x4ea003c0070012 0x1d043e5860d0246) (w 0x26480873b018a 0x33400482550161 0x1e7c12087ca8013 0x211c48080b50802)) (q (w 0xcb43e5400f90a2 0x36442888471202 0x24043cf800f0212 0x260048851108e) (w 0xc32007c2371281 0x6e44a184a10346 0x3e12f800f0512 0x3c0ff82550d79))))))) (q (q (q (q (q (w 0x3e00586a704ce 0x1d42fb8039016d 0x193c35382670e3e 0xf4166400f801e) (w 0xd2c13c40118076 0x9bc08d839c803f 0x7b43ca80750b1a 0x20640f486c2805b)) (q (w 0x7441a781a88073 0xcec1fe81c08077 0x1ec1c782208083 0x11e05382c9026e) (w 0x13e22784510f19 0x225c13b83b105e9 0x90c0ea40418082 0x1654054869680a3))) (q (q (w 0xca408f405b83ca 0x1604125406385a6 0xedc10d40678f8a 0x86a037c5e50762) (w 0xbbc16388970762 0x2452027c04f0686 0x181436186b509d6 0x127c242407b80ea)) (q (w 0xdc4414407f82da 0x7842738065016a 0xa8c35681ff0452 0x1c7c39184471156) (w 0x1960f3881f0b9e 0x20e0b681910909 0xb6a043c1970c69 0x6d4197408d886e)))) (q (q (q (w 0x1dd41628456811f 0x2bc07540998956 0xa7c04c8860815b 0xbbc037828c8163) (w 0x7340a7406f80ea 0x1ad402b86c2816f 0x3261a086b2818b 0xf9a05bc225016d)) (q (w 0xb438f40cb87de 0xdcc28c402d8e1a 0x139c27483710976 0x147c12e40cd89c6) (w 0x6543b040d1887e 0x3e007870481af 0x19ba065c3710195 0xedc00f40e188da))) (q (q (w 0x3be1f78202803f 0x1460a38051050d 0x188207ac22d034d 0x1552068c3af01a2) (w 0x600980610002 0x15b2030c3ef0519 0xc6c19785470756 0x3b404e810881ef)) (q (w 0x2742138124813b 0xbc407b81a1027e 0x19b204ec0730792 0x1e0c03e883701ce) (w 0x3de0c1819881cf 0x42c03c87fd0f3d 0xda203cc07301ee 0x153c03c80f783fe))))) (q (q (q (w 0x39c197800f03ca 0x1e60058073013a 0x48200ac0150ab1 0x1f40aa80df0306) (w 0x39c001850e81f3 0x1f441b810d01f2 0x13ac14d40038f06 0x2d4042810881f3)) (q (w 0x51c07dc1ff03aa 0x40e0f2857f0203 0x99c001832f00f6 0xe005834900f2) (w 0x1e0c013804901cd 0x1540e9810a8093 0x1e60f285750632 0x1ee41b80df1141))) (q (q (w 0x1ec0ed84f90219 0x215c077407b80fa 0x1f2a076c0ed07c6 0x3b603980ed0306) (w 0xb4c16688ef0015 0x3c0fd878f01da 0x1cc073832f11ae 0x18c24440ed813a)) (w 0x235c35588ef014e 0x175403980e7065e 0x31c09d03da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23575307964674969264316426),(1,1008920128938000439),(3,33),(4,1835153),(5,114),(6,1843407),(7,128657894416490),(8,58830448975883),(10,3992002189700837814817130278049086434223374370),(11,1193225997353045569094503711557484119368810506),(12,886396503889432470876431417416),(13,11142887365099833909262),(15,62128917127200),(16,8633913987295756763182),(17,986402130733948992),(18,113812339810368),(19,1053962173465092266),(20,8892384608999064420448),(21,442401),(22,5111746610819134821233990375424032),(23,1843254),(24,8389550188),(25,247613398103517349159771635746),(26,132503030603822),(28,9298023806540368773178),(29,15200626076825239683089),(32,123323420671525002857275424),(33,172634801659954),(35,9335137998014543954074),(36,1053962173465182383),(37,12885426223),(38,8634058125027579355278),(39,911230258961467465011617718304),(40,93693927983658278607568910),(41,1013416030775738512),(43,563003285842821152),(44,1504246261308596231),(45,102258943934496),(46,355816809846661131),(48,121502545084448),(49,76473450407670953634783286),(50,5111761502065813687320033416929312),(51,1022591368193500330441646161946),(52,132505043869831),(55,307043285808338578370013552672),(56,1053965471060451424),(57,14698537099),(58,413),(60,58827831894054),(61,1085496716705669295),(63,13356005718149585920045),(64,16980517037),(65,13355924648405873598509),(66,85219869155383),(67,9298244504366680604688),(68,76473450479711497121882144),(69,1139539913039536270),(70,139103321333816),(71,96768164479022),(72,14698274955),(75,563013182924087338),(76,1139543212648169671),(77,11806208971389616259089),(78,129207314800826),(79,15101296785),(80,37783101264017565820608544),(81,14832787611),(82,9335137998012329345196),(84,175926222970912),(85,132502896451729),(86,1139534413668950073),(87,139103321661585),(88,1139543212648259791),(89,436897547668365329),(91,11806425149669825126432),(93,123709018464398),(96,94018513068170),(98,76170370253860637745037344),(99,1396207697397170198),(100,8855364999164914704442),(101,986399379404070995),(102,7505118023555179703296150748282930),(103,9335061413728785653856),(104,8302021223748246913040),(105,9335137998015014060238),(106,196825936961574),(107,8633913992795529765030),(111,15772016779),(112,13577366650333239713871),(115,1053956124741853322),(116,7084337938361964642368),(117,12886147129),(118,594278926783487206708367245344),(121,8855365002463449587776),(122,1396146123604959254),(123,11585073251074577981487),(124,68727195050075),(125,1396179110363324454),(126,579412158823240888856177426487),(127,4243233054552072863763),(128,1396179110363324463),(129,63225878470703),(144,94018043199622),(147,14905419600110310195234),(150,99515601338502),(152,864793386929291296),(153,1843345),(156,139103322103961),(159,8670987648569691291822),(161,196819158491177),(168,1441283835039711264),(173,10201333784),(175,4362534944),(176,1080987069696376886),(177,63229167231018),(178,131945757794336),(185,16980386011),(186,117581687070618017579352148),(187,1585320401323098144),(188,563009333223759931),(189,1058465773025312906),(191,4362526752),(192,206715971502136),(195,1053937981860438154),(196,35737819152409),(197,15101141137),(198,72543814246066556087255072),(199,1414190210337841178),(201,98967926169768),(203,132506252083345),(204,986390583378493498),(205,1657386792527921232),(206,1794063),(211,1396146674501730326),(215,1396146674501828646),(217,1657386792527921200),(219,11142315338119982219311),(221,122105197422654854925770786),(223,837765748294303802),(227,16175079644),(234,1396146124410372118),(239,1657386792259289136),(240,30790016974870),(242,432),(243,420),(244,68727194976312),(246,416),(247,563003285842886688),(249,1532079),(252,517972784979550255),(253,428),(256,424),(257,106394327572128235501568032),(258,12081062034),(259,3383355),(260,84671657459766),(261,98967590600758),(264,596758130190459652250454941754),(266,1823976541990764550),(267,11437499272096421175318),(268,1841990940500246534),(279,1441220604597805088),(280,7969939309027394789510),(281,13577312602188029493265),(282,1794198),(285,517972784979566639),(287,1135020363647705166),(290,172627285393450),(292,4362469408),(294,128657558978707),(297,63225878470682),(299,60152678570769512752397334941371555936),(301,1080987069696835665),(308,15101305032),(309,16175079577),(311,562985691509030944),(312,1747451636638908488),(313,1441231049958219808),(316,53332220182560),(317,30225064163442769520640010),(318,129207382007947),(319,508963937799495697),(320,871585958027251676400140951584),(321,15772115083),(322,292764765259038737),(323,30239724224526),(325,563012083009781840),(326,53332488618016),(327,14942425704640249831496),(329,1053947873706115122),(330,4612194984014454849553),(332,15101198540),(334,14942272559708702466054),(340,9298240006262598221958),(341,1253391),(342,1253515),(344,1794183),(345,1135012667066310720),(346,35737886392352),(348,16980517089),(349,517946396431958042),(350,10402971702),(351,101716638163114),(353,10133880856),(355,12987016787981905813536),(358,58830449360938),(359,995414278193504406),(360,8855364980473217122336),(364,901257829322032526695904673803),(365,7584022584),(368,102815746965650),(370,12175256455500821782538),(372,129207784128651),(375,508960090113040416),(377,96723363782131361994588192),(379,1058470171944280203),(382,83019638186038),(383,58827831894042),(384,508942495779250208),(385,1630361895557636173),(386,4169401053807041175584),(387,124528251687747438365638681),(388,15053052125886106181711),(391,896344759624742161511382515786),(394,70730204092622452745166912),(400,13892968601),(401,1504246261309063182),(402,6774919089568719059797132448415758),(403,10268844078),(407,1425454),(409,1612351896101412902),(410,108207494769468566795665455),(411,13651113095330808610855),(414,1135026959375114256),(415,8633940981403917746235),(426,108207494796490164559937583),(431,4243233054552609906714),(438,15772434571),(459,105563250835520),(460,16980386000),(462,11806479192865622130720),(465,11437733490063571353655),(489,132502963200105),(491,594245071879327059109264850984),(493,1558295504352788506),(501,16980336842),(512,10134568984),(519,114363102445743),(534,8670987648019868237962),(546,16175046861),(557,9335133493865228083380),(594,1085495067505197165),(600,114363102011446),(601,132504104640657),(602,111225787599529899735916561),(604,4169401053256614150169),(607,12483674283),(640,9298240005718076661856),(646,12322906976431257542670),(664,864774695634223126),(669,247605539200129040543652315146),(671,206715971575896),(674,15089887040847405711394),(675,82469412519982),(679,3547451),(684,1612342547366469679),(686,14647165183078376472610),(687,788210208669253766),(689,11745312907),(698,3547439),(699,684627416971264024),(703,3547447),(708,208915598827612),(716,13356005721448725102666),(720,1080944184179867760),(725,1008926723457204320),(730,3514703),(734,3514715),(735,11142315338119512449051),(736,13577668425045861343312),(743,3449191),(744,8670987639222433071242),(746,3416427),(758,3481963),(765,12765709902292852490266),(773,14698029195),(777,8633918497494601515146),(792,16980386008),(811,11437499272096421175334),(822,8633913992245169840270),(839,1666395641519890482),(917,109412398870107956040917039),(921,123151745146919),(927,1085496717980573866),(934,13208386729564038422575),(937,35737819283488),(940,1657386791789256721),(944,8633913992795529773222),(945,12987016787981637378080),(952,1396151622304153638),(959,1261721),(964,1433654),(967,3514721),(971,981864992377716826),(972,1134987379708313724),(973,864771402066083904),(975,837749804301860922),(976,102264984354874),(979,227),(984,1228827),(994,3383607),(996,4612194960923368480800),(1002,123158187999289),(1006,113811266068650),(1010,1253523),(1012,508942495712141344),(1021,113811198787734),(1022,1794195),(1025,1053947873639292992),(1028,927821796849270862),(1029,1053965465825337440),(1034,15101264077),(1036,105565598990393),(1038,9335137998015013798062),(1039,3449203),(1041,11745280135),(1042,11745304711),(1045,8633913992245169733770),(1052,1433735),(1058,12765628834750780792858),(1059,147),(1064,1187975),(1078,13355929156955920621615),(1083,1139543212648317098),(1088,1080977166776803382),(1096,114363102445713),(1099,1585320400450560032),(1108,132505111371945),(1109,196820165476422),(1115,1228939),(1117,9298140911124588765262),(1125,13651725653608265285682),(1131,1053944571010342955),(1139,1053944575104409658),(1143,128650578780214),(1145,1012665177457881444316610887714),(1146,15089887043596923011106),(1149,11745312913),(1151,132504104665233),(1173,9298140877039728304144),(1179,927825092632322126),(1182,837753100084912186),(1200,13355960682152842616874),(1207,11745304721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521673 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x16bc172803d05fd 0x1fc244855d093a 0x1a8c47781f902c6 0x1aac0f685d50cb6) (w 0xc6c0a080630d5a 0xcbc03c88d70792 0x27434b807301ce 0xc04e800f01da)) (q (w 0x80c19c84b0807b 0x99c35683f500ae 0x7ec3c7869f0d42 0x9ec14e80fe80c7) (w 0x3e435640a7824e 0x2c34f87a7103a 0x18e03186a100f6 0x29c04185bf031d))) (q (q (w 0x153c2ea82e303f2 0xb340a081490aea 0x58c03c81e503da 0x2c32d86a311de) (w 0x3c024832f11ae 0xf434b869f00c6 0x32403740038006 0x142c35c86b30d7e)) (q (w 0xa344b7825a807b 0x2f449b406385a2 0x168203cc8090a8e 0xee42008823009e) (w 0x17940fd878f00f2 0x157a03cc1a100ea 0x9e412d806b10a2 0xbdc1e487fd00f2)))) (q (q (q (w 0xc28587a708fe 0x1e60a3832e80d7 0x15fc01e80fb00d6 0xf6001847f03ca) (w 0x2d408488230b55 0xcbc067821d03c2 0x7942bf80fb0e66 0xf601e86b703fe)) (q (w 0xbdc3fe88390551 0xaa203dc7a700d7 0x1e7a053c7fd0562 0xf405340bd8202) (w 0x1dfc1f782d0814f 0xc05380f104fa 0x9f412d8060814f 0x1ac19740618c16))) (q (q (w 0x15fc3d380fb0e66 0xf405386b703ca 0xafc1588120807b 0x1ae17b81db0512) (w 0x1ac19782b10179 0x1e9c0f2857f0ffa 0x29e07882e880d7 0xf601e87a700d6)) (q (w 0x10b4035c8470241 0x2f63d380df1072 0x5ea067c93d0319 0x1e9c05e84bf06da) (w 0x1e6402b8796817b 0x22ec19e8847068a 0x3be25f817a81db 0xf6001803d0179))))) (q (q (q (q (w 0x66205ec0c90189 0xa0207fc1091046 0xcba080c0bf0012 0xccc05f814701fe) (w 0x8c207fc6bf019e 0xbbc22d8577075e 0x4b440483710972 0xfbc41c80fd0b42)) (q (w 0x3dc197809100c6 0x173c0f2854f01fe 0xc01e800f03ce 0x3f6001803d049a) (w 0x32406782ab0a19 0x62067c6b50d66 0x11b41f983f1003e 0x1ba437286ef088e))) (q (q (w 0x77a00cc1e70b9e 0x1540dc832508c2 0xd0c09e882b0ec2 0x1d42f281fb0b6a) (w 0x7c42385a0803f 0x2142b1401f9072 0x9940318019003e 0x33c07b80fb065e)) (q (w 0x153c2bf81fb0b6a 0xc07e800f03ca 0x8fc347401f807a 0x20e40708798810b) (w 0x33c07b832e819f 0x1d42f281e50a9e 0x79c40f81ff010a 0x154028835e819f)))) (q (q (q (w 0x24408580b5065e 0x232c06780f1116e 0x15fc3fe80ff03fe 0x79c40f85cf03ca) (w 0x140674051801e 0x21445b82c701da 0x2f40ff81011196 0x1e3c007801f00a2)) (q (w 0xc0f3881f03f6 0x544364005807a 0xcbc39981710e56 0x19ac38380711016) (w 0x173c00787010d6e 0x140f685d503ce 0x20e40cc4005807a 0x9c200ac7fd037e))) (q (q (w 0xe2427d830302ea 0x79c40f8279051a 0x129200fc1ed0baa 0xc74310848303d6) (w 0x11ac00f8339068a 0x5419783350ab2 0x17540f385cf0792 0x225c47386b903da)) (q (w 0xa2200fc1fb0f1e 0x312028c1db057e 0x137a038c02904ce 0x1c419c831f0036) (w 0xcbc19a855908d6 0x120c0b3849500a2 0x7c35a82dd12c2 0x173c0f28575001e)))))) (q (q (q (q (q (w 0xa40f685d503ce 0x14200dc8e70d66 0xcbc09e81db01ae 0x3c00d80f701f6) (w 0xc0f2854f0afe 0x160058005007a 0x1aa423f86a300dd 0x1a84440869d0a16)) (q (w 0x82200dc0050006 0x1a8403082b101ca 0x7c02b869e803f 0x1a84440801b0d5a) (w 0x29200dc003000a 0xc8a00fc2650f12 0xa60fd85b5033a 0x22a430f84b30415))) (q (q (w 0xb4c0148339068a 0x12fc05385d10e7e 0xa635087a70f12 0x1a8401480f90d3d) (w 0x7c356800b0d3a 0x6e00280030036 0x1a7c07282fd0211 0x1a84440816100ae)) (q (w 0x1413386ad0006 0xd1447f861e803f 0xbf40f48279043a 0x1ec2014c0e50212) (w 0xb740f785fb05fa 0x7ec2de80290d3e 0x1a8413386ad003e 0x1400d800f0d3a)))) (q (q (q (w 0x22a001c00b0006 0x163d3813f00fa 0x1d340b181b907a5 0x602007c171036e) (w 0x7fc2758657066e 0xcd200fc00b0037 0x40c014c6bf08da 0x14fa01ec1e70b9e)) (q (w 0x11b4275827f01a2 0x5436186b3065e 0x1ec03c40158d7e 0x7942bf801501f6) (w 0x2c04e80750bee 0xa00ac00304ce 0xb041b7400d801a 0x10fc40a8443059e))) (q (q (w 0x14605f83c10efe 0x3d2030c13300a6 0x2d405f815b028e 0x18419780ef116e) (w 0x340f2857f084a 0xcba006c0150006 0x1cc00580e7007a 0xcbc01e800a802b)) (q (w 0x8c200ac0150092 0x27c0c588510146 0x5402883c10efe 0xcbc0998052802b) (w 0x340058015007a 0xd94134400d8006 0x560e384450532 0xcba006c00d0006))))) (q (q (q (q (w 0x6c4197403d80ee 0x14e0eb832e80a3 0xcba030c1a1030d 0x6b4197407180fa) (w 0x1e60d085c080ef 0xcba03dc825065d 0x103c197407d8ff6 0x22e0d0881c810b)) (q (w 0xcba048c1a10c25 0x1e24197409d8fba 0x8e011832e813f 0xcba012c025065d) (w 0x2ac1974027804e 0x29647d832e8147 0xcba053c0df065d 0x19b419740ab83e6))) (q (q (w 0x2fe3b0832e817b 0xcba062c0e9065d 0x18c19740cf8642 0x346073832e80c7) (w 0xcba024c049065d 0x1cc068406780ce 0x1c00140498092 0x36003800c8007)) (q (w 0xe006802f0005 0x352006c00700dd 0x188c04e8891028e 0x6cc19c834f0372) (w 0x11b424684950336 0xa1c00081d480df 0x36c01281470eb2 0x1bc0b382bb01ba)))) (q (q (q (w 0x79c2f2857f0b9e 0x1b240ff820703ca 0x1abc33186cb0da6 0x618d87a70006) (w 0x4f40a38071011d 0x1d4c2bf81b90ee2 0x1c02d81ff03ca 0x23a000c0050002)) (q (w 0x195c15a813d0372 0x1b1a002c1e50afe 0x1b2c36980f3001a 0x1aca02dc0030d9a) (w 0x1adc35f80c9001a 0xf4035400d8d72 0x29c0dc800500a2 0x4f411481650ea6))) (q (q (w 0x7fc0f2857f0ee2 0x11fc02d800d000e 0x92000c0010a16 0x8440bb40058006) (w 0x33c029893d0326 0x2a42c9878f0112 0x1f2006c0b10d6a 0x3435b402581b2)) (q (w 0x22c0038877000a 0x92006c0010f4e 0x7fc10b8067016a 0x2a42c687c5001a) (w 0x1403880070452 0x1600087a70116 0x3640238077021d 0xc35783970576))))))) (q (q (q (q (q (q (w 0x22c43b8167014e 0x5fa006c7a701a6 0x4002800d000e 0x1fa419386208003) (w 0xb6c003803b127a 0x1abc35f86b700ea 0x2a002c0031032 0x26404240018002)) (q (w 0x1b2407c800a804b 0x12a011c6d70046 0x436580230006 0x30424640238006) (w 0x125436480eb046a 0x1e9c01880f90036 0x15fc03a85f70d96 0x1b5c0f3881f03ca))) (q (q (w 0x29c00186af0002 0x11cc47940318016 0xa9c0098467050e 0x69c04a81f50432) (w 0x173c0f2857f035e 0x4e02e814703ce 0x91402f81fd0431 0x4c47a8169050e)) (q (w 0x153c020803100ba 0x1b1c03a81e50b86 0x1b3436586d70046 0x400186af0cc6) (w 0x4e00486208003 0x6003817f0001 0xc8a011c3590049 0x1542f0821505b2)))) (q (q (q (w 0x72c08688f5024e 0x24c05c819b00b2 0x188c3cd83470466 0x4e4057807b0d8e) (w 0x234075822b0446 0x198c36686d308da 0x1794053850b08fe 0x5fc0fd85b500ea)) (q (w 0x2a012c0010006 0x940548023001a 0x3600080750b1a 0x1b4c03c80ad05b5) (w 0xe641d7833902fe 0xc03a85e50c62 0x8c3d3808a8047 0x1e6a006c00d0002))) (q (q (w 0x8e03d80c50172 0x15fc03a85f7003d 0x1abc0f3881f03ca 0x3aa00fc0030dae) (w 0x29c001801f0046 0x12a012c00d02fe 0xc601280030fd2 0xc00f826b01d5)) (q (w 0x65c310401f8002 0xf41ce8086807b 0x8a414287530372 0x940188151003e) (w 0x400180750b1a 0x138a000c007001a 0xca006c453089a 0x15c364401f88de))))) (q (q (q (q (w 0x8a012c6d701e6 0xee43208023855a 0x1b2c36986c705de 0x1dfc03d87a08063) (w 0x1ec3f28798807b 0x943654041855a 0x2d4072807c804b 0x1cc010813d03aa)) (q (w 0x7fc00081e50afe 0xeac03e404780e2 0x59c02682bb01b2 0x40388047004e) (w 0x1c6c02786ec8097 0x1d42f285c30e0a 0x207c0ff80cc809b 0x134223840d03ce))) (q (q (w 0x4002804b0a16 0x1d8c27f815e809f 0x138c03a85c30032 0x111c0ff81e7103e) (w 0x225c04183d68033 0x1d4c377814309de 0x170c03183030032 0x7b42ea85cf00ea)) (q (w 0x111c27184e7070e 0x660ff81e7103e 0x13400c87d502bd 0x136004825a8033) (w 0x12c02780190061 0x1400080030a16 0x8405a80c68033 0x4038807300fa)))) (q (q (q (w 0x139c16980ca8043 0x200c2cc82c70063 0x1b5c36986c70da2 0x207c03a85c30d96) (w 0x12e0f685d503ce 0x17dc114801b00c9 0x207c0f2857f00ea 0x84025800103ce)) (q (w 0x7fc07281e50afe 0x1400080190006 0xc3c01881788037 0x6c280870b1016) (w 0xc07280210096 0x79c40f81e50afe 0x7fc00081ed0baa 0x9a00dc019000a))) (q (q (w 0x40f2854f0086 0x8600d800503fe 0x9e0c480410ca9 0x24ac12980d90149) (w 0x179401384b50142 0x84012802d00ea 0x400c80030036 0x13402b4027800a)) (q (w 0x8401387230df6 0xb412b80190036 0x6400d8021004a 0x7b42ea8003000a) (w 0x160b980070002 0x92410f81c90a75 0x25c2cc803f0262 0x1afc05b80050d86)))))) (q (q (q (q (q (w 0x1ae447386bd0d5e 0x175403a858d0006 0x11c00cc00103da 0xa2c0e7801e8037) (w 0x13c41a3829505ae 0x188c03f859909e6 0x1b1c3688803067e 0x175433186d70da6)) (q (w 0x394052817f03da 0x207c0ff800d0036 0x4002800303ce 0x402440058032) (w 0xc8c26382488033 0xe1c1bb8017006e 0x7ec2da84e709c6 0x126c4b081e7103e))) (q (q (w 0x175416e84830932 0xe14184401783da 0xdc42283db0646 0x7dc29d85450022) (w 0xb74241849b002e 0x16d400c86b312c2 0x7b42ea81fb0b7a 0x1af447386b90cbe)) (q (w 0x1afc05b80050d6a 0x1abc00080750b1a 0xa9401940118006 0xe1c455814309de) (w 0xc54273849b0932 0x1b1c3688803067e 0x342e786630da6 0x5fc0f3881f03fe)))) (q (q (q (w 0x400280110032 0xa2002c0070006 0x1400081e70b9e 0x6dc262886c801b) (w 0x1b4c368880306aa 0x443f4871a8023 0x7b42ea8005001a 0x7942ba81e70b9e)) (q (w 0x3411d80030002 0x160058007000a 0x28c05f80eb0745 0x143578001006a) (w 0x2f403e400d8006 0x4f405986c700e2 0x14c432b83b9016a 0x188c01180eb0c82))) (q (q (w 0x2040f2857f001a 0x1abc0ff80050002 0x2c00186cb0006 0x3a006c0050572) (w 0x79c2e781e50aea 0x1b4400686af000a 0x3600580030002 0x32007c03d1279)) (q (w 0x1ada006c00702fe 0x340018039001e 0x5fc1598292801f 0x34001800f03fe) (w 0x26c009400f8002 0x3c11d80030d5e 0x1d42c6800305e6 0x60038001001a))))) (q (q (q (q (w 0x2c00080150009 0x2ea002c09f0003 0x2430f400d86b2 0x3ac09c86a10076) (w 0x1f2418080750d5a 0x1a6434b802b0d52 0x2600280030002 0x3e00082bd020d)) (q (w 0x9e419c83070585 0x1a82008c07505fa 0x240078011001a 0x3600080030d32) (w 0x1634006806d04e5 0x4001869900ea 0x1a4139400d800a 0x1a6400680750b1a))) (q (q (w 0x2400280010006 0xc34c4009800e 0xc9c31e400d8002 0x58401d83b90c3e) (w 0x2400086a900ea 0x4350400d801a 0xc12006c00d001f 0x1a64004800d1102)) (q (w 0x3c00086a90006 0x3e000802e801b 0x6ea006c007001a 0x9bc1178589051e) (w 0xb4c1f5869e8023 0x1a9c46b848912c2 0x44356808b11de 0x170c30285ed112e)))) (q (q (q (w 0x1a7410382010b1a 0x1a5c32d86a30d42 0x3400080030d32 0x3c00280090f4e) (w 0x38c000c00b000e 0x1604880008007 0x2003c2830001 0x2ac000400985c2)) (q (w 0x2e09080088003 0x24102813500c1 0x1c0054005800a 0x140228008800f) (w 0x744238006800b 0x12003c1090216 0x42408580010186 0x3000e))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h51 h55 h60 h61 h78 h79 h80 h94 h95 h97 h107 h123
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2521673 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1251,Z2356,Z3866⟩,⟨Z353,(R Z1629 u30 30),Z2707,Z4019⟩,⟨(R (R u78 Z719 78) u80 80),(R u34 Z1906 34),(R u60 Z3091 60),Z4133⟩,⟨Z1065,(R (R Z2115 u97 97) u121 121),Z3589,Z1065⟩⟩,⟨⟨(R u65 Z127 65),Z1397,(R u63 Z2390 63),Z3902⟩,⟨(R u65 Z447 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2763,(R Z4041 u91 91)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1979 u55 55),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4162 u121 121)⟩,⟨Z1129,(R u107 Z2205 107),Z3639,Z1129⟩⟩,⟨⟨(R u65 Z221 65),Z1447,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3925⟩,⟨(R u107 Z547 107),(R u98 Z1826 98),Z2859,(R Z4062 u121 121)⟩,⟨(R u51 Z924 51),Z2017,Z3325,(R u51 Z924 51)⟩,⟨Z1188,(R u107 Z2256 107),Z3756,Z1188⟩⟩,⟨⟨(R Z322 u15 15),(R u94 Z1539 94),(R u51 Z2604 51),Z3986⟩,⟨(R u79 (R u78 Z646 78) 79),Z1868,(R (R Z2933 u59 59) u61 61),Z4095⟩,⟨(R u82 Z1010 82),Z2052,Z3495,(R u82 Z1010 82)⟩,⟨Z1223,Z2311,Z3817,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2361,Z3875⟩,⟨Z386,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z4025⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1922 34),(R u60 (R Z3096 u59 59) 60),(R Z4138 u121 121)⟩,⟨Z1074,(R u34 Z2128 34),Z3596,Z1074⟩⟩,⟨⟨(R Z165 u2 2),(R u60 Z1401 60),Z2446,Z3908⟩,⟨(R u78 Z486 78),(R Z1768 u43 43),Z2779,(R Z4046 u91 91)⟩,⟨(R u82 Z901 82),Z1985,(R u63 Z3268 63),(R u82 Z901 82)⟩,⟨(R Z1154 u55 55),(R u123 (R u107 Z2212 107) 123),Z3647,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u30 30) u61 61),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3931⟩,⟨Z595,(R u98 Z1837 98),Z2878,Z4069⟩,⟨(R u51 Z936 51),Z2025,Z3333,(R u51 Z936 51)⟩,⟨Z1197,Z2276,Z3763,Z1197⟩⟩,⟨⟨Z333,(R u94 (R u78 Z1545 78) 94),(R (R (R u51 Z2620 51) u55 55) u59 59),Z3998⟩,⟨(R u78 Z654 78),Z1880,Z2965,Z4106⟩,⟨Z1025,Z2056,Z3522,Z1025⟩,⟨Z1227,(R (R Z2325 u111 111) u125 125),Z3828,Z1227⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u82 Z1332 82) 94),(R u78 Z2368 78),Z3883⟩,⟨(R Z405 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z4030⟩,⟨Z794,(R u98 Z1942 98),(R (R Z3199 u30 30) u61 61),Z4145⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3617,(R u18 Z1089 18)⟩⟩,⟨⟨(R Z190 u66 66),(R u60 Z1412 60),Z2456,Z3914⟩,⟨(R u78 Z498 78),(R u107 Z1790 107),Z2787,Z4051⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),(R u63 Z3272 63),(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u60 Z2235 60),Z3680,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u78 Z282 78),(R u94 Z1527 94),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨(R Z614 u80 80),(R u98 Z1841 98),(R Z2884 u55 55),Z4074⟩,⟨(R u18 Z981 18),Z2039,Z3341,(R u18 Z981 18)⟩,⟨Z1202,Z2281,Z3789,Z1202⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1560 63),(R u60 (R u51 Z2655 51) 60),Z4008⟩,⟨(R u79 Z659 79),Z1892,Z2971,(R Z4111 u121 121)⟩,⟨Z1038,Z2064,Z3539,Z1038⟩,⟨Z1231,Z2330,Z3835,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1366 u59 59),(R u78 Z2374 78),Z3895⟩,⟨(R u65 Z434 65),(R u98 Z1737 98),Z2756,(R Z4035 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R (R Z3224 u125 125) u128 128),Z4152⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2160 98),Z3632,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1442 u91 91) u124 124),Z2472,Z3921⟩,⟨(R u79 Z539 79),(R u34 Z1801 34),Z2794,Z4057⟩,⟨(R u82 Z914 82),Z2011,Z3318,(R u82 Z914 82)⟩,⟨Z1182,(R u60 Z2242 60),Z3703,Z1182⟩⟩,⟨⟨Z307,(R u94 Z1533 94),(R u98 (R u82 Z2586 82) 98),Z3982⟩,⟨Z618,Z1856,(R (R Z2907 u119 119) u128 128),Z4079⟩,⟨(R u82 Z1000 82),Z2045,Z3427,(R u82 Z1000 82)⟩,⟨Z1216,(R Z2300 u61 61),Z3806,Z1216⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z1571 63),Z2692,(R Z4012 u121 121)⟩,⟨(R u78 Z704 78),(R Z1900 u97 97),(R (R Z3015 u121 121) u124 124),Z4128⟩,⟨Z1046,(R Z2086 u43 43),Z3574,Z1046⟩,⟨Z1242,Z2337,Z3859,Z1242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1254,Z2357,Z3868⟩,⟨Z376,(R Z1630 u30 30),(R (R Z2721 u55 55) u61 61),Z4020⟩,⟨(R u79 Z761 79),(R u34 Z1910 34),(R u60 (R Z3092 u59 59) 60),Z4134⟩,⟨Z1069,Z2117,Z3591,Z1069⟩⟩,⟨⟨(R u65 Z128 65),(R u60 Z1398 60),(R u63 Z2396 63),Z3903⟩,⟨(R u65 Z450 65),Z1746,Z2767,(R Z4042 u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1982 u55 55),(R u63 (R u60 Z3265 60) 63),Z4164⟩,⟨Z1130,(R u123 (R u107 Z2206 107) 123),Z3641,Z1130⟩⟩,⟨⟨(R u65 Z231 65),Z1464,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3926⟩,⟨(R u107 (R u79 Z551 79) 107),(R u98 Z1827 98),Z2871,Z4064⟩,⟨(R u51 Z926 51),Z2019,Z3327,(R u51 Z926 51)⟩,⟨Z1190,(R u107 Z2258 107),Z3758,Z1190⟩⟩,⟨⟨(R u79 Z328 79),(R u94 (R u78 Z1540 78) 94),(R (R (R u51 Z2615 51) u55 55) u59 59),Z3987⟩,⟨(R u79 (R u78 Z647 78) 79),Z1872,(R (R Z2934 u59 59) u61 61),(R Z4097 u121 121)⟩,⟨(R u82 Z1011 82),Z2053,Z3496,(R u82 Z1011 82)⟩,⟨Z1224,Z2320,Z3823,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u94 (R u82 Z1319 82) 94),Z2363,Z3880⟩,⟨(R Z400 u80 80),(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z4026⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1932 98),Z3177,Z4140⟩,⟨Z1075,(R u98 Z2145 98),Z3613,Z1075⟩⟩,⟨⟨Z172,(R u60 Z1403 60),Z2448,Z3909⟩,⟨Z489,(R u107 Z1777 107),Z2781,(R (R Z4047 u91 91) u121 121)⟩,⟨(R u82 Z902 82),Z1988,(R u63 (R u60 Z3269 60) 63),(R u82 Z902 82)⟩,⟨(R Z1155 u55 55),(R u123 (R u107 Z2216 107) 123),Z3651,(R Z1155 u55 55)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u61 61),Z2541,Z3932⟩,⟨Z601,(R u98 Z1838 98),(R Z2880 u55 55),Z4070⟩,⟨(R (R Z967 u91 91) u115 115),Z2028,Z3335,(R (R Z967 u91 91) u115 115)⟩,⟨Z1198,Z2277,Z3784,Z1198⟩⟩,⟨⟨(R u79 Z334 79),(R u94 (R u78 Z1546 78) 94),Z2647,Z3999⟩,⟨(R u79 Z656 79),Z1881,(R u60 Z2966 60),Z4107⟩,⟨Z1027,Z2057,Z3524,Z1027⟩,⟨Z1228,(R (R Z2326 u111 111) u125 125),Z3829,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1343,Z2369,Z3884⟩,⟨Z406,(R u34 (R Z1729 u2 2) 34),(R (R Z2752 u119 119) u125 125),(R Z4031 u121 121)⟩,⟨Z795,(R u98 Z1943 98),(R (R Z3200 u30 30) u61 61),Z4146⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3618,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u60 Z1413 60),Z2458,(R Z3915 u121 121)⟩,⟨(R Z509 u66 66),(R (R Z1795 u97 97) u115 115),Z2788,Z4053⟩,⟨(R u82 Z909 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3273 63),(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2236,Z3684,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u78 Z288 78),(R u94 Z1528 94),(R u34 (R u18 Z2561 18) 34),(R Z3937 u121 121)⟩,⟨Z615,Z1852,Z2898,Z4075⟩,⟨(R u18 Z983 18),Z2040,Z3359,(R u18 Z983 18)⟩,⟨Z1210,Z2287,Z3801,Z1210⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1562 63),(R u60 (R u51 Z2656 51) 60),Z4009⟩,⟨(R u79 Z660 79),Z1893,Z2972,Z4113⟩,⟨Z1039,Z2070,Z3540,Z1039⟩,⟨Z1235,Z2331,Z3837,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1367 u59 59),(R u78 Z2375 78),Z3899⟩,⟨(R u65 Z437 65),(R u98 Z1739 98),Z2757,(R Z4036 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u63 Z3235 63),Z4158⟩,⟨(R u82 Z1115 82),Z2166,Z3633,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1443 u91 91) u124 124),(R (R Z2482 u111 111) u128 128),Z3922⟩,⟨(R u107 Z542 107),(R u34 Z1802 34),Z2802,Z4058⟩,⟨(R u82 (R Z916 u66 66) 82),Z2013,Z3319,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1184,(R u107 Z2250 107),Z3735,Z1184⟩⟩,⟨⟨Z310,(R u94 Z1535 94),(R u98 (R u82 Z2587 82) 98),(R Z3983 u91 91)⟩,⟨Z637,Z1862,(R (R Z2909 u119 119) u128 128),Z4085⟩,⟨(R u82 Z1007 82),Z2046,Z3488,(R u82 Z1007 82)⟩,⟨Z1217,(R Z2302 u61 61),Z3810,Z1217⟩⟩,⟨⟨Z345,Z1606,(R (R Z2695 u115 115) u124 124),Z4016⟩,⟨(R u94 (R u78 Z705 78) 94),(R Z1901 u97 97),(R u60 Z3085 60),Z4129⟩,⟨Z1051,(R u107 Z2091 107),Z3575,Z1051⟩,⟨Z1245,Z2341,Z3860,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1285 u91 91) u121 121),Z2358,Z3873⟩,⟨Z380,Z1631,(R (R Z2722 u55 55) u61 61),Z4022⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1911 34),(R u60 (R Z3093 u59 59) 60),Z4136⟩,⟨Z1070,(R u34 Z2122 34),Z3593,Z1070⟩⟩,⟨⟨(R u65 Z129 65),Z1399,Z2435,Z3904⟩,⟨(R u65 Z452 65),(R u51 Z1752 51),Z2768,(R Z4043 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1983 u55 55),(R u63 Z3266 63),(R Z4166 u121 121)⟩,⟨(R Z1151 u55 55),(R u123 (R u107 Z2210 107) 123),Z3642,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1469 u30 30) u61 61),Z2488,Z3928⟩,⟨(R u107 (R u79 Z556 79) 107),(R u98 Z1828 98),Z2872,Z4065⟩,⟨Z934,Z2020,Z3328,Z934⟩,⟨Z1191,Z2262,Z3760,Z1191⟩⟩,⟨⟨Z330,(R u94 Z1541 94),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3988⟩,⟨(R u79 (R u78 Z648 78) 79),Z1874,(R (R Z2935 u59 59) u61 61),Z4104⟩,⟨(R u82 Z1012 82),Z2054,Z3517,(R u82 Z1012 82)⟩,⟨Z1225,(R (R Z2323 u111 111) u125 125),Z3826,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 (R u82 Z1325 82) 94),(R u78 Z2365 78),Z3881⟩,⟨(R Z401 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1936 98),Z3194,Z4143⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3614,(R u18 Z1077 18)⟩⟩,⟨⟨Z184,(R u60 Z1404 60),Z2450,Z3911⟩,⟨(R u78 Z492 78),Z1779,Z2782,(R Z4049 u91 91)⟩,⟨(R u82 Z903 82),Z1991,(R u63 (R u60 Z3270 60) 63),(R u82 Z903 82)⟩,⟨Z1158,(R (R u107 Z2218 107) u111 111),Z3661,Z1158⟩⟩,⟨⟨(R u65 Z239 65),(R u94 Z1481 94),(R u34 (R u18 Z2551 18) 34),Z3933⟩,⟨(R Z612 u80 80),(R u98 Z1839 98),(R Z2881 u55 55),Z4071⟩,⟨Z970,Z2030,Z3337,Z970⟩,⟨Z1200,Z2278,Z3786,Z1200⟩⟩,⟨⟨(R u79 Z335 79),(R u94 Z1548 94),(R u60 (R u51 Z2652 51) 60),Z4000⟩,⟨(R u79 Z657 79),Z1886,(R u60 Z2968 60),Z4109⟩,⟨Z1032,Z2059,Z3536,Z1032⟩,⟨Z1229,(R (R Z2328 u111 111) u125 125),Z3830,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1363 u59 59),(R u78 Z2370 78),Z3885⟩,⟨(R u1 Z420 1),(R u98 Z1735 98),Z2753,Z4033⟩,⟨Z796,(R u98 Z1944 98),(R (R Z3201 u30 30) u61 61),(R Z4147 u121 121)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2157 98),Z3619,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z194,Z1432,Z2459,Z3917⟩,⟨Z512,Z1799,Z2789,Z4055⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3274 63),(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u60 Z2239 60),Z3686,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u94 (R u78 Z1529 78) 94),(R u98 (R u82 Z2577 82) 98),Z3939⟩,⟨(R Z616 u80 80),Z1854,Z2901,(R Z4076 u121 121)⟩,⟨(R u82 Z997 82),Z2042,Z3384,(R u82 Z997 82)⟩,⟨Z1213,(R Z2297 u61 61),Z3803,Z1213⟩⟩,⟨⟨Z342,(R u63 Z1566 63),(R u60 Z2664 60),Z4010⟩,⟨Z663,Z1894,(R u60 Z2977 60),Z4124⟩,⟨Z1043,Z2074,Z3543,Z1043⟩,⟨Z1236,Z2332,Z3854,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,Z2376,Z3900⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),Z2761,(R Z4038 u91 91)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1959,(R u63 Z3236 63),(R Z4159 u121 121)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u123 (R u107 Z2199 107) 123),Z3635,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1444 u91 91) u124 124),(R (R Z2483 u80 80) u111 111),(R Z3923 u91 91)⟩,⟨(R u79 Z543 79),(R u34 Z1811 34),Z2804,Z4060⟩,⟨Z917,Z2014,Z3320,Z917⟩,⟨Z1185,(R u107 Z2253 107),Z3739,Z1185⟩⟩,⟨⟨Z316,(R u94 (R u78 Z1536 78) 94),(R u51 Z2597 51),(R Z3984 u91 91)⟩,⟨Z638,Z1866,(R (R Z2910 u119 119) u128 128),Z4088⟩,⟨(R u82 Z1008 82),Z2047,Z3489,(R u82 Z1008 82)⟩,⟨Z1218,Z2307,Z3813,Z1218⟩⟩,⟨⟨(R u79 Z346 79),Z1623,(R (R Z2697 u115 115) u124 124),(R Z4017 u91 91)⟩,⟨(R u94 (R u78 Z707 78) 94),(R Z1903 u97 97),(R u60 Z3086 60),(R Z4130 u121 121)⟩,⟨Z1063,(R u107 Z2094 107),Z3577,Z1063⟩,⟨Z1247,Z2343,Z3861,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1288,(R u78 Z2359 78),Z3874⟩,⟨Z383,(R u94 Z1643 94),(R (R Z2724 u55 55) u61 61),Z4024⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1912 34),(R u60 (R Z3094 u59 59) 60),Z4137⟩,⟨Z1072,(R u34 Z2125 34),Z3594,Z1072⟩⟩,⟨⟨(R u65 Z130 65),Z1400,Z2436,Z3906⟩,⟨Z455,(R u51 Z1765 51),Z2778,(R Z4045 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),(R u63 Z3267 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1153 u55 55),(R u107 Z2211 107),Z3644,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1470 u30 30) u61 61),(R u51 Z2499 51),Z3930⟩,⟨Z571,(R u98 Z1836 98),Z2875,Z4067⟩,⟨(R u51 Z935 51),Z2021,Z3331,(R u51 Z935 51)⟩,⟨Z1192,Z2267,Z3762,Z1192⟩⟩,⟨⟨(R u79 Z331 79),(R u94 (R u78 Z1542 78) 94),(R (R (R u51 Z2619 51) u55 55) u59 59),Z3994⟩,⟨(R u78 Z653 78),Z1877,(R (R Z2938 u59 59) u61 61),Z4105⟩,⟨Z1023,Z2055,Z3521,Z1023⟩,⟨Z1226,(R Z2324 u111 111),Z3827,Z1226⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u94 (R u82 Z1331 82) 94),Z2367,Z3882⟩,⟨(R Z403 u80 80),(R u34 (R u1 Z1668 1) 34),(R Z2749 u119 119),Z4029⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1937 98),(R Z3198 u61 61),Z4144⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),Z3616,(R u18 Z1083 18)⟩⟩,⟨⟨Z185,(R u60 Z1407 60),Z2453,Z3913⟩,⟨(R u78 Z497 78),(R u107 Z1781 107),Z2783,Z4050⟩,⟨(R u82 Z906 82),Z1997,(R u63 (R u60 Z3271 60) 63),(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),Z2223,Z3665,(R Z1176 u95 95)⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3935⟩,⟨(R Z613 u80 80),(R u98 Z1840 98),(R Z2883 u55 55),Z4072⟩,⟨(R u18 Z972 18),Z2031,Z3339,(R u18 Z972 18)⟩,⟨Z1201,Z2280,Z3787,Z1201⟩⟩,⟨⟨Z336,(R u63 Z1557 63),(R u51 Z2653 51),Z4004⟩,⟨(R u79 Z658 79),Z1887,(R u60 Z2969 60),Z4110⟩,⟨Z1037,Z2060,Z3538,Z1037⟩,⟨Z1230,Z2329,Z3833,Z1230⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1364 u59 59),(R u78 Z2371 78),Z3886⟩,⟨(R u1 Z426 1),(R u98 Z1736 98),Z2755,(R Z4034 u91 91)⟩,⟨Z797,(R u98 Z1948 98),(R u94 Z3223 94),(R Z4148 u121 121)⟩,⟨(R u82 Z1109 82),(R u98 Z2158 98),Z3620,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1437,Z2460,Z3920⟩,⟨(R (R Z534 u15 15) u43 43),(R u34 Z1800 34),Z2793,Z4056⟩,⟨(R u82 Z912 82),(R (R Z2010 u111 111) u119 119),Z3317,(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u60 Z2240 60),Z3697,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z306,(R u94 Z1530 94),(R u98 (R u82 Z2583 82) 98),Z3981⟩,⟨(R Z617 u80 80),Z1855,(R (R Z2906 u119 119) u128 128),Z4078⟩,⟨(R u82 Z998 82),Z2043,Z3392,(R u82 Z998 82)⟩,⟨Z1215,(R Z2299 u61 61),Z3805,Z1215⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1568 63),(R u60 Z2665 60),(R Z4011 u121 121)⟩,⟨(R u94 (R u78 Z703 78) 94),Z1898,(R u60 Z2978 60),Z4126⟩,⟨Z1044,Z2083,Z3572,Z1044⟩,⟨Z1239,Z2335,Z3858,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1395,(R u63 Z2385 63),(R Z3901 u91 91)⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),Z2762,(R Z4040 u91 91)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1965,(R u63 Z3246 63),Z4161⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u123 (R u107 Z2204 107) 123),Z3637,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1445 u91 91) u124 124),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3924⟩,⟨(R u107 (R u79 Z545 79) 107),(R u34 Z1813 34),Z2805,Z4061⟩,⟨Z922,Z2016,Z3324,Z922⟩,⟨Z1187,(R u107 Z2254 107),Z3745,Z1187⟩⟩,⟨⟨Z319,(R u94 (R u78 Z1538 78) 94),(R u51 Z2598 51),Z3985⟩,⟨(R u79 (R u78 Z645 78) 79),Z1867,(R Z2911 u128 128),Z4093⟩,⟨(R u82 Z1009 82),Z2051,Z3491,(R u82 Z1009 82)⟩,⟨Z1222,Z2309,Z3816,Z1222⟩⟩,⟨⟨Z349,(R Z1628 u30 30),Z2700,Z4018⟩,⟨(R u94 (R u78 Z716 78) 94),Z1905,(R u60 Z3087 60),Z4132⟩,⟨Z1064,(R u107 Z2103 107),Z3579,Z1064⟩,⟨Z1248,(R Z2354 u14 14),Z3864,Z1248⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
