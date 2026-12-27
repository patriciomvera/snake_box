import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416605713) (lf 1744981) (lf 3522881)) (node (lf 113811198713999) (lf 66524279136281) (lf 12839492372788570325020) (lf 3416479)) (node (lf 32437673615371) (lf 1441187618913452080) (lf 16175177901) (lf 1335363)) (node (lf 10773348927599370633250) (lf 7315628109) (lf 1024059) (lf 15435874371))) (node (node (lf 9597689991) (lf 1466419) (lf 1540279456911376406) (lf 3490127)) (node (lf 1204243) (lf 4094124083) (lf 1908965) (lf 138548129792016)) (node (lf 10478020865789331144716) (lf 125358554317000) (lf 132506990739664) (lf 14362722390)) (node (lf 100617059377319) (lf 113813011087502) (lf 139104597409980) (lf 131955757547606))) (node (node (lf 92919001325703) (lf 8929061900174174208146) (lf 66526963769429) (lf 3490145)) (node (lf 954862087250813074) (lf 35738222026781) (lf 1908841) (lf 100066027552796)) (node (lf 1302683) (lf 127008023044231) (lf 133605831098546) (lf 15369420854)) (node (lf 15637749927) (lf 132505178595529) (lf 3424537) (lf 136354877866086))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 136904298930329) (lf 3457393)) (node (lf 118207768879239) (lf 139101174472861) (lf 9150634525732254580904) (lf 123155906297886)) (node (lf 15101075613) (lf 8560262142083443769480) (lf 9150688575524852891828) (lf 136351925076026)) (node (lf 11879686315) (lf 1728595) (lf 3309867) (lf 11879686315)))) (node (node (node (lf 1335431) (lf 62126769446929) (lf 6241820693) (lf 3260741)) (node (lf 113810124955783) (lf 136901614297269) (lf 193520556802128) (lf 11678122000)) (node (lf 10537361547) (lf 12953559217) (lf 139104396091597) (lf 15435874339)) (node (lf 1417385) (lf 15906480269) (lf 8389566573) (lf 16912449603))) (node (node (lf 10134610055) (lf 63225878470707) (lf 118761685926086) (lf 3342675)) (node (lf 5570453523) (lf 12685107379) (lf 57731273252903) (lf 102264782405656)) (node (lf 12684861595) (lf 47834057990151) (lf 1990771) (lf 15436464230)) (node (lf 127004935774343) (lf 53331750412361) (lf 3285391) (lf 131956428636256))) (node (node (lf 110512261177481) (lf 4094107701) (lf 136903762043093) (lf 3309923)) (node (lf 30238650343447) (lf 68723839311925) (lf 108807751456828358694338600) (lf 117658213859356)) (node (lf 10671546511) (lf 1035945575462789254) (lf 68727597867093) (lf 136351656640566)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3359007) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 12416639155) (lf 9150593986187708924056) (lf 3342709)) (node (lf 1253401) (lf 1581243) (lf 15906463915) (lf 131951999451166)) (node (lf 864778000343957648) (lf 13893214411) (lf 1693419988130267224) (lf 117660629778496)) (node (lf 12685025453) (lf 12470512450370236071954) (lf 3424567) (lf 12685025453)))) (node (node (node (lf 89070240874630) (lf 132503030849681) (lf 16443449557) (lf 3342663)) (node (lf 7600842271574514024582) (lf 136901614280857) (lf 13060808269526108487714) (lf 9664225296)) (node (lf 12550660251) (lf 680003) (lf 1974385) (lf 16643981347)) (node (lf 1876141) (lf 12322785372643846045710) (lf 8389369917) (lf 131955220676686))) (node (node (lf 13355901063) (lf 133603213615283) (lf 1777753) (lf 3490135)) (node (lf 10403111059) (lf 12550824107) (lf 128108608643271) (lf 117657945423896)) (node (lf 1302559) (lf 127007486189767) (lf 7718199347) (lf 16912859260)) (node (lf 6715398561535624495238) (lf 62127843434513) (lf 3449251) (lf 16241279077))) (node (node (lf 2885804043) (lf 12148170901) (lf 136903762043081) (lf 3457383)) (node (lf 30238650327059) (lf 95509714816837451367415836) (lf 132506789404841) (lf 10940039198)) (node (lf 15100797081) (lf 14027399367) (lf 136905641320629) (lf 113262180548666)) (node (lf 12550774955) (lf 132506252353737) (lf 3522847) (lf 12550774955))) (node (node (lf 43431850270731) (lf 12416639127) (lf 1654938) (lf 3449251)) (node (lf 12416393353) (lf 1532087) (lf 15839346858) (lf 1425443)) (node (lf 352291) (lf 1695947) (lf 136905641238745) (lf 126456722931776)) (node (lf 11879702699) (lf 16309199059) (lf 3359035) (lf 11879702699)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 48934106488855) (lf 3342667)) (node (lf 114908697059465) (lf 7084382990303170461848) (lf 860261) (lf 15369109520)) (node (lf 1286173) (lf 1679561) (lf 1657386792527724592) (lf 12483674170)) (node (lf 56628540153895) (lf 114912858300615) (lf 139104597409980) (lf 123159664394326))) (node (node (lf 9740205152083657170950) (lf 133603213598867) (lf 66526963769431) (lf 3375457)) (node (lf 14161240211) (lf 846779546229620890) (lf 127558852821158) (lf 138548666662936)) (node (lf 157232243326990) (lf 127007083520135) (lf 133605898215603) (lf 113261912113206)) (node (lf 3825606697) (lf 123709085573325) (lf 3383707) (lf 16912449637))) (node (node (lf 11476787339) (lf 12685058197) (lf 123709622493337) (lf 3244397)) (node (lf 47832447049751) (lf 139100906021037) (lf 136905372803241) (lf 105563719991326)) (node (lf 12953297049) (lf 15638077641) (lf 139104933028053) (lf 15369453626)) (node (lf 12550758539) (lf 8855446076609906966728) (lf 3309861) (lf 12550758539))) (node (node (lf 96216999387275) (lf 35737953558581) (lf 53332555767837) (lf 3187075)) (node (lf 17044376608787) (lf 1499295) (lf 68727060930637) (lf 12482723875)) (node (lf 1400995) (lf 1679437) (lf 136905573990584) (lf 138551351017536)) (node (lf 11745452175) (lf 14430134419) (lf 3408193) (lf 11745452175))))) (node (node (node (node (lf 9518817198302440800262) (lf 62126769446957) (lf 5973385299) (lf 3547567)) (node (lf 113810124955787) (lf 66524816023605) (lf 1843297) (lf 3383707)) (node (lf 10404224881745549475850) (lf 175926223011896) (lf 16980484301) (lf 13825761358)) (node (lf 1384611) (lf 14027432139) (lf 942139) (lf 16107044931))) (node (node (lf 10134560903) (lf 32439284441139) (lf 1540278906820018198) (lf 3539279)) (node (lf 1812111379) (lf 4094124059) (lf 1941733) (lf 86871619387416)) (node (lf 10478164998020038606860) (lf 1630279) (lf 132506990739632) (lf 15033811040)) (node (lf 96218610196615) (lf 1712209) (lf 3162371) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 8929061901273685835922) (lf 66526963769417) (lf 3514795)) (node (lf 954862087519248530) (lf 68723839311931) (lf 66528037642343) (lf 102265050841116)) (node (lf 1302679) (lf 1035945575865450695) (lf 2007157) (lf 126456051843126)) (node (lf 12416589993) (lf 114912858284177) (lf 3522841) (lf 138553901154406))) (node (node (lf 112711552835723) (lf 1396146674501828630) (lf 136903761928345) (lf 3482023)) (node (lf 118208171532423) (lf 139100905971869) (lf 9150666052578913616040) (lf 10604027934)) (node (lf 15100747921) (lf 1663051) (lf 9298262528114529304756) (lf 138550948364346)) (node (lf 12684992683) (lf 63227757764691) (lf 3277107) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 132503030849709) (lf 14564368595) (lf 3293509)) (node (lf 113811198697607) (lf 136901614297257) (lf 193520556769360) (lf 100065222246416)) (node (lf 12550643867) (lf 1581233) (lf 139104396091565) (lf 16107044899)) (node (lf 1482921) (lf 1062963875027697804) (lf 8389566557) (lf 117661569302606))) (node (node (lf 11208351879) (lf 63225610002451) (lf 118761685926038) (lf 3359063)) (node (lf 10403094675) (lf 12685107371) (lf 1612345848116297798) (lf 105563317338136)) (node (lf 12684861589) (lf 98531217785703672605851654) (lf 7852679267) (lf 16107552880)) (node (lf 127005875364007) (lf 62127843434569) (lf 3293443) (lf 133055940280416))) (node (node (lf 110512261243017) (lf 7852204085) (lf 119311441764505) (lf 3342691)) (node (lf 47830836387863) (lf 35738221912093) (lf 108807751488355205353373736) (lf 133051376877596)) (node (lf 10671595665) (lf 1646665) (lf 112434676543674628493180980) (lf 138550679928886)) (node (lf 1400875) (lf 132506252353741) (lf 3440927) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 101717107957927) (lf 14161633435) (lf 3252619)) (node (lf 48929945346057) (lf 1581239) (lf 15235375275) (lf 133051511095326)) (node (lf 1008911880251736208) (lf 13893214411) (lf 1693419988130267192) (lf 123158187999296)) (node (lf 15906250925) (lf 14430150867) (lf 3473719) (lf 15906250925)))) (node (node (node (lf 1105927) (lf 132504104607917) (lf 16443416725) (lf 3162443)) (node (lf 44533509398537) (lf 136902151184553) (lf 16309346531) (lf 113259361976336)) (node (lf 12550627475) (lf 811075) (lf 62129454063665) (lf 16644333688)) (node (lf 1876149) (lf 1504246261309063182) (lf 14020088509751603462204) (lf 133054732320846))) (node (node (lf 13356032135) (lf 133602810945683) (lf 53332287348821) (lf 3539287)) (node (lf 12013723795) (lf 12550824091) (lf 128108608643239) (lf 15369175064)) (node (lf 17044242358287) (lf 113812943986823) (lf 134706483716307) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 62128917192781) (lf 3482023) (lf 16242221170))) (node (node (lf 5033287691) (lf 16443154611) (lf 119311441666201) (lf 3506535)) (node (lf 47830836371475) (lf 106115557187741) (lf 136904835915977) (lf 11678236702)) (node (lf 15100797073) (lf 14564270279) (lf 139104664576213) (lf 117660227125306)) (node (lf 11611234443) (lf 123709085524113) (lf 3178789) (lf 11611234443))) (node (node (lf 43432789811215) (lf 12282388647) (lf 14094516378) (lf 3473785)) (node (lf 14563877001) (lf 1532079) (lf 129757540335786) (lf 1425571)) (node (lf 417827) (lf 13893197963) (lf 136905641238713) (lf 131954281152576)) (node (lf 11879702695) (lf 14295916691) (lf 3277117) (lf 11879702695)))) (node (node (node (lf 4764852231) (lf 132504104607889) (lf 47834326425623) (lf 3359055)) (node (lf 14026940559) (lf 9150449853405433594024) (lf 893029) (lf 131951059927056)) (node (lf 33537051025429) (lf 1745097) (lf 1657386792259289136) (lf 12886327360)) (node (lf 56628540137479) (lf 114363102478534) (lf 16980541628) (lf 14362124374))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 53332287348761) (lf 3408225)) (node (lf 14161436819) (lf 1548349) (lf 1044962122311188646) (lf 86871887822876)) (node (lf 1288046537603203086) (lf 127008023109831) (lf 134156727894226) (lf 117659958689846)) (node (lf 7046897705) (lf 132505178595533) (lf 3326217) (lf 16913309820))) (node (node (lf 13624270987) (lf 16443220149) (lf 136903762026649) (lf 3342701)) (node (lf 118207768879251) (lf 139100906021021) (lf 132506789159081) (lf 10603749406)) (node (lf 15100780697) (lf 14027399305) (lf 139104933028021) (lf 126456320278586)) (node (lf 6862972516324592599178) (lf 8265082710607389065360) (lf 3326245) (lf 6862972516324592599178))) (node (node (lf 113809185431691) (lf 35737953558569) (lf 68725987057741) (lf 3219847)) (node (lf 17044376608779) (lf 1433759) (lf 13429788191944442740780) (lf 12483584058)) (node (lf 1466531) (lf 6241755211) (lf 1121530463204868280) (lf 13825065027)) (node (lf 11745419407) (lf 133605092909203) (lf 3440961) (lf 11745419407))))) (node (node (node (node (lf 1138823) (lf 35737416572945) (lf 7852433491) (lf 3178821)) (node (lf 113811198697611) (lf 66524816023593) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 10671595675) (lf 175926223011888) (lf 16980484269) (lf 14362001443)) (node (lf 1417379) (lf 15906480331) (lf 207816020082746) (lf 16241279043))) (node (node (lf 11208302727) (lf 63225610018867) (lf 119311441748167) (lf 3162451)) (node (lf 5570224147) (lf 3959840795) (lf 2007269) (lf 11678187544)) (node (lf 10537361557) (lf 47834058006599) (lf 132506990543024) (lf 1425509)) (node (lf 127005338443943) (lf 53331750412365) (lf 3187075) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 4094074931) (lf 66526963769369) (lf 3539297)) (node (lf 1237015) (lf 68723570860061) (lf 62129454243913) (lf 105563585773596)) (node (lf 10671579287) (lf 963883583378350214) (lf 68727597867123) (lf 131953610063926)) (node (lf 15637815465) (lf 132506252353743) (lf 3244315) (lf 133057014022256))) (node (node (lf 112711552868493) (lf 1396146674501730326) (lf 9150593986187843240136) (lf 3506545)) (node (lf 6715326495144419672198) (lf 139100905906333) (lf 15906660555) (lf 15369224222)) (node (lf 15101075609) (lf 43435877294091) (lf 9298276040562678857908) (lf 12885450816)) (node (lf 11611234445) (lf 47834460741651) (lf 3309875) (lf 11611234445)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 16443416787) (lf 3342661)) (node (lf 113811198828687) (lf 136901614297241) (lf 15101264080) (lf 102264245534736)) (node (lf 10671579283) (lf 581699) (lf 132507057627309) (lf 16241279011)) (node (lf 1876137) (lf 1695823) (lf 8389566525) (lf 123159127523406))) (node (node (lf 13355835527) (lf 92487031319405306755432466) (lf 118761685827734) (lf 3424599)) (node (lf 12013707411) (lf 12685107355) (lf 1612345848116068390) (lf 10201096216)) (node (lf 12684861581) (lf 98531217821732469624815622) (lf 7852679251) (lf 16241770610)) (node (lf 127005338427527) (lf 62128917192783) (lf 3326211) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 12416622771) (lf 123709622509769) (lf 3359079)) (node (lf 47830433718279) (lf 68723839311917) (lf 136905372803303) (lf 136349911810076)) (node (lf 15100797085) (lf 5973286983) (lf 139104933028083) (lf 105565599039546)) (node (lf 1342096881098178570) (lf 123709085556881) (lf 3473695) (lf 138554706460786))) (node (node (lf 1171471) (lf 101717107957911) (lf 1720522) (lf 3375481)) (node (lf 10330573028832560988180) (lf 1581231) (lf 15839543498) (lf 136350046027806)) (node (lf 1008911880251703440) (lf 1679563) (lf 1693419988130136120) (lf 12885729344)) (node (lf 15906349229) (lf 133605092925651) (lf 3506487) (lf 15906349229)))) (node (node (node (lf 1006706695) (lf 132503030833297) (lf 1098997070630109332) (lf 3244363)) (node (lf 10035389090457605750796) (lf 136902151184537) (lf 1089997568963535010) (lf 117657408552976)) (node (lf 12550627467) (lf 696397) (lf 1657386792527921232) (lf 16912769148)) (node (lf 1026919682631073954) (lf 1504246261309030414) (lf 139104664527037) (lf 136353267253326))) (node (node (lf 7305658333200028598407) (lf 133603213631667) (lf 66526426882133) (lf 3244381)) (node (lf 14161207443) (lf 12550758555) (lf 128108608413863) (lf 133051108442136)) (node (lf 157232243359766) (lf 127008023060679) (lf 134706483716275) (lf 105565330604086)) (node (lf 1384489) (lf 62128917192777) (lf 3514795) (lf 16643981413))) (node (node (lf 13624254603) (lf 12685090997) (lf 136903762043033) (lf 3211625)) (node (lf 30238650327047) (lf 139101174472891) (lf 136904835915945) (lf 100066161770526)) (node (lf 15101075615) (lf 15638012103) (lf 139104664576181) (lf 123157785346106)) (node (lf 12550791339) (lf 132505178546321) (lf 3195173) (lf 12550791339))) (node (node (lf 43432789794827) (lf 828762948696850582) (lf 14094516378) (lf 3506553)) (node (lf 7969822186296669536392) (lf 1532063) (lf 15168258218) (lf 12214255651)) (node (lf 811043) (lf 13893197963) (lf 136905574121688) (lf 133053792796736)) (node (lf 11745452199) (lf 133604958691475) (lf 3350935) (lf 11745452199)))) (node (node (node (lf 4764917767) (lf 7084346957107568115856) (lf 1540279456911474758) (lf 3440975)) (node (lf 11879456909) (lf 1531963) (lf 958565) (lf 133050571571216)) (node (lf 33537051025421) (lf 1745101) (lf 132507057856721) (lf 1425475)) (node (lf 10846928731713944436742) (lf 114363102478478) (lf 16980476092) (lf 15369683030))) (node (node (lf 92918464454791) (lf 8929061901273753084066) (lf 66526426882121) (lf 3440993)) (node (lf 10182981059645284720658) (lf 35738222026805) (lf 127558852591782) (lf 10940022812)) (node (lf 10671579287) (lf 118211393151111) (lf 134156727894194) (lf 123157516910646)) (node (lf 11879653543) (lf 114912858316945) (lf 3522833) (lf 131956831289446))) (node (node (lf 11476885643) (lf 16443154581) (lf 136904298930377) (lf 3285391)) (node (lf 87421443301511) (lf 139101174472885) (lf 136904835670185) (lf 113260301500446)) (node (lf 12953297041) (lf 15638143177) (lf 139104664330421) (lf 131953878499386)) (node (lf 3020251149) (lf 8855378520966094717072) (lf 3309863) (lf 3020251149))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 53332555702301) (lf 3342715)) (node (lf 32437673631771) (lf 864793395251757214) (lf 16980517101) (lf 12885426211)) (node (lf 1859747) (lf 7315497035) (lf 136904768684216) (lf 14362001475)) (node (lf 792729753094504590) (lf 16309182611) (lf 3473729) (lf 792729753094504590))))) (node (node (node (node (lf 1204359) (lf 62126769446953) (lf 6241853525) (lf 3227973)) (node (lf 96217938911367) (lf 66524816023577) (lf 193520556802136) (lf 10939924496)) (node (lf 10537361555) (lf 175926222979120) (lf 15906480301) (lf 14362632278)) (node (lf 1482915) (lf 15906513101) (lf 2072701) (lf 16643981379))) (node (node (lf 13355786375) (lf 32439284424723) (lf 118211661586583) (lf 3277139)) (node (lf 3422773267) (lf 11584825526706189451290) (lf 1892455) (lf 100065759117336)) (node (lf 10537361549) (lf 56630687948871) (lf 132506722107568) (lf 1876142)) (node (lf 127005875314855) (lf 62127843434573) (lf 3227907) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 7852171315) (lf 123709622509781) (lf 3162467)) (node (lf 17044108140563) (lf 35738221977629) (lf 62129454243881) (lf 10469531676)) (node (lf 10671579279) (lf 1035941177416278150) (lf 66528306159701) (lf 133053121708086)) (node (lf 15637881001) (lf 123709085573265) (lf 3391773) (lf 136355548954736))) (node (node (lf 112711552966797) (lf 1396146124410372118) (lf 8265118743802991411352) (lf 3539313)) (node (lf 7896026205551422750854) (lf 7084401006900703232156) (lf 15906660523) (lf 126454441230366)) (node (lf 15101075601) (lf 1486229663507824650) (lf 2039929) (lf 113262583201856)) (node (lf 15906218155) (lf 63227757748243) (lf 3359031) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 14295916693) (lf 3162439)) (node (lf 6420178585566483398790) (lf 136902151184565) (lf 1859683) (lf 105562780467216)) (node (lf 10671579275) (lf 614467) (lf 9298240007367613317292) (lf 16241680498)) (node (lf 1482925) (lf 1504246261309063238) (lf 8389501021) (lf 15369617486))) (node (node (lf 11208417415) (lf 133602945179827) (lf 118211594469526) (lf 3473751)) (node (lf 14161191059) (lf 103916399583387) (lf 1612345298024710182) (lf 113259898847256)) (node (lf 846763051944411276) (lf 118211393167559) (lf 7852679219) (lf 16644423800)) (node (lf 127005875298439) (lf 53331750412305) (lf 3350935) (lf 138553498501216))) (node (node (lf 1812062219) (lf 12685058227) (lf 136904298930391) (lf 3424615)) (node (lf 47832447000599) (lf 68723839311901) (lf 132506789404873) (lf 138548935098396)) (node (lf 10671562897) (lf 7047159881) (lf 136905641320661) (lf 12482797626)) (node (lf 11745468587) (lf 132505178579089) (lf 3490079) (lf 138555109113976))) (node (node (lf 17043571204107) (lf 12416639143) (lf 1720474) (lf 3424633)) (node (lf 10330573028832560988168) (lf 1581215) (lf 15839543466) (lf 138549069316126)) (node (lf 319523) (lf 13758980235) (lf 1693419987324829752) (lf 15369502784)) (node (lf 15906218125) (lf 118211795902611) (lf 3522871) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 132504104607913) (lf 1761367) (lf 3293515)) (node (lf 10035389090457605750792) (lf 136901614182553) (lf 827491) (lf 123154966773776)) (node (lf 6862900449933387776138) (lf 11953940565911115726914) (lf 1657386792527921200) (lf 12215238710)) (node (lf 1368103) (lf 1504245711217672206) (lf 16980541676) (lf 138552290541646))) (node (node (lf 9740205152083120300038) (lf 133602945163411) (lf 53332287348809) (lf 3318163)) (node (lf 12013756563) (lf 102816351084699) (lf 127558852821190) (lf 136349643374616)) (node (lf 157232243359758) (lf 118210990497927) (lf 134706483585203) (lf 12214362166)) (node (lf 7046766631) (lf 62128917192721) (lf 3547567) (lf 16644874360))) (node (node (lf 10403045515) (lf 16443187381) (lf 136904298930389) (lf 3342697)) (node (lf 47830836371463) (lf 139100906021045) (lf 136905372803273) (lf 102265185058846)) (node (lf 10537345169) (lf 14564335817) (lf 134706483601589) (lf 12483076154)) (node (lf 11745452171) (lf 132506252353681) (lf 3260709) (lf 11745452171))) (node (node (lf 43432789794823) (lf 1515577) (lf 68725987057749) (lf 3539321)) (node (lf 1269787) (lf 1499311) (lf 1941613) (lf 12215148598)) (node (lf 1368227) (lf 1663115) (lf 136905574121656) (lf 136352327729216)) (node (lf 96218744414351) (lf 16309215443) (lf 3375425) (lf 96218744414351)))) (node (node (node (lf 4765048839) (lf 8855301943827363070096) (lf 1540279456911474710) (lf 3457359)) (node (lf 7674638247921714299016) (lf 33539064487963) (lf 1876195) (lf 136349106503696)) (node (lf 51131384569883) (lf 1876173) (lf 132507057856689) (lf 13825851470)) (node (lf 10847144904496058220550) (lf 114363102445710) (lf 139104597409980) (lf 126458199326806))) (node (node (lf 110510650499207) (lf 8929043885775664726162) (lf 66526426882073) (lf 3473761)) (node (lf 117110136348821) (lf 35738222026797) (lf 127008761233574) (lf 11678220316)) (node (lf 10671579279) (lf 127007486173319) (lf 134156727763122) (lf 12214640694)) (node (lf 12416524455) (lf 123709085573321) (lf 3178773) (lf 133056342933606))) (node (node (lf 13624369291) (lf 1499191) (lf 123709622395033) (lf 3375473)) (node (lf 100615582834823) (lf 139101174472877) (lf 8855486620552901755048) (lf 117658348077086)) (node (lf 15100780689) (lf 15638012041) (lf 9298276040563618513076) (lf 133053390143546)) (node (lf 7315267629) (lf 8855446076609772716176) (lf 3326247) (lf 7315267629))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 68725987057693) (lf 3391869)) (node (lf 32437673615379) (lf 35738222010417) (lf 16175177933) (lf 12886237248)) (node (lf 434221) (lf 6241787981) (lf 1024115) (lf 15033172035)) (node (lf 1450033) (lf 1089988771796639890) (lf 3506497) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ea3e8c3f70851 0x82438d47d38936 0xe3a3ebc6890fab 0xd5c19047d9875a) (w 0xe841a8839c8fb7 0x1f7e3eb851a8fbb 0x17223f0c6830c99 0x1f8e2fb85c98d06)) (q (w 0x1a0c2fb47e5826a 0x23e02c808e8fcf 0x1fa604083bd0739 0x17fa3f5c5b70c01) (w 0x1fb62e783070b6a 0x17ec3f7c6710cdd 0x11a23f9c56b0fe3 0x124c25b446986ae))) (q (q (w 0x114e22983208feb 0x1fde33786710c79 0x1fee2b687f98916 0x18e23fec4c30ad1) (w 0x200609c87ff8b92 0x15b2401c6830cd9 0x122a337c5b10cde 0x1f8433648058ffe)) (q (w 0x17c634185f0900f 0x202637483b70d09 0x4d2328c5b30ca1 0xdc4236480b900a) (w 0x203e0e084e2901b 0xe7a408c3f708d9 0xe0c3ed48138052 0x197a40ac39f0fb7)))) (q (q (q (w 0xf0c19048178d06 0x16dc2e84819877a 0x181c33586589037 0x13b227dc31709f6) (w 0xc8c1d046598a66 0x207e191839e903b 0x1b5a410c3230839 0x122a411c6d303aa)) (q (w 0x3842164825876e 0x205640a83a0904f 0x423efc4c30fbd 0x982414c17b0472) (w 0xd5c216426184fe 0x205c326482b86a2 0xeec190464d8a2a 0x4e2416c351068e))) (q (q (w 0x93411d482f8192 0x78c0f385989063 0x20d627e85209067 0x13b241bc4550af9) (w 0x1f8c09c483989fa 0xb4c3b1483b860a 0xb6c3a642d38ef2 0x1b4a169c2d305c2)) (q (w 0x1902177c2ef05da 0x20fe2ff883d8c86 0x1882420c6630c3d 0x16c42f446218c86) (w 0x17a63ff84888b63 0x1ffe08381090021 0x42421c10b0df6 0x1bfc00848458e2a))))) (q (q (q (q (w 0x1bee37d80108dff 0x11c2423c33b0735 0x112c229484986d2 0x212e1dc832088a7) (w 0x179a426c76f0ece 0x1fc42b645e78d06 0x21463f58304909f 0x17b2429c5e70bed)) (q (w 0x16d62e782650b6a 0x173e25184a50b2d 0x172c42ac6710c59 0x18aa42cc42110af) (w 0x2176336885b8d06 0x199a42fc5b10b95 0x16de300851b0b6e 0x42300c0b101cd))) (q (q (w 0x215430e46f78dee 0x1cec13f87a490c3 0x10e43a448638ed2 0x18e2432c73d0e76) (w 0x1224210886790b6 0x19fe340867e90d3 0x1eb23f3c7e70c55 0x21ae39e876b04fe)) (q (w 0x175c11685a90bc5 0x1e7438381948b53 0x1c1e30283168bc7 0x1c563dd87150329) (w 0x16be0c085af0bb5 0x11ba2edc61b0729 0x15342bc47bb816a 0x18e42dc85da90db)))) (q (q (q (w 0x176e2a6853c8b73 0x13ba437c05d0021 0x1a0c30d48718926 0x173243ac63910e7) (w 0x21e61ca88779082 0x4e243dc6510c5d 0x21e6369871f10f2 0x1c8443ec8590271)) (q (w 0x6ac25e487f8da6 0x1bac11a86d69103 0x220e377857f0b02 0x221616182c10d9d) (w 0x221e36582c10ebd 0x222635f82cf0e61 0x423f6c7ed0271 0x1c0c008488b8de6))) (q (q (w 0x127c252853a8e07 0x20b64168526911b 0xfbe22583ef0855 0x112e0de81c10a4d) (w 0x1494291835909c1 0x12842528576911f 0xd5c1ae85269123 0x22562d986609127)) (q (w 0x1cba44bc05f09e1 0x13c244cc7210872 0x143a44dc1e303da 0xf7a44ec4a3070e) (w 0xc821efc31b063a 0x19e42d1489f87d6 0x60400185d31143 0x2296260856a9147)))))) (q (q (q (q (q (w 0x15b22a3c5470ad9 0x168c00148a7888a 0xd441a445a38b4a 0x1ada2d2c3a1073a) (w 0x1c6a454c27d04fe 0x11ba455c71704fe 0x22c0ed48ad8222 0x1ffe02c810b0ffe)) (q (w 0x13b2457c3c10641 0xa0445348b1891e 0x5f424f8494914f 0x17402f84f4892b) (w 0x22d61b883a09167 0x148c292835907b5 0x16402d84f4916f 0x22ee27e84ee9173))) (q (q (w 0x17f240bc8170c35 0x150c2cb45b38b66 0x16ce2d98660917b 0x230628c88bf860e) (w 0x230e2a182bb0b35 0x1b62462c4fd0b2d 0x214c13148c784fe 0x13dc45e48538606)) (q (w 0x167412d8596917b 0x232e1f8846c9193 0x12ea466c40d07fd 0x83404f44bb834a) (w 0x234627b859c919f 0x184a312c6790c49 0xf1424646138cf2 0x224046888a91a7)))) (q (q (q (w 0x23561b88474811b 0x197a46bc5590b35 0xa043bb48d990b6 0x23761fb847491b7) (w 0xe82327c6710c9d 0xefc42648df8676 0xb14362484d8ece 0xbc019842e858b)) (q (w 0x238e058842a91c3 0x138230dc8030c35 0x13862908525038a 0xc82401c4110641) (w 0xb9a472c447089a 0xcf421748e783d2 0xe0c1a8832091d3 0xc82475c48d085a))) (q (q (w 0x2241d048ed88ba 0x15f412b856291df 0x93c17345638aea 0x23ce21f856c91e3) (w 0x15d42bc81c709bd 0x212e1df884a91eb 0x181247bc5b104c5 0x228618b80031142)) (q (w 0x89e11182271145 0xc820c1c1830021 0x13042bb48a387a2 0x23ee208859691f3) (w 0xc8247ec40b08d9 0x1992024c18d0092 0xfdc21548ff8c86 0x240e1b684709203))))) (q (q (q (q (w 0x11ba413c453104d 0xdc41cd490587e2 0x13742288574920f 0x15d40e385789213) (w 0x10bc1a9842a838f 0x16a62d481809217 0x107a123c2470a5e 0x14ea486c13510ae)) (q (w 0x4d2487c59709ca 0xd4425e49118196 0x124c29d491386b2 0x213e4278302922b) (w 0x123448bc15f07b9 0x15a248cc31d0636 0x12dc29d84c10a86 0x247610b85229237))) (q (q (w 0x122a48fc4cd0a4d 0x2486210886790ce 0x12bc25584c70339 0x117c22c8320898f) (w 0x7fc26085269247 0x249614383070ade 0x228a476c45711d9 0x201409b48a38796)) (q (w 0x249e03983af100b 0x15ba494c0fd0269 0x24ae26184450ff2 0x2444065843b10b1) (w 0x24be19d842e925b 0x24c602f80570739 0x13b2499c7d7060d 0x23fc32049358a06)))) (q (q (q (w 0x13141da851491ff 0x15fc1fb872c876b 0x24de1bb84f4898b 0x24e62458875071d) (w 0x4d442fc85f04c5 0x24f642b81389277 0xeb428a493f883e 0x216642c81349283)) (q (w 0x134425c494381b2 0x251e1d4848a928b 0x14524a4c5810e31 0xc5a47fc48711fe) (w 0x3dc09a460d8c1a 0x143c0d489449297 0xcc25c4945832a 0x253e143871a929b))) (q (q (w 0x130c25588070add 0x12aa403c7290e56 0x14742ba464d8c9a 0x1c6c161871892a3) (w 0x255606c813892a7 0x18c24abc0cf1241 0x76441449598c86 0x1cc06c887892b7)) (q (w 0x5441d186890da6 0x257638f848d02c6 0x1a922f7c6030bdd 0xc4215495f92ba) (w 0xe8c1cd49618852 0xe74016839a92c7 0xcf401483a092cb 0xbd44a9496791d2))))))) (q (q (q (q (q (q (w 0x254a4b4c6d305de 0xacc4a4495385d6 0x213a4b5c7310567 0x154c4b5496d9112) (w 0x139429d8541120a 0xadc0ed496b88da 0x10c421f895e92df 0x25841a3842892bf)) (q (w 0x25ce1d6848892e3 0xd261cd89650691 0x11b24b7c05d12dd 0x25ac1908975870a) (w 0xedc244496b8e4e 0x198c31f848892ef 0x236420e49798cc2 0x23661d683270a2a))) (q (q (w 0x1984331863f0915 0x219c20e46618a2a 0x4d24bec3ad12f7 0x1744263897f81b2) (w 0x191432186030ca6 0x4c23f84890c82 0x42c00886d30d7e 0x160438c81150222)) (q (w 0x18dc32485dd0922 0x10dc21983170c16 0x1c7c1d6832712fa 0x1bcc378871d0692) (w 0xff41f085290e4a 0xde41fb87210e52 0x3dc27f872b070e 0x140c398838508e2)))) (q (q (q (w 0x1c9c4b583f10642 0xe1c24644c78e46 0x17461f6844f0642 0x244438c81110da5) (w 0x172c23880f70b02 0x23d2316c62d0ce2 0x190619088ed081a 0x1c7c193862d0839)) (q (w 0x10c423086a50692 0x140c1c38731091a 0x1c841f08641070a 0x1c9c4b584c70ba2) (w 0x254424645d18e52 0x13fc19088ed081a 0x131c4b587270ba2 0x18b60b186a48ba3))) (q (q (w 0xc5c32386790c09 0xeac2a484910c0b 0x194c28a87fd0956 0x1a0c321865f0cda) (w 0x130c20e862b0c62 0x124432643ab864e 0x1a2431b83b10c92 0xc5c35281630c16)) (q (w 0xeac21e8435087e 0x1c841a4871f064e 0x140c1c38731098a 0x1bc438e8379070a) (w 0xf8427b85290e4a 0x1cac26184c712d6 0xeae39485d10e5e 0xeac263c3f10641))))) (q (q (q (q (w 0x131a1d5c96b0e4e 0x1c9c1d585d189fe 0x130c25543ab92d6 0x12e40df857c8c17) (w 0x141c0ca462b89aa 0x18c620685510642 0x190626a81a70971 0x190e2a8822f0a79)) (q (w 0x6a41fe886f08e1 0x13541c284b909ea 0x1bcc20686310642 0xeac249896b0e4e) (w 0x13d44b784708353 0xfc419083850a0e 0x6a429e86318926 0x1c9c4b583ab0926))) (q (q (w 0x181c18b41a98de6 0x12e401983448c0f 0x12fa326c4b70c8f 0x203c25f4683867e) (w 0x138c4a6480f896e 0x159402e818b0022 0x140c29e84f508e2 0xff41908631070a)) (q (w 0x1bcc0d4880f07e2 0xeac249896b0e4e 0xeae26685748353 0x25ac39385d10351) (w 0xa040b286a48353 0xc0a2e8c7171156 0x15342cb46319112 0x21be1b184f08de7)))) (q (q (q (w 0x11b24a6c2b51291 0x1c9c190896b86da 0x25f61b5834892df 0x26062a8822f0a7d) (w 0x260e21080cb0d49 0x14ec2a082530ac9 0x261e1438302930b 0xc124c4c8ab0605)) (q (w 0x77c27d45b38b66 0x26363fb85689317 0x12ac25781b70995 0x132e43a8488836f) (w 0x187c33185cd026d 0x198e03983950c3f 0x1c6a2dcc5b90915 0xacc237498f860a))) (q (q (w 0x264615b89488567 0x1bcc159c2b30e61 0x25bc2a7853f0352 0x265606589209327) (w 0x1ff24cbc0d904c5 0x24e230dc7d90c36 0x186c39584e10746 0x25c43908899064e)) (q (w 0x11b41b183710e3e 0x264c39781a90e4e 0x25bc20885430e52 0x25c41cc846c9333) (w 0x25b24cdc48d0852 0x1a9438d843f050e 0x24641ee816302ce 0x1c5a4b6c48d063a)))))) (q (q (q (q (q (w 0xbd4085816912ba 0x1c6423782e905e2 0xc9c4b683d70b02 0x266c390880d0e3e) (w 0x1cbc4cc8723091a 0x10442a187291326 0x5a64b785530e62 0x14fc0d485970565)) (q (w 0x182c395416982d2 0x202c36942b38e52 0x154c2cb495d81c6 0x25be06c871692db) (w 0x11ba4c9c3270fb1 0x15042a987311322 0xdb419049918a76 0x13b439389911333))) (q (q (w 0x6a40b488710926 0x264619d842882d3 0x1f7a4cdc4cd0a41 0x217420e499d82ca) (w 0x2686143884e933f 0x1a224d1c073026d 0x5ec12049a580e6 0x6c60bb81b08483)) (q (w 0x8fa2b0c4a50ac1 0x5e40ed423f82f6 0x6ce0bb81b283b7 0x157a121c17b0485) (w 0x5ec11e455f894a 0x8ee0bd823a847b 0x137a2b2c4a50ac9 0x128427144df8942)))) (q (q (q (w 0x143e251850e89c7 0x232418c17b1061 0x5c40e640838106 0x5c624e854a811b) (w 0xd9a0e6c30d0659 0x1264264432d861e 0x8b60b9822c86cf 0xfa20cec16f0339)) (q (w 0x5bc0cf43e98622 0xcae186832a833f 0xfba248c1750921 0x5e43ff40db81b6) (w 0x91e24e824687df 0x251224ec43b12ad 0x16ac00144c98012 0x16ae2d680028a97))) (q (q (w 0x602001c5a70005 0x17540c045a78ba6 0x174e2eb81808b5b 0xc5a0c0c5d90301) (w 0x19f42c243178c12 0x171e34085c68b0b 0x16f22e0c6710b81 0x180c2e145bd8c06)) (q (w 0x175633c860e8b87 0xa2d6c67b0b59 0x19ac30340038cd6 0x174e32e85d28baf) (w 0x185a18bc65d062d 0x18dc2a545d98c6e 0x16ee2fa85ba8a97 0x16aa2efc5f50bbd))))) (q (q (q (q (w 0x5dc00845ab8bea 0x61e0c3801082ef 0x420bec17d0021 0x5ec008417982f2) (w 0x6160c2801082f7 0x422fac7010021 0x1c3c00846038da2 0x182635e80108c0f)) (q (w 0x42307c7130021 0x240ca40118d0e 0x3600681948013 0x1242007c00f0329) (w 0x91a0cac4970626 0x17444b424782e6 0x125e25184c88923 0x131a264c87b0955))) (q (q (w 0x222a30bc1690e4e 0x1ff231bc39d00b2 0x2534238465d933e 0x165c398836d09e2) (w 0x6a41b684ed0a66 0x131a335c61702d2 0x131e0b4872706da 0x20c2338c49309da)) (q (w 0xbfc2b5426d84da 0x34004817a85ff 0x19ee14383068cf3 0x179233ec07310fd) (w 0x217420f45e58a96 0x198c36946818ada 0x1af62f782628d0f 0x1382368c861072d)))) (q (q (q (w 0x10342a047018a12 0x187c1cb470f8a7a 0x1ffe09b86d28e27 0x14620a0c14108dd) (w 0x225e1d183c70fae 0x25163eb88890609 0xe4a2d9c2c30b65 0x25361d183d7134a)) (q (w 0x20824abc8950a31 0x1fc42b7482187c2 0x14840ff84c1060e 0x24445499f8a4a) (w 0x12f24d2c00d001e 0x187c1c949a7832e 0x26a603983b10c3f 0x25be17782eb12dd))) (q (q (w 0x3dc4d5c3e108dd 0x24324d7c41f135b 0x1fac31849b18196 0x1a0606786808c63) (w 0x1c9c14782931349 0x26d63f183029367 0x24ea4dbc40d0b35 0x174438c80c90452)) (q (w 0xbac17486a50e2e 0x143a4dcc16505de 0x10b24ddc4f503ce 0x13dc28a49bd818a) (w 0x1a061408680937f 0x24fe21f80cb127d 0x270618188c30ad9 0x18cc42d87eb0cda)))))))) (q (q (q (q (q (q (q (w 0x271602d888a9387 0x11c24e3c37108e1 0x1b440f49c98222 0x225444b481f8842) (w 0xaec27b83050bfa 0x15fc398859b0b2e 0x1f5c1ee880d081a 0x1a940b281630e36)) (q (w 0x1cb43938321087e 0x222a44bc72b0cd6 0x272e21589610162 0x2736236846f00be) (w 0x274619089cf87d6 0x14b433749d38e4e 0x19be48889b10b96 0x107c31989c30c61))) (q (q (w 0x19bc07b846f07c2 0x1c6c35280cb050e 0x54c0b381630da6 0x1c9c19083dd1232) (w 0x1c8444b866b0e5a 0xe82318c48d13a6 0x3dc191813700da 0x172442d8471083a)) (q (w 0xaec18285f706e2 0x1b4c2bf87310b36 0x5940a8871b0fae 0x1cac40683e1078e) (w 0x275607b89c6878f 0x107c319881b1222 0xc8c45a49d78196 0x1cc44e1841d13b3)))) (q (q (q (w 0x20c38d82870afe 0x1a944eb86d302aa 0xf8420683f3078e 0x1c8444b8631101a) (w 0x1c9c190848d13a6 0x222a1e3c66b0e5a 0x18c6235893112ca 0x1cba44bc57f0e61)) (q (w 0x21044a643c7878e 0x253603981370b9a 0x2686352843f1341 0x25361eb894d0d11) (w 0x253436981511341 0x16742cb82bb0a86 0x1c6c2bf873109fa 0x11bc1b180f71372))) (q (q (w 0x1c7c335872d08da 0x24fa4d0c48d11a6 0x55435286d300e6 0x231439849b982ca) (w 0x15fc39649d38afe 0x268420689d293af 0x19ac39687270642 0x274e2c187189343)) (q (w 0x25344edc6d30222 0x11b4237836301ee 0x1c7c4d0872107d6 0xc841e388d3091a) (w 0x19ac396872f0e4e 0x166c16a89d2878f 0x276a469c57f0e62 0x253607b82870cde))))) (q (q (q (q (w 0x11bc4a688d30e35 0x104439086a50862 0xf1c223840b08b2 0x1cb439787270642) (w 0x9544d243c78cd6 0x15e42cb859b0a0a 0x234e3938559038e 0x11c24a6c0f708dd)) (q (w 0x225a4d0c36301ee 0xc841e3845711a6 0xf1e335872d0e4e 0x11b24edc5590b2d) (w 0x277e1f089dd86c6 0x1a922dbc5b7060d 0x56c38d87d70cf6 0x96c2ce467b82c2))) (q (q (w 0x278e12d856093c3 0x10ba33dc15f0cf5 0x278c2ce49e5805a 0x20f424549e38b2e) (w 0x26924f4c5ff13cf 0x27ae0f489a58e4e 0x228200dc01b0399 0xc0c38d49ed80ee)) (q (w 0x27c610a89a493df 0x12da4f9c8fb13c5 0xd4429049f5899e 0xd6429149f786aa) (w 0x6c1c749f98a4a 0x86c293401b8726 0x27f6249898493f7 0xca42108017072d)))) (q (q (q (w 0x27fe24984ec8653 0x5c62b7824b02e1 0x28062a983ed0a75 0x14f20b8c1710ad1) (w 0xdec1c74a038aaa 0x5c2d54a0586fe 0x281e1ca838f00a6 0x133c4fe88210fe9)) (q (w 0x2941f448218636 0x18a2504c41d0842 0x108405283e9140e 0x133c3fa40a5883a) (w 0x27dc3fa4a0b8352 0xdb44d2832109a2 0x27fc0f1825b0aa6 0x13f42ce859710e2))) (q (q (w 0xd2c18b4a0d8e4e 0x28241f0862702d2 0x1cb438e8725083a 0x189e19c888a862f) (w 0x1202507c7f507fa 0x272a240c5d70c6a 0x11bc1bb836d08a6 0x13b231ac72708da)) (q (w 0x284e27f8a1186da 0x23144f18411139d 0x14c1964a1589fa 0x122a50bc395071e) (w 0xe044c54a19875a 0x130c4c5c5150a36 0x27361fb89cc9437 0x19c250ec5af0cad)))))) (q (q (q (q (q (w 0x19c63fa8a0b099e 0x20fe181883f090d 0x1c9c4fe831b02d1 0x287e0f181da9417) (w 0x107a510c10911b9 0x17bc42d82630a62 0xe8c24586450c72 0x1c5c36980d9133e)) (q (w 0xbc417a871b1156 0x15fc39884fd05d2 0x16aa4cfc5830e32 0x206c306813700ea) (w 0x24e432280d3064a 0x11f4009848b1016 0x1afc369888b08f2 0x3dc08581110226))) (q (q (w 0x11b4237836306ee 0x288e378871d0e4a 0x28962c182f10e31 0x14bc26089a704c1) (w 0x1c5c455856d0ade 0xba438d8a25134f 0x18f43f786450bde 0x160c38c8a23090a)) (q (w 0x28964cf872b075a 0x289419189dd0fb1 0x288c242863910e6 0x1cac1d685830e32) (w 0xddc2384a25933e 0x269c38d4a27822a 0xba439782f1134f 0x28a639685830e32)))) (q (q (q (w 0x28a4515c32312f5 0xf843fc89e70bda 0x267c39583ad144a 0x1cb439787211132) (w 0x107429687fc944b 0x18e431e885b0fde 0x14ac32882b28a5b 0xf8420e865d0c5e)) (q (w 0xeb429684851446 0x1ca4193899f0e56 0x2264390872f144a 0x14ae39685830e32) (w 0x285c296ca070c31 0x6a40ec86268cbb 0x76624989ff09ea 0xdb41bb86270c2d))) (q (q (w 0x16041fe871903b2 0x19c450687311416 0x189e2c6830283b3 0x1fe44f3856d0bfe) (w 0xbc4174871b1156 0x143a3fcc5810e32 0x13d40d481e70632 0x1cc24f3c49313fe)) (q (w 0xeb444c872f0ff2 0x1fe629581d90e56 0x222c1398339097d 0x2dc12983770476) (w 0x1504237846d0a76 0x14f2506c49302d2 0x130413985690a86 0x107419187f5097e))))) (q (q (q (q (w 0x18e431e885b0fde 0x1fd2139c4930916 0x1fbc191856f0982 0x122c4e1863d083a) (w 0x9cc177871b1156 0x2896433841e9447 0x9cc38b8a2301b2 0x13d2139ca0d07c2)) (q (w 0x288e2388a0d80ba 0xeb41394a2986ee 0xc8c1f0891a84e7 0x18f4210841f0fde) (w 0x1b4c24589c301b2 0x1c5c17a871b1156 0x9cc24982f105d2 0x76439587f9075a))) (q (q (w 0x14ac44c87210e5e 0x12fc1aa84b883b3 0xab6156859c84e7 0x1fe6062881b0269) (w 0x27e42aa84db13e1 0x1cac27e88c5106a 0x24e434483a3075a 0x246e17c86d3124e)) (q (w 0x1cac48785430c35 0xd8c48d81688c37 0xb9c08282fc921f 0x27e42aa830903d2) (w 0x186c27e88c50b3a 0x11b4237836302d2 0x11bc23680f7121e 0x136c4f543098e52)))) (q (q (q (w 0x20d42ce89f90aaa 0xeb439584fd118a 0xc24398461b8746 0x1ca419387190b02) (w 0xbc44a187168613 0x11bc07b81110da6 0x7641848729064e 0x1cbc39088990a56)) (q (w 0x107420287fc8613 0x21cc42d87ef014a 0xeb424286390c7a 0x11fc2434405864e) (w 0x246e08586bf121f 0x1c6c45586270ad9 0x216c33686330fd6 0x14040ae806a8c4f))) (q (q (w 0x189c10d89f9013e 0xe8c1d78689007e 0xe3c30b872b00da 0xd8c1b68993072e) (w 0x289c445847105e2 0x210429583fd0e5e 0x160438c891b0c5e 0x107442a863d0e62)) (q (w 0x1ca4193830907c2 0xfe44c872103b2 0xd8c30b861b071d 0x86e19384711206) (w 0x186e27e86591189 0x176632485d9142d 0xeb42028195140a 0x11ac30d872b0566))))))) (q (q (q (q (q (q (w 0x14a4378871d0436 0x107431786511082 0x86e394832707c2 0xfa202c0751141) (w 0xc24295872f0436 0xfe39081d91132 0x202c19180c5085d 0x4441b186d31272)) (q (w 0x766237846d01ee 0x18f42f787ef134d 0x1c64178848b0c8a 0x1c641a082e90b06) (w 0x13dc330421b8b06 0x1ca426183ad13c6 0x222c10d872f0e56 0x1cbc0ec83f907d6))) (q (q (w 0x289c50a872b075a 0x15fc39885830e32 0x10b210dc03f0e5a 0xcdc21643098682) (w 0x1cc439385030642 0x289c44584310afe 0x14ae39685830e32 0xdb441383370641)) (q (w 0xc2424a852b09da 0xfe41f5888b01c2 0x10c422286a50c6a 0x160c38c8a270436) (w 0xfc39787270e5a 0x222c1d6895c8437 0x20d406280b10e56 0xd4c1ab835d085e)))) (q (q (q (w 0x10c42c0873102d2 0x18e448d452b81ee 0x20d409a87310b92 0xeb4217872b018a) (w 0x7641a9835706ba 0x3dc4e6843102d2 0xfdc23781110da6 0x11b402f852b0e32)) (q (w 0x86c1fb89cd08de 0x27dc214403f807e 0x1f4c18a817083b3 0x92c2d7865b0cd2) (w 0x1ff42b781df0372 0x18f444a87ef0a36 0x130c24288ff0c7e 0x6e62f4813482e3))) (q (q (w 0x77e1ab835d1069 0x5c20ecc4fd03b2 0xc0a10dc6f10e4a 0x2e41ff424b8fe6) (w 0xdb44b5852b88e2 0x117c4c145e9863a 0xc9c20e461b8862 0xce422581b08c4f)) (q (w 0x18d6249867104e6 0x1c6a324c3e10839 0x22244c34659928a 0x1c6c32c862d0cb7) (w 0x19a63fa87288c5b 0xf4c1ac83510fbe 0x18b2338c66b0746 0x1f9c210462d8cf6))))) (q (q (q (q (w 0x1a940ff80cf060e 0x12344af845f1126 0x1c5c335838d07a2 0x1cb4178872f0ba2) (w 0x19f233dc03f0e46 0x1a9434480d9087e 0x5540b281670da6 0x1ca4193867b0e36)) (q (w 0xf4417887170c6a 0x160438c87210e5e 0x1cc42bf872d0cd6 0x196a31ac03f0e46) (w 0x15bc35286770fd6 0x27f232dc43108be 0x19ee18d8727141e 0x19b4237885b0c91))) (q (q (w 0xa1c32d856f0216 0x1926218845f0d4a 0x44607b81110d0d 0x19ec338835d0919) (w 0x1f7a32dc66b0e5e 0x192424683a307a6 0x196c39483270986 0x15fc396866b0e42)) (q (w 0x18b42fe88950e36 0x289c39786350e56 0x160438c803f0e46 0x13e428a462d8e62) (w 0x282c39443a7874e 0x26e443c83e1064e 0x1a2406580730762 0x5940b386d30d4a)))) (q (q (q (w 0x18d4395862d02aa 0xe34390857f0e5a 0x1cc401f87230e5e 0xf441e583c68c5b) (w 0x275c39843d1891a 0x19ac22689cc8c6b 0xfc391862d0c6a 0x18d617487188c5b)) (q (w 0x18b4324c50313c5 0x14244f1465b863a 0x1c8c32d83c68ce3 0xbc42e8465b807e) (w 0x146433387eb060e 0x1c8c397871b0fae 0x1c6417485d1807e 0x1cac1d183d30b06))) (q (q (w 0x13dc39683d1091a 0xfc391862d13c6 0x19ba33dc65b0636 0x1742337c0cb135e) (w 0x1b4c0a986890762 0x1c6c14389c30cde 0xc6c31689e309ee 0x117c35285830e32)) (q (w 0x10c401f87230cb6 0xba4396872f0cf6 0x13f439585830e32 0xc6c396862d13c6) (w 0x274a337c7210cb6 0x18d22e8c72d0ba2 0x278c27b85d10b06 0x1cac1d1831b0e5a)))))) (q (q (q (q (q (w 0x113424683d307a2 0x1c8c32d862d0cde 0x3340ce45d1807e 0x12b42ef8207019e) (w 0x1f8432583070842 0x19b40ca87eb10b6 0xa1c2b788070cee 0x33639587290986)) (q (w 0x3320cec4cf1069 0xb644d240cd887e 0x18d646183028bbf 0x19ac31681df07a1) (w 0x196e01f87230ba2 0x55435280cd0e35 0x197c4ce40cd82a2 0xe5406588730d4a))) (q (q (w 0x334369807310f2 0xe343fa8729064e 0x196c39585290e5e 0x1a241a883590746) (w 0x1c8c2e8866b07a6 0xfc391848d007e 0x3344e68720819b 0x22f428c40cd8ba2)) (q (w 0x17f43f788950ada 0xec414383070bf6 0x554344871b0fae 0x59c4a7415382a6) (w 0x1cc33686890ade 0xc9c30d887f10b6 0x54c36980cb0986 0x18b432d872b0862)))) (q (q (q (w 0x1a9422687210e5e 0x174433580cd08be 0xd74334803f0e46 0x174433580cd06a6) (w 0xcdc071842c807f 0x3361bb889f1116 0x27e448e81ff131d 0x78c19089a509ae)) (q (w 0x15642ad82bb06da 0x23142ce84ed09de 0x1c1a0a9c72709fa 0x186e50b85d18c26) (w 0x264c21b832706f6 0x332316c407075a 0x11bc238890307f2 0x135c41a40cd8e4e))) (q (q (w 0x196e1d183ad0e56 0x12e425b80330361 0x19ee218848a8cdf 0x1b4c2c182f50e31) (w 0x102c3ed467d8e5a 0x15f4137866e8d0f 0x15da137c4b90c56 0x108a3e9c30704ee)) (q (w 0x13b21f3c3e701a6 0x135c19047df89fe 0xea41d284048fe7 0x10741c7839707c6) (w 0xca6193832907ce 0xf8e22884490641 0x141c202c05d03b5 0x10a2403c4ed09ea))))) (q (q (q (q (w 0xc84445833507f2 0x21e6393836d06ee 0x21fe23b84330909 0x224e25b83530c99) (w 0x118c44fc45b0641 0xf844a6897e9157 0x10cc03a89ec917b 0xc9c1f38329072e)) (q (w 0x1012194c3a50752 0x13fc29043e7856a 0x230e0e189a4880b 0x148c2ad857d03d2) (w 0x13f446284cd0b3a 0x14ae295846c928b 0xd04269802f0979 0xdb443c83210612))) (q (q (w 0x9544d248798e4e 0x141444d859c929b 0x156c14b89a49137 0x262c26085750afa) (w 0x101c21d84370d4a 0x1c7439284890916 0x140c190494f8b0e 0x1914428871a92bb)) (q (w 0xe8c4d2848b123a 0x156c15d81ff03d2 0x13342ce85230a42 0x214621884fd118a) (w 0xf9e44d83e709e9 0xc0a44dc2950af9 0x41c23742c38586 0x1884194838e923b)))) (q (q (q (w 0x1772194c32712b2 0xdb449a45dd8a96 0x141416c859c926b 0x156c16b859a92bf) (w 0x11c4089888a85af 0x1c8443c8341144e 0x1c5c25e8323093a 0xa5c14581bf0d4a)) (q (w 0xb5c4d284d50afa 0x251439583ad12be 0xca243cc03f11a6 0x54c27685ff06c6) (w 0x1bc438e872509fa 0x18fc4a74153807e 0x264c19488410cca 0xeb4378871d0e4a))) (q (q (w 0x1a9424e87168653 0x14aa24ec2970516 0x234c194894586c6 0x54c39587210e5a) (w 0x21e4394872d092a 0xfc391895f0e42 0x13ca194c7310e32 0x240c281859d055e)) (q (w 0xfe411f42af86da 0x272a11fc46f0572 0x289c274823f08d6 0x8fe39685830e32) (w 0x8fa1f3c3e708e1 0x1cb42bf87310b2a 0x167415584ee847f 0x15fc39883e7047e))))))))) (q (q (q (q (q (q (q (q (w 0xa2c39685830e32 0xabc19084dd0afa 0x269419489cf038e 0xfc393895f05ae) (w 0x160c38c8879092a 0x1c8c396857f0e62 0xabe24e89a4847f 0x26ba11fc23f0cf9)) (q (w 0x36431c880b10b6 0xeb417887170916 0xfc21888510e56 0x24d444f43298e42) (w 0xeb44ca86a508c6 0x125419381530e56 0x1c9c39083290e52 0x54e218803f0e5a))) (q (q (w 0xab648185030559 0xfc393815307c6 0x160c3988719047e 0x1cb4391867d0afe) (w 0xc6c1ac856282a7 0xe3c18d8944847f 0x1c842f48327078e 0x12762d586188653)) (q (w 0x1772066c13d0199 0x7c0cf822b00e2 0x98c194838f0726 0x17dc2f3887304ca) (w 0x1c5c3528307019e 0xa2c14b871b0fae 0x1bc438e82771366 0x6d41d183d10e56)))) (q (q (q (w 0x1c6416b895f134a 0xf4c34487210b06 0x14ac1b1803f091a 0x1cc42f483c70636) (w 0x15f40a9872d0afe 0x12342f483c706b2 0x1fb200fc153007e 0x1c6c3eb807180e6)) (q (w 0x33413b89b30da6 0x20ac2be8689018a 0xab41e3835907a6 0xf44246872b003e) (w 0x160c398871912be 0x54c01f872d0afe 0x23b422785e8803f 0xfc3938153003e))) (q (q (w 0x336172859c803f 0xa2c2be413d8a0a 0xc6c18e83c682a7 0xab62d9851a833f) (w 0xa5c35280cf0e2d 0x228c41a42d78516 0xf1e499871a8653 0xf4617182e51349)) (q (w 0x5a2202c8a30809 0x124c1a98893084a 0xd5421444f38fea 0x18ac337456382d2) (w 0x158e1fb85628b67 0x131e26984c713cd 0x1bca2eec3fd0a81 0x32409a467d8352))))) (q (q (q (q (w 0xfdc4ba83e29057 0xfdc228816890a3 0x12aa43cc01f007e 0x107431786511162) (w 0xdb44ff8729064e 0x5a40d4861707c2 0x10c4260835d113f 0x22c643c8721003e)) (q (w 0x1a944ca88ad0da5 0x22b6218816908c6 0x163c50b83b50ba1 0x264c242887f06f6) (w 0x215442088950c7a 0x22b41f0841d0c5e 0x1c941d685810e32 0xc9c21887230e3a))) (q (q (w 0xfc45884f30e52 0x21e4390838d003e 0x1c5c17c86d28ba3 0x118c35280cf0196) (w 0x107421083e102d2 0x15443e948ad8862 0x27ec10c871b134a 0x149c344850103fe)) (q (w 0x19ec1d183af0a42 0x18cc42a87eb0c7a 0xc9c2e8872b115a 0xfc1c684f30e52) (w 0x21e4390801f0e46 0x21fc05245d19162 0x17462e887308fa7 0x174401f84510cf9)))) (q (q (q (w 0x9541574879803e 0xc9c379859b0a0a 0x196c2bb84f30e52 0x21e4390867d06ba) (w 0xfc2a68723071a 0x1bca157c01f0ba2 0xa444d244f390a2 0xc8c19386688ba3)) (q (w 0x10741f2852c8cb7 0x21cc42d8317142e 0x21a447f863909f2 0xeb4378871d090a) (w 0x186c4bc83a68a5b 0xe9c30281948cd3 0x21cc327865f0956 0x10dc21986690c3a))) (q (q (w 0x131c39483270a5a 0x1c743928511075a 0x1c8426087310a52 0x17442bc43a78ac6) (w 0x13c429986a503a2 0x6a4509836d0876 0x135c30b889f02d2 0x158c39084c109b2)) (q (w 0x20f431687d28a5b 0x197c332887310b6 0x1ca42c783270a2a 0x1cac26383ad074e) (w 0x13042b187210a5a 0x14a4378871d0e4a 0xe9e39885810e32 0xc541f2849d0659)))))) (q (q (q (q (q (w 0x29420e8053002e 0x21cc42d87d9072a 0xeb424288690c72 0x1f5c0ab8888802f) (w 0x164c2be82950e36 0x19fc28c85750a86 0x1cc431f863b112a 0x1c9430d84f90912)) (q (w 0x1a942198437075a 0x14a432d80170876 0x2734390871d0de2 0xabc39183a70e62) (w 0xeb4265803f003e 0x74443740178e46 0x21cc4d2838f0a02 0x1214434863905ae))) (q (q (w 0x149c28088c285af 0x444344449d8a42 0x14d40f482150572 0x14040e884ef0a46) (w 0x10ec3528297134a 0x154424e83a305ae 0x5c39585750afa 0x1c644e687210cb6)) (q (w 0xabc1d387310b02 0x5e01f801f0e46 0xd8c1da89e70e51 0x210444a87d90c36) (w 0xeb4288871d0e4a 0xc0c13b857c8223 0x10ec352889b0e36 0x4442fe862f062e)))) (q (q (q (w 0x11dc2c785910a52 0x2734390865b08f6 0xabc1d38731002e 0x44600f803f0e46) (w 0x27ba0e8c867062d 0x1a94311889b0fd6 0x74421b843b0c36 0x154413b849d0746)) (q (w 0x44439585750afa 0x11ec4e687210cb6 0xe9c00b859108ee 0x14a438e87250e62) (w 0xabc391803f003e 0x4462858598802f 0x25320e8c2550bbd 0x15e4379859b03da))) (q (q (w 0xabc00b854d038e 0x123200bc03f003e 0x19ac22e82af86b2 0xae601f8017003e) (w 0xb5e335845d1399 0x1232137c49304dd 0xfc00b866b08ba 0x272436943a7803e)) (q (w 0xe9c1e9868900e6 0x21cc1c7839506c6 0x1c6416b87210cb6 0xfc00b866b0b02) (w 0xb5e00f82b90e62 0xf1a1d3c2e90cb1 0x12341e983a702c2 0x15f413b82d70bee))))) (q (q (q (q (w 0x7c335845d0572 0x1cc42c08719007e 0xe8c24642b9802e 0x19ac22e82b905af) (w 0xae601f8017003e 0x15d42be85510939 0x1cac45184d7074f 0x11740cf87270572)) (q (w 0xfc00b801f0cd6 0x153415785748573 0x5c335845d0572 0x1ffa00bc03f003e) (w 0xf8423a80f7028e 0x18e440d885b083a 0x7e03684870c8a 0xfe1cd839d0646))) (q (q (w 0x10c4157c0170e3e 0xd4c1a442b98e42 0x102c40643b58736 0x1b404187fe878f) (w 0x191440d88150107 0x3dc1fc8425090e 0x11241b4884908da 0x5c38f872707c6)) (q (w 0xdc415c44498862 0x14aa15cc0170e3e 0x116c190847b86d2 0xf1c233449d88c6) (w 0x112424e82b906ae 0x1c8c00b871f0e4e 0x11260f381da8573 0xcf619e88130859)))) (q (q (q (w 0x222a24ec40d0641 0x1222263c07f00f6 0x1b40a486d31002 0xdc41cd83a10746) (w 0x10b406280170e3e 0x1c7c39081498676 0x234c29544cb802e 0x14b6206880c89f3)) (q (w 0x1cb42bf84f90e61 0x1b440e44f9882e 0xdc427c458f8846 0x1c8c00b871f0996) (w 0xc7423d44cb8572 0xfe415a847488f7 0xe7402c888b03b6 0x8fc4e842b5867a))) (q (q (w 0xad41f383870e4e 0xdc427684f503ce 0xad600b871f0e42 0xdc41a4831b0a55) (w 0xc84296895089f3 0xf9c1c3823f113a 0x13b427a81e709f2 0x8fe24a872706e2)) (q (w 0x1a2227cc9db0641 0x105c11f459392ee 0x1c7c2658495056a 0x20a11fc2b9002e) (w 0x192419042b581ee 0x13d402c839c8573 0x52438f405986ea 0x102c15c4149802e))))))) (q (q (q (q (q (q (w 0xf9a265c357101a 0xdc442385d1892a 0x132c0a485d08bbf 0x1c9c4eb87310bbe) (w 0x132e00b871f06e2 0x2072157c2af0e41 0x2e41ef841d098e 0x203423882b907c2)) (q (w 0x1b4a1efc3710e4e 0x106c23a8139028e 0xe220dc06d07c2 0x25c2dd8287050a) (w 0x1c6c3ea8611060e 0x107c00e896f0656 0x1a24036801f0836 0xd2c19883c30742))) (q (q (w 0x206c2de885b07be 0x121432286390fd6 0x1cac25382af0746 0x22644eb87310e42) (w 0x1cbc00b871f06e2 0xfa00ec723047e 0x13b427b88ff0746 0x7439484950986)) (q (w 0x1cac26587211132 0xdc411f872f0e46 0x11a200ec0170e3e 0x5241dd83c708a6) (w 0xdc43918727108e 0x225a00fc0170e3e 0x7c24a84ed09fa 0x1c7c1b8872d047e)))) (q (q (q (w 0x267a00fc01d002e 0x7400f87211132 0x1cb411f872f0e46 0x7e1b587de803b) (w 0x203423883f90569 0x2e4318403986e2 0xfe1b8880d08e2 0x2e420e80831039)) (q (w 0x203423883e101ee 0x1fdc243408386e2 0x80c10385ae8293 0x44c08a888a847f) (w 0x1c6426288dd12ce 0x20c38f42af8b02 0xdc41578721002e 0x191431c881b10b6))) (q (q (w 0x7400b871f0e62 0xad61978168855f 0x5a4195c3f50641 0x1c9c19f83311116) (w 0x1c8c157848687bf 0x106e1788952855f 0x1c9c27985630ae9 0x20c39044698a9a)) (q (w 0x18e440d885b08d2 0x121c00b871f0c8a 0x1c8c00e872f055e 0x1c7c1b889e6855f) (w 0x2032234c01d002e 0x5c38f84cb87ee 0xc8c18b44f3803a 0x23fc1d183b30736))))) (q (q (q (q (w 0x1fbc3fe85890a92 0x130c31c863d10b6 0xff4263431786e2 0xedc23a839d0d12) (w 0xc5c242891b0746 0x1c7c1b885810e32 0x1ca43958529002e 0x1cc423484f30e42)) (q (w 0xc5e157801d0e46 0xcc43fa83590735 0x124c1b889350c2e 0x11a600b871f0767) (w 0xc5a242c0b708dd 0x5c2234c01d08d2 0xacc1b8832312c6 0x1ff42a1853b091e))) (q (q (w 0x18e431e87e10fde 0x1cac29486f10e4a 0x161c24381718e52 0xace00b871f07ee) (w 0xedc1cf84c70d11 0x1074191821b0746 0x5c442d83e107fa 0x14a400b871f0c72)) (q (w 0x161c243872b0e52 0xc5c23482b30e42 0x5c600e8723055e 0x11d409c83e10b1d) (w 0x1c5c36980d91296 0xdc439082f105ea 0x216c2c087190996 0x1c7c32286391036)))) (q (q (q (w 0x86e00e8731002e 0x222c157c3750739 0x153c29d42b3898e 0xad615a8428862f) (w 0xf0c1cf83330565 0xef430b42b3898e 0xdc426382b3073a 0xff408984748567)) (q (w 0xef41598592877b 0x1cac2c0871906e2 0x1c8c00e87310436 0x241a10dc0170e3e) (w 0xecc47a835506b2 0x15d400b871f0e4e 0x10c400e821b0a9a 0xad210dc72f02e2))) (q (q (w 0x273444c42b3898a 0x5c4218821b0ace 0xe6a0b8c01d0e46 0xeec1b58169084a) (w 0x1c7c39383e308a2 0x102c0b4421b802e 0x7c19883210767 0xef639384930fea)) (q (w 0x7400b871f099a 0xdac1cd43c382e2 0x11d61dd88ae88d3 0xf0c1b883c7076a) (w 0x5c400e87270436 0x18da10dc0170e3e 0xc8427883bb067a 0xfec1f687270352)))))) (q (q (q (q (q (w 0xacc39841a9856a 0x86c00b871f003a 0x9be266826e8567 0x185a1e1c31912f9) (w 0x9bc1e183a709ae 0xeec1e08616874f 0xe9e00b871f074e 0xe9a262c3f10a75)) (q (w 0x5c400e821b0566 0x23ec190421b8e5e 0x2312159c4fd03be 0x74397821b0a9a) (w 0xac25f421b82e2 0xfb40b443a79116 0x282a263c7270642 0xef22a4c5670816))) (q (q (w 0x742a48465099e 0x13cc00b871f02e2 0x1c7a1dec21b0ace 0xef41da801706e2) (w 0xed627980170e3e 0xed41e083b308c9 0x1c7c0b8801d09e6 0xece10d8567002e)) (q (w 0x6a60d4836b098d 0xcf41cf89c50735 0xfec0d483c1065e 0x6a600b871f056a) (w 0xf7c1fa83a7073d 0x124c00f80590642 0xd220b4c1690e4e 0xcbe0b482b586e2)))) (q (q (q (w 0x1c7c19783bb0c2d 0x93c11d432f802e 0x25a417c8988849f 0x4e219ec71b0da6) (w 0xbbe177896f103e 0x7fc38b841b0609 0xccc210882d01b2 0x1c7c393832306aa)) (q (w 0xcf4483831b002e 0x1c9c41082ef0e36 0x5c38f83c10e62 0x216c322881b0fd6) (w 0x1c842b384870c72 0x6a419785671132 0x5c400e87230766 0x5a427041a98436))) (q (q (w 0x5c38f872709fa 0x154c46241698ace 0x1c9c0b483bb0642 0x1c7a0b4c0170e3e) (w 0x5a41e08017120e 0x20d2177c0170e3e 0x5a41e082ef06aa 0x86c0d480170e3e)) (q (w 0x122a00ec01d02e2 0xcfc1d041698872 0x206c42d808282e3 0x1c8c24586450c72) (w 0x5c38f803f0746 0x6a61fe891c8107 0x86e00b89c70e3d 0x1afc10d810b1291))))) (q (q (q (q (w 0x74391873108fe 0x86e4c6848a803b 0x15f2177c31d0ce1 0xc22197c4d5052e) (w 0x172401486390cf6 0xe8402b80391116 0xdc41d183f908e2 0xcec391803f101a)) (q (w 0x226201cc0170e3e 0x20c295843111a6 0x5c38f872306e2 0xe601c8721003a) (w 0x1c7c00e837107cd 0xe601c8495002e 0xe219ec3870641 0xd2600b871f0996))) (q (q (w 0x20e1a480830e41 0xa540e881ed05cd 0x1a942cd83d10522 0x153437981c70af2) (w 0x1c8421888990876 0x7401c83490106 0x212c01f401d8e46 0x1c7c00e8727033e)) (q (w 0x156c2bc4017802e 0xe62aa859a803b 0x142429085710b2d 0x20e249853c807f) (w 0x5da0cfc493101d 0x1d220e8c02f016a 0xb041824295850e 0xe6e24984f48693)))) (q (q (q (w 0xe721d3c5810e65 0xa1c41f43b386e2 0x4042d543b5888a 0x3437b43bd81fe) (w 0xf060048741001e 0x14ea1e8c14d0da9 0x24821efc4110816 0x124c1ef41338266)) (q (w 0x11c405c846c87cf 0x1196171859a8837 0xe4a23fc0cb10f9 0x1d041e044c790ea) (w 0x7a40f5859c8783 0x13ce0e081b28997 0x15264ff84931375 0x224c2b1c35d0641))) (q (q (w 0x14f22c4c49307ce 0x2522c7c2310aa2 0x74421640958b7a 0x82c44745938852) (w 0xe0c1ed45af8312 0x177e13e88528ba3 0x8ea302c0b302f5 0x18462a0853b04a6)) (q (w 0x185e1cf86870859 0x10ac1a3c353068d 0xfdc2a0462d885e 0x14ec12985408c63) (w 0x8ec2a0463787ee 0x6c231bc3f70c6e 0x6c625b84bf0382 0x112627a844909d9)))))))) (q (q (q (q (q (q (q (w 0x1eda31dc35d0979 0x185c497463f9122 0xd1a30bc33b11be 0xd1e217842b005a) (w 0x1926015802d097d 0x11c232cc3350859 0xe8c28c465b820a 0x19ae48283208cd3)) (q (w 0x19e2338c4cd0971 0x128415884ef0a0a 0x71c2ba8831049a 0xaa42cd467b8af2) (w 0x15da154c54d0a7a 0x8ec41881930ac6 0x2ec33d82a90ac7 0xaa62a6853d0a76))) (q (q (w 0x166233dc5030b2d 0x128433c850505b2 0x71c2ba8831049a 0xf7c154424d8af2) (w 0x14ec05d867b049a 0x143a126c54d0a7a 0xa640c481c30a4e 0xc843ed835d0aee)) (q (w 0x13bc27a84a31156 0x158c158858f05d2 0x14f429d80bb049a 0xe1427a42a987be) (w 0x16043e442e989de 0xab437745638eba 0xab61d882090cc6 0x198a33ec5810f2d)))) (q (q (q (w 0x1a3436b86638762 0x16043bc467f8ea2 0x6c421283448d0f 0x1a2600281d700b2) (w 0x19f415685810d41 0xc8c2b1867f0d0e 0x7c4013809f12ca 0x12fc23880f70c92)) (q (w 0x76c17d8179035a 0x2ec158823b031e 0x137c34481db05da 0xe1c1c2838909fe) (w 0x8ec0c7818b0632 0x130405d82e90562 0xac441885771422 0x2ec12682a905d2))) (q (q (w 0xe52154c53d0a76 0xec428d42ad864e 0x19861d686608563 0x131e1d684c70915) (w 0x1eba33fc0d9083d 0x13ba352c7550b02 0xbcc00b46bf8a02 0x14ec05d88310de3)) (q (w 0xaa615485790a7a 0x11c238cc3ad0725 0x181a38fc06100ba 0x1c8e3d9800d0012) (w 0x1d6400680090df5 0x343014725801e 0x1b9400786e50012 0x3400786fe8e4f))))) (q (q (q (q (w 0x15b2394c76f0012 0x9cc1a241498292 0x1cbe24984be8e57 0x1cc63b883270ed1) (w 0x16ba3d7c4930971 0x141427745af8a16 0x157a3e9c1cf0f6f 0xedc3c8455f8b3a)) (q (w 0x13f429147d5875e 0x18b61fd862c8fbf 0x13d23fbc3270e71 0xf4c19047fd83aa) (w 0x14741ec43cd879a 0x1c9a28ec38706b2 0x82c39347ff83ce 0x73c35f4801841e))) (q (q (w 0xddc08484709027 0x207618e83da902b 0x112a28bc4c30a2d 0x136c25c84b706a2) (w 0x1074430838e903f 0x8c438783209043 0x160437586d71426 0x2312416c6e50afe)) (q (w 0x1bbc424c4fd13c2 0x1334291482d905a 0x2186285859c90a3 0x142c43081e913f1) (w 0x21be2c186ea90d3 0x1b5c45185970aa6 0x1b94285859d05b2 0x167416f82e502d6)))) (q (q (q (w 0x17c08b48758a16 0x36c43cc46d08de 0x111436f86a310fb 0x148c260821b0872) (w 0x165c20685430dda 0xf3c370832109f2 0xb940f4887507ae 0xe8c434859d05b2)) (q (w 0x1232434c50b0dca 0x9542cd48759146 0x13f42cc487f8ab6 0x21fe43f85789113) (w 0x11ba445c3d50641 0x160436b48918216 0xd741a987f49127 0x8ec0058448912f))) (q (q (w 0x1c9c44cc1a7034a 0x14ec2a0855112b6 0x1c7c301489b8926 0x1a24301471f8176) (w 0x154439381a707fa 0xba444d871f0a7a 0x27fc28383870926 0x1b941f3832106d6)) (q (w 0x14ec38f853c8d13 0x15c434484b88e3f 0xcc419f84930e3e 0x1a2631587268ae3) (w 0x16238fc4930aa2 0xdd44ff8493070e 0x8bc3208726913b 0xdd444e8549049a)))))) (q (q (q (q (q (w 0x14f41d580bb0c06 0xcfc24985710e3e 0x180c1b5832a8ae3 0x15c40f381d313fe) (w 0xcae198833f0dca 0xdd419083f50c05 0x1b9419584f505d2 0xcae198833f0926)) (q (w 0x1c9c1fac4d50971 0xdac4ff85071136 0x153c2a8832105d2 0x124c372832b0a76) (w 0x180a195c331067e 0x140c4c283fd00b2 0xc741b589ff070e 0x12e202cc4930dca))) (q (q (w 0x256c39384d11132 0x27fc27a854903ce 0xfc4406436b8926 0xcac02c83210ae3) (w 0x166372833f0662 0x8ea195c0bb0909 0x14ec2ab85531106 0xce41b6832107e2)) (q (w 0x124c372832b0c06 0xdb4335432b80c2 0x20a415b83390dca 0x180a15bc0610656) (w 0x180a195c34107f6 0x1c3c4cc833907fa 0x1b9403082b70a82 0xddc30142b78926)))) (q (q (q (w 0x694369433187fa 0x261412985050e4e 0x9cc198853b0a82 0x13bc372831b0672) (w 0x138a1fdc493056e 0x125c32681890d7e 0x154c24286030682 0xddc1f8853b0aae)) (q (w 0xc8438784ef00b2 0x1b9415b82e907f6 0x155c1b542b78926 0x1c3c1f68a010a76) (w 0x26121b5c493063a 0xd04195836b12ba 0xadc4ff84930dca 0x155c2a9849686d7))) (q (q (w 0xfee18e83f10a76 0x185421a843d0bad 0x21cc42d8a17083a 0x1a141d885150cbe) (w 0x26140e283e1013e 0xe1c28186e909c6 0xc841bc8a130712 0x1304324802707f6)) (q (w 0x1b9436f864d068a 0x1b7419186e30db6 0x79c27b86ed00b2 0x124c15b84f513fe) (w 0x237402e836a87f7 0x124c15b84f507f6 0xfee2c086ee86d7 0x13d421ac1d70da5))))) (q (q (q (q (w 0x11ca21ec493056e 0x11ce1fe8541016e 0x180a242c43f0d01 0xdac19c843d08e6) (w 0x1a2215bc493056e 0xcc44ff84f503ce 0x154424983530672 0x13543ff436b856e)) (q (w 0x266432682e913fe 0x1b94195836b0642 0x15442a780590926 0xcc44d4059856e) (w 0x79c39384d50972 0xdb415b849313fe 0x153c372832105d2 0xcae24982b70aa2))) (q (q (w 0xcac19c88291125 0x1bbc24980590a82 0x124c2c7889280b3 0x11241f389988657) (w 0x8ec13482f70af2 0x124c29d853d0176 0xdac11a82a886d7 0x2ec30183390656)) (q (w 0x1bbc02c853b0a7a 0x16615b84930dca 0x1c9c282883310e1 0x93429e822f0c82) (w 0x24da11ac4930a9a 0xadc11a805903a6 0x8bc32087270926 0x16ca195c493056e)))) (q (q (q (w 0xc841a984d305e6 0x154411d895b05d2 0x1424986e50a9e 0xadc11a80590016) (w 0x124c19582a90656 0xcc427a432b856e 0xadc11a8059000a 0x10d4249832b0a82)) (q (w 0x16615b823500b2 0x8d627f84cf0641 0x8d427183190a91 0x14f438785510aaa) (w 0x27fc0d88727045e 0x1403081d703a6 0x124c25f81c10dca 0x76a0e9c0590fea))) (q (q (w 0x2ec1188603035a 0x208a118c53b0a7a 0x8c42aa86ef0b02 0x16424984bf031e) (w 0x21a429241d383a6 0x1c9c0e786d28463 0x124c25f81c103a6 0xcc20e9c0590fea)) (q (w 0x155429d86d3035a 0x12fc0e085050e4e 0x13bc27a80590fea 0x8ea15bc49303a6) (w 0x1b4c0c781ab05e6 0x138c18d85650a7a 0x1643fa84bf0382 0xadc174850f031e))))))) (q (q (q (q (q (w 0x6ae24981d309de 0x134c190854f0989 0x74c17480590fea 0x6ae0d586e50926) (w 0x133c35f882d0e4d 0x1fd425f81c10356 0x6ae24981d300b2 0x8d439382330e1d)) (q (w 0x12fc0e086e50d7e 0x74c27780590fea 0x67a15bc1ab0926 0xc82195c31b0a9e) (w 0x1414195898509a6 0x2ec119853b0e4e 0x1fd425f81c10dca 0x74c17484ef00b2))) (q (q (w 0x6ae15b81ab0926 0x8ce39385050ac9 0x8cc0c785550a1d 0x14f4387832109a6) (w 0x13bc17482b70356 0x1fd425f81c103a6 0x166372849300b2 0x1aa20d5c3fb0dad)) (q (w 0x138a0e9c761087e 0x2ec120423386b2 0x25c205dc2530a6e 0x1dda120c42906aa) (w 0xe2403442b78872 0x16602c86ea8657 0xcc621483550af9 0x167219cc81b0271)))) (q (q (q (w 0xeb439c436b8a06 0x15403543fb8e8a 0x166c1c3880280ab 0x19e2035c3570b3a) (w 0x6442d74435801e 0x8d62518234887b 0x2612198c4510661 0x10ec4ca4473911a)) (q (w 0x13563ac8724898b 0x159638785650a79 0x45a2c7c02913c9 0x191a2d7c005000e) (w 0x13ca2d9c7f50926 0x1a8225ac033096a 0x148a279c797075e 0x1f0a2ebc4a10946))) (q (q (w 0x138a301c797064e 0x76a30ac4b904e6 0x190627784ed00c2 0x15da323ca1d06cd) (w 0xec43c6464984b6 0xba428746798d2e 0x130c3e5468189de 0x1cac25f46898f7e)) (q (w 0x141ba85a48d2f 0x8c628582308d7f 0x442072c0b101c9 0x5f22afc50b0abe) (w 0x127c004800d001e 0x1b8e00781768da7 0x1b9634e83b10f25 0x15aa2e9c5d30be5))))) (q (q (q (w 0x22c0b845f38986 0x1c7e1fb896082e3 0x1c9607d80f90b55 0x1fea395c10b08e1) (w 0xd5c2be4797876e 0x69c34b47ff86b2 0x200e19386dc834f 0x1b4a052c3270149)) (q (w 0x2372144c2890516 0x5e2030c05d00c2 0x1c0a411c00f0012 0x1e3c007800d0012) (w 0x15f403585268e07 0x63410b84d900d7 0x159c31f806a8f1f 0xc84284859c80d7))) (q (q (w 0x1ac26b859b0ab2 0x15da035c5670c7e 0x142603585990a3e 0x22ea28fc4cd0cdd) (w 0x3c006800902f2 0x1424252855b0da6 0x1ae03582130f1e 0xb54284c58309a9)) (w 0x1b4c21a85db0e46 0xb7c2b3863f001e 0x35c06b05ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,174),(13,827042477460455760500823244872),(14,1139547609419415733),(15,132506319446221),(28,139104529907893),(31,9335174030109963845837),(36,954875282531164297),(42,918845935957803149),(44,127004197142558),(48,133605092581515),(53,9335174030108353036456),(56,23878683266346477934526481),(65,134156727935154),(70,163830185680906),(71,6420237140058287759494),(74,15975240682192081371148),(82,465561775529117575319551556915063255744546),(93,134704335896755),(102,139104060022941),(109,118211795427475),(114,6715326496793754263686),(136,1139544862318100653),(153,240186967199489090452912824335),(158,16979959965),(160,1720479),(164,4464634536726975152184),(169,1121523865061089449),(180,1585333595798167632),(184,1040445326933483655),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(195,99515601338502),(202,23757471843),(206,1139543212379734217),(207,74962367014717751138255046),(211,69823804974949733793865862),(212,16308740243),(213,138550948642846),(216,8523413684433464967302),(217,1035927981128999046),(219,7302553858654636807934968194465862),(220,3579082725447916797974),(227,136905573990569),(230,12027736550504451858438),(232,116009685147786),(233,9150422813659485626426),(236,1139543211306008777),(237,837765199746654346),(239,139104395927753),(269,4464634540575601393744),(275,16616688732438838669006218255830958086),(278,11289920815357093109778),(280,9335137965575863779358),(281,1117024664621293736),(282,1085497817962438868),(285,837769598330101906),(286,1089973376620331187),(287,123616834470152191827386402),(288,8597218685024632193230),(289,1089973376620322962),(291,4316799350066922192914),(293,4464634540573453680696),(294,1139547611231699126),(295,851282596369686674),(304,11437526296992653131814),(310,837771247530205330),(311,9187573055923462799534),(313,127008761258150),(324,1121521114201645228),(330,9150404751430072582169),(340,1121530463943147702),(342,12322888959833724805134),(343,114363101986955),(344,13577312602188029493265),(345,1139543212178481356),(346,1035945575999725768),(347,9150449805020680085568),(348,9335169527060830519496),(353,1441220604597854264),(354,7084252354570109820987),(361,851266649557827642),(363,15101263953),(372,15168282794),(375,1139547061408899277),(383,113643491678315715876069425),(388,1040450275608019079),(395,1121529913046376658),(404,9335137996365880893652),(405,1067447679351627914),(406,181424519471114),(407,1121523315305160857),(408,1121514518809747640),(412,238046347968526),(414,1067478470241165512),(419,8486470663288824971407),(420,1441187618846277661),(435,13282196222757367775272),(437,16980222140),(461,133606166577322),(467,102266796220470),(469,1121530463808970968),(473,13960339598),(474,4464548965583463874585),(478,123615100291544634567647238),(480,819754099772031030),(481,1035945575999725773),(483,14564368591),(486,1026944424327389329),(488,1013409982253023262),(495,133605831155925),(497,1121521666105204940),(499,133606166700245),(500,1522279351851835410),(503,7637726759670443630735),(506,1121523315976249510),(509,8855364996965891448886),(514,8892375604000980631757),(525,1654931),(538,1026919683100868776),(542,9335169526511208620205),(548,1017924578943811722),(549,132505111175335),(553,1026940026482163865),(562,139104596959389),(564,114363102503110),(569,9298276039463033012434),(570,1085492868750647503),(573,133055269953741),(575,3247018808625449869326),(576,307039356319737415769300418588),(578,4464634531228745654297),(584,15838961803),(586,16242229475),(587,623993417178057513059625566343),(590,1103507267192979656),(602,128106460790951),(605,8560329705973257461929),(610,3579060207452397232153),(611,4169401058206027431950),(612,1544791853705740358),(613,16979992749),(618,837768498281513018),(623,1080992019110232232),(624,74962293209726508034818248),(625,1117024664621220008),(633,9298086833846011830353),(636,9335174027361922941128),(637,307042076661085965716877230124),(644,837768498281513075),(647,1135039063399170220),(651,13577348635934797389872),(654,1067481219825541326),(655,75264524642109965081100456),(661,133055269994698),(662,16443416783),(675,13872496542212319518776),(676,9298253519815964197066),(677,14942159955973048975366),(687,76473708765689468830515373),(688,1117027414004367540),(689,138554572750960),(690,9298276039463032750258),(696,16309199055),(706,224308694499386),(708,73450766964290802591318220),(711,118211594018951),(713,972895730300936330),(721,14351864145614343323654),(722,8486466158039661658246),(723,14315123789751604543522),(724,2312442300355490579888528234397714),(725,15089733908562725388294),(726,14499591230488700059682),(727,837756402579759239),(728,3449143),(729,8966162581944348033224),(730,1292563883072208918),(731,4169432579004432842800),(732,3579064711052628901902),(733,3350793),(734,3547409),(736,3449113),(737,3547417),(739,3416349),(740,3383583),(743,2072805),(744,8265082710607321956496),(745,11695686131284848214050),(746,3187015),(747,16175112368),(748,13098692538595090726982),(749,1139547611231699122),(750,133605830836371),(751,2398346975799809351702),(753,963869287847886934),(754,11326598117525976858630),(755,3383607),(756,16242098381),(759,3547447),(760,3383611),(761,13872496542763753201720),(762,80273610948675),(768,7896026205551691227270),(769,9298194954321929101383),(770,98416425255046),(771,1089951383434608754),(772,702641815480746012),(773,13208413754460270772294),(774,15052993570294320398402),(775,1116972981198831736),(776,8966135548799832473746),(777,3187019),(778,9150666051479267508390),(779,8523422700980246069390),(781,6774572421017909044438524787998786),(783,2951834876848101343246),(784,3514703),(786,3187027),(787,12618036865563303231567),(789,1121523315976634537),(790,73450730012249808406995078),(792,133605831139506),(794,1441290976831742008),(795,8966135551548611543186),(797,1040450824424702118),(800,1062973769357050028),(801,1121529913046130869),(803,2434149150677748454006948261855266),(804,1121523863249158325),(806,8560329705974331457736),(807,3449191),(808,3481959),(812,1040450275608436886),(813,13557293213),(814,6774522901905032740218755923238930),(816,4169450606599229603919),(817,4169319983513908494353),(820,1657439569421631536),(821,1094500067468443802),(823,8560329705972183711912),(824,1121528813870399654),(828,8265069165717538734161),(829,16980541645),(830,138552290164795),(831,12617969311018801094687),(832,1135039062660710570),(833,1040455772629418119),(835,138551350526011),(836,9150675058121249792105),(843,8523413693231168536710),(850,138553499009120),(862,1950089428668399638),(863,1035945575932084363),(872,1544778107864006670),(873,124806650757288),(881,68915413320611904489603206),(882,8929151952371149840465),(888,187),(889,139104933011692),(891,819735405792378934),(893,837749804301860922),(895,864771402066083904),(896,626472622171585122908373622984),(897,927840490828922958),(899,14315123807345938333762),(903,133605831123122),(905,2914918868503522131982),(906,1135006073687965820),(908,12322934001327489499150),(911,133605160050823),(913,8929034874177625145458),(914,123615100178952994481725446),(915,810742502202261534),(916,864790096045736000),(917,13557522589),(919,133606166544550),(920,8486466149785069477952),(971,36574286196927723263688721),(983,133606233923750),(987,139103388934314),(989,10336002195),(1000,133605160050886),(1001,139103388950701),(1002,1080977166776803345),(1003,864786795631353905),(1004,12322934001327489499206),(1005,1026940026280878283),(1006,113813011112078),(1007,139104396050608),(1008,3383655),(1009,2629919),(1010,176473696845846),(1011,2810177),(1012,932357836364963985),(1013,3547457),(1014,2398328957551734079502),(1015,3449209),(1016,3088705),(1017,9187564044325960188108),(1018,133606233923782),(1019,7600878270131204579382),(1020,238054401105946),(1021,4464634536726706651192),(1022,124258371461295),(1023,136903225057464),(1024,8892141388779454971934),(1025,7600770183740147687454),(1026,3579064711049407315982),(1027,8338851670303486361755),(1028,8855148803293056737310),(1029,3579064711049407315990),(1030,1720527),(1031,74962256293719262832951494),(1032,16309215434),(1033,132506319184045),(1034,1286283),(1035,3023183),(1036,1026937277300465809),(1037,3547423),(1038,8265100726655300206736),(1039,1085494518957547689),(1040,26599578134329822517215302),(1041,8412526040113959207050),(1042,1585329197751664657),(1043,8412683683694915035271),(1045,1288059732078313497),(1047,1288059732078305294),(1048,837771247731761298),(1050,139104396050640),(1051,1121523864993988761),(1052,139104396001482),(1053,2398346971950243561486),(1054,3514721),(1055,3579082729848245289016),(1056,3481935),(1057,86322065752122),(1058,1134987379708313724),(1059,1040449725382910154),(1060,16980517045),(1061,1026944424327389391),(1062,8301989711202151415872),(1063,4464634531777360658488),(1064,1121528814205984944),(1065,2398346976349900914710),(1066,3449175),(1067,2810143),(1068,3247018808625449877526),(1069,3383639),(1070,3088727),(1071,1292563883072307222),(1072,139104395690157),(1073,9150548936445525671993),(1074,9150593984536427307062),(1075,188572754444368),(1077,9150593972441799458873),(1078,1139547611231617208),(1079,133051510644766),(1080,133606502359210),(1081,3383631),(1082,1085492869623120084),(1083,2744607),(1084,945858186933665938),(1085,2941271),(1086,64987622063119905343111321),(1087,1139547611298726069),(1088,1044962120432017583),(1090,1134992872366907451),(1091,8929061886975671803965),(1092,139104597450940),(1093,8892357580805304320145),(1095,74962293209726508034556072),(1096,14094393501),(1098,3481969),(1099,133606166700233),(1104,2028448957264014187361744988487686),(1105,1085492869623087313),(1106,1693481561117065272),(1107,13872496542762679066649),(1108,1116976274834137143),(1109,1121521666105114777),(1113,15167873163),(1114,13893157006),(1115,72846488503903778604712080),(1116,15167774859),(1117,139104396001450),(1118,1288077327754256415),(1119,202864257859632),(1120,4169450593402942324784),(1122,16980541681),(1123,7084261359569871495198),(1124,16980476085),(1125,16309199050),(1126,1103514963975757970),(1127,62870599741574576577020040),(1128,16980082797),(1130,14094557338),(1131,139104932765884),(1132,2292179711696996176202508521848911),(1133,9150449786876590481433),(1135,1040449725315760270),(1136,118211594215559),(1137,972895731106144403),(1138,1026944424662982860),(1139,7084401006900703273116),(1140,968389382498336903),(1141,68917073725762763497234582),(1142,1121521666642092236),(1143,932356186828955783),(1144,7084401006900636123292),(1145,13872496542762007986201),(1146,75264635363109006095352008),(1147,1896046233139953686),(1148,136905573728361),(1150,14564368586),(1152,133605160050838),(1153,1679514),(1154,16309199002),(1155,13960339654),(1156,1121530462063894697),(1157,118211594494102),(1158,3247018815222519644182),(1159,1585335794821431325),(1160,1288077324264357913),(1161,127007620407462),(1162,134156727935186),(1163,72543851153076505290539165),(1164,8855450584058294812829),(1166,14094147731),(1167,1121528813870252208),(1168,3579064714900986707990),(1169,1026944424662892697),(1170,931027632500442595834974445593),(1171,3579064710499651502097),(1172,1288061931101593622),(1173,36574175471427284195803161),(1174,3579060201952221806617),(1176,114363102093451),(1178,16980394189),(1179,15167996043),(1180,3579064711052628934726),(1181,2066283061724846440470),(1182,188568324718606),(1183,4464503924087350042638),(1184,13577312604388730871887),(1185,3247018808627060531226),(1187,1585320401054589001),(1194,1288077325875011598),(1195,1914091971287842864),(1196,3514711),(1200,118761685926023),(1202,114363102478471),(1205,1720525),(1206,139104530301141),(1208,8486475169637500305608),(1209,1585329197751697487),(1213,3579064714901121007686),(1215,1288077325875011610),(1216,1121529911972389045),(1219,1441218405574606873),(1224,1040450275608510671),(1225,100949475365906288218857546),(1227,11437373169657520209951),(1228,125358554308808),(1229,1121528814205984976),(1232,614427),(1233,1288072926217846801),(1234,98967724851368),(1236,4169319985712931749905),(1237,1261651),(1238,679963),(1239,1540279456911024150),(1240,3247018815222519644185),(1242,157784281153592),(1243,139102516830396),(1246,118761685827607),(1247,1657454962584387664),(1248,113650834099459548619743288),(1249,12655605911796836737080),(1251,1695898),(1258,1695771),(1260,13892698183),(1262,1720395),(1263,680011),(1265,1139547061408858324),(1268,176478126538832),(1273,1139547061408858329),(1274,1085494518957547718),(1275,132506990485703),(1276,132506990485680),(1278,76171477315283916290687186),(1279,133606502359242),(1281,1139544311555596466),(1283,8296332496021207130562548075782162),(1284,103375628089503363965288518),(1286,124258371199115),(1289,16175087821),(1292,1585329197751664719),(1293,500916249596007452038377671161135122415682),(1295,851282595832750218),(1296,1094492920508293259),(1297,15168258187),(1298,3579064714901121007638),(1300,1851531),(1301,7342241038884607246416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7a16ac54d0aed 0x1ae035821709b2 0xa4c14782ed1349 0x15cc088421780d6) (w 0xb7c109806b0a46 0x1d1a035c4fd042e 0x1ac2088c7330b06 0x1d4a109c0d90192)) (q (w 0x85e35486d70196 0x84c35380cb0e75 0x460068010851f 0x149a16ec00f0e45) (w 0xfdc23745738792 0xd441ab87d08b33 0x1c8e06c82648c7f 0xc123c7c0fd1055))) (q (q (w 0x22fc1584829857e 0x20ce13e8302905b 0x132434c5830f55 0x15d2026c35b0132) (w 0x8ea04cc4a50942 0x16043a948838016 0x224e50d8488911b 0x1a0a44cc443128d)) (q (w 0x2041d94683835a 0xeb41db878b0d2a 0x42c4e3489b8746 0x22761b884488217) (w 0xecc03f807b02f9 0xeb41db878b0d2a 0x106c0be489f8746 0x13ee1c084fa915b)))) (q (q (q (w 0x106a457c5830f45 0xdc44b248b186e2 0x1ee03d82ae917f 0x15e2157c1010b45) (w 0x6941fa48c388c2 0x1492469c49307eb 0xdb427848dd87ae 0x65c13348fb89fe)) (q (w 0x246e1dc83c291ff 0x1cec358828f0bbd 0x24be06a85a28bbf 0x24ce17182e50bc5) (w 0x12024a2c4d10fbd 0x146420384430702 0xedc3d28489104a 0x1e8416a8895107a))) (q (q (w 0x7140e185fd0bfe 0xaec4998305041e 0x4643d3879b0efa 0xe42f1494783fe) (w 0x2526105820f0073 0x17f444a88d10a31 0x252e2a6859a91a3 0xedc468830710c6)) (q (w 0x7fc4a389490f42 0x25263b4888d0f4e 0x218c452c5431149 0x1bcc2cb85230f4a) (w 0x253e27e859c929b 0x1e7a4a8c9a30f15 0x226c28a84c30106 0x218c18185fd112a))))) (q (q (q (q (w 0x9ca041c7690f4a 0x254e3cf81a50926 0x19cc44a889b0a29 0xc844a984c30ad6) (w 0x1e6427b879d0a06 0x226c449879e8a2b 0x17fc44a883d10e2 0x78c22184410bfa)) (q (w 0x218c173884f0606 0x15342aa85950f4a 0x1e9c3cd877d0a86 0x1d4c36482c1111a) (w 0x178a339c7990ed2 0x1e9443185150a0a 0x150c2a685530aaa 0x1a5228ac59b0b3a))) (q (q (w 0x1e9c499820d128e 0x14543d0479b8f32 0xa8435e4515929e 0x15343d288a70cee) (w 0x1e64358873b0a86 0x172415281349127 0xc0c2fb85df1137 0x1ac413e86df051e)) (q (w 0xa8447b45df8e76 0x229e09a82a18b96 0x1cec13e85df0546 0x177e35886df051e) (w 0xb0413e89b50f1d 0x17242fb88328f1f 0x252434a48f79056 0x251e0ad81570f32)))) (q (q (q (w 0x165c272812908e1 0x6943d749498a7a 0x1e8426084c30f3e 0x17ec3f7894d0ad6) (w 0x15342ca87a50606 0xaec3b489490a86 0x140c455479f9266 0x218c2a685790de6)) (q (w 0x1e7e3ce879f04ee 0x251c3cf815b0a29 0xe23cfc88d0f4e 0x13942cb40399266) (w 0x212c24649338a7a 0x1e7c2ef8752928f 0x227c28c45df8ed2 0x225442483fd0f42))) (q (q (w 0x23242fe853f09ee 0xb9c18285551406 0x22343d387990a2a 0x1d4c36487690582) (w 0x21240b1821e8f3f 0x87e26582e70316 0x1e8424688950cd1 0xc0410784310bfa)) (q (w 0x1e9443185e3109e 0x13dc2a1854d0aaa 0x1e7c10f859d0b36 0x22343d381ff0996) (w 0x1d4c2ef86c90582 0x1fa43c5421f8ed2 0x10c44558661070a 0xb542bc86950982)))))) (q (q (q (q (q (w 0x23143d080830412 0x7b4173879f04aa 0x1e643ce859709ee 0x1b243b482c10a2a) (w 0x20e3a9888d0f4e 0x1e8418187f11299 0x1534339859510c6 0x1da416085150106)) (q (w 0x1d4c44687a70d92 0x7f42d781b28107 0x1b424984e708e2 0x1b7c36480fd026e) (w 0x17dc49985c90ea6 0x1b2416088630606 0x62c29e87690ea6 0x177c2cb81ed05ce))) (q (q (w 0x230c44687a70b36 0x165c0f682e704aa 0x20c44687a70b36 0x1a52180c5df043e) (w 0x17240b1884b12a2 0xc0c21885f7091a 0x154c3d28863109e 0x20c18085430a9a)) (q (w 0x22343d3879d043e 0x1b2407e87690582 0x20e3a986df0bbe 0x1b24041878f0d61) (w 0x1da439d87530bbe 0x22bc3a940838dbe 0x1d4c04188ae843f 0x1e9c3cd85148603)))) (q (q (q (w 0x132e457815b0ed2 0x48c09084090179 0x1784046817f03ba 0x1442d1854b0b7e) (w 0x24a409b80d101aa 0x132c36480fd054e 0x17e42e485f10b8e 0x1c143be83050bee)) (q (w 0x3a436f87690e76 0x8ea028c22103fe 0x4f401c818b0352 0xc0410f888d0f4e) (w 0x65c0e581fc8073 0x4dc13082a700da 0x17dc2e485e70be2 0x1cec3d288630606))) (q (q (w 0x23c205ec0fd0ed2 0x1534379859b03da 0xe436488af017a 0x14411086df0f4e) (w 0xe63a9888d0602 0x4bc2d081570655 0x2dc056818f04a6 0x146121823d0016)) (q (w 0x55c05ec1ef0655 0x2c05b80ad025e 0x167429a80bb0c22 0xb0436480510b36) (w 0x1d4c18080390576 0xe63b4888d0f4e 0x88411480830f45 0x214a028c73b0ea6))))) (q (q (q (q (w 0x1ac413e86df051e 0x57c05e40838e76 0x2dc056812f1126 0x14d405d86110016) (w 0x1e9c2ef859b0b3a 0x1ac413e86df051e 0xb0436482bb0e76 0x14401c87690106)) (q (w 0x7f201cc753111a 0xe44574051835a 0x231201cc2fb0ea6 0x212417340838a86) (w 0xe61768038815b 0x12342cb83a3137d 0xaba05ec4310a86 0x34449740d581fe))) (q (q (w 0xe601c872081d3 0x149207fc4930499 0xa3c36f412189fa 0x5fe07485a68247) (w 0x72e0f081eb09e1 0x1494293850d0fe5 0x7b61e7888a83bb 0xbdc01c41dd83ba)) (q (w 0x8a650984f883df 0x280a0f7c1ef0e41 0x1672117c493045e 0x65c256423d83c6) (w 0x9860f481208487 0x15f2157c5050de5 0xc0614684d308c6 0x1772195c4db0641)))) (q (q (q (w 0xbfc28b4237846e 0x9fc18142ff8986 0x12b613f86c0879f 0x213a116c5e50459) (w 0x171408144cb8b16 0x1f8c09b40038006 0xc3418884228207 0x5cc053822c89b7)) (q (w 0x8b61028306814f 0x143606c885f12fd 0xa168c5d305a1 0xaa228ac07500ee) (w 0x248228bc5370a72 0xc9619284370752 0x1f5434983ad0d35 0x9f406788528753))) (q (q (w 0x14e610c85268a6f 0xa5645482950d4d 0x154e45488db0d55 0x105c14780cf0d45) (w 0x16862bf86b48b17 0x3441145bf8d72 0x171e14b80f48b8b 0x1a2a16ec7b305b9)) (q (w 0x17322e9c69f04fe 0xddc27845dd92ae 0x11f423c860c8bbf 0x178e2c0874a88f3) (w 0x179621c827f107d 0x15f2054c0a9048d 0x16442654247899a 0x2400780108997))))))) (q (q (q (q (q (q (w 0x461298434801f 0x1c4a2c8c5830f25 0x10522fcc30d061e 0x15442bc46738862) (w 0x216c05246938522 0x10e42b740a590e6 0xc9c257469584fe 0x12b625686cc8d37)) (q (w 0x1a8e39c827f0f29 0x1ac617282e309a9 0x157a364c5830e99 0x17cc3b042df85be) (w 0x1d42382c75b0eba 0x160438a467d8cfa 0x16043e6471589aa 0x1d7a3c5c5830e77))) (q (q (w 0x1e3e3c587630afe 0x1e663ae85830f89 0x1b5a3cdc3270f79 0x11143b0479d90de) (w 0x1e7e19184bc888b 0x27fa007c699001d 0x1aa234cc39b03ce 0x16043464445888a)) (q (w 0x1aa42c186b48f4b 0x176e21a85da8f4f 0x21b41ef84dd08cd 0x63c16f43df85aa) (w 0x1f3627e864085bf 0x10b23eac5810f9d 0x1034237433b8676 0x3400486e28fc7)))) (q (q (q (w 0x142628482dc8013 0x1ae2371c5830f95 0x1d823f8c6a90b02 0x5e427a46e38dc6) (w 0x136010804c8fe7 0x1ac22c5c25f0b15 0x1ac16f42db85b6 0x101618f840485bf)) (q (w 0x191a2ebc5d7111d 0x63c2af44998932 0x126e24d84fa8abf 0x7720b9c173044d) (w 0xe4a0eec2150322 0xc6c40e4227875e 0x191e0f385c489f7 0x1b9a358c5830ea9))) (q (q (w 0xc9c3a848039006 0x160c36b481d8eb6 0x1a742c1868c9047 0x218e2c186a8907f) (w 0xab2437c4b70eb5 0x136c3be488b8762 0x1d4c21c8754911b 0x224e17b8016911f)) (q (w 0x1afa44fc07308fd 0x23944b848a9810a 0x198a461c3f712d6 0x21a43aa48db81fa) (w 0x16462c8875090d3 0x1d72478c5830eb5 0x160c3b0492f8b06 0x10e4457888e9267))))) (q (q (q (q (w 0x1d82457c8690dc6 0xddc236488f911e 0x1a060bc86809293 0x11ba096c12d013d) (w 0xdcc238494d87fa 0x254e2c1877492a3 0x24da4abc3e11019 0x55c35a493783ae)) (q (w 0x116022809e92b7 0xc82116c2850459 0x78c2af42858e02 0x1592380c7cd1176) (w 0x5e40c3817b1176 0x78c3e6495d82fa 0x11435a495f9176 0x1cc43b340458d3a))) (q (q (w 0x180c2c0881c8e63 0x17c02b85a48c07 0x2dc05c85408b4b 0x1ee1e4807a903b) (w 0x258e29681290b35 0x128625084a30a41 0x24c61b9893108e1 0x27ca4b3c36911c9)) (q (w 0x162c0914969870a 0x23941fb896a8247 0x162e22385cf0572 0x1a060be81850d01) (w 0x1cd2060c0af0181 0xa4216496f8aa6 0x9f4038442d805a 0x1aa434682090192)))) (q (q (q (w 0x5840ad815f0e9a 0x25c62a883aa80e3 0x23d2059c0b304d9 0xcdc41340998132) (w 0x16d62da813484db 0x169a413c4fd13f1 0x226c35e42838506 0xc1a35ec6450c72)) (q (w 0x86426a48f5852a 0x6b425f4215842a 0x8243f642198682 0x1b4c2ed497580e6) (w 0x25de14389b48bb7 0x7fc036819703f9 0x17bc183813904ca 0x23b24bcc7eb1036))) (q (q (w 0x2554375403f807e 0xa3c09186d492fb 0xa3e264841c8247 0x1492134c2691061) (w 0x108a264c5010396 0x841b0483190ae 0x1cc09c4021805a 0xda61b488469307)) (q (w 0x211e03982091075 0xd2214cc2570531 0x15f2081c0fd0206 0x135c24e434986be) (w 0x2ea1afc57d0af2 0x2ee2bc827505e2 0xc1a13ac8770e31 0x84434e449d91a2)))))) (q (q (q (q (q (w 0x102405188a08e33 0x266c0f5891e8813 0x6ee0dd849883d7 0x31c07680a30269) (w 0x31e448878e8147 0x1dd224cc38709e1 0xaec170891112ee 0x166c35a87cb0f46)) (q (w 0x104422c8457088e 0x244421787a288af 0x6b43df4459818a 0xec3d180351326) (w 0x21cc22c86b508a6 0x18e406283231036 0x122c40589390c8a 0x131c1d6806d002e))) (q (q (w 0x26a434e84570f56 0x23141b887c50f26 0x3dc08286070dd6 0x11b4237810706c6) (w 0x104418e84310f66 0x198201dc40b018e 0x52c03444578d12 0xeb44f4414b825e)) (q (w 0x1ad43d587cb130e 0x1ecc22988e507c6 0xbec39644598862 0x1d1c45e867e9143) (w 0x206c42d87bf1102 0x24e43228639064e 0x1f141d680170916 0xc84159835306ba)))) (q (q (q (w 0x1ecc1b8836d0f26 0x1bac01d83630862 0x22063d587a31142 0x22f63c782f30e59) (w 0x145449e48819102 0x1ad406589b1083e 0xdc449180a10f26 0x1e2c2f483e107fe)) (q (w 0x1c343c287b3018e 0x1bac01d84310232 0x31e44087a31142 0x1f14492803f0f95) (w 0x21042fb83930dca 0x172c2e685c90fde 0x1ecc3c980731306 0xfe065869d0862))) (q (q (w 0x1fbc2fb863511e5 0x17a614385cb0b92 0x17a44e189af1221 0x11ec47687cb050e) (w 0x1dd435a80cb007e 0x31c0af816102b6 0x1bac21887a31102 0x1ecc3ed83631142)) (q (w 0x113c4b4403f8076 0x115a063c7b311ca 0x5c30387c50432 0x11bc1fc82b309ca) (w 0x1b407b839f0f26 0x1f6c2188139026a 0xd4c27b80c70f56 0x8663d983850642))))) (q (q (q (q (w 0x17243f785f71381 0xbdc39644578b96 0x864064847b8e8e 0x1bac218828708ae) (w 0x1ad401d87cb1142 0x1ecc4f9838508a6 0x13c2044219807e 0x4d407680ef002a)) (q (w 0xdfc40d85c3105e 0x15b43fd81490cee 0x1d1c2a182810192 0x1dd417082eb0b36) (w 0x114c1a586b50432 0x1f2c4f983850642 0x1c343c287b10f66 0x2284375803b0862))) (q (q (w 0x31e01f80c70f56 0x31c10cc36d07c5 0xfe45e803f0f66 0x1cb2063c72b0f1d) (w 0x150c2cd42e185da 0x11641d682bb0ff6 0x1f2c48382870f26 0xd5c3e286b50f56)) (q (w 0xacc22988e507c6 0xe1621887b30642 0x1dd41c2812906d5 0x14ac238842505c2) (w 0xec01f80c708da 0x24d4190403b902a 0x31e3d9846d07d6 0xe8c1d6848d0f55)))) (q (q (q (w 0x10261d685b8870b 0x241a22cc7e70605 0xe4a2dcc35706a6 0x20c409d4635902e) (w 0x101426882848fb7 0xa1618c831d0796 0x108a194c32b0651 0x21044ac838f13be)) (q (w 0x25fa195c5eb0bda 0x3dc1c783cb90ee 0x17ae236846f06c6 0x17b614b82910b89) (w 0x187a14ac29512dd 0x11b4237836301ee 0x108c4ef83968fcf 0x172c2e688551082))) (q (q (w 0x8a240bc95501b2 0x142c066422989fa 0x61c1f98414819b 0xd4425b425984b2) (w 0x1a8c3b344158c9a 0x20be1e485248d47 0x15bc18385130915 0x17243f785f70c72)) (q (w 0x95432445138b96 0x21de19f81788c93 0xa662ba82990af9 0x12342cd85591095) (w 0x150c27b82fe9103 0x22860ea88ba85ff 0x218245ec52d1189 0xbcc390486185b2)))))))) (q (q (q (q (q (q (q (w 0x182c3b840398072 0x10cc21b860c8e43 0x248e2c1873291a3 0x107418a83e50cb9) (w 0x18e4439885b014a 0xa0a052c3270916 0xc141818201040a 0x816226858a8403)) (q (w 0x1d32141c7e50605 0x1d1a1f2c76104fe 0x142c2eb458b92fa 0x24ac35a45d78312) (w 0x1f9627481fc8cbb 0x1084211840307d1 0x1f8e3f188c4924b 0x1e8a495c2fb002d))) (q (q (w 0x20c409a46178c2e 0xe8407b83e10646 0x265a49ec47108da 0x3540b985a704f2) (w 0x162c4bf807500ee 0x1bac38687b10f0a 0x60206ac7471256 0x12d43f24181857a)) (q (w 0x15cc417839d073e 0xf2417b82110102 0x12c441a873a873f 0x1d7c44e8907092a) (w 0x1ee03d839f0792 0x1ecc06280d90c2d 0x1f7c4d18718873f 0x15ac23784c101ee)))) (q (q (q (w 0x1bac4628543081a 0x1fbc2fb85c91256 0x125411443c98bf6 0x209c27e87b310a2) (w 0x12d645e84748453 0xecc4b281f9011d 0xdc4278807b096a 0x1e3c27e892b0f66)) (q (w 0x82c46482dc80f7 0x4840e284fd0e5a 0x60a047c78f106a 0xdc4498802d0836) (w 0x1cb22b5c9070766 0x78c3f3806d03fa 0x21244f182dd081a 0x2514259859d118a))) (q (q (w 0x1e4c27e82290a46 0x212428445738746 0x1e2c396820f0416 0x21242e2458b8ebe) (w 0x15cc45d87011026 0x1ecc2c58229128a 0x24ac3ce875f0f16 0xc0a047c08f00f6)) (q (w 0xaec3a3827f0792 0x1c042ce832105ee 0x1ecc11488270f96 0x1e4c27e82e10eea) (w 0x23c24a893500f6 0x1f3203dc75f0f16 0x22ec03d81e103e2 0x1d7c3c5808f092a))))) (q (q (q (q (w 0xdc4511889c80f7 0x1d40bf8134811f 0xafc15e827b02ff 0xc1418383930546) (w 0x197c3f5881b10e6 0x24a20f0c5190cce 0x9f436587cb08ae 0x57c21888ed0192)) (q (w 0x1eac0b183850d6a 0x784114c3ad0dca 0xd8c1b884f70f26 0xbdc27a84ef0e8e) (w 0x1c340ff872d03e2 0x1e743d987b10f0a 0x1f1417087751256 0x1d7c3c5893500f6))) (q (q (w 0x1e2c3d982288793 0x11444de42298f26 0x13e419187a304ca 0x1a241c783270952) (w 0x12e42f388730f7e 0x16dc18384c10bee 0x137428444578f66 0x22ac27c801d0afa)) (q (w 0x9f413f86b50f96 0x73c0fa845704ee 0x1c340f084f709de 0x1f143d987b10f0a) (w 0x1d1c3c5893500f6 0xb843ba872d05ee 0x7863af892b0f3a 0xaf413d817f026d)))) (q (q (q (w 0xc1418382a3057e 0x146433387eb1036 0x7841b184ed09ee 0x1cb417b87470452) (w 0x1e743d887850e1a 0x1f1417087751256 0x1d7c3c5893500f6 0x103448e417f8f26)) (q (w 0x4b401e80490306 0x23242cb82e70a12 0xb8427781f90b3a 0x1f4c49b83c9126a) (w 0x27a024c75f0f16 0x45c303803d024e 0xf2449584710836 0x9fc32e87be807b))) (q (q (w 0x1f2c30a832104da 0x1eac2ad855d119a 0x45c303815f08ca 0xb74238846d0836) (w 0x13a40fa81f9007a 0xb843ba892b0f66 0x24dc49a807b0f8a 0x1e2c3e982f70e8e)) (q (w 0x214a01ec0490ebe 0x9f42da82a50546 0x7f40cb895b0192 0x1e8a024c2f70e8e) (w 0x17bc23780d507f2 0x181c31181071036 0x124036807d0726 0x36c326404985ee)))))) (q (q (q (q (q (w 0x5dc0d9832109c6 0x9402382dd003a 0x27c02280f301e2 0x1ad430f806d03fa) (w 0x221c02a80fd11ee 0x1e4c1e487b30d96 0x13d41b187d3126e 0xbdc3a38229007a)) (q (w 0x24ac3ce878b126a 0x1cb4104869d0ebe 0x1dd403d87c502fe 0x13d41b1804905c2) (w 0x24dc3a38229007a 0x81c34e872d05ee 0x1e740bf82090406 0x1f1417087751256))) (q (q (w 0x1d7c3c5893500f6 0x352012c7930792 0x36419586231036 0x164c3d183271326) (w 0x12dc3df809b03fa 0x1eac1ec851d06a2 0x1e4c3e2803f02be 0xf61b1825f0746)) (q (w 0xc9c06c832b04cd 0x12dc2c987bf0f46 0x14740cb835106ae 0x58c0fe817307b2) (w 0x1ad4036807500ee 0x221c07e88f70c3e 0x1ec43c2803d0d96 0x1d7c3c589350f3a)))) (q (q (q (w 0x81c10189370792 0xd8c0f082090d3a 0x1f143c980250746 0xbf4277877500f6) (w 0xf649582e104be 0x17dc064889b10a5 0x9dc2f683030d6a 0xd641ad89e30392)) (q (w 0xb9c0af83d90636 0x167446482bb0a12 0x1a7401e84e903ea 0x1ecc1b181e10412) (w 0x1ec3e287750f3a 0xe8c3c983c9126a 0x97c17e87d3004a 0x1d7c3c5892b05c2))) (q (q (w 0x9f415088f6807b 0x9b406286b5026a 0xd441ad852b006a 0x11c407b87b30636) (w 0xfc48b83d8807f 0x11c420d81170c0e 0x1dd4495879d0ebe 0x7d40fc807b05c2)) (q (w 0xbf449b803d09ea 0x24d4170892b04be 0x11ec012875f0f16 0xf61b88a22804b) (w 0x31c3d180d91279 0xbdc0fc87470fba 0xdc427a803d0892 0x1e743af878b004a))))) (q (q (q (q (w 0x24f43d140259256 0x22b201fc39f11be 0x1d1c01f808b010a 0x1254495879d05ee) (w 0xfe3968371004a 0x152c15385e10119 0x1d403b80d102e6 0x17242f88137026a)) (q (w 0x12cc0e781fc808b 0x74197857d05ba 0x9dc13f84310f96 0x17dc31c83030916) (w 0x58c3d583ad008a 0x1e1438688f70d6a 0x7fc39684950f62 0x82434e82070406))) (q (q (w 0x139c0288606803b 0x221c2ce8815020e 0x1e2c07b801d0576 0xbdc3a38025092a) (w 0x1f1401f87930e5a 0x1e74170877500f6 0x1160ff875f1256 0xaec2ce84e508e1)) (q (w 0x11e012875f0f16 0x7f446481a50a11 0x4f423884eb09ca 0x11c00e80fd0d96) (w 0x9424a878b008a 0x1e4c39682f70e8e 0x1dd403d87c5007e 0x1d7c495879d05c2)))) (q (q (q (w 0x134c3cf401d83fe 0x1e8c19089e3102e 0x11bc27283f907e6 0x240c24a87b308e2) (w 0x1b417b87470f16 0x1e403e817d03f6 0x1cb4104869d003a 0x1ec3e2803f0f26)) (q (w 0x24ac3ce82e10eea 0x11e2022c0250ebe 0x12242458395069a 0x9e43d5823f075a) (w 0x18e435a830302c6 0x172447b88410bee 0x4dc36588870b9a 0x5f402280f7020e))) (q (q (w 0x74036807900fa 0x1e1438682090d3a 0xbdc3a380250f62 0x1f1401f87930e5a) (w 0x1e74170877500f6 0x25ac229401d9256 0x17244bf87a30856 0xc1447b85f70d6a)) (q (w 0x41c05880b9110e 0x1cb417b87470f66 0x24ac3ce82e10eea 0x1832022c0f7003a) (w 0x122c2038381069e 0xeb424485190a36 0x1a742d581630f56 0x268c03a807701a2))))))) (q (q (q (q (q (q (w 0x225441e8137026a 0x17f42ff86b50b92 0x1c3418288f70bee 0xc22024c7b10f0a) (w 0x146446686670ff2 0x1394303838508da 0x1674084803b09ee 0x12415d88870b36)) (q (w 0x12543c580f7008a 0x1cb417b8747004a 0x1ec3e2803f0f26 0x24ac3ce82e10eea) (w 0x12f2022c01d0ebe 0x13041918509034a 0x139428d838f1192 0xec238838506c6))) (q (q (w 0x21cc44a86cb027a 0x1242fb85fd01fa 0x740228047060a 0x1e4c39682f70e8e) (w 0x1f140128495007e 0x1e74170877500f6 0x763af892b0f16 0x1eea012c6350a31)) (q (w 0xdc448c403b8162 0xfe2068471118a 0x17aa022c04301e9 0x24641ec4047864e) (w 0x4840e288348093 0x111414387fa80a3 0x2fc33940558f4e 0x834284848b0aba)))) (q (q (q (w 0x1cc41e883f002e 0xeb428c80250cca 0x11b440683630ea2 0x1d7428284f703fe) (w 0x4143ce89b709fa 0x4bc04e8068804b 0x1414012846f081e 0x167418e801d0b06)) (q (w 0x13f4024848c804b 0x166c2ce852d0822 0x9618e802510d2 0x1263ac836b0641) (w 0x1ee03e81a303f9 0x22bc493883f002e 0x13a443489610f3a 0x246407b8843020a))) (q (q (w 0x11bc23687510a12 0x14b42ac855d0822 0x166c27e8505081a 0x160c02480250b3a) (w 0x203c3ad4025803a 0xeb44108323064e 0x87c45788690ea2 0xd8c1b884e5038e)) (q (w 0xf8420583eb007e 0x1d743ac846f08e2 0xb6c2ca812909fa 0x11bc2068596807f) (w 0x160c012803f0252 0x4a4481403f803a 0x1d64012803f0642 0x1e9a012c01d0b06))))) (q (q (q (q (w 0x1cca01fc73311ee 0xbdc01f404991ee 0x1d6400383ff04da 0x12201fc31b0632) (w 0xa2c05d404985ee 0x26c439984310342 0x171a042c3e111ee 0x2143d3804b1156)) (q (w 0x60c1fc80b5043e 0x4ac4f18017007e 0x9418d83190eb2 0xb6c2c382d30576) (w 0x742c1812908de 0x2d405780f4807f 0x22ac14b883707fe 0x137418d83190096))) (q (q (w 0x8ac28a81388097 0x9f42fb88530b92 0x2162c188330192 0x1d740508515098d) (w 0x11440ef886907fe 0x1ccc0a9843108ba 0x137402587a7010a 0x1be43a7875913c6)) (q (w 0x261a046c31b0b06 0x1b8c3d3844513d2 0x1bec13683fe8137 0x27618d83190eb2) (w 0x9408c808d007d 0xb6c2c382d30576 0xdc43a8836308de 0x742c1812908e2)))) (q (q (q (w 0x236495879c807f 0x4140a5403f807e 0x55c1d68054813f 0x4bc1b880690ea2) (w 0x1b8a057c6e308e2 0xfc2ce405580aa 0x249c0ab883e807f 0x22bc07080f4817f)) (q (w 0xd5c4b240c78862 0x3143a8804506e2 0x1d4205fc80b017e 0x2fc1d183ad117e) (w 0x3dc4218043018e 0x27c3ce8483015e 0x5643a640438632 0x4f40ad88690086))) (q (q (w 0x742c184fd0eba 0x95c01f85950a86 0x9418d856104ba 0x1b41b887dc8087) (w 0x144c1d681370ea2 0x2bc143805501ee 0x1e743d384450dc6 0x1e5a02ac319013e)) (q (w 0x574399883f0502 0x111402a874d05d6 0x742c184fd0eba 0x158412e86e30a86) (w 0xc6c09e803f0b2a 0x15602187a7004a 0x1d4c06284310675 0x4d42b687050ea2)))))) (q (q (q (q (q (w 0x17243f789a31222 0xc1c07b85f70bf6 0x1d34104812f050e 0x57c0b0883f00d2) (w 0x10c3d3805510d2 0x158412e809f0f3a 0xc6c09e83190dc6 0x160c27e875d004a)) (q (w 0xfc2ca8543003a 0x1e7403887328087 0x22040a681530ea2 0x137418c875911da) (w 0x16c4112826280ab 0x4d447b85cb05a2 0x1bea034c0c90b06 0x11c41fc84e900f6))) (q (q (w 0x5c03480f708de 0x1d340b6849d0406 0x15f413b82930386 0x1be43ab85870232) (w 0x4c40da84fd0eba 0x1a62c181530e66 0x1394193862b0eb5 0x1a410f852b098a)) (q (w 0x21a41d687a709ba 0x4f42ad850900aa 0x942ca80430636 0x160c01f84fd0eba) (w 0xc9c4374069803a 0x87c29584c509ca 0xeb4034845106a6 0x142402a886909ba)))) (q (q (q (w 0x10c18d813d0ab6 0xfc27e875d0b2a 0x1e9c00e8583004a 0x210c1f1842c80d3) (w 0xdc4238852b0fba 0x1d42057c31b0632 0x10c3ac80af00d2 0x1a600e8583004a)) (q (w 0x41404f80c108dd 0x4f418c80690f3a 0xfc2ca80250636 0x1e72034c0430ab6) (w 0x1d6c399821f008e 0xcbc0a98331020a 0x12c455829708de 0x2bc3a883ad00d2))) (q (q (w 0x142426e805510d2 0x1d642ca80430ab6 0x1d74012813d0632 0x742c1803f09fa) (w 0x1d6a023c59b0087 0x130426183230976 0x1561d686611272 0x15445783f90139)) (q (w 0x13943718751002e 0x11c4025836306e2 0x56c434812908de 0x943ac804705b6) (w 0xfc27e875d09ee 0x1202023c01d0b06 0xed404d854706fe 0x160c3a78757088a))))) (q (q (q (q (w 0xa1c18185fb0fde 0x19a2025c7a70dc6 0x113441f848d0412 0x2254025886902be) (w 0x1b8c14383030bfa 0x1e9c1a581191212 0x244404287328097 0x17dc00b85c905ee)) (q (w 0x1d4437c874f060a 0x145402440558b06 0x1cca024c6f90e9e 0x20cc26e843102a6) (w 0x21542fb86e3083e 0x4e42e585c90bd2 0x28423783e10092 0x5c03d81831086))) (q (q (w 0x211c41f805503fe 0x85c1b884e90ea2 0xb6c025821f0a56 0x161c08c82bb05a6) (w 0x1d7427b80250636 0x742c1803f09fa 0x11c3d381310086 0x9604680430b36)) (q (w 0xfe13e80c90fd9 0x10e29785310909 0x11e06c883112a9 0x1ea2024c3830931) (w 0x13ba025c3a90cf2 0x16043e1405583aa 0xec41ca40698eb6 0x2360678420810b)))) (q (q (q (w 0x2dc0bc409b8876 0x27e00285a4813b 0xc0c3bb88f30d55 0x172c2e487ef0bee) (w 0x1aac4d88768815f 0x22ac02240bf8db2 0x6b41394045851a 0x31e1a480f48183)) (q (w 0x149a068c439090d 0xfac23740d58422 0x265c298867e81b7 0x3c6193881681c3) (w 0x268a079c4d90a4d 0x191a083c2090bba 0x1d3c00141098946 0x13c00a811b0df2))) (q (q (w 0x28c07780ed0546 0x206c2e183030272 0x243420f86330fd6 0x117c24640038196) (w 0x26841cb401586b2 0x18bc40d8841026e 0x1012051c41d0c66 0x83403d40ed863a)) (q (w 0x46625084e080f7 0xa1208dc18d0651 0x96c12c4127863e 0x41e1d881068253) (w 0x112095c44f0409 0x2a42b6404581be 0x1cc02340a9883e 0x20f450c40df864e))))))))) (q (q (q (q (q (q (q (q (w 0x4be4e1841e825b 0x30a001c43f0005 0x9d409c40c3824a 0x52e46386d4827b) (w 0xb1c0278019014d 0x25544bf8723132e 0x1fac40d85ef0606 0x13e09280f48033)) (q (w 0x29e3ee833d0739 0x3e00780730e4d 0x496422890f0c11 0x15c02dc05b08e1) (w 0x56621d893882af 0x57635482870ec1 0x1bb20b6c88303b5 0xf94399414b8296))) (q (q (w 0x1dcc13f87c682e7 0x824342417f8e8a 0x82424e41a18dd2 0x1b0c1678762836b) (w 0x155423241c5910a 0x75613f88528393 0x241c1b888cb1095 0x13b408484f483bf)) (q (w 0x7863cd87908213 0x7d63a180d90dcd 0x954284829305cd 0x6340c8850883f3) (w 0x9417341fb8326 0x1674464805d03c6 0xdb4281890309e2 0xbec3ce42058f1e)))) (q (q (q (w 0x17bc42d801701c2 0x286413e86450c72 0x87c434875d0f4e 0xf8c47682b31156) (w 0x7ec3c7874d040a 0x44400e85830862 0x205401240e19126 0x140c1f140258f1e)) (q (w 0x102c02e852b09e2 0x8361bb846d08e2 0x140c2ce8a1f09e1 0xbb400b421786da) (w 0x85a070c0e1044b 0xc8410282ed041a 0x3842c883c70b72 0x85a070c1fb0f1e))) (q (q (w 0x240c102805d05da 0xdb43c7850309e2 0x156c070887e840b 0x7e42bc420d8f1e) (w 0x13e42ac88d70a0a 0x3840fd878f0642 0x142210bc025040a 0x8f424a878f0f6e)) (q (w 0x134c26e85090a0a 0x85e106878f042e 0x83428485050479 0x47c4b942298f1e) (w 0x17dc0b1830310d2 0x16d42f38645107e 0x364391897912ea 0x12f40cb8593043e))))) (q (q (q (q (w 0x1f640b188688457 0x25e44ba8623107e 0xc8c19a821f01b2 0x1e7414c874d0456) (w 0x1b0c00b82fb05da 0x94070801d0b06 0x81427c82170f32 0x16441bb836303f6)) (q (w 0x141411484f106e2 0x4443c7820d0a12 0x8a63e98016843f 0x834284821f092a) (w 0x1d3210fc2770f1e 0x224c10f422b92a6 0x87e10b80e10afa 0x76a0dac3b70369))) (q (q (w 0x11c402e811705f6 0x4f211ec4e90836 0x60c2c8841b06c6 0x1b403c80810192) (w 0xbec0fe807b0f3a 0x1e3c0da883f002e 0x20fc10488c080f3 0x21a424683d30746)) (q (w 0x167427b823d00f2 0x3840a981110f32 0x70c0df8277042e 0x7e446b83210f4e) (w 0x8143c780250312 0xa5c149822b03f6 0x38410b857d043e 0x27e4473859c80f3)))) (q (q (q (w 0x1e403584fd09f2 0x7ec1028025041a 0xe9c3a5406b8f1e 0x5c17d81aa80f3) (w 0x1c52040c07300f7 0xc6c0ee83d50a72 0x180c14740e189ae 0x8bc07f411180d2)) (q (w 0x4f60c5864909be 0x6aa0a9c35d10d9 0xbe40d541b592fe 0x7e63d286a083bb) (w 0x7ee3dc85810ead 0x123c24984ab00d1 0x1dcc1d68766841b 0x7bc22887d0842f))) (q (q (w 0x1ac19187f50c06 0x8ae1bb8a20843f 0x7ba117c3ad0ac5 0x65c47084af0c06) (w 0xa343f8425980d2 0x180c3e881ee84b7 0x15442ba425d8646 0x99e03584d701c2)) (q (w 0x9b6249862b0211 0x64c0c681910e29 0xc8c45a8602831b 0x1b431c885b083a) (w 0x45a0c9c8050916 0xe8c1c5806700c6 0x1a6435281310326 0xf8420d850700d6)))))) (q (q (q (q (q (w 0xdb423880f708da 0x79447d804a80c7 0xe8c1e1838b00ca 0x180a025c50706da) (w 0x12c4bd832311de 0x18c0d5810f030a 0x11b420d847107c2 0x1a9422a81ef0862)) (q (w 0xdb4035869908c2 0x64a025c18d1156 0x23ec0d58563075a 0x22a40eb810f0cfa) (w 0x3dc23683e103de 0x1ac469836d08e2 0x219c31340638e2a 0x1a4032c6a50cfa))) (q (q (w 0x22c51583a080cf 0x11b41f086a500ce 0x19e03588d306da 0x158c079c20f01e5) (w 0xe8c2b5867d075a 0x7bc031818300ce 0xdb420d87150d4a 0x19e47c811080c7)) (q (w 0x10c40258063002d 0x634455846108aa 0x1a41d180648097 0x11d426f857680c7) (w 0x63423683e100c6 0x1ac4ff85510316 0x18e1b68291070e 0x130426f820d1425)))) (q (q (q (w 0x189c31786510aee 0x15440c580690c06 0xdb423683e100d6 0x190c28b40658cfa) (w 0x118c03284930a7a 0xa44236806b0aa2 0x10c422a81ef0096 0x1960c688ab06da)) (q (w 0x1944b28931030d 0xdb402580630836 0x116c23088ab03de 0x10c40c6845508c6) (w 0xe6c1f7823c8097 0xee41e183b313fe 0xf1c238832108ce 0xaa2031c3710b72))) (q (q (w 0x6aa032c5510c86 0x64e00b82fb1286 0x13042bb828900f2 0x123c24981110c06) (w 0x25ac07b83e100ca 0x1544218836d08e2 0x12c20b818f00c6 0x195a0f2c06b031a)) (q (w 0xebc01b81b70b76 0x286424580ef064a 0x6640cd857704ee 0x18e410684af0982) (w 0x18bc42d85c30ca2 0x159c067809b0c66 0x15443f8843103f6 0x162430180690cfa))))) (q (q (q (q (w 0x12c20b818f00c6 0x6340f288ed0d4a 0xde0358065091e 0x260414483e100cd) (w 0x194247803700f2 0x7942c485510862 0x1ac025818f00c6 0x246a01bc417031a)) (q (w 0x18c23383210d32 0x18e1b885b9078e 0x64a033c1cf002d 0x10c4476890301ee) (w 0x224c03c409b831a 0x105c03186030136 0x26e0c6806b0096 0x124c40383f50211))) (q (q (w 0x23b4481836d0136 0x26e01b818d00d6 0x11bc05b82f70475 0x10441f8853f006e) (w 0x12c20b809b08ce 0x6aa04dc01700d6 0xeb417d8109898a 0x1174352867d0fe2)) (q (w 0x105c031835d043e 0x26c035818d0096 0x82c38a404b802e 0x12c2b180f30a4e) (w 0x26c1ae8357002e 0x8644084037806e 0x634035803703de 0x2c40be8540806f)))) (q (q (q (w 0xddc215846f0c0a 0x12e40883f712c2 0x20403c80f10355 0x15f40fc8271028a) (w 0x12c0f784d701c2 0x1e2031c06b006e 0x15f41388145036a 0x1ac01b804b03de)) (q (w 0x188c40d846f01ee 0xd8c1b083a3071e 0x8c018803704ba 0xdb4190837702fa) (w 0x124c29f854f031a 0x8e1b8867d00d6 0x194c35286211325 0x13041ac820d091a))) (q (q (w 0x18c2b180230137 0x19f41b1804b03de 0x124c12e806908de 0xc842a8803706e2) (w 0xdb4035853f0a9e 0x26c0f74023831a 0x1a433e83630096 0xdc1b8849304ba)) (q (w 0xdb4035854f0642 0xbec0da4063831a 0xdc02581ef002e 0x4243f8409b80d6) (w 0x26c03c828d05f2 0xeb44c986231036 0x12c0f7848d0d4a 0x11bc07b867d06c6))))))) (q (q (q (q (q (q (w 0x15f41b8825d00d2 0x1e204dc03700d6 0x4ec06c80cb04b6 0xd403681470356) (w 0x187440d864f04b2 0xd6c1a8838f0c46 0x7bc2be809b0746 0x3dc33e83630096)) (q (w 0xdc1b8825d08de 0xdb4035854f0642 0x5f42478063031a 0x1ac29f849306ee) (w 0x82c00b40238046 0x27e42be81c30e2a 0xc84011856309ae 0x63429f854f0aa2))) (q (q (w 0x1ac01b84e506da 0x18e0ac87f08047 0x8c29a82690af1 0x8ba011c03700d6) (w 0x12340fc86a504ce 0xe3c1cb83a30102 0xdc433e8363006e 0x19f41b180628137)) (q (w 0x112031c6a506e2 0x99c2b140458186 0x18c1d783ad03f2 0xdc02581ef0d4a) (w 0x18e1b8867d00d6 0x244401a813f0355 0xd443ff80b304d6 0x206c031848d06b6)))) (q (q (q (w 0x12c0f7809b0c46 0x1fc407b806b006e 0x180c269821e80c7 0x1ac01b804b03de) (w 0x5ec02280630167 0x150430883210aa2 0x63401183170a76 0xdc41bb836d00d6)) (q (w 0xf340fc402388de 0x1c4c3528073091a 0x7bc0c687f1125a 0x3dc33e83630096) (w 0x14fc2a7810d0356 0x2074249825d016e 0xdc1b8846f0046 0xa34063404580d6))) (q (q (w 0x2ac0588037008a 0x2dc29f854f0642 0xdb4035846f0046 0xf2c04d4045831a) (w 0x2074249825d01ee 0x14fc2a7832106e2 0x1e40c6836d016e 0x8c08681ab008a)) (q (w 0xdc02581ef08de 0x77403c402380d6 0x215421180cf0196 0x12c0f7809b0c3a) (w 0xc8405983e1006e 0xdb4035802307e2 0x1163f88371031a 0x2ec03484c10485))))) (q (q (q (q (w 0xdc14683010afa 0x1e406c807a80c7 0x193c21180c500c6 0x11404d861d10aa) (w 0xf841f883210166 0x12c0f7818d0046 0xdc41b6806b006e 0xfc419088070047)) (q (w 0x19f2022c18d00d6 0x7e402287e91432 0x8345098563104a 0x18bc42d86510c72) (w 0xf841f8841d0642 0x8c0c6847108da 0x12c0f786a50876 0x13043f8806b006e))) (q (q (w 0xdf442085d8808b 0x2364410862f032a 0x11b41f0841d0222 0x158c483867d075a) (w 0x135c1aa835900d2 0x14a4260804509a6 0x7bc352843b0046 0x1fc403580370096)) (q (w 0x1b0c2c086ce808b 0x13cc13387c880c7 0x122c01b867d1432 0x1a401083b280d3) (w 0x243c24581250746 0x414087863900c6 0x24b420e81ab10b6 0x11b420d80f707c2)))) (q (q (q (w 0x7bc21d802308e2 0x8603580370096 0x15d427f854f0641 0xe8c1d685630a42) (w 0x18e01b818d00d6 0x10ec23683e112f5 0x25940bc839a80d3 0x19f415a89310836)) (q (w 0x8403483a300c6 0x12c0f786a5008a 0x1fc4011806b006e 0x107407584228043) (w 0x16f442a87d7012e 0x188c30e82fb02aa 0x20433180850356 0x212c2b181f90cfa))) (q (q (w 0xf841f88875079a 0x11c423683a301ee 0x7bc0c68021091a 0x8c03580370096) (w 0x19413640218fe2 0x6340ef86030926 0x1ac01b804b03de 0x5e2022c3230046)) (q (w 0x22cc40384bf035a 0x1fd4266839b0a92 0x20140d540638926 0x1a041d1806d0112) (w 0x27c48383a108ea 0x3dc1f8806304ba 0x634238846d0836 0x1a9421d83230046)))))) (q (q (q (q (q (w 0x12c0f78021008a 0x863f8806b006e 0x11d4340808b002d 0x27c022c9070742) (w 0x106c1f8806304ba 0x634191847108da 0x8c03580370096 0x1160c6804480cb)) (q (w 0x29c27685330131 0x6343408333005a 0xdc025809f008a 0x106c238846d07e2) (w 0x1c52022c06b0046 0x25942b58069830e 0x27c02284750992 0x11c401b804b031a))) (q (q (w 0x8c23683f10836 0xf443b404580d6 0x114249839b00c6 0x8c20d847100d6) (w 0x1544128853c808b 0x9c01880f50e2a 0x11240bc85ed07ea 0x1a641cd80631166)) (q (w 0xdc0c6806b0926 0x8c20d84710042 0x17b41af850e804f 0xc64276806383ce) (w 0xdc025818d0686 0x1ac011846d0042 0x15ea03dc027008a 0x1ac38a84df0aa2)))) (q (q (q (w 0x21c01a4081806e 0x233c0fc403581ba 0x13a042c06d00e6 0x45c04287db018a) (w 0x68c02080350356 0xe1c50983890102 0x79c03185ed0632 0x63403d84ed0892)) (q (w 0x1ac01b804b03de 0x3dc20d80650042 0x8c23683e108e2 0xd601380450cfa) (w 0x11b429980370af1 0x17b2020c06b0046 0x63401a804100ce 0xc3c30d40358042))) (q (q (w 0x1224027c38f06f6 0x1a9421b8433075e 0x6ac0a781f902a2 0x20f420e842301b2) (w 0x7bc0fd862112b2 0xf8403280370096 0x19f4035802308da 0x841468079008a)) (q (w 0x8342608574808b 0xdc02080450ca6 0x8c236853300ca 0x8c01a84f500d6) (w 0x60c0c28068806b 0xd6011841b006a 0x8401b869300d5 0x11c45068034808b))))) (q (q (q (q (w 0x72c0fe40638046 0x10414681b3002e 0x634022800d00c6 0x17400280270042) (w 0x8c238803500ae 0x13d429981c6800b 0x11b401a805d000a 0x8c035803708e2)) (q (w 0x107c22c80be800b 0x11b409180f707c2 0x934272865b08e2 0x9dc149828b05ce) (w 0x62c4a582bb055e 0xf8c0f788ab0862 0x15343798503038e 0x3600285cf00d6))) (q (q (w 0xd7427288fd0641 0x23b400682d507be 0x173c0e388ab07c6 0x1437985030a9a) (w 0x54c09e400d80d6 0x342ed82550c92 0x1bcc4a585cf09fa 0x160358005055e)) (q (w 0x107433f87f703e9 0x3620e8803083e 0x46a007c00f0e05 0x182a010c4fd12da) (w 0x83c4a240238c9e 0xd607688e4804f 0x207201bc0070c59 0xbbc15940418926)))) (q (q (q (w 0xf1c2dc8320808b 0x484028821c80c7 0x196043801680a3 0x16e02d894d0dfd) (w 0x2012032c13f00ca 0x241c1d1843113aa 0x14395816a80cf 0x3dc40284390eee)) (q (w 0x19c3e88769138e 0x1fc483876b0746 0x1dbc036837103be 0x19e01680650db2) (w 0xab421887d10ed1 0x4dc2e68841100a 0x1ae1fb858e80d3 0xebc347807d002d))) (q (q (w 0x19436c806d00d2 0xb439787670ee2 0x189a034c0670056 0x1864468832d0da2) (w 0x189c00282b680f7 0xe94156861d10aa 0x1d341de810100f6 0x1db4023873505e2)) (q (w 0x3dc4d586fd0eca 0x1b64009806d00d2 0x1d9c3b8876900ca 0xb4397806b0e62) (w 0x1c4a034c0670056 0x1ee23780f713ba 0x1b4051807d87c2 0x1fe03587690db2)))))))) (q (q (q (q (q (q (w 0x1cc436c806d00f9 0x194033876700d6 0x1f6015802d0e5e 0x1ee36c806d00f5) (w 0x11c4355815b0b5d 0x1c4c3ed83630196 0x8c3bb40818db2 0x6541cb80050c3a)) (q (w 0xef4238864b06c6 0x21d43b9808101ee 0x4c37e87650ede 0x1d343b486d90ee2) (w 0x1cd4178807b07e2 0x1fc218807d008e 0x1d9c39880690ed6 0x1b64294806d00ce))) (q (q (w 0x1cbc035876900ca 0x16c009c02b005a 0x1c4c1b1841a8047 0x1b6403687670e62) (w 0x203437f84a7082e 0x3dc02b86ff07fa 0x8e03280130046 0x21c439485050d0d)) (q (w 0x8e40fb81a50e9a 0x150434b809104a6 0xff402088d5122a 0x1dc424988b90dfe) (w 0x19400984170046 0x1bfc02085988047 0x1da400984931172 0x20341a3402b8046)))) (q (q (q (w 0x4c02b86ff0162 0xac011876907ee 0x4e01187690b32 0x19c442881bd0a3d) (w 0xf9c44b83208047 0xfdc2e8846c8057 0x216c20e402d8c7e 0x243698670808f)) (q (w 0x76179801c8013 0x217a02dc439121d 0x196064882b0502 0x1082033c09301dd) (w 0x157a034c3270872 0x232028c05104c2 0x133420a406b887e 0x4196407b83d6))) (q (q (w 0x175430981cd0036 0x11f450d87070c36 0x122c24488990882 0x17fc4398895107a) (w 0x61d685f70bfa 0x249200dc01d0e59 0xbdc38d401d8c52 0x10944b5407d85d6)) (q (w 0x1abc35988e508d2 0x111c35986af1096 0x1acc22688c280ff 0x16fa03fc07f071a) (w 0x113403f86b30572 0x284a03fc44f088e 0x23d435540818926 0x218c0ff82f10616))))) (q (q (q (q (w 0x15142b486770fd6 0x20400d82b90d72 0x113c35b844d0862 0x13fc29280ed0982) (w 0x1acc22388a311ca 0x10944fe408180fe 0x1acc2c385a1033e 0x1fc223844d089e)) (q (w 0xa5442740818102 0x76c17b82ed0d56 0xaec114836f0556 0x124c2a184ed10e2) (w 0xae433d85030b3a 0x111c21880810d72 0x239422786b700fe 0x6a03fc44d0d66))) (q (q (w 0x1fc02540818096 0x162203fc6f10f4e 0x6a042c4931426 0x93400d40878e5e) (w 0x236318801a8113 0x1ce2025c02b0095 0x1e52048c68b00e6 0x42049c69f00e6)) (q (w 0x32403f4011894a 0x1cc445407f8426 0xde01b801a812f 0x245204cc7210ee5) (w 0x6a04dc9fd0aae 0xfdc00d409f90e2 0x29e2aa801a8147 0x6a055c53d0035)))) (q (q (q (w 0x124c00d40b38a7e 0x2fe299801a8177 0x6a061c3ed0035 0xff400d40c787e2) (w 0x3762948494819f 0x6a070c9050035 0x1bcc00d40eb88e6 0x3be4b6801a81db)) (q (w 0x6a079c52913c5 0x1c3c00d41018fea 0x426137801a820b 0xbba088c5290571) (w 0x67c00d411b8a52 0x4ee0d4801a824b 0x6a09ec6370035 0x19ac00d413f8a92))) (q (q (w 0x51e2b2801a828b 0x6a0a7c5b30035 0x14a42af41538e3e 0x566308801a82ab) (w 0x6a030c0610035 0x18fc00d416b8b32 0x3fe07f801a82f7 0x6a0c1c39b0035)) (q (w 0x14a43c74185922a 0x64e461801a830f 0x6a0cac52905bd 0x14a4380419f846e) (w 0x6964ae801a8347 0x6a0d4c81d0035 0x25c400d41ad9022 0x6d63d7801a8367)))))) (q (q (q (q (w 0x6a0dbc5290409 0x8400d41bd855e 0x70e0e4801a8043 0x6a012c5290049) (w 0x10400d41c78456 0xae015801a8083 0x142009c0130035 0x240400d40518a52)) (q (w 0xb6016801a8393 0x1120e5c5710035 0x21400d40458a52 0x12e025801a810b) (w 0x1a3a00dc09b0035 0x1bc4491409b8ba6 0x111c15983d8839b 0x5ec1c183210102))) (q (q (w 0xa54161417b835a 0xc36a41cf8e6a 0xdc4406865b07c2 0x1d240b08735052a) (w 0x42e08580390d4e 0x1cac1f58967128d 0x4ac04041db9122 0x1d040ed80791246)) (q (w 0x1cc1e8410b8216 0xe423f86d483b7 0x1d0c4b5802a83bb 0x77449f832707c2) (w 0x73421887410072 0xdb40d641dd8daa 0x1d040ee88e503bf 0x1ce43a486a7039a)))) (w 0x1a2c0ed810b029a 0x76e085873902be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337788649276247558649678742749200413),(1,460550267830307604527801688089),(2,2039994),(4,75264524642111064458494120),(6,846820507706706249576388157522),(7,62266321312731443424788495),(8,134702188298408),(9,105562713768000),(10,128108205777049),(11,174),(12,71946777681974904421364665488796540957),(13,76171477261239070286585970),(14,123323051687096784127180818),(15,132506319446221),(16,9335137992515979124850),(17,75264524664630714949877934),(18,12483534963),(19,1139543212379463849),(21,1040456872812445810),(22,8265109733854554488946),(26,8892375604000980672727),(27,8486470661086043594866),(28,14362787926),(29,1237139),(30,15168299147),(31,2398324453952106733582),(32,127003996086386),(33,4464630027627306311705),(34,9335169526511074746483),(35,1860035030454779974),(36,14027432106),(37,1040456872678228082),(38,114910240563337),(39,826974172819597133426425659462),(40,626472622171486023923079970931),(42,129757540212911),(44,127004197142558),(45,12987070844371909402653),(48,118208976740466),(49,125358889885900),(50,4464359791307088150553),(51,693273021356469244245145993233),(52,103367622153040725921095702),(53,12618117929805699014681),(56,557129238521819793298523873311),(60,138550948839478),(61,75264524642109967228846253),(62,1499200),(63,1013393482733314071),(64,14497276018),(65,16980516981),(66,72846304054483488003965042),(67,127006881923186),(68,1139547610090487922),(70,124259243802738),(71,124258706997422),(72,7600878292668978028559),(73,9150512881256066441231),(74,15975240682192081371148),(75,100949475365900790123454481),(76,886437612163876186140134916160),(77,9150449851753615007760),(78,806238351946498182),(79,129757875617906),(81,14430134386),(82,18943588268311194510422012578941386775),(83,139104664068210),(84,511841506800300719987525046715560516452374),(85,134155586650226),(86,76473450286063868091662492),(87,710652543034858720026270597176),(89,134154512908402),(93,15504007282),(94,111230510470421426278826073),(95,134705409843314),(96,1040455772226838663),(97,118211795902578),(99,14295916658),(102,139104395567261),(103,14161174642),(104,1585333595798208599),(106,1085495067505189009),(109,14430150810),(110,15436898419),(111,31133049957884130555584529),(112,14295449714),(114,6715326496793754263686),(116,117570471175457090184601610),(117,9298276030116244635762),(118,139104932954226),(119,139104060350578),(120,3800421135786149404686),(121,1139547061006008435),(127,1139547610426032242),(128,127558852591730),(129,2398342468350616248334),(130,124259109585010),(131,34156139256653302219358225),(132,9187564043225642942578),(133,74961702783285367091167286),(136,9335169519363175284851),(140,9150670557827942711496),(141,1139547061341495411),(144,139104395854000),(145,963870386419859479),(146,74962256293719261088104562),(147,9335169526510873321641),(148,7969952810479152873606),(149,139103322185943),(150,1932106369059192911),(151,626434233131464576856293310486),(153,240186967199489090452912824335),(157,10537295986),(158,8338896697503398379634),(159,9298240004067467804786),(160,1720479),(162,1026932878649540722),(163,9298276030114096889970),(164,4464634536726975152184),(165,9150449851754554531870),(167,8560329699376724770930),(169,118761685311602),(170,9335169526508390031475),(171,1171595),(172,8338874179505261527154),(174,9150422813657874776121),(180,1585333595798167632),(181,14429667442),(182,56221766037669437796352171),(184,1040445326933483655),(185,9150449853955188408377),(187,91819019944070),(188,94018043199622),(189,9335079440223601016946),(190,124804368777350),(191,9150666030035837517881),(192,1000285777286429109445917474850),(193,127007150391410),(194,134155922456690),(195,16912957555),(198,16913309882),(201,69521647356566916585554034),(202,1139543209829310579),(206,1139543212379734217),(207,124257096065138),(208,8855148803290908991518),(209,76473708761177622731669619),(210,9150670508343744839794),(211,69823804974949733793865862),(212,124255217016946),(213,138550948642846),(214,14430060658),(216,8523413684433464967302),(217,9187564043225642999922),(218,127558852329586),(219,13758840947),(220,3579082725447916797974),(221,297137347494716231541116469282),(222,139104932438130),(225,139100368904306),(226,1135009371148263485),(227,118208037216370),(228,118761685434482),(229,14295883890),(230,12214755382),(231,792356585627828945952193339446),(232,116009685147786),(233,9150422813659485626426),(234,4464404832802530803734),(236,1139543211306008777),(237,74961702828321363364872246),(239,14430085234),(240,8855473096552094556231),(246,1085492868750647441),(247,14362820694),(256,960738189015586725194300145681),(266,8892168412026620747834),(267,8855365002463449587776),(269,4464634540575601393744),(274,193),(275,12322861933837510909966),(278,1441218405574451217),(280,9335137965575863779358),(281,1117024664621293736),(282,1085497817962438868),(285,837769598330101906),(287,123616834470152191827386402),(288,8597218685024632193230),(291,1121528813870317752),(293,4464634540573453680696),(295,851282596369686674),(304,1139543210836074669),(313,127008761258150),(321,2398346976348290105366),(330,1116998272919207993),(344,13577312602188029493265),(345,1139543212178481356),(354,7084252354570109820987),(363,15101263953),(372,15168282794),(383,7627097208897392872371151748735037),(402,436896997912944662),(406,181424519471114),(412,238046347968526),(413,1040450275608486038),(435,13282196222757367775272),(436,1040449725382910157),(469,1121530463808970968),(473,13960339598),(478,123615100291544634567647238),(480,819754099772031030),(486,1026944424327389329),(487,1441218405574606903),(500,1522279351851835410),(509,8855364996965891448886),(516,4169401058206027399182),(522,8560329705974331482318),(525,1654931),(538,1026919683100868776),(542,9335169526511208620205),(548,1017924578943811722),(549,132505111175335),(553,1026940026482163865),(570,1085492868750647503),(572,123314123386407213708361757),(584,15838961803),(587,623993417178057513059625566343),(589,37480722217142522764345388),(598,9150404801458388541468),(602,1139543212178415823),(613,4612231005115496538168),(618,837768498281513018),(621,188022327369750),(625,1117024664621220008),(637,1008923428546789520),(646,3209985700644520189978),(647,1135039063399170220),(649,86744892178375571109584952),(667,3210026235790281293849),(677,14942159955973048975366),(681,1116998270905163831),(689,138554572750960),(706,224308694499386),(721,14351864145614343323654),(723,14315123789751604543522),(724,2312442300355490579888528234397714),(725,15089733908562725388294),(726,14499591230488700059682),(727,837756402579759239),(728,3449143),(730,2066283055127776673814),(736,3449113),(740,3383583),(743,2072805),(745,9150404794861318774800),(747,9335169526511208628397),(751,15839084683),(753,138550679396406),(754,36573585126071831024336951),(755,3383607),(756,10589570575541299847193),(759,3547447),(761,13872496542763753201720),(762,80273610948675),(764,355821206282387470),(768,7896026205551691227270),(769,9298194954326089850951),(770,98416425255046),(773,13208413754460270772294),(774,15052993570294320398402),(775,1116972981198831736),(778,9150666051479267508390),(783,2951834876848101343246),(784,3514703),(786,3187027),(797,1040450824424702118),(800,1062973769357050028),(807,3449191),(808,3481959),(812,1040450275608436886),(816,4169450606599229603919),(817,4169319983513908494353),(823,8560329705972183711912),(824,1121528813870399654),(830,138552291049550),(832,1135039057291722886),(833,1040455772629491847),(835,138551350526011),(842,113643491624268673533354039),(845,13208332681419566997542),(849,9150512907648506642489),(856,123157785501792),(862,13023667059206975119382),(863,1035945575932084363),(868,105565599457344),(888,187),(891,819735405792378934),(895,864771402066083904),(898,931005871798895159290219675704),(899,14315123807345938333762),(913,11437373169657520111647),(914,123615100178952994481725446),(916,864790096045736000),(920,8486466157489234174016),(1002,138555109081147),(1004,12322934001327489499206),(1005,26297162157915291007500302),(1007,139104396050608),(1008,3383655),(1009,139104395894938),(1011,945799907514769422),(1013,3547457),(1015,3449209),(1016,138550948593688),(1017,1017924576259162246),(1022,124258371461295),(1024,8892141388779454971934),(1026,3579064711049407315982),(1028,8855148803293056737310),(1029,3579064711049407315990),(1030,1720527),(1033,132506319184045),(1036,1026937277300465809),(1037,3547423),(1039,1085494518957547689),(1041,102265185525790),(1043,139104395796656),(1044,1441187618846277677),(1046,34155991682700714220847121),(1048,1292580927314640918),(1050,139104396050640),(1052,139104396001482),(1053,2398346971950243561486),(1054,3514721),(1056,3481935),(1059,34155069282443883503075345),(1060,16980517045),(1061,1026944424327389391),(1062,8301989711202151415872),(1064,1121528814205984944),(1065,2398346976349900914710),(1066,3449175),(1067,2810143),(1068,3247018808625449877526),(1069,3383639),(1070,3088727),(1072,139104395681965),(1074,9150593984536427307062),(1077,9150593972441799458873),(1081,3383631),(1082,1085492869623120084),(1084,945858186933665938),(1085,2941271),(1086,64987622063119905343111321),(1092,139104597450940),(1094,188030850195478),(1095,9150593984536695742522),(1097,183),(1098,3481969),(1100,1585333595798102089),(1103,26599578120813522855338001),(1104,1139543212044017839),(1105,1085492869623087313),(1106,1693488165703065656),(1107,18438295717155610424459286),(1112,1695891),(1113,15167873163),(1114,13893157006),(1115,72846488503903778604712080),(1119,13960339591),(1122,16980541681),(1130,14094557338),(1133,34155069304961331884171281),(1134,1085497267669303441),(1135,1040449725315760270),(1137,972895731106144403),(1138,1026944424662982860),(1139,7084401006900703273116),(1140,968389382498336903),(1141,68917073725762763497234582),(1144,126456320385126),(1147,2398346975798534291481),(1149,16174915754),(1151,1396207697397170198),(1153,1679514),(1155,13960339654),(1157,118211594494102),(1161,127007620407462),(1165,1035951623716331725),(1167,1121528813870252208),(1168,3579064714900986707990),(1169,102266796138550),(1170,103375628089502813068115986),(1172,1288061931101593622),(1173,159),(1175,131953878524016),(1177,136351925076083),(1178,16980394189),(1179,15168037003),(1180,3579064711052628934726),(1181,2066283061724846440470),(1184,13577312604388730871887),(1185,3247018808627060531226),(1186,1139543212379472041),(1187,1026944424595849423),(1188,1720459),(1191,16980517052),(1192,13892796555),(1194,1288077325875011598),(1195,1695827),(1199,9335137993064728445102),(1200,118761685926023),(1201,1139527817605914779),(1205,1720525),(1209,1585329197751697487),(1210,34155069282441684479819793),(1212,1072108970797933207916078424086),(1215,1288077325875011610),(1217,1288072926217814033),(1224,1040450275608510671),(1225,100949475365906288218857546),(1227,11437373169657520209951),(1228,125358554308808),(1229,1121528814205984976),(1233,1288072926217846801),(1237,1261651),(1238,679963),(1251,1695898),(1258,1695771),(1260,13892698183),(1274,1085494518957547718),(1275,132506990485703),(1276,132506990485680),(1283,8296332496021207130562548075782162),(1284,103375628089503363965288518),(1289,16175087821),(1292,1585329197751664719),(1298,3579064714901121007638),(1300,1851531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x48a0eec2f30e2d 0x56c08541e582b6 0x57c048410b800a 0x268c0af868a83cf) (w 0xe4051846f01ee 0x7ae0e6814d0daa 0x42c0a681e70da9 0x79c0f2813883cf)) (q (w 0x53436a81eb082e 0x73a09cc10b0e72 0x4e42e485f702b6 0x4e60b08733000a) (w 0x1a9c09185e91305 0x1ce43a4841702b6 0x1b54085815f0d16 0x1d2c0b08735029a))) (q (q (w 0x12320a6c0050272 0x73408581db02f6 0x1d0400281390e96 0x7740ad814d0072) (w 0x16740f485d68217 0x16740f1809f0a16 0x1209cc1bd0a16 0x10f40d1414d90c2)) (q (w 0x5340aa82d901ba 0xa5405741618272 0x180401c895501ea 0x8c4036804d0b5e) (w 0xbec0fe846f0852 0x62412f818f0536 0xb9416c82bb032a 0x12cc258804504c2)))) (q (q (q (w 0x150c29181e309de 0x46c190840d0826 0x58428588c513f2 0x5340aa81e90322) (w 0xb6417e404d8272 0x97c026814d02aa 0x10340a08139032a 0x23144fc811b0642)) (q (w 0x5540f481910a16 0x27d2026c139029a 0x9fc12540af93ee 0x4e61a9863a81eb) (w 0x4f609e81a902d5 0x5063a282b300f1 0xdb439e8939075a 0xcdc1a087390326))) (q (q (w 0x1d0421788e90646 0x10c40d683630146 0x5020a6c1dd02a6 0xdc41b687391432) (w 0x54c21881ad0e82 0x1c43c810b0e7a 0x1b5409a85c90c72 0x53406281dd01c6)) (q (w 0x38e051846f01ee 0x2cc1a984111331 0x2c405b842f0392 0x11bc02f80e30dee) (w 0x17e0518741035a 0x58c36088db0d15 0x1443240b38216 0x1cdc37a80a501c7))))) (q (q (q (q (w 0xeb4241805f0072 0x18e443280468283 0x4fc1f489730112 0xcb41bc831506f6) (w 0xd8c02986190c52 0x1bd43ec8395140e 0x120c02f80390e6e 0x11e05d83ad0a22)) (q (w 0x21cc31c80e31431 0x17c0a08743008e 0x6fc1e040478906 0x6cc338807b048e) (w 0x282442b813680a7 0xef42d5862500ea 0x34c06b860d0e0e 0xc840ce874a80f7))) (q (q (w 0xe8c03d840108ee 0x34444c848b06fe 0x1d0439b86f50e7e 0x2ec509805f0072) (w 0x3bc057832080f7 0x22605d8a1309fa 0x3ac260831b029d 0x6142a180890ad2)) (q (w 0x216c3f7841d07c2 0x219403d86390c7a 0x2ec04280530e92 0xe3402f80390e82) (w 0x13f407640538906 0x1a2c108871680f7 0x2941d183af0242 0x1d0c03c807b10ca)))) (q (q (q (w 0x120c023874500a6 0x34c39987370dea 0x2b2023c05f0072 0x1674044807b0bae) (w 0x40c0ff85e309fa 0x58c0b280910e6a 0x4c4091838d0e82 0x1ccc08586c100be)) (q (w 0x14c059874480a7 0x48c39980470e7a 0x167a023c05f0262 0x61405580cf049e) (w 0x198410d84f70a86 0x49400a873d075a 0x1d1403c80ff0e92 0x106409881230e82))) (q (q (w 0x1d0c08084c10176 0xc8c02f8039064e 0x204c0d84015808e 0x6140ac8011000e) (w 0x133c19080c7020a 0x4040e080151426 0xc9c3a180bb010e 0xe43a080470646)) (q (w 0x95c004400780be 0x83c10582470756 0x71416287788013 0x562c685e48023) (w 0x5a023c5cf0319 0x11c251849f00aa 0x107c42e856e808f 0x440e2874c80a7)))))) (q (q (q (q (q (w 0xa401888b48023 0xc644980b501ce 0x13d202ac1571169 0xa402a817902fa) (w 0x109c05a88b506e2 0xc82014c1430062 0x11c2294031808e 0x1ee023884a80ab)) (q (w 0x23aa048c04711c9 0x11c45140ad808e 0x2d602382b28167 0x492071c0470221) (w 0x11c21a40e7808e 0x3b6023814481d7 0x21d207fc0470799 0x11c23a4101808e))) (q (q (w 0x41602381ec8207 0x12d2088c0471031 0x11c01a4123808e 0xae023802a806b) (w 0x18a092c047128d 0x11c0224063808e 0x12e023804a808b 0x21200dc0470035)) (q (w 0x11c0bd4085808e 0x2260238088827f 0x482004c0470011 0xe8c40488491002) (w 0x10e402d848b0dde 0x1df406c888c808f 0x2644014833a80b7 0x25fc14f83028053)))) (q (q (q (w 0xda20a0c765132e 0x50e01480550776 0x24a40a2c2f30e9d 0x36426d86331036) (w 0x9f42188066829b 0xbb43b2848d007e 0x170442083910746 0x1cc4c185cb0b9a)) (q (w 0x1ab403f815f0d22 0xfe187830d02b6 0xbcc3a780fd0bf1 0x3dc06d406780e6) (w 0xb3c0a688f70efa 0x8d43c487650d5a 0x149c090816702c6 0x1a441eb821111ba))) (q (q (w 0xfe01f86c700ce 0xfac2a185450309 0x130411a878901ea 0x149c29281210f0e) (w 0xfac43e4155923e 0x23dc3568155020a 0x4c417687650582 0xbcc3a780fd0422)) (q (w 0x1b1c03386910d8e 0x19e363814d0efa 0x53617985810e9d 0x24024813907b5) (w 0x266c10881f103e6 0x253a004c4fd10a2 0x3d2024c3cf0576 0x253c26082bb0106))))) (q (q (q (q (w 0x27a041c4fd0a46 0x1e1c04181f1004a 0x13f417687650012 0xe34179814d0f12) (w 0x1e1a004c067007e 0x50413b827f048e 0x18cc3f5881b0bde 0xa43be80d909b6)) (q (w 0x7c01540298eca 0xa4012801f8176 0x514004877b053a 0x250c0a1877c807f) (w 0xb0447b84310d5a 0xbcc3a780fd0052 0xc343b2803f0d8e 0x2617680090ef6))) (q (q (w 0xa605d8a130095 0x1b6a004c0090e39 0x4f201fc00905ea 0x12e01f825f0176) (w 0xc411d80b701c1 0x63c0268a13028e 0x97c05780230c82 0x1b6c17d803f0176)) (q (w 0xe6422540238012 0x134440f8345036a 0x5b407581b10306 0x13f405d8147092e) (w 0x8d2033c50109fe 0x62c00d866f018e 0x13fc015810900ce 0x97c17d802309fa)))) (q (q (q (w 0xfc05d80090db6 0x1d3a004c5830096 0x1dfa004c009007e 0x1e2200dc6ad02a2) (w 0x28c40640238afe 0x3644ea8134807f 0x36444686331036 0x12e3be82fb0db6)) (q (w 0xe8c26080d50d21 0xe5c1c784ab00e6 0x223431788410ca2 0xc4c187830d01b2) (w 0x19e00487810efa 0x27e3ef814d0f11 0x1dec03382fb0db5 0x40c016404b8096))) (q (q (w 0x3bc41a82110166 0x16043c4809f09fa 0x19e02582f30e9e 0x143c3409f8982) (w 0x1f84218866d0ade 0xfc03384ab0482 0x12c179809f0146 0x243c08313061a)) (q (w 0x8a033c5830097 0x374033874f1142 0x1d3a004c0090096 0x2438e40238b06) (w 0x14179871c8013 0x9fc17687648097 0x1c74004804b0f0e 0x10e400d86da8013))))))) (q (q (q (q (q (q (w 0xc3420e805b00d6 0x1c7200dc77d0622 0x21ec00d404b85f6 0xc3400287870c16) (w 0x19e00487830626 0x182c3c382f30009 0x1b6c02d862f0ca2 0xc4c186803f0096)) (q (w 0x243c187810e3a 0x1c741b887fc8097 0x8e02580dd0046 0x12e4b580910101) (w 0x28c31087d90efe 0x1e1c30580670ca6 0xc343a78583000a 0x1e0c3c08313061e))) (q (q (w 0xbcc011877b0012 0x160c0a240238e3a 0xb5c3bf405b8e3a 0xc3c18687d9071e) (w 0x10406788d480cf 0x1dec34185f500d7 0xac317884100ce 0x4f449b89350036)) (q (w 0x142c087870f12 0x97c05d82f30e9e 0x16c38e80090f06 0xbcc09e40098046) (w 0xbdc39b401b8176 0x212004c71d0012 0xdd40a7401f803e 0x1854271803302ee)))) (q (q (q (w 0x8e05d850f0312 0x149200ec5ab0039 0x10442cf4033820a 0x11c420d811680b7) (w 0x21e41f580fe80cf 0x2e005812b091a 0x2aa025c0a30095 0x65c05d81b5114a)) (q (w 0x1fbc13182650442 0xac32c40858b62 0x28c217409f8062 0x30c21540ab8682) (w 0x23204fc02b013e 0xba4030816b013a 0x18605d80ab013e 0x5bc0ba869b0e11))) (q (q (w 0x27e17b8922813b 0x2ac0178341010d 0x2ae089892e805f 0x2c401bc80d006d) (w 0x1dc00e40af8172 0x20343c881e100ea 0x3644bf85cb10aa 0x1c2c05080af0f42)) (q (w 0x43437480b901ee 0x2405588930e8a 0x20340788790803b 0x2bc01b87a0815f) (w 0x1ba405c80b1003a 0x224c3a287bd021a 0x44c49780410156 0x24ba00ec0cf08de))))) (q (q (q (q (w 0x152a00ec01d0de2 0x2430640378012 0x2be00485a28157 0x3a2058c0090e49) (w 0x2424d40b78012 0x30e00484788173 0x62052c0090149 0x2400040198012)) (q (w 0x264b580548003 0x33e06c883112fd 0xf435f80dd0359 0xf64a8805706e6) (w 0x254408a810f1045 0x254401e805d0306 0x1740c140d586e6 0x1764a88373007a))) (q (q (w 0xc8c07b8957019d 0x237c01c80d50742 0x254402b83731126 0x45402e8923007a) (w 0x1fca01ec89312a2 0xf40be803d1162 0x26ac20f40578836 0x15a02ec5f710b6)) (q (w 0x56206ac8bf06e2 0x75c2ef40e98176 0x9241a781ba81d7 0x18e418283071432) (w 0x2e44a040f58bee 0x2e6103820306ce 0x18f207fc90b0061 0x18f40684103810a)))) (q (q (q (w 0x29c17188888213 0xce1088032814f 0x43606c80070e71 0xc1418182090135) (w 0x25cc06887948137 0x2ae22080aa821f 0x17dc34685c91305 0x36403081ee8227)) (q (w 0x12439c4115818a 0x74a09cc7670f2a 0xafc0c0414182b6 0x2bc01b8201045a) (w 0x50e0668728806f 0x3d61d680f50a35 0x4d42fd82a3079d 0xc20a2c513010a))) (q (q (w 0x46e08d88270fc6 0x13f402884fb01e5 0x212426a4051830e 0x61c0288027009a) (w 0x9e2c188930e66 0x212410a894509a9 0x1ccc0c38051809a 0x9e2c180271126)) (q (w 0x17fc000883d02d1 0x1dc19c4001875a 0x25cc05b80af0c8a 0x1de08f80fb01f2) (w 0x6e440584430185 0xd9422180aa815f 0x2dc03a861f100a 0x8fc2d38077015e)))))) (q (q (q (q (q (w 0xc1c16582c7040e 0x943618001079e 0x6449873302e6 0x1d8437c87570b0e) (w 0x1d743a88755075a 0x3d2013c187004e 0x160c01340758cbe 0x132c0428108804f)) (q (w 0x224c3998173021a 0x2240f7888f0ec6 0x1d543b080270052 0x454081816880ef) (w 0x6c399817303de 0x1d741d6801705ee 0x9c3b0875500ee 0xf3c151897e8037))) (q (q (w 0x21403bc5fb0b96 0x1f5403c80ab84fe 0xa40f78893021a 0xa600d80270112) (w 0x1b34060813b0c1d 0x2be07b80fd01da 0x1d62fb882900e9 0xaf4111827910a5)) (q (w 0x80c10386550b5a 0x10cc44a80750172 0x202c0dc85cd0b92 0x5c49b80af12fe) (w 0x1f541d68587126a 0x1ed438887490f8e 0x1d619280bb094e 0x5fc07483e1025d)))) (q (q (q (w 0x4f40f78439003a 0x26b4405401d8176 0x10e400e83ad144a 0x2ec09e81ef00ea) (w 0x9fc35e8a18803b 0x10e400e80790ac6 0x4f40f7810d00ea 0x9c05d80291126)) (q (w 0x1dc0f7401d8036 0x21ac09e8115010a 0x743d688930e7a 0x6e01380bb0036) (w 0x5aa00ec0890cf9 0xbc04686051166 0x512014c0bb00c2 0x4f408a81ef0872))) (q (q (w 0x1e4444987390d46 0x1d443ca878d003a 0x6e01380bb0036 0x19a00ec12301a9) (w 0xdc40988027804a 0x5e2017c01b007a 0x60c047868300d6 0xdc401e802f0176)) (q (w 0xbe364801b8036 0xbc030c0890d0d 0x1f2035c01b0e9a 0x23fc04340758036) (w 0x191419182a50bde 0x10e40b489211016 0x1cd409e811503de 0x85c01780bb00ea))))) (q (q (q (q (w 0x1dac3bb874d00d6 0x10437f406b8036 0x2ec047847102e2 0x1ac1b8803d005e) (w 0x7c4292401b8036 0xd4048823511f6 0x45a017c1010166 0x252401d80e502b6)) (q (w 0xfac23789610856 0xbe17e802f088e 0x61c02480510225 0x7bc3a8873301b2) (w 0x4c4449802f1266 0x244a017c5830036 0x2b4071837703a2 0x123406d847108de))) (q (q (w 0x41c34640358256 0x4c4248800b09ee 0x11ac471400b81ee 0xd40058067022e) (w 0x2e098812b00e2 0x61a01ac0710021 0x1d443ae87330016 0x160c449802f0036)) (q (w 0x10c4d680648017 0x58c0e986a9025e 0x25d4346818701b2 0x1d74399817301b2) (w 0x2c0f785830ea2 0x6c449802f1266 0x69c0af85ae8017 0xd6411980ed07ba)))) (q (q (q (w 0x24d4015848d082a 0x1902017c0290176 0x9cc30a80230312 0x1a041b681af010e) (w 0x2ec0cf80290892 0x8e0178a2905ee 0x384063804101d1 0x4f400f81008053)) (q (w 0x105200fc0290176 0xac018848d06b2 0x17ea015c0bb126a 0xd4017c3cf010a) (w 0x1d843ae873302e6 0x9fc01740358ea2 0xbe3ea801100f2 0x1f5401780ab0215))) (q (q (w 0xa400f802b006a 0x2ec09e81ef021a 0x2e00d800b1126 0x494238896300cd) (w 0x39a00fc03d06e2 0xefc19f83c5004a 0xf406a805700ce 0x4c400d800b06e2)) (q (w 0x1d32017c6c90017 0x4c400d802300c2 0x8e01780bb0016 0x4f4014802b0d0d) (w 0x6c01780bb0046 0x31a011c00b0e9a 0x11b406a807b0d92 0x6c005802306e2)))))))) (q (q (q (q (q (q (q (w 0x34408787c68017 0x8e0b581ee8037 0x2c06e809f0345 0x16bc09482e68053) (w 0x46c4a788b7020a 0xae02284fd0242 0x8443468073044d 0x17dc43980250056)) (q (w 0x1d443b087550092 0xa402689350262 0x13b41b181a301d6 0x160c00580dd09fa) (w 0x3741b888388053 0x2014c0290016 0x24cc2c38751075a 0xa43ae86f90eae))) (q (q (w 0xf41b880268003 0x1ac42c181310002 0x18c00f4001830e 0x239c2eb82e6803f) (w 0x25e2013c849129e 0x248c033807f09d2 0x19dc00b82f7126e 0x160c06e815d0e0a)) (q (w 0x150c2ce8131004a 0x252014c1870b36 0x41c0398667023a 0x1a341d882090562) (w 0x167427b802902c6 0x1d4401286c30576 0x4c40c381b7003e 0x23c449784c30b06)))) (q (q (q (w 0x17cc05e856e8053 0x17ec2fe87ef112a 0x5ca015c4c30606 0x24bc014802b1126) (w 0x944788187004e 0x400589330b06 0x9610787288003 0x82000c0010d91)) (q (w 0xbfc2cd4021824e 0x12402f40298b3a 0xd607b816a805f 0x10e41d681330811) (w 0x10e402e80488077 0x2d4080403d81b2 0x1d5423780c71206 0x1ccc0f78761007a))) (q (q (w 0x10e44d58052807b 0x37c346404181b2 0xc3a886a902c6 0x11bc1f0847106e2) (w 0x1d7426180410eaa 0x224c3998173007a 0x1d8c3ad803503de 0x3dc000800b0ec2)) (q (w 0x240c41380ec806b 0x167405f895e807b 0x8a020c4fd118a 0x1b04011c85301b2) (w 0x3c41d4043895a 0x4340ff820f0422 0x7bc1b8803d0082 0x70c238816b019a))))) (q (q (q (q (w 0x8a007c13108de 0x8e3e7807904fe 0x18bc3d688411325 0xc9c34f842302c6) (w 0x3643ca86b7108e 0x1f1c3a483710a6e 0x5a2022c3630f82 0x1fac31c83cf07f6)) (q (w 0x10e4006863310b6 0x42c39e400d86e2 0x341b8810d03aa 0x5ac1f081ef008a) (w 0x8c237800f08e2 0xa9415188930086 0x4c407b803501fa 0xa2006c0010016))) (q (q (w 0xd5408c400f8576 0xa603780368047 0x8e27e80231069 0xa0a01ac2110105) (w 0x76408c4037914e 0xe8c3f3404389fa 0x16c07f40458086 0x11b415d836d09ca)) (q (w 0x17c09e81c9079e 0x28c022404d8146 0x11407881ee808b 0x1d2400587c10002) (w 0xcc00b40459126 0x13f407780450126 0x9a022c38d0002 0x1d0c034873d0216)))) (q (q (q (w 0x21541c68049021a 0x17dc01781ef0b96 0xbe00580010b92 0x12c016c02d0085) (w 0x1c0f780350146 0xe34000800b021a 0x1140178135002e 0x241a003c893001a)) (q (w 0x2c09c81230046 0x10c00e813e8047 0x48c1d9402f8146 0xbe01781ef021a) (w 0x172409a813700da 0x2c00380230bee 0x1e449800d0002 0x8e50c84310101))) (q (q (w 0x3240e480090d6d 0x191440d8135018a 0x28c3e387ad0046 0x8c3ae40438096) (w 0x13406280370eaa 0x9fc02585f70c72 0x3bc018404580be 0x242c236836d09ca)) (q (w 0x1142e48135018a 0x28c02f813d0086 0xc941d6804e8063 0x100c0b187ad0036) (w 0x33c4a185530ba6 0x1d241938037012e 0x1ed43e087610f8e 0xe3400388930016)))))) (q (q (q (q (q (w 0x172431c85cd1082 0x1ef200dc00d026a 0x10e21c80691432 0x1d5439e886b006d) (w 0x3c0b1809a808b 0x3e3a187450d4e 0x1d742c28245047d 0xdc28683070eae)) (q (w 0x17a4007827f079e 0x27400d8043008a 0x193c44a85f70c72 0x17342e487ef10aa) (w 0x7bc08681350b96 0x34005838d0062 0x1e00380011126 0x5c04589d90fb5))) (q (q (w 0x20341f0837100ae 0x108c03689d8801f 0x215440683e1001e 0x3644bf800f8b96) (w 0x1d243ca803f03de 0x72400486ae8037 0x1d4401b80c50192 0x28c02f803f04fe)) (q (w 0x1a8c08680368013 0xc600087390ea2 0x352007c00f0269 0x7a021c1690746) (w 0x72c088401f9236 0x1b401483b30d16 0x19143f5881b026e 0x1bd400f873d0086)))) (q (q (q (w 0x36406987330e7e 0x7bc018800f01ae 0x2c003801b0012 0x4c40008893001a) (w 0x260ef8054800f 0x3240f786b90392 0x9fc01b80c501b2 0x1c3b187cf0e96)) (q (w 0x1e000800d1126 0x3607b800102d5 0x223c26580150291 0x3e0f787610eaa) (w 0xf84001815b0fe1 0x2c4314400388de 0x1c8c301819b124a 0x17dc31985e7138e))) (q (q (w 0x1b0c1e780f90032 0x36400780030022 0x161c07b800d03de 0x1d8437c8001000e) (w 0x5cc399800b0eb6 0x54c0d240039126 0x15b438280a10862 0x6643f781c70b52)) (q (w 0x4416482cd0b1a 0xa0c2da893b0b96 0x1d5c0038587026a 0x1ccc3ad87610df2) (w 0x224c000800302e6 0x24354400d8016 0x3406280c90392 0x2644987330002))))) (q (q (q (q (w 0x1fbc42a81410151 0x172c00882cd0332 0x25fc28682830b6a 0x240f7800f01b2) (w 0x1d6c39981730006 0x224c00385870ec2 0xe00385810016 0x92003c0a30059)) (q (w 0xf42378041019a 0x3dc07e86c5014e 0xcc17e40098e9a 0x215403481ef000e) (w 0x224c01781350b96 0x1de427e80ef0012 0x1ddc3a681310b02 0x4009800b0ee2))) (q (q (w 0x2600187670ed6 0x1d9c0f787310075 0x262006c0f702d6 0x4f4217848f0646) (w 0x5c09a82f7018a 0x191431c881b0fc2 0x400680a30046 0x1ddc00587670ee6)) (q (w 0x294405400f8006 0x3c0f740118872 0x1dcc10b800d0022 0x1bf400087670012) (w 0x1dac00587710eee 0x33c39a40098006 0x20340f7889307c2 0x22d407b8323035a)))) (q (q (q (w 0x240098371138e 0x9a004c0030002 0x1a1c01088490286 0x4001800b0e9a) (w 0x10fc44f400d8012 0x56c0af86ab0d1e 0x2162007c0fd0d8a 0x58c35580cb087e)) (q (w 0x1cc400786630d1e 0x1d9c3a6804b03de 0x2400587770002 0x36001800d0ee6) (w 0xe341d981cb1099 0x4004800d0026 0xe00280018006 0x5a004c801002d))) (q (q (w 0xd400b400d808e 0x19d441e8042801f 0x97c01f80390d2a 0x130c11286d90dc2) (w 0x1bb437488230dce 0x19d2008c2250002 0x4e261856f025a 0x10c421c80810dbd)) (q (w 0x208c00886dd0026 0x1b9c37686e10dd2 0x97c11280010296 0x89400088228023) (w 0x29c00480828027 0x1c00680388013 0x17fc41e86e1001e 0x7400486bb0092))))))) (q (q (q (w 0x1b6412f80110026 0x6ac11280010dda 0x1e49582250002 0x57c34281a11059) (w 0x130c01582c10d76 0x24013400d8dd2 0x12c00f86dd001a 0x1b5c00381ab1046)) (q (w 0x40a586d90dce 0x1e495825f044a 0x894000892b0dd9 0x208a000c005000e) (w 0x24ac00082250016 0x2c4958058800f 0x140038001044a 0xe11280028003))) (w 0x4001892b0da9 0x6f11126 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h80 h95 h97 h109 h110 h117 h123 h125
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1196,Z2117,Z3619⟩,⟨Z336,Z1404,(R Z2354 u45 45),Z3875⟩,⟨Z632,(R (R Z1627 u16 16) u31 31),(R u117 Z2783 117),Z3991⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1922 34),(R u63 (R u61 Z3128 61) 63),Z4091⟩⟩,⟨⟨(R u65 Z115 65),Z1235,(R (R Z2195 u47 47) u59 59),Z3686⟩,⟨Z406,(R u61 Z1454 61),(R u98 (R u82 Z2583 82) 98),Z3917⟩,⟨(R Z692 u16 16),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2906 u119 119) u128 128),(R Z4023 u23 23)⟩,⟨Z948,(R (R Z2010 u111 111) u119 119),(R (R Z3229 u110 110) u128 128),Z4120⟩⟩,⟨⟨Z175,Z1286,Z2235,Z3762⟩,⟨(R Z509 u66 66),Z1503,Z2647,Z3944⟩,⟨(R u95 (R u80 Z753 80) 95),Z1792,(R (R Z2964 u123 123) u125 125),Z4043⟩,⟨(R u82 Z1000 82),Z2043,Z3434,Z4156⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),Z2268,Z3829⟩,⟨Z547,Z1542,Z2697,Z3972⟩,⟨(R u80 Z819 80),Z1850,Z3015,Z4063⟩,⟨(R u82 Z1103 82),Z2064,Z3524,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1202,(R u34 Z2135 34),Z3637⟩,⟨Z344,Z1424,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3900 u23 23)⟩,⟨(R u109 Z653 109),(R u95 Z1634 95),Z2793,Z4005⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),(R u61 Z3182 61),Z4101⟩⟩,⟨⟨(R u65 Z125 65),Z1248,(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨(R u1 Z426 1),(R u95 Z1474 95),Z2604,Z3924⟩,⟨(R u80 Z700 80),Z1764,Z2912,(R Z4028 u23 23)⟩,⟨Z953,Z2016,Z3324,Z4137⟩⟩,⟨⟨Z186,(R u18 Z1299 18),Z2252,Z3773⟩,⟨Z518,Z1513,Z2671,Z3950⟩,⟨(R u95 Z767 95),(R Z1796 u97 97),Z2977,Z4048⟩,⟨Z1021,Z2047,Z3460,Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1368 95),Z2275,Z3849⟩,⟨Z565,(R u127 (R u95 Z1583 95) 127),(R u117 Z2736 117),Z3977⟩,⟨(R u80 Z824 80),(R u109 Z1880 109),(R (R Z3092 u59 59) u64 64),Z4068⟩,⟨(R u82 Z1113 82),(R Z2089 u45 45),Z3575,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1218,(R u98 Z2157 98),Z3651⟩,⟨Z352,Z1436,(R Z2513 u53 53),Z3904⟩,⟨(R u109 Z660 109),(R u34 (R u1 Z1668 1) 34),Z2859,Z4013⟩,⟨(R u82 Z912 82),(R Z1980 u47 47),(R u61 Z3187 61),Z4110⟩⟩,⟨⟨(R u65 Z129 65),Z1268,Z2223,Z3722⟩,⟨(R u65 Z443 65),(R u95 Z1484 95),Z2623,Z3929⟩,⟨Z724,Z1778,(R u61 Z2931 61),(R Z4033 u23 23)⟩,⟨Z964,Z2021,Z3333,Z4147⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1322 82),Z2257,Z3789⟩,⟨Z524,Z1525,Z2680,Z3962⟩,⟨(R u80 Z810 80),(R u98 Z1826 98),Z2995,Z4053⟩,⟨(R u117 Z1058 117),Z2054,Z3467,(R u117 Z1058 117)⟩⟩,⟨⟨Z304,(R u95 Z1373 95),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3861⟩,⟨(R u80 Z608 80),(R u127 (R u95 Z1592 95) 127),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3981 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u117 (R u109 Z1892 109) 117),Z3111,Z4073⟩,⟨(R u95 Z1157 95),(R u109 Z2096 109),Z3589,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,Z2179,Z3670⟩,⟨Z386,Z1441,(R u34 (R u18 Z2557 18) 34),Z3911⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2883 u55 55) u64 64),(R Z4018 u23 23)⟩,⟨Z926,Z1985,(R (R Z3225 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R Z165 u2 2),Z1280,Z2229,Z3758⟩,⟨(R u65 Z450 65),(R Z1498 u125 125),(R (R Z2642 u119 119) u123 123),Z3939⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1782,Z2958,Z4038⟩,⟨(R u18 Z981 18),Z2039,Z3341,Z4151⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1331 82),Z2262,Z3813⟩,⟨Z531,Z1535,Z2691,Z3966⟩,⟨(R u80 Z815 80),(R u98 Z1837 98),Z3003,Z4058⟩,⟨(R u117 Z1069 117),Z2058,Z3495,(R u117 Z1069 117)⟩⟩,⟨⟨Z329,Z1395,Z2342,Z3866⟩,⟨Z619,(R u127 (R u95 Z1598 95) 127),Z2767,Z3985⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R (R Z3120 u123 123) u128 128),Z4078⟩,⟨(R u95 Z1169 95),(R u109 Z2103 109),Z3615,(R u95 Z1169 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1197,(R u34 Z2119 34),Z3620⟩,⟨Z341,Z1407,Z2435,Z3881⟩,⟨(R Z643 u45 45),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2787 117),Z3994⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R u63 (R u61 Z3137 61) 63),Z4095⟩⟩,⟨⟨(R u65 Z116 65),Z1236,(R (R Z2196 u47 47) u59 59),Z3688⟩,⟨(R u1 Z411 1),(R u61 Z1457 61),(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨(R Z695 u16 16),Z1746,(R (R Z2907 u119 119) u128 128),(R Z4025 u23 23)⟩,⟨Z949,Z2011,Z3317,Z4121⟩⟩,⟨⟨Z176,Z1287,Z2240,Z3763⟩,⟨(R Z510 u66 66),Z1504,Z2652,Z3945⟩,⟨(R u95 (R u80 Z756 80) 95),(R Z1793 u97 97),Z2965,Z4044⟩,⟨(R u82 Z1007 82),Z2044,Z3439,Z4157⟩⟩,⟨⟨Z283,(R (R Z1364 u31 31) u59 59),Z2269,Z3830⟩,⟨Z556,Z1545,Z2699,Z3973⟩,⟨(R u80 Z821 80),Z1852,Z3016,Z4064⟩,⟨(R u82 Z1107 82),Z2067,Z3559,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1212,(R u98 Z2145 98),Z3639⟩,⟨Z345,Z1429,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3901⟩,⟨(R u109 Z654 109),(R u95 (R u80 Z1640 80) 95),Z2794,Z4009⟩,⟨(R u82 Z907 82),(R Z1955 u110 110),(R u61 Z3183 61),Z4103⟩⟩,⟨⟨(R u65 Z126 65),Z1251,(R (R Z2219 u111 111) u123 123),Z3716⟩,⟨(R u65 Z437 65),(R u95 Z1475 95),(R (R Z2615 u55 55) u59 59),Z3925⟩,⟨(R u80 Z709 80),Z1769,(R u61 Z2917 61),(R Z4030 u23 23)⟩,⟨Z961,Z2017,Z3325,Z4138⟩⟩,⟨⟨Z187,(R u18 Z1303 18),Z2253,Z3774⟩,⟨Z519,Z1514,Z2673,Z3958⟩,⟨(R u80 Z805 80),Z1799,Z2990,Z4049⟩,⟨Z1023,Z2051,Z3463,Z4165⟩⟩,⟨⟨(R Z298 u66 66),Z1369,(R u109 Z2320 109),Z3854⟩,⟨Z574,(R u127 (R u95 Z1586 95) 127),(R u117 Z2745 117),Z3978⟩,⟨(R u80 Z827 80),(R u117 Z1881 117),(R (R Z3093 u59 59) u64 64),Z4070⟩,⟨(R u82 Z1115 82),(R u109 Z2091 109),Z3577,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨Z88,Z1223,(R u98 Z2163 98),Z3661⟩,⟨Z372,Z1438,(R u117 Z2525 117),Z3906⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1669 1) 34),Z2878,Z4014⟩,⟨(R u82 Z914 82),(R (R Z1982 u47 47) u55 55),(R Z3203 u64 64),Z4111⟩⟩,⟨⟨(R u65 Z130 65),Z1271,Z2224,Z3724⟩,⟨(R u65 Z446 65),(R u95 Z1485 95),Z2624,Z3933⟩,⟨Z735,Z1779,Z2946,Z4034⟩,⟨Z967,Z2025,Z3335,Z4148⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),Z2258,Z3791⟩,⟨Z525,Z1529,Z2681,(R Z3963 u23 23)⟩,⟨(R u80 Z812 80),(R u98 Z1827 98),Z2997,Z4054⟩,⟨(R u117 Z1059 117),Z2055,Z3488,(R u117 Z1059 117)⟩⟩,⟨⟨Z309,(R u95 Z1378 95),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3862⟩,⟨(R u80 Z609 80),(R u127 (R u95 Z1594 95) 127),(R (R u117 Z2751 117) u125 125),(R Z3982 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1893 109),Z3112,Z4075⟩,⟨(R u95 Z1160 95),(R u109 Z2097 109),Z3602,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1228,Z2185,Z3680⟩,⟨(R u80 Z388 80),Z1442,(R u34 (R u18 Z2560 18) 34),Z3914⟩,⟨Z677,(R u98 Z1736 98),(R (R Z2884 u55 55) u64 64),(R Z4019 u23 23)⟩,⟨Z937,(R (R Z2005 u111 111) u119 119),(R (R (R Z3226 u110 110) u125 125) u128 128),Z4116⟩⟩,⟨⟨Z172,Z1282,Z2230,Z3759⟩,⟨(R u65 Z452 65),Z1500,(R Z2643 u119 119),Z3940⟩,⟨(R (R Z750 u31 31) u47 47),Z1789,(R (R Z2959 u123 123) u125 125),Z4039⟩,⟨(R u18 Z985 18),Z2040,Z3359,Z4152⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1332 82),Z2265,Z3817⟩,⟨Z542,Z1536,Z2692,Z3967⟩,⟨(R u80 Z816 80),(R u98 Z1838 98),Z3004,Z4059⟩,⟨Z1070,Z2059,Z3496,Z1070⟩⟩,⟨⟨Z330,Z1399,Z2343,Z3868⟩,⟨Z620,(R u127 (R u95 Z1599 95) 127),(R Z2778 u53 53),Z3986⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),(R Z3121 u123 123),Z4079⟩,⟨(R u95 Z1172 95),Z2106,Z3616,(R u95 Z1172 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1199,(R u34 Z2125 34),Z3632⟩,⟨Z342,Z1412,(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨(R u109 Z648 109),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u117 Z2788 117),Z3995⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4097⟩⟩,⟨⟨(R u65 Z117 65),Z1239,Z2198,Z3697⟩,⟨(R u1 Z421 1),(R u61 Z1466 61),(R u98 (R u82 Z2587 82) 98),(R Z3922 u23 23)⟩,⟨(R u80 Z698 80),Z1751,(R (R Z2909 u119 119) u128 128),(R Z4026 u23 23)⟩,⟨Z950,Z2013,Z3318,Z4122⟩⟩,⟨⟨Z184,(R u18 Z1293 18),Z2242,Z3764⟩,⟨Z512,Z1510,Z2653,Z3946⟩,⟨(R u95 Z762 95),(R Z1794 u97 97),Z2966,Z4046⟩,⟨(R u82 Z1009 82),Z2045,Z3445,Z4162⟩⟩,⟨⟨Z289,(R (R Z1366 u31 31) u59 59),Z2270,Z3831⟩,⟨Z559,Z1546,(R u117 Z2732 117),Z3974⟩,⟨(R u80 Z822 80),Z1856,Z3017,Z4065⟩,⟨(R u82 Z1108 82),Z2068,Z3560,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,(R u98 Z2151 98),Z3641⟩,⟨Z346,Z1430,(R (R (R Z2482 u110 110) u111 111) u128 128),Z3902⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1663 1) 34),Z2795,Z4011⟩,⟨(R u82 Z909 82),Z1958,(R u61 Z3184 61),Z4105⟩⟩,⟨⟨(R u65 Z127 65),Z1260,(R (R Z2221 u111 111) u123 123),Z3719⟩,⟨(R u65 Z440 65),(R u95 Z1476 95),(R (R Z2619 u55 55) u59 59),Z3926⟩,⟨(R u80 Z711 80),Z1770,(R u61 Z2918 61),(R Z4031 u23 23)⟩,⟨Z962,Z2019,Z3327,Z4139⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1316 82),Z2254,Z3784⟩,⟨Z521,Z1515,Z2678,Z3959⟩,⟨(R u80 Z807 80),(R u34 Z1801 34),Z2992,Z4050⟩,⟨(R (R Z1046 u23 23) u53 53),Z2052,Z3464,Z4166⟩⟩,⟨⟨Z300,Z1370,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3858⟩,⟨(R Z588 u16 16),(R u127 (R u95 Z1588 95) 127),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3979⟩,⟨(R u80 Z828 80),(R u117 (R u109 Z1886 109) 117),(R (R Z3094 u59 59) u64 64),Z4071⟩,⟨(R u82 Z1120 82),Z2093,Z3578,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1224,(R Z2166 u110 110),Z3665⟩,⟨(R Z377 u16 16),Z1439,(R Z2538 u97 97),Z3907⟩,⟨(R u109 Z664 109),(R u34 Z1723 34),(R (R Z2880 u55 55) u64 64),Z4016⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1983 u47 47) u55 55),Z3221,Z4112⟩⟩,⟨⟨Z139,Z1274,Z2226,Z3745⟩,⟨(R u65 Z447 65),(R u95 Z1487 95),Z2630,Z3937⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1780,Z2947,Z4035⟩,⟨Z970,Z2028,Z3337,Z4149⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2259,Z3794⟩,⟨Z529,Z1530,Z2682,Z3964⟩,⟨(R u80 Z813 80),(R u98 Z1828 98),Z2998,Z4056⟩,⟨(R u117 Z1064 117),Z2056,Z3489,(R u117 Z1064 117)⟩⟩,⟨⟨Z315,(R Z1391 u123 123),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3863⟩,⟨Z615,(R u127 (R u95 Z1595 95) 127),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 Z1894 117),(R (R Z3118 u123 123) u128 128),Z4076⟩,⟨(R u95 Z1166 95),Z2100,Z3613,(R u95 Z1166 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1229,(R (R Z2191 u47 47) u59 59),Z3683⟩,⟨(R u80 Z393 80),Z1447,(R u34 (R u18 Z2561 18) 34),Z3915⟩,⟨Z679,(R u98 Z1739 98),Z2897,(R Z4020 u23 23)⟩,⟨(R Z938 u23 23),(R (R Z2008 u111 111) u119 119),(R (R (R Z3227 u110 110) u125 125) u128 128),Z4117⟩⟩,⟨⟨Z173,Z1283,Z2231,Z3760⟩,⟨(R Z483 u2 2),Z1501,(R (R Z2645 u119 119) u123 123),Z3942⟩,⟨(R u80 Z751 80),Z1790,(R (R Z2960 u123 123) u125 125),Z4041⟩,⟨(R u82 Z997 82),Z2041,Z3399,Z4154⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1334 82),Z2266,Z3823⟩,⟨Z543,Z1539,Z2693,Z3969⟩,⟨(R u80 Z817 80),(R u98 Z1839 98),Z3010,Z4061⟩,⟨(R u18 Z1082 18),Z2060,Z3505,(R u18 Z1082 18)⟩⟩,⟨⟨Z332,Z1400,Z2344,Z3872⟩,⟨Z621,(R u95 Z1600 95),(R u117 Z2781 117),Z3987⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),Z4081⟩,⟨(R Z1178 u119 119),(R u109 Z2109 109),Z3617,(R Z1178 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1200,(R u34 Z2128 34),Z3635⟩,⟨Z343,Z1413,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3899⟩,⟨(R u109 Z651 109),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u117 Z2789 117),Z3996⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3177,Z4099⟩⟩,⟨⟨(R u65 Z118 65),Z1247,Z2211,Z3703⟩,⟨(R u1 Z423 1),(R Z1468 u31 31),Z2594,Z3923⟩,⟨(R u80 Z699 80),Z1763,(R (R Z2910 u119 119) u128 128),(R Z4027 u23 23)⟩,⟨Z952,Z2014,Z3321,Z4123⟩⟩,⟨⟨Z185,(R u18 Z1297 18),Z2250,Z3765⟩,⟨Z513,Z1512,Z2654,Z3947⟩,⟨(R u95 Z764 95),(R Z1795 u97 97),Z2968,Z4047⟩,⟨(R u82 Z1011 82),Z2046,Z3452,Z4163⟩⟩,⟨⟨Z293,(R (R Z1367 u31 31) u59 59),Z2271,Z3832⟩,⟨Z564,Z1547,(R u117 Z2733 117),Z3975⟩,⟨(R u80 Z823 80),(R (R Z1877 u45 45) u53 53),Z3071,Z4067⟩,⟨(R u82 Z1109 82),Z2080,Z3572,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,(R u98 Z2152 98),Z3642⟩,⟨Z347,Z1433,Z2488,Z3903⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1666 1) 34),Z2805,Z4012⟩,⟨(R u82 Z910 82),(R (R Z1979 u47 47) u55 55),(R u61 Z3185 61),Z4107⟩⟩,⟨⟨(R u65 Z128 65),Z1265,(R (R Z2222 u111 111) u123 123),Z3721⟩,⟨(R u65 Z441 65),Z1481,(R (R Z2620 u55 55) u59 59),Z3928⟩,⟨(R Z722 u110 110),Z1777,(R u61 Z2919 61),(R Z4032 u23 23)⟩,⟨Z963,Z2020,Z3328,Z4140⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1319 82),Z2255,Z3787⟩,⟨Z522,Z1516,Z2679,Z3960⟩,⟨(R u80 Z808 80),(R u34 Z1813 34),Z2994,Z4051⟩,⟨(R u117 Z1053 117),Z2053,Z3465,Z4167⟩⟩,⟨⟨Z302,(R u95 Z1372 95),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3860⟩,⟨(R Z590 u16 16),(R u127 (R u95 Z1589 95) 127),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3980⟩,⟨(R u18 (R u1 Z833 1) 18),(R u117 Z1888 117),(R (R Z3096 u59 59) u64 64),Z4072⟩,⟨(R u82 Z1121 82),Z2094,Z3579,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1226,Z2170,Z3668⟩,⟨(R Z378 u16 16),Z1440,(R u34 (R u18 Z2551 18) 34),Z3909⟩,⟨Z665,(R u34 (R Z1729 u2 2) 34),(R (R Z2881 u55 55) u64 64),(R Z4017 u23 23)⟩,⟨Z917,(R (R Z1984 u47 47) u55 55),(R (R (R Z3224 u110 110) u125 125) u128 128),Z4113⟩⟩,⟨⟨(R Z164 u2 2),Z1277,Z2228,Z3756⟩,⟨(R u65 Z449 65),Z1490,(R (R Z2641 u119 119) u123 123),Z3938⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1781,Z2948,Z4036⟩,⟨(R u18 Z974 18),Z2031,Z3339,Z4150⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2261,Z3800⟩,⟨Z530,Z1533,Z2690,Z3965⟩,⟨(R u80 Z814 80),(R u98 Z1836 98),Z3001,Z4057⟩,⟨(R u117 Z1065 117),Z2057,Z3493,(R u117 Z1065 117)⟩⟩,⟨⟨Z318,Z1394,Z2341,Z3864⟩,⟨Z618,(R u127 (R u95 Z1597 95) 127),Z2753,Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 (R u109 Z1898 109) 117),(R (R Z3119 u123 123) u128 128),Z4077⟩,⟨Z1167,(R u109 Z2102 109),Z3614,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1234,(R (R Z2193 u47 47) u59 59),Z3684⟩,⟨Z402,Z1453,(R u98 (R u82 Z2577 82) 98),Z3916⟩,⟨Z681,(R u98 Z1740 98),Z2898,(R Z4022 u23 23)⟩,⟨(R Z940 u23 23),(R (R Z2009 u111 111) u119 119),(R (R Z3228 u110 110) u125 125),Z4118⟩⟩,⟨⟨Z174,Z1285,Z2233,Z3761⟩,⟨Z504,Z1502,(R (R Z2646 u119 119) u123 123),(R Z3943 u23 23)⟩,⟨(R u80 Z752 80),Z1791,(R (R Z2961 u123 123) u125 125),Z4042⟩,⟨(R u82 Z998 82),Z2042,Z3412,Z4155⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2267,Z3826⟩,⟨Z546,Z1541,Z2696,Z3970⟩,⟨(R u80 Z818 80),(R u98 Z1841 98),Z3013,Z4062⟩,⟨(R u18 Z1089 18),Z2063,Z3506,(R u18 Z1089 18)⟩⟩,⟨⟨Z333,Z1401,Z2345,Z3874⟩,⟨Z630,Z1617,(R u117 Z2782 117),Z3988⟩,⟨(R u18 Z894 18),(R u34 Z1916 34),(R u63 (R u61 Z3125 61) 63),Z4085⟩,⟨Z1182,(R Z2114 u97 97),Z3618,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
