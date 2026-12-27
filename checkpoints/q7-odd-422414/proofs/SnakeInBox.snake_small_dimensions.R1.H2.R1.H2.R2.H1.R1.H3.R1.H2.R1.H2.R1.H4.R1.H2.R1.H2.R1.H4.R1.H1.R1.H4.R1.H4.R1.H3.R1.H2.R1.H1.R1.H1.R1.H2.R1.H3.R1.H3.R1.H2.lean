import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 548871) (lf 139101174472891) (lf 3318163) (lf 548871)) (node (lf 100615582834823) (lf 53331750412365) (lf 548894) (lf 100615582834823)) (node (lf 100617059360903) (lf 53332488683600) (lf 12885606464) (lf 100617059360903)) (node (lf 12282388627) (lf 134706483716275) (lf 136355548954736) (lf 12282388627))) (node (node (lf 84122371432583) (lf 106115489988768) (lf 105562780467216) (lf 84122371432583)) (node (lf 10537361547) (lf 1089987672217763986) (lf 786467) (lf 10537361547)) (node (lf 129204361715851) (lf 127558852821158) (lf 15436636262) (lf 129204361715851)) (node (lf 1098981675520901268) (lf 16980582645) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 9887797121271134789642) (lf 109964519030918) (lf 102264782405656) (lf 9887797121271134789642)) (node (lf 35736342749213) (lf 66526426882073) (lf 131953073193006) (lf 35736342749213)) (node (lf 97318524510375) (lf 130307900334251) (lf 16643981390) (lf 97318524510375)) (node (lf 12953526455) (lf 136904835801273) (lf 12953526455) (lf 12953526455))) (node (node (lf 7674566190327676371080) (lf 6241755211) (lf 13087506460) (lf 7674566190327676371080)) (node (lf 106113677893785) (lf 120960373571738) (lf 138550679928886) (lf 106113677893785)) (node (lf 62126769446957) (lf 138554573168844) (lf 16912449632) (lf 62126769446957)) (node (lf 103366643826858) (lf 3326221) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1204363) (lf 12953559197) (lf 3342701) (lf 1204363)) (node (lf 119307817394327) (lf 62128917192783) (lf 786462) (lf 119307817394327)) (node (lf 100067236438150) (lf 1859683) (lf 131954281152576) (lf 100067236438150)) (node (lf 16308920467) (lf 134156727763122) (lf 138555109113976) (lf 16308920467))) (node (node (lf 2885902347) (lf 1630403) (lf 9664462864) (lf 2885902347)) (node (lf 2213753419977885646860) (lf 14564368595) (lf 16643981347) (lf 2213753419977885646860)) (node (lf 128655344099466) (lf 66528037642343) (lf 16241942642) (lf 128655344099466)) (node (lf 101167352135846) (lf 991335) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 25840603766799) (lf 14027399367) (lf 10201251864) (lf 25840603766799)) (node (lf 53328528793625) (lf 66526963769369) (lf 102266795671606) (lf 53328528793625)) (node (lf 96768768655502) (lf 129758144315562) (lf 15435874390) (lf 96768768655502)) (node (lf 136902151184567) (lf 136904768684216) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403094675) (lf 15906480331) (lf 10469810204) (lf 10403094675)) (node (lf 105563922071696) (lf 68725987057741) (lf 12482887738) (lf 105563922071696)) (node (lf 106114751783057) (lf 508966138500743216) (lf 16643981413) (lf 106114751783057)) (node (lf 1548349) (lf 3309861) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2617368583) (lf 35738154893360) (lf 3187075) (lf 2617368583)) (node (lf 7969822190145161560200) (lf 53331750395921) (lf 16107044894) (lf 7969822190145161560200)) (node (lf 3825541129) (lf 133056343859394) (lf 639043) (lf 3825541129)) (node (lf 1515699) (lf 13724918087124272316500) (lf 1515699) (lf 1515699))) (node (node (lf 13624254603) (lf 11953940565911115726914) (lf 131951059927056) (lf 13624254603)) (node (lf 6936696433977169445004) (lf 16443449557) (lf 105564793733166) (lf 6936696433977169445004)) (node (lf 4094042157) (lf 136904835915977) (lf 16913031292) (lf 4094042157)) (node (lf 1515577) (lf 942167) (lf 1515577) (lf 1515577))) (node (node (lf 96216999387275) (lf 14564335817) (lf 133051108442136) (lf 96216999387275)) (node (lf 53328528777241) (lf 119311240331416) (lf 12214452278) (lf 53328528777241)) (node (lf 62125695688749) (lf 110016824881924623227781164) (lf 16643981398) (lf 62125695688749)) (node (lf 16711622809) (lf 68726725247036) (lf 16711622809) (lf 16711622809))) (node (node (lf 14161240211) (lf 14027432077) (lf 133051376877596) (lf 14161240211)) (node (lf 417827) (lf 14832803997) (lf 126456320278586) (lf 417827)) (node (lf 105564995960976) (lf 132507057856689) (lf 133056342933606) (lf 105564995960976)) (node (lf 68723570860077) (lf 3162419) (lf 68723570860077) (lf 68723570860077)))) (node (node (node (lf 11208417415) (lf 106115557171377) (lf 9663922192) (lf 11208417415)) (node (lf 32437673615379) (lf 132505178546321) (lf 12482723875) (lf 32437673615379)) (node (lf 58827831894059) (lf 958565) (lf 786499) (lf 58827831894059)) (node (lf 1548473) (lf 139104664576213) (lf 1548473) (lf 1548473))) (node (node (lf 11476885643) (lf 116561924391106) (lf 85772107743256) (lf 11476885643)) (node (lf 8117414157133615890572) (lf 53332287348821) (lf 11677646894) (lf 8117414157133615890572)) (node (lf 26391433527334) (lf 136355549880520) (lf 15435874382) (lf 26391433527334)) (node (lf 35737953443865) (lf 712759) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 2951695242168969052172) (lf 58829174300683) (lf 95667980976156) (lf 2951695242168969052172)) (node (lf 53328528744465) (lf 14832787611) (lf 128655075131446) (lf 53328528744465)) (node (lf 35737416622097) (lf 139104396091597) (lf 15704342624) (lf 35737416622097)) (node (lf 32989308665882) (lf 139104060407996) (lf 32989308665882) (lf 32989308665882))) (node (node (lf 10537345173) (lf 43985767317518) (lf 11677319198) (lf 10537345173)) (node (lf 56628003282983) (lf 139103053717661) (lf 136351925076026) (lf 56628003282983)) (node (lf 32439284424723) (lf 132506722107568) (lf 133056611369066) (lf 32439284424723)) (node (lf 68723839311901) (lf 3195205) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 9518817198302440800262) (lf 12685107357) (lf 3178857) (lf 9518817198302440800262)) (node (lf 83573018345606) (lf 44535523155985) (lf 1597470) (lf 83573018345606)) (node (lf 127005875364007) (lf 53332488683552) (lf 12885688384) (lf 127005875364007)) (node (lf 16308953267) (lf 133605898215603) (lf 138554572243056) (lf 16308953267))) (node (node (lf 110511187435657) (lf 106115221553312) (lf 13087408144) (lf 110511187435657)) (node (lf 12550643867) (lf 1744981) (lf 15435874339) (lf 12550643867)) (node (lf 102266259726474) (lf 127558852591782) (lf 15705071722) (lf 102266259726474)) (node (lf 1499191) (lf 16712114389) (lf 1499191) (lf 1499191))) (node (node (lf 112710479126669) (lf 5973286983) (lf 105563317338136) (lf 112710479126669)) (node (lf 53328528793629) (lf 66526963769429) (lf 133052584837166) (lf 53328528793629)) (node (lf 97318524510351) (lf 130307900137643) (lf 16912449614) (lf 97318524510351)) (node (lf 12416639129) (lf 136905574121688) (lf 12416639129) (lf 12416639129))) (node (node (lf 7674638247921714299016) (lf 7315497035) (lf 10469621788) (lf 7674638247921714299016)) (node (lf 106113677893777) (lf 1810525) (lf 105565599039546) (lf 106113677893777)) (node (lf 35737416572945) (lf 1974385) (lf 15435874405) (lf 35737416572945)) (node (lf 103366643826842) (lf 3178789) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1597579) (lf 16980123837) (lf 3285391) (lf 1597579)) (node (lf 119307280507017) (lf 53331750412305) (lf 827422) (lf 119307280507017)) (node (lf 126455515504774) (lf 63229100089443) (lf 133053792796736) (lf 126455515504774)) (node (lf 102816619585683) (lf 133605831098546) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 2730307288387953983499) (lf 1663171) (lf 9664503824) (lf 2730307288387953983499)) (node (lf 3394471143134332141588) (lf 14832804051) (lf 16912449571) (lf 3394471143134332141588)) (node (lf 1053944579064422538) (lf 108807751456828358694338600) (lf 16643981379) (lf 1053944579064422538)) (node (lf 101167352135830) (lf 991319) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 43432789811215) (lf 14564270279) (lf 10201333784) (lf 43432789811215)) (node (lf 35736342749201) (lf 103972048106303450790821912) (lf 105565330604086) (lf 35736342749201)) (node (lf 96218677297294) (lf 129207784521898) (lf 15704342614) (lf 96218677297294)) (node (lf 136901614297241) (lf 2072701) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 10403111059) (lf 13758980237) (lf 126454307012636) (lf 10403111059)) (node (lf 105563922038928) (lf 53332555702301) (lf 12482953274) (lf 105563922038928)) (node (lf 132504104607919) (lf 62129655382064) (lf 16912449637) (lf 132504104607919)) (node (lf 35738222026797) (lf 3326245) (lf 35738222026797) (lf 35738222026797)))) (node (node (node (lf 11208302727) (lf 35738154893344) (lf 3219847) (lf 11208302727)) (node (lf 1269787) (lf 53331750363153) (lf 16241279006) (lf 1269787)) (node (lf 1400875) (lf 133056612294850) (lf 1597518) (lf 1400875)) (node (lf 1548467) (lf 139104933028083) (lf 1548467) (lf 1548467))) (node (node (lf 10403045515) (lf 1679561) (lf 133050571571216) (lf 10403045515)) (node (lf 8117288054694580748428) (lf 14832803989) (lf 11677491246) (lf 8117288054694580748428)) (node (lf 4094009357) (lf 136905372803273) (lf 704590) (lf 4094009357)) (node (lf 35737953558569) (lf 942135) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 96216999387271) (lf 15638077641) (lf 136349643374616) (lf 96216999387271)) (node (lf 35736342732817) (lf 1810643) (lf 12214517814) (lf 35736342732817)) (node (lf 35737416622121) (lf 139104396091627) (lf 16912449622) (lf 35737416622121)) (node (lf 136902151184537) (lf 139104597410012) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 14161436819) (lf 15906611405) (lf 136349911810076) (lf 14161436819)) (node (lf 1315106069726691362) (lf 16980353229) (lf 128655343566906) (lf 1315106069726691362)) (node (lf 131954281685166) (lf 132506990739664) (lf 136354877866086) (lf 131954281685166)) (node (lf 68723570860061) (lf 3211577) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 13355901063) (lf 106115557105825) (lf 95667175669776) (lf 13355901063)) (node (lf 32437673615371) (lf 114912656949392) (lf 1597475) (lf 32437673615371)) (node (lf 90068884478223274941366282) (lf 1892455) (lf 1597536) (lf 90068884478223274941366282)) (node (lf 1515669) (lf 16980549875) (lf 1515669) (lf 1515669))) (node (node (lf 13624500363) (lf 1630279) (lf 10200793112) (lf 13624500363)) (node (lf 1318945) (lf 53332287348809) (lf 11677728814) (lf 1318945)) (node (lf 26391433527310) (lf 1925227) (lf 15704342606) (lf 26391433527310)) (node (lf 66524816023593) (lf 2039929) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 2951695242168969052168) (lf 15772262603) (lf 100066027552796) (lf 2951695242168969052168)) (node (lf 53330676293657) (lf 1728715) (lf 131953610063926) (lf 53330676293657)) (node (lf 62126769446959) (lf 138554573168874) (lf 16107044960) (lf 62126769446959)) (node (lf 32989308600346) (lf 3162371) (lf 32989308600346) (lf 32989308600346))) (node (node (lf 117108525703317) (lf 43985767284750) (lf 12214255646) (lf 117108525703317)) (node (lf 30239724199943) (lf 139103053652125) (lf 138550948364346) (lf 30239724199943)) (node (lf 63225878470707) (lf 1990771) (lf 136355146301546) (lf 63225878470707)) (node (lf 11658900734477227884572) (lf 3293509) (lf 11658900734477227884572) (lf 11658900734477227884572))))) (node (node (node (node (lf 1138823) (lf 16980091067) (lf 3211625) (lf 1138823)) (node (lf 1253401) (lf 53331750412361) (lf 639006) (lf 1253401)) (node (lf 127005338427527) (lf 53332488618016) (lf 126456722931776) (lf 127005338427527)) (node (lf 12550824083) (lf 134156727894226) (lf 136355683172466) (lf 12550824083))) (node (node (lf 109960827576454) (lf 581699) (lf 9664315408) (lf 109960827576454)) (node (lf 12550627475) (lf 7852499029) (lf 16107044899) (lf 12550627475)) (node (lf 128655344124075) (lf 127008761233574) (lf 16107724912) (lf 128655344124075)) (node (lf 3825655859) (lf 16980549845) (lf 3825655859) (lf 3825655859))) (node (node (lf 112159850864778) (lf 5973352521) (lf 13087473688) (lf 112159850864778)) (node (lf 18144022437905) (lf 66526963769417) (lf 136351119769646) (lf 18144022437905)) (node (lf 96768768688294) (lf 129758144512202) (lf 786518) (lf 96768768688294)) (node (lf 16711622839) (lf 136905574121656) (lf 16711622839) (lf 16711622839))) (node (node (lf 1204243) (lf 7315529805) (lf 10469687324) (lf 1204243)) (node (lf 106113677861009) (lf 68725987057749) (lf 12482797626) (lf 106113677861009)) (node (lf 62126769446953) (lf 62129655578704) (lf 16107044965) (lf 62126769446953)) (node (lf 103366643761306) (lf 3195173) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1597587) (lf 16980091037) (lf 3309941) (lf 1597587)) (node (lf 6789122479188201341064) (lf 62127843434513) (lf 15435874334) (lf 6789122479188201341064)) (node (lf 3825541159) (lf 133606435250403) (lf 136352327729216) (lf 3825541159)) (node (lf 133603213631667) (lf 2007157) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 10403029131) (lf 1728707) (lf 126453501706256) (lf 10403029131)) (node (lf 121506840682651) (lf 16443416787) (lf 100067235512366) (lf 121506840682651)) (node (lf 3288703019) (lf 136905372803303) (lf 16644595832) (lf 3288703019)) (node (lf 101167352037526) (lf 991287) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 43433863553039) (lf 15638012103) (lf 126454038577176) (lf 43433863553039)) (node (lf 53328528793617) (lf 136903762026649) (lf 12214362166) (lf 53328528793617)) (node (lf 1450033) (lf 1941613) (lf 16107044950) (lf 1450033)) (node (lf 12953526425) (lf 68727262249020) (lf 12953526425) (lf 12953526425))) (node (node (lf 12013723795) (lf 14832771277) (lf 128653330300956) (lf 12013723795)) (node (lf 319523) (lf 68725987057693) (lf 12483035194) (lf 319523)) (node (lf 132503030849681) (lf 62129386946608) (lf 128658296356966) (lf 132503030849681)) (node (lf 35738222026781) (lf 3162407) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 13355786375) (lf 35738154827808) (lf 83572547584016) (lf 13355786375)) (node (lf 32437673631771) (lf 62128917192721) (lf 16643981342) (lf 32437673631771)) (node (lf 32438747504683) (lf 860261) (lf 704579) (lf 32438747504683)) (node (lf 1466517) (lf 136905641320661) (lf 1466517) (lf 1466517))) (node (node (lf 11476787339) (lf 1745097) (lf 136349106503696) (lf 11476787339)) (node (lf 8117414157133615939732) (lf 5973401671) (lf 13087653934) (lf 8117414157133615939732)) (node (lf 7315365933) (lf 131957033582792) (lf 786510) (lf 7315365933)) (node (lf 35737953558553) (lf 843863) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 44533509398541) (lf 15638143177) (lf 138548666662936) (lf 44533509398541)) (node (lf 53328528777233) (lf 1810635) (lf 12214599734) (lf 53328528777233)) (node (lf 26941189333009) (lf 132507057873101) (lf 827488) (lf 26941189333009)) (node (lf 1531963) (lf 139104597409980) (lf 1531963) (lf 1531963))) (node (node (lf 1220629) (lf 14832738445) (lf 138548935098396) (lf 1220629)) (node (lf 1368103) (lf 14832738461) (lf 131953878499386) (lf 1368103)) (node (lf 131953275027600) (lf 132506990739632) (lf 138553901154406) (lf 131953275027600)) (node (lf 35738221912093) (lf 3277117) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 13356032135) (lf 106115490054320) (lf 100065222246416) (lf 13356032135)) (node (lf 10537361555) (lf 16309199059) (lf 639011) (lf 10537361555)) (node (lf 102816082649227) (lf 128108608643239) (lf 1597541) (lf 102816082649227)) (node (lf 2007225) (lf 16443662549) (lf 2007225) (lf 2007225))) (node (node (lf 15944059559947) (lf 56630687948871) (lf 95667712540696) (lf 15944059559947)) (node (lf 18144022470681) (lf 66526963769431) (lf 126455514972206) (lf 18144022470681)) (node (lf 26391433494542) (lf 59380809351210) (lf 16107044942) (lf 26391433494542)) (node (lf 66524816023577) (lf 66528305946681) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 97317584773261) (lf 15772246155) (lf 102265050841116) (lf 97317584773261)) (node (lf 53330676293649) (lf 1728667) (lf 133053121708086) (lf 53330676293649)) (node (lf 62125695688721) (lf 131957302051020) (lf 16241279072) (lf 62125695688721)) (node (lf 32438948806682) (lf 3187075) (lf 32438948806682) (lf 32438948806682))) (node (node (lf 954848893111279762) (lf 43435675926542) (lf 12482723870) (lf 954848893111279762)) (node (lf 56628540203047) (lf 53332555800657) (lf 13087801408) (lf 56628540203047)) (node (lf 11289920813158002606098) (lf 7852679267) (lf 138554169589866) (lf 11289920813158002606098)) (node (lf 12953559227) (lf 3342661) (lf 12953559227) (lf 12953559227))))) (node (node (node (node (lf 1597575) (lf 139100906021021) (lf 3342697) (lf 1597575)) (node (lf 88520954929289) (lf 44535523123217) (lf 704542) (lf 88520954929289)) (node (lf 127005875298439) (lf 53332220182560) (lf 128655746220096) (lf 127005875298439)) (node (lf 16308986035) (lf 134156727894194) (lf 138554706460786) (lf 16308986035))) (node (node (lf 5033271307) (lf 614467) (lf 9664380944) (lf 5033271307)) (node (lf 12550627467) (lf 7852433429) (lf 16241279011) (lf 12550627467)) (node (lf 128654538793098) (lf 1908841) (lf 16241279043) (lf 128654538793098)) (node (lf 3691405351) (lf 991347) (lf 3691405351) (lf 3691405351))) (node (node (lf 1171471) (lf 5973286921) (lf 10201186328) (lf 1171471)) (node (lf 35736342749209) (lf 53332287234073) (lf 138550143057966) (lf 35736342749209)) (node (lf 96768768688270) (lf 129758144512170) (lf 827478) (lf 96768768688270)) (node (lf 106115288719513) (lf 136905573990584) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 3422773267) (lf 6241755149) (lf 10469769244) (lf 3422773267)) (node (lf 88521156264080) (lf 53332555767837) (lf 13087752250) (lf 88521156264080)) (node (lf 62126769446929) (lf 62129655578672) (lf 16241279077) (lf 62126769446929)) (node (lf 102816283967642) (lf 3260709) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 106662426919046) (lf 1581121) (lf 3342709) (lf 106662426919046)) (node (lf 7969822190145161576596) (lf 62128917192781) (lf 15704342558) (lf 7969822190145161576596)) (node (lf 7046766631) (lf 128658297348290) (lf 138551351017536) (lf 7046766631)) (node (lf 133603213598867) (lf 68727597867123) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 11476770955) (lf 1859779) (lf 128652524994576) (lf 11476770955)) (node (lf 121508719763613) (lf 14832836821) (lf 102266258800686) (lf 121508719763613)) (node (lf 4094009387) (lf 132506789404873) (lf 16912449603) (lf 4094009387)) (node (lf 100617260679318) (lf 942183) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 43433863667727) (lf 13490512009) (lf 131951596797976) (lf 43433863667727)) (node (lf 53330676293663) (lf 136903761928345) (lf 13087719478) (lf 53330676293663)) (node (lf 35737416622125) (lf 68727060930667) (lf 16241279062) (lf 35737416622125)) (node (lf 16711688377) (lf 68727262117948) (lf 16711688377) (lf 16711688377))) (node (node (lf 14161207443) (lf 15906513101) (lf 131951865233436) (lf 14161207443)) (node (lf 352291) (lf 16980353237) (lf 12483076154) (lf 352291)) (node (lf 132504104607889) (lf 132507057856721) (lf 131956831289446) (lf 132504104607889)) (node (lf 68723839311931) (lf 3162411) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 10134610055) (lf 35737886392352) (lf 85771570872336) (lf 10134610055)) (node (lf 32437539397651) (lf 132505178579089) (lf 16912449566) (lf 32437539397651)) (node (lf 32438747488267) (lf 893029) (lf 1597526) (lf 32438747488267)) (node (lf 2007219) (lf 16712114419) (lf 2007219) (lf 2007219))) (node (node (lf 13624270987) (lf 1745101) (lf 138548129792016) (lf 13624270987)) (node (lf 8117414155484147122316) (lf 1777753) (lf 11677581358) (lf 8117414155484147122316)) (node (lf 1433647) (lf 136355080093896) (lf 827470) (lf 1433647)) (node (lf 66524816023607) (lf 843831) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 2951623176328392572936) (lf 1663051) (lf 10469228572) (lf 2951623176328392572936)) (node (lf 53330676293661) (lf 1810587) (lf 126456051843126) (lf 53330676293661)) (node (lf 62125695688745) (lf 139104127639757) (lf 15435874400) (lf 62125695688745)) (node (lf 32989308665898) (lf 139104597278908) (lf 32989308665898) (lf 32989308665898))) (node (node (lf 46731190542357) (lf 15906480269) (lf 286750) (lf 46731190542357)) (node (lf 30239724216359) (lf 16980353181) (lf 133053390143546) (lf 30239724216359)) (node (lf 1466419) (lf 132506990543024) (lf 131957099724906) (lf 1466419)) (node (lf 68723839311917) (lf 3350935) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 22541666230281) (lf 106115490054304) (lf 102264245534736) (lf 22541666230281)) (node (lf 102814874558603) (lf 16309182611) (lf 704547) (lf 102814874558603)) (node (lf 129205167055019) (lf 127558852821190) (lf 15435874371) (lf 129205167055019)) (node (lf 2007229) (lf 139104933028053) (lf 2007229) (lf 2007229))) (node (node (lf 24740957921293) (lf 127007083520135) (lf 100065759117336) (lf 24740957921293)) (node (lf 18144022470673) (lf 53332287348761) (lf 128654538260526) (lf 18144022470673)) (node (lf 25841342136334) (lf 58830449360938) (lf 16241279054) (lf 25841342136334)) (node (lf 11511308765289750265880) (lf 136905641238745) (lf 11511308765289750265880) (lf 11511308765289750265880))) (node (node (lf 6493974569610265067656) (lf 1053954476615417994) (lf 105563585773596) (lf 6493974569610265067656)) (node (lf 88521223381137) (lf 14161633435) (lf 136351656640566) (lf 88521223381137)) (node (lf 35737416605713) (lf 138554371817676) (lf 16643981408) (lf 35737416605713)) (node (lf 102816351084699) (lf 3350935) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 100615582834835) (lf 1712209) (lf 12885426206) (lf 100615582834835)) (node (lf 88859811120682653817520134) (lf 53332555735073) (lf 12885540928) (lf 88859811120682653817520134)) (node (lf 12550856883) (lf 134706483716307) (lf 133057014022256) (lf 12550856883)) (node (lf 106115557187741) (lf 3211609) (lf 106115557187741) (lf 106115557187741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162e214815d0975 0x16360ae81670961 0x163420d815b0841 0x163612882388837) (w 0xc7a2c7c0490275 0x33c1834591861a 0x15bc14a842c8b27 0x20408081ac8b2b)) (q (w 0x16660ad82168b2f 0x15222cdc1ed08dd 0x15422cec3a90756 0x167e2ce8573076a) (w 0x168626283ab0971 0x137e1d583b909bd 0x137c2a883ad09a5 0x169608c813a8b47))) (q (q (w 0x169e06780cb0851 0x13e42d4c2bd060d 0xfc22d5c4eb09da 0x3cc0be83e30822) (w 0xfc61a9837282fb 0x3a2d6c3330785 0x28400745af8a2e 0x14c400745b1813a)) (q (w 0x16d627e800e8b67 0x3a2dbc51b001d 0xf7c1fe44e789ce 0x16222dcc3eb0462) (w 0x132a2ddc5530756 0x121a265c5010772 0x3a2dec47b0772 0x6dc2a845bf899e)))) (q (q (q (w 0x13820dbc50109a6 0xbcc11c45c18772 0xfcc20983e48b87 0xeac2af43e581e6) (w 0xeac27c43f38a8a 0xeac24a45c589d6 0xeb424a45c7890e 0xf7c1f545c988f6)) (q (w 0xe4c1e343df81e6 0x172e1cb83c687d7 0x17360f1803903c1 0x173e28683a70a15) (w 0x142a2e8c3ad0abd 0x8722e9c5010762 0xe4c1c345d582d6 0x17661b6844e8baf))) (q (q (w 0x160a2edc30d068d 0x15222eec575065a 0xdda2efc54d065a 0x64c0d445e186b2) (w 0x40c19145e38206 0x179e081814a8bcb 0x11d60f781ed08e9 0x17a627881ed08d5)) (q (w 0x17ae23881ed09ed 0x116622c81f9098d 0x17b6114822f0649 0x15a40dfc3e5037d) (w 0x17be25a800e87cb 0x2ca2f8c513001d 0x94c19b45f385ea 0x153a19bc37706ea))))) (q (q (q (q (w 0x7822fac3b5075e 0x6aa2fbc1fd02fe 0xde22fcc07f0316 0x84a2fdc25104aa) (w 0x5ec0ec45fd83f2 0x18061a7833c8bff 0x180e0c8819903c5 0xf6a302c113027d)) (q (w 0x3cc00183e30822 0xf741ed80028c0f 0xf6e1a783d08007 0x75a1eec38d0799) (w 0x53410a460982f6 0x18360f482128c17 0x131627c81190989 0xd2a307c34d0799))) (q (q (w 0xd1a308c035006e 0x7b4109461386a6 0x185e14a836c8c2b 0x170a30cc35307a5) (w 0x67c1e945c385de 0xab4150461b87b2 0x187e19783728c3b 0xf5a310c1e90429)) (q (w 0xe7c1eb46238402 0x13040ac84308c4b 0x18a609b815b0c4f 0x4e2313c41b0c4d) (w 0xd3c1b5462b8232 0x18be0f9845e8c5b 0xf22155c2ab0471 0xd9a318c3c3033a)))) (q (q (q (w 0x4840a546338652 0x88c0cc82208297 0x18de0bc86068c6b 0x3ca31cc3270789) (w 0xe4c1e945b98b72 0x18f612582408c77 0x85231fc295060d 0x6341c5464183da)) (q (w 0x19160c081aa8c87 0x191e12982490645 0xf1a324c09503b5 0xa2413c464b8332) (w 0x193e19683788c9b 0x782328c0e1043d 0xc1a329c197033e 0xa241b246558516))) (q (q (w 0x19661ce83848caf 0xc1a32dc191078d 0xb24181465d850a 0x198617683028cbf) (w 0x198e25e83b50971 0x8c20ffc1ff0ca1 0x60c1c443fd87fa 0x199e00e83208ccb)) (q (w 0xc0a334c27f0609 0x72c1e3466b81b6 0xc0615b83008cdb 0x42a337c32706c9) (w 0x19c60d481ab0032 0x19ce1c281970715 0xe5c33ac183070d 0x12e41dc84ad0cef)))))) (q (q (q (q (q (w 0xf5a331c663061a 0x74120464b8c96 0x168233cc31f0642 0xcb41e146638cc6) (w 0xc0614483008cf7 0x19f625880db060d 0x199233fc5c30c75 0x72c1684665872e)) (q (w 0xfec1184681878a 0x1a0e025827887f7 0xf4a342c04b04f5 0x96c11c42ef85de) (w 0x1a2619683728d0f 0x85a345c1bd0425 0x640d4468d836a 0x7241e3468f8356))) (q (q (w 0xc4611783108d23 0xa82120c2290481 0x8ac12f42a1845a 0x189e107862684bf) (w 0x18f230ec22d0c39 0x3bc08d463d8452 0x46e18a832a81df 0xd42195c3190721)) (q (w 0x3b407f4317862e 0x3c6078817c81db 0xf9207fc2190bc5 0xf8c079417d8952) (w 0xd461f380f28433 0x8c2079c3e901e5 0x10441f6423187f2 0xf8e20883ee8723)))) (q (q (q (w 0xd42118c4130461 0x10041fd43518816 0xf861fb83e087cb 0x3a187c22f061d) (w 0x126c00743e7845e 0xfb628e800e87d3 0x3a1f7c483001d 0x14a400743f78a42)) (q (w 0xfee292800e87f3 0x3a200c461001d 0x148c007440b8a5a 0x104e211800e8823) (w 0x49a211c0cd0ca9 0x7bc10a41278072 0xe1c156838a8937 0x14761af8372855b))) (q (q (w 0x19ea0fbc1f707bd 0xa343414525872a 0x1a0e08381ac8bc7 0xc8a349c1f90429) (w 0x6a234ac32701ea 0xde234bc3c5063a 0xd9234cc32d0c16 0xd341a2469b869a)) (q (w 0x1a7e34d83d28d3b 0x17f2350c1750445 0xe7c1e946a38362 0x1a9606b8302873f) (w 0xbe617c82fb0471 0xc7a353c3df0811 0x65c0f146a9865e 0x93412483728d57))))) (q (q (q (q (w 0xddc12983748d5b 0x1abe0e181aa84a7 0xd12358c16f06f1 0xe6c1c346b3861a) (w 0x97a35bc1830d6b 0xd4c30d46b984d2 0xd5412d83448d77 0x101e1ef84068d7b)) (q (w 0xe1a35fc0cf0425 0x93419046c1871a 0xa24183424d864a 0x1b1610281e28d87) (w 0x78a363c1b10425 0x64c0f246c98146 0x9541f846cb83ce 0x27c0f243f184a2))) (q (q (w 0xef61de83ce8d9b 0x1476119832f0a39 0x6a230dc3590c35 0xc2436046cf831a) (w 0xbd417882388d83 0x1b4e0b782228da3 0xc12334c6690d31 0x7408446998512)) (q (w 0x1b561ac83d2803b 0x76190801d063d 0xf1a36bc2b7060d 0xadc2c946d9856e) (w 0xc7c12586788db7 0xb3c16682388497 0x130c1d884b88dbb 0x1b860e982228dbf)))) (q (q (q (w 0x1636157826d0b19 0xf22318c3330c61 0xcb412546e383a6 0xc9c1df869e8dcb) (w 0xe840e283c48d3f 0xe8410283d68dcf 0x1a7612b869c8dd3 0x78a375c1c5078d)) (q (w 0x1bbe10186ed82fe 0x1baa331c6630dbd 0xee425686f1872e 0xd3c1b246f38972) (w 0x7bc33443658512 0x12c4335843c8deb 0x1bde1e281c90396 0xf52128c2510a39))) (q (q (w 0xd94260451d869a 0x1b2237cc327065a 0x7bc22c84af031a 0x12c406d866903d2) (w 0x16840e581c9087a 0xf1222cc4c70dbe 0x130422c84af872e 0xee425686df0602)) (q (w 0xed425e84c70df2 0x12ec33184bf0972 0xa2434d43018b42 0xcb42e184c10c76) (w 0x1bdc25a832704aa 0x12b425e83010726 0x168425c83b9076a 0xc0615b86df0976))))))) (q (q (q (q (q (q (w 0xd3c25d82890cdd 0x1a0a22cc663097e 0x199425644bf8102 0x168436f84b90772) (w 0x72433e843c8cdf 0xee425682b70396 0x12ec14485a10972 0xf141bf824a887b)) (q (w 0x12f425a866f087a 0x168436f84b9076a 0xdfc340443d88b2 0x92c128866f0552) (w 0x12f421e84c1065a 0x12e41dc83b5095a 0x168436f84b5098e 0xa2434f437f8cc6))) (q (q (w 0x12f4373832d0982 0x12e41dc83b5095a 0x168418082e306fe 0x6340f143018976) (w 0x168437986de86ff 0x61c1c443018602 0x6641eb443d872e 0x12b60cc83c488b3)) (q (w 0xf5225ac1d1078d 0xd6431d44bb8332 0x12f614e85c30472 0x42a260c3550471) (w 0x72c00e410b865a 0xe7c11c44c78792 0xe3c1e7439f8b86 0x5840b283de871f)))) (q (q (q (w 0xc9c0a683668b43 0x87a331c3c5043a 0x1034195466f8392 0xcb4263467d87ca) (w 0x1a0e0bb81a88d03 0xf1a180c301096d 0xe841eb44b78742 0xe841ea469b8416)) (q (w 0x1b7e0e7821c8d3f 0xf5a2c6c58d0785 0xefc1b946f38736 0x8721b9c35907a6) (w 0x67c1e243d3829a 0x9ae13580448def 0xdb237cc2950609 0x5d410e46fb864e))) (q (q (w 0x64037800e8dfb 0x9ec15a830680df 0x1c0615f83068dff 0x51a381c1670429) (w 0x56c10a41478c16 0x178614b85e08e0b 0x1c1e0a7815301e5 0xe12384c0a303c9)) (q (w 0x522385c2b10552 0x64c1eb405380a6 0x1c3e10683d68e1b 0x87a388c18703c1) (w 0x1c561048713839a 0x87a38bc18f03c5 0xbb422d47198412 0x1c761b086b28e37))))) (q (q (q (q (w 0xe1a38fc2550471 0x1c8e0c38721872e 0xcf2392c0d508ad 0x3d409e433d8232) (w 0x1b6036800e8e4f 0x13aa394c1030359 0x1cae0f481ef03c6 0x1902396c1090649)) (q (w 0x48c1a540d381a6 0x1cc617b84648e5f 0xf0a399c32706cd 0x4f239ac38d056e) (w 0x4640eb4737809a 0x1cee2fd82388e73 0x75a341c0f50d05 0x17ec260473d82ee))) (q (q (w 0xf401f86068983 0x64438f83c4807b 0xd5c0c983d4807f 0x1cfe16983d68c0f) (w 0xfa3a0c1910789 0xe1c1c28607045a 0xe1c32d870b0726 0x9a41a546078726)) (q (w 0x13c20c4269868e 0x1242124743809a 0xdb23a1c743090a 0x95419a4745851a) (w 0x11fc06684208e8f 0x1d1c3a047498a06 0x18f43964741870e 0x118a31ec123000a)))) (q (q (q (w 0x1d2e2748485012a 0x13d4248809508dd 0x1d3e1dc85448e9b 0x195c2a1866108c5) (w 0x1d441dc85de8ea3 0x13523a8c3270e9e 0x134426d87538cae 0x5404680bb0ea2)) (q (w 0x3c08283250036 0x65405b863d0242 0xf041688193030e 0xd3413b8233064e) (w 0x1acc38e834b0496 0xc6c16d82dd05a6 0xe14039822d0c0e 0x1d0438582b7070e))) (q (q (w 0x5435e803e802b 0xe1c1c2822d0e16 0xd1a00ac3870cb6 0x11fa01fc26906c2) (w 0x142a16dc4ff009e 0x6ba1e0c43302d2 0xe1a0d7c1010102 0x9bc1af463d833a)) (q (w 0xc121afc37506f2 0x1c2e176865b8516 0x16a23a0c24d0481 0xa5429e47518516) (w 0xd4c1ba47558516 0x1d661c983d48eaf 0x47c1aec27306b9 0xe223adc3d707aa)))))) (q (q (q (q (q (w 0xf5a038c71700e2 0x115a38bc3d506ba 0x640a4475d85da 0x1d86036875f802e) (w 0xf623b1c1ad0352 0x1d1c1e347658b86 0xe40f14747878a 0xe60cb819f0ca6)) (q (w 0x171c1dc81cb08f5 0xd40944767890e 0x56c31941298292 0x1c2610387088ed3) (w 0xdd23b5c2010439 0x8141ea476d865a 0xccc2e1476f8742 0x1dc6374848306f2))) (q (q (w 0xdbe241836f0b19 0x73c21d866b08fd 0xf0c1e282b70dba 0x122417183a10906) (w 0x9cc1b7877106e2 0xdbe1d086e90ede 0x115a2c6c3a10785 0x36c1eb82f90c2a)) (q (w 0x74423f843b0912 0x120c0d88199039e 0x16341e383330742 0xdbe1b7847d0742) (w 0x163624683b5090d 0x19ac2444771865a 0x73c23f82e3056e 0xe841e281d10876)))) (q (q (q (w 0xf5a1b7c77106de 0xdbc256c3a1095a 0xcb4246436f8ee2 0x19ae24385c7076a) (w 0x8e432cc29d0cb1 0xfbc11f825b0ee3 0xec18684830312 0x8fc14f83ee8313)) (q (w 0x6241c582ad0d0e 0x62618684830076 0x1a1e14f825d07dd 0x1dc4186823f0ce6) (w 0xc34241818904d2 0x8e435e83388313 0xc3424186790cb2 0x1d0c0a680628ee3))) (q (q (w 0xbc23c813f0272 0xd2c08986110242 0x3d412782490312 0x6261868771049a) (w 0x6241f7829f0ce5 0x6261868771047e 0xc34303423f872e 0x60c11f8014849f)) (q (w 0x6243908189061a 0xcbc11c4189861a 0x8cc38e423f86aa 0x18461cd823f0672) (w 0x60c1c382ad072e 0xec09086b30e5a 0x16441868483000a 0x4141f742ad8312))))) (q (q (q (q (w 0xe141c3812300e6 0x48a38ec3970e46 0x1cc0c383ef020a 0x1842039c385070e) (w 0xd0c38e8073073a 0x164418683250906 0x78a1cec2ad0312 0xe74359812305be)) (q (w 0x1cc0cb8673033e 0xc340c48325055a 0x1cc082868680e7 0x62418683250ce6) (w 0x1722039c39d0d66 0x93c1cd83870306 0x9a41b042ad861a 0xc340398347055a))) (q (q (w 0xab432c823e855b 0xd1c0c485910906 0x1252039c30d00e6 0x62615b82bd0792) (w 0x1a3211fc1c90351 0x7241e442ad81b6 0xaf4160844a85bf 0x114c15f855e8583)) (q (w 0xb2422442c18582 0xb0616085510a8a 0xe7622382bf0a65 0x15722e4c1970351) (w 0x512308c451057e 0x1120a4c149006a 0x2e41ec802d04ee 0xac42604045816a)))) (q (q (q (w 0x13061e4835f078a 0xb0232cc1c10439 0x3b2343c2b70792 0x10141c882310002) (w 0xc54087811b0806 0x106406e84888003 0x47c32940dd8b4e 0xe8e1d182388807)) (q (w 0x7cc202c09503b1 0x194e03c80908b4f 0x1d40bb838d0341 0x7cc05581d9079e) (w 0xe961d2823880eb 0x1a360f680d70429 0x194e36e81d10ca5 0x8ce119823705a1))) (q (q (w 0x1ba189c22f0625 0xc4135406f845a 0x9ae06e87488063 0xbba38ac0e10e29) (w 0xc6433e42ef8732 0x12f611684bc8633 0x1c233ec0d70cc1 0x36c3454071831e)) (q (w 0xc343338240831f 0x9bc14d45918b22 0x1a2e105821c8ccf 0xa2c21b471d8382) (w 0xa2c23147218a86 0x4a40a24749882e 0x6b408187468253 0xc841268338828b)))))))) (q (q (q (q (q (q (q (w 0xc8601d8122849b 0xd161a38339868a 0xc862ed83210d65 0x46a03bc0770b71) (w 0x70410f411b880e 0x1ace19683c4880f 0xa36214828d0a69 0x6a20c0c1810351)) (q (w 0x1d0419247718306 0x1dce12e83488e83 0x19623bac2f707ad 0xaf4330477783fa) (w 0x1dee2e183d68ef3 0xb423bec00d09cd 0x1ac0f1477f8bf6 0x49e09381e28f03))) (q (q (w 0xf123c1c1fd0bee 0x50410e47338e66 0xfd22fbc1fd0bee 0xbb434c435186a2) (w 0x1e0e0bf878287eb 0x79a3c2c0a703cd 0x27e08e809f02fe 0x63436780190355)) (q (w 0x1e260bf81aa8f0f 0xb04181478b8032 0x1e3e0bf81a88f1b 0x1e2e0bf878b0351) (w 0x62c0d5806b03cd 0x1e4608181a88317 0x99c09981110b71 0x16c10a8217060a)))) (q (q (q (w 0x108c15d82b900b2 0x16e23c9c04b0516 0x4cc08882470572 0x85c2c9830504ce) (w 0x16602c805b042a 0xdd41bc83590535 0xf541b883c480b7 0x6b404080e68223)) (q (w 0xe84088821c8267 0x12409e41118416 0x99e1c983c4848f 0x10a2088c1cf0221) (w 0x87a062c0c50192 0x13c13e45b98416 0x6d4063821284fb 0x76401480ee8f2b))) (q (q (w 0x1e04007402983ae 0x6ac00c819f0072 0x660cb819d0352 0xfcc1d883970ab9) (w 0x13c09e40ef8a8a 0x1e6624485350f2f 0x1e6e3b6832d0981 0x153a3cec159042d)) (q (w 0x1b623cfc3b30772 0x1e861e78303071a 0x14223d1c405090d 0xcf220dc6290836) (w 0x8b43394629869e 0x8f413d47a5845e 0x1e9e2fe8464847b 0xff23d4c2e507c9))))) (q (q (q (q (w 0x19723d5c2e905ca 0xba43d442c5858a 0x1ea60db82128cbb 0x16ba126c1030499) (w 0x4407647ad814e 0x8641c881390276 0x3b614485328023 0xedc3cf830d0a91)) (q (w 0xe9c186854e8723 0x23a3d7c5510b3e 0x1a74326408f8102 0xbb4232464d8cae) (w 0xef61de83028d3b 0x84c16283df0f56 0xef61de82128f63 0x152c2698391070d))) (q (q (w 0xe04d80028f67 0x153a04dc14d0935 0x7bc3d446098c12 0xe5c3dac501019e) (w 0x134c30487b30f6f 0x1ece089850103de 0x1ee626987950891 0x1ece24387b30a89)) (q (w 0x94415481d105a1 0x18042a686b30cf6 0xcec08983cb0f6a 0xc3c18484870a8a) (w 0x1ecc1c383890676 0x1edc2a2425189d6 0x182412884eb090e 0x14040f784d30226)))) (q (q (q (w 0x1afc2a2425189d6 0x18260f784870677 0xd2219dc1ef0675 0x183a12dc35504b6) (w 0xe4400a8347071a 0x14040f784d30b46 0x1e7c26943478a96 0x15221a3c3470c1f)) (q (w 0x19ea3d9c4d3076e 0x109c1c6828b0db6 0xde41a6816d079a 0x19ea36dc32d0d12) (w 0x1ede15b87b5872e 0x1b6e36d827f0b26 0xf3419387350b25 0x15341a783650512))) (q (q (w 0xe5c35946db8db6 0xc9c32b85328e6b 0x15341a783dd078a 0x6c40f785450e6a) (w 0x14043d98609036e 0x134c128879f068e 0x73c31c425189d6 0x15342138745072e)) (q (w 0x168c0a6816b02d2 0x109c0718634868f 0x82436f43dd8096 0x11941a385a30c13) (w 0x18e612884eb012a 0x99412282a70631 0xf4418280ab079e 0x182423282ed0606)))))) (q (q (q (q (q (w 0x18e41a385a3075a 0x134c28a85450a66 0x2ae128837b090e 0x7c02b80270081) (w 0x1eac17480f307c2 0xb1c18282790cba 0x112421384230516 0xf74110871501c6)) (q (w 0x14542a28533068e 0x1194128849f0a8e 0x13ac0f981f103d2 0x7e30784870156) (w 0x32423287150891 0x121c2a280278186 0x151200fc01f04a2 0xe0418f4041819e))) (q (q (w 0xa6c36e82490786 0x193c3b6832d04de 0x15c381854c80af 0x145c2d183b70a92) (w 0x15e269842703de 0x13aa055c1ef0f71 0x149411c42218136 0x193c14b82990dba)) (q (w 0x4dc36d8028848b 0x59410c83e303de 0x9142a6849b02c2 0x168c1db85490a66) (w 0x145c24f854700ae 0x7c243817709a6 0x151428084eb0442 0x2ac24385010082)))) (q (q (q (w 0x1e7c243850109d6 0x64410e402989a6 0x119429983470412 0x5dc01484870b4e) (w 0x7e30784eb003e 0xa60c981910ba9 0x15e00f820d0aa5 0x154a055c7a90a01)) (q (w 0x58617b801f0de6 0x5820b2c2c307f9 0x15e00f855300ae 0x11940a6864109d5) (w 0x4a20b0c50100ae 0x95419a830d063a 0x175c0e88267078e 0x7b400f85530156))) (q (q (w 0x88628084eb08ca 0x154c1c981b70d7d 0x13ac23281ed003e 0xc12124c5450a02) (w 0x1b64181425181da 0x886124822084cb 0xdda124c2d30711 0x1b741a9861904da)) (q (w 0x175c19683c7061e 0x6c40db82670726 0x7c2a982130a2e 0x1404275846503da) (w 0x58424380570442 0x586306850080af 0x134c1c983ad0aa1 0x7c2a981610eea))))) (q (q (q (q (w 0x134c2808449036a 0x7b43ca416180ae 0x15c224816108ca 0x121c28084d309d6) (w 0x58615b863e80af 0x84c0db83a10e1d 0x6d6280801f0aa6 0x183a110c3530ed9)) (q (w 0x5ec3d1426d80ae 0x14040f684d30a9e 0x2ac1c9870c854f 0x154c0da8465054e) (w 0x2ae275801f04da 0x2ac0f4819707ad 0x2ae00f855304da 0x5dc0bd80570a9d))) (q (q (w 0x119202bc4d309d6 0x6d624382f7080a 0x14040da81ed0e61 0x154c27580570156) (w 0x14042438041003e 0x15e1c983d68083 0x168a055c2e30f19 0x10400f85530d36)) (q (w 0x15140138250836b 0x1042d181110a9a 0x154c0da848705c6 0x69c0eb401f803e) (w 0x10604d8552804f 0x1db20dac1ef0d8d 0x145c2a685df0982 0xd3419e426d8a92)))) (q (q (q (w 0xcf436083cc854f 0x9e013813e8587 0x9c163c04f0a65 0x134c275801f0972) (w 0x77404c8002804f 0x3ec0d380f70432 0x127c2a38515027e 0xb1c0f884d30972)) (q (w 0x154c00f84b9004e 0xcc400e400389d6 0x541ca82690472 0x152c1db83910a92) (w 0x145c00181130232 0x7c25c84d309d6 0x121c26985a30f3e 0x3ec07b86368007))) (q (q (w 0x87a00ec115022e 0x1afc2434027839e 0x2662808545036e 0x121a07bc3b709a5) (w 0xd6411c4115819e 0x19ec3b685fb0552 0x8440a6815b0a9a 0x145c0bb81a50712)) (q (w 0xe4430341178726 0x1ce42a541a589a6 0x15242698117034a 0x13ac00f84b90006) (w 0x3dc04c84d30f3e 0xbdc02b40998a02 0x7b423281e90f3e 0x13ac28080990b46))))))) (q (q (q (q (q (q (w 0x1d6204cc00309a6 0x175c184820b054e 0x46439e41178a96 0x13ac001824f0a96) (w 0x93c08b801f0972 0xc04c80f70a92 0x168c275801f0972 0x15a00fc4d30f3e)) (q (w 0x7a4127875906ba 0x2640018111003e 0x1e7c07b85490b46 0xd4c1bb400389a6) (w 0x154c19d84ea803f 0x179a07bc4870133 0xe0c170803b006e 0x20403687410142))) (q (q (w 0x167c08187290f22 0xef417182ed08ca 0x6c427581ef0a2e 0xc2a881bd0892) (w 0x45e2a28487019e 0x7bc24d814f0f61 0x33c08b84b90a66 0x127c2a38515090e)) (q (w 0x6ec27585530a8a 0x154207bc55101ee 0x3dc08bc54f074e 0x8e414e866481ef) (w 0xddc1bc83550666 0x1b5c37841a58a2e 0x6940f8c27f034f 0x154c24d814d0006)))) (q (q (q (w 0x3dc2758545019e 0x172c1df8674834b 0xc3c0f8800306f2 0x6941b1826d0636) (w 0x33c2a9849b029a 0x6c400184eb0a8a 0xb2a04cc0f70132 0xa0d2c23107fe)) (q (w 0xa2406780f7034e 0x14cc2a280990a9a 0x7bc3824099890e 0x13ac0da8552834f) (w 0x75c03380f083e3 0x104275406783b6 0x8462fa826c8083 0x866275849b0aa5))) (q (q (w 0x5240c0875f0b5d 0x17d42a481030e52 0x2640f88219029a 0x1d8210cc0030972) (w 0x40c39481a90292 0x10602085008463 0x3dc02081f10421 0x7bc38285010132)) (q (w 0x140410c84eb0aa6 0x1062a28501022a 0xe2204cc19d0975 0x6740c881990e7e) (w 0x7c61d3854e81ef 0x92207bc55101ee 0x7c4108c1830736 0x8662a880030d76))))) (q (q (q (q (w 0x60c35a8791061d 0x9a60a487628493 0x3dc10c824903e1 0x3de2a685510006) (w 0x10210cc2530ec9 0x71400140f781ee 0xadc3528464858f 0xccc1e382e305f2)) (q (w 0x145c37383a10d76 0x17d2165c2c70006 0x177c196830f0cee 0xba6001854d0dce) (w 0xfac1c285fb0979 0xb2c17443198726 0x14042a280f70a9a 0x2ac1eb40f78082))) (q (q (w 0xc0ce81990386 0x932055c0410a8a 0xc25c859f0f5e 0x92418942cb86c6) (w 0x167c0018363049a 0x3dc02080ab0596 0x95417c40ab8972 0x9261f5826700ae)) (q (w 0xb1c1b183a10e8d 0x64c198877a8597 0xb2c3c886e70742 0x2ac0018517058e) (w 0x2ae02084b901ee 0x3de1cd862107a9 0x3dc18883390c25 0x140409b8337029a)))) (q (q (q (w 0x3de055804106a6 0xb1e1ec868d0e61 0xc82165c30d0d6d 0x4dc07b81f106a6) (w 0x3de02080ab0aa2 0x1404174c15b0c41 0xb1c2a243218156 0xb1c1a68768858f)) (q (w 0x1524275815b0642 0x1404020854d0aa2 0xa07bc0f70156 0x10407b81f10596) (w 0x1a9c18b40f78aa2 0x188415383d4858f 0x13ac1cd86b70612 0x98c18b42a78006))) (q (q (w 0x7c2165c33d067e 0x3c2153c551054e 0x11940eb81db012e 0xc0d18547041a) (w 0x25e1bd84eb0232 0xa66197829906f1 0xf541eb83590555 0x60c1cd80970712)) (q (w 0x25e14c80030a2e 0xf5c1ac83990471 0x7b423282f907b2 0x13ac04b851703d2) (w 0x53c21381f10532 0xa9c0a6815902a6 0x25e2cf854b0aa2 0x85a008c1190021)))))) (q (q (q (q (q (w 0x7ac0ad80110376 0x15442a6831b0e0a 0x127c27580030346 0x152c2cf80970a8e) (w 0x2ac020850101ee 0xd4c31087588023 0xe7a04bc5490bea 0x7c1298427052e)) (q (w 0xd4c04b814d02b2 0x71412440978a2e 0x3e416340f78a2e 0xcf419f813904c6) (w 0x119407b854f0616 0x8540f481eb03da 0xf2c001849f0a8e 0x3e6275811906c6))) (q (q (w 0x5342fa86c70631 0xc2c165413981f2 0xf7c07b84090a9e 0x4e40f481ed08ca) (w 0x46407c8153029e 0x152404b854b061e 0xc275849f0a8e 0x1b9a04bc3630796)) (q (w 0x25e0018097065a 0x4404b82e90a99 0x3de02080ab0a02 0xd141a680ed06d5) (w 0x7b423282490622 0x13ac28b81c5042a 0x56c09b80030a8a 0x1892076c0970a9a)))) (q (q (q (w 0x1b9c198823905f2 0x7b4232869f06ae 0xc2758517042a 0x15340ad80f701da) (w 0x14040208011012e 0xe8438b40ed8156 0x25c2a682e901ef 0x1404055801101da)) (q (w 0xb3c1e440118082 0x4204bc1cb0662 0x462808545022a 0x2ae0c981990351) (w 0xdd2076c04d0275 0x70400840f98982 0x4e600887190006 0x724196816b0ce1))) (q (q (w 0xaf432d854084c7 0xec42c242a78606 0x19542a042ab8756 0xb2e0258540858f) (w 0x9a2163c3ab058d 0x1b32080c0070202 0x102a174c621023a 0x9ea04fc101013e)) (q (w 0x15041458101856a 0x125404f83010092 0xba42054049857a 0x5c40a685f90b2e) (w 0xb1c15e850d0092 0x2ec07484df0bf2 0x27e10181e28093 0x10d2163c0a30ddd))))) (q (q (q (q (w 0x12602482e98756 0x12602481c309bd 0x143c286877908bd 0x4740bf878485f3) (w 0x17e433e84010617 0xc2c2d943178b2e 0x165c2fc82bd062e 0x4740288146862f)) (q (w 0x1624239840b03f2 0x51e2fc8597062e 0x6a40f380f50c09 0xc66027817f062f) (w 0x63418b804f0a81 0x12540a383010556 0x51e05d80df0756 0x14b43c380a7001d))) (q (q (w 0xb430580628643 0xc14205827f0066 0xb605d80870102 0x102c08383af0ae5) (w 0xb40d680a70b0a 0xbb40fc81470642 0x37c1d5858908e6 0x137c016c2f90bf2)) (q (w 0x18e02480df0176 0x14342c485fd08e5 0x37c03181b10756 0x16da024c0bb0092) (w 0xfca031c081014e 0xa2c26840498092 0x56410a4087883a 0xa8615082e0828f)))) (q (q (q (w 0x2dc1e38031059a 0x1e40c38197030a 0x12406f809f0406 0xc602481d10146) (w 0x134404fc04b0dfd 0x21e1dc841d010e 0x7ea0c2c3b908f6 0x12fc1fc41fb86a2)) (q (w 0xb361da83b10ae2 0xbe61dc83b109b9 0xf22190c1f90f41 0xc0c34c82b70bba) (w 0xcde1dc847a865f 0xc8219cc19704c9 0xee4190c45b05da 0xc402480bb0677))) (q (q (w 0x99219fc04903a2 0x99619c81e3033e 0x170219cc7070429 0x1e1c166433f867e) (w 0x1e821a3c5f90802 0xd1c0fc82ed0396 0xd1e05d81cb014e 0x6340d580890de1)) (q (w 0x2241e343518396 0x72c0f181ab033e 0xd1c1aec17f06ab 0x20405385b2868f) (w 0xd1c0e585f90356 0xc419f835d02fe 0xc3439140318092 0xd1e16e843c867f))))))))) (q (q (q (q (q (q (q (q (w 0x16d21aec0310995 0x22404083c70072 0x5fc0e585f90356 0xc6018835d0092) (w 0xc41aec3b909a9 0xdd61d8855c86c7 0x18c1aa4379831a 0x72c2fc83790356)) (q (w 0xc61b180490062 0xcdc07280bb010d 0xc0c15e84348093 0x1d242d44063854e) (w 0x1c842d442a788e6 0x18c15382ed0b12 0x135c19684da80c7 0x10941448430854f))) (q (q (w 0xe416643638eaa 0x6ac04486910b96 0x1240e385f902fe 0x38405d80630062) (w 0x6a21c0c03101ca 0xd721c1c17f0bee 0x7f42e643958702 0x5fc0d580810b6e)) (q (w 0xe041ca81c70bf2 0x2ec13240318062 0x137c01882d705c6 0x2bc05681e284cb) (w 0xe0616b8602815f 0x5fc132c03104ca 0xb5c1aa802c872b 0xe54057838101d2)))) (q (q (q (w 0xb613280310176 0x224031819f078d 0xb5c1ca81ab03c6 0x3840728049038e) (w 0xb601880bb005a 0xb41dc817f09a9 0x67c1c483748093 0x12416982d703c6)) (q (w 0x135a016c031005a 0xb42018c3b9076a 0xf14157804984aa 0x1b0c26d40af878e) (w 0x99619683c884ab 0x4ea157c3a10969 0xd34399412f825e 0x3da1aac15b0726))) (q (q (w 0xebc1fb40f7840a 0x341bac72d07f2 0x1b7400382290016 0xc4c07b8359055e) (w 0xbe207bc02d030e 0xabc36e822f0c0e 0x3de01680f706ae 0xe141abc22f0db9)) (q (w 0xb407b876e8703 0x49e09381e081ef 0x78c0f0c2d70dd1 0x3de07b802d040a) (w 0x12421cac6dd055d 0xc1a1cfc36f0e0a 0xd8c18243ad86c6 0x44c0ac80ec877b))))) (q (q (q (q (w 0xabc16785c281db 0xa2426d43dd8dd2 0xf8e14c823887c3 0x1ae207bc0f709bd) (w 0x1874170803b0686 0x28c1eb805707b2 0xee38482f7040e 0x78610281e10dd9)) (q (w 0x3da1a1c6570a11 0x102a0f0c02d03c2 0x29c3c480810756 0xffe37683f98bf2) (w 0xffa18bc04f062d 0x14321ffc02d040a 0x7841ff44058756 0x3de07b81c301ee))) (q (q (w 0x6920f0c2030d55 0xc1c13082e50486 0xa2c13c827b060a 0x151c2998553084e) (w 0x3dc05d80850a2a 0x151418087430776 0xedc2ef41a581ee 0x90e17683c90d32)) (q (w 0x154c12182b70cc1 0x14cc269846503a2 0x69406f85450487 0x1c1a0d2c0f70176) (w 0x6dc3ce426187ca 0x9e605d8501084e 0x14042a981b70f4d 0x2ec0d2827901be)))) (q (q (q (w 0xf720d2c30101ee 0xa040b241b78a2e 0xbac17383fc82cb 0xc140b2830284f3) (w 0x6940db85a282cb 0x3dc29941a581ee 0x121c051831885cb 0x1a4c23242eb8396)) (q (w 0x154c213815905d6 0x69407b80bb0a02 0x3a2172c2e50602 0xb940e585f90076) (w 0x1e1c3d6403b834a 0x9b41a885f485cb 0x7e43828693029a 0x14040e580bb0aa6))) (q (q (w 0x6dc18080df08ca 0xee01d81a501ee 0x28c31080ed03c9 0x3a40ac85330176) (w 0x3dc18084270a02 0x17e4172831681db 0x153c0c685fd0362 0x154c0fc82ed071e)) (q (w 0x5920f2c3010aa2 0x85c0dd83df058a 0x7c20b2c21503ea 0x7c61a98127031a) (w 0x15340a685170432 0x594102830102b6 0x127c2a385150176 0x9e20b2c0df08ca)))))) (q (q (q (q (q (w 0x85c0dd83df058a 0xf6210cc21503ea 0x1534102855103e2 0x594171821902b6) (w 0x37c232848703ca 0x1404299855101da 0x14542a3849f0a8a 0x3dc18081a50176)) (q (w 0x5fc357403b8076 0x3de0f7814681db 0x5962b0842909da 0x19a20d2c36f0921) (w 0x117427a84f103f2 0x3dc2a141e589f6 0x59207bc4e9084a 0xd720b2c011010e))) (q (q (w 0xcdc00880bb010e 0x13220f8c03b0022 0x1a8c19042198772 0x9b61dc84e108b6) (w 0x15dc2bc82450ad9 0xa5c1ab42e58a46 0x15c400f860707d6 0x8842bf42eb8ade)) (q (w 0x88617282eb049e 0xe7a175c15b0349 0x882190c45703da 0x76c1da83b10232) (w 0x84c0a6815b0362 0x116c0f68095042a 0x9b410c83b908f6 0xd7406f83010176)))) (q (q (q (w 0x7c601d801103e2 0x7c401d84df0021 0x16423e41f18996 0x564274828b009a) (w 0x4418080bb083e 0xec27784e50932 0xd4608681be8443 0x85410b813d03ea)) (q (w 0x7e438281e486af 0x79622e84fb05da 0x1acc1ab815b09e9 0x13c427b81e50726) (w 0x13a402783b50762 0x88406f845d08fa 0x2ec042849909de 0x68c01d80110602))) (q (q (w 0x7960f881cb0776 0x10da110c3930d65 0x15ac25585430f26 0x2ec10a81ef0a5e) (w 0x193c333876c871f 0x5641da842d012e 0xe3e1c7814d0c4e 0x14e21cfc4750429)) (q (w 0x14f417683b50dea 0x1e821eec54308c6 0x11bc2c183fd85da 0xcbe3d0832e87ff) (w 0x91408c85910a45 0x11c40338097065a 0x19e0d1846908d6 0x46404b859105c9))))) (q (q (q (q (w 0x76c2ba85dd0b0e 0xcbc033809505da 0xec41ff84750396 0x53c0a68475076a) (w 0xe7c0ad83dd02a6 0xe3c06f832f8396 0x1e4a1c7c3010176 0x10cc25385270ace)) (q (w 0xec40f480570a7e 0xefc387439f842a 0x189c15782cf00b6 0x3a417b839f029a) (w 0x7c40f2838f0176 0xe0202dc03b0022 0xfac1c982d305e6 0xec40f485eb00ae))) (q (q (w 0x175a1c0c1cb042a 0x15bc2bf8577061a 0xed41d8811902ee 0x1d340f681db03b2) (w 0x8842f543bf88de 0x42c3ab42218bd2 0x5dc17281a90d1e 0x2540ed81d90232)) (q (w 0x884033c1cb00ce 0xc041df83b50762 0x56c0a781530396 0x37c110c381029a) (w 0xc0405d838f00b6 0x7940f8803b0022 0x5860b083ea80b7 0x584172c3b10925)))) (q (q (q (w 0x2ec24d849682c3 0xe3c0ac8418871f 0xed437a848c871f 0x125c17687050922) (w 0xe3c06f847508ae 0x5840d2438f8176 0x72c1c780bb0832 0x440f881e500b6)) (q (w 0xc820b0c03b0602 0x16c1c7816101be 0x4418080bb03ca 0x6fc109405b8076) (w 0x7bc10a814f02a6 0x15540d180bb010a 0x9242ae41618942 0x56410a83b103d2))) (q (q (w 0x146c05d842901d2 0xed41d8806681d3 0x56c0a781530ab6 0x119c0f68215029a) (w 0x5842b080e901be 0xeec00883010176 0x16c27681f10396 0x16e02d84890076)) (q (w 0x19e20f828b0b25 0x3a61ef82790605 0x85410b81f50376 0x53c0a980e882c3) (w 0x19c06f845d02c2 0x13bc27482bd058a 0x2ec27c849909ca 0x1e4c2a040678022))))))) (q (q (q (q (q (q (w 0x14ac2b484a9086a 0xba20d2c0bb0756 0x16c00881a502b2 0x11ca0d2c03b0602) (w 0x8540dfc1ed0756 0x9260be821283cb 0x922074c2c501d1 0x53c0a981bf0756)) (q (w 0x19c0d280df03ca 0x4418080bb010a 0x16c0f881a30076 0x1062033c05b07e6) (w 0x121405d84950ea2 0xec008805b00ce 0x37c3208456834b 0x19c23e80bb034a))) (q (q (w 0xaf407441a58076 0x125423b84810916 0x54c20c80df08ae 0x12140d2814f02b2) (w 0xec00883010176 0x19c244806700b6 0x22408583c880b7 0x72c0d581a90d1e)) (q (w 0x3a62d3850e80cf 0x1084085c28b0dfd 0x3a20d2c5030176 0x6a4044817707d6) (w 0x4f428580f5035a 0x1422074c1cb0762 0x1bfc2828289048a 0x53427e83b50ba6)))) (q (q (q (w 0x69406f845f01d2 0xc0405d84ff05b6 0x138c28181f10022 0x108a074c03b00b6) (w 0x3a420241a5857a 0x11fc01d805b0022 0x1c9c0d6403b80b6 0x3a6067821480b7)) (q (w 0x33c04341e582b2 0x7c629982c7010f 0x9e41f282b90605 0xf7c07982910526) (w 0x1e740fa81b300b2 0x118c2688159028e 0x127429b8743084a 0xc0406785330a22))) (q (q (w 0xa4c0b0405983e2 0x1aca079c2bd0b26 0xeec1ab41618032 0x14dc24e81a3010a) (w 0x6ce067830102b2 0x5640d980f30a81 0x14dc3a1842508c6 0x1642998511093a)) (q (w 0x166067830103e2 0x3ce1178229063d 0xbf40d9c6fb0791 0x61c09341f1856e) (w 0xf1c13a86dc83eb 0x80c0f080b50162 0x182058c07903a2 0x28c05840618086))))) (q (q (q (q (w 0x9d61dc84d083c3 0x65404642c58a66 0x84040868f032b 0xc8604080ec863f) (w 0xe3e05380a50be1 0x1acc045817300bd 0xd41e380ed0ce2 0x5fc00c81e7005e)) (q (w 0x17e42f8838f0a26 0xec02c82c50642 0xd61d58540805f 0xb140e18533005e) (w 0x28c00380b0805f 0x17e1dc85ae80b3 0xec02c408b8b7e 0x22c00680b080b3))) (q (q (w 0x2c05840ed8146 0x28c01d805901da 0x16605186ef0b46 0xa9a058c0cf0675) (w 0xed427082670512 0x3b61dc82f90dfe 0xc0402780cf0162 0x2c60e88059005e)) (q (w 0x33c05881b70485 0xd5a02cc5a300b2 0x104c1f483ed02b2 0x4c0ca40b18802) (w 0x5ce040868f035a 0xb320cac1f903c9 0xb7405383e70c86 0x72c0b983190bf2)))) (q (q (q (w 0x16401783010076 0x79e0e183f8836f 0x79c0e183190601 0x6de02c802f036e) (w 0x29c05283210b5d 0x1640db81c30632 0xc02017c301005e 0x194a02cc0cf01ee)) (q (w 0x186007802100c2 0x1b7401183a3078d 0x9d400840238ca6 0xbec1eb40f7805e) (w 0x7441d0820d0046 0x1c1dc85be836f 0xee41f086fe83cf 0xc0402780110487))) (q (q (w 0xb1607b802f019e 0x1b7411c83330791 0x8400b808c85f7 0x5e03c8061001e) (w 0xb1400b82970045 0x594050809d03ce 0xc040178011019e 0x90a00bc1d10076)) (q (w 0x19cc1ba4061819e 0x8b4114800b001a 0x2ca0f3c22f000e 0x10c01140b380f2) (w 0xbec03042438166 0x13c12182f505e2 0xec0b2801703a2 0x3dc0f38301019e)))))) (q (q (q (q (q (w 0x21a00bc02f0022 0xec0f38017036e 0x24200bc02f0022 0xbec11a807b004a) (w 0x1ec04740258dba 0x72c36e82fb004a 0x1860b88376804b 0x144c011c1cb0045)) (q (w 0x21e03c808c80f7 0x2742f880810042 0xbd402180b30142 0xbc01d805900f6) (w 0x112010c0170396 0xe7a022c079041a 0x6dc067842502b2 0xec010851305ee))) (q (q (w 0x8601780110602 0x9fc1fd814d0c9d 0x1bfc0d380e907ee 0x139c2d981ef076a) (w 0x33c003800b001a 0x21a02cc301009e 0x4e04081ad0026 0x33c01283630dfd)) (q (w 0x9602c8301009e 0x3a40f480790169 0x9dc13880610836 0xc0401282f50166) (w 0x72c02c80130b62 0x10c17a80b2804b 0x4c2d880250046 0x112009c1cb00b2)))) (q (q (q (w 0x175a012c2f7036e 0x24c0ee82cd02ee 0x139c20882e10232 0x2c006822b0e5e) (w 0x941178007045a 0x72c010801305ee 0x44180803b002e 0x33c1364013805e)) (q (w 0x6c407640178022 0xee422d81ed0426 0xf2c13a804f0432 0x440678301002e) (w 0x117200bc013005e 0x8627d841f032a 0x79420b83fd086d 0x33c180802108ea))) (q (q (w 0x33c19784e88043 0xcb41da84f0808b 0x3a427a814d01f2 0x13ec22e81f90e0a) (w 0x72c02c8301019e 0xc040108045065e 0x186a010c1cb019e 0x2c2022c39505e6)) (q (w 0x189c022800b001a 0xc0404287430702 0x1660d183bb019e 0x13d4022800b0ef9) (w 0x1174027835702b6 0x21424c84ef09d2 0xc040d183bb019e 0x5cc01080590442))))) (q (q (q (q (w 0xec00980170396 0xbc00880cf0602 0x5e262857a8027 0x85c08681eb02f9) (w 0x2140678797042a 0x8618085410346 0x7bc36886f30b11 0x92429681e9037e)) (q (w 0x10d42cf82ab0532 0x53c0ac81530b02 0x214010814d02b6 0xc042e281a3019e) (w 0x4400985a30756 0x17342db4013805e 0x155c2ae84bf031a 0x72c2fc83b50762))) (q (q (w 0x4c0f483b909aa 0x86009855f0a8a 0xbe009835d0a89 0x16dc0538379062d) (w 0x15140a38429063e 0xc0429a81cb0bf2 0x4c2af803b005e 0x78423340218042)) (q (w 0xec2af80210182 0x3a010c0130a36 0x82017c5cd0d1e 0x8600985450756) (w 0x5642ad82450851 0x11628d814d02b6 0x7bc23380250ac1 0x1574022821503da)))) (q (q (q (w 0xfcc1da83b10aae 0x151401084ed0a36 0x8601d83010026 0x4fa012c1cb0f35) (w 0x8a022c1d70d06 0x1b442d880b30086 0x72c2ab8097097e 0x37423383f3076a)) (q (w 0xec1ae80210182 0x4e00985450a36 0x16f2010c24b0d01 0x63424940238026) (w 0x121c24183b1005e 0x45a017c1cb0bf2 0x634093403b8556 0x4c01785c680b3))) (q (q (w 0xbe009802308fa 0x115a030c1d10b95 0x136203dc67d0406 0xc426d85db07b6) (w 0x154a042c2f90772 0xc43d940878b82 0x236101802e8063 0x115c33e80190db1)) (q (w 0x72c24b8483011a 0x125a011c0130046 0x121c24a82bd00f6 0x81401780130046) (w 0x8e009847d005e 0x17d42a483b10ae1 0x1ee08c81da805f 0x1cba046c2eb0b8d)))))))) (q (q (q (q (q (q (q (w 0x23e117800b0456 0x171c24680250921 0x56c04684830b7a 0xed40098479029a) (w 0x9601181d50022 0x1acc24883550cfd 0x25c3b384830726 0xc1a046c5bd0b8e)) (q (w 0x1a2413f829704d6 0xe3436e83cd069a 0x19ac35981890792 0x12343b385c70906) (w 0xbfc3164091876a 0x24424883db034e 0x123c046849703de 0x94246849300e6))) (q (q (w 0x11e400883b50762 0x8e01181d50026 0x1222010c32d0041 0x99a009c0130046) (w 0x4c265402383a2 0x23612584c6804b 0x1402011c32d0045 0x2460098505076a)) (q (w 0xd0a049c0c308bd 0x19fc0118327069a 0x8e27e850304ce 0x940e587350121) (w 0x2341938364813b 0xf12050c4ff09fa 0x1b3c2da831d0072 0xc2431484e30bf2)))) (q (q (q (w 0x143c04e85090142 0x12c428185d30046 0x2440e584bf012e 0x4c28384ff004a) (w 0x1424193864c8047 0x13fc27e8021011a 0x140c16d85d3061a 0x24400980230962)) (q (w 0x8e1d585008043 0x4e00980210a1a 0x8617c83b309a5 0x86010879f09b9) (w 0x168a012c1cd0b71 0x4a01cc0130222 0x4c389808d8416 0x74c36b83ea8123))) (q (q (w 0x2ec07283630b46 0x8400980390122 0x30c06684168123 0x2861058716813b) (w 0xe1a053c20103e9 0xc3a058c3970326 0x74c10f80b10e6a 0x64c0cf83868163)) (q (w 0x8405885a28167 0x19843a440b18026 0xadc06ec3070e42 0x38405d8397078e) (w 0x24401081d301ca 0xa074c0130162 0x38407280e900c6 0x24400980b10176))))) (q (q (q (q (w 0x3a638a80128163 0x21c1dc871b0109 0x4940f480e90006 0x4c0e9821f06b6) (w 0x14ea042c0910162 0x168a048c4e90b4a 0x18b42184085810a 0xa058c42f086e)) (q (w 0x3a605d80e5030a 0x7d2042c013010a 0x214010801303fa 0x3b60fe8712810b) (w 0x3de26a86e10ba1 0x5bc214804d0b49 0x3de27680f7029a 0xf431b82590055))) (q (q (w 0x4c40bc815501f6 0x76c0ee813b027e 0x10a42448743012a 0x155407080e508ce) (w 0x46429a85190942 0x156427680250057 0x2cc1848600807b 0x158400981cd043e)) (q (w 0xac07b855b007a 0xc0400984ed0232 0x13542ac85350042 0x3b4009402b810a) (w 0x29c010403d8056 0x1512010c0130056 0xf401080a7805a 0x152a010c0850056)))) (q (q (q (w 0x15ec247842f034a 0x16942e2402b8a76 0x840e3868a807b 0x8441eb40858026) (w 0x86c07bc03b0736 0x840128111010a 0x16942d540858026 0x23437e40f98602)) (q (w 0x71c01280e5010a 0x1b4a042c0210026 0xff4015408d81ca 0x19a015c57d08da) (w 0x71c111821d0326 0x2ca07dc0130042 0xec1af80ab063a 0x87404280fb0b3e))) (q (q (w 0x3ee0098021038e 0x43604e87250831 0x45e07a87430279 0x2340a683010156) (w 0x4c01081c701f6 0x11b40f9802a824b 0xba015c4f30afa 0x19c0cb81830d66)) (q (w 0x1d0c05d802b007a 0x1c54092821f0602 0x71c04680fb029a 0xf604280130042) (w 0x19e29d8797091d 0x18ac274804f08f9 0x2ac07a8067027a 0x39410f8223029a)))))) (q (q (q (q (q (w 0x4c01081c70602 0x71c07086a080cf 0x11608c804481f7 0x11427486ff09d5) (w 0x13d2092c74306c6 0xc9c2d280910e8a 0x87c04480f90dc6 0x7a410e814d0162)) (q (w 0x4340158743024a 0x4c01081c701f6 0x21401e806706c6 0x8740a6805b0602) (w 0x434015812503d2 0xf403380fb0e86 0x840e38301010a 0x1e0c010402b8026))) (q (q (w 0x5d2015c02b0026 0x394076403d81ca 0x11941fa853280b7 0x5d2033c54d0aa6) (w 0xf4c2d2408580b6 0x134022c04503d2 0x71c046804d8852 0x29e05382228123)) (q (w 0xc04048878309d9 0x1572048c5590026 0xcf416183cd06fa 0x7a40c98561069e) (w 0x71c072821f004a 0x13b4026855909da 0x156c2ac8013038e 0xc0401085350122)))) (q (q (q (w 0x1dac05340258056 0x24401280850026 0x840e3802b0a6a 0xc3405940218026) (w 0x8400182f90062 0xa6a012c013043e 0x7c12985c30c36 0x191a00fc353011e)) (q (w 0x48c30f80050212 0x170c1cd83490622 0x86c1ec83d505aa 0xd4c1a2808f003e) (w 0x940748012803f 0xc341db85568057 0x4f40a6821d0166 0x7642ff801d0aba))) (q (q (w 0x7c2b081f303b6 0x135428c84a10aaa 0xda200ec46709da 0x155c1a68323064e) (w 0x3d407e823b0692 0x4f434282570226 0x162c14685e30276 0x122404a801d0ab6)) (q (w 0x135427684670852 0x3943a1802b0a6a 0xc04010802501c2 0x7600981cd0026) (w 0x14cc213870b0a89 0x2ec01684650aa6 0x7fc01c81fd043e 0x734009801d00b6))))) (q (q (q (q (w 0xf410e401f8026 0x7400981fd043e 0x7600981cd003e 0xea00fc6050695) (w 0x1acc3a1801f061a 0x7e0e3808d033e 0x7a012c0bf08cd 0x1fc07a800f04ba)) (q (w 0x6ac0d486710d1e 0xc040e3808f0326 0x7e0098021003a 0xae243807305c9) (w 0xac061879708c5 0xd2016c14d0602 0x150c23182ed0f42 0xb4033802b0f2e))) (q (q (w 0x4c00e81c70042 0x1222015c14d0602 0xac3cc402d8f2e 0x2ac0c980f50ce2) (w 0x740e3820b0e2a 0xc0400f81e90026 0x1a44031402b829a 0x64c0d5808900ce)) (q (w 0x38405d81c7033e 0x4cc036403981ca 0x7c01c403d835a 0x71c105802b0446) (w 0x155a01cc013003a 0x8ec1b6813d0d2a 0x162c1468685076a 0x12242ad84290a8a)))) (q (q (q (w 0x1d0c00f80390a6a 0x71c015822301ca 0x7e1808013003a 0x8740a687270351) (w 0xc0410f80e50e86 0x4c00e81c7003e 0x60c16f803a8057 0x4ec089877306e2)) (q (w 0x2240728743029a 0x3940e381ad007a 0x1944047802b022e 0x87c072821d029a) (w 0x8400e81c7003e 0x3940ba83010026 0x71c00f821f043a 0xfba00fc013003a))) (q (q (w 0x3d41c785ef0f2e 0x6a434781e30b9a 0x8740a6817f0043 0x71c00f85f903fa) (w 0x1c5a009c013003a 0x2bc1eb401d8736 0x324221401f8742 0x36c21d402b819e)) (q (w 0x38c2034039819e 0x7e105801e807b 0x13606480c30871 0x13421d80d108ad) (w 0x8740b780e6809b 0x1e040104067843e 0x8740a6817f0356 0x7c10580f68043))))))) (q (q (q (q (q (w 0x7e0e081370026 0x197a039c2bf0a01 0x7141eb850d05c6 0xac2218199033a) (w 0x4dc009801f08fe 0xe841cd85ce810b 0x23618182e307ae 0xadc16484b70a19)) (q (w 0xac221820d011a 0x4dc009801f08fe 0x25403d4085810a 0x142435d84e30a0e) (w 0xa2417181e9040a 0x117c1838303011a 0x4dc009802b010a 0x1ee00f847f09fe))) (q (q (w 0x1434042c1c5096d 0x110c03d82b70592 0x7e09b8013003e 0x154a01ec03d0869) (w 0x236181807b8d3a 0x23e2dd82ed08e5 0xbb42a140918756 0x65c13140a788c6)) (q (w 0x19c2058c69105be 0x2fe33b8183061a 0x346299828b084d 0xd414583ab0079) (w 0xc1c10f80e301a2 0x2ec09b80130582 0x2c42a6403d843e 0xc1c18281f1056e)))) (q (q (q (w 0x10b2068c14d01a2 0x10cc1da83970d66 0x1dc206dc28b0762 0xec409e853f01ea) (w 0x534183836301b6 0xc9c1b185d881b7 0xadc15f86870162 0x53409b801301b6)) (q (w 0x36e15f86548163 0x1d0c01e80b101a1 0x87410f80bb01c6 0xbb4237403d8382) (w 0xc0c05386c30b06 0x1bc41d884508163 0x4c05882b7057e 0x4c05882c1026e))) (q (q (w 0x1d423740b1826e 0x1a642c1874d09ea 0x19c058807b0a66 0x70410f80bb007a) (w 0x8201ec1370026 0x154a01ec03d026e 0xf2033c455057e 0xd1412f403d8382)) (q (w 0x24035836105c2 0x20c05782370552 0xc74359833105a2 0x19c43478691078a) (w 0x64c0cf80ab0356 0x1ae01e81370026 0xb0404680910605 0xf410481370026))))) (q (q (q (q (w 0x70401e81fd00d6 0x1ac104804c80d7 0xf601e81370026 0x1ae06680d90875) (w 0x1ac20c80c90829 0xd601a853280d7 0x160203ac2bf0899 0x1412046c54d0756)) (q (w 0xeac1da850d0e6a 0xa2428480410ba6 0x11fc01584ff060e 0x4dc009801f007a) (w 0x7c01e844300e6 0x8a020c1370026 0x714286801f007a 0x8e00f803d0082))) (q (q (w 0x10617682c708bd 0xadc16486eb0a19 0x143c00c80410606 0x11fc01584fd0886) (w 0x4dc009801f007a 0x38c09c401f8046 0xf607187188047 0x1061d383a90ae1)) (q (w 0x10ca039c3af0b09 0x15ca048c53f0516 0x272039c04100e6 0x1fc322409d8e2a) (w 0x10c41a786328163 0x18b2068c437085e 0x83c00f40d98b2a 0x1c84176874881cf)))) (q (q (w 0x113c15f854c81d3 0x3de1dc839081db 0x46a011c0230021 0x32c3ce40f9862a) (w 0x16041d4856e8197 0x3f6174842681f7 0x1562084c1c10b71 0x8b41c24117869e)) (w 0x40c2f682308237 0x10a401284888247 0x25821a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,12483739734),(8,12886425686),(9,1425561),(10,9187577560622870315190),(11,9150639005139001606187),(12,134703195054263),(14,1139544312495554748),(15,100611824025647),(16,7121289991998519304366),(17,102265118662742),(18,10470162465),(19,136902151209120),(20,132504104624303),(21,864774697848676383),(22,432388998158475302),(23,1982694),(24,1884342),(26,2031694),(28,83569393803297),(29,2031858),(30,106115221397649),(31,1135039063265132714),(32,16242229369),(34,58337460022442542435262478),(36,128107668996248),(38,85772108308513),(41,792729752825897095),(43,1139547611231649980),(44,8966171565502290649262),(45,106115422691473),(47,80273610948663),(48,136905506881689),(49,76171476923422911161360416),(51,1134990677303369817),(53,83572548182049),(54,873796744135131270),(55,116009685147786),(56,1099011912359174291),(57,16644980966),(58,8486186877131357364311),(59,16616891588724640494861850376637980693),(61,1134992874514653270),(66,139104932790455),(67,16912924796),(69,100065357152390),(70,16644964464),(71,9298275991627162722397),(72,1089950282312065105),(73,7084252339176946802719),(75,1121523314298642585),(76,16980476089),(77,797205857883873312),(78,7121132342366221639711),(79,29319661219454985995280401),(80,1139544862251368641),(83,1134992874514653262),(85,12685074598),(87,1121530462466408600),(88,101167351931027),(89,16309305533),(95,9187573052621773529262),(98,79167052046361),(101,292764765259030545),(104,623994323982733347669418573840),(105,292766414593564689),(108,4868347800820413877784460193964080),(109,3579060206900091232273),(110,9297861653862831292448),(115,106115153797167),(116,9297861653862831333457),(118,1080947480969617497),(119,2007136),(120,34458075451054093767082002),(121,15571148995),(123,15772442679),(124,36271648864101101610532898),(125,136355549855856),(126,16644177936),(127,8523265060698026549423),(128,400868200961138702),(132,139101174423712),(133,3579060206900091166734),(136,139104932995265),(138,53332085841953),(139,1053911039865626720),(141,134156727894211),(145,1040432681274704047),(147,1053945679448522926),(148,1053944579198673062),(151,274745968703152142),(162,75264635363083714307678358),(164,96768768655499),(165,1058442130840731787),(176,75264524642092373230682295),(192,101167352037523),(197,842274297670353043),(199,544988885588344857),(215,824256600088977543),(217,9187451427389522444336),(218,833234654902837280),(251,123617277192009961460531234),(253,307039355139028683867243692060),(280,8523269561548874842287),(281,14564303000),(286,463918595744325646),(287,1121502422369714342),(288,13423403142),(291,216198623187427345),(294,9150666051479267631279),(295,1139547611231772903),(296,508960090381533216),(298,72542264228618128427761696),(301,132506923409578),(304,2028448957264014187378789499396130),(306,1121528813870317752),(307,1139547611231748280),(308,7158165463547868733606),(309,12886081569),(316,123314123386407213708361757),(318,355825057190502431),(326,79172421288017),(332,1085494517279621265),(336,8929215040155234287762),(339,9187527987483609186358),(341,16644980823),(342,436884901674221593),(343,139104932790425),(352,16644243545),(357,1116958680366063631),(375,139104530301141),(384,1425454),(389,102816619552907),(391,15705358563),(392,16242229475),(393,16242262243),(405,1675405039932162132),(411,12214525982),(412,122105197422659252837957664),(415,1121529913650503867),(418,1062978719843827886),(419,136905506644123),(424,297135834677153674679797694488),(430,12214599767),(433,131951059804241),(439,139104932995102),(441,76473745654662473696542925),(447,1094478076094898330),(449,869297544769233071),(458,1139547608614191257),(462,83569393999950),(466,1139545409590984898),(470,1080943081916399648),(478,1080943081916432416),(480,8929021365024385925136),(495,1842027226129039394),(497,72846303982418745798033553),(498,14942313105852063088706),(499,124804368777350),(501,1139547611231617208),(504,1139543212648243401),(505,2031712),(507,1035908187906162790),(513,134705946517679),(514,136352327458880),(529,436897547668414481),(542,136905506832571),(556,139104597278905),(570,1134992872366907451),(589,562985691509030944),(598,139104932921564),(599,136905507012792),(613,12886392896),(623,16644489303),(654,139104597016685),(709,783705507583754289),(710,1884190),(711,216198623455862801),(713,436897547735801887),(715,828762948495417479),(716,508942495779250208),(717,8855139778499468304443),(718,1884281),(719,2031846),(720,15089945614032249954338),(721,2031798),(722,481917598943272974),(723,562982392370028573),(726,1121530463808848073),(727,80273610948694),(731,80273610948704),(733,16913465468),(737,139103053611202),(740,134702523932838),(742,103366643826827),(745,16241918016),(746,1085473625686343855),(750,9298280537558256320614),(751,1121524407836917846),(752,1139543210634641553),(754,1044962120432017583),(755,1040432130981970062),(758,15503745190),(761,7563885732483294199948),(764,842274297670213779),(769,12550873242),(773,97311141625888),(776,1089954680358510679),(778,292766415130460189),(779,508963939007463441),(785,1139544860908855483),(790,563012083009585200),(791,7084252354570109820987),(792,136905372664009),(794,12953452704),(797,1139547611231781084),(798,133605830893746),(799,508960090112655377),(800,292766414593589277),(801,1094498968359362743),(804,270248416054075421),(805,1139547611298758872),(807,1121528813870252208),(810,436897547668422673),(812,106115490046128),(813,436899746691678225),(814,122408351372412926619615298),(816,563003285641101341),(817,75264635151416730911121516),(818,136905506832567),(822,1121530462130856089),(823,1121502422705299616),(824,1035929081647349934),(827,136905506963639),(828,1044962122311205058),(829,1121530463808970968),(830,563003285641371677),(831,9335174031210750476482),(836,1121528814205984976),(840,1121530462130938039),(843,75264635322574957228515506),(844,508960090381475872),(852,1085494518957547718),(854,132506990485703),(856,1085495067505336465),(857,1121530463808970936),(862,132506923581645),(865,508960090113040416),(866,139100771729562),(868,103366643826845),(869,12550750362),(871,1094477526137757862),(872,121509458231453),(874,1139544862318362829),(878,1121515617918664857),(879,136902151209136),(880,1121502421899804825),(882,9187564043226314383554),(884,139104932823227),(888,136905506881719),(891,136904768463032),(892,508960090381090833),(894,8855306453475109748880),(895,3579060207453001220110),(896,436896997979717657),(898,508942496047685664),(902,139104597278899),(903,139104597278877),(904,133603280773290),(906,12953297049),(908,106115221422237),(910,139101174423728),(911,1049458024417689794),(912,1134986279256858705),(913,136905506963643),(916,1040432681274695830),(917,6567734513308464062525),(919,8670987639222433071242),(922,1121529914053157048),(923,355810761995763729),(925,8892308041209067618480),(928,127008760971398),(931,1121530463741853880),(932,702640713217220636),(933,102265051004955),(935,786487),(937,6715123808968777523254),(941,76473561182700542774075563),(942,702630267856855070),(950,1121528814205984944),(951,139104932954299),(955,106115422937264),(959,1085486821436424344),(962,102816283967627),(965,102816686727303),(967,102816686727334),(968,1040432681274720431),(971,355810761995763743),(975,1982519),(978,1990851),(981,123315045737123898500644930),(986,1121529914053157080),(987,1121529914053156953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x436180816b0c69 0x1c6205ec0bd08cd 0x71c11141258382 0xca430b80d08263) (w 0x15d406c856c81a3 0xe423f40d181a2 0x4743c240d98056 0x24e049847e8267)) (q (w 0x24c06b80cf08ad 0x35e0cb870c8127 0x10da09cc04b082d 0x31424441478096) (w 0x9a035c06b0896 0xedc26840c58412 0x45c2ad41558a72 0x119c0608488822f))) (q (q (w 0x1242049c0930a06 0x14220b2c4850512 0x61c0f141718b36 0x14e082805282e7) (w 0x46a082c1170ac1 0x64c3384117845e 0x5d62e6800e8237 0xdb41b5813501f1)) (q (w 0x5e6118830081f3 0x6160d8817d829a 0x5760a6815d02f1 0x85438281850425) (w 0x85c09a835082f3 0x56c1b3813d042a 0x7142e483c6826b 0x62624d8586830b)))) (q (q (q (w 0x1374073815b0a15 0x14fa0cac55d0f3e 0x5740d941a58d86 0x9942bf82950a52) (w 0x15743cf84dd0396 0xc4a0aec02f0866 0x20403687410242 0x40c2f387290352)) (q (w 0x14a429f804f0602 0x206017879f09ba 0x30c285871508e1 0xc020d3c55d019e) (w 0x19bc07386e101fe 0x1c140be41b381ca 0x62427b417d842a 0x6a40a6817f055e))) (q (q (w 0x72c29481030462 0x13742ae81b30a16 0xa3c07c41898f3e 0x4f409a810f0002) (w 0x5f40c484c3032a 0x15fc25385670a52 0x142c0d381cb04ca 0x1e7c26e855d0366)) (q (w 0x402380808003 0xed424982b702ba 0xae415f82bb0756 0x18440e5802f0aba) (w 0x6155879f09ba 0x40c0c240478a9e 0x2ec31f4081805e 0x8c41e080ff0cde))))) (q (q (q (q (w 0x157407383010a52 0x1e7c26e850b0392 0xc0207cc2b7005e 0x142c2ae80e70102) (w 0xec07c879f09ba 0x3e6118802e8103 0x15fc0b5803b0392 0x142c07383010102)) (q (w 0x15743cf84dd0a52 0x1e7c07c84dc8103 0xa241b640f98a52 0xc9c196857f021f) (w 0x6a4036801b0bca 0x1374294802f0206 0x157407c814d0f3e 0x2442c9401b8a7e))) (q (q (w 0xc4c09085e700a2 0xbc00081030e82 0x124c3cf84dd0a9e 0x6c002855d0102) (w 0x4394802e8003 0x13740e2879f09ba 0x20a000c03b0f3e 0x124a002c0050012)) (q (w 0xc1c2ae4009819e 0x8e415182608037 0x14a41bb829906b2 0x20425385270ace) (w 0x1460a680010986 0x1442c383df0f55 0x129c293856700e6 0x130c0a781530aba)))) (q (q (q (w 0xba028c0810002 0x53418180510c9e 0xa04142809104fe 0x1462ae801b0a7e) (w 0xf7c13c85a503f5 0x20410a83cb0aba 0x149c25380010986 0xe542c2406d8ace)) (q (w 0x14a40dc81bb08a2 0x4bc03640918102 0x20410b82150122 0x15e400084c3009e) (w 0x1142036c35306b2 0x2460fb81b90026 0x161c3d58217042a 0x129c293856700da))) (q (q (w 0x14fc14280010102 0x1b6028855d0036 0x425385670121 0x1eac0408217042a) (w 0x8540f483d90b0e 0x2042ae85270ace 0x14fc142806d05c6 0xc0c028855d0036)) (q (w 0x602384930aba 0x42bf81a50ab9 0x15740408009008e 0x2609683de8003) (w 0x192a00dc01f0a05 0xcb4079401f8742 0xcb40798678808f 0x1b61d0867a80a3)))))) (q (q (q (q (q (w 0x140c276861508cd 0x1b404281548103 0x2160bd84d080db 0xe22048c3b50a71) (w 0x1512079c19f0326 0x151207cc501022a 0x8c24384650186 0x151406484868047)) (q (w 0x7f410f81cd0892 0x8e07c80230176 0x109c2a280cd090d 0xee426c40238046) (w 0x66437b40cd8a96 0x45619f854a81f3 0x4b62a2802304a1 0x4be10a81e902e5))) (q (q (w 0x153401187b70605 0x1e7c2d18031025a 0x1ea096c54509a6 0x4bc0d880a304ce) (w 0x4b4011832d042e 0xc400185a30a8a 0x45203dc4d30f3e 0xd3431d80870c5a)) (q (w 0x14cc14482e306d6 0x1e7c01880030b46 0x4b403d854d09a6 0x1dbc2a9407b8a8a) (w 0x177c1b3834d069e 0x73c2574115864e 0x1e7c03d8501025b 0x5ca03dc5a309a6)))) (q (q (q (w 0x1ea097c1fd068e 0x134c1db85a3022a 0x1c8c001407b8006 0x1ec2a58031061a) (w 0x1ee2d184d30f3e 0x61c07c807102e9 0x59c2138053072e 0x140403d814d0a2e)) (q (w 0x168c269879f025e 0x1cea038c0030062 0x9bc21e87b50552 0x45628b876d0c9e) (w 0xc740a4829f001d 0x1c428b843d0e46 0x15340b3842700a6 0x1e7c0978501022a))) (q (q (w 0x53400185a309a6 0x49a029c03100f6 0x1c60c385df01f2 0x56c28081fd0dbd) (w 0xc0439180f700e2 0xedc03d814d00a6 0x134c00185a30f3e 0x78c16e838a8007)) (q (w 0xe22029c1870166 0x1b14311807185b2 0x1c40b9407b8736 0x7bc1e84071830e) (w 0x30606086148167 0x40c037830f0c85 0x1be08e811f0d9e 0xe0a07bc02b0a05))))) (q (q (q (q (w 0xa9419541158382 0x2ce0f780b3079a 0x112c24480c701ed 0xec42a240c781b2) (w 0x105207bc55d01b3 0xec4000411d857e 0x3b6076855a824f 0x4be1b1828d0ab5)) (q (w 0x70408a81fd0041 0x65c3c880408043 0x1061ea839b0132 0x10204cc2d30709) (w 0x2ec1de40418416 0x1754084871d02d2 0x6a406b82e30416 0xd8c1b541158382))) (q (q (w 0x175438e8169029a 0x104105834d0382 0x175408a810301f6 0x10d2020c20b0382) (w 0x17540b485810df2 0x4240e0871d0176 0xe6c03940418082 0xb8c06b83d70f22)) (q (w 0x10610581c10082 0x125406182c10cc1 0x1cc072813080e7 0x30c32d843502d2) (w 0x1ce2a0849505da 0x38421a82c10ca9 0x11cc09280bb01c6 0x1042c4854100e6)))) (q (q (q (w 0x155c1da854480e7 0x70407b81830f22 0x60c189824c8187 0x40c3c881850296) (w 0x34407d40d78382 0x5340b48141007e 0x1964188804100e6 0x65c0c98183028a)) (q (w 0x6b40d587290052 0x1ca014c1c10186 0x12201fc0c30b3a 0x1bc4096829d0112) (w 0xa401f802f0cca 0x8dc13982a08093 0xdc189834906c2 0xcc020824d0286))) (q (q (w 0x224007818501ae 0x60401480c30b2e 0x40c2f6823102d6 0x70402487910306) (w 0x30c16083ac8053 0x1a4415b83ac8067 0x65c0b580c30066 0x5a405d80290f22)) (q (w 0x12408185ed0462 0x1d1c01f40298382 0x88c10f819f01fe 0x4dc0e08029021a) (w 0x10a42c582468053 0xde07380ee8067 0x46c1a283710cb1 0x2fc35983c50622))))))) (q (q (q (q (q (q (w 0xdc180403f8382 0xfc1f940378052 0x14d402780450ab2 0x39c276848901de) (w 0xa40e080210602 0xfe0e287348043 0x1acc13282b10efd 0x49407186fc8083)) (q (w 0x14d2022c1c10412 0x126014830101ce 0x190a039c17f047d 0x22600783e7045a) (w 0x6340d5819906fd 0x30e19885c2817f 0x3461cc829d0711 0x2c206bc2070d91))) (q (q (w 0x11c37240b18386 0x3860ac858e808f 0xa418080e707e5 0x3ee0a3849681df) (w 0x3fe214858b0e6d 0xe84105851d0cc5 0x39c2ad80ef0392 0x1d1a084c0290602)) (q (w 0xde07781c9006e 0x12242d3804508cd 0x8fc039817709da 0xc04073856101de) (w 0x3c42d340458212 0x1ddc07184ed08ce 0x5440ab837b0446 0xcc3cb80f7029a)))) (q (q (q (w 0x41c2db80650912 0x158401b804501ea 0xc04073855b0aaa 0x3bc0e480490346) (w 0x112019c0290212 0x3d407f40298052 0xc04073855b0092 0x11601b80290206)) (q (w 0x40c18080e70059 0x12401480f5006e 0x5dc00281aa80cb 0x88c24480e50b4e) (w 0x13b42b08065029a 0xcc022803d08ce 0xc0407380ef0392 0x42401b80290206))) (q (q (w 0x1ddc0a6802c800b 0x40c18080e7000a 0x12401b802901ea 0x2f422540058042) (w 0x40c1924021809a 0xb6027813e8053 0x157c019c6c30b01 0x7e427d40378a82)) (q (w 0x1c3a01ec47508ba 0x1c5401240458736 0x30c00f404980d6 0x3a032c3a10786) (w 0x1ae0e180b10b2e 0x4600880050005 0xc341cb86770029 0xc1c14287aa802b))))) (q (q (q (q (w 0x1e3c00840738606 0x67422c40b1824e 0x1db4137864e817b 0x140c06984ec8187) (w 0x6641f540e388ce 0x7f4388405780ae 0x3be1dc800281cf 0x2ca03ac0750aad)) (q (w 0x1012059c5a1081e 0x1e440028501038a 0x3de00285d281e3 0x12c407b818301e1) (w 0x60c3c840f1800a 0xe601c844a81ef 0x1ee30181df00f5 0x87207fc2cb0869))) (q (q (w 0x1ee073820100f6 0x5ac073839b0eb5 0xc093820100f6 0x644057407b800a) (w 0x1a403e40e78742 0x73c0d040698566 0x78c01380ad00d2 0x1ba410083a101ce)) (q (w 0x1ec00980050b46 0x1a631e8000804f 0xed400d80f10a09 0x110a03dc5010996) (w 0x31402640398072 0x31c009807d8176 0x1f406340ad8026 0x5a404e847a818b)))) (q (q (q (w 0xee405d80050dc2 0xcdc011409d8046 0x31404e807b019e 0x3dc2c64023815a) (w 0x1ec06780230396 0x8e06280ad013a 0x1b82024c04904d5 0x60c000409d82d2)) (q (w 0x3160c38000815b 0x2067c3970001 0xe2400040e78736 0x4261868000820f) (w 0x2086c37b0625 0xa7400041158726 0x4960c680008237 0x2093c6650001))) (q (q (w 0x1bc4000413185de 0x4f63d28000826b 0x20a0c43d0001 0x19dc00041438cfe) (w 0x51e1278000828b 0xba01dc37b0075 0x74000402f86f6 0x5260b98000803b)) (q (w 0x208bc1170001 0x1bc000405380a6 0x4b6096800080df 0x2038c0710001) (w 0x3cc000414b86fe 0xfe01f800081e7 0x204cc0990001 0x2fc00040898112)))))) (q (q (q (q (q (w 0x3460688000817f 0x2058c37b0161 0x1640004045808a 0x15e02b800080b3) (w 0x207bc0f70001 0x8c000406180c2 0x600a80008047 0x13d200ac19d0b91)) (q (w 0x37c2f9415182e2 0xf5c1ac83a482ab 0x1d4c153415787b2 0x42404c415989a2) (w 0x56e35686a88133 0x1222010c2f70041 0x8601082f7009a 0xd4c098815b0471))) (q (q (w 0x16b2026c1090d7a 0xd4c0a1811507e2 0x9540b680c28263 0x1c8406a83048187) (w 0x1c0206ac561086e 0x3c20adc4390e92 0x474214401b8036 0x9fc327812e823b)) (q (w 0x5ae361854c82bb 0x11e02880470c61 0x14601e862f0a1d 0xf6028803d09c5) (w 0x1426a800501dd 0x5c60e2878a80a3 0x12ca0b9c3b90a29 0x1444113822504fa)))) (q (q (q (w 0x147c0e280f682eb 0x120428a8175076a 0x14520b9c173099a 0x5cc29541758756) (w 0xec428a417382ea 0x80c0a4417382e6 0x5d615b80608293 0x34a03ac0750a91)) (q (w 0x3c40e58269029a 0xee42ab84d50206 0x146c0098137076a 0x10a423384ed0022) (w 0x40421140f187e6 0x125421a80ff0516 0x441d580f10022 0x1b405340ff806a))) (q (q (w 0x4061838305056e 0xe3433680850655 0x10340f983cf0b4e 0xbf403683e501aa) (w 0x14dc1dd82b70572 0x5cc21282930522 0x1b41b986dc810b 0x1984181854305c6)) (q (w 0x118c080827f010a 0x194053406d8a26 0xc1c1828091056e 0x13a4289806d025e) (w 0x3c40128011090a 0x4e43ae406581fe 0x9ec036c0fb05da 0xc1415b82af056a))))) (q (q (q (q (w 0x216012812f060e 0x1b603680e90dfd 0x15c08b86d50db9 0xb8c03683b1022a) (w 0x3fc0328085004a 0xcaa02bc01101e2 0x3540f983cf0762 0x10ac1f2840d055e)) (q (w 0x1d241458281083e 0xc1415b82bb0572 0x9400880570606 0x19407f83bb01e2) (w 0x36c21d405782e6 0xd72032c489090a 0x1042ad406d800a 0x2040a681670362))) (q (q (w 0x155c036850301c6 0x44025823d0e02 0x58c03b80a88083 0x7b4069805502be) (w 0x1b4281405582e6 0x1554276809500aa 0xa2c14382830942 0x112a020c0110082)) (q (w 0x19402580410216 0x106008802500ae 0x150c02a811109fd 0xd8c33082910526) (w 0x1274274874b0e02 0x14d41ce84470a6e 0x15c01280110082 0x1040ad84668083)))) (q (q (q (w 0x10602b80250022 0x94020870107e5 0xa2c01a404b8022 0xd6020804b07e6) (w 0xd42258655088d 0x15c01280410582 0x7b4305815c806b 0x4441da8421085a)) (q (w 0x4bc18180e901fa 0x47420f8417060e 0x9402b80350852 0xcb425640258022) (w 0x8540dc8008806b 0x7b4004c0c10c92 0x128c2b1850504f2 0x5cc1718111006a))) (q (q (w 0xf410a850e8083 0x177432786b1029a 0x22020c0410aea 0x136c002801b02a2) (w 0x15bc252856504f2 0x9fc01283b50082 0x198418182850512 0x260b980110772)) (q (w 0x6e0b2836f092d 0x13c427a803509f5 0xb8c00d8009076a 0xa2400883030cc2) (w 0x11b4098803c8013 0x4ec08c82150762 0x5b422f8301009e 0x11ac327814d02de)))))))) (q (q (q (q (q (q (w 0x1174230846f076a 0x94008800908ae 0x110a004c28904fe 0xd60a6816f0c82) (w 0x193c01ec3b50899 0x110421c844f006a 0x4413f82890012 0x272004c307004a)) (q (w 0x5a431a403581ca 0x12e01280e50083 0x197202ac17307c9 0x5cc039405782e6) (w 0x1b60f4814a80cb 0xa039c0c90e01 0xed400840778762 0xec401f408183aa))) (q (q (w 0x160c2dd83b50aea 0x164c00885430512 0x1428781d500ce 0x2060408574807f) (w 0x165c2fc830b001d 0x1772042c0130396 0x5342f28327021e 0xc6c04b81230482)) (q (w 0x165c04284fb0102 0x15842a185310396 0xed42ba40818026 0x7140b040858aa6) (w 0x13ec3618583010a 0x2040158067007e 0x125c2988087000a 0xae2dd85610a86)))) (q (q (q (w 0x4aa01fc10900d1 0x17c26780290e5e 0x3c115822907ce 0x2241d885ae801f) (w 0x3e045800f0053 0x3c1fb83b50b5d 0x17e10b807a801f 0x1a613f864f02c9)) (q (w 0x41a040c16d0869 0x332042c19d0322 0x641e34087800a 0xc0088517038a) (w 0x19c1d082c08033 0x1a6407640898896 0x842e184470666 0x7c17183c3088a))) (q (q (w 0xb0422580670112 0x1f401c401f856e 0xe61dc843e8043 0x112a033c3b10891) (w 0x6d413240218042 0x5e4076407d856e 0x11141da807500fa 0x7bc16080210892)) (q (w 0x110400f80050886 0x4d200fc4490072 0xf1a010c2c1056e 0x50406782dd0c06) (w 0xb0415b801f00eb 0xafc00c401f80ce 0x6615b82c1003e 0x1d3c26a802101b2))))) (q (q (q (q (w 0xeac22940198032 0x134019401f8892 0x862cf85410a5a 0x1c04094828b0101) (w 0x15441da85730206 0x170c0558156809b 0x10d407a814d0532 0x13c070813f0276)) (q (w 0x14b40268301002e 0xed42b980050a1a 0x6424a85410042 0xec00c80370aa2) (w 0x3dc056803e802f 0x54c1ef8064806f 0xfe0f78215029e 0xc0401b804d0065))) (q (q (w 0xac1da8573007e 0xec00c84f9002e 0x1428684a90ad2 0x1c200bc5510a82) (w 0x1e440cc80bd002a 0x16200ac1250206 0xb9c02a833903d2 0x1cc14082850606)) (q (w 0xed42b980150602 0x15a401080d708e6 0x1504002850d0952 0x560928551092a) (w 0x1e4430182dd0109 0x1b419c4021824a 0xc0c04780570146 0x841808073050a)))) (q (q (q (w 0x5401583b50ae6 0x14342a08495002e 0x642a885690952 0x2f200ac0050076) (w 0x643c8830305c6 0x5342f083e2802f 0x145c065805f084e 0xc042cc808d0a02)) (q (w 0x1428080d1002e 0x5e0088125090e 0x1194051872b031d 0x6400b802b0cfa) (w 0x540028501037a 0x167c01d8011024a 0x31c1f980150756 0x5600f85a3000a))) (q (q (w 0x145c00881610005 0x640b5802f0762 0x15140e283b1002a 0xec400180150a66) (w 0xb5c30180ae802f 0x7e00a86e90742 0x44c037802d0601 0x6ac07a80830316)) (q (w 0x540e281710f1e 0x14cc0018011024a 0x2b434b4021802e 0xb60e280cf028a) (w 0x8cc1e2811b0e3d 0x4d40678127038a 0xce00a802d0a42 0xde00b8021076a)))))) (q (q (q (q (q (w 0x5400c86b304a9 0x17432784da807f 0x2d413f828901d6 0x1c0416e82d3016e) (w 0xfc04281990336 0x134426a80190012 0x5c06780210772 0x2601b8031002a)) (q (w 0x8e40f1833101f1 0x31411982dd0236 0x5400480750282 0xdc1dc84cf0062) (w 0x6a004c0170042 0x9fc0b2864f0136 0x5400c847d060e 0xd0408640178912))) (q (q (w 0x28c02386890d96 0xc1c22b827f02ca 0x5c00f84970cc2 0x11fc00a80190912) (w 0x242c640178012 0xca00bc0170037 0x534034401f8636 0x7c23d82ad060e)) (q (w 0x5400c848908fe 0x31c00d80170012 0x2400280768013 0x4540a380a0802f) (w 0x6600480150222 0xa9c043834f02b1 0x140968001064e 0xc00a83b90636)))) (q (q (q (w 0x640158009000a 0x140184017802e 0x19c004c009002e 0x540168038802f) (w 0x112401e80090892 0x2c2004c0170012 0x2400981cb0206 0x106200ac0770076)) (q (w 0x594145864f02da 0xd2a00bc48504fe 0x36006822b001e 0x32007c015005d) (w 0x1c540044007800e 0x2ec0208048801b 0x6a200ac0090026 0x2408181c3015a))) (q (q (w 0x33c3594019801e 0x6e007800903a2 0x83407380990039 0x4200ec00f008a) (w 0x3c0a4401f89be 0x4c00c801e8043 0xee40ac401f8012 0xee422d402d864e)) (q (w 0xd340a1802b0cfa 0xadc16783c5005a 0x7c03080cf03a2 0x440098019027a) (w 0x3c03d80090636 0x4c00c835c805b 0x46004802d0022 0x55405c82dd01e5))))) (q (q (q (q (w 0x8c1d680df0086 0xadc16786dd0da2 0x1e400f80610036 0x3c004813d0022) (w 0xac05983668033 0x742ad8105064e 0x33c00d81d1078a 0x13b400f83bb0002)) (q (w 0x6428184a10aaa 0x60088009001e 0xa2c04f40118b3e 0xf1412d83348033) (w 0x33c16786dd0242 0x4c007813500d6 0x1a00dc0090396 0x6a003c22f0016))) (q (q (w 0x1e00380110002 0x2e004800f00c1 0x1e00080070061 0x4003830f0289) (w 0x40188011001e 0x1fc05280be8003 0x49409981af0052 0x1e0048013001e)) (q (w 0x168a008c0a30041 0x107200dc001000e 0x1c00183b90032 0x30c36e40198002) (w 0xee4267800b056e 0x1c00180090026 0x6600d80010032 0x64268800701dd)))) (q (q (q (w 0xc1a00cc001000e 0x4c00c801702ea 0xd7400d800f0012 0x1e00080070006) (w 0x100c36582dd020d 0x4c08f800f018a 0xc3c02940178012 0x1c000800f002e)) (q (w 0x1c0088092800f 0x12c00940018002 0x22003c0010012 0x9c031800100b6) (w 0x14001800d000e 0xe00080510002 0x14406e82b70015 0xc01a8025004e))) (w 0x40048013001a 0x1002a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h59 h64 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u133 := (R Z3363 u207 207)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1530,Z3756,(R u1 Z11 1)⟩,⟨Z546,Z2013,(R Z3967 u79 79),Z546⟩,⟨Z960,(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4068 u107 107),Z960⟩,⟨(R u90 Z1264 90),Z2947,Z4163,(R u90 Z1264 90)⟩⟩,⟨⟨Z172,(R (R Z1656 u95 95) u128 128),Z3903,Z172⟩,⟨(R u109 Z653 109),(R Z2114 u107 107),(R Z3999 u112 112),(R u109 Z653 109)⟩,⟨Z1065,(R (R Z2642 u119 119) u123 123),Z4092,Z1065⟩,⟨(R u90 Z1337 90),(R u90 Z3004 90),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1794 u103 103) u107 107),Z3924,(R Z272 u2 2)⟩,⟨Z780,Z2233,Z4030,Z780⟩,⟨Z1156,Z2733,(R Z4112 u103 103),Z1156⟩,⟨(R u90 Z1421 90),Z3117,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨Z401,(R u34 Z1910 34),Z3948,Z401⟩,⟨Z815,(R (R u109 Z2327 109) u125 125),Z4049,Z815⟩,⟨Z1197,(R (R Z2805 u86 86) u114 114),(R Z4140 u112 112),Z1197⟩,⟨(R (R Z1495 u95 95) u125 125),Z3380,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1538 90),Z3817,(R u65 Z28 65)⟩,⟨Z598,Z2019,(R (R Z3972 u79 79) u112 112),Z598⟩,⟨(R (R Z964 u81 81) u84 84),Z2488,Z4075,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1271 90),(R (R Z2961 u123 123) u125 125),Z4167,(R u90 Z1271 90)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1689 65) 98),(R Z3909 u112 112),(R u1 Z211 1)⟩,⟨(R Z692 u142 142),(R u98 Z2145 98),Z4013,(R Z692 u142 142)⟩,⟨(R (R Z1074 u81 81) u86 86),Z2652,Z4098,(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 (R u59 Z3023 59) 63),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z308,(R u98 Z1826 98),(R Z3929 u107 107),Z308⟩,⟨Z784,Z2242,Z4034,Z784⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4118 u107 107),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1427,(R (R Z3122 u123 123) u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1937 98),Z3953,(R u65 Z437 65)⟩,⟨(R (R Z827 u79 79) u112 112),Z2343,(R Z4053 u103 103),(R (R Z827 u79 79) u112 112)⟩,⟨Z1216,(R (R Z2882 u55 55) u184 184),Z4149,Z1216⟩,⟨Z1500,Z3495,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1628 u31 31) u64 64) u160 160),Z3866,(R u1 Z100 1)⟩,⟨Z617,Z2026,(R Z3977 u79 79),Z617⟩,⟨(R u18 Z984 18),(R (R Z2538 u81 81) u114 114),(R Z4079 u103 103),(R u18 Z984 18)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2989 u26 26),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u65 Z227 65),(R u34 (R Z1729 u2 2) 34),Z3914,(R u65 Z227 65)⟩,⟨Z718,(R u98 Z2157 98),Z4019,Z718⟩,⟨(R u18 Z1087 18),Z2681,Z4102,(R u18 Z1087 18)⟩,⟨Z1394,(R u63 (R u59 Z3030 59) 63),Z1394,Z1394⟩⟩,⟨⟨Z329,(R u98 Z1836 98),Z3937,Z329⟩,⟨Z790,(R (R Z2271 u107 107) u112 112),(R Z4038 u103 103),Z790⟩,⟨Z1186,Z2779,(R Z4122 u107 107),Z1186⟩,⟨(R u90 Z1436 90),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u90 Z1436 90),(R u90 Z1436 90)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1944 98),Z3958,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2362 109),Z4059,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2898,Z4155,(R (R Z1229 u84 84) u86 86)⟩,⟨Z1509,Z3553,Z1509,Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1643,(R Z3897 u79 79),(R u65 Z128 65)⟩,⟨Z630,Z2056,Z3985,Z630⟩,⟨Z1038,(R u34 (R u18 Z2561 18) 34),(R Z4085 u112 112),Z1038⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2997,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3918,(R u65 Z237 65)⟩,⟨Z723,Z2224,(R Z4023 u107 107),Z723⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R Z2699 u84 84) u114 114),(R Z4108 u103 103),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1411,(R u63 (R u59 Z3037 59) 63),Z1411,Z1411⟩⟩,⟨⟨(R Z377 u136 136),Z1868,Z3943,(R Z377 u136 136)⟩,⟨Z795,(R u109 Z2309 109),Z4045,Z795⟩,⟨Z1190,Z2793,(R Z4136 u112 112),Z1190⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R Z3227 u125 125) u128 128),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z1982 u47 47) u55 55) u167 167),(R Z3963 u79 79),(R u90 Z497 90)⟩,⟨Z924,Z2374,Z4063,Z924⟩,⟨Z1247,(R (R Z2910 u119 119) u128 128),Z4159,Z1247⟩,⟨Z1516,Z3633,Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1532 90),Z3793,(R (R u1 Z18 1) u2 2)⟩,⟨(R (R Z560 u79 79) u107 107),Z2015,(R Z3968 u79 79),(R (R Z560 u79 79) u107 107)⟩,⟨Z961,(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z4070 u112 112),Z961⟩,⟨(R u90 Z1265 90),Z2958,Z4164,(R u90 Z1265 90)⟩⟩,⟨⟨Z185,(R (R Z1657 u95 95) u128 128),Z3905,Z185⟩,⟨(R u109 Z654 109),Z2117,Z4005,(R u109 Z654 109)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2645 u119 119) u123 123),Z4094,(R (R Z1070 u81 81) u86 86)⟩,⟨Z1341,(R u90 Z3007 90),Z1341,Z1341⟩⟩,⟨⟨Z288,(R u34 Z1801 34),Z3925,Z288⟩,⟨Z781,Z2235,Z4031,Z781⟩,⟨Z1158,Z2736,(R Z4113 u103 103),Z1158⟩,⟨(R u90 Z1423 90),(R (R Z3118 u123 123) u128 128),(R u90 Z1423 90),(R u90 Z1423 90)⟩⟩,⟨⟨Z402,(R u34 Z1911 34),(R Z3949 u103 103),Z402⟩,⟨Z817,Z2329,Z4050,Z817⟩,⟨Z1199,Z2859,Z4141,Z1199⟩,⟨(R (R Z1496 u95 95) u125 125),Z3488,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1539 90),Z3823,(R u65 Z30 65)⟩,⟨Z600,Z2020,(R Z3973 u79 79),Z600⟩,⟨(R (R Z966 u81 81) u84 84),Z2499,Z4076,(R (R Z966 u81 81) u84 84)⟩,⟨Z1273,(R (R Z2964 u123 123) u125 125),Z1273,Z1273⟩⟩,⟨⟨(R Z218 u133 133),(R u98 (R u65 Z1692 65) 98),Z3910,(R Z218 u133 133)⟩,⟨(R Z694 u142 142),(R u98 Z2148 98),Z4015,(R Z694 u142 142)⟩,⟨(R Z1075 u81 81),Z2671,Z4099,(R Z1075 u81 81)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u63 (R u59 Z3024 59) 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z309,(R u98 Z1827 98),(R Z3931 u112 112),Z309⟩,⟨Z785,Z2247,Z4035,Z785⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z4119 u107 107),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1430,Z3177,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1938 98),Z3955,(R u65 Z443 65)⟩,⟨(R (R Z828 u79 79) u112 112),Z2344,(R Z4054 u107 107),(R (R Z828 u79 79) u112 112)⟩,⟨Z1217,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4151,Z1217⟩,⟨Z1502,Z3496,Z1502,Z1502⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1629 u31 31) u64 64) u160 160),Z3868,(R u65 Z117 65)⟩,⟨Z618,Z2029,(R Z3978 u79 79),Z618⟩,⟨Z1023,(R (R Z2539 u81 81) u114 114),(R Z4080 u103 103),Z1023⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2992,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),Z3915,(R u65 Z231 65)⟩,⟨Z719,(R u98 Z2161 98),Z4020,Z719⟩,⟨(R u18 Z1093 18),Z2690,(R (R Z4103 u103 103) u107 107),(R u18 Z1093 18)⟩,⟨Z1399,(R u63 (R u59 Z3031 59) 63),Z1399,Z1399⟩⟩,⟨⟨Z332,(R u98 Z1837 98),Z3938,Z332⟩,⟨Z791,(R u111 (R u109 Z2303 109) 111),(R Z4039 u107 107),Z791⟩,⟨Z1187,Z2781,(R Z4123 u107 107),Z1187⟩,⟨Z1439,(R (R Z3224 u125 125) u128 128),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1948 98),Z3959,(R u65 Z452 65)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u109 Z2363 109),Z4060,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1230 u84 84) u86 86),(R (R Z2906 u119 119) u128 128),Z4156,(R (R Z1230 u84 84) u86 86)⟩,⟨Z1510,Z3582,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1646,Z3900,(R u65 Z129 65)⟩,⟨Z632,(R (R Z2059 u103 103) u112 112),Z3990,Z632⟩,⟨Z1046,Z2594,(R Z4086 u112 112),Z1046⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u90 Z2998 90),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨(R u65 Z239 65),Z1746,(R Z3919 u79 79),(R u65 Z239 65)⟩,⟨Z777,Z2228,(R Z4025 u112 112),Z777⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2700,(R Z4109 u103 103),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1412,Z3071,Z1412,Z1412⟩⟩,⟨⟨(R Z378 u136 136),(R u109 Z1886 109),Z3944,(R Z378 u136 136)⟩,⟨Z796,(R u111 (R u109 Z2313 109) 111),Z4046,Z796⟩,⟨Z1191,(R (R Z2801 u86 86) u114 114),(R Z4137 u112 112),Z1191⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),Z3317,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z498,(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3964 u79 79),Z498⟩,⟨Z934,Z2375,Z4064,Z934⟩,⟨Z1248,Z2912,Z4160,Z1248⟩,⟨(R Z1525 u26 26),Z3639,(R Z1525 u26 26),(R Z1525 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1533 90),Z3794,(R u65 Z24 65)⟩,⟨Z565,Z2016,(R (R Z3969 u79 79) u103 103),Z565⟩,⟨Z962,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4073,Z962⟩,⟨(R u90 Z1267 90),(R (R Z2959 u123 123) u125 125),Z4165,(R u90 Z1267 90)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u34 (R u1 Z1663 1) 34),(R Z3906 u103 103),(R (R Z190 u66 66) u84 84)⟩,⟨(R u109 Z663 109),(R u34 Z2134 34),Z4009,(R u109 Z663 109)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2646 u119 119) u123 123),Z4096,(R (R Z1071 u81 81) u86 86)⟩,⟨(R u59 Z1345 59),(R u90 Z3010 90),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1810 34),Z3927,(R (R Z296 u66 66) u86 86)⟩,⟨Z782,Z2240,Z4032,Z782⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R (R Z4115 u107 107) u112 112),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u90 Z1424 90),(R (R Z3119 u123 123) u128 128),(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨Z406,(R u34 Z1917 34),(R Z3950 u107 107),Z406⟩,⟨Z820,Z2341,Z4051,Z820⟩,⟨Z1200,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4145,Z1200⟩,⟨(R (R Z1497 u95 95) u125 125),Z3489,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1545 90),Z3848,(R u65 Z32 65)⟩,⟨Z612,Z2021,(R Z3975 u79 79),Z612⟩,⟨(R u18 Z972 18),Z2525,Z4077,(R u18 Z972 18)⟩,⟨Z1274,Z2965,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z225 65),(R u98 (R u65 Z1694 65) 98),Z3912,(R u65 Z225 65)⟩,⟨Z701,(R u98 Z2151 98),Z4017,Z701⟩,⟨(R u18 Z1077 18),Z2678,Z4100,(R u18 Z1077 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u63 (R u59 Z3025 59) 63),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R u98 Z1828 98),Z3934,Z310⟩,⟨Z786,Z2265,Z4036,Z786⟩,⟨Z1182,Z2753,(R Z4120 u107 107),Z1182⟩,⟨(R u90 Z1432 90),(R (R (R Z3199 u61 61) u64 64) u190 190),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1942 98),Z3956,(R u65 Z446 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2345,(R Z4056 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1218,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4153,Z1218⟩,⟨Z1503,Z3498,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3895,(R u65 Z118 65)⟩,⟨Z621,Z2031,(R Z3979 u79 79),Z621⟩,⟨Z1025,(R u34 (R u18 Z2557 18) 34),(R Z4081 u107 107),Z1025⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2994,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),Z3916,(R u65 Z232 65)⟩,⟨Z720,(R u59 Z2178 59),Z4021,Z720⟩,⟨(R u18 Z1094 18),(R (R Z2696 u84 84) u114 114),(R (R Z4105 u103 103) u112 112),(R u18 Z1094 18)⟩,⟨Z1400,(R u63 (R u59 Z3035 59) 63),Z1400,Z1400⟩⟩,⟨⟨Z369,(R u98 Z1839 98),Z3939,Z369⟩,⟨Z792,(R u111 (R u109 Z2304 109) 111),(R Z4041 u112 112),Z792⟩,⟨Z1188,Z2782,(R Z4133 u112 112),Z1188⟩,⟨Z1447,(R (R Z3225 u125 125) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z459,(R u98 Z1949 98),Z3960,Z459⟩,⟨Z917,(R u109 Z2364 109),Z4061,Z917⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2907 u119 119) u128 128),Z4157,(R (R Z1231 u84 84) u86 86)⟩,⟨Z1514,Z3602,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1654 u95 95) u128 128),Z3901,(R u65 Z130 65)⟩,⟨(R u109 Z651 109),(R u109 Z2096 109),(R Z3993 u103 103),(R u109 Z651 109)⟩,⟨Z1063,Z2624,Z4089,Z1063⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u90 Z3001 90),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z249,Z1763,Z3922,Z249⟩,⟨Z778,Z2229,Z4028,Z778⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4110 u103 103),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1413,Z3087,Z1413,Z1413⟩⟩,⟨⟨Z393,(R u109 Z1898 109),Z3945,Z393⟩,⟨Z797,(R u111 (R u109 Z2315 109) 111),Z4047,Z797⟩,⟨Z1192,(R (R Z2802 u86 86) u114 114),(R Z4138 u112 112),Z1192⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z3318,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R Z507 u66 66),(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3965 u79 79),(R Z507 u66 66)⟩,⟨Z935,Z2446,Z4066,Z935⟩,⟨(R Z1259 u26 26),(R u59 Z2914 59),Z4161,(R Z1259 u26 26)⟩,⟨(R u90 Z1527 90),Z3641,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1536,Z3800,(R u65 Z27 65)⟩,⟨Z596,Z2018,(R (R Z3970 u79 79) u107 107),Z596⟩,⟨Z963,(R (R (R Z2460 u47 47) u64 64) u176 176),Z4074,Z963⟩,⟨(R u90 Z1268 90),(R (R Z2960 u123 123) u125 125),Z4166,(R u90 Z1268 90)⟩⟩,⟨⟨(R u1 Z201 1),(R u34 (R u1 Z1666 1) 34),(R Z3907 u107 107),(R u1 Z201 1)⟩,⟨(R u109 Z664 109),(R u34 Z2137 34),Z4011,(R u109 Z664 109)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2647,Z4097,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u59 Z1356 59),(R u63 (R u59 Z3019 59) 63),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨Z300,(R u34 Z1814 34),(R Z3928 u103 103),Z300⟩,⟨Z783,Z2241,Z4033,Z783⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4116 u107 107),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1426,(R (R Z3120 u123 123) u128 128),Z1426,Z1426⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1923 34),(R Z3952 u112 112),(R u1 Z423 1)⟩,⟨(R (R Z825 u79 79) u112 112),Z2342,Z4052,(R (R Z825 u79 79) u112 112)⟩,⟨Z1202,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4147,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),Z3493,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1606,Z3849,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z614,Z2025,(R Z3976 u79 79),Z614⟩,⟨(R u18 Z974 18),(R (R Z2537 u81 81) u114 114),Z4078,(R u18 Z974 18)⟩,⟨Z1280,Z2966,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z226 65),(R u98 (R u65 Z1695 65) 98),Z3913,(R u65 Z226 65)⟩,⟨Z713,(R u98 Z2154 98),Z4018,Z713⟩,⟨(R u18 Z1081 18),Z2679,Z4101,(R u18 Z1081 18)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u63 (R u59 Z3029 59) 63),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z320,(R u98 Z1829 98),Z3936,Z320⟩,⟨Z787,Z2269,Z4037,Z787⟩,⟨Z1184,Z2755,(R Z4121 u107 107),Z1184⟩,⟨(R u90 Z1433 90),(R (R (R Z3200 u61 61) u64 64) u190 190),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1943 98),Z3957,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z2361 109),Z4057,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1228,Z2897,Z4154,Z1228⟩,⟨Z1504,Z3517,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1631 u31 31) u64 64) u160 160),Z3896,(R u65 Z125 65)⟩,⟨Z624,Z2053,(R Z3980 u79 79),Z624⟩,⟨Z1037,(R u34 (R u18 Z2560 18) 34),(R Z4082 u107 107),Z1037⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u90 Z2995 90),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1739 98),Z3917,(R u65 Z233 65)⟩,⟨Z722,Z2223,(R Z4022 u103 103),Z722⟩,⟨Z1129,(R (R Z2697 u84 84) u114 114),(R Z4106 u103 103),Z1129⟩,⟨Z1401,(R u63 (R u59 Z3036 59) 63),Z1401,Z1401⟩⟩,⟨⟨(R Z375 u136 136),Z1852,(R Z3940 u79 79),(R Z375 u136 136)⟩,⟨Z793,(R u111 (R u109 Z2306 109) 111),Z4044,Z793⟩,⟨Z1189,Z2787,(R Z4135 u112 112),Z1189⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z3226 u125 125) u128 128),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z472,(R u98 Z1950 98),(R Z3961 u79 79),Z472⟩,⟨Z922,(R u109 Z2365 109),Z4062,Z922⟩,⟨Z1235,(R (R Z2909 u119 119) u128 128),Z4158,Z1235⟩,⟨Z1515,Z3613,Z1515,Z1515⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1655 u95 95) u128 128),Z3902,Z158⟩,⟨Z652,(R u109 Z2109 109),(R Z3995 u107 107),Z652⟩,⟨Z1064,(R (R Z2641 u119 119) u123 123),Z4091,Z1064⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3003,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z261,Z1782,Z3923,Z261⟩,⟨Z779,Z2230,Z4029,Z779⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4111 u103 103),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R Z1418 u26 26),Z3111,(R Z1418 u26 26),(R Z1418 u26 26)⟩⟩,⟨⟨Z400,(R Z1901 u103 103),Z3946,Z400⟩,⟨Z814,(R u109 Z2320 109),Z4048,Z814⟩,⟨Z1196,(R (R Z2804 u86 86) u114 114),(R Z4139 u112 112),Z1196⟩,⟨Z1490,Z3328,Z1490,Z1490⟩⟩,⟨⟨Z541,Z2011,(R Z3966 u79 79),Z541⟩,⟨Z941,Z2450,(R Z4067 u103 103),Z941⟩,⟨(R u90 Z1262 90),Z2946,Z4162,(R u90 Z1262 90)⟩,⟨Z1529,Z3726,Z1529,Z1529⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
