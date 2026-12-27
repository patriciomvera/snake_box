import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2569750 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100065759117336) (lf 90119) (lf 90119)) (lf 30239724216359) (lf 1646665) (lf 132506722107568)) (node (node (lf 112710479126669) (lf 16241279011) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 7583965201) (lf 1121530463204868280)) (node (node (lf 99516339658901) (lf 14362001486) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 85837127663781805736280076) (lf 136901614182553) (lf 15638257831) (lf 3514795))) (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 8486322021408760414342) (lf 15638077641) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 131953073193006) (lf 96216999387271) (lf 96216999387271)) (lf 97318524477583) (lf 16309215443) (lf 139104664527069)) (node (node (lf 47832446984199) (lf 138552827412566) (lf 47832446984199) (lf 47832446984199)) (lf 7852236853) (lf 14765670554) (lf 3473719)) (node (lf 1318945) (lf 102816283967642) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 12482723870) (lf 40133852274697) (lf 40133852274697)) (lf 12416589993) (lf 6241755211) (lf 139104933028053)) (node (node (lf 114910844690577) (lf 138550679928886) (lf 114910844690577) (lf 114910844690577)) (lf 62126769446957) (lf 14832804051) (lf 3514795)) (node (node (lf 101715094462613) (lf 136354877866086) (lf 101715094462613) (lf 101715094462613)) (lf 12416639155) (lf 139103053717661) (lf 3195205)) (node (lf 2214797329) (lf 1441187618644951072) (lf 130307900137643) (lf 3506553))) (node (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (lf 129205167038635) (lf 1504246261309063238) (lf 1761463)) (node (node (lf 82814444134824463330082835) (lf 12885729344) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132504104607913) (lf 14564384967) (lf 3359007)) (node (lf 10404224881745549475850) (lf 66524816023593) (lf 827491) (lf 3162451)) (node (lf 1466531) (lf 1745101) (lf 139104396091597) (lf 102264245534736)))) (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 56628540203047) (lf 4899528713) (lf 7852679251)) (node (node (lf 17043571204103) (lf 16912449571) (lf 17043571204103) (lf 17043571204103)) (lf 15906218155) (lf 131955422757008) (lf 942187)) (node (node (lf 954862087519248530) (lf 15704342606) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 119311441666201) (lf 3408175)) (node (lf 720662262378037388) (lf 4094124083) (lf 1908841) (lf 3260771))) (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 3825541159) (lf 15638012041) (lf 133605898215603)) (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 96768768688270) (lf 1744981) (lf 16980476124)) (node (node (lf 100615582834823) (lf 15705350250) (lf 100615582834823) (lf 100615582834823)) (lf 16443154611) (lf 1810525) (lf 3391803)) (node (lf 2214846493) (lf 33539064438813) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 92919001325703) (lf 14362001438) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 5436448781) (lf 9298276040563618513076)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524526737) (lf 16443449557) (lf 3457297)) (node (node (lf 6789122479188201341064) (lf 136355146301546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 5973352481) (lf 3342661)) (node (lf 106113677893785) (lf 12953518240) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 9597722763) (lf 12886237248) (lf 9597722763) (lf 9597722763)) (lf 129205167022219) (lf 1712209) (lf 66528305946681)) (node (node (lf 14161191059) (lf 131954281152576) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320616) (lf 1777753) (lf 3490079)) (node (lf 10537361547) (lf 106115288719529) (lf 1876195) (lf 3359063)) (node (lf 10773348927599370633250) (lf 1630279) (lf 9298226494919463764140) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 131951596797976) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 7047159881) (lf 7718330419)) (node (node (lf 25840603750411) (lf 105564793733166) (lf 25840603750411) (lf 25840603750411)) (lf 1433647) (lf 47834460741651) (lf 2072701)) (node (node (lf 47830836387863) (lf 16912449614) (lf 47830836387863) (lf 47830836387863)) (lf 3825639475) (lf 1117012018962530504) (lf 3522863)) (node (lf 990878240020267148) (lf 3959840795) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 58829174300683) (lf 66528306159701)) (node (node (lf 79724190736521) (lf 117659958689846) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622125) (lf 5704933397) (lf 3195139)) (node (node (lf 118209782145159) (lf 16242221170) (lf 118209782145159) (lf 118209782145159)) (lf 1098979476296319124) (lf 6241755165) (lf 3375425)) (node (lf 35736342749201) (lf 68723839311917) (lf 9150666052578913616040) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 15704342558) (lf 110512261177481) (lf 110512261177481)) (lf 25841543503883) (lf 15906480331) (lf 2040039)) (node (node (lf 1812111379) (lf 128655343566906) (lf 1812111379) (lf 1812111379)) (lf 132503030849705) (lf 16443416725) (lf 3326229)) (node (node (lf 7969822190145161576584) (lf 138554572243056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 193519952724000) (lf 3244363)) (node (lf 105563922071704) (lf 614467) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 8633913990596238000266) (lf 62127843434569) (lf 1693419988130136120)) (node (node (lf 12013756563) (lf 639043) (lf 12013756563) (lf 12013756563)) (lf 32439284441139) (lf 5973401625) (lf 3227941)) (node (lf 837755303000948874) (lf 136901614297257) (lf 1892455) (lf 3539287)) (node (lf 1417385) (lf 47834057990151) (lf 1657386792527921200) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 10469228572) (lf 1006706695) (lf 1006706695)) (lf 100617059360903) (lf 14564270279) (lf 16443662547)) (node (node (lf 43432789794823) (lf 11677769774) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 14430150867) (lf 8389501021)) (node (node (lf 47832446984211) (lf 128657222615126) (lf 47832446984211) (lf 47832446984211)) (lf 4094107701) (lf 14832787611) (lf 3326259)) (node (lf 1288047087694594070) (lf 12550815914) (lf 108807751456828358694338600) (lf 3211625))) (node (node (node (lf 11208417415) (lf 286750) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 15772246155) (lf 112434676543674628493180980)) (node (node (lf 114909770817679) (lf 128655075131446) (lf 114909770817679) (lf 114909770817679)) (lf 62125695688745) (lf 7852499029) (lf 3326211)) (node (node (lf 1253401) (lf 16913309820) (lf 1253401) (lf 1253401)) (lf 1396146674501828630) (lf 14832803997) (lf 3506497)) (node (lf 2214830105) (lf 35738222010417) (lf 7315742763) (lf 3375481))) (node (node (node (lf 1006739467) (lf 16912449566) (lf 1006739467) (lf 1006739467)) (lf 90068884532266470469812234) (lf 15906611405) (lf 1990871)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 1540279456911474710) (lf 3522841)) (node (lf 17044376608779) (lf 66524279136297) (lf 133606435250403) (lf 3440975)) (node (lf 417827) (lf 11953940565911115726914) (lf 132507057873101) (lf 9663922192))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 7583965261) (lf 16712114361)) (node (node (lf 10182981059645284720658) (lf 16107044931) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 63225610002451) (lf 5973385241) (lf 3211559)) (node (lf 51129237069837) (lf 136901614280857) (lf 1612345848116068390) (lf 3375457)) (node (lf 1876141) (lf 118210990497927) (lf 132507057660081) (lf 85772107743256))))) (node (node (node (node (node (lf 155655) (lf 102264782405656) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 5436416071) (lf 1085497268139327664)) (node (node (lf 918828891648401546) (lf 16241680498) (lf 918828891648401546) (lf 918828891648401546)) (lf 7315234829) (lf 132505178579089) (lf 1024115)) (node (node (lf 117108525703317) (lf 827470) (lf 117108525703317) (lf 117108525703317)) (lf 102816619585683) (lf 136903762043093) (lf 3309867)) (node (lf 88521223397525) (lf 9150449853405433594024) (lf 15504007335) (lf 3539297))) (node (node (node (lf 2617368583) (lf 105563585773596) (lf 2617368583) (lf 2617368583)) (lf 8486322024707295297670) (lf 14027399305) (lf 16309313747)) (node (node (lf 95667109314694) (lf 133052584837166) (lf 95667109314694) (lf 95667109314694)) (lf 792729753094504590) (lf 14430134419) (lf 139104597410012)) (node (node (lf 84023517438318590189256710) (lf 15435874405) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7852171285) (lf 14765605018) (lf 3506487)) (node (lf 18144022470681) (lf 35738222026805) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 9740205152083657170950) (lf 12885426206) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11879653513) (lf 7315497035) (lf 139104933028021)) (node (node (lf 6493974569610265067656) (lf 105565599039546) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 16443416787) (lf 3547567)) (node (node (lf 101715094446217) (lf 138553901154406) (lf 101715094446217) (lf 101715094446217)) (lf 100617327796375) (lf 139103053652125) (lf 3227973)) (node (lf 4362346521) (lf 106115288670369) (lf 129207851638955) (lf 3539321))) (node (node (node (lf 2885902347) (lf 12482723875) (lf 2885902347) (lf 2885902347)) (lf 102816082649227) (lf 1504246261309063182) (lf 1117025763931635894)) (node (node (lf 10134659219) (lf 15369502784) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 14430134471) (lf 3408159)) (node (lf 102814874558611) (lf 66524816023577) (lf 860261) (lf 3277139)) (node (lf 1859747) (lf 1876173) (lf 139104396091565) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 15369175064) (lf 1204359) (lf 1204359)) (lf 56628003266567) (lf 5973352521) (lf 7852679219)) (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 131955422724240) (lf 942139)) (node (node (lf 1237015) (lf 16107044942) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 136903762043033) (lf 3440943)) (node (lf 8117288054694580748428) (lf 4094124075) (lf 66528037642343) (lf 3309923))) (node (node (node (lf 9597689991) (lf 15369207836) (lf 9597689991) (lf 9597689991)) (lf 2751782921) (lf 8560262142083443769480) (lf 1099011914909499570)) (node (node (lf 44533509398537) (lf 105565330604086) (lf 44533509398537) (lf 44533509398537)) (lf 96768768655502) (lf 5973385299) (lf 139104597410012)) (node (node (lf 118207768879239) (lf 16107044965) (lf 118207768879239) (lf 118207768879239)) (lf 12416622741) (lf 8389369941) (lf 3522875)) (node (lf 18144022437905) (lf 35738221977629) (lf 9150666052579048063176) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 827422) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 7315628109) (lf 9150688575524852891828)) (node (node (lf 7674638256168252850312) (lf 12483076154) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849709) (lf 14564368533) (lf 3490065)) (node (node (lf 7969714099905612644488) (lf 138554169589866) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 193520221225040) (lf 3162439)) (node (lf 106113677893777) (lf 12953452704) (lf 1062978719843958954) (lf 3244411))) (node (node (node (lf 10403029131) (lf 1335363) (lf 10403029131) (lf 10403029131)) (lf 6862972516324592599178) (lf 5436465229) (lf 66527500640313)) (node (node (lf 10403111059) (lf 133053792796736) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 5973401685) (lf 3522847)) (node (lf 12550643867) (lf 106115288719513) (lf 1908965) (lf 3424599)) (node (lf 1384611) (lf 47834058006599) (lf 9298240007367613317292) (lf 15369109520)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 5973286921) (lf 7718199347)) (node (node (lf 43432789794827) (lf 11677491246) (lf 43432789794827) (lf 43432789794827)) (lf 26941189316623) (lf 63227757748243) (lf 8389566573)) (node (node (lf 47832447000599) (lf 14362124374) (lf 47832447000599) (lf 47832447000599)) (lf 4094074931) (lf 1117012018962530456) (lf 3162419)) (node (lf 990879889489035404) (lf 3959775259) (lf 66528037642313) (lf 3457383))) (node (node (node (lf 10134610055) (lf 133051376877596) (lf 10134610055) (lf 10134610055)) (lf 3825541129) (lf 12175328511995280900106) (lf 66528306159669)) (node (node (lf 97316511015053) (lf 12214640694) (lf 97316511015053) (lf 97316511015053)) (lf 26941189365777) (lf 6241853525) (lf 3227907)) (node (node (lf 963870386017198226) (lf 16643981413) (lf 963870386017198226) (lf 963870386017198226)) (lf 1499191) (lf 8389369885) (lf 3408193)) (node (lf 2214846481) (lf 68723839311901) (lf 1925227) (lf 3309941))) (node (node (node (lf 110512261243017) (lf 16107044894) (lf 110512261243017) (lf 110512261243017)) (lf 58827026571307) (lf 14832771277) (lf 2040023)) (node (node (lf 3422724115) (lf 131953878499386) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 1761367) (lf 3293463)) (node (node (lf 7969822190145161560200) (lf 136355683172466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 1585317652275527712) (lf 3293515)) (node (lf 105563922071696) (lf 680003) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 3288703019) (lf 7583965263) (lf 1693419987324829752)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 63225610018867) (lf 66526426882121) (lf 3260709)) (node (lf 1286173) (lf 136901614297241) (lf 57731273252903) (lf 3211609)) (node (lf 1482921) (lf 56630151012359) (lf 1657386792527724592) (lf 133050571571216)))) (node (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 15638012103) (lf 16443662515)) (node (node (lf 43433863667727) (lf 15369355310) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 118211795902611) (lf 8389369917)) (node (node (lf 30238650327047) (lf 131955757547606) (lf 30238650327047) (lf 30238650327047)) (lf 3825639445) (lf 14832722075) (lf 3359031)) (node (lf 1288047087694594062) (lf 12550815898) (lf 108807751488355205353373736) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1335326) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 128656552321162) (lf 139104933028083)) (node (node (lf 97316510998665) (lf 131953610063926) (lf 97316510998665) (lf 97316510998665)) (lf 35737416622097) (lf 6241820693) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 128658296356966) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1396146674501730326) (lf 16980353229) (lf 3522881)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 7181459531) (lf 3424633))) (node (node (node (lf 1812045835) (lf 11677319203) (lf 1812045835) (lf 1812045835)) (lf 102816082665643) (lf 14832738445) (lf 1990839)) (node (node (lf 3422773267) (lf 12885450816) (lf 3422773267) (lf 3422773267)) (lf 132504104607917) (lf 1540279456911376406) (lf 3162395)) (node (lf 32437673631771) (lf 66524279136281) (lf 1053968771944571042) (lf 3457359)) (node (lf 811043) (lf 1679561) (lf 132507057873069) (lf 10939924496))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 3288702989) (lf 5436448785) (lf 16711884985)) (node (node (lf 10182981059645553156114) (lf 16241279043) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 92487031319405306755432466) (lf 8120901705) (lf 3309863)) (node (lf 51131384569883) (lf 106115288604825) (lf 1612345298024710182) (lf 3440993)) (node (lf 1876149) (lf 127007083520135) (lf 132506990739664) (lf 10200793112))))) (node (node (node (node (node (lf 155659) (lf 105563317338136) (lf 155659) (lf 155659)) (lf 56628540153895) (lf 5973286983) (lf 1990771)) (node (node (lf 918828892453707914) (lf 16643981347) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686315) (lf 132505178546321) (lf 1024107)) (node (node (lf 954848893111279762) (lf 1876046) (lf 954848893111279762) (lf 954848893111279762)) (lf 133603213631667) (lf 119311441764505) (lf 3326251)) (node (lf 121506840682651) (lf 9150418326558640242840) (lf 15503777959) (lf 3162467))) (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 1384489) (lf 15638143177) (lf 16309313715)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 96768768688294) (lf 16309182611) (lf 16980541676)) (node (node (lf 100615582834835) (lf 15436914790) (lf 100615582834835) (lf 100615582834835)) (lf 12416622771) (lf 120960373571738) (lf 3522871)) (node (lf 18144022470673) (lf 35738222026797) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 84122371432583) (lf 548894) (lf 84122371432583) (lf 84122371432583)) (lf 15637815465) (lf 6241787981) (lf 139104664330421)) (node (node (lf 7674566190327676371080) (lf 12482797626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446929) (lf 14295916693) (lf 3178761)) (node (node (lf 119307280490633) (lf 131957099724906) (lf 119307280490633) (lf 119307280490633)) (lf 12282388647) (lf 1135028616360984732) (lf 3260741)) (node (lf 4362346513) (lf 106115221553312) (lf 129758144512202) (lf 3162491))) (node (node (node (lf 5033385995) (lf 12483584058) (lf 5033385995) (lf 5033385995)) (lf 129205167055019) (lf 1504246261309030414) (lf 2039929)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 132504104607889) (lf 14430134423) (lf 3440927)) (node (lf 10537361555) (lf 106115288719541) (lf 893029) (lf 3293523)) (node (lf 434221) (lf 1876181) (lf 139104127393965) (lf 9664225296)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 7047094345) (lf 64329148424243)) (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 1728595) (lf 876603)) (node (node (lf 17044108140563) (lf 16241279054) (lf 17044108140563) (lf 17044108140563)) (lf 8929061901273685835922) (lf 136903762026649) (lf 3457327)) (node (lf 990879889489084564) (lf 4094124059) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 1663051) (lf 2007157)) (node (node (lf 82209907429036952849072140) (lf 12214362166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218677297294) (lf 6241820755) (lf 3162371)) (node (node (lf 118209782161559) (lf 16108003440) (lf 118209782161559) (lf 118209782161559)) (lf 16443187381) (lf 6241820701) (lf 3277117)) (node (lf 35736342749209) (lf 68723839311925) (lf 9150666052579048063144) (lf 3506545))) (node (node (node (lf 92919001391241) (lf 1875998) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 14027432139) (lf 9298262528114529304756)) (node (node (lf 7674638256168252833928) (lf 15369453626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 16443482325) (lf 3391763)) (node (node (lf 7969822190145161576596) (lf 133057014022256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 193520221224992) (lf 3342663)) (node (lf 106113677861009) (lf 106115221553312) (lf 129207784521898) (lf 3342715))) (node (node (node (lf 11476770955) (lf 639011) (lf 11476770955) (lf 11476770955)) (lf 8633913991695816810658) (lf 62127843434573) (lf 1693419988130267224)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (lf 8855301943827363070096) (lf 5973401673) (lf 3178789)) (node (lf 12550627475) (lf 136902151184567) (lf 1941733) (lf 3473751)) (node (lf 1417379) (lf 56630151028807) (lf 1974385) (lf 126453501706256)))) (node (node (node (node (lf 89070240874630) (lf 136349643374616) (lf 89070240874630) (lf 89070240874630)) (lf 127005338443943) (lf 7047028745) (lf 63228563054643)) (node (node (lf 43433863536651) (lf 11677581358) (lf 43433863536651) (lf 43433863536651)) (lf 1360113478899417126) (lf 12470512451469814947906) (lf 8389566557)) (node (node (lf 30238650327059) (lf 15369683030) (lf 30238650327059) (lf 30238650327059)) (lf 3557187605) (lf 1117012018962432152) (lf 3277107)) (node (lf 18144022454287) (lf 11584825526706189451290) (lf 66528037642281) (lf 3506535))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 15772262603) (lf 68727597867093)) (node (node (lf 114908697059469) (lf 15369420854) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688749) (lf 7852466261) (lf 3285391)) (node (node (lf 963870386017198214) (lf 16644874360) (lf 963870386017198214) (lf 963870386017198214)) (lf 31339772796951) (lf 12839492372788570325020) (lf 3440961)) (node (lf 4362346527) (lf 95509714816837451367415836) (lf 7315742819) (lf 3342709))) (node (node (node (lf 900812294115631238) (lf 16241279006) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 15906513101) (lf 2039991)) (node (node (lf 1812127763) (lf 133053390143546) (lf 1812127763) (lf 1812127763)) (lf 132504104607919) (lf 48934106587159) (lf 3424537)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 1859683) (lf 3342667)) (node (lf 319523) (lf 811075) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 15435874339) (lf 13624270987) (lf 13624270987)) (lf 4094009387) (lf 5436465169) (lf 16712114409)) (node (node (lf 14161436819) (lf 15435874371) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 66526426882073) (lf 3309861)) (node (lf 51129237069845) (lf 106115288703129) (lf 1612345848116297798) (lf 3244381)) (node (lf 1876137) (lf 98531217785703672605851654) (lf 1657386792259289136) (lf 136349106503696)))) (node (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (lf 127005338427527) (lf 13490512009) (lf 134706483716307)) (node (node (lf 81605370651179753903570950) (lf 126455514972206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 97318524510375) (lf 16309199059) (lf 68726792364093)) (node (node (lf 47830836371463) (lf 133055269191766) (lf 47830836371463) (lf 47830836371463)) (lf 7852204085) (lf 14161633435) (lf 3408183)) (node (lf 1288047087694561294) (lf 12550750362) (lf 132506789404873) (lf 3342697))) (node (node (node (lf 13356032135) (lf 11677319198) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 1679437) (lf 139104664576213)) (node (node (lf 114910844559501) (lf 133053121708086) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446959) (lf 7852433429) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 131956831289446) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396146124410372118) (lf 14832738461) (lf 3547567)) (node (lf 2214830097) (lf 1441187618913452064) (lf 7181262891) (lf 3449251))) (node (node (node (lf 1812062219) (lf 11678277678) (lf 1812062219) (lf 1812062219)) (lf 129204361732267) (lf 15906480269) (lf 1892567)) (node (node (lf 5570256915) (lf 12885540928) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 1540278906820018198) (lf 3244315)) (node (lf 32437673615379) (lf 35737953542169) (lf 1089997568963535010) (lf 3490127)) (node (lf 1368227) (lf 1745097) (lf 139104127639757) (lf 95667175669776))) (node (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 7583965257) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 16643981379) (lf 86321931657363) (lf 86321931657363)) (lf 102816619602099) (lf 5973286937) (lf 3326247)) (node (lf 85835946946058649289785356) (lf 136902151184553) (lf 15638257891) (lf 3473761)) (node (lf 1026919682631073954) (lf 117661167575174) (lf 132506990739632) (lf 10939990040))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201186328) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 30239724199943) (lf 7047028807) (lf 7852679267)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (lf 11611234445) (lf 114912656949392) (lf 1024059)) (node (node (lf 954862087250813074) (lf 15435874382) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213598867) (lf 136903762043081) (lf 3359023)) (node (lf 86322065875085) (lf 1531963) (lf 1044962122311188646) (lf 3228003))) (node (node (node (lf 2617434119) (lf 10469621788) (lf 2617434119) (lf 2617434119)) (lf 3288670247) (lf 14564270217) (lf 16309182643)) (node (node (lf 44531361898505) (lf 138550143057966) (lf 44531361898505) (lf 44531361898505)) (lf 792729753094504590) (lf 1089988771796639890) (lf 16980541660)) (node (node (lf 118207768879251) (lf 15704342629) (lf 118207768879251) (lf 118207768879251)) (lf 12148170901) (lf 14094516378) (lf 3359035)) (node (lf 35736342749213) (lf 35738222026781) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 110510650499207) (lf 639006) (lf 110510650499207) (lf 110510650499207)) (lf 15637881001) (lf 7315529805) (lf 9298276040563618513108)) (node (node (lf 7674638247921714299016) (lf 12482887738) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751783085) (lf 14832836821) (lf 3211535)) (node (node (lf 119309428007061) (lf 133056611369066) (lf 119309428007061) (lf 119309428007061)) (lf 828762948696850582) (lf 6241853473) (lf 3293509)) (node (lf 88521223381137) (lf 12953518256) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 5033517067) (lf 12885426211) (lf 5033517067) (lf 5033517067)) (lf 129204361715851) (lf 1504245711217672206) (lf 66528306077753)) (node (node (lf 12013707411) (lf 128655746220096) (lf 12013707411) (lf 12013707411)) (lf 7084346957107568115856) (lf 972895731106496662) (lf 3473695)) (node (lf 102814874558603) (lf 101717107974297) (lf 958565) (lf 3342675)) (node (lf 827437) (lf 125358554317000) (lf 8855504637150434525356) (lf 9664315408)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 5436416009) (lf 7718330451)) (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 15906218125) (lf 63227757764691) (lf 1702428836518248506)) (node (node (lf 30238650343447) (lf 16643981390) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 136903761928345) (lf 3506479)) (node (lf 990879889489084556) (lf 3959840811) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 43435877294091) (lf 68727597867123)) (node (node (lf 82209907429036952849072136) (lf 12214452278) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1450033) (lf 7852433491) (lf 3187075)) (node (node (lf 118209782145171) (lf 16241279077) (lf 118209782145171) (lf 118209782145171)) (lf 16443154581) (lf 8389369933) (lf 3350935)) (node (lf 2214846489) (lf 35738221912093) (lf 9150634525732254580904) (lf 3539313))) (node (node (node (lf 110511187435657) (lf 15435874334) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 14832738507) (lf 2040051)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 14832803989) (lf 3178773)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 193520221159456) (lf 3162443)) (node (lf 88521156264080) (lf 581699) (lf 1941613) (lf 3391869))) (node (node (node (lf 13624254603) (lf 1335374) (lf 13624254603) (lf 13624254603)) (lf 8633859947400709554314) (lf 5436465225) (lf 1693419988130267192)) (node (node (lf 14161207443) (lf 138551351017536) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 8120901719) (lf 3195173)) (node (lf 12550627467) (lf 101717107875993) (lf 2007269) (lf 3490135)) (node (lf 1482915) (lf 56630687948871) (lf 1657386792527921232) (lf 128652524994576)))) (node (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 14027399367) (lf 16443662563)) (node (node (lf 25840603750407) (lf 117659421818926) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 12470512450370236071954) (lf 8389566525)) (node (node (lf 47830836371475) (lf 126458199326806) (lf 47830836371475) (lf 47830836371475)) (lf 7852171315) (lf 14832787659) (lf 3309875)) (node (lf 17044242358287) (lf 102816351084699) (lf 108807456308923179341512744) (lf 3539303))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (lf 7046766601) (lf 13758980235) (lf 68727597867061)) (node (node (lf 97317584773263) (lf 126456051843126) (lf 97317584773263) (lf 97317584773263)) (lf 35737416622121) (lf 5973385237) (lf 3293443)) (node (node (lf 963870385950048390) (lf 16912449637) (lf 963870385950048390) (lf 963870385950048390)) (lf 1396146674501828646) (lf 16980353237) (lf 3473729)) (node (lf 35736342732825) (lf 1581121) (lf 7315742795) (lf 3252619))) (node (node (node (lf 1138699) (lf 16643981342) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 14027432077) (lf 1990887)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 132503030849681) (lf 1540279456911474758) (lf 3490073)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 31339772715033) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 352291) (lf 696397) (lf 139104396091627) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 15436374118) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 62127843434513) (lf 16712114393)) (node (node (lf 7748434236364146507923) (lf 15704342595) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 8120901717) (lf 3326245)) (node (lf 33537051025421) (lf 136902151184565) (lf 1612345848116297766) (lf 3318163)) (node (lf 1482925) (lf 98531217821732469624815622) (lf 132507057856689) (lf 138548129792016)))) (node (node (node (node (lf 4764803079) (lf 100066027552796) (lf 4764803079) (lf 4764803079)) (lf 8486322024707362447522) (lf 14564335817) (lf 134706483716275)) (node (node (lf 96216999387275) (lf 128654538260526) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 14295916691) (lf 14020088509751603462204)) (node (node (lf 47832447049751) (lf 136353804124246) (lf 47832447049751) (lf 47832447049751)) (lf 4094074901) (lf 14765670602) (lf 3424567)) (node (lf 1288046537603203086) (lf 102816283967642) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 12214255646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 5436448843) (lf 139104664576181)) (node (node (lf 97317584773257) (lf 136351656640566) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688721) (lf 14564368595) (lf 3482023)) (node (node (lf 84122774184073) (lf 133056342933606) (lf 84122774184073) (lf 84122774184073)) (lf 101717107957927) (lf 16980353181) (lf 3178821)) (node (lf 4362346525) (lf 1441187618913386528) (lf 130307900334251) (lf 3473785))) (node (node (node (lf 2885804043) (lf 12214255651) (lf 2885804043) (lf 2885804043)) (lf 102815948431499) (lf 44535523139655) (lf 1892535)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 106114751733905) (lf 14564384979) (lf 3391773)) (node (lf 32437673615371) (lf 66524816023605) (lf 1089999767986790562) (lf 3539279)) (node (lf 1400995) (lf 1876169) (lf 139104127639725) (lf 100065222246416))) (node (node (node (lf 95118293082253) (lf 16107462768) (lf 95118293082253) (lf 95118293082253)) (lf 4094009357) (lf 5436416017) (lf 136905641238713)) (node (node (lf 117108257235091) (lf 16912449603) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 8120901657) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 136902151184537) (lf 128108608643239) (lf 3490145)) (node (lf 1368103) (lf 126457260597382) (lf 132506990543024) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22424acc5650ba9 0x1f8a4adc2bf058a 0x256e4ad87dd057a 0x15d24aec47308c1) (w 0x15da4afc3cf07aa 0xf9a4b0c1d503b6 0x22c14b4963883e 0x259e3e9878e92cb)) (q (w 0x1cc4370c7d30dc1 0x25ae3de870a92d3 0x13fc406496d8f22 0x25c63e9873092df) (w 0x1e4c33786bf0f7d 0x1cee361873a92e7 0x1ef437249758782 0x25bc4a049778f22))) (q (q (w 0xf04360873892df 0x5541cd49798dd2 0x25f63de87ba92f7 0x2606337897f8e6a) (w 0x1ef43d349838782 0x1f0a4c3c7bb130b 0x262637586710d86 0x1c1a4c5c50907cd)) (q (w 0x1ef43bd498d8fa6 0x15444c8c7bb131f 0x15424cac6711327 0x162c3364997836a) (w 0x266e37087789333 0x1f4c3dc499d833a 0x26863e98778933f 0x15d44d1c9670f71)))) (q (q (q (w 0x1c9a4d2c58b1332 0x12043ec47278fa6 0x1afc3c949a790a6 0x1c1e4b887069353) (w 0x258a4b8c99f0e35 0x1f4c3d249ab889a 0x26be4c88670935b 0x1e7a375c6c30dd5)) (q (w 0x1754378879f8f6e 0x17543cf87429363 0x1e0436545d587b2 0xab23cfc7ad0d97) (w 0x82414a49b384ca 0x26de126839c936b 0x1e9230ec61d0b89 0xc141cc49b9931a))) (q (q (w 0x26f615e83c09377 0x26fe38687ab0dcd 0x270641e82651081 0xf042a8866b0be9) (w 0x270e39887790f4a 0x27160f083070029 0xcda389c7c70e25 0x26b43c749c786aa)) (q (w 0x27264df819a8f1f 0x1afc373897b0335 0x43c0ce49cb8e1a 0xa2435249cd835e) (w 0x27462eb85fa939f 0x6724e9c5d70b89 0x7f24eac3bf12d2 0x21cc00a49d786ea))))) (q (q (q (q (w 0x276e1b7814893b3 0x1ce44eec7810efd 0x1d6a4f0c54f13bf 0xb841e649e38f56) (w 0x1d763c0875c93cb 0x1af438f49e78e1e 0x27ae4cd854e93d3 0x27b60b281690029)) (q (w 0x27b2394c7d10e51 0xefa4f6c16b10ca 0x222c00a49ef93c2 0x21a6434801493e3) (w 0x1d22432c8650029 0x27ce37b83d90d76 0x27d6354828d0795 0x262a4ebc37b13ad))) (q (q (w 0x277c1df498b8a0a 0x1c3635f870c93ef 0x1c6a4fcc7370532 0x25fc33849fb8fa6) (w 0x27fe4fd873093fb 0x1b043914a018676 0x2816374833b1407 0x281e2b6856f0d45)) (q (w 0x1b94504c7bd0ed5 0x1da2506c4db1417 0x28463dc8a0f8fa6 0x1eba509c9e90dc9) (w 0xcf250ac5f50d86 0x4da50bc6e91406 0x218400a4a1981d6 0x286e361871090c3)))) (q (q (q (w 0x28243ac4a1d8532 0x288616383ca943f 0x237c4588355123d 0x289629d83e69447) (w 0x22c4513c4ef117d 0x28ae50787789453 0x1ba23e7c7d10f9d 0xb1c0fe4a2d8d82)) (q (w 0x28be49c888b114e 0x1ba414c86c10e1d 0xbec35a87148d83 0xb3445346b58de6) (w 0x21cc0fe46e9945e 0x1cfc1ec4873922a 0x77c0f08398945f 0x15b42b786a49463))) (q (q (w 0x28c651889d71467 0x222e49c888b03f9 0x24e61ba837b1462 0x1aee0f486bb0ded) (w 0xc6e1ec831b0e92 0x1bde1e382850731 0xa9251ac98d0ef1 0x9942e44a3784ca)) (q (w 0x28ee16a83c69473 0xefa4d8c9b103d1 0x1f4c3ab4a3d93f2 0x1b9a520c779147f) (w 0x26a43b64a4393c6 0x25ae4b5871e948b 0x672523c2db0795 0x1ef43ac4a49941a)))))) (q (q (q (q (q (w 0x233c1d3882c9497 0x20cc1d388d4949b 0x29462c58578949f 0x52529c9790339) (w 0x21bc00a4a5590ba 0x295e193810890df 0x67252cc2630551 0x16ba52dc299137e)) (q (w 0x29762ff85fd0842 0x297e10882cd0555 0x233c427815b1059 0x298e17e839894c3) (w 0x299620f84250c01 0x2292533c6bf0f51 0xe12534c89709de 0xf02535c1f103ee))) (q (q (w 0x5ac0e74a6d8576 0x29c611d821e94df 0xf9a539c98b09cd 0xbbc1cc4a758932) (w 0x154a53cc24d14ef 0x91c21545539322 0x17a62b685e894f7 0x29f632e8659127d)) (q (w 0x29f448b86571239 0x29fe192839a94fb 0xa6a540c24110e5 0x1f1c3564a8392d6) (w 0x7a400386ed150b 0x94e1298257150f 0x19c212bc6310ce1 0x18bc42b4a8989fe)))) (q (q (q (w 0x132e26581089517 0x2a364a0865d123d 0x2a343288653122d 0x25241aa88e6951b) (w 0x2a2e5458858951f 0x2a4632786531239 0x2a444a98659123d 0x22c432d891c9527)) (q (w 0x198432c88bc952b 0x1c1c1df4a95952a 0x1ab40034a97852e 0x25c433946ad8d5e) (w 0x13042a246af8676 0xd4c1aa88149533 0x87e0ee821e9537 0x2a7644683551121))) (q (q (w 0x1caa54fc3e909cd 0xd6c33846c38d86 0x2404329890e8e57 0x2a261ad8a889543) (w 0x15ea2a9c4ff0aa6 0x15a42ae4aa38412 0x1afc3904aa583c6 0x1dc03c85cc954f)) (q (w 0x2aae2e785c69553 0x10842434aad849a 0x1732557c5fd0bfe 0xf02558c07300ea) (w 0x162c3394ab386aa 0x2ade2eb85c6956b 0x1cda4d6c9ad0ead 0x18b435146bf8d7e))))) (q (q (q (q (w 0x2aee13282a89573 0x1a9a35fc6bf0f51 0x175c35147a98c5a 0x2afe1aa8842957b) (w 0x2b0632a86531161 0x2b0e328864f0ab9 0x2b1632d865f0ab9 0x147c512c5371449)) (q (w 0x5b42518526958f 0x2b2e264864a9593 0xef4566c9ff0671 0x262c09384e6959f) (w 0x2ae62e78ab895a3 0x1e4a569c16d0a41 0x14a455c4793954e 0x2b562728526954f))) (q (q (w 0x147a56bc62d0d49 0x129a56cc537093a 0xda41e34adb8986 0x2b7e2fc85e695bb) (w 0x17ea570c5cf0d51 0x26e414b4ae38b3a 0x1af438f83369373 0x133435446bd85de)) (q (w 0x1d863e387608e3f 0x16242ba4ae58e7e 0x1d3e3e3874e95cf 0x1fc2574c62f1221) (w 0xa4415e88a10576 0x2bb61ad88ec95d7 0x1e42577c4a10a4d 0x267c3ab4af18f7a)))) (q (q (q (w 0x267e0fb82ec8eaf 0x17ec2ff82450b5d 0x132421383e695e7 0x2bde228843a95eb) (w 0x19c257cc0790875 0x27ec3d24afb89ea 0x15e43c9833a95fb 0x2bfe21c85268f27)) (q (w 0x1c424dcc9b90be5 0x1ff400a4711942a 0x1c542873e8ffb 0xbd45434a1587b2) (w 0x7ac00a4a8585e2 0xf24120838483d7 0x10841f34b018796 0x2c1618283a09607))) (q (q (w 0x1a8a4f9c9f303d1 0x15a42ad4b078992 0x7d402883e68ab7 0x27de4fb854c80a3) (w 0x1eb2584c4810aa1 0x10d42914b0b8f02 0x2bfc44f4b0d8a76 0x13c42a64aff8d12)) (q (w 0x2c464ff83c0961f 0x2c4e446808b0fbd 0x182c35ac6b503d1 0x282c26c4b15862e) (w 0x266c2a64b178332 0x149c22785209633 0x2c6e0888198889f 0x157632c865d0ab9))))))) (q (q (q (q (q (q (w 0x2be62908af90a3d 0x2c7619c8a130339 0x192a58fc3b30779 0xef2590c3290c42) (w 0xb842fe49fd93fa 0x118c520854a9647 0x28ac2a84b2588e6 0xf22594c4db164f)) (q (w 0x16243004b2b8392 0xd8c1e08673055e 0x2cbe1948398965b 0x66c598c99b0aa1) (w 0x2cd604684751667 0x19ca59bc15b0331 0x264e2c584ff1326 0x2c6c08884f11419))) (q (q (w 0x2cee2ee85c49673 0x17323bfcb0b0efd 0x29042304b0b8872 0x280c3b74b3d8aa2) (w 0x2cfe50983389407 0x263e3b5898f0a99 0x2d0626c8a0b0339 0x17ba5a1cb310331)) (q (w 0x28340cc4b4588e6 0x20f25a3c11f141b 0x9a45824b49823e 0x2d3623785509697) (w 0x20725a7c2df0799 0x1d241ec4b518352 0x5ac5a881988e93 0x2d442a64b5382aa)))) (q (q (q (w 0x17325a8c5290a72 0x4b43ff4b558aaa 0x1c6e4d0871a825b 0x268608981c31651) (w 0x2d5e2f7878f0ae9 0x1dba5acc58b08e6 0x275c1e64b5b8f02 0x26644c385ee93af)) (q (w 0x2d7644e88a10b16 0x223a392c73d0e49 0x11cc5ae4b5f8d0e 0x91c1e64b5d9142) (w 0x2d4a5b0c2e10c02 0x20f408f8b511336 0x229c5348687111e 0x2234293851f15b2))) (q (q (w 0x193c32c88970cb6 0x25744d685ee9337 0x162c5b1c47315b3 0x22942e788a116cb) (w 0x225c44a83ef0c9e 0x2d4c2904b678cb2 0x1ef43bc86e516a2 0x136c3b4876b0fa6)) (q (w 0x2d7c446883d023e 0xf1a5a8c89714d2 0x2d444534b5f85c2 0xfbc5b385d716a3) (w 0x225c4cd842d112a 0x227432d86590c9e 0x11cc2f9499b8cae 0x223c0b5881c96cf))))) (q (q (q (q (w 0x47c5a186870352 0x114428f4b6982aa 0x266c1f38b6b88b2 0x47c0cc499b9136) (w 0x1e143e3873e96db 0x11c431a855707b2 0x1e542f789990aea 0x1f4c3c087a50f72)) (q (w 0x162c26b87690ede 0x1ddc3d9447187de 0x18d61ec86390e8e 0x15d239fc49d07cd) (w 0x26142f747698b16 0x11c426b846d0ed6 0x275a238c58b07de 0x22443ee87ff05ca))) (q (q (w 0x6840da81b3035e 0x13623b5c89b10ba 0x1cfa3b7c77b1412 0x1d0c1ec47d38bb2) (w 0x225453484708e87 0x216c44985dd114e 0x22742e785b31132 0x1cfc45088a5112e)) (q (w 0x266c24686051136 0x1f4c32786590cae 0x20f2238c89b1336 0x28ac2a5473f8352) (w 0x1d1c1ec47d389b6 0x217621a8ac68e8f 0x19b24c2c27d0ba9 0x18b42a5899b9322)))) (q (q (q (w 0x275e35486a50a52 0x20f25b7c1a90a99 0x29042a74b71836a 0x2345bac46316e7) (w 0x1eac373819a96ef 0x234232875b8eb6 0x125c57283d896f3 0x224417287dc95cb)) (q (w 0x149a5bdc1b50366 0x47c19c4b7d82de 0x25743ab899896ff 0x2d5c34989a48eaf) (w 0x2274450858b08e6 0x2d5e29b86a2934b 0x2e0644e87691141 0x224454e83630259))) (q (q (w 0x1e465258790825b 0x2972525c42d0b89 0x226c3b58b7b03e2 0xabc2c485fc96f7) (w 0x2a740e283c10ce6 0x1a945a84b839122 0x196444b864f07de 0x11c444a865b113a)) (q (w 0x22541f789a496a3 0x21742e288a70aaa 0x225c44e889b086a 0x1134229851e90bb) (w 0xf9c534885d15e6 0x1964238889b16a2 0x257242ec64f114a 0x1d6444a89a587de)))))) (q (q (q (q (q (w 0x18b44cc87bb0f7a 0x2da441e47bb885a 0x18f426688a70a42 0x2bcc234844d07ce) (w 0x171453487bb1142 0x11c444d885d0c2e 0x225c32d888d113a 0x195c32c864f114a)) (q (w 0x1eee50884d688e3 0xf0242ec08d0335 0x39c52b4b5186a6 0x156e0f1855a94af) (w 0x191a111c1dd0445 0x15bc32546478ade 0x19362b7864c8c97 0xc2a2afc1e30abd))) (q (q (w 0x77c135430b83c2 0x9b60ef826c84d7 0x9ba138c1df04e1 0x774110426f83be) (w 0xc360f0830c8443 0xc22324c56f0c91 0x15b42f3430983c2 0x16b62b585ac8bcf)) (q (w 0x16c22d5c56b0b55 0x15b42f545b18ad6 0x16be2b585ae8bd7 0x2bd2538c1dd14e1) (w 0x15bc5654af58ade 0x2b0e0f18ac29597 0x2c82562c1e31589 0x78c2ae4b218ade)))) (q (q (q (w 0x165e2b185968abb 0xfda31cc5670c71 0xf4421943f7879e 0x9660eb82588867) (w 0x166a2ccc5630b31 0x76417d459b8ac6 0x8360ea820c85f7 0x125224bc3d3092d)) (q (w 0x754107449587a6 0xfd61e783f4841f 0x2b7a2abc1db0aad 0x159c58a4adf8ada) (w 0x94e0eb8252962b 0x1a4d0c4f11341 0x1ae400346b78d6e 0x1ac635880068d73))) (q (q (w 0x382003c6b3000d 0x1bb40f440e18d9a 0x1b3637781e88d67 0x7a2376c6f103d1) (w 0x1bd40f446ef8de6 0x1bc63a083d883d3 0x1a3a1ecc74507b1 0x1f3434746f38f96)) (q (w 0x1a3e3e2868e8deb 0x38236fc7d10dbd 0x1ef436a40e18fa2 0x1b263d586c88dab) (w 0x1b6236bc7810dad 0x1f1c3c246d98e7a 0x1d063e3874a8e7b 0x1bfa36dc7c70db5))))) (q (q (q (q (w 0x1f1c34746ff8f8e 0x1ac63e486b08d1f 0x1bc2366c7c90d99 0x1edc3c346f18f92) (w 0x1e3db80068e8b 0x1d0a376c7b70dd9 0x1e8c3c447438f6e 0x1bbe3d186ee8e97)) (q (w 0x1b4a1ecc7a307b1 0x1ddc3a946d38eee 0x1d963bb87648ea7 0x1d1a35bc7770d6d) (w 0x1cbc36847478eee 0x1bf639786fc8da3 0x1c62382c72f0e09 0x1cbc35c47198e5e))) (q (q (w 0x7760ee80148d73 0x520f7c1ef0029 0x77c00a41e383c6 0x7860f0801483bf) (w 0x520f6c1ed0029 0x20ec00a472f90d6 0x1e0643b80148eef 0x523c2c8830029)) (q (w 0x206c00a478790fe 0x1e8e44380148f13 0x523d5c87b0029 0x340fe40158fb6) (w 0x4600881fc801b 0x155a009c01303f9 0x157a0fec56107aa 0x130c59045578ad2)))) (q (q (q (w 0x158622a8ade8abf 0x2cd23dbc1d91629 0x6bc59c47bd8366 0x1eee3dd89988f8b) (w 0x7823e3c3b90cdd 0xef23e4c011001a 0x16444f947cb874e 0x1dc13745918b1e)) (q (w 0x1f46079839a8f9b 0xefc35fc6bf0be5 0x206e35b87168fb7 0x20ee3388a1109b1) (w 0x1aea435c75b08cd 0x299c2f948778762 0x21fe35c878c90f7 0x220e1e0897f0ce5))) (q (q (w 0x17fc2fd82af0b12 0x4c0068a54910f 0xdd416d897f8022 0x226c1e483cb06f6) (w 0x1d6e3ad846293e7 0x148256fc08d08ee 0x44458b4b15891a 0x20ee089883a9643)) (q (w 0x226c1bb837d12fd 0x2ce62e785c4966b 0x17aa5b4c4c30d4d 0x44c26c4b858512) (w 0x1a8c2e785ee970f 0x18bc3b688a714ce 0x162c1f787bb09ae 0x2e2e01a81dc9713)))))))) (q (q (q (q (q (q (q (w 0x1e6a41dc35b1075 0x6ac5a04b8d8e8e 0x19c25c7c4f50222 0x2e4e3dc8b918f52) (w 0x1e642cb4b95941e 0x4ac52a46cd8d9a 0xabc2fa479995a2 0x19cc1a48667079a)) (q (w 0x1ee433687a50f72 0x2e660aa8520972f 0x10b45cdc1550a45 0x2e7e32086a2973b) (w 0x2e86246842d0a3d 0x2caa5d1c5db0bf9 0x226c4bf4ba586d6 0x2e9e0df89f692ff))) (q (q (w 0x165a5d4c02507ed 0x150c1f34bab846a 0xf2c44845418a82 0x153c2fa8b71055e) (w 0x2c1a2a1c4730b16 0x70c1de4b07898e 0x17d4116866e96e3 0x197457945958b2a)) (q (w 0x2ebe17283ca975b 0x70c0e088910fba 0x105c2fd4bb18342 0x10842fe4bb38836) (w 0xcbc0a74bb58bfe 0x2ee63b2878a976f 0x2ea62318ba908c1 0x19b4339831d0c71)))) (q (q (q (w 0x11142208460863b 0x18401086b89777 0x125a5dec46508c2 0x2efe26b84db01b2) (w 0x6840df89f31121 0x1d9a4f9cbb10ffe 0x136c06c8497177a 0x127423840d989ae)) (q (w 0x19c2238c89b07ce 0x14d25d5c66d1756 0x171229ac7430eea 0xf322ecc5d9086a) (w 0x184219477585ca 0x228a5d8c46508c2 0x112c4c24bc18cb2 0x26162c585ef0bea))) (q (q (w 0x22845e1c5d70d51 0x22642d98985178b 0x229c29488a51126 0x14fc39f881c978f) (w 0x2f2e35d879c9793 0x2f361de89df0a99 0x2ecc3ccc79909cd 0x2f3e44d86a9144a)) (q (w 0x2f3c5e8c5170d51 0x2a942e284350872 0x2bba5e7c5d70cba 0x24c35c4bd382d2) (w 0xfac37587490336 0x2d0c59e8783022e 0x14c40d480170aa2 0x207441e8a550a5a))))) (q (q (q (q (w 0x10e40aa816b02da 0x14a428f8521085a 0x2f5642d88931132 0x1a2c447816f15fd) (w 0x5bc21c852295ff 0x135c304899897af 0x1de43bd8a0f12fa 0x2f6e51286a897b3)) (q (w 0x28c45954bdd8b3a 0x6a4448881d13ea 0x2f7e2a889970342 0x27425f0c3290c95) (w 0x11cc45085d717ba 0x20f25eec89b08d2 0xca41cd815516da 0x2c8c16d86a512fe))) (q (q (w 0x12143ee81bd1706 0x274439d86eb12fa 0x2ed440e87830ef6 0x289429f854b0b3a) (w 0x226c2eb86a90a52 0x2f7c41e4b83911a 0x14845a9883c97bf 0x283c5a484d9091a)) (q (w 0x2d263c187790dd6 0x1ffc24687a91075 0x2d242a58bdf17aa 0xcf437d820e9693) (w 0x184c1f886b70b2a 0x136c0ac81570c12 0x47c0d48b6d09b2 0x25f441e885b1126)))) (q (q (q (w 0x1bac3928a0f14ce 0x1e0c3bc877d0ef6 0x14a429f854b103a 0x2f745c188a11692) (w 0x22942b8865f111a 0x1a0c4538a69112e 0x1a2444f868b111e 0x146c1cd45959146)) (q (w 0x25fc35482fd1693 0x17fc17182dd0b8a 0x11d445087dd0bae 0x2e0e552846908e6) (w 0x12345c4862d0f75 0x22845ec854b17aa 0xfbc53488a51786 0x198c5c18897113a))) (q (q (w 0x223c344889f0b2a 0x228c34188a70d16 0x11842eb8a4a8f77 0x1de45ec8a3f1142) (w 0x2e0c3dd85290a96 0x2274552866307de 0x229c447889f0b2a 0x228c341868b0d12)) (q (w 0x16565348897114a 0x10ec3ddc4510d51 0x1a9c310839a9497 0x2e2658c8b6c9707) (w 0x2f560aa883d0352 0x16523b7c76f0a99 0x2ae456c4bd98cae 0x2284239858b0eae)))))) (q (q (q (q (q (w 0x227428f842d1786 0x2ae62398bc48eaf 0x1a344538757113d 0x22741f7888f0d0e) (w 0x196c5a3888c8eaf 0x5ac40e883d0352 0x22741f7852102aa 0x29a42ca8bd90eae)) (q (w 0x26623abc8a5112e 0x25f406c84d7095e 0x1de43bd8a3f141e 0x2b661f784730a96) (w 0x1daa5e2c16b0735 0x1dec2a68b7b0bb6 0x20f408f84db1412 0x228432d888d07de))) (q (q (w 0x2f6444e852915b2 0x229444b8a690c0a 0x1a1444f889310b6 0x1dae45387570b2a) (w 0x1a925bdc3a7174d 0xb844bf8ba78c7e 0xabc5bd889105b6 0x1a3444f85d7176a)) (q (w 0x259c57389d097bb 0x153459e877908d2 0x1bcc3a281fd0e7e 0x2b6445083ef0b66) (w 0x2f7e348889310b6 0x10ec5f1c07b0739 0x149c2168bdf17cb 0x20745ee888f17aa)))) (q (q (q (w 0x1dac512853b0a7e 0x228444d865b111a 0x22743ab852915b2 0x29a42ca860517b2) (w 0x224c42d88a5112e 0x20f42998b6e8eaf 0x32a3b5c16b103a 0xef41dd81a1055e)) (q (w 0x224454e86710d2e 0x283c3dc87710e76 0x176c0e580848777 0xb945da80cb018e) (w 0x11d43ee80470776 0x11c4450808708d2 0x10d44d2846708c2 0x2954291865b085a))) (q (q (w 0x165425288a517ae 0x1a1444f876d13c6 0x229c343888f0ed6 0x123426b8a090ef6) (w 0x2f6444e83ef0eae 0x11821ddca69112e 0xfbc291842d1572 0x175c30e8abc88e3)) (q (w 0x1e2c3a98bb08c3b 0x11cc56c81fd1776 0x147430e88a11702 0x216c449889f08e2) (w 0x1db44d489e30c0a 0x22741f7848d09ae 0x148c5f18a4a88e3 0x11bc0498a148c3b))))) (q (q (q (q (w 0x15440cd8bbb0a5a 0x2d4c0d481170a9a 0x295440e883d002e 0x18740aa816f02d6) (w 0x11c42d9868d111e 0x129442d88931132 0x1db44f187710dd6 0x123426b8a090ef6)) (q (w 0x22941dd889d07de 0x2f6453487570b2a 0x189c1cd43bb912e 0x2f244538687111e) (w 0xeec29485190a9a 0x123426b8a090ef6 0x2f6444e83ef0eae 0xeee53488970b2a))) (q (q (w 0x1aa42e787a916b9 0x227c5e1865d114a 0x228c34188a70d12 0x2f1c2a744718776) (w 0x278c51f877d0f4a 0x4ac27383e908c2 0x207441e8a550352 0x5ac0b6842d113a)) (q (w 0x11cc290851f0cba 0x229c5eb8bc31142 0x148c2e0839c8b2b 0x24c2988a148c3b) (w 0x153a2a3c5470336 0x207408a85470352 0x18740aa816b16a6 0x2774330888d107a)))) (q (q (q (w 0x17bc3d787ad0dd6 0x216c44988990b9e 0x2f5c52a801708e6 0x1a2444f868b111e) (w 0x22742c586a91146 0x1ffc2ca84a30cba 0x13a427d84f709fe 0x227c5e188a108e2)) (q (w 0x1a2c34488a7111e 0xeec45288a30d06 0x662238c3bb0cb2 0x1a2c5e0454793d6) (w 0x4b44f988868b2b 0x109417284e71122 0x11a423a89d10fba 0x4b62eb8bb3176a))) (q (q (w 0x187620f842513a1 0x154c1ad860b0671 0x198444684e70216 0x152c3c1872513e6) (w 0x18742eb8bb3025a 0x1a0c4538689113e 0x1974552412d9146 0x14a409685170b8a)) (q (w 0x175c29f881d114a 0x289430e8bcf0ffe 0x1a0c453889b08e2 0xeec4518689113e) (w 0x18745e787ff09fe 0x1a2444f83bb114a 0x228c34188a7144a 0x275a096c89b08e2))))))) (q (q (q (q (q (q (w 0x22742c585ef0b9e 0x11cc34188a70cba 0x152c3be8a671142 0x1e622a9c8a108e6) (w 0x6842a147539136 0x28fc3be87a50a9e 0x149c216895d13c6 0xfa41fc8a5502da)) (q (w 0x1ffc32e889d0ea6 0x2bfc2a984e909fe 0x17ba2a1c8a108e6 0x2a942c585539672) (w 0x1df4533865d113a 0x145c294873f0a9e 0x4b445084730a86 0x289429d853f103a))) (q (q (w 0x1a0c34488a7113e 0x223c294889b1146 0x22941dd84710b2a 0xe72096c3bb0cb2) (w 0x11c613483bb82ce 0x150e29180f3094d 0x129c2cac0f50fa1 0x171413085ea8e7f)) (q (w 0x9841ce47538b9a 0x1dae21685228eaf 0x3cc3ccc43b0a45 0x1f4657c84a7001e) (w 0x5440a980e30211 0x1f760498a8681c7 0x14e629e853907cd 0x17142e684591709)))) (q (q (q (w 0x2ec43a78a2e8a7b 0x22842d189d09133 0x13724ebc46908e6 0xf9a4f9c493022e) (w 0x4b2281c5070a06 0x13ac2a54a4b8ca2 0x14341f34a558a56 0x2db2534c50f0a1b)) (q (w 0x225a54ec48d1732 0x114c4b14ab98ca6 0x150c28f4963898e 0x2b660b285208a87) (w 0x1aa257fc4351675 0x190c3534b5d8bbe 0x1ffc4d0888c96df 0x2cd41c083711122))) (q (q (w 0x224633a86a686e3 0x28245a98b1509b9 0x26943af87590dd6 0x1a043208543085a) (w 0x1954446811f1122 0x2f0c450847306e2 0x225c525889d07de 0x227c5ae8b6f12fe)) (q (w 0x2246453888f025a 0xe641ce80f10615 0x4b43298890962b 0x228c341868b0d12) (w 0x168c2f788a09123 0x29fc4bf4b358b12 0x47c340837116a6 0x171444686a10bbe))))) (q (q (q (q (w 0x2ec42218b350caa 0x24c04c86b90eaa 0x118423289f3085a 0x227442d889307de) (w 0x28fc3c186eb1496 0x1df45338779141e 0x14fc40e81a90a9e 0x227c44d8a2513ae)) (q (w 0x224455c8529025a 0x223c41e8a4b154a 0x1a0c45386890d16 0x2ca21b8c12d1146) (w 0x143240ec1af0222 0x20743ff850f15fe 0xfbc5e188a108e6 0x225c525889d154a))) (q (q (w 0x194c274812d1136 0x194444e450d825a 0x1ffc44b881d07de 0x28944eb850f0a0e) (w 0x227c1b884e90a1a 0x20f43418689114e 0xdc6451812d1136 0x17bc286c42d1671)) (q (w 0x216e23486008fff 0x662447c6570ab5 0x114c1f34891821e 0x22762948b9a9137) (w 0xdc244fc5e30d49 0x1aca096c12d0c9e 0x22860fe83718e7a 0xf9a453c4f1170d)))) (q (q (q (w 0xe6a4bfca25173e 0x1dfc2f949d781da 0x292e29c852293e7 0x175c30e8b070a21) (w 0x2cd62af86aa9573 0x153207fc0ff01ed 0xb0c35d49919322 0x183419c4b398582)) (q (w 0x2d4e08f819c8c1b 0x14825c0c1cb0791 0xb6449c4b8581e2 0x17ea5c3c3c90796) (w 0x36c3564b9988a2 0x2c1c1f34b9f8d66 0x2c8a30ec5d70c3a 0x18f43534b078b3e))) (q (q (w 0x2f063a387b29647 0x2f1e2f7877f0aa1 0x2b625e4c4ef0aa1 0x266c2a84ad9894a) (w 0x2f3e2f086a89337 0x19ba5eac3e10bcd 0x1dfc2fa4bd98642 0x2f7e2408b0917bb)) (q (w 0x2c72096c12d1129 0x18fc3534be3821e 0xf9c22c85fa97cf 0x2fae07a84a697d3) (w 0x1784351867d0bf5 0x2fb614686a48cfb 0x2c225f7c2af078d 0x15424f9c48113e6)))))) (q (q (q (q (q (w 0x14242534bf197ba 0x7f2083c3e7020e 0xe725f9c6070b6a 0x12dc18d4bf584c6) (w 0x5fc116827b0892 0x6d441f427b8302 0x11261b188be8637 0x22a25fbc2650741)) (q (w 0x26c4574bf98d0e 0x13fc1b18bcc97f7 0x2ff63838296979b 0x2ffe0ae815f0d71) (w 0x30061af83ad0779 0x300e15882b70d65 0x301615882b703d1 0x22d4009801110c1))) (q (q (w 0x30260b5839c980f 0xaaa603c00d180d 0x9941ce4c0b8142 0x148c079851e981b) (w 0x29260888a48981f 0x30462ad862b0cc5 0x118a609c3010731 0xf7428a4c159482)) (q (w 0x2f0418e45138a26 0x5ac5c18520863b 0x22d460345158a7e 0x301e0d7883e9783) (w 0x305e16f837b0799 0xf2a60cc3750791 0xc1c1cd4c1b85b2 0x307e0b1818c983b)))) (q (q (q (w 0x220e15e858b1105 0x15e22c2c5850441 0x1aa24d1c6731346 0x25f44cc4c21851a) (w 0x309623988ae9847 0xe62613c2150549 0x2f02614c39d01e2 0x192a615c37506f6)) (q (w 0x18e2616c6190986 0x1c5c3d982fb0d0e 0x110c2f747b3862e 0x1e543ae846d08c2) (w 0x2062221c9670f4a 0x289429041bd837a 0x30be194830a88db 0x15da618c5cf0be5))) (q (q (w 0xb2c52e478f8f1e 0x286c14b4c3383e2 0x1c463888298986b 0x782500ca010781) (w 0x130444d4c3781da 0x2a1a44dc5270a46 0x7741564c3984ea 0xd4c5004c3b83be)) (q (w 0x30f629f88289403 0x82e1058203150d 0x1aca61fc2bf0fc1 0xaf45a84c418dfe) (w 0x1c1e383829496a3 0xcda621c2db078d 0x148a622c73113f6 0x311e5be84a70982))))) (q (q (q (q (w 0xf1c352828d0bcd 0x312e26084a69893 0x31361f3849d08d9 0xf7429b8b6908d9) (w 0x31462d185fa989f 0x314e2e384510b99 0x3156047809b0fb1 0x3154423808b0fcd)) (q (w 0x315e1f7846498ab 0x2f1a62cc4770be9 0x30542a84bc788e6 0x136262dc473182b) (w 0x6cc3f14c5d823e 0x26c4244c5f9086 0x318e0d7884898c3 0x231c423815b104d))) (q (q (w 0x214c0ad883098cb 0x14cc2a64c6791a6 0x31ae2ed85c698d3 0x68406681b518bd) (w 0x31be08f8b1c98db 0x2372638c47308c5 0x26c4214c73857a 0x183c2ba4c7591ba)) (q (w 0xfbc507896709ae 0x31de35b87028c1f 0x31e63f982d311d5 0x24c4008800d0f09) (w 0x31f629486a898f7 0xb1c0064c7f8b9e 0xb1c63d4c81859a 0xb1c3e44c83859a)))) (q (q (q (w 0x344324c85859a 0xa92643c8cd0022 0x4400681df03ba 0x322e42680109913) (w 0x1dda646c84d0019 0x2e2a645cc8d1916 0x2e2e15482a500e2 0x2e2a643c013190d)) (q (w 0x4c6444c8d9852 0x323e646839c9913 0x4c6454c9184b6 0x13343254c8b909a) (w 0x32563548c938d4a 0x34008801310d1 0x11542f44c9791c6 0x19c264cc5fd0c02))) (q (q (w 0x13bc46f49919322 0x23941f788de9937 0x90411d82a4993b 0x177c6498b5c993f) (w 0x328652085509927 0x1a9a38fc71f0c95 0x30ca651c55f0a32 0x177c2e34c338bc6)) (q (w 0xe62653c25d194b 0x1c7c3244ca9864a 0x11d4240890a8c93 0x32ae51f84628e3f) (w 0x10ea656c5d70bf9 0x32657c527089e 0xe6a658c37706fa 0x32d653f8cb38616))))))))) (q (q (q (q (q (q (q (q (w 0xe72574cae91219 0x18ec3524cb780e6 0x32ee1f788ae9973 0x21265ec3ef116d) (w 0x115e06180cb08ae 0x99465fc4590bcd 0x32a4660c6a70d4a 0x9942e64cc3865a)) (q (w 0x304632b8c10998b 0xe6a3e9c4f10fa5 0x5b42938cc781ea 0x18ac132888e9993) (w 0x3ce60e80f31852 0x223e3528cbf0d4d 0x330c1e44c1d865a 0x330e28c862a997f))) (q (q (w 0xa8a605c2131815 0x332e16782130142 0x333601980390555 0x333e16882cb1915) (w 0x334621c81690a45 0x334e209801d0085 0x122624483db0915 0x9c2245c4730a9d)) (q (w 0x7c464f82ab00e6 0x17c266ac2410476 0x336615e8cd78b16 0x336e16e82e31915) (w 0x118266ec04f0295 0x17ca66fc4d7143e 0x14fc0e74ae195c2 0x338e32186a499c3)))) (q (q (q (w 0x2152672c7cd14fd 0x21443278ce78d12 0x33ae67185d719d3 0x180435082410d01) (w 0x2142676c5a50bf6 0x33c64e88cef8d12 0x33ce2d2884d12c6 0x153c3c18c551439)) (q (w 0x20f442181c50412 0x336c66782e10fb2 0x20f6234883f055e 0x33b441e8cad19dd) (w 0x194442a884f19e6 0x169429486550c9e 0x16946568ce8907b 0x333e1be83c6943b))) (q (q (w 0x1aa2674ccf110a9 0x169450e8ce90bf2 0x33ac645864f107a 0x20f634588548bf3) (w 0x1a9250eca250d4d 0x12141f34ce98bae 0x33b6157897499d7 0x16c2677c16b0a41)) (q (w 0x279c14c4cf1884a 0x20ee27a883a99e7 0x33d6420868710b1 0x33de45f84f51001) (w 0x205267cc4210b61 0x202267dc4ef09e2 0x13fc3fd4cfd89fe 0xb341b483cc99ff))))) (q (q (q (q (w 0x33ec67e891e9a03 0x201c27889009a07 0x341e33089d89a0b 0x204a684c4f1101d) (w 0x1cc1524d0b89e2 0x198464d88ec9a1b 0x13bc4244c9b8caa 0x343e32a866110ae)) (q (w 0x20a686cd0d0555 0x64c354806b08ba 0xb6c645406b831a 0x195c42a4d1185c2) (w 0x91411f82aa9a27 0x22460d18890847f 0x17ca68ac5290a41 0x1de43d2854b0d32))) (q (q (w 0x1a642a54d17947e 0x96438287549a33 0xa5c34380670866 0x174c68c87831436) (w 0x9622e8c5f30ba2 0x1d543a1870503ce 0x19c29784330ea2 0xa5c3438a550a96)) (q (w 0x1ebc3d68a1b13ba 0x11941e883eb0ba2 0x79e2398d1708c6 0x1f622e8c37f0791) (w 0x2cba2e9c1b5038a 0x14a4570470584ca 0x345e29c819294ab 0x2f0268ccc251175)))) (q (q (q (w 0x54a68dc2d905be 0x14fc40f4d1d8202 0x348623985509a3f 0x20fa691c64507cd) (w 0x6fc4f74d258366 0xde468e49ef874e 0x15a45614d2794d2 0x2b162b48ac49587)) (q (w 0x15822aec5690ab9 0xdac6154561851a 0x174e2e98c5e9857 0x305a62fc1c91831) (w 0xf42c24d29839a 0x33f62778cfc8b0b 0x1742115c22b19a5 0x18f45ab45d18392))) (q (q (w 0x1f2600987c896af 0x30ca3d9c60b0f65 0x7dc6494c3383f2 0x2eb63298bac9927) (w 0x313a40ec4f11039 0x7dc65f4c4f87ca 0x334e0fd8d26997f 0x82a591c5371645)) (q (w 0x158c2c8420b83aa 0x4cc00581348b23 0x3ce18380f28267 0x179a09ac1c31799) (w 0x7340994bcd8512 0x11d404784648267 0x29ac1e34d2787de 0x2f8630d8be09a57)))))) (q (q (q (q (q (w 0x321a696c1a9106d 0x2c0b84c87919a 0x11d43fb4d2f8012 0x11d44134d319222) (w 0xa241384d338fae 0x34de2e0807b1a6b 0x34d61528d0d1a69 0x322469cc365078d)) (q (w 0x17a61ed85e89a77 0xaaa69ec3ef0af1 0x35060438d3f83fe 0x350e2b5856d0bf9) (w 0x351648883ef1285 0x211a2d7c5e90b5d 0x11cc42345e987de 0x250c2c589569a8f))) (q (q (w 0x171403d826a9a93 0x2f2c2cc4d4b8b8e 0x171c62985ea8b33 0x24fc2c589529797) (w 0x440098c3a9a9b 0x353e16382cd1902 0x3400880130f45 0x299c6184d51926a)) (q (w 0x2e662268b989863 0x323a6a9c51b0b89 0x14fc3534d5584ca 0x35660c281ce9aaf) (w 0xe6222ec45d0109 0xfbc463433f867e 0x3576075839a9ab7 0x298c6afc7cd0735)))) (q (q (q (w 0xb8456e4d6183ee 0x35962f186a89ac7 0x359e2f18649113d 0x2ba19fc33f0545) (w 0x4c0f1479f8f3e 0x35a62b4800d0022 0x1f226b5c24d0731 0x4c0ee4d6d85fa)) (q (w 0x1fcc23b890c9adf 0x298c14e83c69ae3 0x35ce04688ae853b 0x3022377c6ef0e59) (w 0x1624340472d84ca 0xdf416683c69aeb 0x35e62c5866e9aef 0x35ee0ac81570d71))) (q (q (w 0xe826bec16b0a45 0x10e45be4d7f82de 0x360e16b82a89b03 0x35b26c2c0a10559) (w 0x1d226c3c2d905be 0x7dc60e4d899672 0x9844dd8c92983b 0x32545ea864a9b17)) (q (w 0x12044ca4bd5911e 0x2ac655889b29b1b 0x363e5ea828d1929 0x36465e5828d0b8d) (w 0x32626c9c2bf0fb1 0x123468a45af8b5e 0x196c34188549a2b 0x309a6cbc8591b2b))))) (q (q (q (q (w 0xfbc06c4d99859a 0x13d408986ae81b3 0xbdc19c4d9b86b6 0x32a464f8d6885ef) (w 0x4400987fc993f 0x1ff6405800d1016 0x4c008800d0f55 0x96c614480b9252)) (q (w 0x4c00681de9b3b 0x44006886e9b3f 0x22ba6d0c9050026 0xa626d1c9070412) (w 0x3384353496d92da 0x17842fb868114d2 0xb941e486a50ada 0x1a244054da5878e))) (q (q (w 0x3463d81df156e 0x190c6b480130022 0x2d7c6d2856f0c76 0x121a5afc3c705b6) (w 0x15b46a185fb05ca 0xf7e1ef83e30ad6 0xf9a1f1cb8d0b35 0x1a3464344878906)) (q (w 0x3440581df0732 0x178c00887c90026 0xdf41bb856d0bae 0x2d7c33c86a516be) (w 0x2e3607a8cae96bf 0x3696345868911a1 0x369e08f810f1011 0xaa23c9c2090f25)))) (q (q (q (w 0x36a6004803504e2 0x369c40081111161 0x36ae00880149b4f 0x1e026d6c9e90eb1) (w 0x24940088013001a 0x31ee0098c7a924b 0x118a6d7c20914b5 0x25026d8c29713ce)) (q (w 0x22a26d9c8bf0412 0x196432d88c9023e 0x122c04d899c9b6b 0x26264c488909b6f) (w 0xfbc6dcc09b08cd 0x36f608f833a9b77 0xa6414a805f1871 0x37060ad88909b7f))) (q (q (w 0x19bc6e1c6070aed 0x32961308ca49b8b 0xa526e3c3ef10d5 0xaf41df4dc9849a) (w 0xd4c0d683bc9b97 0x35417a833c9b9b 0x49c09581de9b9f 0x374e04d8a5a9ba3)) (q (w 0x375615d808b14a5 0x20a238cc7190f69 0x23a26ebc9211aae 0xba24adcaeb12b6) (w 0xb4c1e542e98482 0xd4c5668b5095d7 0x175c17285fe959b 0x376e10982aa9bb3))))))) (q (q (q (q (q (q (w 0x24026eec08b1091 0x6d44244ddf88e6 0x18dc4504de191be 0x378e29587469143) (w 0x21da6f2c36316e1 0x2ce43da4877875a 0x379e0b789d88f6b 0x9626f4c4751201)) (q (w 0x14ac3a44deb80be 0x37ac14c452b8a5e 0x13ec5a64deb852a 0x378e2978de2969b) (w 0x35f26f6c48b1201 0xbfc1cd4def8a52 0xd641a786ba9be3 0x318663089009be7))) (q (q (w 0x58c4ec4df58532 0x37e604d89009bef 0x245a6fdc1630735 0x8246fa4dfd8b16) (w 0x175622585d49beb 0x29626ffc2670551 0x6cc4244a59813e 0x380e39283369c03)) (q (w 0x381616882cb10e5 0x288a703c6370cdd 0x1a1c4644e098c9e 0x2aae2aa8aaa9c17) (w 0x21ca706c1ff0679 0x7241e54e0f86f6 0x384e04382aa9c23 0x317c16682c710e5)))) (q (q (q (w 0x20a44048e159c22 0x20a270bc1a9035e 0x6ac0d2880918be 0xb4c16387e910e6) (w 0x340c6c64e19859a 0x387608d86ac9c37 0x355a70fc3251475 0x167c6564e218c7e)) (q (w 0x1aa45da85409c47 0x38844394e258bc6 0x153a710c2cb05a2 0x299c4ee85f318fe) (w 0xf0263fc7370e72 0x389e2408c7f1c12 0x175c714c68d1231 0x2402716c6a91c57))) (q (q (w 0x38b44644e2f90ba 0x248429f8e0b1242 0xb147134e319c16 0x71c3f48e311236) (w 0x389e705892111be 0x2482718c58b14f9 0x17ca710ce0b1c42 0x1fa45338e338902)) (q (w 0x21cc1e082cf0e6e 0x18fc2e7828d1446 0xabc35386a90c76 0x246c29f8e3591be) (w 0x388670589211c42 0x299c6ef8e310bdd 0x247c51183bd0e6e 0x4da718c8df0c0a))))) (q (q (q (q (w 0x5440a98e3781fa 0x335453280531b52 0x175c1f388731a6a 0x1aa431e863f0bc2) (w 0x382c4908e250d4e 0x382c490853f122a 0x36a63028a7c9a6b 0x1efc5338ddf0bdd)) (q (w 0x173c6d4858b0cde 0x18b431d891f1c4b 0x2484353891b0d52 0x1a9c31d8a231c16) (w 0x362271cce0b1242 0x14fc71c4d8988f2 0x24847138e211a6a 0x12dc50a4d359c16))) (q (q (w 0x45408d805908fa 0x66c63f847913ee 0x21c448988f3166e 0x5fc0c087310dc2) (w 0xefc39986df02b6 0x1a9202cc529074e 0xb44439863f1c56 0x16471a417f8596)) (q (w 0x22c4157817f1236 0x20a446f8e0b1242 0x16646488491a6a 0x38c20bfcbb51449) (w 0x5fa0c0c5cf0c9e 0x38b434689190bae 0x288c71244b7922a 0x1aa4316863b123e)))) (q (q (q (w 0x6043524e218d4e 0x60646f8829074e 0xef439c89dd1bd9 0x14a40c0863b1446) (w 0x237c41483a71c42 0x34d402c84b71236 0x16670589211192 0x14fc7168e211235)) (q (w 0x60670589211192 0x224437087311b99 0x60441483a702b6 0x22c446480591012) (w 0x21ca02cc84911be 0x1a2c48e418197ce 0xe042d28680896f 0x373625b88c89a6b))) (q (q (w 0x193c25b405980b2 0x21240da80589c43 0x18ec353405991be 0x2c2438d82f69c4b) (w 0x369c681891d06b6 0x22c470a81811012 0x246c16382cd123e 0x386416987e905aa)) (q (w 0x10b456f89008303 0x1a9c31f86450a86 0x604414815b1236 0x386416382cd10e6) (w 0x60616a82d30fd2 0x14fc414815b1c5d 0x14a42a787830dd6 0xb4c3f484810302)))))) (q (q (q (q (q (w 0x212470c82d51236 0x16470589211192 0x386619686a68303 0x389e1238cad19a9) (w 0x389c48d87a91c35 0x29ac3f48e1910e6 0xf2c1e381cb0692 0x247c70589211c2a)) (q (w 0xf1a3d4c0591c2e 0x2e45574a6b9c32 0x177c714444d889a 0x340c4c44e1990e6) (w 0x18b470c837b1012 0x247c45886a70d52 0x1ea4414815b14d6 0xd244648e0b1242))) (q (q (w 0x21240c08059078e 0x1bac6e08c3c8f53 0x2024681854d0f06 0x5fa4c4c5291162) (w 0x37f20bfc9150bc6 0x18b4324866f0cae 0x153c3bd86a512fa 0x5fc48d8e190902)) (q (w 0xdec0e688730fd2 0xf1c1a4898906ea 0x24844648e170796 0x14a40c080591c16) (w 0x166424891f0f52 0x232402c868b1521 0x2324343892080b3 0x15ec203859a82ff)))) (q (q (q (w 0x11641f341818aee 0x29f22cdc5ff14ca 0x8c42bb47a98412 0x1ab43c686b303fa) (w 0xa6c04880970d72 0x38724c4c209052a 0x7f42bb4a6b822a 0x6060fe8180987b)) (q (w 0xa526e0c3770791 0xbd41c789890562 0x27ec4b389c705e2 0x1a343458731131a) (w 0x212410481b5077a 0x244c479891f1446 0x388445888df10e2 0x262602c88971192))) (q (q (w 0x2624464868b14f9 0x37f604a89009313 0x82466c8afd138d 0x173c2eb891b14fa) (w 0xe2448c853f0d52 0x22c448f868d0d16 0x20a40bf8059112e 0x237c4648989074e)) (q (w 0x375c31d891c95fb 0x26241d38afd0d16 0x5fc34888c911be 0x2bf60cb88489313) (w 0x246a6ebca6b1091 0x2d5c2434e0b8be2 0x1fa42eb85ff176a 0x245415a82b31236))))) (q (q (q (q (w 0x175c52e42b3855e 0x2a1411282b91236 0x8415782b31bfa 0x244c479829b052a) (w 0x8242b88871122a 0x246c1708cac890f 0x21fa70bc5890b16 0x15dc2bc81fd0052)) (q (w 0x21cc2eb8ba690ff 0x385e2c58e171236 0x13dc3a587b10c71 0x15dc337867303fa) (w 0x246c16d8cac8f63 0x385e2c4858b1c2e 0x38664be8af10f61 0x121e10484870675))) (q (q (w 0x27ec4d487b90f61 0x386438584870e42 0x247448c891f0d22 0x2122178c2f10412) (w 0x37f41598a85012e 0x244c479829b052a 0x121e48f835910e2 0x21221f9c3f31201)) (q (w 0xfcc35b8dfd033e 0x15dc2bc81fd0f16 0x1c2c3878af1145a 0x82443888f3090e) (w 0xbc419a839105ea 0x246448e8e17071e 0x5fc4c4868d0d16 0x247c4648059112e)))) (q (q (q (w 0x2ffc42442f19162 0x23cc1ca829b004a 0x45442442f590e2 0x21c4479887f090f) (w 0x16444b88b10412 0xfcc07086b6950b 0xbd412a8393150a 0x1e2c3c68765092a)) (q (w 0x1ec40fe84f70646 0x15dc2bc866f0ce6 0x1c344d487290f72 0xcdc390871d13f6) (w 0x824348887111e6 0x385c02c88971162 0x1a3448c868b123a 0x5fc4c4891f1192))) (q (q (w 0x2bf41ca40e185e2 0x1e5c39286c3067a 0x37cc3c681fd0aee 0x244c14d82950566) (w 0x82448e891910e2 0x57c36981228567 0xa40fe887f0f16 0xcf42bb85791b9e)) (q (w 0x1ca44f48af1072a 0x23cc15987090e16 0xa61ad820910e2 0x1e5c3928dd70679) (w 0x1acc3c681fd0aee 0xa412a824f1be6 0xbc4070834f06b2 0x244c47982091c2e)))))))) (q (q (q (q (q (q (q (w 0x16444b88b110e2 0x246448f898902fe 0x2324345891d0d1a 0x3866fc88968053) (w 0x2324345802914f9 0x25c04886b68053 0x232471080288247 0x9e412782948053)) (q (w 0x16cc70b8c3c849f 0x38b470542558c0a 0x20a44c6853f0f4a 0x9e414083a9049e) (w 0x1ee45ec87b0849f 0xcdc39089fb1352 0x121c01086b68567 0x1c9414d833d1bfa))) (q (q (w 0x1e3412a87971436 0xd3c1ac8df303d2 0x82470b824f0566 0x22c4438891311e6) (w 0x29f448e89190d22 0x26240bf8059112e 0x1a34014838b0712 0x247a014c8c90d16)) (q (w 0x1a2c48e80290c9e 0x175c2ff40299192 0x5fe6d3884880b3 0x1aca127c4c70b35) (w 0x26fc14b425594d6 0x1bc43b985008567 0xbd62418cea85e3 0xc8e17182dd10e5)))) (q (q (q (w 0x389a1d4cccd13b1 0xcb435243f385a2 0x125629f86a8890f 0x84468682710549) (w 0x23243458a9484e3 0x2f6a280c0290666 0xabc42d459b976a 0x1bc62ec897e8da7)) (q (w 0x1c2648c868d1191 0x18e238ec48515c5 0x12d63378673096a 0x1802394cddd0fd1) (w 0x21ca3b9c59d090a 0x1f1c66b478b8c7e 0xd5440f47b18b16 0x206e40d82fa8f8f))) (q (q (w 0x243a42dc25b1931 0xaec559487f88ea 0x26764ce85509313 0xeea542c08d121d) (w 0x13bc43f4ab384c6 0x58243fc54d0a9e 0x36c36ec0070dba 0x26fe4df829a95fb)) (q (w 0xa241ce4bd9833a 0x30f604d891097ff 0x32661578469018d 0x33ae1e783d309b9) (w 0x7fc14982ab0259 0x206a149c2af010e 0x2d4a40dc1d901b6 0x2cfc5b64d0d8566))))) (q (q (q (q (w 0x17457e4dcf823e 0xed637783b495fb 0x251a377c04f018d 0x53a6ebc6850d06) (w 0xfbc5514dfd89d2 0x385e5078c5c9c17 0x26ca6c2c2651b09 0x11bc5944e1983fe)) (q (w 0x383270dc3eb09da 0x1fd2706c6e513d2 0x21fe43f854d09de 0x34ce41a8d331791) (w 0x14cc4ab8d311791 0x1fc243fc87f1a66 0x34ce38f87e708e6 0x153424084ef129d))) (q (q (w 0x1c6c19c4e1d8a9e 0x389e34288c09c43 0x38a612d82c90551 0x20fa715c08107cd) (w 0x11244004bfb97f6 0x2bb440244499536 0x44c3fd4a9b9536 0x31aa576c4d31b4e)) (q (w 0x26c0ce4c6b84c2 0x367a717c1111c5b 0x12b429a4d9f8022 0x1341c0814e9c63) (w 0xb7417187c89c6b 0x2424344890c9c73 0xe6271ec4731c77 0x24c463d4d5f9abe)))) (q (q (q (w 0x1fd41aa87de98f7 0x1ec2e0826e9c7f 0x1aa42af8bff0a4a 0x14fc0b586a70736) (w 0x21ec3734bff9812 0x1ec2e08af690f7 0x3906344894c95ef 0x24a2721c2bd16cd)) (q (w 0x1dfc2454e458d12 0x1dfc5a24e479c86 0xaf463a4e498916 0x39426881089c97) (w 0x11cc5ee848a9c9b 0x13462688a5697bb 0x393e24589df1379 0x10ca728c6831239))) (q (q (w 0x31c4245844b0b6e 0x14b43a44e539c86 0x25ac4e34e558a62 0x33cc62b496b8536) (w 0x28fc6934cf38412 0x31de63b82589caf 0x159e2b385630cd9 0x8ce35682330d65)) (q (w 0x2c524ffc9ff1b79 0x27fc1e04e5984c2 0x1a544fe4e5b836a 0x97c1ce4e5d8d36) (w 0x37de0b38df69cbf 0xe6a730c07f031d 0x5b44374e639ada 0x18c36e4e6582de)))))) (q (q (q (q (q (w 0x340098daa9ccf 0x39a619487c89b57 0x39ae3fb86830fe5 0x2544736c68711a5) (w 0x39c6345890c9cdf 0x241a739c1010319 0xc0c6fd4e758cae 0x2a0e541833c9bf7)) (q (w 0x36273bc04d0291 0x34f273cca3f141e 0x1a144a24d3d8412 0x13bc3394e7b92a2) (w 0x133c0a54e7d86aa 0xc041cd4e7f898e 0x3a0e4b1818a9d03 0x243a3e3c7c71069))) (q (q (w 0x1e22742c8af06aa 0x3a1e008800d0026 0x4400680130f0d 0x3a2e0df88269d13) (w 0xcf2746cc750535 0x2852747c39905de 0x9a45854e91891e 0x3a560d488229d27)) (q (w 0x230a74bc68b1185 0x59c4344e998d0e 0x3a761428d9e9d37 0x213a74fc1a91041) (w 0x202a750c84718ae 0x251a751cc870d1a 0x3a966d288d50d1a 0x2474753c6891231)))) (q (q (q (w 0x3aae344894a9d53 0x252c4a28b5f1291 0x231c34689089d5b 0x235c34689489d5f) (w 0x214434688409d63 0x6a40d987d69d67 0x3ade0fb888e9d6b 0x28fc0cd8ea11091)) (q (w 0x3a863c187790dd6 0x23426c9cd9310a5 0x1a1446c4eb98d0e 0x34b442c4ebb8d1a) (w 0x22a434688b89d7b 0x214434288589d7f 0x7cc0fb82ea9d83 0x3b160e687749d87))) (q (q (w 0x6f675a81bd0fb1 0x3b1e463809b1081 0x234a764c09b10b1 0x6a459b4c3f987e) (w 0x3b362168ade9d97 0x3b3e64386871115 0x3b46345868712a9 0x3b4446c868311a9)) (q (w 0x35408d8c769da7 0x173c4dc4c7780ce 0x10e40f549b9849a 0x215c2778bde9dab) (w 0x364c42987d91092 0x7dc31f888e9daf 0x6d40d788049db3 0x6d40e187fa9db7))))) (q (q (q (q (w 0x1f5416c87fc9dbb 0x1fe276fc1b3035e 0x2062770c1af0352 0x3b8e77087fb0372) (w 0xf241e382e5039d 0x3a264968e889dcb 0x38bc773c4731661 0xc742c58e749dd3)) (q (w 0x1de44868b0f0a5a 0x11f423c868b12fa 0x3b2c5a186e50dc2 0x23c4413890f18ca) (w 0x44477488c71206 0x11cc0ad8b329ceb 0x204440388030136 0x1a2c4a64eeb8ff2))) (q (q (w 0x3bac73a8eed91a6 0x3bae1f7893c9ceb 0x3bbe04d8ee91492 0x26c2398ea10aa1) (w 0x201c27f890e9de3 0x3bd667388509de7 0xe6277bc4ff11ad 0x28cc6b68ef99b3e)) (q (w 0x3bf63f58daa9df7 0x3bfe40b84ff12ad 0x216277bcef71005 0x200a780c8171c5e) (w 0x3c0434388411c5e 0x2442780c7830dd6 0x125a781c8270a66 0x72c1e640038006)))) (q (q (q (w 0x6cc0e087fa9e0b 0x1f640d787d48383 0x1a0c63d4f078382 0x3c2e1b28c869e13) (w 0x3c3616c82db1a65 0x1f82787c687118d 0x1a1c4104f118d0e 0x72c3ba8e6c9e27)) (q (w 0x11d42398f111e26 0x1dd62a885331e1e 0x3c4478681cb0795 0x3c3c23a8f131d9e) (w 0x14cc2a8877506ca 0x4e47808f0e8eeb 0xf123bac7751cdb 0x3c360e58f0185b2))) (q (q (w 0x322a75ccebb1d71 0x1f641e483651836 0x1dd40d081c1035e 0x39b42a641c18272) (w 0x1a1c42041c18382 0x35120e0c1c1035e 0x244404d8a490cbe 0x70442c8775835e)) (q (w 0x39b60e58bae8383 0x267662a8d331339 0x6bc4868ee91299 0x13c40e04f0f89e2) (w 0x251434688d28383 0x3c4e1f78a489e23 0x3bbe27881af1ddd 0x352a6b3c1f71acd))))))) (q (q (q (q (q (q (w 0x359c5528d4b8bae 0x27d47854f158cbe 0x72c345853f1702 0x3c544ce8f0f1cea) (w 0x6bc09c82911d4a 0x196c32a811109e2 0x3c4a0e0c1c10d22 0x243449f8e758136)) (q (w 0x6bc3ba865f0d06 0x3aac4aa477589e2 0x196c3ba4eab9bae 0x5ac1b28ee48eeb) (w 0x35b41cc839b1b3e 0x3c2e5198b5f1ace 0x2c8437286091845 0x35b41cd81551636))) (q (q (w 0x19545198c93121e 0x197c77789071216 0x196c78784f1035e 0x38ec77489449ddf) (w 0x6bc78786891dde 0x1dd432d8f0b09e2 0x3b920e0c1390382 0x35845e183c9030a)) (q (w 0xe641cd8d9f06ca 0x28cc5af8d671ada 0x149c314853c8eeb 0x3ae44a546298a46) (w 0x1a3449d4eb99d76 0x313c5f54ebb919e 0x5ac29f8cef0736 0xb7c170899c97d7)))) (q (q (q (w 0x4440e08369078e 0x73a0e0c1af09e2 0x1694125499d85be 0x3ba60e58c1a9dcb) (w 0x1fca777cf091115 0x32ba784c90d08ea 0x26c62d4f0b81e2 0x198432a891e9e1f)) (q (w 0x358278bc4ff1e27 0x1a0c4904d6185fa 0x198478dca951e33 0x32aa78ec1c10666) (w 0x1732655c77908ea 0x346b74f1f84d2 0x358c3ba4d6f8022 0x1dd46a58ea48eeb))) (q (q (w 0xa4432d8ac51ace 0x3c7678e8b5f0272 0x6325f6cbed111d 0x14345e34f218396) (w 0x2404754858b1e1e 0x198478989171236 0x6bc78b865f154a 0x70632d8f1d0382)) (q (w 0x20f26a3cd4710a5 0x70478bc8410cb6 0x365e0e08d969e3b 0x11cc2a8860f0ef1) (w 0x198442488470c1f 0x215432a88570b16 0x1dd442983c90342 0x4e478e8d970cb6))))) (q (q (q (q (w 0x70432f884f0522 0x339a3bac1c11a1e 0x322c6c588510cb6 0x1dd41b2836d06d2) (w 0x7060e08f1d1b2e 0x3ad43f58c5f1b55 0xa3417547758366 0x339e193814e8fd7)) (q (w 0x343e4018687102d 0x3b4a6cbcc55052d 0x1a2c4094dab8cb6 0x70475ac8030cb6) (w 0x7045d28eb49e3b 0x3ad604d8806974b 0xf22791c1cd0791 0x11cc62b4f258342))) (q (q (w 0x24fc486809b1e4f 0x3b1c7934f29929a 0x1a2c46988cf118e 0x1a2c4a94f299e52) (w 0x196c32a8f2b91ae 0x56c2778ef09e5b 0x2534419891d121a 0x32847944ef18d16)) (q (w 0x231c464847309de 0x3c543308ef111a6 0x19945d28dab0522 0x3a9432d865f1e5a) (w 0x3c741b58f250cb6 0x20f641e8840974b 0x254a5d2cba51e2d 0x19546d5c9570d06)))) (q (q (q (w 0x1a0c4094ef18cb6 0x70440b865b1e2b 0x2f5c6258d809e3b 0x1a0c4454f299d56) (w 0x27264e482969e5b 0x5544e4808b1cd5 0x34e41cd824d055e 0x196c77782fd14c6)) (q (w 0xdac7628ba51886 0x20ac7434e6b9e3a 0x3cbe17583c69d0f 0x3cc61e382611b21) (w 0x3aac7988f231e5d 0xdac5d282911cd6 0x197c32d8aa51e3a 0x28fc693890c9cd7))) (q (q (w 0x1fcc299854d0ef2 0x349e3418833127e 0x21fc4888e570ef1 0x13bc69389430fee) (w 0x3bc41998f1b0cca 0x197c32d836b1656 0x3c747358d290cc2 0x10d429e85429a4f)) (q (w 0x3c94693453d87c2 0x1b72693cf1d06d6 0x354a72bc06301aa 0x3584735cbc30bae) (w 0x35b41cc839b1b3e 0x32526b0ca331886 0x358476187eb0caa 0xa4432d865f154a)))))) (q (q (q (q (q (w 0x3bc65d28d27078e 0x3c6e3fa8e33129d 0xe740aa8c550335 0x1bac14b824d1e3b) (w 0x3c6c04587af1436 0x6841e382af0fea 0x13bc48d4f1b8792 0x3cc62a885f31e5f)) (q (w 0x1b846998a670ef2 0xf1c1578f1d0dce 0x3cc278ec3c90342 0x1c3c4c689dd0f4a) (w 0x9346998c55052e 0x32542e78f1b1e3a 0xb8432d86610caa 0xf1c1578ef103e6))) (q (q (w 0x2e9469383c90342 0x55475a89c89de3 0x361c1cc839b049a 0xabc0d08ef1039a) (w 0x28cc0e083c70792 0x204a6c3cd27174a 0x203c32d8ef18d12 0xd943fe836d1b16)) (q (w 0xdac6938ba506d2 0x36541b6c1c11b0e 0x3c8a3fec36d10b2 0x2a946b04d2786d6) (w 0x35861e3865f05c2 0x215c2c586611dad 0x214c32f884f0caa 0x1ff459581bd1ac2)))) (q (q (q (w 0x1fec1b5865b1a4e 0xa440e08ba506da 0xdb668489188383 0x1ff640184f11191) (w 0x2e963fa808f121d 0x393222ec28f08b9 0xa444ad4d09865e 0x2bb61998aec92b7)) (q (w 0x3572693cb5f1acd 0x3b7c76d4d5d81da 0x361e0078f289ac3 0x166252ecd4314b9) (w 0x15942ea45998ac6 0x362e0d88dd48bab 0xc726cac51b0739 0x361c769431d8ace))) (q (q (w 0xa761b2829c9b0f 0x14f2127cd43049d 0x1a0c4f8453d8bb2 0x11d42314dd58f0a) (w 0x3b5e23a8c569c9b 0x1f2276fc075188d 0x298c2e383990ada 0x13041f087989e37)) (q (w 0x367a3ccccaf094e 0x1f2477c4f1d8512 0x3c8e32586a69df3 0x348a794c58b17bd) (w 0x7ec51286a7179e 0x3cc6142826e9a47 0x3b7a799c3650791 0x26b462b4edf801e))))) (q (q (q (q (w 0x17a44274f358bea 0x356e6ad88ce8bd3 0xe7279bcbeb039d 0xa5c0cd824d02aa) (w 0x3cee34587e09e73 0x1a2c4014f3d8fe6 0x200a7a0c8131e7f 0x315a7a1c80f0d1a)) (q (w 0xd041cc4f4593c6 0x21640d188368683 0x3d1e6b683988347 0x125a7a4cceb11e5) (w 0x13d440747658eca 0xb340964f4b9232 0x335c4c389989e9b 0x3d3e0e08f4c930f))) (q (q (w 0x2b727a8c211146d 0x4a41a34add9e9e 0x3d4e05081ce9e9f 0xe740b7816b03da) (w 0xcfe12d8d9d067e 0x23226cec2651e35 0x367476948c989de 0x3c6e55283c7058e)) (q (w 0x3c6c1e18d551da5 0x3aac0e0812d15ba 0x16bc52e4add8cbe 0xf241b28eee8b5f) (w 0x3bbe1e582c7059a 0x4b2611c4ef1845 0x2b760e08add1dde 0x4b4777c2d50795)))) (q (q (q (w 0x3d5627789209e37 0x254256ec65b15b9 0x1a0c4ab4f578d06 0x24f415f87ec9eb3) (w 0x3d76046890c9eb7 0x4b27afc08b10a5 0xb4c79b4f618382 0x542778f289e6f)) (q (w 0x27643c387810f46 0xabc0d08f370252 0x3ac531826305a6 0xe6c1e1829d068e) (w 0xb341638d6d1b1e 0xa7656e8a331ec2 0xdac1b4833f1df5 0x2b7414e83c71a72))) (q (q (w 0xb347a8429d9ec2 0x363a19fcc931b3a 0x198414e83cb1e66 0x2b747b08aa5067e) (w 0xb546198d3a853b 0x196c14e433f9ac6 0x2b745198f61067e 0x234c79488ce853b)) (q (w 0x35345ef433f91ae 0xcfe19f868b129a 0x3542138c2cd04e1 0x3a92531c87309de) (w 0x1a2c63d4d3b853a 0x1a2c4674c87990e 0xf1a6b1c93f1aa3 0x363e7b081cf05a6)))))))))) (q (q (q (q (q (w 0xf1c157833f1e79 0x6846c78b81067f 0x321a6c7c29d1a06 0xa746c7836506d2) (w 0xd9656e8d3b1926 0xcfa1b4c68b11a5 0x6841b281cd06d6 0x3cbc4a7433f853a)) (q (w 0xdae34588d686cb 0x3cac27784b71191 0xcfe14e833f096f 0x34ee1f784731651) (w 0x34ec4844d8f918e 0x235a69dcd8f0d1a 0x196c19f48c99192 0x363e16683cc867f))) (q (q (w 0x2884680829d190d 0x196c19f8f331ec2 0x340623988c6867f 0xc7219fc661067d) (w 0x11342e24d9d92fa 0x297c13885d700b2 0x196c6448f1b154a 0xb546198d431a72)) (q (w 0xa7419f8f610522 0x2c22138c65f15ba 0x96c6cf429d8366 0x113604f8dfe867f) (w 0x220a52fc1df1795 0x3b744214add86c6 0x392c14d4c339db6 0x327446e4d39852a)))) (q (q (q (w 0x350e3418858993b 0x3754181816d0735 0x361e32d86611b0e 0x13bc6ffc6610a01) (w 0x196c6c38ed29c97 0x3bee23988dc9b0f 0x37ee5598dfb10d1 0x23726bfc2631afd)) (q (w 0x23ac33088df0c1e 0x3ca6472858b0cb6 0x97e1ce825f1cc5 0x239a731cc9b1e51) (w 0x78447584710d12 0x208c1cd8303060a 0x3a6a794c8430352 0x210c0d4882302c6))) (q (q (w 0x398e1388e631e52 0x241a355c5cf0d55 0xfbc59e4e9b88e6 0x1ec3308c469e53) (w 0x3cbe32d839d001e 0xe741cd830303bd 0x5bc797cf2f1e67 0x1e14307886e9e6f)) (q (w 0x1e042c5865b1a0e 0x183e7978f3702da 0x24c2618cc310b91 0x10e47544e459c8a) (w 0x196c330800f188e 0x3cbe799860f09de 0x3cbc0b7816d1a0d 0x3bd2307c60f09de))))) (q (q (q (q (w 0xe6c7998269060a 0x398c30781b5073a 0x3cbe0b388189a0f 0x3cbc40c81630eed) (w 0x183c0df81b51a0e 0x1a244a2460f9cc6 0x3c62384391a0f 0x183c32d8661129a)) (q (w 0x1c1e38383be9cc7 0x1e1a731ce631e65 0x3cde0b78f2f82da 0x1dba307c60f1cc6) (w 0x149c291848d0a52 0x11cc0ad8ea08edf 0x31d446e854d1046 0x196429185290a7e))) (q (q (w 0x1a2c47388eb0872 0x230c64d88430d1a 0x14fc5bd88269cc7 0x242421c85230a52) (w 0x2fc423988c70d1a 0x231a750c58b057a 0x392c7504e719ce2 0x29344fb4ea1825a)) (q (w 0x241a7a8c5290a7e 0x148c7b0c42d1e1e 0x213c72582bd1ea2 0x361c1388e631d42) (w 0x239a731c60f025a 0x148c21c8ea18d1a 0x210c0d488230a7e 0x10e47594f639186)))) (q (q (q (w 0x6d440c853f0a46 0x9c47318f63037e 0x23aa731c60f1b0e 0x10b43458527094a) (w 0x326c63a88dd18b6 0x9c443488c3025a 0x13c2a0818c9ec7 0x1fc0c44f6591c6)) (q (w 0x5241b3836f0026 0x6a441180fd1eca 0x30cc2e98843024a 0x238c4348f630342) (w 0x398c3078d8704e2 0x3d960e381489ec7 0x196c6434f6781fa 0x7be0f581ed03de))) (w 0x231c345865b1219 0x162c15e8bf108e6 0x3dae725812d1ed3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1522279351851835399),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(20,117660227911766),(40,954875282531164297),(44,1139543212648169648),(53,76472675432724834878128272),(108,465561775529117575319551556915063255744546),(112,963865983540518927),(113,534854176828936409132123234440),(121,1099011912291967123),(127,64383048328715367900954771),(131,4908907690333666459953158031581330),(145,122406174417886809864421391),(150,1425454),(153,7896075758342134489233),(154,544986136809275417),(191,963870386016665623),(192,59822521789457141373682874577469112358),(209,1134992876326101017),(222,10470162465),(224,12953509935),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(243,2535581006945118537536781135765518),(244,14905419600110310195234),(245,92918531571846),(246,95117554827398),(247,837770145803878534),(254,194621209395299),(261,2089335797133173826439968242941962),(262,10846928735012546469894),(263,10847144907794660253702),(271,1035927981531660455),(272,1035927981128999046),(273,1035927981531652230),(277,1188999232510689289),(281,16616688727486171559200521059907477510),(287,128104850071694),(295,1085489020795486384),(297,2170465435547780508135207559380998),(298,16616688722534411402086030355577626634),(299,13872496542212319518776),(300,10994736881380184383498),(303,8412557571358463312011),(309,837765199746654346),(310,1053944579064430763),(311,1053937981860438154),(312,16644579511),(317,212523165492200682788326650029407069528578917757329434),(329,3288653839),(334,1585329197147217937),(345,1292559484488859662),(372,8855301948225745174700),(376,2434136767347830231678982132613144),(378,1085492868750647441),(379,11437499272096421175318),(381,11289920815357093109778),(388,837769598330101906),(389,1089971177462849682),(390,1089973376620322962),(397,100059920646177),(398,62476231120297846563851675032787419202),(401,8892294512816187121750),(415,8412557569709665771688),(416,102816753836202),(434,1117024663345430617),(436,131953878524016),(437,136351925076083),(438,1053959970750283865),(440,13097638680886774136866),(468,64684025391509564325707862),(474,2515266397298923014271456770277404),(477,102815746990219),(492,14794739153262386675778),(495,16175112385),(497,2434166482744992868098160277864488),(505,9335137971074227364009),(506,12027736546106405347334),(507,12027736550504451858438),(537,1486246156249423882),(545,13245271208861257801798),(548,1116992773347090489),(550,1058442681200550027),(551,14094540954),(555,435806883542358030672054009992),(558,130302598029450),(566,1139536064144801946),(568,129205166907531),(579,139104060121269),(580,16107839632),(581,1585329197416046624),(586,16980476061),(587,1522279351851835410),(602,931043344219167655751412285492),(603,1117025762857664601),(613,977380085656101010),(616,134702188167317),(640,14362820694),(641,1121521666105204940),(646,129207783759947),(649,136354006220952),(650,139104529899677),(661,15053106169082238533698),(666,307039356319737415769300418588),(668,125359158263965),(670,9298249013467222294733),(672,1139536064882999453),(673,1089992070465749194),(675,3394561215127013769238),(681,111229846392185101606518864),(683,16242262243),(685,15705358563),(686,1859799),(687,136355885244595),(688,130307833077937),(691,206716307021912),(706,109413622153383),(712,2454431560583041301546289728946210),(714,14161502355),(715,13282160193960348811304),(716,297137347494716228791800496162),(717,1139543212715442352),(725,1117024664621465800),(726,1117024664621465768),(727,623996742093032377854448730280),(728,1117024664621220008),(744,136902150955161),(745,12886081569),(746,307042076882487431396084695084),(748,132506923581645),(755,1080994218401956012),(756,126449676247070),(757,1135039063399170220),(764,1139547611097038878),(774,93696068076206599713513494),(775,74962256289193120330989689),(782,9335137998015148269772),(788,76171292834334577591214234),(794,2515308503280075497729613917339700),(796,13724936101522781667380),(803,1135043461982863572),(804,1117027414004564148),(805,1117027414004367540),(806,1135041812513849524),(830,76473745654662473696542925),(839,1751968432419323962),(853,139104597278829),(854,14351864145614343323654),(855,36573843362457421347078166),(856,14499438098204019736582),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,1896113853172211750),(863,1445717610041311280),(864,1292559484488826894),(865,3547451),(868,3481873),(869,3514641),(870,2271889873848535090615370251567138),(872,3350805),(873,132506721067057),(874,3449113),(875,3514649),(876,3547417),(877,3186971),(878,163425615864559321056148537350),(879,3416349),(880,3383583),(884,9298028306845622304814),(885,3547423),(886,14647165183078376472610),(887,62871559003796005113151628),(888,626472924403067052013064569032),(889,1783493629810917434),(890,1837536825339363386),(891,869297544769192109),(894,3350823),(895,3186987),(898,1103511113872875695),(899,19647258394225192691089440),(900,128657223270486),(902,3481903),(904,34155991687194967395319822),(905,3186995),(908,3055923),(909,2892087),(910,1085497268072161425),(911,16106790929),(914,3547447),(915,3383611),(916,963849490866233359),(917,13872496542762075086873),(918,129205167055005),(919,80273610948675),(925,3547457),(926,3187043),(927,1089988771796639931),(928,3187015),(929,14647165200672710262850),(930,3252579),(931,14942313105852063088706),(932,15052993570294320398402),(933,3285347),(935,3187019),(937,76171182131347189529133243),(939,129205167038618),(941,24181431311140196295327758),(942,3514703),(944,3187027),(946,1824020526885658642),(948,13208413754460270772294),(949,14765211723),(951,7453178208505624264726),(953,1085494517279621265),(954,58337017233056073467043871),(955,80273610948638),(959,3023201),(960,1035908187906162790),(962,1089951383434608754),(963,1080944184179867760),(964,702641815480746012),(965,76473598089713781719760982),(967,1661885444017373222),(968,2941263),(969,31435871654542306642878486),(972,8929278091646307811466),(975,111526358554691710335696904),(977,1116972981198831736),(980,513457640211603495),(981,1053922586415644778),(984,7627097171416228316220263823319101),(985,1819518576525467666),(986,112736502093620529255030818),(987,4316799350066922192914),(989,139102986543307),(990,396360199998488593),(994,391851652568793113),(995,9150404801458388541468),(996,1026919683100868776),(997,11806208973589243494429),(998,1053937981860438171),(999,3416445),(1000,8929278094948869767372),(1001,3394592766715301666838),(1005,34156139261156903793066016),(1006,136126074233601554334350604022784301588486),(1013,8855504605810728960144),(1022,963872585039945786),(1023,111229846392136172734906443),(1029,1053941280395296874),(1037,282270278373146871828672757766),(1038,391857152744218649),(1053,4464634531228745654297),(1054,16241868830),(1069,623994626214584604382704558251),(1070,10551893412126692425745),(1072,819735405792378934),(1074,837749804301860922),(1076,864771402066083904),(1077,23879015370781403396653070),(1079,80273610948686),(1081,963869287847886934),(1083,123617277192009961460531234),(1085,1292595222710714416),(1087,106394770402078996147396640),(1089,299615645461891771489036132384),(1091,596758433233301074223644999712),(1093,1135006073687965820),(1095,1139544862251368620),(1096,10551785325185745502233),(1100,55497419007051623021921723318199173186),(1101,1026935627563204762),(1102,13556752411),(1103,139104597450925),(1104,20771641895413779856041442210100871202),(1107,1540278906819895321),(1124,1117010367815032890),(1170,1035926881885814886),(1180,7121285487298574753916),(1196,13429788191944845393964),(1197,1080969473349263407),(1198,1504264403250921542),(1199,196819561537603),(1200,196819561537571),(1201,125359158403281),(1202,11142049619144025038865),(1203,3383655),(1204,2629919),(1205,299601136580997818180438376462),(1206,1616818657659502606),(1207,1117019161626460249),(1208,3088695),(1209,1616858794464968760),(1210,1950094376537817120),(1211,2941215),(1212,1292568830941724704),(1213,12550815771),(1214,3449209),(1215,9335174027361922941128),(1216,1445722008624889912),(1217,36574286156377732283760672),(1218,4103505916690493054526937070523963172245274690),(1219,36574286196933771584536624),(1220,96718529974000387191210001),(1221,1026940026482163865),(1222,3383599),(1223,188572418900000),(1224,4464634533977927385120),(1225,36574175471417936736157721),(1226,4464634531778367258656),(1227,1585315452715278367),(1228,13872496542763753201752),(1229,4464634540574997348384),(1230,7121240442505469853848),(1231,8855301946026721869968),(1232,3210093795282921119769),(1233,36573843430029008950460454),(1234,12322934004626561294410),(1235,131951059673118),(1236,3481959),(1237,1026940026280878283),(1238,3023183),(1239,1589837196700614712),(1240,2515288693821595256373964144181282),(1241,1058448728514674830),(1242,11142297321521979711530),(1243,12550619179),(1244,71635164107590728847581198),(1245,133603213631658),(1246,11806425149669892284448),(1247,1292558934397468686),(1248,1058439924568932382),(1249,124523824041323385426673696),(1250,1094477525801844870),(1251,11437526296992653131814),(1252,14508844018487257410519054),(1253,11179569179656989171726),(1254,1288059732078305294),(1255,139104596893867),(1256,1139543212648366288),(1257,1139543212648317130),(1258,19647258394216945615552526),(1259,102814673199251),(1260,963850593868234838),(1261,55314591967526261657600136),(1262,3514721),(1263,2892097),(1264,176477790928928),(1265,3481935),(1266,1085473625417785504),(1267,2744623),(1268,3449143),(1269,157786093256736),(1270,86322065752122),(1271,3394561233270834855965),(1272,1134987379708313724),(1273,4169450597799847788561),(1274,1139531664957218976),(1275,3394597262067920928800),(1276,1445681871819423758),(1277,3383607),(1278,36574286084320138514333728),(1279,11843201539279130247199),(1280,19647073926779507122053142),(1281,2810167),(1282,1292563883072208918),(1283,16980418780),(1284,3449175),(1285,2810143),(1286,26599578080260235488083990),(1287,3383639),(1288,3088727),(1289,2547999),(1290,2028448957264014187361744988487686),(1291,1292563332980850710),(1292,963870386218524806),(1293,3547439),(1294,139104597344456),(1295,2810191),(1296,106114617548960),(1297,9150548936445525671993),(1298,139103523545288),(1299,1116992769119412278),(1300,1117010367546597430),(1301,2892119),(1302,3514655),(1303,14315123807345938333762),(1304,9334921798841869369497),(1305,2072805),(1306,2892079),(1307,1058448728581857446),(1308,1062978718233223343),(1309,132504104665263),(1310,19647258394225192422604814),(1311,3383631),(1312,2892111),(1313,2744607),(1314,2941271),(1315,132504104575136),(1316,26599578080260235488075790),(1317,1026931779137937562),(1318,8486340029205837258813),(1319,8929061886975671803965),(1320,13208413754460270542886),(1321,19647110820264355939139598),(1322,13577943111084603473968),(1323,116560246309013),(1324,842269899086766219),(1325,14508844000472858901004302),(1326,9150670557827942449320),(1327,623994324019996159026714984582),(1328,1035930179346415643),(1329,9150548929847785488473),(1330,132505715417264),(1331,3481969),(1332,1121521666105114777),(1333,117570471175457090184601610),(1334,11806208971939372072977),(1335,842261651407437968),(1336,1035929631336022183),(1337,68916704763853643288092822),(1338,1026938926702100680),(1339,12550750259),(1340,12549775403),(1341,65289669010057027776749704),(1342,7651246166),(1343,102816753819802),(1344,7896039728446677811286),(1345,16624574905800796888285198),(1346,1116958680366063631),(1347,2028404384168011861222355525255174),(1348,1693419988129865753),(1349,1135043453391888414),(1350,8053899350),(1351,9150639008432972570679),(1352,16711041110),(1353,8053997654),(1354,7651115062),(1355,19647258394225192691040270),(1356,1135028616293875868),(1357,1116998270905163831),(1358,86446313061697219199238175),(1359,972895731106103367),(1360,8053768270),(1361,13208332681418425950255),(1362,16242229475),(1363,139096073543773),(1364,129207784136843),(1365,129204025663587),(1366,129207783759915),(1367,1085497266260017296),(1368,8670987630975357599883),(1369,102816082534539),(1370,13872496541113814548536),(1371,1139543212648317098),(1372,9335169526511544508630),(1373,1058448728581857422),(1374,1139544862318485724),(1375,864757652734271518),(1376,16710811702),(1377,2040035),(1378,1859767),(1379,1139536064144818376),(1380,118211057508499),(1381,1117027414004408500),(1382,279794095952431733781381193750),(1383,19647258430258388293386262),(1384,68916704763853643288092819),(1385,120960373448851),(1386,118211057238167),(1387,16980476021),(1388,133605428011155),(1389,1103514963975757970),(1390,299615645461891771488432029721),(1391,34155069322960886986653713),(1392,13577943169909817737264),(1393,1085497268072218825),(1394,282280555201983913344918634514),(1395,1612416766616289350),(1396,1135040155125456974),(1397,106114617442449),(1398,83568722632727),(1399,133605092835482),(1400,3449191),(1401,74962293209726508034818248),(1402,134704738697353),(1403,15906463915),(1404,128657626120396),(1405,13872496542762007986201),(1406,163425616491775641710397349894),(1407,139103993348301),(1408,9150454355355659141272),(1409,1049464071731683532),(1410,1094477526070542490),(1411,1085497268072095913),(1412,1585329197147226129),(1413,129207784259723),(1414,139103993176218),(1415,1585317652208025625),(1416,1400655221998616608),(1417,6715398548333900587023),(1418,1089973926376145066),(1419,26599578134303431016529942),(1420,157786093322272),(1421,10551929440923711389721),(1422,16926990841650492131688462),(1423,11806479192865420607517),(1424,26599578134303431016529945),(1425,16980533461),(1426,4169378540207890579470),(1427,188572150399008),(1428,3247018814125625311254),(1429,106115221397657),(1430,7626978365443625745080110658355225),(1431,134702725243050),(1432,157785824821280),(1433,3246987262537337356302),(1434,9335169523761758757043),(1435,10551803340134145040406),(1436,123616834470152191827386402),(1437,1139539913509281994),(1438,3246987288378746650656),(1439,1292563883072307222),(1440,26599578134303431016497166),(1441,3246987262537337356310),(1442,1657386792527921231),(1443,26599578080272879938953242),(1444,121509659500722),(1445,8966176068551893532811),(1446,1585333594590093344),(1447,869295894494970001),(1448,96718234826095207838384153),(1449,10551929453568162258958),(1450,129206173646947),(1451,139104530301141),(1452,36574175493948582075686982),(1453,3514711),(1454,139103993299117),(1455,139104932995265),(1456,1085481872358973600),(1457,4169450606598021529670),(1458,36574175493948580800577606),(1459,1657386792527716400),(1460,139102986608851),(1461,15906521293),(1462,10551929453568162258970),(1463,139104932823221),(1464,1441187618913452057),(1465,184174372323360),(1466,3394561240968422752270),(1467,27808245686013319186735121),(1468,24181431293125797785845777),(1469,3394597262067853819933),(1470,115462278439051),(1471,11437373169657520209951),(1472,106115221397649),(1473,9335146996966924705946),(1474,120960373383315),(1475,7121285473553404272764),(1476,27808540869936850198061082),(1477,792729753094414482),(1478,1053940729431351434),(1479,36573216146123571549315086),(1480,13873091075089707499576),(1481,15201256648396795215928),(1482,12655605966224877092920),(1483,1020120928945452853645913292880),(1484,132506722083019),(1485,14765604891),(1486,14764564507),(1487,16616688715106468934918845048620662790),(1488,14764630091),(1489,1085496718383251629),(1490,1116971880478531599),(1491,139104530301109),(1492,827042477460455760500823244872),(1493,931039717331005828323848421448),(1494,8892393618398818992328),(1495,132504104468625),(1496,100957481266335730660638790),(1497,132506990485703),(1498,132506990485680),(1499,74054676273597726984421512),(1500,2908499),(1501,1504253408134668358),(1502,8296332496021207130562548075782162),(1503,103375628089503363965288518),(1504,819754099772031030),(1505,139104396075228),(1506,12550815901),(1507,4169450606598625550368),(1508,1585333595127021600),(1509,9298240006267967209642),(1510,1080994218401956011),(1511,139104395952333),(1512,139104060334283),(1513,1094492920508293259),(1514,76473708765688922161709228),(1515,129207381745803),(1516,14206428078128464511811598),(1517,139104060473544),(1518,4169432585602442068000),(1519,4169432583401338306577),(1520,136355885252787),(1521,16926990841650492131713038),(1522,1053954476615360666),(1523,139104530170037),(1524,72846340947973834312122568),(1525,1139543760994525341),(1526,1139544862251368625),(1527,12953518129),(1528,4169432583403485921312),(1529,194621410746467),(1530,102816082509963),(1531,1058448728716075162),(1532,102266796220470),(1533,100059182391311),(1534,1445681871819456526),(1535,1139547057717362845),(1536,11806479223652350337056),(1537,117269494144196338226946082),(1538,122105197422654854925770786),(1539,100059182276633),(1540,12550750365),(1541,792729753027223687),(1542,129205167055002),(1543,14765605011),(1544,614092012926716688527107997874),(1545,133603213615274),(1546,3246987288378746339342),(1547,869287647553724561),(1548,106115020095641),(1549,106114483224721),(1550,1139542662825058485),(1551,8117409653533988520083),(1552,139102986313901),(1553,15532703509397612847191),(1554,100063142092854),(1555,1040428282691272873),(1556,12550750355),(1557,869296444452053046),(1558,136355885244596),(1559,1103514961828012178),(1560,128457039213589584102948912),(1561,12886147105),(1562,1950085030084952078),(1563,98416425255046),(1564,16616688737389691836617105506075492358),(1565,788210208669253766),(1566,1134975278972657679),(1567,8855274904080005603375),(1568,11031603344631304355874),(1569,132504104665261),(1570,1445686270402904102),(1571,73147908202978552159813771),(1572,76473561182725832682512568),(1573,1089992620221554834),(1574,9335147001364501561498),(1575,16980287642),(1576,1121528814205796553),(1577,129207784546474),(1578,9664061455),(1579,12322888959833724805134),(1580,13577312602188029493265),(1581,4169360520861242884110),(1582,12617969311018801094687),(1583,106115020071065),(1584,117653515919375),(1585,117653515804697),(1586,102265051004955),(1587,1080966175620202523),(1588,1585335794216992797),(1589,1085496717980688557),(1590,62871226962395530910769183),(1591,26296202859679909463449614),(1592,1504264403250921486),(1593,864753256096997423),(1594,105557411618831),(1595,144292186425721043604700185687782081126423),(1596,8929021365024385925136),(1597,1089970077414260850),(1598,16980475997),(1599,11843949168155032944672),(1600,8412584591307564245127),(1601,73147133340642768407642226),(1602,68915892971992665942253714),(1603,1089973376486047912),(1604,8412526042313250930856),(1605,98967590600734),(1606,842269899086971035),(1607,102816149790890),(1608,102816149790893),(1609,1139547061408850093),(1610,1139547061408858292),(1611,864790096045736000),(1612,5350195369497797992497),(1613,105565397917760),(1614,1035945574924869696),(1615,8375664084311025746090),(1616,184174103887904),(1617,1139547059328016539),(1618,1139539913509134509),(1619,1139539913509036205),(1620,102816753819818),(1621,1589814104137277454),(1622,1139543212648366256),(1623,128656954572938),(1624,9187505475537685807239),(1625,8929066404873380249746),(1626,8929066406522781909138),(1627,102814673133707),(1628,139104933011692),(1629,819711762869313590),(1630,8486321976872633163830),(1631,76473413397078220452782240),(1632,76473561182699992212930731),(1633,9003105606939358675099),(1634,1058470170803527855),(1635,116011027349651),(1636,13557522579),(1637,788223404620783751),(1638,96768768532615),(1639,136902151110825),(1640,129207381500043),(1641,75263159357832243644145800),(1642,1053944579802652841),(1643,13577348635934797389872),(1644,111225640025577860217970735),(1645,1085466478122246174),(1646,65289410570967669760229521),(1647,26599578134329822517215302),(1648,1139532212565377168),(1649,139104932954293),(1650,70729060363004822636822699),(1651,65288783476259049662759048),(1652,139104597450987),(1653,188022327369750),(1654,1950155949793017888),(1655,120960373448861),(1656,1117024664621359272),(1657,255041945181199821217651351566),(1658,16912957470),(1659,9150404799260976144438),(1660,1117024664621293736),(1661,136349643120727),(1662,117657945710681),(1663,83571004612638),(1664,102262165348410),(1665,136353804386393),(1666,117657945448526),(1667,131957099749488),(1668,134700644655253),(1669,1089954680358510679),(1670,215418191336774992334095114254),(1671,138550948593688),(1672,1085473625149415454),(1673,15503081502),(1674,10335526995),(1675,8412616105508497162380),(1676,131953609809974),(1677,7121262966551994310710),(1678,65288783476248604570755208),(1679,1139532213973860380),(1680,1585329197147611168),(1681,139104395788469),(1682,100059182276625),(1683,1139543762806513837),(1684,106114214731921),(1685,9150454355355390812312),(1686,1134992876326101023),(1687,102265051635847),(1688,138548129792081),(1689,16107307089),(1690,9187577559522083152025),(1691,130305752514731),(1692,11142698173774585741350),(1693,579412157605598128713742155798),(1694,108202698242195238399959087),(1695,96768768458791),(1696,96768767614991),(1697,16912375838),(1698,1135033558256771143),(1699,16106790942),(1700,9298276032309361516649),(1701,76473450479738993033724076),(1702,9150675058121249792105),(1703,8412584591307564245134),(1704,126456320385126),(1705,1062978719844114587),(1706,129205167063215),(1707,16980541597),(1708,995384038738034832),(1709,1035930174715650106),(1710,12550594707),(1711,1053945129088696492),(1712,6641625096038660710431),(1713,133056343523430),(1714,139104395952301),(1715,1139547061408899245),(1716,124806650757288),(1717,12550815787),(1718,8412557571359201657000),(1719,1026919682631073959),(1720,1089950282312196177),(1721,819684821075894287),(1722,1121530462130864233),(1723,136902151102633),(1724,13872496542763753201720),(1725,123615100178952994481725446),(1726,120959836577949),(1727,102816284008587),(1728,129206710657163),(1729,1085463728873414798),(1730,8670811983992216232071),(1731,16912932998),(1732,18777373889420711876228171802628988962),(1733,2398328957001978265617),(1734,36574286196922773313683473),(1735,869295894897696928),(1736,9298240006267967250602),(1737,1080943078694838302),(1738,121509659500714),(1739,1360166255524700202),(1740,1040437628540108969),(1741,4464580488031405129753),(1742,69953138596587998348935589746864357442),(1743,1026919682631098536),(1744,98967590600782),(1745,1035927975088218151),(1746,15704998003),(1747,963870386016215063),(1748,16308289622),(1749,138555110080632),(1750,2744631),(1751,255032272593907155633241767950),(1752,24181431311148993462222862),(1753,9150620988537844391975),(1754,1094476967924981783),(1755,34155548960833047976206358),(1756,12322780866295170981919),(1757,100949106358957323512569887),(1758,11437373169657520111647),(1759,3367548648892260790728930442054176270729756678),(1760,136902151151776),(1761,13208395741161340067878),(1762,931039112868091513011654033446),(1763,255041945144283802426570653710),(1764,1360181098931675174),(1765,11806425149670160719904),(1766,133055269781590),(1767,26296202859679909463449626),(1768,968367938397724810),(1769,23878056036510077672480790),(1770,1135040156803350662),(1771,16242262141),(1772,9335137998013805895825),(1773,792729753027199111),(1774,963817602411536399),(1775,117655328178257),(1776,117660629778465),(1777,14942425704639981224002),(1778,1441218405574606873),(1779,7896048721899956518998),(1780,117653516197905),(1781,747805852612901954708832616486),(1782,12987471660340363313184),(1783,111063225049181),(1784,102816485163155),(1785,123617129618052973334986786),(1786,91281795051286094688944175),(1787,7896048723000072126550),(1788,963817602411651087),(1789,58035339248040717371621440),(1790,6789090952341407989849),(1791,12483747926),(1792,117653515804689),(1793,1950089428668399654),(1794,8892294512816187367510),(1795,13872514559910437388341),(1796,8966081495708430155833),(1797,108202661326189092844003375),(1798,1292624905967648790),(1799,64684652625860011387723862),(1800,106114684526745),(1801,96768768655375),(1802,7896075754493575372886),(1803,15237406969485557424159),(1804,1058448728514478119),(1805,391856603189739542),(1806,106394622792062421254275089),(1807,1085473625216540847),(1808,1589801458478759958),(1809,9335137998015349260457),(1810,139104933011676),(1811,138550679789622),(1812,842269349196734606),(1813,8412670170694258139277),(1814,10551893420373096783894),(1815,86441406191725022686732313),(1816,307039356319732912169673048092),(1817,1657386792527462417),(1818,75263602025642968384438417),(1819,64684246671374755394920582),(1820,8892357563211104788625),(1821,16242262094),(1822,133056611360849),(1823,9150404794861318774800),(1824,133057014005867),(1825,13577312604387052888111),(1826,16242262245),(1827,34156139315207796238442528),(1828,4169450606598893985824),(1829,102266863296601),(1830,1504245711217238030),(1831,34155548960842945191600160),(1832,133055269281878),(1833,500954136914577836717150744666767238479882),(1834,15052993575241854238749),(1835,163425616196627736531044589574),(1836,8929282580404407533741),(1837,26296534905579585715617823),(1838,37783396393906147640672288),(1839,102815948292235),(1840,8117346603139205382289),(1841,41210936217145001308602630365930004593),(1842,102814740168782),(1843,163425616196627736531044548614),(1844,1103507265045233832),(1845,1139543212648317083),(1846,132504104444049),(1847,138554572750960),(1848,16241868878),(1849,8117382631936224346265),(1850,255042247670909137507758366745),(1851,55616823422429918951276689),(1852,68623707732133345900019043124610875426),(1853,138554573144176),(1854,13872496536164938293303),(1855,8154420235271450837128),(1856,133603213615258),(1857,564566249851307184059699069068),(1858,1116992768381034553),(1859,810742502202245148),(1860,1080962878159519856),(1861,85767141990433),(1862,11142698146836550860838),(1863,11437823592292419944470),(1864,156546505898354161178027518096747805097990),(1865,129207784398987),(1866,864776894657339423),(1867,105565599457344),(1868,105565599539264),(1869,126451421331537),(1870,1026919682966642856),(1871,837755296490463263),(1872,128655745876027),(1873,1053944579467083944),(1874,16242262202),(1875,128657222688854),(1876,133056612188246),(1877,16913416426),(1878,8633945489401927565418),(1879,15704997966),(1880,136355146842232),(1881,15704997918),(1882,684572983964139535),(1883,1139544862251368629),(1884,16913350842),(1885,128658297012326),(1886,138548935098401),(1887,128655344189494),(1888,16913350686),(1889,1080963428250927248),(1890,1085473625417654417),(1891,102258474082319),(1892,1134975281120272399),(1893,1288061931101593622),(1894,61357154665405053803905041),(1895,1135009372759752872),(1896,16913416251),(1897,16913416378),(1898,1058457524204880006),(1899,12322888959833657188366),(1900,1139544312495554741),(1901,105563317084191),(1902,10201079841),(1903,8929188004810353401995),(1904,85772107784223),(1905,10470228001),(1906,75264524430413293931511944),(1907,1292595221368528928),(1908,106114483200145),(1909,8855473044873370263623),(1910,133057014612080),(1911,132504104591520),(1912,133051108384792),(1913,136349643120718),(1914,16242262046),(1915,1116994972370542650),(1916,1026923531458674856),(1917,105560700231744),(1918,810742502202146832),(1919,1135043455740772441),(1920,869295894763405457),(1921,138548934844494),(1922,869295894964707473),(1923,10201727009),(1924,133050571571281),(1925,1053957773539303562),(1926,869295894763380881),(1927,34155401386895302713409567),(1928,131957100331120),(1929,12281905238),(1930,133051108532248),(1931,12483747870),(1932,138552827338838),(1933,132504104468526),(1934,1067478468093370536),(1935,1058470170803527819),(1936,8117436673482283974801),(1937,9335169527060293648564),(1938,12953518113),(1939,12322934004626561294350),(1940,31133086873890827478319136),(1941,136355683713144),(1942,1135006073687965811),(1943,8855279413732316332144),(1944,1053939631262097546),(1945,842273745968119942),(1946,279805884750227058823260405774),(1947,1080966725309087856),(1948,747802228823770614215219601422),(1949,102264246001680),(1950,133053390389264),(1951,102264782872600),(1952,133053390454808),(1953,128655343943704),(1954,15680196381248863199246),(1955,8412557571358731878568),(1956,188030850195478),(1957,8634040080387332194393),(1958,106114751733806),(1959,6789226075724599992455),(1960,5132019148941958074104334894104608),(1961,6457085591110458400903),(1962,1135024762164027481),(1963,138554572169328),(1964,138555109081203),(1965,8855473062466562695215),(1966,1089933784066957327),(1967,1080925486374330383),(1968,569513775226043945086229938207),(1969,41210936217145001308602627616278454336),(1970,55616380669045303128760456),(1971,55616380669045303061651592),(1972,3772981308907764619457137205436448),(1973,460569009390420766882372526112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569750,get4 s2569750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12942908e4b1ea1 0x233c3c0868b127e 0x398c3078d871ed6 0x3dae0968f63057a) (w 0x3db641e853f15b1 0x6fc0da87771032 0x361c7318f631ed6 0x196c4754e638c1e)) (q (w 0x210a7b1c8c30d16 0x3da47b14e959d2a 0x3da6138812d0c1e 0x66c7b5c09b120d) (w 0x29341df87310dc2 0xaf40aa8f69109e 0x4b43078f6302d2 0x183c7258e6304e2))) (q (q (w 0x14b46ce87349ed3 0x1a2c1d38b7b077e 0x162c46388f1104e 0x2dec0b281ee96f7) (w 0x2fc4239847908fa 0x2dee15e86910b16 0x3d446078f61109d 0x4b415e8b7b0f02)) (q (w 0x398c7b18f691c96 0x2dee1388d870c1e 0x6d40df81691031 0x183c7318f6316f6) (w 0x59440c4d9d84e2 0x6d40df8d9d0eee 0x183c7318f6316f6 0x26c4854b7b84e2)))) (q (q (q (w 0x1a2c32d894c9b3b 0x183c5bd8e6391a6 0x8442b6825e8c1f 0x97e1318ab10b8e) (w 0xf0419087b50969 0x34ea25ac66f077a 0x335a3dac76f0872 0x834160857717e6)) (q (w 0xd7c35986f90f1a 0x1ab435886b906c2 0x25842b389990ce6 0x259c533897d12be) (w 0x162c3bc877d0ef6 0x148c21c8eae841b 0x15442a684730a52 0x47408b820c8df3))) (q (q (w 0x37fc37c80570f6a 0x24fa106c2910666 0x233c34586f98cb6 0x3d8c78b820d0f6b) (w 0x257e1338b0a841b 0x9c45fa8e4b0419 0x196c752420d8c1e 0x15543c785f092c3)) (q (w 0x25842e485cd0b9e 0x2e2c15682af03fe 0x1c403c800f0b16 0x183c106816f00ee) (w 0x293415787da8f1f 0x17240b48b8b0b9e 0x1e3c4728ebb1d36 0x83403c807702de))))) (q (q (q (q (w 0x1e63078271001e 0xe82106c1c70311 0xe823c7c2650606 0x7be0f781e103be) (w 0x2936473868911d5 0x2cf2558cef1101d 0x11cc1f78bc70a1a 0x2c2e34588c68a1b)) (q (w 0x2dee552850d1ce1 0x140427789610cb6 0x1be24b0c58b1e66 0x1ed43c7893b0d12) (w 0x183c0f7866112c2 0x143473246f980f2 0x196c3c286890f56 0x162c0f189d909de))) (q (q (w 0x1eac286886e92c3 0x258427788650d1a 0x1e042c5866113b2 0x2dec280450d83c6) (w 0x162c32d86611d4a 0x14340b687b51c96 0x206203cc0790df2 0x143674a81bf036a)) (q (w 0x2acc37cc1b50eed 0x211a3dac50d1bf6 0x14824b0c8dd036a 0x6d44274ab38a7e) (w 0x1be44344b7b91ca 0x3d8c0da8f168df3 0x3d8a3dac00f0f6a 0x7bc7998f6d036a)))) (q (q (q (w 0x1be20f7c50d0f6a 0x7bc3dac16902ca 0x361c13880790a1a 0x97c68340798c1e) (w 0xe841828aa5129a 0x39020f7ce6304c6 0x1e3c12fc9450cb6 0x183c0f78e630f0e)) (q (w 0x3cdc73141ef80f2 0x252203cc07903de 0x254c62386890872 0x22920f7c00f0cb6) (w 0xb1415e87f5089a 0x243c23989ef055e 0x148c294853f106a 0x3ac4343843912ae))) (q (q (w 0x7be47681ef11ae 0x1e44a782711e66 0x122c52089a4860b 0x149c294842d121e) (w 0xc1479584a50a42 0x253c48f81ef0f46 0x198413880791282 0x5b40b787a283df)) (q (w 0x3caa0f7c1ef00f2 0x7be03c81ef0cb6 0x7bc182c1b510ad 0x1e6138807911da) (w 0xe820f7c3ef1219 0x11363c7826503c2 0x352a0f7c1ef127d 0x844152460f9ace)))))) (q (q (q (q (q (w 0x3c623421185a2 0x2fd479948a580f6 0x113421c8c4697e7 0x22941ce4d3b8f1e) (w 0xca435348a59e66 0x106420e814e9b0f 0x3b4c5eb8f328833 0x36047994dfb9d56)) (q (w 0x7ba6ffced31d56 0x7be26b8d450d06 0x7ba720ce511241 0x198472084ef131e) (w 0x37ec2948dff091a 0x229633088a483df 0x263e49f86891275 0x1e4452860f1d49))) (q (q (w 0x3a926fdc1ef154a 0x3d026ffcdfb17e6 0xcbc1b180f7024a 0x2f84324897d0ce2) (w 0x1534352877b0c5a 0x2f0c29485370a2e 0x171425b81df1ec6 0x175c55b8d3b12be)) (q (w 0x7bc6fd86611bfe 0x3de03c8271154a 0x1462d380510855 0x4966a286871ab5) (w 0x208a07bc65b01ed 0x37520f7c8ef0a66 0x2a9407b8aa902da 0x77a324ced31d56)))) (q (q (q (w 0x1eaa69dcab71552 0x5bc69d87850d12 0x192455280f702da 0x33b43c14d3b80f2) (w 0x39ac69d8ea499db 0x3dc03c8aa50c92 0x1a1c48840f78cb6 0x33d4763809b0c93)) (q (w 0x230c34588ea9a77 0x375613888a51ab7 0x22946ea81b51079 0x14343da865b01ee) (w 0x238a07bc0f704e2 0x3a423dac84d036a 0x2b743fd44938926 0x90419f4dd590a6))) (q (q (w 0x311a6fdc2ab055a 0x150a623c00f02de 0x17ea6ffc3e108a2 0x148a2b5c56b0ada) (w 0xffa21bc43702de 0xaf44fc4e4b8836 0x128c5694e51937a 0x3a5650d829a9d23)) (q (w 0x5fa6bac3491ae9 0x16b4215417f95da 0x3a6e16d8d9e95db 0x183a0f6c1ed14bd) (w 0x78c0f64a5f8736 0x32c145808483db 0x193c58a428b818a 0x54419581089de3))))) (q (q (q (q (w 0x6dc4104f178296 0x2a6c45541b79006 0x23946d788aa9e6f 0x1f5a7a8c84318ea) (w 0x1fda3ebc1b1034e 0x6d44734f61811a 0x23740e287e69ec7 0x3da67b18850838b)) (q (w 0x23c655ccab0a9d 0x27ac42e4f6d88ea 0x81419d49eb88ea 0x317c445420586b2) (w 0xdec6c74f6f9a52 0x3dc616b82aa9b1f 0x1dca7b9ca050331 0x49c0a54f7585ae))) (q (q (w 0x175c5da4f7781fa 0x3dee0e58aea9ef3 0xf02745ce8b11b9 0x8243ef4f7d8892) (w 0x96c3e44f7f8fda 0x11d45bb4f818602 0xe747c0839a96ef 0x1f403f826e9f03)) (q (w 0x59c0b181e29f07 0x2dde0d98b769f0b 0x37227c3c2af191d 0x82445d4dc9855e) (w 0x5040c44f89927a 0x28165028e2c9f17 0x28122dac5b519ad 0x6ec3ec4f8d821e)))) (q (q (q (w 0x3e1c1e041bb9032 0x3e3e0df88309f0f 0x28c27c8c2091f19 0x3e4e51d82d51922) (w 0x2f6a74dc2e11d35 0x3e5e5198f958bae 0x323c18082cd0f91 0x3e6651982650732)) (q (w 0x6ea7cdc5a50bf5 0x2ba448741bb8fae 0x78401982ac8faf 0x36ba574c3030686) (w 0x1bac0cc4f9d8116 0x3e861208c7a9f3f 0x20fa7d1c2a90259 0x2a0a0bfcda702fe))) (q (q (w 0x26c5244da78412 0x3e9e50584dc9f4b 0x211a7d4c3ef09b9 0x3eae48088af18de) (w 0x245c4278c6f116d 0x1fec63788009f5b 0x3ec601a82209f5f 0x32227d9c2091ba5)) (q (w 0x245a7dac37d06ee 0x36be42488b11b5e 0x3ede1e383771629 0x3edc1bb8a33067d) (w 0x67219fc3c7199e 0x13f43a44fb7811a 0x25a40cd44f989f2 0x3eee04d890c9f73))))))) (q (q (q (q (q (q (w 0x21527dec1d10185 0x11cc4864fbf9f76 0x3f0e04d84649f83 0x31c27e2c481015d) (w 0x3c242a84fc79486 0x3f2e63f83c09f93 0x3e827e6c15b0335 0x6d442a4fa1850a)) (q (w 0xace159819c9f9f 0x2852773cee71c59 0x8ca25dc4bb01a2 0x35402d827f0036) (w 0x67405680af0336 0x30e200dc3190116 0x35403180270452 0x6740cd8299052e))) (q (q (w 0x16e18c86eb1436 0x35401380630d71 0x38b40cd8299052e 0x2be04d86e1131a) (w 0x1662119c5e318f5 0x1aa44aa427f846a 0x1a7629485cf0d3a 0x1cec1e0805b077d)) (q (w 0x4ec068819880b7 0xbd406240d1821a 0x24fa086c13f0206 0xb7c63d4a158ca2) (w 0x50408080c31e1a 0xdd463d413f827e 0xb6416f81531873 0x314061819312c6)))) (q (q (q (w 0x2e027e8c931027e 0x1fc16f8c7b06ea 0xdec61c4fd39066 0x3f4c7eac3c51873) (w 0xcc0168fd100fe 0x23ac07581690f0a 0x5a641987f31026 0x79a7e8c07f1fa9)) (q (w 0x3e0c2d9890d0136 0xcc4076830d073a 0x247429f89550c8e 0x3c8427484c71316) (w 0x4046698d1d0382 0x2ec451894d18f6 0xabc16982e505be 0x1fc0408c391fa2))) (q (q (w 0xc3641988551262 0x20cc186813f0311 0xc360808188827f 0x3f5405982df18f6) (w 0x1fc7c58f0c8c8f 0x20cc0b4813f0c8e 0x6cc0d488130fe6 0x23ac0d08855035e)) (q (w 0x26ac44d413f9f9e 0x1340a880cd083e 0x40c0808c7b05be 0x6247748c391262) (w 0x191e5a78c7a82d3 0x2d3e61c889b8202 0x3c860a480bb0789 0x3ba461c8169169e))))) (q (q (q (q (w 0x6cc0d487f31066 0x3f3c47581a110aa 0x61c7904169827e 0x5240278d16830f) (w 0x61c44d8c391262 0x258c06641879872 0x3ba40c3489b8296 0x2d3e73b8c7a830f)) (q (w 0x6a43f981871065 0x3f3c47581a10366 0x4fe42a8169027e 0x5a640981af10a9) (w 0x2f40c9413f827e 0x345e6778ed2830f 0x33273bc3551179 0x516040818b028a))) (q (q (w 0x2c6c790c10f1529 0x87449f4f8b827e 0x11448e803f134a 0x28fc7c588131316) (w 0x1de408583e90dd6 0x15445a18b3d0f06 0x3c3c2398087025a 0x243456f87f318b6)) (q (w 0x1e1442a8abd129a 0x59421681551d4a 0x24c45638ab319de 0xf841ee84e9027e) (w 0x3e2e25f8d170992 0x41e49880e9020d 0x197c45e8a9d18b9 0xfbc3758a0f127e)))) (q (q (q (w 0x154459e87830ef2 0x243430e894d08e6 0x4fc4988ea5086a 0x129a54ec42d09d2) (w 0x331e677816b198e 0x247442a8f8b153a 0x228c787894c953b 0x10b41d082650bf6)) (q (w 0x3f3c2e083a09f9f 0x3d41f3890d084a 0x3aac253851d086a 0x4fc54e8d171da6) (w 0x24c44d5885509d2 0x1bac0ce4a9d9f16 0x55426f85209f9f 0x2e427e8c13f0332))) (q (q (w 0x3f425c8c6e512fa 0x13a41b18b911e42 0x204c4a984d310aa 0x24c435484511316) (w 0x17425d4fd1953a 0x66409d813d0032 0x111437586d9139a 0x19c44ca89910f86)) (q (w 0x22f4316835b021e 0x3f4447582710d4e 0xf9c4c584011026 0x24c44a986a908a2) (w 0x4fc44088fb125e 0x2a7442a8f8b09d2 0x3f443dd85029fa3 0x345a3ddca9d1262)))))) (q (q (q (q (q (w 0x1eee54e87bb09be 0x1eec28f84df0a85 0xc9c08347bb9f16 0x1bc03d8191073e) (w 0x10dc6778d7d097e 0x1eec6688ea502ce 0x126459d83e6820f 0x10de4988a250a3e)) (q (w 0x17241268b9b1391 0x10b409f85b7128e 0xe4c37a47bb8b9e 0x2bc14b819b0b7a) (w 0x1ebc3d28a1b0dd6 0x220447d87bb0be6 0x119237ac463027e 0x1eee23985511482))) (q (q (w 0x1df453386ab1c85 0x1aae09f84730aa2 0x18e631c871905f5 0x132427486ab1219) (w 0xf8457c46ab898e 0x1aac4a68abd097e 0x28ba264c4c9098e 0x13fc2a646ab8d1e)) (q (w 0x1b944f48dbc8e33 0x259615f89649483 0x23b254ec9311e8d 0x26b42314b3b81ee) (w 0x2e6e23a8caa935b 0x215a655cfa7033d 0x2dbc4394f478bf2 0x11845218b6c9f17)))) (q (q (q (w 0x147c290842d02aa 0xe041bc8d9e9fa3 0x3f5e6548b149fa7 0x311a7ecc3790d01) (w 0x30427edc26f00f6 0x3cda562c62b158a 0x4240a54c118892 0x19fe33f842a9e6f)) (q (w 0x3f762f085d715f1 0x3f7e2318a4310b9 0x1d6a55ec4c31579 0x147c236842d02aa) (w 0x9b67ed826c9fc3 0x278c26e8ba108cd 0x47c37286e71412 0x175c3784fdb96a6))) (q (q (w 0x54401c8e368de3 0x134329824b02a6 0x169432a82e30702 0x31f663e854e9c6f) (w 0x22c0cd4fe393ba 0x32461658c909fcb 0x1bc648286f11c75 0x1c3a7f3c5290a9d)) (q (w 0x22546d182951fc6 0xbd446381c504ca 0x314434582af08d2 0x243412683dd1ef2) (w 0x24143278ab70de2 0x194432a8ac30bae 0x1bc63278e3a838b 0x38d44034fe3838a))))) (q (q (q (q (w 0x30bc07380ed1a66 0x3a2c1cd854f161e 0x277435485290a36 0x368c15e82950e1e) (w 0x2fac1268265112a 0x2a8432985c70b8a 0x23743328da10caa 0x1a946718fe31216)) (q (w 0x193c486868b118e 0x36542e54da18de2 0x231c6d0826116ba 0x1bc4327890d0d16) (w 0x3fa628d85cc9b43 0x3fa43538655185d 0x3fae1ce83991852 0x3fb608781ad1401))) (q (q (w 0x24343458feb118d 0x150a7f5c6f10c9e 0x3fbe35386410ca6 0x1e941e08d750be1) (w 0x19546d14d758e62 0x3a2c6ba898d052a 0xaf47f786a10a7e 0x9342e08265112a)) (q (w 0x231c6d085cf1fd6 0x2374327890d0d16 0x2b0c3788fe31216 0x9947c346f18ca2) (w 0x35d601b89b2912b 0x13626d0ce8511b9 0x17ca7f5c4f50222 0x26c0cf4fef858a)))) (q (q (q (w 0x3fce2e78a389fe3 0x3fd613282d5191d 0x66a7fbc65b1c11 0x21ca7fcc8490e52) (w 0xa94613857f1746 0x37c22bfc2651c0a 0x20225d1c9d91bee 0x6841e4837518c6)) (q (w 0x21cc16f83ca98c7 0x37840d08c1b18c6 0x318c70087e898c7 0x12409489da98c7) (w 0x37860b5850093b7 0x3326f8c37b1655 0xa2700c91b0646 0x2d47414ffb82d6))) (q (q (w 0x1c4c34182fa816b 0xc4c13c83b50d66 0x1b840678731077a 0x67458e8a53026e) (w 0x52c1a4810b0066 0x318c438891302a6 0x8940b983871162 0x21240148df111be)) (q (w 0x37bc7274e83810e 0x240444b82f51236 0x1d41a48241019a 0x7ac0a8807d013e) (w 0x237c6318915026e 0x3f408180291be2 0x37be0e3804d1d06 0x38ae066842b1c55)))))))) (q (q (q (q (q (q (q (w 0x38b40cd81151ccd 0x270c4c682970dc2 0x11a417a891b057a 0x904123891f1c56) (w 0x225c48081510702 0x5c0508033006e 0x21c474181031bde 0x22c4631891511e6)) (q (w 0x1340e38173070e 0x21240148df111be 0x2bc3a44def810e 0xf0433887310972) (w 0x514534891f1446 0x11ac294891b0646 0x1534234846f08e6 0x16c3c187c30aa2))) (q (q (w 0x245447988711226 0x237c0f981c718c6 0x2be2748ffb1be2 0x14420a2c59f0c01) (w 0x91c21281490206 0x51c05a86008a23 0x1340e385110496 0x51c1c08ee4828f)) (q (w 0x2bc15782bd1236 0xcc01a88971202 0x237c02689150142 0x51e0438ffb1be2) (w 0x120e04084830199 0x71c05a810305e9 0x42c7e787c2816b 0x18042c485110ce6)))) (q (q (q (w 0x29a448f8a23016a 0x71c63189150906 0x21c7fd8df1009a 0x2d64248def09d2) (w 0x195c61382651d51 0x15342948c1e8a23 0x225c15e805b0f06 0x19cc2c589170a22)) (q (w 0x318c47988711226 0x1534294818c8a23 0x288c28887c113ba 0x7ac53480fd123e) (w 0x318c48a80690102 0xa46f888df038e 0x51c27480871ff6 0x2d448d88491bde))) (q (q (w 0x3344b1818e816b 0x1340e38915016a 0x240205acdef1ff6 0xabc1678897015e) (w 0x21240438def016a 0x318c6ef8550815f 0x1e0c6fc805a816b 0x23cc4388913016a)) (q (w 0x21246f888df18c6 0x2d61678897055e 0x26f4511864f1965 0x51e46f802918c6) (w 0x26f41a4815301fa 0x92a288c8df18c6 0x105c109803f0282 0x3f41f381eb0842))))) (q (q (q (q (w 0x182c40d44218206 0xcec02e80230642 0x2d0c0ce89950672 0xe0408583bd123e) (w 0x10840a9814b0692 0x24544798511025a 0x7cc1c388b118c6 0x1e0c39286eb0e76)) (q (w 0x37c446f8469132e 0x40c0c644218052 0x10844b1841f07ce 0x32c061807d0102) (w 0x1340e38915016a 0x2d605788491ff6 0x108648a89630319 0x42c7168dfb0259))) (q (q (w 0x10840a9814b0476 0x40c48087830dd6 0x32c23482f5132e 0x245405a891b0646) (w 0x1340f981c718c6 0x3fec0148df111be 0x2e7a05ac0af1092 0xcec011805d0626)) (q (w 0x1bac392819d0672 0x14a42a785470f06 0xf041de8279031a 0xcec0118afc8843) (w 0x27ec0ce81990672 0x11a421087310dc2 0xd24120810b0196 0x21c448981530296)))) (q (q (q (w 0xe1c4588c6311e6 0x13411281c702e6 0x3fec0148df111be 0x2d427480af1092) (w 0xf9c20b803e8a23 0x30c03e808103d6 0x71c0a082410476 0x50607e8103009a)) (q (w 0x30c12580811605 0x1cc43708e2c95fb 0xb3c44b81471202 0x42c09b803915fa) (w 0xbd448d814102a2 0x7cc0e38c63122a 0x21247fd804d1be2 0x40c05a84e9015e))) (q (q (w 0x10aa0a0c51101fa 0x5440f583e70076 0x904122807d0102 0x3f40a080cb018a) (w 0x2d427485110206 0x1340e38915015e 0x24547c08ea8815f 0xa40578c0d0052)) (q (w 0xd2472740b59bc2 0x3f472f89d88283 0x3784014807f0312 0x33b40654147838e) (w 0x14a427489630a9a 0x62403e8ba28a23 0x71c6f088730202 0x51e0a38029015e)))))) (q (q (q (q (q (w 0x1cec1e082b70841 0x294a210c54f0f06 0x32c15789010136 0xdd446f842108d2) (w 0x23cc43889130692 0x225c42488b118c6 0x1fc43985290216 0x6240c68147008a)) (q (w 0x2bc0e380b51bc2 0x237c51185108843 0x334c2108d1d1656 0x62422d807f10e6) (w 0x2bc6318915031a 0x51c02281c71bc2 0x246c6db89008843 0x1fc0c7810d0a52))) (q (q (w 0x42c210810110e6 0x2bc4248c63122a 0x71c05a8de1112e 0x24040a088de821b) (w 0xbd416c81511236 0x314061852912c6 0x404439807f031e 0x71c63189150206)) (q (w 0xdd428888de8283 0x52c03f834910e6 0x5040c681890292 0x24540a38045021a) (w 0x378444b80af18c6 0x4da05ac1c7016a 0xa40198df713ae 0x1a5c1da410d816a)))) (q (q (q (w 0xef433982790462 0x1dec39d897d0782 0x237c2a689910f06 0xdd42748349123e) (w 0x52c0a4830f19a6 0x116c03f80b110e6 0x244c0c681890a52 0x5cc1c38c6310e2)) (q (w 0x2d401480af038e 0x11cc70040b1821a 0xbd448d410d88d2 0x16c15782bd019a) (w 0x2404086854f0f06 0x244c02280a1112e 0x318c48a88f310e2 0x32dc4ec410d810e))) (q (q (w 0x14a477488df021a 0x404439807f031e 0x3fec058810301fa 0x71c0578849016a) (w 0x133c08440af8052 0xf7420f8f368163 0x4360578808816b 0x323a0a0c16b1f01)) (q (w 0xff20a3c25b058e 0x2cfc448441f806e 0x2024458884902fe 0x116e34289188843) (w 0xa5c13782af1a55 0xe6c386824d00ee 0x67417786e70732 0x20240bf835b17c6))))) (q (q (q (q (w 0xa448f88b118c6 0x2ff2288c849112e 0x275e15e89bd0136 0xa9257ec6e110b9) (w 0x88a581c2a91f62 0xaf47f64223806a 0x2e8e6308896973f 0x37ac19b81e505f5)) (q (w 0x26f4398898d13f6 0x1adc3818717057a 0x66c0ac8a6a83cb 0x23cc43888491b5e) (w 0x1acc381c8b118c6 0x28b40578829075e 0xd441a5870f1012 0x394414c8a3d06a6))) (q (q (w 0x21c448988df057a 0x22c4104857118c6 0x2fbc6d74bfd912e 0x2ff41e481cd02fe) (w 0x2e8c44b857118c6 0x8dc20a804297fb 0x1b2c2408fc50e22 0x1b1415f82990e1e)) (q (w 0xa643878a2d0e06 0x36bc087811b0412 0x2ff43f482bf1746 0x22c46318571112e) (w 0x120400d40439092 0x2cac46f8e51147a 0x36bc0bf80431052 0x23cc43889131092)))) (q (q (q (w 0x28b4365857118c6 0x1fa415f82990e1e 0x225c458820917fa 0x37f414e401b9746) (w 0xe6c4ee830b01ce 0x554085817f0e1e 0x272415989650486 0x3b0c58a824d1d3a)) (q (w 0x1fa439482bf078e 0x225c2f6891518c6 0x245c01486571092 0x37e415940438036) (w 0x8de631839d049a 0x33f427e82770b31 0xacc2f985f50402 0x26c2398dd31dce))) (q (q (w 0x6643738a671202 0x21cc187823702aa 0xf1c15782df05b2 0x7344048c6310e2) (w 0xf240e6817f0792 0x225c45880290086 0x432021c8490036 0x122a086c82906a6)) (q (w 0xc2a11bcc630a52 0x263479c441581ea 0x288c4de87310dc2 0xaf44248c630ca2) (w 0xa444b804311be 0x225c6fc801b122e 0x8dc480401b9092 0x13f6240854e8087))))))) (q (q (q (q (q (q (w 0x1b1414e822b1f89 0x3944031810f14d6 0x1ca47fc8d8b12ca 0x22c447988711092) (w 0x1cc44c686e1057a 0x1ce44ee87370d92 0x225c00d8349137a 0x2402115c7e918c6)) (q (w 0x18c6bd87551ca6 0x294c0cd82970236 0x1b8415e88f310e2 0x299c3988a3f131a) (w 0x26f439c89dd0e6e 0x22c44148df918c6 0x212444b801b0692 0x2402115c22b015e))) (q (q (w 0x2124115817f1c5a 0x318c4de87310dc2 0x8ae00d8349112e 0x24e414ec1cd1835) (w 0x3f5c1448c948b33 0xafc24087108d8b 0x1fa4394858b0e07 0x1a441bf8599123e)) (q (w 0x5fc50289008b33 0x195c48b82090b32 0xd2444b88b118c6 0xa411588df0036) (w 0x1b944be8a888b33 0x3845f1819d0c16 0xd244588c63123e 0x202400d8599123a)))) (q (q (q (w 0x98475440e182fe 0x3841be83771b3e 0x6c2cc8fd7122a 0x386014822b11be) (w 0xdfc1ba86c51271 0x1a4400d859901c2 0x386014822b11be 0xa141468cb91fad)) (q (w 0x38607088488457 0x28122ccc3751c1d 0x22c4631884902fe 0x1fa439487029747) (w 0x1af41cc4703839a 0xabc39482990e16 0x162c38183cb1836 0x195c7eb46bd912e))) (q (q (w 0xd2445886bd122e 0xdfc48f85990052 0x98422d46bd8036 0x38449080290d7a) (w 0x390235ec01b0b32 0x1c0e10489170cae 0x38444b88b10d7a 0x225c38188b08d7b)) (q (w 0x2e8c480470381c2 0xd2444b86bd0e06 0x228433746bd8036 0x27ec4d487b90aee) (w 0x840f248a18e42 0xcdc19d805f01ae 0x27ec3818e51052a 0x1cc43418685131a))))) (q (q (q (q (w 0x1af446f82bd137a 0x6c1a480e11242 0x318c4798871112e 0x6e01483871162) (w 0x1cec1de83130d69 0xb043db866f0f86 0x16d42bb40218586 0x1cc439b896714ce)) (q (w 0x247c2c580210782 0x21c448980d70c9e 0x245c48c891d18c6 0x15dc5558cd681c3) (w 0x162c4b38a670042 0x3e1c54987310e6e 0xcec06b80e104ca 0x318c1c38917066e))) (q (q (w 0x247a010c91310e2 0x38942e7862d0f62 0x240411b86a90d4e 0x225448c86851242) (w 0x277439887b9077a 0x1c8439189fb14ce 0x245c48e8c630042 0x22c448e86571fee)) (q (w 0x8646f80290036 0x3862ee84351471 0x3e2a0f2cac30b8d 0x26cc15482391b2a) (w 0xa41328ac30b9a 0x16d40438c708b6b 0x177c56185cd085a 0x6c754826503ca)))) (q (q (q (w 0xa451f8a230c0a 0x16d63028e411202 0x256235ecf190041 0x9f459c87a10d12) (w 0xbc42088b450bea 0x14c448084730aa2 0x23cc43889130a5a 0x1e941a5835518c6)) (q (w 0x16d43bc86bd0d22 0x237c45883530042 0x16d43bc8c631bda 0x38ca178c8290042) (w 0xb141df83b50502 0xbc40b980af0fd2 0x1cc43d286bd0d22 0xd441a588090b6a))) (q (q (w 0x318c438891306a6 0x237c01483871162 0x99453b42f18042 0xed64fd8ea9066e) (w 0x318c39888951d51 0x237c010860505e2 0x22c41da80290036 0x8430280290036)) (q (w 0x295427e402185e2 0x32fc54042f18902 0xed61e483cb1442 0x16d6163878b17d9) (w 0x240419b8a1310b9 0x24e412d839905de 0x5542da83c70692 0x248448a8c631f02)))))) (q (q (q (q (q (w 0xb341bd83c68b6b 0x24841da81cf0b6a 0x17b43428849014a 0x2ad21dac1731232) (w 0x1ee41be891f1a06 0xcec0aa89fb1f02 0x7341a4817f1ee6 0xb4c57583c71092)) (q (w 0x245c48a88b118c6 0xa400d891d0cae 0x264a2dac0211d4e 0x35dc1e3891f0692) (w 0x20240a08c63059a 0x12041da88291c2a 0x245445885b50fd2 0x6c48e8657122e))) (q (q (w 0x5060108ea70052 0xe621dac6851241 0x17b47cc8bcb0c4a 0x6c0a0814704ca) (w 0x39042dac0290042 0x26cc10e8de68d7b 0x1c0e1328c0d1852 0x66c370877909f9)) (q (w 0x14a40aa8c63010e 0xb4c3f487031092 0x1c0e1328c0d191e 0x361c3818aa51fd1) (w 0x30341cc8b150d7a 0x840a082650b6a 0x1a92010c0290036 0x17cc72081418b9e)))) (q (q (q (w 0x1b9c4808a6708ee 0x55418088490336 0x30341cc87e9165e 0xabc16682d310e6) (w 0x26cc0a382a5010e 0xa400d8c6304ca 0x3aa42dac02103fe 0xdfc651851e8d7b)) (q (w 0xd244908421046e 0xc0464083c70d0a 0x10b40b588290d7a 0x2843f4890115be) (w 0x245417780f113b2 0x16d448c80290036 0x66c370877900e2 0x318c4248155010e))) (q (q (w 0x245c3168d788843 0x3aa44908657111e 0xd247da891f0d0a 0xe6412d829f078e) (w 0x66c372897d0842 0x17b448a8c63010e 0x16d448c80290036 0x1f0a14fc84902aa)) (q (w 0x1664337817f1f3e 0x367c16683c70692 0x247c316863f0b16 0x2454631864f111e) (w 0x195c48b88490bda 0xa41cc825b0b6a 0x16d448c83b50036 0xc0464282a28843))))) (q (q (q (q (w 0x2454210839701e2 0x840ff80290036 0x16d4754829f02aa 0x20247098be2853f) (w 0xb341e383490b32 0x24544588c631f02 0xe6c177802103fe 0x6c14f839d04b6)) (q (w 0x16d475488490052 0x7dc321888e853f 0x1aa42e78b448547 0x1a144908901046e) (w 0x18b433787bf14ce 0x248448082370d4e 0x195c48b858b0d0a 0x12d211bc5b31d52))) (q (q (w 0x1e0c3bd873b12fa 0x21c4489858b046e 0x1a2434288df18c6 0x16cc7548657122e) (w 0x38243448a93053e 0x8de14f85b31d52 0xa41328b6f1de1 0x108600d82371232)) (q (w 0xa942f68ac31b21 0x8dc48c81ff04ca 0x12d6014801b0042 0x9942e6851b1819) (w 0x6c25a84211586 0x108611b89190052 0x225439c89dd0085 0x8dc48c84211446)))) (q (q (q (w 0x318c00d829f11be 0x361417640438052 0x1c44ec81f303ee 0x17b46068c29162a) (w 0x99415289b3053e 0x246401081ff0052 0x2482176c01b046e 0x19bc2e786930d46)) (q (w 0x245c30b858b19ae 0xabc02182ed0cae 0x840ff8265054a 0x299c39a897d123e) (w 0x108451188950e6e 0xa7c46f82371232 0x10e0148c630036 0x335c48b865705d9))) (q (q (w 0x299c02185c70b9e 0x247c51188950e6e 0x99415282af0842 0xa7c46f82371232) (w 0xa400d802103fe 0x2cbc352401b98c6 0x10e1328ab68043 0x1b3211bc4871929)) (q (w 0x105c20f429f8462 0x8540a282ab0b0e 0x29a434042ed8b3e 0xa40218ea8883f) (w 0x2c7a210c01b1236 0x318c46f8a231302 0x108472044b58cca 0x39042eb80208843))))))))) (q (q (q (q (q (q (q (q (w 0x155c552857f04ca 0x6c48d80290842 0xa40108b148843 0x6c48d85570bae) (w 0xbd41738f788aff 0x16244c145b597b6 0x1a4e2ff85fb055e 0x190c48f8a230b6a)) (q (w 0x237c48a8c6310e6 0x1a9435484cd0c5a 0x16d600d891b0bae 0x7cc2eb86511929) (w 0x10842da8557154a 0x15fc130801b1236 0x21222bfc5570052 0x14a4631890113d6))) (q (q (w 0xb941cd87e902aa 0x8dc64a83c70652 0x15fc5af86a90d4a 0x246c2ab80290bae) (w 0x5547fc457f8036 0x15fe2bf8e408d7b 0xefc1e083b30219 0x2dc2086c8b118c6)) (q (w 0x20241a984f910ee 0x14bc2998829015e 0x22c447988711226 0x1af663186bc8d9b) (w 0x1c0e00d8bc31235 0x14dc17a8f6d0fd1 0x10b448087030a52 0x3aa472085d70b8a)))) (q (q (q (w 0x6c48d891518c6 0x1c0e2bf8421112e 0x1a9428d832914bd 0x91443986a919c6) (w 0x1644e882610b8a 0x246c7208ab70bae 0xa42bf84210036 0x33941c244218e06)) (q (w 0xf1c5188fd7048e 0x15fe6938b5f0c02 0x338c22c85f7083d 0x3aa2381cb6f0c86) (w 0x372455b44218842 0x175c3e6478b80b2 0x1ec62438ca914fe 0x225c4248df90a21))) (q (q (w 0x91c656837b16be 0x6c48d82e1078e 0x1bac4e688488a23 0x318c68185510f06) (w 0x11a43dbc0871012 0xdec5af82ab0c02 0xb841e3823b048e 0x246c45888730a22)) (q (w 0x195c52e45118036 0x10840f885e305b6 0x1efe00d891b16be 0x175c4c0c5191589) (w 0x18fc1cd86a50d4e 0x2d7c3df85110602 0xa4210801b1236 0xc044c08f808a23))))) (q (q (q (q (w 0x52c3db47bf83e6 0x2c40e98a6508ea 0x1fa4480853f144a 0x33346ed80a10056) (w 0x3814647826313b2 0x3cc2eb87bf10e6 0x2c648a86a70d4a 0x2d621181d30169)) (q (w 0x2d2079cb830a49 0x3cc0b5816d0752 0xbd44ca843b1a06 0xf9c2d3860108d2) (w 0x245463185e10d42 0x98c31e862d123e 0x18fc7028c8f04ca 0x18fc4398e050b36))) (q (q (w 0x24544588a230162 0x246c28880290842 0x2c6210864f0036 0x66c0ce811b1af5) (w 0x2622079c08d016b 0x11a417a87e913c2 0x318c35486930a52 0x186457c43a9922a)) (q (w 0xabc17a86008b37 0x1a4e4c483c10fd2 0x17842eb86a10b35 0x18f448f8a230752) (w 0x246c458862d0c76 0x144446f84210036 0x1a4a2cdc0b1112e 0x1fa2349c91518c6)))) (q (q (q (w 0x11a430083231bd2 0x1a4c39c89dd0a9e 0x245463183e70b4e 0x1a9435384590a52) (w 0xd543538537112e 0x246c21086051526 0x144446f88b10036 0x166e05888730b36)) (q (w 0x7cc18085b51abd 0x144401484210b36 0x288c1d440b18162 0x18b431e8897123e) (w 0x178c44f8c911972 0x6c48d88b10162 0x144446f80290842 0x7f43a587148163))) (q (q (w 0xcec2bb80d705f6 0x29f41d4c209066e 0x259c4fd86050d0a 0x19bc31b83a88a23) (w 0x166e4be89e915e2 0xed22dac26508b5 0x166c39a43b58162 0x318c46f8a23077a)) (q (w 0x108430283871162 0x247c01480b11242 0xe1c342859a8d27 0xa6c35e89b68e2b) (w 0x82438a870b0dca 0x225c0458657122e 0x16640e68c910fd2 0x248421086051162)))))) (q (q (q (q (q (w 0x162400d891b0162 0x19ca38ac3490052 0x664372897d1a06 0x5fc1c28a7f02aa) (w 0xf1c1a488490e2a 0x16240148c630796 0x14443984715923e 0x318c25a8b1f0c6e)) (q (w 0x248421083871162 0x237c2c480290162 0x14444be8e06896b 0x1fa44c487310e6a) (w 0x318c25a8829015e 0x248421083871162 0x237c2c480290162 0x17406d8160896b))) (q (q (w 0x1c940cc819d0672 0x1a5c33787c30dd6 0x3df458f8c030db6 0x206a0b0c3bd1802) (w 0x19bc02e80230c6e 0x6640ce83390676 0x1cd437089fb12fa 0x244c0bf81610e62)) (q (w 0x22c463188f310e2 0x24842108605070e 0x247c2c480290162 0x12d44248a2311be) (w 0x16ba0b0ca23123e 0x324464782650cae 0x108438a8161025a 0xa400d891b0162)))) (q (q (q (w 0x22844b983a8896b 0x1a4c1d883ad0d2e 0x24646aa88970412 0xf1c46f8a230d0a) (w 0x8942cf8247122e 0x21c4489891f096a 0x108430283871162 0x6c48d80b11242)) (q (w 0x10821d4c5890052 0x193c1d443ad8c9e 0x28b435e43a98842 0x29f410482950e1e) (w 0xc041cc839b049a 0xec616d82e510e6 0x108430288b102c2 0xabc014801b1236))) (q (q (w 0x5861d683a9048a 0x381418085b50731 0xea40b0812d075b 0x246c05889210842) (w 0x246a0b0c0290036 0xa4210801b075a 0x24621d4c0b11242 0xb841d843ad876a)) (q (w 0x246c21086051162 0x225c15780290036 0x36a421043b18752 0x1cc44c68df5076b) (w 0x7cc0fb82e7021a 0xabc05889211162 0xec446f83a9112e 0x1ca43608ff8821b))))) (q (q (q (q (w 0xb9e631839f02aa 0x1e343ce89890301 0x263443b8af10e62 0x26d438382250e16) (w 0x824173824d1d3a 0x245463188711226 0x246c19187e9055e 0x181408688df1242)) (q (w 0xa400d80b10842 0xed41d883ad0b66 0x4361d488971162 0x1c2c4f489c71525) (w 0x38e439481818532 0x82408682ef0602 0x225c1d888df076a 0x245445882af0752))) (q (q (w 0x6c48d84210c0a 0x8240c0410d8052 0x22c4210860518c2 0x1b342a7418185de) (w 0x318c3988779132e 0x118a173c0b11242 0x66c0ce829b18ee 0xb9c370898d147e)) (q (w 0x180423488490d0a 0xadc3f4890118c2 0x21c40c082b10576 0xa41c38c6311e6) (w 0x2c4490801b1236 0x22c4104810d02c2 0xb9e762817e8303 0x22c419b833d0692)))) (q (q (q (w 0x2482191c01b1236 0xd241e343a988b6 0xeb61048725066e 0xf1c6818cb11389) (w 0x14cc4148e1108e2 0xeb43c1854f0aa2 0x11a42fe83a90bb6 0xbbc0c088df0c02)) (q (w 0x2484210891518c6 0xa400d891b0162 0x606458810d02c2 0x240440483531745) (w 0x2f1441440af815e 0x1804234854f0a66 0x2c44908c630f06 0x584014801b1236))) (q (q (w 0x2bc45843a9821a 0xaec3948298815f 0x22c410480af0fd2 0x3fdc58f40af9436) (w 0x318c46f80af1052 0x1cec05889210842 0x38b442440af8752 0x246a1d6cc63066a)) (q (w 0x291a173c01b05ce 0xb9c5d18599039a 0xc8c48083ad0676 0x22c4104801b1236) (w 0x9346ee829a85cf 0xb9c3f486bd0742 0x286c3758725015e 0x22c410480290752))))))) (q (q (q (q (q (q (w 0xb9e2168462815f 0x181453e8181015d 0x216c64740af8842 0x43405881611aaa) (w 0x2bc44b801b1236 0x3364446401b8052 0xa2464785cf1156 0x223c5f686a51892)) (q (w 0x19b4339862d0692 0x1df43bd8a6712fa 0x152a014c8bb0b16 0xa645d8029184a) (w 0x22da057c08d1fbd 0x2efa058c8bf156a 0x1d9c26b84af0c12 0xf241208e9c821b))) (q (q (w 0x155c2c341618796 0xb446ed41818cae 0x2ec45de87548647 0x39e426b83d70922) (w 0x1de43468a3f141e 0x2a1a1d4c3ef0aa2 0x8bc00c8279063e 0x4f41e080d10276)) (q (w 0x1b243be422f833a 0x28ba18fc0ad0aa2 0x1e1a1d6c47b08fe 0x8645f98c2902de) (w 0xec41318f2e8763 0xd1a1d8c21917e6 0x195413843418682 0x253451b8d06876b)))) (q (q (q (w 0x116e683894c8843 0x214c48581b11b8d 0x17340438155085a 0x116c4d98265181a) (w 0xb3c3f88aa5127a 0x171c22d44218842 0x3a2412d82a5051a 0x2a94330891b0842)) (q (w 0xbf41d8865b0cbe 0xec41a083b511d2 0x97e132825e8683 0x30745ea43418682) (w 0x8be11783bc8763 0x2ba2210c4f51491 0xe741a182ad00e2 0x97e12f83410732))) (q (q (w 0xd0646b83551185 0x22f442a813f16a5 0x116e28a8bea8687 0x4b2238c61b0735) (w 0x178c52e447b8596 0xaf414a447f83e2 0x12461fd8586852b 0xe6225ac2d1184d)) (q (w 0x18942ad86a50b7e 0x125a288c6570c2e 0x145626d84dd0956 0x31ea2adc53f1785) (w 0xe3454b459999a6 0x3ee41df45b59392 0x16d41c583930bb7 0x1a404245b58136))))) (q (q (q (q (w 0x1d3c02b84328bfb 0x24c12a81988d27 0xe341d283a306a2 0x28fc1df83c108c6) (w 0x1ebc3d2873b0dd6 0x13c0e842558be6 0x289404280c9018e 0x26b42f943a38a7e)) (q (w 0x5b42ca8cae874b 0xb8463d46bd801e 0xcac79146c185b6 0x12c32981510296) (w 0x134c79046c98256 0x2d0c27f8a928d9b 0x204c3668fc1027e 0x134c24c83e70d92))) (q (q (w 0x175c4a685dd1262 0x38c2364c10702aa 0x345c5878691088a 0x100c370848d0ef2) (w 0x23ec3e28b1b1642 0x4fc2788173125e 0x2c346638ea48db7 0x1c1e498853907ce)) (q (w 0x12a429a8e1b1219 0x24bc47d86910e0e 0x111448e813f02e6 0x228c1328d828e2b) (w 0x3c242398e2d129a 0x1c547558ed3121a 0x1de40ce8b0f010e 0x13643b88a0f0dd6)))) (q (q (q (w 0x1b6c0aa8521091a 0x4fc49881110a72 0x63236dc91d09e2 0x1b6c4098715838e) (w 0xf9c2628f0910aa 0x33bc7558a4b086a 0x1b6e49885391da6 0xefc15d872d1145)) (q (w 0x1a6c475875f0e76 0x2345bb81c908c6 0x255438a87f3031a 0x136238aced31d56) (w 0x342c0888729964e 0x123438a874b9026 0x247409f86db10aa 0xf9c262890d085a))) (q (q (w 0x33bc7558a4b086a 0x1b6e49885391da6 0x15045b447078e0e 0x1b6e36d87071262) (w 0x1b6c49885410a41 0x1b6e29f8d7c8a83 0x147c383cadb0d4d 0x53a38ac53f181e)) (q (w 0x43c7cf479d8096 0x1e742f788130f5e 0x3534196890d08e6 0x194c54a86a70c96) (w 0x2534364818309ca 0x10dc2e285cf0bae 0x2154083813f154a 0x303c3c2852302aa)))))) (q (q (q (q (q (w 0x147c38a849909a6 0x1c5432e8ea50a7e 0xabc12a8c788307 0x23404d88a30552) (w 0x28fc231808710aa 0x11cc6a685ef0f4a 0x156c2e785c1129a 0x19743298a950d52)) (q (w 0x4fc49788fb1102 0x2434216853f11aa 0x9560c184d31d4a 0xd0c2a88655096d) (w 0x1d7c51f86eb0ef2 0x10de48e813f08c6 0x1d2c364c1c719b9 0x23421b4715827e))) (q (q (w 0x14fc08387150fe6 0x3bc246891d121a 0x15041ee84a701d2 0x10b412a88551566) (w 0x156c4a641078306 0x2434083843788e6 0xfbc7e841079d4a 0x194432a893f117a)) (q (w 0x86c45e4541827e 0xfbc08f82ad127e 0x1aa459e8b430b82 0x26c4518541096e) (w 0x4fc21b875b010e 0x3a94486842d0a7e 0x2f0c4a64437923a 0x147421b88548a83)))) (q (q (q (w 0x60c12a810702aa 0x11cc5e188d2820f 0x150a0c1c53f1d4a 0xf8421a8aff0aba) (w 0x60e0c188c684ab 0x10de02c824513a1 0x3d0477b83631329 0x6d41e588c28e2b)) (q (w 0x4b47638fe10342 0x1d2e46388cd1716 0x26c156c2ad0259 0xabc11c83a5010e) (w 0x20f421685c10e96 0x5945638c8711a6 0x130c32285cf0bae 0x231c35386a9189e))) (q (q (w 0x2d7412a83e70306 0x1a2c466853f1d4a 0x3a40a74183820e 0xe0432984a701de) (w 0xf741ed805314d2 0x71c239871481df 0x6440c68083118e 0x64641e81b51e56)) (q (w 0x3d92322c7151e55 0x1ef45a18f3d0216 0x12dc095814e8e2b 0x1c54463474b89d2) (w 0x12c3a58d010096 0x6d40c8815513da 0x230a0c8c3db107a 0x14fc5ae819118be))))) (q (q (q (q (w 0x1a2c75285d711a6 0xcb424a862d020e 0x60c1ee864b065e 0x43c77388c68323) (w 0x9c47bd88a9025a 0x34043224715835e 0x1ac38a88c30c8b 0x3bdc29f8ea516ba)) (q (w 0x1912035cf41035e 0x191641e8f41035e 0x22a479e835b1b19 0x191446182710396) (w 0x234c77b81af00d6 0x18b4083868b0bae 0x192c197883d1e56 0x60c75283dd092a))) (q (q (w 0x233a035c1911e82 0x373440e83ef0ca2 0x175c46984730ca6 0x231c7a0868b1d4a) (w 0x41c345849500d6 0x6d44614191907a 0x20f41f78b2b1fa2 0x194c46788a91b9a)) (q (w 0x3bc1c086510caa 0x321c46384730322 0x2d74466806b0c86 0x175c469853f0306) (w 0x41c3458ea5092a 0x704617406b9aae 0x16c3c141078d4a 0x60e04d82bd0916)))) (q (q (q (w 0x6461a9810f14a5 0x1bd2322c42d1fe5 0x220404d805b0ebe 0x1bd609f892f11f6) (w 0x99415482391365 0xd5458889c68e2b 0x7dc0f98a9c8e97 0x175c761830a8f6f)) (q (w 0x2caa083c1070382 0xc940b041c19272 0x9344e447bf8792 0x1f161cd839902aa) (w 0x1f120c4c1630311 0xaf47e547c5857a 0x18b44c847e988e6 0x20265e18ce90a52))) (q (q (w 0x20a630586131075 0x61a41dc4731325 0x177420f40c18182 0x61e1bc8ce30c86) (w 0x82404d896d1c15 0x216e1a9833a883f 0xaec04589f914d9 0x1e5c3e18dc490e3)) (q (w 0x225e0e680cc8f2f 0x228608f8fa716a5 0x22c62918a990a4d 0x93a466cc571221) (w 0xb2c3e4424f92c6 0xbf410882a51227 0xfbc0d78fa4922b 0x213c0d7880c922f)))))))) (q (q (q (q (q (w 0x25ce78a881692db 0x260642982bd1085 0x23ba4c1cbc710a5 0x242a4c4c951057a) (w 0x290c6dc49ad98e6 0x26c42749b79c5a 0x27865ff81ce93b3 0x250a4f6c2650b8d)) (q (w 0x9fa4fcc8cf0d0e 0x29fc6cf4a23881a 0x16fc0c04a378476 0x8542cf8c270b0e) (w 0x44c26d4215960e 0x36546c3459f89e2 0x29a43ce4a438732 0x130c3e8437386e6))) (q (q (w 0x3bd252fcbcf15f2 0x5543f98f0916f2 0x2f845da839b05ae 0x297c2668a250d42) (w 0x2a544c78e3b07de 0x3914199865f0cc2 0x29967528eab027e 0x1fcc536c9eb1de9)) (q (w 0x2ed41cd82d702aa 0x133451286a117c2 0x3a947558e450a52 0x2a065c8889094ef) (w 0xd543ce8ab109fe 0x29343c28ef51066 0x28ec03b815502d6 0x2cbc197839b07ce)))) (q (q (q (w 0x139426f84a3065a 0x297c616855f0986 0x38ec53b8bcf15f2 0x3a94755813f1c8a) (w 0xcbe53288bd12a6 0x2ed4261c2d118f5 0x157e51286a11922 0x157c2a18b990fa1)) (q (w 0x194c33a86410c86 0x3a947558e45065e 0x18042f184c2865f 0x22f2261c5a318a2) (w 0x2a4455883ef0b3e 0x19447e9898f0caa 0x1cec5078f8704b6 0x1a043c187790692))) (q (q (w 0x130c23489630a9e 0x168c2948ea51c76 0x20cc0df8e45144a 0x3aac5af8a4d0a7e) (w 0xfbc4d08ab08987 0x2a444c78a6586f2 0x258c3288fe30d02 0x190c5af8a4d08d2)) (q (w 0x28942d18655117a 0x299253bceab1c8a 0x1a044c78a9108ea 0x2d7c52686511fc6) (w 0x168c32a88bd0c86 0x29967558e45144a 0x2ac43c1835312e9 0x29942748a690a9a))))) (q (q (q (q (w 0x180415782d70fe6 0x14a432a88bd14ee 0x391451285a30a76 0x293429f8833037e) (w 0x130a4baceab16be 0x391475589750abe 0xcbc75586a71d4a 0x3aac19786a68987)) (q (w 0xd545c88b6c8abf 0x23471d497589de 0x3dd43f98ef50686 0x1bac7228a250cc6) (w 0x3aa4277854d0f06 0x157c29484c312a6 0x29b2532c13f1d56 0x3324185839b02aa))) (q (q (w 0xbd43f98e3b0876 0xb442d382630c02 0x14ec2948c7b162a 0x359c09f8537144a) (w 0x130c7228ea50abe 0x1c6c2a64a6d9d56 0x2a6c27f86cd0672 0xc9c70f879d1562)) (q (w 0x14641cd8cb505de 0x3bd453283f909ce 0x289429484c312a6 0x3914752855f027e) (w 0x333453688bd1d56 0x98c1278cc90f0a 0x3a94722855f191e 0x14ec64782630876)))) (q (q (w 0x1b367558ea50abe 0x277438dcf090a9d 0xd541e0873914cb 0xabc16a82d7149a) (w 0x14a44a988bd0d9a 0x1b362af84c3027e 0x2cb41a48f4f1025 0xb442b083c11ada)) (q (w 0x39143528d67055e 0x8641da8a4d065e 0x1e0c39d865f01ee 0x13bc2a6877b12fa) (w 0x3a943668333152a 0x157c29484c312a6 0x197c13f1d56 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1522279351851835399),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,14362787926),(16,1139540460647653546),(20,344405636910452255815638758107503613640758),(33,9335137998015013806255),(40,4888595568657767060404891605606545),(44,1139543212648169648),(45,71946493676246668789299004826024402958),(53,1139543759115231370),(60,1117024664419754118),(87,24181431311140196295327761),(88,931005871429744064899861381174),(90,8296213649545309759541139105619982),(96,8117508742071639507089),(104,708186330525489717430808944659),(108,465561775529117575319551556915063255744546),(112,1139539912099848367),(113,534854176828936409132123234440),(119,75264561522079068555911321),(121,67962582249264943892357097775792627729),(123,1117019163707097209),(127,64383048328715367900954771),(131,42041744291712203924482239765819818031),(134,15054083459546891345990),(145,122406174417886809864421391),(146,1135033562417520711),(150,1425454),(153,7896075758342134489233),(154,544986136809275417),(159,16241279009),(160,16980541549),(162,1085494517749383337),(163,106115422871725),(176,1026926829993549984),(180,133051108442145),(191,117659959230487),(192,1053969871657287846),(193,18777373909227147820519006505472884767),(195,76473745627647473740062873),(196,6899802945829347680396),(200,19647073926776208520060942),(209,1134992876326101017),(219,6862891440529069260833),(221,85771571175457),(222,10470162465),(224,7121285480150742540412),(226,9335174030111171674190),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,136905037275306),(243,2535581006945118537536781135765518),(244,14905419600110310195234),(245,92918531571846),(246,9298240006262598221958),(247,1135012669683376192),(254,194621209395299),(258,11437526317883373985814),(261,2089335797133173826439968242941962),(262,5792971277609987088524),(263,10847144907794660253702),(264,1085468127255675049),(266,72846303919362302492926121),(271,1035927981531660455),(272,1035927981128999046),(273,1035927981531652239),(277,76473745411448850015985837),(279,239478555724302879372056982676053456799775627191435274),(281,76473487400254785128300658),(283,1139547061408858297),(287,128104850071694),(295,1085492869354692784),(297,2170465435547780508135207559380998),(298,1139543762404081869),(299,13872496542212319518776),(300,10994736881380184383498),(303,1080966727188471920),(309,837765199746654346),(310,8929278091647650201771),(311,1053937981860438154),(312,16644579511),(317,212523165492200682788326650029407069528578917757329434),(319,297137347494716231541116469282),(325,515044717463179285298995609736),(329,3288653839),(330,11142342363015744405542),(334,106114483167377),(335,2271889873848535090615370587144226),(337,1139547611030438069),(342,93469629595694),(345,14508844018487257410486286),(371,1504313881341321230),(372,8855301948225745174700),(374,72846304045474636931391657),(376,111234163051846606950498321),(378,1085492868750647441),(379,11437499272096421175318),(381,11289920815357093109778),(386,136347495440417),(388,837769598330101906),(389,1089971177462849682),(390,6678442016945235763340),(397,100059920646177),(398,62476231120297846563851675032787419202),(399,26599319726764010812588044),(401,1085463728806281351),(407,8929309627840359424114),(415,626472924439766858985140256943),(416,9150449853946866901047),(417,10552627581334896435214),(434,1117024663345430617),(436,131953878524016),(437,136351925076083),(438,1053959970750283865),(440,13097638680886774136866),(441,5050884553629813284674793236496519),(465,344403642804797162252975885907362516680842),(466,34156139261164601313984526),(468,155185874911461141000776386106220859359255),(470,14315123807346273828881),(472,76473708765688922161750188),(474,1581239),(477,102815746990219),(492,14794739153262386675778),(495,16175112385),(497,2434166482744992868098160277864488),(505,9335137971074227364009),(506,12027736546106405347334),(507,12027736550504451858438),(522,1089987120515678387),(524,7416487435122425118868),(527,255045269985458178479815516191),(528,36573216092080926179401742),(537,1486246156249423882),(539,1139543212648169641),(545,13245271208861257801798),(548,1116992773347090489),(550,71031291808897980798419078),(551,14094540954),(555,435806883542358030672054009992),(557,139102583742621),(558,130302598029450),(566,1139536064144801946),(568,134706483388570),(573,132503030833198),(575,9335169526511208628397),(577,72845344589573134576918664),(579,139104060121269),(580,16107839632),(581,1585329197416046624),(584,8560329705973458714759),(585,19109680895795185690677187267669344262),(586,16980476061),(587,1522279351851835410),(602,1085494515534741673),(603,1117025762857664601),(605,16617236399593237087901235419493253126),(609,9187568552324036419698),(612,76473487292155195501846575),(613,977380085656101010),(616,134702188167317),(636,15052993573043099418649),(638,1585329197415661585),(640,14362820694),(641,1121521666105204940),(646,12886179873),(648,139104530227387),(649,136354006220952),(650,103375628089502813068115986),(661,15053106169082238533698),(666,307039356319737415769300418588),(668,125359158263965),(670,9298249013467222294733),(672,9335142501614237925488),(673,1089992070465749194),(675,3394561215127013769238),(681,111229846392185101606518864),(683,16242262243),(685,139104396075165),(686,1859799),(687,8929309627843245105266),(688,130307833077937),(691,206716307021912),(693,16175112400),(703,42041744306579876955541074032083730606),(706,109413622153383),(712,2454431560583041301546289728946210),(714,14161502355),(715,13282160193960348811304),(716,41377130217061116285878842228112162930),(717,573056277536748356194017755358364885770287),(719,1540278906014588953),(725,1117024664621465800),(726,1117024664621465768),(727,623996742093032377854448730280),(728,1117024664621220008),(730,23878683279857277890461727),(744,136902150955161),(745,12886081569),(746,307042076882487431396084695084),(748,132506923581645),(749,19647258394216945615585294),(755,1080994218401956012),(756,126449676247070),(757,1135039063399170220),(764,1139547611097038878),(766,918828892453724301),(774,93696068076206599713513494),(775,626472622208528154501192302766),(782,9335137998015148269772),(788,76171292834334577591214234),(794,2515308503280075497729613917339700),(796,307044495029234019142147137554),(802,1058448728514207819),(803,599221316474133020535635976306),(804,16912072763),(805,1117027414004367540),(806,1135041812513849524),(830,76473745654662473696542925),(831,616568194240501072015941640328),(839,1751968432419323962),(841,1751976678219415627),(846,1089933789302071357),(853,2515301073221988146218706173182010),(854,14351864145614343323654),(855,36573843362457421347078166),(856,14499438098204019736582),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,15705006227),(863,1445717610041311280),(864,8929309605300572397682),(865,3547451),(866,626472622208284932630570762413),(868,65289410557456870878118033),(869,3514641),(870,8929309627840694968434),(872,3350805),(873,132506721067057),(874,3449113),(875,3514649),(876,3547417),(877,139101778436253),(878,163425615864559321056148537350),(879,3416349),(880,3383583),(884,9298028306845622304814),(885,3547423),(886,14647165183078376472610),(887,62871559003796005113151628),(888,1139547609419481166),(889,1783493629810917434),(890,329429887464653593155921912945421123444767),(891,869297544769192109),(892,864771402066083873),(894,3350823),(895,3186987),(897,626472924403030995175344578713),(898,1103511113872875695),(899,9335142493367498858642),(900,128657223270486),(902,3481903),(904,34155991687194967395319822),(905,3186995),(906,1058448728514699406),(908,1585333595462172697),(909,12987597778173836361760),(910,1085497268072161425),(911,16106790929),(914,3547447),(915,3383611),(916,3247018815225808027670),(917,13872496542762075086873),(918,129205167055005),(919,80273610948675),(925,3547457),(926,3187043),(927,1089988771796639931),(928,3187015),(929,14647165200672710262850),(930,3252579),(931,14942313105852063088706),(932,15052993570294320398402),(933,36572404367797585294180384),(935,3187019),(937,76171182131347189529133243),(939,129205167038618),(941,24181431311140196295327758),(942,3514703),(944,3187027),(946,1824020526885658642),(948,13208413754460270772294),(949,14765211723),(951,7453178208505624264726),(953,1085494517279621265),(954,58337017233056073467043871),(955,80273610948638),(959,3023201),(960,1035908187906162790),(962,1089951383434608754),(963,1080944184179867760),(964,702641815480746012),(965,747792257178849425033580109862),(967,8670811988390866796691),(968,2941263),(969,31435871654542306642878486),(971,130568453148416927244681254),(972,8929278091646307811466),(974,65289410679054060817121415),(975,111526358554691710335696904),(977,1116972981198831736),(980,513457640211603495),(981,1053922586415644778),(984,76473450263543670596026540),(985,1819518576525467666),(986,15369502753),(987,8929066405423203303538),(989,4169360520860974448654),(990,396360199998488593),(991,1026926829926441120),(994,463043376060961994285355622414),(995,9150404801458388541468),(996,1026919683100868776),(997,11806208973589243494429),(998,1053937981860438171),(999,3416445),(1000,8929278094948869767372),(1001,3394592766715301666838),(1003,1135043461780512846),(1005,34156139261156903793066016),(1006,136126074233601554334350604022784301588486),(1012,76468727410606062107484192),(1013,8855504605810728960144),(1022,963872585039945786),(1023,111229846392136172734906443),(1028,76473450479681262095630368),(1029,1053941280395296874),(1037,282270278373146871828672757766),(1038,391857152744218649),(1044,4464630027627306311705),(1053,36574175471417386980343833),(1054,16241868830),(1069,11437274089914821189654),(1070,10551893412126692425745),(1072,819735405792378934),(1074,837749804301860922),(1076,864771402066083904),(1077,23879015370781403396653070),(1079,80273610948686),(1080,19647110815764054913835025),(1081,963869287847886934),(1083,123617277192009961460531234),(1085,1292595222710714416),(1087,106394770402078996147396640),(1089,299615645461891771489036132384),(1091,596758433233301074223644999712),(1093,1135006073687965820),(1095,1139544862251368620),(1096,10551785325185745502233),(1098,96722736381154319414001696),(1099,62871263855890825760309384),(1100,55497419007051623021921723318199173186),(1101,37887480728195765903539943364824760456),(1102,13556752411),(1103,139104597450925),(1104,26297162157928485549760526),(1106,1089973926443040902),(1107,1540278906819895321),(1112,1135019269840666778),(1124,1117010367815032890),(1126,100954603655337670183878670),(1161,72846193157825370428661928),(1162,596756014607177867081553363110),(1163,31133086873890275574669337),(1170,1035926881885814886),(1180,7121285487298574753916),(1196,13429788191944845393964),(1197,1080969473349263407),(1198,1504264403250921542),(1199,129207784300683),(1200,12885540897),(1201,125359158403281),(1202,11142342353119804121105),(1203,3383655),(1204,2629919),(1205,299601136580997818180438376462),(1206,126454038577185),(1207,1117019161626460249),(1208,3088695),(1209,138554706690072),(1210,5131994359914374254155182683447322),(1211,2941215),(1212,1292568830941724704),(1213,12550815771),(1214,3449209),(1215,9335174027361922941128),(1216,1080969466973904926),(1217,72539534142020416805535774),(1218,4103505916690493054526937070523963172245274690),(1219,36574286196933771584536624),(1220,9298239982621621100591),(1221,1026940026482163865),(1222,3383599),(1223,133056612319334),(1224,4464634533977927385120),(1225,36574175471417936736157721),(1226,4464634531778367258656),(1227,1585315452715278367),(1228,13872496542763753201752),(1229,4464634540574997348384),(1230,7121240442505469853848),(1231,8855301946026721869968),(1232,3210093795282921119769),(1233,36573843430029008950460454),(1234,12322934004626561294410),(1235,131951059673118),(1236,3481959),(1237,1026940026280878283),(1238,1080969468920078383),(1239,1589837196700614712),(1240,2515288693821595256373964144181282),(1241,1058448728514674830),(1242,11142297321521979711530),(1243,23879015370789649801011222),(1244,71635164107590728847581198),(1245,133603213631658),(1246,11806425149669892284448),(1247,1292558934397468686),(1248,1058439924568932382),(1249,124523824041323385426673696),(1250,1094477525801844870),(1251,11437526296992653131814),(1252,14508844018487257410519054),(1253,11179569179656989171726),(1254,1288059732078305294),(1255,139104596893867),(1256,1139543212648366288),(1257,1139543212648317130),(1258,19647258394216945615552526),(1259,279798327561762288056119066655),(1260,1035883994690215951),(1261,6752269527285920596103),(1262,3514721),(1263,2892097),(1264,76473708517954653873438864),(1265,3481935),(1266,1085473625417785504),(1267,2744623),(1268,3449143),(1269,3394556711527386398737),(1270,1062978719843836079),(1271,3394561233270834855965),(1272,1134987379708313724),(1273,4169450597799847788561),(1274,1139531664957218976),(1275,3394597262067920928800),(1276,138553901662310),(1277,3383607),(1278,36574286084320138514333728),(1279,11843201539279130247199),(1280,19647073926779507122053142),(1281,2810167),(1282,195611453197918226425913270294),(1283,16980418780),(1284,3449175),(1285,2810143),(1286,26599578080260235488083990),(1287,3383639),(1288,3088727),(1289,2547999),(1290,136905438937190),(1291,1292563332980850710),(1292,963870386218524806),(1293,3547439),(1294,139104597344456),(1295,2810191),(1296,106114617548960),(1297,297137347494756763937762803746),(1298,139103523545288),(1299,1116992769119412278),(1300,1117010367546597430),(1301,2892119),(1302,3514655),(1303,14315123807345938333762),(1304,9334921798841869369497),(1305,2072805),(1306,2892079),(1307,68915671633577930871070874),(1308,1062978718233223343),(1309,132504104665263),(1310,19647258394225192422604814),(1311,3383631),(1312,10588822942266880737311),(1313,1139522318705795242),(1314,2941271),(1315,132504104575136),(1316,26599578080260235488075790),(1317,1026931779137937562),(1318,133056612008000),(1319,8929061886975671803965),(1320,13208413754460270542886),(1321,19647110820264355939139598),(1322,13577943111084603473968),(1323,116560246309013),(1324,842269899086766219),(1325,14508844000472858901004302),(1326,9150670557827942449320),(1327,76473598085225029660541142),(1328,1035930179346415643),(1329,9150548929847785488473),(1330,15828396365525107310624),(1331,3481969),(1332,1121521666105114777),(1333,117570471175457090184601610),(1335,842261651407437968),(1336,1035929631336022183),(1337,68916704763853643288092822),(1338,1026938926702100680),(1340,12549775403),(1341,65289669010057027776749704),(1342,7651246166),(1343,102816753819802),(1344,42041297796418855789452766323432177689),(1345,16624574905800796888285198),(1346,1116958680366063631),(1347,2028404384168011861222355525255174),(1348,1693419988129865753),(1349,1135043453391888414),(1350,8053899350),(1351,9150639008432972570679),(1352,16711041110),(1353,8053997654),(1354,7651115062),(1355,19647258394225192691040270),(1357,1116998270905163831),(1358,73146911993221933660700786),(1359,972895731106103367),(1360,8053768270),(1361,13208332681418425950255),(1362,16242229475),(1363,139096073543773),(1364,129207784136843),(1366,129207783759915),(1367,1085497266260017296),(1368,133056611680280),(1369,139102315061402),(1371,1139543212648317098),(1372,9335169526511544508630),(1373,1058448728581857422),(1374,9335137998014611366099),(1375,864757652734271518),(1376,16710811702),(1377,2040035),(1378,74962403921718345767469234),(1379,1139536064144818376),(1380,118211057508499),(1381,1117027414004408500),(1382,279794095952431733781381193750),(1383,19647258430258388293386262),(1384,68916704763853643288092819),(1385,120960373448851),(1386,118211057238167),(1387,16980476021),(1388,133605428011155),(1389,1103514963975757970),(1390,299615645461891771488432029721),(1391,34155069322960886986653713),(1392,13577943169909817737264),(1393,1085497268072218825),(1394,282280555201983913344918634514),(1395,1612416766616289350),(1397,106114617442449),(1398,5030631862445675805811126671048840),(1399,133605092835482),(1400,3449191),(1401,74962293209726508034818248),(1402,134704738697353),(1403,15906463915),(1404,128657626120396),(1405,13872496542762007986201),(1406,15237366406848918536209),(1407,139103993348301),(1408,9150454355355659141272),(1409,8486322025807343861928),(1410,1094477526070542490),(1412,1585329197147226129),(1413,12483190862),(1414,139103993176218),(1415,1585317652208025625),(1417,6715398548333900587023),(1418,1089973926376145066),(1419,26599578134303431016529942),(1420,157786093322272),(1421,10551929440923711389721),(1422,16926990841650492131688462),(1423,11806479192865420607517),(1424,26599578134303431016529945),(1425,16980533461),(1426,4169378540207890579470),(1428,3247018814125625311254),(1429,106115221397657),(1431,134702725243050),(1432,157785824821280),(1433,3246987262537337356302),(1434,9335169523761758757043),(1435,10551803340134145040406),(1436,123616834470152191827386402),(1437,9150620994039631102016),(1438,3246987288378746650656),(1439,1292563883072307222),(1440,26599578134303431016497166),(1441,3246987262537337356310),(1442,1657386792527921231),(1443,26599578080272879938953242),(1444,121509659500722),(1445,8966176068551893532811),(1446,1585333594590093344),(1447,40212879281571180919325734689263722610),(1448,96718234826095207838384153),(1449,10551929453568162258958),(1450,129206173646947),(1451,139104530301141),(1452,36574175493948582075686982),(1453,3514711),(1454,139103993299117),(1455,139104932995265),(1456,1085481872358973600),(1457,4169450606598021529670),(1458,36574175493948580800577606),(1459,1657386792527716400),(1461,15906521293),(1462,10551929453568162258970),(1463,139104932823221),(1464,1441187618913452057),(1465,184174372323360),(1466,3394561240968422752270),(1467,414374601393692689),(1468,24181431293125797785845777),(1469,126456722931745),(1470,115462278439051),(1471,11437373169657520209951),(1472,106115221397649),(1474,120960373383315),(1475,7121285473553404272764),(1476,27808540869936850198061082),(1477,792729753094414482),(1478,1053940729431351434),(1479,36573216146123571549315086),(1480,10589570629969407311928),(1481,15201256648396795215928),(1482,12655605966224877092920),(1483,1020120928945452853645913292880),(1485,3394556734617197617166),(1486,14764564507),(1487,34154552728566677006180377),(1488,14764630091),(1490,1116971880478531599),(1491,139104530301109),(1492,827042477460455760500823244872),(1493,931039717331005828323848421448),(1494,8892393618398818992328),(1495,132504104468625),(1497,132506990485703),(1498,132506990485680),(1499,74054676273597726984421512),(1500,2908499),(1501,1504253408134668358),(1502,8296332496021207130562548075782162),(1504,819754099772031030),(1505,139104396075228),(1506,12550815901),(1507,4169450606598625550368),(1508,1585333595127021600),(1510,1080994218401956011),(1511,139104395952333),(1512,139104060334283),(1513,1094492920508293259),(1514,76473708765688922161709228),(1515,129207381745803),(1516,14206428078128464511811598),(1517,139104060473544),(1518,4169432585602442068000),(1519,4169432583401338306577),(1520,136355885252787),(1521,16926990841650492131713038),(1522,1053954476615360666),(1523,139104530170037),(1524,72846340947973834312122568),(1525,1139543760994525341),(1527,12953518129),(1528,4169432583403485921312),(1530,102816082509963),(1531,1058448728716075162),(1532,102266796220470),(1533,100059182391311),(1535,1139547057717362845),(1536,11806479223652350337056),(1537,117269494144196338226946082),(1538,122105197422654854925770786),(1539,100059182276633),(1540,12550750365),(1541,792729753027223687),(1542,129205167055002),(1543,14765605011),(1544,1116998272919207993),(1545,133603213615274),(1546,3246987288378746339342),(1547,869287647553724561),(1548,106115020095641),(1549,106114483224721),(1550,1139542662825058485),(1552,139102986313901),(1553,15532703509397612847191),(1554,100063142092854),(1555,1040428282691272873),(1556,12550750355),(1557,869296444452053046),(1558,136355885244596),(1559,1103514961828012178),(1560,128457039213589584102948912),(1561,12886147105),(1562,1950085030084952078),(1563,98416425255046),(1564,8929093428119875035250),(1565,788210208669253766),(1566,1134975278972657679),(1567,8855274904080005603375),(1568,11031603344631304355874),(1569,132504104665261),(1570,1445686270402904102),(1571,1089988771125354635),(1573,1089992620221554834),(1574,9335147001364501561498),(1575,16980287642),(1577,129207784546474),(1578,9664061455),(1579,12322888959833724805134),(1580,13577312602188029493265),(1581,4169360520861242884110),(1582,12617969311018801094687),(1583,106115020071065),(1585,14362001441),(1586,102265051004955),(1587,1080966175620202523),(1588,1585335794216992797),(1589,1085496717980688557),(1590,62871226962395530910769183),(1591,26296202859679909463449614),(1592,1504264403250921486),(1594,105557411618831),(1596,8929021365024385925136),(1597,1089970077414260850),(1598,1585406172893675552),(1599,11843949168155032944672),(1600,8412584591307564245127),(1601,73147133340642768407642226),(1602,68915892971992665942253714),(1603,1089973376486047912),(1604,8412526042313250930856),(1605,98967590600734),(1606,842269899086971035),(1607,102816149790890),(1609,1139547061408850093),(1610,1139547061408858292),(1611,864790096045736000),(1612,5350195369497797992497),(1613,105565397917760),(1614,1035945574924869696),(1615,8375664084311025746090),(1616,184174103887904),(1618,1139539913509134509),(1619,1139539913509036205),(1620,102816753819818),(1621,26297162157915291007500302),(1622,1139543212648366256),(1623,128656954572938),(1624,9187505475537685807239),(1626,8929066406522781909138),(1628,139104933011692),(1629,819711762869313590),(1630,8486321976872633163830),(1631,76473413397078220452782240),(1632,76473561182699992212930731),(1633,9003105606939358675099),(1634,1058470170803527855),(1636,13557522579),(1637,788223404620783751),(1638,96768768532615),(1639,136902151110825),(1640,129207381500043),(1642,1053944579802652841),(1643,13577348635934797389872),(1644,111225640025577860217970735),(1645,1085466478122246174),(1647,26599578134329822517215302),(1648,1139532212565377168),(1649,139104932954293),(1651,65288783476259049662759048),(1652,139104597450987),(1653,188022327369750),(1655,120960373448861),(1656,1117024664621359272),(1657,255041945181199821217651351566),(1658,16912957470),(1659,9150404799260976144438),(1660,1117024664621293736),(1661,136349643120727),(1663,83571004612638),(1665,136353804386393),(1666,117657945448526),(1668,134700644655253),(1669,1089954680358510679),(1670,215418191336774992334095114254),(1671,138550948593688),(1672,1085473625149415454),(1673,15503081502),(1674,10335526995),(1676,131953609809974),(1677,7121262966551994310710),(1679,1139532213973860380),(1680,1585329197147611168),(1681,139104395788469),(1682,100059182276625),(1683,1139543762806513837),(1684,106114214731921),(1685,9150454355355390812312),(1686,1134992876326101023),(1687,102265051635847),(1688,138548129792081),(1689,16107307089),(1690,9187577559522083152025),(1691,130305752514731),(1692,11142698173774585741350),(1693,138550947733519),(1694,108202698242195238399959087),(1695,96768768458791),(1696,96768767614991),(1697,16912375838),(1698,1135033558256771143),(1699,16106790942),(1700,9298276032309361516649),(1701,76473450479738993033724076),(1702,9150675058121249792105),(1703,8412584591307564245134),(1704,126456320385126),(1705,1062978719844114587),(1706,129205167063215),(1708,995384038738034832),(1709,133053793386560),(1710,12550594707),(1711,1053945129088696492),(1712,6641625096038660710431),(1713,133056343523430),(1714,139104395952301),(1715,1139547061408899245),(1716,124806650757288),(1717,12550815787),(1718,8412557571359201657000),(1719,1026919682631073959),(1720,1089950282312196177),(1721,819684821075894287),(1722,8670866033785418596487),(1723,136902151102633),(1724,13872496542763753201720),(1725,123615100178952994481725446),(1726,120959836577949),(1727,102816284008587),(1728,129206710657163),(1730,8670811983992216232071),(1731,139102986346675),(1732,18777373889420711876228171802628988962),(1733,2398328957001978265617),(1735,869290946692645017),(1736,9298240006267967250602),(1737,1080943078694838302),(1738,121509659500714),(1739,1360166255524700202),(1740,1040437628540108969),(1741,4464580488031405129753),(1742,1080925486374445071),(1743,1026919682631098536),(1744,1116998272918601785),(1745,1035927975088218151),(1746,15704998003),(1747,31131869222130632009891854),(1749,138555110080632),(1750,2744631),(1752,24181431311148993462222862),(1753,9150620988537844391975),(1754,1094476967924981783),(1755,34155548960833047976206358),(1756,12322780866295170981919),(1757,100949106358957323512569887),(1758,11437373169657520111647),(1759,3367548648892260790728930442054176270729756678),(1760,136902151151776),(1761,13208395741161340067878),(1765,11806425149670160719904),(1766,133055269781590),(1767,26296202859679909463449626),(1768,968367938397724810),(1769,23878056036510077672480790),(1770,4868154675222150126325130835787806),(1771,16242262141),(1772,9335137998013805895825),(1777,14942425704639981224002),(1778,1441218405574606873),(1781,747805852612901954708832616486),(1785,123617129618052973334986786),(1791,1090001416717254861),(1793,1950089428668399654),(1797,108202661326189092844003375),(1798,1292624905967648790),(1803,15237406969485557424159),(1804,1058448728514478119),(1805,391856603189739542),(1806,106394622792062421254275089),(1807,1085473625216540847),(1808,1589801458478759958),(1809,9335137998015349260457),(1810,139104933011676),(1811,138550679789622),(1812,842269349196734606),(1814,10551893420373096783894),(1815,86441406191725022686732313),(1818,75263602025642968384438417),(1819,616566985314505794458559389841),(1820,8892357563211104788625),(1821,16242262094),(1822,133056611360849),(1823,9150404794861318774800),(1825,13577312604387052888111),(1826,16242262245),(1827,34156139315207796238442528),(1828,4169450606598893985824),(1829,128108541304966),(1830,1504245711217238030),(1831,34155548960842945191600160),(1832,34154552733070276633559054),(1834,15052993575241854238749),(1835,163425616196627736531044589574),(1836,8929282580404407533741),(1837,26296534905579585715617823),(1838,37783396393906147640672288),(1839,102815948292235),(1840,8117346603139205382289),(1841,131953879081072),(1842,102814740168782),(1844,1103507265045233832),(1845,1139543212648317083),(1846,132504104444049),(1847,138554572750960),(1848,16241868878),(1849,8117382631936224346265),(1850,255042247670909137507758366745),(1851,8929043853335708835897),(1852,68623707732133345900019043124610875426),(1853,138554573144176),(1854,13872496536164938293303),(1855,8154420235271450837128),(1856,133603213615258),(1858,1116992768381034553),(1859,810742502202245148),(1861,105563585888289),(1862,11142698146836550860838),(1863,11437823592292419944470),(1864,120960708993171),(1865,129207784398987),(1866,1950084479993561102),(1867,105565599457344),(1868,105565599539264),(1869,8892357570357997478059),(1870,1026919682966642856),(1871,837755296490463263),(1872,128655745876027),(1873,1053944579467083944),(1874,16242262202),(1876,133056612188246),(1877,16913416426),(1878,8633945489401927565418),(1879,15704997966),(1880,136355146842232),(1881,15704997918),(1882,684572983964139535),(1883,1139544862251368629),(1884,16913350842),(1885,128658297012326),(1886,138548935098401),(1887,128655344189494),(1888,16913350686),(1889,1080963428250927248),(1890,1085473625417654417),(1891,102258474082319),(1892,1134975281120272399),(1893,1288061931101593622),(1894,61357154665405053803905041),(1895,1135009372759752872),(1896,16913416251),(1897,16913416378),(1898,1058457524204880006),(1899,12322888959833657188366),(1900,1139544312495554741),(1901,105563317084191),(1902,10201079841),(1903,8929188004810353401995),(1904,85772107784223),(1905,10470228001),(1907,34155401386880458299793430),(1908,106114483200145),(1909,8855473044873370263623),(1910,133057014612080),(1911,132504104591520),(1912,1121499123767738538),(1913,136349643120718),(1914,16242262046),(1915,1116994972370542650),(1916,1026923531458674856),(1917,105560700231744),(1918,810742502202146832),(1919,1135043455740772441),(1920,869295894763405457),(1921,138548934844494),(1922,869295894964707473),(1923,10201727009),(1924,133050571571281),(1925,1053957773539303562),(1926,869295894763380881),(1927,34155401386895302713409567),(1928,131957100331120),(1929,12281905238),(1931,534854175943384603354314457224),(1932,138552827338838),(1933,132504104468526),(1934,1067478468093370536),(1935,1058470170803527819),(1937,9335169527060293648564),(1938,12953518113),(1939,12322934004626561294350),(1940,31133086873890827478319136),(1942,1135006073687965811),(1944,1053939631262097546),(1945,842273745968119942),(1946,279805884750227058823260405774),(1949,102264246001680),(1950,133053390389264),(1951,102264782872600),(1952,133053390454808),(1953,128655343943704),(1954,15680196381248863199246),(1955,1139543208419590174),(1956,188030850195478),(1957,8634040080387332194393),(1958,106114751733806),(1959,6789226075724599992455),(1960,569510453225519528251844984854),(1961,6457085591110458400903),(1962,1135024762164027481),(1963,138554572169328),(1964,138555109081203),(1965,8855473062466562695215),(1966,1089933784066957327),(1967,1080925486374330383),(1968,9297807599670978142223),(1969,1053947873034772511),(1971,55616380669045303061651592),(1972,128655746220065),(1973,1035883992542601231),(1974,3394556734618204373009),(1975,76169447853639547732762748),(1976,1085463728604979342),(1977,16926990787607296603275286),(1979,65289927079803932852248712),(1980,1139543212648112304),(1982,96723215973969593341706272),(1983,8486322008206566809616),(1984,8966144543353965183130),(1985,8633859946850014077069),(1986,1022419930287661190),(1988,8855473083357954695207),(1990,195611453197918226425913270297),(1991,1080949679992610849),(1992,255039526444008785631066185753),(1993,9335137974922652278937),(1994,1139543212648333512),(1995,139104396075208),(1996,76473524266697145997189292),(1997,1121528814205796521),(1998,255032272593907155633241767953),(2000,8929057396574412693618),(2001,96768432914478),(2003,1292580927314640918),(2004,12618036865013211848726),(2005,64684246315537051739750414),(2006,569517102317698549896393785358),(2007,450656116691009473866453155854),(2009,255039526407083772286255489046),(2010,75264044855604722401665196),(2011,10551893412126692392977),(2013,1089933785140813839),(2014,475422173577717847109814812808),(2015,133048557756431),(2016,133048558297169),(2017,12322785372643577421855),(2019,1292595220764508174),(2020,12987597778173836328992),(2021,76468727415109661734862880),(2022,10551803340134145040398),(2023,1950076232918024206),(2026,73147133322625620112515186),(2027,1089973926577488042),(2028,9187577554574280925337),(2029,544719914337044784998907109390),(2030,1139543212782485714),(2032,42041460300844690331594608128813162510),(2033,1139547611097202766),(2034,10551749296938616569873),(2035,193528878202912),(2037,12618117929806504124441),(2038,2398324453952576544793),(2039,13577312604387119996945),(2040,10551893420373029634070),(2042,1085496715766096047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28471d8f0918ad 0x28fc19782ab010e 0x864277854d0ef2 0x197c07b8a95131e) (w 0x14a409f86cd0666 0xcbe26189530abe 0x1245788ae70495 0x204c2dd86e506de)) (q (w 0x26c73a886b0336 0x1e641f781551dea 0x2c00489471c76 0x263c23f826d153a) (w 0x3aac32f8661152a 0x3a94199832f025a 0x9b454e44c38cca 0x130c330847f042e))) (q (q (w 0xcbc75586650cbe 0x13bc54a447f9d4a 0x19544a9833308fe 0x11fc32f80f688ff) (w 0x11fe32a8953027e 0x16541cd8d870615 0x359c13744c38a42 0x2c522afc4c302de)) (q (w 0xca458a459583ee 0x1b362ca86a71abe 0xcbc23f855f8abe 0x38ea536ceab1d4a) (w 0x8241fb4a778136 0x119414d811b0e9a 0x16f47168343016a 0x3db450d86eb147e)))) (q (q (q (w 0x153c3f987830ef2 0x23ec440846905ea 0x16f604d813f117a 0x204c6af87b119cd) (w 0x824502810b021e 0x10a41aa898f18f6 0x1804526859d0b4e 0x251c75285bd0afe)) (q (w 0x11fc45e832f025a 0x14dc2948953027e 0x20cc5128401049e 0x39145368d670a7e) (w 0x93e42a8e3b1d56 0x20cc7f185bd0c01 0x14dc29f84010b46 0x15fe5af8529144a))) (q (q (w 0x3bc15d81911561 0xbd457c87f318aa 0x4fc45e85a50c02 0x19041f38b5f149a) (w 0x15fc35485e10d4e 0x4b423f824f1dea 0x3aac7228947065e 0x15fc5b786a90466)) (q (w 0xcbc096847f1dea 0x3aac1278e45128e 0x1ec467083c88467 0x349c36082e50abe) (w 0x22f40c888eb16be 0xcbc09c813f1d4a 0x93e7558233055e 0x263c4a983ef0841))))) (q (q (q (q (w 0xccc32f8655152a 0x4fc096809b049e 0x4b2127ce3b065e 0x2a42210c32f14ee) (w 0x263c1048dd3023e 0x4fc0968e3b0ca2 0x22f41978233055e 0x26343d4829888ff)) (q (w 0xf045298731023e 0xabc09f812d06aa 0x22f4210832f0466 0x2c622bfc47f12a6) (w 0x4fc1a1859d89de 0xa64532870e8687 0x14a41a18a7d0412 0x15fc47582e50abe))) (q (q (w 0x4fc0968eab1d4a 0x10841978233055e 0xd0e23f8953117a 0x14a423fc4ef0a99) (w 0x52426481088abf 0x2c09481d302a2 0x3dc17182430482 0x30841368a9d0f6e)) (q (w 0x293402d87830abe 0xed454a8beb12a6 0xccc32f86550cc2 0x93c40984210686) (w 0x24bc47d88811d4a 0xabc09f812d1d56 0x149a119c32f0466 0x2152121c73f17ca)))) (q (q (q (w 0x5bc3c242338466 0xcbe53a8af8849f 0xf1a1a1c4ef1331 0x264a210c33f046e) (w 0x4fc119894d1c7a 0x2f342ca85e68993 0x13261ad84c88aff 0x8dc64a8bb70d49)) (q (w 0x12c4c5812b0b4f 0x2a4454984c91026 0x8cc1ed857f1c8a 0xccc00d8eab1d4a) (w 0x5542a344c994fa 0x2c00484730f32 0x25342948e3b0b7b 0x1324269811f027e))) (q (q (w 0x134c1ed87d10466 0x1da2264c3dd0992 0xfec59e898f0b76 0x21c025803f07d2) (w 0x4b40cd88130432 0x60c0aa810b0222 0x38ec3cc84730b7a 0x253449788fb1102)) (q (w 0x293400580090466 0x1bac277852904e2 0x157c3bc89670f06 0x22f432a89531d52) (w 0x1f444a3813f0992 0x22f433083dd07b6 0x7dc18541118992 0x2c004839b04de)))))) (q (q (q (q (q (w 0x446088885484e3 0x2894119857f0d51 0x3a947558e450222 0x39140888bda87f7) (w 0x28941fd8dff1d56 0x13267558e450222 0x3aaa2decdff0d51 0x9bc36646c18d52)) (q (w 0x241fd86c10bca 0x3a947228111144a 0x30bc1cd43fb9d56 0x148c22886a30016) (w 0x3aac7228111144a 0x4543ee44519d4a 0x6640cd82c30582 0x1f0c39d86eb0782))) (q (q (w 0x1a9c6a6862d0cde 0x2dbc4a983550cba 0x24bc47d8881061e 0x5c09f8233129a) (w 0x3aac7228111144a 0x3bd40aa84c9117a 0x3c8a360ce3b149a 0x3aac7228111144a)) (q (w 0x194c22886c107c2 0x1bac07946c18992 0xf1c3d7874918f2 0xcb45a284fb09ee) (w 0x254c3258d4d1336 0x173c31684730ca6 0xedc32e86a90d4e 0x3bd44198e3b0d82)))) (q (q (q (w 0xf8421e845102d6 0x24bc47d88811d4a 0x289409f8233129a 0x22f47558e450222) (w 0x132419783fb0992 0x3aac7228111144a 0x44451285bd0cc2 0x1c1a079ceab1c8a)) (q (w 0x2c1f38af90932 0x3aac7228111144a 0x26c3e240f381e6 0x3cc32f80788223) (w 0x1e12197c6550466 0x5b412743fb8d7a 0x10f662289bc849f 0xc2a228c6bd1d49))) (q (q (w 0x13267558c2f1d6e 0xe6a2dec09b10a9 0x3c26480f3049e 0xfec7528233065e) (w 0x122a079cea501e6 0x3aac4a2847314aa 0x1ebc3c180f30d12 0x178432087d08467)) (q (w 0x134c75586a90d4e 0x1fbc1718600865f 0x14a42a7846908ea 0x3cc344832f0b4a) (w 0x1a2440582330f06 0x190450e423381e6 0x122c4a2432f87ba 0xfee353889f0a52))))) (q (q (q (q (w 0x168c30182dd0fdd 0x153c4a2846908ea 0x14a451286a10916 0x178c5b389448993) (w 0xfec26486a90b9e 0x3cc3448e451d56 0x3f621fdc7af0f06 0x2c3c2a6880f09d2)) (q (w 0xa8c2948a250b46 0xfec1198b6f0c86 0x3cc3448e451d56 0x157c35342338f06) (w 0xb5c30042a39d56 0x14a452f894487f7 0x13bc2a8854d08e6 0x25243c184d31d56))) (q (q (w 0xa8c301c0f30d12 0x3cc34489490f06 0x26c02d42338466 0xf7424c846c8d83) (w 0x18247f58ef48d9b 0x2ac40798ea915f6 0x1d361f78fda8e7f 0x2bea3d4c6531291)) (q (w 0x2c6c30486e512fa 0x2ac47a583631642 0x3bd40aa80f30d12 0xd9c7a747b79d52) (w 0x198432a89490f6e 0x1eac0fb8d5f0432 0x3a941cd816f02da 0xd1a3e8c0f30d12)))) (q (q (q (w 0x85e094821706de 0x342429d83731449 0x3c744e786a9192a 0xe6409482171016) (w 0x5bc0b687ab02d6 0x1edc4a4436f8736 0xdbc1cd86550cc2 0x3a9407986890fa2)) (q (w 0x25221b7ceab1c8a 0x19843cc43738caa 0x1f4675280090606 0x25243e886610f6d) (w 0x19541b780f30d12 0x26642c58dc28f6f 0x33643bf82a28fbb 0x323c4cc812d0c5a))) (q (q (w 0x3aac6b3828d128a 0x3cc34489491d4a 0xfbc48449478b9e 0x181c33385751333) (w 0x542303c0f30d12 0xb8c0e989db0996 0x181c33685890496 0x251c4058bd50092)) (q (w 0x2bc432f8345131e 0x4a418183b712fa 0x2fac75487d1072e 0xd2432a8c951292) (w 0xbf407986890f6e 0x1267558ea506de 0x53c0a6804503a5 0x1dec15184d11596))))))) (q (q (q (q (q (q (w 0xd2432a89490092 0xbf41db80f30d12 0x3aa43db812906de 0x1267558ea517d6) (w 0x11a43f78045018d 0x154415780a9010e 0x1b943bd83c10336 0x86409640a98e6a)) (q (w 0x21c0f4803f0246 0xef40cd82790462 0x12c39d86eb0782 0x28943c183e9022e) (w 0x1a9c15184d7162e 0x19cc31686090c66 0x2a44be8a090ce2 0x3aac4a48c9508ba))) (q (q (w 0x23dc43c89271c8a 0x4a400480f30d12 0x1edc17e80490caa 0x3aa41b787d102aa) (w 0x1267558ea517d6 0x1a2402484ef06e5 0x3bd43308ea901e6 0x1eac0b788a48093)) (q (w 0x3a941b783030092 0x3bd2024c0f30d12 0xed452680491ec6 0x2522024c0f30d12) (w 0x2a65588c111502 0x5b456d8dff15f1 0x3aac3538ea50d52 0x141c4c580a88463)))) (q (q (q (w 0x22e47228eab09d2 0x20bc0aa83b70092 0x3bd4079868902d6 0x1e72054c2311d4a) (w 0x2a24196880f0256 0xa8e31689490c96 0x664407810b0f39 0xcb43e186eb1122)) (q (w 0x2a4329864b0546 0x39147ee849907ce 0x1eac0aa80491172 0x20bc0d3816d02de) (w 0x1a9c68486a91dea 0x1a24752816b1d56 0x1242bf823101e6 0x2a67528eab0d52))) (q (q (w 0x324063804503a1 0xa8e43d885c8193 0xd543d44345858a 0x28406482af1f96) (w 0x38ec23983450fde 0x11542f089451abe 0x30bc11880a90bca 0x1aa435385cf08ba)) (q (w 0xedc02488b91d56 0x5b40b787ab02aa 0x1a240b5882f034e 0x2a67528ef501e6) (w 0x3a9402485ed0afd 0x8c675580a90a76 0x6c27483f90855 0x1b043c182330a9a))))) (q (q (q (q (w 0xabc2fb82d7025a 0x1a2447b8879124e 0x3aa21b7c04701e6 0x10ac27385891a7a) (w 0x2bc43bc854d09d2 0x66c09686e50dc2 0x28401b8033131e 0xdbc1d18773010e)) (q (w 0x251444f82f51c76 0x12445c80470462 0x5bc3d58155076e 0x5ac41781a702da) (w 0x14ec2948ea51dea 0x146429b8e45144a 0x3aac35080f30d12 0x27ac48442318152))) (q (q (w 0x69c0aa82310fde 0x3a9477a816b105e 0x3cc34480a90a52 0x6c1fc8a728463) (w 0x42c087811f101e 0x19fc0a7436f9172 0x139c1b6804b0b4e 0x19ba1b9c4e90d4a)) (q (w 0x25142d1894906aa 0x10ac2c48e3b08e6 0x18b445c8373005a 0x11a411886a51a12) (w 0x13a4372897d0a8e 0x66437087790a9a 0x14ec512851906de 0x1240b6816f0f56)))) (q (q (q (w 0x20bc0d381551c8a 0x14a47528ef502d6 0x3cc3448eab0152 0x13241d181d286e7) (w 0x8cc301814b055e 0xdc754836d1c76 0xdcc01d83f90062 0x11a43bc854d09d2)) (q (w 0x6642a386e10dd6 0x8c43528d0906de 0x14a429d8a250a32 0x20bc3d581a70152) (w 0x5b40b5816f1dea 0x3a947228eab02aa 0xedc02480f30d12 0x28416b83a28077))) (q (q (w 0x194c1ce82711ace 0x25143f780090a76 0x3a94234847308ea 0x3aac72283b70092) (w 0x1e6471d80f30d12 0x2a6004803b0016 0x2ac47be829317c5 0x25243ce8355138e)) (q (w 0xbbc52b865309be 0x313c45c839b196a 0x3bd46578e45144a 0xec004800b0f32) (w 0x1c9439d8ea50092 0x6fc054854f0f06 0x1a24755853f105e 0x32bc272852901e6)))))) (q (q (q (q (q (w 0x2c004803b0f32 0x15fc61786a48153 0x2e343d542318736 0xe6a119cbf50736) (w 0x3bd2138cea50076 0xbbc71d896b0136 0x263c104839d049a 0x14ec5f28c470cba)) (q (w 0x11441388eab0f56 0xec0548233025a 0x1a2402488b91d4a 0x2f9462387a901e6) (w 0x14ec05484510f56 0x3cc3448ea51d56 0x3aac01d84c30076 0x148201dc0491d4a))) (q (q (w 0xc8a054c39b082a 0xf1c5ea837b1ea6 0x1eac1378c811aee 0x2a40b6816b02de) (w 0x2c540b082891e3a 0x11dc15140a98d52 0x68477a87ef1c76 0x5544a282af05a6)) (q (w 0x357c51d83c70792 0x7dc194832d0736 0x1aa435385cf0152 0x239c0248e451d56) (w 0x3a9407986890076 0x1cfc20d84e68153 0x18046668ead0692 0x17b451d8f9305aa)))) (q (q (q (w 0xec4738dd70afe 0x28244be854708d2 0x1de42a684e90dca 0x14641b781990dc2) (w 0x5bc3d5853b144a 0x554722804902da 0x20bc7528ef50352 0x3aac05485290a7e)) (q (w 0x34ca119c0f30d12 0x8cc21082d505a6 0x151c01d88e71abe 0x14ec512851906de) (w 0x1240b6816f0f56 0x3bd40d485291c8a 0x2a429f882f1d4a 0x55407986891d56))) (q (q (w 0x1fbc23a8e3a8467 0xc9475b83c705ca 0x6a42a38233185e 0x146477a87ab06de) (w 0x3a940aa816d02de 0x14a401d88e70092 0x20bc7228a250a76 0x1a2475580a90a7e)) (q (w 0x153a138c1f701e6 0x263c23a89b5146a 0x90c096865d1c76 0xb940d08e1f0fde) (w 0xf1c1e48231055e 0xe6c53f824d05fe 0x12445c8271073a 0x14a4752803b11ce))))) (q (q (q (q (w 0x3aac05485370a76 0x3322118c0f30d12 0xe6c185800f0876 0x12475580a90a76) (w 0x2422121cea50462 0x349c2a3894508e6 0x3bd43d5823306de 0x5b40b78519072e)) (q (w 0x5840d0824302aa 0x14ec5128231162a 0xec47380a90a52 0x3a947228eab0092) (w 0x196c01dc0f30d12 0x2a62b68f1c8093 0x1402079cea11185 0x2acc286423189de))) (q (q (w 0x90e0da80f28467 0x9c63f0868d0fdd 0x119a149c5290a99 0x278c0cd82a3973a) (w 0x135c3b8876d0dd6 0x1c2411887288647 0xdbe327803a86db 0xdce13881b31d65)) (q (w 0x385a1d1c6a71d71 0x2be43dc8421891a 0x90c1e283490ce2 0x13bc1d1862d1d66) (w 0x11542b086590036 0x3ac475f81a10076 0x3aca1d1ceb90d52 0xdbc1d142438486)))) (q (q (q (w 0x1a3441743a38092 0x6a475944519042 0x114429f83a288ab 0x64a1d1ceb908aa) (w 0xa3c78688970286 0x18fc60b8ea305b2 0x14fc01d86a90d4e 0x11440d082431d72)) (q (w 0x3aca121c37308aa 0xe8c1218f43035e 0x2bac60d8d5e8487 0x6845e281bd0a1a) (w 0x6943f142438486 0x6ee0dd88231086 0x1ba416686851015 0x1a144f8428f8522))) (q (q (w 0x6d447743738f56 0x11567b186850747 0xcba09cc1391865 0x11646ff432f87ca) (w 0x6460d6819088b3 0x21c2261c6551de1 0xf9436644c98362 0x132e2b58af287cb)) (q (w 0x27aa268caff0a79 0x158c14f45078366 0x14f60fb87b0853f 0x3ba0e2cb5f0389) (w 0x7ec0c340ef83ea 0x1461ee8050830f 0xbb22b0c1c71c6d 0xf4c24942ed85a2)))))))) (q (q (q (q (q (q (q (w 0xd1623b83448927 0x25d20c1c1b50305 0x28947f0456d836a 0x3de33280f68aff) (w 0x1422d1c16f1dbd 0x6c41a24051890a 0x180e0fb86c4868b 0x176a303c3790e05)) (q (w 0x6a2edc08b0576 0xec5b686678cb2 0x3d5233fc2430092 0xfd2362c95709a6) (w 0x15cc10785971dce 0x1d0424b80df067a 0x28bc37e879b0ec6 0x12b472a874707b2))) (q (q (w 0xf66203854d0a62 0x18b43368671046a 0x1364506848d158a 0xec30289570d8a) (w 0x27a44be80170486 0x28247a486e10ef2 0x5b41b9867f0dca 0x134c08f815502de)) (q (w 0x24dc75c816b106e 0x32203c03b0c9e 0x25222b9c37b06ea 0x20bc1b78c6909de) (w 0x1b843bc84070d0a 0x5ac0aa82430cfe 0x389c45c44079d72 0x101c1cd8eb88b2f)))) (q (q (q (w 0x2d4a203c0490b2e 0x4b233fc6dd00ba 0x1de414946c58136 0x1b3632b803a8527) (w 0x199a374c4710c55 0x101e024803b080e 0x1bf64a4868512ad 0x18e2203c4071d81)) (q (w 0xce418b84bd01a6 0x44c1ad872b0276 0x1dc439286d909ea 0x1eca18bca0f0f72) (w 0x23143a344bd8e8e 0x111425c840d03d2 0x75411383890626 0x15342b386710ce6))) (q (q (w 0x1de43dc833b0672 0x13643b88a0f0e4a 0x9e427784d306da 0x249c34688ca83d3) (w 0xef40f483c086db 0xd5426c87710e76 0x1a3446241e989de 0x12e431a440d91ee)) (q (w 0x15342a88403088a 0x25f44ee84d70ce2 0x1cc439a8739141e 0x2e5426c440389de) (w 0x12f606984bc8acf 0x167c20480d315c9 0x283c09e813b0672 0x1f0c3dc86d90e4a))))) (q (q (q (q (w 0x26443388445095a 0x2b141ad862d132a 0x90c01d86051d62 0x44c206836d09a6) (w 0x123427880491d7e 0x26541a483c88813 0x31742468ac50c5a 0x13bc2a88779141e)) (q (w 0xec234836f1d62 0x3afc75984d30486 0x162c6cd46358092 0x3c44381c2090c73) (w 0xdec5b0812d1e86 0x3ac432b8ebb19aa 0x9c2384c03b0c9e 0x162c7518bdf1836))) (q (q (w 0x3ac41e48f11183a 0xec32b8ebb0c9e 0x9c2394c3cb055e 0xb54172812d1f3a) (w 0x1c241e582af0e52 0x3aec75884ef0792 0x47c01d86570c9e 0xe443928b7e8e13)) (q (w 0x31745908771062e 0x90c01d86050812 0x12475f84070d22 0x10261ad86651d66) (w 0x3afc75986350e11 0x18d620382430092 0x357c31f82d51d6d 0x28cc1e5828502c2)))) (q (q (q (w 0x101c01d86350732 0x1a9c2888cc28c6b 0x13bc4c847098736 0x1cfe0b681ea8e53) (w 0x1aa43b1caf70a3d 0x101c38486190732 0x26443d147a98076 0x35640508cfb02da)) (q (w 0xd2449c823b0556 0x357c6cf82cd078e 0x1dc51986910486 0x18ec31f862d0732) (w 0x18d4294803b0e12 0x1eae203839b0f52 0x22fc6d9811f1ee5 0xd24096872910ae))) (q (q (w 0x14a43d586f704b6 0x18b431d86570f52 0xe641cd81550e12 0x101c12180490076) (w 0x47c7db8eae8f53 0x8d400183d88f57 0x14b41d687610ce2 0x317426d854d0aa2)) (q (w 0x27a450487790cda 0x1eac37286e112fa 0x7340e4827108a2 0x10341b6803b0c0a) (w 0x3afa001c4ef023e 0x3ac427780490812 0xeb21ecc7a906de 0x1544044852d0d5a)))))) (q (q (q (q (q (w 0x1bac3bc8b530a9a 0x55c3b88a0f10c6 0x2c5c26c815b02b2 0x18b40014089823e) (w 0x1144044848d158a 0x3d0c0e681c904e2 0x90c01d84ef07b2 0x12475f863509a6)) (q (w 0x3ac4759840d06da 0x7a2001c7a906de 0x3acc08f8243091a 0xc07980491d7e) (w 0x7a626982308113 0x940ea8313150d 0x9e411380dd00ba 0xcec19c8c5d09b6))) (q (q (w 0x283c1e08b6d16a6 0x1ee439d86eb0e4a 0x7a44fe86710f86 0xd540448ac50c5a) (w 0x134c121803b0cca 0xc079840d06da 0x12475f8eb3023e 0x2243278eb08113)) (q (w 0x14641cd40898076 0x101c35380dd8112 0x2c5a0f4c03b0c32 0x8c608f822792f6) (w 0x3cc213ccfc70339 0x1fd41b6cbb505ae 0xe642458507129e 0xf6c57c85290d42)))) (q (q (q (w 0x101c327890f0486 0x2dac35443ad8076 0x10261f38a2507b3 0x2db43708779075a) (w 0x18f4238815502de 0x24d442b88bf158a 0x12401d81e90c9e 0x22426984070486)) (q (w 0xa41b687de83d3 0x199445b8a290f7a 0x16745b6402987b6 0x14a435083990052) (w 0x12420483db15f2 0x101c31e856f0486 0x11c40b781550cae 0x7a433284d3158a))) (q (q (w 0x1ca2014c0890076 0xf6457c436d8a52 0x20fc421835506da 0xc12180490052) (w 0x19942698ac50c5a 0xa601d840703d2 0xa7a1d6cabf107d 0x277c23f43d98562)) (q (w 0x103642183bd0813 0xa2228c11f1f51 0x195c45b40dd81ba 0x283c238c4d707de) (w 0xec5ca84708a33 0xa424681e9080e 0x124514804901ba 0x11c60f4866509a6))))) (q (q (q (q (w 0x8c431ac4ef03d1 0x1234044824308e2 0x195c2f442318052 0x2e4c50784d708e3) (w 0x101c11884ef091a 0x37401d802903d2 0x19941aa8a268463 0x18f44bd87bc8c7b)) (q (w 0x32231ec6651c7e 0xb5c43085ff08ba 0x21c04d812d1afe 0x195c45b83ef0646) (w 0x1274252848d05ea 0x14643bc40c9916a 0x2f1406488bb1a42 0x123406e83ad0c7a))) (q (q (w 0xc01d82430112 0x7a411883550052 0x134c1aa8a290092 0x1240f482310cca) (w 0x47c27782268193 0x8c41d680c91156 0x90c0248029091a 0xa60f480890006)) (q (w 0xe014800311b9 0x18b440d831313f9 0x2dfc0128ac500ba 0x27ec26d848d16a6) (w 0x2e4c5ca85671722 0x90c01d86050ada 0x2241c384d3080e 0x3a1408f81e90cca)))) (q (q (q (w 0x199402488af11e2 0x18d4001802903d2 0xa402488ae804b 0x174011881a8193) (w 0x2db46de8b7f0756 0x1bac39283bd16a6 0x11fc3c180dd8e76 0x3241aa88f1104e)) (q (w 0xc01285290a7e 0x101c121803b0c0a 0xa40f48089070e 0x199c001c029108e) (w 0x3be2012c03b0092 0x3d8442c40299466 0x32638c88568113 0xaa20f4cd870f91))) (q (q (w 0x91c1c142279b22 0x5340e680548463 0x7245104055829e 0x90e12e8b02829b) (w 0x206a191cbdd11b9 0x63c28644078622 0xc14476449d8342 0xeb61d68856860b)) (q (w 0x253a1a0c3411151 0x146645d88e906aa 0x23b4402883b11d1 0x215a2b3c8dd11ca) (w 0x3d9a2b6c84f1baa 0x262c7bb4635824e 0x199e1628fca8c7b 0x201c4878ef315b9))))))) (q (q (q (q (q (q (w 0x214a38cc9071216 0xd6c41d47619b3a 0x1eae16889128f53 0x2e4a3d8c3ef09ad) (w 0x1ede4e3835513f6 0x1f462918c4b0a4d 0x2a62e280a90b99 0x21c6232879114a1)) (q (w 0x21e619e8a0309b9 0x242a43dc7790a9d 0x47c42748a59dd6 0x44c7a04913916e) (w 0x249e2748a6909b6 0x2516454868b1179 0x1db44f1895d1dd9 0x134476989270c3a))) (q (q (w 0xfbc21689451586 0x194c00d803b1ce2 0x251e3288d630caa 0x7ec0fa81f9190d) (w 0x283c3bc8d2092eb 0x1a2c4a6813f124e 0x2ca479288c2924f 0x3d0423981131342)) (q (w 0x19ec27488d314d2 0x17142eb894509a2 0x194c00d83ef1da6 0x39c43288d630caa) (w 0x25d44a3803b1586 0x175c73883ef124e 0x358c4a2801b0b8a 0x2b0c329894709a2)))) (q (q (q (w 0x3b4c01d86510caa 0x1aa268c4e912ea 0x3b4c01d853f19a2 0x3b4c29d825480d7) (w 0x8a410742558076 0x1adc5bf833d0df6 0x5741f783f10e4a 0x2ca43c1815f0722)) (q (w 0x23ec08f85511686 0x230a0aec68b1102 0x6e40df8f411832 0x68409f868b1042) (w 0x3924738420f80d6 0x184c26c42298b12 0xfc66e688d50ffa 0xbdc1c48b7111d5))) (q (q (w 0x1c94507833907e2 0x2c3c3c187790e76 0xddc1bc8f410226 0x3bb411486810692) (w 0x1a9467485290b9e 0x2514321803b0d4e 0x194c6e684d10caa 0xf9a107ced3041e)) (q (w 0x9544ba8ed3065e 0x19d44e785c68453 0x16a45528c870bbe 0x3b4c01d82290b42) (w 0x44c3e94229841e 0x1d7c50d8d3886f3 0x824054842d134a 0x358c4a28dcd078e))))) (q (q (q (q (w 0x195456186530cf2 0x9347768e710ca2 0x4b44e789751d3a 0xec1078c8704ba) (w 0x10b44d2425d9da6 0x7922d0ce7107e3 0xec64385df04ba 0x199a12ec20f1da6)) (q (w 0x1dc0b845a98902 0x177e2e08c0f0a46 0x39c4607842d04f1 0x21c04f810f03d6) (w 0xa9e1538ccb107a 0xa9c09687e91ce1 0xa9e76985a91e7a 0x1ac09f868b036d))) (q (q (w 0x1aa42ef82a6836f 0x19544a28eed0076 0x3d04120823b0692 0x356c0db8ed300d6) (w 0xa9e12e838106fa 0xce426c8613149d 0x1cec3928a0f16e2 0x13c458787830ef2)) (q (w 0x14a43298dcd0226 0x3d046ad81b7054e 0x1ac1a4838106fa 0x6de12e8655128a) (w 0x3d040d0805301c5 0xfbc3bc83790916 0x16847388a3f08e6 0xec29486a10b8a)))) (q (q (q (w 0x20f2153c06b1da6 0x38c0aa81a116da 0x1ac07780530a42 0x150c2d0875f0dd6) (w 0x25d412a83e7054e 0x97432a89451586 0x358c3408641041e 0x6dc3298dcd0ca2)) (q (w 0x3b4c2688eed0452 0x14c2cf8f4080a7 0x39c43ac83ef1412 0xf9c15385430b42) (w 0x194c3208d631b9a 0x6dc34086511586 0x8a412e8655128a 0x13444ba8ed31dda))) (q (q (w 0x352a029c20f04aa 0x79474e828505a2 0x175c4bf8bb51586 0x25d412a820f00a6) (w 0x2302029c03b1da6 0x258c5f441b797f2 0x1a1c46541e5898e 0x3bec474420f926e)) (q (w 0x97621c8bd28453 0x234a153c649118d 0x36b46de437988e6 0x2084343883686fb) (w 0x11041e888988703 0x193c02944d188c2 0x100e20183bc80a7 0x135c62e8cbb1225)))))) (q (q (q (q (q (w 0x168626b85e909b2 0x11cc4838cd7121d 0x28ac3d845a98be6 0x11bc29545df9a42) (w 0x9ea295c54d0aa2 0x3f40c4427b8816 0x102e12685cc8313 0x1e4a320c58b1e69)) (q (w 0x33ca324c3ef023e 0x52a333c08f057e 0xf02195c1510656 0x17f406541a7834e) (w 0x19d617780248bfb 0x3fba0a2c2e10289 0xaf42f9467b88ee 0xfd43a086ce8df7))) (q (q (w 0x12c418a804101f6 0x37c36a813b027a 0x13d40ce8b8f0dca 0x7c36a813c8083) (w 0x2f8c0ce80410dca 0x1061ad84f5021e 0xef42a7827b0a99 0x1b7c3988779077e)) (q (w 0x3ee1d386e30dc2 0xe6c1ce830102c1 0x27ec30684d8862b 0xc0401243a7941e) (w 0x1e7c2fa43f58076 0x2b2209c4110826 0x1b2c4ee84fd02f2 0x14a427e40ad8902)))) (q (q (q (w 0x18b43d686a713ba 0x12042c58d790bde 0x2347a286e682f3 0x230a258cfb708ea) (w 0x23a2365c0871c32 0x17436e46cf93a2 0x34419d82f70046 0x1b6439289cd0332)) (q (w 0x31a433887c30dd6 0x11a44e888ef0c5e 0x13fc43388db0aa2 0x1b2a3c9c10f0272) (w 0x1c944e6833b05ee 0x8a217bc10f0dd6 0x154433985890f26 0x13fc17b87830f86))) (q (q (w 0x4e460888ab11da 0x274411442f7900a 0x19cc317858911de 0x11a427f87c31512) (w 0x103e20784ba8c5f 0x4ec19d80230122 0x1c944e68199027a 0x111431786eb0db2)) (q (w 0x236c47085510a9a 0x43c09c84ff10ce 0x95c09187b28047 0x273406883391512) (w 0x1bac36c872512fa 0x4b401187830ef6 0x236c09c810f05ee 0x23b440284ff10ce))))) (q (q (q (q (w 0x1732011cc111156 0x175c38e41238aba 0x31c423388e9193a 0x95e32788ec8273) (w 0x28fc3bc82f788fe 0x134c5cd87e30272 0x12ee1268e948273 0x1ad437f800504b1)) (q (w 0xabc636462f8d66 0x1e4e32c88de8d97 0x66c37389e318ae 0x147c29482f68f3f) (w 0x1f4e32d88aa85ef 0xbdc24687e99142 0x2840968dbb085a 0x1de43cf84750fc6))) (q (q (w 0x66c37386e113c6 0x239446f8843010e 0x195c32c8c9d11ba 0x67426a854c85ef) (w 0x1d7c51f86eb0ef2 0x1484216852908ce 0x1fa426ac48d0a4e 0x210c04382f702aa)) (q (w 0x196464e88dd11be 0xa8c0cf42f78cae 0x1dc43b686eb13c6 0x47c3e942a389b6) (w 0x237c12b84ef0546 0x19644218c9d11ba 0x101a12bc0870cae 0x67c6de887900ca)))) (q (q (q (w 0x149c08f8209091a 0x230c32d816b1156 0x278c2338687085a 0x1dc43b686eb0e4a) (w 0x5c46d8605010e 0xdf2151c65911be 0x15240a88c570692 0x47c10484db09d2)) (q (w 0x23bc151865b1156 0x327409682570a7e 0x143461980a111ba 0x237c17b81a10ba6) (w 0x195c47288430cb2 0x95e04380330056 0xa8e038816510d1 0x3a6417bc9c517ed))) (q (q (w 0x23bc051c2570146 0xa8c29380751566 0x1b2c14c437d84ae 0x4b462b820908d2) (w 0x27c0278a1b13c6 0x174c61987710eda 0x21c08f88a109ba 0x2d2c029406980d2)) (q (w 0x327403488ab1676 0x134c421825711ba 0x21a403a8a4b0ae2 0xa8c1be848d094a) (w 0x315a034c25711c6 0x1b9c21989e3087e 0x14340ad8fcd10d6 0x45c08e86b90eaa))))))))) (q (q (q (q (q (q (q (q (w 0x219c46d815b1956 0x228204fc8231086 0x230c58288ab0a1a 0x123446e8c9d013e) (w 0x15c03980750a4e 0x134c42185b3010e 0x4e2039c0690ae2 0x28c4778a250a1a)) (q (w 0x149c46e8529085a 0x1cc43484a50a42 0x1a412b88e3010e 0x14a423f88ec80e7) (w 0x10b43bc8c0f00a6 0x230c7e6886b0dc2 0x21c46e8c9d0a1a 0x208c2b884d31086))) (q (q (w 0x1c4434816d10d2 0x95c034807302aa 0x1a432b88e480d3 0x162c36740698f26) (w 0x2b5c33640738b12 0x1e2c2eb870b12fa 0x2bc46e1866c813f 0x2ab45a240a392fa)) (q (w 0x28c38587a71a72 0x23bc039809f11d2 0x23b42ae803b0d06 0x82432c88eb0ca6) (w 0x1984455865d11ca 0x93469c407391ba 0x15742f785cf0b8e 0x22ac32e88e50412)))) (q (q (q (w 0x27e32c803b0cc2 0x23a455b824d1d19 0x28c38587a7013e 0x82432988ed0aba) (w 0x1984455865d11ca 0x23bc01d807308d2 0x27e32c88eb0d06 0xabc2168c751b61)) (q (w 0x175c656824d0b8a 0x16242c588e9156e 0xec34188ef013e 0x239432988ed0aba) (w 0x237432c88eb0cba 0x31c2039c07308d2 0x162c5a287a5147e 0x171c55b85cf11d2))) (q (q (w 0x239432988ed0aba 0x139a04fc8ef0cba 0xfa40118dd117a2 0xa6c387875d08ce) (w 0x10e404f824d15ee 0x13a446e8209085a 0x23ac34188ef00e6 0x31d401d86531086)) (q (w 0x1984455865d11ca 0x1e945a240238cb2 0xa6c474898d0b16 0x171412685cf0bae) (w 0x1a0c47780230b9a 0x157446e8c750076 0x1964475865311da 0x22ac32e88e50412))))) (q (q (q (q (w 0x1ffc23140238cc2 0x17144dc85cc80e7 0x35bc60589c4813f 0xaac012803b07ea) (w 0x28e52c8abb1c52 0x4e615d808b00b5 0x135a0f4ca0703d1 0x3d7c3f8425789de)) (q (w 0xdf65a188548547 0xd1a2a4c1b510a5 0x283c26b434786ce 0x1b2e0f9899e86cf) (w 0x92621482490b61 0x1b3e4de89df1a41 0x353c1138c131549 0x89e1328abb05aa))) (q (q (w 0xce406f87650f65 0x1e0c3928113114e 0x396206fc779141e 0x1d961da8c3906ea) (w 0x21c11385bd1145 0x3b4c01d865d1262 0x16f61ad8f8c844f 0x141c21681551161)) (q (w 0x2cac76287f31eda 0x22f42de88131872 0x82442a813f076a 0x4b23c5c3b5117a) (w 0x29f43c587939fea 0x15742ec8c6b09a6 0x48a3c5c03b1da6 0x153c21687830976)))) (q (q (q (w 0x1fcc01d8f091736 0x20c0b5818e8977 0x14a42998bd71066 0x2ebc09f803b0976) (w 0x20e1138ed312aa 0x21541ad82ef17c5 0x7240b589730736 0x89c3c585331066)) (q (w 0x2a4c09f83b5117a 0x2434769895509a6 0x12ee1948b48844f 0x175c3528bc3192a) (w 0x2e411f478b8076 0x2abc02c8cad14ba 0x10e43c5826b05aa 0x324c2eb8ab70b8a))) (q (q (w 0x176432e8653044e 0x2972113c03b0aba 0x9ac16a83cd07e6 0x2adc2e284390f16) (w 0x9ae01d8c930bae 0x228c10480831219 0x9ac7698c6b1fea 0x197432983b5117a)) (q (w 0x15742ec84d314fa 0x13f2041c2270076 0x1bac4ee819b113a 0x173c2f787af0f5a) (w 0x2612113c4810b8a 0x28fc27d84f70f4a 0x24346388c5b16ee 0x23ec2408227085a)))))) (q (q (q (q (q (w 0x4fc01d85b3125e 0x9ae61c83c8844f 0x17521e6c9cd1026 0x153c27d84f704fa) (w 0x299c5cb85ef0bea 0xf3437087790dce 0x2a5409f85b311f6 0x2a4c32e8d4d1f82)) (q (w 0x20c4a6869109a6 0xf3601d86531926 0x734409835b1325 0x89c3f98fc1079a) (w 0x4fc041894d1a9a 0x197453e8a950ca6 0x1a442ae84d31526 0x9946c88d54879b))) (q (q (w 0x1b9c2168c3087e7 0x24346b8885d015e 0x5ac42a8833034a 0x31e4132839d02aa) (w 0xedc6aa82af05a6 0x10b45bb40af929a 0x243429085270a52 0x1fcc07a80f110aa)) (q (w 0x1e7e23f8a7c8f17 0xcf43d9c2091429 0x30e23e9c6e513d2 0x2d3a3f4c1cd1836) (w 0x1fa60e687e91e02 0x2732323cf010c8d 0x28b43fec90d0136 0x191c1a483390e46)))) (q (q (q (w 0xed445e8813021e 0x1ffe7dd8be28c8f 0xd6c4a987d30ff9 0x43c32381a10ffe) (w 0x39c3c587e91026 0x22f445180ed05fe 0x3b642a82ef076a 0xe741268fbb0565)) (q (w 0x6841e382af0c8f 0x22f4451810f0792 0x3b4185832510aa 0x13bc634478b876a) (w 0x2724056870e8fa7 0x2b604582bf12ca 0x2474157811f0c8d 0x2b44a68083078e))) (q (q (w 0x1fcc419839d049a 0xed445e81cd0392 0x204c1e4813f10aa 0xc2c19288a30f16) (w 0x254a15fc3b501da 0xcf41ad8209142a 0x224437289e90672 0x191e1da88bd021e)) (q (w 0x1b8429987790e35 0x1fcc0838fe512aa 0xf243238813039a 0xc9442a82ef1146) (w 0x5541da80ed0616 0xafc0b588330076 0xd6c59f4107827e 0xf1a15fc10f1122))))) (q (q (q (q (w 0x3b41858325020e 0x7343f940ed876a 0xe6412683c9015a 0x3b401d8765027e) (w 0x26d43cf41079146 0x2f0c0d082af0a52 0x9346af83c9078e 0x228c1cc8d271462)) (q (w 0x1c3407683b5117a 0x191e37087790dce 0x2f1238dc0831239 0x1f4c38d476581da) (w 0x30640b0478b8342 0x253432389550f16 0x3b44988399020e 0x20cc370877912a6))) (q (q (w 0x306c13541078eca 0x6947f2426b839a 0x191c13587f28c8f 0x20ca083c1071146) (w 0x25ec0768107178a 0x2472083c85501da 0x82452d8083023e 0x69450a83b5117a)) (q (w 0xf1c15788550116 0x1744419826b0fe6 0x1d96083837f1146 0x1d944a68d6b0159) (w 0x20cc3f98855034a 0x228c08385d104d6 0xc44317410781da 0xcf419d82b50572)))) (q (q (q (w 0x24bc4408a5b17b2 0x6960ce86e513d2 0x12e423e84790979 0x2a242a685510276) (w 0xd6c5f1835b09fe 0x82449f865112a6 0x25f436a8779034a 0xec37286e10b66)) (q (w 0x24bc47d810f033a 0x204c1c383b5117a 0x228c4a6810710aa 0x9ae6e08160834b) (w 0x3efc08381690349 0x342c38d41a59146 0x1bac71788548973 0x15340418783123a))) (q (q (w 0x349c5e187cc897b 0x14cc4aa83990736 0x204c25c84bd0a52 0x3b40838169034a) (w 0x2f14419890d1146 0xc3c63d40ed81da 0x229c25780de820f 0x1de432e8a0f123a)) (q (w 0x1ea46908995127e 0xd6c27f813f08e6 0x11a46ec8f0881bf 0x13fc7738551129a) (w 0x3b4c029877912a6 0x6bc4e686e10076 0x26c1da88bd021e 0x3b1425b8fc882d3))))))) (q (q (q (q (q (q (w 0x14c6498c390106 0x24fa041ced30076 0x12dc27b89850cba 0x25342398d210916) (w 0x299c3bc8b4d0106 0x20cc7e686e70dc2 0x14c346806b12a6 0x235449788fb0d0e)) (q (w 0x26c0b48813027e 0x243445180ed10aa 0x3b6690890c8107 0x228c4de873913ba) (w 0x20c47583630386 0x2f0c4aa416989fe 0x69601d85291cba 0x18b434b8ce912a9))) (q (q (w 0x6944c881350973 0x13fc0b4894d0076 0x23ac40981c306c6 0x12e401d41358106) (w 0x6960878e2c82d3 0x228c3d98f8d10a9 0x20c47583530386 0x195445e890d12a6)) (q (w 0x4d6409813512a6 0x60c29485330de9 0x24bc47d888108e6 0x228c04188eb057a) (w 0x1dac63841c3921a 0x1b040c1875f0a52 0x1ac0b5890d0136 0x23ec44081c31066)))) (q (q (q (w 0x23ac15e813f125e 0x31ea0e1c8a30106 0xf9c01b807f00a2 0x11424180cb019a) (w 0x2f62028c1c71262 0x128c104891d023e 0x5b407b8527117a 0x24fc09f88a30016)) (q (w 0xec55285cd049a 0xcac7d0805086c7 0x13040e3898b02a2 0x149c45885230fa2) (w 0x14609a80451262 0x1a7c1de86690a99 0xecc3e787310ef2 0x20cc37186e10a66))) (q (q (w 0x1440aa816b0336 0x17142e783630f0a 0x23ac09f8f1f0b9a 0x228c486809b0106) (w 0x253401d8aa50bb2 0x14676989550386 0xfa41f78a731239 0x24c40aa851d10d6)) (q (w 0x228c04d8135027e 0xec55285d9127e 0xd8e21681c3129a 0x162414d859b0e15) (w 0x8241ce842b049a 0x139c54a8a7506aa 0x134c04188eb1146 0x120e09a89311316))))) (q (q (q (q (w 0x2eb425ccaf70739 0x24fc498848307f2 0x287c3d844838f0a 0xfbc27784d51b76) (w 0x16442ba44bd8136 0x153c0fe84f708d6 0x1aec6f1873d0a56 0xadc6028c03169a)) (q (w 0x1b043bc8c010562 0x119c3af8a3f0e76 0x4fc49788fb1102 0xec2d9808311d6) (w 0x120a260c8a30136 0x24c453a84a3009e 0x1e442604483826a 0x120c27383e908ce))) (q (q (w 0xd8c25e891d1316 0x3b44028842d0872 0x4fc49889551da6 0x243404d85b3026a) (w 0x2a942ec893f1146 0x1460e1894d0076 0x274426584290b4d 0x24c4028861d0bae)) (q (w 0x2a942ec8665026a 0x1460e1894d0076 0x2adc157824d0565 0x13bc26d436380b2) (w 0x3a4c3c2442987de 0x10a448e812b024e 0x1b9450483631da6 0x2a94028810b1c5a)))) (q (q (q (w 0xec09f8135127e 0x243404d81c3129a 0xa7c33740519146 0xf040b483130562) (w 0x22041aa8b1d077a 0x15c404d81c3129a 0x1cc4372897d00a2 0x38b43708779169a)) (q (w 0x23ac09f890d1146 0x197c45e41698106 0x5a602881690627 0x197c45e811f14f9) (w 0x146028857102d2 0x5a62bf85371579 0x55451f82e70fa1 0x13bc2a88b330ef2))) (q (q (w 0x4fc24c849f123a 0x26c49882f508d2 0x70c4a68051121a 0x14a45ba42e79146) (w 0xd8e2938521085a 0x20cc370853310f5 0xd8c0aa816b0336 0x5a44aa8ed305ce)) (q (w 0xbd4242890d0136 0x228c498805108d2 0xec0e1894d027e 0x1de47f3851e80a3) (w 0x66c3ad86e1085a 0x1aaa0b4c36302aa 0x24bc47d85330a5a 0x31ea173c03b0b66)))))) (q (q (q (q (q (w 0x16421b82dd0c0e 0x9ec1df44839262 0xb9c2a683b3163e 0x1b8436f87310ef2) (w 0x5ac0cd88330dc6 0x24bc47d888102aa 0xe1c04188eb027e 0x14c234848312aa)) (q (w 0x253401d805112a6 0x301213dc1350386 0x28f43a38d35020e 0x15141d984a9099a) (w 0x24bc47d88811066 0x20c475813f1146 0x24c409a8a6912aa 0x15840278598820f))) (q (q (w 0x31ac08381c70a72 0x194449f8aa50412 0x9ec290844f14d2 0x11a4235846f0906) (w 0x228c498809b02d2 0x14c32a88bd027e 0x1444a981350076 0x41e48681c3129a)) (q (w 0x2a4c45083ef1429 0x254c32a88bd027e 0x26c083848d00a2 0x395a028c8a3121a) (w 0x27542ed8a97004e 0x153c299869b147a 0x22c15d81390f06 0x14d413b80ac804f)))) (q (q (q (w 0x12cc34c844b0baa 0x2c2427e86fb0826 0x2b604582bb0902 0x2f0c4aa8ed1004d) (w 0x2b44a6854f0a52 0x220409c87830f5e 0x1443f9803b0b66 0x228c04188eb027e)) (q (w 0x14478488fb125e 0x1460358a4e804f 0x8d4208866b07c5 0x9e01388548107) (w 0x2b63d2869d0be5 0x37e02980df12a5 0xe340aa8c0d11a9 0x9c27784731686))) (q (q (w 0x254c09f811f121a 0x21544a683130ca2 0x380a083c57114fa 0x22f43d781ff06a2) (w 0x1fcc6b685f11b0a 0x1acc1a282250b1a 0x173c1d583af121a 0x554127883305de)) (q (w 0xe644f6868f055e 0x9946aa8c0d1812 0x24bc4408051070e 0x329c34885b31262) (w 0x290c58a4135804e 0x70e1da8265198a 0xf1c1e68f5d18f1 0x198c15f88131872))))) (q (q (q (q (w 0xe341c4883312a6 0x70c46a806b00a6 0x4d447583b5117a 0x329c49f8855129a) (w 0x41e0138107154a 0x1aa209ac4471361 0x303401341c795ee 0x8d601d8009049e)) (q (w 0x26ca13dc2d71299 0x2fda01cc0390066 0xe43c28c3701d6 0x8d601382350076) (w 0x21521d9c35b0675 0x3de47ca43e390ba 0xf8e1f1890c8827 0xec223c9310825))) (q (q (w 0x20cc78489ee8897 0x23ac5e185290a7e 0x112c15782d505ae 0x1a1c4aa80270076) (w 0x5f406980f888df 0x395427f82830da2 0x27745a68d210baa 0x14b439987390dbe)) (q (w 0x27bc1df87db072a 0x1c9c0358833149e 0x253449788fb1386 0x16cc18788eb08de) (w 0xe1c02989530d0e 0x11bc4a6890d08e6 0x34e1578c7b0076 0x10b44868adf10a9)))) (q (q (q (w 0xa343f9803b0b92 0x9c06982850592 0xefa069c46f129a 0x25342408c7f020e) (w 0xb3c3f988eb055e 0x11bc3438955004e 0x5e2069c03b01a6 0x24fc0cc8395066a)) (q (w 0x25f432e8855020e 0x1e9c48e86eb0d86 0x27cc2f984ef0f5e 0x12041da88bd055e) (w 0xedc63c846f129a 0x190c4a986a90b9e 0xb1c63d803b0d4e 0x255401380d3059a))) (q (q (w 0x1bac1f140f98d0e 0x3e429484fd0f06 0xedc63c846f129a 0x672069c02701a6) (w 0x21c15282ef1c1a 0xec051826517ee 0xefc056854e8147 0xc4a056c7310ef2)) (q (w 0xb3c63d40f9823e 0xdf2083c0270592 0x7246c740f981f2 0x5f632f80f682f3) (w 0xa0e10c821b01ed 0x2152057c0af004d 0x235402984b702ba 0xa444a680af08e6)))))))) (q (q (q (w 0x22f401d813f004e 0x57648e890d076a 0x355401d84471da5 0x89a189c0270076) (w 0x7343f98855011a 0x15742c588131faa 0x324c4a98a7d01be 0x3b4c02984d30d0e)) (q (w 0x2534057815d11aa 0xed445e890d0626 0x421940af8076 0x1d043a783f71752) (w 0x14c44c28a2f1132 0x15442a78b4d09ee 0x1ce451f8a6713ba 0x623987310e6e))) (q (q (w 0x4fc3e583551529 0x448640df89a6 0x1a1c419895301be 0x23ec46a806b00a6) (w 0xec2d9813f125e 0x355426980af11d6 0x253206fc0270076 0x24fa06fc0df0626)) (q (w 0x22f432f890d0bbe 0x24bc47d840306aa 0x86c73b415d827e 0x1cec49f82ab0f96) (w 0x2c943c183ef010e 0x10b42398d21167a 0x1484293890d0a52 0xaec15d091a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,436943164614871021813957578146987469176861),(1,15704932439),(3,14647012050793696149510),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,14362787926),(16,1139540460647653546),(17,118210385412143),(18,1917106),(19,16241770610),(20,1139513522142937256),(28,1058448728514551943),(29,1982698),(32,1349333934173743100870158449731975586219433998),(33,9335137998015013806255),(36,1917111),(40,1089973372055986237),(41,2039994),(42,4381495708741934918596408827347078),(44,1139543212648169648),(45,71946493676246668789299004826024402958),(52,1094503914953367616),(53,16241868957),(57,7464753749122787689680939686420494),(60,1117024664419754118),(65,277330306792439746886575341625),(68,1134986279256711183),(79,581900130225930512271197724686),(81,329431217970594706407802059996983722237974),(84,1058470170803470504),(86,1020135736589606631130446299168),(87,133053860413554),(88,931005871429744064899861381174),(90,8296213649545309759541139105619982),(96,8117508742071639507089),(100,12987624771178794827801),(104,708186330525489717430808944659),(105,73146542747529954183086106),(108,465561775529117575319551556915063255744546),(110,589388002770738417019819339684221330645021),(111,133055336808562),(112,1139539912099848367),(113,534854176828936409132123234440),(118,12987597761681094803488),(119,9187568535829147361433),(121,128655746875456),(123,126456119214201),(124,4908915086839486966113292760899610),(125,47688082817545139010342545629609435162),(127,64383048328715367900954771),(131,1089970077749616754),(134,15054083459546891345990),(136,463043376061025054576750100511),(145,129207046324394),(146,1135033562417520711),(150,1425454),(153,7896075758342134489233),(154,2515288693821595278891962281033762),(156,8782530966338704681682979587874833),(159,16241279009),(160,16980541549),(162,1085494517749522601),(163,106115422871725),(166,869290946961055897),(174,12153547967533998585461501929554466592671363519936735612239901),(176,1026926829993549984),(180,7747992842361058353166),(188,869290946692620441),(190,12282019961),(191,117659959230487),(192,1053969871657287846),(193,2292159901028704567934449036312607),(195,9335174026812435374233),(196,6899802945829683224716),(200,2398324453952106733582),(209,1134992876326101017),(210,86441110935733452277014553),(211,11806208971939439173661),(219,138550948839478),(221,105563586428961),(222,10470162465),(224,7121285480150742540412),(225,76473487373227140922695855),(226,1139547611097555022),(227,139102986526891),(238,91819019944070),(239,94018043199622),(240,98416089710726),(241,124804368777350),(242,8892375604000712237256),(243,2535581006945118537536781135765518),(244,1139531664017686696),(245,92918531571846),(246,9298240006262598221958),(247,1135012669683376192),(254,194621209395299),(258,11437526317883373985814),(261,2089335797133173826439968242941962),(262,5792971277609987088524),(263,16912957541),(264,1085468127255675049),(266,72846303919362302492926121),(267,824256599686324359),(271,1035927981531660455),(272,1035927981128999046),(273,1035927981531652239),(276,131954280898624),(277,76473745411448850015985837),(279,239478555724302879372056982676053456799775627191435274),(280,9150634504838647824564),(281,1139526167331815457),(282,133053457555570),(283,1139547061408858297),(287,128104850071694),(289,71032878224385271357874344),(292,136355549880457),(295,1089973924563828850),(297,2170465435547780508135207559380998),(298,16242024634),(299,1540297598853333062),(300,10994736881380184383498),(302,1094503916496986251),(303,1080966727188471920),(309,1121521664494231712),(310,8929278091647650201771),(311,1053937981860438154),(312,128655343878160),(316,34155069322960886986620942),(317,8929021365026466709616),(319,297137347494716231541116469282),(321,100617059360889),(325,515044717463179285298995609736),(327,76170960581241830085353644),(329,226514227101728),(330,11142342363015744405542),(334,106114483167377),(335,277330306866150144393750085666),(337,1080943082922696719),(339,16912957518),(342,93469629595694),(345,14508844018487257410486286),(351,36572035410387666330664985),(371,73144218363210422467117085),(372,8855301948225745174700),(374,8892371099301103132841),(376,111234163051846606950498321),(378,1085492868750647441),(379,73450914353572713774268550),(381,11289920815357093109778),(386,136352327729185),(388,837769598330101906),(389,1089971177462849682),(390,6678442016945235763340),(394,8966144546653305307290),(395,6957173539756478022558477596229657),(397,100059920646177),(398,62476231120297846563851675032787419202),(399,26599319726764010812588044),(401,58032608774087801821331488),(405,7969808679346279465096),(407,16980582613),(415,626472924439766858985140256943),(416,9150449853955188408377),(417,13872496542763753201751),(418,34156139256653302219358225),(419,6752323580377926148246),(433,7748326109286393708558),(434,1117024663345430617),(435,1860035030454779974),(436,131953878524016),(437,136351925076083),(438,8154005879912046985248),(439,2040042),(440,13097638680886774136866),(441,1135035758756839558),(444,1080966170586767418),(448,138550948626460),(465,1135012667535400991),(466,34156139261164601313984526),(467,1022573837773095336522956595222),(468,155185874911461141000776386106220859359255),(470,1116998272918429726),(472,76473708765688922161750188),(473,11437526291493953937430),(474,1581239),(477,102815746990219),(486,76473487283137001130549262),(492,2271889873847502041422045460684834),(495,16175112385),(498,139102651064474),(504,12323339334091656585295),(505,9298240006267967332527),(506,15705006261),(509,1085495067505189009),(515,282270278373169389826809610246),(516,1445722007014137888),(517,129207784521771),(518,475405548486222123813044486174),(519,136128400686889749762659555718424179056646),(521,1139543212648333488),(522,1089987120515678387),(524,7416487435122425118868),(527,255045269985458178479815516191),(528,15237960912789815353375),(532,12618117938602933084182),(537,1486246156249423882),(539,1139543212648169641),(542,279794095989347741577211330592),(545,13245271208861257801798),(548,1116992773347090489),(549,1139543762806374514),(550,71031291808897980798419078),(551,14094540954),(552,103366957998188231465033759),(554,1135035761842987039),(555,435806883542358030672054009992),(556,133056813514957),(557,139102583742621),(558,130302598029450),(566,1139536064144801946),(568,133596501827614),(573,132503030833198),(575,1585333595462623264),(579,139104060121269),(580,16107839632),(581,1585329197416046624),(584,8560329705973458714759),(585,2332724718724998253256490438705158),(586,16980476061),(587,1522279351851835410),(590,990897481473687585),(600,31133049944347491539533841),(602,1085494515534741673),(603,1117025762857664601),(604,130305752522906),(605,1103503418365272245),(609,136901748490410),(612,2398328957002448101393),(616,6774587281134563385326454354542662),(636,15052993573043099418649),(640,14362820694),(641,1121521666105204940),(643,414374598507970577),(646,12886179873),(648,139104530227387),(649,136354006220952),(650,103375628089502813068115986),(652,9150666030035837517881),(661,1010265462141132818458998226976),(668,125359158263965),(670,9335137971623983227054),(672,9335142501614237925488),(673,1089992070465749194),(675,3394561215127013769238),(676,131948912058401),(681,111229846392185101606518864),(683,16242262243),(685,139104396075165),(686,1859799),(687,1585388572990169120),(691,614090803521092542702476001312),(693,16175112400),(694,5030631862443314082062959638741022),(697,8412584594056007590023),(706,109413622153383),(712,2454431560583041301546289728946210),(714,1089973926376087722),(715,138554170064950),(718,1292599619683541024),(719,1540278906014588953),(720,12618608874393092939858),(721,1089988770118361227),(724,13577920657409239253040),(725,1117024664621465800),(726,1117024664621465768),(727,623996742093032377854448730280),(728,1117024664621220008),(730,23878683279857277890461727),(734,299605367821352953635194265625),(745,12886081569),(746,307042076882487431396084695084),(748,132506923581645),(751,34155954829757059821068320),(755,1080994218401956012),(756,126449676247070),(757,1135039063399170220),(764,1139547611097038878),(766,4219246330294658346999938901188744),(769,76473708765659781815255213),(774,93696068076206599713513494),(775,626472622208528154501192302766),(782,9335137998015148269772),(788,76171292834334577591214234),(794,64986551913254707258335368),(796,36574175471421784959795225),(798,564565645203929936007949082760),(800,299615645461887276137289482254),(802,1058448728514207819),(803,10551749296388726538257),(804,257522661221303457866307723295),(805,1117027414004367540),(806,1135041812513849524),(819,279805581928444819058503049233),(826,1916979),(829,13577312604387052888081),(830,76473745654662473696542925),(831,3189124992620875076991142087282901426303549446),(841,1751976678219415627),(854,14351864145614343323654),(855,36573843362457421347078166),(856,14499438098204019736582),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(859,14942159955973048975366),(860,15089733908562725388294),(861,15089887040847405711394),(862,15705006227),(863,1445717610041311280),(864,71946493708433412669367604883407241247),(865,3547451),(866,95662813470735),(868,65289410557456870878118033),(869,1080969475833340048),(870,1917159),(871,34155401386890355515187232),(873,132506721067057),(875,3514649),(876,3547417),(877,139101778436253),(878,163425615864559321056148537350),(880,3383583),(884,8966135548799899549850),(885,3547423),(886,14647165183078376472610),(887,62871559003796005113151628),(888,1139547609419481166),(889,1783493629810917434),(891,869297544769192109),(892,864771402066083873),(894,138555110015096),(895,3186987),(897,36574175471421784959868953),(898,1103511113872875695),(899,9335142493367498858642),(900,1139544862452310194),(902,3481903),(904,34155991687194967395319822),(905,3186995),(906,1058448728514699406),(908,614090803520912358035517988896),(910,1085497268072161425),(911,16106790929),(914,3547447),(916,4464634533977860276256),(917,13872496542762075086873),(918,129205167055005),(919,80273610948675),(925,3547457),(927,842266049453834374),(929,14647165200672710262850),(930,3252579),(931,14942313105852063088706),(932,15052993570294320398402),(933,36572404367797585294180384),(934,544724750335511681091605094414),(937,76171182131347189529133243),(939,129205167038618),(941,24181431311140196295327758),(942,3514703),(944,131948911910927),(945,130306893562027),(948,13208413754460270772294),(951,7453178208505624264726),(953,1085494517279621265),(954,58337017233056073467043871),(955,80273610948638),(959,3023201),(960,1035908187906162790),(962,1089951383434608754),(963,1080944184179867760),(964,702641815480746012),(967,8670811988390866796691),(969,1085496715766095918),(971,130568453148416927244681254),(972,8929278091646307811466),(974,65289410679054060817121415),(977,1116972981198831736),(980,36574175471417386913234969),(981,8892357563211104788655),(984,12618036865563303231567),(986,15369502753),(987,626464155262989642046305091622),(989,4169360520860974448654),(990,396360199998488593),(991,1026926829926441120),(994,463043376060961994285355622414),(995,9150404801458388541468),(996,1026919683100868776),(997,11806208973589243494429),(1000,1089988771125084306),(1001,12987070844371237863453),(1003,1135043461780512846),(1006,931039112868091517959456620582),(1013,8855504605810728960144),(1028,76473450479681262095630368),(1029,1053941280395296874),(1037,282270278373146871828672757766),(1038,391857152744218649),(1044,4464630027627306311705),(1053,36574175471417386980343833),(1054,16241868830),(1069,11437274089914821189654),(1072,819735405792378934),(1074,837749804301860922),(1077,23879015370781403396653070),(1079,80273610948686),(1080,299615645461855750389538013198),(1081,963869287847886934),(1083,123617277192009961460531234),(1087,106394770402078996147396640),(1089,299615645461891771489036132384),(1091,596758433233301074223644999712),(1093,1135006073687965820),(1095,1139544862251368620),(1096,10551785325185745502233),(1098,96722736381154319414001696),(1099,62871263855890825760309384),(1100,55497419007051623021921723318199173186),(1101,37887480728195765903539943364824760456),(1103,139104597450925),(1104,26297162157928485549760526),(1106,1080990361923018823),(1112,1135019269840666778),(1124,1117010367815032890),(1126,100954603655337670183878670),(1162,596756014607177867081553363110),(1163,31133086873890275574669337),(1170,1035926881885814886),(1180,7121285487298574753916),(1186,133053390700598),(1196,13429788191944845393964),(1197,1080969473349263407),(1198,1504264403250921542),(1199,129207784300683),(1200,12885540897),(1201,125359158403281),(1202,11142342353119804121105),(1203,3383655),(1204,2629919),(1205,299601136580997818180438376462),(1206,126454038577185),(1207,1117019161626460249),(1208,3088695),(1209,138554706690072),(1211,2941215),(1212,1292568830941724704),(1214,3449209),(1215,9335174027361922941128),(1216,1080969466973904926),(1217,72539534142020416805535774),(1219,36574286196933771584536624),(1220,9298239982621621100591),(1221,1026940026482163865),(1222,3383599),(1224,4464634533977927385120),(1226,4464634531778367258656),(1227,1585315452715278367),(1228,1053900593833893959),(1229,4464634540574997348384),(1230,7121240442505469853848),(1233,36573843430029008950460454),(1234,12322934004626561294410),(1235,131951059673118),(1236,3481959),(1237,1026940026280878283),(1238,1080969468920078383),(1239,1589837196700614712),(1241,1058448728514674830),(1242,11142297321521979711530),(1243,23879015370789649801011222),(1245,133603213631658),(1246,11806425149669892284448),(1247,1292558934397468686),(1248,1058439924568932382),(1250,1094477525801844870),(1251,11437526296992653131814),(1252,14508844018487257410519054),(1253,11179569179656989171726),(1254,1288059732078305294),(1255,139104596893867),(1256,1139543212648366288),(1257,1139543212648317130),(1259,279798327561762288056119066655),(1260,1035883994690215951),(1262,3514721),(1263,2892097),(1264,76473708517954653873438864),(1265,3481935),(1266,1085473625417785504),(1267,2744623),(1268,3449143),(1270,1062978719843836079),(1272,1134987379708313724),(1273,4169450597799847788561),(1274,1139531664957218976),(1275,3394597262067920928800),(1276,138553901662310),(1277,3383607),(1279,11843201539279130247199),(1280,19647073926779507122053142),(1282,195611453197918226425913270294),(1284,3449175),(1285,2810143),(1286,26599578080260235488083990),(1287,3383639),(1288,3088727),(1289,2547999),(1291,1292563332980850710),(1292,963870386218524806),(1293,3547439),(1296,106114617548960),(1297,297137347494756763937762803746),(1298,139103523545288),(1300,1117010367546597430),(1302,3514655),(1303,14315123807345938333762),(1304,9334921798841869369497),(1305,2072805),(1307,68915671633577930871070874),(1308,1062978718233223343),(1311,3383631),(1312,10588822942266880737311),(1313,1139522318705795242),(1314,2941271),(1315,132504104575136),(1316,26599578080260235488075790),(1320,13208413754460270542886),(1321,19647110820264355939139598),(1323,116560246309013),(1325,14508844000472858901004302),(1326,9150670557827942449320),(1328,1035930179346415643),(1329,9150548929847785488473),(1331,3481969),(1332,1121521666105114777),(1333,117570471175457090184601610),(1335,842261651407437968),(1336,1035929631336022183),(1338,1026938926702100680),(1340,12549775403),(1341,65289669010057027776749704),(1343,102816753819802),(1345,16624574905800796888285198),(1346,1116958680366063631),(1348,1693419988129865753),(1349,1135043453391888414),(1350,8053899350),(1351,9150639008432972570679),(1355,19647258394225192691040270),(1357,1116998270905163831),(1359,972895731106103367),(1360,8053768270),(1361,13208332681418425950255),(1362,16242229475),(1363,139096073543773),(1364,129207784136843),(1367,1085497266260017296),(1369,139102315061402),(1371,1139543212648317098),(1372,9335169526511544508630),(1373,1058448728581857422),(1376,16710811702),(1377,2040035),(1378,74962403921718345767469234),(1379,1139536064144818376),(1380,118211057508499),(1381,1117027414004408500),(1382,279794095952431733781381193750),(1383,19647258430258388293386262),(1384,68916704763853643288092819),(1385,120960373448851),(1386,118211057238167),(1388,133605428011155),(1390,299615645461891771488432029721),(1391,34155069322960886986653713),(1392,13577943169909817737264),(1393,1085497268072218825),(1397,106114617442449),(1398,5030631862445675805811126671048840),(1399,133605092835482),(1400,3449191),(1402,134704738697353),(1403,15906463915),(1406,15237366406848918536209),(1407,139103993348301),(1408,9150454355355659141272),(1409,8486322025807343861928),(1410,1094477526070542490),(1413,12483190862),(1414,139103993176218),(1415,1585317652208025625),(1417,6715398548333900587023),(1418,1089973926376145066),(1419,26599578134303431016529942),(1422,16926990841650492131688462),(1425,16980533461),(1428,3247018814125625311254),(1429,106115221397657),(1431,134702725243050),(1432,157785824821280),(1433,3246987262537337356302),(1434,9335169523761758757043),(1435,10551803340134145040406),(1436,123616834470152191827386402),(1438,3246987288378746650656),(1440,26599578134303431016497166),(1441,3246987262537337356310),(1442,1657386792527921231),(1443,26599578080272879938953242),(1446,1585333594590093344),(1448,96718234826095207838384153),(1449,10551929453568162258958),(1450,129206173646947),(1451,139104530301141),(1452,36574175493948582075686982),(1453,3514711),(1454,139103993299117),(1455,139104932995265),(1457,4169450606598021529670),(1458,36574175493948580800577606),(1462,10551929453568162258970),(1463,139104932823221),(1465,184174372323360),(1468,24181431293125797785845777),(1469,126456722931745),(1470,115462278439051),(1471,11437373169657520209951),(1472,106115221397649),(1474,120960373383315),(1475,7121285473553404272764),(1476,27808540869936850198061082),(1477,792729753094414482),(1478,1053940729431351434),(1482,12655605966224877092920),(1487,34154552728566677006180377),(1488,14764630091),(1490,1116971880478531599),(1491,139104530301109),(1493,931039717331005828323848421448),(1494,8892393618398818992328),(1495,132504104468625),(1497,132506990485703),(1498,132506990485680),(1500,2908499),(1501,1504253408134668358),(1502,8296332496021207130562548075782162),(1504,819754099772031030),(1505,139104396075228),(1506,12550815901),(1507,4169450606598625550368),(1508,1585333595127021600),(1511,139104395952333),(1514,76473708765688922161709228),(1516,14206428078128464511811598),(1518,4169432585602442068000),(1519,4169432583401338306577),(1520,136355885252787),(1521,16926990841650492131713038),(1523,139104530170037),(1527,12953518129),(1528,4169432583403485921312),(1531,1058448728716075162),(1533,100059182391311),(1535,1139547057717362845),(1538,122105197422654854925770786),(1539,100059182276633),(1540,12550750365),(1541,792729753027223687),(1542,129205167055002),(1543,14765605011),(1544,1116998272919207993),(1545,133603213615274),(1546,3246987288378746339342),(1548,106115020095641),(1549,106114483224721),(1553,15532703509397612847191),(1554,100063142092854),(1555,1040428282691272873),(1556,12550750355),(1557,869296444452053046),(1558,136355885244596),(1559,1103514961828012178),(1561,12886147105),(1562,1950085030084952078),(1563,98416425255046),(1565,788210208669253766),(1566,1134975278972657679),(1567,8855274904080005603375),(1568,11031603344631304355874),(1569,132504104665261),(1574,9335147001364501561498),(1575,16980287642),(1577,129207784546474),(1578,9664061455),(1579,12322888959833724805134),(1580,13577312602188029493265),(1581,4169360520861242884110),(1583,106115020071065),(1585,14362001441),(1586,102265051004955),(1587,1080966175620202523),(1589,1085496717980688557),(1591,26296202859679909463449614),(1592,1504264403250921486),(1594,105557411618831),(1596,8929021365024385925136),(1598,1585406172893675552),(1601,73147133340642768407642226),(1602,68915892971992665942253714),(1604,8412526042313250930856),(1605,98967590600734),(1606,842269899086971035),(1607,102816149790890),(1610,1139547061408858292),(1611,864790096045736000),(1612,5350195369497797992497),(1613,105565397917760),(1614,1035945574924869696),(1615,8375664084311025746090),(1616,184174103887904),(1618,1139539913509134509),(1619,1139539913509036205),(1620,102816753819818),(1622,1139543212648366256),(1623,128656954572938),(1624,9187505475537685807239),(1628,139104933011692),(1630,8486321976872633163830),(1631,76473413397078220452782240),(1632,76473561182699992212930731),(1634,1058470170803527855),(1636,13557522579),(1639,136902151110825),(1640,129207381500043),(1643,13577348635934797389872),(1645,1085466478122246174),(1647,26599578134329822517215302),(1648,1139532212565377168),(1649,139104932954293),(1652,139104597450987),(1653,188022327369750),(1655,120960373448861),(1656,1117024664621359272),(1657,255041945181199821217651351566),(1658,16912957470),(1659,9150404799260976144438),(1660,1117024664621293736),(1663,83571004612638),(1665,136353804386393),(1666,117657945448526),(1670,215418191336774992334095114254),(1671,138550948593688),(1672,1085473625149415454),(1673,15503081502),(1674,10335526995),(1676,131953609809974),(1677,7121262966551994310710),(1679,1139532213973860380),(1680,1585329197147611168),(1681,139104395788469),(1682,100059182276625),(1683,1139543762806513837),(1684,106114214731921),(1685,9150454355355390812312),(1686,1134992876326101023),(1687,102265051635847),(1688,138548129792081),(1689,16107307089),(1691,130305752514731),(1693,138550947733519),(1694,108202698242195238399959087),(1695,96768768458791),(1696,96768767614991),(1697,16912375838),(1698,1135033558256771143),(1699,16106790942),(1700,9298276032309361516649),(1701,76473450479738993033724076),(1704,126456320385126),(1705,1062978719844114587),(1706,129205167063215),(1708,995384038738034832),(1710,12550594707),(1711,1053945129088696492),(1712,6641625096038660710431),(1714,139104395952301),(1715,1139547061408899245),(1716,124806650757288),(1718,8412557571359201657000),(1721,819684821075894287),(1722,8670866033785418596487),(1724,13872496542763753201720),(1725,123615100178952994481725446),(1726,120959836577949),(1728,129206710657163),(1730,8670811983992216232071),(1731,139102986346675),(1732,18777373889420711876228171802628988962),(1733,2398328957001978265617),(1735,869290946692645017),(1737,1080943078694838302),(1738,121509659500714),(1739,1360166255524700202),(1740,1040437628540108969),(1741,4464580488031405129753),(1743,1026919682631098536),(1744,1116998272918601785),(1745,1035927975088218151),(1746,15704998003),(1747,31131869222130632009891854),(1749,138555110080632),(1752,24181431311148993462222862),(1753,9150620988537844391975),(1754,1094476967924981783),(1755,34155548960833047976206358),(1756,12322780866295170981919),(1757,100949106358957323512569887),(1758,11437373169657520111647),(1759,3367548648892260790728930442054176270729756678),(1765,11806425149670160719904),(1767,26296202859679909463449626),(1769,23878056036510077672480790),(1777,14942425704639981224002),(1778,1441218405574606873),(1781,747805852612901954708832616486),(1785,123617129618052973334986786),(1797,108202661326189092844003375),(1805,391856603189739542),(1806,106394622792062421254275089),(1808,1589801458478759958),(1809,9335137998015349260457),(1810,139104933011676),(1814,10551893420373096783894),(1815,86441406191725022686732313),(1818,75263602025642968384438417),(1820,8892357563211104788625),(1823,9150404794861318774800),(1825,13577312604387052888111),(1827,34156139315207796238442528),(1828,4169450606598893985824),(1829,128108541304966),(1830,1504245711217238030),(1831,34155548960842945191600160),(1832,34154552733070276633559054),(1834,15052993575241854238749),(1837,26296534905579585715617823),(1838,37783396393906147640672288),(1839,102815948292235),(1840,8117346603139205382289),(1841,131953879081072),(1842,102814740168782),(1844,1103507265045233832),(1845,1139543212648317083),(1846,132504104444049),(1847,138554572750960),(1848,16241868878),(1849,8117382631936224346265),(1850,255042247670909137507758366745),(1852,68623707732133345900019043124610875426),(1853,138554573144176),(1854,13872496536164938293303),(1855,8154420235271450837128),(1856,133603213615258),(1858,1116992768381034553),(1859,810742502202245148),(1861,105563585888289),(1863,11437823592292419944470),(1864,120960708993171),(1867,105565599457344),(1869,8892357570357997478059),(1870,1026919682966642856),(1871,837755296490463263),(1879,15704997966),(1880,136355146842232),(1881,15704997918),(1882,684572983964139535),(1884,16913350842),(1885,128658297012326),(1886,138548935098401),(1887,128655344189494),(1888,16913350686),(1889,1080963428250927248),(1891,102258474082319),(1892,1134975281120272399),(1893,1288061931101593622),(1894,61357154665405053803905041),(1895,1135009372759752872),(1897,16913416378),(1898,1058457524204880006),(1899,12322888959833657188366),(1900,1139544312495554741),(1901,105563317084191),(1902,10201079841),(1904,85772107784223),(1905,10470228001),(1907,34155401386880458299793430),(1908,106114483200145),(1911,132504104591520),(1913,136349643120718),(1915,1116994972370542650),(1918,810742502202146832),(1919,1135043455740772441),(1921,138548934844494),(1922,869295894964707473),(1923,10201727009),(1924,133050571571281),(1925,1053957773539303562),(1927,34155401386895302713409567),(1929,12281905238),(1931,534854175943384603354314457224),(1932,138552827338838),(1933,132504104468526),(1935,1058470170803527819),(1938,12953518113),(1939,12322934004626561294350),(1940,31133086873890827478319136),(1942,1135006073687965811),(1944,1053939631262097546),(1945,842273745968119942),(1949,102264246001680),(1951,102264782872600),(1955,1139543208419590174),(1956,188030850195478),(1958,106114751733806),(1959,6789226075724599992455),(1960,569510453225519528251844984854),(1962,1135024762164027481),(1963,138554572169328),(1964,138555109081203),(1965,8855473062466562695215),(1972,128655746220065),(1973,1035883992542601231),(1974,3394556734618204373009),(1975,76169447853639547732762748),(1976,1085463728604979342),(1977,16926990787607296603275286),(1980,1139543212648112304),(1983,8486322008206566809616),(1984,8966144543353965183130),(1985,8633859946850014077069),(1986,1022419930287661190),(1988,8855473083357954695207),(1991,1080949679992610849),(1992,255039526444008785631066185753),(1995,139104396075208),(1996,76473524266697145997189292),(1997,1121528814205796521),(2001,96768432914478),(2003,1292580927314640918),(2005,64684246315537051739750414),(2006,569517102317698549896393785358),(2007,450656116691009473866453155854),(2009,255039526407083772286255489046),(2010,75264044855604722401665196),(2011,10551893412126692392977),(2014,475422173577717847109814812808),(2017,12322785372643577421855),(2023,1950076232918024206),(2027,1089973926577488042),(2038,2398324453952576544793),(2040,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f41418f4f02f9 0x1f2c6f283551026 0x3b20bec13f004e 0x9345c540ed827e) (w 0x5f417780f1072a 0x3b43c1873b0d86 0x9c0aa844b129a 0x20cc46a8ed300a2)) (q (w 0x5f6029895300d6 0x1a1c013813f02b9 0x20cc02888d502fa 0x576029895300d6) (w 0xef439c89dd01d9 0x4fc0ae834901db 0xd7c076415d80a2 0x12dc209894d02ba))) (q (q (w 0x144769805312a6 0x23ac01d813f1262 0x14606f891d015e 0x3c2442a811f0145) (w 0x1e3c07a8363117a 0xe8401a8785121a 0x168c6468087054a 0x24740288abb04ca)) (q (w 0xec09f893101be 0x11cc13d4051804e 0x2b2051c0271e12 0x23ac38f890d15fa) (w 0x1eac64187f3129a 0xabc09f8931020e 0x5541cc8c2900a2 0xec1328855181a)))) (q (q (q (w 0x110417340ad804e 0x3c2423185071c36 0x361404387f3121a 0x278c19e81ff1366) (w 0x2db437286e713d2 0x2b417e88bd023e 0x93c0aa8387027e 0x99442a839905de)) (q (w 0xec606816b1066 0x101417340ad804e 0x141c5bc87bd0a62 0x21540aa8387027e) (w 0xec606816b1066 0x2be02880a3004e 0x204c4a9850b029d 0x7fc0178fed0e96))) (q (q (w 0x9c3f98c791b0a 0x8d4157803b027e 0xbf46548327117a 0x243405787f3020e) (w 0xbbc42a80ad123a 0x9946068399049e 0x2b6028803b004e 0x23ac63c808d0799)) (q (w 0x2b47698051004e 0x3e41d4893e804f 0x23ec440815b1686 0x1ac41988d5027e) (w 0x254c27780510146 0x1502057c0ad00a6 0x153c27785290002 0x23ec39c89dd0aa2))))) (q (q (q (q (w 0xec2d9813f125e 0x20cc46a86871da6 0x2b4029895300d6 0x9a051c0510146) (w 0x34c48e838b077e 0x28c42a815b015e 0x235402882af027e 0x2434056806b1066)) (q (w 0x4f40558550804f 0x28e10e8d8480a3 0x3eda055c7670a29 0x19fc0cc40ad8356) (w 0x34e32b8026815f 0x9a06fc64f004d 0xb7c6b040ed8cb2 0x2e041e586a7065a))) (q (q (w 0x25ca07cc1a10a7e 0x20143fd80f90cb2 0x3e67718f071dba 0x41e3d2877905e1) (w 0xe145ea865d05d9 0x9209fc5570c06 0x5766aa8c8f072e 0x22ec31684771329)) (q (w 0xf1c1a483b5111e 0x3eb20bec3cb0342 0x5f410a8a4907de 0x2f8c67b88bf0fbe) (w 0xbbc7d78a331f6a 0xf2c0d086590036 0x5f61da83c70692 0x1c8c5ad847109b5)))) (q (q (q (w 0x215c41f84f50672 0xdc7d58faf02fa 0x3e0417789c51816 0xd24043815d0736) (w 0x98c6aa83cb0342 0x51c7da801b191e 0xed40bf83c71466 0x18fc384415d8cb2)) (q (w 0x28dc11d83970052 0x574155417d9466 0xf1c0a38c8f02fa 0x5f66b987de82bb) (w 0x5720d5ca850fe9 0xf1c34881471272 0x304c31f8cc082bb 0xb5416682c70052))) (q (q (w 0x5bc606415d82ba 0x86e2748b32842b 0x89e3ec89f310a5 0x34cc0a784e90436) (w 0x26cc043802b039e 0x8540f08039043a 0x30a419381c3154a 0x9940aa81850732)) (q (w 0x1a9c44785cf181a 0xb4c157815d0d4a 0xa465f83c30342 0x9210ac2d5059a) (w 0x85410dc7050652 0x348a10ac2cd0052 0x1a9c0c281cf0ee6 0xf2c09f8a7f065a)))))) (q (q (q (q (q (w 0x9941d886911272 0xf1c1da833f1fae 0xcfc331815d042a 0x4fe0ae83b5042a) (w 0x57409f825b0b29 0x19e44e7413f876a 0xf1c0fb8289192a 0x5761da8595050a)) (q (w 0x273c142863b1a55 0x8ac5804215876a 0x7dc1da83c90796 0x38943f58d2a8457) (w 0x8d60f883b50d52 0x1ca445f8dcf10ad 0x215c0d987f4849f 0xb9e4b88b7e84f7))) (q (q (w 0x6cc27787df0ce2 0x13bc4d7854a85db 0x93c13d82ed134e 0xe6435282ef0c5a) (w 0xdfc14681550a52 0x306c4fa81610692 0xf241e58a47062a 0x5740fb8a330036)) (q (w 0x2c4c0cd427b876a 0x1f0c6e786eb05db 0x26543388d65134e 0x93e12784ef0a52) (w 0xbc6144836d0d51 0x6c12782ef0732 0x9ec0e681a1027e 0x93e1da837f0692)))) (q (q (q (w 0x93c0aa82f10739 0xd2413d81a10036 0x373c176424f876a 0xbc46c9822685e3) (w 0x11fc27787830dd6 0x14a4177839d02aa 0x227c38489cf0b9e 0x93c31686a50d4e)) (q (w 0xed4096815d0036 0x9ec0e681a1027e 0x195c6d942278692 0x67437289e91b7a) (w 0x215c3fa811f0116 0xd241bf8227117e 0xed4096815d0036 0x9ec0e681a1027e))) (q (q (w 0x11fc70e87f4844f 0xbb2127c6e10ef2 0x93e1da824f16da 0x27cc4c685b91b2d) (w 0x215c42884ef020e 0x172c12787d910a6 0x5542948d950c3e 0xe7435486a51972)) (q (w 0x310c1578285051a 0x73411386f7078e 0x6c096827b0342 0x89e0ae813f076a) (w 0x310c16c8d590469 0xe74115813f078e 0x8560ae8227042a 0x7c40fb864f0709))))) (q (q (q (q (w 0xed40ae8227042a 0x333c16f8ce082bb 0x2c540b0815d0052 0x190c519864f076a) (w 0xc2c2e08cc8842b 0x1a941da864f162a 0x2d7c0ae8215111e 0x17041cb87d0844f)) (q (w 0x8ac52185cc8457 0x2b0c327822705fe 0x57410a888f0d4a 0x394082422796be) (w 0xddc19840e5899e 0xa44ce8cce820b 0x9ac0c280e5020a 0x854113839b0732))) (q (q (w 0xe6a072c15d1466 0x2c54519816114de 0x333c16f864f076a 0x5740728b6f0052) (w 0x9bc2e08524820b 0x30bc20a8397001e 0x1aa45b78b15020a 0xed432780e50d4e)) (q (w 0xf1a072c15d027e 0xed458a8fd71d86 0xf2c7618b00820b 0x29e458e4185876a) (w 0x18e43f642158566 0x22c3ea87f51efe 0xd6c40642278546 0x296c10a8db30412)))) (q (q (q (w 0x1c0c4274215844e 0x1fec41f885310ae 0x27a41a48dbc8457 0x3d6c37283c70412) (w 0x89c10a819d055e 0x3a3a10ac3b50456 0x2f64372824d13d2 0x198a113c209033a)) (q (w 0x8d619683250e12 0x3941da83c91602 0x3941da8234849f 0x201c6d18638846b) (w 0x242c4578907121e 0x9ee04d82b284d7 0xa3631f83010e11 0x272416cc09b04d5))) (q (q (w 0xe6c1cc8155049a 0x36dc7c442ed825a 0x361c294826b1ba6 0x5fc096822b05da) (w 0x6c11a83c7055e 0x39412781a1076a 0x3b9c1354235827e 0xbc630d866285db)) (q (w 0xf1c1a482d91639 0xed4115821505be 0x85417688ba842b 0x93c0d08d0305de) (w 0x5fc0ae82350052 0x39409f812d0456 0x229210ac3b50036 0x554506826b1dce))))))) (q (q (q (q (q (q (w 0x5fc11582150736 0x4b412781a11a06 0xed400d80e5027e 0x204408988ba842b) (w 0x8d61da817e8457 0x35ec4ee8e550a99 0x163c19d8f730e46 0x366c1ad8097104e)) (q (w 0x21b448182270396 0x1f9c483890f11e2 0x4b40d088471b46 0x6c0728d03049e) (w 0x9ae11a813f076a 0x1b5c4ee80510531 0xcec39087230e1a 0x8241138f4706b6))) (q (q (w 0x4f4053855080a3 0xcec39186d713ba 0x1440458f4706b6 0x10452440518412) (w 0x14442789410116 0x9ac05281cf02e6 0x85409681a102ba 0x6c0728d03049e)) (q (w 0x10611a813f076a 0x202458e82ef1abd 0x213c4a0809b06b6 0xd6c7a34051825a) (w 0x1bac39281a50676 0x8241f784db0ee2 0x6840ae804100a2 0x340c1278215025a)))) (q (q (q (w 0x4fc1da801b01ca 0x3ad41134041846a 0x684020880d0ff6 0x8d409f824f025a) (w 0x20fc48b88ae8083 0x4fc00d8d03025a 0x10445b880101ca 0xca44474041876a)) (q (w 0x22ba028cd5f17aa 0x117c2a8408b876a 0x1b844f187791c9a 0x20fc7db8a490dce) (w 0x6c67b81a102fe 0x2234047880101ca 0x23e045813f076a 0xf24580853d0309))) (q (q (w 0x4fc1da87df011e 0x3b8413d408f81ca 0x93422d817f107e 0xf2c58082af1952) (w 0x223404580e50792 0xa2053c13f076a 0xf1c234853d028a 0x22ec3bc82e50aa2)) (q (w 0x20fc7168ee70dc2 0x23c05381a102fe 0x6c67b888d0116 0x3940ae813f076a) (w 0xfa40c0408b8082 0xce43918b5b09b6 0x23e7118d5f05de 0x357c447861b0761))))) (q (q (q (q (w 0x1fec4148856814f 0xbbc1cd815516da 0x1dc437587250672 0x16fc2c383e909b6) (w 0x195c0138fd7046e 0x8ec123808f014e 0xed416f83c70692 0x1fec3bc80c8811f)) (q (w 0x29e26d8b47141e 0x1c8c3fd89dd0191 0x211a064c33b1ee6 0x184c58b41459306) (w 0x31c0438145163a 0x161c2c48cf90492 0x29c1f480c903fe 0x173c2ee80850a52))) (q (q (w 0x55403b86a70b7e 0x29fc1968ca9090e 0x72c0d083490786 0x33240ef40a78052) (w 0x290a064c5cd1e3e 0x15f401f80c915ee 0x170452140c98b02 0x2dc09980c8828b)) (q (w 0x14405383c7017e 0x106c014828d004e 0x340c0bf808f0b62 0x394020808b0342) (w 0xed400d813f02ba 0x146c2be85c48193 0x1aa435283290736 0xa414680510192)))) (q (q (q (w 0x684681817f011e 0x3941da801b0116 0x326020813f02ba 0xa341cd82ff0fa1) (w 0x161a0b9c15d0052 0xcf40ff803f03c6 0xfa458b89e90c26 0x5b40cc8a0d0dca)) (q (w 0x6c0b9815502de 0x9c681808b076a 0x5740728029051a 0x12ec35241738082) (w 0x5ca0a2c1450d52 0x2fc05b81330192 0x51401380a7078e 0x23c014828d00a2))) (q (q (w 0x22c0d08d0302fe 0x6c09f80e50082 0x1de2053c15d076a 0x351c4ca8551074e) (w 0x29c3fd885706b6 0x23c014828d004e 0x22c0d08d0302fe 0x6c09f80e50082)) (q (w 0xf1a053c15d076a 0xa405382e50a7a 0x6c681817f011e 0xed4072815d027e) (w 0x1060d0808b0082 0x18b41d382930d4d 0x4fc02089e0811f 0x3b8c5c4404181ca)))))) (q (q (q (q (q (w 0x6e40478990814f 0x29c3fd88571032 0x22c00d8bff02fe 0x55414680270692) (w 0xcb4353852914fe 0x3941da8b011a06 0x10609f80410792 0x22e2eb81450b89)) (q (w 0xbac14685830076 0xed411c8029043e 0x28c41e481cd078e 0x23e020813f02ba) (w 0x152053c4911a45 0x29c50c841903ca 0xc9c01085f70b0e 0x22c6af83971b0e))) (q (q (w 0xb84014828d0cc6 0xf1c51983b516be 0x4fc0ae8a31011e 0xff42c340298082) (w 0x27c42940558cc6 0x22e12685c11392 0x22c6148ed50b99 0x5540968d3318aa)) (q (w 0x357c178888e814f 0x15602a8657014e 0xf6c2f38aa90e7d 0x3154045405580aa) (w 0x130c03b8f311a66 0x554157812d00aa 0x15617582451d86 0x170428f86a10d01)))) (q (q (q (w 0x116479884a714d2 0x28cc32784c3065e 0x73417582451d86 0x28c41e3813f0792) (w 0x2b1a03bc15d0082 0x198c2488a250e0e 0x22e0058a33076a 0x1c2461686a10a3d)) (q (w 0x3b0c1cb85c10116 0x2c03b82eb048a 0x73404780550012 0xa41da83c70342) (w 0x4fc0ae8a310792 0x3654353408b8082 0xe6458a85cd0c36 0xa476183b50116))) (q (q (w 0xf240e683c7027e 0x22e020815d1462 0x357c447861b00a1 0x2400580770116) (w 0x6841e383b500aa 0x28c41e4808f039a 0xa4020813f02ba 0x3c430d8c2e8053)) (q (w 0x1446a98d5e80a3 0xed401486a90d4a 0x153a014c13f02ba 0x315461a84690f06) (w 0x2cbc761824d13a2 0x1aa43528c950a52 0x6841e382af025a 0x57451883c9039a))))) (q (q (q (q (w 0x412028c041027e 0x15f402885d70b7e 0x14442ab8ac3154a 0x28c41e481cd0052) (w 0xa6020813f02ba 0x1464b2898d020d 0x1f7c08f8c550565 0x41c4c68d9680ab)) (q (w 0xe7412687d910a6 0xed4028805480ef 0x1461ce824d025a 0x14445d82a31a19) (w 0xe74126812d076a 0x146157812d00ee 0xa341948ce904d9 0xe741cd80511d36))) (q (q (w 0xf240d081cd0052 0x5740208a31078e 0xed400d8a33027e 0x36f411682988053) (w 0x1c3437289e90402 0x33cc4a040418dce 0x14645f890f174a 0xf4402acdb911e1)) (q (w 0x22e4f18077879e 0x39a2047c6530035 0x194c01440a78ade 0x32630a80de817f) (w 0x1182072c65d0051 0x185c013410587de 0x244423b8666820f 0x1bac08780ac8267)))) (q (q (q (w 0x31640a787af102a 0x2b62c4894f19e2 0x36aa0aecce91b55 0x2b42c3855d0052) (w 0xabc487815d0d96 0x3f5c3fa80391aaa 0x2c5419381f3117e 0x197c61782650cae)) (q (w 0x572056c8570cae 0x24d43d587050602 0x5141f9415d9aaa 0x9945528b15198a) (w 0x2b7c3228344828b 0xc0464288ed0362 0x24d40ae894f028a 0x3554078890f02aa))) (q (q (w 0x5163fa8857181a 0x253c0d88ecd1989 0x26ec48a88ed154a 0x1fd40568145076a) (w 0x28401b802b10ae 0x3c46aa87a30542 0x30340388155126a 0x9941cc8265121e)) (q (w 0x2b632c803a806f 0x65c6bd8e1b1ca9 0x25dc2bd41458132 0x2444342890882bb) (w 0x606342893a82e7 0x6160b983ef1a8a 0x75c0ec81d51505 0x6c608f808e834b)))))))) (q (q (q (q (q (q (q (w 0x1a2c76380bf1a85 0x2fe05f80528373 0x6e404d86831222 0x3c0c4c841b9804e) (w 0x1c943cb41cf8fae 0x368c483833b0b16 0x73c73880290cba 0x3bcc403810f06b6)) (q (w 0x9c4858847121e 0x39454541cf876a 0xd6c4ca884f107a 0x1fec6a387a909fe) (w 0x73c04d885310ae 0x73e1da8bfb004e 0x73a0ecccff10ad 0x6e40d081cb039a))) (q (q (w 0x9a0dccc5505ca 0x196c01341cf8942 0x796180802683c7 0x9a100c63f004d) (w 0x156401342158c56 0x8d6302864a845b 0x9a11bc6050c99 0x187c013423b938a)) (q (w 0x91e3118026848b 0xc2a124c625004d 0x1814253424f8c0a 0x9b6252802684d7) (w 0x9a13dc627004d 0x1814331428d8c42 0xa8630c80268527 0x9a151c307004d)))) (q (q (q (w 0x181455242d995de 0xbb63028aca85d7 0x150a178cb57004d 0x2c8c01343018c0a) (w 0xc2e56c8026860f 0x359a189cc4d004d 0x181464a432f8c0a 0xcd66da80268663)) (q (w 0x3b4a19fc6051629 0x18a401343458c0a 0xdb63028d2686c7 0x20f21bbc6050c1d) (w 0x181425b437d8c0a 0xe167cc802686ff 0x1e621c5cb05004d 0x2b1401343958c0a))) (q (q (w 0xec67128026874f 0xea077c60501dd 0x18144b9403b8c0a 0xf3637480268787) (w 0x9521edc6050fa1 0x2f9c01342558c0a 0xc5618a802687c7 0x1aa1fbc6051289)) (q (w 0x974013406b8c0a 0x70e30281c284bb 0x9a1fece81004d 0x1a401344039826) (w 0xbde17b802680d3 0x9a202c6050829 0x3b640134415974e 0x6e630281b8804f))))) (q (q (q (q (w 0x22ea20cce3f0fc5 0x285c0cf4447930e 0x17cc51185f08897 0x116e23e8d8888b3) (w 0x214222fc4731679 0x20fa237c82f0352 0x1a0c46044718352 0x22d4281853b0903)) (q (w 0x121e44a812c8907 0x12464558c111c9e 0x162c1a48bef17b9 0x124432e88b70162) (w 0x187428488bb115e 0x1cec4be8a250a76 0x15343c1877b0076 0x22d445f84e90a52))) (q (q (w 0x207c241848108e2 0x1a9c10d82ec8163 0x86e32980b10902 0x120e2ee85e51abd) (w 0x357c157861d088d 0xcb424181f7078e 0x18b417683290b9e 0x1a0c46086a70d52)) (q (w 0xbb645f84e9116a 0x2b7445d861d0075 0x13a445a898b1002 0x2fc2196c8ab117e) (w 0x22ec15e858b184a 0x1a0c460832d179e 0x22dc17688ab037e 0x4b432988bf0cba)))) (q (q (q (w 0x207c27480b10436 0x86e69088ae8163 0xea058c0b107ed 0x1872176c0b11572) (w 0x22ec176803b0cfa 0x14a4274855108d2 0x86e274821b116a 0x17cc1d785930ba9)) (q (w 0x3952176c3bf0bea 0x21c35d87bb07d6 0x225413282a906be 0xaf416182c1025a) (w 0x22bc23982ed055e 0x22cc45f8ab91176 0x6c27488ad10be 0xa4455852d0d22))) (q (q (w 0x21c62b88b68583 0x4b413282a9184e 0x11cc57082af057a 0xf8421a830085db) (w 0x22bc17688bb0c3a 0xb045b78b5d1782 0x22a401d80291156 0x28fc345868914ce)) (q (w 0x1e0c3bc877d0e76 0x2c400d88b50436 0x207c238881f0a52 0x2c401483f68437) (w 0x27dc0bb831e8583 0x34cc0be82c50a0e 0x38430e88bb115e 0x22cc3ef8139025a)))))) (q (q (q (q (q (w 0x1e0c45a88ad10be 0x38627481bf0a9a 0x22dc0b780a303c1 0x162c1cc8c0d1852) (w 0x15343be8a670bea 0x355209cc26509d2 0x60c0968139055e 0x29a445d88bf08e6)) (q (w 0x22b442f88b30c3a 0xec1fb80e1116a 0x86c16088ab037e 0x14ec18040e1903e) (w 0x32f209cc3e1086a 0x5fc28984db0ca2 0x15343bc8a0f01c2 0x6fc01d8139115e))) (q (q (w 0x86c40f82c11156 0x20fc27480b10036 0x262c40040b18902 0x10b462d826b035e) (w 0x35f404d88bb01d2 0x22bc41f84bf031a 0x2acc29f812d0c3a 0x5ac460872d161a)) (q (w 0x22d403586830076 0x702058c0b109d2 0x207c40087df1836 0x6a40d781b31156) (w 0x2002070c1a1036a 0x11c468f40e9980e 0x30ac5ae8ebe8273 0xc6c07088ab0792)))) (q (q (q (w 0x4e434881a1107e 0x4e6238881e81c3 0x1f7a070c0e101d1 0x1a140f341779a4a) (w 0x22ec44688af17f6 0xc6c45582e505a6 0x54c274898b0036 0x38446081a1116a)) (q (w 0xc6c45541e7855e 0x404160cd1b0437 0x32c04081e7058b 0x31609c81a1018a) (w 0x32e0d083c50435 0x258c06040bd817a 0x4e40d088b502a6 0x31405e80c3058a))) (q (q (w 0x4e205ec1390342 0x2cc1e240c1841a 0x3ac18d88ab0182 0x6840a4803310c2) (w 0x2c416c40b3817a 0x3c03a8071026e 0x54c0a480330166 0x32a038c0bd0342)) (q (w 0x4e403881010582 0x1c47748c2a80e3 0x1c609c831b1156 0x13c45a85390271) (w 0x346c1e240b180e2 0x4e40d081010286 0x2ec61583c48167 0x2cc058819300fe))))) (q (q (q (q (w 0x684038831b1156 0x1c607481770272 0x1062058c1cb0629 0x1ca44cd8da108ea) (w 0x2ce2fd858909de 0x1fd4487847500a1 0x2ed41578ae30166 0x14411680028167)) (q (w 0x2a6c0e980e280a3 0x108c02881bb0e52 0x6c059846912c6 0x1a94316824501da) (w 0xb2c1c181bb025a 0x2ed415782dd05b6 0xbc40f881f70666 0x289429f85290bc6))) (q (q (w 0x2f84001405183f2 0x7dc74e8ab70d4a 0x2ed42f181f903e2 0x178c17883330036) (w 0x3b402881f9144a 0x14606f85e30d52 0xbac01d8c6b00a5 0x144197865100a2)) (q (w 0x2ee0df88208167 0x2f60f8825b1605 0x20aa060c2d50825 0x225a061c84d0352) (w 0xb9417a83e7009e 0x3c0428537018b 0x178422985fe8197 0x32c77140e385ca)))) (q (q (q (w 0x2cc0de80e30186 0x14fc28683b501c2 0x15cc02281528197 0xdd41bd801081d3) (w 0x3a43bb8101878a 0x17f2074c4c7099e 0xbd41f380c5009e 0x30c0658ee301d2)) (q (w 0x6840de80e305ca 0x14341da80e10166 0x4de0d4878881d3 0x31473f803308ad) (w 0x4040428137008a 0x38405980e91dc6 0x30c1da82e501c6 0x32c0d0850d037a))) (q (q (w 0x560d98014818b 0x322a062c53f0189 0x14fc77140cb9b1e 0x38e3488b8681c3) (w 0x38c0d4868b1041 0x1434071837d0342 0x3a60de80e10342 0x11cc73c84af0f61)) (q (w 0x28a41b34101941e 0x125c24580df0ef2 0x1d9c21983d70882 0x11945de80610eaa) (w 0x1c4456885f12ba 0x11cc2d980ed0036 0x34840298a2880c3 0x1c40308a3f0ef2))))))) (q (q (q (q (q (q (w 0x12b43d8406181da 0x22ac2da888c826f 0x1f7c15782e505ae 0xea4234847500b2) (w 0x22dc0db80df1452 0x217c03088bb01a6 0x45c4548071115a 0x22da030c0ed0036)) (q (w 0x6c03083ef01a6 0x39c127406181da 0x4e61cd818d064e 0x37a0a1c3550779) (w 0x10240a141539e5a 0x7e4519815282ef 0x24120c9c1fb03ea 0x11a42b5892d08e6))) (q (q (w 0x7ec79680d28377 0x74e51981f903ea 0x7d40fc8a331e59 0x41448241e783f6) (w 0x24a451f80a9085a 0x298c2a886850ef2 0x24940f380ed10e6 0x222c2b481bb03a6)) (q (w 0x7ec0fc81f51466 0x1a5c0bb40a98326 0x7d40fd8ece820b 0x19ca0bbca3303f2) (w 0x2f141a482ef05ce 0x7ec64581771656 0xed445a81f903ea 0x298c05481a11602)))) (q (q (q (w 0xf7c496858b076a 0x7e40e9892510e6 0x30c49a81fb03ea 0x2a605487b50152) (w 0x7ec5198f2d01d9 0x54c05481f503f2 0x7e40fa81fb1466 0x30e13b82588153)) (q (w 0x54e26c8a110ce5 0x255a0bbc7a50be9 0x543bb41939eaa 0x21040d78802802b) (w 0x3ae46c383088377 0xdec4f241d3804a 0x2a40a68c8883cf 0x25bc5a1884e83eb))) (q (q (w 0x7ee2ec803a83f3 0x26aa106c0a907cd 0x2a44c5421b8152 0x9160548a24845b) (w 0x29d2160c0a915a1 0x2a400942c58152 0x4605480108027 0x2eb2006c0a90019)) (q (w 0x2a44bf42d98152 0xb9e054896285bb 0x29a2176c0a90a71 0x2a43e443018152) (w 0xc4e0548312862b 0x11b218dc0a9158d 0x2a4658431f8152 0xcbe0548c88865b))))) (q (q (q (q (w 0x367a1b3c0a91ad9 0x2a471c43d78152 0xf9e0548e9a87bf 0x226a17ac0a905e9) (w 0x2a40b043eb8152 0x1026054891482c3 0x1eaa20cc0a90ae5 0x2a420944238152)) (q (w 0x111e05487be8827 0x302058c0a90161 0x2a431e40c18152 0xece08983b28153) (w 0x4f2229c0ed0035 0x103e222813b081e 0x269c222c5291785 0x1f4c2a8854d10b2))) (q (q (w 0x317c065446d89de 0x100a065c1c9029a 0x1a1442889c10d06 0x536420829110b2) (w 0xfd41c2855d0385 0xb1c645814d0052 0x3d220a6c841059a 0x21120e1c8f3023e)) (q (w 0x211203bc75d00ee 0x16cc36642cd9b72 0x5e462f81f4870b 0x2aec46241f585aa) (w 0x1f9437582d7166e 0x33ac043808d0ee2 0xf4c1e7811f1142 0x11c432e88f288e3)))) (q (q (q (w 0xe1447b88250352 0x120e157841288e3 0x236a248c3550782 0x127e0d081b51dde) (w 0xb5c55d806b01a5 0x2284043808d0fca 0x11c424f865d11e6 0xe1447b83d3079e)) (q (w 0x278c02a438591e2 0x23cc08f8f490eda 0xf3c1c288930cba 0x1f9202ac84507a2) (w 0x234234858907f6 0x26a423384610aea 0x47c7a4876d13c6 0x23cc1ea83d1079e))) (q (q (w 0xe16422805511ea 0x1a2c1fdc0ed11e2 0x10c34188fe88c3 0xfec1758461118a) (w 0x1dc3ca43fb80aa 0x8241e783d50af6 0x15447a83fb1126 0x1d741e882cc80ef)) (q (w 0x224c104857b0f2a 0x15447a83cf07aa 0x3b41c2405591e2 0x15447880770076) (w 0xf541e78aa280ab 0xf04045873680ef 0x15447c82bd036a 0x22e47e8355108a)))))) (q (q (q (q (q (w 0x23cc08f89b711e1 0xf441e781b50ca6 0x22c46d88451126 0xb32045c89311b6) (w 0x25721c2c3d1079e 0x37c47e43fb8eba 0x11cc66f84ef0d06 0x23fc1e983d1079e)) (q (w 0x23c4479808b0052 0x1da230c05511f2 0xe1447a875915e2 0x1a0c076407781ca) (w 0x118403b88ff070b 0x1de449808b11e2 0x2314045c68b01d9 0x70c422407780ee))) (q (q (w 0x1db44f182cc88c3 0xf441e7807708c2 0xf3c12b40779126 0x1dc478425787a6) (w 0x1da4522846080ef 0x278c4ae42cd91fa 0x1da41fd879487a7 0xf441e7805311fa)) (q (w 0x15447c88f507aa 0x194c47e447191e2 0x25743ac8af10ed2 0x23d41ea83d1079e) (w 0x127e478805511f2 0x257423981bf16e5 0xf3c294853f104a 0xec416641bf87a2)))) (q (q (q (w 0x23fc09f88db037e 0xf541e788f70d0a 0xb3603b805511f2 0x23e41e883cf07f5) (w 0x11821d8c8f100aa 0x21c23387591412 0x23c403b83d11366 0x15ec0ff849f08e2)) (q (w 0xf3c1ea83b10f2a 0x1a1447b83fb91ea 0x23d41fd82cc88c3 0xb36238849f11e2) (w 0x361416780130e5d 0xa945b7867b0fca 0x99465281bf0b9e 0xbac01d89ed12be))) (q (q (w 0x23fc09f88db059a 0x15ec47e81ff08c2 0xec43ca87ad0ed2 0x23d44788471093e) (w 0x15447c83d5079e 0xf4c3b6407780ee 0xf441e788450386 0x1dc32e805511f2)) (q (w 0x195447e405591e2 0x1540f188ac80ef 0x23cc12b88fc827f 0x15445686610caa) (w 0x23e45ac8076837f 0xf3c4f680430b9e 0x22b4478803b07aa 0x23fc34588c500aa))))) (q (q (q (q (w 0x6fa03bc13f0d06 0x224c6dc87591412 0xf441e788f100ee 0x4fc47a82eb108a) (w 0x15602a88ad0cbe 0x257c226816d03b9 0x2ef408640778432 0xdfc23983430852)) (q (w 0x259c3ae8b5b0f72 0x162c1f785790f2a 0x33c330836b0a02 0x218c43280531616) (w 0x1a2c0ff821900ee 0x1542b882eb12be 0x177c304899a821b 0xdf209fc4730b16))) (q (q (w 0x230c1bf813f036a 0x1404029836b0d16 0x6fe33083b51616 0x70e4af8e650899) (w 0x19544f984ef006d 0x24040e18d850fce 0x26cc33083b51d16 0xabc4f685cf1812)) (q (w 0xe920e1c265054a 0xabc0e1821988e6 0xa942e7842d010e 0x9944f68cc51366) (w 0x15c4175810d037e 0x2ae35c80aa821b 0xef20dfc2f50bfd 0x66a0e1c19912d2)))) (q (q (q (w 0x97c469425792f2 0x3544345803b021a 0x1e942398072859b 0xa6c387898d0eba) (w 0x194c1ce8d49049a 0xfcc09682091eae 0x250c1a2803b05d6 0x216404d80738d06)) (q (w 0xec17583f3025a 0x1a0c460865d068a 0x3c5a1bfc6831222 0x205c0d087f7008a) (w 0x20dc448819b0c8e 0xa6c1268c528763 0xf841d886e70e1a 0x82417584e90076))) (q (q (w 0x1d4c341865d1286 0x4b434189110136 0xec32e82eb07e6 0x34b443543b1868a) (w 0x10b428e84e707d2 0x5ac0aa84e90762 0x4b4488809b02da 0xec32e82eb07e6)) (q (w 0xec6341834510b2 0x2bc42bb86531a91 0x67c22586e50c22 0x244404d83b10216) (w 0x5540b689f110b2 0xfcc096820906fe 0xbac1a2803b1eae 0x1a0c460865d1286))))))))) (q (q (q (q (q (q (q (q (w 0x16f43298f5886ff 0xf0c10489110346 0xec01c812b025a 0x21640b5865d1286) (w 0x21aa0d1c683068a 0x1734216851d153e 0x1b9c386829b049a 0x554104809b0336)) (q (w 0x139c2c28d748763 0x33145c5851d05a2 0xec448842d184ca 0xb440968d2d079f) (w 0xd140b588590346 0x1a0c460894309d2 0x68e32e82eb0076 0x3954517846b0a9d))) (q (q (w 0x2d40ac86ad09ee 0x26c49b8889106e 0xbbc4e540b580aa 0x2d40e088ef12d6) (w 0x16f45ec80d5102e 0x28b420080170336 0x26c14d870f13ba 0x6d40e088ee816b)) (q (w 0x2d46968eff0383 0x8341ce8f59049a 0x31ac27384990ca6 0x244417585d9068a) (w 0x82401d84e90346 0x1a0c460865d1286 0xb642348168816b 0xbb41ce8af71a5a)))) (q (q (q (w 0x83424c85210a4e 0xd1404d80b507f2 0x244432e82eb0bb2 0x2164341803b0346) (w 0x303401d40b58d06 0x6b41a98a0485b3 0x4ac3298efe835b 0x68c16c812d016a)) (q (w 0xdfc341834513e2 0x68e6ae8344816b 0x139c1ff84b91765 0x2c32e84e90346) (w 0xd140b684a30a4e 0xf46606812c8347 0x2d61bf81a30169 0x68e134816f0739))) (q (q (w 0x19841a2803b016a 0x8b409583b0816b 0x10d410485bd102e 0xb44096437f9222) (w 0x205c1bf822d0256 0xbbc2f582bf1a5a 0x250c2e38f5903ee 0x1574329833f0732)) (q (w 0x10d433088c10cba 0x5ac41b815510b2 0x10e41a2816d13e2 0x1caa0fbc6830076) (w 0xb46372860b12fa 0x7de1a281f70739 0x216444882d1057d 0x1a0c0aa816b106e))))) (q (q (q (q (w 0x7dc09142d1868a 0x4ac1e741f78076 0xb446968817045a 0x198446080b502d6) (w 0x2b240ef8265025a 0x19744a181f704d2 0xec1a2855d0d06 0x205a168c6531eb2)) (q (w 0x22c44e6854d0382 0xa6c3878a2d13ba 0x148c29489110136 0x98412680b505a2) (w 0x4b432e89430412 0xec1a281f704ca 0x216434186611182 0x182c71041c18d06))) (q (q (w 0x43c0d789910a9a 0x1f747ab42d186b6 0x25f42b882eb03f6 0x37cc3d0437f95e2) (w 0x19744a143b192b2 0x1a0c05a837f079f 0x1c2c3298f590382 0xdfe10483ce8383)) (q (w 0x4b433088c10382 0x7dc01d868304ca 0xdfc46041c1868a 0x1a0c132812d0cc2) (w 0xf3e1a281f70076 0xf3c14d8ec91221 0x994096824d0382 0x7dc01d83450d06)))) (q (q (q (w 0x182c4be86708383 0xd5414d896b0e16 0x34c40d98ca0879f 0x10b405a87f71c9a) (w 0x7dc132812d0136 0xec0e08911068a 0xf3c47743d38d06 0x194c2ff8f5905ca)) (q (w 0x3d5c60a846906fe 0x198446080b51e1e 0x26c57b842d049a 0xd140fb8265025a) (w 0x1a0c01d81c11222 0xcac12740b587a6 0xe6c116812b008a 0x6bc696881702d6))) (q (q (w 0x1a0c1a280b50342 0xec0e084350cc2 0x2f6205ac3d30016 0x43c0d7809b06fe) (w 0x105c2fd807286ff 0xb0432e8e4b07fe 0x5b4251837f102e 0x230404d80b513e2)) (q (w 0x4b4134824d0cc2 0x2bdc21a834504ca 0xec0e0891103ee 0x1ce34188590d06) (w 0xb5c656823f14b9 0x1974585808d0fc2 0x21c039868b0bae 0x139a05ac03b00a6)))))) (q (q (q (q (q (w 0x1aa412282e7082e 0x219411e84a3018e 0x1a2c1678c0b0556 0x9540358ca7010a) (w 0x70601d80730aba 0x8b4155858509cd 0x1ea45ee8803055e 0x1aa4294851701d2)) (q (w 0x2c2c04687e10382 0x95403580870b8a 0x1cc2ae866107ee 0xec32e8d510b16) (w 0x2d41b4805306d6 0x39220e0c68b1082 0x148c0fbc52901d2 0x34dc1108d2f1616))) (q (q (w 0x1ac03982a90556 0x14c1b58d510b16 0x1cec0d3423d8b9e 0x335c74b83410f5e) (w 0x210411e82af05a6 0x1ac410805306d6 0x69e2e78d510d16 0x219469b81f7181d)) (q (w 0x69c1678c0b0552 0x173c585808d0fc2 0x19746a8858b0382 0xdac04380730cc2) (w 0x2d41b4806b00a6 0x5c205ac68b1082 0x4b20b8c523181e 0x2d40d3c68b1d8e)))) (q (q (q (w 0x21bc04d8776816b 0x1ddc61d86c48383 0xe720fbc08710de 0x1aa42738af70a3a) (w 0x17ba11ec07307f2 0x259c3d285f11932 0x242c6d1858b14a2 0x215a11fcaa1120e)) (q (w 0x26c427885316ca 0x21c2e785d7047e 0x26cc09686a918aa 0x2141f4803d0062) (w 0x8f41628cef09ce 0x10d4216808709a6 0xbac65286530cc2 0x3a440fb80730cba))) (q (q (w 0x3ef2018c03b016a 0x29c410f8239078e 0x2bd4353423d807e 0x21c0968c55047a) (w 0x1c540f48398847f 0x33bc57b8085047e 0x8b427084df0d52 0x21c74881f70062)) (q (w 0xbac6528661086a 0x1cc01d80b50cba 0x4b411e8c548063 0x7420f4c08705b2) (w 0x315414580c70372 0x8820dcc085010e 0x4b40fbc9b30e2a 0xb9c21381e90372))))) (q (q (q (q (w 0x198404384e7045a 0x21428b82450a36 0xbac65280310a7e 0x10d403980b50cba) (w 0x27646d141e98076 0x53c52b839a8443 0xa2c06381cd05d2 0x7dc0968c550372)) (q (w 0x107420b841b13a2 0x2140f484e107f2 0x146c29f82450a6e 0xbac3308ca50062) (w 0x2d404380730cba 0x15b2018c03b086a 0xbaa0f4c7190136 0x26cc61d8cc5043a))) (q (q (w 0x8b4173823e83ef 0x53c11e421d8cc2 0x87427384990212 0x93c5e2845d018e) (w 0x29c410f81f30472 0xbac57f85c50cc2 0x7dc0968c5500e6 0x21c05a80311592)) (q (w 0xf6017803d0076 0xf20a7c1d10515 0xfe418d403d8cba 0x126418d41d189c6) (w 0x74401f8047041a 0xf432e82eb15fe 0x7dc0968c5500e6 0x21c05a80311592)))) (q (q (q (w 0x7dc09681c10076 0xec05a80311592 0x26cc3624031810e 0x21c3bb81dd10de) (w 0xf6018803b1aba 0x14a405ac4ff05a1 0x14841fb88411e7e 0x128c075812f024e)) (q (w 0x1a2c029836b10ca 0x76201ec031007a 0x31d460881e91ee6 0x361c12740eb97f6) (w 0x7e410480ea825f 0x42c5fd865d0ca6 0x4b477181550262 0x4ac0b5803b0072))) (q (q (w 0x3ae2348031007a 0x4c4005812f0731 0x706039803d0062 0xec0e0851b0245) (w 0x53c24280ea8383 0x4b462a812b005a 0x5ac04380310072 0xf4122853b0076)) (q (w 0x1ea442b40eb80e6 0x7e442388530ff6 0x6e423484850a8e 0x3a432980eb01ca) (w 0x1cc294853b048a 0x2fec095802d0216 0xe40968c550262 0x5ac0aa8031007a))))))) (q (q (q (q (q (q (w 0xb601d81c104c2 0xb435484e50ec5 0xb603980310382 0xc41ce85c115a9) (w 0xe6a074c03b005a 0xf9432986a517c2 0xb60748073005a 0x35ec35c82f9057d)) (q (w 0x395405a40e980aa 0x83420080e900aa 0x20841f28b0d0126 0xfdc4208f3f1616) (w 0x218c465806b1a5e 0x4ac016805306d6 0xc401e80170262 0xb6039868b0076))) (q (q (w 0x10e40d382670245 0xb40d1803b005a 0x126c07f402d8076 0xf60f882428063) (w 0xcf46de805d080d 0x1bac3928b6d16a6 0x388458740e980aa 0x3fe7748f6e81d7)) (q (w 0x3032098c1af10b1 0x3aa0a7cb6d02aa 0x3ae45d88110456 0x68e19c8a130331) (w 0xa7a0d3c10f0359 0x214a0d6c2b10642 0x398a0dcc8310352 0x5b41b441c182da)))) (q (q (q (w 0x24c04c80aa83a3 0x1b94504890b114a 0x3b448d811f16da 0x214c0aa887d019e) (w 0x1540e881c11176 0x33e214890a8157 0x3b448d41d9823e 0x2824029894f03b2)) (q (w 0x554055819b0dca 0x22ec49e885302da 0x5940dc81d10382 0x2ae0b6836901a6) (w 0x39ba0e0c54911d1 0x74613680ab1566 0x20c40dc859d166d 0x2ac290852903a2))) (q (q (w 0x47c4a788d304da 0x14c076891b10a6 0xe820dcc1e31176 0x2c11d83cd0b86) (w 0x2ac13685270372 0x2ac0078caf001e 0x25c433841b984da 0x7661b481b883a3)) (q (w 0x149c19f8af70d49 0x76418182ff1eae 0x7760dc80ab01ea 0x38d4408835301d5) (w 0x3e3c7b686770fe2 0x8d4014853f11d2 0x14a426680a7046e 0x2ac6578ad304c2))))) (q (q (q (q (w 0xbbc45d890b0372 0x2c0078c3701ce 0x4b417f81dd01ea 0x3ccc293842d1236) (w 0xe7407a800b001e 0x194c5f040a78156 0x32ba073ce91099a 0x77407380a7181a)) (q (w 0xe6c055800f01ea 0xeca053c1d90156 0x25a45a940ab8412 0x15412940e78286) (w 0x1e02a800681d7 0x1ae207ac0550d6d 0x1543a141b980aa 0x77602a874683b3))) (q (q (w 0x1d220f4c055145d 0x15435641f180aa 0x7e602a86b083ef 0xc7210ec0551131) (w 0x154105422b80aa 0x8d602a85908417 0x378a11bc0551af5 0x1546df423980aa)) (q (w 0x36602a80d88477 0x395211ec05514d5 0x15436e423f80aa 0x91602a881a8487) (w 0x13e202dc05500b5 0x154117425380aa 0x60e02a8182845f 0x372133c0550751)))) (q (q (q (w 0x15436040dd80aa 0xa7e02a845a8517 0x3ea154c0550a55 0x15404140fb80aa) (w 0x602a80008107 0x512057c055015d 0x154080414580aa 0x15602a840e8203)) (q (w 0xce2155c0a70f0d 0xed464d42c185de 0x20e2b18082858b 0x2db2167c4f1122d) (w 0x215a168c11f1f4e 0xcf216cc3ad081a 0x73c29042e985f2 0x1561ad8054839f))) (q (q (w 0x23bc07fc0ff102d 0x6cc0da81af0fee 0x12c217cc8591d7a 0xc0e4908859023e) (w 0x1de44cb86550325 0x21640448c57147e 0x23bc4908475014a 0x22618188c1076a)) (q (w 0x19c20eec1dd0f35 0x3dc2181c3550c1a 0x34542a640a18142 0x1ce450789dd09b2) (w 0x7c057431b8e62 0x2d6c09e80d109b6 0x2dfc39186d7145a 0x64121401f821e)))))) (q (q (q (q (q (w 0x6602e813d01a2 0x3bf2057c1f70d65 0x34662f8a211b1e 0xc7646181b51081) (w 0x5a2190c3a310b1 0x13c4524436988e6 0x13bc598437f87de 0xc64208827e8743)) (q (w 0x1de41df83c11a42 0x43c0d1427f8e62 0xb1c2e9431986b6 0x1dd406542c98592) (w 0xf2c16982c9037a 0xcaa065c1a11b1e 0x2102164c12b008a 0x5ac09c43a39d3e))) (q (q (w 0x1a0c09880e100d6 0x3861da8ee30342 0x3b2058c16b0161 0xf2a070c0f901c2) (w 0x1a0c41b40f98342 0xf5c19f806a8273 0x3b462f8ee91a52 0x322a1d4c0e1076a)) (q (w 0xf3660d8e870352 0xea407081a11a52 0xea41ba8f248753 0x317c070437581c2) (w 0x3bf21d4c375037a 0xb8416d8d110366 0x340088014879f 0xea41e780f8802b)))) (q (q (q (w 0x6cc42c40f986ea 0x1fac24a43a98fee 0x6841e483cb06f6 0xea40de80cb01f2) (w 0x32e0708375070a 0x54421586530461 0x142433083f90592 0x174c09582ed008a)) (q (w 0x32c0d08c330a1a 0x3b40b5806a81c3 0x2040c780cb0a1a 0x143407081a1045a) (w 0x3860658c330ba6 0x83400683f914f5 0xe0a07cc08100fe 0x33432982410cc2))) (q (q (w 0x52c0a8810301f2 0x4ac02280e10592 0x684619850d0ba6 0x32c2e940cd8196) (w 0x3840228c3281c3 0xb438840e18196 0x4b40118209057a 0xe0c2c582411816)) (q (w 0x3b43298071060a 0x54416484690cc2 0x684095865d16f6 0x32c2e98c3301c2) (w 0x40c17a81c1019a 0x3840d0812b0296 0x32c2e9850d1866 0xb9c28f40e1819a))))) (q (q (q (q (w 0x30cc07085050436 0x38426f80cb019a 0x38615e8022819b 0x128c0b2823305f1) (w 0x4b207cc0cb0a1a 0x2ec74b410385ae 0x1be205dc06b0d16 0x1a3407c8f6904ba)) (q (w 0x2ec286831d0d0e 0x397a07cc0cd0196 0x1fc0c486f902ce 0x30cc07c80cd0342) (w 0x1fe06585d30a1a 0x3e406583bb0a19 0x1a1436d83208257 0x3da4065850d01f2))) (q (q (w 0x3e4095826900f6 0x9041f5407b8196 0x62c009804d0c6a 0x58c09380fd061a) (w 0x3340d0807b0df2 0x174c2868c3301f2 0xc203dc07f0196 0x134106801305fe)) (q (w 0x58c09380fd0d92 0x20437c822d0152 0x174c03f807b00fa 0x32c0d08c330a1a) (w 0x202a018c0f9019a 0x203c7748c5f1a52 0x11bc0d981af0fde 0xc2c0e9404d90a2)))) (q (q (q (w 0x1360268f6880f7 0x1e00387510865 0x1b4405817904dd 0x7941ce818f050e) (w 0x3ae40e48bc502d6 0xec3488533105e 0xed403d406d8a52 0x1b44a5803b0052)) (q (w 0x74a03fc0ad0a52 0x13642468025170a 0x3b2c3728a090a52 0xa4468807f105e) (w 0x246408f806d1296 0x21441da88b9015a 0x13bc06f894880db 0xec056891900da))) (q (q (w 0x13bc1b7894880db 0x24ea03fc0ad1232 0xec26d899901a6 0x1342a68779141e) (w 0xed445c811f00da 0x1fc056891910a2 0x1c9416083a680db 0x153439487830c5a)) (q (w 0x2d6c214890880ff 0x246408983390e46 0xdbc4a4835b01da 0xed445c806d101e) (w 0x24ec01282ef0076 0x4b2036c03b01a6 0x96c09640a9828e 0x382c064833c815b)))))))) (q (q (q (q (q (q (w 0x38b409640c98412 0xc640a28b1c8197 0x20a405a835b003e 0xfdc1be88631196) (w 0x221a00fc68b1616 0x99c59440b588d2 0x3e634b8728819b 0xcec2a6801d00a9)) (q (w 0x1b643928779027a 0x20743b88a0f02be 0x4b200ec59f168e 0x25a40a74055829e) (w 0x5d42a64113912a 0x1b643bc813b0032 0x743b88a0f0dd6 0xd6c2cf8b471492))) (q (q (w 0x760a780ca8033 0x1362065c73b0779 0x25f44f48a090606 0x11d405887d4824f) (w 0x1de43e985510ff2 0x2054687801d0dc2 0x1fec40b83b51002 0x436086812c803b)) (q (w 0x1b5c5168731045d 0xed4163803c8257 0x2f616580bc807b 0xa6a09dc0f51809) (w 0x5209ec1d703aa 0x10843bc40158026 0x804674407f80fe 0x51e16b81be828b)))) (q (q (q (w 0x18608f8061115d 0x52e245847f121d 0x3abc75d84b104e1 0x11d41d08fb6829f) (w 0x5965208b5282bf 0x59e0fe81b90f19 0x14020bac4f703e1 0x62608f817981da)) (q (w 0x23744878491115d 0x11cc13f85f48317 0x11ac297854e831f 0x80612982a883ab) (w 0x86e0ea835d0d76 0x2c2c79d847518f9 0x1ce44ee83450bae 0x235c45483450922))) (q (q (w 0x1974280422f8cbe 0x8be345822e8463 0x175c119c71d1f2d 0x8be11783450483) (w 0x1ce400089dd1791 0x2647e7400188e6 0x122c11e81f70f06 0x7de0bd815902ae)) (q (w 0x151c5a184fb047d 0x10bc27d8174847f 0x8f4049875b1666 0x2ce435981f7047e) (w 0xf041d783ab0586 0x208400080938286 0x197c454834100d6 0x218c46585b30d22))))) (q (q (q (q (w 0x234c463847311ae 0x63a0bac345045e 0x1a2c0ba418f8f4a 0x10b43af8c7082eb) (w 0x3b1c15e809f00b6 0x7de23988631196 0x34c74b817501a5 0x235a0bac0d30176)) (q (w 0x52c4a7422f88fe 0x15945a2423f88fe 0x5d401d42538ac6 0x46c0ce425b81a6) (w 0x13bc03f847e8237 0x11d460a407f823e 0x19843f088c9011a 0x22a407b82830142))) (q (q (w 0x10b434588c711ae 0xbac2eb83770b8a 0x3932050c03b04b6 0x104c16b87e1011a) (w 0x235c2488731147e 0x10b41bb80a1118e 0x96c17585d70b8a 0x4b2046c03b0d16)) (q (w 0x231c17582cd03ee 0xd0404940a191a6 0x208400080a11152 0x1a44463847300d6) (w 0x218c465836b0b66 0x1a2c12d808d11a6 0x2243fb408d8076 0x23604683448113)))) (q (q (q (w 0x335c2fa82810269 0x162c1af83610772 0x2360468e968127 0x78a050c28b0ebd) (w 0x65c5944135811a 0x65e27784730f76 0x14a4353828d0a41 0xc6c248802500fe)) (q (w 0x140446b811f09de 0x2acc410407f9152 0x54c3e1848d01ba 0x162c08f84ef1cfa) (w 0x22a41a0807f11a6 0x233c0768501026a 0x23412d88d711b2 0x3de4189407f82aa))) (q (q (w 0xfbc0cb40dd961a 0x54e5308c651062 0x207c0fbc189159d 0x2f0c0e9425d8f8e) (w 0x7da0e9c53f0616 0x7de4ab81b706aa 0x13743b689e31349 0x22fc08f890f07de)) (q (w 0x9c62168941129e 0x50c13fcd191791 0x1dc4507873b0ef2 0x140413884ef0b42) (w 0x74c29181cf091a 0x9740fb853f1566 0x56c1c8838d026a 0x23412d815500fe)))))) (q (w 0x50e16b841280ff 0x68e0e183890345 0x70e5e385b708bd 0x14a429f80fb1069) (w 0x66c07685010e9a 0x2214499808d00fe 0x22fc46b825b1282 0xfb826a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6510960528476104465334974923669533),(1,15704932439),(3,32039338462675541940060166),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,810742502202146849),(12,164713282724748995611098399304520084693014),(13,14362787926),(14,2810231494172831344392894284538854153184804886),(15,3772978833027759768118335864250390),(16,1139540460647653546),(17,118210385412143),(18,1917106),(19,1139542662825025650),(20,139102583791803),(22,14429347855),(24,1761313),(27,9150643509288452087928),(28,1058448728514551943),(29,1917043),(30,1058472369222705325),(32,86743637538542289527496718),(33,9335137998015013806255),(36,1917111),(38,15704342561),(40,1139543208486649911),(41,2039994),(42,708172733762614003680923615263),(44,1139543212648169648),(45,8782530966035846037480816169443342),(48,71031254910872694150127639),(52,1058451475145834560),(53,12483534963),(54,15705055338),(56,12214255649),(57,16913195123),(59,8670987630975894544551),(60,1117024664419754118),(61,8634067120680888148082),(63,614076294787637396060374294555),(65,4132543599405718667321),(68,76170222490771708669714464),(69,1761339),(70,9150449853950691901471),(71,16711598166),(73,500916249596007452945182747851300016693282),(79,581900130225930512271197724686),(80,6794854829109849898394440366817311),(81,8671010148973494280327),(83,16107331696),(84,106115422855214),(85,93696215596118192817561625),(86,102815948431406),(87,247603725516224686323537100806),(88,869297542956982386),(89,139104395567159),(90,596758430023418982762189094944),(93,105565599457313),(94,8892366574258851537069),(95,16980582593),(96,1139543212648046767),(97,10994750418568285085706),(98,139104395960353),(100,59489240974877389944358554225391034390),(101,1950094376806318112),(102,18943588246027971313571338393630294048),(103,103372012559203309498064918),(104,58337127877493918333534224),(105,1892466),(108,56831271426894235268499945912483307554),(110,9335137998011658092658),(111,2039922),(112,968379480584626223),(113,9334921798840191492241),(114,139103724642491),(115,299607786041985620508739362830),(116,71946777681972486200700469567958466566),(117,264949393471234821048244518918),(118,1761394),(119,9187428918740993122419),(121,128655746875456),(122,1823976541990764550),(123,126456119214201),(124,37783396389401997989052448),(125,344406965286542252493857986051254387990542),(127,9298028294199091101720),(128,8376924878735887951171276983885858),(129,132503030603822),(130,309521584144340903504187416608),(131,16443531378),(134,8670793936604800802862),(136,463043376061025054576750100511),(137,4766829299326549916224033975959583),(141,10551785325735635435527),(145,129207046324394),(146,1135033562417520711),(147,1042382087327481035551121268758),(149,4784070647042639330752900292227786498428289034),(150,1425454),(151,9335043393282626437235),(152,138546786869273),(153,623959260669667791305999507473),(154,9150449853955255304223),(155,103366958025213128301256783),(156,138548935024668),(157,2028401908288117789427740214116358),(158,166029410197518),(159,299616250293804026918689431584),(160,16980541549),(161,1139543212647899281),(162,1139543212647948402),(163,1085497266796880017),(165,12987624782727693918240),(166,869292046606090270),(167,579425458483023171427533840406),(169,39881505288317163256942049076053245979),(174,1292589724481404966),(175,36573216132613322825711633),(176,106114953076896),(178,26296202859673312393682958),(179,34458297014635613919461382),(180,7747992842361058353166),(184,990902981179441290),(185,16913350734),(186,9150643533478849101855),(187,1855545175863590960),(188,12483182678),(190,819734300642762767),(191,117659959230487),(192,128658296512614),(193,279804675418543037526971793439),(194,1135035764393566279),(195,9335174026812435374233),(196,837732206544936983),(197,6490997545790706143284233966829600),(199,68457675951880885056771376458869522464),(200,2398324453952106733582),(201,1135043459901522009),(203,299615644871555431480852471835),(209,160950038829221803346454855702),(210,247723820377620494),(211,23878683261842329021177881),(213,1116971880478400527),(214,19442231328228242143259605249863049250),(216,1121496366464622615),(219,138550948839478),(220,1841990940500246534),(221,102264782405665),(222,10470162465),(223,1085497266796888209),(224,131954281152545),(225,34156102475767793089822752),(226,1139547611097555022),(227,139102986526891),(232,1400686012351053880),(234,1585335793613381664),(236,1787984033285242952),(238,1625854446699905096),(239,94018043199622),(240,98416089710726),(241,1499250),(242,102816485367922),(243,1085473624411078809),(244,1747451636638908488),(245,92918531571846),(246,9298240006262598221958),(247,1135012669683376192),(248,1837523629186318408),(250,1085473624813707417),(252,1769933346462318598),(253,132506319429747),(254,194621209395299),(256,1010265462141132813510994296857),(258,11437526317883373985814),(261,255045873156951779398740230154),(262,14228750536),(263,16912957541),(264,1085468127255675049),(266,1099002567986659442),(267,824256599686324359),(268,4169450592853790425102),(269,479138343840552070405467397469908809023513),(270,6774587281134231325918179115991110),(271,1035927981531660455),(272,8486321985116822626319),(273,1035927981531652239),(275,463020706561940834398324834318),(276,131954280898624),(277,7626493056676983223126425174900808),(278,119311441690777),(279,106394622548868041376481312),(280,15503671382),(281,9335137998565373960337),(282,299613227610234533879222730786),(283,15089589791726120427526),(284,1824026575273435208),(285,411077715827796721407849408258558233034758),(286,14351814606019314769930),(287,12987624852546682282016),(288,1139543212648358033),(289,17530678889124769464139782),(290,34456525915544701768908806),(291,15235440754),(292,15235178610),(295,819754100241612915),(297,202317723639887),(298,13758840947),(299,19647110820264355939172366),(300,10994736881380184383498),(301,1117019714067316767),(303,1080966727188471920),(307,18943588246027971313571332344638603287),(309,963886882650996851),(310,14161174642),(311,1053937981860438154),(316,34155069322960886986620942),(317,14161436786),(319,106394327382964406432743456),(321,100617059360889),(325,8782530970267713599941270992846879),(326,134704335839346),(327,76170960581241830085353644),(329,1117019165787865203),(330,11142342363015744405542),(334,106114483167377),(335,279804675123404139547209375778),(336,16443400306),(337,102816350888050),(339,16912957518),(340,123323420671525002253295648),(341,131950657454192),(342,93469629595694),(345,14508844018487257410486286),(351,36572035410387666330664985),(354,12281651264),(359,3800421135785612533785),(360,26297162157928485549760538),(364,614076294639919340379128987678),(366,1139547610761756872),(372,11437499269896189689875),(373,15436898419),(376,139104060350578),(378,132505379938449),(379,71031291772857637833588850),(381,11289920815357093109778),(384,136903761952921),(386,136352327729185),(387,16980287602),(388,837769598330101906),(389,120956816351346),(394,98968060395688),(395,6957173539756478022558477596229657),(399,139102315413658),(400,138551351017505),(401,58032608774087801821331488),(405,7969808679346279465096),(406,1121502422503882887),(407,810744701695393960),(408,1139547061005746291),(410,837732206746263575),(415,842273197957398643),(416,9150449853955188408377),(417,13872496542763753201751),(418,16912957555),(419,6752323580377926148246),(433,76171182131333993711485042),(434,1117024663345430617),(435,842273747646120104),(436,7748141461148761579534),(438,1139543209829310579),(439,2040042),(440,13097638680886774136866),(441,1135035758756839558),(443,626472622171607639805522198643),(444,1080966170586767418),(446,12483190814),(447,31133049944347491539558414),(448,138550948626460),(453,842273747041992818),(458,8634040081488521805939),(465,102265050841121),(466,34156139261164601313984526),(470,1116998272918429726),(472,20605488376131206670254114306252963874),(473,11437526309087280939033),(474,1581239),(481,138548666589208),(486,58337312380965101916790817),(488,129205166882862),(491,98967590625448),(492,2271889873847502041422045460684834),(493,963881381267652723),(495,1085466478256726161),(497,139102986346610),(498,139102651064474),(499,1085473625149415595),(504,12323339334091656585295),(505,9298240006267967332527),(506,15705006261),(507,102266796138550),(510,102816485163122),(513,102816485294194),(514,950359589014364275),(516,72844680538322124993282214),(517,129207784521771),(521,139104396075184),(522,139104060088434),(524,869296444452053127),(527,255045269985458178479815516191),(529,1085466478256726191),(532,12618117938602933084182),(537,1486246156249423882),(539,1139543212648169641),(542,279794095989347741577211330592),(545,13245271208861257801798),(546,139104396075101),(547,106114885968032),(548,1116992773347090489),(549,16624574865262352122691598),(551,14094540954),(552,103366957998188231465033759),(553,12214747222),(554,1135035761842987039),(555,435806883542358030672054009992),(556,61146921975065661993044060364001869858),(559,4169360520861243195424),(566,871580817362017349607163674653),(573,132503030833198),(575,1585333595462623264),(576,138550679855158),(577,139104396075057),(579,96722736381093845670412320),(580,16107839632),(581,1585329197416046624),(584,792358098593123057195991621664),(585,2332724718724998253256490438705158),(586,16980476061),(587,1522279351851835410),(590,990897481473687585),(602,1085494515534741673),(612,2398328957002448101393),(616,6774587281134563385326454354542662),(640,14362820694),(646,12886179873),(652,9150666030035837517881),(681,111229846392185101606518864),(685,139104396075165),(687,1585388572990169120),(691,614090803521092542702476001312),(715,138554170064950),(719,1540278906014588953),(720,12618608874393092939858),(724,13577920657409239253040),(725,1117024664621465800),(726,1117024664621465768),(727,623996742093032377854448730280),(745,12886081569),(751,34155954829757059821068320),(756,126449676247070),(764,1139547611097038878),(800,299615645461887276137289482254),(804,257522661221303457866307723295),(826,1916979),(841,1751976678219415627),(855,36573843362457421347078166),(857,14315123789751604543522),(858,2312442300355490579888528234397714),(861,15089887040847405711394),(862,15705006227),(863,1445717610041311280),(869,1080969475833340048),(871,34155401386890355515187232),(873,132506721067057),(877,139101778436253),(880,3383583),(885,3547423),(886,14647165183078376472610),(887,62871559003796005113151628),(888,1139547609419481166),(889,1783493629810917434),(894,138555110015096),(895,3186987),(902,3481903),(904,34155991687194967395319822),(905,3186995),(908,614090803520912358035517988896),(914,3547447),(916,4464634533977860276256),(917,13872496542762075086873),(918,129205167055005),(925,3547457),(930,3252579),(939,129205167038618),(941,24181431311140196295327758),(942,3514703),(944,131948911910927),(951,7453178208505624264726),(959,3023201),(960,1035908187906162790),(963,1080944184179867760),(969,1085496715766095918),(971,130568453148416927244681254),(974,65289410679054060817121415),(977,1116972981198831736),(980,36574175471417386913234969),(984,12618036865563303231567),(987,626464155262989642046305091622),(994,463043376060961994285355622414),(995,9150404801458388541468),(1001,12987070844371237863453),(1053,36574175471417386980343833),(1069,11437274089914821189654),(1072,819735405792378934),(1074,837749804301860922),(1077,23879015370781403396653070),(1079,80273610948686),(1080,299615645461855750389538013198),(1083,123617277192009961460531234),(1087,106394770402078996147396640),(1089,299615645461891771489036132384),(1091,596758433233301074223644999712),(1093,1135006073687965820),(1095,1139544862251368620),(1104,26297162157928485549760526),(1106,1080990361923018823),(1124,1117010367815032890),(1126,100954603655337670183878670),(1170,1035926881885814886),(1197,1080969473349263407),(1199,129207784300683),(1200,12885540897),(1202,11142342353119804121105),(1203,3383655),(1206,126454038577185),(1207,1117019161626460249),(1211,2941215),(1214,3449209),(1216,1080969466973904926),(1220,9298239982621621100591),(1222,3383599),(1224,4464634533977927385120),(1233,36573843430029008950460454),(1234,12322934004626561294410),(1236,3481959),(1238,1080969468920078383),(1241,1058448728514674830),(1242,11142297321521979711530),(1246,11806425149669892284448),(1247,1292558934397468686),(1251,11437526296992653131814),(1252,14508844018487257410519054),(1254,1288059732078305294),(1257,1139543212648317130),(1259,279798327561762288056119066655),(1262,3514721),(1263,2892097),(1265,3481935),(1267,2744623),(1268,3449143),(1270,1062978719843836079),(1276,138553901662310),(1277,3383607),(1279,11843201539279130247199),(1280,19647073926779507122053142),(1282,195611453197918226425913270294),(1284,3449175),(1285,2810143),(1287,3383639),(1291,1292563332980850710),(1293,3547439),(1296,106114617548960),(1300,1117010367546597430),(1302,3514655),(1308,1062978718233223343),(1311,3383631),(1315,132504104575136),(1321,19647110820264355939139598),(1325,14508844000472858901004302),(1326,9150670557827942449320),(1328,1035930179346415643),(1331,3481969),(1343,102816753819802),(1345,16624574905800796888285198),(1348,1693419988129865753),(1350,8053899350),(1351,9150639008432972570679),(1355,19647258394225192691040270),(1361,13208332681418425950255),(1363,139096073543773),(1367,1085497266260017296),(1369,139102315061402),(1371,1139543212648317098),(1376,16710811702),(1377,2040035),(1382,279794095952431733781381193750),(1385,120960373448851),(1391,34155069322960886986653713),(1397,106114617442449),(1398,5030631862445675805811126671048840),(1400,3449191),(1403,15906463915),(1407,139103993348301),(1413,12483190862),(1414,139103993176218),(1415,1585317652208025625),(1419,26599578134303431016529942),(1422,16926990841650492131688462),(1428,3247018814125625311254),(1433,3246987262537337356302),(1434,9335169523761758757043),(1438,3246987288378746650656),(1440,26599578134303431016497166),(1441,3246987262537337356310),(1442,1657386792527921231),(1443,26599578080272879938953242),(1446,1585333594590093344),(1448,96718234826095207838384153),(1449,10551929453568162258958),(1450,129206173646947),(1452,36574175493948582075686982),(1453,3514711),(1454,139103993299117),(1455,139104932995265),(1457,4169450606598021529670),(1462,10551929453568162258970),(1463,139104932823221),(1469,126456722931745),(1470,115462278439051),(1477,792729753094414482),(1478,1053940729431351434),(1482,12655605966224877092920),(1487,34154552728566677006180377),(1488,14764630091),(1493,931039717331005828323848421448),(1495,132504104468625),(1500,2908499),(1501,1504253408134668358),(1506,12550815901),(1508,1585333595127021600),(1516,14206428078128464511811598),(1519,4169432583401338306577),(1531,1058448728716075162),(1533,100059182391311),(1538,122105197422654854925770786),(1540,12550750365),(1544,1116998272919207993),(1546,3246987288378746339342),(1548,106115020095641),(1553,15532703509397612847191),(1558,136355885244596),(1561,12886147105),(1566,1134975278972657679),(1567,8855274904080005603375),(1568,11031603344631304355874),(1575,16980287642),(1578,9664061455),(1579,12322888959833724805134),(1583,106115020071065),(1585,14362001441),(1586,102265051004955),(1587,1080966175620202523),(1589,1085496717980688557),(1591,26296202859679909463449614),(1592,1504264403250921486),(1594,105557411618831),(1605,98967590600734),(1606,842269899086971035),(1611,864790096045736000),(1614,1035945574924869696),(1615,8375664084311025746090),(1620,102816753819818),(1623,128656954572938),(1636,13557522579),(1640,129207381500043),(1643,13577348635934797389872),(1645,1085466478122246174),(1647,26599578134329822517215302),(1649,139104932954293),(1652,139104597450987),(1655,120960373448861),(1658,16912957470),(1665,136353804386393),(1666,117657945448526),(1673,15503081502),(1676,131953609809974),(1680,1585329197147611168),(1684,106114214731921),(1693,138550947733519),(1694,108202698242195238399959087),(1695,96768768458791),(1696,96768767614991),(1697,16912375838),(1698,1135033558256771143),(1699,16106790942),(1700,9298276032309361516649),(1701,76473450479738993033724076),(1710,12550594707),(1714,139104395952301),(1716,124806650757288),(1724,13872496542763753201720),(1728,129206710657163),(1730,8670811983992216232071),(1733,2398328957001978265617),(1735,869290946692645017),(1740,1040437628540108969),(1744,1116998272918601785),(1745,1035927975088218151),(1746,15704998003),(1747,31131869222130632009891854),(1752,24181431311148993462222862),(1753,9150620988537844391975),(1755,34155548960833047976206358),(1756,12322780866295170981919),(1757,100949106358957323512569887),(1765,11806425149670160719904),(1767,26296202859679909463449626),(1769,23878056036510077672480790),(1781,747805852612901954708832616486),(1797,108202661326189092844003375),(1805,391856603189739542),(1814,10551893420373096783894),(1815,86441406191725022686732313),(1825,13577312604387052888111),(1827,34156139315207796238442528),(1832,34154552733070276633559054),(1837,26296534905579585715617823),(1838,37783396393906147640672288),(1840,8117346603139205382289),(1842,102814740168782),(1845,1139543212648317083),(1846,132504104444049),(1849,8117382631936224346265),(1850,255042247670909137507758366745),(1853,138554573144176),(1854,13872496536164938293303),(1858,1116992768381034553),(1880,136355146842232),(1881,15704997918),(1884,16913350842),(1885,128658297012326),(1886,138548935098401),(1887,128655344189494),(1888,16913350686),(1889,1080963428250927248),(1891,102258474082319),(1898,1058457524204880006),(1899,12322888959833657188366),(1901,105563317084191),(1905,10470228001),(1907,34155401386880458299793430),(1911,132504104591520),(1915,1116994972370542650),(1922,869295894964707473),(1923,10201727009),(1925,1053957773539303562),(1929,12281905238),(1931,534854175943384603354314457224),(1932,138552827338838),(1933,132504104468526),(1935,1058470170803527819),(1939,12322934004626561294350),(1940,31133086873890827478319136),(1949,102264246001680),(1951,102264782872600),(1955,1139543208419590174),(1958,106114751733806),(1960,569510453225519528251844984854),(1962,1135024762164027481),(1963,138554572169328),(1964,138555109081203),(1965,8855473062466562695215),(1973,1035883992542601231),(1977,16926990787607296603275286),(1980,1139543212648112304),(1983,8486322008206566809616),(1985,8633859946850014077069),(1986,1022419930287661190),(1988,8855473083357954695207),(1992,255039526444008785631066185753),(1997,1121528814205796521),(2001,96768432914478),(2006,569517102317698549896393785358),(2009,255039526407083772286255489046),(2017,12322785372643577421855),(2040,10551893420373029634070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c0d581470259 0x3ac42eb82f101f6 0x10a445b40fb811a 0x1b94504849100c2) (w 0x1b8439880ed0a02 0x10a20a3c25b011a 0x3aec75f81ab823e 0x28240768501028e)) (q (w 0x51e046825b0dca 0x2340e7c06102f1 0x7de0c48ebe83a7 0x3ec0a3819903a6) (w 0x3ee09a807f011a 0x3afc17783551b9d 0x3b4280818b004a 0x7da0a3c08d121e))) (q (q (w 0x1cc43708199039e 0x1fc04680fb028e 0x11cc26840fb826a 0x2d1c255823f1c36) (w 0x253c45f83ef05a2 0x4d412d89331282 0x1de437389e301f6 0x51e03f81990dc2)) (q (w 0x13bc2148d211279 0x28243bc81470317 0x1840cc86e50dc2 0x1fc12d80ed0a02) (w 0x16cc07d808d026a 0x368403081a281f7 0x140404688af118e 0x4d403f80fb01da)))) (q (q (q (w 0x373c28040fb811a 0x3afc07682ef06aa 0x68a0a3ceb1004a 0x255c46083550312) (w 0x4d40a380fb11b2 0x1a03fc08d00fe 0x315c233843f00ca 0x264207dc11d000f)) (q (w 0x235c4648e5d020a 0x23407641058a02 0x22a41a08105028f 0x1fc343813500fe) (w 0x56c2ad882280ff 0x10a40bc41059186 0x73c0cc86e51412 0x1a1c4778105026a))) (q (q (w 0x96c47288ed1186 0x41603f88dd011a 0x23742808c9d032d 0x99c5a1413581da) (w 0x51c280417989de 0x23a4114813502f2 0x219c04688dd020a 0x96c47288ed1186)) (q (w 0x1fe03f80f300fe 0x175c21b82f105e9 0x4160da807e811b 0x4d646b868712ad) (w 0x35941f1808d192d 0x404611408d8a7e 0x40627787a50f4e 0x4042f785cf0929))))) (q (q (q (q (w 0x23447482290b16 0x2ec07986870642 0x1434461886711ba 0x23b42e9825b11ca) (w 0x1fc0188c63020a 0x286c09e805a80ff 0x3ce16183c08177 0x3ca082c379118d)) (q (w 0x26408d40f386a2 0x11941f681d88133 0x1b9c21989e30ea2 0x104a08dc19d04f2) (w 0x51e55b8d4b050a 0x2aba0c4c65500fd 0x1fa0d1c5d715fe 0x306419741cf80a6))) (q (q (w 0x7346c78a2105a6 0x76608f823083a7 0x7c79f81d31e75 0x197428088c902be) (w 0x3cea00fc8d7076a 0xd1408284750482 0x1a4c0b8415f8076 0x14c4296842d03d2)) (q (w 0x57c2a784630a52 0x1b844f18779169a 0x4b47168ec70dce 0x1ac3448821003e) (w 0x76434588cb11ae 0x34200fc0d31616 0x7a068c7d50392 0x34c1da83f70ca2)))) (q (q (q (w 0x5fc0fa881e803f 0x54169832e82bf 0x6845108c5f1b1e 0x1a2c03583a2802b) (w 0x10641e2401f803e 0x1b6346806c82e3 0x6541c883931505 0x74e0188c63023e)) (q (w 0x112c0cf838f137d 0x7e00f80d2833f 0x1a9a067c0cf129d 0x14fc5598c5f185a) (w 0x24420ecc835102a 0x1dbc2168d4508be 0x7a628080530326 0x2acc278848d0bbd))) (q (q (w 0x250441a81d9121e 0x2acc15086a683b3 0x7640a981f78a7e 0x554029801f03d2) (w 0x7dc4a841538a02 0x140408f815318ce 0x1a1c345815501da 0x7dc40f415382b6)) (q (w 0x5540ad8153036e 0xa9a0a9c68b076a 0x14c4fc81350852 0x2eec259821c83b3) (w 0x11cc1f78e1b1a42 0x2504499890f047e 0x7a628085b3003e 0x241c256858b0455)))))) (q (q (q (q (q (w 0x11fc58b847908fa 0x7a42778bc90316 0x7a600f850100a6 0x1de40f480cf1279) (w 0x1b844be8a0913c6 0x47c5b686e50dce 0x14c00f80ed0a02 0x22bc68c8178819f)) (q (w 0x217c07688bf0a02 0x1a1c0a980cf116e 0x7c1da868b00a6 0x76c0b340cf80da) (w 0x34606881bc82a7 0x3440b3c1a115d5 0x34606781af0366 0x39cc0bccd291249))) (q (q (w 0x29844fc853f1cc2 0x74c6d38f7f12da 0x7c0d980d1025a 0xc4631811f0342) (w 0x6540aa83b500e2 0x3461c98391019e 0x59c78380150379 0x3dfc62a819e82cf)) (q (w 0xc4631811f003e 0x4b406883b500e2 0x76e06781b302ce 0x14fc1f18b5d02f1) (w 0x7c4b689f9105a 0x34a4006886e82f3 0xc2c66883e316ba 0x34ec40388270a7e)))) (q (q (q (w 0x5e4104819f0136 0x47c0d481af03b6 0xed4038803118c6 0x1a2c0b3812d01a2) (w 0xa4a067c06d019e 0x57a068c3b516be 0x720afc3b5023e 0x22247aa81f50032)) (q (w 0x4d40928381054e 0x14c00f80dd041e 0x55416a806d0d0e 0x3b4280815b02be) (w 0x6da00cc0cf0d16 0xed40aa801901ba 0x1a2c06782d500da 0x14041da80608033))) (q (q (w 0x3040ec401d81da 0x1860768501003e 0x740cc86e51412 0x33c036868b0032) (w 0x6dc69d8da68033 0x107c63240dd93f2 0x15541578a61103e 0x175c0a38413092a)) (q (w 0xed4076850101ba 0xe4c00e812d003e 0x376345815b0722 0x67a00ec68b0039) (w 0x4964fc8d3b0412 0xb8416d84151ad1 0x7642eb81470826 0x1a2c00f808b0a02))))) (q (q (q (q (w 0x740cc86e51412 0x33c036801901ba 0x68477780ce8033 0x5e47bf401d8032) (w 0xe441c981d31b4e 0x1b4345801f032a 0x318c08f81a90366 0xed400c80710062)) (q (w 0x1aa2045c01d025a 0x49406ec5d7018a 0xc4631811f003e 0x4b41da801900e2) (w 0x22c067806d003a 0xcec18882448033 0x1741048097067a 0x7cc2448aec803b))) (q (q (w 0x1e7478b8109039a 0x834432804b0832 0x137c251849909c6 0xb44af836915fe) (w 0xf4175806b068a 0x234c46387a91006 0x7c467805311ae 0x22a408f85010216)) (q (w 0x6419a83b50032 0x10b45338552807b 0xb40ce82790dce 0x231c1da82eb0526) (w 0x235c00f88cf0b16 0x2ca2025c01900a6 0x3b428088c907de 0x231c082803d0096)))) (q (q (q (w 0x14c00f88cf11a6 0x9b4785403d8032 0x940138309001e 0xed401e8eb90076) (w 0x7340278f16807b 0x128c24c8c3f041a 0x9541b48711045a 0x1ac01688c7020a)) (q (w 0x14c46b88d30b16 0x233c01e812d0412 0x47c280810b003e 0xed4454810f1006) (w 0x12e00c83350032 0x1c940cc801d0339 0x19c08d405d8dd6 0x2f6413c84b30882))) (q (q (w 0x4147638db71dce 0x232c2d9804b118e 0xf4096820911a6 0x6446783b51152) (w 0x1e0c117404b803e 0x47c290805d0a52 0xc24280826d01e2 0xec012802701da)) (q (w 0xf4096804b1d72 0x64454801f119e 0x4b2013c053076a 0x1db44f18fc302ce) (w 0x231c082842907de 0x14c46b801f119e 0x22a40188c63023e 0x9e00c8027076a))))))) (q (q (q (q (q (q (w 0xb540d18d2914b9 0xbac1a285d706ee 0x200c19a803d80a6 0xed4454801f021e) (w 0x3052025c019004e 0xb4216805908d2 0x3444e98ef705aa 0xbac1a2803d06ee)) (q (w 0x3a201ec8c700a6 0x67404c80871a7e 0x1dc407686eb0a02 0xed445482d500c2) (w 0x9c01e804b118e 0xbea02cc01f0032 0x1c4c19e8259000a 0x1b9435989e90dfe))) (q (q (w 0x2f64139834f06b2 0x3b1c6e98a051c5a 0xf402c812d0412 0x218c46588c70096) (w 0xed4454801f119e 0x9c00c805311ae 0xc4435a40058b66 0xcf419d827301b6)) (q (w 0xa6c14c8ff1040a 0x1dc450d86eb0e4a 0x8244638ec70852 0x5408f806b025a) (w 0xc463183a30376 0x233c43188cb000a 0x235c1da88a9003e 0x4b2002c01900a6)))) (q (q (q (w 0x1740ce833d1a82 0xb943b886eb0e4a 0x233c463814f0852 0xbbc013805311ae) (w 0x3b4280811f004a 0x22a400f80050076 0x1ea00ac3b50032 0xec00a83a3018a)) (q (w 0x6401380051d72 0x7e43634005876a 0x141be4015813a 0xfbc12984d08033) (w 0x13b427584730916 0x17a427780cc803f 0x210441c80ed0a02 0x351c689884f108e))) (q (q (w 0x14c42b4027800a 0x9e0028019004e 0x3046a5810719d1 0x140138cf500a2) (w 0x1c9405540198032 0x1475940278ee2 0x141da883f0032 0xf61be8d128033)) (q (w 0x87a025c2d30259 0x99409640518522 0x186109812c80b3 0x9ba035c2a50259) (w 0x98c096407b8522 0x27651c812c8117 0x4b2055cb8b0259 0x1cb409640c19366))))) (q (q (q (q (w 0x33664f812c818b 0x4b2067cc8d0259 0xa4476140d19b0a 0x3a6108812c81b7) (w 0x3e0a082c291028d 0x2fdc09641078522 0x46e12f812c8213 0x4b2092c9ed0259)) (q (w 0xa4411140438086 0x51e25a812c826b 0x4b20a7c4090259 0x108c096415b851e) (w 0x59e17b812c82bf 0x4b20bcc3f30259 0x28c09640398072 0xde01b812c8147))) (q (q (w 0x4b20cac2830259 0x2f4096419995d6 0x5360a6812c817b 0x4b203bc0770259) (w 0x44c096419d9b32 0x4b60a1812c8227 0xa4a0a1c03118c5 0xec20cfc031076a)) (q (w 0x82469e89a30886 0x9f424a81bd0332 0x4045a285f50b9e 0x1a4442385e91a8e) (w 0x16cc42588390342 0x214c2c5814309de 0x140cf884f10ae 0x4060028cf50032)))) (q (q (q (w 0x40467a80dd0031 0x21040368053000a 0x1401e4019800a 0x1a0c06940198032) (w 0xed400c883e807b 0x4dc06c4005800a 0x2774690854b0286 0x1ee43e08a3f141e)) (q (w 0x212200cc58b0ce6 0x351c00c84ef01da 0x20e4429837d108e 0x1fc1d6884f10ae) (w 0xdf2036c333000a 0x6fa06cc00500fe 0x175c2e9814519b6 0x3b4236801a8203))) (q (q (w 0x124439c89dd025a 0xbc4080855b1032 0xccc03680d90bae 0x1403f88571086) (w 0x1554705801a825b 0x259c096810501da 0xbc408084910e62 0x211c2eb88430666)) (q (w 0x215c427806d01b2 0x1fc67a800500fe 0x2d45e4406d800a 0x2ee424b40b589de) (w 0x19c40fe8119095e 0x1ee470584db09ae 0x1c8c4fd89a916b6 0x13ac04140d98e42)))))) (q (q (q (q (q (w 0x14e029806c8107 0x14029817506f9 0x12444ef80b480db 0x5d40368d128203) (w 0x14c3288053000a 0x1b615e85f080a7 0x3692082c5cf08b1 0x3f4135412d80a6)) (q (w 0x14fc559818d098a 0x4b609680de81fb 0x1403f80531d65 0xf442c4053825a) (w 0x140e7883e807b 0x37c03f412d80a6 0x78c0298005107e 0x140c4837c80a7))) (q (q (w 0x1b2002c053025a 0x75410040538b12 0x226044894280ff 0x4ba096c3870009) (w 0xe741cc80f10a36 0x5e42e680f1800a 0x4be002805905d6 0x4de00280ed0051)) (q (w 0x59c084843906c5 0x3d3403580cf00c2 0x16405484031ad2 0x5da0a2c00502f2) (w 0xabc2bb89670452 0xab47d181fd03fe 0x239403487450b16 0x4dc37988e911da)))) (q (q (q (w 0x1402c85b30d22 0x7bc1914175825a 0x3e8c0b582af0a1a 0x2394034858b07a2) (w 0x5d40a288e911da 0x1a60028059025e 0x1f8c15782c517bd 0x654068806b0ba6)) (q (w 0x23b4472858b00f2 0x16403483b50236 0x18c414f4069800a 0x35e42d485ef0c66) (w 0x1cd439b897d14ce 0x21b448184870b16 0x173c742890b121e 0x34600282eb024a))) (q (q (w 0x28fc00d802d18e1 0x2d145b187a507de 0xb412b41458b16 0x554067801b055e) (w 0x214c28c839d0226 0x141db80591176 0x247c375805482eb 0xda42f9802d0f5e)) (q (w 0x33c28e8473055e 0x51445f839d10ae 0x1734216817501a2 0x302428681250b9e) (w 0x1a41db805905d6 0x424340d1800a 0x241c0a2c82d06aa 0x34445b89411246))))) (q (q (q (q (w 0x1a44604850d02ea 0x1642d982eb02f2 0x3460028069076e 0x211c08980ed1201) (w 0x141db8da1115e 0x2d641f7845282eb 0x1464089891a82ef 0xedc45d80ed10a6)) (q (w 0x13bc7944113800a 0x27421680ed0036 0x140bb84730b9e 0xfbc0ae8054813b) (w 0xab407681ff0036 0x27445f8857006e 0xde002811300b2 0x22dc4a089230289))) (q (q (w 0x7f40ba8113006e 0x3024379850d0e8a 0xedc02c85b30d22 0x4b400280d100d2) (w 0x5e41248398806f 0x1402c80d1006e 0x14086811a806f 0x15410c890680ab)) (q (w 0x1ac2168087055e 0x1dc2e685cf0182 0x46c02c82eb024a 0xdc0f18005006e) (w 0xdc09780de806f 0x2cd201bc0370caa 0x2f1429f8ab315ee 0x156002816b0db6)))) (q (q (q (w 0x302400240698a1a 0x2761ce8004810f 0x12068c2fd0009 0x794002410d85fe) (w 0x46e13080048227 0x12092c2690009 0x5bc002405980b2 0x5160b68004825f)) (q (w 0x120aec16b0009 0x58c002416b872e 0x5b61cc800482c7 0x120b7c39f0009) (w 0x4b412c41758736 0x62609682fa82ef 0x12056c0ad0009 0xa8c002408b8116))) (q (q (w 0x6563ab8004831b 0x120cccad30009 0x304002419f96fa 0x68e67780048183) (w 0x120dbca7f0009 0xd9c00241bb9952 0x74e6c08004839f 0x120eacd5d0009)) (q (w 0x4b46f541d99992 0x316062800483b7 0x12066c0cd0009 0x4b412140cf819e) (w 0x7a6732800483cb 0x120f7cf850009 0xe2c00241f59e3e 0x7e619f800483ef)))))))) (q (q (q (q (q (q (q (w 0x120ffc3d10009 0x8400241098212 0x8063c980048043 0x12021c0430009) (w 0x2a400242058d7a 0x53e0a780048153 0x12107cc6b0009 0x4b418b42118f8a)) (q (w 0x44608880048427 0x1210cc3f50009 0x100c002421d87fa 0x59e0b38004843f) (w 0x120bcc1790009 0xe40024223978a 0xa601480048073 0x12051c0a30009))) (q (q (w 0x4b40614227844e 0x2f605e80048187 0x532071c0e30009 0x394002414d825a) (w 0x1de03b800481cb 0x12115c6db0009 0x4b400e40058162 0x176096805c803b)) (q (w 0x2c6115853f038d 0x207a096c0370075 0x71e45f88c10fa6 0x8be342835511dd) (w 0x5ac657828d111d 0x4b404580ad004a 0x65c5a34231806e 0x3b0437e818509de)))) (q (q (q (w 0x65e2cb8e7b02e6 0x4b4076801b0462 0x8c609680df006e 0xb42120c12d01d9) (w 0x25041f789a51742 0x1de40a5818b0a52 0x14646d08a0913c6 0x373c37286e70dc2)) (q (w 0x70a0a5c11f16da 0x22e4514858b07de 0x22ec45f88b7115e 0x13bc00c418b8036) (w 0x213c42b8d47075a 0x664298839108e 0x640a581550139 0x6c01282ef0316))) (q (q (w 0xdc120802901be 0x6a0a5c231025a 0x52c12080df032e 0x1a20a5c12d006e) (w 0x205a034c0310052 0xdcc098815b02e2 0x68410282190d0a 0x22c0568037009a)) (q (w 0xc82056c14b00d2 0x13403480ad0d0a 0x3af2034c14b006e 0xc401480870d0a) (w 0x21c286404d809a 0x52c01b8069009a 0xdc024812d01be 0x2504228890e806f))))) (q (q (q (q (w 0x168451484ef10ae 0x164012404d8036 0x2b602c803a80d3 0x5ac056827b195d) (w 0x1a602c808b00d2 0xbac02180730525 0x91c0fa40ad806e 0x1840b38ed503a6)) (q (w 0x57c18a806b0156 0x2b40b68113031a 0x2b60348037017a 0x9ec0cf412d8076) (w 0x3e8c03081eb00ea 0x6340af831500d6 0x2b409680250226 0x18601b80bd00d2))) (q (q (w 0xdc10080c50a19 0x226044891080d7 0x7fc06781030d06 0x194c02c806b0086) (w 0x18401b80df1586 0x10c1b780608087 0x53c17580768087 0x18602c810903ee)) (q (w 0x33c23d81cf02d9 0x12402c80e900c2 0x52201bc043006e 0xe602c80390376) (w 0x239200fc01f1a41 0x23b445588dd0356 0x93c19283c68087 0x66c5b6817c8093)))) (q (q (q (w 0xac01780c080c3 0xbe1178a8e8057 0x1ae0a2812f0f01 0x22c01b865d0729) (w 0x26604c80ae80ef 0x1da056c1090049 0x22c02c8b8d00b2 0x27401b80d3015a)) (q (w 0x1de4ff83bc80b3 0x1432045c35502c9 0x7840b640ad82ba 0x164097814500d2) (w 0x39436581f8815f 0x1a40518059019e 0x21fa05ec0af006e 0x18603086e10ef2))) (q (q (w 0x6c0fc86cb029a 0x2bc05180bd0cba 0x55401b815d019e 0x28e01d806900b2) (w 0x2adc2eb80211ad1 0x6c030803c815f 0x40c23d80af0cba 0x1640aa815d019e)) (q (w 0xdc03480a3028e 0xac01c40618076 0xc9c78381bd03de 0x3341e2816d0096) (w 0x67405481791ad2 0x2b40d0803701ca 0xec030806900b2 0x40c0b180aa8057)))))) (q (q (q (q (q (w 0xac78d85d30a1a 0x1a402c80610342 0xdc32f803701a6 0x762015c0370ca2) (w 0xcc4144807b0b82 0x194c01bc00f0056 0xe60ba8029049e 0x23044a181330fed)) (q (w 0x1cc78c86831eae 0x16612781748097 0x18602581cb02c1 0x21644a182cf1221) (w 0x139c00d86830786 0x151426383dd07fe 0x1840058199089e 0x12c08d80131a52))) (q (q (w 0xe40ba840503aa 0x16410280590056 0x28240264039813a 0x5d401b824e8097) (w 0x210c45088aa806f 0x16600d8c75193a 0x352448883550c91 0x230442c894311de)) (q (w 0x3d6478c86831eae 0x26d4110406180e6 0x1a615e8295052e 0xdc01c80610055) (w 0x47c011801a806f 0x22ac63a820917b2 0x186015884311ca 0x21c201bc0370139)))) (q (q (q (w 0x18c3ad40a388e6 0x248c000406780ce 0x81c08a806303ca 0x294c12b8da30412) (w 0x1a441aa89bd1ca2 0x601582bd03ae 0x76a031cd190be9 0x2f62054c2751882)) (q (w 0x6c445540ab8362 0x184c3298058815f 0x38b437289e9067a 0x22ac10488dd015e) (w 0xe4015884311ca 0x143c40340af806e 0x6c5a9809b0de2 0x28b4627820d0ca6))) (q (q (w 0x8244da8b9f0e1e 0x2f601582bd161a 0xebc0ab81590131 0x28b454b89c90696) (w 0x1c3c04d89d7105a 0x248c03489070162 0xf5c11280bd10ea 0xdc01c824d0236)) (q (w 0xac05782bd0076 0x3c9c5604099813a 0x22bc5fd828b0ebe 0x26442f88b3116e) (w 0xac05782bd006e 0x149c1f888468133 0x1fec32980ef0036 0x1cc46278b51041a))))) (q (q (q (q (w 0x322c387898d0eba 0xdc126811b136a 0x2bc15e803b161a 0xac04c883f109e) (w 0x18444b38aa28133 0x8244de843d0e62 0x9dc62080c2815f 0x26604c809c817b)) (q (w 0xdc12687610155 0xac7c488bb10a6 0x3eca01bc09d0132 0x21644a18911023e) (w 0x3c6434188c11312 0xd2c19b409980e6 0xdc04c40ab85e6 0x143201bc0390056))) (q (q (w 0x684619803101fa 0x306126816e8133 0x30e34180990641 0x1ea01bc039006e) (w 0xf9c1278413001e 0x3e04e817506da 0x233201ccf6b0055 0x1ee5a986e713c6)) (q (w 0x16943008469187a 0x3c64445829305c2 0x83c341800f00e6 0xcc2062c03b05d6) (w 0x22c7ac40cd8bae 0x3340398f1911de 0xa4a067c6830076 0x36c2067c0cf005a)))) (q (q (q (w 0x10b47bc8469055e 0xb7412683d71f36 0x2adc2eb81c513a6 0x296a074c20f0056) (w 0x47c03d85a50da6 0x3a40398f191116 0xec107868303f6 0x244203dc02b0412)) (q (w 0x33c03d809b038a 0x1a0c0158209018a 0x33203dc2eb0076 0x23045fd80c581d2) (w 0x1a0c17581fb0056 0x312067c0370076 0x1ec4a189070136 0x1a0c17581fb0056))) (q (q (w 0x17e4066407b8076 0x1a0c067807b10b2 0xbac01b803b041e 0x222c0f383c280f7) (w 0x684341800f0262 0x3163418320801f 0x83c03d800f0185 0xbac01580370076)) (q (w 0x20342c48186801f 0x93404e403780da 0x1ee08a82e880db 0x30e674832902e9) (w 0x2ec0c887af006d 0x2fc67188e50b9e 0xde49e89230056 0x11c08580b7007d))))))) (q (q (q (q (q (q (w 0x77c15980db07f2 0x93409283c7041a 0x6dc1f2810d088e 0xac0148175013a) (w 0x414b4047961a 0xd544de8731131a 0xdc4a0804711ca 0x24f401581f300a2)) (q (w 0xde42780390186 0x239401cc1b7078d 0xabc209893d057a 0xde0158943006e) (w 0x3c6408f8dd31221 0x2de341802b00e6 0xec01582090186 0x3340618858819b))) (q (q (w 0xaa066c6830076 0x5ec0c140238046 0x27474280b10f8e 0x194c4998885129e) (w 0x8c1e083bf06aa 0x28b4398801b0336 0x11c387898d023e 0x82405b829914b6)) (q (w 0x1bc2011c03b0056 0x201c72d8da10602 0xa448588dd173e 0x8c016809b0036) (w 0x7cc02880b7161a 0x8e01582090076 0x215c194814119ad 0x2c642980bf02ea)))) (q (q (q (w 0x338c0c385cf00a5 0x39445a883ad0ff6 0x1cc43d280b11086 0xac1048299131a) (w 0x14a4723405390a6 0xeb46718b6f0b9e 0x211c2f48843015e 0x14c016801b0052)) (q (w 0x334011885310b2 0x1a2434180370056 0x2f62011c00f0076 0x3c6408f802b00da) (w 0xac029cc3d00e6 0x1b601d84130d06 0x19a029c68300a5 0x237403081770452))) (q (q (w 0xae415a86ed0e02 0xc3c474886711c2 0x18601582af0072 0x194c00d811f044d) (w 0x2e421540678056 0x15c3c383f9007e 0x8f4284804f0656 0x69c50288110216)) (q (w 0x6c1f2820d1216 0x16b44a785190116 0x24ac05386b300ce 0xaf415b82b110fa) (w 0x7cc028830f00c2 0x256c58680370412 0xfe01582af0072 0xe401f809b1359))))) (q (q (q (q (w 0xdc104806d00a6 0x3c01d86890d06 0xde01182af0056 0x216401c84131301) (w 0xac01182af006e 0x8e341803b001e 0xec014802d008d 0x338c2e78e42806f)) (q (w 0x22fc2c58062807f 0x1ebc45d88af007e 0xaa01fc8b30176 0xfc455404797f6) (w 0x1a0c460802b006e 0xaf401c88aa806f 0x22ec0238037055e 0x22dc41f88c10186))) (q (q (w 0x14401d86830046 0x8e015800f03e6 0x3c06281b70791 0x262007c0230342) (w 0x8c00780310052 0x2284309844a801f 0x3514104811f0136 0x1372011c8c11222)) (q (w 0x8c42c40378192 0x1a0c0398f191286 0x8e00781550056 0x38a01cc2eb1cd5) (w 0x25bc3954047839a 0x11c40682bf0c16 0x2b7c216809e809f 0x13c7ad87ed08ee)))) (q (q (q (w 0x24f4483882d151a 0x25f426982eb0056 0x194c016819b0dca 0x1240b6404f8052) (w 0xa6414d82af049a 0x124104804e8093 0x66c373870d1cd6 0xbac0158029005a)) (q (w 0x13e0a2815d02aa 0xd2c1d781050b8d 0x372c15e824d0002 0x23944168069137a) (w 0x299c2d9802b127a 0x1b8439886e70e1a 0x137415e88a48003 0x112c14c861300b2))) (q (q (w 0xac0d280010412 0x8c735804f02ba 0x1b94504811f05d6 0x6c5b686e70e1a) (w 0x8ea028c00f02aa 0xaf407980ab00f6 0x368c481886d1b96 0x26c04b876118ea)) (q (w 0x27a4386873100a2 0x2db437286e70dc2 0x13c0aa802b0036 0xbac00780231cd6) (w 0x42c11684e680a3 0x14640d38f731022 0xfa4070802b11d2 0x147432989ad1b72)))))) (q (q (q (q (q (w 0xa6c12685cd085a 0x4f400082090532 0x66c373870d13c6 0xac57f8051005a) (w 0x39ac027815d02aa 0x6175800f0046 0xf1c15784730be9 0x13e2c587970692)) (q (w 0x211c027865310ad 0x214c4c68a1b0f4a 0xb40a28e6b0092 0x8c00782eb0052) (w 0xac000884f0412 0xa540548dca8093 0x23a027c2bd01e6 0x1c3c1d6875d1e4e))) (q (q (w 0x211c10482991ca2 0x1460158843057a 0xa5402780bd0d7d 0x1e9400f404f857a) (w 0x263400fc75d13ba 0xd2c6a3804f0e1e 0x6c2f480af06a2 0x211c028802d012a)) (q (w 0x1244218e6b10a6 0x20e4425884f0412 0x3c175802b0002 0x48a000c0230b66) (w 0x22fa024c02901e2 0xd2419688011076 0xabc3ef83c7008e 0x93408d829712ca)))) (q (q (q (w 0x66c373870d0092 0x554014802d115e 0x4bc0a288610056 0xfc1278210808f) (w 0xac45d82bd116e 0x51402388ab17f6 0x22dc41f80391176 0x3c01580230002)) (q (w 0x2d442440018076 0x1ce44ee85d70cba 0x210c0598f470922 0x2cc2fc83ad01ca) (w 0x3e000803b01ca 0x19744248d471791 0x215c4de873913ba 0x210c0078853075a))) (q (q (w 0x1944015800101ca 0x120c529400f8002 0x93401081f88047 0x1c3420982af052e) (w 0x197400d8b530dce 0x3c00085d70056 0x8cc62a40218076 0x175c000802b0042)) (q (w 0x197400040218076 0x19bc27983d88073 0x182c179894f0ce2 0x47c6378a53137a) (w 0x1b8439886e512fa 0x9d40c7403f96a6 0xd5415e8dcb0566 0x1cc401f8e850a32))))) (q (q (q (q (w 0x47c5a981a50dc2 0x3942b880390036 0xac010800f0002 0x1de41148bc8807f) (w 0xe400d8b530dc2 0x4072803f11da 0x49a01cc021001e 0x6c39a811f09de)) (q (w 0x243c6d0802d0782 0xe404d8c75135a 0x84007800101ca 0x1944000400f8056) (w 0x6a007c00f0043 0x16c3c1865d04fe 0x22cc42f88bb057a 0xac45f80e51156))) (q (q (w 0xe6222847e805b 0x16c3c188bf0036 0xb432e8413055e 0x217c41f802b17f6) (w 0xec07288ab1166 0x3e00780210002 0x1de448881931a41 0x2d4c37086831eae)) (q (w 0x3c328865d0036 0x4007803d0002 0x2eac23581dc8043 0x386c5e4848f0c12) (w 0x24dc48881931682 0x1a0c7ac897d0ef2 0x47c5a986e50dc2 0x17b42b8865d0036)))) (q (q (q (w 0x400780210ca2 0x860078001007a 0x26c00786831221 0x742010c0210056) (w 0xb61d984f506b6 0x3c00080210079 0x21a000c00f0902 0x45c58b400f80aa)) (q (w 0x7c424982370372 0x2f24298852d08fa 0x2010c4ef047e 0x4bc04e403d8cbe) (w 0x1984000403f824a 0x12632a8000808f 0x237c027c4ef027d 0x239447488dd11da))) (q (q (w 0x1a8c2e783a480a3 0x27c616842d0a2e 0x34404d847306d2 0xac15e82eb0222) (w 0x16a4553834280a7 0x1e0c3d787c30a9a 0x1dfc010405589de 0x2ec6e580910126)) (q (w 0x5c44180550e76 0x2404413807909de 0x241c481886d121e 0x16cc01582bd00a6) (w 0xed4028800f0d22 0x1ec42af8ba08043 0x1d7c3b887831b76 0xd7c1d583bc80a7))))))))) (q (q (q (q (q (q (q (w 0x154602828a80ab 0x66c08b815901ea 0x14c39d86eb1c5a 0x24f441882ab002e) (w 0x242c4a7891b06ca 0x84495887d0ec2 0xac007803f00a2 0x11c01e8001076a)) (q (w 0x64c09f400f8092 0x3d6478c89431222 0x12400786831eae 0x215a007c03d008e) (w 0x19844248655009e 0x211c01e884f0002 0x3e01d800f10a6 0xef2010c3ef01f5))) (q (q (w 0xac415b821b10ee 0x1cc43bc803f80fe 0x36ec4f38296808f 0x93420988df055e) (w 0x274c55b8661085a 0xec1da88dd0056 0xed447282eb11de 0x41da8c750d06)) (q (w 0x13e01e802b001e 0x104c6dd82af0141 0x25044e98f13085a 0xbac442893312ae) (w 0x73c0ba40518056 0x36c4234843700a7 0x104c216824d055e 0xac4e98ab71cd6)))) (q (q (q (w 0x282c2144057841e 0x123c11a405b9c5a 0x19c433687b106be 0x1d64235897d1412) (w 0x1861f78dbb167a 0x31c1eb8035068d 0x2ccc042821708d2 0x17340aa815d02d6)) (q (w 0x4a4005800907b6 0x28243d8400b808a 0x36ec03087590c12 0xabc158800b085a) (w 0x102c4e4400b8136 0x1d7c6dc8007085a 0x16c08b800b0516 0x2241f7837f0786))) (q (q (w 0x24dc0398f191eaa 0x7ec02b89431112 0x26c175820f0b66 0x14407b80170056) (w 0x14c0f98330800f 0x1c4888e6b0bae 0x1240078001041e 0xec027803d05d6)) (q (w 0x2e06a8020800f 0x14a003c683000d 0x15c2098c5505c6 0x434188591cd6) (w 0x83c0158007108e 0xec007803d05d6 0x1e05680988003 0x143476d815d01f9))))) (q (q (q (q (w 0x3e01881a10052 0x23bc09c80ff0fed 0x6bc0d481b3001e 0x21a007c6830002) (w 0x200bc223088e 0x3140004007800e 0x3c1db8007800e 0x6841e681bc801f)) (q (w 0xc40148d428043 0x6000800f000e 0x1e6d1885b100d 0x37a007c3ef006d) (w 0xb3c40040298002 0x78a01acb1d1f5a 0x407640378002 0xf600080d28077))) (q (q (w 0x1d8445d8f8902c9 0x159c38c86cf10a6 0x340c0698c331822 0x4015803b0036) (w 0xb3c47240498052 0x13e42188dd100a 0x167a011c09b0045 0x20fc2f488570426)) (q (w 0x221a028c6910ff6 0x1f9c48782f105ea 0x13c0288d8b0046 0x6c0bf8d03007a) (w 0x30cc02485d70076 0xa460880010056 0x23747c888e48047 0x12640288431156)))) (q (q (q (w 0x8e00081e30045 0x13e4038353115d 0x14e3fd8353107d 0x1de413986bb00fd) (w 0x8243708f5117b2 0x27341ab834d021e 0x23bc63a88e50092 0x238445588dd100a)) (q (w 0x15e619884310ce 0x2034491803f1285 0x26c5298a050412 0x38b437087790e62) (w 0x200401f88c080c3 0x1de409e80611166 0x1b9c370870d0e62 0xfe04d8a531c5a))) (q (q (w 0x280419d89fb008d 0x1e0c34d8b0e808f 0x241c488805d00ee 0xfc40388af1b46) (w 0x11a01fc02b0002 0x20fc42788590412 0x20e442587fb108e 0x203201fc02b007e)) (q (w 0x27a40158353001e 0x22da007caf11412 0x1b940078801059e 0x3e224802b1c5a) (w 0x5fc01f804f00a6 0x30cc02b803b0036 0xdc01e80230056 0x12406f8c108047)))))) (q (q (q (q (q (w 0x30cc000802b007a 0x11e33a8acc807f 0x3c00182ef0069 0x5fc00d802b0136) (w 0x27ec048812a8007 0x341400381650e46 0x201c4578da3009e 0x5fc001890310da)) (q (w 0xac01e803b0036 0xe01f8c330046 0x2cc2fc80d300a1 0x5fc0238ec110a6) (w 0x1fec41f803b0036 0x4619803f0006 0xe01b802b0046 0x175c41f810110ad))) (q (q (w 0x1edc3c1855e800f 0x8e0008136801f 0xdfc45b40358006 0xfe5fd88af1002) (w 0x1de423f86951511 0x1b844a1894112fa 0x11e7178e750dca 0x17434a878308fd)) (q (w 0x241c4878911005a 0xac00080471b46 0x205402d880c805b 0xed4015802d100e) (w 0x9c2cf402d8006 0x1fec2f4884f10ae 0x9e01a802b005a 0x340c013803f107d)))) (q (q (q (w 0xec00d817f0052 0xf400183b50056 0xb60c08942804f 0x3b8c78380010009) (w 0x368a001c003004e 0x1672d8a530136 0x24f45a989771545 0x9e4298761114a)) (q (w 0x237402c848d06d1 0x7a01ac02b18ea 0xdc200fc79512ce 0x28140fe82730696) (w 0x2d4c0208bd91ba6 0x3e244958027023e 0x23a43b0887d1216 0x9e015800110a6))) (q (q (w 0x36841aa8db31ba5 0x47c01a82bd000a 0x9c00c801b0056 0x16cc000803b0036) (w 0x6a00cc029007a 0x2fec15e8d190c82 0x22fc45d88af116e 0xac00c88ab01da)) (q (w 0x66014803d0002 0x2374476805b11c9 0x140d68670804f 0xd5427780e71cfa) (w 0x26c0d28e1b1282 0x47c71686e512fa 0x281404184da806b 0xd410483ef1a7a))))) (q (q (q (q (w 0x134246816908d6 0x38b43728a0915e2 0x6c08f802b0136 0x104c34b8d44806b) (w 0x1dc43e1867109b6 0x1dc02e84ef055e 0x368c483890f000a 0xac01380351b42)) (q (w 0x6c08f85ed0002 0xf401480190076 0x397407c82d8800b 0x215c00384ef10b2) (w 0x6c0028843075a 0x1601480190076 0xabc15d81bf0fbd 0x1e0c01c40078056))) (q (q (w 0x175c17880070516 0x22cc42f80010056 0x1e0c34b80ca800f 0xd672e854d0e52) (w 0x1bac51f800b0335 0x2a5a005c7830ef2 0x6e435d8c0504a2 0x11fc15482390d36)) (q (w 0xd841af800b169a 0x47400388c1006a 0x22dc5fd805b022e 0x22ac45f8a29115e) (w 0x1441f885f1166 0x16cc015803b0036 0x78c00c8029007a 0x745b640058002)))) (q (q (q (w 0xaf468c8640800f 0x22ec45788b717f6 0xd200cc8ab117e 0x28b4003401d89de) (w 0xac385870f13d2 0x36ca003c11f0002 0x327466f403586aa 0x123421689610452)) (q (w 0x14fc0d1822b011a 0x50c27785d30062 0x42868029060a 0x140da803d000a) (w 0x26d402f80148063 0x4641f78a1b0532 0x1abc4d187c30242 0x13bc104858b1cfa))) (q (q (w 0x344c42783ad057a 0x70401888391086 0xac014830501ba 0x1c42e980a50002) (w 0x2d5200ac0050286 0x36ec705824d085a 0x286c4f189a90536 0x10c63a87710eda)) (q (w 0x1c4104814312c2 0x2dec014802b000a 0x140da8005007a 0x824060829a8063) (w 0x85201cc2ef0056 0x382c316848d0aaa 0x282457886710b42 0xfe000802b12fa))))))) (q (q (q (q (q (q (w 0x6243dc86370ce1 0x3d4705871712ce 0x106000802b02a6 0x1c2c02080950071) (w 0xbbc06b8121007e 0x17a406c89c70676 0x14342d9815d12c2 0x210c41c80150642)) (q (w 0x4689884f0412 0x13bc1d6802b00e2 0x140a18029060a 0x1bf2002c0370062) (w 0x285c7164015805e 0xbc01a8b1c805f 0x9c015402f8136 0x157c3db4027823e))) (q (q (w 0x174277800e8063 0xbc4838da3121e 0x4015802505de 0xec00d8027023e) (w 0x3e014803d000a 0x12c5ca877b0abd 0x82a013c01b009a 0xac4218873100aa)) (q (w 0x95c435881f0dc2 0x22cc0aa815d0336 0x1d403786ee805f 0xd6657831f0a4e) (w 0x11d43ef802f07be 0x9c246816908d2 0x28a445c88ab0006 0x45c00c83ef17f6)))) (q (q (q (w 0xa445f88af00b6 0x6c015803d116e 0x864000800f01da 0x82a013c005004a) (w 0x66c23382b100ca 0x1dc437287590176 0x6c1f7804d0096 0x2724218813a805f)) (q (w 0x55401a403990d6 0x11d43ef83df0072 0xbc246816908d2 0x80c013835f01d6) (w 0x22ac459885f0006 0xfbc00c8bfb1172 0x22bc02d8117023a 0xf445b8029117e))) (q (q (w 0x3c076801b0056 0x1401282190002 0xf7c17a8600804f 0x13244d187df0b12) (w 0xfbc51488bf1156 0x6418388b7115e 0x3c076801b0052 0x864000803d0056)) (q (w 0x660138005004a 0x1d742bd85bb08cd 0xa6c385870f15e2 0x641b0835f01d6) (w 0x22e445588b3004e 0x4741f78bfb000a 0x22fc457805b022e 0xac01e88b70052))))) (q (q (q (q (w 0x400780ed0036 0x239c34288ee801f 0x16c00e89108033 0x47c37e802d002a) (w 0x6c2cb802b0032 0x14000800f01da 0xc2007c029007a 0x277401d801b09de)) (q (w 0x213c10489c70e46 0xac01282ef007a 0x215c4218005107e 0x540028ec0802b) (w 0x3e01b8029001e 0x14fc24e8107010d 0x1434015845502ba 0x5600785d3000a))) (q (q (w 0x127403e80810875 0x174c002853f0456 0x3b04007850d02ba 0x8c002c005002a) (w 0x4bc10e8010801f 0x10942d540118002 0x4d4019824b02a2 0x141da80030056)) (q (w 0x547828456802b 0x11420c800d05be 0xc00281cd0012 0x4c00881ec8013) (w 0x65410e80091a52 0x3600280030002 0x46002829d0005 0x2fec48380071369)))) (q (q (q (w 0x93415789c90136 0x1064004821f078a 0xc0e6802b0002 0x16a003c005076a) (w 0x7a43d18009823e 0x44003806b10c2 0x141da801b0056 0x34097814502aa)) (q (w 0x3c01e80290076 0x162c00f8578800f 0x215c42985e90412 0xac41f8847109e) (w 0x1c00283b5007a 0xec00d80290b66 0x7345d78005076a 0x82003c0050006))) (q (q (w 0x140e68d291832 0x340ae80118006 0x1c01e8029001e 0x347368010801b) (w 0x1bf2003c005000e 0xb40b985970012 0x141da802b1d82 0xa4076801b001e)) (q (w 0x1c004c001007a 0x28a006c005076a 0x1bf40c282090136 0x3b0401681731cf6) (w 0x3b400d800d00e2 0xa4015800f0002 0x141da803d000e 0x291c17285ae8003)))))) (q (q (q (w 0x1c014800103ce 0x3c0028003039a 0x3b5c4274001807a 0x28fc5a987d9108e) (w 0x1e3c187790dd6 0x1400181c9002d 0x3c003887e8007 0x6c015800118aa)) (q (w 0xed4014803d0076 0x16a003c0050006 0x22fc45b81c70016 0x1c41f885f115e) (w 0xac0008c55001e 0xf401d801b0b66 0x1400183b50052 0x240008003037a))) (w 0x6f2001c005076a 0x400181a1002e 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569750 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3923,(R u1 Z8 1),(R u1 Z8 1)⟩,Z922,Z1799,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z288,Z4011,Z288,Z288⟩,(R u18 Z1094 18),(R u48 Z2031 48),(R Z3123 u128 128)⟩,⟨⟨Z497,(R Z4103 u103 103),Z497,Z497⟩,Z1268,Z2247,Z3521⟩,⟨Z695,Z1440,(R u123 Z2629 123),Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,Z967,(R u98 Z1837 98),Z2948⟩,⟨⟨Z332,Z4030,Z332,Z332⟩,Z1161,(R u109 Z2102 109),Z3220⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,(R u18 Z1306 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3577⟩,⟨Z777,(R (R Z1499 u95 95) u125 125),Z2681,Z3817⟩⟩,⟨⟨⟨Z159,(R Z3965 u79 79),Z159,Z159⟩,(R u82 Z1007 82),(R u34 Z1910 34),Z3003⟩,⟨⟨Z399,Z4049,Z399,Z399⟩,Z1197,(R u98 Z2148 98),Z3337⟩,⟨⟨Z594,Z4156,Z594,Z594⟩,(R u123 Z1371 123),Z2374,Z3633⟩,⟨(R u48 Z795 48),(R (R Z1631 u31 31) u64 64),Z2736,Z3863⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3984,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1058,(R (R Z1979 u47 47) u55 55),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z429,Z4071,Z429,Z429⟩,Z1226,(R u123 Z2204 123),Z3460⟩,⟨(R Z643 u45 45),Z1412,(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1739 98),Z2793,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,Z935,(R u34 Z1803 34),(R u61 Z2918 61)⟩,⟨⟨Z305,Z4015,Z305,Z305⟩,(R u82 Z1109 82),(R (R Z2061 u103 103) u112 112),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z510 u66 66),(R Z4109 u103 103),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,Z2258,Z3538⟩,⟨(R Z718 u94 94),(R u61 Z1454 61),Z2647,Z3771⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2958⟩,⟨⟨Z363,Z4034,Z363,Z363⟩,(R (R Z1179 u95 95) u119 119),Z2117,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z546,Z4144,Z546,Z546⟩,(R u82 Z1323 82),Z2329,Z3591⟩,⟨(R u48 Z781 48),Z1508,Z2693,Z3829⟩⟩,⟨⟨⟨Z175,(R Z3970 u79 79),Z175,Z175⟩,(R u82 Z1012 82),(R u34 Z1918 34),Z3013⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,Z1211,(R u98 Z2157 98),Z3395⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,Z1394,(R u48 Z2453 48),Z3641⟩,⟨Z815,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3988,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1069,Z2011,Z3087⟩,⟨⟨(R u65 Z441 65),Z4075,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1230,Z2223,Z3465⟩,⟨(R u109 Z653 109),Z1425,(R u98 (R u82 Z2577 82) 98),Z3716⟩,⟨(R u18 (R Z900 u2 2) 18),Z1746,Z2804,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3936,(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,(R u34 Z1813 34),(R u61 Z2930 61)⟩,⟨⟨Z314,Z4019,Z314,Z314⟩,Z1129,Z2068,Z3177⟩,⟨⟨Z519,(R Z4113 u103 103),Z519,Z519⟩,(R u18 Z1290 18),(R Z2270 u112 112),Z3543⟩,⟨(R Z722 u94 94),(R u61 Z1466 61),Z2656,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),Z1868,Z2968⟩,⟨⟨Z380,Z4039,Z380,Z380⟩,Z1184,(R u34 Z2126 34),Z3319⟩,⟨⟨Z558,Z4148,Z558,Z558⟩,(R Z1337 u94 94),(R u48 Z2344 48),Z3614⟩,⟨Z785,Z1515,Z2699,Z3847⟩⟩,⟨⟨⟨Z186,(R Z3976 u79 79),Z186,Z186⟩,Z1026,(R u98 Z1937 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4060,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1215,(R u98 Z2163 98),Z3420⟩,⟨⟨Z616,Z4164,Z616,Z616⟩,Z1399,(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3665⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),Z2767,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1074,Z2017,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4079 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1236,(R u48 Z2230 48),Z3491⟩,⟨(R Z665 u79 79),Z1429,Z2594,Z3724⟩,⟨(R u82 Z906 82),Z1764,(R (R Z2881 u55 55) u64 64),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3940 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z960,(R u98 Z1827 98),(R u123 Z2941 123)⟩,⟨⟨Z318,Z4026,Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2091 109),(R u61 Z3185 61)⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,(R u18 Z1299 18),(R u109 Z2309 109),Z3561⟩,⟨(R (R Z747 u31 31) u47 47),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2671,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3961 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),(R u109 Z1898 109),Z2990⟩,⟨⟨Z388,Z4045,Z388,Z388⟩,Z1189,(R u34 Z2134 34),Z3327⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,(R (R Z1364 u31 31) u59 59),(R u109 Z2362 109),Z3618⟩,⟨(R u48 Z790 48),Z1617,(R u61 Z2709 61),Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3980 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1048,(R u98 Z1948 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4064,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1222,(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z620,Z1403,Z2525,Z3683⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2782,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),(R u48 Z2025 48),(R u123 Z3101 123)⟩,⟨⟨(R Z483 u2 2),Z4095,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1251,(R u48 Z2236 48),Z3500⟩,⟨Z680,Z1436,(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R u82 Z912 82),Z1781,Z2901,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3924,(R u1 Z9 1),(R u1 Z9 1)⟩,Z924,(R u34 Z1800 34),(R Z2911 u128 128)⟩,⟨⟨(R Z296 u66 66),Z4012,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1095 18),Z2053,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z498,(R Z4106 u103 103),Z498,Z498⟩,Z1273,Z2252,Z3524⟩,⟨Z698,Z1442,(R u123 Z2635 123),Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3946,(R u1 Z100 1),(R u1 Z100 1)⟩,Z969,(R u98 Z1838 98),(R u123 Z2952 123)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4031,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R Z1176 u95 95),(R u109 Z2103 109),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z534,Z4141,Z534,Z534⟩,(R u18 Z1308 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3578⟩,⟨Z778,Z1501,Z2690,Z3823⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3966 u79 79),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1008 82),(R u34 Z1911 34),Z3004⟩,⟨⟨Z400,Z4050,Z400,Z400⟩,Z1200,(R u98 Z2151 98),Z3339⟩,⟨⟨Z605,Z4157,Z605,Z605⟩,Z1381,Z2375,Z3635⟩,⟨(R u48 Z796 48),Z1649,Z2745,Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3985,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1063,(R (R Z1982 u47 47) u55 55),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1227,(R u123 Z2210 123),Z3462⟩,⟨Z650,Z1413,(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1740 98),Z2794,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u34 Z1810 34),(R u61 Z2919 61)⟩,⟨⟨Z308,Z4016,Z308,Z308⟩,(R u82 Z1114 82),(R (R Z2062 u103 103) u112 112),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z512,(R Z4110 u103 103),Z512,Z512⟩,Z1285,Z2259,Z3539⟩,⟨Z719,(R u61 Z1456 61),Z2652,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3954,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z973 18),Z1850,(R Z2963 u125 125)⟩,⟨⟨Z372,Z4035,Z372,Z372⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2119 34),(R (R Z3228 u94 94) u125 125)⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,(R u82 Z1328 82),(R u48 Z2341 48),Z3596⟩,⟨Z782,Z1512,Z2694,Z3830⟩⟩,⟨⟨⟨Z176,(R Z3973 u79 79),Z176,Z176⟩,Z1021,(R u34 Z1922 34),Z3015⟩,⟨⟨Z404,Z4057,Z404,Z404⟩,Z1212,(R u98 Z2158 98),Z3397⟩,⟨⟨Z613,Z4161,Z613,Z613⟩,Z1395,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3642⟩,⟨Z817,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2751 u125 125),Z3869⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3991,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1070,(R u48 Z2013 48),Z3091⟩,⟨⟨(R u65 Z443 65),Z4076,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1231,(R u48 Z2224 48),Z3467⟩,⟨(R u109 Z654 109),Z1426,(R u98 (R u82 Z2583 82) 98),Z3719⟩,⟨(R u82 Z901 82),Z1751,Z2805,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R u34 Z1814 34),(R u61 Z2931 61)⟩,⟨⟨Z315,Z4020,Z315,Z315⟩,Z1135,Z2080,(R u61 Z3182 61)⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,(R u18 Z1293 18),(R Z2272 u112 112),Z3553⟩,⟨(R Z723 u94 94),(R u61 Z1467 61),Z2664,Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3958,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z984 18),(R Z1877 u45 45),Z2969⟩,⟨⟨Z382,Z4042,Z382,Z382⟩,Z1185,(R u34 Z2128 34),Z3321⟩,⟨⟨(R Z561 u79 79),Z4149,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1341,(R u48 Z2345 48),Z3615⟩,⟨(R u48 Z786 48),Z1516,Z2700,Z3848⟩⟩,⟨⟨⟨Z187,(R Z3977 u79 79),Z187,Z187⟩,Z1027,(R u98 Z1942 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z414 1),Z4061,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,Z2170,Z3428⟩,⟨⟨Z617,Z4165,Z617,Z617⟩,Z1400,(R (R u48 Z2461 48) u64 64),Z3668⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),Z2768,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1077 18),(R u48 Z2019 48),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1239,Z2231,Z3493⟩,⟨Z671,Z1430,Z2604,Z3726⟩,⟨(R u82 Z907 82),Z1765,(R (R Z2883 u55 55) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3942,(R u1 Z90 1),(R u1 Z90 1)⟩,Z961,(R u98 Z1828 98),(R u123 Z2942 123)⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),Z2094,(R u61 Z3187 61)⟩,⟨⟨Z529,Z4120,Z529,Z529⟩,(R u18 Z1302 18),(R u109 Z2311 109),Z3572⟩,⟨(R (R Z748 u31 31) u47 47),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2673,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3962 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),(R (R Z1901 u97 97) u103 103),Z2992⟩,⟨⟨Z391,Z4046,Z391,Z391⟩,Z1190,(R u34 Z2135 34),Z3328⟩,⟨⟨Z588,Z4153,Z588,Z588⟩,(R (R Z1366 u31 31) u59 59),(R u109 Z2363 109),Z3619⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),(R u61 Z2717 61),Z3860⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3981,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1051,(R u98 Z1949 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4065,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1223,(R (R Z2195 u47 47) u59 59),Z3441⟩,⟨Z621,Z1404,(R Z2537 u97 97),Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2783,Z3899⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1088 18),(R u48 Z2026 48),(R u123 Z3107 123)⟩,⟨⟨(R Z484 u2 2),Z4097,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1260,(R u48 Z2240 48),Z3505⟩,⟨Z681,Z1437,(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R u82 Z914 82),Z1782,(R (R Z2906 u119 119) u128 128),(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3925,(R u1 Z12 1),(R u1 Z12 1)⟩,Z926,(R u34 Z1801 34),Z2912⟩,⟨⟨(R Z298 u66 66),Z4013,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1103 82),Z2056,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨(R Z507 u66 66),(R Z4107 u103 103),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1274,Z2253,Z3525⟩,⟨Z701,Z1444,(R u123 Z2640 123),Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,Z970,(R u98 Z1839 98),(R u123 Z2953 123)⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,(R (R Z1177 u95 95) u119 119),(R u109 Z2109 109),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,(R u82 Z1316 82),(R (R u109 Z2327 109) u125 125),Z3579⟩,⟨Z779,Z1502,Z2691,Z3826⟩⟩,⟨⟨⟨Z172,(R Z3967 u79 79),Z172,Z172⟩,(R u82 Z1009 82),(R u34 Z1916 34),Z3010⟩,⟨⟨Z401,Z4051,Z401,Z401⟩,Z1202,(R u98 Z2152 98),Z3351⟩,⟨⟨Z606,Z4158,Z606,Z606⟩,(R u123 Z1382 123),(R Z2381 u112 112),Z3637⟩,⟨(R u48 Z797 48),(R (R Z1653 u94 94) u95 95),(R (R Z2747 u119 119) u125 125),Z3865⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3986,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1064,(R (R Z1983 u47 47) u55 55),Z3071⟩,⟨⟨(R u65 Z437 65),Z4073,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1228,(R u123 Z2212 123),Z3463⟩,⟨(R u109 Z651 109),Z1421,(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨(R u18 Z894 18),(R u98 Z1742 98),Z2799,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,Z938,(R u34 Z1811 34),Z2922⟩,⟨⟨Z309,Z4017,Z309,Z309⟩,(R u82 Z1115 82),Z2064,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z513,(R Z4111 u103 103),Z513,Z513⟩,Z1287,Z2265,Z3540⟩,⟨(R Z720 u94 94),(R u61 Z1457 61),Z2654,Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),Z1852,Z2965⟩,⟨⟨Z377,Z4036,Z377,Z377⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2122 34),Z3317⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,(R u82 Z1329 82),(R u48 Z2342 48),Z3602⟩,⟨Z783,Z1513,Z2695,Z3831⟩⟩,⟨⟨⟨Z184,(R Z3974 u79 79),Z184,Z184⟩,Z1023,(R u98 Z1932 98),Z3016⟩,⟨⟨Z405,Z4058,Z405,Z405⟩,Z1213,(R u98 Z2160 98),Z3403⟩,⟨⟨Z614,Z4162,Z614,Z614⟩,Z1397,(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3651⟩,⟨Z820,(R (R Z1657 u95 95) u128 128),(R (R Z2752 u119 119) u125 125),Z3872⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3993 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1071,Z2014,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4077,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1234,(R u48 Z2228 48),Z3488⟩,⟨(R u109 Z663 109),Z1427,(R u98 (R u82 Z2586 82) 98),Z3721⟩,⟨(R u82 Z902 82),Z1752,Z2859,Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3938,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z950,(R u34 Z1815 34),Z2932⟩,⟨⟨Z316,(R Z4022 u103 103),Z316,Z316⟩,(R (R Z1151 u31 31) u55 55),(R Z2085 u45 45),(R u61 Z3183 61)⟩,⟨⟨Z524,Z4117,Z524,Z524⟩,(R u18 Z1296 18),(R Z2274 u112 112),Z3559⟩,⟨Z726,(R Z1468 u31 31),Z2665,Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3959,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R u109 Z1886 109),Z2977⟩,⟨⟨Z383,Z4043,Z383,Z383⟩,Z1186,(R u34 Z2131 34),Z3324⟩,⟨⟨(R Z563 u79 79),Z4150,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1344,(R Z2354 u45 45),Z3616⟩,⟨(R u48 Z787 48),Z1525,(R u61 Z2705 61),Z3849⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3978 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R u98 Z1943 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1217,Z2174,Z3434⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,Z1401,Z2488,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1669 1) 34),Z2778,Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4005,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1081 18),(R u48 Z2020 48),(R u123 Z3099 123)⟩,⟨⟨(R u65 Z452 65),Z4091,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,Z2233,Z3495⟩,⟨Z678,Z1432,(R (R Z2615 u55 55) u59 59),Z3745⟩,⟨(R u82 Z909 82),Z1769,(R (R Z2884 u55 55) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u98 Z1829 98),Z2946⟩,⟨⟨Z322,Z4028,Z322,Z322⟩,Z1156,(R u109 Z2096 109),Z3197⟩,⟨⟨Z530,Z4121,Z530,Z530⟩,(R u18 Z1303 18),(R u109 Z2320 109),Z3574⟩,⟨(R (R Z749 u31 31) u47 47),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2679,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3963 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1905,Z2997⟩,⟨⟨Z395,Z4047,Z395,Z395⟩,Z1191,(R u34 Z2137 34),Z3333⟩,⟨⟨Z590,Z4154,Z590,Z590⟩,(R (R Z1367 u31 31) u59 59),(R u109 Z2364 109),Z3620⟩,⟨(R u48 Z792 48),(R (R Z1629 u31 31) u64 64),(R u61 Z2720 61),Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1053,(R u98 Z1950 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z424 1),(R Z4067 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R (R Z2196 u47 47) u59 59),Z3445⟩,⟨Z630,Z1406,(R Z2538 u97 97),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2787,Z3900⟩⟩,⟨⟨⟨Z275,Z4009,Z275,Z275⟩,(R u18 Z1089 18),(R u48 Z2028 48),Z3111⟩,⟨⟨Z486,Z4099,Z486,Z486⟩,Z1262,(R u48 Z2241 48),Z3506⟩,⟨Z692,Z1438,(R u123 Z2622 123),Z3761⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1794 u97 97) u103 103),(R (R Z2907 u119 119) u128 128),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3928 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z934,(R u34 Z1802 34),(R u61 Z2917 61)⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R Z509 u66 66),(R Z4108 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1280,Z2257,Z3536⟩,⟨Z702,Z1447,(R Z2643 u119 119),Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3949 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z971 18),(R u98 Z1840 98),(R u123 Z2954 123)⟩,⟨⟨Z360,Z4033,Z360,Z360⟩,(R Z1178 u119 119),(R Z2114 u97 97),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,(R u82 Z1322 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3589⟩,⟨Z780,Z1503,Z2692,Z3828⟩⟩,⟨⟨⟨Z174,(R (R Z3969 u79 79) u103 103),Z174,Z174⟩,(R u82 Z1011 82),(R u34 Z1917 34),Z3012⟩,⟨⟨Z402,(R Z4053 u103 103),Z402,Z402⟩,Z1210,(R u98 Z2154 98),Z3384⟩,⟨⟨Z607,Z4159,Z607,Z607⟩,(R Z1388 u95 95),(R u48 Z2448 48),Z3639⟩,⟨Z814,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3987,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1065,(R (R Z1984 u47 47) u55 55),Z3086⟩,⟨⟨(R u65 Z440 65),Z4074,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1229,(R Z2218 u111 111),Z3464⟩,⟨Z652,Z1423,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨(R u18 Z896 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2802,(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R u34 Z1812 34),(R u61 Z2929 61)⟩,⟨⟨Z310,Z4018,Z310,Z310⟩,(R u82 Z1121 82),Z2067,(R u61 (R Z3149 u45 45) 61)⟩,⟨⟨Z518,(R Z4112 u103 103),Z518,Z518⟩,Z1288,Z2269,Z3542⟩,⟨(R Z721 u94 94),(R u61 Z1465 61),Z2655,Z3784⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),Z1856,Z2966⟩,⟨⟨Z378,(R Z4038 u103 103),Z378,Z378⟩,Z1182,(R u34 Z2125 34),Z3318⟩,⟨⟨Z554,Z4147,Z554,Z554⟩,(R u82 Z1334 82),(R u48 Z2343 48),Z3613⟩,⟨(R u48 Z784 48),Z1514,Z2697,Z3832⟩⟩,⟨⟨⟨Z185,(R Z3975 u79 79),Z185,Z185⟩,Z1025,(R u98 Z1936 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,Z1214,(R u98 Z2161 98),Z3412⟩,⟨⟨Z615,Z4163,Z615,Z615⟩,Z1398,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3661⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1663 1) 34),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3994 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1072,(R u48 Z2016 48),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4078,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1235,(R u48 Z2229 48),Z3489⟩,⟨(R u109 Z664 109),Z1428,(R u98 (R u82 Z2587 82) 98),Z3722⟩,⟨(R u82 Z903 82),Z1763,(R (R Z2880 u55 55) u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3939,Z88,Z88⟩,Z951,(R u98 Z1826 98),(R u123 Z2940 123)⟩,⟨⟨Z317,Z4023,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),(R Z2089 u45 45),(R u61 Z3184 61)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R u18 Z1297 18),(R u109 Z2307 109),Z3560⟩,⟨Z735,Z1490,Z2670,Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3960,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z986 18),(R u109 Z1887 109),Z2978⟩,⟨⟨Z387,Z4044,Z387,Z387⟩,Z1187,(R u34 Z2132 34),Z3325⟩,⟨⟨(R Z564 u79 79),Z4151,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1363 u31 31) u59 59),(R u109 Z2361 109),Z3617⟩,⟨Z789,Z1606,(R u61 Z2708 61),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3979 u79 79),Z194,Z194⟩,Z1039,(R u98 Z1944 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1218,(R (R Z2191 u47 47) u59 59),Z3437⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,Z1402,Z2513,Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1723 34),Z2781,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4006,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2021,(R u123 Z3100 123)⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1248,(R u48 Z2235 48),Z3496⟩,⟨Z679,Z1433,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R u82 Z910 82),Z1770,Z2898,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3944,(R u1 Z92 1),(R u1 Z92 1)⟩,Z965,(R u98 Z1836 98),Z2947⟩,⟨⟨Z329,Z4029,Z329,Z329⟩,Z1158,(R u109 Z2097 109),(R Z3203 u64 64)⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,(R u18 Z1305 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3575⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1498 u94 94) u125 125),Z2680,Z3813⟩⟩,⟨⟨⟨Z139,(R Z3964 u79 79),Z139,Z139⟩,(R u82 Z1000 82),(R u34 Z1906 34),Z2998⟩,⟨⟨Z396,Z4048,Z396,Z396⟩,Z1192,(R u98 Z2145 98),Z3335⟩,⟨⟨Z593,Z4155,Z593,Z593⟩,Z1369,(R u109 Z2365 109),Z3632⟩,⟨(R u48 Z793 48),(R (R Z1630 u31 31) u64 64),Z2733,Z3862⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3983,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1057,Z1959,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1225,(R u123 Z2199 123),Z3452⟩,⟨Z632,Z1407,(R Z2539 u97 97),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1737 98),Z2788,Z3901⟩⟩,⟨⟨⟨Z287,Z4010,Z287,Z287⟩,(R u18 Z1093 18),(R u48 Z2029 48),Z3112⟩,⟨⟨Z489,Z4101,Z489,Z489⟩,Z1267,(R u48 Z2242 48),Z3517⟩,⟨Z694,Z1439,Z2624,Z3762⟩,⟨Z917,(R (R Z1795 u97 97) u103 103),(R (R Z2909 u119 119) u128 128),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
