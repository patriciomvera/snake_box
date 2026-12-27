import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 138548129792016) (lf 141838208024582) (lf 141838208024582)) (lf 90673421238059478307651596) (lf 8265082710607389065360) (lf 62129454063665)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 7852236853) (lf 136903762043093) (lf 136904835801273)) (node (lf 12416458905) (lf 11658900734476825231388) (lf 139103053652125) (lf 3408175)) (node (lf 1417385) (lf 120410416439435) (lf 13282196222757367775272) (lf 3424615))) (node (node (node (lf 1122313) (lf 113260167282716) (lf 1122313) (lf 1122313)) (lf 11142112670088899641358) (lf 120410953375891) (lf 63228563054643)) (node (node (lf 82209907429036952849072136) (lf 131956025983066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1396149973103861798) (lf 9150593986187708924056) (lf 139104597410012)) (node (lf 120407060603019) (lf 1745101) (lf 53332555735073) (lf 3391803)) (node (lf 127004935774343) (lf 13758980237) (lf 1630362445917470762) (lf 3375473))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 132503030833297) (lf 14295916693) (lf 66528306159669)) (node (node (lf 1269907) (lf 136355146301546) (lf 1269907) (lf 1269907)) (lf 136901614297257) (lf 120960977551514) (lf 3162371)) (node (lf 103914654638221) (lf 963883583378350214) (lf 63229100089443) (lf 3457359)) (node (lf 15637749927) (lf 14027448519) (lf 59930564993069) (lf 3375481))) (node (node (node (lf 95118293082253) (lf 128655343566906) (lf 95118293082253) (lf 95118293082253)) (lf 11289920815357093109778) (lf 118761685926086) (lf 1135043461982863572)) (node (lf 14429659271) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3522841)) (node (lf 53328528777233) (lf 15638143177) (lf 1612345298024710182) (lf 3244381)) (node (lf 10994520702001000833034) (lf 62128917192721) (lf 1974503) (lf 3473791)))) (node (node (node (node (lf 9799024774) (lf 113259898847256) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 63227757764691) (lf 13577380161132188794928)) (node (node (lf 13892706443) (lf 138552290541646) (lf 13892706443) (lf 13892706443)) (lf 12148170901) (lf 136903762043081) (lf 1121530463204868280)) (node (lf 32437539397651) (lf 139100906021037) (lf 9298167940976811278492) (lf 3522863)) (node (lf 1368103) (lf 981897982156300426) (lf 136904835915945) (lf 3309929))) (node (node (node (lf 110511187435657) (lf 126454307012636) (lf 110511187435657) (lf 110511187435657)) (lf 11745452175) (lf 981902380739747986) (lf 1666395090623021106)) (node (node (lf 7674638247921714299016) (lf 126458870415456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12416639143) (lf 51133398212635) (lf 1139544861982818492)) (node (lf 12550627467) (lf 56630151028807) (lf 106390194929471084095471648) (lf 3309885)) (node (lf 1035923583082487942) (lf 15906611405) (lf 15906726091) (lf 3506545))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 1080961229026295952) (lf 16443482325) (lf 68727597867061)) (node (node (lf 14161240211) (lf 138555109113976) (lf 14161240211) (lf 14161240211)) (lf 833265998702641304) (lf 53332555817045) (lf 3285391)) (node (lf 8117414157133615939732) (lf 1646665) (lf 133606435250403) (lf 3359063)) (node (lf 12416524425) (lf 936862535504150670) (lf 13429788193594314162220) (lf 3506553))) (node (node (node (lf 918828892453732493) (lf 1785946) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816619585683) (lf 53332287348809) (lf 1135043461982617780)) (node (lf 14429905043) (lf 103366643826858) (lf 123709890977949) (lf 3244321)) (node (lf 10805813393) (lf 1663051) (lf 15504007367) (lf 3440993)) (node (lf 129205167038635) (lf 114912858284177) (lf 1925327) (lf 85771570872336)))) (node (node (node (node (lf 4765048839) (lf 126454038577176) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 50033618214931) (lf 16175177905)) (node (node (lf 7600842263877932630150) (lf 128657222615126) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685058197) (lf 136903762026649) (lf 14020102025498824900700)) (node (lf 50031738707987) (lf 851282596235411612) (lf 6510338135) (lf 3424565)) (node (lf 30239724199943) (lf 5436448843) (lf 1117024664621465768) (lf 3441003))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 1744981) (lf 134156727894226)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 66524279136309) (lf 12765570287405265141786) (lf 778303)) (node (lf 120409073868939) (lf 56630151012359) (lf 123709890961569) (lf 3195205)) (node (lf 3825541159) (lf 1695823) (lf 15772442795) (lf 3424627))) (node (node (node (lf 13624500363) (lf 131953610063926) (lf 13624500363) (lf 13624500363)) (lf 32439150206995) (lf 1761367) (lf 139104933028083)) (node (lf 29139004497941) (lf 33539064487963) (lf 51133398294557) (lf 3416479)) (node (lf 1319067) (lf 7047094345) (lf 1892455) (lf 3490135)) (node (lf 1400875) (lf 53331750412361) (lf 139104396091597) (lf 3375485))) (node (node (node (lf 25839664226311) (lf 1966192) (lf 25839664226311) (lf 25839664226311)) (lf 837769598330101906) (lf 66526426882073) (lf 13872528070710125199448)) (node (lf 14429905031) (lf 1548349) (lf 121510733389981) (lf 3260709)) (node (lf 15100813457) (lf 58829979639883) (lf 1908841) (lf 3539297)) (node (lf 1053937981860438154) (lf 132506252353741) (lf 1695919) (lf 117657408552976)))) (node (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 34637770743847) (lf 120410953392339) (lf 1085497268139327664)) (node (node (lf 44532435656719) (lf 138552827412566) (lf 44532435656719) (lf 44532435656719)) (lf 31339772796967) (lf 136903761928345) (lf 139104664527069)) (node (lf 12550643867) (lf 4228309039) (lf 6376054863) (lf 3473719)) (node (lf 100617059377319) (lf 7315529805) (lf 59930565173323) (lf 3178861))) (node (node (node (lf 5033287691) (lf 123156980039726) (lf 5033287691) (lf 5033287691)) (lf 62125695639569) (lf 7852499029) (lf 133605831098546)) (node (node (lf 10109185075051814354963) (lf 133056342933606) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 66524279119897) (lf 120410684874907) (lf 8658067553)) (node (lf 85837127663781805736280084) (lf 127008023060679) (lf 123709823844512) (lf 3342661)) (node (lf 7046897705) (lf 12322848423588720623630) (lf 68727060930667) (lf 3277173))) (node (node (node (lf 95117487743115) (lf 113262180548666) (lf 95117487743115) (lf 95117487743115)) (lf 63225878470707) (lf 1540282755446358086) (lf 139104664576181)) (node (lf 1253523) (lf 11584834534455804051482) (lf 53332555767837) (lf 3547567)) (node (lf 10738679950) (lf 15638012103) (lf 56631493189671) (lf 3440987)) (node (lf 32438747488267) (lf 62127843434513) (lf 1080994218401956012) (lf 3359103))) (node (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 3825639475) (lf 53332287234073) (lf 13872528070709319761976)) (node (lf 10330573015638421438472) (lf 68723570860077) (lf 139103322218701) (lf 3244331)) (node (lf 1008894837687255184) (lf 113813212455051) (lf 66527500754985) (lf 3309923)) (node (lf 7315234859) (lf 123709085524113) (lf 62129722695761) (lf 128652524994576))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 8855378520966094717072) (lf 13577380161132188991568)) (node (node (lf 11745239183) (lf 131955220676686) (lf 11745239183) (lf 11745239183)) (lf 93091568025198314593337364) (lf 123709622509769) (lf 136905574121688)) (node (lf 14563942553) (lf 103916399665309) (lf 9298167940976811344076) (lf 3440943)) (node (lf 1482921) (lf 129206509461643) (lf 13282196226605859799080) (lf 3457383))) (node (node (node (lf 13745036271623) (lf 117658213859356) (lf 13745036271623) (lf 13745036271623)) (lf 11142112669538808283150) (lf 133605092909203) (lf 1666395641519816786)) (node (node (lf 97317584773257) (lf 133055537627226) (lf 97317584773257) (lf 97317584773257)) (lf 1396149973036711974) (lf 1794139) (lf 139104597409980)) (node (lf 120409073885339) (lf 14228750536) (lf 53332287299617) (lf 3473723)) (node (lf 127005875364007) (lf 14832771277) (lf 1630362445917274154) (lf 3408241))) (node (node (node (lf 11476770955) (lf 1490998) (lf 11476770955) (lf 11476770955)) (lf 132503030800529) (lf 14832836821) (lf 68727329415253)) (node (node (lf 1466515) (lf 133057014022256) (lf 1466515) (lf 1466515)) (lf 136901614297241) (lf 990912328639266970) (lf 3187075)) (node (lf 121508719763613) (lf 1035941177416278150) (lf 194620672491619) (lf 3490127)) (node (lf 12416589993) (lf 14027448463) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (lf 102816619602099) (lf 1777753) (lf 1135043461982863540)) (node (lf 14429905049) (lf 103916399583387) (lf 123709890978005) (lf 3244315)) (node (lf 53328528744465) (lf 14564270217) (lf 15638257891) (lf 3318163)) (node (lf 102816082665643) (lf 123709085573325) (lf 1974479) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 117657945423896) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 63228026200147) (lf 13577380161131920359472)) (node (node (lf 11745222791) (lf 119861129461846) (lf 11745222791) (lf 11745222791)) (lf 16443154611) (lf 136903762043033) (lf 136904768684216)) (node (lf 50029725442067) (lf 139100906021021) (lf 9298154428528259072156) (lf 3162419)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 136905372803273) (lf 3342697))) (node (node (node (lf 110512261177481) (lf 128653330300956) (lf 110512261177481) (lf 110512261177481)) (lf 792729753094504590) (lf 1089988771796639890) (lf 134706483716307)) (node (node (lf 7674638256168252850316) (lf 128657893703776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388647) (lf 12765570287955625001034) (lf 1139544861982818492)) (node (lf 14698111115) (lf 56630687899719) (lf 106390194929471083827036192) (lf 3350935)) (node (lf 1035927981128999046) (lf 14832738445) (lf 15906726059) (lf 3539313))) (node (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 14832803989) (lf 13724918087124272185396)) (node (lf 14161436819) (lf 1116994424628740264) (lf 53332555817037) (lf 3293443)) (node (lf 8117414157133615939724) (lf 5436416071) (lf 15705358563) (lf 3408215)) (node (lf 15637881001) (lf 1712209) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 1171471) (lf 1835104) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 66526963769431) (lf 2039929)) (node (lf 1499271) (lf 103366643826842) (lf 139103053766869) (lf 3293473)) (node (lf 15100813469) (lf 50033081294923) (lf 15504007335) (lf 3473761)) (node (lf 102816082649227) (lf 132506252353743) (lf 1925295) (lf 100065222246416)))) (node (node (node (node (lf 9597689991) (lf 128653061865496) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488486540) (lf 63227757748243) (lf 16175145169)) (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 16443220149) (lf 136904298930377) (lf 14020102025498824900668)) (node (lf 50031738707979) (lf 1135011022027194524) (lf 6510338127) (lf 3359031)) (node (lf 56628540203047) (lf 6241755211) (lf 1080992019110232232) (lf 3457387))) (node (node (node (lf 1138699) (lf 1425454) (lf 1138699) (lf 1138699)) (lf 62125695688745) (lf 7852433491) (lf 134156727894194)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 31339772715033) (lf 121510733439179) (lf 210015311609918)) (node (lf 1286173) (lf 56630687883271) (lf 123709890896033) (lf 3227973)) (node (lf 7046766631) (lf 44535523139599) (lf 15772246187) (lf 3473779))) (node (node (node (lf 7453250302387237781643) (lf 133053121708086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878454323) (lf 12617996333166656897094) (lf 136905641320661)) (node (lf 86321931657363) (lf 33539064422427) (lf 51133398229021) (lf 3449251)) (node (lf 10805797007) (lf 7047159881) (lf 57731273482311) (lf 3539287)) (node (lf 32438747504683) (lf 44535523123217) (lf 139104396091565) (lf 3391869))) (node (node (node (lf 43431850270727) (lf 1982578) (lf 43431850270727) (lf 43431850270727)) (lf 1089971177462849682) (lf 53332287332377) (lf 13872528070710125199416)) (node (lf 963870386017157254) (lf 33539064504349) (lf 139103053766813) (lf 3309861)) (node (lf 123705863938201) (lf 50033081278475) (lf 66528037642343) (lf 3162467)) (node (lf 1053944579064422538) (lf 123709085556881) (lf 1080992568866095278) (lf 119856431841296)))) (node (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 34637770711055) (lf 133605092925651) (lf 1990771)) (node (node (lf 44533509398543) (lf 123159932829786) (lf 44533509398543) (lf 44533509398543)) (lf 11437260579666835947558) (lf 9150593986187843240136) (lf 139104664527037)) (node (lf 14698127515) (lf 178126521466952) (lf 1843297) (lf 3506487)) (node (lf 96218610196615) (lf 14027432139) (lf 59930565173291) (lf 3244397))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 14564368595) (lf 2007157)) (node (node (lf 1220755) (lf 136354877866086) (lf 1220755) (lf 1220755)) (lf 66524279021593) (lf 120960977617098) (lf 8658034801)) (node (lf 85837127663781805736280076) (lf 127007083520135) (lf 123709823778976) (lf 3359055)) (node (lf 11879653543) (lf 12322848423588720590862) (lf 62129722712141) (lf 3309941))) (node (node (node (lf 112709673787531) (lf 117660227125306) (lf 112709673787531) (lf 112709673787531)) (lf 63225610002451) (lf 14564384979) (lf 139104933028053)) (node (lf 1253511) (lf 11584834534455803985946) (lf 68725987057741) (lf 3383707)) (node (lf 1318945) (lf 13490512009) (lf 1612345848116297798) (lf 3473755)) (node (lf 58827831894059) (lf 62128917192781) (lf 1135037413930401964) (lf 3383707))) (node (node (node (lf 9731956875) (lf 119860592590926) (lf 9731956875) (lf 9731956875)) (lf 4094074931) (lf 66526963769369) (lf 136905641238745)) (node (lf 10330573028833030774792) (lf 68723570860061) (lf 123709890863261) (lf 3309867)) (node (lf 368681) (lf 129207314784459) (lf 66528037642313) (lf 3342691)) (node (lf 4094042157) (lf 132505178546321) (lf 62129722695729) (lf 131951059927056))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 1728595) (lf 13577380161132188991536)) (node (node (lf 13892722831) (lf 133054732320846) (lf 13892722831) (lf 13892722831)) (lf 12416622771) (lf 136904298930391) (lf 136905574121656)) (node (lf 14563877001) (lf 139100906021045) (lf 8265136760400524181660) (lf 3457327)) (node (lf 1482925) (lf 129207314768011) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 119857237147676) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 133605361344659) (lf 1666395641519816754)) (node (node (lf 6493974569610265067656) (lf 136354072559706) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 51133398278219) (lf 139104597278908)) (node (lf 12550627475) (lf 1630279) (lf 106390194929471084095537232) (lf 3506491)) (node (lf 127005875298439) (lf 15906513101) (lf 1630361895557480490) (lf 3457393))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328744) (lf 16443449557) (lf 68727329415221)) (node (node (lf 1728659) (lf 136355548954736) (lf 1728659) (lf 1728659)) (lf 136901614280857) (lf 120410617757850) (lf 3195139)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 194621209362531) (lf 3539279)) (node (lf 11879653513) (lf 13893198023) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 918820095555379338) (lf 1687630) (lf 918820095555379338) (lf 918820095555379338)) (lf 133602945179827) (lf 53332287348821) (lf 1117027414004367540)) (node (lf 1499283) (lf 102816351084699) (lf 123709890977997) (lf 3522845)) (node (lf 1297054836503805968) (lf 15638012041) (lf 128108608643271) (lf 3375457)) (node (lf 96218878664843) (lf 114912858316945) (lf 1974447) (lf 3539327)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 12684992653) (lf 63227623530515) (lf 16175177961)) (node (node (lf 13892706439) (lf 123159664394326) (lf 13892706439) (lf 13892706439)) (lf 12685090997) (lf 136904298930389) (lf 1121530463204868280)) (node (lf 32437539397643) (lf 139100905971869) (lf 9298167940976408625308) (lf 3277107)) (node (lf 56628003282983) (lf 1053962173263995018) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 756688309946753158) (lf 131951865233436) (lf 756688309946753158) (lf 756688309946753158)) (lf 1450033) (lf 1089990970819895442) (lf 134706483585203)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101167352135846) (lf 12765570287955625000986) (lf 1056863)) (node (lf 14698373275) (lf 56630687948871) (lf 106390194929469984315408416) (lf 3547567)) (node (lf 1035927981531652230) (lf 15906480269) (lf 130307900334251) (lf 3359091))) (node (node (node (lf 11476885643) (lf 126456051843126) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 16443416725) (lf 13724936101522781667380)) (node (lf 15944596496403) (lf 1116994424494424216) (lf 68725987057755) (lf 3326211)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 16242229475) (lf 3424599)) (node (lf 15637749897) (lf 53331750412365) (lf 139104127639757) (lf 3187075))) (node (node (node (lf 25839664226315) (lf 1884262) (lf 25839664226315) (lf 25839664226315)) (lf 133602945163411) (lf 53332287348761) (lf 66528306077785)) (node (lf 1761415) (lf 103366643761306) (lf 121510733455517) (lf 3178789)) (node (lf 10805780625) (lf 58829174317131) (lf 15503777959) (lf 3490145)) (node (lf 129205167055019) (lf 123709085573265) (lf 1892559) (lf 1179664)))) (node (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 1433647) (lf 63228026183699) (lf 16175145137)) (node (node (lf 44531361898509) (lf 133055269191766) (lf 44531361898509) (lf 44531361898509)) (lf 1499191) (lf 123709622395033) (lf 14020102025498824769596)) (node (lf 10404224881745549475850) (lf 4228341815) (lf 6376087639) (lf 3408183)) (node (lf 56628003266567) (lf 7315497035) (lf 1117020816129196200) (lf 3506539))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 62125695688721) (lf 6241853525) (lf 134156727763122)) (node (node (lf 5570256915) (lf 128658296356966) (lf 5570256915) (lf 5570256915)) (lf 66524279136297) (lf 121510733439131) (lf 8658067577)) (node (lf 33537319477275) (lf 118211393167559) (lf 123709823844560) (lf 3260741)) (node (lf 3825606697) (lf 43435743043599) (lf 1062978719843958954) (lf 3506547))) (node (node (node (lf 15944059559947) (lf 136351656640566) (lf 15944059559947) (lf 15944059559947)) (lf 63225475784723) (lf 1540282755513507922) (lf 136905641320629)) (node (lf 810733705035423890) (lf 32439015923739) (lf 68725718605853) (lf 3482023)) (node (lf 1319055) (lf 14027399367) (lf 57731273482279) (lf 3359067)) (node (lf 58827026571307) (lf 62128917192783) (lf 132507057627309) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 2031736) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376486105234) (lf 66526426865689) (lf 13872528070710125068344)) (node (lf 48932092911641) (lf 68723570860085) (lf 139103322218709) (lf 3326245)) (node (lf 123705863938193) (lf 58829174300683) (lf 62129454243913) (lf 3228003)) (node (lf 1417261) (lf 132505178579089) (lf 1974385) (lf 123154966773776)))) (node (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 11142112670088899674150) (lf 133605361361107) (lf 64329148555315)) (node (node (lf 44533509398537) (lf 126458467762266) (lf 44533509398537) (lf 44533509398537)) (lf 1396149973103861810) (lf 8265118743802991411352) (lf 139104664395965)) (node (lf 102814874558611) (lf 1679561) (lf 53332555800657) (lf 3522871)) (node (lf 100616656707719) (lf 14832738507) (lf 59930564976683) (lf 3342701))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 14832804051) (lf 68727597867123)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 136901614297269) (lf 990912328639266970) (lf 8658034785)) (node (lf 103914654638235) (lf 127008023109831) (lf 123709555343520) (lf 3408207)) (node (lf 12416524455) (lf 12322848423038629232654) (lf 62129722712109) (lf 3342709))) (node (node (node (lf 95118293049483) (lf 123157785346106) (lf 95118293049483) (lf 95118293049483)) (lf 11289668611578937106450) (lf 14564384967) (lf 139104933028021)) (node (lf 1499289) (lf 11584834533905444192282) (lf 68725987057693) (lf 3522833)) (node (lf 18143888220177) (lf 14564335817) (lf 1612345848116297766) (lf 3490139)) (node (lf 58827026554891) (lf 62127843418129) (lf 1135039063399170220) (lf 3408255))) (node (node (node (lf 113809185431691) (lf 123159127523406) (lf 113809185431691) (lf 113809185431691)) (lf 7852171315) (lf 66526426767385) (lf 136905641238713)) (node (lf 12416393365) (lf 68723570810909) (lf 139103322218653) (lf 3457325)) (node (lf 434217) (lf 120410282221707) (lf 66528037642281) (lf 3359079)) (node (lf 7315267629) (lf 132506252353681) (lf 70926084186193) (lf 133050571571216))))) (node (node (node (node (node (lf 1204363) (lf 1245208) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 50033618231379) (lf 13577312604388730732592)) (node (node (lf 11745222795) (lf 136353267253326) (lf 11745222795) (lf 11745222795)) (lf 12685058227) (lf 123709622509721) (lf 136905573990584)) (node (lf 1269787) (lf 103916399599773) (lf 9298167940976811344028) (lf 3506479)) (node (lf 12081004712) (lf 1053962173398221003) (lf 136904835915977) (lf 3211625))) (node (node (node (lf 92919001391241) (lf 123155772080156) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 1089990970954121427) (lf 1666395641519685682)) (node (node (lf 7674566190327676371080) (lf 138553095848026) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416639155) (lf 51133398278171) (lf 139104060407996)) (node (lf 14698111123) (lf 47834058006599) (lf 106390194929471084095537184) (lf 3522875)) (node (lf 819750800968704134) (lf 14027432077) (lf 15906726115) (lf 3482023))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 1080961229026328720) (lf 14564368533) (lf 68727597867093)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 136901614182553) (lf 1810525) (lf 3227907)) (node (lf 8117288054694580748428) (lf 1035945575865442438) (lf 194621209395299) (lf 3162451)) (node (lf 15637815465) (lf 13893197967) (lf 13429788191944845393964) (lf 3473785))) (node (node (node (lf 918828892453707914) (lf 1753174) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213615283) (lf 48934106603545) (lf 1135041812513849524)) (node (lf 1761427) (lf 846779546229620890) (lf 139103322218715) (lf 3178785)) (node (lf 10805813401) (lf 8560262142083443769480) (lf 15638257863) (lf 3408225)) (node (lf 102815948431499) (lf 123709085573321) (lf 1925351) (lf 83572547584016)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 63228026216531) (lf 16175177937)) (node (node (lf 13892968591) (lf 126458199326806) (lf 13892968591) (lf 13892968591)) (lf 16443187381) (lf 123709622493337) (lf 2072701)) (node (lf 50031738724379) (lf 139100905906333) (lf 6510338139) (lf 3326259)) (node (lf 56628540153895) (lf 1679437) (lf 136904835670185) (lf 3391851))) (node (node (node (lf 900803498022609030) (lf 136349911810076) (lf 900803498022609030) (lf 900803498022609030)) (lf 26941189365777) (lf 1089990970954113170) (lf 133605898215603)) (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1515577) (lf 12765570287955624935450) (lf 1056831)) (node (lf 120409073868947) (lf 47834057990151) (lf 123709890961617) (lf 3178821)) (node (lf 1384489) (lf 8707854109071898132620) (lf 130307900137643) (lf 3391859))) (node (node (node (lf 13624369291) (lf 128655075131446) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 9003002018649834406036) (lf 13724936103172250435636)) (node (lf 29138736029715) (lf 1531963) (lf 53332555816989) (lf 3350935)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 16242262243) (lf 3473751)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 139104127639725) (lf 3219847))) (node (node (node (lf 43431850270731) (lf 1917034) (lf 43431850270731) (lf 43431850270731)) (lf 133603213598867) (lf 48934106505241) (lf 70926621024313)) (node (lf 1761463) (lf 102816283967642) (lf 139103053766861) (lf 3227941)) (node (lf 15100813465) (lf 58829979623499) (lf 1044962122311188646) (lf 3514795)) (node (lf 129205167022219) (lf 132505178595473) (lf 1892527) (lf 113259361976336)))) (node (node (node (node (lf 1171591) (lf 133051108442136) (lf 1171591) (lf 1171591)) (lf 34637904994319) (lf 12470512451469814947858) (lf 132507057856721)) (node (node (lf 26939175854089) (lf 136353804124246) (lf 26939175854089) (lf 26939175854089)) (lf 34638441930803) (lf 136904298930329) (lf 14020102025498287898684)) (node (lf 10537361547) (lf 4228341807) (lf 6376087631) (lf 3424567)) (node (lf 10847144912192706764806) (lf 6241787981) (lf 1925227) (lf 3539307))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 62125695672337) (lf 7852466261) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 131956831289446) (lf 5570453523) (lf 5570453523)) (lf 66524279136281) (lf 121510733373595) (lf 8658067569)) (node (lf 51131384569883) (lf 127007486189767) (lf 1013430876934635680) (lf 3293509)) (node (lf 7046832169) (lf 12322848423588720623686) (lf 1941613) (lf 3539315))) (node (node (node (lf 24740957921293) (lf 1523770) (lf 24740957921293) (lf 24740957921293)) (lf 32439284424723) (lf 1540282755513507910) (lf 139104664576213)) (node (lf 954862087250813074) (lf 11584834534455804051498) (lf 68725987057749) (lf 3514795)) (node (lf 1269903) (lf 14564270279) (lf 57731273252903) (lf 3391835)) (node (lf 58827831877675) (lf 53331750412305) (lf 139104127393965) (lf 3441021))) (node (node (node (lf 43433863536651) (lf 2064508) (lf 43433863536651) (lf 43433863536651)) (lf 1482805) (lf 66526963769417) (lf 13872496542763149099064)) (node (lf 10330428900450345582600) (lf 33539064438813) (lf 123709890928797) (lf 3211559)) (node (lf 123705863905425) (lf 120410416455883) (lf 62129454243881) (lf 3260771)) (node (lf 4094009387) (lf 132506252353737) (lf 70926084186217) (lf 126453501706256)))) (node (node (node (node (lf 13356032135) (lf 1277980) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899674126) (lf 133605361377491) (lf 64329148424243)) (node (node (lf 44533509529617) (lf 128657491050586) (lf 44533509529617) (lf 44533509529617)) (lf 1396146674501828646) (lf 9150562459341049888920) (lf 139104127525053)) (node (lf 102814874558603) (lf 1745097) (lf 53332555800609) (lf 3359035)) (node (lf 127005875314855) (lf 15906480331) (lf 1630362445917470794) (lf 3285391))) (node (node (node (lf 9597722763) (lf 133052584837166) (lf 9597722763) (lf 9597722763)) (lf 97318524493969) (lf 16443416787) (lf 66528306159701)) (node (node (lf 14161191059) (lf 133056611369066) (lf 14161191059) (lf 14161191059)) (lf 101717107875993) (lf 120960977617050) (lf 8657969249)) (node (lf 121508719730843) (lf 127008023044231) (lf 1859683) (lf 3440975)) (node (lf 11342766217) (lf 14027448523) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 112710479093899) (lf 126456320278586) (lf 112710479093899) (lf 112710479093899)) (lf 11289920813158069854226) (lf 14430134471) (lf 136905641074869)) (node (lf 1761433) (lf 103916399648939) (lf 68725718556701) (lf 3522835)) (node (lf 53328528777241) (lf 15638077641) (lf 1612345848116068390) (lf 3539291)) (node (lf 58827831861259) (lf 62128917192777) (lf 1974507) (lf 3441023))) (node (node (node (lf 9731956871) (lf 126457662455886) (lf 9731956871) (lf 9731956871)) (lf 7852204085) (lf 123709622509781) (lf 136905641107641)) (node (lf 14563877013) (lf 68723570745373) (lf 139103053717661) (lf 3359023)) (node (lf 160532187676712) (lf 129207314800843) (lf 13282160193960348811304) (lf 3408231)) (node (lf 7315365933) (lf 8855446076609906966728) (lf 62129722499121) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ca465c41f08c1 0xeda466c7ed046a 0xc8a467c3d50a26 0xc942ad48d186ba) (w 0x2356192846091a7 0x1df246bc8cd0c15 0x1f1438148d98fb6 0x237623d881091b7)) (q (w 0x2314456847b1029 0x238606082ea91bf 0x237645d88dd1151 0x22471c7c50f85) (w 0x239e07688e581ce 0x1da2474c7db0dfd 0x1f0e3e188eb8f8a 0x15cc33848ed8a56))) (q (q (w 0x23c63f186b291df 0x1f6435948f38dae 0x23de3e088f58db6 0x1d9247cc7db0f81) (w 0x1f6c3ec48fb8fb6 0x14ac47ec6b30eca 0x24063ed871e91ff 0x240e45b83e10fed)) (q (w 0x5fc39b87630de5 0x23dc33a49058636 0x242636a8782920f 0x494004490b8ac2) (w 0x243e47b88ee921b 0x128247cc8f90e25 0x107c25d491181be 0x24561cd88d09227)))) (q (q (q (w 0x1f6448bc7db0f41 0x15cc359860b1233 0xf941f483229237 0xe0409584c087cb) (w 0x247e0c9821c923b 0x1e82490c1d105d9 0x9ac17448e991d2 0x1acc36c87e49247)) (q (w 0x249e0628638924b 0x201a494c3171065 0x15cc46b492b81be 0x24b60ed821e91af) (w 0x1c2a497c26f0011 0xa3c334470b8f9a 0x192417a86929263 0x15f430249338d6a))) (q (q (w 0x245c3be49358466 0x15cc2af8603126f 0x9c249cc6b50b72 0x81c351493b850a) (w 0x139c43b493d840a 0x245249fc86910d6 0x12fc29c853b0876 0x194431a49418982)) (q (w 0x251624a853c9287 0x251e43b830b10ad 0x25263e987d50ecd 0x5624a5c58b0d05) (w 0x21c004408f811e 0x253e36d87d0929b 0x1d024a8c76f0ed9 0xfdc29e47418f4e))))) (q (q (q (q (w 0x1d0e3b7874292a7 0x1b4c38b47078e0e 0x255e3ed875492ab 0x1b5c39249598eca) (w 0x256e3ea87208daf 0x2236bc6d70eb9 0x1f424aec11d023e 0x45c004495f92ae)) (q (w 0x13d41f3832292c3 0x258e29c853d09f2 0x14ea3efc7df0d65 0x123c19184f907c6) (w 0x1c724b2c963092a 0x13d41914925924a 0xe04432496789f2 0x25ae36a870492d3))) (q (q (w 0x219a4b6c0890011 0x20ca4b7c86b0a22 0x25ce43289718be2 0x21944bac3e30645) (w 0x25e6095800892ef 0x1464445897b824e 0x1f6c389497d8a2e 0x26063e2874c92ff)) (q (w 0x1f044c1c7db0e91 0x182c36c87aa930b 0x1c143d387e08f57 0x261e11087058d66) (w 0x8844c4c6d90e11 0x260439f498b8ea6 0xeec4c7c457131b 0x264e27783229323)))) (q (q (q (w 0x212c423846b10a9 0x265e4c18764932b 0x5624ccc7d50fa5 0x2676094899b8112) (w 0x1c324cfc1290011 0x98637882610d92 0x1bd2364c72f0635 0x115a367c17f0d9e)) (q (w 0xe0426046f58e92 0x1d2604381588e1b 0xc6409489a19066 0x36442b88430012) (w 0x269632886869347 0xba24d3c0d90011 0x224d4c2eb009a 0x4a448649ab83d6))) (q (q (w 0x26be0808158935b 0x20ca4d8c96d10c9 0x256c38a49b38632 0x26de4a4852c936b) (w 0x25324dcc6510c65 0x14a24a6c15901ce 0x1f6c39d49bb8a22 0x259a4dfc765137b)) (q (w 0x1f543ab49c187ee 0x21d24e1c74b0eaf 0xfc429a49c58d6a 0x196c2c589670646) (w 0x2726343868b138f 0x21d24e5c6510d05 0xfc429d49cd8d76 0x21dc438832312ce)))))) (q (q (q (q (q (w 0x1aec35f88b0939f 0x21ac35e887493a3 0x2756484874e93a7 0x236c38b49d78abe) (w 0x2766150822111b7 0x12ea4edc7c50e7d 0x103c44e49dd8702 0x103c43949df9172)) (q (w 0x157a4f1c86913c3 0x145443449e58ae6 0x25f44d88867024e 0x219c4c8886492fb) (w 0x27a62a088aa93cf 0x23123f1c76f0fc5 0x27464e888ad0d7a 0x226a3d2c6d50f49))) (q (q (w 0x27ae41388b309aa 0xb6a4f6c7db0f19 0x1ec24f7c2fb03b6 0x1f6c3d649f18f8a) (w 0x27d6146831293e7 0xb2e0c081850595 0x12fc262839d0715 0x27e6046800893ef)) (q (w 0x27ee42481931139 0x1e824fec9ed0fa1 0x1f5438a49ff93e6 0x253c3d64a018f5e) (w 0xbec312894f8d2a 0x14b2501c6ad04b2 0x1f0433c452d8f86 0xa1414682ea8f87)))) (q (q (q (w 0x88c46d829a940b 0x236e358825903b6 0xbbc503c20503e1 0x1f343604a0985d6) (w 0x5fc00086ed1417 0x283e0ea81dd141b 0xbaa508c47b0ce9 0x1f543d74a1385e2)) (q (w 0x1894500829c942b 0x76c1114a178d62 0x189450082a29433 0x1f543bf4a1b8d62) (w 0x1b04000477f8f5e 0x39400446c18d86 0x1e8a50ec0eb0d87 0x18f43134a1f9332))) (q (q (w 0xa8447c86789443 0x288e3ea870091f3 0x10f42864a258e42 0x28a609684be944f) (w 0xa82490c2f11241 0x1b643934a2b8326 0x14b415b8a108db3 0x64c2b0452d88f6)) (q (w 0x284636a87188e4f 0x1f0a474c8e90441 0x8d430547c38ae6 0x15cc33c4a2d87c2) (w 0x1cee48b873a945f 0x182a48bc63b0d41 0x13ac4c94a3187c2 0x1312519c4bb1327))))) (q (q (q (q (w 0x11143324a3592f6 0x1ebe51187ae946f 0x245e31185b7122d 0x12fa51cc4b505d9) (w 0x1e9c3c94a3b825e 0x28fe2d28723147b 0x290635382930d41 0x1992508ca110f05)) (q (w 0x290e35386a10526 0x1e3a522c1db0b45 0x292638a8a478faa 0x10aa525c63b0d45) (w 0x36c4d34a4d887e 0x1ec43e28790949f 0x2946311859f0f63 0x1e3a529c6d905ad))) (q (q (w 0x2244fc478f9446 0x288e0c9829a93f3 0x1d1a52ac4490d4d 0x14d23a3c72f0f9a) (w 0x16e434b4a5787d6 0x131c49f82fb14b3 0x3244bc4a5b8d5a 0x297e25d84c114bb)) (q (w 0x219c28c85e910c9 0x26c406284c494c3 0xc8c1f383c912fa 0x25bc52f84e309ca) (w 0x1454434851910ca 0x15c4341497d90ce 0x235c305887514c7 0x25f600d897c91af)))) (q (q (q (w 0x1a2c532c6690c65 0xaac15481830856 0x17c40d681a9018a 0xd5c1ac84e7098a) (w 0x139419183370a96 0x7c4bd84c109c6 0x219428a886912de 0x29844be88670a32)) (q (w 0x298615b887492fb 0x299e2f885ed0359 0xe0400d800901ca 0x21a428c886512fa) (w 0x3bc4bec8670a2a 0x29ae20f84c494d3 0x1e02536c5b90c11 0xf9c4bb4a6f8f8a))) (q (q (w 0x1394191497790ca 0x29ce27284ba94e3 0x56253ac2fb103d 0xf042304a77809a) (w 0x25f41d8897708fe 0x29ee221832294f3 0x28d253ec5410ac1 0x143c51ac8690036)) (q (w 0x6b253cca7910d6 0x17b45348a7f8be2 0x6400f83c89503 0x29e653c8a810033) (w 0x29e443285171469 0x219404689b0946b 0x219400d8a669363 0x1064434851714f3))))))) (q (q (q (q (q (q (w 0x2a0651a8a6912fa 0x25dc2f6801914fd 0x665408a6910ca 0x14c0d5818100d1) (w 0x21c0b882270bde 0x13a4272897b129a 0x233403a89d8929b 0x21d443887ed056e)) (q (w 0x1a241fb83f9100e 0x6fc333836701be 0xce40c181bd0382 0x253441981ad034e) (w 0x139427383230906 0x6243588a5f0012 0x10845408a691086 0x6428b8869083e))) (q (q (w 0x6600d897d146a 0x64435851314f1 0x1a0c43a401994d2 0x24e20dfc63b0c7a) (w 0x2a449f87ed07b2 0x21ac02288750a6a 0x21bc1c588710d16 0x17940de85130a2e)) (q (w 0xd6c1ac82250bd6 0x219418e835706aa 0x21b41a181ad0356 0x29a40c4856d078a) (w 0x7e00f83250032 0x239a0d6c39d097d 0x644be801f0096 0x896473897c803f)))) (q (q (q (w 0x21d442b82b711b5 0x6f4139868b05de 0x20cc0d380750306 0x1c53488430312) (w 0xe14437804f00a2 0x107c4398019044a 0x145c434801f08c2 0x18f450d435b92fa)) (q (w 0xc44355825910ee 0xbbc43a866510ae 0x6f42ec82730d16 0x6ac2a081810306) (w 0x1fb41ad85ef10da 0xd7c1fb83f902d6 0x107c43985351282 0x37c40384610966))) (q (q (w 0x21a4241838510de 0x624289851710d6 0x13c003801f1086 0x894028831f063a) (w 0xd6e4be8a690032 0xd6c1e2ca6710c9 0x25a4434435b94d2 0x11822b6c50f0a26)) (q (w 0xdf4191841908fe 0x7c4be851710d2 0x8942b6886b06b6 0x6653483c50032) (w 0x8742ae859b0c09 0x6600d8018803f 0xc8a112c4450645 0xc8a1adc44506c6))))) (q (q (q (q (w 0x14ea1e2c47f0906 0x124c191459b82d6 0xb3246dc43b0d13 0x76c42b42cd8302) (w 0x16d42f3854c9273 0x1a2c1478666929b 0x15542d0497d8d06 0x1e4c50dc605043a)) (q (w 0x1b4436a87a10e02 0x1c7c39087230db6 0x1ab417d85b905b6 0x29c238fc1db0d62) (w 0x233438f4a3589c6 0x299e23886748e3f 0x91a38fc71f1065 0x235a123c2490302))) (q (q (w 0x73a124c8cd0d5a 0x1e8412448d78ae2 0x3b452f4a698db6 0x6fc296887494e3) (w 0x5e4279887712fa 0x5641af83e902b6 0xf241e583a30646 0x1ab422f845b087a)) (q (w 0x201c04480ef1086 0x4ac535887301be 0x239c2b68a71098e 0x1314435851310ca) (w 0x21ac473856d0256 0x15b64d883c88a5b 0xcd423080c50966 0x138c19183b107ce)))) (q (q (q (w 0x29c629684e5078a 0x215c53cc24b05dd 0x280e5018a1714ff 0x21b40c988e90491) (w 0xadc501853f0ade 0x21c443a8661119a 0xd7c1fb897d037e 0x64358853d0796)) (q (w 0x21ba124c83310e6 0x23a643686618a82 0x1ec04380490491 0x189a124c06b02aa) (w 0x1ab412c82fb129e 0x2a062f08870929f 0x21bc2a085b910da 0x1a4417882ed03de))) (q (q (w 0x2a02541c6ad0d2a 0x1d410f886d046a 0x7ac43788330a82 0x92c17781d103de) (w 0x1b6c37f87ad0c4e 0x253c42b8a830fa2 0x17ac5344a818d62 0xf6414e886f0e26)) (q (w 0x21b443882af0a82 0x21d42c3858b0d0e 0x18ec31e81bf0c3a 0x18763f686b11502) (w 0xbec16b89b50539 0x14c42b81d104b2 0xa34142806905d6 0x163c15782c9030a)))))) (q (q (q (q (q (w 0x18f40df88750d0e 0x210c40f86b10c76 0x26d6343887480d3 0x285c1458285056e) (w 0xbc4175824b04e6 0x1eb436d87d10d2a 0x1a44a7862310ae 0x1ab40ac81710c3a)) (q (w 0x21cc4038843103e 0x117c259841f0492 0x128c49f84c7080a 0x13a440f84e70a36) (w 0x13941e284e30646 0x3bc42180e70a5a 0x37c40388e70256 0x280a034ca7110ca))) (q (q (w 0x131402883850cc2 0x6fc4be8875056e 0x128c49f84c710e6 0x207c27384e30a36) (w 0xb22124c12b09d2 0xbb434583130302 0x18c414582710cd2 0x1441c2854b0c72)) (q (w 0xce4436824914d6 0x201c034846106b2 0x39c06f88430256 0xc8c1e280ef11ce) (w 0x13a427184e709ca 0x13c47340698a5a 0x1a420f84bb097e 0x187603484be8493)))) (q (q (q (w 0x239c30e804f0975 0x27fc304461d80d2 0x1ab40df85b90c46 0x19860e182c8837f) (w 0x21d4350868b0cba 0x182c30485730b6e 0x167a4a7c22d0d5a 0x1e343d68917922e)) (q (w 0x21dc4a787a10db6 0x17cc115822d037e 0x150443883cb0032 0xfdc2b7886f10da) (w 0x37c29a801906be 0xe14191854f01de 0xe041be80510096 0x14b409584c106d2))) (q (q (w 0x1014124887300d2 0x187420c845b08be 0x25fc3d0406991ce 0x21aa0dfc6050542) (w 0xa82124c50f0a6a 0x18ec341452d9422 0x1a443d6c5710c3b 0x1ab43d087d10c0a)) (q (w 0xabc2b8868a929f 0x1c4c3be82a10abe 0x1df6358894f0db6 0x21d415b8573037d) (w 0x21bc46685b90efa 0x178c2f4819310e2 0x259c43b89730be2 0xc9419e833510da))))) (q (q (q (q (w 0x3bc42186b10d5a 0x5c426380df100e 0x145c43282490a7a 0x1a4434850f10d6) (w 0x1c0c3c1801e837f 0x1b6c36986d50f42 0xa8438987170e32 0x1ac435682b70ae6)) (q (w 0xa14164401f8326 0x1a1c319858f0da7 0x7c43a86510d06 0x152c4368871119a) (w 0x10b4285832310de 0x25cc2f685f10bc6 0xf2421e839d0706 0x5ac0b881bf08c2))) (q (q (w 0x21ac43282490a7a 0x145c4d888e70a1e 0x201c077884301ce 0x6fe034886901be) (w 0x11741e283790791 0x143c4358865037e 0x39c28b89b111ce 0x164a0dfc06910d2)) (q (w 0x92634186870396 0x21b4437801f10ea 0x25cc2f685e9046a 0x3bc4218461087e) (w 0x11fc1f380df100e 0x21c41f687ed12ee 0x145c43281bf07d6 0x1a4434850f10d6)))) (q (q (q (w 0x145c43281bf0782 0x14ea034c06910d2 0x25bc25b8151077e 0x1454434851910ca) (w 0x29fa0dfc06910ce 0x87415181d103b6 0x253c36d86ff0e26 0x16e4466801f10ea)) (q (w 0x21c429881710326 0x17c42f1815910da 0x1ac41e389730bda 0x201c1bf886f12de) (w 0xe0450e8843149e 0x6fc434851910ca 0x144428a893f098e 0x168a1bcc06910ce))) (q (q (w 0xde425f43c1947a 0x219c28a8869037e 0x7c43a437980d2 0x21c40b888db119a) (w 0x178c4a0853510da 0xefc4b985ed0be2 0xdfc437837712de 0x28744218a4f100e)) (q (w 0x6fc28c88650702 0x145443483790966 0x25da00fc06910ce 0x5441e485390876) (w 0x12ec260801d002e 0x21a4432893f14be 0x21c438f886e837f 0x215c40f83ed10da)))))))) (q (q (q (q (q (q (q (w 0x17b42f885e30bd2 0x41c096811b0792 0x297c260801d002e 0x7c0df886910ca) (w 0x219c28c85150a22 0x286a1bcc06912de 0x1b4437f878d0f46 0x76c3e887d30db6)) (q (w 0x144435886ad14b6 0x17c441984e9103e 0x21944b7851510d2 0x1ab603488670a32) (w 0xbac15681e713e9 0x1ab442b826b05de 0x5bc2dc88cd01e6 0x14f4438886f02e2))) (q (q (w 0x178c2f4800910da 0xf2400e833706ae 0x31425a842b1362 0x14440df868f0032) (w 0x17c4272832309d2 0x21a41bc84e312ee 0x1464432896f0a2a 0x6600f806910ce)) (q (w 0x25ec0ab801d0791 0x6fc00c84c4837f 0x25bc1bc84e312ee 0x1454434851910ca) (w 0x6600f806910ce 0x1c2200fc3e712e9 0x1f4434b40698f56 0x282c39741bf8db6)))) (q (q (q (w 0x152a1bcc31b0002 0x1b462f786ad8bd6 0x1a7436ac2930cd1 0x1bfe1fb83228db7) (w 0x14e2384c07b02b1 0xbba389c53d0746 0xd7429c471784d6 0x1114350471f8a76)) (q (w 0xfc430783230e5f 0x1e0e2c786828efb 0x1e3603d817102b1 0x1e8e34e82930625) (w 0x3ca015c02b0645 0x1eae2628a6b018a 0xd0246dc6b910ed 0xc84284494f86ae))) (q (q (w 0xf8429545078a0e 0x25be3b787a88a13 0x12fc4bac4490c61 0x139c35249f5883a) (w 0x163c24486829407 0x1a0c0e586869417 0x986130817e9423 0x285e1d183ab0151)) (q (w 0x131250dc0f10011 0x9ac31c41ad835a 0x29a647e852694b7 0x12ac538c7570fb9) (w 0x1ae42668a7f8d66 0xdcc1bc4a818a1e 0x13c1c5436b86d6 0x61a541c4bf0976))))) (q (q (q (q (w 0x1a841468a85841e 0x1992543c6871422 0x100a544c28b0c5a 0xc7c29a853902ea) (w 0xea42ed4a8b8642 0x2a3e09682ea951b 0xb562d282d50c51 0x6fe25581bf0ea9)) (q (w 0xf541dc89bf0a49 0x2a462dc859e8eab 0x2a4e22b89970a55 0x2a56208840706f1) (w 0x125624a848f0645 0x1bfa344c48d0d11 0x1e9c3ad46ff87e2 0x169425587938f26))) (q (q (w 0xba254cc371152f 0x19e254dc28b0526 0x23b62b9847b11da 0x2bc05580130061) (w 0x2a763ee86b28027 0x1d74311876f0f69 0x23ce479875c953f 0x18ca3b6c96f0ed9)) (q (w 0xf7c301496f84d6 0x46c0ac4aa18aea 0x2496492829c9547 0x26fc1db4aa58496) (w 0x1f843594aa78a56 0x1d3447585268fc3 0x23ae1ea86028e9b 0x14aa554c1ef0e2d)))) (q (q (q (w 0x131c5344aab87a2 0x1acc3f18750955b 0x2abe26e8a688fc7 0x2a7237ac7db0de9) (w 0x2ac63e987db8faa 0x13345344ab38d22 0x1f4c3ea87dc956b 0x1ce639c831a8fa7)) (q (w 0x14923eac243030d 0x156a3ecc7d911f6 0x1dbc3a847dd926e 0x1acc3e986968ea3) (w 0x23ee0f7892e8fa7 0x1f9249bc16f0a71 0xb7635982dd0db2 0x1c7255bc3830011))) (q (q (w 0x12c0ac471d8e5a 0x2aee15b89249573 0xb6255ec01d08c1 0xd0c2304abf85f6) (w 0x12141244ac1957a 0x2b1624285349587 0xab4563c01b0351 0xab40c18ac69593)) (q (w 0x25664ac8528958f 0x14d213fc27f0c99 0x922565c3a9074a 0x24643594acd887e) (w 0x2b3e2b9855a9233 0x2b463b4898108a9 0x2b4e32a82650c65 0xc6a543ca870d49)))))) (q (q (q (q (q (w 0x15c430147338e66 0x1c863ed872095ab 0xa4c17547db85b6 0x2b6616f827095af) (w 0x1a0a56dc5850d05 0x19443504add887e 0x2b8608384ae95bf 0x1d92539c37b14e5)) (q (w 0x164a571c5250dea 0x5ac29c4ae58382 0x2ba631d869095cf 0xc6a575c9970a49) (w 0x14fc31847378e6e 0x18e4145866895db 0x6cc2c14aef8c62 0x2b020d9c55b0ac2))) (q (q (w 0x1f643594af1890a 0xee44df85288fb3 0x1044203836a95e7 0x1d1e3a3831a8823) (w 0x1d7257ac4910d0d 0x4c4262475d8ede 0x1c8639082d88edf 0x2b0257bc4eb0d41)) (q (w 0x276c3c04af988fe 0x276e27a86a08f03 0x23f42944afb8cae 0x2bfe08384ac95fb) (w 0x29c63598a710959 0x2c0629d84430a79 0xeda581c9670d41 0xcb44674b05865a)))) (q (q (q (w 0x2c260618008960f 0x1b6a19ec33d08c1 0x1aec47746db8892 0x24d635d893491df) (w 0x1d52284c6bf0a11 0x13dc54547558d7e 0x2a4e2888a929517 0x2a9a297c52f0ef9)) (q (w 0x143c55a477d8a26 0x23b635e88ec954f 0x24f3c01913cd 0x1b3400046cb8d96) (w 0x1b1636280008d9b 0x2e2000c6c70001 0x1bb40bf40b98dbe 0x1b7e377817e8d8f))) (q (q (w 0x5fa376c6f102fd 0x1bf4100417f8de6 0xa0e38882828403 0xc6a377c7310635) (w 0x1f94359431b8e6a 0xa0e3e282828d67 0x1b72100c7a70401 0x1cb437046dd8e5a)) (q (w 0x1b9639686e48dc3 0x1dca05cc72d0171 0x1f3c36246f18f9a 0x1bbe3e786ee8d8b) (w 0x2379c7bf0ee9 0x1efc36f40018f7e 0x1bf63df87328dbf 0x1bb2388c79f0eed))))) (q (q (q (q (w 0x1e7c18d46ed8f3e 0x1bae3b186ea8637 0x1cda365c7630d95 0x1cac387472d8ec6) (w 0x1b3639586cc8e1f 0x27ba395c43f1511 0x144c3aa4731862e 0x14be1fb852e8e67)) (q (w 0x14d239ac6b9154d 0x8140c34737873a 0x1d8e1b88b048eab 0x2afa3b9c7570e79) (w 0xa9c49d4775821e 0x10a406586328eef 0x1e9e00b80f28f3f 0xbaa3dfc2050625))) (q (q (w 0x32450447c5940e 0x246430447cd800e 0x1f9616985a28f9f 0x4b44f7c37d0981) (w 0x25d621e8974940f 0x2a26319843f0c71 0x562553c9c30961 0x176255ac06b020e)) (q (w 0x2c163528abf841e 0x46417549db93b6 0x1a5c4af84ae9617 0x257e17d84d5021e) (w 0xde2586c65315b5 0x180a587c32f064e 0x10145764b119232 0x2c4e062842895db)))) (q (q (q (w 0x35a58ac53f0c71 0x51c0a580bb0522 0x51e4d481f08177 0x13ec1f981750a75) (w 0x26a602481f08523 0x2c5e3048a1f0d25 0x92c58cc4050c69 0x92c2028b149637)) (q (w 0x1f4e2dc87d2962b 0x1f3a58ec8f3095d 0x6ec15647cf8b72 0x41c20284be963f) (w 0x9ac3e287169643 0x107c1cd84ba8f8b 0x2c32591c4e5158a 0x27c439f4b25891a))) (q (q (w 0xcc41dd4b278c46 0x1dcc2554b2980e6 0x12ac3ae87a89657 0xdc40df47a98c06) (w 0x1d743c24b2d8b72 0xdc4196855b0956 0x1dd430f84ac965f 0x1cec1db47758d2a)) (q (w 0x10fc3524b318c06 0xdae193836a9667 0x1cb43c44b35865e 0x2ce6366878a966f) (w 0x2b0259dca150c45 0x28f43a74b3d8bc2 0xcb42a084530b3e 0x130259fc40f06e2))))))) (q (q (q (q (q (q (w 0x3040044b41825a 0x17142e189049687 0x2d1e2dc8602968b 0x2a0c56ec61315b9) (w 0x2d2e14681869693 0x196c582cb050d41 0x2d3e32d86a0969b 0x1dd25a8c63b0d0d)) (q (w 0xbaa3bac4d5021e 0x1d625a9c1070496 0x2a7c2554b5593e2 0x29fe1b88a7e953f) (w 0x1f6220bc747082d 0x6e42bf474787aa 0x13fc28083228373 0x1e76367879c96af))) (q (q (w 0x61a397c4430e5d 0x290a5acc2430482 0x26643484b5b8e5e 0x2d7e2dc869096bb) (w 0x12ac192840508c1 0x10b25b1c8cf16c3 0x19e25b2c461018a 0x106c318427f84fe)) (q (w 0x9fc3384b678cae 0x2da632c863284ff 0xe4e1cb8393076d 0x19d25b5c39f0715) (w 0x220dcc6710372 0x1d842704b6d818a 0x108400444e18dfa 0x1e2e367878a8ec3)))) (q (q (q (w 0x149a5b7c33908c1 0x2d7a4a4c6951292 0xe142604b5f8c7a 0x2dce00b800896e3) (w 0x2dd6177830903e1 0x2dde31a869d05d5 0x2b1a568cad10a4d 0x2b8a563c6691262)) (q (w 0x9ca571c32d07aa 0x2dee1768b79850e 0x92c14e4b7d85de 0x2e0608f82ec96ff) (w 0x3242154b8383de 0xdec5398b858982 0x14ea1bdc32109ca 0xcb42294a738dfe))) (q (q (w 0x1f3606587cc970f 0x170c3014b898856 0x11fc29c43cf879e 0xd545b24b8b94e6) (w 0xce45b24b8d863e 0xe2c2604b8f863e 0x10ac00380c91723 0x9ac1564b939506)) (q (w 0x2e5e1848186972b 0x13b627884ed0645 0x1a825cccb370b01 0xda448b4b9b8ba2) (w 0x245e25f84c1080a 0x2e7615784630d0d 0x2e7e24484810645 0x2e8626b84650a49))))) (q (q (q (q (w 0x2e8e24c84910645 0x23425d2c44912f9 0x25f2468c4430746 0x12ea5d3c31f0b16) (w 0xaa40d34b85970a 0x69e2b7801b037a 0x2ea632e82bd0d09 0x2eae19c81a70d15)) (q (w 0x2eb62e783090d4d 0x2ebe32e83050d49 0xba417680c704e5 0xc7c1af897c9763) (w 0x1f7c4f886229767 0x2ede1498666976b 0x173c5dcc30f0d4d 0x2ef616081869777))) (q (q (w 0x16245dfc2c10d15 0x2f0e0e1868a9783 0x2f162c981830ccd 0x2e1a5e3c3cb0a69) (w 0x1f8e3f18b87881e 0x2b7a5e4c4d106f1 0x90430c4bcb9326 0x1a922eac5d5179b)) (q (w 0x255c5b14bcf841e 0xe7c25d4b63937a 0x13bc56f4bd18752 0x2f564a8879497a7) (w 0x2f5e20f8bd1173d 0xbaa5ecc3a30645 0xf545a34bdb84d6 0x19541338634968f)))) (q (q (q (w 0x2e7c5eb8bd297bb 0x1a8c185850497a7 0x1a8a5ebc65115be 0x174456f4bdf8ba6) (w 0x10744c98be18646 0x1e7e3cf863097c7 0x1dd25f2c26b1591 0x5a40ac477585f6)) (q (w 0x71c2c94be7810a 0xc942a0855a97d3 0xc7c32d824897d7 0x16342c281a897db) (w 0x2fc6236845497df 0x1a0a5a6cb4d0645 0x2fd634c8bf386be 0xc8a5fbc25b0d99))) (q (q (w 0x13025a7c993169e 0xcd45b244ed89da 0x3144fc4bf9863e 0x2ff618f850497f7) (w 0x63e2bc818f0ab9 0x15e639687bb0c95 0x2a0253dc39d14f5 0x10dc2bc4bff880a)) (q (w 0x16e45744c018502 0x300e329863095d3 0x300634b8c010d21 0x25d2602c54b0f3d) (w 0xc8424d4c078a96 0xa1c138449b863a 0x302e13782ee9813 0x1a0a47bc8f70cf1)))))) (q (q (q (q (q (w 0x1cb43dd4c0d8b0e 0x30463b6852a981f 0x10b20efc1df0b49 0x1d443da4c138876) (w 0xc842e88a42982b 0x1a841d28abe982f 0xc842ec4abf8d4a 0x306e3b6860a9833)) (q (w 0x115260ec3e10a12 0x103c2294c1f881e 0x308e2b9860a9843 0x1f0a612c92f05d5) (w 0x270c22c47c391ea 0x1b5c16d4c278956 0x12142728b848daf 0x1a643414c298d12))) (q (q (w 0x30b632e86869857 0x1a0a617c4490645 0x259a618c6a111a2 0x30ce29e853b0926) (w 0x2cae1b88b2b0ec5 0x1d2a61ac7430f29 0x3bc1644b3b9676 0x30e638e82a0986f)) (q (w 0x10aa61dc43b1505 0xf8c3444c3d8196 0x31062228666987f 0x13744a44c438d0a) (w 0x2c5e3578b16988b 0x1894206829704b9 0x1dec38585430c46 0xa5e5a286cf0d8e)))) (q (q (q (w 0x150e32486471689 0xbec2be857b052d 0x19c447782ff05fa 0x1a545af86910cea) (w 0x1d944f986af0c7a 0x1da447187671332 0xbf608784ac852f 0x12fa17fc01b16d9)) (q (w 0x23f4284457d955a 0x1a4606f88048c93 0x1a423b4c1ed05dd 0x146c42a899508f6) (w 0x23f617d86968d23 0xc8a4f9c1ef05dd 0x1312556c4fb09ee 0xa1c1774b45825a))) (q (q (w 0x48c1764c4785da 0x111421d86309893 0x312e21d8428888b 0x562626c2870d49) (w 0x2c4a627c11902d6 0x2a9c5c34b138876 0x270c2294aa7881e 0x26fc1dc49c38962)) (q (w 0x9fe607827e98a3 0x4a607c26f05d5 0x4e05781cd06ca 0x314e104820b0d4d) (w 0x315613386550c65 0x2a4262bc36d0b45 0x31c1744aed95da 0x264c25f4c5985da))))) (q (q (q (q (w 0xf844db8a5898b7 0x2e965d28682936f 0x2f164be8bc50491 0x9ca3bfc77f0c45) (w 0x28041504c5d8516 0x1a2c31d82af0c46 0xbfc2304a018d06 0x2dce0618b7298bf)) (q (w 0x882630c989043d 0xe6c200406980d2 0x3196143831298c7 0xaac1774c678412) (w 0x130421e8bd898d3 0xa2c1384bd9898a 0x5e2635c6390c62 0x16fc3494c6d8586))) (q (q (w 0x31c6116822a98df 0x18e2639c41f0c71 0x31d620f86310516 0x18e20fbc1f71419) (w 0x31de20f8c7504e2 0xb6a63cc1eb16f9 0xea42ee4c7b944a 0x1e3e3c785a28bbb)) (q (w 0x56263ec3250ac1 0xce41914c7f8256 0x6540c68a0c9903 0x1412641c55f031b) (w 0x321635286a30752 0x29e2643c2590c4d 0x29e610e82a303a2 0x22644c4630d05)))) (q (q (q (w 0x28543134c8b8702 0x323e4c4821c991b 0x28fa648c2590535 0xa341644a3f8a82) (w 0x2eda649c6871422 0x13cc2604bb78d3a 0x2dd41754c958236 0x10ac21e84c096eb)) (q (w 0x32661c08c978ede 0x326e001800701e5 0x327615680eb1611 0x18ca64fc43d0855) (w 0x17b421587a30a96 0x326c260843d02ce 0x7c400383810ede 0x328609682ef040a))) (q (q (w 0x316a651c1931151 0x2cce18f84eb1666 0xc5412682f505ad 0x316e06d8008849b) (w 0x1a9a652ca7b0a75 0x15042d04ca78bae 0xd641a24ca983b6 0x32b62dc86929957)) (q (w 0x65e36286f7032d 0x5621abc3570689 0x15c50646c5822e 0x1504312405580aa) (w 0x1bde328896e80af 0xe741438ad90b69 0x2b662e686a10d46 0x1a8c25982df0b69))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c51c4caf8d42 0x32c617084c09473 0x16a42d58a390d4a 0x1e7c342893b195e) (w 0x2b641918b9f06c2 0x194431986310196 0xc2435145a9888a 0x24ec14281870b9e)) (q (w 0x32c2d486871422 0x16a632886330c62 0x1fba2d5c32d0775 0xf643054a3987aa) (w 0x1c16382822295b3 0x210a657c48510d5 0x1cd443449b39366 0x328e651884a8e6b))) (q (q (w 0x1afc1ea8c510a55 0x231c557882c98a3 0x111422d879e9967 0x288c4194cb58c62) (w 0x32de26e85269447 0x180a65cc1c30d09 0x37c1644cbb8d6e 0x22dc19683bc997b)) (q (w 0xf544324cbf9106 0x1afc4754cc18c06 0x330e09682ec91d7 0x23d2529ca530d65) (w 0x23641dd855f0436 0x12ba662c32d137a 0x1ac435784cf12b2 0x78436586fa92b3)))) (q (q (q (w 0x331e09682ee8df7 0x6ae11585ef0355 0xbb2664c7730771 0x10f42164ccb8252) (w 0x1cec1dc4ccd896a 0x333e1ec837114da 0x1a9c35184490cc9 0x334e378854699a3)) (q (w 0x333a66ac1e3030d 0x24c2667c6b10d5e 0x21cc498c6331512 0x3366045800899af) (w 0xc4c0b380db1345 0x37442182cb062a 0x269a165c28d0d1e 0x82406d81ab010e))) (q (q (w 0xb1c4d98187040a 0xb2e14682cb0586 0x3164176812918b5 0x268e421831510ae) (w 0x268c66dc1eb149d 0xc5442b89b30596 0xf5c4ac42cb9086 0x21c66c495986e2)) (q (w 0x3366235886a9347 0x2562165c0dd0595 0xdc4579495982c2 0x2bce35886af07ae) (w 0x219a494c92910ad 0x268c4d94cdd881e 0x21b4196886699bf 0x338e176885699c3))))) (q (q (q (q (w 0x339606e85eb1365 0x21ca673c28d05d1 0x36c4d64ce98c72 0x33b61848bb099d7) (w 0x1992677c43d0851 0x24f41038a5594aa 0x9cc16182bf030e 0x21dc17682eb01b2)) (q (w 0x17942ec4cf18596 0x1a9435181f10752 0x33ac6784cf3927a 0xba40948cf299e3) (w 0x33c4142828f05d6 0x339667282cb10ee 0x26b4171808b0455 0xbbc06c827285c7))) (q (q (w 0x6f415f89b305c6 0x21dc18481870386 0x336c672828d0596 0xc240c382bf1366) (w 0xb2c43b8ce5051a 0x336c06e89b2857f 0x26cc4d189ae8597 0xafc1658c0b0e2e)) (q (w 0x2f3c35042bf99d6 0xb8e06e88428597 0xafe15f8857062a 0x153a4d7c4cf15e5) (w 0x339a579c56f0bce 0x6f41154bcf850a 0x295433141bd8386 0xf5c1f088828cc7)))) (q (q (q (w 0x1334267883094ab 0x302e4d6885c9063 0x1abc2848a390a55 0x1b443194a398d62) (w 0x257e1b8895e99b7 0x3396452847b1019 0x215c673c3151085 0x33c64de83b899d7)) (q (w 0x33d6367877b0a89 0x33aa67bc371076d 0x3b44d64ceb81de 0x33ac67dc15919f3) (w 0xb9a67ec0e71346 0x6f41648285051a 0x3bc0a8800903d6 0x33f467582bf01da))) (q (q (w 0x239a173c0e71346 0x16e45984ceb83d6 0x21dc438837107b2 0x2cc635886af10d2) (w 0x33ee07389a319f5 0x1ec67ec07f0011 0xb9c07789b299ff 0x281413982ea9a03)) (q (w 0x209426e88a6940b 0x18f43fe48259062 0x1241764d039002 0x152a682c12902b2) (w 0x34262ef8d078bc2 0x142a685c27305dd 0xbaa686c5390e26 0x1a8a5b9c15916e6)))))) (q (q (q (q (q (w 0x1d44c84d0f8ca2 0x2646358832d07b2 0x2b423a6c74d183d 0x2dca688c6b10d5e) (w 0x12c5354b739a0a 0x344e1d485d89a0b 0x2b268ac30505d1 0x4a40ac4027804e)) (q (w 0x5844d74d178012 0x26cc4d18158935f 0x14f268dc1191a33 0x115c1e5886b08c6) (w 0x1d044c083b7119e 0x3476257875b0eb2 0x118c1e5898f0ec5 0x133c43585390a76))) (q (q (w 0x263e19686b1098e 0x21b41b8832d1a3a 0x17942f7897310e2 0x4b443482150d62) (w 0x26cc0838cfb10ce 0x34762f5886e99f7 0x346c4d9881f19f6 0x18ec58c4cfb9a32)) (q (w 0x346e26688689a33 0x347e67d812502b1 0x2caa690c63510e5 0x219c4348873081e) (w 0x8a41774d238d62 0x26cc68f8cfb024a 0x349606289f69a3f 0xc7c2854d27800e)))) (q (q (q (w 0x30c68f4d29863a 0x20944f54cfb99f6 0x347e694871e93d7 0x344e3518d130d49) (w 0x66c040c0810455 0xfe4191419b847e 0x264c2824d2b87e6 0x11245ab83a312ce)) (q (w 0x1a1c1b08ae49a5b 0xc842004d2f8d0a 0x34ce1ea85289a63 0xeda69ac5730c09) (w 0x312269bc453131a 0x162c30c4c498616 0x1a8c69686a69a73 0x18642f085949a5b))) (q (q (w 0x197418286a29a77 0x34fe37f85349a7b 0xc8a6a0c371095d 0x48c25f4d4387f6) (w 0x1e063c0855a9a8b 0xd0a3bfc77f0ab5 0x351e2168b65000a 0x2c4635b85b91621)) (q (w 0x1682186c30d0d49 0x1c1c1104d4983b6 0x1c2e38586c69a97 0x21aa6a6c5870645) (w 0xc3c35548db91b6 0x242c3f04d4f96ae 0x43c58e490b8a82 0x11c44024b1d862e))))) (q (q (q (q (w 0x11c443a480590aa 0x11ac238880e9aa3 0x206423688b09aa7 0x11ec4054d539aa6) (w 0x1c4c191480b911a 0x1a1c5df86530b1e 0x11c4236887510d6 0x394077827510ce)) (q (w 0x35560c18463055a 0xb9c1608d5110cd 0x18e26a8c1991aaa 0xa9c0958d230852) (w 0x17ac0ac886f0a96 0x21b417380091346 0x17bc11d8403063e 0x79411585f112e6))) (q (q (w 0x268c2f280eb0012 0x131c15483cb01ca 0x61c29e87130a72 0x11b443a886b057a) (w 0x118c173886708e2 0x14e41af8c2e85cf 0x1a1c345853d0e26 0x11b443a886b0e27)) (q (w 0xb9c077886708e2 0xb3c23188071aa2 0x9d2173cce7062e 0x30be145862d0196) (w 0xf642dc82fb162d 0x21bc4b9822d10ee 0x17ac115865110e2 0xb3c15582750bca)))) (q (q (q (w 0x240f2863b062e 0x2b926a8c0eb01ca 0x355629a8d3f06be 0x23642af832d12e5) (w 0x355426386950fa2 0x194c43b82fb1aab 0x207c18b86af0ca2 0x6242b8863b02d6)) (q (w 0x348c4374d5790da 0x21c42f5897307b2 0x112433389c909ce 0x17942c94d238d0e) (w 0x131c6914d5986be 0x21b46ab8d590a6a 0x61c6a882ad0346 0x5540b887ed062e))) (q (q (w 0x5ac40f86870d16 0x35544364d2390ce 0xab417d81890346 0x1974145865f10ee) (w 0x219c18b86af1a46 0x1a1c31d816b103e 0x2cc232fc68b0ae2 0x19441968051098a)) (q (w 0x9d443789730456 0x3940aa8151185e 0xab464e85eb10da 0x6645e0858d038e) (w 0x1a2c2b8865f0306 0x219c18b82cf0d0e 0x1f7232fc1710fda 0xf64439860b0a82))))))) (q (q (q (q (q (q (w 0x25cc66d822d065a 0x17ac438822b10de 0xa9c00485e503ca 0x61c3f680e501d6) (w 0x19f42b882c1057a 0x1abc0aa886d10ce 0x17bc32f8171062e 0xc7c190840283cb)) (q (w 0x2e944be85350fbb 0x103c59387629663 0x2e4a691c5410d62 0x35462998b850736) (w 0x21a46a8893f0a69 0x2cc4347865b1a46 0x17944b9887107b2 0x21cc2f5886f0be2))) (q (q (w 0x18ec0b887ed062e 0x21ac34185ef10da 0x33c1414b3190ce 0x1ce436086cf04a2) (w 0x2ca4037836d0d92 0x1f5c4de83bb076e 0x2c5c34982390fa2 0x21c419683d90b72)) (q (w 0x17ac2f2897310de 0xbec18b86b10d5e 0x21b4598865110ee 0x794341863b0bde) (w 0x1fb40b5881f10ce 0x61c0fa82af02e2 0x21ac32f82c1057a 0x33e4dc887280df)))) (q (q (q (w 0x21ac32f82a900dd 0x119c236846f10ea 0x339c231886708e2 0x339c077880705ce) (w 0x354c405889680df 0x2024236887883cb 0xa0e14582ac84a3 0xaa6272837d0979)) (q (w 0xb9e23083591581 0x197e455846d1025 0x1f5e15680c304e9 0xc8427a85d90d55) (w 0x2c5e07788669017 0xb8c167806f1251 0x12544a9406f862a 0x30543144315863a))) (q (q (w 0x1a2a598c40f183e 0x2a4a60ac46106b2 0x8544b94d23865a 0xbb40f58b089aa3) (w 0x12fc4f54d5585d6 0xc9c5cc4d57898e 0x19e02280669733 0x14f24a0c4e91281)) (q (w 0x5c429d4d59878a 0x2c4e22d8b129ab7 0x33325dbc449176d 0x195c57b4ccd8192) (w 0x17561fa85d495ef 0x2962536c6b714d9 0x145460f4a598d6e 0x1d8e28b8762983f))))) (q (q (q (q (w 0x2e325d0c5111741 0x145c5c34b8d86ba 0x34ce35f8d32970f 0x2d1a60ac4891829) (w 0x145c3f14b478d7e 0x349e0938d268fc7 0x243a5ccc32d1731 0x145c54c490f8d76)) (q (w 0x1d1e35f87469533 0x270a553c517154d 0x145461349c38a2a 0x330635f8cc0984f) (w 0x34da4dbc6bf136d 0x12346144d378a32 0x2cbe28c8b2e9853 0x2e82550c6bf1541))) (q (q (w 0x1adc1e74ba18d72 0x2fc62888bf0879f 0x2fe2610c5151841 0x144c6994bf98912) (w 0x2d7e35d8b5e9a67 0x31e2628c51318a1 0x144c3a34c79800e 0x29fe28b8a7e8e8f)) (q (w 0x2cfa595c5191655 0x14646624b3f8a32 0x357610385d8998b 0xcb41eb80750775) (w 0x12dc1c64d5f8a22 0x2a245324d61809e 0x358e26384be94cb 0x20026b2c5410ab9)))) (q (q (q (w 0x157a6b3c88907ae 0xe6c1c44d69865a 0x35b62f289289ad7 0x140d44d6f859e) (w 0x1abc622427584ea 0x266452c4c458d62 0x68c6974d718ece 0x32606486389ae7)) (q (w 0x3bc3eb84450939 0x1b446b985930306 0x35ce34283610bde 0x21a41b8898f095d) (w 0x54408b812b103e 0x1fb24c7c6b1020e 0x21ac1ec8d7582e2 0xcb43588b07076e))) (q (q (w 0x24fc5748632960f 0x131c21e85270856 0x1abc43484c50982 0x5640ad806f0d62) (w 0x2ba616789291346 0x30bc34385311ae5 0x2ba426284c1054e 0x2c1c1b4837110d2)) (q (w 0x26643b2898f02b2 0x1d2c4c187410eae 0x2419684570e9e 0x39406e88671346) (w 0x21b443780eb01de 0x25cc2f785eb0da2 0xb3c35888711252 0x35bc673806f062e)))))) (q (q (q (q (q (w 0x21c6ba8158931f 0x180c64e886b07b2 0x16640c482af15c6 0x1f042ad855f0cf2) (w 0x1d3c4c187a51212 0x130420284c708a6 0x1bc35886af098a 0x21b4196857319ce)) (q (w 0xdc443483690bde 0xb3c49485eb10de 0x22571c31712e6 0x4ac0938ae981d6) (w 0xdc44348ae3185f 0xc5c4b9887519ce 0xb3c49485eb10de 0x35ce6178ce695c7))) (q (q (w 0x18ec47786f50f81 0x270c43984050c62 0x41c6b98869154e 0x1b4443a806f0d62) (w 0x24a42f7886d065a 0x2b8c18b8973059e 0x5643a08b068deb 0x39422b89a30e9e)) (q (w 0xcb4673806f0d62 0xb3c49485ef10da 0x2b8c37a831712e6 0x207a037cce7162e) (w 0x1bc438431782be 0x348a037c98f1ade 0x1bd61ea86b18d5e 0x263e45e85731191)))) (q (q (q (w 0xc8421e84030a69 0x1e2c2c049c3863e 0x2a9e2b586328f17 0x1a12195c32b1529) (w 0xf6443e4ae38526 0x17bc4364ce78fea 0x226c60f888c9a47 0x12c2457c8af1adf)) (q (w 0x18f444c4d7386e2 0xdc42d24895912a 0x35de1b280309aeb 0x24c215dc2bb1209) (w 0x198c5ef493184d6 0x13ec1e246638ba6 0x35e62b98ad897bf 0x35ee19285710add))) (q (q (w 0x2f965f281bb1729 0x61a6bec0650425 0x10fc3334d7f84c6 0x1ff41ec88849b03) (w 0x360e2f7854a8ffb 0x2f12402c805108d 0x15cc33948478892 0x3340688054978b)) (q (w 0x18c202ac13b0272 0x107c55e4139883e 0x35c66b88d328277 0xbb26c2c3850edd) (w 0x29b26c3cd7f060e 0xbba50fca59143e 0xa5c2934d879b0e 0x362600d8b94852f))))) (q (q (q (q (w 0x307a6c5c3d914d9 0x12d42144d8d88e2 0x334460c86649b1f 0xd743454c199a26) (w 0x98c3334d9186be 0x304177466784d6 0x365650a86249b27 0x235a6cbc40f165d)) (q (w 0x10146b140218042 0x12b468c869491af 0x23c447a875d0fa2 0x358e19684569a33) (w 0x23e615b847111f1 0xbaa6ccc2bd1779 0x2b5c4b74d9b860a 0x1340288a6a95af))) (q (q (w 0x367e16486869b3b 0x31626d0c7cd0c69 0x64c4224da383c6 0x1e3c4964da590fe) (w 0x18923c7c06f03b6 0x1ec62a08d490f62 0x1ebc10e4da784b2 0x194434247af8c4a)) (q (w 0x21f41b8889a9b53 0x1bc18c88409b57 0x3524524829a9b5b 0x96418c85410326) (w 0xe542198b369493 0x18941a781b70b06 0x15742b085a50c52 0x15040ed8a49043a)))) (q (q (q (w 0x1c6451e890912d6 0x96414d8715142a 0x35f22c1c3190326 0x57c3f341f383e6) (w 0x1af447f471582c2 0x2cde0378c909493 0x324623d86bd0a49 0x35f610f87070771)) (q (w 0x22ea647cc8f0d65 0x232a45dc8550326 0x232a6d7c35906c2 0xb9a6d8c35506ba) (w 0x159406180090702 0x25d409d88cb0c6a 0x36bc1918a7b0892 0x107c25f81ad14d6))) (q (q (w 0x1bc35b87e08277 0x87401b81f694d7 0x1bc39040378442 0x1c8600b815883ef) (w 0x274a53dc2570545 0x140a6d9c8db0cba 0x18e0a4814500c6 0x1ef2643c40f190d)) (q (w 0x9f412f864b0e1e 0x1c3e24b871284bf 0xee419683711169 0x233443847138776) (w 0x213c0c988b49b6b 0x912427c221125a 0x16e46a44db78386 0x36ee13586349b73)))))))) (q (q (q (q (q (q (q (w 0x36f636885b103e1 0xb324a2c16f1289 0xf643e742cd830a 0x1b5c2574dbf8d6e) (w 0x135e26b872c8daf 0x56c6e0c11916e5 0x8ec11f81869b87 0xbfc0f78a9a9b8b)) (q (w 0x9ac52d8b9514ca 0x2aaa17fc93112de 0x136c26b447788ee 0xad415886ce89af) (w 0x371e08c82ec9557 0xbaa6e4c11d0011 0x1c2c12e4dcb823a 0x1c2e041815884bb))) (q (q (w 0x14a26e6ca3d0b41 0x45c3844dcf899a 0x374e03788f49ba3 0x29aa6eac5850d09) (w 0x14f26ebc5b91b9a 0x2a242144dd987da 0x16742574ddb8c72 0xf846e74ddd8d2e)) (q (w 0xb444924dcf8d6e 0x377e00f853485a3 0xbf26f0c5d10d11 0x123429c4de3899e) (w 0x111c0a74de594e6 0x14ec2478d2a829f 0x19443524de78a72 0x37ae12c81f69bd3)))) (q (q (q (w 0x2f126f6c2f70d8d 0x133c57e4bc58d76 0x62c14d4def80de 0x76c52942b5856a) (w 0x13ec3444a5380de 0x35226f8c53b0a7a 0x32c1384df38b7a 0x37de32b86a49beb)) (q (w 0x182430283510b01 0x14ea0fdc1fb03fe 0x14e20ffc17107fa 0x15c4644458192ce) (w 0x350e1fa8d429913 0x1a8a6fcc1db05ad 0x18a26fdc28f051a 0xd845f44dfd8a82))) (q (q (w 0x2d5a5f4c9a51b52 0x26946d48de906c2 0x164c1b086869bff 0x2da25d4cba90cba) (w 0x1e742e4426584ca 0x2da61b483c88f3b 0xab2700c65d1a25 0x2912701c287051a)) (q (w 0x1a2429c4a4586e2 0x5de0bb8de69c0b 0x31ee0ed8c7b1259 0x21da6f3c3f91289) (w 0x319c1764e078e6a 0x382e23588749c13 0xbba5c0c1eb1701 0x36ea3dfc2eb0f7e))))) (q (q (q (q (w 0xc941e44e0d880a 0x384619687269c1f 0x2a4a709c58f0d15 0xc9e193846907a2) (w 0x29543f783d50ff5 0xf8423588c48fdf 0x1a2a52ac5290a4e 0x11243334c439886)) (q (w 0x385e5db86869c2b 0x21ea70cc46d100d 0x149c29584cd07ae 0x110c1b0849c9c37) (w 0x201a70ec6870d0a 0x19443cf4a6194c2 0x194450881869c3f 0xc2418281869c43))) (q (q (w 0x261e0c989869c47 0x38960c9832d1215 0x23fa0a3c14705d1 0x16bc5b54e2787aa) (w 0x1d43f645af80a2 0x38a61108b6b90ca 0x382c4354e2b9312 0xf5460d8d329c5b)) (q (w 0x200426687f29837 0x12ac05a86c09c5f 0x1e403b83b3095e 0x38c6157868a8767) (w 0x352e0c98d4b0b55 0x2082719c24b03ed 0x21ba71ac87b021e 0x92c5094e3783b6)))) (q (q (q (w 0x38e62c2868a9427 0x366e0c38d7f1b35 0x1a2a71dc65b0d0d 0x343a71ec3230b16) (w 0x323a71fc5cf061e 0x1b8c08a4e4183a2 0xdc441541158002 0xb1432a86868dc7)) (q (w 0x35a60c98d689c87 0x220e44085b91105 0x391616385890d09 0x18c431980cb1275) (w 0x44408986ca9c8f 0x392e12087ec9c93 0xde2261c4050985 0xcac22b44098812))) (q (q (w 0x133c40f432b88aa 0x393e0c98d649c9b 0x18ca728c2f10d4d 0x2e643054e538526) (w 0x395e3e88a589cab 0x3966404847b110d 0xf5c3ff847b0fcd 0x396e29385291cb2)) (q (w 0x1c5440181630fd1 0x1fa605e80d68e2b 0x397640d847b1191 0x397e41084dd1111) (w 0x14ac29384cd1acd 0x396c2668e5c9acf 0x206c23688989cc3 0x359e7308d669cc7)))))) (q (q (q (q (q (w 0x14a472c83d511bd 0x204272cc51b0a4e 0x1d43f94e6188da 0x57c4104e6590f6) (w 0x133440d4e679012 0x1f647178163101a 0x39a628d81e50fde 0x39ae40a815f1059)) (q (w 0x1a5a736ce030fad 0x1a52441c8891106 0x222644c8897112a 0x5140a5844b01ad) (w 0x2acc2fc867081af 0x1e7a225c7df11c6 0x163c24e45f9888a 0x22566d489a5088a))) (q (q (w 0x9fa44bc5b10f89 0x152417f48998872 0xbac5998c3c85ff 0x2cce09184f31a8a) (w 0x386a61ec44515dd 0x359c71788a719ca 0xf5472f48a79cb6 0x23ba672c5270a56)) (q (w 0x1ffc48187fb1a06 0x1d941eb8cf09207 0x194465a89a499e3 0x25442258524996b) (w 0xf7c44c444b91e2 0x29a448787c107b6 0xf7e2b988f51492 0xf542958cc50ec9)))) (q (q (q (w 0x7422e894e9133 0x18f4266844a998b 0x206440a8817101a 0x246456c444b9036) (w 0x15cc5164817846a 0x2b2413a87d69033 0x1fec2dc8d3484eb 0x32b23fcc8010ff2)) (q (w 0x22f445c88b50c7a 0x8d460e47fb916e 0x22d62a089169037 0x23d43b28ce51965) (w 0x28b62dc8ab29233 0x205640a846d1125 0x23fa32fc65f1121 0x266a559c7ef1cd2))) (q (q (w 0x1924463499b822e 0x11b441146499002 0x1ec63f48039006 0x240d28c9c9047) (w 0x32ce31e890e995b 0x29a473587471ccd 0x221460f887a99cb 0x344422b89df065a)) (q (w 0x34461ce8d609a07 0x26ca6b0c1cd1aed 0x8546da4d679aa2 0xb6603782d89aef) (w 0xb5a16dc06f05b5 0x1bc49642d780de 0x16ae28c85aa925b 0x378a67bc51719ed))))) (q (q (q (q (w 0x5a46e84db58a1e 0x238606188e09ba3 0x11da56bc26315ad 0x1aec69a44778a26) (w 0x34d62878dce8a27 0x206263dc06f18f5 0x13d44ed48198d76 0x198e0c2866293b7)) (q (w 0x1b5a4e1c43b1385 0x9bc6d046d780de 0x261e18c89869b43 0x213a16ec06f05b9) (w 0x1afc60e484f80de 0x1c4e28a8712983b 0x1f6a0bdc17b03f5 0x144452a41fb80de))) (q (q (w 0x143e287874c8a23 0x2cca3a6c5191c49 0x1bc3ba47db8616 0x295635c8a688eeb) (w 0xcaa1d9c5170765 0x57402a432b8a2a 0x11de35e847680ab 0x350215ac3190569)) (q (w 0x1bc6fc45178a2e 0x276e32b89da9667 0x306a5d9c35d1765 0x14545984c1b8d7e) (w 0x1f3e35b87ce8a2b 0x352a3a6c3190e99 0x14646b14b318632 0x35061eb83b88a33)))) (q (q (q (w 0x34c26a5c04b192d 0x325c0044d31863e 0xf844814d639916 0x10f41908b909207) (w 0x225c8c9f70856 0x39400b8dcf9a96 0x206a6f1c12d02b2 0x43c4154df98ae6)) (q (w 0x38962dc88aa9c37 0x352a59dcb3b08a5 0x15c430c4e2f800e 0x397e6e880089cb7) (w 0x127a733c5410a29 0xe22580c53d1602 0x14e2734c94d0bd2 0x35120a7c4f7029e))) (q (q (w 0x24545c24e6b880a 0x123c53949158a76 0x2272738c5391cdf 0x115c60f8e73865a) (w 0x24d44998cf49ceb 0x16aa499c5b91b72 0x43c44e493587b2 0x340c44448299052)) (q (w 0x1d943b389831332 0x9a400448899cb2 0x133448188a099eb 0x29a432488ff0f82) (w 0x11ac42e464991ea 0x11c4408485b90b6 0xf7c45e4903911e 0x2b644ff8626917b))))))) (q (q (q (q (q (q (w 0x1f5c0dd827493ff 0xb6458d82fc8faf 0xc8a58dc90112ae 0x25d45774b6f96de) (w 0x2b2658f8ac89a07 0x2314449846b1159 0x2c7e26788a49127 0xa5a73bc0751259)) (q (w 0x28c43fc429789ba 0x263c60e47f98ae6 0x200646388011cba 0x263e0948dd11c11) (w 0x22518c9ad02b1 0x37e43f64c1d80f6 0x37e6419886d10e2 0x21dc4398297103d))) (q (q (w 0x37e46e8829790e2 0x56403d87ec9cbb 0x39740ad81631cf3 0x397600488070252) (w 0x29243248d630fdd 0x192628d81e5135a 0x29a448c8c991049 0x21ca64cc1291ba2)) (q (w 0x22659c8771966 0x79472e86491932 0x58c3f646498a36 0x28c42258c1d1933) (w 0x3974324815b1bc6 0x2922225c51b03ca 0x39422546498fde 0x246448e89ea8897)))) (q (q (q (w 0x29a4263851b1ba2 0x21b465988709233 0x79422589291967 0x346c400444b8a36) (w 0x8ac2f8822d1112 0xbbc17682ab05e2 0x21c094851b03ca 0x2006225800903d6)) (q (w 0x1e944cc87f90ff5 0x8ac3b58767045a 0xe1417882ab1472 0x325c66182ef0702) (w 0x2409681eb010e 0x2004225851b03ca 0x5a414b476790e2 0x26b428d81e502b2))) (q (q (w 0xaac4c7822a852f 0x1fe604181eb05de 0x112c3b38083052d 0x1d9e3fc8008852f) (w 0x28c214bc0e5052d 0x1fe6072815b1346 0x146c0f285f10c91 0x1d9c22587f9052e)) (q (w 0xa5e07289ad0896 0xa5c225c06f10ad 0xa5e28d81e51966 0x29945ca82271535) (w 0x9ac3688cdb1262 0x152c56b8a64844f 0x4a4324c26b1552 0x1c5a3fdc0090ecf))))) (q (q (q (q (w 0x3140608a5b112e 0xa5c11387fb000e 0x29241f087ec844f 0x22f23fdc8711232) (w 0xe042f947358e6a 0x112c3fd4801870a 0x1fee28d81e5044e 0x2406084250af9)) (q (w 0x186c43887350ff6 0x79414b82270896 0x1d9c50e42278a36 0x1ec0448ab28afb) (w 0x383a39ac51b03ca 0x149422b87678796 0x564412804f19ca 0x1d943a887350d8a))) (q (q (w 0x146c0f288f511e2 0x1fbc57584548e6b 0x13040448405098e 0x208c4008159098a) (w 0x146c0f287350256 0x1bc0ad86c310ce 0x89c14b857d10ae 0x21c63f87348ff7)) (q (w 0x215c03787fb0d86 0x89c0ad857d10ce 0x89e06e80ef052e 0x242878dd11c99) (w 0xa5e07780e510ce 0x21a437a8969192d 0x39414b88670012 0x21cc4368df901de)))) (q (q (q (w 0x30743f6457d935a 0x56c0b180e502b2 0x37440389ad0afa 0x219c07188068afb) (w 0x15f439ac46b08f6 0x376c34e84c08afb 0xbbc2a5805112de 0x4a43fdcaa905d6)) (q (w 0x9ac07780e50012 0x366a2bec2270afa 0x143a444c2ed0612 0x1bd44b9450f899e) (w 0x21b410a80e310ce 0x225e06e880681c7 0xaac0bc8dc50455 0xbbc0ac830b060a))) (q (q (w 0x7ac09480871aaa 0x1fe407186c30a36 0x215c113857d0e6a 0x1fea071c87100de) (w 0x79c6cd457d84d6 0x1c2be47f99112 0x1fee2db86a88afb 0x3702444ce4105d9)) (q (w 0x33d417548bd8616 0x1fb414b83de9233 0x20cc43685731036 0x2194263870c852f) (w 0xa5c434889914d2 0x20cc347886d0ae6 0x3bc0f280ef10ce 0xa5e07182270a36)))))) (q (q (q (q (q (w 0x130420284c715a1 0x37414b470d898a 0x206e608860a852f 0x23d43d088191cf1) (w 0x20660ad883310da 0x1c2444ccc99100d 0xa5a498c15b01ba 0xa5e36180e31032)) (q (w 0x17a41e48beb10dd 0xf7c71383cb10ca 0x1f7c53785731492 0x11c436868f0e6a) (w 0x201a023cb43009e 0x45c40f80dd02be 0xa5c5a180471033 0x11e438822701c6))) (q (q (w 0x3740f28e271aa1 0x11c071851b01de 0x89e20d863481c7 0x29a414bce4d10d1) (w 0x28c627984be931f 0x28e6004815b0e91 0x28e254dc30b1231 0x11e071804701ca)) (q (w 0x21bc4348d7310c9 0x206640c8b429473 0x11e43880e3008e 0x21d2071c57d0c91) (w 0x143c4394047808e 0xdc469b4ab390d2 0x178c4328ce107ae 0x37443f68867081e)))) (q (q (q (w 0x2acc40f85df10de 0x21cc434886708d6 0x1136226814c9567 0x11a568c32d1109) (w 0x38e07780e31566 0x1b0a559c40f1bf9 0x242c43740e381c6 0x22e2575c86d10e6)) (q (w 0x2b4660f845715a2 0xd2c54a833310d9 0x132c433845708aa 0x23c43a88a691492) (w 0xcc433846b1252 0x11c2f280e301de 0x9b449340e38d86 0x38e07188688d87))) (q (q (w 0x325a493c5df10dd 0x330c48c8051000e 0x2419689689233 0x130420287cd1676) (w 0x252440f84c71a8a 0x150448c82f1188a 0x1794433887310de 0x207c2638e6a9293)) (q (w 0x25a65578a69176a 0x15044b480ef1291 0x21cc436804710de 0x25a61c28c969293) (w 0x38c02385df1291 0x21dc39a88730c7a 0x25a600389689293 0x28f450a84eb122d))))) (q (q (q (q (w 0x2a43a7874b0056 0x5e422b83cb0486 0x219406e8ce10d62 0x352c1c0837d008a) (w 0x150428d8007192e 0x1f6c433887310da 0x33d45ba402b9bc6 0x1fe4077802a8d63)) (q (w 0xae2ef886f0d62 0x27c452388b510dd 0x1f7c54e85df098e 0x1ac6436887314d2) (w 0x11c07189490056 0xae02385e50e6a 0x114c1c2876110cd 0x2ed42a0855310de))) (q (q (w 0x131c25f84c1080a 0x1f0431e8a690ce2 0x23c43a888571ba6 0x21dc42b806f10da) (w 0x38c01588730e6a 0xa2e1458c4c8aa7 0x11c2a986b101c5 0x179439a802b1252)) (q (w 0x1924004402b808e 0x338464588648aa7 0x11ac478875108a6 0x2192324c92910ce) (w 0x179402346b199c2 0x109420f85530c92 0xac25f84c1080a 0x1b6c6dd464981c6)))) (q (q (q (w 0x9ac2a982eb084a 0x131c39a8a688ec3 0x112a45ac6490fb7 0x192445a80e30ec2) (w 0x36742be444b8056 0x9ac38b85df16ea 0x1d4422a88668c93 0x1924494841f11e2)) (q (w 0x219c23584bf080a 0xac22584bf083e 0x24a43ed804701c6 0xac22580470c92) (w 0xae02385e501c6 0x38e0158129121a 0x112e43b84dd103d 0x38c0238d6d131d))) (q (q (w 0x30439a802b12c2 0x25e401540c18056 0x30401581270182 0x215c65488728057) (w 0x322060c86f10da 0x24c400440c7818e 0xac40c802b01ca 0x21942a08d748057)) (q (w 0x21cc434886f0193 0x207c0b087ec81c7 0x1926015887482c3 0x632204c4130811) (w 0xc44352473584a6 0x1d8632884e70596 0x1f6e18e85cd1605 0x89a40cc1eb05dd)))))))))) (q (q (q (q (q (w 0x2c4c57742278cae 0x2b0a45ac48508fe 0x259c29a490d8ca6 0x9b42118638922f) (w 0x25261348b749263 0x325a4b0ca4d1609 0xd9a4c7c0070262 0xdf425d402d805a)) (q (w 0x2fae0ed82da9677 0x380a4f7c12b13dd 0x79c18987a3154e 0x9ac3e2871705d6) (w 0x1f1609685e70bde 0x2a0a51dc4211475 0xe044c74b3b9676 0x311619a89669823))) (q (q (w 0x34a2423c8470491 0x5ce0b98101134a 0x2a0a626cceb05dd 0x202264bc321083a) (w 0x17b42a54ca988e2 0x346e71a82da9967 0x14d25b8c12b16e1 0x32044654d458966)) (q (w 0x284436986329903 0x106c5784d518d0e 0x37a2586c485161a 0x18da6b1c6511926) (w 0x258a31bc43d0892 0xd542304d6d878a 0x366e07680089ae7 0x210a6cec01911e9)))) (q (q (q (w 0x1ad44634dbb94c2 0xe741c348c78d76 0x16e435b895e9b8b 0x21a4437886510ee) (w 0x257e00c8871103e 0x231635a86b71189 0x23da6e9c40514fd 0x21d4403886b08f6)) (q (w 0x14a26f1c0191b76 0x37e600c815b11b6 0x23ca55acab50a2d 0xbec36b48f38032) (w 0x37f61b88019021e 0x168c28b82d314b1 0x23d451e875d0fa2 0x1adc0378a6b11e2))) (q (q (w 0x35f2169c0190b72 0x1f9428b4a6b80ea 0x1f964f6895706e2 0x254a707c0ed1611) (w 0x346271acaad02d6 0x43c00c806f1c66 0x38ce2f288329a33 0x21bc40f8dfd03b6)) (q (w 0x21dc43284c710d2 0x140a720c5df1c6a 0x12aa726c31d063e 0x76c59985a5162a) (w 0x27b44ab890106e2 0x33c429449018032 0x2c5600c83d700ea 0x3bc6848dd318d5))))) (q (q (q (q (w 0x236c073806f098e 0x3904434886f059e 0x32444954cf190ca 0x177c6784c918032) (w 0x640c9870499e3 0x374e2c68bbe8e0b 0x2a743ab851710dd 0xb4a720c01900de)) (q (w 0x21c443782d386e2 0x131c67888651cbb 0x2cb600c8b2c9cd7 0x21a2720ce4110c9) (w 0xc9467b4e799cd6 0x10143e88461137a 0x39ee1ea8b2d14b2 0x21c268cc2fb1a31))) (q (q (w 0x346440f4e7d99e2 0x33c446284c71cff 0x334e669818e9d03 0x2ab41a485430d92) (w 0x191c2f3884310da 0x131c34b86950b86 0x2a744cc85970c36 0x6403787df14de)) (q (w 0x170e06f8dba8a87 0x1ce43648cd30d9d 0x170c3e18673086e 0x179c4368573079e) (w 0xbe44218aad0692 0x165c30d854305ea 0x1f043d08e7910ca 0x23143ef8a6f11ea)))) (q (q (q (w 0x3a0473e806f19e2 0x14f21e7c0ef0032 0x21d22a1c16b07f2 0xf5464843cf879e) (w 0x2544438886510d6 0x231400c806f11e2 0x33c426383cf10ea 0x353434143cf90d2)) (q (w 0x39aa2e1c4f709f6 0x2fcc6f846478bce 0x12b2561cac302d6 0x3bc202884305a2) (w 0xd5434a82af08c2 0x2b0c29e863b1b22 0x2a744cc875702d6 0x207c556801900de))) (q (q (w 0x922168c4c71a32 0x2a744cc86950c76 0x35a5f9c01900de 0x37e4124865501be) (w 0x2194438886b07aa 0x41c1d58bf305e2 0x101421e84ad0a06 0x1d5c26380e71582)) (w 0x1bc4788951153a 0x191c1688e4d0a0e 0xb4600c8cf1079e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(9,70427603630808318149271692),(12,95),(15,123709286916303),(16,6789194545579405680649),(19,62870636635070971071570062),(21,614087779472288341232139903070),(22,4706053881015717925517962442309766),(27,50179614501320403205255507223513284614),(35,614090803521052000414520320094),(42,5760432126539666074735619711574022),(43,13651113095330943262770),(49,41875225666782005104206695762565955729),(51,918845935957803149),(52,2596428235151315378489095767769102),(55,516155),(64,6494042137350181625991),(71,113811198836890),(92,15975249690491451768851),(93,66498742218954119836795020),(96,109416715953224384858914863),(99,133605830647955),(100,109415387251655096578826282),(103,1139547610090455154),(107,465519862336850895076083253388),(113,109416715953217789131284522),(138,2139948428184489377798),(156,1099011914909573335),(157,1094502817254269082),(163,8633923006042299809964),(167,8301994203254759858316),(176,85771571437601),(185,5050921698178590426483416756396185),(187,123709823328401),(189,911232676960712175905661231149),(191,222104838832168),(198,31131758528153741401669642),(199,13208413748962376736809),(203,30829600828698431366184966),(205,788223404620783751),(211,8560329705973257543854),(213,55012618834602977764950150),(214,120410617782426),(217,891425031574052344718489616454),(220,7627077366491404415415201427030088),(222,833262149740863630),(223,2596457946921700691196017059119164),(239,13355924648406880313355),(242,1117015867252736089),(249,321265438430319699119964784956359499186314),(251,4722789854223926706202),(253,4722789854223926640666),(255,132506252443793),(256,128452353101016640017219596),(274,134704738697416),(275,1139544310817661106),(291,131953275027600),(292,9187577558973267247304),(294,11585118260682304167978),(296,7896134288640320413774),(302,17531416866987304787705874),(303,36272091640008663909163026),(304,34456525915544702910005266),(306,1139544311555612853),(314,599232499111769452597506064552),(319,62476312257366017395436919340032163912),(321,1103483076057931942),(325,139102986346675),(328,123708816728209),(331,119857237205085),(340,8302021236950171861131),(346,11437526291494759424041),(349,299606879753503323454850826265),(351,12416393279),(357,139104597278893),(358,136351858401432),(360,343045005639630267544795933876447838167099),(361,37783101309053563839307835),(362,7505387856700126030729720984199195),(363,1414163272303001642),(364,1414163272303001626),(365,1414163272302936090),(366,4722789853673566847002),(369,1253430),(371,8597218685024632193230),(382,104575551798932480008347677),(383,76171477315286115515064503),(390,1139544860908757149),(394,1085491218744606873),(395,85768416796697),(397,220457719136328),(403,4722803379867558158368),(405,846782120068758970748452814854),(414,1040450275608510671),(427,1035947225669755014),(429,134704738697353),(437,225331384385924658206408327174),(444,3099395317538511470598),(445,8929282601297611768013),(457,12322848430735546228806),(473,963221926042033300959301853199),(480,1914089222441615402),(482,123709622509772),(495,174245177351909006016041866308099236151328),(498,116562259992721),(516,34759827421229969580310534),(520,27506272503543844001349638),(523,34457559077345613054541842),(546,133605831155925),(549,138548934877277),(550,74054823978158554413744268),(571,12987052816778052313120),(586,123709622419609),(589,1117015867454570701),(609,990912328102002771),(619,1824026575072108616),(624,37480131907821365445066780),(630,986399382491603098),(643,1135030266232520860),(644,106389641527148872540094481),(647,316947410253449497213042688029),(648,7140022271285145518106149774426129),(649,13577348635934797389872),(650,4243192539750364536882),(651,12765628834750780792858),(652,1540287703315832911),(662,1616826354845016102),(663,1139543211977154769),(673,1013428676904329361),(681,5111781311830436381587432015020166),(694,7674777890850002321486),(700,36272091640008665385730100),(702,626471110608410154864590667915),(704,1139534415280013472),(705,2434173912501107104681488659439663),(717,123709823778973),(724,9335174031210683580598),(725,12322888959833724805134),(727,130305953980587),(737,75264635322573860200186013),(746,1085495067303846033),(750,1135039063399309484),(764,9003105606939157668054),(782,136904768684149),(795,1094498969097773234),(804,74961887142613322904117342),(815,8634085150470546735193),(816,833265998702715032),(817,9335169527061702738093),(819,9298262511619103187123),(836,136904298930380),(840,1116992769656299574),(854,15436898479),(856,126458200178759),(857,237503102304318),(864,213856219643910),(865,133605830877331),(866,87971467477131),(867,213308745809960),(868,213310893555784),(869,222652312666118),(870,224851335921670),(871,224853617901608),(872,1859759),(873,833265998635532440),(874,1135043461982617789),(875,232760536037143348928926007322),(876,3547451),(877,136355885326525),(878,3547409),(879,218256548134952),(880,3547417),(881,8633778838071021232156),(882,3547421),(885,3318049),(886,220455571390504),(887,216059672625224),(888,3187043),(889,3252579),(890,279805582297415733729370300448),(891,9335174031210079281335),(893,17531121683048928624328710),(894,218258695880776),(895,132506252378321),(898,38689426536200734379425806),(899,2744623),(900,87971266175115),(901,96218006110353),(902,4442347877523953975022446956961824),(903,1121520014622720153),(904,3285347),(905,827014676888993628745944915982),(906,702645114417979425),(907,1094477526070542490),(910,3547447),(911,123709823721632),(912,10738679943),(915,13208332681418425950255),(917,136355885244595),(918,222656742391880),(919,139104060383445),(920,94905289007684416478355482),(921,34155733486843123370377230),(922,2332732137901572505995236178280458),(923,1013428677374484683),(924,224306009833544),(925,3023183),(928,3481935),(929,3514703),(931,4169401060405654708286),(932,96218006110347),(934,316947410622438421332469669935),(936,3514711),(938,103915929821352),(939,3416411),(942,3514715),(944,626472924476804479913089728668),(945,100949254004974105169363023),(947,932356183070220359),(948,1058448728716075162),(950,3023201),(951,986403780672577675),(953,2842959),(954,63145348290971402350547985950191345693),(955,102266997989522),(958,316941969755170293510409076768),(959,35063091988392191936053318),(960,1508763056686776390),(961,1121530462131003561),(965,36271648864101102147436584),(966,123705394077835),(967,32644945066125572801159182),(969,2974043),(974,37480832969660159670714408),(975,9003105606939157643476),(977,1103503417425625244),(978,3481969),(979,963870386017157263),(980,21269940112270350630573205797030461514),(981,73450324125320197769986182),(982,136903694131305),(983,2353044269853599608671035514503206),(984,287236849716500806075570077743),(991,9298001285247925452954),(993,316949224232528776009641082936),(994,623995230566764425252057833628),(998,1053958323832209555),(999,37783101309054662612598832),(1001,316950433158366405037593706556),(1002,1085466478122467473),(1003,599232499111769452597506089134),(1004,38689205319407381657550910),(1005,1139544861915750605),(1006,1080981022584717456),(1007,230906032537662),(1008,233105055793214),(1009,316947410474810426097557692478),(1010,1022571117394871315027036971067),(1012,954862089062776981),(1015,1080977169931051089),(1020,9334894775043940892811),(1021,1139544860908814445),(1022,8929151952371149840465),(1024,8855473103705027756171),(1025,7895909108658951888924),(1026,9150548930945954291766),(1029,626471413208890032881357258924),(1034,8855401009271242760281),(1035,316946806048807612779791245329),(1036,842270998598467723),(1037,2596428235151942711924782415609888),(1041,120407261847691),(1042,1135026963334570077),(1044,8486484144393913065499),(1048,1134992874514653275),(1059,623997044361407791259945992392),(1063,747786514375139103323181146126),(1069,8265105217604838694970),(1089,7707939643711617773674649356976188),(1092,3813556041609573616943441440530470),(1097,9150666047630171045977),(1098,5132066197314019215469570044534936),(1099,1499160),(1100,83572548182049),(1107,479159448337125967234458777065634606596128),(1111,103372086810108647520862296),(1114,76171292771278686323941591),(1117,9150620988537844391975),(1118,139100771582109),(1122,136355549028477),(1123,138554572284025),(1125,1094495120471548102),(1126,95667176218673),(1127,12322934001327489499206),(1128,14832836817),(1129,1612398074985767010),(1130,118761685925959),(1131,120406858768467),(1132,3383655),(1133,16913268865),(1134,9150621011629736509529),(1135,9150666047626010296409),(1136,12617998483),(1137,3449209),(1138,14429536390),(1139,1761418),(1140,128658296430691),(1141,13577312604388730871887),(1142,2454451367624149564049094705676313),(1143,13872496542763753201752),(1144,235304079048766),(1145,23287824446),(1146,227057741840446),(1147,38690090808160015501213752),(1148,316949223900415307494430392345),(1149,8966176068551625236614),(1150,114852675792881974466011165),(1151,38689205319405182097276960),(1152,8377236837509392865375709563412527),(1153,8486466127797655748697),(1154,3099395317540793450536),(1155,38690090862203211029659704),(1156,3481959),(1157,316947410622438425180156444710),(1158,616567590663134072626495529160),(1159,36574286196931022201487422),(1160,9150593986187910349000),(1161,1094495670428688586),(1162,599230989209031176004224843936),(1163,1139534415280079048),(1164,599229175598801197092744413318),(1165,316949224232528776009104212016),(1166,120960977592459),(1167,91277699689437103546294314),(1168,102814672461867),(1169,1094478076094898346),(1170,4722789855323237048370),(1171,1974378),(1172,12483674175),(1173,1761304),(1174,11142315338119512449038),(1175,1094477525801844870),(1176,1094498968694874259),(1177,4237642543515028428393852329292736487647207468),(1178,100949475365900790123339790),(1179,123709823844505),(1180,102261762416683),(1181,837771247731761298),(1182,139104596893867),(1183,121504357154906),(1184,1013430323420307610),(1185,1139547611231568050),(1186,123709018415257),(1187,103914385932346),(1188,626468388938756412872705859722),(1189,1121530463808848073),(1190,1090000867967975594),(1191,977398780709625990),(1192,3514721),(1193,1085491219751575712),(1194,3449143),(1195,3383643),(1196,264948488215860274008162517009),(1197,3416379),(1198,102814874558598),(1199,76171182126839191989092411),(1200,5132048865247069985325532231336082),(1201,1139534415280070816),(1202,1139534414675706009),(1203,139103322218696),(1204,73148683042805687247913099),(1205,3481903),(1206,113809252540550),(1207,1099011914909311159),(1208,1695790),(1209,639022),(1210,133605831188693),(1211,123709286916174),(1212,120406926311558),(1213,14698111110),(1214,9298280542513307254996),(1215,3383607),(1216,3449175),(1217,3383639),(1218,3088727),(1219,38689426680315922522431502),(1220,3547439),(1221,12654745684133082873870),(1222,2810191),(1223,8929210537655118815371),(1224,279805581965369832403850616849),(1225,139103053766856),(1226,9150593984536427307062),(1227,2892119),(1228,3416445),(1229,113810192179339),(1230,113812004143243),(1231,102814740267142),(1232,87971266125870),(1233,11745247375),(1234,1139547611231617208),(1235,10268786822),(1236,1053937981860438159),(1237,842269349062525062),(1238,12550627462),(1239,264948488215860274008162443278),(1240,9799065678),(1241,12215238719),(1242,134154915610744),(1243,2535581007247682056356711945732113),(1244,1139547611231699122),(1245,106390194929469984248299552),(1246,3383631),(1247,2892111),(1248,1139543211977187537),(1249,8855450582408893153424),(1250,16644055165),(1251,76473745672688418151997656),(1252,9335174030110500782264),(1253,1139547611231748312),(1254,16644055153),(1255,8301989706252201984112),(1256,136355549806721),(1257,16644833409),(1258,2941271),(1259,1544791853705510950),(1260,18740416487087378616598542),(1261,76473524289237686672859340),(1262,990912328639307915),(1263,8929260079443331440723),(1264,133047014580307),(1265,133055537406035),(1266,13208413754460270542886),(1267,7896134253454807318542),(1268,8634085096041432768608),(1269,1135030266030686301),(1270,3383659),(1271,120960977576075),(1272,3449203),(1273,1058448728715903115),(1274,1094498968963555482),(1275,8634062630277010899082),(1276,13892731023),(1277,8486484158686758821927),(1278,3121515),(1279,21270000976833042587563773281714962449),(1280,5050894460773731803735195015110694),(1281,1139544861244612796),(1282,73146948904731627220058258),(1283,990912328303599755),(1284,8633918497494601515146),(1285,1121530462063894697),(1286,1918659564040838266886),(1287,32340684347767820887670790),(1288,136905573990569),(1289,102814672461875),(1290,3416435),(1291,8154384215269987958920),(1292,91277847263391892178780174),(1293,118209782104202),(1294,1499274),(1295,37783101309053563100954672),(1296,13651153631026661179442),(1297,93698170950976262201860146),(1298,2580783),(1299,9298167940976341516444),(1300,120960977617083),(1301,11437445230550160171055),(1302,316950433269073898224575283262),(1303,113643749955255696299327544),(1304,1139531116342124698),(1305,1139531116342493384),(1306,123709890977992),(1307,1117027414004408500),(1308,104580717454789894455574554),(1309,990912328974688403),(1310,3481963),(1311,11621966739224950030378),(1312,139104060407989),(1313,9335169527061367455956),(1314,109411771653779054783848495),(1315,3416427),(1316,36573585135079581041541152),(1317,139104060145781),(1318,1103514963975757970),(1319,1253514),(1320,35063092006408789468790858),(1321,38689574254271261716135983),(1322,37782510954696409776373792),(1323,1085491220020134095),(1324,14020088508102268911676),(1325,1094498968359362743),(1326,120410684481670),(1327,120960977551494),(1328,136349642858551),(1329,136905573990505),(1330,9298276039463032750258),(1331,113643749955257344492765209),(1332,38689205319407381657403424),(1333,1906744597028558015456429025345553),(1334,13577366650333239574576),(1335,3449191),(1336,38689094629935189986885658),(1337,1085491220020101280),(1338,85770296074299),(1339,94018982756491),(1340,6288294749438710144521720117452838),(1341,11437260581316103290899),(1342,13208386729563971436582),(1343,38689574245281106435366974),(1344,4612122917624525439038),(1345,8634067138824709456076),(1346,130304812941480),(1347,1139547611298758872),(1348,133605831123122),(1349,8855450584058294812829),(1350,1135037413930541228),(1351,120409141239986),(1352,13356005721448725102666),(1353,38689205292383034577305632),(1354,27506272503542194532073478),(1355,264948790558054204299589271594),(1356,32342381650910976496230442),(1357,76471457997153916479946886),(1358,228707009282110),(1359,287236849347507371761057022026),(1360,13577312604388663763017),(1361,120407261945998),(1362,6604510890821530615863),(1363,1099011915244781735),(1364,8966176068551893532811),(1365,1842038771873669164),(1366,123709890822301),(1367,316950432568012044583183843357),(1368,209465555796030),(1369,111829881547431942942285874),(1370,104577986836704754439675919),(1371,1058459725509836934),(1372,111611168899211),(1373,38690090763106424826773529),(1374,118761685926023),(1375,9335151511563212128465),(1376,8486475169637500305608),(1377,616567892894588976283856330909),(1378,1121520017039089872),(1379,623996742240588306150480822446),(1380,8486331036855090684078),(1381,130307229155533),(1382,75264487744112722557165768),(1383,13208413754460270772294),(1384,846824135369716860208856891479),(1385,1121529913046130869),(1386,13577853047339735679056),(1387,8966135536155247419546),(1388,111225898279992691517685777),(1389,1121530463808970968),(1390,9187564034979104710865),(1391,1139547611231781084),(1392,12765845008632473411658),(1393,1121523863249158325),(1394,1080992019110232231),(1395,123709823844509),(1396,12282118282),(1397,599233709660650295198338236454),(1398,896342341883292443312474710090),(1399,9298276039463033012434),(1400,75264118786712700272099528),(1401,1089998668676251814),(1402,1121530461929537689),(1403,1139544312226996437),(1404,69521536631065378811396296),(1405,1139544312227045589),(1406,38689205319407381120532512),(1407,12765845008632473411666),(1408,74961702814824861019668632),(1409,1139544861982859464),(1410,9335151511563212128460),(1411,826992609676301591710932746303),(1412,12013617286),(1413,103366643826845),(1414,616567590700005037278085365960),(1415,26297235985448724523532298),(1416,37783101309060161110409278),(1417,14631510227),(1418,316941969902739739749866799121),(1419,1499222),(1420,134156727500883),(1421,68626344792006845190309010120823250970),(1422,316941063208429071974319644701),(1423,9150566911255912357917),(1424,120960976576539),(1425,9187573047126564462797),(1426,9187573055923462873301),(1427,1508769654561849426),(1428,100949106390483070995275783),(1429,264950301641537240492568870991),(1430,2596457948433337581060219975884860),(1431,2170475350252355925755882562535503),(1432,2089320948200596116642836349575182),(1433,11585037196439035723823),(1434,27506272508047443628711954),(1435,11437499272096421175334),(1436,198463056855046),(1437,8634067138824709456011),(1438,8892303539259110441160),(1439,284758853980834210783664201807),(1440,120960977551547),(1441,10403004550),(1442,120410617757883),(1443,111225787599529900205940815),(1444,41377110008942423982986738212496064716),(1445,103916265373864),(1446,76473745650166570851860680),(1447,9335174027361318961352),(1448,136903694680181),(1449,103366642786331),(1450,3039579),(1451,139103053611165),(1452,132503232192657),(1453,9335169527061367455961),(1454,15385161086953331720284),(1455,114852565094406983399596124),(1456,856719797112265680849350508615),(1457,68625776815219043325679982822327705674),(1458,8929206035155875692742),(1459,1139544311555875029),(1460,936862535235256395),(1461,113259361722383),(1462,14161100934),(1463,8523368657785053659340),(1464,129207382007947),(1465,103366643679386),(1466,76473192009122789901680778),(1467,76473524203656097062863002),(1468,1089975025887764626),(1469,73146911988722182323912850),(1470,8929066404872709161106),(1471,1396214294936748087),(1472,846779546028187787),(1473,1058449279075721355),(1474,8929215044004330766538),(1475,103367400792108542938767439),(1476,73148646126798443791212718),(1477,1085491220020125856),(1478,1089990971021205705),(1479,8929264583050610270409),(1480,599233709255209296722970951818),(1481,599233709292125307270466224332),(1482,1094477526137757862),(1483,1139514622124392616),(1484,297137346941367964621597106216),(1485,1139544862318362829),(1486,136905572950073),(1487,136903762043084),(1488,12987070831177098764368),(1489,136903761952921),(1490,9298280542513307295960),(1491,9298280542513911234761),(1492,626472924366146514227314466984),(1493,616564265785070719723181252782),(1494,1139539913106481325),(1495,1139547609687875765),(1496,8929070911221921120426),(1497,1135044011537080521),(1498,38689906390261073732845630),(1499,134706416558269),(1500,1139540462862180509),(1501,1139539913106366621),(1502,1121498024323219628),(1503,1121523865061089449),(1504,1121523315305275561),(1505,1121523865061040297),(1506,13872496542763753201720),(1507,123709823844433),(1508,230284353173706338266110836742),(1509,9335174031210750632136),(1510,8892393620597372199057),(1511,102816753819818),(1512,130306826453197),(1513,9335174031209609765079),(1514,2974049),(1515,5132066197314388150353245138157755),(1516,986403230916870298),(1517,1094478076094898330),(1518,1121529911972421813),(1519,1013431426757615773),(1520,76473745663681218024734920),(1521,76473745663681217957617864),(1522,73450729886136926427553966),(1523,113809990828177),(1524,76473745663680668939780273),(1525,11585037196439035699226),(1526,9335174029561080512725),(1527,9187564044322335940742),(1528,1540284404713799705),(1530,76473745636648624875774153),(1531,15089954596491553226758),(1532,9187568539678377894089),(1533,14161666191),(1534,8265136760399987286172),(1535,7785089002391273553982),(1536,63140926257734053179022696360545189960),(1537,1121529913046376658),(1538,73753441168080973772538068),(1539,1094503367748329685),(1540,851282596369686674),(1541,1008891537675518010),(1542,1121530463137759433),(1543,1094478076094660755),(1544,8929210537655454359691),(1545,1089990971155439762),(1546,1121514518809747640),(1547,9335169527061703000269),(1548,626472622208523650349258932396),(1549,34155991763780352463994912),(1550,80274080784518),(1551,1540294300586934359),(1552,12618090910408166268998),(1553,111225898316026437949849648),(1554,8965964399367460831366),(1555,3394610784962907553862),(1556,9187568543526937108682),(1557,9335174027911947329752),(1558,1139547609419415733),(1559,14698340507),(1560,9335174031760506552529),(1561,1139547610023592096),(1562,2974031),(1563,968375636791197848),(1564,1950092727270432806),(1565,70730278001255868624650444),(1566,9298276039463033053394),(1567,1121520016837714127),(1568,1135041812513890484),(1569,9298280542513306992820),(1570,9335065932723656450247),(1571,102816485294234),(1572,1139531114798727325),(1573,981904030141407378),(1574,968376736168665242),(1575,123707608768654),(1576,34155733468823776722681870),(1577,139102986313901),(1578,1121529913046163637),(1579,13355929156954645700650),(1580,103366643761299),(1581,10268852362),(1582,1103514961828012178),(1583,972895730300936330),(1584,15975159617400802197518),(1585,8265082710607321956496),(1586,1135011021960085660),(1587,1135011021960126620),(1588,842273747042099354),(1589,8966135548799832473746),(1590,75263897245622235187871888),(1591,114852675792886373519163437),(1592,788223404419432497),(1593,1094498968963571890),(1594,1094498968963571893),(1595,73450582456316567458594962),(1596,8929066404873044705419),(1597,32340979549718945017839630),(1598,1612398074918617126),(1599,120407261823115),(1600,73450766923757856256327884),(1601,7261360160767892004330337663598602),(1602,76473561110659443088392348),(1603,111829918476942290041921591),(1604,136905573081177),(1605,986402131471908998),(1606,1878064824006098994),(1607,38689094494803559316799526),(1609,9187577545776375971992),(1610,139102919409821),(1611,8966171583096624423118),(1612,79171347030041),(1613,117659959230603),(1614,101167352037514),(1615,1089992620221554834),(1616,38884361254312894697278548737881653409),(1617,8486511180284925698087),(1618,8302012228651271651488),(1619,1139531665762648237),(1620,7600743172038122463310),(1621,1049465171377447046),(1622,1040432681274458250),(1623,136903762042976),(1624,8117553791813956362419),(1625,15705333967),(1626,9335174031210079535288),(1627,871548477895258300936769241117),(1628,1121530463204548777),(1629,13577366650333306880080),(1630,968375636925513896),(1631,6774919088359350094984720541106190),(1632,13577731441903123890273),(1633,120409141239978),(1634,14564311239),(1635,120409074057386),(1636,12802463769505168965646),(1637,103366643761291),(1638,133055739748507),(1639,2535581007247460636867287574519822),(1640,9335169527061367193780),(1642,842272098110234792),(1643,9298276030114432434290),(1644,123153423212631),(1645,134156727500975),(1646,117655462436947),(1647,100065357193279),(1648,126458199138375),(1649,103365502779450),(1650,39881018436209064592208930336062242878),(1651,8265069165717538734161),(1652,124258908258418),(1653,118210050777259),(1654,76473487157030168680571050),(1655,995415378779332754),(1656,5111768931825248716213776148971579),(1657,9335151508261589835914),(1658,842273747645841542),(1659,12322906976431257542726),(1660,14429937819),(1661,102816552321087),(1662,80274080784522),(1663,9799082127),(1664,14429921343),(1665,9298276039463033086162),(1666,8966104026349072146571),(1667,16175153379),(1668,1974499),(1669,73146911988722732079726738),(1670,76170628652458287555674268),(1671,1139547611231781052),(1672,128657693171867),(1673,9335151511563211866284),(1674,1139513522210095274),(1675,842261101047562374),(1676,73446966471072129072193565),(1677,777492238729148972721857060906),(1678,1433706),(1679,9298172442926029996188),(1680,134154512908402),(1681,1433702),(1682,8634062628074497925258),(1683,128657558978707),(1684,1135028616763613340),(1685,123709286916241),(1686,1139540462124204220),(1687,9187577558973266985127),(1688,1008923428546789520),(1689,12987016787981905813536),(1690,106390084321065885076029457),(1691,26599578134329822517215302),(1692,9187564045973885362352),(1693,74962293209714411527602344),(1694,1139547610761617589),(1695,1085491220020134100),(1696,100948885029553636389298190),(1697,132505379938449),(1698,8302021240249109840075),(1699,4908912642396202648349303235002568),(1700,13355929156955920621615),(1701,599229175598796675348692066443),(1702,1121524415823773900),(1703,9335151509361906786461),(1704,75264635376617605148623000),(1705,1117015863091470423),(1706,846779546028163206),(1707,9298167934925336166493),(1708,1013428127618662560),(1709,123709823778961),(1710,1080994218401956011),(1711,100949106403997718168330257),(1712,128103306305670),(1713,76473745663669672883962008),(1714,13208386729564038815782),(1715,12214452287),(1716,108202698242195238399959087),(1717,981899631557959818),(1718,9335065929424584671392),(1719,103371422700298190545748056),(1720,309519165923789313519502458912),(1721,972895731106586825),(1722,13355924648408021327914),(1723,131951059410991),(1724,911162559004888579685101207569),(1725,1040455769877454919),(1726,1906744597028558015456429025345550),(1727,842273747646120104),(1728,1135041812513841332),(1729,15705333935),(1730,1058466323049701515),(1731,6899906535768945041562),(1732,1094477526137757831),(1733,111225787599529898527817745),(1734,12618117945200271351833),(1735,8154424767462272884882),(1736,136903225057464),(1737,102816283967635),(1738,1878064824006230066),(1739,2332742055024220950795652145274959),(1740,136901614297260),(1741,14429601930),(1742,27717009470),(1743,75264635254996223537774744),(1744,9003105611335123452051),(1745,846779546028318867),(1746,8486430115490425069607),(1747,287236849716500806075570118703),(1748,1139547611231748280),(1749,8265123242997524987979),(1750,102266795712559),(1751,1094502817254269129),(1752,1094495120404390089),(1753,134705208270977),(1754,12765583798204147130397),(1755,1080965627274182828),(1756,109412398870107956040917039),(1757,136351656902713),(1758,124806113878154),(1759,309519165923775795572653817873),(1760,103366643679389),(1761,103366643654689),(1762,1053963823470985419),(1763,103366643761309),(1764,842259452384067718),(1765,846779546229514387),(1766,1914089222441812010),(1767,599229175598796675348692066438),(1768,10537279627),(1769,1121528812863414441),(1770,1121530463808970936),(1771,37783101309056862575353898),(1772,1013428677307007121),(1773,8966135553199758000274),(1774,517286689427102108695301729244003095109658),(1775,1013430876934668495),(1776,9335174030111306162393),(1777,74961665777190734366834750),(1778,1121528813467697312),(1779,123708548259985),(1780,1139547611231649980),(1781,38689869402176441069002778),(1782,14314948153214964662301),(1783,316941969976580762539573641245),(1784,1121520016233332893),(1785,109411956121223638827786285),(1786,950361788171845811),(1787,1139544311153205436),(1789,139104060121269),(1790,309517351981630540618521722909),(1791,9335174031207529119901),(1792,76473745650166568704188588),(1793,103916131229862),(1794,1121520017038999712),(1795,9298140851200600817696),(1796,76169226524246856866955418),(1797,136345952133207),(1798,1099011912292032595),(1799,14429872266),(1800,108202661326189092844003375),(1801,1121515067961442473),(1802,9298262516566905512115),(1803,9187568541327712297144),(1804,83569393999959),(1805,8633778846318163615771),(1806,75264635291046463315312792),(1807,76473745663672971553325268),(1808,9335174031209408135340),(1809,139100906021032),(1810,8634085101539662078048),(1811,316946805790553200696800821280),(1812,91281500088015305449005094),(1813,130873820680394410920632358),(1814,136354474958935),(1815,73148092724462484783751307),(1816,136904768684089),(1817,1974318),(1818,1085491220087242909),(1819,128646820257835),(1820,1121528813870317752),(1821,1139547609419653304),(1822,9187564034979037544632),(1823,9335174031210683146397),(1824,70729761082525511001268250),(1825,1121529912375025817),(1826,1121530463137374361),(1827,9003105606937009922230),(1828,1824007880823758854),(1829,132503030833168),(1830,1135030266232520905),(1831,108203104088588605979025455),(1832,139104060407869),(1833,1094498966950027442),(1834,4103511361042210243021773371984268521439100968),(1835,15200680128819680215100),(1836,58491062446391488167112047417361137696),(1837,1085497266528452713),(1838,72544182816104783616270395),(1839,86321461862534),(1840,8486186877131357364311),(1841,9298122867041077305433),(1842,8043708236831480209423),(1843,34760565381073157921366066),(1844,73148720008353628869181578),(1846,8929075414271926919334),(1847,8892344074405005230233),(1848,1085491220019675289),(1849,8486484108109022879815),(1850,846820508149126330986011484239),(1851,91277847339953085911261201),(1853,294039690618535500479777554214561241489468),(1855,73447999502269197698424891)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1c0db83530f15 0x1d943d08a6d0a4a 0x21ac2dc87e507aa 0xbe4432887110de) (w 0x21c21e7c01905ea 0x33c416886478d6e 0x1a0c2b2863085a3 0x11243c5c4610acb)) (q (w 0xb4443447e5887a 0x1a2c2f781a685a3 0x2d8e00c8b62834f 0x2322168c2d110ed) (w 0x271473f48c7918e 0xb442638869090a 0x2442464c2d117be 0x23247268bf38886))) (q (q (w 0x38944564c9185a2 0x240472b887099a7 0x20ca1e7c3cf10de 0x21a41e78cf18bde) (w 0x324433585e110ca 0x236c26385510bce 0x2ffc31843cf9192 0x24043e886950c76)) (q (w 0x1fa25ffc37100de 0x1fb403186390512 0x56c0b18107080a 0x1bc52a8e4114fe) (w 0x21bc40388db10d6 0x21bc5ff82f10032 0x236c2f2883310d6 0x141c72e854b10ca)))) (q (q (q (w 0x122c1e788650886 0xb4423188c91922 0x21c2031c869098e 0x131c2ef82898e8e) (w 0x2194435846300de 0x18e16888c900c6 0x2282168c5b91489 0x261a1e7c87b07aa)) (q (w 0xdc454847e980ea 0x18e03188769193 0x1bc53f82fd1055 0x3bc635482b8032) (w 0x1d5c4154a5581ce 0x20ae00c806f153a 0x29545ffc40510d2 0x2ffc5b74c918a96))) (q (q (w 0x131c16788651922 0x18c27e84f509f2 0x28e051836697ff 0xef42d285590445) (w 0x1d0451e81db06e2 0x1d7c3ad886f1312 0x207c3f682fd00ea 0x64419806f10da)) (q (w 0x32442028a549923 0x254c2f081710a96 0x13f44b384c70bca 0x27344384df9859e) (w 0x21944348df9139b 0x210a5ffc06317fe 0x37e600c8dbb124a 0x21a4712ca7f10dd))))) (q (q (q (q (w 0x395e4e984c71c83 0x219272ec4c71c49 0x39ae2028e579cae 0x1bc2f0854b14aa) (w 0x209a73ccbff059e 0x43c192882d119e 0x1d0c202851708c2 0x2a74478882b0eae)) (q (w 0x21bc00c837100de 0x20ae4e9886510d2 0x21f443d8db51041 0x2ffc263882a905b) (w 0x274c72e482b9cf2 0x140427f8b6f080a 0x2ffc434806f10ca 0x395a415c0631056))) (q (q (w 0x29542028bff00de 0x20ae167882b0a96 0x295663580c30c71 0x64c20288d513c9) (w 0x207c438884305fa 0x1d5c00c886d10ea 0x1bc3ef8a6f153a 0x20cc2ef80ef0032)) (q (w 0x20ac2f384c70bd6 0x395e2ef89cc97ff 0x21aa5ffc82b17fe 0x21a45ff806309fa) (w 0x2ff618e8bfc97ff 0x378a72ec47b1255 0x21d4438857301be 0x395c077851b10da)))) (q (q (q (w 0x20ac5ff85df0bce 0xa9c6a8482b80de 0x152c61981730c66 0x26944b3858706be) (w 0x32f25ffc6510d06 0x24ec1138c85051a 0x194450889a501de 0x20ac5ff82cf01ce)) (q (w 0x108c3bb422780c6 0x161c2a582e70c66 0x2694167822716ae 0x18c41586510d06) (w 0xb242d38dfa844f 0x5cc2d3c0ef0b52 0x21c20b9c35f1866 0x226443547778d7e))) (q (q (w 0x89c06f85a69133 0x20ac3288a11134a 0x120c4b3422780c6 0x110c5fe89108b4f) (w 0x20ae11380630b4e 0x1694202853f14a9 0x76c432837114fe 0x291c26382cf10de)) (q (w 0x3bc00c806f153a 0x13f44e985e51066 0x177c434882b00c6 0x21ac14488649057) (w 0x20ac231806f098e 0xa2611380630b4e 0xb641258d831371 0x1d7c0ed86d91066)))))) (q (q (q (q (q (w 0x36ac08785170dae 0x121443e88ab104e 0x3bc138482b8032 0x26e431882870846) (w 0x321416785e10a96 0x121422180630ca2 0x346a65ec2270512 0x1dc43b286d91202)) (q (w 0xf54438490183b6 0x14946d5c8651a37 0x21ba6f1c0190eee 0x1b8c41649019202) (w 0x18c420282fd0956 0x240441985ef0a96 0x32f46f1876512ae 0x3214178882b08c6))) (q (q (w 0xa2424286510886 0x642638063044e 0x20ae0878b1a8dc7 0x18c5ab86e310d1) (w 0x1b8e11382890912 0x1d9440f80191055 0x118c65785df1bc6 0x321443482f10ca2)) (q (w 0x18c37186510886 0x89c1448485098e 0x89c144848916ae 0x3894432406380c6) (w 0x271443b42279366 0x1b8e4948a7e8513 0x178456084050bca 0xa24263885910c2)))) (q (q (q (w 0x25bc1358ac69057 0x10142f28227105b 0x131c2f08ac10a96 0x18c694882b0512) (w 0x89c21e8b3c844f 0x152c45a42279a52 0x89e28382270bc2 0x21dc43887d310dd)) (q (w 0x1fb23e9c0190512 0x21bc0b88d771b7e 0x26cc43b886510e2 0x20cc68680ef0032) (w 0x2b82415c5070bde 0x2a741b88b730eae 0x1f4c178886510de 0x6414484c71366))) (q (q (w 0x18c42b85ef01de 0x141c113882b0a62 0x15cc1ec87a89057 0x21b43f683710b72) (w 0x219443a887110de 0xa24263817110ee 0x22d468647a98032 0x152c57784050f52)) (q (w 0x89e11385071056 0x220a3d4c2f10fa5 0x2bb23e9c0191562 0x28b453f8a470c76) (w 0x2b02415c371153a 0x25d423f84610ad2 0x141c6948227087a 0x220e0318856844f))))) (q (q (q (q (w 0x21b245ac43d15f1 0x21d443887ed1af2 0x26cc47a87a110ca 0x5c46bb80ef0032) (w 0x141c2f588330512 0x23d611385e70bbe 0x1f0a480c1ef1b35 0x21d4438886d1b76)) (q (w 0x3bc00c828919f6 0x141c6868463090e 0x179c45a88830bbe 0x23d46948507044e) (w 0x64415422790d2 0x11842b48d029057 0x231646288c691eb 0x1fb41b880750779))) (q (q (w 0x231e00c886510de 0x5443df49298e82 0x5bc6a8862d138b 0x215c0778c55090a) (w 0x2bc42a58d0d00c6 0x34a42428b0d0bc2 0x29aa558c2270a0e 0x21c43f6837107b2)) (q (w 0x29ae00c8d7710de 0x2c2402981d110ca 0x15a40aa81510c72 0x2cb22b4c0ed08c2) (w 0x26b44388a6b1242 0x2194202864710de 0x26cc43b80ed0ad2 0x12140b8885701de)))) (q (q (q (w 0x131c2f788330bde 0xeac5588dc500c6 0x89c24287e50a16 0x215a2b4c8690a0e) (w 0x9243168655138a 0x18c2b48af1090a 0x2ac428382271a52 0x12143f2890c8ad3)) (q (w 0x1f942b48d0c8fcb 0x89c2428d291562 0x1f962ef85698a0e 0x1fae3fb81930fd5) (w 0x1fb443687e91085 0x191c6bb88650032 0x20cc0b880ef10ee 0x34343f285eb0a0e))) (q (q (w 0x12142b485e7116a 0x89e6948507044e 0x2c52283c08700a5 0x99c66a456986e2) (w 0x1fa65c08c248fcb 0xbaa45ac7490011 0x1fb23f2c2ed0fca 0x15a6432886f0ad2)) (q (w 0x3722490c92f1411 0x27164918bdb009a 0x1b8e42c86e310c1 0x21861138bdf1c69) (w 0x218441689b31cd5 0x2bbc20285e50dc6 0x25d403184c70512 0x38d2371c5e10a96))))))) (q (q (q (q (q (q (w 0x39c67e482d890a 0x15a40b48dd102b2 0x1794263883310d6 0x89c08c882d11b6) (w 0x2262558c6e31106 0x26a41778b091ba2 0x5645b9830701da 0x46406f8ab102b6)) (q (w 0x1b8c441882d0bca 0x2dba371c869044e 0x20b627b84fb17be 0x2a74175875715fd) (w 0x1f4e00c87d305e2 0x22d608c80ed1169 0x131c3178e250fa5 0x3bc4d984050512))) (q (q (w 0x22223e9c5ef105a 0x317c08f87a90032 0xd7c6bb856f0312 0x131c0b5853d1a56) (w 0x17bc4d988330512 0x2ab419c87d309ee 0x1b6c4e247a997be 0x1ea4416c0f112de)) (q (w 0x37243f447a98fa6 0x26a40ac47d39702 0x4fc183814305de 0x17bc47a862f1616) (w 0x1fa6031822710ae 0x21dc437882b10e1 0x2fcc3f4482b8512 0x1b8c42b87a91c9a)))) (q (q (q (w 0x21923d4c063044e 0x1ea441689b31056 0x18c26388570bde 0x69a3d4c6e3044e) (w 0x18ac55685870672 0x13ec24285c316de 0x50c3e941a789ee 0x170e07380ed116a)) (q (w 0x22b446489fd14b1 0x215a3f4c8b31156 0x46428345c38b86 0x18e455e892e8a0f) (w 0x89c03185c29057 0xbb408f892e8b87 0x3744535482d85d2 0x7444d9883303e2))) (q (q (w 0x24bc6e580089113 0x2714416888903ce 0x170c42b8865157a 0x20b603186e3044e) (w 0x1d944f68d7510dd 0x7440ad886b0a4e 0x2408f82ed01ae 0x64231853f11b6)) (q (w 0x222408e8c0e9113 0x2f740d384c710ca 0x3b45cf83ab0916 0x89c3d48857105a) (w 0x334c459411d80c6 0x4743178b0a905b 0x476031822710ae 0x21dc4378e7b10e1))))) (q (q (q (q (w 0x14fc3f488db1113 0xab245ac4c710ca 0x23d61358d99033e 0x246e887ef0fb1) (w 0x21943f4801901ce 0xbc446d88b508c6 0xc0c0c388f51366 0x14fc42b811d060e)) (q (w 0x18c3718227034e 0x1c842e187a9098e 0x89c08e813f0286 0x1c8607889c4823b) (w 0x5a417681d114d5 0x2194419811916e6 0x1c844d988570fb3 0x2224435472190ae))) (q (q (w 0x219439082f111b6 0x1f62390c4c7034e 0x1f6607689c51366 0x1c044cc869510ed) (w 0x18ec2b781890442 0x61c3188d770b12 0x1ac22e8b131ba2 0x315446d81591242)) (q (w 0x296a3f4c9b31066 0x6842b748899626 0x1fa419f81870b12 0x4fc18381431112) (w 0x315439087d905e2 0x69c2e1811d10ae 0x89c03184c70f52 0xbba08ec8690dc6)))) (q (q (q (w 0x22c114813f925e 0x5ac08c8c4f0e92 0x47403188570be6 0x21da0d0c2270dc6) (w 0x18b412442298c8e 0x7ac283433f9582 0xeac6e280ed11ca 0x6842a589750a06)) (q (w 0x89c08e806310ae 0x476371811d0be6 0x68621e84431581 0xa8c1b980b30229) (w 0x118420284ab095a 0x64c4f283250662 0x21c443688751086 0x1d5c4aa8a6f10ca))) (q (q (w 0x4cc2638a9d0fbe 0x20cc00c8bdf118a 0x21842f380631366 0x456113811d0b86) (w 0x3a4078895d0aa5 0x474113811505fe 0x16c453240f19106 0x45617582ef0606)) (q (w 0x18bc2da80ed11f5 0x37c2508ac1022a 0xea41ce81a10232 0x220c11381a10a06) (w 0x3c408e85e71c9a 0x7bc31682ee81e3 0x5c1aa809108c2 0x313c5618df10a86)))))) (q (q (q (q (q (w 0x2ab40d3816b0232 0x220c2e185df090a 0x456113811d01e2 0x108c31589010b69) (w 0x23820d3cac10492 0x3b40ac80090286 0x64c42842278232 0x1d1c43542ff916e)) (q (w 0x118c4d984c710e2 0x3c42ef81a710ca 0x220c2f5839d0752 0x39342f381a10a06) (w 0x367a078c11d022a 0x10f42248bdd1422 0x3c607780f0822b 0x5cc341411d90d2))) (q (q (w 0x1f7a0b9c9a51416 0x2d8446341a78032 0x1c6438d87410eba 0x21b41b881930542) (w 0x5c4530801910de 0x20cc432886901be 0x17842d3896712a6 0x47426385e51366)) (q (w 0x273472043039086 0x2dbc20285ef1366 0x13d427c84c70b4e 0xdce08e830310ca) (w 0x1acc31c871d16fd 0x642638a7f080a 0x1b6c0948d548943 0x140e3188abd1056)))) (q (q (q (w 0x141e1fc81710a79 0x298443484a110dd 0xc0c2a589cd01be 0x150e421837310ca) (w 0x1cb40bf80d101ed 0x8dc2dd809708ea 0x180c1dc86790472 0x1e943a088e315b2)) (q (w 0x1d7c3ad87590dc2 0xf641a484050956 0x201c4b385030ae6 0x131c530887510e2) (w 0x210c00c8371139a 0x56c29881710fda 0x26cc67d886d02de 0x150c40f886f10d2))) (q (q (w 0x219418183730a96 0x2dda04bc883023a 0x1d5c28b8107154a 0x131c53f8405153a) (w 0x37c53040d18032 0x274c43780d101ef 0x25c432811d10d2 0x2d8a068c8431106)) (q (w 0xdc469987651222 0x17940d08d6710e2 0x26cc67d815b0bde 0x344437886b10d2) (w 0x220c263809717fa 0xf6403a8068812f 0x1a643887ed1aee 0x169c0c985730a0e))))) (q (q (q (q (w 0x21b443a887112ce 0x17ac4198865139a 0x47404b85e70bbe 0x25c2f589b31086) (w 0x171c379879a81a3 0x1e942ae88eb0a8e 0x1d943b5823111b2 0x21c42b98d331836)) (q (w 0x20cc1c785df0326 0x131c0d085eb0a0a 0x165c08e868f0c36 0x21d4436886517fa) (w 0x57c495423790d6 0x207c421886b046e 0x25e06880970bce 0x2e0c47d8017044d))) (q (q (w 0xc2c08c82ed05d6 0x29a42318b6e81a3 0x21944378a7f080a 0x57e43485e70032) (w 0x152c43780f70941 0x34408e40f790ca 0x1404263815f01ee 0x21a44e9888309fe)) (q (w 0x25c27e886b1086 0x220c1858dc3023a 0x1f4a068c11d012e 0xc2c06889b301da) (w 0x25e441811d012e 0x2ffa068c01914e1 0x70c5f440f7890a 0x18c4589824882bf)))) (q (q (q (w 0x19442f285ef0a96 0x47404b80f717fa 0x18c45898d50844f 0x25c3288d09046f) (w 0x110c08a4303823a 0x72467f80a8822b 0x158c0c38da91b6e 0x1c542b4886886e7)) (q (w 0x20cc1b9886b0eee 0x368418182370be6 0xc241828227098e 0xeac1d18651190a) (w 0x3dc44181150a0a 0x321208ac11d012e 0x220c0d08227972e 0x2ff408e80970ca2))) (q (q (w 0x1e2c21e8226846f 0x269450882c5046e 0x220c07b81150916 0x3de08e80970ca2) (w 0x1944242817312cd 0x45608e809701ee 0x21ac38a8c1b10e1 0x4fa0b9c8651aee)) (q (w 0x285c03d815300fe 0x7340b9813f815e 0xeac1d184c70ae2 0x1fb4372805482a7) (w 0x378c3b8881f100e 0x4a4004800b10d6 0x118c0d782ef020e 0x1c74511400b81ce)))))))) (q (q (q (q (q (q (q (w 0x378c3b8884310da 0x26cc005824b10d6 0x72409f846305e2 0x16c40a98da9055e) (w 0x20cc26385df02be 0x14141d583a30bd6 0xc240c38a110916 0x2ff40d08c85060a)) (q (w 0x16a444181150bce 0x25c08e865101ee 0x2408f81448017 0x9bc07080fd0202) (w 0x152c10889b91aa2 0x161c2c58dff1a26 0x19441858b9f0d06 0x16b45e7818680ab))) (q (q (w 0x282c02a85a90b9e 0x2d5c32885011bfe 0x13fc27e8bd70616 0x220c04b800b0a02) (w 0x3324255400b823a 0x2a02ac01906e2 0x374166400b81de 0x13449140e19b12)) (q (w 0x6846a340f797b6 0x114a07ec00b1582 0x6429541158032 0x47e00c8526823b) (w 0x12b209fc019095d 0x6425541458032 0x5ce00c852882a7 0x115a0d0c0190a49)))) (q (q (q (w 0x6422c42118032 0x8de00c8454844f 0xee2162c0190961 0x641dd43038032) (w 0xede00c83b686e7 0x6fa1dcc0190779 0x6453441bf8032 0xef600c85088777)) (q (w 0x2492229c01911d9 0x6455d44558032 0x116600c890688af 0x2a72250c0190d65) (w 0x6447844ab8032 0x12be00c87e0895b 0xb72258c019153d 0x643ba42dd8032))) (q (q (w 0x142600c8b288a07 0x2a5a1c9c0190725 0x6465f45258032 0x14a600c88fe8a4f) (w 0xbf2295c0191639 0x6458842fd8032 0x154e00c890a8a87 0x2bf22b4c0191769)) (q (w 0x6448745a98032 0x16c600c8d7c8b5b 0x1b5a0fbc01903ed 0x646df45b58032) (w 0x171e00c8a488b87 0x3772315c0191bad 0x64529462f8032 0x19e600c87ce8c8f))))) (q (q (q (q (w 0x323a359c0191bdd 0x644c346d78032 0x1b9600c8b308dc7 0x39620fdc01903f5) (w 0x646f546f38032 0xf7e00c83de8e37 0x28b2390c0190f85 0x6440b475b8032)) (q (w 0x1dae00c8e748ebf 0x32da3bac0191a81 0x64453478b8032 0x1f0e00c88f68f53) (w 0x33923e7c019155d 0x6440d47d98032 0xae00c802a8fbf 0x28e23f0c01915d5))) (q (q (w 0x6456847e98032 0x11e00c8046902f 0x246a40dc0191c4d 0x64386482b8032) (w 0x6600c86488e1b 0x186207eca3501f9 0x1bfc69f86499bc2 0x220e3a8821090c3)) (q (w 0x2d02444cd090c61 0xb240e18619073e 0xa1449d86ff0d12 0x45224bc4970d02) (w 0x21b40c986b113ae 0x1a142b888671086 0x178c2428463092e 0x1a060b5881e892f)))) (q (q (q (w 0x1d4c36c8b3305f6 0x21bc42b8a73022a 0x25bc43388770d62 0x177c2f28833092e) (w 0x92c06585e10bc6 0x101468486330f3e 0x2f8424284631112 0xdc43c744978926)) (q (w 0x64c4c582108f1f 0x1cc442b48a78d5e 0x21a42608107025a 0x1d3c36c8741118e) (w 0xe7c108886f0ea6 0x24b45128b328e63 0x2b2442b824b05f6 0x8b4453884317ca))) (q (q (w 0x1ac440f87310c32 0x21dc436886710de 0x1bfc0b58b6b08c6 0x1a24539817114e6) (w 0x17842f185e51066 0x19ec2498be1090a 0x125e2ef84970cfe 0x1cc6328894b17c1)) (q (w 0x14d224bc4971a7d 0x1a0a45ac497091a 0x123432988b50c26 0x231a24bc873092e) (w 0x35a43c288b58e86 0x198430c4785865a 0x210c3c285710d16 0x22d4434466190ca)))))) (q (q (q (q (q (w 0x215c17d8b328f0b 0x22d643b886f103e 0x296c12587850e4a 0x198436184291bb6) (w 0x14f4434817102de 0x21b4432832d1066 0x25d43cf865510ce 0xc8c5658873092e)) (q (w 0x34242f085e512ea 0x2ab443985e30bbe 0x38d46944661892e 0x1f52330c4970cc2) (w 0x92c45a47258baa 0x210c36c8ac917ca 0x2dac46388a70e8a 0x19fc30c822d0e4a))) (q (q (w 0x20cc19686550cf6 0x34242f288650f3e 0x219c43485e30bbe 0x2ab42f0886d08c6) (w 0xea4439848d0926 0x198624b86610d12 0x3c2392c10f0b69 0x125c43486610bc6)) (q (w 0x177c60340f190e6 0x21cc07886ff164a 0x2a3430c40f1892e 0xb2330c1810386) (w 0xb607780eb068e 0x19840b889450592 0x19542f185df0bc2 0x162c4a986830d16)))) (q (q (q (w 0x3c451a849307ee 0x1e7a078c49710e6 0x194427a84e71a12 0x1a0c2c58966868f) (w 0xd1e3288347090a 0x3c232acc390ea5 0x125e4398497068e 0x34fc29a83211691)) (q (w 0x2242330c5df0bc6 0x14d2389c3710e26 0x11e439c47859c2e 0xa3c16447d588e6) (w 0x29603d80a4851f 0x23161b881db0b61 0xa0e15e82830d0d 0x16245e0894f0add))) (q (q (w 0xf34265817291b3 0x4c4634822a8997 0x131c52c48ed83d6 0x6846ce876491e3) (w 0x27ca47bc6bd08d6 0xe944a648fb8252 0x24064cc84aa91ff 0x219a483c1db05b9)) (q (w 0x21aa287c0ef0a1e 0x5c40b4881f099e 0xee40358c2702b2 0x41c1b8874f0e82) (w 0x89c3a587570fd2 0x165c1d884a3065a 0x207c0858bc89217 0xf4c039886b189e))))) (q (q (q (q (w 0xd448587ed07ae 0xee41c987e900d6 0x1d2c3a0875719ee 0x215c1138c270e9e) (w 0x165c1b883b100de 0xeda1c9c32d0946 0x17ac41943d3978e 0x243e12585149217)) (q (w 0x21944388d7713fd 0x177c2b8863b0fda 0x1a2c343878d0bd2 0x11c4236887510d6) (w 0x37440386af08c6 0x17ac41982a70496 0x25a4434840f11f6 0x2aa443980ef10ce))) (q (q (w 0x3940758009135a 0x21c44c8886c9223 0x17a42ef85e710ca 0x219c3c687ed1237) (w 0x17ac41989ad01de 0x244407280eb0012 0x1bd40ad8708924b 0x2194438886d0fda)) (q (w 0x17a42ef85e71236 0x20cc488892510d6 0x219c4d680090bd6 0x244607780e501d6) (w 0x246e436893510e1 0x26d2492cc1f10d1 0x9a46c9492b88d6 0x253e0978d249297)))) (q (q (q (w 0x348c4aec40f0725 0x23c617888f0930f 0x34724c2c98514cd 0x262e432840f0726) (w 0x18f66c6863d1309 0x260e3e089830421 0x26cc43685f11315 0x1354340498590d2)) (q (w 0x17bc4c2498b90d6 0x18e24c2c8731366 0x17c44a749918da2 0x26444c282ef03da) (w 0x3140618125000e 0x1bc42b80e51366 0x2616266898a929f 0x348a4c5c98710dd))) (q (q (w 0x2d7439e49918726 0x17944388b070b72 0xdc435786310c76 0x33ec4c28991080a) (w 0x17bc436806f10ae 0x262c43986d11366 0x17c4432886910de 0x260c33a498b9366)) (q (w 0x194443a8dbb08e2 0x17bc67086310c76 0x36c40384510d5e 0x253c00485f110ca) (w 0x19d64c588771366 0x21bc4d9898710e5 0x21b420283929307 0x260c43785ef0cea))))))) (q (q (q (q (q (q (w 0x21a44d985f110ca 0x7821c9c9b30da2 0x2a546ba859f0b82 0x27b43b181530a8a) (w 0x1be43bc89bd12ae 0x26ec00086cb0eca 0xf5c19380730216 0x1bc1b889af12b2)) (q (w 0x186c4b984cf0d5e 0x207c4358c790066 0x5b40b3816f0fda 0x114443483931936) (w 0x56c42183191366 0x1bc42b8cfb02a2 0x1bd4438400190de 0x17bc2f28d6710da))) (q (q (w 0x215c67d815b1366 0x786236807380de 0x114463c85f11721 0x33ec0a889b3129e) (w 0xc9e03788570002 0x201a1c9c5f11365 0x2b520f0c0db03c2 0x28d449f83670b72)) (q (w 0xda426085310a66 0x1d3c3d28741160e 0x1ac4438822707b2 0x1fb42f785e510da) (w 0x10140f0886b02e2 0x541c9886513ee 0x11443578009003a 0x33ec0a889b3129e)))) (q (q (q (w 0x215c00084a310de 0x24ac039401580de 0x12fc328850c83c3 0x11ac3168875035a) (w 0x1b4403981e113ea 0x59c0b7810310d6 0x7ac64d82ef057e 0x11440008327002a)) (q (w 0x215c67d81511366 0x64d985eb00de 0x376c18981430981 0x2f6c135854b0afa) (w 0x25744c78868802b 0x253c075800908a2 0x215c000891110de 0x89a039c87300de))) (q (q (w 0x13442698d8d1caa 0x207c4c087a1035e 0x251c39f89bd0ff2 0x333c02a830310ee) (w 0x17844388d7707b2 0x21a44368371081e 0x352c41980730fda 0x21c02589b100f6)) (q (w 0x2422886af00d6 0x21bc06e8807129e 0x1c5c43982ed1222 0x215c00080eb135a) (w 0xf6418141e180de 0x5c4193c7ed16d6 0xe4e3a7886b0e82 0x21d42388d8d0a1e))))) (q (q (q (q (w 0x21c4432837111b2 0x17bc2f085ed1066 0x21bc06e88070d5e 0xaac488854f10e6) (w 0x263c434815b05de 0x50440f84510e2e 0x5644a7800900a6 0x3ac4d682ed03c2)) (q (w 0x133e03788570002 0x21ac5f689770f09 0x11c423685e310ea 0x257428a886508c6) (w 0xc4c267886d0a82 0x14c4c7814110d2 0x201c4a7800908a2 0xbb4488886f01ba))) (q (q (w 0xa9c125871710e6 0x7840ac82ef04c6 0x215c00080eb135a 0x21aa0a0c18100de) (w 0x1454231846d0f0a 0x114460883bf10d2 0x374403894f0012 0x92c38b887305da)) (q (w 0x3ac4d682ef054e 0xefe000806f10ae 0x28445268bb71505 0x38ca267c45108c6) (w 0xee42b088710436 0x1d3c3a08909160e 0x21a41be84cf0422 0xefc43286b112ba)))) (q (q (q (w 0xbb44a7800908a2 0x5041b481e102b2 0x1c5c439886d0a82 0x244443780eb135a) (w 0x86e03788570002 0x1a841dfc60f0a69 0x29344e1843b099f 0xdf42738b3b1726)) (q (w 0x5ac43483130702 0x11c4435851502e2 0x150410d88750056 0x2422886af10da) (w 0x21bc06e8807129e 0x1c5c43982ed1222 0x56417782630496 0x407589ad03c2))) (q (q (w 0x5040c0806f10ae 0x139c4b08b3a8057 0x1f7a10dc16b0626 0xf5410b877d1af6) (w 0x182a10bc6af18a2 0x1b743d080a10042 0xf641818745137a 0x1fb41238d7716d6)) (q (w 0x11c410b886b02e2 0x21c443288d910ea 0x17bc2f085ed1066 0x1abc0a083690056) (w 0x153c06e880708a2 0xaac15389110e2e 0x7840ac815b05de 0x215c00080eb135a)))))) (q (q (q (q (q (w 0x1cec181402180de 0x2dac1ec8a6d0057 0x21c443287ed1aee 0x21ac23682168283) (w 0x1784438814102e2 0x153c43780dd100e 0x5640ad89110e2e 0x319c115883310ee)) (q (w 0xda41558d870ff2 0x846bf820d00a6 0x26b40f082ed05de 0x3ac004806f10ae) (w 0x506432894f0002 0x11b43c589970421 0x8642b043138d5e 0x1cfc5238a6f0b4a))) (q (q (w 0x5c45b583b90e7a 0x1ac42a0831310d6 0x1144432814110da 0x244443780dd100e) (w 0x5640ad871710e6 0x8ac419881f10ee 0xaac6c387f918ce 0x35fc106805306d2)) (q (w 0x78417682ef0042 0x240378857135a 0x5064a7800101d6 0x16e42078985037d) (w 0x178c608887110d2 0x83402983690282 0x843fc8d7f10ee 0x21cc17881e102b2)))) (q (q (q (w 0x1abc38b82ef05da 0x3ac00489ad08a2 0x4488886f129e 0x52010c06f10ae) (w 0x1a5a0a0c54b15ae 0x27c43e886291426 0x16844c2879113da 0x1bc42b86af0b72)) (q (w 0x118c31d8a10837f 0x363460f862310ea 0x374403898113e2 0x103c0df88770ff2) (w 0x21b42a0898f10d2 0x79c2f6814110e6 0x178c438845100a2 0x840e8804902b2))) (q (q (w 0x253c004891110de 0x215c00080eb135a 0x9f412e41e180de 0x86603786290c46) (w 0x119c237833306f1 0x1ed43a88c1f044e 0x21aa10cc40f0432 0x207c28a816b08da)) (q (w 0x51410c810b0166 0x201c14a852506de 0x1fe40d7803301ba 0x21a420781bf10ee) (w 0x16842de8759131e 0x21cc2a081e10f22 0x79c02481590282 0x3ac4d6800900a2))))) (q (q (q (q (w 0x17b44368451129e 0x178c438802103a2 0x215c000891110de 0x11bc482410b80de) (w 0x1d4405c8c1f04aa 0x1edc3da80cd09a2 0x18ec4a38623103e 0x12a410c86a10d4e)) (q (w 0x42c2d285bb098e 0x1e442d085b70b7a 0x21dc3fc81af03c2 0x1504434840f037e) (w 0x21b40a08873131e 0x11442f185ed10e2 0x21bc06e8807052a 0x1440e880331222))) (q (q (w 0x84024815903ce 0x3ac4d6894f0012 0x2e603788570002 0x11c46c682170725) (w 0x201c0cf88d910ea 0x56c0f5883301ba 0x153c4d6804902b2 0x11444c7886906e2)) (q (w 0x1bc42b891110de 0x1cc43685e110e2 0x2401080510c36 0x21944a7800101d6) (w 0xbc4596410b8172 0x35fc43b82eb130a 0x1784438810b0ff2 0x1cc434886d081e)))) (q (q (q (w 0x1144357861b131e 0x79c028891110de 0x24010804902b2 0x407589ad129e) (w 0x2e4432806f10ae 0x8dc31d8e0c80e7 0x260443a847114ce 0x1e441578d9911c6)) (q (w 0x14fc2b58d75172a 0x201c35784a31bb6 0x21940e8886f01ba 0x21cc0a0826b0172) (w 0x79c024815900e6 0x26b4004802100a2 0x253c000891101d6 0x2e6037885708a2))) (q (q (w 0x24fc47a8e2d0e19 0x1f1434787f909ce 0x2e443484c10286 0x1cc4398bdb0282) (w 0x1440f3815902b6 0x26b400480210092 0x253c00080eb1222 0x114403788570d5e)) (q (w 0xbbc1348dce8003 0x860968919040a 0x1ce2d5898d170d 0x2e61e485e91a21) (w 0x219c0378cf910ad 0x3bc67d410b8002 0x6fe0008b168283 0x18c41e2868b0db5))))))))) (q (q (q (q (q (q (q (q (w 0x107c368837d097e 0xc63c87ab0276 0x34047078ceb1986 0x26cc67582ef02de) (w 0x219c0a0810b037e 0x78603788570002 0x410bc8e710cd 0x6fc4d9810b1032)) (q (w 0x6aa10cc06f10ae 0x6ae6328c670302 0xa7c56c818918e1 0x1f2c3e3871d0f4a) (w 0x21d46dd85730ce6 0x18c431d81ab0ca2 0x359c2f786d110da 0x17946aa8c7910e2))) (q (q (w 0x3b40aa8e0f03d6 0x42c0b7816b0d5e 0x219c0a081710fda 0x210c03788570002) (w 0x86412581bf1366 0x25c55f853484bb 0x18b42f589a50be2 0x17946aa8c790356)) (q (w 0x3b4707845b03d6 0x86412e80cb19be 0x42c0df89b303c2 0x219c0a08d0102d6) (w 0x25e03788570002 0x56c43a8dbb08a5 0x201c03788570282 0xf542f7886d01be)))) (q (q (q (w 0x21ac4d985e510e2 0x219c0778d67012e 0x2f4c4d2410b8002 0x261443441bf996a) (w 0x118c22d89b7097e 0xbc404b886b02b6 0x3bc4d980ed1aaa 0x4433814102a2)) (q (w 0xcfa04bc06f10ae 0x1fb40c380971c26 0x6ac0b48143060e 0x21bc08581bf10ee) (w 0x17c436885eb10e2 0x31e414385ef0bca 0x5440768d011aaa 0x383c0f5814102aa))) (q (q (w 0x3bc4d9806f10ae 0x26ca04bc00110ce 0x219c04b80ef189a 0x54403788570002) (w 0x215c00088670282 0x103c068400180de 0x42e6af8866812f 0x5061fd83f5169d)) (q (w 0x2ba0a1c40f0589 0x2cba0f0c209041a 0x2e2451442198a82 0x1354340853a84bb) (w 0x177c114429f898e 0xcfe2f188648627 0x118c60f439386e2 0x3c4237c48510ce))))) (q (q (q (q (w 0x134646d82890452 0x1d2c3ab839302a5 0x1a241f8829f09a2 0x103c189887710de) (w 0x8a4078848510ce 0x10aa14fc8db0512 0x2dac7194313818a 0xa7c4348a3503fe)) (q (w 0x236c14482290926 0x1cfc4c082108727 0xe4c61483690772 0x118c078861b0d62) (w 0xa7c434848510ce 0x219446d82290512 0x8a42f182290bc2 0xe4e2f18228853f))) (q (q (w 0x20ca1c4c39d0711 0x2c9c67b43f18442 0x18ec43483cb081e 0x2e9434186610a6a) (w 0x2194196829f0c36 0x21b42a088670726 0x3c42ef886f0bc2 0x134646d82890452)) (q (w 0x131c51a8d9710d1 0x13442b886130a6a 0x2e9c436886f0a82 0xe4c43285e10bbe) (w 0x8a4078861b10ce 0xe4e14f88db0512 0x3f469f8add0a69 0x3f62f185e11582)))) (q (q (q (w 0x9f4198818d0df5 0xb5401d81f90166 0x188c314855b0aba 0x29bc1628d750b3e) (w 0x1cfc3ab8a47142a 0x6361b885410e7a 0x3c430d8ba701f9 0x8a4144829f0726)) (q (w 0x1ddc43540f191b6 0x17a45ff8b648453 0x273400f853509ce 0x14d462280f10452) (w 0x3c42f18229003e 0x3c42f68bec8513 0xe4e2f1829f939a 0x21bc43985831085))) (q (q (w 0xe4c14444d190da 0xe4e2f182288513 0x1a8a144c289090a 0x14360788d3d172e) (w 0xa24287c5e31399 0x17c42f182468513 0x15f632d86828a67 0x1d522c1c9770451)) (q (w 0x1aac343828d1422 0x160c32d84f51aba 0xec4078822907c6 0x17062c6850c87c7) (w 0xf8e28785e307c5 0x1a3c433840f127d 0x89a305c77701e2 0x234c1e446758ea2)))))) (q (q (q (q (q (w 0x87c2d0806b0bee 0x1ecc4c48909147a 0x1a1a355c6af0f6e 0x1e0c49e8d131696) (w 0xda435586230c76 0x24fc4b385410a4a 0x1a3c437887110da 0x131c3bb81d101e2)) (q (w 0x17c441982290a6a 0x149611485350c16 0x1494365ce1f10e5 0x152c2f888331aee) (w 0x178c114853509ea 0x3c4144850f07c6 0x207a1f1c5e90bda 0x162c61545258e4a))) (q (q (w 0x11465583c88deb 0x7cc2f68003007e 0x1e1434586990426 0x14d427e84f90d0e) (w 0x10403241f3934a 0xbb434386990426 0xa2412381f30612 0x14d427e84f907c6)) (q (w 0x3c428785e30452 0xbf20f9c5e90be2 0x259a37ccc8716aa 0x143c0f981871c26) (w 0x178c114853501e2 0x7ce078850f185a 0x1d4c419871d1455 0x21b430582270be2)))) (q (q (q (w 0x272c192833710e6 0x1abc0e481cb06ce 0x219c0f982af0a1e 0x14d407889670512) (w 0x344a19bc5e30452 0x61c32e828d0bd2 0x7cc2878843066e 0x143c6cc85e301e2)) (q (w 0x1e4c17e41f383e6 0x2e217ec8570182 0xbf462c82ed1362 0x1e7c2db88730c16) (w 0x152c2f888330d46 0xec4341858706b2 0x207c43484f5098e 0x17a4114853509fa))) (q (q (w 0xbb449c40b981e2 0x188c02280410d56 0x2334109854100ca 0x182c299897310da) (w 0x1a6443985ed0be2 0xec405c863b0ca2 0x21c427c83e30512 0x17a443781f312ce)) (q (w 0x178c114853509fa 0x2da2020c50f01e2 0x76c63d85b500d6 0xd644b988cd021e) (w 0xc2434185f110ae 0x21bc02082f10d3a 0x131c28783b10bd2 0x13f440f886910e2))))) (q (q (q (q (w 0x14d40f980f112ce 0xbb2020c5e30452 0xa7c2c140658612 0x1062f183b10082) (w 0x3c432d84eb150d 0x8a42738dde8173 0x10407880b90bc6 0x124c11440418a1e)) (q (w 0x1042f180b9939a 0x2734344822883e7 0xa7e02083770bc6 0x32cc188828b0c65) (w 0x1f6c09e85d71682 0x14ec5e586511bd2 0x130400f8b850646 0x273411484e7091a))) (q (q (w 0x3c40f980410512 0x134214fc5e3053e 0x195411b42fd9b32 0x61c16088430326) (w 0x273435782af051a 0x15744ea8236866f 0x243c15643678326 0x1a142b883671086)) (q (w 0x1a842eb83371a5e 0x8a427c89cd0d4a 0xcde207886d01e2 0x188c3da8751183d) (w 0x103c2a083370c76 0x21bc2a58e1f10e6 0xec42f4886d12e6 0x123419180f108c6)))) (q (q (q (w 0x21a4144886703e6 0x27340208229053e 0x167a020c5ed0bc6 0x1a020f9c55b0bee) (w 0x2ccc70d4289821e 0x387c4f0429f913e 0xcde43380f110d2 0xd9e1c98d5b0081)) (q (w 0x1041f783ed0451 0xc8c05c850687c7 0xe4c27a84f90bc6 0xf8c02080f106ce) (w 0x1e543ae85168083 0x207c43280e3021e 0x3c45cf80630a02 0x131c43489d30082))) (q (q (w 0x2192031c86f03b6 0x104c59c40e38082 0x4540d98077001a 0x2604537892d043a) (w 0x3043cb87911312 0x274c33586af03b6 0x150416782290bea 0x21b4196886f10e6)) (q (w 0x19442fc40c181c6 0x3c44348b3f10e6 0x219c07189d308c6 0xd9e028898e8367) (w 0x1a645c9439383e2 0xb0449d43e38ca2 0x18c414280cb030e 0x104e4e980f11372))))))) (q (q (q (q (q (q (w 0x19ac34282af05fa 0x177c2f085f513a6 0x8a42f288331a12 0xd9c67942fd90ae) (w 0x2f3c5de8bb086cf 0x174c5c9869f06ce 0x274c11485df07c6 0x210a1b3c0f10082)) (q (w 0x4543a9871d1446 0x18c44b7824b080a 0xbf415783671372 0x1abc2e983e30d0a) (w 0x274c231804101e2 0xcb42f28d090bbe 0x8a42f0886d10ce 0x32e4286436781c6))) (q (q (w 0xe4c66143e393a6 0x8a42f285df0302 0x61c1018cc28727 0x2e4c34e83930a1b) (w 0x3c469e83e30ca2 0x8a42ef89d30082 0x82417e439386ce 0x3043288d0f0a1f)) (q (w 0x1864116839310ae 0x122443381b306ce 0xc7418f834906c2 0x34244e9846301e2) (w 0x177c43785e110da 0x30611485e51066 0x1a84165860d05f9 0xbf611480f11326)))) (q (q (q (w 0x6cc5cf80631735 0x34244e980f105fa 0x177c43785e110da 0x215c11485e51066) (w 0x92c564884280c7 0x17446d387b10c32 0x19ec33f832310e6 0x18c31d865b0ca2)) (q (w 0x21b44e980f110ae 0x20cc2ef886f0bc2 0x18e06082290bca 0x77403c832906f1) (w 0x29bc10e82210ac2 0x1e5c3c8840b1312 0x1abc1b8859f14a2 0x4b450441dd8a82))) (q (q (w 0x7744348993140e 0x21bc2f0886d01c6 0xe3c2f288330bbe 0x96c11680f10452) (w 0x20cc2f0886d0326 0x167a0eec2290bca 0x28f41108561076a 0x1edc3d989891212)) (q (w 0x210c0c981dd0c4a 0x179441980e31592 0x178443685410d5e 0x8b411485df10de) (w 0x264c65886a683bb 0x167c1b4837110d2 0x92c31287b3147a 0x17442a0861903ba))))) (q (q (q (q (w 0x19ec33f832310e6 0x3c431d865b0ca2 0x178443680e313a6 0x30411485df10de) (w 0x18441f141dd80c6 0x1862110c2290c2a 0xbf611489d30b82 0xc8c0d984431875)) (q (w 0x88417e85d1173e 0x3c4060806303ba 0x21b468489d30082 0x8a42ef886f0bc2) (w 0x76c1b8852480c7 0x1404277885710d2 0xbf419182f1098e 0x19ec1b086a30d42))) (q (q (w 0x21bc07189d30c32 0x8a42f288330bbe 0x3c403185b70e5e 0x88428786a28183) (w 0x6ce114861501e2 0x1abc0c982590f5d 0x7743eb884283bb 0x8b4419885703b6)) (q (w 0x77643688730a82 0x2624110cb6b043d 0x92c5ac86250f6e 0x8b411480410d5e) (w 0x219c2448a3285fb 0x38441b48869080a 0x29bc2d28d750c46 0x1c043818a47142a)))) (q (q (q (w 0x2b244218193043a 0x179441980e305fa 0x197431d822d0d5e 0x194443985410cfe) (w 0x18c2db80c10366 0x178443689d301e2 0xbf611485df10de 0x1e45cf86e510cd)) (q (w 0x1e74507838f0732 0x188c31280b7049e 0x8b407185f50d1e 0x75443688730a82) (w 0x61c0d788431066 0x77417e81d119da 0x21bc31d86510cfe 0x8a42f085e50bbe))) (q (q (w 0x16dc06081b30cba 0xd9e07889d300c6 0x90c1b38e2b0f6d 0x210c6768193030e) (w 0x1abc419886d0082 0x194433f81dd045a 0x18ec07889d30cba 0x30403185b70366)) (q (w 0x17842f285df10de 0x77617e81d10452 0x2c5a1b3c04116d5 0x1d041b383b9065a) (w 0x92c5ac86250f66 0xbf42ce81dd1592 0x194433f88730a82 0x3040d9863b0cba)))))) (q (q (q (q (q (w 0x21bc41980630b6e 0x17842ef85e510da 0x38c11489d301e2 0x21cc039886880c7) (w 0x178456f814110da 0x38c11489d301e2 0x1204433860f0796 0x118c46889d31a86)) (q (w 0x215a060c0630452 0x1edc36c8b4117d6 0xbc431d85410c46 0x1a844378405020e) (w 0x177c25d8bd91a5a 0x21cc20083a518c6 0x8a40208d3117c2 0xb6a0a0c9d301e2))) (q (q (w 0x8a417885df1c6e 0x30d42d241b390ae 0x15041b881db0606 0x8a442b85df10de) (w 0x3bc42141dd81c6 0x7543ce824f05fb 0x28542d2859f0c4a 0xdc4181873d148e)) (q (w 0x6bc2ef886f0a82 0xc2435081870c76 0x219c35381dd060a 0x21b40a0886900e6) (w 0xe3c1d288730bc2 0x304698840117c2 0x118c02080f10d1e 0x38c11485f513a6)))) (q (q (q (w 0x18c1ae88d10796 0x8a430780628183 0x3c40318d430e5e 0x38cc06083670452) (w 0x14bc07840638452 0x342422240c180c6 0x7762f0886c83ab 0x118c5ad85b7167e)) (q (w 0x754439886f01c6 0x2a0c434847f10ce 0x110c190843b0bbe 0x18c24680f10082) (w 0xd762738b9283ab 0x1d5c5ad84c702a5 0x2cfc207874b0b6e 0xd744348371170e))) (q (q (w 0x3c41e2886d10ce 0x104432806308c6 0x13e460b436790de 0x177c2f08366871f) (w 0x21cc0ea80f1071e 0x18c344836780c6 0x21b42a089268727 0x205c3a58a150c46)) (q (w 0xf8e4338041081e 0x1dac2a08d950e95 0x6b443d888b113e 0x6ec7368b8905c2) (w 0x824564824b030e 0x143e0038b088803 0x2122292cb79000a 0xc42297ce65114e))))) (q (q (q (q (w 0x97612e85838b36 0x100411688330a5e 0x19ec430820907c6 0x17945cd863b0cfe) (w 0x13e452086a70182 0xe4c07885e10ba2 0x18c4398367090a 0x7fc020846303aa)) (q (w 0xe4c03184f9065a 0x121443380e301e2 0x2272200c06306ce 0x8241f1840104ba) (w 0x179431d867b10c2 0x17445cd8a410d4e 0x3c41c985e109f2 0x21cc0ea80c108c6))) (q (q (w 0x177c0318367090a 0xd9e33b887484bb 0x118c511897f0f82 0x1abc07886a10c76) (w 0x186c24b88431b76 0xeba1c9c06304ba 0x2824177804300a2 0x18e420282c5020e)) (q (w 0x15c43ae83930496 0x21941b8854b0646 0x7040e58b950082 0x6040ea85e50b06) (w 0x29041b085510b2a 0x30430d849710de 0x3c412e86a700c6 0xe4c3e483668727)))) (q (q (q (w 0x118c2c18b951b76 0x1a9c350863b1482 0x7040e581810ae2 0xd8406085510b2a) (w 0x18c12e861b092e 0x4f418841c181e2 0x21a4639813b05c2 0x14ec0ea849f0382)) (q (w 0x3c43538a410182 0x15442ca81810a96 0x18c12e861b092e 0x30429d816f06c2) (w 0x18a09dc1dd00c6 0x64c4ec41c182de 0x2dac4368dbb1086 0x61c0e082430082))) (q (q (w 0x3c452086a70412 0x8b435785e51066 0x14ec09d85e10c32 0x97430d84970182) (w 0xc420e0c0ef00c6 0x229c421859b17ca 0x2dac0e088670d62 0x21b411684630082)) (q (w 0x90c2f288330bc2 0x1a9c10481870386 0x3c412e8a4100c6 0x4ee060813b0c32) (w 0x118c0ee832d114d 0x219c421804110ca 0x21d20e0c063078a 0x18c12e861b092e)))))))) (q (q (q (q (w 0xdc45a088688387 0x24b41dc885706d2 0x1d4c3a789890e82 0x21a20e5c04110ca) (w 0x296c54188570f1e 0x1ac40e58115080a 0x219423185e11a12 0x219c2db886f0082)) (q (w 0x20cc03181c1078a 0x974078813b0ba2 0x72e0ff8b6a8383 0xae406683751905) (w 0x3ec07c83b90cde 0x27437087411212 0x8444f387530e9e 0x207c11780410d62))) (q (q (w 0x21b40ff859b0fda 0x201c0e581c10bc2 0x219423188330386 0x30429d815b0082) (w 0xf14433849510de 0x18c078813b0ba2 0xee204ec5df0bca 0x1d2c3a08757156a)) (q (w 0x219419683710e9e 0x21b419682110082 0x21a443788670bc2 0x139c2d385310bbe) (w 0x3c4432809d098e 0x27603184630082 0x12342428d831c3d 0x3c4031809d139a)))) (w 0x34da060c4a30b2e 0x219c23180410d62 0x27403189cd090a 0xcd86e2))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,63),(5,1094496220117393614),(9,70427603630808318149271692),(10,22199165617246654666786440789149271699044072308875),(12,9150620989088540393569),(15,123709286916303),(16,599229175598796691293422608518),(19,62870636635070971071570062),(21,1661872248267030542),(22,38552277366824368913276034599458373776),(27,50179614501320403205255507223513284614),(32,1695873),(35,74962256289190918019350625),(42,32342160285473544417697806),(43,13651113095330943262770),(49,15034163329),(50,1139513521673158810),(51,918845935957803149),(52,594254744909323559267631226918),(55,516155),(57,284757342233196325944519417870),(64,6494042137350181625991),(71,113811198836890),(75,38689869393186286123597850),(78,16175014017),(81,574469467897426504580433453201),(82,6493974569610130841736),(92,131955959603329),(93,66498742218954119836795020),(96,8966094997157906833499),(99,133605830647955),(100,109415387251655096578826282),(102,569518007056730926296800559183),(103,1139547610090455154),(104,4722780864068645797914),(107,465519862336850895076083253388),(112,9150679538086008168583),(113,1056846),(120,2064513),(123,1094478076094898315),(126,9187564039927108395208),(133,100953201608209177011150865),(138,1540279456911474758),(142,12987084341976047943712),(143,12987084341976316444704),(156,1099011914909573335),(159,1558296054712582170),(160,4543804511031660006007996779651119),(161,12765664862997775466522),(162,1558296054712647706),(163,8633923006042299809964),(167,8301994203254759858316),(169,1558296054712647754),(175,76473745663680668939722921),(176,85771571437601),(185,12987084341976316379168),(187,123709823328401),(189,911232676960712175905661231149),(191,222104838832168),(198,829454586886590367537233018959),(199,13208413748962376736809),(203,30829600828698431366184966),(205,788223404620783751),(208,12987084341976316444752),(211,28186771518),(213,5111635216467800335646038409986182),(214,120410617782426),(217,94908941832376004905394202),(220,7627077366491404415415201427030088),(222,833262149740863630),(223,9335174031210079510712),(238,1974374),(239,13355924648406880313355),(240,7674696810111240904840),(242,1117015867252736089),(249,7343118680582060154419973536170054),(251,576493741612089370),(253,576493741612023834),(256,128452353101016640017219596),(264,188022394642502),(267,1130582),(268,2332742055024220923773504356761679),(269,181107824005901637471151503322377004828755089624809611),(272,91281500088015305449005098),(274,134704738697416),(275,188022327492678),(276,16107962497),(283,188022394642514),(291,131953275027600),(292,9187577558973267247304),(294,11585118260682304167978),(296,7896134288640320413774),(303,36272091640008663909163026),(304,34456525915544702910005266),(306,1139544311555612853),(314,599232499111769452597506064552),(319,62476312257366017395436919340032163912),(321,1121515066753458342),(324,1013398432951787547),(325,139102986346675),(327,1103483625746530456),(328,123708816728209),(331,119857237205085),(335,52176945458194211648724393209652174875),(340,8302021236950171861131),(346,11437526291494759424041),(349,299606879753503323454850826265),(351,12416393279),(354,1558295504352788506),(357,139104597278893),(358,136351858401432),(360,896306371543924372040243961903),(361,37783101309053563839307835),(362,7505387856700126030729720984199195),(363,1414163272303001642),(364,1414163272303001626),(365,1414163272302936090),(366,576493191252230170),(369,1253430),(371,8597218685024632193230),(382,1761334),(383,8855473083357954695207),(385,1504246261309063182),(390,1139544860908757149),(393,133055269994707),(394,1085491218744606873),(395,85768416796697),(397,220457719136328),(403,100952906644960378473758767),(405,846782120068758970748452814854),(411,75263971181234363581866067),(414,1040450275608510671),(415,1974350),(419,9335174031211086225629),(427,1035947225669755014),(429,134704738697353),(430,5132048863433349210006662137102540),(437,225331384385924658206408327174),(441,1504246261309030414),(444,3099395317538511470598),(445,8929282601297611768013),(452,995415378242396298),(455,9335169527061703041229),(473,963221926042033300959301853199),(475,1504246261309063238),(476,1504245711217672206),(477,4722803382616941117472),(478,12987016787981636993041),(479,1085497817425477848),(480,1914089222441615402),(482,123709622509772),(487,8855419053355559501905),(489,100953607963565375965708358),(495,21270163250965454835942610632910028832),(498,116562259992721),(504,11142617080943813640206),(516,34759827421229969580310534),(520,27506272503543844001349638),(521,604188189753744392773382275201),(523,34457559077345613054541842),(546,133605831155925),(549,138548934877277),(550,74054823978158554413744268),(553,299615645461932312132019552281),(554,576494840922431538),(555,4722911452513108901913),(556,4722911482202137542712),(567,12618694466434170249307),(571,12987052816778052313120),(587,1121528813466951794),(589,1117015867454570701),(592,28992077886),(597,27918336062),(598,28723642430),(599,28455206974),(600,35063091961364546388115530),(609,990912328102002771),(613,106390194929469433955590176),(615,9335151512112363962584),(616,4908922549542039583741427319242799),(619,1824026575072108616),(624,37480131907821365445066780),(630,986399382491603098),(641,7708172398800220013494626989596701),(643,123709555286161),(644,12322888955985366491143),(646,8080520683831147503784),(647,12013691014),(648,7140022271285145518106149774426129),(649,13577348635934797389872),(650,4243192539750364536882),(651,12765628834750780792858),(652,1540287703315832911),(658,133053592027315),(659,827016490278240978391219650574),(660,4722803380417380991008),(661,38689020838445948128845853),(662,1616826354845016102),(665,13892984976),(673,4612194984016132833342),(681,38689869460746876463071270),(690,75264635376620353927921863),(692,4722888963654916128830),(694,7674777890850002321486),(700,36272091640008665385730100),(702,1139547610493419733),(704,1139534415280013472),(717,123709823778973),(723,1139534415615697111),(724,4722803382616404246560),(725,12322888959833724805134),(726,4464634545523806371902),(727,130305953980587),(728,198094285300995605387404460046),(737,37783101309046415067316241),(739,4464548963385447268384),(746,1085495067303846033),(750,1135039063399309484),(782,136904768684149),(789,4612194984015730008106),(791,63145347830456800377835441619514777626),(795,1094498969097773234),(798,316950433453550337364362461209),(803,4722848401019082522671),(804,626472924403049032116258603184),(815,8634085150470546735193),(816,9187564039927376863448),(817,9335169527061702738093),(819,9298262511619103187123),(826,235851083300934),(828,4612194984014522073136),(836,136904298930380),(840,1116992769656299574),(854,15436898479),(856,126458200178759),(857,38689205305889983759122461),(864,213856219643910),(865,133605830877331),(866,87971467477131),(867,213308745809960),(868,213310893555784),(869,76473745587107379573063794),(870,224851335921670),(871,224853617901608),(872,1859759),(873,833265998635532440),(874,1135043461982617789),(875,4722645732437975711782),(876,3547451),(877,136355885326525),(878,3547409),(879,218256548134952),(881,4722830383871055749134),(882,255041945181199821217651351566),(885,3318049),(886,220455571390504),(887,216059672625224),(888,3187043),(889,7140022271288023457899419850735648),(890,76473745654671819813880009),(891,9335174031210079281335),(892,2353044268041280957057245622231069),(893,17531121683048928624328710),(894,218258695880776),(895,132506252378321),(898,38689426536200734379425806),(899,2744623),(900,87971266175115),(901,96218006110353),(902,542278793643060787966204633120),(903,1121520014622720153),(904,3285347),(905,6774904233079173723743311811403790),(906,702645114417979425),(907,1094477526070542490),(909,4722884429816101527578),(910,3547447),(911,123709823721632),(912,38690090848697359949873208),(915,13208332681418425950255),(917,136355885244595),(918,222656742391880),(920,76473745663681218024767700),(921,34155733486843123370377230),(922,2332732137901572505995236178280458),(923,1013428677374484683),(924,224306009833544),(928,3481935),(929,3514703),(931,4169401060405654708286),(932,96218006110347),(934,316947410622438421332469669935),(936,3514711),(939,3416411),(941,38690238436166247341850686),(942,3514715),(943,38689795660246588066226193),(944,626472924476804479913089728668),(945,100949254004974105169363023),(947,932356183070220359),(948,1058448728716075162),(949,103371644061172647422779471),(950,3023201),(951,986403780672577675),(953,2842959),(954,12322861933837510909966),(959,35063091988392191936053318),(960,1508763056686776390),(966,123705394077835),(974,37480832969660159670714408),(977,1103503417425625244),(978,3481969),(979,963870386017157263),(980,58491143595840572172175143684769849376),(982,136903694131305),(991,9298001285247925452954),(993,4722911475605067776056),(998,1053958323832209555),(999,38690238350584107506073629),(1001,8965964399368870273158),(1002,1837521980254421017),(1004,4868288383326301830103629057163326),(1006,1080981022584717456),(1008,73148646198809848877400102),(1009,316947410474810426097557692478),(1010,8965964399368870363290),(1012,12766200861180406939674),(1013,8486322008206566809616),(1015,1080977169931051089),(1020,9334894775043940892811),(1021,1139544860908814445),(1022,8929151952371149840465),(1024,8855473103705027756171),(1025,7895909108658951888924),(1026,9150548930945954291766),(1029,626471413208890032881357258924),(1034,8855401009271242760281),(1035,103372086837123639960862807),(1037,38689795628726339617931296),(1041,120407261847691),(1042,1135026963334570077),(1044,8486484144393913065499),(1045,38690090848697359413002288),(1046,9298240005718076661856),(1048,1134992874514653275),(1059,623997044361407791259945992392),(1063,747786514375139103323181146126),(1069,8265105217604838694970),(1089,235851150450758),(1092,134156728017106),(1097,9150666047630171045977),(1098,5132066197314019215469570044534936),(1099,1499160),(1100,123155504037921),(1111,103372086810108647520862296),(1114,94909975052706117683920943),(1117,9150620988537844391975),(1118,139100771582109),(1122,2170443156859309931684232843091982),(1123,100953939941868726341124143),(1124,109412398870107956041179215),(1125,1094495120471548102),(1126,95667176218673),(1127,12322934001327489499206),(1128,14832836817),(1130,118761685925959),(1131,120406858768467),(1132,5050891987919620723782104919621766),(1134,9150621011629736509529),(1135,9150666047626010296409),(1136,12617998483),(1137,3449209),(1138,14429536390),(1139,1761418),(1140,128658296430691),(1141,13577312604388730871887),(1142,66195588530440015264727179),(1143,13872496542763753201752),(1144,14020520895449146466411),(1145,23287824446),(1146,75264598429064819509657769),(1147,4464548965584940433470),(1148,316949223900415307494430392345),(1149,129205167079563),(1150,114852675792881974466011165),(1151,8929282592500579123370),(1152,25569525822),(1153,8486466127797655748697),(1154,3099395317540793450536),(1155,4722848400468722704410),(1156,3481959),(1157,1925166),(1158,616567590663134072626495529160),(1161,1094495670428688586),(1162,599230989209031176004224843936),(1163,1139534415280079048),(1164,599229175598801197092744413318),(1165,100954161410852665025503246),(1166,120960977592459),(1167,91277699689437103546294314),(1168,73450877460084016599351430),(1169,1094478076094898346),(1170,1540350927046377559),(1171,1974378),(1172,128457002338101540065689647),(1174,11142315338119512449038),(1175,1094477525801844870),(1176,1094498968694874259),(1177,4237642543515028428393852329292736487647207468),(1178,100949475365900790123339790),(1179,123709823844505),(1180,102261762416683),(1182,139104596893867),(1183,121504357154906),(1184,1013430323420307610),(1185,1139547611231568050),(1186,123709018415257),(1187,103914385932346),(1188,626468388938756412872705859722),(1189,102816619511955),(1190,1090000867967975594),(1192,3514721),(1193,1085491219751575712),(1194,3449143),(1197,3416379),(1199,76171182126839191989092411),(1201,1139534415280070816),(1202,1139534414675706009),(1203,139103322218696),(1204,73148683042805687247913099),(1205,3481903),(1206,113809252540550),(1208,1695790),(1210,133605831188693),(1212,120406926311558),(1213,14698111110),(1214,9298280542513307254996),(1216,3449175),(1218,88519075405915),(1220,3547439),(1222,2810191),(1223,8929210537655118815371),(1225,139103053766856),(1226,9150593984536427307062),(1228,3416445),(1229,113810192179339),(1230,113812004143243),(1231,102814740267142),(1232,87971266125870),(1233,11745247375),(1234,1139547611231617208),(1235,10268786822),(1237,842269349062525062),(1238,12550627462),(1240,9799065678),(1244,1139547611231699122),(1246,3383631),(1247,2892111),(1248,1139543211977187537),(1249,8855450582408893153424),(1251,76473745672688418151997656),(1252,9335174030110500782264),(1253,1139547611231748312),(1254,16644964481),(1255,8301989706252201984112),(1256,136355549806721),(1257,16644833409),(1261,76473524289237686672859340),(1262,990912328639307915),(1263,8929260079443331440723),(1265,133055537406035),(1268,8634085096041432768608),(1269,1135030266030686301),(1271,120960977576075),(1272,3449203),(1275,8634062630277010899082),(1276,13892731023),(1277,8486484158686758821927),(1280,5050894460773731803735195015110694),(1281,1139544861244612796),(1282,73146948904731627220058258),(1283,990912328303599755),(1284,8633918497494601515146),(1286,1918659564040838266886),(1287,32340684347767820887670790),(1288,136905573990569),(1290,3416435),(1292,91277847263391892178780174),(1293,118209782104202),(1294,1499274),(1295,37783101309053563100954672),(1296,13651153631026661179442),(1299,9298167940976341516444),(1300,120960977617083),(1301,11437445230550160171055),(1303,113643749955255696299327544),(1304,1139531116342124698),(1306,123709890977992),(1307,1117027414004408500),(1309,990912328974688403),(1310,3481963),(1311,11621966739224950030378),(1312,139104060407989),(1313,9335169527061367455956),(1314,109411771653779054783848495),(1315,3416427),(1317,139104060145781),(1318,1103514963975757970),(1319,1253514),(1320,35063092006408789468790858),(1322,1094498968359354550),(1323,1085491220020134095),(1324,14020088508102268911676),(1325,1094498968359362743),(1326,120410684481670),(1327,120960977551494),(1328,136349642858551),(1329,136905573990505),(1333,594281946330502151987611951146),(1334,13577366650333239574576),(1335,3449191),(1337,1085491220020101280),(1338,85770296074299),(1339,94018982756491),(1340,6288294749438710144521720117452838),(1341,11437260581316103290899),(1342,13208386729563971436582),(1343,38689574245281106435366974),(1344,4612122917624525439038),(1345,8634067138824709456076),(1346,130304812941480),(1348,133605831123122),(1349,8855450584058294812829),(1351,120409141239986),(1352,13356005721448725102666),(1353,38689205292383034577305632),(1356,32342381650910976496230442),(1357,76471457997153916479946886),(1360,13577312604388663763017),(1361,120407261945998),(1363,1099011915244781735),(1365,1842038771873669164),(1366,123709890822301),(1369,111829881547431942942285874),(1371,1058459725509836934),(1372,111611168899211),(1374,118761685926023),(1376,8486475169637500305608),(1378,1121520017039089872),(1381,130307229155533),(1382,75264487744112722557165768),(1383,13208413754460270772294),(1385,1121529913046130869),(1387,8966135536155247419546),(1388,111225898279992691517685777),(1389,1121530463808970968),(1391,1139547611231781084),(1393,1121523863249158325),(1394,1080992019110232231),(1395,123709823844509),(1396,12282118282),(1399,9298276039463033012434),(1400,75264118786712700272099528),(1401,1089998668676251814),(1402,1121530461929537689),(1403,1139544312226996437),(1405,1139544312227045589),(1408,74961702814824861019668632),(1409,1139544861982859464),(1410,9335151511563212128460),(1412,12013617286),(1413,103366643826845),(1415,26297235985448724523532298),(1417,14631510227),(1419,1499222),(1420,134156727500883),(1423,9150566911255912357917),(1424,120960976576539),(1425,9187573047126564462797),(1427,1508769654561849426),(1429,264950301641537240492568870991),(1434,27506272508047443628711954),(1435,11437499272096421175334),(1437,8634067138824709456011),(1439,284758853980834210783664201807),(1440,120960977551547),(1441,10403004550),(1442,120410617757883),(1443,111225787599529900205940815),(1445,103916265373864),(1446,76473745650166570851860680),(1447,9335174027361318961352),(1448,136903694680181),(1449,103366642786331),(1450,3039579),(1451,139103053611165),(1452,132503232192657),(1455,114852565094406983399596124),(1458,8929206035155875692742),(1459,1139544311555875029),(1460,936862535235256395),(1461,113259361722383),(1462,14161100934),(1464,129207382007947),(1466,76473192009122789901680778),(1469,73146911988722182323912850),(1470,8929066404872709161106),(1476,73148646126798443791212718),(1477,1085491220020125856),(1478,1089990971021205705),(1479,8929264583050610270409),(1480,599233709255209296722970951818),(1481,599233709292125307270466224332),(1482,1094477526137757862),(1484,297137346941367964621597106216),(1485,1139544862318362829),(1486,136905572950073),(1487,136903762043084),(1488,12987070831177098764368),(1489,136903761952921),(1491,9298280542513911234761),(1492,626472924366146514227314466984),(1493,616564265785070719723181252782),(1494,1139539913106481325),(1495,1139547609687875765),(1496,8929070911221921120426),(1497,1135044011537080521),(1500,1139540462862180509),(1501,1139539913106366621),(1503,1121523865061089449),(1504,1121523315305275561),(1505,1121523865061040297),(1506,13872496542763753201720),(1509,9335174031210750632136),(1510,8892393620597372199057),(1512,130306826453197),(1513,9335174031209609765079),(1514,2974049),(1516,986403230916870298),(1519,1013431426757615773),(1521,76473745663681217957617864),(1523,113809990828177),(1526,9335174029561080512725),(1527,9187564044322335940742),(1528,1540284404713799705),(1530,76473745636648624875774153),(1531,15089954596491553226758),(1532,9187568539678377894089),(1533,14161666191),(1534,1008927827197239452),(1536,63140926257734053179022696360545189960),(1537,1121529913046376658),(1538,73753441168080973772538068),(1540,851282596369686674),(1541,1008891537675518010),(1542,1121530463137759433),(1543,1094478076094660755),(1544,8929210537655454359691),(1545,1089990971155439762),(1546,1121514518809747640),(1547,9335169527061703000269),(1548,626472622208523650349258932396),(1550,80274080784518),(1551,1540294300586934359),(1552,12618090910408166268998),(1553,111225898316026437949849648),(1555,3394610784962907553862),(1557,9335174027911947329752),(1559,14698340507),(1560,9335174031760506552529),(1561,1139547610023592096),(1563,968375636791197848),(1564,1950092727270432806),(1566,9298276039463033053394),(1567,1121520016837714127),(1568,1135041812513890484),(1569,9298280542513306992820),(1571,102816485294234),(1572,1139531114798727325),(1573,981904030141407378),(1575,123707608768654),(1577,139102986313901),(1578,1121529913046163637),(1579,13355929156954645700650),(1580,103366643761299),(1581,10268852362),(1582,1103514961828012178),(1584,15975159617400802197518),(1588,842273747042099354),(1589,8966135548799832473746),(1590,75263897245622235187871888),(1591,114852675792886373519163437),(1593,1094498968963571890),(1594,1094498968963571893),(1595,73450582456316567458594962),(1596,8929066404873044705419),(1598,1612398074918617126),(1599,120407261823115),(1600,73450766923757856256327884),(1602,76473561110659443088392348),(1603,111829918476942290041921591),(1604,136905573081177),(1605,986402131471908998),(1606,1878064824006098994),(1608,38884584261767916257987845011056222267),(1609,9187577545776375971992),(1610,139102919409821),(1611,8966171583096624423118),(1612,79171347030041),(1613,117659959230603),(1614,101167352037514),(1615,1089992620221554834),(1616,38884361254312894697278548737881653409),(1617,8486511180284925698087),(1618,8302012228651271651488),(1619,1139531665762648237),(1620,7600743172038122463310),(1621,1049465171377447046),(1622,1040432681274458250),(1625,15705333967),(1629,13577366650333306880080),(1632,13577731441903123890273),(1633,120409141239978),(1634,14564311239),(1635,120409074057386),(1637,103366643761291),(1638,133055739748507),(1640,9335169527061367193780),(1643,9298276030114432434290),(1644,123153423212631),(1645,134156727500975),(1646,117655462436947),(1648,126458199138375),(1649,103365502779450),(1651,8265069165717538734161),(1652,124258908258418),(1655,995415378779332754),(1656,1892398),(1658,842273747645841542),(1659,12322906976431257542726),(1660,14429937819),(1666,8966104026349072146571),(1667,16175153379),(1668,1974499),(1669,73146911988722732079726738),(1671,1139547611231781052),(1674,1139513522210095274),(1675,842261101047562374),(1676,73446966471072129072193565),(1677,131947905556559),(1679,9298172442926029996188),(1680,134154512908402),(1683,128657558978707),(1684,1135028616763613340),(1685,123709286916241),(1689,12987016787981905813536),(1690,106390084321065885076029457),(1692,9187564045973885362352),(1693,74962293209714411527602344),(1695,1085491220020134100),(1697,132505379938449),(1698,8302021240249109840075),(1699,4908912642396202648349303235002568),(1700,13355929156955920621615),(1701,599229175598796675348692066443),(1702,1121524415823773900),(1703,9335151509361906786461),(1705,1117015863091470423),(1707,9298167934925336166493),(1708,1013428127618662560),(1711,100949106403997718168330257),(1712,128103306305670),(1713,76473745663669672883962008),(1714,13208386729564038815782),(1716,108202698242195238399959087),(1717,981899631557959818),(1718,9335065929424584671392),(1719,103371422700298190545748056),(1720,309519165923789313519502458912),(1721,972895731106586825),(1722,13355924648408021327914),(1723,131951059410991),(1727,842273747646120104),(1728,1135041812513841332),(1730,1058466323049701515),(1733,111225787599529898527817745),(1734,12618117945200271351833),(1735,8154424767462272884882),(1736,136903225057464),(1740,136901614297260),(1742,27717009470),(1744,9003105611335123452051),(1745,846779546028318867),(1746,8486430115490425069607),(1747,287236849716500806075570118703),(1748,1139547611231748280),(1749,131955220553809),(1750,102266795712559),(1751,1094502817254269129),(1752,1094495120404390089),(1753,134705208270977),(1754,12765583798204147130397),(1756,109412398870107956040917039),(1757,136351656902713),(1758,124806113878154),(1760,103366643679389),(1762,1053963823470985419),(1763,103366643761309),(1766,1914089222441812010),(1768,10537279627),(1769,1121528812863414441),(1770,1121530463808970936),(1772,1013428677307007121),(1773,8966135553199758000274),(1778,1121528813467697312),(1779,123708548259985),(1780,1139547611231649980),(1782,14314948153214964662301),(1784,1121520016233332893),(1785,109411956121223638827786285),(1786,950361788171845811),(1787,1139544311153205436),(1788,9150404799263593185330),(1789,139104060121269),(1790,309517351981630540618521722909),(1792,76473745650166568704188588),(1793,103916131229862),(1794,1121520017038999712),(1795,9298140851200600817696),(1796,76169226524246856866955418),(1797,136345952133207),(1800,108202661326189092844003375),(1802,9298262516566905512115),(1804,83569393999959),(1806,75264635291046463315312792),(1807,76473745663672971553325268),(1808,9335174031209408135340),(1809,139100906021032),(1812,91281500088015305449005094),(1815,73148092724462484783751307),(1816,136904768684089),(1817,1974318),(1820,1121528813870317752),(1821,1139547609419653304),(1822,9187564034979037544632),(1823,9335174031210683146397),(1825,1121529912375025817),(1826,1121530463137374361),(1827,9003105606937009922230),(1828,1824007880823758854),(1829,132503030833168),(1831,108203104088588605979025455),(1832,139104060407869),(1833,1094498966950027442),(1837,1085497266528452713),(1838,118205620953177),(1839,86321461862534),(1840,8486186877131357364311),(1841,9298122867041077305433),(1843,34760565381073157921366066),(1844,73148720008353628869181578),(1846,8929075414271926919334),(1847,8892344074405005230233),(1848,1085491220019675289),(1849,8486484108109022879815),(1851,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e400680b30df5 0xd428a85a505aa 0x15041968b3f0ac2 0x24243a088b70a4e) (w 0xb1450a874f147a 0x103c11b874b0eae 0x2cfc436400d86e2 0x17bc066800d0bfa)) (q (w 0x103c10a84630082 0x121443380c110e6 0x3604e8063139a 0xd60b88d2b0a75) (w 0xc9a060c09d10e1 0x104060c0c1006a 0x2e4246832309f2 0x1d04006883301e2))) (q (q (w 0x103c23182370e9e 0x18c4e6848510ce 0x302066c371013a 0x14fc2cf87950e86) (w 0x21cc56f8e1f0b6e 0x13e42428041019a 0x2e44e6848d0646 0x128c0788063013a)) (q (w 0x36006883306e2 0x121448a81510359 0x2734246832309f2 0x3c4031809d0172) (w 0x1214189800d10d2 0x27403189cd091a 0x1a142b1854a8183 0x1d84145828d1372)))) (q (q (q (w 0x130409e8651025a 0x2b7c1d28c33073e 0x123419184f91bd2 0x18c04e80b9139a) (w 0x3443480c101e2 0x179c436400d8b2e 0x2dac1ec80730183 0x17ac01a88330fda)) (q (w 0x21c443384630082 0x2b7c1bd886910e6 0x121407884f90b9a 0x2e44e6848d0646) (w 0x274071800d10de 0x5d429c400d80c6 0x2634113406389fa 0x27612c885680e7))) (q (q (w 0x2e602086af1c51 0x8a427381510a71 0x6f2066c0f1001a 0x3bc1c582c900a2) (w 0x1a0c2f589a30cba 0x3402084211b22 0xc4c1af839b01e2 0xd7c4e587dd02de)) (q (w 0x14e40b8839b0806 0x273400685350082 0x8a427380cd097e 0x1f7418940f981e2) (w 0xe6c201835f1396 0x5c402089cd0a6a 0x3407884e70a72 0x27442140fb8452))))) (q (q (q (q (w 0x3bc313827305de 0x1084341863b0cba 0x74439e8a1501f6 0x23345b585b10606) (w 0x12fc20280f91066 0xd7c4e58873019a 0x1abc1b4839b0806 0xf2c43889cd0082)) (q (w 0x139c29c81710a6a 0x276114800d01e2 0x14e404e81510981 0x8a400680f109ce) (w 0x1d0467b886e813b 0xb641028723129a 0x290435382f10622 0x215c087825901e2))) (q (q (w 0x5ac40f83cb10d2 0x2b2c5b2832510e6 0x1f7404e8b8d0646 0x14d4020853902e2) (w 0xa72066c00d0452 0x101456085671c62 0x1cf438e8a150c4e 0x2dac48540f98e8a)) (q (w 0x10467b837310de 0x23340e8822081f7 0x1abc2f5894d1066 0x8c050413b8082) (w 0x23345b58a6b141e 0x21c402086af1066 0x21bc3f6809d10d2 0xd0c002842c8047)))) (q (q (q (w 0x4ec01185ef15e2 0x262436e825b049e 0x6bc07d874501f2 0x1a9c31d8309030e) (w 0x2b2c0668baf0d42 0x2e345b28323064a 0x201c6b187dd10e6 0xf2c0ad816f02e2)) (q (w 0x3c435785350a72 0x21c4114800d0082 0x210c4e6809d10d2 0xdc42a081f28047) (w 0x291c537813b10de 0x1d1439e873f1312 0xf64341869901f6 0x21b43f6832506b2))) (q (q (w 0x2e3c283887316ca 0x3c44b384f50016 0x21c4114800d0082 0x2864e6809d10d2) (w 0x8e05080ef0045 0x2861aa80eb0681 0x1a9c33e83091cd9 0x15bc14181870d42)) (q (w 0x179c2a7800d1782 0x1c1c18140cd81e2 0x20cc4668b6b0172 0xdc406681890346) (w 0xf6402085e710de 0x150459340cd8fda 0x3ea07cc40f0ec6 0x1fb41ec813b0e0e)))))) (q (q (q (q (q (w 0x3e43d6818c8277 0x1ac409d886f0ec6 0x2734006804110da 0x103c43887ed07b2) (w 0x21a4011886710e6 0x284066413b813a 0x273400680410a6a 0x27443488710452)) (q (w 0x1545b58cf08143 0x21bc05084c700ab 0x1fb41ec80410bce 0x219c439840f10e2) (w 0x21ba050c09d10d2 0x15602085e700aa 0x152066cb55190d 0x21c43f683d9098e))) (q (q (w 0x15604e8869081e 0x1d5c17781070fd1 0x23140e8873d10ae 0x14945b58a6b0606) (w 0x1a9c2f78833119a 0x1fb41ec80410d5e 0x179c437837110e2 0x103c04e886901e2)) (q (w 0x274434887300aa 0x8c433813b0142 0x6042f385d880ab 0x215c4d682ea8143) (w 0x15bc46281a5054a 0x2334437854f16d6 0x61c2f785cf1066 0x197434d80a10592)))) (q (q (q (w 0x161c1aa8d910d06 0x14d429c840302de 0x273402080f10d5e 0x1fb41ec809d10d2) (w 0x341148acb10e2 0x259c34c8c0c8143 0x273400680f10142 0x155430340a18452)) (q (w 0x20cc46680b90c46 0x17ac4c48a150f42 0x21bc3a2873d137a 0xf6431d80f901f6) (w 0x2e62db840f0fda 0x17ac3d088cd0c0d 0x2cac07d886f137a 0x15c41af8535098e))) (q (q (w 0x1ac419180b90d06 0x2b2c0508bed10da 0x21cc20780550b6e 0x2734006804101e2) (w 0x219c04e88690452 0x21c43f683d90046 0x3ec29f878080ab 0x2fb443686b11c3e)) (q (w 0xf6404e88690082 0x272c2b888710fda 0x28607889cd001a 0x259c5a68acb1605) (w 0x194405085e70b0e 0x3407880551396 0x8e0118229139a 0x1560b885070b01))))) (q (q (q (q (w 0x3c400682290046 0xedc3b981528047 0x1d1205cc32d081e 0x20cc1db81931872) (w 0x17ac1928843055e 0x219c5b280ef182a 0x1abc30d842d0172 0x1fb41ec8869139a)) (q (w 0xda4438800d00aa 0x8a427a8967098e 0xe2400380f11b8a 0x2e60118041013a) (w 0x2e4439800b0141 0x15404e80410aa2 0x304078800d0452 0x8c04e80411b8a))) (q (q (w 0xcdc03983d28143 0xda45c688670d62 0x2741c385e70a9a 0xe6c191835f1396) (w 0x15402087dd0046 0x3411480a10a6a 0x2b9a011c0f1139a 0x64c53e409d89fa)) (q (w 0x178439f886d14de 0x1542ef8927118e 0x20cc006804101e2 0xabc29640a18bca) (w 0x64c2a08c150ac2 0x21bc2f0886d1582 0xc9435788330082 0x2e62ef800d08c2)))) (q (q (q (w 0x3bc42180a113a6 0x17944338461064a 0x103c2028023001a 0x3ee17386828143) (w 0x254c2c0413b95b6 0x210c2f280b8827b 0x194444440b981de 0x231a0c6c0f110e6)) (q (w 0x104144813f0ee6 0x3401189d3027a 0x21bc1b8883301e2 0xa744948718827f) (w 0x215c52d88431b76 0x152c31c824b027e 0x1abc2f288330bbe 0x131c09e816f00aa))) (q (q (w 0x219c2f0886d065a 0x3c457d8d3f0016 0x128c4e98023001a 0x2840c688730082) (w 0x35209fc023080a 0x113c31a80bd0516 0x301206ac4f50cae 0x77422884a30aa2)) (q (w 0x172c06a8d3f0d32 0x21cc04e813d02de 0x3c409f800d13a6 0x8c20280a1031a) (w 0x219c00583be81ab 0x274c439813f01aa 0x10425180a1031a 0x2862028023001a))))))) (q (q (q (q (q (q (w 0x14d41cd85df1505 0x274c43484e70976 0x356006804101e2 0x3443484e70cc1) (w 0x101405080d501e2 0x28fc0d9413f8046 0x76c39886a710e6 0x21bc43683210ba2)) (q (w 0x1042ef85e11506 0x41c25d8369001a 0x20cc42b80f1097e 0x31b20d1ca290bca) (w 0x12c10981590482 0x12dc1c58051008a 0x11461784c4808b 0xabc2688dd3030e))) (q (q (w 0x1a2c419865d0d3a 0x17842ef85e50d06 0x13bc33585f50082 0x264c2c589cb09e6) (w 0x215c078800d0346 0x36cc6fd868c808b 0x21a20d2c00d01e2 0x28406a813f008a)) (q (w 0x27da0e0c023080a 0xc24661805103d2 0x342a0e1c12d098a 0x27da0e5c00700a2) (w 0x61c6e981cb0bbe 0x70409684c50386 0x162c4e58041034a 0x4fc43481a31326)))) (q (q (q (w 0x101405080d5001a 0x162c61580f10046 0x4fc43481a31326 0x3c420280a101aa) (w 0x1bd2050c023001a 0x11407889d3001a 0x274c01181a31326 0x4fe262812d01e2)) (q (w 0x61a0e0c5df0045 0x1040e181cb1ba6 0x344c9858b1396 0x274c0d184b701e2) (w 0x264c2c581a5008a 0x68c27781c10716 0x104078802313a6 0x264c2c58c2b027e))) (q (q (w 0x8c00680f10346 0x1504528404593a6 0x1784341886d0c76 0x272c439886f0b6e) (w 0x172c1b489d3001a 0x34341413f81e2 0x369c41941a393a6 0x215c2f2886d1086)) (q (w 0x61c5a085e11ba6 0x68c31d865d0d32 0x344e58873027e 0x21bc2e985b713a6) (w 0x8c30680f10b96 0xf439a413f8142 0xb5c2ae85a50166 0x1b644848a3d0366))))) (q (q (q (q (w 0x188c0ed87b70f66 0x15040fa88571066 0x61c17883090bca 0x1a9c439863b10de) (w 0x21b45cd85df1482 0x16145a7899317c6 0x274c2b8858b0b1a 0x50441940b381e2)) (q (w 0x82443686190bca 0x13bc2ea86a70bc2 0x30da0a0c0f1063a 0x177c5c9868b01be) (w 0x69400689cb0082 0x5045a7831f0302 0x10aa0a0c9d301e2 0xabc26880c501de))) (q (q (w 0x177c2f2868b1066 0x272c33585f50bc2 0x68e07889d3001a 0x6ce078885709d6) (w 0x6cc350865b0345 0x11409f80b310ae 0x3c44e980230142 0x1f3462e8a088367)) (q (w 0x374c0e585df0bca 0x1a840a08b41030e 0x2cc0d2800d1396 0x4fc01180a1008a) (w 0x6cc09689d301e2 0x374c3fc8a1a8283 0x1f345c4869d140a 0x177c2f286830d16)))) (q (q (q (w 0x4b40a084eb1396 0x11409f80b30366 0x284011800d01e2 0x282442b404593a6) (w 0x32c2f285df0346 0x10f4666842d000e 0x3c44e9800d1396 0x1f340d188568167)) (q (w 0x1794350865b085a 0x274c00689cb0bbe 0x11401180b301e2 0x4fe6a384268167) (w 0x3c456f86a10cb6 0x162c022800d0082 0x274c01180b30b0a 0x2c6848e1e8283))) (q (q (w 0x16140a0843d027e 0x10407880b30b16 0x1144e98023001a 0x3c420989a48167) (w 0x392209fc9d3001a 0x1eec2ad82c50662 0x1e543278a6f0eba 0x15042cf8a510f22)) (q (w 0x2ebc42b813f10e6 0x10c432d843d04ee 0xc8c0c3886d0a96 0x15c42c5858d0b0a) (w 0x19ac01180f10d1e 0x4fe437837113a6 0xdc42a0861d14a1 0x274c00689cb10e6)))))) (q (q (q (q (q (w 0x4fc0ee814181e2 0x174c2e885cb10de 0x8c07880b30b6e 0x2ce02288690142) (w 0x1dfa09fc5e10045 0x61c19682091cb6 0x1a8452088670c76 0x28407880b90d4e)) (q (w 0x21b42ef886f0a82 0x274c059818d027e 0x18ec07c41a38046 0x3e605c86a110ce) (w 0x21a407881a30796 0x4fc2ef886f10da 0x1144e980b3031a 0x3e407841a38046))) (q (q (w 0x177c437886d10d2 0x274c059818d027e 0x186207cc023008a 0x163407c83cb1786) (w 0x8c4e9800d0346 0x18ec531821881f3 0x131c05c84b110ce 0x21bc1b8854101f2)) (q (w 0x21a4050800d0bbe 0x2cc0c6813f10da 0x2e6011804513a6 0x156c196813b10cd) (w 0x15c431d879114de 0x15040a08a510b3e 0x16dc2e5886f06e2 0x63409f886d0172)))) (q (q (q (w 0x274c02288690166 0x8c006804101e2 0x185c48b40458142 0x30ac69f40b38b16) (w 0x3c400680230166 0x114059857d008a 0x2ce078800d0046 0x12c205cc57d1a7d)) (q (w 0x2842a0886906e2 0x139c2638023092e 0x21b4078863b008a 0x11405c85df10de) (w 0x1a0c078800d0046 0x2e601185e1001a 0x2e44e3858b1605 0x3401180450166))) (q (q (w 0x54417740b381e2 0x2a6431481d10496 0x21b4648854110ae 0x15404e85e10bca) (w 0x8c022800d027a 0x54c3ac89f101e2 0x131c050886f06e2 0x2e643480230bbe)) (q (w 0x133a07cc60f0d41 0x3401180450172 0x2b0443340b981e2 0xf2c1fb843f0ec6) (w 0x1ecc29a8d3f0e82 0x15042588623098e 0x177c436886f06e2 0x21a405c863b0bc2))))) (q (q (q (q (w 0x284011800d0082 0x10fc07c40b9808a 0x139c06a85351a7e 0x8c05980b90946) (w 0x2ce02280f1001a 0x219c3b1832d00e5 0xf2c64b8b6710d2 0x28402085351a7e)) (q (w 0x114078800d0046 0x21bc43680b310e6 0x309a006c13f0a96 0x2c1b88867065a) (w 0x3426384e710d2 0x3c4050804110de 0x21b40598873008a 0x3601185df027e))) (q (q (w 0x2ee2011cc2b0c31 0xf2c18140418ba6 0x3600680e2808b 0x2102039c1290ff1) (w 0x286427885f0dc6 0x1a92059c40f0289 0x103c11340b99326 0x38e00685a881ab)) (q (w 0x3c631289f1034d 0x346207cc1c70b21 0x34255413f89aa 0x12b20a2c7570283) (w 0x3422a418d801a 0x69648086928347 0x6320d9c00d0ad1 0x1c4c18141c18ea2)))) (q (q (q (w 0x72e64684aa8387 0x1d0425741d5881e 0x7d61bf84c483e7 0x2ea0fcc3c1095d) (w 0xdc43ba41ff8fba 0x88600683ba8433 0x1a2a114c28d15c5 0x12ba117c683051e)) (q (w 0x1adc0d2425d947a 0x36c68b41a58b72 0x29e213bc0d902da 0x2692141c9890e3a) (w 0x5bc4b242899746 0xa3e00686e2851b 0x5ca065c0cb04e5 0x379c4b342c587c2))) (q (q (w 0xf5408e42c982ee 0xb5e0068d9c85ab 0x38e216cc1851c01 0x7e2189cdd51882) (w 0x31c6c741f986e2 0x1282193c2eb0c72 0x394c0a34337801a 0x99c0c285df1a12)) (q (w 0x99e4f187e8828f 0x1ce21a0cacf10d9 0x21321a1c46508d2 0xd9e42a86bb145e) (w 0x16a21bdc1f30ec5 0x14a21bfc6b909ba 0x220c256438b801a 0x340d34393865a)))))))) (q (q (q (q (q (q (q (w 0x151c0ca8560874b 0x97612e85a4875f 0xefe47d81ef16f5 0x191a1e0c00d04b9) (w 0x96416e43d3801a 0xf8e00686d685bb 0x27da015c02b0c11 0x4be003812f0f9a)) (q (w 0x1c7a1ffca8b07fd 0xc2c6e3440182d6 0x10861858b0a8827 0x114a213c1ef1995) (w 0x289c262443187aa 0x1504078444f8982 0x114e1ea867881e3 0x220443f8ab310f1))) (q (q (w 0xe4a22ac87b110a 0x27a44544495801a 0x127e70a8e1c892f 0x3604215843b0d0d) (w 0x12de23687e68963 0x26041dd88d7046d 0x5d470244bb834e 0x352267caad0522)) (q (w 0xe8403340d5865a 0x258c61f8c3280cf 0x7c61f8bec8743 0x1456492886689a3) (w 0xc24653452590e6 0x61c4b38b4d0a4f 0x14b657985890b0e 0x23fa293c4f90a4d)))) (q (q (q (w 0x3ac67a439b8736 0x17441fa86188a5f 0xd8c082835b005e 0x15c44f402f839e) (w 0x113433340579146 0x111c0a641059c2a 0x35c0b5849d093e 0x3bc134830700ba)) (q (w 0x162c297812901ba 0x9ac621858d030e 0xe1a06bc263054e 0x14c5ac80a907de) (w 0xeea029c15502f2 0x69c4c088af0e2a 0x3425f8d570002 0x12fc02940a5814a))) (q (q (w 0x110c6658209014a 0x12c40948321091a 0xc06e8d6104d2 0x14bc0f385df01de) (w 0x98c621858d030e 0x35c231826b054e 0x20ec733883680a7 0x35e41f8835107a)) (q (w 0x73e3fb83930fe1 0x219c1c989df046d 0x69c4c089f108aa 0xaa42f1835b8002) (w 0x118c0068323093a 0x14c10682ec8553 0x4a406e824b0552 0x3bc2c582690962))))) (q (q (q (q (w 0x61c29781e70bbe 0x98c1898c430b1a 0x562029c26b054e 0x4a470442a9807e) (w 0x16340c3852f03ce 0xa9c13582631886 0xd8e73188b28627 0x46ce87d10d2a)) (q (w 0xc4c17682f1014a 0xaa40ac802113d6 0x9a4258812902f2 0x3bc00180dd1ac2) (w 0x61c29781e7001a 0x9ac1318c430b1a 0x14c3438e150c76 0x1740824021854e))) (q (q (w 0x184c05440a5860e 0x35845ac807b00b2 0x98c0c3800301ba 0x843098534820b) (w 0x1a1c70a80a5020a 0x310c2c6818700a6 0x4a4153826304d6 0x341ad40218a5e)) (q (w 0x331457985df1452 0xbb420987a30bc6 0x73a029c46301de 0x178c22a40a580ea) (w 0x27c44c4821f014a 0x35c00081a70942 0xb7c0f785e11232 0x8b4121805303a2)))) (q (q (q (w 0x1a14231802f149a 0x6042c68dd3001a 0x3bc094802100e6 0x9a4135824b0bca) (w 0x14bc00182ab054e 0x3400084ac8043 0x22b2029c751005f 0x220c01740a5902a)) (q (w 0x310c209817881af 0x15a082c1c7047e 0x21ea02bc627081e 0x118c5a841cf8ed6) (w 0x1d444f885250c4e 0x21a4207802f034e 0x34439800110ce 0x3bc153826b0496))) (q (q (w 0x28a451a849e847f 0x1cc62184b10b0e 0x98c134880111b2 0x8400182ab054e) (w 0x4a44b4854f01ba 0x9ac0778c11131e 0x412154c52f047e 0x23b410481870436)) (q (w 0x564608837d0552 0x246416f8d4b131e 0x374094823f12d2 0x98c134826b01de) (w 0x842978003054e 0x41621f842c8043 0x38ea10dcc130d0e 0x339c456423f891a)))))) (q (q (q (q (q (w 0xf5412842638fde 0xf641b94269814a 0x296c0628dda8553 0xd3c30142df84d6) (w 0x11b410843138696 0x14400a815886b7 0xd5e22e8356802b 0x238200cc00d0031)) (q (w 0x22102c94b040a 0x36f452d438791c2 0x1c4a580c5040a 0x1efc0948ae8840b) (w 0x9ac0c28309060e 0x2a9c0d443ef840a 0x60c1498e0319b6 0x23ec02480148527))) (q (q (w 0x219200ac71704d6 0x5400444138bda 0x3bc1498413133e 0xfbc102826b01d6) (w 0x3dc0758386802b 0x3ac5a14015802a 0xbac174804d0527 0x21cc5598868809b)) (q (w 0xe1e437886d10ce 0x21ca0d3c1a713e2 0x34437886d01e2 0x139c1e28d3e81e3) (w 0x104e23588ee87df 0x144582872b05dd 0x139c25f84c1140e 0x196c05c44478262)))) (q (q (q (w 0x11ac08f40b9863e 0x115601082ac889b 0x18c20cec19d0582 0x17940a3445d8ca2) (w 0x127619089da828f 0x27ba24fc4ef182d 0x13f42cd44b189ca 0x149618c891e89cb)) (q (w 0xb52162c6bf0589 0x277459d42d58d7e 0x14c626a8dfc8a5f 0x1f822a6c0071291) (w 0xc7c48645678002 0x160603788c48afb 0x12822c1c6b50c79 0x1adc3ad45858002))) (q (q (w 0x165635c87ce8b23 0xc9a2cdc6bb1055 0xc7c1ff43278c6e 0xefe00383be87ff) (w 0x37e2078c00101e1 0x403445a5801a 0xb606e802c80d3 0x37622d4cca1151d)) (q (w 0x5c42f6801d06ae 0x16c61f680850792 0x17b42b78cc5177d 0xd5a2b7c589033e) (w 0x1aec3904357803a 0x159e00685668b6b 0x2ea218cc3190e09 0x4c471745c1857a))))) (q (q (q (q (w 0x175635f881a8b97 0x16921ffc32107fd 0x16242a545a58002 0x18ec58c82368baf) (w 0x17be17c8c6e8bb3 0x222a1f7c41907dd 0x70e0e183731ce6 0x14a4731837f1005)) (q (w 0x17e60f989348bef 0x72c50a805713bd 0x398c266880c80af 0x114408e817308da) (w 0x159632985648bfb 0x1f4a303c2b708b1 0x9bc31c460b8616 0x2a1456f44238846))) (q (q (w 0x10c4438460f9bd2 0x21944368875100e 0x83c56f443190d6 0x196418646119bd2) (w 0x184e1968114861b 0x185e2608c9f0989 0xfb42d88ca51bb1 0xae415d461d9a3e)) (q (w 0x157a15cc47508fa 0x1ac30083c9064a 0xf2c18c85250326 0x210c6dd8a2a8577) (w 0x14a223ac00101de 0x3416e416382c6 0x180668d81a088fb 0x21aa311c405046d)))) (q (q (q (w 0x1a24345416182c2 0xe145a184be8c4f 0x18de489841f157a 0x2d5c19185d10d4d) (w 0x3dc0f889228ba3 0x48e09189408c73 0x133e6f883f9099d 0xffe69583fd07fd)) (q (w 0x13f4031871f0449 0xf141f683fe80c7 0x307a112c2911ab2 0x20141b343ff8382) (w 0x1d411a86e486cf 0x21b461188748c7b 0x29fa327c00d10e2 0x13d46a64655801a))) (q (q (w 0x196e629865989f2 0x42078a4b0ad1 0x15a6104820b001a 0x41c41482ed10bd) (w 0x15a42a0800d012e 0x131c10182090002 0x196c62984e709fa 0x197600680968ad3)) (q (w 0x21ea2b4c56910dd 0x36742f887a115b2 0x141c3f9800d048e 0x162c4508571045a) (w 0x314c273856912ce 0x3425745698002 0x1d8c28387fc8cc3 0x230c1d886610e82))))))) (q (q (q (q (q (q (w 0x199e62984e71146 0x22142f88507048d 0x22fc62989670cce 0x8241058d0f1172) (w 0x259c2c585690002 0x219a123cc530cb6 0x259c1ac824716ca 0x8241058d0f09ea)) (q (w 0x1be2123cc5309ce 0x21644108845081e 0x34295456990f6 0x207442488410a57) (w 0x35a448486608cb7 0x217c06681528ccf 0x196c333889d13be 0x214a066cdad0ad2))) (q (q (w 0x33445c88850cce 0x9d443388331b5a 0x39a42f48b65084e 0x259c2c383590bd6) (w 0x1a8c1b4863b0cfa 0x6142b88247129a 0x13f426382030302 0x82c68784f909ea)) (q (w 0x33662984e70412 0x82c123cd0f10e5 0x13f440f42758412 0x43c04b435998a6) (w 0xd64434806f098e 0x314c2738275001a 0x314c273886880df 0x3440838ce286b3)))) (q (q (q (w 0xd64207800d0002 0x82462984c70406 0x1be433827500de 0x1544a2802d045d) (w 0x259c1aa8339066a 0x343c066806f16ca 0x13d4104820b0302 0x1a8a016cc5309ce)) (q (w 0x314c27a802d0cca 0x1be0c2820b0412 0x17b407c80a30a65 0x7c6b685e3066a) (w 0x13d44b3806f0016 0xb462984e709f2 0x12bc3a083b880df 0x3361b883028147))) (q (q (w 0x3461968541159d 0x284207cc5b91975 0x23cc13342038ca2 0x76c0fd4267801a) (w 0x21ec0ea888484eb 0x28f42cf41d590f2 0x21a44378371095e 0x841744339801a)) (q (w 0xc24353820706ab 0x17b402a87dc86b3 0xba4125863b01e2 0x1a9c2e98bad040e) (w 0x28dc29a86650612 0xd660c282cb06b2 0xba4125800d034d 0x139c2f682070612))))) (q (q (q (q (w 0x69e077800106b2 0x18ec026824b01e1 0x17b418481a70d46 0x109c734404d8bd2) (w 0xc2429385cf03d2 0xd520d3c35909ce 0x61466885f303c6 0xd5602681a70612)) (q (w 0x17cc15581570455 0x2272155c2ed05d2 0x229444f888b01a2 0x82c10382aa8a67) (w 0x1340d3830906aa 0xaae1e28b8e8417 0x24f4125863b03a9 0x25c08382ed05d6))) (q (q (w 0x22144b382ab10f2 0xc24293800110f6 0x72a0eac4e7098e 0x4207809716a6) (w 0x18ec00684c70612 0x23ca175c86706b2 0x3444885170002 0xcec29682cc86ab)) (q (w 0x32b400482a5057e 0x41c1aa809700e6 0x24f41748c5905da 0xc240c0818505d6) (w 0x69c10581d5098e 0xd644b3800d009a 0x146c347893f10e6 0xaac4b3404d86b2)))) (q (q (q (w 0x139c293820b009a 0x1bfc69c404d86b2 0x1a2401684f512ce 0xd6402686630ba6) (w 0x382016c3090a4e 0x81410380091a1e 0xc24016892301ee 0x1fb46bb8d8a805b)) (q (w 0x186c5d3404d90e2 0x76403b8318812f 0xe441cc859e81c3 0x26941018b4a81ef) (w 0x13fc6fb41a79bd2 0x766723868683ab 0x81e403831710d5 0x18446f486f70621))) (q (q (w 0x11ac294420b84ca 0xa960ed852484cb 0x7ca155c7430771 0x49c0fa41f3801a) (w 0x21944d88425024f 0x3467080a283eb 0x239c2f380a38002 0x25ec21284c506d2)) (q (w 0x1ac03f807b0012 0xb362ef8870857f 0x4433800d0bf2 0xafc3f6806b0182) (w 0x341447340c183ea 0x306060801712f6 0x69a0facde71469 0xdc405141a78c22)))))) (q (q (q (q (q (w 0xde215fc86910de 0x102c6ba803b0662 0xee407b834b082a 0x33453f85410a2e) (w 0x12bc51e874106e2 0xa8201dc4ad0eba 0x15742a3877b1556 0x128438e84af1212)) (q (w 0xfb41f58d7681ef 0xc462b98e4e85d7 0xc5e23580010b8d 0x99219dc0df10cd) (w 0xf5c0b14265801a 0x21c46bb8a6c82c7 0x15e02b84aa86ab 0xd66001800515d1))) (q (q (w 0x16121c8c751046d 0xef44384399801a 0x49a1dec86b0fda 0x1c240b04127818a) (w 0x1304412440b82b6 0x30f455e4415898e 0x302436d863489eb 0x149603a80cc89ff)) (q (w 0x2b02293c4850a79 0x39c4bc452d9ae6 0x107c0d6854781da 0xc8c2b28460835b) (w 0x39844544565973e 0x16160b8870a8ad3 0x212c40788f91161 0x8960ba82248b3f)))) (q (q (q (w 0x18c0a780611015 0x13f429d82911a56 0x834009861880c3 0x28d47384013841e) (w 0x174c3534063862a 0xf4439c414f8612 0x1f541dd85290992 0x83625689510996)) (q (w 0xa46196846b0421 0x1d221ddc5af0d4d 0xadc15044c9822e 0xdfe1ea837e8997) (w 0x7ea1eac4710421 0x12941db41fb801a 0x7ce0f98cf6894b 0x1302294c00d0f85))) (q (q (w 0x1d442ec45af89ce 0x219c238802f08b2 0x201c000800d01de 0x3322e3c2a7055e) (w 0x171c43a40cd87b2 0x1e34226886a8b8f 0xbc083813712a2 0x3443789070c8e)) (q (w 0x4d432345d990ae 0x179c43785d9120e 0x33c40068dd1103e 0x1766077886710ae) (w 0x88c00880b5032d 0x1d444c48211046e 0x76c483802f0942 0xa542f38b6b10de))))) (q (q (q (q (w 0x33c42a88001001a 0x17b44338857035e 0x201c23880330bb2 0xab412580ef10ce) (w 0x21d42e38b95193a 0x18ac4384011833e 0x36a443b853f0bc2 0x21bc0ed82c10b12)) (q (w 0x23d442b856f0a92 0x4667881810022 0x21aa0cbc47101ad 0x1e3440f815b06fe) (w 0x40268dd10e12 0x11c444b41af90e2 0x21dc039856f10ea 0x219467885e1035e))) (q (q (w 0x3321bfc003135a 0x1e3443487ed16d6 0x26b44378865088e 0xb52066c8710006) (w 0x251c066886b0816 0x60c0c0856f1832 0x21c40d7887700e6 0x1d0c3b288650bc2)) (q (w 0xc4d682cf005e 0x33c46ce87a106fe 0x153c433800d0002 0x43c40f40cd90de) (w 0xdfe6bb892c835f 0x43c133440b96d6 0xb52223c00110d2 0x5b4435880708da)))) (q (q (q (w 0x4ac411878d02b6 0x102c6e8881f088e 0x33442b85e110e2 0x367425087651312) (w 0x33c4000800d10ce 0xbb2066c86f10ca 0xda40e884c111e2 0x102e2dc8a910b42)) (q (w 0x1bf412a840d0c51 0x1e743cc879b0d82 0x7f40db85fb0b92 0x1b5c1a78039001e) (w 0x12844c48d650446 0x12ac50a84af1212 0x3e2a0825d072a 0x14b212ac0010b59))) (q (q (w 0x295c29a8d3f0836 0x69c32c89ca84bb 0x10362a088c8869f 0xeda0a2c1450a2d) (w 0x89c23485230822 0x1d443a1832d0726 0x148c2d58079095a 0x6821c9c4ad0e86)) (q (w 0xebc2084447894a 0x1bc41d983b906e2 0xf441e685210d92 0x1d744a88909088e) (w 0x103c000802f095e 0x21ca1d7c32d080e 0x2c840e543b398e6 0x22c216ec25905ba))))))))) (q (q (q (q (q (q (q (q (w 0xf464e887ff0a22 0x1fd4456863d10f9 0x98c41c88a91096 0x22b42b9859e880f) (w 0x27444588ca31152 0x111e35e811c8823 0x103c40684711149 0x37c2113c211044e)) (q (w 0x2e2a250c4f70dfe 0x39ba252c13d0b4e 0x12ae18a813d12ce 0x12b646585e30015) (w 0x12fa257c32516d1 0x1884674451189ce 0xe42290c4050a7e 0x250c4394523880a))) (q (q (w 0x15260058ade8a5b 0x18f22b7c12b0e91 0x1c7419b459f87b2 0x215a2d5c2a30b4f) (w 0xd0443845ad92be 0x171e59a83028683 0x17263f580751b49 0x21ca20fc41f10e5)) (q (w 0x18c443945d98c66 0x188649788728bd7 0x9ca2a7c61b0a9d 0x186c21642738c36) (w 0x476006811c885b 0x21ca08fc00d023d 0x195c43946318ca2 0x18d600686708c67)))) (q (q (q (w 0x21ca31ec00d0ce5 0x1074439441b8836 0x10ae30d842a883b 0x21ca217c61b085d) (w 0x18b44394425884a 0x182600686088c5b 0x1a5a301c00d0c05 0x343024647801a)) (q (w 0x194600686928c0b 0x6820b9c00d02e5 0x3434a41a1801a 0x9ae13588728caf) (w 0x21ca329c65310e5 0x9b4439426f84de 0x196630d8a4c84db 0x2a4a32dc61b146d))) (q (q (w 0x186c4be4665801a 0x19be52d88728ccf 0x21ca338caef10e5 0x3422b467395be) (w 0x19de57d887288af 0x21ca24ec49d10e5 0x186c521467b9646 0x19fe5b388728cfb)) (q (w 0x6e222cc00d08b1 0x25d443941b9801a 0x1a1654488728d03 0x140a346caf710e5) (w 0x186c5c74503801a 0x1a560068c008d27 0x21ca34bc8cb10e5 0x186c5d9469997a6))))) (q (q (q (q (w 0x1a7630d8b8c8d37 0x1f8a355cbe310e5 0x111443946af801a 0x1ad630d8bf8888b) (w 0x21ca35bcc7710e5 0x315443946b998ea 0x1af630d8c788d77 0x154a13fc00d04fd)) (q (w 0x303c4394553801a 0x4e609c88728d7f 0x21ca331c61b0cc5 0x3447c46d7972a) (w 0x1b8630d8cd08dbb 0x21ca371cda910e5 0x2f2c43946e598d6 0x7de00681f68deb))) (q (q (w 0x21ca37bcad710e5 0x368443946f99b62 0x1bf630d894c8df7 0x18ba380cdaf10e5) (w 0x2b4c439462f801a 0x1c166f488728e07 0x21ca383c9a510e5 0x3435947139bb6)) (q (w 0x5ee006817a8d67 0x1bca38cc00d0e99 0x186c5d846f3801a 0x1c6e006871a8e43) (w 0x1d7a1efc00d07bd 0x343d44723801a 0x1cae44a88728e4b 0x1f62397c00d11f9)))) (q (q (q (w 0x186c2e54731801a 0x159e30d85668b97 0x21ca39ac61b102d 0x15f443946c38d86) (w 0x11e00680468afb 0x1c3239dc93110e5 0x186c24f470d801a 0x1cf630d8c10893f)) (q (w 0x21ca063c0c710e5 0x3418c400b8016 0x1cfe52a88728633 0x1a23a2cc9710e5) (w 0x1f944394069801a 0x1d3671f88728e97 0x4fa3a7cc8110e5 0x211a09fc873001a))) (q (q (w 0x248443947558c36 0x57e0af88728eb3 0x21ca1c7c61b071d 0x186c5c847178e2e) (w 0xd7630d835c8eb7 0x21ca050c00d0141 0x272c439445d88ba 0x6fe0df88728ebf)) (q (w 0x21ca1a3c34710e5 0x3401542898512 0xc9e19388728057 0x21ca0fcc00d03f1) (w 0x186c1df4147828e 0xdee006837a877f 0x12ea226c00d0899 0x342fe44bb801a)))))) (q (q (q (q (q (w 0x5600a88728bfb 0x310a1c3c61b070d 0x186c10d47618c36 0x3c630d80f08437) (w 0x17da189c00d0625 0x186c1cd45f7801a 0x1d8e30d8b7c8737 0x72a102c20510e5)) (q (w 0x342fc41cb801a 0x41630d81048bf3 0x21ca2f7c00d0bdd 0x186c30b47739806) (w 0x184630888728c2f 0x21ca133c61b04cd 0x34300460b8c16 0x1dd671088728c03))) (q (q (w 0xaea31bc63710e5 0xc3443942bb801a 0x183e3078872861b 0x241a31cc63910e5) (w 0x343034777801a 0x80e10188728c0f 0x382211c42310e5 0x75443940e1801a)) (q (w 0x9d6006827483ab 0x21ca060c0c110e5 0x3401d44ff89fe 0x15962b288728077) (w 0x15e30d800d00ad 0x21ca106c00d0419 0x186c06541a7834e 0x7660ec88728197)))) (q (q (q (w 0x21ca27ac4f510e5 0x340b1420b8416 0x6b60d6887282c7 0x3da16fc2df10e5) (w 0x4443940f7801a 0x33630d80cc8023 0x21ca007c00d001d 0xd3c439425d84ba)) (q (w 0xe4e0068392869f 0xb721d7c00d075d 0x12b4439400d801a 0x12b62a4887285bb) (w 0xfc22a4ce4310e5 0x7d40bb43f1919a 0x7d658f88b082ef 0x32643680c910d1))) (q (q (w 0x186e35f89ab05d9 0x51600084d50289 0x118c16b87650779 0x56c0e385a50d16) (w 0xa8c42141c78002 0x8ac0c483a512aa 0x17940c381bd038e 0x6ac6e8816b060e)) (q (w 0x1d2406f80870002 0xbb4177824b188e 0x33e447380ef03d6 0x6fc2d241c781da) (w 0x37c3688187037a 0xbbc1258c470d7a 0x71c18480ef010e 0x33e447381eb05da))))) (q (q (q (q (w 0xbec31782da837b 0x38a0e3c10f09aa 0x18ec32b422b87ae 0x8ae115886485b7) (w 0x373217dc4c71ca1 0x2292317c6610a82 0x207a35fc89b08d6 0x14c643788650a62)) (q (w 0x3c22e0c1830b81 0x1d2642180f184b2 0x210a3bdc0ed1cbd 0x1df6436886f1c9e) (w 0x11623bfc2590eed 0x126a3c0cd210c76 0xe9c05d449b89f2 0xdc401543a78646))) (q (q (w 0x1e161258d208f07 0x1e2e0b5811b1281 0x8823c7c4cd01c5 0x1e4628d81611c16) (w 0x4435846b0441 0x131c120816110ea 0x157a3c9c4e709e6 0x23dc53783cb1cb6)) (q (w 0x4263832d074a 0x174c2f288330326 0x21d4435886510da 0x219c3c985e30bc2) (w 0x1434372455f89ce 0xecc06186190db6 0x107c38086f90272 0xa544c98d090abe)))) (q (q (q (w 0x14362e98181030a 0x12fa2afc3cb11ed 0x452063c6e5018e 0xe944c088670d62) (w 0x219c66c81158002 0x1b6c2318d3e8db7 0x101420f8875022a 0x1a342f18d09018e)) (q (w 0x174c2868295029e 0x30c430c40c78bc2 0x13bc1048b4f0b16 0x31c3088631048e) (w 0x392c30c40c78ba6 0x162c07183cb07ae 0x20cc03a828e822b 0x21aa03ac22d047a))) (q (q (w 0x264c19f8115822a 0x42e984c709ce 0xfee1fd8bcc847b 0x162c1fd81610479) (w 0x13cc27385d31326 0x1436071886a847b 0x18ec2ef80f110ad 0x8f40a782cb0bc2)) (q (w 0xf4c43740f1818e 0x177c419885704b2 0x198c18482f10bca 0x1162063c0c701e2) (w 0x68c12c886310b6 0x19f41878bfc81e3 0x8f618f85d30cc6 0x56c09e800101e1))))))) (q (q (q (q (q (q (w 0x131c47b886a81e3 0x90469d83cb0596 0x6046a7816110ea 0x4f400088670ba6) (w 0x8f4078863b02b6 0x3c60ad80c7027a 0x198a11ec30f0cc5 0xc8c1b086190412)) (q (w 0x174c46884430936 0x614078865b0596 0x61418486e081e3 0x1162078c5d301e2) (w 0x443a886b08d6 0x174c351863b10ce 0x2ff41fa8d3a8597 0xd8429e43f58a0a))) (q (q (w 0x11621b0cd3b0c32 0x21d437f853d08c6 0x18ec31980010596 0x3c40ad85d30d46) (w 0x19dc37f83608597 0xd860ad85d30302 0x4c0f080291a75 0x3482009c2090302)) (q (w 0x1a8421e84ff0186 0x5840098d430c66 0xc24187820906c2 0x174c14a80f10596) (w 0x37c103402982b6 0x56c252830f01e3 0x1a9c2f1800a83c3 0x784104c5d30cc6)))) (q (q (q (w 0x84a014c0c70052 0x90403d805914ee 0x17a405040598ba6 0x21944c48099013e) (w 0x21b424a833711ee 0x52c23584c70bc2 0x21d445e811700ba 0x20cc02c87ed02c2)) (q (w 0x36c06c80090bca 0x8244338a610002 0x56c014886b018e 0x56c53084ab052a) (w 0xa5c2af405d8052 0x21d443581610026 0x56c06385d30956 0xa45308001061e))) (q (q (w 0x4e02e81e110ce 0x21b46da8393075d 0x21ac0008869103e 0x19843a084ad10ce) (w 0x443281410eae 0x177c1e9829e8053 0x215c01482590e36 0x179441983370db2)) (q (w 0x406385d30bc6 0xc2418785e105e2 0x270461940298026 0xa402ec15b1bca) (w 0x16452740298026 0xa40b0820702b6 0x2662c583fa80b3 0x174c04c8b570081))))) (q (q (q (q (w 0x15c34e88668133 0x91c2f085df0c32 0x337202bc63b0b16 0x1d443681cb0d26) (w 0xcfc341863b00ae 0x14045ab8ba30b16 0x326440387ed10d2 0x26445e885704b2)) (q (w 0x56c063800100b2 0x4c2e98029048e 0x18ec2f0874880af 0x215c02b86a91776) (w 0x22f42e98247052a 0x56c009802900b2 0x4e009805d10d6 0xc3c2e984fd0d4d))) (q (q (w 0xcfc2e981148053 0xa4000801316ae 0x72a014c041098e 0xa411e4041881e) (w 0x2c19a82dc80af 0x884226846310ce 0x1d940ea886b0ba2 0x1a9c26384fd05ae)) (q (w 0x4c18785d300ae 0xa443a8001018e 0x21ac11587ec8053 0x40d140578002) (w 0x9940fa882e80b3 0x744390405d81c6 0x150419f886f1aea 0x21a442b886f0612)))) (q (q (q (w 0x28f40c282950bbe 0x21b406380010cc2 0x1a8c31d874880eb 0x43c38d82f10bbe) (w 0x31c2e9829510d2 0x1d6014881f00ea 0x1d204cc1af10d1 0x118c0ec40758bc2)) (q (w 0x18c46848221013f 0x262050c611098e 0x249a087c029018e 0x4562f2883304ea) (w 0x52e000829701c5 0xfd2087c10f0229 0x1a9c3f686810482 0x21ac14b822b0612))) (q (q (w 0x178c2e9818110ae 0xa400980c71a12 0x45608780750002 0x21720d7c79110cd) (w 0x45412383090142 0x4c2e98295021e 0x1842009c0750002 0x53c42b40a1868e)) (q (w 0x18640378326822b 0xa6c31e824b0ae2 0x116438e88e308c6 0x177c2a58337074a) (w 0x1a8c31d886d0326 0x179441988570612 0x408781150bc2 0x4c2e986770dfe)))))) (q (q (q (q (q (w 0x2514530414f80ea 0x4544b3814f03ab 0x28408786770dfe 0x21d42e9801300ea) (w 0x4e03a80130142 0x2864328b6b057d 0x178c03789270b2e 0x118c2b883fb0c32)) (q (w 0x238c43a84590c7a 0x18ec00080c7074a 0x259c2f085e51066 0x1a9c35184490dfe) (w 0x174c00982f1048e 0x259c37f81d500ea 0x1a8c2248075048e 0x174c00982f10d4e))) (q (q (w 0x178c00581ae80df 0x90443584c70002 0x112428283a31a76 0x1bc5fe81810d46) (w 0x91c01486a7018e 0x1d42e9801305e2 0xa61ed81a08027 0x21ba037c0e70ef5)) (q (w 0x57441340758bce 0x16dc37e40c7901e 0x21b43d080cd0c12 0x1c5c43385f905ae) (w 0x26b41d8800101de 0x167403a40cd87b2 0x1d0c10f86090606 0xb5c0c689890f42)))) (q (q (q (w 0x17d46bb8001066e 0x1ec3f683d91066 0x26c44d180170012 0xa3c436410f80d6) (w 0x35dc0668843021e 0x1ec02580490fda 0x26c441980170012 0x12e03585f51346)) (q (w 0x33635b80c30765 0xb5a087c63b0f09 0x53e3b281158002 0x4a435e411f823e) (w 0x68625b87f48303 0x21aa0d7c0010715 0x756434840f17e2 0xd8a0ecc6750319))) (q (q (w 0x78632f80a50b22 0x2ca0faca7510ed 0x26640a040b389aa 0x16e4317420994b2) (w 0x8ae23186348427 0xec400a873d085d 0x7060e08236847b 0x152c38382a7019d)) (q (w 0xf941e44241808e 0x40ec407d80fa 0x7c40c2827284cb 0x215a14fc7631412) (w 0x11ac65141f583ea 0x118c0e042cb9176 0x265416582a28383 0x92c3a8871d046e))))) (q (q (q (q (w 0x152c342818d066e 0x17b42f482491066 0xc7c43380010be2 0x7c6a283c88597) (w 0x1cdc1c642dd8832 0x1e8432743038792 0xf2c2f6824905ae 0x20cc17583eb07ce)) (q (w 0x17c421d843f0002 0x28d4625430f803e 0x5bc4a2853d0a76 0x21b2193c0c501e6) (w 0x17b419b871d08ea 0x6fa19ac0011066 0xcd406782030da6 0x152c216839d0a16))) (q (q (w 0x17c421e83c905ba 0x14d40b581550bda 0x37c22d845f0a7a 0xc0a0aac30f018a) (w 0x7041e485350966 0xc9c001808d003a 0x1014000815510ce 0x24fa046c5e9061e)) (q (w 0x7d443788710412 0x17a427380150bc6 0x10f4677842b0946 0x14f429a816b098e) (w 0x146c06283b10002 0x15b20aac08d01de 0x312c2f683571916 0x3ac06283b102aa)))) (q (q (q (w 0x21d20aac08d01de 0x287a0cbc807032e 0x12740fa8877130a 0x21bc0b5842f10d2) (w 0x2411e891d10e2 0xfac1e5883305d6 0x7c21e843b0a72 0x3bc0aa85e90be2)) (q (w 0x236062808d01d6 0x564263815b0a19 0xf2c000812b123a 0x706023886a82ab) (w 0x10a418f843f0492 0x3142f681551626 0x22407780eb011a 0xc7c5664155943a))) (q (q (w 0x8f60628b130852 0x1a0c31d81e10441 0xd5c655815b0482 0x185c1e48159098e) (w 0x8f41c0812b123a 0x37404685ed008e 0x3bc044800101d6 0x21ac0aa85e9018a)) (q (w 0x11e2f18a1d011a 0x21aa0aac40504c9 0x3b45b641e1811a 0x31410d81be8443) (w 0xabc6dd8a8110ee 0x6fe20282a110d2 0x210c0df819310d9 0x152c4b883a512aa)))))))) (q (q (q (q (q (q (q (w 0x6fe2f680470002 0x86e536876d1a69 0x8841c08383037d 0x21ba0dfc1e106d2) (w 0x386425d42218cf2 0x12e40f0800110ce 0x11c0df8c9b071a 0xc841bb842883c3)) (q (w 0x8f42f481e0847b 0x2ada0dfc0c5037e 0x7860df80db018a 0x27ac28e828900b9) (w 0x54c34388a480bb 0x1d7411b846b00ba 0x21ac000802f0ea2 0x59c080886706d2))) (q (q (w 0x2c4c046840502b2 0x224214843f085e 0x37c11e838d009e 0x322c0f080c5037e) (w 0x1760df80c501b6 0x217445682350549 0x212c45587f51152 0x6fe19b80e31312)) (q (w 0x741e483cb07ca 0x131c023808d16da 0x178c2f684c1087a 0x1742f880011066) (w 0x1c3420841e18bd2 0x23441af868303ca 0x7406d83c917b2 0x107c3ac862d10ce)))) (q (q (q (w 0x3140f0829f1412 0x178c2f484c1011a 0x17b400085f11066 0x1dc20f0c04700ba) (w 0x11ac45d83d10506 0x1304263870d132a 0x35dc343886b10ce 0x5b408181010c5a)) (q (w 0x31407986170b52 0x178c2f48159011a 0x17b400085f11066 0x784001804700ba) (w 0x158400785a08207 0x22a465188ad0816 0x1f4452388ab092e 0x5040e880e314de))) (q (q (w 0x1d8c1e583a505ae 0x40c22f841f0792 0x1304263808d018a 0x17c441985e30bd2) (w 0x11c02e85ed0002 0x1f41e581be8207 0x234000845f0792 0x11c21e84c700ba)) (q (w 0x7643b381be8483 0x219c079816d0002 0x78400181030482 0x17c42f685e31066) (w 0x31420281590bd2 0x13042638047011a 0x40e06289f900ba 0x29b445941bf94ba))))) (q (q (q (q (w 0x6840d382350bee 0x118c0f280a50cbe 0xb5c3a887a1046e 0xa2c13840a5831a) (w 0x10741f280a483c3 0x2961e584050002 0x10ac32c831f0491 0x8dc23181e5014a)) (q (w 0x36c433818d0ea2 0x17b441981bf01da 0x17c42f485e30792 0x23406284050002) (w 0x46c25a815700ba 0x76443340a58206 0x294081c32508be 0x1322052c4050002))) (q (q (w 0xc940aa415782ce 0x22820aac45f10ce 0x35dc43b84cd0442 0x38c4f5811717ce) (w 0x6fe419886b0002 0x193c4668dd1052d 0xf2c07182d70f42 0x37c44941d98002)) (q (w 0x131c0d381d911be 0x443580e30716 0xf241e581bf1626 0x17b404485e30bd2) (w 0x29402e81550be2 0x10fc16540e3811a 0x3b42f181d98852 0x31420280e316da)))) (q (q (q (w 0x2945898047011a 0x2340df88e681c7 0x17a4582842f0be2 0x10f419081050bc6) (w 0x31405280e3085a 0xf2c4b683c8820b 0x3b402e8155020a 0x31405280e3085e)) (q (w 0x29625c815880bb 0x22402e815b18fd 0xe34473823c8113 0x3141e38159009e) (w 0x13e2f4805d02b6 0x741a2831f0851 0xf2200ec0c508be 0x17b4027801d17f6))) (q (q (w 0x2fec08183c8803b 0x292027c4050002 0x56c00e804f078e 0x224004401d80ba) (w 0x2b341f2404f818a 0x31c0d0408987d2 0x118c0f280890e2a 0x3b42028867046e)) (q (w 0x6343a8804f01b6 0x17b404680011546 0x56c00e83c30bc6 0x234078404f80ba) (w 0x10bc0ec408980ba 0x239a052c5e3080a 0x2c4c0528089022e 0x741e18159009e)))))) (q (q (q (q (q (w 0x234023805d02b6 0xf8410d401d818a 0x13e216800a808f 0xf8c19b85c918c1) (w 0xc745568a7280bb 0xbcc6f640898642 0x43408483d30d82 0x62c0c8877f04b2)) (q (w 0x2962e38372811b 0x31e23184c7034d 0x38e15e801b08a9 0x2d32081c01d0679) (w 0x2e6c5cf410589d6 0x61a0aac631034e 0x2e72071c0e3033a 0x72c0d183ff0c76))) (q (q (w 0x447483c08317 0x34ac562418d8b2e 0x21ac0758018833b 0x68e0758e5e8343) (w 0x26429582fb04e9 0x28620dfc4a3103e 0x7665b583b90ab2 0x26242db81bf0346)) (q (w 0xcdc1e081f90e86 0x21b41d88001005e 0x6342cb854b0d86 0x55210dc37103b6) (w 0x3940d141558016 0x1d0c4c481d90347 0x14c401783370782 0xec4000821b10ee)))) (q (q (q (w 0xdc40ed886d0b2e 0x86e0db8a0c83b3 0x1bc4338d6914f6 0x3842cb8531049a) (w 0xc6403c83b116d6 0x29bc19b86d90e3a 0xf8c0fc81fd074a 0x76442181db0326)) (q (w 0x396a0fec00110da 0x219c1bd8d690796 0x219a110c00100de 0x21c42ff837b00de) (w 0xc641d88b6b0442 0x7e42db83a514de 0x210c0c983e3045a 0x76c000886d03b2))) (q (q (w 0x16dc0fe8877037e 0x76c1b8800103f2 0x21dc1b881be83b3 0xec42cb81db0a62) (w 0x6fc2db81f8837f 0x219a0dfc1db0002 0x8ec04041fd84ce 0x88620c83228103)) (q (w 0x842029c053046d 0x175c371423b8d62 0x1dc360423d8e56 0xa04020407780f2) (w 0xcb406b404184f6 0x92c31d85d881af 0x9c600085a68483 0x111a13dc569111d))))) (q (q (q (q (w 0x11b408e428188d6 0x61c6bf8d14823b 0x50600081408507 0x19720a7c14f02e5) (w 0x5a438542898002 0x40c984ca8517 0x14e427b801e853f 0x422c401f8a7a)) (q (w 0x356427c853a855f 0x87e000821e8597 0x88a10ec0010439 0x414e42238002) (w 0xa8600082a0853b 0xa8a14dc0010535 0x422b42a38002 0xb76000874685af))) (q (q (w 0x1982175c0010749 0x432a42fb8002 0xc3e00086ae8607 0x150a193c0011401) (w 0x42a943358002 0x6ce00081b2866f 0xda19ec0010db9 0x42e140378002)) (q (w 0xd7e000867886af 0xf7a1b0c00107c5 0x42da43638002 0xdde000859086e7) (w 0x14a21c1c0010e45 0x42ca438b8002 0xe4e0008730871b 0x166a1cec0010ba9)))) (q (q (q (w 0x470343a58002 0xee600088f6875f 0xf020d2c0010349 0x40fc43c18002) (w 0xdee000837a83f3 0x72a1e1c0010975 0x413341cb8002 0xce6000833884cf)) (q (w 0x29ea1e3c0010c0d 0x401d43d18002 0x836000820c8077 0x3da0b1c00102c5) (w 0x422940f78002 0x3e000800e87bf 0x7ca006c0010019 0x41f841f38002))) (q (q (w 0x176000805c87c7 0xffa109c0010425 0x43c743e58002 0x826000820887cf) (w 0x1e021f4c0010c5d 0x450c43f18002 0xfee00085aa87eb 0x7f20c5c0010315)) (q (w 0x402041fd8002 0x106263811e8003 0xbfc1cc871d0541 0x20ca17fc8511066) (w 0x43c02c41bd837a 0x13c677410f855e 0xffe2508de4809f 0x13121f5c3eb09a1))))))) (q (w 0xe061c0812b003a 0x102e42b871b1085 0x332208c41f097d 0x187c1c844238846) (w 0xadc1e38059005e 0x1e842aa86048723 0x1e3c11506c2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,517963990765641781),(5,995415378846400626),(6,66499000275189672045895722),(7,2515303550009019421672902249234470),(8,1040432130579169394),(9,139104395567159),(10,102816619053134),(12,1117019163707097185),(14,1728719),(15,1013428677307007133),(16,136901748514995),(17,626472924403049029917168238768),(19,62870636635070971071570062),(20,12987016787981905887309),(21,34156139261164601313984526),(22,1139534413333717165),(23,428),(26,123709823811729),(27,6125438744705404038538038238920710),(29,34760565381073707878440974),(32,121502545149984),(34,1504317179809054734),(35,309519165923789312967666040849),(37,102814136262769),(38,111230030490288337657126959),(39,8154442781860782784658),(41,5906292818),(42,139103322177681),(43,1008919575893082144),(44,3758546994),(46,69520835506133846121111594),(48,626470204061668936626499461265),(49,1085491219952566425),(50,1139513521673158810),(51,111611974221965),(52,8855085730906832756774),(55,14429692049),(57,1139513522344231051),(58,1892458),(59,1751943688910684175),(62,7822351843439678726283),(64,6457139642003507781767),(68,1085491219013042333),(70,34760565182894980355907613),(71,113811198836890),(75,9298280541962477576307),(76,119857236893723),(78,139103322177693),(79,75264635300034418968510553),(80,70730646931632093450600495),(81,1035945567341592590),(82,826971452515142071626267508750),(89,104576695600647841765367834),(92,1139547609620979900),(93,66498742218954119836795020),(96,129207314276466),(99,1139547602573566041),(100,109416273159295822887477290),(101,950359589014364275),(102,8338914727845095194738),(103,1139547610090455154),(104,886401642377635721902182555727),(106,12618090917005437362255),(107,56630755123279),(112,3800385095994014294027),(113,1121499123834781831),(120,123159731994657),(123,299615947804099218073278840870),(124,13577366650333239771216),(125,75264635318065312367788238),(126,9187564039927108395208),(129,127008090284239),(130,626472924366164547869290889416),(133,100953201608209177011150865),(135,7748177509190992330807),(138,413),(142,12986944724889504055321),(143,53332488683552),(145,1013430325232271517),(147,129207314800787),(151,8634062628076712738963),(156,1099002568590942322),(157,75264635367604908268863694),(158,1139543211977146528),(159,563012631691485213),(160,416),(161,12765664862997775466522),(162,4612167953620597448730),(163,132503701987442),(165,981870487183949856),(167,53332488618016),(169,1558296054712647754),(170,76473745654661374050680946),(171,96217804775563),(175,76473745650164368942637170),(176,123155772473377),(177,436897547668365329),(185,1585320401323032608),(187,123709756219537),(189,111234457600773039487164461),(191,222104838832168),(192,842273197621600371),(197,75259875432023019672231986),(198,1035891143395065898),(199,13208413748962376736809),(203,136349643104326),(205,788223404620783751),(206,9187491979584224264337),(208,136354878718135),(209,12282208401),(210,563013732679901244),(211,1139547609688113266),(213,5111635216467800335646038409986182),(214,120410953326706),(215,53332220182560),(217,63779392733266),(220,931039717331005828323848421448),(222,14429937710),(223,5755866086190589894703),(224,9150666050929377599622),(225,827014676889565655717609332750),(227,940939013525403961419945697309),(229,63779392602162),(231,846820508149536170097108516951),(234,12618581872588349956121),(236,8485984209099603533871),(238,1974374),(239,13355924648406880313355),(240,9335043395481851289746),(242,1117015867252736089),(249,481935193277063238),(250,138550948626493),(251,32989308665882),(252,486447589735653418),(253,32989308600346),(254,8634058128876406464538),(255,39881302521181481559271841915175305356),(256,128452353101016640017219596),(257,1139547609419292786),(258,102816619323506),(259,123155772538913),(260,563012083009683516),(261,76473745587108477003858034),(262,15052980063343929983001),(264,188022394642502),(265,4612203994514123972650),(267,1130582),(268,100949253977952506867752974),(269,31736221446968253834412038),(270,1360113478899417126),(271,1360113478899417102),(272,986406530055766216),(273,1360112928808026126),(274,123709487816849),(275,103372308143979643743690822),(276,136904768463029),(277,1693472765024043112),(279,9187523502580377649304),(283,188022394642514),(285,12618608891993197838423),(286,5132066194593862289307869608345714),(287,1139547610023633080),(288,124252666609715),(291,1139547610761625714),(292,9187577558973267247304),(294,11585118260682304167978),(296,7896134288640320413774),(298,544999334170386520),(302,72846267147486191104483442),(303,36272091640008663909163026),(304,34456525915544702910005266),(305,1080987069696835665),(306,5839142982),(307,8634058124472252817434),(308,594278926599015239825683587153),(309,102816619585650),(310,100617327632498),(311,102816350888050),(312,311),(313,819754100241612915),(314,481918149437284378),(315,102814606041230),(317,8486511197880870289497),(319,7626493056676983223126425174900808),(320,12987052816778589241376),(321,9334894775044209459368),(324,517964540790104090),(325,96217804783761),(326,139103322103961),(327,463901001410535438),(328,12618117938603604238415),(329,12282192010),(331,119857237205085),(333,1396146674501828646),(334,170428060852274),(335,11437526317883374034969),(336,170428060852262),(337,170427993702438),(338,91277847448039477437923375),(340,12322933991431280402446),(341,1932087675817869326),(343,66528238829624),(346,11437526291494759424041),(348,4464512927989814886425),(349,59489078611643519304379446552884011050),(351,8634112174271494742030),(354,12987016787981905428497),(356,139103321661585),(357,1139534415212970144),(358,1925232),(360,896306371543924372040243961903),(361,37783101309053563839307835),(362,12987016787981637378080),(363,66524144877593),(364,9335174029561348718773),(365,1711502556964552764),(366,508960090381549647),(367,8338910223695779127410),(369,1253430),(371,8597218685024632193230),(373,420),(381,424),(382,1761334),(383,8855473083362115977272),(385,481935743771099215),(390,1139531664151781490),(391,4243215057748501389391),(392,886401642377635721902182293551),(393,1657386792527667271),(394,1085491218744606873),(395,544988887064903712),(396,463901001343385614),(397,220457719136328),(403,616564265231168433073143865382),(405,846782120068758970748452814854),(410,563012083009781840),(411,517972787932479526),(412,1053962166820683855),(413,1253462),(414,4464580488031405129753),(415,1974350),(416,13208949747138566045766),(417,1837521980254511180),(419,9335174030110500823154),(423,9335174024612942643314),(426,111230030490288337657135151),(427,4612194984014454849553),(428,1499271),(429,1540284404713701401),(430,5132029053672416166341365542256755),(431,563012083009585200),(432,26391433527334),(433,307045703955184262902547415072),(435,7626800098753644282063944331755574),(437,225331384385924658206408327174),(441,544997684231733304),(443,563013732679901276),(444,3099395317538511470598),(445,3948067152569081397327),(447,91282754466637057448337422),(448,14698537099),(449,508963937799495697),(451,111834272426527470155358258),(452,995415378242396298),(453,66527433523256),(454,563003285641101341),(455,9335169526510873321587),(456,4464630028179209642009),(457,72543149938081230081458264),(460,432),(461,1058460825155879027),(462,508960090113040416),(464,1139547610023583904),(466,544997684231667760),(467,544757698065646727009408336024),(471,1135026959375073312),(473,1017933926738837618),(475,1504246261309063238),(476,544988887400505424),(477,9335043406478376927403),(478,12987588814957059964960),(479,8670811987839701573747),(480,58830449360938),(481,8080367511959618904096),(482,123709622509772),(483,34156139364758386114945066),(487,8855419053355559501905),(488,1396148323769171987),(489,481918149437308975),(490,1540297598853234713),(495,4612194984015663063088),(497,11142617126028152455182),(498,63228026224727),(499,563003285842821152),(500,517973337956999210),(501,9335174024063186772175),(503,76473450434699150415782092),(504,7748434218219788238904),(506,11142315338119445266446),(509,3691397158),(511,1121528813467205789),(512,123709823721629),(515,4868347825001918953402195382108247),(516,34759827421229969580310534),(517,837769593967050778),(518,896306371617738378730550288463),(520,990912328974418034),(521,113643491678320666228826199),(522,9298068826046585380957),(523,34457559077345613054541842),(525,118211795902578),(526,120410819158130),(527,120410953375858),(528,139100771729565),(529,8338914727844826472562),(530,120410684416114),(531,129205234262155),(533,963886882650996851),(536,614090803521236687583271387168),(546,124259378307186),(549,138548934877277),(550,12987052816778924843040),(551,76170591763467142023053466),(554,1121499123901980838),(558,1139547610090717298),(567,12618694466434170249307),(571,12987052816778052313120),(574,517946396431958042),(590,9335133493865563725938),(591,9335169526510470668403),(599,936862531476611143),(600,123709756645515),(609,990912328102002771),(612,96218006134923),(615,1121520013012082833),(619,1824026575072108616),(624,37480131907821365445066780),(626,139103322112157),(630,986399382491603098),(634,76171477238713925323776114),(641,940939013525403965817992208413),(643,123709555286161),(644,12322888955985366491143),(647,12013691014),(648,1139534415481421978),(649,13577348635934797389872),(650,1540350933690376280),(651,12765628834750780792858),(652,1540287703315832911),(656,97863179329587),(657,235859404849239),(658,100949253950924861789822993),(659,1121520016703488160),(662,1139547609016713330),(663,1053963273782313099),(665,59487983428382150590640564383324520527),(675,14698602651),(676,1121515066619011186),(678,76473192009125538680750227),(679,15705333875),(690,75264155635162102235725938),(691,1053968764359983142),(695,120408268603531),(700,36272091640008665385730100),(702,75264487744117670493724786),(704,264946674421302480245042307086),(705,37783396492986990186659865),(706,123706803437713),(719,34155954825249060334985233),(722,136351656902706),(726,76171182126839191989338268),(727,1139534415481356442),(728,123708951314577),(736,9335174029561080242357),(741,8080637777418975797363),(748,134155586650226),(750,1135039063399309484),(757,134155586912370),(759,14020088509751536082989),(766,871585958027008451779867836448),(768,12987588745134581940303),(769,1657386792527921232),(770,1657386792527921200),(773,9334894770645156020338),(775,9335174018562608398450),(776,1139547609687761010),(777,12618036865563303231567),(779,8080637785666051260531),(781,6936818041062712983666),(782,76170628652453336263655569),(784,842271545871089778),(785,188030649040983),(787,1121523865665241272),(789,4612194984015730008106),(790,134704335839346),(792,139104933027954),(794,1693419988130267224),(795,8670960626972531286130),(796,70729097265501268822294642),(803,1711436585126035516),(804,626472924403049032116258603184),(808,1711436585663037500),(809,136905641074802),(811,1711436585662906428),(818,3579064714900986708000),(819,9298280537014675341427),(823,1017928977057505394),(824,9298276030116244635762),(825,1139547610761887858),(829,9187491979034468393074),(831,1139534964968824946),(832,124259646742642),(834,124259109585010),(836,136904298930380),(840,1116992769656299574),(842,7707625170669437038695704552898632),(843,986407080079966322),(844,9335174018015335997554),(845,1135044009322422387),(846,981902930294153331),(853,76473745654661923538010226),(854,15436898479),(856,126458200178759),(857,3579078221850168524829),(858,9187460451637516640371),(860,1017933926738862194),(861,1121520564580032626),(862,6899902034917157068915),(863,9150593986729276547159),(864,213856219643910),(866,87971467477131),(867,213308745809960),(868,213310893555784),(869,76473745587107379573063794),(870,224851335921670),(871,224853617901608),(872,1859759),(874,1135043461982617789),(875,842274297670320242),(876,3547451),(879,218256548134952),(881,1139547610493157490),(885,3318049),(886,220455571390504),(887,216059672625224),(888,3187043),(889,871584749913088801011032358944),(890,9335174027361318928498),(891,8338770595064497520754),(893,9003065053099081228402),(894,1062978718233084019),(895,132506252378321),(897,1121520564311597170),(898,1139547609687883890),(899,1139547609419415666),(900,87971266175115),(901,96218006110353),(903,1121520014622720153),(904,3285347),(905,8338910223695174844530),(906,702645114417979425),(907,842273747041992818),(908,34760565381070958293868591),(909,517946946456313882),(910,3547447),(911,123709823721632),(914,7140032177226632345236223594078240),(915,13208332681418425950255),(918,222656742391880),(919,14020088505352482938909),(921,34155733486843123370377230),(922,103371644007129452095668311),(924,224306009833544),(925,1017931725567844466),(927,1017928976990388338),(928,3481935),(929,3514703),(930,8634067138824910782578),(932,8634112154473709068347),(933,6936818041063652671602),(934,9335174026808475754610),(935,69823546729544850863652978),(936,3514711),(938,623997044287575774020696080499),(940,70729060313450380912541810),(941,579422134970316159343226077299),(942,3514715),(943,1139547610493419634),(944,9298280537012527595635),(945,6899902032168378056819),(948,1058448728716075162),(949,103371644061172647422779471),(951,986403780672577675),(953,1121520566325100658),(954,9335174016363585175666),(955,481917599077490714),(958,108207494967663784778072111),(959,4243233054552609906714),(961,279807093823638640440621006862),(965,15101288605),(966,123705394077835),(978,3481969),(979,963870386017157263),(991,9298001285247925452954),(998,1053958323832209555),(1006,1080981022584717456),(1012,12766200861180406939674),(1021,1139544860908814445),(1041,120407261847691),(1046,9298240005718076661856),(1048,1134992874514653275),(1099,1499160),(1100,123155504037921),(1114,94909975052706117683920943),(1118,139100771582109),(1124,109412398870107956041179215),(1127,12322934001327489499206),(1130,118761685925959),(1134,9150621011629736509529),(1138,14429536390),(1139,1761418),(1140,128658296430691),(1141,13577312604388730871887),(1149,129205167079563),(1153,8486466127797655748697),(1154,3099395317540793450536),(1156,3481959),(1157,1925166),(1163,1139534415280079048),(1165,100954161410852665025503246),(1174,11142315338119512449038),(1177,4237642543515028428393852329292736487647207468),(1179,123709823844505),(1180,102261762416683),(1182,139104596893867),(1183,121504357154906),(1192,3514721),(1197,3416379),(1199,76171182126839191989092411),(1203,139103322218696),(1205,3481903),(1208,1695790),(1213,14698111110),(1216,3449175),(1220,3547439),(1225,139103053766856),(1228,3416445),(1229,113810192179339),(1230,113812004143243),(1232,87971266125870),(1233,11745247375),(1235,10268786822),(1237,842269349062525062),(1238,12550627462),(1247,2892111),(1249,8855450582408893153424),(1252,9335174030110500782264),(1255,8301989706252201984112),(1269,1135030266030686301),(1271,120960977576075),(1272,3449203),(1275,8634062630277010899082),(1277,8486484158686758821927),(1281,1139544861244612796),(1284,8633918497494601515146),(1286,1918659564040838266886),(1287,32340684347767820887670790),(1288,136905573990569),(1293,118209782104202),(1294,1499274),(1296,13651153631026661179442),(1300,120960977617083),(1304,1139531116342124698),(1306,123709890977992),(1309,990912328974688403),(1310,3481963),(1314,109411771653779054783848495),(1315,3416427),(1319,1253514),(1327,120960977551494),(1335,3449191),(1345,8634067138824709456076),(1351,120409141239986),(1352,13356005721448725102666),(1357,76471457997153916479946886),(1360,13577312604388663763017),(1361,120407261945998),(1365,1842038771873669164),(1366,123709890822301),(1372,111611168899211),(1374,118761685926023),(1376,8486475169637500305608),(1378,1121520017039089872),(1383,13208413754460270772294),(1394,1080992019110232231),(1395,123709823844509),(1396,12282118282),(1402,1121530461929537689),(1408,74961702814824861019668632),(1409,1139544861982859464),(1410,9335151511563212128460),(1412,12013617286),(1415,26297235985448724523532298),(1419,1499222),(1435,11437499272096421175334),(1440,120960977551547),(1442,120410617757883),(1443,111225787599529900205940815),(1446,76473745650166570851860680),(1451,139103053611165),(1452,132503232192657),(1455,114852565094406983399596124),(1461,113259361722383),(1464,129207382007947),(1466,76473192009122789901680778),(1477,1085491220020125856),(1484,297137346941367964621597106216),(1485,1139544862318362829),(1487,136903762043084),(1488,12987070831177098764368),(1489,136903761952921),(1493,616564265785070719723181252782),(1494,1139539913106481325),(1503,1121523865061089449),(1506,13872496542763753201720),(1512,130306826453197),(1514,2974049),(1519,1013431426757615773),(1523,113809990828177),(1526,9335174029561080512725),(1527,9187564044322335940742),(1528,1540284404713799705),(1530,76473745636648624875774153),(1531,15089954596491553226758),(1541,1008891537675518010),(1550,80274080784518),(1552,12618090910408166268998),(1559,14698340507),(1561,1139547610023592096),(1567,1121520016837714127),(1571,102816485294234),(1572,1139531114798727325),(1573,981904030141407378),(1575,123707608768654),(1579,13355929156954645700650),(1581,10268852362),(1588,842273747042099354),(1598,1612398074918617126),(1602,76473561110659443088392348),(1603,111829918476942290041921591),(1604,136905573081177),(1609,9187577545776375971992),(1610,139102919409821),(1613,117659959230603),(1617,8486511180284925698087),(1620,7600743172038122463310),(1625,15705333967),(1632,13577731441903123890273),(1635,120409074057386),(1643,9298276030114432434290),(1652,124258908258418),(1655,995415378779332754),(1656,1892398),(1658,842273747645841542),(1667,16175153379),(1668,1974499),(1679,9298172442926029996188),(1680,134154512908402),(1683,128657558978707),(1684,1135028616763613340),(1685,123709286916241),(1689,12987016787981905813536),(1695,1085491220020134100),(1697,132505379938449),(1700,13355929156955920621615),(1705,1117015863091470423),(1708,1013428127618662560),(1711,100949106403997718168330257),(1712,128103306305670),(1716,108202698242195238399959087),(1717,981899631557959818),(1719,103371422700298190545748056),(1720,309519165923789313519502458912),(1723,131951059410991),(1730,1058466323049701515),(1734,12618117945200271351833),(1740,136901614297260),(1745,846779546028318867),(1746,8486430115490425069607),(1749,131955220553809),(1754,12765583798204147130397),(1756,109412398870107956040917039),(1757,136351656902713),(1760,103366643679389),(1768,10537279627),(1769,1121528812863414441),(1784,1121520016233332893),(1785,109411956121223638827786285),(1786,950361788171845811),(1797,136345952133207),(1800,108202661326189092844003375),(1806,75264635291046463315312792),(1809,139100906021032),(1817,1974318),(1822,9187564034979037544632),(1826,1121530463137374361),(1828,1824007880823758854),(1838,118205620953177),(1851,91277847339953085911261201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa031c16f00c5 0x335c15644299386 0x77e1ba81de855b 0x7e21bac93910dd) (w 0x3c1f441f98b72 0xcb4155802e885b 0x10be0c982a08557 0x2ee23f8bdf0175)) (q (w 0x13b221ecca30541 0x57440f437d86fa 0x208c3f6443f8fda 0x2406f880702ba) (w 0x56c07380ed103e 0x13a455c84c082bb 0x3b42a3815d0012 0x22620aec15b01ce))) (q (q (w 0x239c06f815b1046 0x6fc437415d82ba 0x111e0fa871a8887 0xf4a081c4630205) (w 0x1bc07844498496 0x2ac0e2803081e3 0x37c44c4031814e 0x1a7455640a781e2)) (q (w 0xf1400f85390016 0x71621f880681e3 0x56c078845381be 0x11660ad8d5888af) (w 0x121c08b805f0175 0x13ec07385370012 0x114c22c80ed02b6 0x37c5c581fe80bf)))) (q (q (q (w 0x2ec27d84568177 0x45c4cd86c5007e 0x114c02f815b11ce 0x2b0201fc0a702ba) (w 0x264205841b0bce 0xff40ae85ad10ae 0x37440fa8d2b07f2 0xfcc1e2805501de)) (q (w 0x17e053803f11ce 0x120c1e2805b0061 0x1ec07680df0a7a 0xfb402f403182b6) (w 0x29c01f88e70062 0xfe24581a68063 0x16e2b98cc110d5 0x21c202fc3f30789))) (q (q (w 0x39c09481590096 0x2ee473803102b6 0x22409180f11ab1 0x4a43c680df038a) (w 0x56c01880bb11ce 0x1dc3634031814e 0x2262e6867280ef 0x358434581c9045d)) (q (w 0x159418f874e814f 0x9f402c40bb973e 0x16639687bb0c9a 0x3c60da81b10439) (w 0x9ea08bc1e31065 0x161c4c94123865a 0x14820aec1a70ebe 0x64c70882a30496))))) (q (q (q (q (w 0xbc291810e8363 0x6d606b886c821f 0x10743b941c990ca 0x21dc26682dc83c7) (w 0x73a0ffc87110ca 0x73e175898107ca 0x130a13dc9810a29 0x11ac1b143c5898e)) (q (w 0xfce6d581ae87db 0x2192205c303110d 0x173437a441b87be 0x219a229c4991746) (w 0x1b3c1a141038206 0xf3426d81728687 0xf3629f85d882e7 0x17bc2df863b0b42))) (q (q (w 0x16fc2d0445783ae 0x5d403041d783ae 0x14d42b8822a80c3 0x1c7c580422b8c32) (w 0xb2411281751a56 0xe7c582422589fa 0x118c263863688b3 0xb6a22fc2d51a66)) (q (w 0x23a41a042db898e 0xfe005803e88eb 0x11fe0448b9f034d 0xdf2241c4891755) (w 0x162c01141218242 0x10642408ac08047 0x1206356845c86fb 0x107c31886990275)))) (q (q (q (w 0x18c434c80fa8277 0x2f443504487883e 0x18a431d8405160a 0x19ec05d44898c4a) (w 0x194c57a40bb883e 0x125665488868917 0x125e29d871f0805 0x31f21edc3db0d29)) (q (w 0xbd41e9449b8326 0x93c507425384a6 0x1134081424f84b6 0x40e0178951023e) (w 0x1fea007c00f0e4d 0x12a40e585a30c76 0x50452384c7094e 0xa9404d83188397))) (q (q (w 0x254100409b83b6 0x256499892d05f2 0xe72100c235008d 0xe1430b425b88d6) (w 0x3522095c0070256 0x1dc1fa400f801e 0x23417982f70212 0x262412c83d30efe)) (q (w 0x1c7414f40778732 0x6c4132408d8ea6 0x29bc1cc871d065a 0x131c37942f385d6) (w 0x107c0d680df1506 0xe74063814e835b 0xbd668380cc818f 0xfd62dc84dd0e5d)))))) (q (q (q (q (q (w 0x1172250c40501f5 0x219a251c0cf1bea 0x10ba08ec11d019a 0xe42252c3990e3a) (w 0x15cc19e439188e2 0x129e1ec837a867b 0x12ae46083d51025 0x20ca0ccc1991065)) (q (w 0x22c41941ed83da 0x24610a80908117 0x20ca0f8c21503e1 0x21c41941eb83d6) (w 0x20e0418832810f 0x912256c2150be5 0x8540d44245842a 0x12ce36888328353))) (q (q (w 0x20ca25bc2150f99 0x8545ba44b98d7a 0x66e0cd88328977 0x2fba261c9a31065) (w 0x368c41944cb842a 0x136e10a86fa89a3 0x282226ec74b1065 0x8543ac44eb842a)) (q (w 0x13e6385883289ef 0x20ca0d5c1ab1065 0x8542a644fb8ed2 0x23e047883289ff) (w 0x18e2097c215025d 0x13244194505842a 0x142e2c288328993 0x20ca203c215080d)))) (q (q (q (w 0x8541f1450d8c16 0x14764d5883287c7 0x20ca0abc1571065 0x60441945218c36) (w 0x20604088328303 0xbfa145c28b1065 0x85424142ff842a 0x12062408832842b)) (q (w 0x219a241c56f1065 0x103c0c545238062 0x14a662d87148317 0x4d63bb813507a5) (w 0x112617c844908ad 0x1e9c0ac44579266 0xe4a295c03102b6 0xf64292439383ca))) (q (q (w 0x14c60058b8a8a4b 0x87229bc1930545 0x3dc4c481d30462 0x3de0c985730732) (w 0xa6a0e9c0d710c9 0x2f1459b821d8482 0xe6438e81150f82 0x15cc0c9855d0a7e)) (q (w 0x219214dc2eb14de 0x36ec14682c900d2 0x21c40c985730536 0x85a2a1c29510da) (w 0x85e527880708e2 0xe6438e82590545 0x215c436819301ee 0x3de166890b0b2e))))) (q (q (q (q (w 0x152166c54310ad 0x3dc43a454388c6 0x1d342a4877481ef 0x11fc243800a8a8f) (w 0x2e8c280808888ff 0x2fb419144878a8e 0x14da280c6b5173e 0x1c7442b886d04b2)) (q (w 0xbcc43245378732 0x11fc43382f390da 0x3dc48585e90a6e 0x153629b890a8a8f) (w 0x133a2a9c0d90985 0x1a6c3aa417582ea 0x149e24285270a72 0x5ac00f8c3f1be1))) (q (q (w 0x15662ba8904803f 0xbcc432845f10cd 0x1d94435854d10e2 0x117e2f4890b022a) (w 0x21dc6d583e710d1 0x21ac22f85e90abb 0x14fc24d445f8a8e 0x219c24280cd0d2e)) (q (w 0x29bc14a886d05e6 0x242c2f480f705d6 0x187224dc54d08be 0x2b9c40f455f82e2) (w 0x219c09f84850016 0x17a443b82f310d2 0x117c48588570936 0x3de07b85470a9a)))) (q (q (q (w 0x3dc29185e905e5 0x122c71e40f79216 0xdf419142f39746 0x3da04bcb9f012e) (w 0x11ac1f240f78bbe 0xdf643a886b10d2 0x201c22fc157149d 0xe74359847b103e)) (q (w 0x21c46d5886510d2 0x2192245c87510d6 0x21d4435887104b6 0xef224dc86704b7) (w 0xef6435806f1cba 0xa5c35981031b55 0x13b2081c81f10d2 0x64415144ed8236))) (q (q (w 0x151e0b68c9a8323 0xe64157871d0439 0x3de2f380f6843b 0x18a408384050989) (w 0xbac4f8825908fa 0x49e093800888fb 0x4122a6c55d10d5 0x131c2444105863e)) (q (w 0x21ac6d588e9029e 0x3dc12c82eb13e2 0x128218fc85712e2 0xb54314863b08c6) (w 0x21944748749070e 0x1d94435848b10e2 0xc7c17589f1022a 0x96407b829512e2))))))) (q (q (q (q (q (q (w 0x46c223431f90ae 0xda41e24447820e 0x23a45488d330c52 0x21dc438886510de) (w 0x27c408a876510d6 0x25c40a08a4705d6 0x215c12c80f7088e 0x25c42a643c5863e)) (q (w 0x81a18fc31f078a 0x349c2618aa318b6 0xe1a1e2c15b0906 0x96401882eb13e2) (w 0x12862a988988917 0x122a27cc4f902b2 0xc7c42b8971078a 0x23a4244431f81ee))) (q (q (w 0x3dc17589f109ce 0xf1642b8259063e 0xdb419a82390ab1 0x191432183d906ae) (w 0x1d243f681d71522 0x21c4432886f11d2 0x504523886d10ee 0xf144b884470a16)) (q (w 0xc7c07b829510ae 0x3ee24280fa83af 0x63c32083291209 0x10cc07d8875159e) (w 0x18ec2de85bb080a 0x1d2419c83870c52 0x21c4432886f11d2 0x964537829510da)))) (q (q (q (w 0xb2a07dc2eb13e2 0x17e0b8805500be 0x75c18f80f701f5 0x21ba07dc97110ae) (w 0x21c44328869081a 0x35220c7c86d10ee 0x23a43be82a50bf6 0xa54436887110de)) (q (w 0x29bc1cc898910ae 0x3dc0a08a4705d6 0xa342d240fb81f6 0x166423e886883af) (w 0x233c0f983690b3a 0x1e841a9834d11d6 0x21c40178743022a 0x62e0c5886883e7))) (q (q (w 0x128211cccf101f5 0x18ec00640838106 0x13842dd8c56801b 0x7cc21a81cb026e) (w 0x21946d582d51a66 0x1d9407d886b0bda 0x1a3c0a08a47022a 0xbc43bf81db10e2)) (q (w 0x96407b886f07a6 0xe9a09bc23910ae 0x1f74200814901fe 0x13f404e816b00c2) (w 0x219403b881f09ca 0xa5443a81d7056a 0x1dfc08383990e3a 0x96443783d305e2))))) (q (q (q (q (w 0x139c0068a02813b 0x149403087ec801b 0x219400688690132 0xf4c17881370bda) (w 0x21c443781db0efe 0x8e4017874301f6 0x3642b825901ee 0x18605c842b1461)) (q (w 0x21c43f683e106a9 0xb5411983428173 0x2f9c432841b02e6 0x21ac05c806f10ce) (w 0x22d408a87a10eca 0x41c12983990db2 0x21dc12c83d305f2 0x21bc3bf8871001a))) (q (q (w 0x3fe11c80f710ae 0x12a420284bd10d1 0x41c5af8a21098e 0x134432413786d2) (w 0x21d40ebc01f099e 0x168c07f816b026e 0x22d40ed877f0b72 0x1e84438886f10ee)) (q (w 0xe6436c81150fa2 0x50452382eb13e2 0x215c12c80f70472 0x34c215400d801a) (w 0x13cc51881490882 0x18fc1a586c881a7 0x30841dc80290d82 0x44c0e58111190e)))) (q (q (q (w 0xb5c40380d310d2 0x1d4408a876508d6 0x96417589f1005e 0x5ec18040ff820e) (w 0x392400087290f12 0x18405f81488003 0x443484f31462 0xbc4083868f10ea)) (q (w 0x2744354001903e 0x207c000866b01fe 0xf4c09a819105e2 0x21bc12c81db0efe) (w 0x3ec2a8885710e2 0xe6438e81150f42 0xc40ad80f70472 0x592000c00d0a46))) (q (q (w 0x5fc030c35b0dd6 0xdb45d081b71732 0x21946d58cc107be 0x24c43885b90a46) (w 0x1d9405c8be70172 0xbc3a881150f42 0x2740eb886a813b 0xbe42d1813710ea)) (q (w 0x94c2dc88b5020e 0x76c3bf83d3026a 0x21c4437887704b2 0x4543e887a110ae) (w 0xbac4f883990db2 0x3dc11c8141148e 0x6000800d02b6 0x33c251828705b1)))))) (q (q (q (q (q (w 0x3600080f7052a 0x33c42a5409d8966 0x10dc32540bf801a 0x207a07dc377023e) (w 0x21a4202845f1b6a 0x11ec066873f100e 0x21d41f6836310ce 0xa54347886d10d6)) (q (w 0x1d742a5800110ae 0x3fe43880f7005e 0xa6c1f6833b1b75 0xa54436886b10ea) (w 0x3fc42b80010d1e 0xa4443240ff90e2 0x21b4435887512e2 0x3fc01787510a46))) (q (q (w 0x19342198236826f 0xac41188aab0f7a 0xa6c20982a508d6 0x1a3c436886b10ea) (w 0xe644c481150f82 0x148c000802f0ea2 0x3fc4378857026e 0x239a07fc87101ee)) (q (w 0xef408181ad0702 0x254407f88570002 0x21d443580f7005e 0x219c2f6825a8207) (w 0x40e07f8103026f 0x37ca0a4ccf101fd 0x1ba437886df0a8a 0x8d473b417b8dce)))) (q (q (q (w 0x168c1b684e0835b 0x1620dbc1db148a 0x15ec21c81b70b76 0x504523838b055e) (w 0xac40bd816480b3 0x6b402c80f1056e 0x4cc2f6886505ba 0x50452383991312)) (q (w 0x1a3c2a8886f03b6 0x166291886b08d6 0xd846a485fb0c69 0x348414c853f0c76) (w 0x4543e083f119d2 0x92c0ed8141148e 0x16440f81350c46 0x1d44291886b08d6))) (q (q (w 0x52443a886f005e 0x40c00080ff10ae 0x31a02cc87101ee 0x162063c8651b56) (w 0x32cc006409d813a 0x21a2078c0f700b2 0xb741b8846302ba 0x3c4438886b10ca)) (q (w 0x35242db8673098e 0x76c0a083c1148e 0x14fc2a5809d10de 0x407b8059001a) (w 0x2d1c432405990ae 0x21ac43a89710ae6 0x21c4437886d10ee 0x3dc02c81150f42))))) (q (q (q (q (w 0xda415d409d99e2 0x16e419a805b0b46 0x21b443b88750ae6 0x29bc1cc89890f42) (w 0x21c40a08a4705d6 0x16408a886f03b6 0x16e04e885701ee 0x154443b845710e9)) (q (w 0x291c438886f00b6 0x4540a087a10fa2 0x16442b8001013a 0x36ac08e405b81ee) (w 0x117c40389710a9a 0x1d943e883f5103e 0x414a854b022a 0x3dc437887110ae))) (q (q (w 0x33c4435805910ee 0x201c23681c8813b 0x207c291845f12e2 0x27408a87d107ea) (w 0x21ac07b886f10ae 0x33c4438805910ee 0x135c3dc80fa813b 0x8cc118817f0dda)) (q (w 0x1b641e38aa1049a 0x4541cc862b0f42 0x16c335800110da 0x16443b85b910d6) (w 0x215c04e81db10e2 0x13b2078c0f710de 0x133426b88690692 0x207c1b487b901f6)))) (q (q (q (w 0x9342d187790e22 0x1b64523854507ea 0xe640a0862b0fa2 0x15440ed85b9022a) (w 0x19ac42b800101e2 0x3dc437887100b6 0x274435805910ee 0x5fc199806081e3)) (q (w 0xe41198231141a 0x64c18c83c707a2 0x1d441cc871d0a46 0x10cc2bc4039805e) (w 0xc4c26b83770052 0x5942368bf106b6 0xe42a287790dd6 0xfd412685a30126))) (q (q (w 0x1b643a88a470172 0x18ac3b287a10fa2 0x4541cc802f0282 0x2740ed80f10a46) (w 0x21bc43b886b0b72 0x16442b800110e2 0xa602d866b01ee 0x1ac41a08599076d)) (q (w 0x1fb41ec860301be 0x15cc14682c910ca 0x21d44388cf110da 0x176400581e08073) (w 0x219c4b880cd01ce 0x2f141b9863b08e2 0x21b401c88071b76 0xa5443a8cf10a96)))))))) (q (q (q (q (q (q (q (w 0xa4000886f10e2 0x1d0c08a87c10f42 0x3dc1758a6f005e 0x2202cc0f7017e) (w 0x25c44af84831a4e 0x3dc0b7845f01b6 0x85a02dc02910ae 0x71c40f816b0992)) (q (w 0x11c443380cd10d2 0x16c4038dbb06e6 0x215c000854b10da 0x21dc43788710052) (w 0x1b6408a87d110ea 0xa54017875d0732 0x16e02c8cf101ee 0x694108863b013d))) (q (q (w 0x3340fa88670d62 0x219a030c8770f16 0x14e41e5848506f6 0xb4c0b584c71be2) (w 0x2194030886912be 0xa542a5886d12e2 0x21dc437887110ae 0xa402d800100b2)) (q (w 0x33c407b802f0ea2 0xd40df893e80b3 0x21940d687ed044a 0x21bc43a82cd0bda) (w 0x16428d885710e2 0x3dc000849d0d1e 0x16e1cc89890052 0x1fb41aa85130129)))) (q (q (q (w 0x1862dc81db1aee 0x5dc6dd829b08ad 0x16c443282d110d2 0x16e42d1836900c2) (w 0xa4000887510ee 0x26243e887a105f6 0x21c40a08a470732 0x16c08a886f03b6)) (q (w 0x16442b829501ee 0x16dc6a4886e80b7 0x152c1a784931606 0x215c00686310a7e) (w 0x50452380290002 0x3607b805900b6 0xf74038810d06f1 0x137c496860506a2))) (q (q (w 0x1fb413a864704ae 0x22d440f8d7706aa 0xa400f85b103ea 0x262408a87d10f42) (w 0x168c1b483990db2 0x21dc2dc885703b6 0x291c438886f001a 0x3dc02c805b0282)) (q (w 0x22d412081a480c3 0x1340b884cf03ea 0x36e429f806110ca 0x215c438886f10ee) (w 0x4543d080010052 0x50452383990db2 0x3407b805900b6 0x2a0a006ce330003))))) (q (q (q (q (w 0xa6273849f07de 0x4f418a848f139d 0x16634785f502de 0x21a202dc5e30001) (w 0x219c069844d0396 0x207c0b380df020e 0x76c02d886500ee 0x1c7415a802f12a2)) (q (w 0xbc43bf88750732 0x3442b825907a6 0x1ce202dc0f710de 0xee4366834b06de) (w 0x44c61081530c7e 0x103c64381cb0222 0x64440f80d310d2 0xc4291813508d6))) (q (q (w 0x76c43a805b02b6 0x1c74017875d0ea2 0x41c17589f10732 0x9641e982f10efe) (w 0x3dc437800d10ae 0x2cdc0c981dc80b7 0x215c14a805b1b76 0x400683990e3a)) (q (w 0x1860ec833e80b7 0x862038c86910de 0x1c42f6886516d6 0xbd403788690fda) (w 0xbc3a18857052a 0x400680f710de 0x9a038c86b00b6 0xc6411687ed00d6)))) (q (q (q (w 0xf2c0ed82a50136 0x131c186818703ba 0x1c44338317089a 0x21d442b801302ce) (w 0xe644c4802f12a2 0x3dc000886f001a 0x297a013c86b00b6 0x2b4055802500ce)) (q (w 0x8b43f6806b02da 0x76c152809b0632 0x5f432640258796 0x1ee43c3857f0372) (w 0x11dc18d86ef04fe 0x9443685ed10ca 0xe5c263829709b2 0x219c2358317089a))) (q (q (w 0x17d4013881f01be 0x21d442b80130d1e 0x4543e0802f12a2 0x21bc00683991312) (w 0x21ac02d80f70002 0x21b42f181d28027 0x4c291846b0bc2 0x4e435800110ea)) (q (w 0x152c43681930439 0x11ec013c5e1004b 0x16c0098dbb100e 0x3443a829510d6) (w 0x21b2009c0f70002 0xe6438e8875053e 0x340098059100e 0x178400040138002)))))) (q (q (q (q (q (w 0x92c1e640138026 0xbc42db83d31a92 0x55202cc6a50d42 0x64c007405b8276) (w 0x21bc43688e903b6 0xbac0a08a4714de 0x3442b868f01ee 0x91c30686e2801f)) (q (w 0x33c2518287050a 0x3dc14a854b001e 0x162007c0130002 0x291c437886b0082) (w 0x178400740138282 0x5ac1ff400f8002 0x19e29b800c8083 0x3846b480790435))) (q (q (w 0x219c1e885e310ca 0x152c14a80cd0892 0x29bc38e81150fa2 0xa940a08a4705d6) (w 0x1b6412681931312 0x76c18c88770732 0x3c436885710de 0x19c000800d01ee)) (q (w 0x3c0308868801f 0x3442b886f0002 0x2d428b400d81ee 0x32007c303082e) (w 0x210c000c0010bc2 0x18655083da801b 0x21bc3f6804710d1 0x19e1908104808f)))) (q (q (q (w 0x121435a83eb122d 0x1de1e584ae80e3 0xcac2dd836f0b45 0xcc1c0847110d2) (w 0x65c00488070666 0x3bc43380e501ba 0x21d4436886f10e2 0xbc3a885e906ea)) (q (w 0x344b88141148e 0x1ac042837e80f3 0x3407580788127 0x37410340798bc6) (w 0x17b403c40958346 0x26e2228bec80f3 0x2766258cef034d 0x2413684250a59))) (q (q (w 0x117204fc3590702 0x17b42a580ab803a 0x26e04d86ca815b 0x11b428a409f813e) (w 0x244038381016b 0x3bc43380e501ba 0xbc3a8835910d6 0x68c40f40bf801a)) (q (w 0x1e4077809e819b 0xfd406680b8813f 0x215c438886f10ee 0x21ac3d087d112e2) (w 0x152c006809f022a 0x27e2f680bf0bd2 0x27a05fc2970511 0xd24204409f8bc6))))) (q (q (q (q (w 0x219c0ca806d04ca 0xd844968325068a 0x35dc3f683c901de 0x26242d883eb0126) (w 0xe641b4839510ee 0xd640c6821307d2 0x210c437837510da 0x1e4000885710e2)) (q (w 0x1b604f85e912e2 0xf4c21c810904bd 0x7d40d2820904ea 0x21bc43b801f103e) (w 0x25c4000885710e2 0x27c05680790cd6 0x178c03685e900f2 0xb0c387406d8bda))) (q (q (w 0x24e2c3821480f3 0x225a04fc00105f9 0x21941ce80ad88da 0x27c433800d00da) (w 0x183a066c86b10e2 0x1602069c23d1c3a 0x6fc0d18d7716d6 0x210c036886510ae)) (q (w 0x242c43740e18002 0x21d417d890901a2 0x219c036886510da 0x3c6617850a81a3) (w 0x1cd207bc0d510d1 0x99207dc87b092a 0x14241db836d0812 0x25ec28587ed07b2)))) (q (q (q (w 0x77c2ad80eb0aea 0x2194358886f11d2 0x24243a0886700da 0xe9a07fc2fb147a) (w 0x100429d80dd0642 0x5ac274811b092e 0x3448580fe8207 0x21b404f80cd10ae)) (q (w 0x1b407b886481ff 0x2207bc0ef10ce 0x4160b580e50992 0xbc3a880f70019) (w 0x3de438886d01fe 0xecc17382a70c4d 0x12cc242841f0cf6 0x426273820a81ff))) (q (q (w 0x4362be800b0339 0x2b3a088c49d0d95 0x242430183b70b32 0x21bc17d87a50e82) (w 0x3c43f683d91216 0x21b443a86b10ae6 0x27e04f806d10ca 0x44e43880cd001a)) (q (w 0x18ec07c8c890a31 0x21dc3f681a507b2 0x219443680f110de 0x1b407f88671216) (w 0x1e2c259810903ea 0xbc3a882fb0f4a 0x334089800d10e2 0x3ac08240f181ee))))))) (q (q (q (q (q (q (w 0x3fe2648ae881f3 0x9545e282f70571 0x17ac125863b03ee 0x201c20284d319d2) (w 0x26401c87e90a2e 0x21bc07c85ad103e 0x2194436887510d2 0x1e942a5885710e2)) (q (w 0x1f0417d89090e82 0x1b4017875d022a 0x26612587128073 0x3c4006890b0071) (w 0x332082c0cd01ee 0x1cec027411381f2 0x120424e820b0222 0x44c2d6890b0a96))) (q (q (w 0x3c407b80cd1216 0x3c6082806d001a 0x3de1f185570551 0x5c4072882315d1) (w 0x4141c187ec820b 0x219443688750ae6 0xe0a089c06d10e2 0x3de3f68b6b01ee)) (q (w 0x21c4432886d020a 0xbec4b5874100da 0x46e00680f1019a 0x1544338463061d) (w 0x215c281887700be 0x65a08ec06d10ca 0x21dc43386b10592 0x207c08e813f01de)))) (q (q (q (w 0x256c4cc87ed0346 0xbc0a083830eba 0x21b443a88690ae6 0x1b442b887110ca) (w 0x3407880cd0267 0x150c06b41358236 0x207c08e813f10ee 0x215c432886d10d2)) (q (w 0x256c017875d00da 0x3bc43381411332 0x46c066817501af 0x21b208dc135001a) (w 0x1b4438886501ee 0x25ac3a0811b01ef 0x33c4078c0f105f6 0x21a42f384428237))) (q (q (w 0x1d208ec1a3020a 0x25ac08e87ed035a 0x46c00680cd05f6 0x1b4432885701e2) (w 0x28d429c407590e2 0xd2066c1710a0e 0x3342468493146a 0x21bc1ec80e0819b)) (q (w 0x1b443287ed10d2 0x210c07581c081c3 0x37444c40f18002 0x403a88430237) (w 0x210c0898132826b 0xc406841138002 0x27c01c40d180ea 0x242c06880011086))))) (q (q (q (q (w 0xe6078811301e2 0x27e43580bf10d1 0x210a05fc00105c5 0x3460008075012a) (w 0x1b442b811d10c9 0x210c01c80d119e2 0x3c609a80d18002 0x10fc2f3810301c1)) (q (w 0x1d4421806d100e 0x33c405f80e18002 0x21c401c80d101e2 0x2fe1b486168073) (w 0x442180950235 0x133c06680d6812b 0x44218039012a 0x34aa068c07502b6))) (q (q (w 0x35e02a8c33091a 0x34406b85e70b59 0x56c03680cd099e 0x34603a8039012a) (w 0x25400080f91085 0x25ac06880f681e3 0x1d407882fb0e82 0x3c407080fe81e3)) (q (w 0x25403c887101ca 0x56c00088430072 0x1e40e2807501a2 0x56c01c809501a2) (w 0x600080751086 0x177c00040399c66 0x1e60d0800c80eb 0x3464348d8d100d)))) (q (q (q (w 0x89c3b5832d1205 0x35440840e181f6 0x185a078c809101a 0x25ec07bc4c5018a) (w 0x3241b480ef01d6 0x28f41ba886f031a 0xe403a806d05f6 0x1d600085e1001a)) (q (w 0x18d42db85551a91 0x34fc31d822b08c6 0x139c3a280590dfe 0x166000807500da) (w 0x16445a824b0559 0x88c10f8189045a 0x21b45b5837510de 0x34243c5806d10ae))) (q (q (w 0x28f436c81150f82 0xe644c4887505f6 0x471985df020a 0x16603c800d00ea) (w 0x21a443781d91c65 0x177c036885710ca 0x202cc0590002 0x21a202cc0590bc2)) (q (w 0x1b442b88650886 0x1fb4077810a80f3 0x21b403688650346 0x3e600680010bc2) (w 0x264c5ac84630045 0x215c318820b0026 0x1fb46a180f90e06 0xe407788671abe)))))) (q (q (q (q (q (w 0x1d04432809510d6 0x21b42ef806d05f6 0x3468481e30bc2 0x4e000805900ea) (w 0x11a4232827d0af1 0x22d41c681730cae 0x4c43b844b03ea 0x1b643a080f9103e)) (q (w 0xe6417d87650fa2 0x177c432866b022a 0x219c04a886b0072 0x164006800101de) (w 0x762009c06d00ea 0xe400988690bc2 0x1b442b886510de 0x1172009c0010bbe))) (q (q (w 0xb6c2ec4023813a 0xda412587d10982 0xaac1e98115020e 0x21b41ba8b6b03f6) (w 0x177c432886f10ee 0x4240fa80cd0072 0x3bc43380130082 0x3400085e11a12)) (q (w 0x215c036807500b2 0xe42ef8078801b 0x1640098041001a 0x3616780018002) (w 0x4e454882d07d1 0xbbc25c80cb13ed 0x22aa01cc001188e 0xc1400040138026)))) (q (q (q (w 0x1b60f4800080b3 0x203ac1ef0001 0x1884000407983da 0x32e0988000812b) (w 0x207cc12d0001 0xb9400040fb8252 0x40e170800081ff 0x2084c1190001)) (q (w 0xba4000410b824a 0x46617680008227 0x208dc30b0001 0x9ac000411d85de) (w 0x45e08b8000824b 0x2094c1eb0001 0x79c000412d84de 0x4ce18480008263))) (q (q (w 0x209ac3070001 0x19bc000413b935a 0x4fe25b8000827b 0x20a4cbad0001) (w 0x1dbc0004155989e 0x5de35d800082cb 0x302a0bdc4bb0001 0x3124000417d801a)) (q (w 0x6366c2800082ff 0x20c8c6d70001 0x134400041958dee 0x67626d8000832f) (w 0x20d0ce230001 0x2a6c00041a58b96 0x6de26e8000835b 0x20dcc7bf0001))))) (q (q (q (q (w 0x13ac00041bf9b82 0x71e27b8000838b 0x20e5c7170001 0x13ec00041d391f6) (w 0x766514800083af 0x20edcb410001 0x1cc00041df89fe 0x78613b800080e7)) (q (w 0x2097c12f0001 0xefc0004147828e 0x79e213800083c7 0x20f4ca3b0001) (w 0x5400041eb968a 0x7b622a8000802b 0x2010c0210001 0x3413041ef8ec6))) (q (q (w 0x7ce2108000801b 0x20faca8f0001 0xb400041f7840a 0x7ee2828000805b) (w 0x2102c2df0001 0x331c000420b917a 0x85e2868000842b 0x210cc51d0001)) (q (w 0x6f4000421b8a42 0x6060c08000837b 0x210ec99d0001 0x33d4000404b8096) (w 0x38e0718000844b 0x2113cc690001 0xa0c000406580ca 0x325427983ba8003)))) (q (q (q (w 0x13d4004422b8236 0x1c12119c41f0846 0x14ba081c103096a 0x107c11986690d02) (w 0x209cc6b90272 0x6640f640018266 0x349c3ad41998582 0x8d617881188467)) (q (w 0x8e643d85331141 0x45e08b80e30431 0x65e0c38133032d 0x1e40eb80c303dd) (w 0x25c4119407981f2 0x1e40c080f90187 0x38cc12d4079837a 0x21f20ebc1bd10ce))) (q (q (w 0x356454889b01aa 0x219a0ebc97103ad 0x8ce0de8971039e 0x11ac28f840f0815) (w 0x21bc43382330d7e 0x6f448581d712e2 0xbac4c080d500f2 0x6f4433807912e2)) (q (w 0x219c70583c281ab 0x75e43580f9037a 0x564119cd270985 0x75c0ad808f047b) (w 0x8ea0ebc0f91216 0x1d4443380db03ca 0x1132120c1bd005e 0x90410b8875052e))))))))) (q (q (q (q (q (q (q (q (w 0x1d940eb80d510ce 0x21ac0de8971022a 0x21d423583ae81ab 0x75c0de80d510ce) (w 0x85e0f2811e81ab 0x4ea06ac0d510d5 0x81c0ac824181b6 0x20e0ad820b0106)) (q (w 0x354126c15b09f1 0x36c719839284a7 0x4244f581bd0276 0x20c0eb825312e2) (w 0x268400441d781aa 0x203c06c80db02fa 0xbc196875107aa 0x22a4458897110fa))) (q (q (w 0x219c06a815b03ae 0x38cc0e040d5837a 0xa4a06ac0d501d6 0x19b40d9417d81f6) (w 0x2424207830f0ab6 0x22ac17d82050a82 0x22a4196889b0a96 0x4ec0ac41b3911a)) (q (w 0xe469382188383 0xe64b8890b01f2 0x59c08087070355 0x8640798463042a) (w 0x219c0ac8d270786 0x40607c821b037a 0x25421282190429 0xe4080808713ee)))) (q (q (q (w 0x25c448580f901aa 0xf0c09182508073 0x5fa080c86704ca 0x101408041238456) (w 0xe400180db13ee 0x3e40de89711216 0x11b40e7403990d6 0x5fe15f88648203)) (q (w 0x3c406c821903dd 0xbc3a888670202 0x75e01c8971037a 0x25404381570355) (w 0x6f406c82190e26 0x4b40628ce8810f 0x86c04d808701e6 0x6f406a81d71c66))) (q (q (w 0x21e01c890b0a96 0x20c204dc10101e1 0x98c1e7811f0516 0x38cc01185fd04d2) (w 0x1d4400280db0136 0x45401780870eca 0x3544b8890b0a96 0x21e01c81bd10ce)) (q (w 0x99a080c0db0135 0x21c4b8890b020e 0x55e0de88670072 0x53c08f80db04d1) (w 0x8c38989eb012a 0x242c2a581571c66 0x42401c81bd01aa 0x25c4043810b01f6))))) (q (q (q (q (w 0x103c132403990d6 0x22a443e832d1136 0x5644858232810f 0xe40ad80f9011e) (w 0x934080813a811f 0x219c043802f0ea2 0xe2043c971037a 0x2040c34101849a)) (q (w 0x3fc04a819b0036 0x242c2a581770e26 0x23c04381bd0a52 0x3ec08480d50072) (w 0x21ba00dc1010216 0x22cc43e890b028a 0x42400d88271136 0x23c4b88101020e))) (q (q (w 0x287200dc0390106 0x8410a40398252 0x408c40818072 0x38cc2e08197022e) (w 0x606a801b0332 0xbec51e8e33031d 0x6f42a5820512e2 0x6c06a80811216)) (q (w 0x25c40fe40018002 0x20e08381bd1216 0x404184b30409 0x35400d8081037a) (w 0x138c20e84be8003 0x20e36a85d88037 0x38cc35084590981 0x324437408789ce)))) (q (q (q (w 0x20e0418112811f 0x117204ac6b108e9 0x164a064c0cf0206 0x32404340d5839a) (w 0x21e259890b0c62 0x34ac1fc86530491 0x3e40de80c28193 0x269c07040c38302)) (q (w 0x26840ac88750116 0x34443a408b837a 0x1d44070c86701a3 0x5bc03c81bd005e) (w 0x1d444b888670116 0x403c81bd005e 0xed41b884aa8117 0x14d443283cb0386))) (q (q (w 0xa240a184c7126e 0x219c000808b020e 0xbc3ae87510e86 0xbec48489710472) (w 0x22e0de80791216 0xbac045846304f5 0x1e671981bd00f2 0x992045c0f90479)) (q (w 0x144407fc4050d62 0x3fc338410190ce 0x242c2a5801b0202 0x219c03c80f912e2) (w 0x56200dc001037a 0x3fe0b780d90986 0xf52080c36710a1 0x40e40388750d62)))))) (q (q (q (q (q (w 0x219c017875101fe 0x3fe4b88001037a 0xe6438e80990539 0x4543e08dbb0202) (w 0x6c03c81bd0482 0x3fc085890b0a96 0x5bc045401b9c66 0x6da03cc90b0002)) (q (w 0x8dc2318a111926 0x219c4fb84050c5a 0x6f464d4099837a 0x21c04c81b881ff) (w 0x22c061816b02ee 0x3fc2a580010036 0x25c4017875100f2 0x74404740799216))) (q (q (w 0x129c3f6408783de 0x21bc438886510d2 0x142c4b8807910da 0x6f4433890b0002) (w 0x41c0fe40799c66 0x1e407c808b92e2 0x21da04cc1bd1216 0x2194434881f028a)) (q (w 0x38cc08880c390de 0x152c4b880010132 0x41c07c81090036 0x60de890b00f2) (w 0x20a00dc09510e9 0xd5c3f640798d0a 0x25601c80008107 0x2540e589710035)))) (q (q (q (w 0x448582fb1212 0x38cc000817d037a 0x6c01080008037 0x22c0008039023a) (w 0x204485854b040a 0x600081bd0036 0x219443b81f910d1 0x20c43b401b90de)) (q (w 0xe6437887110ca 0x21a2040c46311a9 0x210a041c8770166 0x33c4000408b8546) (w 0x210c188886e8003 0x93a04ac86d10ea 0xcdc2bb82a30666 0x21bc3be81930426))) (q (q (w 0x87a04cc86d10ee 0xcda059c2fb12d6 0x1d437e40ff885a 0x83c2ee4101870a) (w 0x32c03a81010232 0x67c0f6411196e2 0xe2437e41138582 0x38c03681490b9e)) (q (w 0x40434f8118822f 0x1d603a8b710196 0x2b92032c06d00c9 0xb045df81ed0b1e) (w 0x14bc4f782208197 0x16416c4101946a 0xda402285348233 0x139c1ae86170876))))) (q (q (q (q (w 0xa61c780290a22 0x132c0d481830ec1 0x8940e2404583da 0x49a094c0010702) (w 0xe5c0a941278702 0xcbc587836b014a 0x56400b8090814b 0x2402881da8287)) (q (w 0x4bc076899303de 0x5620a2c00101f2 0x55e09d8149983a 0x34ca0b5c0e701da) (w 0x606432886b052e 0x60e438802f12a2 0x42a78093028a 0x28720a2c8670bce))) (q (q (w 0x5aa0c7c11300e6 0x63c0a2416b82da 0x5a60b4820a828b 0x4ea0c7c1e311cd) (w 0x12b40c7819781da 0x5a40a2800110ce 0x27bc1914145962e 0x4bc03389930012)) (q (w 0x153c04981830002 0x19e43385e70002 0xc002827302f5 0x46400080670333) (w 0xeb435340678bce 0x9cc05e814d169a 0x19c0f9811b16ae 0x44338093032e)))) (q (q (q (w 0x19e2f381190a9e 0x1cc43380e91435 0x7ba033c0670226 0x1740e8819701ce) (w 0x19c58b8d7710ce 0x22033c001028a 0x602049c1490a8e 0x24c05ec871025e)) (q (w 0x5a401789510002 0x99a0a2c0010332 0x5140a4c10701f2 0x2dac059414588a2) (w 0x35dc0f781d10167 0x5ec0028b08829b 0x5a6000814d000e 0x5ea0cbc1450292))) (q (q (w 0x1cc2f380010042 0x4640cb81490226 0x19920a4c0670bce 0x1ac44038dab08da) (w 0x3640cbc45110d6 0x78c0a480670012 0x66e06d81968333 0x6660a480670332)) (q (w 0x5120c0c18110e1 0x4ea0a2c0670232 0x19c0a281990336 0x3640bc41458292) (w 0x50c584800903e6 0x74402e41998002 0x664002819b83de 0x5240b4800103c6))))))) (q (q (q (q (q (q (w 0x5a600081451aee 0x5a407c81090295 0x40a28263080e 0x4720a2c14900ce) (w 0x3dc112814b8b66 0x12b40c1807580ea 0x45c09d40f78002 0x3da08bc0fb01f2)) (q (w 0x46c0c040f7835a 0xbc4a880f703ce 0x1d600084ad00ea 0x45c03a806501c5) (w 0x11440a48145095a 0x2392032c00100ce 0x2f4004406783c6 0x1d601789510002))) (q (q (w 0x16246b082450151 0x116c20c83a30cce 0x15340b284c1089e 0x7bc02881310086) (w 0x1d403d81e1000e 0x3b403780650002 0x1532037c867031e 0x1d60008009025e)) (q (w 0x1ee03d854702b1 0x1ec2f3806500e9 0x7c203ac06f08a2 0x7140f78273030a) (w 0x1ec03a8005017b 0x403784510bce 0x1d630b854c80df 0x3de0008b090389)))) (q (q (q (w 0x407b80070299 0x53208bc5e700de 0x40378117000a 0x45e0cb886680df) (w 0x45a08dc0d901ce 0x2408bc0db01da 0x51603781e30236 0x4c20a8dab029d)) (q (w 0x7bc6e881d100a2 0x514032811b0012 0x1c64455401380de 0x1bc08b80128237) (w 0x7bc287811c8027 0x35dc037805d03a2 0x66a08bc0010026 0x4c08b80051aee))) (q (q (w 0x1532009c00100de 0x194009806f81f2 0x47402880748027 0x19400480ef0042) (w 0x12c43840758026 0x3940758074822f 0x4e032806f0026 0x23a439340658bda)) (q (w 0x1f4192886d1086 0x140406f832102f2 0x4c1c0821d0002 0x1be03282eb14de) (w 0x21c443582970589 0x7cc03780930fda 0x144017827312a2 0x240f781190702))))) (q (q (q (q (w 0xeba037c0130bd2 0xe042b3801d0102 0x210c004819303c6 0x4c000886b10da) (w 0x11a03ac06f00ca 0x78c1c0807b1aee 0x21c443b886b0012 0x4c000806f00ea)) (q (w 0x17a4584817a808f 0x262037c0070002 0x1c7443888430bd2 0x1bc1758a6f0732) (w 0x4c00080e710ce 0x752023c04700ca 0x1d44403846d0786 0x36c433886b005e))) (q (q (w 0x27a023c04701da 0x1964338109020e 0x1be07c813b01da 0x118c28a4047808e) (w 0xbc03987510196 0x17b40ef81290012 0x3bc1ac80010bd2 0x4a203ac013008e)) (q (w 0x2b41d7407d824e 0x1f4077886710d6 0x11c009807506b2 0x4e02383590276) (w 0x21ac236873310c9 0x7ac0ec8369098e 0x21c406c80c5100e 0x148c01881a50012)))) (q (q (q (w 0x56c0ac801700d6 0x56c0258158808f 0x2d4435404b90e2 0x36440385230062) (w 0x12e01787510096 0x12a03ac0a310c9 0x12e0098047808e 0x20604289a71131)) (q (w 0x5c025809f843a 0x12e009815b02b2 0x28e0848241040d 0xe72009c0130096) (w 0x21c443588751cba 0x4c24d801310ca 0x2562f680948097 0x41758a6f031e))) (q (q (w 0x2b6438804b0026 0x241c880d9100d 0x219c421804b0702 0x12e0098875015a) (w 0x11ac02583e510d1 0x21ac43a80ad10ce 0xf0c28a404b8026 0x354c017875110d6)) (q (w 0x12c07680db10ce 0xdf2025c06f0026 0x3bc433825b00fa 0x12c075804b0026) (w 0x11a009c04b02fa 0x45a023c0130146 0x12e0ad815901ca 0x56400b809f008d)))))) (q (q (q (q (q (w 0x4e009815b0146 0x1df40c98571064d 0x11e421886d11d2 0x2a41218615045d) (w 0x48c278809680df 0x350c037407d8bc2 0x37c053807d02f2 0x76c0ac845b0832)) (q (w 0x10c0248617098a 0x4c0f7800900a2 0xcc45fb820c8087 0x64c39388070546) (w 0x1c74537886d11d2 0x2194434839905d6 0x178406f886b1086 0x4004803303c6))) (q (q (w 0x282019c0430026 0x240f1807b0bc2 0x4c00080430066 0xcc2ef812e8067) (w 0x26a021c0010026 0x22a2037c02f0ea2 0x1bc43e884b0236 0x219c02185df0bc2)) (q (w 0x401980d901ce 0x10bc46e40338026 0xe6438e811f0d22 0x10c21e884a8087) (w 0xe646dd871d0bc2 0x185c0ed84c701be 0x40f7800900a2 0x78c00440438026)))) (q (q (q (w 0x1f62f0801280df 0x504523806f010d 0xce03e80330086 0x4a021c3c310cd) (w 0x1c07b80878bbe 0xc6443640338066 0x404380bc812f 0xce01980050006)) (q (w 0x27ac10b409b81de 0x27e6e8870902da 0x840f2804310d5 0x185c028821501ba) (w 0x409780ef0eb6 0x223a021c0870066 0x73c0e8889101fe 0x118c0f68189044e))) (q (q (w 0x1cc3478dd30582 0x6cc45840a78bc2 0x3bc053801910fa 0x178400081df0012) (w 0x4c408e401981d6 0xb040108a1d030e 0x42f08045057a 0xcc04380430032)) (q (w 0x27c39240458026 0x3940f280091ade 0xbc4a8875101ba 0x10c00c809b008a) (w 0x3ac0098033010e 0x4e00985e30066 0x6601787510a29 0xce076813b0025))))) (q (q (q (q (w 0xcc00980f900c9 0x4bc0d2875a8027 0x10e02481ee8067 0x21c019807d02fd) (w 0x56c000815900d6 0x4c05180130062 0x56400b80808067 0x28c00bc15b043a)) (q (w 0x562009c0130066 0x10c05e403380fe 0x7a45b880088087 0x177c0888008808b) (w 0x114273806701d2 0x2c240a540458026 0x4ac03780c503d6 0x1140958a1d008a))) (q (q (w 0x1960778066808b 0x4c02a84630031 0x207c26a88688033 0xf4052407d90ee) (w 0x103c144815304ca 0x27ec0788da508ce 0x88c03e85e7039e 0x1d0c3a8875d1312)) (q (w 0x219c058802f0732 0x1ac08e81d10032 0x40b881591612 0x1bc02280650026) (w 0x177c6bb401983c6 0x42f3803d80ba 0x64584811d03a2 0x1e3450e401983c6)))) (q (q (q (w 0x2dac48d40458026 0x1ae43288670fda 0x177c2f3802f0e86 0x6402280650002) (w 0x201c1c888748033 0x210c0488175008b 0x40f1806710ce 0x19600c801302aa)) (q (w 0x19407285df022d 0x66009801902aa 0x1960b8808502b1 0x21d200cc5e90031) (w 0x201c43b88690b06 0x178404740679b76 0x50452380b31aee 0x7bc0e880510b5e))) (q (q (w 0x400c800900be 0x1e34004407d8026 0x13443b407f8026 0x1df2040c86f10ca) (w 0x176c11686190ae2 0x74409883f700ba 0x7bc2f084b10202 0x41758a6f017a)) (q (w 0xec0ee405d8026 0x2dac437886909aa 0x174432881f10ee 0x1fc08a87a10102) (w 0xee03e80010032 0x4c01d804302a9 0xee07980010032 0x6401d800701ed)))))))) (q (q (q (q (q (q (w 0x6ec37f86488077 0x7b411f89c90b1a 0x408982c1095a 0x21c4292886880bb) (w 0x144443287ed10de 0x1f601787430852 0x21945b580290141 0x1f42f0802f0e86)) (q (w 0x1e34000807300ba 0x35dc01c40298026 0x1d405f80a080bb 0x17203ac5e116d6) (w 0x1e3401480750f1a 0x6401d80ef0012 0xec07280010026 0x21b40c985668053))) (q (q (w 0x121423083251086 0x6400085ed0026 0xbfa01dc029003a 0xec6dd85e3012a) (w 0x42f682eb14de 0x3cc01dc0290032 0x219c0c5884280bb 0x1444003817b0496)) (q (w 0xbc3a880d1027e 0x409f851110ce 0xec02e80190026 0x178c04c8870800f) (w 0xe6438e80010bda 0x219c42182eb14de 0xec00c80070052 0xee0228842800f)))) (q (q (q (w 0x4740c481d106c1 0x178c01081ed1aee 0x77c00480730582 0x8600980650002) (w 0x1d74132807702a5 0xbc20784d506be 0x21bc434881f10e2 0x35dc43b8867022e)) (q (w 0x8407280650bc6 0x4c00f81290002 0x1d4409480e08043 0x1c0778021005e) (w 0xca003c0190052 0x2dac04b401982e2 0x179c00c80011086 0x140f781d10026))) (q (q (w 0x405e85e9000e 0x3ac00380050006 0x1bc0214003800e 0x5bc0ac80d901b6) (w 0xc000801301ba 0x20341c888a48007 0x4ec00140079092 0x14e41fe87548033)) (q (w 0x219c0e784630a7a 0x35c68f801901da 0xc07c81090bce 0x1a010c01302e2) (w 0x3e402a846307ca 0x3ac07688670006 0x3b443380670026 0xc07c801901d6))))) (q (q (q (q (w 0x2fd424b40078042 0xe6c37e86890806 0x4c6198d6b0bbe 0x8600180fb01f2) (w 0x74403680e30079 0x862f380010042 0x1d0c2ef852700d5 0x400985e7005e)) (q (w 0x1e00380190042 0x21b43f6859f10e1 0x219c010c84310ca 0xc0a880068053) (w 0xec0768866800f 0xee041881e8067 0x6400380eb0065 0x7f42428abc800f))) (q (q (w 0x1d7400487e9080a 0x3ec0838013005e 0xc00380f90216 0x1c019813a800f) (w 0x3ac00c40078006 0x219a003c0070067 0x36c00c403b8076 0x662f48007800e)) (q (w 0x21a4207846f008d 0xbc3a8807110ce 0x1c2f682eb14de 0xc07c80010026) (w 0x42c07d8ae90032 0x25443840138006 0x1c00082eb14de 0x1a009c0130032)))) (q (q (q (w 0xcc00940078bc6 0x3b401d4007800e 0x41c09d802f0eba 0xc003810901f2) (w 0x21b404681028007 0x18c40694007900e 0x16400881868027 0x14fc0e880788023)) (q (w 0xdc42dc88c90b46 0x13c22d825c8033 0x342409e83b30d0a 0xc09281f70bc2) (w 0x107c0c688e68067 0x179c23f855d0077 0xf601880030bbe 0xc4388031018d))) (q (q (w 0x53c26384108087 0x36ac018855d01f2 0xa8a021c0030086 0x3a022c3b30496) (w 0xebc266847308f2 0x1c740b9804510d2 0xbc1cc875d12a2 0x21dc2a5886d0326)) (q (w 0x21bc021805b0bc2 0x44328003007a 0x10c2007c03108a2 0xf601885df0bce) (w 0x21d423d803107e5 0xf4013880710d6 0x3c6dd887508f6 0x210c40380010006)))))) (q (q (q (q (w 0x179c0cb400f90d6 0x9e2ef800f10ce 0x5640ff80c110d1 0x56c10381090416) (w 0x11b400185df004e 0x201c435800f10ce 0x21ac23681ae804f 0x140e34031900e)) (q (w 0x2264084807b0a56 0x160018001040e 0x36ac01ec5e10369 0x219401380050062) (w 0x21ac007886708da 0x2dac1474005900e 0x401d810d1aee 0x179c43680030bbe))) (q (q (w 0x118c064853c801f 0x219c01081710392 0x42ef85e7001e 0x3e00288430006) (w 0xf2c6bb8b6b0055 0x2b141b8878d0b72 0x21a409d800910ee 0x2ec076834f0016)) (q (w 0x21940008871095a 0xc24280e710de 0x64c1388044804f 0x3f412e886d1a52) (w 0x10402d85e11a12 0xc0008485004e 0xf643c188688057 0x35dc3f68b6b03b6)))) (q (q (q (w 0x2c0c01a85b7073e 0xd3c249868912ce 0x21bc4328631093a 0x400184ad10e2) (w 0x41c11a82088063 0x30c40f84d503a2 0x3340ba88690036 0x21dc08a87a1009a)) (q (w 0x219400088710062 0x1a240d3401b90de 0xc31883471736 0x1c7453781b0806b) (w 0x1ac41cc82eb04ca 0x219c00d85e110da 0x4432800f0056 0x702007c0051086))) (w 0x39c076801b822e 0x15cc034802b82e2 0x42f3886d0326 0x3b90e2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,115),(2,123159128227992),(3,5030607098808817632620070750838831),(5,995415378846400626),(6,4206091864026900660242),(7,136903023575192),(8,76473081337668295543947378),(9,5132066194593862289307870346543218),(10,12281856078),(11,123159195107361),(12,60152678590559624766565062447746211919),(13,131952133947526),(14,1728719),(15,136904298848413),(16,72544035606993245336952879),(17,76473745587107379572523122),(18,579425456084811334407837638703),(19,9187559541275887329486),(20,72544035643035239046053935),(21,131956496588945),(22,139103321907373),(23,428),(24,9335174029561349021902),(25,1085491219684507831),(26,139104932995297),(27,6125438744705404038538038238920710),(28,9298240005716868988976),(29,72544220160020515750797367),(30,132497057439823),(31,76473745551076932749303922),(32,136905372737693),(33,1121528263040680033),(37,131953677516833),(38,111230030490288337657126959),(41,5906292818),(43,1008919575893082144),(45,9335174030109829611634),(47,139103322169489),(48,4237642504136547623886238370229647202535022673),(49,132506252435609),(52,8855085730906832756774),(68,9335174026811630264434),(69,170436516528166),(73,7896026203352063942790),(78,76473745551076383328977010),(80,70730646931632093450600495),(85,1139547610090692722),(92,111230030490288337657274415),(103,1139547610090455154),(106,1080992019110232201),(124,1794203),(130,123709756465297),(132,1286299),(135,4464625524579582279735),(138,413),(139,16107323535),(140,1139547611030438069),(142,11946770586),(144,986401031759044747),(146,12282388594),(150,12013690994),(153,16980091053),(154,12684992669),(155,9150666051479133667360),(156,623996741834741925980799418482),(157,1269894),(158,124258908299378),(160,416),(161,7600779218980774690863),(163,16174719090),(170,15100780686),(171,87970729304198),(174,9335174024612539990130),(175,76473745650164368942637170),(176,123155772473377),(177,436897547668365329),(181,14429659281),(187,136904365744242),(200,101167352037490),(202,1017914133247639666),(206,1099006961804787759),(208,16980091048),(209,12282208401),(220,1135006074090520730),(223,12617777309),(226,1053940179675463727),(227,8633769856713981050927),(233,15772041355),(237,14765744330),(250,14698381490),(251,12282126450),(253,8633923003842873409583),(256,309519165923789312967598931985),(257,1139547609419292786),(258,1017933376915955826),(259,123155772538913),(261,16979853469),(264,188022394642502),(266,14698299562),(270,13892845707),(276,136904768463029),(285,12618608891993197838423),(288,1269913),(291,1139547610761625714),(301,9150666047629633970208),(302,72846267147486191104483442),(312,311),(320,12987052816778589241376),(336,170428060852262),(377,9187564028380088311922),(414,36574175471421784959795225),(443,563013732679901276),(448,14698537099),(460,432),(464,1139547610023583904),(466,544997684231667760),(471,1135026959375073312),(499,563003285842821152),(509,3691397158),(527,120410953375858),(549,138548934877277),(553,76473745627640326176055410),(558,1139547610090717298),(575,76473745627646373356224626),(579,9335174026807401980018),(594,56628607377455),(598,1080992568866095151),(648,1139534415481421978),(657,704545),(658,100949475383917387656323089),(662,1139547609016713330),(664,72846082648517507166765170),(676,1121515066619011186),(687,9298172442926432616593),(757,134155586912370),(768,12987588745134581940303),(770,1657386792527921200),(775,9335174018562608398450),(776,1139547609687761010),(777,12618036865563303231567),(792,139104933027954),(808,1711436585663037500),(831,1139534964968824946),(853,76473745654661923538010226),(881,1139547610493157490),(895,132506252378321),(910,3547447),(929,3514703),(936,3514711),(943,1139547610493419634),(954,9335174016363585175666),(1041,120407261847691),(1124,109412398870107956041179215),(1182,139104596893867),(1220,3547439),(1235,10268786822),(1247,2892111),(1294,1499274),(1315,3416427),(1489,136903761952921),(1514,2974049),(1573,981904030141407378),(1602,76473561110659443088392348),(1668,1974499),(1680,134154512908402),(1711,100949106403997718168330257),(1720,309519165923789313519502458912),(1723,131951059410991),(1740,136901614297260),(1757,136351656902713),(1826,1121530463137374361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568065 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xec43385e7000d 0x1442188650002 0x219a01dc00f10ea 0x177c01d4007800e) (w 0x3e420f85108077 0xbc3a18524808b 0x17c3f6804510d2 0x11e43780030002)) (q (w 0x4543d0802b0099 0x21bc000804710ee 0x11c4087402b90e2 0x2194001802b10ce) (w 0x36ec0028843100e 0xae01d800f10ea 0x2c29a84630049 0x433f80450dfe))) (q (q (w 0x11600185e10a96 0x2c012846304b9 0x210c00080450272 0xc2f0854b10ea) (w 0xec01585e1000e 0x140078dbb10ea 0x3bc002c0011086 0x4940e98a1c800f)) (q (w 0x12007c0030017 0x852005c0030016 0x6746cc809d127a 0x18c408c80130a5a) (w 0x4e00181250002 0x1446b884c703b5 0x7d450e804b05e2 0xc09280f9042a)))) (q (q (q (w 0x23245ea8600804b 0x814434853f099a 0x21bc0098877004a 0x219400188710016) (w 0x1c433846d000a 0x11b401e880710d6 0x201c432800710ce 0x178411d400790d6)) (q (w 0x1fb40d1820704b6 0x219c01781630ea2 0x1c43a847b01de 0x14403886510d6) (w 0x3c0198026800f 0x8a42b181948017 0x49407c81f50372 0xaf409d81b88027))) (q (q (w 0x8142b5819101d6 0x12b408b81550026 0x7dc09280010062 0x4e005800f0006) (w 0x51c10280f90371 0x4c02080351a12 0x2e00181250016 0xb4256801103f5)) (q (w 0x1c00780030002 0x4144344011800a 0x4443b804d0032 0x21bc092886510e2) (w 0x50452381150f42 0x1c007800b0006 0x4f2008c001000a 0x21b42a58613080a))))) (q (q (q (q (w 0xbc3a880110bc2 0x3c077886708e2 0x14003800b10ea 0x160018865100e) (w 0x21b443a81930679 0x1e403884310e2 0x12005c5ed0009 0xc055400f8bd2)) (q (w 0x92c04540118a96 0x407c8381038a 0xc00283b1002a 0x133403083e68027) (w 0x1f443d08003075e 0x21bc2dc8869022a 0x1214625401990ee 0x18ec341819d0bd6))) (q (q (w 0x135430283770ae2 0x7c2af881f1aee 0x21c42dc801910d6 0x4543d0854b0cd6) (w 0x21b4437801110ee 0x4643480010006 0x440c982710025 0xec400a884310da)) (q (w 0x178c005800f0002 0x1292007c003000a 0xec400a88431b76 0x21b40078003000a) (w 0x1a007c0010016 0x81c2f183a10bda 0xec400a80010416 0x148c0ad8003000a)))) (q (q (q (w 0xdc3284007801e 0x3431d82310b8a 0x101405b83331a42 0x3d415980530422) (w 0xa84438824b04f2 0x1c743a885e30116 0xe6401787d11312 0x2c4368193022a)) (q (w 0x4403800710ee 0x5400788430a46 0x1600180050762 0x1dd40d085cf048d) (w 0x1400185490406 0x140018453000f 0x361b280d48017 0x3e438857300d1))) (q (q (w 0x460028003090d 0x2e8c72284ef0c1d 0xc08c815d0c62 0x162c3af4013800a) (w 0xc22e86ab0932 0x7401f4015800a 0x33c22e812d0046 0x21aa00cc0050006)) (q (w 0x37c002401d875e 0xea45d1875e803f 0x4cc01182470ac6 0x17b40c3803f0c22) (w 0x18c408c8e45033a 0xc00280010026 0x36c41189a68027 0x4543d080b902da)))))) (q (q (q (q (q (w 0x14435886f10ee 0x36c0e340258002 0x4c01240278702 0x36400d40258bce) (w 0xae0b6801b81b6 0x21dc43482010fda 0x4435886f10e2 0x4ec049402d800a)) (q (w 0x4c012802c805f 0x7c09b40138bce 0x9a009c5e10026 0x14001800101f2) (w 0x56c00d8004804b 0x5e1208016804f 0x4e2f080270025 0x34010816d015d))) (q (q (w 0x684163815f0dc6 0x2241d183ab190a 0x11fc5d1849110ce 0x17a4008800b000e) (w 0x18c400980050002 0x9400c40078006 0x4003854b095a 0xac00240078026)) (q (w 0x21940c9800e8017 0x36421886d10ea 0x55a004c21d0011 0x140b680db01b2) (w 0x3c009800c801f 0x1fb41f083a4801b 0x21ac436887510e2 0x4003800f1aee)))) (q (q (q (w 0x10c01440078026 0x2c000886b0bd2 0x17a4000800d0026 0x34003802c801b) (w 0x3c0128038801f 0x1c006800b1aee 0x56c00d40078002 0x12003c005000e)) (q (w 0x36406d802f02d6 0x54011400b800a 0x177c003400d8006 0x18c40ce800c801f) (w 0x36001800100b6 0x34435844b00ad 0x4c003800f0a96 0x48400e40118016))) (q (q (w 0xbcc345831d08c6 0x4d40c382c70b1a 0x4240b381bf0286 0xc0bb800d0022) (w 0x40058007000a 0x36009800f0a96 0xf5c6af89bf0501 0x21b43f6886510ea)) (q (w 0x3400f886710d6 0x178c00580130002 0x92c1fd4007800e 0x50c0ac8049023a) (w 0x210c00b81090326 0x1c436816102b6 0x1400080130016 0x2e0b7801a800f))))) (q (q (w 0x3600380050bc2 0x2e003800b0009 0x36c0ab400f8bbe 0x5bc06c80010142) (w 0x2c0318531000a 0x5bc001800f001a 0x22000c005000e 0x5bc06c800101b6)) (w 0x1406e8005000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h79 h95 h96 h97 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3917,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1100,Z2059,Z2878⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,(R u18 Z1306 18),Z2252,Z3117⟩,⟨(R u75 Z597 75),(R Z1526 u32 32),Z2375,Z3538⟩,⟨(R u82 Z906 82),Z1893,(R Z2671 u50 50),Z3787⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,(R Z1154 u55 55),Z2103,Z2932⟩,⟨⟨Z378,Z4129,Z378,Z378⟩,(R (R Z1366 u11 11) u59 59),Z2275,(R (R Z3224 u125 125) u128 128)⟩,⟨Z653,(R u98 Z1739 98),Z2450,Z3591⟩,⟨Z953,(R u98 Z1938 98),(R (R Z2722 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1224,(R u98 Z2152 98),Z2969⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4160,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1429,(R (R Z2326 u111 111) u125 125),Z3317⟩,⟨Z711,(R Z1794 u97 97),Z2499,Z3684⟩,⟨(R u82 Z1000 82),(R u119 Z1990 119),Z2763,Z3858⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R Z1260 u17 17),(R (R Z2217 u111 111) u123 123),(R Z3012 u114 114)⟩,⟨(R u75 Z547 75),Z1479,Z2354,Z3439⟩,⟨Z792,(R u98 Z1839 98),(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨(R Z1044 u17 17),Z2031,(R u127 (R u119 Z2837 119) 127),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3928,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),Z2067,(R Z2883 u55 55)⟩,⟨⟨(R u79 Z341 79),Z4113,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1322 82),Z2257,(R Z3121 u123 123)⟩,⟨Z624,Z1535,Z2379,Z3543⟩,⟨Z917,(R Z1900 u97 97),Z2682,Z3799⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u119 Z1171 119),(R Z2112 u97 97),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z402,Z4135,Z402,Z402⟩,(R u75 Z1375 75),Z2285,(R Z3228 u125 125)⟩,⟨(R u79 Z658 79),Z1752,Z2459,Z3603⟩,⟨(R Z966 u81 81),(R u98 Z1948 98),(R u119 Z2729 119),Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1233 u96 96),(R u98 Z2160 98),Z2978⟩,⟨⟨(R u65 Z450 65),Z4167,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1441 u96 96),Z2330,Z3324⟩,⟨Z720,Z1799,Z2525,Z3716⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),(R Z2779 u50 50),Z3863⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z4069 u32 32) u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1273,Z2228,(R Z3017 u114 114)⟩,⟨(R u75 Z554 75),(R (R Z1495 u95 95) u125 125),Z2359,Z3471⟩,⟨(R u79 Z805 79),Z1852,(R u119 Z2632 119),Z3760⟩,⟨Z1058,Z2044,(R u127 (R u119 Z2846 119) 127),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3934,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2077,(R u119 Z2889 119)⟩,⟨⟨Z349,Z4119,Z349,Z349⟩,(R u82 Z1331 82),Z2265,(R Z3198 u61 61)⟩,⟨Z637,(R Z1547 u96 96),(R u63 Z2388 63),Z3566⟩,⟨Z934,(R u34 Z1906 34),(R Z2695 u114 114),Z3805⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,Z2117,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,Z1398,(R Z2302 u61 61),(R u63 Z3246 63)⟩,⟨Z664,Z1765,Z2474,Z3633⟩,⟨(R u18 Z972 18),Z1958,(R u119 Z2739 119),Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4046,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1241,Z2170,Z2992⟩,⟨Z471,Z1453,Z2336,Z3331⟩,⟨(R u79 (R u75 Z751 75) 79),(R u34 Z1811 34),Z2594,Z3722⟩,⟨Z1023,Z2016,Z2793,Z3873⟩⟩,⟨⟨⟨Z306,(R (R Z4075 u32 32) u96 96),Z306,Z306⟩,(R Z1282 u81 81),Z2233,(R Z3092 u59 59)⟩,⟨(R u75 Z558 75),Z1500,Z2364,Z3493⟩,⟨(R u79 Z812 79),Z1866,Z2647,Z3764⟩,⟨(R Z1072 u81 81),Z2051,(R u127 (R u119 Z2852 119) 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3938,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1140,Z2091,(R Z2911 u128 128)⟩,⟨⟨Z362,Z4123,Z362,Z362⟩,Z1343,Z2269,Z3220⟩,⟨(R u79 Z647 79),(R u63 Z1571 63),(R u63 Z2399 63),Z3577⟩,⟨Z948,(R u34 Z1917 34),Z2706,Z3810⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4025,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1201,(R u34 Z2134 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z429 u11 11),Z4155,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1410,Z2320,(R u63 Z3267 63)⟩,⟨Z694,Z1780,(R (R Z2484 u111 111) u128 128),Z3641⟩,⟨(R u18 Z985 18),(R Z1982 u55 55),Z2755,Z3847⟩⟩,⟨⟨⟨Z276,Z4053,Z276,Z276⟩,Z1248,(R (R Z2196 u11 11) u59 59),Z2998⟩,⟨(R u79 (R u75 Z539 75) 79),(R Z1470 u61 61),Z2342,Z3339⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1828 98),Z2610,Z3737⟩,⟨Z1037,Z2021,(R Z2802 u114 114),Z3880⟩⟩,⟨⟨⟨Z319,Z4103,Z319,Z319⟩,(R u18 Z1290 18),Z2241,(R Z3096 u59 59)⟩,⟨(R Z587 u11 11),Z1509,Z2369,Z3521⟩,⟨(R Z829 u96 96),Z1882,Z2656,Z3773⟩,⟨(R u18 Z1083 18),Z2055,Z2871,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2060,(R Z2880 u55 55)⟩,⟨⟨(R u79 Z334 79),Z4110,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1311,Z2254,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u75 Z598 75),Z1532,Z2376,Z3539⟩,⟨(R u82 Z907 82),Z1894,(R Z2673 u50 50),Z3789⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R Z1155 u55 55),Z2106,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z396,Z4130,Z396,Z396⟩,(R (R Z1367 u11 11) u59 59),Z2276,(R (R Z3225 u125 125) u128 128)⟩,⟨Z654,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2453,Z3594⟩,⟨Z961,(R u98 Z1942 98),(R (R Z2724 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4035 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1227,(R u98 Z2154 98),Z2971⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4162,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1430,(R Z2327 u125 125),Z3318⟩,⟨Z713,(R Z1795 u97 97),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3686⟩,⟨(R u82 Z1007 82),(R u119 Z1994 119),Z2767,Z3860⟩⟩,⟨⟨⟨Z288,Z4063,Z288,Z288⟩,Z1262,Z2223,(R Z3013 u114 114)⟩,⟨(R u75 Z548 75),Z1481,Z2356,Z3445⟩,⟨Z795,(R u98 Z1840 98),(R u119 Z2621 119),Z3756⟩,⟨Z1051,Z2039,(R u127 (R u119 Z2840 119) 127),Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3929,Z88,Z88⟩,(R u82 Z1115 82),Z2070,(R Z2884 u55 55)⟩,⟨⟨(R u79 Z343 79),Z4114,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u82 Z1323 82),Z2259,(R (R Z3122 u123 123) u128 128)⟩,⟨Z625,Z1536,Z2380,Z3553⟩,⟨Z922,(R Z1901 u97 97),Z2690,Z3800⟩⟩,⟨⟨⟨Z186,Z3956,Z186,Z186⟩,(R Z1176 u95 95),(R Z2114 u97 97),Z2946⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R u75 Z1381 75),(R Z2297 u61 61),(R Z3229 u128 128)⟩,⟨(R u79 Z659 79),Z1754,Z2460,Z3613⟩,⟨(R Z967 u81 81),(R u98 Z1949 98),(R u119 Z2730 119),Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4041,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,(R u98 Z2161 98),(R Z2989 u50 50)⟩,⟨(R u65 Z452 65),(R Z1442 u96 96),Z2331,Z3325⟩,⟨Z721,(R u34 Z1800 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨(R u82 Z1011 82),Z2011,Z2781,Z3864⟩⟩,⟨⟨⟨Z300,(R (R Z4070 u32 32) u96 96),Z300,Z300⟩,Z1274,Z2229,Z3071⟩,⟨(R u79 (R u75 Z555 75) 79),(R (R Z1496 u95 95) u125 125),Z2361,Z3473⟩,⟨(R u79 Z807 79),Z1854,(R u119 Z2633 119),Z3761⟩,⟨Z1063,Z2045,(R u127 (R u119 Z2847 119) 127),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3935,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1126,Z2080,(R u119 Z2891 119)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,(R u82 Z1332 82),Z2266,(R Z3199 u61 61)⟩,⟨Z638,(R Z1552 u96 96),(R u63 Z2390 63),Z3572⟩,⟨Z935,(R u34 Z1910 34),(R Z2696 u114 114),Z3806⟩⟩,⟨⟨⟨Z194,(R (R Z4019 u32 32) u96 96),Z194,Z194⟩,Z1189,(R u34 Z2125 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1402,Z2307,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z671,Z1766,Z2476,Z3635⟩,⟨(R u18 Z974 18),Z1962,(R u119 Z2742 119),Z3839⟩⟩,⟨⟨⟨Z244,Z4047,Z244,Z244⟩,Z1242,(R Z2191 u59 59),Z2994⟩,⟨Z486,Z1455,Z2338,Z3333⟩,⟨(R u79 Z752 79),(R u34 Z1813 34),Z2597,Z3724⟩,⟨Z1025,Z2018,Z2794,Z3874⟩⟩,⟨⟨⟨Z307,(R (R Z4076 u32 32) u96 96),Z307,Z307⟩,(R Z1285 u81 81),Z2236,(R Z3093 u59 59)⟩,⟨(R u75 Z562 75),Z1506,Z2365,Z3495⟩,⟨Z816,Z1867,Z2652,Z3765⟩,⟨(R Z1075 u81 81),Z2052,(R u119 Z2855 119),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3939,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1146,Z2093,Z2912⟩,⟨⟨Z363,Z4124,Z363,Z363⟩,(R Z1363 u59 59),Z2270,Z3221⟩,⟨(R u79 Z648 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2435,Z3578⟩,⟨Z949,(R u98 Z1932 98),Z2707,Z3813⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,(R u98 Z2145 98),Z2965⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4156,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1414,(R (R Z2323 u111 111) u125 125),(R u63 Z3269 63)⟩,⟨Z695,Z1782,(R (R Z2485 u111 111) u128 128),Z3680⟩,⟨(R u82 Z997 82),(R Z1983 u55 55),Z2756,Z3848⟩⟩,⟨⟨⟨Z277,Z4054,Z277,Z277⟩,Z1251,(R u75 Z2200 75),Z3003⟩,⟨(R u79 (R u75 Z543 75) 79),(R Z1471 u61 61),Z2343,Z3341⟩,⟨Z777,(R u98 Z1829 98),(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z1038,Z2025,(R Z2804 u114 114),Z3881⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4104,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u18 Z1293 18),Z2242,Z3111⟩,⟨(R Z590 u11 11),Z1510,Z2370,Z3524⟩,⟨(R u18 Z890 18),Z1886,Z2664,Z3774⟩,⟨(R u18 Z1087 18),Z2056,Z2872,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),Z2064,(R Z2881 u55 55)⟩,⟨⟨(R u79 Z335 79),Z4111,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1316 82),Z2255,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u75 Z600 75),Z1533,Z2377,Z3540⟩,⟨(R u82 Z910 82),Z1898,Z2678,Z3791⟩⟩,⟨⟨⟨Z172,Z3951,Z172,Z172⟩,(R u119 Z1162 119),Z2109,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z400,Z4131,Z400,Z400⟩,Z1369,Z2281,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u79 Z656 79),Z1746,Z2456,Z3595⟩,⟨Z963,(R u98 Z1943 98),(R (R Z2726 u55 55) u61 61),Z3829⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1230 u96 96),(R u98 Z2157 98),Z2972⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4163,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1436,(R (R Z2328 u111 111) u125 125),Z3319⟩,⟨Z718,(R Z1796 u97 97),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3688⟩,⟨(R u82 Z1008 82),(R u119 Z1996 119),Z2768,Z3861⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4067 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1265,Z2224,(R Z3015 u114 114)⟩,⟨(R u79 (R u75 Z550 75) 79),Z1490,Z2357,Z3458⟩,⟨(R (R Z798 u15 15) u32 32),(R u98 Z1841 98),Z2623,Z3758⟩,⟨Z1052,Z2041,(R u127 (R u119 Z2841 119) 127),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1119 82),Z2074,(R u119 Z2886 119)⟩,⟨⟨(R u79 Z344 79),Z4115,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1325 82),Z2261,(R Z3123 u128 128)⟩,⟨Z626,Z1545,Z2381,Z3559⟩,⟨Z924,(R Z1903 u97 97),Z2691,Z3801⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3957,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1182,(R Z2115 u97 97),Z2948⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R (R Z1389 u95 95) u123 123),(R Z2299 u61 61),(R u63 Z3235 63)⟩,⟨(R u79 Z660 79),Z1763,Z2461,Z3620⟩,⟨(R Z969 u81 81),(R u98 Z1950 98),Z2733,Z3833⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4044,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u98 Z2163 98),(R Z2990 u50 50)⟩,⟨Z460,(R Z1446 u96 96),Z2332,Z3327⟩,⟨Z722,(R u34 Z1801 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3719⟩,⟨(R u82 Z1012 82),Z2013,Z2787,Z3866⟩⟩,⟨⟨⟨Z303,(R (R Z4073 u32 32) u96 96),Z303,Z303⟩,Z1277,Z2230,Z3085⟩,⟨(R u79 (R u75 Z556 75) 79),(R (R Z1497 u95 95) u125 125),Z2362,Z3488⟩,⟨(R u79 Z808 79),Z1855,(R u119 Z2639 119),Z3762⟩,⟨Z1064,Z2046,(R u127 (R u119 Z2849 119) 127),(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3936,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1129,Z2083,(R u119 Z2892 119)⟩,⟨⟨Z357,Z4121,Z357,Z357⟩,Z1341,Z2267,(R Z3200 u61 61)⟩,⟨(R Z639 u15 15),(R u63 Z1566 63),(R u63 Z2394 63),Z3574⟩,⟨Z936,(R u34 Z1911 34),(R Z2697 u114 114),Z3808⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1192,(R u34 Z2128 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z424 1),Z4153,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1403,Z2309,(R u63 Z3265 63)⟩,⟨Z674,Z1777,(R (R Z2482 u111 111) u128 128),Z3637⟩,⟨(R u18 Z981 18),Z1971,(R Z2751 u125 125),Z3840⟩⟩,⟨⟨⟨Z249,Z4048,Z249,Z249⟩,Z1245,(R (R Z2193 u11 11) u59 59),Z2995⟩,⟨(R Z506 u66 66),Z1464,Z2339,Z3335⟩,⟨(R u79 (R u75 Z755 75) 79),(R u98 Z1826 98),Z2598,Z3733⟩,⟨Z1027,Z2019,Z2795,Z3875⟩⟩,⟨⟨⟨Z310,(R (R Z4077 u32 32) u96 96),Z310,Z310⟩,(R Z1286 u81 81),Z2239,(R Z3094 u59 59)⟩,⟨Z584,Z1507,Z2367,Z3496⟩,⟨Z818,Z1868,Z2653,Z3769⟩,⟨Z1076,Z2053,Z2859,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3944,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R Z1151 u55 55),Z2096,Z2921⟩,⟨⟨Z372,Z4127,Z372,Z372⟩,(R (R Z1364 u11 11) u59 59),Z2271,Z3222⟩,⟨Z650,(R u98 Z1735 98),Z2446,Z3579⟩,⟨Z951,(R u98 Z1936 98),Z2710,Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,(R u98 Z2148 98),Z2966⟩,⟨⟨(R u65 Z440 65),Z4157,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1424,(R Z2324 u111 111),(R u63 Z3270 63)⟩,⟨Z700,Z1789,(R (R Z2486 u111 111) u128 128),Z3682⟩,⟨(R u82 Z998 82),(R Z1984 u55 55),Z2757,Z3849⟩⟩,⟨⟨⟨Z281,Z4056,Z281,Z281⟩,(R Z1256 u17 17),(R u75 Z2205 75),Z3004⟩,⟨(R u79 (R u75 Z544 75) 79),(R Z1473 u61 61),Z2345,Z3399⟩,⟨Z788,(R u98 Z1836 98),(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z1039,Z2027,(R Z2805 u114 114),Z3882⟩⟩,⟨⟨⟨Z330,Z4105,Z330,Z330⟩,(R u18 Z1297 18),Z2243,Z3112⟩,⟨(R u75 Z594 75),Z1519,Z2371,Z3531⟩,⟨(R u18 Z891 18),Z1887,Z2665,Z3784⟩,⟨(R u18 Z1089 18),Z2057,Z2873,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3925 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2065,(R Z2882 u55 55)⟩,⟨⟨(R u79 Z340 79),Z4112,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u82 Z1319 82),Z2256,(R (R Z3120 u123 123) u128 128)⟩,⟨Z618,Z1534,Z2378,Z3542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1899 u97 97),Z2681,Z3794⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,(R u119 Z1168 119),(R Z2111 u97 97),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z401,Z4132,Z401,Z401⟩,(R u75 Z1370 75),Z2283,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u79 Z657 79),Z1751,Z2458,Z3596⟩,⟨(R Z964 u81 81),(R u98 Z1944 98),(R u119 Z2727 119),Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1232 u96 96),(R u98 Z2158 98),Z2977⟩,⟨⟨(R u65 Z449 65),Z4164,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1440,Z2329,Z3321⟩,⟨Z719,(R Z1798 u97 97),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3697⟩,⟨(R u82 Z1009 82),(R u119 Z2000 119),(R Z2778 u50 50),Z3862⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4068 u32 32) u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1268,Z2227,(R Z3016 u114 114)⟩,⟨(R u79 (R u75 Z551 75) 79),(R Z1494 u95 95),Z2358,Z3469⟩,⟨(R u79 Z804 79),Z1850,(R u119 Z2626 119),Z3759⟩,⟨Z1057,Z2042,(R u127 (R u119 Z2843 119) 127),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1120 82),Z2076,(R u119 Z2888 119)⟩,⟨⟨(R u79 Z346 79),Z4118,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u82 Z1329 82),Z2262,Z3177⟩,⟨Z628,Z1546,(R u63 Z2385 63),Z3561⟩,⟨Z926,Z1905,Z2693,Z3803⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3959,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1185,(R Z2116 u97 97),Z2958⟩,⟨⟨Z405,Z4138,Z405,Z405⟩,Z1394,(R Z2300 u61 61),(R u63 Z3236 63)⟩,⟨Z663,Z1764,Z2472,Z3632⟩,⟨Z970,Z1955,Z2736,Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4045,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,Z2166,(R Z2991 u50 50)⟩,⟨Z462,Z1447,Z2333,Z3328⟩,⟨Z723,(R u34 Z1802 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3721⟩,⟨Z1021,Z2014,Z2788,Z3868⟩⟩,⟨⟨⟨Z304,(R (R Z4074 u32 32) u96 96),Z304,Z304⟩,Z1280,Z2232,Z3089⟩,⟨(R u79 (R u75 Z557 75) 79),(R (R Z1499 u95 95) u125 125),Z2363,Z3491⟩,⟨(R u79 Z810 79),Z1860,(R Z2644 u123 123),Z3763⟩,⟨Z1069,Z2047,(R u127 (R u119 Z2850 119) 127),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3937,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1137,(R Z2088 u33 33),Z2897⟩,⟨⟨Z359,Z4122,Z359,Z359⟩,Z1342,Z2268,(R Z3201 u61 61)⟩,⟨(R u79 Z646 79),(R u63 Z1568 63),(R u63 Z2396 63),Z3575⟩,⟨(R Z941 u17 17),(R u34 Z1916 34),Z2700,Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1198,(R u34 Z2131 34),(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1404,Z2311,(R u63 Z3266 63)⟩,⟨Z681,Z1778,(R Z2483 u111 111),Z3639⟩,⟨(R u18 Z983 18),(R Z1979 u55 55),Z2753,Z3841⟩⟩,⟨⟨⟨Z261,(R (R Z4050 u32 32) u96 96),Z261,Z261⟩,Z1247,(R (R Z2195 u11 11) u59 59),Z2997⟩,⟨(R Z509 u66 66),(R Z1469 u61 61),Z2341,Z3337⟩,⟨(R u79 (R u75 Z761 75) 79),(R u98 Z1827 98),Z2604,Z3735⟩,⟨Z1032,Z2020,Z2799,Z3876⟩⟩,⟨⟨⟨Z316,(R (R Z4078 u32 32) u96 96),Z316,Z316⟩,Z1288,Z2240,(R Z3095 u59 59)⟩,⟨(R Z586 u11 11),Z1508,Z2368,Z3500⟩,⟨Z821,Z1880,Z2654,Z3771⟩,⟨(R u18 Z1081 18),Z2054,Z2870,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z3946 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1153 u55 55),Z2102,Z2922⟩,⟨⟨Z373,Z4128,Z373,Z373⟩,(R (R Z1365 u11 11) u59 59),Z2273,Z3223⟩,⟨Z652,(R u98 Z1736 98),Z2448,Z3589⟩,⟨Z952,(R u98 Z1937 98),(R (R Z2721 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4031,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1214,(R u98 Z2151 98),Z2968⟩,⟨⟨(R u65 Z441 65),Z4159,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1428,(R (R Z2325 u111 111) u125 125),(R u63 Z3272 63)⟩,⟨Z707,Z1792,Z2488,Z3683⟩,⟨(R u82 Z999 82),(R u119 Z1987 119),Z2762,Z3854⟩⟩,⟨⟨⟨Z282,Z4059,Z282,Z282⟩,(R Z1259 u17 17),(R u75 Z2211 75),Z3007⟩,⟨(R u79 (R u75 Z545 75) 79),Z1478,Z2348,Z3410⟩,⟨Z790,(R u98 Z1837 98),(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨Z1043,Z2028,(R u127 (R u119 Z2834 119) 127),Z3883⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4108,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1303 18),Z2250,Z3113⟩,⟨(R u75 Z595 75),Z1520,Z2374,Z3536⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1892,(R Z2670 u50 50),Z3786⟩,⟨(R u18 Z1094 18),Z2058,Z2875,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
