import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1753174) (lf 141838208024582) (lf 141838208024582)) (lf 35737416622121) (lf 133605092909203) (lf 1135043461982617780)) (node (lf 11745222791) (lf 31339772796967) (lf 136904298930377) (lf 3293449)) (node (lf 102814874558603) (lf 103916399665309) (lf 778331) (lf 3359067)) (node (lf 3825541159) (lf 15638143177) (lf 1117020816129196200) (lf 136349106503696))) (node (node (node (lf 891803995215036551) (lf 138553498501216) (lf 891803995215036551) (lf 891803995215036551)) (lf 132503030849681) (lf 16443416787) (lf 16980599027)) (node (lf 3422740499) (lf 35737953558553) (lf 12765570287955624935450) (lf 3326247)) (node (lf 990878240020267148) (lf 4362592315) (lf 106390194929471083827036192) (lf 3342691)) (node (lf 1342104577746755594) (lf 14027432139) (lf 62129722499121) (lf 100066027552796))) (node (node (lf 2885902347) (lf 32439284424723) (lf 999917878962176198) (lf 139104664527037)) (node (lf 954862087519248530) (lf 11584834534455803985946) (lf 53332555816989) (lf 3440955)) (node (lf 53330676293661) (lf 12953551024) (lf 57731273482279) (lf 3277173)) (node (lf 3288702989) (lf 6510223437) (lf 1666395641519816754) (lf 1425454))) (node (node (lf 112710479126669) (lf 1482805) (lf 66526963769417) (lf 8658034753)) (node (lf 10268868744) (lf 35738222026781) (lf 123709890928797) (lf 3293509)) (node (lf 10846928735012546469894) (lf 126457260597382) (lf 66527500754985) (lf 3473791)) (node (lf 26941189349391) (lf 132505178546321) (lf 68727597867061) (lf 126456320278586)))) (node (node (node (node (lf 9799024774) (lf 123159932829786) (lf 9799024774) (lf 9799024774)) (lf 62126769446957) (lf 1089990970819895442) (lf 66528305946681)) (node (lf 82209907429036952849072136) (lf 11437260579666835947542) (lf 9150593986187843240136) (lf 3490073)) (node (lf 14698111115) (lf 139100906021021) (lf 1843423) (lf 3244381)) (node (lf 7046897705) (lf 6107521035) (lf 68727060930605) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 106114751733905) (lf 14564368533) (lf 16846315707)) (node (lf 10403094675) (lf 35737953542169) (lf 121510733439131) (lf 3457327)) (node (lf 990895282651824268) (lf 4228341807) (lf 123709890961617) (lf 3309929)) (node (lf 102816082649227) (lf 14027432077) (lf 13577380161131920359472) (lf 119857237147676))) (node (node (lf 11476770955) (lf 102816619602099) (lf 1777753) (lf 1139548160517701820)) (node (lf 47830433718279) (lf 138001394393259) (lf 68725987057741) (lf 3277117)) (node (lf 53330676293649) (lf 178126521466952) (lf 1612345298024710182) (lf 3375481)) (node (lf 12684992683) (lf 7584096337) (lf 134706483716275) (lf 117659958689846))) (node (node (lf 918828892453707914) (lf 4094107701) (lf 123709622509781) (lf 3162371)) (node (lf 14496768136) (lf 68723570860061) (lf 139103053717661) (lf 3342667)) (node (lf 127005338443943) (lf 5973352521) (lf 13282160193960348811304) (lf 85771570872336)) (node (lf 11142112670088899641358) (lf 1728595) (lf 139104933028083) (lf 136351925076026)))) (node (node (node (node (lf 2617434119) (lf 133055537627226) (lf 2617434119) (lf 2617434119)) (lf 106114751783085) (lf 7852433491) (lf 13872528070710125068344)) (node (lf 114910844559501) (lf 12282380454) (lf 9150593986187843141784) (lf 3244321)) (node (lf 1286173) (lf 139101174472877) (lf 1843297) (lf 3440993)) (node (lf 11879653513) (lf 1679437) (lf 139104396091597) (lf 119856968712216))) (node (node (node (lf 110512261243017) (lf 2064508) (lf 110512261243017) (lf 110512261243017)) (lf 8855301943827497320616) (lf 1761367) (lf 68727329235005)) (node (lf 14161436819) (lf 66524816023577) (lf 8191345281055680184474) (lf 3391797)) (node (lf 14899429518) (lf 35738222010401) (lf 123709958062288) (lf 3285391)) (node (lf 102266125508746) (lf 5436432455) (lf 132506990739632) (lf 131951865233436))) (node (node (lf 13624369291) (lf 133603213615283) (lf 53332287348809) (lf 2056415)) (node (lf 1253401) (lf 846779546229620890) (lf 123709890978005) (lf 3440961)) (node (lf 1482921) (lf 14228750536) (lf 1044962122311188646) (lf 3375485)) (node (lf 11879686285) (lf 62128917192777) (lf 1126034063570387122) (lf 1490998))) (node (node (lf 3154239499) (lf 93091568025198314593337364) (lf 136904298930391) (lf 3293443)) (node (lf 50031738724379) (lf 68723839311917) (lf 9298167940976811344028) (lf 3162451)) (node (lf 127005875364007) (lf 99135754527527676485877768) (lf 132506789404873) (lf 105562780467216)) (node (lf 97318524477583) (lf 12470404365078758055954) (lf 139104664576181) (lf 123158187999296)))) (node (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 7852499029) (lf 16712106216)) (node (lf 936845489248256136) (lf 35737953558581) (lf 51133398212635) (lf 3260709)) (node (lf 85837127663781805736280076) (lf 7084401006900703232156) (lf 53332287299617) (lf 3539297)) (node (lf 1400875) (lf 7315529805) (lf 138554573168812) (lf 131951596797976))) (node (node (node (lf 1812045835) (lf 136355683172466) (lf 1812045835) (lf 1812045835)) (lf 8855301943827363070096) (lf 12617996333166656897046) (lf 14020102025498824769596)) (node (lf 99516339626131) (lf 33539064422427) (lf 1810525) (lf 3506487)) (node (lf 35736342732825) (lf 96718788228421268288241696) (lf 23757471843) (lf 3359091)) (node (lf 4094009387) (lf 1504253957957566478) (lf 1990771) (lf 100067235512366))) (node (node (lf 95117487743115) (lf 133603213598867) (lf 48934106505241) (lf 8658067553)) (node (lf 48932092911641) (lf 1126002723126591642) (lf 139103053766869) (lf 3547567)) (node (lf 30239724216359) (lf 5839052807) (lf 1908841) (lf 3359103)) (node (lf 15906218125) (lf 123709085556881) (lf 68727597867123) (lf 105565599039546))) (node (node (lf 9731956871) (lf 12685058197) (lf 136903762043033) (lf 3482023)) (node (lf 10537361547) (lf 106115557187765) (lf 6510338139) (lf 3424599)) (node (lf 1035923583082487942) (lf 13490512009) (lf 136905372803273) (lf 126453501706256)) (node (lf 96768768655502) (lf 118211795902611) (lf 139104664330421) (lf 136352327729216))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 35737416622097) (lf 1089990970954121427) (lf 2039929)) (node (lf 783705509597364358) (lf 31339772796951) (lf 123709622395033) (lf 3244301)) (node (lf 12550627475) (lf 139100906021045) (lf 778327) (lf 3391835)) (node (lf 7046766631) (lf 14564270217) (lf 1117024664621220008) (lf 138548129792016))) (node (node (node (lf 13745036271623) (lf 1884262) (lf 13745036271623) (lf 13745036271623)) (lf 106114751766673) (lf 14295916693) (lf 16980599003)) (node (lf 5570224147) (lf 66524816023607) (lf 12765570287405265141786) (lf 3162411)) (node (lf 990895282651873428) (lf 4362592311) (lf 123710025212121) (lf 3424615)) (node (lf 102816082665643) (lf 14832738507) (lf 62129454063665) (lf 102265050841116))) (node (node (lf 5033517067) (lf 63225878470707) (lf 122060287959250) (lf 1139548161054703836)) (node (lf 30238247673875) (lf 11584834533905444192282) (lf 68725718605853) (lf 3506491)) (node (lf 35736342700049) (lf 1581244) (lf 1612345848116297798) (lf 3309941)) (node (lf 7315267629) (lf 7583965261) (lf 1666395641519685682) (lf 131953073193006))) (node (node (lf 112711552868493) (lf 3825639475) (lf 53332287234073) (lf 8657969249)) (node (lf 118757524668552) (lf 68723839311931) (lf 139103322218701) (lf 3342661)) (node (lf 10847144907794660253702) (lf 1646665) (lf 66528037642313) (lf 3506559)) (node (lf 25841409253391) (lf 132506252353681) (lf 13724918087124272185396) (lf 1523770)))) (node (node (node (node (lf 1105927) (lf 126458467762266) (lf 1105927) (lf 1105927)) (lf 35737416572945) (lf 1744981) (lf 66527500640313)) (node (lf 97316511015049) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 3375389)) (node (lf 14698373275) (lf 106115557138589) (lf 14967070935) (lf 3318163)) (node (lf 11879653543) (lf 1486237360156401674) (lf 1639378441600868396) (lf 102264782405656))) (node (node (node (lf 92919001325703) (lf 1966192) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607913) (lf 16443482325) (lf 16846119099)) (node (lf 12013707411) (lf 66524816023605) (lf 122610245066907) (lf 3506479)) (node (lf 14966546575) (lf 4228309039) (lf 1013431976714764496) (lf 3342697)) (node (lf 837765199746654346) (lf 15906611405) (lf 132507057856689) (lf 123155772080156))) (node (node (lf 10403045515) (lf 100617462112403) (lf 53332287348821) (lf 1139544861982818492)) (node (lf 47832447000599) (lf 102816351084699) (lf 53332555702301) (lf 3350935)) (node (lf 10625612834976674545680) (lf 1679561) (lf 128108608643239) (lf 3424633)) (node (lf 11611234445) (lf 6510223377) (lf 134706483585203) (lf 119858981978166))) (node (node (lf 1171471) (lf 3825639445) (lf 136903762043093) (lf 3187075)) (node (lf 118757524668552) (lf 35738221977629) (lf 139103053652125) (lf 3391821)) (node (lf 100616656707719) (lf 7047094345) (lf 13282196222757367775272) (lf 95667175669776)) (node (lf 11142112669538808283150) (lf 50033618231379) (lf 136905641320661) (lf 138550948364346)))) (node (node (node (node (lf 4764917767) (lf 136354072559706) (lf 4764917767) (lf 4764917767)) (lf 97318524526737) (lf 6241853525) (lf 13872528070709319761976)) (node (lf 792713258540826760) (lf 1499314) (lf 1794139) (lf 3178789)) (node (lf 51129237069845) (lf 139101174472861) (lf 53332555800657) (lf 3473761)) (node (lf 15637815465) (lf 5436448843) (lf 139104396091565) (lf 123155503644696))) (node (node (node (lf 900812294115631238) (lf 133057014022256) (lf 900812294115631238) (lf 900812294115631238)) (lf 8855234388183685070992) (lf 48934106587207) (lf 68726792364093)) (node (lf 29139004497941) (lf 1531963) (lf 9224371956933029675162) (lf 3359031)) (node (lf 1818766) (lf 35738221944865) (lf 123709823844560) (lf 3375473)) (node (lf 102266259726474) (lf 5436432399) (lf 132506990543024) (lf 133051376877596))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 66526963769431) (lf 2048222)) (node (lf 31338296188951) (lf 1126003273486450858) (lf 123709890977997) (lf 3473729)) (node (lf 1482925) (lf 1630279) (lf 1044962122311188646) (lf 3391869)) (node (lf 15906250925) (lf 53331750363153) (lf 1099011914909499570) (lf 131953610063926))) (node (node (lf 3154239495) (lf 12685058227) (lf 123709622509721) (lf 3326211)) (node (lf 50031738707987) (lf 68723839311901) (lf 9298167940976811278492) (lf 3293523)) (node (lf 127005338427527) (lf 14027399367) (lf 132506789404841) (lf 117657408552976)) (node (lf 96218744414351) (lf 12470512453668838203410) (lf 139104933028053) (lf 126456722931776)))) (node (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (lf 132503030849705) (lf 7852433429) (lf 16712106200)) (node (lf 936845489248239752) (lf 31339772813337) (lf 12765570287955625001034) (lf 3309861)) (node (lf 103914386186389) (lf 9298023808194401697964) (lf 106390194929471084095537232) (lf 3162467)) (node (lf 32438747504683) (lf 5436448781) (lf 131957301805228) (lf 136349643374616))) (node (node (node (lf 1812062219) (lf 138555109113976) (lf 1812062219) (lf 1812062219)) (lf 1466419) (lf 12617996333166656798742) (lf 14020102025498287898684)) (node (lf 99516339658901) (lf 32439015923739) (lf 53332555817045) (lf 3522871)) (node (lf 53328528777241) (lf 96718788228421268288176160) (lf 1884387) (lf 3391859)) (node (lf 3020251149) (lf 1504253957957533710) (lf 64329148555315) (lf 105564793733166))) (node (node (lf 112709673787531) (lf 837769598330101906) (lf 66526426882073) (lf 8658067521)) (node (lf 48932092846089) (lf 1548349) (lf 139103053766861) (lf 3178821)) (node (lf 30239724199943) (lf 127008023060679) (lf 66528037642343) (lf 3383707)) (node (lf 8707709976289488486540) (lf 132505178579089) (lf 66528306159701) (lf 117660227125306))) (node (node (lf 96216999387271) (lf 16443220149) (lf 136904298930389) (lf 3514795)) (node (lf 12550643867) (lf 106115557187757) (lf 6510338135) (lf 3490135)) (node (lf 1035927981128999046) (lf 14564335817) (lf 136905372803241) (lf 1179664)) (node (lf 96218677297294) (lf 133604958691475) (lf 1135043461982863540) (lf 138551351017536))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 981902380739747986) (lf 66528306077785)) (node (lf 1187857) (lf 31339772698647) (lf 136904298930329) (lf 3375377)) (node (lf 14698111123) (lf 103916399599773) (lf 15101321435) (lf 3490139)) (node (lf 3825606697) (lf 15638012041) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 131956831289446) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607917) (lf 14832836821) (lf 16980598971)) (node (lf 5570256915) (lf 66524279136297) (lf 122610379350227) (lf 3309867)) (node (lf 990895282651873420) (lf 4362592303) (lf 123710025212113) (lf 3457383)) (node (lf 96218878664843) (lf 14832771277) (lf 13577380161132188991568) (lf 105563585773596))) (node (node (lf 9597722763) (lf 63225610002451) (lf 122060287959238) (lf 1139548161054703804)) (node (lf 47830433718291) (lf 103916399648923) (lf 68725987057749) (lf 3522875)) (node (lf 53328528744465) (lf 12953551024) (lf 1612345848116297766) (lf 3342709)) (node (lf 7315365933) (lf 6510223433) (lf 1666395090623021106) (lf 102266795671606))) (node (node (lf 112711552966797) (lf 4094074931) (lf 66526963769369) (lf 8657969217)) (node (lf 14496768148) (lf 33539064504349) (lf 123709890863261) (lf 3424585)) (node (lf 100617059377319) (lf 5436416071) (lf 66528037642281) (lf 3539327)) (node (lf 11142112670088899674150) (lf 1008921229187940496) (lf 13724936101522781667380) (lf 131953878499386)))) (node (node (node (node (lf 2617319431) (lf 1785946) (lf 2617319431) (lf 2617319431)) (lf 62126769446953) (lf 5973385299) (lf 13872528070710125199448)) (node (lf 114908697059465) (lf 11437260579116744491030) (lf 9150593986187843240088) (lf 3391773)) (node (lf 120409073868947) (lf 139101174472885) (lf 1827035) (lf 3375457)) (node (lf 11342766217) (lf 14631403723) (lf 1639371844329504812) (lf 105563317338136))) (node (node (node (lf 92919001391241) (lf 1982578) (lf 92919001391241) (lf 92919001391241)) (lf 132503030800529) (lf 14832803989) (lf 1135045111048782010)) (node (lf 12013756563) (lf 35737953443865) (lf 138003407855771) (lf 3522863)) (node (lf 1261710) (lf 1581121) (lf 123709958095064) (lf 3244397)) (node (lf 102266259734699) (lf 14832738445) (lf 132507057660081) (lf 126454307012636))) (node (node (lf 11476787339) (lf 133602945179827) (lf 66526426882133) (lf 1056831)) (node (lf 47832446984211) (lf 138001260109995) (lf 68725987057693) (lf 3375425)) (node (lf 160532187676712) (lf 1745097) (lf 127558852821190) (lf 3449251)) (node (lf 15906218155) (lf 7583965201) (lf 1126034063570518226) (lf 123157516910646))) (node (node (lf 1140973575) (lf 7852204085) (lf 119311441764505) (lf 3219847)) (node (lf 1269787) (lf 68723839311925) (lf 9298167940976811344076) (lf 3457359)) (node (lf 127005875314855) (lf 7047159881) (lf 13282196226605859799080) (lf 100065222246416)) (node (lf 97318524510375) (lf 63228026216531) (lf 136905641320629) (lf 117660629778496)))) (node (node (node (node (lf 9597689991) (lf 138553095848026) (lf 9597689991) (lf 9597689991)) (lf 132503030849709) (lf 7852466261) (lf 136905641238745)) (node (lf 936828446616682632) (lf 1499302) (lf 51133398278219) (lf 3195173)) (node (lf 51131384569877) (lf 139100905971869) (lf 53332555800609) (lf 3490145)) (node (lf 15637749897) (lf 6241755211) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 900812294652502150) (lf 136355548954736) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827497320592) (lf 48934106587159) (lf 14020102025498824900700)) (node (lf 46731190542357) (lf 33539064487979) (lf 9224371956933029609626) (lf 3408183)) (node (lf 14899429518) (lf 35737953509409) (lf 1859683) (lf 3457393)) (node (lf 1417261) (lf 5436399631) (lf 132506722107568) (lf 136349911810076))) (node (node (lf 9887652997286160605194) (lf 133603213631667) (lf 53332287348761) (lf 8658067577)) (node (lf 31337759301641) (lf 1126003273486450842) (lf 139103322218715) (lf 3506497)) (node (lf 12081004712) (lf 5839069255) (lf 127558852591782) (lf 3416479)) (node (lf 12684992653) (lf 62128917192721) (lf 1126033512673722546) (lf 136351656640566))) (node (node (lf 9731956875) (lf 12148170901) (lf 136903762043081) (lf 3350935)) (node (lf 50031738707979) (lf 95509714816837451367415836) (lf 9298154428528259072156) (lf 3359063)) (node (lf 127005875298439) (lf 14564270279) (lf 136904835915977) (lf 119856431841296)) (node (lf 96768768688294) (lf 120410953392339) (lf 139104933028021) (lf 1572928)))) (node (node (node (node (lf 13355835527) (lf 133055940280416) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 14564368595) (lf 16712007896)) (node (lf 1204243) (lf 66524279136309) (lf 104575551798932480008470554) (lf 3326245)) (node (lf 121506572230805) (lf 9298010295745849426076) (lf 106390194929471084095537184) (lf 3260771)) (node (lf 32438747488267) (lf 7315628109) (lf 138554371571884) (lf 138548666662936))) (node (node (lf 2885804043) (lf 32439284441139) (lf 12617996332616565440534) (lf 139105067245789)) (node (lf 117108525703317) (lf 11584834534455804051498) (lf 53332555817037) (lf 3359035)) (node (lf 35736342732817) (lf 96718788228421268019740704) (lf 1982691) (lf 3424627)) (node (lf 7315234859) (lf 1504253957554880526) (lf 64329148424243) (lf 117659421818926))) (node (node (lf 95118293049483) (lf 1089971177462849682) (lf 66526963769429) (lf 8658034801)) (node (lf 84628054252200188107210772) (lf 35738222026805) (lf 139103053766813) (lf 3227973)) (node (lf 56628540203047) (lf 127008023044231) (lf 62129454243881) (lf 3408255)) (node (lf 1433647) (lf 132506252353737) (lf 66528306159669) (lf 119859250413626))) (node (node (lf 11745239183) (lf 16443154581) (lf 123709622493337) (lf 3547567)) (node (lf 14698127515) (lf 106115557187741) (lf 794719) (lf 3539287)) (node (lf 1384489) (lf 15638077641) (lf 136904835670185) (lf 131951059927056)) (node (lf 1450033) (lf 133605361377491) (lf 1117027414004367540) (lf 119861129461846))))) (node (node (node (node (node (lf 1204363) (lf 138552827412566) (lf 1204363) (lf 1204363)) (lf 62125695688721) (lf 1089988771796639890) (lf 66528306077753)) (node (lf 82209907429036952849072140) (lf 11437260579666835947558) (lf 136903761928345) (lf 3490065)) (node (lf 12550627467) (lf 139100906021037) (lf 15101321431) (lf 3539291)) (node (lf 7046832169) (lf 6107537483) (lf 68727060930637) (lf 95667712540696))) (node (node (node (lf 9740205152083657170950) (lf 136354877866086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030833297) (lf 16443449557) (lf 16846315739)) (node (lf 5570453523) (lf 66524279136281) (lf 138003542139091) (lf 3440943)) (node (lf 8117414155484147122316) (lf 4228341815) (lf 123710025179345) (lf 3211625)) (node (lf 102815948431499) (lf 15906513101) (lf 13577380161132188794928) (lf 117658213859356))) (node (node (lf 10403029131) (lf 11289920815357093109778) (lf 122060220809414) (lf 1139548161054572732)) (node (lf 30238247673863) (lf 103916399583387) (lf 53332555767837) (lf 3244349)) (node (lf 53330676293657) (lf 1581232) (lf 1612345848116068390) (lf 3252619)) (node (lf 11879686315) (lf 5436416017) (lf 138005152948451) (lf 105565330604086))) (node (node (lf 918828891648401546) (lf 7852171315) (lf 103972048137830297449857048) (lf 8657838145)) (node (lf 118757524668552) (lf 68723570860077) (lf 139103322218653) (lf 3162443)) (node (lf 96218610196615) (lf 5973286983) (lf 66527500509225) (lf 83572547584016)) (node (lf 11142112670088899674126) (lf 1080978823225868432) (lf 13724936103172250435636) (lf 133053390143546)))) (node (node (node (node (lf 1543626759) (lf 131956025983066) (lf 1543626759) (lf 1543626759)) (lf 62126769446929) (lf 6241820755) (lf 13872528070710125199416)) (node (lf 114910844559503) (lf 12282380454) (lf 9150562459341049888920) (lf 3490077)) (node (lf 8043618171440365453450) (lf 106115557073053) (lf 1827031) (lf 3408225)) (node (lf 15637749927) (lf 13691871370) (lf 1639378441399271468) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 2031736) (lf 110511187435657) (lf 110511187435657)) (lf 132504104607889) (lf 16443416725) (lf 2072701)) (node (lf 14161240211) (lf 66524816023593) (lf 9224371956933029675210) (lf 3277107)) (node (lf 1818778) (lf 35738222010417) (lf 123709958095056) (lf 3309933)) (node (lf 95669055742090) (lf 15906480269) (lf 132506990739664) (lf 1277980))) (node (node (lf 11476885643) (lf 102816485367955) (lf 48934106603545) (lf 210015311609918)) (node (lf 47832446984199) (lf 138001260044443) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 1417385) (lf 1745101) (lf 127558852821158) (lf 3187075)) (node (lf 12685025453) (lf 62128917192781) (lf 1126034063570518194) (lf 126456051843126))) (node (node (lf 3154255887) (lf 7852236853) (lf 123709622509769) (lf 3285391)) (node (lf 32437539397643) (lf 35738221912093) (lf 8265136760400524181660) (lf 3490127)) (node (lf 100617059360903) (lf 5973286921) (lf 136905372803303) (lf 102264245534736)) (node (lf 97318524510351) (lf 50033618214931) (lf 139104664576213) (lf 119859653066816)))) (node (node (node (node (lf 11208302727) (lf 126458870415456) (lf 11208302727) (lf 11208302727)) (lf 106114751783081) (lf 5973385237) (lf 136905574121688)) (node (lf 936845489248256140) (lf 12282380454) (lf 51133398278171) (lf 3227941)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 53332555735073) (lf 3514795)) (node (lf 1044931881915957384) (lf 6241787981) (lf 139104127393965) (lf 1245208))) (node (node (node (lf 1138699) (lf 138554572243056) (lf 1138699) (lf 1138699)) (lf 8855301943827497287824) (lf 12617996333166656897094) (lf 14020102025498824900668)) (node (lf 86321931657363) (lf 33539064487963) (lf 9224371956382669815962) (lf 3424567)) (node (lf 18143888220177) (lf 96718788228421268288241712) (lf 23757373539) (lf 3482023)) (node (lf 3288703019) (lf 1504253957957566534) (lf 1085497268139327664) (lf 138548935098396))) (node (node (lf 86321394720907) (lf 133602945163411) (lf 66526426882121) (lf 8658067569)) (node (lf 48932092846103) (lf 1126003273486385306) (lf 123709890977949) (lf 3522881)) (node (lf 1368103) (lf 6912925767) (lf 127008761233574) (lf 3441021)) (node (lf 15906349229) (lf 132506252353741) (lf 2007157) (lf 138550679928886))) (node (node (lf 96216999387275) (lf 16443154611) (lf 119311441666201) (lf 3449251)) (node (lf 10537361555) (lf 95509714830349899516968988) (lf 1826911) (lf 3408215)) (node (lf 819750800968704134) (lf 15638012103) (lf 136904835915945) (lf 123154966773776)) (node (lf 96768768688270) (lf 133605092925651) (lf 136905641074869) (lf 131954281152576)))) (node (node (node (node (lf 13356032135) (lf 136354475212896) (lf 13356032135) (lf 13356032135)) (lf 132504104607919) (lf 14832804051) (lf 136905574121688)) (node (lf 1812127763) (lf 35737953558569) (lf 12765570287955625000986) (lf 3162407)) (node (lf 846763051944411276) (lf 9298023808193998979228) (lf 106390194929471084095471648) (lf 3309923)) (node (lf 1342097980676988938) (lf 100344827939109294114947084) (lf 1974385) (lf 95667980976156))) (node (node (lf 5033287691) (lf 63225610018867) (lf 999917878962176198) (lf 139105067180253)) (node (lf 117110136316053) (lf 11584834534455804051482) (lf 68725987057755) (lf 3391803)) (node (lf 53328528777233) (lf 12953551024) (lf 1892455) (lf 3506547)) (node (lf 4094042157) (lf 1712209) (lf 1666395641519816786) (lf 123156980039726))) (node (node (lf 95118293082253) (lf 1089973376486105234) (lf 53332287332377) (lf 8658034785)) (node (lf 119307280490633) (lf 35738222026797) (lf 139103322218709) (lf 3260741)) (node (lf 56628003266567) (lf 117661167575174) (lf 66527500755017) (lf 3441023)) (node (lf 26941189349415) (lf 123709085524113) (lf 68727597867093) (lf 123157785346106))) (node (node (lf 11745222795) (lf 1499191) (lf 136903762026649) (lf 3383707)) (node (lf 102814874558611) (lf 139101174472891) (lf 6376087639) (lf 3178841)) (node (lf 3288670247) (lf 14027399305) (lf 1080992019110232232) (lf 133050571571216)) (node (lf 35737416622125) (lf 120410953375891) (lf 1135041812513849524) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f63bb82070f7d 0x20fe103820f0f75 0x20fc3b582050ee1 0x20fe1bd83508ed7) (w 0x210640b855b103d 0x1b5a421c75b0d99 0x1d343a546d78cfa 0x183c423c6d1108b)) (q (w 0x11dc1a84849867a 0xc9419187b89097 0x21363a687108f73 0x1844290874b8e96) (w 0x21462ad860c909f 0x19fe33f87590c9d 0x1d62429c75b0e19 0x193c38688558eb6))) (q (q (w 0x1af242cc52110af 0x19e439246bd8eb6 0x215642a87488e4b 0xdf42c1485b8c9e) (w 0xe861d0883e90bb 0x163c36e87470e59 0x1c5c343458f8692 0x217e0ae81e48d0f)) (q (w 0xcf2430c16f0529 0x13043d84863840a 0x1d8c3274865901e 0xc8419187c490cf) (w 0x182e30585a890d3 0xa1a435c2590011 0xb8c19b486d8546 0xdcc1bd844490df)))) (q (q (q (w 0x7240e6864490e3 0x21d6284813290e7 0x21de33786990299 0x67e33586a3033d) (w 0x174243cc4790c39 0x1b7c1a4487b8bd2 0x120c29846df8cde 0x21fe0d4800890fb)) (q (w 0x1c3e3a987550e1d 0x1c52440c3210675 0x221636a88838e2e 0x1cdc37648878a3e) (w 0x222611583468ddb 0x1bba445c3dd0a61 0x223635586ef8e2e 0x8ac447c30d02a9))) (q (q (w 0x22461a38343039e 0x1c0233bc6770d6d 0x1b0a35bc70d0eb6 0x1d5435f46c38cf6) (w 0x1b0e36187048d7f 0x22380c8870675 0x224e07b888781f2 0x67e0a6819f0d25)) (q (w 0xd0c1a381cf0639 0xd2433a86e2912b 0x1d7c32748978d3a 0x138c26f83508ebf) (w 0x212e236884a9133 0x1aa244dc17103e9 0x424004489d8cf2 0x1d6c359489f820a))))) (q (q (q (q (w 0x1ae2450c6cd0d67 0x1d3437c48a38cf6 0x1bd63ad86f4914b 0x1cdc3b048a78e92) (w 0x7a4354c64f0d52 0x1ab633e86ac8e6f 0xc44454c2110689 0x1f2415188049157)) (q (w 0x136c1a848ad8fda 0x1f2422987d4915f 0x1bd438648b18f9a 0x22d63aa87529167) (w 0x55245bc4790c35 0xa8c40f48b98326 0x147a45dc7cd0fe2 0x55233dc67b0e2a))) (q (q (w 0xbec17c8715842e 0x19bc35748bd8686 0xd22123c699048e 0x1424329466f8db6) (w 0x53433a869c8d33 0xd2413586e30ceb 0x1a76081800884d7 0x1fc09846af820e)) (q (w 0x2306081812e917f 0x22461c5e90c35 0x532462c7d91182 0xb4a336c66d0d2a) (w 0x97234ac2d5009e 0x231e16b82d10c52 0x110a464c8850675 0xe8c1c743ff87fe)))) (q (q (q (w 0x1eee19587ba9197 0x23363f883230f99 0x1ad2467c21f0681 0x234614682bf0d7e) (w 0x4ba469c5e90b9d 0xf7444c4105820a 0x235e3aa870291ab 0x19543fc46f78dee)) (q (w 0x15bc41b48d98cb6 0x17a430b48db9052 0x237e2c885b291bb 0x23860b485730aa9) (w 0x186c30e827b1171 0x8941a248b9839e 0x22e2472c31111c7 0x239e1a18347090a))) (q (q (w 0x23a617182e10f6d 0x193c19d88430eb1 0x1eb2475c2f31087 0x20c2476c7e105c2) (w 0x302477c7af05e6 0x23c6054842d023a 0x7da479c2750181 0xc5c09348f58352)) (q (w 0x16542d748f789d6 0x23ee0c785b491f3 0x16cc2d8837d0b01 0x1d8e38b876291fb) (w 0x16d247fc2530525 0x1cd2480c37b0702 0x130c40446798cf2 0xcf239ac7ab1042)))))) (q (q (q (q (q (w 0x2b412e49038406 0x241e169890585ae 0x1b0439ec74d0e79 0x1ce63ad87388d83) (w 0x16d42d883a70b39 0xe9c2c085b48eb7 0x160647e859d0696 0x232e25988cb096d)) (q (w 0x184a484c7550d69 0x7240d7490b8e92 0x19a2486c2d505b2 0x4349890f8e9e) (w 0x176c3084911829a 0x1cee3aa873a8bb7 0xca489c4290181 0xa8c3fa49158706))) (q (q (w 0xa3a48cc82f122f 0x248dc1570476 0x170a334c66b0cd2 0x71c0d8466b8bb2) (w 0x247e0fd81f9123b 0x248615082a30f35 0x1b12491c4fd1031 0x5742a4467d8cfa)) (q (w 0x90c16c87de8d8b 0xdf41f249258476 0xcf2493c5b10b66 0xb6c32349298546) (w 0x134098492b8bae 0x1364457492d809e 0x22be21385fc89b3 0x191a450c8a10511)))) (q (q (q (w 0x190a497c4b90bae 0x7da498c64904f6 0x7da499c1c9039e 0x9ec2fe49358316) (w 0xafa49bc6490c86 0x7dc3e049398486 0x24f613b825c9277 0x19222d6c5ad0b35)) (q (w 0x19f415e493f8b0a 0x250e2b885ae9283 0x1bc24a2c42b0c91 0x251e36d86f18e9e) (w 0x22373c74f0dcd 0x156430949498102 0x191a4a6c5b51297 0x80c3be494f85fe))) (q (q (w 0x77410287c38f86 0x1f0e3b587c292a3 0xd824a9c2a70ff1 0x2556223844306ea) (w 0xd42391c74d0e45 0x13c098495789a6 0x256e212835092b3 0x8e24aec34b071d)) (q (w 0x109c1a8423982a6 0x11a4237835092bf 0x258e0e7831892c3 0x1c0a4b2c48106a1) (w 0x107c1a847039212 0x134626889569213 0x166a4b3c45b0c21 0x53c11a496983ae))))) (q (q (q (q (w 0x156430e4235846e 0x25ae0c9861c846f 0x2524b6c5011019 0x1d404b8229006a) (w 0x448786da92df 0x9cc1a146db8692 0x8f41208910921f 0x25ce20f852c92e3)) (q (w 0x4c24bac3dd06a1 0x95414b497780ea 0x14c41d2852c92f3 0xd2c1a7848f12f7) (w 0x25f62ac8618891f 0x5324bfc25505b1 0x22e41a14897912e 0xd1c0e783429173))) (q (q (w 0x260e28188009303 0x2616297837b0a59 0x1fea4c3c4270c85 0xd7a4c4c6590cce) (w 0x232428e498b86ea 0x13c41a784f29193 0x13ce1ea852089e3 0x191a4c6c42b0b99)) (q (w 0x91c0a6498f89aa 0x12dc1d184b2848f 0x92e1258292896f 0x18424c8c3d90a5d) (w 0x176442ac64f10aa 0x265642b851c9327 0x126c4cbc8d70eb9 0x13e432c84bf0c9e)))) (q (q (q (w 0x127c38182889333 0x1c0e19383ed0486 0x266e1c383890db5 0x26761be83730aa9) (w 0xe3a4cfc4710885 0x14625984af00a2 0x268632d82f30671 0x172e13b85cb0bf9)) (q (w 0x1f224d1c3ab0b39 0x143428787cb07da 0x26962b785b48f93 0x269e1f783eb0db5) (w 0x26a6241847d06a1 0x184c0fe85590b69 0x25924d5c2b1067a 0xf5c4ba496588f6))) (q (q (w 0x16bc0e989a292eb 0x6940aa49ad8b6a 0x5cc0b489af8012 0x16c42ca83509363) (w 0x18a432949b39202 0x26de3108642936b 0x26c04b80150069 0x26ee25f84a09373)) (q (w 0x147249ac93503f5 0x18ea35bc49f0d6e 0x3f409849bd8666 0x270603a812c937f) (w 0x228e14488a30df5 0x1be637c884d0a39 0x21360b685730a9d 0xd1a4e1c3c50a41))))))) (q (q (q (q (q (q (w 0xc4c1a149c58452 0x193c3b186fa938f 0x27263ae864e8ec7 0xa524e5c4cd1329) (w 0x12fc4ca49cd82d6 0x274617e8342939f 0x193c3a987550eb9 0xd223aec6350ea7)) (q (w 0x274e1e086e38dc6 0x1d663ac88530a35 0x1d9237dc7170df5 0x193c16188538cfa) (w 0x1c6436b89a093ab 0x1aee36c86ba9343 0x1b6632782890eca 0x26524ebc0cb054e))) (q (q (w 0xba415f49d9828e 0x27761e485a693b7 0x146a4efc4710a55 0xe9c29549e18892) (w 0x156c2a149e38756 0x279e2bb861c93cb 0xd224f4c16d0a9d 0x7c1af46dd8dba)) (q (w 0x185a4f5c54d0a9e 0x17a44db49ed8ade 0x27c60c7857e93df 0x17424f9c5d70c71) (w 0xd224fac5ed049a 0x70c2c746e18dc2 0x163e3a5860c8387 0x15b24fbc3db0b65)))) (q (q (q (w 0x60e2a185490306 0x223acc7590c9d 0x251c1a449f980f2 0x251e23f861a8693) (w 0x193a382c7170e09 0x268428e485390a6 0x214e42982be9343 0x27ee2f784df136d)) (q (w 0x265e3278997093d 0x27f629784250a61 0xbf607d82fd05a9 0x16ba4ffc5590b61) (w 0xd4c1dd4a018ade 0x2816150833c9407 0x1f0a479c0ab11e5 0x14244bd47c3865a))) (q (q (w 0x277e28389de940f 0x23da428c65d10a1 0x14244bb406580ca 0x263e311898e91ef) (w 0x21ba4ddc4f91375 0xc8c436486f8642 0x13ce33184f290db 0x2322468c32711a1)) (q (w 0x13e44e748c98cce 0x1ade27c86b6939f 0x2504c65b11d5 0x19cc00046718ce2) (w 0x19ce349814c8003 0x532349c6970299 0x1ac4138414d8d36 0xdc6372837084e3))))) (q (q (q (q (w 0x193a1cfc6eb073d 0x1d8432746978eca 0x1a363aa868c8c9f 0xe7a138c75504e1) (w 0x1d341b8439f8eaa 0x1a2638b868886e3 0x1c6a347c7170d1d 0x1d3c34f469b8e9e)) (q (w 0x1a8e3a786a28d3f 0x1b72349c7470d25 0x1cc438e46b18e8e 0x1a0638586808dbb) (w 0x19c2372c70b0de5 0x1c2c37046718e16 0x1a8636586a08dc3 0x172a000c6cb0001))) (q (q (w 0xe9c2d645cb8842 0x1b2e32d886e8b5b 0x1c0a375c659139d 0x113437046f389fe) (w 0x1c7c29c470388ae 0x1c5e07889da8e17 0x16ca38dc2e10671 0x158444b471d8756)) (q (w 0x13c0d747318abe 0x1c057890c8e8f 0x1d3e33f86cc8e9b 0x1d5630888a70871) (w 0x17523b0c41f1319 0x16723b2c5cf0842 0x21be2d785b503a6 0x19d2453c0fb05a9)))) (q (q (q (w 0x74099490d85e2 0x17ac4f6498d9316 0xd641aa86da939f 0x276e18783448db7) (w 0x1c82505c0b10809 0x13944c84a0d8002 0x28463a7833c941f 0x1742509c22502a9)) (q (w 0x55c2aa4a1587d2 0x43a50bc3530ab2 0x95c1494a19800a 0x28762b789ac9437) (w 0x12ca50fc23b0525 0x273a510c0ed07d2 0x22d431c4a2388f6 0x289e36b8338944b))) (q (q (w 0x1d52514c7510c71 0x32c21c47558196 0x28b600d80089457 0x5523aac2a70ea9) (w 0x28c61a38a2f8456 0xd544cd4a3385f2 0x1ca251bc359146b 0x24ac3084a398dc2)) (q (w 0x1bd436b87490672 0x1b843974a3b8dfa 0x28f60e2872f8b1a 0x19b451fc7270ad1) (w 0x283650685369483 0x222521c0790265 0x35606a834703fa 0x552028c50500a1)))))) (q (q (q (q (q (w 0x8a40e78a458616 0x16242c38896948f 0xd1c0fe85a89493 0x73c11946078c0e) (w 0x184a525c3470686 0x183439987490c0e 0xbec1a246078e92 0x17cc3214a4d844a)) (q (w 0x29462b789ea949f 0x186a529c3e90885 0x2c41494a558bae 0x296600e844694af) (w 0x232252dc2830b85 0xf243ac4a5d8282 0x2986287844294bf 0x298e27484eb06a1))) (q (q (w 0x14d42e24a658c92 0x261e212898694cf 0x29a6116822702a9 0xce24c3c987126d) (w 0x1cb42c64a6b828e 0x29b62b8854c8b1b 0x14d42e04a6f86b6 0x29ce117834494e3)) (q (w 0x29d61bb83730b5d 0x29de2d9837d0b61 0xa5253cc22f0b69 0xe541db4a7b82da) (w 0x15c44374a7d872e 0x28c1f94a7f8696 0x552051c4370876 0x8a40aa43f38316)))) (q (q (q (w 0x1ac438484ce9503 0x16fc05383f0899f 0x1c7c29b40a78b82 0xedc01f838a87e3) (w 0xe740e1403f8776 0x70e2ad85a50b52 0x14721c5c6750e55 0x153a358c6390e1e)) (q (w 0x16ba1bbc55706ee 0xd742224709877e 0xb5c139825c8e1f 0x1b3419e472b85b2) (w 0x40608082d69507 0x101e25a80af080d 0x14ba542c0ad0525 0x1d3c4404a8792ea))) (q (q (w 0xd5c21b4a8985c6 0x182630486389517 0x16923a6c0b10e99 0x14b21e1c3c30b0e) (w 0x161e2838a8708d2 0x21522d2c3e90b85 0xc1c0aa4a8d8bae 0x21544958338951f)) (q (w 0x2a4e11783469523 0x1b9e01f86e70cdd 0x15aa54ac67b10cd 0x7c0bb4a399472) (w 0x2a662c88642952f 0x2a5e2a78a970a99 0x186a54dc1750529 0x2a7e4ca8a9d8892))))) (q (q (q (q (w 0x4d4222806b1405 0x2a862bc83509407 0x11ae23a846b06a1 0x11d6262844b0a35) (w 0x2a8e2a6837513d5 0x2a96243847f06a1 0xd0c523ca47068d 0x2aa62b7861c954f)) (q (w 0x20fe21283a5107d 0x12ba555c5790c39 0xb8c19c4407880e 0x2ab61718880895f) (w 0x191a557c5f50c31 0x2ace2fa8ab18606 0x17fa55ac253052d 0xc5c3244ab784f6))) (q (q (w 0x2aee01680e89573 0x55233dc3bf0cf5 0x232255ec315062e 0xefc2da4abf85c6) (w 0x2b0e076812c9583 0xd54562c0cd1335 0x1d8c1f68a8a958f 0x2b261df85b28ec7)) (q (w 0x16da565c5ed0c35 0x2b3e2ca8acd844e 0x1482568c37b14fd 0x75c3234ad3910a) (w 0x2b5e441852095ab 0x2b662f682510ba1 0x191256dc05f0125 0x16444f74add8b26)))) (q (q (q (w 0x282c2e74adf86a2 0x9541494a0b8b9a 0x2b8e0bf889695c3 0x5e2572c5f30c35) (w 0x179a573c57b0ade 0x16fe2df85c504ce 0x16fa574c5f306a1 0x115451545bf8a6e)) (q (w 0x293e52783509457 0xca575c5d70c3d 0x176431c4aed8322 0x1d2e3a5851c95df) (w 0x13ba447c311111d 0x83433a4af1869a 0x16f414442098412 0x2bd600d817695e7))) (q (q (w 0x2bde37087430bc5 0x173257cc5590aa9 0x74c0aa4afb8bd6 0x2bfe29d876095fb) (w 0x2c061a5834f0911 0xb62581c3810911 0x114c2904b0584b2 0x2c260458032960f)) (q (w 0x1482585c41d0811 0x164449b458f8b1e 0x164c0aa4937869e 0x190c1d38968961b) (w 0xaac33a49698c8e 0x184c2d1833c961f 0x220c42286cd0a42 0x2c46433875f0cfe)))))))) (q (q (q (q (q (q (q (w 0x10e2589c30f02a9 0xfb421b4b1587da 0x21ae43582d4962f 0xd0a58cc6250ca5) (w 0x17d430d4b1b911e 0x2c7e2fa8646963b 0x2262590c42b06a1 0x2c8e298852f0902)) (q (w 0xb02592c225145d 0xeac2d74b278cfa 0x32c3794b2986a2 0x2cae30a85ae8de7) (w 0x2ada596c5910c86 0x2ade30d83430856 0x1864597c4270bfd 0x17842ef8a489663))) (q (q (w 0x2cd6078849e9667 0x16a259bc4550f79 0x1a8c0d04b398ab2 0x9cc1f946a38ce6) (w 0x1f5c18487a087e7 0x2afa59dc4bf0982 0x105c1354abf897e 0x45c0c281c10736)) (q (w 0x13344d041198232 0xe6e15887d48383 0x18ea20bc74f0d95 0x159452449a185d2) (w 0xc040aa4a498ac6 0xce259fc305167b 0x18e25a0c2ab05da 0x2d0e176833904da)))) (q (q (q (w 0x2d160ff82010ce5 0x2d1e27284e106a1 0x2d2616e82a90671 0x53246fc3db11bd) (w 0xb625a5c1ff0402 0x1ada5a6c2d704e6 0x10742e64b4f8982 0x1ec0fc4b51884e)) (q (w 0x2d5610a81f696a7 0x7ea5abc41d0809 0x191a5acc93502f6 0x10944ab4b5b84e6) (w 0x142407d813092af 0x12341a6849096bb 0x12461878a44891b 0x276a522c30b0685))) (q (q (w 0x96416a49db8446 0x494054812896bf 0x6541c289b896c3 0x17b42e749b98136) (w 0x742224b6384a2 0x2d9e0b481f496cb 0x2da616b80ad05a5 0x225b5c1cf0b65)) (q (w 0x11e43c94b6d8096 0x252a5b7c2a11176 0x85447e4b718e92 0x1ab40f34b73829e) (w 0x2dde585844496eb 0x17542e6827704b5 0x2dee0e6815496f3 0x17525bec04f123d))))) (q (q (q (q (w 0x2dfe1fe85cd04ee 0x17525c0c1b91221 0x2dfe1fe8b7f04b6 0x247a5c1c1a90e55) (w 0x5c414a4b8582de 0x2e2647487e2970f 0x1e425c5c1cd0b61 0x2dbc3e64b8d828e)) (q (w 0x2e3e1c0855496df 0xd425c8c1090261 0x189c5bf435b86b6 0x2e4e5bb844696ff) (w 0x13ba5cac6210ca5 0x191c3228b978756 0x2e6e12185c29733 0x7925cec73b0b85))) (q (q (w 0x90c1434b9f8d5a 0x28161028a049743 0x2e8e14381df0579 0xa525d2c06f03d1) (w 0x742ab4ba78036 0x10942214ba98036 0xcea5d6c3f91757 0x12d25d7c20305c6)) (q (w 0x12d631180fd09ba 0x13760cd819d1221 0x153a5d8c5d11039 0x13dc3294bb38ade) (w 0x2ede2cb8648976b 0x14f25dcca490c75 0x15e42d74bbb8b72 0x2efe1ab83ba977b)))) (q (q (q (w 0x1f1a5e0c3cd0b51 0x1eaa3dcc7b90f76 0x3ec09747bb85e6 0xb8c4a086969787) (w 0x1a9633886a49283 0x28b25e2c0810265 0x28b60fb81f50096 0x2da25e3c07f1291)) (q (w 0x1f425e4c8c10ca2 0x5525e5c7c10656 0x2da45164bcd8346 0x2f460d18bcf85ae) (w 0x2f4e254841f0811 0xb525eac16f052d 0x25225ebc1350ca2 0x8540fa81f9034a))) (q (q (w 0x1d2e3a586109293 0x2f6616c81c905a9 0x1fb25edc37706bd 0x155a5eec7f306ae) (w 0x2df40fd4bdf86a6 0x2f86183890696fb 0x17445f1c41f0809 0x17f25f2c50f0c8e)) (q (w 0x164c5b94945928a 0x68c49982d697cf 0x154e29e855297d3 0x17ea4fcc9c113f1) (w 0x13043db45fb928a 0x1abc3ef4945897e 0x2fb619287c097d7 0x1e12194c3290f81)))))) (q (q (q (q (q (w 0x1e425f7c7b508ca 0x16d25f8c81308ca 0x1c942a34bf392ea 0x1f6419387c697eb) (w 0xc9c3e8486990d2 0x1f7c26087a2864f 0x2fe607b812e97ef 0x2302200c40112a9)) (q (w 0xc8c3fa49558a1e 0x5525fec7d117f7 0xf2c2904bff8426 0x1fd2601c4491803) (w 0x2ddc52c4bed97da 0xc943fa4b77803a 0x2d7e3148b5e980b 0x25143d484cd1029))) (q (q (w 0x2e4e3148b92980f 0x3026296897b09e9 0x1912605c1c702a9 0x1be458a4c0d8bd2) (w 0x2641d480688df3 0x244c0704c0f8126 0x3046015891381d2 0x269a609c2f90685)) (q (w 0xd1a60ac389070e 0xeac2cd4c17917a 0xd0a60cc6470c8a 0x6440704c1b85fe) (w 0x307e3578130983b 0x2f2a610c1030259 0x93c1684c23978e 0x84410b815505f2)))) (q (q (q (w 0xeb40334c2583de 0x4b2613c11f0246 0x22f45164c239846 0xb1c0f68344917b) (w 0xb1c1a148bd917a 0x22f609588bd03f6 0x2250ac5d71429 0x41c5e588bd178a)) (q (w 0x1fba45ecbfd1846 0x22f2611c7cb0646 0xd3427a4c299842 0x7bc1a244f58696) (w 0x1cd660387349857 0xd1a616c4f51309 0x2ff45e58c29184a 0x174245ec8bd0206))) (q (q (w 0x2d7e5af8629015e 0x2f8a612c6251831 0x5cc0fc44a98952 0xf7c1a84c299752) (w 0x8540aa4c2f87b2 0x13642774c318436 0x10ac53183a51132 0x186c1c089f09867)) (q (w 0x27c430e4c358c32 0x30d42ff8427069a 0xdbc006802693e3 0x34340814c801b) (w 0x3604380890376 0x7d2013c34f07c9 0x147a043c1cd03a6 0x1340d841bb8792))))) (q (q (q (q (w 0x25d453f436f83f2 0x30cc3244681869a 0x15bc2d84a7f8c8a 0x17d418186449867) (w 0xefc54a4c378c4a 0x30ee4ba852a9873 0x302261ec3e106a1 0x30fe328852d0856)) (q (w 0x1024222800506c1 0x14444918abe86c3 0x310618a8646957f 0x160a621c46b16ad) (w 0x15dc2a74c458702 0x223644681e8988f 0x192a3aac45b0ea9 0x234a624ca63062e))) (q (q (w 0xa8450848d38c42 0x1e2a625c1470cce 0x552626c7e908b6 0x31462488c4f9152) (w 0xd1a00fc01f0889 0x8441a34c53843e 0x114c22d879298ab 0x1e6c22a881e98af)) (q (w 0x11943c74c5798ae 0x85c1a34c598ffe 0x14b41be8b2098b7 0x1874284853112f6) (w 0xc843fa497b8c36 0x315c62c88049643 0x206422a879698b3 0x7d262fc80118bb)))) (q (q (q (w 0x166c3254c61809a 0x169a2cdc34f09be 0x31840fc4c639492 0xd2c4d4888a98c3) (w 0x64c0c781f898cb 0x31a62bd875a98cf 0x2f5a606c6211819 0x31625ebc103049e)) (q (w 0x552635c4490c3a 0x4b2636c53b02d2 0x144c24d4c6f8d5e 0x28e61aa8a3898e3) (w 0x272442a83311449 0x2142512c4bf0dd6 0x24fc2d3485190b6 0x19fc52f87330972))) (q (q (w 0x17dc1a8485b8792 0x24fe1118a808bef 0x16a2540c9610a61 0x2ec0754c6398c6) (w 0x17e62fc835098e7 0x255a639caa518e5 0xd3c2454c7588de 0x16b263cc34b18ef)) (q (w 0x2bc5e945ad83a6 0x2ace3128ab297a7 0x12d263dc50f0269 0x143c09944b58a1a) (w 0x2ab632d8aac98fb 0x26fa567c3db159d 0x18a458249bf8a1a 0x31fe2878104960b))))))) (q (q (q (q (q (q (w 0x2bba5b1c62916c5 0x13fc58a4aef8caa 0x4162868104962b 0x2d0223ac4fb08e9) (w 0xc845a44b418caa 0x2dbe1968b6e9693 0x6ea5c9c6511725 0x199c53541bb8cc6)) (q (w 0x1d8e280876294d7 0x28125d7c325175d 0x5446084a058646 0x32060a78c689823) (w 0x214251cc3571471 0xc4b748518cba 0x264e32a899292df 0x2d0a52fc66314bd))) (q (q (w 0xc845444b438cb6 0xc8619089409513 0x163a4a0c62117c9 0xc8c625458f8cbe) (w 0x276633389d897cb 0x181a06ac0d301a9 0x198451d46078cba 0x280e2878a029477)) (q (w 0x216a4d5c6611355 0x196423a485b89fa 0xf0e32b83c288eb 0x2c5a515c4fb1455) (w 0x18ac5c94b1789fe 0x6ee27e81ba9727 0x2eba5afc25916bd 0x1c5c14baf8cb6)))) (q (q (q (w 0x28163328a049707 0x307a608c0051821 0x13f452f4c1f8a1e 0x2a2632d8a8894bf) (w 0x2502190c65b0641 0x19740e149418a1a 0x216e331885a8387 0x173a625c2e11085)) (q (w 0x181a641c7650c02 0x85c2484c858ab6 0x309a643c3470686 0x1c18580b901ee) (w 0x32261f5899a984f 0x322e0048173123d 0x1e0a50cc0031431 0xf2c3b44c8d8796))) (q (q (w 0x32461ab8546991f 0xa4a1f2cc7707c9 0xd1c5904c7784e6 0x32561ab88289927) (w 0x146a64bc36f03e9 0xa5a64cc437092a 0x95c4d7429784ae 0x4ec3d249af849a)) (q (w 0x28b60278a2c9937 0x160e2a783770b05 0x55264ec509025d 0x2a140974c9f8496) (w 0x2444f88be950b 0x7dc027812c9943 0x1f443a4ca380fe 0x329e2608774994b))))) (q (q (q (q (w 0x32a628686270ca5 0x15aa036c06d0111 0x62c14a438b8716 0x32b652281549957) (w 0xa540b7c16f0011 0x32c613d8618995f 0x4ca659c3cd0eed 0x9dc1494cb580fa)) (q (w 0x156c4174cb78c32 0x2f6c2ab4cb99046 0x32ee03f8b9097b7 0x32f64048b150ffd) (w 0x9dc0aa4cbf903a 0xc9c48782929983 0xca410b821102aa 0x21ba193cb211926))) (q (q (w 0x110a194c5af075e 0xebc034490f8842 0x324e07f80089643 0x1922661c3270fc5) (w 0x17ec56e4cc58b26 0x7341694cc78b26 0x332e12481549993 0xd02364c8770d91)) (q (w 0x27cc30d4341842e 0x333611081f690ef 0x333e11182291995 0x5ac668cccb0525) (w 0x334e10486e282d7 0x17ec66ac6250c89 0x172c5e986468bf7 0x111c1ba895a8b97)))) (q (q (q (w 0xdec30e4cd78886 0x9242ff437d86fa 0x15dc0aa45ff84aa 0x2a3e1818a8e99b3) (w 0xa4266dcba70011 0x5b46654cdd82e2 0x2bba0b6c293052a 0x18e23a9c6550ea6)) (q (w 0x1c143a8849f142a 0x187250ac8670cfe 0x142c3294b319662 0x28a633f8a2899bf) (w 0x2cc2597cb2f0c39 0x5c45ed4b318aee 0xa22670c53d1536 0x188c3234ce38486))) (q (q (w 0x5960b2829499cb 0x339e30c86410b61 0x1862674c56f152d 0x25d42994ceb8bd2) (w 0x240bd8c608a67 0x55c0cc81f498c3 0x33be12187e299db 0x1ebc09f813b0ecd)) (q (w 0x33ce32f885899e3 0x7a5d0c3271741 0xc341a1401f8ca2 0x2e7e5cf869699eb) (w 0x33de3ea815d104d 0xff425b8cd70965 0xf45c044b38a16 0x214a25bc1e903ca)))))) (q (q (q (q (q (w 0x81419d4853864e 0x33e6120828c9703 0x6060c0826d0299 0x48c08f806109d9) (w 0x33f62b7875a99f7 0x2e6a67fc6fb197d 0x12144bd4b9b87da 0x34062eb8a9c92f7)) (q (w 0x2361bf808d0065 0x340e1dd83571045 0x1dae4a8876b0fed 0x1f444a8c15d1045) (w 0x1b2c3fa4d0583d2 0x18f461f4d079062 0x105a31ec6510a5a 0xa8c50844178cb6))) (q (q (w 0x30fe47f8cae9423 0xd12666c07d1999 0x14240984d098446 0x3436040812c9a17) (w 0x2432687c4c50dc1 0x8640aa42ed85da 0x1314371490d8426 0x11844e14d118992)) (q (w 0x343e2648d0e9387 0xb520c4c1890715 0x440b1424f849e 0x153c633858282c7) (w 0xa9414e86749a27 0x345e07689ba9a2b 0x23d268cc07d0261 0x2ea45ed407780ee)))) (q (q (q (w 0x346e521800891eb 0x19fc3a886091329 0xce44e186751a22 0x182633f870d1682) (w 0x245a0c0f912ed 0x19fc36686089a3b 0x347e2b786188c13 0x311a690c4850c35)) (q (w 0x1a4c2c64c4782d2 0x30cc0e6875a8b1b 0x2c9e59386969a47 0x349629684e1185d) (w 0x4b2693c20f1781 0x1d942024d2981ee 0xdbc5b34d2b8baa 0xda420d8af686df))) (q (q (w 0x147c08b86390732 0x106e266851d0c76 0x14c257bc37306bd 0x273c1a84d2d985e) (w 0x26941ed83e1154a 0x106e5a1841a939f 0x164c3248a7714c5 0xe141bf85b49687)) (q (w 0xf3e1e78cd29a5f 0x39407080171229 0xc48e4d3184f2 0x34ce2bb853a923b) (w 0x179a69ac4c11669 0x1a7c33944118822 0x15ec552861c8bcf 0x2c36586869f8b22))))) (q (q (q (q (w 0x67a2d2c5d70b49 0x11ec296419f836e 0x4a269bca87036f 0xc9c49c4d398852) (w 0x14bc23e8c2e9273 0x17a43234d3b8a5a 0x1af449c4d3d8c42 0x16b432546bd8d9a)) (q (w 0x19f449c4d3f8a5e 0xc9c2608a949a83 0x105c14081e49a87 0xc9c32d86970d5a) (w 0xeac1a842818642 0x16da190c5b31202 0x56414349b99372 0xc842974d45854a))) (q (q (w 0x25c26a3c22f13fa 0x66c0ce815b02b2 0x352e230851a9a93 0x7a46a6c06b0259) (w 0x35464b2888a9a9f 0x14bc29884e512c9 0x19cc34d853689cb 0x35562c883509aa7)) (q (w 0x14dc2e084110b89 0x19cc33a869b0e8a 0x250a6abc1590823 0x66c0f2499d933a) (w 0x2c6058825a83cb 0xc826acc3e30a5d 0x22642964d5b884a 0x27e64fc812c9abb)))) (q (q (q (w 0x16cc2da85951541 0x2a861ed8c3c8b2b 0x1ac5614c3d8b2a 0x35861df88589abf) (w 0x29fe2d98a7714fd 0x33ac69e838114c5 0xf844a14d639186 0x15c41f085b49acb)) (q (w 0x35a648681f89acf 0x2a22532cd6514c9 0xc842984d65840a 0x2594296432193fa) (w 0x35ae1ef889893fb 0xa3a6b6c0bb0635 0x34c613981511a62 0x35be3fd886d0fad))) (q (q (w 0x35c63fd86eb0fdd 0x20ba6b9c2a30f41 0x12fc4094d7588a6 0x320c4164d779076) (w 0x35e610189289907 0x147a080c1a90201 0x72418f4d7b8796 0xb6632882d505b2)) (q (w 0xb5a6bec2551059 0x36060eb8d7f839a 0x360e0aa857b0fa5 0xcf26c2c1f90f81) (w 0x2322105c29f0416 0x1b2417a4d878892 0x1b161ab86c485eb 0x106a364c22d18d1))))))))) (q (q (q (q (q (q (q (q (w 0x1a3445a88830dae 0xbcc4e488670d2e 0x2a7c3a889f28837 0x14343d4468d8cfe) (w 0x31a6286880c93e7 0x36264a284cd13e5 0x362e0eb81cf1865 0x170a6c6c2271879)) (q (w 0x1bec39e84391a02 0x1e026c7c8670ebe 0x35ee6bd851d08a6 0x36463da8c8f160d) (w 0x133441d8c8d160d 0x552583cd7b1b22 0xf2c3bd4d7b8bda 0x364e1c280329b23))) (q (q (w 0x20ba34ac6510d29 0x11543c64d958546 0x10941c0848a9b2f 0x1d9a6ccc61b0c32) (w 0x28a26cdc76d0542 0x8b42da4a29897e 0x84c0fb4d9d8af6 0xe6c3c44d9f8346)) (q (w 0x254c3c6439b9242 0x32c3cb49219242 0x3686150879692a7 0x347c30e84270bfd) (w 0xf2c3ba45ff8ade 0x1e3419287869b47 0x369610288428f0f 0x282a6d3c5e91059)))) (q (q (q (w 0x2e5c6064da98bd2 0x34cc5054b979a7a 0xd442c886489b57 0x57439b4dad94c6) (w 0x2a5e0c58a968e6f 0x220c308892f0a39 0x36be36886d5108a 0x332632883071991)) (q (w 0x19440a981cd1209 0x1c0d78b68920b 0x241460c85f504ba 0x8b42d84db18ca2) (w 0x35fa6dac57b1b67 0x36aa6bfc651060e 0x55430d8ceb08fe 0x36ae32885e904a2))) (q (q (w 0x1c5528b1d04b9 0xb5c6d881af0b22 0x33126d8cd7f0ca2 0x36de3288cc5860e) (w 0x35e234fc69f1b69 0x1dd422983cb15a6 0x1db2569c8130f96 0x80c6bcc7810546)) (q (w 0x26526dcc33b0672 0x36ee3288855125e 0x1484560c5591581 0x8144ee4dbd845a) (w 0x36fe34f815493bb 0x55412a8d7f0bf5 0x35fe183865105aa 0x37063f883250f7d))))) (q (q (q (q (w 0x3026bfc14f1afd 0x1dd26e1c0a9085e 0x36026e2c783097e 0x22144314d818ca2) (w 0x1b845a548638376 0xf6c2774dc78782 0x8dc2d44dc98b66 0xcec36986791b97)) (q (w 0x1b8a369c3c9040a 0x3722263c4cb098e 0x2b742c98db70856 0x225a265c2270ca2) (w 0x2943344db78782 0x1c41d984a10936 0x23ec14a40a580e6 0xb8c41848fb845a))) (q (q (w 0x373633388189b93 0x7a26e7c2e10f5d 0xb7410581e7001a 0x216434386d70d5a) (w 0x80c43386971086 0x5744468bbe801b 0x274e22589d2911b 0x2a946e8cb1d02a9)) (q (w 0x3756101877a9ba7 0x2b5a6ebc23b10a5 0x12ec44b4ad78892 0x131c58783389bb3) (w 0x19fc4ca83c50d9a 0x55c14a4b0f90b2 0x12ec3704ddb83d2 0xc1416b4ddd897a)))) (q (q (q (w 0xc146684ddf82aa 0x18e41cc8a3c9bc3 0x144c6e543998c6a 0x18404a4a3d8892) (w 0x230c23f8b969bc7 0x235c1c984a0972f 0xe4e25e89c9152a 0x1eca6f2c1750011)) (q (w 0x10a44794de78982 0x226f4c0e901c2 0x15ec4124deb816e 0x55c0ae81970aee) (w 0xbb61768d10832f 0xa4c14a80171bd1 0x31ca6f7c0091bdb 0x378e00480291bc6))) (q (q (w 0x2a9401785f70c35 0x2f41a845f798e6 0x47c03085f698e7 0x13ac3234df18176) (w 0x19442fa83150bee 0x2a9455583509be7 0x37de2bd861c9beb 0x35b60928d6d0241)) (q (w 0xb40308aa501d5 0x37e605b81550242 0x3a26fdc0bb01c1 0x186c2f98351070a) (w 0x2eda1c2caa50c3a 0x2ede18b865109d6 0x63c6754385870a 0x554149829504be)))))) (q (q (q (q (q (w 0xa540c680e09bfb 0x37f66fe80b702aa 0x37fe05d83150245 0xa540aa80171bf5) (w 0x2b9c14a4e01939a 0x380e61e847f0c3a 0x199c3288daf0679 0x5340cd82bc9b5f)) (q (w 0xaac15782930476 0x381e2bd88789c0b 0x132a384c5590e11 0x2992265c6511686) (w 0x29963288d671aaa 0x5546aac0bb01c9 0x8145084e099576 0x24bc24f4e0b8cc2))) (q (q (w 0x383632883ed0b86 0x36924b8c19b12e1 0x66c0f34da58cca 0x15bc701875a9c1f) (w 0x90c4294e039536 0x3ec0838dee9c23 0x50420d4def91fe 0x3b407d8c070f52)) (q (w 0x23aa20dc8150cce 0x1eba475c6670282 0x384e0cc82d701f6 0x1ebc70ac0fb0259) (w 0x146a70bc32511d6 0xfbc1d98c8908a2 0x26ee25f849f1376 0x385e418806b1c2d)))) (q (q (q (w 0x220c4ddcac31375 0x1fac03988670e0a 0xc943338e171002 0x385e0358c690f82) (w 0xf041d989a70939 0x127628e851f08a2 0x23ac3568e1303cd 0xc9433386510d2e)) (q (w 0x1f8c4188e170f82 0x36be0a08dae9c27 0x241a70bc50d0f95 0x5243b44e198ca2) (w 0x3ec5cb4e1b8282 0x30844a08dab1b02 0x36aa4a0cc0d0bd2 0x250409582d51b02))) (q (q (w 0x12724a0c651181a 0x199c3d781410982 0x36ae1f68de6893b 0x127607680fb0939) (w 0xb546d88c3704b9 0x30840388073093a 0x220c382865100d6 0x1276192866710ce)) (q (w 0x2acc1d5847f09dd 0x386407d8c37163a 0x200261bc65105ae 0x1a5c35681e7093a) (w 0x30dc0cc83250cce 0x1f0463484931282 0x114c1518dae893b 0x3ec400882f0f5e))))) (q (q (q (q (w 0x35340f34941864a 0x1a5c16b86ad0332 0xc9433386511282 0x1f8c3e887c1093a) (w 0x37bc16b449d9c26 0xa540ab8b9f0332 0x250619286670ca2 0x1f0250fca1f1c19)) (q (w 0x379429d49419282 0xb5434a81031a56 0x1434328825512f2 0x12744a087e28d2b) (w 0x1ac03989ba893b 0x1c1444186ad03d2 0x191a4a0c8670d2e 0x194425c8515151a))) (q (q (w 0x26ee1e28d4a92f3 0x146a24ec50f0939 0x1d244bc86131582 0x219c33f8dbb1106) (w 0x30de102882a951b 0x5540e689ff0a8d 0x202c16b815d06ae 0x1c9428686510836)) (q (w 0x106e33383250c9e 0xefc2c289bd1529 0x1d440fe85b50b62 0x32424dec6670cfe) (w 0x324641189ff82ba 0x12fc4de8d4b8ab2 0x180c29d8b630836 0x16e432787251902)))) (q (q (q (w 0x273c333832503fa 0x20c40fe82030ef6 0x73448282d28837 0x352c32885b10eb6) (w 0x320420d853d19d2 0x7f4333864f0e4a 0x30dc40087d1064a 0x132c46f8dd28837)) (q (w 0x20ac482c77b0d3e 0x80c10281fd0836 0x12743f187c10a1a 0x114c4a589bc8837) (w 0x20c441784bf0546 0x199c33f8749101a 0x343c1aa80a2939f 0x2d2c4de86e516c7))) (q (q (w 0x184c2f085df0ab2 0x204c151845310aa 0x1d2443386fb102a 0x343e33383250cfe) (w 0x199c15184530c25 0x14344e78c369a97 0xcd44a54d4d864a 0x1f5425f86eb137a)) (q (w 0x1d2470b87d71162 0x20024a5c6670cfe 0x30dc192894b1a9a 0x309407d8d809a9b) (w 0x5042eb87b119aa 0xa8c2298dbb0c22 0x1d243e988351006 0x2a326c0c6670cfe))))))) (q (q (q (q (q (q (w 0x199c1518daf88a6 0x109421680e29b63 0xc946d8882e885b 0x270c6ee8b4a9b77) (w 0x2a3419a82ab132a 0x385c45887d50557 0x199c433888303fa 0x36ec4004dd3864a)) (q (w 0x7f41928d811ba6 0x35363e08d4d040a 0x352c25f85591379 0x19fc6d887490fd6) (w 0x1f143f287dd0fd2 0x199c20d8d4d1002 0x127410281fd064a 0x26f220dc50d0f82))) (q (q (w 0x371c28d4d4d897e 0x220c2f085df1376 0xa8c229886710aa 0x20d4401880f097e) (w 0xc9433387d3106e 0x264c6874d81840a 0x1ff440982a308a6 0x343e19288151c2e)) (q (w 0x36ee4ff8d4b104d 0x32541db84531931 0x16d46a683bf1076 0x1bbc0fe8dbb0ab2) (w 0x1d2443388830df6 0xc9432787250cfe 0x1e40964c958cce 0xcd419786089933)))) (q (q (q (w 0x2e9c70a46098cce 0xa542ff81791bda 0x264a2ffcc810526 0x204440984530c12) (w 0x18243094811902a 0x35342ac882f08a6 0x20c4333867f0e92 0x1a542ff88011022)) (q (w 0x38026eec50d03fa 0x37b45d3801715b6 0x3204701829502f2 0x114c3048b709bcb) (w 0x37943f4867f1a9a 0x20043b787dd0fd6 0x7f419286671bba 0x1434100820303fe))) (q (q (w 0x1f0424e841b186e 0x186c21780e496e3 0x23ea6eecaa51bea 0x2a3466883351ac2) (w 0x1dd440984cb08a6 0xaaa546c1fd0cce 0x220c0fe883908a6 0xaae192866710ce)) (q (w 0x27041248cc7035d 0x287c07682d505ae 0x2414546877b0556 0x1c1410181fd0ca2) (w 0x14343af873d10ce 0x27e2124c3250cce 0x27341298009020e 0x1dcc2658cd10526))))) (q (q (q (q (w 0x7f434a82490a1a 0x2dc461b87e30406 0x143c3e0849d0836 0x94e6fb81548493) (w 0x146c155c3c91055 0x28a42eb861b0892 0x220c286880d097e 0xb6c333832510ce)) (q (w 0x1a5c3568d4e8837 0x1274142843a893b 0x146c25e84bb1472 0x16a42ac861d0892) (w 0x1edc14f83c901f6 0x106c3eb8815106e 0x1b5c3998141066e 0x19fc42186fb1106))) (q (q (w 0xc9433388670d2e 0xa16301850d05b6 0x199c20dc1491085 0x37e400444cb864a) (w 0x26c03a8079107e 0x2a94030802d0126 0xa1614287c08d2b 0x112430b87331671)) (q (w 0xf2452f85d70cfe 0x200c40384bf1452 0xc9433382850ffa 0x30dc3e0850d05b6) (w 0x8b40cb42858f82 0xc0424e8155005a 0x1dd40cbc0fb060a 0x167c2868e1713e6)))) (q (q (q (w 0x24164ff87ac9073 0x27e60aa83010f42 0x73c4fc8b3d0f4d 0x112428d83bf0b66) (w 0x186430d85590af6 0x18ec2eb85851a3e 0x52441c84bf1452 0x23ac44187510e4a)) (q (w 0x219c33f864f1086 0x20e616d83250cce 0x5243db81970f05 0x20e43eb88430282) (w 0x167c16d83250cce 0x5041df8700832f 0x65c3e047018b66 0x1e8448287a6832f))) (q (q (w 0x1a342ac81411073 0x75c60385b11866 0x193c39282db060a 0x5524fcc667064a) (w 0x7f44fc83011902 0x15bc41c49f98a1a 0x1a344de81410ab2 0x193c39289f9180e)) (q (w 0x143416d83250cce 0x16cc0a08c389073 0xc140eb8c070f6e 0x1a546fb49f98cce) (w 0x1a5607d830102aa 0xc7c0a0827b153d 0x27e434a8c070f6e 0xc9433388390f06)))))) (q (q (q (q (q (w 0x65c10181fd0a1a 0x1ed20cbc2850f82 0xa8c40942859ae6 0xe2c2d446959c2e) (w 0x16241e4883988a2 0x127441a815d14be 0xc9433f87330546 0x22c452f45898cce)) (q (w 0x18ec13685890fa6 0x19fc3a884bf1452 0x210c0a0828501f6 0xc9434b86d7066e) (w 0xa8c41d45898cce 0x5f42c489f98fae 0xc14180869502aa 0x50419b88ad050a))) (q (q (w 0x199c34b88430dae 0x14346c082db064a 0x1b5c14283368b13 0xc94333869711d6) (w 0x1e042b98db291d7 0xc9424e82a319ee 0x8b4564851a943f 0x161450f876d1162)) (q (w 0x1a540aa84bf0c76 0x1b5c3a88149066e 0x1a5c33f88431106 0x3ec182830110ce) (w 0xb6c192866711d6 0x1b5c19b4a1f8a1a 0x20ec1518a8d8d2e 0xc943338a1f0fae)))) (q (q (q (w 0x114c3d34a1f85b6 0x50428d8a9f8f6a 0x75c2d983bf152a 0x199c4338883060a) (w 0x32542b981549593 0x2dc605e80ea9673 0x5541ed802d06a2 0x80c1808b390ee6)) (q (w 0x146c0a08449153e 0x16cc53b83bf152a 0x18ec5648d4d0b0a 0x19fc4a588830ea2) (w 0x199c68784bf10ce 0x20c40fe82db064a 0x1f040cb8589143e 0x65e3f1850d0492))) (q (q (w 0xcec3698ad70da9 0x203c4f983c90282 0x2c522c4c3250cce 0x175c22483ed14b6) (w 0x33ac30c861d0f66 0x1ec41e485a90ab2 0x1ccc39e8141066e 0x1d7c42186fb0dae)) (q (w 0x199c43386970cfe 0x361c3694a1f864a 0x1e8459d81410da7 0xb6c19286670fa6) (w 0x50426086d294b7 0x296c50f88030f4e 0x143419286670b12 0x382a2c4c30905b6))))) (q (q (q (q (w 0x203c4f988130282 0x146a369c3251c2e 0xf242298337110a 0x199c3d887b5050a) (w 0x220c0dd8834943f 0xcec46486d508a6 0x287e3338a1f0282 0x287c26082851519)) (q (w 0x218a50fc3250cce 0x1e9c45681410982 0x16243698a1f1006 0xb6c19286670a1a) (w 0x300c3ba45898612 0x220c547869f1bee 0x27cc0a0833b0daa 0x143418482db0cce))) (q (q (w 0x36d420d87688da7 0x5542bd86190c82 0xc0c16d83250cce 0x94a20dc3070612) (w 0x50426088c90892 0xc0c16d83250836 0x94e19286d3060e 0x2b4c2298dbd1a95)) (q (w 0x199c70b8813151e 0x232220dc50d064a 0x220c20d84c11aea 0xcec36886d5108a) (w 0xc9433387af0282 0x94c400830905b6 0x339a129c7c10b12 0x16260fe81550af6)))) (q (q (q (w 0x1b5442288830835 0x1a540a083390da2 0xb6c192866713e6 0x2c8220dc50d0612) (w 0x16cc04d8099008a 0xce46ca87d0808b 0x35d428e87190dae 0x106c3d781410982)) (q (w 0xb6c18483250cce 0x1b5433d80448837 0x5042608339005a 0x1e9c45681550ee6) (w 0x1624286841b0ffa 0x94c0fe8203186e 0x199c1818309060e 0x11616d87c1064a))) (q (q (w 0x372a129c3251b49 0x19fc52f87330892 0x2fdc380441b8792 0xc5c0e781d70f46) (w 0x29722c4c2db0cce 0x1f8a33dc7a317ee 0x143c0cb8249008a 0x65e4e08008808b)) (q (w 0x7f42ff86d38f86 0x1ac5d386ad03d2 0xb140ab812d0d2e 0x199c47f8293052a) (w 0x11412487c1064a 0xb140ab849c8bff 0xc943338293052a 0x50422981c0858b)))))))) (q (q (q (q (q (q (q (w 0x20dc40188350c12 0x81419286670f62 0x33420e0c20103fe 0x378460381c11592) (w 0x7060fe850d064a 0x3ec0c7875b0da5 0x273418f88ff052a 0x7f40e08151029e)) (q (w 0x9243e085ff058a 0x6346f441c1808a 0xc1c0aa8293052a 0x9240e083030612) (w 0x7f461e41c1808a 0x297c4a081550fca 0x55c0c782730ede 0xa4c0a4844908fe))) (q (q (w 0x1a3430c861b052a 0x1f7451485d7097e 0x199c19282db0a1a 0xcdc0de8180858b) (w 0x7f405281e71282 0xf042d986e10cde 0x297c28d87e5077e 0x1fa422985df1376)) (q (w 0x1d4431d8585058a 0x1c1444186d70d5a 0x28a443386970cfe 0xb6c1928667097e) (w 0x94a0c0c50d0fba 0x16243d187e50282 0x94e16d8325070a 0x1f741298dfd0631)))) (q (q (q (w 0x20040c087eb0a1a 0x70414982730f82 0x3772129c249008a 0x1f943b782c591be) (w 0x94c0fe82050406 0x11440081810fd6 0x94e0e087c10492 0x384055811b032d)) (q (w 0x2af44e6802d0526 0xc94265876f0cf6 0x65e28687dd05b6 0x1e8c5fb81411329) (w 0xc7e3ee8667157a 0xc64070890118e5 0x5440a7802d1576 0x1f943b788df063e))) (q (q (w 0x65c0fe82050406 0x1fac12987e908a6 0x704400850d0302 0x11412487c1064a) (w 0x3e44e040458a1e 0x11fc05e80e48303 0x21643998a3c832f 0x199c1e4867f152a)) (q (w 0x2c48841c1864a 0x240ce82410493 0x3b407c8b2710a6 0x371402f812516c2) (w 0xa7c14c841b0972 0x7040a4850d0662 0x94e3338325036a 0xc7e34b86d71a0d))))) (q (q (q (q (w 0x94e192866704a6 0x66c12082490011 0x3e45938853033a 0x1846b68b6101da) (w 0x37142ac861d154a 0xf2420d85a90972 0xacc198829f0532 0x1434192867f0e66)) (q (w 0xc7c0e081490cce 0x114333832504a6 0x12fc20d41c18f82 0x199c0e08e170fae) (w 0x2a920e0c7c1064a 0x92630d858d0722 0x28a425f85d70c76 0x1d44171880d04a7))) (q (q (w 0xa7c33383250cfe 0x3218fc1b50532 0x199c3c18c8d00de 0x65c61e400d864a) (w 0x321c2c227032f 0xe14006c7830292 0x1434068831f106e 0x66c2eb8248863f)) (q (w 0x3e407b8de28493 0x17dc6f883db0256 0x66c1298c68893b 0x19fc3a882e30502) (w 0x199c02287c1064a 0x1b2424e815484a7 0x94c41b800d0b13 0x34414f8299063e)))) (q (q (q (w 0x94e0e087c1008a 0x55218fc3850b11 0xc7c0064589870a 0x94c20b85ff906e) (w 0x1f04022832501a2 0x12746c142538382 0x175c3b683850c32 0x12fc17186390996)) (q (w 0x94c70b87d70fa6 0xc9433f87510382 0x70633380450f82 0x94e22883c510b1) (w 0x25c06f812b19f5 0x146c03083bf0136 0x186c224847f154a 0x203c25f8a290bae))) (q (q (w 0x1de204dc50d0efa 0x35342ac856f13fe 0xc9432787250eea 0x25a06fc2030cce) (w 0x37c41ed80610256 0xe1436481550bee 0x220c286809b01be 0x7f4333832510ce)) (q (w 0x7041718203040a 0x17fc3e080451002 0x704102804501a2 0x27dc2fb40618f82) (w 0x65c31d8d830b0a 0x1db425f8d4d05c6 0x18470b87d70fa6 0x7040fe82050406)))))) (q (q (q (q (q (w 0xc94333867f0ea2 0x922030c0450f82 0x18ec14f82990836 0x1edc3d082810c72) (w 0x1b5c44083370282 0x23a433f87510d2e 0x241206fc667064a 0x1ec44de8c330ab2)) (q (w 0x1a342c281410f42 0x1c9433f87510c76 0x7f433383250c9e 0x94c1354197840a) (w 0xe4c08b83eb0672 0x1edc0788b350282 0x7fc1008197102a 0x1a3c38286d701be))) (q (q (w 0x23a460388670d2e 0x1f04192866700c2 0x186022850d1002 0x1b8c0528e0f0ce9) (w 0xabc2ef83c10cde 0x22c43ea851b1376 0x12fc514826d1b2a 0x1c1417184170d2a)) (q (w 0x1a5c35688671106 0x376206fc667064a 0x297c2b28563097a 0x19b40ae8a3e832f) (w 0x7063eb8d451ade 0xad425083b303cd 0x26ec28d81c1056e 0x1ab443388830e0a)))) (q (q (q (w 0x7060cb86970d76 0x2b3c0948d6718e5 0x1712124c05f044e 0xca2135c24307da) (w 0x55405d81290122 0x20a4124875b045a 0x12e425e84bb0e62 0xb740cb88370382)) (q (w 0x352c19b855905be 0x3441d82a308a6 0x34406f87d7102a 0x19fc3a486970dae) (w 0x114400850d00c2 0x363e083250cce 0x36044a5850d139d 0x1434030800d0123))) (q (q (w 0x363e083251002 0x23ac42181410f6d 0x23a404883250cce 0x1f041928061001a) (w 0x3628680451002 0x312a030c5d71735 0x106a0cbc6670282 0x274a0e0c3250cce)) (q (w 0x19d44ca8a9504a6 0x199c14f83310493 0x1a7c6f9858884db 0xcf40a48775055f) (w 0x1b5c0e0880f04da 0xb7c19286670d2e 0x203a0e0c50d05ba 0x17d42c289dd161a))))) (q (q (q (q (w 0x70425c86470c92 0x19fc399850d0ca2 0xa1a0e0c3250cce 0x1a5c35d8b9f056a) (w 0xf2441c885a856f 0xca619286670ca2 0xe7c250803900a9 0x112c371858b070e)) (q (w 0x127a01cc51908a2 0x1b8c0f383eb0572 0x146c1e083c5014a 0x1a0c396803900ab) (w 0xca433986930cea 0x52415b815d02b2 0x180c317826d067a 0x219c44187051392))) (q (q (w 0x1ccc34b86ad0dae 0xc940cb86670cfe 0x2722194c2dd05be 0x15443387050072) (w 0x1a4c33a86830e5a 0x219c44187050ce6 0x5240ac86970d5a 0x70201cc33d056e)) (q (w 0x2e6c41640558652 0x12e469e86470bae 0x19440e08055070b 0xc94333875f0e7a) (w 0x1dd4157880e80ab 0x33c48841c18a1a 0x363c07a80f30336 0x90c1f68e0d057a)))) (q (q (q (w 0x1a5c33e88670e0a 0x1dfa1cfc75f0e7a 0x7041cf8833055e 0x145442d41c19ac6) (w 0xa7c14c81c10836 0x15442183370292 0x199c34b86d70ca2 0x1843d94055864a)) (q (w 0x1863288d3d0c8e 0xa645cb839f0f65 0x12e41948337053e 0x143402a89f300c2) (w 0x1d7c39e86970dae 0x1f4419281970cce 0x92202ac7c1008a 0xc9433382dd0666))) (q (q (w 0x30f2030c20103fe 0x2c740aa8add0be6 0x203c34f88df154a 0xabe28686510eea) (w 0xaf40ef82991741 0x19f435d8243073e 0xca610083250d2e 0x7043bf82611b7d)) (q (w 0x20ac3288b431ac6 0x199c19a82488383 0x1ebc0a083390532 0x1b5c03083290382) (w 0xabc10081ff0d2e 0xc940fe82050406 0x1cf432883850cce 0x81410182af0ebe))))))) (q (q (q (q (q (q (w 0x1f44333832503fa 0x200402287c100aa 0x35d442d4055801a 0x29020e0c3250ca2) (w 0xb740ae81591376 0xcdc15b897905be 0x204c34a8d4b1422 0x1a5c36b88671106)) (q (w 0x199c192867f0e92 0x1b5c13680388493 0xc940cb86670d2e 0x184201cc2dd05be) (w 0x175c41782a308a6 0x9b633386510c8e 0xe4157cd95066d 0x19fc3a4826d0972))) (q (q (w 0xc9434b86d70c5e 0x1f440e082490cce 0x204c6d8880e8073 0x94c2258dc68493) (w 0xcd414c8995152a 0x36ea15bc3250cce 0x1c9c53283630ada 0x1ed433684e914c6)) (q (w 0x2a2a194c8350f02 0x1c9c370856907d6 0x146c5a5866d0782 0xca42298d4b1376) (w 0x1d2443388830df6 0xc9432787250cfe 0x7fc10281fd0cce 0xca625c82010406)))) (q (q (q (w 0x504194823d1745 0x12e403082b70672 0x1aec36b824904da 0x19fc3a486970cfa) (w 0x8140fe8667064a 0x9246e987d28493 0x3402a8039040a 0x11440087c10a1a)) (q (w 0x3b46e48852801b 0x55c0f4806b025a 0x1ab4149823b052a 0x15619280398d2e) (w 0x23a441b831f0f05 0x26c3d8424985c6 0x220c41b880f0e2e 0x143434b867d10ce))) (q (q (w 0x18744d9875a8137 0x26c6ee8ae7069e 0x214c076812d0036 0x92414a82930476) (w 0x1540fe82050406 0x1143e083250cce 0xf042c64055801a 0x214a04dc51b0c76)) (q (w 0x55c11d81e91abe 0xe2124c2950526 0x1b8a01cc3250cce 0x18412984bd0976) (w 0xccc17188150cea 0x7fc192866705ba 0x1bc45b140618402 0x1564339814d137a))))) (q (q (q (q (w 0x215430985e10bbe 0x203c30484530b72 0x219c37d88131022 0x9b6333867f0e92) (w 0x17c1c38d17023d 0x1ed4704872f017a 0xd440a0844908a2 0xf6c23a8a950a36)) (q (w 0x20d42d98a77077e 0x219c44187050f02 0xade2c284bf0cce 0x17842ef8db70a35) (w 0x18ec15b84531376 0x220c13684bf1452 0x199c33f875110ce 0xefc4a6426d83fa))) (q (q (w 0x220c4ca851b066a 0x199c33f874910ce 0x94c37042b783fa 0x1a5c33e83351c0a) (w 0x20c2129c3250cce 0x80c100806104da 0x143401c820503fe 0x20043e0832500aa)) (q (w 0x380201cc00d008a 0x3e4004825f02a6 0x2b44298dcf1ac6 0x7a4035812d01da) (w 0x8ec14a81570566 0x199c34b86ad0526 0xb143bd4055864a 0x1860fe8203186e)))) (q (q (q (w 0x1ab4124405580aa 0x2652124c3250d2e 0x175c25c86110662 0x34a4443426d8c92) (w 0x1ac18fc12d058b 0xa54700815703d2 0x2b742c9826c8653 0x20bc3d784530652)) (q (w 0x1d2434b86ad0ca2 0x20ac33383250cfe 0x199c0cb82490382 0x36bc41741c1864a) (w 0x7f43338325065e 0x12f425d825284db 0x203422982b71b5e 0x7f41928667105e))) (q (q (w 0x14340e08c3704da 0x1f04006803900aa 0x2032006c0451002 0x106c01cc831097e) (w 0x1564158667064a 0x66c2eb8a9d0135 0xa0414f82991452 0x1f44418880d0072)) (q (w 0x19fc3a888671106 0xc9434b86d7066e 0x70616d859f0cce 0x94e18d81d50241) (w 0x15628681c100a9 0x35342ac856f1921 0x1c943e88831101a 0x143433383250c9e)))))) (q (q (q (q (q (w 0x1f044008055186e 0x5e4619882a80ab 0x53c0eb812d0036 0x9cc429831b01da) (w 0xa4c0fe82050476 0x199c02a8249052a 0x1563e082b305b6 0x1b5c06f89f9066d)) (q (w 0x24419286670d2e 0x246286832505b6 0x289425f85e10135 0x20d441b880f08a6) (w 0x19fc3a888671106 0x114c15b409b8cce 0x80404d882f0072 0x244124820503fe))) (q (q (w 0xc94333850d00aa 0xb6c02288010f82 0x5045874055801a 0x2c5c41640918cce) (w 0x12f42c28a3913de 0x16a425c8a3d0976 0x20ac1e4841b13ba 0xc5c18a81550d3e)) (q (w 0x20343bd87af053e 0x219c37d86030fa2 0x210c0a4867f0e66 0xb6c34b86d7066e) (w 0x10da04dc667064a 0x12f451c83b7092a 0x106c2d48a3d0976 0x1bec37786030792)))) (q (q (q (w 0x37e33f873310ce 0x1f0419281970135 0x1f0433382490a1a 0x1f04400806105b6) (w 0x20bc6a587d080c3 0x7f42d885590137 0x199c192867f0e92 0xb405e80e08383)) (q (w 0xc541f0815506a2 0x156404887af0b6a 0x1dec417809b08a6 0xb6c0e081d70b22) (w 0x1d24100820303fe 0x7f433383250cfe 0x173a04dc2051056 0x2f632885cd0162))) (q (q (w 0x3841f084290911 0x55401688fb1576 0x2443d78317062a 0xb6c417877b08a6) (w 0x814192809b1056 0x2004100820303fe 0x3402a80610f82 0x1b5c1574091808a)) (q (w 0x199c3e883250d2e 0x24416d86670492 0x1f04006805500c2 0x347a006c50f008a) (w 0x2dc08f40458bda 0x18607a867080ab 0x182006c00d1031 0x343fa406181e6))))) (q (q (q (q (w 0x266c63883b6801b 0x114422580cf019a 0x1bbc1f68763087a 0x24643387050df6) (w 0x1c7c1de80710ce1 0x33c29c855f1912 0x10ec36289ff07de 0x1bbc37d8725086e)) (q (w 0x26e3b188670c9e 0x2f7a0e0c5ed0c31 0x13043d2424982ae 0xa062c88a0084db) (w 0x278424980df10c9 0x8a40c98d910c3a 0xc340fe815502fa 0x271c1a183470622))) (q (q (w 0x37e33f870d1122 0x37c157c50f1001 0x32143da40df9032 0x146c69a88650f5a) (w 0x364438684930fc6 0x20bc229851b1b56 0x55411582291b22 0xd1c17f8311061a)) (q (w 0x1c3440089c70686 0x37c4e488d70cfe 0x31a400688190a1e 0xade448882a81bf) (w 0x206406f800d0cc6 0xabc1ab809081bf 0x20b441187d118d2 0x196441840919032)))) (q (q (q (w 0x37c04888190637 0x34d44e387ae8123 0x1f8c287880107da 0x3463489c911ae) (w 0x363c067867081bf 0xe24079882f0e3e 0x266424f85d90a6e 0x1cf41f68b9b04d6)) (q (w 0x90c4e488d70ebe 0x1f444188039055e 0x24429f84930fc6 0x3206fcc6901be) (w 0x20ba194c0df1836 0xbec3a981551662 0xd0c41882db05f2 0xca46348831097e))) (q (q (w 0x20b4048800d01be 0xadc41840919032 0x198c15bc65901bf 0x24640c800d0122) (w 0x121c05e81510afd 0x224446185e919d6 0xd5c229809a8653 0x1f44411882f101a)) (q (w 0xe1650983448137 0x143c286809b1001 0x24429d83290f82 0x197c417409b801a) (w 0x3429d83290136 0x35d428d409b8122 0x15544c580e88653 0x30440c881930316)))))))))) (q (q (q (q (w 0x143c1a18347111e 0x26e04d800d138e 0x1dea1cfc9c51635 0x26a1d9c82b040e) (w 0x173a04dc00d1836 0x2c9432885ed04e6 0x14ec022815487df 0xd0c115822507de)) (q (w 0x9ec2e743ef868e 0x1dea20bc65104e6 0x146c647841b827e 0x1cd4583882f08a6) (w 0x19fc3868155148a 0x8bc287850d1002 0xd0c1a381cf0456 0x3404883ef0136))) (q (q (w 0x19fc386832887df 0x143c28688010e6a 0x26c18d83ee8653 0x194412d8d2a8637) (w 0x34a21f7c50d0a1e 0x11d600280070106 0x73c0aa822907de 0xfbe5228343068e)) (q (w 0x74070811b0259 0x62c243855506be 0x5544f385770322 0x73c28783ef0a76) (w 0x2445228343068e 0x22c09643ef801a 0x143420280af01c2 0x22dc30d85d108fe)))) (w 0x17b413982791496 0x19441f7831d02a2 0xd0c1a381cf0122 0xfbe04d831b001a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,8265145753303577206878),(15,1130522268155568263),(19,1008923428546740368),(28,138553095626845),(31,100957481212298032757440582),(34,1121529914053157045),(40,9224385467731911786700),(42,6936682921528952774796),(48,1824007880823758854),(50,9334975834338937225364),(54,82209907429036952849022983),(59,842269899086766219),(67,130303873360038),(70,941344690694856838),(72,599230687088090079959381164094),(77,5132004294265802309690670461993022),(81,6937420966373282454330931436748870),(82,963221926115824786351459786767),(83,916177787583101432530488442964),(88,950361788171845811),(94,73753441132048326315131060),(106,673497714993779046120530518030),(111,12953026672),(128,9224218816400803995787),(130,1794195),(140,386576056749472643801173466243810168381466),(166,222104838832168),(177,10847144907794660253719),(178,12282355881),(181,842273747176317063),(182,127006143865004),(183,824254950284607626),(192,10537279627),(193,891425031574052344718489616454),(196,36271648864101102483046444),(203,29319919406308679481688093),(207,1918682085339187970058),(219,1121520017173348565),(221,1585329197751697440),(224,136905507012789),(225,7464233779847732961745848897241160),(242,91276187042908412123127846),(260,1842034374364004401),(261,792320313167227027067490271249),(282,1080969475564880016),(283,16711876713),(284,8855301946026721869968),(291,34456525915544702910005266),(292,127008760193063),(293,12282405011),(295,9224218816401206624403),(297,5111711971772919562686222809907348),(309,111829881506892948957519927),(310,7084252339178893434944),(312,126034796609696959604080660),(320,9335174030110903369933),(322,9150404801458388541468),(331,133602945056915),(341,16106922065),(343,1826902),(347,106111530041441),(354,86322065817734),(364,623989184498667170528427737242),(374,37782510950181813489213480),(378,37478951172067865624117276),(382,1126006022265520285),(397,4888615379021982264603303446560830),(399,10537255046),(400,8892344075504785686704),(403,516155),(404,41875712459471096580989605130753671230),(416,106115489980585),(420,186372858675272),(429,1040449725651321031),(432,4908912643605202259445476209877192),(439,69822329064270008021229734),(440,127243279833567804797796360),(443,127008761258150),(446,16711819465),(450,1085473625686311080),(453,36271648864101102147436584),(457,316941969976580760890507526170),(460,7707632599820903830486333428211784),(461,1116992773347090489),(463,16980123793),(464,119311240405195),(473,131951059410991),(481,1657393389933232205),(487,279803768429039432424491483185),(498,67707852749232456374354064),(503,41376765180734203805596195081736142910),(504,27112816739),(505,851278747743387815),(511,999919528296767635),(512,8966153569797357592710),(515,619043167846122103570580537546),(520,7504798598752878630140239046606888),(523,1094498969231794357),(525,79171347030045),(534,121510330310792),(565,136903762043084),(570,95668048912528),(582,1117015867454570648),(583,9150598492536249622680),(584,106115557032093),(596,995413179554291858),(599,792320315380849830561017430048),(601,1126033512204001434),(602,139102919409821),(603,50179614501320403205255507223513284614),(611,1837521980522823709),(615,37480131907821365445066780),(616,123709890977992),(620,139103053766856),(622,17833574512392270791196678),(626,1121520017173250205),(632,1135030266232520860),(633,106389641527148872540094481),(634,1135028616763613340),(665,1085491220020134100),(681,1089998668676251814),(704,76171477306276163790143656),(705,9150666051479267508390),(707,132506252443863),(710,4132561606655254822952),(711,299616552193190518950048956448),(714,9187564032779745624237),(717,76473561182720885484126380),(722,1666466566462398514),(726,15906513073),(735,7545972555182002948031948809470034),(741,626473226892803381103231918235),(749,113643749955256794804297784),(755,162181455118376),(764,1139545409590984885),(765,626473226892803394847127330996),(771,124526480408516941180502096),(773,911162559004888571988586995760),(798,9261369030620590309532),(807,233105055793214),(820,213856219643910),(821,13651153631026661179442),(823,213310893555784),(824,222652312666118),(825,213308745809960),(826,224853617901608),(827,3449143),(828,3481969),(830,3547451),(831,227057741840446),(832,1135039612752502985),(835,3514641),(836,3514649),(839,3514653),(841,218256548134952),(843,237503102304318),(844,2048225),(845,3187043),(846,102814740201606),(848,3350823),(849,2140056523923073073162),(850,164378196393990),(852,166584602312766),(854,3547439),(855,12550627462),(856,2596457949339663019897467078934560),(857,3383607),(859,316941969902793790644325449754),(861,3547447),(862,11843327642267988451354),(863,3416379),(864,3039547),(865,2842939),(866,13208332681419566800943),(869,11806479192865622130736),(875,3547457),(876,38689094494807957900247062),(877,3210111812980367835146),(878,3285347),(879,220457719136328),(880,222656742391880),(881,224306009833544),(882,3318099),(883,826972359320187247040204963910),(885,4612122917624927993888),(886,3481935),(887,3514703),(889,2332704912893443004169322554933273),(890,3383639),(891,2842967),(892,21269980649851854681295169527417667606),(893,3514711),(897,1824024375511933004),(898,3514715),(900,132506989699153),(901,27112915043),(903,1040453574210543751),(906,869293696008708268),(907,94905288935628472513347613),(909,792320313167227029267520159773),(910,1085489020191482032),(913,3449191),(914,3481959),(917,75566792792319196128297106),(919,4132561611054912176172),(922,1135030266030686301),(923,316943783365179566349508534286),(924,3383667),(925,3416435),(926,3449203),(931,95669055742107),(933,2596448045819348736855267885908000),(934,1126015917870137491),(935,176480206962750),(937,37783396492988639789695036),(938,316949224343168704206558650393),(940,38689205319407381657550910),(941,1135039612819210412),(942,38690238436163497690366014),(943,230906032537662),(944,1126033512673812693),(945,38689869442725882091987006),(946,1126033512673747122),(949,8855301942176215605295),(963,864786796167815192),(988,105565331505215),(989,8264843975289668640829),(993,1080959577744744497),(996,1004402780179947574),(1054,8264925050529462878257),(1055,14832836817),(1056,9150621011627119288416),(1057,38689094508322055652769824),(1058,3449209),(1059,3088705),(1060,2596448045819606860651415803920416),(1061,119311441690777),(1062,1085494518957400233),(1063,2596448045819348736853068325781536),(1064,36574286196931022201487422),(1065,4722789854223926706202),(1066,38690090862203211029659704),(1067,194072393007166),(1068,38689205319405182097276960),(1070,1117024664621293736),(1071,91277699689437103546294314),(1072,12282355847),(1074,8855419025868775497821),(1075,235304079048766),(1076,105565600006207),(1077,75566829690313690879967366),(1078,11437526296992653131814),(1079,1135039612819472588),(1080,122060220801225),(1081,1139548161054187691),(1082,1843342),(1083,114857140314786375599358012),(1084,136904768675993),(1085,9335178538109382574258),(1086,1013431975909335193),(1087,842269349062525062),(1088,96718788228420168709439520),(1089,3514721),(1090,2892097),(1091,86322065850502),(1092,16174817449),(1093,1085491220154351817),(1094,2089320948200596040081642684276750),(1096,16980517057),(1097,10537361542),(1098,1135013221453168796),(1099,3099395317540793450536),(1100,139103322218696),(1101,1040432131049119914),(1102,3481903),(1103,14698111110),(1104,11843088949288446083094),(1105,12654745688531666354198),(1106,3449175),(1107,1126003273486450845),(1108,106115489980589),(1109,139101174358189),(1111,1117027414004408500),(1113,2892119),(1114,3416445),(1116,136903694753969),(1117,9150593972441799458873),(1118,12550848575),(1119,122057535996043),(1120,14899699859),(1121,139104933011672),(1122,8191219135730791481402),(1123,56826413423925238221193362),(1125,9224371956382669422730),(1126,1008911881861857343),(1127,132504104698031),(1128,18136064257745605194104854),(1129,1139547611231699122),(1130,1139543211977187537),(1131,3416411),(1132,136352327803005),(1133,9298280537558256320614),(1134,1139547611231748312),(1135,1139543210634641553),(1136,1085494517078286505),(1137,132504104698029),(1138,139104395731117),(1139,136904298733721),(1140,1134992872366907451),(1142,8486340029205837258813),(1143,138548934615101),(1144,121508115734677),(1145,116560246309013),(1146,1040455773099180175),(1147,123705394077835),(1148,1085495067505434797),(1150,9150670557827942449320),(1152,132505715417264),(1153,792320313167227027617648738321),(1155,75566792796825545340256426),(1156,121510196510920),(1157,15200693644016407478328),(1158,98967926202513),(1159,1103503968993730773),(1160,1918659564040838266886),(1161,810733705102508168),(1162,977373487780929670),(1163,105561236906039),(1164,136352327213111),(1165,12281339943),(1166,102266461053063),(1167,837765749099577482),(1168,1116998270905163831),(1169,1835103),(1170,619037725761175159315569762355),(1171,8892393616199057277072),(1172,792320315233275877971072516128),(1173,1139548159443116093),(1174,14899568779),(1175,1139548157295632477),(1176,1139548160517701813),(1177,103915594293390),(1178,96218677321870),(1179,76473782579687914745856205),(1180,11585073225236054728730),(1181,96768432914478),(1182,1103514961828012178),(1183,106114953126033),(1185,1085497268072218825),(1186,1134992874514653275),(1187,136905573965977),(1188,1085463729074913426),(1191,9335178535359059861691),(1192,126447528566823),(1193,83568722632727),(1194,14429937811),(1195,1013431426891849928),(1196,122057267462283),(1197,121510599164104),(1198,13624746122),(1199,134704738697416),(1200,123709622509772),(1201,7084401006900703273116),(1202,136904298930380),(1203,113643749955257344492765209),(1204,9335178535360402260177),(1205,136903694622889),(1206,1785951),(1207,62871522186868501603516555),(1208,146093549247474161932293980166),(1209,1013431976446304467),(1210,132506252378321),(1211,122056126636171),(1213,16711950489),(1214,16712106089),(1215,9224466514380846350490),(1216,1581229),(1217,1753183),(1218,123709958095049),(1219,76473782579687914410311897),(1220,138551351058529),(1221,119311374540934),(1222,122060355059911),(1223,1139544861244612796),(1224,1013431976714674321),(1225,37783396492988639521259576),(1226,38689205319407381657403424),(1227,38689094629935189986885658),(1229,3357685765020355543046),(1230,1085497268072161446),(1231,1121520017173307602),(1232,114852675792881974466011165),(1233,138554371711148),(1234,1121528813870252208),(1235,27506272503542194532073478),(1236,123709622419609),(1237,62480206769714182103696266515259326489),(1238,1135039612819579088),(1239,73448995856160252103032966),(1240,8523206506205483950226),(1242,16309272763),(1243,1139544862452711644),(1244,72846488431829688402452620),(1245,106390195037559124554121289),(1247,14698127502),(1248,10335953035),(1249,106390195037559124553965600),(1250,12953395345),(1251,16980123805),(1252,228707009282110),(1253,316950432568012044583183843357),(1256,12953542813),(1258,38689094494809606832078874),(1259,316949223531480426020239458329),(1260,29319919527920163474620441),(1261,106114483200145),(1263,1121520017039089872),(1265,1067476821644869837),(1266,13208413754460270772294),(1267,136904701575337),(1268,1044962122311065769),(1269,1044962122311319752),(1270,1121530463808970968),(1271,1139547611231781084),(1272,76171514204273412018700455),(1274,9224493566766748197045),(1277,1139544312227045589),(1278,1121520017173348556),(1279,13208337187767973240879),(1280,1121528814205984976),(1281,12323397936965328027728),(1282,96718234826095207838384153),(1283,15101264077),(1284,37782400143611082966302749),(1285,75566866831521262576779476),(1286,459421589025406982),(1287,1013431975707648145),(1288,316949223531381346828437291040),(1290,340322745831896290165468718608425895297050),(1291,127000640020519),(1292,981886983818403975),(1293,16308953235),(1294,9298280541963484373200),(1296,9224371956933028634651),(1297,9187573055923462873301),(1299,130870942632534542473691168),(1300,316950433269001833483510202428),(1301,12618009843415447429145),(1302,792729752087707787),(1303,1085473625149415596),(1304,132504104632492),(1305,1085473625753477292),(1306,27506272508045244336586758),(1307,3357699280767241740306),(1309,56995782387944506950645346761475293216),(1312,33853797224871843798024232),(1313,14899355783),(1314,12953493661),(1315,106115556941969),(1316,37783396483989687744757812),(1317,1080970025119318160),(1318,132504104689837),(1319,76473782584188214428926152),(1320,9187564043226314358984),(1321,122060287959123),(1322,16711876725),(1323,14161469587),(1324,999917328870269063),(1327,508960090381549630),(1328,14497276114),(1329,139103053611165),(1331,1666456664415027250),(1332,132503232192657),(1333,96717644530288698296041497),(1334,1085494518957547718),(1335,1085494518957662409),(1336,1666456664482406450),(1337,132504104698001),(1338,132506990485703),(1339,132506990485680),(1340,1085495067505336465),(1341,15503646889),(1342,1504253958830006342),(1343,9335178533710866120880),(1344,1013431976379154636),(1345,124524082079557739037982752),(1346,14899667091),(1347,1085491220154384596),(1348,4612109392530448449568),(1351,139100906021032),(1352,3568463639063061007711387785948629089034633248),(1353,16174817425),(1354,38689205319407381120532512),(1355,70126220951324129169359015),(1356,9335178535360469369037),(1357,15503646855),(1360,132505379938449),(1361,1044962122311344342),(1362,136903761952921),(1363,12953297041),(1364,136905372786904),(1365,136905372664009),(1366,11806479192865622065184),(1367,139104932921525),(1368,9335178535359059812533),(1369,1139547609687875765),(1370,102816619479187),(1371,9298280542512569057473),(1372,9335178530961013186717),(1374,139100905865373),(1375,2535541388330389482724588045860896),(1376,132502963167313),(1377,1163291),(1378,225331384385906642157557702662),(1379,225331384385906641607801888774),(1381,136905506881717),(1382,8892393620597372199057),(1384,1135039612752437449),(1386,9335178535360200933549),(1388,9224493566766748229813),(1389,6494033123002691993736),(1390,9335178535360469106861),(1391,76473745663681218024734920),(1392,16308986039),(1393,25390246441294180282368039),(1394,139104932790485),(1396,1139547611365736648),(1397,136904768684149),(1398,900817241917956230),(1399,14020088512500852293692),(1400,8265136760399987286172),(1401,767558189680284468151704805398),(1402,819750800968704143),(1403,117661771554950),(1404,127006881923177),(1405,9224493566767822184658),(1406,130304208937128),(1407,1126033512942248149),(1408,1117015867454570701),(1409,9150634522432981614804),(1410,1094477525197996179),(1411,58491143595821831534466739560715575328),(1412,7379494858986439647366),(1413,1089990971155439762),(1416,21270102383924464616588045829473239072),(1417,869298644012302493),(1418,12618090910408166268950),(1419,12618090910408166268998),(1420,16980361403),(1421,16980123816),(1422,139104932790453),(1423,9335178538107838890165),(1425,1139547610023706832),(1427,38689094494810157191872538),(1428,8892375600151817486536),(1429,9187582063123053093072),(1430,626473226929692370600772370637),(1431,9298280544163245916340),(1432,9298280542513239851177),(1433,37783396502006285545832488),(1434,104575551798932480008347677),(1435,7895990143215137570841),(1438,851283145454321821),(1439,103916399558813),(1440,122056327962763),(1442,1747432393037717551),(1443,123709890822301),(1444,96718788228419618550841369),(1445,1819489987075645487),(1446,1126002723327918234),(1447,316941969865886788396133883930),(1448,1126033512673779925),(1449,792729752825897095),(1450,1085463729074946190),(1451,981904030141407378),(1452,8486322025257252274310),(1453,9335178535359059763379),(1454,123707608768654),(1455,1099011912359174291),(1458,999917878961627271),(1459,1040428282691272873),(1460,1126003273486385299),(1461,1085497266528559277),(1462,85221950218374),(1463,67707852753721205614714937),(1464,972894628037730440),(1465,9150670557827942441133),(1466,15975159617400802197518),(1467,73148203422956718176460935),(1468,75566829861463123251609746),(1469,130304208887976),(1470,837765749099683982),(1471,73450582456316567458594962),(1472,792320314938127972792055226400),(1473,75566792792319196463841419),(1474,6863013050368560021639),(1475,15503646895),(1476,1135009371148263485),(1477,1085495065357689003),(1478,8043465016613079097377),(1479,1040450824424702118),(1480,122060488687755),(1481,1130521717259067538),(1482,16980533470),(1484,626473226745148367570164220060),(1485,111829918476942290041921591),(1486,1878064824006098994),(1487,38689094494803559316799526),(1488,11437499272096421175334),(1490,11142112670088899641361),(1492,127008760782983),(1493,999920627741270226),(1494,999920627741270163),(1495,96718677547955175890878481),(1496,75566866745944070878543968),(1497,1121528813870399654),(1498,2048095),(1499,1139533315029967005),(1500,63140926257734355373570601071201976372),(1501,1859699),(1502,1121528814205796553),(1503,12322888963682485272590),(1504,13577380161131920097297),(1505,14899699869),(1506,14899601543),(1507,11745247375),(1508,103366643761299),(1509,12215238719),(1510,842272098110234792),(1511,9224218816400871252138),(1512,9224218816400871252141),(1513,133055739748507),(1514,100617260753031),(1515,846779546430759054),(1516,1126002723126616218),(1517,1040455773099180166),(1518,1035945574924869696),(1520,626473226671194738295756398762),(1521,995415378779332754),(1522,3579091724402445123609),(1523,9335169526511208620205),(1524,9224214306203972616334),(1525,1008891537675518010),(1526,12886327359),(1527,9150287705671201398812),(1528,9150566928848098377817),(1529,1085495068646342832),(1530,1914087023149891622),(1531,8264979100320718872634),(1532,14899454099),(1533,12885418039),(1534,12886392895),(1535,810745251451175057),(1536,106390194929471083826642961),(1538,12885418031),(1539,1135026963334570077),(1540,76170628670473785845645468),(1541,98967926169768),(1542,1139547611231781052),(1543,53199082445646305766228104),(1544,92919202783367),(1545,12953542837),(1546,3357699280217485934598),(1547,12953542831),(1548,9335178535360401997996),(1549,16980123835),(1550,97318121709716),(1551,118210050506886),(1552,12550561934),(1553,981890284097585215),(1554,9335151511560124850348),(1555,7121258458552978268304),(1556,1040455770549117063),(1557,869298093920968847),(1558,9298172445126194438300),(1559,123709286916241),(1560,132503232192687),(1561,1121528814205984944),(1562,1121530463741853863),(1563,131945757810735),(1565,8892344075504718643412),(1567,102816619552906),(1568,9335178535359059763357),(1569,9187460452737296728210),(1570,1117024664621359272),(1571,1121523315976298665),(1572,9335151509361906786461),(1574,9150422813659485626426),(1575,869298094256545960),(1576,869293695874433181),(1577,16174817455),(1578,12953444525),(1579,1117015863091470423),(1580,1117015867252736089),(1581,12953444521),(1582,123155503587415),(1583,123159664853081),(1584,69519950035413760782516358),(1585,7464243684577268257338904820482096),(1586,1085491220154228889),(1587,128104850071694),(1588,1826906),(1589,1044958273214808153),(1590,1022416083205062823),(1591,12550520966),(1594,1013431426891849943),(1595,12685074613),(1596,1008925627905581208),(1597,14429667470),(1598,1761422),(1599,14698602643),(1600,1135044011469701289),(1601,76171551124775457265172594),(1603,12953444509),(1605,8523233527801570246794),(1606,1134986279256858705),(1607,702640713217220636),(1609,842259452384067718),(1611,837766299459616934),(1612,10335953031),(1613,7084252339176946802713),(1614,1843354),(1615,100616858042515),(1616,999919525544738950),(1617,11812593803),(1618,15100928145),(1619,8043428987816261165072),(1620,1990875),(1621,12282372265),(1622,106114416181405),(1623,100617059188874),(1624,136904768463029),(1625,1008885488952279121),(1626,14899601553),(1627,136904768413877),(1628,136354877808745),(1629,122060488958091),(1630,846818694760842776950768074774),(1631,846824135148410040490903928854),(1632,134702188298408),(1633,1523775),(1634,9335178533709792370861),(1635,626473226892803397595906343085),(1636,9335119977016817238189),(1637,842273747646120104),(1638,132502896590993),(1639,7121285486199533084817),(1640,102816619528360),(1641,34155253799430815851380785),(1642,1139544861982556347),(1643,999920627741245644),(1644,1121524415823511724),(1645,100615113007242),(1646,127005875388591),(1647,16779010263),(1648,1089998117779464367),(1649,93695994050526330485137430),(1650,1139544860909068476),(1652,75264524642109965081100456),(1653,139104933011688),(1654,96768767647783),(1655,102262299353139),(1656,702645114417979425),(1657,36573585135079581041541152),(1658,16980123829),(1659,9150620988537844391975),(1660,93694038682141518159069203),(1662,9298280541963484004524),(1663,1062225701984066208323351543830),(1664,16711065689),(1665,12323460920835161325582),(1666,91282385702867629347561486),(1667,11807051219837286547504),(1668,106115489964177),(1669,15100756110),(1670,11745312903),(1672,1837537373954220104),(1673,74962256293718159898493070),(1674,1842038771873669164),(1676,122057535996049),(1677,122055589765258),(1678,999885438738112646),(1679,136905574195431),(1680,136905574064281),(1681,76171514199765414411894955),(1682,8302034751047857315985),(1683,13577380161131920236561),(1684,10537296014),(1685,75566829861467523177136274),(1686,1013431976446296209),(1687,132504641470601),(1688,851280947034923152),(1689,136904835883177),(1690,104575662488404121520398365),(1691,1121528813467713756),(1692,8117544790661948219532),(1693,1013431976714248337),(1694,1139547611231649980),(1695,76473561115165242275889329),(1696,15975398314778928013338),(1697,316941969976580762539573641245),(1698,93696215411453015573782569),(1699,72846082666533005322363025),(1700,2176963526717933445159),(1701,113643491624268673533354039),(1704,9187564039927510958281),(1705,459421591307386920),(1706,118759403790489),(1707,503638508511097501598698292581171825311783),(1708,1085491220154384529),(1709,1085489020795486384),(1710,1139534415682797768),(1714,37783101250491923128770592),(1715,1085494517279621265),(1716,810744151335379086),(1717,1139534415615631505),(1720,623987673340987277690309951520),(1722,136345952133207),(1723,9298276025712023183453),(1724,9150404794861318774800),(1725,1121531013698519208),(1726,102816619585650),(1727,626472621507308656729961898138),(1730,96768164479022),(1732,9298163401636814004317),(1733,1121528813870096557),(1734,1121528812594897041),(1736,9664471121),(1737,1049431081818857606),(1738,136343804387383),(1739,7084234324780115484736),(1740,9187577550176570228888),(1741,6715299469142836846608),(1742,1121528812326428817),(1743,842269349196734606),(1744,83567246254135),(1745,981863890114265169),(1746,34155622684767196247613472),(1747,139104933027954),(1748,626473226929701381098629152980),(1750,76473782548146221928120477),(1756,53174150319632040882461218977415028768),(1760,1008911881324986431),(1761,1103480875222524053),(1762,9298140877039728304144),(1766,15033442369),(1767,85766269542459),(1768,1139547609419317416),(1770,79169199677487),(1771,6604510890821396422682),(1773,11142657613340460048398),(1775,75564763618939293482066074),(1781,707149264137044102),(1787,136905372663977),(1789,99516339658888),(1791,9335043392731394293913),(1795,1121528812796190873),(1797,299615645129746793721500131360),(1800,38689869402176441069002778),(1803,122607761047606),(1805,702640713217089569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121e3318659106d 0x12765228b130685 0x132e2028b5716e1 0x1804217842701d5) (w 0x11d412d84cb0ba2 0xd1c24e82290322 0x11d62868651148a 0x394017841d0911)) (q (w 0x9ec13c85d101c2 0x19441a1831d04e6 0xca46c883470446 0xfbc048800d08ea) (w 0x143c04d831b090e 0x18742248758805f 0x55411481931b22 0x27441a1873505f6))) (q (q (w 0xd1c2868c13090e 0x146c22480e88123 0x55411481911b22 0xd1c60989d10e6a) (w 0x1434243867f0e1a 0xfbe6ba88008653 0xb5c07d87350a36 0xbec11181c71b22)) (q (w 0x24433f870d0652 0x1944287850d068e 0xc6c017800d090e 0x2c6a017c8190136) (w 0x3401783471956 0x26e1a3800c8123 0x8945498d3102a9 0x34017809b0456)))) (q (q (q (w 0xc7204dc00d0686 0xd1c0e78aa718ee 0x244006802f0686 0xd1c6558a4a8123) (w 0xbc04d80910637 0x333c1494091801a 0x24404d831b068e 0xfca017c00d005e)) (q (w 0xd1c1498295039e 0xbc5e580918686 0x17c460c400d801a 0x3422017c65102a6) (w 0x3664323409b85f6 0x1e0423287668637 0xc7628e851f0796 0x323a194c06f0ef5))) (q (q (w 0x34221f9c3cb194e 0x119441d44758622 0x34243ba449d8f3a 0x31642858bf08997) (w 0x12fc64644e98a22 0xa4a2afc5210a3a 0x12fc24e45699982 0x1154403449d863a)) (q (w 0x12742af456d8f3a 0xe162488384893b 0x1e722afc2db0685 0x37140a28791097e) (w 0x1e6409d87b08b13 0x122a2e2ca5f0b17 0x33ac4618b510afa 0xf2442c457d8c42))))) (q (q (q (q (w 0x37145f88c008b9f 0x242a18ec31d093a 0x17de2ad849d8cfe 0x17f22ffcbf70fb9) (w 0x1d6a304c8af121e 0x19b60a7822b0ae6 0xa52119c1d30465 0x2dc070467b93e2)) (q (w 0x1e6422a88028d07 0x1e2c22a87da8d1b 0x1e1422a87a68d2b 0x6ae49681aa8d3f) (w 0x2e42364c24d0525 0x2a6c00446d380ea 0x2fe45218d1c8de3 0x17162e289948e03))) (q (q (w 0x20a393ca8519b5 0x12c087472d8096 0xff61fe8a588e63 0x2323acc30f11c5) (w 0x9f46e1408d802a 0x3627b800c84fb 0xafa3b5c1dd0ed5 0xc9c16042bf864e)) (q (w 0xb0e19382c28583 0x1c5a15ec3270579 0x142443e4717864e 0x1dfe3148ad88efb) (w 0x2efa3d9c62719bd 0x14246ac45038a06 0x20ce3328d269023 0x362241cc4f91a69)))) (q (q (q (w 0x1434369485b8c5e 0x218e0a98c268da7 0x270a43ec1511661 0x54c6bf488f89fa) (w 0x22c61928902915b 0x26ea105c3230415 0xc9c55f48b78cbe 0x238e0a98cc69193)) (q (w 0x1cda2fdc6250bf5 0xcac70547378656 0x23ee19389d491d7 0x3412427c65f109d) (w 0x13fc68148ff864e 0x240e1918a1089ff 0x2c9a482c6591451 0x13e437c490b864e))) (q (q (w 0x243e0a78c608df3 0x29227dc4fb160d 0x195463140a58a02 0x24b61938ce28a03) (w 0x223a259c6270965 0xcac6a2488f8cbe 0x13f627e88b69283 0x241245bc6611205)) (q (w 0xcac44644f989f2 0x9e1a68026911b 0x240e5268a330685 0x4ba482c10b025d) (w 0x2d3a4a5ca430d5e 0x1304406494d81e2 0x3c43d749798f5e 0x4cc02587269333)))))) (q (q (q (q (q (w 0x116c3cb4727825e 0x26ee62687da9367 0x1eda045c08b068d 0x130c3d149bd81e2) (w 0x3b464e49c38fba 0x138469c852c939b 0x208439a8752939f 0x101a4e9c81f103a)) (q (w 0x2a1a203c52f0742 0x277629689d588fa 0x10ec58a83571015 0x21d43968c9c93c3) (w 0x14b44578d3e8e5b 0x27de1e6850293e7 0x14ba4d9c9b31001 0x85c3e049f989aa))) (q (q (w 0x1f6c22987de842f 0x284669780328fb7 0x2062509ccf11031 0x8741a34a1f88a6) (w 0x22a2514ccf1144b 0x63c64b48a9861e 0x28ce5f787aa831f 0x206a51ccd470a61)) (q (w 0x28f641a880308a6 0x55251fc7db0fd1 0x22ac67a8a5b98b6 0x2996260881294bb) (w 0x139c18989f30689 0xd142d6864893e7 0x16b627383130a5e 0x1e2a545c1450ee1)))) (q (q (q (w 0x4ba546c7d9028e 0x15c04b4a9b820e 0x2a7e26086f8953b 0x2002545ca8b0f19) (w 0x12c0994abb8886 0x9b613687ee957f 0x2456072891501c1 0x334a4bfc62912fd)) (q (w 0x214c1e8840d04c6 0x20e419c89950726 0x13040cb80f11a86 0x1c1433f86cd05c2) (w 0x110a131c32710ce 0x1d3c4584ac98892 0xfe40044acf864a 0x2b4e158896687f3))) (q (q (w 0x2a4633f86cd1521 0x39a56bc27716b5 0x175256cc37506f2 0x1d9a573c0ad015e) (w 0x1dc2583c149028e 0x2c3670d87a5027e 0x24da587c4ad0ca5 0x145bb49378c46)) (q (w 0x2c6e1be83e69627 0x2c8627b852f1245 0x18fe1d5863f10dd 0x261a437c0af16d9) (w 0x261e2388961074e 0x1e5a360c6c11271 0x4f43b34b25854e 0x25b463a8922964f))))) (q (q (q (q (w 0x8fc4364b219642 0x2c8429589229663 0x25b449184d109ee 0x50c3b44b219306) (w 0x25540044b398272 0x2c9e59387849677 0x25404c81d100d1 0x14c4237898280d3)) (q (w 0x2c86590892309ee 0x2a8a5a1c0cb1001 0x62c6404b4f8ade 0x2d6e674856f0a9e) (w 0x2d8649184f70a59 0x129c21fc373087d 0x248c27b852909a2 0x296443a44a79642))) (q (q (w 0x13dc25881090012 0x3272258c92318fe 0x11a41d084b1095a 0x248c5da84a716c2) (w 0xe864c1896d1642 0x2ce059823d04e1 0x14c2138c19d12e1 0x2eb408744698ca2)) (q (w 0x21c41a844a79812 0x129e1d284a709c2 0x129a256cb39164d 0x18a43108651157e) (w 0x7f41a3446988d2 0x12c649087c6894f 0xe3227bc9bd1029 0x2664406438d8746)))) (q (q (q (w 0x248e592882e8747 0x11a62348651025d 0x20d24b6c8ff0fc5 0x1c9a4b8c6550cae) (w 0x2ab43fa49838ca2 0x4bc5b288929333 0x188427886510266 0x107c221446988d2)) (q (w 0x1dd40a487ee937b 0x2c860a4877a955b 0x12ba592c8190fea 0x3e409744af864e) (w 0xac43a784ae964f 0x1fd4417879711b2 0x188423884731062 0x20641d0832708d2))) (q (q (w 0x1e5c09c87ae8e9f 0x11cc2378b470fea 0x1d3e3a7881908d2 0x23663c881390f51) (w 0x1f4432a82a70939 0x1c9c418882f0f2e 0x11c423989ad0ab2 0x112431086510a52)) (q (w 0x2ce61d0832708d2 0xe946ad822b1959 0x13c45b0c4ed0eb2 0x11a421286211672) (w 0x177c5dc474f8e9e 0x127442a8751047a 0x1f44153867f10a6 0x25c44c182e901e2))))))) (q (q (q (q (q (q (w 0x20ac41787970f5e 0xe841938831101a 0x11c4239846f168e 0x1d3c40c84490972) (w 0x26623a7c4690c42 0x12e428e87190dae 0x25c61d089890892 0x240a48a430ef5)) (q (w 0x4bc07c80f70fea 0x26265c687ee9307 0x1fd44ccc1470f2d 0x19444c189709673) (w 0x7f4418851109e2 0x144427683a51ab6 0x18843a78469084a 0x2d8e3a085e292e3))) (q (q (w 0x1f043bd807d012d 0x2324102820f03fa 0x112440687f51056 0x25c441886511306) (w 0x13b41d683a509e2 0x1d3c23484250a22 0x10945b044ed8c42 0x2326310851109e2)) (q (w 0xd1a4b8c9c502a9 0x2a9c6c84983927e 0x146c193885696c3 0x121c1d0844916c2) (w 0x144427884b91192 0x13b423486210e9e 0x2852234c6290fc6 0x121e1d083271bae)))) (q (q (q (w 0x194a276c3a11511 0x2062234c4690a1e 0x17b44f6474f9642 0x1e4c0a1877690af) (w 0x1aa40f548c9960e 0x1c72354c3a102ba 0x3c4243471d874a 0x7240d5448785d2)) (q (w 0x1c3e287870e8357 0x20aa4b5c96b068d 0xf244074a158cae 0x2c1e1ef85309513) (w 0x1fd45b0c661105d 0x2dc659c881896db 0x359a5bbc22103f1 0xd2c5784b8d8442))) (q (q (w 0x2e4609e877495e3 0x2e5e3f781410f51 0x1fc25d1c205066d 0x20aa545c8c91516) (w 0x22625d3c82f0cba 0x5043d84bad88de 0xe844ca8a5f0fee 0x2ee62878b94976b)) (q (w 0x2e02421c3a11085 0x196c4184b81864a 0x5743b64bbf8fea 0x9445e64bdf8ef2) (w 0x21ae080886a979b 0xb525f7c50f1969 0x2d4a5e6c2d7179a 0x143c0974b5382e6))))) (q (q (q (q (w 0x300e239853097e3 0x4060808c9310d5 0xaae1d082ab0775 0x1f4a435c41f1755) (w 0x17525d5c82502ba 0x5043fa4c278476 0xe844cb4c398f5e 0x110c4358360932f)) (q (w 0xe843a54c3d88d2 0x10de1d084368e97 0x1472290c3a10a41 0xe84250451d8742) (w 0x127e1d0849e8943 0x147a24dc3a10935 0xe8428d451f8742 0x10ee1d0843a8a37))) (q (q (w 0x10e221ec3a10879 0xe8425144398742 0xee61d083b88947 0xeda1ddc3a10775) (w 0xe841de43b78742 0x28261d08a08877b 0x13ca4cac3a11329 0xe844c944f38742)) (q (w 0x1b661d086d89327 0x19fa4ebc3a113ad 0xe8442a467f8742 0x1a5e1d0869690ab) (w 0x27223afc3a10ebd 0xe8443349c98742 0x193e1d0864e90cf 0x1d5201fc3a1007d)))) (q (q (q (w 0xe8447d47558742 0x28e1d080a291f7 0x280a53ec3a114f9 0xe843734a038742) (w 0x21661d088588dcf 0x163a59ac3a11669 0xe84427458f8742 0x27661d089d8909f)) (q (w 0x2a525f2c3a117c9 0xe844284a958742 0x1d761d0875c90a3 0x214a3a9c3a10ea5) (w 0xe8445b48538742 0x312e1d08cf2916f 0x350a630c3a11ac9 0xe845cf4c638742))) (q (q (w 0x1cde1d08736973f 0x3002446c3a11119 0xe841c94c018742 0x242e1d0890a8727) (w 0x23aa0cbc3a1032d 0xe846d248eb8742 0x31ce1d08e1098e3 0x274a2fbc3a10bed)) (q (w 0xe844f049d38742 0xc761d0831c93c3 0x272a24ec3a10939 0xe842e249cb8742) (w 0x2b3e1d08ace8b8b 0x173a358c3a10d61 0xe8458845cf8742 0x98e1d082629623)))))) (q (q (q (q (q (w 0x2cba1d0c3a11521 0x30cc68f856f0b26 0x2cb659689649523 0x24ea597c4d11879) (w 0x10ea49dc06b00de 0x347c29d4c758df6 0x1934451843898ff 0x282c2828a869147)) (q (w 0x2a1a63fc47118fe 0x1fd263fcc7f0ca2 0x2592517c75b145e 0x196c517897511f2) (w 0x17b42408adf1062 0x165247ccc7f0c2a 0x35ec5054a2f844a 0x215e42b815495bf))) (q (q (w 0x20b40db88f90a65 0x14ec56f41b78a12 0x22644b28aaa8a67 0x141444548f989c6) (w 0x2b7c1c284f495bf 0x15e430b85ed1bee 0x20b40db88f9177e 0x1d6431e861a870b)) (q (w 0x5540db88f9177e 0x185e4168acb1bee 0x20b430b8a2315fd 0x89438e8351036e) (w 0x2b2c1c28df702aa 0x20b40db88f9177e 0xe161c281b709a2 0xeac1158a010a65)))) (q (q (q (w 0x2efc51783511ab6 0x11c423d882d11f2 0x6dc1c285290902 0x2d5c002872c8457) (w 0xd0c44a82730ba6 0xd1c117821f168e 0x28744d6853b0c2a 0x23e45df822b0c52)) (q (w 0x14a42408471105a 0x12044ab81b7070a 0x5ea0dbc1b7070a 0x1ac281422b8036) (w 0x11ee27f8800870b 0x11ec40585030ff9 0x1ff44ff87ca8903 0x285441845299016))) (q (q (w 0x169c0e2838a8a67 0x22c525438b8b52 0x22e23c8c7d01d2 0x1b8a2e9c62517c1) (w 0x1482231c45f08c6 0xf5c1404615910a 0x25d42c98a008c2f 0x27b46fb85f302aa)) (q (w 0x185e557861712ca 0x18f61e084bd0a3d 0x269238ec59316d5 0x22c20e9ca0103a6) (w 0x1ab46ed46158c2a 0xa6416e83368e5b 0x66c0ce8671029a 0x7a40f3815902b6))))) (q (q (q (q (w 0xc8e19186d70d5a 0x146a338c90101c5 0x114c4abc8671106 0x1fc5aa49ad8cbe) (w 0x14b447880e29403 0x285645a89c891e3 0x48250ec0071459 0x31c202bc05701f2)) (q (w 0xbcc5c04121864a 0x28b66cb87f09447 0x552517cb150fdd 0x2abe0d48be9126a) (w 0x265a4b3c5d912cd 0x92421e4adf87da 0x92633b88a5051a 0x19441f483ed1761))) (q (q (w 0x2ec66e687f495ff 0xd4c1ab8555102d 0x2fa62bd861897c3 0x37dc29185271659) (w 0xfb42514b2d8ca2 0x31fe332882a98e3 0x1b045cd4c858fea 0x16bc293861c8d83)) (q (w 0x259458e45278af6 0x19045f48c8982aa 0x1fd45b081d70b22 0x24c40aa46419762) (w 0x148c6e849318ca2 0xf7452745239262 0x148c38e852507ae 0x1fd45b086510a4e)))) (q (q (q (w 0x22621eec6411762 0x19443248525177a 0x164c5968c888a47 0x2d841ee85230b22) (w 0x199441587f51762 0x2d521eecbbf0fea 0x192a291c2151716 0x1732292c5930392)) (q (w 0x25945b645278c42 0x19065d883d71762 0x24c63c680cb0f8d 0x293e0e281bd0581) (w 0x2c8a258c39b0961 0x2db43208bbf07ba 0x90c45146419762 0x2cb63108da89147))) (q (q (w 0x19063fa864118fd 0x35725b0c4e70a59 0x222c6ae4b6d960e 0x2e2e61887c09117) (w 0x19a21b0c3610805 0x222c5d8403b8076 0x2efc1ee8641190a 0x100e2c98ab887bb)) (q (w 0x3124320c5f31b19 0x19fc5414ab98b26 0x2ec61f6849e9507 0x10f226cc4d919c9) (w 0x1c6c3d54bbf87da 0x2fa61ee87f10fbe 0x2db25e8c21517a1 0xdcc2a64b6d8a12)))))))) (q (q (q (q (q (q (q (w 0x19e43274c7f93d6 0x2a0c33c860a990b 0x130c243460b8c9e 0x23d4633854e890f) (w 0x1bec21e45838b06 0x2f663288bd89913 0x17425cecb9d1391 0x3246328827b04e6)) (q (w 0x262513ca270d2d 0x2772649c07b0052 0x147264acc65168e 0x18943244ca7897e) (w 0x331e2b985b49957 0x68c17d8211179d 0x7600e835e85f7 0x2f425e7c00d0915))) (q (q (w 0x12ac2024bd19b16 0xb542ea8765015e 0x12ae3148251082e 0x7d60fb822b03e9) (w 0x32115caa51185 0xf5428f47658a12 0x2c1e2418b06999f 0x1482669cd3b1132)) (q (w 0x17d460c4cdb8792 0x15c45f94c1982a6 0x29025f9c89909be 0xdcc00e4a41830e) (w 0x5a466381f90aa2 0x1bbc433401d8ae6 0x7f42ac88488aa3 0x17422b9c5b30b5e)))) (q (q (q (w 0x5441288bcd0952 0xb4a254cb5f0c52 0x18ea3a3c2d50e8e 0x10740284849942a) (w 0x2856268852c80a3 0x1b8a1d9c3b303d1 0x26aa66fc44b08a2 0x2c524d5c6cd0e92)) (q (w 0x22ce22a85211166 0x338e32c84cd1529 0x4f417083dd1085 0x31d44334ce5865a) (w 0xb8c4244c7586ae 0x339e2ec875c9093 0x57e29c815f0a91 0x2cba679c98107b9))) (q (q (w 0x277e28389df08e2 0x20c467dc4c30f5d 0x1fa415187d89a07 0x53c2c988fc9a0b) (w 0x23ee12188fa91fb 0x1e2c3f380cb1165 0x15fa3f3c7dd0fbe 0x10642f14d0f8702)) (q (w 0x1d4417188490c6e 0x1d3446545e38cfe 0x14ba086c007021a 0xe0c4ad463789ce) (w 0x229a465c0e101ca 0x1bd451548a78612 0x345e41f8d5a92b7 0x27f268ec4550ecd))))) (q (q (q (q (w 0x20324fecb47141e 0xd5c5df4d2787da 0x28be51787ec977f 0x1e1c6e08c05166d) (w 0xf746028866966f 0x34c6346881a9a5f 0x1022693cd270b85 0x34d6585861b0842)) (q (w 0x206a3ddc7bb0fe1 0x1da269ccd911966 0x2b7c3ff4d4385e6 0x11a240ec81d1012) (w 0x197c3a547b38f66 0x17342528a0a8e97 0x3142252c6510ec2 0xf2441b4761948a))) (q (q (w 0x35161e48d3098a3 0x2f8252dcc5514b5 0xeea5f0c55902ae 0x25d42454c55879a) (w 0x2aa44d284271202 0x32c21d4d479a3e 0x330a6a7c4551a9b 0x9ec30d4d59917a)) (q (w 0x321664285a89ab7 0x174a57fc23b15fd 0x5cc1bb45d382a6 0xd342f984d886ef) (w 0x3576229851c89b3 0x16d26afc2210b69 0x1414329457b8af6 0x109c4c384069ac3)))) (q (q (q (w 0x22203c52d13f2 0x109e0828a430da6 0x253a4c3c229067d 0x17a4293494f8c4a) (w 0x229e31288a68a4f 0x1c9a252c7b30949 0x136c49b47b38a1e 0x12be32d84ae926f)) (q (w 0x28025c0c6651701 0x14144fc4a01834a 0x217e195885e93f3 0x329a667c663199d) (w 0x198c66d4ca78cb2 0x406314810099b7 0x288a5e6c6291799 0x19544b346658cca))) (q (q (w 0x1c6e193871a92cf 0x65a511c6591801 0x19643584197864e 0x2ce17280b28d63) (w 0x2a02172c32719c9 0xc9c4244a818a0e 0x436315810c9093 0x2aba4e5c6591395)) (q (w 0xc946dc4aaf820e 0x7610d801c9803 0x2ed2588c6671621 0xc943964bb587ba) (w 0x15ce3308572864b 0xe82131c14104c5 0xf7419d43a18cc2 0x15dc4f4433b865a)))))) (q (q (q (q (q (w 0x1cb62848b608cc3 0x17da31bc5090c6d 0xcac35445f78cba 0x2ce14d80b28657) (w 0x339a14dc1531521 0x196c424465d8caa 0x173e33185ce8cb7 0x2cba354c07f155d)) (q (w 0x199c13148498a0e 0x27a607e812e84c7 0x28ec21c4a918a1a 0x1d2e229874a9477) (w 0x3032557c82f1032 0x2a3c1a886470756 0xeae2f485770aea 0x1eaa597ca8f0c8d))) (q (q (w 0xf8c3c14ce581e2 0x2a1c1eb805099cf 0x1464fc85050c46 0x7560ea81d71371) (w 0x20343f184870f5d 0x173c3d843d78ca2 0x189c6b049b98f56 0x1ddc41e8ba49ac3)) (q (w 0x343e6878618974b 0x21642b68ce30d3d 0x35962a889f69ac7 0x33f22a8c5510901) (w 0x1cec6934cfd9b16 0x2a3654687de9a4f 0x2152129c2530245 0xc240804d6d854e)))) (q (q (q (w 0xc1c6648caa8203 0x2b5656a86429957 0x23a63f188e90fe9 0x1f12358c6b11061) (w 0xa8c41a4cc99a0a 0x20d2682c7d30fee 0x32ac0aa4d6f8b9e 0x34f40eb89ee9957)) (q (w 0x35ce15184ae9a7b 0x53c29d8c6d06dd 0x5c00a81f886df 0x31062f88c409af7) (w 0x35fe3ce89ab106d 0x3a26c0c357086d 0x20fc59440318062 0x32c3ca4b29884a))) (q (q (w 0x1e566c084390f9e 0x1eac3f8813d0eed 0xf243fb4b0d961a 0x361e00a81329b07) (w 0x822bdc21b0af5 0xe5437340218102 0x1f0c42146e7876e 0x14841e28d109b13)) (q (w 0x1040cf4d8f8a3a 0x4620cfc2bf057a 0x334488411986d2 0x27f2488c2a5019e) (w 0x2b6a1efc4e507be 0x257a03dc07b0052 0x257e2738b61130a 0x283c54089611a49))))) (q (q (q (q (w 0x18fe31f85ae93fb 0x2b6e2b78b291551 0x1b0e59a86c31271 0x21223aac3ed0ea9) (w 0x35c21e484988e2 0x22625b0c3ed162e 0xc627189a90062 0x223603782071119)) (q (w 0x1fd43e88929105d 0x349628485309253 0x14b2606cc0d1059 0xc0c0174d918a12) (w 0x250e2c989429b2f 0x160a4d5c45b1355 0x24ac5cd4da582d2 0x36a639d86bf1272))) (q (q (w 0x36ae3c882a10fdd 0x1fbc4098ad30f21 0x1eb2569c3dd0ffa 0x36be3d887b510a2) (w 0x169a6d8c3cd0ef5 0x189434c4db3840a 0x311442e85309b6b 0xfa4613885290bb)) (q (w 0x1c140788b3505c2 0x207a613c32710ce 0x1bdc59a4c459ade 0x207a37bc3ed162a) (w 0x5043cd878119a6 0x242a6b7c139027a 0x1e026dbc0f105c2 0x10026dcc81f0292)))) (q (q (q (w 0x2162200c0050a1e 0x33421f9c99507e6 0x7943394cd182ca 0x79614c829f168a) (w 0x36ee0ce80710655 0x10e267cc0cd19f1 0x2bce37a86b315e6 0x36f661983a71349)) (q (w 0x143c1fb846d0885 0x11b632c875c87ef 0x1e323aec9d91935 0x36fe3c287930282) (w 0x1d763ae814704d9 0x1fc46e0c1390f55 0x21623aecdbf0eba 0x7d40064dbf88a6))) (q (q (w 0x371e5a3852e9b87 0x1f6446286af12ed 0xff628583fc918b 0x33a2285cb0709a1) (w 0x25de5d98c330316 0x242a4dfc9bf1619 0x36625d9c8531a92 0x17a411588c312ca)) (q (w 0x17a60ca8d928457 0x26b26a4c5d91735 0x51442c4d93897e 0x2443fa4dc98796) (w 0x38e20e80e29b97 0x27226e6c1fd1505 0x216467f4d279a4e 0x1bec21c4cff90ce))))))) (q (q (q (q (q (q (w 0x1dc427987f69ba3 0x108c07144f38fe2 0x191c56a831881c7 0xade15b83dc8633) (w 0x2852601c5071805 0x334a50ac505160e 0x168432d4cd38a12 0x1f0232dc4ed152a)) (q (w 0x8145414dd380fe 0x8e60a882389baf 0xcb4602860b1895 0xb5c5c4460b840a) (w 0x5cc6894b8985b6 0xfb44514d139752 0x376644284ae9147 0x376e3bd820f0fe9))) (q (q (w 0x2fb26eec4710a61 0xc6374de1970e 0x25f42a34de380fe 0x2ff46f18c3e92fb) (w 0x4b26f1cbed1986 0x2fe250cc0811432 0x8c0364de58a1e 0x378c0488d588047)) (q (w 0x18bc32c8d6280db 0x12fc54a4d6380da 0x1d142f146598cb2 0x166a2f1c3270412) (w 0x30bc4af89cf00be 0x139c284852f141e 0x1d166f280088b37 0x25924afca431682)))) (q (q (q (w 0x2eca4e7c52d1322 0x1a5c35681e90abe 0x13444ee4a0f894e 0x13426f1c50518ca) (w 0x141469b84d31aa2 0x12ec1e286e289a7 0x18f4231899510b2 0x2a0a231c8671106)) (q (w 0x1852156c201055a 0x18560a382b108ca 0x219c06d86870111 0x80c0a38dc9159e) (w 0x14ba044c06f0796 0x2a7400440db8642 0x18f620583508643 0x2a761ab84530875))) (q (q (w 0x338c513868f0231 0x1a3e26688671396 0xa2a671c0f9117d 0x116c6a64d51854e) (w 0x63e0a7818e9a9b 0x2c7a24ac495076d 0x15bc63f4b1f8ca2 0x15bc6914de783a6)) (q (w 0x117413788969a47 0x127430781bf06d2 0x1b343af88450672 0xefc4d24de98cfe) (w 0xac422d83a09bdb 0x37c607887a49bdf 0x1d4a6f9c45519b5 0x63c2da4df585d2))))) (q (q (q (q (w 0x21de17188769bf3 0x2e7258dc3a51635 0x90c3a98c73092e 0x33b415e44978bb2) (w 0x90c35d867d1742 0x112430e8c5699db 0x146460a83b698af 0xd5c63a843d08a2)) (q (w 0x37f643386fb0dde 0x127e28a8435093d 0x266c03983590775 0x146422585150936) (w 0x12f4337435988a2 0x27c24f4e018976 0xd5c6c08359087a 0x140c0398dfc9c07))) (q (q (w 0x1c147018519086a 0x37f643386ef0df6 0x305224ac4950a35 0x1a6c05283bd02be) (w 0xf141e085170cde 0x1c144418725092a 0xfb46028d2f0c9e 0x242a052c35707d6)) (q (w 0x67407a83230666 0xf0428d415f80e2 0xec428d466f897a 0xd543348e010936) (w 0xd6421c84370026 0x1c3437786fb0e0a 0x1a5c33f886702be 0x3cc4cb40138cce)))) (q (q (q (w 0xaf2009c6670026 0x3ce1218ba103be 0x90c47d8a211739 0xd6615387d082bf) (w 0x1f343bb888d1035 0x10de69c87bf102e 0x199e3cc80cb0fa5 0x32fa32fc65f0a41)) (q (w 0xada392c7930196 0x224455b42b78cc6 0x12141ee81b70b72 0x12146c882b71032) (w 0x2062331c2b71032 0x288615b87bf8a12 0x1396270897509c9 0xba44248b4311a1))) (q (q (w 0x13943d78c2d01e2 0x208c0ae8a211a6e 0x198c4068b5b0f2e 0x16e412184d30a7a) (w 0x77444881b701be 0x20641ee80910fa2 0x161a0dbc82b056e 0x198e284888b175a)) (q (w 0x198c40080cb1145 0x2064284888b0892 0x2443e882a7056e 0x135402848a387ba) (w 0x1424451880d1116 0x222a451c2b71032 0x14626a850900a2 0x228c468cb951059)))))) (q (q (q (q (q (w 0x228e15b88190a12 0x3194445889913a9 0x1424451879713ab 0x6dc41786551062) (w 0x20ac15b88190fc6 0x6de1ee882b1206 0x279c2a984711319 0x2e8406a828c8aa7)) (q (w 0x19dc12183dd0c9a 0x57435386ab0d0e 0x20b42a9882311fe 0x64c3bd8ceb00de) (w 0xc340aa82290316 0x129c1a38cf30686 0x2c8c1df80910fa2 0x20c4284859f174e))) (q (q (w 0xf7415b88190cae 0xf7460d87e30f2e 0x3560db86571062 0x334c29680311495) (w 0x20c428480d5090a 0x6dc2cf8657174e 0x7741ee82b71032 0x356314882c8063)) (q (w 0xca0dbc9b51059 0x11040738ad90032 0x2d6c0e0853c81cf 0x20b215bc0910ade) (w 0x2a5c2a744418baa 0x154e2848b94894f 0x14245918d6b139d 0x3c417486c28bab)))) (q (q (q (w 0x193643d882c8c53 0xf7232ac46913dd 0x1c543e046578686 0x195c18683110062) (w 0xd1c1ee465787ba 0x87c29986570d0f 0x1a1c1ee80310f82 0xf761e6888c8063)) (q (w 0x20b2299cb051059 0x11a469d44018802 0x195e2838473142a 0x2792343c1d310ad) (w 0x343cb46a786ae 0x19142cb822a8d57 0x19440aa8a8f165e 0x15ec3e045978a1e))) (q (q (w 0xbee32882fa8af7 0x1712361c5110d55 0x1edc42d809b1462 0x95445e825119e2) (w 0x144400689d10062 0x4ec287880108aa 0x14440068b710d86 0xd1c17d871484ab)) (q (w 0x24d45ff8b0c8d87 0x4b416580fb03ee 0x9643618bc70a22 0x1542128c25104aa) (w 0x34e40ca898b0aaa 0x2dc64080e101ca 0x1ac03e81f3117a 0x2f6416c815503de))))) (q (q (q (q (w 0x40c5828c2115c2 0xc4654850f000a 0x302c07d8c1083df 0x5cc0fc81fb025a) (w 0x34ac5e3853b0012 0x143c65486a903de 0x7be32882510a22 0x2d7c03e83011619)) (q (w 0x143c6548b571842 0x7bc2f6877f1596 0x28a20f7cc170a22 0x7bc59c865105fa) (w 0x345b841ef84a2 0x25c2165c51104ab 0x33c404d874705f2 0x1444006865105fa))) (q (q (w 0x7be12881ef0596 0x11242c48d3912ad 0x1444444896b138a 0x317c28d42518062) (w 0x162469c867f0e1a 0x9440aa89db0eb2 0x2445e5850f148a 0xc4288800d1952)) (q (w 0x20c401883d684a3 0x2dc41288ca903de 0x7da128c511001a 0x5940aa8213135e) (w 0x218403e86c90526 0x221c09642cb84a2 0xb2c5868a1b178e 0x944288809110c2)))) (q (q (q (w 0x112439a851a8597 0x34e43868acb148a 0x84410f867f02aa 0x2c843fa834718b6) (w 0x7bc2888ca91986 0xb0210fc03104a2 0x19f414583311586 0x55c3af86970cee)) (q (w 0x6643fa87e30062 0x289443481f903ee 0x87c03e82cb03de 0x112456542d984a2) (w 0xe40aa882b14be 0x21a411082190426 0x7bc128821f144a 0x1f4217ccca90596))) (q (q (w 0xb6616582f905b2 0x2e5c39a849f0a35 0x25c6bd83bf1126 0x28740d881cb0126) (w 0x1c1416c812d01da 0x7dc33f88670e1a 0x21a4654807d05f2 0x944165821f144a)) (q (w 0x143c400851103de 0x14f452841cb8062 0x9460188ba2843f 0x219a165c1c90685) (w 0xc464242d98062 0xbf665c882a85f3 0x67a1ebca370771 0x6160c282430532))))))))) (q (q (q (q (q (q (q (q (w 0x21d20cfc06f17bd 0x24bc4ca449f80d6 0x14f601884651ada 0x20b212fc5b904bd) (w 0x93441645518c4e 0x17b62f6882c849b 0x20b22f8c5f11059 0x174441645cd8b9a)) (q (w 0x17f62dc85fc8ba3 0x20b22e4c5c91059 0xc419e45c78b8e 0xcde0188336867b) (w 0x102212ec5b904b9 0xc429044098b72 0x1476018851c8a43 0x20b2310c6211059))) (q (q (w 0xc430845ef8bde 0x184e01886128c23 0x183a306c0310c19 0xfec416460f8062) (w 0x169e01885a687f7 0x18ea313c0310c69 0xc428f46358062 0x146e018851a8a3f)) (q (w 0x18b231cc0310c71 0x17ac416462d8b72 0x96612c882c8bd7 0xce212bc2571059) (w 0xc42d443398062 0x18ee01888808b53 0x176a361c5b9115d 0xc44ca45db8062)))) (q (q (q (w 0x1b6601886d88e2b 0x275a42bc9b71059 0x27d4416485b8062 0x21ee4fd882c90cf) (w 0x19fa35bc0310d6d 0xc442a467f8062 0x1a5e018869690ab 0x27223afc0310ebd)) (q (w 0xc432748818062 0x223650d882c8c9f 0x20b2451ca0b1059 0xc43b148af9596) (w 0x23fe5a8882c8ec7 0x20b2481c0311691 0xc442c492f96fe 0x255e2dc8b8290b3))) (q (q (w 0x27c24b8c5b917a5 0xc45e0498d8b72 0x234e469882c932b 0x2a524d7cca91059) (w 0x16e447149b58062 0x26de2dc8ce091c7 0x172a2fdc5b90bf5 0x16e443e45cb8b72)) (q (w 0x2726675882c90fb 0x20b23bfc77f1059 0xc442949cf96f2 0x12ce259882c90a7) (w 0x20b2421c0311085 0x34ac41648c39186 0x27be0188c6293af 0x22c24f8c031173d))))) (q (q (q (q (w 0xc439b48b18062 0xe6601883988e6f 0x242a1c9c0310725 0xc4105490b8062) (w 0x1be601886f88417 0x20b227dc03109f5 0x105c41640bd817a 0x27d60188c72882f)) (q (w 0x19ea017c02f1059 0x16e4304467b8b72 0x274e2dc89d28c13 0xc724a6c0311299) (w 0x15f4416431d8062 0x1276018849c8afb 0x17124d0c0311341 0xc456745c58062))) (q (q (w 0x282e0188a9e93f7 0x2c4a49bc5b9126d 0x16e44f94a158b72 0x286e573882c93e7) (w 0xcaa234c4691059 0x2f34416432b8062 0x265e0188996943b 0x121e4168031090d)) (q (w 0x2b7a14dc5b90535 0xc41c54a218062 0x25fe4bf882c8717 0x2a0a483c5b9120d) (w 0xc41914a298062 0xd862dc83608647 0x20b2518cb2d1059 0x237441645278a4e)))) (q (q (q (w 0x24f62dc893c91bb 0x23ea255c4ab1059 0x16e43f348fb8062 0xc438d47e78062) (w 0x28de0188c008e37 0x31d2459c0311165 0x7044164a838062 0x12a6254882c8383)) (q (w 0x357254acc911059 0x1144164a978062 0x2a7e6b0882c808b 0x34d2252c4a51059) (w 0xeac4164ab78b72 0x1cae2dc872a8757 0x101a561c5b91615 0xc440e44078b72))) (q (q (w 0xc45ce481d8b72 0x2b3e0188d649597 0x174a364c6c91059 0x2bec41645d38b72) (w 0x2b7e69e882c95b3 0xfca573cd971059 0x40441643f38062 0x2bee620882c8203)) (q (w 0x36da582c0311b11 0xc45134b0b8062 0x2c4e0188d6c944f 0x1d52590c0311b1d) (w 0x309c41647558062 0xc44944b2d8062 0x2ce60188dba9253 0x37325a1cbb91059)))))) (q (q (q (q (q (w 0xc41564b498062 0x8ae115882c855b 0x18525a8c0311765 0xc46eb46158062) (w 0x196e018865a96bf 0x182a044c0310111 0xc4693460b8062 0x118e018846296f3)) (q (w 0x36ca1fbc3f71059 0xc45074b7f8062 0x2e0e0188dc8941f 0x1a3a2f1c0310bc5) (w 0x2b84416468f8062 0xc42dc8cfe95c3 0xa5e14b882c972b 0x37a21fec3fd1059))) (q (q (w 0xc46df4b9d8062 0x21de0188876973f 0x37f224bc031092d 0xc424a4ba38062) (w 0x29601880a4892b 0x57a337c0310cdd 0x16e439240318062 0x154e2a9882c82bf)) (q (w 0x20b232ac6551059 0x1a1c41646578cae 0x165e2cb882c8d0f 0x20b20f7c1ef1059) (w 0x16e410f41cb8396 0x16e66bc8770843f 0x217a285c50b1a75 0x1ca40a6856b037a)))) (q (q (q (w 0x16a41ce836d0dc2 0x81433c889d16fe 0x97c05580e4837b 0x2104419425f963a) (w 0x15ae2878444873b 0x1c960038ab5123d 0x1ffc1ab8bf50c9d 0x20463e482d8a1e)) (q (w 0x2996532881e9083 0x2ad633f86cd1251 0x225bfc06d13a5 0x2e9e4aa88419082) (w 0x13ca5d9c2a1144d 0x13ce33f88430e1a 0x275e12d8c6d13ad 0x192432385910bf1))) (q (q (w 0x202422988128bf3 0xd861b084429773 0x1e5c29584491625 0x12fc6818819192a) (w 0x1b432885d90cba 0x18ac40686251062 0xd8632883608a57 0x1bac1a1847916e1)) (q (w 0x277c40c83610892 0xa4c3e8852b105e 0x268c16682c90b0a 0x2034418806d0b32) (w 0xe9c1a7834b0c56 0x277e0e686250b3a 0x114c2368a55105d 0x11244f188190072))))) (q (q (q (q (w 0x20344ef88010ec6 0x18ac2ce806d1062 0x16140e686510c4a 0x194445f446d9046) (w 0x6c44efc04f035a 0x11b623689e3839a 0x277e0e6862513bd 0x1f445ad852b105d)) (q (w 0x307c5ed452b9776 0x1c0c3064bc19776 0x27c42ec88451696 0x27ac41785590ebe) (w 0x55c60f880114a2 0x1fd45bd82611782 0x1f042958091109a 0x6a41a58391074e))) (q (q (w 0x16742cc806d1062 0x1344ef862d1346 0x7340cc85850006 0x49a0d4c46d1776) (w 0x2e9c5ed40b98172 0x2eec2a785ab1852 0x6bc0d886250b32 0x49e23681a9039a)) (q (w 0x183c15188cf0fe9 0x340c3138757108a 0x20bc2ac85d90172 0x24691875b16f6) (w 0x49c0f6816902e6 0x20c41d78cdd0fa2 0xb344d1859d0b32 0x6bc31282cf0592)))) (q (q (q (w 0x161440681a90362 0x22fa05cc46d039a 0x18ac0d881ad009e 0x2e60e686510172) (w 0x2e605c80d513c5 0x2032093c3250fe9 0x287c41741a98c46 0xb361e883ce8593)) (q (w 0x2f9442c89030976 0x1a5c36b814713b2 0x1f7c2ff8714859f 0x1e1416787a08723) (w 0x1f7a167c4c110ca 0x2c021d7c7e50b9e 0x3c451043cf89c6 0x5540d185d287a3))) (q (q (w 0x14ae04087c088db 0x1d7a2a7c50913d1 0x192a2c2cb15114a 0x1f40fc45999656) (w 0x17f210cc1690432 0x2894006459d885e 0x189e4d8890e8b57 0x27f23abc5091b8d)) (q (w 0x34a400448bf8a0e 0x16b628485ac919f 0x1d2c2c783cb0b71 0x22ec2b9458f88a6) (w 0x16bc2ac858f0fe2 0x268e1df89ac8b1f 0x8543e0806f0e6d 0xf8456649b183fa))))))) (q (q (q (q (q (q (w 0x277e07689f487c3 0x20bc15180f3066d 0x1aec36b8bfb0f82 0x333458649e38cfa) (w 0x188c286865293d3 0x1fa43ed885493d7 0x2b4a4fec6d90486 0x1acc37d8749162a)) (q (w 0x31644a9892d0d72 0x1ace40080e5151a 0x2ab250fc6251989 0x12e4076881d1442) (w 0x744586864b023e 0x164c53b8227039e 0x1aca566c8e51002 0x1ace44588e513d6))) (q (q (w 0x2c34325811d025d 0x17f453b8227039e 0x23942c98153069a 0xf6c11385b2869b) (w 0x17f41a88c49161a 0x2c06472859302a6 0x2cae3fc8d6f0f69 0x1f6c21a82431595)) (q (w 0x3124595885513fa 0x1acc1a68b01085e 0x23945fd88010b26 0x278c3f8434d9116) (w 0x1a5c24e87db08a6 0xb6c66685b10ab2 0x2fec400864b0a4a 0x2062292c593044e)))) (q (q (q (w 0xefc29284b9135a 0x2c3459582270b66 0x2fec40085931892 0xd342eb888b11ca) (w 0x1cdc4ce88228d67 0x474098806b15ea 0x73c58687c10c96 0x2b340fe8227042a)) (q (w 0xd342eb86b314ee 0x9fc2c9814f1116 0x4764728bfb13d6 0xdec471863f0c95) (w 0x164c62483170702 0x238a1a6c1530d86 0xe0431f85b7039e 0x20fc21283cf06a2))) (q (q (w 0x25d4581437b8b26 0x23942928b0c8703 0x109625687f4879f 0xd3c1e783e31352) (w 0x73c2d8871d0702 0xd34595837b0c96 0x164c0a9811d0d86 0xc1c2fd411d91ca)) (q (w 0x164c08e837b82a6 0x1d9462c875c823b 0xc5c0e48b0d199a 0x474328850911c6) (w 0x4764f588e517f6 0x7245868ccd04a9 0x9564728509062e 0x164c310822714fd))))) (q (q (q (q (w 0x232458987f88703 0x854006879718b2 0xe045868bb7124e 0x2fec12a86450bae) (w 0x18842c9850911ca 0xe066dc87f884ab 0xf3e310859314fd 0x47608e825511a1)) (q (w 0x16ca292c4e306a1 0x4e43f845fb92ea 0x1e5c3ae8a3308ca 0x3942118a608c7f) (w 0x2cac31f8aa11096 0x2c345b5850f07b6 0x198c18883170b26 0xf6e4f5831117f6))) (q (q (w 0x1112211c6630239 0x4a231fca6314ea 0xd3431f864b0b3a 0x89c0e88b0d0a1e) (w 0x7462c98b4302a6 0x16760a986090c95 0x2c042ce8d171379 0x238c0e8865114ee)) (q (w 0x23940e8c5931686 0x47608e83db0846 0xe020e8c66303a1 0x1bda211cb2b1682) (w 0x23140a583cf04da 0x239404282271682 0x2c9c3f78b0d01a2 0x114c34989110d22)))) (q (q (q (w 0x108c15182a5053a 0x24840da8009006e 0x22ec4f581d11002 0x21613f88e5023a) (w 0x76c02f89171655 0x164c1138cb50366 0x239408e88c1000e 0x19446581228297)) (q (w 0x52c58680b701ee 0x196472811d1242 0x100c2eb86c10c41 0x26b20a5c5930c96) (w 0xbdc0a584b90796 0x1a4c0a686c700c2 0x2f0c152829d1992 0xe04556813f0292))) (q (q (w 0x6d431785b9161a 0x27ac0e8880117f6 0x9fc472800b1176 0x1940428a43023a) (w 0x1644ac81da80cb 0x1662c9822700ea 0x74432888e304a9 0x2754032408591ca)) (q (w 0x4744728921010a 0x2dac13689a280cb 0x275459588bb0546 0x2fec18b89eb0b26) (w 0x200408e83111242 0x21613f806507b6 0x21428489e90019 0xc5c18881c91242)))))) (q (q (q (q (q (w 0x2062032c11d00ca 0x20043ae808588aa 0x14246e1850f0f2e 0xc5c6c58891029e) (w 0x1f7a08ec1c9039e 0x52e3ec87a30282 0x4c052cba30149 0x4e5fd81410f5a)) (q (w 0x1e943f980a51071 0x4e5fd8b970026 0x205c59685350d89 0x4c3f888090f56) (w 0x2b7c32a84b91002 0x1bb43af87230c42 0x2fec44088d70c9e 0x2941d189f4814b))) (q (q (w 0x2c3466687c10296 0xb6c44889eb0b26 0xc1c0e483171b16 0x235459140a580ca) (w 0x47405281b59a6e 0x22445fd89eb04fe 0x230468d40a580ca 0x20044258c3c823b)) (q (w 0x12e457888190026 0x4c320864a8027 0x52c0d981db00c6 0x32d402c87c1023a) (w 0x220446b864f0dda 0x89c6198b7117f6 0x19444880a5161a 0xf82009c59313d6)))) (q (q (q (w 0x1d3c2c98ab90af2 0x22443fa80650026 0xd441be8bbc8027 0x194432285f3176e) (w 0x89c46f40598b26 0x17cc02c8b0d09de 0x4c32886490c8a 0x19444889eb0b26)) (q (w 0x14240da4013814a 0x30ea009c0650026 0x192c2f989750b32 0xc5c2c9850909ce) (w 0xefc42c881880b3 0x2fec00984490b32 0xd82031c5931122 0x2de2032c65110e2))) (q (q (w 0x196032880119de 0x53c619821519d1 0x14a45cd87e2814b 0x8542ac88010f82) (w 0x16bc391873d06c2 0x1943af8bbd0b66 0x17cc5dd8063014a 0x287c32584030bae)) (q (w 0x30344488bfb04fe 0x1644f583170b26 0x18c5558a6280c7 0x4765dd80a480cb) (w 0x1d7c38a88a502bd 0x11242358aa51002 0x18c25c84eb00ca 0x22446068bfb00b2))))) (q (q (q (q (w 0xc5c00989eb0b26 0x29b2031c34d00b3 0x164c5dd8a6314ea 0x1f7c51f884e80cb) (w 0x1e2c2b98c95077e 0x18320d9c7d91992 0x220c229865f0e12 0x6d639c87490e7e)) (q (w 0x6d439680e50f25 0x9fc3aa81b31736 0x2fec328837b0026 0x175c471806311ca) (w 0x1640a985fd085e 0x164c18b80650c96 0x2aec4f5880d0862 0x108403188e30ca2))) (q (q (w 0x192c02c81530bfa 0x20bc2c9831700ca 0x7f455a406380b2 0x23945fd806311fa) (w 0x18e02c801304fe 0x1fc454b84691001 0x12e4273867f0e1a 0x164c03186210c92)) (q (w 0x2fec4f58013062e 0xefc28f881880cb 0x183c5a485590b6e 0x211438680650546) (w 0x12e4009875f0cfe 0x19142eb864909ce 0x164c18b80630c42 0x239402c882f17f6)))) (q (q (q (w 0x2e7c53287b480b3 0xb8435e4063936a 0x1fd43f180f10e36 0x27d2032c80d0f5e) (w 0x1f8c07881b385c2 0x27ac40687af0fea 0x188431288e500b2 0x36344d8877a836b)) (q (w 0x17cc0da859314fe 0x164c3f1830719aa 0xb6c51387d88393 0x164c471837b1992) (w 0x7440e4882283a3 0x23945fd801304fe 0x3c440641c9836a 0x1a5c33e82e11272))) (q (q (w 0x27ac47281c917f6 0x1643d788e50fea 0x175c53880a48393 0x2962c9864511c6) (w 0x2fa20e8c8bb17d1 0x76e34b86d71132 0x26d40ed88991175 0x76e5fd827f0972)) (q (w 0xa8c12acdf10fdd 0x76c56a85d70c1e 0x29dc1df8559105e 0x73c38e89390b62) (w 0x90c05282db1b16 0x4c2c9827f0566 0x19f40e481b500b2 0x1d7c39e88450d2e)))))))) (q (q (q (q (q (q (q (w 0x2964728bfb13d6 0x1f7a08ec5930239 0x190c25c8bf30a3e 0x2114441860f0bae) (w 0x1f6419c86d10daa 0x16c42ac87e91992 0xa96672880883b7 0xbde30788470671)) (q (w 0x76a18bc1b50d31 0x73c38e83bf014a 0x2fec1bd88e305b6 0x4742c9801311ca) (w 0x2960da827f0392 0x26d208ec2a305ed 0x2b7c25c85b3077e 0x4743fa41c98b26))) (q (q (w 0x23945fd8013105e 0x4762c985b10ab2 0x76e2c9871d1819 0x369c0ed883f0c35) (w 0x29408e8adf03b7 0x4c2c7882e823b 0x12e4472822717f6 0x30341d284691002)) (q (w 0x191421584ef014a 0x4740e7864913d6 0x9fc02c81b50b26 0x7260e781c8823b) (w 0xefc36a88830a3d 0x72466485b30672 0xc1c2c987d90fbe 0x352c12a41c9839e)))) (q (q (q (w 0x20bc33e8845057e 0x72428f87190e22 0x4c4728bfb0972 0x107c2e8823b077e) (w 0x11a440085b10ab2 0x1642d983a509de 0x164c42b8add039e 0x29408e85d713d6)) (q (w 0x16640c827f036a 0x1642c981db10ad 0x166052811d0bae 0x23f208ec8f915bd) (w 0x29402c811d17e6 0x1fcc4d88770823b 0x7f45fd80131086 0x476472811d044e))) (q (q (w 0x16408e89431131 0x1642c9887b12ea 0x73c2fd411d814a 0x21ec0da811d0c92) (w 0x16605280590b26 0xb6c60688e51231 0x476052859300b2 0x12e42348aaf1001)) (q (w 0x30342eb8317023a 0x16416d86490c8a 0x27ac00981b5014a 0x58c14340138b26) (w 0xa407540598512 0x3ae2ba88dc814b 0x2e3a08ec4530bed 0x90c3ee416386ea))))) (q (q (q (q (w 0x32f20dac6d90b0a 0x2dc20e4ca2f028e 0x257a0edc4e7138e 0xccc07942558a1e) (w 0xc5e0a38dc085ef 0x1e5c18b8c9b0fe1 0xd360768a20862f 0x1f43cf812f180a)) (q (w 0x254023813086c3 0xd34097406980d2 0x1f41b081390f0e 0x30bc284880100d2) (w 0x12b418b8b6d0706 0x226446c8b6d12c2 0x135427187f5095a 0x76c25c831709be))) (q (q (w 0x2f2c4e68a2080d3 0x2db44b08ca51002 0x138c03480910972 0x1bcc06c86f68263) (w 0x6d21a6c0f10196 0xa9c5e583618196 0x204c65288011836 0x2db42ea844912c2)) (q (w 0x2443e881310f22 0x4c627184d500d2 0x1dd43d481370f21 0x306c1a6876e86eb) (w 0x4dc04887d11002 0xdee4388a80869b 0x1a425c8899069a 0x13541ba84e30a12)))) (q (q (q (w 0x14241bd434d83b6 0x16121bdc89909c6 0x90c06586d901b2 0x200460d87a3064e) (w 0x2443e8834d06f6 0x1354098837500d2 0x1a206cc79703b6 0x76c06c8a13073e)) (q (w 0x206420d87ae80d3 0x1df41bf80e881b3 0x137c03485250906 0x5043d640d981b2) (w 0x1aaa098c8170fe6 0x4f43da41db8a12 0x9f407243278f02 0x24bc50d84b2869b))) (q (q (w 0x2eec2a643758aa2 0x884649832086ff 0x9d4055825c8643 0x1fea1c1c2d50246) (w 0x2ab46e284bf0292 0x7e403d86268747 0x35540aa890d03ee 0x187403e8c671a52)) (q (w 0x4b21d2c509001a 0x1240d8434d869a 0x2eec5ed43cf812e 0x1f41a6861a87b7) (w 0x20621a6c509001a 0xf860368735176a 0x296c1a184491ab5 0x356433f870d0a36)))))) (q (q (q (q (q (w 0x24400685090e6a 0x1cd44da8b0d19e2 0x55220dc5091a72 0x87420d441f8596) (w 0x330c28481ad1032 0xc3413d8d1f0a1a 0xb2c6098347148a 0x33620d6c41f0686)) (q (w 0x8766cc861915aa 0xfcc452815f0f99 0x1e82165c8010ebe 0x385c3e487cd129a) (w 0x2aac10f430d8f8a 0x24462c82ca8837 0x107e28685090a1e 0x15b43b383cb1ac5))) (q (q (w 0xb2e40082cb08aa 0x249439e8a670491 0xfb406580ed0ebe 0x20243e68793103a) (w 0x107c43e81ad0596 0x143c04888010ca2 0x284c28685090e6a 0x2a4c2c541ad8a12)) (q (w 0x1cd42878c5914be 0xbe2165c50d0a12 0x32c42c585590792 0xd1c1a181fd045e) (w 0x1a541e88790883f 0x162c52f84550d3e 0x554684809b1b16 0x1efc165887d083e)))) (q (q (q (w 0x142439a850f1002 0x1c5204dc1ad0a1a 0x1c52165c9b51a8a 0x29cc1178cfd18b2) (w 0x142439a850f0596 0x206404d81ad0a1a 0xbec0aa409b8a12 0x1f8a0d6cc5b1826)) (q (w 0x20c43d787d10c52 0x340d6880d07da 0x356428487350136 0x143428780911002) (w 0xbee643800c8137 0x32b443e866d1b49 0x26c454850f1776 0x204c1538992883f))) (q (q (w 0x10860658585102a 0x17644c982831595 0x1e743cd83ed0b0a 0x1f42211c7890f22) (w 0x200462c84230842 0x5545c184ca8847 0x14242c288090922 0x10be28788010a1a)) (q (w 0xbe421e8be11749 0xfb44ed8cb3107a 0x106c40481551036 0x32c217844908aa) (w 0x1ab43af88a50fa2 0x108c43e8a450d2e 0x107c3e0850905f6 0x356428788010136))))) (q (q (q (q (w 0xbec3cb850d0122 0xf4204dc5090136 0x1e443c582fb8982 0x3220dc7850f26) (w 0x14244e3841b14ba 0x26c60d88010a1a 0x33c41f9441b8a1e 0x64c63587d102be)) (q (w 0x271c1888155138a 0x22942848343068e 0x244400850d0ebe 0xd843e8441f8a1e) (w 0x34420f809a86c3 0x106e04d8cf50836 0x26c20d8a5d1795 0x189c0fb409b8122))) (q (q (w 0x2eec63f441b9a52 0x23d220fc56f134a 0x108e0b881f91776 0x4b2217c1f30259) (w 0x1424006843d80fa 0x143c5dd8de68907 0x1c345fe867e8967 0x1d042df44cb8a3a)) (q (w 0xd5470086df0d36 0x14fc37a8739162e 0x12fc40083ed0c06 0x20da26fc4bd0976) (w 0xefc64688db1abe 0x55410c8d3889df 0x3430e8aa50502 0x2acc66c83bf0a12)))) (q (q (q (w 0x1c3466d852109de 0x132c25c84bf09be 0x345c3809b0a7e 0x20da140c50f0a12) (w 0x174c03685cf0dd6 0x2e1c14081a30966 0x2d3a140c509001a 0x12ce2878aa91776)) (q (w 0x143440d8281101d 0x82265c5090966 0x4b45f581730052 0x86284800d00fa) (w 0x28a427982990715 0x34e43bb820f0416 0x2c5c1a983550042 0x19fc45286cd0e66))) (q (q (w 0x23343f887cd0ebe 0xacc04d853f0502 0x180c2878b871002 0x132c284800d0966) (w 0x308c2e788088043 0x26c28684cb0042 0x86284800d170e 0xbe2105c3a50699)) (q (w 0x203c3ba8281841e 0x1fea159cc230fde 0x83c11d826d114e 0x196417c89b51596) (w 0xe962fa846c869b 0xe961d2865911b5 0x12e411d85f51955 0xd344da8acb1b8a))))))) (q (q (q (q (q (q (w 0xacc1f685d7074a 0x20042ac85091a72 0xace286806d0a1e 0x1ddc3f882811035) (w 0x82c69c806d0566 0x186c30e89e70ab2 0x26c29f80210892 0x142400684b3170e)) (q (w 0x345dd8c468043 0x2eec00e420b8a12 0xace61480088503 0x12221a6c10712ad) (w 0x6407080e9017e 0x143c0b983770aae 0xdde284800d1776 0x24081842f1699))) (q (q (w 0x19441a6837717b6 0x14240068b870042 0x25221bbcbbb0a1e 0xe96002815502e6) (w 0x2f6439580ab01c1 0x33345aa8a110256 0xe940aa81a3042a 0xa045c3865106ee)) (q (w 0xdde2878509001a 0x2dfa217cbbb1a25 0x2cfc5cf82db151e 0x20bc69c88bd1792) (w 0x34286807d03e6 0x31bc28785091002 0x2eec2c181690012 0x143c0108377085e)))) (q (q (q (w 0x14240068b87069a 0x308400440218ca2 0x1424006834d06ef 0x2cfc5b4442f8ca2) (w 0x1f40f98bc7161a 0x19440b48173085e 0x10be284800d0136 0x2fc2248b9907c1)) (q (w 0x3a407d82c704fa 0x640968c0b01c2 0x2f6c0fc81fb0416 0x10bc47a85830aae) (w 0x26c28686511776 0x143c284800d170e 0x2d346ef40198042 0x2fe6668b0d01f6))) (q (q (w 0x47c1d6848300cd 0x3ec05d83010246 0x88461082b280cf 0x5540338b0d00fa) (w 0xa045dd80bf0346 0x2e1c1a680210032 0x143c3288797001a 0x283200cc09b0a12)) (q (w 0x8613580cf019a 0x23ea033c2df0821 0x2fe3ef87cd054a 0xb0412182e10f8d) (w 0x20e4383867d0586 0xfb43d787e301e2 0x48e05f81991002 0x345c3850d0332))))) (q (q (q (q (w 0x64634809b0a12 0x2192105c50f01a2 0xa6414f838b1552 0x18c399844908a2) (w 0x22dc5148843136a 0x9f629f867f07e6 0x143c40082fb0f5d 0x640068b8710d2)) (q (w 0x14243df8c6901a2 0x58c57642818136 0x2f1c05b80e501c2 0x1424006808103e2) (w 0x7ec0b9831e83e3 0x1424006828103e2 0x7f4434827c8503 0x1dbc0a483cb0f8a))) (q (q (w 0xf2c4da427d8fb2 0xace3ec876f0292 0x2af46ff8afd0c91 0xacc25c84bf0fd6) (w 0x34a40b9800901f2 0x9f40f881fb126a 0x143432887bf0502 0x2e1c434850f1002)) (q (w 0x6404d8509001a 0x3820f8cc6901a2 0x24741ed402b8056 0x7b428780d10032) (w 0x7b6284800d03e2 0x7e40f6802901d1 0x1424006808102e6 0x2a4449810e83e3)))) (q (q (q (w 0x1f409680e5009e 0x9f6284800d0a1a 0x328c00480b70245 0x2e1c28681ed01ca) (w 0x6404d8509001a 0x664634850f01a2 0x640f8827d03e2 0x17fc35b412381a2)) (q (w 0x3dc05f88fb0296 0xfb4076804f0012 0x17a42aa40bf8332 0x2dc03e81f301c2) (w 0x24284800d1a52 0x10f40f6820b1946 0x26c286898b017e 0x31a428780191002))) (q (q (w 0x2e1c09187d10892 0x2fe0688509001a 0x24340148dfb1431 0x2040b981f903da) (w 0x1424006850d017e 0x7ea05fc0d10032 0x1e82091c08102e6 0x2fdc2608c071b52)) (q (w 0x21a44408a210972 0x6cc3d5414b81da 0x6ce3f887df0f9a 0x4b407682c50296) (w 0x7c615281b28297 0x2e1c28686510295 0x644008c690136 0x2fc091850f01a2)))))) (q (q (q (q (q (w 0x37aa0a5c509001a 0x3403e891500fe 0x25340d941f38a12 0x6ce43489b901e2) (w 0x82e2448dbd06a1 0x10a43f181b31202 0x9f640083ed0892 0x17a4019837906fd)) (q (w 0x7cc586827d01d2 0x1f40f68b67122a 0x31a405f81230296 0x3440068019170e) (w 0xce287809b0a12 0x7c434f84c10595 0x20041f688690366 0x1f7c34a83ae817f))) (q (q (w 0x32c22a81b48297 0x2fc3e587911b56 0x21a4400814b03e2 0xb844508a6a817f) (w 0x36ac3d482430196 0x6ce3e587ef0f22 0x1e8464780cb1165 0x6cc1f6894d0f0a)) (q (w 0xb846a086fc8367 0x1f340af87ab054a 0x200454581b30fe2 0x31642b78c568367) (w 0xf2c3f341b59002 0x6cc3ef87c50ede 0x2a2c43480bf036a 0x282c6d141b39002)))) (q (q (q (w 0x22cc40641ed991e 0x1f4406581ed03e3 0x7b64008a8b1032 0x1ddc150820f1451) (w 0x115469887f10f9a 0x1e5c45e81ed036a 0x143428788010366 0x1424019809b1516)) (q (w 0x9a417781888367 0x7b617c8a291086 0x1ccc419855918d5 0x34743bb41f38cfe) (w 0x7cc2118b3684fb 0x316420f8d3104fa 0x108c3e042819b96 0x26c60282b38a1e))) (q (q (w 0x143c21142c38366 0xfcc5c489d2858b 0x22b40968083009a 0xa540ba816d0d5e) (w 0xcc545850d0ca2 0xb14284809b1b96 0x1f7c10182e482db 0x5b41f987770f56)) (q (w 0x372c54582c50f82 0x26c01981b30502 0xb0c28785090a1a 0xd544528b6082db) (w 0x83c0f6875f1452 0x1e4c3bb87ab1036 0x107c1f98d391012 0xa04161816d0c06))))) (q (q (q (w 0x2a2c286850f0a7e 0x26c0d98dcb0066 0x8dc419416d8a12 0x5d63b9841f1006) (w 0xb1440286150f79 0x147c389867902ea 0x1e3c3b984c10796 0x5b43d387fd0ffe)) (q (w 0x143c28681b31b96 0x142404d80331516 0x207c15889fa82db 0x100c0aa41758eee) (w 0x34e425c831d198e 0x216438a870d077e 0x301454586510cfe 0x5d60ba87928367))) (w 0x6ce6e58a8b0366 0x21643bb806f0649 0x77469c87c30d2e 0x3db)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224851335921670),(6,123160269013145),(9,139104395567159),(12,1040454122019381272),(14,8892371099301103132841),(15,1130522268155568263),(16,7504776310391119793763775733227530),(17,82209907429036953385967623),(19,123159598211216),(21,92919001415815),(23,9335133487815766483058),(24,41542878107970441953431881973060001834),(25,127008559538291),(28,138553095626845),(29,1751915099662180358),(31,12323911278598405324870),(34,1121528813870030962),(40,139104395993307),(42,6936682921528952774796),(43,990878239617589387),(44,6288274916705013683695291581448232),(48,1824007880823758854),(49,5030592244735427105547358508138528),(50,539799892430658722243904200736),(51,503638508511097501599067267999990800597032),(52,1139532211961094177),(54,63),(59,842269899086766219),(61,53199193202678539496857735),(66,123151275712537),(67,130303873360038),(68,3578961118363446878225),(69,75264487676546081145290905),(70,114910240563337),(72,1581239),(77,127008559865971),(81,846853145309220565352855535686),(82,972861642084851847),(83,916177787583101432530488442964),(88,950361788171845811),(89,126034796605192810220724249),(92,16846266539),(94,73752813929218680074698866),(95,326708295050078092537461574948867567149088),(106,16845856882),(108,9335047882586253582369),(109,1085491220154286256),(111,12953026672),(113,117112149581960),(115,549710667370013832016745889936),(117,9335174024612338540658),(121,6369444173129812637842476311650351),(128,9334894770645156020338),(130,1794195),(134,999919526350274707),(140,47189460052425859396275059923991371802),(142,36574175471427284665614392),(144,508942496047685664),(145,127005338452103),(147,15975745159569462386702),(152,8486511185786510819361),(165,594278926598925167830787112992),(166,222104838832168),(175,56829040619362911808916063675453464631),(177,127008157278374),(178,12282355881),(181,842273747176317063),(182,69823694303475996304736371),(183,824254950284607626),(186,614085964939905805118714798112),(192,10537279627),(193,891425031574052344718489616454),(194,6368961361402918594352950725189678),(196,36271648864101102483046444),(199,1049440979571302569),(203,436884901942657053),(207,8486322008206566809615),(212,16980598874),(213,999903033608749227),(214,122608500039855),(217,185596734829604724184793480903486062369415449652428847),(218,8892371098201591316569),(219,14899699826),(221,1585329197751697440),(222,4739071709001111392972596249646458043671896104),(224,136904768397426),(225,7464233779847732961745848897241160),(228,56829040619362913284655585170479587350),(229,9298280532060026970145),(232,53174150423633513432617823005210820640),(233,1121528813870252205),(234,72845455328593169156866193),(237,14966702104),(242,7870322661647908724924154431004710),(246,4868332957327670058125513707610144),(247,76171514118675874255216673),(248,539776617324799927894638010390),(249,554661820739518899913881010193),(250,8486322025807343861928),(260,1842034374364004401),(261,596756922666754781139208569008),(267,106114751733806),(268,127005338443921),(270,5132068675008150629969414111789208),(271,9187564043225508937843),(277,9335174019114646208626),(281,8855504605810728960144),(282,1080969475564880016),(284,1080969475833340048),(291,34456525915544702910005266),(292,8539466439743022005193428015923222),(293,12282405011),(294,100617462112370),(295,9224218816401206624403),(296,96718234826099057001693231),(297,623988277804297955955510034580),(298,14429692049),(299,100617327632498),(300,102816350888050),(302,819754100241612915),(303,76473745542053788764020851),(305,4169401059854355226653),(309,111829881506892948957519927),(310,8043645193034236928064),(312,17833685210873310782750726),(318,8264825971336050040848),(320,314458129759740197355992686524461136683095),(322,9150404801458388541468),(331,100616455217266),(333,9187564043222958579827),(338,8265123215508995792923),(341,1504334223447212046),(342,2398355978600413659161),(343,1826902),(345,8523400165387842510894),(347,76171514199764862105985198),(350,1414163272303001642),(351,1414163272303001626),(352,1414163272302936090),(354,8523400165387843002483),(356,136354474958935),(357,594278926598772015208900050976),(358,34155733450810477121011761),(359,2676386180290731171692523849908762260938407995),(364,3506238),(374,37782510950181813489213480),(378,37478951172067865624117276),(379,52178486666280936286480084231508058145),(380,508963937866727472),(382,136355549855849),(390,4543811928697261384114645892513824),(395,1008911880117485601),(396,626473226745130338876258680988),(397,626473226929705883598476247192),(398,871585959134110364018242494496),(399,10537255046),(400,596749969535240828280741437582),(401,1072075721242671580855396352014),(402,15975704562301630013454),(403,9150287701274698194977),(404,9664061455),(405,463901001343385614),(411,11806208975238779568176),(412,11806208975238779568160),(413,11806208975238779502624),(414,11806208975238511067168),(416,106115489980585),(420,186372858675272),(422,9224214310052397408371),(428,100063678767129),(429,1040449725651321031),(432,4422025862301046253849944026185753),(439,8375659577962686439593),(440,127243279833567804797796360),(442,8338914727845095194738),(443,102813867786374),(445,139103322218711),(446,16711819465),(447,127558852591731),(448,9150593972439249518625),(449,619036517499586986965376122995),(450,1504280897536057424),(454,14832845003),(456,554663030919910765789324984352),(457,3579078220201102409754),(460,940872213068901044927098134600),(461,1116992773347090489),(462,911198830801367131686361899025),(463,16980123793),(464,5132068666238899894619051955519520),(465,76170370280908075173650465),(466,8892371074009718390919),(469,626473226929656347850731642994),(473,91282754466612317631332366),(475,183623811153990),(476,183623811153934),(477,183623811121166),(478,183623408467982),(481,1657393389933232205),(487,62871005601484240931922062),(488,34760011924705550338056221),(491,826971452515142071625730637838),(493,1040449172807925875),(494,4169428079252425007121),(495,1121520017172832401),(498,67707852749232456374354064),(503,136353803935833),(504,27112816739),(505,65892213201719965962977312),(507,118211795427442),(508,968391032034115718),(509,117112149532786),(510,986406525491798130),(511,999919528296767635),(512,126458266804338),(515,626473226782046361516771074163),(516,981901281160478835),(520,7504798598752878630140239046606888),(523,1017936124017287282),(525,3691844259477939956741400742183046),(527,9187564043225508741235),(528,5111781304270406811949900633661465),(530,864776900563828769),(531,14899962001),(534,121510330310792),(539,594280740356571468950361866327),(540,1540279456911474710),(541,1540279456911376406),(543,8191327264458147504329),(544,1126024165750882418),(561,15052980063342789132313),(564,121510666362994),(565,136903762043084),(570,139101174341777),(573,12323460986806127427598),(576,12323460989013405073422),(577,122605882515601),(579,9223935049486467293213),(582,1117015867454570648),(583,9150598492536249622680),(584,106115557032093),(586,871610736541923761314897461318),(587,309521584070549409865490980919),(589,1558296054712647754),(590,544992735422562360),(591,1843215),(592,1558296054712582170),(593,1558295504352788506),(594,1099002568859426930),(595,8560329705972183736494),(596,604181540218852525506794217586),(597,8338932741693915963506),(598,702645114417717281),(599,11806479192865622130720),(600,1116998272919207993),(602,139102919409821),(603,50179614501320403205255507223513284614),(611,1837521980522823709),(615,37480131907821365445066780),(616,123709890977992),(617,136905372737755),(620,1139547609620979900),(622,17833574512392270791196678),(626,9187564039927511097501),(628,9150589446846235230297),(630,562985691509030944),(631,623997041889021602946918129745),(632,1135030266232520860),(634,1135028616763613340),(635,9298140883638609731611),(636,4612208489316584243260),(637,871585959133831136440144814112),(638,1585333595798208585),(639,12323460919185893883918),(640,911161652310523858267926855728),(641,1504258906229702670),(645,1013431976647139473),(653,1585320401323098192),(654,1585320401323098144),(655,1585320401323032608),(656,1585320401054597152),(657,1085495065290580110),(659,1139547610090717298),(661,9597673518),(665,842266599142613106),(670,5132068656567493378232765466804249),(679,15101288605),(681,16980385906),(687,1581117),(692,134702456733864),(693,14497276102),(701,1121528812326428718),(702,626472923849610675057417453682),(704,76171477306276163790143656),(705,74962256293718162515812518),(706,4243161012903638188054),(707,132506252443863),(708,76170370100764090078830625),(710,4132561606655254822952),(714,9187564032779745624237),(715,626472924513688943268665294962),(717,9335133488915277914257),(722,1666466566462398514),(723,1657386792527724592),(724,1657386792259289136),(725,1008928925030752401),(726,1139548159779283101),(738,72541305245629223711473726),(739,138005152817266),(740,134705409581170),(741,626473226892663756869795537011),(742,1126034062429536370),(743,508960090112901152),(744,1126034061355532402),(746,139104932864145),(749,13872496542212319518776),(753,2535598340524442603861469882122289),(755,162181455118376),(756,128102769434758),(757,136905641074802),(758,136905640812658),(759,139104664330354),(760,139104664068210),(763,4464621029226359275576),(764,76473782548150619974631605),(771,124526480408516941180502096),(772,9150688564528863936627),(773,36574175444396339576037408),(775,1693419988130267192),(776,1693419988130136120),(777,1693419987324829752),(779,9335174030110970667233),(784,16980598898),(790,1135045109437907059),(794,1711436585126035516),(795,139103322112157),(796,1711436585662906428),(797,11806208974139200765984),(798,13691846741),(806,9335178538107167719538),(807,3473470),(811,1013428123927191666),(812,4612122917624391122976),(813,309519165554831899202626740256),(814,4612231017211466842174),(815,12987052816778656350240),(816,1121523315976364201),(818,96718677764131256539545629),(819,8855256894083166822423),(820,213856219643910),(821,13651153631026661179442),(823,1585320401255989325),(824,8892235963820397461640),(825,213308745809960),(826,224853617901608),(827,3449143),(829,76171514195260712051703923),(830,3547451),(831,3383358),(832,1135039612752502985),(833,86321931640968),(835,75264524642104469267742834),(836,3514649),(838,8855401009271242760281),(839,2535541380471412402012518739058714),(843,3539006),(846,102814740201606),(848,3350823),(849,2140056523923073073162),(850,164378196393990),(851,13208413754460270772311),(852,1126002723260850315),(854,3547439),(855,12550627462),(856,76166606717246485918351392),(861,3547447),(863,3416379),(866,13208332681419566800943),(868,12282404978),(869,11806479192865622130736),(873,14698029195),(875,3547457),(876,279253966913945622),(877,3210111812980367835146),(878,3285347),(880,222656742391880),(881,224306009833544),(882,3318099),(883,100948737437589397385576518),(885,4612122917624927993888),(886,3481935),(887,3514703),(888,127005875126410),(890,3383639),(892,284755528881373903497283764246),(893,3514711),(896,14899454097),(897,1824024375511933004),(898,3514715),(901,27112915043),(903,127008090284167),(906,436899747295903776),(907,11585118278274758623261),(909,11806208973589243494429),(913,3449191),(914,824254950217506958),(915,1818807),(917,75564763627946491797192819),(918,139103322177693),(919,4132561611054912176172),(920,8043618171440365453455),(922,1135030266030686301),(923,463901001410535438),(925,3416435),(926,3449203),(930,118208037208198),(931,9224218816401005461676),(933,36574286124867380379582496),(934,1126015917870137491),(935,123154966519841),(937,4612231017210392854588),(939,123709018407069),(940,132504104575133),(941,1135039612819210412),(943,3440702),(944,106114617507997),(945,4243215057748501389374),(946,14966702233),(949,1080969473349263407),(959,1121511768487010418),(970,103371643899063401802555474),(985,1761463),(988,105565331505215),(989,8265006121920630620221),(991,1826912),(996,1004402780179947574),(1032,132506252443793),(1046,67708073614707100781887526),(1049,1657386792259166225),(1052,12765583798204147130397),(1056,118209245233290),(1057,292768064666468384),(1058,3449209),(1060,9187514500331542864072),(1062,1085494518957400233),(1064,4464634545523806371902),(1065,32989308665882),(1066,544999332492329016),(1067,1139544861982818418),(1068,436897547735777312),(1069,4464503913093844582425),(1070,9150666052578712469672),(1071,11142297321521979711530),(1072,12282355847),(1073,869294244422115472),(1074,8855419025868775497821),(1075,9224493548622994382962),(1077,122060623503573),(1078,11437526296992653131814),(1079,116008879775878),(1081,1139548161054187691),(1082,1843342),(1083,114857140314784724117102651),(1084,136904768675993),(1086,1135044010798555251),(1087,842269349062525062),(1088,3407934),(1089,3514721),(1090,2892097),(1091,86322065850502),(1092,16174817449),(1094,12282126450),(1095,1585333595798052896),(1096,16980517057),(1097,10537361542),(1098,1135013221453168796),(1099,3099395317540793450536),(1100,139103322218696),(1101,1040432131049119914),(1102,3481903),(1103,14698111110),(1105,75566866754955670596518002),(1106,3449175),(1107,139100771729565),(1108,106114617548957),(1109,139101174358189),(1111,136903694655602),(1112,11806208971939372072977),(1113,284755528844462396549617623062),(1114,3416445),(1115,544971292731113504),(1116,136903694753969),(1117,9150593972441799458873),(1119,123709487816849),(1120,14899699859),(1121,139104932790386),(1123,56826413423925238221193362),(1127,86321193369734),(1128,16980361330),(1129,1139547610090455154),(1131,3416411),(1134,1139547610493419634),(1136,1085494517078286505),(1137,76473782579687361432887411),(1138,139104395731117),(1139,136904298733721),(1140,1135012671697158205),(1141,4464621008333423632416),(1142,8486340029205837258813),(1143,138548934615101),(1144,68010268680568104079794312),(1145,116560246309013),(1147,123705394077835),(1148,1139547611097473245),(1149,517946396431958042),(1151,1126024166220931186),(1152,132505715417264),(1153,11806208973589042167833),(1154,14899962043),(1155,75564800543959236167942259),(1156,121510196510920),(1157,32989308600346),(1158,98967926202513),(1159,69519950035413761118060678),(1161,810733705102508168),(1162,756688859971059846),(1164,136352327213111),(1165,12281339943),(1167,837765749099577482),(1169,136349642858551),(1172,96723216019022082088501280),(1173,1139548159443116093),(1174,11437499272096421175318),(1176,7084369463005371957271),(1177,103915594293390),(1178,96218677321870),(1179,9335169526510470668403),(1180,11585073225236054728730),(1181,96768431890447),(1182,1103481976277581939),(1183,106114953126033),(1184,11437526291494759424041),(1186,1134992874514653275),(1187,136905573965977),(1188,1085463729074913426),(1189,14899699857),(1191,1139544860908855483),(1192,126447528566823),(1193,83568722632727),(1194,14429937811),(1197,15237447501882203758617),(1198,13624746122),(1200,123709622509772),(1201,7084401006900703273116),(1202,136904298930380),(1203,113643639274792352479641625),(1204,9335178535360402260177),(1205,136903694753961),(1206,91282385720947998554710030),(1207,62871522186868501603516555),(1208,121510196109427),(1209,1013431976446304467),(1211,75264524664630714949877934),(1212,119857237205085),(1213,16711950489),(1214,13208990287230585585702),(1215,842273747041992818),(1216,1581229),(1217,12953485457),(1218,123709958095049),(1219,106115489931409),(1220,8043645190835213647905),(1222,76171514195260711850270835),(1223,1139544861244612796),(1224,1013431976714674321),(1225,4612231017210124419128),(1226,1657386792259026961),(1227,414381199000584218),(1228,83569393803297),(1229,3357685765020355543046),(1231,1121520017173307602),(1232,14020088505352482938909),(1234,1121528813870252208),(1235,27506272503542194532073478),(1237,8356949506672030891834229574074393),(1239,1794162),(1241,117657945710681),(1242,436899746759032864),(1243,1040449173949112435),(1245,9150548933144977547322),(1247,8265127738903054368801),(1248,10335953035),(1249,8043618171438351753274),(1250,12953395345),(1251,16980123805),(1252,139104932921458),(1253,4612122915973915475997),(1254,1843227),(1255,75566202600093828680663154),(1256,12953542813),(1259,340318592724719826309749276917801986179186),(1260,3579082729848245305369),(1262,1085491220154384537),(1263,698121168188039223),(1264,103371644061172647422779414),(1266,13208413754460270772294),(1267,136904701575337),(1269,2072795),(1270,1121530463808970968),(1271,3579078221850168524829),(1272,279249568330498086),(1273,626472621581253264509316079731),(1274,517946946456313882),(1275,12322934004626560786446),(1276,139103322202320),(1277,292764765259038737),(1279,13208337187767973240879),(1280,132502896615563),(1281,1504321037227212880),(1282,96718234826095207838384153),(1283,15101264077),(1284,4611978786491248934941),(1287,58332958458413615402926094),(1288,8892123369431062618246),(1290,8191336271652905345139),(1291,127000640020519),(1292,981886985093480583),(1294,6936818041063652671602),(1295,1139543211641364653),(1296,4243165518152533000218),(1297,12987070831177165438993),(1298,12953444497),(1299,292768064666533920),(1300,292768064398032928),(1301,12618009843415447429145),(1302,8265006119719191371840),(1304,76473745587107379573063794),(1306,27506272508045244336586758),(1307,792356585258722879859044245536),(1308,8892344075503913148561),(1309,2821384586537269039418704169435783993393152022),(1310,9150666047630171045977),(1311,9150593984536695742522),(1312,33853797224871843798065196),(1313,14899355783),(1314,12953493661),(1315,106115556941969),(1316,37783396483989687744757812),(1317,1080970025119318160),(1318,132504104689837),(1319,1414190210337841178),(1320,9187564043226314358984),(1321,122060287959123),(1322,16711876725),(1323,14161469587),(1324,999917328870269063),(1326,16980123823),(1327,508960090381549630),(1328,14497276114),(1329,139103053611165),(1330,9150593986731289845789),(1332,132503232192657),(1335,1085494518957662409),(1340,1085495067505336465),(1341,15503646889),(1342,183624683593798),(1344,123709488234700),(1345,463919145969762326),(1346,14899667091),(1347,1085491220154384596),(1348,1080983763846643793),(1349,1008911879848984609),(1350,8265006138415116664865),(1352,1794205),(1353,16174817425),(1354,1004418178309595250),(1355,12987052816778924843040),(1356,9335178535360469369037),(1357,14899699851),(1358,12618117938603604238358),(1359,15101288562),(1360,132505379938449),(1361,1044962122311344342),(1362,136903761952921),(1363,12953297041),(1364,136905372786904),(1365,136905372664009),(1366,8043645186437167136801),(1368,9335178535359059812533),(1371,1121516168143847539),(1375,14899437707),(1376,132502963167313),(1377,981904029939548275),(1378,225331384385906642157557702662),(1379,225331384385906641607801888774),(1380,122060220809305),(1381,522480784197009458),(1383,4169428079252894523406),(1384,1135039612752437449),(1385,931005870987166365753912754266),(1387,1139548159443640499),(1388,9224493557421100908658),(1389,1121528813870358728),(1391,1139547609687761010),(1392,12550856818),(1393,25390246441294180282368039),(1394,139104932790485),(1395,9335133487815699374194),(1396,1139547611365736648),(1397,136904768684149),(1399,14020088512500852293692),(1400,1008927827197239452),(1401,8376924879037196996799359030321174),(1403,117661771554950),(1404,127006881923177),(1405,9335178522162302787698),(1407,604182447244844245856861970483),(1410,72541969292369486036828192),(1411,1013431975439179921),(1412,7379494858986439647366),(1413,409863304178384925),(1414,1008911880117420065),(1415,122060489253019),(1416,299615645240530842604924239904),(1417,4464634531777159290905),(1418,12618090910408166268950),(1419,12618090910408166268998),(1420,16980361403),(1421,1121528263443357840),(1422,139104932790453),(1423,9335174020214560358581),(1424,15054128499941815549984),(1426,123158188392481),(1427,14899454091),(1428,1085495068377948360),(1431,9335178535359059812520),(1432,93696215650149293718151206),(1433,37783396502006285545832488),(1434,12765561280206010277917),(1436,463903200903553035),(1437,118210050474118),(1438,851283145454321821),(1440,122056327962763),(1441,16980303986),(1442,1747432393037717551),(1443,123709890822301),(1445,1819489987075645487),(1447,9187564043226314383574),(1448,2213875031462885253146),(1449,1040428282691068039),(1450,1085463729074946190),(1451,981904030141407378),(1452,8486322025257252274310),(1453,76171514199764864320585902),(1454,123707608768654),(1455,4169256928722756689952),(1457,14757935755252007075892),(1458,999917878961627271),(1462,139103322177681),(1463,67707852753721205614714937),(1464,123158188458017),(1465,9150670557827942441133),(1466,15975159617400802197518),(1467,1085463728604979342),(1468,8043302896921897058354),(1470,837765749099683982),(1471,623996741465770981068261556284),(1472,11806425149670160719904),(1473,436897546527514641),(1474,6863013050368560021639),(1475,15503646895),(1477,132503232192558),(1478,1085494517279613073),(1480,8043428983966091452445),(1481,1130521717259067538),(1482,4543799557756877097644406184607766),(1484,626473226745148367570164220060),(1485,111829918476942290041921591),(1486,164713947521273721035186250877679564029984),(1487,4464548962835691454496),(1488,11437499272096421175334),(1492,127008760782983),(1493,8855473083357954695207),(1494,1139534415615697111),(1495,96718677547955175890878481),(1496,12765664863547799822362),(1497,2398355985748178763801),(1498,72542633429216929308672062),(1499,1139533315029967005),(1500,9150593986729276547159),(1501,1859699),(1503,12618090917005437362198),(1506,14899601543),(1507,11745247375),(1509,12215238719),(1511,67708074123674889355853998),(1512,75567051289957547115929773),(1514,100617260753031),(1515,846779546430759054),(1517,1040455773099180166),(1518,1035945574924869696),(1519,8486322008206566809616),(1521,995415378779332754),(1522,436884901674221593),(1523,9335169526511208620205),(1524,6490925728341436618938218147414048),(1526,12886327359),(1527,14429839505),(1528,1761434),(1529,9335137995815923720368),(1532,14899454099),(1533,12885418039),(1534,12886392895),(1537,123709488234649),(1538,12885418031),(1539,1135026963334570077),(1540,76170628670473785845645468),(1541,98967926169768),(1543,53199082445646305766228104),(1544,92919202783367),(1545,12953542837),(1546,3357699280217485934598),(1548,9335178538109181067445),(1549,16980123835),(1550,97318121709716),(1552,12550561934),(1554,9335151511560124850348),(1557,869298093920968847),(1558,9298172445126194438300),(1559,123709286916241),(1560,132503232192687),(1562,1121530463741853863),(1563,131945757810735),(1564,105563586043937),(1567,102816619552906),(1569,9187460452737296728210),(1570,74962256262134682551304224),(1571,1121523315976298665),(1572,9335151509361906786461),(1573,4464548963385447268384),(1574,9150422813659485626426),(1575,869298094256545960),(1576,1135039055814991953),(1577,16174817455),(1578,1504264402646474766),(1579,1044958269053542487),(1580,1117015867252736089),(1581,12953444521),(1582,123155503587415),(1583,123159664853081),(1584,4612194960923368480800),(1588,1826906),(1592,12765664862997775466522),(1595,12685074613),(1596,1008925627905581208),(1597,14429667470),(1598,1761422),(1599,1044962122311319761),(1600,1135044011469701289),(1601,76171551124775457265172594),(1603,12953444509),(1604,1932092074401251350),(1605,8523233527801570246794),(1609,7674638264415126954119),(1610,1085491220153868441),(1611,837766299459616934),(1612,10335953031),(1614,1843354),(1615,100616858042515),(1616,999919525544738950),(1618,15100928145),(1619,12987070831177367224352),(1622,106114416181405),(1623,100617059188874),(1624,136904768463029),(1626,14899601553),(1627,136904768413877),(1629,122060488958091),(1632,134702188298408),(1635,1085494517749383337),(1636,9150449853955188408377),(1637,842273747646120104),(1638,132502896590993),(1639,12987016787981905428497),(1640,102816619552940),(1641,139103321661585),(1642,1139544861982556347),(1643,999920627741245644),(1645,1585329197751664672),(1647,1837521980254511180),(1649,122057536020619),(1651,9298244504368895197200),(1652,75264524642109965081100456),(1654,1072109273214080734491128037431),(1658,16980123829),(1659,9150620988537844391975),(1660,93694961032858202682998803),(1661,85770296336475),(1664,16711065689),(1665,138548934844507),(1666,9150666030035837517881),(1667,11807051219837286547504),(1668,106115489964177),(1669,15100756110),(1670,11745312903),(1671,9187577558973267255464),(1672,1837537373954220104),(1673,9150666051479267565703),(1674,1842038771873669164),(1676,122057535996049),(1679,136905574195431),(1680,136905574064281),(1682,15101264080),(1684,10537296014),(1686,1013431976446296209),(1687,28724166703),(1688,8855446079355061403737),(1689,136904835883177),(1691,1121528813467713756),(1692,131956428898385),(1695,76473561115165242275889329),(1697,5756032738067560767504),(1699,9187564043225508741272),(1700,916113412467674390415538610231),(1701,113643491624268673533354039),(1702,12618117929805699014681),(1703,12618009843414642122777),(1704,93696215411453014768295958),(1705,459421591307386920),(1707,503638508511097501598698292581171825311783),(1715,1085494517279621265),(1716,810744151335379086),(1720,623987673340987277690309951520),(1721,96718677800160054364004384),(1722,136345952133207),(1723,9298276025712023183453),(1724,9150404794861318774800),(1726,102816619585650),(1727,560827215586691381450293051325433711673376),(1728,1540287703315832914),(1729,1080969470195408960),(1730,96768164479022),(1731,14899290247),(1736,15101296856),(1737,37783396411922196894187582),(1738,136343804387383),(1740,9187577550176570228888),(1741,6715299469142836846608),(1742,1121528812326428817),(1743,842269349196734606),(1744,83567246254135),(1745,981863890114265169),(1747,139104933027954),(1749,8043645190834743615543),(1750,76473782548146221928120477),(1751,614090803520930393326292025372),(1752,9664602193),(1754,16980385979),(1758,1121528813870227632),(1761,569520126145240954462455267481),(1762,9298140877039728304144),(1765,1499200),(1767,85766269542459),(1768,1932092624492707862),(1769,9597706286),(1770,79169199677487),(1772,13023964301730452537376),(1773,105562780868657),(1774,1121520017173307600),(1776,127006479409215),(1777,132506252435609),(1778,14429692051),(1782,1121528813869989969),(1783,5132068666238899890115452327952409),(1785,12987016787981569884185),(1786,37783396492987538264776733),(1787,136905372663977),(1788,8892267494516890919081),(1789,99516339658888),(1795,1121528812796190873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d418a85710bf1 0x1c341df84b9063a 0x5d433f88590e2a 0x30140f6841f0366) (w 0xa046e58a8b0ca2 0x143428782af0566 0x5b4284809b0066 0x15bc69c885882db)) (q (w 0x14240198a8b0c3a 0x5d604d816d17fa 0x115434681f30f19 0x6ce40081b504fa) (w 0x1bd41f68a2b0fa1 0x8de1e585210e1a 0x1f2c56980cb15e5 0x211438684b11002))) (q (q (w 0xf2c29082370e22 0x12e451d42379002 0x1bac06587830df2 0x1e043b6877107da) (w 0x19443cb82370eea 0x6cc0ba84b11002 0x14240198a8b0a1a 0x26c0b68bfd0a1e)) (q (w 0x34e20b6c5091032 0x7c20bac3bf134a 0x1f4440c87970196 0x26c545850d1002) (w 0x143c0b6848d02ea 0x82a0bac5090066 0x6ce48089a5004e 0xb145f681ed0f81)))) (q (q (q (w 0x2a2c0ba8dcb0366 0x5b424684490136 0x5b628480330a1e 0xc920bac3cb10b1) (w 0x216437d8b17076a 0x6ce6e58d2f0d2e 0x6cc3c880890ee9 0x22640c8a8b1b96)) (q (w 0x1f2c3f78be50f21 0x1d9c515876c8367 0xfb469781750df6 0x2a2c40c80890366) (w 0x77411a82af036a 0x26c019850d0a1e 0x2260b681fd0a12 0x200413e81f31459))) (q (q (w 0x112462c8aa91a62 0xcc287809b0a12 0x2a2c2e7881882eb 0x22cc5c38666836b) (w 0x6d440d880f0f32 0x2a2c2868d39055e 0x1f04284809b0066 0x1e720dac1750112)) (q (w 0x5542fa82a10dd6 0x12c468f87d11b56 0xf2c45941ed9452 0x1fbc3c687711262) (w 0x7b6545881903da 0x14340f6850f136d 0x7f4284809b0066 0x6d410a821b02ea))))) (q (q (q (q (w 0x20040b680890f82 0x26c6f080898a1e 0x26c0448bfb0fa2 0x5b604d8bfc8113) (w 0x2eec60c8d130011 0x19441a6830317ae 0x224110807d121a 0x19dc5d0878a82eb)) (q (w 0x160c3af836102ae 0x200462c87d11776 0x2fe18b80be836b 0x22411084b10369) (w 0x143c284809b0066 0x2fc18a8c190a1a 0x1424286865102ea 0x24340b680330136))) (q (q (w 0x5d604482210a1e 0x322a0a5ca8d0295 0x4b407d80f901ee 0x1eaa096c08900fa) (w 0xb2c3f888211412 0x5d409683170e6a 0x142428681fd0442 0x143c04480330136)) (q (w 0xb2c40c412d82da 0x2f5c00441758e6a 0x367c0aa81750606 0x143418b80bf00ee) (w 0x2fe03e85090a1e 0x57a0bac07d063d 0x6d637d88830a3a 0x1bec0da897902bd)))) (q (q (q (w 0x12c43f18ba10d72 0x57e18b880118b2 0xc320dacb8d043d 0x55c2868c5902be) (w 0x142418b807d03f2 0x2240968b5302ea 0x57e04d850f0066 0x57c03b8d9f181d)) (q (w 0x2fc5c68035036a 0x5b40968b5302ea 0x1f428780330136 0x92203bc0890432) (w 0xfb4135853512a6 0x90c3af873d1b56 0x1ee40a588010fa2 0x143404d803300ee))) (q (q (w 0x1b6205fc50f0a12 0x52c12180bf12a6 0x26c03b87b90fa2 0x1424019850f1002) (w 0xfb451587f0817f 0x52e6d582a1025b 0xe0a096c12d0fdd 0xc5c16d80ed0972)) (q (w 0x28141288c710936 0x11642278d311336 0x34bc38283ed0b0a 0x1b6412286970dae) (w 0x19dc065828b02b6 0x57e40087d10ebe 0x20244c48df3101d 0x1e5c0a5812d02be)))))) (q (q (q (q (q (w 0x1bec44187d1017e 0x143428486511a5e 0x1f0428788010066 0x2fe04d80770f72) (w 0x11540fe8ded1729 0x200440489890366 0x200462b8584825b 0x1ee440080cb025a)) (q (w 0x175c565412d8ade 0x1e2c68f83ed0486 0x142409680190f22 0x143c40080330a1a) (w 0x2fc04d80770f72 0x16f451540198fa2 0x1bec422880915a6 0x34bc3af85850db2))) (q (q (w 0x20043e880cb18b2 0x2fe25887b90f82 0x6405f80330f2d 0x1434284850f00ee) (w 0x55200cc0330136 0x359c2fc8bbb109a 0x28a416d81fd11c6 0x15641bf4077944e)) (q (w 0x1dc0a3881f093a 0x207c2ed8a34817f 0x12e403487150936 0x3240628353017e) (w 0x21141f68585162e 0x12e403b40bf8ebe 0x2fc404898913b2 0x2fe6f78c4480ef)))) (q (q (q (w 0x207c128892b10a9 0x1b5c05f81471036 0x2d7c40d40bf8d2e 0x2fc25c80690e2a) (w 0x34bc38286fb00ee 0x2fe5a5832480ef 0x12ec1aa83b50dc2 0x51c4ec88590cde)) (q (w 0xaa4409881f162e 0x1bec44180770562 0x1de62c8d2f0d2e 0x2162096cd77103d) (w 0x19fc5af8d7f077e 0xac44b38821028e 0x27620a5c75f108a 0x1dc0a5881f025a))) (q (q (w 0x20da03bc80118b2 0x2b2c2e785d7043a 0x51c37582930476 0x2a22096c3ed08aa) (w 0x51c42c83bf03a6 0x351a0a5c80908aa 0x4b440c415f844e 0x1dc0a5815302be)) (q (w 0x194428780330112 0x142404d80191b96 0x8c2096c2af0a1a 0x32dc0aa414b94f6) (w 0x7740a5856f045a 0x22400c8dcb00ee 0x143c284809b0066 0x52e09686510a1a))))) (q (q (q (q (w 0x15c40c87350b89 0x9d46cc831b0de2 0x2141498c771982 0x351c3308c9f02aa) (w 0x1dc09682af0296 0x26c01980891b96 0x64328850d0a12 0xf6a03bcbbb0a1e)) (q (w 0x143c3928caf0006 0x22403e801902e2 0x1f0403b87968033 0x2fb2019c0190066) (w 0x6604d80330032 0x2b2a019c2a30671 0x1b5c19b407787da 0x2d3c55540858d2e))) (q (q (w 0x130c5d8408994a2 0xcc4428a968137 0x52e2398a60825b 0x5b615184531621) (w 0x169a0bac2cd1369 0xb620d9c3d5041e 0x371428f41b59912 0x102423441ed8eee)) (q (w 0x1a5c0cf8b7483e3 0x2d1c543419f93e2 0x184a0f9c34f0696 0x1c44422882f0592) (w 0x87e0658d50843b 0x14ea113c4db0455 0x1932115c6210756 0x1bec11d843907d2)))) (q (q (q (w 0x188406582d90db2 0xec4067843a845b 0xf144cb84a1182a 0xb6438286fb0a2e) (w 0x8d61eb83ba8463 0xca0b5c16b0529 0x6e4351423785c6 0x92610d81f8848b)) (q (w 0x21da13ec8ff1145 0x18e441842818892 0x13c024811e8553 0x13e180824e8093) (w 0x93e5658d010b09 0x92206acbbb01a9 0x2cf450e424982d2 0x2a2425f8c508567))) (q (q (w 0xb0e40c88590e2a 0x184c30885dd1481 0xb1e1e0851e858b 0xc7212ecad704b9) (w 0x1c544418c5904aa 0x2762164c51105b2 0xb22165c51118b2 0x144427884b91332)) (q (w 0x31642108800859b 0xb240a2878104aa 0xb343fc80910faa 0x144427884b90f36) (w 0x264c141866a8593 0x1e443ce83ed0b0a 0x264c3fd42838842 0x1e5c0e482cb01a6))))))) (q (q (q (q (q (q (w 0xb2414187d10122 0x1a440086fb0e76 0x316438a82d91102 0x1c52034c4b90a22) (w 0xfec1a840d388ca 0x2a5430d857916ae 0x20220e4c5ed1962 0x20da141c9890a12)) (q (w 0x10dc2c484f914be 0xb6c2248bcf02c6 0x14240488bcb1002 0x272430c85d70bd6) (w 0xd0c62d818b0326 0x22244b583470452 0x2dc20b1c50f101a 0x58e0b1818b8a12))) (q (q (w 0x65630e819501d1 0xea455242c982c6 0xb403e80990126 0x58c1648485001a) (w 0x343418bc68127 0x59c43f89d68133 0x19440fc89351a52 0x59e0a781510a1e)) (q (w 0xb2e4e481cb1031 0x59c04080990bd2 0x316c0498b0d02ca 0x58c1648485001a) (w 0x24c0c982ca8127 0x24e0b182c9090a 0xb403e8167181d 0x8ac0c7402d829e)))) (q (q (q (w 0x272423f88a30326 0x143c32888c31b4e 0x1b404982c28133 0x2640ca84491902) (w 0x1b41614163801a 0x86c0c9861d0892 0x34049809902c6 0x325c3e040998a12)) (q (w 0x15f469989c882c7 0x63e28780990a12 0x143c32888ff1461 0x143c328827c832b) (w 0x9f6036867e8457 0x1c520c7c18f1061 0x12fc287880108aa 0x24c04c806d0f2e))) (q (q (w 0x142440c880d031e 0x26619981748127 0xab40ff82650ce9 0x2f9423186d9144e) (w 0x25820bac1470542 0x4e438d418f9322 0xb0e0a188b0855b 0x1c5442c84c11511)) (q (w 0x20d411b87e48593 0x8de41b87f70fa6 0x1b345c08d05144d 0x36ba165cc050cfe) (w 0x22dc3e842cd8592 0x193c44e81e919ee 0x2d7414242e5840a 0x20ec63086650fd2))))) (q (q (q (q (w 0xbbe19684b119a6 0xf240dd84130379 0xa7c17788bb188a 0x1bc6bc87d111d6) (w 0x2d7c13482e500d6 0x1b3416c88830c9e 0x6f619682cb0cfe 0x1ce03980710cd1)) (q (w 0xb4431280fb11dd 0xad43f282db05a6 0x2d1403981eb0332 0x22dc11d80a104ca) (w 0x20d4682828b050e 0x19dc0de87d31756 0xb2c327889d0ebe 0x1d8c4124073865a))) (q (q (w 0x6f6286880f0032 0x369c56f853b0949 0x99600c882283d7 0xb2e24d8513076d) (w 0x33c46b86ed1336 0x6d4440864f019a 0x112c228826506ae 0x1b4287880107da)) (q (w 0x2b140b042658fa2 0x15240c1855d0022 0x1c7c39485390a86 0xd5c37186e10d42) (w 0x1c8c37682cb070e 0x1d7c32781b511ae 0x112c22884531102 0x20040ee806d06ae)))) (q (q (q (w 0x1652008c2650a1e 0x140c1558161877e 0x140bd891f00d6 0x68c0d28c0b139e) (w 0x330413b8ad906ae 0x14fc29d85cd0882 0x196441841838ca2 0x7d461882131a72)) (q (w 0x72c13b8cc10306 0x14ec29384410b9a 0x142428686510126 0x200432786ed0a7e) (w 0xfa4417806d0a1e 0x143c40084530022 0x143c1f7401184ca 0xf24343882a8307))) (q (q (w 0x230c01c41b5877e 0x147c46181ca8427 0x19fc38681b50426 0x1b428680930892) (w 0x4441182650306 0xec37f40118f7e 0x266c23383bd0946 0x1efc22a81da8077)) (q (w 0x31a428788010022 0x6d65728a308023 0x24cc029838d0249 0x69402e807f01f2) (w 0x114c32f4053801a 0x3e603682d880bb 0x142a092c06d0d2d 0x1b45d941db8a0a)))))) (q (q (q (q (q (w 0x99619a82f68427 0x1c0028cd30105 0xa5e0b8829684ef 0xab2161c2a10585) (w 0x57410f42cb8542 0x138c29742d380da 0x7a216cc5091502 0x1b40f341e980da)) (q (w 0xb96036833c83cf 0xcda177c06d0675 0x1b414442f780da 0xa2e036828a8513) (w 0xa1a17dc06d0671 0x1b4146428780da 0xc060368714851b 0x1baa186c06d1325))) (q (q (w 0x1b436c431780da 0xcb6036885a863f 0x297a19ac06d10a9 0x1b43af433780da) (w 0xcee03688808673 0x1d8a19ec06d0c9d 0x1b442c434f80da 0xde603689b486c3)) (q (w 0x12da1bfc06d10a1 0x1b43a9438380da 0xe360368c4a8717 0xe4a1d4c06d1085) (w 0x1b42fb439380da 0xeb6036849c8757 0x173a1d7c06d1395 0x1b458843b180da)))) (q (q (q (w 0xe8603683a0876b 0x2ed21dbc06d1ae1 0x1b44cb43bd80da 0xf6e0368a2087af) (w 0x2fa21f0c06d1451 0x1b41d943ef80da 0xfee036865c8767 0x2b2a201c06d1505)) (q (w 0x1b4567440980da 0xfce03683f28827 0x2c1220fc06d1889 0x1b4513442380da) (w 0x10de0368dae885f 0x33e221ec06d1625 0x1b4494444180da 0x79603681e4889f))) (q (q (w 0x196a22ac06d16bd 0x1b45bc445980da 0x119e0368d9288c7 0x283a17cc06d05f1) (w 0x1b45c1446d80da 0x1226036868e88ff 0x125a246c06d1bdd 0x1b45ce449780da)) (q (w 0xc60368030893b 0x942251c06d173d 0x1b429e425180da 0x12de03689aa8967) (w 0x67a031c06d00c5 0x1b4096419f80da 0x5b6036816c825b 0x472019c06d0065))))) (q (q (q (q (w 0x1b46fa411d80da 0x132e036882c8987 0xe4226dc06d0b09 0x1b432c439180da) (w 0xf4603683d089bf 0x212167c06d059d 0x1b402c408580da 0x1086036842080b3)) (q (w 0x8b210fc06d043d 0x1b4118422d80da 0x93e036824e8463 0x34a034c06d00d1) (w 0x1b40e840d380da 0x266036809883a3 0xb220bac06d02e9 0x1b411b42c980da))) (q (q (w 0xb3603682cc846f 0x6f2039c06d00e5 0x1b403b41bd80da 0x72c0ca81b480db) (w 0xa2203bc53b0a1e 0x141c4cf41958476 0xa2628784aa836b 0x2bea255c5091a31)) (q (w 0x143c52144e38c42 0x7c60f88be289e3 0x2cba279c5091a7d 0x5441b744f98c4a) (w 0xade44882b686df 0x27ca272c4e51a6d 0x188c20345038a12 0x7f41d487f4880f)))) (q (q (q (w 0x1f8c6b9882e8a0b 0x141e41887d10fea 0x295c5ab450b8dae 0x3742289c8af10ce) (w 0x10f418f80f90b7a 0x2e1228bc2a70196 0x10415f45258006 0x293c31a4041857a)) (q (w 0x19c41a8452985ce 0x12241d4453d816e 0xb6c615448985e6 0x90c07682bd1a16) (w 0x6222a1c19911f6 0xb9466d826906da 0x626366870d05de 0xa6e2b7829b0eb5))) (q (q (w 0x19440e381cf05ad 0xc5453185f8838f 0x226c183896286db 0x19444398c490c8a) (w 0xc1e0b880870122 0x133a2a4c4b90741 0x223c18685db0782 0x13a415880d3071a)) (q (w 0x1d2438680d11026 0xe541bc44cf84fa 0x3e437783c10772 0x169c0e28188872b) (w 0x28943e041c58b52 0x15362af89f489d3 0x1dec09d8aa70f5d 0x4ee40c8797028a)))))))) (q (q (q (q (q (q (q (w 0x143c5b68bad031d 0x1fac153830c828b 0x56c0ac84dd0fd2 0x112435681e703d2) (w 0x14c4092826108d2 0x88c04781550a5e 0x5141a381fd0452 0x1ac04e80af036a)) (q (w 0x22fc2878875021e 0x1e5c04887d1113e 0x4ec64e84f10276 0x23c2788b3a811f) (w 0x11a42a687e2811f 0x25bc1ec89611b22 0x3b40838047185a 0x2d0436988f7028a))) (q (q (w 0x2443e8850f011e 0x143c55f40478276 0x23c64e813a811f 0x27615383aa811f) (w 0x4de3d781370ef5 0x1402023c797008e 0x1fac3f285e10bbe 0x31f403581e916a2)) (q (w 0x9f4399834703fa 0x242a0dac1250d5a 0x49433e82bf04e2 0xb6c0da843c8453) (w 0x5f411441b58686 0x243f481550016 0xc4c185830f036a 0x4bc1a180ed05b6)))) (q (q (q (w 0x25843ab81f3077e 0x143c224846f08e2 0x7c421f417d9bca 0x14c42708b4709ae) (w 0x11c6f2817d0a5a 0x2443e8850f011e 0xe2a047c13b0f2e 0x2744023413b99f6)) (q (w 0x37944204047811e 0x27d2047c50f19c6 0x175c42b864b05b6 0x5f622489cd087a) (w 0x1f043cb808f026d 0x11c3e08a25008e 0x143c0c7852c808f 0x143c564830c811f))) (q (q (w 0x6d623c8b1c831f 0x7c64a08d530b81 0xd1a015c02b02a9 0x2a60548155183a) (w 0x20c0aa89c71821 0x143c0978c7d0096 0x1824119864a83e7 0xc44472808b068a)) (q (w 0x22e28781f3029e 0x25c406c84eb19ad 0x33d4287812f0116 0x22045cb43008e) (w 0x22ac5e280d98152 0x4bc63e804b0116 0x22e0238cf50a1e 0x22c278847501b1))))) (q (q (q (q (w 0x4bc63e804b19ea 0x362045c0470a1e 0x13c409780d98096 0xd1a0f9c50f18fa) (w 0x7ce0f982338446 0x43a138c14f1495 0x141388759149a 0x4bc02581f307fa)) (q (w 0x7ce2878c7d0102 0xac060811b0685 0x143c097800503e6 0x36463e402b87ee) (w 0x25545fc889481b3 0x31f4025802b0012 0x143c023808b025e 0x11dc6c38b088057))) (q (q (w 0xd0c13c80e501c2 0x54463e850f068e 0xae015808b808e 0xd0c1a381cf01b1) (w 0x1f0206cc50f025e 0x22c06c40e5978e 0x2c3c52c4047808e 0x11cc478408b8a1e)) (q (w 0x6ac1a140d98a1e 0x143c045812e8237 0xac0238a1518fa 0x2082015c50f18fa) (w 0x2852023c7830292 0x11c3fd408b8a1e 0x3640158b24808f 0x143c097801500f2)))) (q (q (q (w 0x11cc6fd8b0c81b3 0x1e401580d901d2 0x2b0c22340d9802a 0x205a0d5c50f0ad6) (w 0x5263f987790292 0x36628780d90265 0x1e5c3fa81430ef5 0x36606c802b09e2)) (q (w 0x73e06c889f17e1 0x27d20f9c02b1871 0x7cc40c427191d2 0x25c0c8803483e7) (w 0x3643a24035812a 0x25e1d1851a812b 0x2562878b270129 0x50c3ec419183e6))) (q (q (w 0xac21241f38ede 0x2be057814a857f 0x31f4097804b021e 0x73c2878095057e) (w 0xfe4530404b8322 0x11cc04ac0d9185e 0x43e28784730a62 0x14ba0a5c50f0a61)) (q (w 0x1fea15fc50f08d2 0x4e43f787f90276 0xac6f288e90f5e 0xafc004847105b2) (w 0x43c3cb80d90296 0xf644b080948057 0x12c0c881cf0056 0x25844b98a608057)))))) (q (q (q (q (q (w 0x64428783d9185e 0x16c01a40958096 0x300c298846f12c2 0x25403a80d90a1e) (w 0xae0c8804b0056 0x1f0201ac50f1bb9 0x143c54d404b8442 0x255406c80090056)) (q (w 0xec43cc402b8056 0x187443c844916de 0xd4c2b5405b8056 0xec403ac3bb0892) (w 0x1bbc01587f11b06 0x3ec4e0409581f2 0x230403e876481b3 0x326406c80091842))) (q (q (w 0x120c09740d981f6 0x4ee5f18a94821f 0x1012087c893021d 0x208c1a789cf01c6) (w 0x247c40681730a76 0x19443b285250022 0x290c03c8a910052 0x3640878003000a)) (q (w 0x2dc43a781410f5e 0xac40085110fea 0x32b206cca4700f3 0x1e406c898700be) (w 0x296052888680bf 0x12e40528449066d 0x2ec415811f0252 0x260419f8155045e)))) (q (q (q (w 0x17c03c80d9130e 0x2dc07b811e814b 0x17e06c805f014a 0xe4052c3371055) (w 0x317c54889c71526 0xac03c805f0a22 0x55c57c83ac80bf 0x38e1a1807881b3)) (q (w 0xf5428d8a910071 0xc3c0aa88891056 0x3e444180e30616 0x17c3bd8079138e) (w 0x64c575863880bf 0xd1c1a1849105b6 0x11242298515105e 0x20044e3883100be))) (q (q (w 0x1e4015833b116a 0x38e286842680bf 0x38c40684c10149 0x17c3d7813f0ef6) (w 0x4fc3bd80791526 0x187a052c05f0f5e 0xbe40aa855904f6 0x7f411183431056)) (q (w 0x20bc1a389c51526 0x294224851908a6 0x17c3d7813f0ef6 0x17e015880100f2) (w 0x29640684c106f2 0xf24294872f1341 0x3c4260839f1062 0x14442d5894b0fc6))))) (q (q (q (q (w 0xe4c20680e3101a 0x1d4438286bf1072 0xda413e80f90676 0x1f8c078805f014a) (w 0x203428885ab1296 0x16ac38087af01c6 0x1ebc26083010a22 0x38c2d5880d0e02)) (q (w 0xec2071c05f0a22 0xd8207bc82b00be 0x38c3bd805f0796 0x43e45c834681c7) (w 0x29840978b6510dd 0x114c400850f18fa 0x38c224810f105e 0x10ec1b2852081c7))) (q (q (w 0x43e2648d1119be 0xc00f8b65123d 0xc1ff8ca08007 0x112462f86530c56) (w 0x314c07b80e30a22 0xd8456083ac8007 0x1aec0ca85d0803f 0x14743a587190bae)) (q (w 0xe286800281ef 0x203402f831701bd 0x47e001805f0762 0xc4c58e8341189d) (w 0x29426f87af1062 0x20bc406805f0792 0x1e5c2328c531056 0xc08f844901c6)))) (q (q (q (w 0xadc49f89a48007 0x208c3bd882b077e 0x100c23f83b106c2 0x14444008c5f0196) (w 0x1e5c04887d100be 0x241208fc00301c6 0x37a094c11f0a1e 0x35c00083b11642)) (q (w 0x2e8414680c70186 0xdd40ae8b390486 0x1f4402f853b1046 0x47c07187970122) (w 0x9f438681290fc6 0xc3e081250d76 0x2d6c5dd89ae81af 0x280a094c0911122))) (q (q (w 0xffc38780090212 0x20ac66d83c90892 0x1c3437780d70252 0xc02f827d01f2) (w 0x20aa06bc11f0a1e 0xc040dd84491bee 0x42613e870d00be 0x117c06f8a550731)) (q (w 0xc040dd83690892 0x29143d784c1014a 0x203413e87510e1a 0x17c071879701ae) (w 0x8940ea8d0881bf 0xf2c41581550ef6 0x2940dd8109077e 0x203413e870d0982))))))) (q (q (q (q (q (q (w 0x37c02f80e301ae 0xf2c03a847e814b 0x1ebc12a877b00de 0x47c07c86ef014a) (w 0xc3e080e30f2e 0x29618b883080eb 0x20bc232805f138e 0x1ebc071879700ea)) (q (w 0x35c548880c81af 0x130418040d78f5e 0x20bc232805f101a 0x38c3cb80d700ea) (w 0x3bc0ce82c081bf 0x253c25987e305b6 0x20c435f80010c46 0xdac2eb84b9098e))) (q (q (w 0xeb418083af0676 0x17c06f838d087a 0x119415380030f82 0x31c06b8075105e) (w 0x1e5c04887d10186 0x26bc406400381c6 0x119418080d70982 0x38c3cb8075105e)) (q (w 0x34c41740c380be 0x17c071879700ea 0x44c08a8938818f 0x1ad434486bf01ba) (w 0x12ca069c92d0d72 0x188c06987e305fe 0x1304266880d1062 0x35c00180c3018e)))) (q (q (q (w 0x1d441782a708ca 0x2443e880e30f2e 0x1894558400380be 0x12f45718ba08187) (w 0x188c312880d0fc6 0x17742ec88310c8e 0x118409286bb0bae 0x14da063c4b908ba)) (q (w 0xbd40538ba10a82 0x1b8439084c7097a 0x29e0a686750dca 0x29c11f8a530b85) (w 0x31c307818705da 0xcec39d827d0e92 0x118422481250d76 0x143c00187f508ba))) (q (q (w 0x6fc16d84531002 0x168c2da882a814f 0xefc0fe860f0ab2 0x29bc4848cd6818f) (w 0x335441186470b22 0x16ec3f185450c4a 0x1aec5dd886d1742 0x1fd419c8723024a)) (q (w 0x114c400850f0006 0x176441886050bae 0x5fc1e0849c81a7 0x177404c882b01a6) (w 0x29c1bc80c70c0a 0x1fd4227842f05b6 0x1b3413f800308ba 0x266301827d0e92))))) (q (q (q (q (w 0x84a053cc5d055d 0x142405340c785c6 0xbec0df82c4814f 0x209c15883b505ca) (w 0xd3c1aa8bdd102e 0xab426740d3962e 0x204c3ee87ef0562 0x3e437d80d31012)) (q (w 0x6413e87490d9a 0x1e5206bc50f1002 0x32c06b80910f92 0x1bec053801913c2) (w 0x35e287880101f2 0x2f740a3834f102d 0x143c1418019162e 0x2c5440940dd814e))) (q (q (w 0x2443e880cb0a2e 0x29c40080d701ba 0x35e28780f90df6 0xc041588549100d) (w 0x1ffc3fe87ed062e 0x37e2878651100a 0x34a077c0a713c1 0x1d2436680f90df6)) (q (w 0x24406f801904fa 0x2052069c0a70a1e 0x1fbc2ec8069091a 0x34c56988091026) (w 0x29c328809101be 0x1a6287827d0e92 0x34e3e5834f0f9d 0x6406980cb01dd)))) (q (q (q (w 0x1bec05380691002 0x1f42034c50f01f2 0x3740488c1b0842 0x1bec06b80691002) (w 0x1a628780a701f2 0x194406bc5490601 0x1a6286806881bb 0x18ea06fc3bf096d)) (q (w 0x376465340ef85be 0x20bc1588dca8213 0x44c06e8dca8227 0x225a089c0a7105e) (w 0xe5c20c83c5030e 0xeb419a81bf04de 0xf84217830106c2 0x20bc08983b70562))) (q (q (w 0x37a089c091014e 0x10ba06fc4a304fa 0xac418083350c62 0x20642868112822b) (w 0x372c0a388188227 0xed441b41138226 0x37e08a80dd01be 0x20ec53289c70f69)) (q (w 0x204c3fc83170602 0xcb43e84115814e 0x29e4544411f84ce 0x18bc18b83b7063a) (w 0x1b843a1811f0bca 0xcd42ac836b0832 0xefc4418359075a 0xc041b080f9072e)))))) (q (q (q (q (q (w 0x44c4008069014e 0x2b8a08ac1150a1e 0x353c145890306ca 0x1f543f484bb0196) (w 0x10bc06f81bf1026 0x1b3435d839b07c2 0x49408a83970df6 0xc041b080f904fa)) (q (w 0x143c0898801014e 0x1c341f4895a822b 0x3de328851d01ee 0x200405380df105d) (w 0x37e089839b0a1e 0x12fc3fa8c1b1061 0x32c41782a701ee 0x200403480a70fa2))) (q (q (w 0x37c08a850f0226 0x2872034c819101a 0x3de15980df860a 0x206402f850d00d1) (w 0x310a034c7970a12 0x22bc4338c7914ae 0x44e034850f0ca2 0x57c554837d07c9)) (q (w 0x456034850f03a6 0x47e28786510a25 0x43e08071017d 0x15c37086e3195e) (w 0x371439a83c1078a 0x49423f830106c2 0x132c40b40718a12 0x15e4245840b00e2)))) (q (q (q (w 0x30d430d8d990636 0x1564660827304ea 0xa5465b829302ae 0x19444f080c50192) (w 0x1bec130815302a2 0x1a4125850901f2 0x1c6053850f055e 0x1c43f78bdd162d)) (q (w 0x6407c86fb055e 0x2782038c50f014e 0x1c440080d30196 0x6405380f90df6) (w 0x208a038c50d0a1e 0x164c01c40bf869e 0x29a46ce85b302aa 0xd843ba83bf1512))) (q (q (w 0x2fc404847f0602 0xabc2848069014e 0xe628680710032 0x12e426084e30f5d) (w 0x8b2038c0a70602 0x1c43f887cd0542 0x1c60348039014e 0x1f5c3e080cb02e9)) (q (w 0xd8418b83b709de 0x2fe03480a70762 0xa8421c8aff063d 0x1bec3f887cd0196) (w 0x1c405f40c581f2 0x17b408980c50a7e 0x142401c82af00d2 0x7f44d24071814e))))) (q (q (q (q (w 0x2f9440780bf877e 0x20243e583b106c2 0x29c08980710fde 0x1c6284803900d2) (w 0x143c6d38d9915bd 0x29c18b883100d2 0x24c0aa85091032 0x32601c807100d2)) (q (w 0x202408a83b1101d 0x142403881550192 0xe403480a70126 0x7ac03440718a1a) (w 0x29605380a48193 0x13141e283490145 0xd8445286ed14fa 0xd5c19c833d0602))) (q (q (w 0x1ff440588150147 0x324053850f014a 0x24c08f815500e2 0x14343df803900d2) (w 0x143c54c81c8814b 0x44e58f86510bda 0x360c1c882cf1511 0x12e427180c30226)) (q (w 0x17b4053830106c2 0x32c20140c380d2 0x200441487d70227 0x28c40541158a1e) (w 0x30c051c115062e 0x14242878801014e 0x30e01c8071014a 0x17b406180c51011)))) (q (q (q (w 0xe42878801014e 0x30e052850900d2 0x200405380c90145 0x30c0aa8071014a) (w 0xe403480930a1e 0x205c08987cc8073 0x1c405385090072 0x143428780a51002)) (q (w 0x1d403440398316 0x278201cc8190072 0x34c19c80cb114a 0x1e5c284803880d3) (w 0x1c619781848073 0xfc203ac2db13bd 0x3fc02740a380c2 0x60c2b4861a809f))) (q (q (w 0x594400834f0892 0x203401c850f001a 0x4ac02a84fa814b 0x75c0048b55199a) (w 0x2f9c5b981cd03b2 0x15601c800d1402 0x118c1ab85d712f9 0xa4c14a823b02ae)) (q (w 0x200441180a500aa 0x1c3401c800d10c2 0x143c19c872304fa 0x15640c80190a1a) (w 0x29e1b0834f1b45 0x1f46668221079d 0xd841df80a70187 0xe400688230022))))))))) (q (q (q (q (q (q (q (q (w 0x143c02a88010032 0x32610d8df8818b 0xd82062c50d0189 0x7342d983bf0022) (w 0x3140a782151b86 0x15400c8039001a 0x324c1bb40c59032 0x29c1df807d0442)) (q (w 0x441a6882306c2 0x143c40086510a1a 0x31402a8039001a 0x19ea02ac8190032) (w 0x11246ba829304be 0x29e28788010072 0x29c062c3b10379 0x208c40080a502a6))) (q (q (w 0x30fa052c50f0a1a 0x29466881530d52 0x15401c800d0ca2 0x31200cc8190032) (w 0x6440080550022 0x206403c88190a1e 0x13b403884ae8033 0xcec35f827d0d9a)) (q (w 0x62052cc6100ab 0x38c40c40198a12 0x142400c8039014f 0x5c412682908033) (w 0x6402240c58032 0x17b429d822a808b 0xc5401740d3915e 0x2a94075402f8032)))) (q (q (q (w 0xe456f8bb714c6 0x25240aa40e38032 0x5c40628165052e 0xefc06140eb8032) (w 0xe4006806307e6 0x30e0a9850f1002 0x20bc4bc8dcf0259 0x20043fa87d10fc6)) (q (w 0xe400680eb0a1e 0x1e440c40ff9032 0x34a419040ff81fe 0x2bec1e58dc500fa) (w 0xc041b084b9077e 0x44e01c80190ca2 0x87436b8a4105c9 0x4b4151871905be))) (q (q (w 0x20bc3e887e30a3a 0xdb425c83630fea 0x9842cf853f15f6 0x143c400801101fe) (w 0x34328801901d6 0xa8c08441158072 0x20c43e887e3101a 0x4408a87f5105e)) (q (w 0x206401c800d01d6 0x269c07a876e8213 0x1e408440f58796 0xdbc00e41099032) (w 0x245200ec50f0436 0x2469480b700fa 0x740aa83a51402 0xe400680ff0212))))) (q (q (q (q (w 0x1e940b687b0803b 0x3fe3e882c9083e 0x19442f884a50c8d 0x8da084c019082e) (w 0x1f441db841f02da 0x37208ac1250dae 0xd8408a8d830546 0x143c40087d1083e)) (q (w 0x3400e8b870022 0x14c004401d8072 0x24340aa8d2916a6 0xe4006821900fa) (w 0x206403c801c81bb 0x1e600c86c8803b 0x286403e817b16ed 0x54401c800d161a))) (q (q (w 0x44089411f80f2 0x3d4118411380f2 0x119c27e8d81019e 0x11c1d18a9d0cde) (w 0x1bec3868149155a 0x11e1c0827d01f2 0xe400681130fa2 0x44287801d1002)) (q (w 0x30c0e840f580f2 0x1b5c03c8011023e 0x2082061c01d024a 0x1fc445d87df0d96) (w 0x7f411080c301ea 0x42409285810dae 0x5440a980790a76 0x30e00e8039001a)))) (q (q (q (w 0x320c043825702dd 0x5545008be716e6 0x21e00c865102ca 0xefc5508b0d00c5) (w 0x2f9c2f781550192 0x21c05e850f1002 0x7429d8039001a 0xaa2064c0c30032)) (q (w 0x175c064873511d2 0x9f43a88087017a 0xe400680190a76 0x742064c0c3003a) (w 0x2f9c586815502ca 0x1b5c0cc8821199a 0x1eac0928b0b090e 0x3243f888090fbe))) (q (q (w 0xe400680190ca2 0x325a064c0c3003a 0x2405b80e1031a 0x86c0b3808100fe) (w 0x645f3815502ca 0x94a05bc039001a 0x96c05680ab0856 0x21c05e8c830c02)) (q (w 0x30c06480b70a76 0xe400680190ca2 0x4743da4087803a 0x21940988141050a) (w 0x2ae1de80ff04da 0x205c40f86a71035 0x2b619c80ab0e46 0x7440080ab1031)))))) (q (q (q (q (q (w 0x1e400880870a1e 0xe401480e08157 0x15c09d80488053 0x34a40148b590012) (w 0x200408a804700fa 0x2ac01787d10176 0x7401c800d0032 0x1e400880870a1e)) (q (w 0x206c45d83aa8053 0x440148817103e 0xa6043801d00f2 0x28f43fc82630f69) (w 0x200451f8bb908a6 0x10dc0a082cc805f 0x12e413683190bae 0x143c328802f077a))) (q (q (w 0x11e014801d010e 0xb84429891b0995 0x206c3d582a50ab6 0x1fc440b87df103e) (w 0x12600e8087008e 0x206a016c90d0059 0x11c40b881f06fe 0x2b429a80bd0bae)) (q (w 0x200400c80490022 0xa4043850f003a 0x206401783bc808f 0x21c28780470e6a) (w 0x21844468008805f 0x36041ab8494808f 0x6401680388093 0x5240248aac805b)))) (q (q (q (w 0x9f43868d3906c2 0x12607c86fb0dde 0x59c0aa807b121d 0x12403e890d1a52) (w 0x1ec46740578022 0x12403e890d0302 0x340b281550306 0x21c287801d1002)) (q (w 0x15c01c802f0052 0x74400800d0032 0xbc01480870a1e 0x1f46b4402f8072) (w 0x1ccc0ab839d0eee 0x206c2ad827d0996 0xbc3f88817103e 0x3400e80870052))) (q (q (w 0x7601c80a70072 0x1f448f8b7d1381 0x8ac2a58c970472 0x22bc2f680450c32) (w 0xe4006801902a6 0x1ac43df4029803a 0x175c586873511d2 0x2a9401389ed0a7a)) (q (w 0x2346de807d0b26 0x148c2d880110012 0x28041d281d3042a 0xe4006856f01d6) (w 0x74049802902aa 0x441de40278032 0x38c5788307005f 0x346d38adf0972))))) (q (q (q (q (w 0x24c01481550072 0x15e0138019003a 0x4403cc7350779 0xe40068b87010f) (w 0xd82046c057004e 0x72c04680dd1a72 0x4400c802900ae 0x7401c800d170e)) (q (w 0x422013c819004e 0x552014c0270a76 0x74049802903d6 0x72014c0270032) (w 0x15e013801901a6 0x582023c019008d 0x4405e83610bd6 0x85429d81cb008e))) (q (q (w 0x9c01c800d1402 0x24c02b81550052 0x1412046c019003a 0x1fc0d281f700ee) (w 0x55401c800d008e 0x6400e809300ae 0xbc01488e9004e 0xa604680290e6a)) (q (w 0xe40068053008d 0x74049805702aa 0x7e2017c0290032 0x1f4486807b0836) (w 0xa401780110092 0x3402b8155011a 0x24c28788010072 0x20640138019003a)))) (q (q (q (w 0x55413c8914804f 0xd1c50c83430422 0x24c01385ab0ec2 0xe40068019003a) (w 0x17c425484f8803b 0x9e00c850f0606 0x20bc3e888ef0259 0x308443f40298fea)) (q (w 0x1f4666822116a6 0x7401c800d161a 0x9c39a8028805f 0x143c400801d02a2) (w 0xbc01c800d01d6 0x2404214820a8053 0x333450880e901c2 0x5541d281a3042a))) (q (q (w 0xe4006801d0a1e 0x331c0408af6805f 0xbc124821b11c2 0x342878029005f) (w 0x9c04340298072 0xe40068151018a 0x14ca013c029003a 0x68c09180090206)) (q (w 0x1944354801902aa 0x2c3469c8062808f 0x9c0238219055e 0x7401c800d0052) (w 0x640a880f6804f 0x34287802e8053 0x1724612402f8072 0x12600c88a70612))))))) (q (q (q (q (q (q (w 0x9f41b0870d012d 0x34e42c180110092 0x53c10c816914f6 0x3ec014802f008e) (w 0xe4006850f004e 0x369c2cb4027803a 0xc02014c0190126 0x114573873503de)) (q (w 0x1e2017c01d0032 0xbc0aa802917a2 0x6404986510022 0x740068027170e) (w 0x2d5c45740298072 0x143c328877f009e 0x3ec50e402f8032 0xa40178155060a))) (q (q (w 0x3400c80270126 0xa22013c01d0072 0x2b82014c0190a76 0x1a744bf402f8032) (w 0x11600c8d7d17aa 0x2d640fd80171225 0x7d40e381030256 0xe40aa81a3008a)) (q (w 0x5e32880290d52 0x440168b0d07e5 0x5c32886a9005e 0x3400e80270052) (w 0x40464140118072 0x37c0aa401784b2 0x5c004402d8032 0xb4049853b1a1a)))) (q (q (q (w 0x4401480fb0d52 0x3400c8651004e 0x6b440c801d0072 0x3601c800d003a) (w 0x162008c50b0249 0x143400640178bce 0x66468800d8a12 0x182200bc17f002d)) (q (w 0x34531864706da 0x1741b582c4803b 0xa8c4048bb91a96 0xcc418f40279026) (w 0x16a2014c24313ea 0x147a016c3c90312 0xb2017c3c10992 0xb636680ef0e66))) (q (q (w 0x27e201cccdf1641 0x1354028840712d2 0x20c2022c00d0c46 0x34393404798c2) (w 0x1b8426382c68093 0x13e175814d0cea 0x70a029c099003d 0xec40dd888f08ba)) (q (w 0x16a441540578792 0x3464a405985fa 0x18e22483a080bb 0x1faa03bc7030e15) (w 0x1e63b7878b19a6 0x194a03dc20d05c9 0xd9c01f407f801a 0x1ee14f807a807f))))) (q (q (q (q (w 0xa6a040c0b90b65 0x13646d6408783fa 0x23631182db11da 0x13b2049ccdf0601) (w 0x1544184087810e 0x1ccc0e283a880ab 0xc40c409784fa 0x11141fa835a8007)) (q (w 0x251a04cc00d0886 0x115c39740a78bd6 0x17e02f88188157 0x34297898507cd) (w 0x2de1538612815b 0x1f7205cc3e31471 0x1fa205dc7e1177e 0x2f60ae878b043e))) (q (q (w 0x1dba05cc00d0171 0x1fa2061c7e107ba 0x1f843f2878b013a 0xd0c03a812e813b) (w 0x28c1354075801a 0x2ae22680aa8147 0xf240dd83570dcd 0x46a062c4510896)) (q (w 0x3465d40c9801a 0x1c8468a818e81a7 0xb9c1f488010a6e 0x125c335806d0b82) (w 0x1cf4121853f0bb2 0x1cc463e406d8672 0x7a206ec00d025e 0x1eb4037820702ba)))) (q (q (q (w 0x149a06fc7b10ed2 0x1fa2058c8d30162 0x111a05bc78b016e 0x3429740e3801a) (w 0x3be006813281d7 0x4ba07ac00d0269 0x3446040f7801a 0x406006848e81ff)) (q (w 0x2c62084c00d036d 0x345e24113801a 0x46e0068a42822b 0x30b208ec00d1811) (w 0x34542411f801a 0x4ae0068bf88253 0x2c1a096c00d10d5 0x34478412f801a))) (q (q (w 0x436006810c8263 0x32d2099c00d1a59 0x3442e4135801a 0x4fe00683de8277) (w 0x34da0a0c00d19c5 0x344ee4147801a 0x36e00680da8293 0xc20a5c00d09c9)) (q (w 0x340734031801a 0x3740548bf0801b 0x1f9466980c28153 0x39e22d85168187) (w 0x37405488ab04ed 0x30a054ccf518fa 0x200452e87c100ea 0x11467a85030152)))))) (q (q (q (q (q (w 0x2740be882e8187 0x2b4224809d874e 0x51406187971b22 0x1f8a056c37b05b2) (w 0xf443d7414f80ea 0x26ec6c8872d0972 0x20341f687950892 0x11406180ad1002)) (q (w 0x2b604880f90df6 0x1e5c224809d12c1 0x11a40548d9101d6 0x2b44f586210b5a) (w 0x1ab419483b2813b 0x1f044a880a9824a 0x1e5a056ccd314ba 0xd5c061c82f1a9a))) (q (q (w 0x2004056882302a7 0xc07c86fb013a 0x2b658d8d90813b 0x57e01a8471028a) (w 0x1d43c580cb0175 0x1bec473815f1002 0x27400c804501f2 0xdcc1f3409d8006)) (q (w 0x11cc5038d250ad6 0x34c08a80088177 0x5860ae80a882bf 0x208c082815f0f82) (w 0x53c1ba415f83b6 0x20020b2c0910a76 0x3e437d816502a6 0x29820afc82302be)))) (q (q (q (w 0x2fc4047865712e2 0x2032047c0bb08e6 0x1f8c41788311a92 0x1dc4f240bb9002) (w 0xf0c1e683570c0e 0x20ac41882fd0ef6 0x9f45128733105e 0x23c40083390e46)) (q (w 0x1f0417e89fe80ef 0x1cf439180bb00ee 0x23c400815f0672 0xf9c69240779046) (w 0x7f402c40bb940e 0xefc13e8733068e 0x57c0a7846901d6 0x3e437d815280b3))) (q (q (w 0x208c03b80591002 0x11b202cc09d0006 0xd203bc0ed00de 0x364201ac471015a) (w 0x26ba056c47108d2 0x8cc0aa40eb829e 0x15fc3f180750382 0x3ac09f89c5023e)) (q (w 0x1ebc38b880c82a7 0x70444a415f9062 0x316c643811f0afe 0x54c0a781610f82) (w 0x27402c882301d6 0x1ac07740598006 0x1f041a381fd12da 0x24409286ad18a6))))) (q (q (q (q (w 0x3740578bf0813b 0x16604e8058815f 0x1b7431c83eb16c5 0x14e41748b35047a) (w 0x20c43d7880d02be 0x1f8c41180750d8a 0x200433e87510e46 0x9f419c87050f82)) (q (w 0x3e46298849024a 0x51c26984b909ea 0x1d644886030296 0x32204ec5631335) (w 0x7740bb40c98a86 0x20e0ee808281bb 0x1f02075c1dd035d 0x7740bc407d80fa))) (q (q (w 0x5860ee874c82a7 0x1f020b2c1dd1495 0x25243e04115822a 0x5a665287c082cf) (w 0x1f020b6c1dd19d1 0x7745ad416f9152 0x5ce62387c082e3 0x1f020bac1dd0e8d)) (q (w 0x774086417783ea 0x5e65f787c0821b 0x1f0209ac1350f81 0x774211417d9a1a) (w 0x60e0ee897682ff 0x1f020c2cb590f81 0x12ac3e041418282 0x6260ee84a6830f)))) (q (q (q (w 0x1f020c5cced0f81 0x321c3e041238246 0x34e06987c0831b 0x93a0c7c02b1001) (w 0x218c0aa419187da 0x6c410b81230012 0x5be274816f068e 0x7c40cd82e70579)) (q (w 0x1aec33e873d053a 0x90c0928339061a 0x15d4574861a8327 0x353450b821e832b) (w 0x1fa43c58c4d016e 0x87c1a980d8816f 0x4de09b879681b3 0x154a0cec06b08d9))) (q (q (w 0x36420a7c003029e 0xfec18684b90892 0x34c09180088347 0x176421981928247) (w 0x20c43bd8c550cd6 0x48c24f882f1056 0x41404781db1002 0xce439e80f90dde)) (q (w 0x2922091c2430a7e 0x68c207860f0166 0x1ebc3cb89230986 0x1d2419d81230a9e) (w 0x90c335882b04fa 0x20c42ec83390e7a 0x1b440640b3905e 0x32441788310166)))))))) (q (q (q (q (q (q (w 0x1640a781250cfa 0xa059c7e30006 0x24ea064c0b3153e 0x8d40cc85a903fa) (w 0xba41f5890b1492 0x8f459a89a101e2 0x57c68187af0482 0x1ccc0478801031a)) (q (w 0x1c14377827d0ea2 0x1f8c092867d01f2 0x20c4064880d105e 0x13a43bd83cd029e) (w 0x5ba091c82b0006 0x2d404e416f8282 0x45c01189950942 0x9040fe80f105d2))) (q (q (w 0x340c1a387af026e 0xf34091879702be 0x20ac40688310ef6 0x1ccc3458685105e) (w 0x19f407c870504fa 0x3243f1814f024a 0x8e02c816f09d2 0x1d441eb82b90c71)) (q (w 0x12645a8409d84fa 0x3054599809d0c66 0x79c1dc85a70ac6 0x81c03783cd05f2) (w 0x2a43bd815b02b2 0x3e4377827d0e66 0x27641581250d5a 0xd7c09d80dd0aa9)))) (q (q (q (w 0x27408d89c5025e 0xc048808f1002 0x20bc01180590fc6 0x53c41880c9101a) (w 0x26cc06c8d4c811f 0x1aec07c86fb1002 0x2d4204ec797024a 0xd0c5f882db01da)) (q (w 0x8c3f188bf0152 0x20bc0478923013a 0x2682011c00300b2 0x15943d78d031666) (w 0xeb421e80230ac6 0x2742348d910892 0x20c404787971246 0x1d44417882b101a))) (q (q (w 0x1640a7800304fa 0x8e06480b30fc6 0xdc2047c4690b0d 0x2ac2b383c7004a) (w 0xe1c2c686db0e5e 0x14a425083eb0712 0x8f40788b351342 0x57c3d7877b0482)) (q (w 0x2004417880d1062 0x52405c84b9015e 0x1d4419c8de300ba 0x19f407c870504fa) (w 0xc011859f024a 0xc32012c7e3029e 0x112441788311246 0x1a0426889af1b22))))) (q (q (q (q (w 0x1640a780030046 0x23c04e40a9804a 0x2034418892300da 0x1f8c01280a9105e) (w 0xc0a7802300b2 0x1e5c06581908047 0x20043f18243101a 0x239c00c8045006a)) (q (w 0x9601180030baa 0xba454f89cd13e9 0x1f8c01288310f5e 0x1fa02cc0030a9e) (w 0x1b602c80250c5a 0x1ebc43a80f10339 0x20343f184e9027e 0x23e00180590046))) (q (q (w 0x90403583eb0469 0x340c0af8875166a 0x1bbc400880d0f5e 0x49433e80f90e0a) (w 0x1dc64e40a98006 0x1dec1e680a9031a 0x20ac03680ad011e 0x1f8c0018023004a)) (q (w 0x2b6c0a3402580b2 0x1d444880598d02 0x1f440118003004a 0x4ac00440238122) (w 0x1b612a8a3e804b 0xaec07a806b0655 0x7fc042407581da 0xa2c050824705e2)))) (q (q (q (w 0x1aec2b085e110da 0x4941d6830d066a 0x1de15187e102ba 0xa2c06780750451) (w 0x49435d815d10da 0x1d615180850402 0x18a047c12b1619 0x126a031c72d09ce)) (q (w 0x115c21a899b1386 0x1dc3ee805d089a 0x1de06787eb0f16 0x80c06d83e30ef1) (w 0xf8c06d40a983fa 0x186c2d28a608157 0x11040678382815b 0xad4057c15d051a))) (q (q (w 0x217c01e82448167 0x104205ac7e10e6e 0x2d412182df015e 0x48403d845504d2) (w 0x1ab413e86cd040a 0xce439e81250d76 0x2d623c80ac815f 0x6e40d080a10d49)) (q (w 0xa1c145803d001e 0x57439b885f1742 0x2e8416e8d56807b 0xf43f0824305be) (w 0x942050c20504a2 0x19a201ec205007a 0x1cdc220828d001e 0x66c208867302ba)))))) (q (q (q (q (w 0xa7c14c8041057a 0x63c10280a10662 0x1564575400f8486 0xd4c1f485470812) (w 0xce4391856b14c2 0x57440080a188f2 0x20a4057879d0173 0x1b343018c61140a)) (q (w 0x3da064c24304fa 0x10433440d981da 0x7941468441019e 0x360c26f87ee81e3) (w 0xa0418b41178ff6 0x48e13e8751097e 0x217c134829f0165 0x1aec35683a907c2))) (q (q (w 0x45401240b3824a 0x33c00080388257 0x84a000c02f0882 0x504095403991d2) (w 0x4be10783e08257 0x2e8416f82dd002d 0x49435d842f07c2 0x5a425640178486)) (q (w 0x1edc09e8782826f 0x51e5c887a88277 0x1b5c0c581fd05ed 0xccc0f183228293) (w 0x3dc076885311f6 0xc7c35d80cd1742 0x53e121818f024a 0x1aec33e80f30d95)))) (q (q (q (w 0xa32079c2e30dae 0x18720acc0cf02b6 0x279a0afcaa5032a 0x1fc20b7c5771546) (w 0xa640334117822e 0x19e22a812100f6 0x1fac18b84491551 0xfc371407b8fba)) (q (w 0x8c3fa403f8dd2 0x208a02ac0550317 0x2064415882f00ae 0x18bc13e87330e1a) (w 0x314056880080af 0x20ac4118cdb0892 0x1bbc13e870d1032 0x124c19c873d01f2))) (q (q (w 0x15e3f1824300ae 0x2034131812b0f5d 0x15c3fa88191056 0x9c202bc7e30046) (w 0x31601180ed01fa 0x15e3f1805700a9 0x3944df811b0011 0x1202069c0d3020a)) (w 0x3bc035807d1a72 0x3f601580f90dde 0x82c0c501ed 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,479169082745059409166900176692006996860938),(1,1835201),(6,65289927304989961534734480),(7,18582182966027898591056137637457220255980101606177796750958625),(8,9298276011422801903648),(9,139104395567159),(11,284757039042380109021027090464),(12,2072690),(14,5132068674705808422530524638322803),(15,72844274430684240670031904),(16,7504776310391119793763775733227530),(17,1581242),(18,10537222278),(19,2305136713789156526455048811058514265880364059068893331488),(20,34759015656392787813941270),(21,1761313),(22,8356649896469834682721456196288544),(23,1585335794821341216),(24,619036518642965327121608007722),(25,11806461178467179749408),(26,1121528263711842448),(28,623979815102064553449186656281),(29,31608697295080418924138855075098418329493780447238),(30,53175408126124311449095379844820557871),(31,123322756431106314169090124),(32,1414163272303001611),(34,139103322202227),(35,9297667955645594591264),(36,183),(37,132503030603822),(39,58487999416263542282847056395359223837),(40,139104395993307),(41,596740296136246369309996539936),(42,76169189342463454391681056),(43,594280740356589450907305230368),(44,1135044011470151905),(45,5050914272654085565462310967255064),(46,132506251927705),(47,1835041),(48,1824007880823758854),(49,626473226043870298257987403808),(50,539799892430658722243904200736),(51,33800793651308889628642018786242368300750872109088),(52,69521278227975674916429849),(54,74961665795207882796113978),(56,777461103686875206525452165166),(57,74962256289190363632361504),(58,299612622556943339017386516527),(59,17376562539414146798968686915335895744884584249478857686704146),(60,8301872570873602572304),(61,5111783787106089075642048535019552),(62,9731956782),(63,250),(64,1130536011581227179),(65,648596970684858415),(66,35738154893360),(67,5111783787106088656768248379301920),(68,1121528813870399702),(69,981902925864427635),(70,42041886283445893997274321297544323133),(71,1008911879513440289),(72,1581239),(73,15052980063894223028256),(74,72543814286602252946243598),(75,297139765346468063435406311456),(76,1040451924943102156),(77,104576695600647841765367834),(78,8523359615945074475063),(80,75263565060076333051559974),(81,7504776310391119793763775733260294),(82,37783175123036610887082016),(83,136903493099634),(84,72846267147421309783646255),(85,132506252083345),(86,13651712129613968597042),(87,313090684633481316903371946116965753806880),(88,76473745587089785239273586),(89,255041944627707427013817393184),(90,13651712129060052033586),(91,62480653153573281178749314392631230519),(92,616540385219934691463203799087),(93,1080987620124197008),(94,6288161051612162266237256459542575),(95,1121528813869211697),(97,12618689922693643943991),(98,76170407147380673350164535),(99,4611978784842451255321),(100,343046002743089533972910665103766047809568),(105,1008926725939511329),(106,16846184635),(107,626473222206677296806816579616),(108,27),(109,132506252345520),(110,819747502366441519),(111,747788327763751478406345515036),(113,14430126278),(114,9799065646),(115,544998782669348889),(117,94569476735023),(119,142),(120,3501638996484411368382235422130799376385564710),(121,1072093857196046178592678666287),(122,1261710),(123,154),(124,428),(126,8855473106454812409889),(127,1532051),(128,1117016417008984216),(130,9298145403730307538999),(132,1532018),(134,120409073803311),(135,8276094731445308140653526317793302),(137,2072763),(138,1105966),(139,76171182081803194775109664),(140,47189460052425859396275059923991371802),(141,1187975),(142,9298172442927037055132),(143,1135030815786868892),(144,508942496047685664),(145,75260244393928289509924896),(146,432),(147,15975745159569462386702),(148,1499283),(149,1286190),(150,14832820437),(151,508942495779127313),(152,8302007709655259881608),(153,123709555376273),(154,1187886),(155,8301737478278414188577),(157,9297861653864643043361),(159,136904298438801),(160,10537230382),(162,139103322169489),(163,8043483056850111832097),(164,1072090833036800216650649886766),(165,136905372737693),(166,222104838832168),(167,34759015656393339046322209),(169,1035920284480225327),(172,11437373169107428827143),(175,1139547610426212505),(176,1126015917869916207),(177,837766299258241070),(178,1080970024716468271),(179,1085462629093359662),(180,15100682286),(181,102816619528327),(182,75264524642109965081051183),(183,1121523315976618153),(184,76171514199764864320585775),(185,1121523315976249390),(186,9224218816401005445167),(187,8486322025807008301102),(188,14429593646),(190,10335871022),(191,8855085709465080946720),(192,10537279627),(193,75264524664630714949877807),(194,8486322022506594091054),(195,123705394077742),(196,8560329705972183736367),(197,1523776),(199,704545),(203,436884901942657053),(207,8486322008206633984042),(212,16980598874),(213,981902929555505267),(217,13577312604388260847633),(218,1139547609352282265),(221,1585329197751697440),(242,960732746783178471124440047654),(243,1360113478899417102),(244,1360113478899384334),(246,871585958248666644077842006032),(249,7084387473003888517145),(260,1842034374364004401),(265,292766964819165209),(275,9335174019114981834866),(298,14429692049),(302,76473782453554135669293171),(306,6369444173129997105282663248683041),(310,8043645193034236928064),(318,413),(322,9150404801458388541468),(323,1396146674501828646),(325,1396146674501730326),(326,1396146124410372118),(333,9298280541963484004467),(341,1504334223447212046),(353,11806208971389616201745),(357,11806208973589176360985),(361,93696215596118192817561625),(374,37782510950181813489213480),(375,1441187618913386528),(378,37478951172067865624117276),(381,1441187618913452064),(384,53332488683552),(402,15975704562301630013454),(403,9150287701274698194977),(410,66528238829624),(412,420),(414,424),(423,517970588104065111),(432,53332220182560),(442,8338914727845095194738),(450,1504280897536057424),(458,53331481591822),(468,35738154827808),(491,50583642456090),(493,517964540790104090),(496,35737886392352),(503,792349332072929274772731658272),(505,8043483056850581782560),(512,126458266804338),(521,508963388580306958),(530,864776900563828769),(534,121510330310792),(535,35738154893344),(544,11437373171306787553299),(551,11807033205447031390240),(554,508942495779250208),(556,37783101264017565820608544),(561,981848498159411250),(565,136903762043084),(573,12323460986806127427598),(576,12323460989013405073422),(580,4612122903327518466074),(593,544988887064903712),(599,11806479192865622130720),(600,1116998272919207993),(601,626473224678649094022084427801),(602,139102919409821),(621,517963990832963606),(630,562985691509030944),(633,9335151503315935133873),(635,9298140883638609731611),(637,871585959133831136440144814112),(639,12323460919185893883918),(643,96723363845181756778397728),(655,1585320401323032608),(659,1139547610090717298),(661,9597673518),(701,1121528812326428718),(717,9335133488915277914257),(739,138005152817266),(741,626473226892663756869795537011),(753,2535598340524442603861469882122289),(757,136905641074802),(758,136905640812658),(773,36574175444396339576037408),(779,9335174030110970667233),(784,16980598898),(790,1135045109437907059),(795,139103322112157),(796,1711436585662906428),(798,13691846741),(820,213856219643910),(826,224853617901608),(830,3547451),(832,1135039612752502985),(854,3547439),(855,12550627462),(861,3547447),(869,11806479192865622130736),(875,3547457),(880,222656742391880),(887,3514703),(893,3514711),(898,3514715),(909,11806208973589243494429),(913,3449191),(917,75564763627946491797192819),(918,139103322177693),(922,1135030266030686301),(926,3449203),(939,123709018407069),(949,1080969473349263407),(985,1761463),(989,8265006121920630620221),(1032,132506252443793),(1049,1657386792259166225),(1078,11437526296992653131814),(1082,1843342),(1084,136904768675993),(1086,1135044010798555251),(1089,3514721),(1092,16174817449),(1100,139103322218696),(1102,3481903),(1112,11806208971939372072977),(1114,3416445),(1115,544971292731113504),(1117,9150593972441799458873),(1123,56826413423925238221193362),(1129,1139547610090455154),(1134,1139547610493419634),(1140,1135012671697158205),(1141,4464621008333423632416),(1142,8486340029205837258813),(1143,138548934615101),(1145,116560246309013),(1148,1139547611097473245),(1149,517946396431958042),(1155,75564800543959236167942259),(1157,32989308600346),(1164,136352327213111),(1174,11437499272096421175318),(1179,9335169526510470668403),(1182,1103481976277581939),(1186,1134992874514653275),(1198,13624746122),(1202,136904298930380),(1213,16711950489),(1217,12953485457),(1222,76171514195260711850270835),(1223,1139544861244612796),(1234,1121528813870252208),(1239,1794162),(1248,10335953035),(1252,139104932921458),(1267,136904701575337),(1271,3579078221850168524829),(1274,517946946456313882),(1275,12322934004626560786446),(1277,292764765259038737),(1279,13208337187767973240879),(1282,96718234826095207838384153),(1295,1139543211641364653),(1297,12987070831177165438993),(1304,76473745587107379573063794),(1307,792356585258722879859044245536),(1318,132504104689837),(1328,14497276114),(1335,1085494518957662409),(1341,15503646889),(1356,9335178535360469369037),(1364,136905372786904),(1371,1121516168143847539),(1379,225331384385906641607801888774),(1384,1135039612752437449),(1387,1139548159443640499),(1399,14020088512500852293692),(1419,12618090910408166268998),(1428,1085495068377948360),(1432,93696215650149293718151206),(1436,463903200903553035),(1442,1747432393037717551),(1445,1819489987075645487),(1463,67707852753721205614714937),(1471,623996741465770981068261556284),(1472,11806425149670160719904),(1477,132503232192558),(1481,1130521717259067538),(1484,626473226745148367570164220060),(1485,111829918476942290041921591),(1488,11437499272096421175334),(1492,127008760782983),(1495,96718677547955175890878481),(1501,1859699),(1503,12618090917005437362198),(1517,1040455773099180166),(1519,8486322008206566809616),(1529,9335137995815923720368),(1539,1135026963334570077),(1545,12953542837),(1563,131945757810735),(1592,12765664862997775466522),(1597,14429667470),(1599,1044962122311319761),(1600,1135044011469701289),(1612,10335953031),(1636,9150449853955188408377),(1637,842273747646120104),(1639,12987016787981905428497),(1641,139103321661585),(1645,1585329197751664672),(1651,9298244504368895197200),(1659,9150620988537844391975),(1665,138548934844507),(1667,11807051219837286547504),(1671,9187577558973267255464),(1679,136905574195431),(1680,136905574064281),(1687,28724166703),(1692,131956428898385),(1697,5756032738067560767504),(1699,9187564043225508741272),(1730,96768164479022),(1736,15101296856),(1738,136343804387383),(1741,6715299469142836846608),(1744,83567246254135),(1747,139104933027954),(1752,9664602193),(1754,16980385979),(1758,1121528813870227632),(1767,85766269542459),(1769,9597706286),(1770,79169199677487),(1773,105562780868657),(1777,132506252435609),(1795,1121528812796190873)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8c02b80d301f9 0x1e5c16587ae80af 0x154022805681a7 0xb6c2cd40fd8fc6) (w 0x113c21780651bb6 0x1b3413f80231232 0x11c4056406584fa 0x36441b18898815b)) (q (w 0x33c22484150076 0x2e6c1a780cb019a 0x20041ab8bbf07da 0x20340328603015a) (w 0x1c1437d86ef1046 0x1cf4121851101f2 0xee01187f50672 0x9f43668033105d))) (q (q (w 0x3f401d87e280cb 0x1f8c02a882b00ae 0x1f46d8847a8077 0x15640680ef00d6) (w 0x20ac01580f90dde 0x2b601d8057008a 0x20ac41184130ef5 0x314077818700d6)) (q (w 0x63c05687e300ae 0x15441540578076 0x1bbc01d802b00ae 0x2bc05c403b81f2) (w 0x90c41588230f2e 0x8c01d87e30fea 0x23ac502882f0c06 0x1fd413e86cd1056)))) (q (q (q (w 0x15631780230076 0x208c00782a30079 0x1ab413e86cd1056 0x1cf4092867d0d76) (w 0x18bc0c5803b0672 0x141a007c0550fc6 0x9fc011882b0192 0x62c01d827d0d9a)) (q (w 0x63a01ec7e3001e 0x3cc171815d01e2 0x90c4188823007a 0xec0c5800f0fc6) (w 0x49435686bb0cfa 0xb8409587b4801f 0x14fc00b82a300ca 0xa8c038802c8077))) (q (q (w 0xb40bc8776805b 0x19f413e87331066 0x20ac2ac8017024a 0x5c150827f00b6) (w 0x4d43bb402d8a7e 0x34e201ec83319b6 0xf440d8361026a 0x186430d85590892)) (q (w 0xb44008b9b0bae 0x1ccc386807f0352 0xec19c873d04fa 0xb6007818b0fc6) (w 0xb401ec97b0f2d 0x1f8c00b82a10076 0xb60c5800f0a7e 0xee03e808f01c9))))) (q (q (q (q (w 0x82012c025028d 0x23ec0148c710086 0x1cf40c780f90e0a 0x9406c80218672) (w 0x1f401d80450053 0x1f8c077852b1ba6 0x62c007853f0046 0xec077402d805a)) (q (w 0x18b2021c0230077 0x1f8c02ac07f020a 0x175c018402d805a 0xc631184d5131e) (w 0x9fc4158205089d 0x20aa02bc27d0d9a 0x90c13e86cd00ce 0x15c30183390e7a))) (q (q (w 0x8c0c5862f0a7e 0x15e3f1802d001e 0x62c41580a51061 0x8202bc7e300ae) (w 0xce439e880d0146 0x56402f8045031e 0x63c09286bb0486 0x3c29f818b0fc6)) (q (w 0x15a007c057005a 0xa8401e402180be 0x8c6838d95008b 0x62c007827d0d9a) (w 0x1f8c13280210fc6 0x1aec33e80570316 0x64007c02d024a 0x8413f80108043)))) (q (q (q (w 0x20c2008c05f0046 0xfc1b0402d8042 0x131425f84c90b42 0x180c22c85e30412) (w 0x20ac07c86ef09da 0x44007842f0532 0x62c3f1802d05c6 0x11c41540119032)) (q (w 0xb60c580210fc6 0x23a2008c05f0021 0x3654217803f8256 0x11e0c580210046) (w 0x1e0a02bc0c70f2d 0x1e7409f82a1025e 0x15c3ce8039106e 0x443f1802312f6))) (q (q (w 0xe602380210316 0xe2023c0a70265 0x4f43d7402d805a 0x5a46ed40398ef6) (w 0x4413e86cd1a0e 0x62c3f180231b2a 0x50c3ce40578042 0x15c415405b8f06)) (q (w 0x11e242804680af 0x3c09f806581a6 0x1b340c580570022 0x341a007c7e304fa) (w 0x4ac09d40679bb6 0x18e42eb8d20811f 0x364425c808f05c6 0x19a047c751090a)))))) (q (q (q (q (q (w 0x23c6d0827d0d9a 0x443f18023001e 0xb413e818b00ae 0x341a007c82b0042) (w 0x1b343f18023040a 0x62c007802104fa 0x62c6ca882b001f 0x44022800e8043)) (q (w 0x3e41580210316 0x460ab81fd02c5 0x4c417886d116e 0x90c09286bb0316) (w 0xec010c00f0fc6 0xefc31b402d8046 0xa429f84ff0072 0x14ac6e9807d004a))) (q (q (w 0x3e407786ef00d6 0xb40108051031e 0x64007818b0fc6 0x4dc66980388043) (w 0xa62738810804b 0x1f8417a815d1661 0x77c06c88fa805b 0x10bc317802d1742)) (q (w 0x7fc09286bb0546 0x62c01088b70402 0x1b400f402d8222 0x1dd200fc7df0ede) (w 0x954537801d0c46 0x24dc1c784b4803b 0xdc00e8801004e 0x23ec04f80610cd2)))) (q (q (q (w 0x56c0ef8b45029a 0x7c16e892d1742 0x27ec2cf802d0a7e 0x1d240118d2f1106) (w 0x7f409286bb04fa 0x8445b820103fe 0xa8c007842f05b6 0x1e8a00ecbbb0316)) (q (w 0x14c1f7401f809e 0x1b3401182a3003a 0x22dc0fe800f04fa 0x9543bd401d8316) (w 0x206422980d6804f 0x7431080271002 0x62c151802113f6 0x11846e7801e804f))) (q (q (w 0x9c1f780d708ba 0x7fc100801d0c42 0x22dc21788830d9a 0x840118d2f04fa) (w 0x17c417818b0546 0xb4c0a28800803b 0x18bc3f080790ede 0x2f7a00fc01d0042)) (q (w 0x1ebc5d084e71022 0x9e09286bb04fe 0x9c31080630f5d 0xa8c4fd801f0e36) (w 0x49435d827d0d9a 0x62c010800f003a 0x9e5f98810803f 0xa43ba402d8ede))))) (q (q (q (q (w 0xc447d80610f52 0x2e840ad81df029a 0x1da2018c1250d76 0xc43108063004e) (w 0x7c016871b05ba 0x7f40ff820105b6 0x22dc4fd842f0d9a 0x3c00e802104fa)) (q (w 0x7e417818b0546 0xb6c04280750151 0x112419a85d70c8e 0x188415184e70e5a) (w 0xe466980d2804f 0x1f8c0a78027005b 0xa8c00f818f0042 0x7413e86cd0316))) (q (q (w 0x7cc3c54021801e 0x8c273805d1022 0x4e409e8078804f 0x9e31780270f46) (w 0xb4018c05d0139 0xac13e86cd0042 0x3c00e801f004e 0x76417818b0546)) (q (w 0x279c0af846b1a8d 0x60c0b681890b22 0x2fc1f0401f8ade 0x441f0402186c2) (w 0x49435d80131742 0xe140c24011801e 0x4540d883cb1002 0x1ebc3bd8141016a)))) (q (q (q (w 0x1c43cb8197026a 0x4c13f88191046 0x3e437781250cfa 0x7419c873d0486) (w 0x62c00882a1001e 0x347a016c0190fc6 0x2eec0b981550bea 0x3c01680190026)) (q (w 0x257425a402d803a 0x1844058181011a 0xb740ef8b4b11f6 0x5740ad87790f5a) (w 0x27ec38d842f07c2 0x1aec13e86cd1742 0x3c01687f5024a 0xde011801d0fc6))) (q (q (w 0x2cc334832f0081 0x28440080cf0882 0x574146879703ca 0x49433e86bb0d5a) (w 0xee41182a10486 0x1f8c01187f5006e 0x6600c802d003a 0x15bc00f8bbb1391)) (q (w 0x3c13f802d0032 0x440c54019803a 0xa447640118fc6 0x22c40ae842f0ef2) (w 0x8c5d080110fea 0x9f43668019001e 0x463f181250d76 0x1e5c1d4805d1b9d))))))) (q (q (q (q (q (q (w 0xa84092867d00e2 0x443fa8019001e 0x1fd401d80230fc6 0x7401187e30022) (w 0x234c56b80b08023 0x14ec008862111f2 0x6400e800f04fe 0x442b786168023)) (q (w 0x4600e800f0032 0xb6c279401980be 0x940a4816309ce 0x4c5d0814f02ae) (w 0x118c2eb81250d76 0x63c0c580270486 0x44007801900a2 0xcc406c89f4804b))) (q (q (w 0x640c58027004a 0x28c200cc011001e 0x186c20e8ad7044e 0x369c29388d30162) (w 0x9fc29d80190c42 0x96008802b003a 0x9e1a58b291531 0x2374013896500bd)) (q (w 0x15bc00c86211b4e 0x3c00e8011004a 0x9fc01185068023 0x4413e86cd0033) (w 0x1f8c0088054803b 0x9e0a58038804b 0xa62bd808102ed 0x1b34011803f05f5)))) (q (q (q (w 0xb6008818b04fa 0xea44f781190601 0x23a43db894509ee 0x208440a802d0256) (w 0x4413e868b0046 0x944d7818b0fc6 0x1ac2008480805b 0x5ec0b18d8502ce)) (q (w 0x26bc07c86ef02fa 0x9403f8029077e 0x5dc0cc890b01da 0x7f4007801d1902) (w 0xb8c008827f09da 0xa60c587e3005a 0x62016c0111061 0xb4063803d0022))) (q (q (w 0x9f436680290316 0x48c40640198fc6 0x408780928053 0x19d40ae802f1672) (w 0x1aec38688191046 0x7fc07c86fb024a 0x12bc14c84ed0402 0xdd4400827d0d9a)) (q (w 0x64012853b04fe 0x60c587e3005a 0xb400080291031 0x60c587e3003a) (w 0x2ebc3bd80470f2d 0x400e802d018e 0x943f180190316 0x17c000c27d0d9a))))) (q (q (q (q (w 0x17409a80388033 0x63c41183570186 0xf8c02580da8053 0x3e437d8028805b) (w 0x3c00080190316 0x52c01680388053 0x6401480010316 0x33403b4029801e)) (q (w 0x5740688de30516 0x1f8405e87e91992 0x1aec007827f0046 0x4407c8705024a) (w 0xa400c8001031e 0xb8c03a402f8316 0x208c0c78831105e 0x4008818b005e))) (q (q (w 0x19401340298052 0x9400787e30296 0xa40c5827d0d9a 0xe2000c0010032) (w 0x66151802b0062 0x740c58043005a 0x1e6a012c001001e 0x1e04193814300ba)) (q (w 0x62c0218025005a 0x72012c01d001e 0x2ac3b7402780be 0x1e8c042813d03fa) (w 0x8c05b805d11d2 0x1aec13e87490002 0x3c07c86fb024a 0x9c00e818f0022)))) (q (q (q (w 0x36a014c18b0546 0xae0fe820319ce 0x1743ab83e300b5 0x1a04015808511d2) (w 0xa8c00e8011004e 0x401280230316 0xf8c00c4023801e 0x8c36581fd01b6)) (q (w 0x9f436682a30052 0x4013818b003a 0x31fa00cc82f001e 0x7f44d28dbd0132) (w 0x62c01083e10892 0x40078bbb0ade 0xf4c176401d8032 0xd8418083a90ede))) (q (q (w 0xa6c22481fd0096 0x1ec00e829f1552 0x62c00887eb0fbe 0x760008019001e) (w 0xa843ce88790111 0x4400e8087002e 0x2eec0c5856f0a7e 0x10c00c8001001e)) (q (w 0xd445c58dbc802f 0x347c56885eb0bda 0x3c00c80111552 0x1fa00bc0170002) (w 0x5c45dd8d1f0b8e 0x4008800f002e 0x6402c801904fe 0x1f4400780010022)))))) (q (q (q (q (q (w 0x182c04b40018092 0x128a007c3c9040a 0x44c00040118796 0x333c31981b2802f) (w 0x1c346ed877b0752 0x663fa827d0e66 0x200ec10b0001 0x3ec0004021820e)) (q (w 0x9608180008047 0x2013c2d70001 0x1894000402985aa 0xb616880008057) (w 0x2017c62b0001 0x3fc0004031834e 0xe63578000806f 0x201dc1090001))) (q (q (w 0x584000403d949a 0x1065c98000807f 0x2021c8c70001 0x241c00040459996) (w 0x12e0ba8000808f 0x2027c10d0001 0x36d400040518e56 0x15650f800080a7)) (q (w 0x202bcc130001 0x354000405982d6 0x20dc24487b08003 0x208202dc7f71036) (w 0x443fe405d8f76 0x46c27d40118eea 0x3dc08a803880c3 0xf2c08d877480c7)))) (q (q (q (w 0x1fcc4fb877080cb 0x1b668183da80cf 0x2bba038c80d1002 0x22d440688311a06) (w 0x23bc3fa80330d9e 0x20843dd8b7e8067 0xde01b800880eb 0x1de19e889d03cd)) (q (w 0xa540a981511319 0x9b40dd407980c6 0xd740d5407b8fe2 0x18c04180f480fb) (w 0x664035807680ff 0xd4c1558b6e80ef 0x11540718a6100d6 0x13c01f80f500f6))) (q (q (w 0x1bbc03180091056 0x2e0201fc0f91106 0xbc08b882b11de 0x49436b8063007e) (w 0x326412a80171382 0x5bc06e403f9002 0x2eec031804f97b6 0xfe64c803f0862)) (q (w 0x1c028804d01e9 0x2dbc5118830809b 0x7b455b8a610892 0x3e408b888307c2) (w 0x1340178d390ed6 0x18c00b807f000e 0x1dc028404d807e 0x141ae804101ea))))) (q (q (q (q (w 0x18c01f876b009a 0xfc5dd804e807f 0x2ea407a403f80c6 0xda01fcbbb007e) (w 0x67a01bcc991382 0x1c03f40418332 0xfc0cf819900a2 0x13603180370ed6)) (q (w 0x24f40a88d0f0c35 0x1fc00380438086 0x5fc0cc82db005a 0x1340178117033e) (w 0xdc3b5803f002e 0x104028400780c6 0x10c01640418ed6 0x67c0bf819905b6))) (q (q (w 0x14020802f022e 0xfc01b876b000e 0x172002c01700c6 0x16c44181210376) (w 0x8c39a811701f2 0x14003c0ed003a 0xc92002c01700c6 0x1fda016c06b186e)) (q (w 0x31ec035802d012a 0x643f8402d824a 0x11200cc7f70ff6 0xb6c01380290062) (w 0x27043b5801905de 0x7a200cc1250dae 0x1dac69c81ed00de 0x45ed81571382)))) (q (q (q (w 0x29ec0048019005e 0x49435680f91106 0x18c0028017005a 0x1dac03581268003) (w 0x4a40008c9901ea 0x60028063024a 0x6600b800500f2 0xc943f680670fed)) (q (w 0x3d464c806b0ed6 0x49401686ef0032 0x14031800101f2 0x17c0318017000e) (w 0x1608d80388003 0x14fc22a800f1175 0x18c41587f500e6 0x602f80490002))) (q (q (w 0x1e031801f02e1 0x1f2007cdd5033d 0x1ea200cc025003a 0x44409401f8912) (w 0x97425c83db1032 0x46c51b82db0096 0x49436b802b0026 0x4640087d10fea)) (q (w 0x2004008806100e9 0x1c07c88830032 0x9401180ed00c6 0x407b8039003a) (w 0x4b45cc40079776 0xb6c025893d04ba 0xac00987970426 0x381c0da81548033)))))))) (q (q (q (q (q (w 0xa1a00cc0130032 0x12c259823b19ee 0x12c43cb842f05b6 0x9e01581250d76) (w 0x172c0a882750019 0xb6c224804b008e 0x9c08d8a3707e6 0x7409286d70046)) (q (w 0x206401080eb0056 0xe401280190026 0x7401187d10fea 0x661eb801e801b) (w 0x112400c83e914c1 0x1cd441888190602 0x7401187f5001a 0xe54370400d81da))) (q (q (w 0xbbc14c8b4b03c2 0x6609286d7085e 0x12e44ff83db1015 0x12c30e825d0ab2) (w 0x1144225801905b6 0x46c00783f30892 0x4c01583390e46 0x200440c87d10022)) (q (w 0x1b400f400f8fea 0x200440c800f1062 0xe400387f5001a 0x8c076800100c6) (w 0x1e07b801d004a 0x2400e808b01dd 0x2607b80250042 0x147c40083db00c9)))) (q (q (q (w 0x3607c88831032 0x2064603805500b1 0x2401c800d0972 0x8c0768001000e) (w 0xc02f80f7003a 0x10bc6a187828003 0x14c000400393f6 0x1e440738812800f)) (q (w 0x1407b40098f96 0x1f441618796801b 0x1fd400b80031b36 0x109403181250dae) (w 0x3607b8023001a 0x7407687b300e1 0x3dc00680070046 0x21d400a842c801b))) (q (q (w 0xa3c23e88f2801f 0xe2008c0e901c2 0x12146c8811d001e 0x3407b801d0046) (w 0x20ea007c0070002 0xa1417987d10066 0x49436b8a370006 0x63c03681468007)) (q (w 0x1fd401c811b0006 0xe00e802301da 0x20c00a801b0021 0x3c00180ef000a) (w 0x4031800d000e 0xe07b80230042 0x37c3c8809b0f39 0x200422487d100d2))))) (q (q (q (w 0x47c04880350176 0x49435680f90e0a 0x222401e8154800b 0x3e02b8982801b) (w 0x18c002887d02c9 0x1c007802301da 0xc00080f7003a 0x160018057001a)) (q (w 0x1f4426d8ac7162d 0xf6c25c8d910892 0x1bec382800918e2 0x18f4048880101f2) (w 0x408f80ed0202 0xe400580050046 0x3dc00e80070006 0x140458874800b))) (q (w 0x3dc000801d0072 0x11f406080e0800b 0xe443a80150262 0x4001800500ae) (w 0xec07b80250046 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h53 h55 h59 h61 h75 h79 h80 h92 h95 h103 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4119 u53 53) u117 117),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1187,Z2106,(R Z3017 u114 114)⟩,⟨(R u79 Z343 79),Z1343,Z2266,Z3357⟩,⟨Z652,Z1532,(R u63 (R u39 Z2396 39) 63),Z3733⟩,⟨(R u18 Z972 18),(R u98 Z1839 98),(R Z2697 u114 114),Z3916⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4140,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1218,(R u98 Z2151 98),(R u127 Z3151 127)⟩,⟨(R u1 Z420 1),Z1400,(R Z2300 u61 61),Z3506⟩,⟨(R Z719 u80 80),(R u63 Z1557 63),Z2460,Z3774⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1932 98),Z2875,Z3944⟩⟩,⟨⟨(R u1 Z211 1),Z1247,(R Z2218 u75 75),Z3221⟩,⟨(R Z510 u66 66),(R Z1471 u61 61),Z2333,Z3593⟩,⟨Z793,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2598,Z3847⟩,⟨(R u18 Z1088 18),(R u39 Z2013 39),(R (R Z2934 u59 59) u61 61),(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z288,Z1288,Z2240,(R u63 Z3271 63)⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),Z1503,Z2368,Z3639⟩,⟨(R Z938 u17 17),(R (R Z1795 u97 97) u103 103),Z2656,Z3884⟩,⟨Z1132,Z2056,Z2978,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4124,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1197,(R Z2115 u97 97),Z3087⟩,⟨Z378,(R Z1364 u59 59),Z2270,Z3437⟩,⟨(R u79 Z659 79),Z1536,(R u127 (R u79 Z2418 79) 127),Z3745⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),Z2768,Z3923⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,Z1225,(R u98 Z2158 98),(R u127 Z3163 127)⟩,⟨(R u65 Z437 65),Z1406,Z2309,Z3540⟩,⟨(R Z723 u80 80),(R u63 Z1568 63),Z2472,Z3799⟩,⟨Z1063,(R u98 Z1944 98),(R Z2884 u55 55),Z3951⟩⟩,⟨⟨(R u65 Z226 65),Z1262,Z2223,(R Z3227 u128 128)⟩,⟨Z521,Z1482,Z2343,Z3602⟩,⟨Z797,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2620 u55 55) u59 59),Z3858⟩,⟨(R u82 Z1107 82),(R u39 Z2019 39),Z2947,Z4039⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1299 18),Z2250,Z3317⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1510,Z2374,Z3670⟩,⟨Z950,(R u34 Z1810 34),(R Z2670 u50 50),Z3896⟩,⟨(R Z1154 u55 55),Z2064,Z2992,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4130,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1210,(R u34 Z2125 34),(R Z3094 u59 59)⟩,⟨Z395,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2274,Z3471⟩,⟨Z671,Z1541,Z2435,Z3760⟩,⟨(R u82 Z1008 82),Z1905,Z2793,Z3930⟩⟩,⟨⟨⟨Z187,(R (R Z4161 u53 53) u117 117),Z187,Z187⟩,Z1230,Z2170,Z3196⟩,⟨(R u65 Z452 65),Z1413,Z2324,Z3564⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),Z1618,(R (R Z2486 u80 80) u128 128),Z3823⟩,⟨(R (R Z1074 u81 81) u117 117),(R u39 Z1959 39),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨(R u65 Z238 65),Z1268,Z2228,(R u127 Z3255 127)⟩,⟨Z565,(R Z1494 u95 95),Z2356,Z3616⟩,⟨(R u82 Z907 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2643 u119 119),Z3873⟩,⟨(R u82 Z1114 82),Z2028,(R Z2961 u123 123),(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨(R u39 Z316 39),Z1311,Z2255,Z3325⟩,⟨Z628,Z1515,Z2378,Z3697⟩,⟨Z961,Z1824,Z2679,Z3903⟩,⟨Z1161,(R Z2086 u33 33),Z2998,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4136 u53 53) u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u34 Z2134 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z404 u80 80),Z1395,Z2285,Z3493⟩,⟨Z695,Z1547,Z2453,Z3764⟩,⟨Z1023,(R u34 Z1917 34),(R (R Z2801 u114 114) u117 117),Z3936⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4165,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1234,(R Z2193 u59 59),(R Z3200 u61 61)⟩,⟨Z491,Z1455,Z2329,Z3578⟩,⟨Z789,Z1629,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3833⟩,⟨(R u18 Z1081 18),(R (R u39 Z1982 39) u55 55),Z2912,Z4017⟩⟩,⟨⟨Z276,Z1280,Z2232,(R u63 Z3267 63)⟩,⟨Z584,(R Z1499 u95 95),Z2361,Z3620⟩,⟨Z922,(R u39 Z1764 39),Z2647,Z3880⟩,⟨(R u82 Z1121 82),Z2052,Z2966,Z4050⟩⟩,⟨⟨(R u79 Z331 79),(R u82 Z1331 82),Z2259,Z3335⟩,⟨(R u79 Z646 79),Z1527,(R u63 Z2385 63),Z3719⟩,⟨(R Z966 u81 81),(R u98 Z1829 98),Z2690,Z3912⟩,⟨(R (R Z1180 u95 95) u119 119),Z2094,Z3010,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1190,(R Z2111 u97 97),Z3071⟩,⟨(R Z349 u103 103),Z1344,Z2267,Z3375⟩,⟨(R u79 Z656 79),Z1533,(R u63 (R u39 Z2399 39) 63),Z3735⟩,⟨(R u18 Z974 18),(R u98 Z1840 98),(R Z2699 u114 114),Z3917⟩⟩,⟨⟨⟨Z146,(R (R Z4153 u53 53) u117 117),Z146,Z146⟩,Z1222,(R u98 Z2152 98),(R u127 Z3153 127)⟩,⟨(R u1 Z421 1),Z1401,(R Z2302 u61 61),Z3517⟩,⟨(R Z720 u80 80),(R u63 Z1560 63),Z2462,Z3787⟩,⟨Z1051,(R u98 Z1936 98),Z2878,Z3945⟩⟩,⟨⟨(R u1 Z213 1),Z1248,(R (R Z2219 u75 75) u123 123),(R Z3224 u128 128)⟩,⟨Z515,(R Z1473 u61 61),Z2339,Z3595⟩,⟨Z794,(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),(R (R Z2615 u55 55) u59 59),Z3848⟩,⟨(R u18 Z1089 18),(R u39 Z2014 39),(R (R Z2935 u59 59) u61 61),Z4030⟩⟩,⟨⟨Z289,(R u18 Z1290 18),Z2241,(R u63 Z3272 63)⟩,⟨(R (R Z613 u75 75) u80 80),Z1504,Z2369,Z3641⟩,⟨(R Z940 u17 17),Z1799,Z2664,Z3885⟩,⟨Z1141,Z2057,(R Z2989 u50 50),(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4127,Z88,Z88⟩,Z1199,Z2117,Z3091⟩,⟨Z385,(R Z1366 u59 59),Z2271,Z3451⟩,⟨(R u79 Z660 79),Z1538,(R u127 Z2420 127),Z3756⟩,⟨(R u82 Z997 82),(R (R Z1877 u33 33) u53 53),(R (R Z2775 u50 50) u53 53),Z3924⟩⟩,⟨⟨⟨Z175,(R (R Z4158 u53 53) u117 117),Z175,Z175⟩,Z1226,(R u98 Z2160 98),(R u127 Z3166 127)⟩,⟨(R u65 Z440 65),Z1407,Z2315,Z3542⟩,⟨(R u79 Z765 79),(R u63 Z1571 63),(R Z2482 u128 128),Z3800⟩,⟨(R Z1070 u81 81),(R u98 Z1948 98),Z2898,Z3952⟩⟩,⟨⟨(R u65 Z231 65),Z1264,Z2224,(R Z3229 u128 128)⟩,⟨Z522,Z1490,Z2344,Z3613⟩,⟨(R Z798 u15 15),(R u98 Z1735 98),Z2624,Z3860⟩,⟨(R u82 Z1108 82),(R u39 Z2020 39),Z2948,Z4040⟩⟩,⟨⟨Z300,(R u18 Z1302 18),Z2252,Z3318⟩,⟨(R (R Z617 u80 80) u92 92),Z1512,Z2375,Z3672⟩,⟨Z951,(R u34 Z1811 34),(R Z2671 u50 50),Z3900⟩,⟨(R Z1155 u55 55),Z2065,Z2994,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1211,(R u34 Z2128 34),(R Z3096 u59 59)⟩,⟨(R Z400 u80 80),(R (R (R (R Z1390 u75 75) u92 92) u95 95) u123 123),Z2276,Z3488⟩,⟨Z678,Z1542,Z2446,Z3761⟩,⟨(R u82 Z1009 82),(R u34 Z1906 34),Z2794,Z3931⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4162,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1231,Z2172,Z3197⟩,⟨Z471,Z1447,Z2325,Z3572⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95),Z1620,(R (R Z2487 u80 80) u128 128),Z3826⟩,⟨(R (R Z1075 u81 81) u117 117),(R u39 Z1962 39),(R (R Z2909 u119 119) u128 128),Z3958⟩⟩,⟨⟨Z244,Z1273,Z2229,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z571,(R Z1495 u95 95),Z2357,Z3617⟩,⟨(R u82 Z910 82),Z1746,(R Z2644 u123 123),Z3874⟩,⟨(R u82 Z1115 82),Z2029,(R Z2962 u123 123),Z4046⟩⟩,⟨⟨(R u39 Z319 39),(R u82 Z1319 82),Z2256,Z3327⟩,⟨Z637,Z1516,Z2379,Z3704⟩,⟨Z962,(R u98 Z1826 98),Z2680,Z3907⟩,⟨Z1167,(R Z2089 u33 33),Z3003,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4137,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1215,(R u34 Z2137 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z405 u80 80),Z1397,(R Z2297 u61 61),Z3495⟩,⟨Z703,Z1548,Z2456,Z3765⟩,⟨Z1025,(R u34 Z1918 34),(R (R Z2802 u114 114) u117 117),Z3938⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4167,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1235,(R Z2195 u59 59),(R Z3201 u61 61)⟩,⟨Z497,Z1464,Z2330,Z3579⟩,⟨Z790,Z1630,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3835⟩,⟨(R u18 Z1082 18),(R (R u39 Z1983 39) u55 55),Z2921,Z4019⟩⟩,⟨⟨Z277,(R Z1282 u81 81),Z2233,(R u63 Z3268 63)⟩,⟨Z585,Z1500,Z2363,Z3632⟩,⟨Z934,Z1780,Z2652,Z3881⟩,⟨Z1126,Z2053,Z2968,Z4054⟩⟩,⟨⟨Z332,(R u82 Z1332 82),Z2261,Z3337⟩,⟨(R u79 Z647 79),Z1528,(R u63 Z2388 63),Z3722⟩,⟨(R Z967 u81 81),(R u98 Z1836 98),Z2691,(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2100,(R Z3013 u114 114),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R Z2112 u97 97),Z3085⟩,⟨Z353,Z1349,Z2268,Z3392⟩,⟨(R u79 Z657 79),Z1534,(R u127 Z2411 127),Z3739⟩,⟨(R u18 Z981 18),(R u98 Z1841 98),Z2753,Z3918⟩⟩,⟨⟨⟨Z160,Z4154,Z160,Z160⟩,Z1223,(R u98 Z2154 98),(R u127 Z3154 127)⟩,⟨(R u1 Z424 1),Z1403,Z2303,Z3524⟩,⟨(R Z721 u80 80),(R u63 Z1562 63),Z2463,Z3789⟩,⟨Z1052,(R u98 Z1942 98),(R Z2880 u55 55),Z3946⟩⟩,⟨⟨(R u65 Z221 65),Z1251,(R (R Z2221 u75 75) u123 123),(R Z3225 u128 128)⟩,⟨Z516,Z1479,Z2341,Z3596⟩,⟨Z795,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2616 u55 55) u59 59),Z3849⟩,⟨(R u18 Z1094 18),(R u39 Z2016 39),(R (R Z2938 u59 59) u61 61),Z4034⟩⟩,⟨⟨Z293,(R u18 Z1293 18),Z2242,(R u63 Z3273 63)⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),Z1506,Z2370,Z3654⟩,⟨Z948,(R u34 Z1800 34),Z2665,Z3886⟩,⟨(R Z1151 u55 55),(R Z2059 u103 103),(R Z2990 u50 50),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4128 u53 53) u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1200,(R u34 Z2119 34),(R Z3092 u59 59)⟩,⟨Z386,(R Z1367 u59 59),Z2272,Z3452⟩,⟨Z663,Z1539,(R u127 (R u79 Z2424 79) 127),Z3758⟩,⟨(R u82 Z999 82),(R (R (R Z1899 u97 97) u103 103) u117 117),(R (R Z2776 u50 50) u53 53),Z3925⟩⟩,⟨⟨⟨Z184,(R (R Z4159 u53 53) u117 117),Z184,Z184⟩,Z1227,(R u98 Z2161 98),(R Z3175 u117 117)⟩,⟨(R u65 Z449 65),Z1411,Z2321,Z3543⟩,⟨(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95),Z1606,(R (R Z2484 u80 80) u128 128),Z3813⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1949 98),Z2901,Z3955⟩⟩,⟨⟨(R u65 Z232 65),Z1265,Z2226,(R u63 Z3236 63)⟩,⟨Z528,Z1491,Z2345,Z3614⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3861⟩,⟨(R u82 Z1109 82),(R u39 Z2021 39),(R Z2959 u123 123),Z4041⟩⟩,⟨⟨(R u39 Z307 39),(R u18 Z1303 18),Z2253,Z3320⟩,⟨Z618,Z1513,Z2376,Z3684⟩,⟨Z952,(R u34 Z1813 34),(R Z2673 u50 50),Z3901⟩,⟨Z1156,Z2076,Z2995,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1212,(R u34 Z2131 34),Z3111⟩,⟨(R Z401 u80 80),(R (R (R (R Z1392 u75 75) u92 92) u95 95) u123 123),Z2281,Z3489⟩,⟨Z690,Z1545,Z2448,Z3762⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2795,Z3934⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4163,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1232,Z2174,(R Z3198 u61 61)⟩,⟨Z472,Z1452,Z2326,Z3574⟩,⟨(R (R u79 (R Z776 u75 75) 79) u95 95),Z1623,Z2488,Z3829⟩,⟨Z1076,(R u39 Z1965 39),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨(R Z268 u2 2),Z1274,Z2230,(R u63 Z3265 63)⟩,⟨Z573,(R Z1496 u95 95),Z2358,Z3618⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z1751 39),(R (R Z2645 u119 119) u123 123),Z3875⟩,⟨(R u82 Z1119 82),Z2031,(R Z2964 u123 123),Z4048⟩⟩,⟨⟨(R u79 Z328 79),(R u82 Z1322 82),Z2257,Z3328⟩,⟨Z638,Z1525,Z2380,Z3716⟩,⟨Z963,(R u98 Z1827 98),Z2681,Z3908⟩,⟨(R (R Z1177 u95 95) u119 119),Z2091,Z3004,(R (R Z4074 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,(R u98 Z2145 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z406,Z1398,Z2298,Z3496⟩,⟨Z704,Z1551,Z2458,Z3771⟩,⟨Z1037,(R u34 Z1922 34),(R (R Z2804 u114 114) u117 117),Z3939⟩⟩,⟨⟨(R u1 Z206 1),Z1236,(R Z2196 u59 59),Z3209⟩,⟨Z498,(R Z1469 u61 61),Z2331,Z3589⟩,⟨Z791,Z1631,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3837⟩,⟨(R u18 Z1083 18),(R (R u39 Z1984 39) u55 55),Z2922,Z4023⟩⟩,⟨⟨Z281,(R Z1285 u81 81),Z2235,(R u63 Z3269 63)⟩,⟨Z588,Z1501,Z2365,Z3635⟩,⟨Z935,Z1792,Z2654,Z3882⟩,⟨Z1129,Z2054,Z2969,Z4055⟩⟩,⟨⟨(R u79 Z334 79),(R u82 Z1334 82),Z2262,Z3339⟩,⟨(R u79 Z648 79),Z1529,(R u63 (R u39 Z2390 39) 63),Z3724⟩,⟨Z970,(R u98 Z1837 98),Z2693,Z3914⟩,⟨Z1182,Z2102,(R Z3015 u114 114),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4123,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1192,(R Z2114 u97 97),Z3086⟩,⟨Z377,(R Z1363 u59 59),Z2269,Z3397⟩,⟨(R u79 Z658 79),Z1535,(R u127 Z2414 127),Z3741⟩,⟨(R u18 Z983 18),(R u39 Z1854 39),Z2767,Z3922⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4156,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1224,(R u98 Z2157 98),(R u127 Z3162 127)⟩,⟨(R u1 Z426 1),Z1404,Z2308,Z3539⟩,⟨Z722,(R u63 Z1566 63),Z2466,Z3794⟩,⟨Z1057,(R u98 Z1943 98),(R Z2883 u55 55),Z3950⟩⟩,⟨⟨(R u65 Z225 65),(R Z1260 u17 17),(R (R Z2222 u75 75) u123 123),(R Z3226 u128 128)⟩,⟨Z520,Z1481,Z2342,Z3601⟩,⟨Z796,(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),(R (R Z2619 u55 55) u59 59),Z3854⟩,⟨(R u82 Z1103 82),(R u39 Z2018 39),Z2943,Z4035⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1297 18),Z2249,(R u63 Z3274 63)⟩,⟨(R (R Z615 u75 75) u92 92),Z1509,Z2371,Z3661⟩,⟨Z949,(R u34 Z1801 34),Z2667,Z3895⟩,⟨(R Z1153 u55 55),(R Z2060 u103 103),(R Z2991 u50 50),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4129,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1202,(R u34 Z2122 34),(R Z3093 u59 59)⟩,⟨Z389,(R (R (R Z1388 u75 75) u92 92) u95 95),Z2273,Z3456⟩,⟨Z669,Z1540,(R u127 (R u79 Z2427 79) 127),Z3759⟩,⟨(R u82 Z1000 82),(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z2778 u50 50) u53 53),Z3929⟩⟩,⟨⟨⟨Z185,(R (R Z4160 u53 53) u117 117),Z185,Z185⟩,Z1228,(R u98 Z2163 98),Z3177⟩,⟨(R u65 Z450 65),Z1412,Z2323,Z3559⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95),Z1617,(R (R Z2485 u80 80) u128 128),Z3816⟩,⟨(R (R Z1072 u81 81) u117 117),(R u98 Z1950 98),(R (R Z2906 u119 119) u128 128),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1267,Z2227,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z532,Z1493,Z2354,Z3615⟩,⟨(R u82 Z906 82),(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3866⟩,⟨(R u82 Z1113 82),Z2025,(R Z2960 u123 123),Z4044⟩⟩,⟨⟨(R u39 Z310 39),(R u18 Z1306 18),Z2254,Z3324⟩,⟨Z626,Z1514,Z2377,Z3686⟩,⟨Z960,(R u34 Z1814 34),Z2678,Z3902⟩,⟨Z1158,Z2077,Z2997,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1213,(R u34 Z2132 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z403 u80 80),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2283,Z3491⟩,⟨Z694,Z1546,Z2450,Z3763⟩,⟨(R Z1021 u92 92),(R u34 Z1916 34),Z2799,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨Z194,Z4164,Z194,Z194⟩,Z1233,(R Z2191 u59 59),(R Z3199 u61 61)⟩,⟨Z486,Z1453,Z2328,Z3575⟩,⟨Z788,Z1628,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3830⟩,⟨(R u18 Z1077 18),(R (R u39 Z1979 39) u55 55),(R Z2911 u128 128),Z3960⟩⟩,⟨⟨Z275,Z1277,Z2231,(R u63 Z3266 63)⟩,⟨Z575,(R Z1497 u95 95),Z2359,Z3619⟩,⟨Z917,(R u39 Z1763 39),(R (R Z2646 u119 119) u123 123),Z3876⟩,⟨(R u82 Z1120 82),Z2051,Z2965,Z4049⟩⟩,⟨⟨Z329,(R u82 Z1323 82),Z2258,Z3333⟩,⟨(R u79 Z645 79),Z1526,Z2382,Z3718⟩,⟨(R Z964 u81 81),(R u98 Z1828 98),Z2682,Z3909⟩,⟨(R (R Z1179 u95 95) u119 119),Z2093,Z3007,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4139,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1217,(R u98 Z2148 98),(R (R Z3123 u92 92) u128 128)⟩,⟨(R u1 Z417 1),Z1399,(R Z2299 u61 61),Z3498⟩,⟨(R Z718 u80 80),Z1552,Z2459,Z3773⟩,⟨(R (R Z1046 u17 17) u53 53),Z1929,Z2859,Z3943⟩⟩,⟨⟨(R u1 Z207 1),Z1239,(R Z2217 u123 123),Z3211⟩,⟨Z501,(R Z1470 u61 61),Z2332,Z3591⟩,⟨Z792,(R (R (R Z1653 u80 80) u92 92) u95 95),Z2594,Z3840⟩,⟨(R u18 Z1087 18),Z2011,(R (R Z2933 u59 59) u61 61),Z4025⟩⟩,⟨⟨Z287,(R Z1286 u81 81),Z2236,(R u63 Z3270 63)⟩,⟨Z606,Z1502,Z2367,Z3637⟩,⟨Z936,(R (R Z1794 u97 97) u103 103),Z2655,Z3883⟩,⟨Z1130,Z2055,Z2977,Z4056⟩⟩,⟨⟨(R u79 Z340 79),Z1341,Z2265,Z3341⟩,⟨Z650,Z1530,(R u63 Z2394 63),Z3725⟩,⟨(R u18 Z971 18),(R u98 Z1838 98),(R Z2696 u114 114),Z3915⟩,⟨Z1184,Z2103,(R Z3016 u114 114),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
