import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2430798 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 11678187544) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 5973286983) (lf 139104127393965)) (node (node (lf 112711552966797) (lf 15704342563) (lf 112711552966797) (lf 112711552966797)) (lf 96768768688270) (lf 114912858300559) (lf 139104597410012)) (node (node (lf 954862087250813074) (lf 15704342595) (lf 954862087250813074) (lf 954862087250813074)) (lf 30239992635415) (lf 1728711) (lf 3359031)) (node (lf 85835946946058649289785356) (lf 106115557187765) (lf 120960776274080) (lf 3506539))) (node (node (node (lf 10134560903) (lf 10469269532) (lf 10134560903) (lf 10134560903)) (lf 11879653543) (lf 1663051) (lf 132507057660081)) (node (node (lf 783705509597364358) (lf 1425509) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524493969) (lf 14027448525) (lf 3162371)) (node (node (lf 48932092846103) (lf 131956025983066) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119897) (lf 51133398212635) (lf 3408193)) (node (lf 52228882915351) (lf 9298023808193998979228) (lf 57731273482279) (lf 3473779))) (node (node (node (lf 110512261243017) (lf 138548935098396) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 129207314768011) (lf 66528306159669)) (node (node (lf 7674638247921714299016) (lf 15704342582) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878454323) (lf 1728595) (lf 3522833)) (node (node (lf 7969822186296669536392) (lf 15704342630) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11584834534455804051498) (lf 68725718605909) (lf 3457357)) (node (lf 35736342732817) (lf 106115557105825) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 10403045515) (lf 983070) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 14832738507) (lf 66527500640313)) (node (node (lf 12013756563) (lf 138550948364346) (lf 12013756563) (lf 12013756563)) (lf 7852236853) (lf 6241820693) (lf 3195173)) (node (lf 102814874558611) (lf 35738222026781) (lf 14832738461) (lf 3244381)) (node (lf 811043) (lf 1745101) (lf 62129722712141) (lf 9664118800)))) (node (node (node (node (lf 1204363) (lf 10201096216) (lf 1204363) (lf 1204363)) (lf 10847144904496058220550) (lf 99135754527527676485877768) (lf 9298226494919463764140)) (node (node (lf 17043571204107) (lf 933923) (lf 17043571204107) (lf 17043571204107)) (lf 35737416605713) (lf 936862535504150670) (lf 1139544861982818492)) (node (node (lf 17044108140551) (lf 16912449603) (lf 17044108140551) (lf 17044108140551)) (lf 11437260579116744491030) (lf 1777753) (lf 3522871)) (node (lf 103914654638235) (lf 103916399665309) (lf 106994141352965631956762658) (lf 3342701))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 58829979639883) (lf 132506722107568)) (node (node (lf 44531361898509) (lf 16107552880) (lf 44531361898509) (lf 44531361898509)) (lf 132503030849681) (lf 132505178595529) (lf 3260675)) (node (node (lf 88520954929301) (lf 835685) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3178821)) (node (lf 86441664369572614550798350) (lf 4228341815) (lf 1612345848116068390) (lf 3342709))) (node (node (node (lf 900812294652559497) (lf 442398) (lf 900812294652559497) (lf 900812294652559497)) (lf 129205167055019) (lf 1053962173263995018) (lf 68727597867061)) (node (node (lf 1204243) (lf 16912449590) (lf 1204243) (lf 1204243)) (lf 63225878437907) (lf 12470512450370236071954) (lf 3244315)) (node (node (lf 17044376608787) (lf 16912449638) (lf 17044376608787) (lf 17044376608787)) (lf 103916399648939) (lf 68725718491165) (lf 3490127)) (node (lf 10805813401) (lf 106115490054304) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 13624369291) (lf 442403) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 15906513101) (lf 13872528070709319761976)) (node (node (lf 15944596496403) (lf 12885729344) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 14295916693) (lf 3326245)) (node (lf 120409073868947) (lf 33539064438813) (lf 9298154428528259072156) (lf 3162467)) (node (lf 1859747) (lf 1630279) (lf 68727060930637) (lf 113259361976336)))) (node (node (node (node (lf 1105927) (lf 15369175064) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 13490512009) (lf 62129722695729)) (node (node (lf 43432789794827) (lf 16912449571) (lf 43432789794827) (lf 43432789794827)) (lf 62126769446953) (lf 1712209) (lf 778303)) (node (node (lf 10268893331) (lf 128656685744206) (lf 10268893331) (lf 10268893331)) (lf 35737953558569) (lf 1777877) (lf 3440955)) (node (lf 121508719763613) (lf 139100906021021) (lf 860261) (lf 3441009))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 15637881001) (lf 99740291179273090748661770) (lf 64329148424243)) (node (node (lf 88520417992841) (lf 12482723894) (lf 88520417992841) (lf 88520417992841)) (lf 132504104607913) (lf 16174948557) (lf 3350935)) (node (node (lf 101715094462601) (lf 16107044965) (lf 101715094462601) (lf 101715094462601)) (lf 105565532881064) (lf 121510733373595) (lf 3293509)) (node (lf 18144022470681) (lf 35738222010417) (lf 62129454243913) (lf 3424633))) (node (node (node (lf 2885804043) (lf 13825064990) (lf 2885804043) (lf 2885804043)) (lf 8633859947400709554314) (lf 6241755211) (lf 139104664330421)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 102266662445218) (lf 119860996235410) (lf 3522845)) (node (node (lf 50029725442067) (lf 138554169589866) (lf 50029725442067) (lf 50029725442067)) (lf 846779546229620890) (lf 16980353243) (lf 3277139)) (node (lf 106113677861009) (lf 614467) (lf 1630361895557480490) (lf 3473791))) (node (node (node (lf 24740957921293) (lf 12885426211) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 1695823) (lf 68727329235005)) (node (node (lf 86321931657363) (lf 131954281152576) (lf 86321931657363) (lf 86321931657363)) (lf 12685058197) (lf 16443482325) (lf 3162411)) (node (lf 981886983818403986) (lf 68723839311925) (lf 14832836817) (lf 3424615)) (node (lf 1482915) (lf 12027736542807803314182) (lf 110016824881924623227781164) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 10201481240) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 15638143177) (lf 13577380161132188794928)) (node (node (lf 96216999387271) (lf 12886327360) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 62127843434513) (lf 8658067521)) (node (node (lf 31337759301653) (lf 138552290541646) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 14564270233) (lf 3277117)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1908965) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 128653330300956) (lf 84122371432583) (lf 84122371432583)) (lf 58827831877675) (lf 129207314784459) (lf 1666395090623021106)) (node (node (lf 97316510998665) (lf 14630469686) (lf 97316510998665) (lf 97316510998665)) (lf 8855301943827363070096) (lf 14027399313) (lf 3547567)) (node (node (lf 119309428007049) (lf 983141) (lf 119309428007049) (lf 119309428007049)) (lf 33539064487963) (lf 120960977617050) (lf 3375433)) (node (lf 35736342749209) (lf 96718788228421268288176160) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 5033517067) (lf 835614) (lf 5033517067) (lf 5033517067)) (lf 3020251149) (lf 7315529805) (lf 1135041811574325428)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 4094074931) (lf 7852433491) (lf 3473695)) (node (node (lf 32437673615371) (lf 983154) (lf 32437673615371) (lf 32437673615371)) (lf 102816283967642) (lf 139103053766813) (lf 3391835)) (node (lf 864779649611399312) (lf 11953940565911115726914) (lf 129758144315562) (lf 85771570872336))) (node (node (node (lf 112710479093899) (lf 1876003) (lf 112710479093899) (lf 112710479093899)) (lf 96218744414351) (lf 12322848423588720623630) (lf 14020102025498824769596)) (node (node (lf 99516339658901) (lf 13825065027) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 14564352199) (lf 3211569)) (node (lf 51131384569883) (lf 68723570810909) (lf 14765719760) (lf 3359083)) (node (lf 1482925) (lf 13893165191) (lf 139104127639757) (lf 138548129792016))))) (node (node (node (node (node (lf 1138823) (lf 10200989720) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 7047028807) (lf 9298240007368016167116)) (node (node (lf 918828891648401546) (lf 15704809578) (lf 918828891648401546) (lf 918828891648401546)) (lf 96768768655502) (lf 114912858267791) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 16107044931) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835947558) (lf 1728663) (lf 3408183)) (node (lf 85837127537679366701088780) (lf 106115557187757) (lf 1859683) (lf 3539307))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 50033081294923) (lf 132506990739664)) (node (node (lf 927820697673220230) (lf 1876142) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030849705) (lf 132505178595533) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 14630666330) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953443865) (lf 50033349713947) (lf 3473729)) (node (lf 86440483642843358226989070) (lf 4362592315) (lf 56631493189671) (lf 3506547))) (node (node (node (lf 756688309946753158) (lf 286750) (lf 756688309946753158) (lf 756688309946753158)) (lf 129204361732267) (lf 1053962173398221003) (lf 68727329415253)) (node (node (lf 7674638256168252850316) (lf 16107044918) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 63228026200147) (lf 3178773)) (node (node (lf 7969822190145161576584) (lf 16107044966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051482) (lf 68725718605901) (lf 3359055)) (node (lf 35736342700049) (lf 106115288670369) (lf 131957033566376) (lf 3441021))) (node (node (node (lf 11476787339) (lf 16912449566) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 15906480331) (lf 13872528070710125199448)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 14564368595) (lf 3227941)) (node (lf 120407060603027) (lf 68723839311931) (lf 16980353181) (lf 3342685)) (node (lf 1368227) (lf 1876173) (lf 62129722712109) (lf 102264245534736)))) (node (node (node (node (lf 1335435) (lf 113259898847256) (lf 1335435) (lf 1335435)) (lf 96218610196615) (lf 14027399367) (lf 9298240007367613317292)) (node (node (lf 17043571204103) (lf 1335410) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446957) (lf 114363102478478) (lf 1139544861982818492)) (node (node (lf 30238650343447) (lf 119860592590926) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 66526426865689) (lf 3211577)) (node (lf 121506840682651) (lf 139100906021045) (lf 15302680738) (lf 3285391))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 50033081278475) (lf 1085497268139327664)) (node (node (lf 82209907356971112272592904) (lf 1425522) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766673) (lf 114912858284177) (lf 3285391)) (node (node (lf 101715094462613) (lf 1876070) (lf 101715094462613) (lf 101715094462613)) (lf 94298575369917379513745432) (lf 12765570287405265141786) (lf 3195205)) (node (lf 86441664369572614550765582) (lf 4228341791) (lf 1612345298024710182) (lf 3252619))) (node (node (node (lf 2885787659) (lf 12482723870) (lf 2885787659) (lf 2885787659)) (lf 129204361715851) (lf 1053962173398212746) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 105565599039546) (lf 1812111379) (lf 1812111379)) (lf 92484965266054652776169490) (lf 14698586323) (lf 3375389)) (node (node (lf 17044376608779) (lf 131957099724906) (lf 17044376608779) (lf 17044376608779)) (lf 103916399648923) (lf 12839352759550854397980) (lf 3539279)) (node (lf 106113677893777) (lf 106115489988768) (lf 1630362445917470794) (lf 3383707))) (node (node (node (lf 13624500363) (lf 1335350) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 14027432077) (lf 2072701)) (node (node (lf 29139004497941) (lf 15369502784) (lf 29139004497941) (lf 29139004497941)) (lf 12685090997) (lf 14832836821) (lf 3162407)) (node (lf 120409073868939) (lf 68723570860077) (lf 6376087631) (lf 3309923)) (node (lf 10773348927599370633250) (lf 56630151028807) (lf 68727060930605) (lf 119856431841296)))) (node (node (node (node (lf 1006706695) (lf 10201382936) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 14564335817) (lf 13577380161132188991568)) (node (node (lf 43432789794823) (lf 16912769148) (lf 43432789794823) (lf 43432789794823)) (lf 62125695639569) (lf 62127843434573) (lf 210015311609918)) (node (node (lf 10268893319) (lf 131955220676686) (lf 10268893319) (lf 10268893319)) (lf 35737953558553) (lf 14564368537) (lf 3506491)) (node (lf 121508719730837) (lf 106115557138589) (lf 893029) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 10469810204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749897) (lf 120410416455883) (lf 1666395641519816786)) (node (node (lf 114908697059465) (lf 12885426230) (lf 114908697059465) (lf 114908697059465)) (lf 132504104607889) (lf 14027432081) (lf 3449251)) (node (node (lf 119309428007063) (lf 16108003440) (lf 119309428007063) (lf 119309428007063)) (lf 101716906541208) (lf 120410684874907) (lf 3342661)) (node (lf 18144022470673) (lf 35738222010401) (lf 62129454243881) (lf 3449251))) (node (node (node (lf 5033287691) (lf 14630469662) (lf 5033287691) (lf 5033287691)) (lf 8633913990596238000266) (lf 7315497035) (lf 138554908639444)) (node (node (lf 3422773267) (lf 12483076154) (lf 3422773267) (lf 3422773267)) (lf 98968060313746) (lf 1744981) (lf 3359007)) (node (node (lf 50031738724379) (lf 16107061360) (lf 50031738724379) (lf 50031738724379)) (lf 103366643826858) (lf 14832853149) (lf 3277145)) (node (lf 10805780625) (lf 680003) (lf 130307900137643) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (lf 8707709976289488486540) (lf 44535523139599) (lf 68726792364093)) (node (node (lf 99516071190675) (lf 12885835840) (lf 99516071190675) (lf 99516071190675)) (lf 16443220149) (lf 14832803989) (lf 3244331)) (node (lf 981886983818403978) (lf 35738221912093) (lf 14832836769) (lf 3457383)) (node (lf 1417385) (lf 13893181639) (lf 139104396091627) (lf 131951059927056)))) (node (node (node (node (lf 4764917767) (lf 10201530392) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 14564270217) (lf 13577380161131920359472)) (node (node (lf 113811198713999) (lf 1425475) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 62127843418129) (lf 8658034801)) (node (node (lf 48929945346069) (lf 15369715802) (lf 48929945346069) (lf 48929945346069)) (lf 66524279136281) (lf 14564368537) (lf 3326269)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 1941733) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 131951865233436) (lf 92919001391241) (lf 92919001391241)) (lf 58827831861259) (lf 129207314800843) (lf 2007157)) (node (node (lf 114910844559497) (lf 827446) (lf 114910844559497) (lf 114910844559497)) (lf 1466419) (lf 132505178546321) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 1876088) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064422427) (lf 120960977551514) (lf 3424585)) (node (lf 35736342749201) (lf 96718788228421268019740704) (lf 66528037642281) (lf 3219847))) (node (node (node (lf 9597722763) (lf 15704342558) (lf 9597722763) (lf 9597722763)) (lf 7315234859) (lf 7315628109) (lf 70926621122665)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 4094107701) (lf 5704933397) (lf 3490079)) (node (node (lf 50029859659787) (lf 16912449650) (lf 50029859659787) (lf 50029859659787)) (lf 1548349) (lf 16980353237) (lf 3473755)) (node (lf 319523) (lf 1679561) (lf 129207784521898) (lf 9663922192))) (node (node (node (lf 95118293082253) (lf 1876131) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 12322848423588720590862) (lf 14020102025498287898684)) (node (node (lf 117108525703317) (lf 14630469699) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 1777875) (lf 3309873)) (node (lf 51131384602653) (lf 68723570745373) (lf 14765719712) (lf 3391851)) (node (lf 1876141) (lf 113263121064070) (lf 139104127639725) (lf 85772107743256))))) (node (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 5973352521) (lf 9298240007368016167084)) (node (node (lf 918828892453707914) (lf 16107044899) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218677297294) (lf 113813078204559) (lf 139104597278908)) (node (node (lf 1237015) (lf 933955) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 1630359) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 63229100089443) (lf 3178861))) (node (node (node (lf 13355786375) (lf 11678220316) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 58829174317131) (lf 132506990739632)) (node (node (lf 1187857) (lf 1425510) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 114912858316945) (lf 3195139)) (node (node (lf 84628054252200188107210760) (lf 14630715482) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023593) (lf 12765570287955625001034) (lf 3522881)) (node (lf 86441664234464075638292494) (lf 4362592311) (lf 1612345848116297798) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 1335326) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167038635) (lf 981897982156300426) (lf 68727329415221)) (node (node (lf 7674638256168252850312) (lf 933942) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878470707) (lf 63228026183699) (lf 3375385)) (node (node (lf 7969822190145161560200) (lf 933990) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455803985946) (lf 68725718605853) (lf 3408207)) (node (lf 88521223381137) (lf 869298094524989600) (lf 128108407095464) (lf 3473789))) (node (node (node (lf 13624270987) (lf 1425443) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 13758980237) (lf 13872528070710125199416)) (node (node (lf 14161436819) (lf 113262583201856) (lf 14161436819) (lf 14161436819)) (lf 12685058227) (lf 14832804051) (lf 3260709)) (node (lf 102814874558603) (lf 33539064504349) (lf 139103053717661) (lf 3318163)) (node (lf 1400995) (lf 1876181) (lf 68726792478797) (lf 105562780467216)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 92370185240710) (lf 14564270279) (lf 1974385)) (node (node (lf 43431850270727) (lf 983075) (lf 43431850270727) (lf 43431850270727)) (lf 62125695672337) (lf 114363102445710) (lf 1056863)) (node (node (lf 30238650327059) (lf 15369617486) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558581) (lf 66526426767385) (lf 3359035)) (node (lf 103914386186389) (lf 103916399599773) (lf 1876069) (lf 3375473))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 58829174300683) (lf 64329148555347)) (node (node (lf 82209907429036952849072140) (lf 1425528) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132504104607917) (lf 16174948559) (lf 3293443)) (node (node (lf 119307280507029) (lf 15704342629) (lf 119307280507029) (lf 119307280507029)) (lf 106115288703129) (lf 121510733439179) (lf 3227973)) (node (lf 86441664369572064459407374) (lf 4228309023) (lf 1908841) (lf 3375481))) (node (node (node (lf 5033271307) (lf 12885426206) (lf 5033271307) (lf 5033271307)) (lf 129205167022219) (lf 1679437) (lf 112434676543674628493180980)) (node (node (lf 1812127763) (lf 12482797626) (lf 1812127763) (lf 1812127763)) (lf 92487031319405306755432466) (lf 14295916691) (lf 3391773)) (node (node (lf 32437673631771) (lf 15704408170) (lf 32437673631771) (lf 32437673631771)) (lf 103916399583387) (lf 14832853205) (lf 3244369)) (node (lf 10805813393) (lf 106115221553312) (lf 1630362445917470762) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 12482723875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 15906611405) (lf 68727329366109)) (node (node (lf 46731190542357) (lf 12885737536) (lf 46731190542357) (lf 46731190542357)) (lf 12416622741) (lf 16443449557) (lf 3211559)) (node (lf 837755303000948874) (lf 68723570860061) (lf 6376087583) (lf 3342691)) (node (lf 1384611) (lf 56630151012359) (lf 110016382146554406048989228) (lf 15369109520)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 15638077641) (lf 13577380161132188991536)) (node (node (lf 9961593089371192508422) (lf 1425462) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 62126769446929) (lf 62127843434569) (lf 8658067577)) (node (node (lf 83573018345606) (lf 13825359950) (lf 83573018345606) (lf 83573018345606)) (lf 66524816023607) (lf 1777865) (lf 3522875)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 958565) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 15369207836) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034123400) (lf 129206509478091) (lf 1666395641519816754)) (node (node (lf 97317584773263) (lf 548918) (lf 97317584773263) (lf 97317584773263)) (lf 7084346957107568115856) (lf 132505178579089) (lf 3482023)) (node (node (lf 119307280490633) (lf 933989) (lf 119307280490633) (lf 119307280490633)) (lf 1531963) (lf 120960977617098) (lf 3211591)) (node (lf 35736342749213) (lf 96718788228421268288241712) (lf 66527500755017) (lf 3473785))) (node (node (node (lf 2885902347) (lf 827422) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 5167996941) (lf 138554908639412)) (node (node (lf 5570453523) (lf 15369453626) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 5973385299) (lf 3408159)) (node (node (lf 32437673615379) (lf 16107110512) (lf 32437673615379) (lf 32437673615379)) (lf 103366643826842) (lf 139103053766869) (lf 3342681)) (node (lf 12953329817) (lf 811075) (lf 129758144512202) (lf 3539327))) (node (node (node (lf 95117487743115) (lf 13825761358) (lf 95117487743115) (lf 95117487743115)) (lf 97318524510375) (lf 44535523106831) (lf 14020102025498824900700)) (node (node (lf 117108257235091) (lf 12885884992) (lf 117108257235091) (lf 117108257235091)) (lf 16443154581) (lf 16443416725) (lf 3309867)) (node (lf 981886983751221386) (lf 68723839311917) (lf 14832771233) (lf 3539303)) (node (lf 1482921) (lf 113812943986823) (lf 132507057873101) (lf 9664610320)))) (node (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 15638012041) (lf 132507057856721)) (node (node (lf 113811198697611) (lf 13825851470) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 62127843385361) (lf 8658034753)) (node (node (lf 48930482233367) (lf 14630568026) (lf 48930482233367) (lf 48930482233367)) (lf 35737953542169) (lf 14564270233) (lf 3350935)) (node (lf 18144022454295) (lf 7084401006900703232156) (lf 2007269) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 10469916700) (lf 110511187435657) (lf 110511187435657)) (lf 10994520700901422022666) (lf 120410416439435) (lf 68727597867123)) (node (node (lf 114910844690577) (lf 1876022) (lf 114910844690577) (lf 114910844690577)) (lf 32439284441139) (lf 16174948497) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 16912449637) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32439015923739) (lf 120410617757850) (lf 3162443)) (node (lf 18143888220177) (lf 106115557171377) (lf 108807751456828358694338600) (lf 3375485))) (node (node (node (lf 10403029131) (lf 16107044894) (lf 10403029131) (lf 10403029131)) (lf 4094042157) (lf 100344827939109294114947084) (lf 66528306077785)) (node (node (lf 12013723795) (lf 12483182650) (lf 12013723795) (lf 12013723795)) (lf 7852204085) (lf 7852466261) (lf 3522847)) (node (node (lf 50031738740763) (lf 16912449656) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026805) (lf 14832803997) (lf 3490139)) (node (lf 352291) (lf 1745097) (lf 1941613) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 835619) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 12322848423038629232654) (lf 139104664395965)) (node (node (lf 810733705035423890) (lf 1876035) (lf 810733705035423890) (lf 810733705035423890)) (lf 31339772698647) (lf 1777863) (lf 3277107)) (node (lf 51131384569877) (lf 95507501207548606221221916) (lf 14765654176) (lf 3441003)) (node (lf 1876149) (lf 1646665) (lf 139104396091597) (lf 10200793112))))) (node (node (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (lf 10846928731713944436742) (lf 7047094345) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 114363102478534) (lf 139104060407996)) (node (node (lf 17044108140563) (lf 983107) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579666835849238) (lf 118761350283414) (lf 3506487)) (node (lf 85837127663781805736280076) (lf 139101174472891) (lf 106993846205060452603936802) (lf 3244397))) (node (node (node (lf 10134610055) (lf 10469425180) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 58829979623499) (lf 132506990543024)) (node (node (lf 26939175854093) (lf 15704899690) (lf 26939175854093) (lf 26939175854093)) (lf 132504104607919) (lf 14027448521) (lf 3227907)) (node (node (lf 84628054252200188107194376) (lf 138553095848026) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023577) (lf 12765570287955625000986) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 4362592287) (lf 1612345848116297766) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 1425438) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082649227) (lf 1053955576194228362) (lf 68727597867093)) (node (node (lf 7674638256168252833928) (lf 983094) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610002451) (lf 12470404363979179180050) (lf 3522841)) (node (node (lf 1269787) (lf 983142) (lf 1269787) (lf 1269787)) (lf 11584834533905444192282) (lf 68725718556701) (lf 3457359)) (node (lf 106113677893785) (lf 106115490054320) (lf 1925227) (lf 3539325))) (node (node (node (lf 11476885643) (lf 1425571) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 14832771277) (lf 13872528070710125068344)) (node (node (lf 7748434236364146507923) (lf 119859653066816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170901) (lf 16443416787) (lf 3309861)) (node (lf 120409073885339) (lf 68723570860085) (lf 139103053652125) (lf 3514795)) (node (lf 1466531) (lf 125358554317000) (lf 68726792478765) (lf 9664225296)))) (node (node (node (node (lf 89070240874630) (lf 10201374744) (lf 89070240874630) (lf 89070240874630)) (lf 95668720124038) (lf 15638012103) (lf 62129722695761)) (node (node (lf 43432789811215) (lf 1335416) (lf 43432789811215) (lf 43432789811215)) (lf 35737416572945) (lf 113813011087502) (lf 1056831)) (node (node (lf 30238650327047) (lf 13825261646) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136309) (lf 1549287205720621080) (lf 3391803)) (node (lf 121508719730843) (lf 139100906021037) (lf 827491) (lf 3408241))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 12416524425) (lf 58829979607051) (lf 64329148555315)) (node (node (lf 82209907429036952849055752) (lf 16912859260) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751733905) (lf 14027448465) (lf 3326211)) (node (node (lf 88520954929289) (lf 15705350250) (lf 88520954929289) (lf 88520954929289)) (lf 106115288604825) (lf 121510733439131) (lf 3260741)) (node (lf 1318945) (lf 1581121) (lf 66528037642343) (lf 3408249))) (node (node (node (lf 1812062219) (lf 548894) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 5436448843) (lf 112434676557187076642734132)) (node (node (lf 3422740499) (lf 113262180548666) (lf 3422740499) (lf 3422740499)) (lf 102816485367955) (lf 14698569875) (lf 3490077)) (node (node (lf 50029859676187) (lf 15704457322) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 14832853197) (lf 3162451)) (node (lf 12953329821) (lf 581699) (lf 1630362445917274154) (lf 3441023))) (node (node (node (lf 15944059559947) (lf 12483584058) (lf 15944059559947) (lf 15944059559947)) (lf 15906349229) (lf 14832738445) (lf 68727329366077)) (node (node (lf 10182981059645284720658) (lf 128655746220096) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 16443187381) (lf 14564368533) (lf 3309863)) (node (lf 981870491076804746) (lf 35738221977629) (lf 6375989279) (lf 3359079)) (node (lf 1417379) (lf 12027628456416746422278) (lf 110016824868412175078228012) (lf 9664512016)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 14027399305) (lf 13577312604388730732592)) (node (node (lf 96216999387275) (lf 12483674170) (lf 96216999387275) (lf 96216999387275)) (lf 11216124826914660876304) (lf 44535523123217) (lf 8658067569)) (node (node (lf 1253401) (lf 13825409102) (lf 1253401) (lf 1253401)) (lf 31339772715033) (lf 1777817) (lf 3244349)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1876195) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 10469818396) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 113813212455051) (lf 1666395641519685682)) (node (node (lf 114909770817679) (lf 13825065014) (lf 114909770817679) (lf 114909770817679)) (lf 8855234388183685070992) (lf 16174948553) (lf 3514795)) (node (node (lf 119309428007061) (lf 1876082) (lf 119309428007061) (lf 119309428007061)) (lf 33539064487979) (lf 990912328639266970) (lf 3342663)) (node (lf 18144022437905) (lf 96718788228421268288241696) (lf 66527500754985) (lf 3539321))) (node (node (node (lf 5033385995) (lf 1875998) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 6241787981) (lf 134705476960436)) (node (node (lf 10134659219) (lf 12483084346) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 6241820755) (lf 3440927)) (node (node (lf 50029859659795) (lf 138554572243056) (lf 50029859659795) (lf 50029859659795)) (lf 103366643761306) (lf 139103053766861) (lf 3359067)) (node (lf 12953329809) (lf 630857) (lf 129758144512170) (lf 83572547584016))) (node (node (node (lf 95118293049483) (lf 14631067738) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510351) (lf 12322848423588720623686) (lf 14020102025498824900668)) (node (node (lf 117110136283283) (lf 138551351017536) (lf 117110136283283) (lf 117110136283283)) (lf 9002857885867424759956) (lf 9003002018649834406036) (lf 3326251)) (node (lf 1286173) (lf 68723839311901) (lf 14564335777) (lf 3342697)) (node (lf 1876137) (lf 13490512007) (lf 132507057873069) (lf 9664659472)))) (node (node (node (node (lf 9597689991) (lf 10469228572) (lf 9597689991) (lf 9597689991)) (lf 7046897705) (lf 8560262142083443769480) (lf 132507057856689)) (node (node (lf 113811198697607) (lf 14631157850) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783081) (lf 12396716465226405969936) (lf 8657969217)) (node (node (lf 48929945346057) (lf 128657491050586) (lf 48929945346057) (lf 48929945346057)) (lf 66524816023605) (lf 1794139) (lf 3375425)) (node (lf 17044242358287) (lf 9298010295745849426076) (lf 57731273482311) (lf 3424627))) (node (node (node (lf 110512261177481) (lf 10469965852) (lf 110512261177481) (lf 110512261177481)) (lf 10994736873683535806474) (lf 129206509461643) (lf 66528306159701)) (node (node (lf 6493974569610265067656) (lf 835638) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225610018867) (lf 8855378520966094717072) (lf 3490065)) (node (node (lf 7969822190145161576596) (lf 16913309820) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94902964506261946789871642) (lf 1810525) (lf 3342667)) (node (lf 35736342732825) (lf 106115557171361) (lf 108807751488355205353373736) (lf 3391869))) (node (node (node (lf 13624254603) (lf 933918) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 14027432139) (lf 66528306077753)) (node (node (lf 14161207443) (lf 12483231802) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 7852499029) (lf 3178789)) (node (lf 85232590957988797898440714) (lf 35738222026797) (lf 16980353229) (lf 3539291)) (node (lf 417827) (lf 1876169) (lf 68727060930667) (lf 11678122000))) (node (node (node (lf 112711552868493) (lf 1335398) (lf 112711552868493) (lf 112711552868493)) (lf 792729753094504590) (lf 114912858300615) (lf 139104127525053)) (node (node (lf 954848893111279762) (lf 835651) (lf 954848893111279762) (lf 954848893111279762)) (lf 34638307680295) (lf 1777815) (lf 3309875)) (node (lf 51131384569869) (lf 95509714816837451367415836) (lf 14497218720) (lf 3457387)) (node (lf 1026919682631073954) (lf 5436416071) (lf 139104396091565) (lf 10200834072))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7c4afc2951131 0xf3c1ea85a492c3 0x76c0f085a692c7 0x259e20983e692cb) (w 0x25a6247840b0915 0x1dba4b5c9610c35 0x1f2c369476f8f96 0x69c4b6c71f0da7)) (q (w 0x25c63e5871e92df 0x1c924b9c96d0771 0x25d61dd87258d72 0x1e424bbc7b30f61) (w 0xeea3d8c7b10f66 0x14641f34979852a 0x25ee2d786628a33 0x25f635d87c90d25))) (q (q (w 0x1eb24bfc7cb0f91 0x16bc4bd85a50ede 0x1c363e5870c9303 0x7ac39887650dcd) (w 0x1ad43b9498387b2 0x1eb24c3c5ab130b 0x2626349897f92fe 0x10ec29a498b92f6)) (q (w 0x263e1248352931b 0x1e324c8c45f12cd 0x26563e489938f96 0x129625284ab07cd) (w 0x1e1a255c6b90db9 0x7ac2f786e30f56 0x1afe3b386be8bdf 0xd5a4cbc2490509)))) (q (q (q (w 0x1f4c3494999846e 0x1a4c35c87d48fa7 0x20ea36ec6dd1337 0xd84418499d86c2) (w 0x924425499f876e 0xeb442649a1908e 0x5740d449a39166 0x25ae2d7896a934b)) (q (w 0x17124d3c3150605 0xd8c1da49a9881e 0x19241b386769357 0x1ec430a49ad8d2a) (w 0x1a542ef85af0cd2 0xfec25183e6935f 0x1942ec49b18816 0x90c14e85f70502))) (q (q (w 0x26d6386871e9367 0x26de473855111ed 0x26424dcc5f30c45 0x14e42bd857d09c6) (w 0x1eac39649918a76 0x1d862a583d90ec2 0x23824ddc5f30ba9 0x232a4dec8f7070a)) (q (w 0x26f64de839b0722 0xd524dfc4ad0afd 0x1aec3de49c18722 0x21341cd88629387) (w 0x1d1e3ca8746938b 0x1d224e3c4b70afd 0x1acc38247498ece 0x1efc3e087209393))))) (q (q (q (q (w 0x212a4e5c3b90e43 0x1f2c3ab49cd8752 0x273e35b87128eaf 0x1b54387c7c10e1d) (w 0x273e4e7875c93a3 0x3a43bc877001d 0x21cc00749d39126 0x21be437800e93ab)) (q (w 0x156c4ebc4a707cd 0x27662bd857f0abe 0x1a4a4ebc54f13ad 0x12842be47cf8f9e) (w 0x147428d83e70abe 0x266c38449db93b2 0x157c2ad83e69337 0x277e13583ca93bb))) (q (q (w 0x27862ab84330a75 0x5c2289c5130a31 0xf9a0b8c1730012 0x23ac47281738942) (w 0xf9c43d800e8a33 0x1c7c3e5870090f7 0xc1c35b87068e03 0x167434049e38db6)) (q (w 0x272436b49e58b36 0x195c234868093cf 0x21ac00749e987ce 0x27b63ca87d093d7) (w 0xe644f7c2990795 0x27ce2ab83e693e3 0x1b6a4fac7c10f7d 0xa7c0ff46b78d6e)))) (q (q (q (w 0x15341f346db8702 0x21ac36d889493ef 0x1b6e13488b1117a 0x22f445b89db1191) (w 0xb3435586fc90d7 0x1ca41ec46ab8dca 0x166c2ce868293f3 0x24fc44981fe93f7)) (q (w 0x22541d688469127 0x7ac35886e893fb 0x1ba61d288488d63 0x9f24ffc38706a9) (w 0x9242ec4a018492 0x281615383c69407 0xd0c503c70f0e05 0x1f2c3a14a098612))) (q (q (w 0x282e25b89dc8e87 0x218a506c7c10eb1 0x282c42e4a0f8d2a 0x23d2508c85710c6) (w 0x2182509c6990d2a 0x123250ac84d0d3a 0x282c4614a1787e6 0x23d2505c8bd1192)) (q (w 0x1b6250cc69b0d3e 0x64c0814a1b8e8e 0x28250ec2f109e6 0x287e246848700ca) (w 0x15f4243846107cd 0x287606b8a1c9443 0x288e42383ab112d 0x289644e856f108d)))))) (q (q (q (q (q (w 0x2102513c43d0a69 0x1f22514c36306c2 0x1f2634983b912e2 0xd8441b497186ee) (w 0xd8446e4a2b91ae 0xddc4574a2d907a 0xe9c44c4a2f904a 0x15b44924a31908e)) (q (w 0x16bc2d44a3390c2 0x21842b789168b53 0x219e433800e946b 0x216a43ac875001d) (w 0x28e642f8a378b0a 0x27451dc2470501 0x26c64d88628947b 0x171251fc2270c51))) (q (q (w 0x29063138625082a 0x235c42c814d106d 0x291636e81aa9487 0x291e20984190c51) (w 0x182a524c6b50f25 0x1de2525c59b08d2 0x293e3d68a4d8f96 0x29460f981f90665)) (q (w 0x1e7a529c4c10a0d 0x117c2244a558f66 0x1de252bc48d091e 0x119c30449939326) (w 0x1e6a52cc6290c4a 0x118422347cb8f96 0xeda52dc5390a7a 0x1ef2390c6790e42)))) (q (q (q (w 0x297e2e58a5d949a 0x1c0a530c7cb0f19 0x1e6a381c79d0f82 0xdb431a86791386) (w 0xe7a4e1c68d058a 0x264c2e74a6385d6 0x299e2cd860894cb 0x171452083db0c11)) (q (w 0xb8c175835494d3 0x29b64fa87ae94d7 0xd0a537c6650cea 0xd8c16283b7136a) (w 0x29c63dc86a0936b 0x29ce0f580010dbe 0x18a253ac63f0ccd 0x18f44304a778902))) (q (q (w 0x1e763e0879c94f3 0x29ee31a87cb0f59 0x1a4431a87030609 0x253c18a88ee8e07) (w 0x29e653c886294fb 0x253fc4210b95 0x173a350c6a30d42 0x27d43c746a38ef2)) (q (w 0x1a8e35d86a28ef3 0x18da017c02f0919 0x98c1294a818c7a 0xa12541c2850506) (w 0x2a0e54181e303ca 0x2a1618983151035 0xac4543c39f078d 0x2262544c1f303ea))))) (q (q (q (q (w 0x1742545c895062a 0x8dc33c8a5d94ba 0x1a341aa835906b6 0x17441ad8998951b) (w 0x1acc3de877d0cf2 0x18d43cd879f0d76 0x14fc2108a8d0576 0x1aee34685390a7a)) (q (w 0x211a3cdc433091d 0xf9a4ccc201050a 0x36c0074a8d8952 0xb141a34a8f804e) (w 0x1ae438a4a918d22 0x1c5631e86788d73 0x2a4e0f485970b15 0x176a386c70d0f79))) (q (q (w 0x19da54ac06700d2 0x10ec2474a978bba 0x18c03285da9533 0x2a7618a83ba9537) (w 0x175a54fc5af0cd1 0x1ad43914aa18be6 0x2a8e01882828d6b 0x1e4a552c2490501)) (q (w 0xd6c34246b58d6a 0x122553c63b0f27 0x13f4019841b0456 0x281e50383028093) (w 0x2132554c5f30d01 0xb1431c4aab862a 0x27ce2aa89f2955b 0x2abe0b484cf0a79)))) (q (q (q (w 0xc12558c4ed0cad 0x141a559c3b70e02 0x1a1255ac5130222 0x5a429c4ab78c76) (w 0x2aee3ca877e9573 0x2af634382f30d01 0x2afe13282690501 0x834560c2210501)) (q (w 0x2a0c03382849587 0x2b1e1628342958b 0x181a3bdc7c10ef5 0x16144ac4ac98c42) (w 0x17743434acb928e 0x1e7c3d9877c959b 0xd023cfc6330ba2 0x1c141814acf8d72))) (q (q (w 0x188a359c2bb0d66 0x13c434347058bba 0x1ca43dc874e95a3 0x1cf63dc873c8e9f) (w 0x275a569c63d1231 0x15ec2bf89d78a9a 0x2b5e256857895ab 0x25e6348868d12f1)) (q (w 0x22a256cc3870d09 0x1a3454f4adb92c2 0x2b7e2ef867a95bb 0x2132570c31b11e9) (w 0x2132571c8e70ada 0x2b9e4728ae58ade 0x1dc2574c5df0c31 0x129c28c47718f66))))))) (q (q (q (q (q (q (w 0x153c2bc451991ca 0x132c1f984f907ce 0xf9a575c519090e 0x15342bc4aed8a9e) (w 0xdb44154aef8a22 0x2b8c2a6853495e3 0xf9a579c4710a32 0x153c29a4af589d6)) (q (w 0x239c57783e715ef 0x121c42683f30ada 0x2bce5738af311d6 0x239257cc3f3090d) (w 0x2bcc4758ae515d6 0x132c5714aeb95c6 0x2bae5798aeb15f7 0x2bbe2198aef07cd))) (q (q (w 0xfcc426856d11ce 0x2bce57588eb08fe 0x2b9a107cac3041d 0x12e40514ac395e6) (w 0x2b0c28a841f0902 0x8941138aeb00ca 0x2bba579c873041a 0x15bc47388e50902)) (q (w 0x213457588eb0ada 0x36c29c4aef95e6 0x1464288854d0a0e 0x239c47284cf091a) (w 0x2b0c426856d0ade 0x2bce439800f15de 0x1ac5778873041d 0x141a107caeb15e6)))) (q (q (q (w 0x2bae28c851115f6 0x11c4107802d1586 0x83c0148ac3091a 0x27dc2bc420f95ce) (w 0x10cc27e847f07e6 0x1234288851893ef 0x15bc47289f70a0e 0x27de57188eb109a)) (q (w 0x23942468afb0a31 0x146657289f70a02 0x188c313822d0b89 0x2b0e27683e693ef) (w 0x2bbe288851507cd 0x141a579c4ad0c4d 0x2bf62968afb95de 0x10cc28c848511d6))) (q (q (w 0x2bbc2bc4aff95c6 0x2b8c2198aff1603 0x146628c848111d6 0x2b9a57ec46115f9) (w 0x2bac24345198a32 0x2b9e572851911ca 0x232a575c54d15d9 0x2bfe1ad836d06aa)) (q (w 0x15b41f98aeb11cd 0x23ac57288e5109a 0x13f42bc4ae595ce 0x2b965738ae51607) (w 0x2b9c28c85010a69 0x1534571451995c6 0x102c28c846707ce 0x146657388eb15ca))))) (q (q (q (q (w 0x2b8e476858511dd 0x1aec41589c31195 0x26dc2a985310c7a 0x22cc28c85030a7e) (w 0x23cc476858511ea 0x27454746bb91ce 0x762547c48f0a7a 0x2b144ea81670226)) (q (w 0x14e4257848101b6 0x10f447786bb0af2 0x239456a8a8f0876 0x21342b6856f11ce) (w 0x141428184ff1132 0x1464107887311d6 0x1a3452f867a841f 0x1aee55d85ce8a33))) (q (q (w 0x129c0b948738f8a 0x292c13789de82e7 0x292e256848693bf 0xf2a52fc2870799) (w 0x1862547c3cd05d6 0x29c43944ac58f1a 0x29ca394c3d90002 0x652161c2bd0586)) (q (w 0x3a03bc077072e 0x12dc1f341ed83da 0x15fc233857a94e3 0xf3413483c895cb) (w 0x15f4209857a95cf 0x2c1e2768680960b 0xfe0fb803f07cd 0x1a12584c43b090d)))) (q (q (q (w 0x1aac0f54b0b8aa2 0x14f423085388d57 0x2c3e3e086d4961b 0x2c460eb84b30af9) (w 0x25fe349897f0ccd 0x28343e64b138c7a 0x2c5e3498525162b 0x108e211842b0e51)) (q (w 0x14e429a8069088d 0xc144f381aa8857 0x1a641bb83b69633 0x2c7617486569637) (w 0x15e42bd81cd097d 0x182258fc3e107ba 0xcf431c460988da 0x177c2e5433d8ba2))) (q (q (w 0x5741d581a69643 0x2c960e383c89647 0x2c8c3accb0f0eb1 0x18a2587c15d0a52) (w 0xeec33482870b5a 0x12c45384b27864e 0x10a40a7852894e3 0x188c13586089653)) (q (w 0x1e543ad4b2b8c52 0x10a42e885250efe 0xba417983528eff 0xeac0a681a6965b) (w 0x1f5c0d987fa965f 0x30c00f80469663 0x2b041424047818e 0x1a4030848a9583)))))) (q (q (q (q (q (w 0x18cc3b387a29667 0x8bc02247a38eba 0x20041938668966b 0x2ce62fc85d4966f) (w 0x1a4a4cdc99b0609 0x1b740d347d18fa2 0x2cf64f383049677 0x291259fc5f3115d)) (q (w 0x2cfc4544b41811e 0x2c8a59fc69b0d2a 0x1f343494b438dba 0x2d161c888248f9b) (w 0x1efe3df87c10f99 0x1ccc1ec4b478cea 0x1a4c4f687728e67 0x22a42d785a50ee7))) (q (q (w 0x2d26248857893db 0x15fa5a5c1d513b5 0x1ae43ea4b4d83a6 0x2d463498347169f) (w 0x2d4e4bd87b10c25 0x2d5645288a90b5e 0x211a384c7270e11 0xac2434b57829e)) (q (w 0xdb41a14b598916 0x2d762568b5896b7 0x15e25afc1d50791 0x11a42bc4b618a12) (w 0x26543494b6388da 0x2d960e98800932b 0x18543348961064e 0x2d9e44c878d0f5a)))) (q (q (q (w 0xf625b4c5af0b49 0x1de433a472d8e5a 0x7544004b6b8c26 0x2a2e44a8a8b0636) (w 0x14a257bc43915ed 0x1cc41ec4b6d82ba 0x2dbe19388008e63 0x2dc619381bf076d)) (q (w 0x5740a78b45112d 0x2dce36e81a8968b 0x1d723a7c74f07b1 0x2d3c349475d8ece) (w 0x2dd64c588a8969f 0x22924f6c9ed1149 0x7545184b7596ea 0x225e1d4889696ef))) (q (q (w 0x175c2ea806b0889 0x2d3e5a7834296f3 0x149a5bdc35b078d 0x15fa58ac693162a) (w 0x26325bec57d09d6 0xe141aa4b7f8a9a 0x2e0e04781a89703 0x23c3ef4b85829e)) (q (w 0x124425e847b170f 0x1244257896a9713 0x194e2ce865292d7 0x196232bc59d0cad) (w 0x79c16946598b3a 0x93e0f2824e85a7 0x942129c1e504a5 0x78c106425183ca))))) (q (q (q (q (w 0x26a62cc89a8841b 0xb4232ac59d0ca9 0x166c30342d183ce 0x170e2cc85c28c0f) (w 0x180a305c59b0c15 0x166c30246038b36 0x17162cc85c48c0b 0x2ac256dc3af15b5)) (q (w 0x167458e4ab18b3a 0x162e0f4858a963b 0x25ea11fc1dd047d 0x1654326497b8d36) (w 0xfc61e783f08c9b 0x16f2218c3d10861 0x16442df45bd8b22 0x193e2ca864e8b7f))) (q (q (w 0xb32325c5950c95 0x77c16542cd83be 0x81e0ed82068597 0x17b22f8c5930be1) (w 0xf4c26345ed8b26 0x13261e984c8898f 0x82211ec1dd0479 0xf3c1f7420983b6)) (q (w 0x16260f0858887df 0x2b222c3c1e10b0d 0x15b45914ac98b36 0x26ae1d189aa9647) (w 0x269a4c0c69b1301 0xddc57f49a7874a 0x2c7e2ae8b1e95ff 0x122504c3a91411)))) (q (q (q (w 0xeb458c404989fe 0x108e1e884229633 0x27a24b8c69912e1 0x1ab400049e993ca) (w 0x1abe35780008d5b 0x2352c6a50001 0x1aa400046a78d4e 0x1aa636f81ea8003)) (q (w 0x7aa36fc6e103d5 0x1b940f546e18dc6 0x7ae37381ea8dc7 0xf62372c72b07b1) (w 0x1cec20443d98e5e 0x102639c84088dcf 0x1a4a22ec74108b9 0x1f0436646938faa))) (q (q (w 0x1b9e3d986e68d9b 0x1b3a22ec79508b9 0x1c9c36046cf8ece 0x1b1e39386c68d83) (w 0x1da2368c7270da1 0x1ee437547278f72 0x1bc63dc86f08dd7 0x1b7a352c7bb0d49)) (q (w 0x1eec37246df8f76 0x1a9e3d586a68dcb 0x1cb2370c7ab0dc1 0x1e2c000472b8f56) (w 0x1b8e3c586e28003 0x1ab21ecc78b07b1 0x1d9439846ad8eca 0x1bde38e86f68e5b)))))))) (q (q (q (q (q (q (q (w 0x1aba38dc71d0e35 0x78c00746af8e3a 0x7c60f8800e83c7 0x3a0f4c1e9001d) (w 0x79c00741e583ca 0x7be0f7800e83cf 0x3a38ec845001d 0x222c007472f90fe)) (q (w 0x1ce6443800e8e63 0x3a39dc823001d 0x220c0074741911e 0x3e3ee800e8ecb) (w 0x7fa003c00703fd 0x340ff400b8016 0x7fe1ea8588801b 0x7fa2c3c3d50b0d))) (q (q (w 0x163c2c341ff8b1e 0x162611389a88b0f 0x2b223b3c4e71639 0x1a644d5476988d2) (w 0x1e562b68b0e8f17 0x1eae2848517166d 0x1d123d9c3e9090d 0x171431447b9941a)) (q (w 0x1eee533826b03e6 0x54c5ad47c193ee 0x1f762b688468fab 0x208e005800703cd) (w 0x2c6a422c361076d 0x28343e6487f864e 0x221e2148b169107 0x260a445c46d0c4d)))) (q (q (q (w 0xc9c1dd488f880a 0x26ae2fe89f69353 0x2b262da85b71305 0x2c3e1aa806702dd) (w 0x186258bc97d0e3d 0x1ab437f4b37932a 0x2d6e50d81a88dff 0x1f4c3ae8b29108d)) (q (w 0x2e360d488469717 0x123424380650891 0x18a41358a66971f 0x9bc3034b918c46) (w 0xdd43584b938d0a 0x258451783b8972b 0x1f7c0478846972f 0x2e6624884bd08f2))) (q (q (w 0x2e6e2dd85b91305 0x11e24cac9950c25 0x2e1e24884bd170e 0x15f25cec5451651) (w 0x15842598b9f839a 0x18643bc86769743 0x2e9658b83ba9747 0x23c5adcb5b08f1)) (q (w 0x12645ad4b45968a 0x8e44c14b5b811e 0x2ea61c38686974f 0x2cda5d5c30b16f5) (w 0x130429c4bad8bbe 0x2ec622f8534975f 0xf2a5d9c7dd113d 0x2ede1438bb586b6))))) (q (q (q (q (w 0x29243de861b0cf2 0x184a5dcc75b0eae 0x2d5c29447798ef2 0x1754210889f16af) (w 0x20944ef8bb90fba 0x229c2ba8a930aba 0x227c2488b6b0bbe 0x22bc454853f0a9a)) (q (w 0x277e45183e70ab6 0x1e3c5dcc9f50cf1 0x2de444c896b145e 0x177c45389df0bba) (w 0x14fc45485af16d6 0x22ac31e854d0aba 0x228c1f3855b115e 0x277e2488a93114a))) (q (q (w 0x23604683ed08f5 0x25f25ddc4c50845 0x177433a87bd13fa 0x22b431e8b79177b) (w 0x22742b58a931156 0x2e2a5dfc89f095a 0x14fc5df88a713fa 0x156c457855d104a)) (q (w 0x277c256889d0ad6 0xf9c2a6889f115a 0x2dbc33249df9146 0x1f0c4be897716ee) (w 0x226451786790f7a 0x2efe0858b3a96ef 0x20040a7889513fa 0x2ddc0d781d5108e)))) (q (q (q (w 0x16bc457863d104a 0x14fc4548b7d0fba 0x22ac2a6889f0aba 0x229445183e70ab6) (w 0x14fc5de89f696ef 0x156c45788ab0c7a 0x277c5bb88a307ce 0x153444f87dd115a)) (q (w 0x19e23eec8a307ce 0x2c5c1db49df8f7e 0x2dde2ee8626962f 0x19e43ea86310a4d) (w 0x2ef6318867896fb 0x16bc5bc85dd16d5 0x18f428f88a51526 0x17742ea4bc19156))) (q (q (w 0x2f1627386849787 0x15141bb89cb0cf1 0xe4434249cb8c7a 0x2f262dd8982978f) (w 0x176c5e5c2670c15 0x21fc4004bcd8baa 0x25843e381d30e4a 0x15141bb89cb0cf2)) (q (w 0x21fe0d7863d1132 0x22524e5c7dd0af5 0x20040a78bbf977e 0x73c0ea8825108e) (w 0x1a1c5174bcf835e 0x184c1ad8b1f0bba 0x1c7c3c683b712d6 0x229454585af12fa)))))) (q (q (q (q (q (w 0x6bc4fe8bcf1132 0xf9c2bc857b0922 0x22a445687dd1146 0x2f462ee8612979f) (w 0x2d5631e85df16a9 0x2f3a5e9c02903c5 0x2f3e45183e70a22 0x228c1f385111395)) (q (w 0x2f562f98b789397 0x2094047814f16e5 0x6bc0e48b73908e 0x2342118b9897af) (w 0x228445287d30e92 0x1f7c4fe84c510ca 0x134c2bc8491097a 0x22ac3ee8ad7113a))) (q (q (w 0x2dca5ccc8a307ce 0x1f3a5b9c1af039e 0x22942da83eb0dce 0x20045cc80370a1a) (w 0x1f7c4fe849117ae 0x2b5c44e8579097a 0x2f5c44e46e78fba 0x15e425e87df15ae)) (q (w 0x167c5c488469733 0x167e31e86650c66 0x17cc3198585114d 0x22bc34286870c76) (w 0x1d241db835b0b3e 0x1f4c38f87ad0f3a 0x167e0d7897d0f9a 0x22925c4c10b1129)))) (q (q (q (w 0x2e6440083270b3e 0x27f45b988990dce 0x22742bc84bd0fbe 0x144445587dd15ae) (w 0x228c1f38bcf1396 0x2d54454459f915a 0x25ec5278b208dcf 0x20024e5c63d0b0a)) (q (w 0x12fc0e98847177e 0x1f742bd81af0af2 0x41459d8846949f 0x51c527847f15f6) (w 0xf9c26585350a72 0x15ec0d785791146 0x17544534a4f8fba 0x2ccc5ac886696ab))) (q (q (w 0x293c44f4b998a66 0x211a527c9fd0b3e 0x51c0d786dd1706 0x1b643a38b86977f) (w 0x1b745c14bcf9706 0x1f4c3a48b8697af 0x14ec210889d108e 0x15ec56b889d177e)) (q (w 0x1f742bc84bd0fbe 0x12f45e787de970f 0x227c5c38a4e977f 0x2dd22cfc9fd0b3e) (w 0x14442cf4a4f8c7a 0xf1a2cfc8a307ce 0x7e41768381056e 0x29ca07ec0fd03ea))))) (q (q (q (q (w 0x172c04482030bc6 0x1c2452681a3060e 0x1eb416382bf0956 0x18ec33287030f6e) (w 0x161400880fd09ee 0x2a2c0b681150b5e 0x41406d88a5112a 0x7540e7884715f6)) (q (w 0x219444d88a11146 0x1a421081af0d22 0x22a429a847f028e 0x15e425787df15ae) (w 0x14e4512898d114e 0x219a07ecbb30af6 0x228c57d8ab50226 0x29244b588a4856f))) (q (q (w 0x200419389790e46 0x1f7c07e8899056e 0x2b5c257847f1152 0x14d429c8069144a) (w 0x15ec0d788ab1766 0x14445d984cb0af2 0x1f7445183e70b3e 0x17a44c140fd915a)) (q (w 0xa1c30d42b78bd6 0xc2c32f83cd0b3f 0x198c3c687ad0cd2 0xe0c1e547238f5a) (w 0x2e4c34047dd855a 0x10840a3853a90cf 0x2dd6210853492d7 0x1f225c3c43b1799)))) (q (q (q (w 0x54c5be4b9386c6 0x1ad430d4b7d8a8a 0x2e143ef46b58776 0x75c2558b85908e) (w 0x21fe0d7887f0d26 0x22644b089a91001 0x26a60d781cf0392 0x27a25e6c2f30d0d)) (q (w 0x21fc45789e9957a 0x1a4c39289a9104a 0x12cc23484b11152 0x22ac45680fd07c2) (w 0x2f661798656979f 0x1c944d4c1cd1351 0x21fe43f8693104a 0x15e45edc46d13ed))) (q (q (w 0x228c43f88a90962 0x3f445689fd15ca 0x2f3c2bc487f9156 0x27f443f88af0abe) (w 0x227c44e80fd15ca 0x2f3e15d835490ff 0x1e8c2924bdd828e 0x229c21489ca8f47)) (q (w 0x22944fb85d51152 0x11b423084670b16 0x22b407e88ab1146 0x162c3738b5497bf) (w 0x124422f84690962 0x22ac4518bdf0afa 0x1b9e28488ad01fa 0x157c2be846913d1))))))) (q (q (q (q (q (q (w 0x3f41f086e7115e 0x1b9e43f889f113a 0x27a63408bd90d0d 0x13225aac4610ba9) (w 0x16142e544c98e9e 0x2f6635787368e9f 0x15962b2856707cd 0x2c1a2b3c6b10f11)) (q (w 0x2f7e4f48b0789d6 0x16ec30d82190cc9 0x2f8e2ef867497c3 0x1c122f6c7870bd9) (w 0xf744f447058b5a 0x103c20586228f0f 0x189c20a862497cb 0x2fa6159862897cf))) (q (q (w 0xf2a5f5c463088d 0x10e42ea4bed8396 0xe4c0054bef8bea 0x2fce15983cc97e3) (w 0x2fd622d84510b95 0x93a5fbc6b10eed 0x14e4343834d04ca 0x2fee31e8be297f3)) (q (w 0x175c4f484e717f1 0xd5a5fcc5f31552 0xb941694bfd870e 0x30061ac835717ff) (w 0x300e20984191371 0x934602c16506ad 0x302638f83ba980f 0x18aa605ca710af9)))) (q (q (q (w 0x2dbc5894c0d8bba 0x2e5e5cb889896df 0x2dc64128a2f16e1 0x209444c81c1172d) (w 0x2dc45b24b978fbe 0x7aa5b2c899172e 0xa441da4b718516 0x192432382b7064a)) (q (w 0x182a1dac67b0cf2 0x26a45b24647848a 0x176c32385d496cb 0x50c50e81448c8f) (w 0x14442bd4a1d8792 0x12dc2bc4b979816 0x142428b8b6e981f 0x12dc25880fc96df))) (q (q (w 0x2d942bd4c118af2 0x1c945b78c111152 0x22bc45588990d26 0x28bc4ef4b65915a) (w 0x22645b2853f0aa6 0x22b445788ab0c7a 0x1b9c28a89c693bf 0xa1c2d68c0c9827)) (q (w 0x27d41dd86650cea 0x1f3c3e6872512ee 0x72440083270d26 0x21fc1ed83dd0ad2) (w 0x304c0d785730aea 0x22bc455863d08e2 0x2de2606c53f115a 0x17742b08c159526))))) (q (q (q (q (w 0x19e433a88a7145e 0x22a43e689f517f6 0x277c5b2853f181a 0x22b423888ab0c7a) (w 0x30424efc899115e 0x28be07e887f0a9e 0x22bc4558a8b1625 0x14244518b97115a)) (q (w 0x304a545c471145e 0x28bc545854f0ae6 0x2912517c47101fa 0x1f7c545c08f1712) (w 0x7540eb88471002 0x28bc28a89c7035e 0x14245274a2f93be 0x108429d4b658af6))) (q (q (w 0x2e0c4b584789713 0x2d940d78847011e 0x22b43e987490d6e 0x22a424c88af1156) (w 0x2dcc373496b945e 0x2c443ef896b113e 0x2d9607e89df08e2 0x153c373857310fd)) (q (w 0x1b9e23880fd16ca 0x2e0c4b5814f113d 0x75c41288470fbe 0x277c58281af039e) (w 0x25ae37387d30d6e 0x13543b685870c65 0x2c4c15b86b10b5e 0xa1c1858be10c36)))) (q (q (q (w 0x15fc1e583c90922 0x1f3c4bb8a550c7a 0x2d962f587d11492 0x142c24c8be1056d) (w 0x75c40087df149e 0x20941bc8b6503aa 0x219444d88a10aa6 0x29243e7897713be)) (q (w 0x1b9c28a83fd0fa2 0x19e41ad8bfb0cea 0x1f344fa896b0a7e 0x22b431e8a2f1152) (w 0x2f024efc8af1156 0x15a44d4857f0922 0x2fec45389df113e 0xf7428a896b0a7e))) (q (q (w 0x27d438f86e707b6 0x28bc45487cd12fa 0x22bc45684711156 0x11a41f089e88dcf) (w 0x25ae582857d01fa 0x29244538bd116f1 0x12442d787d11716 0x15fc45488a51526)) (q (w 0x209444f85151826 0x27742af85630aa2 0x11c4451896b0a7e 0x2dc24b5c8ad0dce) (w 0x25fc1dd872d0c82 0xc9c2dd85b914ea 0x226c450889916ce 0x25dc4be81af10ca)))))) (q (q (q (q (q (w 0x277e34987250f9e 0x75c4238b830fbd 0x1adc28b880113be 0x15e43e981470a12) (w 0x17f4234853b1152 0x1b9c4f485dd08c6 0x25ac0d788ad1156 0x27a2517c44d07c2)) (q (w 0xf843738a758bfa 0x1eac30883ba96cb 0x6bc44c89df064e 0x25dc28b88010a12) (w 0x184634987250f9e 0x209430881d71709 0x1a4c35b87251352 0x21fc5b288a90fa6))) (q (q (w 0x3f42268a2f113e 0x6bc45688ab08e2 0xd6c585461192d6 0x258459b47ab8c76) (w 0x211c545880090ff 0x27a42ee887f03aa 0x12441ee896b035e 0x12e43ef8c111152)) (q (w 0x184437385150af2 0x21fe2f98c148c23 0x158c412853f1715 0x1b9c3088551113e) (w 0x1314084842292c3 0x149c29481a70986 0x74c4238801029e 0x21960d788651142)))) (q (q (q (w 0x12645b9895f0c35 0x22942d788650fbe 0x1f4435b875d1492 0x229c43f88a90fa6) (w 0xff4412889f12c2 0x27742af85630aa2 0x228c4b586110a7e 0x22b445586e708e2)) (q (w 0x51406b81028c23 0x2a9c1db40d78286 0x286c23c46e792fe 0x228635887a890cb) (w 0x17542ed846d1795 0x1b84379823e92bf 0x25ae159862692c3 0x259a4efc5f50ba9))) (q (q (w 0x188a4b3c4eb08ce 0xd8c1db4a2f8bea 0x2a9e21c8b389517 0xd4c1ab80e105a5) (w 0x1aa4378823c966f 0x1f3c52a86328de3 0x184c2108bc29673 0xbce179865896cb)) (q (w 0x3f232cc2630569 0x17525b3c3dd07c2 0x29c44dc4b719526 0x2e162618bba96e7) (w 0x1a0a517ca71145d 0x42c0d34b8b8bba 0x11b423185349777 0x2f0e23383e69783))))) (q (q (q (q (w 0x1a0a5e5c07b017d 0xe0c1e34bd18bfe 0x304621087b2981b 0x26325bec36d16f9) (w 0x21c5c64c1389c6 0x22942c285a4971b 0x1be260bc48707d2 0x10c237cc2970dbe)) (q (w 0x263239ec9f90e7a 0x2e3260cc4f109ce 0x17e44f44b8d828e 0x18c2454c1b87ce) (w 0x304e2758c12983b 0x2e624efc43513bd 0x3d40734b9981c6 0x1b963728734983f))) (q (q (w 0x308614582910d61 0x308e2db82030b4d 0xd4a612c2f90cc9 0x1e9c3254c27870e) (w 0x118457a47a78e5a 0x2286450864a9853 0x121a615c4630c45 0x128c5464c2d89f2)) (q (w 0x30be2548af8951b 0x17cc6018b0707cd 0x30c61f98b8e960f 0x2e423ddc4630f75) (w 0x1eec4fb4c2b9856 0x30ce210848e8f77 0x16924c4c9890cd1 0xb145594c35880e)))) (q (q (q (w 0x30e632a84f6986f 0x29d261dc23b0ba1 0xf843034a7587c2 0x27845cc8534987b) (w 0x2e8457749e18866 0x22745b381730afe 0x2e660e688a30c22 0x22644558b6f1159)) (q (w 0x5cc2bc857d039e 0x228c308889d16ce 0x2bbc2bf4b6f915e 0x5cc5b78561187f) (w 0x228c308889d16ce 0x2d9c0b98a169883 0x3f44518611113a 0x9c26885069887))) (q (q (w 0xfcc622ca1f000a 0x22745b38173188f 0x15cc62188a30c22 0x15842a980fd1882) (w 0x293a5b7cb9916de 0x2d9c0b988ad13ee 0x14244518611113a 0x293c2ee8b46949f)) (q (w 0x151428a88ad0c7a 0x2dbc41288af113e 0x229c5fd88ac949f 0x22a43e689f50baa) (w 0x2094457889f0a8a 0x15a42308a9316c6 0x5cc527857916de 0x184444e88a316ce))))))))) (q (q (q (q (q (q (q (q (w 0x229c3b98c169733 0x2e6431185ad16e2 0x2dbc2b4846116c6 0x2d9c0b98a4f0af2) (w 0x1dce308889d1146 0x2e324e7c9cf0689 0x6bc27c85370dba 0x10cc2be84870916)) (q (w 0x2d9c0b98aef0a9e 0x1dcc4518611113a 0x4145228846949f 0x12342438afd010e) (w 0x22745b3817307e6 0x3f40d788a30c22 0x293c2bc857f0a9e 0x22744518b6702e6))) (q (q (w 0x15e23b9c7730c22 0x1dcc4554a4f8a2a 0x2dbe4ee8c1a8ee7 0x228c5b38b718a2a) (w 0x16144f64b8d8ee6 0x5cc24683e9114a 0x228c308889d16ce 0x211c0a781a9010e)) (q (w 0x15f40d789a9104a 0x22745b3817313ba 0x22a43b988a30c22 0x22b434984ab0e4a) (w 0x26a62068b8e914b 0x2e3445388a507b6 0x184444e8b6702e6 0x2296455889f1146)))) (q (q (q (w 0x228c07e89dd14e9 0x300c5c749ed8ee6 0x27b45c6c3db081a 0x22745b38173114a) (w 0x22963b988a30c22 0x10843e9875d16ad 0x14fc44f83f3090e 0x15e42b1882513ba)) (q (w 0x228c5b38173114a 0x22963b98611113a 0x15e44f0c9e115dd 0x5cc3b988a50aa2) (w 0x184444e88a316ce 0x1dce34a88ac8c23 0x2c62452c8af0c22 0x1a6c45649ed8216))) (q (q (w 0x2d5e3088b199152 0x228c20c89ab15dd 0x188c2fe8aee96cf 0x229a5b3c8a316ce) (w 0x1b545068b2910fe 0x20943ef814f1706 0x75c29f855f108e 0x15fc2bc81af039e)) (q (w 0x22b434e889916ce 0x2294308889d113e 0x2d144234b6796ae 0x229c4128429037a) (w 0x22643428b070736 0x146c45688010d3a 0x124444e861109da 0x228c538855b0962))))) (q (q (q (q (w 0x1e023efc4bd0fbe 0x2cfc60a4b458e92 0x53c5df8429114e 0x22640e78847104a) (w 0x15ec0d788ad0d3a 0x29c4258855b0fbe 0x228c4528b5716ce 0x1f7e308889d113e)) (q (w 0x188a44ec6b90689 0x2bba44fc3e708da 0x22a445288a314ea 0x277430888ad0d36) (w 0x1a6c45484ad171a 0x1f7c30888a3115a 0x311c24648a7914a 0x15e44ee855b07e6))) (q (q (w 0x276434e889903ae 0x22b445288a3114e 0x2c6244cc7df0c22 0x1f7c3088899095a) (w 0xf9c271842a8fbf 0x228c5ef85fd0be6 0x1a6c45485150aa2 0x18443b988af115a)) (q (w 0x12b44f048998fbe 0x1a6c45788a90aa2 0x228c44c88ad0d2a 0x22ba44cc7df0c22) (w 0x18442bc85510ee6 0x2fe23b9c8990fbe 0x162c21585350882 0x154453884b10996)))) (q (q (q (w 0x1a5434d88af1152 0x18444518773115a 0x154456b458b8fbe 0x1a6c45788a90ee7) (w 0x22642c588ad0d2a 0x1a0a2c5c6110fbe 0x1a3c5d1461184d6 0x16ec19486688fbf)) (q (w 0xbc409f48998d1e 0x22960a985269147 0x231a453c1b51091 0x9241ac48ad864e) (w 0x2c661b6867a93c3 0xada59fc2370501 0x1aba5abc5b90b76 0xeda5b3c15502b2))) (q (q (w 0x19e25ccc31f06e2 0x2e8e1b883b705ba 0x2efe0ab815b0d59 0x2fe62b0855d07cd) (w 0xc741db4c158af2 0xb941ac4c1786ba 0x2c4f54c1b86ae 0x1a1a620c8bd001a)) (q (w 0x25d43e34c438ab6 0x31060038c4092eb 0xa0a623c3910d0d 0xaa41404c498132) (w 0x313612483569897 0x313e560820d0509 0x14d2576c4eb15d9 0x2322628c53b01c6)))))) (q (q (q (q (q (w 0x94c13e4c538d0e 0x175c231844498ab 0x22f46204c578bb6 0x3166257857c9883) (w 0xabc62dc32f0799 0xe4c19683c898bb 0xe440b0819898bf 0xe5c1c98c4098c3)) (q (w 0x8cc20e804698c7 0x89c1064047818e 0xe0c1c08c408467 0xd5c070835298cb) (w 0x27c23c88b698cf 0x20a634c691010e 0x31ae0cb819904da 0x31b646184990fc1))) (q (q (w 0x31be196832f1881 0x31c60a7856d0351 0xa12639c4e70cad 0x27cc29c4c758402) (w 0x31e6162863498ef 0xb4a530ca610c25 0x264c30d4c7b85d2 0xa745204c7d8ba2)) (q (w 0xc4c5594c7f83e6 0xe82559c6910d1a 0xd845594c8185ca 0x79e06e81e69567) (w 0x14f429d84e51785 0x320e4bb86649787 0x3002146c28d03d5 0x78c1424c85848e)))) (q (q (q (w 0x1ac6274c8783ca 0x281c1a14c898916 0x322e236860a940f 0x2f0a646c3e90b55) (w 0x323e247848b0816 0x1762648c5850c65 0xfba649c4210bba 0x18da372c3cf0dca)) (q (w 0xb141814c958f3a 0xf542c78a72992f 0x326e1568c0c9933 0x274c1ac836310dd) (w 0x199264ec1e703ca 0x18f438a8c9f94da 0xbce33e82f29943 0x182a33ec3b7041d))) (q (q (w 0x124430c4ca384de 0x329e5368676994b 0x12a45c8840f0919 0x15545e28c768953) (w 0xd9c1a0455587ba 0x5ca1b3c3a9057a 0x2f162bf83a98aba 0x1732654c6010d0d)) (q (w 0xb145594cab8b0a 0x1bc0388a729567 0x32b62c2863480e3 0x32be2eb84630bb5) (w 0x2912658ca250b15 0x126430d4cb38216 0x21440a6882e996b 0x53441d4cb7919e))))) (q (q (q (q (w 0x175a65cc8db10ba 0x1a5c3094cbb8bee 0x15fc0c58568997b 0x328c1ab4cbf8af2) (w 0x1a4a651ccaf0bae 0x1bd2567c363159e 0x23ca660c23d0d5a 0x1cc2661c7f5054a)) (q (w 0x331649b800b000e 0x331e14f8299000d 0x332614f82991045 0x9f2665c8570019) (w 0x78c005800703ca 0x215c666c00b000e 0x2c003886e999f 0x1c38e486f91aa))) (q (q (w 0x334666588570016 0x2122669cc41075a 0x189c46149cd939a 0x11e266ac4910932) (w 0x1ee634885290f72 0x332c62083ad199d 0x1c72665cc41075a 0x9f4014806118ce)) (q (w 0x333e12083570502 0xa0413e806117a5 0x904633824117a7 0xe0c66bc24106ae) (w 0x27f4197832d1996 0xeb41d588b09997 0x21be006886e99b3 0x332c4e6ccd91399)))) (q (q (q (w 0x1ee621487b89997 0x331c005800d0e39 0xa6462083ad10ae 0x332e665832f065a) (w 0x314e29f854518a5 0x792665cccb13f9 0x319c5e94cdb848e 0x33360068ccc99bb)) (q (w 0x1ba266eccdd06ad 0x268e4d186e9874e 0x14be29784e509a1 0x1a0c66fc4f10cad) (w 0x29ec3324ce18d0e 0x1a3c653866494f7 0x2c00689d4994f 0x2f4a671c8eb000e))) (q (q (w 0x16bc6414ce5853a 0x16bc6534c838f86 0x332c4d14ce78bbe 0x18a42348a669997) (w 0x133c2834ce98c4a 0x33b6072853c99d7 0x9f2677c2eb06a5 0x169a678c2290446)) (q (w 0xe3c59b4cf38ede 0x2b46568865699eb 0x175a67bc5ff18fd 0xd5a67cc2430bf6) (w 0x33ba67dc241157e 0x2b4432a4cef85c6 0x7ec2fb8a408cab 0x33f6538862895a3))))))) (q (q (q (q (q (q (w 0x83267fc5f30c49 0x1cb41464d018446 0x1a3c44c85b915d2 0xa9c52c8b96851b) (w 0x1ac43b681fe9133 0x1db6214847683ff 0x66a52cc42908f1 0x340e2b0857d08d6)) (q (w 0xd52682cb4508f1 0x15a2683ca6b05a6 0x22fa684c57b15ca 0x1d0c2044d0b8b0a) (w 0x125c01b85b508f6 0x11ac04244098d22 0xf22235c0bf018a 0x11b430344978702))) (q (q (w 0x1a1434182491a1b 0x34461778d0f99de 0x1b6e1e486db0799 0x268a689c8031996) (w 0x334268acccb079a 0x345414f8299092e 0x268c4fe87fd1996 0x125c1d68d12892f)) (q (w 0xd4224bc3351346 0xa7c0068381059e 0x1c72689c2770532 0x20a68ac9eb075a) (w 0x11be0ca819908de 0x176a62bc24918ad 0x33c46664d178492 0x15a268cc3830702)))) (q (q (q (w 0x280a68dc3db07ba 0x9dc1e54d1d8bba 0x2c1268fc38717fa 0xeb442e4d219a36) (w 0xf2c4d14d239186 0x22646738d229a4b 0x231c46489a3117e 0x7dc462863d1182)) (q (w 0xeb446388c919a6 0xe1c1ad89fd1402 0xf3411882230616 0x34941c1838119a6) (w 0x339c42c48999346 0x92442d8ce91a46 0x218c42f8a7919e2 0x8c442488610636))) (q (q (w 0xe04669889919cf 0xd6c4d18383070e 0xf344fe84971a4a 0x5842374d259346) (w 0x347442d446f8012 0x14a45fd86750842 0x51c0b488530a8a 0x1ebc4fa87ad0eae)) (q (w 0x16bc42c4d1d94d6 0x207c68e86651a4f 0x218442f8a7908de 0xa64152830b05da) (w 0x216a68ec8630702 0x34741e44d298bbe 0xa9c69186910d1e 0xa6414f8cd30702))))) (q (q (q (q (w 0x34764fe89a31a4a 0x34363418d0d0d09 0xf241248d2b85de 0x22fa696c38118ce) (w 0x19d43de8a4d1956 0x181445c85df18a6 0x8dc12481691182 0x18f43478c6706aa)) (q (w 0x231441383ad1192 0x348c17688c708de 0x34741d682cf0702 0xa9c14f8cd31a5a) (w 0x268c69282a50532 0x34741d686db13fa 0xa9c14f8cd31a5a 0x27f419a8d250532))) (q (q (w 0xcd436d446f9346 0x22fa36dc3ad1346 0x16bc5b549af935e 0x124429f88bf0c7a) (w 0x14242bf857b118a 0x92446085df135e 0x231c185868f19de 0x268c1538d23050e)) (q (w 0x14242bd49af93fa 0x26bc68788c898a7 0x7e41d689fd054e 0x268c1c086db05de) (w 0x1b6e4d183810796 0x26be13e824919d1 0x226414c829f19a5 0x1b6e4d189fd0db6)))) (q (q (q (w 0x22661c08d110791 0x124424c8b5910a1 0x173c30c84211957 0x1ef43e28a4d1492) (w 0x14fc5fd885e9a1f 0x15ea68ec85b0d1e 0x218408b8d1d0092 0x343c13a8277092e)) (q (w 0x8dc123846f03ca 0x216c44c88630bbe 0x348c14c829f19a6 0x268c15287db054e) (w 0x1a3c36d828713fa 0xe041e482e306a6 0x27f414c829f19a6 0x26841a940499346))) (q (q (w 0xcd41e482e30092 0xa7c66983810db6 0x1264d189fd0532 0x3344237c20b1891) (w 0x3126120824703ca 0x9f404c809703c5 0x214a0f1cc490502 0x215c29f85451322)) (q (w 0xe046738cd09893 0xf341ad8383070e 0x268c36d80490796 0xf9a024c9fd092e) (w 0xa0a24bc4b30972 0x3342673c027005a 0x32ea687c2a3053a 0x115c4474d1d8486)))))) (q (q (q (q (q (w 0x184c12e821905b6 0x1a5c30a86770cea 0xa0c0318252911f 0x8a411181f319e2) (w 0x34b62d786149a4b 0xf1a697c03d0279 0x2f345544d31870e 0x27743434bcd8be6)) (q (w 0x1f4c3a484789a67 0xa0269ac56b0852 0x1a40b64d37810e 0x211e68788469a73) (w 0x15e2687c39103b1 0x17cc3414d3b94e2 0x34fe21488529a7b 0xf9a6a0c4290a51))) (q (q (w 0x59c29c44bb8976 0x1a5c2ef89949a87 0x1ccc01b8126932b 0xa4c1e386b10616) (w 0xc5c4244d45850e 0x5f40bd86c7024e 0x10ec2454127806a 0x18542dd8860862f)) (q (w 0x217434b81270f32 0x1e5c30c41278ce6 0x127401b80af0d7e 0x1ff409386b10e66) (w 0x5fc1bd83790a2e 0x210c2a4817b0a8e 0x217434b8855109e 0x122a01bc6730a12)))) (q (q (q (w 0x1f42093c4af0136 0xa020bdc585130e 0xcd44e646bf8532 0x7ec1378a408f2f) (w 0xf741f084be930f 0xa641cc83c69a8f 0x18e031827c9a93 0xf842ad86070d15)) (q (w 0x353620b80449a97 0x353e1cb839319a1 0xa0a644c09d1911 0x144c4e3406380c6) (w 0xab46684d5187b6 0x89c1414d538562 0xf6c2544d55845a 0xf6c22489688953))) (q (q (w 0x35661d6885a9aaf 0x79a5ddc1b11775 0x356e1aa8357048e 0x2cb239fc6f70e7d) (w 0xab46204d5d8492 0x17c0424d5f8562 0x26462a9899080bf 0x35862be851102e5)) (q (w 0x1da2576c51515d9 0x13c4179476984d6 0x1b6e36d8cd885e7 0x1822297c0e30a5d) (w 0x71c62f46098b36 0x31760e88c5c98bf 0x2ba25b6c56d16d9 0x344114ae98d2e))))) (q (q (q (q (w 0x1c5634a87149047 0x33da56fc69715bd 0x15ac5944cd983f6 0x2e0e2b78b829653) (w 0x26925cec56b1739 0x104c5c649a58ada 0x2e6634a8b98971b 0x326260bc3a3182d)) (q (w 0xf4c2644c9983c2 0x1e9e2ca87a68993 0x322239ec3d10e79 0x7746604c898006) (w 0x2ace0df8ab29983 0x22622aac3e50aa9 0x7cc568489983f2 0x262e34d898a95a3))) (q (q (w 0x1dfa589c6951625 0x1a5c5b5477f8ad6 0x2d6e2b78b5a96d7 0x1c825f0c69b17c1) (w 0x164c15b47218d32 0x2d5e2c88b56856f 0x2e4a5d1c6991745 0xe8c5674b938746)) (q (w 0x2b262c88ac88747 0x1c8a204c3eb0811 0x1a7459347238d36 0xeae1d589a4959f) (w 0x31fa4d2c69b17f5 0x246424b2783f6 0x221e2b5888697f7 0x2e4a63fc3db10fd)))) (q (q (q (w 0x1a641d14b938d32 0x102628684088747 0x252642c2670c0d 0x303204ac6a70d7a) (w 0x14c422446bd94a2 0x2354437444980d2 0xc002816c90df 0x358e1548cfc99ef)) (q (w 0x23846b2c3770e41 0x35a62c285a69acf 0x260a6b5c43b191d 0x29441e34d6d8bc2) (w 0xa941538c6c9adf 0x18c133825298db 0xf6c5334d7184fa 0x21c10082829ae7))) (q (q (w 0x35de22f84449aeb 0x35e62cc859b0c49 0x2f4a6b9cd730b89 0x75c3ed4d7b80ce) (w 0x1c2c1954d7d8932 0x16bc4ae432b8dbe 0x12fc2bc470b9292 0x35fe1ee83e109ca)) (q (w 0x175c2ea806b049d 0x36063768206849f 0x1c722decbf70b79 0x1c525fbc09f013a) (w 0x15d43424d8386da 0x175c657860a9b0b 0x25142d789589b0f 0x25042d7894e9b13)))))))) (q (q (q (q (q (q (q (w 0x321e0068c869b17 0xa6414f8cc70016 0x2c00687409b1b 0x14aa6c7c93b000e) (w 0x10a42e84d918852 0x36561ee83fa9b27 0x2d8c6cbc4fd090d 0x12b431387c10f76)) (q (w 0xa9c6bc81d70146 0x138c0a04d99800a 0xa0a07ac0f501ce 0x9f412480631b32) (w 0x333469889af0b82 0x212c5028381181a 0x366e1538d790f2e 0x11e43248bb90e89))) (q (q (w 0x1ccc2a284290d62 0x111c29d84d310a6 0x1244258857514e2 0x17742f285e70c4e) (w 0x213c6bc86910d1e 0x214442d88551086 0x2ee653c885e8e8b 0xc6c2048745194e)) (q (w 0x1f6c42881d50ffa 0x21646cd81e317ee 0x92404385ad10c2 0xa0c03189af069a) (w 0x218c1ad884904fa 0x8441c2881f1a62 0x28141c08c0d199a 0xa9c6bc87971096)))) (q (q (q (w 0x1d165498a9a8813 0xa0405b84ad0146 0x18a467482a70492 0x333420482270416) (w 0x28146068d310702 0x1e5c42582a71af2 0x2a6e1248cdc8813 0x141208ce506ad)) (q (w 0x366e6bc8a4099cb 0x33a41188d73054e 0x212c1df8ccf1536 0x367620482a70f2e) (w 0x14bc1f3840f0a0d 0x29ac34285730ab6 0x35e41188ccd05de 0x173a6cfc3bf054e))) (q (q (w 0x8dc21480871a0a 0x88c67888530506 0xbbc63983330856 0x2844256868510a2) (w 0x17f46cf86290922 0x216c30686910bba 0x332c1df8ccf1536 0x36743358409054e)) (q (w 0x189a204c7971096 0x19ac2048ba91422 0x212c153860d1b3a 0x36c0b744098f2e) (w 0x33bc5358247199f 0x15443148231199a 0x19ac6bc860d1422 0x18c01380a29423))))) (q (q (q (q (w 0xbbc19982230506 0x13fc508868515ae 0x303c2e24a11854e 0x182452044ff89fe) (w 0x2844674823109fe 0x75c66584091af2 0x73c15383bf1536 0x13fe3cb884b0092)) (q (w 0x33941ab80db0229 0x332c1df84ff0482 0x1e5c42580490812 0x35542e08d9889ff) (w 0x3741ac824919d2 0x3344698800901b6 0x28141538c0d0702 0x212c024840909fe))) (q (q (w 0x75408a44ff8f2e 0x1242048ce71423 0x13fc15387971096 0x35541248d988813) (w 0x34c463283590b82 0x13fe00482a7140a 0x18a427f83bf06a9 0x273420483ad054e)) (q (w 0x6942148864981f 0x9240a788c110cb 0x2ae404782811172 0x12b42ba88b70146) (w 0x75c3f08c0f0922 0x41420483ad0d22 0x36c00482a719ce 0x27340d780df01ba)))) (q (q (q (w 0x2e0420483ad104e 0x284406e80db139a 0x102436d82a719ce 0x10240ea86da9423) (w 0x2ca429d88b8981f 0x19ec3dd87bd0eae 0x1a3c2ee861d0c12 0x34161d688c91182)) (q (w 0x2f0c45c814f0f71 0x189c66a84b1088e 0x22dc4608d791a0a 0x117c3dd47b9875a) (w 0x151445c853b088e 0x209c2e087b90a7e 0xe141a682351192 0x35e41ad83bf070e))) (q (q (w 0x9f412481f30db6 0xa9c1418087139a 0x1ee620483ad0fc2 0x15d43428c7315f5) (w 0x189431484691af2 0x1ee45028231135e 0x27c00f80990056 0x7d40f9820b0506)) (q (w 0x273450886db054e 0x26ba015c0030812 0x1ee617786291b0a 0x29045858b6314cd) (w 0x35e42848a6b02de 0xccc17780050006 0x22e45858a6895f7 0x29a64608d790852)))))) (q (q (q (q (q (w 0x173c63485dd19a9 0x1eb43a18a4d14d2 0x16b40e78afb0cd2 0x26446087e10f72) (w 0x9f414182370492 0x231c18586db0d1e 0xa9c672833305de 0xac6328a05181e)) (q (w 0x1d0e20483ad139a 0x17141ed8d9f14cd 0x1ee61538d791482 0x1ee43148d8519d1) (w 0xa041248a05054e 0x1b6c3a180291483 0x339419982ef1422 0x31945028c0f054e))) (q (q (w 0x10241d689cd0056 0x22dc04f8a408e87 0x339419982ef0e86 0xa9c0158c65140a) (w 0x284420486db075a 0x18a2015cc0f139a 0x284436d84ad0f72 0x31945028241054e)) (q (w 0x1d0e20483ad139a 0x28141a6834909fd 0x1d0c25686290462 0x10241d686db054e) (w 0xac4e682471a2a 0xa0c6aa820c89ff 0x1b6c15381d70146 0xa0a3a1c4090056)))) (q (q (q (w 0x75c05187b99a02 0xa9c3a18ce91a62 0x273412382410db6 0x13fe20484ff0056) (w 0x28464e6806106ad 0xa9c25682330c51 0xe0c1138ce89483 0x1845088bfd18ca)) (q (w 0x9f44e68409075a 0x284615384ff0502 0x28c05b87430c51 0x9f41408a411422) (w 0x102436d82a709fe 0x89c63244ff8056 0x2dc68a862918ce 0x102436d83ad012e))) (q (q (w 0x924140827d0056 0x1b6e15389cd09fe 0x92415387450501 0x31923a1c9cd09fe) (w 0x28c63384ad147e 0xa0436d87431a2a 0xac27f824904fa 0x10241d682a7139a)) (q (w 0xe0c1c08ccc8057 0x189c24085d48813 0x1b6e06d835489ff 0x2ea23a1c3291305) (w 0xac4fe47458aa2 0x17fc32a8bd09423 0x19942868bc88cab 0x351251fc68f0cce))))) (q (q (q (q (w 0x69405580ad023e 0x2ae3488499011e 0x2e6a08fc56115dd 0x18542a3854906f2) (w 0x290634786750cee 0x22aa534c37b03d5 0x18f449f4afb8c7a 0x33125cdc93b126e)) (q (w 0x343a089d30c7a 0x2f0e5cd80070016 0x175a5e4cc670e81 0x340f44bd18492) (w 0x303e2cb80070016 0x2452606c2991819 0x254a632c7f50932 0x2302634c9570c7a))) (q (q (w 0x95c3784cd59ab2 0x1b8438b837c99cb 0x1ef433b87971482 0x292430a85bb0f96) (w 0x209a38bc68f0f42 0x73c682c81f075a 0x2734024837b1ab3 0x1b8c38c437b9346)) (q (w 0x1246ac89a28e33 0xeb445c4d59939a 0xeb44624d8590a6 0x18dc6cec85f1b33) (w 0x13042e7877d14aa 0x14e411b82bb0842 0x27341ab83550a76 0xa1c38b88609b3f)))) (q (q (q (w 0xb4c31b8cef078e 0xebc15d834f10be 0x367c0b48a111a46 0x14fc338867319aa) (w 0x36141ad837b06f2 0x2154421884f0a8a 0x13044d189cd1ab2 0xd41638c989b43)) (q (w 0x17342e7863700a6 0x29343e580ad015e 0x18643cc878d0d82 0x6bc34782871956) (w 0x1ff40088a111a46 0x1240eb87db03aa 0x8dc42489a3139a 0x7ac286872c806b))) (q (q (w 0x292452082931a8a 0x1ebc3da86c713ea 0xc2c4308a3f0f6e 0xd6c5088d23035e) (w 0x151c2a4837906f6 0x213c339867102fa 0x7543fe88551086 0x1246ac81d70fb6)) (q (w 0x217a056c9a3139a 0xd4c05683c7006a 0x268c26085331b42 0x367c0b581691a2a) (w 0x5fc338867319aa 0xd6c1bd83790a7e 0x35642a28d85139a 0x186401b8b48806b))))))) (q (q (q (q (q (q (w 0x29341e3878d050e 0x1a3c11b85cf015a 0x14fc1ad8a111a46 0x35640eb87db0ce6) (w 0x2b64d189cd0092 0x13dc22f8173088d 0xdc17482e70af2 0x215c29f82871992)) (q (w 0x1084056835319ba 0x27f43ed80350a6a 0x5a44d181d71422 0x12466a8d9f02d6) (w 0xd6c29f86710ce6 0x35642a28d85139a 0x18dc38b88c6806b 0x21a445a85350982))) (q (q (w 0x2c8201bc8c51176 0xeb43d08abb1a16 0x2b46858634815b 0xa1c46280370842) (w 0xebc1a982bb19ba 0x231a01bc3ad19aa 0x29343c687bd1482 0x21a445a84210b9e)) (q (w 0xbda056c3ad1176 0xbda057c4e909ce 0x14d405780ff0ca6 0xa1c1e18cc7015a) (w 0x22f40ea81770cd6 0x123a056c237075a 0x1084057c09f1546 0x293405585cf116e)))) (q (q (q (w 0x1eb425586c10d8e 0xc2c4638a3f0f6e 0x8dc1a780ad078e 0x22ec3f08803006e) (w 0xd41d688b510d2 0x367c0b581691a2a 0x284469181af13fa 0x14fc1bc837b06b6)) (q (w 0x5fc0be85470a92 0x75c339867102f2 0x15146c289a303aa 0x35644e6804919aa) (w 0xde54985da806b 0x2a4c2eb40ab8492 0x10e407fc60b015b 0xd5c5e982990156))) (q (q (w 0x361401a824918ce 0x27344fe866b0a8a 0x35641ad89a31422 0x2ae31e88c6806b) (w 0xa6407f4179918a 0x27f4335843917a6 0x2ee207fc9a31422 0xeb40bc417d8cd6)) (q (w 0x31b445b417d82fa 0xeb46be885082ff 0x273402489fd02fe 0x5fe4d18a111a46) (w 0x5fc173c43315dd 0x292430c84910af2 0xa1c0be86750f8a 0x1a3c0fe8cef078e))))) (q (q (q (q (w 0x33542ef8531006a 0xd6c633835701fe 0x268c5088d23139a 0x1afc5608cd282ff) (w 0xd3e4fe89a3013e 0x111c1f18cc919b9 0x345407f817f069e 0xd4c633835702d6)) (q (w 0x268c1ad89fd139a 0x1ef40be867481ff 0x10840bfc5cf149a 0x348c66a85df046e) (w 0x268c01a868f1422 0x27344fe80ff0492 0xd3e072835481ff 0x5ba219c1691572))) (q (q (w 0x1a6633835700d2 0x92466a85df02fd 0x1a3c07f8069046e 0xd6c5088d2313fa) (w 0x268c01a8d5902ee 0x122a07fc421139a 0x28f404e8287194a 0xeb4428417f8d1e)) (q (w 0x109c22e4439916e 0x142c51f849b00e6 0x2124430831b0cce 0x210c42a87fd0fb6) (w 0x2844691868f109e 0x1244d181d503ae 0xeb43f0445d939a 0x27340248d7d0932)))) (q (q (q (w 0x13de4d18a111a46 0x17742ef8a0319a9 0x19ce1d688be8ce3 0x36142e6845d0b0a) (w 0x34546338c51046e 0x5fc30c8287015e 0x36245268a4912ee 0x33543de87c50f86)) (q (w 0x5f4323867516d6 0x12442ba84a11526 0xd6c024866b0d1e 0xd46ac837906f6) (w 0x284469180ff0ce2 0x2be4e689fd1346 0x19920bfc67310b1 0x173456583798b5e))) (q (q (w 0x1ef43e18a4d12ee 0x348c347817d0cea 0xc2c0bf89a31422 0x92413b8cd5078e) (w 0x27468a8c67046e 0xd6c0578b590916 0x348c07f8671006a 0x27344fe89a31422)) (q (w 0x5a46768354815f 0x1176693886086f7 0xeb446385af117d 0x19c401a8b6b08ba) (w 0x27f45088d2301fe 0x75c057843909ee 0x5f44d189cd0092 0x177412480ac806b)))))) (q (q (q (q (w 0x348c2ef8cd5139a 0x2b64fe89a31422 0x13da057c17d0fbd 0x268c4e6804903ae) (w 0x11765498d8681ff 0x117227bccdd0706 0x268c50889fd0532 0x27344fe866b09ee)) (q (w 0x366227bc9a31422 0x191e66a8a390b0a 0x16c4338c6f70e65 0x9642d3823d0b22) (w 0x1341e884db0b9a 0x614294852708aa 0x1d5c3b78a4d030e 0x2b7c3e387bd0da2))) (q (q (w 0x51c0b48d850a8a 0x1240d787970d22 0x268c5088d23139a 0x8f2026c0ad006a) (w 0x149c12c84db0ce2 0x1e5c3488187030a 0x217a22ac05907a2 0x11540a785230c72)) (q (w 0x169c2c885b1084e 0x1b443ab876f0f96 0x151456f87c70f7a 0x6bc210853d1b0a) (w 0x284469189cd0092 0x361222ac0351346 0x273429f85451572 0x173422a8b2089b7)))) (q (q (q (w 0x136c56f87bd149a 0x1341ac82bb01ca 0xd45088d230c8e 0x80427b8cd5015a) (w 0xa0404f8d1504fa 0x5fc1c28d05147a 0x319c4fe89cd1346 0x28f4140809f1a2a)) (q (w 0x122026c9fd139a 0x11564d189cd039e 0x3a407680110e51 0x61c0c28d1500de) (w 0x319c1ab81471666 0x185424884070936 0x1f143688a490c32 0xd43478adf0f8e))) (q (q (w 0xf0414384f719aa 0x1f8445d8869116a 0x34140ea8803054a 0x348c056804d08aa) (w 0x268c4fe81af1422 0x136e1d689cd0092 0xc42468491015d 0x345404f8285015f)) (q (w 0x3614633835702d6 0x284469184db0a8a 0xf0414380ad006a 0x27f44d189cd0092) (w 0x136e02684551a0a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(21,132504104591423),(23,936862532081139847),(26,8389124157),(27,15772237994),(31,954875282531164297),(35,70427603630808318149271692),(36,12550668351),(38,932341891298467903),(47,918845935957803149),(49,96768768655499),(52,8043694750228364476572),(56,16616688715103144019930474951534026758),(59,58337054090517623562469515),(70,100949106390483070995275783),(74,193138594659002634868287946758),(85,68727329415222),(86,8389500991),(87,34397161904954285056001783244853313584),(107,534854176828936409132123234440),(122,527418073891008798754985894024),(126,112163609231488),(127,5436465215),(143,125359158403229),(147,113813010899089),(184,119859250954395),(185,125358554357967),(188,8389566518),(189,316947410622438425180156444710),(190,8389566527),(191,835647),(241,56523923687580200839815198),(242,94018043199622),(243,98416425255046),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,282281160255261575416230772770),(259,1324087979945549830),(260,1324114368224616454),(262,11275657350),(263,12885680192),(281,15637733510),(286,1342104577746755594),(287,1342130966025822218),(295,8707921672960638042284),(296,1053937981860438154),(297,1053944578930204810),(326,1267268886053197169100101512839572922772052639428545540062003874439185),(347,2535581007851665260734022372622370),(353,16616688732438838669006218255830958086),(357,11289668611578937106450),(358,11289920815357093109778),(360,12483723443),(361,12081062034),(371,1026941126128033995),(377,16443482301),(395,1058466322915647630),(405,2028399433919380983149711151349784),(414,7505387856700126030729720984199195),(423,950362888018804883),(435,11585118260682304167978),(444,113643749955257346237980728),(445,986399381686542483),(465,4612109392530448465962),(468,1026942225102790813),(469,10551947470165694996494),(474,284378990019264943820358941187833030701461579550392354),(492,14794739153262386675778),(503,1468216364308684806),(504,1468229558448218118),(516,68915893012529460567990440),(529,2028466290842674116885172300431366),(533,8634067138824709456076),(536,12175328513094859710474),(537,990912327162749075),(540,13825065023),(548,1053963822531436699),(554,1286207),(558,1135039063264690346),(565,435806883542358030672054009992),(567,792729753027223687),(587,125358554357905),(594,1026937277300465809),(596,9298244509316563935374),(597,3547423),(605,8892357580805304320145),(611,1522266157712302098),(612,34458075586179676921987090),(621,932338589743177759),(635,129204025794623),(639,72846488553454369823391887),(649,125358889861273),(652,309517654766519300482801418300),(663,14832787611),(682,1139531116543705242),(690,1139536064882999453),(691,13466573562360965169186),(707,194620672491619),(708,15637995687),(709,11677712446),(719,13577600845760602898512),(724,13208413754460270542886),(734,2434149150677748454006948261855266),(735,13282196226605859799080),(737,16108036264),(738,15638003880),(758,14610325769466728251436),(759,2515288693821595256373964144181282),(760,13429788193594314162220),(769,1135039063399416012),(770,1135039063399415980),(771,1080994218401956012),(772,1135037413930541228),(773,1135039063399170220),(776,1139544858761240749),(803,128649773473855),(805,13724918087124272185396),(806,13724936101522781667380),(807,13724936103172250435636),(809,16913440980),(810,1139543209493823661),(811,16443408564),(812,7084346957107501006992),(830,792339658304779237058958262304),(841,237503102304318),(848,14351864145614343323654),(849,1860046026913169450),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,2312442300355490579888528234397714),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,15532964688485360787494),(858,2596428235151315392007591835336736),(859,3514655),(860,3547451),(861,1914089222441615402),(862,869297544232280216),(870,3416349),(871,3514653),(872,3547421),(873,3383583),(877,846779546229465235),(878,157788509290558),(879,14499591230488700059682),(880,14647165183078376472610),(881,14794739135668052885538),(882,30226244894692669781499910),(883,435603470956614993224499058610609563566112),(884,532543),(885,3186983),(888,247605539200120032794440384522),(892,277328793864097631546246447120),(895,11326598117525976858630),(896,2629943),(897,287236849347511855567058911254),(898,132505110683753),(900,3547447),(901,138546787524713),(902,3121467),(903,3416379),(906,14020088512500852293692),(908,11695686131284848214050),(909,3350845),(910,80273610948638),(912,309520072064607570598071566368),(913,1020120928945452853645913292880),(914,3547457),(915,3187043),(916,2028448957264014187361744988487686),(917,14647165200672710262850),(918,14942313105852063088706),(919,80273610948710),(920,80273610948722),(921,15052993570294320398402),(924,1080944184179867760),(925,702641815480746012),(926,262473514573395310948597170186),(927,2711851),(928,80273610948728),(929,164713282643592123120496281013406914592793),(930,1139540462795235515),(931,3481935),(932,3514703),(935,13355960682703672369226),(940,2842911),(942,3514715),(944,247616118703174372530829410332),(946,1053922586415644778),(947,16443400371),(948,130307833077937),(950,100949253964441708053258310),(951,3383655),(952,3449191),(953,1139543211574493391),(956,14056995507048637333584),(957,3416427),(959,32342381650910976496230442),(963,139104060408009),(965,11806479192865622130736),(969,139104597278781),(970,27808651491856696322809878),(971,516155),(973,986402131606552718),(974,3416435),(975,35063092001900240965287978),(977,287236849347507371761057022026),(979,297140974714950986839901093940),(981,139102918713405),(984,3088753),(985,114363102478407),(988,833262699832000646),(989,76171219020332837100937416),(991,209465555796030),(992,76171219020332837100945608),(996,38689094508322055652769824),(997,3383667),(998,228707009282110),(999,230906032537662),(1000,233105055793214),(1001,235304079048766),(1002,94905288935628472513347613),(1006,1085473625619144864),(1041,1026919683100868776),(1058,792320313167227029267520159773),(1059,132503232192542),(1074,17780331215455261638169468966365478926),(1075,9335151511563212128460),(1077,720660061340942390),(1079,837768498281513018),(1081,1715930838837313578),(1082,927821796849270862),(1083,981864992377716826),(1085,7822338331537795268742),(1087,9335137998014477091020),(1089,190773858123838),(1091,38689574245281106435366974),(1093,1085489020191482032),(1095,34714767393885933500583382057903757640672481845282),(1097,1135006073687965820),(1099,102266258841655),(1100,76473413397078220452782240),(1102,15975159623998677270554),(1103,72846340947973834312122568),(1104,2434178864865468816020628893401122),(1105,65288967957211685621801110),(1106,104575551798932480008347677),(1107,35737752051741),(1110,35737953550361),(1199,9298240006267967611082),(1200,262473513392650549699564290058),(1201,196819561537603),(1202,196819561537571),(1203,125359158403281),(1204,113813011112078),(1205,1085497266528592017),(1206,2629919),(1207,97019765291200619829477398),(1208,37782400143611082966302749),(1209,86745150216600577596850208),(1210,115154906977544362934009888),(1211,3449209),(1212,96718234961208694821617681),(1213,13872496542763753201752),(1214,227057741840446),(1215,38690090862203211029659704),(1216,36574286196931022469922886),(1217,2028448957264014187371642338213922),(1218,3481959),(1219,1085471425857691816),(1220,38690090808160015501213752),(1221,36574286196931022201487422),(1222,1058466873409683663),(1223,1058449279075893423),(1224,1026941122302419098),(1225,3023211),(1226,37783101309060161110409278),(1227,1058448728514674830),(1228,93468018139166),(1229,38689094494807957900247062),(1230,8855139778499468304443),(1231,53173541782966212184277718146430205984),(1232,129204092354590),(1233,1572927),(1234,114852565094406983399596124),(1235,11437526296992653131814),(1236,70730204205267426326708425),(1237,9335137994165515296968),(1238,14020088512500382261301),(1239,623994626140594960057253593254),(1240,72846340947968885637120134),(1241,1085496714558021771),(1242,21270183518504966793132115629799899162),(1243,995401079087382592),(1244,1139543212648366288),(1245,1139543212648317130),(1246,851266649557827642),(1247,132505648357536),(1248,1139513522008596634),(1249,2535588437305806314868764947439645),(1250,851266649557827614),(1251,132505648308384),(1252,3449143),(1253,309521584070648513799190675530),(1254,1523775),(1255,12802319643320634392602),(1256,2580767),(1257,1134987379708313724),(1258,864771402066083904),(1259,1026942225773895887),(1260,1139536064547512480),(1261,1139536063943147673),(1262,139103523545288),(1263,1085496717980852429),(1264,1058448728716075162),(1265,10588710352276196474902),(1266,16980418780),(1267,2547999),(1268,139104060408020),(1269,80273610948662),(1270,232749654376493142173167067150),(1271,869298093920985248),(1272,1139516820342284448),(1273,1139536064883155144),(1274,3416445),(1275,1085497267870892232),(1276,14315123807345938333762),(1277,16980418748),(1278,1425471),(1279,1139516821147631770),(1280,1058448728581857446),(1281,1062978718233223343),(1282,1085473625686343855),(1283,153522700935649406041897353242),(1284,18136064257745605194104854),(1285,995410424936398902),(1286,3416411),(1287,138547123134494),(1288,16174817343),(1289,12885958781),(1290,12885958686),(1291,114363102470286),(1292,12885958769),(1293,2744607),(1294,66801121396443998319747208),(1295,7674777888649368436870),(1296,68916594074383651178070176),(1297,12483674175),(1298,13825851487),(1299,990912328639307915),(1300,1134992872366907451),(1301,837755299443515453),(1302,837755300248821821),(1303,8892389116999087325389),(1304,12886327359),(1305,14630715487),(1306,13825409119),(1307,1053905541636317214),(1308,128649773473822),(1309,842269899086741643),(1310,932347939015483531),(1313,102265051201563),(1314,38689094494794762149871630),(1315,132505715417264),(1316,3481969),(1317,132505044336838),(1318,3383659),(1319,14765654217),(1320,12416557208),(1321,118760544583763),(1322,3449203),(1323,8634058125027579117706),(1324,100949253964441708053258254),(1325,8634062630277010899082),(1326,1715930288477519914),(1327,106115221422129),(1328,13688060625574446301264),(1329,9298010295746184970396),(1330,1661887643308867626),(1331,1135037413930401964),(1332,1000293334364073782189368819741),(1333,102816753819802),(1334,3121529),(1335,316950433453554850310979813432),(1336,132506453704913),(1337,2028404384168011861222355525255174),(1338,139104395952333),(1339,8892375592454631850127),(1340,138546317778974),(1341,316949224343263289145656016946),(1342,1053947873034969143),(1343,1630414672786972770),(1344,13651153631026661179442),(1345,8633913992245169733770),(1346,83567246254135),(1347,623980117333645621126086623388),(1348,76171218835662161023672476),(1349,792320315380849830561017430048),(1350,1085492868750647503),(1351,106115020226720),(1352,94904920018759747295854618),(1353,227),(1354,129207784136843),(1355,14020592919508079771708),(1356,1058466322848465038),(1357,1058449279075877039),(1358,792320315233275877971072516128),(1359,113643749955255696299327544),(1360,1139543212648317098),(1362,1058448728581857422),(1363,1139539913509396685),(1364,1139544862318485724),(1365,864757652734271518),(1366,13651108582383788974135),(1367,120410080764051),(1368,16443449524),(1369,284754923422195782868470538262),(1370,8412661165696778182803),(1371,139102986403957),(1372,990912328639144083),(1373,3481963),(1374,139104060407989),(1375,103915594293390),(1376,96218677321870),(1377,1103507267595632840),(1378,15200693639618629337136),(1379,94904919870141509616984090),(1380,2454431560583041301546289728946210),(1381,8053940323),(1382,139102986403949),(1383,62480206769714182103696266515259326489),(1384,132506923172013),(1385,9298086821201158496334),(1386,1026941126060925088),(1387,132505916866767),(1388,1139544860908855483),(1389,1080959577744744497),(1390,113643491664804369251631160),(1391,14020088508102268911676),(1392,864726316652879897),(1393,1053947873639292992),(1394,14497194144),(1395,106115221528736),(1396,13577366650333239574576),(1397,125359158419656),(1398,125359158419673),(1399,15302598860),(1400,7084252354570109820987),(1401,132506990534832),(1402,1026942225639637192),(1403,129207314825421),(1404,114363102478537),(1405,95665901215861),(1406,8412710713539352379542),(1407,7084351449708924215325),(1408,125359091220684),(1409,14765654215),(1410,14765596832),(1411,9335137998015148269772),(1412,1058466322915647686),(1413,139104597270716),(1414,120410617782426),(1415,65893393987040003142942866),(1416,120960037953681),(1417,37783396492988639521259576),(1418,38689094629935189986885658),(1419,38689094508322055652835360),(1420,114852675792881974466011165),(1421,96718677547956825762299933),(1422,16443408563),(1423,1080982672120594589),(1424,13356005721448725102666),(1425,10551947470165694996502),(1426,869298094524833945),(1427,132506990272685),(1428,104576031414278396255133725),(1429,76171219020335037466517712),(1430,134702725243050),(1431,86441664356061815668711446),(1432,5756068777307792465944),(1433,114363102093451),(1434,900821639964467334),(1435,103366643843242),(1436,38689906390261073732845630),(1437,38689094494794762149904406),(1438,10588710352276196573206),(1439,96768768458795),(1440,316941062728683098577054122001),(1441,316941063171404971189557518358),(1442,2974031),(1443,38690238436163497690366014),(1444,14765719633),(1445,1139536063943418009),(1446,118761215697041),(1447,38689094494810157191938074),(1448,38689094494809606832078874),(1449,2596448045819939095722619451408464),(1450,1062978719844114637),(1451,2535600816102142132265419658395682),(1452,114363102478471),(1453,279798327893830694733579763729),(1454,132505044336775),(1455,106115490054297),(1456,14765654105),(1457,15906570445),(1458,911194901644447085988177117259),(1459,123615100291544634567647238),(1460,13208413754460270772294),(1461,37783212016548400826384464),(1462,12765561280205473407007),(1463,1139539913643557064),(1464,1139539913643598036),(1465,9335137998015416795348),(1466,120960977616971),(1467,132505111232621),(1468,8707921672962785788108),(1469,106115221553213),(1470,517286693199637728055689100903967705489437),(1471,1058466323251216591),(1472,869297544366366874),(1473,86441110967250403264249873),(1474,2332724719933924086383570313297926),(1475,76171182131347190535807180),(1476,120960977158219),(1477,139104597016685),(1478,9335137988668561154249),(1479,8634058125577939419334),(1480,9298244509318241714380),(1481,4612109392530448449568),(1482,1012672734756945604285477224482),(1483,132506453770400),(1484,96718677800160054565314592),(1485,16913309813),(1486,104576695564619044209549341),(1487,120960238985361),(1488,13758603409),(1489,940931148534558564588705980448),(1490,38689094508322055384334368),(1491,145657470096019569166547312004427082432546),(1492,1139540462862344379),(1493,106114683740217),(1494,316950433158366405036788400176),(1495,120960977158227),(1496,990912328639324365),(1497,14631157855),(1498,106114684551229),(1499,106113609998385),(1500,16912392222),(1501,708130114515642441191771029529),(1502,940873120095320660024565923891),(1503,122407096840658888262115334),(1504,130306826453197),(1505,1135006073687965813),(1506,8412710711890353062045),(1507,1139544860908806301),(1508,6936818038312860172408),(1509,53199119357155448965939336),(1510,1139543212648267957),(1511,103366643630131),(1512,1062978719843836079),(1513,792729753094414482),(1514,76473450479738995181469900),(1515,316941062728683098577054154769),(1516,12064467880474358923270),(1517,8892357585753039544520),(1518,103366642786331),(1519,139104060408025),(1520,113652604392412726822567977),(1521,114852675792886373922201692),(1522,132506990485703),(1523,132506990485680),(1524,1085495067505336465),(1525,1067481768373346442),(1526,869298093987963025),(1527,1085496717980950733),(1528,68915893012521213693763723),(1529,1085473625417711761),(1530,1630361895557636173),(1531,932341339932188702),(1532,125359158263965),(1533,102816082509963),(1534,1139516821147566234),(1535,12685041810),(1536,102815746965650),(1537,1139543212648243401),(1538,846779545692643467),(1539,1058449279075721355),(1540,124524082079557739037982752),(1541,1085492869287542944),(1542,869297544769167533),(1543,124806650757288),(1544,114363101438023),(1545,1058466323519676623),(1546,1026939476256555165),(1547,96718788228419618550841369),(1548,1103511116020621519),(1549,102816485294234),(1550,936862535503929483),(1551,64383048328715367900954771),(1552,123616834470152191827386402),(1553,13208413748962376736809),(1554,930969599633468175430514532391),(1555,1139516821147631786),(1556,1026942225639629000),(1557,9298244509318241714379),(1558,977397131576467658),(1559,132505044336841),(1560,8634058125577939419337),(1561,113812742193227),(1562,13208332681419164295238),(1563,21269980570614019579738161400655380502),(1564,76170444176008701803921556),(1565,13355924648406880313355),(1566,1080994218402029740),(1567,125358285881504),(1568,98967590600758),(1569,139104060350652),(1570,4422100147773778654163252829880463),(1571,1139540462862295197),(1572,5903651726655389679645),(1573,1085463728873414798),(1574,1058449279075868826),(1575,96218677100678),(1576,120960977551507),(1577,14765260889),(1578,70729023428980979902234762),(1579,71032730812578761746538634),(1580,120960171901073),(1581,869291496448458905),(1582,106114214731921),(1583,106115020071065),(1584,76472675500278829288685715),(1585,869298643206905910),(1586,927820695726858321),(1587,103366643761299),(1588,1135039055613829232),(1589,544755278406032920444406988938),(1591,869296444452053046),(1592,86441553689108172293513230),(1593,16443400372),(1594,96218677100583),(1595,9335079442422691332250),(1596,13651113095330338922551),(1597,16443138194),(1598,2596428236058895349062786290679850),(1599,9335137998014477091017),(1600,9298023808193931870364),(1601,115154907229775632706363448),(1602,1080994218401956011),(1603,564555066033151200969620537478),(1604,114363102257291),(1605,1135039063399309484),(1606,1612398074918617126),(1607,8412701699742960402574),(1608,13651113095330943262802),(1609,129204025663563),(1610,1878064824006098994),(1611,93695994050526330485137446),(1613,1085473625619234989),(1614,623968329015461133453560913981),(1615,14056995511447220715576),(1616,316950433453550344511523618872),(1617,76171182131347188388020378),(1619,309521584107519482296520900664),(1620,1139531665762648237),(1622,13651113095330943262770),(1623,129207784546474),(1624,13825851454),(1625,316941062101462274873537798158),(1626,111225898279992691517685777),(1627,927843788289327131),(1628,1080966175620202523),(1629,1085496717980573866),(1630,13577366650333306880080),(1631,76170370389031857075880091),(1632,19949416044135956002979846),(1633,797233348962942992),(1634,810742502202163314),(1635,8412584591307564245127),(1636,68915892971992665942253714),(1637,12416393279),(1638,8412526042313250930856),(1639,981870491076845706),(1640,98967590600734),(1641,98967590600767),(1642,15704342591),(1643,846779546095444141),(1644,139104395583661),(1645,842269349062525062),(1646,846779546095444138),(1647,16443482292),(1648,139104060145844),(1649,864790096045736000),(1650,247606446115881701447854997514),(1651,96768768532615),(1652,9298244509318241452204),(1653,986407078938722451),(1655,102816753819818),(1656,101716571013289),(1657,1860043827621675046),(1658,1139513522142945450),(1659,102265051635847),(1660,1139539913509036205),(1661,842269349196808334),(1662,1085495068847669424),(1663,1139543212648366256),(1664,12416508038),(1665,923341288442667156),(1666,10469498908),(1667,846779546699251858),(1668,9298140916629864972444),(1669,63229100056630),(1670,9335151511563211866284),(1671,76471642491632744483979408),(1672,626470202364397343411522625708),(1673,564558995484809328130700501135),(1674,80273610948671),(1675,1058470170803527855),(1676,564558995558641345920847175850),(1677,1135028616763613340),(1678,1085496717980590253),(1679,76471679376107095511482511),(1680,1135026966354985116),(1681,16107044927),(1682,1053944579802652841),(1684,1053911039865626654),(1685,76473413581726355199271084),(1686,111225898316026438285582384),(1687,65289410570967669760229521),(1688,1139516821147680944),(1689,1139540463399272636),(1690,38689574240771459292577806),(1691,96768768688143),(1692,914332989407846546),(1693,1085492869287575764),(1694,1139544862318485692),(1695,981843547941068830),(1696,104576031423286146071388186),(1697,990912328639144093),(1699,1080981022584717456),(1700,1139516820946280621),(1701,76473561182725833286451372),(1702,941344690761965702),(1703,869298643206905886),(1704,1085492868012048537),(1705,1085473625149415454),(1706,128104850071694),(1707,8634058125027780444298),(1709,6936818041062713122950),(1710,1103511113872875695),(1711,1085473625149415478),(1712,1026941675883847840),(1713,8892375604000107913361),(1714,309520072064607570597802934301),(1715,41874454682641026013584121483919360029),(1716,13208386729564038815782),(1717,8670996655768945770638),(1718,153825742750172195952898288667683769876514),(1719,869298093988094104),(1720,8744810635517526139046),(1721,9298226494919799046312),(1722,96768767614991),(1723,981899631557959818),(1724,16175112368),(1725,792729752087707787),(1726,7121168354119737008158),(1727,8855410050012246818960),(1728,1765440743427858438),(1729,114852565094406981989916701),(1730,14630469695),(1731,9298240006267967209642),(1732,7651336297),(1733,128650444619881),(1734,8412584591307564245134),(1735,98967590600824),(1736,104576031423285595711594522),(1737,13355924648408021327914),(1738,117111814414470),(1739,119310971953354),(1741,132506990280872),(1742,933951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2430798,get4 s2430798 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2430798 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac14280af1a29 0x3614633835717ee 0xd45088d230a8a 0x1241e08287015a) (w 0x34144fe89a3139a 0x2be26d804d08aa 0xa1424680311a29 0x319c1ab8bf71666)) (q (w 0x186424889fd139a 0x2bc56f87c51492 0x13414383c109b6 0x348c4e680490d1e) (w 0x2b401a89a31422 0x1c2026c4f719aa 0x61c0c280e901d6 0x3ae2d78860815f))) (q (q (w 0x27d422ac17d0ced 0x10e407f86130f1e 0x268c5088d23009a 0x3ac05680350d1e) (w 0x21644d18a111a46 0x16bc18d8ca681d7 0x2844691817d10c2 0x212405680351346)) (q (w 0x52435744db82fe 0x16bc3bc44f78296 0x5fc0be88c70cee 0xd45088d230d1e) (w 0x13421c80ff015a 0x13607583ad1346 0x231c324865d0519 0x21a445a868f0c26)))) (q (q (q (w 0x13f424640eb9176 0x36140b48d15013e 0x91c29f85450af2 0x13424881cf1a0a) (w 0x75c3f084990872 0x284469189cd0092 0x1aba0bec9fd1346 0x3b40d287330212)) (q (w 0x614054806f01d2 0x1f1c25586d1030e 0x1be24d849d15be 0x6bc348814702fa) (w 0x1341248cd5006a 0x21a445a884913fa 0x200c0e78d051176 0x1240eb87e103aa))) (q (q (w 0x268c5088d23139a 0x361427d85388153 0x341429f85450af2 0x27340248491039e) (w 0x14f2074c0a91346 0x173c21084870a02 0x1ef40a78a4d1b0a 0x2a40748adf00de)) (q (w 0x1a4424884990872 0xd45088d23035e 0x92466a8237015a 0x22d442489fd009a) (w 0x73c68288bb10d2 0x75440181d70fc2 0x1be4e680491346 0x29e0c380a70349))))) (q (q (q (q (w 0x29342e6864702fd 0x28446918adf0f7a 0x335411b80ad006a 0x268c4fe804d0492) (w 0x1ef422a40a9939a 0x10842e78a4d006a 0x15146c2853f0a76 0x1240e78d050152)) (q (w 0x1341248cd5046e 0x1a3c05689fd139a 0x29c30c40a99346 0x1f1425586d11492) (w 0x1a443478adf0f8e 0x1ef40758676814f 0x1df452689770f1a 0x15242a386470b9a))) (q (q (w 0xd45088d230d1e 0x341466a8237015a 0x200c0eb87e1039e 0x5fc037804903aa) (w 0x273402682491346 0xa4c30c40e993fa 0x4243688a49015e 0x2b7c05387c70f8a)) (q (w 0x1bc054814701d2 0x75468287e11006 0x21a445d81cf03ae 0x6bc3478849116a) (w 0x268c5088d230092 0x92466a80ad006a 0xd64fe89cd009a 0x1ff2026c1cf1345)))) (q (q (q (w 0x268c02481d509b6 0xd601a83ad139a 0xa12037c1d50ff9 0x5841a840a78132) (w 0x2b604c871c8153 0x34aa074cce70e39 0x1a3c53d40eb83f2 0x1d9c297868482fb)) (q (w 0xf0c13e89fc834b 0x195a146c9a30092 0xa4e6868ce1187a 0x92421ccd0d05de) (w 0xac6658a51051a 0x212c02483bf13fa 0xd443189a30f2e 0x29446888332851b))) (q (q (w 0xefc431828d0446 0x27f402480350056 0x1e5c4258ccb1346 0x1eb417f8cf2851b) (w 0x16bc51c866502fa 0x18ec69188490d1e 0xac1c38d0d10be 0x212c01a88631a92)) (q (w 0x268c4fe828d0f2e 0x2184424831b10b2 0x27f43cb884b0492 0x1e5c425804900de) (w 0x14c4034406f9346 0x1240c5803702fb 0x2cb468683570d0a 0x352466983870056)))))) (q (q (q (q (q (w 0xd44318d31053e 0x27f414687971096 0xd62015c06f1346 0x177430a406f81b6) (w 0x361c13585d6851b 0x115636f8d8085ff 0x14f226dcd7319d1 0x1efc38a46478842)) (q (w 0x12b431446498d2a 0x19c61588af28cbb 0x2872339c16917a5 0x7541e6857b0456) (w 0x1b060ea83cc8d7f 0xb1418246c7865e 0x2de05b80a28da3 0x1c5237bc38b06a9))) (q (q (w 0xd641ad823714ba 0x18f44e1880506aa 0x9c0f388031036 0x108457e8531087a) (w 0x1fec29f8487091a 0x16142a8881d0aa6 0x2c2440a88131032 0x20442a683e707e6)) (q (w 0x15b43fe47178a9e 0x1c5e38b8757901a 0x204438b89d70ead 0x202c2b787fc8e2f) (w 0xeaa38bc7170ef3 0x319a36ec08f0dba 0x1c0f2478f8482 0x1c43a47a1801a)))) (q (q (q (w 0x1efe486800d0016 0x20c23e2ca230b15 0x6a41d587c7829a 0x270e52a86d68fbf) (w 0x1f1a511c5851239 0xe1c34147c782ba 0x29066bc8ccc947f 0x20a52ec23704f9)) (q (w 0x1760cd819900ba 0xa02041c797192d 0x29ee001802904a6 0x2a8e0a9815d103d) (w 0x2bce2b5856d10a1 0x83257ec14f1051 0x296445b4b3394f6 0x2c0074a599182))) (q (q (w 0x34003872e987b 0x3312636c92b0016 0x1a5c3e84c97801a 0x5345dd4c998f2e) (w 0x2d3e3cb8b4e994b 0xeda146c2870519 0x792653c3130372 0x20a655c1110226)) (q (w 0x26e2662c6650b42 0x112669c653151a 0x2552059c4170166 0x2e92670c69f0d3a) (w 0xa941e54ba5862a 0x33ce15583ca99db 0x14a24b5c5f312d5 0x9ac06149cf939e))))) (q (q (q (q (w 0x82c141427184e2 0xdc61b88b949a0b 0x176a5cacc210f51 0xb3c1aa4d118882) (w 0x6600c82089a2b 0x82618c830f0d61 0x28ea693c42116d9 0x2aec2e64a3b812e)) (q (w 0x356604e82809a8b 0x2d626b9c43b18a1 0x5643504b598876 0x2d7621d8b5c82b3) (w 0x17b26ccc79712f9 0x12f431345ed8dc2 0x227644e86928dc3 0x15fa6cfc40f1611))) (q (q (w 0x157424b4da1895e 0x144c6d1c57f0af6 0xa5465a4da59742 0x19ec2e485289b4f) (w 0x2cfe0438b3e9b53 0x2b526d5c0870505 0x9ea56ac1d50a26 0x6b26d6c0870402)) (q (w 0x36be3cb834513a2 0x9fa6d8c10f0d41 0x12842894db3846e 0x2fb61528bec9b6b) (w 0x36de17282e31409 0x2ca26dcc5130af5 0x36f65c18dbb8eb2 0x8ca6dfcbe713e5)))) (q (q (q (w 0x11a42894dc18052 0x37160b985789b87 0x1aa26e3c4d90c9d 0x138407746eb8dd6) (w 0xb94174868481df 0x372624b858089c3 0x2b1a6e5c4ef0335 0x146c24b4ac78f2e)) (q (w 0x2d7a6e6c57b0afa 0xbbc3424dcf865a 0x8c467f8d249ba3 0x375634d83789ba7) (w 0x169c2d584030b7d 0x291c23683e68b7f 0x5540ac4dd78c4e 0x36c20acc6a902ab))) (q (q (w 0x1e5c5034db1821a 0x18d46e38638940f 0x1c9c3d485871b8f 0x18d26ecc6a90d62) (w 0x1dac0f585870c82 0x376e33f83c68ed7 0x2e7a6eec5f30c4d 0x75c62c4ddf897a)) (q (w 0x375e2758dd69bc3 0x15f42bd8dc317bd 0x27742bd4dc38aa2 0x12d625a84ba9bc7) (w 0x315225dc2a31ba5 0x14fc3424c5580c6 0x13743264dd386b6 0x17c2326c6650cd2))))))) (q (q (q (q (q (q (w 0x114c2f845678ace 0x2e7e2a98b9e8cd3 0x2ada6f2c5c107cd 0x74c6e64ab78ac6) (w 0x379e3d586649b9b 0x209a518ca310b15 0x1bfc1664de9862a 0x1bfe1238c04859b)) (q (w 0xd541ac82650741 0x1a9c364815e980b 0x9bc133835682bf 0x804141858a8d93) (w 0xb326f5c287010e 0xdfa166c1df01a6 0x274560437f8e32 0x37b618686a88e33))) (q (q (w 0x37be048809302bd 0x9241ab8c8106b1 0x29e12480a69903 0xa126f8c2a108dd) (w 0xeb44644df3813e 0xa026fac0350056 0x37e61208df78536 0x22b654288ad1005)) (q (w 0x2a165428ae1100d 0x5ba3d0c00b0f41 0x325a570c00d0016 0xc543f04c97926e) (w 0x174c5f54dfb8fee 0x53c4904beb80d6 0x1a843c24dfd9076 0x37fe6dd8c708f0b)))) (q (q (q (w 0x2b863d08ae106b1 0x2c5a15ac22d0569 0x2c5e4308849062a 0x5ba700c6b718e1) (w 0x175a701c003000a 0x2b82364c6c9048a 0x3461e4ae19046 0xba44114c3d800e)) (q (w 0x381e0ae88b09c0b 0x188a0cbc07d032d 0x1f6215ac627056a 0x101c3d34e0986c2) (w 0x382e1628b4e8f4f 0x383627584f30279 0x3342707c0510d59 0x244a1c6c38d0712))) (q (q (w 0x20fa708c9110bbe 0xc5448b4de99bd2 0xc546c74e13916e 0x3439d4e159882) (w 0x1ce270bc00b000e 0x38660058007001a 0x221449889031305 0x18941378ce89307)) (q (w 0x26f64de882a9c37 0x2daa70ec0e306a9 0x9bc3124e1f8bbe 0x98e13187a09c43) (w 0xe6432a4e23845a 0x10a40a78b5a9c4b 0x252c1bc894e96b7 0xde446f4e279282))))) (q (q (q (q (w 0x2e0a714c8d711b6 0x5343ec4e2b829a 0x11040f64e2d8fc6 0x33ce1c18cf29c5f) (w 0x309a70cc9331c31 0x1fb461e4e318f42 0x40606c8100987b 0x3892708ce111231)) (q (w 0x17cc1274e2583f2 0x2fc61cb8bf0849f 0x25544ab8b1312a5 0x18463088d0c9c67) (w 0x10aa71ac5af1311 0x1a1c32b860109ce 0x53c46846018d0a 0x31a46564e379052))) (q (q (w 0x20c2634c9531296 0x2d1a71ccb2f1646 0x7942ed4e3b8bbe 0x385e41a8e169c7b) (w 0x38fe1c281c70789 0x1814301846904e1 0xab471083ca84e3 0x11262308448855b)) (q (w 0xd0a00fc01f0165 0x1e5c1a240b38f2e 0xd163cb83468687 0xd0219fc797067d) (w 0x1e5c3ea43418f2e 0x3ae17580ea868f 0x369a302c56b0ed9 0xf8c517476d8d3e)))) (q (q (q (w 0x1b6e06e86da8fab 0x1afa517c3ad1775 0xeb465246bf865e 0x32961d28ca69777) (w 0x16f2653c69b1a59 0x7e432a45bd8b22 0x34b62718d7e8cab 0x3392378c1dd0de1)) (q (w 0x1e5c3ef4ce583ba 0x273e3cb89ce8fbf 0x36922f6c5930bd9 0x6cc5ad4d7f838a) (w 0x159e2c9856696b7 0x2d424d8cd791361 0x16746694b518f2e 0x2e961d28ba499a7))) (q (q (w 0x22720efc1df0585 0x5f41ab42c38f2e 0x22763cb8b7c82fb 0x2c5a5bec56f17ad) (w 0x6f40574b178056 0xed634f83b4815f 0x1b425ebc3df1aa1 0x15ac6a046d18f2e)) (q (w 0x2e9634e8ba49a83 0x375a5d6c6971759 0x15ac36e4d519af2 0x255463489428ad7) (w 0x31a613387a08dbb 0x2d226d2c8231c61 0x17743a24b498a7e 0x2624589870a9b4f)))))) (q (q (q (q (q (w 0x15746e5857a9baf 0x38860db87d89b97 0x1ff2718c1b318e1 0x6c44204b319662) (w 0x6c441d4e4190c6 0xe046c74e4390ba 0xe0464b4e458706 0x6c45974e478706)) (q (w 0x392e289857e9c93 0x37342a6854f092e 0x2cc40d88e209c9b 0x15ec28d8c0a9c43) (w 0x1f4c35b87de9c9f 0x27640b989a89ca3 0x26a62ad855113ba 0x15f2729c5df194d))) (q (q (w 0x1ec44bd4e558aa2 0x21cc56f47b1994e 0x256c4a9894d0bbe 0x29965328ae890e7) (w 0x375e4c48dd71b11 0x366a72bc88f0cc9 0x35340a244db89b6 0x375c7194e598afe)) (q (w 0x127624e872c9baf 0x205a4f7c39713dd 0x261c26d4e339c86 0x261e1538a051512) (w 0x1b92721c22718a9 0x2192372c5a7003a 0x16bc6364865829e 0x396e70c8bc30cca)))) (q (q (q (w 0x173a378c0590de1 0x126c24e45218a42 0x32e45c187f2893b 0x39760d781d710ba) (w 0x2ca72fc2b7111d 0x398e1b68e61829a 0x399640c81b11079 0x1f6a6c1c5451b05)) (q (w 0x3884598881f037a 0xf045c58ca69663 0x2f641f74b8b850e 0x388614f83cc97b3) (w 0x214a733c2011505 0x3972734caa30f8e 0x397646d8797039e 0x2de6ee84ff016d))) (q (q (w 0x15f41e587690d0d 0x1e8227fc5630736 0x2d0c4854e6b8482 0x2e543264e6d919e) (w 0x34461258d10972b 0x2392737c5590a71 0x364647788e71b22 0x383e0f580151c1d)) (q (w 0x3072738c559107d 0x5ec4774c1d80d6 0xf9a739c8ed11e6 0x99432a49ab9356) (w 0x27da127c24f1542 0x121c1ed83e308c6 0x128c4d54655971e 0x17dc5934e7587c2))))) (q (q (q (q (w 0x25f438f86e69cef 0x36fe33f8dbe8dcf 0x104620684110281 0x121a73cc2a30c51) (w 0x12042224e7b951a 0x216c6a088509cfb 0x3a062c28d929cff 0x9c5414e8391ca)) (q (w 0x214c2b7890a9d0b 0x73c27f4af395e6 0x3a1e0c48b0a89ff 0x3a2642b856f1219) (w 0x3a2e42c856f121d 0x3a3642e856f1225 0xa0c14282291cd5 0x24742b688589cd7))) (q (q (w 0x249c2b688629d1f 0x215c2b6891a9d23 0x1a446b388289d27 0x1c742b788749acf) (w 0x218c2b7891890eb 0x359c51487209d2b 0x1c742b688769acf 0x24842b6885c90ef)) (q (w 0x25e470487e29d2f 0x272c42e4e09876e 0x395a74cc85910be 0x29344bb878d0f7a) (w 0x272c590850b0efa 0x16142ef85af0d1a 0x3a642b689229caf 0x3a6674b8e8f1396)))) (q (q (q (w 0x3a6e48f856d10b5 0x181c0fc826f0c01 0x154421584cb13d2 0x170c021841e8c03) (w 0x3a762b789148087 0x29345908a390b0a 0x1a342ef86130f1a 0x216c2b789109d3f)) (q (w 0x3a7674e885e9d43 0x14d43e584c11921 0x3a7c30984210f1a 0x177c34685af0c7a) (w 0x359a74fce9d1d42 0x217a6b3c691064e 0x2602751c9230ada 0x16144e589819822))) (q (q (w 0x304649b892f1736 0x24fc5cd85df16a5 0x2d4e2d7868d125e 0x304649f8c111275) (w 0x1a342e589930c25 0xa1c1408ada9327 0x177c5308c909d4b 0x1a347044a618d1a)) (q (w 0x14544d54e098d22 0x13e429a4ea78a22 0x16646154a4b9496 0x16643e047bb8f76) (w 0x12b475347c19722 0x27dc23687c09d53 0x188a755c65507e6 0xfea756c5990b36)))))))) (q (q (q (q (q (q (q (w 0x133c55c4eaf881e 0x233c2b7884a9d63 0x1fa42b787da9d67 0x10ac22085349d6b) (w 0x2bbc2348bde9d6f 0x21242b788b69d73 0x1a443468c368adf 0x13043dd8534986f)) (q (w 0x199c3d687cb1922 0x1a3453a8e950c7a 0x3a2457785150a12 0x15e428b87790636) (w 0x3a74750856f146a 0x9245124c919d16 0x3af61248cb09d77 0x18025d8cbb10855))) (q (q (w 0x3aca300c9e916c6 0x7541074ebf9d76 0xc6c18a87791d83 0x2dd44e547798ade) (w 0x324428484fb1d1a 0x3a2c51a8e9d0af2 0x29c474649cb9d42 0x12445d88e9f0996)) (q (w 0x3a2c51a8e891396 0x2f7c27d8bc09397 0x29c43004b7595de 0x2dd42bc8bb10996) (w 0x180674489cb1d2a 0x272e57784fb15ed 0xfec43a80db0a0d 0x73c4da820e96eb)))) (q (q (q (w 0x1a44346833519ee 0x1a4dac147035e 0x19cc5124235846a 0x175a512c6210ba6) (w 0x26d47598a251d76 0x15e42b784b716ea 0x14d429c857b0ef2 0x3afa4dacaf71d6e)) (q (w 0x17742eb82371522 0x1ed435c8a490c26 0x3a342d786650f6e 0x1a3429c8147136a) (w 0x15e42488e8b0ade 0x26d631e857b0ef2 0x17747598ebd0bad 0x29245408613058a))) (q (q (w 0x19943d687b50f96 0x132c5388e8d0b5e 0x1a3431e89b50982 0x3a2c2b78e890d22) (w 0x15ec3bc85790922 0xd340c48cf6936b 0x17cc5508b750d0e 0x379c5634a25896e)) (q (w 0x1e643c886b912ee 0x75c1ce4b758d1a 0x351c58f865104ca 0x27a42eb86810d0e) (w 0xcd45ba86130bba 0x15e4248857b0d1a 0xd6c1c3867c96eb 0x25dc332863b0d0a))))) (q (q (q (q (w 0x1a343cc87910e4a 0xd34343467d8d22 0x19f430985dd0bae 0x3a342d78b751d66) (w 0x14e475b8147144a 0x1244745856f0d1a 0x15ec3bc81af0af2 0x272c4da8e95154e)) (q (w 0x2a4c74e8a351d12 0x8d443a4a258c02 0x34441ca83bf0782 0x80431d8cb10d0a) (w 0x25e40418665041e 0x1c9438489771d66 0x184c3cc87910cfa 0x105c2ee85fb0b5e))) (q (q (w 0x27a47468eb5082a 0x132c538849716de 0x26d474a8a25099e 0x15ec24881af0ef2) (w 0x3a2c30089cb0af2 0x3a742b78a93146a 0x8d6348868d1d12 0x17ee4958b531265)) (q (w 0x18065258ead05cd 0xb9c4958c111265 0x30b429a48758a12 0x8d43008875136b) (w 0x279417389b48c03 0x2632300c2350c02 0x8d43008b0909f2 0x2e1c2fd44f98af2)))) (q (q (q (w 0x142457785971276 0xb454180fc8bf7 0x1a340b681c9022a 0x395c45f460181b6) (w 0x21a445d880302f2 0x230446488c5116a 0x2240d149b59186 0x1e0c3a884ab0002)) (q (w 0x8dc3cf85d1098e 0x1c0c16388a9050a 0x205c3f985850636 0x252c42e88851206) (w 0x2992000c6911286 0xa141418237050e 0x1a344a085df01fa 0x177c2c28992898f))) (q (q (w 0xa0c524859e8e07 0xc6c33280fd0f6a 0x131c2d78703102a 0x5ca263c63d0d1a) (w 0x24cc000859f89a6 0x12b4248863d098e 0x625084a7095e 0xa0c11b828718f9)) (q (w 0x16142d780fd050a 0x44a8894912ae 0x129c25684910d1a 0x8dc35140018942) (w 0x3f430982850f1a 0x36244a6895b0bbe 0xb44da800112a6 0x124434681150022)))))) (q (q (q (q (q (w 0x41425084a7095a 0x7c461c887a8003 0x3f2094c1130252 0x1e3457482870506) (w 0x253c5658b21149a 0x4016895512ba 0x141c06d8129022a 0x51c210848108fe)) (q (w 0x1a3451385390a6a 0x12842fd84a70a3e 0x13e425681af0922 0x16bc5304001846a) (w 0x24ec5cd892f1256 0x5cc499893f126e 0x124400084c10996 0x611a84f9095a))) (q (q (w 0x2e1c265859702e5 0x4a625084ad131a 0x12842fd80010af5 0x13e40948491095a) (w 0x35bc3034001846a 0x7641c38ba90ed2 0xc5456d86b48253 0x1cbc4f58c4f0b5e)) (q (w 0x44c655820f0e72 0x18046a181291696 0x12bc24886910d1a 0x2dfc513857b035e) (w 0x120425084ad094e 0x14d423f850701b6 0x5cc26585391d72 0x8d427c800113ca)))) (q (q (q (w 0x2a0c6a18128898f 0x1d04089802d01fa 0x11fc28380db098e 0x289c29c85350902) (w 0x15ec0b984cb16fe 0x1a3400089e51d72 0x128425384af095a 0x22e2000c23509f2)) (q (w 0x339207ec8490ada 0x19dc2e580590b22 0x173416282bf0b4a 0x32b41f485dd1846) (w 0x3a3c32a89f70b0a 0x1dbc52687cb13ea 0xc6c33387ad0f5e 0x142428b85150eae))) (q (q (w 0x3a4c579868d15ae 0x3a8c519863d01fa 0x3a6202cc0011d36 0x3a5c31e8af31302) (w 0x2d847518e8f0b0a 0x474d8a3300b2 0x169c6128cac80b3 0x1e443b787cb12ee)) (q (w 0x16bc2c286130f1a 0x12b474b85df1d1e 0x1a3474d80590922 0x28cc31e80fd15e6) (w 0x2bba02cc0011d46 0x17d45774129886a 0x8d656b851513ee 0x365a263c28704f9))))) (q (q (q (q (w 0x2bcc74984f98252 0x23442b6884a8bf7 0x1642fd85788adb 0x2bba2fdc0011d22) (w 0x3b043ab46019d26 0x199e07e831b062a 0xa0c10080830ad9 0x175424085d70492)) (q (w 0x186c2ee82871766 0x1ed43848a490c26 0x15ec33386650f6e 0x2a4c30080fd0d1a) (w 0x12442508e8f0b5e 0x3a8c748863d00b2 0x17ec2568e971466 0x1b7a02cc00115e6))) (q (q (w 0xa7c39a800d05aa 0xffc10783ef0532 0x9f4143861b0776 0x21dc2c985e3046e) (w 0x10dc04f85cb0ba2 0x2e3c243848d0842 0x80410283e91766 0x25942d38b691846)) (q (w 0x1c943b78a4d1492 0x16bc3db87ad0f6a 0x16147548e9715ba 0x14240d786671d1e) (w 0x1a4434685790afa 0x2bcc2388ea31d26 0x28cc74d805901fa 0x32ac0ec44378002)))) (q (q (q (w 0x28f45d48c4704fa 0xa1c5d985070ada 0x8041f482c50bba 0x2da465686130c36) (w 0x1dbc3e58a490b4e 0x139c33287ad0f6a 0x3f434688670c76 0x199c0b984af0922)) (q (w 0x1642508aef13b2 0x3a8c74d85851d26 0x3a5c5198e8f0b5e 0x45798437095a) (w 0x15e42888b70886f 0x18ec3c983408b27 0x25dc2b68665058a 0x1e643c8867d0d72))) (q (q (w 0x176c2ee82370c26 0x3f4751868d0baa 0x276433381af0922 0x3a3c2d78a931d72) (w 0x164c2568e971466 0x2bcc7498059086e 0x6844cc45fb8002 0x15b456380830da2)) (q (w 0x1e6433e87090d72 0x17742e9835b0c26 0x3a8c34686810d0a 0x17ec24081af01fa) (w 0x28cc3338e8f0b5e 0x3ae42568e9713b2 0x10dc74985930922 0x18060008af300b2))))))) (q (q (q (q (q (q (w 0x15b41438aa51765 0x1c2452486d10c36 0x141c3db87b5020a 0x180431d84e70cca) (w 0x16bc2fd848108fe 0x1a3451986671d1e 0x5cc24880fd1d46 0x3ae44ec84ad1d2e)) (q (w 0x3a4c02c84370b26 0x28d2000c00115e6 0x83a02cc57f0ef2 0x189c14382a70776) (w 0x27d433a85dd1962 0x19943db87af0e4a 0x1a443468b2b0b5a 0x3a5474480010a7e))) (q (q (w 0x3a3464189a4886f 0x1a3431e8e8b086e 0x3a842a88e950a7e 0x3a24577857f035e) (w 0x3a7451a80010a9e 0x153c7448aef00b2 0x2bbc02c44378002 0x16674480010a9e)) (q (w 0x177433a8975041d 0x18a43118287054e 0x263a2c9c6910d1a 0x19e415d8eb306b6) (w 0x1c244fa83050da2 0x141c3db87af020a 0x164c2d6840f0cca 0x14fc348868d1962)))) (q (q (q (w 0x15fc0d7856f0002 0x164c65845fb8c7a 0x1f0c4bb86650b5a 0x14b42ea85dd0cea) (w 0x14fc348868d0bf6 0x15fc0d7854d07ce 0x18f42a78e8915de 0x17ee00085511d2a)) (q (w 0x2a441b681a1103d 0x32c41248eb30da2 0x19d42ee85d7046e 0x1c2435c89f50cf2) (w 0x16bc33287b70f5e 0x2a4c74585fb1d1a 0x14fc348868d0c7a 0x3a542b78e9d0aa6))) (q (q (w 0x402c84370aa2 0x3ab45764059946a 0x288418d88bc8343 0x145c28a84fd0e2e) (w 0x10244c344378ae6 0x75c0508a05054e 0x27ac08887168bf7 0x17ec1078315064e)) (q (w 0x30ac28385c1004e 0x2c24246852d087a 0x154c2a883f3185e 0x3ab42bf830b0002) (w 0x15342a78ead07ce 0x2ad44f546018002 0x2b54107467d936a 0x19f418d83150e2e))))) (q (q (q (q (w 0x14b421e8507004e 0xfcc243848d0842 0x15445c3854d07ce 0x2042351ca930a9e) (w 0xc6c47586b583aa 0x7dc0fd88bd1c2a 0x15fc30086a303fa 0x164000854d086e)) (q (w 0x145449d83e6886f 0x2cac2e085fa8c03 0x14622fdc5530aa2 0x10c2ef829f16f6) (w 0x75c05085fb12aa 0x9c3a08111150a 0x14b421e8acb0a0e 0x121c246894f0842))) (q (q (w 0x25741f383f31612 0x18042bf88c71276 0x153c2a8853f086e 0xc2c02c80010a9a) (w 0x13f443a8486886f 0x15440d08a93170e 0x68600080590a9e 0x174402a801d17b1)) (q (w 0x29340d185a50b4e 0x1edc3d684ab0ede 0x5e42c280c90cca 0x21a445f88c113d6) (w 0x212446488c5116a 0x136a0bcc6910d1a 0x15442fd8a510786 0x359a2fdcead0002)))) (q (q (q (w 0x2382300c20f15f6 0x18044ad88411566 0x136c137826706ae 0x76404d80b50c4e) (w 0x14fc38b85fb041e 0xf9c0d785530aa2 0x42a6854f1d5a 0x327461b886e8d47)) (q (w 0x7c439881ef06b2 0x2b5455a8cab041e 0x10dc23881790d46 0x10841fe857f035e) (w 0x17042d680870a62 0x4142a88b091856 0x141c246802703ce 0x10f40d083f30a5a))) (q (q (w 0x153c75683e7185e 0x5e602c80010a9a 0x2bfc05a8b770a31 0x2b2c08885fb03b2) (w 0x257441f894f0e82 0x170401381e702f2 0x14c421e8c2b0a0e 0x2c2424684210a5a)) (q (w 0x3ab41f383f3185e 0x15342a785510a7e 0x40d0857f0aa6 0x29b44d2417980b2) (w 0x24dc49d892f1cb6 0x7dc0fd8933127e 0x177c4a145fb83fa 0x389c2e885cf0b0a)))))) (q (q (q (q (q (w 0x1ef43e18a4d12ee 0x8dc43987150c7a 0x8941e3827d06b6 0x1a8e14f868d045e) (w 0xd6c11b8ca110e5 0x8c411383c704fa 0x1a34351841f0b5a 0x8145ec46a3853e)) (q (w 0x68c1838b690296 0x1df425587090ee2 0x2a1a0d1c6910f06 0x174411b835919e2) (w 0x255c42085850346 0x254444889091292 0xa7c351895b10c6 0x28402181f503e6))) (q (q (w 0x154c2a8853f03ae 0xff42bf81af0002 0x180445741a3810e 0x7cc1d0825106ae) (w 0x2c420f85c303ea 0x3240d181d90136 0x11c42a98717022a 0x17ec1f3857f035e)) (q (w 0x153c346853f0aa2 0x429884210a9a 0x123401381e7020a 0x107a058c487087a) (w 0x2ad409781ed0b86 0x2c433e412f8a0e 0x141c013812f0842 0x121c296843d091a)))) (q (q (q (w 0x17ec2a683e707e6 0x154421b8a93170e 0x15fc0bc868d0a7e 0x42a781a100b2) (w 0xdb41aa88de8163 0x16142ef851906b6 0x20fc4a38955129e 0x79c058895912ba)) (q (w 0x14c421e8507004e 0x121c24684210a5a 0x2e1c2fd83e707e6 0x10dc0d08a9302f2) (w 0x154429f868d00b2 0x42a9854d0a9e 0x186c5db820e80b3 0x27d452489790e2a))) (q (q (w 0x1edc3d787b50e4a 0x1c5c598831b0cca 0x14b422085071956 0x177c750895f0bae) (w 0x18f42d78b6b0bba 0x3ad45498a351d16 0xf9c24b8e8d0816 0x3a742b78e9514e2)) (q (w 0x154429f868d1d12 0x12442a9854d0a9e 0x402c85710aea 0x24bc2d78e1e8163) (w 0x24fc49d8b9b1256 0x2a4c5c389d71266 0x154429f80b1095a 0x16424880010a9e))))) (q (q (q (q (w 0xbe4646848680b3 0x1f2c59086350842 0x19d43de876f149a 0x2c62ef85850d1a) (w 0x2bcc00084ad1d55 0x2772097c0591d26 0x12b4097865507e6 0x1647498af30002)) (q (w 0x26940588c9e825f 0x429f868d0c7a 0x16bc02c80fd15e6 0x27742af8c308163) (w 0x2bcc00080b11d22 0x2c602c8e9b1d26 0x26a4748863d1c3d 0x2c424884a10aea))) (q (q (w 0x3a6c0978e970b5e 0x3a4c57980010a7e 0x1647478ea31466 0x4be03485da8163) (w 0x19942d685931765 0x18f433a87c312ee 0x27744fb8e910bba 0x12b4000853f0d1a)) (q (w 0x2bbc4df8667035e 0x2bcc7498a9313be 0x92415a417980b2 0x15b41ab85d3048a) (w 0x734107872106c6 0x346c31e8191039e 0x14fc3488e91197e 0x199c0d784ad0002)))) (q (q (q (w 0xf747498aef137e 0x68602c8af3185e 0x2a8413b80b51889 0xfcc24681a11bba) (w 0x2bbc4df817907ba 0x3a4c57984ad13be 0x5e602c8a931d46 0xd141b68aa31061)) (q (w 0x9245d941a1858a 0x8dc0d081a38ada 0x1c5433a85dd0bae 0x1edc3d786b913ea) (w 0x15fc60a86670cca 0x3a444af863d1852 0x429f868d13ba 0x3a5c2d780fd1d26))) (q (q (w 0x92456d41a180b2 0x1c942b683bb1946 0x83c3db872106c6 0x18f40e781cd0cca) (w 0x1a347488d1b197e 0xf6c000853f0d22 0x15fc33381af07ba 0x294a128c0590a2a)) (q (w 0xb143688637020a 0x1a215ac05901fa 0x1a612485d70cfe 0x1f2c5d982b50ada) (w 0x19943db87ad0e12 0x16bc02c8ea30d1a 0x376a15ac0010ac6 0x61221bc5d719e2))))))))) (q (q (q (q (q (q (q (q (w 0x46c429881f1546 0x1b3c4e486d10216 0xd6c1a087130e22 0x10dc11b85d30d06) (w 0x2d2c5c587170086 0x42b18e930a7e 0x16bc12882b50c76 0x3f41628487035e)) (q (w 0x12345d9809b013e 0x2b743cc8af307e6 0x15fc3338e970f6e 0x2c40bc81a10a2a) (w 0x3a3c5198ea31526 0x116430d411b80b2 0x1d541ec8c210c2a 0x76408b850f0ea6))) (q (q (w 0x258c56e811b041e 0x1dd43cc87b712ca 0x42b183fd0d1a 0xad4320863f0b2a) (w 0x3a5c24385af04a2 0x15fc3338bb30136 0x6841f9848d0a2a 0x2a4c74780b102f2)) (q (w 0x1645798a331d46 0x8dc55183448237 0x42c14f843710a6 0x83c5a587170086) (w 0x1c2435c8e090da2 0x27c04d811b0e4a 0x3a4c2b682c51766 0x15fc33381af01fa)))) (q (q (q (w 0x2bcc1f9848d0a2a 0x16bc0d082510ac6 0x2c40bc8e8f1d2e 0x1645198ea31526) (w 0x1a45d940438002 0x121c12885630086 0x2bcc00081a107e6 0x3a5c2d78a931d46)) (q (w 0x28cc74780b102f2 0x1b440d1404380b2 0xc6c33287b70e12 0x175c0828cab0e2e) (w 0x10fc23f85dd0a0e 0x3a444af863d16d6 0x15c40b989d909ca 0x16bc02184910aea))) (q (q (w 0x3a3c05881791d2e 0x14fc3468ea31526 0x3f47498af30002 0x2dba000c0591466) (w 0x1e82021c51113ca 0x17041aa86f7071e 0xf7c4dc824f1542 0xddc31e872080b3)) (q (w 0x2c61fb850680d3 0x2b7a07ec52d0af1 0x1db4461411b86ee 0x15ea0bcc8b70fc2) (w 0x91c62741858a2e 0xf2c5288a628343 0x2ebc54041a3879a 0x50c1768102841f))))) (q (q (q (q (w 0x2a144594251827a 0x1a6c34a8956856b 0x10de6b8862687b3 0x255221fc001162d) (w 0x1f62220c6950d2e 0x1faa23fc1bb036a 0x45a18a45011e 0x149a28cc0011cda)) (q (w 0x1fe2293c00102ba 0x1e5c545452d811e 0x15be5db8ade8adb 0x20c22c9c0011105) (w 0x21322fdc853036a 0x180641588070362 0x273a333c1b90ff5 0x19f6000815306da))) (q (q (w 0x25ba2b7c56f15d1 0x1a360008ca50216 0x3502348c0011725 0x119c44546a38eb2) (w 0x1c0e2338bda8d9f 0xc1a388c4b90afd 0x3662389c3190406 0x34a442e47178002)) (q (w 0x1d461ec895c8e43 0x3882333c1b50ccd 0x10a45904753865e 0x1dbe25c8b4c8eaf) (w 0x239442881bb0fd1 0x239434e89168eeb 0x249434e88e68ef3 0x286467088f08efb)))) (q (q (q (w 0x3c4088813c8f07 0x1e4e2f98be68f23 0x244a3ccc9d10689 0x252a3cfc9170d36) (w 0x24823d7c94f0d36 0x21723dac9250d36 0x3a3dbc8610d36 0x75c38847c38366)) (q (w 0x251c34d89428e23 0x1a6c24c87f68f97 0x21ce55180b28fd3 0x23c243ac51513b9) (w 0x22b41dd4877933a 0x220e0008a3090f7 0x284c4ae869d11ed 0x22be0a78dbc9117))) (q (q (w 0x199c3fe81bf103d 0x11043a846018c02 0x231c0a78a2e8ccf 0x440d883f10c2) (w 0x1f1600087c48ea3 0x5940b081e517a5 0x435181a89257 0x24fe1518d048d47)) (q (w 0x202a4a0c5170afd 0x442888b71966 0x162e000858a92c7 0x33724b7c32f1c7d) (w 0x25d61db828706b6 0x23ba0c7c18f06a5 0x1f6a4bcc82b1bfe 0xeea0e0c81f0382)))))) (q (q (q (q (q (w 0x184435e497592ea 0x25f235ec3871a1a 0x2c3c613497d8002 0x458a4981870e) (w 0x263669f885a930f 0x263e4fd85f31a65 0x12f40e0c47f0381 0xd1a23fc1af0afe)) (q (w 0x36b21a3cd830e1a 0xeec0d58307050e 0x439284ab0e12 0x69e00081a68e1b) (w 0x6a20d5c0010355 0x40d641a98002 0x14a60008528835b 0x14aa292c0010a49))) (q (q (w 0x423c452b8002 0x11ee000847a88f3 0x11f223bc00108ed 0x4522447d8002) (w 0x25c600089709327 0x2cba4ccc0011625 0x44cd499d8002 0x25fe000897e9337)) (q (w 0x1f3a349c0010d25 0x43e647cf8002 0x1f4e00087d28f9b 0x1e8a3e8c0010fa1) (w 0x45a847a38002 0x26d60008b3a9353 0x23244ec0011139 0x41d1408d8002)))) (q (q (q (w 0x229600088a48747 0x5ea4cac0011329 0x459c417b8002 0x262e000898a9427) (w 0x296250cc001145d 0x45a34a218002 0x1f7e00087de944b 0x2d3a324c0010c91)) (q (w 0x44e74a278002 0x28be0008bba939f 0x3262518c0011749 0x46d44a338002) (w 0x28f60008bac946b 0x36ba3e4c0010f91 0x46f54a458002 0xb0e00082c29497))) (q (q (w 0x27b252cc0011681 0x470549ed8002 0x29960008dd694c3 0x38ea536c0011c69) (w 0x44324a878002 0x2a2e0008e5090cb 0x3922548c0011c71 0x44c44aa78002)) (q (w 0x2ace0008e729313 0x2d0a56ac0011b21 0x43734adb8002 0x1b9e70087d28003) (w 0x164e34c85931739 0x217a56ec2a71155 0xf0c3144af39cca 0xa9c2c543c38aee))))) (q (q (q (q (w 0x19f62a2867c95f7 0x162a4e7c153139d 0xa41064aff84fe 0x28c1414b0f8502) (w 0x12c430e8b789627 0x9f46e08280962b 0x69c5918afc962f 0x2cbe04781aa95fb)) (q (w 0x22aa097c249025d 0x35442bf4b399986 0x66a5a0cb971677 0xddc41e4b438aca) (w 0x286c23d4b4792b6 0x2d3e14a87f4969b 0x69a5a8c14d0351 0x32e08381230196))) (q (q (w 0x2d4e197832d192d 0x259c0634b61879a 0x1c445fc4b6b827a 0x12ac3494b718af6) (w 0x2dc20d6c1ad16eb 0x6bc49b8ba115de 0x2dee14f88aa96e3 0x6dc42f4b7f992e)) (q (w 0x2bcc40c8b710fea 0x11b456e862695e7 0x24dc2bf857d0a26 0x217a236caf3035e) (w 0x15ec5fc883d0366 0x12f453887f50a36 0x6bc49b8bd708da 0xa64455446d95e6)))) (q (q (q (w 0xf325b8c3cb15bb 0x2ce25bdc1af16f6 0xe4c59cc83d0366 0xf241348b7b192e) (w 0x217c1d781af079a 0x1fd40d9883c96f7 0x6bc1de82ab1a06 0x4dc49b851316a6)) (q (w 0x2dac6e643bd95e6 0xe5c41e81b30fea 0x4e41de83cb04da 0x217c0d78937026e) (w 0x4e65798b7b16a6 0x1cc43ae8d2700d9 0x39c3e9801f0072 0x13944918171027a))) (q (q (w 0x12e424b8aeb09e6 0xb4441e81b30fea 0x9b4132839711ba 0x217c0d789370706) (w 0x15ec2bf8b710a7e 0x2d4c4ac869b0272 0x2dec665832f065a 0x11b44a98af3035e)) (q (w 0x2bcc56e8b52803f 0x2fc04381ac80db 0x20f40a681b30fea 0xe0c136839711ba) (w 0x256434d806d0796 0x6bc6658b530262 0x217c236895315e6 0x2ce200fc01f020a))))))) (q (q (q (q (q (q (w 0x7c1e6885f075e 0x317c5bf406d835e 0xf341e4826900da 0x7e57981af003e) (w 0x25f439287bd0769 0x1a643cb83630d26 0x23cc0dd885e80db 0x20f205fc7f5003e)) (q (w 0x24dc42f81b51afe 0x2fe05f801f11e6 0x35ea09cc9f50f99 0x1c9434941718012) (w 0xed64be8ac484db 0x2fc40c81b910bd 0x2b0200fc01f11e6 0x117c73e40bf8492))) (q (q (w 0x104c2068b08877b 0x2b160db880688db 0x296a56ec4990fc9 0x2ce60b48af381be) (w 0x313a5a9c63d11ed 0x15d42464b6b8492 0x17cc3c98d3296e3 0x2dfe151858a96f7)) (q (w 0x2dca3acc7591431 0x53c4de4b739bca 0x124423b49bd82ba 0x2e4e2c2894e9717) (w 0x19622f8c7850be1 0x1184222465984ee 0x1d2c25581a8888b 0x2c0038c868e97)))) (q (q (q (w 0x23c5a68b2e8f0b 0x19642eb4b4d8d1e 0x19542f98b730f26 0x157c4ee83f3091a) (w 0x3aa456b85510ab6 0x2a4c3c184ad1d5a 0x1a7446546599116 0x1d3c4a34b7391be)) (q (w 0x25623a7c94f12b2 0x3ab25cdc8f30d3a 0x33bc59b4ba5895a 0x2c3e587827c975b) (w 0x2ebe4a7869d11dd 0x2ec66c7869d19c5 0x201a5d9c2850b15 0x1e0a5dbc81b0d3a))) (q (q (w 0x15e444589e51d52 0x2f6625786589777 0x12325edc2a90b15 0x2d63138be5016a) (w 0x1a3c2ad8d630b15 0x157c2f98b8f081e 0x15445c689c7016a 0x2f645dd8ba513ba)) (q (w 0x2d63c1888b0cb2 0x350232cc40f171d 0x8e42f84bbb8eba 0x22b415a423b8476) (w 0x7dc0fd8bb0856b 0x157c53a45f183fa 0x231c34e88b29763 0x17c45d88aee97b3))))) (q (q (q (q (w 0x15ea608c7831116 0x4f2615c563039a 0x271c6f14c2d8206 0x17f42f9842a986f) (w 0x3116214877c9873 0x17743bd842b0e9e 0x1a1434386d509ce 0x7643fb8391165e)) (q (w 0x1a3c2bc8d3b097a 0x30dc0d78a15016a 0x1e0c5d88c110be2 0x1d423a7cbaf1116) (w 0x158c3be883f1b76 0x2ebc3a7853f0aa2 0x2e6c3688b731116 0x2f645db810b056a))) (q (q (w 0x31fc4ee474f942a 0x12f46874c7d8aa2 0x17cc63e85790d0e 0x2e6c3688b730e9e) (w 0x30442f88c37016a 0x28545db810b1116 0x1d3e3c18bd9056a 0x2ebc594814f0eb1)) (q (w 0x158c63e89b71056 0x285405a866b0a7e 0x1d6644587830be2 0x10ac5d78c4508f1) (w 0x1b6427385f30e8e 0x23c59786850d0e 0x12f40ec87e50722 0x1d642bc8d3b0922)))) (q (q (q (w 0x1d3c368869d16e6 0x2d43478b9b1762 0x1e0c2f88c37035e 0x42c15a888b1822) (w 0x1d3e50a8bd9176e 0x1d643f284bd0af1 0x1df23acc7831822 0x30ac2bc87510aa2)) (q (w 0x6bc59787f7097a 0x30443c185f1186e 0x2f645db810b1116 0x1d625b9c68f142a) (w 0x1adc5978b730d3a 0x2edc085874f0e0e 0x30dc0d78a150d1e 0x222c60887830be2))) (q (q (w 0x31fc4bc474f97b2 0x14fc2a889dd136e 0x285405a866b0d1e 0x1e0c2f88c37035e) (w 0x2eba3acc88b1822 0x1d1c23c842910fe 0x1a3c3be8c710db2 0x222c61b81af016a)) (q (w 0x12442f88a15011e 0x1e0c60885790962 0x11e450d8b8290ff 0x14d463b8421028e) (w 0x124425b887f0996 0x1d6443fc5791a76 0x1a3c3f2882b011e 0x74c0e481af142a)))))) (q (q (q (q (q (w 0x30443c185f1186e 0x1a3c43f47599116 0x23c0e4883f035e 0x74c3ac869d0fee) (w 0x30443c185f1186e 0x2eba43fca151116 0x1df463f814f0d46 0x21fc29f855113ba)) (q (w 0x1a743fb883f011e 0x1a3c0e481d30eb2 0x30dc0d78a15016a 0x222c60887830be2) (w 0x1d2c23c45f18e9e 0x14d463b8421028e 0x1d3e24884788e97 0x1b6429f87470af2))) (q (q (w 0x1a8e21481a90d46 0x2d62f880b50ef1 0x341a2f8c97d1811 0x27441a147599c06) (w 0x1df6627858a8ef3 0x1e0e5488afd11a1 0x2de2136c26d076d 0x335a43fc5d508be)) (q (w 0x29543e7488b853a 0x6e434649798c6a 0x274612489748d1b 0x1e3250ac2950771) (w 0x239250dc61b12fa 0xd6c3e44a919c26 0x10c439f823e96e7 0x1cfe1218df68863)))) (q (q (q (w 0x19da5cdc7090d25 0xe3c6544baf8272 0x2f660e783ca976f 0x2862604cc950f99) (w 0x6cc5be4c11829e 0x2fb61c28bec988b 0xa9c66e8d190799 0x27442c54c838492)) (q (w 0x32361d780b5190f 0x312648c43b0a79 0x102264ac0990072 0x1aec3e8440998b6) (w 0x65e2b081968d77 0x316e5eb8bf91c9d 0x30b2081c4f30205 0x3372209c3dd0826))) (q (q (w 0x30b612083830532 0x2eba64ccabb0fa1 0x17325d7c5df0d2e 0x2a6a378cb210de2) (w 0xb4a64ec26f04d6 0x14743b74c9f81ca 0x32866e689dd0edf 0xc1c16c80cf0d55)) (q (w 0x1c9438483b70606 0x17c434982910516 0x328e1f4817a8d57 0xa4a0e8c1d119d9) (w 0x32a61208d0d05d2 0x316a658c2491541 0xbe42df4c5b8392 0x32ce3a487d285f3))))) (q (q (q (q (w 0x13da35dc4290d75 0x13de0d481ab021e 0x28a65fcb750351 0x2182670c28102e2) (w 0x5e44594a0f941e 0x158c2f9868682f3 0x1a1a672c4ff0736 0x230c45e85f318fa)) (q (w 0xa9c44a4d079192 0x1a1c50586271a1f 0x1a6c46186951192 0x212268cc0b5118e) (w 0x6bc0eb87e1115e 0x33944138d0f0796 0x22be2a888b90a7e 0xfd42078d0f1361))) (q (q (w 0x22bc45b8b8f13ba 0x22f42ad85511416 0x17f446080b50d1e 0x1a6c46186951192) (w 0x343c52343f5918e 0x22f456b84ed07ce 0x1a6c46185fd016a 0x1a5446483f50d0a)) (q (w 0x53c35148af918e 0x8c421583c31172 0x21246208c73011e 0x6bc0eb82ef0fc2) (w 0x22dc68783cb078e 0x17f41fa8685115e 0x3394413868f0bfe 0x1a6c46186951192)))) (q (q (q (w 0x346446080b5118e 0x2a4c70180588787 0x25ac1538be5143e 0x2dec4ee8551163a) (w 0x1a0c3438c43095a 0x22f41e185f31a0e 0x230c34a88c919ca 0x16605a88c70d36)) (q (w 0x21245ea808f0e95 0x2aa427381bd1526 0x282c1f388b70fc2 0x19c424884bd0962) (w 0x22f42f98ddd0f26 0x230c4648ce5104e 0x22e21e1c6c71006 0x10ac0a6808f0d46))) (q (q (w 0x6bc2bb8c731092 0x22dc1e687e10d02 0x8c425e84b11416 0x209c31286270ce2) (w 0x23041c388b119ca 0x357c1cc8c410786 0x230c4648059072a 0x2d4463869b0d2a)) (q (w 0x23c35143f58d1e 0x18a43f088490aee 0xf3411381af03ae 0x54c3e284bb1ae2) (w 0x23044588ce5104e 0x22f42658a708bff 0x22dc2ff88b90856 0xfd42fe867f070e)))))))) (q (q (q (q (q (q (q (w 0x357c1cc8c410786 0x230c4648059072a 0x2d4463869b0d2a 0x17f445e8b010d1e) (w 0xfd433f869b1186 0x16446386951192 0x89c6b888948bff 0xfd42ff84ad0c52)) (q (w 0xe646af8c410786 0x232402c8387072a 0x2d434d86951186 0x19ea02cc8c70d1e) (w 0x6bc3e443c38272 0x17fe1ed865887eb 0x209a32cc4fd0ca9 0x73c42487e11c56))) (q (q (w 0x15ea457c1af03ae 0x124458496b95d6 0x118424349b18f2e 0x2d44cf88e688c3) (w 0x282e5b488ec933f 0x14400a823914e5 0x1adc4da81a90686 0x1e5c3e6870f0fa6)) (q (w 0x111c23189e8943f 0x154452d853b0996 0x1a6c54f88be9603 0x7544d14a9f918e) (w 0x1eb45674c439362 0x124c3994acf8e3e 0x8a41314493892a 0x2b5a114c3cb0792)))) (q (q (q (w 0xa543e4426395de 0x2be29f80ae892b 0x15d44ee8573083d 0xf405c8b42883f) (w 0x97416f8a728173 0x32c091821b0026 0x4e0d581250776 0x2892065c3630785)) (q (w 0x12dc57541238c7a 0x86e2f98a02824b 0x123416fc40d1851 0x88c3d0440d8916) (w 0xa0c1e68a8f157e 0x22a41528ced0502 0x2d4499808f0fe6 0xb7c2bf4a73810e))) (q (q (w 0x244c245848d0afa 0xb7e043893314e6 0x24cc1f989dd0ccd 0x23c489848d1606) (w 0x217416f81d70fe6 0xb7e04380b50922 0x15fc49988750ccd 0x2b9c05a4a738afa)) (q (w 0x29ce2488a7295cf 0x159c3438261015d 0x17442e6844f0bba 0x22a4124894b0b0a) (w 0x1c4c11b8147040a 0xe1c6138355060e 0x236c366877b1392 0xafc16286d50dae))))) (q (q (q (q (w 0x42c4f681ab0576 0x24c444289030636 0x199c22089531186 0xb7c42e883b12aa) (w 0x1fcc40b868f016a 0x2d40e781d503ae 0x10a057c943035e 0x1d9c1aa40438a2a)) (q (w 0x15441c38ad90a72 0x2be0578a72840b 0xb7e29a8d390a71 0x3b607684d70305) (w 0x60e37481b51089 0x14d641d81b510b9 0x1f32009c013076d 0x25c2374c0b51346))) (q (q (w 0x17ec4734713836a 0x1d9e64c85d08bf7 0x22a641c81b511dd 0x29ce46f83151195) (w 0x268c05a85f11099 0x20c45b688289607 0x17ec4cf4831903e 0x14a22fdc9a311a2)) (q (w 0x28342fd8831029e 0x268c34987cd0e4a 0x23d40da883e8bf7 0x2b841c08dce9063) (w 0x2d0e4fe858a933f 0x3266490815d11b5 0x1822672c9e10b15 0x26a2683c26f0cfe)))) (q (q (q (w 0xc6c3fb4d0f858a 0x1a5c3e94d198fae 0x1b44380856c9a37 0xf542e589008e03) (w 0x137c3254d2787a2 0x1ef41b180cb0cee 0x5640d4464b92fa 0x43c186831106be)) (q (w 0x264c2f887c90956 0x34a61d780b50d26 0x36c4059835d0d51 0x5546f6419f833e) (w 0x77c0cf89b51336 0xebc05a86930d72 0xc440488093033f 0xee41dd8d2906be))) (q (q (w 0xebc05a897d0e3e 0x34a634a895883bf 0x21269cc3ad0055 0x16e06280c700b6) (w 0x206211fc6f5047d 0x71469746f583aa 0x377411689b8838b 0x158c0e4857c9a5f)) (q (w 0x25c5498c569a7f 0x27b26afc0bf0136 0x2bd24f6c3130372 0x106e09d813f0836) (w 0x2dba1dec0650779 0x354257ac51b0a3a 0xa744114d5192ce 0x25e62c289789ac7)))))) (q (q (q (q (q (w 0x1f6a6b3c18b0d0d 0x18526bdc85d196a 0x360e42e88630e42 0x2eda02fc46500bd) (w 0x26f44734bb78abe 0x365e2bb848c9b23 0x1f3a6ccc4e709a1 0x2d444314da992ee)) (q (w 0x2d426d6c8e11082 0x36ee0438daf96ea 0x2b6a1d5cb750755 0x24341f34adb8f2e) (w 0x162a5bac4b9095e 0xa941e644c7898e 0x184a6e0c1d71b7b 0x6b2201c3ff0806))) (q (q (w 0x2744f541ad9a72 0x13840c5817c93d7 0x375e1c38c2717fa 0x332c07582230665) (w 0xe1c13a8249078e 0x375c2ed8d0c9997 0x337466482e91526 0x28446658c2718ce)) (q (w 0x268c6fa8c2d070e 0xa1463389ea9993 0x1da469949eb9be6 0x32124b4c9690916) (w 0x25a42248ba908c6 0xa0c6c682e906aa 0xe1c61682491a1a 0x9dc21c83c688c7)))) (q (q (q (w 0x33244f5824908c6 0x26c41c388bd1422 0x22544d18df5185a 0x22dc1d687971162) (w 0x12324b4c02b075a 0x363a4f5c48f08be 0x162a664ce190d36 0x1a544494ccb92d2)) (q (w 0x34a44ad4ddb9b1e 0x15f45c689dc9a53 0x12b475689d91caa 0x378e34a8916971b) (w 0x23bc476897911e5 0x7e467a4979816a 0x37966f28cfc99eb 0x1cc26f3caef1a75))) (q (q (w 0x15446f34deb82d6 0x321467a86069bcf 0x27c1fc879a990b 0x37ae0b48dea8f37) (w 0x37b61ee84cb18ed 0x37de2bd8eb91ca9 0x31a26ffc09f0b15 0x6cc3f24c698b36)) (q (w 0x7060e0882b109a 0x348c508ca111345 0x3fe07f89689a47 0x32ea3eac3e10fa9) (w 0x12cc5ba4245848a 0x155e2ab8a7496eb 0x65a2b6c6990ad9 0x10542ff4197839a))))) (q (q (q (q (w 0x17fe3cb8b50882b 0x2ce2346c3a50d19 0x1e5c4224a758012 0x2ce664e8bd0908b) (w 0x37b25a8cd791aa1 0x3ab45954c9d87ca 0x32ee75689f69657 0x2aca699c9fb1a65)) (q (w 0x12b411a4ab39346 0x1c0e1ed8702846b 0x1c4a4b0c1dd12c1 0x1e5c06543a7874e) (w 0x104e20b84128197 0x180a380c6990e01 0x1a5c5434603990a 0x13de1d684f68e27))) (q (q (w 0x8ea4bcc9a312f1 0x25a44b1423b83ba 0xf661ec8a6492c7 0x32a2386c3a50e19) (w 0x2d42fd4a658492 0x634e80008bf7 0xee234ec9f30e95 0x29b23a5c3af016a)) (q (w 0x2d45594a6d8d36 0x1c0e1f18702950f 0x32a091c6950245 0x12b458a40cb8d32) (w 0x15c62b88eb88d33 0x6a2545c7971515 0xcb4003497392e6 0x27c6824ab3865e)))) (q (q (q (w 0x32163a9858a962b 0x32a61c7838b181d 0xb32555caab1091 0x36aa00bc04f002e) (w 0x73c2bd4d51850e 0x379e2658de69b57 0x366a5c5c4211715 0x1fa40574ded84ce)) (q (w 0x20fc0a688de815f 0x1fca3f4ccb90d36 0x10aa700c7f70d36 0x302c25884e3160e) (w 0x249a258ce5513ca 0x1fda704c9250d2a 0x3342705c7f90d2a 0xf2a709cc3d011e))) (q (q (w 0x238270ac299157e 0x369270fc8df0d2a 0x20ea6d2c38713f6 0x237a710c83f0d36) (w 0x218a713c8db0d36 0x75c5f9452d8a5a 0x38ae5088afa97e7 0x9b222fc45f0885)) (q (w 0x2b646fa4e358626 0x208a71cc9a3139a 0x35dc2ec482389c2 0x90c4d9829d0c4e) (w 0x182c5bc45f78bee 0x26ce17f82808c17 0x21fc3138e230c45 0x18025bcccaf0bea))))))) (q (q (q (q (q (w 0x22e2711c1af0332 0x28c271dc80d0216 0xc9c46f4e3f9496 0x34941e64e49900a) (w 0x39560e389ee9ca3 0x233a72bc31b12fd 0x242e428890b02ba 0x1de63e387790fbd)) (q (w 0x2c3a72dc31b1249 0x38dc0d442438486 0x19422547df8fbe 0x1400480a28897) (w 0xc1c16b82cc9ccb 0x13542644e6d8612 0x2dfe5088b7e8993 0x22c2739caab10c1))) (q (q (w 0xc544aa4a7394e6 0x218273ec8c311e2 0xb0a744c85906f2 0x36a47444e8b9546) (w 0x2de65bc8bd49b53 0x2d162e58b4508f1 0x3a3642e82950fb5 0x232a747c71f1949)) (q (w 0x239c47287e50ad6 0x15ae4d1884d016a 0x2382748c11101cd 0x28a6514882906ee) (w 0x9fa6b1c2a31ac5 0x17144fb822d0ba6 0x29a2116c589081e 0x31a42ed427f85b6)))) (q (q (q (w 0xc843a145d38baa 0x30723a1c50b0a1a 0x293c65d49f7895a 0x2ece1008bb294d3) (w 0x227a020c04101ad 0x6aa06bc4eb12ce 0x5246d886ad0126 0x13c00941498296)) (q (w 0x2e8c12f86a88027 0xee41db82190cf6 0x227e12a896089d7 0x3076059834100aa) (w 0x31a640f836110e5 0x3342749c1d51b85 0x180274ac29b0542 0x264274bc3870722))) (q (q (w 0x13d40804e9982ce 0x78a080c19906aa 0x158c5e3810102c2 0x6bc74b8ced0c02) (w 0x215c65041019d2a 0x2182080c1011d37 0x217c6e6853f0c92 0xddc43188570056)) (q (w 0x218c42b8d7f103e 0x4040d78753109a 0x3a7624b8c3e8203 0x36471181970aba) (w 0x18040b0885706aa 0x2eba0cbc1af19da 0x218c015885b1772 0x26846784bb990ba))))) (q (q (q (w 0x88c11889af1772 0xe0c1528dc119a2 0x2ee61ad83350702 0xc4c4f086b30f9d) (w 0x9f4424892b0402 0xac55289a10132 0x1c842e646b3866a 0x9e40628a39097a)) (q (w 0x218c4958359046e 0x8941058e9510b6 0xe3442c87cd0ef6 0xac5dc80b50712) (w 0x1f3c4e483030576 0xac10088490626 0x21341c48e950d66 0x82e3fe8bb9016a))) (q (q (w 0x1434285845b0ec1 0x266438a85cd1b26 0x213c015885f1472 0x1ff4193885b10aa) (w 0x27d442c8861046e 0x26c42887cd0ef6 0x1acc105827d0506 0x18040df83891d2a)) (w 0x218c5dc80b5109a 0xac0d7835b1d2e 0x20b8ffa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,626464155262989642046774902816),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,131654728310957843974451386258009095069741651149639352944263610383),(11,282270278373146871829478203407),(12,1324114368224616471),(15,933921),(21,516126),(23,936862532081139847),(26,1024063),(27,15772237994),(31,954875282531164297),(32,4381525421720729461004257048363161),(33,139103993299161),(35,70427603630808318149271692),(36,12550668351),(38,10805813311),(44,1056822),(45,515044718053547161499015979144),(46,544755279439118145865691332752),(47,111611974221965),(49,96768768655499),(52,2535600816705977672618147727015965),(54,20771641885506027784754795814830170146),(55,842270998262898835),(56,16616688715103144019930474951534026758),(59,58337054090517623562469515),(65,11437499272096421175334),(70,12322888955985366491143),(74,193138594659002634868287946758),(83,8670811983992216232071),(84,6936818042713054355603),(85,68727329415222),(86,6457018031068129869854),(87,1080943084063825999),(88,972892981723054215),(89,1414163272303001626),(90,1572993),(91,42041724011791175806477962156744720518),(92,42041460221606552703925741808837075081),(95,1058448728514699406),(101,563009333223759931),(107,8892375604000712237256),(116,6494042126903478927390),(117,1139542662825058485),(118,703175635050066454381190127628),(119,10183021592041931055122),(122,527418073891008798754985894024),(126,986407079811612875),(127,663615),(128,463043982811736499382873497630),(129,995394484165582994),(141,114852565058373786924490781),(143,125359158403229),(145,4612231017211466842174),(146,1085492869354709201),(147,113813010899089),(148,1058471271321952459),(151,71032730812568866141888668),(156,25569525822),(164,4516430429586883489506388464544262402712248347),(170,117570471193471488694116358),(172,16616688732437931716369072554770653190),(175,1825580289944514897476308764278790),(184,96768768565387),(185,125358554357967),(188,111230030769548350676860982),(189,38689869460746876463071270),(190,8154375214670621786268),(191,835647),(193,96718788228419618752159773),(194,14765260953),(199,8154303151577884762267),(203,465521978510415021041527300126),(207,74834913250454838169980008866627780408788549403492358),(208,842269347116310662),(209,76169447916700388346265752),(210,1139526716819398811),(211,10551816850933027127318),(212,10551816850933027127310),(213,10551816850933027094542),(214,4722614197893325832206),(224,105563586428961),(226,65289410557456870878118033),(232,869298093920821393),(239,136126074233633746216239283035503025455135),(241,56523923687580200839815198),(242,94018043199622),(243,98416425255046),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(247,95117554827398),(248,99515601338502),(255,282281160255261575416230772770),(258,1139531115201519770),(259,1324087979945549830),(260,123617129618052973334986786),(261,57128644847288303281774622),(262,11275657350),(263,916142128071627735384957280306),(269,9335137998013403193519),(276,8412584595705812050080),(278,4888642616726858345610587409866894),(281,15637733510),(282,1085496718115176655),(285,20605305834445075151186452002658992134),(286,1342104577746755594),(287,1819512526527094794),(289,1058442681200779432),(290,1085496717980688557),(295,9335137998015013798062),(296,534854175943384603354314457224),(297,1053944578930204810),(305,1085492869287502028),(310,4722659250934311747616),(312,76171182140358783877128334),(319,1000293334364073784938147889181),(326,13577871088677286715496),(329,9335133493863080427692),(342,1085495066498539680),(346,12886147129),(347,2535581007851665260734022372622370),(353,576493741612023834),(357,11289668611578937106450),(358,282270278373146871828672757766),(360,12483723443),(361,12081062034),(367,8117553796211801292946),(371,1026941126128033995),(377,16443482301),(380,59822521210098784730594229708680224808),(383,9298240006267967250602),(395,1058466322915647630),(405,2028399433919380983149711151349784),(414,7505387856700126030729720984199195),(415,11584825526706189451290),(416,1414163272303001642),(417,1414163272302936090),(418,1414162721943142426),(419,37783396492986988307562525),(423,950362888018804883),(435,11585118260682304167978),(440,123617277192009961460531234),(444,113643749955257346237980728),(445,986399381686542483),(447,2515266397298923014271456770277404),(454,851283145185796126),(465,562985691509047338),(467,562985690770694173),(468,1026942225102790813),(469,38688983814345163366719502),(474,4722875449006535196720),(478,119860794843279),(481,4722929492202868949052),(492,9298239943586542501944),(503,1468216364308684806),(504,1468229558448218118),(506,5940428088225068187696),(513,13577380161132188737607),(516,564558995558641340972977619097),(518,8412710712440176369806),(520,7416487435122425118868),(521,517519691585273118271856623762),(522,1053970420540760265),(525,564567458592767445992035500180),(527,76473118406817720896331912),(529,2028466290842674116885172300431366),(533,8634067138824709456076),(536,32039412254177978139107338),(537,990912327162749075),(539,72846414644858892733243558),(540,9335133493863080468652),(543,576496490458120222),(544,16107184253),(546,995415378242396298),(548,128657693171867),(549,1053962173398212751),(554,247604330274300416515931127814),(558,1135039063264690346),(559,1053962173599563979),(560,995409880751382726),(561,42041703709566067828068589836415844494),(565,435806883542358030672054009992),(566,1058466323519627465),(567,792729753027223687),(571,1504246261309063238),(572,1504246261309063182),(573,1504246261309030414),(574,1504245711217672206),(575,1085486267921604641),(585,123314603015258981840576578),(586,38689795484596856615600145),(587,125358554357905),(590,122407908650548009959440401),(594,1026937277300465809),(596,9298244509316563935374),(597,3547423),(600,76473450412181152413106336),(602,1085492868750647441),(605,9335137971074227364009),(611,93469628940337),(612,34458075608697675058839570),(621,9298244509314483323048),(624,139102986346675),(629,4326861850884377005263532365592738160592568352),(635,8296213649545309759541139105619982),(636,1058471271321960655),(639,139103925969053),(649,125358889861273),(652,36225641522074530447049402923450884118),(656,109411771653780155100643355),(658,1558296054712647754),(659,12765561280206010277919),(660,1558296054712582170),(661,1558295504352788506),(662,1134986279256711183),(663,14832787611),(666,1080949679992610849),(682,1139531116543705242),(683,139104395944141),(690,1139536064882999453),(691,307042983687456028022492430370),(693,65894058092349051057471520),(694,11806479192865622130720),(695,7708226831593123118503808989888592),(696,139103523512529),(707,194620672491619),(708,15637995687),(709,1425470),(713,309517351944683001579194015773),(719,125358353014869),(724,13208413754460270542886),(734,297137347494716228791800496162),(735,891425031574052344718489354278),(737,16108036264),(738,15638003880),(745,1058470170803470504),(758,277331515939561726010775109666),(759,2515288693821595256373964144181282),(760,4722659250934043246624),(763,8892389109301029232813),(765,539799892430658709600728449055),(767,10551803340134145040398),(768,105563586494497),(769,1080994218401956027),(770,12322906976431257542726),(771,1080994218401956012),(772,1135037413930541228),(773,623994324019996184319509495980),(776,9335151511563211866289),(803,120410617364555),(804,4612231017210392854588),(805,61811698261949137306118874455045791796),(806,7627107077052457967525339045756980),(807,13724936103172250435636),(809,16913440980),(810,8892384605701536342214),(811,16443408564),(812,8892384605702140330191),(814,132506722099376),(819,16913399937),(820,13429788193594314154028),(824,1085497266461483177),(825,8080516174183870578843),(830,4612095886679368613917),(838,38688024574643932124889113),(840,562985691509030944),(841,28992077886),(844,8892389117548708970705),(846,344403642764237293592771359383782917660686),(848,14351864145614343323654),(849,4381265421063145143988665687687182),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(853,1427402880242649671370872737457160331930648608),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(858,125907034710040),(859,3514655),(860,3547451),(861,38689611206323248063561770),(862,76473561182725831944265880),(863,118760209195161),(864,106115221553305),(867,106114684625049),(868,1058470169796780186),(870,3416349),(871,132505983885488),(872,11437499272096421175318),(873,3383583),(877,103366643605651),(878,13651725653608265285682),(879,14499591230488700059682),(880,132506990280849),(881,14794739135668052885538),(882,59485062437019639940388342522091995207),(883,38688983814330319892619278),(884,3408064),(885,10884029392041627942946),(888,492749638781132747009060418482659999973416),(890,106113677541400),(891,1139513522210095258),(892,277328793864097631546246447120),(895,846779546028187787),(896,309519768837001462063827255318),(897,16175046861),(898,132505110683753),(900,3547447),(901,138546787524713),(902,71948015114477512044828670906033496086),(903,3416379),(904,118760746262673),(905,4612208498113751253054),(906,14020088512500852293692),(907,27717009467),(908,932341341543014539),(909,3350845),(910,80273610948638),(912,1080992561818869790),(913,1020120928945452853645913292880),(914,3547457),(915,3187043),(916,2028448957264014187361744988487686),(917,14647165200672710262850),(918,14942313105852063088706),(919,80273610948710),(920,80273610948722),(921,15052993570294320398402),(924,1080944184179867760),(925,702641815480746012),(926,262473514573395310948597170186),(927,1058442131310518414),(928,80273610948728),(929,2454419176951112886146214660423705),(930,1139540462795235515),(931,3481935),(932,3514703),(933,11806208975238779502624),(935,1504317179809054734),(936,1288115265536458843),(937,869290946692645017),(939,109412398870107956041179215),(940,65893393987043850426925191),(942,3514715),(946,1053922586415644778),(947,4722848421910810181674),(948,130307833077937),(949,549957784193497929607120731413282958934050),(950,13577312602188029632529),(951,13490135185),(952,3449191),(953,1139543211574493391),(954,927847086018904097),(956,539789007449265794708884676622),(957,3416427),(958,93468018917438),(959,32342381650910976496230442),(961,708167595791297905581151739926),(962,8412526041763293757582),(963,139104060408009),(965,11806479192865622130736),(967,846779546028318867),(968,7969714102104837218440),(969,1139543212648112304),(970,27808651491856696322809878),(971,516155),(972,1292565532004139034),(973,986402131606364295),(974,3416435),(975,131955220815950),(976,1026919682631098536),(977,35063091961364546388115530),(979,2434178864865653283477311055216692),(981,139102918713405),(983,131957099864170),(984,36574286196933771584536624),(985,114363102478407),(986,131956026122330),(987,16107184158),(988,833262699832000646),(989,9298244509316631060680),(991,927840490828922958),(992,9298244509316631068872),(993,44131105699797611298676765),(994,1523886),(995,981870484633411611),(996,4722659250934311682080),(997,16107184230),(998,27918336062),(999,28186771518),(1000,28455206974),(1001,28723642430),(1002,132506923630797),(1006,1085473625619144864),(1007,708167595791297905581151739918),(1012,8855274910681839951899),(1041,9335079442970366541992),(1048,864776898415435807),(1058,96718788228419618752167965),(1059,132503232192542),(1074,2170443156859309796560849583915022),(1075,9335151511563212128460),(1077,720660061340942390),(1079,837768498281513018),(1081,11585257889863274291250),(1082,139103523545305),(1083,8855301932278463569979),(1085,96719673955865232272654368),(1087,8707921672962785812686),(1089,1573038),(1091,38689574245281106435366974),(1093,1085470876840091821),(1095,34714767393885933500583382057903757640672481845282),(1097,1135006073687965820),(1099,102266258841655),(1100,76473413397078220452782240),(1102,7708172398800220013494626989596701),(1103,32040223802816536584192010),(1104,2434178864865468816020628893401122),(1105,65288967957211685621801110),(1106,12765561280206010277917),(1107,35737752051741),(1108,8633941003393546067999),(1110,10201079865),(1111,86445317270781412755595318),(1157,981897980947316763),(1173,6899875013319594303622),(1183,1085463728806281351),(1184,13959954585),(1199,9298240006267967611082),(1200,32040223802813787805122570),(1201,7600743175885674512398),(1202,196819561537571),(1203,125359158403281),(1204,639039),(1205,1026941126060867744),(1206,2629919),(1207,7121285482350571135129),(1208,4611978786491248934941),(1209,2596309380213084943206958785314830),(1210,6490834115640004345507510917464096),(1211,3449209),(1212,1053947873706115122),(1213,13872496542763753201752),(1214,27717009470),(1215,4722911482202137542712),(1216,76472601740338977031028882),(1217,594245071879327059109264850984),(1218,3481959),(1219,4722780864068645797914),(1220,4722911475605067776056),(1221,4464634545523806371902),(1222,1053962164874338334),(1223,1139543212648104124),(1224,1026941122302419098),(1225,4722645723640808783886),(1226,4612194984016132833342),(1227,1058448728514674830),(1228,4612231017210124419128),(1229,4722645736836559159318),(1230,10551803340134145040406),(1231,564566551492587882795502895257),(1232,129204092354590),(1233,1572927),(1234,114852565094406983399596124),(1235,11437526296992653131814),(1236,576493191252230170),(1237,9335137994165783757000),(1238,14020088512500382261301),(1239,623994626140594960057253593254),(1240,10737934390),(1241,76171182131347187582713998),(1242,4722645723640808816662),(1243,995401079087382592),(1244,1139543212648366288),(1245,1139543212648317130),(1246,58035412769258448464633883),(1247,132505648357536),(1248,1139513522008596634),(1249,3039519),(1250,851266649557827614),(1251,132505648308384),(1252,3449143),(1253,129207918878937),(1254,1523775),(1255,27808651491857247890653213),(1256,6490952961510737668298525853024288),(1257,1134987379708313724),(1258,864771402066083904),(1259,1026942225773895887),(1260,1139536064547512480),(1261,1139536063943147673),(1262,139103523545288),(1263,1085496717980852429),(1264,1058448728716075162),(1265,10588710352276196474902),(1266,16980418780),(1267,2547999),(1268,139104060408020),(1269,113813212414094),(1270,2398324455051618361358),(1271,869290946961080477),(1272,1139516820342284448),(1273,1139536064883155144),(1274,3416445),(1275,132505044082827),(1276,14315123807345938333762),(1277,16980418748),(1278,1425471),(1279,1139516821147631770),(1280,1058448728581857446),(1281,1062978718233223343),(1282,1085473625686343855),(1283,18136064262251954405949466),(1284,18136064257745605194104854),(1285,108205944950231299500064832),(1286,3416411),(1287,16912490526),(1288,1974335),(1289,4722888963654916128830),(1290,792320314938127972792055103505),(1291,114363102470286),(1292,10551785325185745502233),(1293,4722875446807511941168),(1294,66801121396443998319747208),(1295,11693206324639258850398830625206598190873434079250),(1296,100953939941839588544659470),(1297,981847947866824794),(1298,4722929496601989447742),(1299,576493741612089370),(1300,1135009371148263485),(1301,837755299443515453),(1302,837755300248821821),(1303,10551803352778528759833),(1304,544971292731113504),(1305,233104854622267),(1306,63145347830456800377835441619514777626),(1307,1053905541636317214),(1308,128649773473822),(1309,842269899086766219),(1310,4612194984014522073136),(1311,1139544861982597307),(1312,8892141388229699272872),(1313,102265051201563),(1314,18136064199188363872485390),(1315,132505715417264),(1316,3481969),(1317,34088149114895),(1318,3383659),(1319,14765654217),(1320,12416557208),(1321,118760544583763),(1322,3449203),(1323,8634058125027579117706),(1324,38688541092472550863323153),(1325,8634062630277010899082),(1326,96768768655403),(1327,106115221422129),(1328,4722884429816101527578),(1329,9298010295746184970396),(1330,76473413374560222181712043),(1331,1135037413930401964),(1332,132506990641360),(1333,102816753819802),(1334,4464621029226359275576),(1335,316950433453554850310979813432),(1336,132506453704913),(1337,105565598990393),(1338,8634062628076712550547),(1339,8892375592454631850127),(1340,138546317778974),(1341,70729023428980979902242951),(1342,1053947873034969143),(1343,1630414672786972770),(1344,13651153631026661179442),(1345,8633913992245169733770),(1346,105563317280823),(1347,1053947870619107366),(1348,76171218835662161023672476),(1349,65892213129641477445771278),(1350,1085492868750647503),(1351,106115020226720),(1352,113262583201849),(1353,227),(1354,129207784136843),(1355,14020592919508079771708),(1356,1058466322848465038),(1357,1058449279075877039),(1358,792320315233275877971072516128),(1359,1693415588204314678),(1360,1139543212648317098),(1361,85768014356507),(1362,1058448728581857422),(1363,10551803339584254976022),(1364,1139544862318485724),(1365,105561236906014),(1366,13651108582383788974135),(1367,120410080764051),(1368,16443449524),(1369,8412584594056007590023),(1370,8412661165696778182803),(1371,139100838666357),(1372,990912328639144083),(1373,3481963),(1374,139104060407989),(1375,103915594293390),(1376,96218677321870),(1377,1103507267595632840),(1378,7084234306634415071249),(1379,11585073225236054728730),(1380,2454431560583041301546289728946210),(1381,8053940323),(1382,139102986403949),(1383,8356949506672030896337829201444889),(1384,132506923172013),(1385,9298086821201158496334),(1386,856725237389638869256136818714),(1387,132505916866767),(1388,1139544860908855483),(1389,4722776342873476685846),(1390,7084198304778652606528),(1391,14020088508102268911676),(1392,68916815340722098231640220),(1393,1053947873639292992),(1394,14497194144),(1395,101166680899713),(1396,13577366650333239574576),(1397,125359158419656),(1398,125359158419673),(1399,15302598860),(1400,7084252354570109820987),(1401,70730241049186287272222858),(1402,1139539913643597977),(1403,129207314825421),(1404,114363102478537),(1405,132504104607806),(1406,708157923277643610149401911318),(1407,792727004046803006),(1408,9335106464020186742922),(1409,864721918002200606),(1410,14765596832),(1411,9335137998015148269772),(1412,1058466322915647686),(1413,139104597270716),(1414,120410617782426),(1415,96768768688296),(1416,120960037953681),(1417,62266173752288552179286150),(1418,932341891634372743),(1419,128104917229738),(1420,114852675792881974466011165),(1421,96718677547956825762299933),(1422,16443408563),(1423,1080982672120594589),(1424,13356005721448725102666),(1425,10551947470165694996502),(1426,869298094524833945),(1427,132506990272685),(1428,104576031414278396255133725),(1429,9298244509318241820880),(1430,134702725243050),(1431,86441110967250403264217105),(1432,85772108693537),(1433,70729023428980979902251175),(1434,900821639964467334),(1435,103366643843242),(1436,1058470169796796589),(1437,1085489020191244448),(1438,10588710352276196573206),(1439,96768767647759),(1440,1085492868481941664),(1441,174),(1442,32644945174223510810738702),(1443,1134992875655274557),(1444,14496276561),(1445,1139536063943418009),(1446,319412711566921236721759862801),(1447,648581026087968817),(1448,132505983983792),(1449,9298023770806375309376),(1450,1062978719844114637),(1451,2535600816102142132265419658395682),(1452,1058466322915647623),(1453,279806791001833873330267201553),(1454,1085496717511090311),(1455,106115490054297),(1456,7121235940555042791538),(1457,15906570445),(1458,911194901644447085988177117259),(1459,123615100291544634567647238),(1460,13208413754460270772294),(1461,1058448728514478214),(1462,12765561280205473407007),(1463,1139539913643557064),(1464,995409330391228558),(1465,6973445756352802979872),(1466,116562259484750),(1467,132505111232621),(1468,626470506330030860124707995828),(1469,9335137998015148032176),(1470,38688541092472550863355921),(1471,16174686377),(1472,869297544366366874),(1473,86441110967250403264249873),(1474,2332724719933924086383570313297926),(1475,76171182131347190535807180),(1476,120960977158219),(1477,1504317188130594886),(1478,139104395845792),(1479,8634058125577939419334),(1480,9298244509318241714380),(1481,1053908291220725859),(1482,34346715893769085416363877286143451656974466687010),(1483,132506453770400),(1484,96718677800160054565314592),(1485,20871905342),(1486,104576695564619044209549341),(1487,120410483171473),(1488,13758603409),(1489,940931148534558564588705980448),(1490,16175112399),(1491,145657470096019569166547312004427082432546),(1492,1139540462862344379),(1493,106114683740217),(1494,103366643884202),(1495,4612208498113751007292),(1496,16980517069),(1497,93468018327591),(1498,106114684551229),(1499,139101979762861),(1501,15827788350986566361114),(1502,940873120095320660024565923891),(1503,122407096840658888262115334),(1504,130306826453197),(1505,1135006073687965813),(1506,8412710711890353062045),(1507,1139544860908806301),(1508,6936818038312860172408),(1509,53199119357155448965939336),(1510,1139543212648267957),(1511,103366643630131),(1512,1062978719843836079),(1513,792729753094414482),(1514,76473450479738995181469900),(1515,132504641339545),(1516,106115489988765),(1517,132503030603838),(1518,103366642786331),(1519,139104060408025),(1520,113652604392412726822567977),(1521,114852675792886373922201692),(1522,132506990485703),(1523,132506990485680),(1524,1085495067505336465),(1525,130305953980587),(1526,869297544165040273),(1527,1085496717980950733),(1528,8412584596254762442891),(1529,132504104665233),(1530,1630361895557636173),(1531,932341339932188702),(1532,125359158263965),(1533,102816082509963),(1534,1139516821147566234),(1535,12685041810),(1536,102815746965650),(1537,1139543212648243401),(1538,76169411027718040785748122),(1539,1058449279075721355),(1540,4722888963653842223154),(1541,1085492869287542944),(1542,869297544769167533),(1543,124806650757288),(1544,10551947467966604615705),(1545,1058466323519676623),(1546,1026939476256555165),(1547,96718788228419618550841369),(1548,1103511116020621519),(1549,102816485294234),(1550,6368939089060312379133258705018920),(1551,64383048328715367900954771),(1552,123616834470152191827386402),(1553,13208413748962376736809),(1554,930969599633468175430514532391),(1555,1139516821147631786),(1556,1026942225639629000),(1557,139102717714577),(1558,106115422871725),(1559,132505044336841),(1560,8634058125577939419337),(1561,113812742193227),(1562,13208332681419164295238),(1563,1139543212178473120),(1564,76473450488742895968469198),(1565,13355924648406880313355),(1566,810742502202146832),(1567,125358285881504),(1568,98967590600758),(1569,10268172342),(1570,38688541092472000973324305),(1571,1139540462862295197),(1572,5903651726655389679645),(1573,1085463728873414798),(1574,1058449279075868826),(1575,96218677100678),(1576,120960977551507),(1577,14765260889),(1578,8633913992795529773222),(1579,71032730812578761746538634),(1580,120960171901073),(1581,132506453254297),(1582,106114214731921),(1583,106115020071065),(1584,76472675500278829288685715),(1585,869298643206905910),(1586,927820695726858321),(1587,103366643761299),(1588,94906432633762691772989470),(1589,544755278406032920444406988938),(1590,98967590600806),(1591,869296444452053046),(1592,86441553689108172293513230),(1593,16443400372),(1594,96218677100583),(1595,9335079442422691332250),(1596,13651113095330338922551),(1597,16443138194),(1598,9335137998015148302542),(1599,9335137998014477091017),(1600,623992811276126011666770133146),(1601,72846451628422881728651424),(1602,869287647553724478),(1603,792352656434204515457418330144),(1604,114363102257291),(1605,1135039063399309484),(1606,96722736381093846073147424),(1607,8412701699742960402574),(1608,1058466323049865370),(1609,129204025663563),(1610,62870636662092568835793031),(1611,98967590600818),(1612,8855419042361449373723),(1613,1085473625619234989),(1614,139102919499930),(1615,14161445043),(1616,139103522988177),(1617,60148782410283459019259942),(1618,96718788228420168440864793),(1619,13577348635934797389872),(1620,1139535512979595432),(1621,94018513068170),(1622,13651113095330943262770),(1623,129207784546474),(1624,9335137998015013806255),(1625,22482518078),(1626,111225898279992691517685777),(1627,927843788289327131),(1628,1080966175620202523),(1629,132506990543048),(1630,13577366650333306880080),(1631,4722645723640808816654),(1632,19949416044135956002979846),(1633,797233348962942992),(1634,511836190030376160359003292279129674022967),(1635,8412584591307564245127),(1636,1080962878159519873),(1637,1425486),(1638,8412526042313250930856),(1639,981870491076845706),(1640,98967590600734),(1641,9039990092836063838415),(1642,15704342591),(1643,846779546095444141),(1644,139104395583661),(1645,842269349062525062),(1646,846779546095444138),(1647,16443482292),(1648,62266173752290751940788358),(1649,864790096045736000),(1650,1058448728715903038),(1651,96768768532615),(1652,9298244509318241452204),(1653,986407078938722451),(1654,869298093920878737),(1655,102816753819818),(1656,101716571013289),(1657,869297544030847121),(1658,139100771688618),(1659,102265051635847),(1660,1139539913509036205),(1661,842269349196808334),(1662,1085495068847669424),(1663,1139543212648366256),(1664,12416508038),(1665,923341288442667156),(1666,792729753027199111),(1667,130307833176253),(1668,9298140916629864972444),(1669,63229100056630),(1670,9335151511563211866284),(1671,4722884429266077171738),(1672,1058470171944280203),(1673,564558995484809328130700501135),(1674,846779546430816403),(1675,1058470170803527855),(1676,684626312023171088),(1677,235303877877822),(1678,1085496717980590253),(1679,76471679376107095511482511),(1680,1135026966354985116),(1681,917567),(1682,1053944579802652841),(1683,199027308986435),(1684,16912490610),(1685,76473413581726355199271084),(1686,1080981022718935184),(1687,1139543212648169641),(1688,1139516821147680944),(1689,139104060244156),(1690,38689574240771459292577806),(1691,96768768688143),(1692,516151),(1693,1085492869287575764),(1694,1139544862318485692),(1695,139102180843673),(1696,12765628834750780792858),(1697,990912328639144093),(1698,1914089222441812010),(1699,1080981022584717456),(1700,1139516820946280621),(1701,76473561182725833286451372),(1702,941344690761965702),(1703,869298643206905886),(1704,96218407903247),(1705,1085473625149415454),(1706,128104850071694),(1707,8634058125027780444298),(1708,932341891634380939),(1709,6936818041062713122950),(1710,1103511113872875695),(1711,8670951602178338660497),(1712,1026941675883847840),(1713,8892357563211104788655),(1714,309520072064607570597802934301),(1715,9335115454173991379099),(1716,13208386729564038815782),(1717,8670996655768945770638),(1718,153825742750172195952898288667683769876514),(1719,869298093988094104),(1720,8744810635517526139046),(1721,1058466873409659027),(1722,96768767614991),(1723,981899631557959818),(1724,16175112368),(1725,911196409776455571236798726174),(1726,7121168354119737008158),(1727,125354862911633),(1728,1765440743427858438),(1729,911200040096166672032875282462),(1730,14630469695),(1731,9298240006267967209642),(1732,7651336297),(1733,128650444619881),(1734,8412584591307564245134),(1735,98967590600824),(1736,65893541569970098078474267),(1737,13355924648408021327914),(1738,117111814414470),(1739,977394931881746574),(1740,134704805863570),(1741,132506990280872),(1742,933951),(1743,8671019173767150166217),(1744,118761148645521),(1745,1026939473034977425),(1746,9334921798841533825192),(1747,1139531115201519725),(1748,4722888962552988368926),(1749,120960776151197),(1750,708177871660764664016010477582),(1751,38687913889663245856514062),(1752,117570471175457090184601610),(1753,792729752825872427),(1754,1026940026079535257),(1755,1085473625216540847),(1756,1026941675011047577),(1757,43223820696961477278687261),(1758,869295894897623185),(1759,76473450448211049077776560),(1760,106115221545105),(1761,1139536064748454041),(1762,1026941675816779983),(1763,921139219441970303187357696050),(1764,8412706208291061235857),(1765,959370085461631116),(1766,125359090770065),(1767,106115490029721),(1768,1139531664621772981),(1769,139104596238397),(1770,13872496542763753201720),(1771,76472048338016765945921697),(1772,4125806661722910743014263376384913609589063714),(1773,1135006073687965825),(1774,1139543212648169648),(1775,132505916383377),(1776,120960172171409),(1777,113258355728462),(1778,8892357580804968546473),(1779,9335137994166253543628),(1780,85766269509660),(1781,986391133134307442),(1782,1085464278830768296),(1783,14955417426364607916704153666395979791),(1784,96218610016391),(1785,932341341542989959),(1786,2064447),(1787,1139536064816046240),(1788,842269349196734606),(1789,79169199742992),(1790,8855419025868774957083),(1791,113809051148350),(1792,131951060066320),(1793,119857237680263),(1794,1103507265045233832),(1795,837719562094108699),(1796,138553095888986),(1797,138548129832976),(1798,8154420235271450837128),(1799,16616688715104353277841031299877453839),(1800,9298240005716868702286),(1801,6641602578039987363855),(1802,869290946961080462),(1803,810742502202245148),(1804,1080962878159519856),(1805,9298244509318241558704),(1806,950362888019001491),(1807,138550948405306),(1808,131951865372700),(1810,139104395731117),(1811,131953878638650),(1812,113647882318670430227349560),(1813,16174817457),(1814,6862891436128740794384),(1815,8670956114573656211590),(1816,86441553689107622403383310),(1817,1080949682677350433),(1818,38688024583653881769361433),(1819,8043618171433854951451),(1820,16376365119),(1821,981868287690530839),(1822,8670987639219748421766),(1823,36572404399325530860814351),(1824,1134992876326101017),(1825,70730757467960454830981289),(1826,869298644482064504),(1827,869298644482064498),(1828,837753097937174585),(1829,1026935077941280921),(1830,1026941122302386321),(1831,1085492869287116953),(1832,70729281728434558066827424),(1833,111225787635561995961163824),(1834,869290946961055897),(1835,38690090862199910749888537),(1836,534845713757813220527819587718),(1837,981834200615673881),(1838,86447051408898360045600847),(1839,2329668603827925542803029412029136331589442111276283396130),(1840,11584825526706189361181),(1841,11585118260681968443421),(1842,113259563843727),(1843,8633913992243559088167),(1844,119857236893723),(1845,68915671633582329186009230),(1846,421969077819696185683108725012469460844550),(1847,1139531116342124698),(1848,1139532216457429020),(1849,12885368862),(1850,9335137994165448188104),(1851,132506923163821),(1852,1085495067505189033),(1853,8892357580805170086086),(1854,131954281152569),(1855,104580717400684026562592794),(1856,109412029908202684592807978),(1857,7342742365850772844723108072390698),(1858,70729023424472431063023751),(1859,9335151500013440573595),(1860,13872528067961144410142),(1861,5755960661781489606698),(1862,1080943079768596510),(1863,124524082079556639459106841),(1864,7748434236364347834515),(1865,1139536064748724377),(1866,810745251450986526),(1867,1139514622124163105),(1868,1026941124114383005),(1869,139098489757726),(1870,1026937276964536465),(1874,8855202846491604951089),(1875,1139543212178481360),(1879,128106930692230),(1880,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2430798 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c42e811d14d9 0x31442484bd0636 0xac0d782010046 0x1f3c4e482830132) (w 0x31653688608047 0x1c7404c802310c1 0x1bfc67680b5032e 0x82c3fe802b035e)) (q (w 0x31442c402390b2 0x2124189899b023a 0x21743fe802b0576 0xa9442680b50552) (w 0x158c55e40c58046 0x65e2ee872110c6 0x1dec2e68a3910b1 0x1ace42d802b0f9a))) (q (q (w 0x3141a98237032e 0xaa41528e95016a 0xc0a011c20b0046 0x212410083131736) (w 0x2d442682bb014e 0xa940b083530e3a 0x268454d8c4d180e 0x1ff419a802b0046)) (q (w 0x33b430040238416 0x8e0d7820b0046 0xf2c1c0838319a1 0x217a062c2a50ea6) (w 0x15140cbc8610c92 0x218c015816910a6 0x31240cb41e383c6 0xd6c431802b03c6)))) (q (q (q (w 0x2b7a0cbccd1071e 0x65c40f41398272 0x1dbc6144197835e 0x78e0938da11b9a) (w 0x17743708a030e41 0x11143e689f50cf6 0x37343b7853f15d6 0xd6c51d88570056)) (q (w 0x2d442b81e310c6 0x17c061420b818a 0x65c1c5820a8ec3 0x1d820cbc1af0046) (w 0x12bc093809b1bf2 0x1fc03a8446824f 0x10cc38e405f80be 0xf404b844b15d6))) (q (q (w 0x215c64a80c70186 0x146c2bd40759536 0x12e424b845f15d6 0x49c42b805f00ea) (w 0x335c303405f9536 0x12cc25c8a9b1a66 0x12e44b54075897a 0x151409c407f90ae)) (q (w 0x218c1bb807f10a6 0x12f428d885d00ea 0x2d442b802b092e 0x2a6c42d80c5109a) (w 0x30e015813880eb 0x217437085dd0785 0xac1bb85450186 0x31e54d885310b6))))) (q (q (q (q (w 0x215c0638ca110c5 0x31e062884d016a 0x31c1bd8a3b0e39 0x65c02f8075192a) (w 0x17e0d78023103e 0x1d601181f50201 0x31e3b78aeb0af9 0x31a061c5450185)) (q (w 0x146c03f40c790ae 0x30c42980c7092e 0x217405a885710b6 0x314426886306ee) (w 0x1fc4d0845c80ff 0xa6c1548e9b066a 0x6bc011881f00be 0x2a4c17f405f80ea))) (q (q (w 0xcd44d08a9b0552 0x414739830480ff 0x1f3c01c89c90276 0xb3c17188490e3a) (w 0x2d401581af0576 0x8dc35940c381f2 0x2d439080c306a6 0x1fc43181af018a)) (q (w 0x17c03a838d0dfe 0x12f464a40c38046 0x106a063c2a91256 0x66403e82cf01d2) (w 0x31c0ca835514d6 0x6bc07c80c30552 0xe3437f802310ae 0x9c203ec07500be)))) (q (q (q (w 0x9cc3c7888b015a 0x3a54668824100f6 0x1fc0d786ff00fa 0x1f602f8075071a) (w 0x18ec2848e7312fd 0x2d401582f7028a 0x7e4695807f90c2 0x4ec082899a815b)) (q (w 0xaec17188491ce6 0x3e405a802b015a 0xb405340ad871a 0x319c677871d0276) (w 0x2e405683351342 0x1bfc06288570552 0x1fa053c0f9071a 0xbbc37b892b0072))) (q (q (w 0x343406280f905d2 0x71203fca9b03f2 0x215c2b28b511956 0x12d464a40ad81f2) (w 0x2f1c63086510e3a 0x29c03f8cdd015a 0xe3437f885701f2 0x26401c8bca80ff)) (q (w 0x3a54668878f0e3a 0xe3403e86ff00fe 0x6bc011807500be 0x125c25e8b1e8047) (w 0x30ac5828ac280bf 0x12bc02f40758ac6 0x17e5d08c3f15de 0x28d203ece8d0f91)))))) (q (q (q (q (q (w 0x1f3474587bd141a 0xd1a03fcaa312fa 0x177453740a7858a 0x2bec31486270b5a) (w 0x218c29f802b0aea 0x277453c8a0f10c2 0x1922056c85f10ae 0x218401583cb06b6)) (q (w 0x14fc01580ad15f6 0x27743fe831b10c6 0x215c424885f10c2 0x21343008d64815b) (w 0x217205cc81f0056 0xc6c05c80ad1b52 0x2fe429f802b0ffa 0x29e4507886110c6))) (q (q (w 0x212442f885713ba 0x21341858b5e815b 0x1eb41ad83770cca 0xac2d7897d0c92) (w 0x354c1e540b990be 0x3342061c1d51b9e 0x30c1c08d530d8e 0x1922061c1d50fba)) (q (w 0x2174061884d06ee 0x29c42580ad0172 0x214c29f802b1092 0x2fe440f886315d6) (w 0x29e4507886110b2 0xae42f885713ba 0x1cea056cbd10b15 0x298449b40b98f86)))) (q (q (q (w 0x310434d835b11aa 0x23ac49d8ced1b4a 0x246c499814f036a 0x7dc0fd8857106a) (w 0x30e2a8856303fa 0x30c2af855b1d39 0x3161ca8dce8187 0x334461e81b31c2d)) (q (w 0x7044f88753018a 0x30e2b180c31662 0xcbc289804113b9 0x156c2b181f503ee) (w 0x30c5a140418abe 0x31e5b186068187 0x209c3f08b5b1181 0x2a744a740e99186))) (q (q (w 0x253a080c8ef1182 0x16c444689071ada 0x18642c885af0b66 0x195c34141278c36) (w 0x65e21484788273 0x4f20ccc5df1979 0xeea0e2c14305da 0x194222420b836a)) (q (w 0x9c670987be80cb 0x2772139c8eb13b9 0x38da17fc563106a 0xfc02d43478f8e) (w 0x321c403403f855e 0x2eac563405b816a 0x272436a870f0da2 0x1a6c4ac42af8dae))))) (q (q (q (q (w 0x22cc0dd87e086f7 0x239c0dd87ea871b 0x10ce70388b88787 0x268c05a807d1099) (w 0x111e047886480fb 0x112e41f898b106d 0x10a43e88abb0b95 0x117605a88e711de)) (q (w 0x332a22fc2b11bc9 0x7545eb44b588e2 0x16463ea8aee8acb 0x209a2d9c6e50b49) (w 0x172a359c7fb0636 0x169a227c44f08b2 0x235a372c21f042a 0x230237fc8d90b0a))) (q (q (w 0x11b41f347219a16 0x1dbc575446d9826 0x17cc5aa8bd48ec3 0x1541f687288f7f) (w 0xffc26284c31b26 0x16146a0847d089e 0x1d1c2148197110e 0x1f4c3ae87d11576)) (q (w 0x1ca65b2847880ab 0x23c43f981bb10b9 0xe361c688488f87 0x23ac3f28c5b1589) (w 0x1f5c3f68c5a8f8f 0x1f1e3e381b90376 0x4f23eac5df1291 0xddc41b44e389c6)))) (q (q (q (w 0x10644df488b9292 0x214a20cc5c30b8a 0x29e474443c38786 0x256c729894c8b87) (w 0x21824d0c94512b2 0x37fa501c81b0372 0xba51cc47112d2 0x2a3432a402f804e)) (q (w 0x138e27484e294df 0x13a606f80db1921 0x686001809d0341 0x23ac42b81b51069) (w 0x2a8e04d84b4953b 0x1cee4ea81b50e75 0x162a4b5c76f12d5 0x198472f4abd8342))) (q (q (w 0x209a330c31f064a 0x20cc414836b0412 0xb643b542099042 0x19941bc85bb16ae) (w 0xdae2f5863d0d36 0xb6c104833506f9 0x1cb438d836b0cc2 0x29542f585e90e66)) (q (w 0x1924091878d0f7a 0x2084419897d0f9e 0x18f4389869b105a 0x20fc31e844a8413) (w 0x20ac0ea83c486d7 0x186c18582870762 0x16e420287fb0cca 0xdf61ad869b0a1a))))))) (q (q (q (q (q (q (w 0xc2c14383c51055 0x16bc1bc861b0eda 0x20bc35487270b0e 0x12440b987d917c2) (w 0x20d42bf8d0912d6 0x101634d88211066 0x20ac5148bd11049 0xb642c1840503aa)) (q (w 0x13543fd8c091426 0xdf410484d30a16 0x1eb41ad85dd0bd6 0x25f432481230f1a) (w 0x1c4c41c836b0a12 0x20fc31e866b0d36 0xa5451888268413 0x74c0ea87d91056))) (q (q (w 0x14fc0c2436b835e 0x82641f820906d6 0x8243598379106d 0x18f434d897d0f5a) (w 0x2ce46c34209907e 0x36d42bd436b8492 0x1a5441f437d8afa 0xe1c70e8980880b)) (q (w 0x218c4ca885c8897 0x1fc414a88ee8b0f 0x1c4e0858b228cc3 0x1c6e1c983970019) (w 0x26c2382c4910e09 0x2a92393c049112e 0x2a4c4d9476b810e 0x1db61248aa5054e)))) (q (q (q (w 0x3332204c4090795 0xf3454787dd0462 0x37b458b47dd9af2 0x192e3d4864a904b) (w 0x17341d18c210c5e 0x28cc55d85df06ce 0xd8c5d786930d72 0x308432548978f2e)) (q (w 0x674182464b8f2e 0xc3415e856d144e 0x1e5c34987090e4a 0x5742a542bd86c6) (w 0x1d8c1628ac71cc6 0x1a4c35c8c210c96 0x32c22b83630f2e 0x1e9c30a454b857a))) (q (q (w 0x17341d188970c5e 0x28cc55d8a4906ce 0x2ebc26f86930d72 0x32c22b879706c6) (w 0x101c5d343678bbe 0x1854188845706ce 0x28cc524878b147a 0x2ebc26f86930e4a)) (q (w 0x177c065879706c6 0x1ccc2d8894686cf 0x2ebc26f8939120e 0x177c065879706c6) (w 0x16142de43a391be 0x2aec1d183d717ea 0x192c61080cb1466 0x237c30684410bbe))))) (q (q (q (q (w 0x24e4148888d0516 0x26542a588608747 0x241c44683670746 0x137c30684411272) (w 0x32c3cb8363175e 0x32e46f894f0bbe 0x110406582bd10c1 0x552065c8df0c1a)) (q (w 0x1e5c0d581a70116 0x17e0e6805e857b 0x4965cb8125187d 0x352a1b3c39b17b1) (w 0x125c03a8dcb00f6 0x1ee2b1857d1742 0x73c0e68b4f11e5 0x56660b81588747))) (q (q (w 0xf5e6fa83871345 0x42c50c831b1679 0x2f5c5758e4e880f 0x152e59d857c8883) (w 0x55c4da80d10a55 0x22620abc7d30eba 0x92468b8b371bae 0x22241d88b948b7b)) (q (w 0x11642f7462f926a 0x185430d832508b3 0xd7c1ae862f0776 0x17be6ce89351112) (w 0x237454d828d17a1 0x171c45585af0bde 0x1eb44ac828d86b6 0x23cc4be871f0f1a)))) (q (q (q (w 0x19ac00f8d9d016a 0x17be549894512a6 0x42c4da83390609 0x22aa317c6930e12) (w 0xee4479464b97f6 0x1cc40f3806e8ec7 0xb4013899680df 0x79c06d89e08f17)) (q (w 0x1e2e455878b0e62 0x2a4c54a464b8c96 0x452325c78b0c96 0x26d405a8c2d133e) (w 0x41400f8d9d126e 0x217c6f581470012 0x184142822102ca 0x1e2e4558171048e))) (q (q (w 0x24543d3cb2f10bd 0x367451d8d590fea 0x231244bc8ab048e 0x4146ce82bb0612) (w 0x1f24479496b8402 0x25ac1a8835b1c8e 0x264c04382850442 0x1c2444b828710be)) (q (w 0x36743e986930d6e 0x8864558247020a 0x88405a8bfd1a51 0x7c45582470f16) (w 0x2062037c06f0443 0x264c42f478b9822 0x34a24b5c087112f 0xa5a4c0c0b513fe)))))) (q (q (q (q (q (w 0x177c2f387c90422 0xe244ad88f3192e 0x1bec41e83911702 0x69c0498bbf029e) (w 0x2414444899314b2 0x36743e986b706b6 0x29d449186bb10be 0x41400f8d9d122a)) (q (w 0x90411b864b129a 0x26044558d5b00de 0x8840f3873101b6 0x177c2908ade852f) (w 0x3554143865d12a6 0x256c4798c970f92 0x20f41c88b810712 0x1ef4455835b029e))) (q (q (w 0x26043e88abb12fa 0x2e444a945219b3a 0x256c2468adf081e 0x14fc2a889d715d6) (w 0x14844918539161a 0x217c4c981a7010e 0x1f4c4be86b70f7a 0x41400f8d9d126e)) (q (w 0x8dc06f864b129a 0x356c1ad806f0482 0x79c39880db1302 0x1be45582970442) (w 0x24140d58017034d 0x33cc23540179b3a 0x1fd466181d717da 0x256a06fc3af1156)))) (q (q (q (w 0x118c143895315d2 0x37cc6738491095a 0x1adc5978915005e 0x24dc4be87d30f1a) (w 0x253408288ab1b3a 0x7c325885f005a 0xc010802701be 0xdec4a9402180de)) (q (w 0x22ac67382a7005f 0x2562010c06f0042 0xa1c46280df9462 0x8447988ab19ce) (w 0x3a12010c01f00de 0x1be4558003005a 0x8dc2e78473112d 0x2bca110c01f1b3a))) (q (q (w 0x330a06dc73101b6 0x88414082870d22 0x22ac6328499012e 0x28cc55d8105003e) (w 0x256c2ef802111ba 0x36240cc4221922a 0x25345198a49052f 0x256c4a6822108d7)) (q (w 0x217a110c02111ba 0x36c239c92315b6 0x41400f806f0442 0x7fa037c02111ba) (w 0xa1c30a8ca70b76 0x2c8411b82390502 0x222424584210b9e 0x28cc55d8a49126a))))) (q (q (q (q (w 0x25f43de85df135a 0x36e455895b1b3a 0x11aa0ffcd9d12d5 0x1bc0ff80db0922) (w 0x2564082801f129a 0x1be01088dd12b6 0x11ca06dcd890c25 0xa04125873109d2)) (q (w 0x886455810519ce 0x36c30d859f16ad 0x24dc48288890922 0xc5c23940db92b2) (w 0x23cc6c682d501b6 0x7fc11082870d22 0x2924082801f126e 0x8446e895b1466))) (q (q (w 0x330a06dc8ab00de 0x1adc00f88ab0f4e 0x2062110cd9d0fa6 0x11ae183831b0222) (w 0xa0c12582010e62 0x23141108ce70502 0x256c082801f0d22 0x8446e86930e12)) (q (w 0x11aa110c8ab1b3a 0x1cc446281051b3a 0xa04141824b0402 0x1c24110828719ce) (w 0x25ac4558d9d0d26 0x367403780db122a 0x1be4ac8105003e 0xb0a06dc69111e5)))) (q (q (q (w 0x22ac110c281046e 0x20f442f814d06da 0x11ae46e895b1a52 0x23cc4628a2f0de9) (w 0x367434986910956 0x256c23581af050e 0x237441e885f1a52 0x6bc6ce885f1b76)) (q (w 0x11ae46e883d1a52 0x11ce14382a70ec5 0x96402580730861 0x28340c383430a52) (w 0x6a2039c6cd0e1e 0x1f2425582870ed6 0x36743e444318d26 0x14866df8aa889d3))) (q (q (w 0xf0405a84e911e5 0x13a61ad81af050e 0x36740438daf10bd 0x23740c4883d035e) (w 0x51c1ca80b50442 0x11ac45588dd06b6 0xb0a110c4e90312 0xa044ac82370d36)) (q (w 0xd6c0a3839d0782 0x22ac5498cf911ba 0x13a64a9818908d6 0x13a46aa83c119fd) (w 0x33e41108c97073a 0x62423588ab1526 0x9dc67b80b68443 0x2de54a85f31542)))))))) (q (q (q (q (q (q (q (w 0x334c546822d16e1 0x34f4298844509e2 0x24dc05b82210d0e 0x22ac2f985d5152a) (w 0x6246b340b79526 0xdf205bc5f3016e 0x73c235418983aa 0x8b6206857e8443)) (q (w 0x2c3a1cec4a7187d 0xe7c0f9826584ca 0x22ac23583cb151e 0x22ac6ce8472873f) (w 0x10360f98e428783 0x14e2239c20118a9 0x325c25d83cd016e 0x139c4f98bcd1c4a))) (q (q (w 0xf9c4558b7b0a42 0x186a05bc9370f26 0xe8c03d44e99b12 0x33d22cfc60d126e) (w 0x5c18245bb8482 0x217c46286ab0216 0x206441e836106de 0x1adc3fa8ca10b3e)) (q (w 0x1f3c3e982951392 0x24d444485ef0be2 0xebc3068d9d126e 0x39b200bc35b0d3e) (w 0x13c04582830402 0x22ac4828993010e 0x13e6ce87cf1392 0x1ae247806b14ad)))) (q (q (q (w 0xdc45d782dd04d9 0x15b446e43719842 0x7c4558d9d13a2 0x1624246459f862a) (w 0xe0415c45898506 0x18a22e7c26903ea 0x8cc53b46158b12 0x28045528d170052)) (q (w 0x8841d180da8467 0x2fe45a340db88d6 0x37a325c93713ba 0xe54699469f803e) (w 0x254c64b8a3d12b6 0x23cc153829f0532 0x367414387690d3e 0x1aae248894d1156))) (q (q (w 0x36744da814d009d 0x111c49146f5803e 0x139c256842b122a 0x2d8c17786570c0e) (w 0x34c45d485bb15b2 0x12444a6801f1156 0x14ec0b8816c888f 0x11e4491842118a2)) (q (w 0x7c455808f10ca 0x237455386d90e8e 0x5c641e885f1032 0x5c448a84ad005d) (w 0x42c37a8d29088e 0x20f442f88190fea 0x7540eb85750aee 0x1aac248894d039e))))) (q (q (q (q (w 0x2564536895282e3 0x325c2bd84bb0a12 0x24dc4f889dd070e 0x2a3c1e589451b3a) (w 0x111e45583cd0616 0x26241ec85ad1c35 0xf2c6ce850912b2 0x1bee69483cd0616)) (q (w 0x254c31287dd073d 0x14fc5fc8d0715be 0x25f43de86fb0af6 0xd6c223895b1a52) (w 0x367449b81710796 0x5c6355894d1156 0x179c18a83111141 0x19e433d826d09a6))) (q (q (w 0x14fc32583e71746 0x24d4444857b15ca 0x23cc4a6801f126e 0x2d44be87bd0e3e) (w 0x124414b44479b3a 0xa5c5cb8952852f 0x253449b844712ce 0x5c405a897d0f1a)) (q (w 0x24dc5cb42979b3a 0x362415a8988888f 0x2d46ce851b12b2 0xa5434f451b8a12) (w 0x146c24b86ab8fea 0x27742bd844712a6 0x23cc49b829712b6 0x1aac4a9429782e2)))) (q (q (q (w 0x2f72223c17111e6 0x32944cd88dd06b6 0x42c50c8313145e 0x74c42f883d1032) (w 0x12ac4be871f039a 0x217a28dcd9d0d26 0x7c6ce891514b2 0x1aac085885e8d57)) (q (w 0x2e2449146ab9032 0x2e0c6388479028e 0x316c41e885f011e 0x111c25689150d56) (w 0xa5c2ba851b0fea 0x1a4c3e984ab0e92 0x12440b880b511e6 0x5c600f8d9d126e))) (q (q (w 0x256c33d83c116ed 0x24dc29f89dd0c96 0xa5e1d780b5003e 0x217c08585171031) (w 0x15e20ffc01f03fe 0x1c7c3de82970a2e 0x36741d780b512fa 0x2b3c4ac43c182e2)) (q (w 0x15e428483c11032 0x25f438f87bd052e 0x7c6ce83af016a 0x2b64206429782e2) (w 0x34a44d585c509da 0x20643fa810b0dea 0x7540eb883d10be 0x24dc5a8857d039e)))))) (q (q (q (q (q (w 0xa5c47982a70c52 0x18221e0c1711156 0x99c1e0857913ba 0xa9c3148627162e) (w 0x22ac49b829711e6 0x1e2c42f426782e2 0x1ef408d88f303aa 0x248c68d897d0d6e)) (q (w 0x2bac41e895b1a52 0x15e460a853f13ba 0x25346ce89370afe 0xa5e133895302e2) (w 0x15bc63281ff0915 0x46c1ad88f319da 0x25f43c687bd15be 0x30a44ad8d29107a))) (q (q (w 0x14fc4ee857317f2 0x25344558d9d126e 0xa5c133895302e2 0x1e3414389a08237) (w 0x3674694897d0dea 0x248a0ffc26712a6 0x5340a788dd040a 0x7c6ce89b5028e)) (q (w 0x20f408581ff06f6 0x73c42f88190fea 0x99c4a981d503ae 0x7fe0b8811b0afa) (w 0x28640d583130025 0x74c42f88190216 0xa541d187f5107a 0x1a7c38f86c50956)))) (q (q (q (w 0x2d4479897d0d26 0x142408d857d03fe 0x24d44828889052e 0x254c0b8801f1b3a) (w 0x17c41e401384ce 0x9b400b895b1636 0x24dc3b788190626 0x25f438f8013003e)) (q (w 0xa5406f40179b3a 0x5e00f80170fea 0x21c48a8c891aad 0x15444918e311652) (w 0x34ec3fa885f0a7e 0x25346ce85130ede 0xf7453888ab07b6 0xd3c26840df926e))) (q (q (w 0x34ec28385510a5e 0x18a45238021081e 0x9b4143835b145a 0x37c40c83130be2) (w 0x1a4c255801f107a 0x29c46ce87d30eba 0x4c1ee801712a6 0x158c5274021926e)) (q (w 0x5c4a98a710042 0x8649b801307ba 0xa1c06fc82509b5 0x2e442e089591462) (w 0x5c4a98a710042 0xf6c00f88ab126e 0x37a00bc01307ba 0x29c41538b911bca))))) (q (q (q (q (w 0x1bd2010c3dd07b6 0x1fd441e885f0216 0x14242bf87110746 0x25146ce831b14da) (w 0xa1c00b88f30026 0x46e0ea8e4a81bf 0x1e344ac80df1341 0x844a98d9d12fa)) (q (w 0x23cc08d88191156 0x24dc00983db002e 0x12446c4899481bf 0x256c010895301be) (w 0x4c4a688ab126e 0x8600b88f31b3a 0x350444381510991 0x15442ba89230e46))) (q (q (w 0xd9c41e87870a7e 0x184c14385dd0bc2 0x24544ac8d8909d2 0x124425b84a712a6) (w 0x4c1fe894d126a 0x1f4c3ae897d0f1a 0x8400b88f31b3a 0x248c608885e81bf)) (q (w 0x20642b18551107a 0x54649b83db0236 0x54400980df149d 0x5c479802101be) (w 0x4c6ce86930956 0x24542108af8802f 0x1b545068b290a52 0x8642f8c11029e)))) (q (q (q (w 0x1a6c4a982a7148d 0x2d4455857f12b2 0x8429f8a4e81bf 0x20640e7883d129a) (w 0x8649b83db0236 0x844918551149d 0x8669480b501be 0x84017c4b7005d)) (q (w 0x1ca2009c0170026 0x25f43e9878d0e92 0x254c2488a931b3a 0xbc2538915096e) (w 0x12dc4a989450b5e 0x245442f808f12b2 0x5e25c87f5094e 0x256c1b580db11b9))) (q (q (w 0x254c549801f1156 0xbe1c385bc8043 0x1fd200bc0170025 0x36e00f8d9d092a) (w 0x206206fc2bb13c1 0x17bc06d876f1c6a 0x367401780b511e6 0x254c549801f1156)) (q (w 0x1a320a8c0130042 0x206442f883d029a 0x17bc06d876f039a 0x844a980b511e6) (w 0x36e0a888dd0026 0x42c00f8d9d1369 0x206441e814d06f6 0x36c0ea81cf10be))))))) (q (q (q (q (q (q (w 0x36e4a9815111ba 0x103c69d848d18f9 0x2a844dc8c0304ee 0x217a0a8c3dd1bba) (w 0x25f41b188191d1e 0x88423588f318b6 0x256c6ce893711ba 0x117c58741719a52)) (q (w 0x7fe1ee83db054e 0xf6c2b485311901 0x62c626420587ba 0x7fc52782050322) (w 0x5c41248d17048a 0x2a4c49b80db02a2 0x36e00b88ab0026 0xa1c153869f11e5))) (q (q (w 0x36c45589c7148e 0x167c146826c83ff 0x1e343d68315040b 0x2d4479897d0e3e) (w 0x254c4a2801f1b3a 0x2564549801303fe 0x142418d8a6c8443 0x88408d857f1032)) (q (w 0x36c0ff895312b2 0x367449b83db002e 0xa1c1cf4017928a 0x27745fc861b06d6) (w 0x24dc2bf857b0922 0x36e30688ab1526 0x206441e8a2f11b9 0x7540e7802f10be)))) (q (q (q (w 0x2a4c45580db0042 0x8630680170026 0x12ac010820511e5 0x142438f878d0f5a) (w 0x16bc536897d0d26 0x251400f8d9d0d36 0x256a010c0131526 0xa1c1ad859f16f6)) (q (w 0x25f4518826d0e3e 0x367449b80b511e6 0x844a98013003e 0x42c0278a1881b7) (w 0x206441e87f5066a 0x73c0eb817110be 0x22ac153801f03aa 0x7e6ce86930956))) (q (q (w 0x320c0d18bf9172d 0x5c49b801f16c2 0x22ac15380131cee 0x2ec405b8698802f) (w 0x2a4c6588ddd19fe 0x5a00fc8ab054e 0x254c06d801f1a52 0x4fa009c0130042)) (q (w 0xbc434d806f0a2e 0xa6464b8953072a 0x1b043a983c9054e 0xc6c479881903aa) (w 0x4c455830b062a 0x187c58b401392b2 0x4e00988c4802f 0x7e1ed85fd1975))))) (q (q (q (q (w 0xcf2010c1b7165d 0x204427c404f8842 0x73c1e6406f9016 0x26143d98b68816f) (w 0x5cc4b4869b0fa2 0x206c28888111016 0xb6c12b8ac881b7 0x2aec33186770b9a)) (q (w 0x1f4426b87ad0f7a 0x26640918a1312fa 0x20742ee863d0d2a 0x20243ff8e751976) (w 0x161440d844d1022 0x131c09341719026 0x8dc12d820107fe 0x1d9c2d38b690b96))) (q (q (w 0x1e344c28abb0b66 0x1f44320863f0842 0x16bc4c580db12fa 0x16140b888170d36) (w 0x142440788130026 0x2bbc226881b0a2a 0x2044405817312d2 0x5cc03788150a22)) (q (w 0x1be28888111016 0x207431e8df51315 0x206c408801316de 0x204c28885150a12) (w 0x1c0c2fa8a6881b7 0x2bbc06d881714e2 0x200206dc5111022 0xdb43244127854e)))) (q (q (q (w 0x7fe31e8bae82e3 0xfd2102cd391005 0xd6c403857d1842 0x343456c85710e66) (w 0x20741f589dd176e 0x18ec31e863f16d2 0x26244c5877105ba 0x20243ff82050f9e)) (q (w 0x113428a8509101e 0x1a6c037881115de 0x161440d88170b5e 0x36c40a88130026) (w 0x178c11c85cc8443 0x2da41f587330d62 0xb74372863f1576 0x26244c587d10ee2))) (q (q (w 0x88440287970f9e 0x1a6c2d780130b0a 0x203c40487ff102e 0x2044577844d0a12) (w 0x204c03780db102a 0x29c4753406f9036 0x36e408851100de 0x200c15a83a512fd)) (q (w 0x206c40e8695100e 0x18ac1ad8a968443 0x198c2d68127078e 0x25fc3d687bd0616) (w 0x8844018d3912fa 0x14440378a710a12 0x36c40e86951022 0x18f4009406f9036)))))) (q (q (q (q (q (w 0x36c40e806f024f 0x49c40d406f9036 0x258c0a481a881b7 0x21c33886a903d6) (w 0x35542ee85e70ffa 0x386c33b87fb035e 0xe041c283cd199a 0x200450282a706b6)) (q (w 0xc2c18c830f1936 0x204440788090ffe 0x1ef434984ab01b6 0x1a544018d3912fa) (w 0x52640d8815103a 0xa9c70d8d6f19d1 0x19942d688010443 0x34e44be87ad0292))) (q (q (w 0x36c40d86951006 0x28c44014149903a 0x271c5f381af050e 0x17741bb87fb17f2) (w 0x204429f86750cf2 0x91640e869500de 0x65c066842d02bd 0x23c5c18a5908f2)) (q (w 0x20243ff81770ffa 0x1f443a386930956 0x1f5c04681d9035e 0x15e44058491097a) (w 0x1d1c122857b15ae 0x1bc4be87d10f7a 0x36c0a48807066a 0x206c34a8813102a)))) (q (q (q (w 0x3372046c205103a 0x14fc1ad85790c42 0x17743de8a250cee 0x4c5e8863d12fa) (w 0x1a5403782491526 0x36e4018d39103a 0x20020a4c4ad10fd 0x236046881b01b6)) (q (w 0xad44d385a10cc9 0x36e401881b100e 0x2b1c3fd814d0ff9 0x28141e6835b039e) (w 0x36c1538cc50616 0x1eb452a858b0c6a 0x25f43e787090d72 0x1a5400982c50d26))) (q (q (w 0x200c3cb881b103a 0x49c04688051026 0x1ff2046c81b103a 0x32cc30240db965e) (w 0x76659487fc824f 0x17742e587810eba 0x158c3fd853f17ca 0x10a400988130b0a)) (q (w 0x202c4ee8c7f102a 0x1bc69d8551101a 0x2eca122c08d1022 0x26142d381d71cca) (w 0x1d6c32d8237016a 0x14943d1877f110e 0x4c2c284c109a2 0x36c3eb42678852))))) (q (q (q (q (w 0x12ac3e680b503ae 0x7640d7875f141a 0x9141338507020a 0x30dc4058c7f102a) (w 0x20344ee853f1026 0x34ec2b187fb0aa2 0x206c046881100de 0x200206dc8031a72)) (q (w 0x36c1f9865502a2 0x29c469d89dd0aa2 0x2a4c0378811011a 0x1fec623880481b7) (w 0x2d140a7815d0bba 0x20542c284290d46 0x30dc0d7880d17aa 0xf8454980131022))) (q (q (w 0x23c50888130922 0x15e425e87d70ffa 0x36c2ad8ad71016 0x1a720a8c06f011a) (w 0x1ff404781510996 0x204461b81af1422 0x2b5c405849107ba 0x156c2bc84bd0fae)) (q (w 0x236037808d01b6 0x200c06dc2c50025 0x207455b837882a3 0xd841b187ad0ff6) (w 0x2d4530871706b6 0x30841dc41d9900e 0x34343aa835b1d2e 0x162c20085bb0a1e)))) (q (q (q (w 0x1ffc40a85850b4a 0x29b42d78807101e 0x1a4c39287d1130a 0x207431f86410c76) (w 0x1f3c4bb83790c7a 0x2d44018a85040a 0x206c04688171026 0x30c2bd42458026)) (q (w 0x2074122805b035e 0x25dc39283790c7a 0x81403787cf0d26 0x2a1440d8013016a) (w 0x23440b88131006 0x9b43d5881c80b7 0x6742b68379101a 0x266c38f87ad02ba))) (q (q (w 0x20140a8871703b2 0x204c40d8a8500b6 0x23440b88030026 0x1ff440380b5040a) (w 0x5462b1857a80b7 0x67614a81bb0d21 0x20020ecc5850ead 0x2d244d2424586d6)) (q (w 0x309431a41998332 0x66440e86bd0c76 0x1ef44c28a551ad2 0x1f443e7878d0f5a) (w 0x1bc40a858512fa 0x16c401869b040a 0x206c40985af0026 0x20020ccc08d102e))))))))) (q (q (q (q (q (q (q (q (w 0x2a4c02d83870b7a 0x6641228199011a 0x289a0ccc08d1526 0x162a122c69706da) (w 0xccc1a0822314ba 0xf2c1e68a8f06b6 0x81434986b9058a 0x186c143805b1006)) (q (w 0x201400987170f1a 0x204c24885af0332 0x23440b881b0d36 0x162c59f8d0e84cf) (w 0x1fec3fe814d0bfe 0xa1c13381af039e 0x1a4c3c684ab0c36 0x204c2d780130e2e))) (q (q (w 0x66440282050922 0x206c04688170d36 0x285a133c05b1006 0x20742ff89dd010e) (w 0xb1434982450956 0x206c34d82051022 0x5340d785791006 0x15fc0e787fb0ffa)) (q (w 0x99c0cc880500b6 0x4c046881700de 0x9145be880a848b 0x1fec3eb87fd029a) (w 0x15fc0d781cf03ae 0x201440d869b04ce 0x205c102805b0332 0x22da037c06f011a)))) (q (q (q (w 0x245a046c7e1011e 0x118a102c7f7011e 0x2e5a122c38713f6 0x30da133cc3710ea) (w 0xa362a88b8d0962 0xa5e0fe81f71bb5 0x231a16dcde31231 0x206a178c8c30d36)) (q (w 0x6621a7c81d0d2a 0x94022419983aa 0xd9e28381410822 0x231a1bcc59d1c09) (w 0x1ba1bdc8c90d2a 0x157c01f439f8216 0xfe05a84970afa 0x388471381b30ef1))) (q (q (w 0x14e21d1c7b71c02 0x101442043a58aa2 0x252434a89468783 0x1016256848a87eb) (w 0x111e4a88695129d 0x69a226c5850025 0x103c537445f855e 0xcca231c5c507ba)) (q (w 0x2d41e583c703aa 0x12563cc85fe88d7 0x7f40fb81fb1991 0x1fa416284948963) (w 0x125671082f11c4e 0x2d41cc83951991 0x18d44e18a2e898f 0xb142ca858f10aa))))) (q (q (q (q (w 0xd9416080b28993 0x376c1998ae68167 0x13a634d88168667 0x13b605a82b30dc1) (w 0x13e630e861f0a95 0x393a274c4e91035 0x7ec14b450f83aa 0x162c5998d70852f)) (q (w 0xc4283451b8d1e 0x2d4153820d19ce 0x1d622b7c68f0b16 0x12b421580a31cca) (w 0x31cc1f085790c06 0x18c32b8ab11402 0xf2c0e781d71cd6 0x11ac11189fb1752))) (q (q (w 0x162c1e38ad905de 0x4a2cfc0b50d1e 0xa0c11b8087092a 0x12ec1118cf10f6e) (w 0x73c0d783c708d6 0x2d4347858b0796 0x2d41e38dd10b3e 0x380c20a8b12892b)) (q (w 0x33bc2e2856f00ce 0x162c118844b14d6 0x146c17180b50d1e 0x18a43138231199a) (w 0x73c0eb8d7916f6 0x15cc1e381d514a2 0x1a3c2c583cb0aea 0x105624a8551016a)))) (q (q (q (w 0x272418280db1c4d 0x15443da8c110dae 0xc2c0e78e21092a 0x754274810b078e) (w 0x1edc05a868f0796 0x4e2225c41505e2 0x309c12480eb0c0e 0x272418282bb0896)) (q (w 0x1ed40858c110dae 0xbc427487b71c42 0x156c2af8551082a 0x7540e78a51092a) (w 0x162c1e383cb0616 0x1732075c0b50d1e 0x21943bd87b51b4e 0x2864057808f0daa))) (q (q (w 0x27fc12281470f3e 0x161411b827704ea 0x18443d78b2d06f2 0x38040098a93005e) (w 0x38840d787cb054a 0x22643db810b039e 0x332406284e905e2 0x3ac1538299053e)) (q (w 0xbe05a868f0b16 0x1b543ce8acb0c69 0x42c3f48aa7080e 0x18ec00982c50f6e) (w 0x13fc30887af1c42 0x332406284e905e2 0xbc7138299053e 0x1a3c2c580eb054e)))))) (q (q (q (q (q (w 0x3b424e40af816a 0x17742d0804b0c2e 0x7ac2eb8dd912c2 0x8dc12b8583042a) (w 0x18d431b8309060a 0x27245248345158e 0x2554366870f0f3a 0x1b5c36c8907111a)) (q (w 0x1fa455384070daa 0x38843db84c90216 0x4c0d781cf058a 0x19ac31d82ef0792) (w 0xa9470082f1050e 0x332406284e905aa 0xbc7138299053e 0x1a3c2c580eb054e))) (q (q (w 0x12e05785c7016a 0xb141a28237006d 0x1b54210870f0026 0x1edc0858aa70f2a) (w 0x6f4057853f05e2 0xa7c66480c509d2 0x54c1528e010532 0x389c34285631c42)) (q (w 0x12c58587b5005e 0x1a3c2c580eb054e 0x1cc36a402f816a 0x1edc0a98713011e) (w 0x389c70087b509d2 0x377402c83a31c42 0x8dc2a881d50aea 0x2d41c3839b06b6)))) (q (q (q (w 0x6bc017853f0b8e 0x194242841e8097 0x303c11382250aa2 0xa042ec85d70b2e) (w 0x19fc1ca839904fa 0xbc05a868f0b16 0x1946e0804a80cb 0x162c01780b5077e)) (q (w 0x21c1d1404b8d1e 0x33c401f8283046e 0xd6c25884c70446 0xf341c3839b0732) (w 0x156c01785510096 0xfe05a868f0b16 0x1a3c2c584bb1b35 0xbc33f80b5070e))) (q (q (w 0x2d402583cd007e 0x2f5473282de807f 0x13b46398d551526 0x2aa42f98cff0ce2) (w 0x33341c3839b1762 0xe541cc803f13ca 0x2d4347858b005e 0x53415780128097)) (q (w 0x1643db810b145e 0xe1c713839b1c42 0x3334363804b09d2 0xe541cc803f13ca) (w 0x2d4347858b005e 0xa9c14f84c6807f 0x1a3c2c5803f0097 0x162a01fc0b5005e))))) (q (q (q (q (w 0x2d4017868f0096 0x162c52084c68097 0xbc1ca83990d1e 0xe1c6924065816a) (w 0x2d4347858b005e 0x4142834073807e 0x29ec7348a0907f6 0x15d46b88c390402)) (q (w 0x18a431284b70aee 0x1a3c2c5840d0cba 0xe1c1cd839906b6 0x12c032803f005e) (w 0x2be05a8013058a 0x1edc1cf814d08bd 0x6bc05780eb9c42 0x194363802f0736))) (q (q (w 0x4c02580b50d1e 0xfc01783871ca2 0x2d4347858b00ca 0x1cc03240af8096) (w 0x1a3c07540738096 0xe7c43040eb816a 0x39a45038a090636 0x35c4100806f0996)) (q (w 0x3ac206862519fa 0x2bc03983cd035e 0x7dc3638013058a 0xd6c347858b00ca) (w 0x2d401783870736 0x12e02c804b007e 0x8041cf89e30355 0x233c6b8884b011e)))) (q (q (q (w 0x197431281af0636 0x10341e687e3100a 0x237c25d8bf30d8e 0x22c4437829f1c4e) (w 0xe541c3803f0096 0x1a3c2c5802f0732 0x1b44009402f816a 0x73c544830b007f)) (q (w 0x1b1c1bd839f1c3e 0x1a3c2c58667054e 0x3822025c02f016a 0xd0c0a3815d1322) (w 0x68c678835b046e 0x1b1c14b83cd0796 0x1a3c2c58667054e 0x12c0178e1f016a))) (q (q (w 0x1b5c4e486d50e1e 0x386a025c02f141e 0x320c02cc3cb0fba 0x199c05a82a7052e) (w 0x196347858b005e 0xa467080df0611 0x197455282490402 0x27240f98221135e)) (q (w 0x1b1c507839f0dae 0x1a3c2c58667054e 0x12c03281d706f6 0x4a014c02f016a) (w 0x16b436b87711ad2 0x2c5c124844707ea 0x1a3c2c580b5054e 0xbc33380290096))))))) (q (q (q (q (q (q (w 0x3824575853a80e7 0xa5c2e88d930842 0x182429d40af805e 0x108421486271c12) (w 0x168c5a6847d0922 0x1dec0f98073015e 0xe7c36c87470daa 0x6bc1bd86c7141e)) (q (w 0x170403281d71c16 0x8dc6aa808707ea 0x111c1188a05069a 0x199c1538b170492) (w 0x1a3c2c58029016a 0x2d8a032c02f0096 0x182462880738cb2 0x19c40f287bb0f82))) (q (q (w 0x19416d8b15095a 0x89c58b80630492 0xa9c02580290b82 0x162c0178667016a) (w 0x6aa014c1f30d1e 0x283c04381af073e 0x1974338858909f2 0xa9c363837b095a)) (q (w 0x1a3c2c5802f0cce 0x2cba025c029016a 0x6bc7058a0f073e 0x1b1c1bd83cd1b82) (w 0x1a3c2c58667054e 0x12c16d8029016a 0xe7c0104065805e 0x18a425e8e0b141e)))) (q (q (q (w 0x12c16d80650462 0xdec363834f0052 0xbc33380b5054e 0xcca014c68f0b16) (w 0xbc33382a7151e 0xa405a868f0b16 0xb6c25686148097 0x199c1538087011e)) (q (w 0x2d4347858b005e 0x376c137846a80cb 0x162c0178667054e 0x2be01480b50d1e) (w 0x73c522814d0781 0x2d40eb8e0b00ca 0x12c017837b073e 0x37c11b8b0e81bf))) (q (q (w 0xa9c1ad83811c3e 0x2d4014858b0cce 0x387a06fc68f005e 0x37c502830b007e) (w 0x6ac36b89c9015e 0xe7c0eb8e0b00ca 0x199c02581af06f6 0x2d4347858b005e)) (q (w 0xfc12484da807f 0xc2c183820104fa 0x2bc0fc80df140a 0xa42c58667054e) (w 0x1940d586d71392 0xe7c05a81d71c16 0x6bc347802f06f6 0xa46cd403f8096))))) (q (q (q (q (w 0x162c33382a7007e 0xfe01780b50d1e 0x2a3c6ed80af164d 0x2d4153803f03aa) (w 0x1a3c2c5802f0cce 0xa60178a0f0052 0x9244a7844d0ecd 0x11c44b48947046e)) (q (w 0xfe404f848f0842 0x1db452b402f8052 0x365c28381a50a66 0x391467783530792) (w 0x2f4c2478003198e 0xb449d809f1582 0xfe00283f91be6 0x141c38f851310f5))) (q (q (w 0x14cc4be88611062 0x11c44b48a5702ce 0xfe424789eb0006 0xa447a809f1276) (w 0x18841da89548097 0xfc0258bd10bba 0x2f4c01682871526 0x11c44b4802f1be6)) (q (w 0x27c2468491000a 0x5d2017c02907f2 0x27c00280031532 0x1a244ae403f87f2) (w 0x18d42ee866f0c76 0x1f4452a8abb0b96 0x2984014835b0f9e 0x231c00982c50b0a)))) (q (q (q (w 0x25a44a3894f0892 0x123c210814708e2 0xa446f83f9013e 0x2552017c02f007e) (w 0x27e415385a50b62 0xa0c26c88f507d2 0x18d431c820b14ae 0xc0417e80871496)) (q (w 0x24e448389b50dce 0x29543b88585124a 0x253c4be871f0f9e 0xfe014847112d2) (w 0x20c40d98ced0fed 0xfa025c83f035e 0x295c1f4817b0402 0x26d43738db1010e))) (q (q (w 0x1d9c213842f0096 0xd344a780130b0a 0x223448382370492 0x251c2388969028e) (w 0x58441f88c710c2 0x6843a08169124a 0x21c627403f8052 0x1f4c35b81a90097)) (q (w 0x142388969028e 0x1fda032c02910c2 0x6c40d9881b03c6 0x2be41f893b035e) (w 0x1960b0886100ca 0xbe0d0802f0e81 0x25a404381ab10c1 0x2dcc63340b588e2)))))) (q (q (q (q (q (w 0x6ec143847112d2 0x19413e8d1311ea 0x1c6404f87411276 0x2b0404d87f710c2) (w 0x145c0a040df8052 0x3ae06c810b1036 0x6bc0db813b1035 0xc2438386b7016a)) (q (w 0xaec0f380d901d6 0x33c4238896906b2 0x80404d87f710c2 0x27c3a08065044a) (w 0x37c46387191582 0x37e1348b0e816b 0x1946338c1b1b1e 0x27c0f74065816a))) (q (q (w 0x363c1348abf1ab2 0x19405a8c1b06ae 0x2d4032802e816b 0x253c69a8924805f) (w 0x1d4c72240658052 0xd5c0028bfe816b 0x34da076cbc901d7 0x19b44aa80551ac6)) (q (w 0x223449c890703b2 0x1f3c52a86351276 0x161421485cb0576 0x4e601487d11576) (w 0x20fc29f8b2910c1 0x4e44ae83910d02 0x245c21485cb0bba 0x3b40758741059e)))) (q (q (q (w 0x1f4455d87d30eba 0x251c2c286350c76 0xbc3e78a550026 0x249209cc0290576) (w 0x3944a7813914b6 0x4e601780eb0e82 0x14fc33f867b12b9 0x315c5e885dd1d62)) (q (w 0xbc4be87bd0272 0xd6c07587411526 0x231c69c802901da 0x19b450940eb97f6) (w 0x1f4455d85cb110e 0x3b60148429006a 0xfb43958c35024d 0x1d9c11e8cc10de6))) (q (q (w 0xa43e787710852 0x3ae0758358824f 0x19ca09cc0291889 0xddc49287c9050e) (w 0xbc48b895d0b26 0xde4308413b8052 0xd4c66e829b0542 0x23d441f85c70276)) (q (w 0x183443088311346 0x208c0be80368277 0xa6c15083a712ba 0x253c54d8353050e) (w 0x23d441f893b0276 0xd6c218413b90c2 0x23d40a382490276 0xa443088311346))))) (q (q (q (q (w 0x32a46bb8d2e8277 0x97c37c41418436 0xe842a282d50cf6 0xee410c814112ba) (w 0x1b4c4fa871f12ea 0x24942fb835b0daa 0x21c3398a9b0352 0x4ec4aa8c4b0552)) (q (w 0x24e447a89a31062 0x92401780a5111a 0xa40a38861107e 0x2a6c6af8e448277) (w 0x92409d82a50ce6 0x50612480ea8277 0x36dc47a81bb197d 0x51c49d8d630052))) (q (q (w 0x5d60a0834b1536 0x31ec62b8b0b06d5 0x5d4070834b1526 0x21840a088c7075a) (w 0x264124802f0fee 0x18404380e10e82 0x6ec4b941758282 0x173c663817d91ea)) (q (w 0x28c7328bd3050e 0xbc49d808710c2 0xd6c0a08061028e 0x1fdc124817506a6) (w 0x4ec62b41a18052 0x1d040b081690277 0xbc03081a10132 0x4ea0d0c1410492)))) (q (q (q (w 0x26415486731256 0x504124802f00c2 0xa9c0be413b8342 0x1fdc7328bd3050e) (w 0xbc04381a10276 0x5d41a9835b028e 0xa40a088610492 0x9240ba835307ae)) (q (w 0x50669c88c68277 0x296a0bac6c71035 0x5a4004817d899e 0x25c3a041a18276) (w 0x3a6441f40978132 0x218449d81af0366 0x373c11441a58fee 0x2e0c05a814706ae))) (q (q (w 0x1f4c52c86b7073e 0xa446389171276 0x29640858198816b 0x1fdc0d288c7016a) (w 0x218448b81a1012e 0x13aa05ac0290282 0x57c350853f06ee 0x1084216895d0a76)) (q (w 0x7943b38b010022 0x3ac2c28237048e 0x2e0c0a380cd128e 0x296438f87bd0d6e) (w 0xcd4009897d0fa6 0x253c4468939120e 0x4ec48b88610282 0x25c0d287f70a3e)))))))) (q (q (q (w 0xa405a88f50342 0x24ec62d839e816b 0x2554718883f118e 0x1f4c52c84990d6e) (w 0x336014892500ca 0x23d440d82a70811 0x6bc0dd81b712aa 0x21c03280cd0932)) (q (w 0x245c43081411276 0x2d02066c0b50276 0x6660d782a91276 0x24ec2048bed0ea1) (w 0x1aec11b80ea8343 0x584650895d0bbe 0x68447a88311406 0xa40d788611276))) (w 0xb3c1c480a88343 0xa841528d8f1062 0x25c43082770536 0x153))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,626464155262989642046774902816),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,114),(11,1085497817961980074),(12,1324114368224616471),(15,139104395854029),(16,86441110967249853105750033),(17,842269347316768798),(20,129),(21,14832697374),(23,932347938948333688),(26,1024063),(27,15772237994),(31,62568811035564580600332408),(32,9335047902928896786585),(33,139103993299161),(35,70427603630808318149271692),(36,12550668351),(37,96218677035023),(38,10805813311),(39,7505387883296789250697935456788507),(42,1427404240375257292179721552501433272480579598),(44,623994626214408963997237108896),(45,12886147096),(46,544755279439118145865691332752),(47,15302107281),(49,96768768655499),(50,70730203768347885136494606),(52,2535600816705977672618147727015965),(53,8634058125027579355278),(54,20771641885506027784754795814830170146),(55,1245208),(56,16616688715103144019930474951534026758),(57,72846525442434519635976397),(58,76473598022154288945668241),(59,58337054090517623562469515),(61,626470204061682447425381572753),(62,8855301925677903904798),(63,3164372848602597524056278588424251),(65,11437499272096421175334),(70,927820691699654671),(74,193138594659002634868287946758),(75,788210208870621304),(83,37783396492986988307603485),(84,56523813002595666079186977),(85,68727329415222),(86,1062978719843835966),(87,7637740262220504506399),(88,972892981723054215),(89,11585073224685896048666),(90,8080601748624104349816),(91,106115221553309),(92,47153494062834282639138847),(95,1058448728514699406),(97,1139542661952438305),(98,139101174407321),(99,1080994218402054316),(101,70729023199267158376325175),(102,7600900827715518529553),(107,8892375604000712237256),(109,3959873587),(111,851276548451680424),(116,4868357707968206496850760224391199),(117,842269348995481720),(118,37783175096033157212422223),(119,10183021592041931055122),(122,527418073891008798754985894024),(126,986407079811612875),(127,663615),(128,792352354387217075077208473632),(129,995394484165582994),(141,1026935077941551257),(143,125359158403229),(145,4612231017211466842174),(146,1085492869220368544),(147,80076315231497168894443141128726044007952035463970826),(148,1058471271321952459),(151,71032730812568866141888668),(156,2914864803867382726673),(157,1058448728514486392),(160,983103),(164,8892393622247847968977),(168,139102717739165),(170,117570471193471488694116358),(171,38688983868390008162607123),(172,239464121388520886614409874171908670464150277449785350),(175,1825580289944514897476308764278790),(184,37783396492987538264776733),(185,125358554357967),(186,869291496448131096),(188,111230030769548350676860982),(189,38689869460746876463071270),(190,8634062628074497925258),(191,835647),(193,96718788228419618752159773),(194,14765260953),(196,1026941675212644505),(199,8154303151577884762267),(203,12322906976431257542670),(204,8892267488467496140833),(206,4612194960923368349713),(207,74834913250454838169980008866627780408788549403492358),(208,26126427126553818432776323907529893144252551512097),(209,76169447916700388346265752),(211,10551816850933027127318),(212,10551816850933027127310),(213,10551816850933027094542),(214,4722614197893325832206),(224,105563586428961),(226,7969808679346279465096),(232,869298093920821393),(236,896306371617738378730550288463),(239,136126074233633746216239283035503025455135),(242,94018043199622),(243,98416425255046),(244,124804368777350),(245,14905419600110310195234),(246,92918531571846),(248,99515601338502),(255,37783396492999086156791868),(258,927820696128839695),(259,1324087979945549830),(260,5755947164180303822876),(262,11275657350),(263,916142128071627735384957280306),(276,8412584595705812050080),(278,8412710707492306550926),(281,72846451619423379055313071),(282,1085496718115176655),(285,20605305834445075151186452002658992134),(287,1819512526527094794),(289,1058442681200779432),(295,9335137998015013798062),(296,534854175943384603354314457224),(297,1053944578930204810),(305,1085492869287502028),(306,851277098341736616),(307,139104396017824),(310,4722659250934311747616),(312,7600869300870537412623),(313,1139532215182950464),(319,1000293334364073784938147889181),(326,1139543212178497696),(329,9335133493863080427692),(342,1085495066498539680),(346,12886147129),(347,2535581007851665260734022372622370),(350,7890565457472423925014783756255249),(353,576493741612023834),(357,11289668611578937106450),(358,282270278373146871828672757766),(360,12483723443),(361,12081062034),(371,1026941126128033995),(377,16443482301),(380,59822521210098784730594229708680224808),(383,139103053611036),(395,1058466322915647630),(405,2028399433919380983149711151349784),(414,7505387856700126030729720984199195),(415,11584825526706189451290),(416,1414163272303001642),(417,1414163272302936090),(419,981886983817388059),(435,534853572365972554773314044048),(437,9298240006267967332527),(440,4560676638442855564311264738353210607211397152),(446,1026941675212374169),(447,2515266397298923014271456770277404),(454,105562780385313),(462,1026934528185802912),(463,83566574952471),(466,139102919475354),(468,1026942225102790813),(469,38688983814345163366719502),(478,119860794843279),(481,981890281547448353),(492,9298239943586542501944),(503,1468216364308684806),(504,1468229558448218118),(513,13577380161132188737607),(514,132505044336782),(516,68915893003516213932064921),(520,7416487435122425118868),(521,517519691585273118271856623762),(524,128106997547168),(525,564567458592767445992035500180),(529,2028466290842674116885172300431366),(533,8634067138824709456076),(537,981886976972283931),(539,72846414644858892733243558),(540,9335133493863080468652),(543,576496490458120222),(544,1085492869220008089),(546,995415378242396298),(551,1630361895557537869),(554,247604330274300416515931127814),(556,2515288693821595278891962281033762),(558,579421831926763132888407343166),(560,995409880751382726),(561,72846414757471975980523688),(566,8670996655769617293516),(567,792729753027223687),(569,8633913992795529773095),(571,1504246261309063238),(572,1504246261309063182),(573,1504246261309030414),(574,1504245711217672206),(575,1085486267921604641),(585,123314603015258981840576578),(587,125358554357905),(594,1026937277300465809),(596,9298244509316563935374),(597,3547423),(602,1695918),(621,9298244509314483323048),(624,139102986346675),(625,7859263322892843270280),(635,8296213649545309759541139105619982),(647,1085492869287387289),(649,125358889861273),(652,36225641522074530447049402923450884118),(656,626471413245788026278073835696),(658,1558296054712647754),(659,12765561280206010277919),(660,1558296054712582170),(661,1558295504352788506),(662,1134986279256711183),(663,14832787611),(666,1080949679992610849),(677,132505111232672),(682,1139531116543705242),(683,139104395944141),(690,132504641609881),(691,307042983687456028022492430370),(693,65894058092349051057471520),(694,11806479192865622130720),(696,139103523512529),(707,76171181554819358693769246),(709,1425470),(712,1085496718383677657),(724,13208413754460270542886),(729,7261360160768999016160686343028808),(733,139100771705005),(734,626470204098566931124204298415),(735,891425031574052344718489354278),(737,113648324779312273842176030),(738,15638003880),(745,1058470170803470504),(758,277331515939561726010775109666),(760,4722659250934043246624),(765,539799892430658709600728449055),(767,10551803340134145040398),(768,105563586494497),(769,1080994218401956027),(772,1135037413930541228),(773,623994324019996184319509495980),(778,8892267506061763010702),(791,2596301952270580918574946147622937),(803,120410617364555),(804,4612231017210392854588),(806,7627107077052457967525339045756980),(807,13724936103172250435636),(809,16913440980),(810,8892384605701536342214),(812,8892384605702140330191),(814,132506722099376),(816,8633940996796946661425),(820,13429788193594314154028),(825,8080516174183870578843),(830,4612095886679368613917),(840,562985691509030944),(841,28992077886),(848,14351864145614343323654),(850,14499438098204019736582),(851,14647012050793696149510),(852,14315123789751604543522),(854,14942159955973048975366),(855,15089733908562725388294),(856,15089887040847405711394),(857,702645112874147868),(858,125907034710040),(859,3514655),(860,3547451),(861,38689611206323248063561770),(863,118760209195161),(864,106115221553305),(867,106114684625049),(868,1058470169796780186),(871,132505983885488),(872,11437499272096421175318),(877,103366643605651),(878,13651725653608265285682),(879,14499591230488700059682),(880,132506990280849),(881,14794739135668052885538),(882,1612345298024603689),(883,38688983814330319892619278),(884,3408064),(885,10884029392041627942946),(888,492749638781132747009060418482659999973416),(891,1139513522210095258),(892,277328793864097631546246447120),(895,1053944575104409658),(896,309519768837001462063827255318),(898,132498466873425),(900,3547447),(901,138546787524713),(902,71948015114477512044828670906033496086),(903,3416379),(904,118760746262673),(906,14020088512500852293692),(907,27717009467),(909,8412584596254762442899),(910,80273610948638),(912,128650578780214),(913,1020120928945452853645913292880),(914,3547457),(915,11678253119),(918,14942313105852063088706),(919,80273610948710),(921,15052993570294320398402),(924,1080944184179867760),(925,58034195383254618657267743),(926,262473514573395310948597170186),(927,1058442131310518414),(928,80273610948728),(929,2454419176951112886146214660423705),(930,1139540462795235515),(931,3481935),(932,3514703),(933,11806208975238779502624),(935,1504317179809054734),(936,1288115265536458843),(937,869290946692645017),(942,3514715),(944,1026942225773437073),(946,1053922586415644778),(947,4722848421910810181674),(951,13490135185),(952,3449191),(953,1139543211574493391),(954,927847086018904097),(957,3416427),(958,93468018917438),(961,708167595791297905581151739926),(962,8412526041763293757582),(967,846779546028318867),(968,7969714102104837218440),(969,1139543212648112304),(971,516155),(973,986402131606364295),(974,3416435),(976,1026919682631098536),(984,36574286196933771584536624),(988,833262699832000646),(989,9298244509316631060680),(991,76473450479738995382894798),(992,9298244509316631068872),(993,1080969473349779489),(994,1523886),(995,8892195420977785741343),(996,4722659250934311682080),(998,27918336062),(999,28186771518),(1000,28455206974),(1001,28723642430),(1002,1134969235820077158),(1007,708167595791297905581151739918),(1058,96718788228419618752167965),(1059,132503232192542),(1075,9335151511563212128460),(1077,720660061340942390),(1079,837768498281513018),(1081,11585257889863274291250),(1082,139103523545305),(1083,8855301932278463569979),(1085,96719673955865232272654368),(1087,8707921672962785812686),(1089,1573038),(1093,1134992874849968189),(1095,34714767393885933500583382057903757640672481845282),(1097,1135006073687965820),(1100,76473413397078220452782240),(1102,7708172398800220013494626989596701),(1103,32040223802816536584192010),(1105,65288967957211685621801110),(1106,12765561280206010277917),(1107,35737752051741),(1108,8633941003393546067999),(1110,10201079865),(1111,86445317270781412755595318),(1157,981897980947316763),(1183,1085463728806281351),(1184,13959954585),(1199,9298240006267967611082),(1200,32040223802813787805122570),(1202,196819561537571),(1203,125359158403281),(1204,639039),(1206,2629919),(1207,7121285482350571135129),(1208,4611978786491248934941),(1211,3449209),(1212,1053947873706115122),(1213,13872496542763753201752),(1214,27717009470),(1217,594245071879327059109264850984),(1218,3481959),(1219,4722780864068645797914),(1220,4722911475605067776056),(1221,4464634545523806371902),(1222,1053962164874338334),(1223,1139543212648104124),(1224,1026941122302419098),(1225,4722645723640808783886),(1226,4612194984016132833342),(1227,1058448728514674830),(1228,4612231017210124419128),(1229,4722645736836559159318),(1230,10551803340134145040406),(1231,564566551492587882795502895257),(1233,1572927),(1234,114852565094406983399596124),(1235,11437526296992653131814),(1236,576493191252230170),(1239,623994626140594960057253593254),(1240,10737934390),(1242,4722645723640808816662),(1243,995401079087382592),(1245,1139543212648317130),(1246,58035412769258448464633883),(1247,132505648357536),(1248,1139513522008596634),(1250,851266649557827614),(1251,132505648308384),(1252,3449143),(1253,129207918878937),(1254,1523775),(1255,27808651491857247890653213),(1257,1134987379708313724),(1258,864771402066083904),(1259,1026942225773895887),(1260,1139536064547512480),(1261,1139536063943147673),(1262,139103523545288),(1263,1085496717980852429),(1264,1058448728716075162),(1266,16980418780),(1267,2547999),(1268,139104060408020),(1269,113813212414094),(1270,2398324455051618361358),(1271,869290946961080477),(1272,1139516820342284448),(1275,132505044082827),(1276,14315123807345938333762),(1277,16980418748),(1278,1425471),(1279,1139516821147631770),(1282,1085473625686343855),(1285,108205944950231299500064832),(1286,3416411),(1288,1974335),(1289,4722888963654916128830),(1290,792320314938127972792055103505),(1291,114363102470286),(1292,10551785325185745502233),(1293,4722875446807511941168),(1294,66801121396443998319747208),(1295,11693206324639258850398830625206598190873434079250),(1296,100953939941839588544659470),(1297,981847947866824794),(1298,4722929496601989447742),(1299,576493741612089370),(1300,1135009371148263485),(1301,837755299443515453),(1303,10551803352778528759833),(1304,544971292731113504),(1305,233104854622267),(1306,63145347830456800377835441619514777626),(1307,1053905541636317214),(1308,13892706439),(1311,1139544861982597307),(1313,102265051201563),(1314,18136064199188363872485390),(1316,3481969),(1317,34088149114895),(1318,3383659),(1321,118760544583763),(1322,3449203),(1323,8634058125027579117706),(1324,38688541092472550863323153),(1325,8634062630277010899082),(1327,106115221422129),(1328,4722884429816101527578),(1329,9298010295746184970396),(1330,76473413374560222181712043),(1331,1135037413930401964),(1332,132506990641360),(1333,102816753819802),(1334,4464621029226359275576),(1336,132506453704913),(1337,105565598990393),(1340,138546317778974),(1341,70729023428980979902242951),(1342,1053947873034969143),(1343,1630414672786972770),(1344,13651153631026661179442),(1345,8633913992245169733770),(1347,1053947870619107366),(1348,76171218835662161023672476),(1349,65892213129641477445771278),(1352,113262583201849),(1353,227),(1354,129207784136843),(1358,125906967560225),(1359,1693415588204314678),(1360,1139543212648317098),(1361,13892722831),(1362,1058448728581857422),(1364,1139544862318485724),(1365,105561236906014),(1366,13651108582383788974135),(1367,120410080764051),(1368,16443449524),(1369,8412584594056007590023),(1370,8412661165696778182803),(1372,990912328639144083),(1373,3481963),(1374,113812003971134),(1375,103915594293390),(1376,96218677321870),(1380,2454431560583041301546289728946210),(1382,139102986403949),(1384,132506923172013),(1385,9298086821201158496334),(1386,856725237389638869256136818714),(1387,132505916866767),(1388,1139544860908855483),(1389,4722776342873476685846),(1390,7084198304778652606528),(1391,14020088508102268911676),(1392,68916815340722098231640220),(1393,1053947873639292992),(1394,14497194144),(1397,125359158419656),(1398,125359158419673),(1399,15302598860),(1400,7084252354570109820987),(1402,1139539913643597977),(1403,129207314825421),(1405,132504104607806),(1406,708157923277643610149401911318),(1407,792727004046803006),(1409,864721918002200606),(1410,14765596832),(1411,9335137998015148269772),(1412,1058466322915647686),(1413,139104597270716),(1414,120410617782426),(1415,96768768688296),(1416,120960037953681),(1419,128104917229738),(1420,114852675792881974466011165),(1422,16443408563),(1424,13356005721448725102666),(1426,869298094524833945),(1428,104576031414278396255133725),(1429,9298244509318241820880),(1430,134702725243050),(1431,86441110967250403264217105),(1432,85772108693537),(1434,900821639964467334),(1435,103366643843242),(1439,96768767647759),(1441,174),(1445,1139536063943418009),(1449,9298023770806375309376),(1451,2535600816102142132265419658395682),(1452,1058466322915647623),(1454,1085496717511090311),(1455,106115490054297),(1457,15906570445),(1459,123615100291544634567647238),(1460,13208413754460270772294),(1461,1058448728514478214),(1462,12765561280205473407007),(1466,116562259484750),(1468,626470506330030860124707995828),(1469,9335137998015148032176),(1471,16174686377),(1473,86441110967250403264249873),(1474,2332724719933924086383570313297926),(1475,76171182131347190535807180),(1477,1504317188130594886),(1479,8634058125577939419334),(1481,1053908291220725859),(1483,132506453770400),(1484,96718677800160054565314592),(1486,104576695564619044209549341),(1487,120410483171473),(1488,13758603409),(1490,16175112399),(1492,1139540462862344379),(1494,103366643884202),(1495,4612208498113751007292),(1496,16980517069),(1497,93468018327591),(1498,106114684551229),(1501,15827788350986566361114),(1502,940873120095320660024565923891),(1503,122407096840658888262115334),(1504,130306826453197),(1505,1135006073687965813),(1506,8412710711890353062045),(1510,1139543212648267957),(1511,103366643630131),(1512,1062978719843836079),(1515,132504641339545),(1517,132503030603838),(1519,139104060408025),(1520,113652604392412726822567977),(1521,114852675792886373922201692),(1522,132506990485703),(1523,132506990485680),(1524,1085495067505336465),(1525,130305953980587),(1527,1085496717980950733),(1528,8412584596254762442891),(1530,1630361895557636173),(1531,932341339932188702),(1532,125359158263965),(1534,1139516821147566234),(1535,12685041810),(1536,102815746965650),(1537,1139543212648243401),(1538,76169411027718040785748122),(1541,1085492869287542944),(1542,869297544769167533),(1544,10551947467966604615705),(1547,96718788228419618550841369),(1548,1103511116020621519),(1549,102816485294234),(1550,6368939089060312379133258705018920),(1551,64383048328715367900954771),(1552,123616834470152191827386402),(1553,13208413748962376736809),(1555,1139516821147631786),(1557,139102717714577),(1558,106115422871725),(1559,132505044336841),(1560,8634058125577939419337),(1561,113812742193227),(1563,1139543212178473120),(1565,13355924648406880313355),(1566,810742502202146832),(1567,125358285881504),(1568,98967590600758),(1569,10268172342),(1573,1085463728873414798),(1574,1058449279075868826),(1575,96218677100678),(1576,120960977551507),(1577,14765260889),(1578,8633913992795529773222),(1579,71032730812578761746538634),(1580,120960171901073),(1581,132506453254297),(1582,106114214731921),(1583,106115020071065),(1585,869298643206905910),(1587,103366643761299),(1588,94906432633762691772989470),(1589,544755278406032920444406988938),(1590,98967590600806),(1591,869296444452053046),(1592,86441553689108172293513230),(1593,16443400372),(1594,96218677100583),(1595,9335079442422691332250),(1596,13651113095330338922551),(1597,16443138194),(1602,869287647553724478),(1605,1135039063399309484),(1606,96722736381093846073147424),(1607,8412701699742960402574),(1608,1058466323049865370),(1609,129204025663563),(1612,8855419042361449373723),(1613,1085473625619234989),(1614,139102919499930),(1615,14161445043),(1616,139103522988177),(1617,60148782410283459019259942),(1618,96718788228420168440864793),(1619,13577348635934797389872),(1621,94018513068170),(1622,13651113095330943262770),(1623,129207784546474),(1624,9335137998015013806255),(1626,111225898279992691517685777),(1627,927843788289327131),(1628,1080966175620202523),(1629,132506990543048),(1632,19949416044135956002979846),(1635,8412584591307564245127),(1638,8412526042313250930856),(1639,981870491076845706),(1640,98967590600734),(1642,15704342591),(1644,139104395583661),(1645,842269349062525062),(1647,16443482292),(1649,864790096045736000),(1650,1058448728715903038),(1652,9298244509318241452204),(1653,986407078938722451),(1654,869298093920878737),(1656,101716571013289),(1657,869297544030847121),(1661,842269349196808334),(1662,1085495068847669424),(1664,12416508038),(1665,923341288442667156),(1666,792729753027199111),(1668,9298140916629864972444),(1670,9335151511563211866284),(1671,4722884429266077171738),(1672,1058470171944280203),(1673,564558995484809328130700501135),(1674,846779546430816403),(1675,1058470170803527855),(1676,684626312023171088),(1678,1085496717980590253),(1679,76471679376107095511482511),(1680,1135026966354985116),(1681,917567),(1683,199027308986435),(1686,1080981022718935184),(1688,1139516821147680944),(1690,38689574240771459292577806),(1692,516151),(1693,1085492869287575764),(1695,139102180843673),(1696,12765628834750780792858),(1697,990912328639144093),(1698,1914089222441812010),(1699,1080981022584717456),(1700,1139516820946280621),(1702,941344690761965702),(1703,869298643206905886),(1704,96218407903247),(1706,128104850071694),(1707,8634058125027780444298),(1710,1103511113872875695),(1712,1026941675883847840),(1713,8892357563211104788655),(1716,13208386729564038815782),(1717,8670996655768945770638),(1721,1058466873409659027),(1722,96768767614991),(1724,16175112368),(1725,911196409776455571236798726174),(1726,7121168354119737008158),(1727,125354862911633),(1728,1765440743427858438),(1729,911200040096166672032875282462),(1730,14630469695),(1733,128650444619881),(1734,8412584591307564245134),(1736,65893541569970098078474267),(1737,13355924648408021327914),(1738,117111814414470),(1740,134704805863570),(1743,8671019173767150166217),(1744,118761148645521),(1745,1026939473034977425),(1746,9334921798841533825192),(1749,120960776151197),(1750,708177871660764664016010477582),(1752,117570471175457090184601610),(1753,792729752825872427),(1755,1085473625216540847),(1756,1026941675011047577),(1758,869295894897623185),(1760,106115221545105),(1761,1139536064748454041),(1762,1026941675816779983),(1763,921139219441970303187357696050),(1764,8412706208291061235857),(1766,125359090770065),(1767,106115490029721),(1769,139104596238397),(1770,13872496542763753201720),(1771,76472048338016765945921697),(1774,1139543212648169648),(1775,132505916383377),(1776,120960172171409),(1778,8892357580804968546473),(1779,9335137994166253543628),(1780,85766269509660),(1783,14955417426364607916704153666395979791),(1784,96218610016391),(1785,932341341542989959),(1786,2064447),(1787,1139536064816046240),(1789,79169199742992),(1790,8855419025868774957083),(1793,119857237680263),(1798,8154420235271450837128),(1799,16616688715104353277841031299877453839),(1800,9298240005716868702286),(1801,6641602578039987363855),(1802,869290946961080462),(1803,810742502202245148),(1804,1080962878159519856),(1810,139104395731117),(1812,113647882318670430227349560),(1813,16174817457),(1814,6862891436128740794384),(1815,8670956114573656211590),(1816,86441553689107622403383310),(1817,1080949682677350433),(1820,16376365119),(1821,981868287690530839),(1822,8670987639219748421766),(1823,36572404399325530860814351),(1824,1134992876326101017),(1828,837753097937174585),(1830,1026941122302386321),(1833,111225787635561995961163824),(1834,869290946961055897),(1835,38690090862199910749888537),(1836,534845713757813220527819587718),(1837,981834200615673881),(1838,86447051408898360045600847),(1840,11584825526706189361181),(1841,11585118260681968443421),(1842,113259563843727),(1843,8633913992243559088167),(1844,119857236893723),(1847,1139531116342124698),(1848,1139532216457429020),(1849,12885368862),(1851,132506923163821),(1852,1085495067505189033),(1853,8892357580805170086086),(1854,131954281152569),(1855,104580717400684026562592794),(1856,109412029908202684592807978),(1857,7342742365850772844723108072390698),(1859,9335151500013440573595),(1860,13872528067961144410142),(1862,1080943079768596510),(1864,7748434236364347834515),(1865,1139536064748724377),(1870,1026937276964536465),(1874,8855202846491604951089),(1879,128106930692230),(1880,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2430798 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc0cc81a112a9 0x21c03287d30922 0x249448b8141129e 0x2a404b813b016a) (w 0x2a601480cd0fee 0x241c1f880550025 0x11f400d888d1272 0x245c21487d10e8e)) (q (w 0xe4403d40558052 0x27e4306854112ba 0x1cdc02a8457093e 0x1a8435781cd0e9a) (w 0x6c0ad883f0d4e 0x11f40d48c7107fe 0x1f4c4c987470d6e 0x24e448380650fa2))) (q (q (w 0x2494214893b111a 0x3243fb8917129e 0x1fdc04b80a90052 0x4ec04380b5019a) (w 0x39ea00dc8610282 0x18e44aa83011946 0x257426084cd0bbe 0xb3c07986f71d22)) (q (w 0x1f3c52a85851276 0x2bc27b40558052 0x16c40788733107e 0x130426c895501ce) (w 0x16b431c86350c56 0x120c2d585a50602 0x24e4483808707d2 0x27404f8741111a)))) (q (q (q (w 0x196085881b020a 0x23d41ad81bb1429 0x177c4ae89ff06aa 0x133455a40978052) (w 0x25c4aa8e7b0946 0x9dc49d8065090e 0x206c01f809b0fee 0x29543b888c70216)) (q (w 0x1adc4be871f0f9e 0x114c2ee84210fa6 0x1d9c3e88abb0b9a 0x251c0a080130b0a) (w 0x218404e809f0e82 0xbc11b813b129e 0x23d2032c0290036 0x20fc0d4896f0376))) (q (q (w 0x14f44928e310a46 0x19415d80e50c72 0x10842e680550f42 0x1d9c52a8abb0d6e) (w 0x206c3e787d10fa6 0x231c4a3810b0b0a 0x253c49d8087007e 0x90411b88610282)) (q (w 0x26c3fb802f04ee 0x6c04e809f0e82 0xfe014813b0026 0x6ec0db817511e9) (w 0x264c02ac7f710c2 0x23d2032c02910c2 0x2bc0dd83890796 0x1943d08993035e))))) (q (q (q (q (w 0x90413b87f7007e 0x218400d802f0136 0xa4043893b0282 0x23bc0ff88f08037) (w 0x3a34581403f91ee 0x25e7398065909a 0x23c443b85350f91 0x393204fc02911b6)) (q (w 0x18040e08a9d035e 0x14a464988ee8153 0x239c2a2807f1632 0x28344be87bd0152) (w 0xb0c11b89a30f9a 0x2a7465088f706da 0x21340a686010382 0x2ef203fc0291056))) (q (q (w 0x25f451389870f7a 0x12445f040af8052 0x1fe03f88ca816b 0x286a066c0290fa5) (w 0x97c2f6413b8052 0x6660148a5882eb 0x6863ed81b90fad 0x6840e181bb0ff9)) (q (w 0x69638f8c8c8343 0x28920e1cd8b1295 0x78e01485430bd2 0x235a0f7ca0b11e1) (w 0x3072105c8db16d2 0x85610c82c5061a 0x198a10dc0290775 0xa433242218052)))) (q (q (q (w 0x9160148618847b 0x19da134c0290c25 0xa41db426f8052 0xa6e014861a852f) (w 0x266a157c0291325 0xa44be42db8052 0xbc6014869285bf 0x1f3217ec0290f9d)) (q (w 0xa43e843338052 0xd2e01489a8868b 0x22721a7c0291369 0xa438b43798052) (w 0xe560148c1686f7 0x5ea1ccc0291a69 0xa4509417b8052 0xe9e0148cb48747))) (q (q (w 0x32921d6c029144d 0xa451a43b58052 0xee601487c8876f 0x10fa1ddc0290c99) (w 0xa416143bf8052 0xf060148e288587 0x2a2a1ebc02914c1 0xa44c443f18052)) (q (w 0xffe0148ada87eb 0x1c32203c02910f5 0xa44c3440d8052 0x107e0148518882b) (w 0x60a213c0290be1 0xa468741838052 0x10c60148a1e885f 0x1b9a21fc0291089)))))) (q (q (q (q (q (w 0xa43b344478052 0x112e01486ba8893 0x100a0d6c0290359 0xa46bd44038052) (w 0x115e0148d82889b 0x2f8a136c02904d9 0xa4744445f8052 0x120e0148e5688d7)) (q (w 0x4021d5c0290755 0xa42e141018052 0x5660148158890f 0x55a24ac0290c5d) (w 0xa41b841578052 0xdc66fd87e48053 0x1d2a24ec7611b99 0x1aa41af833f04aa))) (q (q (w 0x1c94188830d05f6 0x21dc46d433f8d72 0x128e69684d0893f 0x12c64768e8311cd) (w 0x1ef202cc2a700b1 0x2eec06644bb85be 0x1a2263c0350a8a 0x18f411e4069862a)) (q (w 0x13a6189826c8993 0x15141b683b70685 0x16146a2415382a6 0x243c48883b7868a) (w 0x288c2e644eb92d2 0x112e1a28abb0896 0x13b646c817b11ad 0x35a227cc1d5073d)))) (q (q (q (w 0xb144bc44ff8b5e 0xb1416d45199166 0x205c46183130a37 0x14bc283452391e2) (w 0x5c443a88c88a87 0x26c429f88bd118e 0x21d22b7c8b1104e 0x15cc1e44583917a)) (q (w 0xc2c1ad83771166 0x160c46489990c92 0x209c284853f118e 0x160c2b980488b07) (w 0xa1c3d888be8093 0x2ac42ee82ef1a62 0x268c71c8ba90c76 0x231c0248df51a46))) (q (q (w 0x12628487971162 0x8dc46083b7117d 0x2ac42ee8b2d1aba 0x9fa177cad91752) (w 0x16e42a485470e5a 0x87e10f845f03fe 0x230c1538c9b19d1 0x21a445d88c1043e)) (q (w 0x16b418588c9116a 0x9fe2ee826e843f 0xa9c502862506b6 0x117c549836a88bf) (w 0x1ef411085ad043e 0x266416f830b0f5a 0x142417788c90156 0x231c0248583104e))))) (q (q (q (q (w 0x266428b88ac843f 0xbbe46380490a12 0x232428b88ad0001 0x87c45981b505de) (w 0x160c4138509118e 0x22ca10fc8490092 0x6f40df87e11622 0x12410f858a837b)) (q (w 0xad40de826c837f 0x1242af851700de 0x22c44138361075e 0x2bba10fc8c9037e) (w 0xbbc10f445f917a 0x15bc0de421f88be 0x2bbc0df8827035e 0x6f628b806f117a))) (q (q (w 0xbbe0df85730add 0x8842a3832116ad 0x2ac0b8899904de 0x142445a886906da) (w 0x1eb44638049104e 0xc86458837b0f7a 0x230c19085711191 0x1bc2888c0b0afa)) (q (w 0x22f417781bf0a2e 0xc8611b844885df 0x10d462788c10e42 0x27ac24583f90842) (w 0x22dc2ff8087112a 0xbbc2bb88af1092 0x2bbc06686b7037a 0x22c40248827117a)))) (q (q (q (w 0x12610f88b3037e 0x22520decca10fc1 0xf2463183cd053e 0xc2c28b82b5039e) (w 0xd402485091332 0xad40004035918e 0x15f40e788b31346 0x231c2b185090ae2)) (q (w 0x22f402f87e1036e 0x212402480351192 0x65c45c41bf9006 0x230404684910e92) (w 0x34fc066886b1b86 0x72457a8ca106fa 0x23242b181bf1886 0x12445e8849006a))) (q (q (w 0x209c0d88848806b 0x6fe40185630093 0x212445e81b30379 0x158c41341bd837e) (w 0x22f465041bd837a 0x6fc0248802837f 0xe6c03a86848093 0x21240dc88b31742)) (q (w 0x22f40df88030092 0x340a024c1bd035e 0x15ec1e48513026e 0xe340db839b1006) (w 0x6f40d788bd1092 0x225203ac0490fc2 0x6cc42441bd8ea6 0x1243f08075104e))))))) (q (q (q (q (q (q (w 0x200c6e687e08093 0x22f442481b10366 0x31bc0a24075904e 0x22c205dc2ab0176) (w 0x31bc4638cf302e2 0x125c27980bb0d82 0x22f428b80130afe 0x12446481af1362)) (q (w 0x6cc3f080750a7e 0x212441381b11006 0xf84279841a80eb 0x1d445388b28177) (w 0x22f46bf4075904e 0xd400941bf80ea 0x3ec09a8dc8843f 0x318a09ac03d17f2))) (q (q (w 0x6bc0dec3c9037a 0x2046dc42ab80ea 0xaac63783970336 0xe3403a81af117a) (w 0x6fc1c64081837e 0x31bc72a88948337 0x12fc20b81450557 0x6fc0cd8075035e)) (q (w 0x20423388bd12ce 0xea445e807518b6 0xbbe0408075117a 0x66c17785610235) (w 0x20603a88bd0102 0x15ec0c982ab0791 0x2040df838d035e 0x4dc0de419380ea)))) (q (q (q (w 0x6fc0d7838d0326 0x17a040c0750102 0x1d603a8137917a 0x200c3f081b71091) (w 0x368a03ac0750102 0xd8c14b4081839a 0x64e03a88b3056a 0x66e0e78d611b55)) (q (w 0x66c5fc85610739 0x1d1c1a2419b839e 0x13602689b0837b 0x11c41d38a5f02f1) (w 0x15ea052c0a51186 0x22f405288b7178a 0x375418585af0f1a 0x230c02682df0f5a))) (q (q (w 0x29409b87e0814b 0x22fc01a88c70156 0x1c842ef86f0814b 0x22c41ba836b1182) (w 0xc8c18e88950e96 0x1f8414a819d0436 0x7240e688b31006 0x1c7c55d80a5039e)) (q (w 0x22ec46482df068a 0x2a4c026884900ea 0x2b3412240a59186 0xb7c1dc878d06b6) (w 0x1f844598491052a 0x158c6158dab0af2 0x13403a88c3014a 0x108c45c40a5806a))))) (q (q (q (q (w 0x11ec0a383eb193a 0x1adc3a48b8308f2 0xabc0668109020e 0x124445b808d09a6) (w 0x158c2bc8ad71a76 0x1d445e88691176 0x4dc3f0804d1092 0x108c0af41799006)) (q (w 0x11ec02b83eb0326 0x34ec24884d308f2 0x1adc3a48b830af2 0x33408481070e3e) (w 0x22dc04682af05be 0x22d443488bb15ae 0x1f844248075117a 0x345c45840579006))) (q (q (w 0x23c51083ab02bf 0x22da0c9c07508e2 0x1d244248193185e 0x30c42214193819a) (w 0x10845b688b1189a 0x179c093419d9172 0x30bc22785cb116e 0x130c62688c10e42)) (q (w 0x14a429288b102b6 0x22d445d8b6d02ae 0x3343ae88bf00ea 0x6fe44a83451576) (w 0x10a41d5815f1181 0x30bc03a88b7011a 0x22540ce8193037e 0x2a4c42480cd0eba)))) (q (q (q (w 0x62c0c888b90fc2 0x2fe42b085530aea 0x5e446480570a7e 0x5dc45e81cf0392) (w 0x4dc45f8035009a 0x12dc61f404d814a 0x1342bd8bf90ac2 0x13601a88bd014a)) (q (w 0x1a1a02bc1c90309 0x2961c88d3f08d2 0x220a09bc04d0025 0x51c1eb415f99b2) (w 0x57e712815e82f3 0x1e943bb82f91b8d 0xc3418886e30d62 0x7cc1208b0e8327))) (q (q (w 0x4fc59a8e0c833b 0x6418141bf89e6 0xeac4244019860a 0x2a155c8b11172) (w 0x2f6a177c32d065e 0x6c441a42f99422 0x156c2af8e9d1022 0xc0e2b181af1662)) (q (w 0x215c59884b9187d 0xc0c0d7855f0056 0x159406143038ac6 0x30e0e08303035e) (w 0x277401581b30fd9 0x27ea061c0c305fe 0x21bc0a783d706b6 0x7f40fd891b1b4a)))))) (q (q (q (q (q (w 0x6bc2a880411942 0xbfc0da82730092 0x1dbc01583030ede 0xb42020c0c30606) (w 0x295417e404985ca 0xb9618a82968187 0x23da181c03f11e9 0x2b7a186ca2915e2)) (q (w 0x34e445e43118976 0xcbe2a889e48647 0xc544088b5f11d5 0x37544c587430616) (w 0x23f443c858d0bd2 0x1f1c42b438d9276 0x338c1bb8a31106a 0xa1c0fd81f703fa))) (q (q (w 0x32ec6bc84bd15f6 0xd6c4bb838d1266 0x2f0c324826105fa 0x4c45e8c6d0246) (w 0x224c49d859b07be 0x14fc0fe81fb03ee 0x23ac35a857a871b 0x262c18a831b0a12)) (q (w 0xbf44bb8c6d1baa 0x7ec0fb81fd1786 0xe4645e838d1276 0x174c2108e1308f1) (w 0x7dc0fd890d0b2e 0xe6e1a2874703fa 0x10ac48d8e13032d 0x24bc2c283a30982)))) (q (q (q (w 0x2f0c1a287470736 0x1244486801318da 0x24cc31184bd174a 0x7dc0fe838d0722) (w 0x166c2cc83e303f6 0x2ca442b41979bea 0xf7c17f8333141a 0xc8c48d89e50a7e)) (q (w 0xe364978197065e 0x23ac129834d1a3d 0xa54587828300c6 0x2dd414d87ed050e) (w 0x162c5c784910aea 0x13fc5b4820107d2 0x7f463685850b5e 0xf941f181fb03ee))) (q (q (w 0x166c2ce86831276 0x292417e877113ca 0x24345d28933068a 0xcbc191892f071a) (w 0x2b446a4063832e 0x175c2108237139e 0x165c0fe80630ba6 0xd6c1ef82ff03ee)) (q (w 0x14fc2cd859d0d06 0x65c197891b13ca 0xeda031c0130646 0x124413440ad8bbe) (w 0x7de2a98d42832f 0x12d20fdc0631941 0x28a446541fd97ee 0x25a455e42ff861a))))) (q (q (q (q (w 0x3f4244430d88e2 0x3f603184cb02e6 0x6242bf84e502e5 0x1df2191c06303aa) (w 0x2132197c47112d2 0x36342c5438d877e 0x5944e683cd18be 0xe4603181c700c2)) (q (w 0xe6e1c289cd1909 0x6541c983970016 0x18c2898079038e 0x45409681330722) (w 0x8ac1e640798006 0xc08a8131038e 0x4ce0318bf0825b 0x454098812d164a))) (q (q (w 0x1dc177412d8006 0x4540e3812d028a 0x1de03180790006 0xa64096c7270b15) (w 0x4b2098c1c7078a 0xf14098800b053e 0x1dc07c812b038e 0x2e0318003022a)) (q (w 0xc08a81c70735 0x2bfa005c00b0266 0xbbc0a282250456 0x71c1cb8133031a) (w 0x5944e6806700c2 0xbbc592407780c6 0x1f1403182810532 0x1840b2806700ee)))) (q (q (q (w 0xc08a80790016 0x17e031805e8017 0x276a030c06307cd 0x18c4ec407780c6) (w 0x3e603189dc80f3 0x2ad208ac0630a25 0x18c0b9412b80c6 0x4c60318aee825b)) (q (w 0x32099c06314e1 0x18c003400d80c6 0x5160318b06800f 0x323a0b9c063172d) (w 0x18c63b418d80c6 0x8960318b4a832b 0x125a115c063198d 0x18c69d439180c6))) (q (q (w 0xe7603189d68737 0x344a1d3c06319f9 0x18c66643a980c6 0xf7e0318d8c878b) (w 0x35fa1f1c0631b99 0x18c57043e580c6 0x108e03187a087cf 0xb9a21ac0631395)) (q (w 0x18c11a42e780c6 0x4a60318128846b 0x47a221c06315d5 0x18c5fc411f80c6) (w 0x119e031878488bf 0x30da234c06316f5 0x18c62d447b80c6 0x125e031899e8913)))))))) (q (q (q (q (q (q (q (w 0x264225ac063187d 0x18c11444bb80c6 0x106e031841a8453 0x3792252c0630949) (w 0x18c6fb44d380c6 0x144e0318af48a23 0x2aca292c0631bcd 0x18c749454780c6)) (q (w 0x35e03180d68ac3 0x358a2b7c0630b21 0x18c6b5457180c6 0x15d60318b788ae7) (w 0x1022116c0630459 0x18c6e2440980c6 0x160e031871a8aef 0x6221bec06306f9))) (q (q (w 0x18c220418980c6 0x1ee031807a8883 0x11b2290c0630a41 0x18c092446d80c6) (w 0x143e031850e824b 0x1272133c06304cd 0x18c231449d80c6 0xa36031828c88c7)) (q (w 0x2ea08dc0630235 0x18c09a40bb80c6 0x2060318080826b 0x98a0cdc0630335) (w 0x18c177426380c6 0x18e0318aec85df 0xa9c1e5838700b1 0xa1c1ad846880b3)))) (q (q (q (w 0x162618a821b05ca 0xf4e1e983d51559 0xf4a0dec1bd08ed 0xf4e00980c38186) (w 0x1f9c21381bb109d 0xa1c15382a911c6 0x9245e880170c52 0xf4e54983d3119a)) (q (w 0x23322c6c1bb084d 0x6f447c40c38186 0xf3c5e886210466 0x6f62488a9307a2) (w 0x226c00983d30186 0x2c5c0de86288187 0xc5448341bd8492 0x6f415388e30467))) (q (q (w 0x23ea0dec0c31136 0x2a2433e85c51b3e 0x24240e38237105a 0x377431483cd162e) (w 0x241c18a88e3054e 0x2334061830b07a2 0x23e425688f9037a 0x202418d8906837b)) (q (w 0x11f20dec0c3037a 0x1dc43a385ab1aea 0xf441e782fd068a 0x238c15383d387aa) (w 0x30c47f81bd0466 0xf4a061cd391136 0x6f615388ff1a72 0x169423b87050b95))))) (q (q (q (q (w 0xd143b887471576 0xf541e883cf05fa 0x240447f81bd1346 0x12b431141bd8186) (w 0xbf43b885a50b5a 0x2aec2e585dd079e 0x24041ea8969068a 0x23e41e888ff0186)) (q (w 0x241a061c89b037a 0xf3c47f81bd96d2 0x1dc417e423387aa 0x1dc40de42338466) (w 0x240c1ea83cf05fa 0x23fc23889690186 0x240c3cb8232837b 0x349a119c8cd0186))) (q (q (w 0x804043860f132e 0x16942d5847d08ee 0xd143b887471576 0xf541e883cf05fa) (w 0x30c48188ff1136 0x34e411981bd11f2 0x1544601839a8187 0xd8473041bd87ba)) (q (w 0x30e06188b48467 0x12ac10d8d510355 0x85c10343cf8e4a 0x15f424484be842f) (w 0x2c140fd8077014a 0x56c0d440778ac6 0xe2468a40a58122 0x268c571844882b7)))) (q (q (q (w 0xa542c643898b8e 0x18e41f48a5287a3 0x25b410d43d38b4a 0xdac2c543d58352) (w 0x14ec628816c88ef 0x138627082d282db 0x2fc67d8c1b08cd 0x17c0d0458d8492)) (q (w 0x133460f45918c02 0x90e0f982428b27 0x201c3f281b71099 0x2c4409841a18342) (w 0x6dc02f87f88b2f 0x8822ccc8631c82 0x8862da85a50802 0x28445d682410871))) (q (q (w 0x1d122cdcdf5070e 0x16f42cd8d49018e 0x34e41c380351526 0x27344fe8a111bea) (w 0x1e345268d92818f 0xa1c596829b046e 0x303469882931a1a 0x16bc2cd8cd50e42)) (q (w 0x25a4549817f0b7a 0x348c6fa83871422 0x31c6c280ff1a72 0x4c4e689fd0282) (w 0x3fe3df8bcc818f 0x268a0a0cbeb13d1 0x5fe06680c7818e 0x31c178459b8d6e)))))) (q (q (q (q (q (w 0x167606382de85e3 0xc8207fc0ff0ae9 0x31c0098c670b0a 0xc144f381a68643) (w 0x31c6724575818e 0x1e44117813e8b3f 0x8be07885170392 0x38cc0d981fb0fe5)) (q (w 0x9b22d5c83b10ba 0x16d606388f1093e 0x95410c8e0f0bfd 0x16d404f86b70582) (w 0x3341a783ad0586 0x236c42e8931110a 0x23c429a849f1076 0x255204fc0c70186))) (q (q (w 0x1aa410180830632 0x17fc08780510d42 0xd944ab85ab069e 0x1adc4e4836906da) (w 0x33417e83ad085e 0x24c444280c9058a 0x5a446d885d028e 0x230c4a181631076)) (q (w 0x58e00980c70186 0x38cc0d9849d0fe5 0xb6a1b2c83b10ba 0x42c42e442f818e) (w 0x141c1fd8411102e 0x2c3473e83050262 0x230c0b18005075e 0x39741e44411818e)))) (q (q (q (w 0x272420888f11226 0x31c06682fd0d6e 0xaec02482d105c6 0x1400481e701b2) (w 0x1a0c36e42e381ca 0x10842e585dd0092 0x161455d879d0a7a 0xaec4a183450666)) (q (w 0xb8c648894b0026 0x12606380e502c6 0x252c21083211285 0x16fc27b877685c7) (w 0xd1432486b7130a 0x8044a18585019a 0x9f441d8365010e 0xd6c1a483850502))) (q (q (w 0x3864108829f05c6 0x255c5a18c2d10ba 0x2c344428603147e 0x14f44618ab90a7e) (w 0x32444a58049059e 0x30c00980e502c6 0xe941d04321818e 0x27b440b841b0322)) (q (w 0x2cdc5608cf1010e 0x386442e88f11186 0x1a40fb883a8323 0x31c55c853f0026) (w 0x7de0fb836480d3 0x1a0c4aa806912ad 0x36415d81910692 0x180c16788c31572))))) (q (q (q (q (w 0x58c0fb8b0d1922 0x23c4002800903ce 0x1a607280490642 0x7cc3c7824101bd) (w 0x31c2c5804900d2 0x31c16f81a480d3 0x296c46181f7062a 0x3660b189550012)) (q (w 0x11dc5fe8beb147d 0x14f454980d911e2 0x394004806914b6 0x366063804902c6) (w 0xcca06fccb9013d 0x39f428d4191818e 0x4c08280c711b6 0x42c0dc8700834b))) (q (q (w 0x12417482d083e7 0x205c18981f28093 0x23c40d280e701e2 0x12442e88db0026) (w 0x58c2678e6f12ae 0x236c28d8012834b 0x39c07888170216 0x21740b184cf0092)) (q (w 0xc6c4aa41f3818e 0x3c440b81f305a3 0x124267816301ce 0xb46168881683e7) (w 0x71c59287530b05 0x6945a1830b05a2 0x4c0f981050a36 0x17fa0d2c0c711b6)))) (q (q (q (w 0xd2c35b82370096 0x236c16280c7019a 0x6941b28cb91076 0x2d0c009800510ba) (w 0x133c0fb404b9186 0xbcc17141a58096 0x14f455c8c9100d2 0x71e0258163099e)) (q (w 0xd6c29f864912a9 0x255c00984cf1572 0x58c0e3835513fe 0x9b20e3c0c70096) (w 0x31c0e388f1034a 0x58c1aa835b1cfa 0x337a0d2c1c70096 0x2ae40d28069059e))) (q (q (w 0x2c72025c4cf0096 0x13a2034ceb109e2 0x278452d41a5818e 0x58c02580090b16) (w 0x3620e3c4cf018e 0x124034c1c700d2 0x3662c2894a8093 0xc2c0e58dbd0b15)) (q (w 0xb6c291883b0fe6 0x205c0858a2f0042 0xb1406686b710ba 0x7420e3c0c71186) (w 0xeb43f9858b06b6 0xd9465c80df1706 0xb140e38e9101e2 0x32406686b71186))))))) (q (q (q (q (q (q (w 0x236c025891302c6 0x12442e801300d2 0x117a024c0c7099e 0xd6c0d2404b8a3a) (w 0x12c1be40698372 0x15ec2ae812c8097 0x72402580cd8afe 0xf6c20b84b48097)) (q (w 0x4443c8822f008a 0x140e483e50a2e 0x3c60cc8912808b 0x4c408f857d0942) (w 0x3c208fc0c7036e 0x230c1cf811f019a 0x11440b87f3036e 0x3c602f80c710ba))) (q (q (w 0xc4c16d8069179d 0xb142ba4069818e 0x1a208fc8db1932 0x23c4189811f02c2) (w 0x3c40d78817039e 0x254c4618045073e 0xd3a022c04910ba 0x217402480451bfa)) (q (w 0x29c46d4069818e 0x162c152840912aa 0x23c43f981fb12ae 0x6bc29a8e330366) (w 0x11441d892100d2 0x1a6063804910ba 0xf8c2228a9312bd 0x131c4a581fb0012)))) (q (q (q (w 0x20ec49081fb12ae 0xe7c02480451bfa 0x3c6489885d00d2 0x1fcc0d9808f088d) (w 0x20ec490891301e2 0x31c42e8049008a 0x27c0438b6a81e3 0x3241128b43088e)) (q (w 0x3c40248dfd1242 0x6cc0028069073e 0x31c022883b10ba 0x47e0538954813f) (w 0xfa40bd83010db9 0xccc043879d14ae 0x236c1b5894b088e 0x250c4908957023e))) (q (q (w 0x5ea08fc0c71526 0x295c1f489551c7e 0x23c44a58447010e 0x2d0c08f8225013e) (w 0x20ec49087f30366 0x3c44a18049008a 0x21740348009073e 0x74c6d04045818e)) (q (w 0xe7c28b80f1008a 0x230c022c85d00d2 0x12d42af857c80d3 0x1a60348952813f) (w 0xd3a078c2990485 0x31c10d411f818e 0x6e6063874a82c7 0x6aa0d3c0c7034d))))) (q (q (q (q (w 0x31c0d441ab818e 0x71e06383048353 0xa5a0e5c0c7060d 0x31c18441d1818e) (w 0x7de06382ae83e7 0x266210dc0c712e1 0x31c17e4243818e 0xa660638344852f)) (q (w 0x1aba157c0c30d59 0x30c4fc42d18186 0xb7e061873285b7 0x1a92171c0c30d41) (w 0x31c5c142e98186 0xade06182b685e7 0x2e6217ec0c3177d 0x30c5b34301818e))) (q (q (w 0xc1e0618cc0860b 0x2b22038c0c300e1 0x31c1cc43098186 0xcce06389948643) (w 0xe8a0bdc0c702f5 0x30c4474345818e 0xd3e063898a8697 0xee21b2c0c70c91)) (q (w 0x30c6d8437d818e 0x55606181548733 0xb321d0c0c71495 0x30c6f742cd8186) (w 0x66606381988747 0x29b21dcc0c707b1 0x31c1fa43d9818e 0x6063800087b7)))) (q (q (q (w 0x10521fac0c7080d 0x31c20f4407818e 0x10560638afc8823 0x2cba20dc0c70f05) (w 0x31c213441f818e 0x1b6061806c884f 0x10c211dc0c30475 0x31c09c44318186)) (q (w 0x31c061819e8273 0x48e0638122833f 0x77e06180c703bd 0x2eba223c0c7088d) (w 0x30c2494477818e 0x112606384488927 0x252274c0c7115d 0x31c6d640958186))) (q (q (w 0x3a606380e889e3 0x1d0a136c0c704d9 0x31c22e44f78186 0x120e063848288bb) (w 0x1f7a1d5c0c70755 0x31c5d9451d818e 0x14d60638e308a47 0x161a080c0c70201)) (q (w 0x31c104455d818e 0x56606181588413 0x125215ec0c30579 0x31c0ab4495818e) (w 0x2be06380ae82af 0x4ea0f1c0c703c5 0x31c19f413b818e 0x30c0638126867f)))))) (q (q (q (q (q (w 0xa606380288187 0xfa010c0c70041 0x31c0ff403f818e 0x7fe06382e4824f) (w 0xaaa056c0c70159 0x31c0b842ab818e 0xb96063851a82e3 0xeda188c0c70621)) (q (w 0x31c22543b7818e 0x13b606384ec8897 0x62181c0c70605 0x31c2c44019818e) (w 0xf3e06383ce8a37 0xf42052c0c70149 0x31c1ea43d1818e 0xf5666d8b42818f))) (q (q (w 0x10a005c0090015 0x29ec62a404380c6 0x157e1c38a6480c7 0x17fa208c3350821) (w 0x15d6465882b0b36 0x313a2c1c14d0585 0x19e04e800300ce 0xdf40e882951bf5)) (q (w 0x6322c3c2f10e4a 0x2d0c04e843d00ce 0x19c6b98e3c80cf 0x276628806703d2) (w 0x224449e843112a1 0x26604c8b4283d3 0x2d0a21ec2a51685 0x96c1834589957e)))) (q (q (q (w 0x162e2148d930b96 0x16ae6b489850531 0x2d0a124c2491685 0x51c08f45b5954a) (w 0x91e1238b428b73 0x16f62bd839d0afd 0x2d0a2e1cdf11685 0x174611b85cf850a)) (q (w 0x174e256862110fd 0x30ea2ecc5511799 0xbec08f45ef885a 0x29540c942fb875a) (w 0x109c2c2835f130a 0x1a441be8299052e 0x2214498894b1462 0x17d602889608be3))) (q (q (w 0x17de48b831b1015 0x2722fec2e30d51 0x30f204ecb590876 0xa5a1c9c3970726) (w 0x1ee46e0439792ee 0x51c0d44605854a 0x16862d086348c0f 0x74204ac0530129)) (q (w 0xb86327831d05c2 0xfb604983ed08f9 0x11f6473815d1195 0x68a307c229166d) (w 0xc6c1ed46118566 0x6b608281ac8c27 0x145406b82b10831 0x12b44df81730a96))))) (q (q (q (q (w 0xac6104801281af 0x68a053c0a70411 0x38ca20cc05f054a 0x8c411189af0562) (w 0x8c67981b11c2e 0xa9403785990832 0x37040d78ced05d6 0x3e42bd402380be)) (q (w 0x27c25984b90262 0x1faa011c1af0046 0x29140a3815d0976 0x9f41418237010e) (w 0x88c1c287e306b6 0x6c61c9829f079a 0x12443f785af0275 0xbb43fb8d03096a))) (q (q (w 0xa7c1538c3d0fe6 0x6c41e583c9050e 0x27bc03a81b70216 0x8c598806f035e) (w 0x158c1cb84868277 0xbb4681805d0026 0xa9c1858cd110ba 0x27bc1e583c9053e)) (q (w 0x90c08e82e480bb 0xf3402a830b0026 0x27146a7884b053e 0x2cc409d805d070a) (w 0x1d41d781af0046 0xac588402380de 0xaa02ac5150262 0x15602a857b0e22)))) (q (q (q (w 0x2d0a02ec5970af5 0x79429140238046 0x44c00581cb0146 0xc2c3848507020a) (w 0x1e4450e82f10946 0x122422f840b082e 0x15ec2a9857f0336 0x82441d400b8a2e)) (q (w 0x373c307411d9082 0xd943f1813b86b6 0x6cc3fb87f902e2 0x4ec42541b1835e) (w 0x2184431817106ca 0x10429f811d0362 0x8c00585170af6 0x396209dc1af00ea))) (q (q (w 0x2e20b8c00305de 0xd9a05cc3fb0256 0x5c405c85470226 0x2b9435f85c5055a) (w 0x139406b8bd70056 0x2c09d813309e6 0x145c2bd857f00ea 0x2e600981af0046)) (q (w 0x298a09dccf3092d 0x370467682a504ca 0x127462e813b1686 0x4c2bd80410277) (w 0x6bc01185170172 0x8e01180b907ca 0x2d0a020c22b1685 0x138c26840b984fa))))))))) (q (q (q (q (q (q (q (q (w 0x6c60d7857e82e3 0x17c0d041b38a2e 0x6cc104c601036f 0x117c2bd41b38046) (w 0x6bc0d081c10a2e 0x8ae0d984170046 0xe4132c05f0c01 0x2172115c0230456)) (q (w 0x35545a1427d890e 0xac60118208855b 0x154c22f84d10161 0x4f400280fb0af6) (w 0x6bc15885170226 0x40c2bd40b18456 0x145c0e2813d0162 0x140d782b10226))) (q (q (w 0xa845a140b18456 0x154c0d7818481f7 0x2a2081c023036e 0x122a054c1030046) (w 0x8c1324103894a 0x4f673483d68227 0x4f441481b51095 0x4c03f82ff00ea)) (q (w 0x8c08981fb00be 0x32c4ae407f8152 0x11602287388197 0x4443c8822f1a99) (w 0x44e28b80b1035e 0x1c7400781bb13a9 0x6bc57284be801f 0x5c428341858a2e)))) (q (q (q (w 0x6bc0c2840b082e 0xecc17241718a2e 0x5c4082801307ae 0xf0c0dd87e302ba) (w 0x70408984890152 0x5c6011807f0342 0x21820c2c72505e1 0x158c1fe886300da)) (q (w 0x2b942bd84bf0a7e 0x5c442a88431096 0x12243e18517035e 0x8c03f81a10382) (w 0x102c0d6850680db 0x351c57284bf09a2 0x213423e87e5011e 0x145c05481af00da))) (q (q (w 0x6840e081130912 0x1d4011807f0eea 0x68402581c080db 0x1b6011806d095e) (w 0x8c0d789410341 0x145c03681b080eb 0x1b4011807504ca 0x1d635882de80db)) (q (w 0x150a03fc0bf1685 0x36842bd80a987f6 0x1b405881af14d6 0x3cc0e2813f007a) (w 0x2c40d781f10222 0x63c39d403d8a2e 0x2fe0f282d31802 0x2fc08880bb0721))))) (q (q (q (q (w 0x15ec2bf83310056 0x2c401181af0ede 0x5c601e851700da 0x2fc0888e0d0721) (w 0x1dbc2bd857f0056 0xf403680b10046 0x6bc28b81710076 0x3c089857e807b)) (q (w 0x6bc28b803d0382 0x8c10480b10046 0x8c08b8208801f 0x10841268036807b) (w 0x1d7426385291152 0x110c473817f029e 0x6cc25784b911ca 0x20ac47b806d0a7e))) (q (q (w 0x17c426800f03f6 0xf8c011803d00b6 0xde011803d00b6 0x2600482471801) (w 0xdc0e0803d82ca 0xde011806d001e 0x164403b81fb0381 0xdc0368023035e)) (q (w 0xac0da811c80ef 0x4c0e0847f0ede 0xdc2c885170af6 0xf403b81af0046) (w 0x8fa007c00f00da 0x24c1824023855e 0x21c73381f2806f 0xf617881f70e12)))) (q (q (q (w 0x2d0a036ccfb1685 0xd8c0d240778482 0x2fe6268b428163 0x2d0a088ccb11685) (w 0xa045a141138b1a 0x53e5028b42822f 0x2d0a0b2cb0f1685 0xec410a41719a2e)) (q (w 0x68620f87e2831f 0x6720adc16102b5 0x63c2b64161853a 0x1c3c2ce871f0d22) (w 0xd8c1df419d8322 0x74414a8370834b 0x1bac00c41ad8372 0x6960d288628363))) (q (q (w 0xb8a0d9c50907b5 0x230416d842902ae 0x5fc35b80a51176 0x6de02f87e2836b) (w 0x231c10281fb073d 0x7060fd87e28377 0x10520e2c461171d 0x8260fd839f00be)) (q (w 0x209a02bc56300ad 0x158c62c4215809a 0x148427381948457 0x155c234879300c2) (w 0xd7414881b0832b 0x24c0cf422f86be 0x7dc14582910122 0x7ec3ec409183be)))))) (q (q (q (q (q (w 0x8fe16383a2833f 0x14ec0b68c191d0d 0x10ec2a880790aee 0xbfc38a424180ce) (w 0x14fc2a98551136e 0x8bc0ff424d8a3e 0xd8417d8182845f 0x60e2ce871f029a)) (q (w 0x47a132c10f0355 0xb4201bc1f7006e 0xde01b810f021a 0x233a140c5510a21) (w 0x7dc08f886d047e 0x8fe0bb82e5085e 0x10c214ec08d0bfd 0x22ec43482d7019e))) (q (q (w 0x5340c18233133a 0x9b41be8de90432 0x1ae40bf86b705fe 0xc5406542a185e2) (w 0x112c27540cb9cfa 0xb1e1b085828563 0x8ea0c2c1850a35 0x5422485cb02ae)) (q (w 0x2db422d83ff0756 0x36cc5a141578b96 0x534738853a8477 0x130402742d1828e) (w 0xb962c283d2809f 0xb145188315045d 0x250c494887d117e 0xa5c4e4859d0e3e)))) (q (q (q (w 0x5560aa86a8845f 0xbb611c85e70b99 0x15e4102874f122d 0x20fc2b18c2b15ae) (w 0x10840bf82c70e92 0x2ec42ea8237028a 0x51654985f31542 0xcdc2e686690891)) (q (w 0x1ac43c487a91b8e 0xa5c52a835d06be 0x5741d2892485df 0xb241608431028e) (w 0x24e41a286350982 0xbee14b8a55111a 0x8e611c825f0b99 0x1ddc66c84730b7d))) (q (q (w 0xb7411c86b11686 0xbbc1be828705f6 0x183444689390dca 0x1dc44a3894f0b0a) (w 0x237c4ae8145052e 0xcc610985aa860b 0x9b421382ef043a 0x1dec182821d8b0a)) (q (w 0x18340a2894f0dd2 0x237c4a3888d1272 0x4c42bc414592ba 0x17742fc82450922) (w 0xec441f85630d0e 0x91646f835b06c2 0x9141be818f118d 0x16743c688df1272))))) (q (q (q (q (w 0x63e2e382f10d72 0x10fc3fb805f107d 0x1c7c46f818f07a2 0x14c157418f8b3a) (w 0x47c0d48449002a 0x371c1648339066e 0xd7c35881eb0f52 0x29540bf86b706ba)) (q (w 0xb444924245852e 0x10c419e85270842 0xb84164863109be 0x7ec3d4881b1b8e) (w 0xa5416e87f71842 0x1b94122837d05f6 0x1c7c4ae888d1272 0x1dc40bf875d0b3a))) (q (q (w 0xb462c2829714aa 0x9b421382910489 0x63c4a7858505a2 0x5144aa86e90ef6) (w 0x22344a388df12ba 0x146c45841459272 0x204a0c7c59d0e3e 0x1112122c8370912)) (q (w 0x6f425b8be5091a 0x11a44c7868704ee 0x5220dec24b0be6 0xa1c0a38ddd032a) (w 0x8dc2f9837d0586 0x63c0de835b1542 0x2a4c1278aa11376 0x63e04481a88293)))) (q (q (q (w 0x4240838159055e 0x7ac35486f9057a 0x1fe4284808082b3 0x16dc14783db0497) (w 0x2074193842702b2 0xbfc1ae835f0912 0x224449e88e10c1a 0x5fc35b859d0e3e)) (q (w 0xb1c028889e857b 0x2074244884109e2 0xdf418f8327064a 0x5fc35b82bd04da) (w 0x1b42168c93d11c2 0xb444a442dd873e 0x5260a285c70292 0x15442aa81150735))) (q (q (w 0xbcc28e81470aae 0x712168c489011e 0x2b5c3b980f907e6 0x7e256801f022a) (w 0x7ec3f182d1119e 0x94a08ac17f0d6e 0x6642068cb713ee 0x308c1cf8a190df2)) (q (w 0x1834414836f1162 0x1dc40bf86b705e2 0x201443688d3052e 0x716724842704ba) (w 0xe7c1bf82d9085d 0x7140bb88b11846 0x234c14b877119b2 0x97437f88d710da))))))) (q (q (q (q (q (q (w 0xd6c08a8e49084e 0x29cc13641159686 0x4560a48145022a 0x1f64168801f105d) (w 0x16c00fc48903f6 0xd6c193817f0d6e 0x16dc198417786c2 0x208441987fb02b2)) (q (w 0xb7409b8839106e 0x1adc2ce871f0c1a 0x109c14b89c902fe 0x5dc0bf86b7003e) (w 0xd6c1b0835d06be 0x7e08a8149028a 0x37a41638b3f0bfd 0x2d0c143817f0d6e))) (q (q (w 0x7fc09b826d06fa 0x167438f8115003e 0xb240f4401f828a 0x1224420814d0466) (w 0xc7c1938325103a 0xbc435c82bd04da 0x52400f88e11292 0x98422c401f828a)) (q (w 0xc941d88ca70536 0x25208ac5af063e 0x42408385fb0926 0x147429f880504d2) (w 0x7ec61585dd0836 0x1ac43418b0b0d0a 0x190431f85090fc6 0xf4414582910c76)))) (q (q (q (w 0x45421383c107b2 0x16743d6878d06b6 0x21b4469817f0d6e 0x51400f88db0b5e) (w 0x70204ac5c711ae 0x9b41be8e49052a 0x329c2f184548213 0xc5418f83250762)) (q (w 0x21b4469859d0f1a 0x82410341498212 0x1b7c58586ed11a2 0xa4431d86410fc6) (w 0x109c1e083d10516 0x13fc105801d0292 0xd6c04a88d90dfe 0x21b446b88db0212))) (q (q (w 0x1eb400f814511a6 0x1dc40bf86b70b3a 0x4544094095852e 0xc9c40b880f0ffe) (w 0x144c0e481508213 0x4520bbc8370293 0x52424f88211066 0x4262e3810902ee)) (q (w 0x5de1e8805f0fdd 0x5620e0c943106e 0x221449888170b6e 0x1a1431d8dd5047a) (w 0xb740e088270ac6 0x1adc2ce87ad0e3e 0xd6c14b89c902fe 0x109c1af835d06c2))))) (q (q (q (q (w 0x127c1e8819e8383 0x7246298000838b 0x4240e081c50ac6 0x62ce878d06c2) (w 0x1adc16385f50bfd 0x17740cb410982fe 0x7345ef857d032f 0x42435985631856)) (q (w 0x16bc14a828b0fae 0x1e3440b880f1026 0xc94193831f0b3a 0x20ec14a819e8213) (w 0x541648022833f 0x8cc0ee825500a2 0x1adc163899d0bfe 0x8e17886b902fe))) (q (q (w 0x4240118149033d 0x171c000826d06fa 0x604a801f028a 0x2da4084c01d1b01) (w 0x161427f81498dbe 0x28ac41c88211066 0xc5414b8771093e 0xc9c02d8057064a)) (q (w 0x7061af835d06c2 0x161436f81090b49 0x20cc2d7829109fe 0x127c51588391042) (w 0x1ee0e6807a8213 0x1ec3f9828f02b1 0x7a64428931102e 0x1a2a03dc07b0fdd)))) (q (q (q (w 0x142431d8579032e 0x1ec2d783d91baa 0x4242b181e907a2 0x1eb43c6871f05ba) (w 0x27240bf86b70b3a 0xd841ad82970ee2 0x704213835f06ba 0x1ec02b81c480f7)) (q (w 0x52203dc3610382 0x204c2c284ff0472 0x205440b880f0ffe 0x80427f89288213) (w 0x2d0c13d80df0862 0x77411b80870592 0xb1c2ff82330046 0x5fc35b819f029a))) (q (q (w 0xbc435c82970ee2 0xa1c1368325063e 0xc94084805706fa 0xdf40ff831f064e) (w 0x254000807b04da 0x167438f801f028a 0x1ba43bd82970ee2 0xee41e8824a8003)) (q (w 0x16743c682ff022a 0x255c448893d1292 0xf9408e40578b8e 0xa54011881d0ff2) (w 0x15c136837d064e 0x255c47081450b8e 0x115202bc01f0002 0x224449e8315064a)))))) (q (q (q (q (q (w 0x23841af835d003a 0x113c2f0826880f7 0x137420082de812b 0x109c1dc8dd51842) (w 0x16743d6835d00f6 0x13fc448893d11c2 0x25244a8858516d2 0x1ee4ab82970ee2)) (q (w 0xc7c192828b08a9 0x1ec136837d03fe 0x13fc5b4801d012a 0x1c2c02b89510b0a) (w 0x252449e889112ae 0x1e343b8877b0002 0x167414b86e90e3e 0x562000c01f028a))) (q (q (w 0x1adc0ae834304aa 0xd8c17886b902fe 0xe542b686910432 0x56200fc59d0e3e) (w 0x154c6ef87f70512 0x206c1ca801f124a 0x864011883f0912 0x223446f86910ada)) (q (w 0x167438f860d1272 0x11e200fc17f0d6e 0x1774047812308a2 0x18943f18491119e) (w 0xc2404086290cba 0xa1c284850b0b5a 0x90c11e82ff06ea 0x3924402826d084e)))) (q (q (q (w 0x5fc3a487ad0cd6 0x167438f83010c7a 0x15e46b886d0002 0x9bc192854902e9) (w 0x20a4136837d06ca 0x21b402b848905fe 0x18f43de860d0cd6 0x1c7c2e3801f0602)) (q (w 0x259202bc0010b3a 0x91431285ed0b5a 0xc9c2ee825f08b6 0x9bc14382190046) (w 0xd8c348856d06ca 0x7c31e830100ae 0xa5c38f87bd0ee2 0x171c30680010b3a))) (q (q (w 0x86418e8158803f 0x1ee24482a080af 0x1dec11c80571036 0x1ba413686b70e3e) (w 0x1a440bf837b0b0a 0x251c46f894f06c6 0x43358939111a 0x1b8a02bc01f0c1a)) (q (w 0xbfc37e826f0bce 0xc5419284890596 0x21b4469866b1c92 0x17945fa81228103) (w 0x8f41ba84d50612 0x354040826d0486 0x29543bd83010c6a 0xd1438f87ad0f7a))))) (q (q (q (q (w 0x1bfc2ce82970dd2 0x18f443688d711b2 0x1ec44085ec8103 0x9bc22d825f00b6) (w 0x1ef410c831f064e 0x1674348826d06ca 0xd8c31e860d0cd6 0x400f80570102)) (q (w 0x171c0ce88c6803f 0x169202bc8df1272 0x190c16f85b10806 0xc4423b802917ea) (w 0x15c4a785df0b0a 0x29244c28abb0432 0xd8c519869104da 0x22344a388df12aa))) (q (q (w 0x29cc11e40299272 0x236c2ce85af0f5a 0x47202bc63d11ae 0xc543358023026e) (w 0x1a44014836304da 0x88426b89828047 0x177c4a18585068a 0x9bc22d825f0046)) (q (w 0x1ef43b88219063e 0x1a4413683650f5a 0xd8c31e859d052e 0x400f802900ae) (w 0x51c29d847c8003 0x6541518ce2803f 0xb0c0a3847d0bb2 0x26ec11b81bd06b6)))) (q (q (q (w 0x2a4c1278aa11cee 0x26dc34340239196 0x11f42a8801e8053 0x33c1608430803f) (w 0xe9202bc11f075a 0x51c23e801f009e 0x8e0008022809f 0x1554415855913d1)) (q (w 0x232c0a3847d029a 0x2c2c22e88e480f7 0x25e4043863b080a 0x108419d83370352) (w 0x1adc47685cb076e 0x2b8c374877b02fe 0x23da040c35b11de 0x101425840298052))) (q (q (w 0x147c0ab84210b92 0x1ec0d480870052 0x232c1ad80810bba 0x5fc3ae86b70c1a) (w 0x23bc57186e90ef6 0x1ee00088f70046 0xa5c52a804f1195 0x16aa027c6e90ef6)) (q (w 0x8dc04385b718ea 0xb0c0d480571686 0x2b8c477807b009e 0x21c40bf86b70046) (w 0x23b447a88cb11d2 0x239a011c00111ee 0x123458480870756 0x1f940e6857480f7)))))))) (q (q (q (q (q (q (w 0x239424c8475013e 0x23dc46583e900f6 0x1244000802311e2 0x2061418b4280f7) (w 0x5fc35b81a9010e 0x239206fc201050e 0x20ac21d8b9f15ba 0x37c23e814d003e)) (q (w 0x9a4248807b0b52 0x23c42d788cb194e 0x16743c688ed11ea 0x23dc01182970ee2) (w 0x139c4f4401f8002 0x11f41d285510d02 0x2e1439e407b828e 0xff4261805308a6))) (q (q (w 0x14fc139840716da 0x23a443880290d0e 0x17740bf875d11ee 0xb0c11b85d680a7) (w 0x6a400a805306b6 0x7c2ee807b023e 0x23dc4658a930b8e 0x7e000817f0d6e)) (q (w 0x14e0438c330711 0x329c1db82870475 0x135c1cf81b480f7 0x2b541f58d4103f6) (w 0x1d7443888e50ad6 0x1e34374877b012a 0x16bc2d3801d0b3a 0x5fc14b877111da)))) (q (q (q (w 0x2b8c477804f023e 0x1744029401d91ce 0x6a404383e9003a 0x8040bf86b7009e) (w 0xa5c3b885af0b4e 0x7647788ed15c6 0x18ec02b86e50479 0x1544014868106b6)) (q (w 0x1ec2ee801d0a3e 0x80402781a9010e 0x2b8c47781ef0b4e 0x1eb435b8771003e) (w 0x5fc14b85af0f1a 0x23dc01188f10b3a 0x23d446588e910e2 0x83a00ec00111da))) (q (q (w 0x48c137853f0672 0x29a200fc1470c7a 0x239404784790922 0x17743f284210876) (w 0x20ac00f8ddf0a76 0x51c23e814d049a 0x16743de88f51196 0xa5c52a817f0e92)) (q (w 0x12241cf88b28047 0x232c47383791056 0x1ae43ae859d0f7a 0xa60bf811f05e2) (w 0x377c31382ff04fd 0x2d0c3f284bd0552 0x13e33588e505e6 0x93402784ad062d))))) (q (q (q (q (w 0x8c0d480870052 0x1ef447a801d0c7a 0x40bf86b70b3a 0xcac05a85808047) (w 0x201c16282c10392 0x17ac26084f71502 0x20ac00f85390bd2 0x51c23e814d049a)) (q (w 0x18f446588e910e2 0x16743de87ad0f1a 0x7e284829714aa 0x50c09a80cd0ad5) (w 0xde441581c9027e 0x16743de88cb11ce 0x5fc17886b90eba 0x2752014c11f020a))) (q (q (w 0xe41c88ce301ee 0x50c2c0873f0076 0x1f9468881d3027e 0x21c47282f31686) (w 0x128418b40398352 0xa41268039170e 0x4140908087100e 0xc2c00f811f0352)) (q (w 0x23c41a78dd50a12 0x19ac4768a930046 0x1eb447a801d0c7a 0x5fc35b859d0f7a) (w 0x7431e85190002 0x4c00088cb11ea 0x129450b80608003 0x1ac43d483ba803b)))) (q (q (q (w 0x2241cc833e803f 0x8e08f82f107a2 0x8c40981fb0fdd 0x24a443e88bf0216) (w 0x5fc35b81a9023e 0xa60fd82b48047 0x101201cc0f90aed 0x13e25684a90f76)) (q (w 0x2029c0870351 0x312c5a14001801e 0x18657181ee80af 0x254203dc09304c9) (w 0x1a02049c92d033a 0x18ec26088671782 0x106a05ac6350c72 0x3362bd8dab09f2))) (q (q (w 0x15ec464871101f1 0x1c4422140df811a 0x73c25d40f78af6 0x3de0eb80f68213) (w 0xe7a085c1d50881 0x12bc11641158a2e 0x7ca04dc09b1bc2 0xa5c4e481f71aea)) (q (w 0x48e0a5818e8243 0x6fa09ac3a10535 0x141c690813f87f2 0x145c2de8d090646) (w 0x89402581890276 0x50e082839f09f2 0x66c20d41459162 0x7dc0a380870ae6)))))) (q (q (q (q (w 0x5fc35b8145023e 0x373c19688a28293 0x4143a980f110de 0x22c41cf851709f2) (w 0xbac1e241579686 0xa9467680f108de 0x1f8c30281d71b82 0x7dc20f80871686)) (q (w 0x1adc0a488cf02ae 0x2d8c5c3415782fe 0x56621d85d50482 0x141a0aeca93086a) (w 0xc8c253812d027e 0x26c28b857f0af6 0x4fe082839f09f2 0xb6c2d4849b0269))) (q (q (w 0x16bc286850b07de 0x1aa41b48180826b 0x2a7c194811900e2 0xb8c1748735026a) (w 0x75c08387e10112 0x89403c88030ea2 0x5405983791192 0x1adc3ae87710d72)) (q (w 0x1b2c3c687ad0f7a 0x5fc14b82f107e2 0x22e421988270b3a 0x21a401a88c3009a) (w 0x55c09f88bf1176 0xd1a038c15d08e2 0x1c408f80898336 0x1c60098b4302ba)))) (q (q (q (w 0x105c2058ceb04a1 0x15fc5728d47097e 0x13e424e85170016 0xa72059c105073e) (w 0xd4026882701ee 0x104a08cc1570166 0x3142b180f9001a 0x1d4c078860b018b)) (q (w 0x145c572857f020a 0x3345a184f9073e 0x464549839f0a2e 0x3c6038817f0d6e) (w 0xfc41bc84e901bd 0x13445c8827116e 0x1ae408c80f1006a 0xbc43de86b70eba))) (q (q (w 0x1c40ab837b02fe 0x107c3ec40df8026 0xd6c1e481cf105e 0x80414282370682) (w 0x1b440f982a50616 0x5fc35b82c50242 0xbc435c82971392 0x7dc043811f029a)) (q (w 0x2d0c0a6821501e3 0xd1a08cc013023e 0x48608f841100be 0x55c03880df0231) (w 0x284153865c80e3 0x110c2368711081e 0xc5c584809d0a9e 0x276256806716ba))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12886425631),(3,98967590600839),(4,12550619275),(5,7121163874714197819447),(6,98967590600851),(7,33),(9,114),(11,1085497817961980074),(12,93702598165047054264844328),(13,102816082419832),(14,954876934147416206),(15,511805285337479959051515517612377982173218),(16,10551893411576533925905),(17,626431815796235089823410675738),(20,139101107003449),(21,14832697374),(23,932347938948333688),(26,14563565622),(27,1012658830597341971164761939978),(28,1139529467209310408),(30,4746544413844701197895758948589590),(31,623994323982949520452337795132),(32,106114953126023),(33,139103993290969),(34,8855058725804159402039),(35,70427603630808318149271692),(36,131956093378672),(37,13892821145),(38,10537033782),(39,1135039612953682062),(41,1288108110657085466),(42,106113610686494),(43,132502560841870),(44,8892384591956231446688),(45,12886147096),(46,120959232376977),(47,1286289),(48,886437612311450138730952179776),(49,8633913992795529773191),(50,8855301925677635469342),(51,14698537099),(52,16107331696),(53,8634058125027579355278),(54,102815948292238),(55,1245208),(56,8855495607408371433503),(57,72846525442434519635976397),(58,247613398103517349159771635746),(59,12550774955),(60,139102718124192),(61,10551893424771143294983),(62,8855301925677903904798),(63,129205167005838),(64,11812520078),(65,11437499272096421175334),(68,8043712767375584780315),(70,927820691699654671),(72,18777373877036475300431007980816949270),(73,623992506203507668607664840736),(74,111234531356220838533414989),(75,1080969473349124126),(76,9731956871),(77,932351237483135121),(78,1085496717511090369),(79,16980246688),(82,10551947481160811274251),(83,386275075653531644853609783351),(84,66801121454999589233016966),(85,68727329415222),(86,4612203994514123972650),(87,37783175028475312430604314),(88,4611978784842451255321),(89,72543629778629665067622423),(90,7505118023555179703296150748282930),(91,106115221553309),(92,11812552870),(93,8154420248466060157078),(95,129205234262170),(97,1193230081073897613502191620003070664092303370),(98,5131996862394732048128491876720790),(99,19647110820264355939172366),(101,623994323982949556183110197303),(102,5801313906156090340303988385382431),(107,132505044263072),(108,8855491060922825105507),(109,3959873587),(116,594281946773462707135102500895),(117,842269348995481720),(118,37783175096033157212422223),(119,10183021592041931055122),(120,4178654276102155889138841149497366),(122,527418073891008798754985894024),(123,120411020337297),(124,16980353224),(125,11879653521),(126,8080646797816665522318),(127,9335137998015014060238),(128,11806970155047147929632),(129,954876934013198478),(132,120409476538522),(133,132505849569433),(136,1139543212648317115),(137,129205166882958),(138,119300702855191),(139,11812552846),(140,7600927785534158528534),(141,114362901078169),(142,1135039057962623004),(143,17594266632214),(144,65894058065257626788421654),(145,10551681742394315907083),(146,132505849659552),(147,4612231017211802509372),(148,129207180583115),(149,945868085222645907),(150,14228791503),(151,71032730812568866141888668),(152,1777868),(153,16174973137),(155,1286198),(156,355801414938869777),(157,9298028295849096978577),(158,8043483040905179914295),(159,7637821337454795546647),(160,9335043409777113260203),(161,932351229429014551),(162,7637821343502310826007),(164,71032029723702966324822047),(167,132504104698040),(168,139102717739165),(169,940939013525403961419945697309),(170,2028387053007461865898507810070534),(171,8670839011630045724703),(172,72544220164526320777814202),(173,102816485187731),(175,16980517037),(176,132503701938349),(177,1441187618644951072),(178,11812552872),(182,8117553791813754781834),(184,129207784521915),(185,16175038624),(187,5792786601982147624991),(188,698121168188039223),(189,517972787932479526),(190,8634062628074497925258),(191,428),(193,2398342472198974070813),(194,76473450479681260552118304),(198,986402131404865678),(200,416),(201,276899572657911084732245871725231149004965029429477410),(204,355801964828868625),(205,13893116061),(208,708157922834867706985820971030),(209,76169447916700388346265752),(210,1134942844184952862),(211,1288047087694594070),(212,1288047087694594062),(213,1288047087694561294),(214,96721149767475111555203104),(216,51509653890049997393332488773183012898),(217,119305132638264),(219,102265117949968),(220,1441187618913386528),(221,9334980308793049669647),(223,4482947376886669760739649415938182),(225,131957099675753),(227,1396146674501828630),(229,1396146674501730326),(232,1441187618913452064),(236,896306371617738378730550288463),(239,2028436574538595664740951072702495),(241,563013732679770189),(242,94018043199622),(243,98416425255046),(245,14905419600110310195234),(246,92918531571846),(248,99515601338502),(251,17594266599438),(253,16979796113),(254,113809252540446),(255,11806461178467179749408),(258,927820696128839695),(262,11275657350),(267,1324116018431582214),(269,562985690770702365),(270,33067857354168633469377841093755266830647962124320),(271,1777718),(272,113652235457531251960594505),(274,139102114029721),(276,869298094256513184),(277,1139524515916914833),(279,72540013806913624797044768),(282,132506923532495),(286,1693419988130267192),(287,34231393808395795211561377983625420822),(289,563016481593032760),(291,12550758539),(292,15772115115),(305,132505916793036),(307,16980517024),(308,1657386792527921232),(310,35738154893344),(312,7600869300870537412623),(318,13873086582484793491486),(320,16980336800),(326,139104395944096),(329,9335133493863080427692),(331,420),(332,424),(341,981886976972292110),(342,15637749902),(343,1823976541990764550),(344,70730204155676696490369066),(346,12886147129),(347,309519165997517732022256468002),(358,34456525915544701768908806),(361,12081062034),(367,1837523629186318408),(369,1751918947952836614),(370,7505377983706775189522187048247346),(371,120411087560907),(374,13356005718149585920045),(376,432),(377,10551893412126692425745),(380,16174686353),(382,14942272545964605792262),(383,1135012671697158205),(385,76171182126824892230271036),(387,2140020494574620327942),(390,13893066891),(400,481935193277063182),(407,113810863145094),(409,563012083009781840),(418,63779392733266),(419,981886983817388059),(421,4237642504136466491770432380115204790121078818),(434,563016481593065532),(435,534853572365972554773314044048),(437,9298240006267967332527),(445,3383355),(446,35738154827808),(454,105557143060510),(461,132505916866772),(462,121510733422799),(463,83566574952471),(464,3288653839),(466,139102919475354),(467,132506722140336),(468,58337570675922776699854991),(469,409860003831472142),(474,11806208974138932191257),(475,517973337956999210),(476,1135039055613591608),(478,119860794843279),(479,35738154696734),(487,1072108970650359255324858507286),(489,7505377983706775189520537713655858),(490,102815814008966),(491,517946946456313882),(492,544997684231733304),(495,869293696008708238),(497,14765203601),(498,10537345169),(499,8043622688235273388188),(502,12322888955435275247623),(506,1441235448004739104),(516,7121285482350973812889),(520,65894057876106442438860822),(527,10551893412126692392977),(529,98967590625448),(531,35737886392352),(533,8634067138824709456076),(535,30790016974870),(537,981886976972283931),(539,72846414644858892733243558),(540,9335133493863080468652),(542,12953460881),(545,14832853192),(547,409845160357371918),(548,58830449360938),(550,111230030490276790905733150),(555,111230473644551594096066590),(558,70730204092622452745166912),(561,8892384613948544639144),(563,810744151738220686),(565,1693417239149477918),(573,139104395919520),(577,544999332492271641),(580,16174522521),(585,15053052125886106181711),(586,18438295717155610491609113),(590,14698094737),(594,116562259992721),(597,3547423),(600,896334482500707629042877595690),(602,13960315040),(612,13872514559911175979064),(617,1085484072120484009),(621,9298244509314483323048),(624,139102986330258),(628,10552406893405934149686),(629,8634004031248475471914),(630,8633913959253377761318),(636,869283242459783191),(639,108203325485551235583762470),(647,132505916678297),(649,139103993274521),(652,8633940981403917746235),(658,1139543211574452428),(661,1558295504352788506),(662,1134986279256711183),(663,14832787611),(666,10551947454772330766350),(675,869296444452053127),(677,132505111232672),(683,139104395944141),(686,9298239935891034996766),(687,76473413397078220318564523),(688,139102919336089),(690,132504641609881),(691,307042983687456028022492430370),(694,11806479192865622130720),(695,132506923630809),(696,1085466478256726191),(699,120960776306895),(707,648580473110888480),(708,12684992654),(709,7342497225312352008643820904333318),(713,7859114700806605160595),(717,287),(718,413),(719,129205167079578),(720,111829918476949987696984103),(724,13208413754460270542886),(729,7261360160768999016160686343028808),(730,129205167063182),(732,85214298890262),(733,139100771705005),(737,11342585991),(743,11409866894),(745,8892389113699881328817),(748,1139543212648259765),(759,13355924648407215857675),(760,39881586242154793436902133908132724768),(763,927825091356991543),(766,247603725516224686323537100806),(767,10551803340134145040398),(769,1080994218401956027),(770,869290945081884806),(771,1288114707726852110),(772,1135037413930541228),(776,623994624701744409910912942225),(777,544992735422504985),(778,8892267506061763010702),(803,120410617364555),(809,16913440980),(810,8892384605701536342214),(812,8892384605702140330191),(814,132506722099376),(816,8633940996796946661425),(825,8080516174183870578843),(859,3514655),(860,3547451),(863,118760209195161),(867,106114684625049),(868,1058470169796780186),(871,132505983885488),(872,11437499272096421175318),(877,103366643605651),(878,13651725653608265285682),(880,132506990280849),(882,1612345298024603689),(891,1139513522210095258),(895,1053944575104409658),(900,3547447),(906,14020088512500852293692),(910,80273610948638),(912,128650578780214),(913,1020120928945452853645913292880),(914,3547457),(919,80273610948710),(924,1080944184179867760),(932,3514703),(937,869290946692645017),(942,3514715),(946,1053922586415644778),(951,13490135185),(952,3449191),(957,3416427),(967,846779546028318867),(973,986402131606364295),(992,9298244509316631068872),(1002,1134969235820077158),(1059,132503232192542),(1075,9335151511563212128460),(1081,11585257889863274291250),(1093,1134992874849968189),(1100,76473413397078220452782240),(1106,12765561280206010277917),(1157,981897980947316763),(1183,1085463728806281351),(1212,1053947873706115122),(1213,13872496542763753201752),(1218,3481959),(1222,1053962164874338334),(1234,114852565094406983399596124),(1235,11437526296992653131814),(1246,58035412769258448464633883),(1248,1139513522008596634),(1251,132505648308384),(1257,1134987379708313724),(1263,1085496717980852429),(1268,139104060408020),(1272,1139516820342284448),(1279,1139516821147631770),(1292,10551785325185745502233),(1304,544971292731113504),(1305,233104854622267),(1307,1053905541636317214),(1308,13892706439),(1313,102265051201563),(1316,3481969),(1322,3449203),(1323,8634058125027579117706),(1325,8634062630277010899082),(1331,1135037413930401964),(1332,132506990641360),(1333,102816753819802),(1340,138546317778974),(1342,1053947873034969143),(1343,1630414672786972770),(1344,13651153631026661179442),(1345,8633913992245169733770),(1347,1053947870619107366),(1352,113262583201849),(1353,227),(1354,129207784136843),(1361,13892722831),(1364,1139544862318485724),(1365,105561236906014),(1367,120410080764051),(1373,3481963),(1376,96218677321870),(1384,132506923172013),(1385,9298086821201158496334),(1387,132505916866767),(1393,1053947873639292992),(1394,14497194144),(1403,129207314825421),(1414,120410617782426),(1419,128104917229738),(1424,13356005721448725102666),(1429,9298244509318241820880),(1432,85772108693537),(1435,103366643843242),(1441,174),(1449,9298023770806375309376),(1457,15906570445),(1460,13208413754460270772294),(1461,1058448728514478214),(1471,16174686377),(1477,1504317188130594886),(1479,8634058125577939419334),(1481,1053908291220725859),(1486,104576695564619044209549341),(1496,16980517069),(1498,106114684551229),(1504,130306826453197),(1512,1062978719843836079),(1523,132506990485680),(1524,1085495067505336465),(1527,1085496717980950733),(1534,1139516821147566234),(1535,12685041810),(1536,102815746965650),(1538,76169411027718040785748122),(1544,10551947467966604615705),(1549,102816485294234),(1550,6368939089060312379133258705018920),(1553,13208413748962376736809),(1555,1139516821147631786),(1557,139102717714577),(1568,98967590600758),(1575,96218677100678),(1578,8633913992795529773222),(1579,71032730812578761746538634),(1587,103366643761299),(1588,94906432633762691772989470),(1589,544755278406032920444406988938),(1593,16443400372),(1596,13651113095330338922551),(1597,16443138194),(1605,1135039063399309484),(1615,14161445043),(1621,94018513068170),(1622,13651113095330943262770),(1623,129207784546474),(1627,927843788289327131),(1639,981870491076845706),(1649,864790096045736000),(1652,9298244509318241452204),(1656,101716571013289),(1664,12416508038),(1666,792729753027199111),(1668,9298140916629864972444),(1670,9335151511563211866284),(1672,1058470171944280203),(1676,684626312023171088),(1678,1085496717980590253),(1688,1139516821147680944),(1696,12765628834750780792858),(1699,1080981022584717456),(1707,8634058125027780444298),(1716,13208386729564038815782),(1726,7121168354119737008158),(1736,65893541569970098078474267),(1738,117111814414470),(1740,134704805863570),(1755,1085473625216540847),(1760,106115221545105),(1767,106115490029721),(1769,139104596238397),(1771,76472048338016765945921697),(1774,1139543212648169648),(1775,132505916383377),(1780,85766269509660),(1785,932341341542989959),(1789,79169199742992),(1793,119857237680263),(1798,8154420235271450837128),(1800,9298240005716868702286),(1802,869290946961080462),(1813,16174817457),(1814,6862891436128740794384),(1815,8670956114573656211590),(1821,981868287690530839),(1833,111225787635561995961163824),(1837,981834200615673881),(1841,11585118260681968443421),(1842,113259563843727),(1849,12885368862),(1852,1085495067505189033),(1855,104580717400684026562592794),(1856,109412029908202684592807978),(1874,8855202846491604951089),(1879,128106930692230),(1880,120960977428627)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2430798 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x12f40eb804717d1 0x344408487e3010a 0x51c04782a71a3a 0xe7c08f81f71686) (w 0x27408588b1119e 0x11e0388a9317de 0x49445b859b09d1 0x11c08c810b073e)) (q (w 0x1c404e8a9317de 0xa9c0438614808f 0x38ec25688950756 0x46c0a48047073e) (w 0x22408f8071095a 0x1c454989df008e 0x6fc5688546810b 0x15fc68485d30176))) (q (q (w 0x122428785170276 0x4141cf84f90aca 0x11c54980ff0242 0x2260ab8071010a) (w 0x23241b68545015d 0x13445c8433104e 0x2a4c07f81570112 0x11e0388085008e)) (q (w 0x13625e82b30a95 0x11e00780470025 0x13bc08f814718d5 0x19c04d813f0942) (w 0x154c2be857b025a 0x107c0db4071839e 0x1adc03888cf0166 0x29fa042c8b102fe)))) (q (q (q (w 0xfa40f5848f0bc6 0xb3437f84ed0dca 0x37043f1808b055e 0x8040e5830b05ae) (w 0x34c0a580871506 0x4fc01e811f03ee 0x1dc4178870900ce 0x234c0c8877b052e)) (q (w 0x236445888d710da 0x38540314089808e 0x75c152860500c7 0x107c0fb87e3010e) (w 0x20a404488cf0166 0x1adc45888db010a 0x422042c04702fe 0x1c4059811f028e))) (q (q (w 0x36c01e4071826e 0xf60338047027e 0x2a0c10084ff118d 0x209c2ff80870026) (w 0xf445f88c11186 0x1dc40bf86b700ce 0x1c40428047052e 0x2cc0788012807b)) (q (w 0x18a044c03d010a 0x234152860509d2 0x22dc41385ff010e 0x214038803d0112) (w 0x3c023817f0d6e 0x9e458b403d9686 0xa9c21b865d0c2a 0xf45a184ad008e))))) (q (q (q (q (w 0x34640cc85f680c7 0x377c009800f047e 0x147c09b8553073e 0x1c6031803d0216) (w 0xa345a182a70345 0x216038803d0216 0x47c65b841f1c59 0x22da044c17f0d6e)) (q (w 0x22427c88b109d2 0x5fc35b808503ae 0x1842031c07100c6 0x18c0d78b31051a) (w 0xf601e810b00e2 0x295c0358003189d 0x18e0a1811e8007 0x54c464821f00f1))) (q (q (w 0x18c46088b9104e 0x1d7435c87bd028a 0x5fc178859d023e 0x66c01e8347008e) (w 0x5ec10b85a480e3 0x4c1f486ef0e42 0x22540838003055e 0x200c0918087002a)) (q (w 0x230415588270fc2 0x1adc3b888bf10d2 0x5fc14b811f00c6 0x75c0ea8347008e) (w 0x3c01e819b00e2 0x4dc005839e8007 0x6844854063839e 0x17c03181a70822)))) (q (q (q (w 0x5fc35b8003007a 0x7ec09d4063801e 0x18c1a3811f073e 0x14fc02e4071807a) (w 0x22dc0bf875d1a82 0x11c03888c11172 0xf403183470006 0x15a44f880c480bb)) (q (w 0x15fc57287531a8e 0xe7c08a8b43019a 0x5fc08f86b7020a 0xf403183470006) (w 0x3a445b407180ba 0x17403880859172 0x18c001803d008e 0x1c627c811e80bb))) (q (q (w 0x11c02e81d7010a 0xf403183470006 0x1360268047801e 0x38340df80250a0d) (w 0x271c23d8d0909ca 0x4541cf86b7019a 0xd1c08f817f020a 0x13401e804700c6)) (q (w 0x22e404683aa804b 0x134012805d9162 0x3c01e804701ae 0xc038805c804b) (w 0xd1c01281af03ae 0x32b2001c03d00c6 0x96487891715a6 0x20a01ec29f1685)))))) (q (q (q (q (q (w 0x31541008d690cbe 0xb145a18635054e 0x1c2442c884b146e 0xa5c52a877105e2) (w 0x11e001815f10c2 0x18e426086470891 0x8f2026c29714aa 0xb1431e80830b42)) (q (w 0x1ff4284861280bb 0x18e001822500f2 0x5441438bb510e5 0x1584289844d10a6) (w 0x218442e85af03f6 0xa1c5da8c1c80e3 0x20c22686410406 0x1ff418d805508d6))) (q (q (w 0x1eb438486b900e2 0xb141bd82f10f1a 0x21442e3884b10aa 0x217442c85af00c6) (w 0x18e009800310c2 0x214c09e8dd31149 0x2e2c4284071903e 0x564688857902da)) (q (w 0x18b45a180710aa2 0x20c1e9863b0b46 0x2954284810508d6 0x1d243ae87090ee2) (w 0xa5c1ec842f0f5a 0xb141bd817f05e2 0x21642d7884b1526 0x4c430831b10ba)))) (q (q (q (w 0x18c0ea81cf0ffa 0x100403a40638006 0x124413487230bc6 0x18d431f8641013e) (w 0xb141018b69012a 0x210c42a84ff146e 0x1e3442d85af1096 0xa5c52a87710b3a)) (q (w 0xc42c81910ef6 0x4141e940718026 0x1c2451b82c50da2 0xa5c52a877105e2) (w 0xc6c1ec85090026 0x18c03881d50ffa 0x217442c88610b5e 0x12fa031c0031096))) (q (q (w 0x56408d82b707fa 0x1ff457b834b01ee 0xc3c26084d50a12 0x2a044bd83190636) (w 0x2a4c53c82c504fa 0x21842d7884310aa 0x212c4318a331492 0x29542ce87bd0f5a)) (q (w 0xc42e8859052e 0x17c00540718026 0x9f40e7831b0ffa 0x2184431884b014e) (w 0xc42e859d0f5a 0xc03888530026 0x29e463c400b80c6 0xc4258859146e))))) (q (q (q (q (w 0x1c6009829714aa 0x35f424c80550fb5 0x216c42885af0aba 0x15642e885910c2) (w 0x2e031800b00e1 0x18e2568e2b1bb9 0xd6c00981790749 0x1764554868718e6)) (q (w 0x3fa038c5f30aa2 0x212c03180711526 0x11c42d40638006 0x2c03180130006) (w 0x12dc0158172808f 0xc5a182a70a96 0xc6c02e80128057 0x295401581d50ffa))) (q (q (w 0x167414b87090f5a 0x2164431886105e2 0x11c00580031096 0xae13b8b428017) (w 0x2d0a023c2751685 0x22645a1405d9582 0x1c66788b4280c7 0x2d0a03ccc571685)) (q (w 0xf7c5a140858752 0x22e6828b428113 0x2d0a047c78f1685 0x36dc5a140958ce6) (w 0x2766f98b428137 0x2d0a04fcb171685 0x4bc5a140a188ce 0x2be5e88b42814f)))) (q (q (q (w 0x2d0a059c55f1685 0x1e6c5a140bb927e 0x3362b88b42818b 0x2d0a069c4091685) (w 0x16ec5a140d786d6 0x5e00b8b4281b7 0x2d0a06fc0eb1685 0xbc5a1401b8036)) (q (w 0x3ae0b08b42805f 0x2d0a02cc0591685 0xf3c5a140f198aa 0x41e5b58b4281ff) (w 0x2d0a084ce791685 0x2c424410b8c0a 0xa1c04040038006 0xa2c1ae801e8017))) (q (q (w 0x28c413687ad0522 0x207a00fc3150b3a 0x1941b085091856 0x213442e826d07b2) (w 0x213442c818500cb 0x213442581a51ce6 0x45600780030002 0x454001800110c1)) (q (w 0x16542c78634822b 0xc4c24a83b48233 0x167438f8863103a 0x84c0ed81b08243) (w 0x109c041835f06ba 0x464178870904da 0x20e162829714aa 0x212a091c22f128d))))))) (q (q (q (q (q (q (w 0x216a092c0030002 0x4b608a80030002 0x250c011804b1485 0x20c42c83131026) (w 0xc571812d0b0a 0xf941cf412d822a 0x77c04888390cc2 0x24642d89110306)) (q (w 0x290c18981c91025 0x161404188590046 0x295416281190122 0xc57181e1052e) (w 0x3644a14023822a 0x2d409680230123 0xa5c52a82810aa2 0x8e09282c5022a))) (q (q (w 0x154c29b839f0b71 0x108441584c10096 0x2b8c5908e630c72 0x23dc478884d11de) (w 0x295417886b90006 0x4540c8877b052e 0x2d60118125058a 0x60c409804b106d)) (q (w 0x20e04188590626 0x16e09080b100b5 0x12c24e82ff0359 0x2c62ce871f0006) (w 0x366001800114f1 0x16e00180b100b5 0x864008815507ad 0xd8c2b682ed0c8a)))) (q (q (q (w 0x255c42e85f1008a 0x161431a805b110a 0x1dec2ce871f0106 0x295416281190322) (w 0x2d40498067052e 0x16e09281150046 0xb7c24985b10665 0x17bc3218425006e)) (q (w 0x23bc57185191642 0x23dc47888e5109a 0x6443bd887111da 0xa5c52a82c50232) (w 0x19e2c28122806f 0x19c058c0d90c69 0xc01b809300cf 0xb1408a829714aa))) (q (q (w 0x8e02d8023024a 0xde00180011099 0x31a402dc1cd0455 0xc000809710a6) (w 0x8c17886b9006e 0x23d205ac125058a 0x36647b85190c7a 0x295404185850161)) (q (w 0xb1406c8093052e 0x49408a80b50006 0x19041f580748107 0x136447a8b691846) (w 0x117431c85e30bc2 0x23944778ae30a32 0x1dc443888ed11e2 0xa5c52a82c50232))))) (q (q (q (q (w 0x2184739806480eb 0x1d409180030002 0x45401181250106 0x7fc43040658006) (w 0x23ba03ac59d0e3e 0x23c447288e703b2 0x19a058c8ed11ee 0x24c162829714aa)) (q (w 0x1dec01180830162 0x45403280030322 0x7a011c00f024a 0x218442188550b5e) (w 0x19ac092884d10b2 0x7e00180010046 0xc00f800110b9 0x15b4431401f801e))) (q (q (w 0x167438f884d0196 0x408a801f024a 0x10aa00fc00f0006 0x15442ab80238a4a) (w 0x80414380f080cb 0x19e08a89a71462 0x251c2c281930439 0xd7c033894f111a)) (q (w 0x57c335860d00ea 0x1c2401b80030002 0x6443bd877105e2 0xb1414b8a550232) (w 0x3c00f8115024a 0x2d4c4bc401f8026 0x40d2406791ea 0x152a00fc01f0006)))) (q (q (q (w 0x212a03ac4bd05f2 0xdc0018001003e 0xc0008849001e 0x1c72001c3350003) (w 0x7e0008c010c0e 0x309c070853109c1 0x5c201bc00117fa 0x20e000843b1526)) (q (w 0x27a2049cc7b1a19 0x31424786030a62 0x79432883f91472 0xd340b48d0d0526) (w 0x2d6000824700ee 0x1124229836f0acd 0x308c1db81ff06e6 0x255441d894b0122))) (q (q (w 0x1c7c46188851286 0x24614c89850b3a 0x3164a380ad12b9 0x25440e18a7d0991) (w 0x16743d688c1129e 0x31606289548197 0x49c01f81ff1191 0x2464f8a5a807f)) (q (w 0x3660008c1b06b2 0x2522070c0ad10c5 0xb3c00040f18b0a 0x4661c08000822b) (w 0x2090c38b0001 0x5ac00041238492 0x4b60b48000824b 0x2097c1670001)))))) (q (q (q (q (q (w 0xd4c0004135870a 0x4f61ab80008277 0x209fc3550001 0xd44000414386b2) (w 0x1de03b8000828b 0x20a4c2470001 0xe0c000414b870e 0x5461a48000829b)) (q (w 0x20a9c38f0001 0x29ac0004155869a 0x566633800082af 0x2004c0090001) (w 0xc183415d97fa 0x586698800082bf 0x2031c0630001 0x1b4000407980f2))) (q (q (w 0x216042800080db 0x20b3c6f70001 0x309c000408f811e 0x25604a800082d3) (w 0x20b5cc050001 0x2cdc000416d87ce 0x29e053800082e3 0x205fc0bf0001)) (q (w 0x1b2400041738b3e 0x2be057800082eb 0x2088c1110001 0x1b6c000407f80fe) (w 0x2ce059800082f3 0x20bdc6030001 0x16d400041839d62 0x6266008000830b)))) (q (q (q (w 0x20c7cdd70001 0x27fc00040d381a6 0x64e18680008323 0x206bc0d70001) (w 0x37c00040db81b6 0x65660d800081bf 0x30a00dc01b0001 0xbc00040c38006)) (q (w 0x65e1ea8000805f 0x2075c0eb0001 0x56c000405980b2 0x666557800082b7) (w 0x2083c1070001 0xc2c541138226 0x64e080008007 0x18e20cec05d0141))) (q (q (w 0x43406780d10e42 0x654036819c819f 0x2324055863280db 0x38ac26d40ab8e42) (w 0x39cc10281a881a3 0xa1c17c81631462 0x67e5c98946821b 0x14f404f84810211)) (q (w 0x394066800d033a 0x62406c81950286 0xc5406341a181d6 0x211c6718c41010e) (w 0x2dfc7158287033a 0x129423280c0818f 0xec07a8103003a 0xc2c15a8aa31956))))) (q (q (q (q (w 0x2440b681d1035a 0x4fc000816706b6 0xbc439280090cd6 0xa4a00ec077046e) (w 0x295a01dc151022a 0x7fc46140318062 0x269c45f403f807e 0x2b446440c189fe)) (q (w 0xfe452b40f5917e 0x5c40c780628207 0x3a0445b40638296 0x244a0b6c8bf1172) (w 0x63e4a189211d02 0x21320d1ca9500f1 0x4ea0d2c8491462 0x1e20d3c1590126))) (q (q (w 0x13aa03cc1a30012 0x2a4c03c41a39c22 0xe8417e81a880f3 0x71c4d386ef021e) (w 0x1c2425583150032 0x26f4029819c8033 0x33a2029c66b0242 0xa087c0eb013e)) (q (w 0x29403d80ed098a 0x23dc4728ae311de 0xa6455d82f10956 0x340a9808e80f7) (w 0x16141f68002811f 0x29605280038852 0xd6c1b281f710c5 0x21c00d810502f2)))) (q (q (q (w 0x110c1f9848d0a0e 0xe94173853f073a 0x3b626781990306 0x65a0a9caab04f9) (w 0xe7c0fb40ed81da 0x46c464886302f3 0x19c240853f0e2a 0x14e458683a50f7a)) (q (w 0x327c2ce85870a7a 0xd6c0438aa30576 0x5c419781430092 0x68406f8189032a) (w 0x14e2024c08301da 0xfe424680fd073a 0x12451c818d05ce 0x48c0be81968093))) (q (q (w 0x322c07d84d281db 0x3405183a50a9a 0x2bc0ba84cf0306 0x6240ca8113195e) (w 0x12400480ed01b2 0x50429d400d9526 0x10404540d98aa2 0x346421740418142)) (q (w 0x1bc1cf82bb0042 0x1adc08c8dcf027e 0x21c0bc402182fe 0x8400380410d7e) (w 0xc0a003c05501ee 0x2a04078403f807e 0xd6c09f82bb009a 0x1c06580c5007e)))))))) (q (q (q (q (q (q (q (w 0x1c7c03b82370346 0x132c06c80ab0b3a 0x13ec14b8a550982 0x240c4812314b6) (w 0x1e00680050092 0x107401580470065 0x110c3048b2b17ce 0x140400381330736)) (q (w 0x36403b850309f6 0x240918a5b0996 0x12400680050312 0x260ea80d2800f) (w 0x15e2003c0070025 0x1972006c67f0252 0x3406b80cd013e 0x176c0578195077a))) (q (q (w 0x1e40898173017e 0x422019ca930246 0x108c256814f0462 0x52c0c881150166) (w 0x544073404780ee 0x5ec433868709ea 0x141427e857707c2 0x355c03580f90a02)) (q (w 0x746c840498292 0x6a4015866b027e 0x21c0238aa3012e 0xcc0bf86b70092) (w 0x1c019803b000e 0xfcc07c401d80ee 0x12b45d88263171e 0x28e41fc806a808f)))) (q (q (q (w 0x11c00e81970093 0x23ba00ec0070066 0xa40e8404d8962 0xd6c0268029835a) (w 0x167438f813f0322 0xec045c2991576 0x4aa01dc23700d2 0xf7426682b507f6)) (q (w 0x1345bf84d303a2 0x59c0c8835b0846 0x167438f8237027e 0xec5d882991576) (w 0x27e0198077032e 0x2862838d9509a5 0x3940f38423019a 0x2ec4098809f022a))) (q (q (w 0x1dc01981970076 0x244026403b8292 0x19ac00081910116 0x24a045c2991576) (w 0x22e2045c08b17fe 0x6c6f4853503fe 0x7441df8dfb010e 0x108c02685c30176)) (q (w 0x59c000819106b6 0x1c7c03b8237027e 0x2aec0bf86b70b3a 0x29f407f40018532) (w 0x230442d8105005a 0xfdc26882b10a0e 0x3e42ad804d0bba 0x31ec270809b0d06))))) (q (q (q (q (w 0x4c40008bff05a6 0xec002808b1762 0x7417882991576 0x1dc11b80070066) (w 0x304472d81ca8003 0x16a4463401d89f2 0x16a4430402d917e 0xf34016801d10b2)) (q (w 0x2041f482010446 0x38ea00ec03d00d6 0x5fc35b81ab088e 0x2164070885a8077) (w 0xec043801c8117 0x47401e86c700de 0x1dc08c81350846 0xbc4384817f0d6e))) (q (q (w 0x8dc0458299130a 0x32c01f80c4803b 0x8dc09f835b003a 0x76019859d0e3e) (w 0x2461e38d010101 0x247449380ad123d 0xc540bb888a8127 0x2614543802d09fe)) (q (w 0x2c518402d8532 0xfa401680610402 0xfc14c898500d6 0x3d42ce871f018a) (w 0x111a005c2370196 0xf408e8091010e 0x16bc172402d8336 0x76c1dc80190a12)))) (q (q (q (w 0x3d40608a31062a 0xb40658067018a 0x5440f384230422 0x24c00e82bb022a) (w 0x8dc0cb80690116 0x1c24000814900ee 0x295414c898505e2 0x1240038033052e)) (q (w 0x299a00cc0070066 0x13c015862700e6 0x1c0198019095a 0x3a200cc00100ee) (w 0x4d4037811d1822 0x1adc08580910012 0x22c00c81a302fe 0x40cb80690126))) (q (q (w 0x760038033046e 0x10f40ad802101d1 0x640d1801d0112 0x65c03480930116) (w 0x1c01982370002 0xb609b80e8803b 0x24024c39f104d 0xac0d5844700be)) (q (w 0x1adc00e80871cca 0x24c045801902fe 0x8dc000819700d2 0x1f5200ec0070066) (w 0x32c15880619d02 0x68c0348093003a 0xa6455d8001046e 0x65c00380330032)))))) (q (q (q (q (q (w 0x33a405182ac803b 0x16471580d103ae 0x136c113808080d7 0x164c329407399d2) (w 0xc2c1ad811505ee 0xdf42118cab01e6 0xa1c5bf83f502c6 0x167438f814900ee)) (q (w 0xad40d98b628103 0x1b8403a81d30f82 0x170400d8e65097a 0x33a426d80730b5a) (w 0x74035804d0102 0x52403b8237032e 0x6414c8abb0002 0xf1a00ec0070066))) (q (q (w 0x106020811902ae 0x102035c0931241 0x84016404180ee 0x68c0208089087a) (w 0xcc02a823700d6 0x241cf802c8043 0x21c01580990356 0x5fc35b80550042)) (q (w 0xcc11b81a300d6 0xac4030818e8043 0x68c03580210196 0xcc14c8abb046e) (w 0x6ac01d80488043 0x214a016c17f0d6e 0x216442d88511d02 0x1cc043802c8077)))) (q (q (q (w 0x16471581d5039e 0x86c74089268083 0x12245488de91116 0xfd40b1837d0202) (w 0x2aec026859d0e3e 0x7fc09b40498532 0xb4c09f816b06b6 0x136c03981f50036)) (q (w 0x1040268049050e 0x7400280210076 0x167414c871f1576 0x8dc03b80010032) (w 0x216a000c0070066 0x73c016885909fe 0x1c41008069079a 0x59405c800903da))) (q (q (w 0x21c0c98299130a 0x394c4e94019865e 0x21439787650e72 0x1e341978019050e) (w 0x660c9815d0b3a 0x6451c80310139 0x8342e740198326 0xb200dc117007a)) (q (w 0x5940048071016e 0x2404281888013 0x622004c01b010e 0x6402a8009000a) (w 0xcc00080df02ba 0x14c4734009800e 0x4f4034835b035a 0x232200cc0db0312))))) (q (q (q (q (w 0x28c40258de90436 0x2e414383f502c6 0x1b7403380c10402 0xfc1ad81450576) (w 0x167438f80df0196 0xa644c282f10e12 0x1f200dc29714aa 0x1b41ad8aa30032)) (q (w 0x1c7c000801b027a 0xcc0bf86b70b3a 0xa200cc009000e 0x23ba00dc59d0e3e) (w 0x239c476884d014a 0x1a41ad801b11ca 0x40c4813d0192 0x2aec0bf87490d6e))) (q (q (w 0x2400380330532 0x764464401d8032 0xa1c51888bf1172 0x9406082010172) (w 0xd6c0a282bb0dba 0x7405880cb007e 0x2aec52a80090032 0xa5c38f8709130a)) (q (w 0xcc2ce82f10532 0x2600080df000e 0x660ae8e2b021d 0x23c06680470141) (w 0x4c400280e501ba 0x2ec40c481950286 0x28c447b40058066 0xd428b82b50486)))) (q (q (q (w 0x118c5958ad70a12 0x1ec473401d895a 0x23422340219462 0x8445c8137104e) (w 0xbe45bf801d034a 0x64002810f050e 0xcc00080df0012 0x6e2000c013000e)) (q (w 0x4dc41388c906ee 0x2e7445b40059166 0x4dc46088271192 0x48c05a40079172) (w 0x230407a88c28013 0xfe407e85068033 0x47c082839f0a2e 0xa6045885c804b))) (q (q (w 0x28e40048019004a 0x40a3812d032e 0xe2004c123046e 0x48c52b8d5709fa) (w 0x58404b402d8292 0x21c0158aa30352 0x10e41498651005a 0x55403b81471a1a)) (q (w 0x48c0bf86b70002 0x754114402d8012 0xfe4022800b1b9e 0x47c043839f14ae) (w 0x5540a481470352 0x48c00c817f0d6e 0x240168029046e 0x2609182370002))))))) (q (q (q (q (q (q (w 0x2e51c83f90919 0x2b5c01586cf0f81 0x195432c804f07e6 0x2c0cb812d008e) (w 0x40918009095a 0x1bc241819e8013 0x142401a85170c66 0x5ec5e08b630982)) (q (w 0x154468686870c76 0x1fba015c29714aa 0x14b43f987f1015a 0xbcc1cf849d005b) (w 0x5fc35b81a9023e 0xac00c81a30052 0x239417987e48033 0xbe47158005021a))) (q (q (w 0x6a40438073050e 0x5fc35b859d0e3e 0xafc21685fc800b 0x112461185e701aa) (w 0x28dc1db83450c6a 0x216c4318a7910a2 0x215442c884910c2 0x6403280051086)) (q (w 0x51c09681970022 0x40aa8077046e 0xa5c52a8299130a 0x3662008c1230012) (w 0x5b4460402981c6 0xa40fa83668057 0x10e414981fb05ea 0x2a2014c5171a1a)))) (q (q (q (w 0x17c1f1876f1c06 0xbcc01680318a2e 0x1adc0d480290346 0xac1cf810502fe) (w 0x2aec01d8147023e 0x4341d340298532 0x3abc1fd804d07ba 0x99c071812b09f2)) (q (w 0x14701816f1762 0xac1cf80290912 0x2aec008803b023e 0x5fc14c871f0d6e) (w 0x5240aa80090b3a 0x51c11b812300ee 0x9c28340098002 0xae4205807f1c5e))) (q (q (w 0x15e42bd80bd097e 0x20c08880370086 0x2bc1358caf0bb6 0x15bc2bc40119526) (w 0x4406b80170c42 0x2bc04a85310a66 0x460968a930bb6 0x67404381a903f9)) (q (w 0x239409c87e4804f 0xe7c0ff81fb1056 0x230c00d88b28053 0x47c01481ba8037) (w 0x1adc2ce871f0352 0x9c00d838d02fe 0x4bc0a3817f0d6e 0x8a013c001025a))))) (q (q (q (q (w 0x4840138bb104c6 0x13840b4813b06b6 0x4409680db0aa2 0x230a011c0010012) (w 0x80445f88c109fe 0x21c19785cf004a 0x26140bf86b70352 0x16bc22b40258532)) (q (w 0x1e34012885910ba 0x28e40f840258b3a 0x94075804f018e 0x51c0178095050e) (w 0x24008812d024a 0x9c2012c0230002 0x7fc18186bf0232 0x1274013c35b040a))) (q (q (w 0xa60d4839f0a2e 0x230446481271185 0x1624014402b918e 0x6a4043835b0056) (w 0x60450c80ee8053 0x95c12c802b030e 0x144171815f0d86 0x7e416a801903ba)) (q (w 0x33c00a802902e2 0x1c7c0a381a9023e 0x5fc35b859d0d96 0x44012829714aa) (w 0x4bc011811d0012 0x54c43040158002 0x8c00a801980aa 0x44012859d0f5a)))) (q (q (q (w 0x69200ac0010012 0x25443082871c56 0x9400a80eb000a 0x40a380110046) (w 0x16c15c40058012 0x41c02e81851c06 0x15e42b180a68023 0x4a400883bd001a)) (q (w 0x176c06b806301b6 0x141a006ca93015e 0x14bc0c58485199e 0x2c2b78235065e) (w 0x342568017096a 0x2a4c2ed8caf015e 0x40c197400b8326 0x52c0ac400d8326))) (q (q (w 0x2a8c0d4801f012e 0x64c00680871472 0x16ca008c17f0d6e 0x26940f182210a82) (w 0x21744298a370b5e 0x216442d886314f2 0x261400881a910aa 0xa643d687bd0d6e)) (q (w 0xbc238859d02fe 0x72006c00d010e 0x43c1438e2b16fe 0xbc005800d008e) (w 0x140048001028e 0x239402880028017 0x13447388ed11de 0xd6c0a5801b03fe)))))) (q (q (q (q (w 0x5fc3a4859d0e3e 0x6ec03c82991576 0x1adc08f81a9019e 0x1e414b8a5502fe) (w 0x69c1ad814b071a 0x24000814701b6 0xe002800b00f2 0x9c0ff814d0605)) (q (w 0x5c2006c20506b6 0x82008c39f1b9e 0x3400880b11d4a 0x21c28b8031040a) (w 0x47c0d48105073e 0x240008147000e 0x1d7435b859d0e3e 0x1e414c8abb02fe))) (q (q (w 0x6400180050016 0x1e42ce87ad0006 0x380a001c0050016 0x2dfc1cf820d0912) (w 0x15c2e78117011a 0x51c08f81a9010e 0xc82003c17f0d6e 0x30c0288a690922)) (q (w 0x130c26285dd04b6 0x14ac2e5853f08b6 0x263401d8e7f146e 0x216442d885110a6) (w 0x2aec001800710aa 0x1e40bf82990eba 0x51c00480050016 0x780130002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h95 h97 h107 h112 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have good : Claims4 f s2430798 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3922 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u34 Z1801 34),Z2799⟩,⟨⟨Z293,Z4007,Z293,Z293⟩,(R (R Z1179 u95 95) u119 119),Z1988,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4093,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1355,(R u123 (R u107 Z2210 107) 123),Z3572⟩,⟨Z692,Z1527,(R (R u112 Z2487 112) u128 128),Z3808⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3941,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z997 82),Z1852,Z2901⟩,⟨⟨(R Z347 u79 79),(R Z4026 u23 23),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1214,(R u112 Z2039 112),Z3317⟩,⟨⟨Z575,Z4129,Z575,Z575⟩,Z1410,Z2285,Z3615⟩,⟨Z737,Z1552,Z2598,Z3839⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,Z1051,Z1898,Z2969⟩,⟨⟨Z402,(R Z4045 u91 91),Z402,Z402⟩,Z1242,Z2064,Z3399⟩,⟨⟨Z615,(R Z4153 u115 115),Z615,Z615⟩,(R Z1469 u61 61),Z2335,Z3675⟩,⟨Z791,Z1646,Z2692,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3979 u79 79) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R u98 Z1936 98),Z3091⟩,⟨⟨(R u65 Z449 65),Z4064,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1306 18),(R u34 Z2135 34),Z3489⟩,⟨Z650,Z1503,(R u112 Z2370 112),Z3745⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),Z2756,(R Z3901 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3926,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u23 23),Z1824,Z2804⟩,⟨⟨Z302,(R Z4011 u121 121),Z302,Z302⟩,Z1196,(R Z2007 u119 119),(R Z3228 u125 125)⟩,⟨⟨Z517,Z4101,Z517,Z517⟩,(R Z1367 u59 59),Z2223,Z3579⟩,⟨Z700,Z1532,Z2512,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z1866,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z357,(R Z4030 u23 23),Z357,Z357⟩,Z1218,Z2043,Z3323⟩,⟨⟨Z592,(R Z4141 u115 115),Z592,Z592⟩,Z1414,(R Z2300 u61 61),Z3632⟩,⟨Z748,(R u63 Z1566 63),(R (R Z2619 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z3964 u79 79) u91 91),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1064,(R Z1903 u97 97),Z2978⟩,⟨⟨Z406,(R Z4049 u91 91),Z406,Z406⟩,Z1254,(R Z2088 u43 43),Z3445⟩,⟨⟨Z619,(R Z4157 u115 115),Z619,Z619⟩,Z1478,Z2349,Z3686⟩,⟨(R u112 Z816 112),(R (R Z1655 u95 95) u128 128),Z2710,Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3983 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u98 Z1943 98),(R Z3096 u59 59)⟩,⟨⟨Z460,Z4071,Z460,Z460⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3496⟩,⟨Z663,Z1508,Z2380,Z3765⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2767,Z3906⟩⟩⟩,⟨⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z970,(R u98 Z1829 98),Z2872⟩,⟨⟨Z315,Z4015,Z315,Z315⟩,Z1200,Z2011,(R u63 Z3246 63)⟩,⟨⟨(R u107 Z542 107),Z4109,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1399,(R u112 (R u107 Z2250 107) 112),Z3593⟩,⟨Z713,Z1536,(R u34 (R u18 Z2557 18) 34),Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1011 82),Z1875,Z2922⟩,⟨⟨Z384,(R Z4034 u91 91),Z384,Z384⟩,Z1226,(R u112 Z2051 112),Z3328⟩,⟨⟨Z599,Z4145,Z599,Z599⟩,(R (R Z1442 u91 91) u124 124),Z2311,Z3639⟩,⟨Z778,Z1617,Z2653,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3969 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1072,(R u34 Z1910 34),Z3010⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1283 u91 91) u121 121),(R (R Z2115 u97 97) u121 121),Z3458⟩,⟨⟨Z625,Z4161,Z625,Z625⟩,(R Z1494 u95 95),(R u112 Z2358 112),Z3703⟩,⟨Z820,(R u34 (R u1 Z1666 1) 34),(R (R Z2726 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z261,Z3987,Z261,Z261⟩,(R u82 Z1121 82),Z1958,Z3196⟩,⟨⟨Z486,Z4075,Z486,Z486⟩,(R u82 Z1331 82),(R u98 Z2160 98),Z3517⟩,⟨(R Z667 u79 79),Z1513,(R u112 Z2472 112),Z3787⟩,⟨(R u82 Z903 82),(R Z1770 u43 43),Z2779,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3937 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R Z2883 u55 55)⟩,⟨⟨Z332,(R Z4019 u23 23),Z332,Z332⟩,Z1210,Z2021,(R u63 Z3268 63)⟩,⟨⟨Z568,Z4113,Z568,Z568⟩,Z1403,(R u107 Z2258 107),Z3602⟩,⟨Z720,Z1541,(R u98 (R u82 Z2583 82) 98),Z3832⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,Z1032,Z1886,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z391,(R Z4040 u91 91),Z391,Z391⟩,Z1234,(R u112 Z2055 112),Z3339⟩,⟨⟨Z611,(R Z4149 u124 124),Z611,Z611⟩,Z1453,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨Z783,Z1630,Z2664,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z3975 u79 79) u115 115),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1082 18),(R u34 Z1917 34),(R Z3016 u121 121)⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1293 18),(R u34 Z2125 34),Z3464⟩,⟨⟨Z632,(R (R Z4165 u121 121) u124 124),Z632,Z632⟩,(R (R Z1499 u95 95) u125 125),Z2365,Z3735⟩,⟨(R Z824 u79 79),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z3896⟩⟩,⟨⟨⟨Z282,Z4002,Z282,Z282⟩,Z1167,(R Z1982 u55 55),(R Z3200 u61 61)⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,Z1343,(R u107 Z2198 107),Z3546⟩,⟨Z681,Z1519,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3801⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),Z2787,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3923 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,(R u34 Z1802 34),Z2800⟩,⟨⟨(R Z296 u66 66),Z4008,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z1991,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z510 u66 66),Z4095,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1363 u59 59),(R u123 (R u107 Z2212 107) 123),Z3574⟩,⟨Z693,Z1528,Z2488,Z3809⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1854,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R Z348 u79 79),(R Z4027 u23 23),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1215,Z2040,Z3318⟩,⟨⟨Z588,(R Z4130 u121 121),Z588,Z588⟩,Z1411,Z2294,Z3617⟩,⟨Z745,(R u63 Z1557 63),Z2610,Z3840⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3961 u79 79),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1053,(R Z1899 u97 97),Z2971⟩,⟨⟨Z403,(R Z4046 u91 91),Z403,Z403⟩,Z1247,Z2070,Z3412⟩,⟨⟨Z616,(R Z4154 u115 115),Z616,Z616⟩,(R Z1470 u61 61),Z2337,Z3680⟩,⟨Z794,Z1649,(R (R Z2695 u115 115) u124 124),Z3876⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3980 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u98 Z1937 98),(R Z3092 u59 59)⟩,⟨⟨(R u65 Z450 65),Z4065,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),(R u98 Z2145 98),Z3491⟩,⟨Z651,Z1504,(R u112 Z2371 112),Z3749⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1740 98),Z2757,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3928,(R u65 Z29 65),(R u65 Z29 65)⟩,Z949,(R u98 Z1826 98),Z2805⟩,⟨⟨Z305,(R Z4012 u121 121),Z305,Z305⟩,Z1197,(R (R Z2008 u111 111) u119 119),(R Z3229 u128 128)⟩,⟨⟨Z518,Z4104,Z518,Z518⟩,Z1394,Z2239,Z3582⟩,⟨Z701,Z1533,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),Z1867,(R Z2911 u128 128)⟩,⟨⟨Z375,(R (R Z4031 u23 23) u121 121),Z375,Z375⟩,Z1222,Z2044,Z3324⟩,⟨⟨Z594,(R Z4142 u115 115),Z594,Z594⟩,Z1415,(R Z2302 u61 61),Z3633⟩,⟨Z749,(R u63 Z1569 63),(R (R Z2620 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3965 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1065,(R Z1904 u97 97),Z2989⟩,⟨⟨(R u1 Z411 1),Z4050,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1256,(R u107 Z2091 107),Z3451⟩,⟨⟨Z620,Z4158,Z620,Z620⟩,Z1479,(R Z2351 u48 48),Z3688⟩,⟨Z817,(R (R Z1656 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3984 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),(R u98 Z1944 98),Z3177⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3498⟩,⟨Z664,Z1509,(R u63 Z2396 63),Z3773⟩,⟨(R u18 (R Z900 u2 2) 18),Z1752,Z2768,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3934 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),(R u98 Z1836 98),(R Z2880 u55 55)⟩,⟨⟨Z318,Z4016,Z318,Z318⟩,Z1201,Z2014,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u107 Z547 107),Z4110,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1400,(R u107 Z2253 107),Z3595⟩,⟨Z716,Z1538,(R u34 (R u18 Z2560 18) 34),Z3829⟩⟩,⟨⟨⟨Z139,Z3953,Z139,Z139⟩,(R u82 Z1012 82),Z1880,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z386,(R Z4035 u91 91),Z386,Z386⟩,Z1228,(R u112 Z2052 112),Z3333⟩,⟨⟨Z601,Z4146,Z601,Z601⟩,(R (R Z1444 u91 91) u124 124),Z2320,Z3641⟩,⟨Z779,Z1618,Z2654,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3971 u79 79),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1074,(R u34 Z1911 34),(R (R Z3012 u121 121) u124 124)⟩,⟨⟨(R u1 Z423 1),Z4057,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1285 u91 91) u121 121),Z2117,Z3460⟩,⟨⟨Z628,(R Z4162 u121 121),Z628,Z628⟩,(R (R Z1495 u95 95) u125 125),(R u112 Z2359 112),Z3729⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1668 1) 34),Z2736,Z3885⟩⟩,⟨⟨⟨Z262,Z3988,Z262,Z262⟩,Z1126,Z1962,Z3197⟩,⟨⟨Z488,(R Z4076 u121 121),Z488,Z488⟩,(R u82 Z1332 82),(R u98 Z2161 98),Z3521⟩,⟨(R Z668 u79 79),Z1514,(R u112 Z2474 112),Z3789⟩,⟨(R u82 Z906 82),(R u107 Z1777 107),Z2781,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3938 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),(R u98 Z1840 98),(R Z2884 u55 55)⟩,⟨⟨Z336,(R Z4020 u23 23),Z336,Z336⟩,Z1211,Z2027,(R u63 Z3269 63)⟩,⟨⟨Z569,Z4126,Z569,Z569⟩,Z1404,(R u112 Z2262 112),Z3604⟩,⟨Z723,Z1542,(R u98 (R u82 Z2586 82) 98),Z3833⟩⟩,⟨⟨⟨Z184,Z3957,Z184,Z184⟩,Z1043,Z1892,Z2965⟩,⟨⟨Z398,(R Z4042 u91 91),Z398,Z398⟩,Z1235,Z2056,Z3341⟩,⟨⟨Z612,(R Z4150 u124 124),Z612,Z612⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3654⟩,⟨Z785,Z1631,Z2665,Z3868⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3976 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1083 18),(R u34 Z1922 34),Z3082⟩,⟨⟨(R u65 Z443 65),Z4061,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1299 18),(R u34 Z2126 34),Z3465⟩,⟨⟨Z633,(R Z4166 u121 121),Z633,Z633⟩,Z1500,(R u112 Z2367 112),Z3738⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z287,Z4004,Z287,Z287⟩,(R Z1176 u95 95),(R Z1983 u55 55),(R Z3201 u61 61)⟩,⟨⟨Z498,Z4083,Z498,Z498⟩,Z1344,(R u123 (R u107 Z2199 107) 123),Z3550⟩,⟨Z687,Z1520,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3803⟩,⟨(R u82 Z912 82),(R (R Z1795 u97 97) u115 115),Z2788,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u34 Z1810 34),Z2801⟩,⟨⟨(R Z298 u66 66),Z4009,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z1997,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z512,(R Z4097 u121 121),Z512,Z512⟩,(R Z1364 u59 59),(R u123 (R u107 Z2216 107) 123),Z3575⟩,⟨Z694,Z1529,Z2499,Z3810⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3943 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z1855,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z353,(R (R Z4028 u23 23) u115 115),Z353,Z353⟩,Z1216,Z2041,Z3319⟩,⟨⟨Z590,(R Z4131 u124 124),Z590,Z590⟩,Z1412,(R Z2297 u61 61),Z3619⟩,⟨Z746,(R u63 Z1560 63),(R (R Z2615 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3962 u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1058,(R Z1900 u97 97),Z2972⟩,⟨⟨Z404,(R (R Z4047 u91 91) u121 121),Z404,Z404⟩,Z1248,Z2083,Z3432⟩,⟨⟨Z617,(R (R Z4155 u115 115) u121 121),Z617,Z617⟩,(R Z1471 u61 61),Z2339,Z3682⟩,⟨Z814,(R Z1653 u95 95),(R (R Z2697 u115 115) u124 124),Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3981 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R u98 Z1938 98),(R Z3093 u59 59)⟩,⟨⟨(R u65 Z452 65),Z4067,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3493⟩,⟨Z652,Z1506,Z2374,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1742 98),Z2761,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z967 u91 91) u115 115),(R u98 Z1827 98),Z2859⟩,⟨⟨Z307,(R Z4013 u124 124),Z307,Z307⟩,Z1198,(R (R Z2009 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨⟨Z524,Z4107,Z524,Z524⟩,Z1395,Z2243,Z3589⟩,⟨Z703,Z1534,Z2541,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),Z1868,Z2920⟩,⟨⟨Z377,(R (R Z4032 u23 23) u124 124),Z377,Z377⟩,Z1223,(R u112 Z2045 112),Z3325⟩,⟨⟨Z595,Z4143,Z595,Z595⟩,Z1432,Z2307,Z3635⟩,⟨Z750,(R u63 Z1572 63),Z2647,Z3858⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3966 u79 79),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1069,Z1905,Z2990⟩,⟨⟨(R u1 Z417 1),Z4051,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1260,(R u107 Z2094 107),Z3452⟩,⟨⟨Z621,(R Z4159 u121 121),Z621,Z621⟩,Z1481,(R u112 Z2356 112),Z3691⟩,⟨(R u112 Z818 112),(R (R Z1657 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z244,Z3985,Z244,Z244⟩,(R u82 Z1119 82),(R u98 Z1948 98),Z3194⟩,⟨⟨Z472,(R Z4073 u115 115),Z472,Z472⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3500⟩,⟨(R Z665 u79 79),Z1510,(R u63 Z2398 63),Z3774⟩,⟨(R u82 Z901 82),Z1765,Z2776,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u98 Z1837 98),(R Z2881 u55 55)⟩,⟨⟨(R Z323 u23 23),(R (R Z4017 u23 23) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1202,Z2017,(R u63 Z3265 63)⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4111 u121 121),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1401,(R u112 (R u107 Z2254 107) 112),Z3596⟩,⟨Z718,Z1539,(R u34 (R u18 Z2561 18) 34),Z3830⟩⟩,⟨⟨⟨Z158,Z3954,Z158,Z158⟩,Z1021,Z1881,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z387,(R Z4036 u91 91),Z387,Z387⟩,Z1229,Z2053,Z3335⟩,⟨⟨Z606,(R Z4147 u121 121),Z606,Z606⟩,Z1447,(R (R Z2323 u111 111) u125 125),Z3644⟩,⟨Z780,Z1628,Z2655,Z3862⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3973 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R u34 Z1912 34),(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R u1 Z426 1),Z4058,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R u34 Z2119 34),Z3462⟩,⟨⟨Z630,(R Z4163 u124 124),Z630,Z630⟩,(R (R Z1496 u95 95) u125 125),Z2361,Z3732⟩,⟨(R u112 Z822 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z276,Z3994,Z276,Z276⟩,Z1156,Z1965,(R Z3198 u61 61)⟩,⟨⟨Z489,(R Z4077 u124 124),Z489,Z489⟩,(R u82 Z1334 82),(R u98 Z2163 98),Z3524⟩,⟨(R Z670 u79 79),Z1515,(R u112 Z2476 112),Z3792⟩,⟨(R u82 Z907 82),Z1779,Z2782,(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),(R u98 Z1841 98),Z2897⟩,⟨⟨Z342,(R Z4022 u23 23),Z342,Z342⟩,Z1212,Z2030,(R u63 Z3271 63)⟩,⟨⟨Z572,(R Z4127 u115 115),Z572,Z572⟩,Z1406,(R u112 Z2267 112),Z3613⟩,⟨Z725,Z1547,(R u98 (R u82 Z2587 82) 98),Z3835⟩⟩,⟨⟨⟨Z185,(R Z3958 u121 121),Z185,Z185⟩,(R Z1044 u23 23),Z1893,Z2966⟩,⟨⟨Z399,(R Z4043 u91 91),Z399,Z399⟩,Z1236,(R u112 Z2057 112),Z3385⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,Z1464,(R (R Z2328 u111 111) u125 125),Z3661⟩,⟨Z788,Z1643,Z2671,Z3873⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3977 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1087 18),Z1929,Z3085⟩,⟨⟨(R u65 Z446 65),(R Z4062 u121 121),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1303 18),(R u34 Z2131 34),Z3467⟩,⟨⟨Z634,(R Z4167 u124 124),Z634,Z634⟩,Z1501,(R u112 Z2368 112),Z3739⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1736 98),Z2753,Z3899⟩⟩,⟨⟨⟨Z288,(R Z4005 u115 115),Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),(R Z1984 u55 55),Z3222⟩,⟨⟨(R Z506 u66 66),Z4088,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1349,(R u123 (R u107 Z2204 107) 123),Z3559⟩,⟨Z690,Z1521,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3805⟩,⟨(R u82 Z914 82),Z1799,Z2793,(R Z3919 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3925,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z938 u23 23),(R u34 Z1811 34),Z2802⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,Z1182,(R (R Z2005 u111 111) u119 119),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z513,(R Z4099 u124 124),Z513,Z513⟩,(R Z1366 u59 59),(R (R u107 Z2218 107) u111 111),Z3578⟩,⟨Z695,Z1530,Z2511,Z3813⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3944 u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z1860,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z356,(R Z4029 u23 23),Z356,Z356⟩,Z1217,(R u112 Z2042 112),Z3321⟩,⟨⟨Z591,Z4132,Z591,Z591⟩,Z1413,(R Z2299 u61 61),Z3620⟩,⟨Z747,(R u63 Z1563 63),(R (R Z2616 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3963 u23 23) u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1063,(R Z1901 u97 97),Z2977⟩,⟨⟨Z405,(R (R Z4048 u91 91) u124 124),Z405,Z405⟩,Z1251,(R Z2086 u43 43),Z3439⟩,⟨⟨Z618,(R (R Z4156 u115 115) u124 124),Z618,Z618⟩,(R Z1473 u61 61),Z2348,Z3684⟩,⟨Z815,(R (R Z1654 u95 95) u128 128),Z2700,Z3879⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3982 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R u98 Z1942 98),(R Z3094 u59 59)⟩,⟨⟨Z455,Z4069,Z455,Z455⟩,(R u82 Z1322 82),(R u98 Z2151 98),Z3495⟩,⟨Z654,Z1507,Z2375,Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2762,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3932,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z969 u91 91) u115 115),(R u98 Z1828 98),Z2871⟩,⟨⟨Z309,(R Z4014 u124 124),Z309,Z309⟩,Z1199,(R (R Z2010 u111 111) u119 119),(R u63 Z3236 63)⟩,⟨⟨Z529,(R Z4108 u115 115),Z529,Z529⟩,Z1398,(R (R Z2245 u43 43) u48 48),Z3591⟩,⟨Z707,Z1535,(R u34 (R u18 Z2551 18) 34),Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1010 82),Z1872,Z2921⟩,⟨⟨Z379,(R Z4033 u23 23),Z379,Z379⟩,Z1225,(R u112 Z2046 112),Z3327⟩,⟨⟨Z596,Z4144,Z596,Z596⟩,Z1437,Z2309,Z3637⟩,⟨Z777,Z1606,Z2652,Z3859⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3967 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,(R u34 Z1906 34),Z2991⟩,⟨⟨(R u1 Z420 1),Z4053,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1267,(R u107 Z2103 107),Z3456⟩,⟨⟨Z622,(R Z4160 u124 124),Z622,Z622⟩,Z1490,(R u112 Z2357 112),Z3697⟩,⟨(R u112 Z819 112),(R u34 (R u1 Z1663 1) 34),(R (R Z2724 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z249,Z3986,Z249,Z249⟩,(R u82 Z1120 82),(R u98 Z1949 98),Z3195⟩,⟨⟨(R Z483 u2 2),Z4074,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3505⟩,⟨(R Z666 u79 79),Z1512,(R u63 Z2402 63),Z3784⟩,⟨(R u82 Z902 82),(R Z1768 u43 43),Z2778,(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u98 Z1838 98),(R Z2882 u55 55)⟩,⟨⟨Z329,(R Z4018 u23 23),Z329,Z329⟩,(R Z1205 u23 23),Z2018,(R u63 Z3266 63)⟩,⟨⟨Z565,(R Z4112 u124 124),Z565,Z565⟩,Z1402,(R u112 (R u107 Z2256 107) 112),Z3601⟩,⟨Z719,Z1540,(R u98 (R u82 Z2577 82) 98),Z3831⟩⟩,⟨⟨⟨Z159,(R Z3955 u115 115),Z159,Z159⟩,Z1023,Z1882,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z388,(R Z4038 u91 91),Z388,Z388⟩,Z1231,(R u112 Z2054 112),Z3337⟩,⟨⟨Z607,(R Z4148 u121 121),Z607,Z607⟩,Z1452,(R Z2324 u111 111),Z3651⟩,⟨Z782,Z1629,Z2656,Z3864⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3974 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R u34 Z1916 34),(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z4059 u115 115),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R u34 Z2122 34),Z3463⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,(R (R Z1497 u95 95) u125 125),Z2363,Z3733⟩,⟨(R u112 Z823 112),(R u34 Z1719 34),(R (R Z2748 u119 119) u125 125),Z3895⟩⟩,⟨⟨⟨Z281,Z3998,Z281,Z281⟩,Z1158,(R Z1979 u55 55),(R Z3199 u61 61)⟩,⟨⟨Z495,Z4078,Z495,Z495⟩,Z1337,Z2166,Z3525⟩,⟨Z671,Z1516,(R u112 Z2479 112),Z3800⟩,⟨(R u82 Z909 82),(R u107 Z1781 107),Z2783,(R Z3916 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z3940 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z985 18),Z1850,Z2898⟩,⟨⟨Z345,(R Z4024 u23 23),Z345,Z345⟩,Z1213,(R Z2037 u48 48),(R u63 Z3273 63)⟩,⟨⟨Z574,Z4128,Z574,Z574⟩,Z1407,Z2276,Z3614⟩,⟨Z735,Z1551,Z2597,Z3837⟩⟩,⟨⟨⟨Z186,(R Z3959 u124 124),Z186,Z186⟩,(R Z1046 u23 23),Z1894,Z2968⟩,⟨⟨Z400,(R (R Z4044 u91 91) u115 115),Z400,Z400⟩,Z1239,Z2060,Z3397⟩,⟨⟨Z614,Z4152,Z614,Z614⟩,Z1468,Z2329,Z3670⟩,⟨Z789,Z1644,Z2673,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3978 u79 79) u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),(R u98 Z1932 98),Z3086⟩,⟨⟨(R u65 Z447 65),(R Z4063 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1305 18),(R u34 Z2134 34),Z3488⟩,⟨Z643,Z1502,(R u112 Z2369 112),Z3741⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1737 98),Z2755,(R Z3900 u23 23)⟩⟩,⟨⟨⟨Z289,(R Z4006 u115 115),Z289,Z289⟩,(R Z1178 u119 119),Z1985,Z3223⟩,⟨⟨(R Z507 u66 66),(R Z4091 u115 115),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1352,(R u123 (R u107 Z2206 107) 123),Z3560⟩,⟨Z691,Z1525,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3806⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1800 34),Z2794,Z3920⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
