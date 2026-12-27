import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 1085497268139327664) (lf 15704965226)) (node (lf 14161436819) (lf 1630279) (lf 3326223) (lf 133056342933606)) (node (lf 2214797329) (lf 16443416787) (lf 3178861) (lf 2214797329)) (node (lf 129204227498123) (lf 1612345848116297766) (lf 131951596797976) (lf 129204227498123))) (node (node (lf 13355835527) (lf 101167352037526) (lf 68727597867093) (lf 16644522104)) (node (lf 12282175639) (lf 14564270217) (lf 3375425) (lf 12282175639)) (node (lf 1859747) (lf 66526963769431) (lf 3309941) (lf 1859747)) (node (lf 11611234445) (lf 132506789404841) (lf 128653330300956) (lf 11611234445))) (node (node (lf 13624500363) (lf 103916399583387) (lf 2039929) (lf 786518)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3359063) (lf 7969822190145161576584)) (node (lf 127005338443943) (lf 53332555817037) (lf 83572547584016) (lf 127005338443943)) (node (lf 1450033) (lf 129758144512170) (lf 1335397) (lf 1450033))) (node (node (lf 6493974569610265067656) (lf 1135011022027194524) (lf 139104597409980) (lf 16912449626)) (node (lf 8117414157133615939732) (lf 62128917192783) (lf 3473761) (lf 8117414157133615939732)) (node (lf 12416524455) (lf 106994141352965631956762658) (lf 138548129792016) (lf 12416524455)) (node (lf 102816619602099) (lf 130307900154029) (lf 1876142) (lf 102816619602099)))) (node (node (node (lf 1204363) (lf 16443187381) (lf 1666395090623021106) (lf 16912924796)) (node (lf 46731190542357) (lf 47834057990151) (lf 3522845) (lf 138554572243056)) (node (lf 10805813401) (lf 14564368533) (lf 3408241) (lf 10805813401)) (node (lf 129205167022219) (lf 127558852821190) (lf 10469269532) (lf 129205167022219))) (node (node (lf 7305658333200028598407) (lf 8120639513) (lf 139104933028083) (lf 786499)) (node (lf 819738705199775878) (lf 58829979639883) (lf 3178821) (lf 819738705199775878)) (node (lf 1482915) (lf 136903762026649) (lf 3424633) (lf 1482915)) (node (lf 15906250925) (lf 136905372803241) (lf 1425443) (lf 15906250925))) (node (node (lf 1171471) (lf 103366643761306) (lf 136905641238713) (lf 15704342614)) (node (lf 1270030489893355530) (lf 14027432077) (lf 3490135) (lf 1270030489893355530)) (node (lf 127005875364007) (lf 68725987057693) (lf 11678122000) (lf 127005875364007)) (node (lf 132503030849709) (lf 68727060930667) (lf 16107462768) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 581699) (lf 3162371) (lf 16107044960)) (node (lf 1319055) (lf 114912656949392) (lf 3162467) (lf 1319055)) (node (lf 11879653513) (lf 1089997568963535010) (lf 11678187544) (lf 11879653513)) (node (lf 133603213615283) (lf 8855504637150434525356) (lf 16241770610) (lf 133603213615283)))) (node (node (node (lf 1105927) (lf 9002857885867424759956) (lf 134156727894194) (lf 1523802)) (node (lf 954862087250813074) (lf 14027399367) (lf 3326245) (lf 954862087250813074)) (node (lf 1335331) (lf 47834326425623) (lf 3506545) (lf 1335331)) (node (lf 8633913990596238000266) (lf 127008761233574) (lf 12483526684) (lf 8633913990596238000266))) (node (node (lf 1812062219) (lf 101717107875993) (lf 139104664576181) (lf 704590)) (node (lf 84628054252200188107210772) (lf 13691871370) (lf 3342661) (lf 84628054252200188107210772)) (node (lf 1482925) (lf 136354006204568) (lf 3219847) (lf 1482925)) (node (lf 97318524510351) (lf 9150666052578913616040) (lf 1523747) (lf 97318524510351))) (node (node (lf 96216999387275) (lf 103916399665309) (lf 1121530463204868280) (lf 16912449622)) (node (lf 102814874558611) (lf 1504246261309063182) (lf 3440987) (lf 102814874558611)) (node (lf 8486285992611741450374) (lf 121510263619740) (lf 9664315408) (lf 8486285992611741450374)) (node (lf 132503030833297) (lf 68727060930605) (lf 1491118) (lf 132503030833297))) (node (node (lf 5570256915) (lf 11953940565911115726914) (lf 3293443) (lf 15436914790)) (node (lf 1237135) (lf 50033618214931) (lf 3408231) (lf 1237135)) (node (lf 15637749897) (lf 893029) (lf 10201186328) (lf 15637749897)) (node (lf 133603213598867) (lf 1657386792527724592) (lf 1491011) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 100617327796375) (lf 2007157) (lf 15436562534)) (node (lf 47830433718279) (lf 14564335817) (lf 3162419) (lf 47830433718279)) (node (lf 811043) (lf 1540278906820018198) (lf 3473779) (lf 811043)) (node (lf 7315267629) (lf 62129454243881) (lf 10469720092) (lf 7315267629))) (node (node (lf 11476787339) (lf 136901614182553) (lf 139104664330421) (lf 16107044942)) (node (lf 101715631349897) (lf 6241787981) (lf 3440975) (lf 101715631349897)) (node (lf 1368103) (lf 1558296054712582170) (lf 3441021) (lf 1368103)) (node (lf 96768768688294) (lf 1630362445917274154) (lf 1335382) (lf 96768768688294))) (node (node (lf 11745222795) (lf 139100906021021) (lf 1711436585662906428) (lf 15435874394)) (node (lf 33537319477275) (lf 53331750412365) (lf 3318163) (lf 33537319477275)) (node (lf 3825606697) (lf 1585320401054597152) (lf 15369109520) (lf 3825606697)) (node (lf 1080961229026295952) (lf 132507057873101) (lf 1425494) (lf 1080961229026295952))) (node (node (lf 12013723795) (lf 1745101) (lf 3482023) (lf 16242221170)) (node (lf 53328528777241) (lf 7852433491) (lf 3391851) (lf 53328528777241)) (node (lf 96218878664843) (lf 1941733) (lf 10201374744) (lf 96218878664843)) (node (lf 1482805) (lf 132506990739632) (lf 1491040) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 12148170901) (lf 1990771) (lf 16107618416)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 3522841) (lf 138553901154406)) (node (lf 53328528744465) (lf 14295916693) (lf 3309933) (lf 53328528744465)) (node (lf 102816082649227) (lf 1612345848116068390) (lf 133051108442136) (lf 102816082649227))) (node (node (lf 11208417415) (lf 100617260679318) (lf 68727597867061) (lf 16912957564)) (node (lf 100615582834823) (lf 15638012041) (lf 3506497) (lf 100615582834823)) (node (lf 10773348927599370633250) (lf 53332287348761) (lf 3252619) (lf 10773348927599370633250)) (node (lf 15906218155) (lf 136904835915977) (lf 133051376877596) (lf 15906218155))) (node (node (lf 24740957888523) (lf 102816351084699) (lf 1693419988130267224) (lf 827478)) (node (lf 1269787) (lf 15906480331) (lf 3408215) (lf 1269787)) (node (lf 100616656707719) (lf 68725987057755) (lf 85771570872336) (lf 100616656707719)) (node (lf 3288670225) (lf 129758144315562) (lf 1876131) (lf 3288670225))) (node (node (lf 7674638247921714299016) (lf 466977) (lf 139104597278908) (lf 1876064)) (node (lf 8117414157133615939724) (lf 53331750412305) (lf 3490145) (lf 8117414157133615939724)) (node (lf 11342766217) (lf 106994141370980030466244642) (lf 85772107743256) (lf 11342766217)) (node (lf 100617462112403) (lf 139104396091597) (lf 15436464230) (lf 100617462112403)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 134706483716275) (lf 1523779)) (node (lf 86321931657363) (lf 15436677319) (lf 3178789) (lf 136355683172466)) (node (lf 10805813393) (lf 16443482325) (lf 3441009) (lf 10805813393)) (node (lf 6862972516324592599178) (lf 127558852821158) (lf 10940022812) (lf 6862972516324592599178))) (node (node (lf 900812294115631238) (lf 11511308765289616048152) (lf 136905641320661) (lf 15704342595)) (node (lf 1253401) (lf 50033081278475) (lf 3195205) (lf 1253401)) (node (lf 1417385) (lf 136903761928345) (lf 3449251) (lf 1417385)) (node (lf 12684992653) (lf 136904835670185) (lf 1425571) (lf 12684992653))) (node (node (lf 43431850270727) (lf 102816283967642) (lf 136905574121688) (lf 16107044950)) (node (lf 10537361555) (lf 15906611405) (lf 3539287) (lf 10537361555)) (node (lf 127005338427527) (lf 139103053717661) (lf 12214992912) (lf 127005338427527)) (node (lf 97318524493969) (lf 68726792478765) (lf 16241680498) (lf 97318524493969))) (node (node (lf 1204243) (lf 614467) (lf 3195139) (lf 16241279072)) (node (lf 10403111055) (lf 1728595) (lf 3309923) (lf 10403111055)) (node (lf 15637815465) (lf 1089999767986790562) (lf 12215058456) (lf 15637815465)) (node (lf 102816619585683) (lf 9298240007367613317292) (lf 16644423800) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 134156727763122) (lf 1523808)) (node (lf 954862087519248530) (lf 14564270279) (lf 3211559) (lf 954862087519248530)) (node (lf 319523) (lf 1540279456911474758) (lf 3359091) (lf 319523)) (node (lf 1417261) (lf 1908841) (lf 10469531676) (lf 1417261))) (node (node (lf 2885804043) (lf 136901614297257) (lf 134706483601589) (lf 737358)) (node (lf 84628054252200188107210760) (lf 1679437) (lf 3440973) (lf 84628054252200188107210760)) (node (lf 1876141) (lf 136354006106264) (lf 3375485) (lf 1876141)) (node (lf 97318524477583) (lf 1925227) (lf 1523875) (lf 97318524477583))) (node (node (lf 9731956871) (lf 139100906021045) (lf 136904768684216) (lf 786522)) (node (lf 12550627475) (lf 1504246261309030414) (lf 3473755) (lf 12550627475)) (node (lf 8486322021408760414342) (lf 1585320401323098192) (lf 9664380944) (lf 8486322021408760414342)) (node (lf 132503030800529) (lf 110016382146554406048989228) (lf 1523886) (lf 132503030800529))) (node (node (lf 10403094675) (lf 1679561) (lf 3326211) (lf 15705350250)) (node (lf 87971266216078) (lf 16242082003) (lf 3457383) (lf 87971266216078)) (node (lf 1400875) (lf 958565) (lf 10201251864) (lf 1400875)) (node (lf 6863008549520194945170) (lf 1657386792259289136) (lf 1491022) (lf 6863008549520194945170)))) (node (node (node (lf 13355786375) (lf 828762948696850582) (lf 68727597867123) (lf 15704997994)) (node (lf 10268893331) (lf 15638077641) (lf 3277107) (lf 10268893331)) (node (lf 1368227) (lf 1777753) (lf 3506547) (lf 1368227)) (node (lf 7315365933) (lf 66527500755017) (lf 10469769244) (lf 7315365933))) (node (node (lf 13624270987) (lf 833265998702641304) (lf 9150688575524852891828) (lf 16643981390)) (node (lf 6789122479188201341064) (lf 7315529805) (lf 3457359) (lf 6789122479188201341064)) (node (lf 1324080283297005574) (lf 1558295504352788506) (lf 3473789) (lf 1324080283297005574)) (node (lf 96768768688270) (lf 1630361895557480490) (lf 737315) (lf 96768768688270))) (node (node (lf 11745222791) (lf 139100905971869) (lf 1711436585126035516) (lf 15704342618)) (node (lf 85837127663781805736280084) (lf 62127843434573) (lf 3375457) (lf 85837127663781805736280084)) (node (lf 7046897705) (lf 12986944727638820388896) (lf 131951059927056) (lf 7046897705)) (node (lf 1080961228892078224) (lf 132507057873069) (lf 1425498) (lf 1080961228892078224))) (node (node (lf 14161207443) (lf 1876173) (lf 3547567) (lf 16644874360)) (node (lf 2214830097) (lf 102762974726248130400632852) (lf 3457387) (lf 2214830097)) (node (lf 129204361732267) (lf 2007269) (lf 15369175064) (lf 129204361732267)) (node (lf 7852171315) (lf 1085497268139327664) (lf 1491045) (lf 7852171315))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 1666395641519816786) (lf 16241836146)) (node (lf 15944596496403) (lf 56630151028807) (lf 3244315) (lf 133056611369066)) (node (lf 6509830169) (lf 14832836821) (lf 3285391) (lf 6509830169)) (node (lf 129205167055019) (lf 1612345298024710182) (lf 136349643374616) (lf 129205167055019))) (node (node (lf 13355901063) (lf 1515577) (lf 112434676543674628493180980) (lf 639043)) (node (lf 12282159251) (lf 1663051) (lf 3522881) (lf 12282159251)) (node (lf 1384611) (lf 66526426882073) (lf 3375481) (lf 1384611)) (node (lf 12685025453) (lf 136904835915945) (lf 136349911810076) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 103366643826858) (lf 1693419988130136120) (lf 1876054)) (node (lf 50029725442067) (lf 14832771277) (lf 3424599) (lf 50029725442067)) (node (lf 127005875314855) (lf 53332555816989) (lf 9663963152) (lf 127005875314855)) (node (lf 7583703057) (lf 129207784521898) (lf 15436374118) (lf 7583703057))) (node (node (lf 7674638256168252850316) (lf 401441) (lf 139104060407996) (lf 15435874400)) (node (lf 1319067) (lf 62127843434513) (lf 3514795) (lf 1319067)) (node (lf 15637749927) (lf 133606435250403) (lf 10200834072) (lf 15637749927)) (node (lf 133602945179827) (lf 139104396091565) (lf 15704899690) (lf 133602945179827)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 133605898215603) (lf 1523790)) (node (lf 99516339658901) (lf 13423403142) (lf 3195173) (lf 138554706460786)) (node (lf 10805780625) (lf 14832803989) (lf 3457393) (lf 10805780625)) (node (lf 8633913991695816810658) (lf 1044962122311188646) (lf 11678220316) (lf 8633913991695816810658))) (node (node (lf 900812294652502150) (lf 101717107974297) (lf 136905641320629) (lf 16107044931)) (node (lf 48929945346069) (lf 58829174300683) (lf 3260741) (lf 48929945346069)) (node (lf 1482921) (lf 136354006204616) (lf 3506553) (lf 1482921)) (node (lf 15906349229) (lf 8855486620552901755048) (lf 1490979) (lf 15906349229))) (node (node (lf 1215980696489771014) (lf 1548349) (lf 136905574121656) (lf 16241279062)) (node (lf 10537361547) (lf 15906480269) (lf 3359067) (lf 10537361547)) (node (lf 127005875298439) (lf 139103053652125) (lf 12483428368) (lf 127005875298439)) (node (lf 132503030849705) (lf 59930564993069) (lf 16644333688) (lf 132503030849705))) (node (node (lf 1812127763) (lf 680003) (lf 3227907) (lf 16643981408)) (node (lf 1269911) (lf 50033618231379) (lf 3342691) (lf 1269911)) (node (lf 12416524425) (lf 827491) (lf 12483493912) (lf 12416524425)) (node (lf 133603213631667) (lf 1974385) (lf 16912859260) (lf 133603213631667)))) (node (node (node (lf 4764852231) (lf 101717107957911) (lf 1099011914909499570) (lf 1523813)) (node (lf 1237015) (lf 15638012103) (lf 3309863) (lf 1237015)) (node (lf 352291) (lf 1540279456911474710) (lf 3391859) (lf 352291)) (node (lf 3288703019) (lf 66528037642343) (lf 10469621788) (lf 3288703019))) (node (node (lf 11476770955) (lf 136901614297241) (lf 139104933028053) (lf 786510)) (node (lf 119307817394327) (lf 5436448843) (lf 3359055) (lf 119307817394327)) (node (lf 1876149) (lf 1558296054712647754) (lf 3391869) (lf 1876149)) (node (lf 96218744414351) (lf 1630362445917470794) (lf 1335363) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 103916399599773) (lf 2072701) (lf 827482)) (node (lf 12550627467) (lf 1504245711217672206) (lf 3490139) (lf 12550627467)) (node (lf 3825541159) (lf 1585320401323098144) (lf 9664413712) (lf 3825541159)) (node (lf 797232803100295312) (lf 110016824868412175078228012) (lf 1425475) (lf 797232803100295312))) (node (node (lf 12013707411) (lf 1745097) (lf 3350935) (lf 16108003440)) (node (lf 1318945) (lf 14228807826) (lf 3506535) (lf 1318945)) (node (lf 1342096881098178570) (lf 1876195) (lf 10201284632) (lf 1342096881098178570)) (node (lf 8929043885775664726162) (lf 132507057856689) (lf 1491030) (lf 8929043885775664726162)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 66528306159701) (lf 16107651184)) (node (lf 100615582834835) (lf 14027399305) (lf 3211577) (lf 100615582834835)) (node (lf 1400995) (lf 53332287348821) (lf 3539315) (lf 1400995)) (node (lf 11879686315) (lf 66527500754985) (lf 15369207836) (lf 11879686315))) (node (node (lf 11476885643) (lf 1116994424494424216) (lf 9298262528114529304756) (lf 16912449614)) (node (lf 7969822190145161576596) (lf 100344827939109294114947084) (lf 3490127) (lf 7969822190145161576596)) (node (lf 100617059377319) (lf 1810525) (lf 3506557) (lf 100617059377319)) (node (lf 96768768655502) (lf 130307900334251) (lf 1335386) (lf 96768768655502))) (node (node (lf 1187857) (lf 139100905906333) (lf 139104664527037) (lf 16107044954)) (node (lf 6936696433977169445004) (lf 53331750412361) (lf 3408225) (lf 6936696433977169445004)) (node (lf 7046766601) (lf 1859683) (lf 133050571571216) (lf 7046766601)) (node (lf 1466419) (lf 139104127639757) (lf 1425504) (lf 1466419))) (node (node (lf 12013756563) (lf 1876181) (lf 3383707) (lf 16913309820)) (node (lf 53328528777233) (lf 14564368595) (lf 3506539) (lf 53328528777233)) (node (lf 102815948431499) (lf 1892455) (lf 126454038577176) (lf 102815948431499)) (node (lf 7852204085) (lf 132506990543024) (lf 1876150) (lf 7852204085))))) (node (node (node (node (lf 1335431) (lf 12685090997) (lf 1666395641519685682) (lf 16644489336)) (node (lf 29139004497941) (lf 56630687948871) (lf 3326235) (lf 133057014022256)) (node (lf 6509830161) (lf 16443449557) (lf 3375473) (lf 6509830161)) (node (lf 129204361715851) (lf 128108608643239) (lf 138548666662936) (lf 129204361715851))) (node (node (lf 13356032135) (lf 8120639529) (lf 112434676557187076642734132) (lf 704579)) (node (lf 12282159239) (lf 50033081294923) (lf 3547567) (lf 12282159239)) (node (lf 1417379) (lf 66526963769369) (lf 3408249) (lf 1417379)) (node (lf 11879686285) (lf 136905372803273) (lf 138548935098396) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 103366643826842) (lf 1693419987324829752) (lf 15435874390)) (node (lf 50029725442059) (lf 15906513101) (lf 3473751) (lf 50029725442059)) (node (lf 100617059360903) (lf 68725718605853) (lf 10939924496) (lf 100617059360903)) (node (lf 97318524526737) (lf 1941613) (lf 15704809578) (lf 97318524526737))) (node (node (lf 7674638256168252850312) (lf 1441184869865881632) (lf 1139544861982818492) (lf 15704342624)) (node (lf 1319063) (lf 62128917192721) (lf 3539297) (lf 1319063)) (node (lf 12416589993) (lf 1053968771944571042) (lf 10939990040) (lf 12416589993)) (node (lf 102816485367955) (lf 132507057627309) (lf 16107552880) (lf 102816485367955)))) (node (node (node (lf 89070240874630) (lf 16443154581) (lf 134156727894226) (lf 1523798)) (node (lf 117110136316053) (lf 7047028745) (lf 3309861) (lf 138555109113976)) (node (lf 88521156264080) (lf 16443416725) (lf 3482023) (lf 88521156264080)) (node (lf 8633859947400709554314) (lf 127558852591782) (lf 12215091228) (lf 8633859947400709554314))) (node (node (lf 1138699) (lf 136901614297269) (lf 139104664576213) (lf 16241279043)) (node (lf 31338296188951) (lf 129206375243915) (lf 3293509) (lf 31338296188951)) (node (lf 1876137) (lf 119311240331416) (lf 3187075) (lf 1876137)) (node (lf 97318524510375) (lf 9150634525732254580904) (lf 1491107) (lf 97318524510375))) (node (node (lf 9731956875) (lf 8389107741) (lf 136905573990584) (lf 16643981398)) (node (lf 12550643867) (lf 1504246261309063238) (lf 3391835) (lf 12550643867)) (node (lf 6715398561535624495238) (lf 138553297895628) (lf 9664225296) (lf 6715398561535624495238)) (node (lf 132503030849681) (lf 68727060930637) (lf 16912769148) (lf 132503030849681))) (node (node (lf 3422740499) (lf 811075) (lf 3260675) (lf 16912449632)) (node (lf 1269903) (lf 63228026216531) (lf 3359079) (lf 1269903)) (node (lf 15637881001) (lf 860261) (lf 10201096216) (lf 15637881001)) (node (lf 133602945163411) (lf 1657386792527921232) (lf 1523894) (lf 133602945163411)))) (node (node (node (lf 2617434119) (lf 101717107859607) (lf 133605831098546) (lf 1876154)) (node (lf 47830433718291) (lf 13490512009) (lf 3309867) (lf 47830433718291)) (node (lf 417827) (lf 1540279456911376406) (lf 3424627) (lf 417827)) (node (lf 7315234859) (lf 62129454243913) (lf 10469687324) (lf 7315234859))) (node (node (lf 10403045515) (lf 136901614280857) (lf 139104933028021) (lf 1876046)) (node (lf 101715631349909) (lf 6241755211) (lf 3408207) (lf 101715631349909)) (node (lf 1026919682631073954) (lf 1558296054712647706) (lf 3416479) (lf 1026919682631073954)) (node (lf 792729753094504590) (lf 1630362445917470762) (lf 1335374) (lf 792729753094504590))) (node (node (lf 11745239183) (lf 139100906021037) (lf 1711436585663037532) (lf 1876058)) (node (lf 1286173) (lf 1712209) (lf 3539291) (lf 1286173)) (node (lf 7046766631) (lf 1585320401323032608) (lf 9664462864) (lf 7046766631)) (node (lf 1080961229026328720) (lf 139104396091627) (lf 1425486) (lf 1080961229026328720))) (node (node (lf 10403111059) (lf 1876169) (lf 3449251) (lf 16241279077)) (node (lf 2214830105) (lf 1744981) (lf 3359083) (lf 2214830105)) (node (lf 102816082665643) (lf 1908965) (lf 10201333784) (lf 102816082665643)) (node (lf 8929061900174174208146) (lf 132506990739664) (lf 1491034) (lf 8929061900174174208146)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 68727329415221) (lf 16241868914)) (node (lf 10268893319) (lf 15638143177) (lf 3350935) (lf 10268893319)) (node (lf 1466531) (lf 53332287348809) (lf 3277173) (lf 1466531)) (node (lf 12684992683) (lf 136905372803303) (lf 126454307012636) (lf 12684992683))) (node (node (lf 13624369291) (lf 103916399648939) (lf 9298276040562678857908) (lf 737366)) (node (lf 7969822186296669536392) (lf 14027432139) (lf 3424597) (lf 7969822186296669536392)) (node (lf 96218610196615) (lf 53332555817045) (lf 3383707) (lf 96218610196615)) (node (lf 96218677297294) (lf 129758144512202) (lf 1335392) (lf 96218677297294))) (node (node (lf 26940249612303) (lf 851282596235411612) (lf 139104597410012) (lf 16241279066)) (node (lf 8117288054694580748428) (lf 62127843434569) (lf 3440993) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 63229100089443) (lf 136349106503696) (lf 11879653543)) (node (lf 1378130076700524562) (lf 139104127639725) (lf 1425509) (lf 1378130076700524562))) (node (node (lf 14161240211) (lf 125358554317000) (lf 3211535) (lf 128658296356966)) (node (lf 6509830173) (lf 14832804051) (lf 3539307) (lf 6509830173)) (node (lf 129205167038635) (lf 1612345848116297798) (lf 128653061865496) (lf 129205167038635)) (node (lf 12416622771) (lf 132506722107568) (lf 15436529766) (lf 12416622771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3a348c1c50a91 0x14fc277469385c2 0x1de03b82468d2b 0x14a223dc47b0949) (w 0x14ac28544a58a56 0x61430946978a52 0x14ac26f46998bba 0xd6434ec5290d37)) (q (w 0x110a350c4450d3f 0x1a5429246a3872a 0x12bc26c848e8d4b 0x13ca353c2710246) (w 0x1aa61c284f388f2 0x88c355c161043d 0x1abe08485968d5b 0xec2358c0a1043d))) (q (q (w 0x14fc28346b382ca 0x1ade0c281be8d6b 0x1aba35cc1ed0489 0xc9c31f8573068a) (w 0x3d41ac83570642 0x47c0f8800e8d5f 0x126629784988d77 0x13ba35ec0190059)) (q (w 0xf0a35ac3ef0d6a 0x7241ed81bb0076 0x7fc0f946bf82f6 0x67c0d184608d83) (w 0x1b161eb83f68d87 0x104a363c1490715 0x14dc26e46c98852 0x16e400746cb8a6a)))) (q (q (q (w 0x1b3e02c800e8d9b 0x17b2368c5d10b5e 0x14ca2e7c5cf0d9e 0x139427146cf88fa) (w 0x12ee28784ba8da7 0x133225ec4e50979 0x1b5e26d86d58a7e 0x3a2dec5bd001d)) (q (w 0x16cc00745bf8b7e 0x1b6606580cd0b67 0x3a36dc1490371 0xdec22f45c38b86) (w 0x14ac26246dd86f2 0x1b8629f84c08dbf 0x12e22d7c5af001d 0x52411146e38dbe))) (q (q (w 0x17d419086068dcb 0x1b8426d46e78bf2 0x1bae29b85348dd3 0x48c24e85310919) (w 0x19142dc8136893b 0xde41bd84608b73 0x48c23a84908c8b 0x124601b81be88eb)) (q (w 0x91403e8213001e 0x113a376c1770492 0xdec20846ef8852 0x16fa379c3750de3) (w 0x175a37ac5dd0306 0x47c11146f780b2 0x34c2de46f98236 0x6140dc45bd81aa))))) (q (q (q (q (w 0x1bf60c283c28df7 0x104237fc6cb06b5 0xd941e047018852 0x1c1629f84b48e07) (w 0x1c26169870789b6 0x130c267c537099d 0x1a22386c3370e17 0x112a341c683073e)) (q (w 0x13cc263470f8852 0x1c4e0a4838e8e23 0x17b238ac149037d 0x8aa38bc58d049e) (w 0x1244124422b893a 0x16ac00744918306 0x1be637c800e893b 0x24a2dbc5b7001d))) (q (q (w 0x60c0dd47198406 0x54608d81508e37 0xff41fc829b075d 0xddc1bd844c8e3b) (w 0x1c860f5821e8e3f 0xa7c1ff409d813a 0x11e428647238532 0x176419085ea88f3)) (q (w 0x19bc1a386528a1b 0x6b41e147258b36 0x14fc27b4727833e 0x145e295851689ef) (w 0xfe2394c53f0a25 0x1b3c289472b878e 0x1cb629284468d9f 0x14a422c84770a71)))) (q (q (q (w 0x7fc103824688ef 0x11a629784688a73 0x1452397c41d0889 0x14dc27847318a6e) (w 0x10241c285158a2a 0x1cd618480928e67 0x3a39bc2a10055 0x142239cc0a7014a)) (q (w 0x6740c8473b8dd6 0x1cfe20d84588e7b 0xda6090837506d1 0x1d0601c803b0789) (w 0xd6c3a1c69d088d 0x1d161eb83c086b7 0x118a3a3c3d708bd 0x13ea3a4c33d0832))) (q (q (w 0x6940dd474b8a1e 0x57c0dd474d833e 0x13e629b84f88e9f 0xd6a3a8c3c707ed) (w 0x11121adc2e7072a 0x1a442f347538832 0x1d5e1e4845a8eab 0xfc23acc6e10a0d)) (q (w 0x1aac0a8475b8792 0x1d76182827e8d57 0xeba3afc13103b5 0xebe1fb83fd02d6) (w 0x10123b0c12b0479 0x9fa289c47d0a26 0x82421e476385fe 0x130a3b2c44b08a6)))))) (q (q (q (q (q (w 0xc9422247678a6e 0x75a3b5c41b0ed3 0xeb20ebc1d90256 0x766225844f02de) (w 0x88a3b6c187037d 0x159c007476f8d56 0x142e28583f28acf 0x11f623e853308b5)) (q (w 0x9c400084690951 0x12a60b3813688d3 0x1d92092c125001d 0x88a3b8c44b06f6) (w 0x7b4125477383da 0x1dde183845e8eeb 0xa321b3c37506cd 0xb9c1ac47798526))) (q (q (w 0x1df627285108ef7 0x113a3bfc30b081d 0x17b23c0c44b02de 0x7b420b478388c6) (w 0x1e1e0f1821e8f0b 0x1e2615382ab08d1 0x1e2e14d8291071d 0x117c10381ad026d)) (q (w 0x13323c6c44f0f02 0x17d223ec33508fa 0xd4a3c7c5f705de 0xe7c1ff47918e0e) (w 0xc5c37483588f27 0x1d9421684a88f2b 0x11a2254c44b08a6 0x134a234c2f105da)))) (q (q (q (w 0xeec19a84fb0a1e 0x912287c2a909f7 0x111a3cbc205041a 0x1a7e1ca83270d3e) (w 0xd523a7c74f037d 0x1e6e19b87998dae 0x135420284e50a35 0x1df63be84e28f3b)) (q (w 0xfaa3cfc1ed0821 0x57c12483ff08ba 0x8140a781f30256 0x1e861ef843e88bb) (w 0x514109813708a6 0x103c20b820508ba 0xa5414882f50716 0xf04146877904ea))) (q (q (w 0xf6c1d8445d86ca 0x10cc21581370f47 0x4dc22787a28f4b 0x104417e81e50426) (w 0x59413f87a5081e 0x8143d081368f47 0xe8c17a840f082e 0x5940a787a304ea)) (q (w 0x17842d583890722 0xabc01f845d06ca 0x17842d583c50782 0x3ca157c00906ca) (w 0xb3a22ec04f021a 0x1e8e1ac87a18e0e 0x4da3d2c3d70bd9 0x7640ff87a787b6))))) (q (q (q (q (w 0x179a3d4c44f0f02 0x1a6c1aa47a58f4a 0x3fc2c6469b898a 0x6243ba47ab819a) (w 0x5141d0838a8f5b 0x10cc217813707d6 0xd94157840f0302 0x60613c85e10b56)) (q (w 0x174a157c32706a9 0x5423d6c5d10f5a 0xd8c1bf415182be 0x7b42e947af89d6) (w 0x1ece21584130f63 0xce400b839b0f11 0x13341c2837f062e 0x139429f84f50982))) (q (q (w 0x1e6c27184db05e2 0x176c2c6834506aa 0x16a42ea850d019a 0x175c14380c30bbe) (w 0x12523dac5eb0bb2 0x55c09d847109b2 0x55e1c2837f0002 0xd7417b87b50bb9)) (q (w 0x6042f1803d078a 0x6043d585dc8303 0x6062e887ad0f66 0x6060c0803f0f59) (w 0xf1435d81a30315 0x5441ff4495882e 0x179c1c982d7043a 0x1a8c2218353044a)))) (q (q (q (w 0x14dc29384dd088a 0x178c1a184570a6a 0x17742f5850d0bb6 0x1064215842f0bda) (w 0xd942e881ef0826 0x60400783c7092a 0x60413c82b10b56 0x17b412c858c82a3)) (q (w 0x1e0c0c0c343068a 0x4da24ac33d0686 0x50c12284330e4e 0x7b43b983bd0826) (w 0x12c413847838f0a 0x3d405e85688963 0xd5418b8225015e 0x149c26e84c3088a))) (q (q (w 0xd0c22b85350a6e 0xc1c217830f0bda 0xb843d240af8832 0x1e961aa83590686) (w 0x16ac39c87830ba5 0x1ce62e880030bc2 0x25429a8767062d 0x17b41a180af08ae)) (q (w 0x542057c419085e 0x9e415847398e72 0x5460a880030e72 0x1ce63c087a703b1) (w 0xe541bf86a5088d 0xdfa3b3c5e30bce 0x139426446b58d6a 0x1e0e0c486ba8993))))))) (q (q (q (q (q (q (w 0x7ce0f980090315 0xfba3d3c2d7059d 0x179c1ca86a30d2e 0x14f422d47ab8bc6) (w 0x1eb61aa84e309ca 0x1eae2f382e10f55 0x1ece1f7877d06a5 0xd4c1c9831b08a5)) (q (w 0x1ed62eb82e107de 0x3d40e080650a91 0x1eca02fc04900be 0x1ede2f583950a1a) (w 0x14dc26e85090f69 0x10fc22b82330a6a 0x4dc2f6840f0832 0x1eca3dac5e10b56))) (q (q (w 0x8cc226831b0726 0x175c17087b703b2 0x79409b87b50816 0xf841e385ab0ba2) (w 0xd0c1ec85e30bce 0x54413f83dd0bda 0x1a434847b58bc2 0x10b4229813702da)) (q (w 0xe4c1ca81c10bd6 0xfbc1f880f50636 0x175c170835706a6 0x14d429b84dd0a12) (w 0x1ed4209841908ae 0xb1c1e385ab0686 0x178c2f382cd07c2 0x9fc1ee85ed07b2)))) (q (q (q (w 0x14262ee85e102a2 0x176a348c3930d69 0x1e0c0f945098a12 0xe241c58027028a) (w 0x81409b843f074a 0xd942078417078a 0xb0c1ee83e10a12 0x17842d5815104fe)) (q (w 0x7ce36b835682a3 0xa1c1f787590625 0x3842c6450985c2 0x3d412680c301b2) (w 0x13443d2845b066e 0x14fc29584db0a66 0xa1c18984c1098a 0x17c16940d98bae))) (q (q (w 0x141c25c835907e2 0x131429f852b09b6 0x17e17083130982 0x13ac22983630d21) (w 0x12bc09b84d90472 0x7642b48271085a 0xfc618f8323063a 0x143225cc7b1043d)) (q (w 0xa1c02f831b07e2 0xf8416685d705c2 0x16a42ea82b3058e 0x100c2f085df0b56) (w 0x54417583c70766 0x17e2ec85e70bc6 0x109425784d90a41 0x14242eb43f184e2))))) (q (q (q (q (w 0x7642f5850d072a 0x17c13f82fd0602 0xbac1e385e10bb2 0x17e2f385e302a2) (w 0x882212c39506fd 0x17c2ee44c582ce 0xef412285d280bf 0x1ce43d482070822)) (q (w 0xc0417e85ab089e 0x178402f83d904fe 0x1b7c18a44eb82a2 0x143406c450989be) (w 0xbac1e3834309d6 0x17b42ed82ff0606 0xf6413f85d907ae 0x178c0a885e100be))) (q (q (w 0x1ec10f405f8bba 0xe2c0b0845281b3 0xf8409b4303874a 0x13ae180842d04fe) (w 0x14861b28303089e 0xf12348c1ff026d 0x5141c546b58316 0x10423acc3a50e73)) (q (w 0x118a3c1c42d03ca 0x9fc17e82ff0f1a 0x15223c6c3dd0852 0xd5417380f500d2) (w 0x14d429b84dd06a6 0x1742034c34308ae 0x17c1b284eb0eb2 0x115e2d585e102a2)))) (q (q (q (w 0xe2c0b1815f00d1 0x9fc1d282c7059a 0xf1c20c830109d6 0x1e342f6805f06ca) (w 0x1a62d585e102a2 0x136c1a982e10bad 0xa9419a84cd0a7e 0x9e41f581a3078a)) (q (w 0x1a4208808105ea 0x179c02f836505d6 0x5443c685ed0686 0x1c5a034c5ab0bc2) (w 0x8d43608249019e 0x11f42ec83230ad2 0x68c0d683c5054a 0x10440ff8081026e))) (q (q (w 0xc6c22b83030a42 0xbac1e3834300d2 0x1e342f6805f06ca 0x17742d585e102a2) (w 0x9c14640698bb6 0xe42181c3890716 0xfba1f5c3890d66 0x175c18182e10726)) (q (w 0xc4c260853f0a0e 0xbac1e385d90a1a 0xfac14085e702a2 0x178402f836500d2) (w 0xac435a40698bba 0xa340a7839087d7 0x7940f483eb0006 0xd9418183a1026e)))))) (q (q (q (q (q (w 0xf6413f83010822 0x17842d5806907b6 0x17e02f836502a2 0xf0a034c42908bd) (w 0x13643d74151854a 0x42348471072e 0xc5c15582f10026 0x130434982d30626)) (q (w 0x139429f84f5096a 0xa1c1a984e309b6 0x5941d643eb85c2 0x8d405084b888af) (w 0x10b40f2841288d3 0x114c22b82208973 0x15a42e882350142 0xd0c1f5831b0646))) (q (q (w 0x177c2d485d50bba 0x17642f385e30bc2 0xecc20184cd8bae 0x13ae2f0827f0566) (w 0x141e18b86e906a5 0x175a275c4eb0bb5 0xc6c2ed85dd07d6 0x10a403481d9067a)) (q (w 0x17542ec84eb0bda 0xecc20185df0b52 0x9fc15985e300be 0x9c2275c5e70bc2) (w 0xdfc26c8285095e 0x103c091835d091e 0x1064210842302b2 0x1444351844707e6)))) (q (q (q (w 0x138c272852d09ea 0xe543d9835307a2 0x81421f415985c2 0x142a142c40f082e) (w 0x14a41ea852b0332 0x14bc22187ab0a02 0xd8c20784e90832 0x177c2d485d506ba)) (q (w 0x178c1ca83b30806 0xd620ccc5e705c2 0x13bc29f84db04c6 0x178c1ca837f0ece) (w 0x664131c5e705c2 0x175a0ccc5d7050e 0x16a42ea834302b2 0x17ac15985e30bbe))) (q (q (w 0xacc2f1850d0332 0x17742ec85eb0bce 0x176c2f0827f09d6 0xfdc1d4813682b3) (w 0xb0416282010e4e 0x10a4034841308c2 0xb4438383568333 0x174422482208567)) (q (w 0xd7409c8095081e 0x13041bf8383062e 0x136c272853f09ea 0x17421eac39309c6) (w 0x15240e881370972 0xea41ea835305c6 0x17842d583f707fa 0x8e411041d1850e))))) (q (q (q (q (w 0x12e409c832f026e 0x6742e883850952 0xd7427283f909ea 0xf0c04a84e307aa) (w 0xafc2838353077e 0x17741a181d105ae 0x17c13f81990bda 0x176414385ab0bc2)) (q (w 0x15a423485d08333 0x17640cc84218646 0x5642f185dd0bae 0xbc417687888333) (w 0xb3c189839b002e 0x12d4260837f070a 0x136c272853f09ea 0xa1c1a9850709c6))) (q (q (w 0x119412c85d2802f 0xd0c1a285ed0b1a 0xd742ec850d002e 0xb142eb83bf0bba) (w 0x17ac1d782d7057e 0x177c2d485d50332 0x178413f85e300be 0x1c241ac415982b2)) (q (w 0x5660ac85da8333 0x174221fc4e509a9 0x1e4434944698f62 0x133414382e1054e) (w 0x179c0ec831b0bae 0x10ac2f184030bc2 0x1a420ecc3430bb2 0xfe422681d3033a)))) (q (q (q (w 0xb5c174835307aa 0x104c2f085ab03a2 0x178c21085d7050e 0x1e841a942a78686) (w 0x108414381d105ae 0xa9c1e182a50bae 0x9e402f83b303b2 0x178c2ec81590856)) (q (w 0x174a0e8c5dd0686 0x8043c0813704ae 0x17b40348461060a 0x17c2f085ab03a2) (w 0x176c0ac842b0826 0xd0c1e783ea83a3 0xa9e02082b083b3 0x110a1eac3c1077e))) (q (q (w 0xfec29b83930a4e 0x4dc22c81d30a6a 0x140c1e981930336 0x9c42a484af09b2) (w 0xb5c16e82d905c6 0x7641ae85e7002e 0x16a42ea85d707aa 0xecc2f085df0b56)) (q (w 0xd7413141938686 0x66e2f18287081e 0xcf41a1845f0bd9 0x177c2d485d5002e) (w 0x66c1d782d70bb6 0x17842eb85dd0a1a 0xd742ec85eb0bc6 0x5e02f81d1081e)))))))) (q (q (q (q (q (q (q (w 0x9e42018193015d 0x17b4219841905ee 0x176c2eb8287085e 0x5c2ee850d0bc6) (w 0x17c0ac85eb0bb2 0xa1c167401783a2 0x5661438692815f 0x62e11f819f0315)) (q (w 0xefc3818279054d 0x64e00b805f06ca 0xe9409b817f0ba5 0xc0c10285e10b56) (w 0x62c2078465050a 0x16ac38184170082 0x17840c9827f0582 0x5c02f8365077e))) (q (q (w 0x1061cf83f6802f 0x87202fc28105a5 0x1af20c5c21f0046 0x1d438c419382c6) (w 0x74609083668337 0x53a0e9c11f03ed 0xdec21d414f8236 0x7de1bd843c83b3)) (q (w 0x7d2131c12106d5 0x4740c641f5823e 0x64608e8190831b 0x54a0c7c11d031d) (w 0xde41f441538236 0xa9e1bb83ac850b 0x1cf217bc3770761 0xdcc2134367823a)))) (q (q (q (w 0x45e08b81de86d7 0x5d209dc1130275 0x4641b04175822a 0x46608c836283bf) (w 0x1e221b0c0590ed9 0x49c376436384d6 0xeb62388000824f 0x21d7c4730001)) (q (w 0x11b400043b188d6 0x6237800087a7 0x48a1f4c48b0245 0x12ac1384123891a) (w 0x9c6256827087d7 0xbea15ec4b30579 0x120a17dc52b097e 0x129c24443fb894e))) (q (q (w 0xec629883b08843 0xfaa091c5310245 0x148c1e943eb8a62 0x6282800087a7) (w 0xeb2138c50504e1 0x127c24043ad89b2 0x10ae24f8486884f 0x3a1d7c49f075d)) (q (w 0x4a4007411b8236 0x486090800e8253 0x3a088c111001d 0x47c007411d823a) (w 0x10be2da800e823f 0x3a219c5c1001d 0x172c007443b8b8a 0x110e2e4800e887b))))) (q (q (q (q (w 0x3a235c58b001d 0x171c007446d8b9a 0x3e2a3800e88df 0x4da003c007026d) (w 0x3409b400b8016 0x4de13781de801b 0x4da08cc26f0231 0xdb408c413786da)) (q (w 0x77e1ba82628233 0x12da057c2a9015d 0x1c08f4263899e 0x20420844718016) (w 0xe74353447385ea 0xf40c7439d8736 0x120e0cf82608903 0x92c123819f031d))) (q (q (w 0x122617f877e890f 0xc062088301082d 0xa12245c70b0675 0x91a246c463035a) (w 0x294090448f819e 0x1c24e449f814e 0x104a253c00b001a 0x29410f44a985d6)) (q (w 0x98c19a44ab83de 0xf24154847c84c7 0xcd421f84f4895b 0x12be154828706fe) (w 0x12ce05380a50939 0x46a25ac25908c5 0x11dc22244bf803e 0x11de20d8347049e)))) (q (q (q (w 0xa24260c28306c5 0x13561eb83d4899b 0xc4c1da874b098d 0xbbc154828706be) (w 0x138e1df85e489b3 0xf3e1e883cf0d4d 0x117a272c3c907dd 0x1192246c435091a)) (q (w 0x1e7419a44e9841a 0x13be16083be89d7 0x1192253c5e1094d 0x9fa280c33d0302) (w 0xcd21a5c34b069a 0x9e4196434d854a 0x141618287768a07 0x91a285c3930ea1))) (q (q (w 0x42438b4511840a 0x148e15485e48a43 0x149e1fe829b07f1 0xb3a294c4310821) (w 0xd5215bc2b9056e 0xb4215cc4590d96 0xa541c5452b854a 0x14241aa42958722)) (q (w 0x92410081f48a13 0xa7c362452d8496 0xa1c18942998532 0x14c612684588a5f) (w 0x922029c0530939 0x7b410e453582fe 0x14fe12b84a68a6f 0x88c11081ff03a5)))))) (q (q (q (q (q (w 0x9fa2a3c0a7029a 0xa4c181458b874e 0xca413f45ab8712 0xe9c3b245b58656) (w 0x8bc22643a784ea 0x95c23245c1886e 0x94c23145c587be 0x1f40fa45c7886e)) (q (w 0xe222e4c2450492 0x7ac11145cb8726 0x1a46117844e8b9b 0x944349c1e1048d) (w 0xe9411984528d47 0x1ace0f5849c8d4f 0x1ad61aa86d70671 0x14ba35ec0250ef1))) (q (q (w 0x10b434846c185de 0x7b40bf82448d23 0x1bb60d684628d8b 0x13f2384c77d06ad) (w 0x7b412347198da6 0x139617084e48e7b 0x14fa3a8c3e508c1 0x11cc207453f840e)) (q (w 0x1d660b582a688e7 0x101420481fb06d5 0x1236246827e86d7 0xd52289c35d0a25) (w 0x9d41a8469d8d3a 0x1d76160875c8ecb 0x9fa298c4190a61 0xa661eb82990a0a)))) (q (q (q (w 0x1d9e226816707fd 0x92a281c2730a05 0xb043b1476d83e2 0x126e24d81168ec7) (w 0x104a3bbc1730775 0xd62298c2470a62 0xd621f7c3ef0efa 0x132428d477f8642)) (q (w 0xe9411c84528f13 0x53e0af814e8f1b 0x1dec3bec77d07e5 0xbbc18a479d85ce) (w 0x1e861778312862b 0x1e9619a870b0631 0x113a3d4c3250bd5 0x10dc23147ab886e))) (q (q (w 0xaa413180ae8f5f 0x1ece25e84fc8f63 0x7da3d6c3490f59 0xd2415c41f7860e) (w 0xd2407e82b88f6b 0xae619185d881fb 0x6140de814b03a1 0x182412c858e8f6f)) (q (w 0x9223dcc343068a 0x104c30247bb8306 0x1efe11486068f7b 0x1a3e0c1850495) (w 0x62412547c383d2 0x152c0e786028f8b 0x80412547c785c2 0x16ba3e5c2490f93))))) (q (q (q (q (w 0x1f362fe800d0016 0x53a3e7c2e30a95 0x1e6a0a7c01f0366 0x1c3e641b3868a) (w 0x172e1ae85ca8fa3 0xc1e18382fd081d 0x17da02ac0550379 0x61412447d38686)) (q (w 0x1f5e1b283068fab 0xbd23ecc1c90375 0x80423147db85fa 0x1e84177870c8fbb) (w 0x6f41b381be8e1b 0x1cb6370872c86cf 0x1b5e1aa86d70669 0x122e177848b0d81))) (q (q (w 0x1f7e06a80d30b5d 0xf141e082c30561 0xcc413a83328fc3 0xcce2fe87d08663) (w 0x34612c80d101c1 0x1a9622386a50705 0x9fa3e8c229072a 0xd943eb85ab053e)) (q (w 0x1f8e0a081b88faf 0x1f96124807d0489 0x17442f980570f9d 0x3840d580448f9f) (w 0x1bfc3ab40df81be 0x145420241ab85ce 0x8140fa4515870a 0x4ac0e4871c83eb)))) (q (q (q (w 0x1f9e10082608dff 0x86412547e9834a 0x1fb603c811e8fd7 0x8823f7c1830a59) (w 0x46c0df47f18292 0xa7c1c747f3823a 0x118416583508feb 0x1c7c33d47f788c6)) (q (w 0x1fee18d844a8ff3 0xe141dd84f909e1 0x7c010839089f3 0x29c05286cc8ffb) (w 0xc00480a88fff 0x87405387ec9003 0xe7c1c548038442 0x6fc1218222900b))) (q (q (w 0x31404280da900f 0x202e21484729013 0xb0e1e082c30789 0x1542406c28705a5) (w 0xb941f9480f85c2 0xfbe17083ee9023 0xce2409c34906a9 0x125a0f9c34503e6)) (q (w 0x10f20bac175075a 0xeb633c800b000e 0x185c00580070b65 0x47408d81b8892f) (w 0x1e6a40ac00b000e 0xdc25f48178642 0x17a01bc1bb0372 0x3424b405f8e0a))))))) (q (q (q (q (q (q (w 0xdec13e8472897f 0x354124481986ea 0x20763f280369037 0x92240ac00d1029) (w 0x694093481f903a 0x118418581d8824f 0x72401b482188ca 0xaa417181f29047)) (q (w 0x5e402d811c904b 0x209e0e481b9037a 0x145614382ef0a29 0x91a34ec69d0889) (w 0xaca414c24b033e 0xa32159c2e30552 0x81c122482b852a 0x59c0b081b8905b))) (q (q (w 0x20c61a28708905f 0x205a419c4a50ea5 0x1aa4269481785de 0x12415985f28d53) (w 0x20de12b85c8906b 0xbd241cc3451069 0x1bb422f483b85fe 0x6fc0bd83668ddb)) (q (w 0xb4439784cc907b 0x137c38284a505a6 0x41c171835909b6 0x20f402480570a9a) (w 0x184c30686110642 0x174c30f800d0c1e 0x185c30a85b10c42 0x8b411281eb03de)))) (q (q (q (w 0x1ac0048231046a 0x20a425344cd8446 0x84c118822d0ba6 0xd4422f483f899a) (w 0x9ec13e837904c2 0x3cc006810906f6 0x92c12381b502ee 0x183c190852e88bf)) (q (w 0xbac35784db0dc2 0x1bfe1f286fe8d5f 0x5ec420c3df0781 0x188417186ae9087) (w 0x184c2a680830c32 0x1834079810d016e 0xb8c0838198816f 0x184c19086af850e))) (q (q (w 0x15c2a688458c1e 0x186430680b70092 0x20fc0a4845f0c42 0x8d411684cd0426) (w 0xd6c30e40b78462 0x16440e48321068a 0x6ec30786130c22 0x3cc2a680f50212)) (q (w 0xd6e02c817908ba 0x16cc0a3805b1079 0xd6c38a861888bf 0x125c22f805902f2) (w 0x1d34124435b8c42 0x84c0df445f82ee 0xe2c14544cd8496 0xa41ba827706ee))))) (q (q (q (q (w 0x60c3f98147000e 0x3cc05c845f099a 0x1be205cc231045a 0xd6c05c805b00b2) (w 0x8c411a822d044a 0xa1c0cc40b9816e 0x173a1adc5d90a1a 0x93429f85e90e7e)) (q (w 0x17ac125824903da 0x174c24e817d046a 0x534118822d094e 0xe4c20c838f092a) (w 0xb4c22384450502 0x137c38286eb094a 0xd642f184db09ba 0x1242e9822506b6))) (q (q (w 0x17ac2ec83210bae 0x1174029435b846a 0xb8c083835a80a7 0x17742ed80530a92) (w 0x14e05c80b70bae 0x2de2f4873f0bd9 0x9240f6824d0a7e 0x6ac2f3435b8496)) (q (w 0x17941fc85ed0a42 0x5fc0ce81a30d86 0x11141c9841906b6 0x137c37584a5088e) (w 0xd14171835709ba 0x176c2c685490642 0x4342ec85dd0bae 0x14c07980f50212)))) (q (q (q (w 0x2e42e984a70bd6 0x89411682350462 0x152c08382b280a7 0x61402480570c02) (w 0x59c0b081b9037a 0x17dc2f985ef0ba2 0x1bf4382852a8173 0x20d41ab860109b6)) (q (w 0x1f3c0d6854b020e 0x117c124804900ae 0x174405c833302ee 0x17bc29c85f70be6) (w 0x3cc02b804486b7 0x119408480e3059a 0x18242c781770306 0x1ee41a183450492))) (q (q (w 0x17442fb835b067a 0x14c2fc80530bde 0x117c0b3800a808b 0x16bc0c181bb0a72) (w 0x17442f785fd0da2 0x114050809f0136 0x14e0ff882c808b 0x20940f981510c01)) (q (w 0x71c301854b05ca 0x14c19988230352 0x34c2e880c3006e 0xd1405c80ff0be6) (w 0x17bc2fb80cf0b1e 0x1e62071c5f9008a 0xaa411b83390dce 0x6140bb86010666)))))) (q (q (q (q (q (w 0xd1407f80b901c6 0x174406185f90be6 0x17bc067858f0bee 0x5840db40b9808a) (w 0xb9c31c40e382ce 0xd142d342cd85c6 0x51c0df435b8686 0x2094308445d8172)) (q (w 0x186c306854d0b22 0x14ae06180d5092b 0x125606180d30929 0x11ac2d988250b79) (w 0x1254007846f0b6e 0x16fa24ac0c30a56 0x14ae30980d501a6 0x41c1a2870907e5))) (q (q (w 0x1644308839505ce 0x188430e86190a9a 0x18422d3c0d30196 0x3341f985911062) (w 0x16cc1ca82e7020e 0x188430e86190a9a 0x3543f942e78b4e 0x52429585a705ce)) (q (w 0x6fc0e081c9038e 0x8d4022845d0376 0xb9e02280ef0172 0x104a22ec50d0f35) (w 0x17a426f81ed1066 0x176428682ef06aa 0x8d42f5822505d6 0x177407f85db068a)))) (q (q (q (w 0x174c067858d0172 0xd1407f845d008a 0x33c2c6845d8bba 0x30c17385d30bb6) (w 0xb9e05c8235008a 0x169e06986170019 0x19e41a280ff102d 0x19ec2ce86630cae)) (q (w 0x2840a380070ee6 0x46c111459d894e 0x16e42ce86f88b9f 0x169c24b80d5019e) (w 0x8b402280c305ce 0x2e40508231046a 0x125c067859c85cf 0x30c2d385b9023a))) (q (q (w 0x30c22e459d807a 0x5dc067858d0bb6 0x8d411882e70b3a 0x117602280b9045a) (w 0x51c2d3c05b0379 0x16740ce845d0ba6 0x2e411682350462 0x105222ec2e7008a)) (q (w 0x137c30f84a50ea6 0x5241aa881703a2 0x20f4190834501fe 0x188406182250a56) (w 0x16742e9817b0c1e 0x2e411682350462 0x32c2c8807f00fa 0xf422e85b30c22))))) (q (q (q (q (w 0x88a295c04505ce 0x16cc03e852b036a 0x2e401e80a10ba6 0x14ae22e82e7008a) (w 0x14ac06981770939 0x8d4116859d08ba 0xb9c01e80b90462 0x203c1ac422d808a)) (q (w 0x3e42c842e78ef6 0xb8c0cc445d8ada 0x17e4159854a8a57 0x16422cec6010be6) (w 0xfe231cc613068a 0x13b409b467b87ae 0xaa4167413788ea 0x15c02c800e88eb))) (q (q (w 0x95400646f980b6 0x1d4e0da824a8e13 0xaa41aa87190775 0xd7c27c4719868a) (w 0x1e6602d86d08ef7 0x1982131c26305a9 0x19861ad85990692 0xc523e7c42908c1)) (q (w 0xd7c2ff469b8d36 0x205e14385fe901f 0x18403382c9008d 0x30439a80ba80cf) (w 0x1cd616582848593 0xcca281c5030179 0x6409f80bb0416 0x2e43a68241037e)))) (q (q (q (w 0x174402d809f01e6 0x2ec10182448e9b 0x7ca122c019035e 0x1f1e15488250f8e) (w 0x6fc00c82450591 0x143e38601030a 0x17cc07980c30172 0x17e42c780ff0bee)) (q (w 0x1d342e8805b013e 0x83c24587bc848b 0x17fc154831b0fb6 0x180419980c10176) (w 0x90c00c813f0296 0x20740de818502ee 0x17dc2fa874d048a 0x2e407980c30be6))) (q (q (w 0x174402d856b013e 0x20e42fb4245800a 0x15c2a580fb0bf2 0x60c2d742c98ba2) (w 0x1744079809b0376 0x1f8c39b448b8fbe 0x1d41b480bb017a 0x614125876d0fc2)) (q (w 0x1b44164809b0c02 0x114245805900ae 0x2ea164c5d10fbe 0x1d43e6816982d2) (w 0x26c0d2824b0402 0x17440d886d10fca 0x11c2022c7df008a 0x924125815f0402))))))))) (q (q (q (q (q (q (q (q (w 0x117c2d78183037e 0xb2402280f30136 0x17f42c787df0ad6 0x11c2022c2450ba2) (w 0x6fc100815f1032 0x924125845f0376 0x174406a81830fde 0x34c04d80f28363)) (q (w 0x17d435785fe848b 0x58c0b8838f0a96 0x1de401585f90be6 0x2ec05e82a10636) (w 0x15ac05c809b0116 0x15c02d80450092 0x2e62e887990ba2 0x3cc0d8809f0fe5))) (q (q (w 0x15ac05c80cf048a 0x1422022c5d1008a 0x181419e80b98f1e 0x91c10181e901c2) (w 0x11419180cf04a2 0xe3c40b87948363 0x7340b5854b059a 0xc8c0d883330396)) (q (w 0x6f408285f50be6 0x2a422f80250046 0x1e6407985f9012a 0x33c02280ab0ba2) (w 0xb260c287e08363 0x17d42fb80af0be5 0xe3c26d87050bfe 0x76c166816b06ae)))) (q (q (q (w 0x122e2fc810300ba 0x1e3c1ae84170c09 0xc8c284871905d6 0x17e42fa85f70be6) (w 0x181419180b88a13 0x11c205cc5f90bea 0x2e428481cd03d2 0x17f42fb83450916)) (q (w 0x5cc0de85f90206 0x1e640df81850c02 0x2e43e185088917 0x17dc2a583450396) (w 0x163c24580f90bfa 0x6fc0b981850c02 0x17e40128023037a 0x3cc04a80a908be))) (q (q (w 0x11405585d10f32 0xe142ff448b8362 0x6fc1ae83650272 0x18041418185078a) (w 0xce415282a906c6 0x136c30286d50d2a 0xd543c782f105da 0x17cc19183450f36)) (q (w 0x3dc2fd85ad0bf2 0x1f7c2fa85f70022 0x163c2e880c3008a 0x122c0d885d10f32) (w 0x122e20c84a88363 0x12a613b83770605 0x3e428483450bed 0x1142c785f90c02))))) (q (q (q (q (w 0x92c0c28173012a 0x6c406980f300f2 0x1b2c29840f98ba2 0xb3408180b906ae) (w 0x5040e845098bf2 0x2e40e68417037a 0x92c0c281030a12 0x41405c45098bf2)) (q (w 0x6f40a081d1082e 0x1f4c284854b0396 0x9442fc83330c12 0x92c0c280f904b2) (w 0x1ec03c845f048e 0x1142e880f3012a 0x167205cc1b101a6 0x17e408185f70f72))) (q (q (w 0x20d42fb40f98a96 0x61407c45098206 0x34c02282470496 0x2e402b80490362) (w 0xf1c37e40f98ba2 0xb4412682a508b6 0x61438286eb0492 0xd5c30084db09ba)) (q (w 0x12430483430a12 0x40c2f982e30bee 0x136a284c0570a96 0x5ac1ab838f00be) (w 0x163c0a087e3068a 0xda412b8259001a 0x6143f0824906ea 0x163a02fc5f70012)))) (q (q (q (w 0x20d419e834501a2 0x40c284805f0c02 0x7c42fc85f705c6 0x152c07c81e700ea) (w 0x6c406980450be6 0x174405c80570092 0x17e3308724808b 0x118a05cc185105d)) (q (w 0x6f2068c4610e6a 0x15207cc7fd0296 0x8c0de4103827e 0xd420d8c7ed003a) (w 0x7c6185834b058a 0x1134227829f08ad 0x115e13c82e8858b 0x14260d181a90371))) (q (q (w 0x642298c2e106ad 0x20bc0c8c1bd0072 0x16760b381610256 0x16be18986e3059d) (w 0x13a61eb84e90e8d 0x7c623081f108c9 0x1182330c39f07f1 0xaa419c46af87ae)) (q (w 0x1b2e1d2838a8673 0x1b461c5816b0379 0x11921f4c49907d1 0x9742334499867a) (w 0xbbc3d2434b8696 0x143628685dc88cf 0x15b2371c22d0179 0x1fe2392c621064a)))))) (q (q (q (q (q (w 0x15da39ac6630642 0x19b239bc321064a 0x1cde39b85850646 0x193c32083270ae5) (w 0x81410e464f8e6e 0x199c191857e8e6f 0x1d3601c81b88e8f 0x88410e807903a5)) (q (w 0x1e9602481b68f33 0x10223a6c74d0379 0x1e2617783150f12 0x1ef60b581650379) (w 0x1c6a390c0a50e41 0x79c123471b80b2 0x3543dd47c381a6 0x1f360d782488f8f))) (q (q (w 0x193a3e9c2870f29 0x20523efc31b08a6 0x20523fcc1410952 0x205e1ba81d10282) (w 0x206606a80d30235 0xaa43bd481d81e6 0x17d42f98605050e 0x5cc0c286010ef7)) (q (w 0x57c0a081bb0bfe 0x4e435d81e70666 0xd52411c5f70236 0x1b5422784db0dce) (w 0xbac179833505fa 0x83410584110106 0xb841ff86028107 0x105c17587b105ae)))) (q (q (q (w 0x1fe40b285ff0ef6 0x17cc15480830666 0x17e409c87b90bea 0x6bc0b982470bee) (w 0x1c8412581850c02 0xbac28785f28107 0x834128841300be 0xd740ef881704a6)) (q (w 0x6140d786010106 0x208c123824b02e6 0x3d408d87210bee 0x20e40e80e508be) (w 0x1b041af87110709 0x19c41d68673050e 0x1cd40a481ed0782 0xdd41bc86570c6e))) (q (q (w 0x57c23885b90666 0x1f1c38d824b0402 0x117c04180090306 0x20e40e813901ca) (w 0xaa41af86a90675 0xddc197844a8417 0xbce13b837b04fa 0x8f426681af102a)) (q (w 0x8b40b085390666 0x20e40c808308be 0x91c12481830fd9 0x9cc13c832e899b) (w 0x11c600684708b73 0x1f62338c1330dfd 0x9dc1d3467382f6 0x151e0028546874f))))) (q (q (q (q (w 0xb1208ac11502e9 0x4cc1a541758e3e 0xb161b883ce8267 0x1fba1a5c36f0739) (w 0x68c142436f8012 0xdc630b84be850b 0x175a1cec2ef0365 0xb8c2b043cf85c6)) (q (w 0xb8c2ca44bf8c7a 0xa1c1c145958a86 0x1aa605287868c7b 0x105a37fc2bf0561) (w 0xde41ea471183de 0x1dee1ba873584f6 0x1e1e1bb837907f1 0x1fb60a4813d0e39))) (q (q (w 0x1fbe05281ef0445 0x1fe6175835d0829 0xd6417382cd0ab5 0xde01e803685cf) (w 0xa561c5829505ed 0xa1c1ca872d062d 0x1cb617087d285ef 0x11ca354c6a90019)) (q (w 0x46c40144898912 0x200c0a3811a902f 0x1ad61a286b4903b 0x208e05280a70fe5) (w 0x18d62ab82e50c69 0x20962268205043d 0x86a416c00d0fe5 0xe4210dc147014e)))) (q (q (q (w 0xaa41dd482b9056 0x105620c84149063 0x6e240fc185103d 0xef41fc483382f6) (w 0x20e61778404906b 0xc9e19383490d39 0x48234ec6b3043d 0xdd4003800b001a)) (q (w 0x20fe0f084708d67 0x101a423c00d0235 0x106c34346cf8d9e 0x106c30348498d12) (w 0x1cec3ad484b8c0a 0x73c0dd473b8eae 0x213e0128220909b 0x7b429b8023043d))) (q (q (w 0x50c41f821e90a3 0x7411040238046 0x6943a6401f803e 0x214e375873e8287) (w 0x872257c2ef095d 0x51441f48558292 0x116242bc21f0442 0x1aca245c3370916)) (q (w 0x1aca42cc053105e 0x91a42dc22f0466 0x1142b6485d84a6 0x294053856690bf) (w 0x2c006856690c3 0x218e2bd80070af6 0x2196118813d0441 0x472433c1770fc9))))))) (q (q (q (q (q (q (w 0x584434c00d000e 0x21ae111821f040e 0x3400580070b6d 0xf8c174486d8c6e) (w 0x12ba437c3f907fe 0x10a422644af86be 0xeb600683ac90e3 0x2102439c1e90a51)) (q (w 0x8c110484182fe 0xdec1bb844a90eb 0x21e60f6841290ef 0x1c6c43dc7211039) (w 0x21f63a688028e37 0x1d82426c0571099 0x52428447618262 0x4fe09f81bc90ff))) (q (q (w 0x4da440c4030f31 0xa5209bc41b0846 0x922211c38b0f7a 0xfa408b4883819e) (w 0xfa60bd885a822f 0x6f2442c0a10fe1 0x61c0dd488780ae 0x222e3fe882a9113)) (q (w 0x1ffc446c5cd0d99 0x1ac611686b0911f 0x1d82448c1b50105 0xe7c2264761845a) (w 0x1b2e0a086ca9127 0x714408489586ca 0x26c06580f2912f 0x105c18082f49133)))) (q (q (q (w 0x1bac267848a9137 0x227609c83608917 0x227e151829d07fd 0x1672450c42908c5) (w 0xe12451c16f0cf6 0xf5c1fe41198232 0x1fee1c987fa914b 0x229e0ce81a90785)) (q (w 0xff41ff83e70b15 0x8743a681b087cf 0x11820d8c1490fe2 0x734451458b840e) (w 0x162e104858a9147 0x7c2454c35f0811 0xa7c3ac48ab8a4e 0x113a3acc6ef10e2))) (q (q (w 0x170421b82a7053e 0x1ce60b78738854f 0x342294c1e50a51 0x81c10e40d1886e) (w 0x5bc1fc48ad8402 0x22c609e8798915f 0x1ca420d878f080d 0x7a4304860509b6)) (q (w 0x91c0ee845f0666 0x101c09f8082880f 0xd542e881bd0c0e 0x1c742088848880f) (w 0x18040a587b70356 0x116c22c83c70106 0x18240de84dd0dd6 0xd540dd81850c0e))))) (q (q (q (q (w 0x9840968135041a 0x9340dd845f047e 0x1c620d5c4070ba2 0x212c2f9841106ba) (w 0x163c2fb86010f6a 0x92c0b981850c12 0x934130820d0402 0x89c0578136880f)) (q (w 0x99c17187190796 0x16b42f987ad0f6a 0x17dc300824f0bf6 0x1c14273847b0b1e) (w 0x181c304835509b6 0x101c1248173030a 0x6ac0e085d108be 0x2da09bc05f0dce))) (q (q (w 0xd5426e86eb0a42 0x17c28685eb01ea 0x1c6c13087cc816f 0x7b40f080b708be) (w 0x39c09b821f0442 0x2de07a80e901ca 0x4de12882550665 0x157205bc109016d)) (q (w 0xd540f684dd10a6 0x150c02f821f049e 0xc842a5810901ce 0x3d405b85610abe) (w 0x1c00585ce816f 0x18ea0d5c83f001a 0xd541ab832105c6 0x2de11680b6844f)))) (q (q (q (w 0x98612384830495 0x9221e5c2eb10f1 0x120e0d684078346 0x2da290c53904c1) (w 0x1b3c39f40b7821a 0x7b4335841b05de 0x14e410f456183ba 0x194c2fc856104c2)) (q (w 0x93c07280e700be 0x19bc33681090b36 0xf841e140b7816e 0x9243f3824a87c3) (w 0xc6c07e4561830a 0x3f622684530832 0xd6e1ad83490b31 0x174430081390d6d))) (q (q (w 0x17fc05782870706 0xe4c44b8603073e 0x152c171824f01fa 0x1c1434a8479045a) (w 0xb8c1ab84db09c2 0x4342f985f70a96 0x3d41ad858f01d2 0x198207ec109016e)) (q (w 0x1e522e7c1ad034a 0xb76141831f05ba 0x1a4207ec0fd0c11 0x7b4130821f016a) (w 0x2d422745fb846a 0x984123821f041a 0x219441f40b5846a 0xf1c271463b88be)))))) (q (q (q (q (q (w 0x116c15282a906ba 0x1ca437583350812 0xd5c26d84dd0daa 0x176c2a482ef05c6) (w 0x18ec38b85d70bd2 0x3a4073810d06b6 0x3942fd80b503ba 0xd6e11a871f01ea)) (q (w 0x3a4073863b0bd9 0x39405a82350e3e 0x2dc08480fd06b6 0x2d21adc5f901fb) (w 0x39407385dd0c76 0x198c1ad80e90212 0x157a05ac0b701fa 0x2de11383550642))) (q (q (w 0x3f62d285950efd 0xd2434784bf0efd 0x180a05bc0b701fa 0x156a07ec5ff073e) (w 0x89e166855105c2 0xcba166c3a5071d 0x113c2268305053e 0x138e0e381ba86b7)) (q (w 0x6f22a8c7bf0ad5 0x6f22afc1cb027a 0x21a22cac13d098a 0x8dc22745a58016) (w 0x24c05f4237886e 0xeb633c83ac8bf7 0x101a29ac2570a69 0x22ac1f3440784ae)))) (q (q (q (w 0x9243a8819d086a 0x21d21f3c257080e 0x18ee11a871f0146 0x21bc13a87230bf5) (w 0x19ae42b83688bf7 0x11c40f684071041 0x1b72322c645048e 0x9ee13d827d06a2)) (q (w 0x178a322c2570c89 0x176c2eb85e5015e 0x89c17384db0e0a 0x53405f831b0cdb) (w 0x24c1f3811f0032 0x1194230817d0616 0x95c20385350492 0x784110827b013a))) (q (q (w 0x17742e8822d043e 0x62416185b48617 0xcac437866d093a 0x5941b484530636) (w 0x129c31d885702be 0x88413d809d0616 0x8b410f81e103da 0x1912185c5dd0ba2)) (q (w 0x1b042f143e78256 0x101e2ed85d70bd2 0x143417384db0dc2 0x58c0af81650bf6) (w 0xc2c1f384a710ae 0x8840f681e10bba 0x39c086827b043e 0x174404e810901ca))))) (q (q (q (q (w 0x2d607a80b5045a 0x1ce039830f0125 0x24e170877d0a61 0x92a173c2510a21) (w 0x1762185c4710b4a 0x1e6205ac5d3016a 0xe7c229450d828a 0x2144090889a8a23)) (q (w 0x5fc1e045fb83da 0xc240cd463b8906 0x2172060c0c10176 0xc2a184c00b107e) (w 0x11c2185c25304ae 0x640604645840a 0x66051818b0442 0x28e1ef825d0f9d))) (q (q (w 0x3060b781610715 0x33c06a80190939 0x19ac3a04019813a 0x60415985e50e4e) (w 0xec2a48249020e 0x7c24e804f0072 0x7b400c80f30092 0x27410f85d70bb6)) (q (w 0x178411685d10142 0xec423f40198ba6 0xf4c24280c8803f 0x150a038c071009f) (w 0x4a204ec0ff020e 0x814230418b813e 0xd741c242b39042 0x6605a801887a7)))) (q (q (q (w 0x7c205ac2870709 0x19ec45283d70536 0x97412d837083e3 0x97615288a684b7) (w 0x2c003800d0885 0xa1c1af87328537 0xf4e09c83d288ff 0x1772242c1ad0781)) (q (w 0xf8c02040198032 0x6760ce85a487c7 0x3444d454382d6 0x834208466b88e2) (w 0x1acc33544118402 0x19b605082208cd7 0x1acc3f087350b49 0x1a3e1ad84628cdf))) (q (q (w 0x1eaa14dc6750535 0x1d40484691845e 0x1b3e191857c8123 0x1c0236ec0cf0d45) (w 0xeac197471988e2 0xeae43886ef060e 0x211a286c12d0a19 0x5d238ec00b000e)) (q (w 0x18e430841758852 0x5140b5838a8c73 0x1cd63a386488e67 0x1d1e2b683230c1d) (w 0x1d462b183230b2d 0x1df640b814d1005 0x184032829d0059 0x164420d8326805b)))))))) (q (q (q (q (q (q (q (w 0x15b4311861f0c42 0x83c039406188ba 0x1ce050886080cb 0x226212dc25904b5) (w 0x8bc412429d8212 0x1de03c8076864f 0x21aa1f3c13107cd 0x9d422b445d833e)) (q (w 0x29c052811c88af 0x18bc3d086268eff 0x68c2d2462f84d2 0x1e661af87888347) (w 0x1642392c7250c1d 0x19623dbc611068e 0x1efe18b8315050e 0x2c006811b1055))) (q (q (w 0x7ac08f47cd800e 0x20960a482948fcf 0x211e30783210c25 0xaa000c0010935) (w 0x4b4458449b913e 0x6460c881b89093 0x1692423c8470c41 0x6e42e1885382ee)) (q (w 0x170e0f582130e9a 0x2222430c13d0e99 0x684016405180a2 0x2942e641a18376) (w 0x21a608386f890cb 0x1732435c1050ad9 0xc22355c1eb0d56 0x1a6a437c24904ae)))) (q (q (q (w 0x5f41844875868a 0x7ac08e430990de 0x11aa437c249048e 0x222606a80d3019e) (w 0x226606a80d30885 0x227e0c281eb0495 0x11b2383c7071019 0x22a2236c0d301aa)) (q (w 0x734430480d85de 0x73409e81b890c3 0x1eee3dd886e914b 0x1f7206cc08101b1) (w 0xa5c05f47dd840a 0x4142a042978526 0x3fc235486f820e 0x6fc0b388529153))) (q (q (w 0x60c1254853837a 0x88c050823c9157 0x49408d811f102e 0x8a423b48178252) (w 0x22c6127875688ef 0x1cee12781c50e75 0x22ce2b680f70b21 0x22d62ba80f70b31)) (q (w 0xd3e1398275069d 0x21bc2bb81010aad 0x139414085ca90df 0x13dc23c8475076a) (w 0xb84299853b0e0a 0x139615487570792 0x14ee31982e10cb9 0x1d922e5c1cf0379))))) (q (q (q (q (w 0xb9439d465d84e6 0x7a40bb84708e77 0xc402580708ecb 0x1b5416883350672) (w 0xb8c1ab84db0e0a 0x1d9412340318552 0x52c02a40718492 0x121e35d848680ab)) (q (w 0xb323b2c2550d65 0x60c08e42cd8282 0xb0437e48b78496 0x59c3ac46fd8596) (w 0x1c6635987188eb3 0xf639e803d0d71 0x87a362c2570d89 0x6ae0d5883f00a6))) (q (q (w 0x6ac09e882f0441 0x47c00e81be8357 0x124200ec1eb0432 0x170c12541438286) (w 0x4f40dd80ef0e36 0x213a248c1b9028e 0xaa430045c3804e 0x8bc39b844e8e37)) (q (w 0x20ac0bd81de8e6f 0x213e0e380550372 0x10602081a90f25 0x1f62162c2f90589) (w 0x3543e248b980b2 0xde00480368f8b 0x80e101807503a5 0xd5a0ccc2e10331)))) (q (q (q (w 0x7ac08d48bb85c6 0x22f6110821f028e 0x2a0dbc7e9036d 0x1fa60c1845f0e9e) (w 0x22fe26184cf0669 0x45a460c6e9062d 0x45e204840503f6 0x20a461c1490721)) (q (w 0x51c04148c58296 0x1d9e1d48766918f 0xcea464c4c90f41 0x81c23148cb85de) (w 0xb0616082b0919b 0x20b600580071059 0x10fc19c46738ce6 0x35418448cf89fa))) (q (q (w 0x234617783188613 0xafe1df82bf07a9 0xefe18182910711 0x171429a803f0581) (w 0x222c36843d5914e 0xd1c2454295852a 0x138e0bd84e28917 0x171610682010825)) (q (w 0x1af611086bd08a5 0xa32368c3a107fd 0x16d41ad48d38042 0x1fc17a48d58dde) (w 0x91c20b830105eb 0x1120f4c1e90822 0xb841ac430181d2 0x34609880d08823)))))) (q (q (q (q (q (w 0x6f41c6829111a5 0xa461d081410da2 0x12021c6c8c50379 0x162c029853907ae) (w 0xbd617f82f4882f 0x205217fc7431025 0x17ba12ac25504a2 0xc7c2584481808a)) (q (w 0xb6c258431d863a 0x1ba418a42db85be 0x54a16fc32306b2 0x2ba0a9c1bf0e9e) (w 0x81c10f43158f22 0x4f433a883f0536 0x6940cf8490863f 0x1eea18fc31f0262))) (q (q (w 0x51c44c831f028e 0xa6a248c221063f 0x81c0dc882f034a 0x1f1c2488183063e) (w 0x78402d88528923 0x8842e682230886 0xc7e248831f0cea 0x22aa248c7fd0e29)) (q (w 0x29405384431132 0x16400e4443863e 0xc7c2218219037e 0xc7c0c1877e803b) (w 0xbbc45f401d803a 0x7343f1431f8f42 0x60c37c81be8887 0x12c609e821d03d6)))) (q (q (q (w 0x7ac25880a7001d 0x12c609e821d0442 0x60c02d8865001d 0x1564258882f10a6) (w 0x1ada007c13d025a 0x12c60c281bb02be 0x123a33ac2591105 0x62440d448f84b2)) (q (w 0x1e46170869e8e87 0x6e43e3c1c908e1 0x2342409c1e1114a 0x5fc1e1481b850e) (w 0x226605387e69107 0x17942f187990bb5 0x17723ccc5e90bb2 0x1e6415cc5690572))) (q (q (w 0x25407887e91056 0x77c06a80a10006 0x8640f081ed03ba 0xcbc22847999132) (w 0x9dc1bd827d06ee 0x9de05082150f32 0xae408281810d35 0x176c2b485d90bba)) (q (w 0x9dc1b087430bd2 0x28410c809503da 0x18d433442779132 0x23041aa4227844e) (w 0x18d617282d284fb 0x19a60b085390b49 0x10b6117842d1125 0x20ac00187fd1079))))) (q (q (q (q (w 0x231435b47998292 0x33c1ce858c9133 0x1e2245fc5d30186 0x231c35b47a98f52) (w 0x231e1eb861c9183 0x34c3f98147100d 0x201e2eb85f30c1a 0x117c45e853910d9)) (q (w 0x17cc2eb88070b2a 0x1d4c2eb48078c1a 0x34c0f582230c1a 0x1834403805b0b6e) (w 0x6aa3a9c5f30bae 0x1bdc0c180830286 0x17cc2eb87530006 0x6fa0a1c60d0c6e))) (q (q (w 0x16dc37b860d0306 0x17cc0a180a7014a 0x3540c187eb0bae 0x50c05380a50b6e) (w 0x50e2eb85f30c1a 0x175e40a813d0321 0x1dca2f9c2770441 0x121a013c027004a)) (q (w 0x1acc378448781a6 0x7b43ba819f0cd2 0x472306c20702c2 0x1cf231bc6b900ee) (w 0x7b410f82230c1a 0x19a609888368c1b 0xffa378c32106a9 0x17cc10e46f7839e)))) (q (q (q (w 0xea61d483fe8be7 0x103a0d1c3790345 0x6042e947538852 0x14fe29f85d28303) (w 0x18da403c1791171 0x98c0a14637807a 0x14ae295814284c7 0x174a355c0050d55)) (q (w 0x14540a145018a02 0x1f4e3e981428a2b 0x50a17bc2f70285 0x4c420b472d8e5a) (w 0x20de4228142882f 0x1fa2105c20b0285 0x73414847e981aa 0x68609581a08523))) (q (q (w 0xa9a422c1850375 0x1643f442a7845e 0x6860e381a08fd3 0x742272c34309c9) (w 0x94c359486d874a 0xb2c3e748b984ae 0xe8c45c827f08c6 0x2a165c429074a)) (q (w 0x1f821d1c66f0ef6 0x21ac309466f82fe 0x1f763ee84708fc3 0x7241fe86ff0785) (w 0x1afe1ed817b0d7e 0xafc1fe854307ed 0x188215fc2c307b2 0x1312161c56d0452))))))) (q (q (q (q (q (q (w 0x5e40df415f82be 0xafc26a43d986ce 0xfde114869e857f 0x1a645081ad00d1) (w 0x22ba081c1cb0205 0x4f4452887d077a 0x1ecc16a41ad839a 0x93c31144c59062)) (q (w 0x7343e345438b22 0x10240ee86e48d3f 0x1ece201835d06d2 0x2742cd80fb0aad) (w 0x1f1e085854c81f7 0x1f3e1ef87270f9d 0x2fa1d4c1cd0751 0x16c01442a38546))) (q (q (w 0x1ba42974029813e 0x63c35c409f8822 0xc3c048418f807a 0x224a048c0e1048e) (w 0xaa416840e18832 0xa1c1af8424861f 0xb0601d82c0884b 0x1c6435cc4290f01)) (q (w 0x9e013828c8f03 0x51429b816f071d 0x21f610488cc90d7 0x45205bc455016d) (w 0x5406380c5032a 0x11d419c83b90eb6 0x1c1436a84f708f2 0xf2429884db09c2)))) (q (q (q (w 0xd242a7855b044e 0xc3a08ac2a90aae 0x14c426d81150e0a 0x155c1a4855b044e) (w 0x5400f804c822b 0x136c38282d108ea 0x7cc1ab80c7018a 0x5dc3ec40158552)) (q (w 0x1ac4390883f0df2 0xea41918541045a 0x154c2ac80b706aa 0x21e42ae401f8a9a) (w 0x116417582ef0832 0x137436a86eb066a 0xb5c00f40b789b6 0x153c04e8015022a))) (q (q (w 0x154c05b80d70a8a 0x93c2a5854d0a92 0x7e2ab82a9068e 0x27615a82bb0769) (w 0x2de0ad81550701 0x31633082c70f25 0x1ae443b82070e31 0x15da063c8a10dde)) (q (w 0x186208ac56301fe 0x18020aac61b06be 0x1a4063415b901e 0xf5c27784d4818f) (w 0x7ce21488d4832b 0x195433b88390c85 0x215ac37306da 0xaee0fd806f80de))))) (q (q (q (q (w 0x884111816f107d 0x1ec30642c786ee 0x7b43c2889b00fe 0x1fe096875e80f7) (w 0xb46126803d0a85 0x108a187c3db0785 0x11aa1a4c7fd0296 0x1f221b6c0a5014e)) (q (w 0xdce26687e90306 0xe0638e86b31009 0x17aa1d4c6cf0cc9 0xed62c6856908ee) (w 0xe7c299873f0bd5 0x12b419a85e70daa 0x163438b82a9068e 0x13ea1edc4550bca))) (q (q (w 0x7a42e2835d05d6 0x180c0e680710cd6 0x18040b982a909ca 0x23142b081bd037e) (w 0x3a407385f908be 0x17f41a3824f01ca 0x181402285d10b1e 0x108e22a81430bde)) (q (w 0x89416180e10c39 0x14cc13388b108b2 0x20c427f84f708f6 0x186c2c887b71166) (w 0x70438a81730306 0x4843a6805905a2 0xd740a180a70142 0x11540a481df0fde)))) (q (q (q (w 0x1874272861281c3 0x186c2a1866b104e 0x1b943b9859d03ca 0x77c3f780e10fe2) (w 0x5241ba84550286 0x6e4093885881c3 0x200c35b818500b6 0x3841b283610c3e)) (q (w 0x982070c4230292 0x12cc31b80d5115a 0x174c0f68773014e 0x8341e584fa824f) (w 0x3543ba826102e6 0x50c15481ed007a 0xf4243849c807b 0xd942f28127029a))) (q (q (w 0x16342e985e9068e 0x108c22a835d01c2 0x174c03d85e8807b 0x16940f286e481c3) (w 0x170c24880250e72 0x230c0a4882b0f32 0x672093c6c706ee 0x6f437282d183fe)) (q (w 0x124401080250e72 0x1b1c1bb882b0b86 0x384010c1491186 0xb1a01ec423007a) (w 0xf6c00180250cde 0x50c1c8838b1056 0x842ec82ef0ba6 0x193c1da4377807a)))))) (q (q (q (q (w 0x16ac18185e7074e 0x100c2f283db095a 0x16341a385d905de 0x14821d3c4550e2e) (w 0xed63e2849d01a6 0xddc0a68213074e 0xf401085d3045a 0x1a721bbc14308aa)) (q (w 0x121441f43cb8966 0xf2c3e287430312 0x108e2f08145029a 0x11ae1c885c31055) (w 0x1ac413a819b052d 0xe9c18183890142 0xddc235842307b6 0x174c0a185d905de))) (q (q (w 0xd320cdc03d0042 0x1d0c28d8727087e 0x5340ee83cb0812 0xa5e110821f10ae) (w 0x174c0a682130769 0xf1c441885a869b 0x1dac22d82a50bd6 0x10fc2928533066a)) (q (w 0x774204851b0e52 0x8b42b4834d0446 0xdd41ae8297044a 0x77c2c683470e2e) (w 0x66c2e985d905de 0xa5e01e84550806 0x1f140ee82770f51 0x25405084b30ad2)))) (q (q (q (w 0xd742e985d9052e 0xf4201819b03be 0x18841f481b884ef 0x1494133876b0382) (w 0x1ecc28e872908f6 0x183c459856d05de 0x127c11682250a86 0x115420181df06c2)) (q (w 0xd3602d8120852f 0x127c14b86b70b9a 0x9dc0a483611006 0xf4201819b03be) (w 0x39c46281be8337 0x17ba13bc18501d2 0xc7a14bc19b0602 0x12b42fa80fd0dce))) (q (w 0xe441c582810f1e 0xd1c1be8297118a 0x100c0ef858f049e 0x9dc30082a9007a) (w 0x66c2f780450ba2 0x3d8286 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194714727321077628934),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,6899906538517791113232),(10,145656971797817567271818183967080307728400),(11,1094503916161794222),(12,1425561),(14,1080966727188471920),(15,43525941674080270886871056),(16,127008761110703),(17,68915671629080378624761991),(19,1094484673970004151),(20,7305698874393506152583),(22,435805674616520401644369838214),(24,17780392065163277217908565625148768273),(27,96768768565387),(30,1040417285896904795),(32,1121528813870252205),(34,12550848672),(39,19948530528354027813552134),(40,1058442681200550027),(41,102816753819818),(42,1040428282691068039),(47,16912711773),(48,623996742129709652536212594744),(50,134700644655253),(51,435806883542358030672054009992),(52,1139547611231649965),(55,19949194714727321413173254),(56,73450656103665879947215002),(57,100615448510488),(59,103366643605651),(61,133605830910135),(63,131953543487632),(65,6899870505321450553478),(72,4969735103338358236095075157491864),(73,34155991763780352463994912),(78,1630361895557537869),(79,279805582297415733729571758112),(81,9335174031210683146397),(87,100949254004974105169363023),(90,13208332681419566997542),(91,1612345298024603689),(92,1058448729185837225),(96,127008761127081),(98,1121528813870227632),(99,1139547611231650008),(104,9335174029561348718773),(108,116010826260627),(111,544755278406032920444406988938),(112,124257096286322),(113,833262149740863630),(124,1040455770549117063),(125,10470162465),(129,96218610016391),(136,80273610948643),(138,85772107784216),(139,7504776309786915115847247598993426),(140,108211921663782136048042022),(141,91819019944070),(142,94018043199622),(143,98416089710726),(144,124804368777350),(145,14499591230488700059682),(146,92918531571846),(147,8966158075594062356655),(148,99515601338502),(153,9335151509361906786461),(155,851283146125410461),(157,161630893957126),(159,792729753027199111),(161,78),(167,100067437764751),(168,129758144053323),(169,8486322025257252274310),(170,1053968769125081187),(171,7261357683376656222094747609677830),(172,100949475365906288218857546),(173,1053968768856645731),(175,100617193595030),(180,55617118610871343442477204),(186,76473745663680668939780263),(192,851275993594962011),(197,815235655328219274),(198,1053944579064430763),(199,73450877464594764998754476),(200,8633913992795529773222),(201,109962371203209),(202,1139543212648317149),(204,34155733468823776454246414),(205,1040432129706532955),(206,1026919682966642856),(208,52896887902249042893193350),(209,130304208887976),(213,68915671624572380950904982),(214,8892389114247288053929),(216,1040432681274704047),(217,29319808829438021958082586),(219,623978908149531051570102501518),(232,15705358563),(233,1089973376486105234),(235,131953275027600),(236,1117027414004367540),(239,16242262243),(244,133605830910133),(248,9335137998015148032176),(249,76473745663674071266197688),(250,1103514961828012178),(251,1135041812513890484),(257,133053390676117),(261,284758551601751306392154980378),(269,828762948696924295),(275,16107307089),(277,297135834677144667480610062360),(278,1515673),(283,1139547609419391129),(290,842261101517365390),(298,68915745429563624255717533),(301,139100905865373),(302,129204495949899),(304,9298001285247925452954),(305,3394610782213591580686),(312,14794739153262386675778),(315,1058472918575866017),(317,16980418716),(318,29319845722928920706416662),(322,1080994218401956011),(328,1085494518957334697),(330,9150666051479267565734),(332,9335137998015148269772),(333,1080962878159519856),(334,86321931640974),(337,70427898891316682393043092),(339,76473745650164369345388712),(343,12987052816778924392473),(345,9335169527061367193779),(346,24832262245),(347,1504253408134668358),(348,11678187609),(349,35363515423647907258122246),(350,126941195970631135958482956),(351,9335137998015148343476),(352,14832722063),(353,136351925338169),(354,20771560755870332929125839613823615010),(355,8597025012095827361942),(356,1058470169796796554),(357,5132066197314277501419498837278907),(358,1121523314097250473),(360,8412548561960789434536),(365,123314603015258981840576578),(366,3579060206902842753046),(367,284755528844462396549617623062),(371,1103484725190959258),(377,16711983256),(378,14832787611),(379,36574175471422336863240214),(381,127243722573444371188432916),(383,309521583664748076135027572765),(384,12550848655),(385,127558852821192),(387,133605831155925),(388,9335079424828693086347),(389,9335079425928473149594),(391,1085496716369961130),(394,2170472872558667260139255592779855),(398,123314123386405015691821122),(399,34760011924706101771714630),(403,1121523862846480534),(408,16644776088),(409,100067639132328),(412,12765628834750780792858),(420,9150666051479267565703),(421,2454431560583041301546289728946210),(422,1022413332479598730),(423,16913244361),(429,1121530462466408600),(432,129204361674891),(433,2028466290842674116885172300431366),(435,8633913992245169733770),(436,16242229475),(437,921139219441970303187357958226),(438,824244503850336284),(439,8929066404873044705419),(440,102266662387880),(441,68915671588532037650309254),(448,75264524642111064458494120),(454,8523238031952899653774),(462,284755528844466903997535723546),(465,129204697268392),(468,1035911484024758359),(469,76473745663672969271255192),(470,1089970077414260850),(471,15089733908562725388294),(472,14499438098204019736582),(479,127558852821201),(487,95664021839889),(489,1612413472376414278),(490,1139539910891806893),(492,8633913992245639692430),(496,1058458625931321514),(497,9335174030110903369933),(499,9335169496821240537242),(501,14499591248083033849922),(503,34156139369260888915304480),(504,2515308503280075497729613917339700),(507,36574175471427284195606553),(509,3547417),(515,12618662943982671822935),(520,12987016787981637378080),(522,1094498968359288949),(523,9335137971623983227054),(528,3547421),(530,886401642377635721902182555727),(531,3350799),(533,3350811),(534,9187573055923462529205),(535,80273610948675),(537,80273610948709),(541,1035908187906162790),(542,1089951383434608754),(543,3514715),(545,1085494515534741673),(555,14295900304),(558,68915745411550324989280394),(559,842269349196808334),(563,34760011924705551143452694),(564,16308920494),(565,1040455771086053542),(566,1116995522328051832),(567,1053922586415644778),(568,1026919683100868776),(569,134156727894228),(572,3481969),(573,3547457),(574,37782916774058281973399612),(575,284758551601733291994249576486),(576,1491104),(577,130304678666394),(580,134156727894237),(581,1032515441575152628214060523546),(582,626472924366164552817562976456),(583,139100771729565),(586,70727916529743920173424672),(587,837768498281513106),(588,139104060145757),(589,8892123369431062618246),(590,95667310641286),(591,124806851911818),(594,3449209),(595,98967724851368),(596,15504023778),(597,133603012305043),(598,309519165923766794971811274812),(599,284758551638698843234070356047),(600,1058448728514699406),(601,100616992120970),(602,1139544860908806301),(604,1121529911972389045),(605,3481935),(606,3514703),(607,1134986279256858705),(608,16617195862012337906097615151594356742),(610,264948790447315183715521740814),(612,3514711),(615,3416411),(620,284758853980834210783664201807),(625,1058442131310518414),(628,1139543212648267957),(629,35063091961364546388115530),(633,3481959),(636,32342566145363964701524006),(637,32342381650910976496189482),(640,9335115446473114493019),(641,74960964809927532383223956),(642,139104060383445),(643,29319845722928921377816598),(644,130303873360038),(645,132505110683753),(646,8929264565456276480169),(647,32342381650910976496230442),(648,1121528813870317752),(649,1860111448459337810),(650,35063091983885843059892262),(651,3449203),(657,1053937976423866443),(659,132506990485680),(660,1139544311555612853),(661,3579064705551916212238),(662,8929066404872709161106),(663,12618036865563303231567),(664,12987016787981905813536),(666,1139539910891774106),(667,1094477526137757862),(668,102816753819802),(669,131947905630289),(671,1139514621990125736),(673,138550948626493),(675,1089998115900416135),(680,136351656902713),(687,824254950418817166),(688,76170997447705630625464474),(691,684627416971264024),(709,139104060121269),(714,824254950418858126),(718,1053944579802652841),(722,1026919682631098536),(723,96768768655495),(725,127558852821209),(727,26599578134329822517215302),(729,102264380407942),(730,1121521666105114777),(731,80273610948686),(732,14564303000),(734,102814740168794),(735,80273610948704),(736,1139547610493149365),(737,109413756493959),(739,1139547609687875765),(740,8929070911221921120426),(741,1085463728604979342),(742,842273746773524627),(743,1121528813870096557),(747,579424854020289055635369484460),(761,1121499123901980838),(765,8965959894120512241802),(774,1094477526070411414),(791,1540364119575298115),(794,12322933991431280402446),(795,8965964399369407094918),(796,12483526749),(797,1058470169796780186),(798,13208337187767973437478),(802,1103507265045233832),(807,16644243545),(814,14832705692),(820,9335142475223409205418),(821,1094500065857601704),(822,101167352037529),(824,9335169526511208620205),(825,72846451628415734097707150),(826,139100771664029),(829,1139543212648366256),(833,9298280537558256320614),(839,9335174031757284933784),(840,1139547609419407541),(841,846779546565255322),(842,3383655),(843,3088753),(844,15771983968),(845,284755528881373903497283764246),(847,8892357563211104788655),(848,36574286124865180886564896),(849,842273747780214938),(850,36573843430029008950460454),(851,1121523315305275561),(852,8412544060559849750675),(853,8486344547653704138899),(854,100617260703894),(855,1139544862318485692),(856,12282380441),(857,124806650757288),(858,29319808829433623911571482),(859,1058448728514674830),(860,1139547611231617193),(861,1094477525801844870),(862,9187523493234663153830),(863,132506923163821),(864,103367400792108542938767439),(865,139104596893867),(866,9335147005211651268781),(868,1139547611231568050),(869,1121523315976298665),(870,80273610948694),(872,1085494517749383337),(873,3514721),(874,3383643),(875,29319845736440270149992480),(876,102265118744710),(877,1040432131049119914),(878,102816619602077),(879,3449175),(880,3383639),(881,972865490711134356),(882,1040432131183337622),(883,16644489305),(884,2892119),(885,3416445),(886,139104597278893),(887,1139547611231617208),(888,12987052816778924843040),(889,16309330098),(890,842267148361449568),(891,1085495067505189009),(892,96217066496016),(893,1058448728581857446),(894,1058467422225785007),(895,14027415690),(896,1139547611231699122),(897,1094504467595583658),(898,3383631),(899,13023865234634687766542),(900,68915745429565822809120915),(901,2842967),(902,34760011924706101771681818),(903,1139547611231748312),(904,1094498968359329939),(905,1044962120432017583),(906,1040432130981970062),(907,138550143320125),(909,1053942374470377547),(910,1026919682631073959),(911,16711983288),(912,102816686727315),(913,132505715417264),(914,136351925338201),(915,129206173802669),(916,3383667),(917,132506721845357),(918,34155954870290006558375958),(919,13872496542212319518776),(920,3416435),(921,1040455771018895529),(922,128653061865561),(923,1121515066753458342),(924,1040455771153162409),(925,37783101309053563033591825),(926,1094478076094898330),(928,129207784038539),(929,129205234262155),(930,1139543212648317098),(931,102264782725209),(932,139100838338653),(933,3481963),(934,96768768655499),(935,96218677321870),(936,702645111263797276),(937,1139547611231699154),(938,131953073455153),(939,14020088508102268911676),(940,76473745663680668939722921),(942,1026942225639629000),(944,16644513965),(945,1026942225236975816),(946,8375673092610127626397),(947,1121530463808782505),(948,13872496542762007986201),(949,113643639274792352479641625),(950,1094477525197996179),(951,8486326530506415587462),(952,9298280542513307254996),(953,1094477526070509718),(954,1094477526070542490),(955,1630397080533745738),(956,14564253830),(957,1925349),(958,1040432681274458250),(959,100616790794378),(960,76473745663674070930456748),(961,1121529913046130869),(963,16175112368),(964,34760233285634986286137366),(965,127007620407462),(966,1121523315305160857),(967,12214755411),(968,299615645461932311582263738393),(969,1121528813870252208),(970,29319698144468883111936022),(971,134702725243050),(972,8523413677836462317741),(973,29319845736440270149648410),(974,34155991763778151360233489),(975,1099011914909311159),(976,12618090910408166268998),(977,29319698112943136233275424),(978,792729753094504463),(979,1504317179809054790),(981,1139547609419415733),(982,37782916796574629366071325),(983,1139547609687883957),(984,264950301641537240492568870991),(985,111834013960417611940257874),(986,37783211944479808718897181),(987,102265051390045),(988,6973711533054597242971),(989,6936818045462168944774),(990,128104850071694),(991,103371643597287042329468950),(992,1058448728716075162),(993,103366643851411),(994,129205167079563),(995,102265387196432),(997,102816485294234),(998,8523422707025748263080),(999,9335174031210683383981),(1000,36574175471422335722242073),(1001,31133418919791602235080726),(1002,1058449279075868826),(1003,8966176092744169758924),(1004,1085463729074946190),(1005,14564352146),(1006,9335079442970366541992),(1007,127555698098265),(1008,12483493921),(1009,1040428282691272873),(1010,103366643761299),(1011,842273747645841542),(1012,1026923531458699403),(1013,6899906535768877908119),(1014,614091105974070521880817033383),(1015,133602945056915),(1016,1040432681274695830),(1017,788210208669253766),(1018,1040450824424702118),(1019,1139544860371943580),(1020,1099011911687364691),(1021,136905573081177),(1023,100615448510550),(1024,100065759912075),(1025,101167352037514),(1027,132502896615563),(1028,703177750965524787600633831443),(1029,1139547611231699156),(1030,111829881547431942942285874),(1032,13577312602188029493265),(1033,596756014607177867081553363110),(1034,8412526042313250930856),(1035,1116993322700849286),(1036,102815545647238),(1037,103367400792108542871592982),(1038,828762948495360138),(1039,1058449279075877039),(1040,9335169527061367193780),(1041,824254949210833034),(1042,74962256293718160435437736),(1043,1085463729074913426),(1044,102816283992218),(1045,127008760971398),(1046,8412526041763293757582),(1047,101716571013289),(1048,13355924648408021327914),(1049,1058442681200779430),(1050,8892389116999019921579),(1051,837736058056744974),(1053,14832787602),(1054,6862977020473640075402),(1056,1139539913509134509),(1057,1139539913509036205),(1058,1058448728581857422),(1059,16644522073),(1060,8929061902373466005673),(1061,1117025760709681269),(1062,132502896590993),(1063,8929264559408224190609),(1064,1094477526137757831),(1065,68915671633582329186009230),(1066,1040432681274720431),(1067,69823878640316744065187990),(1069,1121521114201645228),(1070,1139513522210095258),(1071,100066296791064),(1072,1085468127255666827),(1073,810742502202212376),(1074,102816619479187),(1075,846779546028318867),(1076,788210208736026657),(1077,8966158060200966676649),(1078,1121524965713928361),(1079,10201727009),(1080,1139547611231748280),(1081,1139544311555645621),(1082,284755528844466903997535723542),(1084,1099011913835569335),(1085,842274297670393994),(1086,139102986379445),(1087,1067480117562171565),(1088,6863017558368784269427),(1090,1040432681274695833),(1091,96768768655505),(1092,102814740168732),(1093,127008760971407),(1094,56524034322994902391111766),(1095,6899906533567908331606),(1096,6899870507521614725254),(1098,9187573052624927580329),(1099,1657386792259280913),(1100,8671010148973494321294),(1101,133605830836370),(1102,129204361453607),(1103,8670811988390866796691),(1105,9335137971074227364009),(1106,1085468127255675049),(1107,129206173704365),(1108,5756041752418271895585),(1109,842270998598467723),(1110,103916131229862),(1113,102265051611169),(1114,85772108251169),(1115,6899884020518647644294),(1117,12986944727638216015889),(1118,6899911046515867697290),(1119,430849983790010438696152260640),(1120,8670811988390866763918),(1122,8523238031402606968974),(1123,1139541013624733808),(1124,15827824379233628250182),(1125,12765664862997775466522),(1127,13392818133256905547802)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x961c880251055 0x17bc02280e70079 0xc4300403d8336 0x17e42a582770686) (w 0x16b42f880f50216 0x50c2f780450ba2 0x8207ec03d01ae 0x16c08f419b83be)) (q (w 0x1f0444f83610d6e 0x1bcc1b9877e823f 0x1dcc0f68775014e 0x524067811f0336) (w 0x48402d8366852f 0x18742e5854c86ef 0xb3c16a82db0096 0x324027842b0512))) (q (q (w 0x13f425e843f0672 0x143c41882ed05e2 0xbc02c871502e6 0x1fbc093835d06ee) (w 0x50c30d819b0552 0x182c30a85b10292 0xd94093402f8c1e 0xa2404c83188097)) (q (w 0xcd419b82ab009e 0x1ac28d84c9087e 0xbbc24f81210f66 0x12c30f80210a8e) (w 0xd84401822d0ada 0x16c4305860f005e 0x35c0a18149052e 0x264155804e8043)))) (q (q (q (w 0x1a6c36b879b012e 0xd94070402f85de 0xae4082802f0bd2 0x17540a185d90bba) (w 0xd52027c5690b52 0x177415c86d3020a 0x5cc1ae883109fa 0x50c201877501c2)) (q (w 0x174c06780190ad2 0xae436b40c98bca 0xbbc2ee81050bba 0x50c15485690bb2) (w 0x13c2f280c90bd2 0x86010801901ae 0x50c2ee82b9005d 0x17642b485a90baa))) (q (q (w 0x3f4010803c809f 0x177414b86128043 0xf407e80210686 0x6fc16881bc8043) (w 0x29c2ca881d0446 0x16cc0a3805b007b 0x32630b80cd0196 0x185c2d981470079)) (q (w 0x13b409c8118807b 0x187c34a83af0fde 0xbc26d82ab0132 0x1d1c1ab87a30a0e) (w 0x15341a1803105c6 0x3cc07a810b0c26 0x1ac14e80a50ada 0x50c3078287007a))))) (q (q (q (q (w 0x32430585b101ae 0x41c3838356807b 0x1ae0a1834305c6 0x15c2a6860f0c26) (w 0x8430c803d0092 0x1a541e9403d8bde 0xa941b08187078a 0xd543d1861b09b6)) (q (w 0x15343a382e30062 0x35c07a810b0212 0x183c143860b0b62 0x1f843a3827c81fb) (w 0x3f407980950142 0x183c14386130686 0x17bc064803d00b2 0xf601081430c32))) (q (q (w 0x92c0df82190105 0x3260c180590006 0xc8c01740fd819e 0xd0c082843d005f) (w 0x44421785bf00f6 0x29c24f80730ffe 0x132083c143014a 0xcc009831d084e)) (q (w 0xc7c27d82d905c6 0xd7c3d8846704c6 0x10bc219846f0552 0x1361778143050e) (w 0x8b442982f30479 0x51c02d881d0b2a 0x22441254119800a 0x9f60f585cd024f)))) (q (q (q (w 0x10f42df83430099 0xb2408c827d0d9a 0x1a8c083860d06d2 0x33c06b802101fa) (w 0x3a43a7404d807a 0x18040c287d5026e 0x17e42a583430062 0x16b42f880f50216)) (q (w 0x33c06b8143008a 0x9f421d4031807a 0x35c35181070232 0x8401e80fd019e) (w 0x1b5a018c031009a 0x70c133403d8646 0x7c4048117016e 0x11ec21084f30a2e))) (q (q (w 0x135c26984d1109a 0x11f400e8173032e 0xd1c25684fb066a 0xaa41af80f7049e) (w 0x51c40c401f8286 0xbbc00f404d8446 0xb2403d846f087a 0x1ffc03981110866)) (q (w 0x294010843b093e 0x8640db401f814e 0x60c06a87bb0496 0xdb205bc0a700b2) (w 0xc422a80b7003e 0x146c21f8334803f 0x11bc40682ef0552 0x7ac21d86cd087a)))))) (q (q (q (q (q (w 0x4d422e40b783ba 0x2dc1258261048e 0x50c30683690592 0xb2405b804c81fb) (w 0x34c40c81210ee6 0xc4010814301fa 0x2de1a3801f08aa 0x51c08c81e10445)) (q (w 0x32205bc01f016e 0x1d4418f40fd81aa 0x22f402f859b045a 0x168c16485a10552) (w 0xa1c07e860d06d2 0x50c2cf84550b2e 0xcc20f806e820f 0x20c418c84050812))) (q (q (w 0x1d2c36f851705aa 0xcec26984d10976 0x168417782a906be 0x16c3b988c10b46) (w 0x30c4448011028e 0x164c2cb8287020e 0x3f405b859f0b12 0xc40108143003e)) (q (w 0x7c0728044803f 0x152c39d860280df 0x1aec09f8103039a 0x7a422f82610cd6) (w 0x11422a814301d2 0x18040e885fd0b1e 0x1154074845f0ac2 0x1fec42540b7808a)))) (q (q (q (w 0x13ac36b84af0832 0x17fc3c785f50bf2 0x50c15486050042 0xda4164860102b6) (w 0x8403780b70c0a 0x163c1a3804501ea 0x6fa037c031003e 0xc02c81830106)) (q (w 0x7c02280e700de 0x1be0f2889a803f 0xc7c1c98327108d 0xa1c037861f095e) (w 0x20b400482a90c1e 0x50c02c8861100e 0x142a037c6170bde 0x2bc1c1845b05ae))) (q (q (w 0x1b5425d84f30a66 0x2be0a1828709a6 0xbac17787110c3d 0x16cc30780af066a) (w 0x18641b38139028e 0xecc0e881430552 0x11640f78414815f 0xbac17786eb0c3e)) (q (w 0xa1c16a8263096e 0x12402d85b30c1e 0x1864073806f015e 0x7c2a187b70bde) (w 0x50c154803108aa 0x2de01083b303a2 0x14f436985310c25 0x2dc30e8757020f))))) (q (q (q (q (w 0x7c2a187b70286 0x2de07a803108aa 0x41e07a81070285 0xe541cc81fd0455) (w 0x71440880ab04ce 0x16c40a1854d021e 0xcd208bc0f50c2a 0xa941cb8399058a)) (q (w 0x61c0e083c30126 0x8bc354881d00a2 0x15b40fc83f70c42 0x138c086855f06e2) (w 0x1b5423c811700ae 0x139c26d84e108f6 0xf44309853105c2 0x41c22d8459078e))) (q (q (w 0x17bc01086190286 0x1edc30b860b0b62 0x3d401884550a86 0x14600f80b70c36) (w 0xc4c1c287f90c3d 0x136c37086950f42 0x1d1c0f1828706aa 0x4e40a385b30c1e)) (q (w 0x157c3098371030e 0x138c42685cb021a 0x3d430c814300ae 0x183c1c9863c820f) (w 0x45e1168143089a 0x187c07481e50ce5 0x4f408b86210836 0x186435882210272)))) (q (q (q (w 0x28411684190c2e 0xb8c1ab84db0d2a 0x41c2a68613021e 0x17bc01081430832) (w 0x186c07a80310f6e 0x7c028861d016e 0x184c45d854c80a3 0x1ed205bc0f5021a)) (q (w 0x15b430786130646 0x116429e86d3016e 0x16440a180f500a2 0x115400f85430f6e) (w 0x6b433540518062 0x185c35f84b9081e 0x12405740b78bde 0x744154806f05aa))) (q (q (w 0x1ed420c80b70c36 0xbac2a185910e0a 0x254360861f0a5e 0xd5426d86e1062e) (w 0xa1c01887b71166 0x50c01086190c1e 0x7c2f784550e8e 0x12e40bd837080df)) (q (w 0x12415285950786 0xf240cc81590c36 0x1eb41e3806f0c3a 0xbac38285430b22) (w 0x254360861f0a5e 0xd5426d86e1062e 0xa1c01887b71166 0x50c01086190c1e))))))) (q (q (q (q (q (q (w 0x7c2f784550e8e 0x10041b187a680df 0xe4c1cd861d0382 0xb0c17f879104ce) (w 0xbe404c806f0c42 0x1b84404852f062e 0xf1c23d84210e0a 0x1ed43d684e709b6)) (q (w 0x18542d8874706aa 0xa1c2a187b70b22 0x8430c84550c1e 0x15b401888b30286) (w 0x2b418c406f803e 0x134421086df01b6 0xbbc386833709ae 0x7c03786128133))) (q (q (w 0xf0c07f849480df 0xfc30981c70352 0xdc40798179006e 0x79409e814700b2) (w 0x12ac3588221103a 0x17bc050822d0b22 0x1b8c10186b0815b 0x284307870d0636)) (q (w 0x1ac2a640af8c3e 0x3cc02480570c26 0x28405680af0186 0x144307828700de) (w 0x7c30c85ef0f6e 0x7e01081430062 0x6243bf40318032 0x3843ba860d03a2)))) (q (q (q (w 0x1462e985d10bd2 0xae41aa86e90d81 0x50c02885d90bba 0x3dc1a380210bc6) (w 0x7c2c680310ad2 0x176427880b480d7 0x1dcc1ae848b0272 0x50c2f480e108d2)) (q (w 0x1c5c2c680210bc6 0x1ac06a84b30186 0x7c2e884550ba6 0x50c143809880df) (w 0x1ac061806f0bb2 0xd1c018856901ee 0x178c22a858d0e2e 0x1772018c01f0042))) (q (q (w 0x13a035c01f0686 0x15a403585dd020a 0x35c067801900a2 0x8400f85d30062) (w 0x8611e821e803f 0xc05386930231 0x462018c6050f76 0xc0538147115a)) (q (w 0x20c2e6843c80d7 0xc9417b406f81fa 0x7c32f40998452 0x1dfc11140ad8d1a) (w 0x18140c1813d015f 0x2b442e85a50bd2 0x19e4123824b033e 0xc42f440b58c3e))))) (q (q (q (q (w 0x2d430f823f0c3e 0x16c02c843c816f 0x1a2c04c858281b7 0x1bc2f980950142) (w 0x1a0406d806b01c6 0x4f4326811f0336 0xeb42f4860503d6 0x2dc124820104ae)) (q (w 0x1ae05680b50c3e 0x10f40f080a70231 0x1f406a85e90c0a 0x2b6035806f8c3e) (w 0x181421e80a70099 0x187c06a80d30bd2 0x233a035c0ad00d6 0xf1c1dc80ad867a))) (q (q (w 0x8242c582a908c6 0x214c34281730482 0x86c34688c1037e 0x10f400f8823028e) (w 0x354069865f01b6 0x17a430280b50186 0x2d630f81430cf2 0x8fc0dd406f80de)) (q (w 0x78406d869f0062 0x2d430f867903d6 0x1814035868700de 0x172c08740318bd2) (w 0x14c3cb844c80d7 0x5940c84053830a 0xe8441a406f8256 0xe2a05ac2910886)))) (q (q (q (w 0x1f5412481df035e 0x1041cf83be816f 0x2d60e680b481b7 0x1f52070c1ff0dc9) (w 0x1a7a071c251019e 0x41e42a81b103ca 0x45e2c3801f0ae9 0x1da08fc0cf0fc1)) (q (w 0xdcc3f0407784a2 0x4d6076857b0ace 0x3d409a80a510bd 0x3340658566826b) (w 0x45407a813501e6 0x3ca09ac86f00ae 0x15c07a8115023e 0x29c42f411590de))) (q (q (w 0x15a407a8135022a 0xd0416c8352822b 0xa1c1718794823f 0x22420e82fa826b) (w 0xa0c04b831106c6 0xdec322413f8512 0x21c4436875282b3 0x67e36480308323)) (q (w 0x188a0d4c76d0061 0x20b20d6c611003e 0x20ca0dbc1cb038e 0x1c0c01841c38392) (w 0x74e20181d2838b 0xc20f1c1e50061 0x104c01841e58862 0x7f61b2803083d3)))))) (q (q (q (q (q (w 0x77a0ecc40303b1 0x102c01841df8806 0x80e20680308403 0xc210dc4290061) (w 0x7bc01841ed83da 0x8ae201836883df 0xc211fc4030ee1 0x12e4018424f8ee6)) (q (w 0x98e255803084c3 0xc200bc0170061 0xc1c018427d88e6 0xa76201836e852f) (w 0xc2152c7010061 0x1e7c01842ab90a2 0xb3e29b8030858b 0xc2168c4031041))) (q (q (w 0x21c401842d990f2 0xbb6439803085b7 0xc20fbc40303ed 0x1bbc01842f18f06) (w 0xbe6294803085e7 0xc217dc8950061 0x100c20342ff8bf6 0xc4620185c8860f)) (q (w 0x182159c4030565 0x100c31740618806 0xc9e1d58030863b 0x14320bac1750061) (w 0x100c42443398806 0x1c60388030868f 0xc2051c0a30061 0x1d6401843538d8a)))) (q (q (q (w 0xd963ba803086c7 0xc21b3c80b0061 0x100c42743698e1e 0x7d620181f486db) (w 0xc21b7c73d0061 0x12240184373885a 0xb2e16580308713 0xc21cbc60d0061)) (q (w 0x100c29643998c6e 0xe9e20186688737 0xc2034c0690061 0x1f3c01843ab90d6) (w 0xebe3c08030875b 0xc20c7c18f0061 0x9c01843b38d72 0x7ce0f98030804f))) (q (q (w 0xc2025c04b0061 0x100c0cd43b58fae 0xad620182b48337 0xc2063c0c70061) (w 0x1fbc018407b80f6 0x2de20180b68773 0xc2083c1070061 0xd341e040318322)) (q (w 0x6fc28483c30076 0x194a01dc14902f6 0x1b4c204835705de 0x99c25084a30e52) (w 0x3742a180fb00be 0x1d4074860f044e 0xd7401d886700fa 0x7040e381a5034e))))) (q (q (q (q (w 0x7140df81b90782 0x52428481c302f6 0xee3f8822503ba 0xd3c06f80610d31) (w 0x186074828d04e6 0x2fc0b1810d0055 0x1e403a8005017a 0x1d4151402b8426)) (q (w 0x1a4422981d30056 0x1174125402b846a 0x198c0f580d3048e 0x16c02c85bf014a) (w 0x20f400640798c26 0x8842e68233045e 0x1822004c0a50012 0xd2a006c5f7003e))) (q (q (w 0x61c0a9407d832e 0x20aa05fc00300b2 0x17ba06ec18703be 0x2dc0ad40df830a) (w 0x118419e83f509f6 0x6f43e181f50fba 0x94c07280e9048e 0x50c24085ef0552)) (q (w 0x4b409880df0c02 0x17d417781730bfa 0x6f40e68332816f 0x17bc0748177016e) (w 0xa1c27c40b78902 0x4e4462815b0bfe 0x3a430082a9016e 0x17bc0c285f501ce)))) (q (q (q (w 0x2de0b981430902 0x176a06fc3f50715 0xbc20a9c5ed003e 0x1e820b1c37303a2) (w 0xd1419086f10dd2 0x146c26486c08323 0x18640aa84050286 0xb843d1419785de)) (q (w 0x187430982a9034f 0xcd20e1c1430c36 0xd4417786fd0e36 0xcf42f781430bee) (w 0x136c36a85f50ba2 0xcf418285f906aa 0x71624080f50636 0x12c41a2871b0dad))) (q (q (w 0x3a422f882d0bf2 0x17442fb82ef01ca 0x50c18d85fd0bea 0x171c2f7848101ea) (w 0x342f7858f038a 0x17fc44c8600838b 0xd1436b82870552 0x39c07485f90322)) (q (w 0x17bc18d85f705de 0x181c24080f50286 0x163c0e285d10bea 0xccc0bb83a6838b) (w 0x5040e58886838f 0x7ae07a848083a7 0x184a000c1fb0001 0x1fd20fac59101fe)))))))) (q (q (q (q (q (q (q (w 0x42419841fb8526 0x1262146c1c50902 0xbc3ea80b7050a 0x15ac2e880cf0cea) (w 0x96414685b50bea 0x16b40a1800d0bde 0x35c2fe81eb0be2 0xbe2fb85f9038a)) (q (w 0x7142408109065d 0xbe017827904e6 0x16fa084c7bd1059 0x71602c805b10d2) (w 0x23140ef806b0529 0x1ae07380e91132 0xefa13cc22d0ad9 0xe7c0f8879303be))) (q (q (w 0x222c0bd81de83e3 0xe02142c1bd0372 0x7c63c381f10b9e 0xa360a482851029) (w 0x3043f1818503bd 0x21f402f429382ce 0x90c38a405f867a 0x9ec18542a38dca)) (q (w 0x193c117804485e3 0x394067805f0f36 0x15a202fc5390186 0x1bfc18743218526) (w 0x173c0ef874302fe 0x207a020c04101b6 0x15a40cd825707aa 0xc8411d8863022e)))) (q (q (q (w 0x15d42b982ef00be 0x9e411681150aee 0x1fa4433881c80bf 0x4c42bd85690ad6) (w 0x36e02f811704ae 0x8ee3d583a510c5 0x114a13cc31b0fbe 0x5042b4423b8476)) (q (w 0x10d4431832f03f6 0xc3e11d868f086e 0x1d0c18887e50ef9 0x9d418181df077a) (w 0x158a0ecc2d103b2 0x91c24780c30366 0x76610281d88367 0x1a6c04a88570ad5))) (q (q (w 0xfbc2c042058af6 0x1f740ec83930742 0xf1c102833d08c6 0xc3c32781b30566) (w 0x15d4177857b0aee 0x15c408b80db0ae6 0x1cba0d9c05f022a 0x215c25284c10aa2)) (q (w 0x25403684df0512 0x1e6c1aa86d70322 0x454327858510ea 0xbbc2bc85650af6) (w 0x1b62bb83450ae6 0x16ac26d84190a25 0x8ec1d28355089a 0x218c1a2806d04f2))))) (q (q (q (q (w 0x6cc12c82530ac6 0x15cc17780db022e 0x4542bb85710aea 0xbc3d5406d80be) (w 0xa041668333001a 0xd5426d86e10f42 0x1c742e3800c81b7 0x147c1b5835d0722)) (q (w 0xa0414182cd04e2 0x1ca43d0831d056a 0x17d417784410dc2 0xd0419f8343067a) (w 0x1a0c37b8688822b 0x89a08bc2d7097e 0x16ac1f186b303a6 0x1c7c00c84530b6a))) (q (q (w 0xe9414d41b385ae 0x45c2e381b3073e 0x45426d841106b2 0xdf406d833d0686) (w 0x1c7c00c88850bea 0x5dc1d3800c81b7 0x17e400c888501b6 0x22142fb8019110a)) (q (w 0x10dc0e340db8032 0xc6c227878d001a 0x36e00c888501b6 0x1de40ef805b0961) (w 0x643c682cd0d96 0x36e06d8142822b 0x2d605a81df0521 0x2ec05e82a10659)))) (q (q (q (w 0x10e442e80e501da 0x2f60988159041e 0x123c108830d0fed 0xa7208bc25308c6) (w 0x2214006415981aa 0x37c07c41b38032 0x45c0f381290296 0x6cc12980bd08c2)) (q (w 0x2d406d888502b2 0x209a05ec1df0032 0x1600280070296 0x20a41cd80750175) (w 0x126c07780e901e2 0x5dc0e4884d0fb2 0x2f4002882b0e3a 0x2d444281df0952))) (q (q (w 0x52c35b40058032 0x1f2c07780d30fe6 0x1435f81850746 0x644428159016a) (w 0x52c35b81de800b 0x76a05ec05b0692 0x15c07481a502d2 0x640c286b70372)) (q (w 0xac4074850281bf 0x50438e872708be 0x1f2c125807501be 0x484069809b0fca) (w 0x643bd81850592 0x26c180808281bf 0x37c0ef82950236 0x56406d8005017a)))))) (q (q (q (q (q (w 0x46a002c019110a 0x3d400c8159048a 0x3ec12a87e48137 0x15c0da814f038a) (w 0x640a0814b0136 0x3204dc1df0952 0x904032808f0fee 0x3cc0ce80bb019e)) (q (w 0x6f40df81150036 0xa541c880251056 0x77c254809b1116 0x1407a8019110a) (w 0x1f5408a87648037 0x3bc06f80fb00fe 0x1adc0dc805b00ae 0x6c1648185000a))) (q (q (w 0x19600c888502b2 0x114c029830b03ed 0x37c06987e5089a 0x5041c3814b0236) (w 0x1dec0c282c900ca 0x6444281590036 0x213407180fa8037 0x14e35f81850746)) (q (w 0xe6c3e587090491 0x19642680fb019e 0x79c0e2818b01e5 0xb9c04682510422) (w 0x1fe07a8019019e 0x91407c88a90de9 0x1fc07d8057039e 0x12a403281770b4a)))) (q (q (q (w 0x6c05a805303be 0x22140ac800501ea 0x1602f806d0032 0x76a00dc0dd0fe5) (w 0x14e1c58295074a 0x9fa032c3750951 0x17ba036c32d018a 0x6402f8005110a)) (q (w 0x43c24040058156 0x7c411f405f800a 0xe7c3c9822f08ae 0x169203fc6a70a22) (w 0x52436d8737050a 0x19432786a70572 0x23e032828c811b 0x22fc01e85350a45))) (q (q (w 0x54c2ed834505de 0x174c2ee85690b1a 0x50c002808f094e 0x8bc0d881528137) (w 0x2ae353809b0d22 0x1b6c3a681ff015d 0x2172057c1490362 0x54c2ed81e1117e)) (q (w 0x26c05785d30bba 0x137c09f803c8137 0xb7c1a2819105de 0x176c2d485df06b2) (w 0x17742b4858d0bd6 0x1c4c140852a807b 0x6f40b786990092 0xf40d886db0336))))) (q (q (q (q (w 0x14172809b028a 0x228c30e409b8286 0x6140578815035a 0x6c436d819b050a) (w 0xf205ac0650292 0x26c05a85dd05c6 0x23a01ec143000a 0x15342a480af001e)) (q (w 0x23443780ab007a 0x182007c00500be 0x1d4389825f05a2 0x77c1de816f0526) (w 0x2bc40a86ad102e 0x1dfc02d80ef1116 0x1d340de8285044a 0x1940a481b10db6))) (q (q (w 0x23c2ec403d800a 0xe4c22584530412 0x1a9c03f864b112e 0x1762030c6310aa6) (w 0x138423c8061007a 0x18c41a282e306ae 0x165c31f86410aa6 0x14437805f001e)) (q (w 0x6c4149808e801f 0x3c30786dd0bb2 0x17e057808e807b 0x1b4402f83cf0a91) (w 0x1d24350406185ae 0x17ac02782590452 0x174c2b481530bb6 0x35c00280b500eb)))) (q (q (q (w 0x1443783ed00c2 0xbbc169863280c3 0x12438987b30502 0x17c14a816f0efe) (w 0x6c436d874d037a 0x1c1439480750292 0x184113835909b6 0x18606b800510de)) (q (w 0x17740a480790379 0x68c280406180c2 0x174c02786750d22 0x17c0a985db0bba) (w 0xf404680610d4e 0x3c06b800510de 0x3a4073838c801f 0x3c01ec5ef008a))) (q (q (w 0x89a007c00f0ba2 0x3a022c2d70f26 0x115c036402f805e 0x17a030c7230f26) (w 0x1c7202fc1b10466 0xe3c0ef81450a6a 0xa041c985ab0b82 0x179c3d088bf0f3a)) (q (w 0x174c0a985db0a92 0x194030805f0eaa 0xd6426d86e1005e 0xcc4022831b10de) (w 0x17c2ec8005001e 0xbc00780050662 0xcc4017805f0bba 0x6aa007c005001e))))))) (q (q (q (q (q (q (w 0xd840c283d50ffe 0x52400f819b0ca2 0x17d431f860f0bb2 0x20aa017c00f00ca) (w 0x1192022c0a7093e 0x694453803b0582 0x674238871510fe 0x59c02286e503fe)) (q (w 0x66c0a483611006 0xf9a01dc00f00ca 0x2540af81d50082 0x152445f82e305be) (w 0x15a42ee81530bb6 0xec0eb82b90ba6 0x50c007800510de 0x2dc029402f805e))) (q (q (w 0x23140df845f03be 0x3a407280e704ee 0x17bc00685f70902 0x3e007802f0ba2) (w 0x73c18580d100d5 0x2264072810b036e 0x17bc0068481007a 0x74c02b800500ca)) (q (w 0x9cc0c9402f801e 0x6840168067008e 0x9201dc055037a 0x6bc0c2802583be) (w 0xec0db85ef0f96 0x3c0e9805700ca 0xbc40080ed01ce 0x38c012403b800a)))) (q (q (q (w 0x6dc01d802f0bde 0x96007805700ca 0x940d787cb0bdd 0x3c02b8065036e) (w 0x17ba012c02f01da 0x1940e985a500ee 0x1540d080a90076 0x15c01281bb01ce)) (q (w 0x1744002802f001e 0x8bc42d87cc804b 0x6a017c0650466 0x24017881d0006) (w 0x5240df836d00ca 0x260078057004a 0x61c401882301c1 0x20b4004882503be))) (q (q (w 0x74c1b685cb037e 0x3c032814900ae 0x540274009804a 0x179c28085e505c2) (w 0x17402084830a6a 0x54c0a185d3001e 0x176c45f85a90baa 0x177408282b90bb2)) (q (w 0x3e00280090ad2 0x215c0a283090965 0x194007802f0be6 0x240a980250ba6) (w 0x4b404884b4801f 0xc2419e81810b1a 0x39c259869b10ea 0x562ed8153012a))))) (q (q (q (q (w 0x102414088c90a35 0x1ab41ae838f03ba 0x129c0a280c102de 0xf9c00a88570a72) (w 0x176c17788bf001e 0x15a42ee810502a6 0x2415c85d90ba6 0x160328005004a)) (q (w 0x232c23782a90b6d 0x2606180d30b7a 0x19f413d825b08c1 0xdec0978657003e) (w 0x2e005800f86f2 0x1232003c00f000d 0x3c14c4015801e 0x9600785b48037))) (q (q (w 0x1d8a017c00f0eb9 0x3c40a403b801e 0x11600786a88083 0x8a023c00f0fd9) (w 0x3c42b4023801e 0x14e0078852809f 0x20b202ac00f00e1 0x3c184405d801e)) (q (w 0x18600785d680bf 0x204a032c00f0e39 0x3c1654067801e 0x1b600783ae80d7) (w 0x7ca038c00f057d 0x3c1da4075801e 0x1e6007810680ef 0x742007c00f0211)))) (q (q (q (w 0x7340de406b80d6 0x63c103804e80ff 0x78c09886e5031a 0x23607e88bc809f) (w 0xc8c2b7822d0142 0x23e2f885d50c16 0x157c0bb86a30081 0x153c42681cf00ae)) (q (w 0x16bc17082e30c5a 0x182c2ea80cf011e 0x9ac13486270c4a 0x1062f8862904da) (w 0x5cc0c283bb0c55 0x18b42a7874b109a 0xc4c0d382e3098e 0x1754313808f0b5e))) (q (q (w 0x9ac13481430c16 0x164c07f826d04de 0x1fa020c6290082 0x7430e407f8282) (w 0x23e14081a6803b 0x12c422f87cb00b9 0x6a408d405d830a 0x1bec0c2805b01de)) (q (w 0x4f43364091908a 0x1184045825e8137 0x3a41ee81250176 0x94048802901e2) (w 0x5ac0b287bd0516 0x86c16d832b02e2 0xbec05f800d0766 0x6404d812b025a)))))) (q (q (q (q (q (w 0x1ac03740258472 0xb6c194827d02d6 0xa611c83b30436 0xa411c809b0019) (w 0xe3a012c019004a 0xe9411981450d7a 0xc9c43682da8053 0xba40e985d080d7)) (q (w 0xcbc18280150ece 0x86c1d985b903f6 0x9403581610466 0x1be14b8366802b) (w 0xecc037801503a1 0x8cc41785d0802b 0x1bc00a8505077a 0x6e400b408b8766))) (q (q (w 0x14141de808b02ea 0xd8c037827505fa 0x16e400a801b00ee 0x17ba00bc3b3004a) (w 0xb6c11985d10172 0x5400b832f053e 0x3400ac0250766 0xbfc3e281d0802f)) (q (w 0x6b4131807b03da 0xa400b8233002a 0xcfc1f84015802e 0x179a00bc0410682) (w 0x1f84396401d803a 0xf7c0a840258c26 0x1d1c0e187a302f6 0x184430987e105c2)))) (q (q (q (w 0xa1c11685d307da 0xc52014c1430c1e 0x184c31c861b0e8e 0x183c0a186110d7e) (w 0xb5c22481330ba6 0xf9429383fd07f2 0x174c014861d0392 0x1641ec4029845a)) (q (w 0x1402583b906ee 0x17bc2e987990292 0xa7c01783e080df 0xbcc361807503a2) (w 0x86c034838905b6 0x1ac41ad86ec805f 0x11fc28a81dd0832 0x4e4421861b02aa))) (q (q (w 0xbc440822b05de 0x183c2e981430c22 0xa403786190bde 0xa61b8806f0c32) (w 0xdfc1c1889d02a9 0x14bc14384c709e6 0x98400282ef0c32 0xc6c40e86110fb6)) (q (w 0x1a4411780450726 0x50c01481310b82 0xa62f7860f0ba6 0xf5c2e581cf008d) (w 0x664154861d0c36 0x50c2c881f50d6a 0x174c02b86130bde 0x8b40ff823c805f))))) (q (q (q (q (w 0x51c40e80458446 0xbc36c80cd0196 0x18442e980c301da 0x17bc0d68029108e) (w 0x73c01a802c805f 0x208c012861d109a 0x3cc04a80a70142 0x20dc2a68057005e)) (q (w 0xa442386210ba6 0x17bc3078287035a 0x7e400b402d8286 0x149424b82af088a) (w 0x1b8416e867109b6 0x15b416187e10c3a 0x2940508025062e 0x7c30a85d3012a))) (q (q (w 0x211c30986210c22 0x186414381ad0052 0x5e0a185ef0c1e 0x74410f82070d5d) (w 0xdc40f282f903c6 0xa42e985ef0ce2 0x21f2012c017035a 0x78c10f81e905ea)) (q (w 0x1ac4010402f83ca 0x7d445381c28043 0x2074066803f006e 0xdc401081ef0ec2) (w 0x5c0798025005e 0x1864143802d0092 0x184430785d30286 0x17bc0d68029108e)))) (q (q (q (w 0xf640788220802f 0x862e985ef0ec2 0x22b4231883b03d1 0x841b881e503c6) (w 0x5c0a4804b0772 0x6b401485ef0ba6 0x20c420e807c802f 0x5540cb84d906fe)) (q (w 0x13cc14385b10c36 0xbbc29784c70e96 0x8602086190286 0x27a012c19509d1) (w 0xb841ca83f304ca 0x50c29784c708f2 0x7e40128020805b 0xb430e867106e2))) (q (q (w 0x14bc37084db023e 0x14177822b0c32 0x18843098847002e 0x183c30881ad0052) (w 0x18e200bc5d30286 0xd641aa82e30f8e 0x1b0437084db0c26 0x186400b80f50286)) (q (w 0x111c34b88968043 0x50c31082c3072a 0x860108610804b 0x8d4050802b0441) (w 0x6b430987470d62 0x183c010831b108e 0x7043d240218bde 0x7404982870332))))))))) (q (q (q (q (q (q (q (w 0x1b0c19e860f0e8e 0x31c1c9822d104e 0xbcc348806d0436 0xee42e9814306d2) (w 0x8d433640298bde 0xa601481ac8057 0x209c00d816306e1 0x6e2f783b90ba6)) (q (w 0xdc402486c3037d 0x6c00e82a70332 0x16e414381ad0436 0xac2e981430c1e) (w 0x184c014831b0bde 0x5c07a86190042 0x201c0ba81ac8037 0x207410f81e306e2))) (q (q (w 0x174c2f7802104c6 0xea014c01701ce 0x67c05183ad0cba 0xdc4152806903a2) (w 0xa41178213035a 0x6e2f780210036 0x162c1ca88c703a1 0x8b411e86a505f2)) (q (w 0x8430c85ef044a 0x9740d340298c42 0x5e400e81c30376 0x87c0f183710ce2) (w 0xa1c0148263103a 0x183c4238611035a 0x50c09c80e901ce 0x186400b80f50ba6)))) (q (q (q (w 0x6c30985ef0042 0x39c02282208043 0x17bc00b801b0042 0xdc402787148037) (w 0x1bc02580e901ce 0x174c00d80170bde 0x184a00bc01b000a 0x40417282810f2a)) (q (w 0x743078725071e 0x1e40b580950ada 0x167403087f1110a 0x4ac09681430336) (w 0x74c2a685ef027a 0x7f200dc0170ba6 0xd844018739000a 0x174c00b813d0036))) (q (q (w 0x80422840218bde 0xd1c42a85c30ef2 0x1b2c11983a5059a 0x5c2e985ef0042) (w 0xd8401881ac8043 0x4f411983471006 0xa62e985ef002e 0x183c39282f70039)) (q (w 0x25405088610586 0x5c09e82211006 0xb631085d30bde 0xbbc308402f8c32) (w 0x169c08e40318c1e 0x5c09e88a510c2 0x165201bc5d30bde 0xbdc01280950df2))))) (q (q (q (q (w 0xc41dc8037003a 0x8c40b387250c1e 0xa4310802f044a 0x5c09e80210c32) (w 0x16ca010c5d30bde 0x6f402d874d0772 0x17bc00b813d02ce 0x12ec31a402f8ba6)) (q (w 0xe3c3d982810a32 0x153401286191056 0x16c02b802f0efe 0x20bc0de874d0092) (w 0x8c40b3816f0e4a 0x5c09e81430466 0x962f7801d0ba6 0xe3c00d877908a1))) (q (q (w 0x1ccc0b5804b0402 0x21540d88339014e 0x17bc00b813d0fe2 0xa4016401b8ba6) (w 0x9400dc01b0c32 0x228c0d640218042 0x5c2e980210036 0x1dfc04082228037)) (q (w 0x229443081cd006e 0x174c2f78017027a 0x9401640218036 0xa600d82eb0042) (w 0x200c1b0806b0359 0x1864014802b068e 0x17bc2e98017027a 0x6c1758021004a)))) (q (q (q (w 0xce4101846a8053 0x84012802910aa 0x5c09e801b05d6 0x54a00bc5ef0ba6) (w 0xb3c42a814500be 0x5c06c877d03da 0x5f4032401b800a 0xe6406a820d0fd6)) (q (w 0x87c42a8145093a 0x7b416782630556 0x5c00d800505b2 0x177415c809e8037) (w 0x1d0407980f50032 0x17940c48745003a 0x17642ed82ef08fe 0x35411581430bc6))) (q (q (w 0x6c3b781dd002e 0xc5a00cc1530006 0xe1427a84c90572 0x8643e285e506be) (w 0x5c00c80950142 0x6c2f185d9050e 0x179200cc1390286 0x176c177847f1082)) (q (w 0x87c01181dd02a6 0x4e400c84b3093a 0x178c2ec80170286 0x1d1200cc01b0456) (w 0x20342ed40218312 0x1dac2f680210bca 0x130c37087310a4a 0x8a4192801d062e)))))) (q (q (q (q (q (w 0x2840ee85690132 0x200c10e85eb012a 0x8ac00c85f30442 0x178c2ec8287002e) (w 0x14200cc1430036 0x5c155849d01aa 0x1d2c41840218036 0x82011c4c70bb6)) (q (w 0x29435540198032 0x6600d80170032 0x62010c017011a 0x22ac012c01710f6) (w 0x8410c8019002e 0xa406a881c8053 0xa600b80190e42 0x10ec03380990039))) (q (q (w 0x90c23687ff00e6 0x64390801b01aa 0x17cc01080a7012a 0x6e014821d002e) (w 0x5c00d80c90049 0x1c2c00440198032 0x16f435b807b1036 0x29c10b80eb093e)) (q (w 0x35400c8143012a 0x25c000401b802e 0x203420280130066 0x145c16a88310632) (w 0x134425d874b0dbe 0xbbc154835f09a6 0x4442b3846f0012 0x5c06980d50b7a)))) (q (q (q (w 0x60208143050e 0xb5420280330575 0xaa41af8831101a 0x1041778143050e) (w 0x6411687348013 0x1d2c28b80088027 0x44c26984d10976 0xa1c154820b1196)) (q (w 0x199a004c2ef0286 0x168400980f7073a 0x33c06180090afe 0x8ac16480010022) (w 0x8b400b80d506fa 0xd1433340098032 0xcec19b82a90b42 0x2440d84c3099e))) (q (q (w 0xb2406780c305de 0x5c06a837d0456 0xf3415e40098286 0x10c15682b7013a) (w 0x124c1d883eb0246 0x224042828f0276 0xe141bf815d010e 0x13cc3a580b30162)) (q (w 0x131c36f83fb0976 0xa1c1be87bf0996 0x4e020835f0286 0x8b42ba83230ca5) (w 0x1a540ab40218032 0xd643d184db055a 0x16ec00881430ca6 0x96020865b06be))))) (q (q (q (q (w 0xb8c29d85cb0aa9 0x16c01286530286 0x840098097028e 0x16642ba88b50cb6) (w 0x4400485bb0caa 0x89411582c90002 0x33c06a8019045a 0x50c143837d002e)) (q (w 0x40f6804c8003 0x1f42000c0170036 0x105c2f5801d064a 0x7441a986b310b6) (w 0x93c03d813902c2 0x15a40a1828706fa 0x5c0a98019045a 0x3dc1ce85dc8013))) (q (q (w 0x4600c822d0ad2 0x4400c822d0571 0x12cc2ed858d0012 0x33c06a80c30002) (w 0x142f14001802e 0x1ad433240098002 0x19642cf82a901ee 0x2304151867f0afa)) (q (w 0x8b40a180a700b6 0x5c06780c30032 0x354002843a8023 0xea2009c01701a6) (w 0x29c02d80110546 0x8b400b80090026 0x178a004c0010032 0x127c127804d029a)))) (q (q (q (w 0x240f6807b0242 0x5c06980d50002 0x118c05688308003 0x6fc129820902e6) (w 0xd7c00b814300a6 0x93c32886490c8e 0x51c00f88c10546 0x1b343ff863f00b6)) (q (w 0x35406980010bb2 0x600c80170186 0xc05385390231 0x260008019002e) (w 0x5c07e80831119 0x22da008c5d90012 0x5c00880a5042a 0x642ec80090002))) (q (q (w 0x4402c888e8023 0x4e00b85d90012 0x1643f380010495 0x176400480170022) (w 0x6c0da80128037 0x1312008c5d90022 0x472009c1430552 0x5c0c1800910ca)) (q (w 0x99c20087548037 0x15241db8101078e 0x131c031847b0e96 0x9c18b878b0996) (w 0x5bc0b683ab0502 0x254126800b02ce 0xe5c1b7835d0a72 0x411280051056))))))) (q (q (q (q (q (q (w 0x8b42b481730022 0xd40be80030032 0x6c00b81890bca 0x149434a84248007) (w 0xe5404a8447072e 0x89400b81430132 0x4419280010032 0xc1c1af8022803f)) (q (w 0x400b8143072e 0x176a010c5e30022 0x1064162835f1062 0x1b843a585250ed2) (w 0x8404a8317098e 0xc2f181d1050e 0x441128143064a 0x64116856902e6))) (q (q (w 0x6c00b81890bca 0x8cc117800a8007 0x5c0be80030bd6 0x1792001c01b0032) (w 0x27c010801d00e2 0x177415c85e30456 0x176c00280f505de 0xe5c079853902a6)) (q (w 0x5c0a180030966 0x440008019045a 0x111a001c01b02e6 0x1b8400e8525072a) (w 0x8940a983070cf6 0x2e2f180110032 0x8cc0b3816f0bd6 0xe5c00c817f094e)))) (q (q (q (w 0x176a010c001002e 0x5cc2f2835f0026 0xe425983970092 0x400b801b0006) (w 0x4e0a18011050e 0x129c19282330bd5 0x178c009817f0042 0x8b42b48011002e)) (q (w 0xc01c84b30032 0x141cb40138036 0x6c00180390966 0x4a001c001002e) (w 0x6400b80030a72 0xc9400540038002 0xb1c11981670bd6 0x8b42b48365094e))) (q (q (w 0x92c10a85390022 0x6400b80010006 0xc1b2822b0c76 0x54a005c001002e) (w 0x400b824904ae 0x176c39584d88027 0x17ac192801f003a 0x129c163823302ce)) (q (w 0x50c11181e10026 0x400183650022 0x641168569002e 0x2e00585e50bc6) (w 0x2a008c24b002d 0xd940088215000a 0x5c00c80010006 0x92c07e87e68017))))) (q (q (q (q (w 0x2400080170006 0x2409340038016 0x6400182170426 0x91a004c001002e) (w 0x58400080170a7e 0x2400c80030426 0x1e52000c00902a6 0x4342fc86e7044e)) (q (w 0x1202001c0990ad6 0x180a004c00101ce 0x181c24081eb0006 0x50c00085f5050e) (w 0x73c00783fe8007 0x7442a582d705da 0x1b9c02e81350fa6 0x19c407480e50bf2))) (q (q (w 0x7ac0a185ff0006 0x342e885f50902 0xbc2005c0170002 0x17440728055026e) (w 0x42408017001a 0x180c047838e8023 0xaa400881cd0f7a 0x3a401e8601118a)) (q (w 0x2c13b85f90dce 0x174424081eb0286 0x2400b80010bee 0x2e00a80108013) (w 0x1ddc18840098012 0xcf43dc874b0f5e 0x206c1548467098e 0x17fc0ad8601050e)))) (q (q (q (w 0x39400285f900ba 0x17d4240814301d2 0x400685f70ba2 0x92a009c009002e) (w 0x1e2400181dd016e 0x1b9c02e85ff02b6 0x120407480e5000a 0x342fb85d10bea)) (q (w 0x4c00480170002 0x2600086e68007 0x20c1768103000d 0x152c42685cb016e) (w 0x69c3d1860305c6 0x7ac2ff81d1050e 0x2400180950bea 0x1804154845f0bf2))) (q (q (w 0x120407280e900ba 0x50c00b800d0ba2 0x1e8a003c0010bee 0x1fc1c782270502) (w 0xf446287bd0396 0xaa400380050022 0x3942fc805d0c02 0x7ac0a1800901d2)) (q (w 0x42fb85d10902 0xe0018095002e 0xf1c19e87b908c9 0xaa426c8287063e) (w 0x17400286010bfe 0x3a4072800b0bf2 0x17442fa84810286 0x5c000800d0bee)))))) (q (w 0x3c22940058006 0xc8c2b5822d046e 0x3a407285f908be 0x3400180050636) (w 0x42e884810bea 0x2e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h111 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),(R Z2911 u128 128),(R Z4045 u27 27)⟩,⟨(R u65 Z452 65),Z1746,Z3390,Z4155⟩,⟨(R u32 Z794 32),(R u98 Z2151 98),Z3810,(R u32 Z794 32)⟩,⟨Z1059,(R (R Z2616 u55 55) u59 59),Z3936,Z1059⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1392 u95 95) u123 123),Z2977,(R Z4063 u29 29)⟩,⟨(R u79 Z544 79),(R u98 Z1840 98),Z3614,(R u79 Z544 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2229,Z3848,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1108 82),Z2680,Z3956,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1481,Z3071,(R (R Z4115 u107 107) u112 112)⟩,⟨Z616,(R u98 Z1936 98),Z3716,Z616⟩,⟨Z950,Z2331,Z3895,Z950⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),Z4003,Z1182⟩⟩,⟨⟨Z400,(R Z1552 u96 96),(R (R Z3225 u125 125) u128 128),(R Z4132 u109 109)⟩,⟨Z720,Z2019,Z3761,Z720⟩,⟨(R u82 Z998 82),Z2512,Z3917,(R u82 Z998 82)⟩,⟨Z1262,Z2789,(R Z4027 u23 23),Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R (R Z2938 u59 59) u61 61),(R Z4049 u27 27)⟩,⟨Z472,Z1764,Z3458,Z4164⟩,⟨(R u79 Z804 79),(R u98 Z2158 98),Z3827,(R u79 Z804 79)⟩,⟨Z1069,(R (R Z2641 u119 119) u123 123),Z3941,Z1069⟩⟩,⟨⟨Z139,(R u32 Z1413 32),Z2992,(R Z4085 u112 112)⟩,⟨(R Z562 u107 107),Z1866,Z3632,(R Z562 u107 107)⟩,⟨(R u82 Z903 82),Z2265,Z3860,(R u82 Z903 82)⟩,⟨(R u82 Z1115 82),Z2691,(R Z3981 u23 23),(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R (R Z1497 u95 95) u125 125),Z3112,(R Z4119 u107 107)⟩,⟨(R (R Z639 u15 15) u29 29),(R u98 Z1944 98),Z3722,(R (R Z639 u15 15) u29 29)⟩,⟨Z961,Z2345,(R Z3900 u23 23),Z961⟩,⟨Z1212,Z2755,Z4010,Z1212⟩⟩,⟨⟨Z405,(R u34 (R u1 Z1663 1) 34),Z3317,(R Z4137 u112 112)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R Z2059 u103 103) u112 112),Z3765,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u82 Z1008 82),(R Z2538 u97 97),(R Z3922 u23 23),(R u82 Z1008 82)⟩,⟨Z1268,Z2802,(R Z4031 u23 23),Z1268⟩⟩⟩,⟨⟨⟨Z88,Z1337,(R (R Z2960 u123 123) u125 125),(R (R Z4055 u29 29) u109 109)⟩,⟨(R Z509 u66 66),(R u98 Z1826 98),Z3496,(R Z509 u66 66)⟩,⟨Z830,Z2185,Z3831,Z830⟩,⟨Z1074,(R (R Z2646 u119 119) u123 123),(R Z3945 u29 29),Z1074⟩⟩,⟨⟨(R u1 Z205 1),Z1428,Z2998,(R (R Z4103 u103 103) u107 107)⟩,⟨Z588,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3641,Z588⟩,⟨(R u82 Z910 82),(R (R Z2272 u107 107) u112 112),Z3868,(R u82 Z910 82)⟩,⟨Z1158,Z2699,(R Z3985 u29 29),Z1158⟩⟩,⟨⟨Z329,Z1532,(R Z3121 u123 123),(R Z4123 u107 107)⟩,⟨Z650,(R (R Z1982 u47 47) u55 55),Z3737,Z650⟩,⟨Z966,(R (R Z2377 u109 109) u112 112),(R Z3906 u103 103),Z966⟩,⟨Z1224,Z2768,(R (R Z4017 u23 23) u27 27),Z1224⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z3325,Z4142⟩,⟨(R u111 (R u79 Z768 79) 111),Z2077,Z3786,(R u111 (R u79 Z768 79) 111)⟩,⟨(R u82 Z1012 82),(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103),(R u82 Z1012 82)⟩,⟨Z1280,(R (R Z2883 u55 55) u64 64),(R Z4036 u27 27),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1381,Z2965,(R Z4059 u29 29)⟩,⟨Z521,(R u98 Z1836 98),Z3553,Z521⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2196 u47 47) u59 59),Z3839,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1089 18),Z2654,(R Z3951 u109 109),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1440,Z3010,(R Z4110 u103 103)⟩,⟨Z608,(R u34 Z1916 34),Z3683,Z608⟩,⟨Z917,(R (R Z2300 u47 47) u61 61),Z3876,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R Z3996 u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z340 79),Z1536,(R (R Z3200 u61 61) u64 64),(R Z4127 u109 109)⟩,⟨Z674,Z2013,Z3756,Z674⟩,⟨(R u18 Z981 18),(R (R Z2460 u47 47) u64 64),Z3911,(R u18 Z981 18)⟩,⟨(R Z1233 u96 96),Z2782,(R (R Z4023 u23 23) u107 107),(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1739 98),Z3335,Z4148⟩,⟨Z790,(R u34 Z2125 34),Z3803,Z790⟩,⟨Z1052,(R u98 (R u82 Z2586 82) 98),Z3932,Z1052⟩,⟨Z1288,(R (R Z2907 u119 119) u128 128),(R (R Z4041 u27 27) u112 112),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1322 82),Z2912,(R Z4046 u27 27)⟩,⟨Z455,Z1751,Z3439,Z4157⟩,⟨Z795,(R u98 Z2152 98),Z3816,Z795⟩,⟨Z1063,(R (R Z2619 u55 55) u59 59),Z3937,Z1063⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1393 u95 95) u123 123),Z2978,(R Z4064 u29 29)⟩,⟨Z546,(R u98 Z1841 98),Z3618,Z546⟩,⟨(R u18 (R Z900 u2 2) 18),Z2230,Z3854,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1109 82),Z2681,Z3958,(R u82 Z1109 82)⟩⟩,⟨⟨Z255,Z1490,(R (R Z3092 u59 59) u64 64),(R Z4116 u107 107)⟩,⟨Z618,(R u98 Z1937 98),Z3718,Z618⟩,⟨Z951,Z2332,Z3896,Z951⟩,⟨(R u32 Z1199 32),(R (R Z2750 u119 119) u125 125),Z4004,(R u32 Z1199 32)⟩⟩,⟨⟨Z402,(R u32 (R u31 Z1612 31) 32),(R (R Z3226 u125 125) u128 128),(R Z4134 u112 112)⟩,⟨Z721,Z2020,Z3762,Z721⟩,⟨(R u82 Z999 82),Z2513,Z3918,(R u82 Z999 82)⟩,⟨Z1264,Z2793,(R Z4028 u23 23),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),Z2947,(R Z4051 u29 29)⟩,⟨Z486,(R (R (R Z1793 u97 97) u103 103) u107 107),Z3488,Z4165⟩,⟨(R u79 Z805 79),(R u98 Z2160 98),Z3828,(R u79 Z805 79)⟩,⟨Z1070,(R (R Z2642 u119 119) u123 123),Z3942,Z1070⟩⟩,⟨⟨(R Z190 u66 66),(R Z1418 u27 27),Z2994,Z4093⟩,⟨Z565,Z1867,Z3633,Z565⟩,⟨(R u82 Z906 82),Z2269,Z3861,(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),Z2693,(R Z3982 u23 23),(R u82 Z1119 82)⟩⟩,⟨⟨Z307,(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R Z4120 u107 107)⟩,⟨(R u79 Z645 79),(R u98 Z1948 98),Z3724,(R u79 Z645 79)⟩,⟨Z962,Z2374,(R Z3901 u27 27),Z962⟩,⟨Z1214,Z2762,Z4012,Z1214⟩⟩,⟨⟨Z406,(R u34 (R u1 Z1666 1) 34),Z3319,(R Z4138 u112 112)⟩,⟨(R u79 Z761 79),Z2064,Z3773,(R u79 Z761 79)⟩,⟨(R u82 Z1009 82),(R Z2539 u97 97),(R Z3923 u27 27),(R u82 Z1009 82)⟩,⟨Z1273,Z2805,(R Z4032 u23 23),Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R (R Z2961 u123 123) u125 125),(R (R Z4056 u29 29) u112 112)⟩,⟨(R Z510 u66 66),(R u98 Z1827 98),Z3500,(R Z510 u66 66)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2191 u47 47) u59 59),Z3833,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,Z2647,Z3947,Z1076⟩⟩,⟨⟨(R u1 Z206 1),Z1429,Z3001,(R (R Z4104 u103 103) u109 109)⟩,⟨Z590,Z1905,Z3674,Z590⟩,⟨(R u82 Z912 82),(R (R Z2274 u107 107) u112 112),Z3873,(R u82 Z912 82)⟩,⟨Z1161,Z2700,(R Z3986 u29 29),Z1161⟩⟩,⟨⟨(R u79 Z331 79),Z1533,(R (R Z3122 u123 123) u128 128),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u79 Z656 79),(R (R Z1983 u47 47) u55 55),Z3738,(R u79 Z656 79)⟩,⟨Z967,(R (R Z2456 u47 47) u64 64),(R Z3907 u107 107),Z967⟩,⟨Z1227,Z2776,(R (R Z4018 u23 23) u29 29),Z1227⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1735 98),Z3327,Z4144⟩,⟨(R (R u79 Z771 79) u95 95),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3789,(R (R u79 Z771 79) u95 95)⟩,⟨Z1023,(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107),Z1023⟩,⟨Z1282,(R (R Z2884 u55 55) u64 64),(R (R Z4038 u27 27) u103 103),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1388 u95 95),Z2966,(R Z4060 u29 29)⟩,⟨(R u79 Z539 79),(R u98 Z1837 98),Z3559,(R u79 Z539 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,Z3840,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1094 18),Z2655,(R Z3952 u112 112),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1441 u96 96),Z3015,(R Z4112 u103 103)⟩,⟨Z612,(R u34 Z1917 34),Z3684,Z612⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2302 u47 47) u61 61),Z3877,(R (R Z938 u23 23) u27 27)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R Z3997 u109 109),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z343 79),Z1545,(R (R Z3201 u61 61) u64 64),(R Z4128 u109 109)⟩,⟨Z694,Z2014,Z3758,Z694⟩,⟨(R u18 Z985 18),(R Z2461 u64 64),Z3914,(R u18 Z985 18)⟩,⟨(R Z1234 u96 96),Z2783,(R (R Z4024 u23 23) u109 109),(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1740 98),Z3339,Z4150⟩,⟨(R u32 Z791 32),Z2140,Z3806,(R u32 Z791 32)⟩,⟨Z1053,(R u98 (R u82 Z2587 82) 98),Z3933,Z1053⟩,⟨(R u18 Z1297 18),(R Z2908 u119 119),(R Z4042 u27 27),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R (R Z2933 u59 59) u61 61),(R Z4047 u27 27)⟩,⟨Z460,Z1752,Z3445,Z4159⟩,⟨(R u32 Z796 32),(R u98 Z2154 98),Z3823,(R u32 Z796 32)⟩,⟨Z1064,(R (R Z2620 u55 55) u59 59),Z3938,Z1064⟩⟩,⟨⟨(R u65 Z129 65),Z1394,Z2990,(R Z4079 u103 103)⟩,⟨(R u79 Z550 79),Z1852,Z3619,(R u79 Z550 79)⟩,⟨(R u82 Z901 82),Z2233,Z3858,(R u82 Z901 82)⟩,⟨(R u82 Z1113 82),Z2682,Z3959,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1495 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R Z4117 u107 107)⟩,⟨Z625,(R u98 Z1942 98),Z3719,Z625⟩,⟨Z952,Z2333,Z3898,Z952⟩,⟨(R u32 Z1202 32),(R (R Z2752 u119 119) u125 125),Z4006,(R u32 Z1202 32)⟩⟩,⟨⟨Z403,(R u32 (R u31 Z1614 31) 32),(R (R Z3227 u125 125) u128 128),(R Z4135 u112 112)⟩,⟨(R u111 (R u79 Z754 79) 111),Z2021,Z3763,(R u111 (R u79 Z754 79) 111)⟩,⟨(R u82 Z1000 82),Z2525,Z3920,(R u82 Z1000 82)⟩,⟨Z1265,Z2794,(R Z4029 u23 23),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),Z2958,(R (R Z4053 u29 29) u103 103)⟩,⟨Z497,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3489,Z4166⟩,⟨(R u79 Z808 79),(R u98 Z2161 98),Z3829,(R u79 Z808 79)⟩,⟨Z1071,(R Z2643 u119 119),(R Z3943 u23 23),Z1071⟩⟩,⟨⟨(R Z191 u66 66),Z1423,Z2995,Z4095⟩,⟨Z569,Z1868,Z3637,Z569⟩,⟨(R u82 Z907 82),(R (R Z2270 u107 107) u112 112),Z3863,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2696,(R Z3983 u27 27),(R u82 Z1120 82)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1500,(R (R Z3119 u123 123) u128 128),(R Z4121 u107 107)⟩,⟨(R u79 Z646 79),(R u98 Z1950 98),Z3733,(R u79 Z646 79)⟩,⟨Z963,Z2375,(R Z3902 u29 29),Z963⟩,⟨Z1215,Z2763,Z4014,Z1215⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),Z3321,(R Z4139 u112 112)⟩,⟨(R u111 (R u79 Z763 79) 111),Z2065,Z3774,(R u111 (R u79 Z763 79) 111)⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2551 18) 34),(R Z3924 u29 29),(R u82 Z1010 82)⟩,⟨Z1274,Z2859,(R Z4033 u23 23),Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1370,(R Z2962 u123 123),(R Z4057 u29 29)⟩,⟨Z512,(R u98 Z1828 98),Z3505,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2193 u47 47) u59 59),Z3835,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1077 18),Z2652,(R Z3949 u103 103),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1430,Z3003,(R (R Z4105 u103 103) u112 112)⟩,⟨Z598,(R u34 Z1906 34),Z3680,Z598⟩,⟨(R u82 Z914 82),(R (R Z2297 u47 47) u61 61),Z3874,(R u82 Z914 82)⟩,⟨Z1167,(R (R Z2721 u55 55) u61 61),Z3991,Z1167⟩⟩,⟨⟨Z332,Z1534,Z3177,(R Z4125 u109 109)⟩,⟨(R u79 Z658 79),(R (R Z1984 u47 47) u55 55),Z3739,(R u79 Z658 79)⟩,⟨(R u18 Z972 18),(R (R Z2458 u47 47) u64 64),(R Z3908 u109 109),(R u18 Z972 18)⟩,⟨(R Z1229 u96 96),Z2778,(R Z4020 u23 23),(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),Z3328,Z4146⟩,⟨Z777,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3791,Z777⟩,⟨(R (R Z1044 u23 23) u29 29),(R u98 (R u82 Z2577 82) 98),(R Z3930 u109 109),(R (R Z1044 u23 23) u29 29)⟩,⟨Z1285,Z2898,(R (R Z4039 u27 27) u107 107),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2968,(R Z4061 u29 29)⟩,⟨Z541,(R u98 Z1838 98),Z3582,Z541⟩,⟨(R u82 (R u65 Z862 65) 82),Z2224,Z3841,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1103 82),Z2656,Z3954,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1446 u96 96),Z3016,(R Z4113 u103 103)⟩,⟨Z614,Z1929,Z3686,Z614⟩,⟨Z948,Z2329,Z3878,Z948⟩,⟨(R (R Z1180 u95 95) u119 119),Z2733,(R Z3998 u109 109),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z353,Z1546,Z3221,(R Z4129 u109 109)⟩,⟨Z718,Z2016,Z3759,Z718⟩,⟨(R u18 Z986 18),Z2488,Z3915,(R u18 Z986 18)⟩,⟨Z1235,Z2787,(R (R Z4025 u23 23) u112 112),Z1235⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1742 98),Z3341,Z4152⟩,⟨Z792,(R u98 Z2145 98),Z3808,Z792⟩,⟨Z1057,Z2594,Z3934,Z1057⟩,⟨(R u18 Z1303 18),(R (R Z2909 u119 119) u128 128),(R Z4043 u27 27),(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),(R (R Z2935 u59 59) u61 61),(R Z4048 u27 27)⟩,⟨Z471,Z1763,Z3449,Z4162⟩,⟨(R u32 Z797 32),(R u98 Z2157 98),Z3826,(R u32 Z797 32)⟩,⟨Z1065,Z2624,Z3939,Z1065⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1412 32),Z2991,(R Z4081 u107 107)⟩,⟨(R u79 Z555 79),Z1854,Z3620,(R u79 Z555 79)⟩,⟨(R u82 Z902 82),Z2242,Z3859,(R u82 Z902 82)⟩,⟨(R u82 Z1114 82),Z2690,Z3960,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1496 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R Z4118 u107 107)⟩,⟨Z627,(R u98 Z1943 98),Z3721,Z627⟩,⟨Z960,Z2339,Z3899,Z960⟩,⟨Z1211,Z2753,Z4008,Z1211⟩⟩,⟨⟨Z404,(R (R u32 Z1632 32) u64 64),(R Z3229 u128 128),(R Z4136 u112 112)⟩,⟨(R u111 (R u79 Z757 79) 111),Z2031,Z3764,(R u111 (R u79 Z757 79) 111)⟩,⟨(R u82 Z1007 82),(R Z2537 u97 97),Z3921,(R u82 Z1007 82)⟩,⟨Z1267,Z2795,(R Z4030 u23 23),Z1267⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1334 82),(R (R Z2959 u123 123) u125 125),(R (R Z4054 u29 29) u107 107)⟩,⟨Z501,(R u34 Z1815 34),Z3495,Z4167⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z2163 98),Z3830,(R (R Z829 u96 96) u112 112)⟩,⟨Z1072,(R (R Z2645 u119 119) u123 123),(R Z3944 u27 27),Z1072⟩⟩,⟨⟨Z194,Z1424,Z2997,Z4097⟩,⟨Z571,Z1888,Z3639,Z571⟩,⟨(R u82 Z909 82),(R (R Z2271 u107 107) u112 112),Z3866,(R u82 Z909 82)⟩,⟨Z1156,Z2697,(R Z3984 u27 27),Z1156⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1516 32),(R (R Z3120 u123 123) u128 128),(R Z4122 u107 107)⟩,⟨(R u79 Z647 79),(R (R Z1979 u47 47) u55 55),Z3735,(R u79 Z647 79)⟩,⟨Z964,(R (R Z2376 u109 109) u112 112),Z3904,Z964⟩,⟨Z1218,Z2767,Z4016,Z1218⟩⟩,⟨⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),Z3323,(R Z4140 u112 112)⟩,⟨(R u111 (R u79 Z765 79) 111),Z2076,Z3784,(R u111 (R u79 Z765 79) 111)⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2557 18) 34),Z3926,(R u82 Z1011 82)⟩,⟨Z1277,(R (R Z2880 u55 55) u64 64),(R (R Z4034 u27 27) u29 29),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1375,(R (R Z2964 u123 123) u125 125),(R Z4058 u29 29)⟩,⟨Z516,(R u98 Z1829 98),Z3524,Z516⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2195 u47 47) u59 59),Z3837,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1083 18),Z2653,(R Z3950 u107 107),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1436,Z3004,(R Z4107 u103 103)⟩,⟨Z603,(R u34 Z1910 34),Z3682,Z603⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2299 u47 47) u61 61),Z3875,(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2722 u55 55) u61 61),(R Z3994 u103 103),(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z334 79),Z1535,(R (R Z3198 u61 61) u64 64),(R Z4126 u109 109)⟩,⟨Z671,Z2011,Z3741,Z671⟩,⟨(R u18 Z974 18),(R (R Z2459 u47 47) u64 64),(R Z3909 u112 112),(R u18 Z974 18)⟩,⟨(R Z1232 u96 96),Z2781,(R (R Z4022 u23 23) u103 103),(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1737 98),Z3333,Z4147⟩,⟨(R u32 Z789 32),Z2117,Z3801,(R u32 Z789 32)⟩,⟨Z1051,(R u98 (R u82 Z2583 82) 98),(R Z3931 u112 112),Z1051⟩,⟨Z1286,(R (R Z2906 u119 119) u128 128),(R (R Z4040 u27 27) u109 109),Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),Z2972,(R Z4062 u29 29)⟩,⟨(R u79 Z543 79),(R u98 Z1839 98),Z3613,(R u79 Z543 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2228,Z3847,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1107 82),Z2678,Z3955,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1478,Z3017,(R (R Z4114 u107 107) u109 109)⟩,⟨Z615,(R u98 Z1932 98),Z3710,Z615⟩,⟨Z949,Z2330,Z3881,Z949⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2747 u119 119) u125 125),(R Z4000 u112 112),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z361,(R Z1547 u96 96),(R (R Z3224 u125 125) u128 128),(R Z4130 u109 109)⟩,⟨Z719,Z2017,Z3760,Z719⟩,⟨(R u82 Z997 82),Z2499,Z3916,(R u82 Z997 82)⟩,⟨(R (R Z1256 u27 27) u29 29),Z2788,(R Z4026 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3384,Z4153⟩,⟨(R u32 Z793 32),(R u98 Z2148 98),Z3809,(R u32 Z793 32)⟩,⟨Z1058,(R (R Z2615 u55 55) u59 59),Z3935,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2910 u119 119) u128 128),(R Z4044 u27 27),(R u82 Z1316 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
