import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655075131446) (lf 155655) (lf 155655)) (lf 4094009387) (lf 132505178595533) (lf 1139544861982818492)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 30239992635415) (lf 52232909905947) (lf 3375425)) (node (lf 32437673631771) (lf 35738222026797) (lf 57731273269289) (lf 3416479)) (node (lf 417827) (lf 963883583378350214) (lf 1990771) (lf 131951865233436))) (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (lf 91277957943850287122169870) (lf 63228026200147) (lf 8658034753)) (node (lf 936828446616682632) (lf 100617260679318) (lf 16980353243) (lf 3162451)) (node (lf 102814874558603) (lf 139100906021021) (lf 59930564976683) (lf 95667175669776)) (node (lf 30239321546759) (lf 1663051) (lf 68727329415221) (lf 131951999451166))) (node (node (node (lf 5033385995) (lf 15704342595) (lf 5033385995) (lf 5033385995)) (lf 62125695672337) (lf 1745107) (lf 3473695)) (node (lf 14161436819) (lf 136901614297269) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 990895282651873428) (lf 4228243487) (lf 139104396091627) (lf 86871619387416)) (node (lf 8486322021408760414342) (lf 14027432139) (lf 2039929) (lf 1335397))) (node (node (node (lf 774704907479523466) (lf 15705227370) (lf 774704907479523466) (lf 774704907479523466)) (lf 8929061900174174208146) (lf 2040023) (lf 3522863)) (node (lf 100615985488019) (lf 33539064422427) (lf 108203214782563297027211302) (lf 3424627)) (node (lf 10671571086) (lf 1745097) (lf 7449960527) (lf 136349643374616)) (node (lf 58827831877675) (lf 100949364644900102929432590) (lf 1990875) (lf 119858445107246)))) (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 16174948559) (lf 1056831)) (node (node (lf 113810124955787) (lf 136355146301546) (lf 113810124955787) (lf 113810124955787)) (lf 93696104730989123407855654) (lf 12765570287405265141786) (lf 3547567)) (node (lf 50031738724379) (lf 68723570860077) (lf 108807751488355205353373736) (lf 3359103)) (node (lf 1466531) (lf 5436416071) (lf 13651122103080490647602) (lf 10940039198))) (node (node (node (lf 11208417415) (lf 119859653066816) (lf 11208417415) (lf 11208417415)) (lf 96218677297294) (lf 120410953392339) (lf 3195139)) (node (lf 1204243) (lf 35737953558569) (lf 16980353229) (lf 3391835)) (node (lf 102815008776331) (lf 139101174472877) (lf 13355938164155175485482) (lf 9664225296)) (node (lf 88859811120682653817520134) (lf 113813212455051) (lf 112434676557187076642734132) (lf 11677319203))) (node (node (node (lf 10403045515) (lf 16912449603) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 1745045) (lf 3195173)) (node (lf 954862087519248530) (lf 101717107875993) (lf 133056343859362) (lf 3309929)) (node (lf 2080595991) (lf 12953551032) (lf 139104396091597) (lf 100065759117336)) (node (lf 3825541159) (lf 14832771277) (lf 113643749955258445950943288) (lf 16107462768))) (node (node (node (lf 25840603766799) (lf 16913186940) (lf 25840603766799) (lf 25840603766799)) (lf 7852204085) (lf 16711868569) (lf 3424567)) (node (lf 118208171532423) (lf 11584834533905444192282) (lf 127558852821190) (lf 3342709)) (node (lf 2080612369) (lf 56630151028807) (lf 7449731119) (lf 10940022812)) (node (lf 102816082665643) (lf 114912858267791) (lf 1794235) (lf 131953073193006)))) (node (node (node (node (lf 1335443) (lf 14362820666) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 14027432081) (lf 909407)) (node (node (lf 113811198697607) (lf 138554572243056) (lf 113811198697607) (lf 113811198697607)) (lf 101717107957927) (lf 14698569883) (lf 3293509)) (node (lf 50031738707987) (lf 68723839311901) (lf 136905372803273) (lf 3473791)) (node (lf 1417379) (lf 15638012103) (lf 16309313715) (lf 105563719991326))) (node (node (node (lf 84122371432583) (lf 133053792796736) (lf 84122371432583) (lf 84122371432583)) (lf 96218677297294) (lf 120410953375891) (lf 3416479)) (node (lf 5570256915) (lf 66524279136281) (lf 6376087631) (lf 3539291)) (node (lf 6862900449933387776138) (lf 4362592311) (lf 1062978719843958954) (lf 9664503824)) (node (lf 100616656707719) (lf 129206509461643) (lf 1135041812513849524) (lf 12482723875))) (node (node (node (lf 13624369291) (lf 128656685744206) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 14430134423) (lf 3162411)) (node (lf 30238650327059) (lf 136902151184565) (lf 893029) (lf 3506539)) (node (lf 17044242358287) (lf 1581240) (lf 1080994218401956012) (lf 113259898847256)) (node (lf 12416524455) (lf 14832738445) (lf 16712114361) (lf 16644333688))) (node (node (node (lf 25840603750407) (lf 133055537627226) (lf 25840603750407) (lf 25840603750407)) (lf 16443154611) (lf 1646745) (lf 3359035)) (node (lf 7896026202252887867526) (lf 12685107355) (lf 127558852591782) (lf 3424633)) (node (lf 4362330129) (lf 118211393167559) (lf 111225898279995991999184944) (lf 105563585773596)) (node (lf 102816082649227) (lf 114363102478478) (lf 14020102025498824900700) (lf 102266795671606)))) (node (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 34637770743847) (lf 132505178546321) (lf 8658067577)) (node (lf 7600842263877932630150) (lf 828762948696850582) (lf 68725718605901) (lf 3359055)) (node (lf 102815008792731) (lf 106115557187741) (lf 1117020816129196200) (lf 85771570872336)) (node (lf 1482925) (lf 14027399305) (lf 2007157) (lf 119857371365406))) (node (node (node (lf 900812294652502150) (lf 1753155) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 1089990970819895442) (lf 3547567)) (node (lf 12013723795) (lf 66524279021593) (lf 1802448) (lf 3309923)) (node (lf 121506572230797) (lf 4228341807) (lf 62129722712109) (lf 133050571571216)) (node (lf 127005338427527) (lf 6241755211) (lf 8121147447) (lf 13825761358))) (node (node (node (lf 95118293049483) (lf 138552290541646) (lf 95118293049483) (lf 95118293049483)) (lf 102816619585683) (lf 1761493) (lf 3408175)) (node (lf 87421443301511) (lf 9150418326558640242840) (lf 57731273252903) (lf 3457393)) (node (lf 87421577519247) (lf 811075) (lf 7584211047) (lf 126454038577176)) (node (lf 15637881001) (lf 61028197556239) (lf 2072811) (lf 105564793733166))) (node (node (node (lf 113809185431691) (lf 16643981413) (lf 113809185431691) (lf 113809185431691)) (lf 12685058197) (lf 52233044189267) (lf 3506491)) (node (lf 12416393367) (lf 12550758555) (lf 62129454243913) (lf 3187075)) (node (lf 4362280977) (lf 127008023109831) (lf 16175169768) (lf 119857237147676)) (node (lf 8633859947400709554314) (lf 62127843434513) (lf 16980484317) (lf 14362787894))))) (node (node (node (node (node (lf 548875) (lf 131953610063926) (lf 548875) (lf 548875)) (lf 7315234859) (lf 114912858316945) (lf 1056887)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 65424633258023) (lf 12765570287955625001034) (lf 3408193)) (node (lf 50029859676187) (lf 35738222026781) (lf 66528037642313) (lf 3441021)) (node (lf 811043) (lf 1035941177416278150) (lf 64329148555347) (lf 133051376877596))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 91277957943850287122137102) (lf 63228026183699) (lf 8657969217)) (node (lf 114358941237388) (lf 1515577) (lf 14832853149) (lf 3293523)) (node (lf 120407060603019) (lf 106115557138589) (lf 13355938164705535475786) (lf 100065222246416)) (node (lf 56628540153895) (lf 58829979639883) (lf 64329148440629) (lf 133051511095326))) (node (node (node (lf 5033517067) (lf 16107044931) (lf 5033517067) (lf 5033517067)) (lf 62125695639569) (lf 14832804051) (lf 3490079)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 990895282651873420) (lf 1581121) (lf 132507057873101) (lf 10200834072)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 66528440393785) (lf 15436374118))) (node (node (node (lf 918828891648401546) (lf 16107880560) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825639475) (lf 1761433) (lf 3162419)) (node (lf 118208171532435) (lf 11584834534455804051498) (lf 128108608643239) (lf 3473779)) (node (lf 10671538318) (lf 1745101) (lf 7449960495) (lf 138548666662936)) (node (lf 32438747488267) (lf 100949364644899552838074382) (lf 1990843) (lf 11677769774)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 15906218155) (lf 14027448465) (lf 974959)) (node (node (lf 113811198697611) (lf 138554169589866) (lf 113811198697611) (lf 113811198697611)) (lf 93696104730989123407855638) (lf 121510733439131) (lf 3178821)) (node (lf 32437673615379) (lf 68723570860061) (lf 136905372803303) (lf 3383707)) (node (lf 1859747) (lf 7047028807) (lf 13651122103080490516530) (lf 95668115193886))) (node (node (node (lf 13355901063) (lf 126456722931776) (lf 13355901063) (lf 13355901063)) (lf 11745444006) (lf 133605092925651) (lf 3293443)) (node (lf 1812127763) (lf 35737953558553) (lf 14832738461) (lf 3440987)) (node (lf 120407194820747) (lf 139101174472861) (lf 130307900334251) (lf 113259361976336)) (node (lf 100617059377319) (lf 120410282221707) (lf 139104933028083) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 14362984526) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 16443482325) (lf 3309861)) (node (lf 1237015) (lf 136901614297257) (lf 133056612294818) (lf 3359083)) (node (lf 2080595983) (lf 12953551032) (lf 139104396091565) (lf 102264782405656)) (node (lf 3825606697) (lf 15906513101) (lf 13872528070710259515448) (lf 16241279011))) (node (node (node (lf 43432789811215) (lf 126458467762266) (lf 43432789811215) (lf 43432789811215)) (lf 7852236853) (lf 2040021) (lf 3473719)) (node (lf 118209782210711) (lf 12685107379) (lf 127558852821158) (lf 3252619)) (node (lf 4362330141) (lf 56630151012359) (lf 1974385) (lf 95667980976156)) (node (lf 96218878664843) (lf 113813078204559) (lf 1135040162709586106) (lf 133052584837166)))) (node (node (node (node (lf 89070240874630) (lf 119859250413626) (lf 89070240874630) (lf 89070240874630)) (lf 1433647) (lf 132505178579089) (lf 909375)) (node (node (lf 113811198828687) (lf 136355683172466) (lf 113811198828687) (lf 113811198828687)) (lf 101717107957911) (lf 990912328639266970) (lf 3342661)) (node (lf 50031738707979) (lf 95509714830349899516968988) (lf 136905372803241) (lf 3506559)) (node (lf 1482915) (lf 13490512009) (lf 16309182643) (lf 10603749406))) (node (node (node (lf 92919001325703) (lf 136352327729216) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622125) (lf 133605092909203) (lf 3449251)) (node (lf 10134659219) (lf 66524816023605) (lf 6376087583) (lf 3318163)) (node (lf 8043618171440365453450) (lf 4362592303) (lf 1941613) (lf 126453501706256)) (node (lf 127005875314855) (lf 1053962173263995018) (lf 1135043461982617780) (lf 12483584058))) (node (node (node (lf 13624500363) (lf 131955220676686) (lf 13624500363) (lf 13624500363)) (lf 92487031301390908245950482) (lf 14430036119) (lf 3244331)) (node (lf 30238650327047) (lf 106115288604825) (lf 958565) (lf 3375473)) (node (lf 52228882915343) (lf 581699) (lf 1135037413930401964) (lf 14362542104)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 16712016057) (lf 16912769148))) (node (node (node (lf 43433863667727) (lf 136354072559706) (lf 43433863667727) (lf 43433863667727)) (lf 12685090997) (lf 2039961) (lf 3391803)) (node (lf 1253401) (lf 102816351084699) (lf 127008761233574) (lf 3449251)) (node (lf 1946361873) (lf 127007486189767) (lf 111225898279995991998988336) (lf 10469531676)) (node (lf 129205167055019) (lf 114363102445710) (lf 14020102025498824900668) (lf 105565330604086)))) (node (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 25841409253391) (lf 16174948497) (lf 8658067569)) (node (lf 114908697059469) (lf 101167352135846) (lf 68725718605853) (lf 3408207)) (node (lf 120407194837147) (lf 139101174472891) (lf 1117024664621220008) (lf 86871082516496)) (node (lf 98967590600866) (lf 1908937) (lf 68727597867123) (lf 10604027934))) (node (node (node (lf 1138699) (lf 14630469699) (lf 1138699) (lf 1138699)) (lf 35737416622097) (lf 6241820755) (lf 3383707)) (node (lf 14161207443) (lf 94298575369917379513745432) (lf 1859683) (lf 3342691)) (node (lf 121508719730829) (lf 4228341791) (lf 68726792478765) (lf 136349106503696)) (node (lf 127005875298439) (lf 7315497035) (lf 7986896999) (lf 1753123))) (node (node (node (lf 112710479093899) (lf 14631485530) (lf 112710479093899) (lf 112710479093899)) (lf 133603213631667) (lf 16711868629) (lf 3440943)) (node (lf 100615985504407) (lf 9150449853405299277976) (lf 108203214782563847118798918) (lf 3482023)) (node (lf 87421510402190) (lf 696393) (lf 7584211023) (lf 128653061865496)) (node (lf 15637749897) (lf 52232104501263) (lf 2072795) (lf 11677491246))) (node (node (node (lf 87420906365063) (lf 128658296356966) (lf 87420906365063) (lf 87420906365063)) (lf 16443220149) (lf 52233044189259) (lf 3522875)) (node (lf 12416393353) (lf 846779546229620890) (lf 62129454243881) (lf 3219847)) (node (lf 1335331) (lf 118211393151111) (lf 16175169744) (lf 10469810204)) (node (lf 8633913990596238000266) (lf 62127843418129) (lf 16980353213) (lf 119858981978166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053121708086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 14027448521) (lf 1056879)) (node (node (lf 113811198713999) (lf 131957099724906) (lf 113811198713999) (lf 113811198713999)) (lf 65424633258007) (lf 12765570287955625000986) (lf 3473729)) (node (lf 50029725442067) (lf 68723839311931) (lf 66528037642281) (lf 3473789)) (node (lf 1368227) (lf 1035945575462789254) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 91277957943849737030778894) (lf 12470404363979179180050) (lf 3162371)) (node (lf 114358941237384) (lf 35737953558581) (lf 16980353237) (lf 3342675)) (node (lf 102815008776339) (lf 139101174472885) (lf 13355938164705535475754) (lf 102264245534736)) (node (lf 30239724199943) (lf 120410416455883) (lf 68727597867093) (lf 136350046027806))) (node (node (node (lf 9597722763) (lf 16241279043) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 1810645) (lf 3522847)) (node (lf 117108525670547) (lf 106115288719513) (lf 133606435250403) (lf 3506535)) (node (lf 990895282651824268) (lf 35738356228145) (lf 132507057873069) (lf 10939990040)) (node (lf 1384489) (lf 15906480331) (lf 66528440295481) (lf 15704342563))) (node (node (node (lf 918828892453707914) (lf 16242098290) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094074931) (lf 16711868617) (lf 3359031)) (node (lf 118209782145171) (lf 11584834534455804051482) (lf 128108608413863) (lf 3506547)) (node (lf 87421510402190) (lf 14228750536) (lf 7449927759) (lf 86871887822876)) (node (lf 58827831894059) (lf 114912858300615) (lf 1925339) (lf 126455514972206)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 12684992653) (lf 132505178595473) (lf 974943)) (node (node (lf 96217938911367) (lf 133057014022256) (lf 96217938911367) (lf 96217938911367)) (lf 93696104730989123407757334) (lf 14832853195) (lf 3195205)) (node (lf 32437673615371) (lf 68723839311925) (lf 132506789404873) (lf 3408255)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 13651122102529593851954) (lf 100066161770526))) (node (node (node (lf 13356032135) (lf 128655746220096) (lf 13356032135) (lf 13356032135)) (lf 11745443982) (lf 118211795902611) (lf 3326211)) (node (lf 5570224147) (lf 66524816023607) (lf 16980353181) (lf 3473755)) (node (lf 120409073901723) (lf 9298010295745849426076) (lf 15772442827) (lf 14362476560)) (node (lf 96218610196615) (lf 129207314800843) (lf 139104933028021) (lf 12214255651))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 63225878454323) (lf 14832803989) (lf 3326245)) (node (lf 30238247673875) (lf 136901614297241) (lf 827491) (lf 3391851)) (node (lf 6375596059) (lf 12953551032) (lf 132507057627309) (lf 105563317338136)) (node (lf 7046832169) (lf 14027432077) (lf 13872528070710259417144) (lf 16241680498))) (node (node (node (lf 43433863553039) (lf 128657491050586) (lf 43433863553039) (lf 43433863553039)) (lf 12416622771) (lf 1745049) (lf 3522871)) (node (lf 118209782145159) (lf 103916399583387) (lf 1044962122311188646) (lf 3375481)) (node (lf 2080579601) (lf 12027628456416746422278) (lf 62129722695761) (lf 100066027552796)) (node (lf 129204361732267) (lf 114363102478534) (lf 2072701) (lf 136351119769646)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 26941189349415) (lf 16174948553) (lf 778303)) (node (node (lf 6420178585566483398790) (lf 138554706460786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 101717107859607) (lf 1810525) (lf 3211591)) (node (lf 87421711769747) (lf 106115557187765) (lf 132506789159081) (lf 3539327)) (node (lf 1417385) (lf 1712329) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 110512261177481) (lf 138551351017536) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688749) (lf 981902380739747986) (lf 3482023)) (node (lf 10403094675) (lf 66524279119897) (lf 6375989279) (lf 3514795)) (node (lf 1286173) (lf 4362592287) (lf 68727060930667) (lf 128652524994576)) (node (lf 100617059360903) (lf 1679437) (lf 8121147507) (lf 12886237248))) (node (node (node (lf 86321394720907) (lf 133054732320846) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 118211661586583) (lf 3309867)) (node (lf 87421443301523) (lf 136902151184553) (lf 1892455) (lf 3408241)) (node (lf 52228882882575) (lf 614467) (lf 1135039063399170220) (lf 119856968712216)) (node (lf 15637749927) (lf 1695823) (lf 136905574121656) (lf 100067235512366))) (node (node (node (lf 87420906365067) (lf 138553095848026) (lf 87420906365067) (lf 87420906365067)) (lf 12416622741) (lf 1117010369560772760) (lf 3440955)) (node (lf 10268893333) (lf 12550824107) (lf 1908841) (lf 3473785)) (node (lf 4362313753) (lf 113812943986823) (lf 111225898279995991730552880) (lf 113260167282716)) (node (lf 129204361715851) (lf 113813011087502) (lf 14020102025498824769596) (lf 12214362166)))) (node (node (node (node (lf 9597689991) (lf 133053390143546) (lf 9597689991) (lf 9597689991)) (lf 61026049810471) (lf 8855378520966094717072) (lf 8658067521)) (node (lf 114908697059465) (lf 101167352135830) (lf 14832853205) (lf 3457359)) (node (lf 102814874558611) (lf 103916399665309) (lf 1925227) (lf 9663963152)) (node (lf 1368103) (lf 1646729) (lf 66528306159701) (lf 126454441230366))) (node (node (node (lf 1812062219) (lf 827459) (lf 1812062219) (lf 1812062219)) (lf 62126769446959) (lf 7852433491) (lf 3408159)) (node (lf 12013756563) (lf 106115288719541) (lf 63229100089443) (lf 3359079)) (node (lf 846763051944411276) (lf 4228309039) (lf 68727060930637) (lf 138548129792016)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 7986896951) (lf 1753251))) (node (node (node (lf 95118293082253) (lf 1753189) (lf 95118293082253) (lf 95118293082253)) (lf 133602945163411) (lf 14430150809) (lf 3457327)) (node (lf 118208171548823) (lf 1531963) (lf 108203214782563847118798886) (lf 3359091)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 7584210991) (lf 131951596797976)) (node (lf 1400875) (lf 100949364644900102929465414) (lf 2072763) (lf 113261375242286))) (node (node (node (lf 96216999387271) (lf 131956831289446) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 51133398278219) (lf 3309885)) (node (lf 828746454143238280) (lf 1548349) (lf 66527500755017) (lf 3375485)) (node (lf 319523) (lf 127007486173319) (lf 16175136976) (lf 126454307012636)) (node (lf 1417261) (lf 62127843385361) (lf 139104664395965) (lf 12214640694))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 7315365933) (lf 132505178595529) (lf 1056863)) (node (node (lf 96217938911371) (lf 133056611369066) (lf 96217938911371) (lf 96217938911371)) (lf 65424633159703) (lf 12765570287955624935450) (lf 3522881)) (node (lf 50029725442059) (lf 68723570860085) (lf 108807751456828358694338600) (lf 3539325)) (node (lf 1400995) (lf 1646665) (lf 13651122103080490647634) (lf 138548935098396))) (node (node (node (lf 13355835527) (lf 14362869824) (lf 13355835527) (lf 13355835527)) (lf 96218744414351) (lf 12470512450370236071954) (lf 3187075)) (node (lf 114358941221000) (lf 66524279136309) (lf 14832803997) (lf 3359067)) (node (lf 120407194820755) (lf 106115557073053) (lf 13355938164705535279146) (lf 105562780467216)) (node (lf 56628540203047) (lf 129206509478091) (lf 68727597867061) (lf 138549069316126))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 1466419) (lf 2007253) (lf 3178789)) (node (lf 954862087250813074) (lf 136902151184567) (lf 128658297348258) (lf 3178857)) (node (lf 1302559) (lf 96718788228421268288241712) (lf 130307900154029) (lf 95667712540696)) (node (lf 3288670247) (lf 13758980237) (lf 13872528070710259515496) (lf 15704809578))) (node (node (node (lf 1171471) (lf 16644751480) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 14430052505) (lf 3408183)) (node (lf 100615985488007) (lf 11584834534455803985946) (lf 127008828350631) (lf 3539315)) (node (lf 2080612377) (lf 1630279) (lf 7449927727) (lf 10469269532)) (node (lf 90067113590792198824411146) (lf 114912858300559) (lf 1925307) (lf 128654538260526)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 16174948557) (lf 974911)) (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (lf 93696104730988573316399126) (lf 120410684874907) (lf 3227973)) (node (lf 50031738740763) (lf 68723839311917) (lf 132506789404841) (lf 3441023)) (node (lf 1384611) (lf 1646791) (lf 16309313747) (lf 102265185058846))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745411214) (lf 133605361377491) (lf 3350935)) (node (lf 3422773267) (lf 66524279136297) (lf 9298154428528259072156) (lf 3490139)) (node (lf 120409073868939) (lf 4362592315) (lf 15772442795) (lf 119856431841296)) (node (lf 127005338443943) (lf 120410416439435) (lf 1117027414004367540) (lf 12215148598))) (node (node (node (lf 11476885643) (lf 126457662455886) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 14430134471) (lf 3211559)) (node (lf 30238650343447) (lf 106115288703129) (lf 860261) (lf 3457387)) (node (lf 2080563215) (lf 1581244) (lf 1135039063399415980) (lf 10201096216)) (node (lf 7046897705) (lf 15906611405) (lf 16712114409) (lf 16643981347))) (node (node (node (lf 25840603750411) (lf 131956025983066) (lf 25840603750411) (lf 25840603750411)) (lf 12685058227) (lf 2040009) (lf 3211577)) (node (lf 7895918115861830975622) (lf 12685107371) (lf 1044962122311188646) (lf 3408249)) (node (lf 4362330137) (lf 12027736542807803314182) (lf 111225898279995991999184976) (lf 102265050841116)) (node (lf 129204227498123) (lf 936862535504150670) (lf 68726792364093) (lf 138550143057966)))) (node (node (node (node (lf 1543626759) (lf 126456320278586) (lf 1543626759) (lf 1543626759)) (lf 61026184060967) (lf 14027399313) (lf 14093888997944969642046)) (node (node (lf 7600770206283894702214) (lf 138555109113976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 100617327796375) (lf 68725718605909) (lf 3342663)) (node (lf 87421711769739) (lf 106115557187757) (lf 1080992019110232232) (lf 83572547584016)) (node (lf 1482921) (lf 15638077641) (lf 1099011914909499570) (lf 14362591262))) (node (node (node (lf 900812294115631238) (lf 13825065027) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622121) (lf 1089988771796639890) (lf 3514795)) (node (lf 10403111059) (lf 66524816023577) (lf 1810641) (lf 3162467)) (node (lf 103914386186389) (lf 4228341815) (lf 62129722712141) (lf 131951059927056)) (node (lf 127005875364007) (lf 5436448843) (lf 8121147495) (lf 1335363))) (node (node (node (lf 95117487743115) (lf 136353267253326) (lf 95117487743115) (lf 95117487743115)) (lf 133602945179827) (lf 118211594469526) (lf 3359023)) (node (lf 100615582834835) (lf 136902151184537) (lf 57731273482279) (lf 3441009)) (node (lf 86441664369572064459407374) (lf 680003) (lf 7584211051) (lf 10201374744)) (node (lf 12416524425) (lf 52232104534087) (lf 2072819) (lf 102266258800686))) (node (node (node (lf 96216999387275) (lf 16241279077) (lf 96216999387275) (lf 96216999387275)) (lf 16443187381) (lf 1794139) (lf 3473723)) (node (lf 10268893321) (lf 12550824091) (lf 66528037642343) (lf 3539321)) (node (lf 4362313745) (lf 127008023060679) (lf 132506990739664) (lf 14362574876)) (node (lf 6862972516324592599178) (lf 1712209) (lf 14020102025498287898684) (lf 113261912113206)))) (node (node (node (node (lf 10134560903) (lf 136351925076026) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122169894) (lf 1728595) (lf 8658034801)) (node (lf 79724123619464) (lf 101167352037526) (lf 14832853197) (lf 3490127)) (node (lf 120407060603027) (lf 103916399599773) (lf 59930565173291) (lf 10939924496)) (node (lf 30239724216359) (lf 15638012041) (lf 66528306159669) (lf 128653464518686))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 7852499029) (lf 3440927)) (node (lf 14161240211) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 990878240020267148) (lf 4228309023) (lf 68727060930605) (lf 85772107743256)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 7986798647) (lf 14631067738))) (node (node (node (lf 112711552868493) (lf 15436791910) (lf 112711552868493) (lf 112711552868493)) (lf 8929043885775664726162) (lf 1761481) (lf 3506479)) (node (lf 118209782161559) (lf 33539064487963) (lf 108203214782563847118569510) (lf 3391859)) (node (lf 10671571094) (lf 1679561) (lf 7449960551) (lf 133051108442136)) (node (lf 32438747504683) (lf 100949364644900102929465358) (lf 1990891) (lf 14362722350))) (node (node (node (lf 113809185431687) (lf 133056342933606) (lf 113809185431687) (lf 113809185431687)) (lf 34638307680295) (lf 51133398278171) (lf 3350935)) (node (lf 1269787) (lf 35738222026805) (lf 66527500754985) (lf 3391869)) (node (lf 352291) (lf 127008023044231) (lf 132506990739664) (lf 128653330300956)) (node (lf 3288703019) (lf 14027448525) (lf 139104127525053) (lf 126456051843126))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226611f82450fb1 0x2264390823d0e4d 0x15642ad884e9133 0xd4c1ac84da9137) (w 0x227e1ca8364913b 0x15d2450c5b709b5 0x15743f248a39132 0x159c3f448a590fa)) (q (w 0x1af2452c8a50ab2 0x1bcc32d48a78e16 0x22ae38586809153 0x1bd2201c40307e1) (w 0x22b636185c90c6a 0x1bc2343c6390d0d 0x1bcc36b48af8de6 0x131427446d78de2))) (q (q (w 0x119e23383649163 0x1f52459c70b0cad 0x171a45ac3330662 0x185a45bc4f70b6e) (w 0x172a45cc63b0e12 0x1c2245dc6330de2 0x229c37648bd8e16 0x156427b88b709b6)) (q (w 0x1c2c33848bf8b6e 0x230e06e81629183 0x1bb2361c6350d85 0x231630b88bd917a) (w 0x231e2db88b70ab2 0x1372455c8ab0cad 0xa8c14e48ad915a 0x232e0ea851a9193)))) (q (q (q (w 0xfcc466c3c1113d 0x234638586d2919f 0x18e432247098e12 0x234e0f982308c8b) (w 0x1b4a46ac1a7043d 0x1c4c30b48d79166 0x1e2c0f9878e8e27 0x236e0ce82a091b3)) (q (w 0x1e4246ec3390fb1 0x1fc246fc7f3067e 0x217a470c32f0662 0x157c43e48e38b6e) (w 0x238c43348e58aae 0x219c2dc87f891c7 0x233e46783f491cf 0x23a62db85b90ffd))) (q (q (w 0x23a440385bf1101 0x228e27b88a291d3 0x1f5a475c1e50441 0x1cca476c333065e) (w 0x198a477c72d06f2 0x63412986470df2 0x198e075816484a7 0xfb2478c2ad0511)) (q (w 0xc141a348f38752 0x23de13b85b291eb 0x8f410f88ab11e9 0xc1c2f948f98672) (w 0x15e247dc6190b4e 0x15c247ec57d0796 0x14d427b85cd0dae 0x16dc2af861911ff))))) (q (q (q (q (w 0xb8c46086809203 0x24162a085769207 0x2332483c4090aed 0x6dc27549098882) (w 0x2436167819a9217 0x1fe2487c0dd02bd 0x24460af80db01ba 0x4a489c09302c1)) (q (w 0x24c3fb49158f7a 0x21c00949178faa 0x246e3ea87af1233 0x1e9a48ec63b0df9) (w 0x1a7248fc7910656 0x1ad434f469d8db6 0x19a2490c65f0d3f 0x1c0434149238c66))) (q (q (w 0xcdc3c749258dfe 0x47c0918012924f 0x1a9e38586a69253 0x19ca33cc6370cf1) (w 0x24b631e892b8e02 0x4a33cc6790d5d 0x1a9c37e47bf8f7e 0x24c63e98012925f)) (q (w 0x4a499c7b50025 0x18bc34949358f66 0xd9249bc64d06ba 0xde41f64939880a) (w 0x24e624f89389277 0x12e2387c70f0c2d 0x11b41b284a907fe 0x12941b2493d88e2)))) (q (q (q (w 0xb4c486493f8952 0x117622e8466921b 0x216a233c1b70455 0x24f442549418962) (w 0x18d432e49438962 0x251e3428223128b 0xd924a4c8b30df9 0x2536412894b87fe)) (q (w 0x253e42584b50f2d 0x49c4a8c12b0025 0x1996385866492a7 0x2556197833b0f21) (w 0x1c424abc7af0025 0x197630b865d0db6 0x36c07e49598446 0x18e4330495b858a))) (q (q (w 0x25760f5822c8cc3 0x219a4afc329069d 0x258641387f9055a 0x1bfa4b1c1b70541) (w 0x18dc32149658e02 0x190e04981648c6f 0x5824b3c49d06c9 0x20224b4c1290112)) (q (w 0x24324b5c7f7127a 0x1ebe3f887af062e 0x66a486c0930459 0x1f4c0cd47bd8f7a) (w 0x20844af819a8fa7 0x1ece16782d30f66 0x25b6231847311cd 0x25be3c685b90f49)))))) (q (q (q (q (q (w 0x25c63d0855b0f29 0x18be0c6862f0c99 0x1e32326c0490461 0x21c0b049738662) (w 0xcf409487d912eb 0x25de40587f31266 0x4944bcc0d502bd 0x25de405897712f7)) (q (w 0x25f6405897b1265 0xa824bfc0891265 0x1efa4c0c1850312 0x260e0968129024a) (w 0x1f624bfc97f1049 0xcc44ab4985867a 0x261e09481251266 0x262609481250025))) (q (q (w 0x262e41985b51061 0xb944c6c92b0ccd 0x1a624c8c28f131f 0x38c48c4993923a) (w 0x57a48cc15f02c2 0x1c2c34c4995824e 0x1aa638086a8932f 0x20ca4ccc6190f4d)) (q (w 0x219a4cdc61d0c32 0x1024448499d8c42 0x188c419499f90b2 0x103c25c49a18c3e) (w 0x218c285885e9347 0x6bc28784f0934b 0x19a64548668934f 0xffc1f883c30971)))) (q (q (q (w 0x143449f48a98126 0xfb402680949353 0xf0c1b2409587e6 0xffc4d5c4b907da) (w 0x1e2c19d87d6935b 0xd0419c878e935f 0x4dc06449af935e 0x57c2248279016a)) (q (w 0xb141a680db12b6 0x1f7425a878a826f 0x1e5c259885a92b7 0x1e842ab879e9363) (w 0x26d60db84f09367 0x1e524dbc1b70461 0x1e7a4dcc79d0aca 0x1e1a4ddc7950ac2))) (q (q (w 0x20924dec3050606 0x1e2a4dfc7d90ad2 0x1f624e0c7910666 0x27064e083350682) (w 0x270e3d284b310e5 0x215a4e2c4f709bd 0x4a4e3c7a5096a 0x260400947ab8f56)) (q (w 0x212c2b2885e9303 0x1ee63dc80129393 0x272e3d184bd0f3d 0x22c4e6c1f10459) (w 0x7b42a38530939f 0x6140df4547874e 0x15e41cb851893a3 0x156444249d38af6))))) (q (q (q (q (w 0x16ec43249d58abe 0x27661cd857c93af 0x18d436c49db872a 0x22142b187e893bb) (w 0x15742ab87e693bf 0xf2c2aa49df93be 0x278638586ca8aab 0x1b5c2e649e38dda)) (q (w 0xdf41f949e58ade 0xc2c0f282e693cf 0x6540cc82d893d3 0x27b633982e293d7) (w 0x1b2a370c6f30dc1 0x1c2c36e46cb91a2 0x27be096815e8e17 0x15f42bc83cb0aa5))) (q (q (w 0x14924f9c1d913e3 0x12c0b046cb8d96 0xbe1bd802e93eb 0x1bf24fbc0e302bd) (w 0x1c2c36949f993c2 0x1b7c380866693f7 0x1b7648e86dc93fb 0x173248ec2730659)) (q (w 0x18cc38149ff8dda 0x4a319c6f10bea 0x218a378c0e901c6 0x2792500c3f70af6) (w 0x1844303853509ee 0x2dc074895093cb 0x1bba4a8c16302c2 0x38c4ca4a0392ca)))) (q (q (q (w 0x8943348288932b 0x1854308825103ca 0x281e37c8624940b 0x28260c680050c8e) (w 0x1b7a505c59b0f49 0x1c2c3764a0d8e02 0xa2a508c589141f 0x284e30a858913fa)) (q (w 0x57a50ac0cb02bd 0x28660938a1781c2 0x27f41474a1b922a 0x1afa4fec6150b12) (w 0x32236fc6df0e02 0x282c3d340c98892 0x189c31280049417 0x189e1c683848c4b))) (q (q (w 0x58245dc8bb0e05 0x259436a4a1d8236 0x28862cd858a943f 0x189e1fa862707e1) (w 0x19cc511c7010cb1 0xaac1568760944b 0x65c196834a944f 0x7943f64a29832a)) (q (w 0x101c1b24a2b903e 0x8c05b8012945b 0x185412882e8945f 0x28ce0d382249463) (w 0x58a31cc6390cf5 0x62c264467b81d2 0x28d646086fc8993 0x173251bc08f02c5))))))) (q (q (q (q (q (q (w 0x234434c4a3989ee 0x1b6431a86848d33 0x23464c682888db3 0x1e4251dc2b10ea5) (w 0x9442c64a3d855a 0x27d602789f4947f 0x28ce30a86111465 0xb8a2d7c4470b5d)) (q (w 0x1b6c3674a41931a 0x8b2521c6770db7 0x9441724a458412 0x29260f28526948f) (w 0x290e2938a4305cd 0x199c525c7010d99 0x293e20383f2949b 0x882528c63905c5))) (q (q (w 0x288c36648d791ae 0x288e29985768d9b 0x1a82529c0ff02bd 0xd74212868b0df2) (w 0x29562cd88588d43 0x1eaa49cc49d1271 0x173252bc08f0126 0xe740534a5989ea)) (q (w 0x1fa411d873694b7 0x28e252ec213047a 0x17da52fc60d0c0e 0x15dc4174a618a6a) (w 0x2996158883294c7 0xdc4533c45906c9 0x4c2188a6988ae 0x12cc41483af074a)))) (q (q (q (w 0xebc4144a6b8f22 0x3943c889330966 0x254c0af4a6d81d6 0x1e4441480eb14df) (w 0x2094538c4b50962 0x4a539c8270f6a 0xfac22b8051017e 0x29b4535816302be)) (q (w 0x29ae41387b514e6 0xd941e188cd0971 0x115c220845f14db 0x29ac0148827005a) (w 0x29ce0b1879094d7 0xfbc53ac3951299 0x11040128a6b07aa 0xa4413802d08ae))) (q (q (w 0x209425a8a7294ef 0x940148a7714f3 0x29ee29a857294ef 0x29dc41387b514e1) (w 0x1b0637986c094e3 0x209c379c0eb02bd 0x27440e8829c94fb 0x25fc04980bd14ff)) (q (w 0x29f40b180eb104a 0x209453b845706f2 0x29f641380eb14e2 0x29f405f897f02c5) (w 0x209c0758a7114ee 0x2a0e1bc83f49503 0xa740e8893b037d 0x24c21680c1129a))))) (q (q (q (q (w 0x29f4540816512fe 0x209c3da80eb08be 0x29c44128a7714d6 0x29d422783ec837f) (w 0x2a06412842914fb 0xd92542c37106c9 0xdc42498a87893e 0x2a261f883ed0092)) (q (w 0x29a4545c49f0971 0x1164544801301ca 0x2a3622c8a749513 0x12cc4148a811512) (w 0x29c441281bf0f22 0x209c3da8a6b14ee 0x29ae1858770837f 0x8b2538c04f02c1))) (q (q (w 0x2a344134a77809e 0xb422b4a8187aa 0x11141b24a898052 0x127c54283ec951f) (w 0xfc2542c4590926 0x23f42a74a918126 0x1841e985db0bca 0x2a141b28929093e)) (q (w 0xdc4259882908b2 0xfb43c8808b010a 0x2a440ca81d507e2 0x6fc3da81c30382) (w 0x1864138a811276 0x184012802d07dd 0x944a840619502 0x153e22f882687a7)))) (q (q (q (w 0x124c47ec49f12ce 0x1e4441483d312a6 0x18441284b50962 0x1f62030c8270f6a) (w 0xac44998a05010e 0x1d344198067004a 0x1144231846102ca 0x1fcc413819d0c1a)) (q (w 0x18c44f643d3837e 0x1e42494c66703ba 0x124421884b507a6 0x17a440585e5105a) (w 0x209c030842f1062 0xf4c53e882487a7 0x70a1e9c061104e 0xfc449d8a91011e))) (q (q (w 0x12cc4128a750f22 0x1ed41e988290962 0x25fa1e9c1bf104e 0x5924bfc825011e) (w 0x115449981c314ee 0x25fc1fa802d06f2 0x12c425988250f22 0xf4c214842d1052)) (q (w 0x1840df88270f6a 0x14c378816280c3 0x18441387b5045a 0x11561d28a6687a7) (w 0xf4c3c884b31052 0x1ed41bc83710386 0xb403081bf104e 0xb44a9815c87a7)))))) (q (q (q (q (q (w 0x1e4441484530f6a 0xf4c41284b50962 0xe3c1c143d3904e 0x281601683eb13db) (w 0x28141bb845914d9 0xf4e030882707a6 0x12d422ac4551049 0x10c422b80e30f22)) (q (w 0x28161e98061104e 0xd941d384cb09d1 0x115c0ea8433085a 0x1e4404986f1037a) (w 0x20a425884b3104a 0x4c1e981bf140a 0x209c3da8061009a 0x20a2536c82708be))) (q (q (w 0x209c25984b508aa 0x49c48c445580c2 0x24c41284b11052 0x70c2a784550f22) (w 0x1ed4026801314da 0x6fe03081bf104e 0xfca0e1c12702c9 0x12c44128455951a)) (q (w 0x209c37881c31052 0x1ed400981bf07a6 0x12cc50288288387 0x1ed400981c30f22) (w 0x11520e1c82708be 0xf4e1e9882707aa 0xeac53341bf837e 0x153c41384b11052)))) (q (q (q (w 0x2092030c0610386 0xf4a030c061037e 0x298a0dfc061004a 0x70e2e68a5f09ea) (w 0x12c43c889511051 0x940df8825096a 0x1863da882700c2 0x6fe41484b314e5)) (q (w 0xd921e9c457104d 0x1fca22ac45908be 0x153e15182b1053e 0x209a48cc37b08ad) (w 0x6fc24783a514d2 0x5743c841bf94f2 0x25460df84b502bb 0xd94499839d005d))) (q (q (w 0xe941d784290862 0x20941d2806114d2 0x19a410f402f92a2 0x19a6204857a8863) (w 0x209a4a8c46f06c9 0x12cc0ae402f805e 0xbe0df802f1052 0x161c0aeca0f0b95)) (q (w 0xd7c1b189ac837f 0x115401783eb140b 0x65416d43eb904e 0x115c247815e94c7) (w 0x12c441484b50f22 0x29b61f58825104e 0x1ed4536802714dd 0x20a425a8791005e))))) (q (q (q (q (w 0xbe1f588250962 0x12d43c8849102bd 0x115c21484b914ea 0xffc22a43eb904e) (w 0xfb2537c3ef14db 0x29bc4bf842d14ea 0x12c4412802f104e 0xfac41484b30f22)) (q (w 0xd921f5c82708ae 0xf2422b83950886 0xbc41283ed07d6 0x29be24f8454885b) (w 0xfac21684b11052 0x135c29243eb904e 0x19643678571043e 0x18ec31886350da6))) (q (q (w 0xb9c33886730cee 0x1844303830b0a6a 0x2a1a216c1e50c2a 0x23f44144631893a) (w 0x181c0e146358972 0x14c441641c38c1a 0x13840ee81e50976 0x18ec32b86bd044a)) (q (w 0x202c2a781c30dda 0x26241e7874d1066 0x57c22a846308c2 0x1ed430a86110c1a) (w 0x1f641bd836700c2 0xbc49d882b1522 0x12c41f5882500ce 0x209c25987910972)))) (q (q (q (w 0x2f40af41c38c6a 0x69c3f9854f8542 0x1f64030897f0386 0x20ac25987911522) (w 0x209c25888251276 0x10b20e1c02f0c6a 0x70c0b1463b9132 0x70e31a84b30f22)) (q (w 0x58a31ac63b0fb1 0x20943c8863b87d2 0x195e41484b10966 0x20940e1863b07d5) (w 0x1af601381628ce3 0x20a41f587b512a6 0x124a367c6710962 0x20a441386cf089e))) (q (q (w 0xfac01786710962 0xffc2148a68805f 0x12d4414882514ea 0xbc3c888270966) (w 0x127432b402f8386 0xe3401783c906ca 0x582017c3eb0386 0x263414541c38256)) (q (w 0x25341d283ee87d7 0xac22f845908aa 0x1ed451780b71266 0xe9422a4657904a) (w 0x12d441286570926 0xbc3da86f10f22 0x1c0434d465794de 0xeac22a46718ce6)))))))) (q (q (q (q (q (q (q (w 0x19ce32b8a6f0926 0xde441786351055 0xfc41fa840b0812 0x8c441a882d104a) (w 0x1dc42ed85e5096a 0x13c02487911016 0x144095812f0246 0x18432b867301fe)) (q (w 0x184228802e80c3 0x11541d483ee80c3 0x1ed4378882508a6 0x1e4407184b112fe) (w 0xbc03088290966 0xfd40288160805f 0x18d65388230825f 0x20a42588a8d005d))) (q (q (w 0x1b6c293402f80c2 0xbe017882680c3 0x17da32bc4051295 0x79429a82211292) (w 0x19ce30a86110c0e 0x1554367c20f069d 0x1bc604983f48aab 0xa823dac40907d9)) (q (w 0x57c05e88fd94fe 0x1d14009494981c2 0x1de40b9872e8e8b 0xfaa4a6c7551297) (w 0x18543068a3104a2 0x254e139834e87d7 0x1bf42fb498986a2 0x28be03a80a2931b)))) (q (q (q (w 0xd740028a070d15 0x1cac0b987748d17 0x9241278a08940f 0x17f413d85b294e3) (w 0x215c25888728bfb 0x63e0c7801294e7 0x29d63df84b10f71 0x58253cc41506c9)) (q (w 0x12c43fb4a7d80ea 0x12c43aa4a7f8ff6 0x12c44a54a818ea2 0x96c150494b940e) (w 0xd7c1b18474940f 0x2a1e4a0884a950b 0x584546c0b702c5 0x2a5620b83649527))) (q (q (w 0x12e249bc9370319 0x2a662508a97872a 0x2a6e42d81090eed 0x181c29a849b0bed) (w 0xd601a8364953b 0x58a54fc38f0701 0xeb41f64aa18112 0x2a9627384c89547)) (q (w 0x172a553c4110971 0x166c45ec617117a 0x1aa43864aa98b6a 0x1c8a555c6170906) (w 0x154a556c1790836 0x14d42914aaf879e 0xe4c01c4ab18aae 0x15f2010c1d70042))))) (q (q (q (q (w 0x11b41b243938a16 0x11ac4a84ab388e2 0x29e62078a7892a3 0x40e1d18103090d) (w 0x276c2bc854d06c9 0xd941e58530956b 0x1cfa55bc395119a 0xe255cc71702d2)) (q (w 0x2aee05380a3003a 0x25255ec37908ad 0x1b9204ac3f3004a 0x2afe35785870d6a) (w 0x582560c08307e5 0x1d40ad4ac38232 0x2b16386861682b7 0x1bfe37f87010e19))) (q (q (w 0x1c362f887018c2e 0x512349c69306b9 0x1bf42f94ac78422 0x2b2e19f87d49593) (w 0x17da566c0eb02c5 0x1bfc2fb4925924a 0x18e438a46ff8c2e 0x2b4630b82e9159f)) (q (w 0x19b2569ca350bed 0xa2c38a866d8d12 0xc2c3b546898c2e 0x2b5e1fb856e95ab) (w 0xfb237fc30b0dfd 0xb9256cc3f1004e 0xa8c1a84adb8616 0x2b7e0ec835095bb)))) (q (q (q (w 0x12e2570c40915b1 0x19b41474ae387ee 0xfb456c838495cb 0x231646288b695cf) (w 0xa6c14e802913a1 0xcfc12d87d495d3 0xf3c25c4aeb935e 0x1c26384861695db)) (q (w 0x13aa577c4f71141 0x1a3c1ae4af18366 0x15bc50f85f08d1f 0x2bd61be84f295e7) (w 0x232e27488cb09e5 0x115a57bc1730e41 0x43c17446bd8d7a 0x2bee2eb87ee95f3))) (q (q (w 0x75428b4afd8c36 0x1a46348835c8a2f 0x1aba57fc2b70e8d 0x2b3c30b46af8d6a) (w 0x1fa445288c48d6b 0x1e2a462c7e50b6e 0xcdc3eb4acf95d6 0x23b412d88b495d7)) (q (w 0x2c0e35a82e49603 0xd2a565cacb0f15 0x111425c4b0585fa 0x2c262858576960f) (w 0x57c585c04902c5 0x131e0c584c6961b 0x6f2130c18904c1 0x62c26541bd830a)))))) (q (q (q (q (q (w 0x97e0c4825e8997 0x7ea0fbc18703ed 0x61c0fc41fb830e 0x7060c281c083f3) (w 0x17f252bc08914ad 0x187c45b444b8896 0xdbe1a9836e8bfb 0x1422283c4cf0a0d)) (q (w 0x134c2d44509899e 0x10961ab84248b53 0x79a213c357084d 0x5f40d441e782fe) (w 0xdb61a9836c8353 0x12fa260c1830981 0x60c26144bf8306 0x1ebe16287ae8987))) (q (q (w 0x22fa45bc32f11e9 0xcc447848bf8c3e 0x94e0c0825291e3 0x284a47ac5bd13f9) (w 0x156445149fd8b7a 0x23e631188f89147 0x26424bbc97711bd 0x18344f24991866e)) (q (w 0x26b61af89ac93cb 0x12315c62b0009 0x18a4002462d8c5a 0x18a6323818c800b) (w 0x632323c6490319 0x1a341ae418d8c96 0x192638a861686bb 0x1ada30bc7110c2d)))) (q (q (q (w 0x1be4328464b8df2 0x1637d80048ca3 0xd72323c6fb0c8d 0x1bac347435d8df6) (w 0x1a3e35986a28d1b 0x1a42315c6b30c55 0x19fc31646918d66 0x6160c280128c5b)) (q (w 0x4a0c9c1930025 0x5ec009418b8316 0x61e0c3801282f7 0x4a0c4c1890025) (w 0x1edc00941918322 0x1a8e3e080128cff 0x4a359c7890025 0x1f3400946b78f86))) (q (q (w 0x1be63e480128dd7 0x4a37dc7690025 0x1f1c00947118fa2 0x4e38f80128e2b) (w 0x66a005c00b0335 0x440cd400f801e 0x66e1ac84c08023 0x130a25fc359097d)) (q (w 0x13340cd44c186b2 0x12fe26684be8337 0x22da260c4cd0981 0x16e447844c38c3a) (w 0x1da619c89e88e3f 0x23e23c4c61f1145 0x940b147b78aba 0xfdc20887888f83))))) (q (q (q (q (w 0x1f0e1b383ec8f13 0x13dc2b7853515f5 0x1f1e2ef87e70abe 0x15f23e4c6a90d35) (w 0x1f362a981950a32 0xb1c3ea47d18af6 0x2c04451c3370fb2 0x23c60848ada916f)) (q (w 0xcdc47cc0eb0fa9 0x1f7a509cacf13d3 0x2c3e1b28adb88b2 0xe0a588c2c506a1) (w 0x58c22b8a57004e 0x97458884751426 0x1f5c3ec83370faa 0x165c2f18acf1602))) (q (q (w 0x2c3c1b185df098e 0x178c0af89ae8707 0xa8205dc0bb017e 0x1243ea87ab004a) (w 0x26bc0b1833702be 0x11442f185930fae 0xd8c1c180bb086a 0x2c0c44383961e)) (q (w 0x22dc1a84a13801e 0x178c58087d70fb2 0x2ec21a48b78b2e 0x131c1c18461116e) (w 0x2ee58783630bbe 0xfdc20787c70fd1 0x1dac25584b90707 0x2b144ee892b11e2)))) (q (q (q (w 0x177c3f3855f0c2e 0x2f452b44358b6e 0x26ac229816302be 0x12cc3ee878b07fe) (w 0x91c1b184350962 0x178c3f787d70fbe 0x2c3c26385970bae 0x1f9405d85df0fc2)) (q (w 0x1214084876a886b 0xe0c25c84950956 0x185c38989dd0d5e 0x16dc2ef87e70abe) (w 0xfca1c1c41f0fda 0x1e2c1ff8a57089e 0x1f7c25987dd0866 0x178c3eb83830962))) (q (q (w 0x2c3c3f287ed086a 0x1f7a05dc0bb0fc2 0x2ee05d838388c2 0x2bea21ac3cf0af5) (w 0xe0c3f647c78c32 0x2ee05d87c7116f 0xffc46284b10fb9 0xd343ec47c7881e)) (q (w 0x280c2fe4acf91da 0x1fa4462830b153a 0x1f94255857d0ed6 0x2a763f387c70fde) (w 0x2bee27e84ff126d 0x2b3c3e38a9d0971 0x1f5c0cb827b0a32 0x175c2f185b311ee))))))) (q (q (q (q (q (q (w 0x1f8458783630fda 0xe0c05d85990bbe 0x12ac56a85f484f7 0x22e434045b3892a) (w 0x2a7638485728f8f 0x1fbc3f484a91345 0x2c3c3f686190c3e 0x1f642e88350959f)) (q (w 0x2b3c2d587ef0c3a 0x2ee2f080bb04f6 0x9ee2078afd0fd1 0x5022d5c3a515cd) (w 0x15ea567c3190232 0x3fc0b04ad58a92 0x2c4e02683b29603 0x185a58ac3f307da))) (q (q (w 0x1fa44ef8ab10db6 0x102425c4b178fce 0xc3e187862e9633 0x4242fb892f090d) (w 0xd4258dc30b0936 0x13d40b184f1052a 0xf7c2b7836700ce 0x292c34f86d507ba)) (q (w 0xd9c46546d58da2 0x1a7c25d83dd163b 0x1f9c2b08713162e 0x23e647c878a962f) (w 0x12408a81bb0309 0x2c7e0b1815f0542 0x45c0b08045027d 0x39c070818a9643)))) (q (q (q (w 0xd3a58fc591163e 0x126c0814b23864e 0xd9c25d88ca964b 0x27841ee8523164f) (w 0x22642b986d3132e 0x31a594c3f70822 0x4fc0a180b304f2 0x12ac553427982be)) (q (w 0xe8c49d87dc9657 0x2c3d54b2d8742 0xda597c00f0022 0xb14041829f03a6) (w 0xfc456c80db026e 0xe8c59687dd150a 0xf0c05d85df0fce 0x36c54241d38792))) (q (q (w 0x29642be4b3181d6 0xa743f488af0546 0x121c12e85350d56 0x74c3b581331636) (w 0x11dc24a84ab0792 0x175c3f785df0fce 0x23b43ec860f0fda 0x57c07f81630092)) (q (w 0x1f5c19b87d51662 0x74e2f189af161e 0x9c0998b1f1195 0x103c1ff80990012) (w 0x1240e984b9154e 0x1f54598816302be 0x2c3c05d89af066e 0x74e2f187d708ee))))) (q (q (q (q (w 0x1f9c05d8b2d0fbd 0x11de58783c90bbe 0x2c6c29a857b0fd1 0xf3c2ef87e708ee) (w 0x1f5c255876b0792 0x2c3c2eb87ef0bc6 0x26401388ca88ef 0x9e455881170976)) (q (w 0x14d436a80eb02c6 0x1b540b6878a8dab 0x16e43ea84630e8e 0x2c6c58b87df0ed6) (w 0x1f7429a83a31652 0xffc39087e913be 0xfdc20883cd081e 0x1f9c58783630176))) (q (q (w 0x1f5c2eb87ef0bbe 0x11dc0e987ed0bc6 0xa720e9c4770972 0x74a23bc25d01c2) (w 0x14d454e41d38706 0x74c2f087e08dab 0x2966219845683a7 0xde41f98a5701c6)) (q (w 0x12cc3ee878b07fe 0x2a763f087df0962 0x2a7258bc37f08ad 0x2ec58781d30bc2) (w 0x18641c987ec83a7 0x24fc57e87ef0fd2 0x74c587827b0176 0x2c3c13d84b88177)))) (q (q (q (w 0xd3a05dc0bb03a6 0x25942fa41d385fa 0x1afe4b286be84f7 0xf72497c92f0909) (w 0x14d41d185f11326 0xa8c1a649938ab6 0x1b1635786c4953b 0x2bf616882d5165d)) (q (w 0x23b42e48add0fb1 0x1bf438188b9115e 0x179c3eb830b0bea 0x13dc57985350fce) (w 0x166c2da87e5114a 0x2c744c94af38fd2 0x1fb42cd87e70996 0x17d24c9c7e90fd6))) (q (q (w 0x24be1858109125e 0x1f5a4f4c9e9135d 0xc2c29a87e70bce 0x1f5a58ec5f50be2) (w 0x55c47c49e993d2 0x22e447883d904a2 0x18e4353848713d2 0x17d438386fd0c8a)) (q (w 0x16d43eb830b0212 0x228a1ecc0cb0b36 0x1212451c7d711da 0x23e62fa88f10b0a) (w 0x2c7e07380e10f55 0x1c82594c0250309 0x156c3ee840b02f2 0x2cb63ec82b71552)))))) (q (q (q (q (q (w 0xc44319c6330b95 0x2cce2da859b0936 0x58a364c6910d91 0x278c5584b3580f6) (w 0x278e2cd84bd0bfa 0xf6259bc0e702c5 0x17642f387ef0936 0x2ce624d892e87b3)) (q (w 0x24da59dc0cb02c5 0x173229ec53f0a7a 0x285259ec6ed15ba 0xc5c1a74a1581fe) (w 0x2d06384856e967f 0x23e624d810911f1 0x120a5a1c6e10d55 0xb141a64abf957e))) (q (q (w 0x27044d787d50632 0x4fa5a2c147067e 0x172a5a3c15f01ea 0x4cc45780bd1192) (w 0xcdc02487030faa 0x26bc0af81630b66 0x1f842f383d90fae 0x12ac3b5859b0b6a)) (q (w 0x13d42be87e89193 0x22bc37e85c7163a 0x2d2624a86ab0d4e 0x38c3d58a2f15ed) (w 0x1e2c07f815f01d2 0xe8c5a48103090e 0x118c3a388c90fce 0xf241e8876b0fbe)))) (q (q (q (w 0x1f7458784950956 0x1fac2cd85b50fc2 0x115a464c7ed0176 0x19c20f83e106ce) (w 0x1f5c4d78163125e 0x1bf42f383d9132e 0x1f7c5798b1d1326 0x166c30987dd0936)) (q (w 0xf663f487ed0fd6 0xcdc3ec8b110fa9 0x2d1a497c7d711da 0x2d143c5892f0232) (w 0x2d413a80c69327 0x514579c143069a 0x2bde4e089af0632 0x1eaa58ec02708ad))) (q (q (w 0x45c21c89e90d7a 0x2bdc13c81150232 0xf643b58993150a 0x12e41fb83cd081e) (w 0x2c3c1b180bb1192 0x10e422b43d98fc2 0x12404c8009004e 0x2a14598815f02c6)) (q (w 0x104419b892f0faa 0x177425c87d7135e 0x2ec1ec87ef0952 0x1f621eccb0f06c6) (w 0xa8c15b85f5160a 0x16d45628aa912ca 0x280c2d948c98b36 0x179c27a87d70b8e))))) (q (q (q (q (w 0x15843f487e70aee 0xf3c1e488c90ab6 0x16ce2cd85b5092a 0x17cc24b853f126d) (w 0x140c1a682fd0bea 0x259415182b9056a 0x2b1445c8aa9167a 0x103c3f4855b165a)) (q (w 0x118c3a385b30972 0x1f6c3f1859b0fbe 0x1f7458783b50f52 0x2ec3f587ed0b6a) (w 0x13dc59e8788856b 0xf741b388cb0fca 0x1c4c45c869f0da6 0x103c2b083a30fd2))) (q (q (w 0x12e43f384cb07ee 0x1fac3f685b50bb2 0x1fbc58784a90176 0x1f843ee83d9056a) (w 0x15841d18aaa856b 0x13d40ce84ea8573 0x16ce2da871287b3 0x1e261b3841f08ad)) (q (w 0xd3a3d4c5350be1 0x143427447e38656 0x13d4511437786ee 0x24be25f85889193) (w 0x264e2bd83970af1 0x2c5a4f4c5e50fcd 0xee42914a2381da 0x166c3d443b9877e)))) (q (q (q (w 0x13cc1c884ea877f 0xe541cd89048f53 0x2aae05e829c920b 0x2aa257bca790971) (w 0x116457b4aff95fe 0x15842318afe962f 0x1f643ef85e50fce 0x2bfe3f687ef0fd6)) (q (w 0xad2596cb170fbd 0x1f7c1ea8b3188be 0x117c05d4aff95fe 0x2bfe3ef8aff168b) (w 0x2cc25a4c50d0af9 0xf545878b2d093e 0x2cb63ef845f0fbe 0xbf42f9853513d1))) (q (q (w 0x166c55482a3069a 0x16d456289650fd2 0x1fac3f6855b15fe 0xad459687e90fde) (w 0x12fc2c349e987aa 0x1f7c22f89e895ff 0xad24f4c7df168a 0x1f7a15aca970bb6)) (q (w 0xad449f8b2d88be 0x2ea15ac9e907aa 0x96c14d40bb965a 0x2cc608d815e93d3) (w 0x13ac274802d0379 0xa7c1368260968b 0x39c0dd8b4b8542 0x119422d8364969b))))))))) (q (q (q (q (q (q (q (q (w 0x2d3e16b835088cb 0x227e22283c9113d 0xd325a8c5430aed 0x19440f34b5385ae) (w 0x1b842c346518c52 0x9641504b558e1e 0x2d4653c8b5096af 0x15ea15ac3830569)) (q (w 0xb1c1a8438387ee 0x2d261ca8b4896b3 0x23e25adc3170695 0x20c0b048f98616) (w 0x2d7e2a1836496bb 0x13a25b0c5990ba9 0xe3c5734b6386f2 0x17409e4b6587da))) (q (q (w 0x2d9e2cd85f480bb 0x13721aec35d0d29 0x2a3a0d1c4ff0346 0xec41f844ff8786) (w 0x100e1d38402951f 0x142c49d83c50aed 0xe9c1f64b698802 0x28b62008a2c96d7)) (q (w 0x2b9e1af83a715cd 0xde449d8b1307e5 0x2db61b88b149627 0xf143e64b6f86be) (w 0x143c2bc47cd8af6 0x2dce2858b6296e3 0x10e257ac1bb15e9 0x2dc55e4b758882)))) (q (q (q (w 0xe6c4654b77817e 0x166c4624b7989d2 0x2dee22a87de918b 0x1f7456d86570971) (w 0x12ac5bd4b7d856a 0x15ec4624b7d96fa 0x195c23083790fda 0x1f7c15a87dd15b6)) (q (w 0x12e425789ad079e 0xad43ee8adb0cae 0xb9a462cb7d0fde 0x2a2c22a46798cf2) (w 0x1f7456d8657135b 0x231646287df056a 0x2ee46280bb0fd5 0x2ec462c93f0971))) (q (q (w 0xad43ee8adb0cae 0xad61c78b148177 0x2ea5bec2470535 0x241458a40bb965a) (w 0x12e2482c35f071e 0x186445b4b2d8942 0x29e25bfc7ef0176 0x11bc49f4b8188d6)) (q (w 0x187c45b4b838972 0x231205dc0bb0fd2 0x15245bd48b78736 0x2ec5bf88b70aee) (w 0x22de56d8a788a93 0x152256dc69f0da1 0xb9a05dc0bb116e 0xf3c2bb45498c72))))) (q (q (q (q (w 0x25425bdc365116f 0xffc4a84a8b9516 0x2e162508b1896ff 0x146a5c3c6cf0af1) (w 0x16c256fc39b15be 0x36c0b14b89888e 0x18242cd86329717 0x169429e4b8d8c1e)) (q (w 0x4242424b8f8b4e 0x2e4e08a89569723 0xadc4034b958092 0x2e66011815e972f) (w 0x17da3e3c7c70985 0x141429e4b9b8616 0x155c53d4b9d8a06 0x2e4e08b8b9294f7))) (q (q (w 0xd925cfc08b07e1 0x22e25d0c4ab094e 0x3c4ab4ba38b76 0x166c2c34ba58022) (w 0x2ea622f87f8974f 0x26aa5d5c4331579 0x15843fb8ba9160e 0x2c5d24bad9002)) (q (w 0x2ebe5838364974b 0x2ec65d68ba90a86 0x15ea5d9c3a71275 0x116c3fc4bb19762) (w 0xe9c29683651196 0x156c3ff87f707da 0x2ea45d888030ab2 0x1f4117445b975a)))) (q (q (q (w 0x156c2078802975b 0x11543fc4bb188b6 0x254e4a982d8976b 0x11743fc4bb786a2) (w 0x2edc55687f288bb 0x11ac3a4855b1006 0x1ffc22d89a708ba 0x1f542ad88030aca)) (q (w 0x2ea45d883650ad2 0x195c22c87f888bb 0x116e22e87f708b6 0x117609380d502c9) (w 0x1fe24d3c08b07e9 0x1ffc22d8aad86f2 0x157c55687fe9753 0x150c2bd4aad9002))) (q (q (w 0x200c5da84091763 0x116c5568ba90ab2 0x11ac5a8895088b7 0x156c5d88802955b) (w 0x200c20785611002 0x2ed422d87f70ab6 0x2ea604983f288b7 0x255a1e0c3c10765)) (q (w 0x12e25dbc129024a 0xb4c1a84bb98816 0xc8c167834c9777 0x2efe191834c977b) (w 0x2f0619383231749 0x2f0e0a180b50289 0x29c0ed839f1575 0xe7e0ea81c083b7)))))) (q (q (q (q (q (w 0x18a5e2c1af0455 0x2f1e09f8141041a 0x29825e4c1090ed1 0x2f2e1858769146a) (w 0xfd444f80490925 0x16221d7c3af07da 0x101c1f64bcd84a2 0x2e40118188979f)) (q (w 0x2f4e0ca89d297a3 0x235a36fc6df0b11 0x28c246bca7b03ca 0x2e40c44a3183ba) (w 0xf061e083f297ab 0x1bc4484c90907e5 0x17ca5ebc37b1232 0x27b422b4bd98a76))) (q (q (w 0x906120818c97b7 0x8c25eec1b7053d 0x2f5a5efc187030a 0x8b25ebc09301d2) (w 0x2240974be180a6 0x13cc0ea81bc825f 0x289417341bd89d2 0x2f96220891897c7)) (q (w 0xb9259bc08f166d 0x289417148d191a2 0xaf41304a258442 0x149a5f3c2a1053e) (w 0x38c3a246cd8d9a 0xde42794be98ea6 0x2fb61b384e097d7 0xa720dec3790379)))) (q (q (q (w 0x27440cb81d104c2 0xc2c5694bef9696 0x2b4e3038bc90936 0x1c925f8c4bd0b0d) (w 0xd741b64bf3847e 0x944144435d86a6 0x2a0c4848abc97eb 0x113c467490986f2)) (q (w 0x22ac10f4bf78882 0xd642668a0897f3 0x2fee1bc84f09413 0xa225fec39b0aed) (w 0x12fa5ffc6810cca 0x9c4f64c01834e 0x945a54c0388ae 0x9c2794bef97de))) (q (q (w 0x18545124c05804a 0x15ec40d4a258c22 0xd7c1ca8b6c980f 0x302e506858c9813) (w 0x303607380e11229 0x3c2607c3f70ae5 0x592608c007001a 0x6745be4c13981a)) (q (w 0x198431c821f05c6 0xa6c0738bd4982b 0x280c2f94c17853e 0xdd61ba8a4e9407) (w 0x101c2be839107e5 0x293e0ce821e880f 0xcdc124830705c5 0x306e29683b29833))))) (q (q (q (q (w 0x279a05ac0b502bd 0x30344d849e7811e 0x21c42cd8874983b 0x2d7e4ed8b5e983f) (w 0x2dfc25c4c218af6 0x2fc63068bf09847 0xe121c8c3910709 0x12f42c44385871e)) (q (w 0x1b4039871a984b 0x1e54034872a984f 0x256c05d4c27984e 0x30ae230894e9853) (w 0x1fca616c3f90ae9 0x1e324c2c8b5130a 0x12e2617c341067a 0x4640af4c318c62))) (q (q (w 0x1e5408087749867 0x186c2b74c35901e 0x29465288648986f 0x19560f3862b0ca9) (w 0x30e6007800b0dd5 0x30ee115820903f5 0xcfc19d87af069d 0x2c0c3822a987b)) (q (w 0x3c0058185001e 0x310616982cf187f 0x310e007800b1269 0x2cba622c1850455) (w 0x2e94008833d1882 0x310616782d3058a 0x24d2623c5e90f7d 0x21c48d8c49866e)))) (q (q (q (w 0x84c0af816101b2 0x313604681629897 0x31244ab4c4f81b2 0x204c19b87fa9893) (w 0x313c0958c4898a3 0x249c3c64c4b9896 0x314e0938978924f 0xb1461e89271896)) (q (w 0x2bae19e8aea9897 0x2bac3d783390fa9 0x15ec4014c55858a 0xf7a62bc3f707f2) (w 0x185430984870f92 0x2a9422b87f88f93 0xe8c40085df0a62 0x83c62b87c90742))) (q (q (w 0x424104822d00ce 0x57c05f822b0936 0x246c48b872301aa 0xc9c3d7876d1012) (w 0x8b404082130652 0x31541628209189e 0x301a3d7c34f062e 0x204248bc3f707f2)) (q (w 0x177c2988aa508ae 0x1f241d083a31032 0x3fc05f822b122e 0x203c392815f0936) (w 0xcdc06a87b30ede 0x21c04087af1892 0x313c11680670126 0x30f4625892718a2))))))) (q (q (q (q (q (q (w 0xc9c104820f18aa 0x1ebe1a782c5062e 0x2cbc3d9c011187d 0x1ebe3d78c408f93) (w 0x8b411580491651 0xcfc19d87f0922f 0x2ca60088c42954b 0x97a565cc2f1595)) (q (w 0x249a12fc2fb0bc6 0xcd44b94927954a 0x110c21c48df91be 0x3c35944438916) (w 0x1e5a245c0110016 0x8b417d80bf1806 0x22b24b9c48b03d2 0x178c3d189cb1416))) (q (q (w 0x184c30786090bce 0x1e9427b88ad8f4a 0x8ac0db879d033a 0x1d92603c48b03d2) (w 0x4743d187991666 0xbec2f185e9122e 0x301c3d089d3041e 0x6dc14885dd0f4e)) (q (w 0x1e9415186090456 0x301e3c7848b03d2 0x282c508ca110b91 0x91c12d87a31396) (w 0x30be3d2860f0c12 0x183c3048a030b91 0x255460387909407 0xb2416682bf1382)))) (q (q (q (w 0x24ca603c7af11be 0x7c40058c3d8022 0x3c61e4c3f83d2 0x17744054c3d8016) (w 0x301c19a89551883 0xa441154c4b8f5e 0x202c61f891705f6 0x301c19a89c112aa)) (q (w 0x1ebc46f82bf0592 0x13841b383d298ab 0xcd4309860f114e 0x20bc29989d287a7) (w 0xf4c37e83bf0be2 0x166c24d882b097a 0x20a43b8819d036e 0x474150882d1062))) (q (q (w 0x179c2f185e9017e 0x315406b825905f6 0x30fc16688330c12 0xb244e089551016) (w 0x312c41a88df057e 0xf4e60383350f5e 0x280e29a84f71405 0x166c41589d3105e)) (q (w 0x8ac4168831036e 0x83c41985e70bc6 0x312c41a83d305fa 0xcd44058c3f187a) (w 0xafc16682c9180e 0xa8c4aa89c111be 0x23449943d38f5e 0x30fe177822a980f))))) (q (q (q (q (w 0x7c4046897b030d 0x26141e9822b045e 0x1ebc3f983371016 0x35409281649897) (w 0x315e06d815e98ab 0xa8262ccc4b07a6 0xf4c06d8c59017a 0x21c6034c599896)) (q (w 0x316e06d82a0980f 0x126c2c48b43090d 0x1dc42cd84bd0746 0x4b408c88311052) (w 0x1f6419c880b140e 0x1854307897f180e 0x2e2c1e94b4381fe 0xb344198c571686))) (q (q (w 0x91c3d783d301b6 0xf4c6258c5918b6 0x301a5a1c7af1056 0x312e0af8163017e) (w 0x178c40583390fb2 0xf4c06d82910b2e 0x1ebc2cd88310b32 0x316e2f1880a98b3)) (q (w 0x20c462c87f3066e 0x147426387af0b36 0x313c0e04c599686 0x1ebc1e98c5d930a) (w 0x20ba62fcb4303a2 0x1b8c36d8b171562 0x183c55f8587092a 0x2a244f64abf8c2a)))) (q (q (q (w 0x209c55f841f08ae 0xe8c1ea882b097a 0x2afe22388f693db 0x1f646258c618b2e) (w 0x20c42f1880b0672 0xf4c06d85c113da 0x31645a18c5f0522 0x17b43d7851d098e)) (q (w 0x316604989d093db 0x3162631c163146e 0x318c4124c59804a 0x7441e980db13da) (w 0x27b63d78b4318be 0x24cc19c81b50fb1 0x594096812b1016 0x301a22ec0db08ba))) (q (q (w 0x117401289d118a6 0xf4c62f89ed1052 0x11765a181d10f5e 0x117441982cd18b9) (w 0x1ebc1e98b4303a2 0x494094893288bb 0x6e419b897693db 0x202a5a1c9850fe6)) (q (w 0x6ec3ec89ed0672 0x27b44054c5d836e 0x26143f981b9066e 0x2d0c22e4c5d98ba) (w 0x1ebc62e8c570f5e 0x202a5a1c45d07a6 0x1ea41c048dd91ba 0x9c4f6815e98bf)))))) (q (q (q (q (q (w 0x147450384cb09e6 0x1ebc1e9845d1686 0x2614046897688bb 0x1ebc1e9880b08ba) (w 0x1f642a78c0688bb 0x117419b83390fe6 0x11763d783d31686 0x36c06a8c071309)) (q (w 0x11761e987af08ba 0x8c419b81f11015 0x3544c287f31266 0x11740b180db01b2) (w 0x11761e987af1686 0x11744bbc5e71059 0x1ebc3ec83391016 0x31960af83d29687))) (q (q (w 0xf4a633c4c509d5 0x300c4134c6982c6 0x31744154c6b89aa 0xcdc3f982a118d6) (w 0x301c05e80bf12fa 0x31a4049808d010e 0x1ebc1e98b4318ca 0xcdc2f3880a92fb)) (q (w 0x20b44be80db0fe6 0x11761e987af08ba 0x13ca4bec1d10455 0x301c1174b4386ce) (w 0x312c5ed882698d7 0x6dc0da8c690126 0xce43ec83d301b6 0x153c6354c4b8f5e)))) (q (q (q (w 0x202c19c87d91896 0x20d41e980db0bba 0x3102625c7af08ba 0x20d462587f3066e) (w 0x2f4a22ec7af08ba 0x246c0b0454b8a96 0x319406d80d901aa 0x1174198833307a6)) (q (w 0x1fc46278bb68f5f 0xcc419783d3116a 0x2e2c45ac7af08ba 0x300c4084c4187a6) (w 0x24c45a80db036e 0xa8422e832f07a6 0x36c09280bd017e 0xf4c3d78c41116a))) (q (q (w 0x310404680870322 0x288c6014c4187a6 0x1ec0bb87209897 0x1dac09281290f56) (w 0x1ebc1e988ed0232 0x58c620845d0666 0x1c861e988b501b6 0x2e2c620c08d1301)) (q (w 0x44621812901b6 0x1c8459782bf0592 0x1ebc22e8333065e 0xf4c45a82c9057e) (w 0x61c3e082a0857f 0x10bc09942c985e6 0x300c0db809885e7 0x1c8655e8c5888bb))))) (q (q (q (q (w 0x1154208805f014d 0xafc01082bd0022 0x2b340e8872108ba 0x2fc22b80bd0542) (w 0x317202fc0eb1302 0x300c0db805f11da 0xa840e88acd0e42 0x3ac4c080bd017e)) (q (w 0x1c8647688dc80bf 0x17e0758b0b00bd 0x15f23d7c39b0a31 0x17c0af48dd94f2) (w 0x9b4150405f81d6 0xafc39082db036a 0x1c84046822e9617 0x312a62cc2c303a2))) (q (q (w 0x2f9c51b81630b26 0x316458580090542 0x3ac3e080eb00be 0x31343904b0b80be) (w 0x3ac02f8b0b058e 0x202c19b87f280bf 0x21c6244b0b91c2 0x17c0b18be7811a)) (q (w 0x310c19b8ba498b3 0x31240748c589887 0x2f9c621822903d6 0x17c58582d105aa) (w 0x3176104834e98b3 0x44115805f1616 0x2c2c16882d518b2 0x5cc3b64c5980be)))) (q (q (q (w 0x2e56391815f172a 0x24071822d0102 0x2f9c1164c65866e 0xcdc15f874918ca) (w 0xcdc5d28c5d00be 0x17c58582d105aa 0x31a60b9876e98cb 0xd3c3928011064e)) (q (w 0x31ae585808117ce 0xa4621895d1891 0x1d2c635816301c6 0xb5415f8c5918ca) (w 0x257602f8b0b05a2 0x2bac45183390fe1 0x3122451c05f12ba 0x58407180e914ee))) (q (q (w 0x17c19c87d502c6 0x15042bc495d866e 0x2040718b949887 0x1d244ae808d1236) (w 0x17c19c87d5057e 0x7440e0495d866e 0x706116822b011a 0x1802120c6910481)) (q (w 0x12e416c83cb04e6 0x1154275893f03a2 0x175c2ec84cb08be 0x129446e4b9589ea) (w 0x175c2d744a5962e 0x13dc40b8b9504ee 0x207c27a84a51036 0x2e561d183dc84ef)))))))) (q (q (q (q (q (q (q (w 0x2d8c1b3880f07f2 0x314440c84cb09d2 0x184c2ed85d70bb2 0x18d46244c518c2a) (w 0x115c07180e917ce 0x67413f858d083e 0x12f445084dd06ce 0x184c30785d91032)) (q (w 0x1c2c45387f115d6 0x18d61d183de84ff 0x314440b827f1039 0x9fe4cb84a51036) (w 0x9fc252c1d912a5 0x207c15f82770bae 0x17c585895d1146 0x228608a89f684ff))) (q (q (w 0xd3c117832d17ce 0x228c4f582d903a2 0x25743f88aeb057e 0x27fa4a9c05f1616) (w 0x183c304827704fe 0xafc451881f0546 0x51213bc05f12ba 0x51625584b9079a)) (q (w 0x254c13a827308aa 0x1d2c0b9876f04ee 0x24d213bc95d057e 0x58407180e914ee) (w 0x9dc392808102c6 0x17c4ae87f115d6 0x8b4176834e80bf 0x3a45db833113da)))) (q (q (q (w 0x9de02f816302c2 0x4a13fc12513ed 0xbb60468081010e 0x9de0b180eb04ed) (w 0x2602451cb751511 0x6d4150495381d6 0xb4416a800a92bb 0x301c198891a93ef)) (q (w 0x261a48dc213011a 0x246c0b1816101d2 0x31040b1498784fe 0xbbc1a74a8981d6) (w 0x9fc544898715d7 0x5cc37d4a8983e2 0x3114544805e97cf 0x9fc13b8087011a))) (q (q (w 0x9b412f427780be 0xbc40af425f85f6 0x4a4451898085e3 0x3ac13f82f105f6) (w 0x17a413b89850522 0x2602178c05f0bc6 0x228e075807500f6 0x26040478b751895)) (q (w 0x281c0af8129025a 0x261407582f116ae 0x3ac0b1805f04ee 0x17a178c277130a) (w 0x1bcc4c24a8984fe 0x4a41644c4184ee 0x3ac1788a891882 0xb2613b805f130a))))) (q (q (q (q (w 0xb1c5d2833d15f9 0x10e2178c2d505a2 0x2a2622b84410bc6 0x9fc0748163004e) (w 0x2cfc1784afd8bd2 0xbc6164805f04ee 0x31063f0833d0ff5 0x1eae3d5833d12ad)) (q (w 0x21c252aca5510a9 0x254c3d54c458b36 0x31262ee805e8f57 0x1fac5c6c49b1719) (w 0x31463b587ef0fda 0x201257ecafd00bd 0x1db44038809171a 0xbf418c8c51067a))) (q (q (w 0xbc462482c90546 0x3ac2f48c410bc6 0x2bf43d5812902be 0xb2613b805f04fe) (w 0x97a178c26d05f5 0x584075804b0592 0x2bf43d5812902be 0x17e02f827704fe)) (q (w 0x1f7a0fcc5e703f1 0xbea12fc7f9067a 0x97a13bc16117a2 0x12ba12fcacb00be) (w 0x97c1a842c9888a 0x32407e425f930a 0x1d4a019c0d90066 0x234627816301d2)))) (q (q (q (w 0x1eae18a834c8193 0x8c2064c0c904bd 0xf4c1a842f985f2 0x237c5c6c74915fb) (w 0x2bf43a04c418192 0x32446f8c41067e 0xf4c1a888de8193 0x2bf63d5848a87a7)) (q (w 0x2e321e9c3d30e81 0xf4e46f83d3067e 0x2f7c5c6c12902c1 0x312662a8c4184be) (w 0x97c45a83511235 0x1d4a45acc4912f6 0xbbc4be4c4984fe 0x21c624874498a3))) (q (q (w 0x3241e988b504be 0x315609281609893 0xf4c45a8b8d0e89 0x312462a8c490192) (w 0x246c56140c987a6 0x3c40af43d384be 0x584046834900be 0x97c08c83d30632)) (q (w 0xbb21e9c0c901e6 0x97c046808717ce 0x22d60b083d30192 0x246e12f89870ff1) (w 0x261c48d8331104d 0xa417c491b84be 0x97c04688b502c6 0x31040b982ec930f)))))) (q (q (q (q (q (w 0x22d409489870df6 0xf4e064825f07a6 0xc541a881d10021 0xd7c1b084ae916b) (w 0x8aa4c3ca9706c3 0x3413b8317116a 0x4940af891b04be 0x9de48d8aeb07a6)) (q (w 0xf4e13b834f11bd 0xcfc3b681670191 0x9dc46f83d30632 0xf4e16a83508193) (w 0x1c8a45ac5350f3d 0x7cc4f8491b82da 0x6e41174b8d8456 0x31442454be7980a))) (q (q (w 0xd3c1a88317062a 0x97c13b88df0192 0x178c26584ea84bf 0x2ffc1a342778bce) (w 0x2a562088a9497ff 0x31060118029045d 0x312629885df0991 0x145e2ea839b0a2d)) (q (w 0x13743ce4c559712 0x31962ae857498b3 0x1fe03c807f0d65 0x25f4117804b03f5) (w 0x15c2635c1d1032a 0x142c2bc4c6d89ee 0x31c60bb871a98df 0xe8c2434c738eca)))) (q (q (q (w 0x31de285879c98eb 0x2d0630d85351681 0x174c0ec839b0a35 0x88401e82e698f3) (w 0x7942b188b31182 0x31f60f2852498f7 0x22c61cd838f1161 0x31fe205808507e1)) (q (w 0x1072640c2c716b5 0x146a641c0930102 0x83c4e94c85872e 0x49c4af8986990f) (w 0x322650b8011022a 0xd42645c185182d 0x3842a74c8d8586 0x49c09581848a9f))) (q (q (w 0x1b7636e85f2991f 0xeae24f83ab0925 0x8aa35fc6bf09b9 0x2e41304c918096) (w 0xd22649c29f0536 0xc8c2454349864e 0x32441174c95864e 0x325e1af8ab29923)) (q (w 0x1e344b785bf18ed 0x102420d8c2698ef 0x17542238b5e9933 0xbac14d4b5f93e2) (w 0x4944c04c9b9926 0x3ac3318129193b 0x144e28989f0993f 0x27dc00780110e29))))) (q (q (q (q (w 0x12e24fbc2d505a2 0x127c5da4ca194da 0x23ae2b188ea976b 0x255a5dacbb514fd) (w 0x2a92651c0d501b2 0x2fc22140c98192 0x2a960758c0c8887 0x328a03fc08300fd)) (q (w 0x186c53d4c0d81b6 0x284e0088a1294f7 0x29825b3c61916cd 0x36459a4a618c36) (w 0x2576076895c9947 0x2c92081c4b10205 0x16e40d14b258962 0x24161ca89048347))) (q (q (w 0x2822609c6631825 0x156c61641838306 0x2cce30c8b329413 0x2f2a5a6c0091699) (w 0x5fc32a4bcb8c36 0x30b60118c4a8cab 0x144a019c1970065 0x187c4634513832a)) (q (w 0x2aa630c8aa8918f 0x14f22d5c35f0b55 0x133c5ce453d89a2 0x2e3e2688b8e973b) (w 0x2d0257dc4cf15f5 0x9422e4b418aae 0x235e2b188d688bb 0x305259ec61f1679)))) (q (q (q (w 0x17a45444c158672 0x312e2b18c7c9513 0xca1dfc61f077d 0x12c415c40338012) (w 0x235e30d88d68573 0x2d2a58ec0231639 0x240984c7d836a 0x17c3fc4131800e)) (q (w 0xb744938b0b06a2 0x12f426e4337866e 0x14de29b89369617 0xe7a652c9eb0695) (w 0x1f22016c02d09ca 0x7ea1cfc57b041e 0x329e1158c910416 0x1eca654c2bd0695))) (q (q (w 0x154a655c2c3057a 0xe8c58d4cad86be 0x32c635d84c0995f 0x6dc0b2809317b5) (w 0xa7460b80c1017a 0x34070882700be 0x255419b832f0012 0x209a659c2dd0e42)) (q (w 0x6d4499804f0cc6 0x32cc603822f045a 0xcbc16e89550e42 0xaf4597432f866e) (w 0x244e847218586 0x9bc64d895584c2 0x32ce4c4832e84df 0x264c0db8b590a31))))))) (q (q (q (q (q (q (w 0x824107822b0af2 0xcbc65987b3066e 0xcdc646832f069e 0x10545874993865e) (w 0xb0c163839f150a 0xd3c4c482bf00be 0xcbc19b833906a2 0x17c3ef439f9326)) (q (w 0x6dc62e822a9327 0x32ac36789d2961f 0xe7c4d78cb38586 0x2c3c16e8337065e) (w 0xb741cf89af1956 0x2f4a1cfc337065e 0x2c3e107820908ce 0x32d60db81ab13a5))) (q (q (w 0x146265bc023053d 0xe7c1a84cad995a 0xcdc1978b59065e 0x32e608a8a16873f) (w 0xa8265dc1b70a2d 0x32f660380e104ba 0x97461e81eb0321 0x2d6419741eb84ae)) (q (w 0x3c0c24257866e 0x330629784ca997f 0x1ea627587a90a35 0xa6a661c0e50f2d) (w 0x3244117829f17a2 0x8241a7832e97a3 0x2f4419783371956 0xcba5e8c3370456)))) (q (q (q (w 0x19bc15d4cc586a2 0x125457142bb8c8e 0x83422f8aba8cdf 0xfdc1fc871b069e) (w 0x332627f84b8998f 0x14d43cf8ab70a62 0xca422f84590f4e 0x332e299834f0412)) (q (w 0x18243cb8cc70ade 0x137425d86f513ba 0x183c0ce86ed114e 0x95c3d284f70c26) (w 0x6dc3ce839f0f42 0xcbc15e848b057e 0xcec19b8bd10356 0x15bc6658796998f))) (q (q (w 0x137425d86f513ba 0x184c0ce86ed114e 0x6ac19782bd0916 0xe7c3d084f70b9a) (w 0xcdc5e881b70f3a 0x183c12b87a50c12 0x261c27f4ccb8676 0xfb464a8329091a)) (q (w 0x332c1fb834f0972 0xaf42458cc70f2a 0x137c1b381ab065e 0x18242e686ed114e) (w 0x13dc309860f033a 0xe7c3d082570f4a 0xcdc5e881b70f3a 0x2b7419783510676))))) (q (q (q (q (w 0x13dc44b433b865e 0x2aac50b4cc79106 0x45c0b04aab81c2 0x612666c0871997) (w 0x333e0af81630092 0x107425c85fb0591 0x318c1a78c89150a 0x333c0af8115024e)) (q (w 0x6dc15f82bd00be 0x95c19781ab036a 0xa540b18081073e 0xcec19b8bd1198a) (w 0xb265428bae84af 0x26bc197899306a1 0x95e19c825705ba 0x13a2197c7210699))) (q (q (w 0x39c64543378996 0x305c0da81848673 0x3840738bde8677 0x264e1ce8038873f) (w 0xa725e8c08102c5 0x2d9a138c5d504e2 0xc941a64c638616 0x322e23087969913)) (q (w 0x331643f84f71125 0x333e43d84f71111 0x2c00780110e21 0x317e62f84f299a3) (w 0x334e432859b10d1 0xa7266ac3a30a51 0x2cfc6554cd780be 0x1e3c12f835119b3)))) (q (q (q (w 0xb1c5874cdb84ae 0xd441a780c91956 0x7e417d40c999b6 0x32a20fcc00d016e) (w 0x2b2c4d78cab862a 0x37c14e4cdb8192 0x1c841a0848a99bb 0x26bc1a88b3f0586)) (q (w 0x32666d80c91596 0xd42390c4ab08a9 0xc641a74acb857e 0x1d1c0b3876b19b7) (w 0x2b2e3c589af1596 0x14d425e86bf0be5 0x1afe309860f0c12 0x1c44498859b1871))) (q (q (w 0x337e005800f0022 0x62a565ccd91595 0x3366005800f0022 0x284a670c1b70f51) (w 0x166c4464ce384aa 0x126c4394ce59122 0x27ec2b84ce78f0a 0x182425e84f70b12)) (q (w 0x17224fdc6130c1e 0x97c4934ce989ee 0x33ae66e8796924f 0xbea50fca1f14f5) (w 0xa72676c31d04aa 0x27a612d89e90052 0xa40d88ce30539 0x33be2f3878e8363)))))) (q (q (q (q (q (w 0x119a0f3c65303cd 0xb2c160848b03d2 0x8aa165c2570f1e 0x2bf43c7465383d2) (w 0x95c3c78b5b04ae 0x1e3a57ec5d503aa 0x2702329c2570ca6 0x194c12b878f1902)) (q (w 0x310466186b28ca7 0x2d5e6618b569903 0x7c46718c810541 0x95c3c788df03d2) (w 0x2d5c46f4c819382 0x1c6a5abc2570f1e 0x6d4117807d02f2 0x1e3c0f887910d66))) (q (q (w 0xafc3a089c104ae 0x17a43cc407d91be 0x33c612b878f0746 0x172c679c5dd1415) (w 0x95c3c7860f0c12 0x1e5267ac7a50546 0xd9c1d08cf107ea 0x229c4f084e10a52)) (q (w 0x6741138cf50dda 0x184c307807d16ae 0x1e3c0f9879f03ba 0x1e72113c9c104ae) (w 0x132c46f82271216 0x95c3c781f30b02 0x229c62c42279382 0x3204376819d036e)))) (q (q (q (w 0x182427a81d90b9a 0x270446f86130c1e 0x1e3a62cc7a50546 0x33c612b8c818bc6) (w 0x122c1608c59044d 0x1e744e581e90356 0x1e3c0f988df036e 0x7ce2c089c104ae)) (q (w 0x1f60f98b5700f9 0x7ce12b825f0f1d 0x89e30786091421 0x1e3c15e8b3f0915) (w 0x5d43b24a1184ae 0x9cc245831f16af 0xafc3a082570f1e 0x31c262cca110f22))) (q (q (w 0x4744b98765010a 0x95c3c780490d66 0xa4414a82fb045a 0x66462c8791036a) (w 0x1e3c50889c103d2 0x27040f4822b04ae 0xb2c12b878f1422 0x270415f819905b6)) (q (w 0x1244db41e99422 0x39435981f105f6 0xa84279802b0f2e 0xb2e12b878f036e) (w 0x1acc0f8864d05f5 0x95c3c7829501ca 0x6745f6464d92ba 0x1e5c32682a108ae))))) (q (q (q (q (w 0x229c3858587083e 0x272c3d186130c1e 0x95c3c785e30bce 0x193437685ca8c9b) (w 0x132c50582cb0f3a 0x1e942f385e30f46 0x7a4671848b0582 0x183c30485ed18b2)) (q (w 0x270415182570f1e 0x1f43d141e99422 0x17743d3407d99e2 0x95c3c781e90597) (w 0x74403e822a83d3 0x97c0f482c31382 0x270203ec2570f1e 0x3b43cb41e9869a))) (q (q (w 0x9465b464d853e 0x95c2ee878e92e7 0x118423980ee9423 0x9c412d8b8897db) (w 0x11cc2ea80ef053a 0x9542d840ef88c2 0x2844077427184b6 0x95c3c7807d03e6)) (q (w 0x6640d8829a81df 0x17542238b8904e2 0x95c3c780ef13d2 0x3be50881f300fa) (w 0x6ec28b80c91381 0xf4c24541b1836a 0xa6c12a89c10ca6 0x7cc03e85cf0362)))) (q (q (q (w 0x6c411482570f1e 0x173c0f9807d12e6 0x2fb414f41b181de 0x9560d881f300fa) (w 0x173c03e8afd1381 0x15ea138c0ef04aa 0x25442358a790a9a 0x95c3c7829d19c6)) (q (w 0x33b228bc1f300fa 0x2fb428b45b18242 0x9540ea82711976 0x1f407785cf0362) (w 0x330c14e40ef83e6 0x1e3c07782590363 0x3be0f9807d04ae 0x7cc12c807d0361))) (q (w 0x1afa0d8c2570f1e 0x6cc3ce825589ee 0xc5c18a87a10916 0x7cc12b878f0192) (w 0x9c62cd819d05fa 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019736582),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(16,109413823348873),(22,128106460790951),(23,12885680192),(25,6789163014883785252999),(26,954875282531164297),(46,6936754980772325261457),(47,118209916428351),(48,15680227917992938782762),(62,101715429285918),(63,932325396946477086),(74,62871780463815627778539664),(90,87421241958547),(93,95663820357678),(100,132504104452159),(119,1121489776307331102),(129,104576031414278396255133725),(151,113812742332555),(152,837756402579759239),(155,869295344068010120),(162,112712559599764),(173,716157013214765195),(174,13688060629973163999288),(189,80273610948643),(193,29922832695026112912244742),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(205,194621209362531),(209,108203325463027739284398121),(212,10847144912192706764806),(216,86871284113438),(222,69823804979453883109982342),(223,316949224417054775087435759672),(224,8486335539904760856735),(225,120407194714251),(233,1581117),(237,1049453072588349580),(243,14610082540448072949770),(244,846777896693645375),(245,4929100957977402469016370397888576),(249,100066161844254),(251,837765199746654346),(252,56826413405907541311021203),(253,1053944578930204810),(275,299616552599050415966396022834),(288,153824246902122092289668271055942659096593),(297,282280554095039643588122443794),(298,20771641892938202267211529747220103206),(299,516155),(303,12550848575),(304,1089973376486105234),(311,4908912633630383511871285630451880),(312,32071459187245915902937278239864250398),(315,127558852501670),(316,66498742214450520209424524),(317,15385161086953331589180),(319,118210050646163),(346,8634058125577939419337),(348,316948317316753594907674402878),(349,2028399433919380983149711151349784),(351,12416393279),(356,1117010369292337304),(357,102814941413406),(374,788217355763310608),(376,6936818046562083356826),(377,601703846640862854327546560650),(380,842269348727054478),(391,1012672734756945604285477224482),(407,7121289989798824869934),(411,1089999768255258822),(412,6789226065278232838282),(413,6789226074074862731402),(420,106115221528733),(430,30226244894692669781499910),(432,1135028616763613340),(438,1468216364308684806),(439,1468229558448218118),(442,1085481323139809415),(443,1085494518957662409),(449,16175169617),(450,126458200121478),(456,1049465171377447046),(457,136905372786896),(463,6752296548333794738314),(469,986403780873633931),(471,986403781008212107),(476,13355938164155175641165),(479,114852565094406983399596124),(480,70730204160228680669446282),(489,16711688361),(492,127008760471591),(501,284754923200821343185946230806),(513,1058459725644046478),(515,132505044328590),(530,1522266157712302098),(531,1522279351851835410),(534,20771479611374824904953459660200058906),(536,93998041037983202765258790),(538,132505983910093),(545,133055739748507),(549,136355885326525),(554,1761484),(557,12214722614),(558,4361238061868040971532107659731082),(562,16711868620),(563,127005875364010),(571,1094475876803010707),(581,810742502202261534),(594,9150634505388403638424),(607,194620672491619),(608,194621209395299),(609,11806479192865622130736),(611,15705358563),(612,16242229475),(613,16242262243),(639,14832722120),(643,13282196222757367775272),(644,13282196226605859799080),(649,1135044011470176425),(667,153825742750172195952898288667683769876514),(670,2535581007851665260734022372622370),(675,8670987641972487217325),(676,15975159623998677270554),(677,1139547061341700269),(679,100616455315603),(682,1135039063399211201),(724,13724936103172250435636),(725,8486488679886492393677),(727,136355885498548),(728,6899906541816393212043),(729,129359785610246975551946814),(766,1693419988130340967),(779,15643415500136571977790),(786,14351864145614343323654),(787,8486466158039661658246),(788,14315123789751604543522),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,14832853192),(793,316950433453563861907475497016),(794,826977195650700046106884694030),(795,3514655),(796,3547451),(797,941366134929875094),(801,932341340804694166),(802,3547423),(803,14499591230488700059682),(804,15938563405315924803646),(805,3187043),(806,6789226069126993207326),(808,2028384577127457100133599765872650),(810,163425616307353245215308726278),(811,14228791503),(814,11179303434298860486718),(816,3547439),(817,968374535870169230),(818,3383607),(820,16175169743),(822,3547447),(823,761937),(824,2744635),(825,20771479611372406942638275606601916430),(828,12802319643320634392602),(829,118208171458695),(831,80273610948675),(835,3547457),(836,2596440616365613470552250971996182),(837,2028448957264014187361744988487686),(838,14647165200672710262850),(839,3318099),(840,14942313105852063088706),(841,15052993570294320398402),(844,3023183),(846,3481935),(847,3514703),(848,247615211787444229074806390802),(849,80273610948709),(851,3383643),(852,3416411),(855,3514715),(857,711649014735487006),(858,11622025292067889725502),(859,1035908187906162790),(862,968389379277111431),(864,3449191),(865,3481959),(866,2941275),(868,13318999627365622546498),(869,13614192581737469198378),(870,11179222364007808188458),(871,15906381997),(874,21270183525947115909783397579920752688),(875,3088753),(876,3023169),(877,3481963),(878,13688060632172052971580),(879,13245293733458880512050),(880,3449203),(885,1089951383434608754),(888,932356186829086879),(889,118209782210714),(892,1080944184179867760),(893,702641815480746012),(895,21270183525946209141573162417326088221),(896,14056995509797550538814),(900,13614273652028521300030),(901,3383667),(902,2596457949944826978045973163114558),(903,15495841547546895564862),(904,1116972981198831736),(905,15790989452726248390718),(906,1053922586415644778),(911,11437526296992653131814),(912,14832820381),(930,684627416971264024),(948,94905289007684416478355482),(964,118207566995527),(980,9150666051479267508390),(981,106115422945461),(983,136355080093864),(985,98967791960232),(986,132505044336838),(987,309519164374091654748703113254),(988,927821796849270862),(990,117659825176744),(991,981864992377716826),(992,91819892457607),(993,114363102478407),(995,21270183525946208624933707471389130800),(996,98967590600750),(998,623996742093032377856596467912),(1000,623996742093032377856596476104),(1001,1135006073687965820),(1009,16980123805),(1100,864786795631353905),(1101,126457662546031),(1102,13208400242012188368963),(1103,1810641),(1104,118208171581587),(1105,7932924197847889485967),(1106,131956831797359),(1107,3383655),(1108,113813212225695),(1109,2629935),(1110,41875712367843886710728734713403719710),(1111,3449209),(1112,133606435250377),(1113,3383599),(1114,8633787863964255625246),(1115,1085495068377874637),(1116,15237587130514961842238),(1117,14056995511447355031608),(1118,316949224417054772338388090936),(1119,4464634545523806453830),(1120,3383611),(1121,118208171548814),(1122,16980246728),(1123,4464634545523806421054),(1124,132505110683753),(1125,9150666051479267770566),(1126,14228791499),(1127,116562125701262),(1128,2393477855931832759431817549103130),(1129,1058448728514674830),(1130,747749032988717620942231429162),(1131,2535581007247054731934273276076046),(1132,8670739917045080899614),(1133,100617260548135),(1134,16175136980),(1135,105565331374143),(1136,102266795728959),(1137,136354878636151),(1138,131956831281259),(1139,136353804632183),(1140,136354878374007),(1141,91277847263391892245962766),(1142,102266258858047),(1143,932354533937168400),(1144,94905288935628472513347613),(1145,936862535705477259),(1146,287236849347511855016967454742),(1147,1135043461982617785),(1148,517286693199637728055689100903967705489437),(1149,14020088512500382261301),(1150,8486326530506415587462),(1151,21270183533376267413464179905292337200),(1152,37783396483988588098682928),(1153,11843088951487737774122),(1154,1139543211507310793),(1155,132506990739663),(1156,1040449725315334286),(1157,1044962122311065775),(1158,113811198918815),(1159,118208171557017),(1160,87421510426678),(1161,113811198828698),(1162,117657543196806),(1163,96218677207186),(1164,968389382498336903),(1165,819734300642762777),(1166,9298010295746184970396),(1167,6973580914923319853086),(1168,2744623),(1169,3449143),(1170,11843386224800560807996),(1171,12215107647),(1172,11474644963472508936242),(1173,3416379),(1174,2580767),(1175,916182623360171380288575553586),(1176,1134987379708313724),(1177,864771402066083904),(1178,837749804301860922),(1179,2028448957264014187371642338213922),(1180,121510733422799),(1181,1040449725382910154),(1182,16980238489),(1183,16980353224),(1184,119861129502799),(1185,1139528363737342043),(1186,3481903),(1187,97020355587019775701991438),(1188,8486326528306385674374),(1189,8043708243432174247961),(1190,981870490875461722),(1191,117661569892447),(1192,2040012),(1193,7932924197847889428614),(1194,599232499111751435999570624679),(1195,819735405792378934),(1196,2596440616365613470547852388515854),(1197,927837191353917486),(1198,968374537145409671),(1199,16980123821),(1200,1117010368218447929),(1201,1040432131183337622),(1202,3416445),(1203,121510733381832),(1204,113812004135051),(1205,819739253143093302),(1206,12215066743),(1207,1116992773750186014),(1208,1080977170870689822),(1209,101167351849095),(1210,96217939001483),(1211,105565666492480),(1212,87421510426771),(1213,102815008759955),(1214,101716571013289),(1215,7084265876919165763648),(1216,824241204979908742),(1217,842260551895662682),(1218,105565331505215),(1219,138553096478876),(1220,1581237),(1221,1117025761380720704),(1222,15200693646215699202108),(1223,11474154070013546741786),(1224,292171985335607490481387421718),(1225,92369178402950),(1226,120410952949907),(1227,3383631),(1228,1134993976173994014),(1229,136352327803005),(1230,136353804197953),(1231,1135022013384884302),(1232,136352327802993),(1233,16175038669),(1234,1121524414682103910),(1235,932356186829086859),(1236,1139543212514140381),(1237,954877484105007302),(1238,14698602704),(1239,102266259619903),(1240,119861130018911),(1241,1080992564033478686),(1242,1044962120432017583),(1243,1040432130981970062),(1244,1035941174596984862),(1245,1053955573106466846),(1246,1134992872366907451),(1247,927847088032440384),(1248,105564794503231),(1249,1117012564959494239),(1250,886401642488316187993707167782),(1251,1117005967889727583),(1252,126458200178799),(1253,8929278060856559296542),(1254,102816082411659),(1255,113812004266123),(1256,1035923583082487942),(1257,1117025214578606248),(1258,131957099716711),(1259,133055269232743),(1260,16174940361),(1261,1974473),(1262,3481969),(1263,131957100232815),(1264,3383659),(1265,37783396492999086157127754),(1266,309521583996834513707028054072),(1267,1040445877024710791),(1269,1116994424628682904),(1270,7084391984856363483200),(1271,120409073901718),(1272,1135039612953886892),(1273,9298244509315087302825),(1274,11476918411),(1275,9187532497135450030186),(1276,3121515),(1277,20106926480521241346459497879342301232),(1278,287236849347511855567058911254),(1279,15200693644017347133496),(1280,129756734292049),(1281,2535600817008984079946625629782072),(1282,13893214406),(1283,1094477526070509718),(1284,111225898279992691517685777),(1285,9298275992726473170974),(1286,3416435),(1287,3088755),(1289,98968060395688),(1290,10670530583),(1291,100615985512595),(1292,120408805466259),(1293,8080637775221026275462),(1294,120407194837134),(1295,14056981996249687916592),(1296,111830250545372059864285234),(1297,1040449725516931207),(1298,235226743528457478738983337998),(1299,1116976274834137143),(1300,9298028310144627318940),(1301,9150422825756194070571),(1302,132505379938511),(1303,936836143399403659),(1304,94906986144187786790887450),(1305,91277699838055891182370830),(1306,3121467),(1307,113810125013127),(1308,113643749955258445749608504),(1309,963853891261636663),(1310,7084261359569871495198),(1311,111829992263922432835280951),(1312,11474154070013546741802),(1313,2231332483791665460843981494894618),(1314,103915594293390),(1315,94904919870141509616984090),(1316,109411845445267745006903343),(1317,3416427),(1318,2974007),(1319,91280061088855168773382186),(1320,2596440616365613470554450263687210),(1321,10671538203),(1322,9298248997517256466510),(1323,932332543839166510),(1324,1094492920239800467),(1325,114362699358348),(1326,1080943079768596527),(1327,13872496541113814605880),(1328,14020088508102268911676),(1329,9150449853405299318936),(1330,9150449786876590481433),(1331,14430077128),(1332,968389382498779286),(1333,7084252354570109820987),(1334,14430118095),(1335,14832853207),(1336,16616688732438838669006218255830958086),(1337,1117012568180719711),(1338,8043708237934213775455),(1339,96217670467723),(1340,16174973137),(1341,13577366650333239574576),(1342,87421510361227),(1343,981897980679020598),(1344,981897978665754648),(1345,1040449725315760270),(1346,136353804820632),(1347,119861130412127),(1348,968382784086392978),(1349,16711901392),(1350,87421577486478),(1351,1058460275534053515),(1352,936862535503962271),(1353,10671513742),(1354,14228791441),(1355,1802441),(1356,16980336841),(1357,981902376980406299),(1358,12953550905),(1359,117661570228358),(1360,113810125013131),(1361,1058466322915647686),(1362,100615985488010),(1363,14765629585),(1364,37783396492997436016934968),(1365,101167351980179),(1366,136905372819688),(1367,1135037413930541228),(1368,13356005721448725102666),(1369,1671321),(1370,132506722140333),(1371,1058470171474796714),(1372,702645114417438744),(1373,7674746346957826039948),(1374,1040449725517127830),(1375,138555110105273),(1376,936862535235395729),(1377,102815008792718),(1378,15348267594957219151934),(1379,8744747586222053105812),(1380,15200693646216236204092),(1381,58337570711955972033077294),(1382,118209782210702),(1383,8117436689975294009492),(1384,2596440616365613470553899903827994),(1385,309517654766505787482681237533),(1386,139104395854029),(1387,111228886720091576758796392),(1388,114363102478471),(1389,2974031),(1390,1581113),(1391,136355549880513),(1392,132505044336775),(1393,1802321),(1394,130870573684138420438614038),(1395,8671005660219488985293),(1396,8486331036855090659496),(1397,12953542827),(1398,15906504909),(1399,108203325476542386793103430),(1400,1044962122311065769),(1401,544757697475296871805571211404),(1402,1040455772629557383),(1403,16175038676),(1404,94904034426425421198606367),(1405,2454431560583041301546289728946210),(1407,916182623360171380288575553618),(1408,10671472667),(1409,2596440616365613470554450263687194),(1410,12953518141),(1411,1745104),(1412,1121528814205984976),(1413,886400735683257500131486654502),(1414,10671538315),(1415,9150670531986265071789),(1416,12953510041),(1417,70730683825120790760251596),(1418,8634058125577939419334),(1419,16175038679),(1420,16175038671),(1421,316950432973840415854866948125),(1422,118211594018951),(1423,6752292044734167334958),(1424,990879339733221515),(1425,12953428125),(1426,104576695564619044209549341),(1427,9150666051477522112583),(1428,837768498281513018),(1429,13758603409),(1430,16980336848),(1431,810743601982406702),(1432,120407194837142),(1433,37783396492986988710264861),(1434,87421241925767),(1435,113811735699591),(1436,316950433268988321034756644893),(1437,10671472663),(1438,15200986377993126289512),(1439,12953542829),(1440,309520677302469803284835729470),(1441,127008760971335),(1442,8560329705972183711912),(1443,8117283551094953418892),(1444,16175128777),(1445,8929061901822569136274),(1446,8929264565456209174663),(1447,16711688345),(1448,1085496718383546573),(1449,136902151209113),(1450,2596440618179777179421165010698302),(1451,711654507393826841),(1452,16711688375),(1453,106115422945453),(1454,113810125045905),(1455,76171514199768163258138796),(1456,136904768422005),(1457,1044962122311327951),(1458,1035945575999725770),(1459,14020088512500852293692),(1460,9187564043225576104141),(1461,1058460275534569670),(1462,70730204196260227071967433),(1463,8634058129426297249993),(1464,132506990731433),(1465,9187564043226314367183),(1466,133055538421906),(1467,1040449725315375251),(1468,1117024664487215302),(1469,8892375600151817486536),(1470,101167352037427),(1471,16711819471),(1472,16712081617),(1473,16980582608),(1474,139104395944143),(1475,132506721984685),(1477,100615985504398),(1478,76171219011303095642980518),(1479,2535600817311215543840439949131810),(1480,104575551798932480008347677),(1481,6715331001493094449206),(1482,826977195650700046106884694086),(1483,9150404751430072582169),(1484,87421510344839),(1485,114852675792881974466011165),(1486,2535600816102142132265419658395682),(1487,936862535503962251),(1488,14832697501),(1489,124826313759667769133744190),(1490,819754099772031030),(1491,111830250545372059864416338),(1492,936862535235526815),(1493,8966158069548157419667),(1494,96218408689799),(1495,13960315080),(1496,132506923434189),(1497,8671010164368872169677),(1498,995408779561132086),(1499,6899902026121131114550),(1500,14765645969),(1501,12953395353),(1502,106115020071065),(1503,106115221594269),(1504,7121294492848293650486),(1505,990895282651816076),(1506,127005338452137),(1507,66498447057536491931697290),(1508,94905289007702009469853725),(1509,309519165923766777377276010522),(1510,111829992268435379385229367),(1511,1085481323207401670),(1512,96217938968721),(1513,1117025214578606253),(1514,98416425255046),(1515,968387731083485319),(1516,114852675792886373519163437),(1517,8486470663288824971398),(1518,1040432681274695830),(1519,788210208669253766),(1520,111612175433867),(1521,11179006164834193850394),(1522,968391031765778567),(1523,127008761045127),(1524,5866749245605387747352),(1525,1040455773166624934),(1527,599232499111764944048062873743),(1528,111829918476951087208980562),(1529,6862837375892594237487),(1530,767558491911644794567556259878),(1531,118211661652110),(1532,97020355587019775702024230),(1533,1044962121573064870),(1534,132506990543049),(1535,21270041417842830534735921893435899942),(1536,13060772240176380764199),(1537,8486470663288824971407),(1538,127008760782983),(1539,7084337941660231131200),(1540,1053962174002225353),(1541,15385116045458291703858),(1542,716156463526002742),(1543,111228886720091576758796336),(1544,963870386017198219),(1545,824246153319137418),(1546,8782738975628045114824239985582122),(1547,828762947891486858),(1548,11585118260682304167978),(1549,1022436975872401546),(1550,8043744287073070301279),(1551,9298249004114326233178),(1552,132506923466960),(1553,16711909583),(1554,111829992268435379989569586),(1555,927828394320977935),(1556,927837191353647150),(1557,136903023378527),(1558,7933045820878834753671),(1559,2810231494006556227234087953286394064199417886),(1560,14698545352),(1561,102815008792726),(1562,7600896314770914394139),(1563,111225787599531549741875280),(1564,8929034874177625145458),(1565,8633927509091969974410),(1566,864790096045736000),(1567,103916399616166),(1568,11745288327),(1569,139104396075240),(1570,8929205985121787617370),(1571,842253403929231450),(1572,1062978720112394410),(1573,13355929156955920621615),(1574,96217938968711),(1575,96217938993287),(1576,851283146326794409),(1577,120407194804371),(1578,623997044361407791257462669479),(1579,100615985512601),(1581,133603548201018),(1582,12953428139),(1583,8523413693231168536710),(1584,76171477315281166303436978),(1585,114852565094406981989916701),(1586,111225898279992691584794671),(1587,1094503917638443174),(1588,837755296490397713),(1589,1053944579802652841),(1590,911162559004888583535338512432),(1591,136905372827879),(1593,711654512695713822),(1594,104576031423286146071388186),(1595,8892380082307343507486),(1596,16108036281),(1597,1022570813503065311953541259275),(1598,73146875099735434166681735),(1599,113813010899089),(1600,133601266450462),(1601,72543260834744847966658703),(1602,1117024664621293736),(1603,9150670554526656077992),(1604,139101174431925),(1605,16711401502),(1606,12953510057),(1607,986380138286637190),(1608,11745411211),(1609,8929061902373466046630),(1610,7121294485151041167390),(1611,1646745),(1612,1085482419764977679),(1613,8929075413172348158118),(1614,56524034291472454583926918),(1615,7932942225441410891910),(1616,14765711567),(1617,87421443252359),(1618,9150454358654328348824),(1619,1067481767030939814),(1620,106115490046133),(1621,106115422937269),(1622,623996741945458426917663637672),(1623,2596457946922180315549132560752669),(1624,224308023345251),(1625,74962293182684566419595439),(1626,9150670557824788324519),(1628,100615985537171),(1630,601696894284332867983982583872),(1631,6641602578041531416710),(1632,16242204843),(1634,9150675058121249792105),(1635,9298276032309361516649),(1636,13960306888),(1637,87421711663243),(1638,96217939026059),(1639,9150639029324163661929),(1640,1116991675178483832),(1641,1135040161366614133),(1642,109411845440759198718222378),(1643,7932924208294122405951),(1644,124806650757288),(1645,12953542813),(1646,968375087236792473),(1647,76171477310752275358351477),(1648,74962256293718160435437736),(1650,9298249016208954138736),(1651,9150566931049000927325),(1652,930969599633477189230731780152),(1653,6789226075724063121438),(1655,129203219939358),(1657,9150427320559527157790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0212ac59b04a9 0x67445682b719d6 0x177403e81f30536 0x145e12b878f0f4a) (w 0x14ec34681e70a51 0x2d9c2f983b908fa 0x184c3048a4b12ca 0x79e210859b04ae)) (q (w 0xadc0f386ef0b95 0x1e4c3cb8cdd0e82 0x1e7c30786090f36 0x1f40f985e90f32) (w 0x1e8c2ee87a70b36 0x179c2f189cb0666 0x32d20f3c2570f1e 0x1c2c37e85f30a66))) (q (q (w 0x145c27e81e70b0e 0x1e744e582550f42 0x9c43c889c1036e 0xa42cd86b30076) (w 0x1e7c3d387a3033a 0x178c175829b053a 0x182417e85e70bba 0x1f412b878f0c1e)) (q (w 0x6c407787a503e6 0xd9c544879683cf 0x67417d84e1052e 0x184c307822b122e) (w 0x79c0f982570f1e 0x9c60d880c91382 0xbec13882470dbd 0x9c648b85e71396)))) (q (q (q (w 0x13dc3d080c91382 0x6c407787a50c1e 0x1e3c0f385e30f46 0x183c138447d84ae) (w 0x79c2f187a30362 0x3244e082570f1e 0x13f61a5879084e3 0x79c077807d0a2e)) (q (w 0x27ec1a284fc8a2f 0x1e7c61787a70a6a 0x1e9403e85e70bba 0x79c2f187a301de) (w 0x91c12b878f03e6 0x11f413887a10a2e 0xd1611f871a84e3 0x119c0f3807d03d1))) (q (q (w 0x33cc0f982710f3a 0x1e3c07785e30f46 0x6d432640ef84ae 0x7cc03e81b10d66) (w 0x95c3c789c103e2 0x32b44f8407d81de 0x79e072829c8363 0x3ba0f4c1b70535)) (q (w 0x1f412b878f15d6 0x18643808b6680fb 0x177c3cf40ef8b6a 0x2f72138c7a303e7) (w 0x944145447d81d6 0x145e36e858889fb 0x161e2d9869f07c5 0x31240ee8be30441))))) (q (q (q (q (w 0xc2c08486730eb6 0x1c5c13f823f0e96 0x224041875d0e8a 0x2b641f8857b00ce) (w 0x1d1c49d86110c2a 0x1cfc25987411522 0x115427f83cf0956 0x1d54540875308be)) (q (w 0x1d4a2d9c4b7092a 0x24fa2d9c5b314de 0x16cc3b185cf88be 0x3a45f445b38ea6) (w 0x194e4a383468c9b 0x2c00780110e89 0x3c00587148ce7 0x22ac1a3468d8022))) (q (q (w 0x2c3dc46bf8442 0x21ea36ec011001e 0x1f5a36fc5670ac6 0x1de2380c0bb04ae) (w 0x1b3447547478202 0x1b3612b856303ca 0x2d823cdc50b1689 0x1b8426e858909ea)) (q (w 0x19d425e81a70d86 0x1e6c17186b70cee 0x95c109856303ca 0x22ae12885bd04fa) (w 0x1a34455822b165d 0xc6c59482fd0bb2 0x33642eb8c39030e 0x44007800b030a)))) (q (q (q (w 0x22ae1a683250652 0x614455829b1749 0x3c50980110016 0x22ae1a683250652) (w 0x95c0f285631485 0x1d1e0878746915b 0xa22455c3d31155 0x12f40d38c4b149a)) (q (w 0x245e128833d0b7a 0x14241dd843d0d91 0x16342c4838b039a 0x87c26e84e10a52) (w 0x159c25e81e5122e 0x19ac36d86c3128a 0x9441448667141a 0x73619e85bf034e))) (q (q (w 0x2ca40e685d913ed 0x1adc2eb8c390bba 0x17042b586a30cfe 0xb541638ba50546) (w 0xb4400588ab05a2 0xb5400788ab05aa 0xb4400888ab05a2 0x84c3cd88ab05aa)) (q (w 0xb4416a8cd9058e 0xb5416887c91156 0x21520e6c95f1156 0x33c3a942d180da) (w 0xeee12b8bf48717 0x1426084810f0ec9 0x1b2625884b30f29 0x1fe23e4c5611729)))))) (q (q (q (q (q (w 0x18d43fb438b8716 0x3c00946359002 0x4400586b69157 0x4461c4917801e) (w 0x88449083de928f 0x95c30d86169243 0x27ee12b8b0293d3 0x632508cbf9068d)) (q (w 0x290e26981c904d2 0x1f219ac33500f9 0x135c1dd43418682 0x1924376866d0b92) (w 0x17d226bc2571172 0x2594172858b08fe 0x184c302892b141a 0x176c42d447f8c16))) (q (q (w 0x2a262de8864949b 0xde1cc809d006d 0x27652e8899105d 0x23ac40081a710f5) (w 0x18744924a5d8446 0x158c42849258986 0x18743e34aeb8ad2 0x188c310888e8f8f)) (q (w 0x2c0e29a8c4a95fb 0x1ddc5a2c4ab1565 0x97c4074b6188c6 0x6645314b8984ae) (w 0x186c1fc86d494c7 0x19e633c84868dab 0xe1c5628b8f04f5 0x129c43183650ab6)))) (q (q (q (w 0x2f1c2bc884b092a 0x7dc05980930102 0x5840118c11122a 0x95c3dd883902be) (w 0x18640e2853305ba 0x2e56049816284f7 0x2452186c30d061d 0x22e2187cc4f022e)) (q (w 0x1ae40cd4be993ae 0x2fd60408ac297db 0x30be15782a70c5d 0x2d7261cc3b11229) (w 0x47448a4c598232 0x25e608a897898e3 0x2f32656c5e510b5 0x1a825e6c86519a6))) (q (q (w 0x17ca350c4790876 0x2040b045c38b86 0x273603b89cc996b 0x29f265bc6db0a49) (w 0x4343124cbb822e 0x337628585d49987 0x155c29a8cb713d1 0x338e20d857a996f)) (q (w 0x17ca2a4c5490c91 0x2aca4fcc52513f2 0x1cb43bb8ceb9656 0x5bc3a9817102d6) (w 0x209c678c79719db 0x26c408789fa99e7 0x190a67ac79710b6 0x914504464381fe))))) (q (q (q (q (w 0x1d4c4bc877699ef 0x1cb448a817902ee 0x25e6040808d010e 0x8b4620804f1229) (w 0x14842434cf9816e 0xc3c3bb45218bee 0x2dc0bc81770ea6 0xc3e4bc816302c2)) (q (w 0x12544ee8ae314f5 0xc1426189250d0a 0x33e40b046858a6a 0x209c492c97902c6) (w 0xc9c3de4ae399e6 0xc9c16987bc99e7 0x2ef65de834f06a2 0x16aa67cc1d10f79))) (q (q (w 0x67411545ab87fe 0x33f6204839299f7 0xd3c4c483d319e5 0x3406522891c99ff) (w 0x340e1a78bbd06a2 0x31ac679c32319e5 0x33ea682c34f06a2 0xa8c48e82890412)) (q (w 0x2182683c34f06a2 0x342642585df0ac2 0x1ddc0b4872d010a 0x55a685cbbd1a06) (w 0x95c173892d925a 0x1296252857c9a1b 0x102467e83511a16 0x157c425886310be)))) (q (q (q (w 0x177c43085610aae 0x341c080898e99fb 0x20442f682570eee 0x13f24c7c34f05fa) (w 0x33cc1c5897d1252 0x2194128898f177a 0x1fe412b860b19fa 0xd3c17e88110bda)) (q (w 0x2b8c3cb83510546 0x212c35781029253 0x2184042849b0e26 0x177c681885b1362) (w 0x5a430c872d0bc2 0x2d3c3bb886711ce 0x20442f68257177a 0x40e4948ae30f2e))) (q (q (w 0x59c3bb85df1a09 0x2b8c3cb81030ea6 0x1e5c5de898e8207 0x18640a68688931f) (w 0x33fc495886705ca 0x59c27e87770cce 0x9444c787530716 0x24a408188651512)) (q (w 0xd3c1a882fd0546 0x20443fc82570f2e 0x177c430410395c6 0x2642494c557029b) (w 0x24c684498f8196 0x157c4d249919a06 0xd2c430857905b2 0x1ef410481ed0416))))))) (q (q (q (q (q (q (w 0x31bc0e0420b90c6 0x1ef410582d9041e 0x314c42d41c190c6 0x199c669891508fe) (w 0x341c433808d010e 0x95c5de8b4f1a06 0x2194128860b0bda 0x11fe1a782fd1022)) (q (w 0x14ac276838d0701 0x25f40ec8b710afa 0x218443181c103a2 0x212c4e485610ab6) (w 0x33e20e0c093011a 0x11fc0e0822f148a 0x7061a783511312 0x7ec27280530de1))) (q (q (w 0x6bc105819913e2 0x217c049822d045e 0x21842b0855f1096 0x24a44c885df10c6) (w 0x22e413d898c8333 0x4fc24a84a3150e 0x2a140af80630166 0x27ec50a86888417)) (q (w 0xf7c5308a0084f7 0x1ab4353869d0dfa 0x212c54383a3090e 0x291424d80670126) (w 0x1ef43bb8a9b041e 0x216c4308c6b19e6 0xbf440885e10bbe 0x1fe40cc81c08703)))) (q (q (q (w 0x6660818ae30bda 0x186448a81150415 0x239c0408093011a 0x764648822f10ce) (w 0xc9c0e882d512fa 0xbf41a8825719e6 0x20439641c1869e 0x1ddc1968173148a)) (q (w 0x25020e0c7530382 0x212c48a864918a6 0x234043866d0c32 0x340c68388670126) (w 0x17b412b8bbd169e 0x2a2412881c11022 0xd444c4838110ca 0x2b8c0818199069e))) (q (q (w 0x40e2f687f91022 0x2aca0ccc0d30c49 0x2cac4a841c187fe 0x43c2f0885a8417) (w 0x11fe2878c428703 0x2182243c43d0b51 0x19c116452b8bb2 0x24a62358af68b53)) (q (w 0x2a524c6c257148d 0x2a6a4c8c4b908da 0x310c63549c98bb6 0x59c3a94a0183b2) (w 0xcac3de87771776 0x40c43483250652 0x2b8c1a7879715c6 0x2a14641822e948f))))) (q (q (q (q (w 0x1ef45dd81d11402 0xd3c54b84b90652 0x21a4523898906a2 0x21a2500cae30206) (w 0xd3c50081030bf6 0xf4c3de45fb95c6 0x28061a783250652 0x40c4348ae30bf6)) (q (w 0x17ee19487bc8207 0x33745af84471569 0x217c43189a518de 0x2ad64d28aac948f) (w 0x158c2b3886310c2 0x2372571c7df0aba 0x2d7e43189a508d6 0x334c25c84950c65))) (q (q (w 0x209c30e886712c2 0x177c55a840910d2 0x15a443188611096 0x182c2ae85630ace) (w 0x13040d146338fbe 0x189431586290d72 0xa340f181df002e 0x22cc33288a7043e)) (q (w 0x1a041288249049e 0x95c2618bff0ca6 0x22ce0d383050c3a 0x1cb420d8b071841) (w 0x2ad611e823b10c6 0x2ac35d81e30c59 0x263425f82e3034a 0x2f3412883bb09fa)))) (q (q (q (w 0x95c3dd883910ca 0x230438585df16e3 0x22cc26186810cca 0x21743dd8633156a) (w 0x239c4b0851d1072 0x21a4413830510ce 0x20443fc81030fbe 0x95c5fc84c29167)) (q (w 0x30861e7836497f3 0x2bdc641c57b13b6 0x33e620d8cdd960e 0x218c5fc823b0e5a) (w 0x79443481a70f6e 0x66c62547b790c2 0x18a435c8cfd8a76 0x94412786250c56))) (q (q (w 0x278463d82e31832 0x1a040d2819f1182 0xc1412b84c317f2 0x308457b4c7b83ca) (w 0x2d2420d857b160e 0x8f411d88630e5a 0x21843db885f18f6 0x217441c89611166)) (q (w 0x18cc3ef87f90f76 0x40c4348827060a 0xf6c1b647b79022 0x130426e84e10a02) (w 0x18b431486b90d2e 0xa3400b86250c56 0x9241278665114e 0x1a040f181df04a2)))))) (q (q (q (q (q (w 0x130c5fc8bff0ca6 0xc1430e82570f8e 0x1dda1b6c1a70b7e 0x11cc3a943db82ee) (w 0x20e41b684c18556 0x147443487bb10ba 0x142c556436d956a 0x194e2ef88648a03)) (q (w 0x1fe412b82e304a2 0x130c34088c1060a 0x12fc2d085888d2f 0x18b431586bb031a) (w 0x13f40d2819f0156 0x2a2412882570776 0x77c2ef8865131a 0x2304385869703c6))) (q (q (w 0x20e426186810cca 0xc143fc87bb10ba 0x2ad41b684c10a3a 0x2fe21b6c8690ff2) (w 0x76c2bf46978982 0x11cc1e783d11167 0x1cb420d84b912a2 0x2ad611e823b10c6)) (q (w 0x1a5c0d384c118f5 0xdb443081e5156a 0x209c18286330f6e 0x1fe43dd885d1072) (w 0x204443481030fbe 0x95c520828886db 0x1a5e2b1814c8c67 0x95c085824f15a1)))) (q (q (q (w 0x8940a8828e8f6f 0x6940cf818282a3 0xb8c086830902a2 0x198460c87b715a2) (w 0x95c32486390cda 0x29062f28cf48f6f 0xabc06880d30305 0x19b40d384d7051e)) (q (w 0xabe12882570c92 0x30bc317819f0775 0xc1c15784bf0d76 0x1eec42e851d1482) (w 0x78c12b86490cda 0x1e5c12887b703be 0x135e0f28860855f 0xa06112828102ad))) (q (q (w 0xba23dbc10b1985 0x67c31487b7125a 0x95c0d282870506 0xb7c1428156925b) (w 0x7940a6428584ae 0x67c3db8628829b 0x30640a88309034a 0x19b43308ad105c6)) (q (w 0x54612b86490c72 0x337216fca43125d 0x15a442587b78812 0x1f7c497c55d10c6) (w 0x14d4334886297f3 0x17844d846698a66 0xb9c4958ac51833 0xe040818bf904ae))))) (q (q (q (q (w 0x186447388110f2e 0xdb40e9886910ce 0x30be46b88609843 0x30820ccc0d10331) (w 0x204408187df029a 0x8940d38b5e9843 0x330e64c8cdc98f7 0x2b1430d886318f6)) (q (w 0x33d633b892b128a 0x192431b86610501 0x11cc1c542818e26 0x197c31b8d0382ae) (w 0x1fe4140861b18f6 0x1a4105872c8503 0xb9c18587770502 0x1fe412b8cf505d2))) (q (q (w 0x892140c7970702 0x343433b8287128a 0xba2143c25705ce 0x197c4958637050a) (w 0xc1c49682250cb2 0xa1612b82870612 0xfc425c83c312a1 0x1a4425872d0816)) (q (w 0xa04142806700e6 0x1fe43dd885d1072 0x2542140c7970702 0xa1e6118285893e) (w 0x26c2183c4a31845 0xa04143c94f050e 0x6940cf8a708503 0xe2a1c0c1df03c6)))) (q (q (q (w 0x100c4a8465f96a6 0x1cc034884b0e5a 0x534140440380ce 0x2fe443487df1842) (w 0x2182140c8110206 0x1bf42f985e50cd2 0x94412b82e31182 0x8fc617492d8c32)) (q (w 0x102c431872d0bca 0x128c25c83f70812 0x95c496830b0eee 0x2d4e24f8ab2925b) (w 0xac420587530972 0x54c03483eb0e5a 0x253c4d8892d02aa 0x20e430c8cd302a2))) (q (q (w 0x1e5c43487bb10ba 0x54e43282511512 0xa8c16b838b09f9 0x248c11281a7148e) (w 0x95c33b8675128a 0x128c49441558ff2 0x43c080885b0eee 0x101c66483f087d7)) (q (w 0x19c0398c991096 0x218c1f582e902aa 0x1fe4128879704ae 0x186c143815082ab) (w 0x20e40a9886702aa 0x1e5c43487bb10ba 0x1fe443282511512 0xabc3708bcc82a7)))))))) (q (q (q (q (q (q (q (w 0x2a2443282570e1e 0x55666988690c32 0x554143c5e51361 0xb8432f815682ab) (w 0x1c4c31b8a4105fa 0x944544879704ae 0x13f2157c7f910ca 0x1fe412b865f153a)) (q (w 0x24ac49182e505fa 0xfac681863d0c7e 0x95c157861b10c6 0x21941288a8910d2) (w 0x1fe40aa88670806 0x2fe40a981e510c2 0x218414387df0f2e 0x2fe4140815303ca))) (q (q (w 0xdb408187df1022 0xc2c67f877682a7 0x95c562892b05ce 0x14cc637886282ab) (w 0xa0642f85f714c2 0x95c2b181e514a1 0x29c435d8cfc850f 0x69c0d2819f0c5a)) (q (w 0x21840f28287044a 0x192452586610bbe 0x1eec42e8839158a 0x44c34b858104ae) (w 0x177c58a42af8222 0x129c32b8365071e 0x2cc06a8a85178e 0x2a1c5ae8089122a)))) (q (q (q (w 0x186442d8a9b055e 0x57c011806710ce 0xabe2f080ff02c2 0xfae0658add0519) (w 0x534173440382be 0x18641578ac51256 0x1a5c473886910ce 0x1fe408187df02a6)) (q (w 0xa2a0a6c81104ae 0x19c11144078546 0x197e12b88d08c7f 0x29c43168cb10345) (w 0xfac0b141a3849e 0x69c51983eb80ce 0xfae1f5822491a3 0x1bf4456847b0bed))) (q (q (w 0x95c0f282e71182 0x218442d8a870cd2 0x177c2f0847b90d2 0x20443fc82af029a) (w 0x239c08187df02a6 0x53643488670c32 0x4545438a371229 0x57c0b180490236)) (q (w 0xdb40e9814c855f 0x33fc2f08a9a829b 0x95c32c892b05ce 0x24ac07f82e68cd3) (w 0xfac033866702c2 0xfae0f28257044a 0x177c43081e50cd2 0x29c2496c697034e))))) (q (q (q (q (w 0xa1c36d85270082 0x186c4f48535046a 0x584033822118f6 0x1eec42e883901fe) (w 0xfac0cf81a504ae 0x177c43081e50cd2 0x186c5af46698d2e 0x79434b866902aa)) (q (w 0x55649685df10c2 0x2a6c334c4ab12a1 0x1784543847b1846 0x21a42ef81550c0e) (w 0x7c04f415583a6 0x8fc078820d0e5a 0x2d7c0b18a93123a 0x33fc1a78b4f06a2))) (q (q (w 0x95c10f822500ce 0x177c43081e50d2e 0x1fe40a681550b7e 0x1f7c408815306da) (w 0x8fc53d401f8206 0x103c20888630e5a 0x125425c895107ee 0x23044ee86fd0502)) (q (w 0x262078c7df0cee 0x25445bf8c110822 0xa0424a84b912da 0x7c011865912ca) (w 0x3fc141816102be 0x95c07882e705c6 0x21840f2860310d2 0x5340aa85bf0bbe)))) (q (q (q (w 0x20440a9836d0ff2 0x12e200fc1030fbe 0x74c00f414d8cd2 0x2344562401f86da) (w 0x19d449589451246 0x159c12b82e30cee 0x19b407f840282ab 0x95c140c64913f6)) (q (w 0x263a141c1a70ace 0x218a23dc1631602 0x88c396823f0f6e 0x2a1c23d80670106) (w 0x159c12b82830bca 0x5540f28861034e 0x263450a828e82ab 0x196432d892b1246))) (q (q (w 0x95c0d381550507 0x1fe443282511512 0x95c497828082ab 0x186443282511512) (w 0x1a3c212428190d2 0x1ae424080b10876 0x259425f858b16ce 0x32c33388f5141a)) (q (w 0x100e07f815f0806 0x100c23dcadd0cbd 0x95c140861107d6 0x21941288a8910d2) (w 0x2c40c1428199a6 0x162c0f181df054e 0x19b41718b71179a 0x19244fd892b141a)))))) (q (q (q (q (q (w 0x95c143892f158a 0x186443282511512 0x67c0d28cd310d2 0x248c20383508163) (w 0x60e12b82e30cea 0x27f2088c1111959 0x18a435c82a7097e 0x77c08886250c56)) (q (w 0x57c065818303c6 0x1eec42e883901fe 0x32b20c1c86104a2 0x1bf42c58b6708f2) (w 0x263433a88c10dc2 0x94454488610306 0x11b451d440390ca 0x12e44318a790b96))) (q (q (w 0x2d9c2f984950a6a 0x19d446088af0dfa 0x94412b81e505c6 0xa0c14044078c32) (w 0x21941288a8904ae 0x67c20180b08503 0x5542038281034a 0x18643fc8a8910ca)) (q (w 0x74c4338cd310d2 0x94412b82828163 0x20442f28a9a82ab 0xfac430847b19fe) (w 0x94454481a702aa 0x2c457187f910ca 0x54c40887df003e 0x197a140c10306da)))) (q (q (q (w 0x33fc1a88a9b0546 0x5541f588610bca 0xb7c344415584a2 0xb8c06586b903be) (w 0x18e4370815f0c56 0x1c3c07f81110226 0x1eec41c89fb0c92 0x21840d2825104ae)) (q (w 0x289411f872c8507 0x4ca16fc0670106 0xb7c1f5c1611526 0x108c315803b03c6) (w 0x63435d84bf0b1a 0x218c2d0853f0c5e 0x1bf428085f70bea 0x23c433a88c10dc2))) (q (q (w 0x308c24a86690eee 0x179442d8283150e 0x1eec42e883910c2 0x67c0d2825104ae) (w 0x2b8c140885f02aa 0x7c4328a890162 0x2044434836d02a6 0x100e08187df0ff2)) (q (w 0x100c0f280f105c5 0x2194128886904ae 0x7c05882810ff2 0x40c3ef836d02a6) (w 0x2ab426540f19022 0x186c43189a509d6 0x217c0aa819d01e2 0x2a2443288690502))))) (q (q (q (q (w 0x7c0588ae30ff2 0xdb40a988110fbe 0x7e1b681d30206 0x7a058cc4310c5) (w 0x44c52640f18bae 0x87448183468227 0x16320a9c257042e 0x1ba425f8589090e)) (q (w 0x556314862f0c96 0x1c7a10bc5630a55 0x2eec3de421d8862 0x2c2140c3250652) (w 0x6426f84f509ee 0xc942fd40198ace 0x12fc2cf85888163 0xd3a1b6c6b9031a))) (q (q (w 0x5c53842818502 0x1c4037862a802f 0x9442eb886480df 0x100e2a0857a80e3) (w 0xb9c112803d002d 0x106c201886103ca 0x8dc11988630e5a 0x1c7c146823d0476)) (q (w 0x1a1c330866d068e 0x20e456286491256 0x188412b87bb10ba 0x100a00bc1a70ace) (w 0x8ec431872d0836 0x64146403d847a 0x77c33288a70346 0xd1c508868103c6)))) (q (q (q (w 0x217441c8861007a 0x159c31082570f76 0xe7449f4019834e 0x68e03384b9014a) (w 0x524065815f0f2d 0x248c173828d01fe 0x28cc32c865b1256 0x218c396841b0346)) (q (w 0x794508823d0476 0x159c31082570032 0x135a00bc017034e 0x95c5ff8633007a) (w 0x6412880168033 0x12e200bc1a70c42 0x218c39681a38836 0x87c119c23d0476))) (q (q (w 0x25142ec886103ca 0x12b4038871f0cd6 0x69c00b83030eee 0x7a00bc2570ace) (w 0x1c640887f900e2 0x77c315836d0ca5 0xb9417180ab03c6 0x1994460870b0516)) (q (w 0x218401e83470d02 0x95c3dd885d1072 0x640cf81a5002e 0x26a425c40198c42) (w 0x218c396841b0afa 0x1a041a3823d0476 0x640f282e31182 0x217c310825700e2))))))) (q (q (q (q (q (q (w 0x239c4138961002e 0x40c3ef801f10ce 0x87200cc8110ff2 0x44c315403d8466) (w 0x20e43448ad10156 0x2a1a089c2570f76 0x12b443185db1632 0x1ea40cb85ae843b)) (q (w 0x1e5a10fc4ad0c02 0x2b1c2a842338716 0xf2c55984750892 0x15ac10f84b9152e) (w 0x217c2eb84cb043a 0xf40ce851d002e 0x239c256856303ca 0x44c3fc825710ce))) (q (q (w 0xf40d2819f031a 0x1c4295856303ca 0xc0c17f8777095a 0x188400c82fd0602) (w 0x1eec42e882712c2 0x1f7c3fc881104ae 0x239c433801f0206 0x662228c82802f)) (q (w 0xe2a01ec10f1499 0x14aa089c28b0502 0x24ac174821d83ca 0x199c089421f84ae) (w 0x95c3cb803d043e 0xb8a01ec8e70ff2 0x2722089c25703a6 0x44a10fc34f0656)))) (q (q (q (w 0xa24333892b043a 0x1f7c47387f904ae 0x69c14382828227 0x176c42d894103a6) (w 0x85c432893d1096 0x8de12b827a843b 0x218c13dc4090af9 0x176c543428185be)) (q (w 0xd4405881d90502 0xa2c0658163069e 0x95c17186751246 0xa0601e88e70ff2) (w 0xa2c1b680cd0c55 0x632066c9230dc2 0x4440c1862b0b3e 0x21840668675131a))) (q (q (w 0xa040f281e303be 0x1eec42e8839046e 0x239c43387f904ae 0x1d4c01e821710ca) (w 0x6940cf821d03a6 0x239c3fc8113034e 0x197a066c7df007a 0x18aa089c7f9043e)) (q (w 0x77c430836d0222 0x283417181e503c6 0x32c14586671256 0x217441c80ff02be) (w 0x262088c2570f76 0x102420d84ed004e 0x76423f857d0996 0x1241a783510162))))) (q (q (q (q (w 0xa2c065816302be 0x44417286751246 0x69c0d2819f10be 0x1fe412b8113033a) (w 0x1f7c01e886511ce 0x219c066861f10c6 0x1c40788add03a6 0x7c0818811002e)) (q (w 0x2e0c20d872c802f 0x1204212403d82f2 0x12fc2c4858d0b46 0x18b40aa86b90d4a) (w 0x7940f181df0c56 0x13f44c682e30156 0x1994460870b1172 0x69c0d2819f02a6))) (q (q (w 0x95c1a38bff0d02 0x16b4063407184a2 0xf341e58bc30c02 0x2544239846b028a) (w 0xc0c3bb84ad029a 0xf43a940ab85fa 0x1c4311886308e6 0x17b43dd885d1072)) (q (w 0x1fe43ef8ab50b82 0x219454484c10156 0x1fe4408882701e2 0xf600b801f0206) (w 0xf2038c1730e59 0x5e00f80171402 0xa6c6488c4117a9 0x32da00fc1b717ba)))) (q (q (q (w 0x7ec115403d897a 0x16d443240ab9922 0x3c60ec8af0819b 0x1e5a081c5691095) (w 0x1a603380691716 0x44628684190af9 0x3192089c5c50ae1 0x238c0a9c4f70e12)) (q (w 0x219c408825710be 0x60e28a836482ab 0x85e2b483a31491 0x13aa10ec1ab1925) (w 0x87e27a81e5149e 0x8de25c841112a1 0x2e0c11b8417127d 0xa0e0bc87528503))) (q (q (w 0x68c57b872d08da 0x33b4492879685bf 0x1d4c15b86be8603 0x3fc580891100ce) (w 0x21840f283a30cf2 0x95c07788650bbe 0x2044182861d04fa 0x209c676879710b6)) (q (w 0x14c21c5c569002e 0x17540ee851109fe 0xa8c2998599182a 0x1f1c32485f70bea) (w 0x13245f489d70dfa 0xc1430e825710be 0x140400b84951022 0x15a416f88690bbe)))))) (q (q (q (q (q (w 0x212c41383010fbe 0x29e40a644038f6e 0xe8c33c8a9b094e 0x219c201886103ca) (w 0x125418087df0716 0x21a4182825705be 0x1edc42588271022 0x2f8c475440390b6)) (q (w 0x11c43a9440783ca 0x1ddc1b2841982ea 0x1096251849d093e 0x106c00c443185be) (w 0xc043ef823b0e5a 0x209c218840305be 0x24fc20c87768477 0x8ec16f8301895a))) (q (q (w 0x5d43bb423b904e 0x26445528753022e 0x25e4396816302c2 0xb7e6768797061e) (w 0x245443085df1699 0x1a465c811711ae 0x5dc3a987771222 0x9f4408825702f2)) (q (w 0xfdc676879710d2 0x209c16f87df0972 0x194c4304069802e 0x1d4c15b86851552) (w 0x554034872d1322 0x188c408825710ce 0x157425c83f710d2 0x5c41382df0fbe)))) (q (q (q (w 0x1cb2034c23b10c6 0x8de11b84730506 0x1f7c11e882700d2 0x218c413801705be) (w 0x2d843a940698476 0xa0e413817902ee 0x1f7c041838b1095 0x1e5c06d8bd102c6)) (q (w 0xc3e00b882719da 0x25942ef8b6710c9 0x130c342868310c2 0x1cb41878753056e) (w 0xc1411d88630506 0xa0e24a88271022 0x129c187ca950299 0x5e40ba872d0eee))) (q (q (w 0x1f7a1c5c4730ea6 0x1094141823d124a 0x1e5c034838b10ce 0x8ec431882719da) (w 0x3dc050406990d2 0x132c10f8c648507 0x1764369866110c2 0x21942da88b90c92)) (q (w 0x8f42ae85d702aa 0x8dc1fb87df10ce 0x204412b84b905be 0x8ec4318623002e) (w 0x1a41808069104e 0x46c3bb4069904e 0x1cb41ff8177150e 0x1e5c4c889111566))))) (q (q (q (q (w 0x2a1a0aac4b919da 0x2c842058aa51662 0x5d4224872d0eee 0x5543a9847502f2) (w 0x9f425c8a97046e 0xf6a0aacced0f2e 0x20c48a872d1972 0x24440b18a370092)) (q (w 0x33b43cb827d01b6 0x87e0aa8425150e 0x20c5ae81390145 0x5d439687770816) (w 0x2a1c10f875302f2 0x33b43cb8155084a 0x1a6413801700d2 0xb0c09cccf3069d))) (q (q (w 0xd4400b806902ab 0x2c41a7421f80d2 0x5c03480b18586 0x1e1a11bc06906a2) (w 0x21ea11dc7830b36 0x26ca16fc8e513aa 0x177c4dd43018bbe 0x15842ab88528717)) (q (w 0x15a42b3884e8807 0x289c5cb87488833 0x289c532874c884b 0x159c0d389588863) (w 0x157442944798b7e 0x61414d447b8ad2 0x120612389fa88ff 0x171a243c1b31925)))) (q (q (q (w 0x1e12260c4d3099e 0x31c2269c76d0b72 0x4445544d78242 0x47c3dc44df8016) (w 0x62423f44ed8246 0x1406515888888ff 0x27ea288cb9d18c9 0x219a28ac5bd04a2)) (q (w 0xc7424540cd819a 0x14d4429452b863e 0x227c09f454190a2 0x2c00886fa8aa3) (w 0x16dc3ce45a3801e 0x45c0ad45ad8f4a 0x2c00886f882b7 0x83c4f845af801e))) (q (q (w 0x6745a145c58af2 0x17ee0f28af88bab 0x3c00885bd0dd5 0x1e32312cba50016) (w 0x207a316c7a30b7a 0x18ce40b881b19d2 0x194e43985b90ff5 0x1da21a2c3450f41)) (q (w 0x1e143d2865b8202 0x225a32fc81f112e 0x1cf2333c8090b72 0x235c3d0466b847e) (w 0x206a341c78f0f4e 0x8fc395468597e6 0xc543de469790a6 0x1aee036872c8d4b))))))))) (q (q (q (q (q (q (q (q (w 0x1afe40185b9111d 0x1efa374c2bd19a1 0x1c26008800f0016 0x20443bb8bc910c1) (w 0x251a38fc85b10d2 0x95c40847bb9552 0x50c22680c68f8f 0x17944ef40c7827a)) (q (w 0xebc0c58b78827b 0x288c55e837901ca 0xebe1e2857a8287 0x1034226cb131276) (w 0xd341918cbe881b 0x163c46543498692 0x177c55e83791812 0x394076818a8b1f))) (q (q (w 0x1f4c3dd8cd090bb 0x16d42db887e8f77 0x197e32f88889157 0xf2460c5bb1125) (w 0x1104516403d8b76 0x234655e8379012a 0x138c04f804d0a61 0x15c0f785450af2)) (q (w 0x104c5334057801e 0x61400885450af6 0x6ec088899300ae 0x2aa44464057857a) (w 0xde45bc41ef9122 0x20840f2888a8827 0x140401e888e89c7 0x225c44988811112)))) (q (q (q (w 0x6ec4c0403d903e 0x65c24345459696 0x1e260658788890f 0x22ae45588c11101) (w 0x326a0f7c1ef111d 0xb0c1a581970366 0x239645c89fe9183 0x10365f5840d11a1)) (q (w 0x233a468c4f711c9 0x143c4f848cf86f2 0x2545f5450f832a 0x50e217814291eb) (w 0x240e0158453153d 0x1e12288c5110ae5 0x1ad2488c73b02d2 0xd04444865f0ac6))) (q (q (w 0x14462ae85108cbf 0x324a0a9c5b702a5 0x309235acae912aa 0x2496446888519ca) (w 0x7da496c5350e19 0x25cc23f41f793ea 0xce40af8163022e 0x1d40e1433988ee)) (q (w 0x11fc0dd8c1688ef 0x24be0738b3488ff 0x13ba49ec8a31599 0x2ddc4c044ef8b2a) (w 0x153a2cac0490132 0x4ca4a0c00913a2 0xe6401c49558092 0x1ea201cc09f0146))))) (q (q (q (q (w 0xe6607082950316 0x1e1444988f910e5 0x58a47cc81f112e 0x1656075815f0b2a) (w 0x45c66c8059018d 0x16614a83990f52 0x25041cccbef02c5 0x3840c8495981d6)) (q (w 0x1cec036885681c3 0xb46168873892c3 0x301415082f702c9 0x7401b42f78376) (w 0x25e60758cd6806f 0x193204ec2130139 0x5f4521464d81ba 0xb9612b82e482fb))) (q (q (w 0xba2173c25705cd 0x95c17142e984ae 0x23c612b88f085c7 0xeea475c25711d5) (w 0x12c43e443bb8b7a 0x26363118cf68f93 0x7e24c7c2571745 0x16f427e41f98172)) (q (w 0x264e30f8c6c89fb 0x2b2a203c257080d 0x5fc32849a58682 0x194612b88d682ff) (w 0x1a8233cc2570cf1 0x6041c046a186ae 0x11e619e84788703 0x2b42070c0e701c1)))) (q (q (q (w 0xbac13748d784ae 0xbae2b4892084df 0x29c2490c25714b9 0x95c2a449a98302) (w 0x1b562b086d48a93 0x1a0a2c3c4b10b0d 0x16dc492468380fa 0x144630c8510924b)) (q (w 0x2bba1b6c5b506d9 0x95c27e49c98ab2 0x264e2ac899289fb 0x17ea4e8c4b118e9) (w 0x1b7c49045fb84ae 0x275615e87bc9243 0x57c17b81291301 0x21f217bc0eb04fe))) (q (q (w 0x2c72492c88f124a 0x67414c49d796ea 0x1aee35d884a8533 0x2aaa4fac2bd1911) (w 0x58c4ac8bef0586 0x25cc4c0495981d6 0x57c0b180491556 0x14b427949fd81d6)) (q (w 0x86426e4095812a 0x101a10cc4bd0a4a 0x86445c44078616 0x264c36988a713c2) (w 0x11fa10cc55d0a6a 0x13dc10c49ff9556 0x284612382fa9403 0x13dc10c85e710c1)))))) (q (q (q (q (q (w 0x1cb442f8863047e 0x334434886710ca 0x13a414a863a8433 0x146c164841d09d6) (w 0xd441618cdb130e 0x17a410c85e70996 0x63a10ccb11150a 0x2a5c23a84491642)) (q (w 0x218c50088608c77 0xefa500c86910be 0x95c5544a15943e 0x3345008a1f8d0a) (w 0xf445283510546 0x289643482190426 0xf9c4a0813302c1 0x247410485310762))) (q (q (w 0xb2420e8555069e 0xb0c5888a85130e 0x132410c8a250272 0x4e61a882c30426) (w 0xf45008a1f0cd5 0x84c4528863019a 0x10763e380ee87cf 0x86409c85e507cd)) (q (w 0x4e643283510546 0xb0c0af82950f51 0xf9c095891487cf 0x17ac1a88b4d1432) (w 0x126c07743e78996 0x1552335c30b0aab 0x33cc3bb855d04ae 0x219c431881110b6)))) (q (q (q (w 0xb0c1a782fd10d2 0xf9c2f28a0186a2 0x4e643282190272 0x27545ad86a50699) (w 0x1e1a10ccb3f191a 0x126c3b743e78212 0x11dc50d46a59026 0x280610c8a0093ab)) (q (w 0x21924eac92f13a9 0x4e44ea8a019402 0x275602480988273 0x40a4edc9db0591) (w 0x126c164841d0812 0x216c6798777130e 0x219417e886910ce 0x4e410c8b11191a))) (q (q (w 0x11042494103869e 0x12740b0804d083b 0x286e49a8a790256 0x4ac0b0804d0925) (w 0x11d42208193143f 0x289e24e8a78944b 0x28ae2bf839b0591 0x1072516caa910d1)) (q (w 0xf7c095849d0742 0x215c388841d94f2 0x185c34e8a2d12c2 0x10241fb8a1b04ae) (w 0x2d341cc49619456 0x1a7420e4a3381ce 0x185c37582d110aa 0x10241fb80cd12c2))))) (q (q (q (q (w 0x10765158a1b04ae 0x10724b0c5e515d5 0x102451989610836 0x1ef41a7820f1456) (w 0x28641a882a3057a 0x323458882190206 0x331a081c2130272 0x1e9209cc8e51552)) (q (w 0x179c4ef441d82da 0x277e0b6871892c3 0x1e9c39e81690f0d 0x28ce16187bc9437) (w 0x1e1a51dcab90e81 0x1e02520c7a702ce 0x3342521c7a102ce 0x251a523c317062a))) (q (q (w 0x28b2524c317062a 0x29043b14a2d8546 0xd045168350949b 0xc8c6684a2d8206) (w 0x29463c28a4f9646 0x28b64328a2d10cd 0x28b252ecb531321 0x4f61098a01027a)) (q (w 0x1d92500c1670ce5 0x1d0438d8c9502e6 0x277a516cc8d0206 0x40c4efca3b02ce) (w 0x83c515841b145a 0x26241a88a331646 0x2bda081c13d069e 0x106c4ed413d88da)))) (q (q (q (w 0x40e588810293b7 0x324c00580110691 0x2d64081432d865a 0x58c4ea815e8207) (w 0x40c058835093ab 0x2a1415a82c88163 0xad61fc86508207 0x194605885e31021)) (q (w 0x216c54d849b1795 0x204443085e10eee 0x4245e54a2b90d2 0xc9c5158862945b) (w 0x178c16189890f7a 0x28ae058834f06a2 0x28aa519ca5b1575 0x274a515c0b10bbe))) (q (q (w 0x177c5428c870aa6 0xb145158c8d0162 0x317a2a9c34f06a2 0x2c0078011030a) (w 0x2a6c2a4400b99b2 0x2c591886103ca 0x17845a482c90812 0x177c64682fd0aa6)) (q (w 0xaf432880b11456 0x2e1a78351058a 0x1a741ef83a310c1 0x102433b884b0d76) (w 0xb2442d871f07ee 0x2d244ed8b230bc2 0xb1400588e30f7a 0x178c2ef8351057a))))))) (q (q (q (q (q (q (w 0x2e0588a2b191a 0x177c00587b715d5 0x2c42eb80b11456 0x6745be85168017) (w 0x9542cd8535097a 0x1fb43f387ef0fca 0x3e3f587e90176 0x2c64c986d70bf9)) (q (w 0x217c29a84bd13f1 0x21a4432886310c2 0x214a12ac2df19a6 0x145e44d887d0aca) (w 0x12f429a86cb1325 0x154e434886510be 0x194647281391989 0x2cba35dc59b0ec5))) (q (q (w 0x1b2e3808315062e 0x8ea0d8c1b113a5 0x31142fb85f30936 0x1564431423b8be6) (w 0x7be32881ee8daf 0x217c3e380cd0dae 0xd44151821910ce 0x1c7e660822a8daf)) (q (w 0xb0c36b8ce1036e 0x2c10c870106a2 0xcbe365832e8daf 0xcbc365c9890f65) (w 0x2c3c380432f991a 0x1b5c1978b3f069e 0x156446846d78016 0x1f9e2ef82de8fcb)))) (q (q (q (w 0x15ba1fec3fd0d21 0x277417e8a610cde 0x1bbc37a834f12ca 0x19be27b85350b9a) (w 0x1f1e36b85e30f8d 0x1fa65cd85e119cd 0x207c44487850a6a 0x5560aa83508fdf)) (q (w 0x177c3f787e510bd 0x1f1c47188b90dfa 0xd4415186d70bc6 0x225c3f288828fdf) (w 0xa8c3e388e30fde 0x24bc01c47c786a2 0xd3c39b820d0102 0x1d743c08a4302e6))) (q (q (w 0xaf416187c70b5e 0x1b5c2f1870106a2 0x30ea01cc1550016 0x5560db834f1922) (w 0x5543f38b110071 0x2c2f187010bbe 0x321c0d840398dae 0x32cc3e3c34b1452)) (q (w 0x6c40ea80aa8fcf 0x2c8c3f341b193e2 0x2c2f187010362 0xe636b80390bbe) (w 0xe42f181550e01 0xe636b85df0016 0xd2c3e383270361 0xd2e2ef85e30e02))))) (q (q (q (q (w 0x1cea36bca430eb9 0x6c1ae47c782e6 0x17c1a0401b89ba 0x17cc37e88b906bb) (w 0x1f4c3468cdf0a6a 0xbf418b82c30b5e 0xe44c4834f06a2 0x3a3f3c8ab12c2)) (q (w 0x2692007c8ab160a 0x2ec00787ef80be 0x1cea007c0390fce 0x4b45ba47e782da) (w 0x58c0af827f1806 0x3a44dc03901d6 0x327a007c5e30bce 0xa7c19d81b5010e))) (q (q (w 0x3ac4bc805f04b2 0x58c049889a8677 0x3e007803901d6 0x3e00789a506a1) (w 0x337c2e484f7122d 0x1bb459f88ab0b5e 0x22ac16f800f1172 0xd4416182bd0546)) (q (w 0x3c523834e801f 0x179c2f183510586 0x172602f89ae801f 0x3c16f803903de) (w 0x226e1a882a31156 0x264c0e3804302fd 0x277426e85230a4a 0x1bd413288a713c2)))) (q (q (q (w 0x7f431982270dda 0x13dc29a84bd1406 0x206440b8b290b36 0x208440e881b102a) (w 0x7bc45582df04ae 0x3c16f889b0426 0xb0c15e82a31156 0x168449b422786a2)) (q (w 0x2e6c2f983b9087e 0x2c8c3c243b98616 0x1f3c27d84f90772 0x12f429a8879108e) (w 0x1b6c4c786fd03fa 0x33ec26e43b993d2 0x1b6c29281dd0772 0x27a429a84bd0d86))) (q (q (w 0x207c444803d19a2 0x224c44b888f1102 0xd4415e82c3044e 0xf600782df1156) (w 0x89e2fb85e10d49 0x2e6c24d85e110d5 0xfee1fd83fc8773 0xd3c17e8327044d)) (q (w 0xaf45948535007a 0x89e00783510586 0x89c38188af0b99 0x89e27b83510546) (w 0x89c1fec2570fc9 0x2062113c3510546 0xa8c007822707fa 0xff4410422786a2)))))) (q (q (q (q (q (w 0xd44151800f044e 0xd3c1938916844f 0x1bf41dc877d07fb 0x21ec12b85351172) (w 0xb7c1138883102e 0xb0c15e803d001e 0x107c630422786a2 0x10fe4788b91048e)) (q (w 0x1a9c2f0886b0936 0xee438386fd0c72 0xd3c48b83270efa 0x220c40b887b0a6a) (w 0x3c26382270b6e 0xd4416182bd007a 0x4242908548844f 0xc2c2f0886f0936))) (q (q (w 0x22e437e88851122 0xee612b8ac50d52 0x16dc1dc8b230f01 0x89c43e881b0b5e) (w 0xb7c1a882bd0586 0x1e12113c03d001e 0x2c8c66843b98fd2 0x1fa61a882bd0586)) (q (w 0x1784673843f10e5 0x1bf431c86a706a2 0x207c3c283b90e0e 0x225c44788890a6a) (w 0x131c01e82270fd2 0x59c3b1403d801e 0x107c14a8a68844f 0x7b42a38b390456)))) (q (q (q (w 0x245c435859b0773 0x132443f88170efa 0xbf43528b66887f 0x1bbc4b2834f0bca) (w 0xa8c40e859b0c66 0x125407745479156 0x151c12b81ee8c67 0x22ac1a882a3007a)) (q (w 0xaf421f4547801e 0xee4437443f8586 0x339440d87810b5e 0x145c2f2843f0ab2) (w 0x3c01c8547114a 0xd4416182bd007a 0x95c09c43b98992 0x220c41088950ab2))) (q (q (w 0x3c45583b91122 0xf42ef83510546 0x65e0cb821c8273 0x194210ecb231651) (w 0x4e4455821d04ae 0xb0c15e82a3001e 0x15641fe421d86a2 0xd4415e82c3043a)) (q (w 0x2c8c2d7421d8272 0x8741a882bd0586 0x4e601e85df0272 0xf410ec5e511f1) (w 0x22e437e86490c72 0x15644558ac50d52 0x207c12b888f1102 0x4e43f48139001e))))) (q (q (q (q (w 0x1e52007c03d0bbe 0x1e7c1a2871b0daa 0x4e63f780ba807b 0x121a15ac23f0569) (w 0xfe434143b98586 0x1e7c1a2871b0f2a 0x126c51643fd984e 0x1e3c3cf87650f32)) (q (w 0x1d7c0b38782887f 0x1d942aa87988a2f 0xf22a3c7a70f46 0x1e843d387a30b6a) (w 0x2cfc3dd403d93be 0xe44b0813906ba 0xd4416182bd0546 0x24f409385ea8273))) (q (q (w 0x2d34075815f0b2a 0x132c209803c8aab 0x19462088454807b 0x2474341c20d1466) (w 0x1a9616182c5069e 0xf236ac1d30a91 0xb1400785550d4a 0x1c0401c83510b92)) (q (w 0x83455d403d8272 0x1eec1a786510fd3 0x1654041847b130e 0xa8c5a680eb02c6) (w 0x172416182c5057a 0x179409c870106a2 0x1fbe01e8039001e 0xde440aca0508a9)))) (q (q (q (w 0x1d94185854690f7 0x277c2a3c7a70f1e 0x21ec23d489b8bca 0x2ca4335870890f7) (w 0xd3a335c5a3128e 0xb1415e866b0d06 0x89c3c346838586 0x151c44d8683044f)) (q (w 0xf42f287ef10f6 0xb1409c87010b92 0xf6007803906a2 0x2c7209cc43f0f41) (w 0xbce024800905e6 0x97422b84e718c1 0xbcc4c084330a9e 0x3ac0af81630092))) (q (q (w 0x13c414a858e85e7 0x4e221fc3790286 0x17843528a1b13be 0x1c041a882c505e6) (w 0xf409cc5df0bc6 0x247201ec00f0072 0xd3c11582ef0412 0x3c01e81b706a2)) (q (w 0x2602273ccdb007b 0x3ac65c815f022e 0x32a42454547969a 0xaf43dd45c9992a) (w 0xc8c19646838546 0xcb659183b9069a 0x337c2da855d1179 0xa8c15e89470b5e)))))))) (q (q (q (q (q (q (w 0x151c1a08b23065a 0xf400780390772 0xa82196c4e70e02 0x6ec1bf8c7909de) (w 0x45c0b18981163a 0x3ac4fe8cb902be 0x1a961fe87a089df 0x146c642835f1625)) (q (w 0x10fe2ef8143087e 0xc8c1a48a130535 0x163c1a680ed01ca 0x2c8c6468143087e) (w 0xe8c0e988ac8287 0x1b743848535021e 0x2ca42d787d30d1a 0x50c1a882bd0bc2))) (q (q (w 0x13bc6468b230b92 0x139c380832d0bbe 0xf601e800f0072 0x33820a1c2c3003d) (w 0xcb60db81430e3e 0x5521a4c03d001e 0xd2421fc4c50bc6 0x3c01e814319c2)) (q (w 0xd3c6468a46807b 0x131632884b88693 0x29440808bcb092a 0x1cc15a873b069e) (w 0x222420987a510ae 0x1fb444784cb0aaa 0x225c1a4881f0772 0x139e5a685948203)))) (q (q (q (w 0x1cec1628761083a 0xe4007834906a2 0x1fa448e441d807a 0x151c5888651130e) (w 0x1d8228dc3b913fa 0x1e943c2816708c6 0xe4007834f0a36 0x10741a78a4f007a)) (q (w 0xd241dc81010bca 0x40601e800f0072 0x10764fe84ef05e5 0xe400781390201) (w 0xf41a78c8d149e 0x10fc007832d007b 0xf40db81430f52 0xd743dd400f801e))) (q (q (w 0xf64fe82a3057a 0xd3457483151425 0x1b7c01e80c90d06 0x179c6468b3f065e) (w 0x2efa01ec00f0072 0x18cc58b4101857a 0x1d943d187a70616 0x196c44341398f1e)) (q (w 0x12e2196c783103a 0xd3c20d82fd0c66 0x118c380832d13be 0x32409c86490c72) (w 0x9bc574432d92b2 0x2e1c33582bd069a 0xcb42f289870a32 0x3c0648c8d1156))))) (q (q (q (q (w 0x89c01e803912b2 0x118c00780c90272 0x89e01c803d12b2 0x12e428c8b51095d) (w 0x1794204898708b2 0x1b7c2b38569109e 0xe40078c8d044e 0x1ad2113c03d0e02)) (q (w 0x1eea137c34d0646 0xaf415189590192 0x2c8c01c803d04de 0x159c0078c8d044e) (w 0x2c8c13782bd122e 0xf43808c8d044e 0x95c10e865e807b 0x1ba41a8421d903e))) (q (q (w 0x18e410e82279646 0x1c4c32486fd0d5e 0x207c4ac8257131e 0x224c2b38c8d0692) (w 0x22ac01e88810fda 0xde43da403d8072 0xde420488f4843b 0x1ed2137c4cb15d6)) (q (w 0x2561bc8409012a 0xbda196c49b18c5 0x153a17bc5e70996 0x1554273854500ae) (w 0x58c162804905ee 0x230407589fd02be 0x122c2318a0080af 0x230459f8cab0b46)))) (q (q (q (w 0x4e423189de86bb 0x247209cc0c906ba 0xd4455d857b0422 0x4461a781110836) (w 0x9bc04a89df0f29 0x118c08881390ad2 0xf402b88c106ba 0x2c5a04ac00f0072)) (q (w 0xbf424041398946 0x2aa2108c34d053a 0x55c06582110546 0x43c2da87130c6e) (w 0x84409c87088423 0x40459485c90192 0x11644d541399646 0x15a436e83790812))) (q (q (w 0x33641bb8cc30272 0x336c08089470fa6 0x15c46080951646 0x25601c800f007a) (w 0x127424f8b4906c9 0x118c08889108273 0x89c00780390692 0x32405d80950f4a)) (q (w 0xe401e88c100ae 0x14242a4403d801e 0x1e642db830b03ca 0x1e743b287a70f3e) (w 0x255202bc6df0f1e 0x57c0b189410bc2 0x277c02b409581d6 0x15ec107891c80af)))))) (q (q (q (q (w 0x8461a7841b06a2 0x1784380846300ae 0x178c2ef8c8d012a 0x15e01c803d001e) (w 0x15c3d282111221 0xf42f18039012a 0x1b5202bc00f191a 0x794075815f01fe)) (q (w 0x79408786d4812b 0x8442f087088423 0x245c2db80950b92 0x4045948cd10d1a) (w 0x1b7c64680571646 0xf42ef85e30e02 0x40d440578072 0x60432382530c9e))) (q (q (w 0x13342688c4a8003 0x81413281c70002 0x23ac2fd82e7044a 0x24ac525894503ca) (w 0x3012000c63d0c82 0x124591898119b2 0x58c15e82f3022a 0x143c07589fd02be)) (q (w 0x5cc38d40958bbe 0x6064ef87650e82 0x177c28784630222 0x43c2b180008223) (w 0x7940e982e68003 0x17541f141a9821e 0x19dc4a2869d044a 0x103436e83a30352)))) (q (q (w 0x43c00081570196 0x1c242b181e51986 0x2ca42e48cd90d1a 0x3240888b230202) (w 0x143c2f08701012a 0x177c02b84d50bc6 0xe413e803d0b02 0x2cfc1974001801e)) (w 0x1ec0010426 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,76171477090077543018528862),(2,14499438098204019736582),(5,74961296891865898507026479),(7,76171477301752223667060830),(8,98967590600851),(9,657604719695413264),(11,14362820790),(12,16175046864),(13,3991994022093162792976896163989088157567615047),(15,127005942538415),(16,109413823348873),(22,128106460790951),(23,12885680192),(25,6789163014883785252999),(26,954875282531164297),(27,114910240563337),(28,76171477184658633355427934),(30,76171477090079742645764190),(44,185597557002280685997925188356216125665399132344434822),(46,6936754980772325261457),(47,118209916428351),(48,15680227917992938782762),(52,14362869946),(55,122406174417886809864421391),(56,117657408086041),(62,10603716638),(63,932325396946477086),(78,1080969473349263407),(85,1053944579131539622),(88,4464634545524142039088),(90,87421241958547),(93,95663820357678),(99,56826155056903920744022156),(102,136355683942519),(112,824253850236149898),(119,309521584070634995852744572988),(120,1040455771153162409),(128,106115154485405),(129,74962034874235885373218968),(137,7464243683368268650762276337819696),(151,113812742332555),(152,837756402579759239),(155,869295344068010120),(156,132506655105243),(158,16175038617),(161,1040437629077020841),(162,112712559599764),(166,16711811229),(168,95792390601553408898453790999291722044790856873164831),(169,21270102383928393957570216545164329007),(170,8634116664125348569263),(173,716158662482206859),(174,13688060629973163999288),(189,80273610948643),(190,1819518574713471015),(191,247605539200129040543652315146),(192,86871888822416),(193,1085495617529675945),(194,91819019944070),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(203,8929061902373466005673),(204,117570471175457090184601610),(205,194621209362531),(209,16175038609),(216,623996742093032377855119843500),(222,69823804979453883109982342),(223,316949224417054775087435759672),(224,14027448473),(225,120407194714251),(230,139104932995265),(233,1581117),(237,1049453072588349580),(243,968375087236792467),(244,1040432681274720431),(245,4929100957977402469016370397888576),(247,2810231495336859307078945888352322437985583160),(249,133601266843678),(251,837765199746654367),(252,6936818040514165268627),(253,1053944578930204810),(261,16711393425),(267,109411771653779054783848495),(268,117660697714871),(270,1085494518219399370),(271,14362820765),(281,963870386419859479),(283,16980295866),(285,63143441566232495411131400889119375420),(288,153824246902122092289668271055942659096593),(298,41875590804630883204608619995457880106),(299,516155),(303,12550848575),(304,1089973376486105234),(312,86869069873182),(315,127558852501670),(316,66498742214450520209424524),(317,16175136975),(319,118210050646163),(320,16980582545),(321,7674534668429021003916),(322,16711917787),(323,316948317316762585062955171887),(332,828762948696719399),(343,963857741969014879),(346,309519165923708230582120095758),(348,316948317316753594907674402878),(349,2028399433919380983149711151349784),(351,12416393279),(356,1117010369292337304),(357,102814941413406),(360,8929151952371149299727),(367,131957100691567),(369,1414163272303001642),(370,1414163272303001626),(371,1414163272302936090),(372,1414162721943142426),(373,1906744597028558015456429025345550),(374,788217355763310608),(376,6936818046562083356826),(377,41875712506515238102450342695869341852),(379,8929264581399396409503),(380,842269348727054478),(384,1094506661450473502),(387,136903896195229),(390,123617277192009961460531234),(391,136903426023569),(406,114852565094406981922807837),(407,869295344939941934),(410,10603733055),(411,1089999768255258822),(412,8965946382770263793802),(413,7932942225442484772927),(416,10603716655),(418,8855148803289835233310),(421,5111781311830842403617337173065774),(432,1135028616763613340),(438,549957784193497929607120731413282958934050),(439,1468229558448218118),(442,1085481323139809415),(448,247607957310063223079140941863),(449,16175169617),(450,126458200121478),(453,1094487969752801310),(456,1049465171377447046),(457,136905372786896),(460,599232499111764944048666886290),(463,6752296548333794738314),(469,986403780873633931),(471,132505111470283),(476,8929264569304701395113),(477,11437499272096421175334),(479,114852565094406983399596124),(480,70730204160228680669446282),(489,16711688361),(492,127008760471591),(493,117658213687313),(499,9297861642867312123931),(501,8043618173089699971210),(509,122407908650548009959440401),(510,41875550224947931325540235127925628958),(513,131955220668523),(515,309517350763951759375514943502),(521,9150666051479267893455),(524,126457662529583),(526,5111781311830805514644884144185503),(530,1116992773347090489),(531,1522279351851835410),(534,20771479611374824904953459660200058906),(536,1116998270905163831),(538,132505983910093),(545,133055739748507),(549,136355885326525),(550,72846414748459278966325455),(554,1761484),(557,12214722614),(558,4361238061868040971532107659731082),(562,16711868620),(563,127005875364010),(571,120407194738827),(572,38689426680315922522431502),(573,131955220668463),(574,8523364137141049614495),(575,8523224525001234464906),(579,8929264565456276480169),(581,810742502202261534),(594,74962293083605374617436312),(607,194620672491619),(608,1693423836756623461),(609,11806479192865622130736),(610,14765711505),(611,15705358563),(612,16242229475),(613,16242262243),(617,1116992773615968284),(619,963873135131844742),(623,810742502202146832),(625,9298212957725321977899),(627,599232802413144519728805699728),(630,8080601732130087682126),(638,11437499272096421175318),(639,14832722120),(640,9150639005139001606187),(643,13282196222757367775272),(644,711654509138894875),(647,1135039612953878697),(648,500916415749506919409726149589796422803490),(649,1135044011470176425),(650,316947410733078338533331492890),(651,1089956881932107807),(656,517286689427102108695301729244003095109658),(661,6973711525362110013470),(667,153825742750172195952898288667683769876514),(670,2535581007851665260734022372622370),(672,8855491110951476633678),(676,316948317427443049505212416026),(677,1139547061341700269),(679,100616455315603),(680,941338644119191692),(681,41875590779866033767957859824010919978),(707,21270102388880153671922322583323131918),(714,69823399006950929938382982),(721,810742502202245148),(724,11745443855),(725,1035948325181448397),(726,1117019162029252638),(727,1080962878159519856),(728,6899906541816393212043),(729,121506236194840),(737,940873120095347696467414843449),(738,1135039612953886909),(743,16980353239),(766,1693419988130340967),(779,15643415500136571977790),(786,8929043885775195013239),(787,8486466158039661658246),(788,14315123789751604543522),(789,14942159955973048975366),(790,1089971175985963038),(791,15089887040847405711394),(792,14832853192),(794,55500015417953798553689371923616022542),(796,3547451),(797,5030582340006666897498111225249926),(799,91279175645139630714904614),(801,932341340804661275),(802,3547423),(804,15938563405315924803646),(805,3187043),(806,968361341193633816),(808,14430118033),(809,1117012566570098778),(810,163425616307353245215308726278),(811,14228791503),(814,11179303434298860486718),(816,3547439),(817,968374535870169230),(818,3383607),(819,1135043457754038391),(820,16711917725),(822,3547447),(823,32070221856261947028947590468411908152),(824,2744635),(825,810742502202212376),(828,232760536037143348928926007322),(829,118208171458695),(831,80273610948675),(834,8855274904080005603375),(835,3547457),(836,2596440616365613470552250971996182),(837,2028448957264014187361744988487686),(838,1053941280395296874),(839,3318099),(840,14942313105852063088706),(841,15052993570294320398402),(843,8855364976073895190575),(844,3023183),(846,3481935),(847,3514703),(848,30226650790620134361333778),(849,80273610948709),(850,5111761502068839273137235732848670),(851,3383643),(852,3416411),(855,3514715),(857,711649014735487006),(859,1035908187906162790),(861,9297843626821280489496),(862,968389379277111431),(863,1117024661198004336),(864,3449191),(865,3481959),(866,2941275),(868,113260301639771),(869,106114617540776),(870,32644945066125572801159182),(871,15906381997),(875,1080950782457741424),(876,3023169),(877,3481963),(878,927840490828922958),(880,3449203),(885,1089951383434608754),(888,932356186829086879),(889,118209782210714),(892,1080944184179867760),(893,702641815480746012),(895,21270183525946209141573162417326088221),(896,102266259095598),(900,981883686357368922),(901,3383667),(902,2596457949944826978045973163114558),(903,15495841547546895564862),(904,1116972981198831736),(905,15790989452726248390718),(906,1053922586415644778),(911,133056142106790),(912,14832820381),(930,684627416971264024),(931,981870484633411611),(948,94905289007684416478355482),(964,118203070603287),(973,75264524642109965081100456),(980,9150666051479267508390),(981,106115422945461),(983,136355080093864),(985,98967791960232),(987,1974479),(988,927821796849270862),(990,117659825176744),(991,981864992377716826),(992,91819892457607),(993,114363102478407),(995,1116971880478384153),(996,12322906976431257542726),(998,623996742093032377856596467912),(1000,623996742093032377856596476104),(1001,1135006073687965820),(1009,16980123805),(1010,316949224417041257691215282232),(1011,1116971880478400537),(1034,14430101702),(1070,1022435325195247754),(1100,864786795631353905),(1102,13208400242012188368963),(1103,1810641),(1104,118208171581587),(1105,7932924197847889485967),(1107,3383655),(1108,113813212225695),(1109,136355684073591),(1111,3449209),(1112,133606435250377),(1113,8892393607399474339980),(1114,8633787863964255625246),(1115,1085495068377874637),(1116,15237587130514961842238),(1117,14056995511447355031608),(1118,316949224417054772338388090936),(1119,4464634545523806453830),(1120,1089998116370178217),(1121,118208171548814),(1122,16980246728),(1123,4464634545523806421054),(1124,132505110683753),(1125,9150666051479267770566),(1126,14228791499),(1127,1040449725651345550),(1129,1058448728514674830),(1130,747749032988717620942231429162),(1131,316948317427443048954852622362),(1132,8670739917045080899614),(1133,100617260548135),(1134,16175136980),(1135,105565331374143),(1136,102266795728959),(1138,316949224417027747442088984632),(1139,136353804632183),(1140,136354878374007),(1141,11142315338119512449038),(1142,102266258858047),(1143,932354533937168400),(1144,11585118278274758623261),(1145,936862535705477259),(1147,1135043461982617785),(1149,14020088512500382261301),(1150,8486326530506415587462),(1151,21270183533376267413464179905292337200),(1152,37783396483988588098682928),(1153,13826056343),(1154,1139543211507310793),(1155,132506990739663),(1156,1040449725315334286),(1157,1044962122311065775),(1158,113811198918815),(1159,118208171557017),(1161,113811198828698),(1162,117657543196806),(1163,1035926881885814886),(1164,968389382498336903),(1165,819734300642762777),(1166,9298010295746184970396),(1167,6973580914923319853086),(1168,747786514375139103323181146126),(1169,3449143),(1170,7505115550093248009750285254524978),(1171,12215107647),(1172,16712081628),(1174,21270183525948022714842090940706553918),(1175,100615985438855),(1176,1134987379708313724),(1177,864771402066083904),(1178,837749804301860922),(1180,121510733422799),(1181,1040449725382910154),(1182,968374535870103697),(1183,16980353224),(1185,1139528363737342043),(1186,3481903),(1187,1089970077414260850),(1188,8486326528306385674374),(1189,8043708243432174247961),(1190,981870490875461722),(1191,117661569892447),(1192,2040012),(1193,7932924197847889428614),(1195,819735405792378934),(1196,599232500181721142918775160991),(1197,927837191353917486),(1198,968374537145409671),(1199,16980123821),(1201,1040432131183337622),(1202,3416445),(1203,121510733381832),(1204,113812004135051),(1205,819739253143093302),(1206,12215066743),(1207,1116992773750186014),(1208,1080977170870689822),(1209,101167351849095),(1210,96217939001483),(1211,105565666492480),(1212,968374537145278527),(1213,102815008759955),(1214,101716571013289),(1215,7084265876919165763648),(1216,824241204979908742),(1217,842260551895662682),(1218,105565331505215),(1219,138553096478876),(1220,1581237),(1221,1117025761380720704),(1222,13577312602188029632529),(1224,14765203601),(1226,120410952949907),(1227,3383631),(1228,1134993976173994014),(1229,136352327803005),(1230,136353804197953),(1231,1135022013384884302),(1232,136352327802993),(1233,16175038669),(1235,932356186829086859),(1236,2028404386284037923462673126735878),(1237,954877484105007302),(1238,14698602704),(1240,119861130018911),(1241,1080992564033478686),(1242,1044962120432017583),(1243,1040432130981970062),(1244,1035941174596984862),(1245,1053955573106466846),(1246,1134992872366907451),(1247,927847088032440384),(1248,105564794503231),(1249,1117012564959494239),(1250,886401642488316187993707167782),(1251,1117005967889727583),(1252,13208413754460270772294),(1253,8929278060856559296542),(1254,102816082436235),(1255,113812004266123),(1256,12765628834750780792858),(1257,1117025214578606248),(1258,7600842272124739649670),(1259,8929206034601488801927),(1260,16174940361),(1262,3481969),(1265,37783396492999086157127754),(1266,309521583996834513707028054072),(1267,1040445877024710791),(1268,128150749096656005726191675),(1269,1116994424628682904),(1270,7084391984856363483200),(1271,120409073901718),(1272,1135039612953886892),(1273,9298244509315087302825),(1274,139101174423733),(1275,9187532497135450030186),(1277,316948317427443049505212481562),(1278,118209849516191),(1279,1040432681274564746),(1282,13893214406),(1283,1094477526070509718),(1284,111225898279992691517685777),(1285,9298275992726473170974),(1286,3416435),(1287,3088755),(1288,846779545692618803),(1289,98968060395688),(1290,309521584070648513798452412464),(1291,100615985512595),(1292,120408805466259),(1294,120407194837134),(1295,990912328638914699),(1296,111830250545372059864285234),(1297,1040449725516931207),(1298,41210530541727617545370098768387653766),(1299,132505984000209),(1303,936836143399403659),(1304,94906986144187786790887450),(1305,936841091671531660),(1306,3121467),(1307,113810125013127),(1308,113643749955258445749608504),(1310,7084261359569871495198),(1311,111829992263922432835280951),(1312,1134993977985957913),(1314,103915594293390),(1315,9150454359204419666040),(1316,8929093430319905046642),(1317,3416427),(1318,1134993977986187388),(1321,10671538203),(1322,9298248997517256466510),(1323,932332543839166510),(1324,1094492920239800467),(1326,14698094737),(1327,13872496541113814605880),(1328,14020088508102268911676),(1329,1116998273120706712),(1332,968389382498779286),(1333,7084252354570109820987),(1334,14430118095),(1335,14832853207),(1337,1117012568180719711),(1338,8043708237934213775455),(1339,96217670467723),(1340,16174973137),(1341,13577366650333239574576),(1342,87421510361227),(1343,981897980679020598),(1344,981897978665754648),(1345,1040449725315760270),(1346,136353804820632),(1347,119861130412127),(1348,133055269232695),(1349,16711901392),(1350,87421577486478),(1351,1058460275534053515),(1352,936862535503962271),(1353,10671513742),(1354,14228791441),(1355,1802441),(1356,16980336841),(1359,117661570228358),(1360,113810125013131),(1361,1058466322915647686),(1362,100615985488010),(1363,14765629585),(1364,37783396492997436016934968),(1365,101167351980179),(1367,1135037413930541228),(1368,13356005721448725102666),(1369,1671321),(1371,1058470171474796714),(1375,138555110105273),(1376,936862535235395729),(1377,102815008792718),(1378,15348267594957219151934),(1380,15200693646216236204092),(1382,118209782210702),(1383,8117436689975294009492),(1385,309517654766505787482681237533),(1386,139104395854029),(1387,111228886720091576758796392),(1388,114363102478471),(1389,2974031),(1390,1581113),(1391,136355549880513),(1392,132505044336775),(1394,130870573684138420438614038),(1395,8671005660219488985293),(1397,128656685785135),(1398,15906504909),(1401,544757697475296871805571211404),(1402,1040455772629557383),(1403,16175038676),(1405,2454431560583041301546289728946210),(1406,136355549028417),(1407,916182623360171380288575553618),(1408,10671472667),(1409,109412398870107956040917039),(1410,12953518141),(1411,1745104),(1412,1121528814205984976),(1413,886400735683257500131486654502),(1414,10671538315),(1416,12953510041),(1417,70730683825120790760251596),(1418,8634058125577939419334),(1419,16175038679),(1421,316950432973840415854866948125),(1422,118211594018951),(1423,6752292044734167334958),(1424,990879339733221515),(1425,12953428125),(1426,104576695564619044209549341),(1427,9150666051477522112583),(1428,837768498281513018),(1429,13758603409),(1430,16980336848),(1433,37783396492986988710264861),(1434,87421241925767),(1435,113811735699591),(1437,10671472663),(1438,15200986377993126289512),(1439,12953542829),(1440,309520677302469803284835729470),(1442,14832345241),(1443,8117283551094953418892),(1445,8929061901822569136274),(1446,8929264565456209174663),(1447,16711688345),(1448,1085496718383546573),(1450,2596440618179777179421165010698302),(1451,711654507393826841),(1452,16711688375),(1454,113810125045905),(1456,14832312348),(1457,1044962122311327951),(1458,1035945575999725770),(1459,14020088512500852293692),(1460,9187564043225576104141),(1461,1058460275534569670),(1462,70730204196260227071967433),(1463,8634058129426297249993),(1465,9187564043226314367183),(1466,133055538421906),(1468,1117024664487215302),(1469,8892375600151817486536),(1471,16711819471),(1472,16712081617),(1473,16980582608),(1474,139104395944143),(1476,113261912113215),(1478,76171219011303095642980518),(1479,2535600817311215543840439949131810),(1481,6715331001493094449206),(1482,113811198828694),(1484,87421510344839),(1485,114852675792881974466011165),(1486,2535600816102142132265419658395682),(1487,936862535503962251),(1488,14832697501),(1491,111830250545372059864416338),(1492,936862535235526815),(1493,8966158069548157419667),(1494,96218408689799),(1495,13960315080),(1496,132506923434189),(1497,8671010164368872169677),(1498,995408779561132086),(1499,6899902026121131114550),(1500,14765645969),(1501,12953395353),(1502,117660697469081),(1504,7121294492848293650486),(1506,127005338452137),(1507,66498447057536491931697290),(1509,309519165923766777377276010522),(1511,1085481323207401670),(1512,96217938968721),(1513,1117025214578606253),(1514,98416425255046),(1515,968387731083485319),(1516,114852675792886373519163437),(1517,8486470663288824971398),(1518,1040432681274695830),(1519,788210208669253766),(1520,111612175433867),(1522,968391031765778567),(1523,127008761045127),(1525,1040455773166624934),(1526,222109000056931),(1527,599232499111764944048062873743),(1528,111829918476951087208980562),(1530,842269348257308817),(1531,118211661652110),(1533,1044962121573064870),(1534,132506990543049),(1536,13060772240176380764199),(1539,7084337941660231131200),(1541,15385116045458291703858),(1542,716156463526002742),(1543,111228886720091576758796336),(1544,963870386017198219),(1545,824246153319137418),(1548,133605025366111),(1549,1022436975872401546),(1550,8043744287073070301279),(1551,9298249004114326233178),(1553,16711909583),(1555,927828394320977935),(1556,927837191353647150),(1557,136903023378527),(1558,7933045820878834753671),(1560,14698545352),(1561,102815008792726),(1562,7600896314770914394139),(1563,111225787599531549741875280),(1564,8670933598776824316038),(1566,864790096045736000),(1567,103916399616166),(1568,11745288327),(1571,842253403929231450),(1572,1062978720112394410),(1574,96217938968711),(1575,96217938993287),(1576,851283146326794409),(1577,120407194804371),(1578,623997044361407791257462669479),(1579,100615985512601),(1580,932347937874485393),(1581,133603548201018),(1582,12953428139),(1583,8523413693231168536710),(1586,111225898279992691584794671),(1587,1094503917638443174),(1588,837755296490397713),(1589,1053944579802652841),(1591,136905372827879),(1593,711654512695713822),(1595,8892380082307343507486),(1596,16108036281),(1598,73146875099735434166681735),(1599,113813010899089),(1600,133601266450462),(1602,1117024664621293736),(1603,9150670554526656077992),(1605,16711401502),(1606,12953510057),(1607,986380138286637190),(1608,11745411211),(1609,8929061902373466046630),(1610,7121294485151041167390),(1611,1646745),(1614,56524034291472454583926918),(1616,14765711567),(1617,87421443252359),(1618,9150454358654328348824),(1619,1067481767030939814),(1623,2596457946922180315549132560752669),(1626,96217939001489),(1628,100615985537171),(1629,87421711687819),(1630,601696894284332867983982583872),(1636,13960306888),(1637,87421711663243),(1638,96217939026059),(1639,9150639029324163661929),(1640,1116991675178483832),(1641,1135040161366614133),(1642,109411845440759198718222378),(1644,124806650757288),(1646,1974480),(1648,74962256293718160435437736),(1649,16175169681),(1650,9298249016208954138736),(1651,9150566931049000927325),(1652,930969599633477189230731780152),(1653,10537345169),(1655,129203219939358),(1656,14362591297),(1657,963876435814318237),(1660,1974417),(1664,76169300342752747478810766),(1670,232750863449850680044907839502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba02bc2c3032d 0xf402b89d30d9e 0xf600780010426 0xd9421584470b2d) (w 0xa443d7857d072a 0xb0c5e9854d194e 0x178c1a584c70362 0x84c01c803d0bbe)) (q (w 0x1eca007c00f0002 0x50c00f82bd18ba 0x400781b70456 0x168a007c5dd0003) (w 0xe6339848b02ce 0xcac19482c50586 0xd3c4fa895906a2 0x3c380800b0002))) (q (q (w 0x2c2a01ec0010bae 0x324c3468947033a 0x25415188e4812b 0x95c38786c109ee) (w 0x33442eb85b71652 0x27d44af8c8d122e 0x42ec82df001e 0x27d44af85ae812b)) (q (w 0xf404a85d700ae 0xcba007c00f0002 0x3c01e82130a96 0x257c008400f8002) (w 0x2c4fa84e7127a 0x3c1dc80010e02 0x118c4af80388023 0x27d41dc80110fc6)))) (q (q (q (w 0x3c2ee87010016 0x2e00085d70002 0x2c4fa895f0f65 0x400785d71182) (w 0x3e12c81e68017 0x582008c05f13f9 0x9740f34039991e 0x15e18f82fa807b)) (q (w 0x25612c80e511f9 0x2d2a064cb0d1301 0xa82060c2a10182 0x4843b241118b26) (w 0x46437d41438252 0x49c4a94197824a 0x165c2eb8abe8353 0x49409487108363))) (q (q (w 0x84603b822c838f 0xd92113cb7517b5 0xebc1f6425395aa 0x10041294265962a) (w 0x157c3cf426f86c6 0x12431342df8f3a 0x4ac0d4434980a2 0x79e0d881e68353)) (q (w 0x8ba14cc2a30531 0x17842f48b4b0046 0x306c279434b8012 0x279c1be83f507fe) (w 0x1c4d88a87011e 0x4c21aec4610376 0x17845a64131860e 0xc1e1ae85e90262))))) (q (q (q (q (w 0x11fc1bbc2c700d1 0xd742f48307129e 0xc1e004800708c2 0x4c21a5c1b50695) (w 0x241cc4131966e 0x253c073830706bb 0x39c62685e10262 0x11842f48131129e)) (q (w 0x1c60e8a368263 0x4c4183ca871362 0x39c0af413188c2 0x16ac4a8437d8262) (w 0x132c57a837d129e 0xdf44a785e10bca 0x23c609437d88c2 0x4c400389b1150e))) (q (q (w 0x12d4426413186fa 0x4c21bec6c90f32 0x1f045a5413188c2 0xe6607380090bc2) (w 0xe621d7c441086d 0x1f321ccc0e713de 0x2b8420483750bb6 0x21a4185825486eb)) (q (w 0x179430387770bb6 0xa8c4f242559022 0x1f8c1a883f710d2 0x79412a84a30972) (w 0xdd442f881110c6 0x21843ef813110ce 0xe644a780690bca 0x17842658af50bc2)))) (q (q (q (w 0x9561cc894f0bca 0x9401185e11695 0x9561a5800904aa 0x952058c5350161) (w 0x2fbc1f742558bd2 0x2422a83ff074a 0x954076837b0bc2 0x6d4048822e8697)) (q (w 0x12d4427434b8696 0x1a5c05843758f3a 0x21444298a5510b2 0x271c55386a5096a) (w 0x31f44ad83750262 0x176c1a58455093e 0x178412a80ed0012 0x1e9c1a288fe8163))) (q (q (w 0x181c3d0879f0f16 0x2492098c60d0c22 0x18343038ce502ba 0x1e8425a88528697) (w 0x2c62f480b086f7 0x2345a5812d0cc5 0xe660768009036a 0x9541cc80ed06b9)) (q (w 0x4b45cc816486bb 0x95407680b106ba 0x12d43a840b18bc2 0x127c4d1435d8e82) (w 0x2c6058825508aa 0xdfc21784cb09e5 0x95405881bb1446 0x6ee18380b18bca)))))) (q (q (q (q (q (w 0x1cbc11f87470859 0x21b4409877910ea 0x95609884b310de 0xc1e43584b30f39) (w 0x6ec07681111231 0x21d425987a68733 0xe640128bf6874b 0x10e40dd80ed1232)) (q (w 0xdf45f280091232 0xe660dd80ed0162 0x58c01281111639 0x21d2088c1bb01da) (w 0xfbe437886d1202 0x100643584b1109d 0x58a088c1110731 0xe661cc81bb01da))) (q (q (w 0xe64206c00913ad 0x2c60dd80b10222 0x44643784b110a5 0x307a0ddc4b10e5d) (w 0x2f7a1ccca550962 0x12d442c442d8126 0xd240b044398f4e 0x2c460e843f8112)) (q (w 0x4ca23fca871362 0xabc04480931292 0x11fc2f1816302be 0x11fe05889b1150e) (w 0x120635984b30f7d 0x134643784b30f41 0x139e3f084b30f15 0x1164229865707d9)))) (q (q (q (w 0x1d54259874089df 0x114c47984548a33 0xdf405880e50902 0x3ac1be8a6d01d6) (w 0x95228dc5e108fe 0x139c25c84ab15ba 0x195c2158a6884ab 0x116447b44e787fe)) (q (w 0x10cc01e859708c2 0xea45cf454584ba 0x10ac2c9836511fa 0xfbc25981308857) (w 0x9540178899056e 0x14641f8808b00f2 0x118423183a91386 0x1514240842b14d2))) (q (q (w 0x178c2eb85df098e 0x2c418384d109ce 0x178423f851b08be 0x151455089808263) (w 0x4c42eb85df098e 0x178423f851b0162 0x2f6c21980c88263 0xdf4058851b08fe)) (q (w 0x171a064c5e10262 0x18343038703115e 0x12cc3cf413189ee 0x4c41df425590da) (w 0xfbe25a88548753 0x10ae3cf84b510a1 0x17f21f7c3ef0f45 0x271c2cd8bf1141e))))) (q (q (q (q (w 0x166c1d4447f88c2 0x1206650837c8753 0x146643884b30f45 0x1bd45b289dd15ad) (w 0x181c4f185fd0742 0x219427b85350c22 0x2184434886719a6 0x3244a7885f10c6)) (q (w 0x328228dc5db0bca 0x151e28d845f0c62 0x203c276830b0ee9 0x107c1eb83a10926) (w 0x12f423f88bf13c6 0x4c424a85f30b36 0x271c2cd83a90a6a 0xdec21583ef0872))) (q (q (w 0x181c28d854706ea 0x17942f480c90162 0xa1461181318bb6 0x4c60988c2b0262) (w 0x4c4142c4811361 0x84053818087af 0x229c4e2819d053e 0xf4427786ed06ce)) (q (w 0x13fc2e38a050956 0x181c23184b708aa 0x166c27b860d0c22 0xc1c1eb893f074a) (w 0xdf422f851909a2 0x8609880c91362 0x26c401084611385 0x4c650c80218262)))) (q (q (q (w 0x3ac1ebc1a902bd 0x24540e1802088ff 0x154a0e1c0b10262 0x219c43088630c22) (w 0x8fc408886103ca 0x21c2f487df0bca 0x4ac53e872d0386 0x2c44318131122a)) (q (w 0x11fc2ed80210192 0x2542098c0210162 0x245409583af0756 0x8406480b11432) (w 0x4c609884610262 0x70e01080b1087d 0x2c40b180931291 0x70c55280b1122a))) (q (q (w 0x285c01041c38042 0x2f45ca88fc875f 0x3ac0588981075e 0x3ac55080210386) (w 0x285a0e1c0210386 0x3ac5ed8227017e 0x8409881c3150e 0x2e14010c0b10192)) (q (w 0x12e44ec8630817f 0x84064c9b10812 0x116422f82528263 0x15ea1d7c4090387) (w 0x102421fc45515da 0x15ec1e787d088ff 0x821b8c26506e2 0x1f32098c13108fe))))))) (q (q (q (q (q (q (w 0x25445b283ad13b2 0x8420485ab017e 0x1a40e68102817f 0x10244a185d90bba) (w 0xeb605f885b0042 0x99613283910af9 0x12e42228cb9095d 0x9945738b651872)) (q (w 0x4c401084090162 0xf5a05fc3ad017e 0x2fc132c0eb0162 0x15142f543918262) (w 0x23f40448189012a 0xf142638a9107e2 0x2c422a857b0a86 0x3ac1d784090722))) (q (q (w 0x25601080bf0262 0x2fe04a8b2d150d 0x127c2be839b0fa1 0x17945458a870972) (w 0x2545438021017e 0x286450f8914817f 0x12744a780b10882 0x2fc53c8131950e)) (q (w 0x204a04ac0950042 0x216205fc80f0962 0x2e6a1c8c8750962 0x21343ba880f0936) (w 0x24fc2fc8bfc875b 0x25421f8020875f 0x103c22a809487af 0xfb2010c02107ae)))) (q (q (q (w 0xd941b98095891a 0x12e424f849d07af 0x11fe010894f1362 0x127424f83d70041) (w 0x2b4c40843d78972 0x24c29a81250fbe 0x2d8443480491302 0x250c62b80db02c6)) (q (w 0x216c05888610206 0x12061eb847f0972 0xb22246c089151d 0x27fc65c82c506c2) (w 0x1764034848d122a 0x12e405884810bce 0xd861eb847f0042 0x27fc50b812506ed))) (q (q (w 0x13fc1f88089122a 0x2c425c836108de 0x32721b0c02108fe 0x36c0b180690092) (w 0x36e0588b1118ae 0xdcc5e7852d09d1 0x36c23a81030a1a 0x218c010847f160e)) (q (w 0x254206dc3d706c2 0x12e406d8b09079e 0x36e010836110c6 0x17942658a9f16f1) (w 0x36c54380210bc2 0x12741b2846f0162 0x36c54384b9093e 0xd8409c84b886c3))))) (q (q (q (q (w 0x36e01080db150e 0x132c0c5885d14b1 0xd8458b88ca86c3 0x117c22a84ff16d6) (w 0xde41f9804d08c2 0x36c01080b11276 0x1a5c203880e809b 0xff425a8c350eea)) (q (w 0x10e4613842b06f6 0x113c26588ca86c3 0x12d43c74373885e 0x26b406d4377901e) (w 0x1f7425887e087af 0x6ee0dd872a87fb 0x11721d6c5410759 0x26042a781b31466))) (q (q (w 0x1154221804907a2 0x2c40af816308c6 0x1341eb837d01d6 0x6ce25c802101b6) (w 0x24fc4c0827f0839 0x58c230845f0092 0x3ac05881b302be 0x36c02683d706fa)) (q (w 0x1de20d9c4b90042 0x36a1ebc7750962 0x153a203c1b3162e 0x115c4c08b5109ca) (w 0x115422180490bd6 0x2c1c0af816305ee 0x3ac1d781390162 0x8406d81b3080e)))) (q (q (q (w 0x27f425582f285ef 0xbdc2f1839308aa 0x8406d8407075e 0x4e420340db8366) (w 0x1340d980db06fa 0x11544a7404d8042 0x36e0268409081e 0x1a941b084b509d9)) (q (w 0x31e45ee413986fa 0x124c09c8c291216 0x2de44668a9508a6 0x2a5c230845906e6) (w 0x18542f485e50996 0x253c06d804d0042 0xdf42ed80b106fa 0x13425b837d0bc2))) (q (q (w 0x6ce0268a6d0273 0x4e420581230301 0x602091c9b1009a 0x124c0918915023e) (w 0x2acc5bc844107ca 0x102c01080b116fe 0x195c06d89b107fe 0x17942658139009a)) (q (w 0x13206dc1b31362 0x306206dc0db096e 0x99406dc0db0366 0x6dc2a78a74823f) (w 0x57c0b185950092 0x1340588459152a 0x48e01080db01d6 0x47e0268a6d023e)))))) (q (q (q (q (q (w 0x10dc48a812b0925 0x2c40988a19119a 0x47c54380db009a 0xe342f283368263) (w 0x127c24e8365072e 0x1340108a870262 0x31e42754131823e 0xfa413080390536)) (q (w 0x11b423588cb144a 0x102408f80b106ca 0x4c41ff84050042 0x28642f284cb0bd2) (w 0x121a01cc0db009a 0x259c01c413981e2 0x13409883ff080a 0x334c45d832c8073))) (q (q (w 0x13ac26585d910d2 0xd4464282a3052a 0x4a440880690772 0x2c840b181610eee) (w 0x216c30686070112 0x10141b2844910ca 0x84611886707fe 0x4c406d804d0812)) (q (w 0xcb20d9c11f0072 0x176432c886912ca 0x13a411f84cb0446 0x204403383e90fbe) (w 0x58c3bb819d036e 0x285c08a854f024a 0x27fc48a8aa518f2 0x185461188670366)))) (q (q (q (w 0x1cb442d80b10c22 0x218c01088650816 0x4c4204811f0072 0x13425b80db009a) (w 0x2a1a08fc5e10073 0x139a091c11f0246 0x40402c413181d6 0x2c8431d833919e6)) (q (w 0x2b4c3bb8cb9055e 0x2acc22481550fbe 0x21a432b85351846 0x216c43188611022) (w 0x10241ff813100d2 0x177c2f185d70246 0x47c01c804d0162 0x13425b802101b6))) (q (q (w 0x1e3425a87f68043 0x2c5c4a740398042 0xa241ec856e809b 0x1b9c371866d13ba) (w 0x185430382b11442 0x1a8202cc60d0c22 0x15bc05684cd0a06 0x277427e8589077e)) (q (w 0x1bd4336870b12ca 0x172c37b86ed0dde 0xed42cd82b100b2 0x118c22a89c706ba) (w 0x1834308860708c2 0xfdc01c8251129e 0x12e4026837b0a6a 0xfbc2f483770996))))) (q (q (q (q (w 0x176c21c85e50856 0xd7415889e480b3 0xdd42308463138e 0xfdc026837b00b2) (w 0x179421c842b0972 0xe601c894f0bb6 0x8425c8a6d002d 0x1fe201cc5e90072)) (q (w 0x12cc3fd404d8042 0x115202cc0210f1a 0x150c22a40ad874e 0x2b449d40b18af6) (w 0x204c259878e81b7 0xe601c8284823f 0x48e265844d0825 0xe614285e10071))) (q (q (w 0x218a098c9ad096e 0x25942f885350192 0xac443085cb0dde 0x2acc1c785b31546) (w 0x13424a860d0c0e 0x253c49c84a110d2 0xe424e849f06ca 0xe42508cd30262)) (q (w 0x2544433404d8262 0x4c401c849f009a 0x172c15885b2809b 0x32630686071566) (w 0xba026c5e10099 0xf0c589413182ea 0x6ce1b881559276 0xdf44d880390812)))) (q (q (q (w 0xea41834261809a 0x132c13084d10826 0x14644e1849504aa 0xdf422f893f074a) (w 0x99602680391362 0xe42048435175d 0x1e62142c04d06fa 0xa2c17480cf0a12)) (q (w 0x1bdc158866d0c72 0x185423185fd0b66 0x1644d880390c1a 0x47c0ee8251009a) (w 0xf3c25585e71892 0xe942cd80590786 0x13441838039127e 0x270c06d8baf009a))) (q (q (w 0xdf422f8265050a 0x12dc02685191362 0x12a45b642658072 0x26c401c8261127e) (w 0xba130c04d06fa 0x19bc08f8a61137a 0x297c37785e312ca 0x12ac49d82b1060e)) (q (w 0x118c22a84ff0b66 0x125430686110c0e 0x9944e1805906fa 0x98426882551362) (w 0x13401c893f074a 0x1341be89b116de 0x9942ef8039096e 0xe602689b108c2)))))))) (q (q (q (q (q (q (q (w 0x1c5a026c06d0569 0x1cfa02cc17502ee 0x16602c871902f2 0xe408fc0e91669) (w 0x45c02d827884ab 0x9427842618072 0xe4074837f02c6 0xa160108bb484cb)) (q (w 0x1bbc4b281d30be9 0x16cc158860d0b96 0xe641c8849508c6 0xa145378a73127e) (w 0x21b214dc4b90c0e 0x3a40af42af8962 0xbce0b981ba856b 0xbde4368bcb1025))) (q (q (w 0x12c44288bcb101d 0x2f4407f83fd05ee 0x95453a80e302be 0x64088894b145e) (w 0x16cc24a829b0bc6 0xf4449f839108c6 0x29bc22a84ab07ae 0x2fa12ac0390972)) (q (w 0x1bbc4b285f50616 0x177c2f383990b96 0x1254306860704aa 0x118c2d98a730562) (w 0x12ac1eb893f0722 0x12e41428a6f08aa 0x2e7453087c484ab 0x16cc12a81308537)))) (q (q (q (w 0x115425583d708c6 0x2142098c4b914de 0x30c45434255855e 0x5e438c41318262) (w 0xfc404182af82ea 0x16cc01c84ff1742 0xd3217bc13108c6 0x2f42cb81b10896)) (q (w 0x131c0af80890266 0x24ec27783f1089e 0x4c45d084ff1356 0xbc01c85e3160e) (w 0x28a17bc4b905ee 0x1e1a183c0390106 0xea438a433782ea 0x1bac35b89310df2))) (q (q (w 0x2b6404485eb04fe 0x12540d984ff07e2 0x4c401c84b90246 0xc1c3e3412385ee) (w 0x16cc5d083d10f0a 0x48c25c846308aa 0x1d72091c8c50262 0x1cea0d9c73702f2)) (q (w 0xce63b082f782f2 0x12e42d98ba1055d 0x2b401c83f10106 0xd421aec4630262) (w 0xf3c29881f713d6 0xd7401785e70972 0x115449d8a910992 0x4c401c8021015a))))) (q (q (q (q (w 0x30c409184630bbe 0x2b6404489148247 0x25ec27f803907e2 0x4c401c82c90972) (w 0x48e0918021002e 0x279c0c2818f0f51 0x21c2098c9e70316 0x2a1a0fbc8550962)) (q (w 0x48a164c12308be 0x179c081435d88be 0x84238835d002e 0xa12081c2c90246) (w 0x40a064c35f0192 0x179443042858bc2 0x14cc2bb8863077e 0x32437789650be2))) (q (q (w 0x125414288650b36 0x48c3038a970736 0xd7443488670206 0x32608181231532) (w 0x252142c1790025 0x3240818123071e 0x1da43f840958972 0x1e6a064c8010eda)) (q (w 0xc1c03841038a26 0x19a44a8877707a2 0x12e42d98461150e 0x252038c09508e6) (w 0x12dc038c0711516 0x48e58b8a86812b 0x1c40bc86510375 0x2a5417942c9950e)))) (q (q (q (w 0xbce0388a8708b2 0x45453a8adf04c9 0xbcc1eb826104f2 0x11544f283cd0802) (w 0xac4164802f08b2 0x1c41fb803901e6 0x29cc0108a7f150e 0x95404a81230222)) (q (w 0x9862318a8081e7 0x3ce1c88a8701e6 0x1b2a132cbc51909 0x7ec13284eb035e) (w 0x57c4ea804912be 0x2de4229837f02c6 0x1632132c0710072 0x1c2c27e89c90f12))) (q (q (w 0x12f459e8665114e 0xbc132840109ee 0x6ec05f825102f2 0x7dc22c8a950bba) (w 0x183415885d70996 0x8453f8a8700e2 0x254091811114e6 0x2a1c13080f304aa)) (q (w 0x3282079ca8708c2 0x1d4a088c0f3012a 0x1cb41ff81791566 0x48e03880f30816) (w 0xd3c3ef82ef1219 0x1cb42048863047e 0x8400b80710816 0x112456741bb8072)))))) (q (q (q (q (q (w 0x285424a849b0eee 0x178c43488650376 0x195c091802f0bba 0x216c00b886110c6) (w 0xe4010811110ce 0x1c4079840907ee 0x3ce03880f316fe 0x18c458b41118bc2)) (q (w 0x1be2091c071082a 0x2de4249837f0256 0x1d74158834b06e6 0x118c54b8459119a) (w 0x223440d8251012a 0x17a40918803111e 0x132c4ca80710042 0x48e07980390bc2))) (q (q (w 0x6ee39c81790ebd 0x29ec18282450e49 0x1bd44b289dd0be6 0x181c2cd85cb0dde) (w 0x14d403883f70c1a 0x95601084250672 0x9543ad81790e69 0x118c22c8a950376)) (q (w 0x44407980710bd2 0x4ac37541bb8246 0x2de41b9837f0926 0x1d7c158866f10fe) (w 0x181c4028893110e 0x15ac010860d0c22 0x233454b84630996 0x265404a845900e2)))) (q (q (q (w 0x17ca12ac0f30072 0x181c377896503a6 0x2b742e542618a6a 0x986306860704c2) (w 0x57c58e812b0e29 0x162c065841f02c6 0x1bb4336870b09fa 0x94415885cb0dee)) (q (w 0x98440088190eb6 0x8430686070b36 0x3cc01c85e9132a 0x99607486bc84c3) (w 0x2654249812b0e22 0x11440af42c98072 0x98416482f38922 0x118c22c88cd04aa))) (q (q (w 0xe40dd802f012a 0x44409180f300e2 0x4ac1328930805f 0xbcc01c89950926) (w 0xbc04a8459119a 0xbe07980710072 0xd441a789eb1239 0x3cc2ed802e812b)) (q (w 0x4461ca8630805f 0x5a017c461005d 0x3cc01780210bd2 0x3ce36c8346805f) (w 0x28c2091c5df005d 0x12ec0af8ab701fe 0x1c2c27e85890196 0x1bdc376866d0c72))))) (q (q (q (q (w 0xe6412884590b96 0x29cc158812303ee 0x1c401c860d0c0e 0x29fc5438a81005e) (w 0x2a1c23080bf0042 0xe42f2802e8073 0x2fe0948a7c8073 0x29b401785e70071)) (q (w 0xe6010801700e2 0x118c01c85e7005d 0xe42f380168073 0xba010c02f0042) (w 0x1dba010c0210bb2 0x199a017c74b02ea 0x1fca01cc4d30616 0x186444840718862))) (q (q (w 0xf9c43a41238c3e 0x100c2ad88848377 0x956653857a83ef 0x98629a861b195d) (w 0x20a44168825106a 0x996010882f0ee2 0x1e7c3b282610f41 0x98601087990f2a)) (q (w 0xb2630c861b111d 0x1c62179c0210016 0x214a183c17102d6 0x32ba19cc3ad0c36) (w 0x1d6c3a887550a6a 0x8413081670dae 0x100c2dc88b88697 0x21443fb88570dfa)))) (q (q (q (w 0xce601082c90672 0x1bea1aec1d314c1 0x57c4ba80e301d2 0x1dd21b0c0ff0212) (w 0x117c5d0875102ea 0x1dfa1b8c82508c6 0x12dc00c437382ea 0x2b1453086be8033)) (q (w 0x8435386a90dfa 0x14d411e86cc86eb 0x5843c0870100ce 0x8407f810906c2) (w 0x29845e881b286ef 0x79437e80eb0e02 0x274433c86a706ea 0x2bf412b83a306ee))) (q (q (w 0x1de20d9c021060a 0x2e840d9875502ea 0x118422f8463092a 0x1d8c5d083368367) (w 0x6ce22f84630366 0xdca132cba104c9 0x9940d9875b1742 0x640fb846308be)) (q (w 0xdc42f185df0bae 0xe8c28486788367 0x59c3c843378042 0x1cfa1b8c7710e9a) (w 0xd2c130837382de 0x99457e8ba1149a 0x64230846308be 0x6ce2ef85d70366))))))) (q (q (q (q (q (q (w 0x84084830b0cf1 0xbcc19c42658746 0xe4562433990b2 0xb2412b86a906ea) (w 0xd844e840398042 0x194c29a86fe86c3 0xb2412b886f0ef2 0x1844f443758042)) (q (w 0x1e0426981e50a6a 0x27441b081090e02 0xbcc01c83750746 0x199c56240618042) (w 0x48c4e8800b0d52 0x18443a88970376 0x17da030c02104ae 0x1bf412485a50536))) (q (q (w 0x22e44fd88e5117a 0x42440085b90562 0x1dfc16482f30616 0x21b444288890eb6) (w 0x7dc03088411116 0x2e8401082570672 0x1254230846308be 0x178c2ef85d70032)) (q (w 0x27441ba40618366 0x98417987470072 0xd2c3bf403983ee 0xce452682c90072) (w 0x118c22f8ba104ae 0x18400c849508c2 0x178c2ef85d70366 0x117c5d0802e8073)))) (q (q (q (w 0x2f52017c5e308c6 0xbc405406181d2 0x252017c5e30072 0x118c22f8ba105e6) (w 0x175c00c882108c2 0xbe01c802f0bc6 0x20b201cc1e5066d 0x8920d9c8250ac2)) (q (w 0x840d385bf0cba 0xa6e1e4843484c3 0x7de20181f710a1 0x76e1e483d103b5) (w 0x225a179c8b50f41 0x5ac1b943378246 0x85e29a82168673 0x20ba1a5c3a31561))) (q (q (w 0x2821b0c9a115fa 0x187c442437380ea 0x187c43743759112 0x187c3d0437790e6) (w 0x187c43e437b8f4a 0x188441a437d9102 0xd2a1c6c99b112e 0x2fc38b43918976)) (q (w 0xe4e0ba81770e8a 0x1bec0a18a7d055d 0x50e0a383930e7e 0x162157cb570e81) (w 0x50c074816300f6 0xce4157414384fe 0xb2419b42af86e2 0x6e60dc8bac8593))))) (q (q (q (q (w 0x31ca19bc119121d 0x16f44494307860e 0x158444443398b72 0x28d4478437190ae) (w 0x3940c3432d865a 0x55a1c9c2a112ba 0x8424241578042 0xe5e0108482872b)) (q (w 0xf7a1ccc0210911 0x841f0439b8042 0xea601083dc874b 0x2aa21d6c02107c5) (w 0x8434443af8042 0xefe01088b88773 0x19221e7c0211179 0x8438743d78042))) (q (q (w 0xf760108ac487b3 0x185a1efc0210e25 0x8446b43e18042 0xf960108b1a87c7) (w 0x2d0205dc0210175 0x845aa43e78042 0xfbe01088c687d3 0xbaa1fec0210c69)) (q (w 0x8438642eb8042 0x100e01087008803 0x27ea077c02101dd 0x8433c44058042) (w 0x10560108520880f 0x542143c021050d 0x8468641518042 0x10ae0108478883b)))) (q (q (q (w 0x1452218c0210a91 0x840f744378042 0x10e601087e483df 0xcba220c0211259) (w 0x84472432f8042 0x2e010800a8897 0x54a000c0210001 0x118443240218042)) (q (w 0x209c30e886882a7 0x5b4393444d88c2 0x101e0848406889f 0x11760ca8aaf0afd) (w 0x11342f18b59002d 0x11ae23081530bae 0x1baa237cceb0f05 0x332c0b180e901c6))) (q (q (w 0xe8c0f282ea88eb 0xce42308a8888f3 0x25442088a2e8673 0x1e0c08a88a28823) (w 0x5d40b1815f0e72 0x20c4231875f02f2 0x201407586030016 0x11fe0a980cd0672)) (q (w 0x3360a984630199 0x1d7c23f816f0f45 0x180c0058831019a 0x3360a98339100a) (w 0x328c0af81150dd5 0xbfc1a3415b82b6 0x78c315818d054a 0x8840cf81a503be)))))) (q (q (q (q (q (w 0xcc434386610446 0x1ec03a86ea854b 0x36406a86ea85ff 0xb4c16789468673) (w 0x11fe44f80a6859f 0xf5a240c4f509e1 0x21920abc1570c8a 0x2192241cb2b08aa)) (q (w 0x1baa242c4b90e42 0x45408b811b081a 0x115422c83cd04f2 0x1d7c0b687a308ea) (w 0x120c39c8485113e 0x13c443f447590ca 0x28241d2819d09b2 0x1ce411f82d10446))) (q (q (w 0x2072241c8550ab6 0x2192242c25704be 0x1ce4243ca9508b2 0x1d7c23a878302e6) (w 0x14f40e985f68913 0x141428185a70b4a 0xefc22583cf0dfa 0x2c40284850562)) (q (w 0x3343e588451126 0x12e424a81530ab6 0x54e42a875f0912 0x121c25c85cf10c9) (w 0x11d43c181730e72 0x54e0a988950ebe 0x186c44982811129 0x304409841d38c3e)))) (q (q (q (w 0xac421c887f119e 0x224c0058805090a 0x4c62b5875f019a 0x4c44a883d10145) (w 0x2ee45498163160e 0x74c0a980830816 0x5cc39c85170f46 0x4c63af84750f06)) (q (w 0x4c40a9ccf91119 0x11d43c181730e72 0xe0411141318ebe 0xf5c20284310cc2) (w 0x21dc42a82d10ad2 0x2aca0e9c0cd108a 0x4c425c8281886a 0x11b62368a7888eb))) (q (q (w 0x112a23ac13108ea 0xe542fa843d173a 0x2114438823b0936 0x22543c182a30f96) (w 0xefc37e83df0d5e 0x223416b88930c3e 0x4c415f80cd08ea 0x1fac12181d28477)) (q (w 0x1bac00a8c4f1352 0xe6c021823b18a6 0x1014218869f0492 0x21dc42a855b07be) (w 0x201415f80cd108a 0xb5c449861f058a 0x19c23a888d0262 0x58c0af804901fe))))) (q (q (q (q (w 0x4c40e083f70e72 0x207419382fd03fa 0x10e19481951492 0x33420282490475) (w 0x224c30f82c5100a 0x11d4446813105ae 0x2ec548885483a7 0x13fc0e9855d0ab6)) (q (w 0x223423884b90c62 0x74e09882bf08ea 0x10c0fec47f1321 0xca440e81d3006e) (w 0xbf41938a49041a 0x3fc0b181950262 0x4c407c834f02be 0xb3c1a8403786a2))) (q (q (w 0x1ce201bc131006e 0xc9c3c1816903fa 0x1e8c07d834f041a 0x4c41a882cf006e) (w 0x10e238893e806f 0x20c40bb8b450f05 0xce207cc739006e 0x2192098c15b1976)) (q (w 0x56e07c80751186 0xd1c11182991009 0xf5c3438661054a 0x1fac476881d047a) (w 0x2a409280bd00ce 0x1bac0b1815f17a2 0x21dc2ad815b0672 0x187406687cb108a)))) (q (q (q (w 0x4c43c183111946 0x20c4021889501f2 0x11c14140bd806e 0x102c0b081630672) (w 0x3e405e88550106 0x1e8c0b5846e817b 0x3e401b8831017a 0x223420d8280817b)) (q (w 0x264405ec0f9017a 0x1e8c1e68b4681f3 0x1ce40bb878302e2 0x20c405e8ab301f2) (w 0x4c605e84b9006e 0xe9427a83670905 0x1b4c4a2869d131a 0x215416883bf07c2))) (q (q (w 0xffc310888d08f6 0x11cc5598893081e 0x2f406684b907ee 0x1fac08c881d04ae) (w 0x45408b86eb189e 0x1e8c0bb87830262 0x20c407c873902e2 0x2fd43f540bd806e)) (q (w 0x3e612b8333103a 0x32d405b8c410dd5 0x5bc3d1813197a2 0x2f43af81790e72) (w 0x54a0adc0371062 0x1ce40ad87eb047a 0x20c405e875f02f2 0x77417d4153806e))))))))) (q (q (q (q (q (q (q (q (w 0x19c17f80b90442 0x207408c8ac31866 0x25141a384c305fa 0x3341df83e10d02) (w 0x1ce40ba878301f2 0x1d7c0b787a302f2 0xdc418861d017a 0x15a456088548173)) (q (w 0xe3c44982b70172 0x129c5d08a95029a 0x5e439c816f0f46 0x2f43af81750f06) (w 0x2e20adc0371062 0x25442ae8893056e 0x2cac0ad81a3111a 0x5d43c181790e72))) (q (q (w 0xdc41880bd0ebe 0xbf429986008173 0x1a0436983470ae6 0x157444983bf056e) (w 0x2a5422389510c46 0x68c25c888d07ee 0x33405c8895095a 0x2cac0b787a301f2)) (q (w 0x5d43c181790e72 0xdc41880bd0ebe 0x2e409880ba8173 0x5d43c180f902a6) (w 0x5bc3d181790e72 0xdc41880bd0ebe 0x2e402a83728173 0x1e0c5d084b7073a)))) (q (q (q (w 0x1e8c0bc873902ea 0x20c405e875f02de 0x45c09f40f9806e 0x2a5422480b900aa) (w 0x1ce43c180f90972 0x5bc0bc81750f46 0xdc41880bd0ebe 0x1560f283e2806f)) (q (w 0x6fa000c4730001 0x107c416859b097a 0x178c06185e71062 0x182416082751066) (w 0x202c46f82590c1e 0xb6a05cc2a304ae 0x177441a80b908c2 0xafc0db882b0356))) (q (q (w 0x27040da8185001e 0x2e612b880b11be 0x3c08e82bf055d 0x95c40581850172) (w 0x2e646f89c1036a 0x113a05ec3c107e9 0x1d340f8822900ee 0xa7c07680df1266)) (q (w 0x202c0d58827001e 0x237c4e0879104ae 0x80c21186548187 0x3354291858d06d6) (w 0x1b0c36d86e109c2 0x67459286ad0d56 0x26dc11887711056 0x183c41180490242))))) (q (q (q (q (w 0x237c1a087910c26 0x95c40581f10076 0x1c9a01dc3a31382 0x37e3b881690422) (w 0xbec5228c3d0b62 0x237c3c88231052e 0x270412b880b03e2 0xbec14b822a81f3)) (q (w 0x1dc42d88c3d063e 0x3e403b872702d2 0x17a441a88290076 0x30c46f87910bba) (w 0x270412b880b03e2 0x15c61e403b9062 0x95c40585b10242 0x1de0b4872680af))) (q (q (w 0xec123805701bd 0x7c406188df0f22 0xee4e082571016 0xec25e801f1055) (w 0x25dc41889c111be 0x209a01dc2571016 0x2f742f48057844e 0x1c1ea88df0076)) (q (w 0x270412b880b001a 0xec12b8c5a8077 0x24cc00788268077 0x270412b880b036a) (w 0x24ca061c03b11be 0x95c405800f01da 0xec007c8df104e 0xec061829e8077)))) (q (q (q (w 0x273c007403b91be 0x20944e082571016 0x273c412400f8076 0xec4e082571016) (w 0x6d412c81848077 0x3c01d829f053a 0x237c12b880b1382 0xa8405c8826801f)) (q (w 0x17a4206403b91be 0xec12d82590312 0x209c12b880b11be 0x3c14889c1045e) (w 0x15a01dc8df0076 0x178c2f48c91036e 0x3400388df0116 0x270412b880b0076))) (q (q (w 0x202c01d81f1045a 0x270201dc9c104ae 0x237c01d82950456 0xe4c4134057801e) (w 0x15c061c1f10173 0xa544e082571016 0x3c46f803b0526 0xee34c839a801f)) (q (w 0x59202bc1b709e5 0x4412f40df85f2 0x3a4071893281f3 0x3c07c88268243) (w 0xe32007c2571016 0x88c05d40f9889a 0x209c31188628263 0x56e5c180f882a7)))))) (q (q (q (q (q (w 0x27420b2c99d104d 0x11540b241858d5e 0x2c1c0c4c40f1702 0x1c62128070836b) (w 0x5920dfc4a90971 0x62407c825308be 0x6240ad40f9836a 0x2a5425c40f981f2)) (q (w 0xd84230815282b7 0x12544e840f981f2 0x59653c857682a7 0x1fc20c4c3f70735) (w 0x6d649088170856 0x2ea0e9c335001d 0x27741f041f1930a 0xc741ed882683fb))) (q (q (w 0x2fc48a4211862a 0x2fe3cb897b1946 0x5c0b380010ea5 0x218c434861b0eee) (w 0x29f402384108003 0x24bc1638aab122a 0x186c00087970016 0x5c10f823710d2)) (q (w 0x864000ccf910c6 0xebc2f188648433 0x32d404187df08f6 0xa8c10c825f02c2) (w 0xc6c4348cf910ce 0x1ddc1e981670f2e 0xb4c3a9834f0632 0x2cfc4c487bd06a2)))) (q (q (q (w 0x1ec04f42198002 0x4a40928065122a 0x59c3cb8a850432 0xb4c0eb87770ea6) (w 0xf4c1a783510632 0x459f89890f7a 0x5ac05f87528003 0x4413806902ea)) (q (w 0xd1c1df8680813f 0x10943ef833305fa 0x1740fc40bf91ce 0x8f448a80b3017e) (w 0x1ec23d8aa512a2 0x2d746198b2b0fbe 0x2fd46758ac314fa 0x1a407c8cf910c6))) (q (q (w 0x27c3bb8001104e 0x176000882719e2 0x1a402e811919e1 0x27c3bb8001104e) (w 0x1a409b80168003 0x58c0af801d0232 0x2ef4413405d81b2 0x1cb402e879702e2)) (q (w 0xb4c019405d8002 0xd3c10883170f7a 0x58c00e8137002e 0x5a4413879701b2) (w 0x1cb402e877702ee 0x2e64561401d8002 0xd3c41340338232 0x1cb400e875302f2))))) (q (q (q (q (w 0xb0c4b9405d8002 0x2a940b1805d19e6 0x1ddc3cb8033002e 0x5e40b9816d104e) (w 0x1cb4003801d0ea6 0x2c443a9401d8002 0x3234679877702e6 0x1761a780010e5a)) (q (w 0x1ef40b98bbb0ea5 0xc6410883170eee 0x1cb402e8017069e 0x3d459040178002) (w 0x25ec0af891516c2 0x1d4c3bb879709ae 0x209c0bc817702e2 0x1cb400e801700d2))) (q (q (w 0x26c2a840018002 0x7636d83e0802f 0x14d430d83bf1591 0x10e021899080bb) (w 0xe6c034c69f07bd 0x27e2b388d48137 0x1fc2059c9990f49 0x28e205fc25704be)) (q (w 0x201c30f87ff11d2 0x3d6074800081b3 0x100209bc08d0cf5 0xd4407c41d78b36) (w 0x84620f83e883f3 0x200ec01d0a51 0x2f84541421988c6 0x17fc557421f810e)))) (q (q (q (w 0x2b941eb4227841e 0x16f412883e28453 0x1c5c158873a8463 0x1c5c0b7871a846f) (w 0xd6429188408477 0x16ec066425386aa 0x9d619f807c84b7 0x294053804500c9)) (q (w 0x1a740c484b8814b 0xee01d85728313 0x12e2140c245181d 0xaf43844283895a) (w 0x1cc1d642918586 0xa5e19082ae8527 0xf7c14cc333001d 0x14e40bf429d81f2))) (q (q (w 0xaf645783d8854b 0x55a15fc3f90749 0x2f7a0abc14704ea 0x58c05b802b14ee) (w 0x1f437880931226 0xb0e13e825e816f 0xa649a8029146d 0xb1e0498a8d1225)) (q (w 0x14c11782570051 0xb0c1638093045a 0x9f45c4807d016e 0xa412f87d68053) (w 0xa612b827d067a 0x49458f8a5702c5 0x95c3eb87d50252 0x3ac3ef40b780fa))))))) (q (q (q (q (q (q (w 0x1f7405b815f0faa 0x2a05bc02900fa 0xa6430482c796b2 0x2de01480b7017e) (w 0xd22014c029017d 0xe7c489804f136e 0x58c04980e701d6 0xa405b807d0126)) (q (w 0x203c19d884a809f 0x1f405b8029009e 0x114c1c2402984ae 0x182416381d2809f) (w 0x51c4938029028e 0x187c66840298052 0x32344fa895f0b5e 0xb1c5ac80b78592))) (q (q (w 0xb1e0b9878481cf 0x1e1a167c1730f01 0x18643e942d182e6 0x39a16bccd105a7) (w 0x241449f40e78f6e 0xb6e2048b2d0972 0x32344af89f50db9 0x186442b42f981ce)) (q (w 0x21645ac800b05ff 0x291a073c0e705f2 0x115a169c31505a6 0x3961bc843301ca) (w 0xa5a0c1c18311b9 0x1dc3c842978636 0x2d4203bc3070ee2 0x4a40cb42f986c6)))) (q (q (q (w 0x2de05b80f8832f 0xa4a04fc33d013d 0x156c15f42938ad2 0xc1e2ac89c4857f) (w 0xb4a132c49b04c9 0x16dc21c42d38636 0x2c620480b08643 0x1172130c56704c1)) (q (w 0x95c23c433383b2 0x75e2da81d6866b 0x110201dc55b0075 0x187c01043398c36) (w 0x48e09181ee8043 0x7be205808307e1 0xc1a027c02b009d 0x158466a43078b6e))) (q (q (w 0xb4e16980f8867f 0x982190c61f0641 0x18640eb4261867a 0x1762ab805c83af) (w 0x8219cc5570671 0x170409140218aba 0xd0651e878c8247 0x2ff2184c30917b1)) (q (w 0xd3c00582c9044e 0x127c24e8365144e 0x179400584a10592 0x89c58b8866844f) (w 0x21a21a4c00b0592 0xd2430c8227162e 0x1cda113c00b0592 0x89a1a4c73b0c3e))))) (q (q (q (q (w 0x186443a42278bb6 0x186439d436190e6 0x291419743738e7a 0x39c03980bb069e) (w 0x4ca039c60900ce 0xcac0b08a93008e 0x83416b82d30916 0x106c1a780a31312)) (q (w 0x4ce11380b7191a 0x1b41b989f509bd 0x1cc09980e7065e 0x2ea1c2cc8d00ce) (w 0xd3c0368209045a 0x39c1c2895f06e6 0x19c03981330c12 0xe434640738016))) (q (q (w 0x12542568b290bb2 0x2c25c82d305ae 0x262420d8c8d01ce 0xd44148834f05fa) (w 0x19201cc32f044e 0x4cc09d83d100ea 0x51c0d1800b1466 0xd3c20d8c8d0072)) (q (w 0x22ca01cc351058a 0xb1401c820d041e 0xe620d834f06a2 0x1961a7820f0af5) (w 0x4ce40f86191041 0x1d8a09dc2c70ec1 0xb1409d861905a2 0x2c01c837306a2)))) (q (q (q (w 0x1e1201ccb2312be 0xd8408481bb0c32 0x32344c482d68277 0x54a0d1c00b0072) (w 0xfdc32c84b90d52 0x6220a9c33511d6 0xb9c2038677092a 0xe8c0f2834f05fa)) (q (w 0x2ca42ec81090d1a 0x27d438485a30bba 0x323403982270346 0x39c01c832f0ad2) (w 0x2c3f182d680e7 0xe464680730202 0x1ce02280c68073 0x31e3c2861f0f01))) (q (q (w 0x39e40d861f103d 0x2e0058039016d 0x2c01cc4610001 0x2de0e989270017) (w 0x4062dc82b1079d 0x1e9204dc3a30135 0x33a43d241898682 0x142421841a38f3a)) (q (w 0x68e15e81a28377 0x8262918adb0735 0x26f43b783111041 0x102c66481ee841b) (w 0x49c4994227930e 0x158c02a42918256 0x111444f8b7a80ab 0x1e9415b83ae857b)))))) (q (q (q (q (q (w 0x502162c07d061e 0x26ec16284a7018a 0x17a459583b318fe 0xabc08e85e30f46) (w 0x1d04006834f0f22 0x126c2f08798823b 0x282c4b287a314c2 0x1e7c4d9805d07ba)) (q (w 0x25bc05987a700fa 0x25f20a0c7a10016 0x7645c6814111b2 0x1d9424582d503a2) (w 0xc5418c831706a2 0x50617e82dd0426 0x27c462a8a0b0421 0x2143d189cb17b6))) (q (q (w 0x1e7403e822d0bc6 0xc7c0e882ef05be 0x1e742df81d5035a 0x14ac0d5878d035e) (w 0x8cc0a080f9063a 0xf64491828d0196 0x1e7416f82ab0b7e 0x6740d581af0f1a)) (q (w 0x1e4429585e700fa 0x30fc3a0814101f2 0x50614b8141055e 0x1e9420d82b70245) (w 0x1e44162820b160e 0xd3c3d1825b0f4e 0x1e7416f85e30bba 0x48e0a0874100fa)))) (q (q (q (w 0x2734359811d0595 0x179c0a081230372 0x4741a782ae823b 0x44c1a3411d8282) (w 0x1c1434383bf13ba 0x472089c7070dfa 0x2cac22a411d8432 0xf42e885968247)) (q (w 0x39426381e704ba 0x1d0201ec25d0866 0x1fc38d817908c6 0x50623580b280ff) (w 0x2c01e807f0f21 0x1fc230896e80ff 0x227c1f9407f8bbe 0x1fc23085ad06f2))) (q (q (w 0x6ae537802e80ff 0xaf203fc79700fe 0x118c3cb41ad8a16 0x6be5d0800b055e) (w 0x2c520eacc770579 0x2ec14d8255005a 0xb603e838b0ac6 0x6ec37e86a90829)) (q (w 0x6ee28483bf07ba 0xe2c204802d0af9 0x178c3c7830b0376 0x125403e814103aa) (w 0x24fc3d386310f32 0x16040d78ba10eca 0x3202016c5df03e6 0x186c1df86fd1736))))) (q (q (q (q (w 0x1e84180807f05e6 0x125403e85df005a 0x2e843b2893f0f4e 0xce401c8a0a805b) (w 0x1e8c24a807d0f3e 0x1e840d7802d0c5a 0xcb203fc93f0f4e 0x1e94677814184a2)) (q (w 0x1d9431887991916 0xb43d1878d1742 0x1fc49f87a7035e 0x2cc31685ca80ff) (w 0x1c0c45781af1416 0x1e9424a87a316ce 0x1e9c03f802d035a 0xd440c441bb927e))) (q (q (w 0xd3c3c841898546 0x6240dd82fd0622 0x1e9c0d7807f035a 0x1fe5d08765127e) (w 0x3bc0ec827b1371 0xd3c4c482fd05b2 0x12543d2807d06a2 0x1e8c49f87a700fe)) (q (w 0x1e842ac81a2835b 0x1d0415882af035a 0x1e7412d8ba100fa 0x282c05987a500fe) (w 0x68e3c687a3127e 0xd3c18a8bbb0915 0x2ccc3c841ad967e 0x1e3c0d18189035a)))) (q (q (q (w 0x18c43cc878d0282 0x1e945d087650f4e 0x2aca0c4c7a3127e 0x15643d082af0536) (w 0x2c3c8831101de 0x125403e87a50312 0x2e843b2893f0f4e 0x322c03f879d0f46)) (q (w 0x1154000402d805a 0x211c29b888880fb 0x13dc27d84f90f9e 0x1fe2ba8573099e) (w 0xe6a0c4c05f03a5 0x14d461b41a38746 0xd601a80a4835b 0x1e043c283ef0ef9))) (q (q (w 0x6be36d8522814b 0x97a079c0f30ae5 0x6c26d41bb8016 0x1db400587708037) (w 0x75639f82b1056e 0x79e1db83bd0a45 0x7260e781c909b9 0x2c720f9cba10971)) (q (w 0xdac345420b885e 0x108c210833f007e 0x27441d681e70712 0xe8c0d182b9097a) (w 0x1abc1f086db0d3a 0xe04218403f87be 0xec44d341e7880a 0x46c5cc8a1c8423)))))))) (q (q (q (q (q (q (w 0x95608783988467 0x96e2ae81fd18c9 0x22da076c0ed1231 0xf44559427b8792) (w 0x6dc3be42979322 0xade2ae85590176 0xaf627581d90f51 0x1de2131c26306d9)) (q (w 0x118c3bb42c58bca 0x16d430f85cb03aa 0x195c49d42c78b36 0x1ddc056c0ad08b2) (w 0x1bb41df855b0eea 0x187c2b580a5058e 0x166c2da83390efe 0xa0438c40a58f0a))) (q (q (w 0x12542f789910972 0xa0630f83bf0da6 0xacc3bc84971739 0x1dfc1d785c70bca) (w 0x1d9c140805d0be6 0xefc37e86ed0ee6 0x16d42cd80a50c3e 0x125c16242818f0a)) (q (w 0x1d9c29a8b9d0efe 0x2c142f942b38ee6 0x171c15182a70566 0xefc37e86ed075e) (w 0x1db42da859b0c3e 0x29414087710016 0x7541d740a58f0a 0x1c7a052c785014a)))) (q (q (q (w 0x104c2ae876b056e 0x1df42ad87750ad6 0x5742c442818ab2 0x1db42f3876f04a2) (w 0x104c0ea84bb0502 0x16d42c0861f08c6 0x15ac2ad87750f0a 0x155c3bf85590efa)) (q (w 0x1e142cd80a50eee 0x5760e084b8814b 0x23ac04f806f17d9 0x9840cd409f83ca) (w 0x18a40c6864b00de 0x2c0c04f82350472 0x38c388406f83ca 0x1784066409f81d2))) (q (q (w 0x177c06641c18b7a 0x45438841d58b7a 0x87c0de4235822e 0x240c5bc41bd81d2) (w 0xbc58b827d11d2 0x40b1809f037a 0x70447485bd019a 0x2c5a0dec5b904fa)) (q (w 0x144541821f805e 0x7040b08163013e 0x16f406688e90b72 0x199a130c27d0002) (w 0x33455882818bae 0xa9e1d1827d0b7a 0x1abc4e88ce70501 0x2a0c42b82a70da2))))) (q (q (q (q (w 0x3a404f823500a2 0x223c0b0816301fe 0x40de84bb04c2 0x194c47485bd019a) (w 0x754444827d0382 0x175c06641bd8b72 0x2eac38842358b7a 0x9860478089013e)) (q (w 0x8fc01d851f05d5 0x21c39d80bb07f2 0x19c307860300ea 0x6f4130821e8503) (w 0x42de80cd11d2 0x87e13e81c10b72 0x292c10b85e3103d 0x115c1b383ad0d36))) (q (q (w 0x2ec04f87110866 0x183c040807b00ea 0x215c1d180670c16 0x33447481bd04c2) (w 0x75444480010b7a 0x8d433381c10ca6 0x16e410f888f04fa 0x109c5298398842f)) (q (w 0x141c388835b0152 0x1a3c36381ad011a 0x27c35486d30176 0x90c11f86b90c96) (w 0x66c140869b132e 0xfe410481a30076 0x223c29a82170e76 0xe8c11a8667043e)))) (q (q (q (w 0x6f4033826110ae 0x70432981d51112 0x183c30187a511d2 0x42df85b90c16) (w 0xee2de80cd04fa 0x2c5c00040a98072 0x55445884fe8337 0x556017837907da)) (q (w 0x289c21f41bd913e 0x334000819b037a 0xe447440cd8b7a 0x2d32066c27d019a) (w 0x317c013802b01be 0x11f206fc1b700ae 0xa41ea80df0312 0xcec00040df8996))) (q (q (w 0x23220c4c25f016e 0x4400041c187ee 0x3c05b818911c2 0x2dc00887de8313) (w 0x460c4829903e2 0xd4405b805f0001 0x2cfc4f840118022 0x2cfc0ec87b280bf)) (q (w 0x17e02f83511312 0x76466840b78bda 0x1d820c4c3511312 0x1c440af817901aa) (w 0x144206ac08d010e 0x9020eac55d03fa 0x79c14641fd8a06 0xd3c1a882fd0546)))))) (q (q (q (q (w 0x4f20f3c3d70cda 0xe6a09ecc970c62 0x2f2104c3f700ce 0x1bca029c3f500a6) (w 0x2e205ec00b13da 0x2c0db846703ea 0x2f9c0ec81ea842f 0x6dc005801f0456)) (q (w 0x284c29780f083d7 0x7c115826d03da 0x2c3ec81b7042e 0x2c5f5882683db) (w 0xe0c1d24217836e 0x6cc41283e10d3a 0x3c07c82bd042e 0x19c02b8367036e))) (q (q (w 0x1f6400f81ed0996 0x132c48585d30016 0x2c3ec801f03da 0x6cc2e9898a8367) (w 0x242c0db801f194e 0x2c3ec81ed0996 0x2c3ec81b7045e 0x2c061401f85ea)) (q (w 0x64406b8a628187 0x324406bc00b03f6 0x258c0f4802b0186 0x7b42658057003e) (w 0x30e00587d9036e 0x1e4462f8085089d 0x8bc64880e10726 0xb34160874d187a)))) (q (w 0x15c4b1802b036e 0x132c00f81e901e2 0x30c00587d903da 0x2c3ec81b70456) (w 0x24cc01e8826803f 0x2c3ec80910116 0x15c01f03da 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,214),(2,14499438098204019736582),(5,1581239),(7,12885426239),(8,63),(9,657604719695413264),(11,7711446172624418381967),(12,1974493),(13,487303957775044286252062520018199237984328),(14,316948317427501617192095957034),(15,1089998115698114606),(16,36574175471417937138941999),(20,639039),(21,8523328107791589572654),(22,121509457936414),(23,1094496220117393614),(25,102815008792711),(26,64080743203938902759145617),(27,1982578),(28,249),(29,136347428249630),(31,95791751161135959993888264363005722800511444966457358),(33,16979796113),(38,37783101309046414865981457),(39,15436669079),(41,8634058125027579355278),(42,38689980141187128122269722),(43,1040455772025577647),(44,85772108693569),(46,37783285817038243526852668),(47,9298244509315624296623),(48,968372336846889098),(50,132505111371949),(52,1508776251833040958),(55,18180337976085584042765346105809986261731377621192816791379986),(56,1116998272919207993),(57,465519862226156918735029526667),(59,105563720745104),(62,204),(63,4103674715520135533944082664971462558859264044),(74,76171477090079192823070872),(77,2596440616366093216515752364326926),(78,1080969473349263407),(79,9150553421901131235448),(82,74959156763271189135605788),(84,7986405406),(85,1053944579131539622),(86,129208120172751),(88,132506923491535),(89,1135043456143466526),(90,87421241958547),(91,8892384591956231446653),(92,475424290009662509040782098496),(93,11677450286),(94,7932942225441410826304),(95,12214329398),(96,8929174493463661822102),(99,1117024659453255708),(100,6369256027706776000641441565368346),(102,16174211127),(106,614071155856915004781746462737),(107,5030616993865876554747850454548614),(108,113648177664763679797084214),(109,1058472920455184591),(111,599233709697832062657223712831),(114,8966158069548157690003),(115,1117024661466521658),(118,968389382498607239),(119,37783396492997435882717244),(121,21269940117223319196903894327600021552),(122,10671546503),(124,1572993),(128,38690090862212005377794073),(129,623997044324487282064853745838),(136,14832853201),(137,63307079747301531581094337007936045104),(142,842269348190101534),(143,118208171483271),(144,7932964730244871307328),(145,14429692049),(151,113812742332555),(152,91280319343272200707031054),(153,1135043458022514746),(155,118209245339783),(156,8929264587446643253417),(157,76171477202652687275352091),(158,16175030425),(160,37783396492986988307603485),(161,7932942212247070113857),(162,112712559599764),(166,16711811229),(168,11693407055853687609605208276125465695437935886367),(169,264946674384318914057694560270),(170,8966158072847431033040),(171,316948317427267393174611607566),(173,14765686929),(174,14765645977),(178,132506990739668),(189,80273610948643),(190,1819518574713471015),(191,247605539200129040543652315146),(192,86871888822416),(193,132505379897513),(194,15827788350986566361114),(195,94018043199622),(196,1117020813645938808),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(203,842260551895662620),(204,117570471175457090184601610),(205,1974492),(209,100949364703452945466384398),(212,8080642278820653785222),(213,133605495595214),(214,111225787599531549674766416),(215,15680227917992938979402),(216,9150679559528296947890),(218,6125867125761287662362824324538382),(220,127005338247303),(221,12953542719),(222,1094501717876883671),(223,16980246733),(224,132498466873425),(225,139104395911376),(227,9150427321111833264248),(228,108203214782563297027104809),(230,139104932995265),(233,12886196287),(234,11693407059938405504368151789711289385259557576738),(235,37783396492997436956704830),(237,1049460222970757265),(243,2152196155838412904143358290949064406358769686),(244,1040432681274720431),(245,601709287545101041937327448128),(247,113813010768017),(248,105565331505198),(249,13960282269),(251,131957100494959),(252,1507457),(254,1349348909589096857882681025443643410027397137),(260,12323366372182564921418),(261,1094495120403849351),(262,1135009371148263485),(264,1058459725174530187),(268,153),(270,1085494518219399370),(275,9298140911678505844881),(276,316948317427298931567753478166),(280,38689869474233485082574874),(281,120407194837127),(283,9150269686871960772624),(285,711652313672458256),(297,1630431715351429187),(298,12765556771658043711519),(299,516155),(301,316948317538168560939061084207),(303,12550848575),(305,4505254168113135039341533031769144145050140706),(306,37782879876059936313393181),(311,1139543210769096904),(312,86869069873182),(314,10603716663),(315,127558852501670),(316,66498742214450520209424524),(317,132506722214093),(319,118210050646163),(321,16980246685),(322,5387097863744825860121),(323,38689980141187678482087983),(328,8080538682834816122944),(329,12322780866295170981919),(331,10268844173),(332,12885418031),(333,16175046861),(334,1927646201550585903),(338,18777556488058128429460754557214982154),(343,105563720745112),(346,118208171556999),(348,316948317316753594907674402878),(349,2028399433919380983149711151349784),(350,9150666051479267647654),(351,12322933991431280402446),(353,12549873719),(356,138555110064257),(359,1080949679992283153),(360,1134992876326035473),(361,9150436343705391923329),(363,9298276004824792498305),(365,16980517071),(369,1414163272303001642),(370,1414163272303001626),(371,1414163272302936090),(372,1414162721943142426),(374,788217355763310608),(376,6936818046562083356826),(379,1116971880478679065),(380,132506923630797),(383,1117005965943611470),(387,13208413754460270542886),(388,114852675792886373519155245),(390,123617277192009961460531234),(400,544997684231520312),(409,76171219020328988810092713),(410,264946674421302480245042307086),(411,968376734893449369),(413,7932942225442484772927),(418,8855148803289835233310),(420,1117024658647949328),(421,109412398870107956041179215),(430,14020394759474402648156),(432,1135043460169998426),(439,1468229558448218118),(440,1117021364273741935),(441,1135043455203942416),(442,1117024664687747178),(443,1117024663614005338),(445,1117024659587473438),(446,1117024664419311718),(456,109416162059945487457017935),(459,1558296054712647754),(460,1558295504352788506),(461,12322920481182758551566),(466,12322920481182758518798),(468,12322920481182758551622),(469,986403780873633931),(470,12322920480632667160590),(471,4612231017211600814136),(476,316948317427298932117844934678),(477,11437499272096421175334),(479,1860057022767939646),(487,38690090871222506388701240),(489,16711688361),(491,1945625415687979070),(492,1891582220159533118),(494,1873567821650051134),(495,1927611017178497086),(496,1909596618669015102),(498,38690238400125353480118301),(499,37783285803524145908678718),(500,316948317648898581472310083646),(501,8043618173089699971210),(503,544999334170386494),(509,122407908650548009959440401),(510,6774904225824438300009259652792334),(513,12483674158),(518,1089990971020664967),(524,126457662529583),(526,18136064199188363872485390),(533,4722830383871055749134),(534,7637740263871517638790),(536,38689980154698477364133914),(538,132505983910093),(539,38689869474234035106930714),(543,16174997712),(545,133055739748507),(549,38690090871219207451164728),(551,864770297587556377),(554,1761484),(557,12214722614),(562,16711868620),(566,16174948505),(571,120407194738827),(573,131955220668463),(575,121505766801544),(576,127006881923177),(594,74962293083605374617436312),(607,194620672491619),(608,1693423836756623461),(610,14765711505),(613,16242262243),(617,1116992773615968284),(623,810742502202146832),(625,9298212957725321977899),(638,11437499272096421175318),(640,9150639005139001606187),(647,1135039612953878697),(648,500916415749506919409726149589796422803490),(679,100616455315603),(707,21270102388880153671922322583323131918),(721,810742502202245148),(724,11745443855),(737,940873120095347696467414843449),(738,1135039612953886909),(743,16980353239),(786,8929043885775195013239),(788,14315123789751604543522),(789,14942159955973048975366),(791,15089887040847405711394),(792,14832853192),(796,3547451),(799,91279175645139630714904614),(801,932341340804661275),(805,3187043),(806,968361341193633816),(808,14430118033),(810,163425616307353245215308726278),(811,14228791503),(816,3547439),(817,968374535870169230),(822,3547447),(824,2744635),(825,810742502202212376),(829,118208171458695),(831,80273610948675),(834,8855274904080005603375),(835,3547457),(838,1053941280395296874),(840,14942313105852063088706),(841,15052993570294320398402),(846,3481935),(847,3514703),(849,80273610948709),(852,3416411),(855,3514715),(859,1035908187906162790),(861,9297843626821280489496),(864,3449191),(865,3481959),(866,2941275),(875,1080950782457741424),(877,3481963),(880,3449203),(889,118209782210714),(892,1080944184179867760),(893,702641815480746012),(901,3383667),(904,1116972981198831736),(906,1053922586415644778),(912,14832820381),(930,684627416971264024),(973,75264524642109965081100456),(981,106115422945461),(985,98967791960232),(987,1974479),(988,927821796849270862),(991,981864992377716826),(993,114363102478407),(995,1116971880478384153),(996,12322906976431257542726),(1009,16980123805),(1011,1116971880478400537),(1034,14430101702),(1070,1022435325195247754),(1100,864786795631353905),(1102,13208400242012188368963),(1103,1810641),(1104,118208171581587),(1108,113813212225695),(1109,136355684073591),(1121,118208171548814),(1125,9150666051479267770566),(1129,1058448728514674830),(1133,100617260548135),(1134,16175136980),(1139,136353804632183),(1143,932354533937168400),(1149,14020088512500382261301),(1150,8486326530506415587462),(1153,13826056343),(1155,132506990739663),(1156,1040449725315334286),(1157,1044962122311065775),(1159,118208171557017),(1163,1035926881885814886),(1165,819734300642762777),(1167,6973580914923319853086),(1169,3449143),(1171,12215107647),(1172,16712081628),(1176,1134987379708313724),(1177,864771402066083904),(1178,837749804301860922),(1181,1040449725382910154),(1183,16980353224),(1186,3481903),(1190,981870490875461722),(1192,2040012),(1193,7932924197847889428614),(1195,819735405792378934),(1199,16980123821),(1201,1040432131183337622),(1202,3416445),(1204,113812004135051),(1205,819739253143093302),(1206,12215066743),(1208,1080977170870689822),(1210,96217939001483),(1212,968374537145278527),(1214,101716571013289),(1215,7084265876919165763648),(1216,824241204979908742),(1217,842260551895662682),(1220,1581237),(1224,14765203601),(1226,120410952949907),(1227,3383631),(1231,1135022013384884302),(1236,2028404386284037923462673126735878),(1237,954877484105007302),(1242,1044962120432017583),(1243,1040432130981970062),(1247,927847088032440384),(1252,13208413754460270772294),(1256,12765628834750780792858),(1258,7600842272124739649670),(1269,1116994424628682904),(1271,120409073901718),(1272,1135039612953886892),(1273,9298244509315087302825),(1275,9187532497135450030186),(1283,1094477526070509718),(1286,3416435),(1287,3088755),(1288,846779545692618803),(1303,936836143399403659),(1307,113810125013127),(1311,111829992263922432835280951),(1312,1134993977985957913),(1317,3416427),(1326,14698094737),(1328,14020088508102268911676),(1333,7084252354570109820987),(1334,14430118095),(1335,14832853207),(1340,16174973137),(1341,13577366650333239574576),(1342,87421510361227),(1345,1040449725315760270),(1355,1802441),(1363,14765629585),(1368,13356005721448725102666),(1369,1671321),(1377,102815008792718),(1382,118209782210702),(1386,139104395854029),(1390,1581113),(1397,128656685785135),(1401,544757697475296871805571211404),(1403,16175038676),(1405,2454431560583041301546289728946210),(1407,916182623360171380288575553618),(1408,10671472667),(1410,12953518141),(1411,1745104),(1412,1121528814205984976),(1419,16175038679),(1425,12953428125),(1427,9150666051477522112583),(1437,10671472663),(1439,12953542829),(1446,8929264565456209174663),(1447,16711688345),(1457,1044962122311327951),(1459,14020088512500852293692),(1460,9187564043225576104141),(1465,9187564043226314367183),(1466,133055538421906),(1468,1117024664487215302),(1478,76171219011303095642980518),(1479,2535600817311215543840439949131810),(1481,6715331001493094449206),(1486,2535600816102142132265419658395682),(1488,14832697501),(1491,111830250545372059864416338),(1492,936862535235526815),(1496,132506923434189),(1497,8671010164368872169677),(1499,6899902026121131114550),(1501,12953395353),(1504,7121294492848293650486),(1507,66498447057536491931697290),(1512,96217938968721),(1515,968387731083485319),(1519,788210208669253766),(1533,1044962121573064870),(1536,13060772240176380764199),(1539,7084337941660231131200),(1541,15385116045458291703858),(1542,716156463526002742),(1544,963870386017198219),(1555,927828394320977935),(1558,7933045820878834753671),(1561,102815008792726),(1568,11745288327),(1571,842253403929231450),(1576,851283146326794409),(1580,932347937874485393),(1587,1094503917638443174),(1588,837755296490397713),(1589,1053944579802652841),(1591,136905372827879),(1603,9150670554526656077992),(1608,11745411211),(1610,7121294485151041167390),(1616,14765711567),(1618,9150454358654328348824),(1626,96217939001489),(1630,601696894284332867983982583872),(1638,96217939026059),(1639,9150639029324163661929),(1640,1116991675178483832),(1644,124806650757288),(1646,1974480),(1648,74962256293718160435437736),(1649,16175169681),(1664,76169300342752747478810766)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c01ecc91012d 0x2460058cbc810b 0x2144b1859103d5 0x6dc00f80910056) (w 0xf2042c00b0fb2 0x24404289b5004e 0xac3ec81b7003e 0x6ac58b402b8016)) (q (w 0x6dc015822e807b 0x2e2015c00b0fb2 0x32440dc893304ba 0x6dc00f802b0456) (w 0x1e4200fc00b0fb2 0x1cc0b0402b889e 0x1d442ad875c80e7 0x1d62042c65714f2))) (q (q (w 0x15842af8751043a 0x15dc17c83c50eb6 0x25e2f3874a8123 0x25942f885330af5) (w 0x24427a85c70dde 0x116404284550c32 0x1d445d987588123 0x155c2ad85590eb6)) (q (w 0x115404280910eba 0x1aec1f7408588b2 0xda048c7610bb2 0x1d6404880b98bbe) (w 0x118422a83a71276 0x1c5a048c7510052 0x7fc0c683fb154e 0x149c13485a50396)))) (q (q (q (w 0xfbc19083e70ae2 0x1d3c3a184f70a6a 0x1b6c1df86d30eae 0x1d6c2af861907c2) (w 0x11843b085b70052 0x30e22a83c30742 0xf14061857b0eb9 0x11643a8865708aa)) (q (w 0x30e2eb87630eb2 0x11643a88657087d 0x3c61a8807081c3 0x13c183819d053e) (w 0x1d64230876106ce 0x1d7419083ed0546 0xf8436180c301c2 0xa42eb87630c32))) (q (q (w 0x157c22c87510cae 0x1d843ac85b70eb6 0x1f0c4e4404f88c2 0xa430f83e10d86) (w 0x16dc22c87510cae 0x2bea061c4610ec2 0x17cc29282670402 0x1bb437e86db0b8e)) (q (w 0xfa41df83e10876 0x166c30c83af03ae 0x9bc2bd87630a66 0x157c1da874f0e86) (w 0x1d6425e87610b6e 0x85411580ba81c3 0x80c0ce838900fe 0x13744e4852303ba))))) (q (q (q (q (w 0x1b0c36d801b003a 0x167c2ce83a10da6 0xfbc06183bf07c2 0x3843ae861f09ee) (w 0x16dc0278037097a 0x117c3ab87590abe 0x11541da84610ec2 0x11643a886570052)) (q (w 0x117c4d5401b8eb6 0x116432b801b06f2 0x2443ae401b8ea2 0x1d4432b801b0162) (w 0x17943aa401b88b2 0x166c00883ee809f 0x1d8401b85d90ec6 0x1fe23087590bbe))) (q (q (w 0x1fc3ae8a791761 0xefa03fc45908aa 0x166c2e386ed010a 0x186400880370b6a) (w 0x24fc3188763037a 0xbe427a8b17092a 0x11843b0845508be 0xd343a6408580fe)) (q (w 0x10843258afe8123 0x16d41038b9d0c52 0xc3404840c38b36 0x30c0eb84970d26) (w 0x1d3c3a182fd04ce 0xf6437082a30eae 0x140c0e7861f0b6a 0x2e7434882628123)))) (q (q (q (w 0x17d42f984970a7e 0x1d5c3a787430122 0x1b841df86fd0b36 0x73c30f85b507b2) (w 0x1bb42e3804f0a06 0x16d42cd83af077e 0x147422a83b5006e 0x1d8430f807f09aa)) (q (w 0x2143ae855b08c2 0x1d8a027c5df0036 0x25a027c04f0bb2 0x1c5a027c04f04ae) (w 0x58c3a0407f82b6 0x3c2042c0670526 0x161c04280bb1216 0x13d427483671206))) (q (q (w 0xa8c376869d0b8e 0x18641d183bf07c2 0x1d542da859b075e 0x17a401b84cb0ec6) (w 0x11843b085e30bba 0x13c3ad856107aa 0x592042c0110036 0x17cc27a875d0a66)) (q (w 0xda02ec5c700ba 0x1742cd80918bc2 0x1bb4230876108b2 0x158400883bf0dfa) (w 0x17600d804f0eb6 0x51425c83cd15e5 0xc2c182873f0e9a 0x116422a805d05fa)))))) (q (q (q (q (q (w 0x117c31880850e96 0x1742da809080bb 0x1d8a02ec4610ec2 0x17602e80978bb6) (w 0x1d8402e8619012d 0x1a743e4405d88c2 0xfe446583e106ce 0x25e2b0856b0c3e)) (q (w 0x16d458b875d00fe 0x11642eb80370996 0x1d5400884610ec2 0x13c3ad801b00ba) (w 0x3ba03fc45f127e 0x1cfc01b80c38616 0x2c5c24a8ba102aa 0x1d8422c845f14f2))) (q (q (w 0x13c3ad856108c2 0x2143a580110036 0x38603f876300ba 0xf8404b86db0721) (w 0x3ca04bc6190ac2 0xc1412281130b86 0x25c2dc8749003e 0x48c38b804d07f2)) (q (w 0x1d7429a83e50e7e 0x1fc3b1861901c2 0x1d2c02e87550746 0x11843b0845f010a) (w 0x6c027875b0ac2 0xbc553401f8022 0xf9c1fc87170bc2 0x6c3ad83d508aa)))) (q (q (q (w 0x1d8427b85b7009e 0x17600f875908c2 0x1d7402e85d70ec5 0x17743b1405d8022) (w 0x1d7400883ef0b36 0x17401b84610ec2 0x149203fc01f0eb2 0x1a4c317853903c2)) (q (w 0x167436d89c906d2 0xf8436082690392 0x95c1ec844b07de 0xdc25e807f0e96) (w 0x1d7430f84f700ba 0xed43ab874f0e86 0x13c3ad856108aa 0x7c3ac85b70036))) (q (q (w 0x17d202ec4610ec2 0xaec57d83050876 0x7242c48251049a 0x1b0437085c70612) (w 0xf641f486ed0dfa 0x18641d7859b077e 0xdc25e8ad50ec6 0xed43ab874f0e86)) (q (w 0x95c3b087590b6e 0x1fc1ea803c80ff 0x17422c8a790e96 0x1d6c00d8561003e) (w 0xf62308455009e 0x116402e8a790385 0x12f41d181ae80ff 0xdc3aa83e10a66))))) (q (q (q (q (w 0x178c2f480110af6 0x1d6c3ac85b70ac2 0x6c3b087630c32 0x116402e8a79003e) (w 0x118403f804f007a 0x171465289f08037 0x1a43e4401f8016 0x19340af403d8ac2)) (q (w 0x1762f18036809f 0x61a034c111005d 0x54203fc117022a 0x1ba042c56303ca) (w 0x1b6c1288249049e 0xf5c1f080850cc2 0x1ac3fb406f8ac6 0x175c01b406b8e46))) (q (q (w 0x25e2e78b16810b 0x186427180e18002 0x221410980390a02 0x446070888481e7) (w 0x2cfc34689f70f55 0x222c30c888907a6 0x3ce07c80f30222 0x3e40fc895f13ed)) (q (w 0x186c445856b06ea 0x38407340f381e6 0x177401c80f303ca 0x29e421a8b1681e7) (w 0x118422c82c908aa 0x2162079c00101e6 0x187c403411185fe 0x44e07c800b1006)))) (q (q (q (w 0x4563b186190ec1 0x51600084610591 0xb5a0a8c34f01f1 0x2eec5a78989190e) (w 0x27ca0aac4d501f2 0x3e400582d913d6 0xd440aa82730072 0x64494415581f2)) (q (w 0x220c30c888082cb 0xc5c169850f031b 0x336408141af81f2 0xc540d783d3122e) (w 0x40e07c800b062e 0x3e20d7c98901f1 0x4f404a41898312 0xc9c3c2826506c2))) (q (q (w 0x3cc00581110312 0x3e410981030266 0x186444481550b8a 0xe6a088c7b702ca) (w 0xe8c173806d0ce2 0xd8409d83f7133e 0x25416b813d00ca 0x3e400586051312)) (q (w 0xb5a036c1330ad6 0x222c0368323064e 0xdcc0c6850f0222 0x3e40aa810302ca) (w 0x1b617e80f30426 0xb5a081c3330335 0x83c67141118072 0x44603681af0222))))))) (q (q (q (q (q (q (w 0x106c07c810306a1 0x3840a8811100da 0x4021801a80db 0x31c0b381690692) (w 0x13f2070c06d0072 0xba433a892315ba 0x5840b180ff0196 0x39c12880f300ce)) (q (w 0x3e408980850bba 0xd42081c06d0072 0x6740d3837d057a 0x181433b8945044a) (w 0x132c08980f30c12 0xe407c80850b02 0xdda081c10300da 0x40c17481090bb6))) (q (q (w 0x3cc06380e106f6 0x2142ee80e704a2 0x1f8c03680390226 0x1b6036814501f2) (w 0x1152063c2d903f1 0x2ca070cb170536 0x6bc06340b382da 0x2063c0f90016)) (q (w 0x176401c82c901c2 0x1ecc05d406d80da 0xc94194860900da 0xd42073c0f902a2) (w 0x17640a8831b18d6 0x182403680bb01ce 0x31409f40e781f2 0x2540c3807f0032)))) (q (q (q (w 0x23744be800b011a 0xbe4031822f171a 0x32440ca8bbb003e 0x7642be841b03a2) (w 0x182403680bb03f2 0x2cc07382c901f2 0x7642be841b06e6 0x3e45dd811503f2)) (q (w 0x31c00cc0e70592 0xb5c2368064803f 0xb2407c801f1312 0x6601c801901ce) (w 0x64444809b10e5 0x18e04681c6803f 0x9d40e9800b100d 0x9644bc886680cb))) (q (q (w 0x6ec4198331100e 0x19404680870e22 0x1cec03180d480cb 0x223a031c8330102) (w 0x1b61fb83f919ba 0xec03685e9003d 0x1cec031800b100e 0x24c040885706e2)) (q (w 0x1942f38067028e 0x20cc5dd8760803f 0x1cec3d2817102da 0x19610c82ae80c7) (w 0x8ec0bc81710e81 0x1fe18282e680db 0x16f4128821b0451 0x26e00c833d0462))))) (q (q (q (q (w 0x132a059c42f006d 0x641a340c58b02 0x35600c85cc818f 0x17da073c0190b8d) (w 0x642fa40f38032 0x40e12e803681f3 0xda088c0190771 0x641df4113940e)) (q (w 0x4ce00c83ce822b 0xf6209dc01907ad 0x641ee413d8032 0x51600c83de827f) (w 0xae20a8c01907c1 0x16045a641558032 0x5a62c0844282cb 0xa1a0c4c01907d1))) (q (q (w 0x64260418d8032 0x6be00c842a832b 0x18920d9c0190861 0x6421b41b98b02) (w 0x6f62c088aa8377 0xda0e1c0190895 0x160420641b18362 0x3062c080c0838f)) (q (w 0xda09cc5810271 0x640da402f805e 0x72600c8230836b 0x720e5cc67006d) (w 0x640ab401d8032 0x73e2c08b7482af 0xda072c0e5006d 0x6402a41ab8356)))) (q (q (q (w 0x40600c810080ab 0x37a0ebc01903cd 0x6401f40df8b02 0x75600c81d4807f) (w 0xda0f0c01904b5 0x6401e41e78416 0xde0348036807b 0x4c200cc01900dd)) (q (w 0xcc400740699132 0x17742f3805e80df 0x1a7c0d18c468263 0x1ee437c814507f2) (w 0x7dc2dc80130e2a 0x7c12f827f12ae 0x32d403380870126 0x179c005813702c2))) (q (q (w 0x51200fc4610262 0x1584008849b030a 0x4c42ee89308263 0x2edc0cb80ff0b7a) (w 0x179c38a89830016 0x4dc094842d0f72 0x7e02e801f024a 0x56409889810371)) (q (w 0x3fc2ee8bdf1262 0x1c543dc8983032e 0x63c0c9842d0bce 0x49409481370322) (w 0x82425c412580ba 0x15844e8849502c2 0x5e417641598746 0xcdc3a2801f1266)))))) (q (q (q (q (q (w 0x6160928161026e 0x195415481a10511 0x160c2c2801d02fe 0x55407c853b0b42) (w 0x126c083810501e6 0x5640c286fb0622 0xb7410985dd1262 0x1a8c33f8933024a)) (q (w 0x1abc34f81150dfa 0x158409e8923028a 0x1ee41d1801f00de 0x4dc6238137085a) (w 0x179c38a401f80ba 0x7e13f8137003e 0x7e00f85bd00b9 0x7c13f895312ad))) (q (q (w 0x7e0928975026e 0x41604381f50459 0x41e30985630175 0xa5464880d70455) (w 0x35e62085d90bba 0x1c2092c2510221 0xebc07782a3160a 0x1fca0aac8071012)) (q (w 0xa8c17e8311069a 0x173c40483af01de 0x116c24a8461100e 0x2a9c39141598eda) (w 0x118c00d817f82e6 0x2fc0ac876d08aa 0x86407841598002 0x116c2e083af0546)))) (q (q (q (w 0xe440340f1924e 0x48c48d40f181e2 0x1e340ac87490002 0x1a7c0d187fa830b) (w 0x176c400806b07ee 0x574141814512d6 0x2fc2ec804312da 0x3c440484ad030a)) (q (w 0x1ae0ac845b0f1a 0x3c61b283cd04f1 0x11246088017178d 0x57c078836308b2) (w 0x128c54b84b902c2 0x116400040178236 0x58c0e3800082bb 0x86400b8b9301ea))) (q (q (w 0x574078806b02b2 0x5640358a970972 0x5340aa406b8432 0x1ac24a889f095a) (w 0x56405f845b0432 0x1f6553807c80d7 0x1d2207ac06b0109 0x5560b9814d8432)) (q (w 0xd74048849b0ff5 0x45437e80b91002 0x1ac3a4880312da 0x2fc0bf8af708b6) (w 0x1db41b180f51012 0x5cc559874882b3 0x5643b6807d0e46 0xd4407d80a680fb))))) (q (q (q (q (w 0x1f455983c907a2 0x1ac0178000814f 0x3d403e849f044e 0x1fe20aec95102b3) (w 0x200c2ad80ef006e 0x2fc2578b070836 0x1f424a80f51012 0x201c1a782fd02b2)) (q (w 0xd201bc7f702ba 0xd6318849d082e 0xb6401a8227006d 0xd444c4815d13d6) (w 0x564053807d01ea 0xd40aa8722806b 0x59c0a640358eda 0xd601a878d0eda))) (q (q (w 0xde40480b90191 0x264407d829708fd 0x5dc39181750e92 0x1f63b680350fe6) (w 0x1f5407f8bb7006d 0x4ec5e8815f0c72 0x116c035896d01ee 0x5dc39180bf0062)) (q (w 0x5ac3c681750e92 0x3d43b680350fe6 0x255c05a80fc8063 0x1d2403a807b181a) (w 0x1e340bb872302ea 0x1db401a87f302d6 0x28201bc03100fa 0xc401b889f052e)))) (q (q (q (w 0x5dc3a487231322 0x1db401a87f302ea 0xc409180008063 0x2e3c37e80f2806b) (w 0x239c40181150266 0x111439083870306 0x1eb424a8ba10956 0x3d440480bf0fea)) (q (w 0x201c0e2845b0062 0x3640e58800806f 0x1bb407a880906ba 0x15e4401407d8dfa) (w 0x2024079853300fa 0x1f637e806b01ea 0xa8c1e980370335 0xd3c17e8bc106a2))) (q (q (w 0x1c8c0bc87f30062 0x7f2050c2190e92 0x14d40d68a7b11f6 0x125c06c81cb1002) (w 0x1bb437e807d0932 0x1fd43d687fd0da6 0x5e43f9806b08b6 0x202401880170ff6)) (q (w 0xfdc40381c501ea 0x1d240b6878d0972 0x19c33d407d8432 0x2fec07883fd1726) (w 0x4540e588e708b2 0xc8403e87ff132e 0x12e41fb80a11006 0x1fc44038037152e)))))))) (q (q (q (q (q (q (q (w 0xa8c0e881d907a6 0xd4417e8bc10632 0x1ac22d80bf069e 0x5c3fd81790fe6) (w 0x1d24391816d0f1a 0xc601a80310432 0xd601e8b270695 0xba01bc7211941)) (q (w 0x26c0ab403d8946 0x88a035c5bd0aba 0x664314819f0472 0x88203ec55d029e) (w 0xb841338313040a 0x12fc0be85888137 0x26c171818d03be 0x69431586b90cfa))) (q (q (w 0x4340a5810b034e 0x9440358111051e 0x4ec31c866d0cc2 0x16f42ae813d0dc2) (w 0xeec600858880d7 0x1f435c826704d6 0x7240ef81e30c56 0x3440a480550376)) (q (w 0x19b4370806b01a6 0x157409d813d0cc2 0x71a02ac2510b7a 0x44c41386f3025a) (w 0x209a011c023004a 0x2a40a8406b83ce 0x1ac41481a30d3a 0x3c0a380b9105a)))) (q (q (q (w 0x301c3ec856900ce 0x25fc03d872707f2 0x12040f0406b8fe6 0x6bc415806b0b7a) (w 0x9c033800f0fe6 0x1f642b5809d004a 0x1ec39383f9180e 0x209a011c02312fe)) (q (w 0x67413b4027817a 0x78433084f500d2 0x2742b4800f0276 0x1c9c1fc87d90ad6) (w 0x9c3f981470152 0x301c011893300ea 0x20aa007c06712fe 0x9c3f9800f035e))) (q (q (w 0x8c4998075013a 0x19c2b58c070fb2 0x8e0988714801f 0x4fa013c6e10279) (w 0x1a1c06340698d52 0x4ac49a406b8276 0x29ac41a4075824e 0x259409f407d841a)) (q (w 0x54204dc55714c2 0x83440540a18d3a 0x2e8457b407d80fa 0xa32053c36306be) (w 0xc6c02f40a99676 0xd645d3405f869e 0x203402e80b586ae 0x4f400e86e103ca))))) (q (q (q (q (w 0x16e419e835906aa 0x1f6a05ec213020e 0x177442480bd00be 0x2dc3cd40bd8a3a) (w 0x143c13e805d018a 0x211c0e688490a3a 0x79400e40b7817a 0xd641aa8403020e)) (q (w 0xeb205ec80d04ae 0x7434f81dd0b52 0x20dc2b080bf828a 0x95c06680bd0f6e) (w 0xd541a980b7101a 0x33405f40b786b2 0x15841ac835506a6 0x31e05b806f017f))) (q (q (w 0x2c2442382ad0151 0x19c10d83f70a66 0xeb41d482530f26 0x1a7c3368a4b0526) (w 0xa7409d813f003a 0x14741ac835506a6 0x7c42b0806f1046 0x33405b80c704fa)) (q (w 0x5c439440a9906e 0x2da423240c78f26 0x3262dc88471072 0xab405a8a0f01a9) (w 0x2d8c5b984f5108e 0x208c2ee88491072 0x31405480c9016e 0x1d3a066c51d00ba)))) (q (q (q (w 0x346411846302de 0x2ea205bc839016e 0xde405b87930812 0x32406680bd1072) (w 0xd6451f40a98152 0x28414940b786ae 0xd5412a40a18ad2 0xd4c05040c986ae)) (q (w 0x2e442040a186aa 0x20e2069c0a9019b 0x20ec1cb8495162e 0x2dc37286af0bca) (w 0x2a4420835706aa 0x2032069c0d30b7a 0x210406980d58bce 0x190c3c940a98152))) (q (q (w 0x20ec069c0c90732 0x159406588370bca 0x19b4357813f09fa 0x2dc37386e5141a) (w 0x20fc2df835706aa 0x36606a80a90172 0x34e1ab835501a5 0x69c27086c302a1)) (q (w 0x3643ed856701eb 0x20fc2df835906a6 0x11a441c40d98152 0x3ee1a8882281ef) (w 0xaac42380f70e9d 0x36415180fb055a 0x36412b80d481b3 0x2fa02fc05f01b3)))))) (q (q (q (q (q (w 0x210402f880d04ae 0x704291405f81b2 0x1a7436d84db0752 0xd4c09e81510d82) (w 0x1bc2af835906aa 0x2a441f85bf00be 0x241a02fc0d91082 0x4f436084db09ea)) (q (w 0x1b6c291853306a6 0xd6401485bf02a2 0x20fc06c88410abe 0x17c41b83550152) (w 0x1f6c19e80f480bf 0x364420855f00be 0xd4c054883f0b7e 0x10c3a7405f86b2))) (q (q (w 0x10e0b8816f0e52 0x1be55885dd1091 0x1742de81510db6 0x157419e835906aa) (w 0x622054c05f1086 0x2fe1ab83590b36 0x1f6c05485e71081 0x9e01380b68153)) (q (w 0x210c3ed855d067a 0x2de054880d00be 0x211c06cc4611071 0x33207bc5b901eb) (w 0x2a407b80bd016e 0x20ec03480c88153 0x156402e880d0122 0xa402f8843107e)))) (q (q (q (w 0x38c33f406987aa 0x1abc42080d3020a 0x24441d8145003a 0x2f5c116880d03ba) (w 0x1a43c98093003e 0x1564054835906aa 0xa402f8843107e 0x72034c83907aa)) (q (w 0x179c4208253054a 0x136c2c684fb0496 0x54436086e10db6 0xd541a982dd027a) (w 0xd5c001883d06b2 0x210c2ac80a90426 0xe1ea802900be 0x1a400180271019))) (q (q (w 0x20fc2ac83d50052 0x9a001c05f1086 0x2e4129401d84ae 0x1b6c26d83a90ada) (w 0x4f40a886c10d3a 0x20dc1ac835506a6 0x156400e82570006 0x203402f8843107e)) (q (w 0x15b44698252804f 0xeb41d4819d00ce 0x1a7436d84db09c2 0xd4c09e81510d82) (w 0x1564054835906aa 0x20dc02f8843107e 0x7c13a80270006 0xe41c80270152))))) (q (q (q (q (w 0x9e12b82c31019 0xa600180ad1071 0xa4062846116f1 0xc02f883906f2) (w 0xd6403788408007 0x203401381510db6 0xc41b855b003a 0x179c1aa805f1086)) (q (w 0x20dc2ad801d101a 0xe02f88430006 0x3241cc8b010f25 0x2e200ec35706aa) (w 0x21442440298006 0x155c0a886db1562 0xd5400180291082 0x9c02f884306b2))) (q (q (w 0xde441c400381ee 0x25c41c4027906e 0x17e07088388053 0xc3fa8acd1071) (w 0x26dc108805280d3 0x1b0c4e4883f06f2 0x1a43c980c90d5a 0x1fd41ac83530116)) (q (w 0x210c048883b0006 0x20dc02e880d00be 0x14e01c88471072 0x1abc07580c90f25) (w 0x14a441f86d11212 0xd5405e81e50b6e 0x203400187f506b2 0x20dc048883b00ba)))) (q (q (q (w 0x157401c88471072 0x1be02f88430fb6 0xfc441f83f70041 0x1bc42083b11506) (w 0x20dc02e880d04ae 0x8f401c88471072 0x2c41180530fb6 0x17c42180030fea)) (q (w 0x22403c80c68043 0x1fd400588230042 0x342010c8370006 0x20e400187f50016) (w 0x40c07288fc80a7 0x3ac049808f0cfe 0xc3fa80530f26 0x14e0108839106e))) (q (q (w 0x20fc1cc86c51391 0x3ac331890901fe 0xd5c1ac835506a6 0x17c42180030fea) (w 0x20e441b80911076 0x1be0298039108e 0xde4484885d16f1 0x1ab436189c9107e)) (q (w 0x14c03787930192 0x20e401c88470042 0x1fd41ac8353106e 0x210c048883b0006) (w 0x8602e880d00be 0x26dc42481dd00fd 0x43c0058823010a 0xa4c3ed86b10c72))))))) (q (q (q (q (q (q (w 0x20ec06486ad0d3a 0x8402e880d0122 0xc3fa835506a6 0x20fc4e480f48073) (w 0x32435686c30072 0x24441d835906a6 0x17c421805d101a 0xe403487928073)) (q (w 0x57c07588388073 0x1e4c1ab839901fe 0xeb434d86a90192 0x842ad803900ce) (w 0xd541a9805f1086 0x17440680911076 0x4fa010c0030fea 0x841ab83591816))) (q (q (w 0x58c0ce863e8073 0x210c075823d0542 0x208c02180970f26 0xc3fa800b0532) (w 0x14e23088468087 0x19840218849017e 0x8401c813b048e 0xc3fa800b0532)) (q (w 0x8423088470b6a 0x20e2021c7db1072 0x210441b840901b6 0x15742b185691086) (w 0x1152021c7db0086 0x15dc299825305f2 0x2724029405f8812 0x227427a805f1086)))) (q (q (q (w 0x4fc09e8a4b0d82 0x2c14c835906a6 0x20fc2b380210b76 0xc3fa87db0086) (w 0x138407588da80a7 0x28412386c10f26 0xd641a98039027a 0x842dd800b0532)) (q (w 0x1f6c021883f0ace 0x14c41b80030fea 0xa442140399072 0x2fc36088491392) (w 0x16d41ac8353027a 0x2c441c40298042 0x15944218841106e 0x10e41f85590abe))) (q (q (w 0x74c406833b1071 0x20fc021802904ae 0xe400187f50016 0x35406f4029908e) (w 0x84005825703a6 0x10e00187f50072 0x15c05f8561004d 0x177442080c51092)) (q (w 0x8442385b50bce 0x10c01c80030fea 0x153c33f40278052 0x743c98087011a) (w 0xe400187f50192 0x16d405a86e50d5e 0x13d4073401d8042 0x20ec2f280c51216))))) (q (q (q (q (w 0x2d438586ed003a 0x6dc01085b50b36 0x7600187f50072 0x4fc2b082db106d) (w 0x7a2029c841141a 0x1634123896301ae 0x31409c8ce100a6 0x203400e88490bb2)) (q (w 0x16d40148043004e 0x841ab8359108e 0x36400187f50072 0x3a407189308007) (w 0x1b4015874c803b 0x5b4091873c8043 0x1152013c7a71482 0x441114029837e))) (q (q (w 0xe6008828a8057 0xeba021c0110519 0x4408840538022 0x17e008811480af) (w 0x512034c0110275 0x440a8406d8022 0x16001800480df 0x3ba03cc0110175)) (q (w 0xc4d4407f8022 0x22e0088320810f 0x70a049c0030a21 0x4408040a18022) (w 0xc00881d68153 0x44001803e815b 0x4400181d4807f 0x29600880a48163)))) (q (q (q (w 0x6600180110031 0x30a01ac0110069 0x4409240b58022 0x26e008809a816f) (w 0x152035c01100d5 0x30b2001c0030022 0x2c04a401181da 0x36006807280ab)) (q (w 0xd4201fc561007d 0x156c37c4073894a 0xc8c26f40958f72 0x179439740bb864e) (w 0x1e40408bde817b 0x2da05fc7b90ad2 0x71c05c40b78b7a 0x3162e784c48187))) (q (q (w 0x31e091846100aa 0x114423081b106a1 0x186030815e8193 0x1be4388853318dd) (w 0x26c5b380f30d6e 0x1c5424d86fd007e 0x16f42f386fb00be 0xbec06482fd0632)) (q (w 0x24c43dc856900c2 0x5842ee80670106 0x62c0bd86a302be 0x9fc0c385e90f7e) (w 0x16f4011403f823e 0x89c3dc805d0bce 0x17a43df85dd1262 0x65c08c80ff04fe)))))) (q (q (q (q (q (w 0xc4063811f007e 0x194451740238016 0x8c01fca7d008e 0x11e63487248047) (w 0x18639588ef025d 0x5cc3be8a830ee9 0x45c2b4856700c2 0xea028c0510092)) (q (w 0x2b6056806188c2 0x58c06581470ef6 0x32c0a380ac818f 0x31c0b980ad8e62) (w 0x1240b1804700a2 0x2c01880ff022e 0x2b2024c0230036 0xc4048894d0212))) (q (q (w 0x5cc024815f0016 0x6c0118135008e 0x2b6230823680a3 0x1442de825100ae) (w 0xc409a8173008e 0x32c011801b0016 0x9e2028c04902be 0x2b405b81ab08b2)) (q (w 0x57c06587250e32 0x2de05c877e815b 0x1dd43c0823f066a 0xfdc07880470ef2) (w 0x2a5c25c8b1708b2 0x19c00d80910356 0x2240228051015a 0xc4011804902c2)))) (q (q (q (w 0x11843c240ad8016 0x11c12880570562 0x31e00580310b7a 0x32622c872104f1) (w 0x6c02880ad018e 0x1140af80cb0046 0x1dd2022c04902c2 0x1cac58b81730e42)) (q (w 0x224022856908f6 0x8c00d804902c2 0x1df420480da808b 0x1263ba87810efe) (w 0x2bac11980c30cf5 0xdc45085690f72 0x1cac477881480a3 0x159c028804902e6))) (q (q (w 0x84c2b4855d020e 0x14616787368093 0x1cec11b808b0e65 0x12e41e184611276) (w 0x22a044ca6d08aa 0x24ec3c2877d0562 0x115425c83c308c2 0x144044817314da)) (q (w 0x6c00580310f6e 0x29405b40898046 0x1dfa026c787009a 0x21412885d9031a) (w 0xec1a782fd009a 0xc43ba871908c2 0x8c02381470016 0x1cd2026c0890036))))) (q (q (q (q (w 0x21412885d9031a 0xec1a782fd00aa 0xc4026817308c2 0x8c02381470016) (w 0x71c04c404d8036 0x29bc1f5802f015b 0x2240268051162e 0x11401182130036)) (q (w 0x169c2d28092809b 0x78c04340899036 0x18e417281b303be 0x1a14044408780d2) (w 0x5404388210f62 0xd4416c81c5031e 0xbf400581950152 0x17c37686d3069e))) (q (q (w 0x21a044c1470076 0x21e46688015038a 0xc9c0448711103e 0x3fc17e832b0646) (w 0x29c1fb80f1069e 0x115439081f30076 0x51c22c845f08c2 0x114024804d1142)) (q (w 0x8c00d800b0062 0x116168873c802b 0x170403f849b0149 0x2a42d380b08093) (w 0x126c3b38719047e 0x1362ae85b9092e 0x1d9c38c823f0125 0x5cc05c8734810f)))) (q (q (q (w 0x3e42d385a5010e 0x1bf4369804d0136 0x2c01885b900be 0x282026c55d0092) (w 0x24ec04d85e7199e 0x12e41e18495005e 0x12402683f708aa 0xc415885b9129a)) (q (w 0x1442ae82fd0016 0xd3c18c831b008a 0x6c01180150b82 0xc6403f80448093) (w 0x15c12382fb05fa 0x12542f3804b15d6 0x2c5c01781610196 0x25a409489d5012e))) (q (q (w 0x16e42f48213000e 0x1e00580310562 0x13615a809902c1 0x65a02fc2130159) (w 0x58c074801302e6 0x9fc109804d00be 0x1edc58b802f0bd2 0x8c00d8049000e)) (q (w 0x1e12003c0150bd2 0x6c23080498f8e 0x32003c0070046 0xd3404c804b05e2) (w 0x46418c8033006e 0x8c10980071586 0xb641a84007802a 0x118409b8193031e))))))))) (q (q (q (q (q (q (w 0x3666688a10016 0xbc4a681410149 0x1cc0228a6f00a2 0x7c02380290972) (w 0xc400684610092 0x1154454801b0016 0x6ea00ac00700f2 0x1664042860105fa)) (q (w 0x13f2011c1f70152 0x19b40af80850196 0x7dc011806901fe 0x51c230803b0bb2) (w 0x227c1e580550562 0x1244548015081e 0x34023846108aa 0x7c00d800b0062))) (q (q (w 0x3402006c00700f2 0xd3c0408123018a 0x1e400f800d06a2 0x118402a4007800e) (w 0x31442d1400d8246 0x3408e8b3f02ce 0xd3c13980070036 0x36062812306a2)) (q (w 0x19c20e810f0179 0x8ac055822f03ba 0xc6439282fd1646 0xd3c05d835103a2) (w 0x2c018816d019e 0x1c00681810036 0x8e0708970802b 0x1e743cc803504e1)))) (q (q (q (w 0xfdc3d0808b0122 0xf454b84b9162e 0x8c03780530db6 0xd44031803b0546) (w 0xd3c48f8c9507a6 0x60401b80150f2a 0x2c0188343001a 0x294001400d800e)) (q (w 0x1d9c00580310686 0x1dba001c0b90ef6 0x6c0b380030bce 0xe00680790246) (w 0x117c22a802d154d 0xe0038003002b 0x29400c805d0edd 0x1d9c018893f004e))) (q (q (w 0x134c00680790ef6 0x540b3877f0016 0x48c001801b000e 0xe22f84c508c2) (w 0x1b5c22a81db04f5 0x1c09184c50006 0xc39081808007 0x1f9c3d24015800e)) (q (w 0x10400286948033 0x22c28181a506de 0x10c05783a50736 0x1c7439587370072) (w 0x2840b680cf02ae 0x19b4036869f0562 0x1623d85b900d2 0xd9c3ce819d09e1))))) (q (q (q (q (w 0x1e5415f808b0056 0x1438d87a1068a 0x1a427a869f0cc2 0x11ec61380a100da) (w 0xfdc00c82b10b72 0x5425c8b1708c2 0x1e40018181006e 0xc400d8007001a)) (q (w 0x115a001c4630016 0xbdc4194005839e 0x13d4038847b0142 0x6c5378461162e) (w 0x94047807909e2 0x16f40b1807b011a 0x1423180030062 0x1e00480e906fe))) (q (q (w 0x1400385e902c9 0x161bf80e90012 0x2c5c0a1800f00a1 0x57c01781190036) (w 0xc08f8a3702c6 0x1e23180e90012 0x20a441683f90669 0x25fc4058727105e)) (q (w 0x1cd2005c09d00ce 0x1c94395872f02a6 0x1e404e800b02f2 0x19c046801b162e) (w 0x47c51b8163005e 0x118c07480090006 0x2e4003c0ff000e 0x3a41bf84570166)))) (q (q (q (w 0x16074815f000a 0x42004c5e5038d 0x19c07481b50182 0x27bc0468079004a) (w 0x3a43188b17013a 0x24034866108be 0x23403c808f0832 0xc03d8461037a)) (q (w 0x1dc2002c1c7000a 0x2602c872702e6 0x16074800502c5 0x3a405c800702bd) (w 0x160028091000a 0xabc003c1230041 0x14005c00308c6 0x362318020800b))) (q (q (w 0x1e0018463000d 0xc1578a5d00ed 0x1644994007800e 0x1154537815b0756) (w 0x5c4ca800508b2 0xc0af80dd01d6 0x5d4231801a8023 0x4ac08d82910df6)) (q (w 0x265400280030022 0x6ec0f780948023 0xc4181817709be 0x64c0c8818f162e) (w 0x6a414880750df6 0x4ac08d8169091e 0x2654002800301fe 0x13a00ac0110166)))))) (q (q (q (q (w 0x265400286fb02ea 0x243c23b8058802f 0x11dc3934017802e 0x24cc487801b02e6) (w 0x1400180170ee2 0x3c40f94017932a 0x5c48784a3152e 0x1c0088429002a)) (q (w 0x26004801a800f 0x118c08b805b0191 0x4414289328023 0xc45084630036) (w 0x118c0044011800a 0xc00440158006 0x5400884548013 0x14c01e84b88023))) (q (q (w 0x1bec141801d017e 0x48404f807102ea 0x1400180e301d6 0x12e200ac4610036) (w 0x26fc05a4017805e 0x202c3b88833106a 0x1e1c2b4807e8033 0x640ba87850eea)) (q (w 0x12e424a872100fa 0x1e423080030052 0x6c00a8bd1002e 0xf1c051401588c6) (w 0x5404181ef08aa 0xfc00880070ca2 0x48c03240078022 0x1c00680070006)))) (q (q (q (w 0xbf450840078006 0xc4065806b00ae 0x2c003815f01d6 0xc40a38060801b) (w 0x1c094815f01d6 0xaac00640118016 0x2c0af80eb0062 0x34007882e801b)) (q (w 0x12c06e801b0022 0x29f40b0815f013a 0x11ec13f80030252 0x1c005801f00f2) (w 0x5e44618672801b 0x2640c9818f0322 0x9fc499801f0026 0x1400180070016))) (q (q (w 0x118c0918142801f 0x1c005827f1266 0x3e00780050006 0x29c22a400d801a) (w 0x29f40af80dd0012 0x2c006800f0252 0xa143264009800e 0x25a44998c3318b2)) (q (w 0x1c005827f0012 0x50a006c0050006 0x25a4499800d08c6 0x9fc00280030012) (w 0x80070016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h88 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4045,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1081 18),Z2040,(R Z3229 u128 128)⟩,⟨⟨Z334,Z4156,Z334,Z334⟩,Z1355,Z2289,Z3614⟩,⟨Z621,Z1502,Z2657,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1794 u97 97),Z2912,Z3957⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1153,Z2070,(R u63 Z3271 63)⟩,⟨(R Z401 u80 80),(R (R Z1393 u95 95) u123 123),(R u112 Z2358 112),Z3697⟩,⟨Z652,Z1536,Z2710,Z3900⟩,⟨Z925,Z1852,Z2972,Z3977⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4093,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1198,(R u108 (R u98 Z2145 98) 108),Z3464⟩,⟨(R u65 Z452 65),Z1424,Z2512,Z3787⟩,⟨(R Z720 u80 80),(R u63 Z1573 63),Z2781,Z3919⟩,⟨Z967,(R u98 Z1932 98),Z3071,Z4003⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4119 u43 43),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1286,(R u112 (R u108 Z2255 108) 112),Z3543⟩,⟨Z550,Z1455,Z2620,Z3837⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z1736 98),(R u63 Z2820 63),Z3938⟩,⟨Z1032,Z1983,(R u127 (R u125 Z3162 125) 127),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u112 Z2045 112),(R u63 Z3236 63)⟩,⟨⟨Z341,Z4160,Z341,Z341⟩,Z1363,(R Z2302 u61 61),Z3620⟩,⟨Z628,Z1509,Z2673,Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R Z2934 u61 61),Z3962⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1176 u88 88) u95 95),Z2091,Z3319⟩,⟨Z406,Z1399,(R u112 Z2369 112),Z3735⟩,⟨Z658,Z1541,(R Z2726 u61 61),Z3904⟩,⟨Z941,Z1882,Z2991,Z3981⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4101,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,(R u108 (R u98 Z2158 98) 108),Z3489⟩,⟨(R Z510 u66 66),Z1428,(R (R Z2538 u97 97) u114 114),Z3799⟩,⟨(R u16 Z725 16),(R (R (R Z1653 u80 80) u88 88) u95 95),Z2793,Z3923⟩,⟨(R u18 Z972 18),(R u98 Z1942 98),Z3093,Z4010⟩⟩,⟨⟨⟨Z308,(R Z4123 u43 43),Z308,Z308⟩,(R u18 Z1303 18),(R u108 Z2259 108),Z3575⟩,⟨Z556,(R Z1473 u61 61),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u16 Z779 16),Z1752,(R u63 Z2826 63),Z3942⟩,⟨Z1051,Z1991,(R u127 (R u125 Z3166 125) 127),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4054 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),(R u112 Z2052 112),(R u63 Z3244 63)⟩,⟨⟨Z345,Z4164,Z345,Z345⟩,Z1369,(R u125 Z2321 125),Z3639⟩,⟨Z637,Z1516,Z2690,Z3884⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),(R u125 Z2956 125),Z3966⟩⟩,⟨⟨⟨Z172,Z4076,Z172,Z172⟩,(R (R Z1181 u95 95) u119 119),Z2103,Z3331⟩,⟨(R u1 Z424 1),Z1404,(R u63 Z2396 63),Z3741⟩,⟨Z665,(R u63 Z1560 63),(R Z2749 u119 119),Z3910⟩,⟨Z951,Z1894,(R Z3016 u114 114),Z3985⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4109,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R u108 Z2200 108),Z3517⟩,⟨Z524,Z1433,(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨Z735,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R Z2802 u114 114),Z3928⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R u108 Z3113 108),Z4014⟩⟩,⟨⟨⟨Z317,Z4130,Z317,Z317⟩,(R u82 Z1323 82),(R u112 (R u108 Z2267 108) 112),Z3589⟩,⟨Z562,(R u125 Z1483 125),(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨(R u16 Z785 16),Z1777,Z2881,Z3946⟩,⟨Z1063,(R (R Z2008 u111 111) u119 119),(R Z3198 u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1140,Z2056,(R u63 Z3265 63)⟩,⟨Z349,(R Z1388 u95 95),Z2337,Z3680⟩,⟨Z647,Z1529,(R Z2697 u114 114),Z3896⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2965,Z3971⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4081 u43 43),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,(R Z2115 u97 97),Z3339⟩,⟨(R u65 Z446 65),Z1414,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3773⟩,⟨Z706,(R u63 Z1568 63),Z2757,Z3915⟩,⟨Z962,(R u34 Z1910 34),(R u63 Z3025 63),Z3994⟩⟩,⟨⟨⟨Z281,Z4113,Z281,Z281⟩,Z1273,(R u112 (R u108 Z2250 108) 112),Z3538⟩,⟨Z543,Z1444,Z2604,Z3829⟩,⟨Z761,(R u34 (R u1 Z1669 1) 34),(R u63 Z2811 63),Z3934⟩,⟨(R u82 Z1011 82),Z1974,(R u127 (R u125 Z3152 125) 127),Z4019⟩⟩,⟨⟨⟨Z330,Z4149,Z330,Z330⟩,(R u82 Z1331 82),Z2277,Z3595⟩,⟨(R u108 Z601 108),(R u125 Z1493 125),Z2653,Z3866⟩,⟨(R u16 Z794 16),Z1789,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3951⟩,⟨Z1072,Z2021,(R u125 Z3211 125),(R Z4039 u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4046,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1083 18),Z2041,(R u63 Z3233 63)⟩,⟨⟨Z335,Z4157,Z335,Z335⟩,Z1356,(R Z2297 u61 61),Z3615⟩,⟨Z622,Z1503,Z2664,Z3876⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1795 u97 97),Z2920,Z3958⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1154,Z2083,(R u63 Z3273 63)⟩,⟨(R (R Z403 u80 80) u88 88),Z1394,(R u112 Z2359 112),Z3704⟩,⟨Z653,Z1538,(R Z2721 u61 61),Z3901⟩,⟨Z926,Z1866,Z2975,Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4095,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1201,(R u98 Z2148 98),Z3465⟩,⟨Z455,Z1425,Z2513,Z3789⟩,⟨(R Z721 u80 80),Z1606,Z2782,Z3920⟩,⟨Z969,(R u98 Z1936 98),Z3075,Z4006⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4120 u43 43),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1290 18),(R u112 (R u108 Z2256 108) 112),Z3553⟩,⟨Z551,(R Z1469 u61 61),Z2624,Z3839⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u98 Z1739 98),(R u63 Z2821 63),Z3939⟩,⟨Z1037,Z1984,(R u127 (R u125 Z3163 125) 127),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1109 82),(R u112 Z2046 112),(R u63 Z3241 63)⟩,⟨⟨Z342,Z4161,Z342,Z342⟩,Z1364,Z2309,Z3632⟩,⟨Z630,Z1510,Z2678,Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R Z2935 u61 61),Z3963⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4073,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2093,Z3325⟩,⟨(R u1 Z417 1),Z1400,(R u112 Z2370 112),Z3737⟩,⟨Z659,Z1542,Z2733,Z3906⟩,⟨Z948,Z1887,Z2992,Z3982⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4103 u43 43),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,(R u98 Z2160 98),Z3495⟩,⟨Z512,Z1429,(R (R Z2539 u97 97) u114 114),Z3801⟩,⟨(R u16 Z726 16),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2794,Z3924⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R Z3094 u44 44),Z4011⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R u18 Z1306 18),(R u112 (R u108 Z2261 108) 112),Z3577⟩,⟨Z557,(R u125 Z1480 125),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u16 Z780 16),Z1765,Z2859,Z3943⟩,⟨Z1052,Z1997,(R u125 Z3175 125),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4055,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1129,Z2053,(R u63 Z3245 63)⟩,⟨⟨Z346,Z4165,Z346,Z346⟩,Z1370,(R Z2324 u111 111),Z3641⟩,⟨Z638,Z1526,Z2691,Z3885⟩,⟨(R u82 Z903 82),(R u98 Z1829 98),(R u125 Z2957 125),Z3967⟩⟩,⟨⟨⟨Z175,Z4077,Z175,Z175⟩,Z1184,Z2106,Z3333⟩,⟨(R u65 Z434 65),Z1407,(R u63 Z2398 63),Z3756⟩,⟨Z669,(R u63 Z1562 63),Z2753,Z3912⟩,⟨Z952,(R Z1903 u97 97),(R Z3017 u114 114),Z3986⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4110,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1259,(R u108 Z2205 108),Z3521⟩,⟨Z529,Z1437,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z739,(R u34 (R u1 Z1663 1) 34),(R Z2804 u114 114),(R Z3929 u43 43)⟩,⟨(R u82 Z999 82),Z1955,(R u108 Z3117 108),Z4016⟩⟩,⟨⟨⟨Z320,Z4131,Z320,Z320⟩,(R u82 Z1325 82),(R u112 (R u108 Z2268 108) 112),Z3591⟩,⟨Z565,Z1490,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨(R u16 Z788 16),Z1778,Z2883,Z3947⟩,⟨Z1064,(R (R Z2009 u111 111) u119 119),(R Z3199 u61 61),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1141,(R u112 Z2057 112),(R u63 Z3266 63)⟩,⟨Z383,(R (R Z1389 u95 95) u123 123),Z2339,Z3682⟩,⟨Z648,Z1530,(R Z2699 u114 114),Z3897⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 (R u98 Z1839 98) 108),Z2966,Z3973⟩⟩,⟨⟨⟨Z194,Z4083,Z194,Z194⟩,Z1190,(R u34 Z2122 34),Z3341⟩,⟨(R u65 Z447 65),Z1415,Z2488,Z3774⟩,⟨Z717,(R u63 Z1569 63),Z2762,Z3916⟩,⟨Z963,(R u34 Z1911 34),(R u63 Z3029 63),(R Z3995 u43 43)⟩⟩,⟨⟨⟨Z282,(R Z4114 u43 43),Z282,Z282⟩,Z1274,(R u108 Z2252 108),Z3539⟩,⟨Z544,Z1446,Z2615,Z3830⟩,⟨(R (R Z771 u80 80) u95 95),(R u34 Z1720 34),(R u63 Z2814 63),Z3935⟩,⟨(R u82 Z1012 82),Z1976,(R u127 (R u125 Z3153 125) 127),Z4020⟩⟩,⟨⟨⟨Z331,Z4153,Z331,Z331⟩,(R u82 Z1332 82),Z2278,Z3596⟩,⟨(R u108 Z611 108),(R Z1494 u95 95),Z2654,Z3868⟩,⟨Z830,Z1790,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3953⟩,⟨Z1074,Z2027,(R u125 Z3213 125),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4047,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),(R u112 Z2042 112),(R u63 Z3234 63)⟩,⟨⟨Z336,Z4158,Z336,Z336⟩,Z1357,(R Z2299 u61 61),Z3617⟩,⟨Z625,Z1504,Z2665,Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1796 u97 97),Z2922,Z3959⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1155,(R Z2086 u43 43),Z3317⟩,⟨(R (R Z404 u80 80) u88 88),Z1395,(R u112 Z2367 112),Z3706⟩,⟨Z656,Z1539,(R Z2722 u61 61),Z3902⟩,⟨Z934,Z1880,Z2977,Z3979⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4097,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,(R u108 (R u98 Z2154 98) 108),Z3467⟩,⟨Z492,Z1426,Z2525,Z3791⟩,⟨(R Z723 u80 80),Z1611,Z2783,Z3921⟩,⟨Z970,(R u98 Z1937 98),Z3080,Z4007⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4121 u43 43),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1293 18),(R u108 Z2257 108),Z3572⟩,⟨Z554,(R Z1470 u61 61),Z2630,Z3840⟩,⟨(R (R Z776 u95 95) u111 111),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2823 63),Z3940⟩,⟨Z1038,Z1985,(R u127 (R u125 Z3164 125) 127),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1119 82),Z2047,(R u63 Z3242 63)⟩,⟨⟨Z343,Z4162,Z343,Z343⟩,Z1366,(R u125 Z2310 125),Z3633⟩,⟨Z632,Z1513,Z2679,Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),(R Z2938 u61 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4074,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2094,Z3327⟩,⟨(R u1 Z421 1),Z1401,(R u112 Z2371 112),Z3738⟩,⟨Z660,Z1551,(R u125 Z2743 125),(R Z3907 u43 43)⟩,⟨Z949,Z1892,Z3004,Z3983⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1242,(R u98 Z2161 98),Z3496⟩,⟨Z515,Z1430,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R u16 Z728 16),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2795,Z3925⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),(R Z3096 u44 44),Z4012⟩⟩,⟨⟨⟨Z310,Z4128,Z310,Z310⟩,(R u82 Z1316 82),(R u112 (R u108 Z2262 108) 112),Z3579⟩,⟨Z558,Z1481,(R Z2643 u119 119),Z3858⟩,⟨(R u16 Z782 16),(R Z1768 u43 43),Z2871,Z3944⟩,⟨Z1053,(R (R Z2005 u111 111) u119 119),Z3177,Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,Z1130,(R u112 Z2054 112),(R u63 Z3246 63)⟩,⟨⟨Z347,Z4166,Z347,Z347⟩,Z1375,Z2329,Z3644⟩,⟨Z645,Z1527,Z2692,Z3886⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1836 98) 108),Z2958,Z3969⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,Z1186,(R Z2112 u97 97),Z3335⟩,⟨(R u65 Z437 65),Z1410,(R u63 Z2402 63),Z3763⟩,⟨Z671,(R u63 Z1563 63),Z2755,Z3913⟩,⟨Z960,Z1905,(R u63 Z3019 63),Z3988⟩⟩,⟨⟨⟨Z275,Z4111,Z275,Z275⟩,Z1262,Z2211,Z3524⟩,⟨Z539,Z1438,Z2594,Z3827⟩,⟨Z742,(R u34 (R u1 Z1666 1) 34),(R Z2805 u114 114),Z3930⟩,⟨(R u82 Z1000 82),Z1958,(R (R Z3119 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨Z328,Z4132,Z328,Z328⟩,(R u82 Z1328 82),(R u108 Z2273 108),Z3593⟩,⟨(R u108 Z595 108),(R u125 Z1491 125),Z2647,Z3862⟩,⟨(R u16 Z789 16),Z1779,Z2884,Z3949⟩,⟨Z1065,(R (R Z2010 u111 111) u119 119),(R Z3200 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1142,Z2060,(R u63 Z3268 63)⟩,⟨Z386,(R (R Z1390 u95 95) u123 123),(R u112 Z2356 112),Z3684⟩,⟨Z650,Z1532,Z2700,Z3898⟩,⟨Z917,(R u108 (R u98 Z1840 98) 108),Z2968,Z3975⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4087,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1191,(R u34 Z2125 34),Z3462⟩,⟨(R u65 Z449 65),Z1421,Z2499,Z3784⟩,⟨(R Z718 u80 80),(R u63 Z1571 63),Z2767,Z3917⟩,⟨Z964,(R u34 Z1917 34),(R u63 Z3031 63),(R Z3996 u43 43)⟩⟩,⟨⟨⟨Z287,(R Z4116 u43 43),Z287,Z287⟩,Z1277,(R u108 Z2253 108),Z3540⟩,⟨Z545,Z1447,Z2616,Z3833⟩,⟨(R (R Z772 u80 80) u111 111),(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),Z3936⟩,⟨Z1023,Z1979,(R u127 (R u125 Z3154 125) 127),Z4022⟩⟩,⟨⟨⟨Z332,Z4154,Z332,Z332⟩,Z1341,Z2281,Z3603⟩,⟨(R Z612 u80 80),Z1500,Z2655,Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),Z1791,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3955⟩,⟨Z1076,Z2030,Z3222,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1094 18),Z2043,(R u63 Z3235 63)⟩,⟨⟨Z340,Z4159,Z340,Z340⟩,Z1361,(R Z2300 u61 61),Z3619⟩,⟨Z627,Z1507,Z2671,Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R Z2933 u61 61),Z3960⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u43 43),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1167,(R Z2088 u43 43),Z3318⟩,⟨(R (R Z405 u80 80) u88 88),Z1398,(R u112 Z2368 112),Z3733⟩,⟨Z657,Z1540,(R Z2724 u61 61),Z3903⟩,⟨Z935,Z1881,Z2978,Z3980⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1235,(R u108 (R u98 Z2157 98) 108),Z3488⟩,⟨(R Z509 u66 66),Z1427,(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨Z724,Z1628,Z2789,Z3922⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),(R Z3092 u44 44),Z4008⟩⟩,⟨⟨⟨Z300,(R Z4122 u43 43),Z300,Z300⟩,(R u18 Z1299 18),(R u108 Z2258 108),Z3574⟩,⟨Z555,(R Z1471 u61 61),Z2636,Z3841⟩,⟨(R u16 Z778 16),Z1746,(R u63 Z2824 63),Z3941⟩,⟨Z1044,Z1988,(R u127 (R u125 Z3165 125) 127),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),(R u112 Z2051 112),(R u63 Z3243 63)⟩,⟨⟨Z344,Z4163,Z344,Z344⟩,Z1367,Z2320,Z3635⟩,⟨Z634,Z1515,Z2680,Z3883⟩,⟨(R u82 Z901 82),(R u108 (R u98 Z1827 98) 108),(R u125 Z2955 125),Z3965⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2102,Z3328⟩,⟨(R u1 Z423 1),Z1403,Z2380,Z3739⟩,⟨Z664,(R u63 Z1557 63),(R u125 Z2744 125),Z3908⟩,⟨Z950,Z1893,(R Z3015 u114 114),Z3984⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4108,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R u108 Z2198 108),Z3500⟩,⟨Z518,Z1432,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u16 Z729 16),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R Z2801 u114 114),Z3926⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R u108 Z3111 108),Z4013⟩⟩,⟨⟨⟨Z314,Z4129,Z314,Z314⟩,(R u82 Z1319 82),(R u112 (R u108 Z2266 108) 112),Z3582⟩,⟨Z560,(R u125 Z1482 125),(R Z2644 u123 123),Z3859⟩,⟨(R u16 Z783 16),(R Z1770 u43 43),Z2880,Z3945⟩,⟨Z1059,(R Z2006 u111 111),Z3197,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4059,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1136,(R u112 Z2055 112),(R u63 (R Z3247 u61 61) 63)⟩,⟨⟨Z348,Z4167,Z348,Z348⟩,Z1381,Z2335,Z3651⟩,⟨Z646,Z1528,(R Z2696 u114 114),Z3895⟩,⟨(R u82 Z907 82),(R u98 Z1837 98),(R Z2962 u123 123),(R Z3970 u43 43)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4079,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1187,(R Z2114 u97 97),Z3337⟩,⟨(R u65 Z443 65),Z1413,(R u112 (R u108 Z2472 108) 112),Z3765⟩,⟨Z703,(R u63 Z1566 63),Z2756,Z3914⟩,⟨Z961,(R u34 Z1906 34),(R u63 Z3023 63),Z3991⟩⟩,⟨⟨⟨Z276,Z4112,Z276,Z276⟩,Z1265,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨Z541,Z1439,Z2598,Z3828⟩,⟨Z750,(R u34 (R u1 Z1668 1) 34),(R u63 Z2808 63),Z3932⟩,⟨(R u82 Z1010 82),Z1969,(R u127 (R u125 Z3151 125) 127),Z4018⟩⟩,⟨⟨⟨Z329,Z4147,Z329,Z329⟩,(R u82 Z1329 82),Z2276,Z3594⟩,⟨(R u108 Z600 108),(R u125 Z1492 125),Z2652,Z3864⟩,⟨(R u16 Z791 16),Z1780,(R (R Z2906 u119 119) u128 128),(R Z3950 u43 43)⟩,⟨Z1070,Z2011,(R Z3201 u61 61),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1151,Z2064,(R u63 Z3269 63)⟩,⟨(R (R Z400 u80 80) u88 88),(R (R Z1392 u95 95) u123 123),(R u112 Z2357 112),Z3686⟩,⟨Z651,Z1534,Z2707,Z3899⟩,⟨Z922,(R u98 Z1841 98),Z2969,Z3976⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u34 Z2134 34),Z3463⟩,⟨(R u65 Z450 65),Z1423,Z2511,Z3786⟩,⟨(R Z719 u80 80),(R u63 Z1572 63),Z2768,Z3918⟩,⟨Z966,(R u34 Z1922 34),(R u63 Z3036 63),Z3998⟩⟩,⟨⟨⟨Z289,(R Z4118 u43 43),Z289,Z289⟩,Z1285,(R u112 (R u108 Z2254 108) 112),Z3542⟩,⟨Z548,Z1453,Z2619,Z3835⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1735 98),(R u63 Z2817 63),Z3937⟩,⟨Z1025,Z1982,(R u127 (R u125 Z3161 125) 127),(R Z4023 u43 43)⟩⟩,⟨⟨⟨Z333,Z4155,Z333,Z333⟩,Z1352,Z2283,Z3613⟩,⟨Z618,Z1501,Z2656,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),Z1792,(R (R Z2911 u88 88) u128 128),Z3956⟩,⟨(R u18 Z1077 18),(R u112 Z2039 112),Z3223,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
