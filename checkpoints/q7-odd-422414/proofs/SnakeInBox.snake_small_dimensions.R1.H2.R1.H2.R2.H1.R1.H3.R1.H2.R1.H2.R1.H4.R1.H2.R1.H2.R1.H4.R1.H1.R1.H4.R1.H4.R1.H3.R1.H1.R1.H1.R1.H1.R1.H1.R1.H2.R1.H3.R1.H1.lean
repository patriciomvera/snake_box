import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827831861259) (lf 1080978823360118984) (lf 100065222246416)) (node (lf 113809185431687) (lf 1466419) (lf 53332555817037) (lf 13825064995)) (node (lf 84122774184073) (lf 9150449853405433594024) (lf 15906480301) (lf 15435874371)) (node (lf 53328528744465) (lf 963883583378350214) (lf 2007261) (lf 53328528744465))) (node (node (lf 11208351879) (lf 15906349229) (lf 14832836821) (lf 100065759117336)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 4722803383716721393744) (lf 11677417518)) (node (lf 7969822190145161576596) (lf 12953559197) (lf 4722875450107657584688) (lf 14362165334)) (node (lf 1859747) (lf 58829979639883) (lf 576525630872207422) (lf 1859747))) (node (node (lf 11476770955) (lf 96768768655502) (lf 118761685926086) (lf 10469457948)) (node (lf 86321931657363) (lf 101167352135830) (lf 4353927054535982596134) (lf 117659958689846)) (node (lf 86322065875085) (lf 4722659250934043246624) (lf 13724918087123332661300) (lf 868453)) (node (lf 88859811120682653817520134) (lf 8707854109071898132620) (lf 3260709) (lf 88859811120682653817520134))) (node (node (lf 112711552966797) (lf 97318524493969) (lf 119311441764505) (lf 548894)) (node (lf 47830836371475) (lf 101717107974297) (lf 136905372803273) (lf 868410)) (node (lf 18144022470673) (lf 1745097) (lf 2039929) (lf 18144022470673)) (node (lf 11879653543) (lf 53331750412361) (lf 3244369) (lf 11879653543)))) (node (node (node (lf 1204363) (lf 94569476931722) (lf 63228026200147) (lf 117657408552976)) (node (lf 783705509597364358) (lf 100067639189666) (lf 14832803997) (lf 1335386)) (node (lf 101715631349911) (lf 279256166205636634) (lf 7584211023) (lf 13825163342)) (node (lf 106113677893785) (lf 14564270279) (lf 1810621) (lf 106113677893785))) (node (node (lf 13356032135) (lf 61026049777679) (lf 16443416725) (lf 117657945423896)) (node (lf 1204243) (lf 9002857885867424759956) (lf 4722803383716452892704) (lf 117659421818926)) (node (lf 1269787) (lf 4362592311) (lf 132506789224625) (lf 786522)) (node (lf 1482915) (lf 13691871370) (lf 8657969249) (lf 1482915))) (node (node (lf 13624270987) (lf 35737416622121) (lf 118761685827734) (lf 10469720092)) (node (lf 117110136348821) (lf 35737953558581) (lf 1044962122311188646) (lf 126456051843126)) (node (lf 6936696433977169445004) (lf 106115288670369) (lf 16443416757) (lf 15435972710)) (node (lf 127005875314855) (lf 4058707078566841499718) (lf 3309863) (lf 127005875314855))) (node (node (lf 1171471) (lf 132503030849681) (lf 136903762026649) (lf 786462)) (node (lf 84023517546404981246148614) (lf 136902151184567) (lf 1117024664621220008) (lf 113262583201856)) (node (lf 35736342749209) (lf 56630687948871) (lf 4722911483302723125304) (lf 35736342749209)) (node (lf 12416589993) (lf 62128917192781) (lf 3244397) (lf 12416589993)))) (node (node (node (lf 1105927) (lf 11879686315) (lf 117661972979858) (lf 9664544784)) (node (lf 97316511015053) (lf 7852171315) (lf 6510338135) (lf 15436374118)) (node (lf 119309428007063) (lf 35738222026805) (lf 7449960495) (lf 13825294414)) (node (lf 105563922071704) (lf 15638077641) (lf 1056887) (lf 105563922071704))) (node (node (lf 92919001391241) (lf 4058562945234340462606) (lf 65426915254295) (lf 10201415704)) (node (lf 14161191059) (lf 4353710855362368127014) (lf 1859746) (lf 126455514972206)) (node (lf 32437673615379) (lf 4228341807) (lf 132506722107568) (lf 933978)) (node (lf 98967590600866) (lf 14832738507) (lf 3187075) (lf 98967590600866))) (node (node (lf 7453250302387237781643) (lf 62126769446957) (lf 66526963769431) (lf 131951865233436)) (node (lf 954862087519248530) (lf 66524816023607) (lf 1908841) (lf 136351656640566)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 8121147479) (lf 16643981418)) (node (lf 127005875298439) (lf 114912858267791) (lf 3178821) (lf 127005875298439))) (node (node (lf 43433863553039) (lf 106114751733905) (lf 51133398212635) (lf 933918)) (node (lf 118207768879239) (lf 106115288703129) (lf 495455339819909162) (lf 12885729344)) (node (lf 53330676293663) (lf 118211393167559) (lf 136904835801273) (lf 53330676293663)) (node (lf 15637881001) (lf 101553901283135817486237712) (lf 3252619) (lf 15637881001)))) (node (node (node (lf 10134560903) (lf 12685025453) (lf 14564368595) (lf 85772107743256)) (node (lf 97316510998665) (lf 12148170901) (lf 6376087631) (lf 933923)) (node (lf 119309428072601) (lf 106115557138589) (lf 1974385) (lf 14362034262)) (node (lf 811043) (lf 15638012041) (lf 974911) (lf 811043))) (node (node (lf 1138699) (lf 96218744414351) (lf 119311441748167) (lf 10469228572)) (node (lf 12013756563) (lf 101717107957927) (lf 958565) (lf 136351119769646)) (node (lf 10470252690) (lf 4228243487) (lf 531488535422451762) (lf 16107044960)) (node (lf 30239724199943) (lf 15906513101) (lf 3350935) (lf 30239724199943))) (node (node (lf 112710479093899) (lf 106114751783085) (lf 66526963769417) (lf 11677319198)) (node (lf 30238650343447) (lf 35737953443865) (lf 132506789404873) (lf 14362001466)) (node (lf 3468267126628559273998) (lf 680003) (lf 7986896951) (lf 3468267126628559273998)) (node (lf 8486322021408760414342) (lf 114363102445710) (lf 3342661) (lf 8486322021408760414342))) (node (node (lf 43433863667727) (lf 7084346957107568115856) (lf 423388948615217178) (lf 12215148598)) (node (lf 819738705199775878) (lf 136902151184553) (lf 13429734148748914294828) (lf 12885835840)) (node (lf 35736342732817) (lf 127008023109831) (lf 1121530463204868280) (lf 35736342732817)) (node (lf 58827026571307) (lf 114912858284177) (lf 85771570872336) (lf 58827026571307))))) (node (node (node (node (lf 1138823) (lf 90068884478223274941366282) (lf 941365585509941392) (lf 9664151568)) (node (lf 113811198713999) (lf 63225878470707) (lf 53332555816989) (lf 13825761358)) (node (lf 101715094462613) (lf 9150418326558640242840) (lf 131957301805228) (lf 868419)) (node (lf 53330676293657) (lf 1035941177416278150) (lf 2007229) (lf 53330676293657))) (node (node (lf 13355835527) (lf 15906218125) (lf 16443449557) (lf 10201022488)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 3579091739248066953248) (lf 105564793733166)) (node (lf 7969822186296669536392) (lf 12685058205) (lf 132507057856721) (lf 131955757547606)) (node (lf 10773348927599370633250) (lf 99740291179273090748661770) (lf 8658034801) (lf 10773348927599370633250))) (node (node (lf 13624254603) (lf 96218677297294) (lf 972895731106496662) (lf 105563585773596)) (node (lf 99516339626131) (lf 101167352037526) (lf 128108608413863) (lf 12214550582)) (node (lf 103914386186389) (lf 106115557171377) (lf 16712114389) (lf 933989)) (node (lf 100617059377319) (lf 1695823) (lf 3309861) (lf 100617059377319))) (node (node (lf 918820095555379338) (lf 132503030849705) (lf 136903762043081) (lf 13825064990)) (node (lf 30238650327047) (lf 136901614297269) (lf 136905372803241) (lf 16107044922)) (node (lf 35736342749213) (lf 1745101) (lf 66528440295513) (lf 35736342749213)) (node (lf 12416524455) (lf 62128917192783) (lf 3318163) (lf 12416524455)))) (node (node (node (lf 1335435) (lf 1417261) (lf 63228026216531) (lf 9664413712)) (node (lf 927820697673220230) (lf 98968060313746) (lf 14832738461) (lf 786467)) (node (lf 119307817394327) (lf 279256166205571098) (lf 7584210991) (lf 13825212494)) (node (lf 106113677893777) (lf 15638012103) (lf 16443613405) (lf 106113677893777))) (node (node (lf 7305658333200028598407) (lf 4058562945784431853606) (lf 9003002018649834406036) (lf 10201284632)) (node (lf 10134659219) (lf 1499191) (lf 1859683) (lf 11677679662)) (node (lf 32437673631771) (lf 4362592303) (lf 132506990739664) (lf 15435874394)) (node (lf 1417385) (lf 1679437) (lf 8657969217) (lf 1417385))) (node (node (lf 11476885643) (lf 35737416622097) (lf 118211594469526) (lf 10469769244)) (node (lf 810733705035423890) (lf 66524279136309) (lf 1044962122311188646) (lf 12214681654)) (node (lf 8117288054694580748428) (lf 869298094524989600) (lf 136355885252788) (lf 136354877866086)) (node (lf 100617059360903) (lf 4058707078566841499662) (lf 3244331) (lf 100617059360903))) (node (node (lf 17043571204107) (lf 106114751766673) (lf 136903761928345) (lf 15435874334)) (node (lf 100615582834835) (lf 101717107875993) (lf 61030076604459) (lf 117660629778496)) (node (lf 53328528793625) (lf 56630151012359) (lf 136905641238745) (lf 53328528793625)) (node (lf 11879653513) (lf 62128917192777) (lf 3342701) (lf 11879653513)))) (node (node (node (lf 1543626759) (lf 12684992683) (lf 14228807826) (lf 131951059927056)) (node (lf 97316511015049) (lf 4094107701) (lf 6510338127) (lf 868387)) (node (lf 119307817394325) (lf 35738222026797) (lf 7449927759) (lf 131955220676686)) (node (lf 105563922038928) (lf 14027399305) (lf 1056879) (lf 105563922038928))) (node (node (lf 110511187435657) (lf 97318524510375) (lf 4353854988144777773126) (lf 131951596797976)) (node (lf 10403111059) (lf 4353710855362368126998) (lf 827491) (lf 11677810734)) (node (lf 32437673615371) (lf 4228341791) (lf 1085497268139327664) (lf 16643981402)) (node (lf 1368103) (lf 15906480331) (lf 3195139) (lf 1368103))) (node (node (lf 86321394720907) (lf 35737416572945) (lf 53332287348761) (lf 10469916700)) (node (lf 1237015) (lf 66524279136297) (lf 66528037642343) (lf 12885426234)) (node (lf 8117414157133615890572) (lf 106115221553312) (lf 8121147447) (lf 16107061360)) (node (lf 6715398561535624495238) (lf 114363102478534) (lf 3195205) (lf 6715398561535624495238))) (node (node (lf 25840603750411) (lf 132504104607913) (lf 50033349713947) (lf 16643981342)) (node (lf 118209782161559) (lf 136902151184565) (lf 495454789460115498) (lf 126456722931776)) (node (lf 18143888220177) (lf 127007486189767) (lf 136905574121688) (lf 18143888220177)) (node (lf 15637749897) (lf 132505178595533) (lf 3187075) (lf 15637749897)))) (node (node (node (lf 11208302727) (lf 11879686285) (lf 14832804051) (lf 10200793112)) (node (lf 114910844690577) (lf 16443154611) (lf 6376087583) (lf 1335410)) (node (lf 119309428007049) (lf 12953559221) (lf 62129856716849) (lf 14362083414)) (node (lf 1368227) (lf 8560262142083443769480) (lf 909407) (lf 1368227))) (node (node (lf 2885804043) (lf 96768768688294) (lf 119311441748119) (lf 10940022812)) (node (lf 14161240211) (lf 101717107859607) (lf 1892455) (lf 12214288438)) (node (lf 10470252682) (lf 1581121) (lf 531488535422320690) (lf 933984)) (node (lf 56628540203047) (lf 14027432077) (lf 3211543) (lf 56628540203047))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 53332287234073) (lf 12214255646)) (node (lf 47830836387863) (lf 66524816023593) (lf 132506789404841) (lf 737338)) (node (lf 3468267126078467915790) (lf 811075) (lf 7986798679) (lf 3468267126078467915790)) (node (lf 8486322024707295297670) (lf 113813011087502) (lf 3211591) (lf 8486322024707295297670))) (node (node (lf 96216999387275) (lf 8855301943827497320616) (lf 423388398255423514) (lf 1335354)) (node (lf 963853893275631750) (lf 136902151184537) (lf 16175177933) (lf 136352327729216)) (node (lf 53328528777233) (lf 118211393151111) (lf 136904768684216) (lf 53328528777233)) (node (lf 58827831877675) (lf 132505178595473) (lf 9663922192) (lf 58827831877675))))) (node (node (node (node (lf 1204359) (lf 96218878664843) (lf 1080978823225868432) (lf 105562780467216)) (node (lf 113811198697611) (lf 63225878437907) (lf 53332555767837) (lf 14362001443)) (node (lf 119307280507029) (lf 9150449853405299277976) (lf 7584211051) (lf 933955)) (node (lf 53330676293649) (lf 1035945575462789254) (lf 1941725) (lf 53330676293649))) (node (node (lf 11208417415) (lf 8707709976289488486540) (lf 14564368533) (lf 105563317338136)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 4722803383716721393696) (lf 11677491246)) (node (lf 7969822190145161576584) (lf 12684992669) (lf 132507057856689) (lf 14362230870)) (node (lf 1384611) (lf 113813212455051) (lf 8658034785) (lf 1384611))) (node (node (lf 10403045515) (lf 1450033) (lf 118761685926038) (lf 113260167282716)) (node (lf 99516339658901) (lf 100617260679318) (lf 127558852821190) (lf 12214599734)) (node (lf 121508719730843) (lf 106115557171361) (lf 16712114357) (lf 15435907174)) (node (lf 127005338443943) (lf 61028331806795) (lf 3326245) (lf 127005338443943))) (node (node (lf 918828891648401546) (lf 106114751783057) (lf 119311441666201) (lf 14362001438)) (node (lf 47830836371463) (lf 106115288719529) (lf 1080992019110232232) (lf 933946)) (node (lf 53328528793629) (lf 14228750536) (lf 4722911483303528562744) (lf 53328528793629)) (node (lf 11342766217) (lf 53331750412305) (lf 3162467) (lf 11342766217)))) (node (node (node (lf 1335443) (lf 4094009387) (lf 63228026183699) (lf 9664462864)) (node (lf 927837190347636870) (lf 100067571941522) (lf 121510263619740) (lf 1335392)) (node (lf 101715094462601) (lf 279255615845777434) (lf 7449960551) (lf 13825253454)) (node (lf 106113677861009) (lf 13490512009) (lf 16443613373) (lf 106113677861009))) (node (node (lf 84122371432583) (lf 4058562945784431853582) (lf 1761367) (lf 10201333784)) (node (lf 10403094675) (lf 65424767508519) (lf 63229100089443) (lf 11677728814)) (node (lf 50029859676187) (lf 4362592287) (lf 132506990739632) (lf 868442)) (node (lf 1482921) (lf 6241755211) (lf 8657838145) (lf 1482921))) (node (node (lf 13624369291) (lf 62126769446959) (lf 1777753) (lf 126454307012636)) (node (lf 954848893111279762) (lf 35737953558569) (lf 127558852591782) (lf 131953610063926)) (node (lf 8117414157133615939732) (lf 106115490054320) (lf 8121147507) (lf 16107044970)) (node (lf 127005875364007) (lf 4058707078566841466894) (lf 3277117) (lf 127005875364007))) (node (node (lf 25840603766799) (lf 132504104607917) (lf 977398781112287384) (lf 868382)) (node (lf 118207768879251) (lf 136901614297257) (lf 495455339820105802) (lf 12885639232)) (node (lf 35736342749201) (lf 98530627489893313900199942) (lf 136905641238713) (lf 35736342749201)) (node (lf 15637815465) (lf 53331750363153) (lf 3285391) (lf 15637815465)))) (node (node (node (lf 2617368583) (lf 11611234445) (lf 14363025554) (lf 9664610320)) (node (lf 97317584773263) (lf 12416622771) (lf 6510338079) (lf 1335402)) (node (lf 101715094446217) (lf 35738222026781) (lf 7449927727) (lf 13825359950)) (node (lf 319523) (lf 15638143177) (lf 1056831) (lf 319523))) (node (node (lf 900812294115631238) (lf 97318524510351) (lf 4353854988144777773078) (lf 10201481240)) (node (lf 12013723795) (lf 4353710855362368028694) (lf 860261) (lf 131953073193006)) (node (lf 50029859659787) (lf 4228309039) (lf 65428660183123) (lf 15435874400)) (node (lf 30239724216359) (lf 13758980237) (lf 3293443) (lf 30239724216359))) (node (node (lf 112709673787531) (lf 62126769446953) (lf 66526426882073) (lf 136349911810076)) (node (lf 17044108140563) (lf 66524279136281) (lf 66527500755017) (lf 548922)) (node (lf 3468267126628559306774) (lf 581699) (lf 7986896999) (lf 136355548954736)) (node (lf 8486322024707362447522) (lf 936862535504150670) (lf 3227973) (lf 8486322024707362447522))) (node (node (lf 43432789794827) (lf 132503030800529) (lf 423388948615282762) (lf 11678277678)) (node (lf 118209782145171) (lf 136901614280857) (lf 1941613) (lf 12885770304)) (node (lf 35736342732825) (lf 127008023060679) (lf 136905574121656) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 3219847) (lf 8560118009301034123400)))) (node (node (node (lf 13355786375) (lf 15906250925) (lf 16443416787) (lf 10939990040)) (node (lf 6493974569610265067656) (lf 12685090997) (lf 6376054815) (lf 16644333688)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 4722875450107926216784) (lf 14362124374)) (node (lf 1400995) (lf 1663051) (lf 909375) (lf 1400995))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 119311441649815) (lf 95667980976156)) (node (lf 14161436819) (lf 100617327796375) (lf 61029808365607) (lf 105565330604086)) (node (lf 10403070090) (lf 4722659250934311747616) (lf 531487984525656114) (lf 16643981408)) (node (lf 56628003266567) (lf 15906611405) (lf 3178789) (lf 56628003266567))) (node (node (lf 112710479126669) (lf 132503030849709) (lf 66526963769369) (lf 475166)) (node (lf 47832447000599) (lf 66524816023577) (lf 136904835915977) (lf 786490)) (node (lf 1318945) (lf 11953940565911115726914) (lf 7986798647) (lf 1318945)) (node (lf 1384489) (lf 1712209) (lf 3342663) (lf 1384489))) (node (node (lf 113809185431691) (lf 8855234388183685070992) (lf 1810525) (lf 12885426211)) (node (lf 963870385950048390) (lf 136901614182553) (lf 16175177901) (lf 14362001475)) (node (lf 53330676293661) (lf 127007486173319) (lf 1121530463204868280) (lf 53330676293661)) (node (lf 58827831894059) (lf 132505178579089) (lf 10939924496) (lf 58827831894059))))) (node (node (node (node (lf 1335431) (lf 95669055742114) (lf 1728595) (lf 113259361976336)) (node (lf 113811198697607) (lf 100617462112403) (lf 53332555702301) (lf 14362632278)) (node (lf 88520954929289) (lf 279256166205636650) (lf 7584211047) (lf 117661569302606)) (node (lf 88521223381137) (lf 14027399367) (lf 1941693) (lf 88521223381137))) (node (node (lf 13355901063) (lf 1433647) (lf 14832803989) (lf 113259898847256)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 4722803383716721328160) (lf 113261375242286)) (node (lf 7969822190145161560200) (lf 4362592315) (lf 132507057660081) (lf 136353804124246)) (node (lf 1417379) (lf 113263389532298) (lf 8658034753) (lf 1417379))) (node (node (lf 11476787339) (lf 35737416622125) (lf 972895731106496662) (lf 117658213859356)) (node (lf 117108525703317) (lf 1515577) (lf 127558852821158) (lf 12214640694)) (node (lf 103914386137229) (lf 106115557105825) (lf 136905641074869) (lf 131956831289446)) (node (lf 100616656707719) (lf 61028197556239) (lf 3162407) (lf 100616656707719))) (node (node (lf 918828892453707914) (lf 132504104607919) (lf 136903762043033) (lf 737310)) (node (lf 47832447049751) (lf 106115288719513) (lf 1117020816129196200) (lf 16643981370)) (node (lf 18144022437905) (lf 1630279) (lf 4722911483303528431672) (lf 18144022437905)) (node (lf 15637749927) (lf 62127843434513) (lf 3178861) (lf 15637749927)))) (node (node (node (lf 89070240874630) (lf 7315234859) (lf 118211795902611) (lf 126453501706256)) (node (lf 88520417992845) (lf 1482805) (lf 6510338139) (lf 15435874339)) (node (lf 119307280507017) (lf 1548349) (lf 7449960527) (lf 126457662455886)) (node (lf 88521156264080) (lf 14564335817) (lf 134156258083004) (lf 88521156264080))) (node (node (lf 110511187370119) (lf 4058562945784431820814) (lf 65426915254355) (lf 126454038577176)) (node (lf 12013707411) (lf 65424767508503) (lf 106994141352965631956762658) (lf 11677769774)) (node (lf 50031738724379) (lf 4228341815) (lf 132506990543024) (lf 16107044954)) (node (lf 1482925) (lf 14027432139) (lf 3162371) (lf 1482925))) (node (node (lf 13624500363) (lf 62125695688721) (lf 53332287348809) (lf 10469851164)) (node (lf 954862087250813074) (lf 35737953558553) (lf 127008761233574) (lf 12214747190)) (node (lf 8117414157133615939724) (lf 106115490054304) (lf 8121147495) (lf 933994)) (node (lf 127005338427527) (lf 4058707078016750108686) (lf 3350935) (lf 127005338427527))) (node (node (lf 43432789811215) (lf 132503030833297) (lf 1117012018828214424) (lf 16107044894)) (node (lf 100615582834823) (lf 136901614297241) (lf 495455339820105770) (lf 12885688384)) (node (lf 53328528793617) (lf 98531217821732469624815622) (lf 136905641107641) (lf 53328528793617)) (node (lf 12416524425) (lf 62128917192721) (lf 3309941) (lf 12416524425)))) (node (node (node (lf 4764852231) (lf 15906218155) (lf 1744981) (lf 136349106503696)) (node (lf 114909770817679) (lf 12685058227) (lf 6376087639) (lf 16107462768)) (node (lf 119307280490633) (lf 11658617006051033448476) (lf 7449731119) (lf 136353267253326)) (node (lf 352291) (lf 14564270217) (lf 974959) (lf 352291))) (node (node (lf 900812294652502150) (lf 97318524477583) (lf 4353854988144777674774) (lf 136349643374616)) (node (lf 14161207443) (lf 4353710854812276670486) (lf 893029) (lf 11677876270)) (node (lf 50031738740763) (lf 4228309023) (lf 531488535422451794) (lf 868448)) (node (lf 56628540153895) (lf 14832771277) (lf 3326211) (lf 56628540153895))) (node (node (lf 95118293049483) (lf 62126769446929) (lf 53332287332377) (lf 1335326)) (node (lf 17044108140551) (lf 35737953542169) (lf 136905372803303) (lf 13825065018)) (node (lf 3468267126628559306766) (lf 614467) (lf 7986896983) (lf 16643981426)) (node (lf 8486285992611741450374) (lf 114363102478478) (lf 3293509) (lf 8486285992611741450374))) (node (node (lf 43432789794823) (lf 132504104607889) (lf 423388948615282714) (lf 12214255651)) (node (lf 118209782145159) (lf 106115288604825) (lf 62129722712141) (lf 131954281152576)) (node (lf 53328528777241) (lf 118210990497927) (lf 136905573990584) (lf 53328528777241)) (node (lf 1400875) (lf 132505178595529) (lf 83572547584016) (lf 1400875)))) (node (node (node (lf 10134610055) (lf 12684992653) (lf 14295916693) (lf 95667712540696)) (node (lf 7674566190327676371080) (lf 12416622741) (lf 6375989279) (lf 100067235512366)) (node (lf 7969714099905612644488) (lf 12953559213) (lf 4722875450107926216752) (lf 126458199326806)) (node (lf 1466531) (lf 58829174317131) (lf 778303) (lf 1466531))) (node (node (lf 10403029131) (lf 96768768688270) (lf 118211661586583) (lf 100066027552796)) (node (lf 7748434236364146507923) (lf 101167352135846) (lf 4353927054535982596166) (lf 113261912113206)) (node (lf 51131384569883) (lf 4722659250934311682080) (lf 2007157) (lf 15435874405)) (node (lf 88859811084653856798556166) (lf 15906480269) (lf 3227941) (lf 88859811084653856798556166))) (node (node (lf 112711552868493) (lf 106114751783081) (lf 136903762043093) (lf 12885426206)) (node (lf 30238650327059) (lf 106115288719541) (lf 136904835915945) (lf 15435874362)) (node (lf 18144022470681) (lf 1679561) (lf 7986667575) (lf 18144022470681)) (node (lf 3825541159) (lf 53331750412365) (lf 3342667) (lf 3825541159))) (node (node (lf 96216999387271) (lf 8855301943827363070096) (lf 53332555817045) (lf 12886237248)) (node (lf 1253401) (lf 7084382990303170461848) (lf 132507057627309) (lf 737347)) (node (lf 35736342700049) (lf 127008023044231) (lf 2007277) (lf 35736342700049)) (node (lf 58827026554891) (lf 132505178546321) (lf 95667175669776) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d66306824f0d59 0x1d6e12782570d45 0x1d6c2ff824d0c09 0x142424983c88eb7) (w 0x1424387475d87c6 0x664260475f8a0e 0xe3c1b24761832a 0xf6c1c383d68ec7)) (q (w 0x1d1c28586b08ecb 0x141c28a86b48ecf 0x1b411647678ece 0x1dae12583408ed3) (w 0x5523b6c45d0c5d 0xfd41eb476f826e 0x1d2c3b687348ee3 0x1dce09b86dc8edb))) (q (q (w 0x1a7a3bac46506c9 0x12a23bbc32b0652 0x14823bcc171092a 0xcb40ac477b84ae) (w 0x1dfe0f182c08efb 0xac23c0c5070b41 0x13a23c1c32905a2 0x7c1ec478583ce)) (q (w 0x1e261d787628f0f 0xfe41b2478b87b2 0xd9c219478d87ea 0x1e460dd822a8f1f) (w 0xd023c9c3dd0951 0x39c3b74795849a 0x12a23b7c49102e2 0x197a3cbc3ef0302)))) (q (q (q (w 0x11223ccc6bd066e 0xca435d479b81e2 0x154438f479d864e 0x14343a3479f8a9e) (w 0x156c39347a18a0a 0x55a3cfc79f0e96 0x1e960b887a3826e 0x1e9e2a8855f0da1)) (q (w 0x1e9c39385530d81 0x1e2e3c583da8f4f 0x1ea62a785530d91 0x1ea4368855d0e95) (w 0x123c24a86668f53 0x1ca424d86688f57 0x7f411647ab8f56 0x5c40b6860c8f5b))) (q (q (w 0x18241bc860e8f5f 0x1c641bc872a8f63 0xe2c26184e68f67 0x1ede1d283d28f6b) (w 0x14b23dcc24d0455 0xda3ddc5310772 0xe3c22447bd8036 0xdd40eb47bf870e)) (q (w 0x134c2b447c18052 0xe0c1f983648f87 0x3640ac47c5870e 0x1f2619b816b0f8f) (w 0x135c3e5c1cd098d 0x1bdc35186bd0de6 0x119c2bd47cd8df6 0x1f4619086d28f9f))))) (q (q (q (q (w 0xcfa3e9c687001d 0xc8432f47d5864e 0x1f6613983528faf 0x1f6e33485ad0cbd) (w 0x1f7631285ad0c59 0x19723efc4970ccd 0x16b436e47e1865e 0x16b437647e38da6)) (q (w 0x1a2400747e58e52 0x19fe33f800e8d13 0x3a346c68d001d 0xde41e9467b8cf6) (w 0x1dd623087748fcf 0x4e23f4c1cd0475 0x197a09cc13b0012 0x3a09dc3270666))) (q (q (w 0x81411f46798cf2 0x1fb612c83508fd7 0xb4439347ef863e 0xb123f8c6eb0d82) (w 0x114436847f3839a 0x15da3fac6c50d82 0xb4439e47f788ce 0x6c23fcc6c50dde)) (q (w 0x1a1c0d847fb84b2 0x17462e8835c8d0f 0x198a3fec5530ce5 0x17123ffc66f0a12) (w 0x1fea2dcc1a30b72 0x67c16245c584be 0x13ec29547fb8336 0x200e19a86a29003)))) (q (q (q (w 0x201637d854d0df1 0x201e36285530e79 0x202637585570df1 0xf62405c2670699) (w 0x135c337480d86f2 0x203e334866b0b52 0x204639184d70e3d 0x204e33485a50ce5)) (q (w 0x20562d185a90e79 0x205e37785a50df5 0x205c2d685a70e79 0x1b142d286d0902f) (w 0x206e13683509033 0x67c15f481d863e 0x124044481f8336 0xafa044c3d907a6))) (q (q (w 0xccc3504821852e 0xcc432e48238cb2 0x209641183318672 0x207c0e688210b89) (w 0x1f7e3ef86648b8b 0x1f7c24e849b0e31 0x19bc282866c8fbf 0x20860e68242903f)) (q (w 0xf641eb8385009e 0x144c3314827810a 0x143c33648298cd6 0xc54326482b8cc6) (w 0xc54372482d8dbe 0xcac32c482f8ca6 0xce435148318cbe 0x3a418c831065a)))))) (q (q (q (q (q (w 0x1fec00746758cea 0x1a0e341800e8ff7 0x20ce33884ad0cd9 0x1d2a068c29901a1) (w 0x8ba41ac7350b4a 0x1f1429848378672 0x122c19281509073 0x20f620784449077)) (q (w 0x66c0eb483f88c2 0x14b41c884e683af 0x141c3a648418a5e 0xa6c14548438a1a) (w 0x70c12f8240908b 0x156c2aa8724908f 0x19ac095864c9093 0x16943aa484b8dbe))) (q (q (w 0x14c2426c8150e72 0x1012427c38f072a 0xf641ed838f075e 0x1d3428886b490a3) (w 0x142c28286b290a7 0x114435c485390a6 0x144439b48558d52 0xd8c20248578d5a)) (q (w 0xdf41ec440586c2 0x6ac0d7830290b3 0x2176141830890b7 0xe6a42fc1e904f1) (w 0x17cc2d7439b83e2 0x21860d180010b7a 0x15920fcc1f903fe 0xb4437a41ff89a2)))) (q (q (q (w 0x16bc00048638ea2 0xe1c1c245af8b62 0x219601383d88b63 0xf5a433c2d50569) (w 0x8222d8c3db0b62 0x6cc15a48698422 0x21b6122834090d7 0x21be16782d10c6d)) (q (w 0x1ae20eac19b03a9 0xd92438c6e703fa 0xa0c186487387ee 0x21de127852090eb) (w 0x21e60d981f70485 0xac243dc3150679 0xfbc290487d8506 0x2206168865e90ff))) (q (q (w 0xaca441c4230a95 0x221e16a888581b2 0x110e3ba80ed0885 0x19ba444c2830565) (w 0x86411f488b84ce 0x78411f488d8426 0x2246203853c911f 0x140a449c2e50699)) (q (w 0x136429548958a4e 0x2266187833e912f 0x184a44dc4d10ad1 0x1d6e3ad86b50496) (w 0x8aa2b2c53f0ac9 0xb5437d489d83fa 0x1dfe3bf81d6913f 0x112a450c37907b5))))) (q (q (q (q (w 0xd92451c0250052 0x1efc22288a58842 0xdc41e948a7876e 0x9401484489153) (w 0x14bc0f684e69157 0xdec22548ad8a56 0x22c620d8364915f 0x8b2459c2810619)) (q (w 0x6ec26048b580e2 0x14ee141853a916f 0x15cc2bb81f109c9 0x1dfe3bf82c49173) (w 0xd4230ec61d001d 0x52245dc353053a 0x3a02bc057063a 0x8641a741a5834a))) (q (q (w 0xe241c048bd86a6 0x23061f784a8917f 0x1e6a461c04d07b5 0x7c42bb479b8eea) (w 0x36c0aa48c58ae6 0xa1c16048c7893a 0x232e2a685a09193 0x231a466c40b08ed)) (q (w 0x16ac2d048cf8256 0x234e139852c91a3 0x235600e838d006d 0x135c29841ef83de) (w 0x2366199815491af 0x6241a748db826e 0x237e09b847891bb 0x6c2470c3a109e5)))) (q (q (q (w 0x73c0e2800f040a 0x14b427f836491c7 0x1bc0ab48e5909e 0xccc095815491cf) (w 0x134c22e856891d3 0x17dc0b0861891d7 0x23be1bc844a91db 0x222447c88f0485)) (q (w 0xf5a478c3d90042 0x177a479c04d008a 0x41d185b70b9e 0x177e2a785a08747) (w 0x10da47ac3e30a39 0x4b40aa48f781ba 0x23ee1f283ca91f3 0x10da47ec06f02b1))) (q (q (w 0x120c25248ff81ce 0xcdc07381549203 0x72426d84c69207 0x241e22e84a4920b) (w 0x1292484c27106a5 0x20942d0490b88fa 0x243e0f081d6921b 0x1682488c16b0c3d)) (q (w 0x17641ae49138a26 0x2456016811c8bb3 0x221248bc3370d3d 0x60c19e4885866e) (w 0x246e03481589233 0x15ca48ec3dd094d 0x5bc254491f8a46 0x248e1b483c89243))))))) (q (q (q (q (q (q (w 0x249622080270889 0x249e1eb802307a5 0xf6a494c3dd0941 0x9cc1a6492b803e) (w 0x24941c18440925b 0xf4c4938384925f 0xb0401281d69263 0x16a447a4933857e)) (q (w 0x24d61b4843291eb 0x5740b883510d45 0x24e61f184a0926f 0x15ea49dc0b70581) (w 0x24f626f84c703c6 0x137c49fc1c9098d 0x17562ea835c9283 0x131426380290701))) (q (q (w 0x25161be84ce9287 0x1e162628785099d 0xf624a3c4d70ae5 0xba416149498042) (w 0x25360c184a89297 0xc32488c9110cb1 0x1d9c2d0494f826e 0x254e0f384e492a3)) (q (w 0x110422580f308dd 0x175e2eb835c92ab 0x255e32c816b0949 0x12fa48ec91d0a5d) (w 0x245c32c495986d2 0x256e23e84a6922f 0x9cc4aec1f10699 0x25861bc844092bf)))) (q (q (q (w 0x14aa3aec3670eb9 0xba42bb496389ae 0x1ef60f287bc92cb 0xa2a068c0af01a1) (w 0x66c0e9428b833e 0x76e0cd81da83a7 0x81a258c1a10961 0x6741044207833a)) (q (w 0x7660cd81d88413 0xa22146c19f0519 0x67c4224289833e 0x1d6e19d875a908b) (w 0x80a434c19d10d1 0x66c3e04203832e 0x1de62d687788f83 0x15021b7c35506dd))) (q (q (w 0x12dc27c44b98972 0x7060ca81c089f3 0xdb20dfc195037d 0x664257436d86aa) (w 0x150624a87c8895f 0x20ea3e4c0ed107d 0x203c409483b80c2 0x20fe24d88da901f)) (q (w 0x23023cbc5a90f2d 0x12543d248c18b52 0x1dbe19b876e8f4b 0x238a2e2c3430b89) (w 0xd5c1d148e3833a 0x221e19b88868747 0xaca0fcc19703f1 0x124421b4967866e))))) (q (q (q (q (w 0x233e19988ce886f 0x12a24b4c5ad0949 0x127c473496b8926 0x25b624a815491cf) (w 0x23fa4b7c48f08ed 0x169447548ff8abe 0x23de22988f691d7 0x22dac5b50001)) (q (w 0x16cc00045b78b6e 0x16ce2de81a28003 0x68a2dec5bf0345 0x170c0d145bf8b82) (w 0xd762e9835c8347 0x171a2e0c5f30bc9 0x17d400045c38be6 0xd762fa835c8003))) (q (q (w 0x17522dec5f10b79 0x17b42df45c78be2 0x16d62f185b48b7f 0x16da2e9c5e30bad) (w 0x66c00745b78b9e 0x6a60d4800e8337 0x3a0d0c1a1001d 0x67c007419d833a)) (q (w 0x69e0d3800e833f 0x3a2e7c657001d 0x1a6c00745d58d22 0x178e34b800e8baf) (w 0x3a2f2c63b001d 0x1a5400745ed8d3a 0x3e2fe800e8be3 0x6c2003c0070361)))) (q (q (q (w 0x340d8400b8016 0x12cc1ad84ae801b 0x12be0f387b48363 0x1e0a2f9c3b91129) (w 0x127448145f58aa6 0x18ee19987a48bfb 0x209a32bc49b11bd 0x57c46746918006)) (q (w 0x1a5e0b788e68d2b 0x233234dc49d11fd 0x153c475469d892e 0x1e962af88f68f07) (w 0x248a3dac36707a5 0x1682413c50d0742 0x1c0cf48958a1a 0x126c32c48cd8016))) (q (q (w 0xef429748cf8d56 0x23ae27d88ac91bf 0x1dfe00280b70efd 0x10d247bc1370611) (w 0x4b42fe48ff81ba 0x248e07389669207 0x16824b3c50f0b41 0x1241d4497190a6)) (q (w 0x25d61ec83d312e7 0x1aca4bbc3670791 0xc741a8497992ce 0x25f605b841092f7) (w 0xe741d087e70d4d 0x2606436852e92ff 0x19d24c1c5530b41 0x2616005800d000e)))))) (q (q (q (q (q (w 0x231a4c3c12908f5 0x39c0ac48c7825a 0x3d407b86749313 0x26360f082be9317) (w 0x26124c7c37f0895 0x11da4c8c2f305f2 0x14344ac4477825e 0xc1c283d892b3)) (q (w 0x24c41d489938092 0x147627a851c932b 0x66a4cbc5090b41 0x102c49a49998042) (w 0x266e0248674926b 0x48a4cec4ad09d9 0xe841e4499f806a 0x214c48649a18a1e))) (q (q (w 0xd3c10c827c921b 0x36c0ac49a386a6 0x269e2ab85a0934b 0x1ac44d4c5550b41) (w 0x1dfe05e877e9357 0x33a4d6c2e711b9 0x26be0a9814f015a 0x25e24d8c0230895)) (q (w 0x209435b86b90a9a 0x2446488896a9367 0x83e276820f09f1 0xdba4dac17d12d1) (w 0x122c1b24017802e 0x101c23a436f8912 0x26e60f98124936f 0x104a2f5c5b90bd5)))) (q (q (q (w 0x26ee2248441016e 0xdd44dec4d90989 0x270607981d2937f 0x1a8a4e1c27706a1) (w 0xdd426249c58642 0x27261788984938f 0x272e1c583870a55 0x273629783910a59)) (q (w 0x5e1e580170791 0x11221e4c4fb06c9 0xecc1d349cf81e6 0x274618c800a874f) (w 0xcf24c7c0f7131d 0xc40fa49d382e2 0x133c1c584c693ab 0x27661f184a893af))) (q (q (w 0x19d24edc37f0891 0x26ea4eec0f101da 0x15a21bac36106ea 0x9dc1a949df858e) (w 0x16f42e5820293c3 0x16f61f184a68407 0x155448945cb8d6a 0xba41a649138d62)) (q (w 0x131401481d293c7 0xa5414549e5898e 0x1e224f3c2c50586 0x13841b249e98832) (w 0x118c22f836493d7 0x27be226877893db 0x271a4f8c4dd0989 0x3dc4ed49c789ba))))) (q (q (q (q (w 0x13141c4894293e7 0x11ac234836493eb 0x27e617d835293ef 0x1d8e21083b70ec5) (w 0xb0a4fdc2fb0af5 0x3cc2bd84490986 0x15d24ffc2ef13fb 0x282500c54505c6)) (q (w 0x1d742204a0380d2 0x15da239c40708e6 0x15ea3aec54705c6 0x281e26f8a0585da) (w 0x282619183251309 0xf8c359850f0a39 0x3d44224a0b8d6a 0x26ec26182c3057e))) (q (q (w 0x282c2c785430ada 0x11f4241863d1412 0x1a7c2ab86a909a2 0x1ac426f84d70ab2) (w 0x11d2505c6b70aaa 0x1ad4505847908e6 0x155435486b109ae 0xe8435b89790aae)) (q (w 0x26cc35686ab0d66 0x13141ee897688e7 0x2c441d49778a56 0xaec22284130176) (w 0x26144e38365098e 0x1a7c2a18545140e 0x15cc2bd86a90d62 0x25e42ab85550ab2)))) (q (q (q (w 0x1aac35b84830c7a 0x11cc4d986ad0962 0x261428089769417 0x150c1b28545140e) (w 0x1a8c0c185cb0ae6 0x271c17782e90c3e 0x155c2ac86a90d3e 0x12c435b857b12f2)) (q (w 0x1aac35983a10a1e 0x282c23989b30d5a 0x1acc28786b71356 0x282428e858e88e7) (w 0x24e423e84830c7a 0x135c26f86b507c6 0x113435584d10ad6 0x11cc4d985970d5a))) (q (q (w 0x119c22689108a3b 0x1ad22e5c5570d52 0x172c1ee83e31002 0x1aa44f686ad0a3a) (w 0x26cc23986b70aae 0x155449a447392f2 0x1adc23989128a3b 0x172e49e89e488e7)) (q (w 0x14ca488c18312d1 0xe743da453384de 0x11343dac43308ea 0xb0405e86749227) (w 0x133c4c581d111de 0x1ac434f83790f6e 0x1ac249ac5550ab2 0x1acc286885309ae)))))))) (q (q (q (q (q (q (q (w 0x25de1bc84c49273 0x24c24bcc40b0865 0x25da4c5c3d30712 0x1adc2aa86b10962) (w 0x119c4ab861e9357 0x244a4abc44d0d5a 0x1aa42ab840b1252 0x1ab423986a712ae)) (q (w 0x244e355844d0d6e 0xaec4abc4b1099d 0x26ec224841d0aee 0x1ac434f896106f2) (w 0x155c2aa85590d52 0x12b425f49b38d6e 0xf4c3f383670d62 0x28362a385769417))) (q (q (w 0x1e1e1bd87870891 0x283e1b085431171 0x24e428689770d61 0x1a9c2d086b30962) (w 0x1f41ed4a1188e6 0x285620e83649427 0x11cc35389b31421 0x135c0eb4a119226)) (q (w 0xa4425c4a1789c6 0xd92148c5370a7a 0x9bc29744b98a86 0x187c22984329433) (w 0x13142e5836705de 0x24e4286857b0d62 0x102c2d086b30962 0x1a9c4d98a110d52)))) (q (q (q (w 0x244c35b86ad08e6 0x23fe22988fe8867 0x172e2bd82ef0b95 0xf62219c4330d55) (w 0xde43f387871336 0x30e06182a89227 0x112249cc8950d65 0x25841bc8913016e)) (q (w 0xd841b889ba9227 0x284602383d69337 0x117422489dd0c3d 0x26dc4aa49dd889a) (w 0x841d481d306c6 0xf644bf83950092 0x1acc21989130fce 0x25dc1bc84cf03ce))) (q (q (w 0x1aac23986a70962 0xf7425086ac92ff 0xc4e0497f92fe 0x11744ee84490c3e) (w 0x79c4bf89b7889a 0x1ab41bc8977099e 0x1a9c25884330d72 0x1ed4353497f88e6)) (q (w 0x1534355840b08e6 0x215435b86a91252 0x10cc35c86ad12fe 0x24a644a86b08f6b) (w 0x24a21aec35d0bb5 0x1ae42a686b30f6a 0x2612219c6b70866 0x16e22edc31f0636))))) (q (q (q (q (w 0x12fa128c25104aa 0x840e947b586ce 0x27060c5834e92ff 0x22924eec2e9069d) (w 0xe2c1e948a58762 0x287607a84449437 0x135c3f383b30a55 0xfcc4394a1f87e6)) (q (w 0x22a61fb88a890e7 0xf62510c1e90a61 0x25ce1bc87e712e6 0x25d2511c0e7107d) (w 0x136c4694a2586e2 0x9c413589c8944f 0x187c0ae8937069e 0x1a8c0b785ff02d6))) (q (q (w 0x135c4bb493782e2 0x133c26d89b69393 0x272435c837912ee 0x25160e88944936f) (w 0x12c42c783b91269 0x15c42b584df1412 0x1ac44d989ab13da 0x1adc2a685550d72)) (q (w 0x26ae20c8412926b 0x12433a801f11de 0xde43f3891307b2 0x112405b89609227) (w 0x24d44b849b386f2 0x1ab435584830c7a 0x11cc353843308fa 0x7842664a298d52)))) (q (q (q (w 0x74c0588954899b 0xed4010836302a2 0x1f9c1ec89731226 0x12c426284cf03ce) (w 0x108c4b0495586f2 0x148c1b2858f083a 0x79c504895507e6 0x133c26289c9137e)) (q (w 0x18f423e8a290962 0x1ab421986ab0906 0x1aa423986a706f2 0x2ec05988ee92ab) (w 0x28a43c989129453 0x1a9c35486ad12aa 0x24e4358491388e6 0x18f435489351226))) (q (q (w 0x11f435686ab0906 0x244e23986a70866 0x74c49cc2bb0aed 0x10743c281e7004a) (w 0x13144db89bb0892 0xde44b08375099e 0x1acc2588929089a 0x1a9c35489351226)) (q (w 0x120c31e847d08e6 0x244e35684330d56 0x24d626283950f09 0x255626b878f0989) (w 0x152c153898702a1 0xe741da8a090b1e 0xf4c26d836309f6 0x12c435584c512ea)))))) (q (q (q (q (q (w 0x120c31e847d0f1e 0x12c4219897112aa 0x1adc2ab86ab0816 0x11cc35386ad1226) (w 0x1acc49486ad0f26 0xed635b89130aae 0x11ce26f82fd0af5 0x12c42e584d712e1)) (q (w 0x1acc25682908b97 0x187c2f785cb0d62 0x215422784530ba6 0x102c1da844d08a2) (w 0x11fc489842d0aae 0x1a9435786ab0902 0xa4635b84330d5a 0x74a1b9c37313e1))) (q (q (w 0xee41b243b583c2 0x6c60d884f2889f 0x24da2e5c40b0869 0x18f432c8171138a) (w 0x1ab414884330906 0x1e7c2d042918d56 0x155c06d85ca8867 0x187e18c81488bdf)) (q (w 0x1a961af838912e9 0x7b42b885db069d 0xd3a357c52f0a56 0x1abc27e85871322) (w 0x1ac62b5858e8d5f 0x2156297852b068e 0x26442ba85250699 0x244e2bf84fd0b0e)))) (q (q (q (w 0x57442a847d0945 0x1ae4489844d0d5e 0x1ad42d686a30b4a 0x15142bb49298b52) (w 0xf944948991126f 0x9b413b89850bfe 0x244c297852b03da 0x169435c85ad0d46)) (q (w 0x15f22ffc5a90d6a 0x9cc4c889850a8a 0x24a6295853109fa 0x15c427185db0699) (w 0x15142c749558a52 0x234c13685db130a 0x244c3b189550a5a 0x11f432b865892ab))) (q (q (w 0x176c1a6856d0b1e 0x1a84489852909c6 0x196635386b30742 0x14b42bd826d1321) (w 0x17fc48989550cb2 0x1ae42d686a30d4e 0x1ab42d486b50b4a 0x26142a285748bff)) (q (w 0x196613682731322 0x1a722ffc5ff0d55 0x17fc1484971825e 0x244c42a86ae8bff) (w 0xd941de852a8d5f 0xec4505898a90ab 0x134426b84e106ca 0x1acc48986b70a56))))) (q (q (q (q (w 0x164c2c886af0842 0x169435c85ad0d46 0x1a8c4aa85a90d6a 0x1ad42d286b90b5a) (w 0x24dc4c246af8b52 0x138c297826d1322 0x163a359c9291226 0x176e48988c50bb6)) (q (w 0x229e45380d30565 0xa0c453869d0d51 0xb1c174812f0d3e 0x11f42bb86b70d42) (w 0x176c244841b0c7a 0xfcc1fb83650a86 0x1ae435a86af0d66 0x16b42d285a90d46))) (q (q (w 0x17fc35582910b22 0xbe42bd42918d5a 0x17fe2b5852a8bb7 0x129a31ec2a50ae9) (w 0x2dc0cd46a187de 0xdec22446ab804a 0x1b2c28786be8d5f 0x1ad616e86d08d67)) (q (w 0x8fa35cc483094d 0x10643c548a783ee 0x244e457837b0892 0x16da494c24d067d) (w 0x16ca4aac1310266 0x26d24c3c2470492 0x9240d149b78906 0x2c33c41a3848e)))) (q (q (q (w 0x14143654247801a 0x8dc1da42498d9a 0xecc4ba43b58042 0x271626783b50a5e) (w 0x27124f8c2670475 0x1b2428286cd0962 0x1afc1ec83d30a1a 0x25ba4e2c6cb0a1e)) (q (w 0x91a504c1370906 0x1fc1204247800e 0x28ae134823e9417 0x2482516c25d047d) (w 0xf742cd8593089a 0x1b341fd86010d8a 0x143c35f89c50a0a 0xf6a490c65b0d96))) (q (q (w 0x106420849c5810a 0x1b044bc86ce945f 0x7641214a3186f2 0x135c4004a33911e) (w 0x143451886c89003 0x165c22686c30d96 0x166e49083670b36 0x21a612088690485)) (q (w 0x822490c2090475 0x9a41204a31842e 0x28de0e284c6946b 0x25f22cdc59b0d65) (w 0xebc1d4497d8832 0x28ee17b83529473 0xbc41a74a3d84e2 0x9ac4bd4a3f8632))))))) (q (q (q (q (q (q (w 0x290e18c834e9483 0xcb4522c5ad0b41 0x29260418240948f 0x292e0a780ad02a5) (w 0x13c2526c1e703b1 0x71411d439f873e 0x294610c852e949f 0x91a2e5c5570b95)) (q (w 0x55a529c2f105ee 0x152a52ac12d0936 0x5ec31c4a57883a 0x296e0fe84ee94b3) (w 0x29761bd808107b1 0x297e22086ab0891 0x13ca435c86b099d 0x9744204a6183fa))) (q (q (w 0x2d40cf4a638356 0x28e651c83d894cb 0x27a61ec89e90891 0x112c22283890705) (w 0x29a60e682c294cf 0x29ae0ce819b0485 0xf5c1bc804f1465 0x14a42b94a6d87b2)) (q (w 0x133c0f381d294df 0x60c31541d3898a 0x227644e873694e3 0x482539c1fd0e6d) (w 0x10642244a758182 0x18321bdc37b115e 0x934125873907f6 0x29ce53986dc94ef)))) (q (q (q (w 0x15d253cc379099d 0x7f43c84a7b89ca 0x29f61bc81d28f23 0x6b40f1828b0581) (w 0x180a53fc9e703ae 0x134428f4a81849e 0xd541ae836c8a3f 0x22844f488ee86bb)) (q (w 0x12cc430436d86f2 0xe2c224435b86b6 0x7f418344b3872a 0x8401184ce90c3) (w 0x2a0e126822c93d3 0x1112542c0bd0889 0x1efc5124a8788de 0x6cc11547bf86be))) (q (q (w 0x2a2626b84c6944b 0x131a433c0dd10cd 0xec41d4451f8a3e 0x2a361c583849517) (w 0x14e2547c3890709 0x13842954a91895a 0x16ac1f3877a9527 0x1e42fd477b8a12)) (q (w 0x1b43034a9580e2 0x1af254bca950cc6 0x196a3bbc7771006 0x562401c339066a) (w 0x16a44ec4a9980f2 0x197c0b786049537 0x142447a4a9d8dde 0x19bc095865091eb))))) (q (q (q (q (w 0x23d43624a9f8dc6 0x2a8e0f485749543 0x2a9637480790cbd 0x2a9e30a82650df1) (w 0x2aa600580070bad 0x2aae12f8259000d 0x2ab612f82591199 0x2abe00580070cf5)) (q (w 0x2ac600580070d11 0xcbe33c832f0cf5 0x8ea3f0c7e10cb5 0x2c003819d0336) (w 0x1c00585ce9567 0x91c19b8ab5801a 0x8ec0228998956f 0x102c4b74999847e))) (q (q (w 0xcdc19986ba9573 0x2af60068aae9577 0xb9c55fcabb0fc1 0x245e40189169583) (w 0x1e62559c00d1565 0x4ec32e47998f3a 0x3433f4ac39582 0x1b4a562c0070016)) (q (w 0x2b0c1968ac78276 0x3bc1624ac19582 0xe843764ac38396 0x2b2e25688e09593) (w 0xe02015c37d0055 0x78c11d4acd93ae 0x106c2084acf83d2 0xbe017811e95a3)))) (q (q (q (w 0x1c4a569c4fd14c5 0xf3256ac3e507de 0x2b5e1b4859f0b3a 0x2b66399845d0c55) (w 0x2b1256dc4b309cd 0x190256ecaaf064e 0xb1256fc6dd0906 0x15c44bb4ae18396)) (q (w 0xcac4c24ae39366 0x104c5434ae5958a 0x17ea543c35f06c6 0x16544834ae78f2e) (w 0xbe41a94ae98b3e 0x2bb60e7824095d7 0x2bbe00f80250481 0xb0c15f8af194ca))) (q (q (w 0x15dc1ca895295e7 0x142c2904af58aea 0x2be61b1840295ef 0x2b3c12080470411) (w 0x2b3e0f481e30356 0x2bee13782751569 0x14b257ec033023d 0x13f45284aff89ae)) (q (w 0x2c063d5891094a3 0x244630d89110cbd 0x15ec2c581e90a59 0x2442581c4e3118a) (w 0x1eac23e82f905fa 0x12a2488c44d0cd2 0x162c2954b058b5a 0x2c0c3b189110aea)))))) (q (q (q (q (q (w 0x16b448c458b89c6 0xa0c41985389223 0xbb4263865b0cd6 0x138c2bd84b103c6) (w 0x246632e86710a7e 0x15642bd82ed0cb5 0x231427186711232 0x2c0e06e88889233)) (q (w 0x16b42ae88950cd9 0x4ec32d87ab0cd2 0x19ac17982e30cbe 0x11da583c545128e) (w 0x2c1c2bb4b098816 0x197448c8ab50a8a 0x2c1e4db865e9233 0xc8c18d86670c72))) (q (q (w 0x291432f4b0b8b1e 0x19b42868587069a 0x14944f686650ab6 0x15c42268b0b09f6) (w 0x19ac2b586690f56 0xc6c4054b0b89ae 0x198a586c8250276 0x119c332898b12b2)) (q (w 0x197c13b834f031e 0x19c44198555136a 0x19ac226852f0cda 0x20ce31c86690f56) (w 0xec4419831b160d 0x199c31c836509f6 0x11f41b787630842 0x1eac3348b0d1616)))) (q (q (q (w 0x138426b8571156a 0x113432e84d109c6 0xa742ba48339232 0x11345808668936b) (w 0x186c179865f08fa 0x2c062a2857505ea 0x2464580858b1569 0x15fc551458b9066)) (q (w 0x2c12551c52b0a62 0x197c3d58669030a 0x113457d82730bf6 0x253257dcaa307ba) (w 0x15d417c865f0b5a 0x186c3d586690a86 0x14b427d89f706ca 0xe3c1ee844d15f6))) (q (q (w 0x20cc48c8ab51546 0x15144da858e929b 0x155c20588fe936b 0x280433886670cb6) (w 0x199430d86690f56 0x26d427d89ed13ee 0x2464419858b129a 0x1f8416f8b0c8b17)) (q (w 0xffc1b248338cba 0x2140438a6491ff 0x246612082bf0586 0x15c40f8839509d1) (w 0x2a8e26f84c6929b 0x1405b82c11499 0x2c06026813c95f7 0x2992582c08307ad))))) (q (q (q (q (w 0x90416182bf00fe 0x11442bd8672960f 0xec44ba4b0b889a 0x231a586c931070a) (w 0xc942c74b0f8b2a 0xba415f4b1186de 0x66c56e832f1627 0x2b04090432f833e)) (q (w 0x2c561c884e895bb 0xb7c58bc31f1569 0xd3a58cc35306a2 0x2c7616f8b1b8636) (w 0x2c6658c8259156a 0x2c6258fc2e90af5 0x18b258ccabf0666 0x1cf222ac45108aa))) (q (q (w 0x115622a863708a6 0x2c8638d845d0c51 0x97c591c2e506a5 0x4ec55f8b19164b) (w 0x2c9e05e828a9633 0x14a411f4b298536 0x1c9a595c39109ca 0x11da22ac4551642)) (q (w 0x114c3834b218906 0xa6c15f4b2d8c4e 0x18d4229873a965f 0x2cce18f834c9663) (w 0x21fc2fd4b3584b2 0xd34337824504ca 0x11c11d487f9016 0x70c4238b07166f)))) (q (q (q (w 0x1f5c18f818f156a 0x96455a4347868e 0x15141a3834d04be 0x1174339896505d2) (w 0xd1e30d844d0cd2 0xb0c15f80b50515 0x2c1e59a8ab48faf 0x2ce63eb81c31569)) (q (w 0x4ea59dc5030b1d 0xccc1938b19068e 0x2ad21a3c825157e 0x2c7c3394b198636) (w 0xd4332839908a2 0x2b7409380ef01e6 0x9641328ab50546 0x2b041a7835304be))) (q (q (w 0x1992151c44d0cd2 0x2c7c33984510892 0x11343348399071a 0x197c41282a3020e) (w 0xd1c19987e1064e 0x70c0e5803495bb 0x2b040838add0586 0x197c41282a3031a)) (q (w 0xccc3f08347064e 0x11442228664820f 0x107c21489650ce6 0x1134160812301a2) (w 0x21fc1528b0681a3 0x6b40d58b3890ff 0x19cc268896510fe 0x3cc33284511616))))))))) (q (q (q (q (q (q (q (q (w 0xa8c0c4810701a2 0x16742ca844d0cd2 0x197c3f083471582 0x34641283270666) (w 0x41e18e83191569 0x902151c08514d9 0xefc0324327966e 0xbe41798ab4868f)) (q (w 0x7b40f382408fc3 0x2a3459583d890ff 0xd7c1d4876494db 0xda61b48436951b) (w 0x19a221bc38d0069 0x1ebe3d785fb030a 0x2b06139826d048d 0x2b7636683e30d7d))) (q (q (w 0x2bda585c16f02ad 0x4ac1844b378b52 0x2cf628885a09673 0xcfa59fc5110f59) (w 0x17ca5a0c31502fa 0x10ec4be45f3843a 0x294e1738a5292fb 0x28fa3d7c7af1539)) (q (w 0x344664a3f8312 0x2a4e1fb8a92919b 0x2b8254ec4970b95 0x12644134ae181ee) (w 0x1e8e24d87a2904f 0x25e228ec4990a39 0x57c46349798aae 0x1a961c786a4918f)))) (q (q (q (w 0x291a4c4c49d1311 0x6641ad4a47892a 0xd6e2d485bc8333 0xa8a248c4910f49) (w 0xcac54142a38006 0x1e960af8b0e8b7b 0x11ea4cbc5a9132d 0x126c2f74a83892e)) (q (w 0x127624e89a48937 0x1e522f7c5a50951 0x169c4c047958656 0x21ae2a9886a9303) (w 0x1e8a4d2c48f0949 0x125c4bc4b0f8666 0x25e6231899a892f 0xd6a4c4c3371311))) (q (q (w 0x144452d435b8926 0x26de24789b694b7 0x16f254dc4931535 0x143c47045bd8a16) (w 0x124e24989969687 0x19624b3c49912cd 0x155444a465984ce 0x1e562d58794932f)) (q (w 0x140a536c88f14d9 0x1341d44b45842e 0x26c600f89b0968f 0x2afc5a4c1cb13cd) (w 0xa42618a4c9697 0x8845598984969b 0xc6c1a64b4f8a5e 0x2d4e5598b5185be))))) (q (q (q (q (w 0x2d562fc83e50c89 0x28c25abc04f1461 0xd32518c23b064e 0xb7c5594b5985be) (w 0x70c5594b5b85ca 0x14bc27e88331462 0xf7455f8333104a 0xa5c1604b5d8276)) (q (w 0x2d7e5ad8ab3069a 0x85c44689e31081 0x9040e68847047e 0xb9416f8984908f) (w 0x2d8e2038a6696c3 0x1f5c145800503ad 0x1a45ae8ad696cb 0x4ec4128b5b108e))) (q (q (w 0x25c2974ad7957e 0x84c10b808b06a2 0x2d9e0e6823b064e 0x211c3318ad70cd6) (w 0x4ec412833316b6 0xf442674ad7957e 0x85c29784b116d3 0x2b4c5b5c1cd0476)) (q (w 0x2d6c423866515ae 0x2afc09d88250666 0x112c20c8a5e95af 0x14c451883d110e6) (w 0x2145b5884115b6 0x2db61c1844895b7 0x4ec4128ad316b5 0x2b5c56d8b67157e)))) (q (q (q (w 0x20945ad884705ca 0x14b2423cabf0276 0x8ec10b889b9136 0x165442381cb15af) (w 0xb1c33980d10b32 0x4ec412833316b6 0xaec56b4847957e 0x16541638b5b108e)) (q (w 0x4ec55f80d10b32 0x211e1998673104a 0x88410987e914c5 0x7340e188408fd3) (w 0x2b6e00f82c295af 0x211c579c32715e5 0x2aca5b3cabf104a 0x1fa45b381c31066))) (q (q (w 0x4ec55f8847069a 0x19a2419c8250666 0xba41a9815d0952 0x16545ae813b1066) (w 0x2afc06883330b3e 0x20ce0e68af48b3f 0x16c2423ca8d0709 0xa9458b4b5d809e)) (q (w 0x209457988330386 0xccc09d82e913c6 0xb0a58bcabf0b3e 0xf8c4b54b679066) (w 0x2dbe1ce8a8292d7 0x275c2744b7187ae 0x2dd62588b73898e 0x167c1618b7785ca)))))) (q (q (q (q (q (w 0x2de655f813b162e 0x7c5328b77057d 0x2afc120832716f2 0x2dde09d8b170b3e) (w 0x19bc33987c30cd5 0x34419985990b2a 0x2bcc1638b170b3e 0xda23e1cabf16ee)) (q (w 0x16544ef43698b32 0x2c641a649df8b32 0xa5c5834af3966a 0x277c0e182c1069a) (w 0x2c5c33984d301a2 0x19bc3e181cd0cd6 0x2afc09d83330b3e 0x34415d8af281a3))) (q (q (w 0xccc55f87c30386 0x1f5a068c8250276 0x135c2ba459f83c2 0x4ec13285fa8f87) (w 0x2094068833307de 0x18341f3870a93bf 0x2c1e2058a8295e7 0x2c5e04380850b9d)) (q (w 0x277e19989df0cd1 0xb0258cc287057d 0x19ca5bbc5750536 0xd3a5bcc4d31402) (w 0x12c42634b7b820e 0x20945bfc1cd16fb 0x2de43354b81957e 0x97c12c8ab51702)))) (q (q (q (w 0xccc55f80d1104a 0x165429084d10276 0x3444ef82450b3a 0x2dd60e68b7493bf) (w 0x2c5bcc00d14d5 0x2aae12c825f1556 0x1c005800d0bd9 0x2b3656684ce9703)) (q (w 0x20944ef888b0275 0x22a068c33301a2 0xdbc0a8413b87a2 0x222e20e84448667) (w 0x19724efc3a109e1 0x70c55e4b8381a2 0xd1418c831d057e 0x28c444d4b8581a2))) (q (q (w 0x202c37382c70576 0x16642ca8b8513c6 0x1b6422980b504ce 0x344075862301ea) (w 0x7341b486de9137 0x25c1fd82410dae 0xc6c5a7436981a2 0x89c0e182bb1016)) (q (w 0xda42978a3104ce 0x1b74229889b031e 0x3d431186d904ce 0x2afc06880eb01a6) (w 0x2d6c17487e886d3 0x99c1a983511576 0x226e193867a8fd3 0x99c57780d10576))))) (q (q (q (q (w 0x1fa41b48b351577 0xe6401b4b4f9706 0x2e1e22f8964970b 0xc9c0e1831b1579) (w 0x99c57780d10cf6 0x1fa41b48abb1016 0xda655f8b4f1706 0x19a55dc3fb031d)) (q (w 0x20c0504067877e 0xda41338b5e95df 0x2d3e59a8abf0386 0x2d3c5ad82e915a5) (w 0x2d3e55f8267039a 0x2d6c5b5821714c5 0x90411d82c304ce 0x2d3c1614a6384ce))) (q (q (w 0x2d2a5afc369157e 0x14bc04b808b000a 0x298c5af8b5b042e 0x2afc1b48b830fd2) (w 0x2d3c19382410476 0x2afc5a7894b04ce 0x224a1b4c82506d2 0x3cc16047e984e6)) (q (w 0x252e27e852e9127 0x682531c02701f5 0x2d2e003800b001a 0x66a5a7c1cd16e5) (w 0x2dae0058b5f801a 0x2e2630a83e70e29 0x17325c5c4ad0a79 0x97c1a645bf8b7e)))) (q (q (q (w 0xe4450d45cd85f2 0x35c2db4a1b89ca 0x2e3622a84a481af 0x13ba5c7c43d01f5) (w 0x10842bb44ef895a 0x2ae43334b918a86 0x2b6e0108ada9573 0xe461c8838f0af5)) (q (w 0x186a5c9c1cb0485 0x7b45b94b9581e6 0x2e6607a82c0972f 0xb0a5cdc1cd057d) (w 0x25c0454b9d81ee 0x2e7e06886228117 0x1c005800d0c39 0x2c00385f09743))) (q (q (w 0x1c0ce4ba3801a 0x1c3414ba5801a 0xc2a341c00d0016 0x157445b4ba781a2) (w 0x14942ba48b7895a 0x7f443a86789753 0x1a2419787d7025e 0x2abc2eb85e50be2)) (q (w 0x1b5a197c1a90cea 0x1a430183d700e2 0x19d6115822f03fa 0x34433a4875866a) (w 0xd7233ac8750d76 0x102c20483a107da 0x11dc23c84a3097e 0x4bc2aa84ad037a))))))) (q (q (q (q (q (q (w 0x1b3c36386010d92 0x1eac362863f0d76 0xa0c097830c837b 0x1c043a4873f03f2) (w 0x6e40da86df0c9a 0x19d40de83350376 0x1cac45b86c2836b 0x1c420dac1b50e62)) (q (w 0x8bc034807107ae 0x1b8436580d10376 0x6d60da86110e8a 0x6e628a85110e89) (w 0x208c14841b5836a 0xaa408980cc837b 0xcbc14680070227 0xa3c0da41d583aa))) (q (q (w 0x5740ea80a9001a 0x6d63d581bd089a 0x140068a171631 0xb0c077818e83ab) (w 0xd76095864883f3 0x25621f6c157161e 0x1b5c36c8555095a 0xfb437086e50dbe)) (q (w 0x228c1b4858b152e 0x9b413b892703f2 0xcba0fcc7ab02ba 0x75420981f9142e) (w 0x134423e8245036a 0xdbc45284d70a52 0x15d427083650756 0x24b413b826d1722)))) (q (q (q (w 0x163c2bb87ab037a 0x6d6405834d069e 0x29fc0eac10b031d 0x7e4146811283f3) (w 0x6d400180090016 0x15dc27084d706de 0xd3c2c78b910aea 0x24b41a6827704da)) (q (w 0x34459f41139016 0xd345d48112836b 0x7e62568a5a8227 0x2792197c2bf1581) (w 0x2a442ea447789ae 0xaac2ac828308ee 0x9b40cd8b4b065e 0x1c5548ba30cf6))) (q (q (w 0x1514466800d0016 0x24b440581130a7e 0x2182089c34d04da 0x2612197c28301a2) (w 0xc3c5d1832f13e2 0x66c554819d157a 0xc7c006800b000e 0x91a197c1130636)) (q (w 0x1c0cd832f057e 0xc7c00588cd001a 0x20da197c1130636 0x147436f44a380da) (w 0x15d42c688d28ceb 0x44e197811309c6 0xcbe0fe851109e1 0x163638583a10e51))))) (q (q (q (q (w 0x195a1aec13706b9 0x296c4c8467b8742 0x17542568abd1566 0x2e8c27a852509ae) (w 0x2c00680070bae 0x44c17982f909fa 0x261432c823a8d8f 0x2c003819d0336)) (q (w 0xbe417984fd001a 0x2af232cc6c70226 0x89c4f285d503f2 0x2e8c2eb86c70cb2) (w 0x2d2c005800d000e 0xba417984f509fa 0x21f232cc11305f2 0x6ee19a855d0376))) (q (q (w 0xb1c2ea8aa9157a 0xbcc17c82e9048e 0xbe417980070226 0xbcc17c800b0226) (w 0xbe4179800d0226 0xba411384770226 0x44c17982f91696 0x26141338ab2866b)) (q (w 0x44c17c82f3066a 0x90404b818e866b 0x1b1e00281d91622 0x1c060d381d9064d) (w 0x1c04492869d0e3d 0x1934246812f0836 0x1d24588872b08fa 0x208e0688b028d3b)))) (q (q (q (w 0x21d60d981f70475 0x34415980d90cc9 0x228e0688b030506 0x1b0c31f8b090d81) (w 0x18a2451c7ab1146 0x228c31586191612 0x1e9433848a38f56 0x18d4392850d0b42)) (q (w 0x228c3a786530e62 0xd9420d89251092 0x34434e87011622 0xedc23e89cd0f56) (w 0x114c54e469d8a5e 0x22c449248a381ba 0x22c40ec889a9163 0x1aec36d88a30db2))) (q (q (w 0x1a7437286dd0c46 0x6f41db83510d8e 0x15b426b85710b1e 0xb1c29689cd0a5e) (w 0x44c17c82fb05d2 0xcd418f826d0f56 0x1564442469d8cb2 0x1b1e39286290d82)) (q (w 0x1d2244dc56d0a59 0x36431448b18aba 0x1e942d048b781ce 0x1cc431a87251092) (w 0x249e3d587490ca6 0x156441188a30db9 0x1b640dd871e9047 0x18bc0dd86229147)))))) (q (q (q (q (q (w 0x1b6c0dd872a925b 0x208e451892d1046 0x1b2436088270d7d 0x208e41186cb0d86) (w 0x1d2428a89270ce1 0x123420d892f1046 0xf74401818b07f6 0x1564159448d876e)) (q (w 0x12340c748238506 0xd4426b85711622 0x160429689cd0a5e 0x44c17d82e9058e) (w 0x196419a831f04da 0x226c2c7448d8d3a 0xcd4136831f091a 0x232a19ac1130cb2))) (q (q (w 0x1a342f6848d8b4a 0x1eac28880d10bae 0x2af4005800d000e 0x9b415089851746) (w 0x234c296858f04ce 0x16942d045ed866a 0x1b440dd874a8cb3 0x2e0416f89e50d3b)) (q (w 0xb1c25887570dce 0x226e2d28906904f 0x228e3d586dd0c46 0x1cd43b688350949) (w 0x226c31a48358f56 0x18c2483c7ab0e76 0x241c0fc87371136 0x20d63d588a3106a)))) (q (q (q (w 0x2aa4451c1f90ba9 0x340038ba3157a 0x279441a82f10016 0x1eac0de88270962) (w 0x1c44d868c906b 0xb7c5d0800b001a 0x6f4413883505ce 0x120c34448358f56)) (q (w 0x1c44dc5e50d1a 0x1932483c00b001a 0x120c329864f03f2 0x7e4395492795be) (w 0x24b639687310db6 0x1cdc39d81f90e69 0x24b456f8927125f 0x12c448382df13ca))) (q (q (w 0x1a32493c7ab037a 0x24b6005800d000e 0x192c0b9862d05e2 0x5ec00749598c1a) (w 0x2c00680070bca 0x5ec0bb85f6930b 0x19340fc86409323 0x27944c886530c9e)) (q (w 0x25644c282f105be 0x6f42588927106a 0xfc03249598f56 0x228a032c153029a) (w 0x2af4554819b098e 0x2c00680071746 0x6f44ac8065053e 0xd2413b82670f56))))) (q (q (q (q (w 0x228e27a84b103d2 0x2e84346845d0bdd 0x1eac005800d000e 0x24be49786dc92b3) (w 0x18c431181f90c69 0x17bc3b6845d130b 0x256416f89e5125e 0x20d441389270312)) (q (w 0x1eac0de815d0962 0x1b9c0dd86d0906b 0x1db44c2845d0eae 0x1d5c34e86e6924f) (w 0x131c49789270bde 0x20d417b82e503c6 0x57416384b1037a 0x156443e469d8f56))) (q (q (w 0x1b9c368883581a2 0x34443e49278eae 0xb1c2f7892690fb 0x21f2497c7ab02ba) (w 0x18d431089598a9a 0x24bc493845d0c46 0x1b12493c1b3058e 0x1b7439d873d12b2)) (q (w 0x2acc0d982f1124e 0x1a745ad8acf1462 0x18e234ec4f5058e 0x1902493c12f026e) (w 0x36c360492f825a 0x1a7245bc8b70c42 0x228c298835107ba 0xcd42f684fd09f6)))) (q (q (q (w 0x1a762c3852c8bdb 0x5ac30648a38686 0x344116495982ce 0x2646005800e930b) (w 0x1694250c7ab0941 0x24b41ee847d08ba 0xb9c16f8ba11702 0x14b413688d3066a)) (q (w 0x228c2f685850a56 0x3400385d493e3 0x19644134a918016 0x1eac0de88030372) (w 0x1e4439a46598f52 0x200c36286dd0e6e 0x196435687918372 0x99c13689f113ca))) (q (q (w 0x1614469852d048a 0x12c419a88a30bda 0x17b434e834c8bdb 0x196646781bc8bdb) (w 0x19b2401c00d1551 0x209e0fe861100da 0x19a4451c06d1309 0x183442b86ad03fa)) (q (w 0x9dc12286dd0e6e 0x1232467c5ed04ce 0x1cc4399848d8a22 0x1682469c7ab0e5a) (w 0x27c61b489858f56 0x2aa609b806d1615 0x27c428886110cda 0xda43d582770a9a)))))))) (q (q (q (q (q (q (q (w 0x7f445149f18b4a 0x18543388aaf8a22 0x2abc3394ac18e9e 0x2b044f887510c2e) (w 0x1b9a4f8c277048a 0x27c437086e5091a 0x1eac0de836911a6 0xcd42f68267119e)) (q (w 0x233e1fd8530891b 0xad2469c49f079d 0x34418449f181ce 0xb3c0b4833c8613) (w 0x176e26f85da9583 0x1ce2581c545102d 0x1c2a584c7370a0a 0x1e441b4b0b80f2))) (q (q (w 0x102c29d4b5b8a2e 0x2e461968b828a77 0x1c925d4c37306c9 0xc225d5c5590abe) (w 0x14443884bad8256 0x9941a84baf8a2e 0x2ece13583509763 0x2ed606888b702a9)) (q (w 0x1c845dbc5050e45 0x191a5ddc4fd1773 0x2d062d6814f1682 0x2c3a4adc5ad12b5) (w 0x1b43324bbd80d2 0x2f0607782c2977f 0x2e5e3e581cd172d 0x8ac11680150381)))) (q (q (q (w 0x131c43f8b728383 0x16cc2e181c090ff 0x170e16387948383 0x1c6242cc08110b1) (w 0x21411f4bc3826e 0x27960f089e4978b 0x16ba5e3c08710d1 0x1e4c2974bc98266)) (q (w 0x2a8e0e28aa29797 0x1a1a5e6c0d10679 0x16825e7c26304ba 0x23dc38c4bd181a2) (w 0x5c438d48f781a2 0x23de47b866497a7 0x55c1858069114d 0xbdc343430b81a2))) (q (q (w 0x28fc1a88353063a 0xb1c36348a78312 0x1c94141834d114e 0x1a1a363c6d90d82) (w 0x229c51f825f04b2 0x5ac3238629114f 0x28fc3234bd582ca 0x1a1c0b381610c52)) (q (w 0x97c13282590c12 0x2f6607185ae97af 0x1c62157c2af0679 0x125446d4bdb907e) (w 0x2f6e45b8bda91b7 0x28c428681c50e3d 0x34444c4bdd8e42 0x30407e48998b5a))))) (q (q (q (q (w 0x1c6c2d6833e97bf 0x845264be181a2 0x1c7c2868720949b 0xcc0524be3838a) (w 0x2f9e2d5834097cb 0x2f861228be10dd5 0x131c40885050e41 0x12ac0d984bd0e3e)) (q (w 0xc3401d8156897b 0x37c07181990266 0x1c842928bb68333 0xada5dbc58f0aea) (w 0x34429c84bd0332 0x14fc39282831756 0xb1c3f882cd176e 0x91436080d10682))) (q (q (w 0x1eac1888313061e 0x291c375871b0b5a 0x1bac3608bab0e36 0x16b438d41998cca) (w 0x6660cc8be0897b 0x1c7a185cbc30615 0x15fc3908aff0a1a 0xc2e18586d88a73)) (q (w 0x1a1c16380c50551 0x28c40d98be310fa 0x21f636c858f1776 0x1c7c26c83f70a61) (w 0x143c28683650e0e 0x13ec34387210a92 0x2ede5dd8bb917ba 0x14b439387f103fd)))) (q (q (q (w 0x1c8428287230a72 0x1c9443e853f176e 0xc3c2c986c11756 0xa0c47b41ff8616) (w 0xc2e36c86c10e4a 0x2eac37584bd17a1 0x6640ff86d90d82 0x66633286d90f56)) (q (w 0x1c7c57f857f0f85 0x1c84282850d0e46 0x12f627e868683ff 0x66432383151671) (w 0xa0c33286eb01a2 0x66636c86c10e4a 0x5442c78187068d 0x2bc0d7829b029a))) (q (q (w 0xa3414480090172 0xc2c18783150c8e 0x66637586d90332 0x1b0436c82830e49) (w 0x1c945d588888513 0x66431488b7059e 0x1bac36086d901a2 0xec18641998cca)) (q (w 0x55c06f80e30b5e 0x38e09b80d102aa 0x1c7437e82cd0b66 0xa3637586c10d0a) (w 0x1c8c0c383ff17c9 0x16cc12982550c12 0x1bf40ab80e300d2 0x4dc06886850e3a)))))) (q (q (q (q (q (w 0x16b41468341048a 0x191c1b787190e36 0x23dc18983150622 0x199437586c101a2) (w 0xa240cc8bdb0fbe 0x19945e986650db2 0x34443640e38dd6 0x956068885c8333)) (q (w 0x1c8c45384551181 0x2f5c132860904ce 0x1c62146c71b0f56 0x1eac39385a30d72) (w 0x191c391871b07de 0x9943048bd7051a 0xa36071866504ce 0x1b644538bc31769))) (q (q (w 0x38c38d8bd50f56 0xd341788bb48617 0x2f7448e43478636 0x1c8c36c848317a2) (w 0x2f4439087190a0a 0x16943d3831f0d0e 0x191c09583470e4e 0x1eac38d8bd50616)) (q (w 0x14e636c80e3051a 0x163a25ecacf0979 0x17b427e84d10aca 0x1a1c5e885050e46) (w 0xd341638721159e 0x191c09583470a72 0x38c36c8bd50616 0x16943d5828d0f4e)))) (q (q (q (w 0xc2e33287270e36 0x16943d5847d1719 0x24721a3c7270e36 0x1c8a2b2c47d09fa) (w 0x1a1c30485650d42 0xd1c17882f7031a 0x2f5429c8351069a 0xc2c23e828d01c6)) (q (w 0x1c9c38d85a50f56 0x230438d428d8cca 0x5742bb844d0f56 0xc6c2a282f3069e) (w 0x99412c86090d0e 0xc2e19a872304be 0x1eac06881ff0b41 0x1c6c19a87230b52))) (q (q (w 0xc6c18f868705f2 0xc2c36c80e3051a 0x1b045d580e3051a 0x4ac363864683ff) (w 0x7fc1a682fb176a 0x1b64185866517aa 0x38c146871b0f56 0x7fe18f868681c7)) (q (w 0xcba146c4ab14b5 0xef41b2430b8742 0xc1a197c52f109e 0x233a183c28301a2) (w 0x4c45e4434784ee 0x37e06f8bd8877b 0x2cf2255c2f3069d 0x5c4332453981a2))))) (q (q (q (q (w 0x17b62a188728acb 0x19920ffc31b03fd 0x10841974685916e 0xc340fe8720865f) (w 0x1aa43328bc301a2 0x38e07186d90512 0x274a144c30f04a9 0xbb434346a18b5a)) (q (w 0x13fc4f546b985c6 0x23fa360c52f0a62 0x1bf636086c787fa 0x20fa38ec5ad0fa9) (w 0xc9c57847a781a6 0x1f7e0e68a69057e 0x9023f8c0d11351 0x13f412e852f07a2))) (q (q (w 0xb8422a856890bb 0x133c268885d0d0e 0x1c1c38f81cd0f96 0x12c4567850f0a1a) (w 0x1c6c2d682c70e42 0x21762cb872701c6 0x21f62d687d50db1 0x14a41be869114c9)) (q (w 0x12c44eb87cb099e 0x73453487df057e 0x143c28687070e3e 0xdf6071885d0e42) (w 0x21763d58a450e35 0x1b6406888cb0e49 0x1c9c38d85ad0f56 0x153442e437d86fa)))) (q (q (q (w 0x248242ec0d10e4a 0xdf43914889864e 0x21ec323437d8dd6 0x14b44e6856d1622) (w 0xb8c35c8bcf097a 0x16b436c80d1058e 0x21242d044bd81c6 0x2f3c50088110a1a)) (q (w 0x38c39185ad01a2 0x2f42408c6d90e42 0x1c7c28688a79092 0x1b6439088110fbe) (w 0x1c8c25e80e30b5a 0x1bac38d87ab06fa 0x16b40cc86d886fb 0x12f62a687248333))) (q (q (w 0x2dd23e9c0eb0fa5 0x10ca408c0e3159e 0x141436c85ad01a2 0x1bac39088110867) (w 0xdf428c871b0f56 0x1eac21948118d52 0x12c45cb44338e36 0x10cc07185190fbe)) (q (w 0xdf437588110e42 0x26a439244338d52 0x23de068871f1023 0x1c8428286d90b5a) (w 0x18241f7895a91ff 0x15b4566858f0106 0x84c25887cb13d2 0x664120823b1462))))))) (q (q (q (q (q (q (w 0xb1c35c88ff039a 0xe542bb419981c6 0x1ae6500854509ca 0x1b643d580d11021) (w 0x2d02408c71f0a0a 0x104348809b0ec6 0x299404188210096 0x9c1c0827f0aee)) (q (w 0x133c0d78545052e 0x12c43eb894113ae 0x29a43ef82bf048a 0x1c840cc8811039a) (w 0x1aa41be85190866 0x1eac07186d901a2 0x666375871b0b5a 0x13e21bec1f1127d))) (q (q (w 0x217439343818bd6 0xa32219c6d90a22 0x72429684c709ea 0xffc298428d89b6) (w 0x10cc39045eb89b2 0x229a219c1990dd6 0x16b438f86d90a2a 0x13f414686868d53)) (q (w 0x1b643ea824515fe 0x1c8407184d71402 0x250c2f68b10851b 0x1a1c27e89631396) (w 0x191c2588941098a 0x135c500828d062a 0x16b43d586d90d52 0x21f2146c0e30e36)))) (q (q (q (w 0x93444c46a9849a 0x142c47b48118db2 0x93438e485d8e46 0x1a41eb87068e3b) (w 0x16f447a83b90766 0xdbc2c784f50a06 0x28042a284d109ba 0x191c25889410d0e)) (q (w 0x1c840fe86a9062a 0xa34391881110ba 0x1eac38d85ad01c6 0x289426346a98db2) (w 0x93428586d901a2 0x1f5a408c28d0e46 0x1374588856d144a 0x142c07180d11022))) (q (q (w 0x6bc1468723049a 0x6cc28f48118db2 0x12c440884f50456 0x1aa438e83150c8e) (w 0x93439081fd10ba 0x10cc14687230a16 0x1eac36c80d10332 0x666375871b0b5a)) (q (w 0xbbc26e846b0af5 0x1c6c2b28198851b 0x3443c041998dd6 0xa5c14e82be8867) (w 0x159603c8b0e8a3f 0x27a354c1c30fad 0x16c0a9471d821e 0x1a1c0ff8bb29023))))) (q (q (q (q (w 0x38c0cc82df05ca 0xd4c13881fe90bb 0x21760cc885d069e 0x1e863d088430e89) (w 0x21f63a7850f0e29 0x22662a885570ead 0x2bb2453c511134d 0x94c1a04087810e)) (q (w 0x1294218815484a7 0xc5e2df831691ef 0x5422dfc085111d 0x157c491488f8082) (w 0x88410c8afe91ff 0x2486282872e923b 0x248e28785050e25 0x24fe36484d70d99))) (q (q (w 0x184a4adc3990069 0x274e56a860707c6 0x14c24f5c3e50e11 0x29161fd84e304ea) (w 0x1afc52dca9b0d99 0x21bc35a862095ab 0x21bc44f86248d6b 0x22dc06e861a90df)) (q (w 0x143c318489f885a 0x2bc626b857a95db 0x90259cc0fb0585 0x2e9259ec2610386) (w 0xbd42bb4b418016 0x17f435e4b758a8a 0x24064808638971b 0x16825cbc5fd0d89)))) (q (q (q (w 0x9d44664ba58372 0x120c4d24bb584de 0xd9c24b49a58c9e 0x23de47b85a0976f) (w 0x1c4a5dcc9d30951 0x18025ddc5170a16 0xe9a5e1c61705a2 0x66c15f43a7809e)) (q (w 0x2f3e003800b1793 0x2f4e37480710c09 0x234a5eac33d1589 0x2f5e03c88d38742) (w 0x179a5ecc24d1549 0x12142ec45af8b5e 0x29543994485890e 0x1baa243c0790caa))) (q (q (w 0x55a2f3c71b0b5a 0x2f7603c8bdb8256 0x19c25f0cb0f0e61 0x155c3294be3934e) (w 0x2fa64fb8b7497cb 0x1ca25f5c1c90fad 0x1b743858bed8aca 0x2a9458786ec97df)) (q (w 0x1c6407386c297e3 0x194c09688f697e7 0x74401548f78e62 0xae01680ef0102) (w 0x2725fac05b029d 0x11444d24bf78062 0x4824d2c7510e5a 0x344c84bf981fa)))))) (q (q (q (q (q (w 0x1409e4991800e 0x4dc35d4bfb8006 0x2ffe00f80fc97fb 0x15da600c05d0295) (w 0xc945fa4c038a86 0xf045258b0097eb 0x301e1258aae980b 0x2f225e7c8cd179d)) (q (w 0x21c43a8419f833e 0xab61568b5a90e3 0x3a25e4c54d0e29 0xa3c0d140e98b76) (w 0x16ee602814e8347 0x1c9a602c9830e79 0x1c5a25ec899097a 0x1792604c6bf05a2))) (q (q (w 0x17960058007001a 0x302e19283231579 0x212438f85570e91 0x2f965f286469093) (w 0x3036339854f0cd5 0x2c003800d0bc5 0x289651282c2981f 0x102c14185571715)) (q (w 0x30460b289029717 0x253a609c1650c85 0x120c321494f83fa 0x8461088b40982b) (w 0x2c00685590bad 0x196a60bc247000e 0x306e3388c198ab2 0x30762ac85550d91)))) (q (q (q (w 0x22c660e88b10d9d 0x1d4260fc1650c81 0xfb2610c74d066a 0x199c324807902ca) (w 0x1b0a611c6db0e12 0x17e2612c7330aa6 0x2e02613c16502de 0xd42614c31f0636)) (q (w 0x29546114c2b831a 0x1b8c0fe874c9847 0x2f3e0068bce985b 0x9f2617c4bd0b41) (w 0x278213ec1ad035e 0x29642fd49e1831a 0x2a043714a59984e 0x30c62aa87449503))) (q (q (w 0x1b6a619c245167d 0x5944744c3594aa 0x30d661a8640986f 0x308e1f68c230c81) (w 0x14ba61cc1610c95 0x120c31c4c3b87e6 0x19a261fc667187b 0x9b41a64c418bfa)) (q (w 0x5c40b586249887 0x5c40c1861a988b 0x188c2b2861a988f 0x1852624c6270c56) (w 0x114c2ab87530f2e 0x2ac60068ab09897 0x31360b581650c31 0x313430d81770c71))))) (q (q (q (q (w 0xd3413b818e989f 0x2f743114c51869e 0x1c8a5eec6190c4e 0x1c5a383c70713b2) (w 0x308a4ecc62708ba 0x4dc3734c238662 0x11743734c538e66 0x2764624856518ab)) (q (w 0x2c3c3694c4995b2 0xb8c49b4c578dda 0x2e840bb85e498b3 0x315662a862282ef) (w 0x316e1358277181d 0x2baa62ec2230141 0x186a62fc2710316 0x17da0c0c16f0302))) (q (q (w 0x31860c085fb02d6 0x1f5a631c2e50fb1 0x109c0674c658a3e 0xd2a067c149029e) (w 0x200a213c18b04d6 0x1b424e4c678632 0x31ae19885a098d3 0x31b636b883f0e11)) (q (w 0x2702637c18b1385 0x23e45f289c18642 0xba408987311896 0x155c06d842d02d6) (w 0x312e2168331097a 0xcc4636ca9918d9 0x31ce41f86e098e3 0x5ac2d085110e5a)))) (q (q (q (w 0x312e1988c4b01b6 0xb0c225802914cd 0x15d423184e498eb 0x54263bc2e912ca) (w 0x31e618e834d0436 0x9ac050821f0699 0x31e663c818e843f 0x31b2213c31d084d)) (q (w 0x31b60b5833101a6 0xd9422484c30f75 0x1eee4df826d08de 0x25cc3f383b30a5d) (w 0x31ee1fd8277137f 0x290263ec9350891 0xe5c2244c7f8316 0x180a640c03703de))) (q (q (w 0x554036860b026e 0x153c3a44c8382b2 0xc744e84c858a9a 0x1c842888c2e93a3) (w 0x321e2aa8756985f 0x1852644c54d0c2d 0x21ca645c71507ca 0xde447884490832)) (q (w 0x100410f48ef91de 0x1f042378363119a 0x234225844511aa 0xb041458009017a) (w 0x87e1bc8c7c811b 0xde449a83750f09 0x1d5c4d4874a8f0b 0x279c0e887fa8f83)))))))))) (q (q (q (q (w 0x279c0148a7e91e3 0x6b45f549358efe 0x29fc3bf844497d7 0x3214643874a94ff) (w 0x2faa643c5a118fb 0x79c3eb4c8d85ca 0x2f265e48716991f 0x1c52648c5550e8d)) (q (w 0x2542649c70f0aaa 0x130c4dd4951844e 0x258420e89ba992b 0xde42244c9786f2) (w 0x326e618874e9933 0x185a621c31f1885 0x270464148a39146 0x2d7a64ec33118a2))) (q (q (w 0x2f3a5afc00b000e 0x32346218c9d0636 0x327e09b896c993b 0x328619a86e70e66) (w 0x2f243a78bd70e61 0x2ebc2d08baf0a9a 0x328c53c8c2e9947 0xaec26783671942)) (q (w 0xcd419880d3193a 0xdbc2c74c9d8962 0xa6c62885251943 0xb04466831b16b2) (w 0x314624684d91886 0x2e0427e826d1795 0x10643dd4bcb866a 0x133c224844b1006)))) (q (q (q (w 0x16841b384bd0a9a 0x1eee2588baf1946 0x23be53c8c7b11dd 0xb7c5e587bb185e) (w 0x89c6468c9d18a2 0x1eee25883350662 0x1eec5e5cc7d1749 0x5ac62583350662)) (q (w 0xd9c5eb47bb81fe 0x1e9c477844913b2 0x1154226822715b2 0x12c419a87510a22) (w 0x14441988c55190e 0x1eec22e83350ea2 0x1c1a3ddc16b01fe 0x121c38b4bd782d6))) (q (w 0x112c1c4846e890f 0xba46244c51888a 0x2abc4e086089893 0x278c47c82450c8e) (w 0x1b6439081ff0e32 0x3ff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,6612337908430164117279736798462024),(21,8523328107792261324935),(23,65289410570967669760229511),(43,58337054090517623562469515),(50,544755279439118145865691332752),(51,1067447680156934282),(67,1040445325188653191),(68,7674777888649368436870),(69,7711666852854114631814),(70,1520415185501382459960088956265159341286800798927132172422),(97,73751411801025943633633427),(103,465519862336850895076083253388),(104,516155),(107,1012654900665982928595003260938),(111,117570471175457090184601610),(113,14362787926),(116,118477903405421912725274630),(131,869298643206905886),(137,136905372475576),(156,1278107),(157,7711635318310874202246),(187,54408008319310178454085665),(192,83569393541137),(204,14362869846),(205,91819019944070),(206,94018043199622),(207,828762946549137542),(208,124804368777350),(209,122108185952827929656680482),(210,92918531571846),(211,95117554827398),(212,99515601338502),(216,106994141388998277467815978),(218,481917598943272974),(220,15435948079),(221,4243215040154167599151),(222,11677712430),(223,10847144907794660253702),(224,1226679837741495606097674426274549346397913122),(233,8523413684433464967302),(234,977369640295653520),(235,1035923583082487942),(236,1035927981128999046),(237,1035927981531652230),(247,109413823348873),(252,4243237584543737667631),(255,22747005673426982660185470124189767895982404788246),(257,2150183021712667094620374800023562),(259,11678351531),(260,11544125578),(263,901254202581471685000854847531),(264,98967926169768),(271,74962256293718162583183510),(291,819754099772031030),(292,131953610055734),(296,123616834470152191827386402),(297,38688024583651681806581777),(298,517946946456313882),(318,1080963428250927248),(324,851243555451494426),(325,12081062034),(326,1121523314298642585),(328,95663820357678),(337,7933036814229268979851),(342,35968457975834282608156703),(343,316948617998546871340302073879),(387,517946946456313898),(388,32989308665882),(389,3984978655114472939567),(395,247606446115881701997610811420),(403,96768768655499),(407,1085489020795486384),(408,516143),(409,7379544392535765057676),(410,16712081601),(419,1085495067438227601),(429,508960090381475872),(430,85765866643483),(436,16174817343),(438,1040449725315334286),(439,14832697501),(441,1121523315976560841),(442,127008090284233),(445,968391031765778567),(446,1040455771153162409),(448,277331515718200797126260490274),(456,136903225057464),(461,65289669010057027776749704),(463,4058770143805031686186),(465,262466865186225991416331452422),(467,130305953980587),(474,100067437764751),(478,117570471193471488694116358),(484,132507057684680),(502,47151575232112009846972430),(514,131955691233424),(531,869295894763380881),(537,4722897969754994884667),(539,896308694488260742),(545,7933045819780329840787),(551,130306356682952),(554,136353804386393),(569,1121523315305160857),(571,75264524642109965081100456),(578,123314123386407213708361757),(579,614080524921183386793142386719),(582,16175136961),(584,436896997308817433),(585,531486884946894910),(587,517963990832963654),(589,4243161012903637934105),(590,3210012709596625575950),(592,576514084792107088),(593,4058499894839288782865),(597,1121502422705283232),(599,136355079839911),(600,227),(601,128107534688406),(604,136905641001160),(606,16644751479),(614,1044962120431968425),(631,4243246592293017018410),(636,1639371844329504812),(654,4243215057748501389391),(655,103916131229862),(665,8892393620597372199057),(668,4722897966455855734831),(669,35667591841220652035432503),(672,436879402505281550),(690,3357663238224448061471),(709,136905372303390),(710,113256879095883),(717,119309226336310),(719,828762948831158441),(727,13466420430076284846086),(728,8486466158039661658246),(729,14315123789751604543522),(730,14942159955973048975366),(731,15089733908562725388294),(732,15089887040847405711394),(733,584374197137547170308611612812),(734,508942495175229454),(735,932341341543014539),(736,3187043),(737,833228057832972320),(738,8523265060698026549423),(739,14647165200672710262850),(741,4243174525351855054870),(742,1121502422705234089),(743,80273610948638),(744,14315123807345938333762),(745,14942313105852063088706),(746,1035908187906162790),(747,80273610948722),(748,15052993570294320398402),(749,1121523315305357481),(751,4722911478904609554494),(753,1080944184179867760),(754,810742502202245148),(755,117660630130774),(757,1085494517279621265),(758,1121531013564604623),(759,4464548966684519170080),(760,80273610948714),(761,15906513073),(762,544971292731129894),(766,391843406298734618),(767,9187582063123053093072),(782,684627416971264024),(783,58337349238422802915295372),(797,3579078213603831308302),(798,1121523863249158325),(811,414381198463688735),(812,1425454),(826,69517477788854081183932474),(828,819735405792378934),(829,3948017612972643278879),(831,864771402066083904),(833,927840490828922958),(834,963870386016665623),(835,963869287847886934),(836,80273610948698),(838,80273610948704),(840,64685206127272410331078795),(842,391845605254864921),(843,3579024168757156331537),(845,396364600662482975),(846,132506721951920),(848,3578961118364319547423),(850,14564319433),(852,828762948831142057),(853,116009685147786),(855,972895730904776839),(856,9187541526327286505660),(857,113261912383542),(858,1116992773347090489),(860,75264487744095128357609640),(864,9187564032779745624237),(867,132505379938449),(894,9187564032777598115985),(896,569507430690109531080629567622),(899,4868308205477617558042116084121632),(910,537328847096122237376208683148),(940,783705507583754289),(941,1080959577744744497),(942,1121515068766740661),(943,126457662546031),(944,531485236149411875),(945,14832836817),(946,113813011112078),(947,131956831797359),(948,33247747651866065744683025),(949,38688024583651682209234961),(950,1117019161626460249),(951,29319808824925078294028319),(952,932357836364718222),(953,52782665293851),(954,119311441690777),(955,105565331505215),(956,436897547735801887),(957,508963937799643153),(958,3468280637427441385486),(959,1035943925054292115),(960,4722897969754994884670),(961,4464621029226963206169),(962,9150666051479267893455),(963,972895730972352647),(964,119311240405195),(965,977397681265098894),(966,116562259992721),(967,7342335617775384059986),(968,1035927976296185903),(969,7711315536895518900256),(970,508942495779250208),(971,4169401061505165893649),(972,12886392895),(973,968386083359498375),(974,12214345791),(975,136354878636151),(976,16108011631),(977,3357586677029776121870),(978,4759669846413991452697),(979,680093575471693855),(980,136354878374007),(981,95),(982,33249407921889691860066318),(983,12886081569),(984,7637848342013284106256),(985,932354531118497878),(986,7342335626572550955106),(987,936862535705477259),(988,34156212980577554080808998),(989,4888538614648295779710397065715737),(990,109962371203209),(991,118211393167510),(992,74961886894907645609361470),(993,1121530463808970936),(994,8892366588004559020166),(995,28412044404924499361996814),(996,118211795427475),(997,1044962122311065775),(998,559606930624056423382736355374),(999,1121523864993988761),(1000,103914385440826),(1001,64684283546847403920375894),(1002,4722659249834732945440),(1003,101167352152230),(1004,1085473625417785504),(1005,12885958686),(1006,105563317870616),(1007,1040432681274704047),(1008,1121502422503882782),(1009,12885958714),(1010,12885958746),(1011,1040449725382910154),(1012,1085473625686335657),(1013,792729753295634571),(1014,869298093920985248),(1015,106114617548960),(1016,4722884457306845331515),(1017,1040432131183337622),(1018,1117010367546597430),(1019,1121530462063755417),(1020,1116998272918749241),(1021,824241204979908742),(1022,136347428249630),(1023,131955220668446),(1024,1121528813870252237),(1025,98967590600818),(1026,136352327721024),(1027,136351656632416),(1028,117660630048832),(1029,1085473625686343855),(1030,1040449725382910094),(1031,128101762514974),(1032,66497856833787026402869393),(1033,16644055070),(1034,16644055153),(1035,16644571265),(1036,136351656714294),(1037,1085473625686253728),(1038,132504104575136),(1039,16107036702),(1040,1040432130981970062),(1041,4243030392569445408790),(1042,1425471),(1043,648550785088839695),(1044,126457662529566),(1045,13825335326),(1046,1035913683047817277),(1047,85769557909565),(1048,12886327359),(1049,75264635363083714307678375),(1050,517946396499173414),(1051,4058499894839288782862),(1052,72846340956976084891861126),(1053,923333041904107668),(1054,972895731307430035),(1055,409860003831472150),(1056,9150670557827942449320),(1057,16107036775),(1058,16443138194),(1059,69521130766659259036942470),(1060,15436791927),(1061,126454307012635),(1062,16644964481),(1063,132505715417264),(1064,8855414550312466382990),(1065,16107552879),(1066,8892375600151817486536),(1067,11677851744),(1068,1040445877024596103),(1069,1116994424628682904),(1070,117658482778198),(1071,7084382987553988771984),(1072,3947882487940049682479),(1073,1116998267818156087),(1074,936862532081139847),(1075,36574359866791184122036249),(1076,96218408665226),(1077,571996609764109536384279568406),(1078,6530723898583773806624),(1079,1116998270905163831),(1080,136351119769643),(1081,132505379938511),(1082,96768767647783),(1083,38689795687281930933755921),(1084,96216797241383),(1085,38688024583653332080656413),(1086,13825359983),(1087,74962256293718159898493070),(1088,864757652734271518),(1089,136355885293748),(1090,4353683833214512390169),(1091,4464643520833666670617),(1092,96768768704678),(1093,1103500670391722134),(1094,103915594293390),(1095,66497856824778177679360139),(1096,950324400279535666),(1097,968375087236792473),(1098,4722897966456460001342),(1099,1085497268072218825),(1100,16643973207),(1101,702641815480746077),(1102,33249002093520070249930790),(1103,819738700904062999),(1104,1040449725315760270),(1105,5030394144708761592531950057635871),(1106,121510599155912),(1107,38689869460741929801596975),(1108,1085485721589465289),(1109,118761685573767),(1110,9150670557827942711496),(1111,968389382498336903),(1112,15436529783),(1113,806178422119546906),(1114,33248374904215516744073233),(1115,963870386016215063),(1116,9187577558973267247304),(1117,106115020226720),(1118,106115221528736),(1119,977398780709625990),(1120,4169401061505165950993),(1121,932353984919879819),(1122,136905573990569),(1123,3357699268669660700697),(1124,828762948898046099),(1125,4722911481653858385982),(1126,98968060395688),(1127,1085495067438088337),(1128,4353940568632795340862),(1129,33249408052505077646352398),(1130,109412682498185),(1131,1121528813870252208),(1132,3468253615829677195286),(1133,3579078210303484485654),(1134,869298094524833945),(1135,1085489020191482032),(1136,4058765635258407313450),(1137,8523206506205483950226),(1138,8892375597952793968813),(1139,2914864804417272758289),(1140,3468253615829677219862),(1141,9150670554527931408584),(1142,5756068777307792465944),(1143,596756922740532746385226055830),(1144,1040432129304051850),(1145,114363102093451),(1146,508966138500882511),(1147,212357466919065230799964955860465820631071),(1149,33249039131134402605752334),(1150,28412671625748202878320657),(1151,391843957598208031),(1152,386275981462358052600428101662),(1153,3357699264821437128733),(1154,1085494518957400233),(1155,810742502202245213),(1156,869295894494970001),(1157,8154037394664548139040),(1158,1080959576671436894),(1159,1035925232752582790),(1160,3578961118364319547417),(1161,968387729405624455),(1162,55616491349509745386070151),(1163,12215238719),(1164,7637780809464317075622),(1165,5276192177532912787478),(1166,1121528813870096557),(1167,9187577559523492823249),(1168,131948845293658),(1169,131955220668523),(1170,118761685926023),(1171,85768014356507),(1172,38689795484596856615723040),(1173,932356186828890247),(1174,98967590600800),(1175,702611573541429275),(1176,8486466158589753508040),(1177,8486331036855090659496),(1178,8486452642841458229398),(1179,136903694680245),(1180,9187577545775973195927),(1181,950360688727310483),(1182,1121523315976634537),(1183,9187527987483609186358),(1184,1121523315976364201),(1185,8560329705974331457736),(1186,1040455772629557383),(1187,1121530463808970968),(1188,936862535235461255),(1189,132505111232685),(1190,131957033476281),(1191,32342123261368361407602719),(1192,72544035255677286674317359),(1193,1080992019110232231),(1194,123615100291544634567647238),(1195,15503769766),(1196,79167052046361),(1197,1049431081818857606),(1198,1049444828667314345),(1199,1085495616254476457),(1200,1040450275608510671),(1201,1121528814205984976),(1202,1121530462130938039),(1203,4722897966455654572094),(1204,3579091739248066830368),(1205,4722875442959758254112),(1206,3578947591070816616470),(1207,436899747497394202),(1208,4243165518152532975645),(1209,1040449725382910156),(1210,114363102494918),(1211,1044962122311327951),(1212,136903627759817),(1213,869291496716894365),(1214,14564352151),(1215,819750800968704143),(1216,596758433233301061579059953696),(1217,4722911478904005312567),(1218,70376663924798),(1219,117269494144196338226946082),(1220,391843406298734606),(1221,8486479672687237652682),(1222,828762948696940713),(1223,1040449725516931207),(1224,810742502202146832),(1225,69521130771167260804972683),(1226,8486466158589753524424),(1227,4722884455657577889854),(1228,792729753094414482),(1229,118761685901513),(1230,4243246592293017018442),(1231,4381495706021261461097490666356870),(1232,3948026620171965292614),(1233,72542670448848202592682128),(1234,74959156776777039141855264),(1235,4722884457306241294398),(1236,4722884457306845331518),(1237,14564352146),(1238,869298094457725081),(1239,544757697290793403921059741836),(1240,118211594018951),(1241,1040450275608486035),(1242,1121526065158389941),(1243,436899197540114461),(1244,70427898814747242860322966),(1245,118761685942470),(1246,1085494518957547718),(1247,8892371093253386789040),(1248,106115221397649),(1249,1085473625686147217),(1250,932356186829086859),(1251,1121523315976626377),(1252,9187564043226314367183),(1253,132506990485703),(1254,132506990485680),(1255,972895730301067417),(1256,869298643206905995),(1257,1080977169931051089),(1258,70124486732194071539032209),(1259,127008761258150),(1260,9150512885652569923662),(1261,1040450275608019079),(1262,1121502422705299616),(1263,4058770143805837008938),(1264,1085473625417654417),(1265,1121502422705299632),(1266,70126220951324129169359015),(1267,100616455241874),(1268,127008760782983),(1269,927794855592730641),(1270,136903762043084),(1271,977334450822586399),(1272,35666521691354353029660703),(1273,1040450275608289415),(1274,8560329705974532849870),(1275,136903761952921),(1276,1121502421899804825),(1277,1121523865061171353),(1278,75264155639668449299849369),(1279,9187518998982964994201),(1280,136904768413877),(1281,7674638247921580048399),(1282,1121523865061089449),(1283,1121523315305275561),(1284,3579078222949680144413),(1285,792729752825897095),(1286,1121515068766748853),(1287,1121528264047395029),(1288,936862535503929483),(1289,932356186828841099),(1290,134704336044232),(1291,9187564044322335940742),(1292,1085497266528428177),(1293,8855486620551492485288),(1294,972895731106373779),(1295,9187564043225576104141),(1296,1085495067505270953),(1297,3357699267022003896351),(1298,455617248347785962607578832938),(1299,1085497268072095913),(1300,1040449725315375251),(1301,1085463728873414798),(1302,1085463729074946190),(1303,119311374639250),(1304,130303940485286),(1305,8486322025257252274310),(1306,1085463728604979342),(1307,1044962122311000233),(1308,932356736584630410),(1309,869291496448458905),(1310,869287647553724561),(1311,106115020071065),(1312,869289846577012881),(1313,869295895300276381),(1314,1121528812259319953),(1315,531485235679338527),(1316,932341891634348177),(1317,8117414157133615882380),(1318,1049465169229701263),(1319,1040428282691272873),(1320,132505111339181),(1321,869296444452053046),(1322,3357586662186302021646),(1323,136355885244596),(1324,85771571437601),(1325,72542264228618128427761696),(1326,968388282986668167),(1327,972895730300936330),(1328,4058765635257266298927),(1329,963879731866034322),(1330,98416425255046),(1331,8486470663288824971398),(1332,1040432681274695830),(1333,788210208669253766),(1334,576949579437753854169768378502),(1335,9187577559522083479729),(1336,684600475714592801),(1337,6442836011),(1338,65288783381671362860073107),(1339,7711671320714378879023),(1340,1040455773166624934),(1341,75264635363109004216041640),(1342,69823804979453883109982342),(1343,69521204589655556948672646),(1344,1080943079298834479),(1345,409875400350056474),(1346,972895729025728659),(1347,9150553447189965881490),(1348,1121528813870399654),(1349,14832722058),(1350,113812943519882),(1351,1035947225669755014),(1352,1035926881885814886),(1353,1121528814205788361),(1354,79170139185167),(1355,113259361722383),(1356,28412671625756449282711574),(1357,508960090113040416),(1358,517963990832963606),(1359,131951865233435),(1360,6715123808968777523254),(1361,1121523315976298665),(1362,927847080649941007),(1363,797233348962942992),(1364,240188780735711394146818449425),(1365,869293696008708238),(1366,7121253958802984001682),(1367,3947868970543292342289),(1368,98967590600794),(1369,810744701695393960),(1370,98967590600734),(1371,819754099772031039),(1372,4243188036700425404442),(1373,8892272009660383592600),(1374,98967590600762),(1375,1491007),(1376,38688024583653881769353241),(1377,824256600088977543),(1378,864790096045736000),(1379,12885426239),(1380,864749957629435968),(1381,34760676079558595959185450),(1382,8523413693231168536710),(1383,12416573609),(1384,121510397894802),(1385,1117025214175502509),(1386,72543150055144583219036192),(1387,74962293209700666021634215),(1388,1116976276981891161),(1389,101167351849095),(1390,8855364996965891448886),(1391,85768148836410),(1392,968374537145409671),(1393,75264155684704447117074579),(1394,7084360467906450227263),(1395,43525498907188155455356953),(1396,4464548965583329427481),(1397,1121502421899878560),(1398,83570333442072),(1399,62871780364736984255660168),(1400,1121528813870317752),(1401,927820695659610193),(1402,9187577558973266985127),(1403,4722875446807511826479),(1404,959381633421082768),(1405,70428415445186744212054163),(1406,65289410570967669760229521),(1407,1121528814205984944),(1408,13624369298),(1409,134703060787329),(1410,936862535503962257),(1411,517963990765748250),(1412,16107036768),(1413,927794302950825999),(1414,69521389052606440527167622),(1415,409860003831472142),(1416,1099008064873668765),(1417,1121502422369714342),(1418,1117024664621293736),(1419,932341339932188702),(1420,828762948898177171),(1421,106115221594272),(1422,106115154485408),(1423,1121523865061171383),(1424,3579091738697908314141),(1425,869295345208991904),(1426,869295345141883040),(1427,14161445043),(1428,16443400371),(1429,70428415436174596618125454),(1430,7896134288640320413774),(1431,1103483076057931942),(1432,83570534850647),(1433,106115221553325),(1434,106115221545133),(1435,4169432588351288246319),(1436,64684320575451787437424774),(1437,9003092092840800911532),(1438,824254950418817166),(1439,3947882487389555646478),(1440,98967590625448),(1441,481939042305957930),(1442,131957301805227),(1443,13691871387),(1444,824254949143756935),(1445,124806650757288),(1446,128106460790951),(1447,74962256293718160435437736),(1448,106115154485424),(1449,7121267467952464429224),(1450,7600761199081552486428),(1451,15906463915),(1452,869298094457921712),(1453,355810761995763743),(1454,69521130766643865874161798),(1455,98967590600871),(1456,7121276478999942758446),(1457,8486470661086043488339),(1458,69520023853918002529812648),(1459,75264635363083714307678358),(1460,8523413690482456576143),(1461,810742502202335366),(1462,69521204589668203077222534),(1463,914280757974417434),(1464,62871780211568413543907354),(1465,9150666051479267508390),(1466,136903694655641),(1467,9187523484988258820246),(1468,54408119017795615619891334),(1469,7121271967153038532638),(1470,15571148966),(1471,127558852468911),(1472,1116991675178483832),(1473,516126),(1474,1049431082355728518),(1475,9187577545228230860983),(1476,927820695726858321),(1477,34760565381073157854027831),(1478,58035154348193384763744282),(1479,8006783227888810475654),(1480,532543),(1481,824254950485901447),(1482,968374535332282392),(1483,6715047236225407901722),(1484,968375087236792467),(1485,1040432681274720431),(1486,968375087236694151),(1487,10201063448),(1488,810742502202212376),(1489,98967590600810),(1490,8486078799536191946799),(1491,32989308600346),(1492,9187519004480322003148),(1493,14362271799),(1494,270248416590946333),(1495,13825335343),(1496,869298093920878737),(1497,869298093786661009),(1498,1085466478256726161),(1499,896279553872953431),(1500,594273483849931492667354185760),(1501,131955220668463),(1502,644064778452729887),(1503,963817602411536399),(1504,828762947891437703),(1505,9150404794861318774800),(1506,932341891634380939),(1507,932341341274325127),(1508,136353267245134),(1509,9150620958849285734447),(1510,4722659249834733010976),(1511,828762948831117480),(1512,576525630872207419),(1513,7600923328665922953231),(1514,3894668354305272384229498044219424),(1515,39881180819272643035481014961124401177),(1516,7600923311622486089743),(1517,28412044422938897871511566),(1518,4178562661587150558469685894176792),(1519,64684246671374755394920582),(1520,513442795260993550),(1521,4722861930511541452830),(1522,117658214129692),(1523,4169256928722756698144),(1524,136902889349273),(1525,127005942538409),(1526,3542130678961543577631),(1527,927794302950834207),(1528,62266763548140521864298527),(1529,963870381855465495),(1530,8117346603139205382289),(1531,53198971783200660266270860),(1532,4381530368342877992106098368331910),(1533,1269895),(1534,819705163584626715),(1535,963870385950048399),(1536,66498483964537087903039633),(1537,136903694917816),(1538,74958123678038620354625591),(1539,3947895998188370518033),(1540,9150512902143969075257),(1541,103915124400186),(1542,136354877857822),(1543,1080962878159519856),(1544,3579078225698190778397),(1545,7084252339176946802719),(1546,7084252339178893434944),(1547,819754099772031095),(1548,100063545024542),(1549,12214788126),(1550,126456051982451),(1551,702614872076328991),(1552,106110926061674),(1553,510078447871633358301549551630),(1554,136351656632410),(1555,702640713216827423),(1556,1116998823144915064),(1557,869298093987930257),(1558,131948911910955),(1559,74961296599082991641673775),(1560,126451824091242),(1561,6530629321342130184206),(1562,5755663406062262018062),(1563,3579091721102299471894),(1564,702614320642777105),(1565,1085497266461581488),(1566,702614874425614366),(1567,85768417288222),(1568,432393396674625562),(1569,132504104665261),(1570,864774697848676383),(1571,83569393803297),(1572,34231535854608216999750021122116288543),(1573,3914958178248356160407062704283673),(1574,702645111263338527),(1575,85772108308513),(1576,9150553451042148909206),(1577,136347495161883),(1578,1116976276981882938),(1579,864726314974961678),(1580,136903694672053),(1581,7121253957702868148336),(1582,71636529450430093679771784),(1583,1121502421430018193),(1584,83572548182049),(1585,1085473625350676640),(1586,103916198355110),(1587,7121294487350735511666),(1588,26296424184570101287297041),(1589,576525630872207407),(1590,62265251063764506837770265),(1591,1085473625686122641),(1592,7600481922573979082774),(1593,477431590428074006),(1594,69521167673662056447795350),(1595,616567892894588970784754426024),(1596,4462608013275502650941164489965712),(1598,16644882551),(1599,106114483200145),(1600,64986588856281901023961222),(1601,43524797773261525253087254),(1602,15436030071),(1603,9150620958850359738430),(1604,1116971880411979792),(1605,927820695726727249),(1606,127006546518185),(1607,1049439880529477801),(1608,1080990362393010288),(1609,126457662595150),(1610,8597223188624259580071),(1611,1103508916796055759),(1612,1040450275608486038),(1613,15436013674),(1615,29319808712331787262746646),(1616,1099008064873791645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x191e209897d1805 0x246c47cc3790f15 0x3d4323896108be 0x2fac069833103fe) (w 0x7fc3c28c2e83ff 0x2dca0ffc4b10662 0x7fc17482e50576 0x312c0b58c6d0962)) (q (w 0x2e1c20941ff8f76 0x63a323c0bd1652 0x278c4ee883b04d6 0x23342c180b9015e) (w 0x130c50085750516 0x191c222844b13da 0x246e16182c117d6 0x1eec62580ff17ae))) (q (q (w 0x106c2c7497d83fe 0x104c0d7831b0a06 0x2f4594828b150e 0x6bc18d8b3a8a07) (w 0x2e463c89a29677 0x2cec14588cd011a 0xd8c21184250842 0xb045f5844518a2)) (q (w 0x25f428182c303a2 0x7fc07f82270582 0x23662587bb17ae 0x10e621c894d0989) (w 0x31fc05080691845 0x163c111821d1772 0x106c005831f12fb 0x23c454384130802)))) (q (q (q (w 0x1a0c54d8c0e91e3 0x1404485858e950f 0xc7c478840f06ca 0x10e41ba8a57150e) (w 0x2dcc0e88c8105be 0x10e617284b105d2 0xd8c210840112f9 0x112c62883891106)) (q (w 0x2a1c18f8439088a 0x12c45b981d11902 0x23417282e905be 0x312c0b580ff17ae) (w 0x1c62046c1ff0f76 0x246c36c8721129e 0x100616082810662 0x100421cc21f185d))) (q (q (w 0x10e2200c4b10662 0x7fc046840105d2 0x12c462580ff0662 0x2d6c596408d8f76) (w 0x130c4f189bb048a 0x150c3eb85830366 0x113458f85770a8a 0x1e4619834c83ff)) (q (w 0x31544ec8c290ea2 0x3fc1988beb03fe 0x5ac07f8c4908ba 0x9ac557860883ff) (w 0x1c8434389e3048a 0x151464b85830db2 0x1152200cbeb0aee 0x12c420084398f0a))))) (q (q (q (q (w 0xba421c4401889a 0x12c404681ff0802 0x2363dd8c4b01fe 0x34c160864718e9) (w 0x140c63a41ff98e2 0x7fc63880d30582 0x7fc1748c8683ff 0x89c3b383310e0e)) (q (w 0x24cc002828a83ff 0x15143eb81e703ae 0x1f02200cb1f0aee 0x100221cc2270ece) (w 0x113422e843905d2 0x3fc198822703fe 0x2343dd8c4b02d6 0x1d9c42485a083ff))) (q (q (w 0x15141454439844e 0x27b222ac93318ee 0x226c03483d5074a 0x12a4252815907ba) (w 0x1f5c0f089e30642 0x3d421e8455035a 0x115620080d301ee 0x1b7a281c8610dc9)) (q (w 0x326c281855510c2 0x7844f1830f0b42 0x2bd459488af03ae 0x115416082c30502) (w 0x89c3b3816b0872 0x115656f86da8873 0x10e4281cc7d12a1 0x11342008c868873)))) (q (q (q (w 0x10e611387670872 0x191e441888b0a95 0x7fc21c82e90a05 0x2363dd8331011a) (w 0x62c4ee8c5f020d 0x60662781810bf6 0x24020ffcae70cdd 0x60433381ff1382)) (q (w 0xba407f808d0226 0x7fe64a87d68303 0x15dc33285450a86 0x6042268453163e) (w 0x19c20c0c2e9011a 0x142c0c0866b1352 0xcc417481130cde 0x232c3384113811a))) (q (q (w 0xcc433685110303 0x23604681130ce6 0x1c006819b1625 0xc74089c00b119a) (w 0x10f445f4439947e 0x28fc4c84503804e 0xd2a343c16f184e 0x23da383c18913a2)) (q (w 0x232c31b47bb8aae 0x218628888ca8f83 0x2c7a445c0eb1191 0x2aa436c489b89ae) (w 0x18c238cc6090e32 0xa944f1486190c2 0xa40eb48bf84fa 0x19540368bda9193)))))) (q (q (q (q (q (w 0x24ca478c6e70c2e 0x119c4fe48f796ca 0x18dc43086349203 0x218619a808d0662) (w 0x188c1988b3f0c61 0x186c036834d048a 0x26b404689c10bee 0x1eb4318490b8642)) (q (w 0x31fc2fb824f00da 0x242c16f82e51742 0x188c43086330a16 0xcc419089ad0c36) (w 0x23e45ee490b811a 0x2e842a2896508be 0xd340c7809504d6 0x186c6268331069e))) (q (q (w 0x2fac2ab86291216 0x23431a85550c5e 0xc7c18d8ba08c53 0x15543178beb0c52) (w 0xcc42d0808d0c6a 0x23443086330a16 0x142c19886350f82 0x18a604688610c66)) (q (w 0xba431b88cb0c69 0x2184319850b0c52 0x1792046c08d0662 0xd4c45e831b04e2) (w 0x5740b28c27069e 0xcd44f088f08c53 0x120c39847c185ce 0x1eee3dd855710c3)))) (q (q (q (w 0x1eec38c818d10b9 0x87c243471997ca 0xb9c38c80f31202 0x89c3e088530962) (w 0x23a441f8648843f 0x214c10f8c6a890f 0x242c04687c1044e 0x119c200421f8662)) (q (w 0x16841738c7d1092 0x1f0410f87670803 0x2344858331044e 0x1cc45548614843f) (w 0x3cc47747198dca 0x14445d789a50e42 0x278438c854d0b42 0xb9c4858331044e))) (q (q (w 0x12c410f8561011a 0x7f409588b28e33 0x1b943a786531126 0x16842b0854d097a) (w 0xcc4113871910a6 0x87c04682e71216 0x1c646428ba48e33 0x242c3148331043e)) (q (w 0x199210fc08d05ce 0xb9c198890117c6 0x87c3368511011a 0x18a40c086728c53) (w 0x87c198866d0a22 0x19ac28a84008303 0x89c198808d0302 0x7b4263408d843e))))) (q (q (q (q (w 0x87e0c689088303 0xda200c5570cc9 0xe4e04e80a30726 0x2d1a314c31d1035) (w 0x7cc5c247198762 0x19e11180668f77 0x316a3e0c2ab113d 0x344186481b84e2)) (q (w 0x126624c89a0861b 0x30da44fc48f1641 0xb8c5bb4495892a 0x23be2af89f09167) (w 0x1daa478c3291581 0x154c433476b8656 0xfb606883ec90cf 0x159a1c0c4b70701))) (q (q (w 0x145c11645678b4a 0x127e24f8a989203 0x15a2247c48f0b95 0x6ac38045cb8a9e) (w 0x23be19b88ee8e03 0x2bea411c0d11045 0x157c29d4909817a 0xcb619686a08a77)) (q (w 0x2952350c26f0df9 0xd8457c46fd82ca 0x246e10b8b409217 0x1b9c311845515d1) (w 0x9f45ac494f81a2 0x9c459149518636 0xb045938c7492fb 0x26965e886dc9343)))) (q (q (q (w 0x1b7224dc49b0e5d 0x18424d4c729107e 0x93e0fe8c2d049e 0x232a4ecc50b045d) (w 0x59c2fc49e181a2 0x23b6476861a93e3 0xd2a4fec15f11d1 0x57c4f84a558632)) (q (w 0x253c36e49f191da 0x230436e494f81a2 0x295e06886e30c06 0x1b6636c84510db9) (w 0x1c4a543c0d114ae 0x2a663af87470a26 0x1b9c3aa84330e95 0x2aa62288a9c8867))) (q (q (w 0x1d22560cbd10dcd 0x1c2a3a4c74f0a1a 0x19a2573c7350a26 0x2ba652c860d1872) (w 0x1c8c319849b0cdd 0x1c8e45d8ab28937 0x22223f6c31d0fd9 0x143436f4af983ce)) (q (w 0x14343274afb8dc2 0x14343964b218c9a 0x1b43084b238e56 0x2cb60af864a964f) (w 0x1aa259dc54f17a1 0x9641a646a9835a 0x232c39d4b3f863a 0x2d665d28290968f))))))) (q (q (q (q (q (q (w 0x2a42521c2df1485 0x1c3a59dcb811676 0xb943544b5b8a1e 0x243663e890c96cb) (w 0x17ea4c6c98d1265 0x27c4476863902e6 0x34454386e682e7 0x1ce4283873491db)) (q (w 0x23b60ae88ec93e3 0x574476818b129d 0x23b40c68a8691db 0x168406886e702ba) (w 0x1b9a476c79f0f42 0x97c1a946d98db2 0x3443cf8780929f 0x2c946078a91157a))) (q (q (w 0x23b458e890d0fde 0x295e1328a5691db 0x2af459a82c70f05 0x188c37386df0dba) (w 0x1e0c1738b348f07 0x34452b8b51157a 0x5742d0890d16ca 0x1fc4371478398fa)) (q (w 0x1e843c187470ea6 0x2c9459d8abc8f07 0x1e843c18b1d0fde 0xa044484783921a) (w 0x3cc1738893088a 0x1b7c3708623095a 0x1e8422e8bd10dca 0x23b463e8783089a)))) (q (q (q (w 0x2b0463e87a1134a 0x199a3c1c7a118fa 0xc24448c92706ba 0xda45e581bc91db) (w 0x2d94559490d8f06 0x99c56989a596a2 0x1cf23c1c783121a 0x23436e80d1168e)) (q (w 0x2fb4334490d837a 0x2436429890c94af 0x2d3a543c31f1765 0x2434560c4b116ca) (w 0x278439e490d8f06 0x23439d86dd10ae 0x25c09d49e1837a 0x90440e894b0046))) (q (q (w 0x2d4455984cf064e 0x12c44f08267039a 0x25e3c1890d191a 0xc9a09dc2710695) (w 0x8541c947838386 0x311c32f4393847e 0x14c0c8490d988a 0x8c24f0c0a50142)) (q (w 0x188a592c22b17b2 0x1b4a59dc6d30306 0x2dde0688b479722 0x3cc3fd4b85812e) (w 0xb1405e89e6970f 0x2ee60b8866e974b 0x1f4a5e5c3e30931 0x26dc32647d381e6))))) (q (q (q (q (w 0x16842b18af697af 0x61c08e4563849a 0x32142d04af78182 0x2f6e609865e97b3) (w 0x113422884450331 0x2e143d08bd897bb 0xd04122899897b3 0x2e1e5c3861c97c7)) (q (w 0x16c25f2c1870291 0x146c1a04b6f96de 0x3fc182451b8952 0x2e1c0cf81a50352) (w 0x2e1e60a86ec860b 0x18e228dc51b0b41 0x5f65ed817d02e2 0x198a5edc1710b9d))) (q (q (w 0x19aa5f6c6e902e2 0x19fa609c6f302e2 0xfc42544bdb97b6 0x17642f085b700d6) (w 0x4c2e584d50b8e 0x120416e863b107e 0x2dba009c4a508fe 0x266c1b243f1977a)) (q (w 0x10ca26ac7c90eea 0x19ca219cc7d17b2 0x10645b645b782e2 0x2d6220cc41306c2) (w 0x172e63e80971062 0x1786379850d0de9 0x28aa418c04f1421 0x14342f8499b80f6)))) (q (q (q (w 0x265c37a4a118baa 0x20e25acc6f30df2 0x20e65ac8341048a 0x299a5b6c5df0e55) (w 0xe8c54144198832 0x39407081370747 0x143428986930cda 0x2145b740398072)) (q (w 0x19ac28781370e1e 0x120455480390e8a 0x2bec3a484a50816 0xe60cc84510b42) (w 0x1682129c2db04a5 0x19b2541cc7d170a 0x20fc3354b6f907e 0x2dbe0698b6f0a1a))) (q (q (w 0xc8c064848902a1 0xd944db800b1642 0x8fc02183a504ba 0x1e4c042883107ae) (w 0x10644f387bf0386 0x2e1401c800916de 0x2bec2e5843318fa 0x106654180970bc2)) (q (w 0x97409182e10015 0x2dbe4cd823f006a 0x2d041fd82e1133d 0x70c5b782051062) (w 0x2f744f38413083e 0x3cc4cfc0850f7e 0x143428986310e22 0x2f6622e844d0012)))))) (q (q (q (q (q (w 0x143c079899f0e1d 0x11345ec87450eda 0x25c01c8a830832 0x172c5c28c7d0012) (w 0x23ac1b240398866 0x2bec5a385a08833 0x1db428686308b43 0x1e0e13187828edb)) (q (w 0xf4c1af83b31159 0x4dc1f848ad92ea 0x144c388866d07e3 0x6642058afb0a1a) (w 0xfc433548eb812e 0x23ac3a2850f0e1e 0x2a0c57d87490816 0x16821f8c0970332))) (q (q (w 0x10622d0c09718fa 0x18c220cc36307e6 0x19b420c84d50026 0x1d0438187110f7e) (w 0x146428685130d26 0x25c2f080f50152 0x2a4456786a88027 0x111421280bf050e)) (q (w 0x1efc20c8365081e 0x4c3a2850f0e1e 0x10cc56985a11506 0x172c01c830501ea) (w 0x1b82009c3f1012e 0x1b7c3728b91132e 0x34441c40bf8da6 0x2e6425782c7017e)))) (q (q (q (w 0x112420780bd174a 0x3d4009844d17ba 0xe404b83f1060a 0x3445b640138866) (w 0x4e0098b230db6 0x24ea01cc1870241 0xc545d340bd817a 0xc165ad8744817f)) (q (w 0x1c421e9c87307a5 0xc16182850d0a26 0x2a0c182879311e5 0x163a1f8c013027a) (w 0x3145b745a18646 0x2b4c3c18bd91522 0x1db40de876501e6 0x12c54181b9060a))) (q (q (w 0x4e4580813d008a 0x1134228845d0332 0x4c219809707e2 0x172e4f5860a87e3) (w 0x19b2381c78f1159 0x1c0a3b6c66b0a1a 0x1d24182840b0f26 0x31f40cc8a831646)) (q (w 0x2cc04b80bb17ba 0x1c0e219801307e2 0x9a426a819300c9 0x14c427d85850b0e) (w 0xb1c25787931302 0x6f45698b99058a 0x299c54181b90bc2 0x4e45bb87030896))))) (q (q (q (q (w 0x2cc05680bb17ba 0x10cc04b83f10172 0x1142d840138026 0x2ddc2ef40ad809a) (w 0x304c2f0809707e3 0x304a219c0970026 0x1db404b801307e2 0x4e009843302e2)) (q (w 0xf621f8c0330709 0x22543a8443387f6 0x1bec5c88c7d0e96 0x1d42257c013012e) (w 0xb743b544d58a1a 0x1c0e0e58bc68bbf 0x141bd8413115d 0x1e0e02483d886f7))) (q (q (w 0x1e3e55587eb0015 0x26cc52f81a114f1 0xdf45f5479386f2 0x1fae16388228f7f) (w 0x25ca342c7c10d09 0xea21d8c7e70762 0x1dec36647c18006 0x27d23bdc6bf0c02)) (q (w 0x6cc41a483989ae 0x151c17f857a912b 0x22b64a3893d09ae 0x260a457c91f0b1d) (w 0x21bc35e48eb8f56 0x248c284874c90df 0x24060fe89009277 0x11224c1ca310a5d)))) (q (q (q (w 0x121a4cfc023003e 0x58c2fc44878f56 0x301436245f982da 0x18b44ac86689367) (w 0x2fb4385495998c2 0x1cdc0b886f493d7 0x2a0e0b886ec94cf 0x1c2c37481850c0d)) (q (w 0x2a0e54186669603 0x12aa533ca670cd9 0x57c32f44ab8632 0x18620afc6430c4a) (w 0x29c4376461982d2 0x12963d584a494e3 0x1bd25a3c0d9107d 0x1c225adc6e90a1e))) (q (q (w 0x1ca25b6c72d0a1e 0x1eac5e84b6f9506 0x237e1db88de970b 0x2f1e37485130de5) (w 0x28125e8c8bb1259 0x24ec3884bd989c6 0xbbc44949239246 0x18660b186189127)) (q (w 0x24ee38483e30e5d 0x6f24a7c2f7129d 0x1e6a5f5c7ab0aca 0x58c3344bed86ee) (w 0x58e0be86ef0c96 0x5f6385850f0e6d 0x17aa0aac7ab02a9 0x3b408f4c0584d2)))))))) (q (q (q (q (q (q (q (w 0xc545e64c158182 0x23663d588d8979b 0x308e2d485ad0ded 0x309e38585a50e2d) (w 0x30be49685a51701 0x7f443885a50e6d 0x1ca20dec7ab037a 0x2562619c7330b4a)) (q (w 0x260261bc15d1762 0x5d431c4c3985a2 0x57e0af86190c36 0x26ca0bac32b1251) (w 0x73c50546198f56 0x55e3d581569253 0x1b4c36e81710cb9 0x11d63d584749367))) (q (q (w 0x282e1bf81cf099d 0xc0a622c7ab094d 0x40c0a44c498312 0x1f1e3d587c69897) (w 0x17e431c81790bf5 0x17e63ca871282f3 0x196a2dbc5b70e79 0x1d5a626c6c502e2)) (q (w 0x1b42628c5530ab2 0x315662886cf0a9a 0x1c5c62dc50f0ea1 0x1eac1e284a698c3) (w 0x6721e2c7ab08f2 0x11e61628ae101ea 0x12a20acc7ab02b1 0x1eac0ad44a78f56)))) (q (q (q (w 0x12a63d5879682b7 0x11ea21ac7ab0869 0x1eac1e5447b8f56 0xf363d583cc8797) (w 0x1df21e7c7ab079d 0x1eac4b4477d8f56 0x23063d588c08f2f 0x5a474c7ab11d1)) (q (w 0x1eac46540178f56 0x1fc63d587f09197 0x265a148c7ab0521 0x1eac2f749698f56) (w 0x265e3d589a68bdf 0x14e21f6c7ab07d9 0x1eac45345398f56 0x23f63d588fc914f))) (q (q (w 0x232468c7ab11a1 0x1eac3c0408d8f56 0x23ee3d588fa8f03 0x27f24d3c7ab1905) (w 0x1eac04b49fd8f56 0x4e3d58012812f 0x146a570c7ab16b1 0x1eac2b1451b8f56)) (q (w 0x12be3d584ae8ac7 0x1d4a3d5c01f1725 0x2e4e2d48b59866a 0x55a506c2f31419) (w 0x1a1432d4c6b8256 0x59c24e4685916e 0x181245bc65f093b 0xc5454c6d82ce))))) (q (q (q (q (w 0x2e9a545cb0d1262 0x34c0ac4b0d825e 0x30d61f68c3498e3 0x2594499829b11ed) (w 0x2aca44dc2e91136 0x8fa499c2f905e6 0x1b2a526c23b149a 0x20fc4974c778742)) (q (w 0x1b40ac492f82aa 0x2efe5df860898f3 0x31ee2ca85930459 0x16644b6812d0e61) (w 0xaac31a8c1b01b2 0x62c0c6873b0ca6 0x7c51c4c8182ba 0x22c45d5837906f6))) (q (q (w 0x1df2641c0030556 0x1a40c18c1b01b2 0x119c39d88f90c6a 0x22c45d58c5108be) (w 0x91411f4c858556 0x13c2cb85910a42 0x25dc26881d30092 0x325c4a387530962)) (q (w 0x1e4c4ba83dd18a2 0x32144dd83631906 0xaac4588bab06f2 0xd34190818e990b) (w 0x2b8c041823706a6 0x23e425881d314f2 0x175c3c9845f08ce 0x28343c74ae386f2)))) (q (q (q (w 0xd940e98aa3141b 0xe9402484b113da 0x321437c897915c6 0x2eac1bc8c511906) (w 0x29f20e9c2ab1162 0x74c1bc89c50962 0xaac4588bab0006 0x320e4cf879295c7)) (q (w 0xfd43a984a90c29 0x27b439d83d30c6a 0x3144226845f08ce 0x22c40e987e706f2) (w 0x320a642cbab0556 0x74c4508c8515c6 0x74e15588b11756 0x91412689f90df1))) (q (q (w 0x320e1528c1695c7 0xab612682ad0f29 0x164430a8b8910ed 0x1cea43bc1d30b2e) (w 0x16442904b8987c6 0x6345c48ae30b2e 0x13440e9871510ee 0xbec578875313f6)) (q (w 0xaac4588bab08ce 0x964641487798a2 0x22c42ed89f9069e 0x119c17d85770556) (w 0x1cc24fccc511756 0x306c329806f0dfa 0x6340c486150e76 0x166443b829113f2)))))) (q (q (q (q (q (w 0x21de0e987150556 0x194c41782af11d1 0xabe37285990b22 0x1c540378be10dc9) (w 0x61c30a8c1b03a6 0x1be24fcc15d0556 0x2b8e3388877055e 0x11da4fcc15d13f2)) (q (w 0x14c0a54b898962 0x320e25889c697c3 0x2eac62882ab1162 0x32141b78ae2990b) (w 0x2bfc12e8b8895c7 0x150c60b83650a02 0x22c462889470a8a 0xd9c24c4b898556))) (q (q (w 0x1c545d589bb0e62 0xbd460b4c8583a6 0x22c42398b110aee 0x31445d584670556) (w 0x150c642874e990f 0x21dc37c82af190e 0x11cc5c4875307c6 0x119c39d82ab1162)) (q (w 0x74c38a8bab18a2 0x26640a782ae990b 0x87411083650f92 0x321448d85010446) (w 0x2e243a982ad0522 0x1be40e987150b32 0x305c57189f910ee 0xaac458847316ea)))) (q (q (q (w 0x320c6288bab08ce 0x31445d582ab1162 0x5c439d42218ce2 0x21dc37c82211836) (w 0x23f430a42218556 0x1c542cc849e8447 0x18d40b480d903a6 0x12c445642ad8442)) (q (w 0x14c41dc89ed06ca 0x135c602826915fe 0x88419d8bab18a2 0x166460d82ad0522) (w 0x1762156c2ab1162 0x129a157c45708b6 0xc44372449f8b22 0xd02456c25110ef))) (q (q (w 0x27e60b485990b22 0x1a6415788ad11e1 0xb3c39d89f90b22 0x1d0c38282210c6a) (w 0xd6c1d68016855f 0x5e1f185970bba 0x9442c8887711e1 0x1a642af8169002e)) (q (w 0xb3c39d875313f2 0x74c38a82210c6a 0x116c15787430aba 0x1d4c11086350e76) (w 0xab43a983e3094e 0x5a40e987150b22 0x306c39d82210c6a 0xa8417f40178556))))) (q (q (q (q (w 0x5a400b822284a3 0x3640e987150b32 0x88431a82ab1836 0x1bc0b38158802f) (w 0x88e19a8c5082cf 0xd4c49483931265 0x1a403c8291154e 0x1be2156c6150df2)) (q (w 0x1cea157c0171902 0x176c15782ad0a82 0x1c544588c510b32 0x1be4110863503a6) (w 0x18541558c1b002e 0x1cec0b5896a855b 0x1c542c882ad089a 0x1d4c110863503a6))) (q (q (w 0x306c00b86f90446 0x1c542cc81670556 0xaac60d80d903a6 0x258a00bc2210c6a) (w 0xe841e5416789fa 0x8865ec889a83a7 0xb1c12287df0521 0xab603481588447)) (q (w 0xcfc0ba82230679 0x88e034877c82eb 0x175c23c80f51509 0x5c36783270476) (w 0xb8c5978576855f 0xeb62588acc86b7 0x104a2edc25b1252 0x15143eb45dd883a)))) (q (q (q (w 0x5c367839112a6 0x1cc243bc57b0aee 0x1f41ec489b907e 0x1644417833c915b) (w 0x317440148f18b32 0x15dc17182ef03de 0x1b3c2228449083a 0x28341104929802e)) (q (w 0x3d43dd85d713c2 0xd9449480f301ee 0x14bc00b86cf13da 0x88629884e309c2) (w 0x15dc3de829b1125 0x2e724b5c2e306b6 0x25ac23387bb0f7a 0x13fc050880305c6))) (q (q (w 0x5c3678221077e 0x14c427184e10a5e 0x1140a881908443 0xafc0d489e30532) (w 0xefe56d8b190a3e 0x66c4fcc2871731 0x200c1df8a1700f6 0xcbc2b886a115b6)) (q (w 0x5c367845f08ce 0xefe047853109c6 0xa6c03d8b990335 0xb8c1ad8577142e) (w 0x20f607a883c941b 0x267c50684fd1005 0x14c42718221077e 0x88600b86cf0a5e))))))) (q (q (q (q (q (q (w 0x1644046824d0df1 0xefe39d80170d9e 0x194c2c1858102a1 0x2ec05886fd0ae6) (w 0xe0c22287310966 0x175c0e68a5f01ea 0x20c03d82af0ce2 0x1664034808f133e)) (q (w 0x23e39d80170d9e 0x7bc40182150141 0x111405e82e305de 0x1b3c2eb8a5f01ea) (w 0xe642bd41ef802e 0x284171896b055f 0x7bc10280411006 0x2cf411f82411156))) (q (q (w 0x23e00b86cf011e 0x200c2eb80f51165 0x1394050805f00aa 0x9040e681cb0f7a) (w 0x2a6c38a41ef967a 0x27b423181ef0106 0xa44047844d08ce 0x16641108753077e)) (q (w 0x57439d80170d9e 0x28402d8190811f 0x8862cc815483df 0x5bc11081370dc9) (w 0x5bc0ac42218e76 0x185411087308733 0x29a407783ac8443 0x1c5403c8291039a)))) (q (q (q (w 0x212400b86cf0b32 0xd940268770875b 0xa34401854317ea 0x61c5ba8577140e) (w 0x1cec23e84830ca6 0x12ce00b86cf05de 0x11d23b8c35b0fad 0xfd425c4475873a)) (q (w 0x15dc146847507ae 0xac2eb84b305de 0x10bc39880170d9e 0x2cc421882211092) (w 0x1134338842d1132 0x23744be84388057 0x5c40b286f90ca6 0x1b3c177873b02ba))) (q (q (w 0x10be2cc8159002e 0x10bc034802b0759 0x10b421886710442 0x5c3678b3105de) (w 0x61c53a402b9132 0x5c437288e90ca6 0x29a435b808d0df2 0x1b3c2c882ef01d6)) (q (w 0xe62110c73b002e 0x1adc110861500da 0xbbc01580eb14d2 0x226459884311092) (w 0x5c3678599085a 0xae338844d0e76 0x2852110c0f70d5d 0xe662bd857709c2))))) (q (q (q (q (w 0x1df21d6c0790799 0x2cd4401442f81a6 0x224c21cc29b0863 0x1cec2c8808d0522) (w 0x5c36782e90b32 0xa4421c82c088eb 0x166439d8591011a 0x31c400b86cf05d2)) (q (w 0x1cec23a863502d6 0x1b3c37c89650b32 0x7343b84439802e 0x23414884391092) (w 0xba42cc873b0b22 0x10e600b86cf0df2 0x17144ee815d1181 0x23414887df154e))) (q (q (w 0xba42cc873b0b22 0x11d600b86cf0df2 0xa944f184a9154d 0x164437c808d0522) (w 0x1cec2cc80170d9e 0x11d442484670c6a 0x13942ba8431089a 0x113423a884908c6)) (q (w 0x1cec2c8808d0522 0x1be417485190b32 0x200a218c0170d9e 0x2341488b350d52) (w 0x1cec00b86cf0b22 0x5c36782e90b32 0x1bc1ec871488eb 0xe2c55382370872)))) (q (q (q (w 0x7344a989e310ee 0x11d40d6835b054a 0x164404682910ce2 0xba428c85990e76) (w 0x1b3c37c8b1f12ca 0x1aa421842a5802e 0x23414882e9054a 0x5c36785910df2)) (q (w 0x31f2152c5990e76 0xa4428c82a51582 0x1b3c2c886f9011a 0xa962cc873b002e) (w 0x18d40b587a30dc9 0xb9c398867100d2 0x31f40e687df0482 0xa44152875304ce))) (q (q (w 0x5c3678591011a 0xe2e37c85990e76 0x1be41c582a516b1 0x117c1e886c0854b) (w 0x2f463a84450896 0x70c40182c10516 0x1b3c3ef8849047e 0x19c40b88c71002e)) (q (w 0x1a4152873b0b32 0x1664638438b847e 0x52432944318ce2 0x119c34b81930256) (w 0xa6c14c86e50aee 0x1c5421882c1052e 0xf433886150f5e 0x66c4cc899b010a)))))) (q (q (q (q (q (w 0xa9419d873b0b32 0x1a40e587df1092 0xe2c00b86cf047e 0x1f7c424838b13f2) (w 0x12921c5c0170d9e 0x237c0a8865310c2 0xa642bb844d13da 0x5c42c882970536)) (q (w 0x1cc2218c73b054a 0x5c43728599193e 0x34c39d82a50873 0x12c33884310582) (w 0x21244fc819b0082 0x5c36781cb0fbe 0x1d8c35844318716 0x3d405e844508eb))) (q (q (w 0x814297852d0336 0x10c4401891b0426 0x21240e181cb0716 0xe2e00b86cf0fbe) (w 0x2b6c218c0f50bad 0xe2c12083270586 0x5c36787df1092 0xab62cc82ac8717)) (q (w 0x25542ec84f7073d 0x16640ac815500ee 0xe7e22b845b0b2e 0xe7c38a8a1b0af5) (w 0x1a643828743089a 0x13c0fb87530e76 0x286c21e857a873f 0x70c11f804f07b6)))) (q (q (q (w 0x3d42eb82ad064e 0xa9419d890d01ee 0x212433880f30e76 0x1b3c3ef838b01a6) (w 0xf8c3bc44a9802e 0x1d3c1cf84a90e2a 0xc9c0e1823f0dca 0x3dc07a85d7055a)) (q (w 0x1cec152833b121a 0x212433880f30c6a 0x34c00b86cf0fbe 0x2bd2156c38b0ea6) (w 0xe2c145839f8536 0x1f7c15682c10586 0x12a600480170d9e 0x1cec034863b0e61))) (q (q (w 0x2122259c6e5054a 0x13de00b86cf1342 0x23041ee8aef0c29 0x235439d8591094e) (w 0x1114225844d08ce 0x12cc11f821509ee 0x66c05e82871006 0xa9439d81710952)) (q (w 0x72c0e1838b0ea6 0x212415682c10586 0x19c400b86cf0fbe 0xab607b8430817b) (w 0x1cec15284390ce1 0xdbc0a9438b81a6 0x164419f882f00b2 0x27b40c982a50b32))))) (q (q (q (q (w 0x175c270857708ce 0x22cc14d82970532 0x9a412e880313f2 0x19c40b882450676) (w 0x70c160873b054a 0x212405e82c30396 0x5c367838b14d2 0x29a41cf82c28533)) (q (w 0x5c367838b0582 0x2414542998532 0x1b3c1c582990582 0xabc1b7439f802e) (w 0x5440c984670246 0x2e4057882f0292 0x86c19f839f0336 0xa64401825b0432))) (q (q (w 0xb040e181cb1092 0x5c41c582c314d2 0x164405e82450ce2 0xa9419d873b0b32) (w 0x19c205ec0170d9e 0xa660348731161e 0xbbc31a818310d2 0xae437282a50e76)) (q (w 0xabe00b86cf017a 0x34c43482230ce1 0xbbc31a8183058a 0x1cec00b86cf017a) (w 0x20f43e242b9854a 0x14bc29685710892 0x194a1cfc25d09fa 0x200c1b2883b113e)))) (q (q (q (w 0x1b9439d82ed05c6 0x10c600b86cf017a 0x10c41b88bcb0e29 0xd9c20380bb0162) (w 0x1cec2248a0f088a 0xe7c398874f0ea6 0x212417188030396 0x2f417681cd0576)) (q (w 0x23c2058c0170d9e 0x2c4231856f1622 0xbb41718803058e 0x2f417786350306) (w 0x73442482a50e76 0x8fa058c0170d9e 0x60c058891b0532 0xa9439d82ef0c6a))) (q (q (w 0x2f417682e30dca 0x164443680170d9e 0x18d40c182c70b32 0x2f4152873b05de) (w 0x72c0cd80170d9e 0x5c36782af0572 0x66e18789108163 0xb1c2cc859117c5)) (q (w 0x1cec17786350306 0x2c41028009054a 0x2f417682e31006 0x194a0e5c0170d9e) (w 0xf40c986fd019e 0x1cec2cc806900f6 0xbbc17182a50676 0x2400b86cf017a))))))))) (q (q (q (q (q (q (q (q (w 0x164443640cf8ce2 0x18d40c182c70b32 0x5c36780bd05de 0x1cc214cc2a50e76) (w 0x200c102823f019e 0x1b3c05e82ed05c6 0x2c40e58299002e 0x18d416385990336)) (q (w 0x5c36780bd05de 0x1aa2058c2a50e76 0x24343be40bd83d2 0x33e06980f30ce2) (w 0xa9419d873b14d2 0x31f44108069097a 0x66e00b86cf0162 0x1cec00b80cf0d9d))) (q (q (w 0xd02067c2a50676 0x200c12d8615030a 0x33c16281e9052a 0x1a4122819b058e) (w 0x16642c888210476 0x73425e82a50e76 0x5c36780b118fa 0xb0c258837c819f)) (q (w 0x1b3c0588c7d039a 0x275c199419b802e 0x20bc25880af0172 0x66c401821513ce) (w 0x16642c8833d061e 0xa5416380cf054a 0x31f40e682c3058a 0x2be00b86cf0162)))) (q (q (q (w 0x2bc0cdc1710ce1 0x1852057c2a50e76 0x2d3c38a806f04d2 0x2f425888a10efa) (w 0xc9c0278671121a 0x34c15680f3008e 0x12f40e680cf015e 0x5c36780b118fa)) (q (w 0x2be152833b0e76 0x2f6429684fb13d9 0x2407d40b189c6 0x77c11540cf8006) (w 0x12f426b88ce8397 0x27dc494421586da 0x2941d983650f76 0x23c467852f06e2))) (q (q (w 0x297452283d707b2 0xe2c10a884918fa 0x92c30a83fb048a 0x23e15280af0d6e) (w 0x1e6a10ac49f0e75 0xb5c401863500be 0x1b3a02fc2a5051e 0xa3e1c580170586)) (q (w 0x17c4c383bd0dc9 0x6c00880210142 0xb1c14788c903ae 0x1adc34c87050e86) (w 0x235c42482a5015e 0xd92008c4e3048a 0x17e40189ed0eba 0x84050805b00ba))))) (q (q (q (q (w 0x5c36781d70036 0x1a8214cc849015e 0x282156c447083e 0xab41c1801d0046) (w 0x15c4401805b02a2 0x194c14c828f05c6 0x4419e830f027e 0x16642c884e109c6)) (q (w 0xe2c15280170d9e 0x235c424847d0252 0x461228531048a 0x105c40185d30345) (w 0x13f427d836509b6 0x31f429785eb0a62 0x1c143a184a50022 0x1adc15285910d32))) (q (q (w 0xf8464583dd015e 0x1cec10a871507be 0x13ec02f4011848a 0x138400b86cf09fa) (w 0x440ab405f89c6 0x2bc35b80790b32 0x6d418b40118e2a 0xa4c39d85b9090a)) (q (w 0xa942c88341067e 0x1a642cc80af0d6e 0x1d5a09fc7430e0a 0xb6c401863517d2) (w 0x68e15281dd05b2 0x68c09f820d0459 0x16642c88341067e 0x1adc03c82a50b2e)))) (q (q (q (w 0x13f427d874f015e 0x1cec10a871507c2 0xa1c422413f8022 0x163c29782c1176a) (w 0xcfc163830f0347 0x1b3c2cc85910682 0x11f41c582a5002e 0x85464583dd027e)) (q (w 0x164425280110e76 0x164425240118e76 0x12c45d4413f8e76 0x1f0c578842309f6) (w 0x16441a082c712c6 0x2220dac2a50b32 0x1dd41d9837b0346 0xde416e84490c6a))) (q (q (w 0x6d425e87570fce 0xe2c05780170d9e 0x11f4008821507ba 0xd041638671027e) (w 0xa942cc833f061e 0x1e1c53f40898b22 0x68e295858f0ad6 0x17c27d89ed0af5)) (q (w 0x2bc00b86cf0346 0x22463e88490716 0xd0419f82c7061e 0xf7415285990b22) (w 0x4fc23e8011042a 0x26fc25e405f8ce2 0x15c453f408991ae 0x2c429881d7051e)))))) (q (q (q (q (q (w 0x204044884918fa 0x914125808f0c2a 0x8541ee801100be 0x1adc15280170d9e) (w 0x46338838b015e 0x112422283791269 0xe2c05780170d9e 0x440158725089a)) (q (w 0xae0f780a48023 0x72426d82eb13a9 0x1b942b2873080bf 0x1adc00887150ce2) (w 0x150c4a34011815e 0x16442b184a68103 0x2892044c5970b32 0x165c2cc874f03fa))) (q (q (w 0xefc1c580170d9e 0x170c37280af0d6e 0x443a980af0d6e 0x72c0e04011854a) (w 0x23e2588784802f 0x1cec152819b0021 0x2be28589848023 0x2612058c0111309)) (q (w 0x16a4057413f8a2e 0xd4a0d1c01101a2 0x1be4553809d021a 0x9c440141b58c2a) (w 0x40c062809d084e 0x68c3a941c18202 0x1c1a0d1c6f904ee 0x68c04e8031021a)))) (q (q (q (w 0x11437281b50d6e 0x185431a86f900a6 0xbdc17888028347 0x2cc0d1813c836b) (w 0x6d41a941a38ca6 0x6d44e086528397 0x2fda0eec65300b6 0xc7418c880304e2)) (q (w 0x194c0ee81c10292 0x52c3b181268383 0x200c062861e83bb 0x72e0e5809104e2) (w 0x16c18e8c4b084d 0x194c0d181c10396 0x5bc0b286350c2a 0x1be40ae867102d6))) (q (q (w 0xc841a541a38336 0x6d4062880304e2 0xc463341c19482 0x6d40e0811d0292) (w 0x4ec40141c19482 0x6d406281470277 0x26452a8802828f 0x7040a3811d0062)) (q (w 0x18543298a41036a 0x574338816f02ca 0x51e0d1819b0df2 0x4740188a3f1005) (w 0x31409d41c1836a 0x31fc0da81c10286 0x5bc0b286150ca6 0x68c0cd86f902ba))))) (q (q (q (q (w 0x19c209dc671028e 0x1cec09d863502d6 0x51e58f80968277 0x1cc20cdc5051309) (w 0xb8440141a3826e 0x70619588d0836b 0x2c20e5c397006d 0x142c0e040b181a2)) (q (w 0x7be2a086708383 0x8362d28b930ead 0xf6a10ac7ab01f5 0xf9c1e6428f9472) (w 0xa6656483ca8527 0x238211cc239051d 0x113424b42a583ee 0xabe0e684ce855b))) (q (q (w 0x227a15cc3dd0bdd 0xb0435e42c58816 0x19ca16dc0d301ce 0xe8423d43178b16) (w 0xcfe25889f48667 0xa421bec5af09f1 0x1c5bc4383845e 0xf7424c438b8016)) (q (w 0x2840218066872f 0x16b4496406787ae 0x2abc334439f958a 0xf021dec60d0e6e) (w 0x197a1dfc3a50b02 0x16b437a8605155e 0xf9e3f183cd877a 0x165412e8291048a)))) (q (q (q (w 0x15dc2718b03073e 0x2c0c1cf44178af6 0x1384218c4fd0ae6 0xfb418b44399526) (w 0x21a4245806902c6 0x1f8c0ec82a30b1e 0x217c1cf82e3053a 0x15b450f87870ac2)) (q (w 0x10e41b284fb0a56 0x205c20b887303d2 0x9741f3829087db 0xf9e122859507da) (w 0x14c429784e10791 0xf2640b887307ce 0x308c39c85ab0ddd 0x32a1e4c3c907cf))) (q (q (w 0x111421581030156 0x16b453b87908197 0x1be40dd86bc87db 0xfb61f684178de6) (w 0x8fc148843f126a 0x111e3f1859507a2 0x3c438083ed0521 0xe7c163859505fe)) (q (w 0x282432f42ff8fc6 0x29da1f6c6ef0c86 0xa441e683ed0b5a 0x112417f82bb0476) (w 0x32c203840f088e 0x84c3f187e50b12 0x13f45888a510432 0xd842ca829d073e))))))) (q (q (q (q (q (q (w 0x150c2bb82c7118a 0xf241f388170102 0x1cec0dd86c48197 0x16b420b41bb8e6a) (w 0xc9c14882ff8376 0x1f8c17181a903b2 0x1494291839f0f0e 0x103c20d858f09fa)) (q (w 0xb1c46285730b2a 0x205c04085430aee 0x208c35e43ed87ce 0x208c362440f8df2) (w 0x1f8c20785ad0e76 0x103e0698577058e 0x1bbc32f84950c85 0x18b44fe8668882f))) (q (q (w 0x1f8c20b85ad0c96 0xb8c1cf84fd1622 0x1114069840f05de 0x23142bb80cb07da) (w 0xd841f388170a86 0x12434640cb8792 0x3dc07a878b07a6 0x242463243c9887a)) (q (w 0x112c452858f0826 0x1ed4439852b07a6 0x164c2c8873b095a 0x27b450f873508c6) (w 0x14ac2b8856b09a2 0x117c1f383c910e6 0x36441f87e48793 0x19a41e486c5081f)))) (q (q (q (w 0x119c2d687370c5a 0x197c20786bc8793 0xafc4d88a64881f 0x6cc3c5844b0f6e) (w 0x104c25f84c106ce 0xa4412e839f13f2 0x164437c83cd095a 0x134412285950b26)) (q (w 0x14ac20784e30ae2 0x21cc2978a1f0de6 0x18944f683e708be 0x1ebc1e486f508ce) (w 0x294413c42bf8196 0x27b427d82be84f3 0x205c3f180cb07ce 0xafe41882088197))) (q (q (w 0x16b439d89710c95 0x190c4b886f88793 0xc0428b5c879b 0x1bca207c2070412) (w 0x1be220bc7350b5a 0x2d02223c7530b56 0x1bd2242c2fd05ea 0x2e5a24ac7370b5a)) (q (w 0x18b224fcb8d0b5a 0x12a62ca864b118e 0x16b432187a50c49 0x1f6c24f82ef0952) (w 0x190a24fc7af124e 0xb1637786f9058a 0xa741cf8b11093d 0x14b427187e30aee))))) (q (q (q (q (w 0x29bc3f280cb0bce 0xfdc1f983650a86 0xd942a1891f102e 0x127e40b83f707e6) (w 0x1f8c23e836f0791 0xd942a1891f0b1e 0xdbc1e683f707e6 0x247c2c787e308fa)) (q (w 0x1f9406585e7093e 0xfdc1f983650a86 0x138c51043c9902e 0x13ec2708994879b) (w 0x127e29788d70a62 0x12ce528829d073d 0x14942b68a8b0b1d 0x130624f84e109ae))) (q (q (w 0x12cc26084310a55 0x205c1e483cd0196 0x1b142d686bc8863 0x13e6292857a89ef) (w 0xb34164838103f1 0x16b4345873b0d8a 0x1be45c586bc83f3 0xa4447b82ff03f2)) (q (w 0x15141cf820b04ba 0x125420b85770fc6 0xea41d585e70fca 0x14ac49884e31326) (w 0x10c427c8a9312c6 0x165428c83c9093e 0x1b8a0fcc8170196 0x7e41f342c98506)))) (q (q (q (w 0x2c0c17a857c83f3 0x1cec2d686f8859b 0x205c1e684b28703 0xf3635281f88793) (w 0x1f0c42f823716f9 0x59c27d83650846 0xf5c24f84d712c6 0x7e41e688171262)) (q (w 0x12c426244318196 0x125c1c044b389ae 0x179c22684b306ce 0x12ce0fc87e50196) (w 0xb142d684a90cd1 0x13f458882c58fc6 0x1f9406585e7079a 0xb12254c1f90846))) (q (q (w 0x148c1cf858f0646 0xb162f3857509c6 0xa741cf81e90d39 0x8417181d889f3) (w 0x2b3c518823f073e 0xbb4171839e8a83 0x103c2a0829105fe 0x13e42c785270fc6)) (q (w 0x12a416282c70ae2 0x27dc3b187e50b2a 0x12cc439842307e6 0x205c06581f90862) (w 0x2984369440f87ce 0xe742c98447095a 0x9e42c74431881e 0x127c295856b09c6)))))) (q (q (q (q (q (w 0x7e406583f309f6 0x1bb442f82c484f3 0x32c1d4899313ee 0x229413c83650846) (w 0x1a740fc840f079a 0xc8c192800b09c6 0x32c056804302a2 0xd9421283a90006)) (q (w 0xf34452822704f2 0x197a223c1f9081e 0x189422386430f4a 0x1bac218827913ee) (w 0x229437986ed0196 0x89c1e681f9081e 0xb6c41f4431902e 0xa5c321817b0fb6))) (q (q (w 0x163c2b887e30646 0xe7c27d8b03136a 0x264c12e82630752 0x181406586eb093e) (w 0x7e420788a50dda 0x1bd42188291079a 0x5ee37783e70b2a 0x64c3d2814b0c85)) (q (w 0x10c05686250fb6 0x109423483a90006 0xf9c0bd878907e6 0x229437680cb0dd6) (w 0x205c1e681f9081e 0xb142b884f8815b 0x12b427684f50b1e 0x108c23483810952)))) (q (q (q (w 0x205c1ce85930f12 0x105c3f280cb07ce 0xf340fc840f114a 0x5ee05685ad0e6e) (w 0x1b144458ac3033d 0x192c3d787db1206 0xe7c2c78323052e 0x974131856b0ae2)) (q (w 0xecc13c846d0a56 0x264c24f83a906c6 0x179c3f288a502f6 0x2b42d6881707ce) (w 0x103c1e681f90196 0x205c25983e6815b 0xfec1f340ad815a 0xb1c17f40cb815a))) (q (q (w 0xe7c4b1857705c6 0x9a414888170fc6 0x14bc29581ed04de 0x2b42ca85850b02) (w 0x163a0bdc3e70196 0xe7c58185770792 0x205c522852f04de 0xf9c05680cb02f6)) (q (w 0xa7c1f6842a83f3 0xd942b985770982 0x13ec2c3857f073e 0x291421c81f909fa) (w 0x32c056817b102e 0x125c2f3417b87ce 0x13ec4ba89ed06ce 0x1f940bd844d0196))))) (q (q (q (q (w 0x7e61f388170702 0x27b454787c11315 0x2441eb427992ea 0x9e4279839d0782) (w 0x105c14884ad03fa 0x7e4297896304d2 0x205c3f184950702 0x32c05685950b26)) (q (w 0x1eb2048c17b07ce 0x1f8c24a829100d2 0x2294122826907ae 0x5ec3528091065e) (w 0x164c05680cb07ce 0x16b438540918b2a 0x12fa056c0910dd2 0x32e25685930b22))) (q (q (w 0x164420682850a79 0x8040fd837c82f7 0x1d842c9817b11c2 0x1644065835506d6) (w 0x2b41f385190b26 0x14ac26884ed095a 0x179c4f683ab09f6 0x11342c984ad0a3a)) (q (w 0x2b41d0881707ce 0x105c24a87e50702 0x27b419f40cb8fc6 0x32c26b896309f6) (w 0x32e1f388170122 0x1c45e985ad0c19 0x105a038c0ad0122 0x74c3f2417b9072)))) (q (q (q (w 0x12541ee80ad0b26 0x14740bd41f98196 0x117c2f380ad089a 0x1b1c1c080910fca) (w 0x12c440b83e70196 0x1c60fc807102f7 0x2a8c4da825d073d 0xf9c40b84d715fe)) (q (w 0x98c4da839e83f3 0xf9c40b852904ba 0x8fc03483ca83f7 0xe8415282018b26) (w 0x7ec24a84ad0fca 0xe0425881f9082e 0xa440bd84030772 0xf743b1838f00e2))) (q (q (w 0x16542c980ad0196 0x164c56540718122 0x2440fb82008123 0x37435e40918742) (w 0x1ad443740cb8c4a 0x7e618a825482f7 0xc320fdc06f0795 0x26741c042018506)) (q (w 0xf9c2c984d7082e 0xa1624a83a1102e 0xa9630685ad0c09 0x105c24a80910701) (w 0x1c41ee86c70102 0x2461f38269102e 0x14c429784f50509 0xa94134809107ce)))))))) (q (q (q (q (q (q (w 0x1f9403c806f0522 0x2461f385950fb6 0xa1648681690ddd 0x2f7a152c7db0fba) (w 0x7d40938125004a 0x9d417e80310f9e 0x24f20fac4e317b2 0x1f1c27b42c58962)) (q (w 0x16542bd82fd0fba 0x6ac2c58bd90122 0x205c03883e709c6 0x58c0fa82a485b7) (w 0x205c1f380710f5e 0x14b20fac2db02ba 0xb341cf84fd04de 0x7d440b83e700e2))) (q (q (w 0x1a82166c2a50f5e 0xb6e27e8b110a86 0x138416d8b75073d 0x1ebc0b182a5059a) (w 0x7d440b83e700e2 0x24458787e280e3 0x1c63f287db00e2 0x1902048c3dd0795)) (q (w 0x2b2096c12d026e 0x1dac353407180e2 0x2bfc3038b0104ba 0x1ba434184fd0d42) (w 0x1514162808100e2 0x2b657882c7128e 0x258c5a584fb1751 0x1514056887302ce)))) (q (q (q (w 0x2b64a38081058a 0x15ca0facae51309 0x7d2152c52b0afe 0x284440185551566) (w 0x3400580071522 0x138c03884fd0a4a 0x2e444c241f5854a 0x2a4450888030aaa)) (q (w 0x340058007158a 0xb3615284e300e2 0x6e403888b11309 0x97417fcb770522) (w 0xcbe0fa82cd0a5e 0xcfe2a183bf06c9 0xd021aac06d02ad 0x2c4416382ef02e6))) (q (q (w 0x1c4197833f0aee 0x2ddc10d826f048a 0x7d416681a70a5e 0x26120b9c2a509c2) (w 0x5cc37986f90aaa 0x1c45bb82910372 0x7d429782cd04ba 0x1dfc50e84c082e7)) (q (w 0xcbe297890f0fae 0xbfa19fc0711309 0x9741528173065e 0x7d429782cd14a2) (w 0xa440dc898482e7 0x974038877705ff 0x5cc3c388490a5e 0x2632197c1f5059a))))) (q (q (q (q (w 0x1e1c12e8a510982 0x14197828b0a5e 0xa940fa82cd02e6 0x1c44c182fe82e7) (w 0x76429288b10f32 0x15142bb82e309c6 0x17820fac2a502e6 0x1c40af833f0682)) (q (w 0x9141b788b10f32 0x1e1c0fa852f0b1e 0xb8c1638b750982 0x5cc2a28577053a) (w 0x57e05682a509c2 0x1ebc0388c450ddd 0x2ddc3d78071067a 0x57c1fd83dd061e))) (q (q (w 0x7d61928bd482e7 0x5cc1638c0310e5 0x21ec325417382be 0xa2e03886ef0dba) (w 0x150c2bb82c7188a 0x1ebc1ee807110e6 0x22ba152cb7707f6 0xfdc439836f0a86)) (q (w 0x5ce0af8173054a 0xa96243892f0db5 0x2e1a166c50d0e6d 0x293414881bb065a) (w 0x84c10c857308aa 0x1c40fa830f120e 0x2ddc3d788c5061e 0x30f20ddc29d058e)))) (q (q (q (w 0xc5c3348667064a 0x15dc1fd85610376 0x6ee23e85ed115e 0x2e1a0fac07117a9) (w 0xc94038828b067a 0x1ebc0dd8bd903ea 0xb1c1878b7707f6 0x17b44578577053a)) (q (w 0x57c056817308fa 0x5ce3bb829082bf 0x1c520ddc32b1309 0x1c3c36b83050fe2) (w 0x2b6056815f00e2 0x7d64a183870989 0x2612145cc090dd1 0x14ba17fc07116ee))) (q (q (w 0xb4052432d87f6 0x57442e407f80fe 0x1c6c0b78664865f 0x47a197c32f0c12) (w 0x29c0528141003e 0x136c2984141805a 0xdf6060814a86d7 0xe06390855f0d95)) (q (w 0x311214ec29d0c79 0x9442bd438787de 0x60452742518ae6 0x142c41b4181838a) (w 0x14c41e884c8873f 0x149426343ab8482 0xed61da83d88767 0x26121dfc5111309)))))) (q (q (q (q (q (w 0xbc440543c98a2a 0xf9e3bd86bc879b 0x2a021f6c0d10d75 0x93e1178231049e) (w 0x261219fc33b067d 0x22f4038440d8a26 0x105e1b388d2881f 0x7ea218c27d0699)) (q (w 0x1c4c4e989230742 0x208221cc6130e9a 0x5a40ac444793d2 0x3d407b85e288d3) (w 0x1b9c16886d2890f 0x1c440f8984892b 0x4ec4c4449f96ee 0x1b8a254c6cf0ce2))) (q (q (w 0x2102259c72f026e 0x2e1225fc1ab09fa 0x155400844c18ab2 0x138e22884a48993) (w 0x2bc2276c36d0e49 0xb4431a875713ee 0x13b2279c2c7059e 0xd02276c0d301ce)) (q (w 0xcdc5c144f389e6 0x13e603c83ca89ef 0x1f4a28ec18715f9 0xb3c442453d81de) (w 0x158e0c680a68a83 0x26122bec33902b1 0x97446645898992 0x19bc2d486688b23)))) (q (q (q (w 0x18b414286688b33 0x422d7c90d050b 0x17164c285c38aae 0x27dc07d45d38e36) (w 0x6e417f45e393da 0x17ae1958ac68bcf 0x18264e98af30e71 0x1cd230ac4b114f1)) (q (w 0x10f41c2461f8b12 0x1441dd83d4870b 0x178c1af83a5070a 0x169404643858006) (w 0xb7c4968b8116c2 0xe84048463b85ca 0x153e2a787808123 0x24b20e9c1d30e6d))) (q (q (w 0x23a4325463d8636 0x1a2e29c87368ca7 0x2342d4849b1725 0x18343ac84a28937) (w 0x100e46f84028d2f 0x1a6633488130119 0x1a2e046868b0db9 0x164c37388711145)) (q (w 0x1a7632c808d0b4a 0x1a6434e83bd0db9 0x2d4419a824504ee 0x169436e43bd8cb2) (w 0x309a0dec871037a 0x27a443446a7866a 0x1abe0e68acd0006 0x2bc4211884f08d9))))) (q (q (w 0x24cc1a6446d8f86 0x42c5c788508d63 0x165458980968dfb 0x230436e470196ee) (w 0x180c4ee844d02ba 0x2ab4132851f06b6 0x1b8c3808919016a 0x209406886d706d2)) (q (w 0x2ddc2ca809705d2 0x1c1621e8a8e8e03 0x25c17485451065 0x2ddc1b488250b2a) (w 0xe0f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,974962),(9,74961887142613322904313953),(11,1226679837741495613525919272475096149085470754),(21,515041091276092816812334497928),(23,65289410570967669760229511),(28,65288783368158364753363089),(43,58337054090517623562469515),(47,72846303851798961763590289),(50,544755279439118145865691332752),(51,586846450401634976841080094856),(56,1572993),(63,62870636662092568835793031),(64,1121528813870317781),(67,1040445325188653191),(68,299617459219596615550576746528),(69,7711666852854114631814),(70,869295341987176495),(71,1117024664487125199),(72,7711234477599582969870),(75,136352395354240),(86,1121528812863488078),(87,576525631073271855),(88,70376395489339),(94,100617193644201),(95,292766414190911514),(97,73751411801025943633633427),(101,7084369463005371957271),(103,117657945956491),(104,516155),(107,1012654900665982928595003260938),(111,117570471175457090184601610),(113,14362787926),(116,118477903405421912725274630),(131,869298643206905886),(137,9187347844052834156712),(150,85768014127131),(156,1278107),(157,933921),(159,576525628791570479),(160,4381515510643743258064598974210183),(163,1044953873759264896),(170,279240771163602966),(171,279240771163602958),(172,279240771163570190),(173,279240221072211982),(175,9187564034978701901902),(177,12886179873),(179,1121528813870252205),(185,105565331505198),(186,571983611228968481653965422624),(187,54408008319310178454085665),(188,85771571175457),(189,1116998272919207993),(190,13825335392),(192,1040455770481967273),(204,14362869846),(205,576525631073640510),(206,94018043199622),(207,828762946549137542),(208,124804368777350),(209,62676122460187),(210,92918531571846),(211,95117554827398),(212,99515601338502),(216,106994141388998277467815978),(218,6826119560573618430066),(220,15435948079),(221,576525630871969839),(222,136351119843371),(223,10847144907794660253702),(224,64878769872943),(229,977373488317800582),(233,4058716091813477343246),(234,977369640295653520),(235,1035923583082487942),(236,1035927981128999046),(237,1035927981531652230),(238,4239479217460481894408915371786376),(247,513463687525376014),(250,8560329705974331482318),(252,4243043903368260198426),(253,4058644027621966602257),(255,576949881743031783260824199348),(256,517946396431958042),(257,2150183021712667094620374800023562),(259,11678351531),(260,11544125578),(262,106111530057825),(263,901254202581471685000854847531),(264,98967926169768),(266,64684283645937042022654098),(271,869295894494912657),(272,972895730905047175),(273,644050482989621270),(284,7637843855460718141578),(291,819754099772031030),(292,131953610055734),(295,72540862334601025858879502),(296,75264192533143952200892568),(297,38690090632502034693357585),(298,517946946456313882),(316,9187514495932623872204),(318,1080963428250927248),(322,105563317600289),(324,851243555451494426),(325,9150512907648506642489),(326,1121523314298642585),(327,113812742193290),(328,11677450286),(329,4169459600052776476686),(332,58032498107127562383130638),(334,136904768463029),(337,7933036814229268979851),(338,702595628877996054),(342,977344347165614150),(343,1040455772025577647),(348,941318849084194848),(351,114363102232747),(354,136904701575337),(356,1080927140004159539),(358,7449927776),(365,9187564026180326891665),(383,12885868654),(386,15436726383),(387,517946946456313898),(388,32989308665882),(389,3984978655114472939567),(390,32438948806682),(395,132502694854686),(403,96768768655499),(406,1085497266461343889),(407,14362001441),(408,516143),(409,481935193411280922),(410,16712081601),(415,64878568546366),(419,1085495067438227601),(426,2287607951916737445905),(429,1121515066753458342),(430,85765866643483),(436,16174817343),(437,1085494517749383337),(438,1040449725315334286),(439,14832697501),(441,1121523315976560841),(442,127008090284233),(445,118211392749703),(446,66496823744058005826723980),(448,117659958960234),(449,6419962367698016714766),(450,41376886860342891661935221411822026891),(451,4722875442960026304529),(453,810744151738220686),(456,136903225057464),(457,3570137421548684402711922130141318),(459,941311152100073542),(460,9187564034978970435768),(461,65289669010057027776749704),(463,4169180359281546092558),(465,144294845307702643187520784326029677248518),(467,130305953980587),(469,596757225156504630374375481510),(470,4058644027621698297887),(472,1040453024387563727),(473,8892398123648451748006),(474,7674777888649905578151),(478,1085473625350774958),(479,576525630670618671),(482,316946201327634387832225923098),(484,576525630402183215),(485,495439944778072078),(486,8892199941622327533721),(487,495439394686681102),(489,1085484072322023622),(499,72543150100227312495427638),(502,12214329398),(504,69521130730605173451858054),(512,117655731068958),(513,72845935034027572639170704),(514,131955691233424),(518,576525630402322494),(519,101166680899713),(523,60148118291459210752548878),(524,9150670554527864299720),(531,869295894763380881),(535,680079280008585230),(536,72542670466868099532832912),(537,1085481322938507406),(538,531473140380483606),(539,896308694488260742),(540,72543149884016044320448543),(545,7933045819780329840787),(547,8523413676186657964167),(551,130306356682952),(554,10469744698),(564,2398355969803246813198),(566,75264524642103368145567896),(569,1121523315305160857),(570,9187541526327085113532),(571,75264524642109965081100456),(572,64986515114354248252702858),(573,50033282596890),(578,1121498023584948377),(579,8855405529915917942896),(582,16175136961),(583,4243188036150737166358),(584,436896997308817433),(585,531486884946894910),(586,1116998264596930615),(587,517963990832963654),(588,481935193277063238),(589,5050914267212775534932231086342191),(590,3210012709046467043342),(591,131954281201694),(592,576514084792107088),(593,4058499894839288782865),(594,576514084792107040),(595,576514084523606048),(596,100063209250830),(597,1121502422235349149),(599,9150620989088540393569),(600,227),(601,131948911779867),(604,136905641001160),(606,16644751479),(607,1117025214175510701),(608,576523981604479031),(612,974951),(614,1044962120431968425),(618,136347495817319),(625,4722911471757045719072),(630,69823103674365173534285847),(631,4243246592293017018410),(633,40047679114757260067908356668534423584),(635,516151),(636,4058644027621966733343),(641,119310837670039),(653,2596440617272418632826203694104608),(654,65289410557456870878118033),(655,103916131229862),(665,8892393620597372199057),(668,576525630670594095),(669,4280162589091381600311),(670,824242854582894678),(672,4353724365611158724633),(679,576527280341049406),(689,62871263855890825760309384),(690,3357663238224448061471),(691,4464643554371925901368),(702,211686776753012750),(708,70376126996542),(709,136905372303390),(710,113256879095883),(712,8892141389879100956840),(716,16107184158),(717,119309226336310),(719,828762948831158441),(720,1099008066215911581),(727,12886147105),(728,8486466158039661658246),(729,14315123789751604543522),(730,14942159955973048975366),(731,136347495440417),(732,15089887040847405711394),(733,584374197137547170308611612812),(734,508942495175229454),(735,932341341543014539),(736,3187043),(737,974935),(738,70376126865470),(739,14647165200672710262850),(741,927820694585819217),(742,1121502422705234089),(743,80273610948638),(744,14315123807345938333762),(745,963840696384225342),(746,1035908187906162790),(747,80273610948722),(748,15052993570294320398402),(749,69823362217046124644319377),(750,16443400338),(751,38690090632493787752112145),(752,126456723005504),(753,9187455941986816770182),(754,810742502202245148),(755,126456723062831),(757,12885418031),(758,1121531013564604623),(759,544988887132012576),(760,80273610948714),(761,15906513073),(762,544971292731129894),(764,72543149586752627638919200),(766,391843406298734618),(767,9187582063123053093072),(772,131955220938833),(778,127008023109798),(780,9150404786068245971006),(782,684627416971264024),(783,1035898290422153278),(788,1085473624679514269),(797,9150454357005128024236),(798,869298643475431520),(803,1117027412192166038),(809,5755816528999348428822),(811,414381198463688735),(812,1425454),(826,69517477788854081183932474),(828,819735405792378934),(829,3948017612972643278879),(831,864771402066083904),(833,927840490828922958),(834,117659959230487),(835,477896845173195353846318374943),(836,80273610948698),(837,869295341987348527),(838,80273610948704),(840,64685206127272410331078795),(842,391845605254864921),(843,430846659170278071712266633247),(844,1116998822741270558),(845,396364600662482975),(846,614076596908637058691850698783),(848,1121528812594897041),(850,14564319433),(851,1085480772847018062),(852,101167352111273),(853,116009685147786),(855,8523413693231168676015),(856,9187347846801344815276),(857,113261912383542),(858,1116992773347090489),(860,75264487744095128357609640),(864,9187564032779745624237),(867,132505379938449),(876,136353803870266),(894,4868315633421302453559258541834374),(896,824250001407983679),(897,932345739924816007),(898,1035947224662728838),(899,100617462014015),(908,14832722075),(910,537328847096122237376208683148),(913,7121235942205115662496),(932,15435972719),(940,783705507583754289),(941,1080959577744744497),(943,126457662546031),(945,14832836817),(946,113813011112078),(947,131956831797359),(948,33247747651866065744683025),(950,15435948062),(951,29319808824925078294028319),(953,52782665293851),(954,119311441690777),(956,436897547735801887),(958,292751570045681678),(961,936862535571259531),(962,9150666051479267893455),(965,977397681265098894),(966,116562259992721),(967,7121253956603356496011),(969,8523368657784717525126),(970,508942495779250208),(971,436899747295928352),(972,12886392895),(974,12214345791),(975,136354878636151),(976,16108011631),(979,680093575471693855),(980,136354878374007),(983,12886081569),(984,7637848342013284106256),(985,932354531118497878),(987,936862535705477259),(988,34156212980577554080808998),(989,128103306305670),(991,127008761110697),(993,1121530463808970936),(996,118211795427475),(997,1044962122311065775),(998,559606930624056423382736355374),(1000,103914385440826),(1002,4722659249834732945440),(1003,101167352152230),(1004,1085473625417785504),(1007,1040432681274704047),(1008,1121502422503882782),(1012,1085473625686335657),(1013,833229156942012438),(1014,869290946961080477),(1015,106114617548960),(1016,576523981604839483),(1017,1040432131183337622),(1018,1117010367546597430),(1019,1121530462063755417),(1020,1116998272918749241),(1021,824241204979908742),(1022,136347428249630),(1023,131955220668446),(1024,1121528813870252237),(1025,98967590600818),(1026,136352327721024),(1027,136351656632416),(1028,117660630048832),(1029,1085473625686343855),(1030,1040449725382910094),(1031,128101762514974),(1032,66497856833787026402869393),(1033,16644055070),(1034,16644055153),(1036,136351656714294),(1037,869293696008462448),(1038,132504104575136),(1039,16107036702),(1040,1040432130981970062),(1041,517946396499173398),(1042,1425471),(1043,648550785088839695),(1044,126457662529566),(1045,13825335326),(1046,1035913683047817277),(1047,85769557909565),(1048,114363102224523),(1049,75264635363083714307678375),(1050,517946396499173414),(1051,4058499894839288782862),(1052,75264524642109967430238414),(1055,409860003831472150),(1057,16107036775),(1059,69521130766659259036942470),(1060,15436791927),(1061,126454307012635),(1062,16644964481),(1064,8855414550312466382990),(1065,16107552879),(1066,8892375600151817486536),(1067,11677851744),(1068,1040445877024596103),(1069,1116994424628682904),(1071,7084382987553988771984),(1073,1116998267818156087),(1074,936862532081139847),(1075,4464503913093844484121),(1076,96218408665226),(1077,571996609764109536384279568406),(1080,136351119769643),(1081,132505379938511),(1082,96768767647783),(1084,96216797241383),(1086,13825359983),(1087,74962256293718159898493070),(1088,864757652734271518),(1089,136355885293748),(1091,4464643520833666670617),(1092,96768768704678),(1094,103915594293390),(1095,66497856824778177679360139),(1096,10469466139),(1097,1121514516997619865),(1098,752164363649351735),(1099,1085497268072218825),(1101,513442795260993558),(1102,33249002093520070249930790),(1103,436899197137412125),(1104,1040449725315760270),(1107,4722884455656503885871),(1108,1085485721589465289),(1110,936862535235281035),(1114,33248374904215516744073233),(1115,58031649363235488537911310),(1116,9187577558973267247304),(1117,106115020226720),(1118,106115221528736),(1119,616568195125877223662843969680),(1121,932353984919879819),(1124,1035937327380496551),(1125,576527280475324478),(1126,98968060395688),(1130,109412682498185),(1131,1121528813870252208),(1132,265729972281491478),(1133,3579078210303484485654),(1134,869298094524833945),(1135,132505983885488),(1137,8523206506205483950226),(1138,8892375597952793968813),(1139,2914864804417272758289),(1141,576527280139386935),(1142,85765933981746),(1143,391843957598109727),(1145,114363102093451),(1146,508966138500882511),(1147,8486331036855224877224),(1148,8523373161384681005198),(1149,4058720588815631785998),(1150,2914864804417272725521),(1151,391843957598208031),(1152,32341680539510592244146190),(1153,3357699264821437128733),(1154,1085494518957400233),(1157,117112015798416),(1158,105563317608481),(1161,968387729405624455),(1162,55616491349509745386070151),(1163,12215238719),(1165,130304208887976),(1166,1121528813870096557),(1168,131948845293658),(1169,16107815023),(1170,118761685926023),(1171,85768014356507),(1173,932356186828890247),(1174,98967590600800),(1177,9187347845152077373612),(1179,136903694680245),(1180,9187577545775973195927),(1181,1080977166776877137),(1183,9187527987483609186358),(1184,1121523315976364201),(1186,1040455772629557383),(1187,1121530463808970968),(1188,936862535235461255),(1189,132505111232685),(1190,131957033476281),(1191,869290946692645017),(1192,8855306450726129352848),(1193,1080992019110232231),(1195,15503769766),(1196,10201727009),(1197,1049431081818857606),(1198,1049444828667314345),(1199,1085495616254476457),(1200,1040450275608510671),(1201,1121528814205984976),(1202,1121530462130938039),(1203,4722897966455654572094),(1204,576523981403512894),(1206,3578947591070816616470),(1207,436899747497394202),(1209,1040449725382910156),(1210,114363102494918),(1211,1044962122311327951),(1212,136903627759817),(1213,869291496716894365),(1214,869295344739156113),(1215,819750800968704143),(1216,596758433233301061579059953696),(1217,1085481871218172070),(1218,70376663924798),(1220,391843406298734606),(1222,8486331036855090684078),(1223,1040449725516931207),(1224,810742502202146832),(1227,576523981604708414),(1231,118761685377159),(1233,72542670448848202592682128),(1234,869295345209041068),(1235,5312941542245918826518),(1236,52778705870870),(1237,14564352146),(1238,869298094457725081),(1239,544757697290793403921059741836),(1240,118211594018951),(1241,12885377057),(1242,1121526065158389941),(1243,436899197540114461),(1244,70427898814747242860322966),(1245,118761685942470),(1246,1085494518957547718),(1247,8892371093253386789040),(1248,106115221397649),(1249,1085473625686147217),(1250,932356186829086859),(1251,1121523315976626377),(1252,9187564043226314367183),(1253,132506990485703),(1254,132506990485680),(1255,972895730301067417),(1256,869298643206905995),(1259,127008761258150),(1260,4169243410226689130510),(1261,1040450275608019079),(1262,1121502422705299616),(1263,4058770143805837008938),(1264,515041091275998237371667669128),(1265,1121502422705299632),(1266,70126220951324129169359015),(1267,100616455241874),(1268,127008760782983),(1269,113262583201825),(1270,136903762043084),(1271,977334450822586399),(1272,131956831281248),(1273,1040450275608289415),(1274,8560329705974532849870),(1275,136903761952921),(1276,968375087236817043),(1277,1121523865061171353),(1279,9187518998982964994201),(1280,136904768413877),(1281,7674638247921580048399),(1282,1121523865061089449),(1283,1121523315305275561),(1285,1040455773166362759),(1287,1121528264047395029),(1288,1035908187906162799),(1289,932356186828841099),(1292,1085497266528428177),(1297,3357699267022003896351),(1299,1085497268072095913),(1300,1040449725315375251),(1301,1085463728873414798),(1302,1085463729074946190),(1303,119311374639250),(1304,130303940485286),(1305,8486322025257252274310),(1306,1085463728604979342),(1307,1044962122311000233),(1309,869291496448458905),(1310,869287647553724561),(1311,106115020071065),(1313,869295345544462493),(1314,1121528812259319953),(1315,531485235679338527),(1316,932341891634348177),(1317,8117414157133615882380),(1318,8597218666330316988586),(1321,869296444452053046),(1323,432388998896672800),(1324,85771571437601),(1325,72542264228618128427761696),(1327,972895730300936330),(1329,963879731866034322),(1330,98416425255046),(1331,12885770273),(1332,1040432681274695830),(1333,788210208669253766),(1334,576949579437753854169768378502),(1336,864774697849143329),(1337,6442836011),(1340,1040455773166624934),(1341,75264635363109004216041640),(1342,69823804979453883109982342),(1345,105559626563617),(1346,972895729025728659),(1347,106114483224721),(1348,1121528813870399654),(1350,113812943519882),(1351,1035947225669755014),(1352,1035926881885814886),(1353,1121528814205788361),(1354,79170139185167),(1355,113259361722383),(1356,131956832059503),(1357,508960090113040416),(1358,517963990832963606),(1359,131951865233435),(1360,6715123808968777523254),(1361,1121523315976298665),(1362,927847080649941007),(1364,4464630033127280664598),(1365,869293696008708238),(1366,7121253958802984001682),(1368,98967590600794),(1369,810744701695393960),(1370,98967590600734),(1371,819754099772031039),(1372,4243188036700425404442),(1373,8892272009660383592600),(1374,98967590600762),(1375,1491007),(1378,864790096045736000),(1379,12885426239),(1380,864749957629435968),(1382,8523413693231168536710),(1383,12416573609),(1384,121510397894802),(1385,1117025214175502509),(1386,72543150055144583219036192),(1387,74962293209700666021634215),(1388,1116976276981891161),(1390,8855364996965891448886),(1391,85768148836410),(1392,1035933476001939518),(1395,126457662529632),(1396,10470162465),(1397,1121502421899878560),(1398,83570333442072),(1399,62871780364736984255660168),(1400,1121528813870317752),(1402,9187577558973266985127),(1403,55616380669045303061651592),(1404,1049435481946030249),(1405,15435948090),(1407,1121528814205984944),(1410,936862535503962257),(1411,517963990765748250),(1412,16107036768),(1413,927794302950825999),(1414,409860555399315485),(1415,409860003831472142),(1416,1099008064873668765),(1417,1121502422369714342),(1418,1117024664621293736),(1419,932341339932188702),(1420,828762948898177171),(1421,106115221594272),(1422,106115154485408),(1424,126454307086364),(1425,15435948122),(1426,510089328794377766164209418278),(1427,648576623611994127),(1428,16443400371),(1429,70428415436174596618125454),(1430,702614320642777113),(1433,106115221553325),(1434,106115221545133),(1435,4169432588351288246319),(1436,64684320575451787437424774),(1437,864774697848881185),(1438,824254950418817166),(1439,869295894897729693),(1440,98967590625448),(1441,481939042305957930),(1442,131957301805227),(1443,3357573164031870754841),(1444,824254949143756935),(1445,124806650757288),(1446,128106460790951),(1447,74962256293718160435437736),(1448,106115154485424),(1449,7121267467952464429224),(1450,7600761199081552486428),(1451,15906463915),(1453,113262583472192),(1455,98967590600871),(1457,8486470661086043488339),(1458,106115154436265),(1459,75264635363083714307678358),(1460,8523413690482456576143),(1461,810742502202335366),(1462,13825335386),(1463,12885639201),(1464,62871780211568413543907354),(1465,9150666051479267508390),(1466,136903694655641),(1467,1572927),(1469,7121271967153038532638),(1471,127558852468911),(1473,516126),(1474,70376663924795),(1482,968374535332282392),(1485,1040432681274720431),(1487,10201063448),(1488,810742502202212376),(1489,98967590600810),(1490,116010759012502),(1491,32989308600346),(1494,270248416590946333),(1495,13825335343),(1496,869298093920878737),(1497,869298093786661009),(1499,896279553872953431),(1500,1080925489730166817),(1501,131955220668463),(1502,644064778452729887),(1503,963849490866233359),(1504,828762947891437703),(1505,9150404794861318774800),(1506,932341891634380939),(1507,1035941176878686272),(1508,136353267245134),(1509,4169446099150908809286),(1510,4722659249284775673885),(1511,828762948831117480),(1512,7121235940555579719776),(1515,69518990471412669339074625),(1517,7084207325725359611937),(1518,7748497284557959864409),(1520,66496823744058005491163275),(1522,56825306493165181198278796),(1523,4169256928722756698144),(1525,6419876808651683659807),(1526,968386083560824967),(1527,927794302950834207),(1528,62266763548140521864298527),(1529,963870381855465495),(1532,4381530368342877992106098368331910),(1533,1269895),(1534,819705163584626715),(1535,963870385950048399),(1536,66498483964537087903039633),(1539,3947895998188370518033),(1540,9150512902143969075257),(1541,103915124400186),(1542,136354877857822),(1543,1080962878159519856),(1544,3579078225698190778397),(1545,1035933474257379361),(1546,65289927079803932852248712),(1547,819754099772031095),(1548,100063545024542),(1550,126456051982451),(1551,702614872076328991),(1552,106110926061674),(1554,136351656632410),(1556,1116998823144915064),(1557,869298093987930257),(1558,131948911910955),(1559,1116991675178483841),(1560,126451824091242),(1561,16644055130),(1562,702595628877996046),(1563,869298093920813089),(1564,596758433233301061579059945504),(1565,1085497266461581488),(1567,85768417288222),(1568,432393396674625562),(1569,132504104665261),(1570,576514084792041504),(1571,83569393803297),(1572,614076596982460083579682824349),(1574,100059920646177),(1575,85772108308513),(1577,136347495161883),(1578,16644489335),(1579,864726314974961678),(1580,136903694672053),(1581,136347495817295),(1583,1121502421430018193),(1584,136353267253359),(1585,1085473625350676640),(1586,103916198355110),(1588,26296424184570101287297041),(1589,2287661995112265916430),(1590,7084198277837396107289),(1591,1085473625686122641),(1593,477431590428074006),(1595,819705165262708790),(1596,2287607951916737413137),(1597,580990743364321294),(1598,16644882551),(1599,106114483200145),(1604,1116971880411979792),(1606,127006546518185),(1607,1049439880529477801),(1608,1080990362393010288),(1609,126457662595150),(1611,1103508916796055759),(1612,1040450275608486038),(1616,1099008064873791645)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1c38acb351579 0x25c17487010386 0x16545bb882501a2 0x2e0c19b80d10d76) (w 0xa6c0e187148e03 0xba45b382c30582 0x1c0455f8825012e 0x3442ca8b7706d2)) (q (w 0xa6c59a88cc86d3 0xb0c1608b670386 0x2612380c09705d2 0x1c3c264870786d2) (w 0x1c3e38981cd0ebe 0xe5438ac95709c9 0xd6c14d85030aea 0x2d4174825f155a))) (q (q (w 0xd32398c0971626 0xba4387873118ca 0x2222387c701012e 0x20ca398cab30386) (w 0xba41a68c650b06 0x9c37e4743812e 0x29e453146fd90a2 0x42c1ca84e5099e)) (q (w 0x2d44ee835b1402 0xba45898c650fae 0x2aaa3aec4b1012e 0x1d7441982370a8a) (w 0x1d0c12f809705d2 0xf62380c7010e1e 0x21421d7c3db075e 0xba44b285750986)))) (q (q (q (w 0x20dc332470f812e 0x23e442985c5177e 0x12e2211c2910846 0x51c26e84c3075e) (w 0x2dac135870f0846 0xba4122898d03c2 0xaf401281b3012e 0x25c1748b32828f)) (q (w 0x51c01281c916d6 0x108e2c18af4857b 0xba40a3834d057a 0x22fc3874147812e) (w 0x117c38d42bd812e 0x15d4261878b0b86 0x1c6a332c2e912ca 0x151c2e1878d101a))) (q (q (w 0x142c04b89850cca 0x75c15e8739011a 0xa440468147035a 0xe7c3344147804a) (w 0x1a40d987390eb2 0x277215ec291011a 0x174a1cfc9e3012a 0x1ce4346850b01ea)) (q (w 0x8645b54547811a 0x151a2e1c97d06a6 0x940a382bd00fa 0x1f453241478522) (w 0xba43eb42bd803e 0x33c47c84e48a8f 0x15d40c6835f06c6 0xd6c14d89dd0bc6))))) (q (q (q (q (w 0x29942a381ad0a3e 0x2c4c15e80b505d2 0xba463289dc816b 0x19a432986dc857b) (w 0x23415e815d0316 0x1f5a15ec09701a6 0x25c17489e304fa 0x31941488147057a)) (q (w 0x51e0a3809705d2 0x8ae1158827049d 0x8ac30184a30cb9 0x93e10c88cc8457) (w 0x9f61a981e11345 0x93a15ec08d1139 0x27741a9897d052e 0x9ac466424f85d2))) (q (q (w 0xc7c46644a383c2 0x132434545d38582 0xd342e981c90e6a 0x51c16082c30946) (w 0xa44046809705d2 0x278c12282bc8947 0xb0c0d984a3052e 0x25c17481470582)) (q (w 0x23439c850b0dba 0x142c33486970522 0x51c16181b30e72 0xa44046809705d2) (w 0x1c04148808d0e16 0x170c4ee414786d2 0x16a438542bd963a 0xba415e44a38e26)))) (q (q (q (w 0x109405580cc857b 0x151418d89370552 0x9c41358b6a8157 0x67c03e8384819b) (w 0x1c6a154c2e90272 0x192c334862d0d2a 0xaa407a849b0dba 0xa441038a05089a)) (q (w 0x2dac0e181c903ce 0x2ac066834d063e 0x128c4e082bd031a 0xba458982c1004a) (w 0xb0a055c14706d2 0x21641ec84c3016a 0x51c42682e90e16 0x130c1bc8b38816b))) (q (q (w 0x16a4389885907b2 0xe5404d84e5016a 0x28045a88937073e 0x6341748297050e) (w 0x51c42680ab049e 0xc7c13589e28137 0x2d404d88cc816b 0x26e0a3884d0156)) (q (w 0xa043718a9f0611 0xc3c055824f0316 0xba404d8271069a 0x19a2066c147109a) (w 0x16a436e864b175a 0x9c41a6830f019a 0xa04127818b0136 0x51c42682e90156)))))) (q (q (q (q (q (w 0x724211834c8137 0x2ae17282c303c2 0xd34502832103a9 0x70c0f081e704fa) (w 0x1f5c05582e50136 0x51c42682e5035a 0x33642681468157 0x1bf453c82350429)) (q (w 0xe540858b1909ca 0x2d4449b8b671066 0x254458e85451402 0xa42085c4b105d2) (w 0x8aa0e1c61306aa 0x2dac18f89e3048a 0x1f5c47b81b303a2 0xda417489510522))) (q (q (w 0x334055809b0b26 0x140c38a4147828e 0x24dc5b38833072a 0x2cd434185451402) (w 0x42c3eb41c985d2 0x2f3a085c2e9039a 0x2cd40e4810b0d72 0xba4055809b028e)) (q (w 0x23244a4409b819a 0x12242c740ab83ae 0x1c9a066c46f1106 0x42e30b863718d2) (w 0x18b43068c690e35 0x163c64b810b0b4a 0x3341b783210522 0x18ec27e84bf139a)))) (q (q (q (w 0xc844d68097069a 0xcd434c818b02ba 0x1a7449640cd8522 0xef4066824504da) (w 0x1a640c583210fd2 0x185a066c291066a 0xd3a085c60d0b4a 0xc84066881d0c76)) (q (w 0x2c7461740cd866a 0x51e19a8c63103a 0x204a0e4c33510e1 0x9dc30b81d58ed2) (w 0x164c614834d048a 0x75e19a80970b4a 0x8560d68c8f0919 0xa442d281c903ae))) (q (q (w 0x72619a863b012e 0x1fa41878b0d0e51 0x18320ebc09b0dba 0x2d44122827703aa) (w 0x72432581d7125a 0xda406685930522 0x26c19a8097037a 0x252c1738aba8393)) (q (w 0x51c0e48c4304da 0xcd404b8369019a 0x1a9c04640cd8136 0xda414880cd0e16) (w 0xcd404b40cd8136 0x9020e4c09b0d4e 0x252c0e684b116d2 0xba41728ab3097e))))) (q (q (q (q (w 0x2d4a0eac26705be 0x20c1ec41d7966a 0x99c0ea81d68457 0x6b40d5873083ab) (w 0x3340e4826703aa 0x62c218409b8136 0x33616f83191486 0x7261e189ed02bd)) (q (w 0x30b20eac4510acd 0x71c05541d7849a 0x9c417b834a849f 0x197c0b0860484e3) (w 0x1c20b0c1790c86 0xcd40564179841a 0x8363538070815b 0xeb2138c18d04e1))) (q (q (w 0x9d402f427d8a2e 0xa062d4838680bf 0x31aa14bc2e90c75 0x142414942a981a2) (w 0x51e0a380708527 0x2fb2009c5a50025 0xcac3dc42bd86be 0x94e2d382528583)) (q (w 0x269a116c3390459 0x2b1c57042df8672 0xb9e19b815485cb 0x31e2184c0d11201) (w 0x65c101432b8672 0x5060c38140832f 0x2c92101c55b0819 0x16ac0ba43378bd6)))) (q (q (q (w 0xce62d6851a82eb 0xf121aac1ab0725 0x9c38243858b26 0x4e2b08012870f) (w 0x153a160c50b0581 0x1c417243938b46 0xe7e17186b885cb 0xd5219bc50b066d)) (q (w 0xbc4003435584b6 0x220432d43ad85ee 0xc47c8a5e877b 0x29f453c89e906f2) (w 0x1d9422783d6878b 0x9dc45a860c881b 0x196404d8b51048a 0x310c10a892c8847))) (q (q (w 0x12ec27c880e842b 0xd244a584bf07ba 0x6f42118215052e 0x12342ca85930cb2) (w 0x1cdc2c6884d028e 0x26c1e180970b4a 0xc9c505808a842b 0x2b4c0e686af0482)) (q (w 0x99c5a887311296 0x51c25882150117 0x26c1e18097109a 0x249c0ab42158e7a) (w 0x23ec30b818b0ce6 0x16940ae85950b26 0x1e433942978742 0xa4214bc5a5052e))))))) (q (q (q (q (q (q (w 0x308437382970116 0x12c410a85a50e66 0x165440a884d028e 0x22e04d83c3012e) (w 0x57433480790551 0x334325809b163a 0x51e27f852e812f 0x23da10ac0db0c55)) (q (w 0xba42cf4297966a 0x2f3c1a4c1ad0116 0x22a211c353163a 0x140c4ab41138226) (w 0x2c741a481128863 0x1b741548668889f 0x113a237c15d0b52 0x11bc207c353081e))) (q (q (w 0x103a227c08b05d2 0xa42237c08b05d2 0x26c59a80b5152a 0x44a24dc08b05d2) (w 0x9944d244a396ca 0x1bc356860d09f3 0x126c334809b00f2 0xba421144ff8b2a)) (q (w 0x16a427f44238116 0x1bc337444f889e 0x13e414844ff8136 0x184c05a866f00f2) (w 0x1654045809b09fe 0xba459a84a2816b 0x151c04544a38116 0x574154866e89f3)))) (q (q (q (w 0x2d622786e3016a 0x164c12282590705 0x2d420743838b2a 0x254205ac08b05d2) (w 0x22c17485451066 0x7841c18112881f 0x19a41a6806f0707 0x270420783210c1a)) (q (w 0xba404d85a90c96 0x113e0d980b50116 0x103c19083830699 0x62c337861300de) (w 0x6cc237844f0ca2 0x2d404582e90136 0xba40d787d68707 0x2a6c328440f8116))) (q (q (w 0x24dc066844d0c96 0x2d4174809b09f2 0xe0c207842302ba 0x10c41cf40b58116) (w 0x26c1e181ad126e 0x33604582e90586 0x2d61c180b50946 0xd241cf82970225)) (q (w 0x44a14bc08b05d2 0x33659a81cd019a 0x1b7439a80d10b11 0x2a6405a8659011a) (w 0x278c18f8113191a 0x26c1e1808b16a2 0x33204dcb510946 0xa5c1a4808b05d2))))) (q (q (q (q (w 0x25c36e40cd8136 0x2d40668659011a 0x6cc24d89d8812f 0x34404b811309f2) (w 0x196404687390dba 0x91405a8349019a 0x4dc394408d8136 0xf0c2c681fa812f)) (q (w 0x22c19a808c8137 0x19a404d860c8117 0x1b72046c7370e16 0x3d40d3409b9676) (w 0x2cb431640b581ee 0xfc0a940cd989e 0x1fb2089c13d0272 0x4dc36b41398312))) (q (q (w 0xcca14bc6630e12 0x159437142e9826e 0x24321c1c72f0693 0xa12207c15d15d6) (w 0xa160ae840f15d6 0x58a207c0450279 0x1bea211c15d029e 0xef433944318b6e)) (q (w 0x113e24a86ba877b 0x1b3437b82d10ea9 0x1ca40e9870a88df 0x2ddc0458abe83a7) (w 0x1aec2ae86de892b 0x128e06c88da8937 0x305227cc0ed15ed 0x2c2c33444ff8eea)))) (q (q (q (w 0x44e089814c8a37 0x2ba22a3c2630b21 0x16264ac854f947e 0x163637b85070de5) (w 0x1086210876310a9 0x6660cc808b01c5 0x164637b83e30dd1 0xb7630d82dd0ce5)) (q (w 0xdc443987831151 0x167e2ff858e86e3 0x161429545a389f6 0x9944a78ab28b4f) (w 0x16ae5d8831b0fde 0x1b822d6c3090cd9 0x1b922dbc6e30a0a 0xa7c08f45c381a2))) (q (q (w 0x4b436d45d3824a 0xc54374412d86ba 0x2ff4361435d8c8a 0x2d5424185ca8bc7) (w 0x235a2e5c4a5094e 0x1b7a2f5caff0772 0x1b12256c6e1095a 0x2d6c4c245ff9882)) (q (w 0x2bfc0f084768c77 0x7cc4ad46539512 0x1a2e1778bc08ccb 0x90215cc4510571) (w 0xf0c383469595ae 0x1bd234bc08b00e2 0x22c2d746998a0a 0x1a9e09b847a8d3b)))))) (q (q (q (q (q (w 0x1c0a2f7c4510bdd 0x10a41b246ad8006 0x27dc09183910aee 0xbbc07780ab075e) (w 0x71c0e880210d5a 0x86345801b0052 0x2d22014c4b11289 0x212434b4123800a)) (q (w 0x74600f8864838f 0xa417680ab13cd 0x2ae0e886ad000a 0x744055824f0585) (w 0x882055c6ad0052 0x74605583f313da 0x66422983c90c5d 0x93c1e48734849f))) (q (q (w 0x1c41e183691092 0x156c1e4424f8116 0x129c1e183690e6a 0x84148869d049e) (w 0xf740e881990d5a 0x1c41e183690156 0xdea010c0290116 0x89c3b381c701ee)) (q (w 0x26aa010c0290042 0x841484029800a 0x861e183690d5a 0x3082055c24d166d) (w 0x1420e3c0710b4a 0x23cc1d280551062 0x2240dd405180fa 0x131c0f88b7280ab)))) (q (q (q (w 0x79400981d88113 0x95c37a401b8036 0x2d2c54441bb8c22 0x279426341d196be) (w 0x93e2ac801083cb 0x25dc53c85290769 0x94489437b86f2 0xe4653c8a7d12fe)) (q (w 0xed61bc83af06c9 0x2b34002802713cd 0x29321e4c4b112ae 0x8e2109c213123a) (w 0x261211cca7906f2 0x114e2e1801102f2 0x1d3a345c1eb06a5 0x462e18011077e))) (q (q (w 0x1ada0bcc1790e75 0x177a008c1790022 0x117419c41838306 0x71413183aa88bb) (w 0x97440143ab89b6 0x21f428287530756 0xeae00884b10e9e 0x19c22efc0690551)) (q (w 0x1a5e2e1806902ae 0x1a5c2e184ed02a9 0x9040e686cf0ce2 0x4443e87490d2e) (w 0xdbc2a4858e89db 0x1b3a1fbc3f710e6 0xfdc43e44f389e6 0x98c12e88030a4e))))) (q (q (q (q (w 0x30e436743f78022 0x151414d8b9b0eae 0x170c2c787490542 0x225c3a4429b8022) (w 0x99c37c829b06de 0x44131825d1006 0x1d243e584f28537 0xa6c29284fb0962)) (q (w 0x99c37c882f07ee 0x2e9c18784ed048a 0x2c605880110b86 0x2c214dc1ab15f1) (w 0xbac0da40b182f2 0x39c31a86cf14d2 0x5e600880d301b6 0x6d60b384d703e9))) (q (q (w 0xa3a175c2950fe5 0x12a21fbc3db009e 0x13b6008823f00d2 0xf62279c189129d) (w 0x149e2988241169a 0x4ec37281a30161 0x1d3c28287530ce2 0x1c92058c1f708a6)) (q (w 0x68e43987c909da 0x68c25489bf0e49 0x1a436781ef0c6a 0x21c5e285d7047e) (w 0x1d24008823b039a 0x21f43a785050ea6 0x226a043c0b108a6 0x6bc0bc86e50276)))) (q (q (q (w 0x1d2433880870756 0xabc1bd40b188a6 0x1d4c058872506f2 0x1d3c43e87490a0a) (w 0x4422980870962 0x21e0f684cc8023 0x2712008c0110e75 0xa92058cbc5009e)) (q (w 0xf44297413b81b2 0x1f7c0e68089055e 0x12c456380710c76 0xf3a0bcc08b0d46) (w 0xd9c37a86e91592 0x68e04586a3055e 0x5e42b0819b0f99 0x12ec56380710556))) (q (q (w 0x5e604584b10dea 0x165c4048a790345 0x1a411a8a3102f2 0x22c35184b1039a) (w 0x734281835a82f3 0x265c375419b855e 0x1f34282819b14f2 0x2b1c03882ab0ac2)) (q (w 0x12c400886f50976 0x66e04586a3039a 0x201429483d70c75 0x13c4f3819b16e6) (w 0x90443482110012 0x2b1c03887bf02f2 0x1a8c25887cb039a 0x20c63641798116)))))))) (q (q (q (q (q (q (q (w 0x3cc4ac419b82b2 0x1ba4566865f11fa 0x111c4108ac7010a 0x2dcc134860501a6) (w 0x5e411d84b10302 0x68e04586a3039a 0x3ac37588b70c49 0x2b140d181a901ea)) (q (w 0x2dcc134825d0c0a 0x6040e6823b158e 0x208403484b1088e 0x68e04586a302f2) (w 0x2b34312819b0cbd 0x22c56380f501d6 0x3ae0698069039a 0x1ec37482930c09))) (q (q (w 0x1f34075867f010a 0x12ec15581a30ac2 0x12c422382af06ce 0x1a8c0bc882100d2) (w 0x127437540eb8116 0xa4c3748a790cbe 0x22430282ef0c4a 0x2b142a3825b0dee)) (q (w 0x3ac53487f3052a 0x208411d818100d2 0x12c4157836702f2 0x22c35181cd158e) (w 0x3ae46580108113 0x18c207ac36106e1 0x2e7c4c241798a0a 0x11fc24085d08303)))) (q (q (q (w 0x68e623862c8337 0x16a431b83350c65 0x317c5d041ef8b4a 0xa4e627862c846b) (w 0x317c63f84ab1741 0x18b40f78180852b 0xa4c14a86370aa6 0x1894045862102ba)) (q (w 0x1bc35f41818346 0x1bc38b42938c02 0x55c331406f8c2e 0x16a4362429586d2) (w 0x7bc31643718d9a 0x185c0b7873c83df 0x16a439443ab8ce6 0xb1c47f43cf8e5e))) (q (q (w 0x30b42d48a72888f 0x6f632c81bd066a 0x16a430b83350c25 0x1964195860d0b4a) (w 0x1cdc2d481c68657 0x89c0de8070838f 0x7be0f78070837b 0x30d2229c24518f5)) (q (w 0x2ca4222449d8b2a 0x1b742d286e68953 0x1276574849c899b 0x6ac6218c491039) (w 0x13b619a808b035e 0x28fc0f780d90655 0x30ba195c0710b12 0xc84276832b12be))))) (q (q (q (q (w 0x22c40c848d093a 0x1b403883351026 0xcd440982270216 0x4ec0f7406d80e2) (w 0x270c0ae818d0316 0x22c40c85950636 0x1c419a806d1026 0x15f403480668217)) (q (w 0x27040f7815d01b2 0x7cc038821f06a6 0x13f40858c2f03e2 0x9dc1a3832d07f6) (w 0xcd440c881300da 0x19e10680710116 0x13c2036c0791025 0xe84619410b8b26))) (q (q (w 0x71c03381bd0216 0x114a085c071066a 0xcd4033806d037a 0x244619413b80e2) (w 0xcd403685930a5e 0x42c27a813b00e2 0x1232033c067038e 0x1b6038827312ba)) (q (w 0x24637185a90db9 0x42e32885a90c95 0x4ee60785a91259 0x2441e781370b31) (w 0x244141830d00ce 0x62e0338011037a 0x1c4045806706e1 0x160c2ba40678316)))) (q (q (q (w 0xbe4179813a8317 0x2d1c40941bd80e2 0x22c40c83cd03de 0x30cc266835102ba) (w 0x19c148884d04ce 0x163a0e3c0710b2a 0x38c3238c990806 0x46440988910bfa)) (q (w 0xc0c2768109031a 0x139c26681c71566 0x14b429789cd00da 0x574405808b1032) (w 0xa44426826706a2 0x1b6038859500ce 0x133451888950021 0x99c163808b1032))) (q (q (w 0xa44038806d1016 0x1b6426859500ce 0x7ba0e3c2f3126d 0x2441328589168e) (w 0xa4412c85cd0276 0xcd41b8859500ce 0x7c6038808b00da 0x237407189030215)) (q (w 0x16240e381f108ce 0x99409d8371037a 0xa442e6808b04b2 0x1b419a859500ce) (w 0x2d1c048406780e2 0x1c4045833506e2 0x1b41a682fb03de 0x1c4033835102ba)))))) (q (q (q (q (q (w 0x1c40368335079e 0x1c403683350b32 0x1b629d80e280cf 0x23b2085c5fd01c5) (w 0xc8418780110506 0xdc2033c07100ce 0x1c40458819066a 0xcd4048406780ce)) (q (w 0x19c266807100ce 0x2c52038c98500cf 0x24626283d90a52 0x32a09dc067027d) (w 0x2ad2065c0dd0346 0x142429040dd8d0e 0x5a42fb413f80ce 0x5b430d41a38bf6))) (q (q (w 0x1920b6c1a302fe 0x19c2604065818e 0x68e0338b8482ff 0x23aa0dec0670e0d) (w 0x19c1a041c780ce 0x7c603384a683df 0x15a20f9c0670949 0x19c622420d80ce)) (q (w 0xcae03384a0843f 0x1f5219ec0670679 0x19c4b3434180ce 0xd4603388ca868f) (w 0x25a21b8c0670fe1 0x19c29c43cf80ce 0x114e03388a68807 0x265a24ec067095d)))) (q (q (q (w 0x19c5e644a180ce 0x80e0338202894b 0x1712253c06709c5 0x19c30f44af80ce) (w 0x133603385ca8983 0x60a271c0670c31 0x19c057418380ce 0xefe03383be815f)) (q (w 0x3aa02ac06700a9 0x2f0c302406780ce 0x1cb40fe82c081d7 0x12a2160c6db0e5e) (w 0x1fdc44980f308ce 0x155403844a985de 0xca61948ac689cf 0x1c2278c30500e1))) (q (q (w 0x156403845218652 0x151e60e80708a73 0x1c22a4c55d00e1 0x1586194855d8a1e) (w 0x15a649184d70609 0x2a2c1c79900e1 0x87a130c26104b6 0x143c370459387ba)) (q (w 0x1c22ccc6d70b2b 0x12c44745a598aa 0x31544f689468b53 0x170e45086bf068e) (w 0x90435f85f30545 0x170c60e81d9068e 0x7663658003035a 0x1054215859b0941))))) (q (q (q (q (w 0x1b0c06881d901c6 0xf220ecc0090d76 0xc140de42a3839a 0x13bc39543c99926) (w 0xc140fb84f513be 0x68c37043c98792 0xf2618283c91862 0x80637081f70401)) (q (w 0x246c292835b169d 0x1efc12089e7087a 0x12c40e687cb055e 0x85c10380470012) (w 0x10ac10086ca8857 0x1b841e4866d026e 0x1b8409b820089df 0xf2427782a30d96))) (q (q (w 0x1cb43368217040e 0xa2a100c2170412 0x13dc1a342a38aba 0x13be36b86db0d76) (w 0xa7c1b2883503b1 0x123440584d9058e 0x81c02383c9074e 0x15fc2c28587042e)) (q (w 0xd1c37441d989f6 0x13bc06881d90dda 0x2410081b311c6 0x81c11383c90112) (w 0xecc51841d9842e 0xece62a855c874f 0x20d2064c0c902a1 0xece1d986bf1812)))) (q (q (q (w 0xd1e36b83470db5 0x31540ec879d0766 0xe9c0e681b30402 0xf2410b82070962) (w 0x251c4f681f483b3 0x8cc0ec84d711ae 0xf2425884fb074e 0x7662bf8217040e)) (q (w 0x133630484cd0119 0x72c2d480a102c6 0x1214499829f089a 0x10400185750ae6) (w 0x248c2bf8587008e 0xf242588aa31236 0x161410b82070466 0x2860ec8b450772))) (q (q (w 0x72e35f8aa1127d 0x26ec225846701f1 0x104c00180a1169a 0x240ec8b4506c6) (w 0x85c10383c9039a 0x128435887988143 0x73411980a10332 0x161c10b82070792)) (q (w 0xd1a050c1d91246 0x12540e5855902fe 0x2842638acd0856 0xf2425d84b109ea) (w 0x76449180030402 0x72e24a85a48143 0x248c050887f039a 0x11c1e484b103b2))))))) (q (q (q (q (q (q (w 0x1692050c217040e 0x12341a689231266 0x131c11987cb0b0e 0x85c10383c90962) (w 0xd1c1d98b5a83b3 0x13321a3cc550b4a 0xee44f084231246 0x27d446a89ed09f6)) (q (w 0xd1c2b98485089a 0x104100829f0b52 0x13142bf8585008e 0x2447181b3146e) (w 0x131c119849503b2 0x161c25883c90f96 0x13440258217040e 0x15d41a342338142))) (q (q (w 0x6cc24a81d90466 0x28426887cb098e 0x12c410b82070afe 0x1c2050c2010792) (w 0x144414841d9975e 0x28410442018b3a 0x93c03840a1842e 0x28605080108467)) (q (w 0xa7e06987f317e5 0x1bb43618315060d 0x1952183c6db0c92 0xd1e373873d113e) (w 0x7e21d9c483094d 0x1bbc36281f9825e 0x17d21d9c3b30dba 0x190431f86430506)))) (q (q (q (w 0xd1e20583470766 0xc1c1a382ad0159 0x238c0cc80c902c2 0xf0c0fb88a1039a) (w 0x242c285870022 0xfec20680410096 0x2d5c02383db06ce 0xc9c0d98523091a)) (q (w 0x82405088310be6 0x2fa156c217040e 0xf3c32640bf825e 0x2fc57d412f8c9e) (w 0x2fe172812f00e2 0x1b22097c2b50d95 0x34c09783cf056a 0x107c063844502f6))) (q (q (w 0x3240a88731084a 0xf3c3d940c998fa 0x31f406480bf0e5a 0xab42d8842d0392) (w 0x17cc24683270366 0x20c41ed840d0a46 0xc0258041008e 0x13ec104820716ae)) (q (w 0x7dc00885870b0a 0x2841e18369042e 0x2d141dc82be808f 0x11e10b80a1008e) (w 0x3072050c9210e59 0x2fe0088c7d0952 0x326525813d029d 0x73437682c10cb1))))) (q (q (q (q (w 0x1cca097c1b30116 0x1b6c06880a100ce 0x53e0f6829a827b 0x1b6c06880a10465) (w 0x81e538872882f7 0x42104c1ad073d 0x85e36d80a106e2 0x2a1214dc1a30db5)) (q (w 0xc9c23c8689016a 0x9145f342ad8476 0x253436d80d1055a 0xa6c2ab819906fe) (w 0x2ac41778207098e 0xb1c3df813d05c6 0x5ec361808b0dda 0x12c4267872f0142))) (q (q (w 0xa6e10b872b0022 0xa6c156c7950cb1 0x81c16386ed0e5e 0x5ec361808b05de) (w 0x5ec361812f027a 0x1b0a103c2170e56 0x85c395817b025e 0x10f42578198825f)) (q (w 0x133c16187d706b6 0x85c3958207025e 0x34409e817b0d86 0x4be25886db0142) (w 0x11342588bb7099d 0x4f6008812f0332 0x53e1ca814f09c9 0x102c2ab84ad0a6d)))) (q (q (q (w 0x442ab853f0346 0x81e3d0807082f7 0x6b43eb891700e1 0x15d41ca814f09ca) (w 0x4bc09e87a102f6 0x4f600881990aae 0x131c3d084a10331 0x44258813d129a)) (q (w 0x34433a836882f7 0x4f44a684c702f6 0x4bc00884b10332 0x1404588413d889a) (w 0x442aa820682f7 0x5ec5eb4217892a 0x307410482ed1522 0x85c39a836500e2))) (q (q (w 0x118c226812f0022 0x12542b787a108be 0x30740d14217827a 0xdc436f86f30116) (w 0xa6e00887a1042e 0xbcc56f817b1579 0x1b4c1b281f305f2 0x118c226829b0dba)) (q (w 0x4f410b856f08be 0x5ac4964217825e 0xbe417987e11742 0x5742d78959150e) (w 0x85e09e8467042e 0x7ce36e845503e5 0x29ea14dc2090fad 0x160a0d6c1ad0a8a)))))) (q (q (q (q (q (w 0x85c14d8c1d0f42 0x307410342b58022 0x173455b42078022 0x245c0a78b350316) (w 0xa6c0d682b5040e 0x53e09e8463042e 0xda43718a9b0db9 0x2a6c36b40d181a2)) (q (w 0x2b520c5c6e30dba 0x1b120d6c9230466 0x3440c581ad02fe 0x24b2068c0111246) (w 0xc6c18f832102ee 0x346068815d069e 0x1e6449185390d89 0x248c11941778022))) (q (q (w 0x16bc0bb8ad50f32 0x253428182c301a2 0x131c2678a7909be 0x113409e8467029e) (w 0x59433640d18962 0x166c038413d8c9e 0x5de4298070829f 0x16920bfc3ed029d)) (q (w 0x166c257418b8b36 0x125403841ad81c6 0x45e08b809e840f 0xc841a78c7f14a5) (w 0x1af431f86210c02 0x31340b2816b02de 0x85e0ae865b0d8a 0x30aa14dc3090d95)))) (q (q (q (w 0x68c35d42b584d6 0x6f61e181bc857f 0xb0626884d707cd 0x1662161c3ff0a65) (w 0xcb40388b6d0a76 0x49c00c803504de 0xc0419480e30242 0x660d582ab035e)) (q (w 0x6404d80cb1045 0x6615580e302ba 0x1c641e98baf0941 0x5840b9858f0292) (w 0x9bc12e82190436 0x38c27e89cd1396 0x152c1b0815d103a 0x6bc155801906c2))) (q (q (w 0x2074194824f09fa 0x6e4038401982ba 0x26e13787ae806b 0x207427e80cb939a) (w 0xff450c421982ba 0x152c1b28b1102c2 0x57440e84fd035e 0xc0658881628437)) (q (w 0x6410c821b0852 0x660ae881d09fa 0xc020ecc1d902e5 0x14fc0ae881d09fa) (w 0x207427e80cb0032 0x169c2c7401982ba 0x2c441928395071e 0x32e0d7888309fa))))) (q (q (q (q (w 0x32c0ae881d02c5 0xc940b140198032 0x6600c80108433 0x58a10cc31f0431) (w 0x10a464b890b1022 0x5740d7858f1106 0xc0424481628603 0x252c4e684bf0436)) (q (w 0x207404dc4fd0136 0x660ae80190432 0x6c210dc51500e1 0x80c2e08a9d0742) (w 0x16cc5ad86f503ee 0x89414586f10cfa 0x39c16982cb08a2 0x16c137832d02e2))) (q (q (w 0x1ebc1de84311506 0xca427e820b02c6 0x643fc809b01c6 0x864155815d103a) (w 0x2bfc18285208033 0xcd40b0826f065a 0x26e27e824f0032 0x13f416d84e10585)) (q (w 0xcd404d87af0363 0x9740ec40198032 0x15ac2cf88e510e6 0xcd4194824f0556) (w 0x26e27e858f0a86 0x6ac57f825d08ed 0x2b41e184f103b3 0x93c15584b10136)))) (q (q (q (w 0xc9427e83350652 0x2b41e184f08137 0x80c2c089468407 0x26c19a8329049e) (w 0xdbc54984f08407 0x26c101876302ce 0x93c27e83350652 0x26f2065c0cb0137)) (q (w 0x13f4258836f1396 0x2d6c16888228407 0x82e06989610a42 0x1b8436b83971301) (w 0xaac10586d3089e 0x1c2105c9610652 0x11144b0820b16da 0x1b642b3420b8652))) (q (q (w 0xaac29d844f0dba 0x26c29f84ed049e 0x13f419282030b1e 0x7543944219885a) (w 0x93c10c86ed05a2 0x80c2c7853f09da 0x82a0eac4fd064a 0x754071844106ce)) (q (w 0x13b400c824f0556 0x6bc2a5841d0196 0xc94101858f0136 0x318403841d589fa) (w 0x1b9c036832912c2 0x152c20e81d50e66 0xaac101858f0a7e 0x13b427e824f035e))))))))) (q (q (q (q (q (q (q (q (w 0x1b6065809b064a 0x1b4569803502e5 0x93c15584ed0652 0x163a036c0110136) (w 0x6bc2a5836511be 0x2ae204dc4fd139a 0xaac44885ff0bfa 0x1b74608865c8197)) (q (w 0xaac07186410db6 0x17fc2fe8c3e83ab 0x38c0ea88910196 0x106c04d40cb8556) (w 0x32c32384450b1e 0x310c18181190212 0xc7c136881d0022 0x6ac0d782ab066a))) (q (q (w 0x26e036801909fa 0x6cc47788350cb9 0x46620181728213 0x193c37a84a50dc1) (w 0x6be268820c8357 0x6427e85930a5d 0x75636e806d08aa 0x75412e820100e1)) (q (w 0x75604d8329049e 0x1484287835d0679 0x2d6c0d142038652 0x82c15182028417) (w 0x1b400c824f0556 0x80e0ea809b0652 0xaac105c25d0231 0x89411c80ca841b)))) (q (q (q (w 0x2f12031c4b100c6 0xa2403140cb840a 0x224420181730196 0x14bc101832d07e6) (w 0xaac0ea820d097e 0x1b400c824f09fa 0x6aa031c0110136 0x1b400c806310c6)) (q (w 0x7e437040198136 0x1b4396864f0dea 0x2b2031c0110136 0x93c109856108ea) (w 0x18c15580190136 0x46427e852d0a5e 0x18c155809b049e 0xaac04d824f0416))) (q (q (w 0x2bec038406380c6 0x12c400c81d900c6 0xca412784fd0556 0x304c39a40198136) (w 0x30ea036c33b00c7 0x123c395409b89f6 0x1c7c06d8011089a 0x18bc335809b13da)) (q (w 0xc1404d873513ee 0x32e3a2850f015a 0x36e2c7830f0681 0x36c23e87970e69) (w 0x1b2450085250dbe 0x143c056844d059e 0x2a442a2824500da 0x1bcc065825d04c6))))) (q (q (q (q (w 0x1d1410087a1066a 0x914036859d03de 0x1e8419a86f30196 0x19341918ca080db) (w 0x1cd427d872b136e 0x1b4317846b13ee 0x98c12e8a910a8a 0x2b4379844d0196)) (q (w 0x80428787a1066a 0x16243d7406d8e8a 0x36e54e80108197 0x4661d6802d024d) (w 0x5ce17882f70015 0x3e346816f001d 0x85c0d5c4f70a71 0x7664a78ab483ab))) (q (q (w 0x85c0fcc4f70465 0x82e05787388407 0x2ba106cc4f0cd1 0x166c2a342138ab2) (w 0x8961ee81f08433 0x155c62a89ed01c5 0xcc40a7417f82fe 0x8ce34f80e30aae)) (q (w 0x1b3427d89630431 0xf740bf86c507c6 0x53c1e28c1c8433 0x245c0bf83630962) (w 0x245c0c582190d7e 0x85c22681f10466 0x9a42f5414f8d8a 0xfb40d6418b94b6)))) (q (q (q (w 0x1afc0c58292835b 0xd8c10b806911f2 0x1aec0d681a3183a 0x166c362817f0cb6) (w 0x85c587814f089a 0x53e36186bb0cb6 0x1aec0a78c550345 0x1424366414f8b36)) (q (w 0x314191814882ff 0x10602082050016 0x2bc44a382a103a1 0x1c20c5c26304ba) (w 0x5e431941ad8a0a 0x8662aa821a82f3 0x86e16884510671 0x1a3207bc0f70245))) (q (q (w 0x1ebc03e812397b6 0xa4410c80108467 0x2c5c33583c306d2 0x2dc20a4219816e) (w 0x6cc4ec866e8473 0xf0c1b48a791392 0x2e540c186730962 0x197c12582190472)) (q (w 0x2c5c14885fb0116 0x1a41e18369016e 0x86627380108307 0x19cc131c9390c29) (w 0x9be2aa854d0cd6 0x1172131c2631171 0x19bc131867305ba 0x2e5432f83c306d2)))))) (q (q (q (q (q (w 0x3cc04585af0cd2 0xd84008841d04de 0x87a137c2390876 0xf740a586390906) (w 0xf6c1ec8043009a 0x173c21f81830326 0x19a405b843b0442 0x107c079808b0b5e)) (q (w 0x60e11c86670836 0x10fc0c183fb1159 0x8e421d82210b9e 0x2dc209826f016e) (w 0x19fc234861c8307 0xda41ed806900fa 0x22c05b80d30786 0x9be079843b0442))) (q (q (w 0x69405a827f0475 0x2dc04286ab033a 0x67621d82210116 0x67414887af0af9) (w 0x34c1e1836907a6 0x1a40c1826f0116 0x5740a58160833b 0xda4022803d02b2)) (q (w 0x9bc04580d30786 0x106c20f80690306 0x5b43be403d833a 0x34c034803d0cfe) (w 0x10ec110808b016e 0xf6c0c1826f01e6 0x22c3d782de807b 0x1caa0b0c0d30306)))) (q (q (q (w 0x5b61e183690432 0x20fc17f84c90dbd 0x20840b6808b0f5e 0x10ec1108a6b009e) (w 0xda40b08291016e 0xf0c0698183007a 0x676166873482db 0x5b43d08399093a)) (q (w 0x13c12188210576 0xebc0b0829114d6 0x88401e83c306d2 0x19fa0b0c0b70876) (w 0x58403480490efa 0x22c05b80d30f5e 0xf421d82210306 0x5b62aa80ae82c3))) (q (q (w 0xfec1488011090e 0xf0c1b483d914d6 0x10ec11087930baa 0x18740b48223016e) (w 0x22c05b80d30cfe 0x3cc21d82210306 0x5b436f416982c2 0x31f4105416d8dc6)) (q (w 0xa4420e88b9093a 0x1e341fd83f90c2a 0xf0c1b483d90486 0x1f415d843b0442) (w 0x5a4027816902c2 0x20fc36f4169807a 0x1d9c03885550e56 0xf0c1b482430c2a))))) (q (q (q (q (w 0x1302105c01101a6 0x1e844a98579093a 0x86413187848433 0x8841e183690416) (w 0x16bc258841d0876 0xf643c683fb07f2 0x5a407981830116 0xf4027816100fa)) (q (w 0x10ec1108169033e 0xd4148403d816e 0xa440dc81bc806b 0x1ab43cf83c306d2) (w 0xf405b80fb0042 0x156c50881a281f7 0x69c0d485d5157a 0x3ec077853d034a))) (q (q (w 0xea41ed40ef816e 0x7c208836301f7 0x2dc07784cf0342 0x52a077c6ab007a) (w 0x8cc3d780531186 0x22c0b1815d0006 0x10c026814a82c3 0x104420f816082d3)) (q (w 0x12744d4416195a2 0x16fc59582bb0af2 0x34c34888210486 0x28bc0c181610006) (w 0xf4208841d06c2 0x3bc024804f016e 0x5a40c382de8343 0xda40d08291054a)))) (q (q (q (w 0x33c0b080d30786 0x104420f8ad10306 0x5a605b803d01de 0x27141488a1305bd) (w 0x34c0b483c306d2 0x60c01e80ef02c2 0x804593403d816e 0x61c5f040ef8522)) (q (w 0xf421f823882c3 0x9c00180fa807b 0xd8c01e80fd003e 0x10d200fc0b70822) (w 0x3c2e740278db2 0x19740b58622801f 0x5a6508807081f7 0xf432d85490cd5))) (q (q (w 0x60e1e183690eda 0x1e145ba878f05fd 0x2f120d0c4b1103e 0x2c5c1fb81a106f6) (w 0x940f380f914fa 0x306453c84c514be 0x2dc0c180110962 0x7c21f843b007a)) (q (w 0x29f41bd80b08307 0xfdc51940b18962 0x297c05881db010a 0x68641f80a08163) (w 0x2f120edca7d03b5 0x76c152816304ca 0xf6c027804d02c2 0x25d4058840500fa))))))) (q (q (q (q (q (q (w 0xda452f802501f2 0x60c01e80d30786 0x107c1b184b1016e 0x10ec21f89bb0836) (w 0xfdc1214025803e 0xda401a808500fb 0x29e460e843f0786 0xf4258801f004a)) (q (w 0xda44958168806b 0x9453c8c1d0786 0xd8c1d4803d0962 0x7c21d843f1376) (w 0x7e00880b7006a 0x28cc025894f0081 0x624001808b12c2 0x1e2a012c085003e))) (q (q (w 0x9401ac43d08c2 0x22c2a34025810a 0x25841e183690022 0x3e401282910372) (w 0x7c4b083c306d2 0x96045800301fa 0x1640c481dd0f6d 0xf40228034807b)) (q (w 0x414088810f0eea 0x3e407e8025087a 0x44a012c08b0006 0x62446e81450642) (w 0x21c54c8546807b 0x1254008808b06a6 0x52418c831d0016 0xf43ba80590312)))) (q (q (q (w 0x3f428181050222 0x94045800301f2 0x1063458126807b 0x3e408681890d15) (w 0x237202cc08b0006 0x43402c808793a2 0x166045800301f2 0x164093805702e5)) (q (w 0x22c00180f90312 0x62445e4057807a 0x22c4fd8c5480b3 0x245c1488bbb00e2) (w 0x16400581ed04be 0xf401281890696 0x3e402b80c50206 0x15e190808b0006))) (q (q (w 0x27440a181730081 0x2aaa020c189063a 0x2eec148823f147e 0x1140258495040e) (w 0x22c07c802500ae 0xbec62a40258006 0x94045800301f2 0xf402b804111ba)) (q (w 0x96045800301f2 0x62401ec2f70fb1 0x21c31481728083 0x3e40c480250082) (w 0x2aca001c08b0006 0x3c40d340258272 0x15e1b184128083 0x52202cc26d028d))))) (q (q (q (q (w 0x68c36e4087818a 0x2de0d687388163 0xd4c1a7825f0c79 0xbe449640f9966a) (w 0x3e607c87ef05e6 0x138a07ec7ef1259 0x1c2081c6c509ee 0x1ce428286c509ee)) (q (w 0x3e404588070e6e 0xd4c56780fc81f3 0x3e607c82671176 0x1cdc39a850d00e1) (w 0xcd440386c509ee 0x177c32540718116 0x19a459f888d0dba 0x3f640580f902ba))) (q (q (w 0x24b451381c51461 0x202c03880fd0636 0x25c173407184ce 0x24b41e6862d01b2) (w 0x57433486dd159e 0x6407c8071068a 0x1cda038c08b0d8a 0x1b1427b824f016e)) (q (w 0x762038c0710116 0x25e0c48139147e 0x7e4b0801f1931 0x28fc01240b793da) (w 0xd02012c26709e6 0xd5c35340f9848a 0x1b5437f866106b2 0x1d409a815681fb)))) (q (q (q (w 0x3f406a80d6820b 0x35e1708b4081ab 0x38a086c1850501 0x43e1b383790d36) (w 0x2a72088c0d306d9 0xc14103412781ce 0x12544258156826b 0x50e58c87d68273)) (q (w 0x6ba0a2c4950565 0x119c3c24147889a 0xf741954149803e 0x5a624a84ae82c3) (w 0x81a0b9c49502ed 0x70c33741778f42 0xa0c0a24183892a 0x69e2ac86e3030b))) (q (q (w 0x6b61d0820f1685 0x8ba0aac49502a9 0x125411841c3892a 0x76e24a81ee83b3) (w 0x55a0acc49502b1 0x12540ad4157892a 0x77624a82b082b7 0x25b20f6c495056d)) (q (w 0x125424941ef892a 0x83e24a89808417 0x171a10cc0fd0b69 0x3f42ec422181fa) (w 0x607e8000845f 0xd42118c49511cd 0x12544354239892a 0x98e24a8866847f)))))) (q (q (q (q (q (w 0x114a06fc0fd01bd 0x12541c9426f892a 0xa2624a8be684ff 0x5a148c4950671) (w 0x12540ba4017892a 0xa8624a833e82eb 0x1302129c49504a5 0x12540e342a3892a)) (q (w 0x2be24a80ae838f 0x4ea152c495077d 0x3f40cd413b892a 0x19e24a806681fb) (w 0x139a0cdc4950435 0x1254077421b892a 0x84e24a821281df 0x4120b6c49502d9))) (q (q (w 0x248c1034105892a 0xace5dc86f68563 0x2400142b78e72 0x26066820c8007) (w 0x722066c50d0435 0x157c0f641c9866a 0xaee2ac8402841b 0x66a161c08b17b9)) (q (w 0x5f40e9419b8aa2 0xb2e284820683a7 0x81a166c1690331 0x31f410342d39092) (w 0xb7640f820685b7 0xb7e40f80e70491 0xf52170cc1d040d 0x14c2173ca8f0ec6)))) (q (q (q (w 0x20c51a41af835e 0x1a40ab42f3839a 0xbfe12281da85f3 0xc062ac8843040d) (w 0xc0e16780d9034d 0xaac25881490215 0x34c1b681988217 0x69e25981a70bfa)) (q (w 0x1d1a01dc03b032d 0x248c15041978602 0x12c42ac81970292 0x17f40cc83030c66) (w 0xc8463741978966 0x99412080830ffe 0x31bc0e281068603 0x1c8a083c7ff1052))) (q (q (w 0x3fc0e781c506aa 0x1db413281070106 0x16bc4ac80090602 0x41e0b580ff02ba) (w 0x5ac08382010cd9 0x28fc01e80dc820f 0x3764ac815d0c52 0x73e309816f0cdd)) (q (w 0x28fc3f6894f1321 0x19644ac815d02de 0x25c06e81cf0a16 0x3740e7850b0cb2) (w 0x1ebc04bca5912b2 0xc060738aa8839f 0x3c4274846713b5 0xb243664303857a))))) (q (q (q (q (w 0x1c24284872e8593 0xbae1758a68860f 0xa0c2fa88790619 0x55c034806f0526) (w 0xbe441042938dd2 0x221a05ec0bd0422 0xc6c1e643298506 0xcae06f80fc8637)) (q (w 0xcb62fa88750619 0x1afc14187170dd2 0xb1c0d981dc8663 0xc3c0fb834d0476) (w 0x7761418255061a 0x91412688d70e25 0xce60d586be83ef 0x20213ac27506d5))) (q (q (w 0x11c40ab433d88be 0xcfe1f183cb043e 0x35608280d502a9 0x41637681370da5) (w 0x1962000c00101d1 0xb42e940e994ae 0x95410b415581e2 0xd1e60f865c868b)) (q (w 0x1ff4083c107040d 0xd36045821702d6 0xd3e4ac8c7f0fc1 0x313c1a78c5f16f5) (w 0x5740b5834d12b2 0x22c109821682d7 0x313c0ae84aa8427 0x5ac6278959046a)))) (q (q (q (w 0x8d6627895918fe 0xd36045885b084d 0x19621a7c2010c61 0x27044ac40af815e) (w 0xd3c1034351989e 0x85c11a86370aa6 0xd5e61b816b0116 0x2bb41a78a490c4d)) (q (w 0xd0c5d0818103c6 0x5ac1a883570632 0x25646278235069a 0x6063fe820682d7) (w 0x1c209fc4d3027d 0x31fc5e8423582d6 0x40a1a1c16b02ba 0x5ac0458857050a))) (q (q (w 0x7e2081c343046a 0x40c13b87390a16 0x19640b5808b042e 0x264ac8009046a) (w 0x40e07880030349 0x5ae0ae8a3d0011 0x69619d87d11855 0x8d61908c2b0011)) (q (w 0x292a142c0f11229 0x48404c87750916 0x26606280ed09f2 0x54c19dc46506dd) (w 0x6a400180530242 0xbc406282850132 0x206c10980108133 0x19640ae80090132)))))))) (q (q (q (q (q (q (w 0x266190823504ca 0x179455a81651259 0x5940ae8bb282cb 0x6a604c800904e2) (w 0xc7c04c816b02c9 0x119c5ba40998352 0xbc40ae8b1a82cb 0x153c04cc0090132)) (q (w 0xd400f416b8012 0xc007403586da 0x264574800901da 0x4740f5834a8353) (w 0x10dc22141eb85ee 0x7ac006806109fe 0x2fec0d4800f0176 0x5740a68153007e))) (q (q (w 0x5ac04c8ae90012 0xfe04c8ae90642 0xbe23280f1005d 0xdbc232838d0891) (w 0xfc04c8ae90012 0x374496414d8352 0x47a06ecae904da 0x5740d4814d0676)) (q (w 0xfc04c8ae90012 0x574017836e829b 0x53404c8ae9007e 0x9cc06e402f8012) (w 0x1c005800e807f 0x3760e38216801f 0x57401f8a3b001d 0x2ba4004802f0182)))) (q (q (q (w 0x5744bd816b0132 0x264574816b007e 0xbec08189b8807f 0x1992081c46713f6) (w 0x760928449003a 0x3c00e80030081 0x119c17d89fb0206 0xbc060816b02ba)) (q (w 0xe04c8ae90012 0x154c05885050e6d 0x26404582170756 0x26001803f0e72) (w 0x85c00181c70755 0x26400480970116 0x2941dd809c8007 0x7643486588013))) (q (q (w 0xd9400383770735 0x27a003c05d00b6 0x1ebc0ae802d133e 0xbe00185af0006) (w 0x1a01fc0030b5d 0x554092811f018e 0xfc07887af005a 0x58c001815d005e)) (q (w 0x15c4d840078006 0x574016809f000a 0x1ebc0b1877500ba 0xc2d780070006) (w 0xbe00187ae800f 0xc017802d0b5d 0x90c0f48210805f 0x15c1b2403f8482))))) (q (q (q (q (w 0x31c00282bd124a 0xbc0ae80f1023e 0x1600181630b5e 0x240318245027d) (w 0xf740ae802306fe 0x1dd42338431005e 0x1b1c15b878d13d6 0x1ebc2d7800508c2)) (q (w 0x112a003c003000e 0xa400185af01e2 0x7a002c005000e 0xdf42094007889a) (w 0x261b183b70776 0x8e19283230015 0x104a014c5090471 0xada004c0090176))) (q (q (w 0x1264533402f8a12 0x2dbc4f583dd06ce 0x2422540418006 0x1dd4230816302ba) (w 0x372004c0030b5e 0x10c4020800901e6 0xbc00185af08ce 0x11844f587af0d8e)) (q (w 0x299a004c0030b5e 0x81c00189eb0a1e 0x16bc4e78217049e 0x2602080030012) (w 0x81a017cc0d040d 0x132415980418a0e 0x15e001801f00c6 0x132402b80410e71)))) (q (q (q (w 0xfec3ba801f00c6 0xc2d787af07ea 0x143410340098012 0x300202bca670083) (w 0x1f2422283650176 0x15a04cc0ed0182 0xc02bc0630aaa 0x119428e409d8022)) (q (w 0x2ee28b82388163 0x2ec32c87f30689 0x26cc21889eb0022 0x4a405c8a29061e) (w 0x2640a5815308ce 0x2c41b2836f00ba 0x1f24076800302ba 0xc3d780c1013a))) (q (q (w 0xdba058c00302c6 0x274001816306ea 0x2ee13486588173 0x37604f80310045) (w 0x5740a58113081e 0x2c409180530012 0xc3d78163000a 0xc2453340ed8172)) (q (w 0x91413080690cb2 0x57408080a7013e 0x7c4f589b30012 0x2c40918053013a) (w 0x3b406287af000a 0x49204ec00302c6 0x8c01880a703d2 0x14c004815d013a)))))) (q (q (q (q (q (w 0x1ebc00280b10246 0x16ea011c00302c6 0xcc0058365043a 0x103c04f80a30062) (w 0x31406380230846 0x48c02980b901da 0xc0ae81630f5e 0x2e0588009000a)) (q (w 0x108c0a9840f022d 0x8e3d7816302ba 0x8c001833b02c5 0x2c409180530012) (w 0x2c3d78163000a 0xdbc0b140238006 0x13d41858a668063 0x14c4d980310782))) (q (q (w 0x27ac32c87af02c6 0x24119804900f6 0x1184232836516de 0x1ebc00280b10246) (w 0x8c06e80030016 0x58c3d7812300a6 0x14001815d0162 0xe00185af0012)) (q (w 0x1d32002c51b03a5 0x1e3436387110416 0xc7451e8ba28013 0x2e533815d0632) (w 0xd2c132827702e5 0x57402d8ba305e2 0x9c4001808b0702 0x1c72011ca670016)))) (q (q (q (w 0x43c1ec403197fe 0xb4049866d05ce 0x22c3658031023a 0x4645fc402d8e32) (w 0x1c42018c4270116 0x11343b1802d0416 0x1d345f281530062 0xd2c5d18277018a)) (q (w 0x22c1c0815d084e 0x299c00582710006 0x46c2b1402d8046 0x1142f840318ec6) (w 0xc40b080a30282 0x5745f2815308fa 0xbec3a884510046 0x2e8c1358003065e))) (q (q (w 0x2c138802d05e2 0x24053403194ce 0x9ac01880c7022a 0x57401682f11746) (w 0x9c4001808b0702 0x260118a670016 0x9c417882b51745 0x48422680da805b)) (q (w 0x19b439680e7005a 0x240608be50166 0xcbc0ae800b0046 0x299c04586cb0006) (w 0x2408386308013 0xc533808b0702 0x240e782068013 0xc533808b0702))))) (q (q (q (q (w 0x93c3654009827a 0xcd43d0400b8116 0x119c4fd8569003e 0x81a011c00b040e) (w 0x4ac0ee402d8016 0x9432786e10063 0x1e84019c65904ce 0x19b404586cb0372)) (q (w 0x248a022c02d0016 0x11400f8baf0066 0x19b404586cb005a 0xc4327402d8016) (w 0x22c3658267004a 0x1c42018c00b0cda 0xc432c83c50276 0x1184258800b0116))) (q (q (w 0x2a6c388400b805a 0x12c4004874d0292 0xc400586e08063 0x2e8a005c02d089a) (w 0x63413b803d1176 0xf741f280590c22 0x1064004871103e2 0x11943ba844d0046)) (q (w 0x1d32016c00b005a 0x2c3a2802d04fe 0x2e00880230ea2 0x243968a230dc1) (w 0x22c365800b0e42 0x540f6400b8cda 0x1b84251866c802b 0x22c36580090e5a)))) (q (q (q (w 0x81a005c00b0c62 0x9140d740238372 0x1d340f883dd03b6 0x2c37a80090522) (w 0x97432c402d8ab2 0xce25e82068063 0x123c36188230db5 0x11624786da807b)) (q (w 0x38a024c4d10155 0x2c39b405982d2 0x24e516865880b7 0x2760df82190b91) (w 0x2d3a04fc7730e51 0x13ac18640a38f7e 0x2c626a874a814f 0x1b22007c00d001d))) (q (q (w 0x81a059c6cd0a0e 0xc540ba40b98b6e 0x29a2060c64b0e72 0x75c0e140c5807e) (w 0xbac06240db83b2 0x28d403740c5839a 0x105c157406f80d2 0x1b9a06ec4b10ea2)) (w 0x1bc06e40ed8472 0x31542a683c3039a 0x3b40d180ed17d6 0xdf))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,212942008510136900825406062598),(1,1761313),(2,113256140767279),(3,127008023109721),(4,7114334241),(5,12952879201),(6,98967590600851),(7,810742502202146849),(8,114),(9,1035928528602734689),(10,4353679326864226770951),(11,149741191130541283453327168935843458269218),(12,16174653495),(13,1035919732711039073),(14,91268995694638),(15,127008090284239),(16,136903090692231),(17,15436005423),(18,1085473624813707417),(19,74961296554043146808803350),(20,66528171925583),(21,515041091276092816812334497928),(22,36574249271914378452992055),(23,136354877784094),(24,132503030833198),(25,16644751470),(26,1040449725315358862),(28,65288783368158364753363089),(29,262473513392659557448776220687),(30,55010367980500128851492886),(31,833264898855452814),(32,7919722599),(34,4243188034501402378262),(35,1941675),(36,8596691698438227107887),(40,936862535705043083),(42,299615645720186729164557377568),(43,126456723038241),(44,14362787950),(45,1581162),(47,8892371075658583056529),(49,126456722931745),(50,4462657536922256616090412386558096),(51,991342),(54,136904633606246),(55,5030634338624259147759199824642079),(56,12953444448),(62,932353986262253710),(63,62870636662092568835793031),(64,1121528813870317781),(67,56826191963904516446953612),(68,127005874454574),(69,1581239),(70,927820695458283600),(71,1117024664487125199),(72,614088083290492036487918715022),(73,1085462629361762350),(75,869273900369584161),(76,4462664967887481000125215976611985),(77,132505044361392),(78,252553672137058329290067755014),(79,6442704923),(80,16107036762),(81,9150666051479267631279),(83,4095659110759294976026),(85,4169432588351288385583),(86,136905372663886),(87,11677909105),(88,136354877866095),(89,1080990366620835894),(90,968374536809668746),(91,1121523315238363340),(92,16107094074),(93,132503030603822),(94,571983613147718156167036526618),(95,126458266853495),(96,594281041075276222086905290784),(97,73751411801025943633633427),(98,1040432130981806222),(100,8117414157133615825034),(101,12147884065),(102,7718396007),(103,117657945956491),(104,136905305563302),(106,1012662458112576001308914565145),(107,6826119560573819879577),(109,8854932587076877860878),(111,14351814606019314769930),(113,14362787926),(116,783679117022683168),(117,9150449851753615007760),(118,136347160264762),(119,783705507449004047),(122,1085485721589457035),(123,118209782341767),(124,797172872199495712),(125,83569393745953),(126,14315123814493904920648),(130,105557411487771),(132,752164365528399927),(133,594281041960706404283878465562),(134,508960090381361169),(136,1040449725315268631),(137,8117414157133615890578),(147,4243161012903638130719),(150,10469236763),(151,1966170),(154,15436726390),(156,8486204891525504294926),(161,101167352037523),(162,531455546046693398),(163,1049458018310078520),(164,8855477611153751400601),(167,119309226369078),(171,17594266632206),(172,17594266599438),(173,17044175241230),(175,9187564034978701901902),(177,12886179873),(178,136903627546777),(179,1121528813870252205),(180,901207),(182,1080990362124107823),(187,16108011638),(188,131951596789784),(189,1098991022443438237),(190,13825335392),(191,1080963973576777782),(192,136346824269854),(193,8855220860888100896794),(194,4353949547791953354774),(197,9187564043225642967215),(203,72539792432453599763890207),(204,1753174),(205,36574175444400187866800160),(206,15435948128),(207,828762946549137542),(208,8854937087376963657750),(209,7919747131),(210,7121235932308235755578),(211,39881525622716017096981467668876099615),(213,7718420535),(214,901254202581471685001861521484),(216,1121528809977520273),(218,75264524642109967228846253),(220,15435948079),(221,864770300876505137),(222,13892501614),(224,64878769872943),(225,495422350444249102),(227,8121073719),(228,1121528812796502220),(229,16644489326),(232,9187564043223227007144),(234,100063276548129),(237,35737886392352),(238,477898054357111743575000277018),(242,8560329705972183736494),(246,531454995955236886),(247,436866758121570326),(248,53332220182560),(249,85767813021728),(250,8560329705974331482318),(251,616563962704975440806330900527),(252,901175),(253,4058644027621966602257),(255,576949881743031783260824199348),(256,11677851755),(257,12214714401),(259,966766),(260,1121528264047124661),(262,391843407506751510),(263,72846488431799445993488416),(266,684596627222290455),(267,12214255649),(269,7718420583),(271,53332488618016),(272,1787984033285242952),(273,644050482989621270),(274,114905475383328),(277,936862535235526801),(278,4058499894839557218318),(279,1837523629186318408),(280,355801964828901393),(284,8121114734),(287,69823804902845401987997718),(291,819754099772031030),(292,131953610055734),(295,974903),(296,75264192533143952200892568),(297,544971291791458321),(298,517946946456313882),(304,810745251450986635),(305,544983387358937113),(311,63229099958319),(314,1085494517749325969),(316,9187514495932623872204),(318,360331405596942367),(320,508960090381090833),(324,508942495779258400),(325,9150512907648506642489),(326,1121523314298642585),(327,113812742193290),(328,35667481079689765741592608),(329,2765572829193303853552707762685121477065564186),(330,927784406339502094),(331,13825064987),(332,58032498107127562383130638),(333,55009039643771341608706062),(334,136904768463029),(335,69823362090945329506803735),(336,7919747137),(337,15435939936),(338,7919722543),(340,265729972281516046),(342,783688461931970592),(343,1040455772025577647),(344,16107815030),(347,131954281152545),(348,941318849084186656),(349,517972784979566639),(351,100063477874742),(352,616564568016435538191572926518),(353,7748456752161313529945),(354,136904701575337),(356,1080963973845483571),(357,7919771727),(358,1753198),(361,15436791918),(365,16644882542),(366,16107094046),(367,1080963973576843287),(368,126456051949678),(370,15436611648),(372,3948013104425213583391),(373,1040432131384664214),(377,8892371088853662294161),(380,78617229123610),(383,97311141593120),(384,36574249231378683204657183),(385,72544146400065821831536775),(386,15436726383),(387,131955220668506),(390,32438948806682),(395,132502694854686),(397,1085473625216508057),(403,96768768655499),(404,36574359992890324420911129),(405,16617317571327355649384538369299767306),(406,435807788797466829043660111898),(407,14362001441),(408,41210246521134732008545950298874011674),(409,481935193411280922),(410,16712081601),(411,7600923311622351831078),(412,927841586514870350),(414,1121528813870309589),(415,279807697917613565728107257870),(416,292766965087731744),(419,85768417001505),(420,72539681657421261376323615),(426,52896887902249042893193350),(430,7600923335263932358715),(438,1040449725315334286),(439,14832697501),(440,63229301415995),(441,1121523315976560841),(442,127008090284233),(445,72846304045475188767637681),(449,8854941601972713947167),(450,33551270577037458050121754),(451,126458401448087),(453,810744151738220686),(456,69823804979453883109982376),(465,144294845307702643187520784326029677248518),(467,8892398123648451731622),(471,113813212414094),(472,1040453024387563727),(474,8523364152535823220878),(478,1116998272918429726),(485,495439944778072078),(504,69521130730605173451858054),(512,117655731068958),(513,64878367170607),(524,9150670554527864299720),(528,1085495068377948360),(535,680079280008585230),(536,136352327729185),(537,1085481322938507406),(540,72543149884016044320448543),(547,833213763510747167),(551,1116998272918437945),(566,75264524642103368145567896),(567,9150666030035837517881),(569,1121523315305160857),(571,75264524642109965081100456),(573,50033282596890),(579,8855405529915917942896),(582,16175136961),(584,436896997308817433),(587,517963990832963654),(588,481935193277063238),(589,126456051982394),(591,131954281201694),(596,136903627563161),(600,227),(601,131948911779867),(604,136905641001160),(606,16644751479),(612,974951),(653,113256140496911),(655,103916131229862),(659,72845455409661261185933454),(672,4353724365611158724633),(690,3357663238224448061471),(709,136905372303390),(710,1080990367291924544),(712,8855365002463449587776),(714,7449731130),(716,13825335354),(717,119309226336310),(720,1099008066215911581),(721,75264524592565423122784444),(725,869290946088607889),(726,2914851302415557443598),(727,12886147105),(728,8486466158039661658246),(729,14315123789751604543522),(731,16107036730),(732,15089887040847405711394),(734,508942495175229454),(746,1035908187906162790),(749,69823362217046124644319377),(750,16443400338),(752,126456723005504),(753,100059182260251),(755,126456723062831),(757,1121528813870227632),(758,1121531013564604623),(759,544988887064903712),(762,544971292731129894),(764,72543149586752627638919200),(766,391843406298734618),(767,819707914578296858),(772,131955220938833),(809,75264524664630714949877934),(811,414381198463688735),(812,1425454),(828,819735405792378934),(829,3948017612972643278879),(833,927840490828922958),(834,117659959230487),(836,80273610948698),(840,64685206127272410331078795),(842,74962293209700666021634190),(844,105560700477504),(848,1121528812594897041),(850,14564319433),(852,101167352111273),(854,113811735830663),(857,113261912383542),(858,1116992773347090489),(864,9187564032779745624237),(867,132505379938449),(876,136353803870266),(941,1080959577744744497),(947,131956831797359),(950,15435948062),(951,29319808824925078294028319),(954,119311441690777),(956,436897547735801887),(966,116562259992721),(970,508942495779250208),(976,16108011631),(979,680093575471693855),(980,136354878374007),(983,12886081569),(984,7637848342013284106256),(989,128103306305670),(993,1121530463808970936),(997,1044962122311065775),(1003,101167352152230),(1007,1040432681274704047),(1013,833229156942012438),(1018,1117010367546597430),(1020,1116998272918749241),(1021,824241204979908742),(1022,136347428249630),(1024,1121528813870252237),(1026,136352327721024),(1028,117660630048832),(1038,132504104575136),(1039,16107036702),(1040,1040432130981970062),(1041,517946396499173398),(1045,13825335326),(1046,1035913683047817277),(1048,114363102224523),(1050,517946396499173414),(1052,75264524642109967430238414),(1055,409860003831472150),(1059,69521130766659259036942470),(1060,15436791927),(1065,16107552879),(1067,11677851744),(1071,7084382987553988771984),(1076,96218408665226),(1081,132505379938511),(1092,96768768704678),(1103,436899197137412125),(1110,936862535235281035),(1117,106115020226720),(1131,1121528813870252208),(1132,265729972281491478),(1146,508966138500882511),(1151,391843957598208031),(1154,1085494518957400233),(1166,1121528813870096557),(1169,16107815023),(1174,98967590600800),(1179,136903694680245),(1181,1080977166776877137),(1184,1121523315976364201),(1187,1121530463808970968),(1207,436899747497394202),(1209,1040449725382910156),(1211,1044962122311327951),(1212,136903627759817),(1217,1085481871218172070),(1220,391843406298734606),(1223,1040449725516931207),(1237,14564352146),(1239,544757697290793403921059741836),(1241,12885377057),(1242,1121526065158389941),(1243,436899197540114461),(1245,118761685942470),(1247,8892371093253386789040),(1251,1121523315976626377),(1259,127008761258150),(1269,113262583201825),(1270,136903762043084),(1271,977334450822586399),(1272,131956831281248),(1273,1040450275608289415),(1275,136903761952921),(1276,968375087236817043),(1279,9187518998982964994201),(1280,136904768413877),(1281,7674638247921580048399),(1283,1121523315305275561),(1287,1121528264047395029),(1301,1085463728873414798),(1304,130303940485286),(1306,1085463728604979342),(1307,1044962122311000233),(1314,1121528812259319953),(1315,531485235679338527),(1331,12885770273),(1334,576949579437753854169768378502),(1340,1040455773166624934),(1348,1121528813870399654),(1350,113812943519882),(1351,1035947225669755014),(1352,1035926881885814886),(1355,113259361722383),(1357,508960090113040416),(1358,517963990832963606),(1361,1121523315976298665),(1362,927847080649941007),(1369,810744701695393960),(1370,98967590600734),(1383,12416573609),(1388,1116976276981891161),(1390,8855364996965891448886),(1395,126457662529632),(1399,62871780364736984255660168),(1400,1121528813870317752),(1405,15435948090),(1407,1121528814205984944),(1410,936862535503962257),(1411,517963990765748250),(1412,16107036768),(1415,409860003831472142),(1416,1099008064873668765),(1424,126454307086364),(1425,15435948122),(1438,824254950418817166),(1443,3357573164031870754841),(1453,113262583472192),(1455,98967590600871),(1457,8486470661086043488339),(1462,13825335386),(1463,12885639201),(1464,62871780211568413543907354),(1471,127558852468911),(1490,116010759012502),(1495,13825335343),(1501,131955220668463),(1502,644064778452729887),(1507,1035941176878686272),(1508,136353267245134),(1509,4169446099150908809286),(1525,6419876808651683659807),(1527,927794302950834207),(1528,62266763548140521864298527),(1539,3947895998188370518033),(1541,103915124400186),(1547,819754099772031095),(1550,126456051982451),(1554,136351656632410),(1560,126451824091242),(1577,136347495161883),(1578,16644489335),(1579,864726314974961678),(1580,136903694672053),(1581,136347495817295),(1584,136353267253359),(1593,477431590428074006),(1595,819705165262708790),(1598,16644882551),(1604,1116971880411979792),(1608,1080990362393010288),(1609,126457662595150)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1bc06ec0030065 0x19c399406f8022 0x2e94161406f80de 0x4062878c7281e3) (w 0x40406982f90189 0x145c32c86e1026e 0x1d458741018a1e 0xb422c80fd01be)) (q (w 0xe1414182d1028a 0x5f434987410d66 0x4dc28785970786 0x16541e18c5b16b6) (w 0x35a080c06f0202 0x17c3ef823b0bb6 0x56a02fc269039a 0x85c073847b078e))) (q (q (w 0x26cc205813700be 0xc19787af0b5e 0x145c32c83c30202 0x1bc5b6801100de) (w 0x1a4088405f8786 0x68c15484bd107e 0x17c11c871680df 0x73453c803281af)) (q (w 0x17404a80c88067 0x26fc1d88091115a 0x2461fd837912e6 0x2444df830f01f1) (w 0x19546038c8907f6 0x153425e875100de 0x68c40286590962 0x35c019890501da)))) (q (q (q (w 0x662019c1cb0962 0x1e9c0624007800e 0x1b5c14a806900df 0xa5c0198baf0cb2) (w 0x1b6424b409180be 0xabc53c83670332 0x12c43708201039a 0x1a421980ee812b)) (q (w 0x3261bc82af161e 0x1a5443485291061 0x2f206bc1cd1042 0x56c29780d305d6) (w 0xe9c06b806907a2 0x12c40e682af0f96 0x2c3c03983a281df 0x25bc07080e50902))) (q (q (w 0x1d443498451153a 0x3bc32c88570402 0x4dc06481990816 0xcc02f84b1012a) (w 0x9a414940738122 0xa5c5d786590662 0x188a048c05f0dae 0x26fc06c83f30eea)) (q (w 0x7c1bc837b047e 0x9a04ac6bb0dce 0x664205819901ce 0x165c35d844f012a) (w 0x12c401980730122 0x1dd406c8636804f 0x189204ac73d03de 0x2541948775065a))))) (q (q (q (q (w 0x136c14183f30722 0xdec4bb859b137e 0x2562588597003e 0x1cf437d876f0da1) (w 0x38622885fe8193 0x2c3c03482b916e1 0x4dc07081270d8a 0x2540cc80c90816)) (q (w 0x1cc0488027026e 0x21a2013c0110066 0x19a019c6910446 0x12c439682af0402) (w 0xca039c73306f2 0x9740068287053e 0xf4404289830d12 0x1f2c1d389d701ae))) (q (q (w 0x1ab42588905055e 0x1cb2006c073039a 0x664006865904de 0x9c38486ed00e6) (w 0x25da006c01100be 0x662019c01f028e 0x1c24258803311fe 0x1ccc1688c2500be)) (q (w 0x3436182830dda 0x3600880270db6 0xbcc21888570471 0x5c43d7805f13d6) (w 0x100c5334027801a 0xc25e82f30cb2 0x27ac3d780270da6 0x9e008800d00be)))) (q (q (q (w 0x2c1c42b839d1609 0xfec5b7809f0356 0x85c02f89eb0f5e 0x5c4001832f004e) (w 0x1a40ad4073801a 0x414583839d07ae 0x27ac1fd8b6f00e6 0x85c07387af00be)) (q (w 0x34001832f004e 0xa4371400d8022 0x152013c6d70dce 0x12c405140559776) (w 0x2ba039cbeb00bf 0x1c4c5e4809180be 0x734078407380e6 0x2b6432c819901e6))) (q (q (w 0xf8c54d80550bde 0x1c24399872f0e52 0x9e006802700e6 0x315436b82cb0dc5) (w 0x1d5428481a280ab 0x107c089407398aa 0x11141ba80990826 0x65c3664095830e)) (q (w 0x340398029001a 0x434035832a8053 0xdbc04a860702ae 0x113422c80d306ea) (w 0x189c187835d0332 0x9540cd8291028a 0x1afc14582830652 0x1c4c38686810e2e)))))) (q (q (q (q (q (w 0x15409b8c550052 0xa82014c00d004e 0x1c2c39c80558a12 0x9c62a800d0052) (w 0xa418382068053 0x9e006802718aa 0xa6226801f0db1 0x1ce00685b701d9)) (q (w 0x9c006808f0979 0x2662828750812b 0x17e09b805f0305 0x17c429808300dd) (w 0x9c00680910346 0x81a02fc09500e6 0x3402f80a1012a 0x11bc5de81a680bf))) (q (q (w 0x9c00686cd0dc6 0xa4436e406f80be 0x11340d18073889e 0x31540138059003e) (w 0x1ca048c06f00be 0x26404840738052 0x17bc0cc409580de 0x3ac0a783ef003e)) (q (w 0xa4204cc2d10ff2 0x18340cd8007800e 0x95c0ed40af8c02 0x315404c80af0193) (w 0x18fc06380388133 0x2dc444f80d30f1a 0x6643fa840b153a 0x1ad43fc814f006a)))) (q (q (q (w 0xd609b82c705a2 0xdb40a780d30309 0xa443624039803e 0xe40cc80e1024e) (w 0x25404c8083006a 0x142c32c8073026e 0x3154013806f0122 0xb44003403580be)) (q (w 0x1cbc39486c30336 0x9c00680350e66 0x299a003c05f18aa 0x5c439c80dd0a0a) (w 0x68a003c007001a 0x9e37b86d30d32 0x440068007100a 0x33c28f8086800f))) (q (q (w 0x314130804b00a6 0x73412088691042 0x28c32c400d8106 0xe60bf86be806b) (w 0x2e92025c2af0cb1 0x12dc47a4053887e 0xb44019405f896a 0x1be2a6801f029e)) (q (w 0x734039c143033d 0x24603485bc810f 0x2560038c7d0269 0x1c3738afb00cd) (w 0x31f405881a280cf 0x179c32c4099800e 0x31f404c80130d5a 0x4e0338095000e))))) (q (q (q (q (w 0x28e39e819d0471 0x10636480410d95 0x1c63e80a30026 0x37c03581568027) (w 0x1844016845901fa 0x2ef41eb83fb0cae 0x1d0414182d1028a 0xb663e81370d26)) (q (w 0x17d418681b70075 0x13406381508077 0xdbc1d483650086 0x3d454640438832) (w 0xb45de80438086 0xc3c63e83290c62 0x16ca016c13704aa 0x1ec403580df04a6))) (q (q (w 0x1a41eb83db07f6 0x1a3c58780690086 0xb4286862f0e7e 0x31f40a283290602) (w 0xc44187828305a2 0x95418a8b210626 0x2c3a016cb23026e 0xa0c3a087450076)) (q (w 0x4dc12a83130622 0xc040cc802d014e 0x81c59181b9026e 0x2540038c7d0132) (w 0x4e03380130506 0x31f4009819d0345 0xb6a009c067000e 0x4c0bb402d800e)))) (q (q (q (w 0x2c8a009c00718fa 0x1784016403b826e 0x1afa009c013000e 0x10e36186cb0666) (w 0x1962009c0130021 0xfc4115404d8d5a 0xfec04180a500fe 0x27c4573865904d2)) (q (w 0x16bc3d7802d0a2a 0xc0ae800700c6 0x1bba033c01302e2 0x9a451a80a50036) (w 0x1ebc1fd86590106 0xb42c68bc70a2a 0x57403386fb0de6 0xd92003c0070026))) (q (q (w 0x70a009c9ed0102 0x2d7c12e8659152e 0xedc12281e1136a 0x4c2f5880109f6) (w 0x2a240d984d7138e 0x62c42f4013800e 0x6d441c88d715e2 0x12c400984d703ea)) (q (w 0x280423b4013800e 0x235c13a81d104d2 0x7d200dc4d702ce 0x135c00d86c7067a) (w 0x1c25880130037 0xb621c872e8027 0x81c2ac87d70581 0x150c00389bb0986))))))) (q (q (q (q (q (q (w 0x19e0038577126e 0x1ae62c81cd007d 0xb0403fc5590541 0xe841e5806900d6) (w 0x1d6c0dd860b0c0e 0x19c16382890192 0xb400381690332 0xb1c3e582ac80cf)) (q (w 0x1afc2f182308103 0x12c404081ab0c02 0x23401680670af6 0xb600380130c12) (w 0x232033c1ab029d 0x1824016844d0ef2 0xf8c341402d8026 0x1ec2228487016a))) (q (q (w 0x1f5c157806b00a6 0x1ee62c81cd0962 0x24ec040c3490e25 0x150c2b681fe811b) (w 0xd74015821d1622 0x7f4116834100d2 0x93436b86830e22 0x196426e83dd07c6)) (q (w 0x137c03d89f30f76 0x6ac56e8c5913fe 0x2040038013005a 0x6ac56e807b0cb2) (w 0x137c01680131276 0x15b4588402b800e 0x30405e87d71462 0x24b436e84dd039a)))) (q (q (q (w 0x1b7462c80e909be 0x152040c09f0e16 0x20402ac6c50ab2 0x1c015870b0e72) (w 0x6ac56e402b8026 0xae01582cc8103 0xe0a04ac1cd01a1 0x280c116409987c6)) (q (w 0x1c444c781fd0f76 0x9ec34189f91356 0x26dc322817b00ba 0x26436b81f713da) (w 0x137c26e83dd1276 0x119c2b8856b089a 0x2fbc00380950cb2 0xb400980950cb2))) (q (q (w 0xac033802b000e 0x1e54046402b859a 0x1c503807b0cb2 0x196428d815680f7) (w 0x4c03d809f16fe 0xac2bd82c7005a 0x15439c402b800e 0x4c01580810e16)) (q (w 0x102423f896e8057 0xd0418985b9045e 0x189c3ca82d905ae 0x1c3436b8681052e) (w 0xf8c1f483eb049a 0x19645f7893b011a 0xac2338013012a 0xb340158067000e))))) (q (q (q (q (w 0x1a421784448057 0x1f5c01f84cf00a6 0x1b8a01fc1cd0962 0x14e2b28079067e) (w 0x14e02980ab0e5d 0x14e02980ab0e25 0x26ec1b3827d0bf1 0x15ec2b982c70a86)) (q (w 0x1964002805309a2 0x1201fcc59007e 0xfc04a865913de 0x1fc3664005859a) (w 0x14e0d586ba807f 0x8ba03dc1ab0bc5 0x115c10f848101aa 0x31dc1e5407f88b6))) (q (q (w 0x19e4102823c8103 0x422480a90986 0x1d403b883f01a6 0x305c12d808100d2) (w 0x1fc31081650606 0x137c21685590cee 0x23602f81f1040e 0x1ec04681ab0d85)) (q (w 0x1772029c00500a6 0x34c00084450152 0x1d403b81ef085a 0x15cc12880ff0102) (w 0x62ac86770d86 0xbf4310807f0ef1 0x156436186770002 0x1ec103805f0af6)))) (q (q (q (w 0xac002803f00a6 0xce40098007005a 0x1c009802b000a 0xb602a870a8003) (w 0x81c2ac829b0d75 0xaec388405380f2 0x93402986d70d7e 0xfc01680010cb2)) (q (w 0x1c009802b000a 0x4c015800500ce 0x44000c2cd000e 0x4e10d86de800b) (w 0x17a417485350359 0x1cfc33d847f0442 0x81c28c85551862 0x81a015c3df07c2))) (q (q (w 0x15142d0402d9926 0x2cf45158ab3008e 0x19340d8865904d2 0x120c307806900f2) (w 0x195c0fd83cb08fa 0x68c2aa8c310742 0x1c009802d0056 0xfe17189f88057)) (q (w 0xae002802b0021 0x14023c21b0e55 0x2d8a015c0110056 0x30c441f82e901a6) (w 0x3dc0168013040e 0x1c4c64981c0805b 0x4c01686590aca 0x14169802b000a)))))) (q (q (q (q (q (w 0xa8c0088005008e 0x14170402b800a 0x126c10340058056 0x1600280108057) (w 0x6a016c2ed0d51 0x13f4123401b8962 0x62c12882f515fe 0x135c0a782c515e2)) (q (w 0x77c0ca809c808f 0x1560c685aa80a7 0x10a02fc08b057d 0x22c0a78445080e) (w 0x17c2ab81990f4e 0x7e436185e30d76 0x7b2021c08b0022 0xa0c411813100a6))) (q (q (w 0x117c1da40538ab2 0x7c166405f803e 0x22c0d58067829e 0x7b2021c0110086) (w 0x14a03ac9890452 0x262400a85fd0266 0x14e0458248802b 0x1de39783010ea9)) (q (w 0x142c14180e70029 0x165c0cc805300ee 0x16dc02184bb011e 0x19200ac0110086) (w 0xfcc1fd881d0642 0x18fc5b8818910e6 0x25bc44f806908fa 0x2a742058b0f0d0a)))) (q (q (q (w 0x1aec3fa86c30bc6 0xf2029c1990116 0x1144012862b05aa 0x2364629812d026e) (w 0x1d2012c0e70116 0x196414180e70b2e 0x10c00a8053004a 0xa402240258332)) (q (w 0x66402980e7004a 0x8944df4025802a 0x7c22684b106f6 0x4401280150116) (w 0x10c5d78658802b 0x22c3594025802a 0x5449140298086 0xc6c313403d8086))) (q (q (w 0x222419481e716be 0x2c2878019091a 0x10c133859718c2 0x9401e80150052) (w 0x4400a80430b32 0x2c42b80428017 0x18ca005c00b00e2 0x4dc282810b168e)) (q (w 0x28402d85b70492 0x10c491808b0086 0x80c005c00b066a 0x157c0d140158116) (w 0x22c0ea800a804b 0x56c114820c8053 0x142c16484b301ce 0x85c001832f002a))))) (q (q (q (q (w 0x5632c808b0016 0x99412c80cb001d 0x3e0ae835304be 0xcbc0458025042d) (w 0x111c00740258006 0x85c1418003065e 0x15404b403d8116 0xa401e86dd01f6)) (q (w 0x215a00ac0150016 0x2c01282010012 0x243f5800e8013 0xcbc045821701ce) (w 0x692004c00b0006 0x3ec0b7860304ee 0x2c00486dd068e 0xb82004c011002a))) (q (q (w 0x240bb400b8116 0x2404586c90992 0x3e00487a103f2 0xea005c0090015) (w 0x99c0ee800b0012 0x240458c1d001e 0x240458c1d0082 0xcd43d4400b8022)) (q (w 0x20c2934015840e 0x80400a402587f6 0x24045805b0016 0x22c015400b801e) (w 0x26004800b15f6 0x22ec56780191569 0x207c100826706a6 0x24127820700b6)))) (q (q (q (w 0x2e004808b0cb6 0xb72007c3350301 0x5600885590012 0x24014c76d040d) (w 0x71c18b402b849e 0x98c0cc403b8032 0x22240d984b10066 0xec100882b04ce)) (q (w 0x2c0c4861b05aa 0xcd43fe802b00b6 0x5400c8009062e 0x2400780148067) (w 0x2d7c18d818e801f 0x99c4448025038a 0xcc00782011056 0x16c00580090116))) (q (q (w 0x2e00a80190056 0x1d9a007c1cd0cb1 0x8dc32c4015844e 0xce04286588057) (w 0x214a01dc25b0cb1 0x1a4432c403d844e 0x10e19386588083 0x1962022caef0cb1)) (q (w 0x1f2c32c405394da 0x16e113847680ab 0x1962032c3550cb1 0xe2c32c40719546) (w 0x1de51b865880eb 0x79203cc2270ca5 0x222432c407b844e 0x2061d3865880ff)))))))) (q (q (q (q (q (q (w 0x1962041cb7f0cb1 0xb432c4025804a 0x1ae0358658805b 0x196203ec07d0cb1) (w 0x11c32c4085810e 0x360068658808f 0x15da043c003065d 0x196a046c4dd0972)) (q (w 0x26004808b0016 0x25e44f68a0f06c9 0x9605d80248017 0x22e4fb808d0af5) (w 0x2436980050cb9 0x23e00489b3011b 0x2bc423982f503a1 0x145c047409593ee))) (q (q (w 0x15640bb408f8dae 0x15640048026812f 0x207c2a08178804f 0x12c449185590292) (w 0xb7c0d0881e8133 0x16dc141809901c6 0x6ac1558097004e 0x207c0b88b08812f)) (q (w 0x4401380970356 0x240038180804f 0x24003865e812f 0x64084807e8133) (w 0x1bc07183bd004e 0xaac33980990962 0x24003882b0eda 0x20ac01287af05fe)))) (q (q (q (w 0x1c15583bd012e 0x4401380990012 0x1c152866c804b 0x96012824f0012) (w 0x78c04589ed08d9 0x16c03d84fb058a 0x16e26b84c700f2 0x151441a82c70f85)) (q (w 0x1c426381d10366 0x1be26b80190962 0x36407184670c61 0xa0c155882311fe) (w 0x4428980ad15f6 0x9c012806d0a1a 0x9c01280190b16 0x1cb4093858a80e3))) (q (q (w 0xb3c318846701c6 0x2b4226801100e2 0x178403685130a1a 0x9c00c82ab0012) (w 0x188a036c1f9004a 0x38c03786dd0922 0x10844da84fb13da 0x251c3e1838905ea)) (q (w 0x1dc1b381d10a8a 0xaac258805b098a 0x9c01284d70032 0x1b0200cc06d0022) (w 0x31f40bb40258062 0xd412481ca804f 0x9e01380190962 0x196c0598c1d148d))))) (q (q (q (q (w 0x6400486bd0d8a 0x1e3401d80448063 0xdbc03089af0326 0x2c254803706c6) (w 0xb4010800912f2 0x183a005c3250412 0x4e403480650502 0x2c0c8864d0906)) (q (w 0x2fc39a866b1522 0x5dc64888490aaa 0x840048209025e 0x440138031005a) (w 0x7c12480588017 0x7e00c800b029e 0x1a405c8b0f093d 0x31642ab87d700d6))) (q (q (w 0x29e409780d10332 0x3c01380090962 0x17a005c00b003e 0x4200fc0b706be) (w 0x155c0de400b8016 0x1e840088027810e 0x340b140318016 0x85c001815d0f5e)) (q (w 0xc4001c0090032 0x211c147400b8016 0x5645878214801b 0xd60a780ac8063) (w 0x2c01a80070cb5 0x4400c80090786 0x1c3b6802e806f 0xdbc2d1402f8012)))) (q (q (q (w 0xf740f982791816 0x113401686dd03e2 0xf0c004815f0d4a 0xee0058037005e) (w 0x24c0298a0116bd 0x34547804f00fa 0x36005804d0b62 0x1d41d2803f0ff5)) (q (w 0xebc01283d7070e 0x340e4845f07e6 0x19a2006c04d0016 0x6641ee803103e2) (w 0x11340e4827913ee 0x57c00680690076 0xb41e1800b0012 0x1ca012c037005e))) (q (q (w 0xfcc295802b0ae2 0xcc01284fb0136 0xdc016804d001a 0xbc005800902be) (w 0x204107400d8786 0x19cc00780890016 0x12c1e88009000e 0x214163800d006e)) (q (w 0x3c258804d003a 0x10200ec00d006e 0x275c00e80430a52 0x2c258805514f2) (w 0x7601b800d001e 0x74012c4b11511 0xdc006800f0016 0x34001802e801b)))))) (q (q (q (q (q (w 0x299c28680268007 0x76006800900c6 0xc00e800f0049 0x6400682170016) (w 0x14440de40038022 0x2400380030cda 0x362a680108017 0x2400386730016)) (q (w 0x4428582e08017 0x3e00c80030d9a 0x142c00780670021 0x3e00180190d9a) (w 0x641e180350021 0xa007c00f0016 0x86c379401d82da 0x5600180150012))) (q (q (w 0x81a012c3710de5 0x1e52013c003007a 0xd041888313002e 0x9340fe868f0e7e) (w 0x9c6488c310aaa 0x74001803d0032 0x315a00ac011002a 0x2c404801f00d2)) (q (w 0x5e00a80270012 0x17c0d9806901b5 0x155c1b9819914f2 0xc01e800b0962) (w 0x4400a8017004e 0x1004048801e802f 0x19b40fe82070022 0x5c32e865f0cde)))) (q (q (q (w 0xf40058009002a 0x5a404340158006 0xc01e81a2802f 0x2404385571366) (w 0x4a00ac011002a 0xa009c0030372 0xa1c061401d8046 0x1754548830f105a)) (q (w 0x1a841a085710ad6 0x9142958a4500a2 0x26c1f984fb0c1e 0x1bcc0e4845f180e) (w 0x742aa8c311092 0xf0c004815f0026 0x54001800f0042 0x17b42c740138016))) (q (q (w 0x2d7c27e8167123a 0x10842588a891282 0xf0c0af8a010d4a 0x24009801d89ae) (w 0x4400a800f0016 0x19ac28a821a8027 0x7400880030026 0x54007800b0012)) (q (w 0x299c06680108007 0xa740a9401380c6 0x2540e882a700ba 0xa3457887c30842) (w 0x291400984d702ce 0x58c3d782ef07f6 0x5400780090b5e 0xe001815d0016))))) (q (q (q (q (w 0x1af432d80390009 0x2e00180190012 0xc49180890049 0xa64374400f8012) (w 0x3c55280090006 0x2437786f50b22 0xc491808d0016 0x4e00182b0801f)) (q (w 0x12c09783671795 0x198c00985550cd6 0x14334866d0cde 0x240018923001e) (w 0x132a005c4b10016 0x199c24c83670092 0x155433583370366 0xf8c00581fd040e))) (q (q (w 0x198c33786690cda 0x12c4046800f000a 0x4400189230012 0x3600686728017) (w 0x5a007c0090f5d 0xadc00189eb0a12 0x81a005c00b0012 0x20ac0048007001a)) (q (w 0x1e00480070006 0xc1400180090009 0x1400482e4800b 0x132401480058006) (w 0x11a002c0050cd6 0x135c00c80090106 0x245f8400d8016 0x1c002800d011e)))) (q (q (w 0x2400040138006 0xc0068baf0006 0x440098007000a 0x2a5c12585ac8003) (w 0x1974005801b0bf6 0xc33180090cbe 0x40038005001a 0x2402b80018022)) (w 0x1c001801a800b 0x3c008800b000a 0x2 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h95 h97 h109 h112 h114 h119 h123 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1043,(R Z2058 u112 112),Z3901⟩,⟨Z333,Z1235,Z2331,Z3993⟩,⟨Z593,Z1442,(R u126 Z2799 126),Z4091⟩,⟨Z795,(R Z1794 u97 97),(R u126 (R u125 Z3209 125) 126),Z795⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1120 82),(R u98 Z2154 98),Z3923⟩,⟨Z402,(R u82 Z1329 82),(R Z2456 u176 176),(R Z4018 u93 93)⟩,⟨Z614,(R u126 Z1542 126),(R Z2884 u184 184),(R Z4119 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,(R (R u63 (R Z3247 u61 61) 63) u191 191),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1180 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),(R Z3945 u93 93)⟩,⟨Z486,(R (R Z1390 u95 95) u123 123),(R Z2616 u179 179),Z4039⟩,⟨Z702,(R Z1631 u160 160),(R Z2991 u62 62),(R Z4143 u117 117)⟩,⟨Z941,Z1955,Z3493,Z941⟩⟩,⟨⟨Z293,Z1214,Z2253,(R Z3967 u79 79)⟩,⟨Z525,Z1423,Z2690,(R (R Z4060 u93 93) u117 117)⟩,⟨Z779,(R u98 Z1736 98),Z3071,Z779⟩,⟨(R u82 Z997 82),Z2016,Z3691,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1074 u93 93) u117 117),Z2070,Z3907⟩,⟨(R Z347 u79 79),(R (R Z1283 u93 93) u121 121),(R u126 Z2374 126),(R Z3998 u109 109)⟩,⟨Z597,(R (R Z1470 u61 61) u157 157),(R u63 Z2814 63),(R Z4104 u109 109)⟩,⟨Z815,(R u98 Z1827 98),(R u126 (R u125 Z3213 125) 126),Z815⟩⟩,⟨⟨(R u65 Z130 65),Z1148,(R u98 Z2163 98),Z3929⟩,⟨Z406,Z1337,(R Z2460 u176 176),Z4023⟩,⟨Z618,(R u63 Z1560 63),Z2904,(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z903 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R u63 Z3272 63),(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1187,(R (R Z2221 u111 111) u123 123),(R Z3951 u109 109)⟩,⟨Z504,Z1395,(R Z2643 u119 119),Z4044⟩,⟨Z718,Z1649,(R u126 Z3010 126),(R Z4155 u121 121)⟩,⟨Z952,(R Z1979 u167 167),Z3505,Z952⟩⟩,⟨⟨Z300,Z1218,Z2265,(R (R Z3972 u79 79) u112 112)⟩,⟨Z536,Z1427,(R Z2699 u114 114),Z4067⟩,⟨Z783,Z1763,(R Z3096 u188 188),Z783⟩,⟨(R u82 Z1007 82),Z2025,Z3813,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1103 82),(R (R Z2112 u97 97) u109 109),(R Z3913 u117 117)⟩,⟨Z382,(R u18 Z1297 18),(R u63 Z2388 63),Z4006⟩,⟨Z601,Z1501,(R u63 Z2821 63),(R Z4109 u117 117)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1837 98),(R u63 Z3233 63),(R (R Z826 u79 79) u112 112)⟩⟩,⟨⟨Z184,(R Z1155 u151 151),Z2180,(R Z3935 u117 117)⟩,⟨(R u65 Z441 65),(R Z1363 u155 155),(R (R (R (R Z2539 u97 97) u114 114) u117 117) u121 121),Z4028⟩,⟨Z630,(R u63 Z1568 63),(R (R Z2910 u119 119) u128 128),(R (R Z4130 u109 109) u121 121)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1936 98),Z3318,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨Z244,Z1197,Z2229,Z3957⟩,⟨(R Z510 u66 66),Z1401,Z2647,Z4048⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),(R u63 Z3024 63),(R Z4160 u117 117)⟩,⟨Z963,Z1991,Z3632,Z963⟩⟩,⟨⟨Z310,Z1225,Z2285,(R (R Z3978 u79 79) u121 121)⟩,⟨Z547,Z1432,(R (R Z2724 u61 61) u181 181),Z4071⟩,⟨Z787,Z1777,Z3117,Z787⟩,⟨(R u82 Z1011 82),Z2034,Z3854,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1113 82),(R u98 Z2145 98),Z3918⟩,⟨Z391,(R u82 Z1322 82),(R u63 Z2396 63),(R Z4011 u121 121)⟩,⟨Z610,Z1538,Z2859,(R Z4114 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),(R u63 Z3243 63),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z194,Z1167,Z2198,(R Z3940 u79 79)⟩,⟨(R u65 Z449 65),Z1369,(R u34 (R u18 Z2561 18) 34),Z4032⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u63 Z1573 63),(R (R Z2934 u61 61) u185 185),(R Z4137 u112 112)⟩,⟨Z934,(R u98 Z1943 98),Z3328,Z934⟩⟩,⟨⟨Z282,Z1210,Z2240,(R Z3963 u79 79)⟩,⟨Z518,Z1411,Z2679,(R Z4054 u93 93)⟩,⟨(R Z749 u143 143),(R u34 (R u1 Z1668 1) 34),(R u63 Z3031 63),(R Z749 u143 143)⟩,⟨Z967,(R (R Z2009 u111 111) u119 119),Z3641,Z967⟩⟩,⟨⟨Z320,Z1229,(R (R Z2300 u61 61) u173 173),Z3984⟩,⟨(R Z559 u79 79),Z1438,(R Z2779 u62 62),(R Z4076 u121 121)⟩,⟨Z791,Z1789,(R Z3121 u123 123),Z791⟩,⟨Z1027,Z2044,Z3896,Z1027⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1046,(R Z2059 u112 112),(R Z3902 u93 93)⟩,⟨Z336,Z1248,Z2333,Z3994⟩,⟨Z594,Z1444,(R (R Z2802 u114 114) u117 117),(R Z4093 u117 117)⟩,⟨Z796,(R Z1795 u97 97),(R u126 (R u125 Z3210 125) 126),Z796⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1121 82),(R u98 Z2157 98),(R Z3924 u93 93)⟩,⟨Z403,(R u82 Z1331 82),(R Z2457 u176 176),Z4019⟩,⟨Z615,(R u126 Z1545 126),Z2897,Z4120⟩,⟨(R u18 (R Z900 u2 2) 18),Z1875,(R u63 Z3269 63),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1181 u95 95) u119 119),(R Z2218 u111 111),Z3946⟩,⟨Z491,(R (R Z1392 u95 95) u123 123),Z2630,(R Z4040 u109 109)⟩,⟨Z703,Z1643,(R u126 Z3003 126),(R Z4147 u121 121)⟩,⟨Z948,Z1958,Z3495,Z948⟩⟩,⟨⟨(R Z295 u66 66),Z1215,Z2257,(R Z3969 u79 79)⟩,⟨Z529,Z1424,Z2691,(R Z4061 u93 93)⟩,⟨Z780,(R u98 Z1739 98),Z3079,Z780⟩,⟨(R u82 Z998 82),Z2019,Z3756,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1076,Z2076,(R Z3908 u109 109)⟩,⟨(R Z348 u79 79),(R (R Z1286 u93 93) u121 121),(R u126 Z2375 126),(R Z3999 u112 112)⟩,⟨Z598,(R (R Z1471 u61 61) u157 157),(R u63 Z2815 63),(R Z4105 u112 112)⟩,⟨Z817,(R u98 Z1828 98),(R u126 Z3220 126),Z817⟩⟩,⟨⟨Z139,(R Z1151 u151 151),Z2166,(R Z3930 u109 109)⟩,⟨(R u65 Z434 65),Z1341,Z2488,(R Z4024 u109 109)⟩,⟨Z621,(R u63 Z1562 63),(R (R Z2906 u119 119) u128 128),(R Z4127 u109 109)⟩,⟨(R u82 Z906 82),Z1905,(R u63 Z3273 63),(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1190,(R (R Z2222 u111 111) u123 123),(R Z3952 u112 112)⟩,⟨(R Z506 u66 66),Z1398,(R Z2644 u123 123),(R Z4045 u117 117)⟩,⟨Z719,(R Z1653 u95 95),(R (R Z3015 u114 114) u121 121),Z4156⟩,⟨Z960,(R Z1982 u167 167),Z3521,Z960⟩⟩,⟨⟨Z302,Z1222,Z2269,(R Z3975 u79 79)⟩,⟨Z541,Z1428,Z2716,Z4068⟩,⟨Z784,Z1765,Z3111,Z784⟩,⟨(R u82 Z1008 82),Z2028,Z3817,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1107 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3914⟩,⟨Z385,(R u18 Z1299 18),(R u63 Z2390 63),(R Z4007 u117 117)⟩,⟨Z604,Z1502,(R u63 Z2823 63),Z4110⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1838 98),(R u63 Z3234 63),(R (R Z828 u79 79) u112 112)⟩⟩,⟨⟨Z185,Z1156,(R Z2191 u171 171),Z3936⟩,⟨(R u65 Z443 65),(R Z1364 u155 155),(R u34 (R u18 Z2551 18) 34),(R Z4029 u117 117)⟩,⟨Z632,(R u63 Z1569 63),(R Z2911 u128 128),(R Z4131 u109 109)⟩,⟨Z917,(R u98 Z1937 98),Z3319,Z917⟩⟩,⟨⟨Z275,Z1199,Z2230,(R Z3958 u121 121)⟩,⟨Z512,Z1403,Z2652,(R Z4050 u93 93)⟩,⟨Z723,(R (R Z1657 u95 95) u128 128),(R u63 Z3025 63),(R Z4162 u121 121)⟩,⟨Z964,(R (R Z2005 u111 111) u119 119),Z3633,Z964⟩⟩,⟨⟨Z314,Z1226,Z2294,(R Z3979 u79 79)⟩,⟨Z548,Z1433,(R (R Z2726 u61 61) u181 181),Z4073⟩,⟨Z788,Z1778,(R (R Z3118 u123 123) u128 128),Z788⟩,⟨(R u82 Z1012 82),Z2040,Z3866,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1114 82),(R u98 Z2148 98),(R Z3919 u79 79)⟩,⟨Z399,(R u82 Z1323 82),(R u63 Z2398 63),(R Z4012 u121 121)⟩,⟨Z611,(R u126 Z1539 126),Z2869,(R Z4115 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,(R u63 Z3244 63),(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1177 u95 95) u119 119),Z2200,Z3942⟩,⟨(R u65 Z450 65),Z1375,Z2594,(R Z4034 u93 93)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1606,(R (R Z2935 u61 61) u185 185),(R (R Z4138 u112 112) u121 121)⟩,⟨Z935,(R u98 Z1944 98),Z3424,Z935⟩⟩,⟨⟨Z287,Z1211,Z2241,(R Z3964 u79 79)⟩,⟨Z519,Z1412,Z2680,(R (R Z4055 u93 93) u109 109)⟩,⟨(R Z750 u143 143),(R u34 (R u1 Z1669 1) 34),(R u63 Z3035 63),(R Z750 u143 143)⟩,⟨Z969,(R (R Z2010 u111 111) u119 119),Z3644,Z969⟩⟩,⟨⟨Z329,Z1230,(R (R Z2302 u61 61) u173 173),(R Z3986 u93 93)⟩,⟨(R Z560 u79 79),Z1439,(R u126 Z2793 126),Z4077⟩,⟨Z792,Z1790,(R (R Z3122 u123 123) u128 128),Z792⟩,⟨Z1032,Z2047,(R Z3897 u79 79),Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1052,(R Z2063 u112 112),Z3903⟩,⟨Z342,Z1254,Z2342,Z3995⟩,⟨Z595,Z1446,(R u63 Z2808 63),(R Z4097 u121 121)⟩,⟨Z797,(R Z1796 u97 97),(R u126 (R u125 Z3211 125) 126),Z797⟩⟩,⟨⟨(R u65 Z128 65),Z1126,(R u98 Z2158 98),Z3925⟩,⟨Z404,(R u82 Z1332 82),(R Z2458 u176 176),Z4020⟩,⟨Z616,(R u126 Z1546 126),Z2898,(R Z4121 u121 121)⟩,⟨(R u82 Z901 82),Z1882,(R u63 Z3270 63),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1182,(R (R Z2219 u111 111) u123 123),Z3949⟩,⟨Z497,(R (R Z1393 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),(R Z4041 u112 112)⟩,⟨Z707,Z1644,(R u126 Z3004 126),(R Z4153 u117 117)⟩,⟨Z950,Z1961,Z3496,Z950⟩⟩,⟨⟨(R Z296 u66 66),Z1216,Z2258,(R Z3970 u79 79)⟩,⟨Z530,Z1425,(R Z2696 u114 114),(R (R Z4062 u93 93) u121 121)⟩,⟨Z781,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3093 u188 188),Z781⟩,⟨(R u82 Z999 82),Z2020,Z3765,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1081 18),Z2083,(R Z3909 u112 112)⟩,⟨(R Z352 u79 79),(R (R Z1287 u93 93) u121 121),(R (R Z2377 u109 109) u112 112),(R Z4000 u112 112)⟩,⟨Z599,(R (R Z1473 u61 61) u157 157),(R u63 Z2817 63),Z4106⟩,⟨Z820,(R u98 Z1829 98),(R u126 Z3221 126),Z820⟩⟩,⟨⟨Z172,(R Z1153 u151 151),Z2170,(R Z3931 u112 112)⟩,⟨(R u65 Z437 65),Z1350,Z2499,(R Z4025 u112 112)⟩,⟨Z622,(R u63 Z1563 63),(R (R Z2907 u119 119) u128 128),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z907 82),(R u34 Z1910 34),(R u63 Z3274 63),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1191,Z2223,Z3955⟩,⟨(R Z507 u66 66),Z1399,(R (R Z2645 u119 119) u123 123),Z4046⟩,⟨Z720,(R (R Z1654 u95 95) u128 128),(R u63 Z3019 63),(R Z4158 u117 117)⟩,⟨Z961,(R Z1983 u167 167),Z3602,Z961⟩⟩,⟨⟨Z308,Z1223,(R Z2271 u112 112),(R (R Z3976 u79 79) u117 117)⟩,⟨Z542,Z1429,(R (R Z2721 u61 61) u181 181),(R Z4069 u109 109)⟩,⟨Z785,Z1768,Z3112,Z785⟩,⟨(R u82 Z1009 82),Z2029,Z3823,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1108 82),(R (R (R Z2116 u97 97) u109 109) u121 121),(R Z3915 u121 121)⟩,⟨Z387,(R u82 Z1316 82),(R u63 Z2392 63),(R Z4008 u117 117)⟩,⟨Z605,Z1503,(R u63 Z2824 63),(R Z4111 u121 121)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),(R u63 Z3236 63),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1158,(R Z2193 u171 171),(R Z3937 u121 121)⟩,⟨(R u65 Z446 65),(R Z1366 u155 155),(R u34 (R u18 Z2557 18) 34),Z4030⟩,⟨Z633,(R u63 Z1571 63),Z2926,(R Z4135 u112 112)⟩,⟨Z922,(R u98 Z1938 98),Z3325,Z922⟩⟩,⟨⟨Z277,Z1200,Z2233,Z3959⟩,⟨Z513,Z1404,Z2655,(R Z4051 u93 93)⟩,⟨(R Z747 u143 143),(R u34 (R u1 Z1663 1) 34),(R u63 Z3029 63),Z4163⟩,⟨Z965,(R Z2007 u119 119),Z3635,Z965⟩⟩,⟨⟨Z315,Z1227,(R (R Z2297 u61 61) u173 173),Z3982⟩,⟨Z554,Z1436,Z2753,(R Z4074 u117 117)⟩,⟨Z789,Z1780,(R (R Z3119 u123 123) u128 128),Z789⟩,⟨Z1021,Z2041,Z3868,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1115 82),(R u98 Z2151 98),Z3921⟩,⟨Z400,(R u82 Z1325 82),(R u63 Z2401 63),Z4014⟩,⟨Z612,Z1540,(R Z2880 u184 184),Z4116⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,(R u63 Z3245 63),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1178 u119 119),Z2205,Z3943⟩,⟨(R u65 Z452 65),Z1381,Z2607,Z4035⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R Z1629 u160 160),(R (R Z2938 u61 61) u185 185),(R Z4139 u112 112)⟩,⟨Z936,(R u98 Z1948 98),Z3488,Z936⟩⟩,⟨⟨Z288,Z1212,Z2242,(R (R Z3965 u79 79) u93 93)⟩,⟨Z522,Z1413,Z2681,(R (R Z4056 u93 93) u112 112)⟩,⟨Z777,(R u34 (R Z1729 u2 2) 34),(R u63 Z3036 63),Z777⟩,⟨Z970,Z2011,Z3651,Z970⟩⟩,⟨⟨Z330,Z1231,Z2329,Z3987⟩,⟨(R Z564 u79 79),Z1440,(R u126 Z2794 126),Z4081⟩,⟨Z793,Z1791,(R Z3123 u128 128),Z793⟩,⟨Z1038,Z2053,Z3899,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1071 u93 93) u117 117),Z2064,Z3906⟩,⟨Z345,Z1264,Z2344,Z3996⟩,⟨Z596,(R (R Z1469 u61 61) u157 157),(R u63 Z2811 63),Z4103⟩,⟨Z814,(R u98 Z1826 98),(R u126 (R u125 Z3212 125) 126),Z814⟩⟩,⟨⟨(R u65 Z129 65),Z1129,(R u98 Z2161 98),Z3928⟩,⟨Z405,(R u82 Z1334 82),(R Z2459 u176 176),Z4022⟩,⟨Z617,(R u63 Z1557 63),Z2901,Z4122⟩,⟨(R u82 Z902 82),(R (R Z1901 u97 97) u117 117),(R u63 Z3271 63),(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1184,(R Z2220 u123 123),Z3950⟩,⟨Z498,Z1394,(R (R Z2642 u119 119) u123 123),Z4042⟩,⟨Z714,Z1646,Z3007,Z4154⟩,⟨Z951,Z1974,Z3498,Z951⟩⟩,⟨⟨(R Z298 u66 66),Z1217,Z2259,(R (R Z3971 u79 79) u109 109)⟩,⟨Z531,Z1426,(R Z2697 u114 114),(R Z4063 u93 93)⟩,⟨Z782,Z1746,(R Z3094 u188 188),Z782⟩,⟨(R u82 Z1000 82),Z2021,Z3810,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1083 18),Z2094,Z3912⟩,⟨Z381,Z1288,(R u63 Z2385 63),Z4005⟩,⟨Z600,Z1500,(R u63 Z2820 63),Z4108⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1836 98),(R (R u126 Z3229 126) u128 128),(R (R Z825 u79 79) u112 112)⟩⟩,⟨⟨Z176,(R Z1154 u151 151),Z2173,Z3934⟩,⟨(R u65 Z440 65),Z1351,Z2512,Z4026⟩,⟨Z628,(R u63 Z1566 63),(R (R Z2909 u119 119) u128 128),(R Z4129 u109 109)⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z3317,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1192,Z2228,(R Z3956 u117 117)⟩,⟨(R Z509 u66 66),Z1400,(R (R Z2646 u119 119) u123 123),(R Z4047 u121 121)⟩,⟨Z721,(R (R Z1655 u95 95) u128 128),(R u63 Z3023 63),(R (R Z4159 u117 117) u121 121)⟩,⟨Z962,(R Z1984 u167 167),Z3613,Z962⟩⟩,⟨⟨Z309,Z1224,(R Z2275 u112 112),(R Z3977 u79 79)⟩,⟨Z546,Z1430,(R (R Z2722 u61 61) u181 181),(R Z4070 u112 112)⟩,⟨Z786,Z1770,Z3113,Z786⟩,⟨(R u82 Z1010 82),Z2031,Z3848,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1109 82),Z2117,Z3916⟩,⟨Z388,(R u82 Z1319 82),(R u63 Z2394 63),Z4010⟩,⟨Z606,(R Z1525 u62 62),(R u63 Z2826 63),Z4112⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),(R u63 Z3241 63),(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1161,(R Z2195 u171 171),Z3938⟩,⟨(R u65 Z447 65),(R Z1367 u155 155),(R u34 (R u18 Z2560 18) 34),(R Z4031 u121 121)⟩,⟨Z634,(R u63 Z1572 63),(R (R Z2933 u61 61) u185 185),(R (R Z4136 u112 112) u117 117)⟩,⟨Z926,(R u98 Z1942 98),Z3327,Z926⟩⟩,⟨⟨Z281,Z1202,Z2236,(R Z3962 u79 79)⟩,⟨Z517,Z1406,Z2678,(R Z4053 u93 93)⟩,⟨(R Z748 u143 143),(R u34 (R u1 Z1666 1) 34),(R u63 Z3030 63),(R Z4165 u121 121)⟩,⟨Z966,(R (R Z2008 u111 111) u119 119),Z3639,Z966⟩⟩,⟨⟨Z318,Z1228,(R (R Z2299 u61 61) u173 173),Z3983⟩,⟨Z558,Z1437,Z2756,Z4075⟩,⟨Z790,Z1781,(R (R Z3120 u123 123) u128 128),Z790⟩,⟨Z1023,Z2043,Z3895,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1119 82),(R u98 Z2152 98),Z3922⟩,⟨Z401,(R u82 Z1328 82),(R u63 Z2402 63),Z4017⟩,⟨Z613,(R u126 Z1541 126),(R Z2881 u184 184),Z4118⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R u63 Z3246 63),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1179 u95 95) u119 119),Z2211,Z3944⟩,⟨Z455,(R (R Z1389 u95 95) u123 123),(R Z2615 u179 179),Z4038⟩,⟨Z681,(R Z1630 u160 160),Z2965,Z4141⟩,⟨Z940,(R u98 Z1950 98),Z3491,Z940⟩⟩,⟨⟨Z289,Z1213,Z2252,(R Z3966 u79 79)⟩,⟨Z524,Z1421,Z2682,(R Z4059 u93 93)⟩,⟨Z778,(R u98 Z1735 98),(R u63 Z3037 63),Z778⟩,⟨(R u18 Z972 18),Z2013,Z3670,(R u18 Z972 18)⟩⟩,⟨⟨Z332,Z1234,Z2330,Z3988⟩,⟨Z565,Z1441,Z2795,(R Z4083 u109 109)⟩,⟨Z794,Z1792,(R u126 (R u125 Z3208 125) 126),Z794⟩,⟨Z1039,Z2056,Z3900,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
