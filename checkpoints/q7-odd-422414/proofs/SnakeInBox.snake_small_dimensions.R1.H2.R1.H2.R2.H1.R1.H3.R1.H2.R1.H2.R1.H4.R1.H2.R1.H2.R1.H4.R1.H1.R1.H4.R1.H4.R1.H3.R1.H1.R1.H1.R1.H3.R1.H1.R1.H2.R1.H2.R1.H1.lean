import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2567623 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 4058707078566841499662) (lf 1490998) (lf 17314168838)) (node (lf 121508719730837) (lf 123709622509769) (lf 121508719730837) (lf 121508719730837)) (node (lf 11611234445) (lf 495452590436827174) (lf 11611234445) (lf 11611234445)) (node (lf 1116994424494424216) (lf 8121131123) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 7674638247921714299016) (lf 132505178595533) (lf 133053390143546) (lf 7674638247921714299016)) (node (lf 53328528777233) (lf 120960977617050) (lf 53328528777233) (lf 53328528777233)) (node (lf 1450033) (lf 1925227) (lf 1450033) (lf 1450033)) (node (lf 4094074909) (lf 1007707) (lf 4094074909) (lf 4094074909))) (node (node (lf 1237015) (lf 14698586323) (lf 131955220676686) (lf 1237015)) (node (lf 30239724216359) (lf 995415378645057692) (lf 30239724216359) (lf 30239724216359)) (node (lf 12550856883) (lf 130307833036972) (lf 12550856883) (lf 12550856883)) (node (lf 127007486189767) (lf 67077592039486) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 7969822190145161576596) (lf 423386749323493398) (lf 136354475212896) (lf 7969822190145161576596)) (node (lf 15637815465) (lf 123709890896033) (lf 15637815465) (lf 15637815465)) (node (lf 101167352135846) (lf 16175177937) (lf 101167352135846) (lf 101167352135846)) (node (lf 129206509478091) (lf 119856968712216) (lf 129206509478091) (lf 129206509478091)))) (node (node (node (lf 94568470151309) (lf 114912858267791) (lf 126456051843126) (lf 94568470151309)) (node (lf 8117414155484147122316) (lf 119311441666201) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 127558852821190) (lf 12684992653) (lf 12684992653)) (node (lf 4501284810151336165402) (lf 134706416484532) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 1269909) (lf 132505178595473) (lf 1785946) (lf 1269909)) (node (lf 15100813469) (lf 6510321755) (lf 15100813469) (lf 15100813469)) (node (lf 97318524493969) (lf 130307900137643) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916332548252) (lf 8255332411) (lf 103916332548252) (lf 103916332548252))) (node (node (lf 14429659287) (lf 16309215443) (lf 133055269191766) (lf 14429659287)) (node (lf 127005338443943) (lf 6510338127) (lf 127005338443943) (lf 127005338443943)) (node (lf 12416622771) (lf 7584211023) (lf 12416622771) (lf 12416622771)) (node (lf 126457663258823) (lf 16644964576) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1286299) (lf 972895731106496662) (lf 136354877866086) (lf 1286299)) (node (lf 58827026571307) (lf 15101206689) (lf 58827026571307) (lf 58827026571307)) (node (lf 1515577) (lf 1990771) (lf 1515577) (lf 1515577)) (node (lf 128656686547147) (lf 100066027552796) (lf 128656686547147) (lf 128656686547147)))) (node (node (node (lf 43433863553039) (lf 114363102445710) (lf 1523770) (lf 43433863553039)) (node (lf 87971266216078) (lf 9150593986187708924056) (lf 87971266216078) (lf 87971266216078)) (node (lf 4058562945234340462606) (lf 66528037642343) (lf 4058562945234340462606) (lf 4058562945234340462606)) (node (lf 102816351084699) (lf 66528238829624) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1466519) (lf 132505178546321) (lf 1966192) (lf 1466519)) (node (lf 123705863938193) (lf 123709890978005) (lf 123705863938193) (lf 123705863938193)) (node (lf 1080961228892078224) (lf 1062978719843958954) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 4228309039) (lf 67077994676284) (lf 4228309039) (lf 4228309039))) (node (node (lf 1761431) (lf 16443416787) (lf 128657491050586) (lf 1761431)) (node (lf 126455515512999) (lf 1843297) (lf 126455515512999) (lf 126455515512999)) (node (lf 12416622741) (lf 7449960495) (lf 12416622741) (lf 12416622741)) (node (lf 15638012103) (lf 102264245534736) (lf 15638012103) (lf 15638012103))) (node (node (lf 14698127515) (lf 1777753) (lf 136355548954736) (lf 14698127515)) (node (lf 129205167038635) (lf 133606435250403) (lf 129205167038635) (lf 129205167038635)) (node (lf 101717107875993) (lf 549502933931802674) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832738507) (lf 123155772080156) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13892968591) (lf 53331750412305) (lf 123157785346106) (lf 13892968591)) (node (lf 10335993998) (lf 4501428942933745811482) (lf 10335993998) (lf 10335993998)) (node (lf 96768768688294) (lf 136904835915977) (lf 96768768688294) (lf 96768768688294)) (node (lf 103366643761306) (lf 16711884985) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1728691) (lf 63228026216531) (lf 119860592590926) (lf 1728691)) (node (lf 1482921) (lf 121510733389981) (lf 1482921) (lf 1482921)) (node (lf 12282405043) (lf 7584194667) (lf 12282405043) (lf 12282405043)) (node (lf 14228750536) (lf 1007679) (lf 14228750536) (lf 14228750536))) (node (node (lf 101715631349911) (lf 16443482325) (lf 126458870415456) (lf 101715631349911)) (node (lf 12416524455) (lf 436900847076114464) (lf 12416524455) (lf 12416524455)) (node (lf 1499191) (lf 1974385) (lf 1499191) (lf 1499191)) (node (lf 15638012041) (lf 102264782405656) (lf 15638012041) (lf 15638012041))) (node (node (lf 14698373275) (lf 66526963769369) (lf 14698373275) (lf 14698373275)) (node (lf 128655344107691) (lf 1892455) (lf 128655344107691) (lf 128655344107691)) (node (lf 136901614182553) (lf 134156727763122) (lf 136901614182553) (lf 136901614182553)) (node (lf 14027432077) (lf 126455514972206) (lf 14027432077) (lf 14027432077))))) (node (node (node (node (lf 109962438246537) (lf 4058707078566841466894) (lf 113261912113206) (lf 109962438246537)) (node (lf 8117288054694580748428) (lf 136904298930391) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 128108608643271) (lf 15906218155) (lf 15906218155)) (node (lf 1531963) (lf 136905641320661) (lf 1531963) (lf 1531963))) (node (node (lf 7674638256168252850312) (lf 114912858316945) (lf 136351925076026) (lf 7674638256168252850312)) (node (lf 53328528744465) (lf 120960977551514) (lf 53328528744465) (lf 53328528744465)) (node (lf 62125695688721) (lf 4501501009324950503466) (lf 62125695688721) (lf 62125695688721)) (node (lf 103916399665309) (lf 1007675) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 47832447000599) (lf 16309199059) (lf 133054732320846) (lf 47832447000599)) (node (lf 30239724199943) (lf 1008927826794610844) (lf 30239724199943) (lf 30239724199943)) (node (lf 133603213631667) (lf 131957301805228) (lf 133603213631667) (lf 133603213631667)) (node (lf 127008023060679) (lf 2040049) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 7969822186296669536392) (lf 119311441748167) (lf 128658296356966) (lf 7969822186296669536392)) (node (lf 12416524425) (lf 15101304993) (lf 12416524425) (lf 12416524425)) (node (lf 101167352135830) (lf 16175145169) (lf 101167352135830) (lf 101167352135830)) (node (lf 129207314784459) (lf 123155503644696) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 112161729937549) (lf 113813078204559) (lf 131953610063926) (lf 112161729937549)) (node (lf 8117414157133615890572) (lf 9150593986187843240136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 127558852821158) (lf 15906349229) (lf 15906349229)) (node (lf 4501284809600976371738) (lf 136355885252788) (lf 4501284809600976371738) (lf 4501284809600976371738))) (node (node (lf 1466517) (lf 123709085556881) (lf 1835104) (lf 1466517)) (node (lf 10805780625) (lf 53332555816989) (lf 10805780625) (lf 10805780625)) (node (lf 132503030849705) (lf 129207851638955) (lf 132503030849705) (lf 132503030849705)) (node (lf 103915929829532) (lf 8255266907) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 12282175639) (lf 16309248211) (lf 136353804124246) (lf 12282175639)) (node (lf 127005875314855) (lf 6376087639) (lf 127005875314855) (lf 127005875314855)) (node (lf 12685058227) (lf 7584210991) (lf 12685058227) (lf 12685058227)) (node (lf 126458200129735) (lf 3162371) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 12550643867) (lf 118761685926038) (lf 131957099724906) (lf 12550643867)) (node (lf 58827026554891) (lf 1013430876934635680) (lf 58827026554891) (lf 58827026554891)) (node (lf 66524279136281) (lf 64329148555347) (lf 66524279136281) (lf 66524279136281)) (node (lf 128657491853515) (lf 1277980) (lf 128657491853515) (lf 128657491853515)))) (node (node (node (lf 11745239183) (lf 113813011087502) (lf 113262180548666) (lf 11745239183)) (node (lf 10738679958) (lf 1794139) (lf 10738679958) (lf 10738679958)) (node (lf 97318524510375) (lf 136905372803303) (lf 97318524510375) (lf 97318524510375)) (node (lf 846779546229620890) (lf 66527433523256) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 1728663) (lf 8265082710607389065360) (lf 1982578) (lf 1728663)) (node (lf 1008894837687255184) (lf 123709890977997) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1466419) (lf 129758144315562) (lf 1466419) (lf 1466419)) (node (lf 1679561) (lf 67077457805372) (lf 1679561) (lf 1679561))) (node (node (lf 14429905047) (lf 14832836821) (lf 131956025983066) (lf 14429905047)) (node (lf 126456052383911) (lf 53332555800657) (lf 126456052383911) (lf 126456052383911)) (node (lf 16443187381) (lf 7449927759) (lf 16443187381) (lf 16443187381)) (node (lf 13490512009) (lf 1179664) (lf 13490512009) (lf 13490512009))) (node (node (lf 120409073885339) (lf 66526963769431) (lf 136355683172466) (lf 120409073885339)) (node (lf 129205167055019) (lf 15705358563) (lf 129205167055019) (lf 129205167055019)) (node (lf 136901614297257) (lf 549502383035138098) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480331) (lf 128653330300956) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 113261375783055) (lf 62127843434513) (lf 126456320278586) (lf 113261375783055)) (node (lf 1318945) (lf 4501428942383386017818) (lf 1318945) (lf 1318945)) (node (lf 96768768688270) (lf 136904835915945) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816283967642) (lf 1121530463204868280) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 945853788618670228) (lf 133605092925651) (lf 123159127523406) (lf 945853788618670228)) (node (lf 1482925) (lf 1008927827197329612) (lf 1482925) (lf 1482925)) (node (lf 12550840499) (lf 132507057873101) (lf 12550840499) (lf 12550840499)) (node (lf 1630279) (lf 909407) (lf 1630279) (lf 1630279))) (node (node (lf 119307817394327) (lf 1761367) (lf 128657893703776) (lf 119307817394327)) (node (lf 11342766217) (lf 436900846807679008) (lf 11342766217) (lf 11342766217)) (node (lf 279253966913847318) (lf 508967238280806448) (lf 279253966913847318) (lf 279253966913847318)) (node (lf 1663051) (lf 1245208) (lf 1663051) (lf 1663051))) (node (node (lf 14698373275) (lf 123709622509781) (lf 14698373275) (lf 14698373275)) (node (lf 128655344124075) (lf 495453140528414790) (lf 128655344124075) (lf 128655344124075)) (node (lf 1116994424628740264) (lf 1099011914909499570) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15906611405) (lf 128654538260526) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 109962438312073) (lf 4058707078016750108686) (lf 119858981978166) (lf 109962438312073)) (node (lf 8117414157133615939732) (lf 123709622509721) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 128108608413863) (lf 12685025453) (lf 12685025453)) (node (lf 33539064422427) (lf 136905641320629) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 7674638256168252833928) (lf 123709085573321) (lf 1687630) (lf 7674638256168252833928)) (node (lf 10805813401) (lf 120410617757850) (lf 10805813401) (lf 10805813401)) (node (lf 97318524526737) (lf 4501501008774590709802) (lf 97318524526737) (lf 97318524526737)) (node (lf 103916399599773) (lf 8255332459) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 1253527) (lf 133605361377491) (lf 136353267253326) (lf 1253527)) (node (lf 56628540203047) (lf 6510338139) (lf 56628540203047) (lf 56628540203047)) (node (lf 16308953267) (lf 7584211051) (lf 16308953267) (lf 16308953267)) (node (lf 127008023109831) (lf 2040033) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1269787) (lf 118211661586583) (lf 131956831289446) (lf 1269787)) (node (lf 15637881001) (lf 123709622460577) (lf 15637881001) (lf 15637881001)) (node (lf 101167352037526) (lf 16175145137) (lf 101167352037526) (lf 101167352037526)) (node (lf 129207314800843) (lf 126454038577176) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 112161730035853) (lf 114363102478534) (lf 133053121708086) (lf 112161730035853)) (node (lf 10805797007) (lf 8265118743802991411352) (lf 10805797007) (lf 10805797007)) (node (lf 1433647) (lf 127558852591782) (lf 1433647) (lf 1433647)) (node (lf 103916399648939) (lf 2039929) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1728661) (lf 132505178579089) (lf 1884262) (lf 1728661)) (node (lf 15100813465) (lf 6241869853) (lf 15100813465) (lf 15100813465)) (node (lf 132503030849681) (lf 129758144512202) (lf 132503030849681) (lf 132503030849681)) (node (lf 4228341815) (lf 8255135803) (lf 4228341815) (lf 4228341815))) (node (node (lf 14429659287) (lf 14564368595) (lf 123159932829786) (lf 14429659287)) (node (lf 127005875364007) (lf 6376087631) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443154611) (lf 7449960551) (lf 16443154611) (lf 16443154611)) (node (lf 14027399367) (lf 3178789) (lf 14027399367) (lf 14027399367))) (node (node (lf 14698127515) (lf 118761685827734) (lf 133056611369066) (lf 14698127515)) (node (lf 102816082665643) (lf 1859683) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107974297) (lf 549502933931933778) (lf 101717107974297) (lf 101717107974297)) (node (lf 128657491869899) (lf 113260167282716) (lf 128657491869899) (lf 128657491869899)))) (node (node (node (lf 13892722831) (lf 1712209) (lf 117660227125306) (lf 13892722831)) (node (lf 10738679950) (lf 4501428942933745877066) (lf 10738679950) (lf 10738679950)) (node (lf 97318524477583) (lf 132506789404873) (lf 97318524477583) (lf 97318524477583)) (node (lf 103366643826858) (lf 16712114393) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1466523) (lf 8855446076609772716176) (lf 2031736) (lf 1466523)) (node (lf 160532187676712) (lf 123709890977949) (lf 160532187676712) (lf 160532187676712)) (node (lf 63225878470707) (lf 129207784521898) (lf 63225878470707) (lf 63225878470707)) (node (lf 1745097) (lf 1007727) (lf 1745097) (lf 1745097))) (node (node (lf 14429905047) (lf 16443449557) (lf 133055537627226) (lf 14429905047)) (node (lf 126456052433063) (lf 436900847076180048) (lf 126456052433063) (lf 126456052433063)) (node (lf 12685058197) (lf 7449927727) (lf 12685058197) (lf 12685058197)) (node (lf 14564335817) (lf 119856431841296) (lf 14564335817) (lf 14564335817))) (node (node (lf 1532059) (lf 53332287348761) (lf 1532059) (lf 1532059)) (node (lf 102266259734699) (lf 16242229475) (lf 102266259734699) (lf 102266259734699)) (node (lf 136901614297241) (lf 134156727894226) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832771277) (lf 136349911810076) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1187857) (lf 62128917192721) (lf 128655343566906) (lf 1187857)) (node (lf 18143888220177) (lf 121510733439179) (lf 18143888220177) (lf 18143888220177)) (node (lf 96768768655502) (lf 1117020816129196200) (lf 96768768655502) (lf 96768768655502)) (node (lf 1548349) (lf 1007731) (lf 1548349) (lf 1548349))) (node (node (lf 12147990677) (lf 14430150867) (lf 126457662455886) (lf 12147990677)) (node (lf 12081004712) (lf 1008927827197329564) (lf 12081004712) (lf 12081004712)) (node (lf 133603213615283) (lf 132507057873069) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687948871) (lf 909375) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 119309428007061) (lf 423386749323591750) (lf 131956428636256) (lf 119309428007061)) (node (lf 15637749927) (lf 15101305049) (lf 15637749927) (lf 15637749927)) (node (lf 101717107957927) (lf 508967238012370992) (lf 101717107957927) (lf 101717107957927)) (node (lf 58829979639883) (lf 113259898847256) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 103914654638229) (lf 136903762043093) (lf 103914654638229) (lf 103914654638229)) (node (lf 11879686315) (lf 495453140528414758) (lf 11879686315) (lf 11879686315)) (node (lf 1116994424628740248) (lf 133605831098546) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 8707854109071898132620) (lf 131953073193006) (lf 8707854109071898132620) (lf 8707854109071898132620))))) (node (node (node (node (lf 112710479126669) (lf 114912858300559) (lf 123157516910646) (lf 112710479126669)) (node (lf 8117414157133615939724) (lf 136903762043081) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906250925) (lf 127008828350631) (lf 15906250925) (lf 15906250925)) (node (lf 4501284810151336230938) (lf 134706483601589) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 1237141) (lf 132505178595529) (lf 1753174) (lf 1237141)) (node (lf 10805813393) (lf 1810525) (lf 10805813393) (lf 10805813393)) (node (lf 132503030849709) (lf 130307900334251) (lf 132503030849709) (lf 132503030849709)) (node (lf 103916332548268) (lf 8255332443) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 12282175639) (lf 14698602707) (lf 123159664394326) (lf 12282175639)) (node (lf 100617059377319) (lf 6510338135) (lf 100617059377319) (lf 100617059377319)) (node (lf 16308986035) (lf 7584211047) (lf 16308986035) (lf 16308986035)) (node (lf 117661570236615) (lf 1974497) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 50031738724379) (lf 118761685926086) (lf 133056342933606) (lf 50031738724379)) (node (lf 1400875) (lf 15101272225) (lf 1400875) (lf 1400875)) (node (lf 100617260679318) (lf 1085497268139327664) (lf 100617260679318) (lf 100617260679318)) (node (lf 119860593524939) (lf 136349643374616) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 1171471) (lf 114363102478478) (lf 136351656640566) (lf 1171471)) (node (lf 10805764239) (lf 9150562459341049888920) (lf 10805764239) (lf 10805764239)) (node (lf 4058562945784431820814) (lf 127008761233574) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 103916399583387) (lf 66528238960696) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 1269911) (lf 123709085524113) (lf 1917034) (lf 1269911)) (node (lf 15100813457) (lf 6510321693) (lf 15100813457) (lf 15100813457)) (node (lf 1080961229026328744) (lf 129758144512170) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 4228341807) (lf 67077994807388) (lf 4228341807) (lf 4228341807))) (node (node (lf 1499287) (lf 14832804051) (lf 126458467762266) (lf 1499287)) (node (lf 100067236446375) (lf 6376054863) (lf 100067236446375) (lf 100067236446375)) (node (lf 12685090997) (lf 7449960527) (lf 12685090997) (lf 12685090997)) (node (lf 14564270279) (lf 3187075) (lf 14564270279) (lf 14564270279))) (node (node (lf 12550643867) (lf 118211594469526) (lf 136355146301546) (lf 12550643867)) (node (lf 129204361732267) (lf 63229100089443) (lf 129204361732267) (lf 129204361732267)) (node (lf 136901614297269) (lf 549502933931933746) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432139) (lf 119857237147676) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 113811198713999) (lf 62128917192783) (lf 119859250413626) (lf 113811198713999)) (node (lf 10738647182) (lf 4501428942933745877018) (lf 10738647182) (lf 10738647182)) (node (lf 96218744414351) (lf 132506789404841) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366643826842) (lf 16712114361) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1728667) (lf 1728595) (lf 117661569302606) (lf 1728667)) (node (lf 1417385) (lf 121510733455517) (lf 1417385) (lf 1417385)) (node (lf 102816619602099) (lf 1941613) (lf 102816619602099) (lf 102816619602099)) (node (lf 1745101) (lf 1007711) (lf 1745101) (lf 1745101))) (node (node (lf 1253401) (lf 14564368533) (lf 136354072559706) (lf 1253401)) (node (lf 11879653543) (lf 436900847076180000) (lf 11879653543) (lf 11879653543)) (node (lf 16443220149) (lf 7449731119) (lf 16443220149) (lf 16443220149)) (node (lf 15638077641) (lf 100065759117336) (lf 15638077641) (lf 15638077641))) (node (node (lf 1794203) (lf 66526426882073) (lf 1794203) (lf 1794203)) (node (lf 128654538801323) (lf 16242262243) (lf 128654538801323) (lf 128654538801323)) (node (lf 136901614280857) (lf 134156727894194) (lf 136901614280857) (lf 136901614280857)) (node (lf 15906513101) (lf 1425454) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 114910844690577) (lf 123709085573325) (lf 131953878499386) (lf 114910844690577)) (node (lf 53328528777241) (lf 120960977617098) (lf 53328528777241) (lf 53328528777241)) (node (lf 96218677297294) (lf 1117024664621220008) (lf 96218677297294) (lf 96218677297294)) (node (lf 4094124061) (lf 1007723) (lf 4094124061) (lf 4094124061))) (node (node (lf 954862087519273109) (lf 133605361361107) (lf 128656685744206) (lf 954862087519273109)) (node (lf 1368103) (lf 1008927827197264028) (lf 1368103) (lf 1368103)) (node (lf 16308936883) (lf 130307900154029) (lf 16308936883) (lf 16308936883)) (node (lf 118211393167559) (lf 778303) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 119309428072601) (lf 423386749323591702) (lf 133055940280416) (lf 119309428072601)) (node (lf 12416589993) (lf 123709890961569) (lf 12416589993) (lf 12416589993)) (node (lf 101717107859607) (lf 16175177961) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410416455883) (lf 117657945423896) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 121508719763613) (lf 119311441764505) (lf 121508719763613) (lf 121508719763613)) (node (lf 12684992683) (lf 495453140528185382) (lf 12684992683) (lf 12684992683)) (node (lf 1116994424628641944) (lf 2007157) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1695823) (lf 102266795671606) (lf 1695823) (lf 1695823))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfda23ac24504cd 0x10f2091c3d30246 0x6e223bc3470692 0x734107447983aa) (w 0xd2c1fc447b8426 0xd541fe43f988ca 0xf921fcc3f9068e 0xbc0cb43e584f2)) (q (w 0x5c111820e88fb 0x11a41f2845888ff 0x1206032819687cb 0x6e2241c2f10611) (w 0xeb41e042898512 0x121e06c8162890b 0x11e2244c1e5053d 0x122e108847983de))) (q (q (w 0x1236023814502c5 0x58a247c0f3023d 0x1a404a44918286 0x25c01780948927) (w 0x125e1398390892b 0x51c24cc075032d 0x12760d783f68937 0x119224fc24b03d5)) (q (w 0xa82250c345069a 0x122c10944a380ee 0x129605780968917 0xc72253c0550131) (w 0xe2a182c1d1060a 0x75413644a982a6 0xc441c944ab839a 0x72411081b8895b)))) (q (q (q (w 0x67424044af839a 0x12c6066830a8903 0xfdc200842d0626 0x252189c4350862) (w 0xe8420b44b38032 0x12de11281b8896b 0x12da25cc1c50419 0x9fc14444b78566)) (q (w 0x10ac16384268513 0x109410f81b88977 0x12fe0668166897b 0xec2260c0190235) (w 0xd2421244c3873a 0xd40ca44c58862 0x132607684c78332 0x1d4265c0450125))) (q (q (w 0x9aa267c411099b 0x91c21444d1848e 0x13560d883f689a7 0x135e21284010032) (w 0x24a26cc0190131 0xbc419744db80a2 0x137e03b809289bb 0xc32270c2f106f9)) (q (w 0xc32271c0c9062e 0x33408f44e5819a 0x13a61ce83c089cf 0xf1c21a83110861) (w 0xd5c21244eb878a 0xcc2277c3f709db 0xcc60f080ef067e 0x9fc19fc23d04d5))))) (q (q (q (q (w 0xd341a3846a84ff 0x13ce0a0816289e3 0xd441fe44f5808e 0xd141fd43fd88d6) (w 0x116a1fdc3fd0696 0xab422643fd86a2 0x42c19944f787e2 0xe041c844f981fe)) (q (w 0x5fc05c817c89f7 0x2dc05d817a82fb 0x1014062844e82ff 0x13fe11b836c89fb) (w 0xdba280c2790721 0x1a404945038266 0x5240a781968a0b 0xf341e783ca8a0f))) (q (q (w 0x3a407580b50002 0x2d60cf84c28003 0xeca074c1cd0395 0xe041b840eb8672) (w 0xf360b5815a8797 0x3a610980e9041d 0x56a1e7c0fd01f1 0x1e41504509817e)) (q (w 0x14360b583908a17 0x6e2287c2af0761 0x3140884511844e 0xebe15383ae8a27) (w 0x1456157819f0761 0x24a28bc0770549 0x41408d45198066 0x35c08d451b81fe)))) (q (q (q (w 0xeec1db83248a3b 0x12de15884b68a3f 0xfda290c1e50549 0xdc15145238032) (w 0x1462293c29f0a4b 0x1dc15182a505c6 0xb2c21484bb0a53 0x48c087452b884e)) (q (w 0x3c00c80150a46 0xb3c21283bf0776 0x12ec1e38431084e 0xb8c01984a28777) (w 0xeec03b80950132 0xb2c21484bb017e 0x5ac21a452d884e 0x54412b803e8a5f))) (q (q (w 0x9ec0dc403f8076 0x95e137826b037e 0x9ac298c1cf0391 0x33429ac26f0a67) (w 0x24c057801b048e 0x10a402a80770132 0x14de2968425059a 0x264123820b04dd)) (q (w 0x10a4212805300ee 0x9b229cc2c50592 0x9ba29dc281037e 0x25c049820b006e) (w 0xdc10584a68a7b 0x14f4173826b04da 0x14e4215853700a6 0xb8c29345378a5a)))))) (q (q (q (q (q (w 0xd6a29cc0770126 0x15429c435b8672 0xb3421482c90856 0x9aa29cc52d0a6e) (w 0x134c15242df85be 0x14b429b829300ee 0x150617380928a7f 0x14b402a854384d6)) (q (w 0x14fc21482c50856 0x121e24380d08a8b 0x1542128019006a 0x71410f8545041e) (w 0x109429b826f04ae 0x10ac29680550a72 0x151629f8429058a 0x7141094547806e))) (q (q (w 0x36425c80d08a93 0x8f401c84bd02c6 0x15142a380990032 0x10a4162842b0a76) (w 0x14dc29680550a7e 0x12f229bc539084a 0x6e2112c425044a 0x67c1f544bd8566)) (q (w 0x14fe188838e8a73 0x9ec028826b0a59 0x15160ff82250a5a 0x10a22a3c2530371) (w 0x10ac162854b8a2e 0x6410745458a8a 0x14dc2a7c0d50a9b 0x151629685450972)))) (q (q (q (w 0x151421282cd0a95 0xba617480968a8b 0x152e2a2823d0a59 0x109411284b90a9d) (w 0x152e2a585370a5a 0x149c03b82e309b5 0x14b42a582cd0852 0x134e16284d28a97)) (q (w 0x14b42a2854b0856 0xb1412b842a8a8b 0x1dc07c842903c2 0x14404c803700ea) (w 0x35c2a2852d0236 0x71406a80d3016e 0xa822a5c5370a5a 0x1dc04c42df85be))) (q (q (w 0x10a42a8c0510a9f 0x14b42a58425059a 0x91c10585328a97 0x6e40f884a28a67) (w 0x14cc0e1826b04f6 0x10ac2148051048e 0x82c21282c9059a 0x14ce2a2852d0a96)) (q (w 0x91c2a5c05104dd 0x1556299852d0aa7 0x6e40f082f70611 0x9bc06e8249047a) (w 0x109400c8051019e 0x14dc2aa8429059a 0x155e29685450a66 0x79c21580510a75))))) (q (q (q (q (w 0x15142968293058a 0x154c214453b8366 0x14cc29685570a76 0xb342aa84288a77) (w 0x14ec06a8019084a 0x9ec13440d58a6e 0x10ac1088225047a 0x10a416682c5084a)) (q (w 0x14cc29680510a9e 0x2ec09840d581aa 0x9ec14081b884d3 0x5ac0b2840084f7) (w 0xdc135428182d2 0x109c215809705ce 0x1dc21482cb058a 0x14ce187842c8a5b))) (q (q (w 0x14ca296c52d0131 0x9dc14082f7095a 0x2b425183db093e 0x7940ef809305c6) (w 0x109c165842900ee 0x10d4296820b01aa 0x77e1e38431078a 0x77c13682e70a79)) (q (w 0x9ba0efc52d0416 0x77c25d842b09a6 0x6020efc52d0416 0x7c4150449f816e) (w 0x91c135827b0a5b 0x10a4164842b00ee 0x10941678427059a 0x9ec13641df83be)))) (q (q (q (w 0x10d414084fa8a67 0x9c4142828307b6 0x354122843304da 0x90411244fb84de) (w 0xb3c14f8425041a 0x13ee0ef84fb084e 0x13ec25d824704dd 0x896112820c89f7)) (q (w 0x109c162842b047a 0xb3421281df0596 0x109c13784fb0852 0x13ee27d84290596) (w 0x9bc255824f0371 0x109410684fb03ea 0xacc29944ab83be 0xb24166842b0852))) (q (q (w 0x892159c4fb0956 0xb2c21284290562 0xacc21384bb059e 0x10a2112c1df09f6) (w 0xac425e42b380ee 0x12f61e284348957 0xa8c15982e30125 0x13ee0ef84290566)) (q (w 0xa042198381071d 0x2b413583db0492 0x10d427580d505ce 0xa041c9438f878a) (w 0xbac138828507b6 0xf142758435071e 0x109425c842d01aa 0x13ec1658427059a))))))) (q (q (q (q (q (q (w 0xdc049428183be 0xb8c299c26b071f 0xb2c213828105ba 0x65c208428189f6) (w 0x89410482e889f7 0xaca174c4250502 0x10a415182e9059a 0xba60ef82e9059a)) (q (w 0xb342128209012d 0xb840dc82b10852 0xa040e682e903ea 0x134c1524209844a) (w 0xb1421481df00ee 0x77e10484bb0856 0xb8c04a420980a2 0xa061e2842a844b))) (q (q (w 0x82421382cb0565 0xace1db83b28563 0xacc28f81a10001 0xce4216830f05da) (w 0x148c06080c3018a 0x8941dd84310416 0xa9c15a83eb078e 0x12ec06a82b10542)) (q (w 0x10040f2842f03b6 0x10a41678425009e 0x8240ef84270596 0x14aa000c1df0066) (w 0xc2a000c0010412 0x6410940c1819e 0x35624381668187 0x6860278093006a)))) (q (q (q (w 0x77e1bc837f0721 0x59a104c1570715 0xc441ae42b18286 0xb860a1819a8567) (w 0xafa174c1cf038d 0xdd215ec2bd036e 0x8fc15082bf84b2 0xede05684cc8767)) (q (w 0xa921ddc1e50419 0x50c1be44bb8a5a 0x147e09c816289a7 0x14ae0eb81cd0619) (w 0x66a296c079032d 0x14de03c82a50656 0x38e07181d30009 0xe4e18882790725))) (q (q (w 0x9229dc0a70929 0x7141374025800a 0x147628e811e8a7b 0xdda2a2c0ab012d) (w 0x10c130454f8286 0x155602082608aa7 0xf022abc2ab05ad 0xc5c18545598742)) (q (w 0xaa416b455b8196 0x157e10c82da8abb 0xb5a2b0c2a705ad 0xe8c1e04563855e) (w 0x159e029826a8acb 0xb522b4c03104d5 0x19c0c3456b8552 0x9dc2864187833e))))) (q (q (q (q (w 0x15b615682988a1b 0x99a2b7c0350765 0x37c0b245718392 0x15d610b82d48ae7) (w 0xc2a2bbc03302c5 0x19414b45798196 0x15f60ba81648af7 0xdd41be814d0715)) (q (w 0x15fe15482d8829b 0xcb22c0c0310125 0x1d4049458383ce 0x145e0f285168b0b) (w 0x2dc060c31f0181 0x15be2b7837c8b0f 0x122c4c1bb0405 0x964104400581b6))) (q (q (w 0x126024827e81b7 0xa5213fc2c704c1 0xb142ae458b8742 0x163e16282968b1b) (w 0xc122a9c2750aa5 0xd341e0430581ba 0x15be11f856e8b23 0x3da2c9c03301a9)) (q (w 0x16560cd819701fe 0x120414b4597806e 0x61419144818762 0xc8e0ee829a830b) (w 0xdf215fc24f057d 0x58a2ccc37704a2 0x16760a2859b809e 0x1442cfc24904dd)))) (q (q (q (w 0x7742c545a1838a 0x168e03382968b17 0xd0a2d2c04f0125 0x16a619a85a78206) (w 0x18a2d5c3490781 0xea41e045ad8006 0x2d615680b48b5f 0xa522c9c0390b25)) (q (w 0xa404345b1874e 0x13413540878116 0x9b401982668117 0x70c18a830884cf) (w 0x9ac01c81628b67 0x16de026826c8b6b 0xcb22dcc2f10299 0x1c415045bb85e2))) (q (q (w 0xcec0f1832c80e3 0xc3c0e8830a8b7b 0x16fe10b82da83a3 0xbc42dd81f10b05) (w 0x1706123850a83e3 0x58a2e1c1470335 0x171e01785c5806a 0xd0a2cbc0390b2d)) (q (w 0x172619a832d01e2 0xb622e5c1dd0401 0xadc0dc45cd855e 0x7ec2d342b78572) (w 0xb6215cc32d066a 0x3c2c445a7842e 0x11e22e7c09904da 0xcec1964479849a)))))) (q (q (q (q (q (w 0xa1c13e81b88ba3 0xc6618c83088ba7 0xdf22eac14102cd 0x7d40dc45d78496) (w 0x176e0a181968bb3 0x17761c2813d06f1 0x177e1ba803906ed 0x178600a80a70129)) (q (w 0x25a15cc2b90a4d 0x8e412e45e380a2 0x179e12684888bcb 0x3d219fc051067d) (w 0x94424445e98206 0xe942c8425184b2 0x16460e28266874b 0x65a2f5c1e50571))) (q (q (w 0xadc15145ed82ae 0x99e0df82668bdf 0x8322f3c2530bcd 0x7842e845f18382) (w 0x79429284888ba3 0x130e1c084c28913 0x159a292c24b0549 0xe0c1ba45678492)) (q (w 0x92c03d82a48707 0x17d60f0820c8be7 0x9aa110c2210a21 0x6dc14545118492) (w 0x4cc1b9428b8366 0x17e612582a08bef 0x17ee01b802f0a79 0x6e218cc1c10631)))) (q (q (q (w 0x8e412f45fd83ee 0x16de14485b684bf 0x16c22ffc147032d 0xbb417e45b18472) (w 0x180600a809685fb 0x180e1c580bb0685 0xdf2302c2c705ad 0x1a426546078a6e)) (q (w 0x170a305c0a50c13 0x9c416d460d81e6 0x66a307c2c904d6 0xbc419a461181e6) (w 0x181613a86048c27 0xde21adc34506b5 0xb1c16d46158322 0xe8c1ff461784ea))) (q (q (w 0x3ae1cf80ea8c33 0x66a23fc1e108fd 0xdd230dc1990296 0x66212ac255049a) (w 0x49c08d461d81e6 0x1dc02280988c3f 0x1474069811e8c43 0x67c1bf850e8a3b)) (q (w 0x4741e7811e8c47 0x1896096811c879f 0x842313c0c90615 0x7bc0f546298032) (w 0xcbc0f981e68c57 0xf02317c3350c5b 0xbc42d44631835e 0x51c2eb45a98b76))))) (q (q (q (q (w 0x18ce06481188baf 0x20c04281090015 0x4260ee8298810b 0x18d60dc82530541) (w 0xc3a113c2270419 0x15a42cc45098a12 0x7bc119425584aa 0x18e60a581aa8c6f)) (q (w 0x26431dc031032d 0xa8c12785d88c7b 0x18fe0e685d9854a 0x30c315c62b0421) (w 0x190e0ba80b28c83 0x11e6108847904d9 0x18d226fc05109bd 0x9bc13584bb039e))) (q (q (w 0x18d625d86348c8b 0x262323c0cd02c9 0x192e00c8649809e 0x33a326c05f0165) (w 0xc26184830f01ba 0xcb2327c0770b49 0xc3a2f4c3350bd2 0x18fc1074651838a)) (q (w 0x714184463f8426 0xdf417683008ca7 0x195e02880988cab 0x7142a484790a79) (w 0x934131848a88f3 0x46008810e84c7 0x18d2087c10b0685 0x70e137826b0386)))) (q (q (q (w 0x94c135448b848e 0xcc04c4549847a 0xc40b0463580ee 0xde232cc16502c3) (w 0x10c1e6465b8066 0x19760178096879b 0xdba014c0290125 0x7cc19a465f85de)) (q (w 0x6f41014661865e 0x135626a84008cc7 0xcba332c58d0851 0x43c0cc4667867a) (w 0x66a087c661065e 0x1dc265466980f2 0x2d61c080b48997 0x163a335c3bf05b1))) (q (q (w 0x8e41b8458f8472 0xd6e10d835a86e3 0x2f2336c2ad01d5 0x1664254466f81da) (w 0x19ce219867186ee 0x10440d7811907ed 0x59a33ac04b0562 0x10cc1c082ef0a06)) (q (w 0x10d421683b90cea 0x2f408280ff0096 0xfac15784c28a07 0x19de0ce81a50ceb) (w 0x19dc0d480a50a09 0x14fc21883c70856 0x2f421a842d0702 0x140c0ae86710866)))))))) (q (q (q (q (q (q (q (w 0xbcc0b481710096 0x133a0d4c14f0642 0x5fc0d681ab014a 0x5fe0a781a90802) (w 0x3fc08280d30231 0x5d40bc84d5017a 0x10c20bcc14f02fe 0x49c26b83d306b6)) (q (w 0x46408f8121024a 0x104426a80bd0cde 0xfaa0bfc401035a 0x133c04d80a50b9a) (w 0xf4c1db842b0432 0xefc08e801309ae 0x10040d6841109aa 0x1d404c41a981be))) (q (q (w 0x1262281c04506b7 0x10440d4817f0292 0x5fe0bc8401035a 0x197a0d4c3c70855) (w 0x4cc0a284330702 0x5d421a842d0772 0x5fc025816702fe 0x126605a843282ff)) (q (w 0x1416045805f012d 0x10cc1c6815d0ce1 0x524338453f8702 0xe04219853f02f6) (w 0x5fc06c832105e6 0x364069453f871a 0x6f418045cd82fe 0xee41b64301877a)))) (q (q (q (w 0x9bc298808a86db 0xc04213836d046e 0x7fc05f842d05de 0x574025838d0ce6) (w 0xbcc29f817f0b9a 0x125c21343018642 0x2b402f842b0116 0x64068436d82d2)) (q (w 0x26232fc0970a63 0x8dc15685310af6 0x197c052836d07d6 0xefc1dc8301084a) (w 0x5fc2e680d90096 0x145421543018a7e 0x294056841107d6 0x45c03b84cb0326))) (q (q (w 0xc04214862101a2 0xee429f85cd02ba 0x3460bf80d902f2 0x34421a817501a5) (w 0x13ea068c17f01b2 0x5ec0d68149029e 0x3fc0cb40d38802 0xfdc0d784110336)) (q (w 0x5b40ae80cd017a 0x5ea069c0d901a6 0x5e606c814902ba 0x5fe20081ad099d) (w 0xfdc03a81af0821 0x1d42084301819a 0xc0420081ad06db 0x13ee10c82d88603))))) (q (q (q (q (w 0x10ac04c82af09ae 0x2b402c83eb07a6 0x5fc04d80a50156 0x5fe0688301077e) (w 0xefc1de82190b95 0x5fc0ba80d28a2b 0x1042068c0d10602 0xfdc0b381af0282)) (q (w 0x34e21284d70032 0xf3c0bfc49d0821 0xc84069809900ea 0xf4c21582af09f6) (w 0x2ac056805907d6 0x3441df809b014a 0x34e0e881c680b3 0x10a2190c0590b09))) (q (q (w 0xc84208453f8a2a 0x59c01a85a48643 0xc840d684010af7 0x16602280d100b2) (w 0x3460ae80750335 0x10aa0aec2ad0985 0xee404980ad0a1e 0x6640d283eb033a)) (q (w 0xac4219838100ea 0x3c40688175086a 0x5b405e8059085e 0x6bc20884d502e2) (w 0x2b426540d187ee 0xabc156842b0852 0xc86178830e835f 0xfac21581af09f5)))) (q (q (q (w 0x24c04d80a5015a 0xf4c00c8425077e 0x109a0d7c0d10026 0x262265c42d037a) (w 0x5b420041af835e 0x172e20880bd035a 0x47407980ef01be 0xc4417e45cd823e)) (q (w 0x49c0838431065e 0x10bc1de816d017a 0x10b406c80bf00b2 0x34408981af0602) (w 0x53c0ca84108cbf 0x197c200817b035a 0x10d406c80d10226 0x3bc2e5417982f2))) (q (q (w 0x15b41f5417b81e6 0x1e403581db0852 0x6b408384110666 0x5d40bb8401017a) (w 0x1941df83b902f2 0x3640bd811b035e 0x34402c842f0b9a 0x6f432a849880b3)) (q (w 0xef417c8535084e 0x10040b380bf084a 0xc042164177835a 0x5d421a816702ee) (w 0xfac21481ad0802 0x1a401b8077099e 0x16400c808d006a 0x16602280d1035e)))))) (q (q (q (q (q (w 0x462068c14f0329 0x163a0bbc0df01b2 0x640f441798772 0xf3a0bdc2a50976) (w 0x165a0d7c11f01de 0x66224cc19b01e2 0x3422b6c0ed0a36 0x2b404b40d18292)) (q (w 0x141602585048b97 0x17a20bcc2ab02f1 0x6c012858303de 0x3f408185fb060e) (w 0x3d407d80d50202 0x59c03b808d022e 0x9bc13581cf006a 0x35207dc055006e))) (q (q (w 0xd40b385cd8602 0xa0c0c045fb80aa 0x25c06c86558166 0x197e05d805502ce) (w 0x840c082230ba5 0x36405d81010cbe 0x3340e4811301c6 0x88e0e7805502ce)) (q (w 0x10d411483930861 0x342e9842b0042 0x11fc05783db085a 0xb940f0854c8727) (w 0x15413580b304ae 0x72411180f90726 0x5a42fd80cd0226 0x38c13581cf00d2)))) (q (q (q (w 0x3ec04b803704de 0x16401a816701b2 0xb9c32640e380aa 0x10c207dc26b025a) (w 0x5bc21a80fb095a 0x1a40b4842d017a 0xdc135827101b2 0x25c01a8167019a)) (q (w 0x49432a40fb80aa 0x16408d80fb0176 0xd40b380d900d2 0x25c071803704d6) (w 0xd40b385cd00aa 0x33400d40e380aa 0x14f429840fb8a6a 0x44c18085348227))) (q (q (w 0xdc0b380d901c6 0xbfa071c055006a 0x86c10141c989d6 0xb961df855e8447) (w 0xefc1de82190b9d 0xf4c212842b00aa 0xbfe25380190026 0x129c1c9c01307a5)) (q (w 0xb94212453181c6 0x15404982710136 0x14c421584a70032 0x150217fc0e305fe) (w 0x2d425e453180aa 0x159c12384330852 0x2a41f5853104d6 0x38c049841105fe))))) (q (q (q (q (w 0x1002071c17f00aa 0x12f620882ff835a 0x14c6135827105c9 0x14d22afc06909b5) (w 0x4c2f145cd8492 0x178e07184bc8b9f 0x178c26dc07509b5 0xfe01f826a8bf7)) (q (w 0x7a22abc3bf0aad 0x2620f4c2a50976 0x178c03a80510726 0x91c0bd85508727) (w 0x19aa0bdc0f300f2 0xe640be464d8432 0x16401f814104d6 0x65a1ccc5e300a2))) (q (q (w 0xe407685070356 0x178c03a85e30732 0x10ac29f84d68733 0x45c2ea842f001e) (w 0x2a40358657011e 0x5ec07983930732 0x23e2f184db0bc6 0x14c626b85310855)) (q (w 0x14c232ac0fb0ba9 0x9ac32a817d0506 0x17ec04d8393003a 0x178c03a80990032) (w 0x66a00ec05900a2 0x1d400e817d8072 0x3ea00ec5e3011e 0x26406c8113014e)))) (q (q (q (w 0x136c0a085d5007e 0x2f201fc05500ea 0x50424c808f8a0e 0x1d42ea80d909aa) (w 0x7426a803f00aa 0x26200ec0590bc6 0xabc1f7403f8036 0xe0422140fb8552)) (q (w 0xe4e07d82d68227 0x64a1aec3bd06b9 0x13341ed41938276 0x126610e857e87df) (w 0xcd2298c0f30c5d 0xaa4214433581e6 0x178e13a827e8aff 0xa3a2fdc0750129))) (q (q (w 0x7e4175828f878a 0x21421581b3036e 0x15fe153857f0106 0xbac0d981b7051d) (w 0xde4219428f810a 0x10d406d84c305d7 0xa3c317c19d078a 0x7e4042428f80ae)) (q (w 0x20e147862f0106 0x15fc041853f0855 0x24c019802703d2 0x65c0cd80f3085e) (w 0x136c03a83ef00ae 0xf4c26b8019001e 0x9e26a85fb0026 0xb02041c51903d1))))))) (q (q (q (q (q (q (w 0x10ca042c1b3036a 0xec4176836b06f6 0xef41dc8295064a 0xcc0ee82ad077e) (w 0x6ac049842902ae 0x3cc076842f0106 0x65c0cd819d01ce 0x17ec26b801900ea)) (q (w 0x160401383eb09aa 0x3ec27b402780ea 0xa9401c81968107 0x8bc0dc41f980f6) (w 0x3bc333422f8456 0xc960db8232851f 0x6e21b5c3ad0b45 0x1cc150437b8462))) (q (q (w 0xfbe18d830a80e7 0x30605b80ef0181 0xcee19d83150371 0x83a27bc10d0611) (w 0x164030453f83ca 0x75e0eb831e80c3 0xf8e139827707c5 0xf8c1f3827508c1)) (q (w 0x111c13c83de87c7 0x111e027857a87bf 0xf7e1f183df0895 0x10da1b5c2ab06d5) (w 0x16d21f1c3dd04ea 0xbcc1be443780aa 0x109c00e84368897 0x9c41ed842b04ea)))) (q (q (q (w 0x3340e4842c886f 0x9b40b281bb017e 0x9dc213805501c6 0x10dc1e283db086a) (w 0xbfc1de818304e2 0x182071c18302fe 0x182014c04b0052 0x188c1cd40618056)) (q (w 0x16dc2138273086a 0xc0d981d903a6 0x10ac1f5802b00c6 0x31c03080ab014a) (w 0x1004025816502c6 0x5fc02c83b904e2 0xe0c181ad01c6 0xc05680290979))) (q (q (w 0xe071818304e2 0xa607080dd0239 0xae0d981eb08f5 0x1861df83b90645) (w 0xa32031c1f70665 0x97a071c1b3036e 0x3bc30f41ad8596 0x61e1d081868393)) (q (w 0xa6a0e9c2c70aa5 0xb1416c41eb8596 0x97e1d6863083ef 0x1792146c2c505ad) (w 0xa1c133429b8596 0xb1e16485a6850f 0x16aa191c2c90b7d 0x6432042c98592))))) (q (q (q (q (w 0xb2e16585b0875b 0x10de2cc838b06ed 0x154e1dc80670b1d 0x158a2bdc1e50c7d) (w 0x40c07c457f877e 0x642a6811b0652 0x16060cf84c281f3 0x163e212821907a5)) (q (w 0x6cc08080a70019 0xc740ec80230042 0x8641e980130236 0x31c1828629084a) (w 0x163a011c215019a 0x8c08e80190026 0x60c0bf82ff0352 0x406027851e8047))) (q (q (w 0x12541f5809b0afd 0x8641e980130a76 0xf1c07c842b084a 0x5fc10a800306ce) (w 0xf0c01140f98306 0x128c214402381f2 0x26c15382a9071e 0xc1df82db05aa)) (q (w 0xf1c21582ff009e 0x76614d842881f3 0x262011c02301f1 0xe429a40f9806e) (w 0x58a14dc01d02c6 0xee4287431d8296 0x147e33184268a1f 0x169229ac01d085a)))) (q (q (q (w 0x6f4111457f80d2 0x64009842507a6 0x5140b34223801e 0xef4111458f809e) (w 0x88e0c1817f077e 0x3e61bc804f01f1 0x51407c83970b39 0xa6c111842681f3)) (q (w 0x10b407c8019009e 0x10c40bf858f019a 0x3e617f80230306 0x59c0b180cd0a69) (w 0x13c00783bf077a 0x4c1e9821b05fe 0x60c0bf8019084a 0xf14172842a8447))) (q (q (w 0xc049809b0a6b 0x4c1e982ff009e 0x88c01a8019084a 0x60c0bf80230862) (w 0x168e07780bc8447 0x1840b1842f02de 0x1dc21480350472 0xbfc063809900ca)) (q (w 0x6f42aa818302fe 0x3e42198003077e 0x474066842d0236 0x60c0bf82ff0446) (w 0x3e602a829a80c3 0x3340ff8061084e 0x5fc17f8223023a 0xac0e540618306)))))) (q (q (q (q (q (w 0x3bc0e5c3ad0057 0x58c1cc816f017a 0x26403b803500d2 0x5fc17f80c7019a) (w 0x184212804f0306 0xbfc111811d0236 0x154a030c18302fe 0x12b421642238556)) (q (w 0x59c0b1830102d2 0x10c401a84350006 0xe6617f80610046 0xfaa1d6c1db03d5) (w 0x13c1cc44ad813e 0x13c17f439985fe 0xe642aac0990aa7 0x3942c484e48b4f))) (q (q (w 0x59c02c81490302 0xbfc1df83bd02ca 0x4c1e9821b001e 0x154c26c84250b4e) (w 0x18401184310732 0x147a030c18302fe 0xefc1de842d0536 0x1364212821b05fe)) (q (w 0x18214dc18302fe 0x4c1e9829b019a 0xe642a985a7001e 0xbfc0c1843102fe) (w 0x74418f40238046 0x17142d240618616 0x13c04b41d1809e 0xe6602580928537)))) (q (q (q (w 0xd76011812106b9 0x49405e810105fd 0x406011849d0252 0x10a41bc82230865) (w 0x13641f58077006e 0x54c213804f0a76 0x2f40808149003a 0x10940098129024a)) (q (w 0x127401182ff07a6 0x602080c21d042e 0x36409880bb078a 0x172c01a816302ce) (w 0x10ac00c804f09b2 0xbfc1e9821b084a 0x4041ac849d0046 0x10ac057829a8447))) (q (q (w 0x127417f82230026 0x8e40f541018202 0x88e00984a483d7 0x129619786610685) (w 0xc3a1aec10106b9 0xc29a40d381a6 0x64212812507a6 0x5bc05e8183035e)) (q (w 0x26c24e802301be 0x190a28fc2ff088e 0x26404b8069078a 0x494027851f022a) (w 0x37c21a816f017a 0x147e24e802305fe 0x14d602785c709b1 0xefc1e2856b0855))))) (q (q (q (q (w 0xefe21481010006 0x196408a80770c91 0x8c17f8435077e 0x10b21dfc51f093a) (w 0xbfc1de86470566 0x40424e80230242 0x3342164101877e 0xd740a4831102ce)) (q (w 0x40402c80df0302 0xe3424e802305fe 0x40617f804f077e 0x19640a4804f02cd) (w 0xace00e81628243 0xfac04d85570351 0x1dc03480970852 0x10c417f8003009e))) (q (q (w 0x482001c5550202 0x2f417f8003022a 0x404218812b024e 0x462001c023093a) (w 0x5c010402381de 0x860a18670802f 0x652080c1370179 0xf7c16b41158286)) (q (w 0x9bc0e785468243 0x9dc0d6419584d6 0xbfe017819a8353 0xd762528107065d) (w 0x58a1dfc141032d 0x32c080449d80a6 0x191a28fc16302ca 0x5dc05e453b80aa)))) (q (q (q (w 0x17b42a740d181a2 0x62600181888a8f 0x154e1aa835108c5 0x10c2aac2750359) (w 0x9e400082d48ad7 0x1626122864485ab 0x7560e681d508e9 0x153a23ac0030ac9)) (q (w 0x452010c021072e 0x196c0b1456581e2 0xc432d45a7828a 0x16c61aa83c08b57) (w 0xde2091c1230861 0xe42b445b58286 0x6f41a982028ad3 0x127e05d849e8b6f))) (q (q (w 0xcbc252810b098d 0xcc24844a581e6 0x191a248c4d30042 0x189a0b0c0cd02c2) (w 0x16427a45bf862e 0x1754017861089eb 0x142a2e2c0cd0282 0x4c04a45c78496)) (q (w 0x11d61a284748bcb 0x17b6066804f0ba9 0x1ca2fdc04f0561 0x3241f744ff89fe) (w 0xc1e043ef85e2 0x67e0cf866c8c3f 0xcca242c0030909 0xdea083c0fd020e))))))))) (q (q (q (q (q (q (q (q (w 0xc2d7422d845a 0x15e6072857886f7 0x19622d7c2a7058d 0x13c42314623818e) (w 0xe8422844a18942 0xe7422a44f1873e 0x18be154845688ab 0x65c0cd80ff0355)) (q (w 0xaa41d083b08c63 0x11561d084548c7f 0x11b61cf839d08d9 0x19061a783450881) (w 0x190e1ab83550879 0x46a322c31b0619 0x14bc1ed4649824a 0x4a4063811c8a5f))) (q (q (w 0xaae155828c8253 0x10fa32ac00f0221 0x110232dc4390756 0x7da32fc3570696) (w 0xe7422441f78552 0xdc61da83708893 0x1632331c0cb0cb1 0xbc41fd466784e6)) (q (w 0xe84229466b87f2 0xdce11c83728cdb 0x10a2338c2a908a1 0x5fc1e041ad835a) (w 0x19ce1d4841082ff 0x107207ec0fd0179 0xe8c25a46778746 0xe8c1ce8420896b)))) (q (q (q (w 0xf561d083d48cf3 0x108a084c3ab0211 0x40c2dd43ab84f2 0xeac1ec467b8c26) (w 0xf661cf86768757 0x127233bc1e50bd1 0xaa4163467d828a 0x19fe0a080d4858f)) (q (w 0x14c279468180a6 0x9bc0e7829089e7 0x78c15c41cf84d6 0xace02a82b283c7) (w 0x62a091c10d0245 0xc0c3418b8006 0xae616785b6830f 0x11f2167c2c506d5))) (q (q (w 0x4dc2a3436b8062 0xb161628498826f 0xdd20a7c14f0639 0xb34084431d85e2) (w 0x78e2de81e28213 0x1692166c1b50649 0x86c15c432580f2 0x105413984188573)) (q (w 0xfc605a83f086eb 0x11dc23283530881 0x11641a9843a882b 0x11ce1ce847288cb) (w 0xf4223bc1410565 0xd3c21e42c5858a 0xdd61ba842287a3 0xa9200ec01d03a1))))) (q (q (q (q (w 0x14c26841d18066 0x126605183d288fb 0xac209bc137086d 0x1692243c143090e) (w 0x2ac26644d1814e 0x151600985448a8f 0xf222dbc03902cd 0x5e41f5468385a2)) (q (w 0xb4427a83de82f3 0x12641ed44f588ee 0x9cc13584268d0b 0x4cc0c5468784e2) (w 0x1a2602985d48317 0x3cc345c1410335 0xa2413381b88d1b 0x1740c042678092))) (q (q (w 0x59c01d80c702a2 0x514124867d0ace 0xe8422b405d80a6 0xa26052839882a3) (w 0x10ba0dec1bd0885 0x19fa1ccc42d069a 0x13d42ae4443809e 0x10cc1d2842e89eb)) (q (w 0x1a3427a867d885a 0x13c24344438886 0x3cc179813689eb 0x4de27a81430336) (w 0x119a221c4290886 0xd5421641bd837a 0x5fe22183f702fe 0x119e21382730ab9)))) (q (q (q (w 0xd9a07cc64b01f1 0x107405e8127067a 0x3e425783a502da 0x3e620d84210756) (w 0x2f21d2c0030cf9 0x10940b682670662 0x10b20b6c27907b6 0xe940b6826786a6)) (q (w 0xc1407c82f50c3e 0xe42db849d018e 0x9c4343826d047a 0x110c23380530b1a) (w 0x119a07cc68302fe 0x1760bf80f900ba 0x3e609580c70231 0x12d202ec05d0851))) (q (q (w 0x17602e8455026e 0xec41f582a709fd 0xbbc1df819d0a1e 0xe641e08433085e) (w 0x6c31a4137885a 0x1cc05382a303ca 0x143c1d883eb054e 0x16c419283bf033a)) (q (w 0x10cc1c0868d07ee 0xe04216805d026e 0x3640c040738866 0xa8209bc50700b2) (w 0x11f4213416d8b26 0xeba0bfc27104e6 0x79419682a3066e 0xf041cc8353084a)))))) (q (q (q (q (q (w 0xe042088003085a 0x15da182c2f50866 0x1cc18243258072 0x132c212407380ba) (w 0x1742fc8072860b 0xde412c84a880e7 0x158219bc1450b3a 0xe9602e817f82fe)) (q (w 0x1ca1d5c3d108c5 0x2040d54073874a 0x66c07f803b029e 0x11c09040818282) (w 0x19e41df86810102 0x174039816d054e 0xe740de408185a2 0x9cc12e81bb044e))) (q (q (w 0xb0c2f786810892 0x20411b829d049e 0x16f433c82d102da 0x174341807308da) (w 0x19e4236868d05ea 0x5fc150407380e6 0x884106408180ba 0x17412580808243)) (q (w 0xdc343405d80e6 0xabc1f54073805e 0x17403483928103 0x17403b805d00e6) (w 0xd341a9843e80bb 0xdc1be40738756 0x26c2d2416d806a 0x26c0d0417f80ba)))) (q (q (q (w 0xafc15d41a180ba 0xfac05083d2837b 0x1a404b80130143 0x1740bf809b005e) (w 0x5fe21a805d8342 0x6860f285d90775 0x149a106c2e30541 0x14c2cf425d83e6)) (q (w 0xe4e2bc866280a7 0x15c21d2c17b0335 0xe3c04543ab8492 0x144288408b809a) (w 0xebe12584a2871f 0x22a1d8c1e50a51 0x41e0408b850a 0xeee2978400850b))) (q (q (w 0xf06320834908d5 0xfac214819f085d 0x430f419f8862 0xb5e00082d687a3) (w 0x4260ee81850211 0xb020b5c16b0a11 0x7c417881fb057e 0x6cc0da82ba830b)) (q (w 0xb0600084fa857f 0x106e212834f085d 0x1076228834f0871 0x7c417881fb0379) (w 0x7c61338424837b 0x10fa133c0010b15 0x4221e0c6410782 0x1094218842f0672))))) (q (q (q (q (w 0xb6600082d88213 0xaf219cc2dd071d 0xafc12982910c16 0x10c2129c38f0672) (w 0x15d423540eb81d6 0x10a4084842b01d6 0x94c1e183c1084a 0x60c25a82a7037a)) (q (w 0x419c838f04e2 0x42623283d081d7 0xc1e182c90861 0x94c25a84250212) (w 0x3ae0c1833901d6 0x1212084c001052d 0x1a1421541838002 0x94e1e382bc837b))) (q (q (w 0x159c1e080270509 0x3ac129841109e2 0x94e15e82dd05c6 0x94c04281850755) (w 0x19ba042c2bd05ba 0x6160cc8197027a 0x17fa129c1470b29 0xa5e03584db00fe)) (q (w 0x191214ac0010529 0xa5c20842bf8192 0x172042c08501d6 0x4240405d8002) (w 0xf4c091801081d7 0x44e08984448023 0xa62091c00105b5 0x413042978002)))) (q (q (q (w 0x806000820084c3 0x812101c0010405 0x427442058002 0xb26000837a8533) (w 0x156212fc00104bd 0x423a42db8002 0xce6000856285bb 0x812000c00102fd)) (q (w 0x2a41f5417f83ba 0xdee0218260840b 0x2f21c7c1bb04c1 0x16421c2c5df070a) (w 0x37c31143ab8ba6 0x10fe03482888843 0xa12221c34b0509 0xd1414244498692))) (q (q (w 0x118e00a849488a3 0x5e6032806b02f1 0x10d215cc2b90861 0xa0613b82750502) (w 0xbfa233c51507a5 0x18ac10942ff8282 0x80e10d820288d7 0xfaa23ac3c30869)) (q (w 0x6a4219415d82ba 0x11f6079851c8353 0x81621582ad0409 0xf6c17186050855) (w 0xcc28582a70136 0x10440278027008a 0x155421544818006 0x12162148433078a))))))) (q (q (q (q (q (q (w 0xdfc1e2863f0855 0x1216214848506f2 0x9dc0d481df0869 0xf6c24284350776) (w 0x8120d4c19d0852 0x6a40cb41df8552 0xc401980450902 0xc2088075009e)) (q (w 0x8e414a41a98082 0xa5630b842a840b 0x32c0a780ff0179 0x120615882e10bb6) (w 0x2f4242c0cb0ba9 0x6a403c851f0a0e 0x1a2a24ec0030822 0x1274257c3bf01fe))) (q (q (w 0x1276001841100f2 0xc2088079095d 0x10ac05481aa895f 0x13d60b9816289d3) (w 0x2f427a800109d1 0x12bc1df8141029e 0x104403c81a90126 0xbea24ec49d0006)) (q (w 0xb9217dc3bd09d6 0x26c17d842b04e6 0x132c00983d30126 0x10cc17784d704b6) (w 0x135426c81e90496 0x104403c8099093a 0x10bc21681a90006 0x10d41e182b885cb)))) (q (q (q (w 0xf4c26b800f05ca 0x10b40d480990026 0x1e424e84d50c22 0x18e215cc0030822) (w 0x1874197807f0216 0xbd428581e901e6 0x24c15c81470072 0x6a424e84d509b2)) (q (w 0xae6001841100f2 0xa9c32682e30855 0x26c30880390a16 0x4c1e984d70126) (w 0x1e404c849d09aa 0x10a40d480030822 0xbdc08b80d285c7 0x7a401c824b0336))) (q (q (w 0x135426c82b905c6 0x10a403c8099093a 0x6a412d80030822 0xf2c09980ea8573) (w 0x8e41dc81df0702 0x3ae00184110572 0x1ac08482ad07d5 0xee4075809300ca)) (q (w 0x8e40d480030822 0x161420840eb8572 0x33418741098006 0xa41b2806085c7) (w 0x9d42c642e58616 0x5040b1805907b6 0xc20880930136 0x135421582b90352))))) (q (q (q (q (w 0x166001841100ea 0xae400181790821 0x145421741798856 0xa4c00184110a62) (w 0x4c1e9800f0572 0x17dc30842ef884a 0xee417782ed05ee 0x8e41b480030822)) (q (w 0x5e426c842b0572 0x5e404c80590352 0x3ac21a83c50352 0x354180848080b3) (w 0x104426a82b10286 0x3ae0d480d58006 0xc20881a906b5 0x26c0ef864c82f3))) (q (q (w 0x170c08b82b1004e 0x5e400983d300ea 0x6a400184110856 0x16421980eb0572) (w 0x3c1ad40eb878a 0xc20883bd0402 0x86c15c81dd0352 0x2bc1e983c70862)) (q (w 0x60403a850683bb 0x50c158816301b2 0x42405680030822 0x132c13042018352) (w 0x1354021853105e2 0x10bc13b82010802 0x42405681dd07b6 0xae414981a904b6)))) (q (q (q (w 0x10d40ff80030822 0x5e404685c28213 0xc20884d501e6 0x58c03a8136811b) (w 0xc20881430562 0x4dc0468026826f 0x2360d480030822 0x5e6007801308cd)) (q (w 0xae40d4809909aa 0x23421781090856 0x23602c843301d6 0x1044035855707d5) (w 0x9c046809b0006 0x4242158273026e 0xc20880eb086a 0x16421982b90352))) (q (q (w 0x3ae001836c811b 0x109407584d901a9 0x6a402c8433011a 0x7600e802680b3) (w 0x104402c8477084d 0xe416f40278006 0x13540bd819b0062 0x109c00e80eb004e)) (q (w 0x236001841100b2 0x356197833d021d 0x42602c8051084d 0x23421481df04cd) (w 0x740758611085e 0x104426a8059084e 0x26401384d70006 0x43e084823701d6)))))) (q (q (q (q (q (w 0x3c26b81bb02fd 0x43c084809904de 0x3ac1de8611085e 0xc2088059084e) (w 0x234214802709aa 0x109c0758542811b 0xe4046803100b2 0xd6c208408d811a)) (q (w 0x183a087c0310006 0xe41e981378432 0x26c08784d70026 0x104402c8427003a) (w 0xc4046842b0006 0x26200ec02709aa 0x135c07580278212 0x164213801d0566))) (q (q (w 0x2340bc842a81d7 0x10a4308842f01d6 0x7415984d5074a 0xc2088059084e) (w 0xc2088075004e 0x760e480bc8007 0x9e200856b07b5 0x10e1ed80430801)) (q (w 0x192202cc34d08b5 0x87416c408d81de 0xd141cf828481d7 0x43e1a882848213) (w 0x43a0bcc0150421 0xd54142410f873e 0x6940d180bc82ff 0x72601886108353)))) (q (q (q (w 0xfca0eec34707a1 0xb2c2144201855a 0x87613b837a8437 0x7a211bc27305ad) (w 0xc8a130c07b0b2e 0x35c247426784e6 0x25a149c0f30236 0x49c05e42b18136)) (q (w 0xae622a82848567 0x18a165c3f90509 0x5fc1fb406383de 0xbbe001828482ff) (w 0xb1420b42fb8696 0x13d41c242c5883e 0x166401983250952 0xc060a1854f09a6))) (q (q (w 0x34a047c0d9011d 0x14426c4323819a 0x6432e84b2867b 0xdb611c83ac86b7) (w 0x7be10981ef0421 0x121c17980750d19 0x11e24680470042 0x159c21382730869)) (q (w 0x10d2109c3c304e2 0x16d40b4837f0722 0x50c017803702c6 0x1654178830082d3) (w 0x176c07f81430c96 0x714029430185c2 0xf0c0b4830080a7 0x11c1f342138426))))) (q (q (q (q (w 0x10ac1e1821300ba 0x84e02784be808f 0x16ac2d3808f02cd 0x176c17080ff0286) (w 0x171c31f84288603 0xc040ce837f01b6 0x14c1ef81690bb6 0x10ac02380570786)) (q (w 0x16d401b8300808f 0x10ac023800082d3 0x9cc09140478786 0xf1c02384248603) (w 0xc4417e8020808f 0x11c20a8441088a 0xe5c0b442fd887a 0x165a17ec0bf05fa))) (q (q (w 0x12fc2a785b505e2 0xa12188c15f0286 0xfdc1a582610cb6 0x11040018143097e) (w 0x42c26e4261808e 0x2f413080f10aca 0x36417e831102a6 0x17ec0a1859b02be)) (q (w 0xb8407f808e82bf 0x59c0b1807504c3 0x195423542e18286 0xfdc243866b060e) (w 0x13242b2807b01ce 0x2f417085db022a 0x36405f816902a6 0x840a1816702c6)))) (q (q (q (w 0x57c027814302c6 0x176a010c0470006 0x50c0b1816704c2 0x45603484d0808f) (w 0x9720a1c3490405 0xd54289415f83f6 0x5a600c81ca82c7 0x172008c0030021)) (q (w 0x6c40b1405d871a 0x461ab801082c7 0xafa06ac0f301a9 0x42c1a041b18382) (w 0x6e40d880bc8217 0x17740f4825905e6 0x142c1be83790976 0x14b407f80f708da))) (q (q (w 0xf6427880790336 0x3de23684f10496 0x11b428580db06f1 0x3dc27883d90a5a) (w 0x36e278846d0496 0x3de23d85fd041d 0x106207fc3a30509 0x48c21541b18746)) (q (w 0x189c07086328397 0x80e06b857283f7 0x13f212cc3a10899 0x4ac159425d8742) (w 0x11141a9846884c3 0x7de0fb84288567 0x11d215fc33d07ed 0x109c170c12304e6)))))))) (q (q (q (q (q (q (q (w 0xbbc1a28431057e 0xafe1cf809b042a 0x6ec2a881d3084d 0x6408682bf0c52) (w 0x10ac1ed842f00ee 0xbf61cc8284857f 0xafc03b820d0965 0x1884290864b0802)) (q (w 0x83600c80770966 0x83610680190c69 0xafe21883470859 0x16e26c805b0965) (w 0xc461ff83a90819 0x1042050c0a10855 0x85c212433d8746 0x4d40c342178862))) (q (q (w 0xd161aa82ee8683 0x51412480530895 0x19e033829680a7 0xa1214bc4ef0509) (w 0x4f406d4353867a 0xbc40b6413d88da 0x8ee11d825486f7 0x133a12ac0450a89)) (q (w 0xc0bf437f8136 0xa5a0bfc42d074e 0x5f429e42978006 0x5f61d3817f052e) (w 0x15a417381370855 0x109404d819b0072 0x5fe20d8284826f 0x1364009813707a5)))) (q (q (q (w 0x4de04c809302fa 0xc26c80f302fd 0x8540e5417d874e 0xbdc19584b905ce) (w 0xa5c2c8865304e2 0x5f41fb8163085a 0xda4200813701ce 0x26c04c800f074e)) (q (w 0x3c404741378126 0x10bc1a88110811f 0x2fc08b83f7011e 0xc07384f30d12) (w 0x44604c8137001e 0x66a0b1c3570531 0x1a242798141011e 0x5ec0a08594811f))) (q (q (w 0x23c34581110852 0x23e02a80470866 0x446212824b0a2d 0x16220bec1470c0d) (w 0x5f419e41cb80a2 0xbba14bc24b02fb 0x5320bec29d02fa 0x10c41e1814d8766)) (q (w 0x44414e817d0692 0x5f617885f90a4a 0x5f414ec1f105dd 0xa5c08881ff00ee) (w 0x5f617c829c8223 0xa5e1c0813506e1 0x8cc31b81f5053d 0xcca0eac1d5048a))))) (q (q (q (q (w 0x79412885210c2a 0xc17e81f5847e 0xa7e179856e8467 0xde403280e70315) (w 0x79412885210666 0x8fc1198411053e 0x10440fa842e8317 0x62e0c583a3073e)) (q (w 0xf6a119c23d0a95 0x10a402482a905aa 0x8540e282f50316 0x10d41e3842b06c2) (w 0x88411982210786 0x10ca0c5c361065a 0xe74208842903ea 0xb820fac3a30742))) (q (q (w 0x8ce1e3842b042a 0x284051860b07b5 0x8fe1e9842b0147 0x1252128c3c70466) (w 0x94400982330136 0x90415b80708467 0xa9c038808084a3 0x854215824705b2)) (q (w 0x7de10a842b03ee 0xe7421481d50865 0xf1c0fb41d58742 0x48a0fbc233084e) (w 0x173c11f412384f2 0x8cc21381f70136 0x1a428c41f7878e 0x94416d84288467)))) (q (q (q (w 0x3fc1bf42518006 0x9441f5809f07b6 0x8a4118822d09de 0xc0fb83c70856) (w 0x3fc05183d281ff 0xf6a051c3c70856 0x81c23c40ff8246 0xd54217842d0316)) (q (w 0xbbc0fb83f706a2 0xe7c0fa842e8247 0xb3402883610246 0x7541774123878e) (w 0xf1c091822109de 0xc04213412383ee 0x10ac10a81230317 0x28c1e18435078e))) (q (q (w 0x10cc03c81ca8247 0xe841ce84110852 0x10d40c582ef0746 0x28c091822909de) (w 0xf1c1e1842b03ee 0x51c23640a3842a 0x15f421a412381b6 0x7fc010418b84e6)) (q (w 0x75608682ca8397 0x5940b380e50201 0x5960f085e88203 0x7420fac3a107c1) (w 0x11540f282ff031e 0x63e1b581cb08da 0xbd20e8c07b0d15 0xe7422f41f7890a)))))) (q (q (q (q (q (w 0x11cc2ad82b500ba 0x7dc0f185c90356 0xe40a780bd09ea 0x3c415282a3077e) (w 0x11540f2818f03a2 0x115403d81cb08da 0x14820c7c33d0396 0x36a017c033005e)) (q (w 0xbba0e5c46d028a 0xd5c17741d18cbe 0x74e0dd81d283c7 0x81e30886390c39) (w 0xfb2116c0b904d1 0x92c0a64231869e 0x394030414d82da 0x5423c42518616))) (q (q (w 0xa7e1ca831c84d3 0x7f20f7c1ef0371 0x7ba004c1ed0012 0xb1c21441ed838a) (w 0x7f603b857a83df 0x81a151c149097d 0x70411342c780ea 0x38406b830c844f)) (q (w 0xb2e10f85f481af 0xb22047c075011d 0x50c21842d58692 0x71c1e981cd06ce) (w 0x139400780130376 0x5dc2128327023a 0x13642bc820301ca 0x19640a480350302)))) (q (q (q (w 0x84c066838d0062 0xb54219417780ae 0x80e00c8424839b 0x4641308431039a) (w 0x5cc05e80ef035e 0x104406681390cb2 0x5dc21a85c50426 0x14841b9842882e7)) (q (w 0x94417681cd084a 0x196413081750862 0x33409c80350072 0x10cc10981330822) (w 0x109c1fb85c50cf2 0x4ce1fb817307b6 0x4640a481710b45 0x5cc1ed813302c2))) (q (q (w 0x4ce1fb8213019a 0x2f20b9c1450425 0x109209cc2130272 0xc401c853d039a) (w 0x104409c81270862 0x17140b984210426 0x10c405183668273 0x109419383d10692)) (q (w 0x2f429e857901ca 0xc40a480ef0b6e 0x4cc09c81610232 0x104410981730cf2) (w 0x3961fb80cd0b8a 0x10ac0c582a503b1 0x19441e3820b084e 0x33412882e30376))))) (q (q (q (q (w 0xc0c0817f02c2 0x39417b846d0866 0xd41fb81610292 0x114418941338072) (w 0xc0ac8133071a 0xbdc236842f05f2 0xbdc1c9803101ca 0x39406683cf01ca)) (q (w 0x18ec080413387ee 0x4cc076818d0322 0x39417b84b1019a 0x4061fb821307ee) (w 0x10c41e981430405 0x52405e8261024a 0x3c0278647097e 0x404273811903f6))) (q (q (w 0x33417b82e30376 0x3342c780e507ee 0xd2c15f800f87ee 0x13c417740e586b2) (w 0x19e15680668203 0x10ca092c5670865 0xdf421941338642 0x50e00182da8273)) (q (w 0x186c149856d0179 0xe4334417381e6 0x170c219417783d2 0x6362e684328317) (w 0xddc2cc82090bfd 0x10c20c8c14702da 0xfda084c42f0212 0xe1c18e41af8c22)))) (q (q (q (w 0x49c01141cd8b72 0x49e26e84328047 0x10ca0ecc2450865 0xbc4219413f827e) (w 0x7ee1b4838883d3 0xbda0a3c1470865 0x90c219420386d2 0x84e12584328413)) (q (w 0x10ca121c2490865 0x126c2194145828a 0x9261b482f4848b 0x10ca125c5b90865) (w 0x166421942518906 0xb662dd843285ab 0x10ca16dc5df0865 0x16a421942e18be6))) (q (q (w 0xb9e2eb843285c7 0x10ca178c5ff0865 0x162421942f5886e 0xbf6309843285ef) (w 0x10ca17fc3ef0865 0xcdc21943018cf6 0x5b60b68432861b 0x10ca042c0850865)) (q (w 0x94c2194185830a 0x44e1b4811284a7 0x10ca189c3af0865 0x1384219431d870a) (w 0x8601084328643 0x1152023c0470865 0xda4236433786d2 0xd661c18432869f))))))) (q (q (q (q (q (q (w 0xae2188c3690621 0x14c21942b986d2 0xdae1bd843280a7 0x10ca1b8c5a10865) (w 0xda40fb41118222 0xda6306843283ef 0x10ca11dc23b0865 0x53421943738922)) (q (w 0xa7e14f8432829b 0x10ca1bbc58f0865 0x73421941918322 0xde600c8478839b) (w 0x4dc0f881c30851 0xb7c2a482c2826f 0x70e2e0807f0976 0xe426c813705dd))) (q (q (w 0x14403a81590336 0xf042df8072826f 0x136409d80bd05de 0x80c076807500a2) (w 0x6aa09dc13701e6 0xee01d815500fa 0x3b426d813b032e 0x1f609b807500a2)) (q (w 0xd8c0d482bd0011 0xc2c2df81b906be 0xf0403985b3078e 0x8f401c819705de) (w 0x5ec08b820300fa 0x136409b80ed01e6 0x1d402880990026 0x90c076803a8013)))) (q (q (q (w 0x240c5814705e2 0x2603a805109b6 0x26004808f0801 0x187419b80390385) (w 0x136c09183690c22 0x26004807500a2 0x12f4028837902fd 0xee00484110746)) (q (w 0x10aa03ec0770915 0x24c0ef854105ae 0x10aa047c26b04e2 0x61c1f580a90582) (w 0xf4c0478243026a 0x264049801303be 0xde421280090822 0xdac1a083ea811f))) (q (q (w 0x1f4214808f00d2 0xec02880090822 0x23e04d855e8077 0xfda01ec03d0111) (w 0xb3c1fa408986a2 0xabc2c0413788c2 0x55604d86088277 0x10aa0bdc1e90949)) (q (w 0x110a0bfc3db095a 0xa405e41978752 0x70e1e082b88053 0x77e2098449083d) (w 0x14320b1c16307b9 0xa641ab84450226 0xabe1f1843a8227 0x1d426381170c79))))) (q (q (q (q (w 0xf0409580bc857b 0x20c10d42c1850a 0x7c2a681db041a 0xd9409880af0bc2) (w 0xc2c070807506b6 0x86e1018019023a 0x140c02083bb02b5 0x6420780750132)) (q (w 0xf0c08442cf8006 0x86c05f82cf0006 0x2f403a861a8437 0x6410d80f30526) (w 0x64172811c8437 0x56c20042cf8406 0xeec00182cf017e 0x724020838d0a06))) (q (q (w 0x86c00c80750132 0x34a00cc5ed084e 0xe6a020c0f30406 0x71c1e481b503f6) (w 0x38406b80a905d2 0xc405e82610126 0x344308861b040e 0x64069820300ea)) (q (w 0x10600c80410232 0x2fe08b80750325 0x52c33480030385 0xab411840d18786) (w 0x67420e84c30402 0xb1c0688435050a 0x52c33483370006 0x45c05e80bf0352)))) (q (q (q (w 0x10600c80410192 0xd3c19b8079040d 0xa14163841a80f3 0x6400181a300f2) (w 0xd3c160811c80f3 0x1e405e82930192 0xbba03cc0030032 0xaf424740bf869e)) (q (w 0x34420d80bf01a3 0xfdc020801900f2 0x1060c782ee8033 0x104202cc05908b1) (w 0xd1c22740798a72 0x19cc14240d188a6 0x58c089840081af 0x1441bc40e18006))) (q (q (w 0x7142f381208227 0xc8208cc1e50b22 0x52e26c80330062 0x4720adc2cb04f5) (w 0x51416a41638256 0x68e03d868c8327 0x180c19781170421 0x6d417182db03ce)) (q (w 0xf1418f81d70366 0x4cc12880dd078e 0xbd206ec1e90612 0xdcc07a81450176) (w 0x4cc06e80cd03d2 0x180c16d40bb878a 0x2ec09386610676 0x94406e8193078a)))))) (q (q (q (q (q (w 0x7040f340bb83d2 0x7a433082fd0372 0x46c2c340dd8176 0x82c1e3834306ba) (w 0xbf4093814503ce 0xb540da80bb0cc2 0x3761e281e901ba 0x46e0e081e10371)) (q (w 0xf141258243038d 0x46c2c181b30267 0x46e16c80bb03d2 0x3d405e80290c4d) (w 0xf140a2813f0182 0x160c1e3820b028e 0x46c0da81b705aa 0x37405d81e905b2))) (q (q (w 0x3061e382e28053 0x3740148329036e 0x46c09980ba8237 0xca40d980c08177) (w 0xe2a060c0dd0052 0xdcc06780b9078a 0xb6c0dc811702ca 0x30405d80f703d2)) (q (w 0x46c06e80290652 0x2e418d838a8267 0x64c18e80608327 0x174409982db0616) (w 0x46c06081b90176 0x7a406e80290206 0x18606481628053 0x960128105025d)))) (q (q (q (w 0x2e405b806f034d 0x1c0d9810d004a 0x2c404383c70162 0x90c1354007800e) (w 0xaec1278194804b 0x10ac139866480df 0x1a408a803e810f 0x8cc150403f809e)) (q (w 0xf62058c2b500da 0x8ec12540b78246 0xa7a05dc1e90486 0x9605d80250486) (w 0x130a05dc1e90299 0x3341bb40c180f2 0x40e03982ee81bb 0x4160d280f1098d))) (q (q (w 0x46e03b805105ed 0xfda091c00306a5 0x1284177412f89b2 0x2ac00a80908267) (w 0x9602880248123 0x1282053c0a70bc9 0x58e107847903c2 0xa620c9c0030571)) (q (w 0xc1e641958006 0x5ae001816a834b 0x1122087c003021d 0xc08441a78006) (w 0x6a600181de8213 0x65a06bc00301ad 0xc0ea41978006 0xee0ac803a8007))))) (q (q (q (q (w 0xa820dac3d905dd 0x4c24941c383b2 0x27c1f584990136 0x7261ad8424813f) (w 0x13bc0bf80150925 0xb4404f80570136 0x15e1688057037a 0xd2c1a481c907ed)) (q (w 0x554050409f8862 0x556168805707b6 0x15c1ed825509dd 0x9541fb41c982aa) (w 0x75e1a5843083ab 0x72404d835b07ee 0xdac1da81ea83b3 0x10a4022809100ca))) (q (q (w 0x76c29f805707b6 0x7142138015041e 0x5540ec822902f2 0x14403e40918392) (w 0x10e41a4845280fb 0x726151864682f3 0x137a0b0c16107ed 0x52417541d98136)) (q (w 0x77422c414982a6 0xfaa0a9c45d0832 0x3f204ec3d3013a 0x3f608e811f01be) (w 0xac2038c2b500e1 0xd5c1e8411f809a 0x104408f8015084a 0x134050854507ee)))) (q (q (w 0x13604d855f02fe 0x26c045809d07b5 0x22a047c04d011e 0x144299408b8136) (w 0xc840cf409d8136 0xdc01a818d0822 0xf1c13d8541000e 0x14411183f7010a)) (w 0x3c08b013a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136354878382177),(1,131956831371311),(2,109962371203209),(3,4564081967666191848852756422869025),(4,14429937839),(7,15503646766),(8,1080943080708104230),(11,62871780364736984255660168),(12,8523359635189950996526),(14,8892389088408227872910),(16,102816619053134),(17,1085496714558021798),(18,129208120172658),(19,6715299453202066006103),(20,1058472921126355058),(21,70730646931632093518160014),(23,129207314800791),(29,1040449723167072288),(30,8117414168678488031372),(31,113261980008605),(32,13893034094),(33,100065759387671),(35,842273745968218226),(36,14430150809),(38,1008924526514225185),(41,1053960524197716082),(43,61029405171737),(44,1053968771675185248),(45,977394930338185369),(46,126456119107681),(48,1085494515534733454),(49,129206643695786),(51,549489187284803613),(55,8265136760400725508246),(56,123709756686493),(57,128658297176175),(60,12483526717),(62,15503941847),(64,10469777501),(65,123159933321309),(67,1008926171419303968),(68,11677851755),(70,1058442131310518414),(71,968376184130715681),(72,1058472913474953249),(78,14497275937),(79,16107438191),(80,123155772473377),(81,1974481),(83,96217804783761),(88,123709756276893),(90,544998782937817117),(91,1917051),(93,1117021915708088434),(95,15704416366),(96,837755300718993500),(97,113813011087535),(104,1080990369036755034),(105,1040455773099507878),(106,8670987630975357657242),(107,12483190894),(109,15704932475),(110,127005875363954),(112,74961001694404079950422063),(113,1008925627905581208),(114,12281847919),(116,1035945575932575886),(117,508960090381090833),(123,1067469673812541582),(124,1085468127255675049),(125,119857237205085),(126,833264898855452814),(127,684613670324011040),(128,15705260142),(129,128658297176186),(130,129205167038621),(131,129206173704365),(132,1966314),(133,130307833036989),(135,876591),(136,15772377202),(137,127008023109807),(138,12282208401),(140,8892389116448727556303),(141,14698602610),(144,1085484072322023622),(145,1523822),(146,118761685704818),(147,1062978720179241074),(148,824254950418817166),(151,113809789468718),(153,131957100691578),(155,74961665660079549385949243),(156,124258908258418),(157,544998783340470301),(158,128655411290235),(159,12148170866),(161,901211),(162,12282388594),(163,12550824050),(164,115461137539186),(165,8671010159968610631794),(166,136354610241650),(167,103916131229846),(168,136354072584312),(169,8855473106452665548896),(170,79172287078433),(173,8670983143871089336518),(174,702628070041542716),(175,15906595021),(176,127005942538286),(177,594276206294564710765768589423),(178,8670987641972487307438),(180,8634112174271495790767),(181,69823804902845401920643094),(182,15167873138),(185,1058448728514576526),(187,8634062628076712706202),(188,1080983771161682010),(189,8855495628299160641650),(190,13825425511),(191,123155772538913),(193,7382720571),(194,6936818041063652671602),(195,50031738896413),(196,549472143847800858),(197,102815746965618),(199,13893034107),(200,136354609979506),(201,14630674542),(202,942190),(203,63229502382127),(208,8670956116774760267930),(209,1058466321506164911),(210,544983387358937113),(211,8188207183),(212,1080977172749828154),(214,981847946591658006),(215,1058448728715903022),(216,123157785567328),(218,15704997998),(222,123155504037921),(225,990912328974418034),(228,1040432131384664214),(229,15704973435),(230,9150643533480057020530),(231,74961665925842512922214550),(232,131955220758575),(233,896269657999597593),(234,10268844078),(235,16107036719),(236,14698602529),(241,8187928623),(244,129208120270962),(246,8523364152535823220878),(247,981846847683944480),(248,15436726383),(250,119856968982552),(251,8375664083211111284851),(252,120410080772283),(253,134704402956403),(254,129207314800782),(257,15705333875),(258,4501523518525920698442),(259,8670811983992618975386),(260,14295916658),(262,14698537135),(265,14698569842),(267,131955220553809),(270,544983388365709337),(272,132505379938511),(274,123709890445454),(275,1085494517682487497),(278,131953543487632),(279,123709286916241),(283,544988887400505376),(287,15033565217),(290,12617998450),(292,15436898419),(296,1058473471284658290),(297,1053945128820097138),(299,8302003222551797006486),(300,123159933050976),(302,8486484158688973414439),(303,60479246917679),(304,132503232192687),(305,977399330801049742),(307,4464621025927757422624),(308,1040449725315334289),(317,123709622509772),(319,436897548205604886),(320,5973401625),(323,136903627759817),(324,100615851294873),(325,1117015867454570701),(326,436899747497443360),(327,1085496717980590253),(330,1008854150655770649),(331,36574249294429077987876919),(333,12282232974),(334,15436726394),(341,436899197539844125),(343,8265105228602035347534),(345,1117019165250486383),(347,121510733349021),(351,16108011631),(354,72543592795042589885022240),(356,7718420539),(358,1008923428546789520),(362,124259109585010),(363,53332488683552),(366,7584178235),(368,120410080764018),(371,124259512311922),(373,134154512908402),(375,999534),(381,8188207151),(382,1058472919582457970),(383,9187537021625127215218),(384,1058472919582482546),(386,126458200178759),(390,1117014217717112946),(392,837769594504372278),(393,14765744242),(396,1121523315976560841),(398,1121520563573293170),(401,8523413693231168676015),(402,14161477815),(408,8670987641972487217325),(410,1058470170803527855),(411,14630740083),(412,53332219789341),(414,1523835),(415,14497276117),(418,8188125231),(423,15704481907),(428,1121520566325100658),(429,13892968608),(436,1058448728514576498),(437,129208119681138),(438,7489927596308643373082),(440,127008023109746),(442,9150593984536695742522),(443,12282282098),(455,109407313256470),(460,15705358447),(469,1121523315238363340),(472,129207717552335),(475,15101026457),(477,136351656902713),(479,103366643867802),(490,119856432111632),(492,15704998011),(495,1117015867252736089),(498,9150621011629736509529),(504,67705601827569014437273659),(509,131957100232815),(510,1053965465556877359),(525,15705161839),(543,12282208409),(547,12282282144),(561,13892845713),(562,1035951073422860384),(565,1053962173465280654),(573,113813011112078),(574,8671005645374336917646),(575,1058459725644292241),(580,129207382008015),(587,544999333096513592),(591,136351858401432),(592,131957100691567),(593,14765744338),(594,1080993118353318063),(595,118209782169742),(597,123709890977992),(602,14631256187),(603,1013431426891784399),(605,120410617782426),(608,113811266068650),(610,16107815023),(611,12617998506),(614,12550668441),(621,14429937824),(625,1085494517078286505),(630,13825335343),(632,15705260155),(635,1040455772025569327),(636,129206173802669),(640,544999333096259609),(641,12550611086),(642,7933045809333962743950),(643,102816753819802),(653,103915594293390),(654,1035927981598785678),(656,1058466323049865370),(657,13892706350),(659,14765744330),(661,127007620407462),(664,8670987648019868377263),(666,113811803005103),(667,8670992152169519997106),(669,1040449723772100783),(670,1040449725517127830),(671,1058466322915647630),(675,12550611089),(678,114363102478511),(681,128658296397871),(685,1085494518957400233),(687,14429716637),(701,1058466322848104590),(703,12282232989),(704,544998783004925981),(710,53332421574688),(712,127008090284239),(714,1053945129088696474),(722,12282232986),(726,534850550051423518200377278608),(727,995357646566055968),(731,116010759012502),(735,1085494518957334697),(741,123705327009934),(744,1085496717980852429),(753,436896997308571670),(754,96218006110353),(757,1080993118353580239),(759,986399382491603098),(760,1040445877025063113),(762,1058460275534569670),(768,113810192122001),(772,10738704537),(773,1286297),(779,436896997979717657),(780,102266796204086),(781,102816485294234),(782,1058449279075868826),(786,1085463728604979342),(790,8670987648019868508330),(791,1117012562409168989),(792,842272098311438490),(794,14698569870),(801,126457662529583),(803,1040432681274695830),(807,14698340512),(809,8523413693780991590574),(811,14429667470),(815,131955220668463),(818,119853277708320),(819,544988887333396512),(822,131956026073200),(824,1053962166686457949),(825,12483256435),(826,702628070041591868),(827,8670987648569691291822),(833,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2567623,get4 s2567623 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2567623 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4214815d0869 0x10d2042c09b0abe 0x22e20883eb0b02 0x27400382830109) (w 0x8ba003c09b08c6 0x1c115827b067e 0x1e047804d03b2 0x12d2026c12d07ed)) (q (w 0x26c26d800703b2 0x9b4131826e800f 0x23e1ad83f6810b 0x854169838f0421) (w 0x47e1c08496813b 0x4b6123805104d5 0xfda0aec073017d 0x74c0b540ed81da))) (q (q (w 0x5cc1fb416b83d2 0x5ee0bd83f682e7 0xfda0c6c32307ed 0xdd42c6419f866a) (w 0xd3423741d3882e 0xd1c20441d988d2 0x3f432341dd8816 0x74e0e9841881fb)) (q (w 0x3f606681c901f9 0x6e40e0831504a1 0x7a42e8814505aa 0x9cc2c88426828b) (w 0x7140ad41c184e2 0x69c212415b8b22 0x77e07282ee834f 0x60a07ec0fd07ed)))) (q (q (q (w 0x8741ed41838692 0x8061d481e283d7 0x302105c6730351 0x30624482a7056e) (w 0x302107c237084d 0x17c2060c1e5044e 0x79429384ab096e 0x69e0d384308423)) (q (w 0x10c210ac2650b6d 0x86e208842f05ba 0x116210ec4a1017d 0x4a405e4223878e) (w 0x52405e408d811a 0x8ae02e84648253 0x7b2117c3a30845 0x11720f6c59104fa))) (q (q (w 0x4e2118c43b0692 0x111209cc0330062 0x10ba119c4710692 0x77417740898112) (w 0x9c42c883e483bb 0x7b614381ec8477 0xf7a121c54d07ed 0x31c1fb423b8476)) (q (w 0x33e08680ce818f 0xfda077c0ef07ed 0x43400d40f381e6 0x47608e83f68037) (w 0x3d2095c12b07ed 0x3341fb40f5821a 0x4e00983f6819b 0xfda08bc11707ed))))) (q (q (q (q (w 0x4341fd40c98192 0x93e19883f68497 0xfda061c0c307ed 0x138c1fb42518a36) (w 0x98e23f83f684ab 0x194a132c51d07ed 0x14c41fb426d821a 0x9ee14783f684df)) (q (w 0xfda13ec53507ed 0x5a41fb4017802e 0xa0e29d83f682d3 0xfda142c5bf07ed) (w 0x43433b428785fe 0x3e607c83f6851f 0x16520c2c18507ed 0x4341294293821a))) (q (q (w 0x7600e83f684a7 0xfda14cc5e507ed 0x3541fb429f8c3a 0xa8626083f681ab) (w 0xfda02dc05b07ed 0x9841fb420d841a 0xa8e31283f684c3 0xfda156c36907ed)) (q (w 0x4340b242b1894a 0x81e10383f682cb 0xfda011c02307ed 0x241fb403b8076) (w 0x44e08983f68013 0xfda0a5c14b07ed 0x1841fb41a38346 0xad623e83f680c3)))) (q (q (q (w 0xfda01fc10d007d 0x29c1fb40dd81ba 0x7260e483f6814f 0xfda044c10d0111) (w 0x1c213408d811a 0xade04d808e821b 0xae623083f10899 0x10a215dc0a5011d)) (q (w 0xeec28041438286 0x2d41f580a507b6 0x5b215ec1590702 0x28c13282430656) (w 0x83c2918051025e 0x83421482a9057a 0x5640918355011e 0x1044215842d0792))) (q (q (w 0x28e20883a3053a 0x10b404d808f02f9 0x104421683a3068a 0x182405040a38146) (w 0xa620b6c09b03aa 0xd84196417d80d2 0x83e291853f03ca 0x7aa051c0a30869)) (q (w 0xf1c15f41eb860a 0x28e19e80a305de 0x19e22b806707e9 0x48a053c069014d) (w 0xaec0134265857e 0x992013c18707d6 0x7f2051c0a30786 0x27430b41878a46)))))) (q (q (q (q (q (w 0x3ec15d83db0086 0x10ac2148273051a 0x109c2918159086a 0x2760518113030e) (w 0x10c421281830851 0x28c04e841100fa 0x10c4133842481f7 0x27421384350856)) (q (w 0x2a42af409d81f6 0x5e405a823281f7 0x6a407d83eb05de 0x28c0ad807d066e) (w 0x9dc0d640b5813a 0x10941ed80430422 0xb2404f8349015a 0x56421384350862))) (q (q (w 0x2a605480b0815b 0x27405180ad0821 0x244118409d816a 0x26c047820a815b) (w 0x26c04f82c9013a 0x47c213409d813a 0x182c1dd409f8076 0x27e21a8159013e)) (q (w 0x10ac04f813b07d5 0x27e20880a3086a 0x26c0b6817d0379 0x2840ea817e8163) (w 0x27e04f80b1016b 0x27604f83c70139 0x104404e81970861 0x2c617d8430813f)))) (q (q (q (w 0x199207dc2ed051d 0x89c2f741138232 0x10a41f581e500da 0x44c21386670276) (w 0x10ac06b84ed0382 0x10d4208809f013a 0x1b604f83c70146 0x44e20c809101ad)) (q (w 0x113208cc0910855 0xe0414b836f01f6 0x4d408680910876 0x44c16483570752) (w 0x276051806d013a 0xb2404e809108c1 0xf1c03680a30226 0x6ec27b406d813e))) (q (q (w 0x45c31682fc8123 0x73406980330132 0xdac0a680bd0296 0x7a413d8285004a) (w 0xf240a68028813b 0x109a04ec1e9013a 0x1b405d8025010e 0xa2043c4350146)) (q (w 0x28c043809f8176 0x464177408780da 0x27c0518087067a 0xcca036c0a300da) (w 0x4ba043c1e501ea 0x61c26240bb80ee 0x3d4043865e81eb 0xf0c1a180878246))))) (q (q (q (q (w 0x57c04340f580da 0x21e03683c301ea 0x106420b82a90409 0x9c21440f5867a) (w 0x109c07a81350856 0x3d60ed808702b2 0xc1c11a801f0239 0x148c121808f08f6)) (q (w 0xeac07a832d0186 0x7e1a180a300da 0x7e00f84c50245 0x1062047c0ad0245) (w 0x1e40c440ad858a 0x38c02d82bb00ca 0x8b406f81fb0736 0xc0c183811d0262))) (q (q (w 0xcf4031832d01ce 0x7b412180c304c6 0x7840db852301ee 0x98c043806d015a) (w 0x28202dc0a3003e 0x98c02d81bd0576 0x13140a1401f803e 0x2c200fc087003e)) (q (w 0xf0c00f805b867a 0x41c150401f80da 0x7e00f80ef03ca 0x109a01dc03b0145) (w 0x10a409a803b004e 0x7c0ac84110856 0x69c03683c300b6 0x7e03683c3067a)))) (q (q (q (w 0xf0c02d4027856e 0x28a013c06d004e 0xf0c013801f011e 0x7e03683c500da) (w 0x6e2013c20906b1 0xa1c013831d049e 0x2c401dc1e90632 0x7c051806d067a)) (q (w 0xb5c30582ae80c7 0xc4c25d82a70586 0x8c41a4836b0426 0x79c0f9812680f3) (w 0x1e418e830101de 0xbbc0128431004e 0x1b40f4833d050e 0x744031801f0146))) (q (q (w 0x1b41e2833d00c6 0x9c0b281b8804b 0x9e0f483190076 0xa6404980450379) (w 0x26c00f80a306d6 0x74403683c5004a 0xcf4051801f004e 0x7e03683c300da)) (q (w 0x10d410681c10cc9 0x7c10d40258856 0xee1ec8132804f 0xe62022c01f0369) (w 0xf6a031c045003e 0x10ac02b815503aa 0x9420d40578112 0x2240228063003e))))))) (q (q (q (q (q (q (w 0x7c02b8045003e 0xf0c01383c7008a 0x960ee801f804e 0x54a013c069025d) (w 0x7c200818f0d06 0x15e00f8400808b 0x15c031c04f01f9 0x116022806d8a46)) (q (w 0x2ca012c33d0049 0x9f40ba816f011a 0x940278097004e 0x9601d80450a46) (w 0x15a013c04f0175 0x11aa007c025001e 0x10402b40258056 0x95c10f81628057))) (q (q (w 0x109c1b680e88077 0xac06880370076 0x3c2918027031e 0x15c027812f00ca) (w 0x127c06c81288057 0xf1413e8377006e 0x13c09785cb0056 0x3e00780570a46)) (q (w 0x18a015c5230535 0x3e02b800f0a46 0x8a400b403b841e 0x127c059800d009a) (w 0x1240348167000a 0x4bc015827d006a 0x13c04281bf0372 0x17403340058a46)))) (q (q (q (w 0x3a403481db0572 0x74c027812f0a46 0x15c0c782490076 0x1414148826a801b) (w 0x9f40df8037036e 0x3c0068085000a 0x15c027812f0a46 0x162002c00f078e)) (q (w 0x20c177827105ae 0x129c01b806904d6 0xf1c013802500aa 0x15c0c7800f000a) (w 0x1600783c30a46 0x72006c0530049 0xdc1bb8149018e 0x148c027812f04fa))) (q (q (w 0x5c013800c802f 0x15c0028523001e 0xa002c2b700da 0x360028057031e) (w 0x1400f83450811 0x3c00f8618801f 0x88a00bc041001f 0x5c1aa846900ba)) (q (w 0x36007800d000a 0x340e080c10cc9 0x148418385b6801f 0x13c11380770342) (w 0x34002828f03ca 0x2c0a7803c802f 0x1bc059849f0302 0x32c04985f500be))))) (q (q (q (q (w 0x16dc19280370442 0x15429e824d04d2 0x5c00681c50b22 0x10ac00783c88017) (w 0x8ec21f8136801f 0x11843178239051a 0x109c0e9800f08ae 0xf2417c80170016)) (q (w 0x32005c00d00ae 0xf2402b800b028a 0x14087842e8017 0xc3418940058016) (w 0x77c218400b8426 0xf1c006c057031e 0x1802002c005001f 0x26c050817f0096))) (q (q (w 0x1004007809b0afe 0x32002c005003e 0xb22002c0050786 0x1044218840101ca) (w 0x374132400d803e 0x3602d800d00ae 0x5fa007c2710249 0x7c406b401780d2)) (q (w 0xcac07c401d800a 0x16dc0c680bd054a 0x13c03e80770392 0x33400680050046) (w 0xae02f8180804f 0xa0c0e48447025a 0x80c2ad818d00aa 0x1402b80cd004e)))) (q (q (q (w 0xaaa013c00d003a 0x10141eb83e904f2 0xa8c0668407081e 0x7c00981d5014e) (w 0x73c0e34013801a 0xc9c1b382cd0a56 0x95418b81710ab6 0x16dc05e826101f2)) (q (w 0x8c0b0804f0392 0x8e066800d000a 0x9ac0e4802b088d 0x63402a8283042a) (w 0x8c101855b061e 0x9c0098057019a 0x4e006801d000a 0x7c201831103c5))) (q (q (w 0x9e0098023800a 0xae21580810115 0x10aa01ac0ab0c9d 0xfac03e83df0672) (w 0x9c00e8035022a 0x86414480fe803b 0x10d41e980770056 0x740118005084a)) (q (w 0x10a200ec42b0026 0x1420884ed04be 0xf1c00e80130047 0x15fc2004013801a) (w 0x7605a809b003e 0x4e009800d078e 0x1420882010849 0x4e00683c30026)))))) (q (q (q (q (q (w 0x7e117805d0361 0x15c177822b0565 0xf1c02b801f000a 0x4c005401f801a) (w 0x10ac04082368017 0x2c02b4027886a 0x4c06e801e8017 0x15c002803f00ae)) (q (w 0x9c0078426800b 0x15c009842b0cca 0x341e380050016 0x740058022800b) (w 0xf0c00683c7000a 0x9241584005801a 0x794170400b800a 0x67c124800d800a))) (q (q (w 0x12007c00503ca 0x2c03d8013855a 0x5dc002400b800a 0x7e0788004803b) (w 0x12011c0f30009 0x1ec0024027828e 0xd603580048057 0x1201bc0750009)) (q (w 0x66c002403b8332 0xfe0768004807b 0x12020c1410009 0xedc0024045899a) (w 0x12e29b80048093 0x12026c18b0009 0xb9c0024053898e 0x15e281800480ab)))) (q (q (q (w 0x1202dc26f0009 0x141c002405f89b6 0x1960fc800480c7 0x12033c5470009) (w 0x6140024069877e 0x1b6318800480d7 0x12037c2930009 0xa7c002407584a6)) (q (w 0x1e60d7800480ef 0x1203dc0d50009 0x11c00240218042 0x1f609e8004808f) (w 0x12040c1f70009 0x81c00240858562 0x22e0c88004810f 0x12046c61b0009))) (q (q (w 0x6400240098012 0x23e0bd80048033 0x1204bc1a30009 0x5cc00240a1856a) (w 0x29e08280048147 0x872002c2450009 0xbcc02a40ad8016 0x9e01380da816b)) (q (w 0x2b400584a105de 0xd3c1cc82ee8017 0x76402e8058815b 0x1640e582ee80b3) (w 0x2e00583c3012e 0xcdc12480850265 0x176278813280b3 0x21a02dc24900b5))))) (q (q (q (q (w 0xc4251809300fe 0x1ec03c80770072 0x1de12480ad0056 0x1e602d85230141) (w 0x40c004807702d2 0x1de03b8079066e 0x4ba03cc00902d1 0xac00982f30272)) (q (w 0xac009810300ee 0xac009802700ee 0xdc009402780ee 0x9c03c807780ee) (w 0x9c27880770206 0x1cc080402780ee 0x2e005802680e7 0x2429180a30049))) (q (q (w 0x9402d8012804b 0xdc005802500e6 0x2c1e3821c8017 0x8c0ae400f801e) (w 0xe40384023801e 0x14c01e807b0356 0x2c011801d011a 0x2d2007c00f0492)) (q (w 0x164007c00f0026 0x174009800b078e 0xdc00583c7001e 0x3e0f584348017) (w 0xd9a009c6750855 0x106c177401d8216 0x9605b82ee8047 0x9e29182510075)))) (q (q (q (w 0x69a01dc033025d 0x6401f8027073a 0x16600580370012 0x2c02c808f0211) (w 0xf1c0ce801280b3 0x6401f8053014e 0x106c05f40138012 0xfc21a80270026)) (q (w 0xdc1e180090032 0x12009c0590016 0x71c0d9852b003a 0xc5c09582550a46) (w 0xfc05e80c900c2 0x4c1e1809d0012 0x132002c0590016 0x160098005006e))) (q (q (w 0x55c175803b0045 0x1f405c806b027e 0x4c1e1809d000a 0x1601b80590016) (w 0x199c21a40038006 0x1ba004c4290856 0x178a005c0050082 0x10ac18283db0086)) (q (w 0xac0c9401384b6 0x1400d86568033 0x140eb8194803b 0x19c00d8056804f) (w 0xfe07084268077 0xa2c05c80630b59 0xb0c0d581b30786 0x24c27c807f0166)))))))) (q (q (q (q (q (w 0x541238241005a 0xbc0f2848900ca 0x652016c57b0a42 0xf2017c00509da) (w 0x8f401c81210656 0x1413681c50a7a 0xd540138051085a 0xe60178005032a)) (q (w 0xe4101826d0aa5 0xe60178195000a 0x109c01383c30011 0xe40178027005a) (w 0x140ca8351085e 0x156c00084588013 0x53c00f80bd0102 0xf0c0208069007a))) (q (q (w 0x6541aa8027009e 0x240058009000a 0xec01f4001806e 0xf0c0008007000a) (w 0x404d85a5004e 0x2427680188013 0x5411f4009800a 0xdc005c09b012a)) (q (w 0x17a000c0010012 0x400e8009815e 0x6c0578092802b 0x7631a80330033) (w 0x33c06986430329 0xc4025806d0172 0x5400e80af0126 0x89200ac0050002)))) (q (q (q (w 0x7425180150036 0x26200ac001000a 0x1400a804f0032 0xf1c32f40158002) (w 0x400280198326 0x2a400c4015802a 0x5600a8001000a 0x540c983b10001)) (q (w 0xd2c1e38430802b 0x60008005002a 0x40028089017e 0x7a40454001806e) (w 0xac2d781c2802b 0x421881ef000e 0x661e18007084a 0x1c000811b0cc9))) (q (q (w 0xf6c00c843504f2 0x7a404840078856 0x10c002801304fe 0xf6c003842704ea) (w 0xf6a009c42b0002 0xd403a4019852a 0x6e000800502fe 0x6c00c83c3042d)) (q (w 0x10ac00384270026 0x3c0b580248027 0x109c0218013086a 0x13b4000842b000e) (w 0x1e20083db000a 0x240084013878a 0x46c014842d018a 0x3a004c001000a))))) (q (q (q (q (w 0x40048427013e 0x4c0038401084a 0xf1c0848007078e 0x13c0234007800e) (w 0x13b40a180010056 0x152003c007000a 0x52004c00103d2 0x7a42f5400f8002)) (q (w 0x36000800c8023 0x10ac33280110049 0xf0c1e283db0502 0x40038371084e) (w 0x4600283c303ae 0x44009c00f016d 0x44007808905de 0x40884011800a))) (q (q (w 0x140158074802b 0xd5401240198002 0x14008801b885a 0xd5400a8142803b) (w 0x10b400e8005002b 0x5c00540118022 0x2c1e280128017 0x92c17780070022)) (q (w 0x141e283c7001e 0x5e00380110016 0x1c00883c50015 0x7d412e81a4803b) (w 0x434002800d02a2 0x40ff80210802 0x7400b80070022 0x5c001400d816e)))) (q (q (w 0x4400583c7001a 0x1e0228003800e 0xf54052808301d5 0x96433680070156) (w 0x2dc00183c30012 0x2c400240078026 0xdc40114009800e 0x19c411b40018002)) (q (w 0xbbc1a883fd08de 0x3c00084270032 0x1400380090786 0xc04d80448003) (w 0x5421640018002 0x1400d8001000a 0x180490002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h59 h67 h69 h73 h79 h95 h96 h126 h128 h136
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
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
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2567623 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R Z1982 u167 167),(R (R Z4035 u32 32) u96 96),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z716,Z2254,Z716,Z716⟩,⟨(R u82 Z1108 82),(R (R Z2620 u59 59) u179 179),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1446 u96 96),(R u62 Z2966 62),(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z402,Z2040,Z4062,Z402⟩,⟨Z792,(R (R Z2325 u111 111) u125 125),Z792,Z792⟩,⟨Z1182,Z2700,Z1182,Z1182⟩,⟨(R u62 Z1519 62),(R u63 (R u62 Z3127 62) 63),(R u62 Z1519 62),(R u62 Z1519 62)⟩⟩,⟨⟨Z512,(R u73 Z2097 73),Z4110,Z512⟩,⟨Z922,(R Z2380 u126 126),Z922,Z922⟩,⟨(R u73 Z1273 73),(R (R Z2804 u114 114) u126 126),(R u73 Z1273 73),(R u73 Z1273 73)⟩,⟨Z1778,(R (R (R u63 (R Z3247 u59 59) 63) u64 64) u191 191),Z1778,Z1778⟩⟩,⟨⟨Z614,(R (R Z2195 u59 59) u171 171),Z4139,Z614⟩,⟨(R u82 Z1009 82),Z2476,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 Z2899 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1881,Z3930,Z1881,Z1881⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z1991,Z4044,(R (R Z294 u66 66) u69 69)⟩,⟨Z722,Z2258,Z722,Z722⟩,⟨(R u82 Z1119 82),(R (R Z2641 u119 119) u123 123),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R Z1471 u157 157),(R (R Z3016 u114 114) u126 126),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z2047,(R (R Z4069 u32 32) u96 96),(R u73 (R u65 Z437 65) 73)⟩,⟨(R u79 Z807 79),(R u62 Z2332 62),(R u79 Z807 79),(R u79 Z807 79)⟩,⟨Z1214,Z2736,Z1214,Z1214⟩,⟨(R (R Z1549 u96 96) u126 126),(R u63 Z3137 63),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩⟩,⟨⟨(R u73 Z542 73),(R u73 Z2106 73),Z4121,(R u73 Z542 73)⟩,⟨Z950,(R u63 Z2390 63),Z950,Z950⟩,⟨(R u82 Z1316 82),(R u63 Z2814 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1795 u67 67) u97 97),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨(R u79 (R u73 Z645 73) 79),(R Z2218 u111 111),Z4156,(R u79 (R u73 Z645 73) 79)⟩,⟨Z1027,(R u128 Z2481 128),Z1027,Z1027⟩,⟨Z1394,Z2912,Z1394,Z1394⟩,⟨(R (R Z1901 u69 69) u97 97),Z3944,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z310,(R (R Z2009 u111 111) u119 119),(R (R Z4050 u32 32) u96 96),Z310⟩,⟨(R (R u79 Z772 79) u111 111),Z2275,(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R Z1155 u151 151),Z2652,(R Z1155 u151 151),(R Z1155 u151 151)⟩,⟨Z1490,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1490,Z1490⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z2056,(R (R Z4075 u32 32) u96 96),(R u73 (R u65 Z446 65) 73)⟩,⟨Z818,Z2356,Z818,Z818⟩,⟨(R Z1234 u96 96),(R Z2749 u119 119),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u63 Z1571 63),(R (R (R u62 Z3200 62) u64 64) u190 190),(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),(R u98 Z2151 98),Z4128,(R u79 (R u73 Z551 73) 79)⟩,⟨(R (R Z966 u67 67) u81 81),Z2435,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R u82 Z1328 82),(R u63 Z2821 63),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u98 Z1828 98),Z3902,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R u73 Z651 73),Z2223,Z4163,(R u73 Z651 73)⟩,⟨Z1058,Z2525,Z1058,Z1058⟩,⟨Z1428,(R (R Z2935 u59 59) u185 185),Z1428,Z1428⟩,⟨(R u98 Z1936 98),Z3952,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z2020,Z4056,(R u79 Z346 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R Z2300 u173 173),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2681,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z3116 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z2076,Z4104,(R u73 (R u65 Z452 65) 73)⟩,⟨(R u82 Z907 82),Z2364,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u73 Z1264 73),(R u62 Z2755 62),(R u73 Z1264 73),(R u73 Z1264 73)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3240 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨Z597,(R u98 Z2160 98),Z4135,Z597⟩,⟨(R u82 Z998 82),(R (R Z2459 u64 64) u176 176),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1341,Z2859,Z1341,Z1341⟩,⟨(R u98 Z1841 98),Z3924,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u79 Z660 79),Z2242,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2594,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1440,(R (R Z2961 u123 123) u125 125),Z1440,Z1440⟩,⟨(R u98 Z1944 98),Z4028,(R u98 Z1944 98),(R u98 Z1944 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1983 u167 167),Z4038,(R (R Z190 u66 66) u67 67)⟩,⟨Z719,Z2255,Z719,Z719⟩,⟨(R u82 Z1109 82),Z2623,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1447,Z2994,Z1447,Z1447⟩⟩,⟨⟨Z404,Z2041,Z4063,Z404⟩,⟨Z795,(R (R Z2326 u111 111) u125 125),Z795,Z795⟩,⟨Z1192,(R Z2724 u181 181),Z1192,Z1192⟩,⟨Z1532,(R u63 (R u62 Z3128 62) 63),Z1532,Z1532⟩⟩,⟨⟨Z522,(R u73 Z2100 73),Z4111,Z522⟩,⟨Z934,(R Z2381 u126 126),Z934,Z934⟩,⟨Z1274,(R (R Z2805 u114 114) u126 126),Z1274,Z1274⟩,⟨Z1780,(R u128 (R u127 Z3295 127) 128),Z1780,Z1780⟩⟩,⟨⟨Z615,Z2198,Z4153,Z615⟩,⟨(R u82 Z1010 82),(R u128 Z2477 128),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u128 Z2902 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1886,Z3931,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1997,Z4046,(R (R Z296 u66 66) u69 69)⟩,⟨Z723,Z2270,Z723,Z723⟩,⟨(R u82 Z1120 82),(R (R Z2642 u119 119) u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z1473 u157 157),(R (R Z3017 u114 114) u126 126),(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z2052,(R (R Z4070 u32 32) u96 96),(R u73 (R u65 Z440 65) 73)⟩,⟨(R u79 Z808 79),Z2333,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1215,Z2745,Z1215,Z1215⟩,⟨(R (R Z1552 u96 96) u126 126),(R u63 Z3138 63),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩,⟨⟨(R u79 Z544 79),(R u73 Z2109 73),Z4122,(R u79 Z544 79)⟩,⟨Z952,(R u63 Z2394 63),Z952,Z952⟩,⟨(R u82 Z1319 82),(R u63 Z2815 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3317,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z2219 u111 111) u123 123),Z4158,(R u79 Z647 79)⟩,⟨Z1039,(R Z2483 u111 111),Z1039,Z1039⟩,⟨Z1404,Z2920,Z1404,Z1404⟩,⟨(R (R Z1903 u69 69) u97 97),(R (R Z3946 u32 32) u96 96),(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z2010 u111 111) u119 119),Z4053,(R u79 Z334 79)⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2276,(R (R (R u79 Z773 79) u95 95) u111 111),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1156,Z2678,Z1156,Z1156⟩,⟨(R Z1494 u95 95),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z2059,(R (R Z4076 u32 32) u96 96),(R u73 (R u65 Z447 65) 73)⟩,⟨(R Z829 u96 96),Z2357,(R Z829 u96 96),(R Z829 u96 96)⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z1235,Z1235⟩,⟨(R u98 Z1735 98),(R (R (R u62 Z3201 62) u64 64) u190 190),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u73 Z554 73),(R u98 Z2154 98),Z4129,(R u73 Z554 73)⟩,⟨(R (R Z967 u67 67) u81 81),Z2446,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R u82 Z1329 82),(R u63 Z2823 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1829 98),(R (R Z3903 u32 32) u96 96),(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z654,Z2229,Z4165,Z654⟩,⟨Z1064,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1064,Z1064⟩,⟨Z1429,(R (R Z2938 u59 59) u185 185),Z1429,Z1429⟩,⟨(R u98 Z1937 98),Z3956,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z2021,Z4059,(R (R Z349 u67 67) u69 69)⟩,⟨Z777,(R Z2302 u173 173),Z777,Z777⟩,⟨(R (R Z1179 u95 95) u119 119),Z2682,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3121 u123 123),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u73 Z455 73),Z2093,Z4105,(R u73 Z455 73)⟩,⟨(R u82 Z910 82),(R Z2376 u126 126),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u73 Z1267 73),Z2782,(R u73 Z1267 73),(R u73 Z1267 73)⟩,⟨Z1746,(R u63 Z3244 63),Z1746,Z1746⟩⟩,⟨⟨Z598,Z2170,Z4136,Z598⟩,⟨(R u82 Z999 82),(R (R Z2460 u64 64) u176 176),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2883 u64 64) u184 184),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩,⟨Z1852,(R (R Z3925 u32 32) u96 96),Z1852,Z1852⟩⟩,⟨⟨(R u73 Z663 73),Z2250,(R u73 Z663 73),(R u73 Z663 73)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2615 u59 59) u179 179),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R Z1442 u96 96),(R Z2963 u125 125),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u98 Z1948 98),Z4029,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z1984 u167 167),Z4040,(R (R Z191 u66 66) u67 67)⟩,⟨Z720,Z2256,Z720,Z720⟩,⟨(R u82 Z1113 82),Z2630,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1455,Z2995,Z1455,Z1455⟩⟩,⟨⟨Z405,Z2042,(R (R Z4067 u32 32) u96 96),Z405⟩,⟨(R u79 Z804 79),(R (R Z2328 u111 111) u125 125),(R u79 Z804 79),(R u79 Z804 79)⟩,⟨Z1211,(R Z2726 u181 181),Z1211,Z1211⟩,⟨Z1534,(R u63 Z3135 63),Z1534,Z1534⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),Z2102,Z4112,(R u79 (R u73 Z539 73) 79)⟩,⟨Z935,(R u63 Z2385 63),Z935,Z935⟩,⟨(R u73 Z1277 73),(R u63 Z2808 63),(R u73 Z1277 73),(R u73 Z1277 73)⟩,⟨Z1789,(R u128 (R u127 Z3296 127) 128),Z1789,Z1789⟩⟩,⟨⟨Z618,Z2211,Z4154,Z618⟩,⟨(R u82 Z1011 82),Z2479,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u128 Z2903 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1892,Z3934,Z1892,Z1892⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z2005 u111 111) u119 119),Z4047,(R (R Z298 u66 66) u69 69)⟩,⟨(R u79 Z752 79),Z2271,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1129,(R (R Z2645 u119 119) u123 123),Z1129,Z1129⟩,⟨Z1478,Z3071,Z1478,Z1478⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z2053,(R (R Z4073 u32 32) u96 96),(R u73 (R u65 Z441 65) 73)⟩,⟨(R u79 Z810 79),(R u62 Z2339 62),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1218,(R (R Z2747 u119 119) u125 125),Z1218,Z1218⟩,⟨(R u63 Z1566 63),(R u63 Z3140 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z2145 98),Z4124,(R u79 Z545 79)⟩,⟨Z961,(R u63 Z2396 63),Z961,Z961⟩,⟨(R u82 Z1323 82),(R u63 Z2817 63),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1826 98),Z3488,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z2221 u111 111) u123 123),Z4159,(R u79 Z648 79)⟩,⟨Z1051,Z2488,Z1051,Z1051⟩,⟨Z1423,(R (R Z2933 u59 59) u185 185),Z1423,Z1423⟩,⟨(R (R Z1904 u69 69) u97 97),Z3949,(R (R Z1904 u69 69) u97 97),(R (R Z1904 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z2011,Z4054,(R u79 Z335 79)⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z2297 u173 173),(R (R (R u79 Z774 79) u95 95) u111 111),(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1161,Z2679,Z1161,Z1161⟩,⟨(R (R Z1495 u95 95) u125 125),(R u128 Z3109 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z2063,(R (R Z4077 u32 32) u96 96),(R u73 (R u65 Z449 65) 73)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2359,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1248,(R (R Z2752 u119 119) u125 125),Z1248,Z1248⟩,⟨(R u98 Z1736 98),(R u63 Z3238 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u79 Z557 79),(R u98 Z2157 98),Z4130,(R u79 Z557 79)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2456 u64 64) u176 176),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u82 Z1331 82),(R u63 Z2824 63),(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u98 Z1836 98),Z3908,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨(R u79 (R u73 Z656 73) 79),Z2230,(R u79 (R u73 Z656 73) 79),(R u79 (R u73 Z656 73) 79)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z1430,(R (R Z2959 u123 123) u125 125),Z1430,Z1430⟩,⟨(R u98 Z1942 98),Z3959,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨Z353,Z2031,Z4060,Z353⟩,⟨Z788,Z2307,Z788,Z788⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2697 u114 114),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1500,(R u63 (R u62 Z3125 62) 63),Z1500,Z1500⟩⟩,⟨⟨(R u73 Z491 73),(R u73 Z2094 73),Z4108,(R u73 Z491 73)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2378 u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1268,Z2783,Z1268,Z1268⟩,⟨Z1763,(R u63 Z3245 63),Z1763,Z1763⟩⟩,⟨⟨Z607,(R (R Z2191 u59 59) u171 171),Z4137,Z607⟩,⟨(R u82 Z1000 82),(R u128 Z2473 128),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1369,(R (R Z2884 u64 64) u184 184),Z1369,Z1369⟩,⟨Z1866,Z3928,Z1866,Z1866⟩⟩,⟨⟨Z709,Z2252,Z709,Z709⟩,⟨(R u82 Z1103 82),(R (R Z2616 u59 59) u179 179),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1443 u96 96),(R (R Z2964 u123 123) u125 125),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z1955,Z4030,Z1955,Z1955⟩⟩⟩⟩,⟨⟨⟨⟨Z288,Z1988,Z4041,Z288⟩,⟨Z721,Z2257,Z721,Z721⟩,⟨(R u82 Z1115 82),Z2636,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z1470 u157 157),Z3001,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z2043,(R (R Z4068 u32 32) u96 96),(R u73 (R u65 Z434 65) 73)⟩,⟨(R u79 Z805 79),Z2329,(R u79 Z805 79),(R u79 Z805 79)⟩,⟨Z1212,Z2733,Z1212,Z1212⟩,⟨(R (R Z1548 u96 96) u126 126),(R u63 Z3136 63),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨(R u73 Z541 73),(R u73 Z2103 73),Z4115,(R u73 Z541 73)⟩,⟨Z948,(R u63 Z2388 63),Z948,Z948⟩,⟨(R u73 Z1280 73),(R u63 Z2811 63),(R u73 Z1280 73),(R u73 Z1280 73)⟩,⟨(R (R Z1794 u67 67) u97 97),(R u128 (R u127 Z3298 127) 128),(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z628,(R (R Z2217 u111 111) u123 123),Z4155,Z628⟩,⟨Z1023,(R u128 Z2480 128),Z1023,Z1023⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2908 u119 119),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3938,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z300,(R (R Z2008 u111 111) u119 119),Z4048,Z300⟩,⟨(R u79 Z755 79),Z2273,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1154 u151 151),(R (R Z2646 u119 119) u123 123),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨Z1481,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1481,Z1481⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z2055,(R (R Z4074 u32 32) u96 96),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u79 Z812 79),(R u62 Z2345 62),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R Z1230 u96 96),(R (R Z2748 u119 119) u125 125),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u63 Z1568 63),(R (R (R u62 Z3198 62) u64 64) u190 190),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),(R u98 Z2148 98),Z4127,(R u79 (R u73 Z550 73) 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R u63 Z2399 63),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u82 Z1325 82),(R u63 Z2820 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),Z3866,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R u73 Z650 73),(R (R Z2222 u111 111) u123 123),Z4160,(R u73 Z650 73)⟩,⟨Z1053,Z2499,Z1053,Z1053⟩,⟨Z1424,(R (R Z2934 u59 59) u185 185),Z1424,Z1424⟩,⟨(R u98 Z1932 98),Z3951,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨Z336,Z2019,Z4055,Z336⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z2299 u173 173),(R (R (R u79 Z775 79) u95 95) u111 111),(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1167,Z2680,Z1167,Z1167⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 Z3110 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z2064,Z4103,(R u73 (R u65 Z450 65) 73)⟩,⟨(R u82 Z906 82),Z2362,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1262,Z2753,Z1262,Z1262⟩,⟨(R u98 Z1739 98),(R u63 Z3239 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z565,(R u98 Z2158 98),Z4131,Z565⟩,⟨(R u82 Z997 82),(R (R Z2458 u64 64) u176 176),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),(R u63 Z2826 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1837 98),Z3923,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R u79 (R u73 Z657 73) 79),Z2233,(R u79 (R u73 Z657 73) 79),(R u79 (R u73 Z657 73) 79)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1436,(R (R Z2960 u123 123) u125 125),Z1436,Z1436⟩,⟨(R u98 Z1943 98),(R (R Z4019 u32 32) u96 96),(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨Z399,Z2039,Z4061,Z399⟩,⟨Z790,(R (R Z2323 u111 111) u125 125),Z790,Z790⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2699 u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u62 Z1510 62),(R u63 (R u62 Z3126 62) 63),(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨(R Z511 u66 66),Z2096,Z4109,(R Z511 u66 66)⟩,⟨Z917,(R Z2379 u126 126),Z917,Z917⟩,⟨(R u73 Z1271 73),Z2789,(R u73 Z1271 73),(R u73 Z1271 73)⟩,⟨Z1777,(R u63 Z3246 63),Z1777,Z1777⟩⟩,⟨⟨Z610,(R (R Z2193 u59 59) u171 171),Z4138,Z610⟩,⟨(R u82 Z1007 82),Z2474,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1375,(R u128 Z2896 128),Z1375,Z1375⟩,⟨Z1880,Z3929,Z1880,Z1880⟩⟩,⟨⟨Z713,Z2253,Z713,Z713⟩,⟨(R u82 Z1107 82),(R (R Z2619 u59 59) u179 179),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1445 u96 96),Z2965,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z1958,Z4034,Z1958,Z1958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
