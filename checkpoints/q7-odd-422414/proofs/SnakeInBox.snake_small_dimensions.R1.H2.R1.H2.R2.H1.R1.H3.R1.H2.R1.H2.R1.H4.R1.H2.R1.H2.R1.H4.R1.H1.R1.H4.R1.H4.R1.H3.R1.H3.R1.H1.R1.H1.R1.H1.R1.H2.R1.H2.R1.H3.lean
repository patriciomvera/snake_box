import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 8265082710607389065360) (lf 1138823) (lf 1138823)) (node (lf 8117414155484147122316) (lf 1859683) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96218677297294) (lf 136905641107641) (lf 96218677297294) (lf 96218677297294)) (node (lf 450591) (lf 11677679662) (lf 450591) (lf 450591))) (node (node (lf 11476787339) (lf 48384350666774) (lf 11476787339) (lf 11476787339)) (node (lf 53330676293657) (lf 1908841) (lf 53330676293657) (lf 53330676293657)) (node (lf 133602945163411) (lf 3309923) (lf 133602945163411) (lf 133602945163411)) (node (lf 1646787) (lf 133053121708086) (lf 1646787) (lf 1646787))) (node (node (lf 927837190414786694) (lf 66526426882073) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12282290311) (lf 1941613) (lf 12282290311) (lf 12282290311)) (node (lf 66524816023605) (lf 123155503644696) (lf 66524816023605) (lf 66524816023605)) (node (lf 15638077641) (lf 126456722931776) (lf 15638077641) (lf 15638077641))) (node (node (lf 118209782161559) (lf 15101305037) (lf 118209782161559) (lf 118209782161559)) (node (lf 58827831894059) (lf 134706483585203) (lf 58827831894059) (lf 58827831894059)) (node (lf 103366643761306) (lf 737310) (lf 103366643761306) (lf 103366643761306)) (lf 43985767284750))) (node (node (node (lf 1597579) (lf 133605092909203) (lf 1597579) (lf 1597579)) (node (lf 53328528793629) (lf 128658297348290) (lf 53328528793629) (lf 53328528793629)) (node (lf 11879702673) (lf 136904768684216) (lf 11879702673) (lf 11879702673)) (node (lf 106115557171361) (lf 131953073193006) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 13624500363) (lf 14564384967) (lf 13624500363) (lf 13624500363)) (node (lf 123708011454621) (lf 16712016103) (lf 123708011454621) (lf 123708011454621)) (node (lf 1499191) (lf 95667175669776) (lf 1499191) (lf 1499191)) (node (lf 116561924391106) (lf 113262180548666) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 12013723795) (lf 136903762043081) (lf 12013723795) (lf 12013723795)) (node (lf 127005875364007) (lf 16175177933) (lf 127005875364007) (lf 127005875364007)) (node (lf 136902151184567) (lf 10469228572) (lf 136902151184567) (lf 136902151184567)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 963853893275631750) (lf 1008927826794610844) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 129204361715851) (lf 133605831098546) (lf 129204361715851) (lf 129204361715851)) (node (lf 12953559227) (lf 15704342558) (lf 12953559227) (lf 12953559227)) (lf 936862535504150670))) (node (node (node (lf 11208351879) (lf 16443416787) (lf 11208351879) (lf 11208351879)) (node (lf 53328528793617) (lf 1892455) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953460881) (lf 16376496348) (lf 12953460881) (lf 12953460881)) (node (lf 106115489988768) (lf 105565330604086) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 43433863553039) (lf 14430134423) (lf 43433863553039) (lf 43433863553039)) (node (lf 1008894837687255184) (lf 59380809351242) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 101167352135846) (lf 123154966773776) (lf 101167352135846) (lf 101167352135846)) (node (lf 127007486173319) (lf 128655343566906) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 116558702747794) (lf 136903761928345) (lf 116558702747794) (lf 116558702747794)) (node (lf 1368201) (lf 132506990739664) (lf 1368201) (lf 1368201)) (node (lf 16711688377) (lf 286750) (lf 16711688377) (lf 16711688377)) (node (lf 14027432139) (lf 126458870415456) (lf 14027432139) (lf 14027432139))) (node (node (lf 6789122479188201341064) (lf 15034138830) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 128655344099466) (lf 16443662549) (lf 128655344099466) (lf 128655344099466)) (node (lf 532539) (lf 11677319203) (lf 532539) (lf 532539)) (lf 62127843434513))) (node (node (node (lf 13356032135) (lf 16443416725) (lf 13356032135) (lf 13356032135)) (node (lf 53328528777233) (lf 127558852821158) (lf 53328528777233) (lf 53328528777233)) (node (lf 1466419) (lf 3178789) (lf 1466419) (lf 1466419)) (node (lf 1663171) (lf 12214550582) (lf 1663171) (lf 1663171))) (node (node (lf 113811198697607) (lf 66526426882133) (lf 113811198697607) (lf 113811198697607)) (node (lf 1315106070263595042) (lf 129758144512202) (lf 1315106070263595042) (lf 1315106070263595042)) (node (lf 1515577) (lf 100065759117336) (lf 1515577) (lf 1515577)) (node (lf 8486466154191170060422) (lf 113262583201856) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 47832447000599) (lf 50033282596890) (lf 47832447000599) (lf 47832447000599)) (node (lf 1908913) (lf 1990771) (lf 1908913) (lf 1908913)) (node (lf 103916399648923) (lf 12885426206) (lf 103916399648923) (lf 103916399648923)) (lf 15906513101)) (node (node (lf 102814874558603) (lf 53332220182560) (lf 102814874558603) (lf 102814874558603)) (node (lf 792729753094504590) (lf 66528238960728) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 483383) (lf 11677491246) (lf 483383) (lf 483383)) (lf 132506252353741)))) (node (node (node (node (lf 1204359) (lf 1728595) (lf 1204359) (lf 1204359)) (node (lf 144132232251097102) (lf 63229100089443) (lf 144132232251097102) (lf 144132232251097102)) (node (lf 1450033) (lf 136905574121688) (lf 1450033) (lf 1450033)) (node (lf 385055) (lf 123156980039726) (lf 385055) (lf 385055))) (node (node (lf 13624270987) (lf 47834259308566) (lf 13624270987) (lf 13624270987)) (node (lf 53330676293649) (lf 66528037642343) (lf 53330676293649) (lf 53330676293649)) (node (lf 133603213598867) (lf 3187075) (lf 133603213598867) (lf 133603213598867)) (node (lf 1679561) (lf 136351656640566) (lf 1679561) (lf 1679561))) (node (node (lf 114909770817679) (lf 66526963769369) (lf 114909770817679) (lf 114909770817679)) (node (lf 15503646887) (lf 62129722712109) (lf 15503646887) (lf 15503646887)) (node (lf 66524816023577) (lf 126454038577176) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638143177) (lf 128655746220096) (lf 15638143177) (lf 15638143177))) (node (node (lf 118209782145171) (lf 15101304989) (lf 118209782145171) (lf 118209782145171)) (node (lf 90067113590792198824411146) (lf 134156727894226) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102816283967642) (lf 15033171998) (lf 102816283967642) (lf 102816283967642)) (lf 14027448463))) (node (node (node (lf 1597587) (lf 963886882651390098) (lf 1597587) (lf 1597587)) (node (lf 18144022437905) (lf 133056343859394) (lf 18144022437905) (lf 18144022437905)) (node (lf 16174686383) (lf 16443613405) (lf 16174686383) (lf 16174686383)) (node (lf 106115288670369) (lf 133052584837166) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 112159850864778) (lf 14564384919) (lf 112159850864778) (lf 112159850864778)) (node (lf 106113677861009) (lf 16712081641) (lf 106113677861009) (lf 106113677861009)) (node (lf 101717107957911) (lf 100065222246416) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630279) (lf 117660227125306) (lf 1630279) (lf 1630279))) (node (node (lf 14161207443) (lf 136904298930389) (lf 14161207443) (lf 14161207443)) (node (lf 127005875298439) (lf 131957302051020) (lf 127005875298439) (lf 127005875298439)) (node (lf 12416639129) (lf 95667980976156) (lf 12416639129) (lf 12416639129)) (node (lf 129206509478091) (lf 15436636262) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 963870386017198226) (lf 1843415) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 129205167022219) (lf 2007157) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685107357) (lf 16107044894) (lf 12685107357) (lf 12685107357)) (lf 1712209))) (node (node (node (lf 13355835527) (lf 14832836821) (lf 13355835527) (lf 13355835527)) (node (lf 53330676293663) (lf 57181517660230) (lf 53330676293663) (lf 53330676293663)) (node (lf 16174817457) (lf 16376496316) (lf 16174817457) (lf 16174817457)) (node (lf 106115221553312) (lf 13087719478) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 96216999387275) (lf 14430036119) (lf 96216999387275) (lf 96216999387275)) (node (lf 1008911880453062800) (lf 59380809351210) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 101167352135830) (lf 85772107743256) (lf 101167352135830) (lf 101167352135830)) (node (lf 127008023044231) (lf 131953878499386) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1237015) (lf 9150593986187708924056) (lf 1237015) (lf 1237015)) (node (lf 1908903) (lf 132506990739632) (lf 1908903) (lf 1908903)) (node (lf 1116998273120780440) (lf 11677319198) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832738507) (lf 131956428636256) (lf 14832738507) (lf 14832738507))) (node (node (lf 1269787) (lf 53332488683600) (lf 1269787) (lf 1269787)) (node (lf 1433647) (lf 16712114389) (lf 1433647) (lf 1433647)) (node (lf 532535) (lf 100067235512366) (lf 532535) (lf 532535)) (lf 62128917192721))) (node (node (node (lf 7305658333200028598407) (lf 1761367) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 53330676293661) (lf 1044962122311188646) (lf 53330676293661) (lf 53330676293661)) (node (lf 63225878470707) (lf 3162411) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707))) (node (node (lf 783705509597364358) (lf 66526963769431) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282355879) (lf 129758144512170) (lf 12282355879) (lf 12282355879)) (node (lf 35737953558553) (lf 102264782405656) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027399367) (lf 117660629778496) (lf 14027399367) (lf 14027399367))) (node (node (lf 47832447049751) (lf 1810525) (lf 47832447049751) (lf 47832447049751)) (node (lf 1908921) (lf 63779392733234) (lf 1908921) (lf 1908921)) (node (lf 102816351084699) (lf 1597470) (lf 102816351084699) (lf 102816351084699)) (lf 15906611405)) (node (node (lf 85772310036618) (lf 15101304993) (lf 85772310036618) (lf 85772310036618)) (node (lf 96768768688294) (lf 66528238960696) (lf 96768768688294) (lf 96768768688294)) (node (lf 483375) (lf 13087653934) (lf 483375) (lf 483375)) (lf 132505178579089)))) (node (node (node (node (lf 1597575) (lf 63228026216531) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 106994141370980030466244642) (lf 1318945) (lf 1318945)) (node (lf 62126769446929) (lf 136905574121656) (lf 62126769446929) (lf 62126769446929)) (node (lf 1581121) (lf 11677769774) (lf 1581121) (lf 1581121))) (node (node (lf 11476885643) (lf 14564384979) (lf 11476885643) (lf 11476885643)) (node (lf 106113677893785) (lf 16175145191) (lf 106113677893785) (lf 106113677893785)) (node (lf 133053122240658) (lf 83572547584016) (lf 133053122240658) (lf 133053122240658)) (node (lf 1745097) (lf 105565599039546) (lf 1745097) (lf 1745097))) (node (node (lf 12013707411) (lf 136903762043093) (lf 12013707411) (lf 12013707411)) (node (lf 15503515783) (lf 16175177963) (lf 15503515783) (lf 15503515783)) (node (lf 12953526455) (lf 131951596797976) (lf 12953526455) (lf 12953526455)) (node (lf 14564270217) (lf 131954281152576) (lf 14564270217) (lf 14564270217))) (node (node (lf 118209782145159) (lf 14832803997) (lf 118209782145159) (lf 118209782145159)) (node (lf 102816082649227) (lf 134156727894194) (lf 102816082649227) (lf 102816082649227)) (node (lf 1548349) (lf 827422) (lf 1548349) (lf 1548349)) (lf 13893198023))) (node (node (node (lf 106662426919046) (lf 14564368595) (lf 106662426919046) (lf 106662426919046)) (node (lf 35736342749209) (lf 133056612294850) (lf 35736342749209) (lf 35736342749209)) (node (lf 106114751783057) (lf 16443613373) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115490054320) (lf 136351119769646) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 1171471) (lf 119311441649815) (lf 1171471) (lf 1171471)) (node (lf 123708011454617) (lf 16712016073) (lf 123708011454617) (lf 123708011454617)) (node (lf 100617327796375) (lf 102264245534736) (lf 100617327796375) (lf 100617327796375)) (node (lf 56630687948871) (lf 12482986042) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 12013756563) (lf 136903762026649) (lf 12013756563) (lf 12013756563)) (node (lf 1450151) (lf 1974385) (lf 1450151) (lf 1450151)) (node (lf 16711622839) (lf 100066027552796) (lf 16711622839) (lf 16711622839)) (node (lf 927853687049044106) (lf 15705071722) (lf 927853687049044106) (lf 927853687049044106))) (node (node (lf 963870386017198214) (lf 1843407) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 102266259726474) (lf 16712114419) (lf 102266259726474) (lf 102266259726474)) (node (lf 12953559197) (lf 16241279006) (lf 12953559197) (lf 12953559197)) (lf 62128917192783))) (node (node (node (lf 11208417415) (lf 16443449557) (lf 11208417415) (lf 11208417415)) (node (lf 53328528777241) (lf 127008828350631) (lf 53328528777241) (lf 53328528777241)) (node (lf 16174686353) (lf 16376365244) (lf 16174686353) (lf 16174686353)) (node (lf 811075) (lf 113261912113206) (lf 811075) (lf 811075))) (node (node (lf 96216999387271) (lf 972895731106496662) (lf 96216999387271) (lf 96216999387271)) (node (lf 352291) (lf 59380809154602) (lf 352291) (lf 352291)) (node (lf 101167352037526) (lf 10200793112) (lf 101167352037526) (lf 101167352037526)) (node (lf 7896134315035445444742) (lf 136351925076026) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 30238650343447) (lf 50583642456090) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515697) (lf 132506990543024) (lf 1515697) (lf 1515697)) (node (lf 1531963) (lf 12214255646) (lf 1531963) (lf 1531963)) (node (lf 15906480331) (lf 136354877866086) (lf 15906480331) (lf 15906480331))) (node (node (lf 50029859676187) (lf 53332488683552) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318524510375) (lf 136355885498580) (lf 97318524510375) (lf 97318524510375)) (node (lf 532527) (lf 102266258800686) (lf 532527) (lf 532527)) (lf 132505178595529))) (node (node (node (lf 1138699) (lf 48384350765126) (lf 1138699) (lf 1138699)) (node (lf 35736342700049) (lf 127558852591782) (lf 35736342700049) (lf 35736342700049)) (node (lf 102816619585683) (lf 3293509) (lf 102816619585683) (lf 102816619585683)) (node (lf 1859779) (lf 128655075131446) (lf 1859779) (lf 1859779))) (node (node (lf 927820697673220230) (lf 53332287348761) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11745419399) (lf 129758144315562) (lf 11745419399) (lf 11745419399)) (node (lf 66524816023607) (lf 105563317338136) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270279) (lf 12885639232) (lf 14564270279) (lf 14564270279))) (node (node (lf 100615582834835) (lf 53332555816989) (lf 100615582834835) (lf 100615582834835)) (node (lf 1044936280432230536) (lf 63779392602162) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 103366643826858) (lf 13825064990) (lf 103366643826858) (lf 103366643826858)) (lf 43985767317574)) (node (node (lf 121506840682651) (lf 15101272225) (lf 121506840682651) (lf 121506840682651)) (node (lf 96768768688270) (lf 66528238829624) (lf 96768768688270) (lf 96768768688270)) (node (lf 483359) (lf 113261375242286) (lf 483359) (lf 483359)) (lf 132506252353737)))) (node (node (node (node (lf 1204363) (lf 133605092925651) (lf 1204363) (lf 1204363)) (node (lf 18144022470673) (lf 133606435250403) (lf 18144022470673) (lf 18144022470673)) (node (lf 12953460911) (lf 136905573990584) (lf 12953460911) (lf 12953460911)) (node (lf 292766964886405152) (lf 126455514972206) (lf 292766964886405152) (lf 292766964886405152))) (node (node (lf 13624369291) (lf 119311441748119) (lf 13624369291) (lf 13624369291)) (node (lf 106113677893777) (lf 136904835915977) (lf 106113677893777) (lf 106113677893777)) (node (lf 133053390676114) (lf 9663922192) (lf 133053390676114) (lf 133053390676114)) (node (lf 1745101) (lf 13087752250) (lf 1745101) (lf 1745101))) (node (node (lf 10403111059) (lf 136904298930391) (lf 10403111059) (lf 10403111059)) (node (lf 100617059360903) (lf 15906726093) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115288719513) (lf 136349643374616) (lf 106115288719513) (lf 106115288719513)) (node (lf 1663051) (lf 133053792796736) (lf 1663051) (lf 1663051))) (node (node (lf 819738705199775878) (lf 14832738461) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 129205167055019) (lf 134156727763122) (lf 129205167055019) (lf 129205167055019)) (node (lf 106115557187741) (lf 15435874334) (lf 106115557187741) (lf 106115557187741)) (lf 13893165199))) (node (node (node (lf 10134610055) (lf 14832804051) (lf 10134610055) (lf 10134610055)) (node (lf 53328528793625) (lf 827491) (lf 53328528793625) (lf 53328528793625)) (node (lf 132504104607919) (lf 16443482301) (lf 132504104607919) (lf 132504104607919)) (node (lf 106115490054304) (lf 102266795671606) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 43432789811215) (lf 14430134471) (lf 43432789811215) (lf 43432789811215)) (node (lf 123708011454609) (lf 1925227) (lf 123708011454609) (lf 123708011454609)) (node (lf 828762948696850582) (lf 105562780467216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 113812943986823) (lf 123157785346106) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 14161436819) (lf 136904298930377) (lf 14161436819) (lf 14161436819)) (node (lf 1515687) (lf 132507057660081) (lf 1515687) (lf 1515687)) (node (lf 12953526425) (lf 102265050841116) (lf 12953526425) (lf 12953526425)) (node (lf 1679437) (lf 16241942642) (lf 1679437) (lf 1679437))) (node (node (lf 119307817394327) (lf 1761487) (lf 119307817394327) (lf 119307817394327)) (node (lf 128654538793098) (lf 136905641320661) (lf 128654538793098) (lf 128654538793098)) (node (lf 105565801365660) (lf 16643981342) (lf 105565801365660) (lf 105565801365660)) (lf 53331750412305))) (node (node (node (lf 13355901063) (lf 16443482325) (lf 13355901063) (lf 13355901063)) (node (lf 35736342732817) (lf 127558852821190) (lf 35736342732817) (lf 35736342732817)) (node (lf 132504104607889) (lf 15839494332) (lf 132504104607889) (lf 132504104607889)) (node (lf 1630403) (lf 117659958689846) (lf 1630403) (lf 1630403))) (node (node (lf 113811198697611) (lf 1777753) (lf 113811198697611) (lf 113811198697611)) (node (lf 811043) (lf 58830449360938) (lf 811043) (lf 811043)) (node (lf 100617260679318) (lf 95667712540696) (lf 100617260679318) (lf 100617260679318)) (node (lf 8486430125394151096454) (lf 13087801408) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 47830836387863) (lf 50583642390554) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450121) (lf 132506722107568) (lf 1450121) (lf 1450121)) (node (lf 103916399648939) (lf 12482723870) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832771277) (lf 136355548954736) (lf 14832771277) (lf 14832771277))) (node (node (lf 102814874558611) (lf 53332488618016) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318524510351) (lf 2039929) (lf 97318524510351) (lf 97318524510351)) (node (lf 532511) (lf 105564793733166) (lf 532511) (lf 532511)) (lf 132506252353743))) (node (node (node (lf 10403045515) (lf 48384350765078) (lf 10403045515) (lf 10403045515)) (node (lf 53328528744465) (lf 127008761233574) (lf 53328528744465) (lf 53328528744465)) (node (lf 133603213631667) (lf 3318163) (lf 133603213631667) (lf 133603213631667)) (node (lf 11953940565911115726914) (lf 131953610063926) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 927837190414786698) (lf 66526426882121) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 15503581351) (lf 129207784521898) (lf 15503581351) (lf 15503581351)) (node (lf 66524279136281) (lf 117657945423896) (lf 66524279136281) (lf 66524279136281)) (node (lf 14564335817) (lf 123158187999296) (lf 14564335817) (lf 14564335817))) (node (node (lf 100615582834823) (lf 15101305045) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400875) (lf 134706483716307) (lf 1400875) (lf 1400875)) (node (lf 103366643826842) (lf 14362001438) (lf 103366643826842) (lf 103366643826842)) (lf 43985767317518)) (node (node (lf 121508719763613) (lf 15101206689) (lf 121508719763613) (lf 121508719763613)) (node (lf 96768768655502) (lf 66527433523256) (lf 96768768655502) (lf 96768768655502)) (node (lf 450607) (lf 117659421818926) (lf 450607) (lf 450607)) (lf 132505178546321)))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0a0eec1ed03b9 0x90c1a243438486 0xea1a2c3d707a6 0xd0c1e843d38042) (w 0x6fc129434387aa 0xf56067813287a3 0x67415c43d9826e 0x39c08043db8332)) (q (w 0x17c063813487bb 0x7cc04f827887bf 0xe440c0835887c3 0xf96091800c87c7) (w 0xf9e07e80230579 0xa621f4c2c505a1 0x5e41ab43eb8192 0xfb61db800c82f3))) (q (q (w 0x6a21f7c3a70019 0xd621f8c26104be 0x320b8c17102fa 0xdc08043f38726) (w 0x7c08043f581ca 0x5ce0b9835487ef 0x5721fcc2ed060d 0xaf21fdc15f004a)) (q (w 0x43c0c643fd81ce 0x100614382ba87ff 0x100e1b581fd07e1 0x6e212ac20504a9) (w 0x5f41ba4405832e 0x5ec1ab437586a6 0xd720bdc3750306 0x32414e440783c2)))) (q (q (q (w 0x102e06481008813 0xd6c1ab83f50019 0xd640ba8352881b 0x5dc0c1837682eb) (w 0x67414f417582ea 0xfdc0b0440f832e 0xdec00643f781ca 0xdb414183688823)) (q (w 0xdc07280fc8827 0x105e06982d6882b 0x4ca20cc10701fd 0xb5a02ec05d023a) (w 0xe3220dc1bf0386 0xbf220ec37f0476 0x90c17e441f8482 0x4ec09e83468843))) (q (q (w 0x9401382be8277 0x8401182be827b 0x108e06680fc868f 0xc52212c1450319) (w 0x4fc1e4442782d2 0xbee15182fa827f 0x10a616880d905a9 0x71610a81c50351)) (q (w 0xc1a10ac24f0351 0xbf2215c30301b6 0x3540c7442d85d6 0x7f40d4442f8322) (w 0x10c608f813683fb 0x9e2219c1bd0369 0x47c1ec443583e6 0xab4124830287b3))))) (q (q (q (q (w 0x10e608f82e8886f 0xb4a21dc2eb05f1 0x2940c7443d8226 0x8561258214887f) (w 0x95a0fec1f903f9 0xbfa220c1c900ea 0x40217fc2a30486 0x47c17244238846)) (q (w 0x1116069829e8887 0x9041104447852e 0xd4a224c1ad0443 0x77a225c3730302) (w 0x9d2226c02f03de 0x90c13a444f84ba 0x47c17882e688a3 0x64a229c44b02f6))) (q (q (w 0x7bc13c44558222 0x1166044834a88af 0x4d222dc3e501d9 0x117602f80c10296) (w 0x59e0a78167087d 0x9d222fc0c10861 0x5b421f445988b2 0xe24151829282db)) (q (w 0x1186140843f870e 0xdf2231c14f0325 0x7a2232c43f035a 0xdca0dcc26f0372) (w 0x119e0bd8181023e 0x6a2234c1ed04e5 0x114e1bd8453058e 0x9da235c1ad0439)))) (q (q (q (w 0x5a40bd446d8112 0x83c18a846f82ea 0xdec16381a90422 0x45c231445388a6) (w 0x23c1bb8329066e 0x45e04280930122 0xaa414c80cf0611 0xaa4061829886ef)) (q (w 0xa6400c81b488c7 0x28413c4019852e 0x11ce12d827288e3 0x6e223ac2ed0621) (w 0x3b41be80010042 0xaf41c1815708d2 0x74c0eb8261046e 0xc4c173842b04b6))) (q (q (w 0x6a422982ed08ea 0xca20dcc38906f6 0xc740cf41f383e6 0xa0421d82e284c3) (w 0x10fc1c483870546 0xbe2194c37d035a 0x51c09944698546 0x11cc18b447780c2)) (q (w 0x47c23b833688e7 0x60423983730486 0x7b4237817b02ea 0x9bc1c1835306fa) (w 0x11ce1c4838d04d6 0x10ec17381570625 0xa8c0e582bd02f6 0xe241c3841d0652)))))) (q (q (q (q (q (w 0x72e239837f071a 0xc7c19082850525 0x8fc11c819f063a 0xfc418882eb08d2) (w 0xe0c136837d035a 0xe141b883790396 0xa8c0e782af05b2 0xdfc1c38389071a)) (q (w 0xdec0d481b908e6 0x23c13a419f88a6 0x72e0fc84288373 0xc5a0fcc27d031d) (w 0x114c21481d708de 0x67e0cf837b0352 0x114c23a82130855 0xbe20ebc19f05de))) (q (q (w 0x2b40ba42758482 0xbbe23383528547 0xb8a12fc25f0621 0xbe61c381ad08c2) (w 0x7ac139825b0621 0xe0c20e82f90852 0xdfc1c6837d04be 0x96c132845884bf)) (q (w 0xd4c1c1841d0622 0x67c0eb825f04da 0x75e0cf82f108a6 0x99412d846d0695) (w 0x97e1c481ed0622 0x45c188825b04ed 0xd4c12f842903d6 0x9bc1c1837d05e2)))) (q (q (q (w 0x114c0cf81d704d6 0x67e1f88310822f 0x3b20d8c1b108b5 0xdec0e640ed82ae) (w 0x69c13681d78052 0x6a40e9831684bf 0xa4076837b04be 0x100414382e90572)) (q (w 0xdf212fc453022e 0x6ac1c481c703ba 0xdec22381b1088e 0x69c0eb41b18052) (w 0x794152829683af 0xba420081b103ae 0x45c22982870572 0xc5a0d8c25f0706))) (q (q (w 0x1004174802901da 0xdec0d881a903a6 0x45c22982870572 0x4cc00a813081db) (w 0x6c60a48306822f 0x1420ebc19d0515 0x66c10541dd808a 0x6d60cb81b483cb)) (q (w 0x6da0e6c1990399 0x65c21941b7832e 0x2d605a80e28417 0x100a05bc0b70509) (w 0xc6405c40e386b6 0x97e191831a8173 0x2da130c31f04c1 0xa2205bc28f032a))))) (q (q (q (q (w 0x6740064195833a 0xa161ad800c84e7 0x32144c3cb0019 0xf34006428b879e) (w 0x6a4108819e851f 0x67e1bd845301da 0xc0c1c681cb087d 0x87414982370542)) (q (w 0x80c22982e50502 0x72e1c380ed033e 0x80e11f823904c1 0x9ac1bf826d08c9) (w 0xc8405b421d870e 0xe242348203043a 0x9ac1bf8379070a 0xbb4214838d070e))) (q (q (w 0xbac16f82b903a2 0x114c15782d90396 0x69c0f2804f039e 0xdf40d680ed033e) (w 0xe1c135837f04da 0xc0da8444809f 0x640e681a703ca 0xae4014826b04da)) (q (w 0x3b402782870802 0x3ba00cc37b08a6 0x9403d4029804a 0x58a05bc15f009f) (w 0x84417440ed81de 0x12c0f2419f85ca 0x57c014815c8397 0x73e06184308053)))) (q (q (q (w 0x5ec177846f0051 0x7460f881de8053 0xc5a00cc0190051 0x194208402982d2) (w 0x9ac1bf420380c6 0x90402b821e8423 0x5d4237842e843b 0xa8c10e83368473)) (q (w 0x8141c683530472 0x6610880190716 0x11aa108c0110019 0x641c0421d840a) (w 0x8e603a80828033 0xbcc215423f805e 0x6a200cc0190496 0xb6a125c26504ce))) (q (q (w 0x81c17142618502 0x5a40b0420785e2 0x99e1ea843084cb 0xa1e075807902c1) (w 0x77a149c11f0261 0x7b413b42a58392 0xabe0a4818c84ef 0x91612482450351)) (q (w 0x936128824d0351 0x94616980d50611 0x5740b0804d0249 0x2e412f80b4824b) (w 0x2e608e8136816b 0xaa412fc14d0611 0xb14155825085bf 0x660d2801884a3))))))) (q (q (q (q (q (q (w 0x57a114c229052d 0xbac1824297823e 0x6960d28268858b 0x87a172c1a70595) (w 0xc340c642f1840a 0xbe60898151060a 0x10f212bc25d04ad 0xe2a17cc2ab05f2)) (q (w 0x12c006430385de 0x50c1d14311802a 0xc6612182788287 0x3fa18dc23d04f1) (w 0x75c15f431d806a 0x1c60598070863f 0x72a059c0bf0531 0x7540e641cb841a))) (q (q (w 0x3ea0e6c2bf0576 0x1340ae420d817e 0x384159404d82c2 0xace024800c81c3) (w 0xa7a190c0c90269 0x76c13441b38366 0xa7a191c3150626 0xd52194c0110026)) (q (w 0xc0a0bfc18302fe 0x5e41aa43038306 0x7c026828482f3 0x58407e80fb0022) (w 0x3ec00f821086e3 0x5f41c7421181fa 0x5e60bc83798302 0x8420bfc17f0895)))) (q (q (q (w 0x5ca1c2c161009a 0xe1e1f1817382ee 0xb761b0820505b9 0xc5c189821705e9) (w 0x53c0a58386871b 0x7be0f782a48797 0xa961e081ad0775 0xf3606a80cf01f5)) (q (w 0xf3e06a80cf01f1 0xf121eac25d04a9 0x7f416b43e385fe 0x100e0f881e08803) (w 0x4da1f0c24307c1 0xc40f04137818e 0xb2a018c1ad03e2 0x60414241ad83b6))) (q (q (w 0x39c0e6442987e6 0x10ee07382be8867 0xe6a15ac1c90569 0xdaa21ec3630302) (w 0xc521cfc39f0302 0x6420d6c313035a 0x41c1c3843f82d2 0xd8a222c38702fe)) (q (w 0x114e1af844b84d6 0x39400680bd0639 0xcc006431d86b6 0xd6c18e80fd006a) (w 0x3c00a80fe863b 0x3740ec81c488b3 0x2ec18482d3060a 0xd6c167814d0556))))) (q (q (q (q (w 0x71622c82b281bb 0xc12167c1350262 0x5341c3445b81a6 0xcd2232c18508c3) (w 0xd8c17e82430796 0x11941b7446785d6 0x5a40c6446588ce 0x11ae06682d688cf)) (q (w 0x119a236c1ef06c1 0x544230447382a2 0xb6a230c2ab060a 0xd9c08c84758826) (w 0x37416b44778262 0x5cc0ba810b05a6 0x119a06ec1850556 0xc0406e83590226))) (q (q (w 0x100423240dd88c2 0x4e40a880d506b2 0x374215830905e6 0x11d206ec35b0556) (w 0xa641aa83670236 0xc2414680cf029a 0xbac155835b04a2 0x3741ab82ed06da)) (q (w 0x5440b8411b8856 0x3820b9c357060a 0x42c1b383530826 0xb5c23582990582) (w 0x5cc176828d05a2 0xd5c1ad83e906d2 0xd8c051827881c3 0xd6418282f303fa)))) (q (q (q (w 0x45408980d5064e 0x3840f5823706b6 0x54423883588147 0xcd41b182f3060a) (w 0xb2412682150352 0x8dc1ad80a305a6 0x37407081bf03d6 0xd82051c2ab0236)) (q (w 0x7fc0d440dd8392 0x46e20e838281c3 0x5ce1d182410671 0xc220fec15502f1) (w 0x5140c9424d8292 0xba213cc10704a3 0x8407d42ab832a 0xc06083818c8043))) (q (q (w 0x4d40988049024d 0x2ec09a41278176 0x3a607483e687d3 0x3fa010c02101fd) (w 0xda2069c0d901a6 0x67414643e78302 0xc460cd8310851b 0xde20e5c2270395)) (q (w 0x19409b4227888a 0xfc0008040826f 0x1ac001806c807f 0x10a405e84188083) (w 0xe1c0bf816101ca 0xa1400582ce80d7 0x5c40a281fc80db 0x1006007813486f3)))))) (q (q (q (q (q (w 0xde407f802100da 0x5540be81fd02f6 0x5540bd81fd0176 0x1004024828480db) (w 0x5ea0bec1350262 0x116c09a415582aa 0x5f60be80fe83fb 0x7c41b180af064d)) (q (w 0x81412c437983da 0xe401b828484b3 0x116e1788360883b 0x5c4036810702a9) (w 0x55622d835e80db 0x2ec07d8157025d 0xd5c087814507fe 0x43c233412f80da))) (q (q (w 0x1186036835702e3 0xe121b8c0e706e1 0x10b418a446581ca 0x4e418e80b100fa) (w 0xdbc121806d06ae 0x11ae1e58335087a 0xb401c846d06b9 0x11ac18e806b064e)) (q (w 0xdc41b4800302a2 0xd5c21e810f0312 0x92c040400380da 0xf401580b103ea) (w 0xb5c07f82c90086 0x33c005804505a6 0x57c072842901b6 0x2c2015c3cb02c2)))) (q (q (q (w 0x3fc235804300ee 0xd5c06d80cf05ae 0x54401583cb00da 0x1b41ab8189021e) (w 0x37c15a40038006 0x7dc1ae83cd06c2 0xda416080db05ae 0x4bc0c4800306e2)) (q (w 0x1b41ab8461021e 0xa407182d48057 0x4bc23080030056 0x1b41ab810f059a) (w 0xf6087843e8057 0xf2c015826b0081 0xd5c01e81450006 0x1b41ab817100da))) (q (q (w 0x3ec0ab81308007 0x2ec098402b8176 0x43c2128189007b 0x6240af40418092) (w 0x124023817902e2 0xf2c23340418082 0x5141134043821e 0x82022c10f0326)) (q (w 0x1b41f7806b8176 0x114020810f08b2 0x5141ff802b0006 0x1d41cc402b821e) (w 0xcac1a6802f0106 0x105405580a5072a 0xac0bc83f300ce 0x43c02984590082))))) (q (q (q (q (w 0xc02280850302 0x10602181788057 0xb5a021c16902f1 0xc641cd408184fe) (w 0xe8c16b81eb0102 0x10c1ff815101b6 0xce40228085021e 0xe00181810082)) (q (w 0xa020c01f04c9 0xac00181350176 0x57a015c003028a 0x8ac0344043808e) (w 0x1a60898424808b 0x5fc0bd814508cd 0xd8a015c1130056 0x90411d83350546))) (q (q (w 0x20e1f3839c8103 0x2961a481810699 0x2ae1b081810731 0x1ea06fc1510601) (w 0x38e0268161004e 0x43e1ca818106b9 0xde40f881810655 0xac1cf8179088a)) (q (w 0x1642244113870e 0xcd41aa836f06be 0x5c60738384825f 0x7b408980af0879) (w 0xac1cf8179088a 0x11541934113870e 0x26c1ac80850132 0x26e08f815c8133)))) (q (q (q (w 0x47c14980150265 0x9f421a83628327 0xac085817483d7 0x7d600f828483db) (w 0xbac17a846308ed 0xb2c0d381db062a 0xd5c149836d051a 0x102418f41a780da)) (q (w 0x7840ef81ab038e 0x69c07383dd005a 0x2ec14980d903e2 0x1b41ab838701aa) (w 0x77e0ba810b06d6 0x39c1ee804d0839 0xd740d3806d06ae 0xe1c06a80bb03be))) (q (q (w 0x4c20d3c1750216 0xca406d800d023a 0xdba0efc299081e 0xb9c175814d083e) (w 0xa14031804b06be 0xe1c08f843108b2 0x1b41ab817501ca 0x12e1e583350272)) (q (w 0x77e03681df06ad 0x14c1af824108b5 0xf2c19a80b900c6 0x1b41ab838706da) (w 0xd820f0c36f0096 0xd8a0f8c35d043a 0xc9c04e826b08ae 0x3fc20e803506ba)))))))) (q (q (q (q (q (q (q (w 0x3941ac8285018e 0xcd40ba806d06ae 0x12a04ec3870796 0x12e0ba83870176) (w 0x5d20fbc2430895 0x272113c3870176 0xcd41b781e103ee 0xe1c0a682270796)) (q (w 0x90420e81f0813b 0xd9c0a6836f03c2 0x3941c380ff03be 0xb6414683cb066a) (w 0x5d4036835701ce 0xe1c05d809d06be 0x90c229409d82ea 0xdb20efc3350482))) (q (q (w 0x33c07d804b013a 0x12e0a2817501aa 0x43c13682ff0879 0xf2c19a8139025e) (w 0xe1c0bf8003073e 0x43a04ec36f0096 0x79c01684070226 0xd9c14e80ff0356)) (q (w 0x54406d818b013a 0x12c1c3817f088a 0x276067806d06ae 0x11140c580fb02fd) (w 0xb9417a4113870e 0x10f2097c1ad071a 0xcd409c80a90842 0x12c22283870796)))) (q (q (q (w 0x10f20c5c06d06ae 0x2ac0ef826b089e 0xbac0c580a5010a 0x27408980e7035a) (w 0xc22281890796 0x1b41ab838702fe 0xe1c0a8804b06de 0x119a001c0cf0096)) (q (w 0xd5c1c3817f020e 0xa12025c00300da 0xc1a04ec0050012 0x12a089c2f30426) (w 0x11d41b3418985be 0x12c04d836d0312 0x62603683570232 0xaf40c48237089d))) (q (q (w 0x76c04c831305d6 0x6a41a480e306c2 0x13404e815d0496 0xc089806d06ae) (w 0xd7c12a83608133 0x26c1b682490227 0xd5c0b080730096 0x62604c825b00da)) (q (w 0xc0c482ad0611 0xaf423a40998132 0xa9c175830b06ce 0x38c1278309060e) (w 0x2641b183f104c6 0x12c04d836d0006 0x13404e815d0232 0x11d204cc06d06ae))))) (q (q (q (q (w 0x62e1b68189858e 0xab40d441e18232 0x26c001830903c2 0x13404e815d0096) (w 0xc5c18a82f305d6 0xd9c03683570132 0xd7c1ea836083c3 0x12c04d836d0492)) (q (w 0xd5c1a4816100e6 0x6240d441f180da 0x57408c836d03e2 0xbcc175804d013a) (w 0xd9c04c8317062a 0x1b41ab804b0136 0x10140f4418983c2 0x874000801f06ba))) (q (q (w 0x7641af836100f6 0x854123824f03aa 0x78411b818906c6 0x12c04d836d02c2) (w 0x26418b804d013a 0x6261b3806d06ae 0xc22008c0110801 0x7a20dfc1c1037e)) (q (w 0x8741af41af835e 0xdb40f08237048a 0xd84026818b013a 0xc5c18a82eb06ce) (w 0x26c0ae81190132 0x706025806d06ae 0x6bc1af81c704b1 0x6fc0e0835d04de)))) (q (q (q (w 0xa140c581a90022 0xd9c0c4807906c2 0x12c04d836d0006 0x584039815d0232) (w 0xbac18b804d013a 0xd5c04c831505e6 0xb741af407980da 0x10d4193418984de)) (q (w 0xabc1b580850222 0x10240ba802b031e 0x8dc10a81bd06c6 0xc0d482a70612) (w 0x8b40da418b8096 0x30c09a829b002e 0xb1c14682a905be 0x1e40c4818b0346))) (q (q (w 0xc5418b82eb05e6 0xdb408c809d0132 0xc04d815d009a 0x13603683570096) (w 0x3c14e822b0415 0x102c15482df083a 0x2ec09881350092 0xc025804d08de)) (q (w 0x26606c80fa80f3 0x13423780bb0612 0x2620c4c0030096 0x12c026846f0176) (w 0x8c1fe84748133 0x8e1b6806d06ae 0xa1401183dd08e9 0x4d4024829306da)))))) (q (q (q (q (q (w 0x11bc05d81310232 0x1e41b3806d06ae 0x264182830d05d6 0x8e026804b0006) (w 0xa4c1b6806502a9 0x4d4029806d06ae 0x8dc01180030096 0x13423780bb0312)) (q (w 0x42c07d40238096 0x58c0238132809b 0xd5c025811d0006 0x3c0fa407980da) (w 0x4c405d846e8133 0xc9a0aac04b0006 0x40c08280f90066 0x4161a383dc8207))) (q (q (w 0xb401981d1064d 0x50416180b48313 0x25c0c382b70562 0x62407c8109064e) (w 0x8c1b7836506a2 0x10341ae801d01e6 0x40c03c806d0002 0x104c06e804b0176)) (q (w 0x10341ae810506d2 0xd641a480790002 0x2ec036835704ca 0x761b381d70096) (w 0x7414280110845 0x76025800300f2 0x102419381ab0805 0x107406c810906ba)))) (q (q (q (w 0x74205820d005a 0x1341b5804b00f2 0x47c0b2816b0176 0xd5c0aa81590096) (w 0xe1200ec46f00da 0x27403683570216 0x1e40158175003a 0xd5c00e815c812f)) (q (w 0x1840ef40b580da 0x11a4040835f026a 0x119c083818f019a 0x74011836f0006) (w 0xdac03683570096 0xc9a040c359012e 0xaec1088109034e 0xd5c0b08079013a))) (q (q (w 0x25e0ba801d00da 0x464040818508ea 0xdb414881d7016a 0xd5c025801d0136) (w 0x264190408180da 0x1e402580030816 0xcd415082748133 0x5c02f835f0536)) (q (w 0xc065813500ca 0x2041b3802306de 0xc0c640b58096 0x26c011812e81bb) (w 0x1b41ab804b003a 0x32402640f3859a 0x136025802b02ea 0xafc05a80270509))))) (q (q (q (q (w 0xdac079816100f2 0x740368357009a 0x464130808106ce 0x7404d836d02ba) (w 0x9e03683570096 0x4d414e82330225 0x1cc00182bf03ae 0xc5403e80e304b6)) (q (w 0xdb4013816105d6 0xd5c025801d0136 0x63c06680d900da 0x26c0018467025e) (w 0xd5c025801d0046 0x4ba013c2cd00da 0x5d404c81d7012e 0x26c0b082cd004e))) (q (q (w 0xd5c025801d0046 0x8440ba402380da 0x8c1b5802b03da 0x1e404e801d02c2) (w 0xa1200ec06d06ae 0x4c40998015008e 0x1b41ab802502b6 0x5600e804b0006)) (q (w 0x57a011c01101a5 0x8c1428027823a 0x5d4072804b0006 0x5400e806d06ae) (w 0xd5c013804a8047 0xb6a013c01500da 0x4bc0018047858a 0x4c407f811903da)))) (q (q (q (w 0x9c14280c70022 0x8c1f583670826 0xdb4072804b0006 0xd5c0ba80e7051a) (w 0xf2011c01d00da 0x8c0ab804b0006 0x74036835702ea 0x9e03181328047)) (q (w 0x4cc06483110555 0x39c011811f0526 0x1b41ab817501ca 0x8e00e804b0006) (w 0x8c036816906ad 0x1b41ab801502be 0xc083817c802b 0x47414280c10046))) (q (q (w 0x1b41ab804b002a 0x55c06e8022807b 0x740368357002a 0x9b41f08362809b) (w 0xac1b5803106ba 0x444193803d06a6 0xd7c22e83350046 0x5c14e836700ca)) (q (w 0xa140608003026a 0xd5c0258015023a 0x5e02680d900da 0x63c11b808503d5) (w 0xc00b836f049a 0x740ab802b06d6 0x134088832701b2 0x1b41ab80150046))))))) (q (q (q (q (q (q (w 0x47c09740158096 0x3ac025846f02be 0x5407282f7004a 0xac0368357003a) (w 0x33423340178046 0x4d40378044803b 0x63c06c80cd049a 0xdbc018c169055e)) (q (w 0x540008007002e 0xd5c001804b0046 0x52c1f4400380da 0x560b4815c800f) (w 0x5e02d8055067d 0x8e1d784510675 0xcec1ab80570755 0xce402b8396807b))) (q (q (w 0x23c1984017802e 0x5dc00140458116 0x1360c180028097 0xee403681690751) (w 0x4340c840558096 0x514180405b815e 0xee41be805500df 0x156025804d021e)) (q (w 0xac2039c11f05cd 0x67c0f240798392 0x5c1af408185d2 0x25e0fd80e08117) (w 0xc8409880210389 0x78c07f40998192 0x2d601082ce813b 0x57a060c0390201)))) (q (q (q (w 0xce203fc07f00fa 0xcf2063c13b0286 0xcd2069c13b027e 0x16610d801700b2) (w 0x4d206ec21903b9 0x3860a58115082e 0x9ca051c0a306d5 0x47c0c9808107f6)) (q (w 0xfec08b800c8103 0x36c067829881c7 0x31606281b281e7 0x18400ec01d0269) (w 0x5fc0bd8271028e 0x1341bf40f982ea 0x1d41ea83028207 0xe04237805d01c6))) (q (q (w 0xdd41bd83530696 0x5fc0a3816d009a 0x3e4137810302ea 0x174026838280bb) (w 0x24c047833c80bb 0x24c050833481c7 0x40e114837681f3 0x22604780890665)) (q (w 0x22419a80950691 0x2560a2818e8113 0x41619d82430769 0x246048809f0669) (w 0x244193808f0649 0x18c0328272811f 0xfe40e582e28123 0x9b402a409f85da))))) (q (q (q (q (w 0x43602682ee80ab 0x40a02cc12900b1 0x12402141038552 0x12608882508087) (w 0xb8a089c1450039 0x41c04c41158336 0x5a404a4099828a 0x9e08e8026812b)) (q (w 0x38e07180f906b1 0x2861d280a10675 0x3e6036804b0749 0x7c05d83cf0525) (w 0x7e08f80e502c6 0x1aa094c0630171 0x35407f406b8216 0x4fe10482e88277))) (q (q (w 0x16404541218242 0x22e069839080b3 0x23c1a0804506c5 0x23e0308006808b) (w 0xd5a069c1a30349 0xea41d6825b0882 0x506036834f0762 0x3b203bc0770019)) (q (w 0x19421840ed87ca 0x9403b40cb8196 0x10c203bc09b052e 0x50e03980c30462) (w 0x8e1d780a10045 0x286107821700e5 0x92a0a5c2770765 0x841f24155886e)))) (q (q (q (w 0x5a405b801482b3 0x2de10482e1002b 0x39c0adc1070709 0x76c15c415d82d2) (w 0x57e103826903a6 0x57412b81c90105 0x43c001843d00ea 0x9ac05280ab02fe)) (q (w 0x113203ac179070e 0x39c1ce832b0392 0xc21e82650302 0x29c055817f021e) (w 0x111403a826300fa 0x38203ac179070e 0xcb40ff802300c2 0xebc1da8357089a))) (q (q (w 0xe941ab80930296 0x92c1d783b10392 0xeb41d4814104c6 0x8e03a806d04b6) (w 0xc3c14b804f0135 0x26a027c1210886 0x111a012c297004a 0x7c21882330122)) (q (w 0xc3c0a1401f8192 0x1ea03ec11f07f6 0x1f407681cf00c6 0x13a00fc0cb003e) (w 0x1d4011801f032a 0x9409b80ee803f 0x7c0b580770136 0x7e03a8023023e)))))) (q (q (q (q (q (w 0xaf4075809107b1 0x57c13481db03a6 0x8e13580750142 0x5ac03b806508bd) (w 0x1d400f80f90046 0xcec08281b8803f 0xd5c0268375011e 0x1d412d826b075e)) (q (w 0x94c11a402580da 0x51c0ca8295009f 0x9c03181210172 0xc8c0698015016e) (w 0x9e0b480a1023e 0x9ac013807f0129 0x1d4012811f003e 0x1dc0328112804f))) (q (q (w 0x940b480270046 0x55200fc075003e 0x5bc191402385da 0x8c135842b0426) (w 0x4ca011c01f05da 0x1cc0a683f90396 0x652012c2ed023e 0x41c04f809101d2)) (q (w 0x1341ba81fd0132 0x5240d8824503b6 0x7c17680250046 0x10e4214401f80ea) (w 0x66c004800b074e 0x1b400f819d000a 0x2ec1e68134800b 0x97c06c80208013)))) (q (q (q (w 0x67408a400b8176 0x5c02c8354803f 0x8e0838472802f 0x4ea012c0af0091) (w 0x2e409a800d0072 0x10d41e2402781ca 0xf24197824300d6 0xcf4071800b0066)) (q (w 0x3c115806107da 0x4a40ba80090202 0x1b41d28387044e 0xd40f7832e8013) (w 0x19409a813b005a 0x39c072800d0786 0xedc11381290012 0xe1c0ba806d074a))) (q (q (w 0x32004c26f0772 0x9c09d80c1006e 0x87a005c1350172 0xf1c19e8205047a) (w 0x4ac159811f07be 0x5d403683a5076e 0x14c00483bb070e 0xb5c1f183c0804f)) (q (w 0x79c0f184090792 0x4ec06d814d01aa 0x4c409c83cb067a 0xe1c00583bd004e) (w 0xedc03683a502ea 0x24138822707ea 0x5d403683a5077a 0x10241524009877e))))) (q (q (q (q (w 0x814111400b8356 0x882013c3c70016 0xcf400583c900ae 0xd641e580db029a) (w 0x2413583bb00aa 0x9a005c38702ea 0x4d414980d900a6 0xef405d800b016a)) (q (w 0x2413580550776 0x5d403683a5076e 0x31c0454009870e 0x38c04683be8017) (w 0x260258008804f 0x9e2016c1f90611 0x21c11f40358152 0x14c003803c806f))) (q (q (w 0x94196400784d6 0xd41a78007006e 0x1b40bd8179075a 0x1ba003c0550006) (w 0x8e2012c00702d2 0x2b4017834d002e 0xcac05580850152 0x5a402d8025088a)) (q (w 0x154001818104d6 0x36412f4017800e 0x10c213808105ea 0x63c00e827b04fa) (w 0x5fc135814508ce 0x13400b81690032 0x6041af4007800e 0x41c0044017872e)))) (q (q (q (w 0x604001401981fe 0x3f406683dc804b 0x10401d402f81ce 0x3c239811107a6) (w 0x37c0ab80fa801f 0x24096800f020e 0xa140c18410801f 0x11a01bc11d006b)) (q (w 0x3fc147828301b2 0x103c14480370876 0x9cc096812b0232 0x340cc811f0516) (w 0x6201bc00f023a 0x4ac01b8011025a 0x119c06c802c8023 0x66095800902d2))) (q (q (w 0x38c1a0802706c5 0x9e042804508aa 0xe2408881f30635 0xdfc0ba82f908ce) (w 0x1940268383066e 0x17c00c80270022 0x402008c12b006e 0x3c00880e5025a)) (q (w 0x3c0188174801f 0x4ac0088001023a 0x46119829e801f 0xe041bf811b05e1) (w 0xa1c026838b0406 0x14c00780b1025e 0x63c0c6801d0222 0x1bc0a2806900ba))))))))) (q (q (q (q (q (q (w 0xd2007c11f02d2 0x45c09983fb0086 0x4c405d8169001e 0x12007c145001e) (w 0xf6c078400584de 0x51401080fb016a 0x6600781070176 0x514093801f0169)) (q (w 0x1bc18681070176 0x5ec00cc00f0032 0x9b400c401d801e 0xce421083a28033) (w 0x63409c83cb02a2 0x33c0c6401f81ee 0xbac00f841901ea 0x5a401580e7035a))) (q (q (w 0xe6c036838f0012 0xe4c0b4805502b6 0x6040368373071e 0x7e00180090306) (w 0x7c0048055001d 0x5ec00c83a8801f 0x1b4004801f001e 0x660158008801f)) (q (w 0x6a00fc2ed05c5 0x1c00e401b807e 0xd8c228836e803b 0xd741b182770146) (w 0xd841b1834904ba 0x9bc19a83630112 0x109c0bc402184d6 0xba013c009003a)))) (q (q (q (w 0x582015c433068e 0x562016c1cd027a 0x2fc05980d9081e 0x5a40838464805f) (w 0xf9400180090606 0x65c027403185b2 0x9ac01881a10336 0x48c08f8067040e)) (q (w 0xbc02e40318206 0xbe062826b0062 0xbc174822f088d 0x30c0088134805f) (w 0x46017817901e6 0xbe06e813f00a1 0xc6104812305d1 0xd60bc801d0011))) (q (q (w 0xbb400f82250855 0x9e0028026803f 0xc400481670029 0xde01382e1006a) (w 0xd401880150011 0xf241f1833c802b 0xd0a01cc3bf0782 0xe8a01dc2fd05f6)) (q (w 0xbf201dc03b004a 0xee01d83d7068a 0x41c06680d70035 0x4e400c803a8037) (w 0x10bc053801b031a 0x5ac1fd800d0012 0x441358037002a 0x7c01a803104de))))) (q (q (q (q (w 0xbac11782310336 0xb84133802705c2 0x3601a8231004e 0xb2404b81bb0401) (w 0x560cb82d305ae 0x55c0a983cd00b9 0xb200dc3170052 0x6dc0d182cb01d6)) (q (w 0x4ec08640278002 0x9c1f2801305d2 0x81c1358197002a 0xd4174826f0022) (w 0x432009c2e3061a 0x4c11a82e908b2 0xd421c80310852 0xfdc02e8066802b))) (q (q (w 0x4c11a80150002 0x33c06d801b061a 0xc4002826b01aa 0x10e417182e9003e) (w 0x10a2000c035001a 0x4e01a84390062 0x2200ac3010011 0x401a801502d2)) (q (w 0x600682e9021a 0x3f4068803300e1 0x424038400d81f6 0x2f4009401581ae) (w 0x8ac00a80fb001a 0x81c0b5802f02d2 0xb8c186801b02ae 0x411282e90872)))) (q (q (q (w 0x9ac0028035003e 0xb440bb8038801b 0xf44010800b0386 0x172005c26b04a6) (w 0x5a4186800b001a 0x44103826b02d6 0xd421c82e3003e 0xc02005c001044a)) (q (w 0x360058009029e 0x68c165810b0835 0x9bc015800d04a6 0x7c01a820704d6) (w 0x1400583170002 0x411282e9021a 0x2e00e81788003 0x40ce815d0069))) (q (q (w 0x740bf400d8012 0x3600680090023 0x3c05580790105 0xa0400280290582) (w 0x40068009003a 0x1c0044001806a 0x7401283a0800b 0x39c09240078012)) (q (w 0x4003400d803a 0x4e421681ac800f 0xe8c00c8169031a 0x5c0a8818102e6) (w 0x740b4818d0002 0x53c0b481710006 0xd6a000c169031a 0x400e83930302)))))) (q (q (w 0x141384001820e 0x33c04e82d68007 0x4bc0b4818d01b6 0x74239812501ce) (w 0xc0b48001020e 0xb6409740018022 0x1616c800c8007 0x360bf80230011)) (q (w 0x1c01a80010011 0x2c00e800c8003 0x640028002800f 0x1c005801102d2) (w 0x90002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h79 h84 h95 h109 h119 h123 h125 h126 h128 h184
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2059,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z722,Z2488,Z722,Z722⟩,⟨(R (R Z1181 u95 95) u119 119),Z3113,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1572 31) 63),(R Z4024 u109 109),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z796,Z2647,Z796,Z796⟩,⟨Z1277,Z3773,Z1277,Z1277⟩,⟨(R u98 Z1730 98),Z4047,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨(R Z351 u79 79),Z2233,(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R u84 Z951 84),Z2753,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1407,Z3931,Z1407,Z1407⟩,⟨(R u98 Z1837 98),Z4073,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z548,(R u126 Z2369 126),Z548,Z548⟩,⟨Z1038,Z2948,Z1038,Z1038⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3971 u79 79) u109 109),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R (R (R Z1983 u47 47) u55 55) u167 167)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2106,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z781,(R (R Z2537 u81 81) u114 114),Z781,Z781⟩,⟨(R u84 Z1214 84),(R (R Z3122 u123 123) u128 128),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1644,Z4030,Z1644,Z1644⟩⟩,⟨⟨(R u65 Z239 65),(R u111 Z2201 111),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z819,(R u84 Z2682 84),Z819,Z819⟩,⟨Z1341,Z3900,Z1341,Z1341⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z4053,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨(R u65 Z446 65),Z2257,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z961,(R u126 Z2793 126),Z961,Z961⟩,⟨Z1427,(R Z3940 u79 79),Z1427,Z1427⟩,⟨Z1866,Z4077,Z1866,Z1866⟩⟩,⟨⟨(R Z560 u79 79),(R Z2377 u109 109),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1065,(R (R Z2964 u123 123) u125 125),Z1065,Z1065⟩,⟨(R u126 Z1530 126),(R Z3976 u79 79),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2007 u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2151 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z786,Z2594,Z786,Z786⟩,⟨(R u84 Z1225 84),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1656 u95 95) u128 128),Z4035,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z310,(R u111 Z2209 111),Z310,Z310⟩,⟨(R Z825 u79 79),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z825 u79 79),(R Z825 u79 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3909,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1791,Z4060,Z1791,Z1791⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z2269,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2906 u119 119) u128 128),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u84 Z1438 84),(R Z3961 u79 79),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u98 Z1932 98),Z4135,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨Z612,(R u111 (R (R Z2430 u79 79) u109 109) 111),Z612,Z612⟩,⟨(R (R Z1074 u81 81) u86 86),(R u126 Z2997 126),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3981,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2021⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2163 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z792,(R (R Z2642 u119 119) u123 123),Z792,Z792⟩,⟨Z1235,Z3488,Z1235,Z1235⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z4040 u109 109),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z345,Z2226,Z345,Z345⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R Z2747 u119 119) u125 125),(R (R u18 (R Z900 u2 2) 18) u20 20),(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1394,Z3923,Z1394,Z1394⟩,⟨Z1796,Z4067,Z1796,Z1796⟩⟩,⟨⟨Z522,(R (R (R Z2302 u47 47) u61 61) u173 173),Z522,Z522⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2912,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1479,(R Z3966 u79 79),Z1479,Z1479⟩,(R u98 Z1943 98)⟩,⟨⟨Z652,(R (R (R Z2460 u47 47) u64 64) u176 176),Z652,Z652⟩,⟨(R Z1176 u95 95),(R (R (R Z3092 u59 59) u64 64) u188 188),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z4020,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z746 u47 47) u143 143),Z2499,(R (R Z746 u47 47) u143 143),(R (R Z746 u47 47) u143 143)⟩,⟨Z1182,(R (R Z3118 u123 123) u128 128),Z1182,Z1182⟩,⟨(R u63 (R u31 Z1573 31) 63),Z4025,(R u63 (R u31 Z1573 31) 63),(R u63 (R u31 Z1573 31) 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z797,Z2652,Z797,Z797⟩,⟨Z1280,Z3866,Z1280,Z1280⟩,⟨(R u98 Z1735 98),Z4048,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z388,Z2242,Z388,Z388⟩,⟨(R u84 Z952 84),Z2757,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1413,Z3934,Z1413,Z1413⟩,⟨(R u98 Z1839 98),Z4074,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z554,(R u126 Z2371 126),Z554,Z554⟩,⟨Z1044,(R (R Z2959 u123 123) u125 125),Z1044,Z1044⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3972 u79 79),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R u111 Z1993 111)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2112 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,(R (R Z2538 u81 81) u114 114),Z782,Z782⟩,⟨(R u84 Z1215 84),(R u126 Z3220 126),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1649,Z4031,Z1649,Z1649⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u111 Z2203 111),(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨Z820,(R u84 Z2691 84),Z820,Z820⟩,⟨Z1370,Z3901,Z1370,Z1370⟩,⟨Z1746,Z4054,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z447 65),Z2261,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z963,(R (R Z2802 u86 86) u114 114),Z963,Z963⟩,⟨(R u84 Z1428 84),Z3943,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z1881,Z4092,Z1881,Z1881⟩⟩,⟨⟨(R Z561 u79 79),(R u127 (R u111 Z2414 111) 127),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1069,Z2965,Z1069,Z1069⟩,⟨(R u126 Z1536 126),(R Z3977 u79 79),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2011⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2154 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z787,(R (R (R Z2615 u55 55) u59 59) u179 179),Z787,Z787⟩,⟨(R u84 Z1226 84),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1657 u95 95) u128 128),Z4037,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z329,(R u111 Z2214 111),Z329,Z329⟩,⟨(R Z827 u79 79),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z827 u79 79),(R Z827 u79 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3918,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1792,Z4061,Z1792,Z1792⟩⟩,⟨⟨Z512,Z2275,Z512,Z512⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2907 u119 119) u128 128),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨(R Z1443 u90 90),(R Z3963 u79 79),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u98 Z1936 98),Z4137,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z618,(R (R (R Z2456 u47 47) u64 64) u176 176),Z618,Z618⟩,⟨Z1129,(R u126 Z3003 126),Z1129,Z1129⟩,⟨(R u63 (R u31 Z1560 31) 63),Z4017,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2031⟩⟩,⟨⟨⟨Z139,Z2170,Z139,Z139⟩,⟨Z793,(R Z2644 u123 123),Z793,Z793⟩,⟨Z1248,Z3517,Z1248,Z1248⟩,⟨(R u98 (R u65 Z1694 65) 98),Z4041,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R Z347 u79 79),Z2229,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u84 Z948 84),(R (R Z2748 u119 119) u125 125),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1400,Z3924,Z1400,Z1400⟩,⟨(R u98 Z1826 98),Z4068,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z531,Z2329,Z531,Z531⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1490,(R Z3968 u79 79),Z1490,Z1490⟩,(R u98 Z1948 98)⟩,⟨⟨(R (R Z666 u79 79) u109 109),(R u111 Z2465 111),(R (R Z666 u79 79) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z4021,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,Z2053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2076,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z777,Z2513,Z777,Z777⟩,⟨Z1202,(R (R Z3119 u123 123) u128 128),Z1202,Z1202⟩,⟨Z1606,Z4026,Z1606,Z1606⟩⟩,⟨⟨(R u65 Z237 65),(R u111 Z2197 111),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z815,(R u84 Z2680 84),Z815,Z815⟩,⟨(R (R Z1285 u81 81) u90 90),Z3895,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u98 Z1736 98),Z4050,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z440 65),Z2252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z953 84),(R u126 Z2781 126),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u84 Z1425 84),Z3936,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u98 Z1840 98),Z4075,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩,⟨⟨Z558,(R u126 Z2374 126),Z558,Z558⟩,⟨Z1063,(R (R Z2960 u123 123) u125 125),Z1063,Z1063⟩,⟨Z1500,(R Z3973 u79 79),Z1500,Z1500⟩,(R u111 Z1995 111)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u98 Z2145 98),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z783,(R (R Z2539 u81 81) u114 114),Z783,Z783⟩,⟨Z1216,(R u126 Z3221 126),Z1216,Z1216⟩,⟨(R (R Z1654 u95 95) u128 128),Z4032,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z300,Z2205,Z300,Z300⟩,⟨Z822,(R u84 Z2693 84),Z822,Z822⟩,⟨Z1381,Z3902,Z1381,Z1381⟩,⟨Z1763,(R Z4055 u109 109),Z1763,Z1763⟩⟩,⟨⟨(R u65 Z449 65),Z2265,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 (R u82 Z997 82) 84),Z2859,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u84 Z1429 84),Z3944,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z1900 u109 109),Z4094,(R Z1900 u109 109),(R Z1900 u109 109)⟩⟩,⟨⟨(R Z563 u79 79),(R u127 (R u111 Z2416 111) 127),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u126 Z2992 126),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u126 Z1542 126),(R Z3978 u79 79),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2019⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2157 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z790,Z2636,Z790,Z790⟩,⟨(R u84 Z1227 84),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4038,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z332,(R Z2220 u123 123),Z332,Z332⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z3919 u79 79),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1794,Z4063,Z1794,Z1794⟩⟩,⟨⟨Z518,(R (R (R Z2299 u47 47) u61 61) u173 173),Z518,Z518⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2909 u119 119) u128 128),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1447,(R Z3964 u79 79),Z1447,Z1447⟩,⟨(R u98 Z1937 98),Z4156,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z622,(R (R (R Z2458 u47 47) u64 64) u176 176),Z622,Z622⟩,⟨Z1156,(R (R Z3015 u90 90) u114 114),Z1156,Z1156⟩,⟨(R u63 (R u31 Z1562 31) 63),Z4018,(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,Z2043⟩⟩,⟨⟨⟨Z194,(R (R (R Z2191 u47 47) u59 59) u171 171),Z194,Z194⟩,⟨Z794,(R (R Z2645 u119 119) u123 123),Z794,Z794⟩,⟨Z1273,Z3639,Z1273,Z1273⟩,⟨(R u98 (R u65 Z1695 65) 98),Z4045,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R Z348 u79 79),Z2230,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u84 Z949 84),(R (R Z2750 u119 119) u125 125),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1401,Z3925,Z1401,Z1401⟩,⟨(R u98 Z1827 98),(R Z4069 u109 109),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z541,Z2333,Z541,Z541⟩,⟨(R u84 Z1021 84),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3969 u79 79),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R (R Z1979 u47 47) u55 55) u167 167)⟩,⟨⟨Z701,(R u111 Z2468 111),Z701,Z701⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1569 31) 63),Z4022,(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2093,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z779,Z2525,Z779,Z779⟩,⟨(R u84 Z1213 84),(R (R Z3120 u123 123) u128 128),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z1632 u64 64) u160 160),Z4028,(R (R Z1632 u64 64) u160 160),(R (R Z1632 u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z238 65),Z2200,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z817,Z2681,Z817,Z817⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z3897 u79 79),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u98 Z1739 98),Z4052,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2255,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z960,(R u126 Z2787 126),Z960,Z960⟩,⟨Z1426,Z3938,Z1426,Z1426⟩,⟨Z1852,Z4076,Z1852,Z1852⟩⟩,⟨⟨(R Z559 u79 79),(R u126 Z2375 126),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1064,(R (R Z2961 u123 123) u125 125),Z1064,Z1064⟩,⟨Z1529,(R Z3975 u79 79),Z1529,Z1529⟩,(R u111 Z2002 111)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z2148 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z784,(R u34 (R u18 Z2551 18) 34),Z784,Z784⟩,⟨Z1217,(R u126 Z3222 126),Z1217,Z1217⟩,⟨(R (R Z1655 u95 95) u128 128),Z4034,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z309,(R u111 Z2207 111),Z309,Z309⟩,⟨Z823,Z2700,Z823,Z823⟩,⟨(R Z1388 u95 95),Z3903,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1779,Z4056,Z1779,Z1779⟩⟩,⟨⟨(R u65 Z452 65),Z2266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 (R u82 Z998 82) 84),Z2901,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u84 Z1437 84),Z3945,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z1905,Z4098,Z1905,Z1905⟩⟩,⟨⟨Z598,(R u127 (R u111 Z2425 111) 127),Z598,Z598⟩,⟨(R (R Z1072 u81 81) u86 86),Z2994,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z3979 u79 79),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2020⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2160 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z791,(R (R Z2641 u119 119) u123 123),Z791,Z791⟩,⟨Z1228,(R (R u126 (R Z3227 u125 125) 126) u128 128),Z1228,Z1228⟩,⟨(R u98 (R u65 Z1689 65) 98),Z4039,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨Z342,Z2223,Z342,Z342⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3922,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1795,Z4066,Z1795,Z1795⟩⟩,⟨⟨Z519,(R (R (R Z2300 u47 47) u61 61) u173 173),Z519,Z519⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2910 u119 119) u128 128),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1478,(R Z3965 u79 79),Z1478,Z1478⟩,⟨(R u98 Z1942 98),Z4163,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z650,(R (R (R Z2459 u47 47) u64 64) u176 176),Z650,Z650⟩,⟨Z1158,Z3071,Z1158,Z1158⟩,⟨(R u63 (R u31 Z1563 31) 63),Z4019,(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2045⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z795,(R (R Z2646 u119 119) u123 123),Z795,Z795⟩,⟨Z1274,Z3756,Z1274,Z1274⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4046,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z350 u79 79),Z2231,(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R u84 Z950 84),(R (R Z2752 u119 119) u125 125),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1404,Z3929,Z1404,Z1404⟩,⟨(R u98 Z1836 98),Z4070,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z546,(R u126 Z2367 126),Z546,Z546⟩,⟨Z1023,Z2946,Z1023,Z1023⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3970 u79 79),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R (R (R Z1982 u47 47) u55 55) u167 167)⟩,⟨⟨Z713,(R u111 Z2470 111),Z713,Z713⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z4023,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,Z2056⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
