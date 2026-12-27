import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2554597 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15906218125) (lf 123709085524113) (lf 3285391)) (node (lf 113811198713999) (lf 4094074901) (lf 2072801) (lf 95667712540696)) (node (lf 17044376608787) (lf 35738222026805) (lf 136905372803241) (lf 16241680498)) (node (lf 1482921) (lf 14564335817) (lf 139104933028083) (lf 117661569302606))) (node (node (lf 11208351879) (lf 96768768655502) (lf 1745107) (lf 3211569)) (node (lf 7674638256168252833928) (lf 279253416822489110) (lf 6510338127) (lf 95667980976156)) (node (lf 12684861589) (lf 851282596235411612) (lf 68727060930605) (lf 133052584837166)) (node (lf 100617059360903) (lf 13893197963) (lf 1761463) (lf 138552827412566))) (node (node (lf 1138699) (lf 132503030849709) (lf 1777753) (lf 3309923)) (node (lf 99516339658901) (lf 66524279136281) (lf 13060808269526108487714) (lf 12214255646)) (node (lf 35736342749209) (lf 4722659250934311747616) (lf 13503521126143398363182) (lf 12482773050)) (node (lf 15637749927) (lf 4058707078016750108686) (lf 4722929499901061333052) (lf 16912449637))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 136904298930389) (lf 100065222246416)) (node (lf 118207768879239) (lf 67624059232283) (lf 15638257891) (lf 12215148598)) (node (lf 123705863905425) (lf 1630279) (lf 67627817787443) (lf 827456)) (node (lf 102816082649227) (lf 62128917192777) (lf 778303) (lf 102816082649227)))) (node (node (node (lf 1204363) (lf 61026184060943) (lf 8855446076609772716176) (lf 3162391)) (node (lf 927820697673220230) (lf 16443154611) (lf 2072781) (lf 10201096216)) (node (lf 32437673615371) (lf 68723570860061) (lf 8855486620552901755048) (lf 16912769148)) (node (lf 1876149) (lf 14564270217) (lf 9150688575524852891828) (lf 126457662455886))) (node (node (lf 13356032135) (lf 35737416622121) (lf 1745045) (lf 3309875)) (node (lf 10403094675) (lf 12416639127) (lf 6375989279) (lf 113260167282716)) (node (lf 52228882915351) (lf 4362592303) (lf 16175177901) (lf 12214337590)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 576527280542384184) (lf 131956428636256))) (node (node (lf 5033385995) (lf 132503030833297) (lf 53332287348761) (lf 3309935)) (node (lf 30238650343447) (lf 94300641436780481642561560) (lf 860261) (lf 13825064990)) (node (lf 53330676293663) (lf 581699) (lf 62129856716849) (lf 123157785346106)) (node (lf 15637749897) (lf 936862535504150670) (lf 16980549821) (lf 136354877866086))) (node (node (lf 25840603766799) (lf 102816619585683) (lf 123709622395033) (lf 113259361976336)) (node (lf 1253401) (lf 4501284809600976371738) (lf 15504007367) (lf 1335360)) (node (lf 417827) (lf 113812943986823) (lf 549502933931933746) (lf 16241279040)) (node (lf 6862972516324592599178) (lf 132505178595533) (lf 8658067553) (lf 6862972516324592599178)))) (node (node (node (lf 1105927) (lf 4058562945784431853582) (lf 118211795902611) (lf 3260709)) (node (lf 88520417992841) (lf 12685058197) (lf 15101239453) (lf 15369175064)) (node (lf 10537361547) (lf 68723839311917) (lf 15906463915) (lf 11677491246)) (node (lf 56628003282983) (lf 1486229663507824650) (lf 2040039) (lf 138552290541646))) (node (node (lf 92919001325703) (lf 35737416605713) (lf 423386749323493398) (lf 3195205)) (node (lf 12013723795) (lf 828762948696850582) (lf 576514084926324768) (lf 126454307012636)) (node (lf 3468267126628559273998) (lf 4228309039) (lf 139104396091565) (lf 123157516910646)) (node (lf 3288670247) (lf 1679501) (lf 1121530463204868280) (lf 15435874405))) (node (node (lf 11476787339) (lf 1080961228892078224) (lf 66526963769369) (lf 3162491)) (node (lf 47830836371475) (lf 136901614297241) (lf 1908965) (lf 1875998)) (node (lf 53330676293661) (lf 11953940565911115726914) (lf 132506789224625) (lf 131953878499386)) (node (lf 32438747488267) (lf 1712209) (lf 1056879) (lf 138554572243056))) (node (node (lf 43432789794827) (lf 8929061901273753084066) (lf 9150562459341049888920) (lf 15369109520)) (node (lf 101715094462613) (lf 102816351084699) (lf 1908841) (lf 14362632278)) (node (lf 1466531) (lf 118211393151111) (lf 16309313747) (lf 14362001475)) (node (lf 7315365933) (lf 114912858284177) (lf 8658034753) (lf 7315365933)))) (node (node (node (lf 9597689991) (lf 97318524477583) (lf 16309182611) (lf 3309863)) (node (lf 7674566190327676371080) (lf 31339772698647) (lf 16980287645) (lf 136349643374616)) (node (lf 837755303000948874) (lf 103916399599773) (lf 15839346858) (lf 11677769774)) (node (lf 100617059377319) (lf 1679563) (lf 1990871) (lf 126458199326806))) (node (node (lf 110512261177481) (lf 62126769446929) (lf 14430134471) (lf 3244363)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 15101272225) (lf 138548935098396)) (node (lf 18144022470673) (lf 70922862567481) (lf 7584210991) (lf 131953610063926)) (node (lf 7046897705) (lf 44535523106831) (lf 1702428837122293818) (lf 16241279077))) (node (node (lf 13624500363) (lf 32439284424723) (lf 136904298930391) (lf 83572547584016)) (node (lf 84023517438318590189256710) (lf 1116994424494424216) (lf 495453140528414790) (lf 16643981342)) (node (lf 53330676293649) (lf 1745101) (lf 132506990543024) (lf 548928)) (node (lf 11745468587) (lf 53331750412305) (lf 1007711) (lf 11745468587))) (node (node (lf 96216999387275) (lf 3825639475) (lf 14161633435) (lf 136349106503696)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 132506789404873) (lf 15436374118)) (node (lf 1384611) (lf 14027399367) (lf 68727597867123) (lf 16107044931)) (node (lf 12685025453) (lf 132506252353741) (lf 3162371) (lf 12685025453))))) (node (node (node (node (lf 1138823) (lf 1433647) (lf 132505178546321) (lf 3293443)) (node (lf 113811198697611) (lf 12416622771) (lf 1843357) (lf 100065759117336)) (node (lf 17044376608779) (lf 35738222026797) (lf 132506789159081) (lf 16643981347)) (node (lf 1876137) (lf 15638077641) (lf 139104664576213) (lf 123159127523406))) (node (node (lf 13355835527) (lf 96218677297294) (lf 1777877) (lf 3244337)) (node (lf 1812127763) (lf 101717107957927) (lf 6510338079) (lf 100066027552796)) (node (lf 12684861581) (lf 1135011022027194524) (lf 13429734148748914294828) (lf 136351119769646)) (node (lf 127005875364007) (lf 1663115) (lf 1117025763931635894) (lf 15033213024))) (node (node (lf 1812062219) (lf 97318524493969) (lf 53332287348821) (lf 3342691)) (node (lf 117108525703317) (lf 66524816023605) (lf 16309346531) (lf 12482723870)) (node (lf 53328528793625) (lf 4722659250934311682080) (lf 1974385) (lf 12482797626)) (node (lf 12416589993) (lf 114912858300559) (lf 576529479968391228) (lf 16913309820))) (node (node (lf 918828892453707914) (lf 100617462112403) (lf 123709622493337) (lf 102264245534736)) (node (lf 118209782161559) (lf 4501284810151336230954) (lf 128108608643239) (lf 12482723875)) (node (lf 123156108116120) (lf 56630687948871) (lf 64329148424243) (lf 1876032)) (node (lf 12550791339) (lf 53331750363153) (lf 576527829895462974) (lf 12550791339)))) (node (node (node (lf 1335435) (lf 61026049777679) (lf 1728595) (lf 3178789)) (node (lf 927837190347636870) (lf 12685090997) (lf 1679517) (lf 113259898847256)) (node (lf 102814874558611) (lf 35738221977629) (lf 9150634525732254580904) (lf 100067235512366)) (node (lf 1026919682631073954) (lf 15638012041) (lf 9298262528114529304756) (lf 131955220676686))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 1761367) (lf 3309881)) (node (lf 12013707411) (lf 100617327796375) (lf 1843297) (lf 117658213859356)) (node (lf 3468132018089646800910) (lf 4362592287) (lf 16980484301) (lf 12214362166)) (node (lf 8486322021408760414342) (lf 1712333) (lf 576527280542253112) (lf 133055940280416))) (node (node (lf 11476770955) (lf 132503030800529) (lf 66526426882073) (lf 3309941)) (node (lf 47830836387863) (lf 101717107974297) (lf 893029) (lf 14362001438)) (node (lf 35736342732825) (lf 614467) (lf 132507057856721) (lf 12483076154)) (node (lf 8560118009301034123400) (lf 114363102478478) (lf 16980484285) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 136904298930329) (lf 117657408552976)) (node (lf 3246879176145877778452) (lf 103916399648939) (lf 15504007335) (lf 13825064995)) (node (lf 811043) (lf 127008023060679) (lf 549502383035138098) (lf 16643981376)) (node (lf 3288703019) (lf 114912858316945) (lf 8658067521) (lf 3288703019)))) (node (node (node (lf 1006706695) (lf 4058562945784431820814) (lf 14295916691) (lf 3309861)) (node (lf 97317584773263) (lf 16443220149) (lf 16980385997) (lf 126454038577176)) (node (lf 12550643867) (lf 68723839311901) (lf 15235375275) (lf 113261375242286)) (node (lf 56628540203047) (lf 13893214411) (lf 2040023) (lf 123159664394326))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 423386199232135190) (lf 3227973)) (node (lf 14161207443) (lf 1515577) (lf 576514084926259232) (lf 131951865233436)) (node (lf 3468267126078467915790) (lf 4228309023) (lf 9298240007367613317292) (lf 12214640694)) (node (lf 3825541159) (lf 15906480269) (lf 8389615731) (lf 15436914790))) (node (node (lf 13624270987) (lf 1466419) (lf 123709622509781) (lf 3187075)) (node (lf 30238650327047) (lf 136901614280857) (lf 1941733) (lf 15435874334)) (node (lf 35736342700049) (lf 1679561) (lf 132506990739664) (lf 133053390143546)) (node (lf 10994466657705893576714) (lf 53331750412365) (lf 1056863) (lf 136355683172466))) (node (node (lf 25840603750407) (lf 8929043885775664726162) (lf 1728715) (lf 126453501706256)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 66528037642343) (lf 15033172003)) (node (lf 1859747) (lf 127007486173319) (lf 16309313715) (lf 15033172035)) (node (lf 11879686315) (lf 132506252353743) (lf 8657969249) (lf 11879686315)))) (node (node (node (lf 10134560903) (lf 792729753094504590) (lf 1089988771796639890) (lf 3162411)) (node (lf 7674638247921714299016) (lf 279253966913945638) (lf 16980222109) (lf 138548666662936)) (node (lf 270233571774644244) (lf 139100906021037) (lf 15168258218) (lf 15369355310)) (node (lf 96218610196615) (lf 13758980235) (lf 1990839) (lf 131955757547606))) (node (node (lf 110512261243017) (lf 91882494582086001678942224) (lf 14430134423) (lf 3318163)) (node (lf 1220629) (lf 35737953558553) (lf 123709555343520) (lf 286750)) (node (lf 35736342749213) (lf 35737953509409) (lf 7449927759) (lf 133053121708086)) (node (lf 11879653543) (lf 4058707078566841499718) (lf 2072701) (lf 16242221170))) (node (node (lf 7453250302387237781643) (lf 63225878470707) (lf 123709622509721) (lf 85771570872336)) (node (lf 100615582834835) (lf 1531963) (lf 495453140528414758) (lf 16912449566)) (node (lf 88521223381137) (lf 1876173) (lf 132506722107568) (lf 13825065024)) (node (lf 102815948431499) (lf 62127843434513) (lf 1007679) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 7852171315) (lf 14094516378) (lf 138548129792016)) (node (lf 7969822190145161576584) (lf 846779546229620890) (lf 132506789404841) (lf 16107044899)) (node (lf 1417379) (lf 14564270279) (lf 66528306159669) (lf 16241279043)) (node (lf 11879686285) (lf 123709085556881) (lf 3187075) (lf 11879686285))))) (node (node (node (node (lf 1204359) (lf 26941189349415) (lf 132506252353681) (lf 3326211)) (node (lf 113811198697607) (lf 12685058227) (lf 2072789) (lf 102264782405656)) (node (lf 32437673631771) (lf 35738222026781) (lf 136904835670185) (lf 16644333688)) (node (lf 1482925) (lf 14027399305) (lf 139104664576181) (lf 13825253454))) (node (node (lf 11208417415) (lf 1450033) (lf 14564368533) (lf 3162419)) (node (lf 3422740499) (lf 12416639155) (lf 6376054863) (lf 102265050841116)) (node (lf 6936696433977169445004) (lf 4362592315) (lf 16980517101) (lf 138550143057966)) (node (lf 127005338427527) (lf 5436448843) (lf 2039929) (lf 15369764960))) (node (node (lf 2885804043) (lf 132503030849705) (lf 53332287348809) (lf 3211625)) (node (lf 954862087519248530) (lf 66524816023593) (lf 1089997568963535010) (lf 524318)) (node (lf 35736342749201) (lf 4722659250934043246624) (lf 62129856946257) (lf 113262180548666)) (node (lf 15637815465) (lf 113813078204559) (lf 576529479968325692) (lf 131956831289446))) (node (node (lf 1171471) (lf 102816485367955) (lf 136903762026649) (lf 9664200720)) (node (lf 118209782145159) (lf 4501284810151336230938) (lf 15638257863) (lf 12483584058)) (node (lf 319523) (lf 118211393167559) (lf 67627683438675) (lf 15435874368)) (node (lf 11745452171) (lf 62128917192721) (lf 8658067577) (lf 11745452171)))) (node (node (node (lf 1335443) (lf 2287612463763440320526) (lf 63227757764691) (lf 3195173)) (node (lf 1187857) (lf 12416622741) (lf 2072733) (lf 117657945423896)) (node (lf 10537361555) (lf 68723839311925) (lf 9150666052578913616040) (lf 102266258800686)) (node (lf 1368103) (lf 8560262142083443769480) (lf 9298276040562678857908) (lf 133054732320846))) (node (node (lf 84122371432583) (lf 62126769446959) (lf 423386749323591750) (lf 3350935)) (node (lf 14161191059) (lf 12282388647) (lf 53332287299617) (lf 123155772080156)) (node (lf 3468267126628559306774) (lf 4228341815) (lf 16980484269) (lf 113261912113206)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 576527279736946744) (lf 136354475212896))) (node (node (lf 13624254603) (lf 797232803100295312) (lf 66526963769429) (lf 3342709)) (node (lf 47832447000599) (lf 136901614297269) (lf 958565) (lf 15033171998)) (node (lf 53328528777241) (lf 680003) (lf 132507057856689) (lf 15369453626)) (node (lf 1400875) (lf 114363102445710) (lf 139104597409980) (lf 133057014022256))) (node (node (lf 43433863553039) (lf 133602945163411) (lf 136903761928345) (lf 123154966773776)) (node (lf 3246879176145877778440) (lf 103916399648923) (lf 15503777959) (lf 13825761358)) (node (lf 1368227) (lf 118210990497927) (lf 16443662563) (lf 16912449600)) (node (lf 4094009387) (lf 123709085573321) (lf 8658034801) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 4058562945234340462606) (lf 16309215443) (lf 3326245)) (node (lf 114909770817679) (lf 16443154581) (lf 15101173917) (lf 131951596797976)) (node (lf 12550627475) (lf 103916399665309) (lf 15839543498) (lf 117659421818926)) (node (lf 56628003266567) (lf 13893214411) (lf 2039991) (lf 14362124374))) (node (node (lf 92919001391241) (lf 35737416572945) (lf 14564384967) (lf 3293509)) (node (lf 12013756563) (lf 35737953558581) (lf 4722803383716452892704) (lf 133051376877596)) (node (lf 1318945) (lf 4228243487) (lf 7584211047) (lf 15369420854)) (node (lf 3825606697) (lf 1695823) (lf 8389615675) (lf 16107044965))) (node (node (lf 11476885643) (lf 32439284441139) (lf 119311441764505) (lf 3219847)) (node (lf 47830836371463) (lf 136901614182553) (lf 2007269) (lf 16107044894)) (node (lf 53328528744465) (lf 1745097) (lf 132506990739632) (lf 136351925076026)) (node (lf 10994520700901422022666) (lf 53331750412361) (lf 1056831) (lf 138554706460786))) (node (node (lf 43432789794823) (lf 8929061900174174208146) (lf 1728667) (lf 131951059927056)) (node (lf 7969714099905612644488) (lf 103366643826858) (lf 108807456308923179341512744) (lf 15033720928)) (node (lf 368681) (lf 1035941177416278150) (lf 1099011914909499570) (lf 1876035)) (node (lf 12684992683) (lf 123709085573265) (lf 8657969217) (lf 12684992683)))) (node (node (node (lf 11208302727) (lf 96768768688294) (lf 1744981) (lf 3244331)) (node (lf 7674638256168252850316) (lf 279253966913945622) (lf 1135030265628426396) (lf 10469228572)) (node (lf 10805813403) (lf 139100906021021) (lf 1941613) (lf 126455514972206)) (node (lf 127005338443943) (lf 1695947) (lf 1892567) (lf 133055269191766))) (node (node (lf 900812294115631238) (lf 91882494649641645356941328) (lf 14430036119) (lf 3162467)) (node (lf 86321931657363) (lf 66524816023607) (lf 1859683) (lf 1335326)) (node (lf 53328528793629) (lf 2398355985748246003744) (lf 7449927727) (lf 136351656640566)) (node (lf 12416524455) (lf 4058707078566841499662) (lf 68727732084797) (lf 16643981413))) (node (node (lf 86321394720907) (lf 63225610002451) (lf 119311441666201) (lf 9663922192)) (node (lf 118207768879251) (lf 33539064487963) (lf 495453140528185382) (lf 11678277678)) (node (lf 123705863938201) (lf 1876181) (lf 1990771) (lf 14362001472)) (node (lf 12550774955) (lf 62128917192781) (lf 909407) (lf 12550774955))) (node (node (lf 96216999387271) (lf 4094107701) (lf 1843413) (lf 85772107743256)) (node (lf 7969822190145161560200) (lf 102816283967642) (lf 136904835915977) (lf 16107462768)) (node (lf 1482915) (lf 15638012103) (lf 112434676543674628493180980) (lf 16643981379)) (node (lf 15906250925) (lf 132505178579089) (lf 3195139) (lf 15906250925))))) (node (node (node (node (lf 1335431) (lf 26941189316623) (lf 8265082710607389065360) (lf 3350935)) (node (lf 783705509597364358) (lf 12148170901) (lf 1745053) (lf 10201071640)) (node (lf 32437673615379) (lf 68723839311931) (lf 9150666052579048063144) (lf 16912449571)) (node (lf 1876141) (lf 15638143177) (lf 139104933028021) (lf 15369617486))) (node (node (lf 13355901063) (lf 35737416622125) (lf 2007253) (lf 3277107)) (node (lf 3422773267) (lf 12416639143) (lf 6376054815) (lf 10469507100)) (node (lf 18144022421519) (lf 4362592311) (lf 16175177933) (lf 102266795671606)) (node (lf 8486322024707362447522) (lf 1679563) (lf 576527280542384216) (lf 126458870415456))) (node (node (lf 2885902347) (lf 132503030849681) (lf 66526963769431) (lf 3244397)) (node (lf 1237015) (lf 66524816023577) (lf 827491) (lf 548894)) (node (lf 53328528793617) (lf 4722659249834531618848) (lf 62129856913489) (lf 117660227125306)) (node (lf 15637881001) (lf 114363102478534) (lf 16980549869) (lf 133056342933606))) (node (node (lf 17043571204103) (lf 133603213615283) (lf 136904298930377) (lf 9664225296)) (node (lf 963870385950048390) (lf 4501284810151336165402) (lf 128108608413863) (lf 524323)) (node (lf 352291) (lf 127007486189767) (lf 549502933931933778) (lf 16107044928)) (node (lf 12550758539) (lf 123709085573325) (lf 8658067569) (lf 12550758539)))) (node (node (node (lf 89070240874630) (lf 4058562945784431853606) (lf 14430150867) (lf 3227941)) (node (lf 79724190736521) (lf 16443187381) (lf 16980386005) (lf 123155503644696)) (node (lf 102814874558603) (lf 35738221912093) (lf 15906660555) (lf 11677466670)) (node (lf 30239724216359) (lf 1663051) (lf 2040051) (lf 136353267253326))) (node (node (lf 110510650499207) (lf 62125695688721) (lf 423386749323591702) (lf 3178821)) (node (lf 10403111059) (lf 12282290327) (lf 576514084926324816) (lf 15369207836)) (node (lf 3468267126628559306766) (lf 4228341791) (lf 139104396091597) (lf 117659958689846)) (node (lf 1384489) (lf 1941709) (lf 16712114409) (lf 138553498501216))) (node (node (lf 10403045515) (lf 1080961229026328744) (lf 66526963769417) (lf 3252619)) (node (lf 30238650327059) (lf 101717107875993) (lf 1876195) (lf 827422)) (node (lf 35736342732817) (lf 811075) (lf 132507057660081) (lf 126456320278586)) (node (lf 32438747504683) (lf 113813011087502) (lf 1056891) (lf 136355548954736))) (node (node (lf 25840603750411) (lf 133603213598867) (lf 9150593986187843240136) (lf 9664503824)) (node (lf 84122774184073) (lf 103916399583387) (lf 1044962122311188646) (lf 14362001443)) (node (lf 1400995) (lf 127008023109831) (lf 16443662515) (lf 13825065027)) (node (lf 7315267629) (lf 132505178595529) (lf 8658034785) (lf 7315267629)))) (node (node (node (lf 4764917767) (lf 97318524510351) (lf 14430134419) (lf 3211559)) (node (lf 6493974569610265067656) (lf 1499191) (lf 16980385949) (lf 133051108442136)) (node (lf 12550627467) (lf 139100906021045) (lf 15839543466) (lf 123156980039726)) (node (lf 88859811084653856798556166) (lf 113813212455051) (lf 1990887) (lf 15369683030))) (node (node (lf 110511187435657) (lf 62126769446953) (lf 14564384919) (lf 3342661)) (node (lf 14161436819) (lf 66524279136309) (lf 15101272273) (lf 136349911810076)) (node (lf 18144022470681) (lf 35738222010417) (lf 7584211023) (lf 126456051843126)) (node (lf 7046832169) (lf 61028331806791) (lf 8255332411) (lf 16108003440))) (node (node (lf 13624369291) (lf 63225610018867) (lf 123709622509769) (lf 3244411)) (node (lf 47832447049751) (lf 1116994424628740264) (lf 1892455) (lf 16241279006)) (node (lf 53330676293657) (lf 1876169) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 102816082665643) (lf 62128917192783) (lf 1007727) (lf 138555109113976))) (node (node (lf 43433863667727) (lf 1482805) (lf 1663131) (lf 133050571571216)) (node (lf 7969822190145161576596) (lf 103366643826842) (lf 136905372803303) (lf 1876003)) (node (lf 10773348927599370633250) (lf 1035945575462789254) (lf 2007157) (lf 15435874371)) (node (lf 15906218155) (lf 132505178595473) (lf 8657838145) (lf 15906218155)))) (node (node (node (lf 10134610055) (lf 96768768688270) (lf 7852433491) (lf 3309867)) (node (lf 7674638256168252850312) (lf 279253966913847318) (lf 6510338135) (lf 10940022812)) (node (lf 12684894365) (lf 139100905971869) (lf 68727060930637) (lf 131953073193006)) (node (lf 100616656707719) (lf 13893197963) (lf 1892535) (lf 136353804124246))) (node (node (lf 900812294652559497) (lf 97318524526737) (lf 972895731106496662) (lf 3228003)) (node (lf 117108257235091) (lf 66524279136297) (lf 13060754226330580041762) (lf 11677319198)) (node (lf 18144022437905) (lf 4722659250934311747632) (lf 7449731119) (lf 138550679928886)) (node (lf 11342766217) (lf 4058707078566841466894) (lf 576529479968391276) (lf 16644874360))) (node (node (lf 95118293082253) (lf 92487031319405306755432466) (lf 136903762043033) (lf 95667175669776)) (node (lf 100615582834823) (lf 67624059232299) (lf 495452590436827174) (lf 12214255651)) (node (lf 123705863938193) (lf 125358554317000) (lf 67627817787491) (lf 15033172032)) (node (lf 11611234443) (lf 53331750395921) (lf 909375) (lf 11611234443))) (node (node (lf 113809185431687) (lf 7852204085) (lf 1843405) (lf 10200793112)) (node (lf 1269787) (lf 1548349) (lf 136905372803273) (lf 16241279011)) (node (lf 1417385) (lf 13490512009) (lf 112434676557187076642734132) (lf 16912449603)) (node (lf 15906349229) (lf 132506252353737) (lf 3227907) (lf 15906349229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f66336822f0e2d 0x1f6e11782390e1d 0x1f6c32f822d0cc9 0x14dc25083ba8fb7) (w 0x14dc3c443bb87ae 0xe041af47dd8a6a 0xf3c1bc83ca8fbf 0x1f1429c871c8fc3)) (q (w 0x14d429e871e8fc7 0x8ac1a247e38fc6 0x1f9e0c984de8fcb 0xf2a3f4c4510d25) (w 0x1e9a3f5c08107d6 0xd7a3f4c7c90fd2 0xc9c38547ed88ba 0xb1c1a247ef8652))) (q (q (w 0x52425184b48fe3 0x1fd619581308fe7 0xa6a3fbc5350bc5 0xd7a3fcc327057a) (w 0x88a1f5c3eb07e2 0x64c10747fb83c6 0x1ffe11683448ffb 0x1b0a400c3050d65)) (q (w 0x1b12401c6bf03c6 0x19b2402c7290666 0x3a403c149028a 0xf32404c17104de) (w 0x194c312480b87ea 0xdf4273850a8c4b 0x203e183833e901b 0x1372408c22d041d)))) (q (q (q (w 0x13cc2d6481389e6 0xdd41f4835e902b 0x14c28c481786f2 0x7dc2e64819843e) (w 0xc1c1a0481b83ea 0x207e2f48149103b 0x20863af84810ed9 0x154a411c5250aa5)) (q (w 0x149428a482587e6 0x20a61958342904f 0x20ae3b6831d0e81 0x3a416c3f30975) (w 0xb3c079482f8de2 0x20ce19283429063 0x1b1241ac3ff0975 0x1b0a41bc6cd0bee))) (q (q (w 0x17ac3d7432d865a 0x20ee384800e9073 0x3a41ec6e9001d 0x1b94007483f8dea) (w 0xd4430386368dcb 0xfb41af48418c2a 0x12ec249848f1087 0x211e1b783c6908b)) (q (w 0xd7a421c47f1085 0x211423484630926 0x124c247835e908b 0x1fb622a87ec9093) (w 0x1d8c3ad83e706bd 0x1b6c25387a087cf 0x1b2425387809097 0x1b14253875c909b))))) (q (q (q (q (w 0x12a425286ca909f 0xcbc362484d909a 0x1b840074851864a 0x1cbc15e879e8dc3) (w 0x12241af48538eba 0x1cbc223873c90ab 0x14e410948578e62 0x1d7c15e87ac90b3)) (q (w 0x11f41af485b8e62 0x217e2d985c290bb 0x184412f86010c4d 0x1e5c378818a8c03) (w 0x189e31783508c23 0x18be26984d50b99 0x1bc63e187090315 0x1c2636a85370d91))) (q (q (w 0x181e0bb86070c29 0x1b3230ac3270d81 0xbe2430c4a7093e 0x78c10e4863822e) (w 0x219e198870e90cb 0x1b6c36a83ff1091 0x17943b548698da2 0x17d43b5486b8bd6)) (q (w 0x17bc3b5486d8bda 0x17c43d6486f8ebe 0x1afa437c86f0bee 0x129c3cb48718262) (w 0x68c11148738da2 0x1b4c29d86c890eb 0xc1c18286b890ef 0x21ee2d985e290f3)))) (q (q (q (w 0x21f63a783050d61 0x21fe35a83050ea5 0x220635083130e49 0x220e387853f0eb5) (w 0x221636283290d7d 0x221419583350e1d 0x1b64254878e910b 0x1b64253879e910f)) (q (w 0x1b7636e800e9113 0x222e3c0853b0f31 0x1b2a376c6ed001d 0x218643087930946) (w 0x22363d384a30da5 0x1e92447c2870189 0x1af2448c6d10946 0x87a37ac6f50946))) (q (q (w 0xcd4109489383c2 0x205e40b855a912b 0x142a0d4c16d0351 0x225e2ac85550706) (w 0x1d3c36981050d61 0x226e13082f49133 0x22761c083870ab5 0x227e38a84470e45)) (q (w 0xa7a450c5790b55 0xdcc1e648a3819a 0x229e1898340914b 0x22a62f085d30fc9) (w 0x25a455c25b05c9 0x69a025c04b00a2 0x1fb421f48ad837a 0x1afc454865c915f)))))) (q (q (q (q (q (w 0x1972454c08500fe 0x1b2403f88a902b2 0x15a2454c4a30942 0xdc41e748b184b6) (w 0x16742cc87c69167 0x1e642cb879c916b 0xa2c17b48b5916a 0x73410a48b78506)) (q (w 0x182c32985f89173 0x16a245dc1770002 0xf0c2ad48bd89e2 0x23062bc86d8917f) (w 0xf2461c4a30d89 0x16743cf48c58712 0x1e62464c7c9118f 0x2324465c5910b26))) (q (q (w 0x230646086da9193 0x23362c785930f39 0x1f4c467c5990f3d 0x166c3ce48d1919a) (w 0x166439d48d38e5e 0x2469c8d30b42 0xdda2fcc5fb0bf2 0x96c17145fb86f2)) (q (w 0x235e160829e91ab 0x17ee1e785fb0795 0x236610f81cd05cd 0xd02451c2bb1145) (w 0x214c1a048db826a 0x237e210849c91bb 0x2072470c2250685 0xd0240ec5e10ba6)))) (q (q (q (w 0x8941a248e385fe 0xaec15e869891cb 0x69e0b681a691cf 0x23a638582bd0e1d) (w 0xd7a475c2c10b55 0xf1c29988ed87de 0x11ec21c840f075e 0x7c057800e91df)) (q (w 0x23ce0c9821491e3 0x15e447ac51d0b7d 0x1b6436b851511ef 0x16742cc839d098a) (w 0x1bd436486db0b26 0x17642e988611122 0x131247cc4a30942 0x146a47dc173099e))) (q (q (w 0xf3a47ec05500ae 0x15e43d548ff873a 0x24062c985990f5a 0x24042ec85d30b7d) (w 0xe7428a851d0f5e 0x23ec36684a90f06 0x21842ce88f90b32 0x14540fb88ee91f3)) (q (w 0x166447d839d0a36 0xe0c20348ef8b3a 0x1b32203c5550ab2 0x146a480c7830952) (w 0x84a481c05100a6 0xaf41a249058326 0x24262928516920f 0x178438b81930535))))) (q (q (q (q (w 0x24362bb85689217 0x240425084a30d91 0x882487c39d1203 0x78c10f49118052) (w 0x245612d829a9227 0x1b6448bc2bd0d89 0x21842c9885b0946 0x128c3604919852e)) (q (w 0x246443085a10e62 0x246e2e585149233 0x131248ec25b0ad5 0x131248fc5910b1e) (w 0x1312490c59b0b3e 0x1f64108492382e6 0x249624288548fb3 0x17842ee87d90e2d))) (q (q (w 0x45420b847a8fb3 0x14ac242835e924f 0x248c1e7851506ca 0x2404494c59d0b32) (w 0x243c47c88611122 0x128c45486c49257 0x22a448587309153 0x2140f482f704a6)) (q (w 0x11ec20b85cb001e 0x168448086f51232 0x24ac28d8051111a 0x224449185150a5a) (w 0x243c430859d0b32 0x1f643d4488d91f2 0x246403f80851152 0x146c0e6890100ca)))) (q (q (q (w 0x248c28a85251256 0x21842ce85991122 0x3a3ecc8f9121e 0xe0421f46f58dea) (w 0x12141af8365078e 0x1f6437a8417015e 0x1454028852b111a 0x16742cc89230a36)) (q (w 0x24ac43088911202 0xa7237ac8f9121e 0x37421f47d98192 0x96c14e48618fda) (w 0x7d40fc821e911b 0x22a60dd821e9123 0xf3247cc43b08f5 0x13e42a9490187de))) (q (q (w 0x243e17f83429217 0x12ec48cc47d1085 0x24ae1ce847a9247 0x72a496c4f10b59) (w 0x19d2497c37f06fa 0x80c116871f0456 0x24ce160876a9263 0x1d6c49ac4a90d89)) (q (w 0x230e461875e926f 0xf3a20ac41508f5 0xfb41f3493986de 0x11fc1af43e78eb6) (w 0x24f618486a69277 0xd7a49fc4f30b51 0xd941e349418846 0x9460c282509287))))))) (q (q (q (q (q (q (w 0x25161c9836510b9 0x10fc1e6845307cd 0x1b14254875b128a 0xf9a4a2c6f50ec6) (w 0x1bd43ad83cd081e 0x10e649a89450872 0x154c2ac81c50a15 0x10e621c884e928b)) (q (w 0x114e229845706bd 0xd7a22bc46706bd 0x15e42b3494786f6 0x2526229843e8acf) (w 0xf143b18473109e 0xe4e46183930872 0x154a1e2c17f05b1 0x11cc4a4443991ea))) (q (q (w 0xe4c49b494b874e 0xf9c21089488727 0xf1c37a83ab0ec6 0x213c49a83930eb6) (w 0x24de23e893a8727 0x24d43ad884f06ca 0xe4e46183930ec6 0x8bc10980690d89)) (q (w 0xfd41f986650ece 0x64c37a85e10bba 0x1684394859d0eca 0x230e1ce83c6845f) (w 0x10f449a875b045e 0x20c478422f8726 0x1d6c1ce83cf08f6 0x8bc38786c50952)))) (q (q (q (w 0xe4c374843d0876 0xfcc1e3422f909e 0x1724149858c8727 0x5e60bc800e8877) (w 0xd7a2c6c3ff06bd 0x9ac17e46e98706 0x21064208176909f 0x23c638984a50e29)) (q (w 0x24d60c1803906bd 0x25262f485f70ed9 0x20ca4a6c3e50969 0x173c1a0494f860a) (w 0x210c46149518bb6 0x130c38e83630e26 0x12c24a9c3610e36 0x25562ec85cf0892))) (q (q (w 0x5da4abc0690cc1 0x9ee13d85610c02 0x4b2300c3a708f5 0x13124acc4a70196) (w 0x2562262c5990b3a 0x17ac453495b820a 0x25762f88340914f 0xef24afc51305f9)) (q (w 0xd7a4b0c53707ae 0x115a231c46908c6 0xfe42c6445788c2 0xa2414982f487f3) (w 0x258e035812e8b1b 0x259619781050259 0xf2a454c8a90445 0x14524b3c057009e))))) (q (q (q (q (w 0xe8c28d452b8a56 0x25ae066843092d3 0x25b603583d90779 0x1c924b7c06b0261) (w 0x1ac3fa49718a4a 0x17944b8871e92e7 0x35c21849718bda 0xccc06b812c92eb)) (q (w 0x25e622884b092ef 0x1a824bdc1bb0351 0x14ec2f1497d827a 0x18de31b835092ff) (w 0x12c24c0c5b50bc5 0x1afa4bec48712fa 0x13cc26c498392ea 0x261e38f87e3130b))) (q (q (w 0x1c724c4c0e30d01 0xccc3ec4987930e 0x262e29d89848fb3 0xa724c6c4bd09b1) (w 0xd8c389498f8582 0x8c1e34991930e 0xf4425749938796 0x23ae22588ea932b)) (q (w 0x1afa4cbc3f31325 0x1c5c37a889f12fa 0x25f62c7859908fa 0x1c5444f89830e15) (w 0x266623e87169307 0x25f44b8858f0e45 0xf1c4c9837692e3 0x266e1d7835e92fb)))) (q (q (q (w 0xb8a4b8c71b12e2 0xd8c216499d860e 0x268609e84b2933f 0x1c3a4d1c1610d01) (w 0x227c25849a58292 0x18ce3198350934f 0x25f24d4c0c90259 0xd7c42189ab872a)) (q (w 0x26be03586be935b 0x25f231ac63506a1 0x52c1a049b1932a 0x17b42d349b3858e) (w 0x110425849b589e6 0x26e608b847a936f 0x26224ddc3630775 0x262638788e9058e))) (q (q (w 0x266638a849f1331 0x17bc392848f0e2d 0x268435049bd8bca 0x1afc1b189749343) (w 0x270621184ba937f 0x1c542c783631305 0x260e2cd871d0b32 0x260c389839d1361)) (q (w 0x163c23e8717113e 0x269435f49838b32 0x26c61fc8944934b 0x12f41d5897d1321) (w 0x1c5438e83990a2a 0x26441d589449323 0x25c438d898306be 0x260e2c787230b32)))))) (q (q (q (q (q (w 0x1bd447889991359 0x23c62cc89830e36 0x26f438f89b10e2d 0x1c8c47885ed0bde) (w 0x23c64b8871b0b1e 0x25c617581f503d1 0x178a478c59711e1 0xaec1a249838bce)) (q (w 0x223e055888e9323 0x6b213ac17104e9 0x13542c441ad82da 0x162e26a858a8b13) (w 0x7a2139c17104e5 0x5b40d541e982de 0x2036268880c8357 0x141a138c17104e1))) (q (q (w 0x1344284450789a2 0x1436268850c8a13 0x142a299c4d30a65 0x5b4456450b89a2) (w 0x247e0b9891e915b 0x10ea490c1731241 0x5cc262443b884e 0x25c60b88970898b)) (q (w 0x13d20e9c16703a5 0x13342be44f58992 0x1fce2fb87f28afb 0x7521c8c34b0721) (w 0x13342bf41d582ce 0x97e0b4825e8aff 0x65a291c4cb0a45 0x5ac25f419782ca)))) (q (q (q (w 0x5ae0b584c0897f 0x2532260c325101d 0x133413d480f8be6 0x207e195881e84f7) (w 0x10c24a6c3330539 0xcbc4ad4999893e 0x256e2fb84b0865f 0x258a4d6c4a10969)) (q (w 0x17cc25749638952 0x21ee2f5887a9363 0x24dec44912d5 0x181400046038c06) (w 0x17f62fe80008c0b 0x5da000c5ff0001 0x18340bb45ff8c16 0x183630781768c17))) (q (q (w 0xd420bbc61302ed 0x19242a043518c62 0x183e32b85b88a83 0x18f22dcc6510b71) (w 0x194c30446138ca6 0x186e329861a8c13 0x17f22dcc6530b71 0x195430545fd8caa)) (q (w 0xd4632a83508c17 0x2318c64f0c7d 0x193c30640018c9e 0x18ce32786328c1b) (w 0x18d2301c63b0c05 0x18b430246358c76 0x5b60b6800e8c0b 0x3a0bec17d001d))))) (q (q (q (q (w 0x5bc007417382e6 0x5c60b8800e82df 0x3a0bdc17b001d 0x1be4007462d8d7a) (w 0x18f6380800e8c77 0x3a31fc6fd001d 0x1c1400746498d3e 0x1e003818a801f)) (q (w 0x62a005c00b0315 0xd3c25f400d801a 0x5ae1a7816a8317 0x5aa0c5c4c70315) (w 0x704406416b898e 0x10ee26a843a897f 0x25da260c5eb0981 0x12844b044c7894e))) (q (q (w 0x9ee0b4827a8c9f 0x258a197c137065d 0x129c4ba4651828e 0x1956252899e8ca7) (w 0x5c232bc3990a29 0x156234fc00b000e 0xc1c41946bd875e 0x18a630186288df3)) (q (w 0x253237ec0d7085d 0xb1c1a0470181ae 0x35406886048e0b 0x22041a1480d8262) (w 0x1fc24bac7db12c3 0x15623f8c6810fb6 0x1c36e497791ca 0x16aa4cfc00b001a)))) (q (q (q (w 0x35c09849c3858e 0x271e16085a8938b 0x1c3a42ec71b10b9 0x14ca3f8c15d0fe2) (w 0x145428d89c983ee 0x273629b85e29397 0x26d24e7c02102d9 0x1ac09549d18af2)) (q (w 0x274e2db85e28257 0x1b724acc13f12b1 0x21024eac86101c2 0x1c7a28fc5210a3e) (w 0xe744e54521939a 0x272e07f84c69083 0x1fc24ebc5290aa9 0x267a3f8c15f026a))) (q (q (w 0x6e427a499f8e36 0x126424d835e8373 0x217c0f885228933 0x7c631986470b7e) (w 0x126e1be83790aa5 0x13d62ac83830aa9 0x20ca14ac29501f1 0x9fc2be4523844a)) (q (w 0x1c3a13fc5a70b5a 0x6e42d5457d82a2 0x15e41a886450b4e 0xd4629386568373) (w 0x178c29d859d0e39 0x6e4206842c8c67 0x14ec1db83d507a6 0x265441141b9895e)))))))) (q (q (q (q (q (q (q (w 0x1c74392892509f2 0x1c6438d853b0372 0x1c7c38a87230e22 0x1c720dcc5e3139a) (w 0x6e4390853b0b2e 0x13e449241b98bc6 0x18cc0dc43b79046 0x10360a483408373)) (q (w 0xf4c319c9a50965 0x113c388871903e2 0x1c842bc8543089a 0x1c8c0dc889f0b32) (w 0x126c4ea843e83e3 0xe8c239871b124a 0x167447d85150732 0x227c220844f8a4a))) (q (q (w 0x1c8c0dc84510d02 0x227c2cc81f10e4a 0x1c3a0dcc5210372 0xa242c441f18fe6) (w 0xf5c1db871e8c8b 0x1afa1dbc71b07a2 0x1c9444f83b703e2 0x7c60dc87210b66)) (q (w 0x98418b847705ed 0x92c1248515133e 0x1c7c32f85250ab2 0x23ec1e883d707b2) (w 0xedc44f84ae876f 0x16dc38681f10b46 0x6e439085b30e4a 0xede1eb84b483e3)))) (q (q (q (w 0xbda323c59703e1 0x26fc38546578226 0x227c323871d0b36 0x9ca0f8c1f10e2a) (w 0xbf417c8647850a 0x26242be89768e1b 0x208c1c3843f0e1e 0x1c66292849b07a2)) (q (w 0x26261c083871045 0x16cc3928719095d 0x167447d47198e42 0x1c8c38c84730a2a) (w 0x2494292848d0d42 0x1c842d987250e36 0x1a0422881f10372 0x7c43918989089e))) (q (q (w 0x1c842d98725124a 0x12ca227c71b0372 0x113c38f83d70afa 0x16cc392848d0d42) (w 0x7c42cc81b90e42 0x18d4325827e8373 0x9fe08782f883e3 0x2204387444f83ce)) (q (w 0x6e438b848310be 0x1c9439187210af2 0x1c2c1b1896a8afb 0x1a042cb859b0e3a) (w 0x23c4325c44108d2 0x23a4453870e8d03 0x166c34084bb026a 0x23c41ff87150e46))))) (q (q (q (q (w 0x120c35081b90e2e 0x6e438b857d0e4a 0x1c664ba870e8d03 0x220635088811365) (w 0x1a84387814f0e31 0x22044d146a18cbe 0x14ca350c70f0d42 0x1fc4350471983ba)) (q (w 0x148634085208d43 0x1c6628d87190a29 0x100432f89af077d 0x6e438b84bb07a2) (w 0x165c38e83630c96 0x1c8447885d70e2a 0x1c5c39285210b66 0x1a8439145218372))) (q (q (w 0x1a0438f81b90e2e 0x16642be45218a42 0x6e438b84810a42 0x25fc2c8871c8373) (w 0x121c1af45218372 0xebc4e4457d8916 0x74a325c5150a36 0x12ca30ec60d0c3a)) (q (w 0x13fc411468187ae 0xf441eb871f0d43 0x1fc62e582f88e3b 0x1fca440c5270a29) (w 0x11941af48e98882 0xeac3ef446588da 0x149c2a9446d8846 0x25ae0e1899e8fbf)))) (q (q (q (w 0x2494246871d1341 0x14ae1cc852a8e3b 0x9ca4bac38f1375 0x25fe17a82f9016a) (w 0x1afc38b871b0e39 0x1c8429085b30e4a 0x120439246bf8372 0x1c8429085b30e3b)) (q (w 0x11fc22b45218d7e 0xa4e149858a8d7f 0x1c3c4cac1590965 0x268601a80fa933f) (w 0x21724d1c1f30499 0x208a4d7c35506b2 0xfe43ef49b387f2 0x26fe0ab895a8fbf))) (q (q (w 0x25a4e4c3ab06bd 0x14a44b549d580be 0x17324b5c5530ab6 0x163c29049d98a62) (w 0xdec4be41b98372 0x276e2368521878e 0x1c6c2c88593073a 0x7a24eec1b90e26)) (q (w 0x182c31049df83ee 0x1ec36e423b8476 0xe74325460b80fe 0x25ac2c585b08c43) (w 0x172c420849d062a 0x45423d80b705ee 0xdf402886dd03d2 0xf2c4c9835306aa)))))) (q (q (q (q (q (w 0x14540fb897d078e 0x197a4b5c39d0a36 0x1c3c49283f1132a 0x6e438983d10c42) (w 0x197a4cac71b123e 0xf444ca83f7133e 0x16440dc871312d6 0x277438d891f0b26)) (q (w 0x1441e5465f8e2e 0xf1a4b5c3a10a36 0xe54440499586ce 0x7a449386dc9103) (w 0x146c0fb896b1326 0x2e236ec39d0a2a 0x15e442f40bf817e 0x267e4d284b090bf))) (q (q (w 0x277611982370c0d 0x1c4c36e83d10c65 0x18ce38d84c50372 0x1c5a36ec39d0a29) (w 0x15142df46338c66 0x267a2a2c579095e 0x1c5c32f8633113e 0x197e1d389408c67)) (q (w 0xf2a44fc37d078d 0x45423d499f8742 0xe541e349e18832 0x23b61f488ec93c7) (w 0x26aa4a1c3ef1285 0x26244a049ab86a6 0x27961c3846e9313 0x269a4f3c26f05f9)))) (q (q (q (w 0x1c5c31985990b1e 0xf3a319c717134a 0x15e42d349a586e6 0xeb61d6835e934f) (w 0x114a4f4c4830c65 0xdec46149eb88fe 0x18ca4f7c85d13db 0x26bc42189ef08fe)) (q (w 0x1c6c0dc87130c66 0x194063887093df 0xd941e683c71296 0x6e438989af1086) (w 0x11fc42e81350e36 0x23ec31048718c66 0x6e4389894b8aba 0x27ce1b388c293e3))) (q (q (w 0x210c23f885d13e2 0x6e4389871b135e 0x258438749f18c66 0x13fc4b0c55b044a) (w 0xf1c47a849a93eb 0x1c6c4d78843073a 0x27d439185790b66 0x4d423f885d13e2)) (q (w 0x26bc42189ef0976 0x1c6c0dc87130c66 0x23ea392c72513d2 0x210c4f6485d86ce) (w 0x1c6c0dc8713135e 0x18cc392872111e2 0x23d443884ba91eb 0x1c4c38d89af1086))))) (q (q (q (q (w 0x1c82438c6330372 0x261a4f7c7250b1e 0x165c42084bd12a6 0x1c9439088f106a6) (w 0x18cc0dc8713135e 0x27bc39188710e2a 0xf1c1be896090e3 0x4d438d89af1086)) (q (w 0x23c44f48871073a 0x23d425d87250e42 0x1c4c38d89af1086 0x18cc24086330372) (w 0x18ce2c385b08373 0x1c6e0dc85f70e1d 0x1c5c38e85eb0e1d 0x136a0dcc1b90e36))) (q (q (w 0x78417c4717897a 0x1c760e682108e37 0xbf2392c2c70e79 0x8e41a1487183c6) (w 0x23d62da872691e3 0xd0a4a9c8e1043d 0x4243024961845a 0xc341a04605820e)) (q (w 0x8a42ff49878586 0x12441af49af844e 0x8a40bb49e9892a 0xe543f549ef844e) (w 0x27c614282fc8fd7 0x2c37049f585f2 0x154a4fbc735001a 0x1cd422b873d11ee)))) (q (q (q (w 0x1cec1a985d70ba2 0x1cfc29d87370b2e 0xe0429b87391046 0xf643304387870e) (w 0x22744fcc247095e 0x1c2c2ee85d10882 0x1ce41c387310a7e 0x44c17c43878a6e)) (q (w 0x27f6461872c93f7 0xe1e1bd8381070e 0x269a4fbc00713ed 0x1cb24d3c5d10882) (w 0x13c44d349ff8a76 0x154c2938940934f 0x249439f873b134e 0x164439e8735070e))) (q (q (w 0x230c396853b0e6e 0x1cdc29d89fc934f 0x1cb24d3c9a70b2e 0x1ce44a0853713c6) (w 0x269e39a8387134e 0x11b24f1c07d0441 0x87a4d3c9a70e6a 0x78c17c49fd848e)) (q (w 0x280e11586f89403 0x87a502c8fb0a35 0x6ac1114a078482 0x247c4a24a099152) (w 0x1ce444083e90a4e 0x282e39a87370a6a 0xebc506c4e90a29 0x269c1c38a0b072a))))))) (q (q (q (q (q (q (w 0x283e01482229417 0xe1c39a8a0b1281 0x24ee211893a9417 0x118623087df08ad) (w 0x1cda3efc2470441 0x282c396853b0b22 0x11044fc855a9423 0x14dc39c85dd0ba2)) (q (w 0x282c396853f0e16 0x1ca41e888e88e17 0x269c27286c10e16 0x282c396853b0e6e) (w 0x1cd432f8a0c8e17 0x14ec39b89a7070e 0x1ca21c3ca0b0e5a 0x1a0c39d85791386))) (q (q (w 0x1494231873f0b2e 0x1c2c39883870a4e 0x1cdc39c8a110e7a 0x282c396853b0a6e) (w 0xe1e22087350ba2 0x1b02385c73513ed 0x4f436048e98292 0xf341d38946934f)) (q (w 0x164c28549478796 0x1396272837d12fa 0x6aa276c4ed0355 0x1ec370450b8382) (w 0x67410e49c380fe 0xbe405a82f4833b 0xdc403f83cc816b 0xbee2e582fa93ef)))) (q (q (q (w 0x9ca4fcc3ef078d 0x90444b42898512 0xa141914a0b82fe 0xa72508c1f9141b) (w 0x2c40b84a138576 0x11ec21089c8942b 0x22ea50bc3791393 0x7843864a1983da)) (q (w 0x284e2f08a129437 0x88a50ec18d0541 0x253a50fc16f02da 0xebc299494f829e) (w 0x146c4ef85149443 0x288e429834493bf 0xf2a512c37f01e9 0x146a50bc3cf142e))) (q (q (w 0x64445d4a27873a 0x186c2ff4191832a 0x186e1d58408832b 0x1be245dc19309b9) (w 0x17241494a29844a 0x17260ff85328527 0x106a515c22d0421 0x28be4dc8a2d8842)) (q (w 0x2402518c1930f4d 0x33446b490186d2 0xdde1be837691af 0x146a519c4ff0aa5) (w 0x26021d4c5170752 0x1dc32e49818bce 0x1a43344a3580da 0x1ca251aca350d92))))) (q (q (q (q (w 0xeda3f7c7ef10ce 0x1dc09848678be6 0x28c65188730946f 0x199251cc22d1129) (w 0x28ee3af86c5028e 0x1d1436481050d51 0x1b5408286b2947b 0x14a428b4a3f8ea2)) (q (w 0x290e2fa87d09483 0xbe2522c22d0eb5 0x17261d485170b92 0x1b124cec5b51339) (w 0x18f2523c75b00ee 0x29263dd800b000e 0x1b92525c6d10019 0x29363a6800b000e))) (q (q (w 0x1b4400580070c59 0xcb43604a4b9496 0x5bc0b6821c865b 0x18b2527c00b000e) (w 0x874010804f022a 0x29460eb82f9043e 0x87c10e804f139d 0x29360068a4c939f)) (q (w 0x293a529c0b5139d 0x294c17c4a4f801a 0x293c52ac1d714a7 0xcac30a4a4f8da2) (w 0x53c1a34615900a 0x16262138588868f 0xa9417a48058b9a 0x1b0c0f981f914af)))) (q (q (q (w 0xd1c34e4a599496 0x175452782ff0632 0xbf21a3c2391496 0x1e43168a5b822a) (w 0x68410f83470cba 0xd1e52581d7043a 0x1b5444b81ff149d 0x8740d182a3068e)) (q (w 0x75c36882b314b2 0x214436286c31496 0xb3c16882cb110a 0x3441e43478c2a) (w 0x75c0f08007149f 0xb3c52b8a598ec6 0x1d0444286150596 0x297642883470656))) (q (q (w 0x1d8c003800b149d 0x297e08a89ce949f 0x29740fc82a70439 0xcac3a08a59149e) (w 0x185416582cf068e 0x1d721a3c851110a 0x2dc23d4a5d888e 0x298e1ec84b294c3)) (q (w 0x29963b283630eb9 0x872533c28b05e9 0x25fa534c1c3037a 0x7641114a6b8636) (w 0x29be2988a0a94db 0x764538c52d0a2d 0x75c44882f894e7 0x299e1418a6694eb)))))) (q (q (q (q (q (w 0x29de0e181bd0435 0x29e61ec83e50f15 0x156a40ac8150ecd 0xf6c1df4a7b87f2) (w 0x29fe292855494fb 0xbe2540c27305ed 0xcc438a4a8380a2 0x16042e64a858e5e)) (q (w 0x2a261b1872c950f 0x25e2545c1e30a35 0x8824bcc5e10baa 0x66c4f14a8d834a) (w 0x7840b78a4b151f 0x1e40b64a9183ae 0x2a4410f821d00fa 0x66c03e821a9523))) (q (q (w 0x10041af4a938486 0x90452543fb87f6 0x7f45284a95848a 0x7e452f4a5183fe) (w 0x9ac17a82fd152f 0x2a6e0ec8a409533 0x18b254ec1c30aa9 0x24da54fc07b00fe)) (q (w 0x92c5254aa18da2 0xdc07a4aa38492 0x27ee18e89fa954b 0x1b140ac85f70965) (w 0x161c18b85cc954f 0x2aae2fb85e29553 0x26fe25586f5137d 0x2ab6232867f0d8a)))) (q (q (q (w 0x16c2557c5251551 0x154c2ad85c70386 0x21a42338ab18a02 0x150c2dd86d11092) (w 0x154c2978aac90d3 0x1404368844108da 0x1972556c8690d9a 0x2a9e1e88aa3154e)) (q (w 0x1b1433f8449137d 0x15542e385b105aa 0x1b2c5568ab1154e 0x21a437a86cd0b26) (w 0x21a65578a4b0a02 0x29fc02c8a9503d1 0x247c29285170a2a 0x21a428081810da2))) (q (q (w 0x19fc066888c954f 0x1b0419686cb0dae 0x164c2c782b305a6 0x161c36185b10b2a) (w 0x2ab629285cc865b 0x2abe27f86d11249 0x21a45538a4b065a 0x21a627f8924865b)) (q (w 0xcb4368846d1045 0x17dc4c8432d955e 0x2abe201835e954f 0xf2a558c3171559) (w 0x21342f14ab3873a 0xfd404083ca956b 0x1b0c2da86da956f 0x252441c875e9573))))) (q (q (q (q (w 0x25260ab8aa69073 0x2a9e34185a10d19 0x1a3a286c3830a19 0x1eb255dc4470896) (w 0x2af655d86990892 0x2afe3c984510d19 0x1e7a26ec36309b9 0x20ba55ecabd157e)) (q (w 0x29743b54ac18b42 0x1b2a52ec5950b42 0x16542d086d9088e 0x20660f288189587) (w 0x2b161a984631069 0x882563c5970dad 0x26a20e0c1c50382 0xd8c4cc49a9826e))) (q (q (w 0x1cbc193875c9333 0x19740ac86cc9593 0x78c2c64807900e 0x1ce41eb872c9597) (w 0x2b3e22984ba959b 0xc24568c10505c9 0x2b5606080fc95a7 0xd0a56bc0770e59)) (q (w 0x2b5256cc30502a2 0x247a56dc46505a6 0x133c490491f899e 0x131626784c49243) (w 0x182a149c4270525 0x201c51d460b8102 0x13b601484ec900f 0x1be251dcabb157d)))) (q (q (q (w 0x3434f4abb8bd6 0x2afe1f78a328d3f 0x1bf256ec5e510bd 0x61c53746fd894e) (w 0x281e0ec8a0694df 0x27124c3c5e5130d 0x128443349c5894e 0x1a062f9868090cf)) (q (w 0x228224fc49f1379 0x108c4a348a18bca 0x26f61948a2a928f 0x178a515c18915b5) (w 0x179c2df4adb8bca 0x27362f989cc95bf 0x147a2e1c5eb0b85 0x17bc38244cb8996))) (q (q (w 0x1c1619482108a3f 0x26724c8c3271321 0x5940c84325864a 0x26762f784b48323) (w 0x20324a4c3271291 0x1294095480d894e 0x2b8619487fe8257 0x25da2a2c5dd0a89)) (q (w 0xccc4e24ae38be2 0x1a06250868095cb 0x282a501c5eb1405 0x2450d4a0b830e) (w 0x2b9e29c89bc9437 0x273256dc5b315b5 0x17dc37c44a18942 0x147e0ab851e8df3))))))))) (q (q (q (q (q (q (q (q (w 0x15124e6c5f515c1 0x15cc47d45458ba2 0x15bc3224ae189d6 0x1ebc09e86b88c8b) (w 0x29363a68a4c95d3 0x46600180050231 0x170a575c39d156d 0x14d44c245c38626)) (q (w 0x2bb61ce8a16930b 0x139e01484e70a15 0x2bbe26884d30aa9 0x2bc63c883630f95) (w 0x2bce0c0859f0351 0x1a9a53ec36314f9 0x13cc26e4af5829a 0x1f2c27987d689bb))) (q (q (w 0x145402c81e895ef 0xf6c3c141e98a2e 0x20c3164af98cda 0xea42994afb810a) (w 0x3450f4afd8a2e 0x2c0640787a695ff 0x1c005800d001d 0xe842fd4b038f7e)) (q (w 0x19ca582c0030743 0x15e43d04b019602 0x76410e4b078f3a 0xece1d980629613) (w 0x2c2e2ac83c30a29 0x156a586c0af05ed 0x16244ec492d925a 0x1eec2bc87c2961f)))) (q (q (q (w 0x15e45244b118f7e 0x2c006800f1076 0x3a588cb11000e 0x340b94b13816a) (w 0x2c5626780070016 0xf3a58bc2610d3d 0x1cf2488c0851222 0x230436b4b198af2)) (q (w 0x14241c1889e9637 0x45453082f6913f 0x269604289a494c3 0x23ea58ec1e314a5) (w 0x45c17e4b1f834a 0x166c2ca8b1a9643 0x26e61d189b89637 0xbf458b831905f1))) (q (q (w 0x2c9603e82229647 0x23ea55ecabd0961 0x294428b8a990b3e 0x294642886c303c6) (w 0x281254cc04f0c59 0x1941de838f0b3e 0x177c1ed81e30ff6 0x18540cc859b0bc2)) (q (w 0x91436a88510d86 0x2d457d4a05910a 0x214436181e30ff6 0x18540cc8a050d92) (w 0x2ac436a4a05910a 0x16ac2d688c109e6 0xacc42886c30baa 0x1b4c36b828f0db2))))) (q (q (q (q (w 0x1b64225859b0b3e 0x1b2c1a3867f0b2a 0x1b0c0eb8a4b0b42 0x2ac630a888510a2) (w 0x221442888650d85 0x2ac655882a70386 0x299c16c8a691109 0x1b0c30a85951562)) (q (w 0x88a558c34710a2 0x2a5410e4b278342 0x2cae05782fc9653 0x185452dc26914b5) (w 0xbd2596c8510d86 0x6844424b2f84d2 0xbf430a81170c5a 0x2cc659688510d86))) (q (q (w 0x221254cc01f1531 0x2cc41588a990446 0xbf459686151562 0x1b6a54cc8510d86) (w 0x240c3fd4ab195ba 0x1b2453e865c9663 0x1b2c0328afb0486 0x1684111821d0da6)) (q (w 0x66459486d50b3e 0x177c368831b162e 0x18541308b2d0bc2 0x178642886c31532) (w 0x178417689210b91 0x185454c82611652 0x2c5a176c8510d86 0x1b44176819914a2)))) (q (q (q (w 0x214436186151532 0x7f428b42ed910a 0x281432e45e195fa 0x294458b89cf0486) (w 0xbe459686150da2 0x221417688510d86 0x78c44242ed9532 0xbb617688510d86)) (q (w 0x1b4a450c44b1141 0xd8c3644a058a6a 0x29f61ce897c94a3 0x2c5254cc5b3158d) (w 0xbda57dca6714d2 0x129c33f4b29862e 0xd944614b2d8d1a 0x11f41af8b2d1667))) (q (q (w 0x246437a847f0d22 0x170a596c6f50d22 0x12a433f4b358af2 0x2d2596cb2d0d16) (w 0x1c0b74b3783ae 0x1c3764b39801a 0x2cee3c3800d0016 0x2cf63c481930e59)) (q (w 0x22aa173c85105cd 0xff41af48ab8b6e 0x35c064868c967f 0x2d0e2f784b29683) (w 0x2c0068007107d 0x24564288914968b 0x2d0434180cb0e5d 0x4fc0a1866c9683)))))) (q (q (q (q (q (w 0x2d163d28b44968f 0x2c00680070c75 0x345244b498f66 0x1cf40c987c89493) (w 0x2d361fb855a9697 0x26025a7c4a90781 0x1dc1e0498190a2 0xa7a5a8c53d06c6)) (q (w 0x4144d44b5381ae 0x2d5e42882e496ab 0x1fe226dc55f09b5 0x774538455f84a6) (w 0x2d661b18b4e94e3 0xd025adc19311ad 0x74a5aec2bb0282 0x214417182e5008e))) (q (q (w 0x374070816e83a7 0x2d8603b878296bf 0x2d8e29f80771129 0xbb25b2c0690fe9) (w 0xcd41764b678656 0x2dae42885e296d3 0x2d5a5b6c48d0d55 0x1f6c3b34b6f820a)) (q (w 0x70c1274b719262 0x1a4c0a086d2849f 0xd8c29d83be96e7 0xf160c283c496eb) (w 0x89409a8abb0eb9 0xdf41bd855b0976 0x17ac3ae4b778726 0xfe45bb835e96f3)))) (q (q (q (w 0x1a43654b778f2e 0x2df658385a896f7 0x7525bfc1e313f5 0x7561078213008a) (w 0xbda5c0c1cf041d 0x5d40cb4b8384ca 0x96c48a801503a6 0x42c4174175911a)) (q (w 0x2e1608582f683a7 0x16d43ce8b071161 0x20455948b18f42 0x218e0f38862970f) (w 0x87a5c4c07f1149 0x1e44494b8b83ca 0x2e36041821e9127 0x2e3e04281a10441))) (q (q (w 0x267a5c8c39d1325 0x299c16c499f80f6 0x222c2f142d994d2 0x23762c788dc9727) (w 0x2aea5cac1090bf1 0xe744cb4b97844a 0x2e6e29a89809733 0x257246ac8d50f39)) (q (w 0xc1c428879f10a6 0xd025cec75d0292 0xc1c2f58b9f90a2 0x2e8e5ae868c9743) (w 0x1e5c23188db0975 0xfcc4d58ba310a2 0x214c3ae872f10a2 0x17ac2da88511726))))) (q (q (q (q (w 0x2e6c3cd875d060e 0x19ac0a2881c91b7 0x236c426839d156e 0x1b2c3ae8b9d0f26) (w 0x214c2ae88b50b2e 0x1cbc42888d50b1e 0x7343ae83070b6a 0x9141208610903b)) (q (w 0x236e2da8b6a91ab 0x20743a34b938bd6 0x2e6e428840c903b 0xfcc4be835516ed) (w 0x149c1ca851896ef 0x149c1cc8518974b 0x1e4c1ce8b76974f 0x222c3cd8ba5103e))) (q (q (w 0x157445a85970a6a 0x156c042850a96ef 0x1304112821d043e 0x1b2c206879307e6) (w 0x2ad442885eb060e 0x2ad642885b50bd6 0x2adc33582390981 0x1e6c5c9884d073a)) (q (w 0x2ddc2068793156a 0x21442cb858f10a6 0x1b2c3ae83070bd6 0x23ec513888a956b) (w 0x62c302864296ef 0x223417288b1002a 0x214437787710ff2 0x96c18385b50b76)))) (q (q (q (w 0x1d743cf88530f3a 0x187c0ba46058e5e 0x33c02386030c32 0x223417182e5002a) (w 0x1dc412d88510536 0x5d618385b50dde 0x4a6446812905c9 0x12ea30cc39d1099)) (q (w 0x5d43ae461f87ea 0x5d6397879d0d96 0x2ddc26b85910c09 0x146c30c85e28c0b) (w 0x17ac2da885111f6 0x164442981749163 0x2ad430288b109ae 0x5d6365875d0406))) (q (q (w 0x12ec302c49107f5 0x214a458c49508c6 0x17ac1a04ab58b1e 0x19ac45886aa96ef) (w 0x96c42881289727 0x20740ba412996d6 0x2e4c3c941758e8e 0x4d40a481450276)) (q (w 0x20760a0868d0f2e 0x11ea5c9c2bd1741 0x1941104ba5821a 0x236642888d89753) (w 0x23725d5c1cd05cd 0xde42ad4bad90a2 0x2e8e5d1872e975f 0x2b4a2fcc0d30bf1))))))) (q (q (q (q (q (q (w 0x1d72569c5b510a2 0x13ec53f4bad975a 0x5d424687a089f7 0x163c4368bac9763) (w 0x2eb605e80e690db 0x214446885f1120d 0x1d1c112855d0eba 0xc144364bb38e5e)) (q (w 0x13d4492486d8d56 0x1e5c5dbc525176b 0x1e6c436875c9773 0x84285486d9772) (w 0x2eee29285589773 0x2ec40ba886d0f41 0x178a436cbb30e8e 0x2144096885105c2))) (q (q (w 0x2ece2fa83449763 0x2d044288bb11745 0x2b662fb8ad89747 0x2daa20fc41f0afd) (w 0x14042d8457f8b6e 0x16dc1724bb185aa 0x214456886ca85cb 0x1cbc3ce825b0b6e)) (q (w 0x1e72568c75d060a 0x1cbc3a3825b10da 0x2d565aa86aa90db 0x91427f86330c21) (w 0x1e6c424846b0482 0x17d415988530f26 0x894419833d0bee 0xcf63ae88510f2e)))) (q (q (q (w 0x1e72319c4810de9 0xd04429858f05ca 0xb96082875d10a2 0x123c5dec4ff14f5) (w 0x1e4c3cf879b1092 0xb942fb85f10bea 0x1e5c24686ab067a 0x2db2172c6cb0eba)) (q (w 0x1d74172833d860a 0x1a342468b5485cb 0x2144436863305ca 0x5d43d0872f0e8e) (w 0x1d74365881d0d96 0xb9642888aa82eb 0xf2a247c5b70fed 0x24fa30dc7e10c36))) (q (q (w 0x16dc3ce486d8bda 0x16dc2c7879c9157 0x2db629e85e296ab 0x14f44644bbf90a2) (w 0x2e745df88ca9783 0x16d438a86f50f26 0x1b2c3d0875d0bd6 0x214c40e8340973b)) (q (w 0x1d7418385eb10a2 0x2f0438a4bc38d96 0x58425d4bc18b4a 0x1e6c3358405178b) (w 0x2e8c116822b08d6 0x1d7440e85eb1576 0x1e845e18bc10d96 0x5d43a38b9d0e2a))))) (q (q (q (q (w 0x2f1e40e8aba9747 0x2d3427f84f714f9 0x8ac3cd866b080a 0x21345e38225045a) (w 0x1b2c5ce8bc31746 0x1e840ba87150e8e 0xc1c5bb4b9d8eba 0x5c0b584de96ef)) (q (w 0x26bc309860901b2 0xa7c48a825504b2 0x5e42881930536 0x3662ac889d1335) (w 0xa6a12ac47d07f1 0x2144171418f831e 0x63e15f818e84b3 0x17e2304c1071729))) (q (q (w 0x115c41a45f9819e 0x266e22b84ba913b 0x12ec5cac49508ad 0x2e6e2fb8b9a9747) (w 0x214428f8017067d 0x214c5cd853d0bee 0x1e4c37787950f3e 0x2efa00bc72f0eba)) (q (w 0x2d543c985f70dea 0x5d438a8747002e 0x103436540178eba 0x1e4c2fb874710a2) (w 0x2e6e102833e881b 0x10363ae88530819 0x62c2b4841f0ad5 0x17fc30386130c9a)))) (q (q (q (w 0xa6a20fc2b9056a 0xb8c0e7841f1736 0x1e542c7879d04b6 0x1cbc3a388510dde) (w 0x2e742dd81750e2a 0x2d542d287930bee 0x1d743a38017081a 0x73e0c987f8802f)) (q (w 0xb8e23289490d19 0x1d1c3ae833d002d 0x15ec2b44017973a 0x62e32081770316) (w 0xcf62fc82b70bfd 0x1036039806f0c05 0x1e6c33584051775 0xcfc112822d0456))) (q (q (w 0x1d7442985f110a2 0x1c545ce80170f3e 0x1b2a19fc74702ea 0x125c355441f9682) (w 0x1d7419f83050ad3 0xcfe00b8b9d0e8e 0x243206cc42301b1 0x149448485cd097a)) (q (w 0xbfc42882e9039a 0x15ee1f9855a8ad7 0x1e04426853f16d5 0x1e5c0ae88450c0f) (w 0x2d0450985e28c27 0xc1435586130d1a 0x96c36588510252 0x4142b441298e5e)))))) (q (q (q (q (q (w 0x15a42b582e50ad3 0x1b2c09485f50f36 0x1aaa094c72f04b6 0x181c422815d15a2) (w 0xce4172456b8f2e 0xaec34685690ad6 0x2f042c7879d0252 0x1c5439787470d96)) (q (w 0xcfc00b8b9d02ea 0x233419f40178eba 0x5e3a380170b6e 0x15450b41298b36) (w 0x2daa0bac51b1206 0xc1c56e43398bee 0x4a43ce879f0e8e 0x4a600b85950f42))) (q (q (w 0x7f60f981fd0a31 0x184219fc3fd155d 0x1d722b4c24b0492 0x149436e41298252) (w 0x167c490888b0ad7 0xa2c2e64607802e 0x274c469428f851e 0xa5c3a388510c0e)) (q (w 0x5c3c985f70dea 0x181e094875d0f36 0x167c469848f0f31 0x1bd414b874710a2) (w 0x1d7400b87930bee 0x100c485448f8c0e 0x13e4201855a8c0f 0x190630384988c27)))) (q (q (q (w 0x123a326c8510fed 0xd7a094c1290902 0xfe45d1448f8a06 0x207436546dd8922) (w 0x243602981fc903b 0x3d240ec81d0eb9 0xaf41a04949870a 0x284e15e86a293a7)) (q (w 0x241a314c62904bd 0x78413f4aaf8456 0x2b46263873a84ff 0xc8a5aac1131645) (w 0x2e6e17b82fd03ea 0x10ca5cec3d10135 0x6e25dfc349069a 0x1940c682070442))) (q (q (w 0x29c3144bc1844a 0x214546462982d2 0x1b542cb8a04951b 0x2f0e04188a8940b) (w 0x1cfa3f3c3630fcd 0x283417e4bc7898e 0x2c92506c1e305f2 0x1dc5724b2583c6)) (q (w 0x2f2e04282229793 0xf25e6c06515c9 0xf5c33a403d8716 0x1e2253cca790cd2) (w 0x25425e7c53f0a7a 0x92c2ad4bd18576 0xd7a5e9c3f70a02 0x219c39c4bd580c2))))) (q (q (q (q (w 0x2b5e56b86c097af 0x1c9647387250d05 0x239e47389330d0d 0x10ac5a080cd0cfd) (w 0x29060ee8a409267 0x1ca259cc00b1671 0x3e25ecc6c5098e 0x24125edc03505aa)) (q (w 0x92c34f49058a7a 0x149433a4bdd8492 0x1ffe15e87fe97bf 0x1ca2524c7bb1491) (w 0x1e2a5f0ca4715ca 0x1fca5f1c53f0a72 0x2f8436247f387a2 0x2f961168a4697c3))) (q (q (w 0x1b625f3c5b30f39 0x1d725f4c6c113a6 0x2b925f5c7930bee 0xd8c45d4bed946a) (w 0x2fbe08284c69177 0x1b6a5f8cac70da5 0x13242d34bf39576 0x73438244c9899a)) (q (w 0x17dc1958344899b 0x76c17c4bf58292 0x74e08781d297ef 0x2fe60058b171651) (w 0x2fee08b81150dd9 0x3ca5fec5b70f19 0x64c5b14bff8182 0x300e5a58b629803)))) (q (q (q (w 0x1ffa4d0c2cf1341 0x9a45c247ff8be2 0x43c085883e970b 0x5440ac865a980b) (w 0xaf422385ac980f 0xc545254c098bee 0xc543084c0b8632 0x284e50986b6981b)) (q (w 0x303e39682bd0f1d 0x1c2e38582bd1605 0x18fa608c3290685 0x304e0058007001a) (w 0x1a9a60ac1510d51 0x16dc3a04c17827a 0x306e2da87409833 0x2ce260ec10f1079))) (q (q (w 0xd8c3294c1f83e6 0x4144b14c21888e 0x1d1403b86c29847 0x309e2db86d6984b) (w 0x1bc2614c13d12c9 0x1f52615ca4d0b6a 0x1d4a616c5b70b6a 0x30b661687570b66)) (q (w 0x5e2617c8b90a35 0x50c3434c318746 0x55c33f4c338292 0xc7c5274c358292) (w 0x50c09e867c986f 0x19fc0a6869c9873 0x1edc609414d9872 0x30e61b187c49827)))))))) (q (q (q (q (q (q (q (w 0x51e0a381550cfd 0x51c32e81430cb1 0x5561ce89de828f 0x2c120f4c52503d1) (w 0x109c2c54c3b9206 0x1f4456d87cc987b 0x16842ca879e987f 0x310e0f3851a9883)) (q (w 0x26e2622c8ab0e8d 0x16cc3784c47945a 0x237e46f847a9893 0x192a625c5b30f41) (w 0x11243cd4c4d8732 0x8041d944498d2a 0xece1018b708403 0xba2499c2971265))) (q (q (w 0x12945ba42e990a2 0x128e2518c2896e3 0x26a2586c0b11619 0x12945a849a98666) (w 0x2d461938b5c894b 0x1f9a3f2c3290fc9 0x2462347e78a76 0x225e577889696bb)) (q (w 0x2ef2587c185161d 0x56c4584b7586aa 0x2abe1948aae9163 0x2d92482c3311209) (w 0x14ec45d4b65828a 0x1ffe19887fe9177 0x16aa40bcaef102d 0x14fc1084bbd8bde)))) (q (q (q (w 0x313e2f285a89853 0x852483c327120d 0x12a451b4c518662 0x314e23b82f8946f) (w 0x7c25f4c2ed17d1 0x16cc4c141f18992 0x260e1ab8ac48993 0x2232562c33316a5)) (q (w 0xcc40c7488d90a2 0x2d4e5ae8c2c831f 0x1512557c5f1155d 0x214456c45458bae) (w 0x241e2f8890695b3 0x28da06ccaef01b1 0xd446264c55866a 0x315e0298a2e989b))) (q (q (w 0x1b4a0fbc1f71671 0x16dc3314a5194a2 0x16dc3424c598cee 0x15fa62ec69718b7) (w 0x27042384c5f8a7a 0x2bcc15844718976 0x4dc35949c1850a 0xf6c5b84af38daa)) (q (w 0x1dc2036c06d18c3 0x7fc57e4c63977e 0x319e0cc886498cb 0x1d22634c26902e1) (w 0x1e2a635c747088e 0x1f763ee87c50a76 0x31b63d3853b0f05 0x19ca637c53b0f21))))) (q (q (q (q (w 0x2c12638c06b0a76 0x19343aa4c738106 0x111c3d0464d8f92 0x2bcc34a4c758f5e) (w 0x31de2d987d095e7 0x31e63e985b30fad 0x31ee28c82170795 0x1f2a63ec0c718a9)) (q (w 0x14d43a74c6f98de 0x14d43d34c7f8ea2 0x111c5a24c818f52 0x1b0a641c6111606) (w 0x16dc5244c27984e 0x16dc3a74a4d949a 0x1eaa643c7c7190b 0x1d42644c7490b6e))) (q (q (w 0x32363e68c8b8b6e 0x1ea2580c5351601 0x323e3e7879b088e 0x1f4c648c5b70ea9) (w 0x111c4558c6a9927 0x1d52455cc891926 0x75c59c4c6b98d6 0x1f3c29a87c8992b)) (q (w 0x2e2e03c8b8a992f 0x27325a9cb530bc5 0x30d43624c99858e 0x203c3324c339866) (w 0x6a60df81a89937 0x32763b689d10ed1 0x2f961078be50429 0x32763b28c9d0ecd)))) (q (q (q (w 0x172264fc2ed0656 0x7fc05a4ca183c6 0x32965b387409947 0x14d431d4ca790a2) (w 0x2d9c3b34ca98c7e 0x327c5b38a5c9957 0x18ec4e8883a993f 0x52436a49d18c7a)) (q (w 0x45448782f6995b 0x1f8c5a989d104d2 0x6e464e822d0b42 0x2c6c4da4b53993e) (w 0x32745a981490da6 0x2c6e64f87e3187e 0x2d4e0f088fd0b91 0x78c5134c3f91f6))) (q (q (w 0x274408a8ca0993b 0x274658d88fb187e 0x145c57e8ca30c7d 0x2c6c4e88b5303c6) (w 0x16cc63a49d191f6 0x2c6e14b85a111a6 0x178c29a85a10f31 0x2c6e25584471636)) (q (w 0x2c6c5a9c5a1191d 0x166c2558c9f13a2 0x2c6e31087dc93a3 0x329c61688fb0bc6) (w 0x168409449d193a2 0x166c4e84c3f888e 0xbe418d8bf893a3 0x1a1a650c117193f)))))) (q (q (q (q (q (w 0x327a4bccc3312f2 0x20c5e185fb00ae 0x2ca452c4ca38eb6 0x328a657c11505fa) (w 0x1d7441e899903c2 0x1d8c06380e301b6 0x66465049998eca 0x326a650c1e10ec6)) (q (w 0x784650822300f2 0xac40cc8cae9937 0x266464d883d04d2 0x2e1441e4999868e) (w 0x25e25c2c31d04fe 0x4f417649799332 0x2e143538a5d12f2 0x32944e8888516ce))) (q (q (w 0x14624bcccab10a2 0x76c5fc47f18fe2 0x29742584999993e 0x9a42278170970b) (w 0x1a9c5fcc31d05ee 0x307264dc6c5027a 0x1b1409e86a70216 0x27445c28c9b183b)) (q (w 0x21561b28854970b 0xbe2266c4cd05f9 0x6e4116890f03ce 0x5ba64dc979170a) (w 0x327e17c82f704d2 0x2e141168c9b121e 0x45c64dc9790372 0x1940e68ae69943)))) (q (q (q (w 0x1bb41ce85fb0a36 0x4540b985a1076e 0x6e45c28c9b1942 0x45456043b792f2) (w 0xedc2238c9b022e 0x27445fc869c876f 0x2e141db814902a2 0x2b9e087869c9583)) (q (w 0x2b9c34e810b0c59 0xedc0a881491582 0x16845ae43b7970a 0x2e744d64ac18b36) (w 0x246c1ce878b0116 0x122403183431262 0xac4490897b0352 0x147c34a82cf01b6))) (q (q (w 0xbfc18e831b1672 0x327c17e8b29191e 0x2b0431f82690b42 0x27444bc81b90956) (w 0x6a61db87b70ece 0x45c28fc1150c7d 0x1d9c65683b70352 0x2ff43a241a9876e)) (q (w 0x24c661f84b0876f 0x123435341a98352 0x26b6362813d12f7 0x5440a4848d0d39) (w 0x27440d489ad935a 0x2b0601b84988353 0x2b9e05e815b01e5 0x5ec0be859b1499))))) (q (q (q (q (w 0x166c3b44b5d82f2 0x305c3624b858b6e 0xe861d087dc973b 0x145c0cc84d31331) (w 0x9ac47d81e11662 0x1d02135c1e105fa 0x166c6134b31970a 0x7960f28968970b)) (q (w 0x6a44e8826b1261 0x2fe64bc85e284d7 0xe8602785a10741 0x88c0c687170a35) (w 0x154027805709e6 0xe860d4826b0742 0x4444e7887d0a45 0x45c1d0874f0eca))) (q (q (w 0x6a4004826b00aa 0x78c13482fc84d7 0x285c0408b008743 0x1ecc3ee84ab073a) (w 0x15241a245238a6a 0x30fc2914549896a 0x6a45fc8ca90742 0x5bc17e452384d6)) (q (w 0x21f65ae871782e2 0x20462c83e51361 0x1d124d8c39d0bf6 0x219c1db4b018b6e) (w 0x111c2cd89b19362 0x21f42d083a10252 0x148e13581a90a46 0x9ac08a8ca90bc5)))) (q (q (q (w 0x256a43ec52312f2 0x25e43fb8765187e 0x15242f1487d90fa 0x146c1ce8bfa8a93) (w 0x20bc22381e310ce 0x256e2d08b5d02e6 0x30fc2cd85a11361 0x148c43e895b022a)) (q (w 0x1a720d4c1a904d6 0x2e74135c1510292 0x21f60a4862c8a47 0x256e3ad81490d91) (w 0x25e63b281490da5 0x231607b88c501e5 0x148c60e810b10f9 0x21f643e883c9363))) (q (q (w 0x2e760888b5d821a 0x6a64e889ad0351 0x12c24d6c0370131 0x32b40d484ab16a6) (w 0x1b620d4c1a90ece 0x14d43b585e30656 0x27460d487cf0f92 0x1ada5a9c37906e9)) (q (w 0x166c6234bf9891a 0x2e2c3914bfd8012 0x89411c822d0cf2 0x1f5c24686b715b2) (w 0x1dac5fe87550b6a 0x305e1ce85fa97fb 0xbfc1d089610e45 0x2ff400785db193e))))))) (q (q (q (q (q (q (w 0x6a43e7876b13a2 0xe74340878e8e47 0x1c8c649841908f6 0x6a43e78bfd001e) (w 0x45c391c5a113a2 0x19360d487cf0c9a 0x19344e8c115001d 0x2aaa326c7230352)) (q (w 0x1d5442887c90a6a 0x6a43b587cf0c9a 0x45408b800e8c9b 0x324a391c7230352) (w 0x6a432687230b36 0x1c8e0a486d88c9b 0x6a60d4876b0c9a 0x27f2326c3630f19))) (q (q (w 0x22dc4e04aab80f2 0x78c0b882fc9383 0x19343e34bfd8742 0x24240fa8b0e8c9b) (w 0x66410e41e983d2 0x14a45054c1d848a 0x28be0048a2e9417 0x1c6c64f405980b2)) (q (w 0xe846238bfc8e37 0x1c3c4428b6c987f 0x1c3e3b285a1187e 0x16664f805905f1) (w 0x16842238b6d0f31 0x1c3c2588b670372 0x2ff40f189688e1f 0x1c3e47d870f12d3)))) (q (q (q (w 0x1da25b6c5cb1769 0x1d125dac74118be 0xb9a623c74f0a76 0x1c3c4984c59860a) (w 0x317e532875a8e1f 0xc8a387c59b0e1d 0x7d405c89c10242 0x2af2090c26905fa)) (q (w 0x168438b812101b6 0x1c3c61689b9193e 0x16cc32641218956 0x10b41b089f915e2) (w 0x1c5e5f387a08c9b 0x168438b84470c99 0x145424e84d30afa 0x48420584730842))) (q (q (w 0x6a438783510956 0x1c3c616896911f6 0x894266412191f6 0x1e5c3c0807716da) (w 0x12c42238a5d1586 0x26e41ce805912e2 0x175c23d89090b42 0x6e40d4812111f6)) (q (w 0x209a326c70f0bb6 0x23ec0d4864d08e6 0x23ec0d481e90242 0x22ac25841218242) (w 0x12ac09085a1187e 0x24d41c641218e1e 0x166c090464d8a06 0x1c3e47683c68243))))) (q (q (q (q (w 0x20ec41e831310bd 0x44c08a86490c7a 0x24c447d812111fa 0x15c02785fa90bf) (w 0x149423b85149263 0x6a447d885f126b 0x26c2090c59b0242 0x267a42fc523021e)) (q (w 0x2b74415496987ee 0x168416d805905fe 0xc74558482b8ed2 0x168436b805905fe) (w 0x166291882b0292 0x25e2415c48d0ed9 0x16444281b9176a 0x15fc36149718242))) (q (q (w 0x25c44d8c1490dae 0x6e44bc853d00b2 0x2e742cd8121110a 0x1d8a02cc1210a46) (w 0x2cfa4b8c6d10292 0x12c243809d006e 0x91c555805d00f2 0x148c4b88bfd0097)) (q (w 0x16461984ab100e 0x2aae0d48121026a 0x2aca415cadb1055 0x1d6c0408ab187ee) (w 0x20ae3b4882b0a76 0x201c2918ca71362 0x2aac0d480590956 0x285a4d8c12112f2)))) (q (q (q (w 0x26c443b839d0102 0x329c4bc882b0292 0x201c29189711556 0x48402c81a90956) (w 0x106413680b89057 0x21f406d80bd1056 0x16409a81a90096 0x148c25588071866)) (q (w 0x148c5ce812112e2 0xa2c15840598242 0x48618382e68173 0xe744cb84810c41) (w 0x9b642686f51242 0x1e1a415c4811081 0x19fa4cbc6d10952 0x1e224d8c6d51932))) (q (q (w 0x1a2a50bc6d30952 0x12a43c54aab8282 0x70c64a4abd8daa 0x264a561c2210446) (w 0x9b2578c6f51086 0x12a43c8426d8b42 0x129c3164b3f8db6 0x129c3694b6d905e)) (q (w 0x129c36a4b9d8f32 0x18cc3104bb58f36 0x18ce426859b11f6 0x1bd423d847d0835) (w 0x18ce2d0863297cf 0x30fe36b84a90f19 0xe7c4b3859b17cd 0x1bd41f9826d16da)))))) (q (q (q (q (q (w 0x18642904be78c66 0x323e37a83f3105a 0x21c1bb809314f5 0xfcc1368c171186) (w 0x11f45f3800910e6 0x2f9e37a8633191e 0x146c1bb821714f5 0x248430c8c171186)) (q (w 0xfcc136847d17ce 0x9b643986330dea 0x9b230cc2250e09 0x134c2a9426d8b42) (w 0x9b4426463389a2 0xdf41ba426d8b42 0x9b62cf826c97cf 0x1b0a60bc22b1821))) (q (q (w 0x1cb23a3c747094e 0x12a613686c10952 0x12a4647c2bd045d 0x24fe49f8abc992b) (w 0x1cba64dc0c91119 0x129e13686c1094e 0x23ea650c39f145d 0x323c2534ca38b22)) (q (w 0x107e499841e894f 0x3254499c593110d 0x17642e98438991f 0x2cfc2bc85d3117a) (w 0x285c49f86f50902 0x30fc2e985790b3a 0x1bd46478481167e 0x2ccc1af44399266)))) (q (q (q (w 0x1bd423e847f0c66 0x10e426288410872 0x10e637a847f0902 0x10e2499c4f31319) (w 0x271c59644398b32 0x11cc1d1843f16be 0x2b7c28e864b0a2e 0x221c50b857909e6)) (q (w 0xde426285930b3a 0x2cfc1fc835f157a 0x174c4cb8c3f0952 0x11f423f84810bb2) (w 0xfe637a8439096e 0xfe41f984c51081 0x10e437a847f0902 0x10e625383f98b32))) (q (q (w 0x246413689f30b45 0x11fc439835f109a 0x9b61fc86f508fa 0x24c253c217010d) (w 0x2acc578896b0a36 0xd7c48c8b75073a 0x115c491891f08fa 0x21cc426847f04da)) (q (w 0x247c31086f507f2 0x1bd4426848104da 0x129c28d426d87f2 0x1304117445792d6) (w 0x259c5b689e10e8e 0x24c22b857108f6 0x12044258817044a 0x2bc455988890872))))) (q (q (q (q (w 0x11fc1af88c306fa 0xe74290892308fa 0x213448c826d0b2e 0x8be37a83f910e6) (w 0x8bc5da89331081 0x165c5ce88c306c2 0x120423f85dd1112 0xfe442688731232)) (q (w 0x9b42c7826d0dea 0x1ce40e787c4845f 0x9b6472855a839f 0x26404f81fb00c5) (w 0x73e0e7871e87f3 0x282221cc7250689 0x1edc1af445783c2 0x12a6066888c894f))) (q (q (w 0x31225bc37311fd 0x148607a80fb051a 0x174e342814b0d49 0x1ca22ecc22f0bc5) (w 0x241c3aa45dd91ce 0x51409d865a8bc7 0x1c7e4b1867a8deb 0x51c3478b470d99)) (q (w 0x1d1e15e881e828f 0x1f5a425c95b0f05 0x213655d873f120e 0x1a9c34381370d89) (w 0x19f60a0867c90e7 0x12c2443c22f1301 0x8bc4db44b1845e 0x23961178a629113)))) (q (q (q (w 0x1af2491cb970ab1 0x14ec3b246bd8756 0xebc4a249338eb6 0x8bc5b543ab8756) (w 0x179c2f58766927f 0x256e34086cc8bcf 0x19f2259c22f0965 0x10045e2467d8276)) (q (w 0x1ab409d86cc92d7 0x4b24c0c5230ebe 0x91c309412d845e 0x2f406e80f48c27) (w 0xce61178338931b 0x2e7a4cbc52509e9 0x1e443e49b7860a 0x17cc2fb8766938f))) (q (q (w 0x298e60a875a942f 0x1db2400c8010ecd 0x21ae43587d70be2 0x19f433f814b0d39) (w 0x4ec3b6467d90e6 0xca44b048738d72 0x25b6117896c92c3 0x4ba4f1c1a513c5)) (q (w 0x28d4382412f845e 0x25b64b68662957b 0x1db256fc0ff025d 0x294a2f3c5e71486) (w 0x290e1a0822505fe 0x1ce2578cb3d1021 0x26a2596c7c50326 0x1dc09749a9845e)))))))))) (q (q (q (q (q (q (w 0x25ce11789729667 0x53e34e814f0cb9 0x1e0a521ca430689 0x1c8c3d64a6394c6) (w 0x23a647487308e47 0x249259fc9630cc1 0x1bd40a7462f8c5e 0x4c61178130829f)) (q (w 0x12d2216c22f0859 0x8bc09944b5845e 0x12be11784ae8267 0x10ca218c22f0861) (w 0x8bc2174433845e 0xef611783bc885f 0xf021dfc22f077d 0x8bc3fa43c1845e))) (q (q (w 0x1fd6117887a8deb 0x2b6a407c22f101d 0x8bc4b2487b845e 0x15fe117857e92cb) (w 0x26720dcc22f0371 0x8bc5a1499d845e 0x132611784c895b7 0x2f0246dc22f11b5)) (q (w 0x8bc5df4b43845e 0x2d7e1178b64968f 0x1fda4b7c22f12dd 0x8bc63147f7845e) (w 0x166117805896cb 0x15220d4c22f0351 0x7c111422f845e 0x152613482ab02e2)))) (q (q (q (w 0x1da2593c01f164d 0x2dae24087d50bd6 0x29225b6c7bb126d 0x4140974b9d8386) (w 0x2d0420f86c0973f 0x2de65bc87a0883f 0x2ed639f85eb0e51 0x2efe3e585eb0ec9)) (q (w 0x1f0e3e185eb0ec5 0x228a5e0c0cd0861 0x17ac3ad48a38326 0x17ac3624bc58f22) (w 0x163c5b54c158db6 0x30fe1b1843296d7 0x19ea631c0c70261 0x641c64c8f8bd6))) (q (q (w 0xe3c1de4c958046 0x30fe2058c3e994b 0x10c2653c0210355 0x11842d84cab86c6) (w 0x8745dc821e88c3 0x2dee5bd866a9773 0x1ad2656c0c90de9 0x8e44144caf9162)) (q (w 0x32ce03b86f49963 0x1bd265ac0650261 0x2aec3ea4cb780ca 0x32ee2cf873a9973) (w 0x1e3265ec8a70d69 0x36425d4cbf92c6 0x330e433878c9983 0x12ca662c163012d))))) (q (q (q (q (w 0x2b6435a4cc787a2 0x332611c867695b3 0x1b5a0f9c1f31739 0x6cc50c4b9d8292) (w 0x8440518047002a 0x9f4098812f0426 0x1dc00ac3450686 0x6ce1e884ae8147)) (q (w 0x1762257c33f0131 0x30c2574a198a72 0x14fc2ec40ef81de 0x2e765ce8768895f) (w 0x332e07a846d0141 0x221e3a988870fa9 0x32be36b813b195d 0x1eaa666c5370bb1))) (q (q (w 0x1da43dd8b9d195e 0x19dc0a286d6973b 0x1b5a5cec769173a 0x1da45ce86970282) (w 0x32be4e687cc973b 0x175c1168b9d0145 0x1dec37f85cf0bb6 0xc4c4b04ccf8f72)) (q (w 0x334e116801499a3 0x1d9a4f6c38113d9 0x6843fd4cd598c2 0xacc2ea881499af) (w 0xd84154802a99b3 0x1d6c480803f0862 0x3fc08a812b107a 0x91c332813f116e)))) (q (q (q (w 0x3364111822103c2 0x18540c082cd0ed6 0x21443a088850eca 0x1b141a386870196) (w 0x21443a087631586 0xb34561403f910a 0x1d8c01f844b0ed6 0x185444288510e82)) (q (w 0x5c201fc3470d0e 0x2caa095cbcb0106 0x167c53242a984d2 0x299652c8b54859b) (w 0x1a1a561cc5f0861 0x112c2184b2b827e 0x9a415482b099b3 0x6645e58bc3107a))) (q (q (w 0x21443a08615110a 0x315e62b822299b7 0x19941edc3db077d 0x90c3b3875b059a) (w 0x319c60e8cdb00ca 0x1d042ef81e30ff6 0x1854442819910a2 0x88a166c6150b42)) (q (w 0xaac58b821d121a 0x2c843a0490d83c2 0x45c3a04b2190a2 0x7fc40c4c6790a2) (w 0x2664591871b1422 0x2c8458b800318ce 0x1d8c30a888503c2 0x20664288741059a)))))) (q (q (q (q (w 0x1f41208cd50cc9 0x2964111821d00ca 0x9a458b81710eba 0x1d8c15885a104c2) (w 0x21443a08819059a 0x1854442859f0eca 0x296608a83a0859b 0x206416681a1107a)) (q (w 0x185444288510e82 0x317c66c876a859b 0x37c343859f0b2a 0x16843ae8a59107a) (w 0xed440c82cd018e 0x185444288510e82 0xaa4593883c859b 0x2214428874103c6))) (q (q (w 0x1643b54a598c2a 0x20c15782229643 0x21443a08a5903c2 0xb343ad8615110a) (w 0x5c41568bca855f 0x4540b642ad84d2 0xac417e81a114b3 0x2064166875b055a)) (q (w 0x21443a08885055e 0x21443a081e30c2a 0x15ec40a42ad910a 0x45445b8a4f038e) (w 0x112c1e282b30baa 0xd1c34385950ed6 0x16843ae803f042e 0x1d0444282ad054e)))) (q (q (q (w 0x18542cf876510a2 0x112c36280cb1586 0xd1c34385950ed6 0x18542cf85a10eba) (w 0x1643af42af855a 0x167c2ea8005055e 0x18542ca82d90ed6 0x1d0444282ad068e)) (q (w 0x21456142af90a2 0xfc22582af107a 0xa9c3ae876b0196 0x1b142cf85a10b2a) (w 0xd1c3438615110a 0x1d8c532403f855a 0x13c15282fc854f 0xab4442803f03c2))) (w 0xabe42887410c2a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(10,1427397433564093841278444504224915328027844622),(11,117660227911766),(30,1049431081818857606),(31,9261547583),(37,596756014164352414424990097547),(44,74961887142613322904313953),(54,4169428079254035619857),(81,1427397433564357515080079265389242974428463135),(90,103366643761299),(92,6973693518111768363158),(95,64383048328715367900954771),(108,132505715474608),(119,40047618158598491807209221849269518476),(140,102265051635847),(144,4612235493320014774298),(148,14362820694),(149,62568515887658852229988495),(150,279240771163602966),(151,279240771163602958),(152,279240771163570190),(153,279240221072211982),(163,123155504037921),(166,85772108308513),(167,85771571175457),(170,1017927327722881162),(181,23757471843),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,1026944973747601547),(187,14905419600110310195234),(188,92918531571846),(189,95117554827398),(190,99515601338502),(197,67128488540726146973396103713404551202),(199,544965794837422121),(200,2089335797133173826439968242941962),(202,11031603344631304355874),(203,10847144907794660253702),(206,1040428282691272873),(211,1035927981531660455),(212,74962256289190918019350625),(213,1035927981128999046),(214,1035927981531652230),(217,114907555831896),(220,11677450286),(224,128104850071694),(231,594280738807008908822534692914),(233,7896048723000072126550),(234,737845511161783546451987890214),(242,15168037003),(244,76473708765689471380701358),(248,21270163250965454503833656164096737346),(249,8929057396574412693618),(251,1067478468093370536),(254,13557440685),(256,130302598029450),(279,2596450520792732915868402887098400),(285,2271877479334687806636249575604240),(295,1080965627274182828),(296,1080963428250878096),(298,132506453811409),(300,549472143847866410),(303,11289920815357093109778),(309,85768417058849),(310,596757224307512972147276840992),(312,1089973376620331187),(313,1089971177462849682),(314,1089973376486105234),(317,37178785752499914044407826),(319,846779546028187787),(324,1103514961828012178),(327,139104060121269),(329,16443654333),(330,74054676273597726984421512),(339,56524034386059043083100224),(340,842273747041968275),(342,12348555327),(343,9597091903),(369,41376846295525801232900555212300148784),(370,517946946456313882),(371,549472143847800858),(372,549471593488007194),(374,516126),(381,9335119957225003892890),(402,562985691509047338),(406,1139547611097038878),(407,391845605254864921),(412,549499634188820539),(414,164713282278461703394526902259402869497866),(415,1085492868750647441),(424,16175087821),(443,1049465171377447046),(451,119309226336310),(456,181424519471114),(457,1085491219147604166),(464,842273747377537171),(468,15168282794),(469,9150670554529273585864),(470,1067478470241165512),(473,131951059410991),(475,1089984372004577358),(477,508960089509019718),(478,495439944778072078),(479,495439944778039310),(480,495439394686681102),(493,4169459600052776476686),(499,1013426478417297472),(501,1026937277300465809),(508,515044717463179285298995609736),(509,1026944424327389329),(515,72846488503903778604712080),(518,122406174417886809864421391),(522,133605092835482),(527,117659959230487),(534,48384350765126),(535,48384350765078),(536,48384350666774),(537,47834259308566),(540,614073271218727776875710906400),(541,16645005501),(548,8855401009271242760281),(551,103366643654795),(553,1026944424662982860),(555,69520134529876093897367686),(560,75264635367613705234423992),(561,1026944424662892697),(562,1121521666105114777),(566,15302598865),(568,74961702814824861019668632),(583,8892380107599735521449),(588,139103523373213),(589,132506990485703),(591,436896997308817433),(592,549501283456376894),(593,436881601528569878),(594,3800421135787424604191),(595,1080980472493310064),(596,4243142982560129671193),(599,576527827814826031),(600,70375254458400),(601,70375254392864),(602,576514084523606048),(603,127007485706375),(607,136355079839911),(608,562985691509096496),(610,1859799),(611,391843406298734618),(612,563013182924111934),(613,2535581007851665260734022372622370),(614,463043377573797680209449050126),(621,37178786009237532424593446),(622,36574175502955780592230438),(626,8597119600884155211944),(627,128106460790951),(630,109413622153383),(634,132506990485680),(637,1139543212379472041),(643,1117024664621465768),(644,1080992019110232232),(645,1049465169229701254),(646,1117024664621293736),(655,8855279413732316332144),(656,534854175943384603354314457224),(657,10469777441),(661,16980394189),(665,1135039063399170220),(672,14905473675745324285998),(674,37783396492999086425514072),(676,56524034381555443589898378),(687,806210858115325990),(691,4612235524110098907218),(692,8892294512816187121750),(693,139104396001487),(701,1085495068646301872),(702,15302459549),(703,70376462598203),(708,136355885498548),(709,1135041812513849524),(710,134702725243050),(732,1751968433023369274),(737,563017031415767069),(740,9298240001317547622554),(745,6862891440529069260833),(748,70376932360254),(750,1116992773347082297),(752,1135039062660751530),(753,74960263297668294092652576),(755,16913399937),(764,117570471175457090184601610),(765,8486466158039661658246),(766,14499438098204019736582),(767,14315123789751604543522),(768,14094540954),(769,14942159955973048975366),(770,1026944424125636753),(771,1085497268072161425),(772,117570471193471488694116358),(773,932325396946477102),(774,14647165183078376472610),(775,1783493630414962746),(776,963869287847886934),(777,1085494517279613073),(778,1491007),(780,6530642833789474390030),(781,8855446075510126411918),(782,247603725590029681966163705866),(783,1013428677307007121),(784,138554573078735),(786,3186995),(787,14315123807345938333762),(788,282270278373146871828672757766),(790,80273610948638),(791,16980181180),(792,3252579),(793,16175112400),(794,14942313105852063088706),(795,15052993570294320398402),(797,1035908187906162790),(798,1089951383434608754),(799,1080944184179867760),(800,76473450484245344258597009),(802,136355885252787),(803,1089975025887764626),(804,702641815480746012),(805,138554573078730),(806,4888595568657767060404891605606545),(807,508960089509019662),(808,3579024168757156331537),(809,396364600662482975),(810,463919145969926223),(811,103366643826845),(815,125358889853128),(830,10470228001),(832,62128917176352),(847,1026919683100868776),(848,1139547611097333961),(862,16174915760),(863,136904500322521),(878,9187564041576979366045),(880,819735405792378934),(882,837749804301860922),(884,1049464071731683532),(886,927821796849270862),(888,1135006073687965820),(890,292751570045681678),(892,4612122903329330561056),(894,396364601467789343),(896,391843957598208031),(898,4058576456583313965070),(900,131955220668446),(901,74960116241692341310070841),(902,8929066404872709161106),(903,8892357580805170086086),(907,1135040161366630486),(908,9298240001318688735419),(909,6936818045462168944774),(910,6309281903255759478798),(911,623965305704486133936987299866),(913,1117015860943790113),(914,1116992773347090489),(931,37783396411907901363773471),(993,16913309825),(1004,252231819058208793),(1005,95667176218673),(1006,131956832059503),(1007,1085463728604979342),(1008,113813011112078),(1009,131956831797359),(1010,4722659247634904252433),(1011,3800470679781707800623),(1012,9150621011629736509529),(1013,113813212225681),(1014,1026940026482163865),(1015,12215238719),(1016,1139521768949891226),(1017,941305654340493343),(1018,563013182722416702),(1019,576527830096863294),(1020,544971292731129894),(1021,102816082608270),(1022,33249260347934903160397866),(1023,4464621008333423632416),(1024,1080949679992578107),(1025,94012136865822),(1026,9335169527061367193780),(1027,15033565217),(1028,1094477525801844870),(1029,1013423728900579470),(1030,8295720949409932432608761187778570),(1031,508960090112655377),(1032,34156212980577554080808998),(1033,4464621033075656671270),(1035,72846340956976084891861126),(1037,139104596893867),(1038,14362001441),(1039,4612122903329330626591),(1040,8322285632),(1041,139104396050640),(1042,1085497268139466959),(1043,139104396001482),(1044,4722659249833994616863),(1045,1080988170484048076),(1046,1085491219751624864),(1047,963850593868234838),(1048,55314591967526261657600136),(1049,4722659249834732945440),(1050,1085491219751575712),(1051,15033442334),(1052,16913268865),(1053,1134987379708313724),(1054,80273610948672),(1055,1008886590141939808),(1056,1135039062660997324),(1057,1026944424327389391),(1058,9335079445721024561305),(1059,1040449725382910154),(1060,139103523578056),(1061,123159127375905),(1062,76171477040473068213239840),(1063,1094477526070542490),(1064,516155),(1065,1117010367546572857),(1066,9335079440223802351815),(1067,9150593984536427307062),(1068,4169243410226689130510),(1069,1117015865104793657),(1070,1089995918286594247),(1071,842258351462817825),(1072,68916704763853643288092819),(1073,12617998475),(1074,102816149790886),(1075,508960090113040416),(1076,1139547611097538788),(1077,16913465473),(1078,544999334170386488),(1079,16644833409),(1080,102816284008602),(1081,1134992876326101023),(1082,1040432130981970062),(1083,126457662529566),(1084,1134992872366907451),(1085,563016481593212990),(1086,657601420891791393),(1087,8929061886975671803965),(1088,132506319446221),(1089,113261375512640),(1090,1425471),(1091,9298248986521670393966),(1092,119305602342944),(1093,1035945575864721494),(1094,517946396499173398),(1095,116560246309013),(1096,103915594293390),(1097,842269899086766219),(1098,4058499894839288782862),(1099,9150670557827942449320),(1100,1035930179346415643),(1101,846779546565255338),(1102,75264524628598617919791264),(1103,8855486620551492485288),(1104,4612231017210057261081),(1105,31133049881313591041581081),(1106,1040445877024571527),(1107,4611978786491785805853),(1108,96218677321870),(1109,74962330049162661013184601),(1110,1035929631336022183),(1111,68916704763853643288092822),(1112,1026944420635943057),(1113,968387732895285383),(1114,7651246166),(1115,102816753819802),(1116,6309281903255692296206),(1117,3837386685927263756335),(1118,1049409090042626104),(1119,8892375592454631850127),(1120,1135043453391888414),(1121,13960339654),(1122,455612715245090992391564951686),(1123,136354944974934),(1124,8053899350),(1125,16710942806),(1126,16711041110),(1127,136355750281302),(1128,8053997654),(1129,7651115062),(1130,8892294512816187367510),(1131,4464503913093844484121),(1132,53199193063047703353057306),(1133,70377133686843),(1134,4929155427035017602070642225020960),(1135,9298167931629888307354),(1136,6530723898583773839392),(1137,6973445756352803045408),(1138,576514083919233041),(1139,136349642858551),(1140,1008906376451637281),(1141,4722911482202070376473),(1142,1085492868750647503),(1143,1135032464853033114),(1144,38689795484596856615600145),(1145,33249260347934903093248014),(1146,837769594638655542),(1147,8744333220418295898227),(1148,118211057238167),(1149,16242229475),(1150,15167873163),(1151,13893157006),(1152,1085481323139809415),(1153,15167774859),(1154,463901001410535438),(1155,544971292731113504),(1156,139104396001450),(1157,1085497268072218825),(1158,564557181948514960797456326795),(1159,6973445756352802979872),(1160,932356185352691847),(1161,102816149790862),(1162,517946396499173414),(1163,66524279136286),(1164,125359426773199),(1165,139103389171901),(1166,4501523521823851372599),(1167,2040035),(1168,1859767),(1169,72846488431801645016768544),(1170,16980410568),(1171,118211057508499),(1172,9335079440223466766478),(1173,14094557338),(1174,72845455270019982231797816),(1175,7416487435123968778406),(1176,8486466158036507517062),(1177,126457662529600),(1178,139104396001435),(1179,15302664392),(1180,1040449725315760270),(1181,125359426838728),(1182,702630265642000443),(1183,70376932360251),(1184,125358889861320),(1185,1085485721589465289),(1186,74962293209726508034818248),(1187,1026940026012426382),(1188,65289705903524282327285908),(1189,1135039062929432691),(1190,252231819058208790),(1191,4722659249284238778385),(1192,553978492321464352),(1193,433330398336668531378723717152),(1194,553996086319251481),(1195,6715263390866586460175),(1196,3210012709046534217745),(1197,1008868444239822878),(1198,4464404833902378024992),(1199,1022428728394137754),(1200,4722875425365692899360),(1201,2914864804417272758289),(1202,265729972281516054),(1203,114363102093451),(1204,132505043869835),(1205,1013428676904296593),(1206,460557220002388177728395755551),(1207,2914864804417272725521),(1208,15368724513),(1209,2914878315216154837009),(1210,7489887057315329925199),(1211,596758433233332586776451547168),(1212,126450683093025),(1213,16979066908),(1214,8486466158589753508040),(1215,8929070911221921120426),(1216,15033663521),(1217,1085491218744606873),(1218,544997684231815238),(1219,4612230989720588820512),(1220,1139543212178481356),(1221,4464621029227030503494),(1222,65289927079803932852248712),(1223,4464391319254533873686),(1224,4722659247085215547417),(1225,114363102478471),(1226,1040445877025063113),(1227,139104395796656),(1228,76472970648196653763477643),(1229,9187505493131415617696),(1230,544988887132012576),(1231,114363102011531),(1232,65288746528717261354746001),(1233,797232803033186448),(1234,1040445326933483655),(1235,819708462119526429),(1236,247715023881977881),(1237,1035945575999725773),(1238,62871558931738411075223692),(1239,117269494144196338226946082),(1240,72541157532047450380173342),(1241,9335137996365880893652),(1242,544999334170386520),(1243,4722659249284775673885),(1244,14094393483),(1245,4169428084752130891850),(1246,4169459592354651783182),(1247,53332220059673),(1248,467997858884264306003884032134),(1249,7637771781922016583734),(1250,3210012722241076453390),(1251,52895891710510119625957409),(1252,1026935627563204762),(1253,698105774689484831),(1254,508942495779250208),(1255,792729753094414482),(1256,9150427318911669158008),(1257,38690090632502035968614432),(1258,53199119357155448965939336),(1259,132506721845421),(1260,1139544862318100653),(1261,8486529213932808822986),(1262,123616834470152191827386402),(1263,1017924578943811722),(1264,133604220297363),(1265,1040428282691068039),(1266,9150634522432981614804),(1267,1094477525197996179),(1268,125359426699421),(1269,125359426838743),(1270,14564319433),(1271,122105197422654854925770786),(1272,851283146058317978),(1273,127007553347785),(1274,102816485294234),(1275,968388282986668167),(1276,1085481323207401670),(1277,139100771664029),(1278,1085463728873414798),(1279,927841586246377526),(1280,103366643802266),(1281,4611978784841914384401),(1282,133606769811486),(1283,132502896615566),(1284,8486322025257252274310),(1285,1117025214175502509),(1286,9298001282498743730330),(1287,896312544523829383),(1288,1135011021960126620),(1289,9150404801458388541468),(1290,98416425255046),(1291,16107184225),(1292,576527830096527407),(1293,8929066404873044705419),(1294,752135226322731030),(1295,788210208669253766),(1296,138554573168812),(1297,5030567475053275954190378481352736),(1298,65289410746611903719719060),(1299,15168299178),(1300,6530723931569323991072),(1301,75263159357832243644145800),(1302,133055269986450),(1303,1089988771125354635),(1304,8486511180284925698087),(1305,1121528814205796553),(1306,113259361722383),(1307,2914864812663677116438),(1308,34156212980569307139530766),(1309,1008923974476701785),(1310,927843788289327131),(1311,1080966175620202523),(1312,132506319282349),(1313,463042471469809844390505938976),(1314,927803650880184367),(1315,113253993013263),(1316,1089970077414260850),(1317,98967590600734),(1318,8929061900173704495227),(1319,98967590600768),(1320,1035941169831927838),(1321,846779546095444138),(1322,846779546095444141),(1323,846779546699489450),(1324,842264949942206598),(1325,102816619511955),(1326,100611824230464),(1327,842269899086971035),(1328,111063292403859),(1329,1008919576698273825),(1331,102816753819818),(1332,101716571013289),(1333,76473487157030168680571050),(1334,96218878623886),(1335,9335169526511208620205),(1336,139103389049005),(1337,139103388950701),(1338,842269349196808334),(1339,833262149740863630),(1340,1080977169931051089),(1341,8892375604000980631728),(1342,1035945575999725768),(1343,139104396050608),(1344,73146948904729977818398866),(1345,846779544618786955),(1346,963870387493060671),(1347,1139547611231781052),(1348,7600878270131204579382),(1349,124258371461295),(1350,1040445325188653191),(1351,792729753027223687),(1352,56523923687580200839815198),(1353,788223404620783751),(1354,1085466478122491934),(1355,6973711529211407450267),(1356,127001982623774),(1357,132506319184045),(1358,1085497268139139241),(1359,932325396946477086),(1360,15101132830),(1361,1085466478122246174),(1362,65289410570967669760229521),(1363,83568655515672),(1364,1139547610761617589),(1365,7600743148397011410975),(1366,139104597450940),(1367,4464404830053214715921),(1368,132505043869838),(1369,13960339598),(1370,1094492369409720377),(1371,1013423729169260689),(1372,138550948356126),(1373,562985691509030944),(1374,62264992867878327208501290),(1375,1121528814205788361),(1376,9335079408334005215369),(1378,391843957598109727),(1379,15503081502),(1380,117659958689855),(1381,134702725243055),(1382,8855364996965891448886),(1383,8412728725739174199456),(1384,73146727214986083770294298),(1385,562982392370028573),(1386,65288783476248604570755208),(1387,927841582420713487),(1388,73145767984299750646571056),(1389,66526963695648),(1390,68727597850684),(1391,698092029250625550),(1392,15235178663),(1393,596758433233301061579059953696),(1394,391843406298734606),(1395,55616380669045303061651592),(1396,9298167905236373741599),(1397,123708951093393),(1398,125358218363022),(1399,16175112368),(1400,38219483505839014103009332179616784426),(1401,1080949682677350433),(1402,702614872478982169),(1403,9298276032309361516649),(1404,8265069165717538734161),(1405,8375664084311025746090),(1406,1135039062660710570),(1407,564555066033151200969620537478),(1408,927843786075037774),(1409,1116991675178483832),(1410,1035945575932084363),(1411,9298249001915302977622),(1412,96768768712870),(1413,8892393617298770231439),(1414,103366643605651),(1415,9335169527061702738093),(1416,76171477310752275358351477),(1417,74960337634145321691955320),(1418,124806650757288),(1419,8412557571359201657000),(1420,9150404784419448447030),(1421,1135039062929588335),(1422,103366643810479),(1423,1089995916138832007),(1424,74961887142613322904117312),(1426,842269348726972551),(1427,824254950485975175),(1428,1139513522210095258),(1429,684582329947250705),(1430,8855473083357954695207),(1431,846779546565165203),(1432,102266863312960),(1433,2914864812663677116442),(1434,4612235524110098636829),(1435,846779546028318867),(1436,1026919682631098536),(1437,927840490828922958),(1438,8486430115490425069607),(1439,450653698544249363225538453530),(1440,963870386016215063),(1441,34088149114895),(1442,1008905284121591904),(1443,5839020054),(1444,1035926881885814886),(1445,9150620988537844391975),(1446,1085495067438088337),(1447,4058639521273291726862),(1448,4722659249834464370713),(1449,1035942827086372998),(1450,8412557571358597644445),(1451,549472143847866394),(1452,33249260460538089728892942),(1453,36573806464468972835561497),(1454,5792975772962337333281),(1455,292759816382890001),(1456,8265069139324829949967),(1457,355810761995763743),(1458,14361845782),(1459,532543),(1460,516143),(1461,136904298209394),(1462,133056008093810),(1463,4501275802401721540637),(1464,463918595744325646),(1465,1035911484024561697),(1466,9187564041576979701936),(1467,4611978786491987329056),(1468,138552827453526),(1469,963849490866233359),(1470,623994927707701334441653354552),(1471,139100771704989),(1472,33247747701406211737231398),(1473,846779546430816403),(1474,102266863312926),(1475,114363102257297),(1476,1040445877024596103),(1477,96768768483467),(1478,932341891634380939),(1479,932345739992227975),(1480,13960339591),(1481,4612230989720387510304),(1482,1121521666642092189),(1483,797205857883873312),(1484,132506252337287),(1485,9298001285247925452954),(1486,16241279009),(1487,2287661995112265916430),(1488,562985691509096480),(1489,9187505493131415257245),(1490,115462278193299),(1491,16174915754),(1492,96768768655375),(1493,770182610516664346),(1494,64684246671374755394920582),(1495,1085495067035623600),(1496,9187577559522083152025),(1497,4169256928722756698144),(1498,138550679969846),(1499,139104396017840),(1500,8597218666330316988586),(1501,139104395854000),(1502,544999333096521784),(1503,138553901195366),(1504,396364600662482969),(1505,932341341543014539),(1506,138552290582606),(1507,76169041809058652980764698),(1508,3210089283435748392991),(1509,932341341542989959),(1510,644062579161038879),(1511,126457662529583),(1512,4538191809097368862745),(1513,1121528812259319953),(1514,8412670170694258139277),(1515,72542264228618128427761696),(1516,819702965232467994),(1517,75263602025642968384438417),(1518,8892357563211104788625),(1519,1139541007517220880),(1520,7600878261333567856672),(1521,131955220668463),(1522,62263849169744107881709606),(1523,1049465170840576134),(1524,74960116007446329566691358),(1525,123159664664662),(1526,62264992764290038153609247),(1527,3209999211442194341917),(1528,7651246110),(1529,9297451779564207603742),(1530,436884901741330463),(1531,846779545893945483),(1532,139104864895004),(1533,927844337978490958),(1534,6899906538516784431238),(1535,55617266144289887205113992),(1536,3800385093794521276447),(1537,614087779435331775747003375647),(1538,8264983604474263158880),(1539,702640713217089569),(1540,4464580493531110973495),(1541,851283145185796126),(1542,64684505060910222651138134),(1543,9150512902143969075257),(1544,4722659249833994739744),(1545,1080962878159519856),(1546,16912490526),(1547,4722659249833927507985),(1548,102262836715584),(1549,102262970998848),(1550,1085468127255675049),(1551,1026919682966642856),(1552,36573806509518714615291935),(1553,23878572599384038466363409),(1554,927843781712404495),(1555,133053390217246),(1556,2914864813214439653390),(1557,9297996781647895527547),(1558,138554706968699),(1559,68311761788262374055395342),(1560,111611772813446),(1561,10201341985),(1562,83569393803297),(1563,9334903776195881705536),(1564,8855473044873370263623),(1565,1035952173472145547),(1566,138554908754100),(1567,950316152063123478),(1568,12281905238),(1569,124258371461259),(1570,1089988770051088470),(1571,1035941176476033082),(1572,9297969755651815989363),(1573,1135024762096869462),(1574,16913285325),(1575,563016481660272696),(1576,4058531420036948869134),(1577,111613048217770),(1578,355810211233259542),(1579,599227663445343942683814674571),(1580,4501298320399321505818),(1581,837753101829955608),(1582,1089973374606598168),(1583,1035945575864393792),(1584,4169428079254035374094),(1585,680077630741143566),(1586,9298240007367478976682),(1588,842273747645841542),(1589,9150593984536695742522),(1590,1035951073422860384),(1591,1135033563760001135),(1592,8486150853280932290575),(1593,1035945575932354699),(1594,9298167937122211668057),(1595,1135039055748030576),(1596,1135043461780562040),(1597,8707800065326412341423),(1598,680086977596620831),(1599,1080990366889271354),(1600,1080990369439408224),(1601,74961665921321318558793817),(1602,1035930177131929702),(1603,1089997566144110694),(1604,1089994267609227360),(1605,1080966173405634672),(1606,1090003063702249584),(1607,1134986279592140816),(1608,1116994970424639603),(1609,1117025760978100344),(1610,8560262142083443318919),(1611,1117024664419237999),(1612,4464621008332886638617),(1613,4243016880121228550169),(1614,124258707005615),(1615,6936818045460759527558),(1616,1089988771460898955),(1617,16712089827),(1618,914291202865094670),(1619,1035927981128999055),(1620,8855473063568490938479),(1621,463919145969901590),(1622,2398324445156013711374),(1623,73148867037286541061120032),(1624,38689795484595755224915985),(1625,2914878323462559227926),(1626,644048833722179606),(1627,644050482989621270),(1628,76171255373299409037426720),(1629,133056410042422),(1630,599210131733288488112186916896),(1631,599225242899971096030614863889),(1632,1085491219214500000),(1633,73147612658715919842476064),(1634,554650336091982184703358763144),(1635,114907555831840),(1636,8928872712701510950961),(1637,4624825192889087474409777593942152),(1638,576527830096666686),(1639,599200157689443801897040732191),(1640,38690238422629056153649181),(1641,1427401518614721491674462352088683126687260686),(1643,842273747377438855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554597,get4 s2554597 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554597 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6c1518a110435 0x45c153899905fa 0x29dc00186150ec6 0xfc0f08a67055e) (w 0x21443a082ad110a 0xa8e0298a2e807f 0xa9e28b85290b91 0x21aa156c32d0db1)) (q (w 0xabe41c87c30d7e 0x6040e18c3d08c1 0x24c10b89a2859b 0xb661ce8ab30a36) (w 0x164447d857b059a 0x21ac5b5855d0f86 0x179c157882d07e6 0x13fc49b43479072))) (q (q (w 0x21ac2f387c3068e 0x35c60a43479072 0x1d042f58756878b 0x164461f8bbe8b93) (w 0x2ed41e28347178a 0xf165bc886b0b2a 0xf1423d80ff05d1 0x23ec2e7851b039a)) (q (w 0x2ed42e4825b0b22 0x20e45b5855d0b2a 0x13b41c643c590d6 0x30522e4c1ab003a) (w 0x17540dc819316c6 0x8944358591177e 0x1fec28883c48bd7 0x2ed42e485eb0446)))) (q (q (q (w 0x28cc5ba8595059a 0xd1c5e2893709fe 0x2dac2ae87c30b22 0x21ac2f382af1072) (w 0x32540498088859b 0x24dc48184ff16ea 0x12ec2c888fb059a 0x179c5b5855d0f86)) (q (w 0xd1c157883910d6 0xabe64786648127 0xd1c5e285d1077d 0x21aa166c09307a2) (w 0xb341b18bbf0b22 0xd1c5e28b7900d6 0x179c0498405055e 0x2bfa049cc151072))) (q (q (w 0x281c157c00b000e 0xd1e2ea896e859b 0x24e43585930125 0xefe52785f71689) (w 0x285c3d485f50ebd 0x60c0c383be878b 0x120443743bf8312 0xb4c59c45c98126)) (q (w 0xfcc1df45d585aa 0x299c4bf45e78c66 0x1afe12d87008bd7 0x1f0e39885f70e51) (w 0xf1604984810789 0x20564928525157d 0x24c2e483c50bce 0x1a8635089248bcf))))) (q (q (q (q (w 0x179c3ad85f70f05 0x177639285dc8bcf 0xba2392c3610781 0x35c1a3481984b6) (w 0x20e641a8848868f 0x19b633685f70cc9 0x1a82435c4ff0ab5 0xf142e48481077e)) (q (w 0xd1c5f546a18126 0x17242ca85930f86 0x1a84201866d106e 0x12141df898106be) (w 0xf142408489091a 0x5043af43478126 0x945d643bf9866 0x164c0e580fd01f6))) (q (q (w 0x165412582d5006a 0x12042f343c58a02 0x4ba049c093068e 0x24c2ec434780d2) (w 0x179e31988148b93 0x331a336cb67007d 0x24c1f983f7100e 0x1a843d289248d43)) (q (w 0x179c350c3f307de 0x1f0e1f789248bcf 0x20562808a9d0b61 0xf4441bc0930965) (w 0x1fbe3f781b890df 0x22165e78a9b0e25 0x24924ccc24114a9 0xc9c2ec4a078f0e)))) (q (q (q (w 0x179c2ca872d0eb6 0x13fc2d84a118126 0x205459d8925051e 0x29fa40ac5250f0e) (w 0x161c59d8501048a 0x1c4c48f8885102a 0x16442f38a11179e 0x1c4c59e820e902b)) (q (w 0x16dc112874503c6 0x281c3c681cd132e 0x1cb4193858f1212 0x165448f85d70eb6) (w 0x179e40a85910bce 0x7340f18af10e25 0x1e2c3ad85950a2e 0x1d142eb85db0bce))) (q (q (w 0x20562c7878d0b6e 0xbe4442c4770a35 0x26460a08990940f 0x1e342db8a070e89) (w 0x205640a85cb0b1e 0x8b410785951679 0x20540e681e30e26 0x163c3c685b70e8a)) (q (w 0x176c2f3878b0eb6 0x83e2c8891f0bae 0x1fea389c1e31485 0x303c3ad48158046) (w 0x284611c8906940f 0x172250bc13b0d51 0x99c58f4a2f8cda 0x5140974a43964a)))))) (q (q (q (q (q (w 0x29961fb855894ab 0x184253bc59b1569 0x8740ce84e313ae 0x27a4ebc1e311aa) (w 0x2e0a54ec07d005a 0x1e020e9c82f03a6 0x260c4f444af895e 0xc406f8830957f)) (q (w 0x20c608981288063 0x2b0e3cd85690141 0x1e6a578c065025d 0xc646064aff8ffe) (w 0x2c8e3cb88b0963f 0x3d25a2c113002d 0x1b2c30a881d18c6 0xcfc57f4b6780ca))) (q (q (w 0x28438a879f15ff 0x17403c82d50386 0x1e5c073817901f6 0x30c3ae872f103a) (w 0x56c01a8b67017a 0x2841c68bd496d7 0x70c0e3879f15fe 0x8c38a80fb05aa)) (q (w 0x30c5b5807d003e 0x1cbc40e879716ce 0x2bfe3ae803502b6 0xff603083fd0141) (w 0x1e7c429846d1259 0x56c3cb83fd08ca 0x2bfc2208093006a 0x2d9e0f1819c925b)))) (q (q (q (w 0x1e645b38cd30e29 0x1bbc3ca85ad09e6 0x207411785d70ee2 0x184232879f10a6) (w 0x2c8c3c986150f2e 0x19400b875d0126 0x1e6c3658aff0882 0x1fcc050492d925a)) (q (w 0x2c8c3c9815b125a 0x2bfc220875d006a 0x14e400a492d8d96 0x90c12587150f36) (w 0x1e54032892d044a 0x185440e87710dde 0x24b6365875d0126 0x26403084651445))) (q (q (w 0x20743cb84b507a2 0x2c8c3c9815b0c2a 0x24b43ae8093006a 0x163c5404aff844a) (w 0x25844e682ff10a6 0x1d740498017103a 0x2bfc07e80bd1503 0x56c12181c30e2a)) (q (w 0x2bfe5a280350302 0x2bfc3f9c7f3013d 0xd4591879302b6 0x2bfe49686cb0eba) (w 0x2bfc3cd85690fe5 0x604591879302b6 0x24b4365875d006a 0x70c663809e8ad3))))) (q (q (q (q (w 0x1e4c0ad881d01fa 0x24b404980351646 0xaa3f9c5690882 0x1840bc835f06f2) (w 0x70c0de809700ba 0x30c01a815b01e2 0x18437440f1817a 0x1c5204bc0970396)) (q (w 0x9404b82431502 0x1e6c07880fb01ce 0x6040ad8797067e 0x11044968b45006a) (w 0x1fcc05e80c30ad2 0xd7c013838c812f 0x17403080fb02f2 0x27c04c81c3038a))) (q (q (w 0x1fcc06180bd012e 0x1e5c49685690882 0x2b5204bc03502b6 0x1a043c040e79112) (w 0xcfc078c3eb0f36 0xd7c01b81798132 0x20bc0ed805b074e 0x17c09280c3017a)) (q (w 0x2c7c3c9881d0f2e 0x2c8c4188017012e 0x1740e9405b82b6 0x20c430880c1024a) (w 0x5c04b8b1f02b6 0x22dc308405b80b6 0x56c418812500be 0x39c00b8097163e)))) (q (q (q (w 0x1844515879f0bde 0x207409283b100be 0x5c04b8b1f0f26 0xb40ad8b231062) (w 0x3bc07840e780b6 0x304308805f0132 0x20743cb80e70186 0x56c59180970f26)) (q (w 0x5e2073c05b005a 0x30c060861100be 0x3be0ad881d0f2e 0x11943cf85ef1111) (w 0x3bc09280f50762 0x1e5c02d802d01ce 0x25c58f8793103a 0x56c5918831002e))) (q (q (w 0x185440e8c6280b7 0x39e02d80650d96 0x1104077c0930961 0x2074092808f01ea) (w 0x2c7c591879302b6 0x39c02d8017012e 0xf441eb8ac2811f 0xb403f87810966)) (q (w 0x207425940e7903a 0x39c541882e81e3 0x304308805f0126 0x16c5a2808f017a) (w 0x2c8c3c98097163e 0x31202dc01702b6 0xf94259408f8852 0x2d0c14f40978be6))))))) (q (q (q (q (q (q (w 0x5e640e8a2281cf 0x6f610f8ca70439 0x26420e9ca5f10e1 0x214c4e641db845a) (w 0xec640e89cc874f 0x10340bb830f12c1 0x33c09641778be6 0xae415a81770202)) (q (w 0x1a3402d86ab0762 0x1bbc3ca875d03b6 0x1cbc542881d0ee2 0x1c543658b7b0be6) (w 0x12ec23583a68203 0x1e0434683f502c2 0x2dec365807703b6 0x4043c980930eba))) (q (q (w 0x40638a872f103a 0x1cbc3ae822d1209 0x1762080c1010e2a 0x27cc1af41778b66) (w 0xec605b8272874f 0x1cbc40e87ff1191 0x406080875d0e2a 0x25aa1fac4810e2d)) (q (w 0x11ae424842988d2 0x8dc119827b0b51 0x163c3cf84f3068a 0x1e643ce881d014a) (w 0x14d42ec829b053e 0x165c53b82db0f32 0x24c00b872f0f3a 0x145a052c75d1592)))) (q (q (q (w 0xc5c629427b923e 0x1fec10f81bb0c22 0x5c0f1891f0a36 0x193c1fa87928ad3) (w 0x146c1c7856900ca 0x78c13d852d123e 0x24c08085370bb2 0x5c429855d1592)) (q (w 0x78c48f8a2687eb 0xfd43c080170202 0x14d446443f590a6 0x24c1fa87170bb2) (w 0x1cbc15e855d1592 0x2f2a052c0a50eba 0x207438943f5834a 0x24c564875d014a))) (q (q (w 0x1782052c0170202 0x78c10e8543123e 0x404052818d002e 0x172c23b8a00814b) (w 0x247c0f185170a36 0x29600b8101014a 0x1d7405288530e25 0x5c08080931592)) (q (w 0x16342e640a5903a 0x78c4844101862e 0xa3e14788048ad3 0x5a374c4650b61) (w 0x1fce052879b0ad2 0x1d72417c4d71191 0x89456488319446 0x13c44298c4e9093))))) (q (q (q (q (w 0x11dc43848898b4a 0x153c5298285116f 0x23260f185170a36 0x17942d2881d1091) (w 0x2224464855a9093 0x78c424819d0c22 0x2943cd80171536 0x894483875c9093)) (q (w 0x229a444c72f103a 0x169440e875d10a6 0x23260ae8abe914f 0x1e844178b071091) (w 0x16942d147f38fe6 0xb8c3c9482f8fe6 0x16342a684610b62 0x1e5c1d4851714ce))) (q (q (w 0x1e6c0f188d5044a 0x222c1de42e38f3e 0xf441e1838f0f02 0x87c2ad80650a36) (w 0x78c052879b1772 0x5c397875d05c6 0xb8e41787f3014a 0x74a2c6c8890f3d)) (q (w 0x16442c68a53050a 0x2943cd88fb13ae 0x74e00b82e303c6 0x89404983430eb9) (w 0x18444bf84fb05fe 0x2a1440e810114d6 0x149400b88fb03a6 0x265a080c0a50f36)))) (q (q (q (w 0x25dc492833f049a 0x2074308858710a6 0x1d740498a850f2e 0x1e6c29285cd084e) (w 0x164440242e3814a 0x243c47d81810a4a 0x8943ae8093103a 0x184418b82e28b1b)) (q (w 0x163427d42e3802e 0x1e6c0e98a8505c6 0x4040ee88fb014a 0xaf44ae4101802e) (w 0x1636557866a89f7 0x2ef451d805b80b6 0x74c38a881d0f26 0x2c1c3ae872f057a))) (q (q (w 0x19aa3f9c6ab0202 0x20be40e84050fca 0x1e6c41785c30fe5 0x1e840e98715014a) (w 0x1cbc15e80930e2e 0x170e0808b070eba 0x9b43f9c0931179 0x1e7c4298b070b86)) (q (w 0x1e6c0e98a85103a 0x1d740498101014a 0x12ba080c8fb0b22 0x9b60e98715150a) (w 0xfcc3c983d101e1 0x3c6052879b04da 0xcfc3c988e50cd5 0xe743c084850902)))))) (q (q (q (q (q (w 0x3c438b85250a2a 0x2943cd8797103a 0x71417140f18202 0x24245dd882303ba) (w 0x74c052879b0e2e 0x4062ec80170202 0x2aa41d7854d0dd1 0x2a14080426d8b0e)) (q (w 0x5e21d7c0f103a6 0x16443ae81d3150a 0x8941d7853d0f32 0x1c54052879b0ab6) (w 0x25da0bcc0f103a6 0x14945be43af903a 0x2a143ae8853075e 0x1e7c27880f103a6))) (q (q (w 0x2943cd817909ee 0x1e6429e810082f3 0x1c5454280f102f2 0x2c72078c09303a6) (w 0x3c4556858511aa 0x406052879b002e 0x24c078881d11b9 0x5e617f875d1592)) (q (w 0x207447141018202 0x25dc19f858c83a7 0x156a1d7c797103a 0xd143358225067e) (w 0x14bc1af8503155e 0x160c3cf8853075e 0x1e5c397881d0b02 0x24c07880a50f36)))) (q (q (q (w 0x40438a875d1592 0x1d740e98aac895f 0x2943cd80931592 0x3c430884af156a) (w 0x74c0c082e283a7 0x214c1d741018202 0x2a1c2c187150f3e 0xc6c29889d91332)) (q (w 0x2943cd872f0202 0x2b24049801701e2 0x229c3d040a58eba 0x1aaa080cac9014a) (w 0x1cbc40e810100b6 0x29c12f405b8eba 0x26bc312812d0fb2 0x1e545a089870872))) (q (q (w 0xb6c397881d0dde 0x1e8404980f10aba 0x1e7c5648017014a 0x1b2c34688530eba) (w 0x6e202dc79f00b6 0x5e400b805b163a 0x163c07840179592 0x1ff200bc01700b7)) (q (w 0x16c41840a58a7a 0x20745648017044a 0x308c35140178126 0x143c4be405b8cc2) (w 0x131448f84cf128a 0x110c2228636814f 0x15440e0850c81e3 0x12d2080c59109de))))) (q (q (q (q (w 0x14ec2ec41798126 0x97e1ec899c83a7 0xb8e1ef83e30c4d 0x18fa1d7c12f0da9) (w 0x68438d80b5022e 0xf7c0f0851e87bf 0xf8e0d0871b07bf 0xf8c18b831b1825)) (q (w 0xbbc57e43e38332 0x1edc58b892110e2 0x2a5a1f1c3e30332 0x145a21cc3e303ea) (w 0x7d421c884f11f6 0x7fe0d183e303fe 0xf8e0ff81a10e35 0x10e6085810f0c7d))) (q (q (w 0x6841f181ff07bd 0x166c2d08c5683ff 0xf7e0f0800903fe 0x87453481f91825) (w 0x295c15843e38516 0x1e2c3ee8b58888b 0x194042838f0daa 0x1f143fd81e30a36)) (q (w 0x5141a144af91f6 0x1684257879a89df 0x18fc0ff859b0b3e 0x11121efc3df04d2) (w 0x7fc1ef82b107c6 0x13c31f41ff83c6 0xf7e0ff8223164e 0x1d9c336813b0259)))) (q (q (q (w 0x68421c86b30daa 0x31c17e80ff07be 0x20a21efc1ff0552 0x24c3b386d5028a) (w 0x152403c82250cea 0xf7c1558223043a 0x15221efc1ff05fe 0xbe41558223009e)) (q (w 0x78c0ff83df05ea 0x1d5415e874083ff 0x187c214893a8557 0x1dac09d86b687bf) (w 0x1b5c5ce8ae487c7 0x10ec17b44398e76 0xc9221dc58f0ade 0x9140ce4445839a))) (q (q (w 0x13de2258bc0895f 0x12c2281c9890bcd 0x1204616450d888e 0x123456c87aa8a1f) (w 0x14be2ce879c8a3f 0x1f4a2a4ca2b1491 0x14ba2a8c2bd0b22 0x15441a2456f81ae)) (q (w 0xbb619982ec8aa3 0x1e720bac39d02e9 0x1f322c0c41715ca 0x1f1c47d85351212) (w 0xef629b83bc8b07 0x3e22c6c44710cd 0x56c55240338066 0x2eec0e288228b87)))))))) (q (q (q (q (q (q (q (w 0x2cc05680f8838b 0x119416a85930836 0xee1aa83530076 0x28a20dc39d0fc1) (w 0x28e2eb85db0b9e 0x78c10f81bb0ff5 0x157e2af873a8c23 0x2502312c4410b61)) (q (w 0x189e07980f70712 0x24607c809101ed 0x133207bc10b0249 0x8b42eb85db15be) (w 0x173c2b088ea899b 0x18de2e783448ac3 0x18da346c4470969 0x11b406c46378bb6))) (q (q (w 0x17d40a28cb08dd3 0x1c5619a81308ddf 0x87438bc2410d3d 0x176238dc261183a) (w 0xefc366472f8fc6 0x1a5a3cacc330d1e 0x1b123cbc69b0b66 0x1ea23ecc6d5045a)) (q (w 0x8b43b647fd8892 0x29143c548298fa2 0xe6e1cd8518905f 0x1e92418c0770da5) (w 0x2be43d4484992e2 0x78c28b485394f2 0x222e06586f49113 0x29a453c2ed0265)))) (q (q (q (w 0xe541f4870f09d2 0x29e1a983591102 0x24c245ec0031261 0x2d5a46ac05510ea) (w 0x19b42ec48dd947e 0x23ae4e681b891c7 0x1e3a487caab0d91 0xbbc52f492d9932)) (q (w 0x24ee0c28a6a9263 0x18f2247c48f14f5 0x22e43864941822e 0x201414a85cc92d7) (w 0x4544a0428f851e 0x25061aa8924852b 0x274a4b8c5cf182d 0x156a4bbc5db0b9e))) (q (q (w 0x11cc21f45018a02 0x67c16782b09333 0x176c4b149d781be 0x7de26981f692c7) (w 0x26024ecc4471779 0xc7432b49f3891a 0x1b1409c86648caf 0xefa511c14f0d4e)) (q (w 0xd5c5ba40e981d2 0x25862fa8960877f 0x2e7a052c3310149 0x14dc1ed4a3b90a2) (w 0x25061ae894087b7 0x162409c5351025 0x17d466840598bde 0xf7e0b083de8bdf))))) (q (q (q (q (w 0x2042522c1411959 0x2bbc37443298652 0x204631989448dd3 0x313219ac3350421) (w 0x17cc25a49458a56 0x23ce29e88f28be7 0x2c821d5c3530755 0x59c30e4a538126)) (q (w 0x76e2fa81da8c3b 0x29a01dc1830075 0x13c46a40a786b6 0x23560a289708beb) (w 0x2f922d6c5ed0b59 0xd54326497196d2 0xcce1998a368c9b 0x8ba1e2c15b0789))) (q (q (w 0x56c025422f8bee 0x5619580148097 0xd0a195c5f10bb1 0x169402c45f18126) (w 0xca629c832880b3 0x23ca2fbc5ed0fed 0xd6c1d548f38662 0x28de0a289728757)) (q (w 0x25c22fac0030be9 0x100c32649718a72 0x258e0a289628c9b 0xa9a52bc03f0b91) (w 0xb4c13642a783c6 0x29ae03b81b884db 0x15d253bcbc90f21 0x131c39e443b8876)))) (q (q (q (w 0xc6c18b8b1494f3 0x245e48b86c09503 0xcd2541c2251751 0x27da19ac22b00d2) (w 0xeb41e549f787d6 0x188c11e43ad8fc2 0x2944409423d8c1a 0x1b2c36c86d50da6)) (q (w 0x188e03b86da8c1b 0x204e3d785b50e91 0x1d520e3c1c705ad 0x2cca542c685058e) (w 0x1a043ad4a8781fe 0x140048088952f 0x2a960648c549537 0x1b62391c7230ed5))) (q (q (w 0xaac3934aa9922e 0x1d9c15e87ce8557 0x26c436c4aab8e72 0x2abe06e8ae69363) (w 0x2eca4c6c7ed1319 0x2ad6362866d1552 0x1a2a55fcb610d99 0x2ad2496c78b125a)) (q (w 0x2b0e36a8ab5845a 0x2b2636a80770f15 0x21e435283130ead 0x1c5e122871690f3) (w 0x2b563c7853b0f91 0x11ea095c12b0445 0x24644614a2d945a 0x73403288f295b3)))))) (q (q (q (q (q (w 0x2a2c28d83ad0372 0xd661ca83590a2a 0x7de28a81f70a35 0x2b9e3b385350ec9) (w 0x2be63e885350f95 0x1b4a57ecc390f15 0x317257fc73701ae 0x11042328431019a)) (q (w 0x1c9c2db873a960f 0x2c1e4a28b06962b 0xedc1b18b15123e 0x16542c98017073a) (w 0x293258fc591190e 0x2c860c48183030e 0x247c5908b071629 0x16542c9801706c6))) (q (q (w 0x276a583c591190e 0x2c8458f85930b22 0x276c58383b693b7 0x2c1e2468c2c93b7) (w 0x16dc35281510e81 0xeda58fcb07173a 0xe0c1be86811186 0xb4c4aa8c5c8707)) (q (w 0x2ab464683830b62 0x276c2c38b21124a 0x30b458f8593188a 0x179c1ce889e85a7) (w 0x6044ed8c2d076e 0x27741a143838b22 0x173c26c816b0c86 0x1da41b185d70bb6)))) (q (q (q (w 0x1362321c6ff0f72 0x3e406384330aca 0xe2c321849f18ba 0xd8c4348c8d0a12) (w 0xa2c2d884f10706 0x2c7c16982ff0522 0x9dc0c08b210bae 0x30b42ca8b150b0e)) (q (w 0x31142c88c8713b6 0x143c644428b8b26 0x30b2145c28b0523 0x145a169cb21124a) (w 0x293429685af1036 0xb4c27e850511f6 0x7da169c28b185a 0x164c6438c4512ea))) (q (q (w 0x32341db8591123e 0x30b414584811912 0xe0c65181548707 0xa2c52681df03b2) (w 0xe3c4dd829083b3 0x1da20efc39d076e 0x9ea148c7410b6e 0x30b4526852d03b2)) (q (w 0x16dc2e941d98516 0x3112145cb07173a 0x1204644859312aa 0xb5462e82910516) (w 0x14520eccc2d03b2 0x311461685c703be 0x164448f8593190e 0x323416981d90b62))))) (q (q (q (q (w 0x301c25941d993b6 0x26cc1e8833f1912 0x24941aa84ff1466 0x2c1c0ec85250522) (w 0x7662e78c2d1642 0xc820efc8f50e7d 0x16d4342428b891a 0xf5c3ad42918d36)) (q (w 0x91428042d38ece 0x7662c781d88643 0x10b437e8a8915fd 0xe0e2168a51085e) (w 0x18721dbc4f30b59 0x2d5c12c804703d6 0x19fc16386d88867 0x8fc1218a4a8967))) (q (q (w 0xbac53480f289b3 0x217c43880b10156 0xd4489807d1522 0x2c74366813509b2) (w 0x10a449b44fd89b2 0x13f4284c6d10a03 0x14b6241867c89fb 0x1e522b2c6051745)) (q (w 0x10a432f45ad8a5a 0x26022d7cab70c3e 0x13f22e3c5ad0a12 0x178227ec5ad0302) (w 0x136417a862d1486 0x2c7422780b5048e 0x302c16d82031006 0x3da227c5c709fa)))) (q (q (q (w 0x9459240f7817a 0x2d4533862d01e6 0x2b0416d82031006 0x304605827f0da2) (w 0x1f401689d48b9f 0x13645258b370c5a 0x302c227827f0b9e 0x4d42d684fd0b8e)) (q (w 0x12543028ace889f 0x136629a87b2892b 0xa3607d828d01e9 0x1a1c34a871311d5) (w 0xc143ad44fd8126 0x2cfc39645ad8d52 0x19822e3c12d01ae 0x522e7c729028a))) (q (q (w 0x24c1d98675028a 0x1d9c37d87b50ef2 0x1b5409d86b28ba7 0x187e06b87148c0b) (w 0x17fa321c90f0eb5 0xad415c89af1702 0xd7c476886a8cbf 0x17a62f485be8dfb)) (q (w 0x5ca0a5c14b0d59 0x23ec4c98571174a 0x31cc28c851b0a9e 0x27b41af47b3873a) (w 0x131428d48038846 0x2c2c10b81b89037 0x1940e6851111e6 0x21a644185d890bf))))))) (q (q (q (q (q (q (w 0x1d9c62f85250c0d 0x19941da864f0782 0x175c215809311ca 0x24cc04281b890d7) (w 0x227e3b2803f0a7a 0x23ae572859b0e51 0x16643ae86c500ca 0x243e51d86a691eb)) (q (w 0x24dc33e84690a41 0x4d43b1847d0906 0x10c42568b7088d3 0x317c2cd872901ae) (w 0x1d7c403807f0eb6 0x16643ae88f508d2 0x642cb87650d8a 0x660328005003e))) (q (q (w 0x1486027810d1079 0x306c47ac80910e1 0x641da8a570116 0x24ac3ad893312ab) (w 0x11ec029848d0eda 0x3c2290c0190a42 0x19541e984ad101a 0xfc032875b16e2)) (q (w 0x1b1437387590ec2 0x23aa078c75f0082 0x120c078807b100e 0x14842058419107a) (w 0x135c362801900ca 0x12b651d874081e3 0x11a4290c037126d 0x1a1c51d8a231302)))) (q (q (q (w 0x41409980c70196 0x1a9c3628763007e 0x2604280867c8267 0x1ca457284699446) (w 0x1440998741109e 0x1b143b180650012 0x148c435405181e2 0x295c3b68821124a)) (q (w 0x1d6c499838f12aa 0x20f420c892b08f6 0x643b1806500a2 0x3d2028c0f109ae) (w 0x19f423f84630a42 0x22425681351302 0x1a9c362876300ca 0x118c51289368267))) (q (q (w 0x260433e8ad908fe 0x4cc51d8763026a 0x45405480af0e82 0x1a9c028804f107a) (w 0x1b1400c806501e2 0x642cb87648033 0x642cc875c8033 0x64c29e84de8033)) (q (w 0xfc101886880a3 0x136c2d340a98126 0x14f42c9876b0126 0x1ca42ce87650326) (w 0x3c62cc87690b42 0x7341128a471851 0x13cc3b3890914fe 0x16cc3b680f109e2))))) (q (q (q (q (w 0x164c3b584c5007e 0x16643b4859d0eca 0xd643f640f18eb6 0xa6c15985dd0122) (w 0x94c50a80ab010e 0x1c3417e80050012 0x1d8c01f88f3039a 0x80c2cc8593098a)) (q (w 0x1ca42ce87650326 0xa82048c0650b42 0x74448a818f067a 0x96c479890503d6) (w 0x1d643b0803f0e82 0x4ce0c987690dce 0x240c045800512d5 0x80c262803f0122))) (q (q (w 0x19409981930a7a 0x1d942d087290d8a 0x16642c9876b0b3a 0x110423a843e8123) (w 0x22c0788023003e 0x24402782030152 0x20f403f8a228117 0x4bc02781150226)) (q (w 0x4cc04880ff0116 0x1dac2cc803f00ca 0x1d942d087290b26 0x1db2045c6c50b3a) (w 0x1d8c2d9839d1252 0x24c2ec85990ed2 0x16743b2853d007e 0x193c410408b8116)))) (q (q (q (w 0x1db426289090ece 0x14f401f838f1172 0x1da42d9875b0326 0x16743b28a470152) (w 0x166404585a10e52 0xfc0458a47185e 0x1d940c9853d098a 0xfe2d087290b3a)) (q (w 0xf2045c71d0a35 0x51436a403d8392 0x1b02048c7670cea 0x232459540a98b9e) (w 0x2322078c7630cca 0x5040a286590ce2 0x1fc47f40f181e2 0x1fc5584133907a))) (q (q (w 0x1d8c4928620831f 0xdcc1b4818f11f6 0x4ce2cd883d0266 0xd54576857d0231) (w 0x63e223899c8233 0x275c15882cb183d 0xba4343825301be 0x1b140e6876312b2)) (q (w 0x2f2c3a086650cda 0x20f404281a10442 0x1d8c07f8aec8393 0x74459881c883a3) (w 0x5520e4c83d010a 0x335a0e4c1c91242 0xd1c36241d1810a 0x28b407f81131446)))))) (q (q (q (q (q (w 0x7440dc839d0b36 0x724332883d0cda 0x52099c75d0266 0x1b5c33b81c980d2) (w 0x8ac0e4433d8ef6 0x4b406881908393 0x1bc185830f0652 0x2f7c3ed84cd0686)) (q (w 0x196c33985b30cf6 0x19bc333866b0cee 0xbc419a81b90126 0x23ec28a851b039a) (w 0x19b451780ff0372 0xe745168113029e 0x14f41a386728323 0x3fc33681b90322))) (q (q (w 0xe745168113029e 0x106c4158408829f 0x1b6c3e1808b00ca 0x1b4c115853d0fea) (w 0x134c0a7865d0dae 0x167c47d89450a2a 0x7440dc839d1326 0x53e2cd81330cda)) (q (w 0x145431084d31249 0x2acc20d88fb07ee 0x1fc2cd839d0b3e 0x53e0028003029e) (w 0x1e9a0c8c4470859 0x7463cc87c90d1a 0xbc634c81410db1 0x1ea219ac0931431)))) (q (q (q (w 0xd6619a86d50292 0x3d2204c2cb17fd 0x2641f580c30846 0x166c13a442380be) (w 0x30c1b4846e84eb 0x67c01889a10056 0x21242048423000e 0x1fc01685a11302)) (q (w 0x37c2ca8135100e 0x9d613a82b086d3 0x5e21b4c3690f29 0x32241b485951156) (w 0xf442cd850f0b42 0x16840a744239722 0x168465044238846 0x146c1548172885b))) (q (q (w 0x11ec059816e8553 0x108c21682a905de 0xaa2177c59b073a 0x2c341ce842302de) (w 0xaa6177886305de 0xbbe28d8a5b02e5 0x1643d785b30f55 0xc8c63c859f0906)) (q (w 0x165449085150b96 0x78c0ee8c9f1382 0xe74154842d05de 0x5ba154c59b0846) (w 0x10b417782a9022a 0xaa6211859b073a 0xd9c45581b31185 0x249464480590b3a))))) (q (q (q (q (w 0x30b45908c930a1e 0xaa40ec84230126 0x2bc49541b38b36 0x20c22b40b38166) (w 0x90410e42a98006 0x1aba177c1a103ae 0x108e3b186d10276 0x4ec324442d88d2)) (q (w 0x6041284457907a 0x6fc02c81aa84a3 0x16743584469803a 0x111c35585d90a6a) (w 0x1ab42d986b70bda 0x11bc2a285d888df 0x1adc2d985ed0d5a 0x11f442183a688df))) (q (q (w 0x14dc35486af08fe 0x145a1d3c5350d62 0xe9c264447598ca 0x73417443a788de) (w 0x11be032891285d3 0x4c409680670c11 0x20c007406790a2 0x12560af8494895b)) (q (w 0x1da2264c255159d 0x2c7226dc15f1992 0x137e0f184750bc2 0x2922278c5910f8d) (w 0x260c49b452184ee 0x11fc44e89368a8b 0x173e0ba81548b4f 0x178645a84470fa5)))) (q (q (q (w 0x1a5c22889bf0ed1 0x13c629e84f08c13 0x234439d88a30f8d 0x1c8433685950b22) (w 0x1a5c30487d30ed2 0xe744a189368c13 0x1da404987e48c93 0x16543e946558e42)) (q (w 0x196e15d82c70e76 0x1a5c33b81530caa 0x19b41a246558ed2 0x1da45ce866b8126) (w 0x19c60af8cbc8cdf 0x1eaa06cc0d91059 0x1f5433886091982 0x101433782251776))) (q (q (w 0x18243d58b9d0cda 0x1c8465786550ed2 0x1a5c32d8769173a 0x15bc5af46098ed2) (w 0x1da436b859f0e76 0xf7c33b853d0f8e 0x1824390853f0f1a 0x72436b46558f76)) (q (w 0x1da437f877b0f72 0x15140b086770126 0x19545ce86090f76 0x17bc35a465b8e42) (w 0x196c3e68b9d0906 0x17be3ea87210ed2 0x8b42f7846b0679 0x1ee437f865b0f9a))))))))) (q (q (q (q (q (q (q (q (w 0x2e743b480930e42 0xcf63dd86090caa 0x1da22f7c0a30f19 0x1eaa32ac721199e) (w 0x196e19e8b9d10de 0xa5431e85811255 0x23ec2b784a28cdf 0x1eac3dd87530b9e)) (q (w 0x1e340d9873b067a 0x196c1e546718caa 0x196e32a878d073a 0x19403f807b0cdd) (w 0x6cc39d86710cb6 0x19565ce86550f1a 0x1234461885d0e31 0xe742be835307e2))) (q (q (w 0x1ad42f78b070f76 0x1ee43bd86ff0caa 0x1da41168543173a 0x19b429c85d90e42) (w 0x15f22f7c0930e42 0x292232ac0bd0b86 0xd7c011805f0c9a 0xb41fe809f0142)) (q (w 0x1432011c15b0f76 0x1eac5ce83fd8126 0x14362ce879d067a 0x1f4a278c4f10e41) (w 0x14f43e384f10a1a 0x195446f44f18e42 0x145414a88030a4a 0x143447d89df1102)))) (q (q (q (w 0xe745c8863d0166 0x182419e87bb12d2 0x1e72286c5ef0f9a 0x11ec39d84170c3e) (w 0x1c84002811500b2 0x187e19e8b9d0f56 0x3ec14681f30045 0x28b4210815b0fda)) (q (w 0xcf43dd847b11be 0x18f456f8609005a 0x19b4621851b0c3e 0x14343c68077173a) (w 0x1f3447d83510e42 0x13c45178c2d0bde 0xd8c457879c8047 0x1eec23c8b4f06c2))) (q (q (w 0x1f1c39080770c12 0x1f3427888fb06a2 0x25aa0f9c38f0bde 0x19b446985a10326) (w 0x105c3e3842b0e42 0x1084392843e8843 0x7cc252879d0fda 0x1eec6168023071e)) (q (w 0x14343c680770c12 0x23ec1a887c70e42 0x17bc3e684f1145e 0xe2c18b828e8047) (w 0x7a44848c1f1022 0x7144c485251046 0x18243dd80231776 0x1f3447d83510b4a))))) (q (q (q (q (w 0x1e345ce8c7d0bde 0x1c82011c7210a1a 0x2e74286878d18aa 0x1cec06b88b483e7) (w 0x135c0f9828f8b3e 0x1a343ce40238046 0x2e743d58093081e 0x1eec19f83d1067a)) (q (w 0x7ce2f787cd0046 0x2b7c1c5cca508f5 0x1e3403b81f30843 0x19b401183d107ee) (w 0x17bc3e68b9d0e42 0x9b4524402389e2 0x1eec5dd81c50492 0x7ce3368ade838b))) (q (q (w 0x14844f7426d973a 0x109c60886351762 0x1ad424e8313083a 0x1c843dc877b0dfe) (w 0x1da419e8b9d0126 0x1eec30484650faa 0xf1401b8548893b 0x290424e815b0afa)) (q (w 0x1804232859111f6 0xf4c1ea81c504da 0x1eec03b842107a2 0x2e743d587210cda) (w 0xcf42788a2f03b2 0x1f3401187d30c12 0xa5449541c58bde 0x7143c683f71722)))) (q (q (q (w 0x1f4c0ec85ef0f9a 0x7162788a2f0046 0x2e4403285810c79 0x2e741fb89691566) (w 0x8c3e985950e76 0x7160e285ef0f9a 0x1f4c2ca843911a1 0x7143c680770046)) (q (w 0x3fc1a340238e42 0x1e341ce83ef1392 0x1dec37f81c90a7e 0x1c8433687bb0f72) (w 0x19dc3b48b9d0126 0x14e40e441c58046 0x1dec37f81c50f9a 0x1da45ce80930f72))) (q (q (w 0x71639080230cee 0x1ee43bd86ff0391 0x1da45ce80930e42 0x28b2136c0230cee) (w 0x211c043800912ce 0x1e34559839d1722 0x9b429e853f0f8e 0x1b5c0118721038a)) (q (w 0x716583887e8047 0x4e00982dd0c51 0x402136c4470a5d 0xfd445283cf0a26) (w 0x2145468373034a 0x2e7413684b48203 0x1f1c2c887d30ba2 0x7c216ec7cd0a6a)))))) (q (q (q (q (q (w 0xd7c3ce841d088e 0x1fac1e6836706de 0xf742a386770102 0xb741e883e507c2) (w 0x17442dd87bb0ef6 0x16443e985370f1a 0x8c3e685350f8e 0x10c140801283e3)) (q (w 0x131c07580ed053a 0x2e74336877b0872 0xb0436b873b01ae 0x2802009c73b0896) (w 0x5743b4887f052a 0x22d40098697108a 0x4040f887ab0b3e 0x1e343e385910fa6))) (q (q (w 0x8c3dd85370a6a 0x1da2009c7cd05fe 0x1eec23586771422 0x1eac5ce84b081d7) (w 0x2e7407587ab04da 0x32ec2c887d30bda 0x17b447140eb8f9a 0xb1c38981c481db)) (q (w 0x3ac34b80ed0ed2 0x19b42c887d30bda 0x4c5ce87cd0046 0x63415c829a81d7) (w 0x19dc58b8b250e76 0x1e342ff8963035e 0x94c1ce830b061e 0x16e407f82950d6a)))) (q (q (q (w 0x28044fd82f51516 0x1bfc0e282db03c6 0xbfc33687bb0f72 0x1da40118a730b76) (w 0x3ae07588fb0dae 0x4e0758013145d 0x1da2076c7f70f99 0x2434080c611196e)) (q (w 0x31c3dd88710e1a 0x6be01181e10012 0x1fea0f0c3430ed1 0x21c20f8c025003e) (w 0x7c431e8a15015e 0x6bc36b40af8046 0x13ac47d41af815e 0x6bc02788fd0ff6))) (q (q (w 0x2be5ce8023015e 0x2aec3b441af910e 0x1e32140c22504db 0x30b451742dd83a6) (w 0xc2446c8022861f 0x30b435a86d7020a 0xa02184c7530faa 0x1d4c3ea8309026a)) (q (w 0xa040328a3a8503 0x1d4c35a81350dae 0xc2611281e08503 0x4ba19ec12f0dad) (w 0x19b4470434788de 0xd1c3b4809305fe 0x3fc09a866d0dae 0x19419e43478046))))) (q (q (q (q (w 0x251c25d433d8cda 0x16d4090876886df 0x19b42b7812c8243 0xc263368308878b) (w 0x12621e9c7bb176d 0x154439d43d587de 0x1e3429d87c70b3e 0x89433687bb07aa)) (q (w 0x242c24c43d58ed2 0x1e3429d85250f8e 0x85c1e643dd8f76 0x1264485849b0b06) (w 0x149401183dd0f76 0xb1c3e943d587aa 0x1da4240851e87bb 0x4843ea83d3044a))) (q (q (w 0x19b4009834287cb 0x1f543b4809307ca 0x238a1a1c2250242 0xfbe3e687c70a6a) (w 0x1f343e38535127d 0x3ac4e9441d87ca 0x7640d987d30e76 0xb6c3368769083a)) (q (w 0x24c1f281210faa 0x107665a891281d7 0x1d4a195c66d0655 0x8c0e681e30242) (w 0x108633686508243 0x8c11f82431491 0x135c2c885e08897 0x1c4c5d0875288df)))) (q (q (q (w 0x12665ce80230cda 0x68c02c449d857a 0x139c1e644b58342 0xaf446944e78442) (w 0x10ac0498b9d136e 0x2c1c0ec86b50fa6 0x13c63b48a2f0ea6 0x14360d983b11255)) (q (w 0xf5c1c585a10761 0x21c4142850d0f1a 0x244c0f18a5f00ca 0x8c51784f1163a) (w 0x63425a855e8717 0x78c52f821d10e2 0xf4c61644f18046 0x1f3446687d309e2))) (q (q (w 0x1da4517842b0716 0x1cec0d98cc28717 0x1f345ce8951057a 0x30b43b481c507a6) (w 0xe2c0ec88ab0fa6 0x10720e2ca2f0956 0xe8439d86d701ae 0x297c10e80210c7a)) (q (w 0x71448981e30546 0x2e74336838b0f3a 0x19b40f041c58046 0x7141128093173a) (w 0x53c65f42a385fe 0x19b4225897f0cee 0xa5407f81c5173a 0x78c15186d71402))))))) (q (q (q (q (q (q (w 0x984568438b8046 0x3fc5ce842b0716 0x28040f186d705ea 0x10821c5c0230546) (w 0xa8c50086d701fe 0x117c07c43a18046 0x26443fc86970fa6 0x1da4592818d003a)) (q (w 0x2bc11280230cee 0xdc404283ce815f 0x2bc39d4371873a 0x112c1308a67050e) (w 0xdc43c683a10cee 0x94c36b838b0f3a 0xa8c50082f5052a 0x714049802303c6))) (q (q (w 0xd0c16f81e0815f 0x2e7433686d7020a 0x1d4c0e282250126 0x28bc0578b070d6a) (w 0x24c5ce83d4815f 0x78665c81c5815e 0x12c2130c4e70ab5 0xa560498b9d08de)) (q (w 0x14ec3c687bb15d9 0xa8e05782950f8e 0x2a2c010850b117d 0x156a16fc8651226) (w 0xd0e42f83c31772 0x23bc1aa86fd0b45 0x3ac08286b50afa 0x14941a1851b039a)))) (q (q (q (w 0xb7c3a982a31616 0x8c33687bb0e76 0x29c47d86d7173a 0x14d43e6853b0f1a) (w 0x29e05782950f8e 0x16545c780590fa5 0x1f1c29d878d014e 0x29e0578023052a)) (q (w 0x244c0e680eb0ea5 0xcf45ce8023043e 0x2e743e3853b0f1a 0x3ae05780a701fe) (w 0x2e742cf83c50e75 0x29c07f82958dae 0x2b2c43f40a781d6 0x1da40e285250b9a))) (q (q (w 0x8c12082451492 0x2802075c2ff014e 0xc4c3a986b50226 0xbfc07587d51576) (w 0x8940498b9d0612 0x3ae05380230ed2 0x1f3429a82950f8d 0x7f2075c0af01d6)) (q (w 0x1f1a0e2c0a7073a 0x1b5c0578535051e 0x27e41b387b283fb 0x2bb42be82171286) (w 0x1eec4a786b5073a 0x3ac07f82250126 0x1f3412386770ed2 0xa3e053802303fa))))) (q (q (q (q (w 0x1d4c0f189f11401 0x914524828f052b 0x29c01181fd0f9a 0x7f60e280eb01fe) (w 0xbf414281011491 0x2e7401181e31402 0x71407580ff0dae 0xd9c4fc410183fa)) (q (w 0x146c29988fb03fb 0x85c245848d0a32 0x1ad41ce8aed0afa 0x7140808753020a) (w 0x29c36b80230f76 0x1ad2080c0eb01fe 0x8945ce810503c2 0x14dc3e6876901d6))) (q (q (w 0x1e3436b80a7015e 0x90452482950202 0x1e3429b87cd048a 0x8c07580ff0202) (w 0x2c92053c0a7015e 0x136c13640af834a 0x12743e940eb8502 0x155427185168203)) (q (w 0xf9408286d6838b 0x241a0f0c753039a 0x10e406b82bd01ce 0x19b42978b9d0e76) (w 0x1b5c2c887d30b3e 0x119c2d140e78ed2 0x6bc4cc85a284db 0x23ec2d284810c96)))) (q (q (q (w 0x1f341bc838101ce 0x6be05387ab07fe 0x39c3e38c611199 0x1ac0d787d30f9a) (w 0xfb43c683ff0dae 0x29c3d584010cee 0x137c0758752835f 0x1eac5ce80230faa)) (q (w 0x1f3407388fb014e 0x6be14b81ae81d7 0x2e7433688f10ced 0x1a5c5a886d6850b) (w 0x1da400982850852 0x1eac07587cd0126 0x11dc5064013814e 0x47608e8a0081d7))) (q (q (w 0x2a2c52080eb023e 0x1eac0098481061e 0x8c07388fb014e 0x20d4567826c8027) (w 0x39c05387ab0f76 0x4c0d78353052e 0x120426f8c2c81d7 0x266c2fb87d284db)) (q (w 0x4c07587cd04da 0x19b43dd8353035e 0x1f1c05387ab0046 0x17da009c0e711f6) (w 0x2db43d540eb8cda 0xdda009c013014e 0x264c10b857b11de 0x1eec28883c70796)))))) (q (q (q (q (q (w 0x14ec3c683f30046 0x3fc3e385350f9a 0x39c05387ab0242 0x126c4f441218faa) (w 0x85c0f083cd0d6a 0x8c3dd81210ab2 0x1eac29d878d07e6 0x1f1c29a87cd014e)) (q (w 0xc242ac412181ce 0x1e341f985d1173a 0x1f3405387ab0a76 0x39c3e380130a6a) (w 0x7862a68bb8835f 0xa5c0f08a290ab5 0x14ec3c683f30046 0x14d43e680a70f56))) (q (q (w 0x6bc2e880e70f8e 0x1da43ea83070242 0x4865ce87530026 0x2b2c53384610201) (w 0x78416f82451492 0x4840f188891482 0x23ec01187bb0faa 0x14ec3c685d1052e)) (q (w 0x1f1c00985350f9a 0x1da405387ab01ce 0x4e05387ab0902 0x40605384810f55) (w 0x14a460e8b17116d 0x222454581e309be 0x23ec01187bb185a 0x404009873b01ce)))) (q (q (q (w 0x24c07383ee8027 0x4c51741218026 0x14ec4d5878c835f 0x1b5a136c0e70f8e) (w 0x1a5c3ce80651116 0x1e34231845306de 0x2e743dd853b0756 0x12e43b480e70f8e)) (q (w 0x19b42ec80a70f56 0x1762142c0130126 0xa144cd845904da 0x4c049866d0f76) (w 0x3b405387ab0972 0x24c07387c70cda 0xfcc16e426d8026 0x1eac336826d0242))) (q (q (w 0x24c07387c7014e 0x4743a941218026 0xbfc18983070d6a 0x4043ea87690046) (w 0x6bc29d878d105a 0x1eac09080e70f8e 0x1bf41ee411d814e 0x1eec46484910d2e)) (q (w 0x4043ea87690932 0x24c08e83090d7a 0x6bc29d878d173a 0x29c3d580e70f8e) (w 0x28341a38b1c84db 0x1564294826d0502 0x4040498b9d0612 0x1e3441683f30046))))) (q (q (q (q (w 0x39c3e381af0a76 0x47405387ab0242 0x24c07387c701da 0x1762009c0130cda) (w 0x1a6c2f285990f2e 0x168434182ed0d32 0x4c47b88888047 0x14f40dc8599098a)) (q (w 0x1a0c17680230bae 0x1a642f286930b42 0x1a4432440238d36 0x29c0e9868a814f) (w 0x214434986990bca 0x8c34282910d36 0x8e240859d0b26 0x15fa053c4150025))) (q (q (w 0x3b629a80e78126 0x196411c8145120d 0x19fc3438691092a 0x10ac55385930d32) (w 0x13f2080c0230d2a 0x3b434281010cfa 0x239c2cc80130cda 0x1a4c2c9842b154e)) (q (w 0x8e01186950b3a 0x4a076c5990025 0x163c00941018b2e 0x24541028258823b) (w 0x30d4347412184b6 0x1a540668738835f 0x74e2c98016819b 0x107a102cad30fa1)))) (q (q (q (w 0x362011c0c90046 0xfcc1e540d987e6 0x9b65b880168473 0x1b02140c55d1009) (w 0x1f82142c6d3014a 0xa3e513839d042e 0x19e2148c56d0025 0x4e434c87ad0b5e)) (q (w 0x1efc09a8137027a 0x35c37a42958d6e 0x1e7c14a8a788547 0x167436c810f0bea) (w 0xb7607f83f5001e 0x22f4007814f14f1 0xb7e16e80ff0856 0xaa42cd88fb1515))) (q (q (w 0xa54263405780ae 0xc2607f81130db2 0x3c1b882df0f3d 0x1b6202bc2dd00ae) (w 0xb7e33680650262 0x1dac17f866d12a5 0xb32187c2df0126 0x1efc29a87cf1136)) (q (w 0x19b42ec88750f92 0xb36049830f0366 0x20c0428b2f001d 0x88a166c30f059a) (w 0x1cf433682df143a 0xc3c1798253059a 0xb34184873c85e7 0x282417983710f3e)))))))) (q (q (q (q (q (q (w 0x273c166821905ba 0x88a10cc2f3022a 0x45410c8bcb095a 0x51416f421985e6) (w 0x20433c86d90ed6 0x14342ec42cd9152 0x19b43e4853505fa 0x9143e789e70302)) (q (w 0x2140078115043a 0xb7604988a91786 0x167c39e80d7118d 0xb3636c82cd05ba) (w 0x1a6407c86010fd9 0x1efc06b80c90f3e 0x285415080ab016e 0x29a433682fd04a6))) (q (q (w 0x4540df818d0db2 0x2f0c4548085001e 0xb3616681990e7a 0x167410c80d70f3d) (w 0xc6436c81bd052a 0x9a4581873d03f2 0x45405a82fd13ea 0x2140bd4219859a)) (q (w 0x2c0c0fc8891171a 0x86416689f505f2 0xc5414a805685bb 0x273c16681f91606) (w 0x86402b42df8432 0xbc6178876a85e7 0x3c012801d01e6 0xbcc09a829504fe)))) (q (q (q (w 0xb345818283050e 0xb7416f82f50256 0x51402b40258432 0x9411f876b0cf2) (w 0x1b6410c82dd139e 0x1dac37787ce804b 0x87403c87170cf2 0xbe417f82fd0446)) (q (w 0x15e3df89f50db2 0x25bc06b84150f3d 0xbb436c878f028a 0x19e410f80530e7a) (w 0xc0d581bb1126 0x1dac0128057109e 0x15e112821c80a7 0x233a03cc0211225))) (q (q (w 0x86c03286f501ae 0x2384427873d00f2 0x1cf417686d905fe 0x1e6049884f05f2) (w 0xc6433c8a931605 0x1dac03c83e3028a 0x202436c82f913ea 0x19e2029c2fd00a6)) (q (w 0x19b466b807d09de 0x6843b580570db2 0x1402982ff0c8e 0x2c4c02bc2f90126) (w 0x9456a85d880f3 0x172c28b412b8126 0x14c47d812b18f2 0x9a439e82ed00f2))))) (q (q (q (q (w 0x23ec0f28057001e 0x2c0a029c2fd00a6 0x15e4fa82f90636 0x1e3c2578ccd0f9d) (w 0x24c0f18053004a 0x7e4570821c80f3 0x27d417e82f91606 0x167c39e412b83c6)) (q (w 0x4ac03c876b064e 0x78c02984c318f2 0x184453a8b0280f3 0xa9a095c1e313ea) (w 0x27d402b8b0300f2 0x167c323405783c6 0x4ac17c82fd1536 0x14c0ce82430b2e))) (q (q (w 0x960f1802500ae 0x19436c8a550ed5 0x14e33c802501fe 0x13c029807d13a1) (w 0x288a012c66d004a 0x14dc3ad842307be 0x1512029c9810cfa 0x260433e8423026a)) (q (w 0x1d9c02985d880af 0x1db42da866d00ae 0x19f4511842308d6 0x1d6a029c0931302) (w 0xafc2654057942e 0x4ae4c18aa080f3 0x1a1a10cc8710371 0x14c3a041af835e)))) (q (q (q (w 0x86e0498ccc80a7 0x87e32e81410cb1 0x87c0a981450cfd 0x87e18382e482a7) (w 0x10ca11fc59f1265 0x9fe0da825b056a 0x68402c859515a9 0x177c29f81b9076a)) (q (w 0xb361208b08852b 0x74633983d903a1 0x14fc0dc8595048e 0xed463687dd0bbe) (w 0x74216ec0930a76 0x16416e822100fa 0x14fc0dc85950f92 0x14ec1da8c6d0bbe))) (q (q (w 0xed463682950126 0xa56049893e83a3 0x4a0bbc09302ed 0x99c00942dd8b36) (w 0xb7e2c2801284cf 0x162a179c5750025 0x202400943098aba 0xc9e2b88012861f)) (q (w 0xd1219ec5730025 0x157413943438126 0xd1604985aa84e7 0x4a1a3c0930b51) (w 0x24c2df43818832 0xe8604985c48717 0x168a1d5c0930b81 0x157413843c38aba)))))) (q (q (q (q (q (w 0x9be137801284e3 0x20ca1a0c0930681 0x157447d43c58126 0xf4e4f080128797) (w 0x253a1eac55d1435 0x157414943d98126 0xf762ae85888527 0x2c421f1c55d161d)) (q (w 0x24c46d43e58aba 0xfbe502801287db 0x30421ffc09317d1 0x15744bf44018126) (w 0x10662ae8c2c882b 0x6a220ec55d1911 0x15740f441a98126 0x108e2ae8c2683d3))) (q (q (w 0x2392214c55d1155 0x24c00a44338126 0x10e64278012802b 0xa22225c55d0bd5) (w 0x157428742898aba 0x116604989b688a7 0xea230c0930e25 0x1574386403b8aba)) (q (w 0x11be2ae879688cf 0x24ea21dc43b0025 0x157451644918aba 0x12762ae8b068933) (w 0x4a0e4c0930391 0x24c39740198032 0x4e47a80128127 0x14321d8c55d0761)))) (q (q (q (w 0x20043a844ad8aba 0x12e65f185c88963 0xe5425384d906bd 0x17220fbc7dd03ee) (w 0x1f742e444a785da 0xdd45f38bae8987 0x10cc3ad4375887e 0x13661c385c88997)) (q (w 0x21ea26dc51d0755 0x1c9a271c615070e 0x269c07744e781ce 0x1362277c6a30882) (w 0x120439844d98c2a 0x5dc39f44ef89de 0xe1c30a84ef02ef 0x138c5ca873c870f))) (q (q (w 0x1cfa271c3870e6a 0x138e1c384e3092e 0xbca277c8e90e51 0x50439442f3897a) (w 0x1cc225ec6830d82 0x1402278c6a3134e 0x1a0c09c86610e6a 0x13c435186c1026e)) (q (w 0x1cd445884ee826f 0x2a625e80a9026e 0x1c9c0548b770e7d 0x5de30a8176826f) (w 0x276225ec53b0b91 0x13be3aa87490556 0x13d40fc82910b99 0xa460c389250a62))))) (q (q (q (q (w 0x5fc0c28c1f1211 0x249429884f5030e 0x762148c291030e 0xa441e584a71482) (w 0x14fc2f344a78b22 0x154c120846d0fde 0x249427f84a709ea 0x129e2988187052e)) (q (w 0x7a2278c0ff05c9 0xf8c18d83cb14de 0x145a27ac291094e 0x14c42aa81f509c2) (w 0x129c1f181f909ea 0x75c0de41f58522 0x25e43d341bd82fe 0x92402f80a083af))) (q (q (w 0xa4619a86d48493 0x1d7a0a5c1570295 0x12040d7814b15ea 0x12044c0414b891a) (w 0x6be24089f282af 0x2a4241850100b5 0x1cf202dc8510e6a 0x5c05484a787fa)) (q (w 0x1cc2270c11d01da 0x107c39384e100b6 0x26245eb405b81da 0x16cc401873f0e5a) (w 0x1cd4054844109b2 0x15f226cc4e30e62 0x13641a983870e6a 0xe1e2e5888886a7)))) (q (q (w 0x136643c893d0ed9 0x14ec0fb88250f0d 0x13441ae8357099e 0x60c0c38b4909a6) (w 0x31242e484e18312 0x13d662485c889c7 0x13f60c381830312 0x138608e859109c2)) (q (w 0x138227fc2ed0e69 0x13862ca84ff0902 0x133c29b88410f0d 0x13f427fc54306b6) (w 0x9fb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1116972981198831736),(9,6899870498173819601010),(10,18278913346430690420807794767205490702),(11,14362787926),(12,9597501504),(17,8301854571868054609943),(18,1116995523670302840),(24,6752269527285920596103),(25,65289410679054060817121415),(29,9187428918740993122419),(30,128102769434758),(31,14428930095),(37,72846193135295276053045387),(40,463924642386993199),(41,102265050890273),(43,927827290380050463),(44,1035928528602734689),(45,56221765740376878754291735),(51,963137300016918435932225585169),(54,4169428079254035619857),(60,170161290326087660115566784926380273860642),(69,68311761788262374122577934),(71,98966516703378),(72,131951059927073),(73,1080990366084055102),(75,62128916791313),(81,20438908871767922594345081297543888927),(82,463901001410535466),(83,118211057238130),(84,12214255649),(87,1040434330005020807),(89,13892771987),(90,103366643761299),(92,6973693518111768363158),(95,64383048328715367900954771),(102,8855256894083166822423),(108,1085491219147391136),(115,7718420539),(116,123147517157401),(117,67078330392679),(118,1761394),(119,6510280736),(120,8892344039765488967711),(123,56826413324833400894414988),(128,1892466),(140,8412674678144122339463),(142,2039922),(144,302092128416821739677337133103),(148,14362820694),(149,1085491215993085982),(150,279240771163602966),(151,279240771163602958),(152,279240771163570190),(153,7896138809285666750528),(155,76169189644207928430231606),(163,123155504037921),(165,16979787809),(166,85772108308513),(167,963884132261617799),(169,83572547919905),(170,1017927327722881162),(171,16979820577),(181,23757471843),(182,91819019944070),(183,94018043199622),(184,98416089710726),(185,124804368777350),(186,125359493865611),(187,1135007169373913142),(188,53332220182560),(189,95117554827398),(190,99515601338502),(197,67128488540726146973396103713404551202),(199,544988887064903712),(200,544988887064920134),(202,11031603344631304355874),(203,10847144907794660253702),(206,1040428282691272873),(211,1035927981531660455),(212,9150666050926625734753),(213,1035927981128999046),(214,1035927981531652230),(215,2072609),(217,13893034107),(220,11677450286),(222,8486344547104082747565),(224,128104850071694),(226,8892393620045468876967),(227,1117020813109149876),(228,2231312664359215134748017422491665),(231,594280738807008908822534692914),(232,69521499733057132445687840),(233,16711598166),(234,737845511161783546451987890214),(235,126458870415393),(236,16711630971),(237,4169256924873861881881),(239,1135009372893569078),(240,72846525437937515333279914),(242,15168037003),(244,76473708761177622731669619),(248,102816082485383),(249,85214298890254),(250,139104395567159),(251,594280740430493567530088857711),(254,1085494517682487497),(255,1080966727188471920),(256,130302598029450),(258,76171181577312615805476893),(263,9335174016365329604686),(268,842270997188427822),(269,67077793243198),(271,4612203968122623287322),(279,302091525319101603154722488352),(284,1085491219147604110),(285,2271877479334687806636249575604240),(286,2271877482961575959455378239143952),(287,113261979492416),(292,72845455256526777952116872),(295,1080965627274182828),(296,131953543487632),(298,132506453811409),(300,549472143847866410),(303,4464548963385379913745),(304,72845455409661261185933454),(307,102816485367922),(309,85768417058849),(310,7896026175310087708686),(311,102816350888050),(312,837769598330101875),(313,819754100241612915),(314,56221839838157080735432850),(317,16712040618),(319,20273059660432042119401636870020800558),(320,9335169523759611019379),(322,8486321955430008700958),(324,1103481976277581939),(325,1139514622057283756),(326,7969808679346279465096),(327,1017927328729538735),(328,1080930984939347998),(329,16443220083),(330,8188182587),(337,3210026233039958564878),(339,9298176929481482412186),(340,8486434621845811880075),(341,1116994974383554617),(342,1139543208419590174),(343,8412526041763293757582),(358,132502896615590),(361,1080977166776803392),(364,8338865183850543513761),(366,1499250),(367,139104664068210),(369,117269494288329120636485649),(370,517946946456313882),(371,549472143847800858),(372,770182610449481754),(374,516151),(375,8892172917275381571719),(376,136349643374625),(377,1098993769745629283),(381,9335119957225003892890),(388,1135041810500321395),(391,842271545871089778),(400,1121528812326477993),(402,562985691509047338),(403,15235440754),(404,508942495175229478),(405,67078330368065),(406,1139547611097038878),(407,391845605254864921),(409,2914833287466285522966),(410,67077793103919),(412,549499634188820539),(414,15235178610),(415,1085492868750647441),(416,292768064666533920),(417,292768064398032928),(418,66528238829624),(419,66528238960696),(424,16175087821),(425,119309226369078),(428,72543813867697665189732385),(436,1008920128266493985),(439,8412728721890816032910),(440,118211392954503),(442,4888630232188051152108594956255366),(443,1049465171377447046),(448,14161174642),(449,8486430115491096485970),(451,1139534963223781551),(453,68727664967788),(456,181424519471114),(457,1085491219147604166),(461,129756130787467),(464,68727664902204),(467,74959156763271189135605788),(468,15168282794),(469,563017031416119356),(470,8744783628215493673102),(471,8854941592625858428942),(472,950359589014364275),(473,131951059410991),(475,544997684231733304),(477,508960089509019718),(478,508950743660183566),(479,1121528813467541680),(480,495439394686681102),(481,1117019165787865203),(482,292766965087731744),(485,15436898419),(489,111063224967282),(490,6899902034917157068915),(492,292766414593564689),(493,508950193299922958),(494,136355884990579),(495,1026944423991386257),(497,9335169526508390031475),(498,76171477031524700146016371),(499,1013426478417297472),(501,1026937277300465809),(502,8389509179),(503,131949046652958),(506,1040445325121503367),(508,515044717463179285298995609736),(509,1026944424327389329),(510,66526963752992),(511,9150404751430273728542),(512,292766964349526048),(515,72846488503903778604712080),(516,55315034689386229911437448),(518,122406174417886809864421391),(522,6936818044912748806259),(524,138550948356211),(525,13893181582),(526,1008908579367706720),(527,117659959230487),(528,436892596644823057),(529,102262836715550),(532,74961665921324613804908633),(534,1277985),(535,48384350765078),(536,48384350666774),(537,53331615809553),(540,842273747041992818),(541,8338874180054748971122),(546,770184260119650354),(548,8855401009271242760281),(549,6936818046562150465651),(551,842269347316768798),(553,123707541381235),(555,5756041752418271371295),(556,292766415130460189),(560,6899870449240451252256),(561,1026944424662892697),(562,1121521666105114777),(563,6899902032168378056819),(564,1035919732711039073),(565,1139536065151049873),(566,15302598865),(567,1134990677236408344),(568,74961702814824861019668632),(570,1135039062660849834),(583,72846193360505497414140073),(584,9334894774494520754291),(586,1026944424528289937),(588,963881381267652723),(589,132506990485703),(590,102265118482547),(591,436896997308817433),(592,549501283456376894),(593,436881601528569878),(594,3800421135787424604191),(595,9150404769024271892512),(596,4243142982560129671193),(598,7637762792865307517043),(599,1085494515534741673),(600,1080966175620202557),(601,1116976274834137118),(602,824254950284402785),(603,127007485706375),(604,1080977168454369327),(606,67077122154558),(607,136355079839911),(608,562985691509096496),(609,1080990368231538750),(610,1859799),(611,391843406298734618),(612,8892357587952532553888),(613,927794853847498769),(614,3793251339715486174726322009661454),(620,1135009371148230715),(621,1067421839351775292),(622,36574175502955780592230438),(623,1135039062660833455),(624,16711983329),(625,5111736741757597240274352673284158),(626,8597119600884155211944),(627,837769593967460406),(630,109413622153383),(631,74961665795221624745287738),(632,698121168188039223),(634,76168968238299676047949886),(635,544983388365709337),(637,4464404833902378016800),(638,1135033007897190462),(639,138553833955439),(640,125359426314385),(641,9335174030110702010446),(643,1117024664621465768),(644,123705326968862),(657,10469777441),(661,16980394189),(662,15100739617),(665,1135039063399170220),(672,14905473675745324285998),(688,37178933583177474428526617),(690,9187505493128194007185),(691,4612235524110098907218),(692,1139543212044017839),(693,139104396001487),(701,1085495068646301872),(702,15302459549),(710,4464621025927757422624),(723,1121528813669064864),(726,927827290380279867),(727,68917073685208373128274065),(737,65289410557456870878118033),(739,510086307623423279368828608538),(740,8188182590),(743,1026944973747470510),(745,72540862343634613392629774),(746,9187505471138766872729),(750,136351656902713),(753,74960263297668294092652576),(756,563017031416119393),(760,292768064666468384),(761,508960090113048608),(763,549505682576826430),(764,117570471175457090184601610),(765,8486466158039661658246),(766,14499438098204019736582),(767,14315123789751604543522),(768,14094540954),(769,14942159955973048975366),(770,1080949679992610849),(771,1085497268072161425),(773,932325396946477102),(774,74962256289207965280682014),(775,1783493630414962746),(776,102816082632846),(777,1085494517279613073),(780,6530642833789474390030),(781,8855446075510126411918),(782,30225064158939170161885194),(784,138554573078735),(785,1134975281120272399),(786,1121530463204606041),(787,68916298818366239090589844),(788,282270278373146871828672757766),(790,80273610948638),(791,16980181180),(792,3252579),(793,16175112400),(795,553978492052963360),(797,1035908187906162790),(799,1080944184179867760),(800,76473450484245344258597009),(801,113259898847265),(802,136355885252787),(805,138554573078730),(806,72845750544066088493457553),(807,508960089509019662),(809,396364600662482975),(811,139100771729565),(815,528136512374640449199211136474513553014818),(821,35737886392352),(822,63),(830,10470228001),(832,62128917176352),(847,1026919683100868776),(848,139104395862223),(863,4243142982560129671199),(878,9187564041576979366045),(880,819735405792378934),(882,837749804301860922),(884,16175014064),(886,927821796849270862),(888,1135006073687965820),(892,4612122903329330561056),(894,75264524628591471295561904),(896,391843957598208031),(898,4058576456583313965070),(900,131955220668446),(901,74960116241692341310070841),(903,8892357580805170086086),(906,211686776753012750),(907,8892357563211104788655),(909,596756014607177867081553363110),(911,623965305704486133936987299866),(913,136354475212833),(931,37783396411907901363773471),(970,15033630753),(1004,131944684052510),(1006,131956832059503),(1007,1085463728604979342),(1009,131956831797359),(1011,3800470679781707800623),(1012,9150621011629736509529),(1014,1026940026482163865),(1016,1139521768949891226),(1017,128101225758776),(1020,544971292731129894),(1021,102816082608270),(1022,8855446079355061403737),(1023,4464621008333423632416),(1025,125358889885900),(1027,15033565217),(1029,1013423728900579470),(1031,508960090112655377),(1032,9150670557827942711496),(1033,1135030263882932320),(1034,896319141929336967),(1035,72846340956976084891861126),(1036,4501523500381562552346),(1037,14430060714),(1038,14362001441),(1039,4612122903329330626591),(1040,8322285632),(1041,139104396050640),(1043,139104396001482),(1044,1135039055814598703),(1046,1085491219751624864),(1047,1080977165501472815),(1048,1035883994690215951),(1051,6510215200),(1052,9335137994166656237728),(1053,1134987379708313724),(1054,80273610948672),(1055,1008886590141939808),(1056,1135039062660997324),(1057,1026944424327389391),(1060,15369764897),(1061,123159127375905),(1062,76171477040473068213239840),(1065,1080987069696835665),(1066,9335079440223802351815),(1067,9150593984536427307062),(1068,4169243410226689130510),(1069,1117015865104793657),(1072,68916704763853643288092819),(1075,508960090113040416),(1078,544999334170386488),(1079,14026547232),(1080,102816284008602),(1081,1134992876326101023),(1083,126457662529566),(1084,1135009371148263485),(1085,563016481593212990),(1086,657601420891791393),(1089,113261375512640),(1090,15167996059),(1092,129757540212911),(1094,517946396499173398),(1095,116560246309013),(1098,4058499894839288782862),(1099,9150670557827942449320),(1100,1035930179346415643),(1103,1035906538437206080),(1104,4612231017210057261081),(1107,247715023680618510),(1108,96218677321870),(1110,1035929631336022183),(1113,968387732895285383),(1117,3837386685927263756335),(1120,1135043453391888414),(1121,13960339654),(1122,455612715245090992391564951686),(1124,1085492869622636697),(1125,16710942806),(1130,4538191809096831983633),(1131,4464503913093844484121),(1134,594267439663528263936800940082),(1142,1085492868750647503),(1143,1135032464853033114),(1145,463901001343385614),(1148,118211057238167),(1151,13893157006),(1152,1085481323139809415),(1153,15167774859),(1154,463901001410535438),(1155,544971292731113504),(1156,139104396001450),(1159,5755672413811272572942),(1160,932356185352691847),(1162,517946396499173414),(1163,100063678767134),(1164,125359426773199),(1165,139103389171901),(1166,4501523521823851372599),(1167,2040035),(1168,1859767),(1169,72846488431801645016768544),(1170,16980410568),(1171,118211057508499),(1172,9335079440223466766478),(1173,14094557338),(1174,614090802635468642497459511328),(1175,7416487435123968778406),(1176,851283145722814619),(1177,126457662529600),(1178,139104396001435),(1179,15302664392),(1180,1040449725315760270),(1184,2072789),(1185,1085485721589465289),(1188,65289705903524282327285908),(1189,1135039062929432691),(1190,252231819058208790),(1192,553978492321464352),(1195,6715263390866586460175),(1197,1008868444239822878),(1198,4464404833902378024992),(1199,1022428728394137754),(1200,508942496047685664),(1202,265729972281516054),(1204,132505043869835),(1206,460557220002388177728395755551),(1208,927803648799752230),(1209,2914878315216154837009),(1211,4538444013425616412704),(1212,126450683093025),(1213,16979066908),(1214,8486466158589753508040),(1216,15033663521),(1218,544997684231815238),(1219,4612230989720588820512),(1220,1139543212178481356),(1221,4464621029227030503494),(1222,564565645203929936007949082760),(1223,4464391319254533873686),(1225,114363102478471),(1226,1040445877025063113),(1227,139104395796656),(1229,9187505493131415617696),(1230,544988887132012576),(1231,114363102011531),(1232,65288746528717261354746001),(1233,797232803033186448),(1234,1040445326933483655),(1236,247715023881977881),(1237,1035945575999725773),(1238,62871558931738411075223692),(1239,117269494144196338226946082),(1240,74962255937845270059155486),(1242,544999334170386520),(1244,14094393483),(1246,4169459592354651783182),(1248,467997858884264306003884032134),(1249,7637771781922016583734),(1250,3210012722241076453390),(1251,52895891710510119625957409),(1252,1026935627563204762),(1253,698105774689484831),(1254,508942495779250208),(1255,792729753094414482),(1260,544999333096513592),(1263,1017924578943811722),(1265,1040428282691068039),(1266,9150634522432981614804),(1268,125359426699421),(1269,125359426838743),(1270,14564319433),(1271,122105197422654854925770786),(1273,16980377633),(1274,102816485294234),(1275,8412683688093565460615),(1276,1085481323207401670),(1277,139100771664029),(1278,1085463728873414798),(1279,927841586246377526),(1280,103366643802266),(1281,4611978784841914384401),(1283,1117005969499996217),(1284,8486322025257252274310),(1285,1117025214175502509),(1286,9298001282498743730330),(1287,896312544523829383),(1289,9150404801458388541468),(1290,98416425255046),(1295,788210208669253766),(1296,138554573168812),(1297,10470162465),(1299,15168299178),(1301,75263159357832243644145800),(1303,999534),(1304,8486511180284925698087),(1306,113259361722383),(1307,355820106770726929),(1308,34156212980569307139530766),(1309,265729972281516046),(1310,927843788289327131),(1311,1080966175620202523),(1312,132506319282349),(1314,292764214429425678),(1315,113253993013263),(1319,98967590600768),(1320,1035941169831927838),(1321,9150620989088540139584),(1323,8188182592),(1324,842264949942206598),(1326,100611824230464),(1327,842269899086971035),(1328,111063292403859),(1329,1008919576698273825),(1330,1085497266461343889),(1331,102816753819818),(1333,783669770032766991),(1334,96218878623886),(1336,139103389049005),(1337,139103388950701),(1338,842269349196808334),(1339,623984044054726185638930153503),(1341,8892375604000980631728),(1342,1035945575999725768),(1343,139104396050608),(1344,1139535512979595432),(1345,96218407903247),(1346,9150422813657874776121),(1347,5718846481308538109983),(1349,124258371461295),(1351,792729753027223687),(1354,1085466478122491934),(1355,927803652155375648),(1356,127001982623774),(1357,113259563843727),(1358,62870636662092568835793031),(1359,932325396946477086),(1361,1085466478122246174),(1362,2914833287466285522969),(1364,136351656124446),(1365,1117024661197946937),(1366,139104597450940),(1367,64986551913254707258335368),(1368,132505043869838),(1369,13960339598),(1370,74960115939892334283718686),(1372,138550948356126),(1373,562985691509030944),(1374,62264992867878327208501290),(1375,1008919572671488015),(1377,74962256072953258880270366),(1378,391843957598109727),(1379,15503081502),(1380,1080977167783157775),(1382,8855364996965891448886),(1386,1117019165250486383),(1387,927841582420713487),(1389,66526963695648),(1390,68727597850684),(1393,596758433233301061579059953696),(1394,391843406298734606),(1395,131956831281216),(1396,9298167905236373741599),(1397,123708951093393),(1398,125358218363022),(1399,16175112368),(1400,644048833722179610),(1401,1080949682677350433),(1403,9298276032309361516649),(1404,1135039062928752751),(1405,8375664084311025746090),(1406,8855473096552094556231),(1408,927843786075037774),(1410,1035945575932084363),(1414,103366643605651),(1419,8412557571359201657000),(1420,9150404784419448447030),(1421,1135039062929588335),(1426,842269348726972551),(1428,1139513522210095258),(1430,8855473083357954695207),(1433,2914864812663677116442),(1434,4612235524110098636829),(1435,846779546028318867),(1436,1026919682631098536),(1437,927840490828922958),(1438,8486430115490425069607),(1440,963870386016215063),(1443,5839020054),(1444,1035926881885814886),(1445,9150620988537844391975),(1446,1085495067438088337),(1447,4058639521273291726862),(1449,1035942827086372998),(1450,8412557571358597644445),(1453,36573806464468972835561497),(1454,5792975772962337333281),(1455,292759816382890001),(1457,355810761995763743),(1458,14361845782),(1463,4501275802401721540637),(1464,463918595744325646),(1465,1035911484024561697),(1471,139100771704989),(1474,102266863312926),(1475,114363102257297),(1476,1040445877024596103),(1477,96768768483467),(1479,932345739992227975),(1480,13960339591),(1481,4612230989720387510304),(1483,797205857883873312),(1484,132506252337287),(1485,9298001285247925452954),(1488,562985691509096480),(1491,16174915754),(1493,770182610516664346),(1499,139104396017840),(1507,76169041809058652980764698),(1510,644062579161038879),(1511,126457662529583),(1512,4538191809097368862745),(1513,1121528812259319953),(1516,819702965232467994),(1517,75263602025642968384438417),(1518,8892357563211104788625),(1520,7600878261333567856672),(1521,131955220668463),(1526,62264992764290038153609247),(1527,3209999211442194341917),(1528,7651246110),(1529,9297451779564207603742),(1530,436884901741330463),(1531,846779545893945483),(1532,139104864895004),(1533,927844337978490958),(1534,6899906538516784431238),(1536,3800385093794521276447),(1537,614087779435331775747003375647),(1538,8264983604474263158880),(1540,4464580493531110973495),(1543,9150512902143969075257),(1545,1080962878159519856),(1548,102262836715584),(1550,1085468127255675049),(1551,1026919682966642856),(1552,36573806509518714615291935),(1554,927843781712404495),(1556,2914864813214439653390),(1557,9297996781647895527547),(1560,111611772813446),(1561,10201341985),(1563,9334903776195881705536),(1565,1035952173472145547),(1568,12281905238),(1569,124258371461259),(1571,1035941176476033082),(1572,9297969755651815989363),(1573,1135024762096869462),(1576,4058531420036948869134),(1578,355810211233259542),(1580,4501298320399321505818),(1581,837753101829955608),(1583,1035945575864393792),(1588,842273747645841542),(1589,9150593984536695742522),(1590,1035951073422860384),(1591,1135033563760001135),(1592,8486150853280932290575),(1594,9298167937122211668057),(1595,1135039055748030576),(1597,8707800065326412341423),(1599,1080990366889271354),(1600,1080990369439408224),(1601,74961665921321318558793817),(1602,1035930177131929702),(1605,1080966173405634672),(1608,1116994970424639603),(1611,1117024664419237999),(1612,4464621008332886638617),(1613,4243016880121228550169),(1614,124258707005615),(1615,6936818045460759527558),(1620,8855473063568490938479),(1621,463919145969901590),(1625,2914878323462559227926),(1632,1085491219214500000),(1634,554650336091982184703358763144),(1637,4624825192889087474409777593942152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554597 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x142e27085f70f7d 0x21040dc88bb0f0d 0x13cc2858c2b1112 0x4040768b49002e) (w 0xd6c267829709fa 0x60c27087bf09a6 0xd6e2a18189030e 0xd6c39a84f505b9)) (q (w 0x6240c3818309fe 0xb742cf84e286b7 0x138e0c381830312 0x1c2c44484c10e99) (w 0x133c2718a4f049a 0x61c0c186f109c2 0x13442a984050312 0x1edc577822509a6))) (q (q (w 0xd6e240866d06b6 0xa2a270cc8301dd 0x13542e681870312 0xacc312428b89a6) (w 0xbfc268834101de 0x173418e86af02a2 0xd6c3d284d309aa 0x6240c1828b149e)) (q (w 0x1c2c1a044e3830e 0xc74357815105fe 0x1e9426984d50b9a 0x60c1458a4f06b6) (w 0x13f627181870312 0x138c27e85a109c1 0x173418e86af02a2 0xd6c3d284d309aa)))) (q (q (q (w 0x6240c1828b149e 0x13d408e428b830e 0x61c0c181890516 0x222437c874c89ab) (w 0x14f457781b9044a 0xd741ab84cf03ee 0x1bc41ad87a509a6 0x60c0c38b490516)) (q (w 0x164426a81f78312 0x135611680a486bb 0x60c0c4828b09e9 0xd743b144e1830e) (w 0x17a413e807886bb 0x26d4226886d15ba 0x1dd437b8c4907ca 0x61c0c1828b0de2))) (q (q (w 0x1edc1f087bf0312 0xd6c3d283d10c66 0x1e40768a7c80f3 0x61c0c183571692) (w 0xf5c3c3835d0312 0x1e941e886330f6e 0x2b6c3d2407986b6 0x9f61ae87bf06b6)) (q (w 0x40416e80790e69 0x1e1a03cc27d09c2 0x133c3db85370c42 0x624641899c84fb) (w 0x154c1e88183030e 0x1efc26984d104fa 0x293a13ec35b0f4a 0x61c0c1818903ee))))) (q (q (q (q (w 0x167413e418380f2 0xa2c1ae80790306 0x1e41ad884880f3 0x73405240798cda) (w 0xaf4223822e8307 0x5660ac8096830f 0x11aa0c4c53701cd 0x21f441f41f780f2)) (q (w 0xa2e403807b04fb 0x1b4c1abc53d145d 0xf221aec1b306b7 0xf2603c807b07d6) (w 0x1d021f0cc750fad 0x2b121f2c4d910f2 0x5cc28d444d8326 0x26b41af446b82de))) (q (q (w 0x1ec1e48397009a 0x1b12026c07907d6 0x1e424a407b87fe 0xd7e03c835e872f) (w 0x23ba1e4c0790fd9 0x1e4492449580f2 0x134603c8928899f 0x210a269c07910c1)) (q (w 0x1e423144d980f2 0x3603c800c88c7 0x1a005c0790015 0x1e44c4400780f2) (w 0x11b603c846c89c3 0x1192271c0790af9 0x1e44e4446580f2 0x13f603c869e89eb)))) (q (q (q (w 0x24621fdc07907f5 0x1e447644ff80f2 0x143603c8a7a8a17 0x1902287c079162d) (w 0x1e459c451380f2 0x148603c89ea8a3f 0x2152297c0790e1d 0x1e4025453180f2)) (q (w 0x151603c8bdc8097 0x27a22a3c079126d 0x1e42ea454980f2 0xcfe03c833e8a9b) (w 0xaba2a8c0791995 0x1e441c42af80f2 0x155603c8b548aa7 0xf7a2aec0791191))) (q (q (w 0x1e460f43df80f2 0x15b603c86268abf 0x9521f5c07907d5 0x1e40ba425580f2) (w 0x140e03c850282eb 0x27da247c079091d 0x1e438d456f80f2 0xeb603c83ac8ae3)) (q (w 0x15922b9c0790df9 0x1e438b456580f2 0x15f603c85ae8aeb 0xdba2bfc07915d9) (w 0x1e45db436f80f2 0x160e03c85ce8b03 0x169a08cc0790231 0x1e4401458580f2)))))) (q (q (q (q (q (w 0x132603c84c88b13 0x266a280c0790a01 0x1e436e458b80f2 0x1e603c898c8b1f) (w 0x2fc22cbc0ed002d 0x35c5b245998a7a 0xd3c2b3459b8ee2 0x35c5a34567869a)) (q (w 0x159a2d1c7710d8e 0x8942c045678b66 0x16a615e83430b4f 0x24722cdc59d0b35) (w 0x16ae1a6834f0b6e 0x6422cdc59b0d8d 0x168a0c8c34d0692 0x16be2d5834d81da))) (q (q (w 0x16cc1ce84bd0edd 0x1d0c54585690efe 0xd341e587770b5e 0x16ac3a145af8b36) (w 0x146c07f82e88b57 0x1c4227ac39d09ea 0xd3c1a485af00a2 0x1422d7c59b0eee)) (q (w 0x1463bb834f0692 0x1df2176c2ed0b5d 0x7dc34445af930a 0x5240a086670ee6) (w 0x8b41988343028a 0xaf436382ed0ef2 0x1df42b3877f0efa 0xcc42c880508663)))) (q (q (q (w 0x474028c7110eb2 0xd3c1a489848663 0x1dda2dcc2ed0ef2 0xcc43be85b90202) (w 0xeec3b9405180a2 0x16be0ec85ae8663 0xf2c2d58c9d00a1 0x14d414a434d869a)) (q (w 0x16bc17687790eee 0x1ddc1a783490e86 0x137a1a7c2ed0ef2 0x16be1e585ab8902) (w 0xcc402882ed01da 0xbb43bc834b0692 0x168c1a7834d0ede 0xb7439540518b36))) (q (q (w 0x6443be42ed80a2 0xcc61828b6e8323 0x16842ca81910ee1 0x6463b980510e56) (w 0xd0e1a18a830261 0x159c3bf84810321 0x1cac17685950efa 0x29645fe405180a2)) (q (w 0x4a20c8c1a103ca 0x2c042d08c9109ba 0x175c0c6819103b2 0x108a0c6c4d70796) (w 0x107421488670292 0x12040ec85b70e82 0xbb620c85a11602 0xd260f28bfb17f9))))) (q (q (q (q (w 0x135c1e585430b55 0x111c012434b85da 0x2c943348595101e 0x298c3c187810692) (w 0x137c4fd87fb0b42 0x1b32012c1e30a86 0xf5c3c98363169e 0x1941a58025077a)) (q (w 0x2a2c2d087fb071e 0xf2c2eb818d05da 0xcfc2ac402589ae 0xbb60ff8750831b) (w 0xbb205cc0b905e9 0x32140d985b7004a 0x10fc27688148693 0x2a2c4e78479048a))) (q (q (w 0x1324574434b83c6 0x78c233434d826a 0x1db446a86da869f 0x10fa214c5450cf6) (w 0x15d4374855b16a6 0xf2c28b84df03c2 0x2c400284170b3a 0x1064438834f13ea)) (q (w 0xdd223cc39d0b42 0x142ce84290dd2 0x27d423380b10762 0x16cc2d0841905fa) (w 0x176c23c81b9073a 0xdd60a08aa48163 0xbfc05884c508e9 0xe7454387908163)))) (q (q (q (w 0x297c123871e8853 0x11d41a684290372 0x3fc08986db098a 0xe6420c85db0162) (w 0x2c62d9839d0f22 0xf24070834b0371 0x26a41a6869b0852 0x105428b81850a66)) (q (w 0x168439f85db098a 0x3fc05886db0732 0x45441d81130d72 0xbe42d983a30832) (w 0x2c640d84190162 0x1f2a0a1c14301dd 0x1cfc0c2c1930b3a 0x176c0f181b90b42))) (q (q (w 0xd2e20c80b10b66 0x19445986230f21 0x7342eb834b042a 0x5bc2ed81e30372) (w 0x10640f385b3124e 0x61410a434b8162 0x1cfc2eb879100ee 0x78c0dc81cd0b42)) (q (w 0xe742ed84190162 0x16cc36d85b30696 0x29fc0e088968163 0x2c040358663048e) (w 0x16742628827073a 0x19405885b70a4a 0x1a0420e418583b2 0x706580845302ae))))))) (q (q (q (q (q (q (w 0x2c40e0839d09a1 0x614645849d00ca 0xf2a0c2c5b70d86 0x30941ce85831272) (w 0x1942db85db0372 0x287c5354185830a 0x70603286ed0c5a 0xac0d381bb1989)) (q (w 0xd3c0dc8a350697 0xd3603285db000a 0x28d40b1c16307f1 0x18440d5434f80ca) (w 0xd3c0dc81ab8ff6 0xf242368389069a 0xe7403285db087e 0x133c24084770b42))) (q (q (w 0x29c4246806308e6 0x2c40c2859d0796 0x20c459e434d8732 0xbdc17f840087f3) (w 0x93c01f80f9111e 0x28d41a7809b044a 0xdf441181ab0372 0x10d41b6837f06f2)) (q (w 0x12140ab8063069a 0x11dc240848d099e 0x16741e585a114e2 0x61403280b10bb6) (w 0x26c2031c39d0732 0xf2a127c92d00ee 0x1fec50f8a8b034a 0xfec07c834a834b)))) (q (q (q (w 0x11b421f840f018a 0x9cc32b82010136 0x22b40d381810376 0x2c41e585150b42) (w 0x6940dc88b3146a 0x1940c28063124e 0x167400e80290bb6 0x26e1b684ce803b)) (q (w 0x26c015802f099d 0x22cc51a80b1003a 0x18c49381a50372 0x11ac2ed8065030a) (w 0x760c28063124e 0x29aa017c92708d5 0x18b40b686ed0ff6 0xbec28b406380ca))) (q (q (w 0x10f4326824e8137 0x291c28f8593086e 0x31651a84cf062e 0x374538809b161a) (w 0x55c0dc84c5022a 0x18c08a8871091a 0x28540178399073a 0xbe00e80b10bb6)) (q (w 0x316c20e84510285 0x374031c4810d86 0x16dc0ec8c910dca 0xbe00e802f0162) (w 0x5342c9824f148d 0x19401388ff157e 0x44c2ed81f10372 0x100c00e802f01c2))))) (q (q (q (q (w 0x28d4070801b02c6 0x23fc2ed81f10372 0x44c032801d004e 0xbc26784890902) (w 0x144447c401b8162 0x74072800508ce 0xbda04dc02f0036 0x77406285cd0c8a)) (q (w 0x39400284670b26 0x19401388ff01c2 0x25042ed81f10372 0x12340ab801b0912) (w 0x26c00e802f0162 0x26e24087488037 0x6c0ec80631921 0x16dc00e802f01c2))) (q (q (w 0x45c3f8401b8162 0x6c1d1818503ce 0x27d4157401b8162 0x760f1861114ea) (w 0x8b439c8b2d18a1 0x16842ce803f0c6e 0x104405f402f8bae 0x199409f86c480c7)) (q (w 0x1b6a05fc1530d0e 0x17e2062c76d0282 0x11e0288b33008e 0x5a049c2030125) (w 0x50e06b813f8b3a 0x720a6c66d0979 0x2b94263806501fe 0x10ac3fe80ee82c7)))) (q (q (q (w 0x19b414e41858f52 0x6ee1f5899e834b 0x80618c81dd0829 0x19d2127c66d075d) (w 0x4f409c87a903ee 0xa7635986d515e6 0x167417dc4c70f35 0x81407f86d5053a)) (q (w 0x1d4412d86b30daa 0x81639c8115021a 0xd2e3368c8b0b91 0x121428a8af10759) (w 0xd2c3ee8621073a 0x1d9c30282dd0796 0x43408a86d501fe 0xba428d434d8cda))) (q (q (w 0x322c07f87dd073a 0x1ce408a875104b6 0x322c14a83cb069a 0xbea14ac1150ea2) (w 0x1ce436a80ff01da 0x19d214ac295069a 0x4f409c87a90a02 0x4e635986d515e6)) (q (w 0x40209ec10d052a 0x4f609e859f040a 0x816076844901dd 0x19e028806705c5) (w 0x3f40e181fb1825 0xdc04f80991456 0x2f4033867502b6 0x110c0328a3f09c6)))))) (q (q (q (q (q (w 0x3bc098812d07a2 0x1d443da86fb106e 0x35c33686d508ca 0x18043d482050daa) (w 0x3b43cd8381027a 0x2fbc36a40678e72 0x1d4403384830d66 0x19e39c80ed0f36)) (q (w 0x1ea404cc1490ecd 0x7ee36a81390906 0x4e44b2406780ce 0x4e45f742058d66) (w 0x1b543a884830d66 0xc1c24687d0852b 0x1d9c0a484fb0962 0x1d4436a82950f52))) (q (q (w 0x19b43e780ed0f36 0xb8e25c81b8852b 0xb7439c80670529 0xc3c4af843a80cf) (w 0xe0423d8067000a 0x5e2033c009027a 0x4c43fe84310772 0x5243cd86950196)) (q (w 0x2372065c66d0f52 0x15b214ac7510962 0x2ac0ad848b054a 0xa960028009142a) (w 0x2dc4462815d10a5 0x1e2c3e283410566 0x68c536415d8cda 0x2854055817f02ba)))) (q (q (q (w 0x5763b380050012 0x304c0cc84450445 0x24454d806b02ba 0x1f4418382a50cea) (w 0x1d441298295091a 0x1e6c3c580671916 0x1ae36a876704c6 0x15b456e82d10f9d)) (q (w 0x56c3e883070916 0x174c19886b3091a 0x1ac0dc8be31592 0x285405582530daa) (w 0x322c3a880050012 0x1ae336876700ce 0x1b543b380d712e5 0x1433a88c5026a))) (q (q (w 0x1aca0aec7390f16 0x56e09a815b12ca 0x3cc01b84e30409 0x2450a80ab02b6) (w 0x1b5406b86d5000a 0x2450a80ab02ba 0x60439c8751000a 0x1ac03382710506)) (q (w 0x263c3e7406b8f36 0x322c51787dd0b22 0x1ce4066866d0d2a 0x1ac3cd806704a6) (w 0x3362cf87dc80d7 0x1ac0338c8b0b92 0x16743ee406b8cda 0x322c03585c901e7))))) (q (q (q (q (w 0x4f4495866d00ce 0x2dc495406b816e 0x50434a415b827a 0x5fe1b284d282bb) (w 0x28020ccc5910f9d 0x28bc63b81cf070e 0x1f3c033859d0796 0x3cc3b3813d0b26)) (q (w 0x1ac0ad826904a6 0x68e0f182e281e7 0x1f443598b350331 0x1b520ccc3cb0ece) (w 0x47c57d856d0196 0x137c0cc84830402 0x32e3b386011402 0x66636a8ac91389))) (q (q (w 0xb8a0e7cbe3145d 0x99405580670196 0x56c079878b04d2 0x2450a80b700d6) (w 0x32e336813d000a 0x32a0ccc66d0331 0x19b4035815b0346 0x1ce40cc81b88197)) (q (w 0x1ea40a8879b04d2 0x68e33686b30ece 0x13ec28b891f0f9d 0x28040f182ff0b96) (w 0x1ea43b381510346 0x32c24684810d66 0x4f40ad82690e72 0x32e33680f300d6)))) (q (q (q (w 0x1a543e7846517b5 0xbfc6098bd109f6 0x31dc39c84150922 0x14442e640f38cda) (w 0x11ec30080f305d6 0x1d9c24087a902a2 0x19d463b848d0d66 0x1ea43b381510866)) (q (w 0x31dc24684810d66 0x9940ad878b0196 0x285405b806b04d2 0x4f400480050156) (w 0x127c34a406b80ce 0x100411281cb0a9a 0x141439c8afd035a 0x1e6c0dc85950b22))) (q (q (w 0x167c02c40ab8cda 0x1f3c05bc4fb0e72 0xbfc60980390156 0xbf417b8b2903ba) (w 0x19d43b384cf000a 0x31dc24087a90866 0x4f4495878b10e2 0xba01cc66d00ce)) (q (w 0x164c55582fd039a 0x19c01c85a10036 0x4f403588710372 0x19b405b402f8cda) (w 0x1f3c01d81848073 0x1425582ff0072 0xd7c20b879b00ce 0x12043d484890826)))))))) (q (q (q (q (q (q (q (w 0xbdc59481dd1826 0xbc3b3806b05fa 0xbe0338c77027a 0x1ac01786570539) (w 0x862017c06718ee 0x1b5201cc66d0a7e 0x24457240998132 0x2de032857e8157)) (q (w 0x4f42bf40cb827a 0x123451d86b281e7 0x2441e5839d0c96 0x1b54033859f05da) (w 0x24607980810196 0x20404880ab0e71 0x1e6c36a80cb01e6 0x21c2bf4091882e))) (q (q (w 0x24409e8009000a 0x32e5e6857e8157 0xe74490891b0c95 0x4f40048005193e) (w 0x1b540fd80ca81e7 0x1ce420b879b027a 0x28fc12740f381e6 0xf2c1b384e30272)) (q (w 0x15fc0aa88c300ca 0x24407980ab07d6 0x19c09e80090826 0x2ae15d8c9a8123) (w 0x24609e80911255 0xc2424684810345 0x1ac0488067084e 0x164c32240f384ca)))) (q (q (q (w 0x28040794139884e 0xbdc09e806b0272 0xe42e440f3827a 0x19b409e80910f16) (w 0x4e4149802e8273 0x1aa017c0f300ce 0x19c079802f0526 0x1d443ee80e6805f)) (q (w 0xbc1a5406b8b3e 0x1ac03340f380ce 0x130a033c02f0122 0x19b45ad406b8cda) (w 0x4f633684fa8273 0x84a096c66d0259 0x19b410641518cda 0x56e336821082ab))) (q (q (w 0x17c20c2c66d0429 0x19b409841a38cda 0x4be336812e8263 0xd020d6c66d053d) (w 0x19b414d42018cda 0x83633682a0840b 0x21ea108c66d12b9 0x19b425042138cda)) (q (w 0x8663368ae2842b 0x180a000c0510001 0x1442fe424f80a2 0x6e633681b884c7) (w 0x235a134c66d130d 0x19b40ea42718cda 0xa0e3368c2883ab 0x17e2149c0510819))))) (q (q (q (q (w 0x144314429580a2 0x8be336822e8537 0x5214ec66d10b1 0x144051401580a2) (w 0xa7e33684608147 0x197a150c66d0b8d 0x1440e442a58cda 0x726336835880a3)) (q (w 0xe9a168c66d0669 0x19b404542e38cda 0x86e336821a8117 0xa42174c66d1665) (w 0x19b40c342918cda 0x4de3368136830f 0xd0a175c66d0b51 0x19b40e042ed8cda))) (q (q (w 0x11e33680468383 0x4b2049c66d0125 0x31c09642fb81fe 0x20e041863e8613) (w 0x28ba153ca73054d 0x243c3a041b38366 0x201c0788a22861f 0xcc611281a281e3)) (q (w 0x2604511857d0cf9 0x25c3304335826a 0x5d204bc7390e62 0xf2c0ba4341864e) (w 0xd0e2ce839f014e 0x2424c834108f5 0x2c121a0c39f0686 0x13c02a839f1036)))) (q (q (q (w 0x97410640558682 0xf3c274817484bb 0xe7c1a0804f00aa 0x1560ec8a2e809f) (w 0xd0609883b90861 0x1db21a1c53f145d 0x120c3d7434b8292 0x1b6c3b688730292)) (q (w 0xd142b181a4869b 0x27e44be41a5857a 0xd66032812e869f 0x28ba1bcc2250cd5) (w 0x21dc517437d979e 0xe1e03e87de86ff 0x167c1a4808500d5 0xd24517406b85ba))) (q (q (w 0x226429d8a3c8693 0x120c43b812f0733 0x1ac517887701e2 0x19403e80850b3e) (w 0x1a035c2dd08a6 0xbbc60e85710172 0x167c2d740078342 0x1ac0f182dd000e)) (q (w 0x70c1574007803e 0xb7200fc22104ea 0x2bac066859f0692 0x1fec536801f04a2) (w 0x6840038221000a 0xe241bd802a80d7 0x31ba05cc4bb08e2 0x311a066cc471576)))))) (q (q (q (q (q (w 0xca13ac933078a 0xb2c23182b1050e 0x33449940338342 0xcc05c8135145e) (w 0x120420c82550a8e 0x16542d08b9908fe 0x7c03582dd0b3e 0x8943fd8a6d000a)) (q (w 0x7e0d080070442 0x1b0c2ca8a8505d9 0xde411040338342 0x1f5a035c1a1000e) (w 0x165455d869b058e 0x31c06f803300d6 0x1fec1108225003e 0x8fa019c1a1000e))) (q (q (w 0x28bc019806b8266 0x7c07280050006 0x68400387fb0832 0x14001806a8067) (w 0x1c2429b815c8007 0x202c51786430006 0x106401980bf0fbe 0x7c07280df004e)) (q (w 0x12040d080070ff6 0x91c3b3400385ba 0x7e2558806800f 0x25a41fb8b8910f9) (w 0xdcc027887c804f 0x26429c860b11fe 0x271a013c01f004e 0x2e2c43e403380fa)))) (q (q (q (w 0x7c29b8099048e 0x9c425853f0372 0x26412389e30956 0x212c29f85370372) (w 0x7e255801f004e 0x9e3a081490d85 0x3f2035c34b0db5 0x21f205cc2d508ca)) (q (w 0x4d404e8a9d00ba 0x201c01985231866 0x12ac403833f0956 0x2762ce81288067) (w 0x842066c5b3145d 0x8b400a40df860e 0x384016828c81cb 0x4ce56e872281fb))) (q (q (w 0x28ba019c2470065 0x64c0d6415d9572 0x105c086892a8443 0x1ae417186b2847f) (w 0xe342c981c684ab 0x16841b680fd01f6 0x384271802d08ba 0x4d43ca8981100e)) (q (w 0x71c29084ba838f 0x64c0a841c7826a 0x9e0138748850f 0xb2e33e8397017d) (w 0xe1440385491445 0xe5c33e42d5838e 0xb5616a802d0f2a 0xa3407a8483011d))))) (q (q (q (q (w 0x4d416580e108b6 0xa72047c2d5000a 0x64c0e4822d0036 0x70c54781b9007e) (w 0x3b42c980a905ae 0x75c07d80fd0b42 0x3d4061833f0b3a 0x1e5416a813501c2)) (q (w 0x71c04788071302 0x3d4061833f03f6 0x1e5416a813501c2 0x71c04788071302) (w 0xe32047c1c708da 0x1ea427c836b067e 0x9c073853718da 0x212c4038795006e))) (q (q (w 0x26401981b881c3 0x38407385370a7e 0x121c4258807004e 0x1e54271848b0792) (w 0x9f4088804f014e 0x170a019c981011e 0x37405e84e30792 0x26043ca848b0066)) (q (w 0x1ac3d74033900e 0x138c01b807880d7 0x4d41d1827d0916 0x201c4c08795011e) (w 0xce21684830066 0x1b0a053c8730db5 0x6e2070c6a50276 0x91c0dc40f58102)))) (q (q (q (w 0x16dc0708c1881f7 0xc5409240e1893a 0x43c5fb40c18182 0x17c18c80f704fa) (w 0x1e54019808f026a 0xca02fc8071302 0xe410940f785f2 0x168413981bb1096)) (q (w 0x3b422a845f0e46 0x201c3ca810f0012 0x2604019831d00d6 0x15e426d839a81fb) (w 0x4442c987228223 0x38c4d0411181da 0x2c4088806a81c7 0x2e4099411181da))) (q (q (w 0x201c3ca8035026a 0x1361b2804c8173 0x1344258039145d 0x44405c80c306be) (w 0x2c407e80e304e6 0x3dc17f831d00d6 0x2c00480ed100e 0x1e544c0810f0182)) (q (w 0x79c02f81350066 0x70c2a840098066 0x3040068035155e 0x9f408580dd017a) (w 0xcc04781350012 0x17c40389810f2a 0x3413280628013 0x2f42e1803506be))))))) (q (q (q (q (q (q (w 0xf2403c810b01ba 0x2402e806104fa 0x1e544c0880700be 0x26019808f026a) (w 0x288a005c42d072e 0x26004800b0906 0xe42005c53901c9 0x4f2000c0010c72)) (q (w 0x9040dc403385fe 0xe60b181b8806b 0x1362b082c10e01 0x1ab202ec5bd13b1) (w 0xd040bc405f891a 0x7600e81b880c3 0x10ba031c4b31141 0x940dc4079834a))) (q (q (w 0x32ac0778782804b 0x1e2403087a6811f 0xa7c0dc4061811e 0x1845288430811f) (w 0x2e619081b880c3 0x9fa060ca8b0371 0x37644680c3866e 0x98c0388109114d)) (q (w 0x83415f81970c2e 0x1982071c25b111a 0x2aea072c72d04be 0x27fc39b40dd81ba) (w 0x1e606b807881ef 0x28ba033c0670c7d 0x8bc36a40fd8846 0x6f2085c6c51552)))) (q (q (q (w 0x3ac36a410f8482 0x59c0b281848223 0x1ce429a8736824b 0x58e5738a2e8267) (w 0x3da0b2c53b0e6d 0x5e64998ad5027a 0x65e16f831f1559 0x39642b80e50e79)) (q (w 0x1b0c362830707fd 0x35c02d872c834b 0x1a041fe878e80b7 0x6f628e838a8377) (w 0x144c1ee81810499 0x14941f18581155a 0x1cc45c987ae8387 0x2e4c3c841c78f5a))) (q (q (w 0x1d6c3a2878f0e5a 0xc1c26d892283f7 0x9061f982138af2 0x190c425855d00ad) (w 0x2a442d86be80af 0x20e0428082849b 0x1e4212fc4f70d0d 0x10cc3a242639406)) (q (w 0x2fe2132c6630e92 0x1a8a13ec67907b2 0x9fe182848d05d6 0x68a14ec0d3049d) (w 0x9942cf827d04fe 0x12242928407044a 0x2aec483873e853f 0xa76083829c857f))))) (q (q (q (q (w 0xb0640f85b70185 0xb2e3de873d0fae 0x62c12781090841 0x8d44a680cf01a6) (w 0x19ec12d82bd0462 0x135c39f87070f82 0x167407240d38b6e 0xb2c06987470b3e)) (q (w 0x167c132829f109a 0x1504084829c81a7 0x1e44517821f111a 0x34c375872d140e) (w 0x16dc2cf854309ae 0xd0a069c29f04ca 0x98c33440e58b6e 0xa7c0e380d301ca))) (q (q (w 0x133a069c59f04ca 0x28ba084c5250c0e 0x6dc1a3418b8832 0x1d2c04685430476) (w 0x1d5c188830d0dc6 0x178c0c582110a7e 0xaac08487570af2 0x167c3a287550e4e)) (q (w 0xb0455d41b781a6 0x84639e87d70f7a 0xc9414c80470549 0x84429f8c550402) (w 0x1cf43eb825b060e 0x11e3de87030f1e 0x6d411d81ef0755 0x15e41348abb1742)))) (q (q (q (w 0x1ccc36f873f060e 0x6c448a41ef8b6e 0x150c18183010476 0x1f0438382bd011a) (w 0xaf440f8907027a 0x42402380e503de 0x167c069808d036e 0x34c08481fb0a86)) (q (w 0x6dc08481c70b3e 0x1d22023c59f01a6 0x11c3a887450d02 0x3960c487ce81a7) (w 0x272084c48d147d 0x62439c8109098e 0x6c606980470b3e 0x167c39681870139))) (q (q (w 0x11c0d8878b0f1e 0x1f4204ec0d30b6e 0x6240728aab01be 0x27406980470b3e) (w 0x6c42cf81fa8363 0x6243c1409d813a 0x11c069809d0f52 0x14e419c40478202)) (q (w 0x1ada04ec7550372 0x4a406b84a309c6 0x1d5439e87ad0b3a 0x11c1ce81fd0b3e) (w 0x62627183e481a7 0x2b740d8c13d0e7d 0x7f42cf84cf0312 0x34e0698047073a)))))) (q (q (q (q (q (w 0x32a0c4c6bf0251 0x35c25186b7021a 0x2694007859d0252 0x1cf43d687cf013a) (w 0x13c1ce8c910eaa 0x16741fe8128813b 0x216c2ce8188836f 0x2740db87490e62)) (q (w 0x404023859f01a6 0x1d7c0db876a808f 0xcc42864047808e 0x120c24084f907ca) (w 0x4f204ec54708fa 0x27402340d387ca 0x1e3c0728754813b 0x62610d873881cb))) (q (q (w 0xb0c30e80711475 0x4dc1738233046e 0xba43998739057e 0x9541f2810505ca) (w 0x13419540718b6e 0x198c0c581f70d0a 0x1c9c29b80d7146e 0x622026c7450ea2)) (q (w 0x14dc08441378b6e 0x16dc09b8a2f098e 0x3942ce8129009a 0x426023859f013a) (w 0x4de3968a070d7d 0x1674094804d0212 0x11c2cf809d01ca 0x4dc24180708213)))) (q (q (q (w 0x1674094804d0212 0x11c2cf809d01ca 0x7f42a3404d8202 0x151c27f899480e3) (w 0x11c026809d873a 0x291c241830e809b 0x38a072c04d008e 0x4b4098810700ea)) (q (w 0x1ca42ce812901ae 0x1b9c26b80e50b3e 0x1343ad876b0e82 0x11e023809d0202) (w 0x9c40e859f0499 0x13602381490012 0x1d61ce81fd09c5 0x38e1b383f1078d))) (q (q (w 0x402072c39d09c6 0x120c216404d809a 0x136023804d020f 0x220c12381bd0aad) (w 0x15e427c840301ce 0x123410a876d0132 0x1d6c3af880709c6 0x1343b580530e82)) (q (w 0x14c072804701c2 0x4040238807009a 0x42624180528133 0x11e02680470132) (w 0x1361fe81bb0f9d 0x111c06f80790e7d 0x266112801480f3 0x316209bc0ed0251))))) (q (q (q (q (w 0xe1c4b64189820a 0x1c9c6238059096a 0x6de3a287550e92 0x7442d685a70789) (w 0x11c2d085b7145e 0x123435141bb891a 0x6dc2db81bb0312 0x242428a81cd071e)) (q (w 0x11c1e5852503d2 0x6ee1758754836f 0x9fc13a41bd836e 0x894123827d145e) (w 0x7a40db82970b02 0x6f42db80470796 0x11c1e5856a836f 0x1a043a241b7836e))) (q (q (w 0x198a0dec1b70ea2 0x12141d6808102b2 0x6f42c1839d0a2a 0x11c0db83cb0ea2) (w 0x6f620d84ce82b3 0x562041c0910106 0x39c3a4409181ce 0x2140de40918122)) (q (w 0x5fc267415980b2 0x4a41b88ca9082e 0x14d411781870fd2 0x56409982bd0106) (w 0x14ac64b87e30bae 0x32043ee804f0796 0x20e0db80470122 0x62a048c4c70251)))) (q (q (q (w 0x2b7456a41598106 0x5646238c6f060e 0xe820bfc083008e 0xe7428a851d060e) (w 0xf2c3aa87d7030f 0x2e3a0c5c419008e 0x6de02c8b910a9e 0x13c11f83710dc9)) (q (w 0x71e2778128837b 0x71c0de8b350d49 0x6e41ce8515036e 0x1d5c3a785790a7a) (w 0x62c20c80470796 0x566041817f02b2 0x8fc49583e509e1 0x4a41b8816f082e))) (q (q (w 0x1e602782bd00f2 0x1cfc58c83070755 0x146c28e81b700f2 0x5642c1839d0a2a) (w 0x106402383cb0316 0x1eba03cc17f0106 0x5fc03c8749030e 0x20c20c80470796)) (q (w 0xf2c58d8a2e80f3 0x1e40418419008e 0x62424b86b680f3 0x1e41e58909039a) (w 0x1f5c3aa80471922 0x20c64b8a2e8107 0x1a4a041c0471922 0x1e20acc6b10aba))))))))) (q (q (q (q (q (q (q (q (w 0xc2407c417f8902 0x118c082811b0176 0x15ec2ac803d0a4e 0x1a6c1ef81a3044a) (w 0x1ae41f982b3058e 0x8040dc80030eae 0x1ae408282e50e7e 0x31bc29e848307ca)) (q (w 0x5fc3ab87cb145e 0xf603c8083008e 0xf4517848115f1 0x1e42298079008e) (w 0x3102041c0cd007b 0x120c34c86b7065e 0x1d5434c80ab0e7a 0x14741d040ab80f2))) (q (q (w 0x19e41ec82250ab2 0x2ac2ae83df0d6e 0x1d5456a830707e6 0x1e401e85b3008e) (w 0x1fcc2bd40ab8106 0x15e4542866b044a 0x12fc49784e48177 0x85c23e8547102e)) (q (w 0xe7455988c30a36 0xacc155800307e6 0xf9410080470796 0x14f40dc80bb0aba) (w 0x16ec023874f188e 0xf4055808300f2 0x14ec120868a8177 0x37c2d982c70d26)))) (q (q (q (w 0x46e2d9821281f3 0x1140f587850c39 0xe6409782e718e2 0x46c1f98405179e) (w 0x2ec18385b31576 0x11c03c803d0106 0x37c05582c50586 0x2ac05d80f90aba)) (q (w 0xf403c80470106 0x1f742dd894a808b 0x11c01e80450106 0x199414784ca807b) (w 0x150c2c0862f000e 0x1a9c1228c36800f 0xbfc17381050b02 0x242450581cd000e))) (q (q (w 0x30643a083cb03d2 0x28ba003c047007a 0x1d7a022c03d1832 0x1db401e80070902) (w 0xf460c8163007a 0x2b940944007808e 0x138c52989430e52 0xe743538065113e)) (q (w 0x1d0407f81050afe 0x11c022893315ce 0x20643944079807a 0x146c28a81cd036e) (w 0x1d041e58079073a 0x24cc573876b1832 0x1d94022853d0372 0x1a9a03cc047007a))))) (q (q (q (q (w 0x20e3a081050906 0x120c28d83e51755 0x1e43af8083073a 0x1c2dd80451266) (w 0xf2c01e87411832 0x5643d34007808e 0x116240805e807b 0x1c9a02fc00705b9)) (q (w 0x302404d40798376 0x1c9c03c875109e6 0x1d3c076812900be 0x1c02387550eae) (w 0x26e509895080f3 0x12343eb897703bd 0x414170805f0136 0x204203cca2f00f2))) (q (q (w 0x1640c7890107a2 0x16c3508ab28137 0x242055c0ed0252 0x2ee39e809181da) (w 0x35c24083fd0e61 0x2ec0768129025a 0x3e6003805f00f2 0x17c07c80910e7d)) (q (w 0x6e203cc00700f2 0x2e3c0dc407d80fa 0xe94024800081f3 0x606a8b710782) (w 0x3ba024c00701d9 0x34a06ac74918d6 0x16ec02480d50906 0x17c393875500f2)))) (q (q (q (w 0x1b92024c07907da 0x24ac2bf8381010a 0x6e462380ff009e 0x1c9c048874f0a7a) (w 0x124003804705ba 0x121424d852e80f3 0x246292839d099e 0x34e3eb8c9715aa)) (q (w 0x35615e8165140d 0x8020b1c24714c9 0x34c16e80d504fe 0x1c023804900f2) (w 0x1a8424d834e82cb 0xe740768525099e 0x1c023816502ff 0x12041fe8c8082cb))) (q (q (w 0x34c0b280ed0252 0x59600380470092 0x120c16e83e50361 0x3b409483fd0f5e) (w 0x1c02380d302ca 0x14ec35440d38092 0xb7406a8ba082cb 0xb745c9813281ab)) (q (w 0xe04042800e830f 0x626027892b0afe 0x62407f82dd0175 0x1f2456a853d0372) (w 0x1e406980d50177 0x35602380070092 0x2da0c4c3fd10b5 0x62e2638ae501fe)))))) (q (q (q (q (q (w 0x3b409481891741 0x1e406980bb05ba 0x2ee02380070092 0x3b41bb8b970af5) (w 0x3541ce8b990726 0x1c0698079008e 0x61c03c40bb8176 0x2ec64b800701a6)) (q (w 0x28ba024c049008e 0x12452b40799266 0x1d04082897a8177 0x17c055812c81a7) (w 0x2ec2da876d01a6 0x12400380190e82 0xb4c0c7813680bf 0x1d7c3b5800700be))) (q (q (w 0x3b42fd405f8092 0x2ae00c839d0232 0x2ac28583eb0c35 0x2ee00c839d1566) (w 0x1c05d893300bd 0x16a02fc0470092 0x4b4076812905ba 0x12402f80070106)) (q (w 0x2acc05583e680b7 0x17c02d8019076a 0x1e0248007008e 0x204a024c3df01e1) (w 0x28bc0a4813b008a 0x1c2168483000e 0xfdc5c381b8808b 0x201c6408c6d0a7a)))) (q (q (q (w 0x524022810703ae 0x72a022c007008e 0x67c4d0842513ca 0x293c018824b059e) (w 0xb4c01682490812 0x2a45b88a5307a2 0x32ac32980c7024e 0x201c3ca8765026a)) (q (w 0x20743b5875f088e 0x14c0048c5f0eb6 0xb60038045008e 0x6405583eb1565) (w 0x201c0168a2f01c2 0xb60228007008e 0xb400380450211 0x27c234875e805b))) (q (q (w 0x20412387df1982 0x14f407883f70372 0x1d940168ae71266 0x1c09a80450ed6) (w 0xb602a8007808e 0xc637987a30029 0x19aa022c1250029 0x1a2a029c2b9046e)) (q (w 0x2b44a4405b88ca 0x38c49588c3028e 0x138c086836713da 0x17e059839d026a) (w 0x20e1e78a0f1411 0x27e1fb808104c1 0x2ae39b853d01cd 0xa6a056c3570e6d))))) (q (q (q (q (w 0x1cc10681ad04f2 0x160a021c0430326 0x10c09840738796 0x3b420f4043825a) (w 0xe041e589de8177 0x24ac2bf8a9f0102 0x1b62040c04f073a 0x59435840d387fa)) (q (w 0x38629a80fc81ab 0x69a082c6d50da6 0x78c0dc41078406 0x4360d081b88213) (w 0x6e2042c0850371 0x80c04341198336 0x49610e81b8810f 0x6e2093c2450371))) (q (q (w 0x80c3f1412d8446 0x51e10b81b8826f 0x6e20b2c2430371 0xf540dc41879152) (w 0x63e0ce81b88313 0x6e20cdca950371 0x1fec0dc419d939e 0x6864fe81b8833f)) (q (w 0x6e20d3c9110371 0x2cdc0dc41b196fe 0x6ee52f81b8836f 0x6e20decb250371) (w 0x80c0f441c798f6 0x74660e81b88397 0x6e20efc2031381 0x12c0dc41e383ca)))) (q (q (q (w 0x79630981b88097 0x6e20f4c2031345 0x28040dc41ef855e 0x7f643881b883f7) (w 0x6e2108c2a70371 0x22240dc41ff83fe 0x8562b481b88427 0x6e210bc4af0371)) (q (w 0x24c40dc421b87ea 0x87e2b881b8843b 0x6e2111c44f0371 0x4c0dc422f8aea) (w 0x8c615481b88027 0x6e2119c4df0371 0x7c40dc4235941a 0x7860f081b883e3))) (q (q (w 0x6e2057c0af0371 0xa3c0dc4237859a 0x8fe25a81b88477 0x6e2087c10f0371) (w 0x6ac0dc41918322 0x90619a81b88357 0x6e2121c2030b05 0x80c03940038006)) (q (w 0x27e04f81b880e7 0x6e20e1c2030385 0x58c0dc40838106 0x6e6004881c82c7) (w 0x7120aec53502b9 0x4cc27341c58a52 0x111c07686ca8267 0x1b3436a80e1076e))))))) (q (q (q (q (q (q (w 0x1c55486d30db2 0x201c17540e1852e 0x58e29286c502c6 0x72c0b1887701cd) (w 0x1c36c86c30796 0x2a8c0c6416381c2 0x1b341358807032e 0x121417585250d8a)) (q (w 0x1b6407081630d8a 0x1c0d240e1800e 0x2045c88b5c82c7 0x58c135880707ee) (w 0x1c36286cd009e 0xdfc00386d50db6 0x1b4c0708ab902ba 0x442040c007052e))) (q (q (w 0x38636286d305d6 0x384088cb930db5 0x38600386c50d86 0x3840aec4811571) (w 0x1b4a070c0070102 0x3ec0a940eb81d6 0x21dc12080d90aba 0x1b1407586d5145e)) (q (w 0x204070815d026a 0x5741ab40d9800e 0x20400386d301b2 0x36662f825e8103) (w 0x20600380810db1 0x123435840e180aa 0x14d424686b281d7 0x31fc06b84a301d6)))) (q (q (q (w 0xa5c0408593002e 0x1b4c29a86d481d7 0x3ae0708c8101d6 0x3aa0aec2bb0951) (w 0x2c6c07040eb8902 0x1592075c3cb01d6 0x62c00b415f82be 0x5c17d80ca82c7)) (q (w 0x65e4e58016831b 0x3ae04080eb0239 0xfa41ca81c70ab1 0x164c04041a58a4e) (w 0x71c14b8162838f 0x13d453e41cb8d86 0x80e04081d906aa 0x80c1af823b0ae5))) (q (q (w 0x6940e5825b0796 0x90c07581c70102 0x153c0d341c78796 0x71c08e41a78a2a) (w 0x3ec04f41c78102 0x3ac0e38073100e 0x27e040811d052e 0x2e42a382d9077d)) (q (w 0xf2c1f981a50b16 0x474075809f0102 0x20408e80730102 0x1b0c623802c80e7) (w 0xbfc2c38aac805b 0x265c12c81270abe 0x27e48484cf039a 0x2aea05cc78501b9))))) (q (q (q (q (w 0x2e429d87b10186 0x164c00b80d7111a 0xf2c12d809f18de 0x28bc4998877052e) (w 0x1cc04081d9005a 0x534425402d81d6 0x2040ec802d03ae 0xb6040811d00e6)) (q (w 0x2040ec807306f9 0x76403c402d805a 0x1a2a03cc0730102 0x56429d86a90aba) (w 0x27c5f78876813f 0x311c2c9801702ba 0x20414b807901c2 0x474016807301d6))) (q (q (w 0x4d42c240738102 0x204075802d00e6 0x1ce02386c2805b 0x1b6436684470215) (w 0xb4073807280f3 0x27e2ce802c8103 0xa5c03985b700f1 0xa5c00b802d008e)) (q (w 0x2743844079813e 0xb40238423145e 0x17c00f407980f2 0x26043668a2f0e12) (w 0xb4023842300f2 0x1c242418240803f 0xb4023801f01fa 0xbac36d401f80f2)))) (q (q (q (w 0xa5c36c891701be 0x11c36286c300bf 0x116434e4079805a 0x17e02f86c4813f) (w 0x27cc05cc8c10689 0x1b3402f81b9088e 0x17e14b86d9122e 0x27c36c84970221)) (q (w 0x10140f28470813f 0x4ac004813502a6 0x1b1402f809f026a 0xa5c36c89170d86) (w 0x7e00f802d008e 0x7c36a842305a1 0x126202fc02d008e 0x484260409f873a))) (q (q (w 0xe7403840c3860e 0x1e603c805e80e3 0x212a06ec0710f1d 0x39c29f898100ea) (w 0x1e400f805f004e 0x1cc0164027805a 0x1d606186da80e7 0x30e24984e10aa5)) (q (w 0xa5c48b80750d89 0x37409a80c30b6e 0x9c03980810a7e 0xb4023805f00f2) (w 0xb40238ac7003e 0x19ea00fc02d0b22 0x1b6c05381450aca 0x3ec6604027826a)))))) (q (q (q (q (q (w 0x1c082402d880a 0x1b041f781b2808f 0x11e0238007003e 0x17e00f859f0d81) (w 0x11e0238073800e 0x11c2ca801f0265 0x2aca023c047023a 0x3d404b407590de)) (q (w 0x167c00f873100ea 0x6a43664075808e 0x7c0548369000e 0x1d4054859500ea) (w 0x167c0544079803e 0x1d603a8079003e 0x11e03a809d008d 0x7c3608593000d))) (q (q (w 0x2acc0d385fa80eb 0x11c03a83cb073a 0x29f42a585b080eb 0x2e841aa84270566) (w 0x289c28a81470ae6 0x1cfc03a8593073a 0x1c1da81a50a06 0x1ca439380470d82)) (q (w 0x47400f83530796 0x164400f86c1000e 0x1d400386c080eb 0x149404d4075803e) (w 0x2fcc36c8059010a 0x16409480f9044a 0x1b6403a80470b42 0x1e600386c30d8a)))) (q (q (q (w 0xfcc240811b0db5 0x1b1436180790d9a 0x165402380070db2 0x1e603a82dd00ea) (w 0x1d603c859f00e9 0x1b3203cc3f306dd 0x54a040c36900b2 0xb441689ab08c6)) (q (w 0x1b64362808107e6 0x2a40238009026a 0x167c003801f00ea 0x165400f80750152) (w 0xb600f80750152 0x1c00f86c106ba 0x2aa023c00700be 0x1c9c016811d0b22))) (q (q (w 0x21a016c047003e 0xe74267841b01c6 0x1654016405f809e 0xf6c32e402d808e) (w 0x1b02023c6c9146a 0x21dc517801f170a 0x1e0398007005a 0x3da039c1610255)) (q (w 0x1542ca802d003e 0x1e0038591000e 0x260454b401f85b6 0x27ec1ce87670ebe) (w 0x4241e582330a36 0x23fc54b402d800e 0x6ac08980291302 0x1d7c00c801d025a))))) (q (q (q (q (w 0x1c084802d0ece 0x199452e880e8053 0x6a411f81bd100e 0xa40ff876b0ebe) (w 0x303c0474029800e 0x193a02ac007005b 0xeec1b180170036 0x20600d812e80eb)) (q (w 0x119c01c80ff002e 0x42439c802f0daa 0x216c047402f800e 0x154003898100ea) (w 0xe3c1ce8a2f005e 0x8cc4fd89810a36 0x1c01481090796 0x1f2415e808e805f))) (q (q (w 0x260401780558e6e 0x4241e5823313f6 0x5ca017c0070052 0x20c1e980c1010a) (w 0x1c0848231073a 0xb6003802d00eb 0x20e4c583630b2d 0x3b436a80390f35)) (q (w 0x5a042c0070e72 0x1cf436c80ed0072 0x15400380850106 0x2604318816b005a) (w 0x4242dd89fb0c1e 0x1c517802f0052 0x26040d1402d803e 0xbfc10e8113044a)))) (q (q (q (w 0x8cc19e82f505fa 0xa4084802f005a 0x940ff4029800e 0x193c3c44025800e) (w 0x19451780250f4e 0x146c0cf838f073a 0x7fc08483cb0322 0xa416e80070052)) (q (w 0xf2c16e8074804b 0xa6003839d0182 0xb6003847708cd 0x1c01685cb0169) (w 0xf2c10982330a36 0x9408e80070212 0x942ca80290fba 0x1a012c0290fba))) (q (q (w 0xc5c003402d84ce 0xe60ee8006805f 0x1a02ac1e7000d 0x45c00340758212) (w 0x21608a80068107 0x1a043c113000d 0xbe4003408f85ea 0x26e17b8006812f)) (q (w 0x1a04ec31d000d 0x9bc00340ab85fa 0x30618d8006816b 0x1a061c3d3000d) (w 0x67c00340dd8312 0x386533800681bf 0x1a071c50f000d 0x298400340e79372)))))))) (q (q (q (q (q (q (q (w 0x3d600f81d481d7 0x1a07bc1b1000d 0x6dc00340f99652 0x4160dd800681fb) (w 0x1a084cc05000d 0x2e6c003410b83be 0x44e62180068223 0x1a08ac439000d)) (q (w 0x105400341178896 0x4860fd80068237 0x1a093c1fd000d 0x155400341298422) (w 0x4b610980068257 0x1a099c215000d 0x87400341459502 0x53610f8006828f))) (q (q (w 0x1a0a9c467000d 0x133400341599482 0x586111800682bb 0x1a009c013000d) (w 0x8d4003416b8466 0x53e0a780068313 0x1a0cfc1f1000d 0x27d400340af815e)) (q (w 0x43e0878006834b 0x1a0c8c191000d 0x7400341a798d2 0x7600f8042800f) (w 0xeda00fc18703dd 0x1b4c36c8aa9088e 0x5e451740438daa 0x23c17f83c30162)))) (q (q (q (w 0x61e1e581330052 0xc8c091811f0141 0xcfc24381888143 0x3409281bf0142) (w 0x54c0d28a9b045e 0x5e2050c0070242 0x31bc49980d50626 0x21c1e180b1145e)) (q (w 0xf2c09981870142 0xa403a8025021e 0x47e0a2890881ab 0x5c091c1a317b1) (w 0x3fc0a3822501da 0x2ae04780ab05fe 0x30c407383270225 0x4940ce81190026))) (q (q (w 0xb405a822f09fa 0x9408780d50156 0xd640cd402d80ea 0x284009401f803e) (w 0x12c0d0807d024e 0x2604403808701ee 0x43c03a80290f2a 0xb6016804b804a)) (q (w 0x1f603a80a1024d 0x5c050c2ff0245 0x119420f80608157 0x23c14485b10882) (w 0x41411280ab022e 0x78403e80ff010a 0x2e9c13d804b0266 0x5c08780750052))))) (q (q (q (q (w 0x9408e891f0b26 0xf2c0c8402d805a 0x1d40938115029a 0x67c08682b08097) (w 0x47c19180e102fa 0x41401a80e3011e 0x4ac0258083010a 0x94016807503a2)) (q (w 0x1b0448386c4804b 0x1d6c6108764805b 0x3f201ac76b0e52 0x123a025c00d0182) (w 0x120423e8a2102ca 0x4b4094800d0112 0x54c0d280070752 0xf2c01280dd00ea))) (q (q (w 0x1d40a940618052 0x78a030c061000a 0x62203ec0e7064e 0x8409281f90906) (w 0x484240807d0026 0x1840128075000e 0x8601686d88027 0x4c03a83cb1109)) (q (w 0x18603a8884805b 0x18419e80a1011d 0x4c07f8105044a 0xb4076801700ea) (w 0x186043842c805b 0x4a03ec0090785 0x2fa009c02d00c2 0x20f2016c67d02be)))) (q (q (q (w 0x3643b540338066 0x69c1e5890280c3 0xc0038127022a 0x28603a8013004a) (w 0x18b40e08457025d 0xc04380850106 0x3fc0148013004a 0x20c31d40038142)) (q (w 0x4f43e74013810a 0x2a6a012c7390ece 0x12c0c781651256 0x6941d880070006) (w 0xa6093807502a6 0x12e0d283b11255 0x340fc84eb0249 0x5ac0a981a50242))) (q (q (w 0x3600180750052 0x2240068165031d 0x3740a980050096 0x1d40938003000e) (w 0x8da002c0030202 0x69427e822f038a 0xc0028217024e 0xcc047400580ea)) (q (w 0x1d400786e102e2 0x1e0028083010a 0x94408d859d0155 0x14082822501fe) (w 0x1c0018075015e 0x3654c8a2e800f 0x5ec00f400f8db6 0x214041810502fa)))))) (q (q (q (q (q (w 0x14001821b01fe 0x8200fc075000e 0x3ec2ce80170542 0x1407f8105044a) (w 0x7c0018075000e 0x214041816c800f 0x35c453806501be 0x21c51180af02c2)) (q (w 0x6e400280ff0006 0xc08080070152 0xc2c880030b3e 0x26f2002c0930007) (w 0x4dc1e1803f0036 0x940e680050006 0x1e17f809d02ae 0x9cc07585110501))) (q (q (w 0x5a003c0070136 0x22ec3c8401f97c2 0x31dc39f87cb15ee 0x860588c4b0b66) (w 0xca40ad80a507f1 0x845174025845a 0x4dc014c3cb0c42 0x25c2003c0070006)) (q (w 0xc3b287290326 0x289c09b80248067 0x28c396404b8796 0x12c36f873300eb) (w 0x8b41e58093144e 0x289c019822d050a 0xce1e580070006 0xcc5968ac90309)))) (q (q (q (w 0x1c0018a27026e 0xfc00b40338796 0x13cc00187291176 0x289c3b2876b0eb6) (w 0xa025c3cb000e 0x2d8c3c740858ffe 0xf2c51380851696 0x12c0038003045a)) (q (w 0x1ccc56b8014810b 0x1c5138137010a 0x8b401981670796 0x12c55a80030096) (w 0x3cc0a940158006 0x1c0018137002a 0x18840104007835e 0x1c01440158796))) (q (q (w 0x3d2003c003026e 0x1a1a010c1ed032a 0x1c5426780c90076 0xc495857f00ca) (w 0xce06b81d28053 0xa4523804b8e2a 0x1b140038039149e 0x1ca2014c0030e52)) (q (w 0x289c3ad8c550066 0xf2c00186c50052 0x13540014029800e 0x133c01d86928067) (w 0x24ac2bf8065148a 0xe428f8033004a 0xa40038137039a 0x225400140258006))))) (q (q (q (q (w 0x1dc02d820e8067 0x8b424481db0066 0x1ec402240338006 0xcc59e819300ee) (w 0x4dc1e58025144e 0x14014822d000e 0x1940ae40258006 0xce00184ad0afe)) (q (w 0x7340198ad70e09 0x14014822d026e 0x1d2019c0250006 0x1b7c3998033144e) (w 0xa411683cb004a 0x60a012c003000a 0x1b043698029045a 0x25a012c003004a))) (q (q (w 0xc116840105fe 0x1262012c029004a 0x12a014c39d0b26 0x1b5400380291592) (w 0xc09b80f30e72 0x30043c84025804a 0x1cfc41486db0f96 0xf2c04985b30c42)) (q (w 0x95c15a82048053 0xc01280288067 0x1db4013806a804b 0x142d981af004f) (w 0x2f3a003c007004a 0xc0038a2f0122 0x28bc24a8bce804b 0x961e180250006)))) (q (q (q (w 0x241c4d782950359 0x281c3c286eb0066 0xa60378077148e 0x2f3c5728495002d) (w 0x2f4c33d40338006 0xa01cc6f10f22 0x2b940e9403b86ae 0x1e245e986728097)) (q (w 0x2d24025807700d2 0x940ac80030076 0xc1ad83cb000e 0x8f2012c003015a) (w 0xcec0da81eb0ec2 0xf202dc90511e6 0x1d944bc813b0282 0x94003803b007b))) (q (q (w 0x3c4046805a804b 0x941ad403b8a86 0x186401f40258006 0x24242c081cd0786) (w 0x312a01fc3cb0006 0xfc037c0b115ca 0x6c1e140758bae 0xa0a03ac0750037)) (q (w 0x133c0e68997044a 0xc4848503010b 0x23e1a8806f0113 0x1dc03485030071) (w 0xd440018075011e 0xe61e581590b66 0x24456b8089007d 0xd442eb80030e7e))))))) (q (q (w 0x1c01285b30796 0xcb400d803e80eb 0x175c03a80390db6 0x1c01281590b66) (w 0x1574237401b8796 0x16cc062806b014e 0x9400d81af0073 0x2dc0aa4007800e)) (w 0xa8c465401b8006 0xc5e7801b0416 0x6e51787650da6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,149741357020423905917107242232180251967502),(1,46),(2,16108011642),(3,1035927981934198899),(4,1761313),(5,279804674422274725315143262222),(6,127001982517278),(7,138553968148510),(9,126454240165990),(10,623996742056120848916683841583),(11,14362787926),(12,9597501504),(13,5050889490275482730603929307267104),(14,34458186136019935823126550),(15,7896134305130779893792),(16,18278913334047361019040249421735706658),(17,8301854571868054609943),(19,138555176222753),(20,337594339298160581452152630247813785313295),(22,136904298397729),(23,16980091061),(24,4543532127043234922303967314829326),(25,5111736727550099111331288267874318),(26,614087780321054724360180858911),(28,1135039605503844385),(29,40045082602351555920506978289672511502),(30,1085493960878858271),(33,74962256289190365780172830),(34,272377034186566954412201467918),(35,7600707138841781592094),(36,8892344067253883641887),(37,9187298234078255636494),(38,9150666037726714454048),(39,1695883),(40,272377034186562443665748516881),(41,508942495712092192),(42,1400971),(43,1085480765128712223),(44,1035928528602734689),(45,18611281170319787469933089442651832334),(46,37783470306988181324013624),(47,1139537713210376239),(48,614087780616310746167160340535),(49,5030413953260953513727277339492377),(51,1080964525144981616),(54,4169428079254035619857),(55,76166865052707966421295118),(56,132506655137999),(57,1085491215523258398),(60,1085491219147260046),(61,1116992767172804638),(62,1117019163639832609),(64,7932653957673340100634),(65,1269899),(66,9335137962820775567374),(67,1286299),(69,8338838108917807308814),(72,16980517071),(73,131956831371311),(75,12617859226),(76,3590258876880532227482329226141710),(78,16980091037),(79,963884130046722163),(81,2494983993135695768517623094181919),(84,12214255649),(86,1035927978041065519),(88,138552894513267),(89,13892771987),(91,13892796431),(92,76171476765780980680556574),(93,100065759608855),(95,10201727009),(97,13557194866),(101,7637645648690816483359),(102,8389550190),(105,1116946039740563486),(113,100617327837352),(114,127007485829265),(116,123147517157401),(117,13557530771),(118,1761394),(119,6510280736),(120,132500815093791),(121,131951261253742),(124,139100369076378),(128,1892466),(131,1035927981128998959),(132,1008892638596743264),(133,57128497300358411217584175),(136,1135006074090520730),(142,2039922),(151,17594266632206),(152,17594266599438),(155,131956831281199),(156,4464575984431777832985),(159,15503638614),(161,1040431573171953687),(165,16979787809),(167,117661637206151),(168,495422350444249102),(172,16175087789),(173,495422350444281870),(177,7896138808729803161631),(183,94018043199622),(185,124804368777350),(186,15168299147),(187,1135007169373913142),(191,1139543212312617074),(193,770172164820566063),(197,932292955312750623),(198,64685169121114547500081174),(203,7896026203895711924255),(204,72543149739887109530312736),(210,12148097178),(211,100617327558790),(214,30790016876566),(215,2072609),(217,13893034094),(220,704545),(225,626472622171589604514345148463),(228,8855446028771687522337),(231,131955220758575),(235,126458870415393),(237,4169256924873861881881),(244,797231153564221487),(249,85214298890254),(250,139104395567159),(251,139103321661585),(256,35738154893344),(262,30239925518358),(263,9335174016365329604686),(268,72846488431799445993488416),(272,463901551636111382),(284,1085491219147604110),(295,1823976541990764550),(302,517944196267687955),(310,7896026175310087708686),(312,544983387358937113),(323,4058747597217511890958),(325,8265073670418691309601),(326,7969808679346279465096),(328,131949582999582),(329,14942074387581001416719),(330,14351814606019314769930),(342,1139543208419590174),(360,8188207151),(361,1080977166776803392),(366,1499250),(372,355810211233259546),(373,9335137935332045414432),(376,136349643374625),(377,1098993769745629283),(404,508942495175229478),(409,2914833287466285522966),(417,8187928623),(418,66528238829624),(422,16912449569),(427,8188125231),(429,126452024860702),(431,14228750536),(436,1008920128266493985),(442,2914878327861612371993),(449,8486430115491096485970),(473,131951059410991),(478,508950743660183566),(485,15436898419),(496,9298276029016866521177),(501,116562259992721),(510,66526963752992),(512,292766964349526048),(527,117659959230487),(534,1277985),(550,3800421123141765816351),(562,136903761952921),(594,3800421135787424604191),(595,9150404769024271892512),(603,127007485706375),(611,391843406298734618),(620,123709286916303),(625,1638557),(626,8597119600884155211944),(639,15101206735),(640,15100747921),(643,1117024664621465768),(644,123705326968862),(662,15100739617),(664,1139528917453496519),(686,132506251927705),(690,1121520013012082833),(695,968390482009923719),(703,13892796558),(704,16980517040),(708,14564319436),(710,4464621025927757422624),(711,1121528813467205789),(716,62679612252190),(737,65289410557456870878118033),(750,136351656902713),(761,508960090113048608),(767,14315123789751604543522),(774,74962256289207965280682014),(784,138554573078735),(790,80273610948638),(791,16980181180),(797,1035908187906162790),(799,1080944184179867760),(809,396364600662482975),(880,819735405792378934),(913,136354475212833),(970,15033630753),(1004,131944684052510),(1011,3800470679781707800623),(1020,544971292731129894),(1027,15033565217),(1040,8322285632),(1043,139104396001482),(1044,1135039055814598703),(1047,1080977165501472815),(1061,123159127375905),(1067,9150593984536427307062),(1069,1117015865104793657),(1075,508960090113040416),(1098,4058499894839288782862),(1121,13960339654),(1154,463901001410535438),(1155,544971292731113504),(1156,139104396001450),(1178,139104396001435),(1184,2072789),(1189,1135039062929432691),(1195,6715263390866586460175),(1197,1008868444239822878),(1200,508942496047685664),(1216,15033663521),(1225,114363102478471),(1237,1035945575999725773),(1249,7637771781922016583734),(1254,508942495779250208),(1271,122105197422654854925770786),(1283,1117005969499996217),(1299,15168299178),(1303,999534),(1304,8486511180284925698087),(1306,113259361722383),(1308,34156212980569307139530766),(1315,113253993013263),(1320,1035941169831927838),(1330,1085497266461343889),(1339,623984044054726185638930153503),(1355,927803652155375648),(1356,127001982623774),(1361,1085466478122246174),(1362,2914833287466285522969),(1364,136351656124446),(1368,132505043869838),(1369,13960339598),(1374,62264992867878327208501290),(1375,1008919572671488015),(1377,74962256072953258880270366),(1378,391843957598109727),(1379,15503081502),(1380,1080977167783157775),(1382,8855364996965891448886),(1387,927841582420713487),(1394,391843406298734606),(1430,8855473083357954695207),(1437,927840490828922958),(1440,963870386016215063),(1446,1085495067438088337),(1455,292759816382890001),(1457,355810761995763743),(1464,463918595744325646),(1465,1035911484024561697),(1480,13960339591),(1507,76169041809058652980764698),(1511,126457662529583),(1521,131955220668463),(1526,62264992764290038153609247),(1530,436884901741330463),(1537,614087779435331775747003375647),(1565,1035952173472145547),(1573,1135024762096869462),(1578,355810211233259542),(1595,1135039055748030576),(1612,4464621008332886638617),(1625,2914878323462559227926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2554597 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x960c084e5078d 0x299401285110349 0x8945e783f7169a 0x28bc001822b0ce6) (w 0x1d9400280070036 0x6c0e681a48037 0x241c3e4401b800e 0xca012c7650036)) (q (w 0xc0128a2f0412 0x100c10c40258da6 0x14942c0862f03d2 0xaf4012802f1212) (w 0xc3b2801b0f92 0x1400381810796 0x96067825c8037 0x2b400183570035))) (q (q (w 0x94149401b8006 0x1143b24025840e 0x1e22017c7b10006 0xc03280770afe) (w 0x1d92017c6d3005e 0x8942c087c5045a 0xbe00187cb005e 0x2d8c44a80b70f21)) (q (w 0xce2d985d70006 0xcc01fc1831211 0x1b6a035c0030326 0x16cc001806b007e) (w 0x64c2eb8150807f 0x1194107406b8006 0x7dc3c18bf5140e 0x1e2c3ad81db0d16)))) (q (q (q (w 0x1dc034857f0cd2 0xcc244806b00ca 0xa019c0030326 0x12044ad406b850e) (w 0x1ac032857f0d92 0xfc01986d50db6 0x6c2eb85b3005e 0x15fc3c8402f8796)) (q (w 0xc037806500ee 0x29da019c5810b66 0x16cc0588c4b0c42 0x230c2988016807f) (w 0x208454b80cb07d6 0xc1d987671282 0x5d42b7816e80d7 0x2541c6406f944e))) (q (q (w 0x10431f836d0056 0xa5422e8037051a 0xdd41998695018e 0x25041af806f0f16) (w 0x12c2838ae5002e 0x1bec3da80f30bfe 0x1ac1168229044e 0x12240c0810704ee)) (q (w 0x20ba015c0030766 0xac03280770afe 0x175c2d98033007e 0xc1e580070036) (w 0x1f62015c02f044a 0x89401586db0b02 0x6c2d98003005e 0x89456b815a8057))))) (q (q (q (q (w 0x24242c08091039a 0x112017c5d70006 0x15fc56b40338e66 0x1ca201bc00300ca) (w 0xce2eb80030066 0xdc019822d0e51 0x1b0439f802f0e72 0xf2c00d85b30056)) (q (w 0x15fc02b401b8006 0xf4482806500ee 0x2a4001835b0006 0xae00d80390036) (w 0x1e431580e90591 0xec0328025148e 0x83419d81b502d2 0x64c03e85a5158a))) (q (q (w 0x9dc00180d7007a 0x6c09a80a90372 0xc01c835b000e 0x6c0d7802b0036) (w 0x16cc0138014800f 0xc003801b000a 0x19ca002c01b035e 0x7cc03280691562)) (q (w 0x3fc00182e90f12 0xd6c0018357000a 0x5600180930006 0x2c46258bc70db5) (w 0x1407f80150b66 0x2040cb80048037 0x56002801501fe 0x14c194802112c1)))) (q (q (q (w 0x1b544e682b5045a 0x14f40c986c5126a 0x5435d86cf0da6 0x6c00283cb0006) (w 0x862538730802b 0x255c559894107d5 0x1b04097806515ae 0x3fc001801b002a)) (q (w 0x131c09f4005800a 0xa41038906802b 0x1dc00dc75b0f1e 0x9e0a18130804b) (w 0x1ccc36f800b0e51 0xab2014c7390006 0x2b0c36281f505d6 0x142c880030d8a))) (q (q (w 0xbe25b805e8057 0xce1d180550a31 0xac01bc0270009 0xf62ce80048077) (w 0xc01580250075 0xee2c88004804b 0x1940174025804a 0x140018ae5005f)) (q (w 0xac01e8017004a 0xae1688738804b 0x160201ecc550005 0x2b5c29f80290132) (w 0x1b7c36080030e5a 0xa601287290e66 0x1b7c360800b0005 0x2e01287290e66)))))) (q (q (q (q (q (w 0xa400580910e71 0xc014802f004a 0x219c3d7400b800a 0x14005800e804b) (w 0xc01b86c90a7e 0x1dc01d801a801f 0xd0a007c003001e 0x3c36d86c91532)) (q (w 0x3e00580050006 0x15fa00dc2d10005 0x9c032801501fe 0x6a00ac005001e) (w 0x1400586db1532 0x6e00a86d5002a 0x1b2c013c0d30d99 0x3c2ce80710b22))) (q (q (w 0x3e00d8015000a 0x5da00ac0510cc1 0x3c001872d0a7e 0x16cc015401b8016) (w 0x3c00580030e7e 0x5c2c884a68017 0x2c03887310b3a 0x16002800f0036)) (q (w 0x172c04b400b8b3e 0x3e02a80830066 0x1200dc5a10009 0x20a405140298b2a) (w 0x1c1c3e087910eda 0x1d7c2c6875c8057 0xbe3b3875b0ed6 0xf5c045838f0779)))) (q (q (q (w 0xf2c03b803100ee 0x1e02018c003045a 0x2f8c0188783009a 0x802018c02f0006) (w 0x28a019c2c30616 0x40c127803313de 0x4462a812f01a2 0x1f3c3cd86b300ce)) (q (w 0x1ed437d8ac90f16 0x1234007802f0062 0x6c00580050006 0xc5f18a2f0052) (w 0x1e441f08024801f 0x3c51785b318ee 0x6c0018be30052 0x462d9802a801f))) (q (q (w 0x2007c481001d 0x44001400181a2 0x600082e88023 0x2f8c0078011145d) (w 0x163436c400f8006 0x142d086cb0b2a 0x4600786d50d92 0x294433f8509008d)) (q (w 0x1b642d086cb1932 0x1b1436a800b0b2a 0x443668003000a 0x12943ae400f801e) (w 0xc41385a1071e 0x1d941e5876d0eb6 0x2f3c0078005019a 0x2422008c00b0006))))) (q (q (q (q (w 0x3152012c003010a 0x16843d083630002 0x1dc01287cb0e0e 0x60018bcf0796) (w 0x2cec015c0e301f1 0xbc1258abc805f 0x24d42c081cd044a 0x56400087911212)) (q (w 0x2f3c1e5800f000a 0x33400880030016 0x6001800b179e 0x28d4125802b1545) (w 0x1b6c49a80250b02 0x436480050b66 0x2c1e581590006 0x1b2429f8a2f001e))) (q (q (w 0x6cc000c0010006 0x42c088400f800a 0x2cc241848101d6 0x1e9c001839d0026) (w 0x30ec02c81a70c76 0xa400583cb0f92 0x53c001800f0a7a 0x600080050036)) (q (w 0x16cc1a64005835e 0xc00281cf0002 0x1401c8a2e8017 0x2c00080570a7e) (w 0x138c4c0400b8006 0x201c072800a801f 0x252c008c0011302 0x2009c0050016)))) (q (q (q (w 0x4e0098483085a 0x1a00dc09d0385 0x40088981010e 0x2f42e140078026) (w 0x27c007858901b6 0x4241fb80091356 0x1e542ca872300b2 0x2604008801301e2)) (q (w 0x4005800706d2 0x1c024852c800f 0x1e00580130002 0x1c2d980050db5) (w 0x140e486c4800b 0x2e00180070002 0x111c554801b0171 0x260400185910db2))) (q (q (w 0x1b3400081b90016 0xc1ad859f000e 0x19fa005c005000e 0xa007c6d900c6) (w 0x1600280070522 0x15740a5800f0db5 0x2c002842d0b1e 0x40dc81350d8a)) (q (w 0x1608e8001800e 0x3b2003c00105b9 0x4080400b8002 0x1ca4552875a801f) (w 0x1cb2008c6870d8a 0x1b02009c68b0576 0x4200dc67f0576 0x743c440258f2a))))))) (q (q (q (q (q (q (w 0x4659872d0053 0x884369402b8006 0xae001802b0d82 0xac009803d0035) (w 0x1e54012800b083e 0xa009c00f0006 0x3b45a040118022 0x96000800318aa)) (q (w 0x1cb43c480230039 0x4c0018001004a 0x2ec0d64023801e 0x9636086d30326) (w 0x3c00180010046 0xac011801a8057 0x8845b940118022 0x107c2b285dd00c2))) (q (q (w 0x6e421680a9017e 0x4c00881350012 0x416e8003001e 0x1d94064801c8013) (w 0x4636286870e52 0x5c362818b0e51 0x4e000800905ba 0x1a543e78b2d04e1)) (q (w 0x177400b89cd0e72 0xb740018013000a 0x4e005800f0002 0x1ca43b281390ed5) (w 0xbac36c401b8d0e 0x5fc009401d8d82 0x4e0008009001e 0x416e80110005)))) (q (q (q (w 0x4e0a580128023 0x632008c00f0021 0x8e000800905ba 0x270c39882390e71) (w 0x1cf433083fd1932 0xe7406180230d06 0x2416e8b5f002e 0x2c20f80030002)) (q (w 0x4400082dd000a 0x142ee800f004a 0x2600082dd0006 0x6e4001800f0035) (w 0x1e54016800105ba 0x11345b940118012 0x2a40dc8003001e 0x243ca802d0bba))) (q (q (w 0x6e008800105ba 0x1b6c006813916e5 0x4400d85990cfe 0x1e54054802d05e2) (w 0xc00980090372 0xa2004c00105ba 0x36001800118aa 0x28c455f8a390f51)) (q (w 0x4609b86cd0ebe 0xa009c01f0005 0xaf4601401b8332 0x4c1168bf5140e) (w 0x1b32008c0030022 0x5c00d80110086 0x46002800f0016 0x1cdc56b8acd04d9))))) (q (q (q (q (w 0x4439880ed0e5a 0x4600780010006 0x1b12009c00b02c5 0xf444c9401b9586) (w 0x215c39c86e10be6 0x2c00d80130e62 0x441ce804f0186 0x4600280010006)) (q (w 0x2c00b80d70019 0x17403d400d801e 0x1b6400e86db145e 0x343628aa90d9a) (w 0x2c00b8003179e 0x3600780050022 0x34398885701dd 0x9a006c0050016))) (q (q (w 0x3400580170026 0x2c00b8021000a 0x3600082dd000a 0x46001800b003d) (w 0x6400884ff1565 0x2fb2008c00d0002 0x4e00180090a02 0x1b7c39985010029)) (q (w 0x240018bcf0026 0x5bc0b98a268027 0x30c23e84d91722 0x5c009839d009e) (w 0x400780110016 0x157434e4011801a 0x1b420086d50626 0x197411580090d92)))) (q (q (q (w 0x13644c940138006 0x13c23e80c30c5a 0x183200ac001073a 0x2c00b801300e6) (w 0x5424086db000a 0x64c362800d0012 0x1b040008ac70da6 0x416e80030022)) (q (w 0xb4c5238b708013 0x2e3af81b91096 0x400c80870afd 0xc004842d0016) (w 0x2401a81b88017 0xadc032805a801b 0x194c1b08ac5079a 0x2c2a1800d07ee))) (q (q (w 0x64c0028723088e 0x1b9c3af800f03ae 0x2a4403808d0006 0xa2a005c0090372) (w 0xe742bf80c300fe 0x201c000842d010e 0x216c562400d8012 0x5240078a31000a)) (q (w 0x6e405480030016 0x102c179400b8012 0xd141c187e70aee 0x1fe412980010006) (w 0x64c362800d1096 0x2a40008ac70da6 0x1c8c2238aa90006 0x1b3400481b9000a)))))) (w 0x10b400384830016 0x12 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h95 h96 h97 h109 h110 h111 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2554597 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1121 82),Z2055,Z3324⟩,⟨Z336,(R u18 Z1305 18),(R u110 (R u109 Z2358 109) 110),Z3922⟩,⟨Z619,Z1501,Z2691,Z4012⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z2992,Z4103⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),(R u110 (R u98 Z2148 98) 110),Z3546⟩,⟨Z405,(R (R Z1367 u59 59) u155 155),(R u63 Z2390 63),Z3943⟩,⟨(R u110 Z716 110),(R Z1547 u96 96),Z2768,Z4031⟩,⟨Z960,(R u117 Z1894 117),(R u127 (R u123 Z3063 123) 127),Z4123⟩⟩,⟨⟨Z194,Z1212,Z2223,Z3773⟩,⟨Z497,Z1404,(R Z2513 u53 53),(R Z3964 u79 79)⟩,⟨Z783,(R Z1629 u160 160),(R Z2829 u53 53),(R Z4050 u96 96)⟩,⟨(R u82 Z1000 82),(R Z1984 u167 167),(R Z3199 u190 190),Z4151⟩⟩,⟨⟨Z288,Z1262,Z2261,Z3901⟩,⟨Z547,Z1457,(R u123 Z2622 123),Z3984⟩,⟨Z821,Z1746,Z2919,(R Z4071 u96 96)⟩,⟨Z1063,Z2028,(R u63 Z3246 63),Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1139,Z2063,Z3422⟩,⟨(R Z348 u79 79),(R u82 Z1323 82),(R u110 (R u109 Z2363 109) 110),Z3926⟩,⟨Z632,Z1510,Z2696,Z4016⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),Z3015,Z4108⟩⟩,⟨⟨(R u65 Z130 65),Z1187,(R u110 (R u98 Z2161 98) 110),Z3560⟩,⟨(R u65 Z437 65),(R u123 Z1377 123),(R u63 Z2402 63),Z3949⟩,⟨Z737,(R u63 Z1562 63),(R u117 Z2783 117),(R Z4035 u96 96)⟩,⟨Z966,(R u98 Z1937 98),(R (R Z3093 u59 59) u188 188),Z4137⟩⟩,⟨⟨(R u1 Z212 1),Z1224,Z2230,Z3824⟩,⟨Z518,Z1420,(R u34 (R u18 Z2557 18) 34),(R Z3969 u79 79)⟩,⟨Z787,(R u34 (R u1 Z1663 1) 34),Z2869,Z4056⟩,⟨(R u82 Z1012 82),(R Z2006 u111 111),(R u110 Z3222 110),Z4156⟩⟩,⟨⟨Z308,Z1273,Z2267,Z3906⟩,⟨Z565,(R Z1473 u157 157),(R u123 Z2634 123),(R Z3988 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,(R (R Z2934 u59 59) u185 185),(R Z4076 u96 96)⟩,⟨Z1070,Z2040,(R u63 Z3267 63),Z1070⟩⟩⟩,⟨⟨⟨Z88,(R Z1153 u151 151),Z2094,Z3493⟩,⟨Z384,(R u82 Z1331 82),(R u110 Z2368 110),Z3933⟩,⟨(R u109 Z653 109),Z1515,(R u117 Z2736 117),Z4020⟩,⟨Z924,(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3049 123) 127),Z4113⟩⟩,⟨⟨Z175,Z1196,(R (R Z2195 u59 59) u171 171),Z3633⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),(R (R Z2458 u46 46) u176 176),Z3955⟩,⟨(R Z749 u143 143),(R u63 Z1571 63),Z2794,Z4041⟩,⟨(R u18 Z971 18),(R u110 (R u98 Z1949 98) 110),(R Z3123 u128 128),Z4141⟩⟩,⟨⟨(R u65 Z232 65),(R Z1234 u96 96),Z2242,Z3865⟩,⟨Z525,Z1430,(R u98 (R u82 Z2583 82) 98),(R Z3974 u79 79)⟩,⟨Z793,(R u34 (R Z1729 u2 2) 34),Z2904,Z4061⟩,⟨Z1037,Z2011,(R u63 Z3234 63),Z4164⟩⟩,⟨⟨Z315,Z1283,Z2273,Z3911⟩,⟨Z594,Z1490,Z2647,Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,(R u123 Z2952 123),Z4081⟩,⟨(R u18 Z1094 18),Z2044,(R u63 Z3271 63),(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1161,(R u109 Z2109 109),Z3505⟩,⟨Z401,Z1349,(R u110 Z2374 110),Z3938⟩,⟨(R Z665 u79 79),Z1534,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4026⟩,⟨Z948,(R u117 (R u109 Z1886 109) 117),(R u127 (R u123 Z3056 123) 127),Z4118⟩⟩,⟨⟨Z186,Z1202,(R u123 Z2210 123),Z3665⟩,⟨Z455,Z1399,(R u110 Z2474 110),Z3960⟩,⟨Z779,Z1619,(R u63 Z2815 63),Z4046⟩,⟨(R u18 Z985 18),Z1965,(R (R Z3149 u45 45) u53 53),Z4147⟩⟩,⟨⟨(R u65 Z239 65),Z1247,Z2255,Z3895⟩,⟨Z534,(R Z1446 u96 96),(R (R Z2615 u59 59) u179 179),(R Z3979 u79 79)⟩,⟨Z797,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),(R Z4065 u96 96)⟩,⟨(R u117 Z1053 117),Z2020,(R u63 Z3239 63),(R u117 Z1053 117)⟩⟩,⟨⟨Z329,(R u18 Z1290 18),(R u109 Z2320 109),Z3916⟩,⟨Z615,(R (R Z1497 u95 95) u125 125),Z2679,Z4006⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),Z2966,Z4095⟩,⟨(R u82 Z1113 82),Z2051,Z3317,(R u82 Z1113 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1129,Z2056,Z3325⟩,⟨Z342,(R u82 Z1316 82),(R u110 (R u109 Z2359 109) 110),Z3923⟩,⟨Z620,Z1502,Z2692,Z4013⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),Z2997,Z4105⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),(R u110 (R u98 Z2154 98) 110),Z3547⟩,⟨(R u1 Z417 1),Z1369,(R u63 Z2392 63),Z3944⟩,⟨(R u110 Z717 110),(R Z1552 u96 96),(R Z2776 u53 53),Z4032⟩,⟨Z961,(R u117 (R u109 Z1898 109) 117),(R u123 Z3068 123),Z4133⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2224,Z3774⟩,⟨Z498,Z1407,(R u117 Z2525 117),(R Z3965 u79 79)⟩,⟨Z784,(R Z1630 u160 160),Z2859,Z4051⟩,⟨(R u82 Z1007 82),Z1988,(R (R Z3200 u46 46) u190 190),Z4152⟩⟩,⟨⟨(R Z298 u66 66),Z1264,Z2262,Z3902⟩,⟨Z548,(R Z1469 u157 157),Z2624,Z3985⟩,⟨(R (R Z826 u79 79) u96 96),Z1763,Z2922,(R Z4072 u96 96)⟩,⟨(R u117 Z1064 117),Z2029,(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u117 Z1064 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1148,Z2064,Z3488⟩,⟨(R Z352 u79 79),(R u82 Z1325 82),(R u110 (R u109 Z2364 109) 110),Z3928⟩,⟨Z650,Z1512,Z2697,Z4017⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z3016,Z4110⟩⟩,⟨⟨Z139,Z1190,Z2170,Z3586⟩,⟨(R u65 Z440 65),Z1381,Z2435,Z3950⟩,⟨(R Z746 u143 143),(R u63 Z1563 63),(R u117 Z2787 117),Z4036⟩,⟨Z967,(R u110 (R u98 Z1942 98) 110),(R (R Z3094 u59 59) u188 188),Z4138⟩⟩,⟨⟨(R u65 Z226 65),Z1227,Z2233,Z3848⟩,⟨Z519,Z1423,(R u34 (R u18 Z2560 18) 34),(R Z3970 u79 79)⟩,⟨Z789,(R u34 (R u1 Z1666 1) 34),Z2897,Z4057⟩,⟨Z1021,(R (R Z2008 u111 111) u119 119),(R u110 Z3223 110),Z4157⟩⟩,⟨⟨Z309,Z1274,Z2268,Z3907⟩,⟨(R Z588 u140 140),Z1478,(R u123 Z2635 123),Z3993⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R (R Z2938 u59 59) u185 185),(R Z4077 u96 96)⟩,⟨(R u18 Z1077 18),Z2041,(R u63 Z3268 63),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1154 u151 151),(R u109 Z2097 109),Z3495⟩,⟨Z387,(R u82 Z1332 82),(R u110 Z2369 110),Z3934⟩,⟨(R u109 Z654 109),Z1516,(R u117 Z2745 117),Z4022⟩,⟨Z935,(R u109 Z1880 109),(R u127 (R u123 Z3050 123) 127),Z4115⟩⟩,⟨⟨Z176,Z1197,(R (R Z2196 u59 59) u171 171),Z3635⟩,⟨(R u65 Z447 65),Z1394,(R (R Z2459 u46 46) u176 176),Z3957⟩,⟨(R Z750 u143 143),(R u63 Z1572 63),Z2805,Z4042⟩,⟨(R u18 Z972 18),(R u98 Z1950 98),(R u63 Z3125 63),Z4142⟩⟩,⟨⟨(R u65 Z233 65),Z1235,Z2250,Z3866⟩,⟨Z529,Z1436,(R u98 (R u82 Z2586 82) 98),(R Z3975 u79 79)⟩,⟨Z794,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4062⟩,⟨(R Z1046 u53 53),Z2013,(R u63 Z3235 63),Z4165⟩⟩,⟨⟨Z317,Z1285,(R u110 (R u109 Z2307 109) 110),Z3912⟩,⟨Z612,(R Z1494 u95 95),Z2652,Z3999⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,(R u123 Z2953 123),Z4085⟩,⟨(R u82 Z1103 82),Z2045,(R u63 Z3272 63),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z1176 u95 95),(R Z2114 u97 97),Z3517⟩,⟨Z402,(R (R Z1363 u59 59) u155 155),(R u110 Z2375 110),Z3939⟩,⟨(R (R Z694 u46 46) u142 142),Z1535,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4027⟩,⟨Z949,(R u117 Z1888 117),(R u127 (R u123 Z3057 123) 127),Z4120⟩⟩,⟨⟨Z187,Z1205,(R u123 Z2212 123),Z3756⟩,⟨Z459,Z1400,(R (R Z2486 u111 111) u128 128),(R Z3961 u79 79)⟩,⟨Z780,Z1623,(R u63 Z2823 63),Z4047⟩,⟨(R u82 Z997 82),(R Z1979 u167 167),Z3177,Z4148⟩⟩,⟨⟨Z244,Z1248,Z2256,Z3896⟩,⟨Z541,Z1447,(R (R Z2616 u59 59) u179 179),(R Z3980 u79 79)⟩,⟨Z814,(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),(R Z4067 u96 96)⟩,⟨Z1057,Z2021,(R u63 Z3240 63),Z1057⟩⟩,⟨⟨Z330,(R u18 Z1297 18),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3917⟩,⟨Z616,(R Z1498 u125 125),Z2680,Z4009⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2969,Z4097⟩,⟨(R u82 Z1114 82),Z2052,Z3318,(R u82 Z1114 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1130,Z2057,Z3327⟩,⟨Z345,(R u82 Z1319 82),(R u110 (R u109 Z2361 109) 110),Z3924⟩,⟨Z621,Z1503,Z2693,Z4014⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),Z2998,Z4106⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u98 Z2158 98),Z3553⟩,⟨(R u1 Z420 1),(R u123 Z1371 123),(R u63 Z2399 63),Z3945⟩,⟨Z718,(R u63 Z1557 63),(R u117 Z2781 117),Z4033⟩,⟨Z962,(R u34 Z1906 34),Z3071,Z4134⟩⟩,⟨⟨(R u1 Z206 1),Z1215,Z2228,Z3794⟩,⟨(R Z510 u66 66),Z1412,(R Z2538 u97 97),(R (R Z3966 u79 79) u96 96)⟩,⟨Z785,(R Z1631 u160 160),Z2862,Z4053⟩,⟨(R u82 Z1009 82),Z1997,(R (R Z3201 u46 46) u190 190),Z4154⟩⟩,⟨⟨Z300,Z1267,Z2265,(R Z3903 u96 96)⟩,⟨Z558,(R Z1470 u157 157),(R u123 Z2628 123),Z3986⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2929,(R Z4073 u96 96)⟩,⟨(R u117 Z1065 117),Z2031,(R u63 Z3265 63),(R u117 Z1065 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1150 u151 151),Z2067,Z3489⟩,⟨Z353,(R u82 Z1328 82),(R u110 (R u109 Z2365 109) 110),Z3929⟩,⟨(R u109 Z651 109),Z1513,Z2699,Z4018⟩,⟨Z917,Z1850,Z3017,Z4111⟩⟩,⟨⟨Z172,Z1191,(R (R Z2191 u59 59) u171 171),Z3613⟩,⟨(R u65 Z441 65),(R u123 Z1382 123),Z2453,Z3952⟩,⟨(R Z747 u143 143),(R u63 Z1566 63),(R u117 Z2788 117),Z4038⟩,⟨Z969,(R u98 Z1943 98),(R (R Z3096 u59 59) u188 188),Z4139⟩⟩,⟨⟨(R u65 Z227 65),(R Z1229 u96 96),Z2235,Z3849⟩,⟨Z522,Z1424,(R u34 (R u18 Z2561 18) 34),(R Z3972 u79 79)⟩,⟨Z790,(R u34 (R u1 Z1668 1) 34),Z2898,Z4058⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),(R (R Z3225 u125 125) u128 128),Z4162⟩⟩,⟨⟨Z310,Z1277,Z2269,Z3909⟩,⟨(R Z590 u140 140),Z1479,(R u123 Z2640 123),Z3994⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R u123 Z2940 123),(R Z4078 u96 96)⟩,⟨(R u18 Z1081 18),Z2042,(R u63 Z3269 63),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1155 u151 151),(R u109 Z2102 109),Z3496⟩,⟨Z388,(R u82 Z1334 82),(R u110 Z2370 110),Z3936⟩,⟨(R u109 Z663 109),Z1532,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4023⟩,⟨Z936,(R u117 Z1881 117),(R u127 (R u123 Z3051 123) 127),Z4116⟩⟩,⟨⟨Z184,Z1199,(R u123 Z2204 123),Z3639⟩,⟨(R u65 Z449 65),Z1395,(R Z2460 u176 176),Z3958⟩,⟨Z777,(R u63 Z1573 63),(R u63 Z2811 63),Z4043⟩,⟨(R u18 Z981 18),Z1958,(R u63 Z3128 63),Z4145⟩⟩,⟨⟨(R u65 Z237 65),Z1236,Z2253,Z3868⟩,⟨Z530,Z1440,(R u98 (R u82 Z2587 82) 98),(R Z3977 u79 79)⟩,⟨Z795,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4063⟩,⟨(R Z1048 u53 53),Z2016,(R u63 Z3236 63),Z4166⟩⟩,⟨⟨Z318,Z1286,(R u110 (R u109 Z2309 109) 110),Z3914⟩,⟨Z613,(R (R Z1495 u95 95) u125 125),Z2670,Z4000⟩,⟨(R u18 Z890 18),(R Z1795 u97 97),(R Z2963 u125 125),Z4088⟩,⟨(R u82 Z1107 82),Z2046,(R u63 Z3273 63),(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1177 u95 95) u119 119),Z2117,Z3521⟩,⟨Z403,(R (R Z1364 u59 59) u155 155),(R u110 Z2381 110),(R Z3940 u79 79)⟩,⟨(R u110 Z701 110),Z1536,Z2753,Z4028⟩,⟨Z950,(R u117 (R u109 Z1892 109) 117),(R u127 (R u123 Z3061 123) 127),Z4121⟩⟩,⟨⟨(R Z190 u66 66),Z1208,(R u123 Z2216 123),Z3765⟩,⟨Z486,Z1401,Z2488,(R Z3962 u79 79)⟩,⟨Z781,(R Z1627 u160 160),(R u63 Z2824 63),Z4048⟩,⟨(R u82 Z998 82),(R Z1982 u167 167),Z3184,Z4149⟩⟩,⟨⟨Z275,Z1251,Z2258,(R Z3897 u79 79)⟩,⟨Z542,Z1453,(R (R Z2619 u59 59) u179 179),Z3982⟩,⟨Z816,(R u98 Z1742 98),Z2912,(R Z4068 u96 96)⟩,⟨(R u117 Z1058 117),Z2025,(R u63 Z3244 63),(R u117 Z1058 117)⟩⟩,⟨⟨Z332,(R u18 Z1299 18),(R u110 (R u109 Z2356 109) 110),Z3918⟩,⟨Z617,(R (R Z1499 u95 95) u125 125),Z2681,Z4010⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2990,Z4099⟩,⟨(R u82 Z1115 82),Z2053,Z3319,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1135,Z2059,Z3328⟩,⟨(R Z347 u79 79),(R u82 Z1322 82),(R u110 (R u109 Z2362 109) 110),(R Z3925 u96 96)⟩,⟨Z630,Z1504,Z2695,Z4015⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),Z3004,Z4107⟩⟩,⟨⟨(R u65 Z129 65),Z1184,(R u110 (R u98 Z2160 98) 110),Z3559⟩,⟨(R u1 Z423 1),(R u123 Z1376 123),(R u63 Z2401 63),(R Z3946 u96 96)⟩,⟨Z729,(R u63 Z1560 63),(R u117 Z2782 117),Z4034⟩,⟨Z965,(R u110 (R u98 Z1936 98) 110),(R (R Z3092 u59 59) u188 188),Z4135⟩⟩,⟨⟨(R u1 Z211 1),Z1218,Z2229,Z3813⟩,⟨Z512,Z1413,(R u34 (R u18 Z2551 18) 34),(R Z3967 u79 79)⟩,⟨Z786,(R Z1632 u160 160),Z2865,Z4054⟩,⟨(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),(R u110 Z3220 110),Z4155⟩⟩,⟨⟨Z305,Z1268,Z2266,Z3904⟩,⟨(R Z564 u79 79),(R Z1471 u157 157),Z2630,(R Z3987 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,(R (R Z2933 u59 59) u185 185),(R Z4075 u96 96)⟩,⟨(R u117 Z1069 117),Z2039,(R u63 Z3266 63),(R u117 Z1069 117)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1151 u151 151),(R u109 Z2091 109),Z3491⟩,⟨Z380,(R u82 Z1329 82),(R u110 Z2367 110),Z3931⟩,⟨Z652,Z1514,(R u117 Z2732 117),(R Z4019 u96 96)⟩,⟨Z922,Z1852,(R u127 (R u123 Z3045 123) 127),Z4112⟩⟩,⟨⟨Z174,Z1192,(R (R Z2193 u59 59) u171 171),Z3632⟩,⟨(R u65 Z443 65),(R u123 Z1387 123),(R (R Z2456 u46 46) u176 176),Z3954⟩,⟨(R Z748 u143 143),(R u63 Z1569 63),Z2793,Z4039⟩,⟨Z970,(R u110 (R u98 Z1948 98) 110),(R u123 Z3099 123),Z4140⟩⟩,⟨⟨(R u65 Z231 65),(R Z1230 u96 96),Z2240,Z3854⟩,⟨Z524,Z1428,(R u98 (R u82 Z2577 82) 98),(R Z3973 u79 79)⟩,⟨Z791,(R u34 (R u1 Z1669 1) 34),Z2901,Z4059⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),(R u63 Z3232 63),Z4163⟩⟩,⟨⟨Z314,Z1280,Z2270,Z3910⟩,⟨Z593,Z1481,(R Z2643 u119 119),Z3995⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,(R u123 Z2942 123),Z4079⟩,⟨(R u18 Z1089 18),Z2043,(R u63 Z3270 63),(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1158,(R u109 Z2103 109),Z3500⟩,⟨Z400,Z1341,(R u110 Z2371 110),Z3937⟩,⟨(R u109 Z664 109),Z1533,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4025⟩,⟨Z940,Z1882,(R u127 (R u123 Z3055 123) 127),Z4117⟩⟩,⟨⟨Z185,Z1200,(R u123 Z2206 123),Z3641⟩,⟨(R u65 Z452 65),Z1398,(R u110 Z2472 110),Z3959⟩,⟨Z778,Z1617,(R u63 Z2814 63),Z4044⟩,⟨(R u18 Z983 18),Z1964,(R u63 Z3137 63),Z4146⟩⟩,⟨⟨(R u65 Z238 65),Z1239,Z2254,Z3869⟩,⟨Z531,(R Z1442 u96 96),Z2594,(R Z3978 u79 79)⟩,⟨Z796,(R u98 Z1737 98),(R Z2908 u119 119),Z4064⟩,⟨Z1051,Z2019,(R u63 Z3238 63),Z4167⟩⟩,⟨⟨Z320,Z1288,(R u110 (R u109 Z2311 109) 110),Z3915⟩,⟨Z614,(R (R Z1496 u95 95) u125 125),Z2678,Z4002⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),Z2965,Z4091⟩,⟨(R u82 Z1109 82),Z2047,(R u63 Z3274 63),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3524⟩,⟨Z404,(R (R Z1366 u59 59) u155 155),(R u63 Z2388 63),Z3942⟩,⟨(R u110 Z713 110),Z1545,Z2767,Z4030⟩,⟨Z951,(R u109 Z1893 109),(R u127 (R u123 Z3062 123) 127),Z4122⟩⟩,⟨⟨(R Z193 u66 66),Z1211,(R Z2218 u111 111),Z3769⟩,⟨Z489,Z1403,(R Z2511 u53 53),(R Z3963 u79 79)⟩,⟨Z782,(R Z1628 u160 160),(R u63 Z2826 63),Z4049⟩,⟨(R u82 Z999 82),(R Z1983 u167 167),(R (R Z3198 u46 46) u190 190),Z4150⟩⟩,⟨⟨Z287,Z1260,Z2259,Z3900⟩,⟨Z546,Z1456,(R (R Z2620 u59 59) u179 179),Z3983⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2917,(R Z4070 u96 96)⟩,⟨(R u117 Z1059 117),Z2026,(R u63 Z3245 63),(R u117 Z1059 117)⟩⟩,⟨⟨Z333,(R u18 Z1303 18),(R u110 (R u109 Z2357 109) 110),(R Z3919 u79 79)⟩,⟨Z618,Z1500,Z2690,Z4011⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2991,Z4101⟩,⟨(R u82 Z1120 82),Z2054,Z3321,(R u82 Z1120 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
