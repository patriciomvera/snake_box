import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128658296356966) (lf 90119) (lf 90119)) (lf 1384489) (lf 14027432139) (lf 1990887)) (node (lf 87420906365063) (lf 792729753094504590) (lf 14564384979) (lf 3162411)) (node (lf 7896026202252887867526) (lf 279253966913847318) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 53328528793617) (lf 851282596235411612) (lf 16175177901) (lf 102266795671606))) (node (node (lf 10134610055) (lf 1400875) (lf 62128917192783) (lf 16712114361)) (node (lf 7674566190327676371080) (lf 132503030849709) (lf 103972048106303450790821912) (lf 3342691)) (node (lf 7969822190145161576584) (lf 8120639543) (lf 495453140528414758) (lf 10940039198)) (node (lf 123705863954577) (lf 576493741410746400) (lf 62129856716849) (lf 12483076154))) (node (node (lf 110512261177481) (lf 8633859947400709554314) (lf 1080987069898653840) (lf 1056891)) (node (lf 14161436819) (lf 92487031319405306755432466) (lf 136904298930329) (lf 83572547584016)) (node (lf 10671579275) (lf 1531963) (lf 132506789404841) (lf 12214255651)) (node (lf 1466531) (lf 47834057990151) (lf 1990771) (lf 15033172046))) (node (node (lf 95118293082253) (lf 15906349229) (lf 6241853525) (lf 1056865)) (node (lf 47830836371463) (lf 4094107701) (lf 6510338079) (lf 136349106503696)) (node (lf 846764701413179532) (lf 846779546229620890) (lf 4501501009324950503466) (lf 16107462768)) (node (lf 56628540203047) (lf 14027399305) (lf 16309182643) (lf 15369764960)))) (node (node (node (node (lf 1335431) (lf 131957099724906) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 14027432077) (lf 1892535)) (node (lf 96217938911367) (lf 1450033) (lf 972895731106496662) (lf 3178821)) (node (lf 3246879176145877778440) (lf 12416639155) (lf 1089997568963535010) (lf 100066027552796)) (node (lf 2214830097) (lf 516127) (lf 7584211051) (lf 123157516910646))) (node (node (lf 13355901063) (lf 90068884532266470469812234) (lf 62128917192777) (lf 1121530463204868280)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 119311441764505) (lf 3244397)) (node (lf 87421711769747) (lf 8120639513) (lf 128108608643239) (lf 10603749406)) (node (lf 123705863905425) (lf 811075) (lf 4722875450107926020144) (lf 131953878499386))) (node (node (lf 2885804043) (lf 4094009387) (lf 63227757748243) (lf 1007727)) (node (lf 99516339658901) (lf 102816619585683) (lf 9150562459341049888920) (lf 95667175669776)) (node (lf 6862900449933387776138) (lf 67624059232283) (lf 132506789159081) (lf 1335363)) (node (lf 1417379) (lf 126457260597382) (lf 67627683307571) (lf 15704342606))) (node (node (lf 1171471) (lf 61026184060967) (lf 16443416787) (lf 3285391)) (node (lf 100615582834835) (lf 12148170901) (lf 1843297) (lf 95667712540696)) (node (lf 720663361889681550) (lf 4094124077) (lf 129758144512202) (lf 100067235512366)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 13724918087123332661300) (lf 133055940280416)))) (node (node (node (node (lf 89070240874630) (lf 136355548954736) (lf 89070240874630) (lf 89070240874630)) (lf 11342766217) (lf 4058707078566841499662) (lf 70926620893241)) (node (lf 114908697059469) (lf 7583703087) (lf 53332287348809) (lf 3293509)) (node (lf 88520954912905) (lf 12282388647) (lf 893029) (lf 123155772080156)) (node (lf 53328528744465) (lf 4228243487) (lf 7449960551) (lf 128655075131446))) (node (node (lf 84122371432583) (lf 102815948431499) (lf 132505178579089) (lf 1702428286762434618)) (node (lf 10403094675) (lf 1080961229026328720) (lf 136903762043081) (lf 3277173)) (node (lf 102814874558611) (lf 136901614297257) (lf 1908841) (lf 10604027934)) (node (lf 1008894837687255184) (lf 1876169) (lf 132507057856689) (lf 14362001475))) (node (node (lf 13624254603) (lf 7315365933) (lf 16309199059) (lf 909375)) (node (lf 1237015) (lf 6863008549520194945170) (lf 1720474) (lf 9664315408)) (node (lf 103914386186389) (lf 4501284809600976371738) (lf 8855486620552901755048) (lf 14362632278)) (node (lf 1876137) (lf 7047094345) (lf 549502383035138098) (lf 123159664394326))) (node (node (lf 43433863553039) (lf 4058562945784431820814) (lf 16443416725) (lf 3178789)) (node (lf 100615582834823) (lf 16443187381) (lf 123709622460577) (lf 10201186328)) (node (lf 87971601760398) (lf 11658617006051033448476) (lf 1941613) (lf 117659421818926)) (node (lf 127004935774343) (lf 15772262603) (lf 16712114389) (lf 15704342629)))) (node (node (node (lf 4765048839) (lf 15637815465) (lf 53331750412365) (lf 576527280542253112)) (node (lf 114908697043081) (lf 3288670225) (lf 66526426882073) (lf 3342675)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1941733) (lf 131951865233436)) (node (lf 88521357631633) (lf 576494841190875184) (lf 7449927727) (lf 12482797626))) (node (node (lf 110511187370119) (lf 129204361715851) (lf 132506252353681) (lf 1999036)) (node (lf 12013723795) (lf 63225610018867) (lf 123709622493337) (lf 3219847)) (node (lf 12550643867) (lf 1116994424628740264) (lf 108807751456828358694338600) (lf 131951999451166)) (node (lf 417827) (lf 125358554317000) (lf 132506990739632) (lf 16107044931))) (node (node (lf 11476885643) (lf 15906218155) (lf 16309182611) (lf 8658034785)) (node (lf 30238650327059) (lf 8929061901273685835922) (lf 53332555767837) (lf 126453501706256)) (node (lf 720662262378037388) (lf 102816351084699) (lf 67627280850987) (lf 15436374118)) (node (lf 1026919682631073954) (lf 15638012103) (lf 134706483716307) (lf 128657222615126))) (node (node (lf 43432789794823) (lf 97318524477583) (lf 423386749323591750) (lf 3309861)) (node (lf 100615985488007) (lf 9002857885867424759956) (lf 123709555343520) (lf 126454038577176)) (node (lf 53328528793629) (lf 12685107373) (lf 132507057873069) (lf 128654538260526)) (node (lf 8486322024707362447522) (lf 1679437) (lf 2040051) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131956831289446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 15906480331) (lf 1990871)) (node (lf 96216999387271) (lf 96768768688270) (lf 14564384967) (lf 3277107)) (node (lf 7896026205551422750854) (lf 279253416822489110) (lf 106994141370980030466244642) (lf 86871887822876)) (node (lf 6509830175) (lf 516155) (lf 132507057627309) (lf 12214362166))) (node (node (lf 11208351879) (lf 58827026571307) (lf 53331750412305) (lf 16712016089)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 103972048137830297449857048) (lf 3211625)) (node (lf 7969822190145161560200) (lf 66524279136281) (lf 495453140528185382) (lf 95668115193886)) (node (lf 88521223381137) (lf 581699) (lf 62129722695761) (lf 15369453626))) (node (node (lf 110512261243017) (lf 8633913990596238000266) (lf 1080987069898621072) (lf 1056879)) (node (lf 7748434236364146507923) (lf 102816619602099) (lf 136903761928345) (lf 85771570872336)) (node (lf 12550660251) (lf 33539064487979) (lf 136904835915977) (lf 12215148598)) (node (lf 1859747) (lf 118210990497927) (lf 67627817787475) (lf 827470))) (node (node (lf 112710479126669) (lf 15906218125) (lf 7852466261) (lf 3162371)) (node (lf 47832447049751) (lf 7852236853) (lf 6376054863) (lf 85772107743256)) (node (lf 1302559) (lf 102816283967642) (lf 130307900334283) (lf 16241279011)) (node (lf 56628003266567) (lf 15638143177) (lf 1099011914909499570) (lf 126458870415456)))) (node (node (node (node (lf 1204363) (lf 133056611369066) (lf 1204363) (lf 1204363)) (lf 7046897705) (lf 15906480269) (lf 1761463)) (node (lf 711647915559436422) (lf 3288719405) (lf 1777753) (lf 3195205)) (node (lf 101715094462613) (lf 101717107859607) (lf 1089999767986790562) (lf 102265050841116)) (node (lf 53328528777233) (lf 4228341815) (lf 7584211047) (lf 12214640694))) (node (node (lf 13356032135) (lf 102816082665643) (lf 62128917192721) (lf 8255332459)) (node (lf 1204243) (lf 132503030800529) (lf 123709622509769) (lf 3342701)) (node (lf 87421711769739) (lf 101717107974297) (lf 15638257831) (lf 10603839518)) (node (lf 725166411895472272) (lf 11953940565911115726914) (lf 4722875450107657584688) (lf 133053390143546))) (node (node (lf 5033287691) (lf 7315234859) (lf 12470512450370236071954) (lf 1007711)) (node (lf 117108525703317) (lf 133603213631667) (lf 14161633435) (lf 100065222246416)) (node (lf 1286173) (lf 4501284810151336230954) (lf 136904835670185) (lf 639011)) (node (lf 1482915) (lf 1646665) (lf 63228563054643) (lf 16107044942))) (node (node (lf 43431850270731) (lf 25841409253391) (lf 14295916693) (lf 3293443)) (node (lf 87421443301511) (lf 16443154611) (lf 4722803383716721393696) (lf 100065759117336)) (node (lf 720663361889681550) (lf 4094124061) (lf 129758144512170) (lf 102266258800686)) (node (lf 96218610196615) (lf 1663051) (lf 16712114419) (lf 136354475212896)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 4058707078566841466894) (lf 66527500640313)) (node (lf 88520417992841) (lf 62125695688721) (lf 66526963769431) (lf 3342661)) (node (lf 101715631349909) (lf 12282388631) (lf 958565) (lf 15369207836)) (node (lf 6509830169) (lf 4094107697) (lf 7449960527) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 129205167038635) (lf 132506252353737) (lf 16443613373)) (node (lf 12013707411) (lf 1080961228892078224) (lf 119311441666201) (lf 3252619)) (node (lf 10537361555) (lf 136901614297241) (lf 66528037642343) (lf 15369224222)) (node (lf 1335331) (lf 1745101) (lf 132507057660081) (lf 15033172035))) (node (node (lf 10403045515) (lf 11879686315) (lf 14295916691) (lf 778303)) (node (lf 30238650343447) (lf 8929061901273753084066) (lf 1654938) (lf 117657408552976)) (node (lf 103914386186381) (lf 103916399648939) (lf 9150634525732254580904) (lf 15033720928)) (node (lf 1482925) (lf 7047159881) (lf 16443662563) (lf 14362124374))) (node (node (lf 25840603750411) (lf 4058562945234340462606) (lf 1098997070630109332) (lf 3195173)) (node (lf 118207768879239) (lf 12685058197) (lf 15101264080) (lf 117657945423896)) (node (lf 87421510402190) (lf 103916399665309) (lf 13429720636300764741676) (lf 123156980039726)) (node (lf 100617059360903) (lf 13758980235) (lf 16712114357) (lf 15705350250)))) (node (node (node (lf 9597689991) (lf 15637881001) (lf 44535523155985) (lf 576527279736946744)) (node (lf 114910844559501) (lf 7583703081) (lf 66526963769429) (lf 3211609)) (node (lf 7969714099905612644488) (lf 3825655861) (lf 2007269) (lf 133051376877596)) (node (lf 123705863954589) (lf 576494841190875168) (lf 7449731119) (lf 12482887738))) (node (node (lf 110512261111943) (lf 129205167022219) (lf 1080987069898653896) (lf 1933500)) (node (lf 14161207443) (lf 32439284424723) (lf 136903762026649) (lf 3277179)) (node (lf 102815008776339) (lf 1116994424628740248) (lf 108807751488355205353373736) (lf 133051511095326)) (node (lf 811043) (lf 1630279) (lf 132506990543024) (lf 16241279043))) (node (node (lf 13624369291) (lf 12685025453) (lf 1089988771796639890) (lf 1056889)) (node (lf 47830836371475) (lf 1482805) (lf 53332555702301) (lf 128652524994576)) (node (lf 846764701413228692) (lf 103366643826858) (lf 67627146567755) (lf 15704342563)) (node (lf 1368103) (lf 13490512009) (lf 134706483585203) (lf 131955757547606))) (node (node (lf 43433863667727) (lf 96218744414351) (lf 423386749323591702) (lf 3326245)) (node (lf 118208171532423) (lf 1499191) (lf 123709555343520) (lf 128653061865496)) (node (lf 2214846489) (lf 12685107357) (lf 15906726093) (lf 131953073193006)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 2040039) (lf 16242221170))))) (node (node (node (node (node (lf 1138823) (lf 133056342933606) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 13758980237) (lf 1990839)) (node (lf 96217938927759) (lf 96768768655502) (lf 14430134471) (lf 3277117)) (node (lf 1253401) (lf 101717107957927) (lf 133606435250403) (lf 10940022812)) (node (lf 2214830105) (lf 516151) (lf 15906480301) (lf 12214452278))) (node (node (lf 13355835527) (lf 58827831894059) (lf 62127843434513) (lf 136905641238745)) (node (lf 7674638256168252850316) (lf 132503030849705) (lf 123709622509781) (lf 3309929)) (node (lf 1269787) (lf 8120639541) (lf 495452590436827174) (lf 100066161770526)) (node (lf 123705863938201) (lf 614467) (lf 4722875450107926216784) (lf 126456320278586))) (node (node (lf 900812294115631238) (lf 8633913991695749628042) (lf 1728595) (lf 1056863)) (node (lf 1220629) (lf 102816485367955) (lf 9150593986187843240136) (lf 86871082516496)) (node (lf 12550627475) (lf 67624059232307) (lf 136905372803273) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 127007083520135) (lf 67627817787443) (lf 1876046))) (node (node (lf 918828891648401546) (lf 1433647) (lf 7852499029) (lf 3187075)) (node (lf 47832446984199) (lf 12416622771) (lf 6376054815) (lf 86871619387416)) (node (lf 88521357615247) (lf 1548349) (lf 130307900137643) (lf 16241680498)) (node (lf 88859811084653856798556166) (lf 14564270217) (lf 2007157) (lf 128657893703776)))) (node (node (node (node (lf 1335435) (lf 136355146301546) (lf 1335435) (lf 1335435)) (lf 11879653543) (lf 61028331806791) (lf 1117025763931635894)) (node (lf 783705509597364358) (lf 3288719401) (lf 53332287348821) (lf 3227973)) (node (lf 119307280507029) (lf 12416639143) (lf 827491) (lf 10469621788)) (node (lf 6509830173) (lf 4228309039) (lf 7584211023) (lf 15369420854))) (node (node (lf 7305658333200028598407) (lf 96218878664843) (lf 132506252353741) (lf 8255332411)) (node (lf 3422740499) (lf 797232803100295312) (lf 136904298930391) (lf 3285391)) (node (lf 102815008792731) (lf 136901614297269) (lf 15504007335) (lf 117658348077086)) (node (lf 1008894837821505688) (lf 1679561) (lf 4722875449008145956912) (lf 136351925076026))) (node (node (lf 9597722763) (lf 4094042157) (lf 14430150867) (lf 1007679)) (node (lf 954862087250813074) (lf 133602945163411) (lf 1720522) (lf 102264245534736)) (node (lf 103914654638235) (lf 4501284810151336230938) (lf 9150666052579048063176) (lf 1335374)) (node (lf 1417385) (lf 5973286983) (lf 549502933931933778) (lf 16241279054))) (node (node (lf 25840603766799) (lf 4058562945784431853606) (lf 16443449557) (lf 3326211)) (node (lf 100615985504407) (lf 12685090997) (lf 4722803383716721328160) (lf 102264782405656)) (node (lf 87971601793174) (lf 4094074909) (lf 129758144315562) (lf 11677491246)) (node (lf 127005338443943) (lf 58829174300683) (lf 16443662549) (lf 15435874405)))) (node (node (node (lf 1543626759) (lf 12416589993) (lf 4058707078016750108686) (lf 576527280542384216)) (node (lf 97317584773263) (lf 3288702993) (lf 53332287348761) (lf 3162443)) (node (lf 119307280490633) (lf 12282290327) (lf 1876195) (lf 126454307012636)) (node (lf 6509830161) (lf 8657543225) (lf 7449960495) (lf 133053121708086))) (node (node (lf 110510650499207) (lf 102816082649227) (lf 123709085524113) (lf 1999084)) (node (lf 14161191059) (lf 1466419) (lf 136903762043033) (lf 3162491)) (node (lf 102814874558603) (lf 136901614280857) (lf 62129454243881) (lf 126454441230366)) (node (lf 319523) (lf 1876173) (lf 132506789224625) (lf 15435874371))) (node (node (lf 11476787339) (lf 12684992683) (lf 16309215443) (lf 576527829895462974)) (node (lf 47830836387863) (lf 8929043885775664726162) (lf 14094516378) (lf 123154966773776)) (node (lf 103914654638229) (lf 103916399648923) (lf 1925227) (lf 1335397)) (node (lf 1876141) (lf 14027399367) (lf 16443662547) (lf 15369683030))) (node (node (lf 43432789794827) (lf 97318524510375) (lf 1761367) (lf 3227941)) (node (lf 100615985488019) (lf 16443220149) (lf 15101264032) (lf 123155503644696)) (node (lf 1318945) (lf 12685107381) (lf 16175177963) (lf 15369355310)) (node (lf 127005875364007) (lf 15772246155) (lf 16443416757) (lf 16107044965)))) (node (node (node (lf 10134560903) (lf 15637749897) (lf 53331750412361) (lf 16712114409)) (node (lf 114910844690577) (lf 7583703057) (lf 66526963769417) (lf 3318163)) (node (lf 7969822190145161576596) (lf 3825655849) (lf 1892455) (lf 136349911810076)) (node (lf 88521357598865) (lf 576494841190809632) (lf 1974385) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 6862972516324592599178) (lf 1008921229187940496) (lf 16376496316)) (node (lf 12013756563) (lf 63225878470707) (lf 136904298930377) (lf 3309947)) (node (lf 10671579283) (lf 1116994424628641944) (lf 136905372803303) (lf 136350046027806)) (node (lf 1368227) (lf 47834058006599) (lf 132506722107568) (lf 16643981379))) (node (node (lf 13624500363) (lf 15906250925) (lf 1744981) (lf 8657969249)) (node (lf 47832446984211) (lf 4094074931) (lf 6510338135) (lf 131951059927056)) (node (lf 846764701413228684) (lf 103366643826842) (lf 4501501009324950700106) (lf 15704809578)) (node (lf 30239724216359) (lf 14564335817) (lf 16309313747) (lf 133055269191766))) (node (node (lf 87420906365067) (lf 792729753094504590) (lf 423386749323493398) (lf 3162407)) (node (lf 118209782210711) (lf 279253966913945638) (lf 1859683) (lf 131951596797976)) (node (lf 53328528793625) (lf 12685058205) (lf 15906726061) (lf 133052584837166)) (node (lf 8486322021408760414342) (lf 7315529805) (lf 2040023) (lf 16643981413))))) (node (node (node (node (node (lf 1204359) (lf 136354877866086) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 15906513101) (lf 1892567)) (node (lf 96217938911371) (lf 96218677297294) (lf 14430134423) (lf 3350935)) (node (lf 3246879176145877778452) (lf 101717107957911) (lf 1053968771944571042) (lf 95667980976156)) (node (lf 53328528777241) (lf 516143) (lf 8855504637150434525356) (lf 117659958689846))) (node (node (lf 11208417415) (lf 58827026554891) (lf 62128917192781) (lf 136905641107641)) (node (lf 7674638256168252850312) (lf 132503030849681) (lf 136903762043093) (lf 3342697)) (node (lf 32437673631771) (lf 8120639529) (lf 15638257891) (lf 102265185058846)) (node (lf 123705863938193) (lf 680003) (lf 4722875450107926216752) (lf 128655343566906))) (node (node (lf 1138699) (lf 1417261) (lf 63227757764691) (lf 1056831)) (node (lf 86321931657363) (lf 133603213615283) (lf 8265118743802991411352) (lf 10939924496)) (node (lf 12550627467) (lf 67624059232299) (lf 136905372803241) (lf 12483584058)) (node (lf 1384611) (lf 117661167575174) (lf 64329148424243) (lf 15435874382))) (node (node (lf 918828892453707914) (lf 26941189316623) (lf 14564368595) (lf 3195139)) (node (lf 87421443301523) (lf 12685058227) (lf 6375989279) (lf 10939990040)) (node (lf 88521357582479) (lf 4094124085) (lf 129207851638955) (lf 16644333688)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 13724904574675183108148) (lf 131956428636256)))) (node (node (node (node (lf 1335443) (lf 133057014022256) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 4058707078566841499718) (lf 2039929)) (node (lf 783713206178758790) (lf 3288719377) (lf 66526426882133) (lf 3260741)) (node (lf 101715631349911) (lf 100617327796375) (lf 860261) (lf 117658213859356)) (node (lf 2214797329) (lf 4228309023) (lf 7584210991) (lf 126456051843126))) (node (node (lf 1122313) (lf 129204361732267) (lf 123709085556881) (lf 8255266875)) (node (lf 10134659219) (lf 1080961229026328744) (lf 123709622509721) (lf 3195253)) (node (lf 10671595675) (lf 101717107875993) (lf 1044962122311188646) (lf 123155906297886)) (node (lf 1008894837821505680) (lf 1745097) (lf 132507057856721) (lf 639043))) (node (node (lf 11476770955) (lf 7315267629) (lf 118211795902611) (lf 909407)) (node (lf 954862087519248530) (lf 133603213598867) (lf 14094516378) (lf 9664225296)) (node (lf 86322065875085) (lf 4501284810151336165402) (lf 9150666052579048063144) (lf 14362001443)) (node (lf 1482921) (lf 7047028807) (lf 549502933931933746) (lf 16643981390))) (node (node (lf 43432789811215) (lf 4058562945784431853582) (lf 14564368533) (lf 3350935)) (node (lf 118208171548823) (lf 12416622741) (lf 4722803383716452892704) (lf 10201096216)) (node (lf 87971601793166) (lf 4094009373) (lf 129207784521898) (lf 11677581358)) (node (lf 100616656707719) (lf 12175328511995280900106) (lf 16443662517) (lf 15436914790)))) (node (node (node (lf 2617434119) (lf 11879653513) (lf 1712209) (lf 576527280542384184)) (node (lf 114909770817679) (lf 7583703085) (lf 66526426882121) (lf 3342667)) (node (lf 119309428007061) (lf 828762948696850582) (lf 1908965) (lf 128653330300956)) (node (lf 88521357631641) (lf 279256166004293664) (lf 7449927759) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 129205167055019) (lf 132505178546321) (lf 16376496316)) (node (lf 10403111059) (lf 32439284441139) (lf 136904298930389) (lf 3187075)) (node (lf 10537361547) (lf 136901614182553) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 352291) (lf 1876181) (lf 132506990739664) (lf 15704342595))) (node (node (lf 13624270987) (lf 11611234445) (lf 14430134419) (lf 8658034801)) (node (lf 47832447000599) (lf 8929061900174174208146) (lf 14094516378) (lf 15369109520)) (node (lf 103914654638221) (lf 103916399583387) (lf 67627280851019) (lf 15435874339)) (node (lf 1876149) (lf 14564270279) (lf 16443662515) (lf 126458199326806))) (node (node (lf 25840603750407) (lf 97318524510351) (lf 48934106587207) (lf 3260709)) (node (lf 118208171532435) (lf 16443154581) (lf 15101198496) (lf 15369175064)) (node (lf 2214846493) (lf 103916399599773) (lf 132507057873101) (lf 126455514972206)) (node (lf 127005338427527) (lf 128656552321162) (lf 9150688575524852891828) (lf 16108003440)))) (node (node (node (lf 11208302727) (lf 8560118009301034123400) (lf 44535523123217) (lf 16712114393)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 66526963769369) (lf 3162467)) (node (lf 7969822186296669536392) (lf 3825655833) (lf 495453140528414790) (lf 10603487262)) (node (lf 123705863954585) (lf 576494840922374176) (lf 62129856913457) (lf 123157785346106))) (node (node (lf 110511187435657) (lf 8633913991695816810658) (lf 1080978823225868432) (lf 16376496316)) (node (lf 14161240211) (lf 63225610002451) (lf 123709622395033) (lf 3342715)) (node (lf 102815008776331) (lf 1116994424494424216) (lf 132506789404873) (lf 11678277678)) (node (lf 1400995) (lf 56630687948871) (lf 1085497268139327664) (lf 14362001486))) (node (node (lf 86321394720907) (lf 12684992653) (lf 5973385299) (lf 1056881)) (node (lf 30238650327047) (lf 7852171315) (lf 6510338127) (lf 133050571571216)) (node (lf 846763051944411276) (lf 103366643761306) (lf 4501501009324950700074) (lf 16107044899)) (node (lf 56628003282983) (lf 15638077641) (lf 16309313715) (lf 136353804124246))) (node (node (lf 96216999387275) (lf 96768768688294) (lf 423386199232135190) (lf 3211559)) (node (lf 118209782145159) (lf 279253966913945622) (lf 63229100089443) (lf 133051108442136)) (node (lf 2214846481) (lf 12684992669) (lf 16175177933) (lf 136351119769646)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 2039991) (lf 16644874360))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b2240ac5110ae5 0x103a40bc29d0522 0x2066210858d09be 0x206e2c5858d0f8d) (w 0x1dda40ec3dd0771 0x1dea40fc8030b1e 0x207e40f858b0b32 0x1492410c28f073d)) (q (w 0x14cc3f5482383c2 0xa741cf48258fc6 0x20a625983b8904f 0x20ae1c383850ed1) (w 0x13ba416c329073d 0x20c60c1882f89c2 0xbf2419c58b0ca9 0x148241ac3850642))) (q (q (w 0x100440e483783b6 0x1aa635986a8903b 0x1a3233ac5730cea 0x15ce1d585730d52) (w 0x9b2346c237050d 0x105c27746a983c2 0x20e6165835a8d67 0x1c6241dc291073d)) (q (w 0xe143c0483d86d6 0x1644401483f8706 0x89413748418b12 0x60c0bf86d49087) (w 0xe1c1c1876a908b 0x212624984ee908f 0x13bc425c6130b55 0xb3c008484d873e)))) (q (q (q (w 0x6840b8484f8382 0x214e07e817290a3 0x148a42ac29104d9 0x14cc30d48578a66) (w 0x216e1ea83c890b3 0x217612a82590c6d 0x207242fc5750b6d 0x134427a84f708ce)) (q (w 0x15d42b4486189a6 0x21961c4839c90c7 0x5c2433c37b06b9 0x3bc0b6486981de) (w 0x3b4077878690d7 0x1d44008486d82da 0x42438c08710df 0x21ce3b48743010e))) (q (q (w 0xe7243ac32f0231 0x198439748778706 0x21ee27084ec90f3 0x421c5c38b0e4d) (w 0x1e7a43ec133026e 0x1d1c43e487f8cc2 0x1d4c008487d8272 0x220e3a380109103)) (q (w 0x20a2442c1290256 0x138c3e848298952 0x13743df488789be 0x13943df48898f82) (w 0x138c396488b8e56 0x42445c88b09ce 0x146c31a488d8282 0x133440e888f8a32))))) (q (q (q (q (w 0x1d0c008489189ee 0x1e1c19087de8e87 0x1e1c24987969127 0xc843f548958f12) (w 0x4244cc789112f 0x19a4341489b827e 0x762160c6770582 0xeaa334c7d50ea2)) (q (w 0x146c31b46838d12 0x1634395489d8a32 0x19bc33d489f8e72 0xe14392466f838a) (w 0x228605d84d08cf7 0x5b2451c08702dd 0x229e09d88a581ce 0x1cba44dc7511135))) (q (q (w 0x5ca454c4e509ba 0x21c3b748ab8286 0x22be11b827e915b 0x4fc458c08702e5) (w 0x22d61c287849167 0x71245bc2370ad9 0x14142b546758cea 0x22e609e816c8a0b)) (q (w 0x1cf245dc13d0021 0x196c3ef48bd8cb6 0x198432d87ea917f 0x230e20987ca9183) (w 0x1dc2462c4130edd 0x1dc2463c72309ca 0x139c39148c988fa 0x165c39548cb8ede)))) (q (q (q (w 0x164c39b48cd8e6a 0xdac38a48cf8e56 0xdac3d548d18f4a 0xe1c39148d38e36) (w 0x139c3e748d58712 0xe241cf48d78e7a 0x11f420987be91b3 0x237639f801091b7)) (q (w 0x237e3df85970fad 0x1cb2470c74d0021 0x22a645487d109c2 0x238e39d84ff0e6d) (w 0x9c2472c2e9019d 0x216c2de48e78722 0x7ee0de81fa90b7 0x16ec2dc83df0aa5))) (q (q (w 0x16442c5880891d3 0xf741f185bc91d7 0x20242ca877a91db 0x163c2c4877891df) (w 0x124c3bf48ef91de 0x16543f248f18ee2 0x35c18048f38ee6 0xcf40e7833a91eb)) (q (w 0x194c32288208677 0x23de24c8618867b 0x27a47cc2bd0699 0x1692027c04f00aa) (w 0x65c0b648fb8a66 0xce247fc0ef11fb 0xd72480c1cd03a6 0x85415649038592)))))) (q (q (q (q (q (w 0x241e10781f8920b 0xee2484c49f0c31 0x4a40b6490b889a 0x243e10d83e8921b) (w 0x244607d80f70021 0x244e3ed8603101d 0x245630386031009 0x24543eb86010fb9)) (q (w 0x2dc07d888c922b 0xd72446c17102de 0x9ca48bc2e505da 0x89413949198442) (w 0x90248dc6530c9e 0xd741b1891d84aa 0xd8c02a891c923f 0x1adc331491d86ba))) (q (q (w 0x71400186711243 0x88e11182271247 0x4f4113c45709a1 0x21c0448881124b) (w 0x249e3e08773110e 0x1dbc044892511c1 0x1f7a456c72b115a 0x1f5a492c8070c0e)) (q (w 0x249649285fb0bfa 0x2032494c28f04e1 0x17f43ee492b8642 0x180c3ef492d8bf2) (w 0x24c64968813125f 0x24ce3c386050fb9 0x24cc30586030f29 0x24d615a83169267)))) (q (q (q (w 0x198e33286630005 0x24c2332c2b50605 0xc041818323057a 0x24261918908926f) (w 0x4f449cc8a102e5 0x24f609e88809277 0x90a49fc31f11e9 0x2506143828504a6)) (q (w 0xd744a1c3650735 0x251e144839e928b 0x25260de81bf050d 0xc8438049419282) (w 0x6f40fc494b863e 0x2536190876883f3 0x253e3f484df0f99 0x25463c484df0f09))) (q (q (w 0x254e3f584df0f9d 0xd8a4aac14309a1 0x784180495780ba 0x256e191861892b3) (w 0x1f3a4aec1e104e5 0x1dba4afc7bf0bfa 0x1454284496192ba 0x24642b549638386)) (q (w 0xaf41b1879e9233 0x16c2b74965856a 0x25943c4496780b2 0x259630187e90c16) (w 0xf7c21e496985fa 0x15ba4b5c5b90b76 0x22224b6c05500ae 0x10ac2d64889910e))))) (q (q (q (q (w 0x224368876f0526 0x16b626f86450102 0x2340ce894b1075 0x5d432986450ede) (w 0x25c6190839e92df 0x1b444b9c42b0b49 0x14cc2d6896f010a 0x15ac2b885750f96)) (q (w 0x1f1c2fe864f0c8a 0x16aa2d6c60709be 0x14cc215896f853a 0x9dc368896b0f96) (w 0x137c3278645010a 0x2544329864f12c2 0x1f1c2fe89530c16 0x884034860709be))) (q (q (w 0x5cc0b685ad0aca 0x258c26f874d1222 0x25441f883f50c0e 0x180c2fe89530c16) (w 0x15d42b545ad9112 0x25d60f082fc92c3 0x173a4bbc6530ee6 0x89c44049798bca)) (q (w 0x1b5419e87730112 0x5b444b817502e6 0x17f41fa87531222 0x16b4444860b12a2) (w 0x194c3278918867b 0x24642b289689233 0xcf4042877303c2 0x24440b98069112e)))) (q (q (q (w 0x25442d687530fc6 0x17f4305865307ea 0x2224303860312c6 0x137c270872a867b) (w 0x1f04273872e8b5b 0x20a437a45ad8b5a 0x944bb84890646 0x17f43f587e10112)) (q (w 0x1d4c48886070fc6 0x4f444084cb07e2 0x50c3cf82bd00b6 0x182c3c485ad067a) (w 0x246644486030fd2 0xe6a4b4c5e50c69 0x194c322897786d6 0x22340ba889712f7))) (q (q (w 0x1e7c388891912fb 0x1e242fe8143025e 0x222419e87530c16 0x8dc14149198b5a) (w 0x6c414812092ff 0x4f419180110de2 0x25444a987c507e2 0x17f4305891102e2)) (q (w 0x16b419e805b1112 0x260618c891909be 0x1dba4c1c2bd05f9 0x4415e808912ea) (w 0x1f1c0a1813d0f36 0x26040b88951129e 0x181c301860b0ca6 0x246426f874d1222))))))) (q (q (q (q (q (q (w 0x16b4444833d00b6 0x17941b286388e9b 0x1e6c4bd870c92eb 0x137c0a1812f1303) (w 0xcf43a681751232 0x10ac2d5433d8b5a 0x15d431a474d8a66 0x254419089529233)) (q (w 0x222430585fd067a 0x25ce2998972867b 0x226427083210e79 0x261617d88a90bfa) (w 0xc8426f84dd12bd 0x221e44387c0930f 0xc844c387eb0bfa 0x1e242ff87ea930f))) (q (q (w 0x17fc2fe87869313 0x1f7c30587969317 0x26264c484dd1316 0x15d436989730fb5) (w 0x1bcc2b4819d0ae2 0x1f543a883290a12 0x1914304860b0fae 0x17044c4833d0c9e)) (q (w 0x1e144c384dd1266 0x169a3a8c98709be 0x1b543f38825053a 0x15a40ce85710aea) (w 0x182419485090dea 0x1d4c3f087890c0a 0xcf432786450ea2 0x1d464c389890c1e)))) (q (q (q (w 0x182c3c484e10e49 0x1d464c387511152 0x22a627089850e49 0x4f411e80890021) (w 0x154488816d0286 0x15a40df857d111a 0x180c30389630ade 0x244615e85d0911b)) (q (w 0x1efa4b9c5710b51 0x1d4419e88a9111a 0x1efa3a8c4dd09be 0x137c26e87510c16) (w 0x1422443c8870ea3 0x1422454c5fb0bf2 0x22624c2c6050c12 0x1d44443860b0bfa))) (q (q (w 0x221e149826e8ea3 0x137c388897b0f3d 0x4bc0a181750ea2 0x4bc4c0833d09a6) (w 0x1d4419e84d30286 0x115c26b475182ea 0x193c4ae4987828a 0x1d442d6495d8ca6)) (q (w 0x16b444688888ea3 0x5b219ec751067a 0x11b42fb47518176 0x26260f08270911b) (w 0x263619180d305fd 0x246a4c7c2bd05fd 0x15c44b4491b83c2 0xb524c8c5cd12d3))))) (q (q (q (q (w 0x264e48e835f06ea 0x18d24cac14509a1 0xa0a4cbc63b05ea 0xa0a4ccc25904ba) (w 0x18ec4cdc25504b6 0x83414149999332 0x83401381fc933b 0xa1a4cfc283050e)) (q (w 0x1dcc4d0c94100b2 0x13324d1c1db03c2 0xbd42fb4485890a 0xecc201863b0c6a) (w 0x17f419e83f70f8a 0x269626f805b0c06 0x1e243cf897d0e21 0x50c2fe860b0ea6))) (q (q (w 0x23723a9c5ad025e 0x1d4a4bec0111292 0x182c4a84753934a 0x1dbc1918958934b) (w 0x137c4a987c70de2 0x3bc06885fd0ca6 0x4402e899f134a 0x1d4c0b980fb01ee)) (q (w 0x254e30586070b5a 0x254c4b2889705fd 0x17f4329801100ba 0x5cc07d80f701a2) (w 0x254e3a989a50b5a 0x23743a381e1126d 0x1d644a486e706c6 0x254c00681bf0382)))) (q (q (q (w 0x3dc07780fb134a 0x194c3a9817301a2 0x1d4e30384750b5a 0x24de0b9848709ad) (w 0x13344a9c4450ba1 0x1f1c3cd84ff057a 0xcf432584df0f92 0x253c30589510c0e)) (q (w 0x16b449b81430c06 0x268c17e49598ea6 0x1f8c44b879f057a 0x253c49b814312b2) (w 0xcf4329875312a2 0x181c2fe860b0b5a 0x114426647538c06 0x178c17382d0912f))) (q (q (w 0x116a4a7c6050c72 0x16cc2c3495988d2 0x268e2b8863a92cb 0x1d4c44449a586ca) (w 0x269e29f85b68ea7 0xe724d4c1db0a5d 0x137c3e349ab86ca 0x30426849ad8fc6)) (q (w 0x180c3058992935f 0x1e6c26f879e9327 0x26ce0a183629363 0x1d1e2d681c10e8e) (w 0xcf44d881431325 0x1d1e3a387530b5a 0x264e3f284df0f91 0x22224d8c5710b6d)))))) (q (q (q (q (q (w 0x26d62d6813d044e 0x50c48e81d305a9 0x6fc02a82450482 0x26b2122c6030c16) (w 0x181c03489931236 0x9143a3860b12a2 0x99419e85ad0ea6 0x22b2122c889136a)) (q (w 0x2224122892709be 0x9163a985ad02c6 0x1a5219ec5310a3d 0x4f444145ad8d6e) (w 0xd8c0df891e8d2b 0x194c32288268e8f 0x222614485a88ea7 0x22b63bd828f0db9))) (q (q (w 0x22b248dc2650522 0x179430b48ad902e 0x247e40b85a8923b 0x185a493c45509ad) (w 0x4f40b949518a66 0x26b60e982b29327 0x154a4dac3810c75 0x26de2db85bb0432)) (q (w 0xee24dcc46d0771 0xee21f2c46d07ca 0xe024ddc4a50956 0x66c27b49bd84b6) (w 0x270625e83b8937f 0xe024e1c1cd067d 0x14c410f49c585ce 0x26464c8855c938f)))) (q (q (q (w 0xa1a4e4c5330b4d 0x1b9c00849cb8472 0xc49086888dcf 0x71c00846898756) (w 0x248621983b8838f 0x5ba4e6c3df0771 0x132427a49cf80fa 0x1f124e8c3ad0766)) (q (w 0x21ba4e9c7d509c6 0xd8a4eac8e109c6 0x10942d449d78596 0x13dc1ee84f493b3) (w 0x2776236863493b7 0x277e3e484e30fb1 0x278636984e30da1 0x278e3b784e30ee1))) (q (q (w 0x27963ed84e30f95 0x1ba24f3c5eb0c69 0x5ba4f4c769063e 0x141a4f5c07d0342) (w 0x1041dc45078a2a 0x2ec080404183a2 0x27be21584ee93db 0x21da4f8c3f109a5)) (q (w 0x19041cd49f386d6 0x17e43bf49f58c9a 0x27e60cf88a693ef 0x7124fdc06d0d95) (w 0xb0616f85c50582 0x5224fec64b08f5 0x14224ffc0bd06aa 0xfda284c6030c0e))))) (q (q (q (q (w 0x280626884cd00b6 0x280e17585db0bed 0x10fa502c65b0735 0xebc27984f5034e) (w 0x50c1ae4a078766 0x282e32f86549413 0x283629885e50c29 0x283e2c684210821)) (q (w 0x284625f84b90771 0x186c14485310b79 0x2702509c329073e 0x10b449049c1896e) (w 0xbac17a835a9243 0x285e21184ee942b 0x2866299849f0c35 0x286e06a849508f9))) (q (q (w 0x19524cec99d050d 0xca430d4a1d8b36 0x288640f8654943f 0x5c2511c57b0ad1) (w 0x4bc0b74a25833a 0x28a621085a4944f 0x5a2515c0d708f9 0x11f2516c07d033a)) (q (w 0x108c2084a2f81a2 0x1dea519c06f1463 0x11f251ac6570aea 0x10742774a3781c6) (w 0x28ee10681fa9473 0x195251ec3bf08f9 0x1c1a51fc7770b2e 0x1a4c1d54a4186f6)))) (q (q (q (w 0x290e51b87688d27 0x402522c5330a3d 0x291e0b78173033e 0x1b24391806f1189) (w 0x13cc0d4819f082e 0x2352524c76f09ea 0xefc2074a4b833e 0x293e3b78597149b)) (q (w 0x1dec299894d0c35 0x1dfc30287770aea 0xac410f4a518bf2 0x44408981a903b2) (w 0x11cc27a854d05ce 0x1ba42ba857d0c72 0x122c47884990ee6 0x1dd42f685e314a2))) (q (q (w 0x18140ff84cd0ac6 0x1dfc30187710e7e 0x292437441118bf2 0x23c424c87730227) (w 0x12644ad42b18916 0x29460cf816c92b7 0x44e24584990225 0x28dc3918143129d)) (q (w 0x20643b984d10226 0x18143b4873f0ef6 0x165c4f185f90efe 0x180c3b8876f077e) (w 0x225c1f585630aea 0x1ddc08880070bda 0x28d44fb41118c02 0x10842d441118222)))))))) (q (q (q (q (q (q (q (w 0x1cfe25684f28227 0x1ba44a7c0d508f9 0x4442bd83b893ef 0x197451441118eea) (w 0x28d61df84789453 0x28d2529c40709e5 0x1dbc4f183bf0562 0x207c3bf87710eee)) (q (w 0x180c3008111088a 0x13ba088c5750bf2 0x5e427742b18326 0x295e1f884cc94ab) (w 0xe6a348c6910755 0x296e1948a59830a 0x297629986570c29 0x14ea52fc24f0ae5))) (q (q (w 0x81e28f8525040e 0x104a530c06f0821 0x51c26b4a6380de 0x299e1df881894cb) (w 0x211a534c3bf0a3d 0x18d2535c8d50286 0xfac2074a6d8bda 0x24844db4a6f899a)) (q (w 0x29ce088863494e3 0x14cc2f2894d0c2d 0x1dfc30287770ef6 0x293a53aca730bf2) (w 0x1dd453a89b7082e 0xfac2fc87710eee 0x278c53985d30ad2 0x1dca527c1110c06)))) (q (q (q (w 0x1964536877b14e2 0x17e43bf8a4f0cae 0x8f2088c1110eea 0x16da527c35304aa) (w 0x18040884a718a7a 0x29ce1948a048223 0x1dfa53ac31f073d 0x1b2253bc9e70cae)) (q (w 0x2cc4724a7980de 0x141e0e1850691cb 0x7fa16bc1c105ad 0x146c2fb41ff837a) (w 0x142e0e1850a8bef 0x8f216ac1c105a9 0x6fc11f423d837e 0x90e0df8242847f))) (q (q (w 0x7f2120c1bf0481 0x70416c41fd837a 0xb4e0e082d285b3 0x161a168c1c105a1) (w 0x145c2a745878a32 0x153628b854c8a9f 0x154a2a8c5170aa1 0x6f448345538a2e)) (q (w 0xf9628d83e4920f 0x22a2446c51b1119 0x70c4c248a98386 0x280e28d8a02930b) (w 0x293a284c1c30a11 0x143c29b4a4f8382 0x179e28985e68a6f 0xfba418c6611061))))) (q (q (q (q (w 0x6dc11443ef874a 0x14e628785388453 0x17a229dc50f0a75 0xe9c22545e98a26) (w 0x79e0da81e68897 0x14020f2c1b503c9 0x6ec28145018376 0x242632c89088a07)) (q (w 0x272a4b2c51912c9 0x25244cf49cb810e 0x22ee3b388ba9293 0xb024cfc65d13dd) (w 0x6dc11142c18a26 0x27be1c782fe8447 0x13aa53dc4dd08f9 0x137c2774a7d8cc2))) (q (q (w 0x2a062738a1694ff 0x298a50dc4e11435 0x196450c4a6389ce 0x28ae24a8a2a9433) (w 0x2312426c65b1099 0x231c46448c59196 0x232644588da918f 0xa335c66b0005)) (q (w 0x199c001466d8cda 0x199e33881c48007 0x712338c6730389 0x19e40e246738cee) (w 0x19de34583aa838b 0x18c21d5c68f0755 0x1af431846798d76 0x1a3e35f86308d17)))) (q (q (q (w 0x1a7a318c6b50c61 0x1adc33e469f8d6e 0x1a0635b86808cfb 0x1aba318c6b70c61) (w 0x1ae400146af8d72 0x19c635c86708007 0x19ca33bc6b90ced 0x1ab41d546738d5a)) (q (w 0x19ae34e866a8757 0x19b2348c69d0d21 0x6f4008466d8d0e 0x72e0e58010837b) (w 0x420e1c1c30021 0x6fc00841b38366 0x7060e08010837f 0x420e4c1c90021))) (q (q (w 0x1d5400846878e92 0x1ab639080108d3b 0x4235ac7590021 0x1d8400846b78eca) (w 0x1aee38280108d73 0x4235ec7670021 0x1b1c00846bf8eba 0x2600481d88023)) (q (w 0x762006c00d03b1 0xea4280400f801e 0x14061d4850283b3 0x14020ecc50d03b1) (w 0x145428545018a1a 0x142e2348a028a07 0x283a286c40712c9 0x6e416046c789be)))))) (q (q (q (q (q (w 0x1c160c08a808583 0x1a42390c4e5146d 0x18d23a4c497091e 0x164429985a50ae2) (w 0x1d563bd81110ef2 0x7023acc3930c2d 0x1d523aec00d0012 0x25ea3aac417085a)) (q (w 0x164432a47618652 0x1d9e01081008ecb 0x1d1a46dc0590481 0x1ba24b2c00b017e) (w 0x67c2644a0394e6 0x11ea507c4f709e6 0x28de165876901ae 0x101c2168a770ef5))) (q (q (w 0x1d263a481c494ef 0xee422881111401 0x15fc4db41118eea 0x29dc32b877b1503) (w 0x4442fc877f0eea 0x13342ea875494ef 0x1d562fc877f0802 0x67c39180e3118d)) (q (w 0x1dbc24584c9077e 0x29dc3aa84f709e6 0x1da43b881110766 0x1ddc30286030bf2) (w 0x1d5607189ee8223 0x1952477c8ef0ca9 0x68446a4a778b26 0x2a161dd840e9507)))) (q (q (q (w 0x161a543c3290735 0x2a2e31c8a8984c2 0x562546c12d06b9 0x2a3e095816f009a) (w 0x105c21c8a790821 0x2a4640b882c94f3 0x332530c42514c1 0x5640ae80af05e6)) (q (w 0x69c27b4a9382da 0x90254bc42f152b 0x251c2dd4a9980aa 0x3c00488dc9537) (w 0x250c31d4a9d801a 0x2a863178654953f 0x2a8e31d83651409 0x5ec383812f0e45))) (q (q (w 0x10042664aa5830a 0x3544fe8654954f 0x44630081109553 0x1692555c4ff0b99) (w 0x15c42d24aad8b1a 0x2ac62b88aac955f 0x2ace07c80f511b9 0x18e255ac5710ad1)) (q (w 0x8c0de4ab788d2 0x2aee2c686549573 0x1ddc55ec32910b1 0x2b0634886a4957f) (w 0x1862561c6090eed 0x1dda562c39b12ea 0x2b1e32a85970c0e 0x14de33886a30a6d))))) (q (q (q (q (w 0x5c2338c43f09e5 0x29ac26846a38102 0x111423c4ac988ce 0x12641df8a6f1597) (w 0x105c374860b0ee2 0x13d4279876f1496 0x20ac30487770ca2 0x1dfc3ba83b91592)) (q (w 0x1de431588ee94df 0x1ba40d4843e91df 0x171430b4ac98932 0x1da4069865505fe) (w 0x16343bb860b0a66 0x6a439186e90ede 0x4443be843f0342 0x2b3627a84f30ef6))) (q (q (w 0x2b32567c62b0ca9 0x2b36303860b129a 0x2aa432a85c30c31 0x1c8c374832915a3) (w 0x10fc2c681a10352 0x1dec088877d0ede 0x13cc56687711592 0x2b26537877f09ea)) (q (w 0xe6c2cb8ac31299 0x280a4a6c17514f2 0xd944a68723033e 0x28041f585750c76) (w 0x13d40ba876f099a 0x18ac53b494d89e6 0x18d42ba8a038ef2 0x11a43b781110efa)))) (q (q (q (w 0x2b243ba83b9129a 0x19524a6ca6f0efe 0x2a941cd4a798c5a 0x1344194863906ca) (w 0x119c25c846d0dd2 0x1dd41dc8a6f129a 0x67c434494d8efe 0x1ba43b0876a90d3)) (q (w 0x66c0cf81430e0e 0x13d426881751196 0x1d8422689e28ec3 0x232e07c81708ec3) (w 0x25343b084a513c5 0x1d863bf87750772 0x1d844a6c4b709e9 0x20aa537c7750772))) (q (q (w 0x18d2552c7610bfe 0x2b0e2f88a8b9516 0x1332564c5f10c69 0x27d2566c44507d6) (w 0x17c431c836513d2 0x165c1df8a490caa 0x17ec3bb84b70ede 0x2a942fe87710bfe)) (q (w 0xee43b08a6f02ea 0x15e42dc49e98eea 0x27a42fe89e29493 0xbd431d47618ec2) (w 0x29be17a85f693d3 0x2a960b6810d02b1 0x29be31a8a6f0c75 0x29f254ec7751539))))))) (q (q (q (q (q (q (w 0x96c31d4a7d831a 0xaac1548a9c95a7 0x2b5e4ee8a6e95ab 0x16e24d8c5311361) (w 0x21da56cc5bb07be 0x2b5421e4adb8512 0xebc1d985b70b72 0xbd430a853114de)) (q (w 0x1dfc31d86350bca 0x12c00a866c8c2b 0xfda00ac413081e 0x15d430a4ad58806) (w 0x2b7647884ee8c2b 0x2b7e2bb83f10ad1 0x104c207804b07dd 0x16ac1ff8a5e95c3))) (q (q (w 0x1de252fc5330b4a 0x1dec27485930c2a 0x185655d86550b82 0x1dda353c66f0d4d) (w 0x1df42cb8ae38c02 0xe6a30ac6550c2a 0x2b1c4784ae58306 0x95411e46158c2a)) (q (w 0x2b1e268863b06ae 0x1c8a573c0470cc5 0x4e40a1870714aa 0xfd42694a5589a2) (w 0x29ba575c14715d3 0x15041548a9d0bea 0x15d448c885f0b76 0x1084211877b0d92)))) (q (q (q (w 0x8446e4aed882e 0x50c453816f02da 0x13bc41881750e46 0x2bbc0c986e895df) (w 0x23c45768aeb09de 0x18ac3bc862d0ed6 0x29ba576c6150efa 0x1dec2ba89b7075e)) (q (w 0x2bbe3ba84170842 0x15ac5378469158d 0x2972578c5751232 0x111451a4af38bca) (w 0x1dc43bb88f114aa 0x18ac3bc8aed15de 0x18543be862d0ed6 0x2bb621084ee94ab))) (q (q (w 0xd72577c3550c71 0xfda57ac6390bb6 0xc641cd4af780ba 0x2bee3008a5495f3) (w 0x15aa57ec8190ef5 0x246456385d38ba6 0x2bf426683f50aea 0x18bc3bc84cd07d6)) (q (w 0x2b1e3bb83bf0ed6 0x50c39186051485 0x2b1c3bb83bf09a2 0x1dc44788a5515f6) (w 0x4e41ae4a438c2a 0xefc5658a4294ab 0x23c43b88afb0eee 0x1dd42848af09487))))) (q (q (q (q (w 0x1c8c0bc8a7e958f 0x134409c81430e0e 0x10845578a6e8e0f 0x1dfc3bd87770a66) (w 0x1924383844d0c0e 0x2bac563877b0842 0x18ac3bc862d0ed6 0x1c1e30a8a430efa)) (q (w 0x23740798a850911 0x1344266814507d6 0x2bac563877b0842 0x2b2e17382d4950b) (w 0x2bee1b18af186be 0x19245574afd8aca 0x1ddc2998a6f0842 0x1ba4542844d0c0e))) (q (q (w 0x1dec383848b093e 0x1dac3bc8aeb158e 0x1dfc3be862d0c56 0x180c52186150c92) (w 0xf8c42f46159486 0xc8c50c470787ba 0x2a1609a835e9487 0x2fc22d4ac78476)) (q (w 0xfc452b8aff89a6 0x248427b4b018766 0x122c25f89f69607 0x2596060896493ef) (w 0x129427a4b0588b6 0x10b43b04b079606 0x29ba584c4f30866 0x13dc3b084070766)))) (q (q (q (w 0x2c2e30a877313b6 0x29bc2bd857f11dd 0x29ba477c3b30efa 0x23bc3b04b0d8afe) (w 0x247a477c6150ee6 0x105c21a891f8b1a 0x15c458484f30ef6 0xebc30a877314de)) (q (w 0xfdc2694b0f91de 0x116c00580bf1623 0x109448f4b139402 0x2b4439181a10d92) (w 0xebc53785710652 0x23bc25f86e90b1a 0x2c3c24586150ee6 0x1dec3be877f1616))) (q (q (w 0xeb45378b130aea 0x2b463b888ef075e 0xebc5378571123d 0x10d4584877b082e) (w 0x23bc56884ab09e6 0x442477c6150ee6 0x18543b988ef13b6 0x2afe55f877a923f)) (q (w 0x217a568c3190c35 0x164c3bb87790a7e 0xefc4fb4b0b8b2e 0x48c05780ce93ef) (w 0x126455f4b0f8242 0x10cc5858654957f 0x25d64ba839a962b 0x1dcc4778b150221)))))) (q (q (q (q (q (w 0x111451b4b158c2a 0x134c57b8362946f 0x2aa43914af78286 0x28042228a3715ee) (w 0x1de458a862f0ed6 0x12fc38387710dd2 0x2c2c584848b0956 0x23bc08883ad0866)) (q (w 0x1ba251bc6150ee6 0x231255fc19f157e 0xefc55f872300de 0x247c3bf86010eee) (w 0x105c51b877b0b1a 0x23bc08884350d92 0x1dcc27986150ee6 0x180c3b84abf8c2a))) (q (q (w 0x2a4255fc8ef157e 0x1c8a548c1750342 0x28dc3bd8a9113ee 0x12ac3b8877f123e) (w 0x44455f84bf0dd2 0x2b8c30a877311de 0x17ec51f461591de 0x108427648ef8c2a)) (q (w 0x27de144839c923f 0xd941f883b915b2 0x246431d85690be2 0x1a0a51bc7750aea) (w 0x8f22d6cae10b5a 0xfd412a818d1482 0x15d431d85690ad6 0x29062a2885e947f)))) (q (q (q (w 0x2a4620b84210ef6 0x5ba55fcac10a71 0x15fc31a4ae180d2 0x11141f5899095c7) (w 0x18524c8c4d109a6 0x11a448c4af78bf6 0x2a443bd83b91613 0x1dc2548c7750842)) (q (w 0xfac54885fd149a 0x50c4f884d109a6 0x1de430a85fb0eee 0x1924316862b0ed6) (w 0x1dcc3be872311de 0x2a462a283b8949b 0x129e25884a70771 0x130c25dc4bb0771))) (q (q (w 0x2c562bb85b69617 0x1aca57fcaff0999 0x15d429e85b70306 0x28fc51b46b38916) (w 0x28fe09984d0946f 0x18ea58bc3f11445 0x18e258cc57d06f2 0x2c762f98b1b86ea)) (q (w 0x1da251bca370c29 0xcdc19886e91456 0xdec03380a2963f 0x152c10c86390876) (w 0xfac5334b218c3a 0x2c8431485f115fe 0x125436486e9007a 0x231453d806900de))))) (q (q (q (q (w 0x2bac58b876901c6 0x108458f81630bfe 0xefc4b18a370ef6 0x2a743b88af70eee) (w 0x1dcc3bc8b19163a 0xb523b5c76b0c2a 0x23161ad835f017a 0x185432485fd0ed5)) (q (w 0x29343be862d0c56 0x1084418476b91de 0x185424586b30ef6 0x28de06a8a7a8d67) (w 0x1ba42618b170975 0x1ddc4b183bf146e 0x18543ba87710d66 0x1dac30a85fd0916))) (q (q (w 0x2934477862b0ef2 0x2bfa25dc77d0ee6 0x1d8420783af07d6 0x130e3b88b01077e) (w 0x2c4a359c5fd15fd 0x130c3bb476b8bfa 0x18ac3bc86490bf6 0x1df447784f3082e)) (q (w 0x18542fe84bb0c2a 0x12b45808a028987 0x1dd425d84c31382 0x2ad225dc77d0c2a) (w 0xdfc31d44c387d6 0xf409047798afa 0x280e12982ac91df 0x1d861d783b30ec1)))) (q (q (q (w 0xcdc37480d70ed1 0x248442f4a378662 0x2ad62c2863a949b 0x18e257bc9211629) (w 0x100c2664b1584c2 0x2c86030809e963f 0x279a591c5810c6d 0x2c9622883b90afe)) (q (w 0x12ee30a85f90975 0x17a230ac4030c69 0xb7e2e685d105be 0xee22e6cac30771) (w 0x15ec53745d19592 0x277426245e98772 0x18f2561c5750e0e 0xa6c3374b278a16))) (q (q (w 0x105c42f4b29852e 0x11640a284d69657 0x2cbe20185b6965b 0x15d438389dd0771) (w 0xeb41d984c49663 0x2cd617382d09667 0x134259bc2cf06c5 0x18e42f18b3986aa)) (q (w 0x134259dc5ed08a2 0x116451f4b3d88a6 0x2c361d98b0c947f 0x18e431a84071511) (w 0x2cfe07189fc9513 0x161a337c3250cdd 0x267c3644b418766 0x2d16094816a9687))))))))) (q (q (q (q (q (q (q (q (w 0x231a5a3c0f502d9 0x12b457f48c781aa 0x12ee25d876e9693 0x18d25a5c6610ee5) (w 0x197c3bd4b4d8c3e 0x17bc31c4b4f8976 0x2d4e32d877e96a3 0x12ea5aac5af0c69)) (q (w 0x119c5004b578cc2 0x15d45adc3b916b3 0x231c3914b5d8afe 0x30422d48c78ee2) (w 0x50c268836316bf 0x904463819b0702 0x16fc3bb825b077e 0x189432f877b0bf6))) (q (q (w 0xfcc31d86350be6 0x2c0457f86e90806 0x130425b81110ee2 0x1dd425e89c1095a) (w 0x12ec3b784f70916 0x2b5a463cb570ee6 0x2d763ba811116ba 0x231e25d88c716a5)) (q (w 0x12b425b840115fd 0x195c3bd4b619382 0x4445b0877f16ba 0x2d5c3b988c707ba) (w 0x1dca088c4bb0eea 0x44425d866109e6 0x2d2e5a584ba918f 0xbb454e8a3708fd)))) (q (q (q (w 0x280431483bf088a 0x1dc42c085af0eee 0x17442fd86391232 0x10b421985f10bfa) (w 0x1dd45a58b4f1242 0x2d4c463876f0222 0x18942db41118976 0x5c225dc57f0c6a)) (q (w 0x8842af477581da 0x334259845a918f 0x10140324a378772 0x9c05d81bc880b) (w 0x1e442c987849697 0x2d4e11a835e969f 0x9ba5abc1290e85 0x27cc3c04b5d8442))) (q (q (w 0x285c3c44b618e12 0x2d96194879696c7 0x6fa5b3c23706c5 0x4ac5ab4b6980b2) (w 0x2dae11d836296af 0xe725b6c29d0739 0xa343334b6f8522 0xa340e24b718516)) (q (w 0x50c26b4b738516 0x2dde173836296eb 0x343a14b7986be 0x1b2a5bdc78d001e) (w 0x4e41af4b7d8846 0x163442f879296ff 0xf8c2c9879107ba 0xca446c4b818f0a))))) (q (q (q (q (w 0x2dee0048b7a9707 0x189642f86251231 0x1e125c2cb0d1661 0x14ac13f4b878b2e) (w 0x2e1e5c3878e9713 0x1e125c5c37b0c75 0xa125c6c7930b1a 0x120457f4b8f8106)) (q (w 0x17ec5864b91899a 0x1e4c2cb878f0c02 0x24643c94b938b1a 0x2e4c1dc846d0b1a) (w 0xa0a5c0c78d1702 0x8dc1af4b93854e 0x2e065c08784972b 0x5ca5cbc2a10505))) (q (q (w 0x2d3a5ccc13d01ce 0x7f41434b819702 0xb9c31c4b9b933a 0x134c05f84cc973b) (w 0x2e7e1be8638817f 0x5ba5d0c2a70509 0x2e960968ba38336 0x13425d3c46709a1)) (q (w 0x122c23c8ba9888a 0x20fc1c487250286 0x2eae3c28653077e 0x2eb60a1848109a1) (w 0x1b2c0ba848b16c5 0x2d9c1fb4b63810a 0x134426983ad0182 0x21cc5b1819f0992)))) (q (q (q (w 0x5b43c280870112 0x2d8e0a18ba702e6 0x50c04488a110e5 0x2ec649d845a975f) (w 0x17ec5b18baf09a2 0x1e1c5d5878f0c02 0x191c0a18ba7175a 0x20ac1c3883f0ca6)) (q (w 0x18325b1c3890e4a 0x13225d5c5070bc6 0x108c53f4bad93b6 0x4fc09d8742975f) (w 0xdec57a84d09767 0x1e345bd4bb58272 0xdec098815a96f7 0x17ec3038894976f))) (q (q (w 0x2eee33086549773 0x262c3cb4bbd8712 0x5825dfc49f092a 0x18ea5e0c15d0162) (w 0x2f1612d8bc384ba 0x9fa5e3c21303f9 0x2f41ad4bc983da 0x96c2dd4bcb86be)) (q (w 0x1e140428b7c979b 0x97c0324b7d8ed2 0x1e5212fc15902b6 0x11a42fb4bcf8c02) (w 0x8942af4bd18baa 0x2f562b8855e97a7 0x7025ebc2eb05a9 0x23a25ecc0b90042)))))) (q (q (q (q (q (w 0x10f25edc1cd0542 0xc7c1cd4bdd8802 0xdac329864517bf 0x2f8e05c81c097c3) (w 0x22e25f2c4ff0a49 0x92449148b981ee 0x2fa611a8afa97cf 0x2fae0df81bd050d)) (q (w 0x2f825f6c0fb02e1 0x6244f94be1830a 0x1d4a5f8c28f17df 0x50449e4bf3831e) (w 0x2fd607b816c927b 0x2fde37980f70dcd 0x14925fcc893073d 0x5040b74bfb8776))) (q (q (w 0x78c0ef892297fb 0x248e148887683c7 0x29d25ffc6810ccd 0x7842914c018522) (w 0x30161448a749807 0x9ba603c2250695 0x2d742b64c098522 0x4f405d81729817)) (q (w 0x303e09784d2981b 0x304607c80f510dd 0x304e002800b0201 0x158260ac9f30e1d) (w 0x7843f1456187d6 0xee422884d0982f 0x2ade55b84d09833 0xe7260dc06902e5)))) (q (q (q (w 0x6244bd4c1d851e 0x3086095816e983f 0x308e32986451059 0x30962b584030add) (w 0x163432f842512dd 0x309e2128a6292df 0x1e6c36687270b1a 0x1c403d86c49853)) (q (w 0x1cac03686d09857 0x12b44454c2b9856 0x10942d54c2d848a 0x305e60b8788985f) (w 0x239a576c65d15d9 0x38c23d4c318522 0x28a62c68a289867 0x105261ac5790ad5))) (q (q (w 0x30de3e58803077e 0x1fec00680090d6d 0x3400488829873 0x2240b84c3b8f46) (w 0x1c9261fc0eb187b 0x4f4452438b8716 0x6fc0de827e9883 0x1ab2621c00d0012)) (q (w 0x9fc01180531796 0x3116115835f0506 0xa0c13f80531571 0x8ac5e5822b1573) (w 0x30ea623c22b06be 0x4fc1af4c49801e 0x31365e58ab89897 0xd7a621c00f1885))))) (q (q (q (q (w 0xe2433d4c4d989a 0x2400686ac8cf7 0x313e399800f0e66 0x96c628c30906b5) (w 0x314e627872704a6 0x8ac629830d04fd 0x23541c18727189e 0xe2433d832f0656)) (q (w 0x3156044899a98a7 0x315e073813b02e5 0x316604380890395 0xa141168089037d) (w 0x13b2116c2a104fe 0xefc2924c5b8846 0x317e06084d698bb 0x9fa630c2ed06b5))) (q (q (w 0x1a8a631c215041e 0x108c4244c65833a 0x319e1bc88c49093 0x250258acb150c69) (w 0x104a4a0c287045e 0x1e7c3cd83bf0846 0x19443ce87a50d9a 0x223c0074c698ca6)) (q (w 0x31a41b1822b18d7 0x5cc03486090c16 0x240c12a836298d3 0x67c6348847153a) (w 0x314c184816d033a 0xcbc19583870706 0x31b62c08bda98d3 0x8bc637c57d0ad5)))) (q (q (q (w 0x31ce044817298e3 0x31d6115899b06bd 0x67c43788491101 0x440b6860b02ea) (w 0x21c04288e10d7a 0x194c32381730112 0x2126634833318a6 0x182c329864715b9)) (q (w 0x67c3b9842302ea 0x5b40ce86c90ede 0x21241c38c530666 0x1e3c10d852e9093) (w 0x9ec1df850316f6 0xd8c3c382370456 0x135c59680c108ae 0x104c20883bb07d6))) (q (q (w 0x245c03486530ca2 0x22445a8b7d10e6 0x20ac1c38c5302e6 0xe0c1c288490f02) (w 0x22d45288788916b 0x21261c28c531092 0x39c087887302dd 0x314c42480ed01d6)) (q (w 0x3182087c385070e 0x50c3c042e585ca 0xe141c18c531093 0x10ac3e548b5821e) (w 0x7cc1434a518846 0x2202596c8b515bb 0x31863cf813f0276 0x1b32634c19f02e1))))))) (q (q (q (q (q (q (w 0x1eb43d487a50e9a 0x1d361c186510c8e 0x7d46348c6106b6 0xa24150829f060a) (w 0x2cb414182871336 0x3b4199810f0706 0x23a2199cc53116a 0x43a2bcc1d50af2)) (q (w 0x21c0e48c53027a 0xcce62983330112 0xcce1998a6b021d 0x29ae09d87a3001d) (w 0x29ae53581431875 0xcac08783830666 0xcce62988b5065e 0x18ea535c38314d5))) (q (q (w 0x29ac12c8b2d84aa 0x43c45a832b065e 0x16f2087c33318a6 0x191c50b43339242) (w 0x28643d448b58ca6 0x29ae2ba85b8942f 0x58261dc12917e9 0x20fa629c4f70812)) (q (w 0x4ec5fa4c778c16 0x214043801097eb 0x17f419d4c798112 0x9ec1b14c7b821e) (w 0x31fe07d8c7298fb 0x50c63f8227037d 0x182c63d4c81846a 0x2241c2887298f7)))) (q (q (q (w 0xe1c54e4c8384ca 0x32160a1835e953b 0xd72643c02502e5 0x2340b94c8985aa) (w 0x321e07d8c869917 0x4fc0b7805506bd 0x323e16a8362991b 0x32463c3838d0ee1)) (q (w 0x2f660b78bd906b9 0xb52649c5eb0c6d 0xefc3c24c958bf2 0x326627f878e992f) (w 0xd6a5eccc8d17b1 0x7041b14c8d86ea 0x327610782849937 0x320e4158c8302dd))) (q (q (w 0x5c264fc3850f1d 0x320a650c68d004e 0x8dc2b74c838286 0x2eae3008baa9947) (w 0x2766328864713b1 0x1342652c40909ed 0x320c09d87518ea2 0x329e17886389907)) (q (w 0x1ab2654c1eb171d 0x19ea655c08300fe 0x20c13e4c839906 0x13d2656c2a303d6) (w 0x10d41dc4caf8982 0x9c1424cb1885e 0xa846274cb38042 0x9746224cb5854a))))) (q (q (q (q (w 0x1ccc4c24c4584c2 0x30d61178c34996f 0xfd465cc13709a5 0x32f62c785aa9977) (w 0x110622083ad0885 0x16e2221c3b30879 0xefc1034cbf842a 0xa1402a82429983)) (q (w 0x83c0e68c631987 0xa444e44cc5842a 0xaac6274cc78b32 0xfc08d4cc98552) (w 0x2dfe1bd8b7e9997 0x3336325864109dd 0x27a62ba89e91231 0x9fa667c53d0b71))) (q (q (w 0x16c0a44cd18a52 0x17cc1ba863699a7 0x335e33084ee99ab 0x48c1dc84710c71) (w 0x10dc1bd803d066e 0x64c36287030dca 0x1ccc0ba8195031a 0xb7c23b820699b3)) (q (w 0xeac34886b10d4a 0x13bc1fd84610922 0x19842ae8cd909da 0x183c2ce87310e52) (w 0x16e42038571082e 0x1cec31588e30b7a 0x29ac39b85910bf2 0x13742fd87350a8e)))) (q (q (q (w 0x6aa103c5fd0e5a 0x18e419b82df86f6 0x10e427a85f10c52 0x16f4103872f1242) (w 0x13ca103c5470e66 0x2fec1f443ab9242 0x16dc471857f0772 0x1b9223bc73310be)) (q (w 0x6bc58783bf1456 0x11dc2d98b8b0e56 0x17c41d582450e5e 0x1c8c314859903c2) (w 0x332465a8215042e 0x17e42a38733040e 0x17f439685ff0e4a 0xe6a103c5fb0e6a))) (q (q (w 0x1cbc0c6831f0cc2 0x2704381867b0dca 0x15fc1b2837b1616 0x81c30f86350c72) (w 0x81e39985ff0e4a 0x313a23bc8e30b9d 0x1cea103cb1d040e 0x32d411e447788ee)) (q (w 0x15ac2b48a6b00ba 0x1cd415e84770aea 0x17fc45485fb0e4a 0x17942a381cf0e66) (w 0x1c9c2f5873b0c5a 0x1d9439b4477840e 0x1cec535862d0cc2 0x18a42fc8735042a)))))) (q (q (q (q (q (w 0xe2c39384770bf6 0x91410385470bfe 0x784494447789d2 0x10e439186c51856) (w 0x16f439a88cd198a 0xeac2f885fb1232 0xe2c3928733042a 0xeaa358c5470bfe)) (q (w 0x1ac431487238be2 0x1ccc2a384770e5e 0x35c4c74477840e 0xe2c396873b0dca) (w 0x17e418c83350e4a 0x1c9c31485ff0bfa 0x254c23946b18be6 0x254e2ba86369253))) (q (q (w 0xbcc2bf89290771 0x246431c863511c6 0xaf439d862d0e66 0x17fc2fc87250e76) (w 0x17ec39a86b10a8a 0x1c9c23b8c4f0be6 0x188e3118477840e 0x1b140ca866114e9)) (q (w 0x1c941c582891992 0x1b9439785ff0b7a 0x18d42bf8b0b1382 0x335a1c5c61f0e66) (w 0x2484616872f032a 0x105c245873313ba 0xe2c66485b30d8a 0x1cbc33082b08d63)))) (q (q (q (w 0x2c2c4e086e5048a 0x1ccc35885b90afe 0x81c1c584170916 0x18d2158c62308ee) (w 0x19843b2438b8be6 0x9141c185fb0e6a 0xe2c2bf89c10e5e 0x17cc48c87370c5e)) (q (w 0x81c39384770562 0x22f452d42078e66 0xd941be83830e06 0x1b9439e87270c72) (w 0xee2158c2071636 0x4e42684477886e 0x1ac647887728c47 0x1d963d684990dd9))) (q (q (w 0x182c3bf84990ee1 0x23c63b486e90bfe 0x24a6375860b0de5 0x296e3cb84990dd5) (w 0x1bd2587c085087d 0x1faa5fdc4930932 0x30b65fd8701092a 0x335e3e8849f0de5)) (q (w 0x10fa66cc3bf0a45 0x6f266dc3af0766 0x1f7a66ec13d0282 0x21ba66fcc2d19ae) (w 0x15c1434ce18c16 0x12543f44ce380ba 0x15413f4ce58dfe 0x33a620b84f299cf))))) (q (q (q (q (w 0x33ae1d985870c7d 0x1cb2676c651106d 0x17fc305873d0926 0x339e673828499df) (w 0x30aa678c40b00c9 0x180439d4cf38872 0x864109828499eb 0x4fc09d8ce099ef)) (q (w 0xa742d44cf990a6 0xb2463e817299f7 0xb141ae4c7d81ea 0x33fe1df8a7a99fb) (w 0x6f2680c13f02e5 0x340668081730276 0xd741af823517c5 0x34161c287869a07))) (q (q (w 0x143c1d183bd157d 0x1b140ca872e957f 0x8dc50a4845908a 0x34264d185a89a0f) (w 0x1e4c685c4210f09 0x343e110856c9a1b 0x13e2688c65d1979 0x49c1a64d139376)) (q (w 0x345e03d87849a2b 0xee268cc5e505f1 0x16544214d1b8bea 0x3476097815c9087) (w 0x347e07380eb0e85 0x2612454c5151151 0x145428449858a2a 0x143612e850c8a13)))) (q (q (q (w 0x2d8a202c0510809 0x3f46084b63870a 0x2ee63048bb89823 0x347a5fdcbfb19ad) (w 0x3c3ae4cd781da 0x30ce2728c328ebb 0x31b2632c0eb18c9 0x8bc5cb4c6d83aa)) (q (w 0x13862708bbc972f 0x30ba48fc65d123d 0x18bc5e94bbd8b1a 0x30be32b8cc697a7) (w 0x300226ec4dd1455 0xe1c6044a2b870a 0x15e60e685789803 0x2afa3a8c13d0ea1))) (q (q (w 0x139c5304abf877e 0x302632c8a8694c3 0x29d2663c38704dd 0x6d40f14d1f870a) (w 0x253e272894e83c7 0x11e25f2c59117c9 0x19642774d2189c6 0x2d2625b8b489a47)) (q (w 0x2aa2692c3871075 0x196c54d44e589ca 0x284e32d8a129553 0x264252fc58b14bd) (w 0x137c48f49918c56 0x2f4e2ca8bd2923f 0x2f6a576c4df15d9 0x2c5f44bdb83aa)))))))) (q (q (q (q (q (q (q (w 0x28ae32f8a2a97d3 0x3022530c58d14c1 0x197c6924c098326 0x297e32b8a5e9a4b) (w 0x3122693c2590b0d 0x1c0a44c498f46 0xe2432a4d29800a 0x29162c58a449a57)) (q (w 0x90a5e7cbcf0f1d 0x159402e8d2d84b2 0x9fc6738d2c9a5f 0x34c62ba85ba9a5b) (w 0x34ce28b85190b71 0x7ea690c3bf1a41 0x2d1a69ac1cf0c12 0x108453f4d378252))) (q (q (w 0x28be3298a2e9a73 0x3362568cad1062d 0x22d43704cd98a66 0x28f63298a3c9a77) (w 0x203a610c0871841 0xecc3384d3d8c0a 0x3b40b64671875e 0x15a402e823c9a7f)) (q (w 0x1a9c29c423d8ad6 0x3d407c8bea8a73 0x1b5421287c08d4f 0x214604288509a83) (w 0x350e40285331025 0x2faa6a2c3810c71 0x3e418b4d47801e 0x3c35e4d4983e6)))) (q (q (q (w 0x352e3ff8009001a 0x19a597c401165d 0x14c045440b8816 0x353e05b835c9a9b) (w 0x18ea6a8c8db06b9 0x292c3584d538b02 0x126451e4a4b91e2 0x3400781c2947b)) (q (w 0x1d7228ac5150012 0x3c0de4d558586 0x1b7c21287cc9aaf 0x1a1633986849ab3) (w 0x15426adc0c106b9 0x357631484f307be 0x29a26afca5b0f0d 0x1944396873511c6))) (q (q (w 0xd6c5e58c949ac3 0x51462f835c992b 0x358e11b8c4c98bf 0xa1a6b2c13909a5) (w 0xa8c6aa4d678106 0x7cc0418317050a 0x32dc2b54d6981e2 0xe0c3938237188a)) (q (w 0x32de65a88d4988b 0x1ab26b5cbbd0d89 0x35b601080b700a6 0xa9439c828913b1) (w 0x2766395857111aa 0x186c29982b10e71 0x1cf408783190c8e 0x1264304873505e2))))) (q (q (q (q (w 0x43c37285ff0e7a 0x8ac627860b0e5a 0x19ec46a83830e4e 0x1ce45ea85b88563) (w 0x1cdc471861b0a66 0x86c10a88d5115e 0x1c9c328864d0c8e 0x1cd418683190706)) (q (w 0x1cb424c86050c12 0x1cf408786e50c16 0x2352158c2210562 0xac4172833f18c6) (w 0xe0c393867b0bfe 0xde462742b1821e 0x18ec5a085f6861b 0x32d413f4b418c72))) (q (q (w 0x35c61fd86909adf 0x19ea6b9c0b706c5 0xdd41864d758bfe 0x2dc18b830d83d2) (w 0xb241588bcb06c6 0x23541c187270cf6 0x1c9c18688d49aef 0x3532186c67b0706)) (q (w 0xa1c62782a30042 0x23541ba83791572 0xc5c6bb83830e4e 0xd8c33d82b1061a) (w 0x169a186c3830e4e 0x25b43464d4d8ae2 0x14cc6b5872a9af3 0x9fc39a82890546)))) (q (q (q (w 0x7a46b787390c12 0x191c39983791aaa 0x19ec1618d750e7a 0xc361c18727061a) (w 0x23526b7c2931779 0x2f0c5a0430d861a 0xa8c4ec86c49787 0x31146aa856b1572)) (q (w 0xd7c6bb867b0e66 0x235418683830e4e 0x3116304867a93b3 0x258c4ec8bc31571) (w 0x35dc2ce88d5188a 0x20e41ad82c306be 0x1c9c33d830d1aea 0x2ae446a49d98706))) (q (q (w 0xb0c4ec8739196e 0x35dc186835b06be 0xc3633d83830e4e 0x1c9c11b822b1681) (w 0x19ec2ff830d0706 0xa1400d821e93b3 0xc4435689d9196e 0x1ccc16182c91aaa)) (q (w 0x8d4115867b0562 0x31161c18727061a 0xa146b6cd6d062d 0xac46278cb703d2) (w 0x1c9c186822b0cf6 0x9ec6b64cb78706 0x35b6186867b0562 0x41c30c80c51a31)))))) (q (q (q (q (q (w 0x1b141948499031e 0x34407882a70dca 0x191c0f98317050a 0x31646a867b0562) (w 0x32dc06281450d59 0xd746b6830d046a 0x31646a83830e4e 0x35a4372832911ed)) (q (w 0xa1405b82b30d5a 0x18e42f28ced062e 0x1ce44ec8533039e 0x31141ae8d6d018a) (w 0x8ac15886470e66 0x1cb42ff873d046a 0x182439a88e30c16 0x1c9c46a82370cf6))) (q (q (w 0x1caa062c30d0706 0x182c06285311ac2 0x235411b867b0c12 0x31618683830e4e) (w 0xe840c2837b0e05 0xa243728329020f 0x17fc65980f10e7a 0xac432381f3062e)) (q (w 0xd4c1b288d50cf6 0xe0c393830d018a 0x1c9c323810691c7 0xca414483650706) (w 0x1b9433d85ff0e7a 0x31418a80e9050a 0x235411a88e30d5a 0x19ec18683830e4e)))) (q (q (q (w 0x7a41ba8c4e820f 0xc341c187270456 0xbc4e349d98cf6 0x313c0c281090c36) (w 0x12641bd83750e06 0x41c37282770652 0x276418b80d101d2 0xac432385ff0e7a)) (q (w 0x3141a9822b0cf6 0x235411a88e30d5a 0x1cb418683830e4e 0x19ec302867b0c16) (w 0x3160a28ab8805f 0x23d2083c3bf0e55 0x318c28a41098646 0xdd41ae42b185ca))) (q (q (w 0x16402e8926861b 0x8841b28c848cf7 0x11d407d8bf691c7 0x271e2c686f091eb) (w 0x1bdc006800f0dcd 0xd424ecc6f70012 0x2fde1c184d3024a 0x3c00680090d7d)) (q (w 0x8ac5e54c458fe6 0x3c00481be996f 0x3400488e099db 0x9fa68cc7c5001e) (w 0x7843c24d6183d6 0xe0c1a74d698f8e 0x16642ca8800869f 0x35d642381109adb))))) (q (q (q (q (w 0x2f4a421c3831085 0x2c2c3144bd389fe 0x14ee560853a9aef 0xee247cc62d11f1) (w 0xefc50d4ac18862 0xe340f089829af7 0x35fe03887cc9afb 0x3606316862b0f4d)) (q (w 0x360e07180d30de5 0x22026c2c6590ca9 0x361e006800f0012 0xa0a4c1c3831305) (w 0x362600280230486 0x360c37580d50f0d 0x1f863f08d869b07 0x3400780090d69))) (q (q (w 0x3c61c47ef8fde 0x1e5c0f088069873 0x362e12286549b0f 0x10526c6c4e70829) (w 0x363e2cc83bf00f6 0x2f9a6c8c0e30601 0x2f9e138826d0092 0x31ba1a6c3830699)) (q (w 0xefc6c64c6f8466 0x4226cac07b1b27 0x840b64d9783c2 0xc7c0bd839a9b33) (w 0x367603d87c09b37 0x367e2cd807b11cd 0x23626d0c5990ca9 0xe240174da3851e)))) (q (q (q (w 0x369e1c8802e9b4b 0x1cb46d4c1270699 0x166c2ca87c89b57 0x197c32d88109b5b) (w 0x36c623684c89b5f 0x104a6d9c0851725 0x270a6dac3bf0b2e 0x360c4c749c383a6)) (q (w 0x1f6a6dbc3830f0e 0xa126dcc7d90b12 0x4ac4374dbb83d6 0x5ba6dfcc3f1b7b) (w 0x8dc5bf4dbd9b7a 0x2f665ec816c9b83 0x1241144dc3825a 0x37161fa856e8093))) (q (q (w 0x126136804904e1 0xe6a51cc49d1471 0x2145d24dc79126 0x5e00b81e49b93) (w 0x1f726e5c13110dd 0x66c5ec45cf8b9e 0x4a44524dcd825a 0x373e042816e914b)) (q (w 0x15ca6e8c0851115 0x8bc28243ff87fe 0x15ce11c82828a0b 0x273a6e9c3eb0d8d) (w 0x9ec6804dd58256 0x3766044886e9baf 0x11642f1856709ad 0x37762fc8dc69bb7))))))) (q (q (q (q (q (q (w 0x28126e3c3831b8d 0xe6a6efc7df1126 0x6944304de18706 0xa9415086689bc7) (w 0x379e1c186549bcb 0x15b26f4c38315c9 0x15de2bb8deb87e2 0x13d26f6c3831b15)) (q (w 0x37c654b8def9422 0x224a6f9c6d30e1e 0x37cc3e84df58bf2 0x5d40c1817f02ee) (w 0x37ce0bd86f30faa 0x1c3a6fbc19f09f1 0x63c0c486f3114a 0x22404386d310de))) (q (q (w 0x21ba6fcc175010a 0x39c5a24dfb80b2 0x37fe092834c9bfb 0x2dc1418cb31bf5) (w 0x1bcc6df870e9bf7 0x5bc05b818f0312 0x36fe6fc817502e2 0x1f5a700cd150e1d)) (q (w 0x337c30c4e038c02 0x381e1c18ddc9c0b 0x1bca06fc0df0cc5 0x162c48a466397be) (w 0x17041528bdf8fb6 0xdf41bf86689c13 0x38362a08a6a9c17 0x6943e886611c0d)))) (q (q (q (w 0x1f642c987be9c1f 0xacc31b8e118aea 0x384e0d181d30bde 0x19a412e8c9317f1) (w 0x19841448e091c26 0x1f6a704c1a50fa2 0xbe418c8e11104e 0xe0c2f780c90c6e)) (q (w 0x19840d186d30f3a 0x141217cc1a50fa2 0x162c3ec87d70afa 0x14166a987db0b12) (w 0x34b42c881ed0fad 0x18ec709c5750fb2 0x14143348bdf1c2b 0x383c1b28e0905f2))) (q (q (w 0xbe62e0879d0706 0x381a704cdf5073d 0x1984707c79d06ca 0x15d455087d89c2f) (w 0x19843ce83830c76 0x9143e882f91c2e 0xa7470442f9834a 0x1b4c33082f90fb6)) (q (w 0xe0c0d281a30fa2 0x150446f42f98f3a 0x17045ef8e130b72 0x1f6c32f8e069543) (w 0x2f7e1b28e0b054a 0xa945a8cb510cd1 0x17ac5fc4e098542 0x1f6c32f82890c72))))) (q (q (q (q (w 0x1e741c18bdf1c12 0x484659808a97bf 0x24841dc84c50862 0x33dc10e85ed19ce) (w 0x18d44f3821b0426 0x1f542dd85b915b2 0x2b946f787d09c13 0x17e449888930cb6)) (q (w 0xe0c3ea8e090afe 0xd942e0872d0f3a 0x381c3ce4ae59c16 0x1f6c32f8e0e9bdf) (w 0x2b9617c8bdf15ca 0x48409180c70205 0x331447680431b12 0x15d41dc86691a5a))) (q (q (w 0x18ec2f685ef0afe 0x38263ea8d530c72 0x1f7c4a885c11229 0x18e43ed85e50bd6) (w 0x197c31c85eb1126 0x2f7c5728e090fb6 0x19841ce42f985f2 0x1efa572c3830fa2)) (q (w 0x196c4984bdf923e 0xdac2e0879d1c0e 0xbe63ce82f90e1e 0x381e387836b1c0d) (w 0xc7c1c18365072d 0xe7a704c2890f0e 0x18e42f587df0cb6 0x1e1c18f83831c12)))) (q (q (q (w 0xc7c6f04e098512 0x1f7a707c7870de6 0xd94707865b0bf2 0x14143344e178f3a) (w 0x84c69645059542 0x354c2ba83330cd2 0xbfa550c63b0faa 0x222c1c18655068a)) (q (w 0x1f7c32d85051c1e 0x385c31c85eb0bde 0x360c7048787063e 0x1e7417c86f30e5a) (w 0x14162038a1085f3 0xe7a5a8ce0b16a1 0xa245724e098cbe 0x382c2d9863a95cb))) (q (q (w 0x1f6c26082a509f6 0x21dc32d865f0fbe 0x2b961448ae5034a 0x36e2707c67d0ccd) (w 0x24926dcc2a10ef2 0xa943ed8e178b16 0x18e42f98db90cd2 0xe0c1cf88930642)) (q (w 0x19841b282890f0e 0x18b43e884e10fa2 0x27a433444e18fba 0x164c3ed87d9054a) (w 0x379a6dccdb90b1a 0x248270cc7dd0c5a 0x13ec33486390bea 0x1f6c26082a1054a)))))) (q (q (q (q (q (w 0x386432d865f0fbe 0x6943df888b1b72 0x1cb43ea836509c2 0x16343df44e195ca) (w 0x18d47058e130fb6 0x151c2dc4ae58c72 0x19a26dcce0b0c66 0x17cc6dc8d531c2a)) (q (w 0x38562fd87d69c27 0x384c3ed4e1b8b16 0xe6c4498ae51c36 0x2b96321879d0706) (w 0x224c1cf859f0c2d 0x1f5c2fd86430fbe 0xe0c70887db0b16 0x18e431d85e50f3a))) (q (q (w 0x18a22cfcae506ca 0x1304708c3370a8e 0x197c3e887df0fb6 0x384e70c86610cb6) (w 0x384e7098e0b0c71 0x17cc2f88db91541 0x197c3e887df0fb6 0x384c70c86610cb6)) (q (w 0x2a863ce84e11116 0xbe43ce84e10b3e 0xaf43168daa89c3 0x167e1b587870fba) (w 0x1384387836b1a29 0xaf4316872d0706 0x1e743c382f90fba 0x34563218ada89c3)))) (q (q (q (w 0x192468a8ae51c01 0xad4396879d0706 0x37bc5504ae589c2 0x9844e24d1595ca) (w 0x371c2f589e70c72 0x138468a870f0b3e 0x17e4550459f8f3a 0x167c32d87df15ca)) (q (w 0xe0c2cf86411c02 0x138415a872d0f3a 0x18fc0d18cf08b3f 0x74c175815b02be) (w 0xb4c00580bd0166 0x175c31c40b385b2 0xd941b5870f0166 0x2ce3ce84e10b3e))) (q (q (w 0xad415e82f90fb9 0xbfa169c7870f3a 0x1cb46c1831f0706 0xb4c05986f30f0e) (w 0xa8c5a840b38f3a 0x32c427d42d3853e 0x1cb46f980b285b3 0x30fc02b886e8167)) (q (w 0x65c6078c41144e 0x5bc073887085f3 0xbe405944e182da 0x1e741c186630b3f) (w 0x253458148718f0e 0x1f443ef87db0336 0x1f54330865b0cbe 0x3246ff815a938b))))) (q (q (q (q (w 0x1bcc18f83989543 0x19a431682bd1542 0xa7c15187dd1c16 0x27141c1828905a6) (w 0xb4e0ba8dbf0da6 0x2146fe8c3f1b79 0x21c40ba8dbf0da6 0x5ba550c0b3138a)) (q (w 0x1f444288ae59bf6 0x5d455086f30326 0xb4c6df86d3010a 0x1e1c05989c510e2) (w 0xe0c4a342d38f3a 0x21c6379831f138a 0x38140cd8bad09e9 0x17942f585ed0fbe))) (q (q (w 0x179448c4aa18c72 0x18643ed87d916a3 0x260a5d6c58d0b26 0x2eb43df4cf183b6) (w 0x1bcc18f87df19be 0x34562fd88de975b 0x27142cf819b175a 0x5c26d5c7870166)) (q (w 0x2cc43ec4ae595ca 0x164c4e884f50fb6 0x1efc68a8bad0b1a 0x27142cf87d51b56) (w 0x362a5d6c7870166 0x362e31683830336 0x5b40b881291bb1 0x4a4057815a9b57)))) (q (q (q (w 0x224043886f1b56 0x1f745d68d8b15ca 0x1bcc18f88711542 0x2cc4e287870b3e) (w 0x167e3ce82d306ca 0x26c0b0c46f02c1 0x26e27a84f71962 0x13dc658846d0c71)) (q (w 0x1bcc0c987d109ea 0x5d46df86d305f2 0x1f5416983650b3e 0x2fbc36942d38166) (w 0x1f443308289033a 0x1c3c3ce80b3033e 0xe0c47c42f985a6 0x1e741698c148b3f))) (q (q (w 0x32bc3ef48718512 0x21c4330865b0fa2 0x12e465842f985f2 0x1f44438c4f509ee) (w 0x36fc0c686d311f3 0x2cc3ea82f902ea 0x27b217cc2d30e1e 0x5b40b784d10042)) (q (w 0x6141cb49c5824a 0xa2417c86f3063e 0x1c3c1b587870706 0xe0217cc79d05a6) (w 0xb4c70349ed93d2 0x34544494aa18f3a 0xb4c387836b1bc2 0x1f7431686550f3a)))))))))) (q (q (q (q (w 0xe0c0cf82451542 0x7f25d6c79d0166 0x34b46c48381039e 0x2eb43314c1584c2) (w 0x1c3c1b587870706 0x1382331c79d05a6 0xd32270cc3f1bfe 0x18b415e84e1138a)) (q (w 0x1e1c3318aa10fba 0xb4c387836b0166 0x18742dc44e18f3a 0x246460a46638c66) (w 0x198e2fd86630c6a 0xeaa4e2c5eb0c71 0x198c31c85f10c3e 0x197c3e887df0fb6))) (q (q (w 0xb4c3ea86610cb6 0x23e437942f985f2 0x36fc0c2818d0da6 0x1f5417c84e102ea) (w 0x2ce169870f0166 0x1f72169c58d0b51 0x17e43ee42f98c5a 0x166449244e18c5a)) (q (w 0x13da331c60f0ee2 0x2a860d088f98872 0xa4414787db0da6 0x30561c182fc975b) (w 0x2452657c9830fb9 0x9a44c14d15857a 0xd2e1c1834a9307 0x148206fc0d901bd)))) (q (q (w 0x36843eb45218a02 0x36863308de89b17 0x36ae2cc86611bcd 0x4bc56c89f11831) (w 0x6343ed870f0aea 0xe641cd82890522 0x1f746dcc6610faa 0x36ac317862d0fb2)) (q (w 0xe0c4498da10e5a 0x37b26d0c7d1048a 0x36ae2cc87d10cc2 0x1dc43ce8da109c2) (w 0x4e18166 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,67959012582317134502898406325194252306),(11,10847144907794660253719),(23,10603716638),(32,954875282531164297),(36,6044430440735662447284741625708582),(39,6494024117452704669832),(77,68917073599641079719895185),(89,963872587053916246),(95,1654931),(98,842269899086971035),(111,117570471175457090184601610),(131,711625371812421662),(132,4464503913093844484121),(135,12416393279),(136,95663820357678),(137,38689795687284131098124336),(176,8006846298075407032460),(217,80273610948643),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,14905419600110310195234),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,194620672491619),(241,2089335797133173826439968242941962),(242,10847144907794660253702),(243,10847144912192706764806),(252,1035927981531660455),(253,1035923583082487942),(254,1035927981128999046),(255,1035927981531652230),(259,1121528809910419486),(273,2170465435547780508135207559380998),(275,14429667475),(276,10994736881380184383498),(278,8892118868581690892434),(286,8707921672960638042284),(287,1053944579064430763),(288,1053937981860438154),(289,1053944578930204810),(290,1835103),(303,61661120465599488792330378),(344,8375664084311025746090),(352,37178785752499914044407826),(360,837769598330101906),(361,4722875449006535335984),(362,1089971177462849682),(363,1089973376486105234),(364,8412728726289198088337),(367,6973711521513819275408),(370,102816753819818),(380,1089988765822926907),(390,102816485359770),(409,8892375604000980631728),(413,136351858475160),(414,1049399193229869126),(421,549472143847866410),(422,549472143847866394),(423,549472143847800858),(453,16712040629),(469,1085492869623120084),(498,134704738697353),(503,1486246156249423882),(511,269902968788200383292715319340),(514,111611974123661),(517,1067447680156934282),(544,131956429430928),(545,1008923428546740368),(549,1522279351851835410),(571,8892357580805304320145),(578,14430060743),(595,1121521666105204940),(605,1121528812930728141),(609,129207783759947),(622,436896997308817433),(624,67707741942652374633594940),(626,316945898764115567901080281113),(640,194621209395299),(641,16242262243),(642,8744783635362990399641),(643,15705358563),(644,1859799),(645,136355885244595),(646,130307833077937),(650,124806650757288),(656,106994141388997727846457382),(667,2271889873848535090615370251567138),(668,2434149150677748454006948261855266),(669,2434166482744992868098160277864488),(678,1117024664621465800),(679,1117024664621465768),(680,1080992019110232232),(681,1117020816129196200),(688,7489927593561005318186),(697,1058442681200525451),(699,132506923409578),(700,9150670557278186635437),(707,1080994218401956012),(719,517946946456313882),(726,149741855744630792542147543385095925186626),(742,9187559541276088565960),(743,73147907842651545548800050),(744,1121526064889823432),(745,1103515515208163498),(755,1675403390463148084),(756,9150675060877680083144),(763,1117027414004367540),(778,16376242379),(785,14094393501),(786,1121528814138761424),(792,1751967882663510074),(817,1121513966637277270),(818,806178421851078678),(819,14315123789751604543522),(820,963869287847886934),(821,14942159955973048975366),(822,15089733908562725388294),(823,123617129618052972596756514),(824,1080987620124303504),(825,14794739135668052885538),(826,269902968788123804504984715298),(827,14499591248083033849922),(828,1801507478564585530),(829,133605092581515),(830,3186983),(832,3186987),(833,14315123807345938333762),(834,11695686131284848214050),(835,80273610948675),(836,2028448957264014187361744988487686),(837,1819521877074067514),(838,1058448728514674830),(839,1837536275583549498),(840,14942313105852063088706),(841,15052993570294320398402),(842,6862904952982118383674),(846,80273610948709),(847,3187043),(849,720663361621205127),(851,6752296548333794738314),(852,33249260347934903160397866),(854,711649014735487006),(855,3219829),(856,9150593984535890436142),(857,136905439740106),(858,1035908187906162790),(859,1089951383434608754),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(863,1053922586415644778),(867,508960089509019662),(883,684627416971264024),(898,4722803380417313628177),(899,132506923507913),(912,396364600662482975),(913,9187582063122516287704),(927,136904298914000),(929,819735405792378934),(931,8633918497494601515146),(932,20106601897586841678289148997976522786),(934,614090803521065516708879917104),(936,10738720915),(937,508958988453543953),(938,391843957598208031),(940,4722911482203211276337),(942,1026919683100868776),(944,1013427025824710702),(946,9150422813659485626426),(947,7896026202252887867535),(949,1121529363827425484),(954,824246703410585742),(956,15772000413),(1008,1008905284121591904),(1015,1035926881885814886),(1034,1639370194860736556),(1035,95667176218673),(1036,508960089509019718),(1037,15435964527),(1038,1026940026280878283),(1039,131956831797359),(1040,4722645736836022140945),(1041,4058747620858488348719),(1042,9150621011627119288416),(1043,4722875423716156899345),(1044,1026940026482163865),(1045,12215238719),(1046,4722911452512638992409),(1047,4722803380417380745247),(1048,53332220182559),(1049,4722915984153504366654),(1050,66524144877606),(1051,752161617890566242),(1052,1094478076094898346),(1053,4722875423716157022240),(1054,1080949679992578107),(1055,12483739711),(1056,131956831281259),(1057,481917598943272974),(1058,123155906691105),(1059,12483674175),(1060,819742553758187574),(1061,316949224232560298457716695088),(1062,2454451369739769748374696164196384),(1063,1094477525801844870),(1064,1013406134097330321),(1065,968374535870169230),(1066,4169459590705384341542),(1067,4464621033075656671270),(1068,4722911480553876947000),(1069,8892375605098747134086),(1070,16375980203),(1071,132506923630800),(1072,125359426371738),(1073,132506923581642),(1074,576493740873744415),(1075,102816283861146),(1076,1013428124329910414),(1077,968361891486449817),(1078,5903674260600472125494),(1079,963850593868234838),(1080,1026944420837269649),(1081,55011991514685236757053486),(1082,55314591967526261657600136),(1083,576493741612072992),(1084,123155906568222),(1085,4722803382616404000799),(1086,86322065752122),(1087,123157785616442),(1088,1008886590141939808),(1089,837749804301860922),(1090,6862904954082770862138),(1091,34156212967058508525740046),(1092,6530723924975274524752),(1093,14362591327),(1094,1117027414004408500),(1095,229),(1096,1013429227398774944),(1097,1117010367546572857),(1098,9150593984536427307062),(1099,16309199050),(1100,1117015865104793657),(1101,64684431147823790921138262),(1102,1876156),(1103,131951999442974),(1104,10336002195),(1105,788217906391629963),(1106,720663362091032723),(1107,842261101920067731),(1108,2040035),(1109,102815008735374),(1110,131953073455153),(1111,1058448728581857446),(1112,788217356300238987),(1113,842269348257251467),(1114,3579064710501799034897),(1115,1062978718233223343),(1116,118208238706835),(1117,9150301218122102784120),(1118,136350046101534),(1119,136353804197974),(1120,16644833409),(1121,72539681742997902848475150),(1122,8929070911221921120426),(1123,6309335972843594014818),(1124,529886093442697592477698932750),(1125,824246703410495623),(1126,126454441304094),(1127,128653464559646),(1128,1035930179346415677),(1129,1089973374874959933),(1130,11678236735),(1131,136350046027871),(1132,576491541850488863),(1133,1053937981860438171),(1134,783706608773414958),(1135,126458199400534),(1136,80273610948686),(1137,102815008006187),(1138,116560246309013),(1139,4058499894839288782862),(1140,74962293209726508034556072),(1141,131957099716711),(1142,132505715417264),(1143,65288783422205408773849233),(1144,783709904019308590),(1145,1053965469784858720),(1146,7932816107608877383704),(1147,4722911482202070384665),(1148,132506251952273),(1149,38690090848701209583083600),(1150,716158662750707862),(1151,968361341596418201),(1152,136351858475181),(1153,846779546565034131),(1154,833263249520951440),(1155,1035929631336022183),(1156,544999333096251417),(1157,1026938926702100680),(1158,720663362091008147),(1159,65289669010057027776749704),(1160,4501523521823851372599),(1161,131949046661206),(1162,7651246166),(1163,102816753819802),(1164,16376537323),(1165,131951059410991),(1166,1103452285570973752),(1167,508960090381475872),(1168,1085492869623087313),(1169,4722875422616846721056),(1170,8053899350),(1171,133605092835482),(1172,83568655515672),(1173,1117021357562339383),(1174,16711041110),(1175,136355750281302),(1176,8053997654),(1177,7651115062),(1178,828762947891413043),(1179,968384981230633102),(1180,87421510377614),(1181,10671513742),(1182,1008893738108371040),(1183,391847256132993049),(1184,6862977020473640075402),(1185,851250702478409760),(1186,56523849801498870038331424),(1187,797207506949963808),(1188,8486322025257252348046),(1189,136349642858551),(1190,136904298897568),(1191,396364600662286361),(1192,4722911482203815600184),(1193,134156593750204),(1194,14094393503),(1195,914333540640047243),(1196,1103514963975757970),(1197,4722911482202070376473),(1198,3800457151388492054542),(1199,8053768270),(1200,132506923581610),(1201,16242229475),(1202,1053958323832209555),(1203,129207784136843),(1204,958573),(1205,8892393616199057277072),(1206,129207784038539),(1207,62129386938385),(1208,4722911452513108885536),(1209,8744333213820420489264),(1210,576525077894856736),(1211,4722645738485893562397),(1212,1103448986633388082),(1213,427874403951575069),(1214,657603620183785518),(1215,1058448728581857422),(1216,6862891409193860268064),(1217,34760712756848120325087279),(1218,1859767),(1219,118211057508499),(1220,33249260347934903160397838),(1221,16710811702),(1222,4464391319254533922841),(1223,4243030392569445408790),(1224,693617571916505186),(1225,87421241942158),(1226,14094393491),(1227,1933493),(1228,11745468558),(1229,103915594293390),(1230,96218677321870),(1231,4169401061505165950993),(1232,8633913992245169840270),(1233,1540205),(1234,892989),(1235,1085497268072218825),(1236,1044962122311188519),(1237,851250702478344224),(1238,1080963428250878096),(1239,12013748371),(1240,132505110683753),(1241,102816283967647),(1242,1062951778721824924),(1243,74962293209726508034818248),(1244,1103507267595632840),(1245,1026944424662982860),(1246,851282596235452572),(1247,123709018071197),(1248,1121521666642092236),(1249,136351858401432),(1250,16712097980),(1251,83570467921944),(1252,38690090848701209583083568),(1253,1058442130840871051),(1254,1049464071731683532),(1255,720663361889640587),(1256,9150598488137598763160),(1257,15369683039),(1258,963850593868234847),(1259,1094477526070542490),(1260,810742502202212376),(1261,15101141152),(1262,15839469781),(1263,128657222615135),(1264,117657408626704),(1265,117659421892654),(1266,131955757547615),(1267,16712098028),(1268,16175161525),(1269,1013397337668722827),(1270,8892389093356768428188),(1271,252231819058208790),(1272,15772262554),(1273,576493191117930525),(1274,67623992098848),(1275,797207506949996576),(1276,1013412731167121555),(1277,6715263390866586460175),(1278,553991138517336086),(1279,6973675491067398676618),(1280,15705194700),(1281,797232803033186448),(1282,544969643799281696),(1283,1080987620124303517),(1284,103366643826847),(1285,549501284328915006),(1286,1103510010401333336),(1287,74961702814827060580122783),(1288,1026944424662892697),(1289,72845455022300008533983257),(1290,134702725243050),(1291,594267438372170602137740836889),(1292,4464621029226963206169),(1293,436896997308620825),(1294,4722915973706533027887),(1295,576527279736946713),(1296,72544035462848368970809406),(1297,129207784546506),(1298,716156463458951310),(1299,87971601817742),(1300,508966138500882511),(1301,508936997617008665),(1302,5866758253904959512715),(1303,680091928083611711),(1304,33249039131134402605752334),(1305,33249039131134402605867025),(1306,3800452665933491224655),(1307,4908907690333666459953158031581330),(1308,38690090776634817505730592),(1309,1035925232752582790),(1310,36573806464478319221088278),(1311,16308740243),(1312,1121528814138687689),(1313,4464621029226963197977),(1314,544997684231815238),(1315,557137701925101506208675774598),(1316,1085496718383251629),(1317,614082943437090065134238744622),(1318,8892389116999087431892),(1319,851278747542053002),(1320,131947905556497),(1321,130307229155533),(1322,103366643826845),(1323,15772303565),(1324,4722645739035649351705),(1325,9150404799260976144438),(1326,544999334170386520),(1327,20106865611006487074551378498111995970),(1328,508950193568473105),(1329,4058644027621698166801),(1330,115462278439051),(1331,4169428084752130891850),(1332,4058752127208774099023),(1333,132506923630768),(1334,16309387477),(1335,136355684122836),(1336,1121528814205984976),(1337,544969643799085081),(1338,4722645736286333435929),(1339,4722915980854365380670),(1340,4722884457306241089595),(1341,436897548205604886),(1342,436900847076179997),(1343,4722803380417381130272),(1344,74962293182703809416765640),(1345,1013405584475693119),(1346,846779545692643467),(1347,4722911452513444298777),(1348,134156526633169),(1349,134156526633164),(1350,846779546229530781),(1351,720663362090991755),(1352,9187564044325960188108),(1353,64078972113837596066644108),(1354,123709018054801),(1355,123708816728209),(1356,1053937981860438159),(1357,72846488431803294082859040),(1358,810743601982406719),(1359,1062919884964823072),(1360,132506251944081),(1361,1062916036674125856),(1362,65590129388355882535035020),(1363,14094573773),(1364,72846488431799445792161824),(1365,4501528034771005661266),(1366,4722875449008145956943),(1367,8744333213820420685904),(1368,8744333213820017836111),(1369,6752292044734167334958),(1370,13758857389),(1371,14295728282),(1372,792729753094414482),(1373,4722915984152900263998),(1374,4722911480553876946969),(1375,297137346941367964621597106216),(1376,8892357580805304287377),(1377,9150670557277784318166),(1378,4722911466807229874208),(1379,1058449279075721355),(1380,16712040661),(1381,1089975025887764626),(1382,680011),(1383,4722884457307113766974),(1384,453139857702416674403895803992),(1385,15839142061),(1386,130307833028746),(1387,136355684122841),(1388,132506990485680),(1389,797207506815770656),(1390,824254950485901447),(1391,132506923581645),(1392,87971601793039),(1393,16376537293),(1394,64684025391514513000480854),(1395,14352192925980401221638),(1396,15771844747),(1397,15772115083),(1398,508960090113040416),(1399,134152969412763),(1400,73146911988722182323912850),(1401,1103448436743397464),(1402,1094490720545759386),(1403,72846451646456524242059469),(1404,833236303968960544),(1405,8929066404872709161106),(1406,599234616539820268014175207570),(1407,133055269994698),(1408,133056679297229),(1409,1085492869623087264),(1410,73148646126798443791212718),(1411,1085492869623111840),(1412,132506923475155),(1413,1121521666105114777),(1414,136355684163789),(1415,72543260834744847966658703),(1416,128656551919754),(1417,1089999767047143628),(1418,1999021),(1419,15772434637),(1420,15772115117),(1421,16376094901),(1422,16711639221),(1423,15906521293),(1424,53199119357155448965939336),(1425,134156593365165),(1426,9187573055923261432008),(1427,1117022464121471155),(1428,15089945614031377539106),(1429,132506923630673),(1430,15839109291),(1431,132506722083019),(1432,1085496718115152076),(1433,1117015867454570701),(1434,851282596369686674),(1435,1094477525197996179),(1436,115461406023859),(1437,133605831123131),(1438,14295449747),(1439,4538295406734017486879),(1440,74962330121231250302075052),(1441,430846659170219523820350717984),(1442,5903674262249538740366),(1443,824246703410593939),(1444,1121529363223486666),(1445,116009685147786),(1446,16712040665),(1447,128655075172406),(1448,16175161461),(1449,846779546028163211),(1450,134156593733841),(1451,6715331001493094449206),(1452,128657424818380),(1453,1053967671694557384),(1454,6309281903255759478798),(1455,1089988771796639923),(1456,56221765929555001138872352),(1457,14564114495),(1458,1116992766971658265),(1459,1058448728716075162),(1460,94018647244934),(1461,1058448728715903115),(1462,4722875423716425334801),(1463,4722875423716425457696),(1464,14315123789751940145186),(1465,14905419600110645796898),(1466,115462278439071),(1467,851283146058317978),(1468,102816485294234),(1469,819754099772031030),(1470,55011991501149145550733358),(1471,12550750365),(1472,119309226336310),(1473,4722911444814983847961),(1474,9150675064176684859609),(1475,126456051916854),(1476,1049465718582927530),(1477,15839223965),(1478,131953610055734),(1479,792729752825897095),(1480,133055471321290),(1481,1085463728873414798),(1482,1058449279075868826),(1483,1085496714558021774),(1484,87421443268750),(1485,8486322025257252274310),(1486,16376045747),(1487,16376045725),(1488,1085463728604979342),(1489,1013397337870123150),(1490,1013412731167154318),(1491,14564368538),(1492,1261651),(1493,614092012926716688527107997874),(1494,8301998690906501685295),(1495,4722803380417313636369),(1496,8929188018558074085518),(1497,6899902026121131114550),(1498,16308986013),(1499,842261101785809043),(1500,127008626122806),(1501,549499634189058110),(1502,4722875446807444717585),(1503,819708464468508697),(1504,846764701413171340),(1505,74962330121231250302075057),(1506,1450157),(1507,1049465169229701254),(1508,1040428282691272873),(1509,103366643761299),(1510,1085497266528559277),(1511,100063209373750),(1512,136355885244596),(1513,4243237584543737667631),(1514,8744306190573187645482),(1515,1103514961828012178),(1516,846779545021571226),(1517,9150670557827942441133),(1518,1008921229120831632),(1519,7895715423638069624864),(1520,427874403884441625),(1521,98416425255046),(1522,517972787932479526),(1523,10048938883754731715258243558865563937642545037318),(1524,8929066404873044705419),(1525,788210208669253766),(1526,968361891486351495),(1527,576493191117905937),(1528,576493191050797073),(1529,508958988453486609),(1530,968376734960574611),(1531,909794198897967146),(1532,614082943732089349876553744416),(1533,1008923974476701785),(1534,87971601694859),(1535,11031603344631304355874),(1536,508967234186854414),(1537,4058752127206894788655),(1538,6530723896934036406297),(1539,36876185380734129878220847),(1540,544988885387018265),(1541,584378730387581885042152300558),(1542,116009148244110),(1543,13557293213),(1544,824246153117778006),(1545,963870386017198219),(1546,265743168031834150),(1547,8486511180284925698087),(1548,1094500067468443802),(1549,87421510402063),(1550,4722645739035045396497),(1551,427874403951550481),(1552,788217906391654539),(1553,544987784935637017),(1554,129207784546474),(1555,4169459600052776591377),(1556,6862900443333498814522),(1557,86871082655759),(1558,1117015863091470423),(1559,544997684567400495),(1560,4169459582458443063310),(1561,396364601467789343),(1562,1085496717980590253),(1563,594280736224176493281961132046),(1564,8929251051358054056050),(1565,968361891486474387),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1569,8412526042313250930856),(1570,1053941280395296874),(1571,846779546095444141),(1572,837768498281513018),(1573,846779545692659851),(1574,846779546095444138),(1575,810742502202261534),(1576,846779546699489450),(1577,8301958174457740894356),(1578,851276548451590279),(1579,842260551761551502),(1580,815247750492995727),(1581,38689205319407381053177873),(1582,4058747620859629396006),(1583,111063292403859),(1584,8264857502583775559738),(1585,101716571013289),(1586,87421443252359),(1587,8929066404873380405418),(1588,1013397337601654926),(1589,98967590600851),(1590,1117025214175502509),(1591,129207784399021),(1592,129207784300717),(1593,788217356300238983),(1594,842269349196808334),(1595,14429929535),(1596,788217355763310608),(1597,14429921343),(1598,56524034363536646295732371),(1599,968370137823658119),(1600,968376735967305887),(1601,102816552321087),(1602,103366643761311),(1603,968383331963191431),(1604,73146948904729977818398866),(1605,52594139911488624389079174),(1606,102816485359786),(1607,73146911988722732079726738),(1608,963870387493060671),(1609,136905507045564),(1610,9187325328253854843050),(1611,819711762869313590),(1612,8486321992267675230262),(1613,6899847980176219652230),(1614,833262699832221838),(1615,126456051843135),(1616,71031291772860937777823879),(1617,1058470170803527855),(1618,123708816752781),(1619,12617982133),(1620,792729753027223687),(1621,6457072074813548388382),(1622,788223404620783751),(1623,73147907680490620063244326),(1624,1026944424327389329),(1625,96768768532615),(1626,8892141388779454971934),(1627,846779546028318867),(1628,13557276811),(1629,15771869323),(1630,4722875446807511826479),(1631,1085497268139139241),(1632,59817693976805470541566468291291635784),(1633,70729023428980979902275750),(1634,1053944579802652841),(1635,495422350444281870),(1636,8892141388778314014750),(1637,65289410570967669760229521),(1638,553996086386753568),(1639,1121528814205984944),(1640,8597223194668955984042),(1641,7490215850328657715346),(1642,136905036882101),(1643,716156463526002742),(1644,36574175502955780592230438),(1645,131955691233424),(1646,91819892498566),(1647,1117015867252736089),(1648,824239005419749462),(1649,111612175630475),(1650,8929233021562488823895),(1651,96768768655499),(1652,15101263953),(1653,9003092100537986285740),(1654,8412526040113959207050),(1655,824245599737683998),(1656,752164363649351735),(1657,8892344068353730928655),(1658,127004197142558),(1659,128104850071694),(1660,64986662710816038026526806),(1661,4722875450107926020113),(1662,846779546430816403),(1663,3800466176732373311510),(1664,6899834472126385078406),(1665,6936818041062713122950),(1666,117659958689855),(1667,1103511113872875695),(1668,6936552294596884430896),(1669,819717261098623030),(1670,1080963972637270070),(1671,129758144315435),(1672,4169432588351288246319),(1673,8412728725739174199456),(1674,459414444951658547),(1675,819684822149750799),(1676,98967590600782),(1677,1103507266723184821),(1678,846764701547470988),(1679,576490992094674969),(1680,463919145969926223),(1681,4464548966684519170080),(1682,62126165450784),(1683,1080994218401956011),(1684,837756402579759239),(1685,576527829895462943),(1686,8744810635517526139046),(1687,130305752514731),(1688,132506923434160),(1689,16175112368),(1690,824258249289425030),(1691,824246703410618515),(1692,4722875442959758254112),(1693,614061785242710218238216101920),(1694,131953677189232),(1695,824246703410593945),(1696,1008885488952279121),(1697,9150675058121249792105),(1698,1098980575740788892),(1699,564555066033151200969620537478),(1700,6789226075725204021383),(1701,1116991675178483832),(1702,8744333213820420685872),(1703,846779546229465235),(1704,70729097265498520043225259),(1705,16174776493),(1706,8412557571359201657000),(1707,68915413320611904489603206),(1708,1089950282312196177),(1709,950362888018804883),(1710,616567892894588976283856076968),(1711,9150548930945954291766),(1712,792729753094529159),(1713,1058449279075877039),(1714,13557522589),(1715,788223404419457159),(1716,1035927975088218151),(1717,391232578466561740325857394718),(1718,128658296397871),(1719,4722875446807444709393),(1720,122407429003676895716900930),(1721,842270998262898835),(1722,102266259095598),(1723,75264635327079107953885337),(1724,8670987630975357599883),(1725,3800466176182080233497),(1726,4243215040154167599151),(1727,1089933785140699151),(1728,128655343706227),(1729,963870386016215063),(1730,4501550550019692281918),(1731,9150620988537844391975),(1732,70729023428980979902242951),(1733,569517100325540282821446713391),(1734,4058639521273291726862),(1735,31133308234819161901359135),(1736,3210012722792375828511),(1737,33249260460538089728892942),(1738,33249260460538089729024031),(1739,36573806464468972835561497),(1740,720663361889624199),(1741,4722645739035582259225),(1742,1008859096243494927),(1743,355810761995763743),(1745,4722618710289448951825),(1746,1294399),(1747,10603716655),(1748,4501275802401721540637),(1749,67707741654378566631514159),(1750,15704383535),(1751,16644964481),(1752,9150688561780017922200),(1753,1085463728873529489),(1754,3800452665383265624078),(1755,529893348547263382932085473311),(1756,40380067268110072976530900183081746479),(1757,792729753027199111),(1759,7895994680899423969297),(1760,129205167055005),(1761,846779545021571229),(1762,129207784259723),(1764,8301877102517555536017),(1765,64684431138816591129526358),(1766,1013413282802032797),(1767,788217906391629969),(1768,963866537256673375),(1769,914292853273387022),(1770,720663362090967179),(1771,56523739197617068433391750),(1773,73753441172555982942978195),(1774,601703543339235547127562600480),(1775,74961296842272971862540320),(1776,576493741612138528),(1777,1026944420635951257),(1778,8892294512816187367510),(1779,576527829895462971),(1781,129758144340138),(1784,8412728695499181465745),(1785,117653515804703),(1786,1094492369409720377),(1787,1013428677374107801),(1788,7895994680903249608737),(1793,133605024907350),(1796,508940846511816736),(1798,1085496718316142761),(1799,10884029392041627942946),(1800,9187577559522083152025),(1802,136903559790678),(1803,65978281877590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1c3ce8601195d 0xe0c1348398995f 0x1e741c18caf0caa 0x198412280b30ee2) (w 0x1cb2657c7d70fa2 0x19841cd8db90306 0x18bc3ec862d0fba 0x1f4444984e1195e)) (q (w 0x1e741c180b30ee2 0x36861c18398995f 0x13862708e15195d 0xe0c32a859b0f7d) (w 0x198412280b30ee2 0x2452657c79d0fa2 0x15c42ba87db185e 0x18bc31687d90c76))) (q (q (w 0x2cc3b887df195e 0x32be3ce84e106ca 0x1f726d5cdab1c29 0x36ac31686390bd6) (w 0x1e742708365195e 0x1482270c0b30ee2 0x1cc33545218d42 0x379c3ce4caf80ee)) (q (w 0x36e62f686389b57 0x16646dec65b1bcd 0x1b4c21c8d309b8f 0xa24148828f0fb6) (w 0xe0c3ec83991bb3 0x68427b4de98cb6 0x1d3c3d88caf0e5a 0x1f6c369843912ba)))) (q (q (q (w 0xe64148828f16e6 0xadc15d8de9044a 0x196c1c1874f0fa6 0xade0f08c151b8e) (w 0x1f6c36981a71605 0x9b43ea8291051e 0xd0c3ee86390bda 0x7842cc8383057a)) (q (w 0xadc1b5870f06ca 0x345415bc1e1106a 0x1dc427087df1126 0xaee3ce87870166) (w 0xe0c15d8c071bd1 0x1dc427087df1126 0x173a1a1c79d0166 0x199c34f81d90c02))) (q (q (w 0x1d3c3e9883503ba 0xadc31c85e50fae 0x15c42b08bf683b3 0x360c39642b78c76) (w 0x165411282b68ac3 0xda41b382bb03b2 0x1e74449834306ca 0x138405987710f0e)) (q (w 0x78470141d98fbe 0x18dc27e8978856f 0x8943ec857512c2 0xd941c183510442) (w 0x13d42828ad68577 0x166c6f3434389ee 0x19521a8c7bf1116 0x1c3a1b4c3831116))))) (q (q (q (q (w 0x1f5409281271bc6 0x49c15d859f024f 0xda432f87db1b6e 0xaee3c382bd0e5a) (w 0x49c1a883950b3d 0x1f7415d831f0de6 0x1e7439686630bf2 0x138405987710f0e)) (q (w 0x10e4369412783b2 0xe5c0ba818f09ee 0x18fc2f980cc8577 0x314c20484071782) (w 0x13d44e084c1096e 0xdac387819b09ee 0x13d21a8c7d506ca 0xe562608369833e))) (q (q (w 0x1f6c1ca82bb0de5 0x2eb41c18da10cbe 0x1bca15dc3510ee2 0x49c15d831f072a) (w 0x138405987870f3a 0x19046d0412783b2 0x76631787d91bb2 0x2cc3b882b70f0d)) (q (w 0x1e74093862d0fba 0x7641a28834856f 0x1e1c3ef8893056e 0x1dc4270879d024e) (w 0x49c316892d0166 0x1b444340b38f3a 0x19dc34d84a0824f 0x94c12e856c83b3)))) (q (q (q (w 0x16f42c18a90856f 0x10c423b42bb8b76 0x1f6a15dc2bb06a3 0xaa433444779246) (w 0x32cc43744a18556 0x2cc30488de89c3 0xbc417686368a0b 0x24cc3168daa8b07)) (q (w 0x91417d879d0a0a 0x141605987d10cc2 0x269a2e7cadf0ba1 0xd94432463f886e) (w 0x186c23185e68cc7 0x14cc65e44638c2e 0x221e3ef87d70bcf 0x15e2491c3831065))) (q (q (w 0x15e611e856b04a6 0x36f24aec1a115c9 0x25e63ef879d11be 0x18ec27a819b0701) (w 0x15d463689e91662 0x18b43048978934f 0x1e7405986050fba 0x2a462a483b892f3)) (q (w 0x25e605985ff12f1 0x196c29987591391 0x222c58b89a68eb3 0x14144c286090faa) (w 0x11a450049a78166 0x18d45868a6f15cb 0x269e0598605134e 0xe044cc8dd119b5)))))) (q (q (q (q (q (w 0xbd423484d1029a 0x18d453784f309ea 0x18144d38ad70c76 0x269e4bc85050166) (w 0x26145e885791401 0x2cc3028609161a 0x11dc31d863505ea 0x269c3b8863b06ca)) (q (w 0x11de4bc86450f3a 0xc5466e8c5902e5 0x66c696838103e6 0x18e427984f50b66) (w 0x2c4c229846908ce 0x15fc2c0888b1402 0x181428284770aea 0x25722bcc0b312f2))) (q (q (w 0xa2414e86d31ba2 0x15e43ed888b1392 0x141405986090fae 0x1f7c4bc864f0c8a) (w 0x1f5a2bcc4770ae2 0x181430487dd17a6 0x2cc3ce85750fb2 0x15e43b884770ae2)) (q (w 0x30bc30487d692bb 0x11dc2b887df0166 0x15e43b8895d0fb6 0x13d223bc0b30bfe) (w 0x13dc21785799382 0x21c60d48870885f 0x1bca4aec071198d 0x1b4c25c8979831e)))) (q (q (q (w 0x1f5455084f51606 0x14146f9872d02ea 0x61438749a788ee 0x21c460886f30256) (w 0x37e4369817102de 0x1cb40ba87d51b7e 0x25e43694bad9be6 0x13d43ea842f0982)) (q (w 0x1824443442f82ea 0x5d427b84170cbe 0x1f6c0598bad0ee2 0x141423b842f134e) (w 0x2cc5d687710522 0x269c3ed84770a0a 0xade02b82b6885f 0x11de42088eb1001))) (q (q (w 0x1f32282c3210735 0x1c22420c80b0b26 0xad441a48878642 0x269e0ed866491d7) (w 0x2a125d6c28f12e1 0x105c0514a85846a 0xe8c1d3847e9783 0x2fde147886497a7)) (q (w 0x2dca1b8c68506e1 0xefc41146858636 0x30561518dba980f 0x333a629c2371acd) (w 0x29ea62cc26104b6 0x9fa657c3bd0922 0x269e11b8363134e 0x1f2a66ec59b0f81))))) (q (q (q (q (w 0x11268ac5930b12 0x108436e404587ce 0x1f1a1f3ca510da2 0x36862cd8d2d8b32) (w 0x34b632a8a1d1a59 0xa0a6d5c31f13e9 0x36f61158db7853e 0x1e4a6dfc0630771)) (q (w 0x1c926e3c78515da 0x2d943754d179a2e 0x35c3724b659296 0x1ba26e8c4751b06) (w 0x7a41424dd9870e 0x346764de38546 0x37a619b811e99db 0x35b432a4ded807a))) (q (q (w 0xde41ba87e09bdf 0x26262cc89889bf3 0x7126fdc3210ea9 0xe74193832506de) (w 0x1d720e2c2911076 0x20ea6fec2a90556 0x2d741ad483b8642 0x1f2431587cc96bb)) (q (w 0x35466a8835a9bff 0x44a61cc7fb1871 0xa3c4ae41138522 0x38061bc8d5292bb) (w 0x380e2cd858f0f95 0x381637083210d95 0x381e1ce839b051e 0x20c2666c4211999)))) (q (q (q (w 0x159456a4e0b882e 0x203a709c05d15ab 0xfd42b64e198c56 0x38761558e0c9c37) (w 0x1dca3f9c62b0fe5 0xe1c46e4e1f870e 0x2c423880ce91bb 0x239623888e48163)) (q (w 0xb84124820506e1 0x136c26c869285c3 0x388e33087d09c43 0x300a57cc36515f1) (w 0x27cc3864c03877e 0x389667a873493e7 0x2f72713c37f1aa5 0x198446c4e2995b2))) (q (q (w 0x4d46e54e2b8306 0x38b6030815c9b97 0x38be0068d550619 0x38c60a3814511c1) (w 0x2a2719c221198d 0x18b43e64e359c16 0x38e61bf8e2c9c6f 0x27a71dc0cb02b1)) (q (w 0x32408c4e3d80d2 0x3241be815a9c7f 0x198e331863a9c83 0x367a721c1e11b3d) (w 0xcbc4774e459b0e 0x1a16342839a91df 0x3632723c36b0d85 0x20ea724c3a3074a))))))) (q (q (q (q (q (q (w 0x78441a483b8cb6 0x1cea726c7351c97 0x6543614e4f8c56 0x2c7416a4e51831a) (w 0x395607486ac9ca7 0x198419084930c35 0x1a7e34f8b709caf 0x5a6075808102d1)) (q (w 0xdcc3344e598d72 0x221e443871c9cb7 0x39763c283210f9d 0x397e1bf837d1891) (w 0x28b2730c3870739 0x29e439d4a2d8256 0x2400786b894f3 0x634386400f801a))) (q (q (w 0x1996332835a9cc7 0x33b2223c4470d11 0x18bc622468984a6 0x18bc4054e659892) (w 0x1f62733cd810f56 0x1f22734c7dd0c56 0x1eb2735c79b0c5e 0x25463d287a912a2)) (q (w 0x39b61df849314f5 0x39be3d6862f1019 0x39c639b862f0e4d 0x39ce3c0862f0f21) (w 0x39d63cd807b0e4d 0x298273bc62d0e75 0xfd40e34e7987d6 0x39f60c986fc9cf7)))) (q (q (q (w 0x39fe0c181930dc9 0x3a060be81790dc5 0x3a0437281870e05 0x3e3fb800e9d03) (w 0x1cda741c3bf1005 0x127c3d64e4f9c9e 0x4b41af4e858dda 0x202431787a89d0f)) (q (w 0x3a2e1df894e9d13 0x200211ec5750479 0x2d7a746c7a50c5e 0x4e4311835d156e) (w 0x3a3e2a3821e96bf 0x3a463e684230dbd 0x15ba749c40309a5 0x8941a74e958476))) (q (q (w 0x340048d56844b 0x1eb450b87a49aaf 0x3a5e50e87ca942f 0x18ec2fb858515c9) (w 0xbe43ce4e998c72 0x264627f89909d37 0x1e7253cca790e4d 0x2ff224ac6ed092a)) (q (w 0x3e43514e9d80fa 0x285e50b86ec9d3f 0x1f3a750c13d168d 0x1b7a751c6e100e2) (w 0x98c2054d7f9afe 0x2c617b80b08817 0x374247ac0ef11e9 0xdec72f4dd185f6))))) (q (q (q (q (w 0x33e623a8cf89cbf 0x329a6dac4e31b69 0x6646ea4ca785da 0x2bde1da8af69bab) (w 0x363a05cc0b91a9d 0xe146cd4d4f89c6 0x137e26f8a389b1f 0x20824e4c6571391)) (q (w 0x165c6034821870e 0x23a669988e89473 0x19c229cc50f0a71 0x4ec63e4c0788ce) (w 0xffe28883fe98fb 0x44a6cdc1a31be1 0xe1c5d641138b36 0x26261c68988975b))) (q (q (w 0x2fda4aec59b12b9 0x5fc6d14bf782fe 0x300e2cb8c029b47 0x186241dc38d1075) (w 0x166c1374df18cb2 0x3a9e1c383989d4b 0x1d62754c38512e1 0x75415d47598b16)) (q (w 0x28762738a1c8577 0x2d7a755c38d0605 0x139c55d4b5f86f6 0x71632f81c49577) (w 0x263a6c8c38f1b21 0x196426f498f8706 0x27262c589c889bf 0x2eb2089c65f0225)))) (q (q (q (w 0x196c7544bad8cb6 0xaee15482ba9d53 0x71250ec3911439 0x15c26941c5870e) (w 0x110e1d784429d5b 0x3abe07c80f5037d 0x134422d83b31621 0x3ab47578c9a9d63)) (q (w 0x5bc0b68b470042 0x9646764eb38286 0x3ade2fb86389d6b 0x75c31c8b0d1a35) (w 0x94e12982409d73 0x1cd275dc6091009 0x19c42fb4107820e 0x1b32338c639111a))) (q (q (w 0x3afe36f8ebd8c5a 0x1bfc760c62d0dd9 0x1bec31786ec9d87 0x3b1e0388db49d8b) (w 0x13da764cdd51101 0x1e724e8c9d1087e 0x34d418b47658eca 0x15c2674d3585ce)) (q (w 0x13d2267c14102de 0x207457f416182c2 0x12e45814ecb89ee 0x105c6da4ecd89ea) (w 0x3b462128db49d9f 0x1bea5e9cbd30f61 0x22ba769c7d90932 0xb240e04ed583d2)))))) (q (q (q (q (q (w 0x3b6607883169daf 0x1ea4366899f0f3d 0x124c3cf4edb8706 0x165c3e5479d8f3a) (w 0x201a40dc81b1006 0x1eb440889239246 0x3b7e41988069dbb 0x3b8640585911009)) (q (w 0x3b8e3f185970f81 0x2722772c49314b9 0x37bc0884ee78512 0x3bae2c987c69dd3) (w 0x1c9a661ccc304fd 0x18b461c4e779cee 0x18b43d24eed9892 0x1fa2778c8051ddf))) (q (q (w 0x1ea2779c79f0c5a 0x3bde4078ef58c5a 0x20443ed84930fcd 0x3bee31687ac9df3) (w 0xbe43ce4efd9026 0xbe67798efd0926 0x3b4a3cec79d0f59 0x3bfe3b28e6f0c5e)) (q (w 0x1e7c780c62f0fc9 0x3c161158cec9e07 0x3c1e408858b100d 0x15ca784c1e919cd) (w 0x10846da457380fe 0x3c361948d249e17 0x1b9a787c6b90dce 0x8440fd4f118652)))) (q (q (q (w 0x29c0ab80a283f7 0x84605d899482af 0xd8a789c13b168d 0x4fc0b98f158626) (w 0x4278bc235010e 0xca46f84f19933e 0x3d463e83169e37 0x65463c4c7d8592)) (q (w 0x3c7e0c986e69e3b 0x5d478e816f027e 0x5d473f8f131cfe 0x3c860c986ec9e27) (w 0x1ae2791c199168d 0xbc0768c7d1166 0x5c2792c10f0712 0x3c9e0ba80ed1e3a))) (q (q (w 0x13a430583870d61 0x3ca61c3877a8d63 0xd72795c19d114d 0x4b469f4f2d9356) (w 0x6340c187190e72 0x5d44538f269e5f 0x28960428a249e63 0x2894366829d0e99)) (q (w 0x182c217474d81da 0x376279ac4931e67 0xe1c3bb8533143e 0x237409f8d3e943f) (w 0x3cde46a8f2b033a 0x3cdc36481951685 0x287e3588387143e 0x2d0e1af83791c5d))))) (q (q (q (q (w 0x1b9c7888a190d69 0x3cde04281b09433 0xd740b9816d06f6 0xb2407a8f398276) (w 0x28662748f171432 0x31f44598a251e31 0xbc50c810f01da 0x22cc4374a198712)) (q (w 0x337c08780ed18fa 0x3c5e30584e90926 0x286478ccf311e25 0x287c1c4802f1e2e) (w 0x1bb41948a169433 0x289476d4a178706 0x211c2748a1701da 0x285e50c8389005e))) (q (q (w 0xbc1c1874d1d09 0x4a4385474d8712 0x3c840c68d3f1e4e 0xbc3a68a1702ea) (w 0xe0c50c88470712 0x6c4151827c8e9b 0x5bc5a1837b061e 0x4fc0438d0306c6)) (q (w 0x1fdc07a86b9046a 0x1ae41648f38942f 0xbc7928a171166 0x1ea41c383890ef6) (w 0x1d3627483830e9a 0x1dee5a182311c5d 0x70456382311681 0xd7416482c30596)))) (q (q (q (w 0x18f250bc37b06be 0x2bac37d4a198ae2 0xca437f8a0b0c56 0x44440f86051a4a) (w 0xb247964a1f8e9a 0x4441488a1f1e1e 0x5147874a1f8e9a 0x1d340888a1f028e)) (q (w 0x2b1e1bd8dc2943f 0x6340c98e7f0dc6 0x37fa50fca1f02ea 0x134c1fa8a0b1a72) (w 0x2d0e3a68605103e 0xd7c1ae82c9037d 0x2d0c76dc9ab1c5f 0x2d0e3a681110522))) (q (q (w 0x11943484f17828e 0x10a452e81c509d6 0x1ab435d882f084e 0x1ad434e81b30d0e) (w 0x3c5c0a281430272 0x6ce3a681111686 0x39a20e2c7f30ff5 0x282c30584d307ea)) (q (w 0x124c3a6881f0c0a 0x4441488edb0366 0x51467044298e9a 0x6cc2498429028e) (w 0x34fc50b87028367 0x60c0c68175143e 0x4d438144298366 0x3b472a4465827e)))))))) (q (q (q (q (q (q (q (w 0x4ec09686ba8d3b 0x1c0c09886ac8fe7 0x60c21484650fe6 0x134a0d9c1b3031a) (w 0x18ac74b442980ba 0x203c26983f51012 0x202250bc1110c0a 0x1d3450b4a1f8c56)) (q (w 0x246c7304a178366 0x2f0453f4a5d9e56 0xe7448d87cb011e 0x7ec52e89f100ce) (w 0xcbc07483171476 0xde46768c090dfa 0xc3477c836506f6 0x182c717874706c6))) (q (q (w 0x13a450b86b90592 0x6cc3fb874d0222 0x7ee0a286b8811f 0x6cc0478a17828e) (w 0x5d47978e7c811f 0x1f22047c1b3011e 0x10843cd862f15d2 0xa445058cbd0367)) (q (w 0x38dc3cd4a3b8a66 0x28ee51d811094bb 0x3cd45a1caed0f8d 0x23c3a6881f1476) (w 0x34fc4e786c09477 0x10842f387349783 0x60c0c98bc10e56 0x28ec0ba8291032a)))) (q (q (q (w 0x3bb251dc74d0222 0x71c0e481cb0c0a 0x18b430287cc9783 0xa4465e84210f36) (w 0x4445058ce18a66 0x395622c84d09c6f 0x1ad4505862d100a 0x23c40f8e370f4a)) (q (w 0x5b251dc74d1476 0x1a7637386ad0d3a 0x38de5a38a3f1ced 0x39f63a6881f1415) (w 0x1d34088808f19c2 0x1e94468887699c3 0x23c09b829119c2 0x338651d874d0222))) (q (q (w 0x2f024f9c9f30f35 0x32f421089f30266 0x4445a182910a66 0x28ec6708e7d1e6a) (w 0x1b8a4f9c74d011e 0x1c0a5a1c12b01da 0x2d0c0b84ce1826e 0x1aea670cce100a6)) (q (w 0x1c0a73ec12f027a 0x338473e86ad0266 0x5d40c681830326 0x34f24f9ca3b13e6) (w 0x1d345108a3b8c5a 0x23e04789f30f52 0x38824f9c3291041 0x1dea510c91f1652))))) (q (q (q (q (w 0x35e42b581e90a32 0xa246734ce1846a 0x8d41af8365073a 0x33840e2877b03d2) (w 0xb2c4b1881b0caa 0x39da69ec23506c6 0x6cc2774d798c0a 0x371611c8dc48367)) (q (w 0x206c32a8f350365 0x6ce047874d1a7a 0x15ba3a6c74d0ca9 0x18147334d3d92c6) (w 0x39f46a6856c9cfb 0x2c2998ab90512 0x1d340a3805900b6 0x353604781b31036))) (q (q (w 0x4dc55c88d115b5 0x1640a38d4d0f4a 0x6ce047800b0366 0x2b6e11b82c906c5) (w 0x168627785a1073d 0xd8a3a6c81b0e99 0x35365e081c1037e 0x124c164821115a1)) (q (w 0x39a40e28ced03d2 0xd8c18683790c0a 0x2b461648adb1c5e 0x297273ec62d0f35) (w 0x124c74bc6051a72 0x2b462998ad1085e 0x18ac76dc6051009 0x3b6a78bcadb1002)))) (q (q (q (w 0x2b4478b87a50c5a 0x23c3a68d4d0c16 0x168432a4ad18366 0x124c69c8e308b43) (w 0x38c63058bc110de 0x38c40a28f351d2d 0x6ce0d98ad10e9a 0x2b460c681830e05)) (q (w 0xdec54281830d39 0x3c4c798810515a2 0x60c3954a8582ea 0x3a5e0c187349c63) (w 0x38ba34ec1930d39 0x64c3714edb86f6 0x2c793812b031a 0x3c5e0c186ac9e27))) (q (q (w 0x2f02792cad10262 0x3c7a5e0cb471146 0x2f04789813d1e4e 0x35e25e0c1751e32) (w 0x2a160058a850306 0x353476d81831c6d 0x2a165688175150a 0x353609b81331e2d)) (q (w 0x1d345e08ad1150a 0x1ae20d9c08f0366 0x3022542c141027a 0x338450f4bc186d6) (w 0xd8c1658963101e 0x28ec3d442cb846a 0x3862165c2cb143f 0x1ae456d88090c0a)))))) (q (q (q (q (q (w 0x23c3a682cb143e 0x285c50f408f8366 0x23e0d9808f0e9a 0x20443bf83871065) (w 0x204a0d9c08f100e 0x33fc3e742cb8c0a 0x1f7c06880ed19be 0xe2439e860b1166)) (q (w 0x201c2c5865509d2 0x1d360d9808f1022 0x337c3e780851a75 0x31f407a810f02e6) (w 0x13a41c4873d0c16 0x162c3a686bd0caa 0x6cc0478811100e 0x214a0d9c08f1dba))) (q (q (w 0xfd4406474d810e 0x181440984d30c56 0x214e5b7877e9067 0x2b6c406862b0595) (w 0x1934717836510a6 0x20440d988330d7a 0x395477e42cb811e 0x23c41986bd0596)) (q (w 0xe2476f41b38366 0x23c408813f0e7a 0x248c3d642cb8366 0xb2e04788110596) (w 0x162c09d8d2b0e79 0xb2c35e8811100e 0x23c76e81b3011e 0x4ec09f86bc8597)))) (q (q (q (w 0x5140a386bc9067 0x3bf20d9c1b3011e 0x23c16581b30c0a 0x34dc6ea86bc8367) (w 0x60c38e86e10e7a 0x6cc0ba818d032a 0x1fc5c9408f811e 0xb2e48b8d348367)) (q (w 0x214e56d82371935 0x248e35a85910d7d 0xee250bc0e9062d 0x283442f4a1f9502) (w 0x283669184171232 0x354a51dc2a51e11 0x8f4540c96104aa 0xa940f4827e9727))) (q (q (w 0x258412a823c9937 0x32142148e2e847b 0x2d4e5a98e2e8853 0xa1a670cae910a5) (w 0x15c02e83630622 0x124c6c54d2b89a6 0x33fa69ac1110c16 0x2546984cff81a2)) (q (w 0x3acc455808d012e 0x34ee4b0823b1d5e 0x3ab40b98cff0edd 0x33fe46a83870ee2) (w 0x362e3a382c911b9 0x1ddc6c5860b19fd 0x258c46a8d3b070e 0x34ee0e0874699ff))))) (q (q (q (q (w 0x28340478cff1dd1 0x1ac469a4a0d811e 0x2c341fb46b1941a 0x1ac46708d2b09a6) (w 0x165c3cd46b1811e 0xbac5ce4a0d8f4a 0x211c5c98dee973b 0x1ac44b1808f1aea)) (q (w 0x22c645883f699c3 0x2ec18a8ce31105 0x22c62698b0d1162 0x338e48c89e917a1) (w 0xe0c6d284d11162 0x1954358808f19c2 0xf5c1ed811e8d63 0x16442cb87c887af))) (q (q (w 0xf6c775880087b7 0x23c2688ce307b7 0x1bfa358c6050d62 0x39a2458c6fb0c56) (w 0x2002670c4930c16 0x39a2400c8050c56 0x37fc3058445146a 0x1ac4268880119c2)) (q (w 0x1ac6268808f19c6 0x28d60e481c71cc9 0x3692358c6050d61 0x6fa34ac3830d2a) (w 0x2b3a670c96112ce 0x1adc35f89231b4a 0x50c0a2814719c2 0x248e04789630d62)))) (q (q (q (w 0x1a560a086950ca9 0x1ac434a8da50ca9 0x1a561ed89231cce 0xe02567c2ed0701) (w 0x6fc4f4863b0266 0x25845c9896717b6 0x258c49186950aea 0x220a34ac6b1011e)) (q (w 0x1a52358c6bf0c5e 0x64c36046958c0a 0x3b44e78923832a 0x2d1c0b6869d02ea) (w 0x1fca34ec17502c6 0x2d0a3f9c13f031a 0x14c0b8818d0326 0x4d47924b4382ea))) (q (q (w 0x63435d4bdb95a2 0x1a745a1812f19c3 0x134234ec1751d42 0x17c71d860b08b6) (w 0x3c5c56881751cfe 0x1a54274869d108a 0x29e60c18a789687 0x1a74568800b1db5)) (q (w 0x2e4c4c8873699c7 0x2d0c67181830e76 0x3a5c2cc808f12c6 0x1a5434e88d50222) (w 0x1a745688d4d0c0a 0x3b6c56848d58d2a 0x2d0e0c187329323 0x38ec052803f1581))))))) (q (q (q (q (q (q (w 0x6cc02f807f009e 0x2d0c4c8804f854e 0x39fc274884515a2 0x1a540ba88d50d3a) (w 0x369453c41b3811e 0x233434a869d0366 0x6ce34a869d0306 0x6cc22c82cd0185)) (q (w 0x13c78b80e9018e 0x39fc46a8175011e 0x2d0c56884e9108a 0x2b446a686950d3a) (w 0x111a027c6950d3a 0xfac6c640c38892 0x6ce58a8d4481d3 0xb3612281a11d3d))) (q (q (w 0x111e00380051d61 0x138c3868c1f0f35 0x301c22d4449885e 0x1a763228bf08d2b) (w 0x224142828917dd 0x1c3434e89e303e6 0x191421784e30f36 0x1a7609782cd13c2)) (q (w 0x1c34378836b14e5 0x10bc27187cf0f36 0x5b40ba819f0336 0x17fc12286530d3a) (w 0x27cc378469d81f2 0x264632284e30f9e 0x26443ef89f31251 0x2240ba819f13c6)))) (q (q (q (w 0x278434e88ab1d66 0x17fc17d82450c8a 0xc5a166c2cd01f2 0xb34445469d85da) (w 0x1ccc27387c4859b 0x1ce478686e49323 0x1cd427387c693e7 0x2b060bd86f094f3)) (q (w 0x2d0e39c84e70f95 0xa1414382151e09 0xb3630582cc983f 0x2382671c57b0c69) (w 0x1b3267fc6ad09ce 0x34ae1cd87531c8e 0x34d60a282c90e8d 0x134a6a2c9591515))) (q (q (w 0x98474c4d4d828e 0x1134537858703a6 0xfcc2664d759402 0x37be305888a9b17) (w 0x18e270cc4ff1489 0x2b5c0e98261111a 0x223609e8b3c84c3 0x2cf61d9840315fd)) (q (w 0x2fc269814113a9 0x138c61186f09c6f 0x2784429829d085e 0x24ec0ba81a1011a) (w 0xfd44ea813d1d42 0x98459e8a110b0e 0x38dc4f2888f15ae 0xb343028def048a))))) (q (q (q (q (w 0xa744b98a6e84c3 0x105c0d089e119b6 0x191413084f309ea 0x37bc12289e50c9e) (w 0x138c3e742618c0a 0x17fc1308c238fbe 0x1a5412242618c16 0x37be1b28e608d2b)) (q (w 0x34ae32986451a55 0x38ee25284ab143d 0x16da723c289198d 0x2c4a28bc5170a32) (w 0x2c345988a0108ce 0x274c13085ff0c0a 0x275274cc24509e6 0x13c42338ea1099e))) (q (q (w 0x133e122888b059a 0xd941438c1d13c5 0x5040b98ab7062a 0x38dc4ea805700ba) (w 0x27843298645111a 0x133c27a81750872 0xb344e98e991242 0x986445824504c2)) (q (w 0x982166c3f31a99 0x115c4ca42618c16 0x1e6c2738726862b 0x139e6c58a00899f) (w 0x2804278c3f50999 0x26ec2038ad69b17 0x3a6627a8e37895a 0x35d2553caa71401)))) (q (q (q (w 0x35d61228a6f14a6 0x26ec56b8481163d 0x35d2759c5fd048a 0x2a9c2268d759242) (w 0x26441228eb309e6 0x295a76ec88b0bfa 0x122276fc9bb0902 0x222c1e48cff016e)) (q (w 0xd5c0a68d2899ff 0x15d44b08cff0c76 0xe0267fc2450866 0x18ec50385f504aa) (w 0x15c4537856b0c6a 0x193c32283410b4a 0x3ba612284f3082e 0x3bae2b583570c75))) (q (q (w 0x3ba426785a50ae2 0x362c67f8b430a66 0x29e4327864509a2 0x2c5c27a84f3082e) (w 0x235c12289911dbe 0x222c28486070bfa 0x15c447d44cf9dba 0x11344908a6f1686)) (q (w 0x3b7c2798417099e 0x181c46b8a791dba 0x191444589910bfa 0x133e30182450c9e) (w 0x222a2b0cdd10ac1 0x25ec3d444cf899e 0x133c0cd81750e32 0x2f62327cd2b048a)))))) (q (q (q (q (q (w 0x624360488b8286 0x1a8e07d86a291af 0x17a44dd845514ad 0x3aca47dc4a5111e) (w 0x12043018a01076a 0x9124bdc24511f6 0x25ee4bd899189e6 0x280253cc0ef1449)) (q (w 0x133a5a1c3b308a2 0x283e122897b141e 0x13445b281430891 0x67c0d0845113c2) (w 0x98427b8a0f0336 0x11264bd8245099e 0x2d625eccbe10f35 0x9142798a0f0766))) (q (q (w 0x2cc2718980941f 0x66c268814316ca 0x13dc508846702ea 0x133c130824509e6) (w 0x283c58083b913a6 0x11264bd89d30892 0x25ee0c2818f0d85 0x1bf246bc8d70dc5)) (q (w 0x5ca4c0c6dd031e 0x67c27b4a0f9826 0x33fe0ba8d2497c3 0x2642695c1750ea5) (w 0x374612284490956 0x2782574c14115d1 0x67c5b281a11a56 0x34ae1308245099e)))) (q (q (q (w 0x1c323a9c75313c9 0x232759c70f09c6 0x18e276ec0c116ce 0x191450085d51286) (w 0x279276fc3ad0ca6 0xeb476f8d2b1662 0x67c5b281750762 0x3b7e1228261099e)) (q (w 0x2b5c58985750ea5 0x5d41d783ad1dbe 0x67c5b281a113c2 0x26441228261099e) (w 0x1f323a9cdd10892 0x2cda4c8c7dd09c6 0x1d4c4ed4b379bb6 0x5ca224c449048a))) (q (q (w 0x2d941cf475397c6 0x1e1c27187849ba3 0x138c3794ddb84c2 0x17e42244edf8de2) (w 0x1b2c4b787929dd3 0x138c5ec4f058f0a 0x2f666ed82610166 0x134422d80c11289)) (q (w 0x12dc18f8bd90286 0x13cc7598ddb1dbe 0x112432986450e7e 0x133c0cf819b02ea) (w 0x91427b8ee9048a 0x191625784f48893 0x133c12284af06d1 0x4ec09f86b88ca7))))) (q (q (q (q (w 0x251611a8b9a8e7f 0x3ba66428acb06c5 0x11542268e371ae9 0x1124122888f154e) (w 0x1fdc1dc4d758bfa 0x3c4e02b81729e13 0x134c16a895713a9 0x2f640a18375088e)) (q (w 0x66c0cf8eb31dbe 0x119c4ac84f50c72 0x24845a18aa7111a 0x11242678261048a) (w 0x27824abcd7513a6 0x68476f894b17e6 0x27946ed84cf033e 0x255e6ba824512ae))) (q (q (w 0x1e6c4f183650449 0x101c2718c3f0c76 0x5041dc80b313aa 0x13240928143027a) (w 0x276c27a886108ce 0x277c4e98aa712ae 0x133c13082450c96 0x3c4a112cd750892)) (q (w 0x134c20083f71826 0x50c6ba844904c2 0xc64314464b899e 0x66c5ec8eb292af) (w 0x35d476f8245099e 0x275620389e693a7 0x13d426589c11692 0x112455389d310c2)))) (q (q (q (w 0x192c1228225111e 0x133c1228225072a 0x33605a80cc844b 0x5ba1cac13f13d5) (w 0x1122325c96712da 0x24824e9c2451d32 0x223c22489190bda 0x34aa4efc245044a)) (q (w 0x180c4ef89e50bf2 0x18e459a85e293c3 0x17b422888970ac6 0x4f42fc84c914da) (w 0x276c27a88610286 0x133c130860313c2 0x225e1228225111e 0x2e4c31d8c6d0701))) (q (q (w 0x278611289e90aea 0x27840d081750c9d 0x181c12284cf0336 0x9842fe8b650a12) (w 0x193e44b888f13a6 0x115c53785651dd1 0x50c26984d1089a 0x133c13085fd0c9e)) (q (w 0x1a52327c897044a 0x1a5611289591232 0x1a540038edd1275 0x2f640a18aeb09a2) (w 0x133c0cd81a11d66 0x1e6a34ac245044a 0xc8c27180d7131e 0x27040a18c230166))))))))) (q (q (q (q (q (q (q (q (w 0x2c0434a84f510c2 0x193c6ed8edf1322 0x89444784cf04c2 0x288a130c897048a) (w 0x224440e8ce30bb2 0x276c27a8cdb087e 0x277c44b819f10e2 0x8944478449099e)) (q (w 0x2c044e04449848a 0x67c329834309ea 0x133c447844904c2 0x235a112c225048a) (w 0x614385424592f6 0x89432a42618dda 0x34542c688088893 0x5fc0bb86c2899f))) (q (q (w 0x193e18f88d889c7 0x69c37686cd053a 0x1f02329c175034a 0x60c3f246559c62) (w 0x1f040ca86d08d2b 0x235e0ca86da912f 0x1cda276c22509d9 0x5ec37149918d2a)) (q (w 0x277e0c986fa93a7 0x1f92275c22509d5 0x89462d48d791ae 0x1bd40c786d493c3) (w 0x64c44049239246 0x27961128de693c7 0x2a9e68a84cf0f91 0x274a59acdd50d7d)))) (q (q (q (w 0x1c400849d382ee 0x10d40d484f89693 0x1cac0bf86d097b3 0x308e32d87ce97e7) (w 0x1cba4efc9df0fc9 0x316e568871102ee 0x34563e085930fc9 0x3782695c57515b1)) (q (w 0x108439c4d7586d6 0xe543604ddb8e56 0x37860c281890dce 0x1aec23289eb12f5) (w 0x11960b18de10dc6 0x25ee37281850e05 0x3ec0b880810489 0x25ea232cbf508ca))) (q (q (w 0xe1c5b7497b93a6 0x1b640f086ca93a7 0x28ce1128a329bc3 0x31225c7c1f7171d) (w 0x1d1a6f3c2a90556 0x1841204e31909e 0xa946dd4e9980be 0x23fe09688fe9b77)) (q (w 0x1b9a759cb651d4d 0x30ac6634edd9baa 0x3ba619b81229dbf 0x6fa519ca330d99) (w 0x3c661b18f13846a 0xe6c14483651899 0x34b61128d2c9e3f 0x3c9640181e10f25))))) (q (q (q (q (w 0x23620c0c18113c1 0xb0430b49e1853a 0x36161128d848583 0x3c9e38181890d89) (w 0x1f0278fcf1f073d 0x6343f34e639cc6 0x60c39e4f2d8e32 0x60c3924f2f8fd6)) (q (w 0x309c3654f318f12 0x3cd63928793184f 0x5ca79cc5750c75 0x3c9a79bc16d1e6e) (w 0x164c40644e389c6 0x89423c4f278f9e 0x13be11284ee88f3 0x11fa23ec22508f9))) (q (q (w 0x89423d447f844a 0x2136112884c88f7 0x104a208c2250821 0x8942074413844a) (w 0x10561128414881f 0x267a461c2251185 0x89400a499f844a 0x16b611285ac802b)) (q (w 0x30da088c2250221 0x8946914c37844a 0x29f61128a7c9a47 0x2eea53bc22514ed) (w 0x8945054bbb844a 0x28c61128a309417 0x23525e9c22517a5 0x89402748d5844a)))) (q (q (q (w 0x23e112808e809f 0xa1a112c2250b41 0xb2418781c10042 0x3cee0108adc8b43) (w 0x270279ec4031699 0x1fec2798f3f8976 0xefc2fd88049e83 0x1fec4a689209e87)) (q (w 0x20146da8930929b 0x66c39d806f0bf6 0x105c3e6860f129a 0x4424a6c4390dbe) (w 0x36d40348071183e 0xbb461c8381041e 0x18e42d785810c52 0x183c32389310c6a))) (q (q (w 0x201420b87cd0ff6 0x10e436f85f10bf6 0x25343fd8921096e 0x36d4402494d9e82) (w 0x360c2b087249e83 0x360e06b847a8ac3 0x11ea7a2c0d708f9 0x78449f4f47888a)) (q (w 0x3d26222847e927f 0x103a7a5c5f91299 0x6c1f44f4d87d6 0x1d543954f4f804a) (w 0x1e3a7a8c7bf0f0a 0x3d4e3eb87350eaa 0x13347aac3eb0821 0xa0c01181fc9eaf)))))) (q (q (q (q (q (w 0x3d6e1df8f449eb3 0x1e3c3d282bd1ea5 0x3d7e0348db49ebb 0x5627b0ca250221) (w 0xa744324f6380be 0x3d9e1b289d29ecb 0x18ea7b4cd250ef9 0x2fbc38d4f6b880e)) (q (w 0x3dbe30487949edb 0x1b7a7b8c1ad013d 0x34e44074f73853a 0x2f362c08bcc9eeb) (w 0x3dde3e68d7f1d49 0x3de6096819902d9 0x1ada29cc20b0a71 0x28b4632816d0252))) (q (q (w 0x20403e86b6945b 0x65451686de9ef7 0x64c37f818d0e36 0x28b60ba81830e76) (w 0x3df673383f5181d 0x39c0758dd50d6d 0x1bfc38d86df145a 0x64c0c681950e76)) (q (w 0x39c35b4a2d8306 0x166c2244f7f81d6 0x9bc1f58d0e9f03 0x1b7c1498d7f0822) (w 0x1122149c7cd0b1a 0x2daa687c7cd0b1a 0x4540544b6b827e 0x21c208ac06302b2)))) (q (q (q (w 0x3e0e51687e90ff6 0x5fc39d84091549 0x3e0c36f81890e36 0x5d427a87fb1422) (w 0x5d427b8a2d0fd2 0x202a552ca2d0fd2 0x203c6bf88430526 0x105c508842d080e)) (q (w 0x1fa43fd84f709ea 0x4b43d58383145a 0x1adc61f877d051e 0x1c6c55281290256) (w 0x5fc39d81750312 0x1df2149cf830dbe 0xe0c1c387ab1b92 0x2dc65986b69087))) (q (q (w 0x1fa40ba88511b9e 0x1b7c0bd873b145a 0xa2414986ff031e 0xa44550880e954b) (w 0x5ec39d8aa50efa 0x63c36f8a2d0fd2 0x2862552c2930dfe 0xca41cc85a906ca)) (q (w 0x270432f858f1026 0x203c20b8cb108da 0x1fec55084f709ea 0x5ec39d884302ea) (w 0x1b7c51687e9152e 0x1bfc0c2871b031e 0xdf404d4a198526 0x32cc4a082a31872))))) (q (q (q (q (w 0x373c05b86b7004e 0x44404288511b92 0x5d43fd8aa51432 0x1b7c0c2871b1086) (w 0x1bfc0bd873b031e 0x26e51687e90526 0x26c02f812b02b1 0x13d427b8cb108de)) (q (w 0x61439d86df0e36 0xa4c37f817b031e 0x1fec0ba8a2d0fd2 0x204c1b28a868137) (w 0x12e425b86390dfe 0xa4e236864d0c82 0xa4c421caed0fd1 0x399c48c880f0f9a))) (q (q (w 0x11b4245809b0c46 0x664032429388ce 0x267c2ba880e9433 0x66436f863b0136) (w 0xdec6e68dc30fd2 0x320422d4aa58916 0x2dfc1ae82410182 0xa4c552837b09a2)) (q (w 0x96431d4aa5825a 0x4b4552837706be 0x57c50c815a954b 0x1fec05a8a369433) (w 0x1fa46048812946f 0x20a44dd84a70dfe 0x210a6e1c64d0ff6 0x1f34598880f137e)))) (q (q (q (w 0x399c60783f1103a 0x122c04d87fb154a 0x2cc47ba48438526 0x1fec73383f10f9a) (w 0x2a96320848b0136 0x188c09c8d5b08b5 0xa4c5528d5b86f6 0x139437f4aa58fd2)) (q (w 0x284c79f88129b9b 0x1bc2088d59101e 0x193424587fb0f9a 0x23da79fc6df0c92) (w 0xca4326864112ea 0x69479f86fe92eb 0x26c55284f7034e 0x20741f588430e76))) (q (q (w 0x2b12421c2930ff6 0xca4552c64d0c82 0x1bfc409848b0136 0x1fec56b84031052) (w 0xfc47334ac59086 0x129c201863b06f6 0x129e42187fb158a 0x9c41cf82e10739)) (q (w 0x1904148807b04de 0x2e42170c6490c9a 0x28da149c293094e 0x1740af836105d2) (w 0x188c6b2846700a2 0x399c09a837b059a 0x282a149c2931976 0x181c1e444a7870e))))))) (q (q (q (q (q (q (w 0x288c1dc48438912 0x282e3fd84cd089a 0x370c511c4f30fd1 0x17c44db4a379032) (w 0x28dc40789190aea 0xee41f5840f082e 0x399c4b18a0b07e2 0x192446986070ff6)) (q (w 0x18d2505c7cd0776 0xa8c2b28c390bea 0x1b7c3be8285050e 0x94015806f00f6) (w 0x4cc39d86b71b1a 0xeec3248779025e 0x362c3e684d1099a 0x1fec1dc844d1cce))) (q (q (w 0x3a607484cc946f 0x1df2562c07b1b19 0xfac3468d8d00f6 0x50c2668a010e76) (w 0x28dc5054b918c92 0xeec5c884cd07d6 0x282e1e4802b004a 0x288e20b84211445)) (q (w 0x16a42b889ab0c79 0x26c23384691446 0x190432686490522 0x155c605880a946f) (w 0x28742b8839107d6 0x2e462c684110b52 0x28b63e68a2d15d9 0xca41cc4c0b8916)))) (q (q (q (w 0x18e440986ff06ca 0x302c3f484b70972 0x11b41c3865f0522 0x203c48c8b589817) (w 0x2d661d9846d1816 0x1a0a605ca1109f5 0x127c49846838c62 0x3cfe2fd88129b87)) (q (w 0x3dd630387dd0926 0x129a7c1c6070fb9 0x163c09344a78b1e 0x3232093c1631b4e) (w 0x369e3fd8c391aaa 0x10527c2c0d108f9 0x105c2074f8780d2 0x3e2e0a184d29f13))) (q (q (w 0x35ca768c06f1da1 0x3ab41434d738592 0x10942094f8d828e 0x9fc15b82869f1f) (w 0xade11a830f1aaa 0x32184c30906c5 0x3e4611a899d18ea 0xd8c1648ead0381)) (q (w 0x10a60a1842904aa 0xc5a7c9c3eb0829 0x7cc6804837906e 0x3e5620b8d229a03) (w 0x3e5e21b84310ba1 0x287a7ccc2bd0ea9 0xecc2168af70a82 0x2a445264af7875a))))) (q (q (q (q (w 0x3e6e103873c9523 0x19a27cec2a50221 0x13327cfc42f163a 0x246a34fa19e9a) (w 0x2e5e5cb8d47801a 0x1f9a7d1c6610fc1 0x1e227d2c6610cbe 0x19843f187e91afa)) (q (w 0x7547d14d7d8222 0x1eb27d3c1d703a2 0x196c4094fa98cb6 0x3eb633087e29f57) (w 0x1f927d7c65f101d 0x3d6413f4fb18cc2 0x3ece33087e89eb3 0x15aa7dac6610f11))) (q (q (w 0xaf43d44fb79152 0x21fc6628d7c9f73 0x3e9243fc3190c8e 0x203225ecdaf097a) (w 0x196c6a54cc58cb6 0x3eee14381109afb 0x2bfa7dec88f1381 0x196c3804fbf8bf2)) (q (w 0x3f0e32f8f089f83 0x1ce27e2c65f0f51 0x197c37e4fc78cbe 0x3f2e32f87da9f93) (w 0x2d6a7e6c6610f81 0xeb45894b5b8976 0x12c47e8c3af1f9f 0x23042fc8b5b1182)))) (q (q (q (w 0x23043128fa71f4a 0x1746a64b5b9f4a 0x198436a4fd38482 0x3f5e7e680711fab) (w 0x23047d285b31699 0x2cc45004b4d96b6 0x10c47edc4671fb3 0x3e9c5ad8fa506a2)) (q (w 0x11142f28aaa8863 0x2b7c26686351f62 0x10f42038bdd0c82 0x23047d285f91f66) (w 0x101c6678fad12c6 0x2d34218843d0bf2 0x2d6c1ee8fa51182 0xa941c58fa28863))) (q (q (w 0x2d367d288c10542 0x201a4a6c94d1f55 0x2d6e218865b1382 0x10c421683b71fb1) (w 0x3f664908430999f 0x223c7ec8467199d 0x178c4c28baa999f 0x1c0406b87969757)) (q (w 0xedc7ed4fd98cb6 0xdac2cf4fdd8766 0x10c44dd8b129fbf 0x7440ea8d7c9fc3) (w 0x196c3cb4fe383ae 0x2c345988fe09fcb 0x2c4a7f0cfdd1fc6 0x10c47f084ad1fba)))))) (q (q (q (q (q (w 0x18947f08ccf0976 0x287a312cfe1199e 0x3d2c7f18fdd0a3a 0x10c466786250b82) (w 0x196c4034fdd87c6 0x15045e68d7c9fc3 0x3d2c6678fdd1fc2 0x18ec4cb84310b82)) (q (w 0x333e66785b70c4a 0x122c7ad860116b5 0x26ec45f8fe51846 0x18942e08f4b1fc6) (w 0x3f8c50887010862 0x10c431285c11e96 0x1894667857f0c0a 0x197c40146258cb6))) (q (q (w 0x12f479e8fc296b7 0x18946d78431096e 0x36bc25b84ad1f7e 0x11ea218c6250862) (w 0x197c3e544b781aa 0x18960d384f4897b 0x3e82667c06f0821 0x68427a4d7d9e92)) (q (w 0x3d261df840e9e7b 0x3d6e2f982ed0c71 0x4440ed868d1f89 0x1ec18f8301131e) (w 0x3f1c2b088c31f92 0x17340d081a9012e 0x190c1d783b319b6 0x13cc20b87f70c8e)))) (q (q (q (w 0x1e4c7d2843109ea 0x17e47d7865f0bfe 0x3f2c2fd8b5b077e 0x2bfa461cdaf0bfa) (w 0x3f2c1df88c31e9a 0x17ec2fe85f916b6 0x10c432184f3082e 0x46a461cfa51b5e)) (q (w 0x66c27a4b5b819e 0x29ac29388e89b5f 0x9540e68bc512c2 0x15d44f4863b0702) (w 0x255427984011402 0x10c44608daf099a 0x10b448c8a009f4b 0x230c2228fa50e46))) (q (q (w 0x223c21884f30862 0x96c15d8e288e47 0x18ec2f88381179a 0x280215dc635132e) (w 0xaec5e6c57f0aea 0x13342688955025e 0x3eb47eb8db48577 0x4442fe85fb1c46)) (q (w 0x2c02e8c8e9c53 0x3e9439182ba991f 0x230a391c8c3088a 0x116a15dc8c10576) (w 0x3efe1d78faf8bfa 0xfdc00588c10bf2 0x21fa7e1c5750afe 0xbb42ff8fa3191e))))) (q (q (q (q (w 0x17c42fd8ab70c52 0x132c1fb8fc30772 0x15d42bf85811f4e 0x21fe46084310bf2) (w 0x3e2c31c8acf0c51 0x230421883b90be2 0x1daa7d1cc0f1f4e 0xebc46085f90aea)) (q (w 0x21fc2c0857f1f46 0x13fc5348e2290ff 0x2c947d6844d1f66 0x14c42a2853d0772) (w 0x15fc2ba8fb110fe 0x3e9c46088c30c86 0x2aac7d8487f8576 0x2b8c56f8fb30bca))) (q (q (w 0x174459289631f5a 0x230432085450a7a 0x2d34714453d9f4e 0x16dc2dc841706a2) (w 0x17c47d388c30c8e 0xaec29e88c10c6a 0xaee43f88c30e46 0x3ac229ec5af09e5)) (q (w 0xe040a18f8b191e 0x113431c862905da 0xeac2ff85f1111a 0x16042ba853d179a) (w 0x17042188daf0a32 0x14f646182bb1e96 0x2b2431a851b0755 0x14f446182bb0862)))) (q (q (q (w 0xc041dd89a88a7b 0x3f945b28fd908fe 0x67c39186090c8e 0xaec218853d09ea) (w 0x8841358fba8b6f 0x14942af806903b6 0x191c32186411b6a 0x3f82135c4ff077e)) (q (w 0x15c42d7826b0b6e 0x18d445f8cc50a06 0x105c234844d1232 0x17047d284f30756) (w 0x10c4461853d1fc6 0x2d0c1d5426b8576 0xaec21888c31fc6 0x157e29e826b1f56))) (q (q (w 0x157c2ba8a6d0755 0x14f47f1826b1f56 0x9ae15d84311186 0x6ac1bd8ae50c71) (w 0x9ac27983ab0872 0x2c342188fe309ea 0x263c7d488c31182 0x2d9446088c3129a)) (q (w 0x22f47f28fc101a6 0x10e416f42bb84d6 0xaec2ba84f30c76 0x13d44a6898f1f52) (w 0x3f0406984311182 0x3f945b2826b117a 0x3d5a15dc6031186 0xeac20b82df889a)))))))) (q (q (q (q (q (q (q (w 0x1b84037864309e6 0x3f8c27a81a90cb6 0x22f446084311186 0x182c15d453d84d6) (w 0x196c37042bb8a7a 0xafc001869a8a7b 0xc0c30884a30372 0x3f946c880e31866)) (q (w 0x14bc1f6860903b6 0xef40828fe10822 0x6ac1dd83bf0782 0x13a40a68e4914c6) (w 0x10e429e82bb117e 0x253431c844508ba 0x246466284510a06 0x3d5c23486350b5e))) (q (q (w 0x191c13588bd082e 0x3f8c27a89210c86 0xe46184311182 0x190c0018f5509a5) (w 0x10c446084f3082e 0x14f421c84f28007 0x230445e800300de 0xe13588c30862)) (q (w 0x310a15dc5fd1c45 0x18e431482ed193a 0x17c42c085af0b66 0x33cc49085d10222) (w 0x13cc447842d0866 0x255c6c843bd80d2 0x3e5c1a885af0be2 0x310c58e8d888783)))) (q (q (q (w 0x16f46988547178e 0x3ed471181db0782 0x17ec2fe8999050a 0xa9c7d380690bfe) (w 0x1ec088806f1faa 0x10c400183bd10f2 0xef6461864704d6 0xa11fcfd3047d)) (q (w 0x2b3420a43c18bfe 0x173a22ec0e308fe 0xf047da44a38aea 0x17ec7d683bf08ba) (w 0x21e41de80030c86 0xaee00182bb04d6 0xef43f78db51f3d 0x113458a85fb082e))) (q (q (w 0x16bc3148f5b179a 0x13cc21684330ba2 0x230c21883ab0be2 0xf0600182bb111e) (w 0xdec2178db51eb9 0xc641e083370356 0x2f34314844d0bfe 0x17ec2e886390b5e)) (q (w 0x10b421984390be2 0x13cc27a83ab082e 0x10c444782bb1e96 0xef4001826b1186) (w 0x9ae56483aa8007 0xbb415dcb550c51 0xef62f984f30c72 0x3f3421887c504d5))))) (q (q (q (q (w 0x9ae00184bd1846 0x318a1cbc28f072d 0xc641cb8111118e 0x16042d78d190c52) (w 0xd9427f826b0ae2 0x246431c87c70f92 0x10e42f885fb0da2 0x190427983ab077a)) (q (w 0x308c7a586470c86 0x3f343e284f502ea 0xe2188003097a 0x1122135c88d0771) (w 0x32fc31443978006 0x16443f243c18a8e 0x12f641581108863 0xf6c6d08c350edd))) (q (q (w 0x157e1508c468a7b 0x16be3e284a31bfd 0x11222dbcbcd0c69 0xc2ff8785070a) (w 0x160c2a286288b9f 0x1f141e08d190946 0xa9453543c18aea 0xf042f98d190a8e)) (q (w 0x36843b788a90a7a 0xf062fd85cf07b6 0x8dc3b78d6904d9 0x34ac31682890f36) (w 0x25842d787cd0442 0x19243c283850bf2 0xf042fd85ff1152 0x14f62fc8dfe84db)))) (q (q (q (w 0x21521e0c3c104da 0x88411b876f1ad2 0x5d427a8e628b5f 0x17fc2d7856a8b9f) (w 0x192432683c10f96 0x17e43e6862d0f36 0x17fc5eb45af8a7a 0x18461ad8bcb0c72)) (q (w 0x1e6a321c17b1a3d 0x17e43e6862d0c22 0x19345b787ca8c23 0x86410988ae8c8f) (w 0x191c3b78c630c52 0xdec1ba8d190b9e 0xc30883650c66 0x1f34316879b0782))) (q (q (w 0x14f42d7857d0bf2 0x173e1ab84d28427 0x173c31c85f10d65 0x1e6c2d782130aca) (w 0x14f42fc87cd0c5a 0x3c7a109c5fb1152 0xc846c8453d846e 0x184610c854e8b5f)) (q (w 0x1122323c84b073d 0x8bc6db469b9c06 0x1ace1bc8ab4845f 0x1122391c1770e19) (w 0x21e6001884b9b4a 0x22da43fc28904fd 0x18146fa48bd8ae2 0x23062da8cd0917f)))))) (q (q (q (q (q (w 0x2f242948a490cd1 0x14a611b8de504fe 0x230e3e88aa10e59 0x21ba463c19302f6) (w 0x25366328dd51e56 0x25344abcdf30e59 0x231e46386f3085e 0x1c3c0c681771185)) (q (w 0xe5443748c3918e 0x1f4439689f918ca 0xe56217818d02ee 0x60c379894d0e59) (w 0x1bca463c7d10326 0x3aca1cac185072a 0x21bc05c877106ca 0x20460889c10522))) (q (q (w 0x3de454b84f50ee2 0x37246cd8ba513d6 0x230c3ed81750faa 0xe54387842f0006) (w 0x4b44ab48c392ae 0xe54387842f1186 0x10bc1ca870f118e 0x1b4c0ca87d0872b)) (q (w 0x4b421748c3872a 0x5d4075816d118f 0x25340bf872c929b 0x1efa4a6c3950da6) (w 0x62438749579f02 0x25e41ca86d3129a 0x2a3a4a6c3950da6 0x5b443784f5021a)))) (q (q (q (w 0x1c3c3968dcb114e 0x63c0c4817f0de6 0x1b4c461894d085e 0x2ca086c175072a) (w 0xdec0ae43959a7e 0x5bc075886f009a 0x65c1ca88a702da 0x3c443a4395918e)) (q (w 0x2c2c5fc4875806e 0x231e14e89c89187 0xdc24a6c139085d 0xce24bcc24d05ba) (w 0x46a313c62705e2 0x2a4053814f0042 0x20ec3ed49a98062 0x29261bb8e5a93d7))) (q (q (w 0x562534c7d51b35 0x25e41cd4a8f8122 0xc6406889ef11b2 0x1d3c3e981230236) (w 0x52c1a08787021a 0x2cc00182011906 0xd444f542018e5a 0x2a43b887df12f3)) (q (w 0x17c03f8337042a 0x1f5408181c70242 0x31c0658787021a 0x27ae0d1803d0402) (w 0x25e405483e91b7d 0xcdc10a821b0fbe 0x8401287710242 0x80406589eb0106))))) (q (q (q (q (w 0x68c3c3810d0faa 0x4544614201807a 0x105c21087db0942 0x320c08687d509de) (w 0x73c53487d10346 0x122c4a680b30006 0x25e62a085bc822b 0xf8c08c80cb0989)) (q (w 0x2a3c2de49eb8436 0x68c4f5821f022e 0xcdc7474117807a 0xa2414887db022e) (w 0x8c3b887bf022a 0xf453480830042 0x31c5db4117929a 0x2cc0d1804d038e))) (q (q (w 0x68c71a8201022e 0x122c01e8a690fa2 0x56208bc72d0402 0x4543df49eb818e) (w 0x45610081170512 0x105c05080631185 0x320c08687d509de 0xf453487d10346)) (q (w 0xa2408a80b30006 0x224c2fc8c88822f 0x4344e98d2506ca 0x31c100c0030166) (w 0x8543b881170246 0xf40e781a30546 0x382c0534117929a 0x1f440d181171187)))) (q (q (q (w 0x454396803d14d2 0x1f6c25088c2822f 0x29a43e881a3022e 0x454396803d039e) (w 0xe6c1b2815a822f 0x320c08681230632 0x2cc001803d0346 0x128608b848b129a)) (q (w 0x71c1dc83d50059 0x83c04f805f00c6 0xf40d1810b042a 0x2732085c0c70196) (w 0x230e04f821f00c6 0x230c15182010ee1 0x42c0908103004e 0x68c3ea83510fb6))) (q (q (w 0x4544a6803d039e 0x31c06581170916 0xa41f441038942 0x18c09081c70772) (w 0x28410a821900be 0x32c0638103014e 0x45408b848b0942 0xe5401e81a30faa)) (q (w 0xa4524815a8053 0x40e0d1894d0166 0x40c0648e2d0cd1 0x253405980291492) (w 0xc27540298346 0x42e34288648207 0x4561d783dd16b5 0x283a08bca2b0de5))))))) (q (q (q (q (q (w 0x13b2100c2411532 0x941e343958856 0x128669c87d0878f 0x27d2342c5e51be1) (w 0x247431c48c386ca 0x27361488642929b 0x5ba08bc10d022d 0x315c0ce8c651136)) (q (w 0x1b4c03887be9137 0x1dc43c381171136 0x349208bc0b300d2 0x39a4224489b9126) (w 0x1cb403d87be9457 0x262208bc771022e 0x45c3b887870522 0x29260a18860822f))) (q (q (w 0x226a534c0c105a9 0x1f5c3b8810d0bf6 0x12fc5ec4117822e 0xa6c14b82c09137) (w 0x17e43ef8533073e 0x2b63ee810d015a 0x1f5a160c5331299 0x112417e8301015a)) (q (w 0x2b61a087d70b16 0xe6c1b282c11261 0x122c26084a0929b 0x22fc05644a1821a) (w 0x2cc3c387dd0c02 0x22da056cd050006 0x1efa45bc57b07e2 0x2f9470a44a18942)))) (q (q (q (w 0x93c59486ab102a 0xf4c1e68a290b56 0x163421084ef03b2 0x1f4c26c84db0f7e) (w 0xc8408687b10e9e 0x1e1c18f80ad0636 0x1122127c0031126 0x93c5ef46ab8b12)) (q (w 0x93e387810d0fa2 0x3422387c58b0891 0x162c3df829d084a 0xa741ce8365124a) (w 0x43412788710da6 0x1bcc1908d050faa 0x93e0018787063e 0x16a240ac1a509e9))) (q (q (w 0x20543e8842b1c2e 0xa741ce837104a2 0x93c0a580290da6 0xc7418d86f30942) (w 0x1f4c449831f0642 0xd043c3810d0e9e 0xa668280030166 0x14f43ec8e690d55)) (q (w 0x2b42e08029021a 0x2cc08b80031a0a 0x162468283968053 0x17942b88758815b) (w 0x1f5c6fa894c849f 0x2b43158e690c02 0x15546828003021a 0x2a2c1aa8e92815b))))) (q (q (q (q (w 0xdc62f589c513ce 0x2c742fc89ab1189 0xa246828003021a 0x76c059823704fe) (w 0x45c05687d90052 0xa4449853c8053 0xc68280ad0fb2 0xa608680b3022e)) (q (w 0x2b61ba8a150c6d 0x14da08bc23712c1 0xf541e344a18412 0x7b44bc82850a5e) (w 0x29dc3df43c78a82 0x1f6c08b8e690fb2 0x341400180b30052 0x1aae0d28ecc8a6f))) (q (q (w 0x14a411b85750159 0x2cc29b850312c6 0xe72294c0290fb6 0xd9414485378006) (w 0x319c33488c51c1a 0x14a4648810d015a 0x140c2ba80b312c6 0x1f6a379c0290fb6)) (q (w 0x140a3a7c0291e72 0xc08689ab1e72 0xdd43a747598512 0x38323a7c0b30cd2) (w 0x14a4648874f0eb2 0x8cc4b180290fb6 0x1bce28180b30de6 0x1b4a3acc3211409)))) (w 0x2be415d47d3975a 0x255a3ecc5f10c72 0x205629487711922 0x22fe1bd8139156d))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,129),(4,1026919682631073927),(6,1026919682631073931),(7,1080962878159519856),(8,657604719695413264),(10,8295777898883607280199393268129810),(11,10847144907794660253719),(20,117659958911062),(23,10603716638),(32,954875282531164297),(34,1049431081818857606),(36,6044430440735662447284741625708582),(39,74961887142613322904313953),(71,74962256289190918019350625),(77,16241279009),(86,129754922918058),(88,134700644655253),(89,117660227911766),(92,103366643605651),(95,1654931),(97,19109680895795185690677187267669344262),(98,842269899086971035),(102,954879131560116373),(111,117570471175457090184601610),(116,7748127950352429604878),(129,53332488683552),(131,1035914781552861214),(132,4464503913093844484121),(133,67128610183174267416593616189811589151),(134,14362001441),(135,12416393279),(136,11677450286),(137,508966138030972975),(138,4239521313466557384883049461858440),(139,1085496717980688559),(147,508932599234945041),(171,62871116281940435107168392),(176,8301994203254759858316),(180,5903674260600472608903),(192,4722803382616336883729),(217,134152902312092),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,133056612311163),(227,92918531571846),(228,95117554827398),(229,99515601338502),(236,2434136767347830231678982132613144),(241,2089335797133173826439968242941962),(242,10847144907794660253702),(243,10847144912192706764806),(252,1035927981531660455),(253,8855279413732316332144),(254,1035927981128999046),(255,1035927981531652230),(256,4746613740603850056077746822660248),(259,1121528809910419486),(264,12550594707),(265,136903694180430),(273,2170465435547780508135207559380998),(274,316949526463956654768890773536),(275,14429667475),(276,10994736881380184383498),(278,8892118868581690892434),(279,1058442131310518414),(286,8892389113697934983342),(287,128654538801323),(288,1053937981860438154),(289,1053944578930204810),(290,85772108693537),(295,9039972015757404725309),(297,1053939631262097546),(303,61661120465599488792330378),(304,837755302798901281),(309,1026932878649581715),(310,1121528814138753102),(329,1089990417372373106),(344,8375664084311025746090),(347,4766930814040091064588401508540555),(349,9187577559522083479736),(352,6936552298995132457016),(357,467997858884264306003884032134),(358,13758849163),(360,837769598330101906),(361,4722875449006535335984),(362,1089971177462849682),(363,1089973376486105234),(364,8412728726289198088337),(367,7933059278894245994510),(368,20439172595090180466701383923870720028),(370,102816753819818),(380,74962330049162661013184601),(388,842274847426166938),(390,102816485359770),(394,14429937811),(409,8892375604000980631728),(413,136351858475160),(414,1049399193229869126),(417,9150675057029187633305),(421,549472143847866410),(422,549472143847866394),(423,549472143847800858),(424,1085492868750647441),(436,123709554942105),(440,9187573055373908074675),(453,16712040629),(458,4722875442960026304529),(459,8188182590),(469,1085492869623120084),(478,1121528813467664565),(480,136905372663886),(483,72846304045474636931391657),(491,7416487435122425118868),(493,15705358447),(498,134704738697353),(499,131951059804241),(503,1486246156249423882),(511,32947139713123221101887532),(514,111611974123661),(517,130302598029450),(519,495439944778072134),(520,495439944778072078),(521,495439944778039310),(522,495439394686681102),(532,6899906537417608388742),(535,14362820694),(536,1053965465556934752),(544,131956429430928),(545,123159598211216),(547,1089999767046668423),(548,70376932360254),(549,1522279351851835410),(558,33248670128693984926883854),(561,112434824135641616947281972),(562,557138004341028356952142577697),(571,131957100691567),(572,48384350765126),(573,48384350765078),(574,48384350666774),(575,47834259308566),(578,14430060743),(586,7896044216647773003834),(592,2271889873848535090615370587144226),(593,9187564045425471930568),(595,8188207151),(603,396364601467592729),(605,1121528812930728141),(606,12215238702),(609,129207783759947),(615,131957099716687),(622,436896997308817433),(623,544988886527975456),(624,64684025391509564325707862),(625,86871888756769),(626,316945898764115567901080281113),(627,15705194635),(629,576514084792107040),(630,576514084792041504),(631,576514084523606048),(632,15772303499),(640,194621209395299),(641,16242262243),(642,4722911452513444487200),(643,15705358563),(644,1859799),(645,136355885244595),(646,130307833077937),(650,124806650757288),(651,16175112400),(656,123314639953795221704990758),(660,1089988769783078998),(667,34088887386144),(668,297137347494716231541116469282),(669,2434166482744992868098160277864488),(670,71031291772843339081515040),(678,1117024664621465800),(679,1117024664621465768),(680,1080992019110232232),(681,1117020816129196200),(687,1085470876840091821),(688,963870386419859479),(697,1058442681200550027),(699,132506923409578),(700,1121521666641985696),(705,15839207605),(707,1080994218401956012),(719,517946946456313882),(720,56524034381555443589898378),(726,18279035125073978580615125630349525058),(727,544983387358937119),(731,16376537298),(742,9187559541276088565960),(743,111063359512747),(744,1121526064889823432),(745,1103515515208163498),(755,38690090848697359412887599),(756,9150675060877680083144),(763,1117027414004367540),(776,1117024664621465777),(778,16376242379),(785,14094393501),(786,123709554925713),(787,1103501218134016168),(792,1751967882663510074),(799,1085497268072161425),(801,576490992094666777),(802,123709487841433),(803,2596448044913133964965615501705248),(805,1058470167984726155),(807,4722614207239577395225),(809,4564002723181297100501241697853471),(810,123155906150433),(817,1062919884025102367),(818,56826413369817163788238870),(819,14315123789751604543522),(820,963869287847886934),(821,14942159955973048975366),(822,15089733908562725388294),(823,123617129618052972596756514),(824,74962330121226302499750032),(825,14794739135668052885538),(826,269902968788123804504984715298),(827,14499591248083033849922),(828,1801507478564585530),(829,133605092581515),(830,3186983),(832,3186987),(833,2495018663618336475794758921895994),(834,1103448435669532728),(835,80273610948675),(836,1026919682966642856),(837,1819521877074067514),(838,1058448728514674830),(839,1837536275583549498),(840,14942313105852063088706),(841,15052993570294320398402),(842,1053965465220816927),(845,1080934287500886063),(846,6973693518111768363158),(847,13097638680887109738530),(849,968361891486376071),(851,6752296548333794738314),(852,33249260347934903160397866),(853,1085492869622636697),(854,711649014735487006),(855,3219829),(856,8633913976300372017275),(857,13758849197),(858,1035908187906162790),(859,1089951383434608754),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(863,1053922586415644778),(867,508960089509019662),(883,684627416971264024),(889,1089995918756200534),(898,4722803380417313628177),(899,132506923507913),(903,576527830096863294),(912,396364600662482975),(913,85767141728287),(927,8855279415932480438384),(929,819735405792378934),(931,8633918497494601515146),(932,20106601897586841678289148997976522786),(934,7932924206644854997131),(935,8670933585030848774230),(936,10738720915),(937,6604650535400697315462),(938,391843957598208031),(940,544969643799273504),(942,1026919683100868776),(944,1013427025824710702),(946,9150548933144977547322),(947,7896026202252887867535),(949,1121529363827425484),(954,824246703410585742),(956,15772000413),(957,8412557571358463312011),(974,9150593984536695742522),(1001,64682844556658726800842784),(1004,616566985314703979778251669536),(1008,1008905284121591904),(1015,1035926881885814886),(1017,6899798441129268748321),(1024,1089999768120156262),(1034,8929188002059829330006),(1035,95667176218673),(1036,508960089509019718),(1037,16108011631),(1038,1026940026280878283),(1039,131956831797359),(1040,576491541783379985),(1041,4058747620858488348719),(1042,9150621011627119288416),(1043,4722875423716156899345),(1044,1026940026482163865),(1045,12215238719),(1046,4722911452512638992409),(1047,4722803380417380745247),(1048,53332220182559),(1049,9150427321111833264248),(1050,66524144877606),(1051,455617249380983801112446165090),(1052,1094478076094898346),(1053,544997681010171936),(1054,1080949679992578107),(1055,12483739711),(1056,133056611369071),(1057,7969961829224554872966),(1058,123155906691105),(1059,12483674175),(1060,819742553758187574),(1061,86870009528430),(1062,299615645720186729164356059168),(1063,1094477525801844870),(1064,1013406134097330321),(1065,71031291808897980798419078),(1066,4169459590705384341542),(1067,4464621033075656671270),(1068,4722911480553876947000),(1069,8892375605098747134086),(1070,16375980203),(1071,132506923630800),(1072,125359426371738),(1073,132506923581642),(1074,576493740873744415),(1075,102816283861146),(1076,1013428124329910414),(1077,968361891486449817),(1078,5903674260600472125494),(1079,963850593868234838),(1080,125359426314385),(1081,55011991514685236757053486),(1082,6752269527285920596103),(1083,576493741612072992),(1084,10604200046),(1085,4722803382616404000799),(1086,86322065752122),(1087,96218677297201),(1088,1008886590141939808),(1089,837749804301860922),(1090,6862904954082770862138),(1091,1116992773615460380),(1092,6530723924975274524752),(1093,103366643679391),(1094,14295490707),(1095,229),(1096,1013429227398774944),(1097,1117010367546572857),(1098,9150593984536427307062),(1099,123154966626337),(1100,1117015865104793657),(1101,123708548259985),(1102,1876156),(1103,131951999442974),(1104,10336002195),(1105,788217906391629963),(1106,720663362091032723),(1107,842261101920067731),(1108,2040035),(1109,102815008735374),(1110,131953073455153),(1111,1058448728581857446),(1112,1089999762885664792),(1113,842269348257251467),(1114,3579064710501799034897),(1115,129206375112879),(1116,118208238706835),(1117,9150301218122102784120),(1118,1058456975657263213),(1119,14295720093),(1120,72846377854976078946623658),(1121,103912103673888),(1122,8929070911221921120426),(1123,544997684567400465),(1124,529886093442697592477698932750),(1125,824246703410495623),(1126,126454441304094),(1127,128653464559646),(1128,1035930179346415677),(1129,1089973374874959933),(1130,614087779472468488516239564897),(1131,1053965467771551777),(1132,576491541850488863),(1133,1053937981860438171),(1134,783706608773414975),(1135,126458199400534),(1136,80273610948686),(1137,102815008006187),(1138,134702188167317),(1139,4058499894839288782862),(1140,9150670557827942449320),(1141,98414411309094),(1142,132505715417264),(1143,65288746528717261354746001),(1144,783709904019308590),(1145,1053965469784858720),(1146,968361341193633816),(1147,4722911482202070384665),(1148,132506251952273),(1149,9150643530181992177864),(1150,716158662750707862),(1151,968376734893449369),(1152,136351858475181),(1153,846779546565034131),(1154,833263249520951440),(1155,1035929631336022183),(1156,544999333096251417),(1157,1026938926702100680),(1158,720663362091008147),(1159,65289669010057027776749704),(1160,4501523521823851372599),(1161,131949046661206),(1162,7651246166),(1163,102816753819802),(1164,16376537323),(1165,131951059410991),(1166,1103452285570973752),(1167,508960090381475872),(1168,1085492869623087313),(1169,123155504037921),(1171,133605092835482),(1172,83568655515672),(1173,1117021357562339383),(1174,16711041110),(1175,136355750281302),(1176,8053997654),(1177,7651115062),(1178,828762947891413043),(1179,968384981230633102),(1180,87421510377614),(1181,10671513742),(1182,1008893738108371040),(1183,3800421126440300699673),(1184,6862977020473640075402),(1185,851250702478409760),(1186,69520134529876093897367686),(1187,797207506949963808),(1188,8486322025257252348046),(1189,136349642858551),(1191,396364600662286361),(1192,614090803521065507914061922360),(1193,134156593750204),(1194,14094393503),(1196,1103514963975757970),(1197,4722911482202070376473),(1198,43433863757841),(1199,8053768270),(1200,132506923581610),(1201,16242229475),(1202,1053958323832209555),(1203,129207784136843),(1204,958573),(1205,8892393616199057277072),(1206,129207784038539),(1207,62129386938385),(1208,4722911452513108885536),(1209,8744333213820420489264),(1210,554009280458784793),(1211,4722645738485893562397),(1212,1085494517749383337),(1213,86871888822305),(1214,657603620183785518),(1215,1058448728581857422),(1216,1080947483117223969),(1217,34760712756848120325087279),(1218,1859767),(1219,118211057508499),(1220,463901001410535438),(1221,16710811702),(1222,4464391319254533922841),(1223,517946396499173398),(1224,1053965468711075873),(1225,87421241942158),(1226,14094393491),(1227,1933493),(1228,11745468558),(1229,103915594293390),(1230,96218677321870),(1231,508960090112655377),(1232,8633913992245169840270),(1233,1540205),(1234,892989),(1235,581888342240237841663614443542),(1236,4381515510643743258064598974210183),(1237,851250702478344224),(1238,1080963428250878096),(1239,12013748371),(1240,132505110683753),(1241,102816283967647),(1242,1062951778721824924),(1243,74962293209726508034818248),(1244,1103507267595632840),(1245,1026944424662982860),(1246,851282596235452572),(1247,123709018071197),(1248,1121521666642092236),(1249,136351858401432),(1251,83570467921944),(1252,544997684567400496),(1253,1058442130840871051),(1254,4722875419867262214169),(1255,720663361889640587),(1256,614090803336724207551904940176),(1257,576522878737309728),(1258,136905506824397),(1259,1094477526070542490),(1260,810742502202212376),(1261,15101141152),(1262,15839469781),(1263,1053965468308422689),(1264,4722875420416011395089),(1265,8264798946442770391065),(1266,70376932360251),(1268,16175161525),(1269,5903665253401217884300),(1270,8892389093356768428188),(1271,252231819058208790),(1272,15772262554),(1273,72541379032618709668855838),(1274,67623992098848),(1275,797207506949996576),(1276,1013412731167121555),(1277,6715263390866586460175),(1278,553991138517336086),(1279,6973675491067398676618),(1280,15705194700),(1281,797232803033186448),(1282,544969643799281696),(1283,1080987620124303517),(1284,103366643826847),(1285,329431550845585310228097999588169331130447),(1286,126456320352314),(1287,64684246680382504472526987),(1288,1026944424662892697),(1289,72845455022300008533983257),(1290,134702725243050),(1291,6789226075724599992467),(1292,505136361888353159748890296458),(1293,436896997308620825),(1294,576527827814703135),(1295,74962293182703809685225672),(1296,153824247165800844777375698848905917890589),(1297,8929196971874681757775),(1298,788217356233130129),(1299,87971601817742),(1300,508966138500882511),(1301,73148646126752257524023358),(1302,1089933789570539608),(1303,680091928083611711),(1304,4058720588815631785998),(1305,460557220002388177728395755551),(1306,70729023446979433211150459),(1307,599227362099098536594073313327),(1308,3800470679781707800623),(1309,1085468127255666827),(1310,36573806464478319221088278),(1311,16308740243),(1312,1121528814138687689),(1313,4464621029226963197977),(1314,544997684231815238),(1315,557137701925101506208675774598),(1316,1026944422649266335),(1317,614082943437090065134238744622),(1318,8892389116999087431892),(1319,851278747542053002),(1320,131947905556497),(1321,130307229155533),(1322,103366643826845),(1323,15772303565),(1324,4722645739035649351705),(1325,9150404799260976144438),(1326,133053390217294),(1327,20106865611006487074551378498111995970),(1328,508950193568473105),(1329,4058644027621698166801),(1330,115462278439051),(1331,4169428084752130891850),(1332,1089987120515678387),(1333,132506923630768),(1334,16309387477),(1335,136355684122836),(1336,1121528814205984976),(1337,544969643799085081),(1338,4722645736286333435929),(1339,576527829694013502),(1340,968370137823649937),(1341,436897548205604886),(1342,53332488683549),(1343,4722803380417381130272),(1344,132506923581613),(1345,1013405584475693119),(1346,1080951332146298992),(1347,4722911452513444298777),(1348,134156526633169),(1349,134156526633164),(1350,846779546229530781),(1351,63172277740117775260721295),(1352,72846451628440475592655017),(1353,64078972113837596066644108),(1354,123709018054801),(1355,123708816728209),(1356,1053937981860438159),(1357,72846488431803294082859040),(1358,810743601982406719),(1359,1062919884964823072),(1360,132506251944081),(1361,1062916036674125856),(1362,554009280526090272),(1363,16108044399),(1364,72846488431799445792161824),(1366,4722875449008145956943),(1367,8744333213820420685904),(1368,8744333213820017836111),(1369,6752292044734167334958),(1371,14295728282),(1372,792729753094414482),(1373,4722915984151893491743),(1374,4722911480553876946969),(1375,297137346941367964621597106216),(1376,83568118472735),(1377,9150670557277784318166),(1378,4058639521273291857951),(1379,102815075917981),(1381,1089975025887764626),(1382,680011),(1383,851282596570955932),(1384,86871888371745),(1385,15839142061),(1386,130305752391818),(1387,136355684122841),(1388,132506990485680),(1389,8670811988390866796691),(1390,824254950485901447),(1391,132506923581645),(1392,87971601793039),(1393,16376537293),(1394,134705879621836),(1395,14352192925980401221638),(1396,15771885707),(1397,15772115083),(1398,508960090113040416),(1399,134152969412763),(1400,73146911988722182323912850),(1401,1103448436743397464),(1402,1094490720545759386),(1403,74962293205221808694468777),(1405,8929066404872709161106),(1406,599234616539820268014175207570),(1407,133055269994698),(1408,133056679297229),(1409,1085492869623087264),(1410,73148646126798443791212718),(1411,1085492869623111840),(1412,132506923475155),(1413,1121521666105114777),(1414,136355684163789),(1415,72543260834744847966658703),(1416,128656551919754),(1417,1089999767047143628),(1418,1999021),(1419,15772434637),(1420,15772115117),(1421,16376094901),(1422,16711639221),(1423,15906521293),(1424,53199119357155448965939336),(1425,134156593365165),(1427,1117022464121471155),(1428,15089945614031377539106),(1429,132506923630673),(1430,15839109291),(1431,132506722083019),(1432,1085496718115152076),(1433,1117015867454570701),(1434,70728027219216661935603818),(1435,73753441172560931215065235),(1436,115461406023859),(1437,133605831123131),(1438,133056813514957),(1439,4538295406734017486879),(1440,74962330121231250302075052),(1441,16309371093),(1442,5903674262249538740366),(1443,824246703410593939),(1444,44131105699797614385815567),(1445,116009685147786),(1447,128655075172406),(1448,16175161461),(1449,6936818045462168944774),(1451,6715331001493094449206),(1452,1089990421130395695),(1454,465521978620906287563681423374),(1455,133055269789853),(1456,56221765929555001138872352),(1457,14564114495),(1458,136351656902713),(1459,1058448728716075162),(1460,94018647244934),(1461,1058448728715944075),(1462,4722875423716425334801),(1464,14315123789751940145186),(1465,14905419600110645796898),(1466,115462278439071),(1467,851283146058317978),(1468,102816485294234),(1469,819754099772031030),(1470,55011991501149145550733358),(1471,12550750365),(1472,119309226336310),(1473,4722911444814983847961),(1474,9150675064176684859609),(1475,126456051916854),(1476,1049465718582927530),(1477,15839223965),(1478,131953610055734),(1479,1040428282691068039),(1480,40211743303207456632460107328354770958),(1481,1085496717980680366),(1482,1058449279075868826),(1483,72846451628415734097707150),(1484,87421443268750),(1485,8486322025257252274310),(1486,1482931),(1487,16376045725),(1488,1085463728604979342),(1489,1013397337870123150),(1491,14564368538),(1492,1261651),(1493,74962403921718345767469234),(1494,544965794635972625),(1495,4722803380417313636369),(1496,8929188018558074085518),(1497,6899902026121131114550),(1498,16308986013),(1500,127008626122806),(1501,67077592064062),(1502,4722875446807444717585),(1503,819708464468508697),(1504,4464548949090386550809),(1505,74962330121231250302075057),(1506,1450157),(1508,1040428282691272873),(1509,103366643761299),(1510,16175177938),(1511,100063209373750),(1512,136355885244596),(1513,14361845782),(1514,8744306190573187645482),(1515,1103514961828012178),(1517,6899793937529641377825),(1518,1008921229120831632),(1520,123709018071193),(1521,98416425255046),(1523,10048938883754731715258243558865563937642545037318),(1524,8929066404873044705419),(1525,788210208669253766),(1526,968361891486351495),(1527,576493191117905937),(1528,576493191050797073),(1529,86871082909729),(1530,968376734960574611),(1531,576493740806627345),(1533,1008923974476701785),(1534,87971601694859),(1535,11031603344631304355874),(1536,508967234186854414),(1537,3837386685927263756335),(1538,6530723896934036406297),(1539,1080987619922960528),(1540,544988885387018265),(1541,8412728721890614706329),(1542,116009148244110),(1543,13557293213),(1545,963870386017198219),(1546,788222853254332551),(1547,8486511180284925698087),(1548,1094500067468443802),(1549,87421510402063),(1550,4722645739035045396497),(1551,68915671633582329186009230),(1552,788217906391654539),(1554,129207784546474),(1555,450653699798844146766347419679),(1556,6862900443333498814522),(1557,86871082655759),(1558,1117015863091470423),(1559,544997684567400495),(1560,4169459582458443063310),(1561,396364601467789343),(1562,1085496717980590253),(1563,72544035183615294120214542),(1564,1089970077414260850),(1565,968361891486474387),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1569,8412526042313250930856),(1570,1053941280395296874),(1572,837768498281513018),(1573,846779545692659851),(1574,846779546095444138),(1575,810742502202261534),(1576,846779546699489450),(1577,8670811983992216232071),(1578,851276548451590279),(1579,842260551761551502),(1580,1121528813870096557),(1581,123155906789409),(1582,4058747620859629396006),(1583,111063292403859),(1584,8264857502583775559738),(1585,101716571013289),(1586,87421443252359),(1587,8929066404873380405418),(1588,1013397337601654926),(1589,98967590600851),(1590,1117025214175502509),(1591,129207784399021),(1592,129207784300717),(1593,788217356300238983),(1594,842269349196808334),(1595,14429929535),(1596,788217355763310608),(1597,14429921343),(1598,6899911046515867771027),(1599,968370137823658119),(1600,968376735967305887),(1601,102816552321087),(1602,103366643761311),(1603,968383331963191431),(1605,52594139911488624389079174),(1606,102816485359786),(1607,73147502307052189104947339),(1608,963870387493060671),(1609,136905507045564),(1610,9187325328253854843050),(1611,819711762869313590),(1612,8486321992267675230262),(1613,1085468127255675049),(1615,126456051843135),(1616,71031291772860937777823879),(1617,1058470170803527855),(1618,123708816752781),(1619,1515701),(1620,792729753027223687),(1621,6457072074813548388382),(1622,788223404620783751),(1623,436896997912944662),(1624,1026944424327389329),(1625,96768768532615),(1626,8892141388779454971934),(1627,846779546028318867),(1628,13557276811),(1629,15771869323),(1630,4722875446807511826479),(1632,59817693976805470541566468291291635784),(1633,8633913992795529773222),(1635,495422350444281870),(1636,8892141388778314014750),(1637,65289410570967669760229521),(1638,4538408002222662737952),(1639,4058644027621966602257),(1641,7490215850328657715346),(1642,136905036882101),(1643,716156463526002742),(1644,36574175502955780592230438),(1645,131955691233424),(1646,123152752181295),(1647,1117015867252736089),(1648,5756041752418271895585),(1649,16376488141),(1650,8929233021562488823895),(1651,96768768655499),(1652,15101263953),(1653,9003092100537986285740),(1654,1026919682631098536),(1655,824245599737683998),(1656,752164363649351735),(1658,127004197142558),(1659,128104850071694),(1660,7932942225441410891910),(1661,4722875450107926020113),(1662,846779546430816403),(1663,88518269796399),(1664,56524034363536646295699598),(1665,6936818041062713122950),(1666,117659958689855),(1667,1103511113872875695),(1669,819717261098623030),(1670,1080963972637270070),(1671,8928800659505587036222),(1672,4169432588351288246319),(1673,8412728725739174199456),(1674,128657893744736),(1675,819741997224288271),(1676,98967590600782),(1677,1103507266723184821),(1678,846764701547470988),(1679,576490992094674969),(1680,463919145969926223),(1681,544988887132012576),(1682,62126165450784),(1683,1080994218401956011),(1684,837756402579759239),(1685,132506923376816),(1686,1035898291227181103),(1687,130305752514731),(1688,132506923434160),(1689,16175112368),(1690,8633918500243380527242),(1691,824246703410618515),(1692,4722875442959758254112),(1693,70729060313450381449445510),(1694,1090000317876617386),(1695,824246703410593945),(1696,1008885488952279121),(1697,9150675058121249792105),(1698,73148867577800420365009042),(1699,8412526041763293757582),(1700,6789226075725204021383),(1701,1116991675178483832),(1702,13557522571),(1703,3800421135787424604191),(1704,8633923006042299809964),(1705,16174776493),(1706,8412557571359201657000),(1707,1026919682631073959),(1708,1089950282312196177),(1709,1089988771796443293),(1710,616567892894588976283856076968),(1711,9150548930945954291766),(1712,792729753094529159),(1713,1058449279075877039),(1714,13557522589),(1715,788223404419457159),(1716,1035927975088218151),(1717,391232578466561740325857394718),(1718,128658296397871),(1719,4722875446807444709393),(1720,122407429003676895716900930),(1721,842273747041968275),(1722,576493191654801437),(1723,75264635327079107953885337),(1724,837770146609061918),(1725,3800466176182080233497),(1726,4058675553369449873430),(1727,1089950282311655439),(1728,128655343706227),(1729,396364601467789337),(1730,549505682375450686),(1731,9150620988537844391975),(1733,14094532747),(1734,4058639521273291726862),(1735,576493741343498265),(1736,391843957598109727),(1737,33249260460538089728892942),(1738,33249260460538089729024031),(1739,36573806464468972835561497),(1740,720663361889624199),(1741,1026944420635943057),(1742,1008859096243494927),(1743,355810761995763743),(1744,15435948079),(1745,576491541783371793),(1746,1294399),(1747,73146911993221933660700786),(1748,4501275802401721540637),(1749,553975743206653977),(1750,15704383535),(1751,123709554942109),(1752,9150688561780017922200),(1753,1085463728873529489),(1754,463918595744325646),(1756,16309199036),(1757,1085463728806281351),(1758,842269349196734606),(1760,129205167055005),(1761,513463689807577113),(1762,129207784300683),(1763,8855256863844986175520),(1766,40212230115700568710841031678900027423),(1767,788217906391629969),(1768,74960116115567355374207008),(1769,914292853273387022),(1770,87421711687819),(1771,56523739197617068433391750),(1772,95667712679960),(1773,1080950778497736734),(1774,601703543339235547127562600480),(1775,74961296842272971862540320),(1776,8486322008206566809616),(1777,824254950418817166),(1778,8892294512816187367510),(1779,8892168412026620747834),(1780,75263602025642968384438408),(1781,129758144340138),(1782,75263602025642968384438417),(1783,851250701538811936),(1784,544999333096521784),(1786,1094492369409720377),(1787,1013428677374107801),(1788,1008910232930549856),(1789,544983387359035423),(1790,8892357563211104788625),(1791,133056611442766),(1792,16174768301),(1793,16107036719),(1794,1116992772810154000),(1795,614073270923579870046956412960),(1796,508940846511816736),(1798,1085496718316142761),(1799,10884029392041627942946),(1800,9187577559522083152025),(1801,15906463915),(1804,4464630041924447559750),(1805,129758144053387),(1806,1085496718316085393),(1807,123156980039743),(1808,123314123386407213708361757),(1810,86869069840414),(1811,16174653597),(1813,53330072436767),(1815,6936818045460759527558),(1816,73450877460084016599351430),(1817,770176012641493006),(1819,8929251076100085965009),(1820,779210707002671249),(1821,614091105752709616088798388432),(1822,6493974569610130817039),(1823,55617266144289887205113992),(1824,815239504021635225),(1825,3800385093794521276447),(1826,614087779435331775747003375647),(1827,797197610338566158),(1829,544992183452057647),(1830,69519064343934264601337886),(1831,1089999763288317982),(1832,85771571437601),(1833,9187568522633732841618),(1834,16308715667),(1835,544992736026746935),(1836,4868174493749455839422537333293168),(1838,136351656296505),(1839,103915124400186),(1840,576493740873867296),(1841,123155771932705),(1842,8633913994994351669371),(1843,133056611958907),(1844,1089999767046414422),(1845,128655343706190),(1846,4464575989931483717654),(1847,1117021362931589240),(1848,1053944577990287390),(1849,1053944579600900150),(1850,837756396002205711),(1851,1089973375009251358),(1852,914292852065034257),(1853,1058457524204880006),(1854,102262836715598),(1855,86871619936289),(1856,711654513232846881),(1857,8855473044873370263623),(1858,9150422813660022513722),(1859,846779545692659869),(1860,1080992565912625264),(1861,3800425643785433899033),(1862,1053968769125146726),(1864,1089950282312065105),(1866,1058470170803527819),(1867,1035914782559707169),(1868,8633859946850014077069),(1869,1089988770051088470),(1870,87971601719435),(1871,824246703410520199),(1872,100616052662419),(1873,1116971880478531599),(1874,2914864813214439653390),(1875,576493741410746415),(1876,66524144861216),(1877,247725470450499606),(1878,10335936651),(1879,824252750724522122),(1880,8929278091646307811466),(1882,1067478468093370536),(1883,1117025762723463348),(1884,9150675064174335721653),(1885,133053188816998),(1886,837748703783444496),(1887,1089973374069727248),(1888,837753101829955608),(1889,1089973374606598168),(1890,1053944577587634200),(1891,3800421136337515962385),(1892,67705712670180088998838368),(1893,73148424815411904158269600),(1894,1085492869622661273),(1895,941308952808382478),(1896,4169428079254035488785),(1897,8634040080387332194393),(1898,8670811988390934077609),(1899,842273747645841542),(1900,6789226075724599992455),(1901,6899906528621179781254),(1902,48060594291948071934803992),(1903,5829819706114920800298),(1904,1089999768120082543),(1905,126458870489184),(1906,4464634545523806445655),(1907,797203662082244711),(1908,75263602025646816876462216),(1909,1062978719843836059),(1910,8929061900173704495227),(1911,1035930177131929702),(1912,1089997566144110694),(1913,1089994267609227360),(1914,1080966173405634672),(1915,1090003063702249584),(1916,9150666047630171045977),(1917,1116994970424639603),(1918,1117025760978100344),(1919,74962034856206089942163545),(1920,1053965466362183739),(1921,1053965470590263392),(1922,1080963975791575094),(1923,1117024664419237999),(1924,1080980472493310064),(1925,4169428084752130891790),(1926,544997680473178137),(1927,594257163425198727807384281120),(1928,5608467799828595679289),(1929,842269349062525062),(1930,842273747041992855),(1931,5829828728713110102049),(1932,6899884020518647644294),(1933,544999333096521753),(1934,6457076578413041164321),(1935,56523739193092021818949664),(1936,837753100084658209),(1937,6752224489640446550161),(1938,8855473083357954695207),(1939,136355146301551),(1940,131953073193023),(1941,842260551761551505),(1942,1080987066341130273),(1943,1117015863494377505),(1944,1008906382692761633),(1945,12483747926),(1946,594266230811594703696030122038),(1947,67706302975003145121497238),(1948,16175161532),(1949,824254950485975175),(1950,123709554942097),(1951,133056410091634),(1952,73148498102417163108868110),(1953,9187568482495182266439),(1954,396364600662482969),(1955,116004383023126),(1956,4058747614811845681226),(1958,914291202865094726),(1959,8560262142083443318919),(1960,7896026205546523066418),(1961,69521130654046725679284274),(1962,914291202865094670),(1963,945816400256688142),(1964,8486322025807343861928),(1965,16711622837),(1967,644071377401937999),(1968,5866753748655728476206),(1969,5903665253400882323595),(1970,4722875422615034650641),(1971,851250705900888096),(1972,8929007820690331992096),(1973,14027432124),(1974,73145768047359490875850769),(1975,133056410042422),(1976,4543695553870128572376666044727432),(1977,1089950282312196145),(1978,1089998111067873369),(1979,73145325262422739022897194),(1980,842260552030011537),(1981,8928940284290255675506),(1982,8929061888627825533051),(1983,8928940288138948984946),(1985,133056410042454),(1986,83019034189894),(1987,644075225155715142),(1988,941312800562167878),(1989,13557522591),(1990,842269348995580043),(1991,4169459600052776476686),(1992,68915671611061580860604555),(1993,914291202797912078),(1994,941318849084194848),(1995,9187564045975227605137),(1996,4243142982560129671199),(1997,1085462078800461854),(1998,1085464828317253678),(2000,945816400256688198),(2007,1121529362351022226),(2011,136905037275306),(2012,8855274888140710928435),(2014,136904298930380),(2015,1121529362283831442),(2023,1089999767047143625),(2024,133056612188361),(2029,1085492869086224588),(2031,517946396431851546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25743698f971bbd 0x1f54086863b06ca 0x1f6c2ba87711922 0x25843df82210052) (w 0xa43ed88151cd2 0x1d3a40ac6f30a52 0x34c442f82330432 0x1bcc01487db12c2)) (q (w 0x166c51588150166 0x14a43b88c910f7e 0x1bce2ca84488a53 0x452294c0030a51) (w 0x135208ac3e1035e 0x138408a43e195ea 0xf8409c8143028a 0xd446f883f719be))) (q (q (w 0x15241d585bd0fa2 0x1f542bf83b911da 0x8d42f685e50fbe 0x17bc6f28c4d046e) (w 0x18e42f786690c76 0x1f6c05985291126 0x45629485f90052 0xc294810d1bb9)) (q (w 0x45608a83651a0a 0x1f4a1f0c10d1285 0x1f540868a9b06a2 0xa241a885bc89ab) (w 0x15245d6839f0da6 0x224c26a857f0772 0x4342f585ed0fbe 0xa43ed87d50f0e)))) (q (q (q (w 0x1dc468280030a52 0xf8431c44e1822a 0x13846fa80031a0a 0xd6a1f0c5290cd2) (w 0xdd43a7830d11b6 0x14a41f081cf058e 0x135208ac1150166 0x17b43b887df1126)) (q (w 0x1604591855f1926 0x1f6c3c3811506f2 0xc05985290052 0x166435440299a0a) (w 0x4564a787248167 0x1e021f0ce730891 0x1a4a26ac3831906 0xf82270c48d0922))) (q (q (w 0x3ac21f0c7910b26 0x1c00285fd0bf2 0x195c42c878e8a53 0x2d9c0138be28abf) (w 0x18044a445eb8d1a 0x14ba334c23517d2 0x2792349c6010a06 0x4f43a146a98006)) (q (w 0x1d3e14e8bee8da7 0x25da3c3c00309dd 0xc0ba819f16ca 0x1f566af847c8fa7) (w 0x2524609805d126d 0x5040b78173033e 0x291a40ac93b0e86 0x1d0c40a86070282))))) (q (q (q (q (w 0x180422348159276 0xa429487d4888f 0x17ac223878f077e 0xa406880050f0a) (w 0x111c5f78780888f 0x32cc00186cb0512 0x5cc0cf81a101f6 0x2d82223c81502de)) (q (w 0x111c00181850286 0x32cc14480eb0dd6 0x1d3a294c709102a 0x1f563c0874f8006) (w 0x1e4c2ba89e91369 0xf8438489990faa 0x21443658785107e 0x111c0a185290006))) (q (q (w 0x21c36943e18e12 0x1122223c3e10112 0x1b4e3c785298b2e 0x1f56223878d10c1) (w 0xe0c40ac62d0891 0x1f4a449c78f0b2e 0xc44987950bf2 0x17ec3e948938706)) (q (w 0x1f4e1c187851126 0x1e4a449cc811e3d 0xa741e483d910b6 0x3041d084890512) (w 0x181c1af836306ca 0x1f4c64087808743 0x2d8c1d087d50e12 0x22404387431126)))) (q (q (q (w 0x1e04001816702ea 0x21436584470fa6 0x17f45b2870907c2 0x1e420b3c7d5033e) (w 0x3043ca8b670c56 0x2c4a1d0c4d108b2 0x114c7c584f30802 0x224043874309a2)) (q (w 0x111c3ea87d30f02 0x17040b3870907c2 0x59c4d78b6682cf 0x1c243ea87d30f02) (w 0x21c0448743088e 0x2e04224416787c2 0x39543ca816716c6 0xc3e987810742))) (q (q (w 0x2243a184470faa 0x59e38483e1010e 0x97c27b840902b1 0xf6600185288743) (w 0x2243a180af0741 0x5bc4518dcf02da 0x59c09781670336 0x165c7a68f8a815f)) (q (w 0x20520b3c785077e 0x108c0b38781107e 0x1bac2cb819d0d96 0x1e145dc8bbf0f1e) (w 0x59e05787890006 0x1e121d0c57514dd 0x2bc3c48003175e 0x1c220b3c16702ea)))))) (q (q (q (q (q (w 0x84475843e19aea 0x50c4558be90bd6 0xf865b283e08423 0x18b41f085fb0da5) (w 0x6641088781107e 0x59c365819d010a 0x1704001878502ea 0x34e43c9416788ea)) (q (w 0x61c6598bbf054e 0x335c38487430dd6 0x3a740b88a27016e 0xc3c280851b9e) (w 0x1e1a108c0af0f12 0x1e2410886cb0846 0xf863c28167015e 0x310461f8873144d))) (q (q (w 0x6440c586eb0e12 0x646057878904ca 0x30fc4398bfd0e85 0xf845df86eb1882) (w 0x99410886cb0322 0x59e0b380af0f12 0x21ca0c8cb5702d9 0x3bc61f8171027a)) (q (w 0xf86014826510da 0x13bc21182110d95 0x2efc0018785030e 0x2bc3c483e10dd6) (w 0x5b407b88728423 0x84438443e182de 0xa413283e116ae 0x2245f6421182ce)))) (q (q (q (w 0x59c014821107c3 0x6745e086ea8423 0xa6433744478706 0x38845f78977052a) (w 0x111c365842309da 0x1e0c3c5838309be 0xa560ba80030e82 0x1e5c05787891092)) (q (w 0x5cc10887851316 0x2240b3802901f6 0x2efc2118d22888f 0x65c0cc86eb0d96) (w 0x2bc3c484470e12 0x1e140b3898b0f2e 0x2eba223c21102ea 0x66437586cb177e))) (q (q (w 0x2bc3c48003032e 0x14a610881750f0a 0x2fa43a1845712a9 0x1c2414a87811766) (w 0x1e5c10884470a52 0x17040b380291316 0x59e05787890f0a 0x59c3ca813b1ca9)) (q (w 0x3de41d680668423 0x7c01385530146 0xa142de874303d6 0x36f46d982a7046a) (w 0x108c21086cb0f26 0x1e14132841716fa 0x17e430080af0f12 0xa5610881670f2a))))) (q (q (q (q (w 0xc0b8817514fd 0x180c2fc88950f12 0x59c3c28795015e 0x8443a18089052a) (w 0x1e2453d80d11166 0x2bc30185f9112a 0x1e54300878f077e 0x8460b389330f0a)) (q (w 0x180c2fc889508f9 0x18043c783bf015e 0x59c49987850f2a 0x67450986ea852b) (w 0x5c4365879302ea 0x105c5be84230842 0x22543cb878904ca 0x1e5405786030bf2))) (q (q (w 0x1e041c181670f0a 0x84614a80d10422 0x2140b8817509dd 0x17e444a87890006) (w 0x2bc0b387950c06 0x111e108829501a2 0x5c4384808916ad 0x13bc0ba818b02da)) (q (w 0x34410884470d96 0x180c2fc8895052a 0x1e2400181670f2a 0x12ac47d40af815e) (w 0x133466984d082cf 0x2f2c0a386b88423 0x7ea14ac1f316a6 0x7cc5a98295046a)))) (q (q (q (w 0xdd41bc800e83f7 0x1b720fdc1e903f6 0x3cb40c4873910a2 0xd8a14ac71902ee) (w 0x7ec7c643118622 0x96c0074447846a 0x14a6176827f18c6 0x17fc19f455383f6)) (q (w 0x18541fb433f85da 0xd5c26884d317a2 0x85476a83310aa6 0x111c08782ed067e) (w 0xa1c0448da4867f 0xc5c16483530d72 0xcfe22381fb067e 0x314418b4553990a))) (q (q (w 0xd6463986b88bd7 0x307a30ac4470592 0x1cfc044866f994e 0x154c30a831706ba) (w 0xcfc0fd87f71b4a 0x9fc1a98b40867f 0x206c6c94553915e 0x2241f587390f96)) (q (w 0x1a3411b856f00d2 0x18564b188031786 0x1ce4369c17f0739 0xd941a982870112) (w 0xa2415186dd0c2a 0x2f0a2a9c1cd0aa6 0x9fc12d825d0ad6 0x1f6c2a9800f0456))))))) (q (q (q (q (q (q (w 0x18244b185ff0c16 0xb0c19f81fb0c0a 0xc22382c90d72 0xc5c29485ea888f) (w 0xa52294c1fb088e 0xd94001839b06f6 0x7ec18b8319067e 0x329c5a04295888e)) (q (w 0x14a411b822b052a 0x181422383170bfe 0x14c35c41fb83f6 0xa560fd82871e76) (w 0x1fdc4cd83751a8d 0x7a40f986b900a6 0x7ec6b98363052a 0x1ce40bf8864852b))) (q (q (w 0xa2404386dd0006 0xa1c13f85a100fe 0x7ec1b28295061e 0xa1c02985a0852b) (w 0xa541ad835f061e 0x11dc43c429583f6 0x18ac11a8eaf0c12 0x20240fd8605101e)) (q (w 0x1eb20fdc295046e 0x71c15742958642 0x5dc38e42af8392 0x1e5441d8812861f) (w 0x2dac11d8af0867f 0x14a65da8b5e888f 0x26722a9c5d509a1 0x1cba2d0c3f700ae)))) (q (q (q (w 0x160447445eb8eaa 0xf142974615839a 0x1cfe1528bc8878b 0x9b23e9c4991e89) (w 0x15743db426d9662 0x112a3eac3a50752 0x112e23e847f08be 0x18ea275c49309d5)) (q (w 0xc8479f426384c6 0xe7a40ac39b0fef 0x38c23f47f78fee 0x21264208448907f) (w 0x21da42dc64904dd 0x190403d885b068e 0x21b61c7802e90b7 0x29c054804d00cd))) (q (q (w 0x1924208404d807a 0x224e4b9856890e7 0x236e1c1829110b5 0x203a476c09b0739) (w 0x258c770858b12c2 0x3d043ee48fb900a 0x5144b284d0924b 0x5441778eb6926f)) (q (w 0xe42fe81210236 0x370c417493b81e6 0x1f324a1c09b0c82 0x24ec37f89430842) (w 0x1fec23a844d0772 0x1fa42ba880f0af6 0x399a4a1c29309ea 0x1fec1dc89f11ab6))))) (q (q (q (q (w 0x1bfc67284b69293 0x399c48c8a06896f 0x2536234863906f6 0x1df46568cfb0dbd) (w 0xdf43d58eed11b6 0x22fc3bc85710aca 0x192432086350c72 0x1f3448c880f0136)) (q (w 0x253e2498aec91b7 0x203c3e6842111b5 0x399a4abc4691232 0x114c35b8957117e) (w 0xa4c4a687e909a6 0xdec235815e917f 0x22fc1fa80511cce 0x286245fc94909a6))) (q (q (w 0xdec5bf863d04b2 0x18f42be8a1892af 0x2240f582868c7b 0x25de2b289d30efa) (w 0x25dc2e882f915d9 0xd941be837f1dda 0x246440787cd0c7a 0x190435b89571cce)) (q (w 0x25343f4846b0136 0x303c1d9826b0526 0x252423488bf0e76 0x3df21bfc7fb09a2) (w 0x303c1bf805d16fe 0xdfe26888bf0e76 0x18f63ee82f9167d 0x2fc4ac86071a79)))) (q (q (q (w 0x1e5245fce67099a 0x258c2fd86090c7a 0x53427a89430ade 0x399c2b688bf0c72) (w 0x134c607873b0526 0x133422280bf0d6e 0x1e5427a863c8adb 0x17ec31c8609029a)) (q (w 0x21d46e6463d8526 0x1934320860d05f2 0x3ba245fc7dd0c92 0x1e546c786ff006e) (w 0x3ad427a88bf0bfe 0x18d41b2837d029a 0xa4c3fd86410c72 0x18f422d846b0ada))) (q (q (w 0x1adc266844512b2 0x134c05f8c0f0e76 0x18f601c811e8adb 0x350c3e68a230b49) (w 0x15c42ba880f0bfa 0x192432089630ad2 0x181c733856d0526 0x28c436f456d8ada)) (q (w 0xbfc1a28d8e917f 0x193432080d30646 0x12241e18a0a9287 0x24cc4a186ff01e6) (w 0x132c39d86071262 0x250e23a8293025e 0x203c5118d430b49 0x17f453783a10ae2)))))) (q (q (q (q (q (w 0xa4c32486410c0e 0x13442268e670f9a 0x1f341f887ab1286 0x89a2d2ce670ada) (w 0x169435b89438266 0x1fa40cc88be8b4b 0x2ec46d7816d00d2 0x2ec3e682930c92)) (q (w 0x13441bf83af08b6 0x12dc0d18cca917f 0x1bc43944b78c4a 0x1f3414984b70dbe) (w 0x2d405d84450fba 0x13441bf83af08b6 0xfac2d288bf0e76 0x29041d044b78ada))) (q (q (w 0x21ce20b8a23101e 0xa4c1bf83af096e 0xdfe2d28e670f9a 0x3e8225bc3af10e5) (w 0x17ec4028873877e 0xbe453f48bf8c92 0x1b7c31287e9117e 0x192432084b7199e)) (q (w 0x1f341f582930136 0x3bb225bc7dd1cce 0x17d436f877d182a 0x236c667806900f6) (w 0x1f341f586491eae 0xfc43fd83b90ef2 0xaac77648bf9cce 0x1fa44f48d311d22)))) (q (q (q (w 0x105c51184f3101e 0x1adc25b8779117e 0x4bc09984cb0e76 0x15b43e685a506fe) (w 0x34c2149ce670526 0x10843d489e91bce 0x105c7338a951de6 0x1ea459884f286ff)) (q (w 0x3afc21184251de6 0x105c3d18e6706fe 0x2c5c2848afe86ff 0x1e6a25bc3b307e2) (w 0xdfe73384b706fe 0x3bf473b817b12e9 0x2704761812f1d36 0x281c43888611376))) (q (q (w 0x246421d8cdb034e 0x399c3d184b70772 0xcc71e8f568adb 0x13d421d843d1bce) (w 0xdfc324814d02a6 0x134443e846d0f36 0x12dc1dc856d08d2 0x16960e787a31cce)) (q (w 0x3bb221dca070875 0x10ec2fa8f390b4a 0xee43bc856d08da 0x15b673387a3096e) (w 0x1696698821910bd 0x17d67618e851e35 0x134477e814d0246 0x179423485f108e2))))) (q (q (q (q (w 0x217e72f8217042a 0x3bcc42f89730c69 0x1ea4324864109e6 0x397c1448e670b4a) (w 0x217c4b989dc90bf 0x1ea432486410512 0x217e7338e5f0b4a 0x2ae40c182e10221)) (q (w 0x39dc27b85651de6 0x4bc099814d099a 0x19344ee8ba708ce 0x1e6c3a287a10296) (w 0x217c72f85a50f52 0x12dc1dc837f0ada 0x1c1245fc7a31cce 0x20c08d8ebf092a))) (q (q (w 0x7ac65982850036 0x60c22682e10222 0x4bc0a88e7708e6 0x52c326864110fa) (w 0x16a2239c7450f42 0x32b408884958522 0x114c2b2825f1106 0x11cc26884d308d6)) (q (w 0x193432085710c66 0x397c2d287a90c92 0x11ce149862d1cce 0x298403480a51d7d) (w 0x54c1f58e771eae 0x11a426884cd025e 0x1e6c32484730c6a 0x217c72f85a50f52)))) (q (q (q (w 0x399c25b83b906fe 0x22fc2798ef30f46 0x11ce149862d0ada 0x15944e98d610221) (w 0x11a422986351106 0x5d40a684d109a6 0x16943d4885f08e6 0x193432083651cbe)) (q (w 0xdfc3d184b70772 0xa4c316856d1cce 0x44473a8f5688e7 0x1e6c324864d1572) (w 0x13343d485651112 0x15c42ba812f0266 0x18e431d8ab708d2 0x12dc1dc837f08e6))) (q (q (w 0x1e8c73386490c82 0xa021bfc2930c5a 0x2cac3d4428183d6 0x192473a82e10822) (w 0xb863cd87450f42 0x3b0a239c11b1d85 0x17fc09187811b1e 0x18d453786210c3e)) (q (w 0x5440a6803b1cee 0xebc320887d025e 0x18b472f836506fe 0x1c7d7403b8526) (w 0x363c2394123875e 0x378c0ab878107ba 0x1ea4210841100d2 0x97c02082a31a56)))))))) (q (q (q (q (q (q (q (w 0x48c0e380bb016a 0x29bc2a582e10222 0x52c324864d0c82 0x397c1b283af075a) (w 0x134c3cd83eb09a2 0x60c0b18e670076 0x18b41bf89db1de6 0x17fc3c040418526)) (q (w 0x19040abcd8f0297 0x10c5858de885c3 0x71c05d82e11d86 0x1040aa8a6f0246) (w 0xdfc1d783ad0f46 0xec2688e5f06ca 0x47a020c2930c5a 0x17f422d80bb016a))) (q (q (w 0xeb40218b0b066e 0x1e8c5378123875e 0xefc26e4155875e 0x36bc3d287811de6) (w 0x3a6c30f85fb0bfe 0x18d45378fbf08ae 0x554761879b075e 0xec26880411cee)) (q (w 0xa4c316837f1cbe 0x1060978a188077 0x56c03281a30be9 0x3bf2032cefd02be) (w 0xec31d41558bea 0x57e320882e8077 0x122c17c80f3023d 0x57c210879a85c3)))) (q (q (q (w 0x19443e803905c2 0x10473b84e90306 0x6944ed4039875a 0x19401c8ef280cb) (w 0x399c2ba87a90ef2 0x18cc2f282930c5a 0x17dc17b82f10076 0x55201cc37f075e)) (q (w 0xe42f282930c5a 0x3afc14e882c82ab 0x3bcc4ed81a702ea 0x3bf401c8ec302aa) (w 0x1ea41bf864d0c82 0xa4c3168e670aea 0x194c3c040398076 0x276c0cd85ff1cee))) (q (q (w 0x17ec3d241558c82 0x17f474d8a1b077e 0x3bcc3cd8ec30c5a 0x1ea41bf803902aa) (w 0x18b4733803b0aea 0x334268415f8526 0x57c73b812f0082 0xdfc1d78779075a)) (q (w 0x17cc01d86331cce 0x21cc74d40418072 0x48c2fd85fd0f4a 0x3bcc3cd84210082) (w 0xe42f98eed02aa 0xdfc3bc87a30c92 0x399c01d85750f52 0x18e401cc2930c5a))))) (q (q (q (q (w 0xeb4414893a8083 0xc6c29c40cd875e 0xe741cd82970642 0xfac3cd8a671452) (w 0x1e040668e9b15fe 0x21f40a8814d10ea 0x1d143d1864d0c82 0x397c1b283cb075e)) (q (w 0x3360328ef30306 0x32b430884411e9d 0xf0c303827f005a 0x115c44181eb01e6) (w 0x444666848b05f2 0x48c2b2879b13a6 0x60c06684d109a6 0x397c02180651de6))) (q (q (w 0x1934320804106ca 0x1ea42b8837f0f46 0x18b4733803b0aea 0x2a1c77e40438526) (w 0x5ec32686410bfa 0x55c77e40659d86 0x5ec0328e9b12ea 0xa4c316864106ca)) (q (w 0xe431c80431d86 0x10e0cd89da8073 0x26740428cfb1d7d 0x442032c6490c82) (w 0x3bcc21080650226 0x1e6c0208e5f0086 0xe473b8c0f0aca 0xec2b885750f52)))) (q (q (q (w 0x399c149862d06fe 0xfac45e40398c9a 0x1060d284f68077 0xca43ca85ff1025) (w 0x190403d8b9080cb 0x5562968962819b 0x83434641578d1a 0x1e520afc2370506)) (q (w 0xdec743429391d6 0x193432089aa85c3 0x74c0e78da686ff 0x19243268b5c88e7) (w 0x137614886411ece 0x12fe25c84bf0bd1 0x312a2b6c37b1519 0x17144ad45f58476))) (q (q (w 0x2e40b946118c82 0x17cc2bd8d768ca7 0x208219ac33519aa 0x5fc7b247a38c82) (w 0xa843ae482d8cbe 0xb0c64d827f10bf 0x22f66b587389113 0x39fc37a817b0e5d)) (q (w 0x236e5d4847a917f 0x15e654b81a70af1 0x95e05182570481 0x112249dc2910e71) (w 0x1f2a4a4c003070e 0x4d47b1494d8522 0x4d60ba8c5b108a 0x1f9a4abc07b0e69)))))) (q (q (q (q (q (w 0x1f9a1f3c3e71a82 0x8dc2b5495b8b1e 0xf461e8853892e7 0xba29cc3870edd) (w 0x1dbe29c8385015e 0x3c524bbcd010d19 0x160a4c5c13f046a 0x307c3e384ff17aa)) (q (w 0xd643e68d490c12 0x7cc14386050442 0x1944326813b17d6 0x1e6c4bb87c90f8a) (w 0xbc29c876f0706 0x13ca2c1c02f02e6 0xebc56b85b9161e 0x2b5453747c58766))) (q (q (w 0x17fc1848f8b111a 0x238409d8c7d0c0a 0xe0c3cd85830112 0x22cc3b78539005e) (w 0xe0c3cd8539005e 0xe0c4c5879a8b07 0x160c07c80f511c2 0xbe01785390ede)) (q (w 0xbe01781631b49 0x44229cc49309dd 0x2b0439545839a4a 0x25de78687ce8edf) (w 0x61439b8d3f0df5 0x2c4a4c5c17502ee 0x26665868a0108d2 0x127c552499b8c16)))) (q (q (q (w 0x1adc190863d1162 0xee41d580590fd2 0xbc450a82f706ba 0x121c240845705ea) (w 0x26645e8850b08d2 0x26c0e28b0d1402 0x266c3ca88131cce 0x2bfc5978b1280b3)) (q (w 0x1642fe861d0be2 0x339c56a85ce80b3 0x119c15d820f18c6 0x18e42fe85b71626) (w 0xa942de8ae30c6a 0xd5c062420f8a8e 0x2c541078c388577 0x16de02c8e67163a))) (q (q (w 0x2c421e3c2a5078d 0x173e15282bb17d2 0x134c2e78a3b07ed 0xa9415d85b7161a) (w 0x16431c83791872 0x16431c45b79cce 0x16673385b706ea 0xcbc01b833d043d)) (q (w 0x3a2c6c686ff0ab6 0xefc0a18e4f00f6 0x399c3248dff1d62 0xcf600380051016) (w 0x11ac4728aef09a1 0x15241dc8b59023e 0xdc0788317043e 0xcf46d3455b865e))))) (q (q (q (q (w 0x24cc4008615047e 0x16408886090c16 0x183c73382fb0c9a 0x7bc11f8da6867b) (w 0x183c304833d0c2a 0x156a19ece6700b2 0x1bfc6d38b0d03de 0x18542948499047e)) (q (w 0xcf4304860b1266 0x193402c8111038a 0x17fc4098e6705f6 0x1b47678dfe867b) (w 0x21c450886df09e6 0x193402c8111038a 0x14a44ba88b08a53 0x156e30488011c9e))) (q (q (w 0x3c5435b8ead1155 0x156c4aa814312ca 0x18543f4823f161a 0xcf4304804f1266) (w 0xbec2ff88130136 0xcf602c8e670c82 0x1d1c2adcb9d05a9 0x259457d85b780ba)) (q (w 0x173e4aa81431f16 0x134426989650b6d 0xd5c6a982408b6f 0x319a2dbc5b7028e) (w 0xbac46248e583a6 0x16dc47286391aa2 0xbae7338059067a 0x190417583650a09)))) (q (q (q (w 0x26c19e87950c9a 0xebc3b5433d9026 0xee45ac87d88b6f 0x16f42dc84070b6e) (w 0xbac1bc8c390a8e 0x190404d833d163a 0x1640888e67038a 0x193c3ca42eb8c9a)) (q (w 0xbac144809b0c82 0x17fc5c18812867b 0xa2404d8641067a 0x390c400433d85d6) (w 0x19340888dff0bf6 0x1e5402c82eb0512 0x193432089708b6f 0x1e5417582890136))) (q (q (w 0x33a2dbc5b71026 0x6bc090811916b2 0x85c10a800701e2 0x369c239804f0556) (w 0x2f14294823f0fd2 0x2d7c4008813161a 0x18242ff860b1266 0xcf437f85b705f6)) (q (w 0x444733864102c6 0x6be02c82eb0c9a 0x5b4279811f0361 0x3c5428682ab042e) (w 0x2d6431a8da70612 0x11ac4ac823f16be 0x2f143058965160a 0x193408885cf12aa))))))) (q (q (q (q (q (q (w 0x399c0d7873b0286 0xeaa02cc05905d6 0x51c35b41af9376 0xbae4858a00842f) (w 0x1ec6ff433d961a 0x349c319835a88e7 0xeb45458a6f17ae 0x23942c34529875e)) (q (w 0x24b429445b79a4e 0xbec7338059000e 0x14a423a8fce8a53 0x182c7e84529875e) (w 0xb52294c5290f2a 0x143a3824103a6 0xc8454f45cf800e 0x19042e685b71026))) (q (q (w 0x14a404d80590c9a 0x193e7338795038a 0xde41ab8cad1871 0x33543ecc63b0ed7) (w 0x393c53086df14de 0x37fc758895507d6 0xecc59e845b15fe 0x1644078e670c9e)) (q (w 0x198a327c007000a 0x116c4aa8e4f0522 0x399c32083b3167a 0x1c04d8059101e) (w 0x50c2e78afa8cc7 0x173419f45cf800e 0x193432781110cc6 0x14a404d8059101e)))) (q (q (q (w 0x394c26e464f838a 0x1644078e67067e 0x444003809b08e6 0x399c2e78e4f0c9a) (w 0xc342fe85f688e7 0x18d400383b317ae 0x399c32784d30806 0x18e46a1891c8cc7)) (q (w 0x2c7440983210c0e 0x164407864106ea 0x2476733864f0f2a 0xd943b58f7311d9) (w 0x17dc32686410c72 0xecc2398059101e 0x17f4331891d1cce 0x14a432782eb0c9e))) (q (q (w 0x11ce30582eb838a 0x298436f89970fb1 0x2bfc0a183eb1c9e 0xecc2398eb1167a) (w 0x1c0028059101e 0x3512239cdff1cce 0x1641dc8a01089a 0x11cc0e28529000e)) (q (w 0x193e03d84dc88e7 0x50c31d8e4f06aa 0x37fc3058eb1167a 0x1404d8059101e) (w 0x44473382eb000e 0x2802175c64d08e6 0x4444078dff146e 0xbac1dc864d08e6))))) (q (q (q (q (w 0xbae02c81c50a52 0x2a2a239cd350d6d 0x16426882cd17a2 0x7140a3877b039e) (w 0x399c175826508e6 0x2a2c285836288e7 0x134426982cd00ba 0x17fc2394529828e)) (q (w 0x85e0a2821688e7 0x399c331c265126d 0x17323b5c2eb0d6e 0x8c41b047d9859a) (w 0x323c6a648ed86f2 0xbac10b858719aa 0x1dac3ec83ad08e6 0x1f660e28e6700b2))) (q (q (w 0x1f640e982d511d9 0xbac10b876b0016 0x11cc19f84731cce 0xcfe04d8059101e) (w 0x1dec16685a109a5 0x85c0e28be9046a 0x193419f811105d6 0x2db436f42cd9cce)) (q (w 0x20045118f48867f 0x19246ff85fb0c3e 0x134c1f58059101e 0x114c2fb83151cd2) (w 0x1adc26880c1061a 0x399c1758217059a 0x2a2c59e863488e7 0x399c18a805908e6)))) (q (q (q (w 0x16617582cd0d6e 0x17c431d8b3d1625 0x11d41bf82cd8c72 0x266459e858685d7) (w 0x11ce23a86390c76 0x74c2fb86b315c9 0xbac1bf863908e6 0x17ec40042eb9cce)) (q (w 0x2c69a437f9b6a 0x168653988b088e7 0x20341b2864d01e2 0x187e02c862b0bfe) (w 0x1ace18b83551d61 0x71c0f7860b0c3e 0x18ac1bc8c4508e6 0x11ce733837500b2))) (q (q (w 0x262c0bb81431c9d 0x164315837b0e2e 0x10e436d461f9cce 0x119c17584f3051e) (w 0x1f9429484d11626 0x51c6a688d507e6 0x39a430f8473000a 0x2034320860b0c12)) (q (w 0x44402c862b0bfe 0x1342175ce670c9a 0x29644584473889a 0x19041758319065e) (w 0xde462283650c9a 0x399c1bd871706ea 0x285a175c0590c56 0x3c435945298592)))))) (q (q (q (q (q (w 0x7a41978529038e 0x14a411a8f8c8a53 0xde462282eb03d2 0x399c1ba80590c56) (w 0x193430f85a10c16 0x18ac2ff880d06ca 0xc7c52c42eb80b2 0x1c5c1b2864d0c82)) (q (w 0xbac3c88e6706f6 0x34ea294c0590c56 0x25547c58965191e 0x1f922d0c1430b9e) (w 0x173e0ba818d0686 0x161c0d782bb08e5 0x18d42798a530a1a 0x28122c3c379095e))) (q (q (w 0x193440683210b9e 0xdec38b8365038a 0x1bec17587911cce 0x173e02c862b0a52) (w 0x19044048d390f91 0x18ac1bd8717031a 0x83a30fce6700b2 0x151c15285b90c66)) (q (w 0xdd41bc8c450c3e 0x173c02c862b1cce 0x50c3908e4e841f 0x24dc4008afb077e) (w 0x17f4734823f0bf6 0x173c17587911bfe 0x18ac1078e6706f2 0x1bc464420f80b2)))) (q (q (q (w 0x39a43e480e3077e 0x67c20b8e4f0bfa 0x13d427986db1002 0x1f9426088710bf6) (w 0x71432485cf041e 0x14a437d82eb0f22 0x1172107c0590c56 0x336a11fc649077e)) (q (w 0x17f42fb83af067a 0x71411f80290b0e 0xbac3c88e6706ea 0x16431585290df6) (w 0x1f24107848b09e6 0x141219ec0590c56 0x161e326845d8c82 0x39a46ff842306fd))) (q (q (w 0x1f942c3880d0bfa 0x1e441b286db067a 0xcf602c862b05d6 0x13822a3c5470b79) (w 0x151c4048b29084e 0x1edc3ad87f1082e 0xf045948808884f 0x109c276837f1c42)) (q (w 0x1244432839b0636 0x193432085fd1cd2 0xd943db875b0fe2 0x1c5c1ba8379188a) (w 0xbac3c88e6706f6 0x18ac3f2820f0916 0x141440643c180b2 0x193432083c1084f))))) (q (q (q (q (w 0xa8c175879106ca 0x1643158379188a 0x7144388e6706ea 0x16431585290df6) (w 0x161c2fd880c8783 0xd941e0833d1002 0x16431582eb0f22 0x2d2c05a8dec867b)) (q (w 0xaec2688be908b6 0xa8c10f86290be2 0x17f467b8337007a 0xbac1ba8379188a) (w 0x83c24585290df6 0x37fc03786db1cce 0x164315833d00d2 0xd943268641084e))) (q (q (w 0x16431582eb0f22 0x315c07581c6816b 0xdfc6ff433782e6 0x108c249880d1cd2) (w 0x27e422b87e51cd2 0x1afc6ff84d10db6 0xcdc0348089010a 0x2d4727814317d2)) (q (w 0xbac1ba8379188a 0x16431585290df6 0x1b6a05ace67041e 0x6340c487e510e2) (w 0x2fdc72743378e2e 0x190443885a10db6 0x2d408882eb06ca 0xdd429486fb066e)))) (q (q (q (w 0x1643158e6706f6 0x117219ec64d038a 0x1934175879106ca 0xdec29486fb066e) (w 0x71402c862b1cce 0xf062fe880c86ff 0x109e02c862b06fe 0xecc2f88e110b99)) (q (w 0x1a44085445d875e 0xee42d083f91c9e 0x1edc3ad87f10c82 0x1934088879106ca) (w 0x1f94734848d0922 0xdfc406842708ba 0x122c19b80b5067a 0xbac29486fb041e))) (q (q (w 0xdec1ba8379188a 0x71473380590c56 0x2034213845d1f9e 0x1bec107848b06fe) (w 0xdd41bc8c450a52 0x71402c862b1cce 0x42e07c8172816b 0xbae0a1820f8112)) (q (w 0xca427285c311ed 0x193432088b11da6 0x393c02c862b0c92 0xcde7348e670286) (w 0x203419b832b1db1 0x35440f9860b0bfe 0x51c0a286bf03a6 0x18ac73380b506ba))))))))) (q (q (q (q (q (q (q (q (w 0xcbc18b433d80b2 0x18ea0f7c0f103de 0x1afc1ad81ef1d6a 0x7be1ae8147028a) (w 0x17fc30583371019 0x2d419e81ef06ba 0x71473380590c56 0x2cf42858a0083df)) (q (w 0x2d431d8639059a 0x3b2a0f7c60b03de 0x13d427b846d1c6e 0x2d94552880c859b) (w 0x122c25784ad066f 0x4e438b817703de 0x50c72780590c56 0xeac2db433d9cce))) (q (q (w 0xcf45298a01089a 0x2d4733863b03de 0x2cf4500433d838a 0x51419e837f92b2) (w 0x2d431c8e670c76 0x18ec0a2837e867b 0xdfe05a86391cce 0x122c2588829066d)) (q (w 0x1c5c0bb81ef038a 0x393c02c862b0272 0xcde1bf8e670286 0xbc437d80f30c79) (w 0x179440685f71212 0x11341dc83370bfa 0x7bc3c881c5179a 0x18ec0a281470d7e)))) (q (q (q (w 0x4e405a86390162 0x18ac19e87e51cce 0x7bc2db837f00b2 0x2c673380b50c76) (w 0x29405180310359 0x19243208cfa814b 0xe7c19083c0838b 0x1b6c04180a50512)) (q (w 0x35446ff8421038a 0x1614203857f1012 0xcf43f2837f0162 0x18e42b8840b17ae) (w 0x2d432686410c76 0x51c35f81ef0f22 0x4e438b8177028a 0x50c72780590c56))) (q (q (w 0x3042ad40599cce 0x399c02c84d106ba 0x1e7202cc1ef016a 0x183c21784931e02) (w 0x2c606a89fc814b 0x1a540c1862f0f3d 0x1b3431786da816b 0x7be302805881ab)) (q (w 0x17b422884a51755 0xc8430c42f180b2 0x101c31a85e5066f 0x190473782f10772) (w 0x122c4ed81ef1ce6 0x2702178c88f09ea 0x13d444782f113aa 0x17e402c42f180b2))))) (q (q (q (q (w 0x11443018baa867b 0x3521bfc0590bda 0x2a2c1a883c1832a 0x2802213c407111e) (w 0x109c20380590baa 0x124c19b44279e06 0x16432086030052 0x18d42f28f031ce6)) (q (w 0x1ac219bce6f084e 0xcda213cc651d3a 0xbc40f7833d06fe 0x18bc38b433782ea) (w 0x3104213445d8e16 0x62c06a81871d8a 0x5e60ba81791ce2 0x61e031805f07ed))) (q (q (w 0xaac040807d055d 0x61c05480a10546 0x38e47208e65007a 0x2d4738812f181e) (w 0x16451f84e902ea 0x2d61e0817908ba 0x2d605a81931d89 0xcdc05a84f71e05)) (q (w 0xdec52a40b582ea 0x843a881be82f3 0xd8c0b6816f00aa 0x62e0ba8c5b0286) (w 0x29244bd887109c5 0x5e40ba818b111e 0x4a479140b5816a 0xabe32f89d28317)))) (q (q (q (w 0xe52059c38d0165 0x166c56243378cba 0xf062c68f8e872b 0x215a213c8b5005d) (w 0x1964027446d8b16 0x12c61c38854809f 0x1e8a270c5ff1929 0x145c4db44e582fe)) (q (w 0x145e40d8c368a17 0xba294ca4b0221 0xe0c5dd4547947a 0x9be1c8826e8ab7) (w 0x11921c8c39104e5 0xe3c180446582ea 0x161e32f89e08b0b 0x2bda2d0c1d11521))) (q (q (w 0x143c25045b7876a 0x68e0d189a88943 0x27322e1c38310b5 0x74409145cd8cbe) (w 0xcd60eb83348247 0x179a25fc4c1097d 0x3bc42145cf8cae 0x187e09f8f908bcf)) (q (w 0x30a32cc3871c0d 0xebc21d40c3874e 0x111e00584468877 0x8920e2c4250389) (w 0x196c22442258cc2 0x19763e28a6e8cb7 0x13a1c4c3890a6d 0x163c258404f8c1e)))))) (q (q (q (q (q (w 0x198632b88588963 0x3ab22c3c17f0b0d 0x12b40b34695828e 0x187e043861e82cf) (w 0xa221dc3b30875 0x1ec08846b18c06 0x1d4614483888d67 0x20fa3b5c60100b1)) (q (w 0x3ac639477b877e 0x18d428684f28f47 0xa1423d848b19be 0x154c5d5844508ea) (w 0x9c068847500b2 0x40402c85f902e6 0x22840b981ef08ea 0x11640df450d82e6))) (q (q (w 0x143404487c589a2 0x50c1b1823500b2 0xd8c1bc82008a1b 0x7bc28681431412) (w 0x17e432c420188ea 0x44454c816f033a 0x7bc02c864d0c82 0xde41b28201016a)) (q (w 0x14360a183631412 0x143411a87a30f89 0x80402c814306c6 0x143609788fc8403) (w 0x19663268641128d 0x303c0ae81870809 0x61e0e6812f032e 0x134202cbad01a9)))) (q (q (q (w 0x73473784f71666 0x1363268c3f0222 0x13417883dd0989 0x7bc73980b50236) (w 0xa02026c37f01d6 0x2eb408842818112 0x1340ce80d50502 0x19644618187019e)) (q (w 0x2d432681cd0486 0xc841bf8007000a 0x1360f78e731cde 0x61e737819d0809) (w 0x46406782631a39 0x61e0758007030e 0x3a3463688591d11 0x13141eb802d03ee))) (q (q (w 0x31a406780a5023e 0x11d432080890a1a 0x98e73780eb000e 0x230c13181870221) (w 0x193402683391cca 0xc841bf8475016a 0x7bc1008e731cde 0x122c1b480a4809b)) (q (w 0xa741168e88830f 0x39945d6839f0222 0x7c018803701aa 0x2d43268641009a) (w 0x7bc7398321000e 0x3a3201bc2011cde 0x61c23c83bf0c02 0x1114735805908ea))))) (q (q (q (q (w 0x39bc01b85ef1756 0x17e4100847500b2 0x190447b403780b2 0x3d1c5d5404d863e) (w 0x39bc77f804d0bca 0xdc76280d7067a 0x804739847500b2 0x2b9c333403783de)) (q (w 0x61e3a28883009b 0x18bc3ad804d0d7d 0x3d8406a404d830e 0x61e3268299051a) (w 0x65c607805702d5 0xdb4441845d026e 0x18bc3d0422d86ce 0x124c4fe42638fe2))) (q (q (w 0x1edc31787988503 0x9340c3804c8533 0x1934320839b073e 0xe6a026c29904c6) (w 0x394762804d045a 0xa0406880d701ba 0x1934320844508b2 0x2eaa026c32100b2)) (q (w 0x164249804d0d0a 0xc8401b8475016a 0x7bc1008e731cde 0x17bc09e8a34809b) (w 0x1645d584d109ce 0x67c1788be081bb 0x3b1477f8d8281cb 0x3c0c06e844501ca)))) (q (q (q (w 0x7bc7398475009a 0x1642fc80370402 0x13617884f6806f 0x3a22058c4990161) (w 0x11ec24583ab0b0e 0x2c476281a901aa 0xa04781804d111e 0x38c02c844508a2)) (q (w 0x39cc19080371ce2 0x1004500404d83de 0x122c05284cd09e6 0x179430c8475009a) (w 0x183c190804d1756 0x39cc23a80590c82 0x17e4737404d83de 0x1452026c059009a))) (q (q (w 0x1f3a052c37906ea 0x1cf422280b18ef6 0x201c0f78797006e 0x37602c833d0c02) (w 0x352a072c3ad1401 0xde41ab8187995a 0x1bc31d81110dc2 0xee40748b1f00f6)) (q (w 0x1af43e783bf01ca 0x154c4038147028a 0x2eac2f785ed0c02 0x3742fc87ff0e7a) (w 0x11d402c86490c9a 0x145a06ec04d006e 0x3a6300807b055e 0x3a408889f70575))))))) (q (q (q (q (q (q (w 0xfac2008365143e 0x180458f84cd0c76 0x1904072860f0772 0x17b428d80b50c9a) (w 0x183c23a8bab0aa6 0x136026805901ba 0xc845008b1f1545 0x7bc326804d0e4a)) (q (w 0x13606e8037016a 0x1282072c3210e49 0x18641cd83d305ba 0x6d414582910c2e) (w 0x38c2c288d90eaa 0x80614584a081d3 0x93428982e30e91 0x6d446c80e90736))) (q (q (w 0x3a6071858503ba 0x1abc33b850f08c5 0xfe407481e50cfe 0xd9416e889d0772) (w 0xe6c00c83bf0406 0x36443aa847f073e 0x123c071864d0c82 0x20fa00ccc33092e)) (q (w 0x2d42e080190746 0x134228844501ba 0x21c479a401980b2 0x122c44a8a5b0756) (w 0x183c23c878d08ea 0x1b2c2c3879281d3 0xefc300878e83bb 0x192400c80e903cb)))) (q (q (q (w 0x111406e803703de 0x6602c804d08a2 0x3a606e80b51549 0x80e3c98aed0f11) (w 0x296c43883ab03b9 0x7bc074848b112a 0x114406e860f08ea 0x641d88059009a)) (q (w 0x1642ea8a8a81d3 0x77600c83ad009a 0x20fc1df86010fc5 0x114422281dd0756) (w 0x641d88059009a 0x374249848b01d2 0x13422280e91866 0x1ce441386c48033))) (q (q (w 0x1b9439783ab10e2 0x2a9424584990926 0x193432080190e66 0x114406e8037016a) (w 0x3c1200cc059009a 0x122c44a86130756 0x183c190878d08ea 0x3a60f28478806f)) (q (w 0x3a201bc321006e 0xc840268059088a 0x22540f780dd0032 0xc843c6803710e2) (w 0x134228844508ea 0x643078b6500b2 0x382200cc1ef01ba 0x1b443e58037853a))))) (q (q (q (q (w 0x13cc4388b431242 0x223c3e086f11cba 0x193424584990926 0x183c05a81ef00b2) (w 0x2a92026c01901ba 0x183c05a81ef1cba 0x66026801901ba 0x13602c81ef0d62)) (q (w 0x16fa05ac44d035d 0x10b47ed40dd8a92 0x3a627b888f1606 0x1e7a0d7c0710db9) (w 0x2e743ae41dd9e42 0x1bb419487ac83cb 0x34e0698584845b 0x936003800b0115))) (q (q (w 0x316a131c07b04dd 0x191a0aec17502ba 0x39439e4281853a 0xa5614a878081cb) (w 0xbc63c983211021 0x1cf21bfcd250fcd 0x1b1c6a043d793e6 0xa7436243dd8822)) (q (w 0x39470443f98e72 0x88413744019b4a 0x10b66ce872e880b 0x11763e589770de1) (w 0x100639c82910801 0x1f2a089c5710225 0x2e7a231c73900f6 0xa9442f448f8bde)))) (q (q (q (w 0x1f3c2cb8806898b 0x5141678b3689cf 0x146e74187ca8a27 0x15263c780e30e69) (w 0x2c2c23e80d71d85 0x18b43ca45bf8916 0x2c5c2df45d58f02 0x7440ea8eec8b7f)) (q (w 0x16fc2ea41d183ae 0xefc02c88a903a2 0x3bc42ff85fd0052 0xe20eaca5d0bf6) (w 0x1622dfc0591976 0x63438544b7896e 0x18be2df809b0c5a 0x128a323c5f30c71))) (q (q (w 0x28841ce44a38a8a 0x1d8c3fc871b0a8b 0x196632686410f76 0x1c2c32686410a89) (w 0x18b43a287990f42 0x3bdc2a883cb0cb2 0xbb43148a5d0946 0x164317864706ca)) (q (w 0xb6c0e785bf03a2 0x17ec45481d50be6 0x3d6c1de8d5c8947 0x17cc2fd84a31de6) (w 0x17421dec1d5039e 0x13cc20b83df155e 0x7540e886490c82 0x128e2988ef7096e)))))) (q (q (q (q (q (w 0x17442b88a2914b9 0x14c477b84b703a2 0x15aa251c4a31de6 0x3bb42be861d10ba) (w 0x128c2a1854b12c6 0x2cb2251c3bd00b2 0xef477685438afa 0x33a4779454580b2)) (q (w 0xfac3248a67081e 0x3eda2a8ca5d077e 0x164776857d0a8a 0x188431c4545877a) (w 0x15142df81cd159e 0x3a6c2a88afe8a8b 0x17ec2fe85f11de2 0x3bdc25185450c52))) (q (q (w 0x26f431d41d583aa 0x7542ba85d115b2 0x74425b85bf077a 0x62436a41d180b2) (w 0x148a0eace510e22 0x10843d443bd8c92 0xc40ce811a8947 0xfec1d285ac8a47)) (q (w 0x17e40e84545881e 0x1f2c6da880283a3 0x30cc64b85488aa3 0x11e4083847b08f2) (w 0x1f1c4e487ce8a93 0x192432085a90842 0x16b60cb8a268afb 0x17c637283290e79)))) (q (q (q (w 0x18762498603085d 0x18be14f82a3189d 0x2182323c37b12f5 0x1ccc43846598272) (w 0x19fe02c84488cef 0x2c82342c1f7050d 0x10ea357c0830062 0x26e221dccb10872)) (q (w 0x10ea358c62513b6 0x10ee54b8d131376 0xa2363c5991291 0x165c37847498c0e) (w 0x1f162998c028eb7 0x46a3e4c3bf1c31 0x1d52177c12105de 0x14f42c147d98646))) (q (q (w 0x1c322c1c0030dfa 0x126450947e586d6 0x15d453685a08fe3 0x20060bf86ca8b43) (w 0x33ea404c2a51c19 0x2d946924827884a 0x215672e8f509087 0x16400181431095)) (q (w 0x18ec12c835f1632 0x182423b425986f2 0x2c6431d858104b2 0x1b9212cc60506f2) (w 0x20c2425c73d0932 0x1faa42bc47d081a 0x63438086e110e2 0x21663ff81850312))))) (q (q (q (q (w 0x216e3f581950dc1 0x13242eca1106d1 0xffa42fc059058e 0xf4c2d5486587a6) (w 0x1b8c0c686f4913b 0x1c460c287108dc7 0x1e22458cc990f21 0x14242b745eb8bd6)) (q (w 0x230e2cc8822916b 0x36cc61f80e716d1 0xab2464ca251b9e 0x2d9a46acd310b4a) (w 0x289c42248ed909e 0x29ba47bc17503aa 0x1fbc5898331167a 0x282426882ed08a6))) (q (q (w 0x5cc3028adb0852 0x1ad463e813b0592 0x1ddc4598c9f0c16 0x36941c187a5070e) (w 0x1e941c3877705d6 0x10a664f8da50706 0x1ce2022c21d0089 0x1c9210ec6dd02fe)) (q (w 0x1b5c35547ef9002 0x1b5e0bd817f0d82 0x3e52400c0030a71 0x366451348fd8926) (w 0x119c08d4909825e 0x94e1298256923b 0x1f8a0f2c88f03c9 0x95e3eb88070a72)))) (q (q (q (w 0x252229cc8310fd1 0x3a5c4124831903e 0xc1488cbd0b9e 0x60c3f345cf9e5e) (w 0x173e2e789378e72 0x1a246aa832b062d 0xcae1958e3e928f 0x247216bc60505ad)) (q (w 0xb5c18b491d88d6 0x25961488d1085af 0x25c608f81cf019d 0x7cc11582a104fd) (w 0x1ccc0bb871292ef 0x1cce0bb86ba8e27 0xd7a4c5c59b1291 0x3e469449999bde))) (q (q (w 0x26a60e789ac9337 0x19824d5c5331cad 0x1f40b549ad8926 0x8d45bb49b58256) (w 0x26d24dbcd030c3e 0x2bc41549b58332 0x1a3404481c09057 0x26e65b38adb1396)) (q (w 0x5bc45180891105 0x232e04488ca938b 0x373a4e6cdd706c5 0x67c69f49d38342) (w 0x26c620b89b093ab 0x27124f0c19f0ec9 0x17f401449e7968e 0x1bd408487ea93e7)))))))) (q (q (q (q (q (q (w 0x16244f241098f12 0x27f6793844893ef 0x1ada21dc1a70875 0x1846754a07827e) (w 0x2a5c65886b102c2 0xc687416189ee 0x282e02c83968d63 0x2492509c80b0b12)) (q (w 0xe143ca86090c16 0x2143e68d591426 0x42c5a9492580d2 0x307a085c3850f2a) (w 0x7a47578317124a 0x1df43ca8b67046a 0x33b46d28387070a 0xd741b18255061a))) (q (q (w 0x24961c187ab0ff6 0x284e04480870d6d 0x3b440985470dfd 0x284c0b985ff01a2) (w 0xb243ee8609100a 0xe143be87950c16 0xe0c3d58da5070e 0x284c56e4547924a)) (q (w 0x4fc3be87950d6e 0xd646d28387070a 0x24961c187ab017a 0x19bc6a44a158a8e) (w 0x1e5435b8a1303e6 0xe1409f813b0efa 0x1eac3fd8da5070e 0x151e50a85470706)))) (q (q (q (w 0xc5c10d8ecf0b79 0x5cc15281e900d2 0x187c1bc8eaf1872 0x2014186835d06c6) (w 0x1f7401787fb0c12 0x36941c287950c16 0xe0c3d58547101e 0x1eac0a183870efa)) (q (w 0x24940f4cda50706 0x42c1a982828cdf 0xb241618a13098a 0x36941c187ab0ff6) (w 0x151c407866f03d2 0x42c1c287948217 0x42c1c3877c8217 0x5ba0f4c4490217))) (q (q (w 0x229c7bd8c65140e 0x164379880a8a8f 0x310435b466f8216 0x229e00181e88de7) (w 0x249619481931ed1 0x30242f2836512a5 0x166c45380591be2 0x127c492880f0f9a)) (q (w 0x1bfc3be810b0652 0x1642f28952924b 0xc3374a0786ca 0x24fc4024a158efa) (w 0x17fc2fd89310f2a 0x2494409877d0216 0xc7c03249258dfe 0x1df4001882100cb))))) (q (q (q (q (w 0x208637f86df031e 0x26c001810b073d 0x24fc1448d30927f 0x208449287e90872) (w 0x2084692880e9043 0x1bfc032809b0efa 0x196001877d0cde 0x1df4410c59b0f99)) (q (w 0x24fe25f8058924b 0x133422689591231 0x105c20883eb017e 0x16427983ab0f9a) (w 0x67c39d806d127e 0x1fec76681a90dbe 0x1df449288a700ca 0x105c06687cc8353))) (q (q (w 0xa441b484f30e76 0x24fc3be81a9101e 0x1fec0328925114e 0x1fa421080cc8353) (w 0x1f343be82910352 0x1df4085858f0892 0xa2420240cd8006 0x1644b18d3112c2)) (q (w 0x3344078925114e 0x10163be87cd00f6 0xb7414584a10c2d 0x27bc1cd839f140e) (w 0xc08587630642 0x249445380cd101e 0x1df426f84050a3a 0x6a404d87cd0fd2)))) (q (q (q (w 0x245249fc4051ede 0x24fc304879501c6 0x3d5a202c4050a3a 0x3d5426b493f9612) (w 0x1f3403d893e89af 0x1fec202841706a2 0x164066880f0efa 0x1a0a202c925114e)) (q (w 0x15543fc87bb09b2 0x2c7461c468380b2 0x105c69885a50552 0x7443be807b1eae) (w 0x204c49288a700b2 0x1f34066880f080a 0x24c47a1883e819b 0x101440985ff0f2a))) (q (q (w 0x3363e680cd088a 0x1a2c1e684611ae1 0x28c420984ef09da 0x1eec3e6859b0892) (w 0x1fa4001810b0ff2 0x1b7c03681a90136 0x155420b877d019a 0x208422444058682)) (q (w 0x1eac5f7871b0b7e 0xa3c001810b080a 0x28543be80cd0dbe 0xffc1258126880b) (w 0xcdc24a889d08c2 0x49e147842b133e 0x15d46988ad311a9 0x49c40784050497)))))) (q (q (w 0x33436f8a150aaa 0xc0d487e90136 0x1df441087bb0efa 0xc085839c819b) (w 0x3a7437941278136 0x1cec032819d18ca 0x3bc22d43ff819a 0x1016620816d09ae)) (q (w 0x50c0978f6d0f55 0x35fc221859b080a 0x1940d480030f9a 0xa3c20b80cd0e76) (w 0x10163be83ff0dbe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,129),(4,1026919682631073927),(6,1026919682631073931),(7,1080962878159519856),(8,657604719695413264),(10,8295777898883607280199393268129810),(11,10847144907794660253719),(12,128654806835287),(20,14362787926),(23,639039),(27,508940846511685649),(28,1089973374942265467),(29,1058448728514207819),(32,123709018054809),(33,123708548309149),(34,128102769434758),(36,6044430440735662447284741625708582),(38,15704932475),(39,1035928528602734689),(44,16242262139),(50,133052585148530),(71,74962256289190918019350625),(77,16241279009),(82,124807254859944),(86,129754922918058),(87,100067303481398),(88,74957828498603295002517535),(89,463901001410535466),(90,8892357587952532611276),(92,103366643605651),(95,1654931),(97,2332724718724998253256490438705158),(98,842269899086971035),(102,133052584837151),(105,252231818252902425),(106,1053944577050763280),(110,8892393607402762928297),(111,117570471175457090184601610),(114,1116992773749678110),(116,132506252419232),(129,53332488683552),(131,1035914781552861214),(132,614085966046746478339783376934),(133,16241279039),(134,14362001441),(135,12416393279),(136,11677450286),(137,1067415240603983919),(138,55011954359957520329916441),(139,1085496717980688559),(145,9187568535829147361433),(147,133048557862960),(154,8264983605023549251617),(165,136901680382006),(170,16242204839),(171,8929282602394975592590),(174,8264988108623579283489),(175,1058448728514699406),(176,594281949430158698650845552785),(179,129207717535959),(180,5903674260600472608903),(188,12550815901),(192,4722803382616336883729),(195,614072667604566413065298436216),(197,824246153520504977),(200,55012028466727876987764790),(209,534852967607865303783185719431),(212,133056007880818),(215,8855085735304879267855),(217,134152902312092),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,554004883821944849),(227,92918531571846),(228,95117554827398),(229,99515601338502),(232,16711630971),(234,123155772473377),(236,2434136767347830231678982132613144),(238,1008908581313396769),(241,2089335797133173826439968242941962),(242,12013895848),(243,10847144912192706764806),(244,1089941486756053102),(247,15704973435),(252,1035927981531660455),(253,1080966727188471920),(254,1035927981128999046),(255,1035927981531652230),(256,277330306866150144393750110242),(257,72543814137926288356589600),(259,1121528809910419486),(263,824254949747802247),(264,945858186933665938),(265,136903694180430),(267,1089973924563828850),(270,1080950781652107297),(273,2170465435547780508135207559380998),(274,36876406899304394714972192),(275,14429667475),(276,10994736881380184383498),(278,1116994972370288697),(279,1058442131310518414),(286,8892389113697934983342),(287,37178269374285633271619598),(288,1053937981860438154),(289,1053944578930204810),(290,85772108693537),(293,1085496716772622480),(294,86871284777103),(295,9039972015757404725309),(297,579418808948415062281202778248),(299,614087780985281643245237567520),(300,12550856877),(303,61661120465599488792330378),(304,837755302798901281),(305,4058639506978097152031),(309,1026932878649581715),(310,9187564045425471750222),(311,4058499894839557218318),(320,2596448044913133964965615501574161),(329,8929043885222016204838),(330,1116994974383554617),(332,128655343706179),(343,62126433886240),(344,8375664084311025746090),(347,4766930814040091064588401508540555),(349,851283145722814619),(352,6936552298995132457016),(357,467997858884264306003884032134),(358,1103514964915396768),(360,837769598330101906),(361,4722875449006535335984),(362,1089971177462849682),(363,56221839838157080735432850),(364,8412728726289198088337),(367,7933059278894245994510),(368,102815747006621),(370,102816753819818),(373,842273747377578119),(375,7969808679346279465096),(376,1117024661197946937),(380,74962330049162661013184601),(388,842274847426166938),(390,102816485359770),(391,1116978477548183583),(392,842273747042099354),(394,14429937811),(405,55315034689386229911437448),(409,8892375604000980631728),(410,9187537022175688433817),(411,508960090381090833),(413,136351858475160),(414,16712024187),(415,599206505066510135055199207456),(417,9150675057029187633305),(421,549472143847866410),(422,549472143847866394),(423,549472143847800858),(424,1085492868750647441),(436,123709554942105),(440,9187573055373908074675),(447,8855446014477432381472),(452,32988570320927),(453,16712040629),(456,4058495388490882342926),(458,355825057190502431),(459,8188182590),(464,1117025764670005460),(469,1085492869623120084),(478,553999935684001830),(480,508950193299922958),(482,8560329705973458714759),(483,8892371099301103132841),(488,297137347494756763937762803746),(491,74962255964914696579186718),(492,67077122154558),(493,15705358447),(494,67705159069679698469011470),(496,968370137890807943),(498,134704738697353),(499,131956428898385),(503,1486246156249423882),(508,1080950781651591198),(511,133052585091186),(512,74962256073004386170961950),(514,1089986020467015794),(517,130302598029450),(519,495439944778072134),(520,495439944778072078),(521,495439944778039310),(522,495439394686681102),(531,436897546594680849),(532,126453904359487),(534,1008893184392421391),(535,14362820694),(536,1053965465556934752),(541,1026944424528289937),(544,131956429430928),(545,123159598211216),(547,73148682898672905106964619),(548,70376932360254),(549,12470512452018630737938),(558,9150666008038625108000),(561,1080950779504091151),(562,68010010295535138147336225),(566,544997684231585830),(569,14430150810),(571,131957100691567),(572,48384350765126),(573,48384350765078),(574,48384350666774),(575,47834259308566),(578,14430060743),(583,16308936861),(586,4722875450107926020143),(592,277330306866150144393750085666),(593,8855274878243026100282),(595,8188207151),(600,62125561430054),(603,16242024571),(605,1121528812930728141),(606,12215238702),(607,8929282602947281887385),(609,129207783759947),(610,8892357563211104788655),(615,131957099716687),(618,100066296062006),(619,7748326125779135619086),(622,56523849661879034245808142),(623,544988886527975456),(624,1121499673859096746),(625,86871888756769),(626,553973543646519313),(627,136354877866095),(629,4722911471757045719072),(632,15772303499),(640,194621209395299),(641,16242262243),(642,4722911452513444487200),(643,15705358563),(644,1859799),(645,9150670557827942711496),(646,87421711753366),(649,1099011915513290899),(650,124806650757288),(651,8855473044873370222606),(653,1080990361923018823),(656,123314639953795221704990758),(657,65287861012938631364616327),(660,74961296806285408341508142),(667,34088887386144),(668,8929233000670022991903),(669,2434166482744992868098160277864488),(670,71031291772843339081515040),(673,15772000427),(674,2231327529916589210362270066475078),(675,73146911889631994264559730),(676,8486322015905900060754),(678,1117024664621465800),(679,1117024664621465768),(680,8855473044873370271758),(681,16443662490),(685,67077592064059),(687,69519949787681691047231542),(688,963870386419859479),(694,102816283877533),(697,1058442681200550027),(699,132506923409578),(700,1121521666641600657),(702,74961886872385799047618608),(705,594282250148651756214945054744),(706,252231818252902422),(707,62126165319697),(719,517946946456313882),(720,8966203116540755804329),(722,132506923434153),(726,87421711753358),(727,544983387358937119),(731,9150670557277851328681),(735,133053390495867),(737,37177383804452262679674911),(742,508936997617000473),(743,614090803521236661190160408609),(744,1121526064889823432),(745,1103515515208163498),(746,1089973376619864118),(755,65289927305007554123473030),(756,9150675060877680083144),(757,67706561224883587581935666),(760,1116979579207491614),(762,1058449279075737739),(763,1117027414004367540),(776,37178933583177474428526617),(778,1117025214175510701),(782,1094476972153380953),(783,8412557569709665673355),(785,14094393501),(786,123709554925713),(787,1103501218134016168),(791,6641625099887354978334),(792,1751967882663510074),(798,65289410679054060817121415),(799,1085497268072161425),(801,576490992094666777),(802,123709487841433),(803,851283144514666529),(805,1058470167984726155),(807,463043376430113066134853124127),(809,6936818032266620067982),(810,123155906150433),(812,1026944422649266333),(813,67078330368062),(814,5030636816019812049111976961630351),(816,544997684231733304),(817,128655411011631),(818,56826413369817163788238870),(819,14315123789751604543522),(820,56523997470041351514079371),(821,14942159955973048975366),(822,15089733908562725388294),(823,1089999761274978351),(824,74962330121226302499750032),(825,14794739135668052885538),(826,269902968788123804504984715298),(827,1013396787845799966),(828,1801507478564585530),(829,133605092581515),(830,3186983),(831,1089999761274945598),(832,3186987),(833,4908647691791333392386642747539485),(834,1040427732599685255),(835,80273610948675),(836,1026919682966642856),(838,1058448728514674830),(839,1837536275583549498),(840,14942313105852063088706),(841,1053969871657287846),(842,12550529163),(845,1080934287500886063),(846,6973693518111768363158),(847,13097638680887109738530),(849,968361891486376071),(851,6752296548333794738314),(852,8188182587),(853,1085492869622636697),(854,711649014735487006),(855,435807790716356108556700885127),(856,1089938187684290622),(857,783669770032766991),(858,1035908187906162790),(859,1089951383434608754),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(863,1053922586415644778),(867,8188125231),(873,4722645739035112497169),(875,8892344039765488967711),(881,1008892088638775320),(883,684627416971264024),(898,4722803380417313628177),(899,132506923507913),(903,576527830096863294),(904,1008892084880678937),(905,125904685858849),(912,396364600662482975),(913,85767141728287),(921,5756041752418271371295),(927,1085494515534741673),(929,819735405792378934),(931,8633918497494601515146),(932,15503638614),(934,7932924206644854997131),(935,62126366629905),(936,97310805852191),(937,6604650535400697315462),(938,391843957598208031),(940,544969643799273504),(941,83570333638680),(942,1026919683100868776),(944,1013427025824710702),(946,9150548933144977547322),(947,7896026202252887867535),(949,15705366651),(951,86871619780641),(954,824246703410585742),(956,15772000413),(957,3800421137437027655711),(963,53332220182560),(974,9150593984536695742522),(977,788217356300263559),(994,36574175471421786570547247),(996,36574249303445074409611343),(1001,544983388365709337),(1002,1053909390396850243),(1004,4464503909245218185241),(1008,1008905284121591904),(1010,85767141957691),(1015,819742003264143393),(1016,72845455022299458778169369),(1017,6899798441129268748321),(1019,599232799203086725201732698144),(1024,544988887064903712),(1028,1085496718316134569),(1034,599232799203086725202068299808),(1035,95667176218673),(1036,508960089509019718),(1037,16108011631),(1038,1026940026280878283),(1039,131956831797359),(1041,4058747620858488348719),(1042,9150621011627119288416),(1043,4722875450107926011921),(1044,1026940026482163865),(1045,100066228953142),(1046,62126433755153),(1047,4722803380417380745247),(1048,1080990366084055087),(1049,9150427321111833264248),(1050,66524144877606),(1051,455617249380983801112446165090),(1052,1094478076094898346),(1053,544997681010171936),(1054,1080949679992578107),(1055,391858252256043039),(1056,133056611369071),(1057,9150404799262586429472),(1058,123155906691105),(1059,12483674175),(1060,8929278044365160071230),(1061,9150296712869919252510),(1062,299615645720186729164356059168),(1063,1094477525801844870),(1064,1013406134097330321),(1065,71031291808897980798419078),(1066,9150548930946356854834),(1067,33551270559020860517376022),(1068,136347495178269),(1069,1117015862554853409),(1070,1026944423790108825),(1071,128655411290235),(1072,125359426371738),(1073,132506923581642),(1074,269902968972667826779395211308),(1075,102816283861146),(1076,1013428124329910414),(1077,968361891486449817),(1078,10603716663),(1079,963850593868234838),(1080,125359426314385),(1081,7748127963547710390351),(1082,6752269527285920596103),(1083,576493741612072992),(1084,10604200046),(1085,4722803382616404000799),(1086,86322065752122),(1087,96218677297201),(1088,1008886590141939808),(1089,837749804301860922),(1090,6862904954082770862138),(1091,1116992773615460380),(1092,596756014607177867081553363110),(1093,103366643679391),(1094,14295490707),(1095,229),(1096,1013429227398774944),(1097,581900130225998084411711160368),(1098,9150593984536427307062),(1099,123154966626337),(1100,1117015865104793657),(1101,123708548259985),(1103,131951999442974),(1104,10336002195),(1105,788217906391629963),(1106,720663362091032723),(1107,133049095176302),(1108,2040035),(1109,102815008735374),(1110,131953073455153),(1111,1058448728581857446),(1112,8634112154473641828406),(1113,842269348257251467),(1114,129207046324394),(1115,129206375112879),(1116,118208238706835),(1117,9150301218122102784120),(1118,594258976740096120964541448222),(1119,123155906756641),(1120,72846377854976078946623658),(1121,463924642386993199),(1122,8929070911221921120426),(1123,544997684567400465),(1124,8892118861434395500689),(1125,824254949814952071),(1126,126454441304094),(1127,128653464559646),(1128,1035930179346415677),(1129,1089973374874959933),(1131,1053965467771551777),(1132,576491541850488863),(1133,84668301631510),(1134,783706608773414975),(1135,126458199400534),(1136,80273610948686),(1137,102815008006187),(1138,1089973926376087722),(1139,4058499894839288782862),(1140,9150670557827942449320),(1141,98414411309094),(1142,73450914353572713774268550),(1143,65288746528717261354746001),(1144,783709904019308590),(1145,1053965469784858720),(1146,968361341193633816),(1147,123154967150625),(1148,132506251952273),(1149,1089997565070295151),(1150,941318849084186656),(1151,968376734893449369),(1152,136351858475181),(1153,846779546565034131),(1154,833263249520951440),(1155,1035929631336022183),(1156,87971601817735),(1157,1026938926702100680),(1158,720663362091008147),(1159,65289669010057027776749704),(1160,4501523521823851372599),(1161,131949046661206),(1162,7651246166),(1163,102816753819802),(1164,16376537323),(1165,131951059410991),(1166,7859263322892843270280),(1167,508960090381475872),(1168,1085492869623087313),(1169,123155504037921),(1171,133605092835482),(1172,83568655515672),(1173,1117021357562339383),(1174,16711041110),(1175,136355750281302),(1176,8053997654),(1177,7651115062),(1178,828762947891413043),(1179,1080987066475348001),(1180,87421510377614),(1181,1080950775276232734),(1182,1008893738108371040),(1184,6862977020473640075402),(1185,14429692051),(1186,69520134529876093897367686),(1187,37886791143605540932545076570524688534),(1188,8188182575),(1189,136349642858551),(1190,131946630225967),(1191,4464621025927757422624),(1192,614090803521065507914061922360),(1193,134156593750204),(1194,14094393503),(1195,8486213898727913283599),(1196,1103514963975757970),(1197,1080987063321100335),(1198,43433863757841),(1199,8053768270),(1200,132506923581610),(1201,16242229475),(1202,508963939007725615),(1203,129207784136843),(1204,958573),(1205,8892393616199057277072),(1206,129207784038539),(1207,62129386938385),(1208,4381525416582241217224683948228744),(1209,1062978719843836079),(1210,554009280458784793),(1211,8892172917275381571719),(1212,1085494517749383337),(1213,86871888822305),(1214,657603620183785518),(1215,1058448728581857422),(1216,1080947483117223969),(1217,34760712756848120325087279),(1218,1859767),(1219,118211057508499),(1220,463901001410535438),(1221,8187928623),(1222,4464391319254533922841),(1223,517946396499173398),(1224,1053965468711075873),(1225,87421241942158),(1226,14094393491),(1227,1933493),(1228,56523554653593689745907744),(1229,6863013039924072079495),(1230,96218677321870),(1231,508960090112655377),(1232,8633913992245169840270),(1233,1540205),(1234,892989),(1235,581888342240237841663614443542),(1236,131953543487632),(1237,4464621029226963460151),(1238,4464621029226963460152),(1239,12013748371),(1240,132498466873425),(1241,102816283967647),(1242,716158662482206859),(1243,564557181653276972079543050374),(1244,71031291808897981603897498),(1245,1026944424662982860),(1246,851282596235452572),(1247,123709018071197),(1248,1121521666642092236),(1249,136351858401432),(1250,56221507693169416856551482),(1251,83570467921944),(1252,544997684567400496),(1253,1058442130840871051),(1254,463043378348817688168171225222),(1255,720663361889640587),(1256,614090803336724207551904940176),(1257,1013406134097363089),(1258,1013410532143874201),(1259,1094477526070542490),(1260,810742502202212376),(1261,15101141152),(1262,15839469781),(1263,1053965468308422689),(1264,614086269458946160840778915898),(1265,8264798946442770391065),(1266,70376932360251),(1267,56221802908629140711358522),(1268,16175161525),(1269,5903665253401217884300),(1270,8892389093356768428188),(1271,252231819058208790),(1272,15772262554),(1273,16711598166),(1274,67623992098848),(1275,576527830096896059),(1276,1013412731167121555),(1277,6715263390866586460175),(1278,9150638973249674739774),(1279,6973675491067398676618),(1280,15705194700),(1281,797232803033186448),(1282,544969643799281696),(1284,103366643826847),(1285,133056611336254),(1286,126456320352314),(1287,64684246680382504472526987),(1288,1026944424662892697),(1289,8929012349031186292850),(1294,576527827814703135),(1295,74962293182703809685225672),(1298,788217356233130129),(1299,87971601817742),(1300,508966138500882511),(1302,1089933789570539608),(1303,680091928083611711),(1305,460557220002388177728395755551),(1308,3800470679781707800623),(1311,16308740243),(1313,4464621029226963197977),(1314,544997684231815238),(1316,1026944422649266335),(1318,8892389116999087431892),(1319,851278747542053002),(1320,131947905556497),(1323,15772303565),(1327,20106865611006487074551378498111995970),(1328,508950193568473105),(1329,4058644027621698166801),(1330,115462278439051),(1331,4169428084752130891850),(1332,1089987120515678387),(1333,132506923630768),(1334,16309387477),(1335,136355684122836),(1336,1121528814205984976),(1337,544969643799085081),(1338,4722645736286333435929),(1339,576527829694013502),(1340,968370137823649937),(1342,53332488683549),(1344,132506923581613),(1345,1013405584475693119),(1346,1080951332146298992),(1348,134156526633169),(1349,134156526633164),(1351,63172277740117775260721295),(1353,64078972113837596066644108),(1355,123708816728209),(1358,810743601982406719),(1360,132506251944081),(1362,554009280526090272),(1363,16108044399),(1364,72846488431799445792161824),(1366,4722875449008145956943),(1368,8744333213820017836111),(1369,6752292044734167334958),(1371,14295728282),(1372,792729753094414482),(1373,4722915984151893491743),(1374,4722911480553876946969),(1375,297137346941367964621597106216),(1377,9150670557277784318166),(1379,102815075917981),(1381,1089975025887764626),(1382,680011),(1383,851282596570955932),(1384,86871888371745),(1387,136355684122841),(1389,8670811988390866796691),(1391,132506923581645),(1392,87971601793039),(1393,16376537293),(1396,15771885707),(1397,15772115083),(1398,508960090113040416),(1401,1103448436743397464),(1402,1094490720545759386),(1405,8929066404872709161106),(1406,599234616539820268014175207570),(1407,133055269994698),(1408,133056679297229),(1409,1085492869623087264),(1411,1085492869623111840),(1412,132506923475155),(1413,1121521666105114777),(1414,136355684163789),(1416,128656551919754),(1417,1089999767047143628),(1418,1999021),(1419,15772434637),(1420,15772115117),(1421,16376094901),(1422,16711639221),(1423,15906521293),(1427,1117022464121471155),(1428,15089945614031377539106),(1432,1085496718115152076),(1434,70728027219216661935603818),(1436,115461406023859),(1437,133605831123131),(1438,133056813514957),(1442,5903674262249538740366),(1443,824246703410593939),(1444,44131105699797614385815567),(1447,128655075172406),(1448,16175161461),(1451,6715331001493094449206),(1458,136351656902713),(1459,1058448728716075162),(1462,4722875423716425334801),(1464,14315123789751940145186),(1465,14905419600110645796898),(1466,115462278439071),(1468,102816485294234),(1469,819754099772031030),(1471,12550750365),(1472,119309226336310),(1474,9150675064176684859609),(1475,126456051916854),(1476,1049465718582927530),(1477,15839223965),(1478,131953610055734),(1479,1040428282691068039),(1481,1085496717980680366),(1482,1058449279075868826),(1483,72846451628415734097707150),(1484,87421443268750),(1485,8486322025257252274310),(1486,1482931),(1488,1085463728604979342),(1489,1013397337870123150),(1497,6899902026121131114550),(1502,4722875446807444717585),(1508,1040428282691272873),(1509,103366643761299),(1511,100063209373750),(1512,136355885244596),(1513,14361845782),(1514,8744306190573187645482),(1515,1103514961828012178),(1517,6899793937529641377825),(1518,1008921229120831632),(1521,98416425255046),(1523,10048938883754731715258243558865563937642545037318),(1524,8929066404873044705419),(1525,788210208669253766),(1527,576493191117905937),(1528,576493191050797073),(1529,86871082909729),(1530,968376734960574611),(1533,1008923974476701785),(1535,11031603344631304355874),(1536,508967234186854414),(1537,3837386685927263756335),(1538,6530723896934036406297),(1539,1080987619922960528),(1541,8412728721890614706329),(1542,116009148244110),(1543,13557293213),(1545,963870386017198219),(1547,8486511180284925698087),(1548,1094500067468443802),(1549,87421510402063),(1550,4722645739035045396497),(1551,68915671633582329186009230),(1552,788217906391654539),(1554,129207784546474),(1555,450653699798844146766347419679),(1556,6862900443333498814522),(1557,86871082655759),(1558,1117015863091470423),(1559,544997684567400495),(1560,4169459582458443063310),(1562,1085496717980590253),(1564,1089970077414260850),(1565,968361891486474387),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1569,8412526042313250930856),(1570,1053941280395296874),(1572,837768498281513018),(1575,810742502202261534),(1577,8670811983992216232071),(1578,851276548451590279),(1579,842260551761551502),(1580,1121528813870096557),(1581,123155906789409),(1582,4058747620859629396006),(1583,111063292403859),(1584,8264857502583775559738),(1585,101716571013289),(1586,87421443252359),(1588,1013397337601654926),(1589,98967590600851),(1590,1117025214175502509),(1591,129207784399021),(1592,129207784300717),(1594,842269349196808334),(1595,14429929535),(1596,788217355763310608),(1597,14429921343),(1598,6899911046515867771027),(1599,968370137823658119),(1602,103366643761311),(1603,968383331963191431),(1605,52594139911488624389079174),(1606,102816485359786),(1609,136905507045564),(1613,1085468127255675049),(1616,71031291772860937777823879),(1617,1058470170803527855),(1618,123708816752781),(1620,792729753027223687),(1621,6457072074813548388382),(1623,436896997912944662),(1624,1026944424327389329),(1625,96768768532615),(1626,8892141388779454971934),(1627,846779546028318867),(1628,13557276811),(1629,15771869323),(1630,4722875446807511826479),(1632,59817693976805470541566468291291635784),(1633,8633913992795529773222),(1635,495422350444281870),(1636,8892141388778314014750),(1639,4058644027621966602257),(1643,716156463526002742),(1644,36574175502955780592230438),(1645,131955691233424),(1646,123152752181295),(1647,1117015867252736089),(1648,5756041752418271895585),(1649,16376488141),(1652,15101263953),(1654,1026919682631098536),(1655,824245599737683998),(1656,752164363649351735),(1658,127004197142558),(1659,128104850071694),(1660,7932942225441410891910),(1662,846779546430816403),(1663,88518269796399),(1664,56524034363536646295699598),(1667,1103511113872875695),(1669,819717261098623030),(1670,1080963972637270070),(1672,4169432588351288246319),(1674,128657893744736),(1675,819741997224288271),(1676,98967590600782),(1677,1103507266723184821),(1679,576490992094674969),(1680,463919145969926223),(1682,62126165450784),(1684,837756402579759239),(1685,132506923376816),(1686,1035898291227181103),(1687,130305752514731),(1688,132506923434160),(1689,16175112368),(1691,824246703410618515),(1693,70729060313450381449445510),(1695,824246703410593945),(1697,9150675058121249792105),(1699,8412526041763293757582),(1701,1116991675178483832),(1703,3800421135787424604191),(1705,16174776493),(1706,8412557571359201657000),(1707,1026919682631073959),(1711,9150548930945954291766),(1713,1058449279075877039),(1714,13557522589),(1715,788223404419457159),(1716,1035927975088218151),(1718,128658296397871),(1719,4722875446807444709393),(1722,576493191654801437),(1724,837770146609061918),(1725,3800466176182080233497),(1726,4058675553369449873430),(1728,128655343706227),(1730,549505682375450686),(1731,9150620988537844391975),(1733,14094532747),(1734,4058639521273291726862),(1735,576493741343498265),(1736,391843957598109727),(1738,33249260460538089729024031),(1739,36573806464468972835561497),(1741,1026944420635943057),(1743,355810761995763743),(1744,15435948079),(1745,576491541783371793),(1746,1294399),(1748,4501275802401721540637),(1749,553975743206653977),(1750,15704383535),(1751,123709554942109),(1752,9150688561780017922200),(1753,1085463728873529489),(1754,463918595744325646),(1756,16309199036),(1757,1085463728806281351),(1760,129205167055005),(1762,129207784300683),(1763,8855256863844986175520),(1767,788217906391629969),(1768,74960116115567355374207008),(1769,914292853273387022),(1770,87421711687819),(1772,95667712679960),(1773,1080950778497736734),(1776,8486322008206566809616),(1777,824254950418817166),(1779,8892168412026620747834),(1781,129758144340138),(1787,1013428677374107801),(1788,1008910232930549856),(1789,544983387359035423),(1790,8892357563211104788625),(1792,16174768301),(1793,16107036719),(1794,1116992772810154000),(1796,508940846511816736),(1798,1085496718316142761),(1799,10884029392041627942946),(1801,15906463915),(1805,129758144053387),(1806,1085496718316085393),(1807,123156980039743),(1808,123314123386407213708361757),(1810,86869069840414),(1811,16174653597),(1813,53330072436767),(1815,6936818045460759527558),(1816,73450877460084016599351430),(1817,770176012641493006),(1820,779210707002671249),(1821,614091105752709616088798388432),(1824,815239504021635225),(1826,614087779435331775747003375647),(1827,797197610338566158),(1829,544992183452057647),(1830,69519064343934264601337886),(1832,85771571437601),(1834,16308715667),(1835,544992736026746935),(1836,4868174493749455839422537333293168),(1838,136351656296505),(1840,576493740873867296),(1841,123155771932705),(1846,4464575989931483717654),(1847,1117021362931589240),(1849,1053944579600900150),(1850,837756396002205711),(1851,1089973375009251358),(1852,914292852065034257),(1853,1058457524204880006),(1854,102262836715598),(1855,86871619936289),(1856,711654513232846881),(1858,9150422813660022513722),(1861,3800425643785433899033),(1862,1053968769125146726),(1864,1089950282312065105),(1866,1058470170803527819),(1867,1035914782559707169),(1868,8633859946850014077069),(1870,87971601719435),(1871,824246703410520199),(1872,100616052662419),(1873,1116971880478531599),(1874,2914864813214439653390),(1875,576493741410746415),(1876,66524144861216),(1877,247725470450499606),(1879,824252750724522122),(1880,8929278091646307811466),(1884,9150675064174335721653),(1885,133053188816998),(1886,837748703783444496),(1888,837753101829955608),(1889,1089973374606598168),(1891,3800421136337515962385),(1892,67705712670180088998838368),(1894,1085492869622661273),(1896,4169428079254035488785),(1898,8670811988390934077609),(1899,842273747645841542),(1901,6899906528621179781254),(1902,48060594291948071934803992),(1903,5829819706114920800298),(1905,126458870489184),(1906,4464634545523806445655),(1907,797203662082244711),(1909,1062978719843836059),(1911,1035930177131929702),(1913,1089994267609227360),(1914,1080966173405634672),(1916,9150666047630171045977),(1917,1116994970424639603),(1921,1053965470590263392),(1923,1117024664419237999),(1924,1080980472493310064),(1925,4169428084752130891790),(1926,544997680473178137),(1927,594257163425198727807384281120),(1928,5608467799828595679289),(1929,842269349062525062),(1930,842273747041992855),(1931,5829828728713110102049),(1932,6899884020518647644294),(1934,6457076578413041164321),(1938,8855473083357954695207),(1939,136355146301551),(1940,131953073193023),(1941,842260551761551505),(1942,1080987066341130273),(1943,1117015863494377505),(1944,1008906382692761633),(1945,12483747926),(1947,67706302975003145121497238),(1948,16175161532),(1950,123709554942097),(1959,8560262142083443318919),(1961,69521130654046725679284274),(1962,914291202865094670),(1963,945816400256688142),(1964,8486322025807343861928),(1967,644071377401937999),(1973,14027432124),(1975,133056410042422),(1976,4543695553870128572376666044727432),(1978,1089998111067873369),(1979,73145325262422739022897194),(1983,8928940288138948984946),(1985,133056410042454),(1986,83019034189894),(1987,644075225155715142),(1988,941312800562167878),(1989,13557522591),(1993,914291202797912078),(1995,9187564045975227605137),(1996,4243142982560129671199),(1997,1085462078800461854),(1998,1085464828317253678),(2012,8855274888140710928435),(2014,136904298930380),(2031,517946396431851546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac09388e31eed 0xa3c001810b17e2 0x1c6c3be83ff0dbe 0x33439d8405032e) (w 0x307436f406580ca 0xc3be810b07fe 0x94443240cd8136 0x267c24a8cbd08c2)) (q (w 0x10ac2c7828f066e 0x10162df88d2866f 0x15541258337101d 0x26c3f480030f76) (w 0x1b7c06680650352 0x14ea032c77d07fe 0x33610583d30c26 0xc3be80650cdd))) (q (q (w 0xc4d285a880cb 0x82e14e842b0353 0x82c19bc58d0f99 0x1fa425f8df687a7) (w 0x1ada1e9c7fb07a6 0x36bc46989f90bea 0xffe1b287fb097e 0x1b7c1e9819f0881)) (q (w 0xffc2204461901e 0x1b7c1e98461187e 0x234a1e9c80f00ca 0x6747bf85471baa) (w 0xf4e03283d3144a 0xd946ea85f511a5 0x32cc602879487ff 0x2dc1ff86b70d4e)))) (q (q (q (w 0x2146e7800302e2 0xffe04d80650216 0x197c07c8d1f0f29 0x118636f880f053a) (w 0x3d424aca750f29 0x197c08584610d6e 0x118636f880f053a 0x5c40b681291425)) (q (w 0x26c03288d308c2 0x284c65086b688c3 0x11840328b950276 0xf4c37f83ff06ca) (w 0x228c0aa896687ff 0x55603283ff1396 0x234c2df8337114d 0xffe40783650bea))) (q (q (w 0x2d943038bfb0449 0x23ec2fd81f51026 0x6643f486df0416 0x42c469819b0072) (w 0x5541e9809b101e 0x82e032828707fe 0x4ec35b81f30929 0xa1c144820b172a)) (q (w 0xd94032810b0506 0xffc1e986ff0136 0x892105c80f0cbe 0x17ec4098329093e) (w 0x1fa4453858b100a 0x42c469819b0072 0x59410540398136 0x19401c8237172a))))) (q (q (q (q (w 0xf4c37f880f06ca 0x203a01cc3ff02aa 0x2e543d54155866e 0xcde19085868417) (w 0x253c3f488710dbe 0x204c04d87fb0f9a 0x1cec4078f6f0bf6 0x7a201ccf830072)) (q (w 0x14f420241e98cae 0xe437f81e90652 0x42c2fd88130cae 0x55404d880f00ca) (w 0x199c29a85a68073 0x1c6c2b8836d06de 0x2dfc4b986310512 0x10141a082371ac6))) (q (q (w 0xd942aa87f90ec6 0x554407864100ca 0x7a601c8963100a 0x18ea1e9c3fd0ce9) (w 0x55445343fd9c26 0x1d4476a415583d2 0x2d9c57d8365056e 0x8d400587fb172a)) (q (w 0x42c42441e980ca 0x203a15bc0590006 0x8434643ff854e 0x2dc5b34405804e) (w 0x19420286b717c6 0x26dc0f4873a88c3 0x118403284050ff6 0x14c0ab896683d3)))) (q (q (q (w 0x26c032846103d2 0x16241cb4157856e 0xade2968c3483d3 0xa24230c00310ed) (w 0x12563d5836502ea 0xc8428088370f29 0x2ca44098d430d42 0x11241cd839d03a2)) (q (w 0x1d8c0b28149016e 0xd940ba810b0ff2 0x526402858b029a 0x1fe43b18b290a41) (w 0x350c43b81db0b16 0x52414289e503a2 0xc48c880f0b16 0x155416d82f505ce))) (q (q (w 0x20143d5836502ea 0x258c6388967159e 0xe0424a814d00ca 0x534032896318e2) (w 0x21020a4c5750c76 0x1e5224ac3651e72 0x165c40286090fee 0x13b6144810b0f9a)) (q (w 0x27941a7c495069d 0x3d542b444958006 0x33dc2a0806912c6 0x13be02c864900ca) (w 0x30e463882551181 0x1f344f484ef11d2 0x29ac69884171e72 0x74402c857500ca)))))) (q (q (q (q (q (w 0xa944f48c3889df 0x125402c84ef0542 0xe7224ac34100ca 0xc24a810b02aa) (w 0x1644fb880a8a43 0xa2424a880f0a42 0x42c28244958006 0x14864d380588a0b)) (q (w 0xc08581a90739 0x1641a4820a8353 0x82e1b2812500ca 0x2d9c5e482e71871) (w 0x30e21a4c065046e 0xa7e032829f0546 0x7d60f981f5009d 0x26c6ba83211265))) (q (q (w 0x1c6c40984750006 0x229c3d585bf03a2 0x135c3058a68873b 0x2d9c17387cd0842) (w 0x25fc11b80c500d2 0x229c02c839d1ac6 0x7d4149439d80ca 0x31413f8b6703b6)) (q (w 0x13bc0328059046e 0xe74407892d1026 0x203a149c8a708ea 0x74417c84ef145a) (w 0xe7645384e90526 0x21439d80e30a41 0x30426b87951d22 0x8c35b87cd15b6)))) (q (q (q (w 0x314034827f06c6 0xe744bf82370d2a 0x16408582930fba 0xffa149c065114e) (w 0xe760328e910842 0x49e1498289024d 0x29440d443ff86ca 0xa7c26286df101e)) (q (w 0xa4c144809b0ff6 0x16411b83ff06b6 0x1a0a0d4c8a700ca 0x10440c08caf07f6) (w 0x1a436f87cd1d22 0xc0c0ed868d18a6 0x6a4161879501c6 0x85c1a080030216))) (q (q (w 0x321439d835b056a 0x2e5409c871b046e 0x229c032805907fe 0x136c1e686828353) (w 0xc0c08a630e0a 0x8dc642873b0682 0xffc5ca81390e36 0xe74453806500b2)) (q (w 0x12d408f41818526 0x190c41a86ff1026 0x1b7c62981db003e 0x55c144805900ca) (w 0xb0c17282e90f2a 0x1f340c086df053e 0xad439d81a90fba 0x2e541ad8c85042e))))) (q (q (q (q (w 0xc032823707fe 0x55e14988a700b2 0x606453820b024d 0x60409383470929) (w 0x1eac14988a70136 0x55e420812782ae 0x49c001809b09d9 0x6a668389528303)) (q (w 0x3ce2105c52b14d5 0xc7c1cd821786ca 0x1bfc001809b0216 0x1f342c6880f1082) (w 0x165c75d4293824e 0x1e5214fc1270f9a 0x9fa149c29f0526 0xd3c110820b8416))) (q (q (w 0xd2415b827e853f 0x358c11b880f100a 0x1f3442086b10b2e 0x49c0c086490216) (w 0x201215bc14300ca 0x16342cb880f053e 0x19409281570f9a 0x1eac0c081270c92)) (q (w 0x82c0324157856e 0x27c42ba896a8417 0x82c11c8f7f144a 0x16342cb880f100a) (w 0x49c27480650f9a 0x21040ab82930302 0x165c3e64157824e 0x82e09388050303)))) (q (q (q (w 0x1e5429c840d0e41 0x13a43048f75122a 0x82c28e81570e76 0x314a093c1270f9a) (w 0x26c282415783ee 0x204c32b86090f2a 0xe601c880f0bf6 0x82e5868b3109e9)) (q (w 0xd9404d810b1029 0xa4e30487950006 0xe61498f390071 0x363a105c5fb0415) (w 0x16445342938006 0xe44208039053f 0xade34c844a8073 0x26c085815516d9))) (q (q (w 0xc14f86df101e 0x49c3f48433086a 0x26c085833e85cb 0x1bfc6c7873a85d3) (w 0x49c3f4889b0342 0x203c001815505d2 0x1c1c1d542e9853e 0x1fec174833f875e)) (q (w 0x13dc14f81270fd2 0xb9609387e905ca 0x26c08581550735 0x50c0a441558c82) (w 0xfac36f8ccf0e76 0x13343e684170872 0x113458384f309a2 0x2b7c1dc860d094a))))))) (q (q (q (q (q (q (w 0x183c19088a702aa 0x258c09387e90ff6 0xb9414f82fb0072 0x13cc1df8f888293) (w 0x30941f589c10f9a 0x74411b8ca31262 0xe44b188050ff6 0x5244098065053e)) (q (w 0x42c22481270fd2 0xe440281810006 0xcfc2ff850a8293 0x165c45341558aea) (w 0x60601c88050f9a 0x3ce44f485bf0701 0x31b40c08059022e 0x17fc01c896300ca))) (q (q (w 0x1bfa032c1490f2a 0x1fec21f887112ea 0x17fc40989330136 0x49c3f48b0100ca) (w 0x5243ca860b00b2 0xebc5588a6e8137 0x1f3420b80030136 0xe4032880f1a86)) (q (w 0x11240a487950bfe 0x1f342cb80030216 0x203a032c039100a 0x204c24586ff157a) (w 0x17fc2798a1102aa 0x1940c08059162e 0x201409387e90ff6 0x1e54001803912c6)))) (q (q (q (w 0x16544a440398292 0x26e301803880cb 0x12ac30186f70bd1 0x24a2085c4ad094a) (w 0x1124093c475070a 0x1bf432b86f10b26 0x180c02c84ad0e02 0x38ea085c10b0df6)) (q (w 0x42c49084ad0c0e 0xeaa085c6f7094a 0xb7a0a4c10b0dee 0x165c20b86e500de) (w 0x10e436086f90de2 0x556085814909e6 0x2e4c4f48dbb172d 0x255450081650dce))) (q (q (w 0x11342398d8b04d6 0x180c4b186f709ea 0x42c0a483b3075e 0x1baa085c60702aa) (w 0x4fc47a41498c16 0x25120aac85113a6 0x1b9a0c0c005010e 0x181c0c08c7f062a)) (q (w 0x2d920c0c14905f6 0xa7e001839f0bfa 0xa740c0812d08ca 0x52417d81550d82) (w 0x526093810b0dfa 0x1bf41488127053d 0x524374860b0216 0x1be20aac12d08ca))))) (q (q (q (q (w 0x1ba414886071312 0x1bac034810b0dfa 0x23d40aa81730c16 0x249c57d41558292) (w 0x15c02a80fd0303 0x4fc005816f02da 0xc4cc429f82aa 0x4fc02a81750522)) (q (w 0x2c3018afa85bf 0x112433d805885cb 0xb7c67c82e50476 0x554002813f053e) (w 0x1bf40a486e90b1e 0x52600181270216 0x1aa20aac6031d85 0x5243768155138e))) (q (q (w 0xb020a4c10b0dfa 0x556001859f06ca 0x1bdc21d83370d81 0x17f438081490dca) (w 0x42c37e84751252 0xc2c1867e8477 0x554376823b12f6 0xe40a48127024a)) (q (w 0x11d4494894b0c06 0x1be42fe87010b16 0x52608586fd0c0e 0xc542698afd14dd) (w 0x49c224805908e6 0x17f4301860b0006 0x1bf430386f90b16 0x11220a4c1490216)))) (q (q (q (w 0x1be42c581491d86 0x42c37e86030c0e 0x1322085c003024e 0x49e2ba870713ba) (w 0x6fa0a4c6010071 0x1b9a0aac12b0252 0x8ee6ea86a31876 0x3b7214fcc131369)) (q (w 0xe2160ce9f1a6e 0x228437342df8bf2 0x248c160829f1212 0x39fc097817502da) (w 0x1b8c11d86e30dea 0x1bd40ba89231cfe 0xa7e3ad86f88477 0xb06365806f0f09))) (q (q (w 0xb96370806f0f9d 0x1f8c36a8ec70f81 0x1992174c3e70ee6 0x7842cc83910442) (w 0x42660b8108866f 0xcfe37e80d70f25 0xd1e05e85d717ad 0x2e7416880bd135d)) (q (w 0x3a427a42d1809a 0x1b74038855081d3 0xd3e6da80288693 0x18321cec5ef0071) (w 0x172c16f43cd8b82 0xd261a487ca87ff 0x228a206c5d30c69 0xc34d44338282)))))) (q (q (q (q (q (w 0x1b8441688108897 0xa1c13f807f098a 0x1cf41af836506c6 0x12563ff8b790c3e) (w 0xad418180e3125d 0x187c436873d06c6 0x76c3cb87ff16f2 0x352a24ac49513ae)) (q (w 0x13be0f584ed86f2 0x2de4277887f0711 0x13be39e835f06ca 0x5fc1bb81870dc1) (w 0xd7c5bc84ef061e 0x26746a541878e7a 0x213c0c3808918aa 0xd8c5bc835f092a))) (q (q (w 0x7cc346867e830f 0x1b82187c0031b4a 0x369418780830da6 0x7cc43f820f0e7a) (w 0x61c27383651596 0xc3e1af8003000e 0xdde00184e70891 0x1f7c07182a30a41)) (q (w 0xc540af873d0116 0x1644728d4b12aa 0xb14060818706ee 0xc3c35e82c90f2e) (w 0x1af41648797070a 0x187c6d2430f861e 0xdde3ff830f16f2 0x3714406805914ed)))) (q (q (q (w 0x258c3e7830f06ee 0x61e1b18003030e 0xc3e5bc84ed06bd 0x2aec53085570389) (w 0x2140b943778006 0x57c63a8d4a892b 0xc3a276c23716f2 0x1824565430f846e)) (q (w 0x29a426b44ef849a 0x2de41b184ef1372 0x1804276806906be 0x2044212858d03da) (w 0x2f2415186e10e7e 0x8dc3e7830f030e 0x358c4a989a8861f 0x2f5c11b8601118a))) (q (q (w 0x1312212c6010c12 0xd546b187ff0352 0xec0e241a9861e 0x6a44088abb14c2) (w 0x1cf43e78797071e 0x328a01dc0030dc2 0x22244b188111cf2 0x1b84212803b1072)) (q (w 0x9e404480830e7a 0xd5405e8d630d7a 0x1f3c18780530ffe 0xa24369403b846e) (w 0xc3c39e824d1572 0x8dc01d835b06ca 0x20ca01dc0030dc2 0x51435e40bd8112))))) (q (q (q (q (w 0x2f4029803b0106 0xc3c05e8da5061e 0x3cdc5ea865c8077 0xbb4676821b1db6) (w 0x13fc11082771206 0x270c01c8807030e 0x3d408786050c12 0x1af41c2879718fa)) (q (w 0x36940448087017a 0x20343ff864d0ca2 0x26bc50441a98076 0xd4c02689fc838b) (w 0xec05e81a9038a 0xc04380890d7a 0x134406089b2838b 0x1af405e81c504f3))) (q (q (w 0x16205ec0870112 0x2c003804d109e 0x3c9c0d48449038b 0x1af2176c0030076) (w 0x3ac203fc08300fe 0x6a433f430f8d2a 0xd56001803b1e4e 0x3121c7c00314ed)) (q (w 0x13442f84c506b2 0x1ffc1bb84491022 0xc79387cf101a 0x1342f084d086ef) (w 0x1b841aa8a7706ee 0xec40682ed00fe 0x1f3c05e873d0352 0x1c4c438407f8006)))) (q (q (q (w 0xbb64bd80bd89c6 0x2d9c088435598b6 0x1b140bd86c086ef 0x63c0bf86e4884b) (w 0x6d47554425884a 0xc50e41b98372 0x13b610b881a8893 0x7cc02785ff09cd)) (q (w 0x13be328859b0222 0xa9c36c842304ad 0x19442cd81110bfe 0xc2cb8ee31036) (w 0x20c38286d889ff 0x13c24984ff050a 0x44446f85ff100e 0x165c77186510b36))) (q (q (w 0x13be77184ef0006 0xe5a27fcb4911c1 0x6bc3e54505871a 0x14860018d2c835f) (w 0xe222ac4550071 0xb1c01c452b8c0a 0x14d62f18038858f 0xe229cc5c10bed)) (q (w 0x1704281453b909e 0x15062ee80388a07 0xe22a3c5df0071 0xc1cf45518bb2) (w 0xe660018398873f 0xe216ac5c105a9 0xc30c45578bda 0x1626001861a8b07)))))))) (q (q (q (q (q (q (q (w 0xe22e5c0030c2d 0x170422d445188a2 0x116622c803888b7 0xe22e9c5e10071) (w 0xc2d445d78bb6 0x169e00185a68b53 0xe6a167c2cf0071 0xc2d5439b8006)) (q (w 0x1766001887a8b57 0x25622edc00311b1 0x17044b145dd8b82 0x1786001882e8bbf) (w 0x29ba2f1ca6d0071 0xc55645e98b82 0x17be00187608bdb 0x2bfa2fac5c11625))) (q (q (w 0x2bd401c45f78b82 0x18062e08b008bf3 0x2c32301c5c115ad 0x2cec01c46058b82) (w 0x185e51f80388c1b 0x2fa230ccc190071 0xc5f7461b8b82 0x18c60018cbc8c3f)) (q (w 0x3a9a320c0031779 0x324c01c46578006 0xd0e2e083428cbb 0x368a32fc0031575) (w 0xc73046658006 0x19d62e088c48cdf 0x35ba33dc00312a1 0x1704338467f8006)))) (q (q (q (w 0x1a0e2e08eb88ce3 0x23a345c5c11de5 0x170459e408f8006 0x1a6e2e08e768d33) (w 0x374217cc5c105f1 0x38c401c46a18006 0x1ac64eb80388d4f 0x190a35bc5c11d61)) (q (w 0xdc401c46438006 0xe862e083a086e3 0xe2360c0031ae9 0x395401c45538aa6) (w 0xb4e00182d28da7 0x111a29ec0030a79 0x170409144478b82 0x13ae00184ea8247))) (q (q (w 0x2bea36fc0031179 0x170416646e38b82 0x1662e08058859b 0x307225fc5c1097d) (w 0x170447246e98006 0x12de2e084b68de7 0xe22d0c5a10071 0x17042ea448f891e)) (q (w 0xa0600182808bab 0x16fa37bc003104d 0x187401c45bf8b82 0x144e28980388c3b) (w 0x95a37dcdb90071 0xc38742578006 0x1c1647680388dff 0x29a2001c0031125))))) (q (q (q (q (w 0x17045c2470f8b82 0x82e2e0820a8e27 0xe238dc5c11415 0x17041874039881a) (w 0x103641e87a8861f 0xd746fc832f1e6d 0x3d4164813b0ada 0xb2604480871102)) (q (w 0x752197c82512dd 0xe141cb45c18252 0x1d460a18c7e8e77 0xe5a3adc81b072d) (w 0xe141c74761954e 0x1df622a84d08ec7 0x1e5611b86e30e09 0x181c2ef89611035))) (q (q (w 0x181c1ed47ab8e76 0xe143d583970f77 0x8dc3dd873a8f57 0x1d0a3d5c09b0f56) (w 0x182c05747bb8c16 0x2b6c05747ab8f56 0x50c3a887bb038a 0x1643be47bb8f56)) (q (w 0x1eec17d83150f2a 0x1d460a187510f56 0x1d3445980870cd1 0x2e6a334c1430ea2) (w 0x1d3600280870472 0x1d463cd85930f4d 0x18ec31c857f1a35 0x165408841d783ae)))) (q (q (q (w 0xf442d3457f8ca2 0x1a8c76443d18b52 0x1e9e576879e8f2b 0x1ea43cf8aed0f35) (w 0x1eee5c083968f57 0x335c0c847cd89aa 0x1f764158da48323 0x122c3f4caed0f09)) (q (w 0x12bc30287890f26 0x1c940bb878d1052 0x1623fbc7090cd2 0x1c940bb87dd0a7a) (w 0x1fdc5b287090cd2 0x1f745c087970cb6 0x18143c947f78bfa 0x1e5c3fb81111e1a))) (q (q (w 0x12bc08581850bfa 0x1c243ee878d1376 0x2cc402c865a8217 0x20a43758f0d0f26) (w 0x1fe63cb8b810f1a 0xa442998d0b1a21 0x6343fc86050f26 0x181c3c7810b0f12)) (q (w 0x1fdc08885fd0f2e 0x1aa2085c7dd0e12 0x42c5c087810baa 0x1fde5988dc68217) (w 0x1fe650084670be9 0x1f745c08ac30e35 0x33023fdc4e90216 0x1a64538878f1162)))))) (q (q (q (q (q (w 0xa45c0878b0ff2 0x1e1430787930216 0x12ee25d8b308c1f 0x107434886a50c1d) (w 0x136c3c1878b0f0a 0x1e4c3fd84bb09b2 0x1c242458787082e 0x63424587e90f1a)) (q (w 0x122c53e441d8e12 0x1b2a20ec41d0e12 0x119c2fb44bb90e2 0x6144ba45f7899a) (w 0xe5c37587970052 0x1e3430186991422 0x1e243ee87091702 0x1c6a307c10b083a))) (q (q (w 0x1e2430789c10c02 0x1f745c0878d083a 0x67c5b2410b8216 0x16fc34c8b8a883b) (w 0x12b44e08da50f76 0xd82256c10b0f1a 0x159455b845b0182 0x4e46b281670c46)) (q (w 0x16fc02c860306f6 0x183c5c088788c1f 0x1f32256c10b095a 0x183e256810b0336) (w 0x10261dc84091525 0x11bc6098a8f04bd 0x5b420483b3094a 0x4bc02184f71746)))) (q (q (q (w 0x19642df446f8336 0x1e34256819b0c1e 0x61438444a58216 0x62425d8788895b) (w 0x335a25dc78d031a 0x183e0b580a100be 0x1a463c688711e61 0x2045ab89eb0e85)) (q (w 0x2460b7809100fa 0x2460488c6516ad 0x46431c82150c4d 0x53c0a98cd70a46) (w 0x284307805f16ae 0x642048c091014e 0x246048807d0102 0x2d5c71c8e4116f5))) (q (q (w 0x1a440488031007a 0x12ec384409182ea 0x12b437540918122 0x5242af40a78122) (w 0x12943cb8b650f26 0x18942bc8aa10916 0x1bac3c681930f12 0x1c92053c0a70122)) (q (w 0x24437580a702f6 0x303a053c7ef0123 0x13dc6d784b9103a 0x6540c787890dd6) (w 0x1b2c0ba878d014e 0x62438440a78122 0x24604886cb014e 0x29e03e80810e85))))) (q (q (q (q (w 0x302a08cc0cb05b1 0x46a04cc0630132 0x4660318a110232 0x21820a7c58f072d) (w 0x2d941cd4153825e 0x24465886fb06ca 0x69c2bc8d9b09aa 0x13dc3c68625094a)) (q (w 0x26c2644191834e 0xd3a16cc4a50766 0x13dc16c84171376 0x1e3c3c2878d0086) (w 0x3a2c01444ad8336 0x1e1402184ab0e4a 0x45401444ab8916 0xefc24584ad022b))) (q (q (w 0x12ac16c89bb0052 0x5243c7878d0dd6 0x1c9216cc785094a 0x1c40378769015e) (w 0x644365878505b2 0x12ae1df8bce85b3 0x1e340a9c19b02a5 0x15c41698784895b)) (q (w 0xe5c2ea837b0c76 0x13cc3658417053a 0x36943c9858b0c4a 0x12ee3c784a5095a) (w 0x1641d58b090c45 0x148e252878d0baa 0x12b46d283d90f09 0x12ee25d85230f1e)))) (q (q (q (w 0x21e22afc4a509e5 0x205c2d44579895a 0xdec31d8dc10ae2 0x16429187930c4a) (w 0x157c20b85790baa 0x85c1cd4523894a 0x157e04885fb16ca 0x1e4425d84ad1b4a)) (q (w 0x16343c986ab0b26 0x12ee3c2878d0a46 0x12ec04d452385be 0x154458b8e728af3) (w 0x1e4c31a8f570cbe 0x284420b86ab080e 0x13d427b8b8105b2 0x12ec3c28da50f1a))) (q (q (w 0x12b439281910582 0x157c3c842c18a46 0x25d43c9878f071e 0x357c08a8587077e) (w 0xb040d286eb16ca 0x1e5c6d2809108ea 0x1c940c886cb0f0a 0xa208ac523095a)) (q (w 0x10208ac1150af2 0x2844020c37b1ed6 0xb0608a878d09ea 0x148c16082d909e9) (w 0x1da429e87908583 0x1c940488665071e 0x1e1404d802912ea 0x3694048879716ca))))))) (q (q (q (q (q (q (w 0x1b2c25d8115095a 0xb040d286eb0322 0x185208ac4bb05be 0x160431d825b0292) (w 0xf6c1cb419185be 0x9540e885df12c2 0x160431d8e0118b2 0x1852160c191070a)) (q (w 0xb661608d5304b6 0x6460c880590e75 0x16042dc82551711 0xe3e6a982d904b6) (w 0xc8458a85e50b95 0x6441c7857f101a 0x96c2c085b90a62 0x15aa0c8c2c11aa6))) (q (q (w 0xb642dc81910a4e 0x16046a9825b04aa 0xb0642c871c8323 0x1e7a16cc5310b11) (w 0x47a1c7c70b031a 0x1b043864045808a 0x7341158f58895b 0x12ee19085ca839b)) (q (w 0x5e17f801705f9 0x148e11d81930e21 0x1c520a7c62d029d 0x309a2afc7e3031a) (w 0x247a2bcc78d10e2 0x12c34b83ef07f6 0x1d0440c8413002a 0x16342aa80910f06)))) (q (q (q (w 0xe0c1ec40158842 0xa9c2e187688097 0x108c69886cb0512 0x22540258787082e) (w 0x1e4c0a4878f05be 0x1e0404884e9002a 0x5604d802901b6 0x52416f861513d9)) (q (w 0x187c14485750c76 0x15843c688710d96 0x454384809b02c6 0x16342bc43ef8f02) (w 0x543c483ef0f26 0x12ac04d81630ac2 0x1eea00ac09b0052 0x1fdc02c43ef8fba))) (q (q (w 0x1e34048848b07de 0x27c21f7c4a50f12 0x42c2ea80590272 0x2e044a443fb87de) (w 0x131a255c76907f6 0x1e046d281970cd2 0x1294085838309aa 0x12ac1f783b3075a)) (q (w 0x2202085c3fb0f76 0xece04380891e3a 0x1e121f7c58d0f51 0x2254101c0910406) (w 0x129609f861a87f7 0x12f2255c0890d09 0x9ec32944bd8c12 0x3c2213dc13b1796))))) (q (q (q (q (w 0xec413a8d3303d2 0xd8a0f4c3b7076a 0x352c62281e911d6 0x4ec13d83751aae) (w 0xe142528059037a 0x2de46ab41e983b6 0x25cc0de85190276 0x7dc29681e9046e)) (q (w 0x2bc2fd84a503da 0x5d429b41e98c12 0x2d9c1b28be302da 0xe14252813b1796) (w 0x26ca0f6c2370512 0x8dc25581ed0382 0x182405784a5115e 0xe143b041ed83d2))) (q (q (w 0x34cc1e38c4284eb 0x9e4186827704ea 0x50c268830f0182 0x2ba13ac50300b2) (w 0xa1414486091d52 0x2bc0f6827503d2 0x50c0b742798c12 0x50c3d1427b82ea)) (q (w 0x9e43508c570d7a 0xa241c284a504f6 0x2bc0f68275050a 0x12f430481e90bf6) (w 0x4f40a0888283d3 0x9d61b2839883db 0x89213cc2210165 0x21c213dc3210926)))) (q (q (q (w 0x3c5c4404399911e 0xed614885a68763 0x22fa1dbc4310fc5 0xdac157443189f2) (w 0x14402d8158894b 0x6fc0e1856e80a3 0x5d40288c5a80b7 0x12f60cb8c2080a3)) (q (w 0xe5a21dc88f0875 0x2b7c02c44c78b7e 0xee644783b889ab 0x218228cc88f1051) (w 0x223c4dd452d911e 0x1606447890a8af3 0x28422c9c88f1241 0x223c00645c3911e))) (q (q (w 0x264478008801b 0x2cc22e8c88f0ba1 0x223c583460f911e 0x187e4478a4c8c37) (w 0x2c2a312c88f1605 0x223c3ae4627911e 0x186644786188ca7 0xeaa32fc88f1961)) (q (w 0x223c19943ab911e 0x19964478d548667 0x366a1a1c88f0685 0x223c6764685911e) (w 0x1a5e4478a1e8d23 0x37f234cc88f183d 0x223c7cb46a5911e 0x1cee4478b968e23)))))) (q (q (q (q (q (w 0x351a1a8c88f06a1 0x223c135475d911e 0x1aae44786aa84d7 0x1a223b0c88f1491) (w 0x223c1364689911e 0x1da6447888884db 0x12fa166c88f0599 0x223c05a44bf911e)) (q (w 0x1e36447885c816b 0x131232cc88f0cb1 0x223c76644c5911e 0x58644781608f77) (w 0x1c4a3e6c88f128d 0x223c1054713911e 0x102644784088417 0x262237c88f08dd))) (q (q (w 0x223c08c4099911e 0x54e44781528233 0x3892069c31f01a5 0x38c5e947dd8b32) (w 0x1d8c3d747e98f62 0x1ec23b1c5550ed6 0x1fa4394476b8c0e 0xe8c41f876a8fdf)) (q (w 0x85c3ac476b874e 0x14c45a884ba8fef 0x244225dc5750b72 0x1fe61d383a90c5a) (w 0x1bbc3d9819f0415 0xe8c23c84990926 0x1ec42fd87bd074e 0x1dac39481490c0e)))) (q (q (q (w 0x1ef2105c7630f6e 0x31a43d9849305be 0x11e42cb83a51f0e 0x35c37783a3074e) (w 0x1fa43948bd301a2 0x82c3da87b10f5e 0x1dae3fc87638136 0x177c3b581170f31)) (q (w 0x1db23b1c20b0ec6 0xea41d187631186 0x230a3b1c20b0f6a 0x1dae3da83a90746) (w 0x147c20789b10ab9 0x16441d483a50746 0x16462e984d08abb 0x26c3f487290286))) (q (q (w 0x157414c804d00b2 0x1d8c3db820b0f6a 0x29143de420b8f5e 0x52416f87b50533) (w 0x1bba2aec3a90746 0x5ec36787b30732 0x14123b1c17f0306 0x1d8c1cf45058b1e)) (q (w 0x82c3dc8291071a 0x1ca467f888a8ec7 0xc8410587b90ec6 0x1ef419082750f7a) (w 0x82c3dc8291071a 0x9d42fd876a84eb 0xe8c52242758eda 0x14c42d3438d8752))))) (q (q (q (q (w 0x1ee4282876c8b4f 0x1fe404d45058416 0x1eca3b1c2750f32 0x124c39486ef06d2) (w 0x11e43f487d30916 0x1ef43d883a70746 0x9d43b1850503a2 0x1ee43fc855c84eb)) (q (w 0x1f521b4c7990416 0x76c03485a30d1a 0x147c2928415081e 0x9d41d483a50746) (w 0x82c3dc87b50b16 0x132282c3690f5e 0xea41d1829906e2 0x1a3214cc20b0f72))) (q (q (w 0x1ebc13a83a51f0e 0x162c29281db06d2 0xe8c1d4820b0f72 0x14143da82990f6a) (w 0x31ac343429986d2 0x1bdc3678c530546 0x31bc2b8827f163a 0x1644b98dc5046e)) (q (w 0x76c28282990bbe 0xda452285250f7a 0xe8c3da858b0f5e 0x9d410587b90752) (w 0x9940f487ee8533 0x9d417d86f30532 0x16411b82990c0e 0x52413a862d0f32)))) (q (q (q (w 0x16343d742758532 0xe1410587b9072e 0x14ac3c1420b84ea 0xe8c23c42758416) (w 0x1c1c1d54299874e 0x17fc3de4369875e 0x82c3c182990926 0xa6430587b08533)) (q (w 0xa663d9820b0f06 0xdc610586090f05 0x1ef21d2c36b1b51 0xdc43da85ff071a) (w 0x1b3a1c6c20b0f06 0x142c110843912ba 0x1ebc2ba836912c2 0x17fc2ef829900b2))) (q (q (w 0x1e0c3b6837104ea 0xe5c1c687b90416 0xe1c1b887b50b32 0x165c3d743718eda) (w 0x22cc343438d8f6a 0x67c07689f9187e 0x36941c1879906e2 0xa6614c820b0f06)) (q (w 0xa64377849908f1 0xe341cb860b0f62 0x82c3c183a70746 0x82c3c186090f7a) (w 0xa6610587830bfe 0xa2445780c50621 0x45c2b887b91392 0x1ef44c287b512e6))))))))) (q (q (q (q (q (q (q (q (w 0x1e6411b85ff0c12 0xdc414c862d00b2 0x82e105878304ea 0x371442981450379) (w 0x3364217427583e6 0x74473e860b1df6 0x177c32481db04ea 0x23c34541db8a3a)) (q (w 0xa660e8851d0b3a 0x9fc63180950565 0xc5c2f48d2f050e 0x2fc05d84530182) (w 0x220c14c84d10a5a 0xc460e8859d0c5a 0x18d46038d2f1acd 0x134c30585dd08b6))) (q (q (w 0x289a1b8c00709a2 0x6541c7869b18f2 0xbe457681750306 0xe360e8862d0d16) (w 0x3af4122822d006d 0x266c69488510f1a 0x1c1c683710b7e 0x39f40ed859d0c9a)) (q (w 0x14742ef8b170c5a 0x1bb21b8c60b03a2 0x5dc614839912ea 0x21f409e870b0d36) (w 0xdc444183110532 0x31c4305842f077e 0x18b40e88e7d1df6 0x76c28e85df1b8a)))) (q (q (q (w 0x17fc4e4803a8533 0x177c4b985710d1a 0x8dc13f82890a3a 0x10fa01dc1db0532) (w 0xe6402084f70d56 0x19b415b404193b6 0xa661b98cfc83b7 0x1ea215bc3510b75)) (q (w 0x1a741ad431183f6 0x16401d831086e3 0x177a01dceef0c5a 0x5f408143738c0e) (w 0x5f604081728207 0x349477a438d81f6 0x1641b98b928747 0x18b41c78d2486e7))) (q (q (w 0x1b3463281a1045a 0xdcc73e8ef500e2 0x16fc0e8864d0222 0x18b44558c1b03da) (w 0x3b021b9c06902e2 0x7dc53c8eef1486 0xa2414e82850d9a 0x17543268295073e)) (q (w 0x74477d862d0c16 0x107401b8ebc874f 0x19341d3879f0342 0x5d445581d10c5a) (w 0x1cea01bc60b02e2 0x1ea42ba8dbb132e 0x306c0f68373006e 0x1a431680591156))))) (q (q (q (q (w 0x29ac67b88e8806f 0x39f403786cd054e 0x1a431685750c0e 0x12221b9c05903a2) (w 0x17a430183af0792 0xa8c654888308ae 0xe9e30381d10c5a 0x1b341d389970eb9)) (q (w 0x31c40348e7d00de 0xdc39380590a12 0x34a426943a78c5a 0xa0c1428d2f03fa) (w 0x74477d8ee70b7e 0x2fa0fec5711dde 0x32a414188831a5e 0x1bc36681fd0546))) (q (q (w 0x182c30383a71cfa 0x1c9c1b98ef500d2 0x4420fec62d006e 0xdce316864d1cea) (w 0x1aca0fec03703fa 0x1a447086ad17d6 0x384c26586e2874f 0xebc1e185e90912)) (q (w 0x35a423643a9862a 0xf264af87c70f96 0x20642f68ce90e5d 0x1cd439c873d0a66) (w 0x15c42ba83c900f6 0xac34681111dd6 0x160426884890776 0xfac03484750752)))) (q (q (q (w 0x177c2fe860b07e2 0x7f418a83a70c0e 0xea6326803700b2 0xb40fc820d1ee1) (w 0xf9458d80088793 0x44461583c90066 0x3232019c0690c9a 0x57c3ae83e583ca)) (q (w 0x188c70980670066 0x146424184810c06 0xc541d383a902ce 0xfc401b80690c9a) (w 0x177c63785fd0c16 0xe9e02c81fd0c0e 0x19ba1d4c9571ad1 0x1ec1eb446d86ca))) (q (q (w 0x7dc2ef43d788ba 0x11d63468beb1946 0x182c0b385190065 0x197c08f83c88067) (w 0xcc244844d019e 0xb540bc840b0146 0x241c0fc81cf041a 0x2c5c2b48c6f0c16)) (q (w 0x44401b8c2b0bbe 0x7f41d3898708ea 0xac326805900d2 0x1332015c607003e) (w 0xb401a83b9089a 0x181c2ef8b17090a 0x44401b8c2b0056 0x7f41d3898708ea)))))) (q (q (q (q (q (w 0x16c326805900d2 0x1640fe83a7130e 0x238434686b28057 0xc5403486ad037a) (w 0x1b8a019c0590c9a 0x3f407b8143037e 0x40a019c02b0066 0x2dc2684035893e)) (q (w 0xcc316888308ae 0xf9400440338056 0xcec303854d043e 0x27421c84350bfa) (w 0x59c27a84f31632 0x16e5ce82d4806f 0x10b474085fd07ad 0x193402c84050222))) (q (q (w 0xcc079813901f6 0xaac00440a38056 0x27c051810393d2 0x4446158037035a) (w 0x3cc034864d080a 0x3fc07d801d004e 0x19c02c80330056 0xde02c8b190272)) (q (w 0xdc02c857b1bd5 0x121c70984cc806f 0xac01b83570c76 0x19e32f84f2806f) (w 0xac01b848709a1 0x19b415f898c806f 0xd2051c20b0c9a 0x19a01ac20b1c42)))) (q (q (q (w 0x28c01a879f02ce 0x1d41dc86cd0796 0x1c2c23989f100de 0x17543938ec11cfa) (w 0x1d143d085bf1a52 0x3cc01b81d11df6 0xcc00980ff01f6 0xae31680590056)) (q (w 0xfd41b982391169 0x16457480590056 0x1640158aeb0056 0x31d45bc875c8057) (w 0xbc2019c23702be 0x118c1c840358bf6 0x19e1fc86de806f 0x1be6d08f9d1035))) (q (q (w 0x1e4c36e81951d51 0x62c64540a39022 0x3d4094800b000e 0x62e0c286c081ff) (w 0x1d220d6c2651061 0x6645a241fd81c6 0xe0c1888f28841b 0xc5632086cc8623)) (q (w 0x52e1c283830295 0x36944f388cb03d9 0x211c1c283830f02 0x12540f981ec8677) (w 0x1e046d280851742 0xdce42383850706 0x3441b984270d99 0xefc0ba879f08fa))))) (q (q (q (q (w 0xdce01783830f4a 0x103c1c8c3eb10c5 0x30a1d3c02f0ca2 0xbc1d3841b083e) (w 0x30e1c187a10e8a 0x30c03583910829 0x268423c802f0ca2 0x5cc0f6801303e6)) (q (w 0x36941c183850f02 0xefc2ef8f85108e 0x684366802f0f4a 0x4e1c18da506e6) (w 0x21c4418f93017d 0x194400980690112 0xbc3d283bf108e 0x1982009cda50706))) (q (q (w 0x52c1c187ad045a 0xc443d28da5033e 0xe0c3c0833b0026 0x4c18887a7070a) (w 0x5d41c28781005e 0x1e72009c3830676 0x17fc6d2838313c2 0x1e0463b842f0026)) (q (w 0x14ac1c1833b070a 0x18241c283830f02 0x4e1c283830f02 0x4c6d286951155) (w 0x4c4558da480d7 0xe1c51787708187 0xe1c3b883bf00d6 0x1dcc4ea88f1005e)))) (q (q (q (w 0x3694002813f009e 0x1ddc3058013070a 0xe1c2ff877f0c12 0x17bc22d84d080d7) (w 0x1b240ba84270ee6 0x2acc305817d02da 0x23c403588dd1b4a 0x50c1c3852b070a)) (q (w 0x387a0a5c0131b4a 0x27540ba8529084e 0x3194364814302da 0x182c00983850296) (w 0xe1c6d28ab30bfe 0x22aa035c06b11ba 0x4c6d28143061e 0x13c54187728297))) (q (q (w 0x2d1c0b9877f011a 0x2c07a813b0bfe 0xe1c6d2806b000e 0x52a035c6090026) (w 0x182c295816510a6 0x2240098c7d1166 0x5b209dc06b1b4a 0x4c6d2813b0286)) (q (w 0xa1c1ac83168277 0x4ec0b9806b0026 0x369409d8d011b4a 0x1ada09dc06b0026) (w 0x182c5b38f15046a 0x3694009806b18fa 0x50c09d83130a56 0x4a09dc0131b4a))))))) (q (q (q (q (q (q (w 0x36920a5cda50286 0x3c620b2c14b041e 0x4c06180f5060e 0xe1c3b881650296) (w 0x83e6d2813b18f6 0x2234183ce130bd1 0x21bc2ff8309017e 0x5940a5820f010e)) (q (w 0x31ec00983870ee2 0x2fe2958da50276 0xb22107c3c1005d 0x4ec0098da50666) (w 0x83c3e486da8593 0x134422982c90622 0x1a405f802f077e 0x17fc0d4804f010a))) (q (q (w 0x59463d838703d2 0x369448b8c6b0436 0x10a409d814b0026 0x9dc0f481bf01ea) (w 0x369409d8c7b070e 0x8dc11a822b02ca 0x4a0d4c52b0026 0x1a640a5813b122e)) (q (w 0x6a609d80130352 0x1ddc1df8f850185 0x2fc01784990c12 0xe1c09d810f1bb2) (w 0xcb400640c38352 0x8c4061877f0662 0x6a409d8013070e 0x30c55981728187)))) (q (q (q (w 0x6a40a58da5070e 0x1dcc0d086c88187 0x36940178aed041e 0xc42107c175070e) (w 0x86c0b6820f14d6 0x36941198a9d042a 0xefc0a580130276 0xbc05f83870eee)) (q (w 0x954481830e805f 0x14ac09d8c7b0482 0x4c0d480c300aa 0xcc43bf420f8296) (w 0x8cc0178a9d0932 0x376405f8013041e 0x2acc034813b021e 0xe1c6d280c300aa))) (q (q (w 0x4c30489170352 0x52c184814b0276 0x2732017c13b0026 0xc2c1828da502ca) (w 0x52c009813b005e 0x36941c2882b00d6 0xe5a017c3d90027 0x2fe0e8806b8026)) (q (w 0x6d40dd8c5d0ead 0x43e400873c8187 0x175209dc8010f9d 0x4c17f414b8c12) (w 0xa2c17184a082cb 0x26342fd88108353 0x4c3d482bd0e72 0x4942cf81488377))))) (q (q (q (q (w 0x4cc0a2840d0f52 0x83c3048792841f 0x4c77a8396841f 0x514295881b0437) (w 0x8ce77a875a8463 0x76a164c013028a 0x1f2c28d807500f2 0x2ac04d87db01c6)) (q (w 0x1e4c09e87390ebe 0x1d610582c90462 0xe5c489823f0f95 0x200c09e873900ea) (w 0x4c16482310f26 0x1aa03ac20f1036 0x1d42684079809a 0x1d6a0edc4590157))) (q (q (w 0x304055420f8026 0xb26304881a8463 0x181c40d42e3872e 0xc16178839a85ff) (w 0x18d2184c0130895 0xd8c03a84d31c26 0xdda185c0750462 0xc3e00984cf0b36)) (q (w 0xd72188c47700d5 0x200a189c0750462 0xa4c6ca87930c12 0xee41f581230dfa) (w 0x1f6c187860109a6 0x48e0098b670222 0x17ec03483eb0a2d 0x115c3ed8c0d1f16)))) (q (q (q (w 0x2ac229830b0a72 0xa4e18981db06ea 0x3c14981230e71 0xc2c1bc83750a72) (w 0x1f2c0ed8075038a 0x114c22b831306ca 0x1d418783970156 0x3e11880130f96)) (q (w 0x8ca055c1db0436 0x182400981db001e 0x26604c81188247 0x56404c8ca504bd) (w 0x26600580c7034a 0x46639c83a50e31 0x1d408c88a10131 0x76c0078ef50f52))) (q (q (w 0xe5c0dd881a80eb 0x1e4c15e80750dfa 0x3c77a87a90246 0xee203ac01303b6) (w 0x266268860108a6 0x46640d85fb1df1 0x1f2c08c80e310ad 0x1d43f387db0e72)) (q (w 0xb8c3c940758156 0x76c0078ef500ea 0xbfc05540758026 0x181c3ed407580ea) (w 0x263c055881b067e 0x1ea40ed8105063e 0x1b0208cc793001e 0x14340ba8719006a)))))) (q (q (q (q (q (w 0x46437e80e71882 0x2ac40d800f0f52 0x373a007c12300ea 0x4c6cb40358332) (w 0x466009875880eb 0x9c2091c0130609 0x4c13941598026 0x696009839e8333)) (q (w 0xc020ddc0130a6d 0x4c1cd41c58026 0x8c6009884c83b7 0xc0a119c01305f9) (w 0x82c111425f8026 0x9c60098a048447 0x19aa139c0131551 0x82c52f42938416))) (q (q (w 0x446009811085c7 0x1220f1c20b03c5 0x4c75240498026 0x4c1058be685fb) (w 0xc060098d8485ff 0x388206fc20b01bd 0x4c70443038416 0x8960098224860b)) (q (w 0x1a82185c0130cb5 0x82c0ec430f8026 0xc4e009853c83b3 0xa02196c0130dd1) (w 0x4c37f42818026 0x33610580cc8663 0x422105c01314e5 0x4c19b41098026)))) (q (q (q (w 0xcde009871a8667 0x148219dc0130fe1 0x4c13d43738026 0xdde00984c684f7) (w 0x53a00bc013002d 0x4c3fb414f8026 0x4e009806e8707 0x1aa037c36503b5)) (q (w 0xad40b24385954e 0xe460c48718870f 0x2f6a066c50f0199 0x19a40f443978fe6) (w 0x211436b84e28737 0xe966b6806a873f 0xcda1d3c2890375 0x360403543c99ada))) (q (q (w 0xafe15f825e8797 0x1e1c20b82d90b79 0xf662c6806a87af 0xc842c185c702c9) (w 0xfd60cf87ba87cb 0x1aa205c2890349 0x36b4035440d941a 0x10560418ba0881f)) (q (w 0x1aa20dcc0708b5 0x182440d841f8076 0xc6449a44278a56 0x24621a6c1db069a) (w 0xd3409284d10bba 0x2334506839f09da 0x7cc305842700d6 0x14ac00380210c12))))) (q (q (q (q (w 0x8421a6c0830112 0x16fc48c89e917a2 0x14ac2ff8427069a 0x221a6c089000e) (w 0x25dc64d876906e2 0x964004437183e6 0x841b889a918c6 0xd3411b827f0106)) (q (w 0x2ce4338425983e6 0xc5c2ff860b0836 0x9fc1b889a904b2 0x20c1a682370a56) (w 0x9660f980070042 0xa1416b82150eb9 0x964346842685af 0x1c16b89e903e6))) (q (q (w 0x964002868d1282 0x15d420f42d783e6 0xec43c43178c76 0x182418b838113d2) (w 0x3e4002894106ee 0x7cc12c868d05ae 0x4c4f4875c85af 0x250430482d71036)) (q (w 0x9643468285000a 0x10ba009c52b03e6 0x1ae212cc7550c0e 0x4216bc8e10b1a) (w 0x5d425e8c3f114a 0x1b4218bc1d5108a 0x8ec18b81110b36 0xc5e0ca84e90326)))) (q (q (q (w 0x1c321a6c0e71449 0xd34088859b121a 0x2145f5437181ce 0x107e470859b0222) (w 0x4442cd8dd50e19 0xdc420f81751192 0x634632823b02ea 0xc5c27481930476)) (q (w 0x3cb42c68e6286e3 0x30fc61082d6883f 0x380c088834d083e 0x8ec18b817506e2) (w 0x83218bc4e90326 0x60c393420d81ce 0xdc64c588e0869b 0x1f4a20fc4211ead))) (q (q (w 0x386a213c6fd0a36 0x3ee43c942398472 0x112e4f48b7a8853 0xbba229c2ab12f1) (w 0xdda22bc0f30062 0x30ec3ca44758682 0x31844e7888088f3 0x1206351834117ea)) (q (w 0x1aa241c62d00d5 0x305c0e2448587b6 0x12664c58896892b 0x204322850d03a9) (w 0x1f8a250c17501f6 0x5c2263c6d9032a 0x128607d81750942 0x248c0ba816709e9)))))))) (q (q (q (q (q (q (w 0x2240888da1066e 0x5c430384a10102 0x128604d80fb02ea 0xee400483c3121d) (w 0xce2030c06300c2 0x2a42fe82150c16 0x5d401884570242 0x13e442244cf81e6)) (q (w 0x10c42508175099e 0x10c2267c4a102ea 0x182218c4a102ea 0x115c090811b0196) (w 0x3cc27d88450062 0x12840ba84cf0862 0x18427c8c5a80c3 0x1f8a030c4a102ea))) (q (q (w 0xd343cf44319d2e 0x10c44c48090869b 0xa2408886070c16 0x28405480690106) (w 0x316c422803100c6 0x12840ba84af0a32 0x10ec212406180c2 0x22fc041c97b00c7)) (q (w 0x2112030c4a100c2 0x12840ba84250c8a 0x22fc21d897a8143 0x28625080a10062) (w 0x5d432284a10105 0x32a42e781108107 0x182c2fe8339042a 0x181c0908457082e)))) (q (q (q (w 0x3cc08d80cb06a2 0x316c45f80a102ea 0x1842508083108a 0x146420386348143) (w 0x18404188bf0142 0x14e404d40a98942 0x12a425a80a905ea 0x128404188bf0142)) (q (w 0x28403085191ed6 0x1862508083117e 0xec2041c94318b5 0x316c03080831972) (w 0x85424381208143 0xee4006803f013e 0x3240658e390a32 0x4dc02b83f31b16))) (q (q (w 0x20c1d8805f00a2 0x316c45f806102ea 0x1912006c0a1108a 0x34031800d02ea) (w 0x26a006c00d05da 0x7b435d80911fbe 0x4940a0812f0c16 0x5d445c806109a2)) (q (w 0x1aec7ef809080a3 0x504097860b03da 0x5d445c8061024a 0x5b202fc05108aa) (w 0x18435d818511ea 0x912031c1751172 0x5d4031886b1d3a 0x10c20489be80c7))))) (q (q (q (q (w 0x113402f806310d6 0x442028c17500a2 0x8ec47a8a2506e2 0x22040ca81930022) (w 0x1440ba88b900c2 0x26d424c405f801a 0x5d4610811101de 0x11d40c98cdc80c7)) (q (w 0x5d461081110476 0x17c03181dd0136 0x220202fc00d00a2 0x3bc0b5807d19c2) (w 0x18402f852303aa 0x3402881751172 0x4bc670893c80bf 0x22e4028805f0282))) (q (q (w 0x17e0308175001a 0xf430581cb0671 0x11ac48e844f023a 0x18421a865f0bce) (w 0x3bc25781750bfa 0xf60ba84af09f2 0x1c9a031cdb30221 0xdda041c70b02ee)) (q (w 0x9f4088409f8b1a 0x2a615381108143 0x26c2df862d071d 0x20a028c05100be) (w 0x26c041c5bf0c5a 0x192028c05f00a2 0x2fd40c0405f80b2 0x5d4028816d01fa)))) (q (q (q (w 0x5bc02b8055001a 0x1440068175027e 0x63c43489d880ab 0x2340e581c70392) (w 0x345fa86690022 0x46030817500a2 0x119201ec03d0019 0x6fc008803d05c2)) (q (w 0x5d45fa806100aa 0x5b2008c051001a 0x7540778481072e 0x3403081750a46) (w 0x11e201ec01100a2 0x23fc11d89230326 0x1440068011007a 0xc7c0e2400d82ea))) (q (q (w 0x5b40738b348023 0x4ac09486be807b 0x63438b8c65007a 0x13a44c889df11ae) (w 0xe1c026403d82ea 0x305c2c240518646 0x186150811080ab 0x442064c22b0221)) (q (w 0xffc12f40cb82be 0x1f62077c1e11472 0xc4c08840f38c22 0x46e737806a81fb) (w 0x11ea019c0330221 0x2bb473e411d87ca 0x38c42b88548253 0x313a095c2bd0052)))))) (q (q (q (q (q (w 0x4c414c413793d2 0x4fe34d806a8263 0x50607282250e71 0x61a0afc3310e71) (w 0x5ae35e8235028e 0x7320c0c3b700d5 0x2bb440141878542 0x7361498b72831b)) (q (w 0x6d60db81b50331 0x1e3a0dbc79d0f55 0xdf44a9422b8b2e 0xa9c15b427d873a) (w 0x69414e86d48527 0xa861b281ba8533 0x5607180150f09 0x6ec0ed829d1c09))) (q (q (w 0x247c27587ce85c3 0x43e6ed810e85eb 0x44200bce0f002d 0xca40c542838506) (w 0x1f3c1c187848317 0xc8e15e8dfa8627 0xcc6713848f0a29 0x1c8a19cc755085d)) (q (w 0x58c3b786550d56 0xbc4214825886e3 0xa740d242598f26 0xa74215823086fb) (w 0xa54112879e8463 0x24444c8f98844b 0x4340b1834d0c12 0x13421c3c00d0306)))) (q (q (q (w 0x34ac1dc891908d2 0x27a46a543978c0a 0xa2410b81ba873b 0x6ee302857512d6) (w 0x27a46f38e0d1891 0x6ec30487810322 0x2dec2938c70876f 0x444153880914d6)) (q (w 0x4942cf87851316 0x18ec234836509a2 0x18fc1dc891913d2 0xedc31686050aea) (w 0xc0a092c6090376 0x2ca42ec85e1093a 0x6ee08c81a506da 0xa541ec85bf0e16))) (q (q (w 0x1d143d086090f02 0x1e6c3cf84210f5a 0x2042153c1250f52 0x962181c62d07b2) (w 0x18b4092860907b2 0xd9c00b4259854e 0x69408c82970536 0x18243c28e5d057a)) (q (w 0x1f0c3a587cf029e 0x49428e82590f96 0x374c0014017854e 0x10840b18e750522) (w 0x5c0a440038b1a 0x240405b8044802f 0xe041088d290b72 0x13440a689bd0356))))) (q (q (q (q (w 0x13cc23484710872 0xe8448c89e90c76 0x5c07485750e26 0x1eb2022c60902c6) (w 0x1e4a092c7cf0606 0x3cc185414f87b2 0x161c36683990dda 0x1ea43c082950b1a)) (q (w 0x18b40a740f38f36 0x10bc0798323029f 0x182402281250c0e 0x39747cc4211802e) (w 0x10bc07982110f0a 0x182402281250c0e 0xe1c00bc149002e 0x23e41cf40458292))) (q (q (w 0x872079c17502c6 0x1bf2092cbf3013e 0x494342876f013e 0x58c17680f302f6) (w 0x5e0a48045002e 0x1163d683010f3d 0x27e27582f51021 0x28a2092c017066d)) (q (w 0x4aa108c50f0a22 0x181c0b1842f0926 0x34543a88609169e 0x52400b81251e4e) (w 0x22b41cc86fc824b 0x13da095c1110522 0x87607482cd1512 0x1ac7938119169d)))) (q (q (q (w 0x17d4234863906ca 0x16430286071402 0x1641c28609002e 0x87212cc149002e) (w 0x9640ba8125002e 0x105451941258292 0x1e04506804f03ea 0x8763cd87ad0f3e)) (q (w 0x11846948289072d 0x139c277804f0fca 0x18b40b1806b1dc6 0x6fa12cc1250c16) (w 0xa9421e81331952 0x11a4348850b09a2 0xe8448c89e9075e 0x30d44b0860504b2))) (w 0x177c5c985750472 0x133824a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,4766925861975119554645371895799839),(4,98967590600839),(6,1761313),(7,16107331696),(8,30239120105494),(9,1058469619772547207),(10,71031254910872694150127639),(11,1117021915707818015),(12,128654806835287),(20,14362787926),(21,118205755318287),(23,8188125263),(25,1058448727105191982),(26,788217356501598353),(27,594258975559423404115272974367),(28,129758144053362),(29,72544035516921804626026611),(30,128649974784033),(32,1013412731234263193),(33,123708548309149),(34,9150593969139238158394),(36,737845512785097024938428432422),(37,67077122154555),(38,15704932475),(39,1035928528602734689),(40,8633630235774381400086),(42,4665508860987150867430621143359510),(44,15704481907),(45,100067571810419),(47,128650578845743),(48,132503030833198),(49,1085460979356147758),(50,8188157999),(51,8855148803293526482974),(53,999534),(55,12684034080),(58,4464575984431777832985),(60,15704932462),(63,1116995523670302840),(65,837756400364838945),(71,9150666050926625734753),(72,12214255649),(76,8670933594925245292659),(77,1761394),(79,9150665977802995195936),(80,792727004046802990),(81,74962256072996693952176176),(82,124807254859944),(83,6715330995445109481526),(84,132503030603822),(85,131951261253742),(86,129754922918058),(87,100067303481398),(88,74957828498603295002517535),(89,463901001410535466),(90,1085491219684548812),(92,103366643605651),(94,1013396788047192097),(95,16711630958),(97,1035888393273860131),(98,842269899086971035),(100,102815948431406),(101,1058448728111824942),(102,4132543599405718667321),(105,30239120154649),(106,1053944577050763280),(110,8892393607402762928297),(111,14351814606019314769930),(114,1116992773749678110),(116,16175079584),(119,616525272614081764629946949654),(121,132506250911775),(126,1058448720527736864),(127,824254399992012947),(129,8892389086758758916231),(131,1035914781552861214),(132,614087780985137541250898649135),(133,119309226369078),(134,14362001441),(135,74962255964884462693777438),(136,1425454),(137,1067415240603983919),(138,123707273224246),(139,1085496717980688559),(140,66524480462880),(141,1117021362931564654),(142,4464630028179209642006),(145,9150666024533581332512),(146,136354945515551),(147,9150670557277314531480),(148,56219589029098475238391840),(149,1080987617304387608),(152,102816485187731),(153,41210956511946397285630355970262827039),(154,8264983605023549251617),(155,8892389084009711517726),(157,9150021957557917696032),(159,837756399827927070),(160,5030631847936425760756276324991006),(164,1892466),(165,1040433776759300150),(167,8855256873739986886710),(169,15100797085),(170,770202957992124550),(171,8671010148973494280327),(172,495422350444249102),(174,8264988108623579283489),(175,1080950780175638558),(176,72544183266517527542603921),(178,30790016974870),(179,129207717535959),(180,5903674260600472608903),(181,74961887160650262610231416),(188,12550815901),(190,716157013214765191),(192,1053968771675275360),(195,8892366574258851537069),(197,66524413141017),(198,72544035138572151088078880),(200,16174653495),(204,495421800352890894),(209,534852967607865303783185719431),(210,3758489632),(212,2373319253934111589751169952899106),(214,131956831371311),(215,1080943082922696719),(217,134152902312092),(218,60476293931022),(219,74962256262186366174445600),(220,30239724167190),(221,164715442963655823166349157785270147604509),(222,91819019944070),(223,94018043199622),(224,98416089710726),(225,124804368777350),(226,30790016876566),(227,92918531571846),(228,95117554827398),(229,99515601338502),(230,247603725700723652258024210438),(232,16711630971),(234,123155772473377),(235,132504574460085),(236,297135835857889432578000748568),(237,4026990624),(238,1008908581313396769),(241,255045873156951779398740230154),(242,12013895848),(243,10847144912192706764806),(244,69823362131476081516896302),(246,837756952268292154),(247,15704973435),(250,824254950284402785),(252,1035927981531660455),(253,1080966727188471920),(254,1040431573171953687),(255,1035927981531652230),(256,277330306866150144393750110242),(257,1080987068085764150),(259,1121528809910419486),(261,66524480274457),(262,5866771764703640297614),(263,16108011642),(264,62129185759311),(265,136903694180430),(267,16175161405),(269,1080966172868739182),(270,41210956499566996892740501884197322783),(273,264949393471234821048244518918),(274,5030592235064979891926442879434784),(275,14429667475),(276,10994736881380184383498),(277,1035927977303072822),(278,1116994972370288697),(279,1058442131310518414),(280,4464621033075253706769),(281,30790016974886),(285,123155503128600),(286,8892389113697934983342),(287,37178269374285633271619598),(288,1053937981860438154),(289,1053944578930204810),(290,85772108693537),(293,1085496716772622480),(294,86871284777103),(295,9039972015757404725309),(297,579418808948415062281202778248),(299,74961887327304886346448928),(303,30239925518358),(304,837755302798901281),(305,4058639506978097152031),(309,112163609108627),(310,1121528814138654798),(311,4058499894839557218318),(312,66524480471072),(313,8892393607397393236000),(314,8670987630975894544551),(316,770172164820566063),(317,36876702119272117585764384),(318,1085496714960543858),(320,36574175502948083540688913),(321,96768432914478),(329,1085497266796880017),(330,1116994974383554617),(332,8264789925497070354464),(335,126454038650904),(336,12683968544),(343,62126433886240),(344,8375664084311025746090),(347,1085497266796888209),(349,851283145722814619),(351,517944196267687955),(352,136349911810081),(355,102816485367922),(356,16107626607),(357,467997858884264306003884032134),(359,102816350888050),(360,128655344189563),(361,508966136890122288),(362,819754100241612915),(363,1080944184179867759),(364,128101225529400),(367,2039922),(368,9150404794864540024864),(369,2454451368531065316717697570570312),(370,1116971880478400527),(372,72544035688053640583184471),(373,842273747377578119),(374,123705662603297),(375,7969808679346279465096),(376,1117024661197946937),(380,74961665921324613804908633),(382,355810761995796494),(383,149740858032515981467977709750960246636550),(384,67078330368097),(386,62126165458976),(387,1117009269444927603),(388,16107126831),(389,8188272750),(390,102816485359770),(391,1116992773346951200),(392,131957100691578),(393,9150670557274964607008),(394,56220363783337422774288432),(395,87418624286753),(405,55315034689386229911437448),(406,32988503212049),(407,74961887327249360606584849),(408,1085492316041617522),(409,465521975853646970280265039886),(410,9187537022175688433817),(411,15704416366),(412,7896044163868395978783),(413,8892267458776789155865),(414,16712024187),(415,8855256894083166822423),(417,1117016413384679539),(419,134702389682331),(420,72544035327731581707747375),(421,549472143847866410),(422,1008908581716049953),(423,7896026175310087708686),(424,132505379938449),(426,10604478497),(436,132506923573449),(440,132496385908767),(441,15436038191),(443,102265118417006),(446,62126165327889),(447,8855446014477432381472),(449,1085496710933176352),(450,16108044410),(452,32988570320927),(453,16712040629),(454,968361341395017863),(455,1008908581581832225),(456,1080949679992348689),(458,355825057190502431),(459,9150670557274562576499),(460,15100747921),(461,69822365953252905672663086),(462,9150670557274294255736),(464,1117025214511349875),(465,72542411919679150279221280),(466,128658296487983),(467,11878760480),(468,69519949954308827194384399),(469,132506252411092),(472,8264852994036614610977),(473,8264929562377642434593),(474,508967238281003055),(476,14228750536),(478,553999935684001830),(480,508950193299922958),(482,8560329705973458714759),(483,8892371099301103132841),(484,128658296430639),(485,128655343640686),(486,1117019165787865203),(488,19940712121438404135620792215157440546),(489,269902968788146322503121567778),(491,72844274430684240670031904),(493,15705358447),(494,67705159069679698469011470),(496,968370137890807943),(499,131956428898385),(503,1080966172600033338),(506,132506251944089),(508,1080950781651591198),(509,9150666047630171619382),(510,13624639659),(512,74962256073004386170961950),(514,1058448728514551943),(517,11878727712),(518,126456320442426),(519,15704473647),(520,495439944778072078),(521,495439944778039310),(525,72543851175597248313688179),(526,9150598470542459920441),(527,7748141478195554279438),(530,86871620321313),(531,72544035363765328206815287),(534,1008893184392421391),(535,14362820694),(536,1035951070201561121),(537,96218006151307),(544,131956429430928),(545,123159598211216),(547,71031291804385585078034547),(548,67075511279647),(549,8892389089507538174006),(552,14295916658),(553,1085494517749325969),(556,14161174642),(557,963886882650996851),(558,9150666008038625108000),(561,1080950779504091151),(566,103907070435360),(567,8302012214354667348120),(569,14430150810),(571,131957100691567),(574,48384350666774),(575,47834259308566),(577,7718420539),(578,15705358458),(583,12147990642),(586,569520124632220564871901995030),(593,8855274878243026100282),(594,508939196640264221),(595,8188207151),(597,1040427732599824519),(598,702604426783162400),(600,62125561430054),(603,13758324851),(605,1085496714624704567),(606,788217356501590155),(607,1058469622054068339),(609,129207783759947),(610,1085466478256726191),(611,1035951069262037025),(618,1085491768768553075),(619,7748326125779135619086),(622,56523849661879034245808142),(623,544988886527975456),(624,1121499673859096746),(626,553973543646519313),(627,136354877866095),(632,15772303499),(639,5387097863744825712655),(640,194621209395299),(641,15705333875),(643,15705358563),(649,1099007514245226610),(650,124806650757288),(652,119311441690777),(653,1080990361923018823),(657,123155772538913),(661,1499250),(662,15100805274),(666,1099002567986659442),(669,842271545871089778),(672,15235440754),(673,15772000427),(674,2231327529916589210362270066475078),(675,15235178610),(676,8486322015905900060754),(679,1117024664621465768),(680,134705409843314),(681,16442933362),(683,16443416690),(685,67077592064059),(687,1035951070067343393),(688,963870386419859479),(694,102816283877533),(697,1058442681200550027),(699,132506923409578),(700,123709622509772),(702,74961886872385799047618608),(703,11677851755),(705,66528238829624),(706,252231818252902422),(708,66527433523256),(712,12013748338),(713,132506252378321),(720,8892389113149185663090),(722,132506923434153),(723,1049400842967154736),(724,508967238280806448),(725,508967238012370992),(726,87421711753358),(727,544983387358937119),(731,9150670557277851328681),(735,102265118482547),(736,8264857502584648368161),(737,123709622419609),(741,66528238960696),(742,508936997617000473),(743,614090803521236661190160408609),(744,136905037021384),(745,14161436786),(746,837769594504372278),(747,134704335839346),(749,30789547065375),(750,1103499570611110003),(751,15436898419),(753,15839436914),(756,136355281272947),(757,67706561224883587581935666),(760,1116979579207491614),(763,119311374565491),(764,950362888018804850),(768,129206979240051),(769,136355281313907),(770,136355616759923),(774,124259109658738),(775,132506923507916),(778,1117025214175510701),(779,10537295986),(780,112163609067634),(781,132506252402848),(782,837736058795597913),(783,1085496718383653076),(786,132506252378272),(787,136903761952921),(791,6641625099887354978334),(792,508963937866612783),(798,65289410679054060817121415),(799,1085497268072161425),(801,30239791243289),(803,851283144514666529),(805,1058470167984726155),(807,463043376430113066134853124127),(809,98968060395688),(810,123155906150433),(811,32989107322927),(812,123707608793245),(814,136905036890226),(815,123709286916241),(816,544997684231733304),(817,128655411011631),(818,842273747646120104),(819,14315123789751604543522),(820,118210050777247),(823,32988570443808),(825,14794739135668052885538),(826,6936818044912748806259),(827,1013396787845799966),(828,1801507478564585530),(829,74962256289192566078259256),(830,3186983),(831,508963937799495697),(832,3186987),(833,9150670538033914617971),(836,98967926169768),(837,1008908579367706720),(838,1058448728514674830),(839,1837536275583549498),(840,98967590625448),(841,1053969871657287846),(842,12550529163),(843,9150670554528199868616),(845,837756400364838942),(847,13097638680887109738530),(850,1085466478256726161),(851,70729060313450380912541810),(852,8188182587),(853,132506251927705),(854,711649014735487006),(855,435807790716356108556700885127),(856,842273747041992818),(858,1035908187906162790),(860,1080944184179867760),(861,702641815480746012),(862,1116972981198831736),(864,32439351377949),(867,8188125231),(873,10335969394),(881,6899902032168378056819),(883,684627416971264024),(889,842273197487636595),(893,14295728242),(898,71031291772857637833588850),(903,950359589014364275),(904,1121528814205804689),(905,1117025214511390835),(912,396364600662482975),(921,5756041752418271371295),(927,1085494515534741673),(929,819735405792378934),(931,8633918497494601515146),(934,8671005642625087955083),(935,62126366629905),(936,128655343607866),(937,6604650535400697315462),(938,391843957598208031),(942,810744151738220686),(944,123707608793247),(946,9150548933144977547322),(947,7896026202252887867535),(948,72844680538322124993282214),(951,86871619780641),(954,824246703410585742),(956,15772000413),(957,3800421137437027655711),(958,14429667442),(963,53332220182560),(966,123708749635737),(977,788217356300263559),(981,8855446063957603205152),(994,36574175471421786570547247),(998,3793263735438554786575352534868118),(1001,544983388365709337),(1006,711631420736790558),(1008,1008905284121591904),(1024,544988887064903712),(1028,1085496718316134569),(1036,508960089509019718),(1037,16108011631),(1039,131956831797359),(1041,4058747620858488348719),(1042,9150621011627119288416),(1049,9150427321111833264248),(1050,66524144877606),(1053,544997681010171936),(1054,1080949679992578107),(1055,391858252256043039),(1057,9150404799262586429472),(1058,123155906691105),(1061,9150296712869919252510),(1069,1117015862554853409),(1071,128655411290235),(1075,102816283861146),(1081,7748127963547710390351),(1082,6752269527285920596103),(1088,1008886590141939808),(1090,6862904954082770862138),(1091,1116992773615460380),(1093,103366643679391),(1096,1013429227398774944),(1098,9150593984536427307062),(1099,123154966626337),(1100,1117015865104793657),(1103,131951999442974),(1106,720663362091032723),(1108,2040035),(1109,102815008735374),(1113,842269348257251467),(1115,129206375112879),(1116,118208238706835),(1117,9150301218122102784120),(1119,123155906756641),(1123,544997684567400465),(1124,8892118861434395500689),(1126,126454441304094),(1127,128653464559646),(1128,1035930179346415677),(1133,84668301631510),(1136,80273610948686),(1139,4058499894839288782862),(1140,9150670557827942449320),(1143,65288746528717261354746001),(1145,1053965469784858720),(1147,123154967150625),(1148,132506251952273),(1150,941318849084186656),(1154,833263249520951440),(1164,16376537323),(1165,131951059410991),(1167,508960090381475872),(1169,123155504037921),(1173,1117021357562339383),(1179,1080987066475348001),(1180,87421510377614),(1181,1080950775276232734),(1182,1008893738108371040),(1188,8188182575),(1189,136349642858551),(1190,131946630225967),(1193,134156593750204),(1197,1080987063321100335),(1200,132506923581610),(1202,508963939007725615),(1204,958573),(1205,8892393616199057277072),(1206,129207784038539),(1207,62129386938385),(1208,4381525416582241217224683948228744),(1209,1062978719843836079),(1210,554009280458784793),(1213,86871888822305),(1214,657603620183785518),(1216,1080947483117223969),(1217,34760712756848120325087279),(1218,1859767),(1221,8187928623),(1225,87421241942158),(1226,14094393491),(1227,1933493),(1232,8633913992245169840270),(1233,1540205),(1236,131953543487632),(1237,4464621029226963460151),(1238,4464621029226963460152),(1241,102816283967647),(1246,851282596235452572),(1247,123709018071197),(1250,56221507693169416856551482),(1252,544997684567400496),(1256,614090803336724207551904940176),(1257,1013406134097363089),(1258,1013410532143874201),(1261,15101141152),(1265,8264798946442770391065),(1268,16175161525),(1271,252231819058208790),(1272,15772262554),(1273,16711598166),(1274,67623992098848),(1276,1013412731167121555),(1277,6715263390866586460175),(1279,6973675491067398676618),(1280,15705194700),(1281,797232803033186448),(1286,126456320352314),(1287,64684246680382504472526987),(1298,788217356233130129),(1300,508966138500882511),(1308,3800470679781707800623),(1313,4464621029226963197977),(1319,851278747542053002),(1323,15772303565),(1330,115462278439051),(1331,4169428084752130891850),(1333,132506923630768),(1340,968370137823649937),(1344,132506923581613),(1346,1080951332146298992),(1349,134156526633164),(1355,123708816728209),(1360,132506251944081),(1362,554009280526090272),(1363,16108044399),(1372,792729753094414482),(1375,297137346941367964621597106216),(1377,9150670557277784318166),(1379,102815075917981),(1382,680011),(1384,86871888371745),(1391,132506923581645),(1392,87971601793039),(1393,16376537293),(1396,15771885707),(1397,15772115083),(1398,508960090113040416),(1401,1103448436743397464),(1416,128656551919754),(1419,15772434637),(1420,15772115117),(1421,16376094901),(1422,16711639221),(1423,15906521293),(1427,1117022464121471155),(1428,15089945614031377539106),(1443,824246703410593939),(1458,136351656902713),(1459,1058448728716075162),(1464,14315123789751940145186),(1466,115462278439071),(1468,102816485294234),(1471,12550750365),(1475,126456051916854),(1478,131953610055734),(1479,1040428282691068039),(1481,1085496717980680366),(1484,87421443268750),(1486,1482931),(1497,6899902026121131114550),(1508,1040428282691272873),(1512,136355885244596),(1518,1008921229120831632),(1521,98416425255046),(1535,11031603344631304355874),(1536,508967234186854414),(1537,3837386685927263756335),(1542,116009148244110),(1545,963870386017198219),(1547,8486511180284925698087),(1552,788217906391654539),(1554,129207784546474),(1557,86871082655759),(1558,1117015863091470423),(1559,544997684567400495),(1560,4169459582458443063310),(1562,1085496717980590253),(1566,788217906391597191),(1567,788217906391621767),(1568,87971601784979),(1581,123155906789409),(1583,111063292403859),(1585,101716571013289),(1586,87421443252359),(1589,98967590600851),(1590,1117025214175502509),(1596,788217355763310608),(1602,103366643761311),(1603,968383331963191431),(1613,1085468127255675049),(1621,6457072074813548388382),(1623,436896997912944662),(1626,8892141388779454971934),(1627,846779546028318867),(1629,15771869323),(1633,8633913992795529773222),(1635,495422350444281870),(1636,8892141388778314014750),(1645,131955691233424),(1647,1117015867252736089),(1649,16376488141),(1652,15101263953),(1655,824245599737683998),(1656,752164363649351735),(1658,127004197142558),(1670,1080963972637270070),(1675,819741997224288271),(1676,98967590600782),(1680,463919145969926223),(1682,62126165450784),(1685,132506923376816),(1688,132506923434160),(1691,824246703410618515),(1693,70729060313450381449445510),(1695,824246703410593945),(1701,1116991675178483832),(1703,3800421135787424604191),(1714,13557522589),(1716,1035927975088218151),(1718,128658296397871),(1724,837770146609061918),(1725,3800466176182080233497),(1726,4058675553369449873430),(1728,128655343706227),(1731,9150620988537844391975),(1734,4058639521273291726862),(1736,391843957598109727),(1743,355810761995763743),(1744,15435948079),(1749,553975743206653977),(1750,15704383535),(1751,123709554942109),(1752,9150688561780017922200),(1754,463918595744325646),(1757,1085463728806281351),(1767,788217906391629969),(1770,87421711687819),(1773,1080950778497736734),(1776,8486322008206566809616),(1777,824254950418817166),(1789,544983387359035423),(1792,16174768301),(1793,16107036719),(1794,1116992772810154000),(1798,1085496718316142761),(1801,15906463915),(1806,1085496718316085393),(1813,53330072436767),(1815,6936818045460759527558),(1817,770176012641493006),(1826,614087779435331775747003375647),(1827,797197610338566158),(1829,544992183452057647),(1830,69519064343934264601337886),(1832,85771571437601),(1835,544992736026746935),(1836,4868174493749455839422537333293168),(1838,136351656296505),(1841,123155771932705),(1846,4464575989931483717654),(1847,1117021362931589240),(1849,1053944579600900150),(1853,1058457524204880006),(1854,102262836715598),(1858,9150422813660022513722),(1862,1053968769125146726),(1866,1058470170803527819),(1868,8633859946850014077069),(1870,87971601719435),(1871,824246703410520199),(1872,100616052662419),(1873,1116971880478531599),(1876,66524144861216),(1879,824252750724522122),(1886,837748703783444496),(1888,837753101829955608),(1896,4169428079254035488785),(1899,842273747645841542),(1903,5829819706114920800298),(1905,126458870489184),(1906,4464634545523806445655),(1911,1035930177131929702),(1914,1080966173405634672),(1916,9150666047630171045977),(1917,1116994970424639603),(1921,1053965470590263392),(1923,1117024664419237999),(1925,4169428084752130891790),(1926,544997680473178137),(1927,594257163425198727807384281120),(1928,5608467799828595679289),(1929,842269349062525062),(1938,8855473083357954695207),(1939,136355146301551),(1941,842260551761551505),(1942,1080987066341130273),(1943,1117015863494377505),(1945,12483747926),(1948,16175161532),(1950,123709554942097),(1959,8560262142083443318919),(1961,69521130654046725679284274),(1963,945816400256688142),(1967,644071377401937999),(1989,13557522591),(1997,1085462078800461854),(2014,136904298930380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc3c7804b0f09 0x15a41f5821d0c5a 0x4942ef85751726 0x4ce02c84848097) (w 0x1212025c1250096 0x8e602c821d824a 0x12c12cc3830f59 0xa9425d84e6852f)) (q (w 0x18b44f486910d52 0x177c5c98961052e 0x8e40258191024a 0x8e677d806a8097) (w 0x177c01d80030221 0x6ea001c7a90f36 0x1c2c0018781052a 0x1e6c21080450b7e))) (q (q (w 0x1ea43a287a10472 0xb8a001c1250096 0x2bb448f84df0936 0xa022c2110842) (w 0x1a2c03540038906 0x49440d80030377 0x11dc19b40038096 0x4940258003052f)) (q (w 0x12e783806a8007 0x49477d84e700d5 0x1c5435586f8854f 0x11a40a684d0859b) (w 0x24644f483a10702 0x30d430784f51e72 0x4942ef8b930c0a 0x170c08f414d8006)))) (q (q (q (w 0x5360a6821c823f 0x27242d5825107a5 0x14cc19283270726 0x5860d38160843b) (w 0x536092814d041d 0x3ce44de86150701 0x8b433d425193d2 0xb8e31c85e50c5a)) (q (w 0xb8c1cc896f0d99 0x14cc316879b06ca 0xc52171ceef1dea 0xca401d83990256) (w 0xb8c0ed8295045a 0x1e6c1288ef50a66 0x16431685bf1dde 0xc09282a7029a))) (q (q (w 0x4ae2db85a08007 0x53631d824f0c71 0x69e0d3865f09ed 0x2a2a127c0030a55) (w 0xa9e2eb86350806 0xd9431c85d709a1 0x27c4695861885c7 0x18ec2a8823c85eb)) (q (w 0x53211ec5751232 0xdf4366414d86ca 0x1b6218ac3990607 0xc8e3f186f90732) (w 0x5960ed834502c9 0x164c5ee823d0999 0x178c6958d31056e 0x8fc217423d8aea))))) (q (q (q (q (w 0x49440380030136 0x8fe127879700d6 0xb94149c2930221 0x15d42f1823f00f6) (w 0x8fe001806b1cde 0x39b43c4811504a1 0x10bc1c180150f1e 0xb4409280030136)) (q (w 0x8fe127806b047e 0x13473982b51bf5 0x1f3c04d842f0626 0x93c035823f0006) (w 0x32bc2108544847f 0x117c1cc87eb013e 0x20fc390894b1c0a 0x1e5c1df81651da2))) (q (q (w 0x1ff440387ad1022 0x8fc127806b024a 0x124c736818c813f 0x1e2444c8164831b) (w 0xe6417042e58f3e 0x1e3c3c986eb029a 0x1a3c16e8b28829b 0x1d540d287a10f52)) (q (w 0x534190811902ca 0x27c0c682e512ea 0x26c21780150186 0xc127806b024a) (w 0x59204fc555047e 0x1e143cd8e5d002a 0x27c04d842f0006 0x27e001824f00d6)))) (q (q (q (w 0x26c15a83210671 0x27c737804d1ce6 0x27e001806b049e 0xeaa061c5571231) (w 0x8ac72e414d8bc6 0x23f413941658642 0x187c1f186968457 0x15d42f1814d0b26)) (q (w 0x85e10b81da847f 0x139c1ed852b02ca 0x206c0018125013e 0x1c32001c125013e) (w 0x20c035409f8b2e 0xdc42cb82cc82cb 0x5de0bd81771036 0x15d42d285e306a1))) (q (q (w 0xef40788c16849f 0xa8c10a81110242 0x122c22284d10346 0xc40ba847d08fe) (w 0x10c41df8845117e 0x486006810d02c6 0x13440a88af30c71 0x23bc2458d21088a)) (q (w 0x5d4068801510ea 0x32ec1d88845117e 0x4340b183550c2e 0x105c6be4015801a) (w 0x1f041df80150242 0x3cbc218800d021a 0x209430b8cbb0762 0x1de43f0824f0fce)))))) (q (q (q (q (q (w 0x3c0c4228355091e 0x60c0b1806b0106 0x2c5a00ac1250006 0x2244090cce30aa2) (w 0x276c27a8cdb0772 0x20c0ba80d509ee 0x1dbc228887281ab 0x13dc1cc81a7082e)) (q (w 0xd54006810d02ea 0x20c07980d502a3 0x1ac0b180150646 0xc0bf817b0306) (w 0x5dc7714015824a 0xc0928183002a 0x560908a568007 0x69206ac0bf0005))) (q (q (w 0x128c3cd40f38536 0x3ce18e80f28243 0x4961178de30eb9 0x58e2ba87111a61) (w 0x5de2ba8b1712d5 0x5ee3e0858d0fcd 0x10fa0bfc3ef0f35 0x1f3a0d1c4f713b6)) (q (w 0x23ca10ac8110b1a 0x1bb201ec57f007a 0x8be21787ad0fa6 0x532139c5630a69) (w 0x1be20a6c575024e 0x8442a2429b8cc2 0x1234210891f077e 0x3a143d542cd8922)))) (q (q (q (w 0xb860bd81ba85bb 0x22e44e283e103d9 0xc763e986f485cb 0x1e1a191c04d0709) (w 0xd1604d833999be 0x29aa04fc09f0e29 0x162c09f42d985b2 0xd9e08387d2827f)) (q (w 0x1bf21b8c51b1045 0x109a03ac0750a66 0x9940fc43818a66 0x7fe13281fe83f3) (w 0x44211bc2370221 0x7dc08841f383e6 0x7ae0f5811083ef 0x232044c0890221))) (q (q (w 0x9fc088408d84ca 0xa16142811084ff 0x902152c2a50221 0x994156424184ca) (w 0xa1e1438110855b 0x207a11ac2350221 0x21c088438784ca 0x2160428110810f)) (q (w 0x44213bc2770221 0x268408842a38546 0xe7e13289048727 0x4421d0c265149d) (w 0x30fc08843af9792 0xede63681108763 0x4421deccb50221 0x318c08843d39572))))) (q (q (q (q (w 0xf86346811087b3 0x4421f1cc790221 0xac408843e5996e 0x31606281108563) (w 0x34ea1f7cc9b0221 0x9945c943f384ca 0xb2e13282ca87ff 0x442201c5730221)) (q (w 0x9943a344079166 0x105613286a68813 0x3a62214cb8f0221 0x994501442b84ca) (w 0x10d66e781108863 0x44221cc75d0221 0x2bc088443b96ce 0x7ee0fd8110815f))) (q (q (w 0x442227c9730221 0xf1c0884117822e 0x115653c8110878f 0x44222bcdbb0221) (w 0x22dc088445f8e7e 0xbae175811088c3 0x44215dc2bb0221 0x289408844658ed2)) (q (w 0x11d63d1811088d3 0x44223bccab0221 0x1abc0884479898a 0x1206317811088f7) (w 0x442125c2650495 0x1c1408844879192 0x12466108110891f 0x442129c26504a5)))) (q (q (q (w 0x274c0884405880a 0x55e0ab81108933 0x442174c26505d1 0x7d4088407f80fe) (w 0x126e789811083eb 0x44224ec4bd0221 0x1d340884187830e 0x128e25581108943)) (q (w 0x442254c6690221 0xecc088439b8736 0x12ae66181108767 0x44213ac2750221) (w 0x99407f403b8076 0xd601a811081ff 0x442257cc3d0221 0x5ac08840138026))) (q (q (w 0x12d6404811082d7 0xf211ec2650479 0x494088403d84ca 0x9961728110824b) (w 0x432088c4330221 0xf4035410d801a 0x5b43b3816e807b 0xa2172c00d02ea)) (q (w 0x162c18044339cae 0x124c04d872c8603 0x1cbc39c813f0cc2 0xc07287350e7a) (w 0x2334354413f85f6 0x12f600187270d36 0xef613e83bd0975 0x211413e8cc9056d))))))) (q (q (q (q (q (q (w 0x30c2ba872f15a2 0x1cf409f84bd0706 0x7b421a40c38006 0x3b0475e8c65033a) (w 0xe3c5218d2506fa 0x1e943d483010b7e 0x30c24183210f3e 0x4fe40d82391036)) (q (w 0x96211cc00d0705 0x4fc17d83cd001a 0xbec11c83cc856f 0x139c354413f827e) (w 0x4fe15b862d027e 0x10ca11cc4550d99 0x14cc15bc2fb0136 0x4fc04d82568603))) (q (q (w 0x4fc18087c70842 0x25f449e86d28603 0xc7618e87d086fb 0xc740428c6506f9) (w 0x26c3e883bf0532 0xc8418087e30f82 0x30c09f82fb0942 0xf9c63283808533)) (q (w 0x187404d80290f0e 0x3c40186b9056e 0x128409f82990fce 0x25f214cc0c305f6) (w 0xec462082b78766 0xc060ba81930476 0x39c0b684690b81 0xefc18e83b11102)))) (q (q (q (w 0x43418087e30f82 0x128414c8175001a 0xd12073c0c305f6 0x116426b80691732) (w 0x1f3c21088bb0d7a 0x206c25088110fd6 0x39c17d80c3027e 0xc06360871c8533)) (q (w 0x22404d83390b5a 0x1fac3e784210532 0x1eb4061813f1022 0x1a426b429981ce) (w 0x22ec35e84591732 0x26c1668028863b 0x1b843a7871c8673 0xc740448c650b5a))) (q (q (w 0x206c09f82991296 0x1eb406182fb0942 0x20443f587cf0842 0x16b411d429981ce) (w 0x216c1608193010a 0x30c07387eb0532 0x200a14ccd2501cf 0x16241f38c6500ea)) (q (w 0x187404d80290f0e 0xbec00783210d72 0xd1641e811880eb 0x30c14c8ae900e9) (w 0xdfc073813f0642 0x1ad203ac0e70642 0x4bc574861702d2 0xa660ba84c70abe))))) (q (q (q (q (w 0x1b740978ae91cb1 0xa644d5800f1e5a 0x30c0ca81930476 0x4fc03a810d02ea) (w 0x1f044128c0286fb 0x4341be87e30fce 0x2bb203ac0e700ea 0x206c2aa82fb0672)) (q (w 0x39e40888070f9e 0x4bc57481690d79 0x36d411d8069041a 0x43442d82c10326) (w 0x201c21080e702ea 0x1d43f587cf1022 0xe0c03ac13f0186 0x394445282b681cf))) (q (q (w 0x64c11d84870762 0x31041d9416982ea 0x178c149892311ee 0x1d42ba80e702ea) (w 0x10e2106c13f0186 0xc74044845713d2 0x1b842118787185a 0x1f3c27385e30526)) (q (w 0xa410687eb02d2 0x30c17d84a10136 0x1d42ba8191027e 0xa4e51c8028841b) (w 0xc763f18a390f81 0x201c3e7809b0525 0x13f409f82fb01ce 0x39e03a820d07fe)))) (q (q (q (w 0x225c13e82ab1a31 0x4340c88a391cc6 0x124c11d829905b2 0x13f408683210326) (w 0x4fc061831d07fe 0x1d410683ff09fa 0x1f3a061c0e7021a 0x43406188071472)) (q (w 0x8341ff84fd01ce 0x22940ea407580ea 0xec424388810187 0xe0c0af40e782ea) (w 0x57e001813f8e6a 0x155c0d383f90609 0xd941b586390e06 0x942106c73903b6))) (q (q (w 0x57c34d820d077a 0xc072872700ea 0x5d427a415f85f6 0xa4e466806a84fb) (w 0x276c0a88015087d 0x20e04180e909ee 0x57c0ba82930c92 0x546001873500ea)) (q (w 0xffc095833104a1 0x1d409f869b041a 0x54417d80e50e4e 0x20c363413f8006) (w 0x5442cc813f02ea 0x20e03a80030e6a 0x66c30d86ab024d 0x1b0438c413f9b5e)))))) (q (q (q (q (q (w 0x4fe09f825082a3 0x20c03a806b1036 0x66e18187a882bf 0x8ba106c2650799) (w 0x26c01483bf062a 0x1e943d4879b041a 0x2c5a106c32105f6 0x8be1d8878d0386)) (q (w 0x8bc6d8806f0c71 0x276c29684f5027a 0x26c17d83210942 0x1d40af820d0c5a) (w 0x15c4463406f8106 0xd941b5863b0d86 0x66c190842703b6 0x2344138413d8642))) (q (q (w 0x18b404d8029027a 0x1bc0cf81a10336 0x20c17d81530642 0xa2037c07502be) (w 0x246c1cc809b084e 0xbec1d18ea90522 0x1d40af806f0642 0x1be0418075027e)) (q (w 0x98209ec3b10d71 0x12dc31685bf0f1a 0x13341738272841b 0x119c2f186390366) (w 0x543c683b91b62 0x6ce0a984f513b6 0x57c106800d02ea 0x1be03a808300de)))) (q (q (q (w 0x1074180404b8096 0x26c0d9815302ea 0x1d417d804b1df6 0x1bc001873d0f5a) (w 0x1d4037873d027e 0x206c05f804b8006 0x1d61b8880280df 0x3ef42128a9712f5)) (q (w 0xd2041c27d0982 0x6541d886cd110a 0x5d43cf81dd071e 0xd942f98952827f) (w 0x34ac1a582a50d12 0x15d44b085d10442 0x10320afc2bd15be 0x121a0d9c04b03a2))) (q (q (w 0x57c0d941dd833a 0x177c037804b03a2 0x332037c04b05be 0xdcc03740cd891a) (w 0x76a025c04b03a2 0x124c0a0406f863e 0x8e20a0c73d0e5e 0x89416e81b70502)) (q (w 0x1e7c09087a90f5a 0x7b449c415f82fe 0x214201842912fa 0x694144829d1d7a) (w 0xa543d4872702be 0x181c025415f802e 0xbec241815e8367 0x200410a41b78096))))) (q (q (q (q (w 0xd41f381b702f6 0x57c3168141025e 0xd6025801705f6 0x854190827b02a1) (w 0xa401a81b702f6 0x12c17d815f0c5a 0x227c03540358366 0x4be02580170d36)) (q (w 0x2a920a0c17f00d5 0x504300878d0eca 0x6cc01a87ad052a 0x12b20a0c12f05f6) (w 0x16341a241518642 0x120c0a9821502a2 0xd601a812f0282 0x4fc241831702f5))) (q (q (w 0xdda09fc035025e 0x7b424c414182fe 0x1c2c1d881890d9a 0x5d4097814104c2) (w 0x506241813f006a 0x17dc16b85650945 0x276c27a826b0c06 0x5d4006860115d2)) (q (w 0x12c097813f0282 0xe0c39e4035806a 0x64425a8136825f 0x5d447c8424826f) (w 0x4fc35580bc827f 0x12c00b8136817b 0xe0c01a4137806a 0x64425a839c827f)))) (q (q (q (w 0x4fe01a804b027e 0x18c21a842902a9 0x5a407389230152 0x148a073c1750922) (w 0x4fc07381d503ba 0x39e09b80350096 0x3a209bcaa10489 0xd4073813f02ea)) (q (w 0x1ce434d84a6806b 0x1eb441d87a881cf 0x246c05140e9806a 0x6944c186a88147) (w 0x3a401a83210c5a 0x4fc2538810827f 0x3a6074862d006a 0x1ea41c7858f06ed))) (q (q (w 0x256a09fc0e9006a 0x39c09f8483062e 0x3a40258017006a 0xd425387a8827f) (w 0x50470184828283 0xd4073813f041a 0x5e074804b002e 0x39e00b848304b1)) (q (w 0x39c2cd83830f9d 0xdda073c035002e 0xd343cf838f062e 0x195418b87c081d3) (w 0x3a401a84830b36 0x834035403581ce 0x181430784f481d3 0x5c0738175006a)))))))) (q (q (q (q (q (q (q (w 0xd60ce8c12802f 0x17ec02580170291 0x15c41e840178096 0x39e00b83ca8097) (w 0x248a09fc017154e 0x2140ba83b30186 0x11ac063845a8187 0x1972063c4d102b6)) (q (w 0x44e15783650226 0x4f20a0c0e51359 0xc4209ec00f0922 0x5c09f82d10292) (w 0x10c4e8413f85f6 0x10e0068175048a 0x260436e813d0721 0x61438c413d82ea))) (q (q (w 0x2d450041518dfa 0x35e06b811c816b 0x47600b875101cd 0x5c00188cf01cd) (w 0x56e00b83da82ab 0x4fc0c88cf10955 0x102c190811d002e 0xa24187411d8642)) (q (w 0x5c08e8f2682bf 0x7740ea40e781ce 0x9c0de8101093a 0x5c40b780b70726) (w 0x39c0ba800d0186 0x4fc00b82fb02aa 0x1aac2378dae804f 0x12e431240b785f6)))) (q (q (q (w 0x5d427a80b7026e 0x4fc013815501ce 0x9c0a48484804f 0x9e17d801705a2) (w 0x392c74640b79292 0x5c02682b5004e 0x5c6c081488187 0x5c08d80b70186)) (q (w 0x5e00b80271b5a 0x5a013c15b017e 0x134200bc0270bf6 0x1824392402788a2) (w 0x2ba05bc003002e 0x39e30480c3802e 0x1cda080c6090121 0x1294384406580ca))) (q (q (w 0x5c3c08793022a 0x1cbc0878f328237 0x43e00b80030e4a 0x17fc3928b8d01a9) (w 0x1baa087c017021e 0x8c424f86cb08aa 0x2e343cb83fb0406 0x47608780170f26)) (q (w 0x182c03582f90251 0x4a608e82c9023a 0x4a477a8609041d 0x2e3405f811d823a) (w 0x17fc08e4129802e 0x3b4234411d8252 0x1bd4194858881db 0x209436a80ed185a))))) (q (q (q (q (w 0xb82076c7eb065e 0x4a6253811d823a 0x349457686130c61 0x3bec3168e7d0242) (w 0x48608e82910252 0x4840e883090239 0x6ec08e8e030436 0x26c08ec11d1c06)) (q (w 0x14ac061810e8243 0x44c44a4129823a 0x5c3c28d0d0f0e 0x44e0908129023a) (w 0x14cc63283e712c9 0x4de3e7845d0f8e 0x124c66f8c651d45 0x10841df84130f0e))) (q (q (w 0x23c09b842104ae 0x48421781291c06 0x4a2087c10f0226 0x43e08781d10612) (w 0x44e3c2889515d9 0x43e087811d0291 0x43c3c9811d0a55 0x14ac3c4410f802e)) (q (w 0x43e08e8017021e 0x5c3c0814f0f09 0x206c01d806a823b 0x67c1a1403b823a) (w 0x120c087819b045a 0x5c06a8724823b 0x35601d881b0a56 0x1cf42f8884b0cc1)))) (q (q (q (w 0x35429580c28243 0x3e4257403b8076 0x46e08d810e81ab 0x19dc36241298076) (w 0x14cc692867f0be2 0x1cf439a872b0e72 0x2fc01d810f0006 0xe6478741379036)) (q (w 0x3a8474e8e9f0d7a 0xec09481370342 0x4dc40d811d021e 0x206c05f81290a56) (w 0xea087c0b70077 0x17ec08780c30c12 0xec304811b0076 0x1dd40c586fc8077))) (q (q (w 0x6846ea807d0e32 0x46e1e086c4821f 0x11ec09282430141 0x1423b848103ea) (w 0x3c4018832b000e 0x173c0ba80170122 0x316c4228ddb011e 0x5c048872f117e)) (q (w 0xc6001873d0076 0x1cd408686770241 0x19c018803b0006 0x1cf439a85330e56) (w 0x30ac08d40318006 0x59467a40678e56 0xc4001803b113e 0x23c0dd852a8063)))))) (q (q (q (q (q (w 0x24401881751d3e 0x28640d80170076 0x131c1f38f5f0ee9 0x4340ba88971246) (w 0x28400b803b0122 0x206c07440a18062 0x14ac01880a10076 0xc600b803b0122)) (q (w 0xc2050c52b0121 0x5c01d80910c12 0x1ae408787e68063 0x1ea40ba8e9f011e) (w 0xc39c800f1022 0x3a600b803b0122 0x1c642098417137d 0x6bc0ca81890fce))) (q (q (w 0x146c074813d0dba 0x1ce43e5810d1036 0xc4304803b0006 0x17fc00b803b0122) (w 0xc600b803b0122 0x1ac00b8d790e49 0xe05b8003119a 0x17fc01dc017170d)) (q (w 0x2dc05f8002816f 0xe00185fb0006 0x2d94375849f07ad 0xc400b87890f2e) (w 0x3abc4c981be81d3 0x3a40f980630806 0xc042828503ba 0xf2a031c0310152)))) (q (q (q (w 0x18e031808587b6 0x9dc15289970871 0xedc2ba896102ee 0x13c44040e98062) (w 0x18c2ef80e8809f 0xffc0184063810a 0x2522042c0630bbe 0x18c6d080851b02)) (q (w 0x18c073800280c7 0x1e142ea898a810b 0x18a042c085002e 0x3602031c0850c12) (w 0x54c035814b04a2 0x18c0018031002e 0x1e142cd80ae810b 0xdac10540af802e))) (q (q (w 0xfd4506809f053e 0xc03181530062 0xc0578609010a 0x18242734063810a) (w 0xc04280af00c6 0x1aac0c786e680c7 0x12444be82b707c6 0x24406a80311a6e)) (q (w 0x2160ba8003002e 0x1aec4be818907c5 0x5d406a81111d42 0x18c0488003010a) (w 0x16fc4a44085802e 0x3a7c6ea89e2813f 0x2be0ba89230476 0x35600b810100c5))))) (q (q (q (q (w 0x21406a8da1013d 0x398c316898a813f 0x27c0428063071e 0x14c1cc808c81ab) (w 0x5d400189d50eea 0x21400b80630122 0x2a84018405381aa 0x18c0018053048a)) (q (w 0x912029c0d5013e 0x5d40188e9f07ea 0x14c00180170122 0x14e031809f01aa) (w 0x14c2fd80b7017e 0xe061800280a7 0x93c15489970a29 0x39cc11e857507fe))) (q (q (w 0x1e1c21186cb0ab6 0x1e14018809b112a 0x5c3c087890006 0x944739400380a6) (w 0xc08a803100d6 0x14aa001c0170076 0x522001c00300a6 0x5c050800300a6)) (q (w 0xe02982df00a6 0x2afc0ec40178682 0x16a41e782090c26 0x41410884db09b2) (w 0x28a440c8aed123e 0x2d9444c88870842 0xc07e82f11cba 0x113c2b8856f07d6)))) (q (q (q (w 0x8dc2ef8b7f18b6 0xb343ef40318006 0x3974576809b008a 0x316c07e82f11132) (w 0xc11b855516fe 0x201c19080fc8077 0x2dfc01d8c5b0f1e 0xc60018031046e)) (q (w 0xee00182f101f9 0x113c2b889c903f5 0xb4a022c0030bbe 0x1143f187c70842) (w 0xf8413f807f0512 0x177c22782750ae2 0xc01881fb046e 0x2652018c0310a56))) (q (q (w 0x116001805b0182 0xd8c1b283a70575 0x2dfc62d804506b6 0xc416f8003046e) (w 0x206c01885ff1036 0x13447098b268063 0x4e41bd8d6502f2 0xc414b40538006)) (q (w 0x18e161800280b7 0xa042c2c50005 0xdd4001409f858e 0x2de11b80028143) (w 0xa05fc53b0005 0x51400140c1828e 0x35609c80028187 0xa073c1430005))))))) (q (q (q (q (q (q (w 0x4b400140e986b2 0x3f61ad800281e3 0xa080c35f0005 0xd74001410586c2) (w 0x4461bd8002821f 0x8a208ac3630005 0x324001411b802e 0x47611a80028193)) (q (w 0xa090c2cf0005 0xde4001412586a6 0x4b61ab80028253 0xa09bc9f90005) (w 0x5c33c413995d6 0x4fe58e8002827b 0xa0a1c5f90005 0x22ac00141459766))) (q (q (w 0x52e3068002828f 0xa0a7ca650005 0x2c640014153990a 0x56e1f0800282ab) (w 0xa0b2cb7f0005 0x2e400141698cca 0x5c662f80028173 0xa00bc0170091)) (q (w 0xf940014049861a 0x5e6158800282ef 0xa062c0c50005 0xfcc001417b8d2a) (w 0x626165800282ff 0xa0c5cf2b0005 0x38bc001418f880e 0x66e4198002832b)))) (q (q (q (w 0xa0d9c4090005 0x3a5400141b7882a 0x6f635880028377 0xa0e8c6750005) (w 0x3e2c00141d98876 0x7b6445800283bb 0xa056c0ad0005 0x7ec00141f38ec2)) (q (w 0x7ee227800283eb 0xa08bc1170005 0x198c00140cb8196 0x82622380028407) (w 0xa105c4e10005 0x2dd4001420d88c2 0x4d609a80028423 0xa052c0a50005))) (q (q (w 0xaec001421585d6 0x89623280028437 0xa114c6e30005 0xcd4001422d8ada) (w 0x8c626e8002845f 0xa11ac64f0005 0x217c00142378de6 0x8f632c80028473)) (q (w 0xa121c6470005 0x123c00142458a26 0x9463e68002849f 0xa12bce010005) (w 0x55c0014259880a 0x9865bc800282af 0xa03fc07f0005 0x26cc0014265958e))))) (q (q (q (q (w 0x9ce199800284e3 0xa13bc49b0005 0x12a40014187830e 0x9f61cd800284f7) (w 0xa0f4c1e90005 0x3b5c001427584ea 0x10602080028503 0xa098c1310005)) (q (w 0xcc00142859aca 0xa4e43380028067 0xa14acb1b0005 0xff4142400382d6) (w 0xc4188416b8222 0x2c60588806850b 0x20fa14cc05b0135 0x201c1df8a67159a))) (q (q (w 0x1d541788e5d031a 0x44c3c9418d81c6 0x1cd40a0873c8227 0x44c0c681418e72) (w 0x636014804d056a 0xad40c688990bd5 0xa6416f8029009a 0x63602d8031050a)) (q (w 0xa160c6805306a9 0x634142816506a9 0xc4202dc05b05be 0xc6018805b03de) (w 0x225424980b10e79 0x2c4202dc0290a92 0x2c608e80b70c0a 0x2dc02680b70909)))) (q (q (q (w 0xf6c05b8336823b 0x1dec3e0418d816e 0x16c3c4872f0fc6 0x134404d84450052) (w 0x47608e80e9031a 0xc4142c5df022d 0x29605289608533 0x3f408a821b054a)) (q (w 0x13c42a081ba8437 0xf4c0f5824f1cf6 0x48423c865304fe 0x61c14c821b013e) (w 0x4cc0ddc11d0062 0xa6602684848437 0x71c02b85d3029d 0x194c13f828303d6))) (q (q (w 0xa6404f812108f2 0x61c08e81bb0436 0x22a408b411d8062 0xb7a090c11d0062) (w 0x4841ed811d066e 0x8942ef8274823b 0x48605b81d9037a 0x1840b480a501f9)) (q (w 0x2dc1f78121018a 0x4860f7806a814b 0x296052814f87b6 0x1af2018c11d0062) (w 0x3aa4392404f809e 0x6ee1b2820a823b 0x4a6635812902ed 0x5de018827b0799)))))) (q (q (q (q (q (w 0x128412780890065 0x337c23a800283d7 0xe073827b0926 0x82e07385910099) (w 0x174c04481bf04e1 0x3442688147031e 0x39c369800311b6 0xc40bb827b0052)) (q (w 0x5dc0f581808007 0x7ac001820b0062 0xe018817701ce 0x1f0413d80ed0fa1) (w 0x85405281f5011e 0xa02001c0030062 0xcc0ec8089010e 0x2260578522810f))) (q (q (w 0x764130870f09a1 0x23e07380b703d6 0xcf424280318062 0x592018c0310006) (w 0x3abc0b940a582d6 0xc2ff8030815f 0xc611382768007 0xf3401882270451)) (q (w 0x3b618384d28063 0xc4003818d0451 0x5ae2c881d88063 0xf6c0a1812500f1) (w 0x50e018816b09a2 0x13440a185d30229 0x27c02440318062 0x47608e873c813f)))) (q (q (q (w 0x32c73d80210911 0x27421f82b307aa 0xf340b384f309ea 0x30942b78003022e) (w 0x132c2ef81fb04ba 0x30c2ef856f018a 0x181405a83cc8197 0x32c02c80030622)) (q (w 0x76a05ac031031a 0x13cc2e180cb96ca 0x18e208bc5a9082e 0x45a0a1c0fd068e) (w 0xe42b8814306ca 0x2d400180150076 0x2dc06282891036 0x170c0d540158062))) (q (q (w 0x7ec2d984f309ee 0x314054857701aa 0x7c0ad4039816e 0x47c065401f8036) (w 0x9641798365003e 0x151c0e1851501fa 0x15dc152803902f2 0xc406080c3018a)) (q (w 0xc00a8187016e 0x2c7c5004015816a 0x27fc31c863b0bae 0x1e401dc0c101aa) (w 0xc405a801507b6 0xc606a8354802b 0x5400683cd02d6 0x4440b0842480f3))))) (q (q (q (q (w 0xd5405e81750082 0x5603c80150006 0x11614b804503b1 0x11602282850265) (w 0xf7c15983d90c51 0x13d4319809d087e 0x3ef412e814309e6 0x2dc61281fb07a6)) (q (w 0xc40d83370186 0x1e602285df002a 0x11403c80390265 0x5416f85df0006) (w 0x39c0b58484802b 0x5ac1058015016a 0xe600a80e7016a 0x121400ac08f0029))) (q (q (w 0x5600a8039067a 0x6f414085df12d9 0xc009803303b2 0x69201cc0b7002a) (w 0x17fc6a583991e22 0x25f404582890e66 0x1ab40e481cb038e 0x35406180c1018a)) (q (w 0x2dc00a80030026 0x48400a40038072 0x53a001c00307b6 0x39c0018015010e) (w 0xa4c17640038006 0x5602c83848027 0xe60018149016e 0x4a41d782a30499)))) (q (q (q (w 0x8a413080330006 0x98432940338072 0xcc00a4039846e 0xf12019c0030292) (w 0x2c401940458a7e 0x117c01c811480f3 0x52403c80030066 0x3a419140338006)) (q (w 0x1a4201cc0b70066 0x181c02283c70d06 0xc061827703ee 0x140c019812d0192) (w 0xc0a48039016e 0x3f41b281188073 0xe435e87430382 0x11601980c10186))) (q (q (w 0xf9c40081190f11 0x17a4238811e80f3 0x68c2b181ab0c6a 0xa403c841b099a) (w 0x744297860706ca 0xacc4d483d90432 0x30c06a8237041a 0x9640ab8033018a)) (q (w 0xa1c012807f003e 0x114001803903ee 0x2b428a4015802a 0x25f200fc9610aea) (w 0x8dc00f40458116 0xc01c801508be 0x1a4c2d880ac80f3 0x240fb8287004a))))))))) (q (q (q (q (q (q (q (q (w 0x3140548061008a 0x117c01980c30182 0x1e40018039002a 0x540188032802b) (w 0xc30480030292 0x16aa00ac0030bf6 0x9f40a44025882e 0xc600a80030192)) (q (w 0xc413d823703d1 0xc0a48003002a 0xc620887c0802b 0xe00186090029) (w 0x3002009c01318b5 0xc1c383cd0056 0x4c0918221041e 0x4e1b281250222))) (q (q (w 0x43c16a83fd02e1 0x2cc1d440138026 0x5614884b1198e 0xa019c70f0229) (w 0xcc26840399076 0x2ffc00b40138026 0x88400a40178492 0xe22019c003070e)) (q (w 0xa4400980330376 0x33a43c440338006 0x345c4f98f0b1b6a 0xcc3c7810b0f0a) (w 0x9e2019c0030026 0xcc39287350522 0xd9408040338006 0xcc00182910cde)))) (q (q (q (w 0x1ce411080368067 0xcc00183871e4a 0xc1c380ab0452 0xc6c11940338066) (w 0x44406340378572 0x20c62d88bf008b 0xcc030c00d02ea 0xdcc00140138026)) (q (w 0x2dc406f81c48067 0x1f0c3a580371d52 0x1ce039807b1cba 0x25841cb82211c8d) (w 0x192403cc5df0006 0xac1e6407f80b2 0xbf203fc07f010f 0x884695808b8512))) (q (q (w 0x25842ba826d0ba2 0x16426a808f8006 0x27403d826c813b 0x16426a800300fe) (w 0x21c03c407f8bbe 0x2a04324807f040e 0x177c009803300b2 0x1be4298822e8027)) (q (w 0x169c3144033876a 0x1e5c1c585f30ae2 0xc643c58741043a 0x83c4f4801280ff) (w 0x27606c82be810f 0x21e00180870749 0x258411082630f8d 0xca054c7350006))))) (q (q (q (q (w 0xc1c585710c86 0x20ec40340339006 0x2a440180030066 0xa4440140338e6a) (w 0xc05080331e72 0xc13c89608067 0x19240ac40a980b2 0x84a058c00303c2)) (q (w 0x1f047158e5d0c4e 0x1f2c2e686f10732 0x2c403d806d0da2 0x2c6001805913e2) (w 0x1ce4692813f01c9 0xcc00180a90162 0x4c043864900b2 0x27a402c40a98bbe))) (q (q (w 0xa407182728163 0x2ce05080030bfa 0xf0c016809707d1 0xfc17780470d72) (w 0x1bf406880df0966 0x11cc1dc80d30b0a 0x204417885af0052 0x2ac33380b30a9e)) (q (w 0xa34145875f0fea 0x73c0fc82db0522 0x246c4f8803303c2 0x1ec4a6402d8006) (w 0x192402c80b1005a 0xc2ef8013010e 0x3ce449d402d8152 0xc054802d0142)))) (q (q (q (w 0xb604380590026 0x1e4c337807f1a49 0x18ac32480030067 0x27a43c982910216) (w 0x21c02c802d0f1e 0x902016c0030026 0x41417b89db026a 0x27a45ce829503ae)) (q (w 0x4c0e980030142 0x412016c02d02ea 0x2845ce89970aca 0xe1c19b801309a6) (w 0x712009c003005a 0x3bc23f402d84d2 0x15d4096863a807f 0x1fe2ef804792c2))) (q (q (w 0x21e0098003035a 0xc6c1b7804b0ad5 0xabc14882210072 0x200c38a80151a4a) (w 0xa4428d40158006 0x97c0ac85c908fe 0xc0dc801503c2 0x21c02380d50c92)) (q (w 0x4c01480e30bbe 0xdc04e82fe8073 0x1d2c157829101e6 0x1dc2318d690f86) (w 0x1924001803900f6 0x177c0098087008e 0x34428c84888073 0xbc406985850dfa)))))) (q (q (q (q (q (w 0x25341ca83bb0522 0x15bc1f584cb0bfa 0x7840ac81990442 0xe401581b5002a) (w 0x3543248003162e 0x177c0098087008e 0x12c400b82ae802b 0x3e6a00bc29101e6)) (q (w 0x1ce4540802b8706 0x1c7c2aa8037002e 0x1cd42cc81e10e62 0x562ef8003002a) (w 0x155401982d50461 0xa443c785990216 0x30c68b80030f26 0xc00a807f010e))) (q (q (w 0x4e00183c90026 0x1f3c03982671d51 0xb42ed401580f6 0xcdc2ca892b03fa) (w 0x19400980030bf6 0x1e4200bc0590006 0x5e001801700be 0x100400b81910055)) (q (w 0xae00985fb0006 0xb600184490625 0x742019ce0d0739 0xe241108365015a) (w 0xe0c0198289198e 0x19242ba81910006 0x5c0158013005a 0x28470e8d18805b)))) (q (q (q (w 0xb403d8c2b1e72 0x64401580130006 0xb600985fb002e 0x4a019c3090005) (w 0x125c10040378c0e 0xae440885830b96 0x1d542ed8d250b8a 0x9244d183d08073)) (q (w 0xa44157826f06ca 0xe417883210636 0xdc01480e30372 0xac009851d0066) (w 0x54001802d1c06 0x4a00ac0030056 0x5600a802b8bf6 0x1a040f380010235))) (q (q (w 0xc9412486670cfa 0x176c1c4826f040a 0xa44000c59b1b3e 0x1d042aa851d0f26) (w 0xc3c287970f16 0x29ac2938046805b 0xc0008289072e 0x112a019c5550a3a)) (q (w 0xde40084170b4a 0x1e1468b80330059 0x1e2c3a087250006 0xac3cb8013002e) (w 0x88c0cc4013802a 0x5e2078002802b 0x14c0b2402b80b2 0xce3048012805b))))) (q (q (q (q (w 0x4a01cc60b0025 0x15c4169404b8bfe 0x108420f8bd10c6a 0x130c1da405380f6) (w 0x1f8c3e883bf072a 0x8d40318053104a 0x14e00182910bbe 0x1efc2be89691dc9)) (q (w 0x14c3e387c10f9e 0x14e0018e030522 0x17e6a78acd1a41 0x18e192836d03b5) (w 0x1f6c77c805f1005 0x4c00180530f96 0x1ac02580390066 0x13ca029c0031c06))) (q (q (w 0x36d41f584170bee 0x180c279405f9a9e 0xed43188571082e 0xa443ef87d70a66) (w 0x1fb4000880680cb 0xc03d82910eae 0xbec03d806500be 0x9427940018006)) (q (w 0x14cc78686f1097e 0xa4400087c70f9e 0xcc2aa80031c06 0x14c009804b0072) (w 0x1f6c02f88028003 0xc00084630f96 0x602980390066 0x1ce43958cef15d9)))) (q (q (q (w 0x19a012c0010026 0x3c3408386e50cee 0x17fc39e860b0e5a 0xc00987390066) (w 0x600080250e5e 0xc00080590611 0xe5c110808a8003 0x960018961008e)) (q (w 0xe600185df00f6 0x3464029c1690091 0x17c1558ede80bf 0x11c1cb82210512) (w 0x4c540803912c2 0x36842ef804b0002 0x368419b80030066 0x332201cc0330006))) (q (q (w 0xe5c61582ab00a6 0x1cac0098047004a 0x2a0402580030072 0xcdc00080330bbe) (w 0xc01c872b0b36 0x18406a8c5a8003 0x35402240138106 0xd0c11e897a804b)) (q (w 0x22fa019c00102ea 0x5d40198c5b004a 0x40098001001a 0x4e0df82288003) (w 0x5bc0b680210119 0x5bc03e817e804b 0x1f450740338006 0xc019817f033a))))))) (q (q (q (q (q (q (w 0xc04687528073 0x11e0348cc6808b 0xc14882a10171 0x14e71982708097) (w 0x17e148846d03a1 0x18dc2a58621043d 0x150c1d08e130d22 0x824387821100be)) (q (w 0x14c042829100a6 0x5b40348093012a 0x9ac148804b02e6 0xc0ff8013001e) (w 0x27c400082090bf6 0x1bf403787928097 0xb540878365055e 0x8a42698e130716))) (q (q (w 0xc025800718ca 0x419b80e70002 0x8b45cc81b08097 0x94022808d0026) (w 0x1a4202fc0030002 0x17440b98f4f0a96 0x384c07586270716 0x2944f884d30362)) (q (w 0x17c00382290a86 0x40018209004a 0x39c0258441066e 0x5ba025c5ff0002) (w 0xd603e8173006a 0x8a416a81d30481 0x1140d940618366 0x17ec1c340458006)))) (q (q (q (w 0x4a025c0030096 0x75429180350316 0x5bc010800d04ca 0x196000817502da) (w 0x8ec148831f0cad 0x4c1b2800f1882 0x244001817b03da 0x5d40b6816f0042)) (q (w 0x39c2ff804b0002 0x82419b404b8002 0x2e62033c0010026 0x1be005818b011a) (w 0x1bc007804b1085 0x1ce03380030002 0x210c075804702e5 0x88402580030522))) (q (q (w 0x403980070452 0xc1c680a2808f 0x1f9c000804b00e6 0xcfc46d4077808e) (w 0x246c0d782fc80fb 0xa477c807d18ca 0x88402387cb00ee 0x1cc00380030452)) (q (w 0x2a12023c0010096 0x1ce0cd81451076 0x11e00080e7008d 0x14c1388069015d) (w 0x40018ae90502 0x4e435c407780b2 0x16403b8291001e 0x1de023806b0006))))) (q (q (q (q (w 0x1e1c3e784930f7d 0x134c1f580310822 0x3e40b980690c16 0x1dc07c817d07ce) (w 0xc6023804b0002 0xc2023c609009d 0xc701800101ce 0xc407380648063)) (q (w 0x34fc044404b8002 0x39c0258175168e 0x1bc2018c0310002 0x1a22008cd690022) (w 0x9c40b180490556 0x126005800117c6 0x5cc0b6809502c5 0x400182030092))) (q (q (w 0x126018800b00be 0x1c441c585a50d11 0x12e0b1857512c2 0x4a024c04900cd) (w 0xcda009c0010412 0x23404b80951a62 0x2c07b88b902e6 0x27c431f826a809f)) (q (w 0xc4000805f0aea 0x79202fc0670016 0x11420b825708a6 0x2c02f87870366) (w 0x124018804f19be 0xc000806700de 0x124018804f079a 0x2e001800100ce)))) (q (q (q (w 0x1fac3c480d70de9 0x13c0148cdf0016 0xc024806700de 0x92005c0310002) (w 0xc052804b0362 0x2c01880051152 0x1a404740458002 0x2b7c02280eb02e6)) (q (w 0x401888a90016 0x1a43038078808b 0x407d800102e6 0x10f40f883c48093) (w 0x40c12582ad0b6a 0xc40018397079a 0x134c2b383f10a86 0x2c02480070452))) (q (q (w 0xc03080450062 0x2e0058007000a 0x6c434880970b49 0x9c40c4825502e6) (w 0x2d1c07a80ff00de 0xc0238281032a 0x110c4b840458bfe 0x26142b58251073e)) (q (w 0x5541cb824b0362 0xc05285750e26 0x40b680310bfe 0x5f40b9801b0046) (w 0x2ba4022800701f2 0xcdc00580310002 0x6e1df803e8017 0x2e00080e70015)))))) (q (q (q (q (q (w 0x36b430485fb0625 0x2c2cd8da10062 0x1824032800b8006 0x159421b80dc8047) (w 0x1a4415582110132 0x1bc05d85230262 0x945f18115037e 0x8c2ef8a810c96)) (q (w 0x8400680310006 0x2c0ba816d02de 0x16401e40218002 0x39c00580030042) (w 0x36b419b400b8002 0x8e040816e8043 0x9604681a102d9 0x4c2688c0d0176))) (q (q (w 0x4574800b0006 0x3abc01281728063 0x2ba40188281022a 0x9600580010006) (w 0xaa018c1bf0229 0x11340764025804a 0x321c4f885790912 0x8a4001800500c2)) (q (w 0x407d85fd000e 0x8a015c0250016 0x106c26840238342 0x15d44f885d0807b) (w 0xac011803d06d2 0x401280070016 0x1c002800300c2 0x246c187403d804a)))) (q (q (q (w 0x240af8e0c807f 0xfc2ba83cd132e 0x8a42a1803d0056 0x2c0128023000e) (w 0xc03080030002 0x160128007000a 0x13442ee89190835 0x1401180070c16)) (q (w 0x84000800b004a 0x4c01040058006 0x67c09b816d01d6 0xc000800b13aa) (w 0x7cc0054005800a 0x39c000800502ea 0x1616f80018002 0x3d4c3c48d7b0dd5))) (q (q (w 0x4295400993de 0x4e000809a8017 0x3642010c0010291 0x349439c87931e4a) (w 0x52445f802396ca 0x400180130052 0x2d9445f8217000a 0x1bec0d34025800a)) (q (w 0x41aa84250486 0xac0a680228057 0x9401080130052 0x14ac00280010006) (w 0xc7c3c240238002 0x6c37c40258de2 0x1e3a00dc003063e 0x6c3c486eb1af6))))) (q (q (q (q (w 0x144185401b96ca 0x6415a8008807b 0xa400184490036 0x443c240098ac2) (w 0x8400985610012 0x3e6a004c0230006 0x349439c8191007a 0x1c9418f80130ac2)) (q (w 0x36b445f80090dca 0x2d92004c0030046 0xad400089ef05be 0x4600184490032) (w 0x1bac4ba82df0f2d 0x400184490022 0xec17189f48023 0x4401289490032))) (q (q (w 0xc0118dad0002 0xac00985610052 0x5241b340098012 0x4c01482df0e7a) (w 0x2439286e50002 0x240f780168013 0x1c0db40098046 0x248c078803505ca)) (q (w 0x1e00080030a46 0x8ea008c0e70ef9 0x1f4c40840178326 0x1e4c37e801b8a36) (w 0x42400b80031a4a 0x145b280030042 0x57a00bc0130052 0x401682f50a46)))) (q (q (q (w 0x240738017000a 0x54c02e82408047 0xc6d584d306ca 0x392c37c402581ce) (w 0xad400180250e02 0xa40c8806b0032 0x1c01080031b5a 0x5c00280130046)) (q (w 0x7412940258012 0xd401c8351028e 0x7b40a981b1014e 0xb40a581db06ca) (w 0x80c01281490a0e 0x2d9400b800101ce 0x8c0038003000a 0x6a003c0090026))) (q (q (w 0x1bf200bc0031a4a 0x5e00180171a4a 0x7c4748f3d0861 0x15d409581270322) (w 0x5c00dc0010006 0x40a480130052 0x140048b65000e 0x1c543e2870c802f)) (q (w 0x122c14d810d030a 0x99479e81510582 0xc0ba80090086 0x52400d8b65000e) (w 0x240008017001a 0xcea006c005000e 0xa469287930b26 0xc073809b004e)))))))) (q (q (q (q (q (q (w 0x43cb86eb0122 0x240028b65001a 0xa9c00c400d800e 0x134c2688029081e) (w 0xc00680010022 0x51a00bc00901ce 0xeb41fb8c1300ae 0x4426983ab0992)) (q (w 0x5c00080e7004e 0x340038009000a 0x4bc39240078016 0xc6c3825e8013) (w 0x10b461887e6801b 0x461c3872f182e 0x1a7a00bc38700e9 0x364447385010636))) (q (q (w 0x1d7c79287f5002e 0xe1c000873908c6 0xc8472240178006 0x441488e2b1cba) (w 0x50439740118006 0x4c01480170022 0x4600280210aaa 0x1e3c68b8d0d069d)) (q (w 0x443c4809b0f0a 0x4601080010006 0x395c71581a90b05 0x201c19084930232) (w 0x5e07181b9195e 0x300c2c280cd08f9 0x106400b81e1077e 0x1ec02d84451eae)))) (q (q (q (w 0xa407180031b42 0x44009859d0626 0x15200bc021000a 0xc07180171132) (w 0x8400280130052 0x2600280110012 0x4f43398247006d 0x8ac193832500d6)) (q (w 0x1d042aa80010aea 0x243c487970f16 0xc6d080130052 0x14ac00880050042) (w 0x34346da40098002 0x1e243c2878f1a2e 0x239c1908d868023 0x38142c240178bb6))) (q (q (w 0x8fc1c340199bc2 0x64036828f002e 0xe64009802901c6 0x40a480070006) (w 0x1e4a00bc009000a 0x6941b2821d1e72 0xe64365828f065a 0x1e2c3a08555000e)) (q (w 0xc3c785990f2e 0x40028149002e 0x1408e40178012 0x661cc86c5051e) (w 0xc00b8009000e 0x1252004c0010a56 0x38c0c183210042 0x14797810d0122))))) (q (q (q (q (w 0x1cd200bc0030012 0x5c67a872f1356 0x147978f39126e 0x24400083550222) (w 0x10200bc009021a 0x2c00b800702ea 0x1f3a004c00906aa 0x32005cd69106a)) (q (w 0x37ec02682b501c6 0x1ac006c04d056a 0x4c01480031ada 0x5e00280210012) (w 0xa2c1f6806303c5 0x3540d28d8d0e12 0x16c22284d10f16 0xefc68b87911ada))) (q (q (w 0x1e243c28e6d01b6 0x843c780050f2e 0x5c04d80290006 0x73200dc0090002) (w 0x88c6c6826f07da 0x35b40ef801b064a 0x345c3c8878b0e82 0x39b406d80e1077e)) (q (w 0x143cb87890f0a 0xa400180210f1e 0x2400080170136 0x1a941a885bc8037) (w 0x13942c486cb0a62 0x440a588950f2e 0x5c04d8029000a 0x401085070006)))) (q (q (q (w 0x46004804d0472 0x4419383250029 0x1e443c58d6d0036 0x36c0708d170012) (w 0x1e5c3c487851cda 0xc010878f000a 0x400b809b0052 0x843c78785005e)) (q (w 0x847264011802e 0x1c94001804d056a 0xc3ee80090616 0x14008873d0002) (w 0x592008c0010a56 0x44406a815d0856 0x211400483550006 0x3401440118022))) (q (q (w 0x1401080090026 0x30bc2ac8c00801b 0x134200ac6490006 0x170c57185d70076) (w 0x1e3c00a87930756 0x343c889fb0f2e 0x4001814b000a 0x141c0038399009a)) (q (w 0x6400480110042 0x1ac00880070006 0x2400180211ada 0x5d402083548013) (w 0x14ac00880070012 0xfac0ee40098002 0x46324800d87ba 0x440388e050349)))))) (q (q (q (q (w 0xd435c40118522 0x3e0078c65150a 0x1ad447080691e15 0x31940ce803502de) (w 0x220401480070316 0x4c00780e7006a 0x240038c650316 0x2fc029400f8042)) (q (w 0x1c037800109fe 0x3409d40158006 0x54075814700d2 0xe1c004800715d2) (w 0xa417483e71236 0x3c00180050026 0x65c132400d8042 0x341a44015800e))) (q (q (w 0x3c1f380130052 0xca006c0210006 0x674632818b00e6 0x5e00480070006) (w 0xd2408980110015 0x26c15a802905d2 0x41f381ad009a 0x3400b80210012)) (q (w 0x2b82002c003000a 0x225c1f38db501e2 0x43400784c703aa 0x84004800502ea) (w 0xd405f8030800b 0x3194000801301ce 0x2e00480070316 0xe7c0e380eb0c79)))) (q (q (w 0x914067825b055a 0xbd404f86190c6e 0x27c457485530bc6 0x1c000800301ce) (w 0x2b0c2ba8009002a 0x1400082df0026 0x39c2c840058016 0x1402680090002)) (q (w 0x840018da100d6 0xc0cf81f28007 0x429580070012 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h32 h95 h96 h97 h103 h109 h110 h123 h125 h126 h128 h143
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4153,(R u1 Z8 1),(R u1 Z8 1)⟩,Z970,(R u98 Z1932 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z331,(R Z1178 u119 119),(R u123 Z2199 123),Z3517⟩,⟨Z562,(R (R Z1366 u59 59) u155 155),Z2511,Z3938⟩,⟨Z786,(R Z1547 u96 96),(R u126 Z2794 126),Z4034⟩⟩,⟨⟨(R u65 Z125 65),Z1023,Z2019,(R u123 Z3101 123)⟩,⟨Z401,Z1212,Z2247,Z3774⟩,⟨Z616,(R u32 Z1401 32),(R (R Z2616 u59 59) u179 179),Z3962⟩,⟨Z812,(R (R u32 Z1632 32) u160 160),Z2869,Z4057⟩⟩,⟨⟨Z186,Z1072,(R Z2061 u103 103),(R u63 Z3232 63)⟩,⟨(R u65 Z452 65),Z1260,Z2268,Z3895⟩,⟨(R u109 Z659 109),Z1447,Z2680,Z3983⟩,⟨(R u82 (R u65 Z864 65) 82),Z1764,Z2912,(R Z4105 u103 103)⟩⟩,⟨⟨Z287,(R u82 Z1120 82),(R u34 Z2128 34),(R u63 (R u32 Z3274 32) 63)⟩,⟨Z530,(R u18 Z1299 18),(R u63 Z2392 63),Z3916⟩,⟨(R Z723 u110 110),(R Z1498 u125 125),(R Z2724 u181 181),Z4010⟩,⟨Z935,(R u98 Z1838 98),(R u123 Z2954 123),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u98 Z1944 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z343,Z1182,(R Z2218 u111 111),Z3632⟩,⟨(R Z590 u140 140),(R u123 Z1371 123),(R Z2538 u97 97),Z3944⟩,⟨(R u32 Z791 32),(R u63 (R u32 Z1563 32) 63),(R u63 Z2808 63),Z4041⟩⟩,⟨⟨(R u65 Z129 65),Z1048,Z2028,(R Z3123 u128 128)⟩,⟨Z405,Z1224,Z2253,Z3813⟩,⟨Z645,(R u32 Z1413 32),Z2624,Z3967⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R Z2883 u184 184),Z4061⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),Z2080,(R u63 Z3238 63)⟩,⟨Z497,Z1273,Z2273,Z3900⟩,⟨Z665,Z1457,Z2692,Z3991⟩,⟨(R u82 Z902 82),(R (R Z1795 u97 97) u103 103),Z2931,(R Z4109 u103 103)⟩⟩,⟨⟨Z300,Z1136,(R u98 Z2151 98),Z3324⟩,⟨Z541,(R u82 Z1322 82),Z2435,Z3922⟩,⟨(R Z771 u95 95),(R u32 Z1502 32),(R (R Z2747 u119 119) u125 125),Z4017⟩,⟨Z948,Z1850,(R Z2991 u62 62),Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4163,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z999 82),(R Z1982 u167 167),Z3090⟩,⟨Z383,(R u32 Z1191 32),Z2228,Z3639⟩,⟨Z602,(R u123 Z1382 123),(R u34 (R u18 Z2560 18) 34),Z3952⟩,⟨Z795,(R u63 Z1573 63),(R u63 Z2817 63),Z4045⟩⟩,⟨⟨Z172,Z1057,Z2053,(R (R Z3149 u45 45) u62 62)⟩,⟨(R u65 Z437 65),(R Z1232 u96 96),Z2257,Z3847⟩,⟨Z650,Z1429,Z2647,Z3973⟩,⟨(R Z829 u96 96),(R u98 Z1737 98),Z2898,Z4081⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1094 18),(R u109 Z2096 109),(R u63 Z3245 63)⟩,⟨Z512,Z1282,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),(R Z3906 u103 103)⟩,⟨Z703,(R Z1473 u157 157),Z2696,Z3996⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R (R Z2938 u59 59) u185 185),Z4115⟩⟩,⟨⟨Z310,(R Z1154 u151 151),(R u98 Z2163 98),Z3488⟩,⟨Z546,(R u82 Z1329 82),Z2479,(R Z3928 u103 103)⟩,⟨(R (R Z775 u95 95) u111 111),(R Z1525 u62 62),Z2753,Z4023⟩,⟨Z953,(R u109 Z1886 109),(R u126 Z3003 126),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1009 82),Z2013,(R (R Z3094 u59 59) u188 188)⟩,⟨Z392,(R u32 Z1199 32),Z2233,Z3706⟩,⟨Z612,Z1394,(R u98 (R u82 Z2586 82) 98),Z3957⟩,⟨Z805,(R (R u32 Z1628 32) u160 160),(R u63 Z2824 63),Z4051⟩⟩,⟨⟨Z176,Z1065,Z2057,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨(R u65 Z446 65),Z1239,Z2262,Z3868⟩,⟨(R u109 Z654 109),(R Z1442 u96 96),Z2671,Z3977⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1109 82),(R u109 Z2109 109),(R u63 Z3270 63)⟩,⟨Z524,Z1287,Z2342,Z3912⟩,⟨(R Z719 u110 110),Z1490,Z2709,Z4006⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2946,Z4119⟩⟩,⟨⟨Z318,Z1161,(R (R Z2191 u59 59) u171 171),Z3495⟩,⟨Z555,Z1337,(R (R Z2486 u111 111) u128 128),Z3934⟩,⟨Z781,(R u126 Z1535 126),Z2783,Z4029⟩,⟨Z965,Z1905,(R u127 (R u123 Z3045 123) 127),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4154,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u98 Z1937 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z332,(R (R Z1179 u95 95) u119 119),(R u123 Z2204 123),Z3559⟩,⟨Z564,(R (R Z1367 u59 59) u155 155),Z2513,Z3940⟩,⟨(R u32 Z787 32),(R u63 (R u32 Z1557 32) 63),Z2795,Z4036⟩⟩,⟨⟨(R u65 Z126 65),Z1027,Z2020,(R u123 Z3105 123)⟩,⟨Z402,Z1214,Z2249,Z3794⟩,⟨Z617,Z1404,(R (R Z2619 u59 59) u179 179),Z3963⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2871,Z4058⟩⟩,⟨⟨Z187,Z1074,(R Z2062 u103 103),(R u63 Z3234 63)⟩,⟨Z455,Z1262,Z2269,Z3896⟩,⟨(R u109 Z660 109),Z1452,Z2681,Z3984⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z2918,(R Z4106 u103 103)⟩⟩,⟨⟨Z288,(R u82 Z1121 82),(R u34 Z2131 34),Z3317⟩,⟨Z531,(R u18 Z1306 18),(R u63 Z2399 63),Z3918⟩,⟨Z724,(R (R Z1499 u95 95) u125 125),Z2732,Z4011⟩,⟨Z936,(R u98 Z1839 98),(R Z2963 u125 125),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4159,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z985 18),(R u98 Z1950 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨(R Z348 u103 103),(R u32 Z1184 32),Z2223,Z3633⟩,⟨Z594,Z1375,(R Z2539 u97 97),Z3945⟩,⟨Z792,(R u63 Z1566 63),(R u63 Z2811 63),Z4042⟩⟩,⟨⟨(R u65 Z130 65),Z1051,Z2031,(R u63 Z3135 63)⟩,⟨Z406,Z1227,Z2254,Z3817⟩,⟨Z646,Z1423,(R u123 Z2629 123),(R Z3969 u103 103)⟩,⟨(R Z824 u96 96),(R u34 (R Z1729 u2 2) 34),(R Z2884 u184 184),Z4062⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1083 18),(R Z2089 u45 45),(R u63 Z3239 63)⟩,⟨Z498,Z1274,(R u109 Z2320 109),Z3901⟩,⟨Z671,(R Z1469 u157 157),Z2693,(R Z3993 u103 103)⟩,⟨(R u82 Z903 82),Z1799,Z2932,(R Z4110 u103 103)⟩⟩,⟨⟨Z304,Z1141,(R u98 Z2152 98),Z3325⟩,⟨Z543,(R u82 Z1323 82),(R Z2458 u176 176),Z3923⟩,⟨(R Z772 u111 111),(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),Z4018⟩,⟨Z949,Z1852,(R u126 Z2992 126),Z4139⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R u82 Z1000 82),(R Z1983 u167 167),Z3091⟩,⟨Z384,Z1192,Z2229,Z3641⟩,⟨Z603,(R u123 Z1383 123),(R u34 (R u18 Z2561 18) 34),Z3954⟩,⟨(R u32 Z796 32),(R u32 Z1617 32),(R u63 Z2820 63),Z4046⟩⟩,⟨⟨Z173,Z1058,Z2054,(R u126 Z3221 126)⟩,⟨(R u65 Z440 65),(R Z1234 u96 96),Z2258,Z3854⟩,⟨(R u109 Z651 109),Z1430,Z2652,Z3974⟩,⟨Z830,(R u98 Z1739 98),Z2901,Z4085⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1103 82),(R u109 Z2097 109),(R u63 Z3246 63)⟩,⟨Z518,Z1283,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3907⟩,⟨Z705,Z1478,Z2697,Z4000⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),(R u123 Z2940 123),Z4116⟩⟩,⟨⟨Z314,(R Z1155 u151 151),(R Z2166 u110 110),Z3489⟩,⟨Z547,(R u82 Z1331 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3929⟩,⟨(R (R Z776 u95 95) u111 111),Z1532,(R Z2778 u62 62),Z4025⟩,⟨Z960,(R u109 Z1887 109),(R u126 Z3004 126),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1011 82),Z2015,(R (R Z3096 u59 59) u188 188)⟩,⟨Z395,(R u32 Z1200 32),Z2235,Z3726⟩,⟨Z613,(R u32 Z1395 32),(R u98 (R u82 Z2587 82) 98),Z3958⟩,⟨Z807,(R (R u32 Z1629 32) u160 160),(R u63 Z2826 63),(R Z4053 u103 103)⟩⟩,⟨⟨Z177,Z1069,(R Z2058 u103 103),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨(R u65 Z447 65),Z1247,Z2265,Z3870⟩,⟨Z656,(R Z1443 u96 96),Z2673,Z3978⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2909 u119 119) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1113 82),(R Z2114 u97 97),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z525,Z1288,Z2344,Z3913⟩,⟨(R Z720 u110 110),(R (R Z1495 u95 95) u125 125),Z2717,Z4007⟩,⟨Z917,(R u98 Z1829 98),Z2948,Z4120⟩⟩,⟨⟨Z320,Z1167,(R (R Z2193 u59 59) u171 171),Z3496⟩,⟨Z556,Z1341,(R (R Z2487 u110 110) u128 128),Z3935⟩,⟨(R u32 Z783 32),(R u126 Z1536 126),(R u126 Z2787 126),Z4030⟩,⟨Z966,(R u34 Z1910 34),(R u127 (R u123 Z3049 123) 127),Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4155,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),(R u98 Z1938 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),(R u123 Z2210 123),Z3602⟩,⟨Z565,Z1369,Z2525,Z3942⟩,⟨(R u32 Z789 32),(R u63 (R u32 Z1560 32) 63),(R u126 Z2799 126),(R Z4038 u103 103)⟩⟩,⟨⟨(R u65 Z127 65),Z1038,Z2021,Z3111⟩,⟨Z403,Z1215,Z2250,Z3799⟩,⟨Z618,(R u32 Z1407 32),(R (R Z2620 u59 59) u179 179),Z3964⟩,⟨Z816,(R u34 (R u1 Z1666 1) 34),(R Z2880 u184 184),Z4059⟩⟩,⟨⟨(R Z190 u66 66),Z1075,Z2064,(R u63 Z3235 63)⟩,⟨Z459,Z1267,Z2270,Z3897⟩,⟨(R u109 Z663 109),Z1454,Z2690,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),Z1782,Z2919,(R Z4107 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),Z1129,(R u34 Z2134 34),Z3318⟩,⟨Z532,(R u82 Z1316 82),(R u63 Z2401 63),Z3919⟩,⟨Z752,Z1500,Z2736,Z4012⟩,⟨Z940,(R u98 Z1840 98),Z2965,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z997 82),Z1964,(R u123 Z3068 123)⟩,⟨(R Z349 u103 103),(R u32 Z1187 32),Z2224,Z3635⟩,⟨Z595,(R u123 Z1376 123),(R u34 (R u18 Z2551 18) 34),(R Z3949 u103 103)⟩,⟨(R u32 Z793 32),(R u63 Z1571 63),(R u63 Z2814 63),Z4043⟩⟩,⟨⟨Z139,Z1052,Z2051,(R u63 Z3137 63)⟩,⟨(R u1 Z420 1),(R Z1229 u96 96),Z2255,Z3823⟩,⟨Z647,Z1424,(R u123 Z2635 123),Z3970⟩,⟨(R Z826 u96 96),(R u98 Z1735 98),(R Z2885 u184 184),Z4063⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1087 18),(R u109 Z2091 109),(R u63 Z3240 63)⟩,⟨(R Z509 u66 66),Z1277,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3902⟩,⟨Z700,(R Z1470 u157 157),Z2694,(R Z3994 u103 103)⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2933 u59 59) u185 185),(R Z4111 u103 103)⟩⟩,⟨⟨Z308,(R Z1151 u151 151),(R u98 Z2157 98),Z3327⟩,⟨Z544,(R u82 Z1325 82),(R Z2459 u176 176),Z3924⟩,⟨(R (R Z773 u95 95) u111 111),(R u32 Z1512 32),(R (R Z2750 u119 119) u125 125),Z4020⟩,⟨Z950,Z1868,(R u126 Z2997 126),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1007 82),(R Z1984 u167 167),(R (R Z3092 u59 59) u188 188)⟩,⟨Z387,(R u32 Z1196 32),Z2230,Z3661⟩,⟨Z606,(R u123 Z1387 123),(R u98 (R u82 Z2577 82) 98),Z3955⟩,⟨(R u32 Z797 32),(R u32 Z1619 32),(R u63 Z2821 63),Z4047⟩⟩,⟨⟨Z174,Z1063,Z2055,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨(R u65 Z441 65),Z1235,Z2259,Z3865⟩,⟨Z652,Z1436,Z2654,Z3975⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),Z2904,Z4091⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1107 82),(R u109 Z2102 109),(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z519,Z1285,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3909⟩,⟨Z709,Z1479,Z2700,Z4003⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u123 Z2941 123),Z4117⟩⟩,⟨⟨Z315,Z1156,Z2170,Z3491⟩,⟨Z550,(R u82 Z1332 82),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3931⟩,⟨Z777,(R u126 Z1533 126),(R u126 Z2781 126),Z4027⟩,⟨Z961,(R u109 Z1898 109),(R u126 Z3010 126),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1012 82),Z2016,(R u123 Z3099 123)⟩,⟨Z399,(R u32 Z1202 32),Z2240,Z3756⟩,⟨Z614,(R u32 Z1399 32),Z2594,Z3959⟩,⟨Z808,(R (R u32 Z1630 32) u160 160),Z2859,Z4054⟩⟩,⟨⟨Z184,Z1070,(R Z2059 u103 103),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨(R u65 Z449 65),Z1248,Z2266,Z3871⟩,⟨(R u109 Z657 109),(R Z1445 u96 96),Z2678,Z3979⟩,⟨(R u82 (R u65 Z859 65) 82),Z1751,(R (R Z2910 u119 119) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1115 82),Z2117,(R u63 Z3272 63)⟩,⟨Z528,(R u18 Z1293 18),(R u63 Z2388 63),Z3914⟩,⟨(R Z721 u110 110),(R (R Z1496 u95 95) u125 125),(R Z2721 u181 181),Z4008⟩,⟨Z922,(R u98 Z1836 98),(R u123 Z2952 123),Z4121⟩⟩,⟨⟨Z328,(R Z1176 u95 95),(R (R Z2195 u59 59) u171 171),Z3498⟩,⟨Z557,(R (R Z1363 u59 59) u155 155),Z2488,Z3936⟩,⟨Z784,(R u126 Z1545 126),(R u126 Z2788 126),Z4031⟩,⟨Z967,(R u34 Z1917 34),(R u127 (R u123 Z3050 123) 127),Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4156,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),(R u98 Z1943 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨Z340,(R (R Z1181 u95 95) u119 119),(R u123 Z2212 123),Z3613⟩,⟨(R Z588 u140 140),Z1370,(R Z2537 u97 97),Z3943⟩,⟨Z790,(R u63 (R u32 Z1562 32) 63),Z2802,Z4039⟩⟩,⟨⟨(R u65 Z128 65),Z1039,Z2025,Z3113⟩,⟨Z404,Z1218,Z2252,Z3800⟩,⟨Z621,(R u32 Z1412 32),(R u123 Z2622 123),Z3965⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),(R Z2881 u184 184),Z4060⟩⟩,⟨⟨Z194,Z1076,Z2067,(R u63 Z3236 63)⟩,⟨Z486,Z1268,Z2271,Z3899⟩,⟨(R u109 Z664 109),Z1456,Z2691,Z3986⟩,⟨(R u82 Z901 82),(R (R Z1794 u97 97) u103 103),Z2922,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),Z1135,(R u98 Z2145 98),Z3319⟩,⟨Z539,(R u82 Z1319 82),(R u63 Z2402 63),Z3921⟩,⟨Z755,(R u32 Z1501 32),Z2745,Z4014⟩,⟨Z941,(R u98 Z1841 98),(R Z2990 u62 62),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4162,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R Z1979 u167 167),Z3071⟩,⟨(R Z352 u103 103),(R u32 Z1190 32),Z2226,Z3637⟩,⟨Z597,Z1381,(R u34 (R u18 Z2557 18) 34),Z3950⟩,⟨(R u32 Z794 32),(R u63 Z1572 63),(R u63 Z2815 63),Z4044⟩⟩,⟨⟨Z141,Z1053,Z2052,(R u63 Z3139 63)⟩,⟨(R u65 Z434 65),(R Z1230 u96 96),Z2256,Z3843⟩,⟨(R u109 Z648 109),Z1428,(R Z2643 u119 119),Z3972⟩,⟨(R Z827 u96 96),(R u98 Z1736 98),Z2897,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1089 18),Z2094,(R u63 Z3244 63)⟩,⟨(R Z510 u66 66),Z1280,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3904⟩,⟨Z702,(R Z1471 u157 157),Z2695,Z3995⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u185 185),(R Z4112 u103 103)⟩⟩,⟨⟨Z309,(R Z1153 u151 151),(R u98 Z2158 98),Z3328⟩,⟨Z545,(R u82 Z1328 82),(R Z2460 u176 176),Z3926⟩,⟨(R (R Z774 u95 95) u111 111),(R u32 Z1514 32),(R (R Z2752 u119 119) u125 125),(R Z4022 u103 103)⟩,⟨Z951,(R Z1877 u45 45),(R u126 Z2998 126),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1008 82),Z2011,(R (R Z3093 u59 59) u188 188)⟩,⟨Z388,(R u32 Z1197 32),Z2231,Z3670⟩,⟨Z607,(R Z1388 u95 95),(R u98 (R u82 Z2583 82) 98),Z3956⟩,⟨Z804,(R (R u32 Z1627 32) u160 160),(R u63 Z2823 63),Z4048⟩⟩,⟨⟨Z175,Z1064,Z2056,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨(R u65 Z443 65),Z1236,Z2261,Z3866⟩,⟨(R u109 Z653 109),Z1440,Z2670,Z3976⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R Z2906 u119 119) u128 128),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1108 82),(R u109 Z2103 109),(R u63 Z3269 63)⟩,⟨Z522,Z1286,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3911⟩,⟨Z711,Z1481,Z2708,Z4005⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R u123 Z2942 123),Z4118⟩⟩,⟨⟨Z317,Z1158,Z2172,Z3493⟩,⟨Z551,(R u82 Z1334 82),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3933⟩,⟨(R u32 Z780 32),Z1534,Z2782,Z4028⟩,⟨Z962,(R (R Z1901 u97 97) u103 103),Z3015,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1021,Z2018,(R u123 Z3100 123)⟩,⟨Z400,Z1211,Z2242,Z3765⟩,⟨Z615,(R u32 Z1400 32),(R (R Z2615 u59 59) u179 179),Z3961⟩,⟨Z810,(R (R u32 Z1631 32) u160 160),Z2866,Z4056⟩⟩,⟨⟨Z185,Z1071,(R Z2060 u103 103),(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨(R u65 Z450 65),Z1251,Z2267,Z3872⟩,⟨Z658,(R Z1446 u96 96),Z2679,Z3982⟩,⟨(R u82 (R u65 Z862 65) 82),Z1763,(R Z2911 u128 128),(R Z4103 u103 103)⟩⟩,⟨⟨Z275,(R u82 Z1119 82),(R u34 Z2119 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨Z529,(R u18 Z1297 18),(R u63 Z2390 63),Z3915⟩,⟨(R Z722 u110 110),(R (R Z1497 u95 95) u125 125),(R Z2722 u181 181),Z4009⟩,⟨Z924,(R u98 Z1837 98),(R u123 Z2953 123),Z4122⟩⟩,⟨⟨Z329,(R (R Z1177 u95 95) u119 119),(R (R Z2196 u59 59) u171 171),Z3500⟩,⟨Z558,(R (R Z1364 u59 59) u155 155),Z2499,Z3937⟩,⟨(R u32 Z785 32),(R u126 Z1546 126),(R u126 Z2793 126),Z4032⟩,⟨Z969,(R u34 Z1922 34),(R u127 (R u123 Z3051 123) 127),Z4150⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
