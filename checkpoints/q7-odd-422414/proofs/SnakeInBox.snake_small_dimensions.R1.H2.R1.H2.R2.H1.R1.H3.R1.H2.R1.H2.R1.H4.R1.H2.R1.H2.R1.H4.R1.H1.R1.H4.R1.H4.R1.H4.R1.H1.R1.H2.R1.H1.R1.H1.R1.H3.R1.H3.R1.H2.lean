import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2207314 : Store4 := (node (node (node (node (node (lf 155655) (lf 1360113478899417126) (lf 827491) (lf 3506535)) (node (lf 3154239499) (lf 16711622837) (lf 139104127639725) (lf 136349106503696)) (node (lf 6789122479188201341064) (lf 6107537483) (lf 16712016057) (lf 15033172014)) (node (lf 10773348927599370633250) (lf 1761367) (lf 3309875) (lf 16643981413))) (node (node (lf 10134560903) (lf 16174686353) (lf 1908841) (lf 3285391)) (node (lf 7674638256168252833928) (lf 33539064438813) (lf 13577380161131920359472) (lf 133051108442136)) (node (lf 120407060603019) (lf 15906480331) (lf 8658067553) (lf 16241279030)) (node (lf 127004935774343) (lf 15101141145) (lf 3309885) (lf 138555109113976))) (node (node (lf 1812062219) (lf 3825639475) (lf 136905372803273) (lf 3424633)) (node (lf 29139004497941) (lf 103366442483872) (lf 134706483716275) (lf 133051376877596)) (node (lf 1288047087359016974) (lf 6510223433) (lf 3244301) (lf 15033172035)) (node (lf 15637749897) (lf 15101288653) (lf 3490127) (lf 15637749897))) (node (node (lf 9887797121270329483274) (lf 31339772698647) (lf 129758144512170) (lf 83572547584016)) (node (lf 5838921751) (lf 98531217821732469624815622) (lf 136905641320629) (lf 1335397)) (node (lf 88521223381137) (lf 63227757764691) (lf 3309861) (lf 126458467762266)) (node (lf 7315234859) (lf 193522637217872) (lf 3490139) (lf 7315234859)))) (node (node (node (lf 1335431) (lf 1450033) (lf 1892455) (lf 3309929)) (node (lf 385039) (lf 1116994424494424216) (lf 1080994218401956012) (lf 10939990040)) (node (lf 32437539397651) (lf 7181262859) (lf 68727329366077) (lf 16107044910)) (node (lf 1482921) (lf 1540278906820018198) (lf 3473719) (lf 133056342933606))) (node (node (lf 11208417415) (lf 63225878454323) (lf 66527500754985) (lf 3506545)) (node (lf 3422773267) (lf 12685058205) (lf 132506990739632) (lf 10940022812)) (node (lf 10478020867438799962132) (lf 1941709) (lf 14167680481138641338464) (lf 14362001466)) (node (lf 3288670247) (lf 123159665246360) (lf 3195205) (lf 3288670247))) (node (node (lf 5033385995) (lf 7852236853) (lf 1080992019110232232) (lf 3219847)) (node (lf 98966516703378) (lf 811075) (lf 1099011914909499570) (lf 1335342)) (node (lf 157231907782670) (lf 62128917192781) (lf 3522845) (lf 16912449603)) (node (lf 58827026571307) (lf 14698520733) (lf 3293523) (lf 58827026571307))) (node (node (lf 95118293082253) (lf 1396146674501730326) (lf 1941613) (lf 9664053264)) (node (lf 117657878806662) (lf 1646665) (lf 136355885498548) (lf 16107044899)) (node (lf 10805780625) (lf 50033618214931) (lf 3326247) (lf 136354072559706)) (node (lf 11879686315) (lf 1585337444088807456) (lf 3408225) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 62125695688745) (lf 1612345848116297766) (lf 3441003)) (node (lf 1187857) (lf 32439015923739) (lf 62129722695761) (lf 10201096216)) (node (lf 50031738724379) (lf 129207314768011) (lf 1711438235534458940) (lf 475190)) (node (lf 30239724216359) (lf 118211594469526) (lf 3277113) (lf 133056611369066))) (node (node (lf 84122371432583) (lf 63225610002451) (lf 108807751456828358694338600) (lf 3506547)) (node (lf 14161191059) (lf 16980091037) (lf 1990771) (lf 10469531676)) (node (lf 103914386137229) (lf 5033746447) (lf 3293443) (lf 15435874362)) (node (lf 7046832169) (lf 50033349713947) (lf 3342661) (lf 7046832169))) (node (node (lf 11476787339) (lf 12148170901) (lf 59930565173323) (lf 3359103)) (node (lf 3691192343) (lf 1671368) (lf 66528306159701) (lf 1335354)) (node (lf 6509830173) (lf 132505178579089) (lf 3473695) (lf 126458199326806)) (node (lf 58827026554891) (lf 16980385949) (lf 3424599) (lf 58827026554891))) (node (node (lf 918828892453707914) (lf 66524279136309) (lf 68727060930637) (lf 117657408552976)) (node (lf 101715094462613) (lf 1646791) (lf 70926621122617) (lf 16644333688)) (node (lf 319523) (lf 102158438002440724053245970) (lf 3408175) (lf 128657893703776)) (node (lf 12685025453) (lf 63229100089443) (lf 3539297) (lf 12685025453)))) (node (node (node (lf 4764852231) (lf 16174686381) (lf 127558852821190) (lf 3178861)) (node (lf 7674566190327676371080) (lf 1414162721943142426) (lf 70926084153393) (lf 10201374744)) (node (lf 6107127819) (lf 5436448843) (lf 139104597409980) (lf 827446)) (node (lf 56628540137479) (lf 16711868617) (lf 3473723) (lf 136355548954736))) (node (node (lf 110511187435657) (lf 98968060313746) (lf 132506789404841) (lf 3342709)) (node (lf 14161240211) (lf 1548449) (lf 1666395641519816754) (lf 10469810204)) (node (lf 2214813719) (lf 183623408467982) (lf 3482023) (lf 16643981370)) (node (lf 15637749927) (lf 1558295504352788506) (lf 3342667) (lf 15637749927))) (node (node (lf 13624500363) (lf 16443220149) (lf 1630362445917274154) (lf 3473791)) (node (lf 3691175955) (lf 6912925767) (lf 68727597867061) (lf 14630469667)) (node (lf 18143888220177) (lf 132506252353681) (lf 3178789) (lf 136353804124246)) (node (lf 94569476931722) (lf 138553499271324) (lf 3359067) (lf 94569476931722))) (node (node (lf 139279) (lf 66524279021593) (lf 139104396091627) (lf 126453501706256)) (node (lf 101715094446217) (lf 1908937) (lf 1693423836756508728) (lf 475182)) (node (lf 1368227) (lf 133605092909203) (lf 3522863) (lf 138553498501216)) (node (lf 15906349229) (lf 133606435250403) (lf 3342691) (lf 15906349229))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360113478899417102) (lf 860261) (lf 3539303)) (node (lf 3154239495) (lf 12416524441) (lf 139104396091597) (lf 138548129792016)) (node (lf 1269787) (lf 58829040082955) (lf 136905574121656) (lf 827438)) (node (lf 1384611) (lf 188022327492678) (lf 3424565) (lf 16912449637))) (node (node (lf 10134610055) (lf 1466419) (lf 66528037642343) (lf 3375473)) (node (lf 1812127763) (lf 68723570860077) (lf 132507057856721) (lf 136349643374616)) (node (lf 119857170497674) (lf 1712333) (lf 8658034801) (lf 16643981366)) (node (lf 92370185240710) (lf 16711950489) (lf 3350935) (lf 92370185240710))) (node (node (lf 2885804043) (lf 4094074931) (lf 136905372803241) (lf 3449251)) (node (lf 46731190542357) (lf 581699) (lf 134156727894226) (lf 136349911810076)) (node (lf 157232310468630) (lf 7584096337) (lf 3375389) (lf 15704342595)) (node (lf 8560118009301034123400) (lf 16980386011) (lf 3539279) (lf 8560118009301034123400))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 129758144315562) (lf 85771570872336)) (node (lf 118207768879251) (lf 127008023060679) (lf 139104664576181) (lf 15436374118)) (node (lf 10805813401) (lf 63228026200147) (lf 3326245) (lf 128657491050586)) (node (lf 4094042157) (lf 193520556703776) (lf 3539291) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 26941189365777) (lf 57731273482311) (lf 3342697)) (node (lf 9664848010) (lf 33539064487979) (lf 1135037413930401964) (lf 10200924184)) (node (lf 50029725442067) (lf 99740291233316286277107722) (lf 1711438235534524524) (lf 16241279022)) (node (lf 1482925) (lf 14430134471) (lf 3506487) (lf 136354877866086))) (node (node (lf 13355901063) (lf 63225475784723) (lf 66528037642313) (lf 3539313)) (node (lf 5570256915) (lf 16980091061) (lf 132506990543024) (lf 10469359644)) (node (lf 10478020867438799962124) (lf 1679501) (lf 3162371) (lf 14630469690)) (node (lf 3825541159) (lf 136353804779672) (lf 3227973) (lf 3825541159))) (node (node (lf 5033517067) (lf 93091568025198314593337364) (lf 1117020816129196200) (lf 3375485)) (node (lf 1237015) (lf 696397) (lf 133605831098546) (lf 442403)) (node (lf 1318945) (lf 62128917192721) (lf 3359007) (lf 119861129461846)) (node (lf 58827831877675) (lf 16980336797) (lf 3342675) (lf 58827831877675))) (node (node (lf 112710479126669) (lf 1396146124410372118) (lf 68727060930667) (lf 9664118800)) (node (lf 1253401) (lf 7047028807) (lf 138554908754100) (lf 16107462768)) (node (lf 15100813465) (lf 63227757748243) (lf 3244331) (lf 138553095848026)) (node (lf 12684992683) (lf 1843409) (lf 3473761) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 62125695688721) (lf 1612345848116068390) (lf 3457387)) (node (lf 97316511015053) (lf 1414163272303001642) (lf 62129722695729) (lf 117657945423896)) (node (lf 3959644179) (lf 119860459298954) (lf 16980549869) (lf 14362001462)) (node (lf 56628540153895) (lf 15101255881) (lf 3359035) (lf 136355146301546))) (node (node (lf 110510650499207) (lf 92487031301390908245950482) (lf 108807751488355205353373736) (lf 3539315)) (node (lf 10403111059) (lf 1135011022027194524) (lf 64329148555347) (lf 117658213859356)) (node (lf 12684861589) (lf 183623811153990) (lf 3326211) (lf 15704342586)) (node (lf 7046897705) (lf 190221619183690) (lf 3211591) (lf 7046897705))) (node (node (lf 13624270987) (lf 16443154611) (lf 59930564976683) (lf 3383707)) (node (lf 5838675991) (lf 1630279) (lf 66528306159669) (lf 1335363)) (node (lf 2214797329) (lf 132506252353737) (lf 3490079) (lf 128657222615126)) (node (lf 58827831861259) (lf 16980222109) (lf 3473751) (lf 58827831861259))) (node (node (lf 1171471) (lf 31339772715033) (lf 68727060930605) (lf 119856431841296)) (node (lf 10268893333) (lf 15638012103) (lf 1693423836756607080) (lf 16912449571)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3440943) (lf 131956428636256)) (node (lf 11879686285) (lf 106993846205060452603936802) (lf 3162467) (lf 11879686285)))) (node (node (node (lf 2617434119) (lf 132503030833297) (lf 127558852821158) (lf 3244397)) (node (lf 7674638247921714299016) (lf 1548349) (lf 13577380161132188991568) (lf 126454038577176)) (node (lf 6107389979) (lf 7315497035) (lf 3129472) (lf 15435874358)) (node (lf 88858040197222780681601030) (lf 14430052505) (lf 3506491) (lf 138554572243056))) (node (node (lf 110512261177481) (lf 133052988022946) (lf 136904835915977) (lf 3252619)) (node (lf 14161436819) (lf 1515697) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 2214813711) (lf 1712209) (lf 3514795) (lf 16912449594)) (node (lf 11879653513) (lf 14698569931) (lf 3359055) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 9002857885867424759956) (lf 1630361895557480490) (lf 3506559)) (node (lf 5838659603) (lf 5839052807) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 53328528777241) (lf 1008921229187940496) (lf 3195173) (lf 138552827412566)) (node (lf 1417261) (lf 138553096503452) (lf 3391835) (lf 1417261))) (node (node (lf 3154255887) (lf 11511025036863824265240) (lf 132507057873101) (lf 128652524994576)) (node (lf 10268876937) (lf 1646729) (lf 16712114409) (lf 548910)) (node (lf 1400995) (lf 133605361344659) (lf 3178801) (lf 15435874405)) (node (lf 26941189349415) (lf 128658297348258) (lf 3359079) (lf 26941189349415))))) (node (node (node (node (lf 1138823) (lf 1360113478899384334) (lf 893029) (lf 3178857)) (node (lf 122887) (lf 16711622825) (lf 139104396091565) (lf 85772107743256)) (node (lf 3959660571) (lf 7181393995) (lf 2072701) (lf 15435874350)) (node (lf 1482915) (lf 188022327492630) (lf 3408183) (lf 128658296356966))) (node (node (lf 11208351879) (lf 32439284441139) (lf 62129454243881) (lf 3457393)) (node (lf 3422740499) (lf 68723570860061) (lf 132507057856689) (lf 138548666662936)) (node (lf 1286173) (lf 15906513101) (lf 8658034785) (lf 16912449590)) (node (lf 126455045701766) (lf 16711753881) (lf 3547567) (lf 126455045701766))) (node (node (lf 5033287691) (lf 4094107701) (lf 132506789159081) (lf 3506553)) (node (lf 86321931657363) (lf 614467) (lf 134156727894194) (lf 138548935098396)) (node (lf 157232310468622) (lf 6510223377) (lf 3391773) (lf 16107044931)) (node (lf 1400875) (lf 15101288605) (lf 3162451) (lf 1400875))) (node (node (lf 95118293049483) (lf 1396146674501828646) (lf 1062978719843958954) (lf 9663963152)) (node (lf 118207768879239) (lf 127008023044231) (lf 139104933028021) (lf 15704342563)) (node (lf 10805813393) (lf 63227623530515) (lf 3211559) (lf 131956025983066)) (node (lf 7315267629) (lf 193522637217824) (lf 3318163) (lf 7315267629)))) (node (node (node (lf 1335435) (lf 62125695688749) (lf 57731273482279) (lf 3359083)) (node (lf 9664848006) (lf 33539064487963) (lf 1135039063399170220) (lf 10200989720)) (node (lf 32437539397643) (lf 129207314784459) (lf 14020102025498824900668) (lf 16643981358)) (node (lf 98967590600866) (lf 14430036119) (lf 3522871) (lf 138553901154406))) (node (node (lf 13356032135) (lf 32439284424723) (lf 66528037642281) (lf 3391859)) (node (lf 10134659219) (lf 12684992669) (lf 132506722107568) (lf 10469425180)) (node (lf 103914386186389) (lf 5436432455) (lf 3187075) (lf 15033172026)) (node (lf 7046766631) (lf 136354475868312) (lf 3260741) (lf 7046766631))) (node (node (lf 9597722763) (lf 12416622771) (lf 1117024664621220008) (lf 3391869)) (node (lf 30238247673875) (lf 11953940565911115726914) (lf 2007157) (lf 1335350)) (node (lf 2214830105) (lf 132506252353741) (lf 3408159) (lf 123159664394326)) (node (lf 32438747488267) (lf 16980385997) (lf 3359063) (lf 32438747488267))) (node (node (lf 112711552868493) (lf 1515577) (lf 62129722712109) (lf 9664151568)) (node (lf 31338296188951) (lf 7047094345) (lf 138555110105268) (lf 16241680498)) (node (lf 15100813457) (lf 63228026183699) (lf 3309867) (lf 15033213024)) (node (lf 11611234445) (lf 1843361) (lf 3490145) (lf 11611234445)))) (node (node (node (lf 1543626759) (lf 11216124826914660876304) (lf 1612345298024710182) (lf 3506539)) (node (lf 97316510998665) (lf 1414163272303001626) (lf 70926084186193) (lf 119856968712216)) (node (lf 6107127827) (lf 128656552321162) (lf 139104664527037) (lf 14630469686)) (node (lf 30239724199943) (lf 16711950551) (lf 3391803) (lf 138554169589866))) (node (node (lf 92919001325703) (lf 92487031319405306755432466) (lf 136905372803303) (lf 3228021)) (node (lf 12013723795) (lf 1548473) (lf 64329148424243) (lf 119857237147676)) (node (lf 12684861581) (lf 183623811153934) (lf 3350935) (lf 16107044922)) (node (lf 11879653543) (lf 190221619183642) (lf 3342663) (lf 11879653543))) (node (node (lf 11476885643) (lf 16443187381) (lf 1630362445917470794) (lf 3408255)) (node (lf 47830433718279) (lf 5839069255) (lf 68727329415221) (lf 14362001443)) (node (lf 6509830169) (lf 123709085524113) (lf 3522847) (lf 131955757547606)) (node (lf 90068884478223274941366282) (lf 138553499271372) (lf 3490135) (lf 90068884478223274941366282))) (node (node (lf 25839664226315) (lf 66524279136297) (lf 110016824868412175078228012) (lf 123154966773776)) (node (lf 101715094462601) (lf 1712329) (lf 13872528070710125199416) (lf 16912769148)) (node (lf 417827) (lf 133605361377491) (lf 3457327) (lf 133055940280416)) (node (lf 15906250925) (lf 106994141352965631956762658) (lf 3228003) (lf 15906250925)))) (node (node (node (lf 4764917767) (lf 11879653521) (lf 127558852591782) (lf 3309933)) (node (lf 7674638256168252850316) (lf 33539064504349) (lf 13577380161132188991536) (lf 128653061865496)) (node (lf 50031738707979) (lf 14027432139) (lf 8658067577) (lf 15704342582)) (node (lf 88859811084653856798556166) (lf 16711868569) (lf 3522875) (lf 136355683172466))) (node (node (lf 900812294115631238) (lf 133052920774802) (lf 136904835915945) (lf 3375481)) (node (lf 1220629) (lf 1450145) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 2214780943) (lf 6510223437) (lf 3547567) (lf 14362001475)) (node (lf 15637815465) (lf 120410684874907) (lf 3408207) (lf 15637815465))) (node (node (lf 15944059559947) (lf 31339772796967) (lf 130307900137643) (lf 3539327)) (node (lf 3691175943) (lf 6912794631) (lf 112434676557187076642734132) (lf 15033172003)) (node (lf 53328528744465) (lf 1728595) (lf 3227941) (lf 123159932829786)) (node (lf 3288703019) (lf 138553499156636) (lf 3440987) (lf 3288703019))) (node (node (lf 3154239499) (lf 11511308765289616048152) (lf 132507057873069) (lf 131951059927056)) (node (lf 12416393365) (lf 15638012041) (lf 136905641238713) (lf 14362001454)) (node (lf 1466531) (lf 119861130453138) (lf 3244337) (lf 15704342629)) (node (lf 26941189349391) (lf 133056343859362) (lf 3424615) (lf 26941189349391))))) (node (node (node (node (lf 1204359) (lf 1360112928808026126) (lf 958565) (lf 3211625)) (node (lf 3154239495) (lf 16711622809) (lf 132507057627309) (lf 10200834072)) (node (lf 6107144219) (lf 6107521035) (lf 70926889558077) (lf 15704342574)) (node (lf 1417385) (lf 188022327394326) (lf 3424567) (lf 131956831289446))) (node (node (lf 13355835527) (lf 63225610018867) (lf 66527500755017) (lf 3482023)) (node (lf 5570224147) (lf 11658900734476825231388) (lf 132506990739664) (lf 10469269532)) (node (lf 33537319477275) (lf 14027432077) (lf 8657969249) (lf 548922)) (node (lf 1384489) (lf 136354475983048) (lf 3178821) (lf 1384489))) (node (node (lf 2885902347) (lf 7852204085) (lf 1117024664621465800) (lf 3187075)) (node (lf 99516339658901) (lf 680003) (lf 134156727763122) (lf 376867)) (node (lf 157232310435854) (lf 7583965201) (lf 3490077) (lf 16643981379)) (node (lf 32438747504683) (lf 16980336845) (lf 3277139) (lf 32438747504683))) (node (node (lf 112710479093899) (lf 1396146674501828630) (lf 129207784521898) (lf 10939924496)) (node (lf 83573018345606) (lf 117661167575174) (lf 138555110105330) (lf 15704809578)) (node (lf 15100813469) (lf 63228026216531) (lf 3309863) (lf 133055537627226)) (node (lf 7315365933) (lf 1585337444088807456) (lf 3375457) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 26941189333009) (lf 1612345848116297798) (lf 3391851)) (node (lf 9597698182) (lf 33539064422427) (lf 1974385) (lf 10201022488)) (node (lf 50029725442059) (lf 129206375243915) (lf 1711438235534524476) (lf 16912449582)) (node (lf 1368103) (lf 118211661586583) (lf 3211577) (lf 131957099724906))) (node (node (lf 7305658333200028598407) (lf 63225878470707) (lf 108807456308923179341512744) (lf 3424627)) (node (lf 12013707411) (lf 16980091053) (lf 1085497268139327664) (lf 10469457948)) (node (lf 10537361549) (lf 5436432399) (lf 3195139) (lf 827450)) (node (lf 3825606697) (lf 1794139) (lf 3293509) (lf 3825606697))) (node (node (lf 10403045515) (lf 12685058227) (lf 1925227) (lf 3416479)) (node (lf 47830433718291) (lf 1679561) (lf 68727597867123) (lf 475171)) (node (lf 2214830097) (lf 123709085556881) (lf 3440927) (lf 14362124374)) (node (lf 58827831894059) (lf 15101173917) (lf 3408215) (lf 58827831894059))) (node (node (lf 918828891648401546) (lf 31339772813337) (lf 68726792478765) (lf 9664225296)) (node (lf 84122774184073) (lf 14027399367) (lf 2039929) (lf 16643981347)) (node (lf 1335331) (lf 102157552558725185994768402) (lf 3326251) (lf 126458870415456)) (node (lf 15906218155) (lf 1859683) (lf 3514795) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 11879686289) (lf 128108608643271) (lf 3539307)) (node (lf 6493974569610265067656) (lf 1414163272302936090) (lf 70926084186161) (lf 123155503644696)) (node (lf 3959644171) (lf 1679437) (lf 16980549821) (lf 15033172022)) (node (lf 56628540203047) (lf 15101255833) (lf 3440955) (lf 133057014022256))) (node (node (lf 92919001391241) (lf 133602810945683) (lf 132506789404873) (lf 3309941)) (node (lf 12013756563) (lf 1548465) (lf 1666395641519816786) (lf 123155772080156)) (node (lf 6936696433977169445004) (lf 183623811121166) (lf 3449251) (lf 16241279034)) (node (lf 12416524455) (lf 190221619118106) (lf 3162443) (lf 12416524455))) (node (node (lf 13624369291) (lf 12685058197) (lf 1630362445917470762) (lf 3441023)) (node (lf 47832447000599) (lf 6912811079) (lf 68727597867093) (lf 14362632278)) (node (lf 6509830161) (lf 132505178546321) (lf 3277089) (lf 133055269191766)) (node (lf 90068884532266470469812234) (lf 123159933714588) (lf 3539287) (lf 90068884532266470469812234))) (node (node (lf 3154255887) (lf 66524279136281) (lf 110016824881924623227781164) (lf 9664503824)) (node (lf 10268893321) (lf 15638077641) (lf 1693423836756607032) (lf 442414)) (node (lf 811043) (lf 120410953375891) (lf 3506479) (lf 136354475212896)) (node (lf 12684992653) (lf 106994141370980030466244642) (lf 3309923) (lf 12684992653)))) (node (node (node (lf 9597689991) (lf 16174686377) (lf 127008761233574) (lf 3342701)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 13577380161132188794928) (lf 131951596797976)) (node (lf 120407060603027) (lf 1679563) (lf 8658067569) (lf 16107044918)) (node (lf 88859811120682653817520134) (lf 16711950537) (lf 3277117) (lf 138554706460786))) (node (node (lf 900812294652502150) (lf 1482805) (lf 128108608430249) (lf 3408249)) (node (lf 15944596496403) (lf 12685090993) (lf 134706483716307) (lf 131951865233436)) (node (lf 1812127759) (lf 7583965261) (lf 3383707) (lf 14630469699)) (node (lf 15637881001) (lf 120410617757850) (lf 3457359) (lf 15637881001))) (node (node (lf 24740957921293) (lf 31339772796951) (lf 129758144512202) (lf 3244417)) (node (lf 5838659591) (lf 56630687883271) (lf 139104933028083) (lf 15033720928)) (node (lf 10625756950164750401552) (lf 50033618231379) (lf 3260709) (lf 14630559834)) (node (lf 4094009387) (lf 1843297) (lf 3473755) (lf 4094009387))) (node (node (lf 122891) (lf 12416622745) (lf 139104127639757) (lf 133050571571216)) (node (lf 12416393353) (lf 1663051) (lf 16712114361) (lf 14630469678)) (node (lf 1859747) (lf 7852433491) (lf 3162419) (lf 16107044965)) (node (lf 25841409253391) (lf 133056612294818) (lf 3457383) (lf 25841409253391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8e33a82130e01 0xcca23ac40508e9 0xbd416847a58686 0x17ee32985fa8f4f) (w 0x15ca2a5c6530a95 0x1eae2fe87a98c86 0x1eb63b784230eed 0x19023d7c11b0285)) (q (w 0x46c39646418c86 0x1ece17a83ac8f63 0xb423dac3f90831 0x108c27947b78736) (w 0x1d8408d87308f73 0x1ef62a585e68f77 0x194428d47bf828e 0x194c328453f8a7e))) (q (q (w 0x1f0e28d85e70f83 0x194c2c947c587d2 0x1f1e29c85fe8b27 0x1f0431e47c9882a) (w 0x11323e5c51b0f83 0xc743d347cd8372 0x1f4629e85548f9f 0x65c10047d3828a)) (q (w 0x1f5e32d851a8fab 0x155428d853d0cb9 0x15d431385508aab 0x1f6e08d81448fb3) (w 0x15fa3eec1cf0405 0x8cc2ac857f8c8e 0x95427647df8302 0x136414f850c8fc3)))) (q (q (q (w 0x1f640a247e38a3a 0x55406881468fcb 0x1fa612682388fcf 0x131a3f5c479094d) (w 0xac439d47ed89be 0x1fc636b80108fdf 0x16fa3f9c5ef0bd9 0x1fd632c85bf8c4e)) (q (w 0x15dc2e0c5ef0b81 0x14de29b85868fef 0x17623fcc7bd07cd 0x1fee2f385d98ca6) (w 0x16523fec53b0b35 0x20062a687ff8c9e 0x423fec7fd0bc1 0x176432546db8db6))) (q (q (w 0x1b7e36f80109007 0x16c2368c6d10021 0x158c16688058a6a 0x202632b851a900f) (w 0x15d2405c3cd05a1 0x88c14a480d8a72 0x204629d858a901f 0x1742409c55304d2)) (q (w 0x205e2a788158c86 0x194c2e64819870e 0x206e29b854e8b9b 0x1962366c6cd0021) (w 0x15d628d85750c4e 0x14f42bc481d840a 0x207e1e382d08af3 0x1932410c5cd0bcd))))) (q (q (q (q (w 0x14ec2a948238c9e 0x154e36b818c8a77 0x63236bc5a70599 0x14d42b146f58dea) (w 0x1ffc2c245358302 0x209613582950ac7 0x1182413c4df0989 0x194c2dd482987f2)) (q (w 0x202a415c5e70b77 0x193c2ed482d86a6 0x5022e7c5cf105f 0x16fc2a841419036) (w 0x10d43a84831866e 0x14743bb48338eaa 0x149c3bb48358a42 0x120c25548378a46))) (q (q (w 0x1c5c29287229073 0x161e3d485869077 0x147c34f47a9840a 0x4cc064483d8d4a) (w 0x20640a340c984ae 0x95e36480108267 0x20fe3b785250f15 0x210610287d9028d)) (q (w 0x210e0da81b90959 0x12ac25482f70895 0x1cc408286ba908b 0x196e2f7865a908f) (w 0x1e62424c555028d 0x20de41b87730a4a 0x212e17a82f90959 0xffa29cc5390c49)))) (q (q (q (w 0x118a02bc05708c6 0x1832426c1eb03f2 0x73c14b460d8ca6 0x62c144484f854a) (w 0x190c3174851830e 0x214e23484a88c5f 0x215638a81970ec1 0x13d428588230c7d)) (q (w 0x215e2c382648c7f 0x14aa42cc587040d 0xc2ac885b8c8e 0x7240e8885d8302) (w 0x217e21084f483a3 0x81a430c64f0c59 0x14ac0014863839e 0x1334286452b8a5a))) (q (q (w 0x219626784ba8a5b 0x1654433c64f0ae1 0x1ce40e7870c8b2b 0x14f629e859c90d3) (w 0x13da2cec3ef08bd 0x65c20a486b84ee 0xff60bf83fc90db 0x119a437c5930c95)) (q (w 0x13e2028c05100a6 0x11e423048718846 0x21d626684b890e7 0x99a43bc56304c9) (w 0x50613b80d10282 0x6042e286470ab1 0x18b6433862c90f3 0x166443dc6270c25)))))) (q (q (q (q (q (w 0x21fe117829490fb 0x183a440c1cf08b1 0x22162c288838c9e 0x129a443c53d0525) (w 0x219c3074889886e 0x219e23484a68c1f 0x171242bc19710ad 0x222e2d385c58c8e)) (q (w 0x2822dbc6470b6d 0x63c134488d85f6 0x22462358510911f 0x17f2449c375077d) (w 0xf0416848958c86 0x12ac0de844a912f 0xe4c1684899894e 0x161e2c382009137))) (q (q (w 0x4244ec39f05a1 0x216c2d346898d12 0x21722d3c2cd0006 0x4242dc225045a) (w 0xd4c16841838306 0x227e16783aa86a7 0x602450c4210a05 0x161c1354807900e)) (q (w 0xee01d82d08b0f 0x18a2451c2f105cd 0xbc41c848a58bde 0x1bdc03b866a914f) (w 0x22ae3de83e49153 0x1532456c31f077d 0x54c0a148af8c9e 0x1f0427b48b18236)))) (q (q (q (w 0x22d626788b38a36 0x195245bc7c307c9 0x146c1d988b9905e 0xc0418385a69177) (w 0xbdc177841c917b 0x23061fc84c2917f 0x51a461c801052d 0x122a462c2671036)) (q (w 0x87c25448c78652 0x232e23584549193 0x176a466c4350959 0xedc3d788af915e) (w 0xd7c2d348cf8236 0xe1c1c180db11a3 0x23461b488d091a7 0x189c32cc6590a35))) (q (q (w 0xb4246bc5ff11ab 0x108425648d98742 0xd4e1a6835291b7 0x23761828107076d) (w 0x12b425381f5118d 0x184c31385de91bf 0x12a424382d08c27 0x4140a148e19096)) (q (w 0x19840a7868491c7 0x27400f803e91cb 0x1fec1f2403f8142 0x239e23f845e8ff7) (w 0xf9a452c8a50bd9 0x20442ea48e98686 0x206c133481184ce 0xe1440b814691d7))))) (q (q (q (q (w 0x23b61a1849a902f 0x106a40cc8190285 0xd041f448ef8872 0x23ce0aa868a91e3) (w 0x196e28d865b0ba9 0x15543d748f5870e 0x23e632a851a91ef 0x1936326864f0ca9)) (q (w 0x23f628588fb8a36 0x4022d8c5b10599 0x235c20740318062 0x23fe384842311af) (w 0x23d22eac5ef0ba9 0x1934288490181c2 0x23fc382464d8a36 0x240e29e865c91ff))) (q (q (w 0x1632482c51b0532 0x99c32e858d8b4a 0xa9432649078a36 0x242e15282949213) (w 0x243624d88a507c1 0xe1a487c58d04d5 0x195c32185d101a6 0x1ee2488c68b0a36)) (q (w 0xe8c48849138f96 0x245619482d09223 0xe0a312c8d50c49 0x3840a148d585b2) (w 0x246632d8382922f 0xf822d5c5ab0599 0x24761a1891b8f86 0x106420d802d05cd)))) (q (q (q (w 0x10643e6841e923f 0x248608d82988f9b 0x1b2400880e311e5 0x71417f84629247) (w 0x249e48e8708924b 0xf4c355815b116d 0x249c1ca87009253 0x1c3c40587009257)) (q (w 0xf82496c51f0a4e 0xb64488492f8bce 0x1c04384892d0e0a 0x24b449586fd124e) (w 0xf0437f49118e12 0x22f408c83b69257 0xda41af80df11a6 0x193c2ed8383070e))) (q (q (w 0x195c32185d10caa 0x1746069868a81bf 0x19561d185db870e 0xf82469c11b076d) (w 0xb32410c3871042 0x179416b85af8b5e 0x6041f78561081e 0x135c26c81af0986)) (q (w 0x1ee427c84a1099a 0x17bc32286010c52 0x24341f084730bda 0x1c041a184230a46) (w 0x1c1438186c70df6 0x1c3438482d1062e 0x1f0427c45ed9222 0x191613b86298a36))))))) (q (q (q (q (q (q (w 0x13343e0c3ef0985 0x18f42fe87b9081e 0x194432b86530c86 0x13b2486c4230a46) (w 0x24c626184cb04a6 0x1c34291890d0a35 0x15a2486c7050e12 0x9e40cd82cd100a)) (q (w 0x1ee427c841109ae 0x194c321863d0bfa 0x191428d86510cae 0x148c38186c70df6) (w 0x24c41f7870d0846 0x243416b82dd0a0a 0xe5c34587050e12 0x244416883170bda))) (q (q (w 0x148c16c88d68bdb 0x1c14384870d0846 0x2444282893107de 0x24ba2f6c5ed0dfa) (w 0x1c041a1853f0a46 0x1c24488870d0a46 0x17b62f6870f1016 0xe743458155116d)) (q (w 0xd0406f45fd8a42 0x1c0c36386fb07c2 0x194432985e70a42 0x17f437e82d90a36) (w 0xb4438283170a42 0xc3c0f481d881bf 0x1952328c45f08c2 0x103c2ff86270ba6)))) (q (q (q (w 0x1bf416c865107de 0x129c2558421072a 0x1b2406f8701069a 0x17b41688705122a) (w 0x226419d891a81bf 0x147438085ed122a 0x22622ffc0df0e1a 0x245406f85ff069a)) (q (w 0x63206fc5ed05a2 0x93c42684a70886 0x131c28c831f0646 0xc8c44c45ff89be) (w 0x1b2406f870f0bfe 0x37e2f682d1122a 0x17fe19a882b07cd 0xc8c0ec81e90955))) (q (q (w 0x118c36488ad00aa 0x222c1664627861a 0x37c31386fe8ca3 0x37e48a82d10bda) (w 0x55c2f6c2210cd1 0x17862f785e08c4f 0x99a329c9030a35 0x44437c465581c2)) (q (w 0x194e32982948caf 0x118422f80590625 0x1ee607086f68d93 0x201628d88b90769) (w 0x117c445c31f05a1 0x245406f88b987f2 0x247c21084f281bf 0x10d425348d78e1a))))) (q (q (q (q (w 0x1fd63fa851a9207 0x68a1fdc17f07f5 0x5e40d241a382f2 0x6960bf83fe82f3) (w 0x8f20ecc17b03b1 0x5f411d423d82fa 0x8e60be82388477 0x7521ffc17d0fd1)) (q (w 0x100c21741d582e6 0x136e20384da885f 0xc2a170c2c305c1 0x5cc0eb430b858a) (w 0x10c6201843083af 0x1372219c4030865 0x5d411a44dd880e 0x8ce0ba8232846b))) (q (q (w 0x11da0cdc1710335 0xb1c1b94477880a 0xdbe163836e86e7 0x67a1b8c2c706e1) (w 0x5c40ce419f82e2 0xfd60bb83f4833b 0xfda1f9c17707e5 0x149443543f782ee)) (q (w 0x1f7e0ba87de8fd3 0x74202bc17f00ad 0xb1445e41d182e6 0x22f616388d090d7) (w 0xa298c5310005 0x14bc00145338a66 0x14be2ac81808007 0x6022acc55b0301)))) (q (q (q (w 0x157c0c0455b8aba 0x6062b081808abb 0xb32125c5830495 0x16b4166455f8b52) (w 0x146e32e851a859b 0x1512294c65f0a51 0x190c12545458c9e 0x151e2f785468497)) (q (w 0x17ca2a4c5a50a91 0x192400145618c8e 0x156632485588007 0x17d22afc6490abd) (w 0x18ec31a45838c76 0x156e31d855a8b4b 0x15722d4c63b0b55 0x1884166455d8c42))) (q (q (w 0x16ae2f285c8859b 0x16ba298c5e50a61 0x168c2b445ad8bca 0x15be2d1856e8ad3) (w 0x42299c5a30a65 0x5fc0084185830a 0x5be0b7801082ff 0x420bdc17b0021)) (q (w 0x1b4c008417d82fa 0x16be37080108b47 0x422e4c6e30021 0x1bac00845e58dda) (w 0x17ce35480108bdf 0x422fac6f10021 0x199c00846218dce 0x26004818c8023)))))) (q (q (q (q (q (w 0x632006c00d0319 0xb241fa400f801e 0xfce16483f2831b 0x6321fac2c907ed) (w 0x10041f9418d8802 0xfd620083f487e7 0x22da02ac05500ad 0x14843e240578a42)) (q (w 0x18d61ae891887ef 0xc7c22f463b81be 0x96c00744bf897e 0x1c2415b82bb0432) (w 0x12ac0de84bf125a 0x24b4384834d094e 0x2c405d82d90c76 0x37c48a86fd06fa))) (q (q (w 0x23e225fc2d10e0a 0x195c402463b905e 0xd741e786ab0c87 0x2262323c0df05a2) (w 0x24b4384834d072a 0xb4448a84bf0c8e 0x12fe16883c10dfe 0x12fe25f89151171)) (q (w 0x242a323c80b0e1d 0x240be46498222 0xf3c355464f801a 0x23e43ff86490cbb) (w 0x199e1e6870e8cbf 0x88c37f86f90cbe 0x1aa606889068cbf 0x12fc1fd865f0989)))) (q (q (q (w 0xc1445d465f85a2 0x1312370c35d0da7 0xe54371c37d0176 0x1bae19484aa8dcf) (w 0x1c32376c51d0c8d 0x197c26186ed0dce 0x201a32fc4bf07f6 0x1be2213c4270852)) (q (w 0x1aac47d850f054a 0x1334405870f079e 0x1162373c2d10cbe 0x34c1c246ed851e) (w 0x22e63eb85d50de3 0xb44386851d0ccd 0xd3427d88de9177 0x137c387851f0e12))) (q (q (w 0x22ee16884bf1176 0x1602468c8af0289 0x22ec373490b8a62 0x41414a465f8cbe) (w 0xd3449687088dcf 0x243603c81469177 0x197e16883c10cbd 0x22f2488c58d04cd)) (q (w 0x120c44c49198082 0x178432b83b6925f 0x195e38383050fae 0x129c25681f50915) (w 0x24d643d86589267 0x4442888803076d 0xb542d34803854a 0xd743e0493785b6))))) (q (q (q (q (w 0x24ee16d88bc9273 0x17e249ec3ef0995 0x1be249fc18d0a66 0xb4432e83051006) (w 0x12fc383870908d6 0x200e2aa81428cbb 0x1aac1108669029e 0x46c19483cf0956)) (q (w 0xd3437b86f901c2 0x237a4a0c2d10dfa 0x17b42564943886a 0x14ec21088b1128b) (w 0x1be406887d70c8a 0x1c34345834d0dee 0x19744a08395072e 0x2412b465d85a2))) (q (q (w 0x131a12bc00d001e 0x250611188b186ba 0x24f24a3c2771165 0x199a49ec22306ba) (w 0x193232ec2d10cba 0x1936383870908d6 0x1976168865d1255 0x1c2428e89430e19)) (q (w 0x12fc405892d0e1e 0x197416888bb0cbe 0x190e1b38642897f 0x143a1b6c36d10d5) (w 0xa1412b465d91f6 0x12d41da46678502 0x1ffc417850f0c92 0xa9429f88f90c96)))) (q (q (q (w 0x7bc24648bb8222 0x16b4304492b88ce 0x1564303842e8c13 0x115443d85d2925b) (w 0xc1416c83f10706 0x534401494986ce 0x11c4403494b81a6 0x11ac24d480788e6)) (q (w 0x22ee45d86f8929b 0xe424a7c1070769 0x10842534951804e 0x1aaa4aac4f312a7) (w 0x1c2c16883cf1176 0x191e37f8647097e 0x11da2d9c5b305c1 0x22ee22d845503c2))) (q (q (w 0x7c44abc2ab04ad 0xc8c25384ab0872 0xdc24acc4830a32 0xcb41f0495b8ca2) (w 0x20bc3f983830766 0x202447c87d7102a 0x13cc0d9842e92bb 0xfc4259842f9166)) (q (w 0x186c45d88090c82 0xd8c2af85a90c0e 0x23e444183050da6 0x157e11084aa8967) (w 0xb42303c36712b9 0x17b425548bb87a6 0xeca2f6c33b068a 0xbfc1d9495f86ba)))))))) (q (q (q (q (q (q (q (w 0x37c1fc835d08be 0x258e29a861e92c3 0x1f5c3f985ed07c1 0x220c3e084548bdb) (w 0xf923e0c30511f2 0x258444c496582aa 0xd0419e84b292c3 0x133c47e44b387c2)) (q (w 0xb8c21b841892cf 0x1c3c23c85ec92d3 0x142c21088668bdb 0x19042f684cf09e6) (w 0xcec47c88231012 0x17b63eb87f307c2 0x9140d9846f0301 0x16b4279850b0a1e))) (q (q (w 0x12cc1b184cf116a 0xcf42f687070da6 0x190441183e10682 0x1f5c40488f90fe6) (w 0x1c3436386fb0e06 0x12e2259c91d0e12 0xfe44b445ed87e6 0xdc6055837092d7)) (q (w 0xbde25582f70951 0xeca4b6c96b1229 0x12b21b8c3b706e2 0x103c210896f8442) (w 0x17dc1b883f5065a 0xb342d686690b8e 0x135c19d833d068a 0x208c3f9850b07c2)))) (q (q (q (w 0x23e43eb8895105e 0x1c3c38282e91012 0x113c23c896d122a 0xe0438586fb0e06) (w 0x120c387437188d2 0x11a41bf82d10a16 0x102c09d833892db 0x25b427989690e0a)) (q (w 0xd0419e895b06fe 0x11541f080ab07de 0x208c2e087f3076e 0x22dc320882f1106) (w 0x1b4c40488f90fae 0x11a41b88707060a 0xdc61c086fb0e06 0x1fcc1f0833b12c1))) (q (q (w 0xdc447c87d7105e 0x1c24259870b0e1a 0x88417b440b923a 0x1fcc1f083450cd2) (w 0x1c241b8840b0fae 0x102e38684b3123a 0xcf44ad837f12a9 0xf84055833b0682)) (q (w 0x190441787f3076e 0x1b4c40488f90fae 0xdc42058707060a 0x1c3437d87030702) (w 0xdc648e87090966 0xce2205c3f91261 0x21ac29583b70082 0xfd41c384150036))))) (q (q (q (q (w 0xcf42d686d70bee 0x20bc2e087f307c2 0x23e43eb8815112a 0x25741af83691012) (w 0x2556382886b85b2 0x11e448a82e90816 0x1b1c37d8703089e 0x247438484b30e16)) (q (w 0xdc437e895d06ba 0xe1c00a833892c3 0xcf445e896985b6 0x11641f080470682) (w 0x220c2e087f3076e 0x23e43eb8815105e 0x258438383051012 0x2574363870308d2))) (q (q (w 0x1c124b0c3710dfa 0xba4364886b07f2 0x1c0c22780df059e 0x1c2c1d786c70df6) (w 0x632435c95d06ba 0x25c619c845b05b2 0x25a42958041008e 0xcf42d686d70bee)) (q (w 0x1fcc1db83e10682 0x205441788830b82 0xc1440488f90fae 0xd7c4b0886b0e0e) (w 0xdc437e895d06d2 0x12cc36386fb0e06 0x12ce1fc845e86e3 0x13cc27c824709b5)))) (q (q (q (w 0x21ae27184c489b7 0xccc02280150a65 0x29c1b94961866e 0x172a4b9c383070e) (w 0xe1c053837312c2 0x10dc3da49758706 0x11543834977922a 0x25cc169832d12ee)) (q (w 0x1b5c2fb85c5031a 0x1bec38183410b5a 0x171638584690e0a 0x1b5e4048641085d) (w 0xb32328c65112e5 0xd742e380df05d2 0x1bec381838312e6 0x25ac06f42cd8e16))) (q (q (w 0xc3422f45c786ea 0xaa4006496b88f6 0xcec1a2894492e7 0xccc022830a928b) (w 0x3944794979866e 0x88416048f39246 0x143c136829b1247 0x25f645a84cf12f7)) (q (w 0x1c3c1e581510d55 0xd14334897d12ff 0x208c3f9814b07c2 0x1c3447c87d7116e) (w 0x247438483710dfe 0x6cc174892c92fb 0x13dc46b81e7048a 0x1c0c285850f09e6)))))) (q (q (q (q (q (w 0x235e382870d0d8e 0x10dc259830d05a1 0xb32496c7b512ee 0x24b446b82d309ae) (w 0x1bf437f870d07f2 0xb3638487050e16 0x182c23782450a69 0x142c28784f30366)) (q (w 0x202432088b30dae 0x157a36bc8f91046 0x1c1c36b84d70b8a 0x1c343638703059a) (w 0x247438486fd06e2 0x2024320881512fa 0xcec47c88231106 0xd14334833d0682))) (q (q (w 0xb363eb87f307c2 0x23e4411897b1165 0x135c32846d78296 0x1c0c16682d90dae) (w 0x1bf41b8870d0df6 0x22dc4be891d0e12 0xcf41a08809102a 0x1fcc1f083450cd2)) (q (w 0x1bfc45b897f0fae 0x13c04c42cd86e2 0x23cc07b88ad0656 0x237c20b83910f6e) (w 0x52c2e381550d16 0x4841ee45c786ea 0x229c47983111126 0x171c1fd80df059e)))) (q (q (q (w 0x133c38583750986 0xf7c28286d7099a 0x1fcc1f0833b116e 0xd14334897f0fae) (w 0x1f5c45b87f307c2 0xb34386891d0e12 0x207a166c3710dfe 0xbfc19a437185c6)) (q (w 0x7bc167848c87bb 0x12cc2e3c467122a 0x1334262465187f2 0x107c179841a8daf) (w 0x169e03f85a691af 0xfe4259831f0d91 0xbd417c87ea91e7 0x25de17c84a6925b))) (q (q (w 0xf1435582a50cb9 0xb34380870d099e 0x143a32ec70f0e16 0x208c25d83b5051a) (w 0x202447c862f105e 0x1bf432e86ff06ce 0x1c34387870b099e 0x124c27a465d8df2)) (q (w 0x1444234897692f7 0xd4c15288f91046 0x19741e286ab097e 0x1be438782cd0e02) (w 0xa5c03f81d492fb 0x7563dc81050292 0x23fe38282d911fd 0x135c2d8856f03a9))))) (q (q (q (q (w 0x1444287847308e2 0x23e43e8853d1046 0x1c24326844f0a36 0xf1435582a512fa) (w 0x1c3c38686fb0e06 0x12fc17486f90dfa 0x75616687010cba 0x10dc238c2f10f69)) (q (w 0xe842ed456f897e 0x1c1416c8809102a 0x1c0425f86fd0ade 0x24ca2b7c65d059a) (w 0x12fc1a982cf05f2 0x15bc16687010cba 0x102c17f895e8adf 0x6a429a45db8ca2))) (q (q (w 0x12343f1849d03b6 0x104c2fc86c908d2 0xb6421183ef07ea 0x113c2ed870511fe) (w 0x1c3c38686c70e06 0xb3c25886f90dfa 0xb34380865d097e 0x202444a81d50dfe)) (q (w 0x14e447c8823105e 0x176e2b787090cb2 0xc1423586ed076d 0x1c3c2ed87070c9a) (w 0x20bc0ea86ff0df2 0x15bc38488f91106 0x15be1ae838283ab 0x24ca2edc5610319)))) (q (q (q (w 0x191a326c2cf086e 0xb3438082d10782 0xb3438081d50726 0x1534417894e83ab) (w 0x190c1c986fc8c8f 0xf441e186ab0dfe 0xb3438081d51016 0x24b432b46438e16)) (q (w 0xf0c37f83d10d56 0xb343808643097e 0x15a40cd465183aa 0x17e413c827701aa) (w 0xfd427c8413070e 0x1c1447f842305b2 0x12c4386844f0f6a 0x190444a88150c86))) (q (q (w 0x1a2c32b87091012 0xe8417882f90dfa 0x1bfc1e886ab0726 0x1c0432184bf0786) (w 0x35632881d5059a 0x117a0eac3c905a1 0x133428142798b8e 0x1c2422087ea859b)) (q (w 0x68a2b4c33b0686 0xb620d8419005a 0xcec1a189430e11 0xdac06d83888b8f) (w 0x190e22082d086d7 0xd841a0833d0b4d 0xdac1c183330672 0xb422d3c2d912d2))))))) (q (q (q (q (q (q (w 0xbc448f46518732 0xe9416846578832 0x2512376c68b0cbb 0x140a3f1c0d5086a) (w 0x142c26688ff8cce 0x1e9a4a1c46908fa 0x250c25349458646 0xf842f48823128a)) (q (w 0x35438784350fc6 0xb44313884a8bd3 0x25ac3eb87f307ca 0x129a2f4c5e907fa) (w 0x17a4493462788f6 0x22da2f4c6ff0e02 0xf2c35587e382a2 0x1c0437f85e91287))) (q (q (w 0x17542e085a68bd3 0x66c29885668b4f 0xe1c18481ad0036 0x103c20a836b1202) (w 0x1bec38182d90b4e 0x6e2ea83f10d8e 0x66e06a85c71235 0x6c345839d0df9)) (q (w 0x202445b889502aa 0x3540cd87050fae 0x17a44a187070e16 0x239a00dc7010dfe) (w 0x1cc04d419b861a 0x202431784b680e7 0x6b61e0889c8137 0x6e00d80d50dfe)))) (q (q (q (w 0xdb21b5c3530fd5 0xd444b7436d86c6 0x1a2c02b815d0cd2 0x1bf421a8651073a) (w 0x35448e86070e12 0x249a25bc01b0e16 0x169e06a8567886a 0x247438489450fd5)) (q (w 0x12de25b870f0b4e 0xccc384833b0959 0xb416981b50f4a 0x1f5c2e084190836) (w 0xcce2d384b7034a 0xccc18284b70e0d 0x157a199c7010036 0xd9c46a44b788f6))) (q (q (w 0x179c4b287008b4f 0x1bf41ce868b0a7e 0x1c143eb85d50b4e 0x354385801b0666) (w 0xe8c45c868a8667 0xccc1ca86fd06ce 0x6e00d870b01aa 0x37a199c3530c4d)) (q (w 0xfe417886570716 0x245447945a78f6a 0xbd432645c78876 0x181e45283e68bd3) (w 0x352313c0d10285 0x24622fec7010bfa 0xedc19c8341067a 0xb6418283e112d2))))) (q (q (q (q (w 0x179c2e085d50bc2 0x14fc3eb87050e0e 0x1c0c17c843501be 0x1c2400d80d50d8e) (w 0x1bf44ae835d123a 0x25523d2c7010bfa 0x113c06f85a705d2 0x12c436386fb0e06)) (q (w 0x1c044ae835d0036 0x1042fb8970914b 0xcf445e85ad008e 0xf844b483b70682) (w 0x17042ea85e11106 0x14fc3eb88f90bce 0x1e944528707060a 0x17f437e895d06be))) (q (q (w 0x12c436386fb0e06 0x103a381c7010036 0xe0c2e987c70b3a 0xc34259870505b2) (w 0x37c48a82d106ba 0xd0c4a6459d8dfe 0xb642b784c28f4b 0x10d42b7c70507f6)) (q (w 0x188c2ea87a50e12 0x1674383853f0fae 0x35421082f909f6 0x1bf400d87030e02) (w 0xe942e8459d8bfa 0xe0c1c3835d01be 0x169c38282d90cb6 0x17f437e801b01aa)))) (q (q (q (w 0x25b41c145d18b3a 0x11a42e28455065a 0xf8419d833d094e 0x1c142f4865707de) (w 0x115638386fd0962 0x14fc32588670a15 0x130c26683e10676 0xb641fd838306ba)) (q (w 0x247438484550812 0x179c32585d51106 0x174429f87d711f2 0x1c0c2fe86fd0b3a) (w 0x1156380801b0e1e 0x19441ce89290d15 0x142e22a80d50e02 0x174c1f787c7081d))) (q (q (w 0xb6405d8383098a 0x37c382835d06fa 0x137c21082f90b8e 0x115406a88a50dfa) (w 0xebc28586fd0036 0x16e4165897881bf 0x16ec2e6896112ea 0xf8441085e7019e)) (q (w 0x1a2c2d3870505b2 0x207c1d282f90ad2 0x142c37e80df0dfe 0x12c436386fb089e) (w 0x6c22a80d50e02 0x3542b38700819f 0x24744ac870881bf 0x115406a84df0e02)))))) (q (q (q (q (q (w 0x1b8426142cb8036 0x137c32882cb07f6 0x1c1c00d845501aa 0x219c3e0450b819e) (w 0x24741ae833b0e12 0x137c38086d307c2 0x179c00d845501aa 0x37c06787070a7e)) (q (w 0x175428586fd0ade 0x115406a84df0fae 0x194206fc0cf0036 0x554376450b878e) (w 0x35438082cb116e 0xb6431a84c28597 0x1bf4165870507f6 0x33c06f86ff0a16))) (q (q (w 0x35400d845509be 0x37e16783d4819f 0x1462165c069012d 0x1b8c2614455890a) (w 0x6c1cf84be8acf 0xb4200dc0d5019e 0x7bc0ec40cf88f6 0x12fe240851881ab)) (q (w 0x143a2b4c11b0291 0xabc4ab456f899e 0x10a40c984108b3b 0x169e07081468327) (w 0xeda2e2c0250345 0x1f6a2e3c7d70bc2 0x24b416845cd9156 0x17a616783a68ba3)))) (q (q (q (w 0x23222fec24f0471 0x22bc0a446358872 0x18da32dc11b076e 0x181c24d45ad8b5a) (w 0x18de31e84f28937 0xe12318c5d50c61 0xd9c40b46c786ce 0xaa409b46e381a6)) (q (w 0x1c0e3fe82968ddb 0x1be23d2c0d3028d 0xca428c46f9919e 0x110c27d82d10b3a) (w 0x121447f459d85f2 0x1c342ce84a70a26 0x1c3c29387090a4a 0xb423e0c9450a42))) (q (q (w 0x139428c47fd8646 0x1f063e08700902f 0x199c12b84e50a05 0x1b8a333c219043e) (w 0x1bf4345807902a6 0x197c38583950746 0x14743868441086a 0x147c38482210cd2)) (q (w 0x252438346e38036 0x22741ca847b0dfa 0x1474386851f0e12 0x1c2c37184ab08d2) (w 0x10d422087050cbe 0x1474386851f0e12 0xca444e465f8036 0x197c253851d0e1a))))) (q (q (q (q (w 0x147c38487c10dfe 0x1c241a9801b0e1e 0x6c3e0870f0a3e 0x1b8e1cf880a8cbf) (w 0x148c386865f0f82 0x34446247058036 0x1c22433c22f1043 0xbe440547058e0a)) (q (w 0x5643dc86f8914b 0x1bf434583d10d56 0x19a4182889b11b2 0x129c4b787070906) (w 0x1462334c8a50fd6 0x19a437f46ab89c6 0x1c1432f801b0f82 0x1be62e086148cd3))) (q (q (w 0x197c382882d0cd1 0x237232fc01b0f82 0x14f414b466991a2 0x1c162c682688dff) (w 0x1c1e1688329094d 0x149438686671095 0x149c38485210e1e 0x1494386881f0b3a)) (q (w 0x148438785270e12 0x1c322cec65f0036 0x1c3a333c51d035a 0x167438086670786) (w 0x146200dc65f0036 0x13ac281459d83ea 0x197e1f7841089d7 0xed2333c3430941)))) (q (q (q (w 0xfe43e6470d8222 0x1f0626387208f73 0x14423e6c3f908cd 0xc141db47eb854a) (w 0x10ac21688069173 0x133426787c08857 0x44c08b8532885b 0x45408c85308f83)) (q (w 0x23261e782d0900f 0x1b3241cc3511071 0x233e004800f001a 0x4ca3dec7bd0fb5) (w 0xc1422d413381a6 0x136e2d684da91a3 0x16b615682a9119d 0x235625983f91255))) (q (q (w 0x195c473c2f905a1 0x24e4465465787f2 0x9fc14188ce9197 0x2466083814491ff) (w 0x2242493c32908c5 0x24a6152884f10de 0x5f2495c22f0971 0x94c11c4939816a)) (q (w 0x132a4a1c4cb0986 0x94c265494986ea 0x21724a6c3750986 0x8e426541df83be) (w 0xb424a6c375129a 0x6e40d14955915a 0x1dc20dcc419083e 0x25524abc72d039e))))))))) (q (q (q (q (q (q (q (q (w 0x21dc14a4955914e 0x25662ca829290ef 0x35623380d508bd 0x80c4aec60f08b1) (w 0x258617c841c92bf 0x14644b2c32907ad 0x25b6109866c92d3 0x8024b8c8610975)) (q (w 0x8bc13249758af2 0xb24200885c92fb 0x25fe0cb83f28593 0x1196186832908c9) (w 0x107a4acc959040d 0x1272013c025004e 0xbe422349818842 0x26160cb876e9307))) (q (q (w 0xa4a46dc33b11b5 0x33a4c3c225053e 0x17c42e49899096 0x2fc094405d80ba) (w 0x239c281405f8216 0x131426180bb07fe 0x14624c5c4df0217 0x2ec4c5847f0bfa)) (q (w 0x262e26f84c50986 0xc86230832108cd 0x140dc838b05cd 0xb3c23d844903b2) (w 0xc8411c818b0312 0xc3c0ec498d8176 0x62c281898d08be 0x42c190823907fe)))) (q (q (q (w 0x42e26284c30176 0x126e29383430935 0x1c5a4c6c0891091 0xd1c33a4985930a) (w 0x26460708384931f 0x2824c9c2d90265 0x41435f499580d6 0x11f423049978e6a)) (q (w 0x266e07088c49333 0x23b24cec3430669 0x221c28d48ed8a4e 0x3400485e4910f) (w 0x3400486d0933f 0x1f8426249a1801e 0x12b4192848a8fc3 0x235c173448b8952))) (q (q (w 0x268e1fc841e85cf 0x107a4d2c3f90835 0x22b418a49a785a6 0x11f44224315877e) (w 0x1b603680a09353 0x12a24d5c3530959 0x17e40c649ad88f2 0xcd24d8c535135f)) (q (w 0xa1400449b3860a 0x137c28c49b58502 0x26e61f8871a936f 0x25c04f832700e1) (w 0x26ee1948488864f 0xf6a458c4cd1161 0x26ec28c49bd859e 0xd3c1aa82d09377))))) (q (q (q (q (w 0x95412684c4869f 0x1064177884286ab 0x1932421c4450836 0x6d4160464d86a6) (w 0x10d425449bf836e 0x270e31784bc9383 0x140a4e2c33b0f89 0x20bc45c49c7850a)) (q (w 0xd5c16849c991f2 0x27361fc810a9397 0x115a4e7c2f90899 0xbe423849d1839e) (w 0x274e02c81d888e3 0x8e24eac7f70409 0x6d401649d78016 0x276e05d823893b3))) (q (q (w 0x6e24eec3f91315 0x15fc29749df800a 0x1de429287a08aff 0x1f2432c49e1906a) (w 0x4442e347c987e2 0x278e16c84128b8f 0x241a4f2c3050f29 0x23624f3c271044a)) (q (w 0x262424549e9859e 0x1b1c31884bc9313 0x110c245463186ce 0x189e0a6862693d7) (w 0x26d4006800f0c41 0x246a4dac2850502 0x24724f6c3430a4e 0x236432e87171076)))) (q (q (q (w 0x27be03582210e3e 0x27c611089ed0e3d 0x7541f187bd0e29 0x1c5c1d2834502ae) (w 0x86446747bd8746 0x1ef433549f3843e 0x1c5c38889f11152 0x22ac0a247bd8746)) (q (w 0x22a60448151020a 0x1c7c241881713e5 0x22a429085270e4a 0x197438b87bd0d5a) (w 0x1c4437b82b70746 0x22a604486f68f7b 0x73c38e888b124d 0x15444068203038a))) (q (q (w 0x824082814d028a 0xb3c34687110dee 0x1732455c7bd1152 0x75439287150a42) (w 0xf3c38b81551176 0xb3c45488ab0d5a 0x17363de868d0e22 0x1c74392892d0e3d)) (q (w 0xf940e785210a4e 0x152c40685e70406 0xb4445481470aa2 0x34c0aa87110dee) (w 0x194444e87130e2e 0x1ef434682090b9a 0x1c740e284628a97 0x181c25045cd8406)))))) (q (q (q (q (q (w 0x1ef604481488c0f 0x22a610b821d119d 0x41438a83c50d59 0x2362455c1450fb6) (w 0x252c3464927879e 0x2364082851d0e26 0xf0435687251136 0x252e39183c50786)) (q (w 0x20541da893b070d 0x153c1808307105e 0x52432d82e90a9a 0x1b2c1c080d30756) (w 0xc06075811b0e32 0x143c111835d0859 0x20bc4118649076a 0x534455854d0ffe))) (q (q (w 0x1c94356851d054a 0xe4c44d880b079e 0x46c39183010e26 0x1732180c94b0e2a) (w 0x171c28d83050af2 0xca435687250a3a 0x236418f83cf079a 0x252c38a83010d1a)) (q (w 0x1c4437b82090112 0x51a180c54b0e46 0x2240a2442d8112 0x1c7c110866a8b9b) (w 0x1c5c1f388e9068a 0x1f0c2a583011076 0x19262a583011076 0x1c7a32dc5550291)))) (q (q (q (w 0x55c3358221123a 0xc0438b883b0c92 0xe4c44b43018a96 0x1926007864e8a97) (w 0x22422b7c51d0add 0x5dc164464f8a3e 0x1bde29388e88593 0x24a23e1c2c712b5)) (q (w 0x61c4d448918a3e 0x23a60c389ea9157 0x22d2489c5231225 0x100c21548b58a3a) (w 0x109e20184268857 0x22e04580050119 0x2363bc81510d89 0x254248ec4ed0989))) (q (q (w 0xfc420849298046 0x252e1a286829277 0x11324a8c5f907e9 0x26724adc41b11ae) (w 0x163c13d49a985fe 0x274c22f427b8ab2 0x7a40ec458f88c2 0x274e41484b300b2)) (q (w 0x176e29785db08ad 0x27ae23083210919 0x24006800f0be9 0xb9e173841e8beb) (w 0x107e3ab84cf0eb5 0x1152309c61308b5 0xf3c44d49f189d2 0x34007817e93eb))))) (q (q (q (q (w 0x133c39149f78012 0x2fc060805c93f3 0xb4202ec12b0252 0x227205fc39105e2) (w 0x7d423049fb862e 0x23ec2b749fd93d6 0x22c428748fb8a3a 0x178432588b1876a)) (q (w 0x13aa4ffc7d70a7e 0x99a500c285087a 0xa044fb4a03845e 0xce24e3c503138e) (w 0x1a22502c7d70b82 0x281e004800d001e 0x3c00680090c41 0x3c004817a9413))) (q (q (w 0x140c28a84a89417 0x283e4a284ac941b 0x12aa508c21f0886 0xb44509c4830ffa) (w 0x283e5078441142b 0x285e28c84a50a05 0x1f6c50cc1050d69 0x25743ee4a1b828a)) (q (w 0x285c507495d839e 0x287621a802c942f 0x18b625c862d0401 0x28742e483f1032e) (w 0x27dc1048301045e 0x1b4410c8257039e 0x267c0bd88731412 0x27dc007800d0012)))) (q (q (q (w 0x285c26684df09ca 0x283e50782191422 0xb3625c84210599 0x65c3e3862f0822) (w 0x17242cc859707e2 0x8bc0e78a1d0526 0xa6c4398a0904ae 0x209c4cf817b1342)) (q (w 0x3400489f70c92 0x283c15582af001e 0x283c15582af119e 0x285e317854e9423) (w 0x73c50fc1050d79 0x15343ff8293052a 0x137c2814a219436 0x289641583e29447))) (q (q (w 0xb42513c3050eb9 0x46c50c4a2986a2 0x87c2218a0c9433 0x12a2506ca0f1422) (w 0x22141324a0f8576 0x190a442c19713a2 0x121412b4a118906 0x28ae50682850502)) (q (w 0x221611783f11109 0x28ac01685c91342 0x282441385e51422 0x34324800f0012) (w 0x11e424288cf13ee 0xa14140826d08d2 0xdfc3044a11941a 0xbac0d884330636))))))) (q (q (q (q (q (q (w 0x105422d84bd0972 0x73c44282010822 0x21ec3e3880d07e2 0x9942c288610b12) (w 0x26d2304c197045e 0x267c4d0860910e6 0x16bc2d185c9104e 0x13bc247817d02f6)) (q (w 0xa144fb88cf04da 0xa040048a0d0502 0xa140068a0d050a 0xa040078a0d0502) (w 0x27dc50e8a0d050a 0x95c5068281050a 0x5f650682850502 0x283425484fd08a9))) (q (q (w 0x28440be82af0432 0x384068869282fb 0x99c2b1829884af 0x1c440e7871c88ab) (w 0x168e191835a8ac7 0x3400780090dbd 0x26d608386ae8c13 0x283634780d30e51)) (q (w 0x95c34680d30e25 0x54c0aa867484af 0x80c3ec87da9423 0x28b600680109457) (w 0x3400780090b91 0x267e007899e8b93 0x1dc517c1971081 0x1a3c336873101a2)))) (q (q (q (w 0x80c3fb83349463 0x28ce03b8a2a8fef 0x65c4bac9750a35 0x28de1ba8954946b) (w 0x22b61ba88ad11cd 0x1efe37b80890f7d 0x9a2473c51f0cb1 0x10c0ef4a3981c2)) (q (w 0xb02021c2050402 0x52c13281df84da 0xa3c40481450a6e 0x4143134a3b8536) (w 0x28c116826a947b 0x6ac1238180947f 0x64410241ab880e 0x13d4206897c9483))) (q (q (w 0x14fc28d863d0b1a 0x290e23589d0881b 0xeda522c2d9066d 0x1dc0a247038e06) (w 0x13d2524c11b148f 0x13644d84a4b8a12 0x78423a49b1899e 0xd26250849d0692)) (q (w 0x293613a82710a69 0x10423f8c3110fe1 0x24aa527c423032e 0x115a495c757083e) (w 0x21e41b74a5190f6 0x1d441fc88ee90f3 0x14aa477c18f032e 0x10d42814a53822e))))) (q (q (q (q (w 0x295e1a187c494ab 0x29662358a5111cd 0x146a52dc3590955 0x108442946ff8dfe) (w 0x1314266850e90a7 0x194a52ec53f0c96 0x132a52fc74b0236 0x20bc4584a6186fa)) (q (w 0xab42a948b19046 0x4141e286b294c7 0x298e1548a6294cb 0xa5c533c8010291) (w 0x46c532874a94d3 0x29ae06e852a94cb 0x217a536c4391359 0xac074485f899a))) (q (q (w 0x29c645788dc94df 0x13d2539c28d120d 0xdfc26e4a758362 0x29de08e890489bb) (w 0xf9253cc2af0aa5 0x23844c44a7b8fe6 0x1d443aa88331382 0x1d5441989aa91c3)) (q (w 0x42c234852c9067 0xbac219452d9052 0x194a219c411082a 0x146c2c6822d147e) (w 0x17dc1fa8192947f 0x29f629585310a5e 0x29fe255884b1229 0x12e2296c3f90a59)))) (q (q (q (w 0x17e40c083f309aa 0x64405185330a62 0x8bc4be8a03032a 0xa5c53d859a89ab) (w 0x58c3598521020a 0xb253dc74d0296 0x2a061fc89d3094a 0x374541c27510b9)) (q (w 0x9641604a8581b2 0xfe426287e1123a 0x88c10481970ea2 0xa4c101820714f6) (w 0x37453e4a7b8eb6 0x29f611282910292 0x99406e82711505 0x65c51f8a7d04d6))) (q (q (w 0x146c2c687d70a76 0x71c0e68809112a 0x20a4234851094fb 0x29ec0e28a7d0ea2) (w 0x1cf404487e70d26 0x1bf438986d50e9e 0x15e43eb853b0eb2 0x14fc325851b0a7a)) (q (w 0x12c43ad874d0a42 0x1c1ff4a7b889e 0x9fc1fc82e7123a 0x63c0cb82c10ea2) (w 0x1c4c10182070412 0x992173c1630dfa 0x14bc541c2750322 0x52406c80dd0a56)))))) (q (q (q (q (q (w 0xb9c0e6828f0516 0x1acc04487e70d26 0xa6c15282a3053e 0x1b543a7873d14f6) (w 0x14ec3ac86fd0e26 0x146c2c685790fae 0x1ca43ad874d0a42 0xb04154891c85cf)) (q (w 0x19c4134816504da 0x81c1048077027e 0x1d441fd81970402 0x6340f289d094f7) (w 0x1f0429585f90a5e 0x1f7410381950322 0x1acc53d84090112 0x44c08281170446))) (q (q (w 0x1d3c39e82970526 0x73c4c384b10daa 0x1f8253dc75b0ea6 0xb0413682650446) (w 0x82403b867102ca 0xfec0cb8201040e 0x27142554a878ea2 0x1d5410a846902ae)) (q (w 0x15f40c68a4313a2 0x64429a855b0bf2 0x1d3c3ee82070412 0x23e444185790daa) (w 0x146c29e81cf130e 0x292a4e2c2a30a42 0xfbc29789d10362 0x88c11687e10a56)))) (q (q (q (w 0x824160826d04ca 0xa8c14d81cf0402 0x44c11689049497 0x292e0c88a4a9513) (w 0x14ac338852f02ca 0x271403e808300ee 0x1acc54384091512 0x29ec14d82a50546)) (q (w 0xb9c3a981cf130e 0x1b543a7873d0962 0x15e43ac86fd0e26 0x18f428d853d0b1a) (w 0x148447c88830a7e 0xb9e394875b0e9a 0x2716103813f04d5 0x27140ca81910591))) (q (q (w 0x241414981170546 0x16342bc89871512 0xb2253dc51b0a7a 0x9ac13a80d901ba) (w 0x146c2c68197081a 0x6444be440d845e 0xfcc2fc8a4d0a6a 0x113c47d829f081a)) (q (w 0x146c2c686d50e9e 0x8bc53d81c7039a 0x10340e78752881b 0x107c495822f14f6) (w 0x202431782e70eae 0x1ca437e87130eb2 0xb9e3ad874d0a42 0x14ac297820d11c1))))) (q (q (q (q (w 0x8240cb81950322 0x45c0448203040e 0x29ee36a874f0e7a 0x14bc1fa81b10821) (w 0x20c299852b0bf2 0x65c100820700fa 0x81c1318148950f 0x29ec48280891517)) (q (w 0x1f5c29d8a890dfa 0x146c29e89870af2 0x1ca43ad87130a42 0x294e0898a5294f7) (w 0xb0435981a714c5 0x3740a5815110b6 0x1cf41488149028a 0x298e3a686d50e9e))) (q (q (w 0x143420884930865 0x14bc2fb824707ea 0x6bc29585310c0a 0x298c135826501ba) (w 0x8143498209050e 0x1b543a7873d0fce 0x71c0e681cf09de 0x16342bc87d70a76)) (q (w 0x225429f864b0a36 0x14840cb8a3f1012 0x14b43a880890e9a 0x1d4c0e284b10e26) (w 0x148429f864b039e 0x824520452d8e9a 0xa1c29582c10a5e 0x1a4c06c80dd0296)))) (q (q (q (w 0x1cf43f38149028a 0xa3c04486d50e9e 0x14b43f3c29b053e 0x1f5c28d853b0af2) (w 0x7343ad85210e26 0x1ca43a68a7b038e 0x294c297452d8dfa 0x271415181950322)) (q (w 0x15e44828293130e 0x290628d853d0b1a 0x294c29782470a1d 0x9ac10281af01ba) (w 0x192c2c6857912fa 0x8bc52081c70a7e 0x21fc39e874f0daa 0x17b2531c51b0a7a))) (q (q (w 0x1f0429885f90356 0x298c0cb819509aa 0x163443f81130112 0x2024317851b0a7a) (w 0x29040e781c7039a 0x1d3c36a8521045e 0x7340e387e70e7a 0x146c29d85791482)) (q (w 0x14b43ab822f0fae 0x1cf43a6852105ce 0x1bf438986d50e9e 0x1bfa173c7290eb6) (w 0x147439482e714ca 0x123226ac75b0eb2 0x62c4e983cf1502 0x1f8448e82c10312)))))))) (q (q (q (q (q (q (q (w 0x113c543875107f2 0x1bf436a874f0e7a 0xa7c151829b0962 0x135415286b302ce) (w 0x146c2bc87131512 0x24141118809112a 0x29943ad87590a3a 0x216a246c72905ce)) (q (w 0x2a2c03e80831496 0x18f4441848d0ea6 0x241429d85790b1a 0x1f5c28d853f11f2) (w 0x1c4c36a874f0e7a 0x1d6428e8a650dfa 0x1acc0b3829f0546 0x1ca43ad84d5054a))) (q (q (w 0xfe452e448d85ce 0x1d3c39e8a7d0ea2 0x73c3a984b10daa 0x22428e86530446) (w 0x29aa26aca650e26 0x7fc135452d81b2 0x2a0c297852d0292 0x163426a829f0516)) (q (w 0x1cf43eb851b0a76 0x299438986d50e9e 0x12340e381cd0a3a 0xb9c3ad86fd0eb2) (w 0x65c419448d8e52 0x135610182070412 0x203447c851f0112 0x2a2a2f6c5990ffe)))) (q (q (q (w 0x1f5c28d853b0af2 0x274e1d182568fcf 0x297629d8a4b8292 0x147c26a8a638aee) (w 0xa6404487130fce 0x135653287130bda 0x1f5a2f6c3f50821 0xfd421947e794ba)) (q (w 0x20cc29a85f90c16 0x1d3c1028209041e 0x29ae27784b10daa 0x7340ca819110b5) (w 0x14b40a44a7b838e 0x83c301852f0fa2 0x1b543a7873d14d6 0x11ec44e4a6b840a))) (q (q (w 0x29ac33883590956 0x1d5453d82050412 0x1cf411287e70a3e 0x299438986d50e9e) (w 0x73c3a981c7039a 0xa5452e859a8fcf 0x298c3f34a5d94ca 0x2a023f3ca6514ba)) (q (w 0x1d543a8883311de 0x1f5c135851f032e 0x5242a7853b0a6e 0x1c4c3f3828b13a6) (w 0x13540e7875314ca 0x1ca43ad82e7091a 0x123637e80890dfa 0x1d3c39e851d1481))))) (q (q (q (q (w 0x1d5c117875b0daa 0x8240cb88e089ab 0x16644068203040e 0x299414c80890e26) (w 0x29023f3c713045e 0x13543ac87e70a3e 0x1d6c36a874f0e7a 0x13563898757045e)) (q (w 0x2024206862f1255 0x107c3ad851d0eae 0x107e5328652881b 0x14ec20f828f1495) (w 0x1c4c3ab822f0fae 0xfbc190889c8fcf 0x218414a85070972 0x2994525854d0ffe))) (q (q (w 0x1d5c117875b0fce 0x71420687590112 0x13540e787530e26 0x1ca4173848d0dfa) (w 0x10360e7888685cf 0x216c29989510325 0xf3c44e448d845a 0x1d4c111840c89ab)) (q (w 0x10441f7898b104e 0x65c26f85030842 0x1f9e3898809112a 0x12f2419c9ad0ea9) (w 0xfcc26ec4b909ba 0x1584470c639110f 0x216a477c52f0a6a 0x217c20d40818102)))) (q (q (q (w 0x29da42fc3f9098a 0x29c1b78531039a 0x218425c84bd09a2 0x1d2a495c5ab11f2) (w 0x1aca08ec11d0796 0x292e1588951820a 0x2976160816312a1 0x9b413b86931496)) (q (w 0x81c104813f04d2 0x65c531c2970402 0x1084211883294d7 0x7410284130412) (w 0x8244d6401d802a 0x108c00c8755040a 0xfd420884150842 0x741348a4d0bf2))) (q (q (w 0x29ac0e681c7091a 0x1b543a7873d0ea6 0x73c5314413832e 0x9c400e885c891b) (w 0x99413581cd038e 0x1d3c39e82931506 0x104a00ec1970daa 0x12343a9801d045e)) (q (w 0x1ffc2bc858d112a 0x23e428d8809147e 0xaac53c401d832e 0x292c1368a5c8827) (w 0x80409f820904d2 0x1fc2419c297040e 0x235c3a581a106f6 0xbfc16885530772)))))) (q (q (q (q (q (w 0x20a43e683210902 0x1a4c41981c50522 0x13141ae84cd0fd2 0x1784111886b0996) (w 0xfe440486410fae 0x1ffc2bc848d0ea6 0x1d4428d858d11f2 0x14ba0d0c525003a)) (q (w 0x1fa6138848d8a5a 0x99413581cd038e 0x1cf40d082931506 0x23e43ff86d50e9e) (w 0x686292851b0b1a 0x1d5445d88bf1111 0x6344e8846908da 0x474298885b0bee))) (q (q (w 0x217c14b875312a2 0x88c116825d14f6 0x12c436a874f0e7a 0x6440ca818f0ea2) (w 0x108424e87548fe3 0x20a420d887308d2 0x7140fd883387f2 0x1fc420682930ea6)) (q (w 0x743a881a1031e 0x190447c88830ffe 0x149429f86231012 0x25f43f4826a8343) (w 0x2a0c36a874f0e7a 0x134c25c47e9845e 0x21762fb818107e6 0x65442e81130a61)))) (q (q (q (w 0x2a0c0e681c70fd2 0x8bc43f840d0526 0x21842c681a10eae 0x7447c851b0ffe) (w 0x1ca436a874f0e7a 0x149417386fd0e26 0x28a20d0c74d0eb2 0x11e43f4c4ab05ee)) (q (w 0x83410587550ce2 0x87c4d649518412 0x28a621084230eaa 0x104c2a984790d55) (w 0x28a62118a290eaa 0x26b2525c52509f1 0x108c51487550432 0x190452549ad8842))) (q (q (w 0x20404386fc9453 0x1cf4103820112a2 0x1c4c39486d50e9e 0xfea4a8c2e70dfa) (w 0x88c4db88270902 0xa1413284130aa6 0x10243f3826d0502 0x1c4c28d858d032e)) (q (w 0x7144d484668fcf 0xa4c135813f0ea6 0xff4117887f081a 0x1ffc2c687e70eae) (w 0x1f5c47c851b0b82 0x149c3898409032e 0x271a3f3c17d0eaa 0xabc2098a4b887a))))) (q (q (q (q (w 0x274423489b694bb 0x298e26f83ef14ba 0xffc511843b103d 0x298c26180bb0ace) (w 0x88c149859910f6 0x27743a981cf09be 0x10ee37e872905ce 0x10ec413893514c5)) (q (w 0x1d5429389dd0ea6 0x1d343f3875102fa 0x68439486fd05ce 0x91c1bf88788877) (w 0x119c1f784b9097a 0x84452f83af1352 0x28fc135813f040a 0x194c36a874f12fa))) (q (q (w 0x15e443087d70b82 0x10343a9851b0b1a 0x1ffc14981c7038a 0x21e6117852711f2) (w 0x12041a48421138d 0x297429885190c3a 0x12e425e84cd0156 0x141436a873d07de)) (q (w 0x1d4c0be87550a4e 0x106c23489808693 0x6540fd834908c2 0x7140e68879031e) (w 0x218431187530526 0x14fc20686530ffe 0x10ec3ab822f11f2 0x1c4c39487e70ea2)))) (q (q (q (w 0x5f43aa85270dfa 0x6863a682e70342 0xd26041807d0a61 0x78c526443b8302) (w 0x17e41458a290402 0x22540cb841107ea 0x78c0e382008c3b 0x113c4d6861c8fcf)) (q (w 0x187625886d50e9e 0x1d6429286d709e9 0x1d410a46d78e9a 0x10a42ad885b0afa) (w 0x9a400a86d70846 0x65c36a874f0e7a 0x1d611282230eb2 0x1d3c39e82750875))) (q (q (w 0xfec03a84298daa 0xa2c10382010c3a 0x1d642048225045a 0x65c3f386410e9a) (w 0x113c4d685ec80eb 0x4fc103443b8962 0x1d4c0e785ed920a 0x9ac52685f90876)) (q (w 0x22543f3807504ca 0x146c40485790b1a 0x1b543a787590a4a 0x154a03ac1970e9a) (w 0x10845118281050a 0x262c24083ef0822 0x130c0c589da8877 0xfec244c489104e))))))) (q (q (q (q (q (w 0x149c40488950876 0x137c4db87550652 0xb9c394807502fa 0x10240d0829b0e9a) (w 0x1d637e8713032e 0x10ee28d85790bd9 0x14bc21d81cd0a59 0x17b61358a8304e2)) (q (w 0x15e42c687e712fa 0x1cf43ac85250a36 0x187611786d50e9e 0x9f236bc5270ccd) (w 0x15740218591019a 0x81400a86d7084a 0x28ea021c245032e 0x10ec021820903fa))) (q (q (w 0x188c3f3897d04d6 0x14fc29d85790b1a 0x1d5429387d70a36 0x8bc30e84ef02fa) (w 0x1cf40cb80750eae 0x1c4c39486d50e9e 0x6843a682e70dfa 0x13d40d889508087)) (q (w 0x19041fc84c5099a 0x1bf410082231012 0x29d203ac51b0af2 0x11428c885b099a) (w 0x3364e8845b08d2 0x7f60c683490bed 0x5403a8753019a 0x81c100842904d2)))) (q (q (q (w 0x1cf4112822d0516 0x220c14d86d50e9e 0x2024320858d11f2 0x149428d85790fce) (w 0x1d4430e87570eb2 0x1bf43a681a10086 0x5617387290e26 0x1f9c00a85ed04c9)) (q (w 0x1c4c36a874f0e7a 0x16342bc81a10dfa 0x1d343ac85250a36 0x11449f40158e52) (w 0x79c3ee845913a2 0x13344bd407583c6 0x11428c84770fba 0x274422d84690636))) (q (q (w 0x14d42b0861f031a 0x1d4c03a885b0a5e 0x8b4145825d10be 0x1d3c39e8223044a) (w 0x1d4414d85050daa 0x12c40c88195031e 0x46c40f874a819b 0x11da12ec3f911ae)) (q (w 0x133430f84f50926 0xc6c02485190a66 0x14144e8845b08d2 0x43408e86b28093) (w 0x14cc4d78048823b 0x4fc05187dd00ea 0x47436a873d04ce 0x44c03a40498536))))) (q (q (w 0xa9a03ac6d50e7a 0x14ac13ec59f0212 0x1d4214c52f0aba 0x1d4c08e804904e2) (w 0x1d3c39e890504ba 0x220c3a885050daa 0x146c2c6857911f2 0x12625888090c82)) (q (w 0x73c0fd88330ea5 0x1d440668049038a 0x146c2bc88f91106 0x14fc31188090c82) (w 0x1260c88195031e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1117015867252195366),(13,46),(14,42041176119302369801570937641281970223),(19,127008760782983),(22,127558852821160),(24,55616491349509745386070151),(29,112161528619145),(31,515043509127709532471063355532),(33,123159664451670),(36,2821375057634216314878842064176477784011825191),(40,129207784038539),(42,1090000867430719627),(43,8389402656),(46,3166841942105464870330712589260270865372815366),(47,85837090770293658317168659),(54,62871706577759590912499848),(57,7674638247921580048399),(64,136123914096138966376609638433908121001990),(69,1179791),(70,1135030261869674529),(77,576524531696156754),(95,118211594518678),(100,12684796050),(103,132507057873096),(106,129207784521866),(111,138553499271369),(133,1121530463943221474),(142,9335016318900250042379),(153,391851652635893774),(160,36572035410388215885144078),(183,80273610948643),(188,15436406918),(189,94018043199622),(190,16980582641),(191,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,99515601338502),(198,194621209362531),(201,13208413748962376736809),(205,1139539913509396685),(206,10847144907794660253702),(207,10847144912192706764806),(208,123159664312380),(209,11275657350),(210,16242262243),(213,14905496164052754554914),(214,16711950555),(220,127008761233542),(232,2170465435547780508135207559380998),(234,14698479773),(235,10994736881380184383498),(236,11544125578),(239,103365905481785),(254,282281160218219465731658104847),(281,11289920813158069854226),(282,11289920815357093109778),(284,12081062034),(285,16241819827),(286,16241811602),(293,127243722429311588778786836),(299,14362542103),(316,1135039063265132746),(317,247605237042488134778759692312),(318,990389510379480791384550760467),(356,29922832695026112912244742),(357,53199119357155448965939336),(358,111834825621627466419028018),(368,12027736550504451858438),(371,16913186902),(379,132506990485680),(384,1450038),(389,12175328519691929477130),(394,1053962723422060682),(400,129207784546474),(403,435806883542358030672054009992),(409,1085496718383653069),(420,14942159963120948363279),(423,15101206673),(425,16175079633),(426,133605830893749),(437,1139543212648366305),(438,284756435538809090376894529542),(439,12470404365078758055954),(440,1139537714016346311),(441,12470512453668838203410),(494,183632065593358),(505,194620672491619),(506,194621209395299),(507,68725986951200),(509,15705358563),(510,16242229475),(511,12416606354),(517,9298276039463637147858),(518,4722848401019082522671),(521,1139528366153859158),(527,68009973136294474095747122),(531,2454431560583041301546289728946210),(532,1382782326223035348464620880922943932709552134),(533,2535600816102142132265419658395682),(534,157233317150742),(535,931039717589282765553613455432),(536,13282196222757367775272),(537,891425031574052344718489354278),(541,38687803168674654028349463),(554,17833722122377505911554070),(562,1058470171944525994),(568,133606435250377),(570,13429788191944845393964),(571,13429788193594314162220),(580,5132066197616877931741975240523980),(581,9298244509318241452204),(582,2028404385075001391856204877324298),(589,508966138500882464),(601,1094504467595583690),(603,1085496716772876433),(607,1139544861915447469),(618,16711950493),(621,511805950012342414503419297276739015213122),(622,921139219441970303187357696050),(629,9298280542513306992820),(645,139104932815063),(653,3539072),(660,14610402338907670577248),(661,14351864145614343323654),(662,14351864157160289263626),(663,14315123789751604543522),(664,14942159955973048975366),(665,15089733908562725388294),(666,15089887040847405711394),(667,3449143),(668,3481969),(669,3514655),(670,3547451),(671,3383424),(674,3416349),(675,3514653),(676,3547421),(677,15101288663),(681,963869287847886934),(682,2351232),(684,14499591230488700059682),(685,14647165183078376472610),(686,14794739135668052885538),(687,132506990542993),(688,3187043),(689,128646484713515),(691,1099011914909565142),(692,1288079525166628878),(695,1711436585998639164),(698,2482304),(700,3547439),(703,11326751249810657181730),(705,3252579),(707,16624574910307145563291670),(710,3547447),(711,129758144512172),(713,3383611),(714,2580783),(718,1139544858761240749),(721,123159329702032),(722,3252597),(723,1288077325875019790),(724,14647165200672710262850),(725,3318099),(726,103915124400182),(727,80273610948709),(728,15052993570294320398402),(729,14462706768234112671750),(731,3187019),(733,3383631),(735,3481935),(736,3514703),(738,11275657359),(739,576510785049026589),(740,1035926881885814886),(742,157233317150746),(743,2842967),(744,139104396075212),(746,3514711),(748,3383643),(749,492747810991224017340240771176099479879714),(752,3514715),(754,1089951383434608754),(756,136354475983053),(759,1080944184179867760),(761,702641815480746012),(762,1116991675178483832),(765,3383655),(766,12685041810),(767,4722803376018931580942),(771,38689795660256484878843936),(772,1008905284121591904),(774,3383659),(775,2973999),(777,1562807901146923050),(784,1053922586415644778),(786,3022976),(787,1288059731944095769),(788,70376865202232),(790,287236849347309189185243791398),(791,3449203),(792,4243192539750297124886),(794,132506990731433),(795,1855553423341944936),(797,2842752),(799,38690238458685894813351992),(800,3449209),(801,136905372803276),(802,576527279736676377),(803,157786026164253),(804,98968060395688),(806,9298244509318174744777),(807,1711436585461702716),(808,16711868620),(809,576493741612089370),(810,1396163716999209010),(811,1094503917571195084),(812,3473536),(813,70370489188366),(814,16711778457),(815,1612413468148555814),(819,13577380161131920498736),(820,3948013076934067175438),(836,684627416971264024),(852,576491542320398361),(853,1139544312226742453),(867,1540294300586926102),(868,1062978719844090060),(870,80273610948662),(872,80273610948666),(873,70375925571666),(877,981864992377716826),(879,1008886590141939808),(880,116007067541595),(881,16980582625),(883,1414163272303001629),(885,132505111470256),(886,6678442016945235722380),(888,188022327492633),(890,1135006073687965820),(891,193521630584864),(892,2974031),(895,576493741612023834),(897,3357640720776872411162),(898,1950089428668301334),(899,132506722107592),(902,1558295504352665629),(977,1008885488952279089),(978,1288077324331458574),(979,1712332),(980,1400645875545718798),(981,2941231),(982,9150621011627119288416),(983,1288079525166710806),(984,123151745507355),(985,136354475942040),(986,1094503917638443206),(987,14430077081),(988,74962367014719950362837190),(989,126458467762203),(990,157233317101590),(991,508960087361191958),(992,15089733922307694616582),(993,282280555275775397087943393298),(994,70375254392864),(995,3481959),(996,4722884455657577693222),(997,3088512),(998,1094503917571096746),(999,1712331),(1000,3547423),(1001,238046415110158),(1002,11142297321521979711530),(1003,3506304),(1004,2482463),(1005,1288079525166710798),(1006,11142315338119512449038),(1007,282280554095039643588122443794),(1008,9298276039463032791218),(1009,8590729245),(1010,166578159304718),(1011,11142108172536586280998),(1012,132506990280849),(1013,14020102025498287628317),(1014,1139547611231568050),(1015,103914385932346),(1016,18883741308572117479571697325325464887654850427760178461270055),(1017,3514721),(1018,2744448),(1019,2951812344557387202574),(1020,1292603468309725216),(1021,190773858148384),(1022,1712328),(1023,3416379),(1024,2580767),(1025,70370891874326),(1026,70374851756058),(1027,14942272563556993163270),(1028,3440768),(1029,16980385992),(1030,3481903),(1031,1414228693312036890),(1032,1544765462205054998),(1033,1292563883072208918),(1034,3449175),(1035,1139547610761625781),(1036,391851652635901974),(1037,2547999),(1038,576487143736918030),(1039,16980336840),(1040,2066283061724913541134),(1041,3416445),(1042,18136064257745605194104854),(1043,1139547611231699122),(1044,1094504467595583658),(1045,2892111),(1046,139104395993297),(1047,3416411),(1048,157785287868430),(1050,136354475286653),(1051,136355549806721),(1052,1139543210634641553),(1053,136354475286582),(1054,1135039057694302232),(1055,1117019166458519654),(1056,1771099121151471960078),(1057,1085494518957547689),(1058,9150670557827942449320),(1059,126454307012635),(1060,70370891841550),(1061,16174882992),(1062,129206173802669),(1063,94905289007684416478355482),(1064,136351858401432),(1065,132502963200105),(1066,1035947767102824487),(1067,11179190810219624415279),(1068,1400645325454360590),(1069,16616688732438838669006218255830958086),(1070,549957784193497929607120731413282958934050),(1071,7626787720865035874071287012728888),(1072,3416435),(1073,11142315338119445266446),(1074,13651153631026661179442),(1075,34758794281953104350093326),(1076,136347495784491),(1077,1139544311555596466),(1078,13208332681418425950255),(1079,3121467),(1080,13872528070709923864632),(1081,1139543212648317098),(1082,1666466560019808306),(1083,18136064262251954405949466),(1085,3481963),(1086,2974011),(1087,11585073225236054728730),(1088,13355929156954310008879),(1089,3416427),(1090,284758853980834193189330411567),(1091,61816607172050968150277726847409487922),(1092,1085497268072218825),(1093,1663176),(1094,7674750854956036792460),(1095,1396207697464320022),(1096,37783101309035418944249882),(1097,1094495120404332698),(1098,3449191),(1099,15101288648),(1100,9150670557827942711496),(1101,15101255884),(1102,16711950540),(1103,136353804820632),(1104,136905573728361),(1105,14362927238),(1106,16980451553),(1107,118211594494102),(1108,98967925956662),(1109,9150670557278186635437),(1110,1094502817254269082),(1111,2842911),(1112,1032515441575166157706720935962),(1113,70376865300536),(1114,68727597850680),(1115,8590729248),(1116,190222692999194),(1117,16980181149),(1118,2028466291749516060052333485178886),(1119,127007620407462),(1120,1099011915513651410),(1121,1292566082363932698),(1122,2066283061724913516558),(1123,138554371817644),(1124,15101132957),(1125,896342341883292443312474710090),(1126,1121528813870252208),(1127,98967590600758),(1128,1630361895557619754),(1129,190221619118139),(1130,76171292834334579537576138),(1131,127008761258150),(1132,15101165721),(1133,132502963167313),(1134,190222692999197),(1135,1135039612953886928),(1136,67798133153083089578344858618671038514),(1137,1288061931168702486),(1138,702645114417455128),(1139,28455182449),(1140,9298280541963685331113),(1141,1292563883072307222),(1142,1657386792527921249),(1143,4125806661722910743014263376384913609589063714),(1144,1585337444088750112),(1145,1094504467595583706),(1146,70374583222294),(1147,576510784042172438),(1148,3408000),(1149,68727597850684),(1150,70377133736044),(1151,101716369547318),(1152,70374583222327),(1153,1121528814205984976),(1154,576493191252230170),(1155,576491542320398358),(1156,576529479028400157),(1157,11326598117525976858630),(1158,157232310435857),(1159,1950088878576943126),(1160,1950089428668399638),(1161,66528239034471),(1162,1941704),(1163,1288077325875019802),(1164,1288079523354746894),(1165,8590729296),(1166,9298276039463032750258),(1167,1044962122311319752),(1168,1414180314733232170),(1169,1085470876638642321),(1170,129758143275051),(1171,15100780697),(1172,118211594018951),(1173,36995687607346961306974541890120417255659078344710),(1174,139104396075209),(1175,76473708761179823231574216),(1176,1135043461848514770),(1177,9298244509318241714380),(1178,2973824),(1179,2028456387322249135360833805762570),(1180,98416425255046),(1181,13208386729564038815782),(1182,133597307232307),(1184,134156726722611),(1185,133605831098514),(1186,209),(1187,576527280541982745),(1188,1094498968963571890),(1189,1134986279256858705),(1190,1094498968963571858),(1191,190221619183645),(1193,132506990542953),(1194,986406529988247702),(1195,1053965464549842987),(1196,18136064235225958058344462),(1197,9150666051479267508390),(1198,32644945066125572801159182),(1199,32644945066119525420056590),(1200,127007083511974),(1201,13466573562360965169186),(1202,130307162063004),(1203,576529479901274220),(1204,9335151502766045102236),(1205,1085496717980950733),(1206,648580472641036335),(1207,132506722107537),(1208,1878064824006098994),(1209,851274898848587915),(1210,576487143736950822),(1211,132506990543049),(1212,100957481266341228285886534),(1214,11437499272096421175334),(1215,13060772240176380764199),(1217,136355549880550),(1218,1035951066040360999),(1219,11585118260682304167978),(1220,9298244510967508893868),(1221,1139547611231772898),(1222,70371898556438),(1223,1008885488952279121),(1224,188022327492663),(1225,463918592522657806),(1226,62871706577752443885592712),(1227,131951865233435),(1228,1085496717980573866),(1229,3209985700644520198158),(1230,1504264404458881038),(1231,1089970077414260850),(1232,98967590600762),(1233,1094503917571063974),(1234,1094503917638443174),(1235,127008760971335),(1237,132506722246832),(1239,224308023312483),(1240,2535600817310809674953263623241762),(1241,1504261105521393678),(1242,85768014348315),(1243,1139547611231781052),(1244,1035891143395270710),(1245,9335151511563211866284),(1246,138553096478876),(1247,103365435777184),(1248,1121528814205984944),(1249,1896078671618916402),(1250,767614100285683728870908674075),(1252,70375925571610),(1253,132505178570897),(1254,1121530463943221479),(1255,136355549880488),(1256,13355929156955920621615),(1257,136904298905623),(1258,1508732266602610702),(1259,12081062027),(1260,1044962122311016615),(1262,1139547611231772903),(1263,127008761233547),(1264,138555109933185),(1265,1612345848116207654),(1266,1135035757280059467),(1267,4722911450863841484822),(1268,15101141145),(1269,9298240006267967209642),(1270,925793),(1271,6530854551357049905206),(1272,76473708765689468830515373),(1273,132503232192566),(1274,15101255837),(1275,124806650757288),(1276,1116961434917298230),(1277,16711950413),(1278,9298240006267967250602),(1279,73448811159008440851333146),(1280,9298280542513239851177),(1281,11437499272096421175318),(1282,70373710807054),(1283,810742502202212376),(1284,1053941280395296874),(1285,810742502403670154),(1286,117657945194519),(1287,132506990739641),(1288,123154966257689),(1289,1139543210634838192),(1290,139104395788464),(1291,3039519),(1292,119857236893723),(1293,10552519480646496944142),(1294,1121528813870399656),(1295,1053928081825685531),(1296,4746623636261940145002764738756622),(1297,1139547611231748280),(1298,184174707867680),(1299,1008926170479853643),(1301,27505239328232134907527182),(1302,54408008319304680359378960),(1303,31131869213123432084062222),(1304,569498362565343814608765706272),(1305,27505239328232134907527185),(1306,4722830383871055749162),(1307,1094495120403939478),(1308,1396163716999208998),(1310,1288061932712206361),(1312,21270183481367067735327128900281384994),(1313,109412398870107956040917039),(1314,1504258906229702670),(1315,1288055334098911249),(1316,10551947470166701637649),(1317,9187577554025263235241),(1318,123617129618052973334986786),(1319,108203325476538538166509615),(1320,1914089222441812010),(1321,14351864159359312551942),(1322,1121530463808970936),(1323,70376328273952),(1324,563012083009732650),(1325,1085497267669303441),(1328,8966135553199758000274),(1329,492770909187807293051647513219397157609519),(1330,1013427569674379291),(1331,173174826385422),(1332,2213875024314650247182),(1334,9335137998015349260457),(1335,117661100073106),(1336,157787099979805),(1337,38687876996188294187540502),(1341,2028404386284037923464322595741730),(1343,16174940336),(1345,11437526291494759424041),(1346,20106601840632532152688240744504418314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2207314,get4 s2207314 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2207314 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c42e81170a61 0x1cf409f80a30406 0x23e443086d50e9e 0x8bc482851b0af2) (w 0x22410140758a4a 0xdba12ec1e3019b 0x12f4088810909a2 0x167c1f982a70972)) (q (w 0x29342ae85ab0bf2 0x29cc4f3825d10ba 0x1b543a7844f00ea 0x15e447c88610a0a) (w 0x149411789050a36 0x14bc12488b280eb 0x28c3ee852b03c6 0x1d3c39e8a03027e))) (q (q (w 0x146c2c685790daa 0x235c45d40a38a4a 0x10a415086b304bb 0x69408e80a304e2) (w 0x1cf448280750ea6 0x1d4428286d50e9e 0x1d63ab822f0a4a 0x12ec2fc84d30a69)) (q (w 0x217449580a707e6 0x14c40a488f910c2 0x71c14781ff10ba 0x8bc03a81cf039a) (w 0x6540c880490eae 0x14ec4308015031e 0x1d6429287d711f2 0x1ca436a874f0e7a)))) (q (q (q (w 0x1d3417386fd0e26 0x1d4a00ac0430342 0x1d5c4ee882714c6 0x1d63898223045e) (w 0x1d4c1948a630911 0x1ca44ee84df136e 0x5f40d0829b0dfa 0x10c3a8801505ce)) (q (w 0x10a62fc88e08147 0x14d40d781b30ccd 0x91421d81cf0852 0x1d3c3f3826504d6) (w 0x15e447c88610daa 0x14fc311851b0b1a 0x5a416044298a4e 0x84c3388257050e))) (q (q (w 0x10ee09f82030412 0x122636a873d0f81 0x127c24e82ed0861 0xb22176c1e303ce) (w 0x474176855d04fa 0x1224305863909ba 0x241421d8a73048a 0x141438986d50e9e)) (q (w 0x5f43aa84ef0536 0x188c28d857910c2 0x23e444180750a7e 0x29c501411d8ea2) (w 0xfcc2fc8533048a 0x23bc12484b90976 0x4740e781cd038e 0x1d5c21481950322))))) (q (q (q (q (w 0x21842c680750146 0x1cf447c851b1106 0x1c4c39486d50e9e 0x13bc3a881a10a0a) (w 0x1d5429386fd0086 0x1d34173801502fa 0x10e23c84aa802b 0x15c43ff8a65052d)) (q (w 0xa5c09f826880eb 0x23e428d87ff0b1a 0x29e41680428147 0x83410880870101) (w 0x80410480a70eaa 0x1d3c39e8075040e 0x1f2c42f40818daa 0x1d5c0c781970ea2))) (q (q (w 0x26fc0b58256810f 0x131424085150aa6 0xfe442f882910d6 0x1634320875104d2) (w 0x1d5c28d8809003a 0x154a00ec713010e 0x86410f84130d56 0x72053c479014e)) (q (w 0x1d4c0438081038a 0x76389822f0446 0x73c03a80a3040d 0x220c32087f08103) (w 0x1d5c47c88090ffe 0x740408197045e 0x224103401d8e26 0x1d60e780750103)))) (q (q (q (w 0x21e532808914d1 0x1d4c0e7807504c6 0x742918755014e 0x76389822f0eae) (w 0x1d628d85790101 0x1d4024c1970091 0x8bc00e828b0eae 0x27a440540758e26)) (q (w 0xd242d082a68103 0x14ec3f382070c4e 0x9a42c4858b101a 0x1b5439e869304ae) (w 0x28e04085050e26 0x10dc08ec2f10839 0x63c0cb87511016 0x1d429187550146))) (q (q (w 0x1d6400e828d0516 0x76389822d044a 0x1d613b80810d25 0x1bf43898729003a) (w 0x763ac801505ce 0x14dc133808104ad 0x28e38982930b2e 0x29c3aa8523083d)) (q (w 0x28e05181cf0ea6 0x21c0448261040d 0x73c1498599101a 0x148c3aa80a70ea6) (w 0x21e38980a3083e 0x992051c58d0a35 0x28c04387130092 0x299412b84548093)))))) (q (q (q (q (q (w 0x2043a981cf0e26 0x1242918755014e 0x1bf4389872900ea 0x743ac801505ce) (w 0x14c40cb885c8093 0x7340e38a8304ca 0x163406e80d9039e 0x146c483890510c2)) (q (w 0x69420d407591f2 0x28e5368439010f 0xb0413f89f10aa5 0x28e0b580a30826) (w 0x7340e3823f0919 0x87c10c82030aa6 0x29e04480a30412 0x14dc3a8826704ae))) (q (q (w 0x63c0cb8191101a 0x21fc43b85990b2e 0x299403a85230eaa 0x1d3c36a87130eae) (w 0x21d20d0c7590e7a 0x11e4439851907de 0xa640e281cf0ea6 0x1d4213ec7ff10c2)) (q (w 0x63c0cb8257014e 0x1614541826504ce 0x68414d827d0ae2 0x299403a85230eaa) (w 0x1c4c36a874f0e7a 0x1d637e87570eb2 0x196c0e681c70919 0x1b543a7873d120a)))) (q (q (q (w 0x71c16440a78112 0x18bc10384b9039a 0x165c06e80d9101a 0x68614a88250b32) (w 0x9f410485710409 0x6860d0829b0582 0x28c2a682b704f9 0x65c13087510292)) (q (w 0x13c43aa81a1031e 0x299404480a70a46 0x9d4138826d0eae 0x1d6413b869302d6) (w 0x1ca400e804900ea 0x5417386fd0e26 0x5437182e6803b 0x8bc3294015803a))) (q (q (w 0x1263ec8202803b 0x1c0a03ac11b1161 0x203c03a40a3860a 0xc1446940758236) (w 0x7a40fa8462814f 0x12b424386428343 0xd444e541f58956 0xa4a173c1f504fb)) (q (w 0xbe445d42ed839e 0x1ec19a44139446 0x10a64b18476883f 0xd5e21b83570959) (w 0x1f6a16bc2d7081d 0x1114168440f8112 0x10ee18288808863 0x73c3ee8595052d))))) (q (q (q (q (w 0x11564c484a8888b 0x1072244c90b0469 0x1f64103448d85a6 0xb1c1c444bb828e) (w 0x2a424442c78586 0x23ac48b448982ea 0xb6443644d381c2 0x7e40f889c089bb)) (q (w 0x13d617e803c89e3 0x154e1a283430cf9 0xea22c8c51f0ee5 0x10b22cac50305f2) (w 0x3450545ab81a6 0x128631284a08bdb 0x1e4a30ec1971039 0x19fa30fc79908f2))) (q (q (w 0xd0c303462580f6 0x1afc08387648c0f 0x190653889188c73 0x2912321c7d11231) (w 0x194a333c19713aa 0x100c27946718446 0x38438a4693880e 0xdc04b46d58e96)) (q (w 0x240078a2c8daf 0x1c4e12986488dfb 0x1ca600280070245 0x1e4a3a6c11b0e21) (w 0x2164135474f90d2 0x1d4e51387708ea3 0xf823acc0370201 0xdb41da47e78682)))) (q (q (q (w 0x65c4f147f1876e 0x2400785f2901f 0x3c2f745f3801a 0x12f22f7c00d0012) (w 0x122a40ec22f06ce 0xb42419c4a903f2 0xcec04e48598642 0x217e270850290bb)) (q (w 0x234a434c1cf1241 0xed2309c1cf0c26 0x21b61b386c70272 0x6f40f4c1e90bd9) (w 0x21d60a886ae90e7 0x178a43bc1971275 0x23740a886438c86 0x1e3c0be879290f3))) (q (q (w 0x3c53048818f2a 0x54450d48e18c92 0x242e39586b50112 0x27da490c21913ed) (w 0x2462495c2af0556 0x55c331493f8ff2 0xaac4dd495182a2 0x68c4ad49638316)) (q (w 0x2606082884e92f7 0x262639c87a10d86 0x26a629385210f35 0x26b639a81cf0f1d) (w 0x1cd24acc1cf12b1 0x53c35b496d92da 0x19b40828662938f 0x1b6a4e5c9970426))))))) (q (q (q (q (q (q (w 0x2756007800d0012 0x276e0aa81510d09 0x1d924f1c4790c69 0x1ce24f3c735081e) (w 0x12ca4f8c7690236 0x17ba505c7cd03de 0x1982514c2170442 0x1afa516c15702aa)) (q (w 0xb0251dc69f02b6 0x267a51fc165042e 0xaa44ea4a4d8552 0x19244134a5d855a) (w 0x298623c858e94bf 0x28fa224c3990891 0x46c3b54a3f855a 0x46c3364a638e76))) (q (q (w 0x51c0a180770ce6 0x25ce156897294cb 0x19fa4c4c9890f25 0x22d43cb4a6b868a) (w 0x73c3ca4a6d8f36 0x29b43cc4a718e76 0x16762ce89ba94db 0x18a225fc2af097d)) (q (w 0x13a425f4a738846 0x29d621c848a89d3 0x228a53bc187043e 0xb02015c02b071a) (w 0x1caa1c6c16312e6 0x29e635788a3820e 0x80a47ec46b11f9 0x1ec34047e58fca)))) (q (q (q (w 0x6ae0b881aa94fb 0x13a2514c21d1451 0x62450044e98316 0x1f9e29287e69403) (w 0x29ea4d8c1771361 0x10142144a7b82ea 0x216e0ba885a8853 0x17226dc69309b5)) (q (w 0x1494478405d82b2 0x143e290850e91e3 0x181a4d8c4071361 0x86c17346078a4e) (w 0xb9e0a8893e8437 0xcd203ac52100e9 0x7bc2f6493f868a 0x19b403d893e83df))) (q (q (w 0x145628a84c48bdb 0x238a540c46b0ee1 0x4443624a8381a6 0x19cc0a98694950f) (w 0x2a2e0a986629513 0x1b1403b814f1231 0x1b1248cc6830ed6 0x53435f4a8d829a)) (q (w 0x2a461548608951f 0x2a2a549c2a90581 0x2912472c8e5029a 0xb1c39e4a8b868e) (w 0xfe446803e858f 0x19d239ec1f913d5 0x1a7a446c951138e 0x1e8c3b94951951e))))) (q (q (q (q (w 0x2a560a686b6938f 0x2a5e3c382130cf1 0x1c3254cc1111171 0x164c2ec82951282) (w 0x1b9e15286e69537 0x2a76350814d0d81 0x1b0439b89810f21 0x1594000819e9303)) (q (w 0x60ba85590fbe 0x4200840513a1 0x81c0f182430352 0x73c3ee8869052e) (w 0x15443ff8883101a 0x21a2000c11b0a9a 0x238c35d419f8446 0x224000840e8ab3))) (q (q (w 0x1f7e10e82c08003 0x40254fc9fd0581 0x4da550c0c502c2 0x24bc168416182c2) (w 0x2dc05c84ca925f 0xedc18c84268173 0x20bc26c84d707c2 0x23e445986290bce)) (q (w 0x244430b43198a7e 0x135e0cb801a884f 0x14aa314c58d111d 0x1c42084c109021a) (w 0x43638e86ad109e 0x10d420d81b511d1 0x14743cd488f943a 0x22e43b548b38a46)))) (q (q (q (w 0x2a1c3b549118f2a 0x147428f8798943b 0x2a8e08d83b4950f 0x28aa552c7af115e) (w 0x82450489d5039e 0x284434b4a2b843e 0xa943814a2d945a 0x19143564aa78222)) (q (w 0x2a9a554c6c30d0a 0x191438a4aab860a 0x2aa455587690d2a 0x1da455586c28c8b) (w 0x2422322c6450a3a 0x2a1c3b286b508d6 0x22e4147864e9213 0x21ec2f0864b08b2))) (q (q (w 0x147c47387d70a7e 0x29c3b24aab88d6 0x19c633889fe814f 0x27fe479832907b5) (w 0x23e2556c1110ce1 0x20bc55386c30a3a 0x46c18288b9039e 0xa9428e8670954f)) (q (w 0x46c55386bd0f26 0x116c49e83b2954f 0x164c18281cf05da 0x28d21d9c60d0bb2) (w 0x1a0a2c9c1c50412 0x22e220fc94b083e 0x46c338460d915e 0x65c2ba82068ce3)))))) (q (q (q (q (q (w 0x24f608d89c88aeb 0x28d6479832907a9 0x20bc3ed832f11a5 0x146c47c83f70fa2) (w 0x1bae19186ea87ef 0x46c4e4c9c90ee1 0xf521fbc3f7155f 0x19ec558c2210dd6)) (q (w 0x46c47c882f1172 0x46c1fb89c902ae 0xc8c194889887ef 0x2ace207801a9393) (w 0x1dc445c85e30fa2 0x8843754ab58236 0xd140ab87c4956f 0x2aae1828aaa9573))) (q (q (w 0x29a556c2a51559 0x26b405140a79556 0x1ffc03a40a38f1e 0x14f40cf84c49557) (w 0x22e430985e307de 0x1efa0cfc11b060a 0x6a309c15501a2 0x2aee0a487bf8112)) (q (w 0x1e8255ec63b0e19 0x2a9c00d4abf9166 0x191421088de954f 0x2a9c3b181cf1212) (w 0xe5c1ca83eb13fe 0x226435f46458036 0x1b0c35d8aa90846 0x226454348df955a)))) (q (q (q (w 0x22643b248df91be 0x147438a827714e6 0x237c3b486950ec2 0x27d444d86450652) (w 0xfac1ca83970726 0x237e54087728c8b 0xe7455b8a2d1569 0x2abc28f88350ee6)) (q (w 0xfda41ac3d50eba 0xfde32288350a42 0x27b441780a70f1d 0x20d41fb852111f2) (w 0x157c33940a78c8a 0x27b445b876502ae 0xf541948323014e 0x29e32288350a42))) (q (q (w 0xfde55b8a2d116d 0x23dc0a4807902bd 0x157429785570a5a 0xd7449883ef0326) (w 0x2a8c14f82a3060e 0x2254338811b11a6 0x1f5c404882f0a76 0x1dbc3bb871711f2)) (q (w 0x1d743b687410dba 0x1d920afc9e101d6 0x2a140a441938686 0xa8c183832f0632) (w 0x46c03a88d3053e 0x1ba43a287870e3e 0x1ffc4f687990efe 0xf8429d88f9105e))))) (q (q (q (q (w 0x1d9203ac7d70fe6 0x226403a830793da 0x4941d689e102be 0x1f5c29d8aba80eb) (w 0x1a5c08d871701a2 0xc660e28a3282bf 0x28b423182090036 0x1dcc55b8a7f0cea)) (q (w 0xc7c3ae815f0a3e 0x29c51a8075073a 0x37c1ea83230652 0x1a7a0afc64507b2) (w 0x155e45b89ed02aa 0xe7429083f787ee 0xca451a807502be 0xf6406f83d50646))) (q (q (w 0x1d7203ac0a70c8a 0x88448c40a7881e 0xa6c11187e10582 0x116c14b829907de) (w 0x1e5450e801b14e2 0x57c45988f882bf 0x20bc3e8853d10f6 0x244418285e30bbe)) (q (w 0x28743d0876b0f2a 0x29cc13b872482bf 0x27243c688b30f36 0x1e84352815f13fe) (w 0xe4c1f689f51136 0x57e03a8395072e 0x1e6a1f6c6e11261 0x157e51a89ed1132)))) (q (q (q (w 0x157c3b5893d0f29 0x1de406f894513c2 0x57c1ea832900ea 0x234c0aa87fa8abf) (w 0x19163b58795060a 0x6c0ae8a25083d 0x26a455b894b0d06 0x1dac3ca83050c8a)) (q (w 0x1de220fc39d0d4a 0x57418c43f787ee 0x1a0c23182090e1e 0xfdc4d48ab714fe) (w 0xca44458779128a 0x157c1ce841f0d4a 0x57c06f877907aa 0x1d7203ac0750ed6))) (q (q (w 0x2a6435b40df916e 0x289c469415d8ee2 0xcbc50d415f8ee2 0x1fcc0af83b707ce) (w 0x23e43eb882f0a76 0x204c0a143198236 0xfde31d815e865f 0x23ca20fc47905ed)) (q (w 0xb3c1eb455f92ca 0x191655e86b68c77 0x19c63b8819f0eb9 0x1da448585250aa9) (w 0xc6633883190dc3 0x67e292819f1101 0x223411086eb07ad 0x19c4370819f0632)))))))) (q (q (q (q (q (q (q (w 0xc6600d848f0a0a 0x19c4292819f0ed1 0x19c64008298833f 0x1e3a370ca191436) (w 0x1d92387c7930a46 0x196a3f0c7690a46 0x14942fa47fb8112 0x21e430448138c12)) (q (w 0x2242f989d51412 0x20d631a86eb0432 0x73c3a785250ee1 0x14943ae48b38036) (w 0x86425749098ed2 0x1e2c29187869217 0x148c1a386809233 0x138c41a83d6868f))) (q (q (w 0x3440a448358a26 0x1c5c34b811b0112 0x20d43fe8898927b 0xa5241ac63b0a26) (w 0xe4c40548998236 0x18ec2af89c89297 0x252c417815c8c77 0x864255415d91f2)) (q (w 0x10ec21481a70c12 0x177c4b4887b09c6 0x22e414d82a1053a 0xc5c19481110e06) (w 0xf5c35b88b3144e 0x25144a586dd0ee2 0x1d4282801b02ba 0x9dc38b415d891e)))) (q (q (q (w 0x57c457893c92cb 0x1214485415f8036 0x1edc1e8815e915f 0x57603a815d07a6) (w 0x5744a5883707ed 0xf4c31d415d80ea 0xfbc16b415f8ba2 0x18f444a84c309b6)) (q (w 0x14fc40484cd06fe 0x1eb418b835d1226 0x157c1eb86450ede 0x1d043bb85050962) (w 0x252c0af8773106e 0x29ca16bc07502ba 0x11c434b876f12ca 0xb5c1e988bb0f6e))) (q (q (w 0x1ddc0af88370ee6 0x57603a815d1296 0x1d400d88350631 0x1afa0afc15d07be) (w 0x22dc0a882d793da 0x57c18cc3df106e 0x25bc516415f82ba 0xeb417c87b3116e)) (q (w 0x28ac25743f787be 0x554044851309c6 0xfdc29286a3033e 0xeb43d982f9115e) (w 0x123c0ae83df0a0a 0xf4c3db80750036 0x155a0cfc15f00ea 0x67c1d6c3df106e))))) (q (q (q (q (w 0x1d40af83d30f6e 0x18ec18c415f82ba 0x57c0ae83df07ae 0x17443db83ac833f) (w 0x5740af819f07a6 0x14943f1415d80ea 0x252c35a87690eba 0x37a0afc07502ba)) (q (w 0x1da43ae852502aa 0x57c1e987b70d2a 0x37e0ae80751296 0x44438181cf0035) (w 0xe543b886b7144e 0x57e1d985e682bb 0x46c44c89410769 0x17642f8853d033f))) (q (q (w 0x44454d43198bce 0x179c0af86bd075b 0xf841a18a3a82bf 0x44405143b387ca) (w 0x57c1d985270d7e 0x57e52583fa8147 0x5740be80a30035 0x137c4b4829b073a)) (q (w 0x28e06f839500ea 0x28c3ae817d060d 0x22ec03a80df072a 0x28e06f839900ea) (w 0x15343ff882f033d 0x1adc00d814d014e 0xb5a053c4df0d2e 0x1f0c551415d875a)))) (q (q (q (w 0x17c2a680c3105e 0x1a7c4f383410252 0xf8c293877f0d7e 0x179c4ed811b07ca) (w 0x6c258815d0a86 0xe541c0817d014e 0x29e14d839d09be 0x30416e81090251)) (q (w 0x186c2db855b12f2 0x181c0f284750c32 0x16ec29c842111da 0x179c2f58a230a92) (w 0x1bdc0d382850be2 0xaac3b289d50686 0x1d840ad817d097e 0x1b643ae86950d6a))) (q (q (w 0xa6c053873f0ebe 0x157c1eb8969062e 0x1d426f83950a0a 0x28c22780df073a) (w 0x1d406f83991176 0x220c26688ca80eb 0xc1447c88fd0da6 0x29e4e4889a8147)) (q (w 0x1cac47c882f11b9 0x147403a86af0e66 0x30e03a873b0e72 0x2afa06fc643129d) (w 0xe5c3474109950e 0x41c28d87d10c4e 0x29c08486af0e22 0xf6406189ff00ea)))))) (q (q (q (q (q (w 0x29e03a872b137a 0x30e3c786390cd1 0x57633c81970cd5 0x29e1ec8395014d) (w 0x23220cfc18714e9 0x18340a242d78c9a 0x16fc55885ec85bb 0x6c16b872d0cb2)) (q (w 0x14743998305014e 0xfb2183c0750e76 0x1ce428e830707f6 0xc1e03a87330e76) (w 0x148455b87f50bd9 0xc141ca872d07aa 0x1d4399873b0036 0xc1e03a872b060e))) (q (q (w 0x28a1d6c8df0ef1 0x1cec39a87330a3e 0x1d4395830700ea 0xc1e1f780d48147) (w 0x1cd2053c9f5014d 0x65c38f43b393da 0x164c00d43d98f0e 0xc7c19486eb08c6)) (q (w 0x1c4439685210766 0xf5403a873b0e62 0x28e05180a7146a 0x29e4d485910ef1) (w 0x21e218fc94b0145 0x1ccc395801b0112 0x1d4357872d0767 0x55434743d5863e)))) (q (q (q (w 0x14943db88b707cb 0x1cb41ea83d30e72 0xf560518075063e 0xece03a83b30d5d) (w 0xecc1f6c3d30ca1 0xc7c39680a307aa 0x22417343b380ea 0x6c31d87350686)) (q (w 0x1ce4292872b07ae 0xecc03a86af0e5a 0x3c409b42e7863e 0x184c1cd868e87ab) (w 0x1c442e8801b0e6a 0xf4c18f872d0766 0x28c17380751176 0x43c060812885cf))) (q (q (w 0x186430d852b0ab6 0x10440f284750332 0x288c21086070936 0x17ec02f81a7050a) (w 0xa6c495815b0a92 0x1a3c18b85f10bce 0xe7432883e112d2 0x1cac36785050d5e)) (q (w 0xfbc26f87270e5e 0x1cd41a185270e62 0x27741f6872d02fa 0xecc22782e71316) (w 0x28c03a8711063e 0x1d64fb8a5e80bf 0x28e14a886f0add 0x14843cb817d0f3d))))) (q (q (q (q (w 0xe543ab40c18a4e 0x1e243128992821f 0x1a8411089030e16 0x22741d18a7f0652) (w 0xe8c54e410f821e 0x1b02087c10f024a 0x43e1a9810f09aa 0x624221828509d5)) (q (w 0x17541c3412982fa 0x54c2d541998c02 0xce416c869b0cf2 0x80c0e2846305fe) (w 0x174c2bc87d10b7e 0xb9e04483850bae 0x1c4218bc8110709 0x65c3a8431f9462))) (q (q (w 0x7d610c81f48767 0xf5e2b384e111c1 0xfb62a885bf0669 0xfde35d82a50e61) (w 0x1cac39986410d5d 0x14ec0cb855888eb 0x80c11185770ea2 0x118c1ae81c5098e)) (q (w 0xc7c1fd808905ce 0x129c47283d709f6 0x88410f83011206 0xb4453f83290412) (w 0x5412b88c903ea 0xe54087801b1116 0x225c1f583a3073e 0x66426e410f873e)))) (q (q (q (w 0x11143c2419985b2 0xb9e1fb88470e62 0x15343ff887f0e29 0x1dac34a8a83054a) (w 0x43c50c817d0d6a 0x6b40a5816702d6 0x50c3d789b487af 0x153c40a86c687d7)) (q (w 0x5ac1c0825707d6 0xfde087814b02ce 0xfdc0d683d70e55 0x37a1ebc395002a) (w 0x1d9435f875506ce 0x123419b40df8a3e 0x1116044833687ef 0x512229c4530405))) (q (q (w 0x1240a3448d820a 0x270224dc0770093 0x149448d44db88fa 0x40c06587fa89d7) (w 0x8744cf45398a4e 0x3c40638097147e 0x14e43cb40ef81de 0x3d41c645398442)) (q (w 0x1c2c29c8097006e 0x19fc3508063009e 0x3d613f899e812f 0x1b0229cc9450131) (w 0xa0c07a412f825e 0x84097853881eb 0x2cc04b85e50046 0xb0204bc6c10cfe))))))) (q (q (q (q (q (q (w 0x1a407a812f826a 0x150e4f687968a73 0x1b0429c85498442 0x267c10e86d68a73) (w 0x3bc09b82ad0552 0x282077c6c10a72 0xdc09a8539928a 0x3d416082a9133e)) (q (w 0x267c06386ec8aaf 0x155e2ab8093043a 0x1a415683d5147d 0x1b0404b80ef0aae) (w 0x55c0a886a10cfe 0x13aa04bc14b02aa 0x3e43ce80a10676 0xab451f8137050e))) (q (q (w 0x150a077c21700d2 0x87401b80a104fa 0x3e607780c7133e 0x40409b80371499) (w 0x3e607780f501f2 0x31c09887df133d 0x2a4c4cf43d581ea 0xf540808037012a)) (q (w 0x3be07780f501f2 0x55c0a8867f0d82 0x14e207cc0970296 0x85c0348a3f01fe) (w 0x4b43ac899e87ab 0xb02096c0f50552 0xf5407a812d0a92 0x55c0a8867f0d82)))) (q (q (q (w 0x25e07c80970296 0x25e04b81550d41 0x3d6110835914fd 0x1e2420e86290a35) (w 0xeac17882f914e6 0x1e5c291872104ee 0x2274069879d01ea 0x1dd41e7889b0eae)) (q (w 0x19fa07ac6a1012e 0x2a7435080f502a6 0x3e653d820481eb 0x29fc110814f0cfd) (w 0x1dd44f488c90d82 0x1b02096c0f5012e 0xd6433f88c9029e 0x25c3ba89e9025a))) (q (q (w 0x24942e3412d81ea 0x1fac3b386ff08d2 0x260444b8105054a 0x1cdc49383a10d82) (w 0x146c29f853d0c96 0x25c3ba879f0a3e 0x4b43cb870b01ea 0x25c3ba80f50102)) (q (w 0x3d60c4844c812f 0xcda096c1cf1209 0xd661a183e91056 0x30629280c10f39) (w 0x134a1d5c3671009 0x24ba1eac22f020a 0xb3c1a683330872 0xdae218836a8667))))) (q (q (q (q (w 0x1e603c88311219 0xfa60cb822f0c59 0x7860f381e1052d 0x9aa0f3c22f062d) (w 0xfc41f44317845e 0x11361a984a687d3 0xc7622f831d0d91 0x116a269c97111f1)) (q (w 0xe22275c17302ee 0xcc61dc81490662 0x12b2083c1070c4d 0xd4405043b98872) (w 0xa0442f454380d6 0x9601281788a93 0x155e0c584e51375 0x156640584371355))) (q (q (w 0xd9c2ee88151321 0x148c438871a8abf 0xb6447a45918e46 0x16de46887148b27) (w 0x4222ddc0890e11 0x4222e3c3d109aa 0x17761e18897073e 0x17961ca894b0211)) (q (w 0xf0c3b28639076d 0x51c196854d105e 0x4242dd8a8f0266 0x422196c5c701a6) (w 0xcb434f83b78102 0xb644798786865b 0x37c06181330f2e 0x1d9434f89510652)))) (q (q (q (w 0x1e6c2ee83a3113a 0xe042dd86bf0dc6 0x30e19684d5065a 0x1d5206fc2db070d) (w 0x30e3b985e50186 0x116a099c31b0851 0x46c39a432d926a 0x243c28d43818eca)) (q (w 0x171e3e3880e8b77 0x41a2eec22f1209 0x200437341078c8e 0x17ae1178a3d0bcb) (w 0x17b6373810514cd 0x1b022f8c3dd08c5 0x1d9c08288d703aa 0x81c2078145031e))) (q (q (w 0x15d42bc87d10f12 0x73c04480970a36 0x1e722fdc44f034a 0x147c28e8797021e) (w 0x41416e87668c03 0x1e7c1e886c10786 0x17ec06087750c02 0x6c0448721012e)) (q (w 0x17ee496880a85bb 0x1e5c291839f0f39 0x14ec3eb880b0bf6 0xf443608105028a) (w 0x1e4400d8089012e 0xf2c36042dd85ba 0x103c0a28767020a 0x1dd4060851b0fa2)))))) (q (q (q (q (q (w 0x6c044809705ba 0x3bc53583e68183 0x40c08286c102c6 0x179c3e886a1028a) (w 0x14fc28d80cb01a2 0x1c8404b8521131a 0x3043cf801b0112 0x4141e286c081df)) (q (w 0x1f4420781450ece 0x3bc3ba86010a36 0x25c04480c10f3e 0x1c204bc7370036) (w 0x13604f80a1009a 0x1eda060c0d111ed 0x1dc3f240ef859e 0x40417d82d085bb))) (q (q (w 0x103e13e808a87cf 0x2102300c0890671 0xcc04c460780ee 0x18360b480a08067) (w 0x1dca309c94514fd 0x19e22a9c553131e 0x15543ed46258936 0x1e8c51686068aab)) (q (w 0x149439646298cea 0xea2316c74f1166 0xea6466884b06a6 0x52c35f88e30e69) (w 0x18ee26f859c8c73 0x1e922f2c5e511c5 0x198c34286b300ee 0x17bc29185f48c83)))) (q (q (q (w 0x17d428e86f48c87 0x283424686408c8b 0x14943404647828e 0x41416e46638cea) (w 0x10c621889aa85bb 0xb02334c0d10859 0x130a33fc21d0506 0x5a433f46a189be)) (q (w 0x1b0616789c88cff 0x1902364c51f11f9 0x148c539464191ca 0xd6629383588da7) (w 0x295a36bc51d12cd 0x9fc00446ed8a4e 0x22402447098506 0x1c863df85a68e17))) (q (q (w 0xba393c329136d 0x183c103402f8116 0xd1c061473788b2 0x1b0c0828738868f) (w 0x19f239fc9970a46 0x12aa3aac6810a46 0x14743b54487890e 0x147434047578ed2)) (q (w 0x147439d47678d06 0x147436147758e72 0x1e263ab8111143a 0x19cc3b28a8b0ec1) (w 0x148c35f474b8e96 0x286445147918d86 0x1cd429187388f2f 0x1b1428f86be8f3b))))) (q (q (q (q (w 0x276c54a86968f3f 0x12ac43984a68f4b 0x1ebe190847b063a 0x1ece34a80d10e29) (w 0x1a5c3bb82770d51 0x1f0e53189108d53 0x286a354c6a90e2d 0x1da23edca191186)) (q (w 0x275c0ec47df84ee 0x1f8e4f2876a83b3 0x1d4e3f185210ea5 0x120c13e82ef06b5) (w 0x1732177c4a9095a 0xcd21adc7d70a76 0x38c55046f98df2 0x117c0f784668fc7))) (q (q (w 0x1fae070871a83df 0x1c1a3fac88b0341 0xd0c39a4707928a 0x2046270810a8ff7) (w 0xe141c182d90fd5 0xe861d088968707 0x18fa3f5c4350e0d 0x12b4255842108d2)) (q (w 0x20ae02f83fc8c7f 0x199a2c8c26d0b21 0x2a92333c07b0426 0x286453c483186ce) (w 0x87401d804c906b 0x1360e786fe8077 0x1e623a6c74d0e29 0xf5c3cf484b8426)))) (q (q (q (w 0x21be13b86ac90bf 0xd9c36385cf0e19 0x21c6449805e8b9f 0x2332437c86f0d09) (w 0x1eba192c9c1064a 0x29dc49047af92d6 0x21e64dc871c90e7 0x174244cc1cf0fa9)) (q (w 0x15b40eb45d1878e 0x228e21188768adb 0x22ce3298a7b0dfd 0x137c32e889d0b29) (w 0x13d60e084f49197 0x157e1b3855f1545 0x19f2466c47105a1 0x17541c248dd80ee))) (q (q (w 0x1494290888091bf 0xc8c19484ae91c3 0x106c0df895a91db 0xf8424886d691eb) (w 0x14fc31b853f0bce 0x1b0c26785230d6e 0x1acc1e087b68923 0x26c1b183610d6a)) (q (w 0x10ac29a85f907e6 0x23ec36b824508e6 0x148c35886a70d72 0x6cc43784cf0d92) (w 0x244c29184f709e6 0x124429187cb099e 0x1cf4230409b8d86 0x1f743ea81fc86c3))))))))) (q (q (q (q (q (q (q (q (w 0x15d40c641fd839e 0x14bc0c085610692 0x290c0fe820d0422 0xd9c0f341fd839e) (w 0x71446b885883cf 0xc943284363831e 0x10741b8805e8857 0xab40074371894a)) (q (w 0x2d41c844918552 0x105e26184c7082e 0x34424d44f789f6 0x189c13b88ea8c6f) (w 0x53c52346b381a2 0x1cf610f84308daf 0x154440680f905b9 0xdfc1b940f9891a))) (q (q (w 0x1f2e0e2804886e7 0x17fe1df82ff0bfd 0x17fc08187f90289 0x1fe620f87fc8bff) (w 0x36e1b480db0661 0x1072021c7f90085 0x12f20dac1bd036a 0x14ac2d4822b06ca)) (q (w 0x11dc21486190c36 0x640f281b10926 0x81c4ba82eb008a 0x1f1c28d85791276) (w 0xc6c47c88610cb2 0x23ea00cc3f1065a 0x1a1404b8045854a 0x1a8c1c988c900be)))) (q (q (q (w 0x1a942a5868f072a 0x11a421d422b9296 0xc6e4d1809685d7 0xa6c43d82eb0a31) (w 0xc1445c87030bbe 0xcf41f042eb839e 0xd960e78a408663 0xc4402d81c51481)) (q (w 0x1a4434c83650d3a 0x270c40443118d0e 0x1a74188805107de 0xf2c352852106ca) (w 0x255404b835d045e 0x18c09080e7146e 0x1a4434380050016 0x1a3c345868d0d32))) (q (q (w 0xfbc232865080a3 0xd7443284bd0d46 0x2172188c08f1252 0xbfc09b8335056e) (w 0xddc4aa83bf015a 0x843e78098815b 0xb42010c955077e 0x35423287cf0066)) (q (w 0x841ae84bd07de 0xc4404480ad0d12 0x25c346868f045e 0x1a8a010c68b0d4a) (w 0xd7443282d10732 0x1a3c346822f0d4a 0x26744b7869e8067 0x7543e782f9015b))))) (q (q (q (q (w 0x22401983bf05fe 0x144010806b0d16 0x202431787d70b82 0x25c1178a41038a) (w 0x1a44347868b0d32 0x1a3435285210d0e 0xce45381d48043 0x1a2c044865b0196)) (q (w 0xef418384bc8623 0x84081831106ba 0x25c11788090c5e 0x1484028868f0d1a) (w 0xa442ba40218d4a 0x32c044826b0cb6 0x65c20a82d30722 0x25341f783f90d36))) (q (q (w 0xdd4347868d000e 0x19643e3851b0b1a 0xbd404480ac860f 0x224c45681d505fe) (w 0x17041838689023e 0x8435285210fae 0x752010c0510d16 0x8b40fe405186ae)) (q (w 0x15e443d822f044a 0x2b628d865906ca 0x1a7a08fc3c90ca1 0x24cc290869d015a) (w 0xbd417c86a50042 0x1a1c0ea83c90796 0x1a2c34686990d22 0x252404b40218d1e)))) (q (q (q (w 0x1a8c0be869e83fb 0x28b2183c5250a4e 0x52c34b87a50042 0x148418386a48043) (w 0xc46122852e860f 0x18a21abcaab012d 0xdde00d8527130a 0x237438f83d90ea1)) (q (w 0x1c5a1bbc01b06ee 0x1a5a1dec71f0a4e 0x55c3bb4307860e 0xa0412d44158d02) (w 0x1d94293875c88ef 0x177e24d86748b53 0x1c5c33a86670ee5 0x18662a987010ede))) (q (q (w 0x5f44d6852712ad 0x37a30dc01b0c5a 0xa440a4854f102a 0x6c041801501c2) (w 0x4141e886bc81bf 0x37c13546298292 0x654314854f0a6e 0x73c00a80e10106)) (q (w 0x81206fc61b0036 0x14dc0c88a39035e 0x18b62a8880d0a9e 0xa9a333c3c30c35) (w 0x14c42cf83690e1a 0xa5412281810aba 0x195433387630236 0x71c0b9850510b6)))))) (q (q (q (q (q (w 0x73c3a1877d039a 0x153441787ff0036 0x18b21b4c54f0a6e 0xda600d83690112) (w 0x1dc22aec52711c1 0x522cfc55d0746 0xa941ca882501ae 0x65c26a86bd0222)) (q (w 0x1d8c447869d0f0a 0x8bc0d681a50b3e 0x5f408788810962 0x15743b8871d09de) (w 0x206c314459f8f1e 0x1c7404480d11406 0x79a314c55d0ee2 0x1dc44a5801501ae))) (q (q (w 0x79e38e82770aba 0x18a638e82770c51 0x46c06f83690291 0x35c00a871d0112) (w 0x252c1e180150ec6 0x37e2ae87710e3a 0x29c406f80810d39 0x1ccc2cf874f0a3a)) (q (w 0x1c3a06fc55d0ee2 0x147c3ca848f0dc6 0x37e2ae877101be 0x73c04083a30ee9) (w 0x1484538436981be 0x37c0e7861b0e5a 0x41c1b380148c37 0x1cac26a86af072a)))) (q (q (q (w 0x147c39a81ad021e 0x1a3c2b18a710eea 0x37c0e7861b06d2 0x199e0a686ae820f) (w 0x2241e183d108ea 0x73c30d83690d1e 0x19f206fc10701be 0x1c7a083c6830a3e)) (q (w 0x1bd21b4c7250a3e 0x1e0a30dc6090a42 0x28ba344c77f0a3e 0x1dc3cd878d0426) (w 0x1c7c29187228d17 0x1dbc290878c8e07 0x1a9428e86a28e87 0x1d964f0816b0e9f))) (q (q (w 0x1df634185210ce9 0x21da2aec55d0ee1 0x1c923c2c7d50f56 0x1e123d5c7170a42) (w 0x3843d547f99142 0xe7406883069037 0x14dc135881b002a 0x1eac3ea81970ae6)) (q (w 0xa041298a550e86 0x82411189e10c36 0xc1a42cc219043e 0x146424180d107ce) (w 0x32c0be883b057a 0x37c42c825104a6 0x2206070883a90bb 0x5f4409824d10b9))))) (q (q (q (q (w 0x87c10c80df10b2 0x1a0420a849a90bb 0x29ba340c17d01be 0x28b40d283e7046e) (w 0x120c2ef841b083a 0x93415e8519094a 0x20fc0c7825104a6 0x20ec1118587032e)) (q (w 0x204c42e86810a4a 0x216410f821902fa 0x946104822101be 0x14642528371010d) (w 0x63c0cb883f04a2 0x204c129885d0b0e 0x37c42c817d1076 0x86410f82090446))) (q (q (w 0x239420e8624810f 0x65c40588d905e2 0xf441e68587031e 0x252c46c825684a3) (w 0x94c28c84a504a2 0x37c1808649079a 0x88410f82090446 0x1f52128c0870432)) (q (w 0x191444785c910ae 0x9b412689f313ee 0x87c104822301be 0x147439143718432) (w 0x208434245df8e4a 0xf14472898910de 0x41408d87570742 0x80c2b887ff0532)))) (q (q (q (w 0x37c3b3877500ee 0x574472849a8c4b 0xe7c12b85871192 0x189452a83a3072a) (w 0x1c4c12883710602 0x87c1108219010e 0x21e104822301be 0x1a92128c4d50f3d)) (q (w 0x1e7c0a689510a3e 0xe8c12b870b06e3 0x29c10484d5072a 0x161e04380df0212) (w 0x5b43c882dd0ea9 0xb72312c14b02ce 0x8744ad42dd829e 0x1b5c0c789190eaa))) (q (q (w 0x203429d82010faa 0x1cfc14c85990b36 0x20dc3ce83d10f22 0x94c11d863b0982) (w 0x21c2c383010b3a 0x21e11180df0412 0x63c0cb88f51231 0xa642cb853704ca)) (q (w 0xb041e8826d0e7e 0x1e622c3c7030f3a 0x84c03b869f0282 0x5b4312873f0eaa) (w 0x161c0a5816b02ce 0x1c4a0a0c79d0e06 0x12ac24284830862 0x88c260814106a6))))))) (q (q (q (q (q (q (w 0x115c43e88688b0f 0x15643ce870f0fc2 0x14641f783fb08d2 0x2ec2c383c30986) (w 0x88c06f823b0472 0x1b8423a4587810e 0xf0c1e8814b0112 0x37c2c3824d0582)) (q (w 0x227223ac0870446 0x155c11d85878e4e 0x109a23ac47502fa 0x9b4143845704ae) (w 0x2fc26188cb07de 0x26dc05a80bb08d2 0x8ec11c84df0e4e 0x88c41b83bd0aae))) (q (q (w 0xb3c50940bf8aba 0x2fc0438612884f 0x177a05fc47501be 0x1d9c3b280771042) (w 0x29a23ac16d0296 0x167604380bf0c26 0x223c52a84c10349 0x1a0605d89308c77)) (q (w 0x1e6a370c35314fd 0x124109896d0bda 0x34411582568bdb 0x217c08385ed0e17) (w 0x52c0b5816702da 0xdc23b2c3690212 0xe5400a899b09aa 0x1d94160826d050e)))) (q (q (q (w 0x224370810906d2 0x37c04380bf0b3a 0x53c2f640878446 0xe8c01f40bf820e) (w 0x1dc05f403f869e 0x61c0fb803f020e 0x38426a879f0566 0x4241b48395002a)) (q (w 0xf3401d403f8572 0x53c3ed403b869e 0x1b8c3aa87910f3a 0x1924044803b062a) (w 0x2ec01f82b1055e 0xae42fe800b016e 0x93c14d822301be 0x147c3c3403f810e))) (q (q (w 0xadc01f41f78f1a 0x12c411d403f810e 0xfc043824f021e 0x52c0b58646862b) (w 0x23644728646869f 0xb4c0dc84c1082e 0xcec1a68089088a 0x21144198a5b0956)) (q (w 0x16642cd85bf0a76 0x1dd400380bb0526 0x7e415685fd0476 0xa6c11180df0c8a) (w 0xc5401f8087049e 0xfec34085fc869b 0xfc1a6808714ee 0x21c127823b062a))))) (q (q (q (q (w 0x18ec3fc85c8862b 0x19145048713021e 0xafc0f8821f13e6 0x93c06f83150412) (w 0x3a0f8c03f010e 0x53c3f242bf843e 0x145c261431580ee 0x192441683b907f6)) (q (w 0x8ec2fe80bb057e 0x93c0f882af007e 0x149439c403f810e 0x169c00a41f18e5a) (w 0x166c29d8a21146e 0x21c14d80df0526 0xa0c3ac42bf8446 0xafc0a587a5111a))) (q (q (w 0x2d405b80af03e2 0x17f411d88131076 0x93c15882af02fa 0x2be044803f010e) (w 0xacc0cb84f10e85 0x1eac4f0829b12b2 0x1cb4290873a857f 0x1d0c53b861a869b)) (q (w 0x256415f8197055a 0x22405787ab069a 0x21c127829b0446 0x27da057c03f0aba) (w 0x137c35083fb1496 0xabc2fe823b0176 0x2bc1278837014e 0x69201fc087007e)))) (q (q (q (w 0x21e21a888f0a92 0x163429e89c50531 0x214c22b40af8af2 0x2bc30186171276) (w 0x25c1f8834d045e 0x1eac0cb855d01be 0x544a48752815f 0xcec03b8a45066a)) (q (w 0x186c10d81f50efa 0xfc26288e909c2 0x2ee20483fb13c2 0x81c10d80770ef9) (w 0x170c27085790c36 0x37c05d84c511d2 0x1eac0cb89e1007e 0x2be057840907f6))) (q (q (w 0x8ee36285210d6d 0xc1c51680d11081 0x13841f48096857f 0xafc0638477099a) (w 0x1dc1a682dd0476 0x88410c877d0c36 0x65c0578209043e 0x27842ae803f01be)) (q (w 0x19741d440af8f56 0x21c43983250856 0x108449d42bf911e 0xadc05d8833012e) (w 0x15dc2e08573112a 0x65c0578089040e 0x15744f082bf0e86 0x1e2a057c0df0f56)))))) (q (q (q (q (q (w 0x123205dc78d0a3a 0x1dc082814f1186 0xafe02f8014829f 0x82426a807705cd) (w 0x694447878d0c26 0xb9e057810f0962 0x12c40d2888f02ba 0x184c11080af021e)) (q (w 0xea40cb83008753 0x6b42db43a98c26 0xfa6087871d10f2 0x113220bc59f0e65) (w 0x1e1422b842108d2 0x15c4441810f07e2 0xb9c33c442b8402 0x220c1f484170856))) (q (q (w 0x223c1d482010ae2 0x123c08784b1034a 0x184c11080af0412 0x14743c9420181be) (w 0xafc04b42e78f2a 0xce41f882d9057f 0xea61d7830511a2 0x25da1f4c4cb012d)) (q (w 0x1d5c1a98897118e 0x220c2e0807b0752 0x2ec3ea85710aee 0x177c06f80af0412) (w 0x184c11087670432 0x22e21d4c20105ce 0x225c46487570f12 0x1ec1018571105e)))) (q (q (q (w 0x8843b380df0412 0x8043ba82e70c26 0x2be05783a90c9a 0x80615782ab1025) (w 0xb9e25582f70ff9 0x236c52242f7843e 0x24244a48015101e 0x15dc18288950b82)) (q (w 0x22410387370ae6 0x87c2ae803f01be 0x20ec0cb82f708d2 0x10241fd80af02fa) (w 0x105e37c84588753 0xee417b84830f4d 0x2bc0be83a9107e 0x87c17743a9843e))) (q (q (w 0x81c307845685df 0x10621dcc19707e2 0xee441f843905de 0xea404b81a50112) (w 0x157406f82f708d2 0xbbe057817d1076 0xc1448482f5103d 0x157406f833b082e)) (q (w 0xe2217bc0af02fa 0x138c264835d1102 0x203c21088af1026 0x24244a4801505b2) (w 0x15cc1828815112a 0xee41038737012e 0x37c1fd883f032e 0xbbc41d855d007e))))) (q (q (q (q (w 0xea617b80af02fa 0x220c22b83ef0059 0x12b410482030ae2 0xbbc2ae80df086e) (w 0xce217bc3a905ee 0x18540c785c1134e 0x105e18284590e6e 0x69420b881f1211)) (q (w 0x5f42ae80df0962 0xea61d482f7015e 0xb444098219084d 0x285220bc17d10d6) (w 0x185c2bc82030412 0x25c20b83ef08ae 0xfc06f82f70752 0xbde05782ef0aba))) (q (q (w 0x22e435b811103e1 0x5f440f89091176 0x207c4848305127e 0x884331855d1112) (w 0x254c3c243a982fa 0x20ec2ae83a9107e 0x15dc2e08571105e 0x25c06f82090406)) (q (w 0x11a410c88130d56 0xbbc100808905ee 0x7c21d4c0af02fa 0x146426684b9045e) (w 0xea419d87f708a2 0x15c443086ab012e 0x82410c82031026 0x11a441d855d01be)))) (q (q (q (w 0xbbc100808905ee 0x11a417380af02fa 0x2682100c08905ee 0x86437e85f305ba) (w 0xf4417382090442 0xf0c4ea42dd8d56 0x268403d895d060a 0x96a177ca090dfa)) (q (w 0x131c1be80b10576 0xbbc27183c300be 0x11a401f82090442 0x37c10082dd090a) (w 0xd5412d42ef815e 0xdf42ac80b107f6 0x138c1e1805f098e 0x2c60578201007e))) (q (q (w 0x2c44fb85130989 0x37c16e848505de 0x2c60578201007e 0xbac30f81e70d39) (w 0x2bc0be848f0236 0x1a5413b888483cf 0x1c543b187690ec2 0x11a4057817d03ce)) (q (w 0x1cc404483b883cf 0x23640f387330e22 0x37c1e185130ab2 0x804057848308d2) (w 0x1a720f3c0b1012e 0x5f4247861f0c52 0x2a2433442dd815e 0xb7421d87150d2a)))))))) (q (q (q (q (q (q (w 0x15dc441853b11b2 0x37c04482030ae2 0x120c23480970402 0x88410480b1015e) (w 0x1ec4af40b183ce 0x1ccc395866d060a 0x82411083c30162 0x2bc06f846903ce)) (q (w 0x88452d40b18402 0xb761a9820083cf 0x2c416e88a5094d 0x281a058c0af0402) (w 0x41453480d10102 0x17cc4d088cf0112 0xa6c15882af0556 0x80405780df0162))) (q (q (w 0x87c21384308163 0x2be05782010162 0x274422d83030851 0x65c0ca818d0a62) (w 0x149c39640b1845a 0x149c35b42018e6a 0x147c3c742dd8d7e 0x125406142eb8f2a)) (q (w 0xa4a177c33508b2 0x149c30442f790b6 0x84c1ec43038bde 0x37c103820302ba) (w 0x53c3aa415d815e 0x20dc06f816d06ab 0xf0c3f043a9815e 0x41a1dcc8370222)))) (q (q (q (w 0xaac2ab441780ee 0x19d429388dc8833 0x874181442780ee 0x149c3c34429842e) (w 0x63c12e442b8ede 0x59421383770976 0x9760a580af01be 0xb7451e81050ce1)) (q (w 0x37c07580d104ba 0x80404b822f034a 0x19c424640eb815e 0x5a416e8427020a) (w 0x52c075830702c6 0x80404b822f01be 0xf2c16e40eb815e 0x21a4082825d8b52))) (q (q (w 0x80c2b887ff0532 0x37c1048429084e 0x80404b822f0832 0x21a412e4419815e) (w 0x161429d87ff147a 0xc1c0688a030b16 0x1064160826d050e 0x80404b822f01d6)) (q (w 0x264400a40eb815e 0x115c30888150732 0xfbc234835d05a2 0x209c4db87ed0e4e) (w 0x1b8c01f80df01d6 0x3ac371855c81d7 0x84c0a9849a81d7 0x2bc37183bc84bb))))) (q (q (q (q (w 0x1d2075c0eb0733 0x1d641384df02be 0x10f41d2839d123d 0xfc4166887682bf) (w 0x28f4183815f0856 0x165c3e3853b0c5e 0x8bc14985990b36 0xa1403a8097034a)) (q (w 0x1574100830305ba 0xa6c057803f01be 0x3ac15882ab055e 0x1d5201fc6e30732) (w 0x14ec3c8873f0dae 0x18942bb83d10076 0x1e7438180df0faa 0x1d601f80af106e))) (q (q (w 0x1d540ae87d90dad 0xec075c0890f22 0xfc057883707a2 0x5b40b380ea82bb) (w 0x8240a0828d02ba 0x37c20483fb00ea 0xfc05788370f3a 0x116c099845680eb)) (q (w 0x220c2b0818d01d7 0x1ba43bf854d0a5e 0x1e4410986d7053a 0x5b40b387551396) (w 0x1e74387850501be 0xfc0578837034e 0x220c075413383c6 0x1b5c1f786e90a9a)))) (q (q (q (w 0x1d5447a829d0426 0xec16087910e7e 0x78c09983d1137e 0x1c3c28280df0412) (w 0x246441b81a70f3a 0x1d6057803f00ea 0x1e4439f83150ea9 0x37c31283d10076)) (q (w 0xfc05788370f3a 0xec1aa879081d7 0x1e7406f83d10267 0x50601f80af106e) (w 0x5040b383a90f21 0x1e7441b80eb00ea 0x4ca03ac03f015e 0x1d414d82b10572))) (q (q (w 0x2bc3ce883701be 0x138c4b14075807e 0xb04040828881d7 0xbba099c2af042e) (w 0x81c0ca885b0612 0x220c40685bf0532 0x1d142a685510ffe 0x84c36b820f0efe)) (q (w 0x1c0c06f8077062a 0x1d540ed83df0e1e 0x20dc07586430266 0x2bc01f879d0772) (w 0x5761e887908283 0x2bc01f88370282 0x81c2b080b08283 0x60429782771042)))))) (q (q (q (q (q (w 0x1e6434f8883101a 0x1544374877f0e8a 0xa7410782130a9a 0x1cfc03b83150dae) (w 0x59c3aa87910752 0x5040a5816b02da 0x141406f864303b6 0x1e743878703106e)) (q (w 0x2bc04b80eb007e 0x2c40c380748163 0x54040822a80eb 0x20dc381814901c2) (w 0x28f404480af007e 0x1cfc14c859b0a76 0x1d43ce822f01be 0x2bc01f87910e06))) (q (q (w 0x1d41e8883680eb 0x189a01fc0af007e 0x1cd434f884f1002 0x18da03ac79b132e) (w 0x65c2ed40b182a6 0x80c25d84970422 0x8bc11282a10112 0x220c4068299052e)) (q (w 0x28f42a685510ffe 0x147c379873b020a 0xdc441e807501a2 0xbac344836901be) (w 0x29c08484d50f3e 0x4241d1803f015e 0xfe057803f014e 0x25c4e684fd1349)))) (q (q (q (w 0xa6c11780758582 0x14bc5298a690532 0x261c0c7819507b2 0x15343ff803f0976) (w 0x2be3a286e9028e 0xfd41fc843303ed 0xb042fc860b06c2 0x89413680970a6a)) (q (w 0x7ec1358269045e 0x1ba43cd80af038a 0x83c109820b12da 0x13bc01f844f0412) (w 0x14dc083868906d2 0x105c0a3854f112a 0x29ec3738250815f 0x1ffc344851f0e8a))) (q (q (w 0x154440682050a9a 0x2bc0588417028e 0x41c1b480d102a6 0xfe414d8a9e81bf) (w 0x23bc5298097052a 0x2314136826f0a5e 0x71c06f874914f6 0x1a24277803f089e)) (q (w 0x5cc2a688610ffe 0x6540c880b1038a 0x2bc102819703ee 0x105c0a38551101a) (w 0xda4083815301a2 0x1cd428f873a815f 0xd2410a82048163 0x9cc2ad81810afa))))) (q (q (q (w 0x89453d81c704d2 0x1ba43a28297045a 0x34428f82a50bca 0x14dc2a687ff020a) (w 0x28f42a8880d0a9e 0x15044fd806081bf 0xa2c112812b0ab6 0x27f2030c09104d6)) (q (w 0x23bc160809707f2 0xa54136826f0536 0x65c53d81f7118a 0x344277844f00c2) (w 0x21843ff8545020a 0x28f42a785370a9a 0x1e7c06f87490de6 0x2bc048803f09aa))) (q (q (w 0x71c0e283690d12 0x9a2030c0b1039a 0x7da057c19104e6 0x65c14d822f00ea) (w 0x29a414c8209031e 0x41403080490976 0x14dc057854d0ffe 0x13543cf8a3d0a9e)) (w 0xda406880b1007e 0x20f426a83710112 0x618dc6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241184),(1,14499438098204019736582),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,1753174),(12,11693395901397533929811390012770551132068507861026),(13,46),(14,4722884429816101527578),(16,8265127751547974066200),(18,15436406927),(19,127008760782983),(21,1630359),(22,127558852821160),(23,7305658333200162816135),(24,55616491349509745386070151),(25,986406529988272278),(29,76472859900170519977361553),(31,15704530991),(33,139104396075184),(34,563016481592795165),(36,1771099123350495215630),(38,4722848401019082498074),(40,8892371095450262151313),(42,1090000867430719627),(43,8389402656),(46,386577385510921004679042050606237191643142),(47,16309240023),(48,75264487721563934000422959),(54,62871706577759590912499848),(57,7674638247921580048399),(60,360326455244275729),(64,16980385945),(67,9298280541963685781685),(69,1179791),(70,1135030261869674529),(75,1982578),(77,9150287690829002579996),(81,37783396492969945877331994),(83,138554573062273),(86,21270183513565901759080624585122897954),(87,11437229049520702300182),(88,138554572283962),(92,133605830647955),(93,1135043460975304806),(95,41875550002095447414129860346103644174),(96,4722776342875020197913),(97,1080934836585889873),(100,12684796050),(102,166029477404714),(103,132507057873096),(106,129207784521866),(109,104584702257691367991099411),(117,1139544312495554741),(119,14430052505),(122,1117024664621220021),(124,136123914096138966376646545428456040177678),(131,1135039057157431312),(132,138555110064257),(133,1121530463943221474),(134,94909310618605151255388186),(135,136905372737650),(142,127558852616358),(143,136903896260765),(148,136905439977641),(150,4722848400468722704410),(151,828759099198120077),(153,626472621581064102329044959377),(167,2213875027064503115793),(174,9335169525961116885020),(176,56825306493165181198278796),(183,80273610948643),(188,15436406918),(189,94018043199622),(190,16980582641),(191,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,99515601338502),(198,194621209362531),(201,1080983763846643793),(204,3800470679780097122326),(205,1139539913509396685),(206,10847144907794660253702),(207,9298244509318174343337),(208,129206173704365),(209,11275657350),(210,16242262243),(213,1819518574713471015),(214,16711950555),(218,127006882013353),(220,127008761233542),(232,2170465435547780508135207559380998),(234,14698479773),(235,10994736881380184383498),(236,98968060395691),(239,103365905481785),(240,1414190210337841178),(243,132506990682257),(244,98967926169768),(247,1058470170803470504),(248,136354475286586),(250,136905372598445),(251,1135039062928793702),(254,1017933926738837618),(256,131956428775482),(269,136905372311697),(277,123709487775768),(281,11289920813158069854226),(282,11289920815357093109778),(284,12081062034),(285,1135030261869715484),(286,16241811602),(293,127243722429311588778786836),(299,14362542103),(302,4169175852932267163665),(316,1135039063265132746),(317,247605237042488134778759692312),(318,16174948497),(351,14630666326),(355,188030850195478),(356,29922832695026112912244742),(357,53199119357155448965939336),(363,9298244509318174744733),(366,1080987066341269532),(368,12027736550504451858438),(371,16175169712),(374,11585037196439035723823),(379,427411269541433626037819477481425268195334),(384,1450038),(385,8855446060664706367617),(387,123155503915032),(389,12175328519691929477130),(392,117269494126184688160931874),(395,11437499272096353927190),(396,13024500327944792014907),(397,1058472919313989746),(398,1062978719844090065),(399,69518843086589820649463840),(400,129207784546474),(402,1121528813870227632),(403,435806883542358030672054009992),(406,576519582752784426),(407,2066283055127843782678),(408,193522637217869),(409,76473708761182573151494313),(419,9150666003644001550417),(420,14942159963120948363279),(422,138553498542138),(423,708169712444522468992642048014),(425,16175079633),(427,126035128894307208792604731),(428,508960088904695822),(429,70371898556442),(432,9298240006267967348906),(433,1058472921192030247),(434,21270183498708504413061611276277768226),(436,138554572283958),(437,9335137998014946836649),(438,284756435538809090376894529542),(439,12470404365078758055954),(441,12470525977662262501394),(443,4868347824999926533880703590154262),(448,131956025983003),(449,188031924101202),(454,6789194545029046280331),(464,15101288601),(469,576523980329639962),(470,9298240005718076661856),(473,31131869222130632009891854),(475,1117024664083964033),(476,76473708756620688266338331),(478,131956428775478),(490,34759827313132582266470429),(491,136905372737697),(492,1080990361922691111),(494,183632065593358),(498,83569393745953),(499,7527100332376132337812),(500,124258908258418),(501,1288115261442097174),(502,157785287901198),(505,194620672491619),(506,194621209395299),(507,12323470003356264169486),(509,15705358563),(510,16242229475),(511,12416606354),(517,9298276039463637147858),(518,4722848401019082522671),(519,16174948495),(521,1139547611231355037),(522,1117015862554853409),(523,9298239956233677561871),(527,1139543212648112304),(533,1080990369439555686),(534,157233317150742),(535,931039717589282765553613455432),(536,1085491218946064553),(537,891425031574052344718489354278),(546,183623811121199),(548,9187559540726467059880),(553,91277921253038966408863758),(554,1135039612819210412),(562,1058470171944525994),(568,133606435250377),(570,623996741502407749189553766447),(579,1085481873164337325),(580,282270278373146871828672757766),(581,9298244509318241452204),(582,1288061931168702478),(584,103915124400275),(592,576522881690370096),(601,1094504467595583690),(603,1085496716772876433),(605,1734183115005916004366),(607,139104597401773),(617,576524531696025650),(618,16711950493),(619,6912663591),(621,9187564045425672847533),(622,13208332681419566800943),(628,1139547061408850093),(629,199018785882147),(634,128102769434758),(635,75264598438096210168004755),(645,139104932815063),(647,1711436585662947388),(650,9335147006313780191410),(653,3539072),(660,14610402338907670577248),(661,14351864145614343323654),(662,14351864157160289263626),(663,14315123789751604543522),(664,14942159955973048975366),(665,15089733908562725388294),(666,15089887040847405711394),(667,3449143),(668,792721505079361672),(669,3514655),(670,3547451),(671,3383424),(673,72845344589573134576918664),(675,3514653),(676,136905507012789),(677,15101288663),(681,131956428898385),(682,576510784042172430),(683,9335174029561348718773),(685,14647165183078376472610),(687,517963990765625399),(688,3187043),(689,128646484713515),(691,1099011914909565142),(692,1288079525166628878),(694,14905446625006609326090),(695,1711436585998639164),(698,4722830383870988599310),(700,3547439),(703,11326751249810657181730),(705,3252579),(707,1139547611231690940),(710,3547447),(711,129758144512172),(712,13873068562593423958070),(713,70375657103382),(714,9187577550176100221080),(721,123159329702032),(722,3252597),(723,1288077325875019790),(724,1080987070502019162),(725,1288077325338148889),(726,103915124400182),(727,80273610948709),(728,15052993570294320398402),(729,14462706768234112671750),(733,576490992228941846),(735,3481935),(736,3514703),(738,11275657359),(739,15680200893645053157423),(742,157233317150746),(743,4243161012352003055638),(744,139104396075227),(746,3514711),(748,3383643),(750,4722884429266077171738),(751,138555109154870),(752,3514715),(754,4611951758295341178902),(756,136354475983053),(757,4612203964823819755545),(760,12323488019954065342478),(761,810742502202245148),(762,1116991675178483832),(765,139104396075233),(766,12685041810),(767,66196436832925989313183758),(768,183623408468015),(771,1771099121151471960081),(772,1008905284121591904),(774,7674638252319962136712),(777,1974448),(780,8855473106449846763607),(781,9298167918433735606401),(782,4722830383871055749134),(784,1053922586415644778),(790,10588822941716588077070),(791,3449203),(792,4243192539750297124886),(794,132506990731433),(796,10552618562593588379670),(799,596749969572003696644126048312),(800,86446092011554648097153052),(801,9150666023438097121409),(802,9298276004824792498305),(806,9298244509318174744777),(807,1711436585461702716),(808,16711868620),(809,576493741612089370),(810,1396163716999209010),(811,1094503917571195084),(812,3473536),(813,70370489188366),(814,16711778457),(815,1612413468148555814),(817,1117015862554927120),(819,85765799551001),(820,1288059733152104473),(831,103365435662481),(836,138554572284005),(837,5111761500856887597461936594403345),(841,206716776947813),(852,9150593950447943024690),(853,1139544312226742453),(857,4464359791306953932825),(864,136355616964813),(867,1540294300586926102),(868,68727262290027),(870,80273610948662),(872,80273610948666),(873,66528037625912),(874,119861129461783),(877,981864992377716826),(879,1008886590141939808),(880,16175079600),(881,16980582625),(883,1414199006430904349),(885,16174915760),(886,7584096288),(888,188022327492633),(890,1135006073687965820),(891,193521630584864),(894,810742502202146832),(895,576493741612023834),(897,136355549028406),(898,1950089428668301334),(899,16175136968),(900,101716369547399),(901,123705259122711),(902,1558295504352665629),(912,157236001693728),(915,1139547611231527100),(916,14631002247),(926,132506252312745),(927,1117024659453255707),(929,1135033564968001638),(933,827016490278295077665666449422),(934,14630174747),(935,1135043455740813336),(936,16624574905800796888285198),(938,1117024658647949328),(939,1135043460169998426),(947,1135043455203942416),(954,138555109154874),(968,1117024659453255708),(971,119857236647963),(974,136355549028410),(975,1135039057962737692),(977,1008885488952279089),(978,123155772538913),(980,1400645875545718798),(981,138553498542134),(982,9150621011627119288416),(983,1085496717980836020),(984,123151745507355),(985,119856968712215),(986,1094503917638443206),(987,14430077081),(988,74962367014719950362837190),(989,126458467762203),(990,157233317101590),(991,15),(992,15089733922307694616582),(993,1558384025240551548),(994,70375254392864),(995,3481959),(996,4722884455657577693222),(997,6309002671831451353102),(998,1094503917571096746),(999,1712331),(1000,3547423),(1001,238046415110158),(1002,11142297321521979711530),(1003,3506304),(1006,11142315338119512449038),(1007,9150566894760553275417),(1008,1117024663614005338),(1009,64986551913254707258335368),(1011,193522167455817),(1012,132506990280849),(1013,136905372786888),(1015,103914385932346),(1016,856689267492555752711668318214),(1017,3514721),(1018,129206039486637),(1021,131947905556538),(1023,3416379),(1025,70370891874326),(1026,70374851756058),(1027,14942272563556993163270),(1028,3440768),(1029,16980385992),(1030,3481903),(1031,13208337187767973240879),(1032,1121529913650462901),(1034,3449175),(1035,1139547610761625781),(1036,391851652635901974),(1037,1135030260057432087),(1038,111829881506892948957519927),(1039,16980336840),(1041,3416445),(1042,18136064257745605194104854),(1043,1139547611231699122),(1044,1094504467595583658),(1045,126459072692439),(1047,3416411),(1048,4243161012352003080214),(1050,14631010331),(1051,136355549806721),(1052,1139543210634641553),(1054,1135039057694302232),(1056,1771099121151471960078),(1057,1085494518957547689),(1059,126454307012635),(1060,70370891841550),(1061,9150665990444492906513),(1062,129206173802669),(1064,136351858401432),(1066,1035947767102824487),(1069,2028404386284037923462673126735878),(1072,3416435),(1073,11142315338119445266446),(1074,13651153631026661179442),(1075,34758794281953104350093326),(1076,11585037213481465954351),(1078,12766687193307596644385),(1080,133605092835482),(1081,76171219020334487643259057),(1082,85768417001505),(1083,108203104088588605979025455),(1084,1053968764360220726),(1085,3481963),(1087,11585073225236054728730),(1089,3416427),(1091,61816607172050968150277726847409487922),(1092,1085497268072218825),(1093,1663176),(1094,123155772473377),(1095,9298280541963685781730),(1096,37783101309035418944249882),(1098,3449191),(1099,15101288648),(1100,91277847448039477437923375),(1101,15101255884),(1103,136353804820632),(1105,886401642377635721902182293551),(1107,118211594494102),(1108,98967925956662),(1109,9150670557278186635437),(1112,1032515441575166157706720935962),(1113,2596396037224760788993072257359898),(1114,68727597850680),(1115,8590729248),(1117,16980181149),(1118,2028466291749516060052333485178886),(1119,127007620407462),(1120,1099011915513651410),(1121,1292566082363932698),(1122,2066283061724913516558),(1124,15101132957),(1126,133606435250380),(1127,98967590600758),(1129,190221619118139),(1130,76171292834334579537576138),(1131,127008761258150),(1132,15101165721),(1133,132502963167313),(1135,235851083300886),(1137,1288061931168702486),(1138,85772108693537),(1139,28455182449),(1140,9298280541963685331113),(1142,132506722082992),(1143,4125806661722910743014263376384913609589063714),(1144,1585333595798052896),(1145,1094504467595583706),(1147,576510784042172438),(1148,3408000),(1149,68727597850684),(1151,101716369547318),(1152,70374583222327),(1155,576491542320398358),(1156,1117015867520983130),(1158,157232310435857),(1162,1941704),(1163,1288077325875019802),(1164,1117024664419311718),(1166,9298276039463032750258),(1169,1085470876638642321),(1170,129758143275051),(1171,15100780697),(1174,139104396075209),(1179,2028456387322249135360833805762570),(1180,98416425255046),(1185,133605831098514),(1186,209),(1187,576527280541982745),(1189,16980386007),(1190,1094498968963571858),(1192,1080949682677350433),(1197,9150666051479267508390),(1200,127007083511974),(1205,1085496717980950733),(1206,1080943079298834479),(1207,132506722107537),(1209,103915124400267),(1210,576487143736950822),(1213,9150666051479267508358),(1214,11437499272096421175334),(1215,13060772240176380764199),(1217,136355549880550),(1218,1035951066040360999),(1222,70371898556438),(1224,188022327492663),(1226,62871706577752443885592712),(1227,131951865233435),(1228,1085496717980573866),(1230,1504264404458881038),(1232,98967590600762),(1234,1094503917638443174),(1237,132506722246832),(1239,224308023312483),(1240,37783396502000237560561704),(1241,1504261105521393678),(1246,138553096478876),(1247,103365435777184),(1248,1121528814205984944),(1250,767614100285683728870908674075),(1251,1080987065535692849),(1255,136355549880488),(1256,13355929156955920621615),(1257,136904298905623),(1258,981883686357368922),(1260,1044962122311016615),(1261,85772108308513),(1262,1139547611231772903),(1263,127008761233547),(1264,138555109933185),(1265,1139543212648358057),(1269,9298240006267967209642),(1270,925793),(1271,6530854551357049905206),(1272,136354072559643),(1274,15101255837),(1275,124806650757288),(1276,1116961434917298230),(1278,9298240006267967250602),(1280,1135044011537260713),(1281,11437499272096421175318),(1282,70373710807054),(1283,810742502202212376),(1284,1053941280395296874),(1285,1094503917571096749),(1287,132506990739641),(1288,123154966257689),(1291,3039519),(1292,119857236893723),(1295,1053928081825685531),(1297,1139547611231748280),(1300,98967925956720),(1302,123155504037921),(1305,27505239328232134907527185),(1307,1094495120403939478),(1308,1396163716999208998),(1310,1288061932712206361),(1311,101166680875153),(1312,21270183481367067735327128900281384994),(1314,1504258906229702670),(1315,1288055334098911249),(1316,10551947470166701637649),(1319,108203325476538538166509615),(1320,1914089222441812010),(1321,14351864159359312551942),(1322,1121530463808970936),(1324,563012083009732650),(1326,981888633891168346),(1328,1139543212648317100),(1329,138553095847963),(1330,10552519474048621871126),(1332,2213875024314650247182),(1334,9298276038914215903288),(1341,247607957310063223079140941863),(1342,1116971880478531599),(1343,16174940336),(1347,136355549028477),(1350,1134992876326101017),(1352,8264992619920727711840),(1355,8855473062466562695215),(1361,190221619183675),(1366,8965694149300729634845),(1369,157236270161952),(1372,8590729233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2207314 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d41ed847b0b1d 0x1fac1fe817d06a6 0x6b426a84b1137a 0xfc030817d021e) (w 0x25c12288ee80c3 0x71c4ee8267052a 0x218429b810501f2 0x153c347869b0ffe)) (q (w 0x147c0c881970a9a 0x84c02488410b4e 0x20f400a825700ee 0x1a1c33086850d3e) (w 0x1a3434886990456 0x52c277803f089e 0x1841eb816702da 0x23bc3e986328093))) (q (q (w 0x28f203ac03f089e 0x101c20084b9142e 0x1ea405740df845e 0x5cc04480750322) (w 0x8bc282840909de 0xfc4ee809701be 0x84c150829d04ba 0x71c13788ee80eb)) (q (w 0x1dc462862d10c2 0x1ae4320854d04ba 0x5401f844f0d4e 0x172087c22f04ae) (w 0x6542a385d5058e 0x20942cd81710322 0x37c117807510fe 0x41401f89dd012e)))) (q (q (q (w 0x5b40a584ef021e 0x1414204804902ce 0x95c01f89dd012e 0xd9c1da405d80c2) (w 0x20bc1e187970e56 0x1abc03b834f0a9a 0x25c0b3816d00ba 0x18400a803f13ba)) (q (w 0x2184137888680bb 0xf542c185a5045e 0x1afc29487350a9a 0x19ca03ac14b0c72) (w 0x17433683c31062 0x113c00a825700ea 0x5b40a584ef07be 0x102402483d702ce))) (q (q (w 0xfc4ee80970a0a 0x23ba02ec39500c2 0x21fc379826f0542 0x41411785eb07aa) (w 0x2fc1b1826a80eb 0x4c42d40bf807e 0xb4c53481b9039a 0xd743cd8389054a)) (q (w 0x3e426582130416 0x25c1fc80bf0446 0x54163810500ea 0x205405783950162) (w 0x153c3ff88610a6e 0x1e7c06881470a9a 0x1743448107082e 0x13bc01f844f0812))))) (q (q (q (q (w 0xf5c0b3816d0296 0xcd202ec04900c2 0xfd411781d70096 0x15ac2fc860b0866) (w 0x9a4120855b0a6a 0x14dc44a85bf04d6 0x1ba4061820f0416 0x210425d854f0aa2)) (q (w 0x1a2c0cb81470a3e 0x41c20b81f701a2 0x12e01f844f0d12 0xe0a03ac96d063d) (w 0x541b387d30bae 0x170c3a540af8112 0x28641ca87d3015e 0x161c04b807502ce))) (q (q (w 0x12402e804b0572 0xf7c277814b07ae 0xf0c030816d0112 0x13bc1ef805d0096) (w 0x1841eb816d0296 0x1b8c1b440498092 0x12603083d70092 0x2914407820911b5)) (q (w 0x15e42df87c7040a 0x12e0cb85d70ba6 0x17606881530c0d 0x1d9a030c3ef09b9) (w 0x424104822100ba 0x4243a786e10bbe 0x9dc42540758092 0x1d54068832f00ba)))) (q (q (q (w 0x59c02187030e7e 0xfc160814b02da 0x2be291869e80bb 0x202c1fe83531111) (w 0x1a7c53084790d56 0x62c02486a30a46 0xfa058c2ab007e 0x30e03a80bf8bf6)) (q (w 0x24642b383ef0331 0x173c04b84e3119a 0x226c00a80d70f3a 0xf0c1e887e10f22) (w 0x1c0c058803f079a 0x1d603a80c30092 0x30e2ef88670ee9 0x30a07cc8f3012d))) (q (q (w 0x1d3c2ef827702a6 0x30e02481e70ece 0xfe42c74107812e 0x65c05d8107021f) (w 0xfc0c580490bbe 0x1240f3876700f6 0x128c2528a7e820f 0x50608e87068257)) (q (w 0x2ec0c781070256 0x12403a85df032e 0x63c0a04107817e 0x1d42ef81970176) (w 0x4ae0958049017e 0x11d436182610bc9 0x1e842ef814b02ce 0x17ac46486c28283)))))) (q (q (q (q (q (w 0x1e843a785df0092 0x25c21b87750092 0x177c0cb80bb021e 0x57e024803f0316) (w 0x60429880ab0529 0x12e40e381cd0a0e 0x14f44308203097a 0xfdc2e185bd0af2)) (q (w 0x25c3ba822f07de 0x63c11f802d0bbe 0x1e840ca819102e2 0x2ec08787810e8e) (w 0x8240c585df032e 0x129c53e833b0952 0x79c03a80bf02be 0x41c024803f0256))) (q (q (w 0x37c35988ee8157 0x1ffc4308299038e 0x1cfc0a688e30a9a 0x25c11783d10f22) (w 0x1e744ad83f901a2 0x2c40c881971232 0x2ac0848a870e06 0x8fc03a818f02e2)) (q (w 0x1d601f8049089e 0x20344698925040d 0x29243e985510bc6 0xfc3aa88e500ee) (w 0x2ae3818919032e 0x23cc055816d0265 0xf44274879d1432 0x190c24083c30fc2)))) (q (q (q (w 0x2ae024803f00ea 0x2c601f89f714c1 0x2ac05882190085 0x81a055c075007e) (w 0x71411780c30282 0xbfc5058463012e 0x154440685bf066a 0x177c160814b0cd2)) (q (w 0xa243ba88ab0e9e 0x864255807b0676 0x191423e81e70ece 0x2ac084803f00ea) (w 0xfb433440b18092 0x177c42688e505fe 0x864255833b0e9e 0x1ec084803f08fa))) (q (q (w 0x79c05882ad0ece 0x2ac084864508fa 0x1d6024803f00ea 0x15440e285bf0be1) (w 0x65c0a9890d0976 0x22405d87670676 0xfc31a81e70956 0x34403a8109043e)) (q (w 0x1ee024874f0bbe 0x87c03d847b0861 0x1d401f80490212 0x107421f880a80f7) (w 0x63c0db805c8157 0x176024807500f6 0x244169834700f1 0x278c1ef80ab00f3))))) (q (q (q (q (w 0xfc024807500f6 0x176068815300ba 0xea048c0af0d45 0x1743aa816d07a2) (w 0x278c3818091030e 0x12401f807500f6 0x2394068807880bb 0x2441ef83d1036a)) (q (w 0x17410e87030eaa 0x1d403d89e30092 0x1454414405d807e 0xa5404b822307f2) (w 0x15340e287ff10fe 0x34403b8147029e 0x1e743aa81590772 0x1e4414d87030122))) (q (q (w 0x278c024805d0562 0x1e601f807500f6 0xac403c816d0075 0x1ec03a818700ba) (w 0xfd424c84108077 0x14bc04185611082 0x113c0e681c710b6 0x1761178197007e)) (q (w 0x20c03e820d10b5 0x1bbc02e82070faa 0x9ac3cc87470f02 0x2254406826f04ee) (w 0x153c2a8832f0a6e 0x65c51e814d020a 0x57438180d10f3a 0x246403d8075034e)))) (q (q (q (w 0xdaa01dc03b0092 0xec048405d8666 0x12403a807b00ba 0x1261db803b807e) (w 0x52202ec0810075 0x38408d881d142e 0x1e61cb801480eb 0xfbc04b807700ea)) (q (w 0x1d9c2ef858f021e 0xe843ab877503ce 0x17401f80490076 0x17410c861280bb) (w 0x11ec46c405d8092 0x12401f803b00ba 0xec36088d880bb 0xec1d1805d0092))) (q (q (w 0x154c44683e28077 0x16a418c860d0c32 0xa6c15889450656 0x70428c83c707fa) (w 0x5427d81bd087a 0x197423f8201073a 0x12601d80a7007e 0xf1c11786310b51)) (q (w 0xfbc0248a23012e 0x80414383030b1e 0xe7400a83bd01c2 0x29c01f865d08fe) (w 0x1fd416040498076 0xaac40b405d855e 0x197423f805d0092 0xa1c01f803b014e))))))) (q (q (q (q (q (q (w 0x12c1c34049874a 0x1fac3a1404b85b2 0x1eac07080890096 0xe7400a804902fa) (w 0x1d0a024c03b074a 0x414192881905b2 0xd3411d881b0cba 0xaf40a5803b02fa)) (q (w 0xe7400a804902c6 0x25c2e785a880bb 0x19740708727103e 0xef4053820105ba) (w 0xe941ce801500ba 0x1240b182b90076 0x1f1c32f89988093 0x9ac1d98589038a))) (q (q (w 0xdda02ec197007e 0x7b417d83b300e6 0x118444581c503d2 0x34420483fd03de) (w 0xfc2408307077a 0x1ce01d80a70606 0x28fc1e58a1114c9 0x18cc3e88a3d05ba)) (q (w 0x10ac01683ef0972 0x137c04b822f00e6 0x251426684ff09f6 0x29c01f8303097e) (w 0xc1c1de80d10402 0xb42039c03b0092 0x140c28c82f908fe 0x1d614082ab09ca)))) (q (q (q (w 0x207c23f882b08bd 0xbe421e86511116 0x22ea03dc5030b2a 0x9ac16e818f023a) (w 0x18cc3e8858d147a 0x8bc1f783fd0972 0x137c28980970b1e 0x80403d84cd09f6)) (q (w 0x12418383bd01a2 0x1d40398285030e 0x1ce01f803b014e 0x65c13585c70b11) (w 0x295428187430842 0x4a4117861b0502 0x1eac068834d012e 0xec024830702fa))) (q (q (w 0x11ec328801508fa 0x12a03ac03f00e6 0x1d446687430112 0xfc23d8651002a) (w 0x1cc0be87ab01a2 0x12e01d8049060e 0x1d60a589231459 0x55403a821b1521)) (q (w 0x28f411d842d145a 0x110c20886030fa2 0x3441a684210a02 0x65c1f78049060e) (w 0xfc08583f90e86 0xec039817d0f56 0x246507850280f7 0x163c117808900b9))))) (q (q (q (q (w 0x1ec3a183fd012e 0x12c0488421086a 0x1eac068834d007e 0x124183807302fa) (w 0x1f2c231404b8076 0xadc3e7808900ea 0xfc25484a70412 0xec18387ab01a2)) (q (w 0x65c20e874280bb 0x1d40448841031e 0xb4410482b705e2 0x17423e847b08aa) (w 0x34402584ff09f6 0xc1c039817d0f56 0x12601d803f0092 0x22340e28a3303e1))) (q (q (w 0x22ec445890908c6 0x198c104892d0ba2 0x20dc23c80430442 0xec02489e1007e) (w 0x10c10c858e8077 0xc2422d403f88f2 0xec00d404983a6 0xd6a025c5930077)) (q (w 0xec4c6405d8076 0x1ee01d84a080e7 0x5cc0ba81710ea1 0x29e08a80da8123) (w 0x177411781ff0b75 0x20a404b40ab8076 0x2c61fc8810815f 0x25a05dc375012d)))) (q (q (q (w 0x138c04b40bf846e 0x36e26280968187 0x25a06fc4c3012d 0x132404b4107898e) (w 0x4561fc80968213 0x13ca08ec4b10349 0xdec04b412b8076 0x5061bc80968267)) (q (w 0x14420a4c03b093d 0xec24e414f8076 0x57601d850c82b3 0x8f20afc03b07c1) (w 0xec424416b8962 0x156258805482db 0x22da0bec4b107f9 0xec483418b8076))) (q (q (w 0x69601d89008333 0x25a0dac40b012d 0xec29f41bd8f6a 0x74e01d842e8383) (w 0x20220ebc03b0a35 0xec47c41e78076 0x7be01d87d683db 0x200a0f8c03b0cb1)) (q (w 0x12cc04b41f58076 0x7fe2b3809683ef 0x25a100c7b9012d 0x42c04b4237929a) (w 0x8ee01d87c48217 0x25a11ec8d5012d 0xec3e442518cae 0x986413809684bb)))))) (q (q (q (q (q (w 0x2802133c91d012d 0x250c04b426f8962 0xa2e01d86528513 0x281214bca37012d) (w 0xec20642998076 0xaf620980968573 0xb1e01d88b1012d 0x13e2166c9dd012d)) (q (w 0xec52042dd8076 0xbbe3e6809685d7 0x1a4a181c03b12e9 0xec30e43078076) (w 0xc5601d86fe8613 0x29b200ec03b0039 0x230404b43198962 0xc9601d88f6863f))) (q (q (w 0x25a05cc0b9012d 0xec2ba405f80be 0xcbe01d88048657 0xcce04b803b1559) (w 0xeaa094c4b10251 0xec2ee43478076 0x30601d80c0869b 0x25a1a7c9a5012d)) (q (w 0xec19643538a92 0xd5601d865a865b 0x134a1adc4b109cd 0x21c404b43638076) (w 0xdae01d863e86d3 0x251a096c03b0259 0xec35443718076 0xdde01d855486eb)))) (q (q (q (w 0x1321bcc471012d 0xec459404d8076 0xe0e466809686f7 0x25a1ccc03b1571) (w 0xec2ff43a589ee 0x6601d80188753 0xd92198c03b0661 0xec05643658076)) (q (w 0x2b635580968077 0x25a075c0eb012d 0x2c404b410f821e 0x7c41f88a50812f) (w 0x1ccc12e87308163 0xeae38686c284bb 0x1ccc39888770e21 0x1c7c37687168767))) (q (q (w 0xee61178198876f 0x4b21dec1510d79 0x1f9c3f843c7845e 0xf560f785e10fe6) (w 0x62a088c111068d 0x252c38b834782a2 0x1ab439180450e4a 0x56c0c543d78e22)) (q (w 0xe741ca868d0e2e 0x1ab20adc6ad07ae 0x4443884347868e 0x56c00a86ad0e2a) (w 0x4461a387170786 0x175436381ad0e29 0xf5e0ad801503de 0xf6e38b815100ad))))) (q (q (q (q (w 0x44439286ad07ae 0x1c941ed86ac87af 0x56c08883d713a6 0x1ab4022871082b7) (w 0x56c39181110e4a 0x44618082c0808b 0x59c088829b0add 0x22d40e0826d0c96)) (q (w 0x1354391415b808a 0x1c920adc04502b6 0x56e022815b07a2 0x1b1c0b3c81503cd) (w 0xf5e0c587168603 0xa1c08843db82b6 0x18321f0c1550d1a 0xaa42d688a9006e))) (q (q (w 0xf84346866b026a 0x1141ed815502ae 0xf6e4a2815b0e2e 0x6cc151829f04f5) (w 0x27e445a88fb0256 0x6ce39186cb0e32 0x1c541cd886d0029 0x6cc39283cb1176)) (q (w 0x17542f081550d1a 0x7040f7818b0c7a 0x56c38b804507b6 0x54c33540458e22) (w 0xf440a686ac82a7 0x6ce34681550e2e 0x6cc0a880810e2d 0xf440ab871684f7)))) (q (q (q (w 0x1c6a1edc27b0d5a 0x171438f88bf0da6 0x1a4165860d081e 0x9b413f88ff1152) (w 0xf8433f81110e46 0xf6c33580390562 0x1ab445d83d10e2e 0x6ce0a581b304f6)) (q (w 0x9ee35681510e2d 0x1c9435683330e21 0x1a341d0871502b6 0x6cc13d86ad029a) (w 0xb2e06388a884f7 0x52c04c89ef013d 0x4c4160409984f6 0x22a2098c27b0296))) (q (q (w 0x251404c43db8552 0x2841ed81608133 0x4ba0b0c27b0296 0x1b3405981610126) (w 0x404011894504f6 0xda2049c0990296 0x14c02780e9008a 0x40401180930016)) (q (w 0x282011c0990296 0x8c4a2814b0262 0x13c165827a809f 0x22a429c40238046) (w 0x23fc034814b04fe 0x9ea011c02304f6 0x16b413d404f924e 0xd52029c023006e)))))))) (q (q (q (q (q (q (q (w 0x52c02240938112 0x11402f83a6808b 0x14c0a5871707c2 0xe413d81d5009e) (w 0x108403d40238046 0x14e2bc81d6809f 0x19ac0ab89270e2d 0x1642011c27b0046)) (q (w 0x4444df871f083a 0x1a409a88cf0e7a 0x70431e88a90142 0xbe41cf82f105f6) (w 0x52c46483cf128a 0x8c346815304f6 0x1ec0aa871680f7 0x1a3203dc0230d1a))) (q (q (w 0x26638b802302aa 0x541ae81670de1 0x26402289f5020e 0xaa40888255049a) (w 0x8c346814b04f6 0x16ac00d402380f6 0x7bc29d868d0046 0x11649389f5002a)) (q (w 0x7203dc3770e29 0x8641734099820a 0x1dc18440a1890a 0x4be1d587688223) (w 0x27a03dc07b0e21 0x9f44b782fd011e 0x2c00382211176 0x9fc141800e813f)))) (q (q (q (w 0x31409b80b307ce 0x28404f8a2d00de 0x2c0a583d30562 0xb4401c860c813f) (w 0x2c038822104fa 0x2ce110883880e3 0x223405980710f49 0x32038c09f0142)) (q (w 0x184a04fc27f0506 0x4c644680b38442 0xb9c1e3851301b5 0x1b4436d86210236) (w 0x6c38483ff02fe 0x10e11080430582 0x4636f81570021 0x1c24004821f0581))) (q (q (w 0x1bc09b80c70022 0x1c40a581230086 0x4c415883d30796 0x3a2021c1b30142) (w 0x3406383e70f6e 0x1404f8613043e 0xf4c038814b0086 0x28b2021c0a10262)) (q (w 0x68a021c0430166 0xbc44b0406f937e 0xdb2037c14b00de 0x178403788d30026) (w 0xba408d81ef065e 0x8415888bb0d2a 0x1a1c34c868f0f4a 0x2ac1aa406f8456))))) (q (q (q (q (w 0x1cb408d801b00e3 0x2ae1e883cb0eba 0x2ce35a855f0d5d 0x53434785cf0d29) (w 0x1e940d9870b0166 0x226c3d283c3002a 0x2aa059c7a5079a 0x2cc0d980d102aa)) (q (w 0x119a037c06f0247 0x1a740e2806f02fa 0x234c434834d05fe 0x1784347822f0236) (w 0x1a540eb81ef0a7a 0x6c0d983cb0246 0x46c197406f8166 0x55434a868f06ce))) (q (q (w 0x1bc00a82570156 0x1be05983cb0366 0x1ba055c58d03ad 0x5443ae406f8102) (w 0x84410240b38d6a 0x4f4296852f0322 0xa740e680710247 0x741a685790542)) (q (w 0x1cb4082870103ae 0x1b743b687410ee6 0x80a098c1b302a2 0xa3c12282a703c6) (w 0xfcc0d584b8827b 0xa4c15c81c702a7 0x14c42fb85a1027a 0x4ec0898197032a)))) (q (q (q (w 0x1c40cc826b022e 0x14f42c68579045e 0x4f60f3862f03ae 0x9244be897f0971) (w 0x14c409185f7048a 0x741a681c7039a 0x37406c8139025a 0x15e42c6862f027a)) (q (w 0x4e611781d703ce 0x1ac435786bf0036 0x141409886a70d72 0x1bc02181318366) (w 0x2e405a82968087 0x62a037c23703fa 0x152c38b80b58046 0x4f62df81f08173))) (q (q (w 0x95c05a83a10e2d 0x8c1db40b58172 0x58613b88b48173 0x35c180876b0ed2) (w 0x5fe055826a82cf 0x7b201ac0350201 0x6ce32781ab9046 0x4420fec46b0161)) (q (w 0x15a44b641118426 0x8de41a83b48427 0x199433d803b0d05 0x916336866f0cee) (w 0x1ce2124c3bb06f9 0x24c00d412f825e 0x84c3ae42578206 0x1fcc2bc820302be)))))) (q (q (q (q (q (w 0x7bc0eb81c50a76 0x6c045808900b6 0xe6c44583970aa6 0x16e3db80670792) (w 0x3402d821d0c19 0x4dc4a282a9055a 0x3dc3db806704ae 0x58c07480cb01e6)) (q (w 0xcda02dc00501ce 0x22e04481ef0b82 0x1eda079c0cb06a9 0x17a07bc21f0dd6) (w 0x6e409b80550242 0x1edc1cd844b00ce 0x14252802b073a 0xe6c383402b818e))) (q (q (w 0xe3410c800d0056 0x3ca015c97302c6 0x19409b81030112 0x25cc01580f1013e) (w 0x58c02d801b01ee 0xae00280e901ce 0x1560b282210a85 0x21ca02dc219090d)) (q (w 0x19644789c1010e 0xb14161813d0c01 0x1c14440678df6 0x17c1be4087822a) (w 0x6e2003c007010e 0xa22003c007022a 0xb8c189800b06fa 0x45419082ef05a2)))) (q (q (q (w 0x17c0ff4087800e 0x27e07c81150a26 0x8e408a81890059 0x3a648a80f881cf) (w 0xbcc11e89d91355 0x1c08a82cf11ae 0x21c07c845d013e 0x3440fa400781d2)) (q (w 0x10dc20e40878d2e 0x3a64618142813f 0x1de2078c11504cd 0x3ce546815513ea) (w 0x3de08a819b0705 0xc7423d805b021d 0x16e08a820108f6 0x2ec02d84fb0215))) (q (q (w 0xde41c181bd0722 0x17a02dc11505ca 0x5040da40f781ee 0x8e407a80e681f3) (w 0x99c0c4897a81cf 0x4541c182cf01ce 0xe0c23d805b01f2 0x3e40bd805903ee)) (q (w 0x4541c1832100b6 0x6e41c5828880b3 0x39e08a805b0016 0x2fc0d1818703b1) (w 0x5041d283e9069e 0x16c02c80e702f6 0x3dc08a83830642 0x174023852c80b3))))) (q (q (q (q (w 0x30c18f40bf80ce 0x133406d40c3836a 0xc1a085b281cf 0x170406e83350672) (w 0x3d603381ef02da 0xfa207bc067126d 0x16408a81bd071e 0xa4172831a81f3)) (q (w 0xe843b9402980b6 0x16e35f895102a2 0x1f7209ec05d0035 0xa6c149405380a6) (w 0x50e03381d08283 0x14ca0b2c0670a61 0x19c2d8417b80ce 0x6e6033852a8337))) (q (q (w 0x201a001c0670005 0x19c3e041bd80ce 0x76603382ea83a3 0x14b20fbc0670691) (w 0x19c42d41ff80ce 0x84e0338a528403 0x122211ec06714f5 0x19c1bd425780ce)) (q (w 0xee033803a84f7 0xbda00cc0670031 0x19c1b2429d80ce 0x48e03381228543) (w 0x75a033c0670271 0x2c01541398e0a 0xae14782028017 0x2232122c2450cf9)))) (q (q (q (w 0x9a161c3c30796 0x7540464027823a 0x1a9405d88a7072e 0x1cea08ec05f01e6) (w 0x544379878300ce 0xb2e1a884b6858b 0x1a0c16582c50f35 0x1a92162c77902ae)) (q (w 0xb14165c0f3072e 0x272162c11d0036 0x1a0c035814b0646 0x1ae046877902ae) (w 0x1543c688a30f35 0x6c047801f004e 0x55c341808d00d6 0xb140f388950f2a))) (q (q (w 0x1e8416587790e4a 0x114c0a4401f823a 0x6c1a18089066a 0x7c10482210f36) (w 0x7c42bc86230b7e 0xb143ca81d70382 0x1de439281570d06 0x554352839d0596)) (q (w 0x1a9200fc2cb0ef2 0x7e00f80f30f6e 0x59c41782510f85 0x12c3c6872503da) (w 0x13541e2875b01a6 0x236435280f3151a 0x7bc25a88de804f 0x9dc06b83710332))))))) (q (q (q (q (q (q (w 0xa4c023829480ab 0x23e0ab867c80d7 0x2c204ec3430751 0xb6414c40198032) (w 0x35e19e823a81a7 0x8bc4be80ed04d5 0x47c02f40ed8b1a 0xa7c0e6812281e7)) (q (w 0x75c00e834d0af2 0x476011806700e2 0x11f40be831d0955 0x1a7408e869f09b6) (w 0x6c347811b078e 0x1a6401181db042e 0x47e09286950d0e 0x281c14082a900e9))) (q (q (w 0xa8c00e41238252 0x4760118067023a 0x6c34781678236 0x1a6408f81230d3e) (w 0x49451686950d0e 0x276c1ef802101e6 0x214451f411f82aa 0x76e1ae832e8247)) (q (w 0x5541ef802100bd 0x95412681068533 0x9561f78a4e849b 0x1a9408d822f0145) (w 0x28e14d82b10d1e 0x1a641ea80dd0771 0xa8e08d86a30d0e 0x1a7c00d816707c9)))) (q (q (q (w 0xf7c343869900ea 0x8c4ed80a3024a 0x9b4151802280eb 0x47c351829900ea) (w 0x5541ef80210d2a 0x8ac34b402187ca 0x6e4203852e80eb 0x8bc0e381cd0972)) (q (w 0x58439d40a382e6 0x734100411f8e72 0x14f414a8315038e 0x2614134416183ae) (w 0x2ec551875c82cf 0x7bc12685e106ba 0x59a0dcc72d0772 0x6e41604167822a))) (q (q (w 0x48c13b86090552 0x48e03a80d10eee 0x34413683b901e5 0x3ce091872d00ea) (w 0x48e1608a3f1521 0x8c010814b01e6 0x794146829c81e7 0x115c3de80490406)) (q (w 0x65420d83ef0112 0x14f443d8269130a 0x7c429d85790b1a 0x73c1ba81ef03ae) (w 0x1d4068876d0e5a 0x6dc142801b0ee2 0x1260d3826d037e 0x1dcc133819f07f5))))) (q (q (q (q (w 0x1b741ba803b0446 0x1de43b881890eda 0x23a401d8772833f 0x1dc43b686dd0046) (w 0x8bc0cf41b98ef2 0x1cb415881b906ea 0x8c0a580490582 0x126079801b0042)) (q (w 0x8bc2c6816704cd 0xdd40eb82770446 0x6020b3c0d10eee 0x124c239830903ee) (w 0x140c3b984cd02ba 0x1db436e842108aa 0x13340ae41818ef2 0x67e2c780db08d2))) (q (q (w 0x1dbc4c281810821 0x22540cf83ef022a 0x1de40e081e70c96 0x3e621e80f88303) (w 0x8bc11682250301 0x6060d381870446 0x24e20bfc98502fd 0xa402c80f90016)) (q (w 0x59c0c0817f04de 0x8403a80d10036 0xac414d81890046 0x84396814b0582) (w 0x4e207cc04901e6 0xee41a78139930a 0x9b40df81b70e5a 0x344079804901f2)))) (q (q (q (w 0x6c01080750046 0x4e400d404993ea 0x3e601d877881e7 0xa409cc77101d6) (w 0xee43b686dd01e6 0x88400d87730e5a 0x59e10b821d0c12 0x1b743b8855701f1)) (q (w 0x14ba07cc7730eda 0x4740ec8213038e 0x6060118067045e 0x6041a980290891) (w 0x9dc139877701f2 0x1b74092801302ce 0x8fc06887730eda 0x27d439686090552))) (q (q (w 0x124110821d042e 0x8c01080750036 0xd4c04b84488027 0x75c0ca80ec8053) (w 0x1ddc07c80290302 0x1d4011827704e6 0x6c3b9876d0dba 0x3b6010872d047e)) (q (w 0x73c31585790199 0x10843b883ad02b2 0xa041a98029057a 0xa6396801b0ee6) (w 0x1dcc3b686dd0271 0xe3c18d40cd8e5a 0x3cc06680c300b2 0x68c07683b90052)))))) (q (q (q (q (q (w 0x344154872d0026 0x87410b89f50c12 0x49402482090442 0x6c01080750046) (w 0xa608a802c8027 0x225c044883506a9 0x8c068801b0726 0x8403a80130f4a)) (q (w 0x28b44fa88e48027 0x26c35f40138026 0xe5c00940218d8a 0x3940058182805b) (w 0x26e0ff83548093 0x1f8c02480c90201 0x4c33f80370506 0xab437a40498296))) (q (q (w 0x3bc0ea40cd8552 0x25144ca40ed8026 0x4c16087b701fe 0x39c28740ef8296) (w 0x176429e864b10fe 0x46c4fb8aa30bc6 0x23ec08440e79342 0xd741ce84ed0bea)) (q (w 0x3344fb860901ce 0xab42488a5d0bfa 0x3bc14d82b10552 0xb4009802301da) (w 0x39401840ef8092 0x96c1ad805e8063 0x75409b83d3016e 0xe404a839d0f6e)))) (q (q (q (w 0x96a01cc0c70fc6 0x22ec02f816b06b6 0x4dc1ce839b0242 0xc401c818500c6) (w 0x1882018c27f018e 0x19c01d850513fa 0x2684092802300de 0x5bc2d789f703d2)) (q (w 0xe6004800f001a 0x46c08e81db0511 0x16bc0b7803913aa 0x27dc0068009001e) (w 0x49401889a11452 0x884024814b0026 0x3e077801b042e 0x474073835d07d1))) (q (q (w 0x16bc0b789d50236 0x27dc00486090072 0x17f406689a11452 0xac415489730922) (w 0x85c00d800f0536 0x8c02480ef0442 0x1822007c125005a 0x1b2018c5f302a2)) (q (w 0xb043db80ff128a 0xc4009814b042e 0x4c016800f0cfe 0x2ec11b80b28073) (w 0x18e1de87708093 0xe400780430565 0x8bc150801a8087 0x54443a86a70d72))))) (q (q (q (q (w 0x264396406d8046 0x18c03680958d6e 0xf74426406d8046 0x740f7813b0b82) (w 0x12ac19d809510ea 0x85c011829b00da 0x3c016808d03f2 0x1b601c8043055e)) (q (w 0x4c0a8839d0041 0xe402182af001e 0xb4011809500da 0x10e01c829b001e) (w 0x940bc8005064d 0x43a012c4470386 0x134031406d88fe 0xe6c3db802500da))) (q (q (w 0xc41598037073a 0x1adc39681050536 0x4c00780430036 0xb415b82b50296) (w 0x224403140958072 0x26604687730d6e 0x104418686510f59 0x239c19987c70eba)) (q (w 0x2bc1f7876f130a 0x23404c884d06c2 0x25415781eb03f2 0x1dcc39681050036) (w 0xe4016800f0d6e 0xe7436140958086 0x1bc1f784110846 0x65c3e383570166)))) (q (q (q (w 0x1aec00d88e703da 0x1afc0098023015e 0x6cc031409982a2 0x7ac0fc808d0132) (w 0x21d414d802d055e 0x20d204cc1510d7e 0x1b4031804d103e 0x6c1cd87b7004a)) (q (w 0x87401b8283073a 0x21d404c80310566 0x3c009814b012a 0x10c01c829b005a) (w 0xe40fc87e8804b 0x1eda018c0250442 0x88401882b31072 0x3c0098039004a))) (q (q (w 0x11a40d5814e804b 0xaac046827d0956 0x52c11082c10536 0x9413f802d001e) (w 0xd5c05940318026 0x8408381ed0176 0xe6046815110ea 0xb1c08380bb0eb9)) (q (w 0x1cb408281ed003a 0xa6c01180390d6e 0x1afa01cc02d011a 0xe7401c404382a2) (w 0xe61558259049e 0x9fc007814b0582 0x18e0188013004a 0x92021c0430ee5))))))))) (q (q (q (q (q (q (q (q (w 0x3c01880130072 0x1261ae80488073 0x37c036c2550d75 0x22541de80490186) (w 0x7bc0f3803b0bc2 0x8c1ce80210d86 0x21d400d80310086 0x940a886b90d4e)) (q (w 0x3c016808d0026 0x30c03683e8812b 0x178444a83bd0092 0x1b0c0f781e70076) (w 0x21d402180230042 0x2340a886b90d4e 0xc404a8253073a 0x94007801b005a))) (q (q (w 0xd0c0a440218026 0x2b423481c10c46 0x9401c80210262 0x3c01880430412) (w 0x1eda010c063005a 0xaac09880ad0652 0x22410240398026 0xa940eb827b0af2)) (q (w 0x1cb40828039011a 0x8c010876d0d6e 0x3c0188209004a 0x3e031801b005a) (w 0x65429782130135 0x8140e681c70322 0x860eb85790406 0x1db4396867500ee)))) (q (q (q (w 0x82411f80230dba 0x9fc15482c10036 0xb4007888d0296 0x8433640258026) (w 0x8c0ab86770cca 0x6c01287bf047e 0x223415482c10412 0x4c13f802d001e)) (q (w 0xd400440258296 0x42018c0e50e12 0x223400980e30016 0xb02005c02d001e) (w 0xd614181010376 0xb400780ed1119 0x15bc0af87788073 0x179c325805f0aa6))) (q (q (w 0xe7447684150382 0xd40dd83e70536 0xe6c01e88bb0506 0x2234009814b09ea) (w 0x2c01c802d001e 0xc644f68778806b 0xe4257805f116a 0xe6c45d894504da)) (q (w 0x1edc14384150652 0x2c01a8101111a 0x4c016800f0296 0xf425589ce807b) (w 0x251408082870506 0x52c01a87b70652 0x40415d80130016 0x4c0a5800b006a))))) (q (q (q (q (w 0x7cc3948136806b 0x9401882ad0072 0xb4007888d0296 0x17a01ec013006a) (w 0x7c01c826d116a 0x394002839b1176 0xf41608287082a 0x9401a8031055a)) (q (w 0x3c009814b111a 0x3f41604005805a 0xdac17a85a2803f 0x1822018c02d001e) (w 0x87c10c86fd02ae 0x240068010806b 0x9401a80308013 0x57a006c02d001e))) (q (q (w 0x7a018c4ab0676 0xc4234814f0536 0xd40e085e70c96 0x3c00980050296) (w 0x58200fc025005a 0x27440ca85090426 0x26c4078877110c6 0x133c28284ef0812)) (q (w 0x7c443d81d70af2 0x1b7420384d90a5e 0x9a40e681fe8063 0xc43b789850656) (w 0x1634107820b0a5e 0x1cb403b81d70042 0x136400f86dd0cea 0x8e400d800d080e)))) (q (q (q (w 0x4c0028023018a 0x94016800f111a 0x9b406482c0801b 0x52c00280c5001a) (w 0x3c4468025006a 0x22006c013005a 0xac405082c10506 0x7e01a888d0296)) (q (w 0xc63bc81570d05 0xc4006839d0829 0x140628025003e 0xb4007888d0026) (w 0x7e1ce8012801b 0x2e00980e50015 0xd626c829f0495 0x840f38271044a))) (q (q (w 0xe636e876d0e5a 0x15e4102818f005d 0x6c104808903ae 0xb4c2a9808a805f) (w 0x3407d800b005e 0xab40a582c10036 0x9400280c50012 0x4c016800f111a)) (q (w 0xf618781a0805f 0x55c01cc0770071 0x1414011803d048a 0xbc008801b0412) (w 0x52c00482ad0582 0x1406280bd004a 0x7c20a800d111a 0xb400780130f6e)))))) (q (q (q (q (q (w 0x4601c86748013 0x8411e82710069 0x5cc10281e70cda 0x860eb85790406) (w 0xc1c008808902ae 0x105410481c10c7a 0xd2c02781c2805f 0xc1c1028021031e)) (q (w 0x7040eb863d0af2 0x460118011011e 0x260c09584cf01e1 0x2a5a010c5050842) (w 0x4ac20884cf00b2 0xd4249814e806b 0x81c0e289eb07de 0x225401081c3031e))) (q (q (w 0x91431e864b0af2 0x55c0e081d703ce 0xa6c0c3800b011e 0x8e401780110582) (w 0x8c0128505018a 0x2f400f841501f6 0xb4007888d000a 0x52c00980090036)) (q (w 0x105400889c7001a 0x2400d802f01f6 0x2f4006801f0026 0x8c016800f000a) (w 0x1407e801b0112 0x19c39640058026 0x2234092802300b2 0x1dcc3b686dd0016)))) (q (q (q (w 0x3c002801b001a 0x14c3964009805a 0x1e8c03b800b8ee2 0x19d2008c6750036) (w 0x44004876f0222 0x343b9800f0046 0x17a004c01b005a 0x199433680670586)) (q (w 0x23c00d81570cee 0x3400280310012 0xb4007888d024a 0xdc29c40058046) (w 0xab41548a09043a 0x1e3a004c1350296 0x36160822113da 0x52c0348a0904fe))) (q (q (w 0x32007c0090cfe 0x1832006c0090296 0x85c007894501fe 0x19fc006827f1412) (w 0x55434e40098012 0x55c33d40098012 0xd8a004c3bd0012 0x240c5400d86ba)) (q (w 0x46039801a801f 0xf2c35b401381c2 0x3e0078770803f 0xd52010c7b10eb9) (w 0x1594001807f022e 0x280c1358275033a 0xe0eb858d045e 0x81a012c0e1062d))))) (q (q (q (q (w 0x1ef2016c17302e2 0x38405a402f906a 0xd6123815c8063 0x1e0201bc0e100e5) (w 0x46445e4039860e 0x12601d8762807b 0x1cb2027c3470e2d 0x27d400a40538316)) (q (w 0x19e1e882d680c7 0x32c07080590029 0x8cc0fb858080b3 0xfaa034c243014a) (w 0x20438586c700c6 0x1b623480ae80c7 0x45413c82490369 0x1fe1a2823a80ef))) (q (q (w 0x52040c0dd028d 0xa44135408b852e 0x84c3af852e811b 0x11bc22b408f8236) (w 0x1c2c50140958396 0x7e1e1801e8133 0x22a04dc41f103d 0x1dda045c0cb01c2)) (q (w 0x57204ec799013a 0xe22050c407080a 0x2b616c80d30762 0x25c08a87af0705) (w 0x2060428080812f 0xe1a042c7fb0475 0x17c00a82d901c2 0x1cc438881ef0baa)))) (q (q (q (w 0x1b9452c86f2815f 0x1f7a059c17302ee 0xe5c11580990182 0x1caa04cc1e70a6e) (w 0x175429d809900c6 0x47c115406383de 0x18e03183970132 0x18c04cc7210029)) (q (w 0x18e0ad81ef0a76 0x4c00a40b580be 0x6a05ac0b50027 0x1c54388871d0002) (w 0x18c00380b50003 0xe5c38540638812 0x15434740b58022 0x152c03140558742))) (q (q (w 0x18c01b801480c7 0x41402e40638036 0x18c38880450d5a 0xe5404c40638036) (w 0x26603181ef0a76 0x56a05bc6e30e49 0x26400040bd8132 0x620480bd000e)) (q (w 0x57204cc3c10ca1 0x3a426681c500da 0xa9408a80310216 0x208c3ff8105021a) (w 0x1ab4044848d0a9a 0xdc02280b70e22 0x18c00d8099002a 0x2d400940018002))))))) (q (q (q (q (q (q (w 0x4a000c00102b6 0x1d3409e401380be 0x2aca009c013006f 0x1eca022c1ef0a76) (w 0x38400a8045073a 0x17e00080530022 0x44c36c80170005 0xc94216826b13e2)) (q (w 0x7bc29d816d03ea 0x5e11781e70a6e 0xb84268835903a5 0x7442da860b0336) (w 0x6c044805d01ae 0x1b643af875d11e2 0x38406e80450ed2 0x179c0008409002e))) (q (q (w 0x17c00981c10c7a 0x4e01b800100a6 0x1b9c1ae80330d6d 0x7a00bc22f10ca) (w 0x1de400d8089091a 0x32c0708015002e 0x44c00140178e5a 0x20400b81f5085a)) (q (w 0x75c29d862f0a7a 0x1cb436e81ef03ce 0x4c00084090eee 0x78c37b82148007) (w 0xae443187dd0322 0x16e42bd80f50616 0x35c0e88213022e 0x6c044802d00ba)))) (q (q (q (w 0xe0c58002802f 0x4c14b81030279 0x32c07080150006 0xe7434b40038022) (w 0x10241178016803f 0x15e40e085e7075e 0x7bc29d808103ae 0xe74347401780fe)) (q (w 0x34400a801f002e 0x4c00080e101b2 0x1a7a00bc0110006 0xb4c032869706b2) (w 0x19441c88329073a 0x34400a80bb0a16 0x4065805901c2 0xc009801b0112))) (q (q (w 0x6c044816d002e 0xc00083d68007 0xcb40bd89ae8003 0x7b444181cf09d6) (w 0x10dc42180288007 0x5e2f483828027 0x2e3ee80090015 0x80c3ee83f30145)) (q (w 0x75c2bc81e70c5e 0x7ec0a082c0803f 0x91c25c40298412 0xa43ee801f07e6) (w 0x6540c881d10bf2 0x14f41368091004a 0x44c29b862f0af2 0x79c0eb81990276))))) (q (q (q (q (w 0x52c204822f0126 0x1400a802301c2 0x27b4396401f8002 0x7c022c7350067) (w 0x15400a40538036 0x7c0298023000a 0xc0439540558002 0x8c070805500b3)) (q (w 0x1ce40008005002a 0x6b441a401f803e 0x38400f809309aa 0x400280150046) (w 0x54a00fc01b00a6 0x7440e381650bf2 0xbb403582930226 0x79c317822f003a))) (q (q (w 0x6540b881d70a7a 0x1c409d802a803b 0x6c00ec029003a 0x15e429e826d004a) (w 0x79c0eb81990a6e 0x1400a80e10296 0x10240008023045e 0xae11080508053)) (q (w 0x21d400f81570cda 0x16400080290e5a 0xa400a802301c2 0x7200fc001000a) (w 0x75c29e85790296 0x8bc070819904da 0x540f38537004a 0x1aba00ec023000a)))) (q (q (q (w 0xe84347814d078a 0x8c070830080a3 0xa400f80510e56 0x7e0008005002a) (w 0x1952004c0090ee1 0x80414e82130622 0x1ae40d4820d032a 0x45c048820310c6)) (q (w 0x14dc070813b020a 0x75c29e857903ce 0xa60e78005002a 0x298c048875f0091) (w 0x38409d811b0702 0x1952024c005002a 0x654160820104da 0xac41048211041a))) (q (q (w 0x12400588630ebe 0x4ec08d81170702 0x15e40f385370296 0x8c002801503ae) (w 0xd744c840538012 0x65400182ff077e 0x4ec08b811310c6 0x7bc2ea80090206)) (q (w 0x1400a81d70af2 0x7bc29d80e10f7a 0x10a001c005002a 0xa63de83cb0052) (w 0x6c00f84090005 0x1ef2001c0010046 0x7bc29d80e10092 0x20d2021c005002a)))))) (q (q (q (q (q (w 0xc3de804980a6 0x8c07081ef0a76 0x6c0008005002a 0x9ac14882068007) (w 0xc3416888d7031e 0x14dc070813b04f2 0x540eb857903ce 0x6c07087bd000a)) (q (w 0x540f7853b022a 0xb3400b4053800a 0x4002802300a6 0x352029c01f0006) (w 0x111417f82d313be 0xe040108193133a 0x1ef400d813b0236 0x3840f7853b0b82))) (q (q (w 0x400280150046 0x7c00181150036 0x27c168400380a6 0x63c1c386eb05a6) (w 0x4ec00588630412 0x7bc2ea800901c2 0x1400a81d70af2 0xc00d80e10f7a)) (q (w 0x1400a81ef0a76 0x4a004c0010046 0x25ac168400b822a 0x25c00b4013822a) (w 0x7c00080050012 0x1cd401980038006 0xf43de40098006 0x264419882d505b6)))) (q (q (q (w 0x6942f3853b0baa 0xac39581c103de 0x5401180e10012 0x21d4367872f000a) (w 0x439681570cda 0x287a001c01b0006 0x9c05987bd0076 0xf0c1e2805b0072)) (q (w 0x6c07081ad0782 0x7bc29d81c10c7a 0x8c00280150006 0xf4401740098002) (w 0x7bc29d80090086 0x5401180e10036 0x260018001000a 0xe8c0da813300ed))) (q (q (w 0x1a00bc0070786 0x227c1284027878a 0x240038017035a 0xc00f8001000a) (w 0xf0c32688968013 0xbe033802e8057 0x6c0f7853b0056 0x1400a802301c2)) (q (w 0xae00180090002 0xac003800b0025 0x26001801f0012 0xf0c093864f0e75) (w 0x2642005c3c50d5e 0xcfc30080f706be 0x29c4d983050232 0x2243de800b0e56))))) (q (q (q (q (w 0x1b3c39780e10036 0x70432580090e66 0x17842ea85c10a76 0x1400a800303de) (w 0x2439a80010046 0x9c333868e8017 0x4002800b002e 0x2e0048003003e)) (q (w 0x7bc29d802f0035 0x240058051000e 0x8c070801f0006 0x60008005002a) (w 0x1c7c2b18a590e49 0x1e32001c8790e3a 0x5c40cb877b0542 0xc11783c7138a))) (q (q (w 0x15e40f38537039e 0xf2c356400383ae 0xf62003c089091a 0xf1c4e289850dee) (w 0x179c0e78007045e 0x14dc0f7853b0382 0xc0eb857903ce 0x92003c001001e)) (q (w 0x54011801d032e 0x5942d04009800a 0x1f40528229054e 0x21a402681e10106) (w 0x1ec0588125064a 0x1b2c02787150e9a 0x75c29e81cf0e36 0x40f385370012)))) (q (q (q (w 0x21a442a89c48017 0x1c005822f078e 0x14f400185050012 0x79c0eb85370af2) (w 0xe00781cf0002 0x1e3bd803b0f19 0xa3410080a10f05 0x65c108820d04d6)) (q (w 0x45c05980071132 0x2c0c587728017 0x14dc0e0864b001e 0x3840eb857903ce) (w 0x14ec2d38083122e 0x802005c01b03de 0x265c009c211041a 0x1ae444c819704d6))) (q (q (w 0x20c00583cb0d76 0x245c2d388e3022e 0x5400780b901c2 0x14ec00d800300de) (w 0x15e40f3853703de 0x2e00083fb03ae 0x24400bc0070f0d 0x9a200ec1cf0656)) (q (w 0x22640cb820903be 0x5d414d8017003f 0x7409d812d009a 0x75c2bc81e70a6e) (w 0xa400bc0230296 0x14ec005802301c2 0xfec037801503de 0x6c001800f0002)))))))) (q (q (q (q (q (w 0x4b4034804c8017 0x1c54365807b064a 0x6c001800f0e9a 0x1d7c01d401d8016) (w 0x46c1c08a630db2 0x100c2008410804f 0x79c44a80070026 0x1e0e7830302ea)) (q (w 0x1c3b980570f35 0x51406e826300fa 0x14ec01381f5025a 0x20c009400783de) (w 0x65c195875f138a 0x46c08b83811132 0x79c29b81cf0f76 0x802013c1d70af2))) (q (q (w 0x4bc16e84030362 0xd740f182a7024a 0x9841f483030b42 0x98c12f807d03ee) (w 0x3740ba8223044a 0x4b4026814501b2 0x1c282802703ea 0x7bc31e853b0bc2)) (q (w 0x41fd801d0382 0x6c001800f039e 0x11b415340078016 0x1e1c0c6815113a2) (w 0x7c2fb85a10ede 0x15e4441850503ee 0x894116829b0a6e 0x7b400b835502ea)))) (q (q (q (w 0x4b402681e703ae 0x54011804901c2 0x2c003814b000a 0x3c000801b0006) (w 0x12e41bf836e8007 0xe7434f4007897a 0x7442dc830b133a 0x374068802d01ae)) (q (w 0x15e40f785c1027e 0x272005c11703ae 0xb241388247001a 0xc244be81c7035e) (w 0x1c1f981970656 0x74400585f90b96 0x45c089813f005a 0x75c2bc862f089e))) (q (q (w 0x38400a80dd075e 0x14dc117800300e6 0x6c02e801b03ce 0xb041588360800f) (w 0x9b40b483090412 0x19cc09f87b3038a 0x44413589c512fa 0x1eec1c0883510aa)) (q (w 0x79c29b801b0236 0x40be81d70af2 0x1c02e800b845e 0x1f52003c01b0006) (w 0x1ca006c2910026 0x4e02e81030116 0x23c138839d13e1 0xa440e3821104ca))))) (q (q (q (q (w 0x1b543d9832b0612 0x79c29b813f01ba 0x1b6400088550f76 0x20c00640178236) (w 0x1d7c00b816d04d6 0x45c3dd838110aa 0x15e40f385370236 0x4c02e800103ae)) (q (w 0x1e00d8007001b 0x27140e284650f6d 0x75c2bc80030016 0x5fc068807502fa) (w 0x26140128015045e 0x40f385370036 0x3400d800700ba 0x22001c3b70036))) (q (q (w 0x27b43c340078156 0x23419540098002 0x4ec004800b832e 0x6c011801501c2) (w 0xc00281e70a6e 0x3607080928013 0x1400a801b0012 0x2a004c0030046)) (q (w 0x1400a80e10276 0x14dc00d80930017 0x4004876f03ce 0x8c002801501c2) (w 0xf2c3c640038006 0x65c3bd88470542 0x46c4e2817110aa 0x14dc0e783c7045e)))) (q (q (q (w 0x40eb857903ce 0x2638b800f0036 0x118429784690069 0xa3c0e3897d035e) (w 0x192c29b8309038a 0x79c04481ff03b2 0x5fc4c287790382 0x1db408b801b007e)) (q (w 0x40be876f0dba 0x62c0048717045e 0x19fc09140138006 0x19d413681630442) (w 0xa94523897d0d6e 0x21c29d85370536 0x1de40f781e70516 0x4c00d803f130a))) (w 0xc0be822f0012 0x26000818b0e2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(1,16107962427),(2,1761313),(3,63225878405153),(4,123153020313632),(5,93695551315155562946371611),(6,47832447180826),(7,15705309290),(8,262166),(10,1753174),(12,20605366676720917908702815054700265506),(13,46),(16,123159932829723),(17,442401),(24,14697553943),(27,14630174752),(31,139104396075234),(34,16107962426),(37,6912925718),(48,13208891130522139811887),(55,124259512541298),(60,15100747862),(66,131947905368096),(69,986372988440338455),(72,247723820377620494),(73,3154329622),(74,13356005718149585920045),(77,1139543212648259760),(85,311),(86,103366958016205375263653902),(87,126458467860538),(95,117570065311063619559227415),(103,132507057873096),(109,134155586650226),(117,1139542662825025650),(148,136905372278899),(158,262170),(161,264949393471234821048244518918),(173,15100436534),(174,1711436585663037500),(178,1823976541990764550),(182,2147663886),(190,15436898419),(197,794656),(198,194621209362531),(207,940905462587521425004127207484),(210,5839044663),(222,1824007879146037254),(224,413),(232,1842004685469474822),(233,113652309244507547402813512),(235,432),(243,420),(246,416),(247,428),(250,2147696662),(254,4612203994514123972650),(265,1751932692922064902),(269,136905372311697),(282,11289920815357093109778),(299,34456525915544701768908806),(302,8634112117636982063142),(307,9298276030114096889970),(351,14630666326),(388,463901001410535438),(405,463901001343385614),(426,1745010702),(441,12470525977662262501394),(460,794641),(473,108207494967626950399967279),(498,83569393745953),(509,15705358563),(554,1135039612819210412),(581,9298244509318241452204),(619,6912663591),(667,3449143),(669,3514655),(677,15101288663),(694,14905446625006609326090),(700,3547439),(703,11326751249810657181730),(710,3547447),(711,129758144512172),(742,157233317150746),(746,3514711),(831,103365435662481),(868,68727262290027),(901,123705259122711),(989,126458467762203),(990,157233317101590),(1012,132506990280849),(1015,103914385932346),(1059,126454307012635),(1073,11142315338119445266446),(1082,85768417001505),(1089,3416427),(1098,3449191),(1140,9298280541963685331113),(1232,98967590600762),(1308,1396163716999208998),(1311,101166680875153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2207314 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x40c010808b0021 0x4f4004818b0e2e 0x24003801a8013 0x8540c68094800f) (w 0x7443c6857b0bf2 0x6440ca83cb0426 0x80c43188470f76 0x38409d800b0122)) (q (w 0x14dc0e78023002a 0x220c0eb857903ce 0x1ef4000800503da 0x3c00d81ef0a76) (w 0x540708003091e 0x240ab8023000a 0x1104067400f800e 0x88410d84550fd2))) (q (q (w 0x172c1b981d28027 0xb5410981d10c0a 0xe14089811b05b6 0x26c009878b034a) (w 0x2c3dd86790442 0x24431e85d50a6e 0x123c0e081ef03ce 0x8c002801501c2)) (q (w 0x3c000801b02ae 0x2409d8003000e 0x1400680148007 0x6c00180078046) (w 0x2ac00540038012 0xc3b780230036 0x6a001c0010012 0xe0048003000e)))) (q (q (q (w 0x1cb2003c1fd0031 0x95a004c003010a 0x20c03e800d8482 0x7d40b6826b04d2) (w 0x3ac33f89a0801f 0x1b22009c73b0fde 0x28fc00980db099a 0x28e4135826d0446)) (q (w 0x79c29b873307f6 0x5407087350002 0xf9443a8711000a 0x1cb400481570cda) (w 0x1c4439884d70006 0x50a009c0030002 0x8c4113800705be 0xecc135825d084a))) (q (q (w 0x1cc4367872f032e 0x225429b87330e22 0x384009801b03ce 0x1cd40048005002a) (w 0x1e00080030e22 0x38400a806f015d 0xc00083fb0e22 0x1c443988197001e)) (q (w 0x400181e70a6e 0x3600682688013 0x852004c0090035 0x2fc0d8857b0732) (w 0x22419583090392 0x1cb439886cf0766 0x123c0f388950e66 0x1c440008009000e))))) (q (q (q (q (w 0x26008801b0006 0x23a421083b304cd 0xaa415889a10916 0x88c1368a3f0582) (w 0x8840cb826b04d2 0x21d4070866d0036 0x52c002801502ae 0x14dc44a80070012)) (q (w 0x439883fb03ce 0x1e001872d0e22 0x65c041800d04d5 0x6f42b640098082) (w 0xc24395804703ba 0x40c09f808b0656 0x1b3c06e801b027a 0xc38880010e62))) (q (q (w 0x6a006c007089e 0x7d40b685370012 0x1c44000873103ce 0x15fa004c00d0006) (w 0xc2411a81dd0422 0x24c09d80a90656 0x65c13582690482 0x38439886cf0e5e)) (q (w 0x243888005002a 0xc0f385370e6a 0x67a006c01b0002 0xb0414d87ef00c2) (w 0x9a4111826d147e 0x192c29b889504d6 0x6c0cb81c103ce 0x384336800d0442)))) (q (q (q (w 0x1400a815710ea 0x439880090296 0x1c001872d0e22 0x7740b2856c8013) (w 0x4fc1958309008e 0x1b3c2e680d901ba 0x14ec003844f0e62 0xc388800103de)) (q (w 0x112006c0110036 0x4a439c400f8006 0x11a40ae89a1099e 0xb042c7829b0552) (w 0x14dc134826d147e 0x1cec0e081e70c96 0x6c01f8221032e 0x55c43a80e10cda))) (q (q (w 0x340a58005002a 0x1c004817d001e 0x1cb438880010e62 0x1e438540038006) (w 0xc0ad800301c2 0xc42a58014800f 0xdc07082be8013 0x4400180070012)) (q (w 0x3840258730800f 0x40028023002a 0x2c1e286ba8013 0xc0448355020a) (w 0x24011801501c2 0x400281d70b1a 0x1caa001c0070036 0x16343dd80ad0016)))))) (q (w 0x7bc0eb83550baa 0x4001801b0112 0x8c002801501c2 0xe) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h39 h55 h59 h61 h95 h96 h97 h108 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2207314 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1151 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u39 Z316 39),(R u96 Z1433 96),Z2788,Z3916⟩,⟨Z612,(R u39 Z1854 39),(R u108 Z3117 108),(R Z4025 u87 87)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2170,Z3560,Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1228 96),Z2647,Z3823⟩,⟨Z405,Z1508,(R Z2884 u55 55),Z3937⟩,⟨Z653,(R u98 Z1937 98),(R u63 Z3267 63),(R Z4047 u91 91)⟩,⟨Z953,(R u108 Z2267 108),Z3603,Z4167⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1290 18),Z2690,Z3860⟩,⟨Z471,(R (R u96 Z1658 96) u128 128),Z2947,Z3958⟩,⟨(R (R u15 Z745 15) u31 31),(R u39 Z2016 39),Z3375,Z4085⟩,⟨(R u82 Z1012 82),(R u110 Z2357 110),Z3686,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1349,(R (R Z2748 u119 119) u125 125),Z3895⟩,⟨(R u15 Z531 15),Z1770,Z2995,Z4003⟩,⟨Z814,Z2067,Z3495,Z4127⟩,⟨(R u18 Z1083 18),(R (R (R Z2456 u44 44) u46 46) u47 47),Z3739,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2594,Z3799⟩,⟨(R u39 (R u15 Z320 15) 39),(R Z1444 u91 91),(R Z2802 u114 114),Z3921⟩,⟨Z624,(R u39 Z1868 39),Z3195,(R Z4030 u87 87)⟩,⟨(R u82 Z907 82),(R (R Z2196 u47 47) u59 59),Z3577,Z4155⟩⟩,⟨⟨(R u65 Z128 65),Z1242,Z2656,Z3831⟩,⟨(R u1 Z423 1),(R u96 Z1538 96),(R (R Z2907 u119 119) u128 128),Z3942⟩,⟨(R Z694 u46 46),(R u110 (R u98 Z1948 98) 110),(R Z3290 u32 32),(R Z4054 u93 93)⟩,⟨(R u18 Z971 18),(R u108 (R Z2271 u106 106) 108),Z3633,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),(R Z2696 u114 114),Z3868⟩,⟨(R (R Z510 u66 66) u106 106),(R u34 (R u1 Z1669 1) 34),(R Z2963 u125 125),(R Z3982 u87 87)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2025,Z3458,Z4101⟩,⟨Z1027,(R u110 Z2364 110),Z3704,Z1027⟩⟩,⟨⟨Z287,(R (R Z1366 u31 31) u59 59),Z2753,(R Z3900 u87 87)⟩,⟨(R (R Z564 u79 79) u91 91),Z1799,(R (R Z3015 u106 106) u114 114),Z4009⟩,⟨(R u96 Z820 96),Z2077,Z3506,Z4131⟩,⟨(R u82 Z1103 82),(R (R Z2460 u44 44) u47 47),Z3759,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1189,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨Z353,Z1464,Z2871,Z3926⟩,⟨Z628,Z1898,(R (R Z3201 u46 46) u61 61),(R (R Z4034 u91 91) u93 93)⟩,⟨Z922,(R (R Z2222 u111 111) u123 123),Z3585,Z4159⟩⟩,⟨⟨Z172,Z1251,Z2671,Z3840⟩,⟨(R u65 Z441 65),(R u96 Z1542 96),Z2912,Z3947⟩,⟨Z714,(R u39 Z1971 39),Z3325,(R Z4059 u93 93)⟩,⟨(R u18 Z983 18),Z2294,Z3641,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1322 82),Z2706,Z3880⟩,⟨(R u15 Z518 15),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),Z2968,(R Z3986 u93 93)⟩,⟨(R u15 Z781 15),Z2053,Z3464,Z4118⟩,⟨Z1039,(R u110 Z2371 110),Z3719,Z1039⟩⟩,⟨⟨(R Z298 u66 66),Z1398,Z2767,Z3907⟩,⟨Z594,(R u108 (R u98 Z1827 98) 108),Z3084,Z4014⟩,⟨(R u18 (R u1 Z833 1) 18),Z2088,Z3538,Z4136⟩,⟨(R u82 Z1113 82),Z2499,Z3764,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 Z1223 96),(R (R Z2641 u119 119) u123 123),Z3810⟩,⟨Z401,(R (R Z1473 u31 31) u61 61),Z2877,Z3932⟩,⟨(R u15 Z633 15),(R u34 Z1906 34),(R (R Z3225 u125 125) u128 128),(R Z4042 u91 91)⟩,⟨Z937,(R u108 Z2257 108),Z3594,Z4163⟩⟩,⟨⟨Z185,(R (R Z1282 u91 91) u93 93),Z2680,Z3849⟩,⟨(R u65 Z450 65),(R u96 (R u95 Z1635 95) 96),(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨(R u15 Z725 15),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3335,(R Z4063 u93 93)⟩,⟨(R u82 Z1000 82),(R (R Z2302 u47 47) u61 61),Z3670,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u15 Z524 15),(R u39 Z1763 39),Z2978,Z3997⟩,⟨Z788,Z2057,Z3488,Z4122⟩,⟨(R (R Z1070 u87 87) u93 93),(R u110 (R Z2378 u106 106) 110),Z3733,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1414,Z2781,Z3912⟩,⟨Z605,(R u108 (R u98 Z1839 98) 108),(R (R Z3096 u44 44) u59 59),(R (R Z4018 u87 87) u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2106,Z3543,Z4140⟩,⟨(R u82 Z1120 82),Z2525,Z3774,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u15 Z317 15),(R u96 Z1437 96),Z2793,Z3917⟩,⟨Z618,Z1862,(R (R Z3119 u123 123) u128 128),(R Z4026 u87 87)⟩,⟨(R u82 Z901 82),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3566,Z4151⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2652,Z3826⟩,⟨(R u1 Z417 1),Z1509,Z2897,Z3938⟩,⟨(R (R Z670 u79 79) u93 93),(R u110 (R u98 Z1942 98) 110),(R u63 Z3269 63),(R Z4048 u91 91)⟩,⟨(R (R Z964 u87 87) u91 91),(R u108 Z2268 108),Z3613,(R (R Z964 u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),Z2691,Z3861⟩,⟨Z472,(R u34 (R u1 Z1663 1) 34),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z2019 39),Z3451,Z4093⟩,⟨Z1021,(R u110 Z2358 110),Z3688,Z1021⟩⟩,⟨⟨Z275,Z1355,(R (R Z2750 u119 119) u125 125),Z3896⟩,⟨Z542,Z1780,Z2998,Z4006⟩,⟨(R u96 Z815 96),Z2070,Z3496,Z4128⟩,⟨(R u18 Z1087 18),(R (R (R Z2457 u44 44) u46 46) u47 47),Z3741,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1185,Z2597,Z3800⟩,⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1452,(R Z2804 u114 114),(R Z3922 u87 87)⟩,⟨Z625,Z1877,(R (R Z3198 u46 46) u61 61),(R Z4031 u87 87)⟩,⟨(R u82 Z910 82),(R u108 Z2198 108),Z3578,Z4156⟩⟩,⟨⟨(R u65 Z129 65),Z1245,Z2664,Z3832⟩,⟨(R u1 Z424 1),(R u96 Z1539 96),(R (R Z2909 u119 119) u128 128),(R Z3943 u87 87)⟩,⟨(R Z695 u46 46),(R u110 (R u98 Z1949 98) 110),Z3317,(R Z4055 u93 93)⟩,⟨(R u18 Z972 18),(R u108 (R Z2273 u106 106) 108),Z3635,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1311,(R Z2697 u114 114),Z3873⟩,⟨Z512,(R u34 Z1723 34),(R (R Z2964 u123 123) u125 125),(R Z3983 u91 91)⟩,⟨Z777,Z2031,Z3460,Z4114⟩,⟨Z1032,(R u110 Z2365 110),Z3706,Z1032⟩⟩,⟨⟨Z288,(R (R Z1367 u31 31) u59 59),Z2755,(R Z3901 u91 91)⟩,⟨Z565,(R u34 Z1802 34),(R (R Z3016 u106 106) u114 114),Z4010⟩,⟨(R u96 Z822 96),Z2080,Z3521,Z4132⟩,⟨(R u82 Z1107 82),(R u110 (R u108 Z2472 108) 110),Z3761,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,Z1192,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨Z382,(R (R Z1469 u31 31) u61 61),Z2872,Z3929⟩,⟨(R u15 Z630 15),(R (R Z1900 u97 97) u103 103),(R u110 Z3220 110),(R Z4039 u91 91)⟩,⟨Z926,(R u108 Z2254 108),Z3589,Z4160⟩⟩,⟨⟨Z174,Z1259,Z2673,Z3841⟩,⟨(R u65 Z443 65),(R Z1551 u93 93),Z2920,Z3950⟩,⟨(R u110 Z716 110),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3327,(R Z4060 u93 93)⟩,⟨(R u18 Z985 18),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3644,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1323 82),Z2710,Z3881⟩,⟨(R u15 Z519 15),Z1746,Z2969,Z3991⟩,⟨(R u15 Z782 15),Z2054,Z3465,Z4119⟩,⟨Z1043,(R u110 Z2375 110),Z3721,Z1043⟩⟩,⟨⟨Z300,Z1402,Z2768,Z3908⟩,⟨(R u108 Z595 108),(R u98 Z1828 98),(R (R Z3092 u44 44) u59 59),Z4015⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3539,Z4137⟩,⟨(R u82 Z1114 82),Z2511,Z3765,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1224,(R (R Z2642 u119 119) u123 123),Z3813⟩,⟨Z402,Z1500,(R Z2880 u55 55),Z3934⟩,⟨(R u15 Z634 15),(R u34 Z1911 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4044 u91 91)⟩,⟨Z938,(R u108 Z2258 108),Z3595,Z4164⟩⟩,⟨⟨Z186,(R (R Z1283 u91 91) u93 93),Z2681,Z3854⟩,⟨(R u65 Z452 65),(R u96 (R u95 Z1637 95) 96),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u15 Z726 15),Z2011,Z3337,(R Z4064 u93 93)⟩,⟨(R u82 Z1008 82),(R u110 Z2307 110),Z3680,(R u82 Z1008 82)⟩⟩,⟨⟨Z244,Z1337,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u15 Z525 15),(R u39 Z1764 39),Z2990,Z3998⟩,⟨Z790,(R Z2059 u103 103),Z3489,Z4123⟩,⟨Z1076,(R u110 (R Z2380 u106 106) 110),Z3735,Z1076⟩⟩,⟨⟨(R u39 Z310 39),(R Z1415 u32 32),Z2782,Z3913⟩,⟨(R u108 Z606 108),(R u108 (R u98 Z1840 98) 108),(R u108 Z3111 108),(R Z4020 u87 87)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2109,Z3545,Z4141⟩,⟨Z1130,(R (R Z2537 u97 97) u114 114),Z3784,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R u39 (R u15 Z318 15) 39),(R u96 Z1438 96),Z2794,Z3918⟩,⟨(R u15 Z621 15),(R u39 Z1866 39),Z3177,(R Z4028 u87 87)⟩,⟨(R u82 Z903 82),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3574,Z4153⟩⟩,⟨⟨(R u65 Z126 65),Z1236,Z2654,Z3829⟩,⟨(R u1 Z420 1),Z1510,Z2898,Z3939⟩,⟨Z671,(R u98 Z1943 98),(R u63 Z3270 63),(R Z4049 u91 91)⟩,⟨(R (R Z969 u87 87) u91 91),(R u108 Z2269 108),Z3620,(R (R Z969 u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1299 18),Z2692,Z3863⟩,⟨Z486,(R u34 (R u1 Z1666 1) 34),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z2020 39),Z3452,Z4095⟩,⟨Z1023,(R u110 Z2359 110),Z3697,Z1023⟩⟩,⟨⟨Z281,(R (R Z1363 u31 31) u59 59),(R Z2751 u125 125),Z3898⟩,⟨Z547,Z1792,Z3004,Z4007⟩,⟨(R u96 Z817 96),Z2074,Z3500,Z4129⟩,⟨(R u18 Z1089 18),(R (R (R Z2458 u44 44) u46 46) u47 47),Z3756,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1186,Z2598,Z3801⟩,⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1453,(R Z2805 u114 114),(R Z3923 u91 91)⟩,⟨Z626,Z1886,(R Z3199 u61 61),(R Z4032 u87 87)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u108 Z2205 108),Z3579,Z4157⟩⟩,⟨⟨(R u65 Z130 65),Z1247,Z2665,Z3835⟩,⟨(R u65 Z434 65),(R u96 Z1540 96),(R (R Z2910 u119 119) u128 128),(R Z3944 u91 91)⟩,⟨Z703,(R u39 Z1959 39),Z3318,(R Z4056 u93 93)⟩,⟨(R u18 Z974 18),(R u108 (R Z2275 u106 106) 108),Z3637,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1316 82),(R Z2699 u114 114),Z3874⟩,⟨Z515,(R u34 (R Z1729 u2 2) 34),Z2965,(R Z3984 u91 91)⟩,⟨(R u15 Z778 15),Z2051,Z3462,Z4115⟩,⟨Z1037,(R u110 Z2369 110),Z3716,Z1037⟩⟩,⟨⟨Z289,Z1394,Z2757,(R Z3902 u93 93)⟩,⟨Z571,(R u34 Z1811 34),(R (R Z3017 u106 106) u114 114),Z4012⟩,⟨(R u96 Z823 96),Z2083,Z3524,Z4133⟩,⟨(R u82 Z1108 82),(R u110 (R u108 Z2474 108) 110),Z3762,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1208 u32 32),(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨Z391,(R (R Z1470 u31 31) u61 61),Z2873,Z3930⟩,⟨(R u15 Z631 15),(R (R Z1901 u97 97) u103 103),Z3221,(R Z4040 u91 91)⟩,⟨Z934,(R u108 Z2255 108),Z3591,Z4161⟩⟩,⟨⟨Z175,Z1260,Z2678,Z3845⟩,⟨(R u65 Z446 65),(R u96 (R u95 Z1633 95) 96),Z2922,Z3951⟩,⟨(R u110 Z717 110),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3328,(R Z4061 u93 93)⟩,⟨(R u82 Z997 82),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3651,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨Z521,(R u39 Z1751 39),Z2972,Z3995⟩,⟨(R u15 Z784 15),Z2055,Z3467,Z4120⟩,⟨Z1046,(R u110 (R Z2376 u106 106) 110),Z3722,Z1046⟩⟩,⟨⟨Z303,Z1403,Z2778,Z3909⟩,⟨Z599,(R u108 (R u98 Z1836 98) 108),(R Z3093 u59 59),Z4016⟩,⟨(R u18 (R u1 Z838 1) 18),Z2102,Z3540,Z4138⟩,⟨(R u82 Z1115 82),Z2512,Z3769,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u96 Z1225 96),(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨Z403,Z1506,(R Z2881 u55 55),Z3935⟩,⟨Z638,(R u98 Z1932 98),(R u63 Z3265 63),(R Z4045 u91 91)⟩,⟨Z940,(R u108 Z2259 108),Z3596,Z4165⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1287 u91 91) u93 93),Z2682,Z3858⟩,⟨Z459,(R u96 (R u95 Z1640 95) 96),(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u15 Z729 15),(R u39 Z2013 39),Z3339,Z4081⟩,⟨(R u82 Z1009 82),Z2320,Z3682,(R u82 Z1009 82)⟩⟩,⟨⟨Z249,Z1343,Z2736,Z3886⟩,⟨(R u15 Z529 15),(R u39 Z1765 39),Z2991,Z3999⟩,⟨Z795,Z2064,Z3491,Z4124⟩,⟨(R u18 Z1077 18),(R u110 (R Z2381 u106 106) 110),Z3737,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1420 u32 32),Z2783,Z3914⟩,⟨(R u108 Z607 108),(R u98 Z1841 98),Z3112,(R Z4023 u87 87)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2112 u97 97) u106 106),Z3547,Z4143⟩,⟨Z1132,(R (R Z2538 u97 97) u114 114),Z3787,Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u39 Z319 39),(R u96 Z1439 96),Z2795,Z3920⟩,⟨(R u15 Z622 15),(R u39 Z1867 39),Z3190,(R Z4029 u87 87)⟩,⟨(R u82 Z906 82),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3575,Z4154⟩⟩,⟨⟨(R u65 Z127 65),Z1239,Z2655,Z3830⟩,⟨(R u1 Z421 1),(R Z1526 u32 32),(R (R Z2906 u119 119) u128 128),Z3941⟩,⟨Z674,(R u98 Z1944 98),(R u63 Z3272 63),(R Z4051 u93 93)⟩,⟨Z970,(R u108 (R Z2270 u106 106) 108),Z3632,Z970⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1303 18),(R Z2694 u114 114),Z3866⟩,⟨Z497,(R u34 (R u1 Z1668 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3981 u87 87)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u39 Z2021 39),Z3456,Z4099⟩,⟨Z1025,(R u110 Z2363 110),Z3703,Z1025⟩⟩,⟨⟨Z282,(R (R Z1364 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨(R (R Z559 u79 79) u91 91),(R (R Z1794 u97 97) u103 103),(R (R Z3012 u106 106) u114 114),Z4008⟩,⟨(R u96 Z819 96),Z2076,Z3505,Z4130⟩,⟨(R u18 Z1094 18),(R (R Z2459 u46 46) u47 47),Z3758,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1188,(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1455,Z2859,(R Z3924 u93 93)⟩,⟨Z627,Z1888,(R (R Z3200 u46 46) u61 61),(R Z4033 u87 87)⟩,⟨Z917,Z2211,Z3582,Z4158⟩⟩,⟨⟨Z139,Z1248,Z2670,Z3837⟩,⟨(R u65 Z440 65),(R u96 Z1541 96),(R Z2911 u128 128),(R Z3945 u93 93)⟩,⟨(R u110 Z706 110),(R u39 Z1962 39),Z3319,(R Z4057 u93 93)⟩,⟨(R u18 Z981 18),Z2276,Z3639,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2700,Z3875⟩,⟨Z516,(R u98 Z1735 98),Z2966,(R Z3985 u93 93)⟩,⟨(R u15 Z779 15),Z2052,Z3463,Z4116⟩,⟨Z1038,(R u110 Z2370 110),Z3718,Z1038⟩⟩,⟨⟨(R Z296 u66 66),Z1397,Z2762,Z3904⟩,⟨Z593,(R u98 Z1826 98),Z3071,Z4013⟩,⟨Z830,Z2086,Z3525,Z4135⟩,⟨(R u82 Z1109 82),Z2488,Z3763,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u96 Z1222 96),Z2623,Z3809⟩,⟨Z400,(R (R Z1471 u31 31) u61 61),Z2874,Z3931⟩,⟨(R u15 Z632 15),Z1905,(R u110 Z3222 110),(R Z4041 u91 91)⟩,⟨Z935,(R u108 Z2256 108),Z3593,Z4162⟩⟩,⟨⟨Z184,Z1271,Z2679,Z3848⟩,⟨(R u65 Z449 65),(R u96 (R u95 Z1634 95) 96),(R (R Z2933 u59 59) u61 61),Z3952⟩,⟨Z718,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3333,(R Z4062 u93 93)⟩,⟨(R u82 Z998 82),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3661,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1331 82),(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z522,(R u39 Z1752 39),Z2977,Z3996⟩,⟨(R u15 Z786 15),Z2056,Z3472,Z4121⟩,⟨Z1048,(R u110 (R Z2377 u106 106) 110),Z3724,Z1048⟩⟩,⟨⟨(R u15 Z308 15),Z1404,Z2779,Z3910⟩,⟨(R u108 Z600 108),(R u98 Z1837 98),(R (R Z3094 u44 44) u59 59),(R (R Z4017 u87 87) u91 91)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2103,Z3542,Z4139⟩,⟨(R u82 Z1119 82),Z2513,Z3773,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u96 Z1226 96),(R (R Z2646 u119 119) u123 123),Z3817⟩,⟨Z404,Z1507,(R Z2883 u55 55),Z3936⟩,⟨Z651,(R u110 (R u98 Z1936 98) 110),(R u63 Z3266 63),(R Z4046 u91 91)⟩,⟨Z941,(R u108 Z2266 108),Z3602,Z4166⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2683,Z3859⟩,⟨Z460,(R u96 Z1643 96),Z2946,Z3957⟩,⟨(R u15 Z735 15),(R u39 Z2014 39),Z3341,Z4083⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),Z3684,(R u82 Z1011 82)⟩⟩,⟨⟨Z261,Z1344,(R (R Z2747 u119 119) u125 125),Z3889⟩,⟨(R u15 Z530 15),Z1766,Z2992,Z4000⟩,⟨(R Z803 u32 32),Z2065,Z3493,Z4125⟩,⟨(R u18 Z1081 18),Z2435,Z3738,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u96 Z1432 96),Z2787,Z3915⟩,⟨(R u108 Z611 108),Z1852,(R u108 Z3113 108),(R Z4024 u87 87)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2125 34),Z3553,Z4145⟩,⟨Z1141,(R (R Z2539 u97 97) u114 114),Z3789,Z1141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
