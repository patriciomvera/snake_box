import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2395259 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 15435874339) (lf 155659) (lf 155659)) (lf 15906349229) (lf 63227623530515) (lf 136904768684216)) (node (node (lf 11745222795) (lf 13825065027) (lf 11745222795) (lf 11745222795)) (lf 101167352135830) (lf 136903762043081) (lf 3359031)) (node (lf 118209782161559) (lf 630857) (lf 893029) (lf 3342691)) (node (lf 1859747) (lf 7315496973) (lf 132507057627309) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 1425498) (lf 10134610055) (lf 10134610055)) (lf 11216124826914660876304) (lf 5973385237) (lf 8658067553)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (lf 35737953443865) (lf 12765570287955625001034) (lf 3506497)) (node (lf 84628054252196339615170568) (lf 56630151012359) (lf 13208364209366475784230) (lf 3211631)) (node (lf 10846928731713944436742) (lf 100949364644900102929465414) (lf 111225898279995991999184976) (lf 10201022488))) (node (node (node (lf 1138699) (lf 12214640694) (lf 1138699) (lf 1138699)) (lf 92487031301390908245950482) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 10403111059) (lf 15435874394) (lf 10403111059) (lf 10403111059)) (lf 11584834534455804051482) (lf 68725987057741) (lf 3359055)) (node (lf 10537361555) (lf 4899528713) (lf 66528037642281) (lf 3342709)) (node (lf 7046766631) (lf 62127843434573) (lf 64329148424243) (lf 100066027552796))) (node (node (node (lf 7453250302387237781643) (lf 16107044922) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12685090997) (lf 66526426882121) (lf 3178789)) (node (node (lf 1237015) (lf 1876082) (lf 1237015) (lf 1237015)) (lf 68723570745373) (lf 12987084341976450695256) (lf 3440987)) (node (lf 1843357) (lf 50033081278475) (lf 1941707) (lf 3506557)) (node (lf 783720904639398026) (lf 114912858316945) (lf 136905641074869) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 933923) (lf 1335431) (lf 1335431)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 14020102025498824900668)) (node (node (lf 13892706439) (lf 1876035) (lf 13892706439) (lf 13892706439)) (lf 1515577) (lf 123709622493337) (lf 3522871)) (node (lf 12282159239) (lf 1745097) (lf 1941733) (lf 3457383)) (node (lf 1384611) (lf 14832771277) (lf 7449927759) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 15436464230) (lf 13355901063) (lf 13355901063)) (lf 132503030849705) (lf 16443416787) (lf 8658034753)) (node (node (lf 11879456905) (lf 14362034262) (lf 11879456905) (lf 11879456905)) (lf 94300641405253634983526424) (lf 12765561280206010400794) (lf 3195205)) (node (lf 14563877001) (lf 113812943986823) (lf 127008828350631) (lf 3457393)) (node (lf 127005338443943) (lf 100949364644899552838074382) (lf 111225898279994892218925104) (lf 117657945423896))) (node (node (node (lf 1812062219) (lf 12214747190) (lf 1812062219) (lf 1812062219)) (lf 1482805) (lf 118761685926086) (lf 3457297)) (node (node (lf 14161240211) (lf 1015898) (lf 14161240211) (lf 14161240211)) (lf 35738222026805) (lf 123709890863261) (lf 3490127)) (node (lf 51129237069845) (lf 14027399367) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 12416524455) (lf 62128917192783) (lf 1666395090623021106) (lf 113260167282716))) (node (node (node (lf 774704907479523466) (lf 548928) (lf 774704907479523466) (lf 774704907479523466)) (lf 34638441930803) (lf 53332287332377) (lf 3309861)) (node (node (lf 47830433718279) (lf 1876092) (lf 47830433718279) (lf 47830433718279)) (lf 4228341815) (lf 123709890961617) (lf 3318163)) (node (lf 10537345169) (lf 113813212455051) (lf 1859755) (lf 3408255)) (node (lf 7315234859) (lf 123709085573265) (lf 66528305946681) (lf 524323)))) (node (node (node (node (lf 89070240874630) (lf 1015843) (lf 89070240874630) (lf 89070240874630)) (lf 96768768655502) (lf 14228807826) (lf 1056863)) (node (node (lf 1187857) (lf 16643981379) (lf 1187857) (lf 1187857)) (lf 35737953558569) (lf 136904298930329) (lf 3506491)) (node (lf 7896026202252887867526) (lf 1876181) (lf 57731273482279) (lf 3211625)) (node (lf 1482921) (lf 8707854109071898132620) (lf 62129856946257) (lf 9664610320))) (node (node (node (lf 40133315338247) (lf 1425532) (lf 40133315338247) (lf 40133315338247)) (lf 1080961228892078224) (lf 16443482325) (lf 3162371)) (node (node (lf 1204243) (lf 126458199326806) (lf 1204243) (lf 1204243)) (lf 136901614297257) (lf 53332555817037) (lf 3342661)) (node (lf 32437539397651) (lf 127007486173319) (lf 127008761233574) (lf 3359091)) (node (lf 127005338427527) (lf 113813078204559) (lf 132506990739664) (lf 15369175064))) (node (node (node (lf 5033517067) (lf 548922) (lf 5033517067) (lf 5033517067)) (lf 3825639445) (lf 118211594469526) (lf 3277077)) (node (node (lf 29139004497941) (lf 131956428636256) (lf 29139004497941) (lf 29139004497941)) (lf 33539064504349) (lf 6510338127) (lf 3359063)) (node (lf 14832345243) (lf 14564335817) (lf 136904835915945) (lf 3539321)) (node (lf 15637815465) (lf 53331750395921) (lf 66528306159669) (lf 15369207836))) (node (node (node (lf 43431850270731) (lf 15033172032) (lf 43431850270731) (lf 43431850270731)) (lf 11437260579666835849238) (lf 66526963769369) (lf 3326247)) (node (node (lf 10268893331) (lf 15436054630) (lf 10268893331) (lf 10268893331)) (lf 11806492703664705601592) (lf 123709823844560) (lf 3473761)) (node (lf 123155772539024) (lf 5436448843) (lf 68727060930637) (lf 3539327)) (node (lf 7315365933) (lf 132506252353737) (lf 13872528070710125068344) (lf 13825761358)))) (node (node (node (node (lf 4764917767) (lf 1425472) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 6241820755) (lf 778303)) (node (node (lf 10035389090457605750796) (lf 123159127523406) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 66524279136281) (lf 52233044189267) (lf 3375425)) (node (lf 48929945346057) (lf 56630151028807) (lf 61029808136231) (lf 3244397)) (node (lf 1876149) (lf 61028331806791) (lf 62129856716849) (lf 10200834072))) (node (node (node (lf 756688309946753158) (lf 113261912113206) (lf 756688309946753158) (lf 756688309946753158)) (lf 63225878470707) (lf 48934106587159) (lf 3293443)) (node (node (lf 3422773267) (lf 14362312790) (lf 3422773267) (lf 3422773267)) (lf 833265998702641304) (lf 51133398294557) (lf 3162443)) (node (lf 50031738724379) (lf 1035941177416278150) (lf 62129454243881) (lf 3506547)) (node (lf 8486322021408760414342) (lf 114363102445710) (lf 132506722107568) (lf 136349643374616))) (node (node (node (lf 13624270987) (lf 15033172026) (lf 13624270987) (lf 13624270987)) (lf 93091568025198314593337364) (lf 48934106603545) (lf 3277083)) (node (node (lf 99516339626131) (lf 15436914790) (lf 99516339626131) (lf 99516339626131)) (lf 68723839311925) (lf 1843297) (lf 3490135)) (node (lf 1237135) (lf 15638012041) (lf 9150634525732254580904) (lf 3391869)) (node (lf 1342096881098178570) (lf 62128917192721) (lf 68727597867061) (lf 136349911810076))) (node (node (node (lf 113809185431687) (lf 16107044928) (lf 113809185431687) (lf 113809185431687)) (lf 101717107859607) (lf 119311441764505) (lf 3211569)) (node (node (lf 12282175639) (lf 16643981426) (lf 12282175639) (lf 12282175639)) (lf 581699) (lf 126459139874978) (lf 3162467)) (node (lf 811043) (lf 6241787981) (lf 13429788191944442740780) (lf 11678122000)) (node (lf 15906218155) (lf 8855446076609772716176) (lf 136905574121688) (lf 1335386))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436374118) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 63228026216531) (lf 68727329366109)) (node (node (lf 13892706443) (lf 14362001475) (lf 13892706443) (lf 13892706443)) (lf 828762948696850582) (lf 119311441666201) (lf 3408183)) (node (lf 12282159251) (lf 696397) (lf 958565) (lf 3359079)) (node (lf 368681) (lf 14027432139) (lf 1080994217999302828) (lf 113259361976336))) (node (node (node (lf 11208351879) (lf 15033811040) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 7852499029) (lf 8658067521)) (node (node (lf 11879456911) (lf 13825359950) (lf 11879456911) (lf 11879456911)) (lf 66524816023593) (lf 104575551798932480008470554) (lf 3522881)) (node (lf 10330573028832560988168) (lf 98531217785703672605851654) (lf 128108608643271) (lf 3285391)) (node (lf 10847144904496058220550) (lf 100948774286038799349235726) (lf 111225898279995991999184944) (lf 10201071640))) (node (node (node (lf 1812045835) (lf 15369420854) (lf 1812045835) (lf 1812045835)) (lf 100617462112403) (lf 119311441748167) (lf 3514795)) (node (node (lf 12013723795) (lf 16107044954) (lf 12013723795) (lf 12013723795)) (lf 11584834534455803985946) (lf 68725987057693) (lf 3408207)) (node (lf 10537361547) (lf 5973352521) (lf 66527500509225) (lf 3252619)) (node (lf 3825606697) (lf 44535523155985) (lf 1666395641519816786) (lf 10469457948))) (node (node (node (lf 15944059559947) (lf 933946) (lf 15944059559947) (lf 15944059559947)) (lf 16443187381) (lf 48934106505241) (lf 3195173)) (node (node (lf 30238247673875) (lf 16643981413) (lf 30238247673875) (lf 30238247673875)) (lf 95509714816837451367415836) (lf 12987084341976450695248) (lf 3473755)) (node (lf 1253521) (lf 12175202411205714526218) (lf 1941675) (lf 3539325)) (node (lf 1417261) (lf 123709085573321) (lf 134705476960436) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 1335410) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 118211795902611) (lf 14020102025498824769596)) (node (node (lf 113811198697607) (lf 15435874371) (lf 113811198697607) (lf 113811198697607)) (lf 35737953558581) (lf 136903762026649) (lf 3211577)) (node (lf 14429642887) (lf 1876169) (lf 2007269) (lf 3506535)) (node (lf 1417379) (lf 15906513101) (lf 1648379043718676558) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 16107552880) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 14295916693) (lf 8657969249)) (node (node (lf 114910844559497) (lf 123159664394326) (lf 114910844559497) (lf 114910844559497)) (lf 101717107974297) (lf 12765570287405265141786) (lf 3227973)) (node (lf 14564139161) (lf 127008023060679) (lf 127558852821190) (lf 3482023)) (node (lf 127005875314855) (lf 114912858300615) (lf 132507057856721) (lf 10201284632))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 3825639475) (lf 972895731106496662) (lf 3522833)) (node (node (lf 14161436819) (lf 15033213024) (lf 14161436819) (lf 14161436819)) (lf 35738222026797) (lf 121510263619740) (lf 3539279)) (node (lf 51131384569877) (lf 14564270279) (lf 136905372803303) (lf 3449251)) (node (lf 11342766217) (lf 53331750412305) (lf 2007157) (lf 117658213859356))) (node (node (node (lf 918828892453707914) (lf 13825065024) (lf 918828892453707914) (lf 918828892453707914)) (lf 30239992635415) (lf 66526426865689) (lf 3326245)) (node (node (lf 47832447000599) (lf 131956831289446) (lf 47832447000599) (lf 47832447000599)) (lf 35738356260921) (lf 15101305049) (lf 3375457)) (node (lf 15100780697) (lf 13893197963) (lf 1663147) (lf 3441023)) (node (lf 4094042157) (lf 132505178595473) (lf 66527500640313) (lf 1335360)))) (node (node (node (node (lf 1105927) (lf 1335420) (lf 1105927) (lf 1105927)) (lf 96218677297294) (lf 14363025554) (lf 1056831)) (node (node (lf 44533509398541) (lf 1015875) (lf 44533509398541) (lf 44533509398541)) (lf 35737953558553) (lf 136903761928345) (lf 3522875)) (node (lf 1253401) (lf 125358554317000) (lf 61029942616135) (lf 3309929)) (node (lf 1876137) (lf 1695823) (lf 62129856946225) (lf 136349106503696))) (node (node (node (lf 22541666230281) (lf 12214288438) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 16443416725) (lf 3187075)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 136901614297241) (lf 68725987057755) (lf 3162439)) (node (lf 50029725442067) (lf 127008023044231) (lf 1908841) (lf 3391859)) (node (lf 127005875298439) (lf 114363102478534) (lf 132506990739632) (lf 126454038577176))) (node (node (node (lf 11476770955) (lf 13825065018) (lf 11476770955) (lf 11476770955)) (lf 7852204085) (lf 1777753) (lf 3490073)) (node (node (lf 10182981059645284720658) (lf 15033319520) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 68723570860085) (lf 6376087639) (lf 3408215)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 136905372803273) (lf 3187075)) (node (lf 12416524425) (lf 62128917192777) (lf 68727329415253) (lf 126454307012636))) (node (node (node (lf 43431850270727) (lf 827456) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579116744491030) (lf 66526426767385) (lf 3244331)) (node (node (lf 100615582834835) (lf 16107061360) (lf 100615582834835) (lf 100615582834835)) (lf 11806492703664705601584) (lf 1859683) (lf 3490145)) (node (lf 319523) (lf 6241755211) (lf 68727060930605) (lf 83572547584016)) (node (lf 7315234829) (lf 132506252353681) (lf 13872528070709319761976) (lf 14362001443)))) (node (node (node (node (lf 9597689991) (lf 1425475) (lf 9597689991) (lf 9597689991)) (lf 35737416572945) (lf 7852433491) (lf 1720445433782452286)) (node (node (lf 10035389090457605750792) (lf 13825253454) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 35737953542169) (lf 51133398278219) (lf 3408193)) (node (lf 48932092846101) (lf 56630687899719) (lf 13208364209916567371846) (lf 3309933)) (node (lf 1026919682631073954) (lf 61028197556295) (lf 62129722695761) (lf 10939990040))) (node (node (node (lf 900812294115631238) (lf 117659958689846) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225610002451) (lf 12617996333166656897094) (lf 3326211)) (node (node (lf 5570256915) (lf 15033172058) (lf 5570256915) (lf 5570256915)) (lf 1116994424494424216) (lf 68725718605901) (lf 3195211)) (node (lf 50031738707987) (lf 1035945575462789254) (lf 66527500755017) (lf 3539315)) (node (lf 8486322024707295297670) (lf 113813011087502) (lf 1085497268139327664) (lf 10201563160))) (node (node (node (lf 11476885643) (lf 827450) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 53332287348809) (lf 3391773)) (node (node (lf 117108525703317) (lf 16107044965) (lf 117108525703317) (lf 117108525703317)) (lf 68723839311917) (lf 53332555800657) (lf 3539287)) (node (lf 10335993998) (lf 8560262142083443769480) (lf 9150666052578913616040) (lf 3416479)) (node (lf 96218878664843) (lf 101553901283135817486237712) (lf 68727329169461) (lf 10469998620))) (node (node (node (lf 11745239183) (lf 933952) (lf 11745239183) (lf 11745239183)) (lf 100617327796375) (lf 123709622509769) (lf 3162419)) (node (node (lf 14429659287) (lf 1015922) (lf 14429659287) (lf 14429659287)) (lf 614467) (lf 1876069) (lf 3195235)) (node (lf 1368227) (lf 7315529805) (lf 16175177933) (lf 100065222246416)) (node (lf 12685025453) (lf 1728595) (lf 136905574121656) (lf 15033172003))))) (node (node (node (node (node (lf 1138823) (lf 16107044899) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 50033618214931) (lf 68727329235005)) (node (node (lf 113811198697611) (lf 737347) (lf 113811198697611) (lf 113811198697611)) (lf 101167352037526) (lf 136903762043033) (lf 3424567)) (node (lf 14429642899) (lf 11953940565911115726914) (lf 1876195) (lf 3408231)) (node (lf 434221) (lf 14832738507) (lf 7584211047) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 1425509) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 14564368595) (lf 8658034801)) (node (node (lf 11879456909) (lf 136353267253326) (lf 11879456909) (lf 11879456909)) (lf 66524816023577) (lf 12765570287955625000986) (lf 3547567)) (node (lf 12416393367) (lf 118211393167559) (lf 128108608643239) (lf 3375473)) (node (lf 100617059377319) (lf 100949364644900102929465358) (lf 111225898279995991998988336) (lf 10201096216))) (node (node (node (lf 2885787659) (lf 126456051843126) (lf 2885787659) (lf 2885787659)) (lf 819754100241744018) (lf 119311441649815) (lf 3547567)) (node (node (lf 14161207443) (lf 933978) (lf 14161207443) (lf 14161207443)) (lf 11584834533905444192282) (lf 68725718491165) (lf 3440975)) (node (lf 85772310036618) (lf 7047159881) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 7046897705) (lf 53331750412361) (lf 1666395641519816754) (lf 10469507100))) (node (node (node (lf 24740957921293) (lf 16643981370) (lf 24740957921293) (lf 24740957921293)) (lf 16443220149) (lf 66526426882073) (lf 3227941)) (node (node (lf 47830433718291) (lf 16644874360) (lf 47830433718291) (lf 47830433718291)) (lf 4362592315) (lf 12987084341976450662480) (lf 3490139)) (node (lf 1843353) (lf 12175256454401242972170) (lf 15906463915) (lf 3359103)) (node (lf 3288703019) (lf 132505178595529) (lf 2039929) (lf 475171)))) (node (node (node (node (lf 1335435) (lf 16643981347) (lf 1335435) (lf 1335435)) (lf 96768768688294) (lf 14363033811) (lf 14020102025498287898684)) (node (node (lf 13892968591) (lf 16107044931) (lf 13892968591) (lf 13892968591)) (lf 31339772813337) (lf 136904298930377) (lf 3359035)) (node (lf 14429905047) (lf 1745101) (lf 1892455) (lf 3539303)) (node (lf 1482915) (lf 14027432077) (lf 1974385) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 1425522) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 14832836821) (lf 8657969217)) (node (node (lf 14027202705) (lf 14362124374) (lf 14027202705) (lf 14027202705)) (lf 136901614297269) (lf 1810525) (lf 3260741)) (node (lf 7969822186296669536392) (lf 127008023109831) (lf 127558852821158) (lf 3506545)) (node (lf 100617059360903) (lf 114912858300559) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 2885902347) (lf 12214829110) (lf 2885902347) (lf 2885902347)) (lf 4094074931) (lf 118761685926038) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 15369764960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738222026781) (lf 6510338139) (lf 3211601)) (node (lf 10478164998020038606868) (lf 15638012103) (lf 132506789404841) (lf 3473785)) (node (lf 15637749927) (lf 62127843434513) (lf 68727597867123) (lf 10469720092))) (node (node (node (lf 918828892453732493) (lf 14362001472) (lf 918828892453732493) (lf 918828892453732493)) (lf 11437260579666835947558) (lf 66526963769417) (lf 3162407)) (node (node (lf 47832446984211) (lf 15435972710) (lf 47832446984211) (lf 47832446984211)) (lf 35738222010417) (lf 15101305041) (lf 3408225)) (node (lf 15100780689) (lf 113263389532298) (lf 129757540335786) (lf 3473791)) (node (lf 3288702989) (lf 132506252353741) (lf 13872528070710125199448) (lf 1335363)))) (node (node (node (node (lf 1543626759) (lf 12215238710) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 1744981) (lf 909407)) (node (node (lf 44533509398537) (lf 117661569302606) (lf 44533509398537) (lf 44533509398537)) (lf 66524816023607) (lf 8265118743802991411352) (lf 3277117)) (node (lf 48929945346069) (lf 1630279) (lf 61029942616103) (lf 3342697)) (node (lf 1482925) (lf 44535523139655) (lf 62129856913489) (lf 9664692240))) (node (node (node (lf 40133852274697) (lf 12214337590) (lf 40133852274697) (lf 40133852274697)) (lf 32439284441139) (lf 9003002018649834406036) (lf 3227907)) (node (node (lf 1812127763) (lf 14362230870) (lf 1812127763) (lf 1812127763)) (lf 136901614280857) (lf 53332555816989) (lf 3342663)) (node (lf 32437539397643) (lf 1035945575865450695) (lf 66528037642343) (lf 3424627)) (node (lf 6715398561535624495238) (lf 936862535504150670) (lf 1085497268139327664) (lf 131951596797976))) (node (node (node (lf 10403045515) (lf 14362001466) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 53332287348821) (lf 3522841)) (node (node (lf 10182981059645553156114) (lf 136354475212896) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 68723570860077) (lf 6376087631) (lf 3424599)) (node (lf 1269911) (lf 14027399305) (lf 136905372803241) (lf 3219847)) (node (lf 15637881001) (lf 53331750363153) (lf 68727329415221) (lf 131951865233436))) (node (node (node (lf 96216999387275) (lf 1876032) (lf 96216999387275) (lf 96216999387275)) (lf 101717107957927) (lf 123709622509781) (lf 3309867)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 11806492703664705568816) (lf 13060754226330580041762) (lf 3514795)) (node (lf 352291) (lf 7315497035) (lf 68726792233005) (lf 85771570872336)) (node (lf 11879686315) (lf 8265082710607389065360) (lf 136905641238713) (lf 14362632278)))) (node (node (node (node (lf 11208302727) (lf 13825851470) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 6241853525) (lf 8658067577)) (node (node (lf 10035389090457605734408) (lf 15369617486) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 66524816023605) (lf 51133398278171) (lf 3440961)) (node (lf 10330573011789929414664) (lf 56630687948871) (lf 13208364209916567371814) (lf 3342701)) (node (lf 1368103) (lf 61028197556239) (lf 62129722499121) (lf 11678187544))) (node (node (node (lf 900812294652502150) (lf 12214550582) (lf 900812294652502150) (lf 900812294652502150)) (lf 63225878437907) (lf 12617996333166656897046) (lf 3350935)) (node (node (lf 10403094675) (lf 827482) (lf 10403094675) (lf 10403094675)) (lf 33539064487963) (lf 68725718605853) (lf 3244363)) (node (lf 50031738707979) (lf 5436416071) (lf 66527500754985) (lf 3277173)) (node (lf 1384489) (lf 1712209) (lf 64329148555347) (lf 10940022812))) (node (node (node (lf 13624369291) (lf 1876026) (lf 13624369291) (lf 13624369291)) (lf 12148170901) (lf 66526963769431) (lf 3490077)) (node (node (lf 810733705035423890) (lf 16108003440) (lf 810733705035423890) (lf 810733705035423890)) (lf 68723839311901) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 1286297) (lf 1663051) (lf 1941731) (lf 3441021)) (node (lf 11745468587) (lf 123709085573325) (lf 112434528969722038816768052) (lf 1425443))) (node (node (node (lf 13892722831) (lf 16643981376) (lf 13892722831) (lf 13892722831)) (lf 828762948696850582) (lf 136904298930391) (lf 3309875)) (node (node (lf 100615582834823) (lf 16644014200) (lf 100615582834823) (lf 100615582834823)) (lf 680003) (lf 827491) (lf 3228003)) (node (lf 1400995) (lf 5436448781) (lf 16175177901) (lf 9664151568)) (node (lf 11879686285) (lf 50033618231379) (lf 136905573990584) (lf 15033720928))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 97318524510351) (lf 63228026183699) (lf 14020102025498824900700)) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (lf 100617260679318) (lf 136904298930389) (lf 3506487)) (node (lf 118209782145171) (lf 1679561) (lf 1908965) (lf 3424615)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 7584211023) (lf 9664413712))) (node (node (node (lf 11208417415) (lf 1876142) (lf 11208417415) (lf 11208417415)) (lf 97318524493969) (lf 14832804051) (lf 8658034785)) (node (node (lf 14026940557) (lf 13825441870) (lf 14026940557) (lf 14026940557)) (lf 66524279021593) (lf 12765570287955624935450) (lf 3178821)) (node (lf 12416393353) (lf 127007486189767) (lf 128108608413863) (lf 3441009)) (node (lf 96218610196615) (lf 100949364644900102929432590) (lf 111225898279995991730552880) (lf 113259898847256))) (node (node (node (lf 5033271307) (lf 131953610063926) (lf 5033271307) (lf 5033271307)) (lf 98968060313746) (lf 118211661586583) (lf 3383707)) (node (node (lf 12013756563) (lf 16643981402) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 123709890928797) (lf 3457359)) (node (lf 1286173) (lf 99135754527527676485877768) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 11879653543) (lf 44535523123217) (lf 1666395641519685682) (lf 10469531676))) (node (node (node (lf 42333143965709) (lf 1015866) (lf 42333143965709) (lf 42333143965709)) (lf 1499191) (lf 66526963769429) (lf 3260709)) (node (node (lf 30238247673863) (lf 1015909) (lf 30238247673863) (lf 30238247673863)) (lf 4362592311) (lf 12987084341976316444752) (lf 3539291)) (node (lf 1843345) (lf 13893214411) (lf 1859787) (lf 3383707)) (node (lf 3020251149) (lf 132506252353743) (lf 66528306077785) (lf 1335354)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 96768768688270) (lf 117661972979858) (lf 1056879)) (node (node (lf 7600842263877932630150) (lf 933955) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 66524279136309) (lf 123709622395033) (lf 3391803)) (node (lf 118209782145159) (lf 1876173) (lf 61029942616163) (lf 3178857)) (node (lf 1417385) (lf 15906611405) (lf 62129856946281) (lf 131951059927056))) (node (node (node (lf 13745036271623) (lf 16644423800) (lf 13745036271623) (lf 13745036271623)) (lf 797232803100295312) (lf 16443449557) (lf 8657838145)) (node (node (lf 7674638247921714299016) (lf 15369683030) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107875993) (lf 53332555817045) (lf 3293509)) (node (lf 1269787) (lf 118211393151111) (lf 127558852591782) (lf 3539313)) (node (lf 127005875364007) (lf 114912858267791) (lf 132506789224625) (lf 10201374744))) (node (node (node (lf 5033385995) (lf 524346) (lf 5033385995) (lf 5033385995)) (lf 4094107701) (lf 118761685827734) (lf 3227925)) (node (node (lf 15944596496403) (lf 126458870415456) (lf 15944596496403) (lf 15944596496403)) (lf 68723839311931) (lf 6510338135) (lf 3162451)) (node (lf 10478164998020038606860) (lf 13490512009) (lf 136904835915977) (lf 3506553)) (node (lf 12416589993) (lf 62128917192781) (lf 66528306159701) (lf 123155772080156))) (node (node (node (lf 1171471) (lf 737344) (lf 1171471) (lf 1171471)) (lf 11437260579666835947542) (lf 53332287234073) (lf 3309863)) (node (node (lf 47832446984199) (lf 136354877866086) (lf 47832446984199) (lf 47832446984199)) (lf 96718788228421268288241712) (lf 15101272273) (lf 3440993)) (node (lf 15100747921) (lf 1679437) (lf 1941613) (lf 3506559)) (node (lf 7315267629) (lf 132505178579089) (lf 13872528070710125199416) (lf 13825064995)))) (node (node (node (node (lf 2617434119) (lf 1425466) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 5973385299) (lf 909375)) (node (node (lf 10035389073414974177288) (lf 13825163342) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 66524279136297) (lf 9150593986187708924056) (lf 3350935)) (node (lf 31337759301641) (lf 47834058006599) (lf 61029808365639) (lf 3178861)) (node (lf 1876141) (lf 61028331806795) (lf 62129856913457) (lf 85772107743256))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 63225878454323) (lf 1761367) (lf 3260675)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 136901614182553) (lf 68725718605909) (lf 3457353)) (node (lf 50029725442059) (lf 963883583378350214) (lf 62129454243913) (lf 3473779)) (node (lf 8486285992611741450374) (lf 114363102478478) (lf 132506990543024) (lf 10201481240))) (node (node (node (lf 11476787339) (lf 737338) (lf 11476787339) (lf 11476787339)) (lf 7852171285) (lf 66526426882133) (lf 3244315)) (node (node (lf 86321931657363) (lf 15033401440) (lf 86321931657363) (lf 86321931657363)) (lf 68723570860061) (lf 6376054863) (lf 3473751)) (node (lf 1269903) (lf 15638143177) (lf 8855486620552901755048) (lf 3375485)) (node (lf 1400875) (lf 62127843385361) (lf 68727597867093) (lf 10469916700))) (node (node (node (lf 113809185431691) (lf 15435874368) (lf 113809185431691) (lf 113809185431691)) (lf 101717107957911) (lf 136903762043093) (lf 3326251)) (node (node (lf 10268893319) (lf 16107143280) (lf 10268893319) (lf 10268893319)) (lf 11806492703664571351088) (lf 13060808269526108487714) (lf 3539297)) (node (lf 417827) (lf 5167996941) (lf 13429734148748914294828) (lf 10939924496)) (node (lf 11611234445) (lf 8855378520966094717072) (lf 136904835801273) (lf 737315)))) (node (node (node (node (lf 13355786375) (lf 14362722390) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 7852466261) (lf 8658067569)) (node (node (lf 9731956873) (lf 126457662455886) (lf 9731956873) (lf 9731956873)) (lf 66524279119897) (lf 50033349713947) (lf 3473729)) (node (lf 10330573028832560988180) (lf 47834057990151) (lf 13208364209916567142438) (lf 3162479)) (node (lf 56628540153895) (lf 61028197523471) (lf 62129454063665) (lf 100065759117336))) (node (node (node (lf 900812294652559497) (lf 123157516910646) (lf 900812294652559497) (lf 900812294652559497)) (lf 92484965266054652776169490) (lf 12617996333166656798742) (lf 3449251)) (node (node (lf 12013707411) (lf 1876058) (lf 12013707411) (lf 12013707411)) (lf 11584834534455804051498) (lf 68725987057749) (lf 3342667)) (node (lf 10404224881745549475850) (lf 5973286983) (lf 66528037642313) (lf 3309941)) (node (lf 3288670247) (lf 53331750412365) (lf 64329148555315) (lf 11678220316))) (node (node (node (lf 13624500363) (lf 15435874362) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 53332287348761) (lf 3522845)) (node (node (lf 954862087519248530) (lf 933989) (lf 954862087519248530) (lf 954862087519248530)) (lf 68723570810909) (lf 12986944728738600517712) (lf 3391835)) (node (lf 1286289) (lf 50033081294923) (lf 15906660523) (lf 3473789)) (node (lf 11745452171) (lf 132505178595533) (lf 112434676557187076642734132) (lf 1425571))) (node (node (node (lf 113811198713999) (lf 1015872) (lf 113811198713999) (lf 113811198713999)) (lf 101167352135846) (lf 123709622509721) (lf 3391797)) (node (lf 118207768879239) (lf 811075) (lf 860261) (lf 3309923)) (node (lf 1466531) (lf 7315628109) (lf 15906480301) (lf 9664200720)) (node (lf 15906250925) (lf 63228026200147) (lf 1121530463204868280) (lf 1876003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23fe3bc821f1031 0xf242c384d10741 0x16142c3889e9203 0xbe417f851a9207) (w 0x5cc0bc851c920b 0x24261a88312920f 0x242e1dd8349076d 0x243641485851055)) (q (w 0x2352487c7670e05 0x1eca488c8cf0a6a 0x1d9c34c491388e2 0x234423887b4922b) (w 0xf841db491791ea 0x1914351491980fe 0x233a48dc2f50d47 0x1d22489c8ef1226))) (q (q (w 0x247e34e891d8e96 0x24863a4874b0e4d 0x87c17a49238b4e 0x120e2418312924b) (w 0x1d24493c74b0ddd 0x17c4495c4e51253 0x24be29a85ec925b 0x24c632387650c35)) (q (w 0x1baa499c7670e89 0x1d9c3b249358ece 0x24e630d86eb126f 0x243c3a2493b89ca) (w 0x24fe3b3868c927b 0x1ba433449418dd6 0xc144a1c1870d5e 0x1c263208708928b)))) (q (q (q (w 0x186c49bc9370e89 0x25264978585128f 0xa02499c9330d01 0x7342ad494b8512) (w 0x253e01083b8929b 0xee44a8c3831211 0x25563b3872492a7 0x1c623a7c6430e9d)) (q (w 0x15e433289578e86 0x255c3554959830e 0x24ba2bcc3050af2 0x87c1ec89239246) (w 0x1f524abc5350b0a 0x186a4adc8c3096a 0x19143b8495d8ede 0xb343ea495f8c36))) (q (q (w 0x258e1ec84e492c3 0x20ca4b2c08d0421 0x22a24b3c2e505ce 0x22ea4b4c4cd099e) (w 0x25a64b488ab09a6 0x25ae172808d102d 0x205a4a9c9530775 0x17ac2d3496d85ca)) (q (w 0x1c9417a84e50bd7 0x23024b7c6990dd6 0x19ea4b8c8a9065a 0x904330867b8ea6) (w 0x4340ad4241830e 0x25d614a826c92e7 0x25de1a685270ab1 0x16ca4bcc2cf05dd))))) (q (q (q (q (w 0xf24bdc5b90716 0xd44227401d803a 0x2554381497d8692 0xce41ef83128e07) (w 0x96c12249558692 0x25fe49f8698848b 0x16c24c0c54b0b65 0x1d0c327498387ce)) (q (w 0x261621289508c9f 0x1bb24c3c1af0a59 0x424c4c7590eb6 0x23441c498b8fea) (w 0x191c3ab498d902a 0x264617282f2931f 0x1a844c9c6f50de5 0x1b1a4cbc4e3132b))) (q (q (w 0x1bd436449998e56 0x1a1631f86848d93 0x266e3ac875b0d35 0x1d9c36e499d85e6) (w 0x1a424d0c6eb133f 0x1d6c34749a38c86 0x268e4d186e48d1f 0x424d2c62311ad)) (q (w 0x267c3ab47f98ff2 0x26a64cb82f2934f 0x26ae46484d31171 0x424d6c8130021) (w 0x1ff400849af8fd6 0x1f9e3f380108ffb 0x199a4d8c1410286 0x34c0c386510e46)))) (q (q (q (w 0x26d619683b29367 0x1a223b5c76b0c35 0x11e4241495f92be 0x208404688968907) (w 0x135426b88a8936f 0x226404688229373 0x26f61ee83129377 0x20f24dfc87510d6)) (q (w 0x22fa4e0c83b09a6 0x23224e1c8af09a6 0x1a024e2c8d7099a 0x24cc13849c78ece) (w 0x1d3e3a785f09393 0x1a624e5c91f0be1 0x273e13889cd938e 0x1b524e8c6430d0d))) (q (q (w 0x1d9c36849d38e96 0x1f8e3f180108da3 0x1b123a7c74f0db1 0xa5445b49d593a6) (w 0xa1a4ebc86d1076 0x117442549d9835e 0x1baa4edc83f1076 0x1d6c3ac49dd8da2)) (q (w 0x278624285fc93bf 0x20fc438829511a9 0x1a2c3aa866293c7 0x2340ad468b830e) (w 0x190c37984e293cb 0x279e046820e8c87 0x1fd645787f50335 0x66a4f4c6a70609)))))) (q (q (q (q (q (w 0x21aa409c8e91026 0x19aa4f5c8790b0e 0x250a31ec1870c7a 0xbca335c30504a2) (w 0x20c4d74943932a 0x5ec0bf828693db 0x27c6040815a93df 0x20624f6c9ed10d5)) (q (w 0x27d643589f3811a 0x1e9a4fbc68f0d05 0x1b024fcc79d011a 0x27ee37586c18ece) (w 0x1d6c36f49fd874e 0x12944ffc6d30dbf 0x188c30e887c9403 0x6a42a6852e9407))) (q (q (w 0x147c38486d6940b 0x20aa504c43f140f 0xe9a505c8290a96 0xf741db4a0d93aa) (w 0x44189808506d2 0x28460d7852e941f 0x17c509c1af0425 0x2141dc83b70676)) (q (w 0xb3c16687da942b 0xbcc48a8764942f 0xb343e94a198c36 0xb344314a1b90be) (w 0x100c43d4a1d8fae 0xb744184a1f90de 0x14d428f4a218f7e 0xaa634582a89447)))) (q (q (q (w 0x42345c7df0021 0x162450649ef93de 0x21b44358877087e 0x22542c488b0941b) (w 0x1fc63f88010944b 0x25ea06fc25d01bd 0x15fc2b64a27844a 0x28a61b381dd0aff)) (q (w 0x11e4515c40b0899 0x28b60bd81b688f3 0x16dc2d983530ab1 0x28c612f8246945f) (w 0x17ea3b7c6f50edd 0x16e2519c5070a16 0xfe251ac35106ae 0xee41dd83510706))) (q (q (w 0x19063208728946f 0x1ca640f845d105d 0x1f3c46b84bd1175 0x14241c585829473) (w 0xc2418683f89477 0x248649085f2947b 0x1cc239ac74b0e69 0x28fe34c87678ece)) (q (w 0xbc2520c1cf045d 0x29163058a439336 0x1cc2523c99b0c15 0x24a42734731931e) (w 0x182c31f875c931f 0x4140084a498e92 0x25042734a4b8216 0x29364ef874689cf))))) (q (q (q (q (w 0xb02527c69905e1 0x22ea528c2f112fe 0x18c2529c89909aa 0xc3308a558ea6) (w 0x11c42f84a57830e 0x1cce3ad873294b3 0x18c631986310005 0xee2319c3490675)) (q (w 0x17342e34a5b8052 0xeec31983b694bb 0x1a043238a4e8c67 0x5f4109468184e2) (w 0xa543dc4a4f82f6 0x25fc1614a5f8526 0x298e149883294c3 0x294c26684d1112d))) (q (q (w 0x29961f2831294a7 0x299e30c82390589 0x182a322c6450d25 0xa6452c46938b9a) (w 0x263e238898f14b3 0x13e2534c0e102b5 0x1d5a27cc1810a0a 0x75c1614a6b927e)) (q (w 0x191e32382130d1a 0x84a346c5350be5 0x2942536c19d03ae 0x29be30c8611059a) (w 0x9b2490c9210b4d 0x8e453749f793ee 0x29ce11c85c894e3 0x29d617889cd04dd)))) (q (q (q (w 0x6e253bc1c7041d 0x83c10981c7004e 0x29ee02d821294f3 0x29f60088a4f0fbd) (w 0xee253fc2390581 0x191415f4a8187ca 0x2a162b785b09507 0x2302543c2150b71)) (q (w 0x1b3a544c8cf099a 0xc1420486a70ea6 0x1ae63a986b88813 0x13c2367c5cd114d) (w 0x2343454a8b87ce 0x8541084a8d8112 0x18643088924951f 0x2a4623285f2924b))) (q (q (w 0x1a32549c8ff1055 0x27cc0ad468d8c22 0x2a5e4f983b6952b 0x21ba54cc29910f9) (w 0xc4a54dc86d09a6 0x11d423d8a9d86ce 0x2a861d684f1153f 0x113419284750625)) (q (w 0x11d454e4aa388a2 0x324228844d064a 0x2a840ad805d0022 0x2a6c08687eb10ea) (w 0x2a961a583389543 0x21ba553c451089a 0x2aae4358aa989aa 0x2aaa556c05d02b5))))))) (q (q (q (q (q (q (w 0x13344374aa19542 0x1740648010955f 0x11ec192844e9563 0x13c41d5844e9567) (w 0x2a8c1898425084e 0xe145504ab59566 0x2aac0868875156a 0x2a8654d8aaf10e2)) (q (w 0x10944a880230771 0x2a6c015844f08a2 0x21ac43a8aa1004e 0x6b440c4aa19552) (w 0x1c1e3a58706956f 0x4345548a9510d5 0x724140474b9536 0x2340638a95945a))) (q (q (w 0xedc086886b13da 0x2a8c19683dd0e96 0x2adc550887508a2 0x2a6c0868aa910d6) (w 0x1d2e43784cd10e2 0x65415d82470501 0xf9c2ab82310bf2 0x83c1db84750852)) (q (w 0x21d440c81a5141e 0x1fac4358ab31542 0x5940b389af00b6 0x2adc3a580c913da) (w 0x21c454d810d1552 0xeea507c86f099a 0x27b45078ab9865a 0x2adc5508a9b0192)))) (q (q (q (w 0x283e3a58aa910d6 0xa040e489b5036d 0x23420580cb137e 0x1d2c507815b13da) (w 0x21bc26688711566 0x2a8454d87eb021a 0x6de554886b156e 0x1d2e43583e3137d)) (q (w 0x17ba4dfc2d70f89 0x172c14c85351392 0x374300843510fa 0x6e40c881c9039a) (w 0x41419687a310ee 0x11240b2816101c2 0x21d430c86111546 0x6dc41a819d0fd6))) (q (q (w 0x29da4e4ca9b08ea 0x13b44e44a0f80b6 0xe4c3a583e710f2 0xac22549c987ba) (w 0x1d2c23a89c9004e 0x11424e4c3931536 0xc4a550c0270056 0x2abc4384ab7885a)) (q (w 0xeda4e4c9c9155f 0x1fac0dd8abb811a 0x2a6c4e489b5036e 0x8c01583b4957b) (w 0xed655589c9157a 0x26d455d80890375 0x1354435874b076e 0x6dc54d87eb10de))))) (q (q (q (q (w 0x21ac04489ec9393 0x6e4507815a93db 0xcb422389af0376 0x21ac4f683bb0056) (w 0x2724205886f09aa 0xed40db8a9b0fd6 0x2a8c43843b5955e 0x2ac44378367099a)) (q (w 0x83c02f8a4b02b6 0xed454d87eb10ea 0xcb40dd81b9038e 0xac0db8a9b0fd6) (w 0x17342fc887c836f 0x6dc55541bb8b96 0x6dc1d88aaa836f 0x102c54e41b7876a))) (q (q (w 0x13544358a4b08a2 0x440db887510de 0x2a6c3f583b500b2 0x21c45258ab28763) (w 0x2a6c3f584cd06da 0xec44378307076a 0x112a1d8c3b500b2 0xee43a5840b08ea)) (q (w 0x1354266886b10e2 0x6dc54d8a4b10de 0xec63f580110762 0xec2225c1950461) (w 0x2aa443583b506d6 0x26164c2844e8763 0xed454d88751542 0xee41d88027036e)))) (q (q (q (w 0x2aac1d88023036e 0xec61098818836f 0x16c42db81d10ab1 0x27261b38aaa876b) (w 0x283e23a847b0625 0x21c254ec05d06d9 0x134c266886d156a 0x21d44e48a9d10de)) (q (w 0xa6414288349393 0xcbc2284a9d8512 0x27264e4815a9563 0xc4a55ec3e70b6d) (w 0x27cc4e44abf891a 0x2b060c782ba9393 0x2aaa561c0871031 0x283c22749c99392))) (q (q (w 0x27244f983ba9557 0x27ce43784d510d6 0x178a562c4270625 0x2b1e2fc860104c6) (w 0x21bc26a8a9710d5 0x11942f849c99392 0x4402d83b0952f 0x6dc4f983af0fd6)) (q (w 0x2a8c205815b1392 0xebc3a58875065e 0x272443583dd13e6 0x27265578aa91536) (w 0xec24f9c7eb1495 0x6dc1db83b180be 0x1fac525810513da 0x21bc26a886b1392)))))) (q (q (q (q (q (w 0x14cc2e585f89553 0xa242998600955f 0x17f40ea85569593 0x6dc1d84acb8bf2) (w 0x27b43f58a4b0776 0x135443589c9020a 0x1c0c28f43b190de 0x185430887038b4e)) (q (w 0x73c0e88600959b 0x84410981db0462 0x2b460db8819159f 0x10d43a485cb0bdd) (w 0x13b40b080dd0c7e 0x8c42d381910e4e 0x84410981db042a 0x21f414c85351032))) (q (q (w 0x6dc30a861115a2 0x1d2c1de87a313da 0x21ac1f3887907d2 0x376266887109aa) (w 0x21da0dbc1df0425 0xec4223832d01ba 0x20d4554874b08ea 0x434525810501f6)) (q (w 0x1354266886b10e2 0x3764e487eb10de 0x2a6a1d8c159076d 0xf8c4de40dd81ba) (w 0x1c9e04683ba8c7f 0x262a3a4c3e70765 0xa1a3a5c7f909a6 0x1e6c00847eb952a)))) (q (q (q (w 0x227426a88be8f37 0xc52a86a6937b 0x135446349c9860a 0x62400849ed914a) (w 0x29561f883128313 0x2a562fc850b158d 0x2a6e41e84d51071 0x2aa63d384d50f55)) (q (w 0x26e444b84d31129 0x2b4e29985fa95a3 0x2b5640e84d7103d 0x2b5e42a84d310ad) (w 0x2b6645481390f95 0x2b6e45884d31181 0x2b7640f84d31041 0x2b7e3d484d30f55))) (q (q (w 0x2b8640a82930f39 0x2b8e45984d31185 0x2b9640e84d11045 0x2b9e310862f10fd) (w 0x1382574c34b066d 0x1bd439649439286 0x17e40ea85fc95d7 0x2bbe29484f895db)) (q (w 0x17c2578c2430501 0x173449bc61b126e 0x2bd649c84e095e7 0x128457bc6df0ed1) (w 0x133431084b30c36 0xd7c1b089c895f3 0xd4c1a4852e95f7 0x2bfe23e844c95fb))))) (q (q (q (q (w 0x2c0631182dd05e1 0x272e31489cb05e1 0x74c00f834f0079 0xf62a585b8803f) (w 0x74e21f89dd09c9 0x101620283fd1391 0x123e24784890625 0x854581c5330b71)) (q (w 0xa9417a85f3160b 0x2afe2438abe960f 0xc4a52ac3ed14a9 0x2c2651a85b30b02) (w 0x2544189838b0ad9 0x24ac2f9495186a2 0x1142495c53508e2 0x12cc2534b0b865a))) (q (q (w 0x29de53b8212961b 0x2c3e02e8055076d 0x1294588c9a109c1 0x170c37a87389627) (w 0x1a5c35f4b158dca 0x2c5e00183630c76 0x9ba379caeb0de5 0x274436c495f92be)) (q (w 0x1db63b6861a93a3 0x1b1e1d486c70e56 0x1b5636a892709c1 0x14b2493c3c90b41) (w 0x1392575c1ab0a9a 0x71c5164b19878a 0x186c3b786d89637 0x2c763b4861a8edf)))) (q (q (q (w 0x2bd258fc4c315e9 0x1d6c3b44b218966 0x181c3b4c61b0eb2 0x1ac635883049647) (w 0x1d643ad86ed09c1 0x2c964cd860c8eb3 0x138a593c2cf05e2 0xb3c40b4b29877a)) (q (w 0x1372596c8191657 0x1b623b2c765126a 0x19143b846d98dea 0x2cbe30d82c5126b) (w 0x2cc637b86a31601 0x1132344c6a50d11 0xeca599c4490052 0x17f259ac3b7004a))) (q (q (w 0xb5c1604b378566 0x2cee01483ba9673 0x2cf61e581630ef1 0x2cfe59983390891) (w 0x2cd61d98b350675 0x2d0601580290509 0x13c25a1c2b10c01 0x25b440c4b4588fa)) (q (w 0x2d260b087be968f 0x28b25a5c947125d 0x2d3613f8281004e 0x2b2a5a7c9a109c5) (w 0xe2c2784b518852 0x5bc3ce4b53871e 0x1be43a986a696ab 0x73c14246a7860a)))))))) (q (q (q (q (q (q (q (w 0x2d66062828096af 0x154429681c90c01 0x6ae0d5852c96b7 0xcda355c6ab0609) (w 0x2d76295852d0056 0x2536295894d0a61 0x292a5afc54b0bf1 0x2c0440c47df8fbe)) (q (w 0x2d861b38b349497 0x20625b1c3130c7e 0x7342ab4b659442 0x1de25b4c60116cf) (w 0xc125b5c3cd02da 0xa9417846af8d5e 0x2dbe0f7857896db 0x15225b8c9290bd9))) (q (q (w 0x152628d85210382 0x186a5b9c47d167d 0x27f427247658eca 0x1b9637a86e493fb) (w 0x1b7249ac9350c35 0x24345a546dd922a 0x2cfa48ac8291056 0x2b965728ad508ea)) (q (w 0xb02598cb3109c1 0x24e42714935926a 0x186c57b84a49273 0x2d2e29985b295ef) (w 0x17b2480c31d1201 0xcb42244b758a66 0x2de62a585b096ef 0x725bdc315074d)))) (q (q (q (w 0x2fc06f401d8396 0x72e0bf824681bf 0x178a0dac17b0369 0x5f40f042478a16) (w 0x6e60bd81b883c3 0x155a2f1c50712ed 0x141c2ad45578a0e 0x160e28485828ab7)) (q (w 0x9122acc5070ab1 0x5fc518424582fe 0x28c60418a8c92ef 0x24ba0ecc17503b1) (w 0x13fc2a2492f8c4a 0xd9617d83648a8b 0x151a1b1c2fb06c5 0x140c2ef454789fe))) (q (q (w 0x177628185dc8bbf 0x68211fc177047d 0x14042bb41a182e6 0x68e0b981a28aef) (w 0x13d2191c2f90645 0x5e427b44f582f2 0x3d607a847889ef 0x6da23cc62714b1)) (q (w 0x133458641b78102 0x258e315896294b3 0x25d24bcc2e512f1 0x293c53c497585ce) (w 0x5de0bb8240949f 0x2a72120c62912ad 0xbec58b4957854a 0x263e313898e94f3))))) (q (q (q (q (w 0x2bea0e9c4cf03a5 0x18bc4a14a8d85f6 0x2a762668b209287 0x2c4a202c2fd0809) (w 0x189c4954afb899a 0x2c361728b269257 0x28324b7c62912dd 0x2045674a0d81ba)) (q (w 0x18e631c8002959f 0xa31dc63b0005 0x18dc00146358c6a 0x18de33081868007) (w 0x61a330c663030d 0x199c0c346638cca 0x61e33481868ccb 0xc1212cc67f04b1))) (q (q (w 0x1ab418246678d52 0xd1e35b8346860b 0x162a334c7210b15 0x1dc430d458b8e3e) (w 0x196e3ad865a8c37 0x192212cc75b04b1 0x1cac1a346498e56 0x194e37a8652868f)) (q (w 0x192a32ec6f50cb9 0x1a9432a464b8d4a 0x197e352865e8cab 0x1aca33fc7530df1) (w 0x1d4c33646a58ea6 0x162e3a9858a8cdb 0x1aea354c7550df5 0x1d5433046ad8eaa)))) (q (q (q (w 0x199e3aa86668cc3 0x18d2359c7430df9 0x1d0c33146358e86 0x1aae3a186aa8cc7) (w 0x1992001c7230005 0x1c8c18246658e46 0x18e63748638860b 0x19c2357c6e90d5d)) (q (w 0x1a5c33b46718d2e 0x18ee34b863a8cef 0x420bdc17b0021 0x604008418d831a) (w 0x5f60be80108303 0x420bfc17f0021 0x1fb4008418b8316 0x1ade40180108d2f))) (q (q (w 0x4235dc80b0021 0x1ef400846e9900e 0x1be640780108deb 0x66a008c7770021) (w 0x340cd40098012 0x3e007819a801b 0x13da0cdc2ff09e9 0x13f40cd44f585fe)) (q (w 0x13d627e84f48337 0x25e227bc1cd0bc5 0x1450a45e38c46 0x1bf63108a9c8df7) (w 0x2ce238fc3150765 0x43440a47218272 0x912395c2e90e47 0x8c143424584ee)))))) (q (q (q (q (q (w 0x34004817e84ef 0xb3c54989908e87 0x1d5609c8a6e8ea7 0xb34178475b854a) (w 0x129409c87be8ee3 0x2c023bbc4ad0992 0xe3c2db47bd854a 0x200e31188188fdb)) (q (w 0x2512403c2a505e9 0x2c6a29dc53b0a7a 0x202e140827f0212 0x203e00380c50fd5) (w 0x12aa4bcc9310d31 0x2ddc40e4a1593fe 0x2c4e16d863c953b 0x2c5e47f8a2105e5))) (q (q (w 0x4e430689a7094d 0x60258dc2d7097a 0x2db2590c1090206 0x2c941794b27859e) (w 0x2df64bc82f49673 0x17ca5bfc6991321 0x14cc5c0c2f5123e 0x2e0e2db85b1042a)) (q (w 0x3400780090d15 0x2e1e0038144970b 0x252a5c4c4bd1691 0x85459c4b8b8466) (w 0x152c2d885b90ade 0x41c087868a9673 0x170c3988606971b 0x2e3e4ef860a8e63)))) (q (q (q (w 0x16240398321074d 0x2e4e2038a8c9723 0x2a725cac9a70949 0x2a764108add09aa) (w 0xb5c09c8b950c15 0x2c725cbc817172b 0x2d1c16b8b8f971e 0x2e662e6890d102e)) (q (w 0x17345cbc403172d 0x205a5cdc82d105e 0x24c25cec60b05ae 0x2ddc40e8587168e) (w 0x1d5c5cc8b9b103e 0x20bc2e6882b173a 0x17ba5ccc4ad105a 0x14d43ce88150532))) (q (q (w 0x2a8c41480fb021a 0x2e6456e8a9d15ca 0x20ac5ce875d123a 0x1efc213842d095a) (w 0x20bc2e68821098e 0x209c1898831105a 0xed42b083b09733 0x207a1d8caa307ce)) (q (w 0x131c3df84ad172e 0x20b441785cd1042 0x2e5e41383131062 0x1c8a395c72b102d) (w 0x191439587210472 0x205c16b860b0ec6 0x26641d447238b9a 0x2e5c391844c8753))))) (q (q (q (q (w 0x1efc213842d095a 0x20b44178821098e 0x1c8e41383131062 0x2b7454e83b115c9) (w 0x109c2168b990e46 0x292a1d8c8270626 0x4e425286e70d46 0x1c8e1448817168e)) (q (w 0x182c39085c10949 0x1d5c34786df0e57 0x4e416b8931163a 0x2e5e2be85b69497) (w 0x1c845ccc5c10c15 0x1a6434d893f13be 0x1c8c16b881905e2 0x12b41448817168e))) (q (q (w 0x208426387bf1062 0x10c41d885fd105a 0x1c8e4138313085a 0x1a2c5cdc36b076d) (w 0x2b2c1f381051462 0x2a74572844d1666 0x10c41d8872315ba 0x209c189842d084e)) (q (w 0x1c8e0b383f68763 0x12f416e899d0c15 0x1ef43ce499d8b9a 0x23fc3b1816f0d46) (w 0x12f416e899d0c16 0x10f23dec5cd1032 0x8c0bd4a9d81d6 0x292652485f095cb)))) (q (q (q (w 0x2e762e684bd05ba 0x1c6a5cfc5cb0b85 0x7c45d0c5770d5e 0x1c4638885449747) (w 0x288458084bd148d 0xa942e681610f7e 0x2e9628b85c2948f 0x1643454ba78876)) (q (w 0xec439184f09753 0x2d245ce88308e47 0x5943ce8465054a 0x291c4184bab9032) (w 0x20640b2879d168e 0x29e2523c82d105e 0x291c4104bad86ea 0x2e5625e8b94948f))) (q (q (w 0x2ebe2b985711289 0x2ec615282cf1395 0x209c18984870e45 0x152c5ae4723948e) (w 0x2ed61fd844c9767 0x182a5dbca4b102d 0x17f42e58bb99712 0x206416782f10512)) (q (w 0x2d1c49886990eae 0x291c4138313090e 0x2ef62be85b29777 0xbc434d89df1771) (w 0x18041448819059e 0x2ee65af854b0b96 0x2ee441485891775 0x1c8c5a3881d102e))))))) (q (q (q (q (q (q (w 0x291c4138313090e 0xa242e585fc8e47 0x20c25ddc60b1773 0xb3c50c47238e46) (w 0x12f409c872a977f 0x267c4ef8b490e57 0xbcc34c869b127e 0x20ac40c88ff059e)) (q (w 0x20c45a383e9102e 0x13c441687231516 0x209c18984870762 0x2082391c821148e) (w 0x169a5e0c81d09aa 0x277c320860b155e 0x12f4179869b0d3e 0x23fc3df88311442))) (q (q (w 0x186441081611032 0x13c41f483bd0c2a 0x2f042438a8b1056 0xc4c1d88a470e46) (w 0x32c40743b1904e 0x1e72407c4110e47 0x5ac40c88ff100e 0x1efc3518a4782da)) (q (w 0x2abe2c387bd0c36 0x1efc10a899d1031 0x13c41c784c90b6e 0x20c4557882b07da) (w 0x208440e83b1168e 0x1282557c82d105e 0x942284b15962a 0x17b429985b09783)))) (q (q (q (w 0x1aba5e1c6e1123a 0x66c25086ff096e 0x10ec2e1839b062e 0x1d1436887671262) (w 0xed4299850d0bda 0xdbc2bd8bc30b62 0x26425e2c4030b9a 0x209c5c24bc7842a)) (q (w 0x12841ca84dc970b 0x274c36f89930876 0xe563b58b1d12ba 0x1bb421d839909b9) (w 0x2f2637086df13a6 0xe6c26e89dd0875 0xe545e484a1072e 0x161c1e48764872b))) (q (q (w 0x2f260e285448ecb 0x2f2e22680fb0f39 0x11321cac4030729 0x2f3e1fd8bcd81f6) (w 0x2e125e8c4f30b91 0x277c3034bd3845a 0x206447f896e97ab 0x11c43df879d02d2)) (q (w 0x264c27184e5096a 0x161c1e4895d1262 0x3142084bd7905e 0xcac5ecc44f0892) (w 0x182c0f8857697b7 0x2cf42714bdd8c0e 0x2f7e38c8576967b 0x264c2388b3d0f39))))) (q (q (q (q (w 0x2a1259ec82f12ba 0x2f862f686070a66 0x2c5259ecb3d15e9 0x1abc37f819b179e) (w 0x206c4128397077e 0x2d925e7c58908a6 0x1bb44ef860b02ba 0x20c42e68bcf09c6)) (q (w 0x2cf4394846708da 0x2d9641784710f3a 0xffc0e286670e21 0x247425085ed0be2) (w 0x1c463ab875d133e 0x2f0c35583ff0941 0x181c5ee856f0e32 0xe5c1e283bf0e22))) (q (q (w 0x1c462e68589077a 0x1c742a2830117b9 0x714127863d0e2a 0x182c2f685f103e2) (w 0x1bbc4ef891d0c0e 0x173438884dd0dda 0x1f7440d88251062 0x16245eb882b105e)) (q (w 0x20c22a2cb65167a 0x14aa2a2c5450966 0x3ec227432b8656 0xd341a485b08e23) (w 0x16dc1a985b2967b 0x2f0e17a881896cb 0xe822a2c5451059 0x18ea5e7c37906e6)))) (q (q (q (w 0xe9c1d0804b002a 0x17b45e485f097af 0x2f8e1e4893a9793 0xd925f2c6ff0335) (w 0x12e1d383a10096 0x2dba1b2c3c909c9 0x14d42d085a706fe 0x2f9e18a844e96df)) (q (w 0x2f222a2c5451041 0x1c525e4cbdd0602 0x1d6430547158c7a 0xbc44ca84e097d3) (w 0x1abc38d8bdc97d7 0x14c41a6852c8e37 0x2fbe166894297db 0xbd25f8c333089d))) (q (q (w 0x31c1404bf38d32 0x129415e860a97eb 0x1cd436f89df0b8e 0x178a5fbc76b163a) (w 0x16ea5fcc21d0546 0x2eac4104bfb8ade 0x207c2a28823105e 0xc7421d4bab905a)) (q (w 0x2c5e58b881897fb 0x2c5c5aa8a2116d9 0x1682523ca471032 0x291a1e0c3c10ae2) (w 0x20ac2c3861b0d46 0xfc41f683b0948f 0x15ec5c14b1789e2 0x283c23f879d054a)))))) (q (q (q (q (q (w 0x209c58b845309de 0x20bc2a288231756 0xc241a48bd896ab 0x208c5aa8a4696db) (w 0x291e41788190a8a 0x2fea5aac30917b5 0x17bc30382150a66 0x1a8c48e89df05ea)) (q (w 0x162430d876b163a 0x1e741528b551052 0xc1c18484cb02d6 0xe4c27584ed155e) (w 0x17342a288231756 0x12b44178831105a 0x277c595860a8a8b 0x15144158587163a))) (q (q (w 0x20b42e68a47095a 0x151640c8831105e 0x2f82523c3fb0b8d 0x170a557c9df123a) (w 0x172c2fd4b2b8336 0x277c178860b0512 0x138c37b86ed0d46 0x76259ccb39077a)) (q (w 0x2fc25d5c6630ce6 0x42c2274bdb8216 0x2ce62a58b3897c3 0x12e02586b913d1) (w 0x14b4295802b0369 0xa1412d81ca97e3 0x4240d98bff850e 0xa2422985fc8367)))) (q (q (q (w 0x300e082868a9803 0x2dea602cb33089a 0x2dee0ad844f00de 0x16c40e78bd307e9) (w 0x154c1894bd38b66 0x120423b8312980f 0xcae2a7832a9813 0x302e295834b16b9)) (q (w 0x124e249848b0625 0x2d7c606c431158d 0xe244844c0f8a96 0x154c5634909885a) (w 0x15ec2d84c118612 0x30560e78b849827 0x264260bc2cf05e1 0x8cc1414c19859e))) (q (q (w 0x18e433742838512 0xd4c5634c1b8342 0x23fc60c4c1d8612 0x15f45c248ff9032) (w 0x18042f08bd3056e 0x152c5af8c11158e 0x16242c388291056 0x2b1a60fc393104e)) (q (w 0x20a4415830d0a96 0x209c2c48587183e 0xf245eb8440983f 0x2d7c546882b063e) (w 0x170c2e485cb0172 0x100c3ee850d0336 0xd7c35786ff0d62 0x1cd4252881b104a))))) (q (q (q (q (w 0x2be436486d90dca 0x1e7460f895d0ed6 0xe5422d845508be 0x12cc41685450806) (w 0x307e41188211062 0x15742be8b5b1709 0x18042f0830d17a6 0x209c2a58b5f158e)) (q (w 0x3086259893897a7 0x20ac2c383c91042 0x307c40f8b5517a6 0x208c41885450726) (w 0xf2c0af877897a7 0x162452587bf1842 0x20c42598829105a 0x208c40b8bd31042))) (q (q (w 0x2e7e0cd8b9e97a7 0x2c5a60fc3c909c5 0x257437288170eee 0x2b1c2a588290b12) (w 0x209c60883b1061a 0x20b4201854517a6 0xc341d84b179042 0x2dc5eb4c218612)) (q (w 0x1c0435783170882 0xd8460d4c238dfe 0x2dc0df801704d6 0xc74220851f0742) (w 0x170c2e38c230336 0x2dac2d385a10c06 0x209425b84bd0f7e 0xf0420187dd1036)))) (q (q (q (w 0x292c5a4426b8b0e 0x1c1c39a826b102e 0x257436486d90ed6 0x14cc2c389310e4a) (w 0x20ac6108827158e 0x2f4c2a28831162e 0x282a135c82d1042 0x10421e0c5890b0e)) (q (w 0x152c5b98339000e 0x2d12301c34d1842 0x1d4a505c383070a 0x292c3df881902da) (w 0x20b44988699102e 0xf045c483930c06 0x30845ec8827158e 0x1514418826b103e))) (q (q (w 0x91a0b6c82117a6 0x472135c5570322 0x1754070813901aa 0x2f7401a815b102e) (w 0xc38e86b10ca2 0x1bc03980710c76 0x1d943ee881b104a 0x1e744138c0906de)) (q (w 0x114c1ca881f090a 0x151441688210966 0x2722038c12f02da 0x26401783410086) (w 0x101c038809b0746 0x209452c84a107fe 0x30241b787dd1036 0x207c242879d104e))))))))) (q (q (q (q (q (q (q (q (w 0x192c2a2882d072a 0x267c36086f70caa 0x137437689df0dd6 0x5b422988210966) (w 0x4761ff8b9280e3 0x7d40f0805702b5 0x209c2958951088a 0x2e45464341825e)) (q (w 0x4742e185c90ba6 0x180c27983408c07 0xbc01a811d094a 0x1d9c038839d0136) (w 0x1bdc375864b133e 0xfbc10a84dd0ef2 0x15ec2d885b3077a 0x20ac2a587dd104a))) (q (q (w 0x11dc4138c090eca 0xe5440f84850f3a 0x20b441084b308a6 0x114c37e816d0a8a) (w 0x250a038c82102da 0x26842534341859e 0x1c4418439d89c2 0xfbe0768a8c80e3)) (q (w 0x1bf2038c0711045 0x208c0b6865188a6 0x1c441488210b12 0x100c5fe40719062) (w 0x66c2e986a68ea7 0xa0411985c90b8e 0x3840758317102a 0x1cd43a9843d0876)))) (q (q (q (w 0xf044ae876b0db2 0x114c40d88250bee 0x1e744138abf06de 0x11f440f84030922) (w 0x20b40b6854500e2 0xc5c30143c19042 0x10ec25084a501d2 0x1b643728735087a)) (q (w 0x180e201895d0ed6 0x180a353ca551825 0x1a9c41585871712 0x1f744128c0b09e6) (w 0x2afc61084530726 0x207c248879d104e 0x5b42a2807108fa 0xf061e08821105a))) (q (q (w 0x180e2c4876f0ea5 0x180c41483c11061 0x114c038847d103e 0x1514416882102da) (w 0x5b61678b3880e3 0x2a121e0c6f309c5 0x1d5c26e8607077a 0x2eba2a2c4b30dd6)) (q (w 0xb6417847658a72 0x25460b48a208edf 0x16c42dc857d1829 0x2c5e03e83b6950b) (w 0x78238fc35d0e3d 0x16dc2b681f500ae 0xedc27c890d0af6 0x1caa5a4c367136a))))) (q (q (q (q (w 0x23fc40b472b85ae 0x137437b86a31056 0x2d241de83df07c2 0x207422988271812) (w 0x128247fc65100e2 0x1b444cf843b0e3e 0x1c7c37584e08e3f 0x3ac15e823e96d7)) (q (w 0x175428b879d0b92 0x181c30683230916 0xdd435a867d0626 0x18ec31c836f0602) (w 0x6405a804f14f2 0x10ec21e84a1094a 0x1b444cf876713be 0x122e26e86eb0dda))) (q (q (w 0x100c40e845316d5 0xef41a8848a8cfb 0x23fc40f84030cfa 0x1f7440d88270ca2) (w 0x2084416845300e2 0x1946196852a8917 0x122e418848b1045 0x29e435a83010645)) (q (w 0x13c180c0b50c76 0x10ec25084a50032 0x1b444cf867d887a 0x28aa35ac4dd0dd6) (w 0xc4c51888ff820a 0x209c1d983b7064a 0x2e261fd8c0496d7 0x2b8460b4b938942)))) (q (q (q (w 0x32c0ae82871032 0x6745188105089a 0x26d418a88290a3e 0x1c440e83b3076e) (w 0xdac5c48af895c3 0x292c3df8ae106ba 0x1c440e88171497 0x1dac38389310d32)) (q (w 0x2be6416853315c3 0x2e260388b6b1039 0x14c40108b8d0369 0xcb42a8844f0772) (w 0x2f4e2f085fc971b 0x1b9c3518c191031 0x24342db82151726 0x159c2b0836b171a))) (q (q (w 0x20c440b8b8906ba 0x2e26038881d1692 0x88611086610cf1 0x1986197894f089d) (w 0x19e64188b8915f1 0x2b8416983450ec9 0x206c41286fd102e 0x10542d8882b0fba)) (q (w 0x1c440e8b771052 0x182c4138ac70852 0x24c43ab86070ade 0x19e42fc85cb105a) (w 0x2a1448642d39062 0x17842148b7705a6 0x19e42fc8601158e 0xb4e038881d104e)))))) (q (q (q (q (q (w 0x24e233cc4290625 0x208c24582d3077a 0x1e403b868a929f 0xeec1b587de80ef) (w 0x102c5af8a3d00ee 0xcb45ec844f0852 0x28c41dd407996ee 0xfec20584a106ba)) (q (w 0xb3c40c468b8892 0x205411c82bf0fbf 0x56a542c1d7021a 0x11341fd84a5025e) (w 0xebc2b68817150a 0x19144cf868b0756 0x207427186f70dd6 0x16ac1d7c3bd00e2))) (q (q (w 0x1bb42b78bd48b57 0xebe1de84e3075e 0xc4c2d585f90b96 0x1e427c890d07be) (w 0xb4c5b6882d104e 0x122c4118071103a 0xd8a03cc831129e 0x16ae4f482d38d72)) (q (w 0x20942d5837109c5 0x116c038804f1036 0x2bd449886eb08aa 0x257437284a1094a) (w 0x295a345c82d0806 0x16a40f1821d01de 0x20ac5c28819102a 0x2d7c29982b50566)))) (q (q (q (w 0x17542fc85fd15da 0x110430380b50b96 0x16ac18a837506e2 0xd74027879d0766) (w 0x129422d845508be 0x1c7c32089df0942 0x1bc437686d1133e 0x1f7440d88250dd6)) (q (w 0x16a62718403103a 0xf4c35585d30e61 0x1acc334819b0b22 0x13c1b186bd0d5a) (w 0x209425084a506e2 0xa245e146ab9036 0x166430385cb0bfa 0x1aa45cf46ad8b22))) (q (q (w 0x1434415866916be 0x1cd43ab86ad0d67 0x1b9c370899f0d46 0x100c03885a90d56) (w 0xc022d4c8310a1a 0x13c21d843d0032 0x18344a888188603 0x1e741b7837507f2)) (q (w 0x116c22a845f0b56 0x1acc027858d0602 0x1d9c4ef84a1094a 0x1bac37686d1133e) (w 0x208c3ee881b104a 0x138c418850d0806 0x20b44118827183a 0x1a2c41685a9077a))))) (q (q (q (q (w 0x122c0388079103e 0x2c4425043019046 0x86c31e45a98806 0x206417882f505b6) (w 0x1b342fe83db0512 0x1ac433385cb0baa 0x1f7440d88250e36 0x15f411685b687b7)) (q (w 0x17f457682b5170a 0xdec3bc86070b96 0x1c427183db07a2 0x16a422d845f0f3a) (w 0x105435186ed0eae 0xc4c37386df133e 0x2cd41ae83670942 0x207441388311822))) (q (q (w 0x2434416840300e2 0x207c34588290b0a 0x183415e8816845b 0xc6c2e485ab06ea) (w 0x105440d88250a2e 0x20741f283df0626 0x183218dc04f104e 0x116c2d58375165a)) (q (w 0x1294027831b0876 0x267c3b389df0942 0x209437586ed0da2 0xc4c20a84031036) (w 0x209c40e83e507be 0x8b41de84e31062 0x20b41808829121a 0x1c403c881f0d16)))) (q (q (q (w 0x2a7203cc8230916 0x1e4410422d88be 0x19845d483b880f3 0x300a180c32d136a) (w 0x12841fd84510042 0xdac27086eb133e 0xcb44da83b906ba 0xc6e2298071103a)) (q (w 0x10f421d80190645 0xf6e2e688308647 0x1d1426e85950bda 0x100c57a871f0dd6) (w 0x114c18d881f0917 0x207403c882f1046 0x113a28bc82d00e2 0x2ddc1968301018a))) (q (q (w 0x207c394848a8603 0x20bc41185170602 0x20b4038881d00f2 0x17b42c786068603) (w 0x100c33e448b8b9a 0x247424588308a2f 0x1bb4377893113be 0x20bc22984dd0dd6)) (q (w 0x16a61de882b105a 0x102c03b85670775 0x2d545ec894d147a 0x1de4138b77065a) (w 0x207c39484030d69 0xc041de85a900ee 0x20743ee881b0a1a 0x208403c882300e2))))))) (q (q (q (q (q (q (w 0x245203bc82b105a 0xc06416845307b6 0x207440b8a4b1061 0x1a8c3b5870700e2) (w 0x264c594882d0c36 0x1ca457a43db92ba 0x243429a830107b6 0x208c41580771052)) (q (w 0x1de4108079105e 0x1c5c41885cd1791 0x277c48e858b0e1e 0x1bac37686ef1262) (w 0x114c18d83bd09ba 0xc06286858d00e2 0x1d74303837517b9 0x66c2e18b150e6a))) (q (q (w 0x162c33487170d52 0x205c41885cd17ee 0x2ddc1fd831b80e2 0x1c440e850d0602) (w 0xc062c6882d1042 0x24741edcb750a89 0x1bba2a2c76b1262 0x162e27086ed155e)) (q (w 0x16a641685cd08a6 0x1bb44ef87df0c15 0x17342d483bd09ba 0x114c41688171062) (w 0xfec5e545a9905e 0x205c2a28bf708e2 0x2f622a2c8310b9a 0x2daa2eac309064a)))) (q (q (q (w 0x209c5a483b50ac2 0x16a42a28071103a 0xc4a2a2c82d105e 0x17342a283df075e) (w 0x20bc41688271062 0x16a427c8071103a 0x151602b83b6875f 0xc042d485d5075d)) (q (w 0x2084038881d105e 0xebe3a283da8603 0xebc3688767174d 0xc6c41884030b9a) (w 0x1ca457a84030b1a 0x208403b8301103e 0x20b403c882f1046 0x277c48e848a80ef))) (q (q (w 0x1bac37686ef1262 0x165c17a407989ba 0x8cc14043018be6 0x24a4270431b8b8a) (w 0x86410e863c875f 0x181c52685ec87b7 0x173403c85910b2a 0x122e201871e80f3)) (q (w 0x17722cbc24b02ed 0x2ada2d4c6af0e7e 0x14cc297467d870a 0x95420f85a88d17) (w 0x16c2355c60d0c0e 0xf7c2a589b5070e 0x1ace1b383b28d5b 0x2d8235ac3df14c9))))) (q (q (q (q (w 0x2fec30646b9860e 0x1b361c28ac48d7b 0x145a387c9470be5 0x138437586d1133e) (w 0x1ca622e84e48a2f 0x29d2198c3310775 0x12cc41047318472 0x1de41180771062)) (q (w 0x2dda39fc4250821 0x1de6196844f018a 0x2c2a3eec1c70a5d 0x25323efc0c90182) (w 0x17b2412c52b06ae 0x2dc427248298e8a 0x154415b86009253 0x253e0e381b4928f))) (q (q (w 0xbd24a8c38b0625 0x1a6427285f30b3e 0x1dac4988993123a 0x1bcc2d34a4b92ba) (w 0x29361ec89630de7 0x1c42532c4030879 0x100c21d47118906 0x2a762e68914950b)) (q (w 0x1102557c5cd1395 0x1da562c4a113fe 0xd9c4da4ae182c2 0x2c461b383b695f3) (w 0xcb441783b51539 0x1dc610863f08fa 0x114c4138071103a 0x18fc57c8914953b)))) (q (q (q (w 0x1c440e80771842 0x2a7248ac82f104e 0x173448a86b30af6 0x11f423d8a0f105e) (w 0x207403b8c210c7e 0x114c418882700e2 0x2a4c03e8b10922b 0x15bc41785b7157e)) (q (w 0xbcc30685cd042a 0x1a643ab8a210c16 0x207c201871f1032 0x308431f8453122a) (w 0x209c038881d00ee 0x1efc4188821097a 0x2d245db407d95c2 0x1dc610863f097a))) (q (q (w 0x1efc038881d104e 0x2b8426588211062 0x308431f807d09e2 0x1dc038881d104e) (w 0x24564d182c28e3f 0x205c0eb87770272 0x20bc56385230ada 0xecc5a9882b0f7a)) (q (w 0x132c1c28307166a 0x308431f807d09e2 0x2884038881d104e 0x20c441084031032) (w 0x1dc38f881f0f7e 0x8544ce43b395c2 0xecc60785b7105e 0xe1438f8b351032)))))) (q (q (q (q (q (w 0x13c4265830716a6 0x308431f882100fa 0x209c038881d00ee 0x20b44188ae10f7e) (w 0x1de218831280e3 0x1c6418880300e1 0x16c203ec6450585 0x14aa1d9c313071e)) (q (w 0x10bc123471f8a96 0x99613285fa8eef 0x9fc14281030395 0x200e2618be88f7b) (w 0x8fa40ec5351245 0x170c2e2840104d2 0x18dc380867b0336 0x156a134cbaf0c7a))) (q (q (w 0x2eba200c35703a2 0x9a2413c5d90bae 0xb7c16b85410a7e 0x17c42f6892f05c2) (w 0x184c2e6860b0c0e 0x1bb44ef86eb0ece 0x17ca134c6ef123a 0xb7e3098541054e)) (q (w 0x5ea170c1390949 0x113a415c027018a 0x2b40b84923865e 0x2a760af877a9443) (w 0x26ca1a0c4b30681 0x46c21082510166 0x53425281c303da 0x267c1788991029e)))) (q (q (q (w 0x1bdc37586a30cbe 0x1084335411b859a 0x5340e181ed06fa 0x5043f141ed829e) (w 0x10862618b3086fb 0x19ae16e84c31285 0x212a4d9c5871319 0x3ec3cf4ae1854a)) (q (w 0x12cc4cb8c18962b 0x276c2388b14932f 0x178a4edc4d91096 0xee441c497992f2) (w 0x2ca616b860c962b 0xcbc227842512a5 0x15045d74b2d9562 0x50c1be45418a7e))) (q (q (w 0x2c965928c1886fb 0x2cc623882a517d5 0x182a3b7c29d0edd 0x2d2616c82f104a6) (w 0x29861678a611831 0x128e27189a10945 0x131e26484c70625 0xa6c17844c989e2)) (q (w 0xd9c48c49a18592 0x24c41668b7e96c3 0x3c00687e296d7 0x26cc58a4b759086) (w 0x15742d84b158b0e 0x2e162e685c296ff 0x21141a58b7f0a55 0xd442c388470b12))))) (q (q (q (q (w 0x8244a74b7f86ae 0x26344a9494f8046 0x20e41a583091086 0x26341dc4b7f96fe) (w 0x12cc2c5498d9072 0x162e30a860f0b9a 0x2dd25c4c4b515f5 0x304c6044b758012)) (q (w 0xe54422883b0a96 0x183c22988430b12 0x162a5c6c6150c2e 0xe6c41c4b9388a6) (w 0x267c2458a850942 0x183c30387570da2 0x1f02245c4030c2a 0x20ec24584bd02c2))) (q (q (w 0x17345c9883f141e 0x210c2b7857b109a 0x20d2245c84908a6 0x20fc23f879f100e) (w 0x201e30b860f0966 0xa9c01b80d50241 0x8fc33180e10e56 0xffc12684510e36)) (q (w 0x170c2e283fb080e 0x19fc33d864f0336 0x1e7c5ee87170e32 0x210c507847f06de) (w 0x114c42087e1106e 0x181c0f886150c2e 0xde30785cd0c16 0x201c01b858b107d)))) (q (q (q (w 0x19144cf876713be 0x1d143a386a30caa 0x85428685ed0ea2 0x16c42db83b50a66) (w 0x210c2f2848b0b9a 0x16345bf860f08a6 0x20e201bc84d1092 0x20fc2598b8d0d66)) (q (w 0xdc4258c0908fa 0xde42688491086 0x183c25983951319 0x35642686150c2e) (w 0x1ae4090c5891071 0x2afc353854b108a 0x210c06a883f090e 0xdc41d884908a6))) (q (q (w 0x20e41cd84aa81ab 0x253c31c83b9027a 0x66c05b85310dfe 0x170c2e3801909e6) (w 0x267c3b38a85087a 0x14342f687450da2 0x16c42db83b50a66 0x354425848b0b9a)) (q (w 0x20cc01b883b0806 0x1f8441b8843109a 0x2dfc30a860f08a6 0x211a00cc83d1092) (w 0x20d200cc019162a 0x1f040ae849702da 0x2dfc42488330e56 0x16244228587108e)))))))) (q (q (q (q (q (q (q (w 0x20fc25986170c1e 0x19144cf89df0c2a 0x137437b86eb0dda 0xef430a860f0966) (w 0xfb441f830d107a 0x114c00c8587108e 0x1ec1084037909a 0x3561678692816f)) (q (w 0x16ca11fc4ef107d 0xe52126c52b0aba 0x120c41f883b0966 0x183c2298843091e) (w 0x20d21cac6150c2e 0x114c42585cd1762 0xfd2203c79f0c2e 0x152c243824d0456))) (q (q (w 0x212441e8395080e 0xe4c00c884d1066 0x161c4238589108a 0x2dfc01b8313102a) (w 0x8ac10740379086 0x21344cb8832849b 0x18543078215106a 0x15ac107448b877a)) (q (w 0x1c9c245c48b091f 0x20f41f3883f011a 0x205401b88390032 0xeec24580188b17) (w 0x211c4d9883d102a 0x8fc01b88390b16 0x16b410740198032 0x8fe112820e806f)))) (q (q (q (w 0x84a245c0850775 0x77c2c5ca770372 0x183c25984dc8c9f 0x2c9c41a467b8c2a) (w 0x121c244884b0f3e 0x2a72244c6170c1e 0x4f41b885ab07aa 0x12cc33d84a50942)) (q (w 0x20dc20a8489107e 0x1a8c20183931082 0x1cac3e086d10dd6 0x277c30b86db0c8a) (w 0x114c54286d30dbe 0x183c30a8019062a 0x20dc25985168e2f 0x114c41d860f0fc2))) (q (q (w 0x58441f47198c2a 0x277c39587c10e32 0x1b6c36986450dbe 0x2114196883b150a) (w 0x185430b860f08a6 0x21341c98019062a 0x1c6641e88491066 0x1ae42bd847d0769)) (q (w 0x1c5c41d471b87ce 0x210c38d8313141e 0x2124419884d16fe 0x1614423850d107a) (w 0x2e4c425471b8e32 0x182c16788348e8f 0xef433d86ed13be 0x302442585cd0e8e))))) (q (q (q (q (w 0x210c18987171076 0x20cc5bf860f08a6 0x1c642c288471092 0x20f438d883f0966) (w 0x81c2db4717909a 0xf7c2bd83b70ada 0x211c40a871706ce 0x1c64286858509f2)) (q (w 0x2a142018a008e2f 0x1c6e1b38aba8e33 0x2afa3a3c02b0425 0x2132403c4870d4e) (w 0x139437b86a31832 0xef410a88351066 0x114c2bd8b790b66 0x201c41f86150c1e))) (q (q (w 0x211c2c488450a96 0x210c38b88390b0e 0x26361158210929f 0x157c10949b387ea) (w 0x9401589b316f2 0x253c604833716ba 0x2dfc421854b100e 0x211c2c488450032)) (q (w 0x1c5c41c88150b0e 0x1a8c60c8832929f 0x1dec1e584e50dee 0x26ce10a822b106a) (w 0x212441e8395080d 0x20e4426894f1066 0x158c2db43958e2e 0x28062bd85b6880f)))) (q (q (q (w 0x213254ec587108e 0x183c54e89b39366 0x161c42388150c2a 0x19ec2e68b70953b) (w 0x14cc41e884d1092 0x26cc1de884b0b66 0x253c1ca857b153a 0x20e42c38847102a)) (q (w 0x114c30786150e2e 0x1e7c4ab8aae872b 0x20d423f8445059e 0x2f14353883b0a4e) (w 0x20dc421830d07da 0x185c30784531082 0x211400c8b7f0c2a 0x20fc4a7884b0b12))) (q (q (w 0x21342c38847072a 0x20e441e88491066 0x1a8c24447178e2e 0x283c41d8a850db6) (w 0x212441e87170626 0x114c421884d1066 0x6418a8b7f0c2a 0xee200cc395107e)) (q (w 0x28543a94395811a 0x27fc21d44898806 0x27ec1d247178956 0x253e4218b74902b) (w 0x14d42f9893d0a3d 0x255e2c282a5127b 0x8324d9c1cd0371 0xe3c1da4a158352)))))) (q (q (q (q (q (w 0x182c3218760953b 0x190e26182d70b9a 0x2b2a58acc0d0bf1 0x1692135cac704d6) (w 0x20ac2274b278ade 0x894517482b8892 0x16bc1074b71831e 0x2dfe1c183f496eb)) (q (w 0x1eb25c6c08d14a5 0xa4c53a4b938526 0x29d616686190c22 0x113a4e7c9cf05e9) (w 0xcbc5588b9f8e7e 0x2ea608587fc974f 0x25a25dbc0c302fd 0x24640b84bc38216))) (q (q (w 0xacc0b849198256 0xa044bb85fa978b 0x155c5668911178a 0x15b25e4c21511a2) (w 0xef45e48aef0b5a 0x2a240568315033a 0x83c53b832d0372 0x16c0db897d0e4e)) (q (w 0x2c0a18b0f00ba 0x56c4b48a53000a 0x255c46a4bc9971a 0x8ac5b088d11812) (w 0x4ac06e87ad02e2 0x1144226831508a6 0x324544858b0502 0x5ec3ef8141018e)))) (q (q (q (w 0x25a452988cd0c22 0x83c0ce8bc902b6 0x26141dc4bcb971a 0xcbc5588727130b) (w 0x3744ab88d09563 0x23540b8861107d6 0x67407a84770f5a 0x2b325eac453062a)) (q (w 0x5c410f84851222 0x23445b0878901ba 0xef45ea89550626 0x1f7c5448141033a) (w 0x11441928315089a 0x2334558817b0192 0x294c5c6815b1792 0x15ac1db4bc992d2))) (q (q (w 0x2ac45e58bc917ab 0x23345c68a5312d2 0x271453088709793 0x844109821503ae) (w 0x18440ad812f1792 0x2e3642c8b8d0c32 0x25a408281b70ff9 0x235a5e1cb8d1786)) (q (w 0x1a641788bc9859e 0x3741498271138e 0x1eb407086190c22 0x25a4086883f01f6) (w 0x2f0c0ce8859171a 0xb34149868092d3 0xa12340c6190c22 0x5ec1094b8d835e))))) (q (q (q (q (w 0x42c5584bc382fa 0xab44634ab1811a 0x88c461800f12ae 0x3740b887ab0456) (w 0x83c0ce82810256 0x15ac1098a770b16 0x1144226831508a6 0x50406380c91512)) (q (w 0x184402e87f90fbe 0x22a4558808d02b6 0x25a426688bf099e 0x4ac0b847df94a6) (w 0x83c14080ad1513 0xfac4614bcb8b16 0x184406e817112ae 0x1c9c4b883151576))) (q (q (w 0x113422981410fbe 0x294c046815b0192 0x13343d584cf1152 0x246460488c712d2) (w 0xa1c140819d0256 0x50406380c9089a 0x2ac43ef87f902b6 0x133445f84cf1152)) (q (w 0x2466529808d12d2 0x271453384c309cd 0x75c48c883d118a 0x215c09786111796) (w 0x2aec1de8727065a 0x5043e680c70fbe 0x1fe4064844d08a6 0x2340ad88bf1562)))) (q (q (q (w 0x133c26688a914a6 0x14d456644e792d2 0x12141ef88c71186 0x25c418a8a210906) (w 0x22a43938143077a 0x25a426688bf099e 0x83c10a8213033a 0x2aec0ad84e700b6)) (q (w 0x2466529808d0fbe 0x72c12e812d02e1 0x84c0a1800b04ea 0x2b401d832d0b16) (w 0x1c9c1928abb041e 0x29dc45f8ab10fbe 0x2340ad84e700b6 0x1334454891914a6))) (q (q (w 0x230a48cc969099e 0x243c112851f0a6a 0xbd41558699001a 0x2f1406e8171118e) (w 0x2b448c82810512 0x162c107819d042a 0x50c02d821314ee 0xc544b8832d09ce)) (q (w 0x56c3ef87271576 0x23430a86190c22 0x22fc26788a91562 0x139e5298969099a) (w 0xedc196805f0b15 0x43432747df8772 0x2ac408287f9011a 0x22a42738a53117e))))))) (q (q (q (q (q (w 0x24664b484cf099a 0x3744b8c293139d 0x1c9c02f8213033a 0x184410a8919065a) (w 0x1eac070808d0c32 0x1fe4086883d01f6 0x22a455884e7020a 0x25a426688bf099e)) (q (w 0x77c107491994a6 0x1fe40468919138b 0x22a455884e7020a 0x25a426688bf099e) (w 0x7340da44e794a6 0xeda0dac52b0a62 0x24664aa83b5070e 0x2642410c4e71041))) (q (q (w 0x13344114969859a 0x1a02273c4e71042 0x27dc160468181d6 0x1ea4082879a9043) (w 0x273e19685309047 0xa020dac32d0369 0x28b40c881c90396 0x8e42e349f797fe)) (q (w 0x299e39985c694a7 0x2362566c23904d9 0x2f2e28285070ca2 0xcb455c89851615) (w 0x10942218952930b 0xd5c1a6844e97bb 0x2ee65dc85c697ef 0x114422680251549)))) (q (q (q (w 0x2f9e2298be6954b 0x2fee01180250a61 0x11325fec5cd0bdd 0x1ccc2e44c03892e) (w 0x424081898a980b 0x140058110981b 0x304e606815a8223 0xa1413f8109176d)) (q (w 0x306e0b18788982b 0x14b2194c3291501 0xf9419d4a818a96 0x2c0e1de8b029843) (w 0x186430880eb12e1 0x424081874a9847 0x23142e688c88e97 0x29d611c8a74984b))) (q (q (w 0xcea548c6111521 0xd2c19d4c27869a 0x6742b582129853 0x2c0434c89c704e2) (w 0xa4c07083b70c32 0x2b4456e874b1382 0x59456f89b9136e 0x139c0b087cd01ba)) (q (w 0x1a623a5c9ab09a6 0x1a04178819d0c8e 0xa4c30c8611059a 0x3740b087cd15ae) (w 0x4bc273816515be 0x134c4db874b02b6 0xbc2323cadd1372 0xb3430c86111296))))) (q (q (q (q (w 0x31c3e680dd15ae 0x584323883d028a 0x26dc3a5815b09ce 0x13c2340c9b909a6) (w 0xd2c27389c18996 0x6bc19d83070612 0x24fc16181d70426 0xb3400386810d32)) (q (w 0x191c41e8ad7028a 0x18643a5815b025e 0x139c06e81610f9a 0x26dc5688add0772) (w 0x2702323c9b909a6 0x44437d83090696 0x191c02e836902b6 0x26e44db83b70772))) (q (q (w 0x134c0b08ad115ba 0x1a321b4c4e702ca 0xa9423282f5123e 0x1d92323c6190c22) (w 0x18242d382370a6e 0x277c3208ad70582 0x1a6c34f812f127e 0x56c46282dd0d32)) (q (w 0x9e42e588c905ea 0x231c30085f90512 0x6bc2ab8adb0c8e 0x674611883d034a) (w 0x22f430a86190c22 0x26e44db88850fee 0x2b7c0b087cd15ba 0x13bc1f183bd02ca)))) (q (q (w 0x87c4e1863f082a 0x2b441b483e715c6 0x37426981670f0e 0x13bc300464789ce) (w 0x7d411881d1039e 0xda41f381670426 0x2b74323821109ce 0x26e426989b715a2)) (w 0xd03 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(12,119309226336310),(14,109962371203209),(15,109413823348873),(27,8892398111550401233038),(30,1121528813870252208),(37,3724374189013315994229177970092220289512947778),(56,11677712446),(59,1103507267864068296),(60,174245343505410955010899697949711190917182),(62,15975159623998677270554),(91,96768768655505),(106,940873120095347694267317887035),(110,778304),(111,116560246309013),(122,118211795427475),(136,963870386017198219),(141,32245807257434318656282728578730366945835882881050),(142,2332724719933924086383570313297926),(144,927841586246377526),(182,338961285132181299076296216168329539731515),(187,282280554095039643588122443794),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,23757373539),(208,1324087979945549830),(209,1324114368224616454),(213,1044962122311065769),(217,127005875126407),(218,69823804979453883109982342),(219,11745411211),(220,1035927981128999046),(221,8560262096448073392192),(229,12081062034),(233,38689205292383034577305622),(236,163830185680906),(240,95669055742090),(246,25942769225122153660684405521167855167062856146970),(272,277328793864097631546246447120),(278,103366736668787293322403865),(287,1085463729074946190),(288,299616552525258935523852427281),(290,101716839293074),(291,16443408564),(294,1085463728873414798),(300,126034796609696959604080660),(306,1121523863249158325),(308,3936251688831021646868733900778557884997058589),(309,75264487744119319828267208),(315,824256598411174023),(321,824250001340702771),(340,2434136757675242939008448914014232),(361,1751943141101494282),(367,113643491664796120766554137),(368,104575551798932480008347677),(384,62480206489913438793579396460169379896),(386,14794739153262386675778),(397,111832427540413526741770338),(401,6937391252185562137352696987500616),(404,1085481323139809415),(405,1121523315976626377),(408,1040445326933213319),(416,2535541389237194631484443082580016),(419,128452205653182433972502536),(433,1486230763086635018),(434,106390195001530327535124559),(436,117661703594071),(446,819741454247182390),(458,114363102445743),(462,316941969976585272188461465626),(468,128452427041132366562639886),(471,13909421545661928276056),(472,1013422079767593088),(473,72846340947973834312122568),(474,74962293209726508034818248),(480,13614273640482575450192),(493,123616834470152191827386402),(503,136128068501605072126751667837006543773702),(512,1117024664621359281),(514,2028466291749516060052333485178886),(515,132505111232683),(516,2028463815567242959403672777801746),(528,2596457943597154669227093325709341),(549,1080963428250878096),(572,13872496542762679066649),(577,1026940026482163865),(580,2332732148481149351820365128089626),(581,932356186829086859),(583,111612242813070),(585,1121521666105114777),(593,2596388618048186549764578194571290),(611,1026944424931295389),(612,8412728726288929980573),(627,1835103),(634,23757471843),(635,136355079839911),(636,1884387),(651,1427404239544368085501246750529990820100587554),(669,20106703344301110340738612848971055138),(672,20771641885508748347590385332159676450),(674,936862535503929483),(675,13282196222757367775272),(676,59822521210098784988871188381136650310),(683,1080992019110232232),(684,1117020816129196200),(685,1117024664621220008),(699,1639371844329504812),(700,307042076661085965716877230124),(703,1017926229284987050),(705,131957301805228),(709,8486322025257252274310),(715,282280554205729115229634494482),(724,2434178864865468816033824912195636),(725,247613398177322352499382304778),(746,118761685901513),(750,13724918087124272185396),(751,13724936103172250435636),(753,11806479192865622130736),(757,7464243683368047276311046189948976),(769,2596433186609757704566984049025086),(781,1945625415150977086),(792,14351864145614343323654),(793,8486466158039661658246),(794,14647012050793696149510),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,1026944424327389391),(800,3481969),(801,2596457950851484390714304948035613),(802,3547451),(803,117658952130647),(804,3481873),(805,3547409),(807,8486322025255373201542),(808,1044962122311327951),(809,3514649),(810,3547417),(813,3416349),(814,3514653),(815,3547421),(816,972895730972352647),(817,14647165183078376472610),(818,14794739135668052885538),(819,14499591248083033849922),(820,1765472634030309454),(821,309514329740854961845161033757),(822,3186983),(824,3350823),(827,3350827),(828,1103507267192979656),(829,106390084312058685821747280),(830,1026942225639629000),(831,3187043),(832,136903559733335),(834,3449143),(836,3547447),(837,127006881923177),(838,113643491664804369251631160),(839,3416379),(841,114852675792889122835365948),(843,80273610948675),(849,3547457),(850,3187015),(851,8892375604000980631757),(852,3219811),(853,4237315833064303522959802078134545244209348674),(854,9187564043225576104141),(855,14942313105852063088706),(856,15052993570294320398402),(857,114363102503110),(858,1085492868750647503),(859,1035908187906162790),(860,1035945575999725773),(861,80273610948722),(862,7707912406611942490279523723739196),(864,3383631),(867,316945898985440463591066550286),(868,3514703),(870,1026942225236975816),(871,927808051544481870),(872,3383639),(874,12655042948649678766168),(876,3514711),(878,2842945),(879,3416411),(882,3514715),(884,1080944184179867760),(889,106692426456441132325404720),(890,702641815480746012),(892,1116972981198831736),(893,64685206127272410331078795),(894,4612181467718820233278),(897,2596428236965589736291756040126502),(899,3449191),(900,3481959),(903,316949224121852815167011143736),(904,1026938926232289433),(906,13318999609771288756258),(907,232760233695066539720165605402),(908,284754622187009192525403045914),(909,114363102503087),(911,1121528813870399686),(912,94905288935628472513347613),(913,1035943925054292115),(915,113813011087535),(916,106390195037559124554080336),(917,517286693199637728055689100903967705489437),(920,2596433175123781686979756030353430),(921,3416435),(922,3449203),(927,14564352146),(929,8412526043962317013138),(931,896312544523829383),(932,1085491219147604166),(935,12655042961845294661688),(937,846785747288966696202599587919),(938,28715345816035273168273437),(940,14056995498251604688984),(941,299610204852878061798353510425),(947,3383667),(948,1715941834155081790),(949,1891582219622531134),(950,1909596618132013118),(951,96718788498669681859084341),(952,96718788228421268221132829),(955,16443449524),(956,1040450275608486035),(973,684627416971264024),(990,101167352152230),(1006,1044962120431968425),(1007,532377088673105276788441964678),(1009,819735405792378934),(1011,80273610948666),(1013,8486326530506415587462),(1014,1085489020191482032),(1016,927821796849270862),(1018,963869287847886934),(1020,80273610948698),(1022,1008886590141939808),(1025,316950433269001833483308859421),(1027,9187564043776204480729),(1029,8486331036855090684078),(1031,1035944476689227950),(1033,98967590600828),(1034,106691762288069591509319694),(1038,2596448045819939104729267943637040),(1040,153522700935649406041897353242),(1041,5608490317826732245016),(1042,74962256293719262833090758),(1043,20771641895413477735266988153133924386),(1044,15200693644017212915800),(1045,972895730300936330),(1151,118761685950611),(1152,100949475365906288218857546),(1153,126457662546031),(1154,1612349146718330947),(1155,1612349146718330915),(1156,125359158403281),(1157,113813011112078),(1158,131956831797359),(1159,3383655),(1160,9150621011627119288416),(1161,9150621011629736509529),(1162,12802319643320634392602),(1163,9150666047626010296409),(1164,337600155644462749924843483642976950927494),(1165,15975456864323064234032),(1166,3449209),(1167,3088705),(1168,2596448044913134032524009166798896),(1169,972895730904776839),(1170,11806425166163170754577),(1171,911162558709727166457323462735),(1172,316949224343213745701196070992),(1173,299615645461932319830211756057),(1174,316949224343182218854134317112),(1175,13872496542763753201752),(1176,1860057022230937662),(1177,3088695),(1178,316945898985363894700081561626),(1179,316949224343240765649289986104),(1180,38689684948265196768067646),(1181,38689684948265196499632190),(1182,2596448044913134028020408868339750),(1183,3383611),(1184,2892091),(1185,240188780772721979184090939440),(1186,2028448957264014187371642338213922),(1187,1121523315305160857),(1188,316949224343254281396377288766),(1189,100617260548153),(1190,74962256293719262832951494),(1191,819754099772031030),(1192,1067478470241165512),(1193,8412692695292820635790),(1194,72846267160992591470190726),(1195,2596448044912875706039486583717913),(1196,307042076661049923723839471650),(1197,1080949679992873053),(1198,1927611016641495102),(1199,316945898985363892500789870614),(1200,8855139778499468304443),(1201,12987016787982040104977),(1202,113811266068646),(1203,12214345791),(1204,11806492703664504176669),(1205,113809050574911),(1206,11677474879),(1207,68457696234292907224294438300803383344),(1208,316932297389270077608583962646),(1209,118209782169742),(1210,11437526296992653131814),(1211,16443138194),(1212,2596457947526163479390197245214768),(1213,132506722082992),(1214,118211527385238),(1215,2629947),(1216,1121528814205984944),(1217,1085497268139466959),(1218,8523422700980246069390),(1219,1044962122311065775),(1220,3121505),(1221,963850593868234838),(1222,1085463728604979342),(1223,36574286124867379909812249),(1224,11806492703664571375664),(1225,3514721),(1226,2892097),(1227,2596457943597154682746138746380336),(1228,3481935),(1229,3121473),(1230,2596457950851484363676763057160221),(1231,3383643),(1232,96718788228421268221108249),(1233,2842939),(1234,123153960140865),(1235,3121499),(1236,2596388618048186500215635236585520),(1237,14362312799),(1238,80273610948732),(1239,80273610948672),(1240,86322065752122),(1241,1049465169229701254),(1242,1040449725382910154),(1243,9597304910),(1244,14362075215),(1245,123154899664974),(1246,15369617503),(1247,702630265642000443),(1250,96768768458891),(1251,3383607),(1252,2028448957264014187361744988487686),(1253,36574286084320138648584248),(1254,2629943),(1255,1040455773166624934),(1256,2810167),(1257,3449175),(1258,2810191),(1259,1117010367546572857),(1260,1040432131183337622),(1261,9150404798711757217846),(1262,2892119),(1263,3416445),(1264,1121530462063755417),(1265,1117015865104793657),(1266,113811198787734),(1267,113811266068650),(1268,14315123807345938333762),(1269,131955220668480),(1270,136353267253343),(1271,824241204979908742),(1272,96217603424395),(1273,118207634554944),(1274,9597206592),(1275,8486326528305781686406),(1276,83572480917528),(1277,2892111),(1278,2596420805395976107827093830156302),(1279,2842967),(1280,132505111470256),(1281,16644055165),(1282,1085494517078286505),(1283,12654961887705280593958),(1284,2231322579063163345058535966031894),(1285,1121520016703463627),(1286,4665484109439625037702357391163406),(1287,1026944424662982860),(1288,1044962120432017583),(1289,1040432130981970062),(1290,1040428282691272873),(1291,85766269542459),(1292,38689684934738452953923632),(1293,1035913683047817277),(1294,85769557909565),(1295,5839151168),(1296,1008921227375640728),(1297,108203325476542386792874022),(1298,1035945575864721494),(1299,1085495067303862445),(1300,1017927328997957805),(1301,972895731307430035),(1302,1035923583082487942),(1303,74962293209726508034556072),(1304,13892731023),(1305,16711983288),(1306,132505715417264),(1307,72543814295617704243101838),(1308,123155772080221),(1309,131957301846188),(1310,1080987070167130256),(1311,3039553),(1312,833263249520951440),(1313,14056995480657270898744),(1314,316950433268979299540508573752),(1315,1666447868389384242),(1316,316950433453554841513812787256),(1317,21270102383928393736209292058897662008),(1318,2596428236965589709277856065257489),(1319,8486322025257252348046),(1320,316932297389292601655242932250),(1321,13651113095329265180727),(1322,1085492869623087313),(1323,2028404384168011861222355525255174),(1324,12765709902292852490266),(1325,936862532081139847),(1326,13651153631026661179442),(1327,1116976274834137143),(1328,316950431387276292733838639130),(1329,819690870202114073),(1330,103367400751576146292432918),(1331,1878064824006098994),(1332,10335928343),(1333,3121467),(1334,96216797241383),(1335,28714386558320192837099546),(1336,284754923422195783419971215386),(1337,13651108582383788974135),(1338,284754923422195782868470538262),(1339,96218677321870),(1340,23576857725373137717116934),(1341,788221204657979531),(1342,80273879416966),(1343,94904919870141509616984090),(1344,1121528813870399654),(1345,15975159623998677336106),(1346,103367400751576146292432966),(1347,132506722107441),(1348,1008925625959022736),(1349,1085491220020134095),(1350,2028466290842674116885172300431366),(1351,96218408665137),(1352,113643491624267574021652505),(1353,131953073455153),(1354,136904768684244),(1355,113643749955257344492765209),(1356,1116927895785627673),(1357,113261912252470),(1358,614091105752709613889171071176),(1359,8412728726839155613899),(1360,118211594215559),(1361,68917073721256414755258518),(1362,8486470663288824971407),(1363,8486470663288824971398),(1364,113259898986520),(1365,8412728725738905714838),(1366,111610497712267),(1367,309521584070535900716010537016),(1368,1026938926433427591),(1369,1013428127551529110),(1370,68917073721254765286482070),(1371,1026942225639637192),(1372,1040449725315760270),(1373,114363102478511),(1374,1085497267669557424),(1375,1121521666642092236),(1376,1116994424494465176),(1377,9597673536),(1378,232760536037201907819716591638),(1379,1121523865866666196),(1380,136903694032953),(1381,75264635363109006095352008),(1382,93695994050526330485137446),(1383,75264487681039784630943883),(1384,14362984543),(1385,136905573728361),(1386,117661570023519),(1388,963856087936098331),(1390,14362722399),(1391,117657945497624),(1392,9150404751430072582169),(1393,131955757547615),(1394,91819019985034),(1395,1056865),(1396,977398780709625990),(1397,1085494518957400233),(1398,136905573990569),(1399,15235342503),(1400,828762948898046099),(1401,2596457950851484449261100640747576),(1402,38689684948265196768133182),(1403,316945898985499019732876509210),(1404,1040449725382910157),(1405,38689205310399632647012378),(1406,127007620407462),(1407,1121520016703504534),(1408,11806479192865823457309),(1409,132502963167313),(1410,132505110650929),(1411,62480206769714182362099314979481567257),(1412,72846340947971635288604845),(1413,1040449725517127830),(1414,38690238400125902631952440),(1415,114363102093451),(1416,114363102503054),(1417,1012672734756945604285477224482),(1418,1121523865866707160),(1419,114363102478481),(1420,106390194929471083827028041),(1421,316950432973840415854866948125),(1422,1873567821113049150),(1423,316950433047640904598794256413),(1424,124806851911818),(1425,316950433269060387975448985662),(1426,316950432973831394361021521968),(1427,111229919737759704493457456),(1428,114852675792881974466011165),(1429,13652184952592550117458),(1430,8412683685340961161351),(1431,316945898985363894149721702426),(1432,2596448040076840404199292642230297),(1433,118761685926023),(1434,8486466158589753508040),(1435,1121530462130856089),(1436,338961285132181299076296216168329539731516),(1437,932356183674699911),(1438,132506990485703),(1439,8486475169637500305608),(1440,109413756493959),(1441,1121523865061089449),(1442,1121520017039089872),(1443,1425471),(1444,940931148645387662662274891829),(1445,132506990280809),(1446,8486331036855090659496),(1447,12802616901239355179088),(1448,616566683599825468033232167112),(1449,130307229155533),(1450,127008090284233),(1451,824256049930616982),(1452,950360688727310483),(1453,1121523315976634537),(1454,8560329705974331457736),(1455,1121530463808970968),(1456,113813212225681),(1457,69521647356566367232450760),(1458,132506990485680),(1459,8855486620552901755047),(1460,616566683599825468032359530663),(1461,316945898985377406598475284509),(1462,118761685917897),(1463,33615965075103633936972197323666598654077169107010),(1464,74962293209726508034547885),(1465,75264118786712700272099528),(1466,8892380097151891751054),(1467,1040450275608510671),(1468,1121528814205984976),(1469,6774859662702074282938582587539535),(1470,38689684934738452953890864),(1471,8265082710607321956496),(1472,316949223900419812743795114032),(1473,4888645085047460803088564462534712),(1474,13651153631026661310546),(1475,85772309971079),(1476,38689205305894383349112858),(1477,100615380738099),(1478,1040432681274695830),(1479,316950433269060380278733127740),(1480,100949106390483070995275783),(1481,8264825944946160115767),(1482,316950433268988321034756644893),(1483,132505111232685),(1484,940873120095320660024565923891),(1485,114363101986955),(1486,2596457950851484363689407642271773),(1487,968389931650171026),(1488,277331515718236839119298248748),(1489,277331515718236839119298248765),(1490,111829918476953286232129607),(1491,968387729405657223),(1492,8265109701964690702432),(1493,30225064149931420949954570),(1494,32946106614362808659296262),(1495,20771479616325677961960456857401491490),(1496,309521584107429388863429632025),(1497,75264524642109967228846280),(1498,118761685434451),(1499,98416425255046),(1500,111834825765742652951044146),(1501,940909693458729988909940834361),(1502,132506721845421),(1503,316950433047627377855248687152),(1504,968389378673074311),(1505,788210208669253766),(1506,9187487456740995465360),(1507,11806713414681264357435),(1508,1008859097451700283),(1509,125908511481958),(1510,118761685926041),(1511,100949364644907249755070534),(1512,1666456664415027250),(1513,1121515068766748853),(1514,114363102224526),(1515,556757449782777159774275282973507859963922),(1516,118761685942470),(1517,127008090284167),(1518,8412692696942356586638),(1519,1783487032405360684),(1520,118761685827719),(1521,316946806270182060711270277182),(1522,27112816739),(1523,118207567044679),(1524,316950433269001833483577524284),(1525,2596388618048186536244432255549496),(1526,127008761258150),(1527,1967626492090138453476072908783645),(1528,8560329705972183711912),(1529,15200693613227263066160),(1530,828762947153215635),(1531,128107534688406),(1532,96718677800186443045756969),(1533,127008760782983),(1534,113643749973274493660758072),(1535,100616455241874),(1536,136905572950073),(1537,614085967264501865862002835606),(1538,1878064273109434418),(1539,9187564044325960188108),(1540,1121521666105204940),(1541,8560329705974532849870),(1542,963870935705796694),(1543,9187564043226448634072),(1544,1121528813668991177),(1545,7896030706951422820438),(1546,101167352037514),(1547,96718788498638895332155448),(1548,11806492736650255753264),(1549,123155570753552),(1550,1121521666038046921),(1551,106390195001530327535157327),(1552,72846267097940547285344390),(1554,8121131098),(1555,1049465171377447046),(1556,1035947225669755014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395259,get4 s2395259 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395259 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169429f88271355 0x24743208a910be2 0x119417a869d0d3e 0x6f434088c7054a) (w 0x84c10881f50462 0xf9c571821f0c8e 0x1e1c56f8369077a 0x26dc0b3816501ba)) (q (w 0x22f43fb888515ba 0x185430c861109a6 0xda656889b909ce 0x18e031806514ad) (w 0x4ce09980cf0299 0x169a323c5530b61 0x1bf44374681879a 0xf2440a84e48e97))) (q (q (w 0x18ac1b247658c56 0x205626184e086cb 0x23da413c19503c1 0x54426549ab8c5a) (w 0x18ac493415189e2 0xb3c541861a924f 0x12d45a784a69373 0x1aea4e0c6190c26)) (q (w 0x270e470800d0012 0x34004817d0419 0x295e006800902f6 0x217400680090fcd) (w 0x83402a8ae49507 0x3c52b4a91841e 0x2b5e213841094af 0x24006800f135d)))) (q (q (q (w 0x21c4d74adb90ea 0x204043818c95bb 0x2b96063828695c7 0x5f256ec08115b9) (w 0x83410881db010e 0x4ac5e64b4f844a 0x30ae0b288709847 0x21b21d7c3af0be1)) (q (w 0x6bc40c4c2d88ba 0x20d4174884e985f 0xcda617cc2f1863 0x130c6154bed97da) (w 0x2dec61685f09857 0x1bac37786c1123a 0x4ac43883cb09c6 0x186430b861302ca))) (q (q (w 0x2344358c2b0512 0x4ae40c807b0efe 0x4ae095815d0f89 0x4ae09585cd10f5) (w 0x30ae43b831d10d9 0x4ac43e82b31861 0xaac41a412b82b6 0x30ce4278adb05d2)) (q (w 0x84c10881dd039e 0x30ce0ee8c32986b 0x89443c83d90c85 0xaac1598adb10fa) (w 0x1f143bf8871106a 0x5740b1816505d2 0x30cc107884f10f6 0x18643098c350392))))) (q (q (q (q (w 0x4ae09581571032 0x4ae09580f91861 0x190e0e781c90419 0x21fa619c4b50781) (w 0x774109412b8256 0x30de4b6812a986b 0x1bb44ef869310c5 0x184c16e84c309c6)) (q (w 0xf2c43382e50c32 0x56a61cc2e510ca 0x30e442c496b92d6 0x1df40ae81650f86) (w 0x25ac429815b00f6 0xacc09582e5186e 0x4ac17282e71066 0x259c095496b824a))) (q (q (w 0xf2c1ec88a0986f 0x12cc25a87da9873 0x30dc0d682129877 0x12d41e085a6987b) (w 0x1f0c42b853507b2 0x2194430885f0efa 0x186430b86130282 0x30cc42b43c185ca)) (q (w 0xf640a185a70f86 0x217c3be87e70a6a 0x185c309886510c2 0xf061e082e50c32) (w 0x88c0d7816510b2 0x83c1098215044a 0x25ac09582e5187a 0x28ba619cc370566)))) (q (q (q (w 0x1c0a61ec1970afa 0x218429a821f079a 0x2a9442a831d187a 0x6740d7820910be) (w 0x219430b8613050e 0x3243be82e510a6 0x1ec15782b3018e 0x30cc61b80f9011a)) (q (w 0x62c09582e512d6 0x25b461980870102 0x217400747038256 0x1c0c619ca8312d7) (w 0xabc155812b05ca 0xb946194703986e 0x30fe0438210987b 0xabc61e81dd12d9))) (q (q (w 0x4ac3818c370556 0x1c0e61787ea8257 0x4344f780c7050e 0x5c423e82ba986f) (w 0x43414381c9187b 0xf846044c41832a 0x7dc62080af0576 0x7c0e48195032e)) (q (w 0xa1c0d78339040a 0x21e20fbc34b021a 0x21f41de83eb1256 0x1ac6048871015e) (w 0x59c3d1887510ee 0x13bc38d43e196c2 0x11340b888751546 0xce40fb83e1021a)))))) (q (q (q (q (q (w 0x186461b81af040a 0x11341a581410512 0x55c0648451003e 0x4ac4f780c7050e) (w 0x2e74431401f821a 0x3c156886510ce 0x21743e1885703ee 0x55c00f82e512da)) (q (w 0x50409582890c26 0x114c06382870392 0x27bc0648451089a 0x11d448c401f821a) (w 0x7de1158a891546 0xab4432895710c2 0x21743d0885f12d6 0x504095861305ca))) (q (q (w 0xc5422981c9033a 0x31c14381af0672 0x324228844d0696 0x7dc19c43e1821a) (w 0x7de228844d0696 0x21f40fb893d10f1 0x21dc43a8adb055a 0xa2430b861307c2)) (q (w 0x114c0e4819d0282 0x3242288315089a 0x4340638287035e 0x6541118c3c83ef) (w 0x504095820f03ee 0x113406382870392 0x43400f89ef0192 0x7de4b68702803f)))) (q (q (q (w 0x27bc0638287003e 0x6bc047401f821a 0x7a381caa507c3 0x4340fb401f82ae) (w 0x1c6e1568ada83ef 0x246619c83090821 0x2c49ec73f089e 0x7dc0d78aa7003e)) (q (w 0x18fa4abc10d04ea 0x6540cb82bb16a2 0x13bc1f3844d0462 0x242c54880ad02e2) (w 0x7dc0d78957161e 0x17402d800b0256 0x43400f80550286 0x1e5a0fbc2750392))) (q (q (w 0x1eaa4abc7d908e2 0x2ffa4b5c8c708e2 0x4340fb801f0016 0xce45fb8ac6803f) (w 0x7de15d8c3d089e 0x7da4b6c3cd1255 0x102c03d812b10ba 0x2a9406582870392)) (q (w 0x43404089ef011a 0x15625a8c01f12e6 0x29542dc4b9d97ee 0x2e440198062986f) (w 0x192c36080990136 0x14d42d3872f0e4a 0x30dc43083cd043e 0x5c44278865173a))))) (q (q (q (q (w 0x184c5a88249055a 0x2c403786190c2e 0x1f9442d885d10a2 0x1df4429812b0f42) (w 0x102c42f87c300f6 0x32c14382090392 0x2044f7808d154a 0x2d4600f8973021a)) (q (w 0x24742f885cd10cd 0x184c1e683a70d8a 0x1df442986190c2e 0x30f6432845310c6) (w 0xaec0e781d5186d 0xf2c4fe4c4188ea 0x27f630c86170c26 0x11f46208c3d10c1))) (q (q (w 0x114c18a89fd10b2 0x96c065844d08a2 0x4ac14481af050e 0x214c42e810d00de) (w 0x25cc03d877d011a 0x196409f8afa987b 0xd845468003095e 0xc8418c86c1074a)) (q (w 0x184c27289fd0dd6 0xe1e586190c2e 0x1bac27184b310cd 0xc2298b7b0d82) (w 0x58442b88590796 0x217c5a883fb028e 0x214c3be8c3d154a 0x184c428885b0fca)))) (q (q (q (w 0x1ec03786190c2e 0x2044f780b1011a 0xe086801f12e6 0x138c43784b310fd) (w 0xf2c5bd86c10dd6 0x43430c86170c26 0x1ec3bf886b10e2 0xc861728973011a)) (q (w 0x1dfa32cc1dd0419 0xc172897300f6 0x27f44354b51803e 0xa1c0658451062a) (w 0x21e261ec453035e 0x21dc43e896d146a 0x186424b87a310d6 0x102c172812b0512))) (q (q (w 0x25b60868973154a 0x21e43b2835d0afd 0x21ac56d8b090626 0xab42fb848110ea) (w 0x724105820912da 0x102c06584f9050e 0x186430b8c3d154a 0x25cc046810d00de)) (q (w 0x2d44438845305ca 0x25cc04089ef0642 0xc172810d003e 0x28542b4852c8643) (w 0x96c15d81cf03aa 0x2dba2bfc1af050e 0x129418c84b9097a 0x1b044cf8641074e))))))) (q (q (q (q (q (q (w 0x14d42f987450e9a 0x2e7461b8879079a 0xa1c09c81c90412 0x21dc1fd80cb10de) (w 0x11f443e857f154a 0x185c309845308ea 0x1bc09582890c32 0x21ac439886910ea)) (q (w 0x25cc03d877f011a 0xb9408681610f8a 0x1b8c384851e8633 0x12b443c84a50a6a) (w 0x186430b84f1186e 0x12e609c82e510ea 0x12e443e82ad03ed 0x21dc19c8b6d17ee))) (q (q (w 0x6740e481af0412 0x32c18a886f050e 0x113422783fb0816 0x58443a87c50632) (w 0x27bc00182e50642 0x4ac03d808d0102 0xe086801f12e6 0x2d1a00fc0cb0395)) (q (w 0x1c0d940038006 0x6b412d82868367 0x7de0958b470576 0x73c0e48c3f168d) (w 0xc6408681f68633 0xb9456d43218006 0x6b40438c351506 0xc6419082ad168e)))) (q (q (q (w 0x56a001c003000e 0x30c218cc08114f6 0x12d43e1432192ce 0x7240dc44b990b2) (w 0x1d36107820d010e 0x56a3b2c0030641 0x28d6085896d810e 0x27ba1d4c3a90dc5)) (q (w 0x102c18946e3821a 0x42c012815a94f7 0x1f3426188c89507 0xf2c3c94aa59876) (w 0x1b3e36788a29613 0x1744408853b11e1 0xeba5a8c4ff0b9a 0x29925cec6190c26))) (q (q (w 0xea425346d58daa 0x10121d4c6190c2e 0x2f0a202c36106be 0x21c1094a319462) (w 0xc1c18484ca9863 0x30ee1e68878986f 0x84251ccaa51471 0x84261ecbfb0362)) (q (w 0x2edc013c021004e 0x310627c856c987f 0x17ec2fe835716cd 0x10bc1848b689887) (w 0x2eba5b4cc43048e 0xa7e153829f08e6 0x168a153c30d07e9 0x27541d045a38a6a))))) (q (q (q (q (w 0x295427849d58876 0x246e10a891a988b 0xa14042808b176d 0xce2623c21104fe) (w 0x2f662088bd9000e 0xd0626c84e70681 0x17dc0ea83570ab5 0x31262a8852c8ab7)) (q (w 0x269657389a510e1 0x2b9e317829316f9 0x1e82562c4031589 0x1e7a625c86508ca) (w 0x20d2626c84b08ca 0xb2174c2e905ca 0x313e0438109035a 0x1eb2628c17b1829))) (q (q (w 0x2352629c45d08ca 0x315662987b908be 0x315e45584710f51 0x171a62cc25f003d) (w 0x147c3828733143e 0x56c046886b063a 0x21dc4bb80c710f6 0xa14119819d035e)) (q (w 0x172c17286170502 0x76c13d821292ef 0xb940848103135e 0x31141a98b6684f7) (w 0x10c41234c5b89e2 0x2dd42ab4c5d8bfa 0x31742784b7586a6 0x9ec13f81af16ea)))) (q (q (q (w 0x26bc0ac8adb03b6 0x14cc4bb81090206 0xb9443685fd0c02 0xc745cd886a84f7) (w 0x182c3ab890f0a3e 0x21dc62d84ad09da 0x9fc16b819d035e 0x9ec12f85e110fe)) (q (w 0x40c0848159135e 0x21d430b861312ee 0xb940b087c510da 0x180429985fd0b96) (w 0x15545678c1484f7 0x59c300827b034a 0x26bc5a78ace84f7 0xab456d81030212))) (q (q (w 0xc644d749778562 0x155c1a68359189e 0xa1c0ad80c7169e 0xac41568adb12ee) (w 0x31041ae83a88633 0x21bc0ff84bd0272 0xc740ee820d10fe 0xc64037808d10d6)) (q (w 0x5843e2886d10ee 0xb941568adb02ce 0x1a0218cc27b0562 0x172410a87370c82) (w 0x287c279887b041a 0xa1c298823303ba 0x2340ac89f5066e 0x153c43c8c35010e)))))) (q (q (q (q (q (w 0x184c29983190a96 0x59c3bf886d0c2e 0xac417282ad15b6 0x2e54437431984f6) (w 0x18643098a1f10fe 0x17e42e583a985ca 0x25de17281610f8a 0xfde184830d07ed)) (q (w 0x27d658a8ac709e2 0xb94436897710e1 0xb94438831912ef 0x172c1d4886c8633) (w 0x1c9c43543a985ca 0xd4c1f38556958f 0x10d21a9c08d0772 0x76c0bd80c9017a))) (q (q (w 0x316c0378b7502b6 0x185c1de84ed074e 0x100c2d441db8c32 0x21bc12b8067094a) (w 0x21a4097814d029e 0x30ea12bc4ad10e6 0x1bc10483a70b6e 0x18342b7825702b6)) (q (w 0x76c27884ad0c16 0x197c36486e513be 0x147c386870b0e0a 0xb5c1a9886b063a) (w 0x17e42998c2710fe 0x186430b86130752 0x1f1443e886d10ea 0x6740b3877f02c2)))) (q (q (q (w 0x6b40edc2e510ee 0x2b6c18c81af04f2 0x21c413d82b1055a 0x116422f846310fa) (w 0xba4229886d08ca 0xce212bc2e50f46 0x65418482311516 0x2a4456b81cb0822)) (q (w 0x16c238887102ce 0x2b744f7887d12e6 0x6940d781ad0bfa 0xa041428c590196) (w 0x434001844f089a 0xb9422987a304ae 0x315c45b400385d2 0x117c44a425798aa))) (q (q (w 0x97c13f427b8f4e 0x11241a68b3e85d3 0x1edc22f88d28633 0x20406589ee86a7) (w 0x25cc51a844d0502 0x15c10643a9821a 0xe0018b4680af 0x21b2382c08102f5)) (q (w 0x180443e845d0e22 0xec1838359069e 0x114c14281a5035a 0x21f21a7c0f910ea) (w 0x10cc5e685fd185a 0xd3c09680df0856 0xa04229816302ba 0x4ac190887101f2))))) (q (q (q (q (w 0x59400182e5168e 0x2143ef40038006 0x15e02b821081bf 0x7360e881cd0421) (w 0xd3e6138b750771 0xd66056848302e1 0x74a215c2e517dd 0x12542fc470b863a)) (q (w 0xc2c28583110a0e 0x1afe33b86be892b 0x1c3642383c91071 0xda2388c2cd1351) (w 0x32456b4369886e 0x26a62838b668fbf 0x315a567c10d1819 0x188c60c4ad798a6))) (q (q (w 0x249e2c3892696cf 0x191a3a1c00f0e85 0x187434943e587ca 0x1a4e2698a648c8f) (w 0x2db211fc1dd047d 0x13543a94a6586a2 0x2db61858c108ea7 0x26823b7c61d0edd)) (q (w 0x25cc60949a185ca 0x30363158c1e97df 0xbc2340c5870d01 0x18845864c118c5e) (w 0x16a628185a8961b 0x180a2d5c2fb0b55 0xb94530460389aa 0x37e00280de94c3)))) (q (q (q (w 0x310a524c6131491 0x18944a44c139466 0x2bce30e8af29293 0x29124cec61d1339) (w 0x14045d74a458c46 0x122626a8488975f 0x2cc24cbc4cd132d 0x134c38b4b318c4e)) (q (w 0x128e26684a28e2f 0x2d222a0c4ff0a81 0x18844014b498c46 0x2efe1728bbe9007) (w 0x26e24b8c2e712e1 0x13fc29d49b985ca 0x275626b89d48a77 0x2b9a494c6271251))) (q (q (w 0x173c5a84ae785ce 0x1c0e011870296a3 0x2e0a03cc61500f1 0x13441b24b838c52) (w 0x2c1e3148b0686cb 0x5b25b7c58516dd 0xc08d416d85ca 0x145e26685168237)) (q (w 0x2a12116c4cf0459 0x12042ea4a8589a6 0x30362688c0c9833 0x2dc2530c62314c1) (w 0x18bc4cb4b71832e 0x1c662698718932f 0x26e25dfc623177d 0x134c56249b98c46)))))))) (q (q (q (q (q (q (q (w 0x1e6307807889a7 0x2dba1a7ca77069d 0x18bc0b64ac58c4a 0x2ce63178b3882db) (w 0x2f0208dc1390235 0x6b45ff4b6f8042 0x307e16e8a449783 0x17343a74c2d90ce)) (q (w 0x1a2c2d3474f950a 0x185c30982150412 0x74c0378a688d17 0x2e1a61dc61313fa) (w 0x149c4d94c43800a 0x1e5262bc02b18a7 0x1f2262dc8a70796 0x83a62ec7750796))) (q (q (w 0x317e0468abb0aca 0x147a630c2ad0501 0x58461b4c63863a 0x2bc60818af098cb) (w 0x83c0d681df135d 0x1d0a633cadd0422 0x305414081a5172e 0x31a6081800b15e2)) (q (w 0x31a25cbcb9715b5 0x16e443a85550e36 0x21da38dc5b70afa 0xa1c0ce81af18c6) (w 0x21b43a28243121e 0x1d940ea85f3172e 0x185c3098c690512 0x14cc08188750006)))) (q (q (q (w 0x16dc62f886b0b72 0xc845a3871b10fa 0x158c2d9471b85ca 0x77412d8adb03aa) (w 0xb941068c15050e 0xc84081800b168e 0x2ef62998bbc972f 0x1c24156851f15b6)) (q (w 0x10ec3a786d710fa 0xc30c86170c26 0x6bc43b81a5033a 0x21b41448b470642) (w 0xeea3a7c2e50eca 0xc74435808d091e 0x21ec3a78c5f862a 0x21b443f8a1f10de))) (q (q (w 0xc840d788770eca 0xdb23a7c2e5168e 0x83c620808d0706 0x2bc456d857d03ba) (w 0x2e5c0d781a50e9e 0xc840058b4705ca 0x319c190471b8e36 0x1c6e1728b470e36)) (q (w 0x1d3e55d8c210e4d 0xa044f780cb154d 0x31c0e54b978eca 0x72c0038a2c9843) (w 0x14242d94a2d8f7a 0xc744784c698a0e 0x5641424c6b914e 0x6bc0d28a2e98db))))) (q (q (q (q (w 0x304e0d78c1298df 0x1f12636cc6d0421 0x287c21d4c7182c2 0xc741d386c513a6) (w 0x6bc3b2887710da 0x186430b82870502 0x2b74081806f0006 0x1ec3bf83cd0642)) (q (w 0xb945a3808d10d6 0x6bc13a8b6898e7 0x31cc190824310ea 0xb945a38add10f2) (w 0x2da60ee8ada84eb 0x90c10687bd0562 0x1c6c43c8c730642 0x9d41728b4715ba))) (q (q (w 0x97c61042758e36 0x2da2610c15b0502 0x26bc0638281055a 0x6b40d2815b00b6) (w 0x2da61728b470642 0x83c5b4810318cd 0x2d1c19082750422 0x16c4f7427585ca)) (q (w 0xa1406381ad1522 0x5fa5b4c7650502 0x84410781ad00b6 0x147a633c0c715ba) (w 0x17cc3a2890f18be 0x30bc14488770a6a 0x184c1438281033a 0x319c43e80030c2e)))) (q (q (q (w 0x1c6c43c8b6910da 0xb941908b4704ea 0x30be1ae871696d3 0x26bc62fc05b1521) (w 0xc845b481090206 0x28225b4c2e5168e 0x2b1a504c6190c2e 0x14d45048315063a)) (q (w 0x6740d7805f10ee 0x2b744d78211041e 0x424086810310da 0x2d1c190800301c2) (w 0x1c6c172887910fa 0x2da40ad8ac784ea 0xa14095857e98cf 0x2d1c13a8ac70642))) (q (q (w 0x45c03180968aff 0x17cc16f80e904a6 0x24743e287a30bda 0x1b140b081650c96) (w 0xe9c50688710d96 0x14d4436831d1876 0x185c3098877172e 0x1fa419080030c32)) (q (w 0x21ac1e6887310d2 0x25e1728b4713ca 0x1dfc04b81af0afd 0x1ec04380810162) (w 0x2b1c633806f15ba 0x21e45a3887d16d2 0x9d438d832105ca 0x45e081817c812f)))))) (q (q (q (q (q (w 0x3a13ac6130e15 0x14d447e42df95e2 0x25cc19d457f91e2 0x17c02d83bb1216) (w 0x129c4d386468e17 0x4345cf8aa68e37 0x246648c81af035a 0x151a039c0730135)) (q (w 0x152c2fd45478e2a 0xca604483288e2b 0x2062506c24304f9 0x6b40bd4ac785ca) (w 0x12d41ce4af1982a 0x1f144378139073b 0xc30c861302be 0x84a5b4c35d05ca))) (q (q (w 0x17c4f28c3b84f2 0x7da633cabb161e 0x2f0a0fbc3210212 0x2aea639c1030212) (w 0xb943bf886b16d2 0xef41ec83c9158e 0xff42f281da96d3 0x65438b834b0576)) (q (w 0x6bc118886d0676 0xa1c43781c90eca 0x51400380c70502 0x27940b28161025e) (w 0x2aec639831506ba 0x21ac438808d072a 0xc3bf83cd07ae 0x2b1c04b832105ca)))) (q (q (q (w 0x76e5b483bd0b1a 0xb940ed816710e1 0x180443e41db96d2 0x6741a58a090a6a) (w 0x21b437d8877069e 0x25cc509821301c2 0x2c3c18a805f13ca 0x21ac1ca8abb18ce)) (q (w 0x21c40b3877f079a 0xef419082e50006 0x2b1c040800516d2 0xf3444c41db83b6) (w 0x22c52d43d78f12 0x17ec12f828087fb 0x2da616b86468df7 0x319e476853511f1))) (q (q (w 0x207263ac00f1785 0x85400186170c26 0x248240ec1db012e 0x85400186170c26) (w 0x1be2490c1db012e 0x2394004800d001e 0x26bc0d68c3498ef 0xb945638add0642)) (q (w 0x7fc5568c4098f3 0x7d456e8a1318f2 0xc841568adb158e 0x30ec1728097039e) (w 0x2b6c0fa8ac715ba 0xb940e78321055a 0x2fb42984aad812e 0x1d9c50f85c897db))))) (q (q (q (q (w 0x21b40ed868b0e4a 0x40c143887b0466 0x30d40468bed09e6 0xb940e782ad15b6) (w 0x1c1908097158e 0x25da345c765155a 0xc542918ae913fa 0x1d940018bed0d16)) (q (w 0x1bc00382230efe 0x2b6c61a808d10d6 0x2b1c04b81cf055a 0x1a2e1908aad05ca) (w 0xc741ae8a1f13a9 0x185c34588771882 0x1d9443681db0006 0x23443581ff03ea))) (q (q (w 0x73c1568adb186a 0xb945638321012e 0x310450f8c2e8d17 0x25de1728003063a) (w 0x21ec5ca8abf0375 0xd3c50f836710fe 0x2f144bb886b0c66 0x4bc0a0886f0f8a)) (q (w 0x8240d7887702b6 0x2ab400381030d16 0x2b6c0fa822303fe 0x21d443e886d055a) (w 0x18643098765039e 0x2b1c04b832105ca 0x1a2e0818bf48377 0x25de002836b0c65)))) (q (q (q (w 0x2bc4639868b13c9 0x7fc51d49fd811a 0xdac6208abb155b 0x27f404680050e16) (w 0x2b1c04b832110d6 0x304a385c2e50b1a 0xa140d68aa718b2 0x2b1c190810d0502)) (q (w 0x77c60a4ae98b1a 0x19045934bc5840a 0x10ec1ae86d70ada 0x2f1450f84f913aa) (w 0xe4c574886d063a 0x185c309850d0e16 0x85419080030c32 0xb940ed8ac7012e))) (q (q (w 0x6bc0db8c148e17 0xc84172870b10ee 0x40c0ad470b958e 0x2ba60038af093ab) (w 0x6ec172870b10f9 0x22ec34988aa8377 0x7fc620470b91a6 0x21c40b38b278462)) (q (w 0x1a2c57884e500ba 0x169c396899302b6 0x8240d282050a6a 0x184c5c6828510ee) (w 0xb9400186190c2e 0x2b1c04b82150642 0x2f160dd81db0b1a 0x14d414381af10ed))))))) (q (q (q (q (q (q (w 0x73c15d892104b6 0xb945e282890256 0x179456380970642 0xc540e949218376) (w 0x4240db89ae978b 0x2b1c19089210206 0x16f443d4bf585ca 0x1b44487843d0a3a)) (q (w 0x207429a85a70e4a 0x2fd40ce81af10ee 0x186430b861310da 0x25c10a82e50006) (w 0x3840dd81db158e 0x6ee1908921021a 0x76e45a85cd1171 0xa1c0fb81030319))) (q (q (w 0xc8460a825b055a 0x21e4114822515b6 0xb9404b8ac70376 0xc840d781b703ef) (w 0xf2c13a45bd958e 0x1b40b0887104eb 0x21dc0018c410af6 0x8ac3bf82250b7a)) (q (w 0x25c56381bb10f2 0xb94190897310da 0x2f0c6398a0c80db 0x18240ec20503be) (w 0x56c0708c7300da 0x8a41128adb103a 0x25cc3a7886b012e 0x6ec43c8ac70642)))) (q (q (q (w 0x6da030c5bd05ca 0x1840ad8c7304f2 0x16c2030c321158e 0x26641d083bd0ac2) (w 0x10fc50486d70a66 0xdac0ce886b063a 0xc30c8617036e 0x21b456381bb10f2)) (q (w 0x56c070832112e6 0xb942de887706ba 0xc84030815b18e6 0x27043e24061958e) (w 0x2f0c438814110de 0xd7402e83bd07ce 0x21e45638727072a 0x18409782e50376))) (q (q (w 0x5c41ac812c80db 0xa044fe825d0286 0x1d3c01d8765021a 0xf9c1d5834907be) (w 0x8ac43a85bd0642 0x21e4114822515b6 0xb9404b8ac70376 0xe7212ec06d00c2)) (q (w 0xa021acc6190c26 0x287c38b439d8eca 0x90c437839d10da 0x2aec5e18c7306ba) (w 0x1b418a825d161e 0x2b6c190800310d6 0x6ec43c8229044a 0x4bc1728097158e))))) (q (q (q (q (w 0x12f443f406d80c2 0xe17280030e32 0x21bc3e2831d10f6 0x2f0c5cb814110da) (w 0x2b1c2de88770642 0xe4c030812f05ca 0x2464209425d80da 0xa1d5cac70642)) (q (w 0x2a9c4364003863a 0x1f1443d83ab0006 0x16c0a1821310de 0x21dc563825d0016) (w 0x18409782e50b7a 0x1840aa806d0726 0x40c12182868007 0xc840018add0412))) (q (q (w 0x21e4114822515b6 0xb9404b8ac70376 0x140d681f68007 0xe56383210006) (w 0xa02030c07f015d 0x100c2e1406d8202 0x2be235829e812f 0x239447085cd11d1)) (q (w 0x3400781808377 0x5ea0fbc5050012 0x10a4123425d801e 0x23dc2e688f2853f) (w 0x1f5c25e88c485cb 0x16f633286948757 0x20ea332c5cd1095 0x10c41354695989a)))) (q (q (q (w 0x1c5e29a85ee8daf 0x18a198c08b0661 0x53c0a680cf01a2 0x33e13484e080c7) (w 0x2ada134c3db0d61 0x207622684510696 0xa0248cc4650d25 0x1da43234921820e)) (q (w 0x262432349c18c3a 0x1ddc3004a0d89c2 0x4345c64ab78bf6 0x2fd611c826e958f) (w 0x30be15682b103ed 0x19f461dcabb0f39 0x1ec45548adf08f6 0x208c40e44e989d2))) (q (q (w 0x1ec41c286cd06d6 0x58461b86611876 0x139c2748adf06d2 0x191a274c4e709da) (w 0x1e7233ec2f31336 0x13a4554481d8102 0x10dc085882289d3 0x266e2c389f89047)) (q (w 0x27e6007800902f9 0x3c00680090fe1 0x90c13f4adf913a 0x31e65a38070989b) (w 0x8325f8c54b17e1 0x113263dc19d03ae 0x189c49c4c7d81c2 0x3206313893a98ff)))))) (q (q (q (q (q (w 0x1ada566c0031599 0x2364006800f0012 0x270e00789c29907 0x3216001861f0ed9) (w 0x76249ac0031269 0xc15f82c1009a 0x294e2018a52990f 0xb042e3849d0c15)) (q (w 0x183c347873313be 0x28401d449d8c2e 0x141c2fc40a186aa 0x188c4bc43558a16) (w 0x2df614a8b7c92f3 0x2b7e15a82b715bd 0x932644c16509cd 0x16241d34c8b80f6))) (q (q (w 0x6545604c8d863a 0x245648a84a69583 0x1834647c62310d9 0x1a8c5b3886c9923) (w 0x1f2c16b8c910ec6 0x85459e856f02c2 0x16e41a58c45095a 0x29543a48313069a)) (q (w 0xf442714749915e 0x1d840c389930d5e 0x119c522860b053a 0x12fc3574c9188da) (w 0x32561528c109927 0x1ac2589c2d91625 0x2c6264bc4c1097e 0x13046494b1988da)))) (q (q (q (w 0x321c0c181a29927 0x2fd411c8acd002e 0x68a64cc93f138e 0xa3c31e41a3802e) (w 0x102264dc573052e 0x30ba204c4990832 0xdfc2bc449983ba 0x327625984e28af3)) (q (w 0x325a64fc085041d 0x130c3e54ca18c76 0x22c0d682109947 0x2a1e1f38a86994b) (w 0x2f7a624c1a91891 0x1f430d4bdf8cc6 0x2cd4184874880fb 0x19d464c474987ce))) (q (q (w 0x326602686390cde 0x291422984ad1515 0x329e45a81db155e 0x2792654c16115b1) (w 0x2fd416080e1025e 0x8e400189c7127e 0x32b60ae8ad89957 0x138c1ae83bd1575)) (q (w 0x1a44372899314b2 0x22a42598cad0582 0x5c64c4cad8006 0x2b3416082bf016a) (w 0x1a644e3893f17ea 0x326611c800305e2 0x1e12657c21f0d01 0xf2c49c4cb182ce))))) (q (q (q (q (w 0x57445587cb0986 0x1ec3c28c8902ca 0x8541074c89912a 0x26e64dc8bbf03ae) (w 0x25e264cc5891931 0x83410a8c9915a2 0xafc44a819d03ae 0x271c49f8cab159a)) (q (w 0x1fcc44182f10d32 0x8e416786230006 0x32b45124979916a 0x161c65688949933) (w 0x12cc64c8b391166 0xb3c31180031152 0x32660b288ab09ce 0x32644dc808d1911))) (q (q (w 0xa4c3d4816509ce 0x188c001897913ae 0x20ec45a823910da 0xf6464e483b90aa) (w 0xc49849798c3e 0x275e1e782689373 0xb824d9c0231365 0x106c2ef4c89896a)) (q (w 0x19b633686369933 0x139a523c5cb148d 0xc53f4c9d82c2 0x2b44512893094ff) (w 0x1a6449f8a7e9957 0xc25a8938995b 0x20ee41d88b89967 0x207a410c0031041)))) (q (q (q (w 0x32642e4483b9076 0x19fc3a0819b0b8a 0x171264cc6370c7a 0x1bfc0c3819b0ba2) (w 0x32de0b087ca996b 0x291265cc1d714c1 0x32ee42a82cf0006 0x32f645b8257155d)) (q (w 0x32ec651c15d1945 0x22d40ed8cbd1156 0x215445c82cf0006 0x85c6484cbb916e) (w 0x58c33e87851006 0x220c0ae87cb1946 0x139c00187f3115a 0x215416788ab0c5e))) (q (q (w 0xa8c3d488b503b6 0x22e445b8cbb054a 0x1e1411585b68cfb 0x22cc1de83cb0ade) (w 0x277c60684e30c1a 0x200e35089930d36 0x324615682b10fe9 0x16dc2dc8581180d)) (q (w 0xafc05c85968b03 0x1d3a05cc0030586 0x6bc4988a2506d6 0xb7c5788005036e) (w 0x8a44c88c910d32 0xc4578215044a 0xb3c455862f09ce 0x20ec33e88551172))))))))) (q (q (q (q (q (q (q (q (w 0x31040468b7e8b2f 0x83c4c085b716ca 0x2d960ee857d1916 0xb7c57189c515e1) (w 0x324463681a50fea 0x19f4457859716ca 0x1f2a2cbc81f1076 0x25e4395878502be)) (q (w 0x24fc4cf89df1326 0xbc434c869b0d42 0x18bc27380030512 0x22ac45a8855059e) (w 0xdac4fe4b659172 0x200c1de88951576 0x18bc2738991132e 0x22a42598855059e))) (q (q (w 0x200e45c88ab1076 0x22c430585850ed1 0x31b460981af0b96 0x12cc5b28803042a) (w 0x18bc27380031152 0x215445c82cf1156 0x22cc40f883b0cfa 0x15c61f45978b2e)) (q (w 0x9fe0d78b8d04fe 0x262a2cbc59710d9 0x7540d5467d81e6 0xa940b587a88357) (w 0xb3c2cb8003194e 0x1ea23b4c86d10aa 0x1a6417882a502ba 0x188c00185851262)))) (q (q (q (w 0x200e4368855059e 0x22a456c84bd0e35 0x1f2c45a874906ba 0x165c1f387690d72) (w 0x1c6e4368855059e 0x18241bf81ef17bd 0xa8c45a81db1382 0x1a643ab876f05e2)) (q (w 0x1c6c5128bbf1262 0xc3f988ad0b1a 0x215445c82cf0c46 0x5bc3d4471b90da) (w 0x1a645808785054a 0x2efc49887cb043e 0x1c6c45985851006 0x22e431185970006))) (q (q (w 0x1c6e458886d10aa 0xa943b4c1650f51 0x1c6c45b478585e2 0xa1c0db8ace8e37) (w 0x6bc42a849d0466 0x9fa24ec69b1076 0x2d9c17882150512 0x1ea616786230006)) (q (w 0x22d40ed849d1151 0xc49888b71172 0x284a24ec69910aa 0x21b442a8ca91972) (w 0x1ea2401c83b0b2e 0xb3c311871b093a 0x20ec43688551172 0x22a44ce8cb6893b))))) (q (q (q (q (w 0x21b442a85970006 0x17ba38dc8b5116e 0x6f42998bdf053a 0x8540f78a2f0b66) (w 0x18242b7837f0e36 0x1a744ef891d0c8e 0x1fcc45788ad0d36 0x21b442a82cf0c46)) (q (w 0x1e142c688b5116e 0xb3c31185970006 0x6f645b886d10aa 0x24bc2f780af0ed1) (w 0x1a744ef891d0c12 0x1fcc45688830d36 0x87c65840af8a6a 0x22cc0578b670e37))) (q (q (w 0x188c2cb81db037a 0x21b442a88b9059e 0x1f2a057c8b1116e 0x12f44c58bef0282) (w 0x191c0d9808d036e 0x6bc45a88a915a2 0x1ea434d89df1076 0x20ec40f849d015e)) (q (w 0x21b442a88b9059e 0x13243e540af916e 0x22a455f872b16da 0x267c4ef83e70d72) (w 0x1a6434d8a25127e 0xc4578b67177e 0x6f645a88b90c46 0x1ae42db85610e91)))) (q (q (q (w 0x1cac65b41db87ce 0x1d5c32286e5093b 0x2894655861b12ba 0x188c00188a903b6) (w 0x6f410a88b51172 0x21544368597015e 0xcdc0038b4e837b 0x2db43008a8b1922)) (q (w 0x152c4038a11162a 0x165c45781bd035e 0x2efa0dec83b015e 0x22a20edc5850e36) (w 0x24fc4cf89df093a 0x22c43d486990d36 0x22d40de88b303b6 0x22e431185970006))) (q (q (w 0x6f641d886d10aa 0xd7430585c10951 0x277c31984bd0e42 0x6b43e5893f133e) (w 0x30d40b086990d36 0x27f41448c9105e2 0xb3c311800312ee 0x22a445a886d1172)) (q (w 0x165c568808d1952 0x215441d80af037a 0x6bc5478802815f 0x6f4568808d015e) (w 0x2be40f883b1172 0x21fa0dec1a50f79 0xa543e041db8e96 0x23f425988c6893b)))))) (q (q (q (q (q (w 0x165e20185c68953 0x138c22e83cb1149 0xbf4220471b89c2 0x844038474985f2) (w 0x1d2e10a806f033a 0xbd23b4c5550b71 0x1ea614887858436 0x29da171c5bd05c5)) (q (w 0x12cc30545bd810a 0x8040fd89808fe7 0x116c1e281d283f7 0x22c1094201862e) (w 0x138422e8792862f 0x3174394471b8e36 0x316c39448038fb2 0x1c6c40184c311fa))) (q (q (w 0x1e0c1e4878e8e37 0xf2c3c647299872 0x2d742c488d89007 0x14141858507113a) (w 0x15462a8852e903f 0x139425983cb112d 0x12cc5c7486d89c2 0x22a6111820e912b)) (q (w 0x22be52f8ae10f3d 0x24be52f8a990f45 0x61a4c5c3cb0f0d 0x6941084a258542) (w 0x27e2547c227145f 0xc5454249f9801a 0x270e47089c29533 0x2b3e3c982950ef5)))) (q (q (q (w 0x1bce1e486f31819 0x2b663ca84b30f0d 0x2b863ea82dd11ed 0x1f225a7c2890c01) (w 0x17b25b2c8970272 0x1b25bfc50309fe 0x18025c7c2890466 0xdec5d14c078a96)) (q (w 0x129a5d1c6070c16 0x2c7449c86df06e2 0xb1c1014c138962 0x30e600283388407) (w 0x24d261fc2cd0ee9 0x195c09f4c918472 0x12743ec413f8c6a 0x253c14a8c76893b))) (q (q (w 0xad415b88128c6b 0x116c1e2893a856f 0x2400786e88caf 0x100c2e4494f801a) (w 0x18bc5b54c778472 0x1fdc442894496d7 0x1d8c3054ca3917a 0x4ec09e8638994f)) (q (w 0x32ae25a87c49953 0x27e254cc4531531 0x1c5c4324cb183ea 0x1fe238bc85f10c2) (w 0x32de007800d0012 0x22924a7c8dd129d 0x32da65cc7a708e2 0x11c44324cb7917e))))) (q (q (q (q (w 0x32f623887729977 0x138c65c83cb0f26 0x11c447e4cbf89c2 0x32ec3d04cc18f76) (w 0x330e26187d89977 0x33163e484c3114d 0x139427084b318b5 0x32fc2598cc0998f)) (q (w 0x1eec22f88b89993 0x330e66188fc9997 0x1eca664ccc9198d 0xac5534ccd88be) (w 0x21b2667c28508a2 0x332456c88c912d6 0xf2c3c8486d997e 0x2bcc4794ad99146))) (q (q (w 0x2d544a64cbf91ee 0x14341968bcb104a 0x253665f88f4904b 0x97265fc32d089d) (w 0x125a12ec00d0012 0xd2e22684510696 0x215a24bc5350e1d 0x28b45a644b98972)) (q (w 0x316c2618c5c945b 0x1ed422f88b2969b 0x1dd41ec87d498bb 0xef41dc87289993) (w 0x1e8422f885499a3 0x33562e6894899a7 0x28266bc0831309 0x4341ce40a18036)))) (q (q (q (w 0x208e07d8822873b 0xb0a160c0030581 0xc16242c38006 0xafe00182be858b) (w 0x3232390c0030e41 0x18b465744d789ae 0x32262668c88991b 0x1bea353c30f0d4d)) (q (w 0x134458c46fb855a 0x168e31285a289a3 0x1ea24bcc4cd12f1 0xc2c60e47a985ce) (w 0xd0600183408617 0x151a58cc10d172d 0x14045d0454789fe 0x24560018914972f))) (q (q (w 0x10225d0c50117bd 0x14042bc440985fa 0x1bce2c386f28af3 0x1e2597c003165d) (w 0x189c49640798c2e 0x1c463178710925b 0x2df2526c62b1499 0x65c2c04b7d85ce)) (q (w 0x225631088948b03 0x1f2210c6210841 0x133436a407d8006 0x1cae001872a8dab) (w 0x1c6a363c4d50d8d 0xc5fa44cf899e 0x134631384d08e37 0x1fca2d1c5850b45))))))) (q (q (q (q (q (q (w 0xd4418547f38c42 0xd4631586f28617 0x2df2379c0030e21 0x133444a47118c52) (w 0x22561e583a4899b 0xa9a5bec3cb09ad 0x42408b42a78612 0x2f7e041817e822f)) (q (w 0x2dbe5b78025173d 0x2e220fcc1f913f1 0x14d45264b898272 0xa0400f8cce949b) (w 0x2fd632282c0803f 0x1f6a60ecc4b10a9 0x12f43e14c4b8272 0x2bcc2bf4caf90ae))) (q (q (w 0x28e44e0457f8e1e 0x336646a88d311ae 0x10fc349831d1181 0x33761e684d699b7) (w 0x2fb23a4c7491105 0x4e44604cdf82f6 0x293442c4ce18fa6 0x185c430885f0efa)) (q (w 0x117442c4a4d8006 0xc526885590aa 0x23ac2c488a0949b 0x15fc63349039206) (w 0x17343dd457f8e1e 0x233c2c4889898cf 0x33962c488a699c7 0x2532673c08512ed)))) (q (q (q (w 0x161424b457f8afe 0x25360d28c46892f 0x311e46b845d1171 0x2512674c10d0501) (w 0x23024a2c5390a6e 0x255c3e74ceb8966 0x83c0eb82c292af 0x310410383b699db)) (q (w 0x11c41ec892899df 0x21643be85cd0a6a 0x24a6431885f0f42 0x1e20dec1910379) (w 0x244c678c8c10966 0x33ce2c288ed119e 0x23c25b4c4bd16d1 0x161442f4ce599ca))) (q (q (w 0x16144674cf590c2 0x75c15f4cf791a2 0x22cc22e88d099f3 0x21544324cfb91ea) (w 0x33e26180ce90ab 0x33f647a858511dd 0x218442f8cd510c5 0x1d44e24cff90ce)) (q (w 0x1edc29a8bfc9a03 0x244c66089170e8a 0x2ff62bf893108e2 0x340e4898585122d) (w 0x21e443f8cd510f5 0x33543db4d0590ee 0xa943da87bb0f66 0x57c3e14cd59a0a))))) (q (q (q (q (w 0x33545fe40cf819e 0x33c4944bfd89b2 0x21443f288631976 0xc433886110b6) (w 0x2ab41db40cf89b2 0xdac042820f1882 0x285c5f5492983be 0x27bc1448141154a)) (q (w 0x43404689fd02b6 0x1ba42c286b6955b 0x161467988f08d6f 0xb3c2598b3097d7) (w 0x2fac47b87b51186 0x13645fe8cff1a0a 0xb3c2e684cc97d7 0x340c4b587b70f46))) (q (q (w 0x2fac2388cbb1982 0x27ba067c4d9019e 0x6741414beb8202 0x288c2e685c70bde) (w 0x21dc43f887b0a6a 0xf0422983a88507 0x1df410f8241149a 0x217c43185cd02c6)) (q (w 0x4ac427886710c2 0x1822120c4d90006 0xb3c5df85cd0b3a 0x28621e0c8f111da) (w 0x1ac40c383db0596 0x241c4a484230d5e 0x2dfc1e08535120a 0xa8c14e83cf07a6)))) (q (q (q (w 0x2bd43a287570e0e 0x24c43b5857f1902 0x23c467888ec8783 0x341467f83c10b0a) (w 0xf060678c790482 0x15fe25987590fe5 0x23dc17282cf1186 0x90467f8d050782)) (q (w 0x218a1e0c0cf18f2 0x17a42e682f1059e 0x1c5c5c785c68bd3 0x1304651475990c6) (w 0xb3c10c84cd0c16 0x17a43ac8bbf17f2 0xfec23684670ede 0x2bc0808453089a))) (q (q (w 0x1d5c3a2869908ba 0x17a658e87331262 0x1d6614380cb17fd 0xa0c51185e911e1) (w 0x1dac3a287330e0e 0xc541fd8931163a 0x11343ac819d089e 0x1174057810108a6)) (q (w 0x28a4155800e8507 0x3d4065831300da 0x24a419288d913de 0x13e414189030b0a) (w 0x1d640d2844f0482 0x33c0808453089a 0x31e41e0845d015e 0x1ba406489e48507)))))) (q (q (q (q (q (w 0x230c26689031252 0x23dc43082e5059e 0x404226828310f2 0xf04229845d015e) (w 0x33e0678c790482 0x19f2120c07b02e1 0x113405742838202 0x1e6a1e0c45308ba)) (q (w 0x16aa141c0c10506 0x133625384a50836 0x27922f4cbeb0f35 0x2474180467d8206) (w 0xc0637b86ef0d46 0x13942cc85951701 0x44c15d43018602 0x17a46288189031a))) (q (q (w 0x17a6655886e8b2b 0x135a180c3011495 0x1914676490593f6 0x1c3c165853a9497) (w 0x1a641528c951342 0x17541894a4d9262 0x20ba5bfc0f50906 0x92c1344b81819e)) (q (w 0x304c49a83d3082e 0x32cc64482f115ea 0xb3425a8b6b0272 0x257437289310d32) (w 0x95c4b142698006 0x13640af815d0f26 0x1f6400189310dd6 0x161443288c704d2)))) (q (q (q (w 0x203444888e311de 0x23d45c0808512e6 0x251220bc0cf10fa 0x30342d384b1095e) (w 0xb2420b88a50792 0x22444068a190596 0x1c94375887d11c6 0x23d447785851262)) (q (w 0x33c46388650006 0x87c0af8792882f 0x231c13487d9082e 0x21f44718891101a) (w 0x23d4477858510ca 0x2044b94417819e 0x2e3e1a48338928b 0x105c37c867d1701))) (q (q (w 0x542204beb819e 0x303422a849b151a 0x195c18e84d71202 0x2fac45283c917c6) (w 0x2c4471880d118e 0x1bac45b84170df2 0x257436c86c91262 0x23bc2c288650006)) (q (w 0x2dea00ac0cf11ea 0x22941e48be308a6 0x41c4ae86c90cfa 0xc20b86f9002a) (w 0x23bc2c28b8110ca 0x1f6200ac0cf11ea 0x203446382690286 0x161443288e31122))))) (q (q (q (q (w 0x23d443e801511de 0x5043ec4417819e 0x238c448880d04d2 0x231c43288ef0b0a) (w 0x105c37c887d11ea 0x228a00ac0cf002a 0x17c2a240cf863a 0x105e03a824c84d3)) (q (w 0x126e2598ba31271 0x2d4417a81eb05e1 0x1a6425888fb1126 0x2bd437e870f126e) (w 0x33c47645459262 0x2a9a067c693087e 0x3844f84657927a 0x24de0ae87b29203))) (q (q (w 0x33a3c2c2a30f09 0x331c37586d11202 0x33e057845d19ce 0x2141db80370ad9) (w 0x33a01bc1df06d6 0x31e40ef8417128a 0x5743dd40cf802a 0xb3c2bf4901949a)) (q (w 0x23c4526c5cd127b 0x15fc1758b9c96a3 0x218c43385cd0966 0x1174175c003109e) (w 0x2a1433e8c6a9703 0x1bf436c88fb135a 0x26b25cec45d12ba 0x26bc3f386bb149a)))) (q (q (q (w 0x2a1428985ec949b 0x1bac37786d1123a 0x219c2e684b309c2 0x144e22e885f10c6) (w 0x229c367893d10d5 0x2fae2c4867d127b 0x2e74289845d149a 0x2bc0678c791702)) (q (w 0x2fe45a8887697f3 0x2e045ce851308ba 0x2d4605780cf18f2 0x23b42c4867d1145) (w 0x11745ce8a4d16a2 0x33c63c80af1702 0x143c144831a96a3 0x1d9c48e85ed0be2))) (q (q (w 0xc6e27086eb0dde 0x219c25986fd0b9a 0x2402287c85f10c6 0x23c443f88111126) (w 0x1bf425784b11472 0xbac28784d915ea 0x3544784901820e 0x1bb44ef8beb10ee)) (q (w 0x41c175850f09c2 0x12cc5f588f081ab 0x41c175850f01aa 0x1ad450040d59202) (w 0x228c3db80f516fe 0x162425982151662 0x238447d8341059e 0x240406a887b11da)))))))) (q (q (q (q (q (q (w 0x5408382eb0a1e 0x2d4463c80cf0b2a 0x8942be85b481ab 0x32ec4aa82ab1866) (w 0x1d5c24d490190ba 0x304c29d449b9262 0xbd417881eb057a 0x171c11b849b10fe)) (q (w 0x13fc2f3817905fe 0x11b4233851f0a42 0x1cd438389310d32 0x23c20bcc0030ed6) (w 0x1a640bc8877182e 0x29120bcc0031262 0x12cc2e681eb859e 0x2dfc5148ada846f))) (q (q (w 0x21d43d1886b0556 0x8de0018236857b 0x204c4538a2716fd 0x8dc4748cc10556) (w 0xaf61448471057a 0x162443b823711e1 0x13e42c68179057a 0x41c229844f062a)) (q (w 0x277c35e41798512 0xbc44e1869b044a 0x255425982cf0556 0x21ec47088fb0f6e) (w 0x113c238801502f2 0xc144810708a6 0x6740d284f71202 0x102c06587591242)))) (q (q (q (w 0x114c1e0844f07f6 0x2d442ca810701aa 0x33e00a8c79019e 0x17b430481ef0a75) (w 0x17341678bbf0ede 0x1d5c3a28699097e 0x24ec57a83791262 0x21bc46480d58006)) (q (w 0x215c46087f7110a 0x225a0bcc45d118a 0x5e415ec589006e 0x31e427c88c10ff2) (w 0x8321bcc015015e 0x2ba24dc229034a 0x15f45b8417982f2 0x1d0c114894c897f))) (q (q (w 0x5a401d44f78486 0x10341848425025a 0x13dc13e80cd034a 0x3cc5f48a3901ae) (w 0x2abc14482a50f56 0x136446485cd059e 0x215c00188bf10de 0x12fc057845d118a)) (q (w 0xde40bc8589112e 0x33c460801518f2 0x13041518ca28077 0x18240f7846708da) (w 0x3543b789c105e2 0x22142e682cf177e 0x24c43ab86990fee 0x230443788c90006))))) (q (q (q (q (w 0x1fe415e88c501ab 0x35e00a84f91182 0xa0206ac0d510ad 0x22fc557828909ee) (w 0x162444b81070006 0x215c46482cf118a 0x15ec1da40f390de 0x3d45bf8955025b)) (q (w 0x114c4b5844f0baa 0x162425f889701e6 0x31e406b810701aa 0x22fc00a88c50076) (w 0xee06788571182 0x214a067c15918e5 0x2d6206ac85f0b12 0x38413a40d78196))) (q (q (w 0x30ac43540f38efa 0xc175885682d3 0x9d6086865682f3 0x248215eca4d0ff1) (w 0xd0447842eb8512 0x144c49e858910ee 0x331c10a86eb1262 0x25dc63c8417041e)) (q (w 0x15400580af06f2 0x5e401d801500b6 0x31e401b827486f3 0x540058379006f) (w 0xdc057427589f2 0x13e4005827508ba 0x50451c4037802a 0x9d60bc84d915ea)))) (q (q (q (w 0x2ca40e181ef02ed 0xd043b78b010e42 0x21ec46f88fb0fae 0x100c351864513be) (w 0x138457d86f70dda 0x7940bb4379954a 0xbc416082c30546 0x176437b86a30c8a)) (q (w 0x15fc2708a0d0a06 0x105e1a082cf0966 0x4bc289814106f1 0x9d405780b102f2) (w 0xb3c4a589ca84eb 0x231446488570b9a 0x99c13a837990de 0xaf406080c702f2))) (q (q (w 0x151213ac03b006e 0x31c0bc81db05d6 0x1734259831a85d7 0xc6e43b887b10fe) (w 0x105e13384170a1d 0x105c4338aad18f1 0x5e409782eb0636 0x30413a8aa70162)) (q (w 0xec01b82bd0192 0xaf406380c106f2 0x5e601b803b02f2 0xa0c1e080c90b29) (w 0x5e422e8471015e 0x1bda01bc03b006e 0x154319403b9236 0xeb41b6405580ba)))))) (q (q (q (q (q (w 0x9d601b882e82f3 0x23e436a84b311f9 0x22dc07080f904ae 0x1be413a894513e2) (w 0xa0e01b88c709b2 0x2e441d3833f1519 0x24ec36484af112a 0x2194001895d1272)) (q (w 0x162405888e3101a 0x1e4c1e5803711de 0x9d433e807b114a 0xa0c081815b00de) (w 0xb0213ac037118e 0x1a8434882f11716 0xaf60b081448507 0x2ba175c16709cd))) (q (q (w 0xaf4273431b86d2 0x2b5219fc007000a 0x4240ad80870112 0x25fc1614379867e) (w 0x2aba20bc969075b 0xcfc4b9442585ba 0x135444f433f86f2 0x1c5d344bf9182)) (q (w 0xcfc0038b6e89ef 0x228219fc379021e 0x1e1a1bcc8c309aa 0x1354612450f89aa) (w 0x28fc52e45138d9e 0x186461687c28a8b 0x165450b8a448b2b 0x249461f877c8b2b)))) (q (q (q (w 0x29ec55145e785e2 0xa942ca46bd9566 0x11ec2ea45958c32 0x8541078a928d9f) (w 0xa1c07c82ba8fef 0x6240bd817f18a2 0x20c4bb417f831a 0x1e743ad8816916f)) (q (w 0xe4c41787bf136e 0x43419f87eb0466 0x19f40b281610636 0xc6c06e84e712e6) (w 0x13bc5ea820e8eb7 0x59c0d28ac10462 0x1fac143847f011a 0x324063868b089a))) (q (q (w 0xcfc4f784e70eb6 0x9aa3adc31b021a 0xd542268acb0852 0x1b3c086875b08fa) (w 0x2a42367c4e70636 0x27dc0b38a77164e 0x20c4b9805d00b6 0xc6c08686cf0016)) (q (w 0x179a367c33f09ce 0x1a322f3c6190c22 0x185429a851f17ce 0x1a7448e8699121e) (w 0x27d45fb826a8c2b 0x179a3adc4e708fa 0x3743ad89ed0c2a 0x59c144819d02c2))))) (q (q (q (q (w 0x102c06580d7050e 0xde40868aa70cae 0x1b3c4de8ad1097e 0x165225fc33f09ce) (w 0x14242d846158b9a 0x4b450746cf8a0e 0xf9c367847d025b 0xc6c273810d1566)) (q (w 0x1c8c5ef475b897e 0x1b3455d83b70fd6 0x1b3c3ad8a8b089a 0xf9c18d810d1566) (w 0x1c8e27384bf067e 0x2b423adc4ef09cd 0x135442b49018e46 0x1354453491b90a6))) (q (q (w 0x26f4096493d9192 0x12fc278847b168a 0x252e39184e71202 0x225c3e4875510a5) (w 0x58461b83388eab 0x283a4a6c4e7089e 0x253423e847b153a 0xcfc08689bd1296)) (q (w 0x240439184e7097e 0x434277844e9297 0x24044a583f10672 0xcfc27384bf0e46) (w 0x1c8e0418b9a897f 0x1de44158181139d 0x1acc5074779865a 0xcb41dc80590ef2)))) (q (q (w 0xcfc2738bcb136a 0x240618d84bf0a1a 0x17c2287c50f0f05 0x184434e891d0a26) (w 0x374152850f124a 0x114c23f81671552 0x2d144f6837909e2 0x252e480831b09ce)) (q (w 0x25cc1f0c3e1050d 0x2c06583e0929b 0x1f7c213841112e6 0x139c0b384eb089a) (w 0x240408684bf067e 0x1f0c94b0636 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,516155),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,614090803521052000414520320094),(12,119309226336310),(14,109962371203209),(15,69521167655635563243274390),(19,96768768532615),(27,614087779472288341232139903070),(29,13024198523546094780472),(30,1121528813870252208),(37,3724374189013315994229177970092220289512947778),(42,8486466158036507517062),(43,96768768655499),(48,62871780364736984255660168),(49,3166841946425577600608726120151796729356886022),(54,968375087236792473),(56,11677712446),(57,82209907568657337390530567),(59,1103507267864068296),(60,309521584070648515997811310680),(62,38689684934735703973380122),(75,13651113095330339184727),(80,114910240563337),(87,1753174),(91,96768768655505),(92,52174511276858908223245567086349860904),(103,100617059229834),(106,126457662529594),(107,116010826260627),(110,778304),(111,7933036814229268979851),(121,3063000408016135343326808060190778),(122,118211795427475),(136,963870386017198219),(139,100616790794378),(141,480499971768771389965455659907018444259357),(142,2332724719933924086383570313297926),(144,927841586246377526),(149,12416393279),(150,5030634338326197174999436398035144),(153,85837127803408787347546131),(159,163425615864559321056148537350),(168,8302007727251003113627),(180,1035945575864393792),(182,5050916748228279694519476251271227),(187,282280554095039643588122443794),(188,941364485930737802),(189,91819019944070),(190,94018043199622),(191,1116993322700849286),(192,124804368777350),(195,14905419600110310195234),(196,92918531571846),(197,95117554827398),(198,99515601338502),(205,23757373539),(208,1324087979945549830),(209,1324114368224616471),(213,1040455771153162409),(217,15503646855),(218,69823804979453883109982342),(219,11745411211),(220,1035927981128999046),(221,16644874357),(222,101167352111273),(229,12081062034),(230,128104850071694),(233,38689205292383034577305622),(236,163830185680906),(237,495449291230806078),(240,95669055742090),(245,37783211921949166332764216),(246,25942769225122153660684405521167855167062856146970),(251,124806650757288),(252,1067478468093370536),(253,1121528813870096557),(256,4722803379867558158358),(257,8707655931444491026493),(272,277328793864097631546246447120),(278,12618009843415447429145),(283,309521584070576447406509350968),(287,132502896615566),(288,1008902534268649615),(290,101716839293074),(291,16443408564),(294,1085463728873414798),(299,1117015867252736089),(300,126034796609696959604080660),(302,1026919682631073959),(306,1121523863249158325),(308,114363102224523),(309,75264487744119319828267208),(314,614087779472378416523691958366),(315,824256598411174023),(317,7896134288640320413774),(319,1040432681274704047),(321,8681324441756734285429564993134618),(335,16443400372),(339,1008923428546789520),(340,2434136757675242939008448914014232),(347,1121498023584800892),(350,123705461194890),(351,1414163272303001642),(352,1414163272303001626),(353,1414163272302936090),(354,1414162721943142426),(361,1751943141101494282),(367,8412544060559849750675),(368,104575551798932480008347677),(369,2515266397298923014271456770277404),(370,131949516464240),(372,1103483076057931942),(373,1187935),(384,2596448044912654372142095438168120),(386,14794739153262386675778),(389,16711819465),(395,932341341542989959),(396,8597218685024632193230),(397,1753183),(400,1491007),(401,6937391252185562137352696987500616),(404,132505044328583),(405,1121523315976626377),(408,1040445326933483655),(415,12282028127),(416,37782510941183410327478320),(419,128452205653182433972502536),(421,74961665925842512922214550),(423,576949579437753854169768378502),(424,4169432588352093806640),(425,1008889887065841751),(426,16711983320),(428,29319808829433625991946266),(433,1486230763086635018),(434,1585329197751664719),(436,778327),(444,131955220676703),(446,819741454247182390),(458,114363102445743),(462,118209782366271),(468,7969961814929763066010),(469,85770296508509),(470,1445688469694529562),(471,316949224343182218854402818104),(472,1013422079767593088),(473,72846340947973834312122568),(474,74962293209726508034818248),(480,945838393240854617),(491,8265069165717538734161),(493,123616834470152191827386402),(496,131955355476063),(498,1121528814205788361),(503,136128068501605072126751667837006543773702),(507,1080981022584717456),(510,936862533691826311),(512,1117024664621359281),(514,2028466291749516073564784185065478),(515,132505111232683),(516,247616723276773655335487995922),(523,316932297315501115712523706394),(528,309514329740854961845161099293),(530,309521584070535900716010504221),(533,240188780772721979183889514525),(549,1080963428250878096),(572,13872496542762679066649),(577,1026940026482163865),(580,284757342233196325944452268058),(581,932356186829086859),(583,111612242813070),(585,1121521666105114777),(586,1121522216330772632),(587,316949224232528776009641082936),(588,9187500967539877732523),(589,1085468127255675049),(590,9150404801458388541468),(593,316941969902793787345656692762),(596,136347495702621),(604,123155772055610),(607,15436537951),(611,1026944424931295389),(612,8412728726288929980573),(614,470970237806490908729155878630673334091786),(615,871584748658485019621448228951),(616,1585333595798102089),(617,34760011924705551143452694),(619,12322888959833724805134),(627,1835103),(628,121506236194840),(634,23757471843),(635,118211392749703),(636,1884387),(647,113259362115600),(649,113257818792031),(651,174243681585005869207664093169994271572002),(669,2454431560583041301546289728946210),(672,2535600816102142132265419658395682),(674,11843372711803125121074),(675,297137347494716228791800496162),(676,59822521210098784988871188381136650310),(680,1121523314097201318),(683,1080992019110232232),(684,1117020816129196200),(685,131957033476281),(699,1639371844329504812),(700,37480722217142522764345388),(703,316950433269001833483510415420),(704,9187564032779745624237),(705,131957301805228),(709,8486322025257252274310),(714,386275075653536138557699661849),(715,13651113095329869389874),(721,13577348635934797389872),(724,297140974714950986839901093940),(725,30226244894692669982834698),(734,932341341543014539),(746,118761685901513),(750,13724918087124272185396),(751,13724936103172250435636),(753,11806479192865622130736),(755,96719821601901806480793656),(756,85768417288256),(757,7464243683368047276311046189948976),(769,316947410474810426097557692478),(778,386275075653531634958072291353),(781,1945625415150977086),(792,14351864145614343323654),(793,8486466158039661658246),(794,74960116241692341310070841),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,1026944424327389391),(800,3481969),(801,101716571013289),(802,3547451),(803,14020088512500852293692),(804,3481873),(805,3547409),(807,8486322025255373201542),(808,1044962122311327951),(809,3514649),(810,3547417),(811,8486470661086043586694),(812,96768768712870),(813,3416349),(814,3514653),(815,3547421),(816,972895730972352647),(817,14647165183078376472610),(818,9150404784419448447030),(819,14499591248083033849922),(820,1765472634030309454),(821,309514329740854961845161033757),(822,10884029392041627942946),(824,3350823),(827,3350827),(828,1103507267192979656),(829,106390084312058685821747280),(830,932345739924947091),(831,3187043),(832,111225898279992691517685777),(834,3449143),(836,3547447),(837,101167351947411),(838,113643491664804369251631160),(839,3416379),(841,12618090910408166268950),(842,9150548930945954291766),(843,80273610948675),(849,3547457),(850,3187015),(851,1085495068646342861),(852,3219811),(853,4237315833064303522959802078134545244209348674),(854,9187564043225576104141),(855,14942313105852063088706),(856,15052993570294320398402),(857,114363102503110),(858,1085492868750647503),(859,8855473063568490938479),(860,1035945575999725773),(861,80273610948722),(862,68917073721254765286047891),(863,2711851),(864,3383631),(867,316945898874759999148809240590),(868,3514703),(870,1026942225236975816),(871,16175112400),(872,3383639),(874,316947410253454002462005059606),(875,616568195126043881590753001672),(876,3514711),(878,2842945),(879,3416411),(881,968374534997622918),(882,3514715),(884,1080944184179867760),(889,240188780772685950386870550557),(890,702641815480746012),(892,1116972981198831736),(893,1121523862846480534),(894,4612181467718820233278),(897,4361238061868040971532107659731082),(898,788221753809821830),(899,3449191),(900,3481959),(901,12618581870388051640342),(902,8855364996965891448886),(903,316949224121852815167011143736),(904,4464607513478131277872),(906,1121530463808970936),(907,931005871798895127404382470200),(908,34760011924706101771681818),(909,11437499272096421175318),(911,1121528813870399686),(912,11585118278274758623261),(913,13960339595),(915,113813011087535),(916,1080977169931051089),(917,63145348290971402350547985950191345693),(920,2596433175123781686979756030353430),(921,3416435),(922,3449203),(927,14564352146),(929,1026919683100868776),(931,896312544523829383),(932,1540348726613663766),(933,423372453121941519),(934,8486335539904828006570),(935,72846267097939447437975686),(937,103367400792108542938767439),(938,62265435522189249793687602),(940,116010759012502),(941,14564335711),(946,14429921343),(947,3383667),(948,1121528812326486185),(949,1891582219622531134),(950,1909596618132013118),(951,11806479223652350410805),(952,96718788228421268221132829),(955,16443449524),(956,8523368657784717525126),(962,96718788480624496822525969),(973,684627416971264024),(980,11806492703664235683857),(990,101167352152230),(1006,1044962120431968425),(1009,819735405792378934),(1011,80273610948666),(1013,8486326530506415587462),(1014,1085489020191482032),(1016,927821796849270862),(1017,14020088509750865256508),(1018,963869287847886934),(1019,1080957378722119729),(1020,80273610948698),(1022,1008886590141939808),(1025,8486150848334338334799),(1027,9187564043776204480729),(1029,8486331036855090684078),(1031,1035944476689227950),(1033,98967590600828),(1034,106390195055573523063570461),(1038,83572481417240),(1039,125908444364911),(1040,18136064262251954405949466),(1041,118207634554904),(1042,9150666051479267893455),(1043,99517480657034),(1044,15200693644017212915800),(1045,972895730300936330),(1053,14362787926),(1066,1117015867252219962),(1078,871584748658467005222938746974),(1098,826977195281765158035220733966),(1108,788225053955334286),(1111,1116992773347090489),(1115,126458200187019),(1151,118761685950611),(1152,114363102322783),(1153,131956832059503),(1154,13023865234634687766542),(1155,1612349146718330915),(1156,125359158403281),(1157,113813011112078),(1158,131956831797359),(1159,3383655),(1160,9150621011627119288416),(1161,9150621011629736509529),(1162,232760536037143348928926007322),(1163,9150666047626010296409),(1164,103367622207080622914215958),(1165,13825204282),(1166,3449209),(1167,3088705),(1168,968375087236792467),(1169,972895730904776839),(1170,11806425166163170754577),(1171,13577312604388730871887),(1172,1080990368299081867),(1173,299615645461932319830211756057),(1174,36574286124868479958515768),(1175,136349642858551),(1176,1860057022230937662),(1177,3088695),(1178,38689684934735703973445658),(1179,126454374121496),(1180,38689684948265196768067646),(1181,38689684948265196499632190),(1182,13825441887),(1183,3383611),(1184,2892091),(1185,240188780772721979184090939440),(1186,968374536943911051),(1187,1121523315305160857),(1188,36574286196931022201487422),(1190,38385819606440842048797147124055752838),(1191,1080962878159519856),(1192,1067478470241165512),(1193,8412692695292820635790),(1194,72846267160992591470190726),(1195,9150593952648576835612),(1196,307042076661049923723839471650),(1197,1080949679992873053),(1198,1927611016641495102),(1199,316945898985363892500789870614),(1200,8855139778499468304443),(1201,12987016787982040104977),(1202,113811266068646),(1203,12214345791),(1204,11806492703664504176669),(1206,96217603424391),(1207,68457696234292907224294438300803383344),(1208,38688024552122086167093270),(1209,118209782169742),(1210,11437526296992653131814),(1212,12987070839973862924305),(1213,132506722082992),(1214,118211527385238),(1215,2629947),(1216,1121528814205984944),(1217,1085497268139466959),(1218,8523422700980246069390),(1219,1044962122311065775),(1220,3121505),(1221,648571678695759951),(1222,1085463728604979342),(1223,36574286124867379909812249),(1224,11806492703664571375664),(1225,3514721),(1226,2892097),(1227,37782510941179012280967216),(1228,3481935),(1229,684625766025912344),(1230,309521584070549411514892550173),(1231,3383643),(1232,11806492703664504217625),(1233,2842939),(1234,1835137),(1235,3121499),(1236,1080992019110232231),(1237,131950053392449),(1238,80273610948732),(1239,80273610948672),(1240,86322065752122),(1241,1049465169229701263),(1242,1040449725382910154),(1243,9597304910),(1244,1860057022230937659),(1245,123154899664974),(1246,15369617503),(1247,702630265642000443),(1248,309521584070634995852744572988),(1249,98967590600818),(1250,96768768458891),(1251,3383607),(1252,2028448957264014187361744988487686),(1253,36574286084320138648584248),(1254,2629943),(1255,1040455773166624934),(1256,2810167),(1257,3449175),(1258,100615649910926),(1259,153824247165813226898073070772647151149090),(1260,1040432131183337622),(1261,9150404798711757217846),(1262,2892119),(1263,3416445),(1264,1121530462063755417),(1265,1117015865104793657),(1266,113811198787734),(1267,113811266068650),(1268,14315123807345938333762),(1269,131955220668480),(1270,136353267253343),(1271,824241204979908742),(1272,96217603424395),(1273,118207634554944),(1276,1026919682631098536),(1277,2892111),(1278,932346290217803914),(1279,2842967),(1281,16644055165),(1282,1085494517078286505),(1283,12654961887705280593958),(1284,257522661258232982507863982102),(1285,1121520016703463627),(1286,2596457950851484390714305753579580),(1287,1026944424662982860),(1288,1044962120432017583),(1289,1040432130981970062),(1290,1040428282691272873),(1291,85766269542459),(1292,38689684934738452953923632),(1293,1035913683047817277),(1294,85769557909565),(1295,5839151168),(1296,1008921227375640728),(1297,108203325476542386792874022),(1298,1000285777286411091199117246489),(1299,1085495067303862445),(1301,972895731307430035),(1302,8486331036855224877224),(1303,824255500577480846),(1304,932341339932147846),(1305,16711983288),(1306,118209245298823),(1307,72543814295617704243101838),(1308,15033663581),(1309,131957301846188),(1310,1080987070167130256),(1312,833263249520951440),(1313,14056995480657270898744),(1314,37783211921949166332772408),(1315,1666466566462398514),(1316,309521584107447415906389950520),(1317,130872714015405558066536474),(1319,8486322025257252348046),(1320,316932297389292601655242932250),(1321,111829918476942290041921591),(1322,1085492869623087313),(1323,8412526042313250930856),(1324,12765709902292852490266),(1325,936862532081139847),(1326,13651153631026661179442),(1327,1116976274834137143),(1328,4611978784841981575194),(1329,819690870202114073),(1330,14430118089),(1331,1878064824006098994),(1332,10335928343),(1333,3121467),(1334,96216797241383),(1335,28714386558320192837099546),(1336,284754923422195783419971215386),(1337,13651108582383788974135),(1338,284754923422195782868470538262),(1339,96218677321870),(1340,23576857725373137717116934),(1342,80273879416966),(1343,11585073225236054728730),(1344,1121528813870399654),(1345,118210855911559),(1346,12618090910408166268998),(1347,1085495068646301745),(1348,1008925625959022736),(1349,1085491220020134095),(1350,2028466290842674116885172300431366),(1351,824254950418817166),(1353,131953073455153),(1354,136904768684244),(1355,113643749955257344492765209),(1356,12618550336945597931607),(1357,113261912252470),(1358,614091105752709613889171071176),(1359,8412728726839155613899),(1360,118211594215559),(1361,68917073721256414755258518),(1362,10469777501),(1363,8486470663288824971398),(1364,113259898986520),(1365,8412728725738905714838),(1367,309521584070535900716010537016),(1368,1026938926433427591),(1369,1013428127551529110),(1370,68917073721254765286482070),(1371,136904768422068),(1372,1040449725315760270),(1373,114363102478511),(1374,1085497267669557424),(1375,1121521666642092236),(1376,136351858401432),(1377,9597673536),(1378,500916249596007452038377671161135122415682),(1379,1040449723772100783),(1380,136903694032953),(1381,75264635363109006095352008),(1382,11437499272096421175334),(1383,9150404794861318774800),(1384,14362984543),(1385,136905573728361),(1387,1008923974476701785),(1388,927820695726727249),(1389,98967590600768),(1390,96217066496064),(1391,9187406391946964574286),(1392,1080949679992610877),(1393,99517547561103),(1394,824250001677009043),(1395,33249039131126704749543449),(1396,828762948495294599),(1397,1085494518957400233),(1398,136905573990569),(1399,15235342503),(1400,828762948495360138),(1401,309521584070634995852476137528),(1402,38689684948265196768133182),(1403,316945898985499019732876509210),(1404,1040449725382910157),(1405,38689205310399632647012378),(1406,127007620407462),(1407,1121520016703504534),(1408,11806479192865823457309),(1409,132502963167313),(1410,132505110650929),(1411,7626978365443625745080110658600985),(1412,9150233644883486842959),(1413,1040449725517127830),(1414,37782916796576828725092408),(1415,114363102093451),(1416,114363102503054),(1417,123617277192009961460531234),(1418,1121523865866707160),(1419,114363102478481),(1420,69521167655635010467184703),(1421,316950432973840415854866948125),(1422,1873567821113049150),(1423,316950433047640904598794256413),(1424,124806851911818),(1425,316950433269060387975448985662),(1426,316950432973831394361021521968),(1427,72544035588976099793895568),(1428,114852675792881974466011165),(1429,13652184952592550117458),(1430,8412683685340961161351),(1431,38689684934735153613586458),(1432,299610809426589934044477620249),(1433,118761685926023),(1434,8486466158589753508040),(1435,1121530462130856089),(1436,41377110001486067257503549450413916220),(1437,932356183674699911),(1438,132506990485703),(1439,8486475169637500305608),(1440,109413756493959),(1441,1121523865061089449),(1442,1121520017039089872),(1443,1425471),(1444,114859759342597481028894773),(1445,132506990280809),(1446,7600761199081552584785),(1447,136904768684089),(1449,130307229155533),(1450,127008090284233),(1451,824256049930616982),(1453,1121523315976634537),(1454,8560329705974331457736),(1455,1121530463808970968),(1456,113813212225681),(1457,69521647356566367232450760),(1458,927827290380263451),(1459,1441220604597854256),(1460,114852565094406981922807837),(1461,272376128562189969157289017373),(1462,136905372664009),(1465,75264118786712700272099528),(1466,70428415436174596618125454),(1467,1040450275608510671),(1468,1121528814205984976),(1469,6774859662702074282938582587539535),(1470,100949106403997718168084494),(1473,596758433233301074223645048888),(1474,13651153631026661310546),(1475,85772309971079),(1476,38689205305894383349358621),(1477,100615380738099),(1478,1040432681274695830),(1479,1035942827086372998),(1480,100949106390483070995275783),(1481,8264825944946160115767),(1482,316950433268988321034756644893),(1483,33853944717761840547381292),(1484,940873120095320660024565923891),(1487,968389931650171026),(1488,33853944681719847509622818),(1489,517250467903347459517481587828144619454530),(1490,111829918476953286232129607),(1492,8265109701964690702432),(1493,30225064149931420949954570),(1494,32946106614362808659296262),(1495,2535581007851665260734022372622370),(1496,309521584107429388863429632025),(1497,75264524642109967228846280),(1498,118761685434451),(1499,98416425255046),(1500,111834825765742652951044146),(1501,940909693458729988909940834361),(1502,132502963724393),(1503,4612181466067807723568),(1504,824254949143756935),(1505,788210208669253766),(1506,60148782329208219292532758),(1507,11806713414681264357435),(1508,1008859097451700283),(1509,125908511481958),(1510,118761685926041),(1511,100949364644907249755070534),(1512,1666456664415027250),(1513,1121515068766748853),(1514,114363102224526),(1515,556757449782777159774275282973507859963922),(1516,69521204589671502350762184),(1517,127008090284167),(1518,8412692696942356586638),(1520,118761685827719),(1521,316946806270182060711270277182),(1522,27112816739),(1523,118207567044679),(1526,8523413693231168536710),(1527,824243403734728790),(1528,75264524642109965081100456),(1529,15200693613227263066160),(1530,1950091627960090650),(1531,128107534688406),(1533,127008760782983),(1535,100616455241874),(1536,136905572950073),(1537,614085967264501865862002835606),(1538,1878064273109434418),(1539,1121528813870317752),(1540,1121521666105204940),(1541,8560329705974532849870),(1542,1585329197751697487),(1543,9187564043226448634072),(1544,11806353092076257116216),(1546,101167352037514),(1547,96718788498638895332155448),(1548,136903627759817),(1549,123155570753552),(1550,1117010365533331514),(1551,37783211921949166332739613),(1552,1103483076057677966),(1553,118211594363033),(1555,1049465171377447046),(1556,1035947225669755014),(1559,1121521114201645228),(1560,96218677297287),(1561,98967590600762),(1562,96218878623886),(1563,14832705692),(1564,1035941177416278155),(1565,936862535503773720),(1566,1040455770549117063),(1568,129757808771242),(1569,10470252679),(1570,8892357587952868196564),(1571,1008923972597653593),(1572,1121523315976298665),(1573,702629717698109467),(1574,828762948898177171),(1575,891813343278465159),(1576,828762946549137542),(1577,1049448126799470726),(1578,1117015863091470423),(1579,128106460790951),(1580,16443400371),(1581,927820696397815889),(1582,8855401009271242760281),(1583,792729752087707787),(1584,1121496924677357718),(1585,108202919607636519172038694),(1586,15101305033),(1587,684613671666475032),(1588,16175112368),(1589,1035941172315086919),(1590,828762948562706598),(1591,614091105974070521880817033383),(1592,15100018716),(1593,824254949210833034),(1594,564555066033151200969620537478),(1595,111829881506892948957519927),(1596,1425502),(1597,96768767647783),(1598,118761685925911),(1599,36574064763939595712331838),(1600,36574064763939595443896382),(1601,1035926881885814886),(1602,15643401986588910796859),(1603,11585897383967863488556),(1604,12765583798204147130397),(1605,132502896590993),(1606,13577312602188029632529),(1607,117656402239574),(1608,316947410733078338533331492890),(1609,122408351372412926619615298),(1610,96718530118121073832067097),(1611,123315045737123898500644930),(1612,503638508511097501600358499547805483597858),(1613,8295815049477530046913680240992290),(1614,1286239),(1615,932341891634380939),(1616,20771215915288153484462596383238602758),(1618,932345739992227975),(1619,15938563409164618137660),(1620,122407096840672632358789126),(1622,11843327642267988451354),(1623,85770296336442),(1624,1026919682966642856),(1625,316945899096188491374254317597),(1626,67133518578307852587661242631723483170),(1627,98967590600794),(1628,9150512885652569923662),(1629,1116976276981882938),(1630,5608458783281008812048),(1631,1040450275608486038),(1632,1116976278793887833),(1633,1116978477548707933),(1634,927827291655610446),(1636,8855139796093801996316),(1637,963853891463290969),(1638,8486186877131357364311),(1639,69521167673662056447795350),(1640,8855328947281171587153),(1641,963853889651286074),(1643,8523422700980246069387),(1644,614085965087326635323006894140),(1645,846820504349002472911067013142),(1646,100949475365900790123339790),(1647,69823804974949731310583942),(1648,1035913683047768091),(1649,1035951073422860384),(1650,126457662636143),(1651,1035945575932354699),(1652,118209849516210),(1653,1035896640617848925),(1655,71335109796399563205386415),(1658,131956831281210),(1659,1080990369439408224),(1660,1414224295265525810),(1661,9150666047630171045977),(1662,1117024664419237999),(1664,96768768483467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2395259 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f7e3e484d50f99 0x252e16e85131395 0x2aa4152893d0fbe 0x2d14480861913da) (w 0x13c4229816502c2 0x25ae273831b01ba 0x27b428982a51489 0x13a406e8c0f05ba)) (q (w 0x5840b284eb0fbe 0x24f425684e70c32 0xf84367896b1202 0x18645d843e1897e) (w 0x261c5608a409203 0x15bc29982810b66 0x18242f7823309e6 0x277c48e8a5d0b86))) (q (q (w 0x1a6c34e88c50ece 0x291458084bd0d32 0x2d7c4f68513054a 0x3741fd842905ba) (w 0x59422687df1552 0xfcc52a8a0f02c2 0x139c30c861107da 0x26f425f810d07c2)) (q (w 0x1d6c1f0496b927a 0x324065894c8eb7 0x59c1fb84110016 0xf8419f84e712d6) (w 0x12fc086875b089a 0x2f2c1968aaa867f 0x139c086833f07ba 0xc6c1f084bf0a1a)))) (q (q (q (w 0x18643088730867f 0x1844521860887c3 0x4bc53f43f78c32 0x8e42a285e2897f) (w 0x15ec5074545852a 0x2a7c4da812c8bc7 0x1de2096ca8b08f6 0x1cc633089b506d6)) (q (w 0xe141c789b50769 0x24ce499871a8eb7 0x78236bc6d71595 0xe141c7856d04d2) (w 0x10c41238313032a 0x1f4c21288f0929b 0x2b844e5442591da 0x3740b0861905ca))) (q (q (w 0x247c2f342e589ce 0x59c0b082e50d1a 0x24f2172c4e701ba 0x27222f3c6191296) (w 0x178c5c1494b806a 0x114c27386190d9e 0xb9617284248bc7 0x2aa414c84530bcd)) (q (w 0xcfc54d84e708fe 0x5843ef80dd13da 0x178c172442589ce 0x3740b084530c32) (w 0x13c427342e589ce 0x144c5224425884a 0x12b426387df05ba 0x27b414a893d084a))))) (q (q (q (q (w 0x186406e8a9b137a 0x1096568833f09ce 0x62437a8a751865 0x41435d87e3031a) (w 0xcfc330844d01c2 0x13a40b080dd0e46 0x62627384f102ca 0x2aec19785650b15)) (q (w 0xec419f808d072a 0x1cc4308875b076a 0x178e27384f1084a 0x23455d856b0b15) (w 0x151440b475b867e 0x11341fd882d1062 0x13c41c283b702b2 0x19843ad80dd09ce))) (q (q (w 0x4140c545458e62 0x19843918189089a 0x21245b487c08313 0x1514419884d107a) (w 0x277c0c484270996 0x1d6c54982f50d36 0xcfc30c86110cc2 0x59c0b080dd09e2)) (q (w 0x22bc2f1873109ce 0x139c0b2833f01ba 0x1d6c417418b884a 0x62c21287310cc2) (w 0xc3c18884ca8317 0x139c27881610316 0x2a7c4da82e48317 0x139c23f88af084a)))) (q (q (q (w 0x2a7c55d882f067e 0xb9606e842509ce 0xbac3c5892501b9 0x236434687510d46) (w 0x1ec44a786510532 0x141c47288430d9e 0x6642828193032e 0x62c229847f05ca)) (q (w 0x62e212833f09ce 0xb9627381050d79 0x23120c5c18b0635 0x13c2175c8a309aa) (w 0x62c568847b18ca 0x564559431189ce 0x139c18883250772 0x29120acc31b0316))) (q (q (w 0xfda0c5c2dd0b9a 0x172c522431185ba 0x109630085f90512 0x28ca26ac32f17c1) (w 0x15160cc81930572 0xde43668c0f1881 0x3840eb8c8d089a 0x8e453a82bf0eaa)) (q (w 0x2c5429982eb1236 0x190449f89bd15a2 0x277c306856f0d3e 0x12b416e86110d36) (w 0x186449e8b010d32 0xcfc54d82930fbe 0x143c0b084eb186e 0x3740b284e902ce)))))) (q (q (q (q (q (w 0x302a1bcc15909ce 0x2d1456844e98a96 0xde6273815906f2 0x2d4c15c88270ad9) (w 0x109c4a684cb0bfa 0x1c8c0c4875b0d9a 0x584607855509f2 0xde460c8b1509aa)) (q (w 0x56419f81650a8a 0x1b5a0c4c4e709d6 0xde460c81890e62 0x139c0b2854509d6) (w 0xda441d833f02b2 0x2d1418d4189867e 0x56627381590312 0x152c2f082b90c01))) (q (q (w 0x29c20c4cb5f16b6 0xd24224431b8272 0x13ae10f877c86f3 0x13143b3840914b9) (w 0x1a6407184730a02 0x29d42f383110b2a 0xda430c87df1602 0x8e42898299127a)) (q (w 0x246c19f8a9b05d6 0x2aa44f684e702c2 0x8d412c431181ba 0x2a0c19c40d181a2) (w 0x1c042e4819b0a1a 0x1134227863b07f6 0x4bc09a8173110a 0x1c8407080e301ce)))) (q (q (q (w 0x8e41f08a71159a 0x24fc3b382eb14ca 0xbc43ef8699138e 0x3740b08293059e) (w 0x2a6c48d831108fa 0x184449e8aa915a2 0x56419f84e70c32 0x1ac409a863a846b)) (q (w 0xdfc07180e714de 0xf843e8846b08e6 0x5844808a4507ee 0x1ffc27d84e70c32) (w 0x210c11c82cf1112 0xec212cc8e1067e 0x20c55c42eb9252 0xf9c41287790ace))) (q (q (w 0xc4626a815909ce 0x26b437a84bd0c29 0xec63fc86bb0df2 0xf9c1ee861105d5) (w 0x139c0ac823507c6 0xf841d8879a87c3 0xec627380dd02c2 0x6ec42e82590f61)) (q (w 0xec417288e511d2 0x37426a88af0622 0x56411a83dd09de 0xcfc1b4883b09ce) (w 0x226044815a8377 0xa4c18d42598216 0x1aec3f186f50f36 0xc4619f87f90fce))))) (q (q (q (q (w 0x20c1b58ab905d5 0xb9464e80dd0622 0x6ec23e84d506aa 0xcfc30883691076) (w 0x8d41f183e707ba 0x139c0b2815909ce 0x37649788348107 0x20aa0accc4b1191)) (q (w 0x8422741bb98ae 0x25cc2278339004a 0xc60b4235821a 0xbae0af877c85cb) (w 0xc4610a86a316cd 0x20c09c82d71229 0xcfe0af84ea8637 0x1fb21b4c083177d))) (q (q (w 0x162443b43b18712 0x162446043e190d6 0xe2454e43f7912e 0x10262aa8cb68713) (w 0x912235c5551685 0x87c3c640c38186 0x1b6159806c848b 0x139e30f862310f1)) (q (w 0x24e2275c0831371 0x14d464644fb8106 0x51461c844e8a1f 0x2bd2289c235021a) (w 0x258443c45958106 0x179e45782f48bc7 0x280c47e862910fd 0x2324311886e8c23)))) (q (q (q (w 0x18660418c788c2b 0x14c22a8c1a90aa1 0x1c2328c3330362 0x26ac43f40718106) (w 0x10b459f44e789ce 0x20c498468d884e 0x1bd60418af68daf 0x16c2120c24102b5)) (q (w 0x1a345ec47018aaa 0x29ac390468d967e 0x20c1d7473196d2 0xa241198a50875f) (w 0x1d560d78b8d050e 0x139221dc0830875 0x20c27044e58106 0x1d6e041896289c3))) (q (q (w 0x1292253c083094d 0x20c25044a58106 0x138e04184e28943 0x137226fc08309bd) (w 0x20c21f44dd8106 0x11060418440887f 0x12aa21ec0830879 0x20c4b744ab8106)) (q (w 0xe9604183a48fbf 0xe8a1d3c083074d 0x20c1d043a38106 0x1fb604189428743) (w 0x24aa3fcc08315e5 0x20c4af47ff8106 0x20ae0418b94904f 0x1daa30dc0830c35))))))) (q (q (q (q (q (q (w 0x20c58e476b8106 0x20c6041895c905f 0x2f5a3b6c0830ed9 0x20c59748898106) (w 0x1cae041872a9203 0x2e4248ac0831635 0x20c5e7491b8106 0x5b6041816c924b)) (q (w 0x2ce2495c08316f5 0x20c02549318106 0x46e041811a8097 0xc8a49cc0831661) (w 0x20c49d43238106 0x19ae041866a9277 0x24b2170c08305c1 0x20c573492d8106))) (q (q (w 0x10ae041842a927b 0x2522379c0830de5 0x20c59149438106 0x253604189c09293) (w 0x1c4249ac0831269 0x20c64047118106 0x25760418c7e929f 0x28624afc0831909)) (q (w 0x20c65949618106 0x1086041842092c7 0x1f23a5c0830e95 0x20c5b5407d8106) (w 0x25be0418c9092d7 0x336224bc083092d 0x20c66d49778106 0x225604188949357)))) (q (q (q (w 0x21b240ac0831029 0x20c387486d8106 0x26e60418b1e8e1f 0x28323a4c0830e91) (w 0x20c01b49bd8106 0x15fe041857e806f 0x2f8a00ac0830029 0x20c18049c18106)) (q (w 0x133604184cc8603 0x23ea041c08304e9 0x188c43d42758c42 0x323c45c49cb91f6) (w 0x2134311883493db 0x1e8c31187ba93eb 0x23c4311887693ef 0x183c503843a9403))) (q (q (w 0x23a431188749407 0xc6e25e831a940f 0x1c2506c08d00e1 0x188c4354a19844a) (w 0xb5c42f4a29914e 0x8c0dc4a3f8fa6 0x268c1704023841e 0x8344d9820e8373)) (q (w 0x31141d884ca9367 0x301c131829e8997 0x11bc3584a4396be 0x98c15c4a4d88d2) (w 0x299618a83a694a3 0x6240e7855d1301 0x203a535c2b90313 0x113436684271576))))) (q (q (q (q (w 0x9fc03846cd821a 0xbcc1788289042a 0xab417485fc901f 0x29c6121892094df) (w 0x248a515c1071455 0x154c33c4923821e 0x138a33cc6010bfa 0x155a53ac3bf0962)) (q (w 0x13c31d4a7b97ee 0x13e27183a5192e 0x1c521d2c1cf0379 0x2722174c2ad05d2) (w 0x289205dc4190176 0x7fc01e44198536 0x24c447c4a2596f2 0x2a462be89809507))) (q (q (w 0xa122a3c1c50a8d 0x113c300834d1352 0x2eba54dc4850566 0x3c435d441b8836) (w 0x1ec4164a9d81ee 0x2aa609b84a6953f 0x317a555c9df105d 0x1a8c30d4aad8016)) (q (w 0x13944fd83a69567 0xe0c0bc4acb8792 0x2b460af87d682f3 0x138a13bc2770fd5) (w 0x58c3d147eb8796 0x2b9e08789ae95ab 0x31c2579c03710f9 0x2bde4388af5897a)))) (q (q (q (w 0x2bda58dcc7110e1 0x1b7c2504af78966 0x27ec44a4b1d8da6 0x14c244ac3cb09c6) (w 0xf9c5124531835e 0x2c7e2e68a9693f7 0x1bd2591c003109d 0x28642d94b2f8806)) (q (w 0x2cc620184aa9433 0x2ce62a5880716bd 0x26925a1c54b100d 0xd9c55f4b5182c2) (w 0x2d664d28611140e 0x8bc2fd81910eed 0x152c4fd803d1482 0x59c5ac8b351576))) (q (q (w 0x2afc1f6848d08fa 0x139c4d28a070c22 0x27ee0ac88668eef 0x18545bc8c6b0e32) (w 0x114c4e584ad071e 0x2afc1f6847d13da 0x26942738a070c22 0x280a1c7c77716a2)) (q (w 0x84c0ce86150806 0x1a4117808100a6 0x14cc2aa81fd014a 0x272c2d885b70722) (w 0xfb423e89ed08a6 0x139c5038611157e 0x23c4635857b134a 0x1ddc5a8847d13da)))))) (q (q (q (q (q (w 0x281c3088abf071e 0x281c5a189a509ce 0x14e4d2861109ce 0x23c430a89fb0911) (w 0x14c1ae838716f2 0x272c5a887771452 0xfb423e89ed08a6 0x139c5038611157e)) (q (w 0x188c57a4053934a 0x1a41708c7080d3 0x1d4c36986df109e 0x100c43b8b631452) (w 0x272c40386150a96 0x27b4243848d08a6 0x139c503861108fa 0x14e0298623134a))) (q (q (w 0x2a2a034c08d045d 0x139c0298a07162a 0x27d2052c9a50c22 0x5944fb80eb17fe) (w 0x134c003802b0052 0x18542568315184e 0x2a2c6078b3506ba 0xf9c02989cb140e)) (q (w 0x27b40528553134a 0x2832052c4e70c22 0x2941dc422f8c26 0x269427383e7045e) (w 0x8be1c2836c814b 0x2694075816513ed 0x213c3118866870f 0x4e431187c4871f)))) (q (q (q (w 0x1b7c252838f02b2 0x27d41c384410da6 0x27e40f0820514de 0xec43808c4103ea) (w 0x13c460784ad16a6 0x18542018053140e 0x269430884e71396 0x27d459b89f683c3)) (q (w 0x53453f8441022a 0x1b8432f864513a6 0xb5c08ac7190dce 0x21fc3e2813905c2) (w 0x18444e5840300a6 0x56408a82e08723 0xe443118a170fb6 0x272c30a840300a6))) (q (q (w 0x10c41c781158c22 0x12b411781e10626 0x281c6078a01063a 0x13c461b80a51452) (w 0x184427389ed00a6 0x172c52941e1934a 0x1b4c399838f022a 0x185420183870882)) (q (w 0x77c405422f9396 0xec41c2825f1882 0x17d4189824716a6 0x2c541c781150862) (w 0x30dc0f0822f13ea 0x303c500831d095a 0x14c4d28a0709e2 0x294514861109ce))))) (q (q (q (q (w 0x4564d2816113da 0xa1c0668c4f0e09 0x171c0ab823304ee 0xab42e5829f0866) (w 0x11ac30085f90142 0x1104070838713ea 0x1b0c362873313a6 0x280419a831d09ae)) (q (w 0x28a44f686111396 0x29541f883bd014a 0x14c0378a0709ce 0x15f450c40a1934a) (w 0xc5429781c903ee 0x170c39b8999074e 0x17843008b5d09e6 0x183c0508b5f0b96))) (q (q (w 0x14c30889cb0c26 0xfc41de80a51452 0x281c273811514aa 0x1852050c06f134a) (w 0x27b44e580a10806 0x17d405f84348143 0xa143ac8bff050e 0x1844276838713ea)) (q (w 0x281c2738a5500a6 0x100c22080e1134a 0x1c1c28f819d0c2a 0xc7426b86c513a6) (w 0x284299854b1402 0x18444e5860f00de 0xef40528a2913da 0x1c6a050c4e7022a)))) (q (q (q (w 0x1b4c34487331772 0xe1c11c84410db6 0x2fe02986111396 0x1784516823f14ad) (w 0x180460385fd0b5e 0x2463a40cd88d6 0x55e11f800d801a 0x33415681e180e2)) (q (w 0x184c05f89f508d6 0x28408a8a0714aa 0x1854201838f00a6 0x184427389cb13da) (w 0x7240f040bf934a 0x2d7c603852f0bc2 0xc5418e8a010a96 0x184430980a1017e))) (q (q (w 0x29451489ed00a6 0x281c273811514aa 0x6ec10840a1934a 0x1c43a68ae303be) (w 0x5940b085130572 0x2bb433c840b0c26 0x2dcc21485f90b5e 0x2db41f383ed14aa)) (q (w 0x184450380530142 0x29aa052c9a509ce 0x17842268125021a 0x2945af8a43180e) (w 0x295430880530142 0x2964d284e7140e 0xae40c680df00e1 0x155430986cd020a)))))))) (q (q (q (q (q (q (q (w 0x303c3468661162a 0x4942738b6d140e 0x10c42fe8427089a 0x2844d280a509e2) (w 0x290205fc0530c22 0x3360518195011a 0x33606681650571 0x17f4123819500d1)) (q (w 0x1b3406640698146 0xc4c50583b700d2 0x1a3426480bf0996 0x13c458a8555181e) (w 0x2845b68a07014a 0x139c3088053134a 0xc4c5bc86b880a7 0x832034c3e50d6a))) (q (q (w 0x2aec03840238046 0x8544f38a928143 0x2fe4f28070814b 0x1c2042c08500e1) (w 0x3ac41a40cd8456 0x7a416140df8f46 0x22bc06e411583e2 0x4960b287b481bb)) (q (w 0x10320c6c0e91519 0x85c31e41bb97b2 0x8be36b8bf283c3 0x129211fc3150729) (w 0x162c03842478806 0x9de201844084bf 0x21c442c87710f9d 0x2acc178429f80a6)))) (q (q (q (w 0xcd615287a68573 0x16921c2c1dd13f1 0x19042f54387843e 0x7621c7c76d045e) (w 0x22a21b1c3630d7e 0x1b64220439183ba 0xfc6533882e8763 0x1382206c3eb0b6d)) (q (w 0x98413244278966 0x17e4528860084c3 0x11ae532852e84cb 0x129a243c3d909c5) (w 0x1b244184489896a 0x132e25984fa8993 0x1ac2269caab0c19 0x1a4a26bc45508b6))) (q (q (w 0x139e22f84e513ba 0x13ea20bc2cd082d 0x1222289c6210986 0x87c4b044898272) (w 0xbdc15080628aa7 0x25822aac4bd05ba 0x17ae16685c380a6 0xda22fac5cd1055)) (q (w 0x161c4e04611843e 0x134e16784d28c2b 0x1a32330c5cd1291 0xe235ccb4508fa) (w 0x72404f801b024e 0x18041ad852f0772 0x6e246854f064e 0x5201ccbb50949))))) (q (q (q (q (w 0x27e5c68285035a 0x284a093c6e51661 0x1d411841c997f6 0x2c7203ac0570426) (w 0x213a1adca850806 0xeb2246c865052a 0x24021d6c29f059a 0x161441846bf8472)) (q (w 0x8a450a461f8c3e 0x10fc4e8871a8d87 0x1c6c4e682e48d8b 0x2c3c02d8b748d9b) (w 0x25cc67346d3811a 0x23415689fd0da6 0x2345ea46d38322 0x315c2b583ba8e03))) (q (q (w 0x23438085af0422 0x2dd462b83948e03 0x152c36987010426 0x1a2369c191011a) (w 0x108c2ee40698af6 0x1d5c16784d30c12 0x114c65f44238dae 0x1640bc470181c2)) (q (w 0x1c161de8bc482f3 0x9da38cc2250e85 0x13bc51b4277863a 0x317446847338772) (w 0x104621484108e6f 0xbca3a6c47d0bf9 0x17f23bbc87915c2 0x2342208c73f0822)))) (q (q (q (w 0x12521ebc72907ae 0xeba24aca330566 0xf341d343af8c4e 0x1cfe4ec8070874f) (w 0x2c8a21fc0eb087d 0xc419480b85ce 0xcec18481509153 0xe744ec81519852)) (q (w 0x27940a28c43018e 0x234391836718e6 0x240655d8395028e 0x18e031821b0aa9) (w 0x31cc67381df1425 0x24a22aac08d021a 0x5f24a4c1b7035e 0x284c0d989d9018e))) (q (q (w 0x12aa4d2c9e5011a 0x100c1ae860b134e 0x10d405786330b96 0x31c06480bd073a) (w 0x269442b81451886 0x217431f88631292 0x279409784ef09da 0x23430980030aaa)) (q (w 0x2d1c190890107ce 0x32bc59182dd028e 0x1f0a05ec1470006 0x2f600180bd02c2) (w 0x180221ac00310cd 0x2f421a44ed957e 0x30a42178952817b 0x9e404186010bf6)))))) (q (q (q (q (q (w 0x17c1098a13069e 0x434084861300ba 0x2aea21ac08d18e6 0x10d430987270e0a) (w 0x217442c80af19a6 0xc070810d01f2 0x10d605e8b470642 0x2e344fe800500a9)) (q (w 0x2f0a382c9e50256 0x5c40a181411782 0x1c1604689e50e0a 0x120c24283df013d) (w 0x267c25283fb089a 0x5c41de84e30dd6 0x50c58788570972 0x2164382876513fa))) (q (q (w 0x4bc309800310ba 0x2d1c190843513ca 0x284c02a409f817a 0x2b4108405580b6) (w 0x2f650981af04d2 0x233c46889111411 0x180412b80831156 0x9e41ca83151852)) (q (w 0xd3c64580ad033a 0x18cc02f89e70426 0x31cc02a8167017a 0x384084810d01f2) (w 0x2c3a02ac08d0c26 0x334a02fcaad015a 0x215c0638359073a 0x6b40bd88590f86)))) (q (q (q (w 0x2f0a05ec12f0006 0xd7405e8b8715ca 0x2b455d808d13ca 0x17c0af816302ce) (w 0x18ca13cc05513ca 0x2f4063835d073a 0x8440d781ad02f6 0x58c0af805f04f2)) (q (w 0x27c02a89e502ce 0x214c1908b47011a 0xe0c1dc40558006 0x154038405f8776) (w 0x2f603f83b8813f 0x138213cc5271351 0x4240ad435988ba 0x10d604580708707))) (q (q (w 0x1a9a0fcc50903f1 0xf8c00d4483861a 0xf8e31088148037 0x121a172c62305c9) (w 0x188421344878c56 0xe9e2c383a6884f 0xda25cc5851445 0x18842bf40378c4e)) (q (w 0x15fe30e8b1e8a4f 0x1e12313c0030ee1 0x18742fa46298c52 0xed636783b48beb) (w 0x4b2353c00312d5 0xb44068412d87ce 0xb46183838881a3 0x2b2a183c05315e5))))) (q (q (q (q (w 0x5d45d543898b0e 0x17ae00185ea82eb 0x1b32269c00309a5 0x18844dc46cd8c46) (w 0x1dc630e89bc8e0b 0x2ea316c62d101d 0x14c3bb40bb85fa 0x9ae1aa826a8eef)) (q (w 0x1332180c62f0601 0xc14144cd8a06 0x18be00187548507 0x2c5a027c621009d) (w 0x14c17943e987d2 0xde2f280368eab 0x34224bc625092d 0xc3c16840d1851a))) (q (q (w 0xb463158388851b 0x134a187c61d0cc1 0x18ac30a43898c46 0x18560808a9a89a7) (w 0xeba07bc0f712d9 0x25441db46238532 0x4bc161462b9216 0x1e1609c87ce8cc3)) (q (w 0x337213cc34d04f1 0x2d342ca434d8992 0x5e4620480f9276 0x1eec23c884c82f3) (w 0x219223cc8d711fa 0xeba40ac7a1054a 0x77401148ab88e2 0x71e0e38b568047)))) (q (q (q (w 0x20ca1c7c21f071d 0xa943ff448d891a 0x235426988f48fff 0xa541724901914a) (w 0x13e237804e9217 0x219a4a4c4b3114d 0x254650b87c305ba 0x1c624a4c949112d)) (q (w 0x162447747198452 0xb3c5924953914a 0xed423d84f092d7 0x9cc4e8844088f7) (w 0x6c03b84f092db 0xf9c2418b39100e 0x8cc4ec401b8a96 0x1de27984f90b92))) (q (q (w 0x269643c858510ed 0x269e0468a77164d 0x269c0ee81c70461 0xb5c47b49a7815a) (w 0x2ab4015817c9353 0x26e604689e70422 0x103a4dec0c90289 0x103e0648161147a)) (q (w 0x26f220bc60f082d 0xcbc4dc80ad081e 0x2f5448180c90d6e 0x23435b802b0426) (w 0x269a307c9030192 0xdac673858b021a 0x183c002805b0e46 0x324481808d1372))))))) (q (q (q (q (q (q (w 0x1ccc227840e8c1f 0xdac0a2815502be 0x32430783950e4e 0x5564868903011a) (w 0xeca1d5c3ab11f5 0x21aa1d9c42d1212 0x2182207c8790792 0x8a43b4442d8792)) (q (w 0xdcc17d804a8e67 0x77c03a43738742 0x13941e28c9680eb 0x7bc31b476989c2) (w 0xbc40e1860d1692 0x7940ba490985e6 0xb0415f804d03cb 0x26e61448ce8934f))) (q (q (w 0x303a0f6c34303d9 0x29fa1d9c54b0766 0x8e439849bd9346 0x9162c282449383) (w 0x21aa4e8c5890f4d 0x21ba4f6c7c9059a 0xe1a4fac7ab0526 0xe4c04f4387879a)) (q (w 0x27de2298426813f 0x1f4c038832d1421 0xa943e249f98b0a 0x1a4c4ff82e093f7) (w 0xb3403e49ff8806 0x27ec3cb4a018272 0x26041c5803c93f7 0x1a618680688717)))) (q (q (q (w 0x24be43e892f1821 0x18a501c45d1275 0x122a031c4bd05ba 0x1de4196848b86d6) (w 0x281e2e68a528ef3 0x24ea504cc6f0421 0x4240444a158796 0x288e2298a849433)) (q (w 0x22f446f80971159 0x10ea04bc50309fa 0x125400448ad88ba 0x2604581ad186a) (w 0x1c00481cf15e1 0x22c0d68211000a 0x241568ae88013 0x125604f8009800a))) (q (q (w 0x2f02514c00900e1 0x15ac59d4a2d800e 0x22c0d68317145a 0x1415e8a18947b) (w 0x87c2f542bd800e 0x860108a5a9433 0x2cb224ac2bd0929 0x1b3c24a810f086a)) (q (w 0xea21ac39300aa 0x28cc63484e50512 0x114c6048875119a 0x14c1c980551246) (w 0x10d41ef83bd057a 0xaf41c980551452 0xbc410a82028077 0x2ac1dc420385ea))))) (q (q (q (q (w 0x43c1978a37005a 0x6b410880091246 0x2601d82bd0116 0xee43a8ac31659) (w 0x27a004c009013d 0x154042408b994a 0x6bc3e940858726 0xe22055c58500e2)) (q (w 0xaf61b484fb0b3a 0xae2197c1910895 0x1de43e4443592a2 0x112e2c285870fa6) (w 0x1a6421c876714b9 0x3f451644958d9a 0x13742cd830e81fb 0x32d226ec6d70dd6))) (q (q (w 0x25443e2424b8496 0x3fc225459b929a 0x1efc3e487d3197e 0x166c07fc5870b0a) (w 0x114c4ab845d0f96 0x166e51c87cf0fb2 0x1e436b84dd1051 0x18943e78a390b36)) (q (w 0x3fa03cc7d90b9a 0xda43e140ff88fe 0x5bc3ba87c5043e 0x10d43e244dd80f2) (w 0x1f6431284dd13f6 0x112c200820c886b 0x2ac4fc8a3d0ad2 0x1f242c688250f7e)))) (q (q (q (w 0x2ae2c287d30b0e 0x1d1438d87010be1 0x171439d87670d12 0x2ac3e087c30472) (w 0x3fc41289fb09e6 0x161c3e487d90c4a 0x2ae2c287d30b1a 0x5944fd857f0f2d)) (q (w 0x1f3207fc7670e8a 0x1f2c07f87cb140e 0x1cec351862c81ff 0x15544ec44018b2e) (w 0x1efc2e684010466 0x16143e985870f92 0x1f144a887cd0f8a 0x1f2c3e180ff0f82))) (q (q (w 0x173403c84350156 0x262427140798fb2 0x18842c985990c1a 0x42c08286f88157) (w 0x10064ca82e481ff 0x97612e81f71501 0x2cfa02fc05f0625 0x2f2c02f437986f2)) (q (w 0x3334467405f865a 0x6bc0d98bec886b 0x137600188628897 0x32c22cbc765158d) (w 0x8444ec859b84b6 0x72401280290356 0x141c2cb8bed1682 0xe4c0d78531130e)))))) (q (q (q (q (q (w 0xa65a3802580aa 0x85443284990419 0x1a8c3a282f70afe 0x100c03b873b0ece) (w 0xc4a880af0f42 0x2c8409582890c26 0x165c0db8c15036e 0x2c8c0148b47035e)) (q (w 0x1102014c32109ba 0xd8409f831f01d2 0x1b6437284a1094a 0x60403b80b10e72) (w 0x940d984031642 0x305409587a110c6 0x1f9442880af036e 0x15400181af0b2e))) (q (q (w 0xc840148b47028e 0x4fe0b08858804b 0xc01480250966 0xa1c0e3859a804b) (w 0x84c108802995e2 0x42404381ad10ba 0x50400181430fce 0x27541c187e68393)) (q (w 0x138a18fc1c90006 0x184c25983cb120a 0x2c64057813f00aa 0x1bc03d80870efa) (w 0x217c02a8393063e 0x2c8c4b38003004a 0x57c66980f2827f 0x2bc02a815d13e2)))) (q (q (q (w 0xc0b08859128a 0x217c4b381c9027e 0x3ce0128b230006 0xa6c0c381370c71) (w 0xbdc29c857300c6 0x1a041c381331236 0x1df43d083cd043e 0x303442c816702ca)) (q (w 0x197c36086411326 0x1d5c3af87610d46 0x15430b86130ec6 0xc428885b0fca) (w 0x1ac42ed818680c7 0xbda09fc5370a72 0x323439786a30832 0x184c31c863b027e))) (q (q (w 0x2aa209fc21f00aa 0x4cc48d813f06c2 0xf3432e86c90dca 0x2b4c40a413f80aa) (w 0x1cb417b86810512 0x1e8410f813f0d42 0x1540b381650efa 0xc428885b0fca)) (q (w 0x172c30685730ae2 0x4fe30980630c16 0x14d429c82530551 0x87c340811305ee) (w 0x154309877d02e2 0x216c3f28b2305ce 0x106c25041c98006 0xd441ae85370a72))))) (q (q (q (q (w 0x34040ef82151882 0x219415682df15e2 0x30cc3d082490ffe 0x1ec1c88163151e) (w 0x1a8c4cf86410392 0xf2437b86eb0de2 0x15cc09f8859181a 0x18c306860b0ade)) (q (w 0x9442f80550c26 0x217442887e512ce 0x3cc4a88caf0f86 0x218a031c0031646) (w 0x138437586d1150a 0x2c640578cd3063a 0x58c42c81df035a 0x1ec0b38c8b131a))) (q (q (w 0x217c02a83930c26 0x1d943a6413f8006 0xa610280288393 0x15b416f81df022e) (w 0x15ec2db835d044a 0x114c55f84ef06b6 0x16da102c1bd0bfa 0x774112857d02f2)) (q (w 0xab41588c3302ae 0x724057831d040a 0x218c27c85cd10ca 0x259c012885f00aa) (w 0x3cc657885d1646 0x172c001806310c2 0x2bc2998c6282f3 0x15430b89e10bf6)))) (q (q (q (w 0xdc43241c98256 0xa140ce81ad0392 0x4ac2e5800310be 0x138c375890f01f2) (w 0x5e442c81710796 0x154309813f0efa 0x32bc5918967004a 0xc031886101e6)) (q (w 0x21643f5877c8257 0x2e3a09fc16502c6 0xea422785b91886 0x114c2998765021a) (w 0x29242f78215015e 0x219440a82f7152e 0x259c02a83930c26 0x1e845918951195e))) (q (q (w 0x32c20841798006 0x1d94086839d199e 0x12820e4c0550726 0x11642318441031a) (w 0x2bc18e87530806 0x217c02a88630392 0x216c3f28b2312ce 0x1e8409981790006)) (q (w 0x267c4c9891d027e 0x1d74351865f0da2 0x182c3b187570ec2 0x184c03188610256) (w 0x32bc3e1802500aa 0x2c8c07989510006 0x8242354025968e 0xbc039406380de))))))))) (q (q (q (q (q (q (q (q (w 0x1ce31084ca805f 0xc1ed87410845 0x1d0418185dc81e7 0x1834305863d1742) (w 0xae44ef82a50536 0x4ae46f8809105e 0x129c339836103b1 0x24fc4cf86630586)) (q (w 0x2c0460f86990bb2 0x4ce09c82dd054a 0x152c46988070849 0x162447c88ed02da) (w 0x23141d5812b0266 0x51c47088df1012 0x23ec43d82dd00a6 0x4ae3db858d10c6))) (q (q (w 0x5dc339800103b1 0xa4c4d386630172 0xae44b086450536 0x4ac47985870c36) (w 0x14c46f880910c6 0x1edc47d887b05ba 0x4ae0d88c308003 0x4ce04380810d75)) (q (w 0x48a0bcc35309c9 0xbb405c418d812a 0x12bc1e286b08173 0x29d452685951276) (w 0x7b20e4c8311326 0x1c1428982b90cba 0x2562102c4c31062 0x26340b8425386f6)))) (q (q (q (w 0xaa6179887a8537 0x9c2173c22b11e5 0xa9417243038532 0xa5413f8848863f) (w 0xda415c82150512 0xb3c4e5882d09ba 0x27621a8c86311f6 0x24fc15f8233022e)) (q (w 0xa240eb82f10d32 0x6bc13f820d00ae 0xe0e41684f909ba 0x7642bb86770e39) (w 0x79c022806703b3 0x196c4ef814f0c1a 0x83c10a82f30d36 0x2af4469438783ae))) (q (q (w 0x1834049856f09c6 0x19744c98757029e 0x105c348893f042a 0xb5c26e83870586) (w 0x1032049c8f3105a 0x8ac1f583b70aca 0x936416808d049a 0x24c1c3c1391189)) (q (w 0x272c1d5824d0f22 0x23447d88630fae 0x24e43d88f3105a 0xef41f3851311a5) (w 0x19f4629424d89ba 0x1f435d85bb025e 0x75c13485650056 0x272c431820f0422))))) (q (q (q (q (w 0x20b404683b70772 0xe7410a82a8873b 0x24c30d86a3049a 0xb5c4e584dd11e6) (w 0x24e47d88630fae 0x129c37386a30551 0xd7446283ab0272 0x23416b84dd076e)) (q (w 0x272c3eb8215105a 0x19c1b1424d91f6 0xb0c25381e7008a 0x196c34786df029e) (w 0x137434d82a8808b 0x79c02288c483cf 0x1e441d583870726 0x272c10a824d015a))) (q (q (w 0x93647d87d705ae 0x1e4410f838714c1 0x79a154c16710f6 0x1f416180ab0d1e) (w 0xaa446984c3070e 0x24c126820f03ae 0xb5c4e5882d011a 0x24e47d88630fae)) (q (w 0x11c45cb81850b51 0x18341e283bf083e 0x1d5c27183e30c16 0x21ea0c2c4c30dd6) (w 0x2a22126c4dd1272 0x260438a8b5f0456 0x172c2b7824d11f2 0x130c416860b0c1a)))) (q (q (q (w 0x23e2126c7d711a6 0x2b64238822b007a 0x264c27183e3077a 0x1624476824d0ec2) (w 0x223c47981850dae 0x130c451882d09ba 0x6163db87d711a6 0x9362c383c90a25)) (q (w 0x2c0205cc2950171 0x23e449f80b90d42 0x83c47681d702da 0x86c2c486eb1326) (w 0x144c2718215042e 0x21ec3c88ad90de6 0x934479818502c6 0x137446f88d30986))) (q (q (w 0x228c3eb82d7105a 0x150c23983468173 0x2741cf8067172e 0x410d80330136) (w 0x272c15c8587111e 0x1a7c324886305ae 0x21ec3db82a51602 0x272019c8fb09ba)) (q (w 0xbc09a81311296 0x85c08a80650aea 0x277c324860d0066 0x1a6c34f85d7127e) (w 0xa945808a450d32 0x137446f888f1012 0x23ec43182d71396 0x2ce2019c87b0f6e)))))) (q (q (q (q (q (w 0x23b4479860b0b96 0x79c2c4858713be 0x21ec26e88e112c2 0x85c10d800080cb) (w 0x23e2033c87b09ba 0x19c4e5803300ca 0xb5c0b281670f22 0x24c45188fb10c6)) (q (w 0x119421f40338fae 0xce1d5803280cb 0x175c5cb83870229 0x182c2b78b7911f2) (w 0xf1c1e183ab12d6 0x24fc4ef8033077a 0x1a6434d88ed11e6 0x258417985890b0e))) (q (q (w 0x59c43d879100ce 0x272c26e888f02ca 0x218c16b80931146 0x269a019c7d711f6) (w 0x1764314829502ee 0x2a0c10b84dd11be 0x182c43d86f305e2 0x23b4351864513be)) (q (w 0x138c2c486f70dda 0x1e4456c80b10a26 0x93403d813311e6 0xcc46980b90986) (w 0x1f5c16b80931146 0x23ec431882d09ba 0x19e0b080339396 0x2ac049c4b31189)))) (q (q (q (w 0x7bc5d0409d91e6 0x2d24271860d06e2 0xbc40e18a590966 0x1d5c04e858d118a) (w 0x24fc37289930d32 0xb3c161807d0d22 0x19c469887b14c2 0x23ec26e88091396)) (q (w 0x2e61598280813b 0x2e32098c25b13b1 0xb94431413581f2 0x13ec04988fa82ef) (w 0xae20c2c27509ba 0x218a0f3cb13052a 0x1b5c34c88fb16ce 0x1e420f7c27509ba))) (q (q (w 0xf241ec88a3017a 0x165205ec3bd105a 0xf440c38c930d56 0x9243c8821707aa) (w 0x83410881f900fe 0x223c404819d037e 0x9d436b875711be 0x1ccc2f288fb09ba)) (q (w 0x85441685b70ade 0x7e60c283bd03de 0x1c1c0fc823f0a3d 0x23b426e82750ed6) (w 0x20b42dc8533007a 0x7bc10a8185077a 0x2a7c203820e83f3 0xef40f78215105a))))) (q (q (q (q (w 0x7e60c281f915b2 0x324c35784670b29 0x85c1ea83d1030e 0x1b5c34c876f0c52) (w 0x6b40d78036847f 0xa545808ad08493 0x2a7c10882491092 0x1b5c34c882d042a)) (q (w 0x7e447c823f0f22 0x9d40c281ef11f6 0x202444788df09ba 0x218c1a880f283f3) (w 0x6bc0bb88490516 0x8440ce851f11da 0x228c3c8831500fe 0xf642ce859f017a))) (q (q (w 0x23ec0fc88f30792 0x237c40481ef042a 0x1a643b58707105a 0x61426e82750dae) (w 0x315c1dc407f90f6 0xf2417340bd8422 0x3ce1c9882d15b2 0x15b40ff85ad1475)) (q (w 0x6163938abb15de 0x1a8c43d8a1d05e5 0xd7446284890dce 0x13740468213030a) (w 0x51c10a8275105a 0x1bcc26188fa828f 0x51c45180f310f6 0x1b7452c4147842a)))) (q (q (q (w 0x231443d88fb16ce 0x234109818506ba 0x2740eb8215105a 0x23ec4cb88c483df) (w 0x228c079887b03f3 0x23ea0f7c21503de 0x854462887b0682 0x41445a835310c6)) (q (w 0x32820ffc4d901e2 0x26c2718043006a 0x19244c9802f0132 0x23ec5b3869f0d42) (w 0x1f5c0ae887b0f6e 0x28c07981470f22 0x56c451806f040e 0x202405881ff13ca))) (q (q (w 0x9d441688df111e 0x218c0f7812f042a 0x3cc10a81f88087 0x51c3eb409990f6) (w 0x56c54e815d03be 0x7bc09780430266 0x22d2051c82d10c6 0xff451a83bd02f2)) (q (w 0x1a840db89930d76 0xa4c4b882f5033a 0x228c2aa884910f6 0x38405187b70132) (w 0x4bc021813302b6 0x137410a886303de 0x10e13a84d9105a 0x264c091809509c9))))))) (q (q (q (q (q (q (w 0x9c41a986870ca6 0x4144b88293116a 0x9c2aa86bb1092 0x9d426c84dd01c2) (w 0x234108819d0f6e 0x20b402189e703be 0x75c097809c804f 0x25641689e710c6)) (q (w 0x57c3c8802710f5 0x10c416809513ca 0x1f5c1c3809c804f 0x279c0eb8863004e) (w 0x16e2013c043105a 0x57c56c4095817a 0x1bdc049827509c6 0x24e35188fb004e))) (q (q (w 0xa4c049817711f5 0x270a049c7b710f6 0xb3c12d83830356 0x77408b88fb13b2) (w 0x9fc43d820d00ae 0x10c13a882d035e 0x1fc451858911da 0x212404980328087)) (q (w 0x9e43180270086 0x9e013815d0065 0x9e013806711a5 0x11f459c8263180d) (w 0x10e0e887dc8067 0x762033c3dd0d65 0x129c0f4805106ea 0x2d9c34c899f12d6)))) (q (q (q (w 0x18e299806280a3 0x27640818add1425 0x1fc0ef811680ff 0x13241d3407f93b2) (w 0xd242da88790b0e 0x1ec18a83370efe 0x157c1088a1100de 0x71c0ea864310d6)) (q (w 0x31c15d89e50356 0x2edc60a817f04b6 0x14c2f281b3036e 0x44c03f81af1646) (w 0x266403185a68127 0xf34275876d0e4a 0x21aa031c2150b0e 0x2663bf8063011a))) (q (q (w 0x83438c822310f2 0xac456d81dd186a 0x2c8c02982430f7a 0x1fc42781af10ea) (w 0x2bc204ec09310fa 0x65415682e900ea 0x21f404e81cb0322 0x24e03f81af0126)) (q (w 0x21e450982230131 0x90c38c8cb115b6 0x213c43a8b2300a6 0x26640c83a500fe) (w 0x6bc04c80f917fd 0x26640c80930f46 0x83412d82af0709 0x24c3d1809904fe))))) (q (q (q (q (w 0x206403f81af10ea 0x1d0c1218ae28127 0x21aa04cc07f10ea 0x30c0658b0b00c6) (w 0x1ef40e588790efe 0x2640ca82250446 0x6bc59180531426 0x18e1d2807f109e)) (q (w 0x32c41218ae717fd 0x21d41d2806303be 0x6aa031c07f035e 0x96c0ee87430ad2) (w 0x24c031827f041a 0x20640d7887500fe 0x1fe09c87c480c7 0x24e3d385870f69))) (q (q (w 0x9c3dc8c671285 0x114c1b389b50f66 0x15423e87b1141e 0xa3409640998f4e) (w 0x27404c87b4813b 0x1e9c31f8367136a 0x11d43d88a0f08fa 0x250c01287aa8133)) (q (w 0x1ee401387bb0b9a 0x27623e87b308a6 0x2954146857b08f5 0x283c23e809d0f6a) (w 0x1e8a04ec4750f62 0x1d4435187a116ce 0x1eec2e6861d0bda 0x11f43dc8453004e)))) (q (q (q (w 0x16dc10a84830a66 0x11d452a8a0f0af6 0x19fc59540a38f62 0x7c42a0863707fe) (w 0x2c4c3d140bd8b9a 0x2f418784b70d62 0x1ebc3d28799049e 0x714312876b0e6a)) (q (w 0x1abc12540bd8a7e 0x182425b85730a82 0x1e943cc80bd0c16 0x1b5c3ab85cd0f5e) (w 0x714312876b0e6a 0x1d142f687ab0a7e 0x9c2e687f90dae 0x1ec4507836f08a6))) (q (q (w 0x1ee4312809d0a1a 0x28c3da858708fa 0x1e8204cc7bb0132 0x26604c809d8006) (w 0x2f1a051c1670ee5 0x15bc37385b70d46 0x12f448a8139094e 0x5843cb40bd859e)) (q (w 0x3ce16b894c8187 0x12b43d180dd03d5 0x45e00180991516 0x3744ba85110bdd) (w 0x17143cf87b90f46 0x1dac34487450e6a 0x1e9c2c4861b0dae 0x1ee430e8239022e)))))) (q (q (q (q (q (w 0x9c3cf80030f66 0x9a08bc7a10f76 0x1eec08b81238b9a 0x156454341178f72) (w 0x1a8c0de82f30baa 0x29143b1828900e2 0x26401385cd0c8e 0xb3c00187b90c3a)) (q (w 0x1e843dd81170f46 0x25340134117895a 0x12b408b87a70b12 0xb3c00187b30f72) (w 0x45e3d087bb0f46 0x1d5c14e8ba10c11 0xae410b821b0976 0x173436b894d12c2))) (q (q (w 0x9c2c487730f56 0x2a2c27887a707e6 0xc3d182cf022e 0x1e643dc861d0f42) (w 0x1ecc3dd858d0132 0x1e8417287a2822f 0xa24012861b0d46 0xde402986790f56)) (q (w 0x2643d88b4507da 0x1e9c2c481170f76 0x2c043d1412d8f66 0x2db434641338d46) (w 0x4b608b8099025a 0x267c4ef872b0f41 0x2c0434c869b127e 0x10c42fe82890f46)))) (q (q (q (w 0x14c545839300aa 0x282c61d41478132 0x1e5c01381470626 0xf9c5b684c70f56) (w 0x1ec408b812d1516 0x1e8a08bc7bb0132 0x4b60128215133a 0x307c144827f01b9)) (q (w 0x12f42e680250f46 0x45c3dc8027025a 0x4b6061879d0f76 0x4cc65382d70f41) (w 0x1eec0618025097a 0x2d7c14485cb00a6 0x26408b812d180e 0x77c03840c38f56))) (q (q (w 0x8e40004117813a 0x9cc3d381e30522 0x6743bc823104e2 0x6dc107858b14ee) (w 0x87c4b48699138e 0x5843b980e10f2e 0x1ed404c816713e2 0x1e8c029809d0186)) (q (w 0x45c3cf80050f42 0x1de43d340018f3a 0x16142c387b300e2 0xb344b78026822f) (w 0x409781430f2e 0x1e843d180530f3e 0x1ed404e8005022e 0x1eea000c0990186))))) (q (q (q (q (w 0x1a644cf82e1097a 0x1eac3cb821f12d2 0x11340a1877307f6 0x4086897302ce) (w 0x1ed43d087a300a6 0x640e80990186 0x266c0b085eb0f2d 0x1e843d180c30f6a)) (q (w 0x30c3da821f02b6 0x28c00088230f46 0x2f6c30784ea8147 0x113c22680c90f36) (w 0x5843cb89690d32 0x1e84029809d00e2 0x28c04c80011046 0x1ed40b38773043e))) (q (q (w 0xae2000c7a30186 0x2663d1805301ba 0x2761678bbb05c9 0x28e5668c7b057d) (w 0x30e11c86890c8a 0x4b6229826518a9 0x4ce0a1814102f9 0x51e25784b113d1)) (q (w 0x211a0bbc9d10f65 0x74a0bcc7b501d6 0x1c2a0bec31d0796 0x11320c8c7ad01d6) (w 0xf9c1db41ab98b2 0x71e4e0887c838b 0x24d437a87571731 0x219a0e5c0530dae)))) (q (q (q (w 0x14c4184025804a 0x8e414589a683a3 0x89432c41c38386 0x75602982f483a7) (w 0xbba0ecc05305ed 0x14c27241e380a6 0x7be02984e083d7 0x17ca0fcc0530be1)) (q (w 0x14c2f641ff80a6 0x8fe02985ee840f 0x1682121c0530b49 0x14c303424b80a6) (w 0x96e029860c849b 0x138a13ac0530c11 0x14c305427f80a6 0xaa602982f0851b))) (q (q (w 0x264215dc0530b4d 0x14c2ca42e780a6 0xbc6029882685df 0x1b5a179c05315f5) (w 0x14c41542f580a6 0xc3e029861a85ef 0x20ba1a4c0530ed5 0x14c3b6435180a6)) (q (w 0xd8e029872a86a7 0x180a1b7c0531229 0x14c08d437180a6 0xde602984ea8237) (w 0x26821c1c0530945 0x14c28b438580a6 0xe76029893a870f 0x24d21cfc05309f5)))))))) (q (q (q (q (q (q (w 0x14c36343a580a6 0xea60298962874f 0x1f21d5c0531745 0x14c3d4407d80a6) (w 0xf1602986d48787 0x133a100c0530401 0x14c38b43c780a6 0xf8e029896e87b7)) (q (w 0x21b21f9c0531711 0x14c38743fd80a6 0x105e0298b28881b 0xa0a00ac0530029) (w 0x14c041428380a6 0x1066029862e8107 0x2cba20dc0530bcd 0x14c117441f80a6))) (q (q (w 0x108e02986be845f 0x139a218c0530c4d 0x14c1ac443f80a6 0x1166029880e86b3) (w 0xd321f8c05307e1 0x14c500434d80a6 0x11d6029855288d7 0xe3a15cc0530571)) (q (w 0x14c4b5438f80a6 0x120e029876888f7 0x4fa24cc0531211 0x14c15e413f80a6) (w 0x128e0298894857b 0x80a0e4c0530391 0x14c50a420380a6 0x8160298204894b)))) (q (q (q (w 0x1420f3c05303cd 0x14c501405180a6 0x2f602980bc895b 0x5f204ec0530139) (w 0x178c430405380a6 0x40424281aa82fb 0x1b615989e100da 0x147a0d5c9111919)) (q (w 0xc7438488d1177a 0xc0578353069a 0x67410482df0e06 0x35c4678ce310b2) (w 0x23345c68285037a 0x26ec046806f0f12 0x21c04087fd0206 0x12be001885885bf))) (q (q (w 0xac41568c35001d 0x21c2258c103050a 0x1a2c14484af045e 0x1f3a25bc10302b6) (w 0x5040eb8289075a 0x83c097868b10b2 0x40c25b821502b6 0x55a1d6c4af10e2)) (q (w 0x16144fe88d1055a 0x233c0d2800b19c6 0x69646684b1035e 0xeb2258c2cd0571) (w 0x2f2415c41a5834a 0xeb6001828910e2 0x161c0d781d311a1 0x3c42c83ad19c6))))) (q (q (q (q (w 0x26ec16f82b1055a 0x23340d2807b011a 0xb7e0468984834b 0x25da1d6c6850691) (w 0x330446b44af895e 0x62e14a818a896f 0x1f8a25dc2930571 0xf2c1cf44c78dc6)) (q (w 0x1e8c091898e8993 0x2f42091c87d10e2 0xbc2968035023a 0x25ec10a82090136) (w 0x1e8c091854b1812 0xd8c1d187c502ba 0x1b044cf876713be 0x1bb443c864b0c8a))) (q (q (w 0xf2c26986f70dd6 0x1fa4439887103de 0x1bc43a82df10d6 0x56c03d877f15ee) (w 0x11342298451062a 0xbe42780270472 0x58423e81c70f89 0x21fc2268027005e)) (q (w 0x6e4390402f909e 0x2d7c221871e806b 0x29742e584f310fa 0x1d9c43c85c70b92) (w 0x9fc1cf86eb0b0e 0x1f140b088710796 0xfec0138239006a 0x1ec57b877f005e)))) (q (q (q (w 0x21ac427887f02b6 0x21c2017c87505be 0x21f44c98aff084e 0x1c844e084530d22) (w 0x3243e28239089a 0x21bc0178141004e 0xbe4f9884f10fe 0x10c09480a9007d)) (q (w 0x844016852f06ae 0x2b740d8833317b6 0xb64f9802f135e 0x21e438a85cb0519) (w 0x21f42c382890eae 0x27041f18821127e 0x1f1457b82d70e42 0x4bc0a1886b10de))) (q (q (w 0x8e443a89f119ae 0x1c84437402f909e 0xfe427887f0f8a 0x114c1e5877910d5) (w 0x21bc57b842704fe 0x57c0b0877f10e2 0x1a3c002887f007e 0x9cc34386831326)) (q (w 0x21fc11c802f01c2 0xb40db819d109e 0x193a016c321004e 0x1322017c0050102) (w 0x2ac401fc86b07c2 0x5840af88710efe 0x21d4437814515ee 0x27cc003815b10fe)))))) (q (q (q (q (q (w 0xb401783210b16 0xd8c01f8b1a8087 0x1dfc013886f15ee 0x1b9417a875700f6) (w 0xf841a8868f03a2 0x1f12054c84f011a 0x2a4021411d86c6 0x10e016887f0642)) (q (w 0xf2c252891b009d 0x5740b087a310e2 0x108c15f82d70f8a 0x9c3bf80b10472) (w 0x21cc037807b15ba 0x21ac43b87e910d2 0x74436482f50dd6 0x213c1f083510d1e))) (q (q (w 0x1dfc57b803e809f 0x5840af886f10e2 0x4bc16182d70f8a 0xd44347804f02b6) (w 0x1f12027c84f07c2 0x1f401d82d70266 0x9fa01dc12f03ae 0x2aec4c98871077a)) (q (w 0xb0c1ae8691038a 0x21bc04682d70636 0x1f14558813280fb 0x2bdc01d89a500fa) (w 0x13c4f2886f025e 0xbc4f9804303ae 0x213c43f88750642 0x50c4f8403b805a)))) (q (q (q (w 0x13e0b280008087 0x87c246893110c1 0x1bdc35187550552 0x1df442984c3027e) (w 0x1f6190885910ce 0xfec64488bd0385 0x2a6242844d004e 0x2a447181c3004d)) (q (w 0x19144cf82a9052a 0x2a637b86eb0d46 0x7bc10a8a4b0ded 0x12143d041238fda) (w 0x114c2108293091a 0x2f343d041298642 0x1084179829307f6 0x58c16f807c827f))) (q (q (w 0x133203ec85d01f6 0x53c606804706ee 0x267c32d8993094e 0x218434c869b0d42) (w 0x11bc4988c11183e 0x1f43d08cbb0526 0x1f0c42b8129027e 0x2544190885910ce)) (q (w 0x271201dca390076 0x271c34c81d5042a 0x2040db819d04e2 0x1f640589f101c2) (w 0x2184432803302ad 0xec3e18587133a 0x2174429886710ae 0x67434c89c7159a))))) (q (q (q (w 0x29dc10a82a90572 0x2ab44a88ab90426 0x4bc0a1805d00b6 0x202c133808100fa) (w 0x1a644e3871a8067 0x254410a875480fb 0x8ba094c143155a 0x14940db413f915e)) (q (w 0x1eec16785c28363 0xa4c3d089450642 0x1ed42c389f101f6 0x1e9c4f880fb0526) (w 0x27c407d80330526 0x9cc08b83ac8373 0x1e8460382390f6a 0x38407d844501ba))) (q (q (w 0x45e144880b04ce 0x254401d8cad0251 0x56c021804f025e 0x14b4149819d022e) (w 0x20400280330a56 0x1d5201dc2671016 0x1a3c34c82bf03ca 0x6e2027c683138e)) (q (w 0x84c4e7821500b6 0x13c139819d00ae 0x8e42a587bb059e 0x1ebc02080810076) (w 0xa4406e879b0f42 0x38432882930516 0x4344b380fb020a 0x77))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123709487775768),(1,516155),(4,136903090692231),(6,8412526041763293757582),(7,1026919682631073939),(8,657604719695413264),(10,9150666050926625734753),(12,119309226336310),(13,9187564043226448666831),(14,109962371203209),(15,69521167655635563243274390),(16,114363102060679),(17,8486322025807343886504),(18,6107422778),(19,114),(20,564555972801316400685026263178),(22,8523364136041000206391),(23,126456052441227),(25,571993284369636462694364545079),(26,37782326473739374294351901),(27,1035928528602734689),(28,104580053358461655569883162),(29,4685796232327512704634955948826679),(30,1121528813870252208),(31,69520835123299291566161937),(33,96217804750987),(34,8457992613195915435313312821362705),(37,454635521119779644742953360505291189829698),(40,2535578526833910179499284564893722),(41,31133418919791602167889937),(42,639039),(43,96768768655499),(47,69823399137573463825432678),(48,62871780364736984255660168),(49,15503646784),(50,12618117929805699014681),(51,123708951339206),(52,9187564041576241553613),(54,136903627563161),(56,1425470),(57,4612181467718820167742),(58,8855225379884650250379),(59,111834013960417611940257874),(60,74959156763271189135605788),(62,11843327641718031310870),(63,702611573944311835),(65,9150620989089882620001),(66,13892706443),(68,113809789468807),(69,113811735838855),(73,1080977170468036632),(74,72845455409661261185933454),(75,24832032869),(76,74960116115557459769655320),(78,940931153109909574209830920251),(79,1695918),(80,114363102478398),(81,52178486817342868605389232924977979442),(82,1080977721432080433),(84,3936374195800735012566711550732753853452001309),(85,37783101327070711194812465),(87,1753174),(91,96768768655505),(92,1121496924475826326),(93,2028471242300489109506482273075206),(94,596749967690269139898234003485),(95,113809789468734),(97,1072109273214080734491128037431),(102,132503030603838),(103,100617059229834),(104,126034796605192810220724249),(106,126457662529594),(107,116010826260627),(110,136351656902713),(111,819738700904136727),(121,309521584070634994751219654685),(122,118211795427475),(123,96217603448967),(126,100617059246215),(127,1117010915222438008),(136,963870386017198219),(138,1414190210337841178),(141,7159938205905548295122350609023005),(142,7708172398801253031162754724528187),(144,927841586246377526),(145,29079742750146929419105614792311136282),(146,131956495745048),(147,15827824379233561034778),(149,127005338452103),(150,70125962498741015371522135),(152,8523229028602338467990),(153,94018781536390),(154,1040432681274695833),(159,74960116115557459970998320),(163,117269494288334069109948482),(168,569520428044771573778397487238),(170,1080990368567353455),(171,8892357563210836279438),(172,85770228949019),(180,1035945575864393792),(182,616566985867709923647262564411),(186,3689583026114675408906),(187,1035941174194331672),(188,8855256894083166822423),(189,91819019944070),(190,131951865233469),(191,1116993322700849286),(192,124804368777350),(194,7637861870959007711399),(195,14905419600110310195234),(196,5050916748231637524408481984356504),(197,309521584070553915114519978013),(198,693273021356469244245145993233),(200,846818694612989590738297348151),(205,23757373539),(208,1324087979945549830),(209,1324114368224616471),(210,9187487455640946892896),(213,7464540821924799542774677616730129),(216,1049465722005479563),(217,15503646855),(218,69823804979453883109982342),(219,11745411211),(221,8486475167988299972808),(222,101167352111273),(225,6368961371981203987926392372650033),(226,1085491219147604110),(228,8275495495325248885217986582396953),(229,2535585959914349090630153049432090),(230,128104850071694),(232,28723494974),(233,132502896615590),(234,1441187619047669808),(236,1441187618913452080),(237,495449291230806078),(240,1012665177679242374300435759121),(241,11806208975238779568176),(243,67959316885319019117753140997377032226),(245,193520556769360),(246,3166841946426044148030950735741819418986127386),(247,193520556802136),(251,124806650757288),(252,1693419988130136120),(253,1121528813870096557),(255,1693419987324829752),(256,436896997912944662),(257,792352958149339777467081539640),(258,1393946315766926663740641418101945777732689946),(259,1693419988130267224),(272,277328793864097631546246447120),(278,12618009843415447429145),(279,495431697299865648),(282,69521204589668203077492890),(283,309521584070576447406509350968),(287,1693419988130267192),(288,8264929560728911937686),(289,13577312605488510795824),(290,8486150854382591680561),(291,12765664863547799822362),(292,824254950284402785),(293,13577312605488510992464),(294,1711436585663037532),(297,307042076661072441721976324130),(299,1117015867252736089),(300,118211392782471),(301,1711436585126035516),(302,75264524642111064458494120),(303,8486322022506594091070),(304,136904768463029),(306,9187523502580377649304),(308,114363102224523),(309,9187559539076260069576),(314,1711436585663037500),(315,103367400792108542871592982),(316,131957033328807),(317,7896134288640320413774),(319,193520556802128),(321,129361814882671981649944602),(326,1711436585662906428),(333,72846045561347634380341390),(335,11806925099258993950776),(339,1008923428546789520),(340,1441187619047702584),(347,1121498023584800892),(348,495431697299898424),(349,13577312605488242360368),(350,309519166034469777960820260923),(351,1414163272303001642),(352,1414163272303001626),(353,1414163272302936090),(354,1414162721943142426),(360,4169401058206027399182),(361,1751943141101494282),(367,8523422700980246274198),(368,12765561280206010277917),(369,2515266397298923014271456770277404),(370,1441220604597854264),(371,1441187618913476656),(372,9187564043223428407462),(373,10536566800),(375,495449291499438142),(376,4058562950183015301142),(377,3579082731499056414746),(378,27716862014),(379,4612208486017445355549),(384,36574175444400737622671416),(385,93696215411453014768295958),(386,14794739153262386675778),(387,9150620989088540139584),(389,16711819465),(391,28991930430),(392,1950155953819623483),(395,932341341542989959),(396,8597218685024632193230),(399,11806479223652350386201),(401,846849518089030855946956030024),(404,132505044328583),(405,1121523315976626377),(407,131953543487632),(408,1040445326933483655),(410,7600743172037384085561),(415,707127268266688561),(416,37782510941183410327478320),(419,128452205653182433972502536),(420,28186624062),(421,74961665925842512922214550),(422,279807698138956480216125546510),(423,576949579437753854169768378502),(424,27918188606),(425,28455059518),(426,16711983320),(428,1585333595798208599),(429,34760011924706101771714630),(433,940939013525403965817992208413),(434,1585329197751664719),(436,563010430923399216),(439,4612172457219889520669),(440,34760417753075723381891134),(441,55497500136692758080654953694668324934),(444,27716862011),(446,819741454247182390),(449,29319845736436971480891418),(450,1441187618846318617),(451,19109721485375914416294164928947306530),(452,4612181473766201106491),(453,1121528813870227632),(455,299615645720150700367538536465),(456,96218878451854),(458,114363102445743),(462,495449291230937150),(463,495449291499372606),(464,12322920481182758551622),(465,12322785372643846045710),(466,495428948319420442),(467,33248817702648774633439246),(468,4058720595413104549917),(469,63140865388219903148654454255768895554),(471,4464634536726975152184),(472,1932092074401251350),(473,9187564043226448634056),(474,9150670557827942711496),(480,945838393240854617),(481,1441187618577784849),(482,34760196396652087829258262),(483,106394622638975222121504855),(491,1080987069696835665),(493,113648177709826064551198776),(496,126457662529600),(497,4243246565901516333082),(498,1121528814205788361),(500,123708951314577),(503,136128068501605072126751667837006543773702),(504,4280162599536406544434),(505,3579078226249758760989),(507,126457662529626),(510,12987624833859011608673),(512,1589839392301080632),(514,2028466291749516073564784185065478),(515,132505111232683),(516,9187564044322738634842),(518,4464607518977232977976),(519,1080977166776803392),(520,136903359135890),(523,14020088505352482938909),(524,571983612963129057768741756954),(525,96723215973969593341820976),(527,34760676011998004210286618),(529,4243246565351491977242),(530,616564265231213465769741893692),(531,1585335794821455960),(533,29319845722916825340444701),(534,1080917242319331386),(536,1441187618846343197),(538,8486511163792654278743),(541,1540279456911474758),(542,1540279456911474710),(543,34760196392146288641253398),(544,1540278906820018198),(549,8523413693231168676015),(556,62265435742883225868632126),(565,4058693559520279740445),(570,4169459592355658563601),(572,113648177637742084650664052),(573,4612172457769041354800),(577,1010265462141132823407404638274),(579,1585329197751697425),(580,12765583798203610259485),(581,113812742463627),(582,136351656132665),(583,111612242813070),(585,1121521666105114777),(586,436943330768375441550184389349291197915186),(587,4464621029226359275576),(588,64475265903537215234865257122152022050),(589,1085468127255675049),(590,9150404801458388541468),(592,1558296054712647754),(593,33249039122127203351011342),(594,4058720593763770023953),(595,1558296054712582170),(596,136347495702621),(597,1558295504352788506),(598,4464607515128875319358),(599,9150593952645758320700),(600,4058576464280700780573),(603,1117015863091757145),(604,13208413754460270542886),(605,4058576464280767881241),(607,11585253399457786454071),(611,968354193495605302),(616,1585333595798102089),(617,508960090113040446),(618,118761685901447),(619,123314123386405015691821122),(623,1585320401323098192),(628,75264524642109967430238414),(630,9187523509180333392056),(634,23757471843),(635,118211392749703),(636,1884387),(647,111225640025575109828288529),(649,4612181467718081822749),(659,4612208489316584456252),(669,2454431560583041301546289728946210),(674,136904567079064),(675,297137347494716231541116469282),(676,59822521210098784988871188381136650310),(680,1121523314097250473),(682,113811735830679),(683,1080992019110232232),(684,1117020816129196200),(685,131957033476281),(700,37480722217142522764345388),(703,113643639274792352479641625),(704,9187564032779745624237),(705,131957301805228),(709,8486322025257252274310),(721,13577348635934797389872),(724,297140974714950986839901093940),(725,30226244894692669982834698),(734,932341341543014539),(737,495431697299898416),(751,13724936103172250435636),(753,1080949679992578107),(756,85768417288256),(757,495431697098473501),(762,37783396492986989851140125),(776,4612194985662782857233),(778,9187559539076192723097),(780,174),(783,1927609367575453758),(785,36574286124867380446683161),(788,11806461178467313852433),(789,8744783628215493673102),(790,96722588789153246367694908),(792,14351864145614343323654),(793,8486466158039661658246),(794,74960116241692341310070841),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(800,3481969),(802,3547451),(803,14020088512500852293692),(804,3481873),(808,1040455773166362759),(809,3514649),(810,3547417),(811,8486470661086043586694),(814,3514653),(816,1414215499172503594),(818,9150404784419448447030),(819,14499591248083033849922),(820,1765472634030309454),(821,37782510927659966860230685),(822,10884029392041627942946),(824,3350823),(828,75264524628593670587252920),(829,106390084312058685821747280),(830,932345739924947091),(834,3449143),(836,3547447),(838,8486497688185728516296),(839,3416379),(841,12618090910408166268950),(842,9150548930945954291766),(843,80273610948675),(849,3547457),(850,3187015),(851,4058720581118044012573),(852,3219811),(854,9187564043225576104141),(855,14942313105852063088706),(856,15052993570294320398402),(858,1085492868750647503),(859,8855473063568490938479),(860,75264118786712700137881800),(862,68917073721254765286047891),(864,3383631),(865,1085494515534741673),(866,284752808613717738307371589654),(868,3514703),(870,37783174906860530037088278),(872,3383639),(873,9187564044324550647983),(876,3514711),(879,3416411),(882,3514715),(884,1080944184179867760),(889,29319845686888028321480733),(892,1116972981198831736),(893,1121523862846480534),(894,4612181467718820233278),(898,4612181467718618693661),(899,3449191),(900,3481959),(902,8855364996965891448886),(904,544996032413884464),(908,8892357563211104788655),(909,11437499272096421175318),(912,11585118278274758623261),(913,13960339595),(915,113813011087535),(916,1080977169931051089),(920,37783396492986988307562525),(921,1121528812326477993),(922,3449203),(923,8855446079355061403737),(927,1040432131183132734),(929,1026919683100868776),(931,896312544523829383),(932,188030850195478),(933,34088149114895),(935,72846267097939447437975686),(938,1441187619047702576),(940,116010759012502),(941,1585329197751664657),(947,3383667),(951,11806479223652350410805),(952,37783396492990289057349692),(955,11806997156854105620528),(962,8264843959346414444571),(990,101167352152230),(1007,8356652372350208401395432087339056),(1009,819735405792378934),(1011,80273610948666),(1014,29319845722916825541869616),(1016,927821796849270862),(1017,14020088509750865256508),(1018,963869287847886934),(1019,1080957378722119729),(1020,37783396492997435614281784),(1022,1008886590141939808),(1025,8486150848334338334799),(1027,9187564043776204480729),(1033,98967590600828),(1034,1116976274834145337),(1039,125908444364911),(1053,14362787926),(1066,1117015867252219962),(1092,67963555881682433734205539306254295058),(1108,12214329398),(1109,4464634536726974890009),(1110,12618117935304398225478),(1111,1116992773347090489),(1115,126458200187019),(1151,118761685950611),(1152,74962256262181963698995262),(1153,131956832059503),(1155,1612349146718330915),(1157,11806479223652350386231),(1158,131956831797359),(1160,9150621011627119288416),(1161,9150621011629736509529),(1163,9150666047626010296409),(1164,103367622207080622914215958),(1165,12322888955985366491143),(1166,3449209),(1167,3088705),(1168,968375087236792467),(1170,12322920488329584156742),(1171,13577312604388730871887),(1172,1080990368299081867),(1173,827009236169686802116526080079),(1174,4464634536726706651192),(1175,792356584151810166637734625335),(1176,5050916748228279694518374927679548),(1177,13909362977973501091862),(1179,126454374121496),(1182,4058720581117775577113),(1183,3383611),(1184,2892091),(1187,1121523315305160857),(1188,113256207982670),(1191,4464607515128942428222),(1192,10469515325),(1193,1117019165250486383),(1194,72846267160992591470190726),(1197,1080949679992873053),(1198,4464607515129210863678),(1199,1909594969066029115),(1202,113811266068646),(1206,215426352397781691466688806934),(1209,118209782169742),(1210,11437526296992653131814),(1212,12987070839973862924305),(1213,132506722082992),(1214,118211527385238),(1215,2629947),(1216,1121528814205984944),(1217,1085497268139466959),(1218,8523422700980246069390),(1219,1044962122311065775),(1220,3121505),(1221,648571678695759951),(1222,1085463728604979342),(1225,3514721),(1226,2892097),(1227,37782510941179012280967216),(1228,3481935),(1231,3383643),(1233,2842939),(1234,131956831281216),(1235,777456570030584208179836887080),(1236,1080925487314198557),(1237,103371643597287042329468950),(1238,80273610948732),(1240,86322065752122),(1241,8597218666330316988586),(1243,9597304910),(1244,118209782366265),(1245,123154899664974),(1246,12802558334100885135386),(1247,702630265642000443),(1248,37783396492986988307603485),(1251,3383607),(1252,2028448957264014187361744988487686),(1254,2629943),(1257,3449175),(1259,153824247165813226898073070772647151149090),(1260,1040432131183337622),(1261,9150404798711757217846),(1262,2892119),(1263,3416445),(1265,1117015865104793657),(1266,113811198787734),(1267,113811266068650),(1269,131955220668480),(1270,927827290380279867),(1271,824241204979908742),(1272,96217603424395),(1274,83568923975735),(1275,1585386374235431003),(1278,932346290217803914),(1279,284754017687192385712879280150),(1282,1085494517078286505),(1284,614091105974070521880817033358),(1286,13892706366),(1287,1026944424662982860),(1289,1040432130981970062),(1291,85766269542459),(1292,4169459592355456983057),(1293,1035913683047817277),(1295,5839151168),(1296,1008921227375640728),(1297,12618550290764498919494),(1298,1121528813870252205),(1299,1085495067303862445),(1301,972895731307700371),(1302,100617059221639),(1303,824255500577480846),(1304,932341339932147846),(1305,16711983288),(1308,15033663581),(1311,1035913684591624253),(1312,833263249520951440),(1313,1121528813870317779),(1314,37783211921949166332772408),(1315,1666466566462398514),(1319,8486322025257252348046),(1322,1085492869623087313),(1326,13651153631026661179442),(1327,1116976274834137143),(1329,819690870202114073),(1332,10335928343),(1334,96216797241383),(1336,968375087236817043),(1337,13651108582383788974135),(1340,23576857725373137717116934),(1341,8855486620552029077654),(1342,80273879416966),(1343,11585073225236054728730),(1344,1121528813870399654),(1346,12618090910408166268998),(1349,1085491220020134095),(1350,2028466290842674116885172300431366),(1351,824254950418817166),(1352,1121528813869990061),(1353,131953073455153),(1354,136904768684244),(1356,12618550336945597931607),(1360,118211594215559),(1361,68917073721256414755258518),(1362,10469777501),(1363,8486470663288824971398),(1367,309521584070535900716010537016),(1368,1026938926433427591),(1370,68917073721254765286482070),(1371,136904768422068),(1375,1121521666642092236),(1376,136351858401432),(1378,500916249596007452038377671161135122415682),(1379,1040449723772100783),(1380,136903694032953),(1382,11437499272096421175334),(1383,9150404794861318774800),(1386,9731309592),(1387,1008923974476701785),(1389,98967590600768),(1391,9187406391946964574286),(1393,99517547561103),(1397,1085494518957400233),(1400,828762948495360138),(1403,68725718605888),(1404,1040449725382910157),(1406,127007620407462),(1407,1121520016703504534),(1408,11806479192865823457309),(1409,132502963167313),(1410,132505110650929),(1411,7626978365443625745080110658600985),(1412,9150233644883486842959),(1413,1040449725517127830),(1414,37782916796576828725092408),(1416,114363102503054),(1417,123617277192009961460531234),(1432,12765664862997775466522),(1433,118761685926023),(1435,1121530462130856089),(1438,132506990485703),(1439,8486475169637500305608),(1445,132506990280809),(1447,136904768684089),(1450,127008090284233),(1455,1121530463808970968),(1456,113813212225681),(1458,927827290380263451),(1459,1441220604597854256),(1460,114852565094406981922807837),(1462,136905372664009),(1465,75264118786712700272099528),(1467,1040450275608510671),(1468,1121528814205984976),(1470,100949106403997718168084494),(1474,13651153631026661310546),(1477,100615380738099),(1478,1040432681274695830),(1481,8264825944946160115767),(1483,33853944717761840547381292),(1487,968389931650171026),(1488,33853944681719847509622818),(1490,111829918476953286232129607),(1492,8265109701964690702432),(1494,32946106614362808659296262),(1497,75264524642109967228846280),(1505,788210208669253766),(1508,1008859097451700283),(1509,125908511481958),(1510,118761685926041),(1512,1666456664415027250),(1513,1121515068766748853),(1518,8412692696942356586638),(1522,27112816739),(1523,118207567044679),(1526,8523413693231168536710),(1527,824243403734728790),(1528,75264524642109965081100456),(1530,1950091627960090650),(1535,100616455241874),(1536,136905572950073),(1537,614085967264501865862002835606),(1538,1878064273109434418),(1539,1121528813870317752),(1540,1121521666105204940),(1542,1585329197751697487),(1543,9187564043226448634072),(1546,101167352037514),(1548,136903627759817),(1549,123155570753552),(1550,1117010365533331514),(1551,37783211921949166332739613),(1552,1103483076057677966),(1553,118211594363033),(1559,1121521114201645228),(1561,98967590600762),(1562,96218878623886),(1563,14832705692),(1566,1040455770549117063),(1569,10470252679),(1570,8892357587952868196564),(1571,1008923972597653593),(1572,1121523315976298665),(1574,828762948898177171),(1576,828762946549137542),(1578,1117015863091470423),(1579,128106460790951),(1581,927820696397815889),(1582,8855401009271242760281),(1584,1121496924677357718),(1585,108202919607636519172038694),(1588,16175112368),(1590,828762948562706598),(1593,824254949210833034),(1595,111829881506892948957519927),(1598,118761685925911),(1601,1035926881885814886),(1603,11585897383967863488556),(1604,12765583798204147130397),(1605,132502896590993),(1606,13577312602188029632529),(1609,122408351372412926619615298),(1610,96718530118121073832067097),(1611,123315045737123898500644930),(1612,503638508511097501600358499547805483597858),(1613,8295815049477530046913680240992290),(1615,932341891634380939),(1620,122407096840672632358789126),(1622,11843327642267988451354),(1623,85770296336442),(1624,1026919682966642856),(1628,9150512885652569923662),(1629,1116976276981882938),(1630,5608458783281008812048),(1631,1040450275608486038),(1632,1116976278793887833),(1633,1116978477548707933),(1634,927827291655610446),(1636,8855139796093801996316),(1637,963853891463290969),(1640,8855328947281171587153),(1641,963853889651286074),(1647,69823804974949731310583942),(1648,1035913683047768091),(1649,1035951073422860384),(1650,126457662636143),(1653,1035896640617848925),(1655,71335109796399563205386415),(1658,131956831281210),(1659,1080990369439408224),(1660,1414224295265525810),(1661,9150666047630171045977),(1662,1117024664419237999),(1664,96768768483467)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2395259 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc3f386cd1359 0x41407086510076 0xee0dd8b3e8067 0x215a020c0d902a5) (w 0x9fa012c003004a 0x1f6425a83f30236 0x238c40688d510fa 0x2774542404f90ca)) (q (w 0xe4c02a80a080b7 0x3661e989d68143 0x218442c84d310a5 0x4a609c841e822f) (w 0x1c14457847f107d 0x1f0400c84530ff2 0x1c120dcc84b1152 0x1f04454801908a6))) (q (q (w 0x11f40dc41bb909a 0x20d442681bb107e 0x71e26988468373 0x20f20f2c1670ef5) (w 0x114c0e886d90d26 0x640dc883b1152 0x114c382883e8637 0xc8642687c10032)) (q (w 0x18c441a82dd0931 0x20f425e841f026e 0x12443cf80e501d2 0x1f84420831b0642) (w 0x1d5c34c87c1106e 0x6e441d884d05ea 0x372072c8a90032 0x6ec41f81b982ca)))) (q (q (q (w 0x22a4426884b0ff2 0x39607284530032 0x1a4c0ddc9d30691 0x3960b080e48637) (w 0x2de0d48227016d 0x6a60f182f50d31 0xae20f1c75704b5 0x89e419884d059e)) (q (w 0x9d2190c99906a5 0x2fc2199c69b13be 0xd5e0c78981044a 0x214a1d6c40305e5) (w 0x108643587c90962 0xa7a221ccad0861 0x1fc437444593c6 0x11be3c288ba80ff))) (q (q (w 0xaa223fc139118d 0x12c614a823f123e 0x9fa23fc47f0fb1 0x132e35084c99326) (w 0xa4c06982d30c99 0x11c12880b307fe 0xb84253843106ee 0x1b9434c814f029a)) (q (w 0xb04348893f0cba 0x11e11c8139059a 0x2ce13781a304d9 0xc8a069c1051751) (w 0x1bf4426414d8806 0x114c072883f1152 0x177a00cc83d0032 0x4ec2e383a504aa))))) (q (q (q (q (w 0x8ac1c540e5847a 0x68e0e6800c8277 0x20fa0e6c58710c1 0x4a20e3c839038e) (w 0x1eb43d587a1096a 0xad461941298f2e 0x2a141cc84de8457 0x1b844cf89d30dd6)) (q (w 0xe6c02d867a847b 0x100c11e84a1072e 0x8f62c387d480b7 0x28a128c587108d) (w 0x16c37e40a38472 0x132439c42558966 0xc8e1658c9885a7 0xdde43083f30fa9))) (q (q (w 0x22621ccc9bd1911 0x98c12e44a784f6 0x8a41128c0716be 0x264c0f7819084c7) (w 0x100c11641918db2 0x12a625488d48993 0x2db2266c2950551 0x337a267cbb309d2)) (q (w 0x50c0a08a310302 0x25444df887e8303 0x137e25e824689bb 0x199435187570139) (w 0x137c17b86e7133e 0x18141f842f7897a 0x8e420183e3083e 0x13864c1889c883f)))) (q (q (q (w 0x1f42271c2b915b5 0xc42e44e582c2 0x6640c984e289cf 0x2372271c4e7032e) (w 0x14ac64185851306 0x1a643688a85062a 0x1414271881f0552 0x139c56d85090a0e)) (q (w 0x6640cb87f5117e 0xa241aa84530326 0xb3c47444e39466 0x13a4271802689d3) (w 0x6640cb8adb10ba 0x17d427244e38326 0x239401384031026 0x65c3fa885d09c6))) (q (q (w 0x138e45f81930332 0x320c3c5858508e9 0x1414038898702ce 0x2b6c27484e70a0e) (w 0x13960cb81990326 0x7c2c482890351 0x31a41f38215113a 0x14144c38c830b62)) (q (w 0x13a427385090a0e 0x6640c98adb10ba 0x139446e8071032e 0x138c086885d09ce) (w 0x162427088dc803f 0x6a628485070b0a 0x6641448a330c69 0xd52270c1970326)))))) (q (q (q (q (q (w 0x23621aac5450922 0x141c28281a90a5a 0x138427482b88353 0x65c0cc819315b6) (w 0x124642e84e7003e 0x13a456689cd0999 0x210c273802710ba 0x65c0cc8adb09c2)) (q (w 0x6a40ce835511ca 0x7e2488193003e 0x7520d4c4e700e1 0x265c45f4355932a) (w 0x16c463483bd042a 0x233456d85090a0e 0x65c0c98813003e 0xc02248c85d0332))) (q (q (w 0x28b2270c29508ba 0x139600a84e3821e 0x13da06cc0d9073d 0x12cc45f410f821e) (w 0x7c4668adb057a 0x124446e858510ba 0x6640cb81931026 0x65c0c98c8309ce)) (q (w 0x17ec31a44e98332 0xc3c344826d0512 0x64c2738adb0a16 0x14b40ce8199032e) (w 0x13ae42185050a0e 0x3843e8818113c9 0x1fd4201896d006a 0x22fc44e84b31796)))) (q (q (q (w 0x210c11c84eb0b0e 0xac18a81a9130e 0x1414296852b033a 0x7c46684e70a0e) (w 0x204c42e849111ba 0x14340cc81970326 0x90a00fc02709d2 0x7420c0c3d9043e)) (q (w 0x2a4c3aa41938762 0x66662388fc832f 0x6a626e8951109d 0xec646185851181) (w 0x42c223848b1785 0x314209808d018a 0x3161c9805500e2 0xe4c02a8a3100e1))) (q (q (w 0x27e1ca809e8827 0xe4c02a855500e1 0x111e35182e4872b 0x97e1c9805504bd) (w 0xe4c02a872700e1 0xc4e00f831280ab 0x2a8a248c01f12a9 0x7c55a44dd803e)) (q (w 0x13a600f8a0e89cf 0x2afa275c01f14a9 0x7c00744ef803e 0x13c600f8c0e801f) (w 0x124a27bc01f1811 0x7c4034493803e 0x141600f8ab089f7 0x1d0a283c01f1309))))) (q (q (q (q (w 0x7c5ee4509803e 0x145e00f8c448a17 0x1af2292c01f0d69 0x7c0ab452b803e) (w 0x3600f800c82af 0x32c2296c01f0cf1 0x7c315452f803e 0x13b600f84ec8a63)) (q (w 0x1c6200dc01f0035 0x7c034453f803e 0xece00f83b280d3 0x282212ec01f04b9) (w 0x7c0144541803e 0xb7e00f82de8053 0x98a0d1c01f0345 0x3ac181401f803e))) (q (q (w 0xbf417f8b8484c7 0x2ddc0628cbe8607 0x1ab42a1c4f7018b 0x154e17288508a8b) (w 0x15c617e82ff14e5 0x1f1c2598161110d 0x224c44287210942 0x1cec39c86450dca)) (q (w 0xbf417d82390ae2 0x21a22b8c851004e 0x14cc2dc821503aa 0x1d140f581ff077a) (w 0x1b6c36886a30dd6 0xbf417c845d0876 0xed659e83b48ae7 0xd222bac00310a1)))) (q (q (q (w 0x11f406245778e0e 0xbf417c88ac8b2b 0x4bc25588848b2f 0x19c274459b93ca) (w 0x4e40b087c680cf 0x13a617e82fb0956 0x2722cec4530139 0x12cc442459f93ee)) (q (w 0x57c3c084a31126 0x20dc17d897300de 0xac5cf44a38ae2 0x5045ff86971542) (w 0x15c441b810d0286 0x206a251c4a30287 0x128c44085a1811a 0x15c441b814312e6))) (q (q (w 0xa2422388508947 0xe8c56386cb1126 0x16241e5888b1036 0x1e0425185a11102) (w 0x50c4b9806f02be 0x20dc43482fb05f2 0x15cc44841438ae2 0x6dc60a8c2f0512)) (q (w 0x206c0d7844b03a6 0x161c2c4888d1116 0x220c2b888370726 0x2c1c43444478c2e) (w 0x40c4f2881a8947 0x15ce2b888370282 0x242b987230d2d 0xef444684a31122))))))) (q (q (q (q (q (q (w 0x1bac3a281eb0eb6 0x10ec36d86d10d46 0x5743c087a508be 0x185c223888102be) (w 0x15c441b82fd05f2 0x128e44381431106 0xbf417c81bb0875 0x15ce0a188830377)) (q (w 0x8cc2d2cc0506a1 0x22443d280f90172 0xbfc2b9845d08be 0x220c2b8883705fa) (w 0x128c2ba80270286 0x15d40dd4143910e 0xbf417f85a48377 0x2e4251c233004e))) (q (q (w 0x117c44887a501f2 0x20dc2ba81bb08ba 0x15d425141bb8ae2 0x15ce4ec881a8947) (w 0x16962b88837021a 0xbfc17c85770a41 0x15dc2b9888a8aef 0x4342518287033a)) (q (w 0x20dc2ba81bb1106 0x9a20ddc8870ae2 0x31cc07c80571442 0x2344ec81af1426) (w 0x169422388811036 0x221c2b888370286 0xaac14d40578376 0x3184448426984fa)))) (q (q (q (w 0x50c44382690492 0x15540468585111a 0x22042b888371036 0x28ba0a1c1bb0b12) (w 0x2340a181570452 0x162444688811036 0x6ec2b888370b0a 0x50c02b888a8287)) (q (w 0xacc5c6881a80af 0x38422f88910f4a 0x220c3a4843b0b2e 0x15c441b82fd05f2) (w 0x224c14485528287 0x50c086881b171a 0x50e2b8883710d2 0x220440d85550b35))) (q (q (w 0x1b940a1888b0b12 0x1cec39c86a30db2 0x6ec02b82330b92 0x20dc17e82ff05f6) (w 0x15e44380270ae2 0x1ce4372814389d2 0x224c44280270606 0x13a20ddc89110a2)) (q (w 0x21a43168699133e 0x15c441b800300ae 0xba46178ab68453 0x223454081d30a96) (w 0x224c16788850452 0x6bc42881bb10d2 0x8a640d8571106e 0x16241a886df09d1))))) (q (q (q (q (w 0xd3a134c00300ae 0xab434b85b11242 0x55c1b585610ad6 0xf9c39985a1076e) (w 0x17242c28233111a 0x1b8436f873506a2 0x9a444080090286 0x206c02b82fd05fe)) (q (w 0xc2b888370376 0x9c114888b10a2 0xd9c1894003910a 0x172c6004057864e) (w 0x50e1f882f10636 0x26b20ddc5e10625 0x8a085c10b020a 0x298c3d04023831e))) (q (q (w 0x1bdc351834103aa 0xd54243418f884e 0x12d400180d88453 0x36610c821d05c6) (w 0x1df20efc1df0c31 0xfbc0d0421982ce 0x152429c8173002e 0x1c4c27a851b0a42)) (q (w 0x1ac435786710dfe 0xc1af8589063a 0x9a601283208343 0x12ac02489251391) (w 0x115c54683a70942 0x94001840308c2 0x9f621a88b08093 0xa6e01284ad1149)))) (q (q (q (w 0xc3a155c02503a1 0xa9c54a42e3804a 0x117c0f542f1807a 0x130c16b877085f3) (w 0x33601280cc85af 0xae217dcc4d0f79 0xbf6012887902fa 0x1ca217fc025017d)) (q (w 0x12ea181c2ff02c6 0x1cdc2524321804a 0x1cfc481434191a2 0x2e400a4355804a) (w 0x114c49543a793b2 0x1f603e8430876f 0xc0e4ad830304fd 0xc0c1f7c16511a1))) (q (q (w 0x1dda181c15d01e2 0xe6c45089e51526 0x574468895b0942 0xbd4220816502c6) (w 0x1b444cf80270806 0xc0c37b86eb0d46 0x9445980f11186 0x18ec26b8a848607)) (q (w 0x128409b839b06be 0x267c201824703a2 0x1bac4c980270da2 0x23441eb895b04fe) (w 0x22840ae81650faa 0x3bc30c89e502c6 0x201405888b30606 0x211c07888c311b6)))))) (q (q (q (q (q (w 0x1bca181c0250006 0xf5c4ad827f0152 0x178c0b287d511a2 0x27940b1886102ba) (w 0xc0c42380f110f2 0x2a60128071004a 0x21e4229817d0fd9 0x52181c02512b6)) (q (w 0x1c1818cbf0c2a 0xd447b430391a2 0x8cc013840310c2 0x205a1cdc8c30172) (w 0x1f5443c8cfb0856 0x22cc1cd88d112b6 0x3c44f28a930606 0x5744ad87d502c6))) (q (q (w 0xc0e054816511a2 0x5f409c823317e9 0x9fc43083a70dee 0x256c18183d7011e) (w 0x58c0ad88d10faa 0x1c054816502ba 0x2a607888c30016 0xf040f789930505)) (q (w 0x5f443c886112b6 0x3c405c83ef11ea 0x50406480c7025e 0x256c1f743038152) (w 0x9a1cdc0a90282 0x1f5443088c3008e 0xe4c1cd8879108e 0x11e18180a90282)))) (q (q (q (w 0x9fa052c1d70149 0x1b944c98489072e 0xe5e53f83e30d22 0x11c450817d004e) (w 0x211c1cd816511a2 0x50443087d50606 0x11e46180a9025e 0x5e43b380770895)) (q (w 0xbe421f86eb01c2 0x240c038815f07ae 0x22cc26c84030f6a 0x6340ea40a9804a) (w 0x1b6c14986a30caa 0x211c349843f10f2 0x230c4f2867d01c2 0x940a080470f6a))) (q (q (w 0x22cc62e878f00e2 0x230c02380270152 0x2342054c15f004a 0xdda054c0a902c2) (w 0x11c0b388d10e6e 0x230c01388b30806 0x137c47b418d8152 0x65c34c899f0607)) (q (w 0x65e012887913ca 0x65c4818419011d 0x56c430817d0272 0x2c003810310f2) (w 0x6343ea88b31186 0x1f2005c0270152 0x211c43c808f8526 0x2c0bc8861032f))))) (q (q (q (q (w 0x1f5445980470f6a 0x65a005c0270152 0xb0a0bcc26701d6 0x1a8c3228755014a) (w 0x1b9c18140a5804a 0xd5443c817d014a 0x31c4308179108e 0x634005812f0182)) (q (w 0x230c45980a90faa 0x2e01380470f6a 0x2c440468af91219 0x296082852b07ba) (w 0x13da054c0251419 0x54226817116c2 0x141c0648141121a 0x29446880a902b6))) (q (q (w 0x2c0828047000e 0x127c0ba82c4814b 0x1dc10d821706c2 0x1d9c1c281d50746) (w 0x1bac35186450d82 0x23441eb81eb0dee 0x2184450887911b6 0x1de012878f00e2)) (q (w 0x23d43ea873111ed 0x261c03b8aff02c2 0x1bc03d8453062a 0x113422882890ab6) (w 0x32c4308b8d12e6 0xd540388233018e 0x1ed446180a51206 0x2c0828027008e)))) (q (q (q (w 0x4e42214077804a 0x21e43ea817d0526 0x1ed4461886102c2 0x1dc4238027008e) (w 0x4e44d48396814b 0x218446187d512b6 0x12cc26582e48183 0xf5c14988f70197)) (q (w 0x2344060815f10f2 0x230c4508861014a 0x211c01380470f6a 0x279454940a580ee) (w 0x7543ea814102be 0x29400581050862 0x1ed403b88470526 0x2f420bcc025008e))) (q (q (w 0x243458581b507f6 0x5040be8a7e831b 0x1d9c0c689e5025e 0x21e40bc8699127e) (w 0x2940058105000e 0x1dc42380270472 0x2e2c1d2400b90c2 0x5f403bc1390862)) (q (w 0x21e417a86990faa 0x50405f40a5804a 0x230c00580a5017f 0xa4c2184179804a) (w 0x1a643ea818d90f2 0x5e4423800b05ea 0x2fc01280470f6a 0x8544b240bf804a)))))))) (q (q (q (q (q (q (q (w 0x9c40ce81d500e2 0x21e401287b50526 0xbd434c80e1008e 0x40c423830f0d12) (w 0x1c6012800b017e 0x72205fc0250681 0x24f41e1838503c2 0x5843c7887911a2)) (q (w 0x201417a869902be 0x2c02387b511b6 0xc03888a11186 0x2fc3c74179804a) (w 0x2c023815f02c2 0xe7205fc0711142 0x5841eb88d1076e 0x74436480bf02be))) (q (q (w 0x5040bc88470206 0x9403888a10016 0x2c08180a480e3 0x632052c8c300e2) (w 0x11c3da82f50d32 0x211c03887d50016 0x11e4308025014a 0x1d52038c02503a9)) (q (w 0x9413740a5804a 0x5e60128270817f 0x1f7a0c6c0250551 0x941364197804a) (w 0x7460128272836b 0x2c020eac02505dd 0x9437e426d804a 0x9c601282f484df)))) (q (q (q (w 0xd42139c0250691 0x941a942a9804a 0xbd6001863885df 0x2b12181c0030c75) (w 0xc182430f8006 0xd0600186b0860b 0x18c21a4c0030ccd 0xc44443518006)) (q (w 0xd5600185a886a7 0x24c21b0c0251489 0xc0254397804a 0xdc601283708097) (w 0x2aba1cdc0250edd 0xc1c343a3804a 0xe76012839c870f 0x19aa1d3c0030a75))) (q (q (w 0x941cf43b7804a 0xf0e0018b96873f 0x32521f1c0031925 0xc64b43ef804a) (w 0x10ae012894e87e3 0x170a21dc02512b9 0xc2bc4441804a 0xeae00183aa8887)) (q (w 0x32a2223c0250e95 0x9424b444b8006 0x1036012840c88af 0x134a230c0250e09) (w 0x941804487804a 0x76e01281da8603 0x307a20dc0250835 0x942124489804a))))) (q (q (q (q (w 0x125e012862c884b 0xa7a117c025045d 0x94314429f804a 0x128e00184d6893f) (w 0x144a252c0250c3d 0x9422c44ab804a 0xd36012834c88b3 0x11d225dc0251201)) (q (w 0x9415c4475804a 0xe3e012838e8573 0x120a0f6c00303d9 0x9424c44838006) (w 0xaf601282bc8933 0x72600180250391 0x1e2265c025125d 0x941014079804a))) (q (q (w 0xc01282048407 0x72e01281ca840b 0x262001c003028d 0x942564099804a) (w 0x79e01281e6828f 0x108209fc025027d 0x9412a4421804a 0x12b601284e084ab)) (q (w 0x1332258c0250961 0x9401f44cd804a 0x62e012818a807f 0x64a079c02501e5) (w 0x9418d4193804a 0x45e01281168637 0x4a2039c02500e5 0x940914129804a)))) (q (q (q (w 0x2ce01280b28247 0x107a0e3c025038d 0x94113441f804a 0x98e0128262844f) (w 0x11120a1c0250285 0x940c74445804a 0x8a60128228831f 0x1262012c02501b1)) (q (w 0x6c427c40d986a2 0xd362c4834c8363 0x642016c2670059 0xa240384191886e) (w 0x134e50986188933 0x11040c6821f159d 0xd8226bc2e30d46 0x2f9c25c44e18986))) (q (q (w 0x6bc17444e988ae 0x6b60d6861885d3 0x392043c0870c31 0xd4c18281a10e7a) (w 0x1cd422d84550872 0x51c1ce84a30e12 0x23241af82ef04e6 0x239c43382690742)) (q (w 0xc742c483cb1022 0x101402540e59172 0x64c48d83a1124a 0x14c22a8269073e) (w 0x162418e80e50402 0xf2c45c881111ce 0x7e42e080be8097 0x161c47b4053852a)))))) (q (q (q (q (q (w 0x7ac4ca807081cb 0x246048819398b6 0x6862a5801f05e1 0x1862100c2130c31) (w 0x73c0064269986a 0x28b2142c211050a 0x1ed2084c6190212 0x18dc1a880e302ba)) (q (w 0x236c430817d0592 0x134160417d900a 0x32b4052404d857e 0xb5408a825a85e3) (w 0x1ec0468782822b 0x1fc42c386e8811b 0x30e061861885ab 0xf12182c4b300b5))) (q (q (w 0x268c12343518966 0x3840e842c38586 0xb74102844086a7 0x93c1a28546840b) (w 0x1bac052807106ca 0x14442e2424f8d32 0xd164c4827e85bb 0xd7e44b85871185)) (q (w 0xd9647b8587114d 0x2524672858919d5 0x12cc07289488743 0x8f43e440e586be) (w 0x4c60988b8c880b 0xb164ba8a6d0589 0x10e653f897f0999 0x219465d86230f41)))) (q (q (q (w 0x13e600f861889eb 0xb2416581bf0441 0x141e266871112ea 0x1f5203dc07b0c31) (w 0x186203cc7db00f2 0xf8c0c340a38146 0x8361068618830f 0x84410981cf0a5d)) (q (w 0x84e6458618839f 0x11421f1c5bd0c31 0x1b12285c44f0a16 0xef426d83b9062a) (w 0xe74581840c89b7 0x144634480be881b 0x47c0a4814b14fd 0x1a1c34186530d1e))) (q (q (w 0xf44110411f8e36 0x23241db88ba8293 0x9f20a5c7cd10de 0x89430c42218b12) (w 0x18621dbc581044b 0x1a4c46345138aa2 0xe8e16783a28a37 0x1862290c2cb05cd)) (q (w 0x10042134539835e 0xe1c5d28a848803 0x12cc13784030b9a 0x109c37587670da2) (w 0x274c029843c8a77 0x1862029c91d0d0a 0xb3c24b420f841e 0x215c1a88866887b))))) (q (q (q (q (w 0x976361825c86a3 0xa2a3c1310c31 0x2a1419e814d0d4a 0xaac0ea839d0db2) (w 0x53657886188007 0xc162c483051181 0xc6e18d89ab112d 0x70a19ec35110b1)) (q (w 0x18c41a41c385da 0x274c029851a86a3 0x146e25688c280a7 0x2112191c3230149) (w 0xb3c3f441218242 0x11742e6853b0a4e 0x15261b8898a8a4f 0xb921e9c3d30739))) (q (q (w 0x9c434c83690386 0x17d2154c2a90d1e 0x161442245518806 0x73c5c64553908e) (w 0x15562c48844839f 0x229209ac2b30269 0x2ca2adcc0d06b2 0x106430c45718cda)) (q (w 0x6bc09881ce8833 0x73e16684388263 0x141a2b9c2a50861 0xb3c53f45078472) (w 0x15d643e884b11fa 0x40608087590781 0x229a1e0c2cf0871 0x214c45288391216)))) (q (q (q (w 0x40465c457790d6 0x1a8c0524101914a 0x4c609886188af3 0x14cc5b3891f040d) (w 0x17342db85b1042a 0x2d9c58282068b03 0x1d8c3ae86a3123a 0xb3c2c0856f04ea)) (q (w 0xf640cb42078b9a 0x31442a4197843e 0x314057458188a6 0x15a2cbc45308ba) (w 0xc0442c4057882a 0x160420ac865091a 0x31419680668b03 0xf2412782ba80cf))) (q (q (w 0x16062c08860849f 0xefe1df84c104fd 0x93e2c38725049d 0xbec62880fd0f4d) (w 0x2ba07ec289054a 0x406452845d0202 0x1ef40de819500e9 0x404180828901fa)) (q (w 0x3f645288a1035e 0x23d447e85870551 0x93a080c8e31096 0x18620cac6990a42) (w 0xcc430c424f945a 0x94612888388663 0x135c15c816f115d 0x1f0442382cd0b0e))))))) (q (q (q (q (q (q (w 0x261c30c416f82c2 0x204447385068a43 0x14044934507909a 0x119c24144ff89fe) (w 0xefe1df84d10682 0x18640d782fb18a1 0xa341bd8354835f 0x1d5c167839f0712)) (q (w 0x150430c42fb84e2 0x20c064865686ab 0x54a041c24f154e 0x174401240db81b6) (w 0x1c4426683db08ce 0x96419848d082a 0x13a2127c4e3006d 0x1d6406b819d0512))) (q (q (w 0xe262718aa70cae 0xb164e3893f0589 0xc3a114c21f0451 0x121c60684d108ce) (w 0x215a187c4ff0792 0x1f944328861004a 0x9c43a2869910b6 0xf6e0258794804b)) (q (w 0x2bc12785550aed 0x1d8c14a845d0d46 0x186432383610ee2 0x339416789530b9a) (w 0x11b41d544d181aa 0x12cc039826f08ce 0x14ea274c2710eae 0x14ee3f280af10aa)))) (q (q (q (w 0x1bbc48e8b4b047d 0x9341d5856f04fe 0xebc23684670b1a 0x5241d3424d8966) (w 0x247413f823f0a7a 0x9343b0875d1326 0xebc233858d042a 0xeac13f41498966)) (q (w 0x1a6c35089df1326 0x119c236814900e2 0xd841d782d905b6 0x12cc29d824f091a) (w 0x17343f2885b0b1a 0x18620a4c85f0c32 0x7c4129424d89ca 0xa8c17685a30576))) (q (q (w 0x632127c535053a 0xa762b782538666 0xf0a108c2110c31 0x247c0ff42d98686) (w 0x140413a42db831a 0x161450d42ed8a06 0x16243e443338bc6 0x6845208c068757)) (q (w 0xf45bc857b09ee 0x87403843af944a 0x215c0398866843b 0x10b6216885288cf) (w 0x29c210ec2910439 0x2a3c00644e5855a 0xaa4464400d8722 0xecc24084f08723))))) (q (q (q (q (w 0x14065b6831289e3 0x6f2240c48116d9 0xa744c041bd8562 0x7c16782890b96) (w 0x644268c0716be 0x31423b805e803f 0x161c468405f8a1a 0x734429429d9132)) (q (w 0xac625e8034839b 0x161c45244778806 0x1d1c2c5453d91ea 0x11b41e945418776) (w 0x98c28c806487a7 0x72a032c5850f6a 0x173427441cb897a 0x31dc2258be489d3))) (q (q (w 0x25e4430444b883e 0x146642b877d10ce 0x105c1c081f305b1 0x1d5c0a781ef04fe) (w 0x24fc1ff865d1326 0x338439080350d22 0x12cc42f87d3147e 0x13fc1b940359182)) (q (w 0x11541e48c0d063a 0x2f34057414f88b6 0x45e65d811683e7 0x186216cc42d08cd) (w 0x117416b402f805e 0xe6097803885af 0x1e1a1b9c0731079 0x230a1c0c7950e42)))) (q (q (q (w 0xe041ec88f70e42 0x191466485190472 0xaac171839f1326 0x306402f4381954a) (w 0x1f0c1ec84aa80bf 0xf6643088670efa 0xffe3e48721114d 0x2b32184c3091529)) (q (w 0x23f414c81ff0a2a 0x1bdc34487bb11e2 0x1f4a14cc6ef123a 0xd8c3d543ab8756) (w 0xd447844178f2e 0x1eec26488c889ff 0x55e0ab86188993 0x8fa110c221094d))) (q (q (w 0x8e42e68acd05ba 0x231a16ec027047f 0x155643288fd06c6 0x18620eec1dd0c31) (w 0x20430c41a7834e 0x82e10586188103 0x1862104c2090c31 0x289c30c42238446)) (q (w 0x162e52786188aef 0x18620dbc1b70c31 0x2d8430c459b940a 0x141628286188b43) (w 0x18622d1c9fd0c31 0x18430c45a595c6 0x169e3a7861880c3 0x18621a7c34f0c31)))))) (q (q (q (q (q (w 0x31b430c45a9958e 0xc5e18b86188b5b 0x18622d8ccef0c31 0x24a430c449b8936) (w 0x123e24786188b6b 0x18622dcc9f10c31 0x340430c40cf819e 0x90612086188b7b)) (q (w 0x18622e0cc490c31 0x26cc30c45c38ca2 0x17564f386188b8f 0x18622ebc9d90c31) (w 0x327c30c45d98da6 0x3de07b86188bb7 0x186203ac0750c31 0x30f430c453f8a7e))) (q (q (w 0xa601486188bbb 0x18622efc98d0c31 0x25430c4185830a 0x74e0e98618812b) (w 0x1862124c2490c31 0x48c30c41a38346 0xb7e16f86188247 0x1862019c0330c31)) (q (w 0x4ec30c40b7816e 0x122e24586188277 0x18620d8c1b10c31 0x4ac30c402d805a) (w 0x6960d286188257 0x1862021c0430c31 0x68430c40238046 0xba617486188343)))) (q (q (q (w 0x186209ac1350c31 0x97430c4285850a 0x236046861884bb 0x1862006c00d0c31) (w 0xe2430c41bd837a 0x15062a086188713 0x186207ec0fd0c31 0x7c30c44e389c6)) (q (w 0xb161628618803f 0x9a0a1c4030285 0x20ea2f3c4f318ee 0x17b6229845f018a) (w 0x216220bc4170f75 0x842012ccf5004a 0x8544ba819d0152 0x8e417187110d12))) (q (q (w 0x1b44032883a8bdf 0x1a6412c80f7138e 0x99c21c818d025e 0x245c0f54065852a) (w 0xac0ae815f19a2 0x1bac03882150422 0x67c0be42598d32 0xb144ba871b027a)) (q (w 0xccc1658259138e 0x2c35b801300ca 0x33dc11c82950b0a 0x10e2005c5ef0152) (w 0xbfc0ae812f0666 0xc0441d891301f6 0xbc00588eb095a 0x942f78cf70762))))) (q (q (q (q (w 0x842005c29504ce 0x2b34117819d042a 0x297a009c2e30d12 0x2a4009802582ba) (w 0x87c03d879280cb 0x110a07dc22f0026 0x5f612182cb0a6e 0x384121c12f05fd)) (q (w 0x17c60b1877c8a6f 0x9c422b81971976 0x218442f885919ea 0x99c246884f10ca) (w 0x135e0b184d68be7 0x2344138825905f9 0x7c42214087810e 0x11c456a877e83e3))) (q (q (w 0x21fc43781db12f2 0x21e44d282710dd6 0x8dc1d841db90e2 0x17cc0ed82950016) (w 0x17cc0ed85ef19ee 0x326c11f400b804e 0x1cd41f8824b004e 0x10ec32087450d12)) (q (w 0x9c4171827307a6 0x103c43f853512be 0x21cc43b887110f2 0x2c481884f0fd2) (w 0x229c18788f083b7 0x1bac39288f711ae 0x17cc15c8271059e 0x2c0ed82951206)))) (q (q (q (w 0x23d413384d68017 0x1a6426588fd059e 0x23f467e8271059e 0x2c432887d11aa) (w 0x1e8c06e88aa8017 0x17344e087c502ba 0x21bc01384b304ce 0x76e427887f10e2)) (q (w 0x16ca11bc15d01b9 0x69c02a85590aca 0xbfc09983290056 0x8440ce817901c2) (w 0x85434481a90baa 0x2c38882e30572 0xae05481db052a 0x7ac0ff83d1074d))) (q (q (w 0x11e466087950b9e 0x1bac3a2815d02be 0xb140d482cb0592 0x42c17f812f0872) (w 0x2044054829504ce 0x10e2099c8670472 0x1f6c50b807d0a6e 0x136c1ac41a7852a)) (q (w 0x1eec14c80eb05f2 0x20ec0cc81a702ba 0x2a414a82670266 0x76c01388f110ce) (w 0xae0158267005e 0x9c1c9814910ad 0x4ce01581db0016 0x173411f87f31181))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c4ef891d004e 0x1a6434d869d138e 0xac099890b059e 0xbaa015c1db052a) (w 0x6a41df81e70436 0x1c4413882b90dd6 0x216c06a886710a6 0x12da099c2950fca)) (q (w 0x141c1e5842b02ba 0x1a24138869904ce 0xae40d4802705c6 0x2c2c688a719ca) (w 0x76c0158133052a 0x200400b80ba8293 0x13452e84c108da 0xe8c366823f159a))) (q (q (w 0xae411c84d10782 0x1d9c49f89c7052a 0xbb434e891d0d32 0xb3c485869b13be) (w 0xf2c0af878c8333 0x5240cc802683cf 0xae0ed802b0266 0x97c17f81d70cc1)) (q (w 0x306a069c50501a6 0x1f3c51c846f008a 0x4ce45d885902ba 0x2b5c131851505b5) (w 0x34c41d81330f5a 0x338c2c4802f1376 0x1a6c15c89c7127e 0x235c48582cf0d32)))) (q (q (q (w 0xa540158859119e 0x15d2015c26703b6 0x24fc17f8027025e 0x63415c869912a6) (w 0x3fc43e88fd059e 0x7b413f40d3805e 0xbc4348865d1326 0x4bc3ec8cc30aea)) (q (w 0xaa44a982ff02ba 0xb3c471880d004e 0x297c01780ff11fa 0x219446a883b01a6) (w 0x4ce015887d04ce 0x75410b83d5030d 0x48a0a4c369073a 0xbfc0ae812f1986))) (q (q (w 0x4cc0a489530152 0xa4414581630f26 0x20ec07f80d314be 0x219416788e3101a) (w 0x21f446a802f11fa 0x452069c2670056 0xdec0ae83c308fe 0x96c1a1845518aa)) (q (w 0x231c25480cb084e 0x1a8449f89df1326 0x23540c686990d36 0x330a07fc8fd059e) (w 0x235415482fb02ba 0x128a08ac8fd11c6 0x1a6c1e88b6703c2 0x11fc08d804504fe))))) (q (q (q (q (w 0x330c0b18793118e 0x4542c4815d0fb2 0x203446a845508b6 0x23f416788ef11c6) (w 0x11840ae87d8822b 0x330c23f81228267 0x4cc4a980a902ba 0x297c148828b022a)) (q (w 0x2c2c680d301fe 0x23f443282cf11aa 0x862005c02b10fa 0x7a40ba402b843e) (w 0x9d414b828f01a7 0x173411f804d057e 0x5840d480270472 0x213c439887710fe))) (q (q (w 0x1a2413887570e8a 0x9cc39a82e30c8a 0x4560b081a881ff 0x2c07f82950572) (w 0x338425e804481ff 0x116478878d0fa6 0x1142c282dd11ed 0x1d9c48e83b102ce)) (q (w 0x1a6434d869d138e 0xe4c0b08951099a 0x33d44d28903052a 0xdbc2b783b4808b) (w 0x584437835d0f8a 0xf9c05481c5013e 0x4ce427887f07c2 0x25446578647004d)))) (q (q (q (w 0x1c434d89df02c2 0xf9c0548095042a 0xa54133886701aa 0x3440e080d280e3) (w 0x13415f82530962 0xa5411c85cd159a 0xbb434c893f138e 0x256266869b13be)) (q (w 0x34667281a7004d 0x1f4c3d98095004d 0x1d9c4e3829505ba 0x133434e891d0d32) (w 0x5844a8816501a2 0x3fc022813300e2 0x5843ec40458016 0x9c434c843100e3))) (q (q (w 0x2c1338cfd0372 0x256022887d10ca 0x99c19081650131 0x1f6204cc87d059e) (w 0x5841ae88c7017a 0x2644a983e70142 0x219400588fd10fa 0xc62005c095008a)) (q (w 0x11630085fd148e 0x8b404ac15d0f45 0x1e8204cc40300fe 0x6740bc80eb02c6) (w 0x85410f82110efa 0x3461718689045e 0x1712069cce105e1 0x11207fc50309fa)))))) (q (q (q (q (q (w 0x5943d04045890a 0x1df20a4c2930267 0x8bc068821f00f6 0xcfc3e140d18292) (w 0x1a64427826d045e 0x58c1ec417584e2 0xa4c3d08cf502ba 0x213c4308cf502ea)) (q (w 0x1dfa0bac85910ce 0x25e40bcc7c502be 0x21e443f886f06c6 0x5740d4418790e2) (w 0xa4c3dd84410333 0x69e00982a90386 0x1d5c37580a9030e 0x1b94171864504e2))) (q (q (w 0x9cc39a80ff0556 0x7060ba81878472 0x21fc207807310dd 0x1e520f0c87103b7) (w 0x8bc009821f00f6 0x11040be82ba83d3 0x303420e81e90386 0x23dc45383c9090e)) (q (w 0x78415488d711e2 0x191439a80ff0382 0xb8c13986eb0e4a 0x5f60ba823904e2) (w 0x2ac23d8591132d 0x161447882cf0966 0x24fc25f82fe8383 0xb94366869901c2)))) (q (q (q (w 0x51407b41e1859e 0x78414987b502ba 0x70447b80470d6e 0x33dc4d289030762) (w 0x99c0ba802f02fa 0x21bc0b0811c828b 0x5d643f884f023b 0x1b94427811d0289)) (q (w 0x21fc43b8879094a 0xb8c32282710eae 0xc34295417d934a 0x3064209826b020a) (w 0x20ea0e0c47d09aa 0xc8400040d181a2 0x3440b081650352 0x5f40a2886119ea))) (q (q (w 0x5ac0d440d184ce 0xaa40e187bb0882 0x191439a829301fe 0x8e417182730026) (w 0x161412280d282d7 0x23dc15887d481a7 0x6a4201816701a6 0x20ec0b581610762)) (q (w 0x2c0a280a90382 0x8e4133802f02fa 0x5943dd40d381a2 0x23dc0f4829302d7) (w 0x9cc39a80ff0552 0x34411c80d31206 0x346013817d028a 0x69a069c12f0409))))) (q (q (q (q (w 0x3fc17186450152 0x51613987350472 0x1a64259859d04dd 0x15020bec2710eae) (w 0x2161b5808503be 0xf7c1b385b10b6d 0x178420441a78af6 0x1eac24985fd0c02)) (q (w 0x8e112802283d3 0x7a624981e90a01 0x264c34c87570b3d 0xe0a0f6c691127e) (w 0x169c04f835d077a 0x8160978c430676 0xbfc07b80f10825 0xcf207bc15d040a))) (q (q (w 0x20ec3d08cd301d6 0x1442102c85904ce 0x1eec36d829301d6 0x5641cc42198992) (w 0x8640ae81a90fb6 0x21fc46b88c90806 0x117c1e2423f8472 0x1f140ae87a301be)) (q (w 0x7840ae8b928497 0xc4a12cc8710f9e 0x120427b841311fe 0x8fc43342638a0a) (w 0x124c5b680f6847f 0x215c10284b30806 0x98c41d823f10b2 0x7a44fa40f784ce)))) (q (q (q (w 0x21bc0f082890526 0x75c2c582fe83d3 0xb3c53f82bf025e 0x99c259824b03da) (w 0x8e420182b10152 0x7a420182b104b2 0x20ec11f80f70472 0xbc0d3802304c6)) (q (w 0x9c00580d104ce 0x84621808881ef 0x84131833a8043 0x2140b0809f186e) (w 0x13bc54583e704ce 0x34407b800b034e 0x229c154886a810b 0x8e4139873501fe))) (q (q (w 0xa4c07586cc8113 0x334203821281ef 0xef41e5877d04b3 0x216442980d508ce) (w 0x5e2131c08501a2 0x21fc2598363007e 0x9c43ab887110de 0xaac37282e30c8a)) (q (w 0x11615b8044807f 0x2b34165819f0c79 0x7241498321070a 0xb8c34482710d32) (w 0x8e4139873501fe 0x58c02283da82f3 0x23c446481790f76 0xfc154881111ae))))))) (q (q (q (q (q (q (w 0x9cc044873501fe 0x102c208403f8472 0x12145e684810076 0x5743e4403b9076) (w 0x2b7c01d84030562 0xd0402683028077 0x38c073837b03da 0x32c586834308d2)) (q (w 0x1e9c14984010d9a 0x99c44d87ef0076 0x32a01dc2cf0472 0x5743d9829303ce) (w 0x339401d8589006a 0x338c1f083f70742 0x2c1318239007e 0x34401180850b1a))) (q (q (w 0x21fa01ac02704ce 0x1914372803b823a 0x9c417182ab0eae 0xd4042884f07c2) (w 0x1160d48320807f 0xd40b281610f42 0x1143dd40e3807e 0x3fc154816502c2)) (q (w 0x9cc39a80e30472 0x28a022c03f006a 0x16bc34c89c7127e 0x10a414485f9031a) (w 0x2dcc28b83ed0a5a 0x11f4240868d0d72 0x3dc0b2817681c7 0x339416780e31076)))) (q (q (q (w 0x99c01f804501aa 0xd404280d10016 0x1604427400b804e 0xb7c0828a7c806b) (w 0xcb424580a90a0a 0x21bc22e8002807f 0x1272001c87d10e2 0x4c22281c30d4e)) (q (w 0x1cd404b800300ca 0xb8c13986990c8a 0xe4c005850d04e2 0xe05482671076) (w 0x1e8c06f84db087d 0xe1c2f4815d01ba 0x21f4438886f08ba 0x2a41c982670fd2))) (q (q (w 0x22ec28d88c6808b 0xb342cc82f080cb 0x33ec3ec847f009e 0x20ec03284030b2e) (w 0x12b43ec404f84ce 0x100c027837707e6 0x13e133883b00ca 0x23543e7846f039d)) (q (w 0x78411f404f809e 0x114027815d01ba 0xd4286883b0006 0x2c01f82670016) (w 0x45c1c785f08007 0x21844278865082a 0xd60e68859085a 0xea423880950f89))))) (q (q (q (q (w 0x21ac43784870b0e 0x21f44388879081e 0x3ec10f8cbc807f 0x57406e813f122e) (w 0x1160af8267073a 0x1e24027c21f045d 0x1144f188d100cb 0x116133815f07ae)) (q (w 0x1ec0b180dd0025 0x1a6402284450702 0x99c01a803f06f2 0x161c48b40138006) (w 0x19b2022c29d1972 0x127c1f780b30596 0x1e3c3da86a30d12 0x140c2e886f7100a))) (q (q (w 0x12ec49681eb0602 0xf5c0ae80dd008a 0x8e4286826702be 0x4e421c4085853a) (w 0xa540658364812b 0xc0406088a081a3 0x3441eb8163008a 0xd7c042853d052a)) (q (w 0xd401f8013053a 0xe133800b0006 0x21840e6802b0e21 0xa54080401390ca) (w 0xd613380890572 0xd7c29e89c106c9 0x5840d48079006a 0x2c033802d0026)))) (q (q (q (w 0x1a7420d40138006 0x3ac3be8053043e 0x59460e87a102ce 0x213c13380131076) (w 0x27fa01ac00310c2 0x1f14232886f023e 0x5840dc87a301be 0x99c41d887d02ca)) (q (w 0x6fc0b98570807f 0x8bc56682cb0592 0x3fc17186890572 0x11611c82730e6a) (w 0xa2c0e1880d0645 0xaa402282950522 0x1a64322873501fe 0x8e41bc82e304e6))) (q (q (w 0x3ac0b287a680a7 0x21614a87c900fa 0x1eac3e680eb011d 0x1e5c09781ce811f) (w 0x30607080eb05fe 0x1a1c3cb86d91231 0x23c060871b00fa 0x3ac3dc408f82ca)) (q (w 0x23c3ec816500fa 0x178c04a87d480fb 0x14f41af80850b0e 0x1434029816100fa) (w 0x2160b28a5e80fb 0x2c01a803f00fa 0x99c009883b0006 0xafc4bf81d88007)))))) (q (q (q (q (q (w 0x80410881d7042a 0x6dc0c285da8027 0x321a01ac05d03be 0x19bc33a80b30306) (w 0x12cc42b403f85ea 0x1f642c815d09ea 0x1f40d484e10f85 0x213c24688670b9a)) (q (w 0x1f6133885910ca 0x1a2438d815d01bd 0x173422e81f90ea2 0x99c016887f1076) (w 0x23e43e8267046e 0xb443f82d71075 0x21f4438808f0f8a 0x23e03e800b04ce))) (q (q (w 0x85c10d86890ae1 0x20441fe80910dee 0x246660879511ce 0xb7c196848b0215) (w 0x2442e8892c812b 0x1434660809518b6 0x264c1fe4091852a 0x24448581e10d42)) (q (w 0x2460ae82950472 0xdfc02680bb14b9 0x11cc073893f0ece 0x1b3434c825306c2) (w 0x173416783c10746 0x1fec46588d71216 0x57c0ae80910f5a 0x862048c2950472)))) (q (q (q (w 0x8e422e83a302ba 0x12541d14095852a 0x20ec04a88d71216 0xa5411c82670122) (w 0x5c05a803e8123 0x2b3438d804d02e6 0x10e434c89c7127e 0x2440d4803f899a)) (q (w 0x8e4005850d052a 0x1ee2048c08f00fa 0x574241809b0232 0x1e4c181806f0796) (w 0x85406680b50026 0x1342ba819d002e 0x19244c98acd0146 0x1a7c35089c7127e))) (q (q (w 0xb9436688a50d32 0x203411c826703c2 0x9447e82cf11c6 0x9fc0668b08804b) (w 0x271c49f89930146 0xb9445286990d42 0x25040e1404d83c2 0xd2204ac6f304fe)) (q (w 0x19a4050809f00ae 0xf441e583d5114a 0x58c3c98095077a 0x23f4661804d14be) (w 0x235401287d9059a 0x23c029809111c6 0x1634005850d00fa 0x960b080038006))))) (q (q (q (q (w 0x1f0c4338caf0315 0x96432884f004a 0x1e8c06f89330afd 0xb441d816501ba) (w 0xfa026c26710fe 0x14340d4804d052a 0x940b082390016 0x277c2aa403f8006)) (q (w 0x1a6434d893f133e 0x5843ec82cd031a 0xc012803f10fa 0xc01f887d010a) (w 0x30c10a81d88007 0x58c08840258d46 0xe0018026807f 0x1362898a99128d))) (q (q (w 0x14e42785e710dd 0xfec2ff85230891 0x17142e482890b96 0x1a2427982390e36) (w 0x15e139873505c6 0x29203ec54f0375 0xf3c2cc83411626 0xe1c13f845b08aa)) (q (w 0x17f2042c4b3043a 0x30cc15a860100fa 0x8b43d08493009a 0x215c2a1883b0806) (w 0x2c001826710b2 0x1d4294856c809b 0x77c1f1836b0916 0x61c36c804c80eb)))) (q (q (q (w 0x1bac042407d8556 0x13436d86d10d46 0x218442c886710ae 0x14343f2885b109e) (w 0xc2a1883b0726 0x13603e82670016 0x9e4096835b0295 0x58c1dc8a39062a)) (q (w 0x85411880ad02be 0x170405482010baa 0x20ec1ae85670ad6 0x2c13380030a86) (w 0x21610c88d680fb 0xafc09681910d21 0x83c10881d704f2 0x57c05681a91472))) (q (q (w 0xc9c1fc8163016e 0x20ec02a80a90142 0x8e413380030a86 0x136005807d009a) (w 0x1f642c81cd05b1 0xfec27b8c7d00ad 0x1cd411c84f30b92 0xe44029405784e6)) (q (w 0x172402b883b0806 0x3fc005826709e6 0xc11c82730e6a 0xa2447f841080af) (w 0xcc0228313089a 0x143427b802d0656 0x16e401f8230811f 0x15ac02c805d041e)))))))) (q (q (q (q (q (q (w 0x29a40e8403f86da 0x17745f6819d0416 0x4bc0d4815f0462 0x15b40eb8423057e) (w 0x15c2e0808f007e 0x99c17186890c8a 0x8e42c1800b0006 0x6c401985b8807f)) (q (w 0x109418988ff05aa 0x2d92019c4f716aa 0x3dc049815d047a 0x75c09580331076) (w 0x1c8453f82bf025e 0x27ac07282cf03da 0xfc1af829d06ca 0xc133807d0472))) (q (q (w 0x292019c04d0016 0xa4c35187a10332 0x1464114821f0dee 0x219c42b877d0966) (w 0xfe427886110b2 0x27d417880f10485 0x1e1c0f082cf043e 0x2bdc125404d90de)) (q (w 0x1b64511405790e2 0xafc62b8691152a 0x15b411881d70422 0x80202cc3150b82) (w 0xb3c02c85690a52 0x13420182b100ae 0x1d411f8413008e 0x15402f85311076)))) (q (q (q (w 0x99c01f82390152 0xcc42d0830d0006 0xce005803306ce 0x22f4464835f0551) (w 0x235c0ca88f6809b 0x3fc15481c31022 0x22402286450e6a 0x8e413882e304e6)) (q (w 0x1a644e381b480ab 0xa4c009818d033a 0x4e0b1807b0126 0x2ac32288db0385) (w 0x9fc06589970dee 0x394167801307ae 0x13402a829d06ca 0x4e11c850d005a))) (q (q (w 0x16643889eb03b5 0x3dc049815d0809 0x15420183650562 0x4c41d8059009a) (w 0x1434133807d0472 0x4e00185e50016 0x21fc4378099083d 0x4bc1d2405590e2)) (q (w 0xce019801280bb 0x1fa443f844b10dd 0x301c4a3822a80eb 0x151403482050926) (w 0x1f600580030066 0xaac0a286d900a9 0x2d9c17681c280ab 0x1d5c02b81e1059e))))) (q (q (q (q (w 0x1cec3b386a30c8a 0x19a4354819b18ee 0x7a420182b100aa 0x143403e8239047e) (w 0x20ec03483930b1a 0x2c01980030a8a 0x29c0a9405584ce 0x2d7c0d0803d0866)) (q (w 0x13c427b831309f2 0x12140c7403d8902 0xe2c54a821508a6 0xb1c2a5803d061a) (w 0xf625983970352 0x26c42e185690255 0x12cc1cb81a9007a 0xf6427886710b2))) (q (q (w 0x9540b184530341 0x214c01e883b040a 0x99c42c886710ae 0x15400580030066) (w 0x15e259816c807b 0x157422984f91301 0x21ac41d84cf04aa 0x21c443f802d10de)) (q (w 0x16f4085407d84ce 0x13e452181a1089a 0xa4c10a81928113 0x13dc3dd838b0276) (w 0x235c0448453090a 0x6a410a85788113 0x179c0ae89810e76 0x20ec26780850aba)))) (q (q (q (w 0x8e413388c90112 0xcc02a807d007a 0x1bda044c00b0006 0x12140f589f5004a) (w 0xebc0d083bd08a6 0x5743d5408f82be 0x28e4047883b01ee 0xb3c133816d00ae)) (q (w 0x58c24281a0811f 0x9841c680408123 0x9741d784f70b4a 0x75c06684f90402) (w 0x28c0ce87cf025e 0x6d41b18a7f057e 0x1d8c34c89c7127e 0xa4c012818d0dce))) (q (q (w 0x152c27880910f5a 0x1cea012c2cf0472 0x15742f389810622 0x22ec012883b099e) (w 0xf403e8089011e 0xc019800b04ce 0xb4005402580aa 0x100c158824a8067)) (q (w 0x8e425980331076 0x213c438887f10de 0x88c2ea403384ce 0xf601281dd007e) (w 0x2c01fc0a900bd 0xd4c17f40418006 0xbc434c812f138e 0xb3c10a819d16ce)))))) (q (q (q (q (q (w 0x2a411f85d50402 0xf411c80411076 0x9413381dd0066 0xa2435182028067) (w 0x124c13f8c070dee 0x219c42b82050966 0x1a42be884f10b2 0x7f451283bd0a8a)) (q (w 0xc0198a9103ea 0xb4a01ec0250016 0x21fc43780530966 0x1a8c24c404190e2) (w 0x179c249873b180e 0x14e11c88c9010a 0x15c3d580db1471 0x31dc45d405582da))) (q (q (w 0x1a64097876700aa 0xb3c07b8b6705e2 0x13cc01e804100a6 0x8540fe883b0766) (w 0xef4185852506ae 0x2a440fd854500d2 0x99c0198a250afa 0x4c012800b0006)) (q (w 0x4c1128a908027 0x4e012800b0006 0x4c42783210265 0x3bc09b8bac804b) (w 0x91c250825b01da 0x271c4cf89df017e 0x100c0c686990d36 0xf60a4884e8067)))) (q (q (q (w 0xc41a384630f41 0x16ac3be8165062a 0x16440b383bb14f2 0x4dc1ae83750b1e) (w 0x277c12384a104b6 0x1a7c2e9823b133e 0xd8401986990d36 0x1f0c012803d031a)) (q (w 0x58405481a9195e 0x218443388570806 0xe4c3f2885b109e 0xc00985951076) (w 0x1e52012c2670016 0xac43e2403187d2 0xce43f886f143e 0x85410f848f0061))) (q (q (w 0xc647b815905e2 0x5943d584770f2d 0x6a4019803101ee 0x9411c80a902c2) (w 0xc00985951076 0x2c00d82670016 0x70a00dc0130006 0x1104322873501fe)) (q (w 0x8e41718273008a 0x1d40778142804b 0x99c016883b10de 0x9cc39a82390a1a) (w 0xc005884f13d6 0xac117402d8036 0x21840168013007a 0x5aa015c01b039a))))) (q (q (q (w 0x1140128293059e 0x12f42c981e2804b 0xffc3e482f1127e 0xb3c11c858716ca) (w 0x20ec23e809c8063 0x24fc20186990eae 0x1f5425e87210562 0x941b281610062)) (q (w 0xac11c8267009a 0x4c005850d005a 0x99200dc01b0006 0x301c54a81650312) (w 0x99c00d854b09f6 0x9c00180130016 0x23c4308878c8007 0x11ec2c886f28017))) (q (q (w 0x4e16784c30156 0x6e4388c43060d 0x213441e84b30579 0x20cc423883f0aa6) (w 0xa12012c003106a 0x6b40458269065e 0x2a40af81410826 0x33dc257402b85fe)) (q (w 0xac0d48c43002a 0x16d4012839505fe 0x22c0148316802b 0x160028007035a) (w 0x14c0430055 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123709487775768),(1,55),(2,113811735625863),(4,136903090692231),(5,69518547799101643774500923),(6,100617394725006),(7,98967590600851),(8,657604719695413264),(9,37783101327070709382864925),(10,1117024664420090063),(12,119309226369078),(13,74961887327287847540711488),(14,109962371203209),(15,616566985867966638719815344182),(16,114363102101639),(17,132506587676845),(18,131956832207030),(19,114),(20,1080977722304602262),(23,15436529803),(26,13892804747),(27,1035928528602734689),(28,104580053358464408241274971),(29,114860719424542764377309243),(31,136904701567183),(33,10537320587),(35,16107331696),(36,258938448252475029042836417497289408705436579908435974),(37,7895764966532841070609),(39,508967235394928657),(40,2535578526833910179499284564893722),(44,131956429406272),(45,2535585960216765017494091863875663),(46,698118419408969778),(48,7674777876552794341512),(49,15503646784),(50,67705159069679699609788472),(51,127008694264015),(54,136903627563161),(56,136354542321692),(57,563010433071145040),(59,6490824204561689913951847889461277),(60,1117024659453141020),(61,1187983),(63,85766202417179),(64,1171595),(65,74961887286768097089994849),(67,614090803299474886652055789624),(70,9597206544),(75,24832032869),(79,13960339654),(84,1695887),(87,1753174),(92,1121496924475826326),(94,596749967690269139898234003485),(98,127008090284239),(102,16174686353),(103,12282159242),(105,383799195169064951889952784413),(106,126457662529594),(107,116010826260627),(108,517282369375206677371253632727808938688518),(110,136351656902713),(114,1080977167716458589),(121,37783396492997435882692637),(122,118211795427475),(126,614090803558049098289323294785),(132,1499271),(135,118211393020039),(138,1843261),(141,7159938205905548295122350609023005),(144,1035941176207597622),(145,351604291002770914896758923290),(146,131956495745048),(147,15827824379233561034778),(148,67705601967180603825250328),(152,127005875159182),(154,136904701304985),(163,544996034561630288),(166,101167351873674),(167,500954136914040569834292112770858597670991),(168,569520428044771573778397487238),(170,1080990368567353455),(171,132503232118926),(180,1035945575864393792),(183,614090803336580025836999499830),(186,14021083914128755417152),(187,1035941174194331672),(189,91819019944070),(190,75260244452478384945504315),(191,1116993322700849286),(192,111225344864161881580380177),(198,175926223011896),(203,124523824041339880248713233),(209,128105185640590),(210,1121519464799690848),(211,132506587881677),(212,1278013),(213,7464540821924799542774677616730129),(215,1040432681274392710),(217,15503646855),(219,1360011),(222,16711606441),(224,75264487744117670493675658),(226,1085491219147604110),(227,8855446074959027961910),(229,309519770497352546085054423066),(230,131955220668474),(233,16174653606),(234,60479649841240),(238,1417387),(239,1400971),(242,123707272380432),(246,779977484994183502027458879547),(247,193520556802136),(248,4575283473772280610877),(249,118761349914710),(251,124806650757288),(255,1693419987324829752),(259,596749967690404270428587040827),(260,11879637135),(262,11812552870),(263,11812552846),(264,11812520078),(265,16174629009),(272,69521499733069779581132889),(275,819715609683492918),(276,4169401060404111015953),(279,60477502062640),(282,69521204589668203077492890),(288,1008892088773968022),(290,8486150854382591680561),(292,100616522113121),(294,9150666050928773619809),(295,500916249596007454154108567465929191399458),(296,1080977172481302582),(299,1117015867252736089),(300,16174940305),(303,8486434619096227233926),(312,3383406),(313,3440750),(314,1711436585663037500),(315,103367400792108542871592982),(317,7896134288640320413774),(318,8486511197880870289497),(319,193520556802128),(321,129361814882671981649944602),(326,1711436585662906428),(333,74961001370114668330877006),(334,1080987069696565344),(335,1441275036530638904),(339,1008923428546789520),(341,3506286),(348,60477502095416),(349,13577312605488242360368),(350,37783101322567111567482939),(352,1414163272303001626),(353,284754017687187867269845041178),(360,4169401058206027399182),(368,12765561280206010277917),(369,3539054),(370,1441220604597854264),(371,1441187618913476656),(372,1121528813870047413),(375,3473518),(377,3579082731499056414746),(379,2408728227775945879062373678455595340235251738),(380,1585320400987488281),(383,13892796566),(386,569490201246388973459361947727),(388,136904768684233),(393,14228750536),(397,846820507706404482013075267606),(399,11806479223652350386201),(409,72544035381774226003828795),(410,7600743172037384085561),(418,209463475404880),(421,74961665925842512922214550),(422,4169428079254035374094),(423,70428415458710186940809350),(424,15502671926),(426,9150670557824788332686),(434,131955220775023),(436,563010430923399216),(440,4243215057748501389391),(441,6715177853263347843126),(444,27716862011),(446,819741454247182390),(450,1441187618846318617),(451,2332729673507802052770283804803106),(452,7261672155512732973785459335241831),(458,13893034135),(461,1441220608355999797),(462,60479649808464),(463,60479649841232),(464,1035941171442753629),(466,495428948319420442),(469,1035941174462767132),(470,34760196396652087829258266),(472,131956831281242),(475,1121528812595183789),(482,34760196396652087829258262),(483,106394622638975222121504855),(491,1080987069696835665),(496,126457662529600),(498,1121528814205788361),(507,126457662529626),(510,12987624833859011608673),(518,72844274430691388099854392),(520,136903359135890),(521,113809252499590),(523,940939013525543597749016420376),(524,69822218266651494795665434),(528,927827292527902776),(530,75264192533107112520720444),(534,1080977166776803386),(536,1441187618846343197),(538,8486511163792654278743),(542,96722588789159846658711611),(544,60477502095408),(547,3288653839),(555,544997684231733304),(556,7600761199082425032792),(565,4058693559520279740445),(570,508967235394961425),(576,136905372655817),(579,62128917250127),(580,4612208486566060294173),(583,13624541326),(584,8892366588004559020166),(587,11806956639300933394492),(589,132503433461929),(595,8265105228602035347534),(597,563010433071054877),(599,9150593952645758320700),(604,13208413754460270542886),(611,968354193495605302),(616,614087780320752990882399748161),(617,127005875323022),(622,8302003222551797006486),(623,104576695600647841765367834),(625,14429905031),(626,1121514516997644435),(627,8302003220902328230038),(628,309521584070644011848629493851),(629,132506252378321),(630,1121523865665241272),(631,136904298930380),(635,136903762043084),(639,69518990529967711570370610),(644,98968060395688),(645,968387732626915470),(647,111225640025575109828288529),(656,127558852821175),(659,309521584070576447407985901627),(663,98967926169768),(668,15503646887),(669,41210611658959730244828730998794076218),(671,132503232209073),(675,127005875413142),(676,356561491731969616492093907023),(680,37783396492986990186684445),(681,1080990366620835894),(682,114860719424555409096990749),(683,1080992019110232232),(685,106394622638951579467350103),(697,11806461178467112427545),(699,132506722082989),(700,238048629981232),(717,132506654916777),(721,113811803005066),(724,127008022921399),(726,101167352119462),(730,131956832067723),(732,10335993995),(734,11812348043),(739,1049465169229775018),(747,127005875388566),(748,1121528814004461749),(751,132502292406414),(757,495431697098473501),(758,8523328107238746955801),(762,37783396492986989851140125),(793,8486466158039661658246),(800,3481969),(802,3547451),(803,14020088512500852293692),(811,8486470661086043586694),(818,9150404784419448447030),(842,9150548930945954291766),(849,3547457),(868,3514703),(876,3514711),(882,3514715),(884,1080944184179867760),(892,1116972981198831736),(893,1121523862846480534),(899,3449191),(900,3481959),(902,8855364996965891448886),(920,37783396492986988307562525),(922,3449203),(940,116010759012502),(941,1585329197751664657),(952,37783396492990289057349692),(1009,819735405792378934),(1016,927821796849270862),(1017,14020088509750865256508),(1019,1080957378722119729),(1022,1008886590141939808),(1025,8486150848334338334799),(1034,1116976274834145337),(1053,14362787926),(1066,1117015867252219962),(1115,126458200187019),(1153,131956832059503),(1155,1612349146718330915),(1160,9150621011627119288416),(1173,827009236169686802116526080079),(1179,126454374121496),(1183,3383611),(1188,113256207982670),(1193,1117019165250486383),(1209,118209782169742),(1213,132506722082992),(1214,118211527385238),(1226,2892097),(1227,37782510941179012280967216),(1228,3481935),(1231,3383643),(1234,131956831281216),(1235,777456570030584208179836887080),(1243,9597304910),(1244,118209782366265),(1261,9150404798711757217846),(1263,3416445),(1270,927827290380279867),(1271,824241204979908742),(1292,4169459592355456983057),(1293,1035913683047817277),(1301,972895731307700371),(1308,15033663581),(1341,8855486620552029077654),(1342,80273879416966),(1354,136904768684244),(1363,8486470663288824971398),(1371,136904768422068),(1376,136351858401432),(1380,136903694032953),(1397,1085494518957400233),(1406,127007620407462),(1416,114363102503054),(1432,12765664862997775466522),(1433,118761685926023),(1435,1121530462130856089),(1447,136904768684089),(1458,927827290380263451),(1460,114852565094406981922807837),(1470,100949106403997718168084494),(1488,33853944681719847509622818),(1508,1008859097451700283),(1513,1121515068766748853),(1527,824243403734728790),(1535,100616455241874),(1537,614085967264501865862002835606),(1548,136903627759817),(1552,1103483076057677966),(1553,118211594363033),(1578,1117015863091470423),(1585,108202919607636519172038694),(1606,13577312602188029632529),(1634,927827291655610446),(1637,963853891463290969),(1641,963853889651286074),(1648,1035913683047768091),(1649,1035951073422860384),(1650,126457662636143),(1658,131956831281210),(1660,1414224295265525810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2395259 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20ec42685271079 0x20fc4258019018a 0xae1c980031066 0xac016c3950261) (w 0x5601380150152 0xa240ee87f7045d 0x1bec55b800d001e 0x155c0048a7d020e)) (q (w 0x5c2018c5b51832 0x168c15982ad001a 0x941ca80290b6a 0x6ba006c0150152) (w 0x8440ef852f055a 0x9629c81bd09a6 0x1f042f6815d0f3d 0x12cc0be8013070e))) (q (q (w 0x14341c9883d109a 0x20cc423883f0fc2 0xfc0578003106a 0x92009c00d002a) (w 0x3405480130012 0x72a006c027002a 0x9c41e884d0272 0x154c0b087c1059a)) (q (w 0x3400188351066 0xd3c5a7822e8027 0x123c2b584ef042a 0x33d4018863306ce) (w 0x340de8109109e 0x205402740158026 0x213c4308cf50efa 0xc60ba800c8053)))) (q (q (q (w 0x403c85730aa9 0x1eac2b987cc8003 0x18cc1ae8b31118e 0x1d5c0188001015e) (w 0x9c435186450dca 0x58408482e30556 0x59c01482ff025e 0x2a4006839502ca)) (q (w 0xf7458840018026 0x15e4373403189ba 0xd740238b31048a 0x2bc45b86330826) (w 0xec419981550062 0x4240148001134a 0x59c054816502c2 0xe5417f812f001a))) (q (q (w 0x1d5c0ba40018026 0x9c422086450dca 0xc600682e30556 0x26941d881270505) (w 0xd7424782150062 0x6a40e080af0c66 0x42400080150b6a 0x4bc00680a902c2)) (q (w 0x9c009839505fe 0x100c09c82f68003 0x9c00c883d109a 0x20d40008067015e) (w 0x340b087c11066 0x2a4016400d8006 0x600680010027 0x276c4cf803905fd))))) (q (q (q (q (w 0x191c3b8883b0eae 0x641c9884b0a4e 0xc41a8833059e 0x17640d1400d8966) (w 0x4259800d084a 0x20cc16780190152 0x97a006c003106a 0x5840e280210ad6)) (q (w 0x8c006883f07ce 0x2a4013884d107a 0x9a006c0010006 0x20cc41a8001003e) (w 0x81a00ac00d0006 0x3141f381650d2a 0x9c42680190056 0x400680151096))) (q (q (w 0x360018833106a 0x120427b8bd30625 0x13dc5158312802b 0x10bc18940218902) (w 0xd3c1f285fb0c02 0x54319856b0ac2 0x69c0048157055a 0x3341f580608013)) (q (w 0x74560817100d6 0x31c07a8141050e 0xc4c17f85a30826 0x2a41ca850b064a) (w 0xe5417f8035021e 0x215c29d8866802b 0x1f6200ec86510b2 0x238c40688c70236)))) (q (q (q (w 0x8e01b812304fe 0x235c45d85510f9d 0xef405e402b91aa 0x8c47e88c70fb2) (w 0x28e400d802b006e 0x18cc0a0835d0352 0x4bc05480010826 0x2bc1ca82ff006a)) (q (w 0x141c9800d003a 0x300a002c00d072a 0xc94064830d1846 0x142c26380150b46) (w 0x40018005021e 0xe5417f80350152 0x139c0a84005801a 0x4240e2809f06ce))) (q (q (w 0xe5417f800507ce 0x16054800d0002 0x2a400281bd0011 0x6013800d0002) (w 0x600080130019 0x58c3cf400580b2 0x71c0cb84710ef6 0x211c128884b04e2)) (q (w 0x2600280010006 0x114c18a82d101f9 0x1bc2268451008e 0x14e4098875917fe) (w 0x36000824d021a 0xf5c22b81630669 0x3f414d845d113e 0x340578001114a)))))) (q (q (q (q (q (w 0x1102009c0050012 0x87c0c0836903e2 0x115422d81630f26 0x121c0a3825710aa) (w 0x1c942ad80130792 0x2bc00082710dd6 0x4e0028009001a 0x4c481858701f9)) (q (w 0x4e00480050002 0xf5c15281630f69 0x6cc4818147010e 0x11c12481b70dd2) (w 0x34057801311ea 0x2600280010012 0x1c3400183731099 0x36000800304a2))) (q (q (w 0x114c22783090671 0x29ec0868001073a 0x4342718009037a 0x265c4db4013801a) (w 0xb4410a8853114e 0x7742298315041a 0x1bc284844d08a2 0x942eb85470eb2)) (q (w 0x1400080130a72 0x4342718009037a 0x34c3e44013801a 0x229c03d815f12e6) (w 0xf241eb87ef1136 0x3400280010026 0x23414482288027 0x161c01285a901ca)))) (q (q (q (w 0x427180131206 0x4e004800d000a 0x5613d815d1989 0x1eec02581630f29) (w 0x57421a401b91e2 0x1cc255814f0fa6 0xe7c17c80150036 0x9c439286eb073a)) (q (w 0x331200ac2ab0d92 0xf5c45382bd02be 0x7600083c9085a 0x4d4665843d19a5) (w 0x1a6400e839d002a 0x56057800104e2 0x23424b89950eb5 0x4d401282cf094e))) (q (q (w 0x240c2c383650366 0x40098015039a 0x260068009000a 0x4345ff85390cad) (w 0x83a009c00109c6 0x534040801583be 0xb9400ec2150512 0x1a6402388f706d2)) (q (w 0x14481802386f2 0x34004800110c2 0x6cc0db86e8800b 0x11c0028539004b) (w 0x233a002c00d0012 0xc41f80010712 0xa2403d80648013 0x1c1c00485a90262))))) (q (q (q (q (w 0x4c0d288d504e6 0x21c4001883f021a 0x1eb415281fe8013 0x24443c4816318aa) (w 0x125a006c8d50356 0xc41f800d1792 0x1a6444c887110b2 0x2bc13887450e4a)) (q (w 0x414e88d10012 0x16f40a64009800a 0x85410f82890f12 0x69446b836905ca) (w 0xa7413886990012 0x20fc42c887111a2 0x160008003000a 0x20d4419816f1071))) (q (q (w 0x2600080050006 0xda4220824f045d 0xaec223851e801b 0xf341a687250e12) (w 0x5a41bc82ef0a6a 0x21ac43b887d0efe 0xae0578001109e 0x443b838910f9)) (q (w 0x10c410f8774805b 0x594014802d045e 0x195c06b81610512 0x138c0868aa702ce) (w 0xbbc3848009000a 0x448182e30d46 0xae0b3802a8053 0x214c42f850f0ef9)))) (q (q (q (w 0x32016c00110ca 0x1c2429a89070c82 0x2c4008400d85de 0x5c0ce8049036e) (w 0xc7413b83710972 0x3410f87830f0e 0x1b9436c89990212 0x1c2429a89070556)) (q (w 0x1c2006c00105de 0x343c9821f0bd6 0x24dc50d400d82ce 0x87c1178441054a) (w 0xb400688ef0f1a 0xac177864102ce 0x1cd401480af012e 0x4481800504e6))) (q (q (w 0x1194092400d8012 0x230c00980af06e2 0x11c45088eb11ea 0x40028009001a) (w 0x110410f81e48013 0x584006c7c1059a 0x4600188351066 0x2a5200bc1670009)) (q (w 0x4c0868a2b14f6 0x8ba014c1bd08fa 0x87c64684531592 0x214c42b877d06e2) (w 0x9c43928001109e 0x1e0c4f684748057 0xb3403b402d8002 0x17ea018c7870eea))))))) (q (q (q (q (q (q (w 0x1bc29982891842 0x87c1a68c8d045e 0x9c439286990062 0x1e1a018c02b005a) (w 0x38413b87cd1432 0xec0b0802d0062 0x5c01480af0056 0x191436c86e50022)) (q (w 0x9c417182ab0eae 0x1400480011206 0x21dc0b3800a8013 0x240c002800910be) (w 0x8c43040098002 0xc004884710f2 0x2601380011206 0x211c0b082510019))) (q (q (w 0x400188351066 0x45424b400b800a 0x18c00282710d32 0x1062006c0090016) (w 0x1fc44f68b650206 0x161c08481b702c2 0x14000800d039a 0x2400580630a72)) (q (w 0x140238024800b 0x16004800b0a72 0x2600080030241 0x44298c6310bd) (w 0x364bd84ec8017 0xd42008c1d303ed 0x6f400840178006 0x4629082e90a72)))) (q (q (q (w 0x14001801f1065 0x142a58011002e 0x1e7c238840c8023 0x20fc425800901ba) (w 0x338a00fc0050006 0xd52011c3e109a2 0x1ec06680050ac6 0x33400f80050426)) (q (w 0x213200fc00502c6 0x212c004883d09d2 0x16340018841107e 0x2e8413a4025800a) (w 0x17341cd82a3042e 0x1e2417380f3098a 0x23543e788d7053e 0xf1c42c87fb10e2))) (q (q (w 0x9c434c86eb0eae 0x6a4002858d0002 0x12bc04180ae8053 0x8c0d480010052) (w 0x407c815d1472 0xc7c3d64023804a 0x216443888d511ae 0x434c86eb07fa)) (q (w 0x338c1d084d0804b 0x8c012827107c2 0x200a00fc01f0002 0x4e409140238a92) (w 0x1f0423882cd096a 0x20fc425883d0f3e 0x57c2ef85391066 0x14001807b02c6))))) (q (q (q (q (w 0xd143f94025802e 0x213433282cf0966 0x20e43bd883d0796 0x40018833107e) (w 0x2bf41a583368053 0x2bac2af85bb054e 0x126c2cd854d055e 0x175c3ac800f0a7e)) (q (w 0x6bc0bf81030a8e 0x1400081d3036e 0x9401485390366 0xf8200fc01f002e) (w 0x7a00bc001002e 0x2da443f402582c2 0xa6427886f0f8a 0xa940b284171029))) (q (q (w 0xb8c32281a90572 0xaac37280250052 0x7e00f82710eae 0x1d5c32286e50aa9) (w 0x9c417182ab0fb2 0x37200fc01f004a 0x12241fd840303e6 0x213433284bd0bea)) (q (w 0x20cc00c883d0f82 0x2ba014c0170006 0x122411984031372 0x173425e87310bea) (w 0x3541fb83ab19ca 0xa24244402b8002 0x219c0d785cd097a 0x5c42b87c3036e)))) (q (q (q (w 0x126a016c5390366 0x3c119893f19f2 0x6342a385d70d32 0x6bc0bf82890206) (w 0x6cc0e981b70352 0x5c015802d0a72 0x1400f80250052 0x6dc08186f88053)) (q (w 0x4e408485390832 0x212c4a988c7059a 0x9401487d910ca 0x7c0008003002e) (w 0x41401787e2803f 0x1e7c17c80af1256 0x57c3bd83cb02ba 0x64000883906fa))) (q (q (w 0xc41983790dd6 0x89a012c2ef1332 0x2bc59984110512 0x57c3bd83cb05f2) (w 0x94003815d0f3e 0x20e400c83790dd6 0xc41a8833107e 0x1eca003c0110002)) (q (w 0x963d3877316fa 0xfd422785f712f5 0x8241db849112fa 0x102c3ac800f17de) (w 0x2a9c272814101ae 0x10dc08680130086 0x4240de80110002 0x7c0028161000e)))))) (q (q (q (q (q (w 0x8c4a4402982be 0x9422f82f903aa 0x6940a0815b00de 0x57c00080cf13de) (w 0x2bc003810902ba 0xbbc4cc82710dd6 0xa400f81610022 0x1eac13b87b2800f)) (q (w 0x1b6418d40238f4e 0x9dc45d40258556 0x94253827d08be 0x1c02180e10046) (w 0xa405782ab0db2 0x584008800102ba 0x17dc2bb4007803e 0x8411a80d7001e))) (q (q (w 0x120455384e50282 0x40de810d0026 0x4400380090212 0x362010c01f000a) (w 0x4f407486a313be 0x1bb43f7889b016a 0x16c17983c50dee 0x2bc110840303de)) (q (w 0x57416781770042 0x3541d08ce507ee 0x440038ce3002e 0x1e00f81610002) (w 0x171c0eb846b1079 0xae410a82890c02 0x4416680090882 0x20d441980190f82)))) (q (q (q (w 0x7b416040038006 0x28e44538b65112e 0x214c44c886b13da 0xa3400d40098002) (w 0x2cdc2e58a390352 0x9c43ab845908a6 0x240b181130002 0x1b407c80b90466)) (q (w 0x1c0018165026a 0x162427f4019803e 0x8cc004858d0032 0x59409a80f90172) (w 0x7c0038003000a 0xb3402e85b88013 0x21643e78ce30ffa 0x8cc0048871034a))) (q (q (w 0x3e40b281350172 0x1c00181090002 0x3241204009803e 0x40868013154e) (w 0xeb444b40198212 0x214c2538a3916ca 0x136400c80af0002 0xef412c401b8006)) (q (w 0x4a422f82f908b2 0x1bac26c80050002 0x23c2010c0af04e2 0x841108589060a) (w 0x136400c80af0036 0x7c00380030002 0x85400a40198012 0x1ff416680810882))))) (q (q (q (q (w 0x69442c87cf19c6 0xc084800110e2 0x5600c801f000e 0x28ac00784eb076d) (w 0x14009847d09ca 0x7c0038003037a 0x225c25e828c801f 0x14744d385bf114e)) (q (w 0x16b4006819d0a66 0x110414482a1042a 0x27b43d38421070a 0x226c435889f0f92) (w 0x1c001800110a6 0x1d5c34c8009000a 0x1c24171864504e2 0x2600a801f05de))) (q (q (w 0x21bc03f84df10fd 0x3382009c84f0f8a 0x8cc00583a518c6 0x34140819d0a66) (w 0xae410a82890b5a 0xc0d480130882 0x1c240578005000e 0x7c15586e505de)) (q (w 0x260048015001e 0x4c220801d0571 0xaac37280af0352 0x240818015001e) (w 0x2600f80070006 0x83c081808102f5 0x1b9410a8283041a 0xb0c17081d700a2)))) (q (w 0xfdc20184bd0272 0xeac06a82cd19ca 0x16340008009002e 0x1c0018109000a) (w 0x5400780af003e 0x13801f0022 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h59 h61 h79 h80 h95 h96 h97 h111 h117 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2395259 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4005,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1120 82),Z2074,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4079,(R u79 Z340 79),(R u79 Z340 79)⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3572⟩,⟨Z548,(R u34 Z1719 34),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1924 34),Z2795,Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4024 u23 23) u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1205 u23 23),(R u34 Z2132 34),(R u63 Z3267 63)⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,Z1411,(R Z2297 u61 61),Z3618⟩,⟨Z589,Z1765,(R Z2620 u59 59),Z3820⟩,⟨(R Z938 u23 23),Z1979,Z2880,(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,Z1259,(R Z2196 u59 59),Z3335⟩,⟨⟨(R u65 Z443 65),(R Z4127 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1470 u61 61),Z2343,Z3680⟩,⟨(R u79 Z645 79),(R u34 Z1803 34),Z2665,Z3849⟩,⟨(R u18 Z974 18),Z2014,Z2922,Z3944⟩⟩,⟨⟨⟨Z244,(R Z4061 u93 93),Z244,Z244⟩,(R u82 Z1325 82),Z2231,Z3488⟩,⟨⟨Z512,(R Z4148 u121 121),Z512,Z512⟩,Z1520,(R Z2458 u16 16),Z3737⟩,⟨(R u80 (R u79 Z807 79) 80),Z1867,(R u125 (R u117 Z2734 117) 125),Z3878⟩,⟨(R Z1070 u93 93),Z2041,Z3007,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1161,Z2086,(R Z3199 u61 61)⟩,⟨⟨(R u79 Z344 79),Z4088,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1394,Z2262,Z3579⟩,⟨(R u79 Z555 79),(R u98 Z1736 98),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),(R u63 Z2823 63),Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4028 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1215,(R u98 Z2151 98),(R u63 Z3271 63)⟩,⟨⟨(R u80 Z396 80),(R Z4114 u109 109),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1418,(R Z2301 u61 61),Z3633⟩,⟨(R u80 Z609 80),Z1779,Z2636,Z3829⟩,⟨Z950,Z1984,Z2885,Z3929⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4047 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1288,(R (R Z2217 u111 111) u123 123),Z3395⟩,⟨⟨(R u65 Z450 65),(R (R Z4132 u109 109) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1501,Z2370,Z3686⟩,⟨Z678,(R u98 Z1826 98),Z2673,Z3860⟩,⟨(R u82 Z998 82),Z2019,(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4065 u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1342,Z2236,Z3495⟩,⟨⟨Z521,(R Z4152 u126 126),Z521,Z521⟩,(R u63 Z1566 63),Z2472,Z3756⟩,⟨(R u80 Z814 80),Z1882,(R u125 (R u117 Z2744 117) 125),Z3882⟩,⟨(R u18 Z1083 18),Z2046,Z3087,(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4015 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u63 Z3235 63)⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,Z1399,Z2268,Z3595⟩,⟨Z562,(R u98 Z1742 98),Z2598,Z3794⟩,⟨(R u82 Z907 82),Z1955,Z2862,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z148,(R (R Z4033 u23 23) u126 126),Z148,Z148⟩,(R Z1234 u96 96),(R u98 Z2160 98),Z3317⟩,⟨⟨Z406,Z4118,Z406,Z406⟩,Z1429,Z2331,Z3641⟩,⟨Z624,Z1791,(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨Z962,Z1997,(R (R Z2906 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4051 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1302 18),(R (R Z2222 u111 111) u123 123),Z3417⟩,⟨⟨Z471,Z4137,Z471,Z471⟩,Z1506,(R u63 Z2390 63),Z3716⟩,⟨(R u80 Z701 80),(R u98 Z1836 98),Z2682,Z3864⟩,⟨(R u82 Z1009 82),Z2026,Z2969,Z3954⟩⟩,⟨⟨⟨Z304,(R Z4070 u96 96),Z304,Z304⟩,(R Z1366 u59 59),Z2242,Z3506⟩,⟨⟨(R u79 Z539 79),(R Z4157 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1629 u16 16),(R (R Z2482 u111 111) u128 128),Z3761⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1906 34),Z2767,Z3886⟩,⟨(R u18 Z1094 18),Z2054,(R Z3094 u59 59),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4019 u23 23) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R u34 Z2122 34),(R u63 Z3246 63)⟩,⟨⟨(R Z377 u16 16),Z4105,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1404,Z2277,Z3614⟩,⟨Z574,Z1752,Z2613,Z3813⟩,⟨(R u82 Z914 82),Z1964,Z2869,Z3920⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4038,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1248,Z2174,Z3325⟩,⟨⟨(R u1 Z423 1),(R Z4123 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1441 u96 96),Z2336,Z3661⟩,⟨Z628,(R Z1795 u97 97),Z2654,Z3840⟩,⟨Z967,(R (R Z2009 u111 111) u119 119),(R (R Z2910 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4056 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1311,Z2227,Z3446⟩,⟨⟨Z491,Z4142,Z491,Z491⟩,Z1513,Z2435,Z3722⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1841 98),Z2697,Z3874⟩,⟨(R (R Z1046 u23 23) u53 53),Z2031,Z2978,Z3959⟩⟩,⟨⟨⟨Z333,(R Z4075 u96 96),Z333,Z333⟩,Z1375,Z2253,Z3546⟩,⟨⟨(R u79 Z544 79),(R Z4165 u121 121),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2538 u97 97) u121 121),Z3765⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R Z2778 u53 53),(R Z3900 u23 23)⟩,⟨(R u82 Z1109 82),Z2063,(R (R Z3118 u123 123) u128 128),(R Z3998 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4006,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,Z2076,Z3194⟩,⟨⟨(R u79 Z341 79),Z4081,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1391 u123 123),Z2258,Z3574⟩,⟨(R u79 Z550 79),(R u34 Z1723 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),(R Z2805 u126 126),Z3906⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4025 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,(R u34 Z2134 34),(R u63 Z3268 63)⟩,⟨⟨(R u80 Z387 80),(R Z4111 u121 121),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1412,Z2298,Z3619⟩,⟨(R Z590 u16 16),Z1769,Z2623,Z3823⟩,⟨(R Z940 u23 23),Z1980,Z2881,(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4043,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1264,Z2198,Z3337⟩,⟨⟨(R u65 Z446 65),(R Z4129 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1471 u61 61),Z2345,Z3682⟩,⟨(R u79 Z646 79),(R u34 Z1810 34),Z2667,Z3854⟩,⟨(R u18 Z981 18),Z2015,(R (R Z2933 u59 59) u61 61),(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z249,(R (R Z4062 u93 93) u121 121),Z249,Z249⟩,(R u82 Z1329 82),Z2232,Z3489⟩,⟨⟨Z515,Z4149,Z515,Z515⟩,Z1525,(R Z2459 u16 16),Z3738⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1875 u53 53),(R u125 (R u117 Z2735 117) 125),Z3879⟩,⟨Z1076,Z2042,(R (R Z3016 u121 121) u126 126),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4012 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2094,(R Z3200 u61 61)⟩,⟨⟨Z345,Z4091,Z345,Z345⟩,Z1395,Z2265,Z3582⟩,⟨(R u79 Z556 79),(R u98 Z1737 98),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),(R (R Z2829 u23 23) u53 53),Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4030 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R u98 Z2152 98),(R u63 Z3272 63)⟩,⟨⟨Z398,Z4115,Z398,Z398⟩,Z1423,(R Z2302 u61 61),Z3635⟩,⟨(R u80 Z610 80),Z1780,(R (R Z2641 u119 119) u123 123),Z3830⟩,⟨Z952,Z1985,Z2897,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1290 18),(R Z2218 u111 111),Z3399⟩,⟨⟨(R u65 Z452 65),Z4133,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1502,(R (R Z2380 u109 109) u126 126),Z3688⟩,⟨Z690,(R u98 Z1827 98),Z2678,Z3861⟩,⟨(R u82 Z999 82),Z2020,Z2965,Z3950⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4067 u96 96),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1355,Z2239,Z3496⟩,⟨⟨Z522,Z4154,Z522,Z522⟩,Z1607,(R u80 Z2474 80),Z3758⟩,⟨(R u80 Z816 80),(R u117 Z1894 117),(R u125 (R u117 Z2746 117) 125),Z3883⟩,⟨(R u18 Z1087 18),Z2047,Z3091,(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4016 u126 126),Z88,Z88⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u63 Z3236 63)⟩,⟨⟨Z369,(R Z4101 u126 126),Z369,Z369⟩,Z1400,Z2269,Z3596⟩,⟨Z565,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2600,Z3799⟩,⟨(R u82 Z909 82),Z1958,Z2863,Z3916⟩⟩,⟨⟨⟨Z158,(R Z4034 u93 93),Z158,Z158⟩,Z1235,(R u98 Z2163 98),Z3318⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1430,Z2332,Z3642⟩,⟨Z625,Z1792,Z2647,Z3835⟩,⟨Z963,(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4053 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1303 18),Z2223,Z3437⟩,⟨⟨(R Z483 u2 2),(R Z4138 u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1507,(R u63 Z2394 63),Z3718⟩,⟨Z722,(R u98 Z1837 98),Z2690,Z3866⟩,⟨(R u82 Z1010 82),Z2028,Z2971,Z3955⟩⟩,⟨⟨⟨Z307,(R Z4071 u96 96),Z307,Z307⟩,(R Z1367 u59 59),Z2243,Z3521⟩,⟨⟨Z541,(R Z4162 u121 121),Z541,Z541⟩,(R Z1630 u16 16),Z2488,Z3762⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z2768,Z3895⟩,⟨(R u18 Z1095 18),Z2057,(R Z3096 u59 59),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4020 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1199,(R u34 Z2125 34),(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨⟨(R Z378 u16 16),Z4106,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1406,Z2281,Z3615⟩,⟨Z581,Z1754,(R Z2615 u59 59),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1970,Z2871,Z3921⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4039,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1251,(R Z2191 u59 59),Z3327⟩,⟨⟨(R u1 Z424 1),(R Z4124 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1446 u96 96),Z2337,Z3663⟩,⟨Z637,(R Z1796 u97 97),Z2655,Z3841⟩,⟨Z969,(R (R Z2010 u111 111) u119 119),(R Z2911 u128 128),(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4057 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),Z2228,Z3452⟩,⟨⟨Z498,Z4145,Z498,Z498⟩,Z1515,Z2446,Z3724⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1850,Z2699,Z3875⟩,⟨Z1052,Z2034,Z2984,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z4076 u96 96) u121 121),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1381,Z2254,Z3553⟩,⟨⟨(R u79 Z545 79),(R (R Z4166 u121 121) u126 126),(R u79 Z545 79),(R u79 Z545 79)⟩,(R u34 (R u1 Z1666 1) 34),Z2541,Z3767⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),(R u117 Z2782 117),Z3901⟩,⟨(R u82 Z1113 82),Z2064,(R (R Z3119 u123 123) u128 128),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4009,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,Z2077,Z3196⟩,⟨⟨Z342,(R Z4083 u109 109),Z342,Z342⟩,(R (R Z1392 u95 95) u123 123),Z2259,Z3575⟩,⟨(R u79 Z551 79),(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R u18 Z894 18),(R u98 Z1936 98),(R u63 Z2811 63),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4026 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,(R u98 Z2145 98),(R u63 Z3269 63)⟩,⟨⟨(R u80 Z393 80),Z4112,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1413,(R Z2299 u61 61),Z3620⟩,⟨(R u80 Z597 80),Z1777,Z2624,Z3826⟩,⟨Z948,Z1982,Z2883,Z3926⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1282 u93 93),Z2205,Z3339⟩,⟨⟨(R u65 Z447 65),(R (R Z4130 u109 109) u121 121),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1473 u61 61),Z2349,Z3683⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 Z1813 34),Z2670,Z3858⟩,⟨(R u18 Z985 18),Z2016,(R (R Z2934 u59 59) u61 61),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z261,(R Z4063 u93 93),Z261,Z261⟩,(R u82 Z1332 82),Z2233,Z3491⟩,⟨⟨Z516,Z4150,Z516,Z516⟩,(R u63 Z1557 63),(R Z2460 u16 16),Z3739⟩,⟨(R u80 (R u79 Z810 79) 80),(R Z1877 u53 53),(R u117 Z2736 117),Z3880⟩,⟨(R u18 Z1077 18),Z2043,Z3071,(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4013,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),(R Z3201 u61 61)⟩,⟨⟨(R u79 Z346 79),Z4095,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1397,Z2266,Z3589⟩,⟨(R u79 Z557 79),(R u98 Z1739 98),Z2594,Z3792⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z2859,Z3912⟩⟩,⟨⟨⟨Z139,(R (R Z4031 u23 23) u121 121),Z139,Z139⟩,Z1224,(R u98 Z2154 98),(R u63 Z3273 63)⟩,⟨⟨(R u80 Z399 80),Z4116,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1424,Z2329,Z3637⟩,⟨Z615,Z1789,(R (R Z2642 u119 119) u123 123),Z3831⟩,⟨Z960,Z1988,Z2901,Z3931⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4049 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1293 18),(R (R Z2219 u111 111) u123 123),Z3412⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1503,(R u63 Z2385 63),Z3690⟩,⟨(R Z694 u16 16),(R u98 Z1828 98),Z2680,Z3862⟩,⟨(R u82 Z1000 82),Z2021,Z2966,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4068 u96 96),(R Z299 u66 66),(R Z299 u66 66)⟩,(R Z1363 u59 59),Z2240,Z3498⟩,⟨⟨Z528,(R Z4155 u121 121),Z528,Z528⟩,Z1617,(R u80 Z2476 80),Z3759⟩,⟨(R u80 Z818 80),(R (R Z1900 u97 97) u109 109),(R (R u117 Z2749 117) u119 119),Z3884⟩,⟨(R u18 Z1088 18),Z2051,(R Z3092 u59 59),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,Z2117,(R u63 Z3244 63)⟩,⟨⟨Z372,Z4103,Z372,Z372⟩,Z1401,Z2271,Z3602⟩,⟨Z569,Z1746,Z2601,Z3800⟩,⟨(R u82 Z910 82),Z1959,Z2865,(R Z3917 u126 126)⟩⟩,⟨⟨⟨Z159,(R Z4035 u96 96),Z159,Z159⟩,Z1236,Z2166,Z3321⟩,⟨⟨(R u1 Z417 1),(R Z4121 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1436,Z2333,Z3651⟩,⟨Z626,(R Z1793 u97 97),Z2652,Z3837⟩,⟨Z964,(R Z2006 u111 111),(R Z2908 u119 119),Z3936⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4054 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),Z2224,Z3439⟩,⟨⟨(R Z484 u2 2),Z4139,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1509,(R u63 Z2396 63),Z3719⟩,⟨(R u80 (R u79 Z751 79) 80),(R u98 Z1838 98),Z2691,Z3868⟩,⟨(R u82 Z1011 82),Z2029,Z2972,Z3957⟩⟩,⟨⟨⟨Z329,(R Z4072 u96 96),Z329,Z329⟩,Z1369,Z2250,Z3524⟩,⟨⟨Z542,Z4163,Z542,Z542⟩,(R Z1631 u16 16),(R Z2511 u53 53),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2773,Z3896⟩,⟨(R u82 Z1103 82),Z2059,Z3112,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4022 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R u34 Z2128 34),(R u63 Z3265 63)⟩,⟨⟨(R Z379 u16 16),Z4107,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1407,Z2283,Z3616⟩,⟨(R Z587 u16 16),Z1763,(R Z2616 u59 59),Z3817⟩,⟨Z917,Z1974,Z2875,(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4040 u109 109),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1254,(R Z2193 u59 59),Z3328⟩,⟨⟨(R u65 Z437 65),(R Z4125 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1453,Z2339,Z3665⟩,⟨Z638,(R u34 Z1800 34),Z2656,Z3847⟩,⟨Z970,Z2011,Z2920,Z3942⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4058 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1322 82),Z2229,Z3456⟩,⟨⟨(R Z506 u66 66),Z4146,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1516,Z2456,Z3733⟩,⟨(R u80 (R u79 Z804 79) 80),Z1852,(R u125 (R u117 Z2731 117) 125),Z3876⟩,⟨(R u117 Z1053 117),Z2039,Z2989,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z4077 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1388 u95 95),Z2255,Z3560⟩,⟨⟨Z546,(R Z4167 u126 126),Z546,Z546⟩,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3769⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),(R u117 Z2783 117),(R Z3902 u93 93)⟩,⟨(R u82 Z1114 82),Z2065,(R (R Z3120 u123 123) u128 128),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2083,(R Z3198 u61 61)⟩,⟨⟨(R u79 Z343 79),Z4085,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1393 u95 95) u123 123),Z2261,Z3578⟩,⟨Z554,(R u98 Z1735 98),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u63 Z2814 63),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4027 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1214,(R u98 Z2148 98),(R u63 Z3270 63)⟩,⟨⟨(R u80 Z394 80),(R Z4113 u126 126),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1414,(R Z2300 u61 61),Z3632⟩,⟨(R u80 Z608 80),Z1778,Z2630,Z3828⟩,⟨Z949,Z1983,Z2884,Z3928⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4046,(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1286 u93 93) u121 121),Z2211,Z3341⟩,⟨⟨(R u65 Z449 65),(R Z4131 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,Z2368,Z3684⟩,⟨Z671,Z1824,Z2671,Z3859⟩,⟨(R u82 Z997 82),Z2018,(R (R Z2935 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z262,(R (R Z4064 u93 93) u126 126),Z262,Z262⟩,Z1341,Z2235,Z3493⟩,⟨⟨Z520,(R Z4151 u126 126),Z520,Z520⟩,(R u63 Z1560 63),(R Z2461 u16 16),Z3741⟩,⟨(R u80 (R u79 Z812 79) 80),(R u117 Z1881 117),(R u125 (R u117 Z2743 117) 125),Z3881⟩,⟨(R u18 Z1082 18),Z2045,Z3085,(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),(R u63 Z3234 63)⟩,⟨⟨Z349,(R Z4097 u121 121),Z349,Z349⟩,Z1398,Z2267,Z3591⟩,⟨Z558,(R u98 Z1740 98),Z2595,Z3793⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z2860,Z3914⟩⟩,⟨⟨⟨Z146,(R Z4032 u23 23),Z146,Z146⟩,(R Z1229 u96 96),(R u98 Z2157 98),(R u63 Z3274 63)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,Z1428,Z2330,Z3639⟩,⟨Z618,Z1790,(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨Z961,Z1991,Z2904,Z3932⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4050 u93 93) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1299 18),(R (R Z2221 u111 111) u123 123),Z3415⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,Z1504,(R u63 Z2388 63),Z3697⟩,⟨(R Z695 u16 16),(R u98 Z1829 98),Z2681,Z3863⟩,⟨(R u82 Z1007 82),Z2025,Z2968,Z3952⟩⟩,⟨⟨⟨Z300,(R (R Z4069 u96 96) u109 109),Z300,Z300⟩,(R Z1364 u59 59),Z2241,Z3505⟩,⟨⟨Z532,Z4156,Z532,Z532⟩,Z1628,(R u80 Z2479 80),Z3760⟩,⟨(R u80 Z821 80),Z1905,Z2753,Z3885⟩,⟨(R u18 Z1089 18),Z2053,(R Z3093 u59 59),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z4018 u23 23) u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R u34 Z2119 34),(R u63 Z3245 63)⟩,⟨⟨(R Z375 u16 16),(R Z4104 u109 109),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1403,Z2275,Z3613⟩,⟨Z573,Z1751,Z2606,Z3810⟩,⟨(R u82 Z912 82),Z1961,Z2866,Z3918⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,Z1242,Z2170,Z3323⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1440,Z2335,Z3656⟩,⟨Z627,(R Z1794 u97 97),Z2653,Z3839⟩,⟨Z966,(R (R Z2008 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4055 u93 93) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1308 18),Z2226,Z3445⟩,⟨⟨Z486,(R Z4140 u126 126),Z486,Z486⟩,Z1510,(R u63 Z2399 63),Z3721⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1839 98),Z2696,Z3873⟩,⟨Z1023,Z2030,Z2977,(R Z3958 u121 121)⟩⟩,⟨⟨⟨Z330,(R Z4073 u96 96),Z330,Z330⟩,Z1370,Z2252,Z3525⟩,⟨⟨(R u79 Z543 79),(R Z4164 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1632 u16 16),(R Z2513 u53 53),Z3764⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1912 34),(R Z2776 u53 53),Z3899⟩,⟨(R u82 Z1108 82),Z2060,Z3117,(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4023 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,(R u34 Z2131 34),(R u63 Z3266 63)⟩,⟨⟨(R u80 Z384 80),Z4108,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1410,Z2294,Z3617⟩,⟨(R Z588 u16 16),Z1764,(R Z2619 u59 59),Z3818⟩,⟨Z926,Z1977,Z2878,Z3923⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4041,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1256,(R Z2195 u59 59),Z3333⟩,⟨⟨(R u65 Z440 65),(R Z4126 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1469 u61 61),Z2341,Z3670⟩,⟨(R Z639 u15 15),(R u34 Z1801 34),Z2664,Z3848⟩,⟨(R u18 Z971 18),Z2013,Z2921,(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4059 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2230,Z3458⟩,⟨⟨(R Z510 u66 66),(R Z4147 u121 121),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1519,(R Z2457 u16 16),Z3735⟩,⟨(R u80 (R u79 Z805 79) 80),Z1854,(R u117 Z2733 117),Z3877⟩,⟨(R u117 Z1065 117),Z2040,Z2991,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z336,(R (R Z4078 u96 96) u126 126),Z336,Z336⟩,(R (R Z1389 u95 95) u123 123),Z2256,Z3564⟩,⟨Z547,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),(R u117 Z2789 117),(R Z3903 u96 96)⟩,⟨(R u82 Z1115 82),Z2070,(R Z3121 u123 123),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
