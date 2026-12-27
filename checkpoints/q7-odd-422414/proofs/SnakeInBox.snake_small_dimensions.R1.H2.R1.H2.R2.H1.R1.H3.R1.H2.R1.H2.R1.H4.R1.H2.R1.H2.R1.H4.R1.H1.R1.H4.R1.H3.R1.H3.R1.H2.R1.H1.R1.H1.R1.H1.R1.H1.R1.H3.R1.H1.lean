import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s493945 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8389501005) (lf 141838208024582) (lf 141838208024582)) (node (lf 794657) (lf 3227941) (lf 794657) (lf 794657)) (node (lf 991289) (lf 3506559) (lf 991289) (lf 991289)) (lf 133605361361107)) (node (node (lf 13624500363) (lf 2007157) (lf 13624500363) (lf 13624500363)) (node (lf 1384489) (lf 3506491) (lf 1384489) (lf 1384489)) (lf 139100905971869) (lf 68725987057749)) (node (node (lf 12013707411) (lf 16712106168) (lf 12013707411) (lf 12013707411)) (node (lf 1400975) (lf 3490145) (lf 1400975) (lf 1400975)) (lf 5973286983) (lf 1859683)) (node (node (lf 85772310036618) (lf 3293443) (lf 85772310036618) (lf 85772310036618)) (node (lf 7852204085) (lf 3252619) (lf 7852204085) (lf 7852204085)) (lf 15906480269) (lf 8121032745))) (node (node (node (lf 1105927) (lf 202317388120144) (lf 1105927) (lf 1105927)) (node (lf 123705863938201) (lf 3309863) (lf 123705863938201) (lf 123705863938201)) (node (lf 4094058523) (lf 1277980) (lf 4094058523) (lf 4094058523)) (lf 7852466261)) (node (node (lf 1140973579) (lf 13724918087124272185396) (lf 1140973579) (lf 1140973579)) (node (lf 1400875) (lf 3408193) (lf 1400875) (lf 1400875)) (lf 175925887434800) (lf 778331)) (node (node (lf 14161436819) (lf 1711436585663037532) (lf 14161436819) (lf 14161436819)) (node (lf 401453) (lf 3359083) (lf 401453) (lf 401453)) (lf 15638077641) (lf 15705358563)) (node (node (lf 846763051944411276) (lf 3482023) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685090997) (lf 3449251) (lf 12685090997) (lf 12685090997)) (lf 113813011087502) (lf 1925227))) (node (node (node (lf 110511187435657) (lf 1666395641519816754) (lf 110511187435657) (lf 110511187435657)) (node (lf 368681) (lf 3408183) (lf 368681) (lf 368681)) (node (lf 172626681348122) (lf 1884262) (lf 172626681348122) (lf 172626681348122)) (lf 66526963769417)) (node (node (lf 5301723143) (lf 139104664576213) (lf 5301723143) (lf 5301723143)) (node (lf 15772000427) (lf 3547567) (lf 15772000427) (lf 15772000427)) (lf 178126521466952) (lf 12986944728738600452128)) (node (node (lf 828750302635278484) (lf 16980541676) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11879653521) (lf 3408241) (lf 11879653521) (lf 11879653521)) (lf 129207314800843) (lf 1612345848116297798)) (node (node (lf 1288081172622163990) (lf 3211535) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 170428060811302) (lf 3391869) (lf 170428060811302) (lf 170428060811302)) (lf 123709085573325) (lf 130307900334283))) (node (node (node (lf 2885902347) (lf 134156727894226) (lf 2885902347) (lf 2885902347)) (node (lf 12081004712) (lf 3359035) (lf 12081004712) (lf 12081004712)) (node (lf 499741) (lf 2064508) (lf 499741) (lf 499741)) (lf 14698561690)) (node (node (lf 13892706443) (lf 1693419988130267192) (lf 13892706443) (lf 13892706443)) (node (lf 15906218155) (lf 3391835) (lf 15906218155) (lf 15906218155)) (lf 127007486189767) (lf 1843360)) (node (node (lf 221203) (lf 3129438) (lf 221203) (lf 221203)) (node (lf 12081062034) (lf 3391859) (lf 12081062034) (lf 12081062034)) (lf 6241787981) (lf 1908841)) (node (node (lf 2214830105) (lf 3440927) (lf 2214830105) (lf 2214830105)) (node (lf 1515577) (lf 3383707) (lf 1515577) (lf 1515577)) (lf 123709085556881) (lf 129758144315562)))) (node (node (node (node (lf 1204359) (lf 8389500973) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 3260709) (lf 2214830105) (lf 2214830105)) (node (lf 8120639513) (lf 3539327) (lf 8120639513) (lf 8120639513)) (lf 133605361344659)) (node (node (lf 95118293082253) (lf 68727597867123) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046832169) (lf 3522875) (lf 7046832169) (lf 7046832169)) (lf 139100905906333) (lf 68725987057741)) (node (node (lf 12013723795) (lf 16712007864) (lf 12013723795) (lf 12013723795)) (node (lf 96768433111182) (lf 3514795) (lf 96768433111182) (lf 96768433111182)) (lf 5973352521) (lf 63229100089443)) (node (node (lf 85837127663781805736280084) (lf 3326211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416622771) (lf 3375481) (lf 12416622771) (lf 12416622771)) (lf 114363102478534) (lf 136904835915977))) (node (node (node (lf 2617368583) (lf 202317388120112) (lf 2617368583) (lf 2617368583)) (node (lf 123705863938193) (lf 3244331) (lf 123705863938193) (lf 123705863938193)) (node (lf 172627352502314) (lf 1687630) (lf 172627352502314) (lf 172627352502314)) (lf 7852433429)) (node (node (lf 1140973575) (lf 139104933028083) (lf 1140973575) (lf 1140973575)) (node (lf 7181017131) (lf 3440961) (lf 7181017131) (lf 7181017131)) (lf 175925887434784) (lf 778319)) (node (node (lf 204823) (lf 1711436585663037500) (lf 204823) (lf 204823)) (node (lf 3288670225) (lf 3457387) (lf 3288670225) (lf 3288670225)) (lf 15638012041) (lf 16242229475)) (node (node (lf 2214813719) (lf 3514795) (lf 2214813719) (lf 2214813719)) (node (lf 16443187381) (lf 3187075) (lf 16443187381) (lf 16443187381)) (lf 6510223437) (lf 1630362445917470794))) (node (node (node (lf 900812294115631238) (lf 1666395641519685682) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 160532187676712) (lf 3424567) (lf 160532187676712) (lf 160532187676712)) (node (lf 1548349) (lf 1917034) (lf 1548349) (lf 1548349)) (lf 66526963769369)) (node (node (lf 9961593089371192508422) (lf 139104933028021) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 128654404575370) (lf 3293509) (lf 128654404575370) (lf 128654404575370)) (lf 1745097) (lf 12986944728738332016672)) (node (node (lf 828746454143238280) (lf 16980541628) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466419) (lf 3457393) (lf 1466419) (lf 1466419)) (lf 120410416439435) (lf 1612345848116297766)) (node (node (lf 1288081172622163982) (lf 3490077) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 170428060811286) (lf 3416479) (lf 170428060811286) (lf 170428060811286)) (lf 123709085573321) (lf 129207851638955))) (node (node (node (lf 10403045515) (lf 134156727894194) (lf 10403045515) (lf 10403045515)) (node (lf 1368103) (lf 3391803) (lf 1368103) (lf 1368103)) (lf 1024061) (lf 14698496154)) (node (node (lf 13892706439) (lf 1693419988130136120) (lf 13892706439) (lf 13892706439)) (node (lf 15906250925) (lf 3490139) (lf 15906250925) (lf 15906250925)) (lf 113812943986823) (lf 15101198496)) (node (node (lf 221195) (lf 3162371) (lf 221195) (lf 221195)) (node (lf 16241819827) (lf 3424627) (lf 16241819827) (lf 16241819827)) (lf 7315529805) (lf 8121032807)) (node (node (lf 270365) (lf 3490079) (lf 270365) (lf 270365)) (node (lf 466997) (lf 3408255) (lf 466997) (lf 466997)) (lf 123709085524113) (lf 129207784521898)))) (node (node (node (node (lf 1204363) (lf 138554371571884) (lf 1204363) (lf 1204363)) (node (lf 6509830169) (lf 3309861) (lf 6509830169) (lf 6509830169)) (node (lf 8120639529) (lf 1179664) (lf 8120639529) (lf 8120639529)) (lf 119860996235410)) (node (node (lf 918828891648401546) (lf 68727597867093) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12416524455) (lf 3350935) (lf 12416524455) (lf 12416524455)) (lf 103915929829532) (lf 68725987057693)) (node (node (lf 12013756563) (lf 136905574121656) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 3342691) (lf 1450033) (lf 1450033)) (lf 14027399367) (lf 194621209395299)) (node (node (lf 103914654638235) (lf 3350935) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058227) (lf 3408249) (lf 12685058227) (lf 12685058227)) (lf 114363102478478) (lf 136904835915945))) (node (node (node (lf 2617434119) (lf 202317387923504) (lf 2617434119) (lf 2617434119)) (node (lf 123705863905425) (lf 3309867) (lf 123705863905425) (lf 123705863905425)) (node (lf 172627352502298) (lf 1785946) (lf 172627352502298) (lf 172627352502298)) (lf 16443416787)) (node (node (lf 5301739535) (lf 136905641320661) (lf 5301739535) (lf 5301739535)) (node (lf 7181000715) (lf 3473729) (lf 7181000715) (lf 7181000715)) (lf 175925887369248) (lf 1843297)) (node (node (lf 188435) (lf 1711436585662906428) (lf 188435) (lf 188435)) (node (lf 401449) (lf 3285391) (lf 401449) (lf 401449)) (lf 1663051) (lf 1892455)) (node (node (lf 6375563287) (lf 3547567) (lf 6375563287) (lf 6375563287)) (node (lf 3825623079) (lf 3219847) (lf 3825623079) (lf 3825623079)) (lf 6510223433) (lf 1630362445917470762))) (node (node (node (lf 1138699) (lf 134706483716275) (lf 1138699) (lf 1138699)) (node (lf 1482921) (lf 3506487) (lf 1482921) (lf 1482921)) (node (lf 499765) (lf 1982578) (lf 499765) (lf 499765)) (lf 12765570287955625000986)) (node (node (lf 113809185431687) (lf 1135041812513849524) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288703019) (lf 3342661) (lf 3288703019) (lf 3288703019)) (lf 1745101) (lf 1843408)) (node (node (lf 1269787) (lf 16980476092) (lf 1269787) (lf 1269787)) (node (lf 417811) (lf 3482023) (lf 417811) (lf 417811)) (lf 1679437) (lf 127558852821190)) (node (node (lf 1288081172622131214) (lf 3359007) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 170428060712982) (lf 3539325) (lf 170428060712982) (lf 170428060712982)) (lf 114912858284177) (lf 129758144512202))) (node (node (node (lf 11476885643) (lf 134156727763122) (lf 11476885643) (lf 11476885643)) (node (lf 1324114368224616454) (lf 3440955) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 8389107765) (lf 53332555817037)) (node (node (lf 1187857) (lf 1693419987324829752) (lf 1187857) (lf 1187857)) (node (lf 15906349229) (lf 3318163) (lf 15906349229) (lf 15906349229)) (lf 127007486173319) (lf 15101198496)) (node (node (lf 745499) (lf 3187075) (lf 745499) (lf 745499)) (node (lf 133052988022930) (lf 3309941) (lf 133052988022930) (lf 133052988022930)) (lf 7315628109) (lf 7047274569)) (node (node (lf 270361) (lf 3522847) (lf 270361) (lf 270361)) (node (lf 466985) (lf 3441023) (lf 466985) (lf 466985)) (lf 1728595) (lf 1941613)))) (node (node (node (node (lf 9799024774) (lf 7315529777) (lf 9799024774) (lf 9799024774)) (node (lf 88521223381137) (lf 3326245) (lf 88521223381137) (lf 88521223381137)) (node (lf 136901614280857) (lf 1245208) (lf 136901614280857) (lf 136901614280857)) (lf 133055135768722)) (node (node (lf 1171471) (lf 68727597867061) (lf 1171471) (lf 1171471)) (node (lf 15637881001) (lf 3375425) (lf 15637881001) (lf 15637881001)) (lf 1441184869865881632) (lf 794719)) (node (node (lf 14161240211) (lf 2072701) (lf 14161240211) (lf 14161240211)) (node (lf 3288702993) (lf 3457383) (lf 3288702993) (lf 3288702993)) (lf 15638012103) (lf 133606435250403)) (node (node (lf 846764701413228692) (lf 3449251) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16443154611) (lf 3424633) (lf 16443154611) (lf 16443154611)) (lf 114363102445710) (lf 128108541313192))) (node (node (node (lf 13355835527) (lf 1990771) (lf 13355835527) (lf 13355835527)) (node (lf 88521156264080) (lf 3359031) (lf 88521156264080) (lf 88521156264080)) (node (lf 172627352436762) (lf 1835104) (lf 172627352436762) (lf 172627352436762)) (lf 66526963769429)) (node (node (lf 5301723147) (lf 136905641320629) (lf 5301723147) (lf 5301723147)) (node (lf 1342130966025822218) (lf 3522881) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 175925618933792) (lf 12986944728738600517664)) (node (node (lf 188423) (lf 1711436585126035516) (lf 188423) (lf 188423)) (node (lf 401425) (lf 3375473) (lf 401425) (lf 401425)) (lf 129206509478091) (lf 57731273482279)) (node (node (lf 1288047087359016974) (lf 3383707) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 3825623063) (lf 3375485) (lf 3825623063) (lf 3825623063)) (lf 6510223377) (lf 1630362445917274154))) (node (node (node (lf 2885804043) (lf 134706483585203) (lf 2885804043) (lf 2885804043)) (node (lf 1482925) (lf 3522871) (lf 1482925) (lf 1482925)) (node (lf 499757) (lf 2031736) (lf 499757) (lf 499757)) (lf 14698561738)) (node (node (lf 13892722831) (lf 1135043461982617780) (lf 13892722831) (lf 13892722831)) (node (lf 7315267629) (lf 3277139) (lf 7315267629) (lf 7315267629)) (lf 14228750536) (lf 15101198496)) (node (node (lf 237595) (lf 139104597409980) (lf 237595) (lf 237595)) (node (lf 942131) (lf 3359091) (lf 942131) (lf 942131)) (lf 6241755211) (lf 127558852821158)) (node (node (lf 1318945) (lf 3408159) (lf 1318945) (lf 1318945)) (node (lf 170427658059798) (lf 3359103) (lf 170427658059798) (lf 170427658059798)) (lf 123709085573265) (lf 129758144512170))) (node (node (node (lf 13624369291) (lf 133605831098546) (lf 13624369291) (lf 13624369291)) (node (lf 15503515783) (lf 3473723) (lf 15503515783) (lf 15503515783)) (lf 8389107765) (lf 68725987057755)) (node (node (lf 7674638256168252833928) (lf 16712106216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906218125) (lf 3375457) (lf 15906218125) (lf 15906218125)) (lf 126457260597382) (lf 15101198496)) (node (node (lf 120407060603027) (lf 3195139) (lf 120407060603027) (lf 120407060603027)) (node (lf 16241811602) (lf 3342709) (lf 16241811602) (lf 16241811602)) (lf 15906480331) (lf 8121032777)) (node (node (lf 270353) (lf 3178789) (lf 270353) (lf 270353)) (node (lf 466969) (lf 3473791) (lf 466969) (lf 466969)) (lf 1522279351851835410) (lf 8389501035)))))
set_option maxRecDepth 65536 in
private def p493945 : Prog := (q (q (q (q (q (q (q (q (w 0xc6e0b4814502c9 0xa9c13ac2f904e9 0xc7e17c82a6863b 0xaba190c05d00e1) (w 0xba417342af84da 0x6ca191c2ab05cf 0x9620d9c081034e 0xbda192c26f05ee)) (q (w 0x96415f832785f2 0xa6617c82988653 0xb8a163c269058d 0x5440cb4327864e) (w 0xcb6136827c8657 0xc0a180c30104b1 0x9f613e825904da 0x4a2197c05d00e5))) (q (q (w 0x47412543318236 0x38c06c411d844e 0xcce14c82a681c7 0xb02137c26f05dd) (w 0x99c14942c18586 0xbc417982a884cf 0xa6e179829a8527 0x99415a427784ee)) (q (w 0x96219ac2870262 0x5c409b42fd85fa 0xcde0d5830a82e3 0x8ea147c2f9051d) (w 0xa3c15343238646 0x9e219dc0f50673 0x40418b426784ce 0xcf617982f084f3)))) (q (q (q (w 0xa1a135c26b04f5 0x902132c09304ca 0x71c0fb427b8456 0xae617982b8850f) (w 0xbda19fc1a90619 0xbde12c812d063e 0x1d218fc1a7061d 0x9a4169434184fa)) (q (w 0xb2617c82c884d3 0xb6a09ec13d02cd 0xb5a14ec29d05d2 0xa4c09542db85f2) (w 0xbe616482ee85d3 0xb92137c26f05ad 0xccc08642d7867a 0xbac12d42e58256))) (q (q (w 0xbae049800104fe 0xb62199c1930475 0x96c00042d985e6 0x51409f425b84ba) (w 0x97619e82d0828b 0x5160b4814502c9 0xcca0b4c26d0545 0x46417241038206)) (q (w 0xa8e19c80f284db 0xb5416542d18256 0xb960b4810a8597 0x592199c1ff049d) (w 0x3ac11a401b8036 0x492075c23f0486 0x29c0f340e581ca 0x5c211ac23f0482))))) (q (q (q (q (w 0xcd4049417182e6 0xcd60a8816282e7 0x29e11f80a70481 0xce60798339025d) (w 0x1fc086827700e5 0xc9c11d42778236 0xca40d7423b84b2 0xc8e191812a864f)) (q (w 0x9621a1c1ff03d5 0xb5616a82ff85fe 0x82200dc01f0035 0x4aa00fc1dd02da) (w 0x99c079416d80ee 0xbec12c41dd80e2 0xbc417982fa84cf 0x926124825905e3))) (q (q (w 0x1c215ac2b50261 0xa4c127427d84fa 0xb4e16a82d28527 0xc0a16ac08d0379) (w 0x96408882f382d2 0xa5e158829685f7 0xac612c80f30606 0x3e0b2800f02c5)) (q (w 0xbc612c82f10495 0x4fa05cc0b90409 0x74209fc163001e 0x294121416383b6) (w 0x942052c1e503ae 0x5c40da41d78456 0x5c40a7813e83cb 0xacc098413f826e)))) (q (q (q (w 0x53e16182ba8263 0xace08682f304b1 0xc82016c02d00e5 0x98400042bb8352) (w 0x98e131800084c3 0x24a000c25f0001 0xa04049425f84fe 0xa06141809284ff)) (q (w 0x962049c2850125 0xb0c13942598606 0x6176800084e7 0xa0213fc2e104fd) (w 0xaf41304281859a 0x4c615e813084c3 0xa9a131c2a504c5 0xb4c1064283864a))) (q (q (w 0x86c0c6821e841b 0x7840ef8172850b 0x786141812e83bf 0x92a152c1c1043d) (w 0x5f410e425d84ba 0xb0e141812a857b 0x7ea0eec0d703b9 0xbc205cc1f50172)) (q (w 0x8040b941f583fe 0x1540cc41738406 0x2e60a880b88403 0x7aa042c0850255) (w 0x61a0abc15d02ae 0xbda0aec19b008e 0x33409441878236 0x89c1128173020a)))))) (q (q (q (q (q (w 0x84a082c24f049a 0x6c2094c19902fa 0x78c0ea42cd8652 0x5760ae819683ab) (w 0x3aa0f1c05f0331 0x93a075c1330292 0xba41264133840e 0xb86025807085a7)) (q (w 0x2e605c813502b9 0x2e209ac18d0655 0x33413240b982a2 0xb74114415d8192) (w 0x88410e418d8262 0x78e0c181e284cb 0x59a09cc13903a9 0x8940b9413b8276))) (q (q (w 0xa0c1984167844e 0x16402d826282e7 0x66c023819683ab 0x6ee0bb81ba808f) (w 0x464131c0ff05a1 0xb7607f833885a3 0x362097c33b025d 0x36610f821901ce)) (q (w 0x46407f833b0255 0x97410542e98106 0x90c12081d90442 0xbb606b80f084bb) (w 0x92a178c11b04c5 0x6e418f42d785ae 0x124071824085e7 0x7ea071c21b0432)))) (q (q (q (w 0x9620afc1f702be 0x8e210cc11b05ca 0x88415e42d785ae 0x5e40bd8136857b) (w 0x5ee0a8816482f3 0xde0bb803702c9 0x5de1878193060d 0x39c10b804901b9)) (q (w 0x3760bb83168093 0x920bbc26f0495 0x33c106402582c2 0x1e603c82e082c3) (w 0xcba016c1ab0059 0x69c18041938352 0x20e04182d08353 0x83614282370435))) (q (q (w 0x8120dbc179036d 0xc62102c1f702be 0x93210bc3150446 0x53c1778195057a) (w 0x3ca0a7c301064a 0x5dc10840f381ae 0xc1a0bbc11b01ae 0x5c400d404b8096)) (q (w 0x88e02b80788037 0x1f607f807d0255 0x42c0868019015d 0x8de1298318815f) (w 0x782137c2930661 0x12c0ee41e18202 0xcfc05c833683bb 0xbbc09982cc8173))))) (q (q (q (q (w 0x3840c64133864a 0x92c09581a30342 0xad2070c1ff0666 0x6320d1c1a30342) (w 0x924193816b0312 0x47c0ae81a3059a 0xb3c177801f01c2 0x7e0ff8325054e)) (q (w 0x272070c2790255 0xbb400680af0122 0xa6414780f301ae 0x2ac11281de8123) (w 0x55c125811d0416 0xb2419e826903da 0x9bc15382a9055a 0x2760ff811b0662))) (q (q (w 0x82201ac0350279 0x59c08282b502b2 0x89c112814102ba 0xb9c0b18239047a) (w 0x9a416382af067a 0xbfc12c826705fa 0x4160ed811b019a 0x83208ec2cb03d9)) (q (w 0xe4003411f812e 0x16c12d40398076 0x33406a810f04be 0x61c10c81690192) (w 0x2040d3811b04b2 0xc6c0c0813e8077 0x9e2064c337067e 0x46c16140cd8482)))) (q (q (q (w 0x3320abc081034e 0x5660ab80cd81f2 0x13c07a800b00e9 0xa3c14c810f03aa) (w 0x64415381a304ea 0x9e4191812b05a6 0x2040d3811b062e 0x2960e380a481eb)) (q (w 0x46c0cf805d029d 0xc4175414f834e 0x43c03a80b700b6 0x5a406a80ef0496) (w 0x8640c3826b05de 0xc2c0d4832504b2 0x3ec04081a70236 0x514004803a8063))) (q (q (w 0xc3401881510182 0x2a40ab80fb029e 0x26405080a50626 0x56411080f5045e) (w 0x2618980b10152 0x2418a80d70431 0x1f2004c0a9034e 0x66c18640318506)) (q (w 0x43c01dc05500ba 0x304064825902d2 0x86c10e81f3038e 0x1d618980a90236) (w 0x2860b880c102f5 0x6e402b80890611 0x5a403e810f060e 0x46c1928259054e))))))) (q (q (q (q (q (q (w 0x4d405040a58152 0x294050c337067e 0xc4c004830f00ea 0x2960b681b880eb) (w 0x41c12040b784f2 0x29c05b40ef816e 0x35c0858299054e 0x26205bc11b062a)) (q (w 0x1f418380b701de 0x35c0858299054e 0x86205bc11b062a 0xc5406b80b70142) (w 0x2a4004830f00ea 0xbfa004c3130162 0x69c03ac1ff023a 0x8400340a18152))) (q (q (w 0x3040b88165027a 0xcdc19f81830302 0x28418780750163 0x7a40e481c10152) (w 0x1d6004821b043a 0x69c188801f030d 0x69c0fa401f8102 0x612050c2210236)) (q (w 0x14010801d0336 0x87c10680970166 0x92a010c247050a 0x7040ff81ed05f2) (w 0x7a4054811b0042 0x8600480750442 0x5c400780c10289 0xc940f78337029a)))) (q (q (q (w 0x7fc12582ef0592 0xa92059c0a90236 0xb2419281ed0162 0x2cc0ff824b05de) (w 0x2841878021045a 0x88400480a90236 0x204161402180ea 0x740304075834e)) (q (w 0xbcc0cd80470112 0x7bc18f833f029a 0xa7c16581ff0432 0xc1c054811b0216) (w 0x42c14c82a700fa 0x24010831501ae 0x292004c11b0152 0x81200ec325054e))) (q (q (w 0x4140b94021823e 0x60c01c80c8808f 0xe619b833f02a2 0x7e40fe82d704ca) (w 0x11c19b833f02a2 0xc440ed8075061e 0x9e401081c1038e 0x8608d8247062e)) (q (w 0x41c01f80230131 0x8fc05381490022 0x1ec18482350482 0x4ac182830700ee) (w 0xa9c06280cf00fa 0x87401c832502e6 0x4608d8075061e 0x4ac1828077036d))))) (q (q (q (q (w 0xc940b982a7019e 0x4411681e5066e 0x4608d8075061e 0x6cc0e2814103a1) (w 0x57410382c50346 0xb1c0c3824b049a 0xbfc04082bf05de 0x46c18f830f064a)) (q (w 0x74c07680ae8047 0x7dc13f81c10516 0xb1c12581fd0406 0x96417f82ef02d2) (w 0x3ec07e811b064a 0x5c40a383348073 0xe419b833f027e 0x88411681d90046))) (q (q (w 0x3e407d82410486 0x83c18983110022 0xbbc19b83248023 0x88409b824b0272) (w 0x7f4071815f050a 0x840088287038e 0xbb2008c3130236 0xa340484021852e)) (q (w 0x13400c82610512 0x3cc085810d001a 0x35c147829901e2 0x73c01082f4801b) (w 0x85c16b824b02ee 0x46c123831704f2 0x1b40864019862a 0xa64192802181e6)))) (q (q (q (w 0xc5406b811b051e 0x29c07581e68047 0x1dc11081bf047e 0xa9c177812b0496) (w 0x91c03a830f0046 0xcfa011c1fd0236 0xbbc192833702a2 0x3e412082210496)) (q (w 0x7ec0fe80190046 0x46c18881cb03ee 0xacc03582b08033 0x1fc18281bb066e) (w 0xc3c153812b00ee 0x35c08d8075001a 0xa2c057400d862a 0x5a40c380b504fe))) (q (q (w 0xc3c12c82190102 0x2e2011c11b063e 0xb6c19282110382 0x84414e80ae8073) (w 0x7dc13f81c10516 0xbbc12581fd0406 0x3ec12082210072 0x3407c827901fa)) (q (w 0x46c1238019039a 0x4418a80d70626 0x460dd8304801b 0x79200cc0cf0609) (w 0x7a40e48337050a 0x46c03a830f003a 0x7e00f830e8073 0x7d401fc1e5066d)))))) (q (q (q (q (q (w 0x86c1428221003e 0x46c0e480390202 0xc3a00fc20f03d2 0x46c00e403980ea) (w 0x11e00d8006803b 0xdc01a8153000d 0x2740b880cf060a 0x8740e081810306)) (q (w 0x1fc00840358436 0xabc008c12b00ee 0xd4110824b05ea 0x11a01ac11b03fe) (w 0xd0c0a6819b001e 0x3e0b882a70592 0xde09580770379 0x6040c18171001e))) (q (q (w 0x3e10d821d0382 0x5c417a82af006d 0x3c110822d0496 0xcfc0ff8035062e) (w 0xe408d801d066e 0xb7c114400f8236 0x4cc0ae824b0342 0xc940c382ef03fe)) (q (w 0x20418f820f0236 0x3ec080801d861e 0xc140bc82d4806b 0x8b40ff825d019e) (w 0x3fc18380350482 0x7c00780f904f2 0x4aa007c00d0236 0xacc15882a700d6)))) (q (q (q (w 0xa64010401f864a 0x42010c0d7051e 0x7c19b8021054e 0x35c08d8075061e) (w 0x2c1a04011862a 0x164175804f01ee 0x20414b80ad0156 0xc3c12c82190566)) (q (w 0x8606b811b063e 0x23419281bb066d 0x33c125830505de 0x90411081ff04ba) (w 0x3ec07f83070042 0x4407c827901fa 0x24006800f062a 0x6e418740098236))) (q (q (w 0x3e03b8081001b 0xc3419f805d0565 0x50c0c5818c806b 0x6c4031824d02b6) (w 0xde0d281af049e 0x12c07f82a300f9 0x31c1754039860e 0x4b402680fd01f6)) (q (w 0x9ac15380710256 0xa8414c802b0052 0x11e08d810d04ee 0x96c027802b0681) (w 0x32c06380fb04be 0x16c08d818700ea 0xc3c182804700b2 0x34c0448087063e))))) (q (q (q (q (w 0x30a015c0770012 0xbc2023c09b0152 0xda02cc3070096 0x23400c4037834e) (w 0x3ec01b830f0033 0xbbc095812d0202 0xa6413982c1054e 0xc2402b810d0542)) (q (w 0x34c03b80590056 0xae107811b0012 0x3f407d801d0045 0x6b408d80750202) (w 0xac006800901a6 0x760108022801b 0x9140a5808d0025 0x39c00e805300a2))) (q (q (w 0xc0218041012a 0x3e413c80fd01f6 0x4406f80db0072 0x24069800d062a) (w 0x48c04c40038236 0x9ec13c40098242 0xb4185400d81f2 0xabc11580e08023)) (q (w 0x4e18f825904a6 0x8841158103062d 0xc5c06e823a803b 0x8618f82210456) (w 0x8e13e81090561 0xc3c111831d0109 0xae08c80ff063e 0xc4a016c0890371)))) (q (q (q (w 0x7040a681f103d6 0xc7c161403783fa 0xe6006802d0226 0x8e2009c02d0025) (w 0xc9412f82e30146 0x45c02d825b03c2 0x8c027804d022a 0x5fc0ce81948087)) (q (w 0xa0404982b70262 0x6440c782390146 0x99c11d82e30572 0x4ea028c1e1064a) (w 0xc14185813702ea 0xa40178155000e 0x24c12d8131002a 0x1cc051802704be))) (q (q (w 0xcb40c8818f0472 0xc9412c823b05c6 0x14418681e303c2 0x8c026804f0086) (w 0x45c107831f061e 0x9e4009802d022a 0x8841158231062e 0xc18c803904a6)) (q (w 0x86c01b82508027 0x1c401d801d002b 0xaac13a82c905ce 0x76187831f054e) (w 0x1f4089802104a5 0xc1c07f804b003a 0x66c03281b8803b 0xc92014c2bb061a)))))))) (q (q (q (q (q (w 0xa400a8231007e 0x1f415382750592 0x44c00e83070096 0x12c01180308053) (w 0x8c401f830701fe 0xc6400e802904a6 0xb0a009c0130006 0xc2408c831f001a)) (q (w 0x182006c0030632 0x60c0c0819b0036 0x541928337067e 0x9e409582a70592) (w 0x4c10e83090232 0x3a412080030632 0x94c12880bd024a 0x4c00680030632))) (q (q (w 0x5c40088304802b 0x6e40da8275011a 0x8c413c812b054e 0xc6400680150456) (w 0xc2402b81190006 0x23c0dc400d8026 0x41388033007a 0x2c08780d5002e)) (q (w 0x1bc0d58083025e 0xa9c13a829900f2 0x3fc02b8119024e 0x618483070056) (w 0xba40138047021d 0x46413a829900de 0xa9c03e400b80ae 0x46400080c50016)))) (q (q (q (w 0x340258309060e 0x5c12d40018026 0x64c17d804d009e 0x582005c05d0576) (w 0x264068830502de 0x8cc12a81fd0176 0xc3c0f08317046e 0x44c0628319063e)) (q (w 0xb418f400d805a 0x31400682f68023 0x33400f400d8022 0x4a200ac31501ae) (w 0x99c15982d900aa 0x35c00a8221006a 0x3c200ac011062a 0x2a407e80c30136))) (q (q (w 0x64c17d825f004e 0xc04135805d0016 0xbb2005c259052e 0x30c175809b01fa) (w 0x13c0548027002e 0x9f417d8073009a 0x2c186819900aa 0x9ac14b821302fa)) (q (w 0x99c180825905b2 0x94c110831501ae 0x540898117022a 0xc18c8011001a) (w 0x640dc400b8002 0xa6c133812d063e 0x15c0868299054e 0x3608c831501ae))))) (q (q (q (q (w 0x2e000800b0612 0x5e0698279003d 0x8ac12980a70011 0xc640088015002e) (w 0x9b2004c0030016 0x392008c05704f2 0x8ac0eb8253017a 0x24184800d0022)) (q (w 0xc00580d30632 0x95c04380248013 0x25c073806700d2 0x36c00280450082) (w 0x2fc012400d81be 0x19c03480870023 0x36400280450082 0x94c12a82150092))) (q (q (w 0x44c08c8309001a 0xc18c800b0012 0x35c00083148013 0x12c131400181a6) (w 0x31416e400b860e 0x42006c3070096 0x19c03480210116 0x36400280450082)) (q (w 0x94c12a82150092 0xc1c07f83190026 0x2c08c83090226 0x1600180010012) (w 0x30a008c20103b9 0x9c0548311013e 0x1bc08880070386 0x54402a805f0626)))) (q (q (w 0xcdc0cc819702a6 0x5f400882bb061a 0x94c11082110426 0xa6c16c82bb061a) (w 0x3cc14a829104d6 0xc240068005062a 0x3fc00581130232 0xc6400483070096)) (w 0x780010006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok493945 : (runProg 5 (evenMask 217) (s493945,get4 s493945 0) p493945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  intro h23 h43 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u87 := (R (R (R Z4023 u23 23) u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3970 u43 43) u79 79) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u29 := (R (R (R Z4054 u43 43) u93 93) u107 107)
  have u32 := (R (R (R Z4068 u43 43) u96 96) u107 107)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have good : Claims4 f s493945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u56 Z2767 56),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u32 (R u15 Z787 15) 32),Z3491,(R u32 (R u15 Z787 15) 32),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z3885,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,Z2096⟩,⟨⟨(R u65 Z239 65),Z2965,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z970,Z3595,Z970,Z970⟩,Z1545,Z2341⟩,⟨⟨(R u65 Z440 65),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z3762,(R u95 (R u87 Z1169 87) 95),(R u95 (R u87 Z1169 87) 95)⟩,(R u34 Z1801 34),Z2488⟩,⟨⟨(R (R Z665 u79 79) u93 93),Z3325,(R (R Z665 u79 79) u93 93),(R (R Z665 u79 79) u93 93)⟩,⟨(R u18 Z1303 18),Z3854,(R u18 Z1303 18),(R u18 Z1303 18)⟩,(R u98 Z1950 98),(R u56 Z2665 56)⟩⟩,⟨⟨⟨Z88,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z88,Z88⟩,⟨Z816,Z3505,Z816,Z816⟩,⟨(R u29 Z1453 29),(R (R Z3950 u43 43) u107 107),(R u29 Z1453 29),(R u29 Z1453 29)⟩,(R u34 Z2131 34)⟩,⟨⟨(R u15 Z302 15),(R Z2989 u50 50),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1023,Z3615,Z1023,Z1023⟩,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u63 (R u15 Z2398 15) 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z3198 u61 61) u64 64),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3801,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,(R u98 Z1837 98),(R (R (R Z2537 u81 81) u97 97) u114 114)⟩,⟨⟨(R Z722 u110 110),Z3335,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u82 Z1325 82),Z3861,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z2010 u111 111) u119 119),Z2700⟩⟩,⟨⟨⟨Z185,(R (R Z2934 u59 59) u61 61),Z185,Z185⟩,⟨(R u18 Z890 18),Z3574,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z4118 u43 43) u107 107),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩,Z2240⟩,⟨⟨(R u15 Z318 15),Z2997,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u87 Z1053 87),Z3620,(R u87 Z1053 87),(R u87 Z1053 87)⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2459 u64 64)⟩,⟨⟨(R Z614 u108 108),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u87 Z1214 87),Z3827,(R u87 Z1214 87),(R u87 Z1214 87)⟩,Z1892,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R (R u15 Z747 15) u31 31),Z3384,(R (R u15 Z747 15) u31 31),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3874,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,Z2039,Z2732⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z2959 u123 123) u125 125),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3589,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z4123 u43 43) u107 107),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R (R (R Z2325 u110 110) u111 111) u125 125)⟩,⟨⟨(R u87 Z342 87),(R (R Z3093 u59 59) u64 64),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u82 Z1109 82),Z3735,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1778,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128)⟩,⟨⟨(R u29 (R u15 Z630 15) 29),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u29 (R u15 Z630 15) 29),(R u29 (R u15 Z630 15) 29)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z3835,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,(R u34 Z1916 34),Z2647⟩,⟨⟨(R u15 Z778 15),Z3463,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1394,Z3881,Z1394,Z1394⟩,Z2052,(R (R Z2750 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u56 Z2768 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z789 32),Z3493,(R u32 Z789 32),(R u32 Z789 32)⟩,⟨(R u27 Z1404 27),Z3886,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2109⟩,⟨⟨Z287,Z2966,Z287,Z287⟩,⟨(R u18 Z983 18),Z3596,(R u18 Z983 18),(R u18 Z983 18)⟩,Z1546,Z2343⟩,⟨⟨(R u65 Z446 65),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u87 Z1178 87) u119 119),Z3763,(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,(R u34 Z1810 34),Z2499⟩,⟨⟨Z694,Z3327,Z694,Z694⟩,⟨(R u82 Z1316 82),Z3858,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z2005 u111 111) u119 119),Z2681⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z818,Z3521,Z818,Z818⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z4103 u43 43) u107 107),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩,(R u34 Z2137 34)⟩,⟨⟨(R u15 Z305 15),Z2992,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u29 Z1032 29),Z3616,(R u29 Z1032 29),(R u29 Z1032 29)⟩,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 (R u15 Z2402 15) 63)⟩,⟨⟨(R u27 (R u15 Z518 15) 27),(R (R Z3199 u61 61) u64 64),(R u27 (R u15 Z518 15) 27),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u32 Z1199 32),Z3806,(R u32 Z1199 32),(R u32 Z1199 32)⟩,(R u98 Z1841 98),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩,⟨⟨(R u15 Z725 15),Z3337,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u82 Z1329 82),Z3866,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u56 Z2025 56),(R (R Z2721 u55 55) u61 61)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z2935 u59 59) u61 61),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3575,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1500,(R (R Z4119 u43 43) u107 107),Z1500,Z1500⟩,Z2242⟩,⟨⟨(R Z323 u23 23),Z3004,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1074 u81 81) u93 93),Z3639,(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,(R u98 Z1736 98),(R Z2460 u64 64)⟩,⟨⟨(R Z615 u108 108),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1235,Z3829,Z1235,Z1235⟩,Z1893,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R (R u15 Z748 15) u31 31),Z3456,(R (R u15 Z748 15) u31 31),(R (R u15 Z748 15) u31 31)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3875,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,Z2042,Z2745⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z2960 u123 123) u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z917,Z3591,Z917,Z917⟩,(R u32 (R u29 Z1504 29) 32),(R (R (R Z2326 u110 110) u111 111) u125 125)⟩,⟨⟨(R u87 Z345 87),(R (R Z3094 u59 59) u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u82 Z1115 82),Z3739,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1779,(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨⟨(R u29 (R u15 Z632 15) 29),Z3317,(R u29 (R u15 Z632 15) 29),(R u29 (R u15 Z632 15) 29)⟩,⟨(R (R (R Z1283 u81 81) u91 91) u93 93),Z3837,(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R (R Z1283 u81 81) u91 91) u93 93)⟩,(R u34 Z1917 34),(R u56 Z2652 56)⟩,⟨⟨(R u32 (R u15 Z780 15) 32),Z3465,(R u32 (R u15 Z780 15) 32),(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z3882,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,Z2055,(R (R Z2752 u119 119) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2805 u114 114) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z796 32),Z3495,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u32 Z1412 32),(R (R Z3907 u43 43) u107 107),(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R (R Z2112 u97 97) u107 107)⟩,⟨⟨(R Z296 u66 66),Z2977,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u82 Z998 82),Z3613,(R u82 Z998 82),(R u82 Z998 82)⟩,(R (R Z1547 u93 93) u96 96),Z2345⟩,⟨⟨(R u65 Z449 65),(R (R Z3123 u108 108) u128 128),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1182,Z3774,Z1182,Z1182⟩,(R u98 Z1826 98),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩,⟨⟨Z700,Z3328,Z700,Z700⟩,⟨(R u82 Z1319 82),Z3859,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z2008 u111 111) u119 119),Z2682⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z821,Z3524,Z821,Z821⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z4114 u43 43) u107 107),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩,(R u98 Z2151 98)⟩,⟨⟨(R u15 Z309 15),Z2994,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u29 Z1043 29),Z3617,(R u29 Z1043 29),(R u29 Z1043 29)⟩,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2435⟩,⟨⟨(R u27 (R u15 Z524 15) 27),(R (R Z3200 u61 61) u64 64),(R u27 (R u15 Z524 15) 27),(R u27 (R u15 Z524 15) 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3823,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,Z1852,Z2594⟩,⟨⟨(R u15 Z737 15),Z3339,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u27 Z1343 27),Z3868,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u56 Z2028 56),(R (R Z2722 u55 55) u61 61)⟩⟩,⟨⟨⟨Z194,Z2947,Z194,Z194⟩,⟨(R u82 Z907 82),Z3578,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z4121 u43 43) u107 107),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R Z2299 u61 61)⟩,⟨⟨Z333,(R Z3016 u114 114),Z333,Z333⟩,⟨(R u18 Z1077 18),Z3641,(R u18 Z1077 18),(R u18 Z1077 18)⟩,(R u98 Z1739 98),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128)⟩,⟨⟨Z618,(R (R (R Z3227 u110 110) u125 125) u128 128),Z618,Z618⟩,⟨(R u29 (R u27 Z1247 27) 29),Z3830,(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,Z1905,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R (R u15 Z749 15) u31 31),Z3460,(R (R u15 Z749 15) u31 31),(R (R u15 Z749 15) u31 31)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3879,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,Z2044,(R (R Z2747 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z2961 u123 123) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z940 u17 17) u23 23),Z3593,(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,(R u29 Z1507 29),Z2331⟩,⟨⟨Z353,(R (R Z3096 u59 59) u64 64),Z353,Z353⟩,⟨(R u82 Z1120 82),Z3756,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1791,(R (R (R Z2486 u108 108) u111 111) u128 128)⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z3318,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R (R Z1286 u81 81) u93 93),Z3848,(R (R Z1286 u81 81) u93 93),(R (R Z1286 u81 81) u93 93)⟩,(R u34 Z1922 34),(R u56 Z2653 56)⟩,⟨⟨(R u32 (R u15 Z783 15) 32),Z3467,(R u32 (R u15 Z783 15) 32),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z3883,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,Z2064,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u56 Z2875 56),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z814,Z3496,Z814,Z814⟩,⟨Z1436,(R (R Z3929 u43 43) u107 107),Z1436,Z1436⟩,(R (R Z2114 u97 97) u107 107)⟩,⟨⟨Z300,Z2978,Z300,Z300⟩,⟨(R u82 Z1011 82),Z3614,(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u32 (R Z1627 u31 31) 32),(R u63 (R u15 Z2392 15) 63)⟩,⟨⟨(R u65 Z450 65),Z3177,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1196 32),Z3789,(R u32 Z1196 32),(R u32 Z1196 32)⟩,(R u98 Z1828 98),Z2525⟩,⟨⟨(R Z720 u110 110),Z3333,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u82 Z1323 82),Z3860,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z2009 u111 111) u119 119),(R (R Z2696 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2912,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z824 u79 79) u96 96),Z3572,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z4115 u43 43) u107 107),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩,Z2235⟩,⟨⟨(R u15 Z315 15),Z2995,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1046 u17 17) u23 23),Z3619,(R (R Z1046 u17 17) u23 23),(R (R Z1046 u17 17) u23 23)⟩,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2458 u64 64)⟩,⟨⟨(R u27 (R u15 Z529 15) 27),(R (R Z3201 u61 61) u64 64),(R u27 (R u15 Z529 15) 27),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3826,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,Z1881,Z2598⟩,⟨⟨(R (R u15 Z745 15) u31 31),Z3341,(R (R u15 Z745 15) u31 31),(R (R u15 Z745 15) u31 31)⟩,⟨(R u27 Z1344 27),Z3873,(R u27 Z1344 27),(R u27 Z1344 27)⟩,(R u56 Z2031 56),(R (R Z2724 u55 55) u61 61)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2948,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z910 82),Z3579,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z4122 u43 43) u107 107),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,(R (R (R Z2323 u110 110) u111 111) u125 125)⟩,⟨⟨(R u87 Z336 87),(R Z3017 u114 114),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u18 Z1089 18),Z3703,(R u18 Z1089 18),(R u18 Z1089 18)⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2483 u108 108) u110 110) u111 111)⟩,⟨⟨(R u29 (R u15 Z621 15) 29),(R (R Z3229 u110 110) u128 128),(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z3833,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,(R u34 Z1910 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z777,Z3462,Z777,Z777⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3880,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,Z2046,(R (R Z2748 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z2964 u123 123) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u87 Z962 87),Z3594,(R u87 Z962 87),(R u87 Z962 87)⟩,(R u32 Z1513 32),Z2332⟩,⟨⟨Z405,(R (R (R Z3118 u108 108) u123 123) u128 128),Z405,Z405⟩,⟨(R u82 Z1121 82),Z3758,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R (R Z1796 u97 97) u107 107),(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨Z651,Z3319,Z651,Z651⟩,⟨(R (R (R Z1287 u81 81) u91 91) u93 93),Z3849,(R (R (R Z1287 u81 81) u91 91) u93 93),(R (R (R Z1287 u81 81) u91 91) u93 93)⟩,(R u98 Z1937 98),(R u56 Z2664 56)⟩,⟨⟨(R u32 (R u15 Z785 15) 32),Z3488,(R u32 (R u15 Z785 15) 32),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z3884,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,(R (R Z2088 u33 33) u43 43),(R u56 Z2755 56)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p493945 ok493945)
