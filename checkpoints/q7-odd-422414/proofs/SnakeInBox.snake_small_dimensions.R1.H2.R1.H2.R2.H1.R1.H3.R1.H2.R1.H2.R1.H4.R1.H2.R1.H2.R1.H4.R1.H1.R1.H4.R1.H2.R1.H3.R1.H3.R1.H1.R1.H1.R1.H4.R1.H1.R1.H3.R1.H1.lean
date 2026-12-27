import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2332797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 118210990497927) (lf 68727329366077) (lf 141838208024582)) (node (lf 5570453523) (lf 114912858316945) (lf 3547567) (lf 5570453523)) (node (lf 6912548903) (lf 6376087631) (lf 3539327) (lf 6912548903)) (node (lf 12416622771) (lf 132507057873101) (lf 12416622771) (lf 12416622771))) (node (node (lf 13356032135) (lf 15638012041) (lf 3162371) (lf 13356032135)) (node (lf 712727) (lf 133605092925651) (lf 3342681) (lf 712727)) (node (lf 1400875) (lf 1612345848116068390) (lf 126457662455886) (lf 1400875)) (node (lf 466985) (lf 132507057856689) (lf 466985) (lf 466985))) (node (node (lf 13624270987) (lf 129206509461643) (lf 3473695) (lf 13624270987)) (node (lf 221195) (lf 2007253) (lf 3342697) (lf 221195)) (node (lf 15906349229) (lf 136905372803303) (lf 1917034) (lf 15906349229)) (node (lf 172626681348122) (lf 134156727894194) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 9731956875) (lf 12322848423588720623630) (lf 3359031) (lf 9731956875)) (node (lf 1288081172622131214) (lf 1558297154224275530) (lf 3252619) (lf 1288081172622131214)) (node (lf 16174686381) (lf 130307900334283) (lf 16174686381) (lf 16174686381)) (node (lf 1441222253529727008) (lf 139104933028021) (lf 1441222253529727008) (lf 1441222253529727008)))) (node (node (node (lf 9799024774) (lf 127008023044231) (lf 16980549869) (lf 9799024774)) (node (lf 12013756563) (lf 132505178579089) (lf 3342667) (lf 12013756563)) (node (lf 126455112851590) (lf 778319) (lf 117657945423896) (lf 126455112851590)) (node (lf 12416622741) (lf 130307900154029) (lf 12416622741) (lf 12416622741))) (node (node (lf 900812294115631238) (lf 58829979639883) (lf 3293443) (lf 900812294115631238)) (node (lf 117657878806662) (lf 133605361377491) (lf 3539291) (lf 117657878806662)) (node (lf 15772000427) (lf 127008828350631) (lf 136353267253326) (lf 15772000427)) (node (lf 8120639529) (lf 132506990739632) (lf 8120639529) (lf 8120639529))) (node (node (lf 7453250302387237781643) (lf 5436448843) (lf 3195173) (lf 7453250302387237781643)) (node (lf 120407060603019) (lf 12617996332616565440534) (lf 3342701) (lf 120407060603019)) (node (lf 1450151) (lf 136904835915945) (lf 2064508) (lf 1450151)) (node (lf 499741) (lf 68727597867123) (lf 499741) (lf 499741))) (node (node (lf 13892722831) (lf 114912858300559) (lf 3506487) (lf 13892722831)) (node (lf 2214797329) (lf 14698569931) (lf 3187075) (lf 2214797329)) (node (lf 132503030800529) (lf 1062978719843958954) (lf 132503030800529) (lf 132503030800529)) (node (lf 1679561) (lf 1135043461982617780) (lf 1679561) (lf 1679561)))) (node (node (node (lf 4764852231) (lf 1646665) (lf 1056863) (lf 4764852231)) (node (lf 99516339658901) (lf 1728595) (lf 3490127) (lf 99516339658901)) (node (lf 7046832169) (lf 194621209395299) (lf 113260167282716) (lf 7046832169)) (node (lf 3825623063) (lf 1080994218401956012) (lf 3825623063) (lf 3825623063))) (node (node (lf 2885804043) (lf 120410416455883) (lf 3482023) (lf 2885804043)) (node (lf 828750302635278472) (lf 981902380739747986) (lf 3309923) (lf 828750302635278472)) (node (lf 3288703019) (lf 127008761233574) (lf 128657222615126) (lf 3288703019)) (node (lf 136351858458792) (lf 1990771) (lf 136351858458792) (lf 136351858458792))) (node (node (lf 112710479126669) (lf 15906480331) (lf 3326245) (lf 112710479126669)) (node (lf 10537312397) (lf 118211594469526) (lf 3482023) (lf 10537312397)) (node (lf 96768433111182) (lf 1080992019110232232) (lf 131957099724906) (lf 96768433111182)) (node (lf 139100905971869) (lf 68727597867061) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 97316511015053) (lf 114363102478478) (lf 3473723) (lf 97316511015053)) (node (lf 88521223381137) (lf 16980336845) (lf 3416479) (lf 88521223381137)) (node (lf 417811) (lf 68727060930667) (lf 417811) (lf 417811)) (node (lf 1630279) (lf 13872528070709319761976) (lf 1630279) (lf 1630279)))) (node (node (node (lf 10134610055) (lf 14027399367) (lf 1056893) (lf 10134610055)) (node (lf 188435) (lf 63227757748243) (lf 3342675) (lf 188435)) (node (lf 15637815465) (lf 16242262243) (lf 136349911810076) (lf 15637815465)) (node (lf 170428060712982) (lf 62129722695729) (lf 170428060712982) (lf 170428060712982))) (node (node (lf 5033517067) (lf 120410282221707) (lf 3244303) (lf 5033517067)) (node (lf 6107144219) (lf 7852433491) (lf 3424615) (lf 6107144219)) (node (lf 12684992683) (lf 62129454243881) (lf 131956025983066) (lf 12684992683)) (node (lf 1414163271698956314) (lf 1666395641519685682) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 5301739535) (lf 15906480269) (lf 3162411) (lf 5301739535)) (node (lf 2214780943) (lf 66526426882073) (lf 3506547) (lf 2214780943)) (node (lf 3288670225) (lf 58830516477995) (lf 138554706460786) (lf 3288670225)) (node (lf 4094107681) (lf 136905641320661) (lf 4094107681) (lf 4094107681))) (node (node (lf 7674638256168252850312) (lf 62127843434573) (lf 3375425) (lf 7674638256168252850312)) (node (lf 1482921) (lf 16980222109) (lf 3408255) (lf 1482921)) (node (lf 12081062034) (lf 68727060930637) (lf 12081062034) (lf 12081062034)) (node (lf 118211393167559) (lf 16712106168) (lf 118211393167559) (lf 118211393167559))))) (node (node (node (node (lf 1138823) (lf 127008023109831) (lf 14020102025498824900668) (lf 1138823)) (node (lf 10403111059) (lf 132505178595529) (lf 3195205) (lf 10403111059)) (node (lf 6912532487) (lf 778331) (lf 1179664) (lf 6912532487)) (node (lf 12685058227) (lf 132507057873069) (lf 12685058227) (lf 12685058227))) (node (node (lf 84122371432583) (lf 1044949476249747592) (lf 3187075) (lf 84122371432583)) (node (lf 118207768879251) (lf 118211795902611) (lf 3359067) (lf 118207768879251)) (node (lf 7181017131) (lf 1612345298024710182) (lf 128656685744206) (lf 7181017131)) (node (lf 466969) (lf 132507057660081) (lf 466969) (lf 466969))) (node (node (lf 11476885643) (lf 129207314768011) (lf 3490079) (lf 11476885643)) (node (lf 6107127819) (lf 1745045) (lf 3359083) (lf 6107127819)) (node (lf 15906218125) (lf 132506789404873) (lf 1966192) (lf 15906218125)) (node (lf 1548349) (lf 134156727763122) (lf 1548349) (lf 1548349))) (node (node (lf 113809185431691) (lf 12322848423588720590862) (lf 3408183) (lf 113809185431691)) (node (lf 1288081172219478030) (lf 1558297154224275482) (lf 3375481) (lf 1288081172219478030)) (node (lf 16174686377) (lf 130307900137643) (lf 16174686377) (lf 16174686377)) (node (lf 1441222253529661472) (lf 136905641074869) (lf 1441222253529661472) (lf 1441222253529661472)))) (node (node (node (lf 1105927) (lf 963883583378350214) (lf 16980549821) (lf 1105927)) (node (lf 14161240211) (lf 132505178546321) (lf 3408207) (lf 14161240211)) (node (lf 3288670247) (lf 1859683) (lf 1245208) (lf 3288670247)) (node (lf 16443187381) (lf 139104396091597) (lf 16443187381) (lf 16443187381))) (node (node (lf 900812294652502150) (lf 58829174300683) (lf 3326211) (lf 900812294652502150)) (node (lf 1253401) (lf 120410953375891) (lf 3318163) (lf 1253401)) (node (lf 15771984011) (lf 127558852821190) (lf 138552290541646) (lf 15771984011)) (node (lf 136901614280857) (lf 132506990543024) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 86321394720907) (lf 7315497035) (lf 3227941) (lf 86321394720907)) (node (lf 85772310036618) (lf 118211661586583) (lf 3285391) (lf 85772310036618)) (node (lf 1400999) (lf 136905372803273) (lf 128658296356966) (lf 1400999)) (node (lf 1024061) (lf 66528306159701) (lf 1024061) (lf 1024061))) (node (node (lf 13892706443) (lf 113813078204559) (lf 3522871) (lf 13892706443)) (node (lf 270361) (lf 120410617757850) (lf 3219847) (lf 270361)) (node (lf 1466419) (lf 129758144315562) (lf 1466419) (lf 1466419)) (node (lf 1745097) (lf 2039929) (lf 1745097) (lf 1745097)))) (node (node (node (lf 2617434119) (lf 5973286983) (lf 25636634718) (lf 2617434119)) (node (lf 117108525703317) (lf 50033618231379) (lf 3211601) (lf 117108525703317)) (node (lf 12416524455) (lf 133606435250403) (lf 1277980) (lf 12416524455)) (node (lf 3422871575) (lf 1135037413930401964) (lf 3422871575) (lf 3422871575))) (node (node (lf 5033287691) (lf 129206509478091) (lf 3514795) (lf 5033287691)) (node (lf 828750302635262088) (lf 1089990970819895442) (lf 3342691) (lf 828750302635262088)) (node (lf 4094009387) (lf 1908841) (lf 1785946) (lf 4094009387)) (node (lf 4094058539) (lf 63228563054643) (lf 4094058539) (lf 4094058539))) (node (node (lf 918828892453707914) (lf 1712333) (lf 3162407) (lf 918828892453707914)) (node (lf 6936696433977169445004) (lf 14430027926) (lf 3359091) (lf 6936696433977169445004)) (node (lf 1450033) (lf 1117020816129196200) (lf 136355146301546) (lf 1450033)) (node (lf 139100905906333) (lf 13724936101522781667380) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 7674566190327676371080) (lf 114363102445710) (lf 3506491) (lf 7674566190327676371080)) (node (lf 10805805200) (lf 14698520733) (lf 3539325) (lf 10805805200)) (node (lf 942131) (lf 62129722712141) (lf 942131) (lf 942131)) (node (lf 56630151028807) (lf 136905641238713) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 13355835527) (lf 15638012103) (lf 8658034801) (lf 13355835527)) (node (lf 5838659603) (lf 12470404365078758055954) (lf 3424599) (lf 5838659603)) (node (lf 12416524425) (lf 1892455) (lf 138548935098396) (lf 12416524425)) (node (lf 170427658059798) (lf 13577380161132188991568) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 13624254603) (lf 129206375243915) (lf 3359007) (lf 13624254603)) (node (lf 6107144219) (lf 7852466261) (lf 3457383) (lf 6107144219)) (node (lf 15906218155) (lf 66527500754985) (lf 136354072559706) (lf 15906218155)) (node (lf 172627352502314) (lf 1666395090623021106) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 5301723147) (lf 1695823) (lf 3244331) (lf 5301723147)) (node (lf 1812127759) (lf 12691760790363645214744) (lf 3178869) (lf 1812127759)) (node (lf 7583703081) (lf 1630362445917470794) (lf 138555109113976) (lf 7583703081)) (node (lf 4094042145) (lf 136905641320629) (lf 4094042145) (lf 4094042145))) (node (node (lf 7674638256168252833928) (lf 62127843434569) (lf 3408193) (lf 7674638256168252833928)) (node (lf 1482925) (lf 119860996178076) (lf 3441023) (lf 1482925)) (node (lf 7852171315) (lf 68727060930605) (lf 7852171315) (lf 7852171315)) (node (lf 127007486189767) (lf 16712007864) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 1204359) (lf 118211393151111) (lf 1711438235534524476) (lf 1204359)) (node (lf 12013723795) (lf 114912858284177) (lf 3293509) (lf 12013723795)) (node (lf 1324114368224616454) (lf 6376054863) (lf 138548129792016) (lf 1324114368224616454)) (node (lf 16443154611) (lf 139104127639757) (lf 16443154611) (lf 16443154611))) (node (node (lf 92919001391241) (lf 1663051) (lf 3195139) (lf 92919001391241)) (node (lf 118207768879239) (lf 133605361361107) (lf 3391835) (lf 118207768879239)) (node (lf 7181000715) (lf 128108608643271) (lf 131955220676686) (lf 7181000715)) (node (lf 991289) (lf 132506789224625) (lf 991289) (lf 991289))) (node (node (lf 13624369291) (lf 981897982156300426) (lf 3522847) (lf 13624369291)) (node (lf 745499) (lf 1761367) (lf 3391851) (lf 745499)) (node (lf 1450155) (lf 132506789404841) (lf 1982578) (lf 1450155)) (node (lf 499765) (lf 133605831098546) (lf 499765) (lf 499765))) (node (node (lf 9731956871) (lf 12322848423038629232654) (lf 3424567) (lf 9731956871)) (node (lf 1318945) (lf 1558297154224209946) (lf 3424633) (lf 1318945)) (node (lf 16174686353) (lf 129758144512202) (lf 16174686353) (lf 16174686353)) (node (lf 1441222253261226016) (lf 1117027414004367540) (lf 1441222253261226016) (lf 1441222253261226016)))) (node (node (node (lf 1543626759) (lf 1035941177416278150) (lf 16980484285) (lf 1543626759)) (node (lf 14161436819) (lf 1080978823360118984) (lf 3440975) (lf 14161436819)) (node (lf 3825541159) (lf 63229100089443) (lf 136349643374616) (lf 3825541159)) (node (lf 16443220149) (lf 139104396091565) (lf 16443220149) (lf 16443220149))) (node (node (lf 1138699) (lf 58829979607051) (lf 3350935) (lf 1138699)) (node (lf 720660063086346376) (lf 133605092909203) (lf 3514795) (lf 720660063086346376)) (node (lf 128654404575370) (lf 127558852821158) (lf 119861129461846) (lf 128654404575370)) (node (lf 136901614182553) (lf 132506722107568) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 112709673787531) (lf 14027432139) (lf 3260709) (lf 112709673787531)) (node (lf 119857170497674) (lf 14430126278) (lf 3375473) (lf 119857170497674)) (node (lf 1400975) (lf 136905372803241) (lf 131956831289446) (lf 1400975)) (node (lf 8389107757) (lf 66528306159669) (lf 8389107757) (lf 8389107757))) (node (node (lf 13892706439) (lf 114363102478534) (lf 3359035) (lf 13892706439)) (node (lf 270353) (lf 16980336853) (lf 3375485) (lf 270353)) (node (lf 434227) (lf 129207784521898) (lf 434227) (lf 434227)) (node (lf 1745101) (lf 13872528070710125199448) (lf 1745101) (lf 1745101)))) (node (node (node (lf 4765048839) (lf 7047028807) (lf 8658067577) (lf 4765048839)) (node (lf 1237015) (lf 63228026216531) (lf 3342673) (lf 1237015)) (node (lf 15637749927) (lf 15705358563) (lf 126454307012636) (lf 15637749927)) (node (lf 170428060811302) (lf 1135039063399170220) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 2885902347) (lf 113813212455051) (lf 3547567) (lf 2885902347)) (node (lf 1269787) (lf 1744981) (lf 3359079) (lf 1269787)) (node (lf 4094042157) (lf 66528037642343) (lf 126458467762266) (lf 4094042157)) (node (lf 4094058523) (lf 1666395641519816786) (lf 4094058523) (lf 4094058523))) (node (node (lf 1171471) (lf 15906513101) (lf 3211559) (lf 1171471)) (node (lf 2214813719) (lf 66526426882133) (lf 3391859) (lf 2214813719)) (node (lf 3288702993) (lf 1117024664621220008) (lf 138554169589866) (lf 3288702993)) (node (lf 103915929829532) (lf 13724936103172250435636) (lf 103915929829532) (lf 103915929829532))) (node (node (lf 7674638247921714299016) (lf 113813011087502) (lf 3522875) (lf 7674638247921714299016)) (node (lf 160532187676712) (lf 16980336797) (lf 3359103) (lf 160532187676712)) (node (lf 7717937171) (lf 62129722712109) (lf 7717937171) (lf 7717937171)) (node (lf 56630687899719) (lf 16712106216) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 11208417415) (lf 13490512009) (lf 1056889) (lf 11208417415)) (node (lf 188423) (lf 12470512453668838203410) (lf 3490135) (lf 188423)) (node (lf 15637881001) (lf 1612345848116297798) (lf 119860592590926) (lf 15637881001)) (node (lf 1515577) (lf 13577380161132188991536) (lf 1515577) (lf 1515577))) (node (node (lf 10403045515) (lf 129207314800843) (lf 3408159) (lf 10403045515)) (node (lf 221203) (lf 1745107) (lf 3506535) (lf 221203)) (node (lf 12685025453) (lf 66528037642313) (lf 138553095848026) (lf 12685025453)) (node (lf 172627352502298) (lf 134706483716307) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 5301723143) (lf 43435743043599) (lf 3309867) (lf 5301723143)) (node (lf 1288081172622163990) (lf 12691900403601361141784) (lf 3277173) (lf 1288081172622163990)) (node (lf 7583703057) (lf 1630362445917470762) (lf 7583703057) (lf 7583703057)) (node (lf 3825606689) (lf 139104664576213) (lf 3825606689) (lf 3825606689))) (node (node (lf 5570224147) (lf 12396716465226405969936) (lf 3440961) (lf 5570224147)) (node (lf 12081004712) (lf 138552693850268) (lf 3473791) (lf 12081004712)) (node (lf 7852204085) (lf 13429788193594314162220) (lf 7852204085) (lf 7852204085)) (node (lf 113812943986823) (lf 136905574121656) (lf 113812943986823) (lf 113812943986823))))) (node (node (node (node (lf 1204363) (lf 127007486173319) (lf 1711438235534458940) (lf 1204363)) (node (lf 14161207443) (lf 132505178595473) (lf 3244363) (lf 14161207443)) (node (lf 15503515783) (lf 778327) (lf 85772107743256) (lf 15503515783)) (node (lf 12685090997) (lf 139104127639725) (lf 12685090997) (lf 12685090997))) (node (node (lf 110511187435657) (lf 50033081294923) (lf 3227907) (lf 110511187435657)) (node (lf 83573018345606) (lf 133604958691475) (lf 3490139) (lf 83573018345606)) (node (lf 1342130966025822218) (lf 128108608413863) (lf 133054732320846) (lf 1342130966025822218)) (node (lf 8120639541) (lf 132506990739664) (lf 8120639541) (lf 8120639541))) (node (node (lf 13624500363) (lf 1053962173263995018) (lf 3178789) (lf 13624500363)) (node (lf 120407060603027) (lf 12617996333166656798742) (lf 3457387) (lf 120407060603027)) (node (lf 11879669903) (lf 136904835915977) (lf 2031736) (lf 11879669903)) (node (lf 499757) (lf 2007157) (lf 499757) (lf 499757))) (node (node (lf 113809185431687) (lf 114912858300615) (lf 3473719) (lf 113809185431687)) (node (lf 270365) (lf 12765570287405265141786) (lf 3449251) (lf 270365)) (node (lf 132503030833297) (lf 129758144512170) (lf 132503030833297) (lf 132503030833297)) (node (lf 178126521466952) (lf 1135041812513849524) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 2617368583) (lf 1035945575462789254) (lf 139104597409980) (lf 2617368583)) (node (lf 86321931657363) (lf 941365585509941392) (lf 3457359) (lf 86321931657363)) (node (lf 3825606697) (lf 194620672491619) (lf 138548666662936) (lf 3825606697)) (node (lf 3825623079) (lf 132507057627309) (lf 3825623079) (lf 3825623079))) (node (node (lf 1812062219) (lf 12175328519691929477130) (lf 3449251) (lf 1812062219)) (node (lf 828750302635278484) (lf 133605361344659) (lf 3260771) (lf 828750302635278484)) (node (lf 1417261) (lf 127558852591782) (lf 1753174) (lf 1417261)) (node (lf 101716906541208) (lf 1085497268139327664) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 95118293082253) (lf 1679563) (lf 3309861) (lf 95118293082253)) (node (lf 1286173) (lf 14430126230) (lf 3457393) (lf 1286173)) (node (lf 1368207) (lf 132506789159081) (lf 138553901154406) (lf 1368207)) (node (lf 8389107741) (lf 68727597867093) (lf 8389107741) (lf 8389107741))) (node (node (lf 1187857) (lf 936862535504150670) (lf 3391803) (lf 1187857)) (node (lf 2214830097) (lf 14698586269) (lf 3391869) (lf 2214830097)) (node (lf 7717953587) (lf 1941613) (lf 7717953587) (lf 7717953587)) (node (lf 14228750536) (lf 13872528070710125199416) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 13355786375) (lf 7047094345) (lf 8658067569) (lf 13355786375)) (node (lf 204823) (lf 50033618214931) (lf 3162451) (lf 204823)) (node (lf 12416589993) (lf 16242229475) (lf 128653330300956) (lf 12416589993)) (node (lf 170428060811286) (lf 1974385) (lf 170428060811286) (lf 170428060811286))) (node (node (lf 5033385995) (lf 129207314784459) (lf 3383707) (lf 5033385995)) (node (lf 237595) (lf 5973385299) (lf 3408231) (lf 237595)) (node (lf 11879686315) (lf 62129454243913) (lf 128657491050586) (lf 11879686315)) (node (lf 4093992987) (lf 1666395641519816754) (lf 4093992987) (lf 4093992987))) (node (node (lf 1140973579) (lf 1941709) (lf 3309863) (lf 1140973579)) (node (lf 2214813711) (lf 66526426882121) (lf 3424627) (lf 2214813711)) (node (lf 7583703085) (lf 1925227) (lf 138554572243056) (lf 7583703085)) (node (lf 4094107697) (lf 139104933028083) (lf 4094107697) (lf 4094107697))) (node (node (lf 7674638256168252850316) (lf 1712209) (lf 3350935) (lf 7674638256168252850316)) (node (lf 1417385) (lf 16980287645) (lf 3383707) (lf 1417385)) (node (lf 133602810945683) (lf 68726792478765) (lf 133602810945683) (lf 133602810945683)) (node (lf 56630687948871) (lf 136905574121656) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 13355901063) (lf 15638077641) (lf 1056881) (lf 13355901063)) (node (lf 5838659591) (lf 120410953392339) (lf 3211609) (lf 5838659591)) (node (lf 15637749897) (lf 1612345848116297766) (lf 1687630) (lf 15637749897)) (node (lf 466997) (lf 13577380161131920359472) (lf 466997) (lf 466997))) (node (node (lf 11476787339) (lf 120410416439435) (lf 3440927) (lf 11476787339)) (node (lf 6107127827) (lf 16443416787) (lf 3539303) (lf 6107127827)) (node (lf 15906250925) (lf 13282196226605859799080) (lf 1884262) (lf 15906250925)) (node (lf 172627352436762) (lf 134156727894226) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 9961593089371192508422) (lf 12322848423588720623686) (lf 3211569) (lf 9961593089371192508422)) (node (lf 1288081172622163982) (lf 1794139) (lf 3342709) (lf 1288081172622163982)) (node (lf 11216124826914660876304) (lf 1630361895557480490) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1441222253529727024) (lf 139104933028053) (lf 1441222253529727024) (lf 1441222253529727024))) (node (node (lf 5570256915) (lf 132505178595533) (lf 3522881) (lf 5570256915)) (node (lf 1368103) (lf 6376087639) (lf 3506559) (lf 1368103)) (node (lf 7852236853) (lf 139104396091627) (lf 7852236853) (lf 7852236853)) (node (lf 127008023060679) (lf 2072701) (lf 127008023060679) (lf 127008023060679))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x157613a821904e1 0x10ea25ac4f70969 0x151a21dc47909ee 0x11e22afc53f066a) (w 0x31406e456189ee 0x159614082708ac7 0x139223fc43508fd 0xcaa23ec47d09ce)) (q (w 0x31429a44e58626 0x15a627f84128acf 0x15b6221856b8866 0x13d4209456f81c2) (w 0x15ce2718571886e 0x113a236c4f708d9 0x79c07a84850956 0x15de21884ba8aeb))) (q (q (w 0x6413945798646 0xa0414281ee8af7 0x111621a84448503 0x15f620984350a01) (w 0x37a2bfc0a505a5 0xc0c2994581818a 0x161607685028b07 0x77a2c3c1a50329)) (q (w 0x86416945898396 0x6060c081788b17 0x163609c813b081d 0xe9a2c7c46d08f1) (w 0xdfc1b2459186fe 0x16561a583f48b27 0x123a21bc43709d9 0x12b4248448f89a2)))) (q (q (q (w 0x10be21784648923 0x119627784f108f5 0x11ca23dc4f70945 0x13c423744738866) (w 0x11ce23984a68947 0x15222cbc4190a91 0x13ec209459985ea 0x15f62be846a89f7)) (q (w 0x11e4230c4f708c1 0x126e273849a8b37 0x10fa2cec2c7087e 0xbc40f7443f885e) (w 0x168627884ee8b3f 0x151a219c4330885 0x10b42284443834a 0xf5c1fc442d81ea))) (q (q (w 0x168e1eb83c088a3 0x9ca2d2c4f10949 0xf5c1fa45a783f2 0x16ae24784408b53) (w 0x151a2d6c41b0a8d 0x72428d45af883a 0x158427a45b18396 0xc8227ac41303c6)) (q (w 0xc1c2974561866a 0x16d618685408b67 0x2e429945b78a8a 0xe241b440b98a26) (w 0xb3a1b4c2330252 0x12b427f42a38546 0x13fe2d685428713 0x88a267c431099d))))) (q (q (q (q (w 0xdaa2d6c2830686 0x130a2dcc1390282 0x139c26b44c389ee 0x16ee126824689af) (w 0xe4a27bc4f709a5 0x11940f045bd84aa 0x130c2764465880a 0x13c423144c386b6)) (q (w 0x10dc26945bf89aa 0x134e08e8222886f 0x10822e0c4e307e1 0x3d4000844709d2) (w 0x135627884d48b87 0x22a9c1a50aa5 0x83a210c4230842 0x108e13a82710432))) (q (q (w 0x14360d181a50a19 0x11d22e2c28303dd 0xf242024435886a 0x171e23684ec88eb) (w 0x9d2218c43108cd 0x87c1474467847a 0xdb22e4c3a90756 0x17022e5c03f0082)) (q (w 0xdfc1b345c1866a 0x173e184851e8b9b 0x167a2e8c583047a 0x13a4223459f85da) (w 0x167a24bc0f5092e 0x134426345d383f2 0x10c621884ba898f 0x131225dc1730379)))) (q (q (q (w 0xa0c13944c589e2 0x1756186835e89a3 0xe9a2ebc4350375 0xf2429545d98686) (w 0x177611e82ea8bb7 0xfd22efc371080d 0xaf40f745e18666 0x179615482ea8bc7)) (q (w 0x9d225cc4e70971 0xf413844e78406 0x17a604182ce8bcf 0xe9c1d5811906a5) (w 0xfec0c583e68bd7 0x4741a845ed87ea 0x101a2f7c3f507f2 0x170a261c4110986))) (q (q (w 0xfa22f8c16d02e2 0xb3a0c6c40b031a 0xb041df440b8552 0x9b22fac2a50be7) (w 0x4741fc45f7847a 0x93c17545f987ea 0xca619483168bf7 0x13e22fec4f10879)) (q (w 0x104c17085ff8b4a 0x180e18983be8c03 0xaa302c2570725 0x46c00bc017043a) (w 0x8761a083ac8057 0x104a252c5fd0949 0x15ac25344fd89fa 0x11602285e68ad7)))))) (q (q (q (q (q (w 0x136227cc4f90825 0x179e25383b5095a 0xd92014c11b0051 0x17f6119811b870a) (w 0x3722bec57d032d 0x10fc0cb46078ada 0x2842ce80dc8c13 0x182e02580488b3b)) (q (w 0xb1c20983890939 0x15b62b685628713 0x13bc278c4f109f1 0x17862f0831c89df) (w 0xe2224ec4ad0939 0x10d428043898142 0x101a306c4130382 0x183e0e781bd0b8e))) (q (q (w 0xb3a235c48108d5 0x9b2240c2cd003e 0xb32308c2710036 0x83a309c481041a) (w 0x37230ac26d0c22 0xcd418e46178142 0xcb408983fa8c33 0xaf415841138692)) (q (w 0xcb4010820a8c37 0xcc230fc32b0c3b 0x13c42374207840e 0xfd2278c1bf08df) (w 0x16e40ea46218682 0xb460f882d083ab 0x1852311c02300e5 0xf1c2f746258466)))) (q (q (q (w 0x18a6185831c8c4f 0x79a315c0c505c9 0x6141f44485890a 0x129a1f4c3bf078a) (w 0x2840cb44a7895a 0x11be23781bc895b 0xd9c1b280470489 0x104c2ff82e28c5b)) (q (w 0x97a317c0bb0bff 0x80c166463183ee 0x18d61a083a68c67 0x63231bc05901bd) (w 0x28c151418d8582 0x16b60fd85ac8547 0x22b1c3030ac5 0x10ac00044298852))) (q (q (w 0x109621280008857 0x3d2000c4270001 0x112407a4427888e 0x112622580f4888f) (w 0x3d2225c44d01e9 0x120c0f340f5889e 0x104e280841283cf 0x1162226c4e908a5)) (q (w 0x13ac212444f89d2 0x111e2758446884b 0x20f3c4eb03cd 0x1384224400189c2) (w 0x114e26584ae8893 0x10a2225c4cb0895 0x12ac24244298956 0x10ae23b842a88b3))))) (q (q (q (q (w 0x185a23bc4190b11 0xc1c1c44483860e 0x121612783648713 0x116616b82d508b1) (w 0x18c2255c24f0bc5 0x75c1f744af8452 0x1684271839d0806 0x13f427c8571099e)) (q (w 0x133e0e481e08997 0x1386158808d0781 0x17aa274c2570755 0x15c423c44eb8716) (w 0x16260e581bc8a03 0x185e0e480b70379 0x17ca318c2310c29 0xafc1e245f3857a))) (q (q (w 0x10412346398782 0xe4a31dc27304da 0x18f61d383ad027e 0x79231fc3d90c41) (w 0x10ac24c46418a02 0x191614883c28c87 0x171c0df464782d6 0xb8425384bc8b8f)) (q (w 0x12f611481f7063a 0x9ca280c50103c1 0x19260208003041e 0x782325c615048e) (w 0x4ec1ca464d8876 0x19461bf862c8c9f 0xdee1bd83790ae9 0xfe2329c291059d)))) (q (q (q (w 0x195e0ce8655878e 0xb8232cc1cb09e9 0x8a430045e78bce 0x1216242862c8c03) (w 0x196e17b82f903dd 0xb4c16680870565 0xcaa32fc1ff0cbb 0x198e0ff86618686)) (q (w 0x18b2332c1ff0655 0x8641d3466783d2 0x87c1d446698436 0xc4c1f4466b8756) (w 0x19b6189836487d3 0xf4e1f8817d07a5 0x19be1ee82a1077d 0xcba1e9c3d307d9))) (q (q (w 0x20414d43ed83fe 0xd9214dc3b7076a 0x1792338c381046e 0x86c19646738192) (w 0x93c31646758662 0xb4a33bc3130cda 0x19a416642098412 0x11e40f2467986fe)) (q (w 0x6a40ad81de8cf7 0x10141e883cf06f6 0xde41cd437b880e 0x86432e437984f2) (w 0x7ac32f43cf83d6 0x194e04a865287a3 0x197e17982ef03dd 0xd941b682570c9d))))))) (q (q (q (q (q (q (w 0x112422d81268c9f 0x116e08b83fa8893 0xd9233ec1ff05a5 0xd2c0f7467f8702) (w 0x1a0e1a3832a8d03 0x17b2332c3470cc9 0xd0431086858582 0x101432b81e08d0f)) (q (w 0x72c0f046578396 0x1a2e0e581e28d13 0x41208dc2370235 0x116c1d4445588aa) (w 0x121222dc37f069a 0x3e41f3448586fe 0xeba346c5ef06a2 0x94c0f7468f82ce))) (q (q (w 0x1a4e1c6840e8d23 0x1992270c4e1077d 0xf8c1fc46958626 0x57c223845e8d2f) (w 0x8142bd82d282bf 0x7ac1ef85ee888f 0x15ee34283f488bf 0x167a342c15b0859)) (q (w 0x174c1664699868e 0x1a6e11e864e8ba7 0x1a760f581f90cb9 0xdb434fc03f04e1) (w 0x8cc33f46a18482 0x1a8e0f582fa8cff 0xc7a342c1570d09 0x382352c33b0202)))) (q (q (q (w 0x90413846a78142 0x1aae1ec83be8d53 0x17122b2c2330ac9 0xd2c31e45c584fe) (w 0xb3a356c1ef0506 0x7a431246af855a 0x1ac608b83ac8c4b 0x103a359c3150be5)) (q (w 0x158a35ac3ab027a 0x42c22a46b78142 0x1ae60c1817888ab 0x18f21f8c57307e1) (w 0x7c4118831d0666 0xd7a2b9c27304e2 0x6b41fd46bb824a 0x1a0a1a4c3490d7b))) (q (q (w 0x9540f7468383f6 0x7e415682cc8d7f 0x17062b885c08d83 0xb32239c473037d) (w 0xfd2361c2a903f2 0x1b1e1d386c58812 0x10c418e46c98696 0x1b2e05d82e28863)) (q (w 0x22366c44307dd 0xb4a00ec01d010e 0xc4c1b646cf840a 0x2f4060842a8da3) (w 0xac08f83fa8da7 0x5241974017802e 0x1b5603582748057 0x422194c3b10651))))) (q (q (q (q (w 0x4f41d54115822a 0x160c15585e88daf 0x4842e345e98b66 0x1afa2e3c36b080a) (w 0x17de2fb83650b16 0x1afe2e786cf0b65 0x9ca367c0830011 0x16ca36cc20500ce)) (q (w 0x1a342f646db859a 0x1afe00c86be8d1b 0x240f782550d41 0xd942d9820503f2) (w 0x22350c5d10b9e 0x17dc13a8019007e 0xa7c18b836d0d42 0x17442e982ab0552))) (q (q (w 0xfe2c185cf0b66 0x1afc2e9c06b0011 0x16fc0cc45f784ea 0xfec1e3819d076a) (w 0x18cc2d943b587ea 0xf1c2e346a18b9e 0xf141e181cf062a 0x11428980090112)) (q (w 0x2d42a482530cbe 0x8c42fd82570b3e 0x7e410286a10822 0x160c2d985cf0db6) (w 0xdac1b7860e8b8f 0x20c0b580090086 0xb3c1e180b50a26 0xb042f2854905de)))) (q (q (q (w 0x1a8420885d1007e 0x171c0f78583040a 0x16cc2e786db03f2 0x1a842e381ef0d66) (w 0x16cc2e786db03f2 0x15dc2b98542807f 0x6f4261847106e2 0x173c05b8173039e)) (q (w 0x16dc2a085450b06 0x9ac13385490a7e 0x144c04182eb044a 0x7e42cf82ef059e) (w 0x81400486a1007e 0x16cc2c185cf0db6 0x10140e7851284d7 0x1524208847185de))) (q (q (w 0x16cc2e781f90b3e 0xc7425b85a10b06 0x7c401f85b70666 0x1954350853f0db6) (w 0x4240a844c387f6 0x144a2e3c1210ae7 0x6fa2fdc0b705de 0x12fc21a835d0802)) (q (w 0x171a200c4b7098a 0x10040358271074a 0xccc08e831d0bde 0x173c2c1823f0a7e) (w 0xfc2bd4401878e 0x173c36d81f90b3e 0x11c225fc5830b66 0x100418e84b70b42)))))) (q (q (q (q (q (w 0x130c2fd84bf0666 0x150410281f10822 0x1a8429f803f0b6e 0x7e4135859f0a92) (w 0x16cc2c185cf0db6 0x5bc19d849684d7 0x6f418e829b0246 0x10d425a84f7037e)) (q (w 0x144c27984ed039e 0xc1c20882ef08e2 0xf2415a858305be 0x15242fd826b0a8e) (w 0x160c2a085b70b3e 0x7e40f886a10a7e 0x15142d985cf0db6 0x10c367416f807e))) (q (q (w 0x17441b682eb059e 0x1b6c102858302de 0xfc18b85cf0b66 0x17a4004403f8d42) (w 0xbac1028253008a 0x7e401f81ef0462 0x16cc2c185cf0db6 0x18442e98270807f)) (q (w 0xfc17485cf0556 0x17da0b7c5b30b06 0x5bc12981ef03f2 0xfc155829f05d2) (w 0xfe2d985cf0b06 0x1a420b7c0850011 0x5e20e7c2eb057a 0xf141df8231830a)))) (q (q (q (w 0xa6e2dd827284d7 0xf1214fc3770805 0x6141e242eb8552 0xf120c2c2a9077e) (w 0x616154818502f2 0x2ba101c20305a5 0x87c1fd42a9811e 0x9c410c81ce8677)) (q (w 0x7fc0f741cf84ea 0x103c12b82fa8803 0x8941b7836a8823 0x125e0b9819488e3) (w 0x134225ac21b05a5 0xd0419641fd83fa 0x12fe1868536896f 0xe9a261c30d076d))) (q (q (w 0x6041fc44d18696 0x13ce1e083bf011a 0x9441b644f787ae 0x7dc131458386ce) (w 0x39403d85848b67 0x72c2eb84128b6f 0x82e33a820a8b77 0xf922e3c3130659)) (q (w 0xe1c1b343e58582 0xdfc1d445cf8252 0x175e114825e8ba3 0x103a293c5db0a4d) (w 0x95c1c845db87ae 0x17a61e386448723 0x29a1c8c391081d 0xbea2fbc2cf0902))))) (q (q (q (q (w 0xb0432d82530b3e 0x183e1c1836a8bf7 0xe72147c1ed051d 0x9c0564611866a) (w 0x17ee2fd840e8c8b 0xfd232ac3410751 0xd3435846a187c2 0x1afe1ef85f88d67)) (q (w 0xb92367c37f081d 0xa2c0f746db8452 0x1974002820c8dbb 0x15e427e46df8566) (w 0xb642854579861a 0x86c30942d98a8e 0x21411846e1859a 0x18e415082cf077e))) (q (q (w 0x1b8e04880b28463 0x88405946e58356 0x106434546e786a6 0x18ae181862a8d17) (w 0x11d2374c28309a1 0x105c2ef4475882a 0x4a6094860e8bbf 0x18da257c301095d)) (q (w 0xc0c2c043098612 0x183e18386a68b03 0x1192318c1e90c61 0xc1425e44658832) (w 0x132e20a84ca897b 0x18021bcc41706f1 0x106432c46018602 0x16ee20c85ba8c6f)))) (q (q (q (w 0x17e000843900bd 0x32e00180050195 0x10e627283130c39 0x73a30ec30d063d) (w 0xc9c08a4659847a 0x83416940218042 0xc9e0238422822b 0x1a9e1b385830729)) (q (w 0x14a105c20b0661 0xf94349405384b2 0xcc617482cc84b3 0x1a3215fc2bf07cd) (w 0xcd41f743e58582 0x1a361ef83f887cf 0x11d225ec2950979 0x13bc23a4437886e))) (q (q (w 0x17a42024415882a 0x15c425384ed05c6 0x5cc0cb44ef8ad2 0x10c02385e48bd3) (w 0x12f618684bc8d27 0x14ca375c3d707ed 0x1422376c51f0452 0x140a284c0a1012e)) (q (w 0xa1c1d640e981d2 0x1bc605081988ddf 0x3d2379c16f059d 0x220bec10d02fa) (w 0x1bde05186f5814a 0x1c00181ab014d 0x165c1f085ae8df3 0x7dc114854a8df7)))))))) (q (q (q (q (q (q (q (w 0x1902131c26304c2 0x11cc172454b834a 0x50c09f807688e7 0x1bf620c84068c83) (w 0x412083c107040d 0x15413942078026 0x1c06263835c8dff 0x1c0e031823f04e1)) (q (w 0xfda382c0c10841 0xc4c08947078682 0x1c2e0d583f88e13 0xdaa2ddc03f0b75) (w 0xac2386c381046e 0x1082158c3c50c72 0xd142e8470f813a 0x1c4e335859e8e23))) (q (q (w 0xf5238ac3d70bf1 0x113421342b98572 0x11360b9846e87ab 0xcfa1f3c41b07cd) (w 0x85618f8323042a 0x109c18fc0bd0e09 0x1c1604c870e867f 0xeea387c38b03dd)) (q (w 0x13da15cc3b70572 0xf341db47178626 0xc3e25880f5061e 0xeaa046c08d02f1) (w 0xc4c105471986fe 0x172c02181ce8e37 0x4fc1b545cb86da 0xe3c340471d826e)))) (q (q (q (w 0x1b721c7c3ab075a 0xe3e1c782898512 0x103a36ec04f00ed 0x176238fc18b030e) (w 0x92c1be45d98516 0xd0c14583ac8497 0xe461f0839086fb 0x792390c4c10429)) (q (w 0x1824241472382b2 0x67c21346098142 0x50409e86548e4b 0xd340b483ac827b) (w 0xf843854141850e 0x1c9e0b5846e8e17 0x14b2394c34107f5 0x6ac07e452d8142))) (q (q (w 0xa1c0b386dc8e57 0xe1c0e985da8dbb 0x1cbe04880ae8e5b 0x1cc60b4834f0ddd) (w 0xfe2399c04b00e5 0x2b239ac1ab07b6 0x69428c47378586 0x1cee0d285288e73)) (q (w 0x1cf60b982950775 0xb9a39fc38b0c69 0x3f2061c0c3045a 0x46608c8137826e) (w 0x1d0606f84a50db5 0x14f23a1c5810a79 0x8dc3274745818a 0x14e0a180528e8f))))) (q (q (q (q (w 0x175a0a1c3050b65 0xc0c06143058602 0xc0e20d86108187 0x167212cc0fb04b1) (w 0xbfc1314307860e 0xbfe20f837a84c7 0x152a180c3010db5 0x59c1c7437b883a)) (q (w 0x152e3388746871f 0x3f2147c1eb051d 0x2ec29a459d8276 0x51c13845b38a2a) (w 0x191c365414786d6 0x11ee236847b037a 0x1aa22ebc2c10785 0x9c32d461180c6))) (q (q (w 0x1aa601380728c8f 0x45615981eb0229 0xb3a023c0470d3d 0x6a43914115822a) (w 0x13ae27581ee8353 0x9b40f482510bd5 0x103438942518c76 0x22404583c484db)) (q (w 0x22e14387028113 0x83234fc2a1059d 0xac1d646cb8436 0xf942f7402b8686) (w 0xb0431985ee8687 0xfc2b843e5857a 0x6c00c82d28ae3 0xfc06282e28037)))) (q (q (q (w 0x142a36dc56b05c7 0xfc31b40e981d2 0xc0401f856a8c6f 0x141e07585068ad7) (w 0x13ba0dbc1b70bbd 0x1882277c03f0e4e 0xa4436d470387b6 0x72c06284ee8e27)) (q (w 0x94c27444ef8b2e 0x13be277853289d3 0x1c8e127871d09d1 0xb4a277c4ef0a91) (w 0x2140c044018802 0xfd419283be8e4f 0x6e00d86228e8f 0x15fa283c0e70a0d))) (q (q (w 0x39c289457f8402 0x1504376862a8c47 0x9ac04283c48c57 0x16943154749859e) (w 0x14cc01f85af09f2 0xdf60b2837c8c57 0x1d2e04780a30159 0xbea3a6c37f0cd5)) (q (w 0x19dc18982570cde 0x102438986028e9f 0x180e01f84ef0cee 0x109a33bc1e90d45) (w 0x18bc28941a7834e 0x19dc3098291007e 0x18be31584ef0e9e 0x19e633c829105c5)))))) (q (q (q (q (q (w 0xb340f886290e91 0x150c2af82e30522 0x13ec25384b90cf2 0x196c301853f0ad2) (w 0xfc31584ef0c5e 0x782301c5af0a66 0xd042a18623083e 0x6f40b585a3062a)) (q (w 0x11ec2548479086a 0x144c05d81c90602 0xf5c2a085330a3e 0xfd4228819d007e) (w 0x12a6277860307ae 0x1b841e082ad0301 0x12a432d8347062a 0x180c1eb83f508a2))) (q (q (w 0x61c0ea44a989de 0xf5c33b84110956 0x1b6a0eac2bd08a2 0xfc2998543083e) (w 0xa440ea865b0696 0xfd425487170dc2 0x756277860307ae 0x11ee01f80bb08f5)) (q (w 0x1402254c03f09e9 0xaf430944ab807e 0x13d615e85d689df 0xb42280c03f0e81) (w 0xfc27d42d18522 0xdee01f837a89f7 0x1b7a2ebc03f0bfd 0x17fe0ea861309de)))) (q (q (q (w 0x542293c5270a51 0xfc06e460381fe 0x38601f80e081bb 0x38a06fc03f01bd) (w 0xfc17240e3807e 0xb8601f82e085cb 0xb22163c03f058d 0xfc17342c9807e)) (q (w 0x98601f826085cf 0x99212fc03f04bd 0xfc2b74265807e 0x15f601f857c8adf) (w 0x104a265c03f0995 0xfc27c4413807e 0x15a601f856889f3 0x179a27ec03f09f9))) (q (q (w 0xfc30645e7807e 0x181e01f86068c1b 0x10522bcc03f0af1 0xfc2374415807e) (w 0x11ce01f847288df 0x1132278c03f09e1 0xfc2e0444d807e 0xfc601f83f08b83)) (q (w 0x1b1201fc03f0ad9 0x1274163456d8696 0x13841ed80fc8c27 0x11ce05d847289c3) (w 0x12342f984b90c51 0x17da314c22504be 0x98c29845f7800e 0x17dc12342638452))))) (q (q (q (q (w 0x14c61398271041e 0x1884394818b057d 0x6be0c581ae857f 0xa322fbc06304e5) (w 0x12d41a8462b849a 0x18be1c686d686a3 0x87233cc3df0c41 0x1aa209fc635027e)) (q (w 0x1a8e17b865b0512 0xbfa362c4450825 0x104c2b8847f09da 0x1cca36dc4190396) (w 0x15c423c46df80c6 0x168427c41df83be 0xa6e14d82748e27 0x175a170c5a505c1))) (q (q (w 0x18a418b4733852a 0x1d06145859e8c53 0x18223a7c0b70c11 0x1c7c1fc460982e6) (w 0x129625282e68ea3 0x122a2bdc3b10af5 0xec02942e185c2 0x3f2029c27100ea)) (q (w 0xfe41a686fb02c2 0x1bec07e407587f6 0xd2c245c38d07ea 0x3f23a9c5970dd2) (w 0x7bc1c587558e3e 0x1d42cb81170ea6 0xe9c1f986b50b5e 0x45c3a981ef0716)))) (q (q (q (w 0x16bc03a85c50b2e 0xeac1a5870e80eb 0x16bc2e28075075a 0x107c2a140758b2e) (w 0x13fa03ac075083f 0x16e21f2c1eb07ca 0x3f4166862f04ce 0xdfc38f82bd081e)) (q (w 0x165c1ef83f90bf2 0x17a2133c3e50b5e 0x15042a2830d0862 0x6741fa83330a7e) (w 0xb340f8809507f2 0xc5433782bd059e 0x16bc1ef867904ce 0x1d62cb807507ca))) (q (q (w 0x99e2cb83df0b19 0x4b4001806b064d 0x171433c807504ce 0x99e2d7841f0b2e) (w 0xe2c1a582470c29 0x8741d583ad008e 0xf960c380fc864f 0xc9c20f443187f2)) (q (w 0x1d42cb814504ce 0x17e421842678b5e 0x1634218c40f064f 0x7bc31a86248b1b) (w 0x1632312c6e90b8a 0x1d42d7862507be 0x99c2cb841f06fe 0x314304854484cf))))))) (q (q (q (q (q (q (w 0x1a342f9819d0b0a 0xc5429980750a5e 0x9fc0f786790b2e 0x16362d782830b2e) (w 0xe940c080050ae5 0x116c1fa83c304d2 0xc5c1b582bd0d1a 0x19e42c685cd06fe)) (q (w 0xa0c13f81ef07be 0x60613385af0b2e 0xeb41c5834b0c95 0x9a638c83ab043a) (w 0xe962cb862f07c9 0x9a41d083f3081d 0xf9424583a687cb 0x1acc2cb8075074a))) (q (q (w 0x1ba21d2c5af0302 0xe841fd43f38ada 0x173412782468917 0x18d430a83170c92) (w 0xe94228848b0dd2 0x1d42cb818104d2 0x1d620f82670b5e 0xfea0c0c3f30b3d)) (q (w 0x6042cb42678d66 0x6ac1fe43a5883e 0xe9403a43f38df6 0xa1c20f40758b5e) (w 0x1bec3a843a580ea 0x165c1d5816701fa 0x1d420f8141074a 0x1a4029448b8b5e)))) (q (q (q (w 0xfd438580170742 0xdfc20480fd0c76 0x196c245838d0716 0xe942cb87530302) (w 0x16bc03a841f0282 0x3f2029c51f002f 0xb8412f407582ce 0x91212fc1f7052a)) (q (w 0x1c7c1fe4245800e 0x19aa170c5970df6 0xd2c2f143a582c2 0x19421fec5af083e) (w 0x5c2cb8365049e 0x9842d58308849f 0x13461c684d08917 0x4a61bf81290861))) (q (q (w 0x4a432883330c51 0x4a633c83df0ba2 0x8a41df825f0a89 0x7dc0948541062a) (w 0xf7c33c82bd0a7e 0x165c13b82530512 0x59429985af002e 0x12f42a24129883e)) (q (w 0xc540f782bd077e 0xccc1a584090a82 0x13a41d587190a7e 0x165c094821d075a) (w 0x107c0b285330b5e 0xff2094c0590a06 0xeb41d586e10716 0x107c00b8597043a))))) (q (q (q (q (w 0x19e4277425f8b5e 0x59412f828b0512 0x165c29780590a06 0x4a42d7841f002e) (w 0x97e1a583ac8253 0x594176859f0512 0x165c09480590a06 0x7ba094c5af083e)) (q (w 0x107c17882ed0d92 0x3f21fec5970b5e 0xe8c0b1816105c2 0xea2170c5af083e) (w 0xb842d7841f0696 0xd2c1fe83f50812 0x107c17882ed03de 0x142a170c5970b5e))) (q (q (w 0xd3435e40eb81d6 0x44c22d831887fb 0x1ac2218c34d0b52 0x16a42ff83fb079e) (w 0x14ca1e7c431069a 0x1104247826104c6 0xebc284827701c2 0xfec2048117035a)) (q (w 0xd34094845b0bf2 0x16bc17083cf0862 0x5e2cb8017083e 0x16bc20f83fd01d5) (w 0x1d41d64017802e 0x196c1a5828b07e6 0x5c2d7841f0b2e 0x1d607586230b0a)))) (q (q (q (w 0x45e14a865d0a5d 0xc9a0d6c3f50b5d 0xb9420782250b72 0x10f42a085a506fe) (w 0x196c05c80df0a02 0x107c2cb81ad0696 0x14cc03a81290b5e 0x14042a041ad85c2)) (q (w 0x196c0f780b90e46 0x14cc03a8129083e 0xf8407e83df05c2 0x5c2cb85af035a) (w 0x89408b85e684c3 0x93c334871d0616 0xf1c17085330ba2 0xf8407e840907be))) (q (q (w 0x6b41eb8545002e 0x16bc130834b0b2e 0x3142804017883e 0x4a403a80170a82) (w 0x5e02982e10a66 0xe34029c1610ca9 0x18841f0843101fa 0x45e2b8867a80eb)) (q (w 0x1b1c1a6838d01f9 0x1b1c1a680fc8253 0x6b40b083aa835b 0x1542b741298252) (w 0x25400b85070a62 0x196c15e8269059e 0xe2c0f783a10302 0x4a4385837f0696)))))) (q (q (q (q (q (w 0xf94223871f0d8e 0xf841fc81870b3e 0x4a6363834b0252 0x4a20c0c0170add) (w 0x5c255412980ea 0xa1c0e18585030f 0x1a342e241ad8252 0x6b609481ad033a)) (q (w 0x93e00b84cf0a25 0x17ea130c0170ae1 0x98e07e8283071a 0x98a134c2830cb5) (w 0x17120d6c129035a 0x6b609481ad0d7e 0x1422131c0b90c0d 0x6ac1318095059e))) (q (q (w 0x9a42cf83f9057a 0x5c0d683e10b8a 0x4a414385850506 0x6b61bf85fa8253) (w 0x9361b2824d0c59 0xcaa131c1290a3d 0xc72134c61f0432 0x129c17141f583ea)) (q (w 0x1832141c3bb09b2 0x5c27c42e1802e 0x15a2193c4d505c7 0x5c2be432b802e) (w 0xb221d7c1730717 0x1c4c20143cf893a 0xfce14a860087cb 0xb9c071825d0591)))) (q (q (q (w 0x107e00b84a884bb 0xeaa218c48f09f9 0x8c03c443d850e 0x10cc195406580ca) (w 0xeb2223c0dd0883 0x7c1114345868a 0x116e0a9837a8447 0x6be1fa81af07f5)) (q (w 0xf9225ec4c709f9 0xe421f2c371082e 0x63c10a439181f6 0x105e00b8412842b) (w 0x122a203c713080d 0x10c4257448b80b2 0x5c0ae84a8898f 0x7dc309856889b3))) (q (q (w 0x13e600b84fa89d3 0x69a203c1cb080d 0x78c0f0815502b2 0x56607384ce82ab) (w 0x45a0d3c4bd06bd 0x31429c435f802e 0x69e00b81a6897b 0x18321f2c1cb07c9)) (q (w 0x166c34444fb82e6 0xd8c09645018bd2 0x4ee0a880470276 0xb1c16482b70539) (w 0xd8e0e280f4858f 0x9c413980210275 0x59403486ef087a 0x1b142c0413b850e))))) (q (q (q (q (w 0x71c19f80de8a13 0x111404e819f0342 0x104c2b781170952 0x71421344a9802e) (w 0x36e06d8705037a 0x181c2be831f0e49 0x104c21a85f101b6 0x4ac1b640db802e)) (q (w 0x17406d44138482 0x71c0d0853180b6 0x11e40f181e50952 0x172a254c0170ae2) (w 0x25c01f4539847a 0x15be07886448adb 0x13a22b9c23d0ab9 0x16d429f44e9802e))) (q (q (w 0x130e26185168b03 0xe3a10fc21f0c55 0x5c0ef458d8c7e 0x165e00b864c83bf) (w 0x188a033c06703f9 0xf5c1df41fd85ea 0x16ae20c86888b37 0x152a0d4c41d0351)) (q (w 0x7ac277411b8236 0x13be20c8500883b 0x78a280c0f10d45 0x106c2e041e3802e) (w 0x101e20c84068837 0x195410e858d0b79 0x95e12b85da8833 0x152e0ea855d0cb5)))) (q (q (q (w 0xb322c6c2810db1 0x73414f43bd877a 0x1bb4062848a839b 0xa7e281825b0a66) (w 0x1d1a245c7270785 0x4641d345af87b2 0x160c1c0824d0756 0x936062851c8233)) (q (w 0x15b6299856d0a15 0x150201ec03d0199 0x1b32066c51f053e 0x13fc2a185470abe) (w 0x13fe0d285aa853f 0x16761b2859d06d9 0x156227dc01709f5 0x6fc0e081cb02e6))) (q (q (w 0x144c0778502837f 0x1566121867281df 0x16d61c385b90bb5 0x167618981130b39) (w 0x11222dcc3db09e5 0x6f40dd80350262 0x16862d082e28b7b 0x1cca2e0c0170c01)) (q (w 0x5c27e45cb802e 0x2b22f1c57709fb 0x3f20c4c0b10312 0x58c38845e78e2a) (w 0x17962f281d48be3 0x17ce32a82550439 0x97e0f785c504bd 0x18e2044c3130111))))))))) (q (q (q (q (q (q (q (q (w 0x4622fcc2a10de6 0x5c21841198ce2 0x110622080e28863 0x1642300c2410da9) (w 0x197c0654609835a 0x158a065c1eb0cb2 0x94221dc5ab0876 0x11c02442518b8a)) (q (w 0x18c0228235009a 0x1260ae8116808b 0x136110811f06a9 0x45e35c818d0785) (w 0x7bc10c83bd0cc5 0x16a40f786950c7a 0xd042f9863f0c42 0xb3c24583f8823f))) (q (q (w 0xeaa0c6c2a107b2 0x9fc1198381028e 0x8861a68266828f 0x8ce16683250e91) (w 0x99e2a0856b0a3d 0x12213fc371080d 0xb9a024c01701da 0x129c05f860700fa)) (q (w 0x1d340d642e78ad2 0xc9600b84f0835b 0x97614b809b04b9 0x9d20d6c1ad0e31) (w 0x81611e820500da 0x15f214bc4310609 0x5c30384ab036a 0xd3624c82c6860b)))) (q (q (q (w 0x18da1c0c01707e1 0xe7a0aec15d01da 0x1bba1dec3ef03ba 0x95c2a2448b82ca) (w 0x12ae0c681ee84af 0x101a278c4f70a89 0xbac2a244f786de 0xf161e2854485d7)) (q (w 0xd4c0f5821b04a1 0xeac33585fa83d7 0xc2c1d983c48437 0x2dc28c43538522) (w 0x15a623584168767 0x3f22b5c6af0a89 0x2ca2bec13f0e06 0x1360268355023a))) (q (q (w 0x9ec1cf81dd07e1 0x5c2b884cd067a 0x4760d586968167 0x97219ec0c50b11) (w 0x67c2de40bf817e 0x182a12ec10f02e6 0xc4c2dc406180c2 0x5de0bb854486ab)) (q (w 0x15121edc3db0a89 0xefc2a243c18782 0xf0e1e18544877f 0xc62189c3130a89) (w 0x5c0f243198762 0xace1d882b283cb 0x15121ebc3d70a89 0x5c1f743dd87ba))))) (q (q (q (q (w 0xa86150854487df 0x1512152c2a50a89 0xabc2a242a7854e 0xab61568544855f) (w 0xe721cdc0170735 0x5c201439d802e 0x100e00b840487e3 0x7821ecc3d90a89)) (q (w 0x5c1cf41e1802e 0xc5e1d88316873f 0x1512202c3b10bd9 0x5c1c445718bea) (w 0xfa61f485448713 0x15122c4c3b10cb9 0x19bc2a245ed8c7e 0x139627285448be7))) (q (q (w 0x1a1a1e9c01707a5 0x19b42a245f58762 0xf461d883d08bf7 0x1512303c3b10d39) (w 0x1b0c2a2460b8d82 0x6160c285448c1b 0x15e2279c4f30a89 0x168c2a24579802e)) (q (w 0x10e621c85448b47 0x151212cc3b104b1 0x8c42a245db8bb6 0x184e37585448463) (w 0x1512135c26b0a89 0x5c23746158d26 0x102e205854488df 0x1512228c4510a89)))) (q (q (q (w 0x1c5c2a242b18562 0x189636885448c3f 0x1132314c7090a89 0x5c01f444d802e) (w 0x4561d88114807f 0x15120eac1d50a89 0x11ec2a2462b8e92 0x18d6396854488f7)) (q (w 0xd0a2ebc0170bad 0xec429343438762 0xafe1d882be8a4f 0x1512270c4e10a89) (w 0x16a42a2459b8b36 0x56600b81588b53 0x1512267c017099d 0x5c0aa45c78b8e))) (q (q (w 0xfce00b83f282ab 0x1512263c017098d 0x5c0e644198832 0x152e2a58544839b) (w 0x15122d7c5af0a89 0x16d42a246398d56 0x179e2f385448b6b 0x15122f2c5e50a89)) (q (w 0x16e42a2459d8b3a 0x6fe1d881be8b73 0x15121d8c0170a11 0x15642a245098e2a) (w 0x15b600b856c8ab3 0x1512044c0890a89 0x5c1334117822e 0x6360c6854484cf)))))) (q (q (q (q (q (w 0x15122fcc5f90a89 0x47c2a2463b8d3e 0x8ce1198544823f 0x1512173c01705cd) (w 0x13d42a2463d8e36 0xef600b83bc89eb 0x151200bc0170cad 0x15f42a244ab8956)) (q (w 0x18fe39a85448afb 0x78a1aac3550a89 0x109c0e381b90262 0x11fc0d0819f0322) (w 0x7240c341b9886a 0x15160d1818683c7 0x100a322c1a5030d 0xc343804649878e))) (q (q (w 0x72c1f8464b89fa 0x193619a861c87e3 0x2ba32bc05d01c5 0x6741af465d8586) (w 0x19b60e581868cc7 0x19be29781f10b11 0xe962cf838d0749 0xfea145c28b0d1d)) (q (w 0x19da339c1530cc6 0x188a33bc25903a6 0x19de1d286770cb6 0x86e0b0838d0435) (w 0xf0c042865d0a0d 0xa241ee82bd022e 0x74c0d880ef0dae 0x3dc07d86770436)))) (q (q (q (w 0xa2a077c0e5071a 0x16141c6865b0696 0x196a077c0ef0c46 0x12bc33740f789a2) (w 0x14cc2a0853f052e 0xc5c24284fd091e 0xbdc0e9838d0bb6 0x9dc029826304b6)) (q (w 0x3de1c683a501ee 0x19aa08bc6690cc1 0x3bc2a3865b08b6 0x144207bc38d01ee) (w 0x72422641b183c6 0x130410a82b883a7 0x684225842d09ba 0x4a432841e3833e))) (q (q (w 0x74c28a42158e46 0x12fc0f141d38b66 0x69405d81210b9a 0x72426784bb0376) (w 0x3bc09783ff072e 0x10d423f8173062e 0x13e426b84b9082e 0x2ee1d280f703a6)) (q (w 0x130a10dc30d0a2d 0x103c12c83c7042a 0x86c0f14215871a 0x4e40c385cd034a) (w 0x74c05d82150386 0x5cc27c84b909ae 0x4bc1ff8397062e 0x2ee1d280f701de))))) (q (q (q (q (w 0x14e1c6805304b1 0xeca09cc443049d 0x70c09e84bb0c8a 0x2ec07b80ef00a6) (w 0x782029c417086a 0x151c0d283ef08fa 0x3bc1c683a90666 0xe3431785da8177)) (q (w 0x16d41228178827b 0xbec12d831509ea 0x4f4129826309e6 0x3ec05d865507ae) (w 0x14c07b83a5071a 0x54c20f40bb82c2 0x3bc3228546827b 0x8560ce845083a7))) (q (q (w 0x144c23d8479049e 0x2ec1e381d30a66 0x14c07b80ef074a 0x70c2ed84428177) (w 0xd7c029838d0176 0xbec12983ab02a6 0x2ec0e1840f0582 0xe341d280ef01ee)) (q (w 0x2bc014873680a7 0x81c0ca40298586 0x1c7c37140bb832e 0x1502077c02701ca) (w 0xf0a07bc51f0b82 0x3dc148829502ee 0x14cc077837f0812 0x9c3a5852f05ea)))) (q (q (q (w 0x3ac07285850cb6 0x7ac03883ac81df 0x16b404180d30846 0x91c07e86e50312) (w 0x141bf838d081a 0xbdc14482f5000e 0xbe4013874b011e 0x1b9a038c65b0e62)) (q (w 0xe9c37481670eaa 0x1cc403885d9087a 0x1614144865b01ca 0x3bc075808f05ee) (w 0x59c027807a80e3 0x5a41a783ac80f7 0x9c038807b01fa 0x1614075865b0512))) (q (q (w 0x1c631182f701ca 0x34402586f50159 0x24401e80d28107 0x14040b480fd03a2) (w 0x1ec17a80830b6e 0xa2407280eb004e 0xbe403881ef0b0a 0x88a01ec62305ee)) (q (w 0x1b8c38f80a90742 0x1c40b480fd0312 0x394311802700f6 0x20e00c800880f7) (w 0x1e4068804b015a 0x39401e807b0b6e 0x161414480eb004e 0xbdc17c807103de))))))) (q (q (q (q (q (q (w 0x214205403d8c46 0x7ba038c18505d6 0x19c41bf82ed022e 0xc2c2f0407b8626) (w 0x167c1eb8594810b 0x34610b81f48123 0x1ca4310818b01f9 0x782069c16302c2)) (q (w 0xf3c19540ef834a 0x45e2d085de81ef 0x220b0c3710c95 0x9ba0b3c58500c6) (w 0x12920bbc0630502 0x6020c2c563018a 0x614299418b8dfe 0x4f609e8150830b))) (q (q (w 0x6400f82e904e9 0x21c30d80870152 0x16342fb8008803f 0xa8416580870502) (w 0x21c2e94195803e 0x220e8c01f014a 0x2940e882750482 0x74600f82cb010e)) (q (w 0x7440ca80e90ad9 0x74615e8588832b 0x65600f82cb032a 0x119c00c86010011) (w 0x7c1658087032a 0x9d40438082832b 0xb2c36a801f0596 0x742041c2e9003e)))) (q (q (q (w 0x746041801f0596 0xa4436a82250309 0x62e04a818a830b 0xb2c04180950309) (w 0x1aa40f74185803e 0x18c0bb82350076 0x61407285850502 0xb2c0438003014e)) (q (w 0xee00f81d10542 0x29e00480a501d1 0x29c0c080550535 0x20c1658087012a) (w 0xee00f803b032a 0xec14082cb0315 0x20e00f81d10542 0xec14082cb04e5))) (q (q (w 0x7e00f81d10542 0x21c00f801902cd 0xacc0ea40198106 0xee0f682f3003f) (w 0xa72041c67f0231 0x3dc15b807f0c86 0xbc02e81f709d2 0x80a03fc181088e)) (q (w 0x1a2a043c6330032 0x29e0e585ab04ba 0x3bc0a981c30359 0x196a074c1a503ca) (w 0x10c413241198e9a 0x5de306859e82cf 0x18e20c2c4f70bf5 0xa241d5418b854e))))) (q (q (q (q (w 0x7462cb80dc832b 0x74e18e82d10775 0xb3c10482ad0011 0x10041c285fb0476) (w 0xfa20f0c3130be6 0xc4c00382ad0bf2 0x7b631d840083d7 0x8240f5812b0011)) (q (w 0x4ae18981ed0b06 0x7b411d85b90b39 0x4ae0f0812b0626 0xab4119814b0b8d) (w 0x160c104812b0012 0x1012095c31303da 0x10fc06e41e1851e 0x12d41f640dd832e))) (q (q (w 0x5f40818428832f 0x5f605084ad0336 0x186a0f5c0a30ad5 0x15742cf401f803e) (w 0x11320f6c06b047e 0x3240f685b1016a 0xe541d1815083eb 0x5e407c80fb0212)) (q (w 0xc5417e836b09ea 0x7b40fa807104a6 0x1c00180430192 0x1ac11f84e704e2) (w 0x3e6035823f039e 0x10c2bd80210279 0x16ba010c0c90b62 0x15743488021054a)))) (q (q (q (w 0x3e421182710daa 0x188c11f800300d6 0x1ac2ae859f0192 0xb641834021847e) (w 0x22c2e280f30052 0x9c436a81f10aba 0x2a405a823f00d6 0x843118003000e)) (q (w 0x1e06480f90a5e 0x152408b855303a1 0x1c29780a10a86 0x3e401081ed0b62) (w 0x1e0648623016a 0xe8c38e859f0729 0x1894194825502a2 0x1574003853906d6))) (q (q (w 0x1ac21182710daa 0x3e40018043047e 0xe11f806b039e 0x1aea003c5e30c39) (w 0x64422340218456 0x135c0f1402988de 0xd7c18681c70aee 0x18dc20f84fd09f2)) (q (w 0x1122021c55106f6 0x14241a8406b8062 0x7ec015408b8b52 0x3ce189826a8153) (w 0x3e60f3849304f9 0x37207dc1f702cd 0x163c0774109812e 0x5a41a2413d8976)))))) (q (q (q (q (q (w 0x71c085815e82cf 0x3bc1bd8587038a 0x294011818882d3 0x62604981ee82f3) (w 0x31e15580c70bb9 0x7bc07e820109a5 0x6a027c051009e 0x6e075858501ca)) (q (w 0x2c40568093009d 0x2942c2802302f2 0x188c072801b01d6 0x161401180ea8037) (w 0x120401d81ee8047 0x24c14080050afe 0x8c07280a5015a 0x6c2c2862301d6))) (q (q (w 0x16ec09080608037 0x242c2862302e6 0x32400185e50036 0x8e311801b0012) (w 0x28c047856f0cbd 0x161431180eb0046 0x188a011c6230b32 0x864198403b8b32)) (q (w 0xbbc0f7802700e6 0x39402580410472 0x1062c2862301d6 0x2432f80270e95) (w 0x3ac00d80e50082 0x8e01185850c46 0x1052020c6470e95 0x7641d7404b8396)))) (q (q (q (w 0x10dc1dc404f889a 0x4ac14881730792 0x3ca030c1cb059e 0x18405182cb0096) (w 0xa32030c54901d6 0x3cc2fa807384a6 0x1842a380a30596 0x3ac10c801b041a)) (q (w 0x4ac15f80728127 0x1842a38093059e 0x18610c801b041a 0x9dc03082970a81) (w 0x7c428f80230a66 0x188c10c865a80c3 0xaf4166406180c2 0x18400f82cc80e7))) (q (q (w 0x56c213401f8046 0x184039801e8127 0x7c05182d2803f 0xf0a00fc0eb00c2) (w 0x5ac22682a107b2 0x117c2a481cb067a 0x21c17184a3018a 0xb6c109856080c3)) (q (w 0x1a140a884a101fe 0xc941c0817b0242 0x54c0ed81dd08de 0x157c1cf83bd00d2) (w 0x138c25c80610a8e 0x31413084f9099a 0xad4043853f0a86 0x14cc05582870502))))) (q (q (q (q (w 0x8c16280eb0b0a 0x7ba00fc01f04ee 0x2403b82a300a2 0x6c0728047028a) (w 0x11e2c280690c46 0x7bc15680450011 0x150418682310c56 0x54c1ce836f06ce)) (q (w 0x3fc185804702a2 0x150c19a85610c32 0x1a413981f10276 0x12e413084cd0036) (w 0x151c00f858509f2 0x1d2c00440478a7e 0x188c02380270dbe 0x7c2c2801b01ca))) (q (q (w 0xf24265404781d6 0x2437b82a880c3 0xdbc1b2862d0476 0xcd41f3819d00c2) (w 0xc5c075801b01ca 0x8c13084e30c46 0x151c1e480470a7e 0x1ce33385ea80c3)) (q (w 0x150a052c3c907e1 0xc5c00f806100e6 0x13b42a480a506de 0x8c2a3804704c2) (w 0xc340b983b680c3 0xf2417184d50a82 0x14fc2a480610a8e 0xf341e5857480c3)))) (q (q (q (w 0x7cc0b986a5076e 0xc341b983750c32 0x22039c4f90972 0xd94316823b0082) (w 0x1614311801b01ca 0x8a4039835a8083 0x79c24f4073861a 0x106c1f782bb05b6)) (q (w 0xe6c0ee827904f6 0x1504020836f0606 0x2ac162833500e6 0x13342a38533062e) (w 0x1354262826109c6 0x18428f853f05c6 0x150c011804701d6 0x11c0ea8061007a))) (q (q (w 0xf1c1f240418046 0x1b742a485ef0a86 0x9401380fd0cb6 0x18c30886df0a82) (w 0x161431180eb01ca 0x940f58008804b 0x3ac00d81d50c7e 0x2bc1c7872a808f)) (q (w 0x186051808f0546 0x94022811d0d59 0x50403080090c22 0x6c303865b0686) (w 0x39407585850c46 0x6741d74025808e 0x1b2c08a83fb012a 0x107401385890e96)))))))) (q (q (q (q (q (q (q (w 0x6c02380250bfe 0x39407585850c46 0x6e020801f0046 0x72c29980c50899) (w 0x7541e8865b0a92 0x188c00d8023010e 0x111c32985d68037 0x4243822e803f)) (q (w 0x8e02e86d28003 0x9600780110af1 0x16a2020c1730335 0x72c2a240458d32) (w 0x1860b58352808f 0xbd4289406381ee 0x23e152863880e7 0x28e082842908ad))) (q (q (w 0x1cba052c0c50a65 0xd0424540ad8356 0x1060508040815f 0x128c1308479014d) (w 0x1adc29e40a785c6 0x10cc05284828193 0x111a079c52f0656 0x41605c852f0142)) (q (w 0x150c2a4827f0a81 0x4760b28194822b 0x12ca0a0c3d50175 0x4e20a8c3110856) (w 0x188c0bcc41708fe 0x151c27f854882f7 0x140c1be865a832b 0x10cc0bd80a50612)))) (q (q (q (w 0x11fc0ca417b8656 0x5ee0bd8195882e 0x72c0ef84550331 0x195c02d8443084a) (w 0x11ac06280a10882 0xb8c2d280bf082e 0x14bc195849d0866 0x9120d5c31b0036)) (q (w 0x48415886250b06 0x73e19e832502d6 0x5ec01e81ab0a91 0x11fc077417b8a66) (w 0x14ba0d5c4170396 0x74604a80a10256 0x36a079c08701e5 0x2740e3810b024a))) (q (q (w 0x4f41bd84fb092e 0x148c39d803f0762 0x105c235824d0a52 0x76e043852e83b3) (w 0x5540d481c706c5 0xaa0aac4210852 0x196c297858b03fe 0x6c418280950142)) (q (w 0x2a2015c17b0e76 0x41417b865b0b8a 0x61a015c02b010e 0x5ec29581cb0e76) (w 0x10ea054c0870056 0x15242a381a50142 0x2a6054852f0056 0x14f2082c0870a59))))) (q (q (q (q (w 0x14ec0d2802b0cda 0x4ec28f402b8152 0xae015858502f6 0xdec02d815b01b5) (w 0x3740e3809d0762 0x151c2a18173027a 0xac062851f0886 0x13a054c0f30a66)) (q (w 0x6c29780a50142 0x76a054c0a901e7 0x6c601f817b8142 0x24a0edc02b0a85) (w 0xd7c38281c7038a 0xfc02d8443030e 0x14cc28f81db0762 0xc120d8c1b10127))) (q (q (w 0x6c429d81a5020a 0x1431e40938126 0x5ac37882b101fe 0x110c20b838b08d6) (w 0x14bc05080a90626 0x99a002c0930036 0x162998005014a 0x171c33a81890099)) (q (w 0x159437880ff0626 0x110420b805508d6 0x161405284430142 0x188c072802b01d6) (w 0x6c29780050152 0xc2c1e2402b8126 0x4941168291034e 0xcac253805f0186)))) (q (q (q (w 0x5ac0b886f1001e 0x110420b838b08d6 0x14cc05284430a82 0x6c29780a101da) (w 0x24c002825b0056 0x9b40d640058152 0x54c221835e8057 0xbc41bf85c9009b)) (q (w 0x10a422e4093800a 0x16fc05d40a9824e 0x119205dc457061e 0x110c061c1cb0792) (w 0x24e04985470a92 0x4161bf85d90b3d 0x6262ad8357014d 0x14bc28d81970cbd))) (q (q (w 0x12b430b80ff012a 0x118423685870bd2 0x6940b981e508f2 0x42c2b48496832f) (w 0xe5c0e381c502be 0x2ea0d6c1a500de 0x4c08581310852 0x11b42c385e90376)) (q (w 0x6b4077847908c2 0xd5c18d80c1017a 0x2a2009c1a502e6 0x128c06f81bf00b6) (w 0x125c23484630866 0x26404e815f0216 0x4f406e81c7038a 0xe5c1ab81970026)))))) (q (q (q (q (q (w 0x30c0d2817300de 0x24c0828189034a 0x72c2324013800a 0x4c39d85270a56) (w 0x4e0028093020a 0x71c0e2815b0281 0x110c0b980ef0952 0x98420b847908d6)) (q (w 0x4c2a185470a3e 0x56c29840138636 0x24e254818102ae 0x4c002807b0329) (w 0x150c0e8809280f7 0x4e28f801300f6 0x1d3c27785990a25 0x5cc043852f0142))) (q (q (w 0x1ee00280130886 0x2415780890bb9 0xc03d8313020e 0x15c2009c0050026) (w 0x72c23a407b8626 0x1522044c03d0a92 0x197c17a82110db6 0x2841d740bb8c46)) (q (w 0x4c00d852f0886 0x152417481848187 0x188c17782f507d2 0x4e0618013000a) (w 0x140bc82f50329 0x12e02585488187 0x30c2a3862305ea 0x5cc30b40dd800a)))) (q (q (q (w 0x48c0dd41058a32 0x72401481588263 0x4f61308479016e 0x566050840b0a5d) (w 0xf02070c09d01c1 0xddc1e3835d0616 0x42c0af8123039a 0xe5c01e854908ee)) (q (w 0x984276847901da 0x5b40b582e3098a 0x10bc37880a10716 0x150400d852f09f2) (w 0x2ee05d854282bf 0x151c061844302be 0x1600280dd0026 0x8e0c08023088d))) (q (q (w 0xaa061c2670a65 0x1418b8485009a 0x1360ec851c8057 0x2942a3830902d1) (w 0x98423c8173009a 0x13e4217832b0866 0x8404c85c2809b 0x7140e381010206)) (q (w 0x3bc2c3830d060a 0x41428a85170e72 0x13e4217826108f2 0x4f40b98417086a) (w 0x13409e82f50a22 0x1401582e3098a 0x51408c4021872e 0x14640e484728057))))) (q (q (q (q (w 0x11b423c80e90a76 0x5cc01580b90382 0x164c0908225047a 0x8400283170b9a) (w 0x36c0d4805e8057 0x264091812508f2 0xfc27d8261004a 0x15042a3853f0762)) (q (w 0x96c0028533014a 0x412012c02b0042 0x13620b843505ea 0x180a05bc0b700e5) (w 0xdec24b812d02a6 0x37c02a844300a6 0x13e4219842f016e 0x94001804d0656))) (q (q (w 0x1aa010c0210056 0x13ec1e6815702b6 0x150c1d8829f06f6 0x138c29980a50a8e) (w 0xd5c010800504c2 0x9417a8138804b 0x17a012c26108f2 0x9d4016822505ce)) (q (w 0xae02a825b0536 0x30c01584430091 0xec432681f1002a 0x151c29f85430c32) (w 0x160429980a50a82 0x8401284f90972 0x120c2974015800a 0x7c404a82d30057)))) (q (q (q (w 0x150c05b8619088e 0x542c085470a7e 0xcac27c84330972 0x560028021004a) (w 0x86091837706b9 0x5600a804b0a8d 0x6cc1ae824b034d 0x10b426484df0572)) (q (w 0x13e426b81c5038e 0x4440858006804b 0xc340c3835f004a 0x340198428800f) (w 0x6cc22380df034e 0x137c15c8175036a 0x7140e3842d01ea 0x13e426b832b0866))) (q (q (w 0xcfc0808586805b 0x4d40e281b5013a 0xdec0d280ef060a 0x13e4217826108f2) (w 0x14062853b0a6a 0x12e05083048067 0x2dc2a4404d8886 0x169c0f740338066)) (q (w 0x7e4275406b8502 0xc542f985c504a2 0x56c0ab80da816f 0x6e205cc4a900b6) (w 0x105c02480570e0a 0x7540154049888e 0x37600a832b0866 0x3a60fc863b03dd))))))) (q (q (q (q (q (q (w 0x2de05b82d3028e 0xaa02bc05702a9 0x10cc04a80dd016e 0x54002832b088e) (w 0x2de01980dc8057 0x1ae2b2863b00d5 0x64c02f803105c1 0x7c42b080990092)) (q (w 0x3404a825b05a6 0xcac21980df0a86 0x14fc27c84b9088e 0x136026852e81bb) (w 0x1401580b701ba 0x7ba015c5470066 0x1dc03c8051004e 0x18ec07881d50502))) (q (q (w 0x146c02b850f0a0a 0x26404b81530a5e 0x2541bd80c9027a 0x15400684790866) (w 0xec4130832b088e 0x542a3802b0a7a 0x2540ac402b8066 0xcc22380150056)) (q (w 0x31401481868057 0x6ac01581cb0a76 0xdc00040338056 0x60a182650492) (w 0x156401bc6f70815 0x1c409e83150e72 0x143402681cb030e 0x1401581cb030e)))) (q (q (q (w 0xb4a00ac0150066 0xbf2015c09501d2 0x18542ac870d083a 0x2d402a86588067) (w 0x15e241860f009b 0x5400d85cb0a5d 0x1bf2038c533014a 0x30c03cc2e508e2)) (q (w 0x15240e583250242 0x9842768533007a 0xf4a01ec32b094e 0xb94149822708b2) (w 0x129c13084e30bae 0x114c26e84b10656 0x2ca04bc01b0a5e 0x72c1bc82ff08b2))) (q (q (w 0xc0418884b1012e 0xf42a183350c32 0x6c297851f03ee 0x13b426684790a66) (w 0x12e419584a704c2 0x4ec2c2403d89f2 0x14fc2a3803d012f 0x30e0348270816f)) (q (w 0x89406182850cb5 0x152419584a705ca 0x30e00a85850c46 0x48408b80790a81) (w 0x150c06181cb064a 0x13b4253803d016e 0x14cc03882610656 0x2942a380050a7e))))) (q (q (q (q (w 0xb5c059403d802a 0x1c636d801b0a5e 0xb5c16a824901f1 0x1c4274814301f6) (w 0xcac248801b0a5e 0x984276808880f3 0x177418a83be8113 0x2403381ee8167)) (q (w 0xc2c282af054a 0x100c1e380b280cf 0x19c0e5826109da 0x161414386310112) (w 0x152403c851f016a 0x151c06a80d700e6 0x6c07680e70a7e 0xf2033c5470176))) (q (q (w 0xd3203cc0150076 0xb2402d80810856 0x127421980e30cae 0x9f41ac80d08103) (w 0x10ac2448495045e 0x50c07d82490072 0x20406c809f0136 0x14bc0fb8071082a)) (q (w 0xcac24880ed0036 0x11bc29f84f90972 0x2ea01cc1cb064a 0x1e401c851f012e) (w 0xf416f854700ce 0xb1a00ac005002a 0x424c848d0936 0x35406b80bd0da6)))) (q (q (q (w 0x600d852f03ee 0x6740e1833b0c11 0x17440a9835f083e 0xd040f040398b22) (w 0xf4339821c807b 0xe600a83410072 0x16441fa83df0511 0x1c62fa801480cf)) (q (w 0x541a0803900ce 0x19e33c81ee8073 0x199403382530e7d 0x34c10e4067802a) (w 0x87203cc34104d2 0x1e4033803d0292 0x5401c8319096e 0xf60b2821c8073))) (q (q (w 0x1c401e86790511 0x3f201cc0150072 0x20c31681130706 0x15f201ec3550626) (w 0x1c600a80678442 0xf403882770199 0xfda01ec0150072 0x54c07e83db0cc6)) (q (w 0xd0409f821d02ce 0x1c601e80150072 0xf403885ed0511 0x2e201cc0150072) (w 0x150c04983b1001a 0xe601c851f0a66 0x79201ec05d0171 0x72c226407182b6)))))) (q (q (q (q (q (w 0x1c203cc4bd0aae 0x17407040718342 0x3f4029854880bb 0x6e41fe80ad0b56) (w 0x140c382854301e2 0x16402d85130172 0x4f423c8095013a 0x98420b803f0762)) (q (w 0x147c29980a50ada 0x1d0438c403f802a 0x206053855480b3 0x25407f82910769) (w 0x7fc33e832f059a 0x10e420c4089868e 0x26e1a0816506fa 0x2f40cd810d0145))) (q (q (w 0xfe204fc1730bd2 0x5bc1e240a387b2 0x7405840198032 0x6640b5819d078a) (w 0x19d401380ff0336 0xc4c121823703de 0x9e0db8160803b 0x1f40bf83390b85)) (q (w 0x6f41dd83b703a6 0x10d427c84d70972 0x9a03ec095082e 0x1f2013c26109da) (w 0x13ec1868133024a 0x111c04e844d02e6 0xc409980a880fb 0x3422684fb0132)))) (q (q (q (w 0x7e00f8534801b 0x119c0f780cb041d 0x2342cd40998ae6 0x6c297408d8b46) (w 0xc2c39e8312813b 0x2662b280988153 0x2b631a863f0bcd 0x8f42b9814d06d9)) (q (w 0x17f422f81ef0c0e 0x196405240b1862e 0x120c30780b500aa 0x105c22280b10a5e) (w 0x1b400440b1802a 0x152c045860b0df2 0xd8425584510bce 0x176c12b8411070e))) (q (q (w 0x1b60c6817707ae 0x1b40e18215030d 0x854025406d89e2 0x54058806d0a5e) (w 0x22e09e807280db 0x292036c06d007e 0x274050804f00e6 0x2b40368623019e)) (q (w 0x5403680eb0c46 0x1ce053854880db 0x13dc1b340ad86ae 0x2c62a485bb0242) (w 0x2ce18b806d02e6 0x1d0c3a2800d088d 0x3620b8445014e 0x2202bc0570a5d))))) (q (q (q (q (w 0x15c00180c7040a 0x105c222813d0a36 0xa402681808007 0x43c0cf85bd0322) (w 0xc0e586370b56 0x10d4130847906ae 0x1ac282404d882e 0x111c024852f012a)) (q (w 0x1d0c3a280c900aa 0x1114059806d0aae 0x441904049882e 0x101c02f839900af) (w 0xbc25e856709b2 0x13e425c81810052 0x11e42d581cb0c6e 0x63c0c8817104c2))) (q (q (w 0x16ac087819f0b7a 0x13402481cb0c6e 0x11e4036835704b6 0xbe20b843504c2) (w 0x17c1cc80570a41 0x12e40ae84070126 0x3040c0863709f2 0x98423c85ab0052)) (q (w 0x54439040498396 0x1534292805d0046 0x111401480c10092 0x6440c784f90972) (w 0x10d40cf85bd02e2 0x16ac31b810f082e 0x15240e5826108f2 0x1b41f5802f06ae)))) (q (q (q (w 0x262011c0b3002a 0xa600d858500d2 0x40c00880630645 0xc940b8803100be) (w 0x284052833d0882 0x13e425c8417086a 0x1614299806f0396 0x274036853f0a92)) (q (w 0x46011802904b6 0x2014c08509e5 0x5ac237819b0206 0x3dc14886490786) (w 0xd5c16f81cb0142 0x105c235826109da 0x147c29f81f70a92 0xcdc16e4001813a))) (q (q (w 0x16c215831d0942 0x110432b80610526 0xcf405f838901ee 0x14cc2a180a1014a) (w 0x147c05581f70002 0xfac29f854901d6 0x8c04e80b300da 0x127420b8435088a)) (w 0x13e425c832b094e 0xc011002a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16108052710),(1,9298217479472461873184),(2,2031847),(3,7342539321923665311814897436655648),(6,1135026960583180320),(9,16644923623),(10,248),(11,1711543796972363808),(12,8338860649461973041266),(13,1761313),(14,421989185740118776859652465369344268714006),(15,8486484176829505863706),(16,1630371791766306861),(18,7342539321923665311814897101152296),(19,4612203994514123972635),(20,13208990287231324053574),(21,968387733029273623),(22,307045401760595823043713237024),(25,5111763978252034891167108829372530),(27,986406526162911346),(28,127008224428064),(29,14697857057),(30,62127708831759),(31,14631419936),(32,170432020537382),(33,72544182771079783263895584),(34,1139547610426335346),(35,8388870169),(37,5838929952),(39,63224133402646),(41,16980517037),(44,9335137998014543954065),(50,7674638256168789745799),(51,1121528813870252146),(56,175929444081696),(57,138546183487520),(58,139104932995303),(60,1135039062123372656),(61,1058472920723660914),(62,64984006064388860014755866),(63,34458186293667916167774230),(64,1135035756676202528),(65,1085496717980836020),(67,15503909071),(68,9187518998432269099106),(69,16980336672),(70,1139547610090471538),(71,1121520566727778418),(72,1139547611097423986),(73,62127708831766),(75,16174932001),(77,623997044324473761918780317810),(78,704545),(79,93695994230652721111842822),(81,136903493353586),(82,1785883),(83,68727195123744),(84,13651649087466327728215),(86,138554236624928),(87,1121528813870243985),(88,138554237534258),(100,10552672637123050528800),(109,1623493640064728121350),(117,1245217),(121,14630674465),(125,463918595677175822),(131,127008761307271),(132,252229069071138841),(137,136904701657257),(138,16913400042),(141,129207784661197),(142,132506990575761),(143,9187564043225575850098),(148,139104932995279),(149,1058472920454709362),(152,1414189110893363245),(155,98967926169768),(157,16174932113),(158,262173),(160,93695514408154967579131944),(163,132506923425997),(189,15503843351),(190,767558189237580618183309672458),(192,2147663886),(195,4026990624),(197,1121520566324584562),(215,136904768290968),(231,3501536899980256258043176708946773079834984474),(232,129208119345175),(241,61484056214735868180431193447038656556),(254,16980336673),(261,8523413693231168536710),(266,139104931954745),(271,1080992017700995275),(295,175932329885728),(303,9187564032779678744752),(304,413),(305,139104932995150),(321,517967839324946482),(348,921139219441970303187357696050),(369,416),(386,3758358550),(393,129208120270962),(395,15436898419),(396,15705333875),(399,26105569286),(403,371),(420,136904701190297),(426,1121525515335147634),(431,3758489632),(436,1058470171139219629),(455,1121528812594897041),(456,9335174029561348718773),(492,136905641074802),(505,517972787127312463),(510,136905372278937),(521,129207784562827),(523,432),(529,8486466158039661658246),(538,3547451),(546,3547423),(547,2147696662),(550,7718010906),(551,3186987),(565,3547447),(567,4026941466),(577,157236001505306),(578,9335137998015014060238),(587,170432020283430),(596,5301993504),(598,170430141235250),(604,3449191),(606,131956025983003),(610,3416427),(611,3948067152569081397327),(619,3449203),(624,616562451916671906465533198450),(626,1058473471284658290),(632,139104932872306),(633,136905574072434),(636,420),(691,126458467762203),(697,1058466322848489614),(706,1179681),(719,16980336840),(721,1139547610090455154),(724,139104932921458),(725,175930249510944),(733,8389017642),(734,94904587819736584939773992),(742,1139543212648317098),(743,139103993348269),(746,13355960682153647882282),(760,1139543212648358057),(762,1135044011470151795),(770,138554371817644),(771,981902930159935603),(775,157236001505294),(777,1139547610493157490),(783,1139547610694869106),(785,1277985),(787,1121528264047263861),(788,1121525515335049330),(795,8389001248),(799,136901345615986),(800,8744693534779314937998),(807,1135039063265132746),(813,16980181149),(815,14698479773),(818,1121523315976626377),(826,127008761258150),(832,1121528814004502732),(833,1121523315976560841),(844,1139547610560651483),(845,9298240006267967594703),(848,139104932921525),(851,9298240006267967209642),(859,157236270391328),(871,1139544862318485692),(899,1121530463808970936),(901,139104932503705),(914,213309081354280),(917,1121498023584923801),(926,1666395090623094871),(930,138553095847963),(934,1139543212648112304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2332797,get4 s2332797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2332797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x29c12d82630005 0x40948357001a 0x11e400b4011802a 0x14ba00bc26109da) (w 0x1d1406484470056 0x98c20b84450006 0x54000825b028e 0x674051825e8007)) (q (w 0xc31b85ab02a6 0x40a3826108f2 0x422001c011002a 0x1a041fd40118346) (w 0x25c00140238146 0xf8436740038002 0x6ec0b181370386 0x17342cf81210e9a))) (q (q (w 0xd5c20b843500e6 0x400a8173062e 0x59402c80b08057 0x4015858502e6) (w 0xd5c006402b862e 0xc5c0158485001b 0xac07980030002 0x8c0f4865e8057)) (q (w 0x16ac09e819d0a22 0x98423c80030a56 0x8e00a80010122 0xbe0488033006d) (w 0x16f4297819100fd 0x142c0d0819f005e 0x12a402381cb0b56 0x244011853f0a92)))) (q (q (q (w 0xac001835705be 0x10d413084790002 0xc01f8015082e 0xf641c780fc8047) (w 0x12e4014863f07fa 0x3ac28f81f709f2 0x8c04e853f0b0a 0xc00a80010056)) (q (w 0x71408581408003 0x61c1af8497038e 0xe0b9841708d6 0x6ba009c0130001) (w 0x2242cf40238d32 0xa618580010026 0xae00080870071 0x173c07e870b0045))) (q (q (w 0x8e00080130226 0x7ec2b9814f065d 0x24c28f859f068e 0x8c014852f0142) (w 0x8e2a180130002 0x44c2e7870b01f9 0x4428580010026 0xa0a008c173014a)) (q (w 0xc2c015852f052a 0x5cc01185330022 0x17c435080fc8023 0x4c008834100a6) (w 0x1c2c07540118002 0x44c2e780fc8047 0x4400080130046 0xa60fe80108047))))) (q (q (q (q (w 0xa429983270151 0x4404e80010046 0x67432f824e8023 0x4c130847907f2) (w 0x3ac032820a8047 0x8c072801b0b0a 0x19d410f81ef07c6 0x52c0a280fd065a)) (q (w 0x1a9c1ca83650226 0x400880130d36 0x400880130bea 0x4405640238236) (w 0xd2439583f88053 0x5cc07583b7078e 0x4011830b0052 0x8e00984f909ae))) (q (q (w 0x8c07980110019 0x12b40868724801b 0xd5c093844f0082 0xd42358173013a) (w 0x72c2dd841708de 0x4bc00881730a92 0x7ba006c029001a 0x4ac0c584e106d2)) (q (w 0x41c20980090032 0xc4c341869b0c52 0x3400980098c3e 0xf428f40118002) (w 0x440e881810a86 0x193a008c001001a 0xc4c30f807b003a 0x11ac000800d01ca)))) (q (q (q (w 0x660098011082e 0x6429980a5039d 0x7440e58417086a 0x187c2c280eb0a92) (w 0x3400d80090626 0x2600880010026 0xf640f7821900cd 0xd5427984e50106)) (q (w 0x3418980090682 0x1752000c0010026 0x36c04f82250246 0x154060800f0846) (w 0x28430784830082 0x131420b846b088a 0xae2004c52f05c6 0x136c06d830d0042))) (q (q (w 0xc7c060809f033e 0x2843078483095a 0x131420b846b088a 0x13e426b817305c6) (w 0x98423c8071001b 0x408a40118102 0xeda00cc08b0027 0x135c0b9830d0c4e)) (q (w 0x75c226401d89f2 0x154402184bd000e 0x417184c50a9a 0x14fc00e85408047) (w 0x14da00ec0010c0e 0x10435b800f001a 0x1c400e852f0c1e 0x111413084790046)))))) (q (q (q (q (q (w 0xfac000841708d6 0x3600c801507fe 0x7603e80270e89 0x7600e8567003d) (w 0x14bc004800b0021 0x20403c8071003a 0xfac000826108f2 0xfc0068019002a)) (q (w 0x30402740098032 0x105c23580a102fa 0x84005c173013a 0xa641db82e3098a) (w 0x13e426b830d0776 0x14cc01d809d02e6 0x150429f830d0e7a 0x13e426b8009013a))) (q (q (w 0x3c04f40098002 0x28430784830182 0x167c01c400d8082 0x418c8665010e) (w 0x14ba007c009000a 0x11ac222800f001a 0x36004831b082e 0x196a002c0050011)) (q (w 0xc6431180050d06 0x16000800d0012 0x147c1f981fd0a65 0x4006809d0a82) (w 0xe42002c013000a 0x42d1808d0306 0xd1c2d44009800a 0x5ec182400d8cb6)))) (q (q (q (w 0x8540008009062a 0xe2007c015000a 0x2418a800f008a 0x3e00a80050002) (w 0x14007800d0c45 0x400a8009062a 0x1502002c001022a 0xb8c2628003000e)) (q (w 0x1e00085408007 0xb4004c13103c5 0x12e420b8435061a 0x68427c84d702e6) (w 0x400180070a7e 0x141f583ff072e 0x940044007802a 0x12e420b8435061a))) (q (q (w 0x135c0b982e3098a 0x13c2004c1a109f2 0x540008315000e 0x125c0ce8706800f) (w 0xcb407e80ff07c2 0xd0402983190226 0x14bc0a9811e801b 0x184c0ce804b06be)) (q (w 0x40038341001a 0x54002841708d6 0x105c23584ac800f 0x1e0b98007013a) (w 0xe5c00380090a7d 0x541f583ff000a 0xc5427880010a82 0x5403a80150002))))) (q (q (q (w 0x16ac0014007800a 0x153a001c26108f2 0x20400180170012 0x1c00283eb072e) (w 0x2a001c0150002 0x841db83bb0532 0x2742a4853f061a 0x13e426b80030a82)) (q (w 0x400382e3098a 0x1c2a4400382e6 0x1812004c015002e 0x1614047811d071e) (w 0x1dc02883928017 0x3ec1d580550c82 0x14cc263822904ee 0x4ec0b2851f0016))) (q (q (w 0xc5431185850a7e 0x142a0809d01ca 0x2400080070006 0x2bc04d4001802a) (w 0x1c2fa40038b0a 0x2e00280150002 0x2c004801b0005 0x540028001000e)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h48 h55 h59 h61 h95 h96 h97 h108 h110 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have good : Claims4 f s2332797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1781,Z3195,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z426 1),Z2041,Z3620,(R u1 Z426 1)⟩,⟨(R u27 Z926 27),(R u63 Z2396 63),Z3886,(R u27 Z926 27)⟩,⟨(R u82 Z1316 82),Z2782,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1841 98),Z3317,(R u65 Z130 65)⟩,⟨(R u27 (R u15 Z531 15) 27),Z2093,Z3732,(R u27 (R u15 Z531 15) 27)⟩,⟨Z1023,(R (R Z2619 u55 55) u59 59),Z4108,Z1023⟩,⟨(R u32 (R u27 Z1399 27) 32),Z2898,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R u65 Z233 65),Z1894,Z3464,(R u65 Z233 65)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u110 (R u98 Z2160 98) 110),Z3800,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u82 Z1120 82),Z2678,(R (R Z4136 u48 48) u112 112),(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2960 u123 123) u125 125),(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u87 Z329 87),(R Z1982 u55 55),Z3572,(R u87 Z329 87)⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z2297 u46 46) u61 61),Z3854,(R (R u15 Z749 15) u31 31)⟩,⟨(R u87 Z1212 87),Z2732,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z3004,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1792,(R u110 Z3220 110),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),Z2053,Z3670,(R u65 Z449 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R u63 (R u15 Z2402 15) 63),Z3929,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1328 82),Z2789,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1866,Z3325,(R Z190 u66 66)⟩,⟨(R (R Z564 u79 79) u91 91),Z2102,Z3741,(R (R Z564 u79 79) u91 91)⟩,⟨(R u87 Z1053 87),Z2636,Z4112,(R u87 Z1053 87)⟩,⟨(R u32 Z1412 32),(R (R Z2907 u119 119) u128 128),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z244,(R u34 Z1906 34),Z3489,Z244⟩,⟨Z653,(R Z2196 u59 59),Z3817,Z653⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2682,(R (R Z4140 u48 48) u112 112),(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z2966,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R u87 Z336 87),Z1988,Z3578,(R u87 Z336 87)⟩,⟨(R u15 Z782 15),(R u110 Z2307 110),Z3866,(R u15 Z782 15)⟩,⟨Z1227,(R Z2749 u119 119),Z1227,Z1227⟩,⟨(R u98 Z1735 98),(R Z3017 u114 114),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1799,(R u63 Z3235 63),(R u1 Z101 1)⟩,⟨Z497,Z2064,Z3686,Z497⟩,⟨(R u18 Z983 18),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3949,(R u18 Z983 18)⟩,⟨(R u27 Z1344 27),(R Z2802 u114 114),(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨(R u1 Z206 1),Z1880,Z3335,(R u1 Z206 1)⟩,⟨(R Z616 u108 108),(R Z2112 u97 97),Z3773,(R Z616 u108 108)⟩,⟨(R u18 Z1077 18),(R (R Z2646 u119 119) u123 123),Z4119,(R u18 Z1077 18)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2912,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨Z288,(R u98 Z1937 98),Z3496,Z288⟩,⟨(R u110 Z715 110),(R (R Z2220 u108 108) u123 123),Z3830,(R u110 Z715 110)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2696 u114 114),Z4158,(R (R u87 Z1178 87) u119 119)⟩,⟨Z1545,Z2978,Z1545,Z1545⟩⟩,⟨⟨Z382,(R (R Z2008 u111 111) u119 119),Z3594,Z382⟩,⟨Z814,(R u110 Z2363 110),Z3875,Z814⟩,⟨(R u29 (R u27 Z1247 27) 29),Z2755,(R u29 (R u27 Z1247 27) 29),(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1746,(R Z3096 u59 59),Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1826 98),(R u63 (R u32 Z3268 32) 63),(R u65 Z125 65)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2080,Z3706,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u82 Z1009 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3959,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2872,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z213 1),Z1887,Z3385,(R u1 Z213 1)⟩,⟨(R u15 Z622 15),(R u34 Z2125 34),Z3787,(R u15 Z622 15)⟩,⟨(R u82 Z1107 82),Z2654,Z4129,(R u82 Z1107 82)⟩,⟨(R (R u29 Z1468 29) u31 31),(R (R Z2935 u59 59) u61 61),(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1950 98),Z3517,(R u15 Z309 15)⟩,⟨(R u15 Z729 15),Z2233,Z3840,(R u15 Z729 15)⟩,⟨(R u32 Z1199 32),Z2719,Z4166,(R u32 Z1199 32)⟩,⟨(R u32 Z1618 32),Z2994,(R u32 Z1618 32),(R u32 Z1618 32)⟩⟩,⟨⟨Z404,Z2014,Z3614,Z404⟩,⟨(R u82 Z907 82),(R u110 Z2375 110),Z3882,(R u82 Z907 82)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),Z2767,(R (R (R Z1282 u81 81) u91 91) u93 93),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1777,(R (R (R Z3120 u108 108) u123 123) u128 128),Z1777,Z1777⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1789,(R Z3199 u61 61),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z2043,Z3633,(R u65 Z443 65)⟩,⟨(R u27 Z937 27),(R u63 (R u15 Z2398 15) 63),(R (R Z3909 u48 48) u112 112),(R u27 Z937 27)⟩,⟨(R u82 Z1319 82),Z2783,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z172,(R Z1850 u108 108),Z3318,Z172⟩,⟨Z542,Z2094,Z3733,Z542⟩,⟨(R u29 Z1032 29),(R (R Z2620 u55 55) u59 59),Z4109,(R u29 Z1032 29)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z2901,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R u65 Z237 65),Z1898,Z3465,(R u65 Z237 65)⟩,⟨(R u15 Z633 15),(R u110 (R u98 Z2161 98) 110),Z3801,(R u15 Z633 15)⟩,⟨(R u82 Z1121 82),Z2679,(R (R Z4137 u48 48) u112 112),(R u82 Z1121 82)⟩,⟨Z1500,(R (R Z2961 u123 123) u125 125),Z1500,Z1500⟩⟩,⟨⟨Z330,(R Z1983 u55 55),Z3574,Z330⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z2299 u46 46) u61 61),Z3858,(R (R u15 Z750 15) u31 31)⟩,⟨(R u87 Z1215 87),Z2736,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z3007,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩⟩⟩,⟨⟨⟨Z88,(R Z1794 u97 97),(R u110 Z3222 110),Z88⟩,⟨(R u65 Z450 65),Z2056,Z3682,(R u65 Z450 65)⟩,⟨(R u18 Z971 18),Z2488,(R (R Z3931 u48 48) u112 112),(R u18 Z971 18)⟩,⟨(R u82 Z1329 82),Z2793,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1868,Z3327,(R Z191 u66 66)⟩,⟨Z565,Z2103,Z3756,Z565⟩,⟨(R u87 Z1065 87),(R (R Z2641 u119 119) u123 123),Z4113,(R u87 Z1065 87)⟩,⟨Z1436,(R (R Z2909 u119 119) u128 128),Z1436,Z1436⟩⟩,⟨⟨Z275,(R u34 Z1911 34),Z3491,Z275⟩,⟨(R (R Z665 u79 79) u93 93),Z2211,Z3823,(R (R Z665 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2690,Z4153,(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1504 29) 32),Z2968,(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩⟩,⟨⟨(R u87 Z342 87),Z1997,Z3579,(R u87 Z342 87)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R Z2328 u111 111) u125 125),Z3868,(R u32 (R u15 Z783 15) 32)⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z1235,Z1235⟩,⟨(R u98 Z1736 98),Z3071,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1801 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z102 1)⟩,⟨Z498,Z2065,Z3690,Z498⟩,⟨(R u82 Z998 82),Z2525,(R (R Z3952 u48 48) u112 112),(R u82 Z998 82)⟩,⟨(R u27 Z1355 27),(R Z2804 u114 114),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R u1 Z207 1),Z1881,Z3337,(R u1 Z207 1)⟩,⟨(R Z617 u108 108),(R Z2115 u97 97),Z3774,(R Z617 u108 108)⟩,⟨(R u18 Z1081 18),Z2647,(R (R Z4124 u48 48) u112 112),(R u18 Z1081 18)⟩,⟨(R u29 Z1452 29),Z2932,(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨(R Z298 u66 66),(R u110 (R u98 Z1942 98) 110),Z3498,(R Z298 u66 66)⟩,⟨Z718,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3833,Z718⟩,⟨Z1182,(R Z2697 u114 114),Z4160,Z1182⟩,⟨Z1546,(R Z2990 u50 50),Z1546,Z1546⟩⟩,⟨⟨Z401,(R (R Z2009 u111 111) u119 119),Z3595,Z401⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u110 Z2364 110),Z3879,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u29 (R u27 Z1248 27) 29),Z2756,(R u29 (R u27 Z1248 27) 29),(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1752,Z3112,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1828 98),(R u63 Z3269 63),(R u65 Z127 65)⟩,⟨(R u15 Z525 15),(R Z2086 u33 33),Z3719,(R u15 Z525 15)⟩,⟨(R u82 Z1010 82),Z2594,Z3960,(R u82 Z1010 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z2880 u55 55),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z227 65),Z1888,Z3460,(R u65 Z227 65)⟩,⟨(R u29 Z628 29),(R u34 Z2131 34),Z3789,(R u29 Z628 29)⟩,⟨(R u82 Z1109 82),Z2656,Z4131,(R u82 Z1109 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2938 u59 59) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z315 15),Z1958,Z3521,(R u15 Z315 15)⟩,⟨(R u15 Z735 15),(R Z2245 u48 48),Z3842,(R u15 Z735 15)⟩,⟨(R u32 Z1200 32),(R (R Z2721 u55 55) u61 61),Z4167,(R u32 Z1200 32)⟩,⟨(R u32 Z1620 32),Z2995,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨Z405,Z2017,Z3615,Z405⟩,⟨(R u82 Z910 82),(R (R u110 Z2377 110) u112 112),Z3883,(R u82 Z910 82)⟩,⟨(R u18 Z1297 18),Z2768,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1778,(R (R (R Z3122 u108 108) u123 123) u128 128),Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1790,(R (R Z3200 u46 46) u61 61),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z2044,Z3639,(R u65 Z446 65)⟩,⟨(R (R Z940 u17 17) u23 23),(R u63 Z2399 63),Z3917,(R (R Z940 u17 17) u23 23)⟩,⟨(R u82 Z1323 82),Z2787,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z184,Z1852,Z3319,Z184⟩,⟨Z547,Z2096,Z3735,Z547⟩,⟨(R u29 Z1043 29),Z2623,Z4110,(R u29 Z1043 29)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2904,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1900 u97 97),Z3467,(R u65 Z238 65)⟩,⟨(R u29 (R u15 Z634 15) 29),Z2170,Z3803,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2680,(R (R Z4138 u48 48) u112 112),(R u95 (R u87 Z1157 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2964 u123 123) u125 125),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u87 Z332 87),(R Z1984 u55 55),Z3575,(R u87 Z332 87)⟩,⟨Z777,(R (R Z2300 u46 46) u61 61),Z3860,Z777⟩,⟨(R u87 Z1218 87),(R (R Z2747 u119 119) u125 125),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z3015 u114 114),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1795 u97 97),(R u110 Z3223 110),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R Z2058 u112 112),Z3683,(R u65 Z452 65)⟩,⟨(R u18 Z972 18),Z2499,Z3938,(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),Z2794,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z194,Z1872,Z3328,Z194⟩,⟨(R Z613 u108 108),Z2106,Z3763,(R Z613 u108 108)⟩,⟨(R (R Z1074 u81 81) u93 93),(R (R Z2642 u119 119) u123 123),Z4114,(R (R Z1074 u81 81) u93 93)⟩,⟨Z1440,(R (R Z2910 u119 119) u128 128),Z1440,Z1440⟩⟩,⟨⟨Z277,(R u98 Z1932 98),Z3493,Z277⟩,⟨(R (R Z670 u79 79) u93 93),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3826,(R (R Z670 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1169 87) 95),Z2691,Z4154,(R u95 (R u87 Z1169 87) 95)⟩,⟨(R u29 Z1509 29),Z2969,(R u29 Z1509 29),(R u29 Z1509 29)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z2005 u111 111) u119 119),Z3589,(R u87 Z345 87)⟩,⟨(R u32 (R u15 Z785 15) 32),(R u110 Z2361 110),Z3873,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R (R Z2752 u119 119) u125 125),(R u29 (R u27 Z1236 27) 29),(R u29 (R u27 Z1236 27) 29)⟩,⟨(R u98 Z1739 98),(R Z3092 u59 59),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u34 Z1802 34),(R u63 Z3265 63),(R u1 Z104 1)⟩,⟨Z512,Z2076,Z3696,Z512⟩,⟨(R u82 Z1000 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3955,(R u82 Z1000 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R Z2805 u114 114),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z211 1),Z1882,Z3339,(R u1 Z211 1)⟩,⟨Z618,Z2117,Z3784,Z618⟩,⟨(R u18 Z1087 18),Z2652,Z4127,(R u18 Z1087 18)⟩,⟨(R u29 Z1453 29),(R (R Z2933 u59 59) u61 61),(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨Z300,(R u98 Z1943 98),Z3500,Z300⟩,⟨(R u15 Z725 15),Z2226,Z3835,(R u15 Z725 15)⟩,⟨(R u32 Z1196 32),(R Z2699 u114 114),Z4161,(R u32 Z1196 32)⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z2991 u50 50),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩⟩,⟨⟨Z402,(R (R Z2010 u111 111) u119 119),Z3596,Z402⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u110 Z2365 110),Z3880,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u29 Z1254 29),Z2757,(R u29 Z1254 29),(R u29 Z1254 29)⟩,⟨Z1754,(R (R (R Z3118 u108 108) u123 123) u128 128),Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1829 98),(R u63 (R u32 Z3271 32) 63),(R u65 Z128 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z2089 u33 33),Z3722,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u82 Z1011 82),(R (R Z2615 u55 55) u59 59),Z4104,(R u82 Z1011 82)⟩,⟨Z1394,(R Z2881 u55 55),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z231 65),Z1892,Z3462,(R u65 Z231 65)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u110 (R u98 Z2148 98) 110),Z3791,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1113 82),Z2664,Z4132,(R u82 Z1113 82)⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),Z2946,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z318 15),Z1971,Z3524,(R u15 Z318 15)⟩,⟨(R (R u15 Z747 15) u31 31),(R Z2249 u48 48),Z3847,(R (R u15 Z747 15) u31 31)⟩,⟨(R u32 Z1202 32),(R (R Z2722 u55 55) u61 61),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u32 Z1623 32),Z2997,(R u32 Z1623 32),(R u32 Z1623 32)⟩⟩,⟨⟨(R u1 Z421 1),(R Z2037 u48 48),Z3616,(R u1 Z421 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u110 Z2381 110) u112 112),Z3884,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1303 18),(R Z2779 u50 50),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1779,(R (R Z3123 u108 108) u128 128),Z1779,Z1779⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1791,(R (R Z3201 u46 46) u61 61),(R u65 Z28 65)⟩,⟨(R u65 Z447 65),Z2047,Z3665,(R u65 Z447 65)⟩,⟨(R u87 Z962 87),(R u63 (R u15 Z2401 15) 63),Z3918,(R u87 Z962 87)⟩,⟨(R u82 Z1325 82),Z2788,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z185,Z1854,Z3321,Z185⟩,⟨(R (R Z559 u79 79) u91 91),Z2100,Z3739,(R (R Z559 u79 79) u91 91)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2630,Z4111,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 Z1407 32),(R (R Z2906 u119 119) u128 128),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1903 u97 97),Z3488,(R u65 Z239 65)⟩,⟨Z651,(R Z2195 u59 59),Z3806,Z651⟩,⟨(R u87 Z1158 87),Z2681,(R (R Z4139 u48 48) u112 112),(R u87 Z1158 87)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z2965,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨Z333,Z1985,Z3577,Z333⟩,⟨(R u32 (R u15 Z780 15) 32),(R Z2302 u61 61),Z3861,(R u32 (R u15 Z780 15) 32)⟩,⟨Z1224,(R (R Z2748 u119 119) u125 125),Z1224,Z1224⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3016 u114 114),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1796 u97 97),(R (R Z3225 u125 125) u128 128),(R u1 Z100 1)⟩,⟨Z486,(R Z2059 u112 112),Z3684,Z486⟩,⟨(R u18 Z981 18),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3939,(R u18 Z981 18)⟩,⟨(R u27 Z1343 27),Z2795,(R u27 Z1343 27),(R u27 Z1343 27)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1877 u33 33),Z3333,(R u1 Z205 1)⟩,⟨(R Z614 u108 108),Z2109,Z3771,(R Z614 u108 108)⟩,⟨Z1076,(R (R Z2645 u119 119) u123 123),(R (R Z4115 u48 48) u112 112),Z1076⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z2911 u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨Z287,(R u110 (R u98 Z1936 98) 110),Z3495,Z287⟩,⟨Z671,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3829,Z671⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2692,Z4157,(R u95 (R u87 Z1172 87) 95)⟩,⟨(R u29 Z1510 29),Z2977,(R u29 Z1510 29),(R u29 Z1510 29)⟩⟩,⟨⟨Z353,(R Z2006 u111 111),Z3591,Z353⟩,⟨(R u32 Z791 32),(R u110 Z2362 110),Z3874,(R u32 Z791 32)⟩,⟨(R u29 Z1242 29),Z2753,(R u29 Z1242 29),(R u29 Z1242 29)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3093 u59 59),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 Z1811 34),(R u63 Z3266 63),(R u65 Z118 65)⟩,⟨(R u27 (R u15 Z518 15) 27),Z2077,Z3697,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z1007 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3956,(R u82 Z1007 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2859,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z212 1),Z1886,Z3341,(R u1 Z212 1)⟩,⟨(R u29 (R u15 Z621 15) 29),(R u34 Z2119 34),Z3786,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1103 82),Z2653,Z4128,(R u82 Z1103 82)⟩,⟨(R u29 Z1455 29),(R (R Z2934 u59 59) u61 61),(R u29 Z1455 29),(R u29 Z1455 29)⟩⟩,⟨⟨(R u15 Z302 15),(R u110 (R u98 Z1948 98) 110),Z3505,(R u15 Z302 15)⟩,⟨(R u15 Z726 15),Z2231,Z3837,(R u15 Z726 15)⟩,⟨(R u32 Z1197 32),Z2700,Z4164,(R u32 Z1197 32)⟩,⟨(R u32 Z1617 32),Z2992,(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z403,Z2011,Z3613,Z403⟩,⟨(R u82 Z906 82),(R u110 Z2374 110),Z3881,(R u82 Z906 82)⟩,⟨Z1271,Z2762,Z1271,Z1271⟩,⟨Z1763,(R (R Z3119 u123 123) u128 128),Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1837 98),(R u63 (R u32 Z3273 32) 63),(R u65 Z129 65)⟩,⟨(R u15 Z530 15),Z2091,Z3726,(R u15 Z530 15)⟩,⟨(R u82 Z1012 82),(R (R Z2616 u55 55) u59 59),(R (R Z4105 u48 48) u112 112),(R u82 Z1012 82)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z2884 u55 55),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1893,Z3463,(R u65 Z232 65)⟩,⟨(R u15 Z631 15),(R u98 Z2151 98),Z3792,(R u15 Z631 15)⟩,⟨(R u82 Z1115 82),(R Z2673 u50 50),(R (R Z4135 u48 48) u112 112),(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2959 u123 123) u125 125),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z323 u23 23),(R Z1979 u55 55),Z3546,(R Z323 u23 23)⟩,⟨(R (R u15 Z748 15) u31 31),Z2276,Z3849,(R (R u15 Z748 15) u31 31)⟩,⟨(R Z1205 u23 23),(R (R Z2726 u55 55) u61 61),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z3003,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩⟩,⟨⟨(R u1 Z424 1),Z2040,Z3619,(R u1 Z424 1)⟩,⟨Z917,(R u63 Z2394 63),Z3885,Z917⟩,⟨(R u18 Z1306 18),Z2781,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z1780,Z3177,Z1780,Z1780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
