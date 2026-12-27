import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 15637749897) (lf 14027399305) (lf 2040023)) (node (lf 113809185431691) (lf 132503030849681) (lf 8855446076609772716176) (lf 3342675)) (node (lf 963870386017198214) (lf 66524816023605) (lf 6376054863) (lf 11677319198)) (node (lf 53330676293661) (lf 12953559197) (lf 15906660523) (lf 131953878499386))) (node (node (lf 13355786375) (lf 4094009387) (lf 14027432139) (lf 16712114361)) (node (lf 114910844559503) (lf 63225878470707) (lf 14564368533) (lf 85771570872336)) (node (lf 32437673631771) (lf 136902151184553) (lf 1859683) (lf 12215148598)) (node (lf 1008894837687255184) (lf 4722659250934311747632) (lf 16175177901) (lf 16107044931))) (node (node (lf 110512261243017) (lf 4058562945784431853606) (lf 114363102478534) (lf 1056831)) (node (lf 14161191059) (lf 12685058227) (lf 53332287348761) (lf 85772107743256)) (node (lf 103914386137229) (lf 4501284810151336230938) (lf 495453140528414790) (lf 102266258800686)) (node (lf 1482921) (lf 680003) (lf 132507057856689) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 62125695688749) (lf 114912858284177) (lf 3285391)) (node (lf 47832447000599) (lf 12416639155) (lf 123709622395033) (lf 10469228572)) (node (lf 1318945) (lf 35738222026781) (lf 62129454243881) (lf 117659958689846)) (node (lf 127005875364007) (lf 118210990497927) (lf 134706483585203) (lf 136355548954736)))) (node (node (node (lf 1204363) (lf 32438747488267) (lf 8560262142083443769480) (lf 1990839)) (node (lf 113811198697611) (lf 106114751733905) (lf 16309199059) (lf 3309923)) (node (lf 101715094462613) (lf 101717107974297) (lf 53332555800657) (lf 548894)) (node (lf 53330676293649) (lf 4362592315) (lf 15839543466) (lf 113262583201856))) (node (node (lf 11208417415) (lf 12684992683) (lf 15906480269) (lf 136904835801273)) (node (lf 114910844690577) (lf 102816485367955) (lf 423386749323591750) (lf 100065222246416)) (node (lf 10537361555) (lf 9150449853405433594008) (lf 1089997568963535010) (lf 12886237248)) (node (lf 352291) (lf 4722659249834531618848) (lf 7449927759) (lf 123159127523406))) (node (node (lf 900812294652559497) (lf 97318524510375) (lf 1712209) (lf 909407)) (node (lf 12013756563) (lf 12416622741) (lf 136903762043093) (lf 100065759117336)) (node (lf 846764701413228684) (lf 103916399648923) (lf 15638257891) (lf 117659421818926)) (node (lf 1876149) (lf 1745097) (lf 132506990739632) (lf 133055940280416))) (node (node (lf 918828892453707914) (lf 62125695688721) (lf 132506252353741) (lf 3178789)) (node (lf 47832447049751) (lf 100617327796375) (lf 9150562459341049888920) (lf 102265050841116)) (node (lf 53328528793629) (lf 106115557187757) (lf 132506789404841) (lf 126456051843126)) (node (lf 8486322021408760414342) (lf 963883583378350214) (lf 1099011914909499570) (lf 8486322021408760414342)))) (node (node (node (lf 1105927) (lf 102815948431499) (lf 13893214411) (lf 1117025763931635894)) (node (lf 927837190414786698) (lf 7084346957107568115856) (lf 16309182611) (lf 3309941)) (node (lf 7969714099905612644488) (lf 136902151184567) (lf 4722803383716452892704) (lf 827422)) (node (lf 106113677893777) (lf 4228341815) (lf 1941613) (lf 126456722931776))) (node (node (lf 84122371432583) (lf 15906250925) (lf 61028197523471) (lf 16443613373)) (node (lf 7674638256168252850316) (lf 133603213598867) (lf 119311441748167) (lf 113259361976336)) (node (lf 12550627475) (lf 1531963) (lf 958565) (lf 15033720928)) (node (lf 1400995) (lf 106115288670369) (lf 62129856913489) (lf 133054732320846))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 62128917192781) (lf 8658034801)) (node (lf 86321931657363) (lf 16443154581) (lf 123709622509721) (lf 113259898847256)) (node (lf 17044242358287) (lf 103366643826858) (lf 15638257831) (lf 126455514972206)) (node (lf 56628540153895) (lf 1876181) (lf 67627817787443) (lf 16241279077))) (node (node (lf 43432789811215) (lf 106114751783085) (lf 123709085524113) (lf 3309863)) (node (lf 100615582834823) (lf 1515577) (lf 1654938) (lf 123155772080156)) (node (lf 35736342749201) (lf 12685107381) (lf 132506789159081) (lf 105565599039546)) (node (lf 12416524455) (lf 5973286983) (lf 16443662549) (lf 12416524455)))) (node (node (node (lf 4764917767) (lf 11745452171) (lf 13893197963) (lf 576527280542253112)) (node (lf 97316511015053) (lf 8855301943827363070096) (lf 14564368595) (lf 3244411)) (node (lf 7969822190145161560200) (lf 106115288703129) (lf 15101264032) (lf 16241279006)) (node (lf 123705863905425) (lf 4228309023) (lf 16175177901) (lf 13825065027))) (node (node (lf 110511187370119) (lf 1433647) (lf 4058707078016750108686) (lf 1933500)) (node (lf 3422740499) (lf 1482805) (lf 14430134423) (lf 126453501706256)) (node (lf 103914654638235) (lf 67624059232283) (lf 2007269) (lf 16241279011)) (node (lf 1384611) (lf 106115489988768) (lf 4722875450107926216752) (lf 15369683030))) (node (node (lf 11476885643) (lf 96218677297294) (lf 132505178595533) (lf 8657969217)) (node (lf 954862087519248530) (lf 279253966913945622) (lf 136904298930389) (lf 126454038577176)) (node (lf 3468267126628559306774) (lf 102816283967642) (lf 15503777959) (lf 102266795671606)) (node (lf 96218610196615) (lf 56630151012359) (lf 16443662563) (lf 131956831289446))) (node (node (lf 43433863536651) (lf 97318524493969) (lf 8265082710607389065360) (lf 3227973)) (node (lf 118209782145159) (lf 35737953558553) (lf 53332555702301) (lf 133051376877596)) (node (lf 35736342732825) (lf 106115557138589) (lf 8855486620552901755048) (lf 123157785346106)) (node (lf 11879653513) (lf 15638012103) (lf 16443416757) (lf 11879653513))))) (node (node (node (node (lf 1138823) (lf 8560118009301034123400) (lf 15638143177) (lf 2039991)) (node (lf 96216999387271) (lf 106114751766673) (lf 1728595) (lf 3318163)) (node (lf 963870385950048390) (lf 66524816023593) (lf 6376054815) (lf 12214255646)) (node (lf 35736342700049) (lf 12685058205) (lf 15906463915) (lf 133053390143546))) (node (node (lf 10134610055) (lf 7315234859) (lf 15906480331) (lf 16712016089)) (node (lf 97316510998665) (lf 92487031319405306755432466) (lf 16443416725) (lf 9663922192)) (node (lf 32437673615379) (lf 136902151184537) (lf 13060754226330580041762) (lf 12482723875)) (node (lf 1008911880453062808) (lf 4722659250934311747616) (lf 7584211047) (lf 16241279043))) (node (node (lf 756688309946753158) (lf 4058562945784431853582) (lf 114363102478478) (lf 1007727)) (node (lf 10403111059) (lf 12148170901) (lf 66526426882073) (lf 10200793112)) (node (lf 6936696433977169445004) (lf 4501284810151336165402) (lf 495453140528414758) (lf 105564793733166)) (node (lf 1876137) (lf 811075) (lf 132507057660081) (lf 15369764960))) (node (node (lf 112710479126669) (lf 62125695688745) (lf 132506252353743) (lf 3293443)) (node (lf 30238650327059) (lf 101717107859607) (lf 136904298930329) (lf 10940022812)) (node (lf 18144022470681) (lf 35738221977629) (lf 66527500754985) (lf 123157516910646)) (node (lf 127005338427527) (lf 127008023109831) (lf 16309313747) (lf 136355683172466)))) (node (node (node (lf 1335435) (lf 10994520700901422022666) (lf 1663051) (lf 1892567)) (node (lf 113811198697607) (lf 132504104607913) (lf 14295916691) (lf 3342691)) (node (lf 119307280490633) (lf 136901614297269) (lf 4722803383716721393744) (lf 13825064990)) (node (lf 88521223381137) (lf 4362592311) (lf 15839346858) (lf 117660629778496))) (node (node (lf 13355901063) (lf 11611234445) (lf 1695823) (lf 1121530463204868280)) (node (lf 6493974569610265067656) (lf 133603213615283) (lf 423386749323591702) (lf 102264245534736)) (node (lf 102814874558603) (lf 9150418326558640242840) (lf 827491) (lf 13825761358)) (node (lf 417827) (lf 106115557171377) (lf 7449927727) (lf 15369617486))) (node (node (lf 2885804043) (lf 97318524510351) (lf 62128917192783) (lf 909375)) (node (lf 14161240211) (lf 16443187381) (lf 119311441764505) (lf 102264782405656)) (node (lf 846763051944411276) (lf 103916399583387) (lf 128108608643271) (lf 123156980039726)) (node (lf 1026919682631073954) (lf 1876169) (lf 132506990543024) (lf 136354475212896))) (node (node (lf 1171471) (lf 62126769446957) (lf 123709085556881) (lf 3260709)) (node (lf 47832446984199) (lf 12282388647) (lf 14161633435) (lf 105563585773596)) (node (lf 18144022437905) (lf 106115557187741) (lf 136904835915977) (lf 131953610063926)) (node (lf 1384489) (lf 1035941177416278150) (lf 2007157) (lf 1384489)))) (node (node (node (lf 1543626759) (lf 12550774955) (lf 1679563) (lf 2039929)) (node (lf 927837190414786694) (lf 8855234388183685070992) (lf 1089988771796639890) (lf 3252619)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 123709622460577) (lf 1875998)) (node (lf 123705863938193) (lf 4228341807) (lf 1639370194458083372) (lf 131954281152576))) (node (node (lf 92918464454791) (lf 12684992653) (lf 4058707078566841499718) (lf 1999084)) (node (lf 7674638256168252850312) (lf 8929061901273753084066) (lf 14564384979) (lf 117657408552976)) (node (lf 12550627467) (lf 33539064487979) (lf 1876195) (lf 15436374118)) (node (lf 1466531) (lf 869298094524989600) (lf 62129856913457) (lf 136353267253326))) (node (node (lf 10403045515) (lf 96768768688294) (lf 62128917192777) (lf 8658034785)) (node (lf 99516339658901) (lf 1499191) (lf 136903762043081) (lf 117657945423896)) (node (lf 52228882915351) (lf 103366643826842) (lf 128108608413863) (lf 131953073193006)) (node (lf 56628540203047) (lf 125358554317000) (lf 67627683438675) (lf 16242221170))) (node (node (lf 43433863553039) (lf 97318524526737) (lf 132505178546321) (lf 3162411)) (node (lf 118207768879239) (lf 35737953558581) (lf 14094516378) (lf 15369207836)) (node (lf 53328528793617) (lf 103916399599773) (lf 136904835670185) (lf 12482797626)) (node (lf 11342766217) (lf 7047159881) (lf 16443662517) (lf 11342766217)))) (node (node (node (lf 9597689991) (lf 12550758539) (lf 1663115) (lf 576527279736946744)) (node (lf 114908697059469) (lf 1466419) (lf 16443416787) (lf 3277179)) (node (lf 1269787) (lf 136902151184565) (lf 15101198496) (lf 16643981342)) (node (lf 123708011454617) (lf 4228243487) (lf 1941709) (lf 14362001475))) (node (node (lf 110512261111943) (lf 61026184060943) (lf 114912858300615) (lf 1056891)) (node (lf 5570224147) (lf 7852171315) (lf 972895731106496662) (lf 131951059927056)) (node (lf 86322065875085) (lf 67623924949035) (lf 1892455) (lf 16241680498)) (node (lf 1417379) (lf 106115221553312) (lf 4722875450107926020144) (lf 126458199326806))) (node (node (lf 13624369291) (lf 1450033) (lf 114912858316945) (lf 8657838145)) (node (lf 1237015) (lf 279253966913847318) (lf 123709622493337) (lf 131951596797976)) (node (lf 3468267126628559306766) (lf 1548349) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 127005338443943) (lf 118211393167559) (lf 16443662547) (lf 133056342933606))) (node (node (lf 25840603750407) (lf 132503030849705) (lf 8855378520966094717072) (lf 3293509)) (node (lf 819738705199775878) (lf 66524816023607) (lf 6510338135) (lf 136349911810076)) (node (lf 53328528777241) (lf 12953559221) (lf 9150634525732254580904) (lf 12483076154)) (node (lf 15637815465) (lf 13490512009) (lf 9150688575524852891828) (lf 15637815465))))) (node (node (node (node (lf 1204359) (lf 1400875) (lf 14564270217) (lf 1990887)) (node (lf 113809185431687) (lf 132504104607917) (lf 12470512450370236071954) (lf 3162467)) (node (lf 1253401) (lf 66524816023577) (lf 6375989279) (lf 12482723870)) (node (lf 53328528744465) (lf 12684992669) (lf 15235375275) (lf 136351925076026))) (node (node (lf 11208351879) (lf 7315267629) (lf 15906513101) (lf 16712016057)) (node (lf 114908697043081) (lf 102816619602099) (lf 1098997070630109332) (lf 10939924496)) (node (lf 32437673615371) (lf 136901614182553) (lf 13060808269526108487714) (lf 12483584058)) (node (lf 1008911880453062800) (lf 4722659250934311682080) (lf 7584211023) (lf 16643981379))) (node (node (lf 900812294115631238) (lf 4058562945784431820814) (lf 114363102445710) (lf 1007711)) (node (lf 12013723795) (lf 16443154611) (lf 66526963769369) (lf 10939990040)) (node (lf 720662262378037388) (lf 4501284809600976371738) (lf 495453140528185382) (lf 11677491246)) (node (lf 1482925) (lf 11953940565911115726914) (lf 132506789224625) (lf 126458870415456))) (node (node (lf 112711552966797) (lf 35737416622097) (lf 123709085573265) (lf 3326211)) (node (lf 47830836371475) (lf 12416639143) (lf 136903761928345) (lf 95667980976156)) (node (lf 18144022470673) (lf 35738221912093) (lf 136905372803303) (lf 12214640694)) (node (lf 8486322024707362447522) (lf 118211393151111) (lf 16309313715) (lf 8486322024707362447522)))) (node (node (node (lf 1335443) (lf 102816082665643) (lf 1486229663507824650) (lf 1892535)) (node (lf 783705509597364358) (lf 132503030800529) (lf 16309215443) (lf 3244397)) (node (lf 119309428007061) (lf 106115288719529) (lf 4722803383716721393696) (lf 14362001438)) (node (lf 106113677893785) (lf 4362592303) (lf 129757540335786) (lf 123158187999296))) (node (node (lf 13356032135) (lf 15906218155) (lf 61028331806791) (lf 8255332411)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 423386749323493398) (lf 105562780467216)) (node (lf 10537361547) (lf 9150449853405433495704) (lf 860261) (lf 14362001443)) (node (lf 811043) (lf 106115557171361) (lf 7449731119) (lf 126457662455886))) (node (node (lf 5033287691) (lf 97318524477583) (lf 53331750412305) (lf 778303)) (node (lf 14161436819) (lf 12685058197) (lf 123709622509769) (lf 105563317338136)) (node (lf 846764701413179532) (lf 102816351084699) (lf 128108608643239) (lf 11677769774)) (node (lf 1368103) (lf 1745101) (lf 132506722107568) (lf 15436914790))) (node (node (lf 25839664226311) (lf 62126769446953) (lf 132505178579089) (lf 3309861)) (node (lf 100615582834835) (lf 12282290327) (lf 1720522) (lf 113260167282716)) (node (lf 35736342749209) (lf 12953559227) (lf 136905372803273) (lf 133053121708086)) (node (lf 3825541159) (lf 1035945575462789254) (lf 13724904574675183108148) (lf 3825541159)))) (node (node (node (lf 2617368583) (lf 102816082649227) (lf 1695947) (lf 576527280542384216)) (node (lf 927837190347636870) (lf 8855301943827497320592) (lf 1744981) (lf 3162491)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 15101264080) (lf 15435874334)) (node (lf 123708011454621) (lf 4228341791) (lf 1974509) (lf 133053792796736))) (node (node (lf 110510650499207) (lf 15906349229) (lf 4058707078566841499662) (lf 16376496316)) (node (lf 7674638256168252833928) (lf 8929043885775664726162) (lf 14564384967) (lf 123154966773776)) (node (lf 837755303000948874) (lf 67624059232307) (lf 1908965) (lf 16107044899)) (node (lf 1859747) (lf 106115490054320) (lf 62129856716849) (lf 123159664394326))) (node (node (lf 11476787339) (lf 96768768688270) (lf 62128917192721) (lf 8658034753)) (node (lf 117108525703317) (lf 31339772698647) (lf 119311441666201) (lf 123155503644696)) (node (lf 2287540397372235497486) (lf 103366643761306) (lf 15504007367) (lf 133052584837166)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 549502933931933746) (lf 16643981413))) (node (node (lf 25840603750411) (lf 132503030849709) (lf 132506252353681) (lf 3277107)) (node (lf 118209782161559) (lf 66524279136309) (lf 14094516378) (lf 126454307012636)) (node (lf 53330676293663) (lf 12685107373) (lf 9150666052579048063176) (lf 113262180548666)) (node (lf 15637749927) (lf 14027399367) (lf 16712114389) (lf 15637749927)))) (node (node (node (lf 10134560903) (lf 6862972516324592599178) (lf 6241755211) (lf 16712114409)) (node (lf 97317584773263) (lf 32439284441139) (lf 14295916693) (lf 3309947)) (node (lf 17044376608787) (lf 136901614280857) (lf 123709555343520) (lf 11678277678)) (node (lf 123708011454609) (lf 1581121) (lf 1941677) (lf 15033172035))) (node (node (lf 92919001391241) (lf 61026049810471) (lf 114912858300559) (lf 1056879)) (node (lf 10134659219) (lf 7852204085) (lf 1777753) (lf 133050571571216)) (node (lf 103914386186389) (lf 67623924949019) (lf 61029808365607) (lf 16644333688)) (node (lf 1482915) (lf 581699) (lf 4722875450107657584688) (lf 131955757547606))) (node (node (lf 13624500363) (lf 35737416622125) (lf 123709085573321) (lf 3162371)) (node (lf 30238650343447) (lf 279253416822489110) (lf 136903762026649) (lf 133051108442136)) (node (lf 3468267126628559273998) (lf 35738222026805) (lf 1908841) (lf 12214362166)) (node (lf 100616656707719) (lf 127007486189767) (lf 16443662515) (lf 136354877866086))) (node (node (lf 43433863667727) (lf 106114751783057) (lf 8855446076609906966672) (lf 3342661)) (node (lf 963853893275631750) (lf 66524279136297) (lf 6510338127) (lf 286750)) (node (lf 35736342732817) (lf 106115557073053) (lf 9150666052578913616040) (lf 15369453626)) (node (lf 12416524425) (lf 14564335817) (lf 2040051) (lf 12416524425))))) (node (node (node (node (lf 1335431) (lf 32438747504683) (lf 15638012041) (lf 1990871)) (node (lf 113811198713999) (lf 132503030833297) (lf 14430150867) (lf 3228003)) (node (lf 84122774184073) (lf 106115288719541) (lf 1843297) (lf 12885426206)) (node (lf 53330676293657) (lf 7084401006900703232156) (lf 15839543498) (lf 12885450816))) (node (node (lf 13355835527) (lf 11879686315) (lf 14027432077) (lf 136905641238745)) (node (lf 114910844559501) (lf 100617462112403) (lf 1761367) (lf 95667175669776)) (node (lf 102814874558611) (lf 9150449853405433594024) (lf 16309346531) (lf 12885426211)) (node (lf 319523) (lf 4722659250934043246624) (lf 7584210991) (lf 117661569302606))) (node (node (lf 900812294652502150) (lf 4058562945234340462606) (lf 113813011087502) (lf 1007679)) (node (lf 14161207443) (lf 12685090997) (lf 123709622509781) (lf 95667712540696)) (node (lf 846764701413228692) (lf 103916399648939) (lf 495452590436827174) (lf 113261375242286)) (node (lf 1876141) (lf 1679561) (lf 132506990739664) (lf 131956428636256))) (node (node (lf 918828891648401546) (lf 62126769446959) (lf 132505178595473) (lf 3350935)) (node (lf 30238650327047) (lf 12416639127) (lf 9150593986187843240136) (lf 100066027552796)) (node (lf 35736342749213) (lf 106115557187765) (lf 132506789404873) (lf 15369420854)) (node (lf 8486285992611741450374) (lf 127007486173319) (lf 16309182643) (lf 8486285992611741450374)))) (node (node (node (lf 89070240874630) (lf 11745468587) (lf 13893214411) (lf 1761463)) (node (lf 927820697673220230) (lf 132504104607889) (lf 14430134419) (lf 3285391)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 4722803383716721328160) (lf 15033171998)) (node (lf 123705863938201) (lf 4362592287) (lf 15168258218) (lf 15369502784))) (node (node (lf 7305658333200028598407) (lf 12685025453) (lf 61028331806735) (lf 207815952973882)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 423386199232135190) (lf 9664225296)) (node (lf 12550643867) (lf 9150449853405299277976) (lf 893029) (lf 14362632278)) (node (lf 1368227) (lf 106115557105825) (lf 1974385) (lf 131955220676686))) (node (node (lf 9597722763) (lf 96218744414351) (lf 62127843434513) (lf 576527829895462974)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 136904298930391) (lf 10201096216)) (node (lf 18144022421519) (lf 846779546229620890) (lf 15638257863) (lf 15369355310)) (node (lf 30239724216359) (lf 1876173) (lf 1990771) (lf 16108003440))) (node (node (lf 25840603766799) (lf 62126769446929) (lf 132506252353737) (lf 3326245)) (node (lf 118207768879251) (lf 828762948696850582) (lf 1720474) (lf 117658213859356)) (node (lf 53328528793625) (lf 103916399665309) (lf 136905372803241) (lf 136351656640566)) (node (lf 11879653543) (lf 1646665) (lf 16712114419) (lf 11879653543)))) (node (node (node (lf 4764852231) (lf 12550791339) (lf 13893197963) (lf 576527280542384184)) (node (lf 1187857) (lf 8855301943827497287824) (lf 6241853525) (lf 3187075)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 123709555343520) (lf 16107044894)) (node (lf 106113677861009) (lf 4228309039) (lf 16175177933) (lf 136352327729216))) (node (node (lf 92919001325703) (lf 15906218125) (lf 4058707078566841466894) (lf 1999036)) (node (lf 1204243) (lf 8929061900174174208146) (lf 14430134471) (lf 15369109520)) (node (lf 51131384569883) (lf 67624059232299) (lf 1941733) (lf 16107462768)) (node (lf 10773348927599370633250) (lf 106115490054304) (lf 4722875450107926216784) (lf 14362124374))) (node (node (lf 13624270987) (lf 96768768655502) (lf 123709085573325) (lf 8657969249)) (node (lf 810733705035423890) (lf 279253966913945638) (lf 136903762043033) (lf 15369175064)) (node (lf 3468132018089646800910) (lf 846779546229620890) (lf 15504007335) (lf 136351119769646)) (node (lf 100617059377319) (lf 56630687948871) (lf 549502383035138098) (lf 16644874360))) (node (node (lf 43432789794827) (lf 106114751783081) (lf 8855446076609906966728) (lf 3350935)) (node (lf 118209782145171) (lf 35737953558569) (lf 53332555767837) (lf 131951865233436)) (node (lf 18143888220177) (lf 12685107357) (lf 9150666052579048063144) (lf 117660227125306)) (node (lf 12416589993) (lf 14564270279) (lf 16712114357) (lf 12416589993)))) (node (node (node (lf 11208302727) (lf 1417261) (lf 7315628109) (lf 16712114393)) (node (lf 114909770817679) (lf 32439284424723) (lf 16443449557) (lf 83572547584016)) (node (lf 17044376608779) (lf 106115288604825) (lf 123709555343520) (lf 12214255651)) (node (lf 864779649611399312) (lf 70922862567481) (lf 16175177933) (lf 15435874371))) (node (node (lf 110511187435657) (lf 61026049777679) (lf 113813078204559) (lf 1056863)) (node (lf 12013707411) (lf 12416622771) (lf 66526963769431) (lf 136349106503696)) (node (lf 103914386186381) (lf 4501284810151336230954) (lf 61029808136231) (lf 100067235512366)) (node (lf 1417385) (lf 614467) (lf 132507057856721) (lf 133055269191766))) (node (node (lf 86321394720907) (lf 26941189365777) (lf 132505178595529) (lf 3187075)) (node (lf 47830836387863) (lf 101717107957927) (lf 136904298930377) (lf 136349643374616)) (node (lf 3468267126078467915790) (lf 35738222026797) (lf 66528037642343) (lf 113261912113206)) (node (lf 100617059360903) (lf 113812943986823) (lf 134706483716307) (lf 133057014022256))) (node (node (lf 96216999387275) (lf 132504104607919) (lf 8855446076609906933904) (lf 3342667)) (node (lf 963870386017198226) (lf 66524279136281) (lf 6510338079) (lf 1335326)) (node (lf 53328528777233) (lf 12953559213) (lf 15906660555) (lf 126456320278586)) (node (lf 15637881001) (lf 15638077641) (lf 2040039) (lf 15637881001))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f9635a82690e95 0x1f9e134826f0e85 0x1f9c35382670d59 0x169427e84328fcf) (w 0x16943d647e98896 0xff41e947eb8b46 0x111c1fa84428fdb 0x1f642d387508fdf)) (q (w 0x168c2d587528fe3 0x1bc12147f18fe2 0x1fd613283a68fe7 0x1f2a3fbc1d30a8d) (w 0x110a3fcc7c50abe 0x1ff604387fb88b6 0xf4a3ffc26f074d 0x157c30a44d589aa))) (q (q (w 0x200e18283a69003 0x20160ba84ff0a21 0x572403c26f0b79 0x11543514809871e) (w 0x168c327480b8e2e 0xe2c17d82d6901b 0x20460e68542901f 0x1fb2409c41509d9)) (q (w 0x205622287ed8842 0x205e22d846107a5 0x164c33c86930d19 0x85c12c4593878a) (w 0x1a360e982408cf3 0x161a40cc4490a21 0x2076276881b8bbe 0x1bda40fc267074d)))) (q (q (q (w 0x85c382482186c2 0x1442412c7011047 0x1c1a413c455030a 0x111a414c75b0732) (w 0x5c435a4815902a 0x12fc288482b82ea 0x6cc158800e905b 0x20c61338240905f)) (q (w 0x186a419c55f0a89 0x15c2c548358abe 0x3740ae483784aa 0x20ee1cc816f1073) (w 0x20f6114822d0c69 0x1fb241fc5950b8d 0x13bc28c851b0932 0x16542c3484189e2))) (q (q (w 0x21161c783a49087 0x1dc2423c3190395 0x1472424c38106ee 0xddc1a9484b88c6) (w 0x213e397800e909b 0xe92428c313021d 0xe0438348538712 0x215e14583ba90ab)) (q (w 0x1c1a42cc46f0a39 0x1b5242dc70f0cb6 0x1c1242ec6cd0cb6 0x4b4007485f8722) (w 0x4bc39288618252 0x1ca6394800e90c7 0x3a432c731001d 0xf8c22047258e4a))))) (q (q (q (q (w 0xf4c22b851a90cf 0x21a628c84e109b6 0xdfc31c82310771 0x211e18f884690d7) (w 0x1352436c40f09e1 0x78412944d58996 0x21c622b83d290df 0x1e9a439c78f0f12)) (q (w 0x1e2a43ac70b0a06 0x1c3243bc7070a06 0x21d643a85050a02 0x21e629b85390c65) (w 0x146c43dc4ed0fda 0x17ec212863290fb 0xe54383487f87a6 0x1c8400748818712))) (q (q (w 0x221613883b89107 0xbec3e0488786fe 0x1dba444c78b0ec2 0x222e3b18761097e) (w 0x1d8c3c682fb0f95 0xd9c13b81ca911b 0x1d643b387210e7e 0x9c40e54721845e)) (q (w 0xa8c3308674911f 0x1cbc0e542a38cd6 0x6cc1a846618f72 0x14e431a46758362) (w 0x19d4423872f8a6e 0x22461bf83b88ceb 0x224e38b85a50e15 0x199e0db86670cdd)))) (q (q (q (w 0x1c0a337c41709e1 0x31c27748958716 0x140c27d870e912f 0x223e13b888e9133) (w 0xda41da822706a1 0x22761b683529137 0x162a44fc21704a5 0x9fc1da48a1842e)) (q (w 0x229629385889147 0x229e38386550e35 0x22a632886590f2d 0x22ae32886570f95) (w 0x22b63c686530f2d 0x22b432d86550f95 0x1d8c329876e915b 0x72c4478890915f))) (q (q (w 0x223e39887c30e96 0xdfc448c2850771 0x22ce0ae87169163 0x1d2245ac15d0e01) (w 0x1ee245bc7010a06 0x1d0245cc7130a06 0x1c1245dc701072a 0xe4e45d839b0726)) (q (w 0x22f63a385050e01 0x1c2a45fc1e104b1 0x1bd2460c7150b52 0x1e0a461c77f06c2) (w 0x1c02462c6f906c2 0x1d0a463c707071a 0x231e463838f0736 0x232638a88330e2d)))))) (q (q (q (q (q (w 0x232e38d85050f65 0x233638d85030f81 0x1c5438b85a31191 0x233e38e800e9193) (w 0x23463d385a90f75 0x1c32395c72b001d 0x226644c87b509fe 0x234e3e284ff0e29)) (q (w 0x235638984ff0f85 0x1cc639884ff0dfd 0x1f72464c8c90e35 0x95246bc7c50ca6) (w 0xe6c12248d9842a 0x79e0d781e691b7 0x15ea46ec1f50b99 0x237e2e585c907fe))) (q (q (w 0x23860eb827704ad 0x1dfc38a81210de9 0x1f1c32987e091c7 0xa941a848ab9156) (w 0x1732473c36711cb 0x162a474c3fd0806 0x12fc3ab48eb80b6 0x8d42c548ed8e92)) (q (w 0xf3424048ef8452 0xf9c22248f18792 0xcb40e0832891e7 0x6fc0e2832a8653) (w 0x23d62618618865b 0x16da47bc2a10681 0x121c25d48f98abe 0x6fc0e2832691f7)))) (q (q (q (w 0x23fe0f881e491fb 0xf4a480c4c50c31 0xf942234903890e 0x241e0ff8408920b) (w 0x242630586070fb5 0x24243dd86050f7d 0xafc16383529213 0x243610282469217)) (q (w 0x433486970cb9 0x182c3e0490f836e 0x18043dd49118fba 0x1efa488c9110bfe) (w 0x1f02489c5fd0c02 0x244c3f189158c0e 0x1d8430487be922f 0x183c303876c9233))) (q (q (w 0x197400049199232 0xfd41f6465d8cbe 0x240617f89008cbf 0x110a48dc2ff05b5) (w 0x105c32fc4470cbe 0x9541028342923b 0x248644483a2923f 0xe8a491c25b0749)) (q (w 0x96c1d3492586b6 0xbe417d86de924f 0x7960d781e49253 0x24ae39f82fb0e85) (w 0x872496c2ff0c31 0x15409788610116 0x24be22f83d290c3 0x1eca498c1d3048d))))) (q (q (q (q (w 0x14a2499c7a70c02 0x163a49ac1b50a66 0x162249bc05900b6 0x1e3249cc2050b22) (w 0x1054223493b8746 0x172c1ff8478927b 0x1414387493f8b92 0x15c2c749418f52)) (q (w 0xbec1d3494380aa 0x251e22a85b6928b 0xb5a4a4c5950b11 0x17ac2ea494b83a6) (w 0x13f427f870a929b 0x253e20a89419282 0x95a4a8c5eb0c65 0x85c12a4953805a))) (q (q (w 0x255e13385ba92ab 0x18ca4acc2a105ad 0x12dc276495b8b2a 0x257e17d870692bb) (w 0x175a4b0c05909e1 0x16442dd49638542 0x17fc2fe852892cb 0x1824306852892cf)) (q (w 0x25ae0da852892d3 0x111c22183db0901 0x1d2c3f2824292db 0x13b23f2c64d0c92) (w 0x1f94045800f091e 0x1ac4a082050e62 0x16543e3858f00aa 0x181c46a896b0b0e)))) (q (q (q (w 0x1f9644c860b129e 0x25be098848f09e9 0x21c042821d001e 0x167439887e512e3) (w 0x163c02a89410b0e 0x182c30388d512d6 0x25c23f2c94f1132 0x251c351497180aa)) (q (w 0x1c6c38b855f12e2 0x192431f87e509fe 0x163c46986010e62 0x161c2ca859d0b22) (w 0x182c30388d512d6 0x1cc64a0894f1132 0x1cc43f2c95d088d 0x1cc64a788991282))) (q (q (w 0x91244cc49f0bf5 0x37416c48d383a6 0x12ea4a0c2ff11ab 0xb624a3c4d501de) (w 0x9fc38b494f8542 0x25462c8895092d7 0x13ba4b8c5eb0c6d 0xb3c31949738262)) (q (w 0x8bc12a49758c72 0x7bc12a49778452 0x25ee2c8863292f3 0x124a4bec48909d9) (w 0xc341da497f8936 0x260e14480aa9303 0x171a4c2c45f0889 0xd6c1d249878ace))))))) (q (q (q (q (q (q (w 0x262e23185149313 0x1ffa4c6c41509e9 0x18da3ffc64d0c7e 0x17d431b498f86da) (w 0x16ea4c9c36d1323 0xfe4101499584b6 0x99435d43fb87f6 0x8e413389978ea6)) (q (w 0x265e3f389969333 0x16ea4cdc5eb0c2d 0xbfc3cb499d8fce 0x268620783d2933f) (w 0x1c1a4d1c4c7099a 0x269e3c489a58a0a 0x26a63c684ff0e0d 0x111a4d5c48d09e9))) (q (q (w 0x117443949ad87c6 0x157c30b48738f12 0xf6e1ed8440935f 0xa624d8c78910e6) (w 0x7ec2bd49b3838a 0xf4a4dac5c70b96 0x10141e949b7893e 0x13341e949b9893e)) (q (w 0x8bc1c349bb898e 0x26fe23185ca937b 0x12ea4e0c4df07a5 0x6fc19749c39376) (w 0x269e20a89a6938b 0x1e3c1e989a51361 0x10942c349a5934e 0x182c2598515126a)))) (q (q (q (w 0x121c4d289a7091a 0x26a443b89a709da 0x26962c8858690ef 0xa5614b81bf0529) (w 0xb6214bc55d0405 0x106c27849a785e2 0x26c62af85b89353 0x21c24e3c4150881)) (q (w 0x1b14007487188ba 0xeec16383b88d8b 0xa7414f890e9393 0x6e60dc800e9397) (w 0xee41db81f70655 0x273e23783d2939b 0x14624e8c3ff07a5 0x274e1e383cd09d2))) (q (q (w 0x9124eac55f0b79 0x276635989d784d2 0xeda4edc2af06b1 0x16ea4eec3bb045e) (w 0xff428c49df889e 0x127c31949e18a36 0x1d1c280874893c7 0x279e2f7863293cb)) (q (w 0x27a639f82f90d8d 0x14421fdc3fb07d9 0x104c27849eb88aa 0x27be1b0885293db) (w 0x27c6323863b0745 0x1cfc4f9c06f0d51 0x174415181b693eb 0x19140ac42a38576))))) (q (q (q (q (w 0x3241a481348577 0x140c06f815893ef 0x674235851a93f3 0x181c305852893f7) (w 0x27f609089f88a53 0x178616285e10bf5 0x11ea4ffc6550745 0xf2428a85190326)) (q (w 0x19643274a01879a 0x281614585c89407 0x281e2d2844b0869 0xeda504c39502b1) (w 0x136c1e94a0b831a 0x13644e04a0d89c2 0x273e23489ce9383 0x283e16282cf06a1))) (q (q (w 0x562508c07102b5 0x186a509c3950242 0x1b0250ac55f098a 0x96250bc69f02ca) (w 0x14c221497992f2 0x16b43274a1980b6 0x28763f8864e9437 0x104450fc59b0b0d)) (q (w 0x288e22585b69443 0x12b2512c41b0b1d 0x113421a4a2781c2 0x572515c0711453) (w 0x1c44044a2d80e2 0x28c607484ac945f 0x28ce1cc80e902b1 0x79a51ac2890775)))) (q (q (q (w 0x16a43274a3783de 0x28ee1bb86e49473 0x282a51ec11b13f1 0x19f41e24a3f86d6) (w 0x2906018810e8cfb 0x1cfa521ca310e01 0x20043a94a458732 0x291e0b081589003)) (q (w 0x2352524c55f0a81 0x1ac0ae48d58732 0x29360cd88689497 0x293e2d4855f1445) (w 0x231c03880e91169 0x6640cd86a70e02 0x29463a3851902c2 0x1d42423c8470775))) (q (q (w 0xf5c21948019002 0x295652886c694a7 0x12f447684c30e96 0x110c013844094af) (w 0x296e261892c94b3 0xeda52ec46314b1 0x130c52a4a5f8336 0x290c39f4a55897a)) (q (w 0x29863a488ed1487 0x290a531c28b0769 0xf5c530874b14aa 0x13b420a874713ca) (w 0x17f439f87490eae 0x18143a886090c0e 0x110452c83ec9487 0x1b1c06f84ac94ab)))))) (q (q (q (q (q (w 0x288e32b8a2294c3 0x1c02532c3d70951 0xe4a533c6a702e6 0xf4a534c8c706da) (w 0xa3c4234a6b8912 0x5bc3a186a70d8e 0x1c740b0817502e6 0x23b4286471d8e9e)) (q (w 0x279452b8a64908f 0x108c2128a550e8e 0x295e3ab87490ea2 0x24ac17f819b0d8d) (w 0x295c5354a6d8e7e 0x181452184830e9e 0x17f430386090e7e 0x29be06e815894af))) (q (q (w 0x13b2538c41114a9 0x1c43804a738826 0xf1633d83c494eb 0x19ee2af86510c29) (w 0x1c02112c2250b25 0x1c421a4a7782ea 0x29ee1d2874294f3 0x231a53ec3d70fd1)) (q (w 0x29143804a7f8336 0x2a062f88632948b 0x2a0e38083d71461 0x2a16276840b0865) (w 0x1d1a543c36b06a5 0x204c4f24a899026 0x2a2e2b285c693cb 0xe9a546c19d118d)))) (q (q (q (w 0x6cc15b4a8f85f2 0x17ee29c85fa856f 0x87215ac1b30569 0x6bc0f4421d8362) (w 0xace0d982b283d3 0x15d22bbc5350aed 0x14d42bc45758a6a 0x15f629a857c8af3)) (q (w 0x265a2bdc5350af5 0x6bc47f4997873a 0x26e629c89b891ff 0x259a44cc5391131) (w 0x6d44b44967836a 0x178629c85e092d3 0x231a294c1b50a51 0x14c42f64a91873a))) (q (q (w 0x201632d88048bdb 0x82a206c3bf0819 0xf0424241a98352 0x7560d381d48417) (w 0x1492242c1ad0a45 0x13fc41d4523835a 0x20ee32989008a4b 0x19d2413c657104d)) (q (w 0x195c4f5467586da 0x21860d888609203 0xb72151c5310545 0xe644a043918722) (w 0x27ae1cc82d89283 0x27f2549c4fb0959 0x13f42884a95872a 0x2a662828a10952f))))) (q (q (q (q (w 0x293a54dc4ff02b1 0x195c2db4a4f8cae 0x28563298a14953b 0x21fa513c4c1144d) (w 0x22f445a487f90f2 0x198e3318000916b 0x6da000c6650001 0x19ac0db46658cd2)) (q (w 0x6de33681b68cd3 0x18ba335c6990c5d 0x1a74317466d8d36 0x18be34a862e8d33) (w 0x19ca342c6970d09 0x1a5c31746738d2e 0x1a1e34986868c5f 0x198a334c68f0cd1))) (q (q (w 0x1a0c1e246638d06 0x633b8000878b 0x3a0d7c1af001d 0x6d400741bd837a) (w 0x6c60d8800e836b 0x3a0d9c1b3001d 0x1bfc00741bb8376 0x1a0e399800e8cef)) (q (w 0x3a347c73b001d 0x1b8c00746938e6e 0x1a5e39e800e8d2b 0x72a007c6a5001d) (w 0x2c0e54007800e 0x3600681ca8017 0x148a0e5c3c30909 0x14ac0e544858786)))) (q (q (q (w 0x121629584848397 0x28ca291c49b0bc1 0x13f450345e18a06 0xa8e0d582a28d37) (w 0x2a5234ec05911d5 0x5cc54c46a582c6 0x1bfe2818a308dc7 0x1cce521874f14d5)) (q (w 0x178c39bc4130b0d 0x1cce5218a570e66 0x1cee00580070365 0x27aa39ec59f1369) (w 0x56c38048eb81d2 0x28c61ea8432940f 0x284a519c3050745 0xdf41dc4a4381be))) (q (q (w 0x29ae2278a7894af 0x11ac53cc1930a35 0x249e49385ca953f 0x2c0068007119d) (w 0xc7c18c82851543 0x2a8e3a783b70772 0x18e2552c16d13f1 0x3a40ae4aa786da)) (q (w 0x2aae0b687009553 0x2ab608d848309dd 0xc845504aaf8956 0x16da558c74f0636) (w 0x16442db4ab38b4a 0x52405383b8956b 0x37c2554ab786d6 0x1c0455dc4c31573)))))))) (q (q (q (q (q (q (q (w 0x16445594abd8d8e 0x2b062c88994957f 0x1cfa561c49b0c6d 0x16943274ac594de) (w 0x2ae655c8700958f 0x20d2564c025035d 0x17ac4004acb860a 0x130c3068a690c6e)) (q (w 0x29fc363860f0e92 0xe4a400c519148a 0x127c5488743131e 0x1d5c3a783d31002) (w 0x2a1424184a89003 0x183c3a484c307ae 0x1d1c53f84490d8e 0x192c4c585190a2a))) (q (q (w 0x2a16522860d0ea2 0x11242318a530e8d 0x18343a8864b0a36 0x294e276840b148a) (w 0x2a240abc07102ad 0x2a34353870101be 0x1b1c08d8a5302c2 0x126426d874909de)) (q (w 0xf4c4008a85098e 0x18da400c7570e9e 0x204c24d8a539312 0x6643a187e708f6) (w 0xf4c26186c70336 0x2a160b087530e9e 0x1c04363860f1589 0x58428a847b0332)))) (q (q (q (w 0x13bc08d88130a32 0x2a263a783d3090e 0x2a4606f8aaf13f1 0x11ec0cc87010d8e) (w 0x2a243a48a8502c2 0x294a557c5190a2a 0x5840cd87430fce 0x1b1a529c75308ca)) (q (w 0x120c24d8a531572 0x1d245428aaf1026 0xf4c28c85151512 0x29644674a538e9e) (w 0x1d5a542c4eb1432 0x2842529c80114a6 0x1c0423a86a702c2 0x262c3a384ef0236))) (q (q (w 0x2af2508c5150a32 0x126c4ad4a898336 0x1d3c1e98a11155f 0x193a508c80114a6) (w 0xdb43a08a538c5a 0x2ae63a985a50c6e 0x18dc1ad8aab0745 0x2ae43a14aab860a)) (q (w 0x27e2555c7471556 0x204c5554ab982d6 0x136c24f86c712b6 0xf4c4008a110932) (w 0x1ccc3aa87570e9e 0x284614983b49003 0x7040e282c906ce 0x266c25240d781ae))))) (q (q (q (q (w 0x29b409a855f01ae 0x182c30780c30ea2 0x66c0ca88b71386 0x13b421d805b0e9e) (w 0x1454232898b0ea6 0x35e28c84ef117a 0x270c4a380f3119d 0x1ffa4cdc74f116e)) (q (w 0x1d0c4cd86c7060a 0x10ec3a986a701ae 0x16c45e898b08ca 0x14640b084ed09de) (w 0x121c45b40d78a2a 0x12644f240d781ae 0xf4c40080d7098e 0xee206bc7570e9e))) (q (q (w 0x1462400c28506d2 0xf4c06b88bd89b2 0x180c522499b8e9e 0x37c0ae49c381ae) (w 0x29b62ff8a1c93cb 0x18ca555c11b09e1 0x102c2764abd8bea 0x27a44f84ac58906)) (q (w 0x264c31b874306b6 0x193c31687410bea 0x13643a385a914a2 0x180c39f85ff0ea2) (w 0x17824c9c6010e92 0xd2c10e49e98236 0x13c42c7893714a3 0x18dc3198235082a)))) (q (q (q (w 0x270c4b389930bea 0x1ccc3aa899b02c2 0x264e3a783d301ae 0x22da4cdc5990b91) (w 0x35e06b89930c02 0x17ea45bc2cf0c71 0xc3c5054993859e 0x18cc4c986389387)) (q (w 0x2a863a78aa09327 0x2a82566c22f0c71 0x264a567c28d050e 0x5842874ad193c6) (w 0x1c7638e870095a7 0x2a8256ac28f0771 0x172256bc31f0632 0x173256cc5cb07fe))) (q (q (w 0x149c2c34adb851e 0x2b7e12d885295bb 0x185430d82bd0bd9 0x17245678478857b) (w 0x264c1e483cd0b8e 0x17ac16786150aba 0x17b63ab86390c66 0x10cc02680130001)) (q (w 0x82c3408acf886e 0x2ee25484ad0176 0x141c21585950bd9 0xdec1448aa08417) (w 0x17b643583b70776 0x6040bf87430d4e 0x165c39b468182c2 0x16a430587508e6f)))))) (q (q (q (q (q (w 0x1d0c56b86c695c3 0x1a060c0817b0d02 0x892570cae10c9d 0x157c2db85bd083e) (w 0x106c52884ee844b 0x161c2c4849b0452 0x16544ad89930c72 0x1d143a682250ea6)) (q (w 0x89629d89350eae 0x2b1c2e7820b0ea5 0x1d3630287508417 0x193c10587550b52) (w 0x29460ba83a28417 0x82e1058ae111d9 0x18e41a582290439 0x121c4c94ae189de))) (q (q (w 0x161c2c4841b15c2 0x2b8e2ca860b126a 0x1b9438081690a21 0x26a2572c4ef025e) (w 0x17e44c94ae78266 0x2ba62b482871542 0x21ac1b686751415 0x5840b487430dca)) (q (w 0x172a575c511100a 0x16544ad883f15d2 0x112c22687530d4e 0x2bac3804ae98892) (w 0x2bb62f5898e95d7 0x1b1c0c3892d0e86 0x1cfc574851115d6 0x1d0447687570c1a)))) (q (q (q (w 0x24b610587550c5a 0x16544da83c91325 0x1d3c224844b0ea6 0x264c24d8ae095d3) (w 0x2b862ca895b0b12 0x2992575c5eb0cf5 0x1d444768ae50906 0x1d044968ae90e92)) (q (w 0x24b610587550c5a 0x112c2884a658c0a 0x2ba61b6835495cb 0xd4a577c5d90b11) (w 0x2a0c39f4af1825e 0x23b453287510c12 0x2b82496c92d0e92 0x2a5a532c74f0a52))) (q (q (w 0x4bc372870102d2 0x2ad44c94a8389de 0x1d4c3a8855f0896 0x2a0c243860b0eae) (w 0x29943a9844b0c86 0x1d54316874115ce 0x12ea541c20b125a 0x102c46780f31462)) (q (w 0x112c27784ed0262 0x28c65738a650ea6 0xd54579c2c10569 0x190c55a4af586b2) (w 0x1d442af89930896 0x1b1c51884870c16 0x1d4c54184bd098a 0x18b43a08ae714ca))))) (q (q (q (q (w 0x82c32187570eaa 0x82e4968607125a 0x24b61fe8403107d 0xd52518c2ff1429) (w 0x2a0e10d8a658256 0x2bde27880cb0925 0x2be61e6841314e6 0x13b257dc9cf0a35)) (q (w 0x13845304afd8926 0x84c1aa4a61897a 0x29d421b4aff86d2 0x2bec263851894eb) (w 0x11bc23480d69603 0x102c2784b038a2a 0x10941e68992960b 0x1d2c4f0851b01ae))) (q (q (w 0x166c4c94b078416 0x1d2c06b83cd1613 0x16944ce4b0b8416 0x17ec2c18a0e961b) (w 0xdb4241863709da 0x18b43a08b0d1512 0x1d4c2248471158e 0x1d5c3aa8b030a2a)) (q (w 0x1d2c4c98591160e 0x2a2658583c90416 0x1b1c0b08a910e01 0x82c3a58b0b09c2) (w 0x1d245838a89097a 0x7041658a109513 0xdb42ce86370bf6 0x2c34327862d0e82)))) (q (q (q (w 0xf243aa89930b22 0x2c0c3a985a50892 0x2a24266851508e2 0x2846105874b1616) (w 0x362530c3d714c1 0x2a2608b8119017a 0x2844399892d1605 0x29d2548c20b0e96)) (q (w 0x1694302875107ae 0x1a9c2248a910ea6 0x1d2c508873308e2 0x82c3a585150416) (w 0x29d4303874894eb 0x29843804a759422 0x1ccc53a84cd0e92 0x1d34105874b1422))) (q (q (w 0x17fc3a8420b9422 0xeea3a6c20b1472 0x112c2874a11851e 0x281412d8a7a9473) (w 0xf4c550856d15b2 0x17dc1ad84130452 0x18e42c385890bea 0x29863a7859512b6)) (q (w 0x8a43408a3b0439 0x18e42c385890836 0x15b441f46818b2a 0x29d618883b49477) (w 0xf4a53dc5970b0d 0x82a264c4d30992 0x13741e944d38bfe 0x171a563c4e51523))))))) (q (q (q (q (q (q (w 0x2bdc2764b038b2e 0x1674477863895ef 0x1a063408a60960f 0x18e2530c12909dd) (w 0x104c50f4b0b8702 0x16741ba8638961b 0x2c461b88636961f 0x1a041054b138bee)) (q (w 0x1b1c513873e8d03 0x2bda18ac325062a 0x2c5e53e8b158816 0x11dc1bb8069015d) (w 0x18742b981fb0c6e 0x18ac2fa8b169633 0x1a9c363803d1632 0x2a4c03580710982))) (q (q (w 0x2c3439f80e9116a 0xc54215860315ce 0xf5c49a86810ea6 0x2a843a484d30ea2) (w 0x82c3a58b0f1626 0x1d0c4248a0a8d03 0x5bc0ba86e50d8e 0xf5c18a868102d2)) (q (w 0x1d2c26987510e92 0x1d045898b0f1542 0xd2c2c643158416 0x104c4f6859b0c72) (w 0xd5406482b48b1b 0x180418a468186a2 0x1c043aa862d0416 0x37c54943158e9a)))) (q (q (q (w 0x13942c68a908dcb 0x24d41eb86e50d8e 0x1d3c3a484d30ea2 0x82c30084bd0416) (w 0x1d343168741062a 0xc563aa874b0e02 0x35c21983c91629 0x1d443a48af907ae)) (q (w 0x145422486430bfe 0x180418a820b0e9a 0x133c57c44d38416 0x1d3c18a84d31382) (w 0xe1431c43158416 0x62428744d38b3a 0x45a3a6c7430b1b 0x17dc5504a0b807a))) (q (q (w 0xf241e680d69523 0x2c564e7883e81af 0x18da581c9cf1605 0x1840554b17846a) (w 0x2c6e2d086349633 0x12241e9859f13cd 0x82c2fe8314963b 0xc561b483b48417)) (q (w 0x2c7e409849915ed 0x1434590c16f0e01 0x12f426b86c71647 0x11041fb8a54964b) (w 0x2ca624c8812964f 0x2bda503c06b140d 0x13741e98b2b881e 0x12f459144dd89ca))))) (q (q (q (q (w 0x1d3c59284dd0d8e 0x13763a5820b0e8e 0xf4a272c22d0439 0x167431a4b238bea) (w 0x2cb624d8812964b 0xf4a595c3cd1655 0x8408a4abd957a 0x281a597c3ed0056)) (q (w 0x7e40224a078236 0xf2457b4b318776 0xeda599c41514aa 0x2b4e558836d15a6) (w 0x17d459ac34b0c6d 0x1a9a59bc3d309e2 0x1d0c59b84610b1a 0x29b4316874115a6))) (q (q (w 0x11242c7822d0eaa 0x1d1c20a8587084a 0x11863a789670416 0x2cb43158ab10e99) (w 0x117c2df86a707a6 0x1124212846108ce 0x161c2c7822d1666 0x17fc1058747082a)) (q (w 0x13743a789670c02 0x2c241e944618e96 0x163602a844289bb 0x139a3a0c4190b1e) (w 0x1d362ca892d13c6 0x29ea536cab50b0d 0x281c2784a7b8822 0x25bc4674a07882a)))) (q (q (q (w 0x8b43a08a59043a 0x1d0620a85870b1e 0x204c27880cb1509 0xdec55048cf882a) (w 0x65c2f64a8586fe 0x9ac13686668bdb 0x161c2248ab484d7 0x1fc42af84150e82)) (q (w 0x14a410587470ea6 0x1d0630587510e9e 0x1d02569c4150b0d 0x1d06230875715c6) (w 0x7462b181d10a85 0x1c72571c36d06a1 0x29dc3a18aa311de 0x1c7620a8b210d8e))) (q (q (w 0x24ae17885ed1255 0x233a2f6cad70bd9 0x82c3a3850b0892 0x1d2c230874111da) (w 0x1d060c883b688c3 0x110a53bc3f90881 0x4c427a4aa38832 0x10443fd4ad78922)) (q (w 0x2c2621185c68ff7 0x24ba599c4110881 0x117c1ed492f88b2 0x29c61e38a7087b7) (w 0x24b459bc9e307a5 0x15a45024b398b2a 0x2cf615883589677 0x211e30385fd108d)))))) (q (q (q (q (q (w 0x1cfc17f892b0d8d 0x182422a86a70c36 0x1d4c2af860711da 0x17f43ab86050ea2) (w 0x17f430388ed0a16 0x24ae1a484ee8a17 0x142c42381610e39 0x1d2c105874708c2)) (q (w 0x1d2c40c88ce88c3 0x111a285c20b0e8e 0x1244530471d87ce 0xf342cf89929033) (w 0x10545038446908f 0x281e105874707c6 0x183439f85e10e01 0x13bc08d8a070e92))) (q (q (w 0x3a43804a618906 0x1d24306873f0956 0x23b2530ca61140e 0x1d2c5038a610bfe) (w 0x18041f78224940f 0x18dc596897f07a6 0x165410e87f10696 0x163c2c389370196)) (q (w 0x10545868b0709e2 0x82c3a3874f1026 0x142450389350ea2 0x118428584970e96) (w 0x118621283d2844b 0xaf61e286910579 0x1d1c112848d1025 0x17f447645098416)))) (q (q (q (w 0x1d2c11285090a16 0x1d0c43585ec844b 0x1b1c0b0870102ea 0x299c3a582251642) (w 0x1c02112c2250e96 0xde40a1450993ca 0x17b61fb89c68a17 0x2bda284c1610a11)) (q (w 0x21c44674691899e 0x82c3a3822501ae 0x2a141db40d78e9e 0x8962fb86368417) (w 0x18e431b859f1645 0x1d3c2b6856f150a 0x2a842fb862a919f 0x17342d0828b1562))) (q (q (w 0xa145484a078b8e 0x298654285cb0c6a 0x16842e08ab10769 0x281c2b78a8514c2) (w 0x2a842fb86348b83 0x17245028285150a 0x298630f8632940f 0x18d2533c5f30c6d)) (q (w 0xc845424a918be6 0x2a1646786370c56 0x281a558c2a10721 0x233e3a988cf0b2a) (w 0x194c32b87430eae 0x124a503c0d70cb6 0x1ccc57c4b07819a 0x1d3c26f89c1099e))))) (q (q (q (q (w 0x2b42503ca070e96 0x1d4c49687330b2a 0x35c50387570ca2 0x2c8622b89c0940f) (w 0x1d0c3ab85c10ea5 0x170632d86530cae 0x1704591c5150e95 0x22d259fca0701ae)) (q (w 0x18043a4870101be 0x233c3a148b580e2 0x35c3a5865b0cae 0x1b1c45a86a6919f) (w 0x1d0c0cd819d0e02 0x5843a387530cb2 0x233c06b8a070a32 0x2d062fa895a916b))) (q (q (w 0x1d3c46788b5139e 0x142436348b5967e 0x146438080710336 0x1d1c32a8743140e) (w 0x19443a984750d4e 0x1d5c329874b167e 0x2b82284c0d7116a 0x121c29484ed0836)) (q (w 0x11bc39985090e92 0x19443a58753139e 0x2cfc45a87570ca6 0x2a12284c0d70e9e) (w 0x116422f83d30bea 0x195c2e087430ea6 0x2c8c2e0c74f0cb6 0x259c49b81348e67)))) (q (q (q (w 0x10541b6848b09e2 0x17d40ca86371026 0x1d4c28c86590e86 0x1d2c399887108c6) (w 0x1d4a2e0c74f0b82 0x194c328874b1316 0x281c28485c10eae 0x189c2e340d781ae)) (q (w 0xeda284c59f0c66 0x14842a145c18596 0x1cce086814c8c4f 0xd523a1c30f1489) (w 0x814121474f842a 0x105424884f4916b 0x281e182876e919f 0x163a542c21706b1))) (q (q (w 0x9bc1d245278a4e 0x2c8e491825495c3 0x259fc2670749 0x1ff25a1c123024a) (w 0xb041ac47fd8822 0x2c4414b4586aa 0xd525a3c767001a 0x20fc3b54b49825e)) (q (w 0x2d2e20183fd0b4a 0x2d2c5a6c9c70ebd 0x2d1a5a5c3f707fa 0x16a43af4b4f800e) (w 0x2d4e4238b3896a3 0x17fc3b787670c26 0x271c3af85a90ed2 0x1da42d48b4c96ab))))))))) (q (q (q (q (q (q (q (q (w 0x18e25a6cb550c0a 0x2ccc3af4b5586ee 0x2ca41e94b338b4a 0x16943af8b3316af) (w 0x1d9c5a58b4d0ed6 0x2d3604182569667 0x2d6627684b315ed 0xf342d487690c0a)) (q (w 0x1daa5adcb330842 0xf4c24f85a512b6 0x2d6e3b38b4b16b6 0x1b9a5aec21706a9) (w 0x169c39f4b5f8d4a 0x1164441876b0116 0x20541e980530196 0x2ca420a881309e2))) (q (q (w 0x1d7c3b38b331696 0x9d412a4b3396b6 0x2d86044844696b7 0x2d8e4bc81e904b1) (w 0x26d25b2c2c10c6d 0x29ec22c859712ce 0x1d9c3b485a30ed6 0x166c2aa858696cf)) (q (w 0x2ccc5a58b670822 0x2d9e01682589667 0x2d2c3b38b3316ad 0x2d2e20a8b1e9667) (w 0x2d5e27880cb09d9 0x1da25b4c28104ad 0x2ccc3af85a90bfe 0x2db624f895a96d7)))) (q (q (q (w 0x1da45b5860515a1 0x1654599875f0b52 0x2ccc3af85a50ed6 0x2dae24c84ee9667) (w 0x2d3a5b7c2ab06a1 0x119428d4b4f8ece 0x2dce0ba870296e3 0xa245bac31f0775)) (q (w 0xdf41bc8b4696ef 0xc641418b4696f3 0x2ddc5bc83b70772 0x2d1c0b786c8968f) (w 0x2dcc3ad81610e06 0x2de60b48702968f 0xeda5a3cb470dce 0x2df61bc8b7b8632))) (q (q (w 0x1c5bfc28314ad 0x1c0c0b486e716fa 0x1d6c0b0876716ee 0x1c0a5a3cb4716e6) (w 0x2d1c3648b8182de 0x1d8c0b08b70968f 0x49c0a34b47968e 0xde41db4b8386ee)) (q (w 0x2e1e32d864e970b 0x21c12b4b89871e 0x2e360fa81e89717 0x2d3a5c7c1db04a5) (w 0xd425c8c36906ce 0x172a5c9c3550192 0x8cc0334b95845e 0x2d3a119c145028e))))) (q (q (q (q (w 0x17ea5cbc319063e 0x1b825ccc5db0936 0x234221417f82fe 0x2e7616282b49737) (w 0x2e7e0df827511bd 0xe8a5d0c42108f1 0xd84326863f05f2 0x2e9617c82d89747)) (q (w 0x2e925d3c0c50365 0x73416e4ba58c9a 0x6c40d782589753 0xf8c02e8b629757) (w 0x15125d6c4450886 0x5e45d14baf87aa 0x2ec60be89ee9747 0x161a22dc45b0d69))) (q (q (w 0xe9a272c58f09ca 0x10542c74bb39112 0x2ede13486aa976b 0x2a3a339c6730cc9) (w 0x14ac4874bb984ce 0x74c2a2452b8786 0xc561428314921f 0x90a5ddc1f90229)) (q (w 0x74c3e24bbd84ce 0x26161ef8984977f 0x2f061e9848909dd 0x246a561cac309dd) (w 0x2c8428d491b81c2 0xfb61fc83ec9643 0x171a5e1c2c1056d 0x108c2c74bc58ada)))) (q (q (q (w 0x113c4034bc78b12 0x1c12403c5a50cb2 0x2f263ba86ab1532 0x2f2e039807d0d45) (w 0x2f2c385806f0d61 0x2f3e22785bc979b 0x2f461cd83970e05 0x1d8a5e9c07d02b9)) (q (w 0x195c5724bbf977e 0x2f5e13388da97ab 0x1ab25ecc0e90955 0x2f6e3c6870702e6) (w 0x1bb25eec0e105b9 0x2f7e3ba870b0242 0x1bda511c5a51445 0x2f863c087170242))) (q (q (w 0x1e225f1c5990b11 0x1f43834be584ce 0x9f43ca4be78f12 0x1c3474be98d7a) (w 0x1a5f5c7d30016 0x1cea5f6c27704e2 0x1c925f7c27704e2 0x2fc63be800b000e)) (q (w 0x94a42fc85f0e05 0x2c00381b1035e 0x2fd6389800a97e7 0x19da5fbc713000d) (w 0xe645facbf717ea 0x1c4c0064bf7969e 0x2fde5a7839917ee 0x9402981310ced)))))) (q (q (q (q (q (w 0x2fe61aa825504a6 0x14c5644bfb841a 0x834564c25504a6 0x2ff610683550262) (w 0xc641878bf706d2 0x2f443a14bff863e 0x1d623a1cbff061e 0x217c5ffc399072a)) (q (w 0x1d0e18787431803 0x19da5f8c00d17e1 0x1c4c5f6800b001a 0xc3c1388b4f0732) (w 0x1d0e3a1831f0632 0x1d0c522cbd11489 0x2e4c5644743861e 0x2fce0068bf297a3))) (q (q (w 0x2fca5e8cbd106a9 0x2252601c71317fa 0xea2414c829071e 0x345fa43a982fa) (w 0xb841a848958e26 0x1c14113822f17eb 0xea43704c05912a 0x1904601835b06e6)) (q (w 0xd621d4c26f112a 0x1fc33b8c078262 0x77c12a83a90d46 0xea644a820d04a6) (w 0x1c5c46f82351805 0x94c0f082df0752 0x83438982f1180a 0x22043838705112a)))) (q (q (q (w 0xc4c18b8309118e 0x1ca218bc7431052 0x85400383a9801a 0x2fd4601c78f041a) (w 0x1dc446383090626 0xc5c1c788291102 0x2c1d44c058e86 0x2b221d4c78f000e)) (q (w 0x302e1ac8c098262 0x3014117825305be 0xe3c3b88c030752 0x20a41848313062e) (w 0xc5e3a18881118e 0x13d23a1c4bf0f15 0x8d41a84c05819a 0x84c4b482e10b12))) (q (q (w 0x1e441eb878a981b 0x30461638350981f 0x304e0fb81f104a5 0x18e260ac3750d01) (w 0x2c5c3194c17845a 0x30661078258962f 0x162260dc5a1173d 0x307e1078c1d8b3a)) (q (w 0x3086106897706a9 0x942608c2bf1821 0x1eba611c1f703e2 0x237a612c44d08aa) (w 0x30a60e38c278b32 0x1e4a615ca150f25 0x83c1294c2d906a 0x30c62ca85c8985f))))) (q (q (q (q (w 0x532619c2c70c6d 0xd4a61ac51b084e 0x30e64858c37856a 0x30ee3b083970e91) (w 0x10da61ec5ef0c69 0x192c1eb844f00e6 0xf5c3af4c3f8c9a 0x2cc21380689883)) (q (w 0xd9c1db4c438156 0x311e10b8c10988b 0xeea624c37106a1 0x95a390c3b70e42) (w 0xe6433b4c4b83e2 0x85c2c74c4d9106 0x192c32089de989f 0x3146213851a93bf))) (q (q (w 0x304a629c3210775 0xcc43904c55842e 0xe644148a450472 0x315c6238a4498af) (w 0xee462a8b9098af 0x1c841cc8a451052 0x20a452282390662 0x9dc5fb47218732)) (q (w 0x291462b872104e2 0x311c1db47219052 0x29643854c4786ce 0xd4262ac449089e) (w 0xcc41db82bf104a 0x2fdc1b387210472 0x20a4522827104ee 0x315e0f18256904b)))) (q (q (q (w 0x227a62cc1d91699 0xd9c44a8c5b83e2 0x20941dc83bb06d2 0x209652288290e42) (w 0x9e40ec808304a1 0x11ac23883d298bb 0x8c014825698bf 0x9ec13a889498c3)) (q (w 0x8d41188bfa98c7 0xd641178c0897f7 0x2f8a632c2af06a2 0x4b42784be3841e) (w 0x16f2634c41b18cf 0xf1c23f4c6b8b4e 0xf3423c447d88fa 0x31b60fb85c888ff))) (q (q (w 0x31be2d582671361 0x31c6143828d1129 0x2d22639c03f0221 0xdb41da4b4986ee) (w 0x191431d851098eb 0x165445b895a98ef 0x15962b285c8916f 0x18d263cc05b0269)) (q (w 0x31ee2ca85f706e2 0x145263ec56f1861 0x289c3614c7f939e 0x1c2c0d28a8907ae) (w 0x20fc2e1892f16aa 0x17d463f87310e1e 0xa2c0fb81f90c56 0x15bc3898c7d18e2))))))) (q (q (q (q (q (q (w 0x180438686030e06 0xe8a544c5ff0e2a 0x1c3c0c082f90cb6 0x1b8438388290d86) (w 0xddc1b68ac71382 0x18cc31b859f06b6 0x180c3818a890c3e 0xa2c63a4a898e26)) (q (w 0x31ec544889498fb 0x174631821c9513 0x16542c485871862 0x15bc0e0871312ce) (w 0x2d0463f4a899512 0x32062ca863498f7 0x256a641c5bf0c65 0x2a2654488950bee))) (q (q (w 0x3202642cbcd0485 0x11cc1e94c8786e2 0x322e09784ee9913 0x15f2646c3830c6d) (w 0x18a631481ff0806 0x110a647c5a70c9d 0x2d5c33b4c91882a 0x105422380890116)) (q (w 0x119404384429927 0x23b6476874a992b 0x1d2264bc3170225 0x180c30787570986) (w 0x1b4a64cc73f0d8e 0x1c3264dc6c90c1e 0x1c6a64ecc010c1e 0xcc41ca8c9d0986)))) (q (q (q (w 0x300264ec3950d86 0x32761988c9d0c06 0x1b522bec3ff0af9 0x1f2a64fc4bf0986) (w 0x327e64f86df0982 0x32863da84c50da5 0x9dc651c30d0775 0x329e1eb8544994b)) (q (w 0x32a61e483cd08f5 0x327e64f8ca10f81 0x1f22650c60f109d 0xed2655c6dd0982) (w 0x94a656c27106fe 0x75c44a405580aa 0x32c62248514995f 0x180c30787430f2d))) (q (q (w 0x114200851c8e87 0xb3464b811901e2 0x9dc138827d112a 0xc5c0cd83b70776) (w 0x1c6c25f870c992f 0x1c3c659c6030c1e 0x217c64e84bd192e 0xe4c1c483950e0e)) (q (w 0xde444a43898662 0x2245d6485f86fa 0x20de10c8836975b 0x216202ac05504ad) (w 0x2f3242cc3c7141a 0x225264bc46308ea 0x1c6264ec3210636 0x32de38a8cb58c0a))))) (q (q (q (q (w 0x32e60fd81f504ad 0x29ba65dc26f0b75 0xc8c52f4a6f82c6 0x32fe1eb8a92997b) (w 0x33063b0838b0f15 0x20ac35181890e1d 0x20ae10b8a0e8313 0x330e1458285169d)) (q (w 0x33163b5844b0ebd 0x21c2663c65718d5 0x1472664c51b098e 0x4841a04ccb9376) (w 0x333e03e875e999b 0x259a5cdca591735 0x14cc4b449678a66 0x14a6299852892d3))) (q (q (w 0x2e5a390c72117fd 0x6245ed4b97861e 0x2df60c68b7c8313 0x1cea5edc19716ed) (w 0x117c5e2473b801a 0x2f162818bd888bf 0x2d6a5ecc1c71835 0x140c5544b5b841e)) (q (w 0x2e2627f8b889553 0x3032295c1ad0a55 0x195c51c4bff838e 0x2f3e2d28bce9473) (w 0xaea606c65118dd 0x13ec51342bb8c8e 0x1b9626086e489f7 0x2ee2513c0031759)))) (q (q (q (w 0xe345de4bad8716 0x2ef60df8c289773 0x2aea535c50514d5 0x194c5194abb8a06) (w 0x30a61c682429837 0x2792547c38b151d 0x140425449e58a06 0x3346329851098df)) (q (w 0x1a420abc50102ad 0xe3440f469189b2 0x335632a892699a7 0x24604880030125) (w 0x24e07f80050201 0x28e207fc3991551 0x13f45ea410189fa 0x28e60e38b9e89fb))) (q (q (w 0x2ee25cfc6591759 0x64455b4bad8b4e 0x29ae2d28a6a956f 0x334a5eac1871835) (w 0x179449a4c1b8cb2 0x1df45f84cd38aae 0xc002813497e3 0x325620a8c9499af)) (q (w 0x13c2524c5a31491 0xcb41da4cd9882a 0xb42a98b8c99b7 0x2e361988c008aa7) (w 0x3376183837b0769 0xc1c1da4cdf97e6 0x2fca671cbf319c3 0x1212672c30d060e)))))) (q (q (q (q (q (w 0x15742a14ce78d16 0x25dc53a88de99d3 0x238412a81c7045a 0x2a8253ac25703c2) (w 0x1722675c30d060e 0x31ba676c5350a6e 0x7846174c6f87ae 0x33941868c2719df)) (q (w 0xcc41c983950e26 0x28e2613cb8d1102 0x21be11a822910de 0x33c60f081d711bd) (w 0x23c21e89690b0d 0x2f0a679c05504ae 0x1401182ef0c12 0x95c04f8cf31787))) (q (q (w 0x165438985cb19e2 0xe4c61383bb076a 0xcc41ca8b8d1102 0x2e32613cb8d0c06) (w 0x112c54b4cf18c06 0x33d602c8ac899e7 0x2e32653c55f194d 0x20d438a4cf78c1a)) (q (w 0xe5432087170e36 0xbc46788c270712 0x23c1fd8c92906b 0x183c67b82571786) (w 0x2e341da80550662 0x22521fdc3951102 0x8a41fd8c9386f6 0xe541298881076a)))) (q (q (q (w 0x1c2c572870e87f7 0x1c5c1fd8b8b033a 0x193432083bb02c2 0x22046138389072a) (w 0x14521fdccf7106a 0x19361e483cd08f6 0x232241accad1925 0x20d41da48c987ae)) (q (w 0x2e341fd81d705e2 0x190430d83951102 0x33c438d855f0712 0x2e341fd81e10e2a) (w 0xe261ca8c270e2e 0x16242c3805d0439 0xcc41c4839287f7 0x20d61d586348713))) (q (q (w 0xe4a613cceb076d 0x113c3d44cf18662 0x2ebc2224cf78d6a 0xa9c17781cd049a) (w 0x225418384490c96 0x113c385827704e2 0xe24440827d0d46 0x180c38d855f19e2)) (q (w 0xe545c6860d0e2a 0x22c0448676854f 0x1c2c2248c91175f 0x220413e86a3089e) (w 0x33e61ca8cf10712 0xa9c67dc0c3112d 0x275438d42a799f2 0x275630686030e2a))))) (q (q (q (q (w 0x275267cc85f076d 0x2e341ca864b0c82 0xa9e153838904b6 0x27563ed855f0fc5) (w 0x2c5c6c00d1755 0x33f6138827717da 0x1a5a67fc9010f89 0x1f5c003800b001a)) (q (w 0x9c418383111a03 0xc48e4d0383ee 0x33fe67f86b89a0b 0x161a683c41b0b15) (w 0x25ac4404d098b86 0xe541c48cf1054e 0xa9c44f8704854f 0x14c66983588713))) (q (q (w 0x9fc63a43959286 0x2fe2440c2a70e0a 0x1c144b5c3ad042e 0x2206440827f054e) (w 0x33925fcc2cb0c6d 0x33b441283bb1002 0xa9c382888104fe 0x334e0eb889e9103)) (q (w 0x33b467282e3185d 0x204c0474cf184fe 0xde41be8bf111c2 0x31840c88cf11146) (w 0x31c542800904fe 0x33c615380c3018a 0x1dd40f08cbf0efd 0xa9c04f846704ae)))) (q (q (q (w 0x34362ca85ca9a17 0x130467881a11a16 0x1b2c3bb827f0ef2 0x30c06280f7150a) (w 0x3de15380ed01b6 0x228a678c27f1a19 0x23846728bf1059e 0x273c04784a514ea)) (q (w 0x33b415384630a26 0x3dc678819d04fe 0x2413f8c61150a 0x2f406380c50186) (w 0x30c5428c00817b 0x2a1205ec0bd018a 0xc4443740f78186 0xeec1dc872119ca))) (q (q (w 0x1c92188c27f19da 0xb8c1298055041a 0x318467682a719ca 0x180c43742e384fe) (w 0xb8c451827f094b 0x144e4408311017a 0x318439282ed00a9 0x220418880bd04fe)) (q (w 0x1540dc486f854e 0x21bc1b38bf303ae 0x33b417188a30a26 0xc4405e827f18c2) (w 0x26ac15a42e39102 0x228c02b836706b2 0x85418b82551592 0x3004441810301f6)))))))) (q (q (q (q (q (q (q (w 0x9fc63080bd05c6 0x2f644083110732 0x31d207dc1f5113d 0xb8e13f8c01062e) (w 0x144e600827f113d 0x144c437c02512a9 0x682289cc0104fe 0x1a253ac46708c6)) (q (w 0x14c1aa44298852 0x2e4c6264cf19802 0x144c600836b19e2 0x2e42678c27f04aa) (w 0x31342e68b9303ea 0xc441cc807f013e 0x95412985131102 0x342e13f8c01042e))) (q (q (w 0x9fc12a839504a5 0x2e421cacc01042e 0x23c5c98a7511ba 0x33c46858395189a) (w 0x144c10b825304aa 0xe6413f8c0105c6 0x23a171c8810622 0xd9c5f9439580a6)) (q (w 0xb7c1a8451386d2 0x94c0eb85131146 0xb7e171827f19da 0xd1c28981d705dd) (w 0xb7c1068ce51146 0xb8c05e827f19da 0x75c1bd8bf0817b 0x129405e82a705c6)))) (q (q (q (w 0xb94171827f1146 0x8b451c42df85c6 0x161a252cce519de 0x165446ec5cb087a) (w 0x9fc12b896914eb 0x23c04f8d0c9723 0x15412b88a31786 0x2f416f8b9104fe)) (q (w 0x1294440831105c6 0xb7c12982e319da 0x2f6171860304fe 0xe4c16fc595154d) (w 0xa2c4c040bd817a 0xc462d0863885c7 0xe4e64c8a7f11d9 0x3392252c55f179d))) (q (q (w 0x340da48819a06 0x260629980070016 0x1ec253fc2a50e75 0xed25c8c6bd089e) (w 0x31361b388e70492 0x254e0458953088d 0x326619082770769 0x18ac28a83ff0af1)) (q (w 0x2fdc106868099df 0x29da678ca451802 0xd4a53bc57907fe 0x1c72602c131180a) (w 0x85c5e8471d8116 0x47c08e80009a07 0x342e09784f0823f 0xda41b382891129))))) (q (q (q (q (w 0x962687c3b70776 0xa9c4114d118106 0xa0c1448a7e9047 0x345615783509a27) (w 0x319468bc60d1269 0x1c1410b8bfb0b12 0x2f3c3514bfb854e 0x3466029867698cb)) (q (w 0x9ec38b825b13bd 0x2eba4efc591118e 0x1c1410b86791726 0x75c4ef870b054e) (w 0x1c5a4efc8c71052 0x190430d855f190e 0x1c6c17882a70e0a 0x130c30687150596))) (q (q (w 0xc5c36186030e36 0x83444a860f0e1a 0x20a446382a70e0a 0x7dc1c488c6990f) (w 0x22521c4c2e5061a 0xe2464383070426 0x25aa1c4c2a70e0a 0x20a452288250762)) (q (w 0x231a4b5c2a70e0a 0xcba643c30d1826 0x3044643889506d2 0x180c170838906a2) (w 0xc5c153870512d6 0x208e4118a448713 0xdb44118a0f0c6d 0x31d413b8cad17ee)))) (q (q (q (w 0x20a41c482a70e0a 0x288c3874823948a 0x77c12c496b8e2e 0x321e631825297ef) (w 0xd621e2c41d0789 0x180c4114d1b8186 0x301e1568c069a3b 0x347e15387051046)) (q (w 0x32ba690c2ad06a1 0x1c14534837106ea 0xe52657c823054e 0x225413c8baf0046) (w 0xdc41ba8ac904b2 0x347c153870514d2 0x34660118d18872b 0xe24657839505dd))) (q (q (w 0xa9c38283591046 0x32be4a18678872b 0x9e42af8c650e15 0x94c38a8baf04b6) (w 0x321c38b860d04b2 0x1c4c1ba8a7f03ae 0x347c68e871b0c82 0x1c141ca8823054a)) (q (w 0x23941caca69054e 0x29a615387051046 0xa9c3828c6317a1 0x29a405e88c7072a) (w 0x1c6c2af871714d3 0xe541a84baf9a3a 0x16e2632c2a70e0a 0x96c31c8c878b22)))))) (q (q (q (q (q (w 0xe24325864118ea 0x1c5c1538705072a 0x29a63838baf14d2 0xed25d7c2690d45) (w 0x277c3514d238712 0x29fc2c48ac904f2 0x347c411871317f6 0xe54153870506aa)) (q (w 0x3194534839d118e 0xe5468a853b126a 0xe5615387051046 0xe544efc60d0e29) (w 0x85c46343959046 0x29a61ca82a70e0a 0xb449e88c90e15 0x183c38a81e70e1a))) (q (q (w 0x7bc149809d0c1a 0xed41db82270492 0x2f41ca88230712 0xdb468e81cd14d2) (w 0x92653482a70e0a 0x29a4153836d0e09 0x30fc49e870a9193 0x9dc14487010d46)) (q (w 0x183438a80bd0e2e 0xac5348d19076a 0x23241a980c30cee 0x1c3417782a70e0a) (w 0x208c1c482490c1e 0x111465f870a8e03 0xa4c54680a90e1e 0x1c0410b8a69017a)))) (q (q (q (w 0xac07886c30986 0xedc0618d190cee 0x1c344648353076a 0x36c44d87150e36) (w 0xbbc30686030c1e 0xe2415387050492 0x92653483951046 0x9241a38d2314d1)) (q (w 0xe261ca82a70e0a 0x16f462a85830c71 0x180c38a871b0abe 0x96c68986a30c1a) (w 0xab41a386770712 0x192c32087130492 0xe5441182a70e0a 0x2f653480bd0e2e))) (q (q (w 0x2f2124c1971a1d 0xa9c38283950436 0xe2614589be817b 0x1c521cac277171d) (w 0xf5c38547018b46 0x2ee1eb80ba9047 0x146244dc41514a9 0x66c1dd48c98336)) (q (w 0x23a534c31f137f 0x304c4c04a8d813e 0xdc41a94bfb9822 0x2c00686c4987f) (w 0x1b1636b80070dae 0x6c262ac20d1725 0x1caa632c00d000e 0x1eac006800b000e))))) (q (q (q (q (w 0x34660ec82529a1f 0x34763d681d30ebd 0x35a68fc2a70685 0x6c44a448bb9176) (w 0x3400580071a47 0x320429c85f71302 0x298e1da828514c6 0xdec1bf89811a45)) (q (w 0x2a2403788da9a47 0x1adc10585ab03a6 0x96c14783af04fe 0x1c105cced0f9a) (w 0xdec3018b4f0bfe 0x2a692ca6306fe 0xdec6918d2790f2 0x348e6928a6306fe))) (q (q (w 0x2d3c691820b0019 0xdec1bf86030bfe 0x1fb457b420b94c6 0x23de31688f694c7) (w 0x30c2691c46d07a5 0x82c2b78d258516 0x165441a85c88417 0x82e10586250c42)) (q (w 0x2fca312c36d0c69 0x1cc3d8483599da 0x3a406e86d29a53 0x3400388649a57) (w 0x1440334d2d8016 0x2562028c14d028e 0x37c3bb4959854e 0x1d82697c6cb0e0a)))) (q (q (q (w 0x34c669586c901be 0x34ce0b5816f0d69 0x34b269ac00b001d 0x1c3414d2d8f86) (w 0x1f363e6800b001a 0x2faa69bc37b076d 0x74c46d4beb801a 0x1aac3bf870500de)) (q (w 0x1dbc0e987dc9a73 0x34f6398864e9a77 0x1d6269fc4670b99 0x181c304877701d2) (w 0x350e28284389a83 0x16ac1eb807d0871 0x351e07482da9a8b 0xd026a4c12114dd))) (q (q (w 0x84c60e4d4b854e 0x35361028240983b 0x246a6a7c3d71a85 0xf540174d5183a6) (w 0x1a2c24285429aa7 0xbe40b683a29aab 0x35662fb88ac9aaf 0x236a6adc07d0f51)) (q (w 0x193a6aec5ad00fa 0x1bc4044d5f8b56 0x358e1c780bc9ac3 0x1f826b2c39b0179) (w 0x1c526b3c6590caa 0xee26b4c6d902da 0x169c4694d6b84fa 0x35be24f84e89adb))))))) (q (q (q (q (q (q (w 0x10da6b8c2830771 0x27126b9c3d70b52 0x34c40ac49c5838a 0x76412b4d75854e) (w 0x35e6037815a9aef 0x1e9a6bdc06f0e19 0x85c5a44d7d882a 0x91402581a89aff)) (q (w 0xaa41a941a98482 0xbf417a86669b03 0x199e093835285eb 0x32426c1cb57109d) (w 0x1e9c3598d85810e 0x361e224844b08aa 0x95220fc41f0b25 0x1fc46c45938432))) (q (q (w 0x3626044825491b3 0x1a6a6c5c41516ad 0x77c12b4d8d8816 0x105452c4d8f8116) (w 0x304c608832e9b23 0x364e2fe8920865f 0x27fa6cac41514b9 0xe8a6cbc7c11112)) (q (w 0x4843774d99854e 0x367623a85ca9b37 0x367e13d82750cc1 0x29426d0c2a70c9d) (w 0x22c4274da3854e 0x165c208858a9b4b 0x36a6209858a9b4f 0xa9c69e4dab8b2e)))) (q (q (q (w 0x253c0a983409a7b 0xd0620a887482a7 0x2c9c40a84171b49 0x1ee453883d307ee) (w 0x36b650685189b4b 0x1acc3778daf953e 0xa8415381529b63 0x36c43da41539b42)) (q (w 0x5840ba817102ce 0x36c60b686d30f72 0x13d26d9c5ff1111 0xdf43304db58252) (w 0xdf418f86609b6f 0x21026dcc3b90776 0x46c09086ef032a 0x14943694dbb8f72))) (q (q (w 0x6345be8db89b7b 0x115e22b8a709b73 0x5526dfc19b1b59 0xa9c48f4dc180d6) (w 0x314c6db491f9b82 0x36de0ca83b91392 0x2df413b82710cc1 0x18143dd4db99b72)) (q (w 0x370e3de85a31b83 0x5bc3778db90da5 0x327c30c4dc582d2 0x37262fe88889b8f) (w 0x19726e5c2a71b25 0xe14330465d81ce 0x372c3c54dcd8706 0x37462b48c309b9f))))) (q (q (q (q (w 0x370c6e9c5950c71 0x37566e483a69b87 0x196c3bb835b1b9d 0x63c3da8dd30f16) (w 0x1ef41378dd49baf 0x1ed4359865b1bae 0x1ddc153818f0316 0x22a46e74dd58f16)) (q (w 0x9ec3de8dcf8bfa 0x19826ebc35b1b9a 0x376613a827b14ce 0x96c31b85ef1765) (w 0x37643de878b0cb2 0x375e3bb82a71bae 0x11b408b8c61011d 0x24bc4e783d309ce))) (q (q (w 0x32e410085f100aa 0x18cc4f381ff03ea 0x1ee42e585c915b2 0x2422630cdcd0b2a) (w 0x166c6d64dd98abe 0xd6c6e587769b5b 0x375c63087bd0cb2 0x40a630c78b1baa)) (q (w 0x173c4844dd581a2 0x17ac2f787c1135e 0x17bc44486370f7a 0x1e2c3de86590c6e) (w 0x2512630cc611ba6 0x1e2c15389170caa 0x1d843bb825b0b9e 0x1ed432d83a49baf)))) (q (q (q (w 0x17cc6404ddb854e 0x27c4bb4ddd8cc2 0x17cc31883870b96 0x172a6efc1a512b6) (w 0x256c2f88631139e 0x377e6ef8de18f72 0x373e37783611b9d 0x377c3de878b0eee)) (q (w 0x1e2a6efcc611bae 0x17bc4904dcf9b9e 0x374c6e787bc9243 0x378e2318d0c9b9f) (w 0x1ddc6308ddf1b9d 0x372e1b08dca9b9f 0x1ed432d87770dde 0x375c6f08ddf8f16))) (q (q (w 0x1ee46d64dd798c2 0x24826f0c6331b5b 0x1bbc3c58361054e 0x19646ef8de10eee) (w 0x31843c58dd70f7a 0x196c6e549219b9e 0x372e377878b0f6a 0x24846e58dad0c71)) (q (w 0x24863bb8c611b9e 0x196c3bb82a71249 0x3662630c78b0f6a 0x372e3b086d305f2) (w 0x17ac2f7883b0f81 0x18dc3da86d30ec2 0x1e2c36982f918c2 0x17bc4ad4c618ec2)))))) (q (q (q (q (q (w 0x195432c87c10f7a 0x373e3bb835b1b96 0x56415383390c9d 0x369428a4dd7854e) (w 0x21d4302881910e2 0x19546e18dcb1bae 0x18dc2f785f10f82 0x34c43dc8c611b9e)) (q (w 0x1ddc3c589210e1a 0x4845d18a6e98c3 0x24843698c610dde 0x1e2c3b08777054e) (w 0x30c43de49218e1a 0x7d43dd85a31747 0x10945064c6183b6 0x370e32c83a69b4b))) (q (q (w 0x1eea6e5c8710a29 0x1e2c2d18d991b66 0x96c6ed878a9b67 0x375e429878a9b9f) (w 0x147c6e685c30c71 0x1f043de84e304f6 0x63c6eb86550cb2 0x373e12d878b1b9e)) (q (w 0x14f6309853d1221 0x4941a2804b02b5 0xb7407180e70a56 0x18b415385d50a7a) (w 0x18dc2f587bf0542 0xa9c1d3888905ee 0xd7c1ad825b0ec2 0x1ed432d873106ba)))) (q (q (q (w 0x18b43da8b890f16 0x1982025c78b0f7e 0x16943de827b116e 0x18b46d040e789a6) (w 0x273a29ec7bf0a57 0x147c33086370bf2 0x1ef4271827504f6 0x14f432a86590f82)) (q (w 0x21a43d3887501ce 0x1ee41ad804b031e 0x21a2025c70d0f16 0x1cc443a80e7831e) (w 0x12c6e74b898f72 0xc442fb86608097 0x37343de88890c6e 0x7346308db312b2))) (q (q (w 0xa9c19f820504a6 0x1d843df82a10c5a 0x15bc2e449598c7a 0x1dda6d9cdcd0c62) (w 0x16cc30b495992b2 0x1e2c3e08889074e 0x168c3dd85ff0c7a 0x1ddc15385950f7a)) (q (w 0xd6c31b86390bd6 0x15bc31545b392b2 0x1f043de84e3064a 0x196c32a86590f6a) (w 0x373431b49598a7a 0x36cc6e9495992b2 0x195432c87c10f7a 0x12c5c489590a7a))))) (q (q (q (q (w 0x12c2d987770f16 0x1c32025c9210eee 0xa8431682a7199a 0x1e2c1b087610f7e) (w 0x1bbc1b08ccc8a7b 0x1c343c582a70096 0x24843df82a10c5a 0x1efa025c7770ec2)) (q (w 0x1d843bb82a11242 0xbe415382d88b67 0x1b4c3b0870d1a62 0x24866a486ee85b3) (w 0x16cc02582d90f15 0x317c28f404b8eee 0x1c346d8804a85b3 0x22f457d404b8f16))) (q (q (w 0x22f62f5895a8b67 0x23da4acc62d1a79 0x136c62f48f7854e 0x18da666c5190a36) (w 0xa846a54d498bde 0x36ce316880c9a97 0x2bdc2058a6b1af9 0x1ef431b85f30bf2)) (q (w 0x9c413b866106f6 0x35f613f827d0d66 0xbfc1db819b0da5 0x35f43864dcd85e2) (w 0x297e18c8a5e9afb 0x12a6e7c5a50b75 0x7fc6184d7d9afa 0xbc44b88dc69baf)))) (q (q (q (w 0x194c1c08db9076a 0x25c602587b50f82 0xdec1da83191ae9 0x10f404f893e9aeb) (w 0x172c2768cb90842 0x256c3188b99140a 0xdfc3308dd70776 0x10540458d82887b)) (q (w 0x31843d3805504ae 0x29ac3594c618b4a 0x327c20587a717b6 0x2e6466884ed1026) (w 0x157c2db85910c66 0x368431689091b0e 0xdfc330865318c2 0x371439881211aea))) (q (q (w 0x10f43de87c10f6a 0x25c437781211aea 0x35f439887b51b8a 0x198221ec7770096) (w 0x29bc3694c618b3a 0xa9c31c8c61063e 0x1bbc0908d750ec2 0x1cc43da8dc512e2)) (q (w 0x10f402583b50eee 0x29ba21ec70d1afa 0x31860908971854e 0x1b4c1c086ef0eee) (w 0xdec1bf866114d2 0x1d84025843d1afa 0x35d4322891e9aeb 0x1ddc090835b054e)))))))))) (q (q (q (q (w 0xe0437781631a62 0x198453486d30e1a 0x10f46be837b06fe 0x25c43b0491f8096) (w 0x4840cd89718da6 0x247c1dc81950dde 0x1c3421e804b1afa 0x2e64409443d8eee)) (q (w 0x10f443a86370596 0x35f4025891f076a 0x247e31687be887b 0x19846bac37b0449) (w 0x24426bec27704e2 0x82c3de86130b46 0x368431689129b07 0x82c3de86571b06))) (q (q (w 0x12c21e87310f6a 0x17f43df4d838eee 0x1d843bb88f71b0f 0x1bbc090835b087a) (w 0x35f43868d831b6e 0x360e0258777087a 0xed46dbc6210c6d 0x12c21e8d7d1b06)) (q (w 0x10f61bf86608097 0x24426afc2a71abd 0x244630987490b56 0xb5a6bec5ff0f75) (w 0x16ac6e04d83854e 0x34c44f54db98e92 0x36e60258db893d7 0xa8419fc2a7067d)))) (q (q (q (w 0x371e1478d3e9b8b 0xeda32ec0e30cb9 0x339c0e84ddb8636 0x74614f89cb0002) (w 0x2224386865b1b45 0x34f2673c78b0f6a 0x34f62d587b50cb6 0x34f46c3c62d1b0d)) (q (w 0x12c3a4877719ce 0x339c3bb4da38f16 0x377e2fa892e99cf 0x339e6d18d7d19cd) (w 0x169c6d1cdd30f79 0x1d24153864f1bc3 0x1ed432d87310096 0x1e2c3bb8ce706b6))) (q (q (w 0x1ef460689089bcb 0x18b431c85910b2a 0x12c3a487c11bca 0x1e2c3bb8ce706b6) (w 0x34f669e8d7c9bcb 0x18b431b85ef0f7d 0x339c1ad8de51a7a 0x12c3a487770f16)) (q (w 0x5460a8870c99cf 0xe0437781210e19 0x54416d82f1076a 0xd0c120824704b6) (w 0x5460e985ab054e 0x96c2ae855f1745 0x4c00c82450a8a 0x198b56))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,4340735267803977507057634625380359),(37,963872587053916246),(40,61662153550824910076674192),(42,96768768655499),(72,113261375783055),(73,117659959230615),(93,155187038290210930435637096831234848866338),(94,516126),(107,95663820357678),(115,1026944423991419033),(123,842270998598443155),(125,1049441529327116457),(127,391843406298734606),(128,508960090381475872),(143,123615100178952994481725446),(168,35560763694388506971166753553601912874),(169,2596450521397675314917545418874911),(171,26297051306314062910111761),(191,702614870398582801),(196,123158188392481),(212,737845511161783546451987890214),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,23757373539),(232,11053877424532626848497475083144818541305677299718),(234,10847144907794660253702),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981128999046),(261,16712081601),(270,837765199746654346),(274,16711647413),(281,61661120465599488792330378),(292,7121285486747543805982),(309,123616834470152191827386402),(330,1080969475564880016),(331,6789194545579405934697),(337,37178785752499914044407826),(339,516155),(345,1089973376620331187),(346,1089971177462849682),(347,1089973376486105234),(349,553960348433203222),(350,21270102386402460536704071311141961794),(364,8412728726289198088337),(367,16174817467),(369,1085473625686335657),(378,123617129618052973334986786),(392,16174776493),(394,1085473625619234989),(395,12416393279),(404,1116998273120780440),(406,1116994424628682904),(407,74960485208106160188899480),(415,549472143847866410),(416,14362959967),(452,8892393616749014556841),(456,265742617940377622),(457,614082943437090065134238744622),(458,1040437628540108969),(468,864790096045736000),(482,122407429003676895716900930),(493,1085485721589465289),(502,1049465171377447046),(509,1062973769357050028),(518,181424519471114),(527,32946918352194336587268140),(532,1067447680156934282),(542,7896075762191700394070),(555,1035951623716331725),(557,8265082711157211136016),(559,1121528814205788361),(560,1067478470241165512),(574,1080987069898670224),(575,8265100726655300206736),(578,23757471843),(594,38690090848697359345778705),(612,1121521666105204940),(617,1417373),(618,1026940026482163865),(622,1117025763797401800),(626,1017924578943811722),(637,436896997308817433),(638,508960090113040416),(644,1121528812930728141),(645,58337349238422802915295372),(649,68915893012529460567990440),(657,136355885244595),(658,436879402505281550),(659,133606166577322),(660,1859799),(661,576523981604765755),(670,73147908157939802542923805),(681,128106460790951),(690,1121528814205984944),(698,1117024664621465800),(699,1117024664621465768),(700,1080992019110232232),(701,1117020816129196200),(702,1117024664621293736),(710,936862535503929483),(713,96768768458891),(729,1121528813669064864),(736,1103488024195801248),(752,391843406298734618),(758,119310971953353),(765,1117027414004367540),(786,134156257861819),(787,1022377595532795942),(788,131957033476281),(791,213863266926650),(806,8855450584058294812816),(814,117570471175457090184601610),(815,8486466158039661658246),(816,963869287847886934),(817,14942159955973048975366),(818,14315123789751604543522),(819,846779546229514387),(820,14794739135668052885538),(821,217711557623866),(822,219910580879418),(823,13892796555),(825,11031603344631304355874),(826,869297544836251801),(827,80273610948638),(828,102816082608270),(829,544999334170386520),(830,15052993570294320398402),(832,8929070911221921120426),(833,1035908187906162790),(834,3187043),(835,3252579),(838,33249260347934903160397866),(839,1089951383434608754),(840,1121529363223486666),(841,1080944184179867760),(842,702641815480746012),(843,1116972981198831736),(844,222109604134970),(845,508960089509019662),(846,15838961803),(850,391845605254864921),(866,810742502202212376),(881,3579024168757156331537),(882,436896997308620825),(895,396364600662482975),(896,126451421405214),(910,1040445326933483655),(912,100066296061983),(914,837749804301860922),(916,864771402066083904),(917,927821796849270862),(919,1876156),(920,1835103),(921,65591162523119250050326668),(923,16175087821),(925,1026919683100868776),(926,74962293182703809416765640),(928,869298094524833937),(929,864791740279365696),(934,1117025213773193430),(935,846779546028163211),(998,1035926881885814886),(1010,118211393175694),(1011,864786795631353905),(1012,508960089509019718),(1013,126457662546031),(1014,1026940026280878283),(1015,113813011112078),(1016,131956831797359),(1017,33247747651866065744683025),(1018,38688024583651682209234961),(1019,4058747620858488348719),(1020,9150621011627119288416),(1021,113813211979918),(1022,113813212225681),(1023,4169392038360845123601),(1024,1085473625619144864),(1025,38690090632502035163119641),(1026,436897547735801887),(1027,508963937799643153),(1028,3468280637427441385486),(1029,1080943081916342302),(1030,4722915984153504366654),(1031,544971292731129894),(1032,752161617890566242),(1033,1720527),(1034,8412692695292820635790),(1035,1026937277300465809),(1036,16308740243),(1037,1103515515207966922),(1038,134706483790026),(1039,38689795484596856347287584),(1040,8855139778499468304443),(1041,927798153926205470),(1042,102816552321087),(1043,4169401061505165893649),(1044,12886392895),(1045,134702725243055),(1046,38690090776634818042658848),(1047,1094477525801844870),(1048,34156212980577554080808998),(1049,4464621033075656671270),(1050,8892141388229699272872),(1051,129754184671371),(1052,28412044404924499361996814),(1053,544999333096251417),(1054,16375980203),(1055,16175136976),(1056,125359426371738),(1057,16175087818),(1058,4722659249833994616863),(1059,136355684163789),(1060,103914385440826),(1061,1085491219751624864),(1062,102816283861146),(1063,963850593868234838),(1064,55314591967526261657600136),(1065,4722659249834732945440),(1066,103914385440798),(1067,1085473625417785504),(1068,8892357587951592669337),(1069,123158188269598),(1070,1008911879848861720),(1071,869298643206905886),(1072,7637726759670443630735),(1073,86322065752122),(1074,1008886590141939808),(1075,1040449725382910154),(1076,1026944423991443609),(1077,12953428128),(1078,13893214362),(1079,842269899086946439),(1080,1026944424327389391),(1081,8301989711202151415872),(1082,14362984543),(1083,12885680192),(1084,229),(1085,119311240413393),(1086,1013429227398774944),(1087,9150675048232021196980),(1088,68915892994512862968119416),(1089,819735405792378934),(1090,869298093920985248),(1091,106114617548960),(1092,9150548936445525671993),(1093,9150593984536427307062),(1094,9150593972441799458873),(1095,67706967152371988312096814),(1096,1085473625686253728),(1097,131955220668446),(1098,98967590600734),(1099,10336002195),(1100,1117027414004408500),(1101,1035945575999725768),(1102,106115422896282),(1103,102816149790886),(1104,129755929600175),(1105,1085473625686343855),(1106,133606502359210),(1107,136352327802910),(1108,136352327802993),(1109,136355549806721),(1110,136354475802753),(1111,1117015865105063990),(1112,132504104575136),(1113,72539681670922713402884110),(1114,6309281903255759478798),(1115,1974453),(1116,15369683039),(1117,102266259095598),(1118,1974389),(1119,1040432130981970062),(1120,126457662529566),(1121,8486340029205837258813),(1122,8929061886975671803965),(1123,12886327359),(1124,123709555220633),(1125,136353267253343),(1126,136353804124255),(1127,133604555571347),(1128,1035945575864721494),(1129,33249260347934903160397838),(1130,252231819058208793),(1131,1117019166458519654),(1132,842269899086766219),(1133,4058499894839288782862),(1134,8892393617298770231439),(1135,74962293209726508034556072),(1136,869295345141883022),(1137,1035930179346415643),(1138,846779546565255338),(1139,869297544702107818),(1140,132505715417264),(1141,391843957598208031),(1142,9150593984535890436142),(1143,13557538989),(1144,1080987070167130256),(1145,1040445877024571527),(1146,4722911482202070384665),(1147,517946946456313882),(1148,38690090848701209583083600),(1149,972895731307823254),(1150,1116998273120780461),(1151,1035929631336022183),(1152,4169401061505165950993),(1153,1026938926702100680),(1154,968387732895285383),(1155,65289669010057027776749704),(1156,7651246166),(1157,102816753819802),(1158,6309281903255692296206),(1159,4058752127206894788655),(1160,1121513966637277270),(1161,16711041110),(1162,136355750281302),(1163,8053997654),(1164,7651115062),(1165,4464503913093844484121),(1166,8486466158035635101830),(1167,1089988765822926907),(1168,4340821920886644389550560131670041),(1169,6530723898583773839392),(1170,6973445756352803045408),(1171,596758433233332586776451547168),(1172,1116976274834137143),(1173,115461406023859),(1174,16175014089),(1175,1085492868750647503),(1176,33249260347934903093248014),(1177,113257751429198),(1178,16242229475),(1179,15167873163),(1180,15167496235),(1181,554655170761990727877953781792),(1182,13893157006),(1183,72846488503903778604712080),(1184,544965794837291033),(1185,15167774859),(1186,38690090632502035633012768),(1187,68916704763853643288092819),(1188,16175087786),(1189,3800308533151081578543),(1190,1103448986633388082),(1191,4243030392569445408790),(1192,958573),(1193,932356185352691847),(1194,102816149790862),(1195,38689795687284129957158959),(1196,1008876692993589307),(1197,1999089),(1198,14430060743),(1199,864757652734271518),(1200,13557391499),(1201,4501523521823851372599),(1202,8744333213820420489264),(1203,2040035),(1204,1859767),(1205,8855446021077723635742),(1206,594278926635913260167079264398),(1207,118211057508499),(1208,4340886311298406869728546718457882),(1209,14094393491),(1210,1933493),(1211,103915594293390),(1212,96218677321870),(1213,1998957),(1214,16309199050),(1215,1103514963975757970),(1216,124806650757288),(1217,58336906516558436010918024),(1218,1085481323139809415),(1219,1085497268072218825),(1220,6973445756352802979872),(1221,132506252411087),(1222,14094557338),(1223,16376144059),(1224,16711852220),(1225,136355684122836),(1226,6530723924975274524752),(1227,1080959577744744497),(1228,1080943079768596527),(1229,132506721845421),(1230,475421568671978078040807538768),(1231,9150449786876590481433),(1232,1026937277166215368),(1233,8412728726839155613899),(1234,15168258157),(1235,833200019615399958),(1236,1261707),(1237,133605092835482),(1238,1040449725315760270),(1239,4722911482203815600184),(1240,38690090848701209583083568),(1241,8855301946026721869968),(1242,74962293209726508034818248),(1243,1103507267595632840),(1244,134704738697353),(1245,1026944424662982860),(1246,7084401006900703273116),(1247,1013416031379914905),(1248,1121521666642092236),(1249,869298094457725081),(1250,1116998273120706712),(1251,13960339654),(1252,106115020226720),(1253,16616688732438838669006218255830958086),(1254,74960522106096258303393944),(1255,1085492869623087313),(1256,1049464071731683532),(1257,9150598488137598763160),(1258,9150675058121249792105),(1259,34156212967058508257304590),(1260,4340792216068984735397028978540558),(1261,1094477526070542490),(1262,106115221528736),(1263,12281757726),(1264,15101141152),(1265,15839469781),(1266,3210012709596625575950),(1267,16712098028),(1268,698105774689484831),(1269,64684246648803424500858911),(1270,1679514),(1271,4722659249284238802973),(1272,553978492321464352),(1273,6715263390866586460175),(1274,6715398548333900587023),(1275,851278746333962378),(1276,3210012709596625584153),(1277,123708817023121),(1278,26296424238613296815775769),(1279,4464404833902378024992),(1280,8855450584058294812829),(1281,4501514521222471753790),(1282,1085497268139204777),(1283,9150404751430072582169),(1284,3468253615829677195286),(1285,65288783422205408773849233),(1286,1026944424662892697),(1287,134702725243050),(1288,1085473625417711761),(1289,3468253615829677219862),(1290,4464621029226963206169),(1291,5756068777307792465944),(1292,114363102093451),(1293,4722915973706533027887),(1294,72544035462848368970809406),(1295,15168282826),(1296,15168299213),(1297,508966138500882511),(1298,15167996043),(1299,7933036814229268979851),(1300,33249039131134402605752334),(1301,33249039131134402605867025),(1302,28412671625748202878320657),(1303,28412671639259001760432145),(1304,4464621029226963197977),(1305,38690090632502035968426009),(1306,869295894494970001),(1307,1035925232752582790),(1308,9150670557827942441133),(1309,136905372598473),(1310,5718882510104550432793),(1311,869297544769020057),(1312,55616491349509745386070151),(1313,28412966760142583349092377),(1314,12215238719),(1315,5940274964186389495830),(1316,544997684231815238),(1317,5276192177532912787478),(1318,1026944423991713945),(1319,4464621031976145264719),(1320,38689205188786497910145055),(1321,4722884457306241089595),(1322,8486466158589753508040),(1323,869291496716894365),(1324,114363102478471),(1325,4722911482202070376473),(1326,1085491219147604103),(1327,1013416031648391321),(1328,16712040665),(1329,8929251071701838102737),(1330,846779545692643467),(1331,16308994229),(1332,1013416030842986649),(1333,508950193568473105),(1334,68311761869355209122971728),(1335,28412044404923949471973401),(1336,1035945575999725773),(1337,1720525),(1338,1085491768903205007),(1339,8855486620551492485288),(1340,123709018054801),(1341,132506319446221),(1342,4169428084752130891850),(1343,8412557571359201657000),(1344,16309387477),(1345,103366643654795),(1346,102816284008602),(1347,869297544366366874),(1348,136905372303390),(1349,1121528814205984976),(1350,7711666852854114631814),(1351,4722659247085215547417),(1352,133606502006965),(1353,436897548205604886),(1354,3209999198797743497241),(1355,4722803380417381130272),(1356,2914864804417272758289),(1357,3578947591070816616470),(1358,4169459615997977436240),(1359,123708816728209),(1360,810743601982406702),(1361,114363101986955),(1362,3210026236888182112281),(1363,15839273147),(1364,3210012722241076453390),(1365,1654811),(1366,679963),(1367,16174981331),(1368,517946396431925270),(1369,4722875449008145956943),(1370,8744333213820420685904),(1371,7711608320353549631633),(1372,3210012709046534217745),(1373,544983389170819097),(1374,1121526064889823432),(1375,8744333213820017836111),(1376,8744553898448700424272),(1377,14295728282),(1378,680011),(1379,1121521666105114777),(1380,792729753094414482),(1381,38690090848697359949897753),(1382,15839142061),(1383,67959012582317134502898406325194252306),(1384,136355684122841),(1385,15839543503),(1386,1085473625686147217),(1387,133604220297363),(1388,132506990485680),(1389,1085495067505336465),(1390,133606502359242),(1391,6530723898583639613472),(1392,38689795484596856615600145),(1393,106115422896298),(1394,38689795628729638756933664),(1395,1532043),(1396,106115422830746),(1397,1103448436743397464),(1398,12953542773),(1399,134706483789994),(1400,103366643826845),(1401,1089975025887764626),(1402,8929066404872709161106),(1403,133055269994698),(1404,16242098381),(1405,1085492869623087264),(1406,1089988771796566162),(1407,106115422855322),(1408,1085492869623111840),(1409,8892375604000980631757),(1410,1261643),(1411,1089988771796639923),(1412,1085495067505434827),(1413,15839273117),(1414,1851597),(1415,1532077),(1416,16376094901),(1417,16711639221),(1418,1085495068847775956),(1419,1999021),(1420,53199119357155448965939336),(1421,134156593365165),(1422,9187573055923261432008),(1423,1089990421198266570),(1424,9187505493132019622048),(1425,433330398336668531378723717152),(1426,16376103085),(1427,8486479672687237652682),(1428,14564368591),(1429,133055269953741),(1430,16443416783),(1431,569517707961641409315949715604),(1432,60453412252694212653424774),(1433,119309226336310),(1434,134152969347227),(1435,1062974870949298376),(1436,132506453745868),(1437,1085497268072095913),(1438,1094477525197996179),(1439,38689795484596856615723040),(1440,16712081621),(1441,123615100291544634567647238),(1442,102816485294234),(1443,932345188155047969),(1444,12550750365),(1445,133055471337679),(1446,792729752825897095),(1447,819754099772031030),(1448,927841586246377526),(1449,1117025764669948121),(1450,15839223965),(1451,1654931),(1452,133055471321290),(1453,132502896615566),(1454,103366643802266),(1455,55011880568462231627620377),(1456,932356186829086859),(1457,8486322025257252274310),(1458,16376045747),(1459,896312544523829383),(1460,1085463728604979342),(1461,14564368538),(1462,16175014101),(1463,1094478076094881962),(1464,123708950970513),(1465,819708462857895969),(1466,869291496448458905),(1467,869287647553724561),(1468,819708462119526429),(1469,869298094323531929),(1470,106115020071065),(1471,869289846577012881),(1472,819708462119526425),(1473,842261101785809043),(1474,869295895300276381),(1475,4501501003276764061758),(1476,963856642188501078),(1477,932341891634348177),(1478,564555066033151200969620537478),(1479,1040428282691272873),(1480,8929151952371149840465),(1481,103366643761299),(1482,1085497266528559277),(1483,869296444452053046),(1484,136355885244596),(1485,7674777890848391692426),(1486,1103514961828012178),(1487,4169256924873861890073),(1488,8265082710607321956496),(1490,3505174138220519301142),(1491,98416425255046),(1492,752135226322731030),(1493,788210208669253766),(1494,508942495175229454),(1495,648580472037040158),(1496,4722659249284238778385),(1497,41210408780411559450621062945066844192),(1498,15168299178),(1499,6862837375892594237487),(1500,4169459592354651783182),(1501,65288783458239153595138196),(1502,1117025214175510701),(1503,8486511180284925698087),(1504,1094500067468443802),(1505,57128607994349596349423751),(1506,396364601467789343),(1507,15168282794),(1508,62266542547501257544957978),(1509,79170139185167),(1510,113259361722383),(1511,4722875446807444717585),(1512,846779546095444138),(1513,28412671625756449282711574),(1514,4464548950739855573017),(1515,34156212980569307139530766),(1516,1117025214175502509),(1517,106114214731921),(1518,3210012722242284470297),(1519,927843788289327131),(1520,1080966175620202523),(1521,132506319184045),(1522,7600923311624432263215),(1523,927847080649941007),(1524,8929021365024385925136),(1525,8929251051358054056050),(1526,8412584591307564245127),(1527,68915892971992665942253714),(1528,837768498281513018),(1529,8412526042313250930856),(1530,846779546699489450),(1531,824254950485901447),(1532,12617982133),(1533,8375664084311025746090),(1534,846779546095444141),(1535,102816753836205),(1536,12483739711),(1537,58035339234529919429312576),(1538,111063292403859),(1539,102816619511955),(1540,842269899086971035),(1541,842270998665748650),(1542,4464621031976145002543),(1543,8486466149785069477952),(1544,102816753819818),(1545,101716571013289),(1546,8929066404873380405418),(1547,12617883819),(1548,96218878623886),(1549,508942495779250208),(1550,15168135341),(1551,15168037037),(1552,842269349196808334),(1553,833262149740863630),(1554,1080977166776803345),(1555,58337607596431973335433262),(1556,4058576456583313965070),(1557,594269251760900024081905549337),(1558,594269252019235509207277502520),(1559,96768768712870),(1560,16175136944),(1561,16376078517),(1562,8301958174457740894356),(1563,73146948904729977818398866),(1564,73146948904731627220058258),(1565,963870387493060671),(1566,136905507045564),(1567,102816485359770),(1568,7600878270131204579382),(1569,435806883542358030672054009992),(1570,869297544769216672),(1571,869297544567840928),(1572,102816485359786),(1573,833262699832221838),(1574,58337570707452373950128295),(1575,124258371461295),(1576,123708816752781),(1577,1121502421899878560),(1578,846779546028318867),(1579,1040428282691043463),(1580,792729753027223687),(1581,842274846956445865),(1582,788223404620783751),(1583,1026944424327389329),(1584,3468253628474060939289),(1585,1085466478122491934),(1586,8412526040113959207050),(1587,13557276811),(1588,1286283),(1589,4722875446807511826479),(1590,1085497268139139241),(1591,463919145969926223),(1592,1085466478122246174),(1593,65289410570967669760229521),(1594,106115422945456),(1595,553996086386753568),(1596,914332989407846546),(1597,1121528813669064920),(1598,1085473625619234985),(1599,1085492869623120084),(1600,16376537276),(1601,134156593733841),(1602,62264992867876677941059626),(1603,8744333213820420685872),(1604,8892357580805304320145),(1605,14094393501),(1606,16376045725),(1607,4722915984152900124719),(1608,13960339598),(1609,869298643475431454),(1610,123708951093393),(1611,1085491219280551951),(1612,1121502422705234089),(1613,83568655515672),(1614,1121502422503882782),(1615,1117015867252736089),(1616,824239005419749462),(1617,869295345208991904),(1618,869295345141883040),(1619,36574175502955780592230438),(1620,1080981022584717456),(1621,8929233021562488823895),(1622,106115221545133),(1623,1017916331868340363),(1624,15101263953),(1625,100611824230430),(1626,15503081502),(1627,7651246110),(1628,128104850071694),(1629,38689795687284129957158929),(1630,1121520015226929305),(1631,3800466176732373311510),(1632,963875885588070463),(1633,8892199938323725557814),(1634,8855364996965891448886),(1635,4169432588351288246319),(1636,8412728726839155613856),(1637,8412728725739174199456),(1638,1026944420837269649),(1639,7600878243190485016591),(1640,4464548966684519170080),(1641,842273747444818089),(1642,596758433233301061579059953696),(1643,102265051635847),(1644,1695898),(1645,74960522106096258035064984),(1646,106115154485424),(1647,68915892985501815422681256),(1648,869298094457921712),(1649,564558995521729838427049132200),(1650,68915892994512863035252908),(1651,8265105220907736416342),(1652,1049399193229869094),(1653,7121276478999942758446),(1654,16175112368),(1655,616567892894588976283856076968),(1656,8929070908473007734847),(1657,4722875442959758254112),(1658,792729752087707787),(1659,8265069165717538734161),(1660,7121271967153038532638),(1661,1237139),(1662,8412584591307564245134),(1663,569520123230344601755026391072),(1664,1116991675178483832),(1665,103366643810479),(1666,1035945575932084363),(1667,15839084683),(1668,1085491769037635761),(1669,13557522589),(1670,16174940336),(1671,927840490828922958),(1672,788223404419457159),(1673,68915893003520062491336849),(1674,1094478076094898346),(1675,16242204855),(1676,792729753094529159),(1677,842270998262898835),(1678,8486430115490425069607),(1679,549472143847800858),(1680,846779546565165203),(1681,8892357580805304287377),(1682,132506721984681),(1683,98967590600843),(1684,8929151935873978343439),(1685,963853886832238615),(1686,1008905284121591904),(1687,963872585039691799),(1688,963870386016215063),(1689,1008885483583037465),(1690,564555065922452710034360025104),(1691,106115221594272),(1692,569508638435044727787111186479),(1693,9150620988537844391975),(1695,1085495067438088337),(1696,1094476967924981783),(1697,4058639521273291726862),(1698,31133308234819161901359135),(1699,3210012722792375828511),(1700,16712097980),(1701,4501523500931586908186),(1702,6309281903255759478822),(1703,33249260460538089728892942),(1704,36573806464468972835561497),(1705,6124994650490130194503),(1706,15053056634984634048550),(1707,38688024583653881769353241),(1708,1103505066894467201),(1709,8265069139324829949967),(1710,355810761995763743),(1711,4722915978655341961263),(1712,28412155049360144600317969),(1713,532543),(1714,516143),(1715,136355549028417),(1716,1035911484024561697),(1717,869298093920878737),(1718,34155954712645875041427470),(1719,9150688561780017922200),(1720,869298093786661009),(1721,3800452665383265624078),(1722,16711688373),(1723,792729753027199111),(1724,28412044368895702343041041),(1725,963817602411536399),(1727,12550791325),(1728,846779546430816403),(1729,265743168031834150),(1730,114363102257297),(1731,1121513963214520379),(1732,932341891634380939),(1733,1695891),(1734,914292853273387022),(1735,932345739992227975),(1736,13960339591),(1737,40379641283045987030056183532391727136),(1738,132506252337287),(1739,5030567478077582751586912049791008),(1740,4722659249834733010976),(1741,7895909072372517560347),(1742,1085497267669303441),(1743,8892294512816187367510),(1744,576527829895462971),(1745,117660361556054),(1746,8744783635362990399641),(1747,132505044361386),(1748,15839371434),(1749,16174915754),(1750,8744770118512968671318),(1751,8412728695499181465745),(1752,963817603619627039),(1753,38689869487768475837907003),(1754,115462278193299),(1755,16711647417),(1756,8966081492409895477334),(1757,68009973429028449807491099),(1758,64683139596477515096645646),(1759,1026944423790387353),(1760,133605024907350),(1761,4169256928722756698144),(1762,4501523500931586908202),(1763,1085495067438227601),(1764,8966081495708430155833),(1765,1026944424595849423),(1766,557137702331060462073510567991),(1767,4722875449006535335984),(1768,132506654736553),(1769,1974460),(1770,64684246671374755394920582),(1771,132503567728809),(1772,544998234658775126),(1773,1121502422705283232),(1774,73451135836105936261677142),(1775,9187582063122516156623),(1776,963873681800085551),(1777,132506252337328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef4122825b1861 0x151c2ae855f002e 0xbd434584850a86 0x81c0e8801905b6) (w 0x1edc3cd81510412 0x74c2d582a70e5a 0x661c08de0802f 0x18e40a8c37b0879)) (q (w 0x169c3de85951676 0x193c673804b0e92 0x1ddc1538d5f0f76 0x194c398804b0e92) (w 0x348a0e8c7b50f82 0x16542e58ad91502 0x98412f87bd0d66 0x1c3212fc25b0f72))) (q (q (w 0x165446f434380ea 0x272c0f582630f7a 0x4c12d825f0686 0x1edc3cd82470482) (w 0x14ec153872d0f72 0x34943de401383a6 0x377221ec55d0abe 0x157c21e87bd02a2)) (q (w 0x1ef41428c30887b 0x10f62ae855f087a 0x74c153801305b5 0x1ec38640138f7e) (w 0x9041a1825f1396 0x1cb43db879b048e 0x74c3e082fd054e 0x18b43df833b0026)))) (q (q (q (w 0x1ddc02587490c86 0x74c6c140138ec2 0x1ddc02587490ec2 0x3552009c1d10026) (w 0x90412f82f585ea 0x1efc153872d0f6e 0x81c17a425f83a6 0x74c21e801304be)) (q (w 0x1d243b0872d0f6e 0x190c3e08ce70096 0x1ddc0e8862d0f7e 0x7443bb862d1212) (w 0x1cc46d087768027 0x195c02587490b4e 0x339c009820b0f7a 0x1d433141d18f6a))) (q (q (w 0x361c0e8407580f6 0x18da009c7770026 0x11d4686407b8be2 0x99c13287bd0d66) (w 0xa9c1d081d184b6 0x1d4386425f8caa 0x2bea17ac72d0f36 0x9943de86b30326)) (q (w 0x17c412087b904ce 0xa8419987bf0c6e 0xd6c0e985ab054e 0xbf612f83610dde) (w 0x203a19dc4750a35 0xe8217ec1d305fa 0x222412f4343854e 0x1d2400987c10f16))))) (q (q (q (q (w 0x370212fc7770096 0x1d243e0888905fa 0x1efc009878b0096 0xe863bb87610542) (w 0x72c30285d50f7d 0x203c0e786650d0a 0x17ac3dd872d0f6e 0x1c320e7c2fd0c6e)) (q (w 0xe840e742fd9a62 0x97c1ad835f06ba 0x1d843bb878b1112 0x1f04009804b0e92) (w 0x343454089ce839f 0xbd40db425f8b2a 0x97c3de826104c6 0x1edc123824104b6))) (q (q (w 0xa74153872d0f72 0x98615087bf053e 0x1efc131c1d31b81 0x5445488660853b) (w 0x165412f82850516 0xa8400b425f8f72 0x1eec1a08526802f 0x8146d080170f7e)) (q (w 0x1d84150829d04c2 0x9860ce8b70802f 0x5c328825f0f79 0x5e3b082a10f7e) (w 0x9a4359826110e9 0x194414e864f0482 0x1d84153825f0f7a 0xa8400b83330f7e)))) (q (q (q (w 0x1efc6dc87c10ec2 0x1d243b087770542 0x5e0e780130096 0xa9c302894b0f75) (w 0x35b46e0429d8ec2 0xa243de86b300e6 0xeec0a8825b0516 0x66c17882a71b9a)) (q (w 0xbfc3698a4d0f4e 0x1ddc3b0829d0f72 0x1f04009804b0e92 0x1bba14ec017039e) (w 0x645268dbb12e2 0x1ee432485ad0f4e 0x29344a086d28033 0xa7e38687b910ea))) (q (q (w 0x1efc3868dbb11ed 0x14844a642f58ec2 0x8142ca89490c6a 0xcce1ad82a7068a) (w 0x368432887bd05ea 0x1c3400c8dbb053e 0x663df87c10ec2 0x146c28c8da515a1)) (q (w 0xbd623185cc853f 0x368200cc0190e91 0xd763d388750b5a 0x621afc19b053d) (w 0x1ddc0e78017053a 0x193a00bc0130096 0x193a00cc2a71712 0x643698d31174a)))))) (q (q (q (q (q (w 0xa9c0a983610dde 0x663b082a10e1a 0x484377818f1081 0x23dc0a9c7b90236) (w 0x1d8415089ea839f 0x54c19981ce853b 0x6432c87bd053a 0x663b082a10e1a)) (q (w 0x21a40c7853d0ddd 0x23da0e7c7b906ba 0x1b4c0a981cf073e 0x17f43df801905f2) (w 0x1d843bb870d1222 0x5c009804b0e92 0x166c31940198f16 0x73e2fe801682a7))) (q (q (w 0x1c346dd8d4b0ec1 0x1bc0b58154853b 0x9843594155854e 0x1b4c698835d02aa) (w 0x36ec14e835b197a 0x23dc3b041558e1a 0x291a14ec70d1b76 0x253c17883b7054e)) (q (w 0xa741ad8cbd1a62 0x1c346dd81550c7e 0x73c3df8761054e 0x1d243bb80170032) (w 0xd0a00bc0130096 0x1d8200cc1d10c76 0x1efc025874904c6 0x5563bb80170c5a)))) (q (q (q (w 0x55400c8335101d 0x1e2c3b087c11112 0x1d240098777002e 0x5c31689130096) (w 0x248436940198eee 0x12e153819b032a 0x146425e8dd90c35 0x191431d87610096)) (q (w 0x18b43df825f0f7a 0x4c00c87c1002e 0x206c43e404b8eee 0x146c54086330fda) (w 0x1ee40cd8dad0a32 0x1c320aac62d0f7e 0x1d843e082ff0096 0x5c00c81550da6))) (q (q (w 0x1efc2fe87770026 0x4e3bb80170c5a 0x163a00bc65b14a1 0x8c42c5401992c2) (w 0x11b4644404b844e 0xa34143866082ab 0x97e2d58a52839f 0x2344131c59515a5)) (q (w 0xa76009860d12d2 0x375a199c2c70c69 0xb2c199433584f6 0xa7452989188667) (w 0x1cc41698777054e 0x1ef400987b50cb6 0x1cdc55e429d8f16 0x24646d987ba8687))))) (q (q (q (q (w 0xb4c3bb82a70c1a 0x4c3da865b0e62 0x261a14ec29d0f16 0x11cc2e6435d88e6) (w 0x11b455e439f8ace 0x10f62af8c6a8743 0x1eea293c2a71019 0x166c23d453d8c1a)) (q (w 0x146c4f08daf0b2a 0x1b4c0c7863910d2 0xd6c1b083050dde 0xa9c3dc8853074e) (w 0x378c3de45678caa 0x17563dd85a311a2 0x17543de88b71b3d 0x183432787bb0b46))) (q (q (w 0x1e2c32a829d054e 0x18243df862d0f82 0x159a2eac7770026 0x15c41e941d183a2) (w 0x17540e887488acf 0xa743c587770f82 0x161a0e8c0130c06 0x74400989690682)) (q (w 0x26c2322c5950bab 0x1f0464a86b304de 0x191443a87bd0b22 0x1e2c009860d0f76) (w 0x744324863f053a 0x303429e41d18baa 0x17542c887c10026 0x1d243c586450f7a)))) (q (q (q (w 0x746009860303a2 0x333214ec9c10a31 0x1cc614453d8332 0x19166d8870c8bab) (w 0x1e2a342c0570095 0x7460e886458c8a 0xc3433081511ae1 0x206e00981d1060e)) (q (w 0xedc1dd828902a1 0xe8a40dc1d11036 0xbec37348d185f6 0x248603880fe9223) (w 0x25124a5c29b101d 0x1bc07f494d84ca 0x25c610a8a6492c3 0x1c6a4f5c5e10ed9))) (q (q (w 0x34fa523c76f0bc2 0x11240574a518ad2 0xef41e084ae94cb 0x2b4e0458c569523) (w 0x1c0638b86050e01 0x1fda5c4c08912f1 0xf408a47f787ae 0x2e9630288c09747)) (q (w 0x3442606c2791aed 0x8bc2b24c57842e 0x1bc0ae4c89846a 0x33360458258997b) (w 0x112673c5ad0f51 0x112c35d4045880e 0x1eb2612cc250d62 0x34962d68d238b56))))))) (q (q (q (q (q (q (w 0x286e3278a1b1a45 0x1732691c2f913e1 0x34f6233856f051a 0xf4a69fc27304a9) (w 0x2e7c3ef4d4b80c6 0x357e27e876a973f 0x1e22667cccf0e05 0x281c3644d7789fa)) (q (w 0x267c3664a079252 0x38436149299252 0x2f4a4cfc4a71a62 0x75c12b4d7d81be) (w 0x2c6324d8384f2 0x1d6c4b086ac98cb 0x361e2f0875a92c3 0x1d8a4d0c9a10b0d))) (q (q (w 0x16ac4694da58bc2 0x36b62ca86ba91a7 0x1f7a6d8c4bf1201 0xbec40f4db39202) (w 0x2fae3e98bea903f 0x1d6a6dcc0ff0ed5 0x14426ddcbe701fe 0x9942ea4dc1984a)) (q (w 0x16b42d387ae8bab 0x148c2c184f29b9b 0x4bc31b83530c72 0x31da279cb4906ee) (w 0x17843b54dd98896 0x201622488049bbb 0x37426ddcdbb0e0d 0x99c5f34de1851a)))) (q (q (q (w 0x13e427b867c9bc7 0x1ed432d878a89ef 0x19f61eb890e89f3 0x1f4487c12102b5) (w 0x27be4f786ec9bcb 0x18526f3c3850621 0x30a2296c5310a5a 0xe3c1d34531840a)) (q (w 0x52230ac1750cb6 0xf4055414980c2 0x2c53f8c3e9bd3 0x4cc098872a9bd7) (w 0x37be40280b49bdb 0x34d6003800d1a69 0x5226f8c62d0f61 0x1ac0554df3870a))) (q (q (w 0x37de069810e9beb 0x37e60698383028d 0x282a6fdcd3b1ab9 0x195440f4a0b8626) (w 0x29461468a50903f 0x2192333c2ad0ccd 0x2b26fec12b024e 0xf40874dff80be)) (q (w 0xbec25f861a9c03 0xdbc3304e038cb6 0x244648886fa9c0b 0x381e3af82fb0f65) (w 0x2c003800d0d29 0xe141c18bf09c13 0x38361c683a49c17 0x1a4a707ca530e31))))) (q (q (q (q (w 0x38460058007001a 0x2682709c1810dd9 0x1baa4d0c3d30b36 0x167c5454e1582d2) (w 0x8d611a85c89517 0x1ca270bc62d0ee1 0x89c6324e198256 0x38760b486e89c37)) (q (w 0xc4270fc0e905b9 0xf5c37f4e2186fe 0x26bc3c24e23897e 0x2a4a4d7c77f0f02) (w 0x2602712c3d7097e 0x1a82713c37f06f6 0x1c5a714c16902e6 0x65c1dc4baf975e))) (q (q (w 0x38b60908a989c57 0xa4a5bdc37b16f5 0x2842717c1c1038a 0x5fc3514e31832e) (w 0x1f4382417f9c52 0x2edc3c04e338eea 0x38d63168718976f 0x29aa71bc1691425)) (q (w 0x14dc1fd4e398816 0x1a8c6d8870c9c77 0x163a6d8c7170e36 0x594378490d921a) (w 0x38fe5e6815a9c7b 0x6e26cdcd9b0eed 0xda46b84e418836 0x39162f0870e9c87)))) (q (q (q (w 0x1b32723c2850769 0x1b0a724c17502de 0xea2725c175030e 0xa0c3624e4d8706) (w 0x393e0b9816f0d3e 0x39460b781690d81 0x3944361817b0dc1 0x394e2ca8b3a9ca3)) (q (w 0xedc1da828f0341 0x38463e78e109cab 0x35f43ba8e370dd9 0x1b2a72bc0df1aca) (w 0x395c36086d11bca 0x1f44f24de59aca 0x1e9c57287bc9caf 0x396e26287849cb3))) (q (q (w 0x29fc72ecc6515c5 0x1adc69a4e5f8e5e 0x398e2af87909cc3 0x32f272dce5b0d95) (w 0xa3c7084cbd81be 0x35e43864e658506 0x6446294d798d66 0x6143614e678512)) (q (w 0x5bc34f418582e6 0x215a0c2c1850d46 0xc1c5f84e69861a 0x39b614183b29cd7) (w 0xde45f54e6f8322 0x28460c88a109ce3 0x193a739c41509c9 0x18343f84e759aca)))))) (q (q (q (q (q (w 0x277e2d589de9cef 0x1d0256ac19115a9 0x35f43d847418702 0x35f43ba4e7982de) (w 0x23d26bece750c5a 0xfea47ac6370bd6 0x388449a83fb8b2a 0x21ac7354e7b8c1a)) (q (w 0x193c0c8862d0e82 0x37346e08e791bca 0x4146b282391cf6 0x370630484c102de) (w 0x13946f2c9431a09 0x8e43068969082a 0x37066e08e6b894e 0xabc51eca3d06a5))) (q (q (w 0x395273ec36d02de 0xd4c632812f060e 0x1cbc7108a7f06a2 0x29fc51e4e5586da) (w 0x5bc1b6872f161e 0x324251ecdc11aca 0xa4c04e8dc18152 0x31941838ce1076e)) (q (w 0x10544b48b0f0b1e 0x35f273fc36d0e5e 0x8e41fd8e791b9a 0x18244b48e6b02de) (w 0x35f651e81bf1aca 0x322c1a98ac3160d 0xa240d08b07825e 0xdb473e8c75076e)))) (q (q (q (w 0x129c51e830d1afa 0x28f60828d650a0e 0x80a6bec37d1cdd 0x6445bf4e6b8ade) (w 0x1ec422686bc9cdf 0x1ddc12f87ba9cf3 0x3594169860f1232 0x1f0212fc60d147a)) (q (w 0x131473ec60f0c06 0x391e1bf8e469d03 0x31f672a830d18f9 0x8e44b48e2107f6) (w 0x2c9272ac1050a0e 0xf8c40a4b2586fe 0x3a162ce86389d07 0x183c72c4e8786fe))) (q (q (w 0x3a2e52987e29d13 0x28f40b78e811d11 0x6440a34e899caa 0x1acc1448e7e8323) (w 0x1ef411c8c751202 0xc1c18686609d1b 0x3a043078b0f1d1a 0x28f472a825f1d12)) (q (w 0x2b94385425f82de 0x1c143048e0e947b 0x183438a8d650b56 0x28f272ac25f1c1f) (w 0x240435182891cfe 0xdb41db816118ea 0x41472a8c7d0e2e 0x32cc12f82390a0e))))) (q (q (q (q (w 0x2c3c44a4a3d84be 0x395451e8307061a 0x2df469a425f84be 0x28f60b98e290d6e) (w 0x35e263ec2310525 0x243a659cd651b36 0x1e1435f86fb00de 0x8e43048e7a921f)) (q (w 0x1b743168c8e9a6b 0x1b6c3658d650c12 0xe044e18c8f9a6a 0xdec3624d3584be) (w 0x323e12f8c8e9af3 0x10543078d0509c9 0x112c4164d9b8c1a 0x39562258d72905b))) (q (q (w 0x1bcc1bd82891c11 0x38a41db83bb13ba 0x243a4eec16102d2 0x243e187820b1c62) (w 0x1f6c3d8807d1ca9 0x38cc72a4e298fbe 0x18b43c0877f0eea 0x247c3bb4e299c52)) (q (w 0x180c74587849cab 0x359469a890f0fe2 0x8e464786090c1a 0x3a063f88e74921f) (w 0x1f7c3df882d0f61 0x38a43bb482d8c5a 0x8e4740482d905a 0x10544a184e49c53)))) (q (q (q (w 0x183c714882d1b36 0x24d448782391cf6 0x34d44ee86090c1a 0x20b67078c8f061e) (w 0x163a487c1971469 0x1bcc70449dd8362 0x323e1b48e6c946b 0x29fc57188b718c9)) (q (w 0x34d61b6872f062a 0x8e469a8c7d154d 0x38fa6cdc82d18ea 0x2ba42c7811b082a) (w 0xdb41db81611aca 0x32166b28c849c13 0x2e6a707c7f30d75 0x321470785bb0892))) (q (q (w 0x382410285830436 0x24d43f886390b22 0x366c14586090c1a 0x31d412d8d650472) (w 0x1b4210dc82d06da 0x814121807d1cfe 0x344c36d8ae30b4e 0x86c0cb828f0512)) (q (w 0x8e463a83b704b6 0xdb4397825f1aca 0x2c3c362421b905a 0x86c183830f061a) (w 0x92210dc82d04be 0xa2c69a4249861e 0x183c6d84b9b98ea 0x28fc0bf8b9b0c06)))))))) (q (q (q (q (q (q (q (w 0x86c361830f0492 0x1ef210dc25f105a 0x1e02124c6db0982 0x8d41dc425f9202) (w 0x10040234235850a 0x2242023c0ab0162 0x34a435e440186fa 0x8de11b8428905b)) (q (w 0x3992214c2d3133d 0xddc70548918512 0xd161538344933f 0x38da642c5011ae5) (w 0xf3c58144ff89fe 0x2f0e0128bc29607 0x3512537c39914dd 0xe2c6ab4d138a02))) (q (q (w 0x26c632889b09a53 0x39223fac38d0fe9 0x16a43fb4d459c9e 0x237e67688de8fef) (w 0x107a326c4990c99 0x62c6d7441f8a5e 0x25361c6894c8a5f 0x1752469c39711a5)) (q (w 0x5c46b045d58b5a 0x19f62d4867c9aaf 0x186240fc397103d 0x16b41214d618ca6) (w 0x25161c589449ae7 0x2f4a0d5c1ab1395 0xe5c16e49cb8a0a 0x2c1e1bb8b0697a7)))) (q (q (q (w 0x2ea15ec52d0579 0xf2c42c40bb8a02 0x14061cc8d468797 0x26c2296c2a7129d) (w 0x19544a648598b46 0x253e1838c4c929b 0x5a4a2c6551289 0xe6c4e54017871e)) (q (w 0x351e02b84f0989b 0x16241a885370e75 0xf2423f4d9b91ce 0x2ffc632835088ff) (w 0x31926d7cced05c2 0x1cec72e4db1845a 0x382e2fd86369c13 0x2fac707c5a70a55))) (q (q (w 0x3382714ce1117e2 0x328a670c37b1c5e 0xc1c69b4ca38512 0x18e42c888589c6f) (w 0x2a1e0978a869c7f 0x1c5a411c8230e29 0xdb438d8baf1c7e 0xc1c1d88dae975f)) (q (w 0x36be1b68b9b061a 0x6743068715175e 0x1c125d7c21b0e1e 0x1c646b28baf14a6) (w 0x6824efc9df0c12 0x1fe46434b07960e 0x2e6c12d87c70c72 0x86c583830f18ea))))) (q (q (q (q (w 0x27c49e430f86da 0xf541eb87a9138e 0x327c36a80df095a 0x18343e2830f032e) (w 0xc3e10d87b513be 0x1f241878a530ef1 0x32a2187cd650436 0x22642fd8515165a)) (q (w 0x2c1e6708a538c6e 0x67411c836d1b5e 0x18b43554b9b861e 0x1b2a727c6bd175f) (w 0x399636e8e5d8c5a 0x359473a8e4f197a 0x6740cd8b9b1966 0x277c0b0830f032a))) (q (q (w 0x18346d787f0861f 0x39ec3f849df8472 0x8e418789df0c1a 0x3112187c6030c12) (w 0x11ec28d49df860e 0x169c12249d393a6 0x31160b586a09737 0x1bda50bca170d85)) (q (w 0x3402659c71702c6 0x2faa65ec36906ce 0x146a6d7c36906ce 0xde41d94a6394c6) (w 0x285c0b18c449cdb 0x146426d8afa988b 0x1f1c70787789ceb 0x274a707c21b0f92)))) (q (q (q (w 0x14644f08a631652 0xdb465181c31c1e 0x146a4e9c30f076e 0x232427084db10fe) (w 0xedc1b68e0f13a6 0xdfc714830f1c6e 0xc3c71b83b706da 0x36c453f8ae293a7)) (q (w 0x383e39786390b3a 0x1f1c3bc85a712b1 0x226431b49598f92 0x383c4ac8e298a32) (w 0x38dc10d89d3061a 0x14ac5f84959861e 0x25641b6837f17d6 0x8e44e9830d1cee))) (q (q (w 0x34b24acc30f1c6e 0x39a4458821b1c52 0xdb473d421b9c6e 0xc3c11c89590436) (w 0x113c642421b8c06 0x2566548879a861f 0x6ca10dc6090435 0x85c6cd49d3855a)) (q (w 0x1aac48087789523 0x1de26cdc2a70f02 0x366c73dc777097e 0x16a43d74d9b854e) (w 0x1bda3f5c7eb0fb2 0x3a0636d87171486 0x22ec1b383691541 0x1f142d487a89543)))))) (q (q (q (q (q (w 0x3a2e5ab868e9d13 0x5fc35a8e3d0e1d 0x19ee25f867a9c7b 0x20d2550caa1184d) (w 0x39a4550827f1392 0x1bd45218714906b 0x290e3dd877f0db2 0x2a863de8e810f01)) (q (w 0x2212613c4bf0f89 0x32cc36d488586fa 0x3a360b186f09d03 0x110a747c25b10b1) (w 0x13b2748c58b0496 0x9a43f94e93891a 0x1b740b186f88fe7 0x2e161838b849d2b))) (q (q (w 0x1d244768cbf0e95 0x23b473f874691db 0xa2405e86c701be 0x1d2c48086a7032e) (w 0x1d4406b874902c2 0x67458346a78ea6 0x33ac1da83930d4e 0xb4c10d80d71d0e)) (q (w 0x383a1c9c60f06da 0xe4c4ef83b7061a 0x34d21c9c60906da 0xb8c1888e5f060e) (w 0xe4e1c986a786da 0x3a1c548827719a5 0xe4e1c9893506da 0xb8c13f8bd919c5)))) (q (q (q (w 0xe4e30483928e97 0x1a8a3a8c11b09dd 0x311450b86e102ee 0x22ec307821a8ea7) (w 0x366c3c2421b8726 0x18b46d948bb854e 0x168c3bf425f84be 0x168c3e248ed8f02)) (q (w 0x58445d49df8f8e 0x21c6c18bf0942f 0x32fc1da877506f6 0x1dfc3bc8d2f04fa) (w 0x327c1538a170eee 0x2a4672c87b4942f 0x2382583ce350e09 0x292e73280df1496))) (q (q (w 0x31165f8862d17d5 0x1f6c671c62d0efd 0x2e2c5258a9099d7 0x327c5838c4503ae) (w 0xed41bd864f04fa 0x285c0b081a104fa 0x292e1c9821b1d0e 0x2a463bc862d0f91)) (q (w 0x193c12fce4f04be 0x327c0b08a4b0e82 0xe4c10d8e87142e 0x1b143528a349497) (w 0x360c1bd8151112a 0x68413e8087076a 0x1f1441386b882a3 0x3362362c5a30db2))))) (q (q (q (q (w 0x1b6c4fc88278236 0x1d0436287bd0e2e 0x292c3f588ed02a2 0x3a1c0b08393142e) (w 0x149a0a8cc9f0436 0x38443e68527988a 0x544183830d17e2 0x193a0a8ce870726)) (q (w 0x5840a881971176 0x18b43c046c58726 0x1b12525c7df142f 0x5840a8819704be) (w 0x1fbc240425f8726 0x33fa362c4151922 0x2d5c3494cff8b46 0x2c3420a86c50116))) (q (q (w 0x97c3f58de519fe 0x5440cb821b126a 0x12fc3e3425f82c2 0x1e12362c7e10f7a) (w 0x34d63f18cff8c5a 0x34d425f891f1cf5 0x309c3ee491f9522 0x247c32785a30f76)) (q (w 0x65c45d825f0d8a 0x5460b0839302a2 0x97e12d83af1c7d 0x2f0c0478d8b0371) (w 0x2fcc0eb88e100aa 0x22ee3be83b506f6 0x1e043bf825f19ca 0x3a1c15387850efa)))) (q (q (q (w 0x168c5214c27833a 0x66c0ca81610c9e 0x66c0ca81611542 0xbc41d688f49487) (w 0x1dfc12f88ba875b 0xaea12fc19d0c5a 0x97c3c186f90242 0x6540b080df075a)) (q (w 0x292c583819b1cca 0x309c5218d351caa 0x544743821b0726 0x97e73d878482a3) (w 0xeea0a8c60902a1 0x149c5f843ad84ee 0x329470887cd0726 0x54471b821b110e))) (q (q (w 0xbc450a41518c12 0x54630781508a4f 0x22ee68688dd1519 0x238402a8bc30b2a) (w 0x1d2c49a830d03ae 0x33743048bf3106a 0x8e413f8bd919da 0x5461c981510436)) (q (w 0x35c210dc3811c51 0x18340a8439386fe 0x1d2e14483b282a3 0x1f7241ac20d18c9) (w 0x164a46ec7e10b46 0x8ac023459380fe 0x112c642404784aa 0x28561828c1a8457))))))) (q (q (q (q (q (q (w 0x290e7248e4b0e0d 0x79a546c9010d59 0x54446341e783e6 0x9046f18246984f) (w 0x33961828d60994b 0x366e15681311509 0x36ce34985a30d05 0x1c5a6f1cd630f25)) (q (w 0x85c5da4e0f82ea 0x38d66b187709c53 0x38fe25f860f03a1 0x39261aa83751bd5) (w 0x33ec07e4e598266 0x16c72440fd8c1e 0x1e240448b890cbe 0x2f406f8cbf19f7))) (q (q (w 0x1e2c3c8878f042a 0x75c29382ee9cbf 0xd6461f8c028a4f 0xab42938e7b8262) (w 0x183c07e8e5f0e52 0x3f60a887910d9a 0x1ca465f821519f5 0x36c07a80ed0f16)) (q (w 0x396207ac7910f1e 0x149e10a878f03ae 0x149c12c807f1519 0x75c73d4527842a) (w 0x149c39482ad05de 0x1ca207ac31701ea 0x149e1bb89710cce 0x3d60a880f501f9)))) (q (q (q (w 0x1d0c07a81690179 0x358c0a885270dd6 0xa9c0a88e35184e 0x1ca207ac1511bc6) (w 0x362c3c440fd95ce 0x2e8a07ec0fd15ca 0x8446f546678626 0x1d0c07e42119c92)) (q (w 0xab454181b281fb 0x1bac541c37706a6 0x3862546c70702d2 0x1c1c0b486eb024e) (w 0x3f60a880fd151a 0x6c2298c53106b1 0x2a361aa8353055a 0x3f413389a91312))) (q (q (w 0x2eb25d1c0f501ae 0x197c2c7806b040a 0x183c572872b082a 0x2e8c5738131036a) (w 0x2b9607a80d701fa 0x2e8c09981311941 0x1b82572cae5097e 0x2b940ba81811506)) (q (w 0x4ac3704a8381fa 0x1b8409386769747 0x6040ba8a831746 0x2a5a07ec0fd15ca) (w 0x10543d7809514ca 0x1a41d2899916ae 0xbbc51b81e713da 0x2f5436d831301da))))) (q (q (q (q (w 0xd6c1bb837518ca 0x2a341ac8c3f0d8a 0x26a434982ad0c1e 0x1e4c07a80d70a0e) (w 0x25607e87cf02a2 0x4cc0f3c1310d25 0x383c07e80951333 0x2560a880fd0f26)) (q (w 0x1dd207ec0811545 0x13f43d64a379be2 0x18b4467879494cb 0x1dc43a18d770c9e) (w 0x51a3a1c1510e52 0x233e01e8df31c9a 0x3403083850285 0x233c08783090626))) (q (q (w 0x3b40b486eb01a2 0x58452181890e0e 0x5443c787290e86 0x2543f880f50a0e) (w 0x62c08740ed9352 0x6f43048c448627 0x39ca1c2c1b90376 0x1ec23a1c609126a)) (q (w 0x233e3ba862d0c12 0x99c635844b0e86 0x2a0e06b864f0abe 0x1f6c551c49109dd) (w 0x1dfc341864f0c5a 0x26a404a87f11506 0x2c1a076c0f501da 0x18243ca4a839032)))) (q (q (q (w 0x1dc43278ae58c5a 0x38543834ba38fe2 0x2545018ba2975b 0x309e07a87f102a2) (w 0x11242258443119d 0x16c133855f18d6 0x2545d18053184e 0x3b40a880f501ae)) (q (w 0x1dfc4618852919f 0x2e8c0968267119e 0x54407a80d7012a 0x3d450e48cf81da) (w 0x1d0c4f78774943b 0x1d0c09483848e87 0x99c2af8c6b0896 0x32c4098a648e87))) (q (q (w 0x38fc06b87430d06 0x3b45d188cf143a 0x1a0e0a880f5012a 0x1b823a1c12d0dc1) (w 0x5d43a186770252 0x3b45d186830302 0x3b604a80f502a2 0x1a0e31686090fbd)) (q (w 0x3d43f887810c9e 0x1faa04ac0ed012a 0x14dc10840ed923a 0x854657858903ae) (w 0x8541ac82af126a 0x1d0e5728770855f 0x2892467c609160d 0x183c076491d8432)))))) (q (q (q (q (q (w 0x162a4f7c05301db 0x157c564825b190e 0x27bc02c805b0012 0x2b7a4f7c0951352) (w 0x1e440968ac91186 0x16409989ef0efe 0x2540a880091352 0x27be07a864e9187)) (q (w 0x287610b82ad06b1 0xe9a512ccd90fd5 0x27ba2dac5110b6a 0x6c41ac49ef944a) (w 0x2a72532c3850366 0x21c2c88e4f08aa 0x190c20a865f0b0e 0x18b43ba4a9d926a))) (q (q (w 0x2a746798a3695bf 0x74425f8609153b 0x1f6a572c55f143a 0x2e8e3bf862d0c12) (w 0x29943078ae5143a 0x230c04a815113de 0x309e6d9864e95cb 0x2e1c643c8130fd5)) (q (w 0x1e445728c270196 0x54407a88c3101a 0x16d62da864e970f 0x33cc2c784151bd9) (w 0x6d442784bf042e 0x2a721c2c60f070a 0x38fc2af86090c1e 0x2e1c1c281311746)))) (q (q (q (w 0x2540a888c315ca 0x6040ba86e0870b 0x19da54ecbad1187 0x149c4b88ae582ea) (w 0x1c2a293ca9d06ee 0x1c525c3c78902ea 0x2a325d1c79102ea 0x20345d14bad86ee)) (q (w 0x2b965728728984f 0xe1407a8151184d 0x1d0c0ba88ce984f 0x1d0a293c0090a4e) (w 0x29945d68a8302ea 0x2b92293ca9d0a4e 0x2a74293812d0252 0x2540a88385184e))) (q (q (w 0x149e3418780870b 0x287434942af855e 0x2544f782af0a4e 0x3b43274095870a) (w 0x3b604a80f500a6 0x1a4c0658c870c9d 0x2541c280f501da 0x3b44cc852681db)) (q (w 0x1c6a04ac385012a 0x5443cb864f071e 0x2543f087dd0b46 0x287459f875681db) (w 0x1a5c3238a8d06b6 0x5443cb80ed1352 0x34d207ac0950fc2 0x26a434b80f51546))))) (q (q (q (q (w 0x1a5a07ac0ed012a 0x3d404a81310266 0x3d43048d3481eb 0x1c6a076c09501da) (w 0x1e5c07680f582ea 0x163204ac151012a 0x6cc1ac405d80ba 0xf4a076ca1d042e)) (q (w 0x8a418842af8e7a 0x149e1fd83859292 0x163613d81d704a5 0x1a0e4a4822907f5) (w 0x1dd239ec74f1519 0x2d923a7c77f0b52 0x22dc5cc4757858a 0x254277899992b6))) (q (q (w 0x27be60787889353 0x4c44a489370361 0x299604a89351352 0x2a0e02d80530cbd) (w 0x22dc31c8129070d 0x149c49b8a390362 0x24d453285951292 0x18244d4809502a2)) (q (w 0x3f623380fc9353 0x28e638981750f1d 0x21c2532c40b1a85 0x103c4e04a8d8912) (w 0x2eb618287f496cb 0x24d2613c2c705dd 0x105449e84e507ce 0xc73944e58006)))) (q (q (q (w 0x18da650c96910ea 0x2cb428c8caf8272 0x33644388cd71652 0x1cc4650808b1922) (w 0x163a650c8751172 0x25a459ac415166a 0x296443884f1165a 0x22e443a8ca1082a)) (q (w 0x14143d54ca18e62 0x28543614cfb8e26 0x14143d64d778e2e 0x5b43684db38e2a) (w 0x1c5c28287ae9bc7 0x9640fb88349bd7 0x183c650483584ae 0x14cc0e38e3a9943))) (q (q (w 0x19dc282872a9bdb 0x213c28186769be3 0x1ef428187169c1f 0x32846c58e0e9c2b) (w 0x4cc2784ca190ea 0x38d60298d049c33 0x21d4650841709e2 0x108c57b4ca18c1e)) (q (w 0x13341574e3b879a 0x38fe23184cf098e 0x171a724c25b1851 0x13c229ac5350a6e) (w 0x286620b85c79432 0x25ca650c60d1941 0x14143824e4d891e 0x106c27645058eea))))))))) (q (q (q (q (q (q (q (q (w 0x26ec2128ad09cb3 0x140c3824e5f899e 0xbc42964e7b8eee 0x26ec2598a729cff) (w 0x37c406184ba9d2f 0x335a6f8c87507d6 0x37c431c834b0272 0x1cc423785951292)) (q (w 0x8a40ce83869be3 0x18e46548a010bf2 0x16444c985890c66 0x192431f83310b6e) (w 0x1cc428a84490a32 0x16241a586389d33 0x14142db85911d37 0x37c46f5855f1d32))) (q (q (w 0x192431f84ef1cb2 0x146428a84491b66 0x232c3988cfb1d2e 0x21d4294860b0c02) (w 0x37ac2c888f88a0b 0x141424389cf1326 0x36cc74b85150892 0x33ec300860b1196)) (q (w 0x1cc4324863f10ea 0x271c25888128a0b 0x12c639885150a0a 0x328438185030ec1) (w 0x14141a08b1e8c7f 0x12c639885150962 0x21c4324c4871025 0x1cc428284b110f2)))) (q (q (q (w 0x23e620b8e189197 0x33ee35985030d45 0x1ffe43b82fb0ffd 0x39ec28188f70e31) (w 0x46c31f8ca10026 0x140c1b687fe8a07 0x2cb4278863706b6 0x2d2c28c81610682)) (q (w 0x118c70a863f119a 0x232c67d88b910e2 0x1cc428284b108ca 0x140c4b38b348c7f) (w 0xd0431b84f106b6 0x22e4438863f0bea 0x1cc428284b11196 0x26d42cb89ba8963))) (q (q (w 0x262c26689a310ce 0x2d5c52c8e0e8a07 0xbf2282c8751432 0x181c25842fd8852) (w 0x204c54685048853 0x10a443a88b90682 0x10221a0c4b10e62 0xbf416d44298aee)) (q (w 0x14161428c648963 0x13744dd848d14e5 0x10a31fc4c710f2 0x10e2e6840903f2) (w 0x1fd2398ca07074d 0x134428c47ff85f2 0x21d610a8b6290cf 0xf4a43bc5fd0d01))))) (q (q (q (q (w 0xbc431548b98f9e 0x23361f3893c9197 0x14ce29985370b0d 0x44408b82c901b1) (w 0x193e1a0864e951b 0x1d6a5a5c9c90655 0x59c3504ca19252 0x3745174cfb82e2)) (q (w 0x64c3b886cb0d56 0xd040b08195031e 0x1b54699870e9b67 0x28f46964185830a) (w 0x2e1e5c387a89bd7 0x1c1a6edc3791bb5 0x37c637586cd02c6 0x1432360c16d0d81))) (q (q (w 0xa2c629450d8682 0x15bc2cc88949c1f 0x368270ac5cd0b96 0x16a43c84da18682) (w 0x376c6964e7b8f12 0x234a6edce0f0802 0x59c3604e0f84d2 0xeb618f83ac8d83)) (q (w 0x3a6623881990a39 0x1e2438581710d61 0x1e2432a87b29d3b 0x22a46b387929d3f) (w 0x1bc40b3870e9153 0x56254eca9d0f1a 0xa041cf41598682 0x3a862ca8ad89acf)))) (q (q (q (w 0x1c5a6ccc3611b31 0x2822751c70b0896 0x196c3c94a098682 0x19443d74ea58cae) (w 0x194c3d94ea78f66 0x194c6804ea98f52 0x194438b4eab9a5a 0x19443ec4ead8e36)) (q (w 0x113c35f4eaf8fba 0x3740ac4eb18ca2 0x384e70987889d67 0x1b82410c8210f25) (w 0x37c436086c302f2 0x37c61c68b3e8d83 0x3ad637681630da1 0x3ade35c81d30d51))) (q (q (w 0x2d32515c3411455 0xd040ad4b4d83c6 0xa1c1468bf082b7 0x3ae65e68c28850f) (w 0x462287c3410a1d 0x28ac3554ebb864a 0x3af608d815a9457 0xe8c12d835b17a1)) (q (w 0x286e1a08a1a9d7f 0x3532760c1711531 0x74c3b54d4d84b6 0xd045374ec38fb2) (w 0x3b16084814294df 0x28ba763c07d02b5 0xd0441c4a2f8682 0x3b2606e89ca9073)))))) (q (q (q (q (q (w 0x5f6370817d0d45 0x1ea275fcebf074d 0x3d43e54e139c26 0x2dce5b9876281eb) (w 0x1cea282c28b0a09 0x2b8c5e882ab04ee 0x3b2e1b6872f042e 0x5720beccfb02f9)) (q (w 0xd04254415d8682 0x14461a085108953 0x12b20afc34102bd 0xd0425744ad8682) (w 0x12ae1a084aa895f 0x10da21ac3410869 0xd0421944378682 0x10e61a084388867))) (q (q (w 0x2022459c3411165 0xd0448048098682 0x284e1a08a129203 0x14aa567c341159d) (w 0xd0406b452b8682 0x33461a08cd081af 0x355a630c34118c1 0xd045164cfb8682)) (q (w 0x280e1a08a02945b 0x28a2406c3411019 0xd045504a298682 0x25661a089589543) (w 0x26a20a8c34102a1 0xd0404a49a98682 0xd061a085b4812b 0xba40d9802304b1)))) (q (q (q (w 0x8c5fb45b5855a 0x195c10587de97ef 0x3b3628489c09aaf 0x2c22767c4df1315) (w 0x262c23189c10c46 0x18042ff8ecf14aa 0x1c6252ac4630fa6 0x19044fc4b098d4a)) (q (w 0x1f4c76685149d9f 0x17fc64287da9da3 0x29543d88613122e 0x56a769ced10892) (w 0x1c438c4ed58242 0x3b4423a86bd1da6 0x1c0a52aca550f62 0x2d9217ecd3105fa))) (q (q (w 0x133c2318b270a6a 0x2d9669c8758964f 0x12b269cc4830951 0xf542564ed181c2) (w 0x3b5e0e98bd29da7 0x172a76cc483095d 0x2952025c5990096 0x102c2194a558bfa)) (q (w 0x3b761eb84ae9db7 0x102276fc0db02b9 0x10d2770c0270036 0x3b962768ee38816) (w 0x1bd438a86a50efd 0x940f44ee78db2 0x1c144f286ca9dd3 0xc6c5f947778eee))))) (q (q (q (q (w 0x1bc0ae4eeb8642 0x35ee6bd86b29ddb 0x31d41b6831b0d01 0x1c46424eef842e) (w 0x1f7c3d887db1722 0x3bc638c86bd0f7e 0x1af2779c26f1089 0x5ac0ae4ef5945a)) (q (w 0x11a45454ef780e2 0x3be608d81589517 0x202277dc06b02b9 0x306c3aa4efd80d6) (w 0x3c060b083a49dff 0x1ec2781ca990f61 0x68c0554f0589fa 0x3c260ba87189e0f))) (q (q (w 0x1f7a785c4490a21 0x16845ca4cf399e6 0x3c362d3864e972b 0x2faa787c5ad0c9d) (w 0xdf41bc813f1306 0x3c461448bea9307 0x42406980ab1afa 0xc645f54107820e)) (q (w 0x3c56083814c9e27 0xa245f583190e81 0x3c4a78bc6f900c2 0x3c5c1d98f13863e) (w 0x744c18f1500c2 0x30c096868f0046 0x1be435e86dd0f2a 0x3c5e78983ba9e2b)))) (q (q (q (w 0xde40c84f1980c2 0x3c641448beb01a6 0x37a278cc6f900c2 0xdf41bc8beb0512) (w 0x1be478c81070286 0x2fac069850a820f 0x142e78b80990512 0x1841be8ec51af9)) (q (w 0x1be478a81070a16 0x5cc0b486dd0d7a 0x1e540b0871902de 0xe041d941079e12) (w 0x34c5f582890a17 0x39c26becb7f1e26 0x35f40878143007a 0x2faa6becb7f1e26))) (q (q (w 0x34c0a0874b8e96 0x39b45f541419e26 0x504087803d0146 0x1be45bf8f131afa) (w 0x1c640b981690d7a 0x41c784879502c2 0xf45be8bea8147 0x1d2a0a0cf13021e)) (q (w 0x3c4c0a0813d01a6 0x38045f541419cde 0x1af40a086f88e97 0x1e540b0817302d2) (w 0x1c6405181071e12 0x1b740b787188147 0x3c441dd40a38146 0x506328864e820f))))))) (q (q (q (q (q (q (w 0x57a053c0a70299 0x35ac3aa839b00fa 0x28c3e482610f62 0x7f45f54b7f82c2) (w 0x46c5bf83791306 0x354c347498382c2 0xacc0f880cf0dfe 0x17c052837917d6)) (q (w 0x128424c81450322 0x12f428d8c5f156e 0x5443b689bb0f7e 0x14644e087e30ca2) (w 0x1f243e98a9f02c2 0x24c19689830146 0x1efc06f865102a2 0x1f8c36e87191376))) (q (q (w 0x2a7c0b085191382 0x24e3e980a30f92 0x584049833b0fbd 0x57a049c0a30f92) (w 0x58428d40cf8236 0xace05187c90323 0x26c25080cf0289 0x24c03582b318be)) (q (w 0x1c8436e87bf01be 0xcec3ef865102a2 0x14644e087e31376 0x28c3e487d3153e) (w 0x24e3a0871902c2 0x24c35e816b0e31 0x3a5438c40938dba 0x5043f140938126)))) (q (q (q (w 0x134457c8a0c819f 0x59410d86f88283 0xa2446486bd09c6 0xeec38c80930382) (w 0xace0b080a30f92 0xacc250c37b17d5 0x5841dd83b7045e 0x1af40b286f88567)) (q (w 0x5841d58283186a 0x1f243e98a0d1e26 0xeae049810d0146 0x1be40b2853d0d79) (w 0x1f4c1d583b906fa 0x1c6405187c902c2 0x146404982b31e26 0x24e05187c902c2))) (q (q (w 0x33d2159c0811bfd 0x42c05a43ab8012 0x14f2085c063028a 0x28e05187c90fa6) (w 0x28c35e81710e31 0x1c62051c0930f2a 0x1e5405186dd02da 0x27e43df40938126)) (q (w 0x191c26d84c70dba 0x28c27e87c88147 0x256c20a87df0f62 0x13b4277811b0e32) (w 0x126424f84bd0126 0x1f245ea87e28147 0x13544dd84c90dba 0x33ca390c6470fa6))))) (q (q (q (q (w 0x105420987b11672 0x18ec25e80930fa6 0x37c25549838f92 0x2ae455684aa956f) (w 0x63c35e86dd01be 0x1efc4c1851b0326 0x1fb438c8647097a 0x13ba4c1c0a30fa6)) (q (w 0x24c0ac811b0966 0x37448c4aad8c8e 0x129c38c8aad1573 0x2b4421184d50dba) (w 0x1322211c9830fa6 0x260c3e984230826 0x13263238ec68847 0x2d624c1c59b0b15))) (q (q (w 0x280a051c0a30846 0x287c1e94423871a 0x280e3e984ed090e 0x1c8450fc5150f91) (w 0x17d44da47218fd2 0x1c843ef895b0b2a 0xf4c20584330892 0x1f4c49a8a030826)) (q (w 0xf5432188c50c16 0xf4c24388130f62 0x17e431947218fa6 0x96413c858317d6) (w 0x1f435e875504ae 0x350c013802d00e2 0x134c09487190d1e 0x13bc27683d50c86)))) (q (q (q (w 0x121c4098e590f62 0x335c556c7d307a6 0x13b25acc4ed0816 0x1af438c807114ca) (w 0xb7c23b4a658c86 0xa2405580af033a 0xc215806914ca 0x183c3408db1045a)) (q (w 0xf4c1b686370bf2 0x2d640978aa70fa6 0xfac013802107aa 0x1f46a1422d8856) (w 0x1d5438c840b14cb 0x2d66321867909da 0x13b42058aad0e41 0xf54116879516b2))) (q (q (w 0x10ac1f5802d004e 0x11242258a1e845b 0x102c45a858a8e43 0x10d42dd85910736) (w 0x283428f4a1f8b4a 0x260e2088982955b 0x17b2211c5a70845 0x169c3f945ed87fa)) (q (w 0x355c3f147f39aca 0x1ac21c4b598ca6 0x2dfe22484328873 0x19e2679c30f0f25) (w 0x19046164cf583be 0xb9c0174d4385e2 0x261402484ad07aa 0x4c40ab87290f12)))))) (q (q (q (q (q (w 0x1ab40b5890b0236 0x96412b82150502 0x70418587971a86 0x1dc446387911052) (w 0xc5c36680df054e 0x1dc43c788350e0e 0x20d2024c8c7054e 0x12426187970616)) (q (w 0x231c15387710f1e 0x12618b86cd1052 0x55e66680890365 0x303a173c2ad1a35) (w 0x27bc256430b8c1a 0x303e0b586cc906b 0x1ca415682e705dd 0x231c0eb8ccd1712))) (q (q (w 0x346e15387711052 0x1ab46a1c44f086d 0x9e43c987890616 0x334c2c68d1b00d6) (w 0x1dc432582170cf2 0x20a446381d7054e 0x962185c8290c1e 0xba453f82530d0a)) (q (w 0x4cc3b84685842a 0x1e3c4148211054e 0xa9c3b8830b0423 0x9d467986ac99a7) (w 0x964129806b0106 0x29fc0d9878b1806 0xbbc30782a5055a 0x1dc4669830b0f1e)))) (q (q (q (w 0x231c3068791054e 0x366c394430b9052 0x1dc4669830b03be 0xc2e41488c7054e) (w 0x77c601c0230cf1 0x231c4148d9b0e52 0xc2c679c2a70ee2 0xbb412c430b99a6)) (q (w 0x1dc467982150112 0x1e2441488c7054e 0xbac66642ed8616 0x6ba679c2ad0366) (w 0xd640ef8d1b8262 0xc2c3c48cf305de 0x1dc446382ed19a6 0x1dc410b8829054e))) (q (q (w 0x30b2176c8c7054e 0x242c1d481ff05ea 0x271417886410262 0x1b3430187970986) (w 0x1e2c024824b062e 0x231c17682e50c1e 0x18343c882a70ee2 0x1c1c06f88351052)) (q (w 0x1b3430187970986 0x1834307878b062e 0x1e3217ac2ed1052 0x190400282f51352) (w 0x20a4301832f0c1a 0x1dc446382ed062e 0x22c41a42f5854e 0x12426182f50e52))))) (q (q (q (q (w 0xb943c5879701be 0x1c1c306860f0c06 0xc5c3668829118e 0xb841ac404985da) (w 0x231c024821500a6 0xa9c3b8882905da 0xb84611821085c3 0xbb44638049042a)) (q (w 0x3862024c2a70ee2 0x130427e421180ae 0xb962248cd085c3 0xaba176c4730741) (w 0xf342348b030ad2 0x159c58a42f5878e 0xc5e544871a8617 0x1982197c27b01ad))) (q (q (w 0x1a421d0c1d11626 0x173c57c44738b9e 0x20a676d84ec8acf 0x20d600580071719) (w 0x190451648c796b6 0xea432d8d2c938b 0x1f1c32c878c9607 0x71c5814b159d4a)) (q (w 0x262a5adc1c90386 0x22a423185351c7e 0x2e363058601115a 0x308e456898b1151) (w 0x2c5443986591171 0x1f7c32c8794985b 0x70414c895299a7 0x14d42318b5a99e7)))) (q (q (q (w 0x361c32d8da49aa7 0x359660886809aaf 0x35f62b781f70b99 0x1d6a6cdc2a111d5) (w 0x2c0a6d2c7630cb6 0x2e5631c8975172a 0xe1a6f4c2a10f01 0x4e40d8821d19e6)) (q (w 0x13c45ab858f166a 0x379420a859d0c6e 0x11746168abd0bea 0x145428c845710f2) (w 0x259c2ff842b162a 0x12ba59acc23171a 0x30b622283d505fa 0x2d0659a8b411845))) (q (q (w 0xc766ac831d0c55 0xc745818d7d1775 0x10fc616431d8b9a 0x14063831d0086) (w 0x13bc24184930182 0x15b449784f90c06 0x103c1e9845f0b42 0x354c5c685fd15ee)) (q (w 0x2cd4611898b1682 0x6246ab885a8087 0x308c30180430236 0x2e3459a898b09f2) (w 0x22a426f8b148087 0x340432a83a8863b 0x2cd62f68042887f 0x2bdc1e985ef02a5)))))))) (q (q (q (q (q (q (q (w 0x22a458a84d910f2 0x105459a8043171a 0x126458e84929683 0x10c5c684ed16ae) (w 0x2d046a98415166a 0x6e40de843e8087 0x297450c8b570376 0x2d0402188ad08c6)) (q (w 0x19543664043882a 0x1e3c1e94a5d8dbe 0x1dc245cc8b90cb2 0x1c1a58ec7810cb2) (w 0x1b3259ac7170cb2 0x21b25a0c6db0cb2 0x19643de486d8236 0x21b47678b8d8f16))) (q (q (w 0x27045458b351682 0x6640b08515099e 0x3a0a545c0430a36 0x167c2e584e9013a) (w 0x2cda5ddc3c7079a 0x27440a4987930e 0xf4c1cf83f7102b 0x1d447678a5c966f)) (q (w 0x126431b837103a2 0x168421f8b37093e 0x29445dd89bb130e 0x21e454588a9114e) (w 0x146c0cc81610a2a 0x2db428a47518086 0x205447449879152 0x38fc4c384e907ee)))) (q (q (q (w 0x66428a88791152 0x1d463a880430a36 0x2d045c6886d13f1 0x136476688b9166a) (w 0x6643a884cf09be 0x190428a851b02c2 0x2e5226fc8790086 0x10c58a8d3d0b2a)) (q (w 0x2c5226fc4df115a 0x137c021846708ca 0x1e2432d87a88087 0x188c41f44df8086) (w 0x1d4658a88ad0c47 0x22b458a85c314c1 0x11b459c48158ea2 0x11b65ad8751162a))) (q (q (w 0x2c54021873708f1 0x17f42128565126a 0x10c40a846d08f2 0x1d441fe8b15115a) (w 0x15964f18afa88db 0x11b423483d11671 0xf444e7846c87a3 0x281c65043d190f2)) (q (w 0x70c0e3843e8ea3 0x20565a9843f8392 0x188e40a83d10c45 0x15a431c822f18c9) (w 0x20fc68688a5116e 0xf4449682af0b2a 0x173c52a843f16da 0x1f62157c46d0c46))))) (q (q (q (q (w 0x1eba1e8c7910cb2 0x10fe02187890cb2 0x133c2cd89e715f1 0xc7445484d91172) (w 0x1462157c2af08da 0x1c421a431d8326 0x18044f7843288db 0x18f4278840b0bfe)) (q (w 0x145422488a90086 0x2e3226cc2af162a 0x180c300875b0bc2 0xabc28c81611152) (w 0x2cd426c811b162a 0x188e06f89c489b3 0x2c7240ac5f71865 0x14b406b81cd0cf2))) (q (q (w 0x2d0403e82f905b6 0x27c59a82fd1166 0x10c3208ca90332 0xabc28c81610a2a) (w 0x1964301876b162a 0x18042fe8cd309b2 0x3b6c57b44d99152 0xf445c683d709b2)) (q (w 0x11242ff86010bfa 0x22a4157863d0a2a 0x195435643d1962a 0x58475e44d98d7e) (w 0x22b428c8641114e 0x3b8c278486d855e 0x1454224863d10da 0x1452436c2af115a)))) (q (q (q (w 0x21b403884d908ea 0xf4415788ad114e 0x1ad432d86ac89b3 0xb1c6258bf290db) (w 0x16fc2e186370c56 0x2af406b85f50b42 0x11a42378c97139e 0x229e035851510f2)) (q (w 0x16fc2fa88cb0a01 0x73468682ed02aa 0x180412b8da509f2 0xa045ad806b0c06) (w 0x1f406b807110da 0xabc26c88a710b6 0x13622dfc3d10c82 0x3fc6d2486d8c06))) (q (q (w 0x16fe42d85bf10da 0x13e21a1c5950685 0x13e626c85bf0c02 0x16fe521816d0f19) (w 0x375242dc85b10ba 0x80c08c81170052 0xa34192803d0c02 0x323242ec56f0c06)) (q (w 0x216c42e8b031ab2 0x5840c48a9d1bce 0x13641e882af09f2 0xf441578c7a89f3) (w 0xf4626c84f910f2 0x18aa26cc4490869 0x18dc16384f99906 0x3a7a42dc5f70a2a)))))) (q (q (q (q (q (w 0x137c02187ab18f6 0x10e15783d1087e 0x193a157c06f02b5 0x117c55e43d18086) (w 0x14d43008a710b2a 0x358c024443f8bfe 0x137e29c8dde88bf 0x1e2c26083250d99)) (q (w 0x10c00b85110752 0x2a24300893b05e2 0x6242248043162e 0xd6c22f846708c6) (w 0x18dc27c82c705e2 0x18aa00bc43f09be 0x1d1a21fc56f18da 0x2ff226fcd2517c6))) (q (q (w 0x1eac1a144f984ea 0x1e241c5864e8a73 0x10c00b86030ebe 0xccc2b6862a90bb) (w 0x1eac21f8d0f0686 0x9ec618443f8b2a 0x10fc2fb8d0f0ade 0x34943a3896709be)) (q (w 0x10fe2ff801710ba 0x85c3a38d1d0481 0x3a84316825b0eea 0x252429c87b1040a) (w 0x1e243af838b0bfa 0x5c30189670c86 0x20c200bc43f0bfe 0x81410b87471a3a)))) (q (q (q (w 0x58428c8e128717 0x180c1c58588887f 0x191c00b87af0f12 0x1ec431687750c86) (w 0x180c5ce438b8bfa 0x137e1a88b930c6e 0x1dd229cc16d151d 0x17f43d8862d09be)) (q (w 0x191c59f87ae89bf 0x18ac0fd80fa8adf 0x10fc2b787471826 0x18c41bb83711a1e) (w 0x5c02184df06b6 0x1ec431687750f12 0x3ee1c5859d0bfa 0x34721c5c60115ed))) (q (q (w 0x1d1c13382410c06 0x1dd407d8205042e 0x1e242fe87b10c5a 0x190c32380170f5e) (w 0x15da07dc5ff12ce 0x381c3c4424183f6 0x137e0b68d22887f 0x1bb22b7c20f1a7d)) (q (w 0x117c327457782ce 0x6541dc47478086 0x75c02a808e8f57 0x119c2e5405591c2) (w 0x17142a6825290bb 0x15344cd866090db 0x85c6cf8253171e 0x206e0b0881a914f))))) (q (q (q (q (w 0xc7c36981630e19 0x4bc48548a98dde 0x1b4c38681630dde 0x206c1b383b70632) (w 0xdac45448ad82c2 0x198414483b90776 0x58440d8e43115a 0x5cc38646458c8a)) (q (w 0x206e32286b30f6a 0x4c1b58733147d 0x109c3de865102a2 0x28343e0851b15f6) (w 0x5843dc84e309b6 0x5c43c585191036 0x191435981610e1a 0x59438644279036))) (q (q (w 0x191435984270dde 0x1b4c0b5870c884f 0x109e32286b3084e 0x74400983811385) (w 0xdc078885089b7 0x136e09784da8c8b 0x442399c31f147d 0x2d4059813b0046)) (q (w 0x207c3de413b8062 0x21461b98e049037 0x4a454c7b90a5d 0x26c0a248ad825e) (w 0x109c76f81108137 0x1ac3868013104a 0x206e0aa881a9167 0x7dc05a87490f82)))) (q (q (q (w 0x45c02f807f064a 0x109c3dc81030372 0x4c399878b0ec2 0xf445980d101aa) (w 0x10246a548b98316 0x7fc3e0881b016a 0x1d2408b832503ee 0x22e40418023004e)) (q (w 0x109c3dc88b301aa 0x1e2c01e818b0ec2 0x2eca40dc0130e66 0x73c08588b3958e) (w 0x1444224844b0f7a 0x62c41284270f72 0x10c0e088a90f6a 0x22b400987330f16))) (q (q (w 0x354273410b897a 0x100e0ff8403021e 0x80c086809b0b99 0x26e01e818b0806) (w 0x1ef404d83251cd5 0x1e9c085825b04ce 0x21401180250e92 0x1e2c01e88a90106)) (q (w 0x26e45680130e66 0x13c0dc80d11705 0x206c04d80130316 0x22a43da818b1bde) (w 0x4c399878b007a 0x13e386881b097a 0xacc0dc80d10289 0x264050810b0f4e))))))) (q (q (q (q (q (w 0x206c04d804f04b6 0x13e456803d0316 0x112405680631165 0x209421387b90a22) (w 0xf445487b50316 0x4c399878b0086 0x30da04cc25b009e 0x306c1ad88890bfa)) (q (w 0x10c00984271be2 0x464068809b8f16 0x9e40fb87490132 0x1ccc01e81c10316) (w 0x2ca04cc8ad0026 0x62c04c810b900a 0x1e2c01e88a90f6a 0x13c38680130e66))) (q (q (w 0x1ef40e7810a8133 0x22a43da818b0132 0x1ccc3c5803d0382 0x266027870d0026) (w 0xbc41d1835b028d 0x62c41284270232 0x1ccc3c58043007a 0x26425e88ad0026)) (q (w 0xf4c1fa802e8217 0x2ac02f80630372 0x62c08481f703e2 0x42606880d5007a) (w 0x2ac101806313a1 0x9e404d8748839f 0x45c0818029039e 0x1ee40aa87bd0212)))) (q (q (q (w 0x4c39981c10316 0x12f402788ad007a 0x42c06880d50132 0xf4c01584088137) (w 0x17c03181170372 0x2cc05681f703f6 0x42c06a80d10136 0x1ee40278099097a)) (q (w 0x51a01ec03d0316 0x136c009803d10a2 0x524330404f8316 0xf4428804f01a6) (w 0xf60c584db0026 0x2f42027c4550a1d 0x266106836904e2 0x198204dc02707d1))) (q (q (w 0x94a081c36706d2 0x14e2084c2551dd2 0x40c1db410b84ce 0x52677c83528207) (w 0x306a081c2890205 0x109c60d41cf9112 0x6dc1b28df08567 0x56203ac65700ea)) (q (w 0xbcc03a811d01c6 0xf437782b305ee 0x1edc3c5810b0da6 0x30ec213879b0e5a) (w 0x1c346bd86570ec2 0x40c1dd403d8e92 0x1ac6e08c7480eb 0xf403a807d0f4e))))) (q (q (q (q (w 0x1d24009870d1af6 0x38e0ce8074807b 0x73a081c7491af6 0x11940cc851d09c6) (w 0x1f408587a70da6 0x10c3c58d7b0e1a 0x4c01e87b50206 0xf63a48761084e)) (q (w 0x1d843c5826711a5 0x36f438641038e92 0x38c03a87b5032e 0xf43b080130206) (w 0x1d840e9803d13b2 0xf63a485a71876 0xdb471788b50d01 0x1acc6bd826918ea))) (q (q (w 0x1d242d38c3b0b5e 0xf43dd80130c0a 0x1f464887a681c7 0x2a404e842702ba) (w 0x65c17e807518ea 0x30ec00980e300ea 0x202203ac70d0e92 0x33415a40e385fa)) (q (w 0x109c2ff81ce8207 0x1eec3a480750f16 0x138474c403d807a 0x4761f3884e80eb) (w 0xf417882b30e91 0x19d40cb8e42836f 0xace60b8d64839f 0x73c3598d7b13ad)))) (q (q (w 0x1eec0e984b10b4e 0x1d2461d87610c0a 0x6dc3c5803d05e2 0x301408e41cf8026) (w 0x23e420a893d0c22 0x4c035807d0f4e 0x30ec213815d0e92 0x6dc3c5836d039e)) (q (w 0x319208ec2fd0026 0x474190831b0426 0xf40e78d650f72 0x4c0db878b06da) (w 0x23b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,117660227911766),(11,1121528812863488078),(12,15168258187),(30,7896035225946360258646),(33,1572993),(34,1049431081818857606),(35,3570137421548684402711922130141318),(36,12885426239),(37,132505111445677),(39,4722875442960026304529),(40,61662153550824910076674192),(42,510089633608674139846841860230),(46,114363102224523),(58,123708548259985),(61,16309199036),(72,113261375783055),(73,16241279009),(74,74962256289190918019350625),(76,106115422871725),(77,963883583378350223),(81,1089990417372373106),(83,63173310847861194681909393),(93,18943730260033700543557558457627852834),(94,516126),(103,74962329589740518540951614),(107,11677450286),(113,64684246648808370759524366),(115,1026944423991419033),(118,6899906538516784431238),(122,1117015860943790113),(123,842270998598443155),(125,9187451439489452302414),(126,132505043869835),(127,391843406298734606),(128,508960090381475872),(129,1089987120515678387),(131,599221316474133020535635976306),(132,8486322025807343861928),(133,38689795484593007452479513),(142,64684246747935396753752095),(143,123615100178952994481725446),(157,4381515510643743258064598974210183),(160,1089996469250498713),(164,56826413405845959263641622),(168,136352395354240),(169,1999053),(170,1085492868750647441),(171,62568515887658852229988495),(172,279240771163602966),(173,279240771163602958),(174,279240771163570190),(175,279240221072211982),(190,85771571175457),(191,85771571437601),(194,123155504037921),(196,123158188392481),(200,15101198369),(212,737845511161783546451987890214),(213,2028404386284037923462673126735878),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,7896026214344965144641),(220,92918531571846),(221,95117554827398),(222,99515601338502),(229,23757373539),(231,8966081490210335367254),(232,117660630597718),(234,10847144907794660253702),(242,1035927981531660455),(243,8855279413732316332144),(244,1035927981128999046),(261,16712081601),(264,12550529163),(269,74962330053654715366113437),(270,837765199746654346),(274,16711647413),(277,4169428084752130891790),(278,329431550845585310228097999588169331130447),(281,61661120465599488792330378),(282,1085495066498539680),(283,130302598029450),(288,1117024664621465777),(292,8855401009271242760281),(303,9150593984536695742522),(304,123708951240849),(305,16175087823),(309,123616834470152191827386402),(323,8892168412026620747834),(330,1080969475564880016),(331,6789194545579405934697),(334,1121521666641985696),(335,9150675057029187633305),(337,37178785752499914044407826),(339,516155),(343,2287607951916737445905),(345,8929070911222122463405),(346,1089971177462849682),(347,1089973376486105234),(349,553960348433203222),(350,2596448045215144054438988616368194),(364,8412728726289198088337),(367,16174817467),(368,4169401057656271274009),(369,1085473625686335657),(370,941318849084194848),(371,842273747041968275),(374,9187564045975227605137),(378,9150670553429560631465),(382,117659959230487),(389,8892357587952331227305),(391,4169428079254035374094),(392,16174776493),(393,55616380669045303128760456),(394,1085473625619234989),(395,132502694854686),(398,123709554925713),(404,1116998273120780440),(406,1116994424628682904),(407,1085464828317253678),(409,15839207605),(410,132503567720617),(413,132506251952273),(415,549472143847866410),(416,2596450520792732915868402887098400),(417,1121528813669073096),(418,549471593488007194),(430,1085497268072161425),(431,9150675057029187903641),(450,16175087789),(452,8892393616749014556841),(453,136905439740106),(456,265742617940377622),(457,106114483224721),(458,1040437628540108969),(463,1085494517279621265),(464,9187442424592274358358),(468,864790096045736000),(469,96768768565387),(470,869290946692645017),(482,122407429003676895716900930),(485,1085491218744606873),(488,105561304449086),(493,1085485721589465289),(502,1049465171377447046),(509,1085491767493902508),(512,1085473624679514269),(518,181424519471114),(527,4021809089018348453932),(529,67077793128495),(531,14362001441),(532,5030631862445675805811126671048840),(537,495439944778072134),(538,495439944778072078),(539,495439944778039310),(540,644075225155715142),(542,38690090848697359412887599),(543,9150512907648506642489),(555,1035951623716331725),(557,8265082711157211136016),(559,1572927),(560,1067478470241165512),(566,4058644027621966602257),(569,1121520016837656691),(574,1080987069898670224),(575,1008923428546789520),(578,23757471843),(592,8929093430318898413682),(594,38690090848697359345778705),(596,48384350765126),(597,48384350765078),(598,48384350666774),(599,47834259308566),(612,4538254852343782957082),(617,1417373),(618,1026940026482163865),(620,941312800562167822),(622,1117025763797401800),(623,4538191809097368854553),(626,8929156479064548163719),(633,16644530333),(635,123314123386407213708361757),(636,1085470876840091821),(637,436896997308817433),(638,508960090113040416),(639,436881601528569878),(640,391843957598109727),(641,74962293173694961364369615),(642,8892357570357997478059),(644,1121528812930728141),(645,869295894964732061),(646,576514084792107040),(647,576514084792041504),(648,576514084523606048),(649,68915893012529460567990440),(657,136355885244595),(658,436879402505281550),(659,132506319274158),(660,1859799),(661,70376462598203),(662,517946396499173398),(663,1026944420635943057),(664,463043377573797680209449050126),(665,1876170),(666,16175112400),(668,4722659247085215539225),(670,125359426314385),(681,128106460790951),(690,8892393618399490154656),(691,14362976371),(695,96218878451854),(698,1117024664621465800),(699,7600761162795520892959),(700,1080992019110232232),(701,1117020816129196200),(702,1117024664621293736),(710,1085468127255675049),(713,96768768483467),(729,1121528813669064864),(730,56524034381555443589898378),(735,8265006119715432816665),(736,1103488024195801248),(739,114363102478475),(746,355820107844632593),(752,391843406298734618),(758,14564319433),(765,1117027414004367540),(778,436884901741330463),(785,38991067771842581175148561),(786,134156257861819),(787,1022377595532795942),(788,131957033476281),(791,213863266926650),(799,1117016417210392776),(802,6752269527285920596103),(804,14430150863),(806,8855450582408893153424),(807,70376932360254),(814,117570471175457090184601610),(815,8486466158039661658246),(816,963869287847886934),(817,14942159955973048975366),(818,14315123789751604543522),(819,65288746528713412862705809),(820,14794739135668052885538),(821,217711557623866),(822,219910580879418),(823,13892796555),(825,11031603344631304355874),(826,869297544836251801),(827,80273610948638),(828,102816082608270),(829,4464634545523806445655),(830,3837386685927263756335),(832,8929070911221921120426),(833,1085491767695327406),(834,564557181948514960797456326795),(835,3252579),(838,33249260347934903160397866),(839,1089951383434608754),(840,1121529363223486666),(841,1080944184179867760),(842,702641815480746012),(843,1116972981198831736),(844,222109604134970),(845,508960089509019662),(846,15838961803),(850,391845605254864921),(851,132504104689847),(864,105563586494497),(866,9150666047630171045977),(881,3579024168757156331537),(882,436896997308620825),(895,396364600662482975),(896,133606769811486),(910,1040445326933483655),(912,8929196971874681757775),(914,837749804301860922),(916,864771402066083904),(917,927821796849270862),(919,1876156),(920,614073271218727776875710906400),(923,16175087821),(925,1026919683100868776),(926,6936818045462168944774),(928,106115221397649),(929,864793395318448192),(931,12885901422),(933,40212879281571180919325734689263722610),(934,1117025213773193430),(935,1035941176476033082),(936,1116998272919207993),(937,85772108693537),(939,1482931),(955,64684394222759312913334286),(981,1013416031648350365),(998,1035926881885814886),(1010,118211393175694),(1011,864786795631353905),(1012,508960089509019718),(1013,131956832059503),(1014,1026940026280878283),(1015,113813011112078),(1016,131956831797359),(1017,508932599234945041),(1018,4722659247634904252433),(1019,3800470679781707800623),(1020,9150621011627119288416),(1021,113813211979918),(1022,113813212225681),(1023,38688024552121536008626193),(1024,1085473625619144864),(1025,38690090632502035163119641),(1027,508963937799643153),(1028,292751570045681678),(1029,1080943081916342302),(1030,576527830096863294),(1031,544971292731129894),(1032,752161617890566242),(1033,1720527),(1034,16711622837),(1035,1026937277300465809),(1036,16308740243),(1038,134706483790026),(1039,4464621008333423632416),(1040,8855301932278463569979),(1041,1035941169831927838),(1042,102816552321087),(1043,1695771),(1044,945816400256688198),(1045,134702725243055),(1046,8929151952371149299727),(1047,1094477525801844870),(1048,34156212980577554080808998),(1049,4464621033075656671270),(1050,8412526041763293757582),(1051,129754184671371),(1052,2287643980713756401678),(1053,544999333096251417),(1054,16375980203),(1055,16175136976),(1056,125359426371738),(1057,16175087818),(1058,4722659249833994616863),(1059,136355684163789),(1060,103914385440826),(1061,1085491219751624864),(1062,102816283861146),(1065,4722659249834732945440),(1066,103914385440798),(1067,1085473625417785504),(1068,544997684567400496),(1069,1121528813467664565),(1070,1085497266461343889),(1071,869298643206905886),(1072,7637726759670443630735),(1073,86322065752122),(1074,1008886590141939808),(1075,123709487841433),(1076,1026944423991443609),(1077,12953428128),(1078,72846377854976078946623658),(1079,842269899086946439),(1080,1026944424327389391),(1081,8301989711202151415872),(1082,69520134529876093897367686),(1083,9187325328253854843050),(1084,229),(1085,119311240413393),(1086,1013429227398774944),(1087,9150675048232021196980),(1088,68915892994512862968119416),(1089,819735405792378934),(1090,869290946961080477),(1091,106114617548960),(1092,9150548936445525671993),(1093,9150593984536427307062),(1094,9150593972441799458873),(1095,67706967152371988312096814),(1096,869293696008462448),(1097,131955220668446),(1098,98967590600734),(1099,10336002195),(1100,1117027414004408500),(1101,1035945575999725768),(1102,106115422896282),(1103,102816149790886),(1104,129755929600175),(1105,1085473625686343855),(1106,133606502359210),(1107,596756922777421719937029103702),(1109,136355549806721),(1111,1117015865105063990),(1112,132504104575136),(1115,1974453),(1117,596758433897631598994103812230),(1118,1974389),(1119,1040432130981970062),(1120,126457662529566),(1121,85768417058849),(1122,8929061886975671803965),(1123,8892357563210836279438),(1124,123709555220633),(1126,127007485706375),(1127,102266863312926),(1128,38690090632502035968614432),(1129,463901001410535438),(1130,252231819058208793),(1131,1117019166458519654),(1132,842269899086766219),(1133,4058499894839288782862),(1134,1117024664419237999),(1135,9150670557827942449320),(1136,869295345141883022),(1137,1035930179346415643),(1138,846779546565255338),(1139,869297544702107818),(1141,391843957598208031),(1142,1080990366889271354),(1143,13557538989),(1144,1080987070167130256),(1145,1040445877024571527),(1146,6936552298993387241497),(1147,517946946456313882),(1148,13893066891),(1149,972895731307823254),(1150,1116998273120780461),(1151,1035929631336022183),(1152,508960090112655377),(1153,1026938926702100680),(1154,968387732895285383),(1155,65289669010057027776749704),(1156,7651246166),(1157,102816753819802),(1158,68311761788262374055395342),(1159,869295894494912657),(1160,9150404801458388541468),(1161,16711041110),(1162,136355750281302),(1163,8053997654),(1164,7651115062),(1165,4464503913093844484121),(1166,15168037003),(1167,74962330049162661013184601),(1168,3210089283434741751825),(1169,6530723898583773839392),(1170,6973445756352803045408),(1171,596758433233332586776451547168),(1172,1116998270905163831),(1173,115461406023859),(1174,16175014089),(1175,1085492868750647503),(1176,33249260347934903093248014),(1177,113257751429198),(1178,16242229475),(1179,15167873163),(1180,15167496235),(1182,13893157006),(1183,72846488503903778604712080),(1184,544965794837291033),(1185,15167774859),(1186,544971292731113504),(1187,68916704763853643288092819),(1188,16175087786),(1189,806210858115325990),(1190,4464404830053214715921),(1191,7121285486199667286183),(1192,958573),(1193,932356185352691847),(1194,102816149790862),(1195,38689795687284129957158959),(1196,14361845782),(1197,1999089),(1198,14430060743),(1199,864757652734271518),(1200,475423986523432632772171399199),(1201,4501523521823851372599),(1202,8744333213820420489264),(1203,2040035),(1204,1859767),(1205,8855446021077723635742),(1206,594278926635913260167079264398),(1207,118211057508499),(1208,846779546028187787),(1209,14094393491),(1210,1933493),(1211,103915594293390),(1212,96218677321870),(1213,1998957),(1214,16309199050),(1215,1103514963975757970),(1216,124806650757288),(1217,13893214378),(1218,1085481323139809415),(1220,6973445756352802979872),(1221,132506252411087),(1222,14094557338),(1223,16376144059),(1224,16711852220),(1225,136355684122836),(1226,6530723924975274524752),(1227,1080959577744744497),(1228,16644972755),(1230,475421568671978078040807538768),(1231,103915124400186),(1232,1026944974083186888),(1233,8412728726839155613899),(1234,15168258157),(1235,833200019615399958),(1236,9150620989088540393569),(1237,133605092835482),(1238,1040449725315760270),(1239,614090803521065507914061922360),(1240,4464621033075992485936),(1241,8855301946026721869968),(1242,74962293209726508034818248),(1243,1103507267595632840),(1244,134704738697353),(1245,1026944424662982860),(1246,7084401006900703273116),(1247,1013416031379914905),(1248,1121521666642092236),(1251,13960339654),(1252,106115020226720),(1253,2914864812663677116438),(1254,74960522106096258303393944),(1255,1085492869623087313),(1257,842273747645841542),(1258,9150675058121249792105),(1261,1094477526070542490),(1262,1017924576259162246),(1263,1080990369439408224),(1264,15101141152),(1265,15839469781),(1266,3210012709596625575950),(1268,698105774689484831),(1269,73146727214986083770294298),(1270,1679514),(1271,8486466157489234174016),(1272,553978492321464352),(1273,6715263390866586460175),(1274,6715398548333900587023),(1275,851278746333962378),(1276,3210012709596625584153),(1277,123708817023121),(1278,26296424238613296815775769),(1279,4464404833902378024992),(1280,8855450584058294812829),(1281,8929242063402266329202),(1282,1085497268139204777),(1283,1116992773347090489),(1284,265729972281491478),(1285,65288746528717261354746001),(1286,1026944424662892697),(1287,134702725243050),(1288,1085473625417687185),(1289,265729972281516054),(1290,4464621008332886638617),(1291,1080966173405634672),(1292,13960339595),(1293,8486430085806564032559),(1294,842273747377537171),(1295,316946805163296326203885215758),(1296,15168299213),(1297,508966138500882511),(1298,131956831633519),(1299,7933036814229268979851),(1300,4058720588815631785998),(1301,460557220002388177728395755551),(1302,2914864804417272725521),(1303,2914878315216154837009),(1304,4464621029226963197977),(1305,38690090632502035968426009),(1306,810742502202245148),(1307,1089984372004577358),(1308,125906967076897),(1309,136905372598473),(1310,477896845173195353846318374943),(1312,55616491349509745386070151),(1313,105563317608481),(1314,12215238719),(1315,9150404781668655431706),(1316,544997684231815238),(1317,1090003063702249584),(1318,1026944423991713945),(1319,4464621031976145264719),(1321,74962330121226302499750032),(1323,869291496716894365),(1324,114363102478471),(1325,4722911482202070376473),(1327,1013416031648391321),(1329,73148424815411904158269600),(1330,4058639521273291857951),(1331,16308994229),(1332,1013416030842986649),(1333,508950193568473105),(1334,68311761869355209122971728),(1335,247715023881977881),(1336,1035945575999725773),(1337,1720525),(1338,1085491768903205007),(1339,8855486620551492485288),(1340,123709018054801),(1341,132506319446221),(1342,4169428084752130891850),(1343,8412557571359201657000),(1344,16309387477),(1345,8486466158036507517062),(1346,102816284008602),(1347,106115422896285),(1348,136905372303390),(1350,534854175943384603354314457224),(1352,1089994267609227360),(1353,436897548205604886),(1354,3209999198797743497241),(1355,4722803380417381130272),(1356,2914864804417272758289),(1357,3578947591070816616470),(1358,123158188490785),(1359,123708816728209),(1360,72543445221096600969805856),(1361,16308715667),(1362,3210026236888182112281),(1363,15839273147),(1364,3210012722241076453390),(1365,1654811),(1366,8412728721890614706329),(1367,16174981331),(1368,517946396431925270),(1369,4722875449008145956943),(1370,8744333213820420685904),(1371,396364601467592729),(1372,513457638600810519),(1373,544983389170819097),(1374,1121526064889823432),(1375,8744333213820017836111),(1376,8744553898448700424272),(1377,14295728282),(1378,680011),(1379,1121521666105114777),(1380,792729753094414482),(1381,38690090848697359949897753),(1382,15839142061),(1383,8295777898883607280199393268129810),(1384,136355684122841),(1385,1040445325188653191),(1386,1085473625686122641),(1387,133604220297363),(1388,132506990485680),(1389,1085495067505336465),(1390,133606502359242),(1391,927843786075037774),(1392,38689795484596856615600145),(1393,106115422896298),(1394,7084207325725359611937),(1395,1532043),(1396,106115422830746),(1397,1103448436743397464),(1398,12953542773),(1399,134706483789994),(1400,103366643826845),(1401,1089975025887764626),(1402,8929066404872709161106),(1403,133055269994698),(1404,16242098381),(1406,1089988771796566162),(1407,106115422855322),(1408,1085492869623111840),(1410,1261643),(1411,133053390217246),(1412,8928737589865658687513),(1413,15839273117),(1414,1851597),(1415,1532077),(1416,16376094901),(1417,16711639221),(1420,53199119357155448965939336),(1421,134156593365165),(1423,1089990421198266570),(1424,9187505493132019622048),(1425,433330398336668531378723717152),(1426,16376144045),(1427,9187564042676491460815),(1428,14564368591),(1429,133055269953741),(1430,16443416783),(1431,569517707961641409315949715604),(1432,60453412252694212653424774),(1433,119309226336310),(1436,132506453745868),(1437,1085497268072095913),(1438,1094477525197996179),(1441,123615100291544634567647238),(1442,102816485294234),(1443,932345188155047969),(1444,12550750365),(1445,614076596982460081380659560600),(1446,1040428282691068039),(1447,819754099772031030),(1448,927841586246377526),(1449,1117025764669948121),(1450,15839223965),(1451,1654931),(1452,1089977221353717857),(1454,103366643802266),(1455,55011880568462231627620377),(1456,932356186829086859),(1457,8486322025257252274310),(1458,569508639837150428363871354927),(1459,896312544523829383),(1460,1085463728604979342),(1461,14564368538),(1463,1094478076094881962),(1464,123708950970513),(1465,1008906376451637281),(1466,869291496448458905),(1467,869287647553724561),(1468,819708462119526429),(1469,106115020095641),(1470,106115020071065),(1471,941312800562167878),(1472,819708462119526425),(1474,869295345544462493),(1475,1008919579114192929),(1476,932341341543014539),(1477,932341891634348177),(1479,1040428282691272873),(1480,8929151952371149840465),(1481,103366643761299),(1483,869296444452053046),(1484,136355885244596),(1485,4169243410226689130510),(1486,1103514961828012178),(1487,599235518769451343822939488281),(1488,8265082710607321956496),(1489,1035933474257379361),(1490,133604488110110),(1491,98416425255046),(1492,752135226322731030),(1493,788210208669253766),(1494,38690090632493787752112145),(1495,837748703783444496),(1496,4722659249284238778385),(1498,15168299178),(1499,8855274904080005603375),(1500,4169459592354651783182),(1502,1117025214175510701),(1503,8486511180284925698087),(1504,1094500067468443802),(1505,6973707030560253272199),(1506,396364601467789343),(1507,15168282794),(1508,62266542547501257544957978),(1509,79170139185167),(1510,113259361722383),(1511,4722875446807444717585),(1512,846779546095444138),(1513,247725470450499606),(1514,4464548950739855573017),(1515,34156212980569307139530766),(1516,1117025214175502509),(1517,106114214731921),(1518,3210012722242284470297),(1519,927843788289327131),(1520,1080966175620202523),(1521,132506319184045),(1522,7600923311624432263215),(1523,927847080649941007),(1524,8929021365024385925136),(1525,1089970077414260850),(1526,8412584591307564245127),(1527,68915892971992665942253714),(1528,837768498281513018),(1529,8412526042313250930856),(1530,846779546699489450),(1531,824254950485975175),(1532,12617982133),(1533,8375664084311025746090),(1535,102816753836205),(1536,12483739711),(1537,842269348727021703),(1538,111063292403859),(1539,102816619511955),(1540,842269899086971035),(1541,842270998665748650),(1542,788222853254332551),(1543,7084234306634415071249),(1544,102816753819818),(1545,101716571013289),(1546,8929066404873380405418),(1548,96218878623886),(1549,508942495779250208),(1550,15168135341),(1551,15168037037),(1552,842269349196808334),(1554,1080977169931051089),(1555,6973693518111768363158),(1556,4058576456583313965070),(1557,594269251760900024081905549337),(1559,96768768712870),(1560,16175136944),(1562,8301958174457740894356),(1564,73146948904731627220058258),(1565,963870387493060671),(1566,136905507045564),(1567,102816485359770),(1568,7600878270131204579382),(1569,435806883542358030672054009992),(1570,8929061900173704495227),(1571,869297544567840928),(1572,102816485359786),(1574,355810211233259542),(1575,124258371461295),(1576,123708816752781),(1577,1121502421899878560),(1578,846779546028318867),(1579,842269348726972551),(1580,792729753027223687),(1581,842274846956445865),(1582,788223404620783751),(1583,1026944424327389329),(1584,265742616665235481),(1585,1085466478122491934),(1586,1026919682631098536),(1587,13557276811),(1588,1286283),(1589,4722875446807511826479),(1591,463919145969926223),(1592,1085466478122246174),(1593,65289410570967669760229521),(1594,106115422945456),(1595,553996086386753568),(1596,914332989407846546),(1598,8855504605810728960144),(1599,1085492869623120084),(1600,16376537276),(1602,463918595744325646),(1603,131956832092271),(1604,1121528813870096557),(1605,14094393501),(1606,16376045725),(1607,7121285486748886106257),(1608,13960339598),(1609,869298643475431454),(1610,123708951093393),(1612,1121502422705234089),(1613,83568655515672),(1614,1121502422503882782),(1615,1117015867252736089),(1617,869295344739156113),(1618,510089328794377766164209418278),(1619,36574175502955780592230438),(1620,1080981022584717456),(1621,8929233021562488823895),(1622,106115221545133),(1623,134151224402075),(1624,15101263953),(1625,1080949679992348697),(1626,15503081502),(1627,7651246110),(1628,128104850071694),(1629,38689795687284129957158929),(1630,9150454359204419666040),(1631,3800466176732373311510),(1632,963875885588070463),(1633,8892199938323725557814),(1634,8855364996965891448886),(1635,4169432588351288246319),(1636,8412728726839155613856),(1637,8412728725739174199456),(1638,932341341542989959),(1639,927841582420713487),(1640,544988887132012576),(1642,596758433233301061579059953696),(1643,102265051635847),(1644,1695898),(1645,74960522106096258035064984),(1646,106115154485424),(1647,68915892985501815422681256),(1648,8855306450726129352848),(1649,1035930177131929702),(1650,4464634536726706528281),(1651,1008919573678522415),(1652,1049399193229869094),(1653,1089997566144110694),(1654,16175112368),(1655,616567892894588976283856076968),(1656,8929070908473007734847),(1658,842273747377438855),(1659,8265069165717538734161),(1660,7121271967153038532638),(1661,292759816382890001),(1662,8412584591307564245134),(1663,1116994970424639603),(1664,1116991675178483832),(1665,103366643810479),(1666,1035945575932084363),(1667,15839084683),(1668,1085491769037635761),(1669,13557522589),(1670,16174940336),(1671,927840490828922958),(1672,788223404419457159),(1673,3800421135787424604191),(1674,1094478076094898346),(1675,16242204855),(1676,792729753094529159),(1677,842264949942206598),(1678,8486430115490425069607),(1679,549472143847800858),(1680,846779546565165203),(1682,126457662529583),(1683,98967590600843),(1684,4722659249834464370713),(1685,963853886832238615),(1686,1008905284121591904),(1687,963872585039691799),(1688,963870386016215063),(1689,1008885483583037465),(1690,1117025760978100344),(1691,106115221594272),(1692,116004383023174),(1693,9150620988537844391975),(1696,1094476967924981783),(1697,4169459600052776476686),(1698,54408192786748712834834463),(1699,10335936651),(1700,16712097980),(1702,6530917578106762289190),(1703,33249260460538089728892942),(1704,36573806464468972835561497),(1706,15053056634984634048550),(1709,8265069139324829949967),(1710,355810761995763743),(1711,72542264228618128427761696),(1712,544999333096521784),(1714,8929070911222122463402),(1715,1085494517279613073),(1716,1035911484024561697),(1717,869298093920878737),(1718,34155954712645875041427470),(1719,9150688561780017922200),(1720,869298093786661009),(1721,2914864813214439653390),(1722,16711688373),(1723,72541157532047450380173342),(1724,7121294487350735470616),(1727,12550791325),(1728,846779546430816403),(1729,824254950418817166),(1730,114363102257297),(1731,58035154348193384763744282),(1732,932341891634380939),(1733,1695891),(1734,914292853273387022),(1735,932345739992227975),(1736,13960339591),(1737,40379641283045987030056183532391727136),(1738,132506252337287),(1739,5030567478077582751586912049791008),(1740,4722659249284775673885),(1741,4243142982560129671199),(1742,1085497267669303441),(1743,8892294512816187367510),(1744,70376932360251),(1745,117660361556054),(1747,132505044361386),(1748,15839371434),(1749,16174915754),(1750,130301792485392),(1751,8929093430319905046642),(1752,1067478468093370536),(1753,557129238669591904271804588063),(1754,115462278193299),(1755,16711647417),(1756,72542264296171569928200206),(1757,62266764079580672197779488),(1759,1026944423790387353),(1761,4169256928722756698144),(1762,4501523500931586908202),(1763,1085495067438227601),(1764,8966081495708430155833),(1765,1026944424595849423),(1766,131955220668463),(1767,4722875449006535335984),(1768,132506654736553),(1769,1974460),(1771,132503567728809),(1772,4538408002222662737952),(1773,75264524610566624271114336),(1774,72542264296171569928200218),(1776,132506654679185),(1777,7600743148397011410975),(1778,1035952173472145547),(1779,16174653597),(1780,8855274888140710928435),(1781,4543737650481146651058823999266847),(1782,15369453742),(1784,4722875425365692899360),(1785,779210707002671249),(1786,6493974569610130817039),(1787,55617266144289887205113992),(1788,815239504021635225),(1789,614087779435331775747003375647),(1790,8264983604474263158880),(1793,4464580493531110973495),(1795,9150512902143969075257),(1796,8412584595156056244392),(1797,1117025762723463348),(1798,4722659249833994739744),(1799,4169428061659701846030),(1800,1080962878159519856),(1802,9187564030578843320350),(1803,864793391291850816),(1805,1026919682966642856),(1806,6862891410292029530143),(1807,3210012722242284470303),(1808,16174817453),(1809,36573806509518714615291935),(1810,4464575989931483717654),(1811,124807523311784),(1812,124258707005615),(1813,869298093987930257),(1814,23878572599384038466363409),(1815,1080963428250927248),(1816,1085473625417654417),(1817,927843781712404495),(1818,1035945575932190859),(1819,106115154485408),(1820,914292852065034257),(1821,133056813514957),(1822,123155772473377),(1824,111611772813446),(1825,869297544030847121),(1826,8264573738418553749530),(1827,132504104665261),(1828,6530642833789474390030),(1829,83569393803297),(1830,14429937811),(1831,1089973374069727248),(1832,85772108308513),(1833,132506654875817),(1834,1089988770051088470),(1835,26297051441430848226975769),(1836,1720459),(1837,9150422813660022513722),(1838,837753101829955608),(1839,8929251076100085965009),(1840,810742502202146832),(1841,8486367031562886520896),(1842,1089973374606598168),(1843,1121502421430018193),(1844,1085473625350676640),(1847,106114483200145),(1849,1017927327722881162),(1850,1085492869622661273),(1851,131953677680751),(1852,8929151952371149709393),(1853,1035941176878686272),(1854,12281905238),(1855,833229156942012438),(1856,1080949682677350433),(1858,1540269),(1859,1581229),(1860,1035951073422860384),(1861,1089982169760186482),(1862,8264843959342521901081),(1863,797203662082244711),(1864,8707800065326412341423),(1865,16309215434),(1867,125359426838743),(1869,129757540212891),(1870,927847086018904097),(1872,16174882992),(1873,1080977166776803358),(1875,1117024662808698958),(1876,1117015866715676750),(1877,9150593965844059193473),(1878,136355549028382),(1879,1117024664419311718),(1880,9150233649832362909775),(1881,2287643980713756409881),(1882,7600761203478323535903),(1883,8486322008206566809616),(1884,62264992867878327208501290),(1885,75263602025646816876462216),(1886,698092029250625550),(1887,463042471469809844390505938976),(1888,2914878331708829286417),(1889,8855473083357954695207),(1892,23878572581377886361215001),(1893,1094480824873902252),(1895,4759651801778912182297),(1896,396364600662482969),(1897,109407313256470),(1898,2287661995112265916430),(1899,463901001544753174),(1900,116004315774998),(1902,463918595878543382),(1904,8560262142083443318919),(1905,914291202865094670),(1906,945816400256688142),(1907,8486340029209193005143),(1909,75264044855604722401665196),(1910,2287607951916737413137),(1911,75264561364439886183399599),(1912,73148867559786021519491186),(1913,38689795484595755224915985),(1914,599206504549843646964813783062),(1915,2914864803867114258449),(1916,698092029250625558),(1917,644048833722179606),(1918,644050482989621270),(1919,73146432067095200283426848),(1920,5940428088225068187696),(1921,599225242899971096030614863889),(1922,73147612658715919842476064),(1923,4543735173391551892811294102880392),(1925,941322697374892064),(1926,576527830096527407),(1927,576527827814826031),(1929,8929093428119875035250),(1931,73147133322625620112515186)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c08e82b30ce9 0x6dc3c5836d007a 0x30f46b2403d8026 0x1c3208ec2270462) (w 0x85c75f403d807a 0x22820e7c427036f 0x1622113c59b0826 0x7bc1d042b392ce)) (q (w 0x4c10b867904aa 0x10d465887b486d3 0x102c1b4806b0d36 0xacc2ce89670b1e) (w 0x169410b8227158e 0x1b4c444803d0f72 0x4c3c5876105f2 0x85c4b38bb486d3))) (q (q (w 0xda43d38013007a 0x17d443843699112 0x33321d0c5150c6e 0xda40e7440383c6) (w 0xf40218cc10f16 0x26476541cf8026 0x4c0e7803d06d3 0xd443ab86808813)) (q (w 0x85c204836d0963 0xf6009803d039e 0x73e1b88a0f0c69 0x4c204c2171291) (w 0x1e2a26dc03d0f7a 0x109c12d827f128a 0x138601e87bd0ec2 0x1f0228ec18f1ce9)))) (q (q (q (w 0xb0460544e189c2 0x229c2ff84e117a2 0x85c01e87bd126a 0x1e2a26dc01309b6) (w 0xd6c12d8043074a 0x19843408dd11676 0x30ec21381cf182a 0x1654009893509b6)) (q (w 0x368a270c03d0f7a 0x26246e94635807a 0x96c3c58043084e 0x19841b886348da7) (w 0x1b4c6e846358026 0x1ef426d8c3b0c6a 0x13841098935007a 0x4c2ca8aa70026))) (q (q (w 0x3582270c03d0f7a 0xbec4ff46d385fe 0x1cb64a686b28ddf 0x1cce1bb812f1585) (w 0x175435982ed1b2d 0xb7c31c878b06b6 0x30ec3dc84270026 0xf43de85950e92)) (q (w 0x161c20a87a7040a 0xf43de89490b2a 0x18d2176c4e109b6 0x343441f821303f6) (w 0x138401e87bd1292 0x2522176c2ed0026 0xcca26dcd0d1a9a 0x375c1da44e18b2a))))) (q (q (q (q (w 0x1ef4145801306da 0x237a2eac661007a 0x6fc2d082850c0a 0xf43de820b05da) (w 0x17cc2ca86248f6f 0xf43de87b70baa 0x340a2eac01305da 0xbb464085f31b3e)) (q (w 0x1ede01e87bd0026 0x10c17684271b25 0xd6c2ea878b1982 0x109c49247b78f6e) (w 0x249c0aa872c900b 0x1732396c7b9084e 0xe9c359825b02aa 0x167c1e98571129a))) (q (q (w 0x17c43e088890e5a 0x1ee43b084270bde 0x10c176803d0f7a 0x1d242ea878b1982) (w 0x201431b45718f6e 0x17540218cc10f16 0xbb433085711b92 0x70431a45718baa)) (q (w 0x222439645718ae2 0x30f42f887490f82 0xdd42d08b1b09f2 0xf43de87610ae2) (w 0x3304021801305da 0x193a009c5d50f16 0x16ac346403d8b56 0x13e623a8ada85db)))) (q (q (q (w 0x1dbc3288dd30ed5 0x167e0388ee48ae3 0x1aa44ad849b0e06 0x11d423483d30ebe) (w 0x343475083890892 0x2d3c3b587670b2a 0x15c41bd837f1986 0x10c45786510ed6)) (q (w 0x1b9a2b8c76f0c7a 0x1c0c2eac6a91c5a 0x18d60b0819d032a 0x198615388250eb1) (w 0xee41db81f71c35 0xeec0b0815a8d1b 0xac49e46b3854e 0x171465c857c8e5b))) (q (q (w 0x14422e2c5ff0ab6 0x153c1f647498086 0xf461ce83d087db 0x264a2a7c5a90c9d) (w 0x2dac1e947618b2a 0x103e3e7811b081e 0x103c76784b50f79 0x110c222851507ee)) (q (w 0x1aec36d80710f5e 0x146c0b0819d0336 0x1ac02184490e2e 0x1f1c224851a87ef) (w 0x18fe266863e881f 0x1c5a3dbc35b1a3d 0x19041fb816102b6 0x13bc291835287ef)))))) (q (q (q (q (q (w 0x2f84291c36d131e 0x103c0ca83f70236 0x13ba1fbc7c70086 0x1a4a207c4ed18f2) (w 0x1cf45c987b98266 0x8540f3480583be 0x79e0ef873d100a 0x79c1b883751c21)) (q (w 0xbac1ac41d783ae 0x9640298d4683cf 0x3842175c21503ae 0xb1c1298c13045e) (w 0x180c0a8845e8e7b 0x2fd417748058c82 0x209630181509037 0x1c5c3d787eb1a9d))) (q (q (w 0x163c035808b0816 0x24d43ec8679042e 0x21460b883a4909f 0x1834307884f0f79) (w 0xab434981d70c12 0x1cf440d42eb85d6 0x85c0eb82eb05de 0x2fdc029869283af)) (q (w 0x1ee2175c1d704b2 0xb9c1ac82eb03be 0x5c442242eb83ae 0x1aec02187930e2e) (w 0x16d403f825b17de 0xa94174825904a6 0xb9c3e7835b05d6 0x14c2da42e783ae)))) (q (q (q (w 0xd441aa82e904b2 0x75e10b81d705ce 0xb9e3c282fb0ee1 0xba63cb81670df5) (w 0x1db438c809301fd 0x79e60481e685d7 0x2e3a2dac6471d65 0x130c768473d84f6)) (q (w 0x27246238e2e8f73 0x18942c08ae29037 0x5a312c5d90bca 0x1bc707484f9672) (w 0xf601e87da9113 0x1f8a450c60b0f7d 0x2282453c2fb0bfe 0x8642c748a981d2))) (q (q (w 0x24d429348ad8832 0x229e45383a29167 0x256a45acc610db9 0x90a45cc92f165a) (w 0xcdc42948cb8c86 0x232e31d807d1196 0x6e2474c3990179 0x105450c802716ae)) (q (w 0x10d2492c9c71922 0x25942c349278c86 0x24ee13388ca925f 0x24ea4a6c4150031) (w 0x3fc3df493b854e 0x29bc3b64987891e 0xa141458bea9313 0x4f41648e0a9337))))) (q (q (q (q (w 0xe430081170222 0x129c55c49c381e6 0x271404982ba938b 0x121c1e989c30dba) (w 0x28c08d859b0fa6 0x1f4c4f683d2938b 0x1b746558ab693a3 0x256c20a8a0093af)) (q (w 0x1af24ecc49b09e2 0x24ec3aa8c5d1976 0xe0c3c18795188a 0x134c2c885830702) (w 0x18ec31986370e66 0x256c3ef80930c86 0x13f2399c4150f62 0x112c399493b897e))) (q (q (w 0x256c20a87df0f62 0x13c4245868f0936 0x106c05189d90f92 0x13bc38c89d109e2) (w 0x1efc07482ba93a3 0x182c49a858e93b3 0x279e2768b5712fe 0x276630689d90ed9)) (q (w 0x4e44e2858f126a 0x24c2c589e70c6e 0x1a3c278811b0e32 0x27624e2c4ed16ae) (w 0x1b724ecc11b0126 0x191c308864513f2 0xdc75d49e78f7e 0x180c3b68d290dba)))) (q (q (q (w 0x4e46d8879513ce 0x18cc1ad83810706 0x24c3e9863b0c6e 0x12744e2811b0146) (w 0x13b44bf89d90926 0x13c45ab87190d1e 0x2186430844693b3 0x16da4f3c0390229)) (q (w 0x275443087b10e42 0x16442ca87df0c02 0x24d4501858707c2 0x13c405186430c76) (w 0x27642698b570d1e 0x21864ec860b138a 0x3cc25d83e10459 0x182c48c85b50dba))) (q (q (w 0x24c08d84eb0e32 0x16da116c4a70146 0x16443ef872113aa 0x182c30089930ec2) (w 0x1ec405186430c76 0x8b42778487082a 0x218420a87b10826 0x16d624784ee845b)) (q (w 0x8b434789c58252 0x276648f8510845b 0xc744eb818b18e5 0x1af4038892693af) (w 0x1efc3d880a313ae 0x124c06080c70906 0x1c6427789d10792 0x21842058415045a))))))) (q (q (q (q (q (q (w 0x1f7c51d8760924f 0x249c3b0c4490e42 0x1ec405189d10792 0x1d82493c861082a) (w 0xf5c41447618792 0x190c2ff87db1053 0x274448f8a9693a3 0x11b435e831d0f92)) (q (w 0x24c321863b0ec2 0x10543d8840b0146 0x303462247618f7e 0x1f42fc86bd0eaa) (w 0x3b94399846d00d6 0x10543d8840b0c86 0x104c3e983d309a6 0x39e41468c448e67))) (q (q (w 0x1f7c3e488b71a1a 0x1ccc22487210a2a 0x1c64347876109a6 0x8b4493812909d6) (w 0x28c43084150f62 0x22dc1438d0c8147 0x29e4548844b0f02 0x2ce428a422d8892)) (q (w 0x11342278a910f02 0x11243be822d1c9e 0x1c862948af6845b 0x1cce1e68413161a) (w 0x2cb4492899f0c6d 0xf4c224822d0eea 0x2aa116c77d0e66 0x21401984e504f2)))) (q (q (q (w 0x267c52c85190902 0x18dc4318139027e 0x2cb459484f112b6 0x1df439983d3082a) (w 0x39545528b068ec3 0x21044dd8e650236 0x21240c98a010a7a 0x256c31b84771952)) (q (w 0x1df439983d30c8e 0x37d477248618ec2 0x11dc23c82870066 0x190c09c813f0a32) (w 0x127c3b08775045a 0x218424d84ef10c6 0x7043be873307a6 0x27465008476924f))) (q (q (w 0x17e46e989271889 0x134c430849f13a2 0x1d843be873307a6 0x34340fd883e90c3) (w 0x399472d8ce4924f 0x34d409c811913af 0x126c2fa84a309de 0x7e40fb88490bd6)) (q (w 0x259431949ff933e 0x18ec28a8a9113fe 0x96c49387810c86 0x25944f149ff933e) (w 0x190c31d825b13fe 0x25964cf89270f02 0x2b240ba84c901ad 0x2c1c28d85831522))))) (q (q (q (q (w 0x46c094813909da 0x191c4f18b6b0932 0x259442487610eea 0x1ccc1e9822d10c2) (w 0x1b8c72749ff8efa 0x35c0ec82570106 0x218c58381750992 0x132642486470236)) (q (w 0x3174500c95701ad 0x122c2c182330e4a 0x132427784f1093a 0x190c323863b0b22) (w 0x267c49387811092 0x393a264c0a30c5a 0x3b94535806b0162 0x13b409f840b160e))) (q (q (w 0x1324319849b09de 0x1e043b087750c86 0x8b44b2899f124e 0x2a443be873307a6) (w 0x18b443089ff0a2a 0x346406b40b18146 0x18cc39285831be2 0x13bc278849b0916)) (q (w 0x259405881610272 0x21244cf89270f02 0xf4c323863b06b6 0x2184116877d0e66) (w 0x3b92058c0a30c5a 0x191c56480d71c66 0x160c4ca87750c86 0x165409484ed0f02)))) (q (q (q (w 0x18e4561849b0b22 0x8b43b080b10c6e 0x190c31d873307a6 0x2c6051862d0efa) (w 0x4643ac8d291cc9 0x264c310861f0c06 0x4e401d8b070c66 0xf2431d8863027a)) (q (w 0x267c424835b0162 0x1d6201dc0a30c5a 0x45209fcd831a52 0x180424980c70182) (w 0xf1c0208ac7064a 0x180c3ac40c18792 0x264c0608e6509be 0x2c41e4862d0efa))) (q (q (w 0x13bc4cf884906b6 0x2c1c051862d0076 0x19c0c589d68077 0x19e69a814b028e) (w 0x18e20a5c9d71a69 0x36c189403b8076 0x191c3718a9b1c9e 0x10541fe8a58845b)) (q (w 0x8b406d877513ce 0x218c01c86471536 0x2c1c0ba80670236 0x63c4f04067878e) (w 0x19c5be8770845b 0x18b4269822d1522 0xec31885eb0146 0xf242fd82d10596)))))) (q (q (q (q (q (w 0x10543f740678162 0x544369875885a3 0x18ec72d814b0ee2 0x34d42f580a30c5a) (w 0x200a0a5c0671cca 0x654727877104de 0x2a444f0819302c2 0x34d40338e650296)) (q (w 0x1e0405886470c76 0xec051862d0b2a 0x2c1c6d9875880cf 0x27041d086030eea) (w 0x52e1e3877d13c2 0x1b941eb85ff0efd 0x2a4473286011caa 0x2c431880670296))) (q (q (w 0xc4e051862d0076 0xc961e484150715 0x19c19283130ee9 0x2c1c051862d0162) (w 0x1dfc4148e548627 0xc4c06085ff0c02 0x2a4419287750896 0x19c2fb8c450296)) (q (w 0x134c3be86430c62 0xec2ca87810162 0x18dc033c0a30c5a 0xf1c26a89c28297) (w 0x178472a43138792 0x4e432287590626 0x1df408d8863027a 0x8b45488175133e)))) (q (q (q (w 0x11f477043139092 0x94c0178c5d0482 0x76407983e10c16 0x12f448f848f0e4a) (w 0x1dd46f880d71bb2 0x13c406084150b06 0x2a440ba831309de 0x21244cf8041045a)) (q (w 0x191c31d814b06b6 0x16543c080b10efa 0x106051862d0076 0x18ec3008a331a69) (w 0x2c6732816d0c8e 0x52e0b6863b1089 0x57431d806b027d 0x393c0a5826701ae))) (q (q (w 0x5b40588d2f1de6 0x18ec1ad8849133e 0xec2ca87810c8e 0x10473280a30c5a) (w 0xee58380670c6e 0x10631d807d143d 0x85c12a81ef0cf1 0x28e4a5876c80cf)) (q (w 0x2352058c8a90fb5 0x3af4298413f85f2 0x52e13386430c8e 0x8b631d85d114b5) (w 0x3bca053c0a9014d 0x572120c65902e2 0x9d439d43138736 0xa942c68253064b))))) (q (q (q (q (w 0x1c5c32b870e8717 0xff63f8864e8743 0x1c543e2816f0db1 0x1b542df870e8993) (w 0x64c14e44df9486 0x2c8428c429d953e 0x187e1c680488a63 0x1f1a310c0430c9e)) (q (w 0x2f943d742498492 0x1d8603e87148da7 0x1f1a3beca390f85 0x6823e1cc2519ee) (w 0x85c2c441a189e6 0x200e1058ea889e7 0xeea422c15d0dc1 0x21860ce884984fa))) (q (q (w 0x15a45c785810ab5 0x57a4a5cb3b03b6 0x22fc541496591d2 0x1d5c571499f80b2) (w 0x2e4c5e88bef1387 0x117c1b6821715c6 0x1d641cd873f0ece 0x209405e8399054e)) (q (w 0x193c05ec64108be 0x111c210844493af 0x38443288d008843 0x328c71b839313ff) (w 0x180c507c8ab033a 0x2e1410d4a1f904a 0x2a5438d4a33832a 0x1bec52686df02ee)))) (q (q (q (w 0x1e143eb86bf1cfa 0x22ac3048a330ca2 0x22ac5268aa09473 0x293436d81770f9e) (w 0x28e43e786bb0dee 0x22ac30786091466 0x180c50f88251d4e 0x22c471b8eaa82ef)) (q (w 0x149a3e7c20b1cd2 0x287e0bb88b192d2 0x18da519c4630a35 0x209251cc60f1ade) (w 0x152401c1771006 0x33745f988e11786 0x33b44518861195a 0x200c0bb8a1f04fe))) (q (q (w 0xc347438bf29007 0x9fc6768803060e 0x2fca401c177143e 0x33b4183830d1c42) (w 0x32b466f430784fe 0xc1e13f830719da 0x2384304893514e9 0x200c13f860d060e)) (q (w 0x20920bbc177143e 0xc3630183079156 0x2b8c4a7824b0cf1 0x31d413b8a7f1a02) (w 0x75c32880990fae 0x1f5c04c888102a2 0x75c30181510ca2 0x1824529480382ee)))))))) (q (q (q (q (q (q (q (w 0x200c5078ce1104b 0x5dc186815106da 0x1a9c0bb430d8c06 0x12fc2884177861a) (w 0x1a9e60d80d6861b 0x1eca401cde30e15 0xabc35e4881942a 0x287e1a58c08929f)) (q (w 0x32124a3c48f128d 0x71460a4a3b8892 0x290e4dd8c7e947f 0x1082528c1330d1d) (w 0x52a210c08b07ca 0x4c4528414b80fa 0x290e2438a4294a3 0x34e252ac48709dd))) (q (q (w 0x18ec4684a5b87ae 0x397c5314a5d8c8e 0x127e28c851b093e 0x36c2530c6471531) (w 0x12fc6b04a638a6e 0xa2418f83b294d7 0x29e61bb8af094eb 0x1bac38381650d59)) (q (w 0x2d640214a8382fa 0x5e10580169517 0x16fa547c20b0085 0x283c02145bf820a) (w 0x29d60cb8a74941f 0xbb254ac6591be1 0x195c02742ed872e 0xe3e1c78aa4809f)))) (q (q (q (w 0x3b52532c5ad14c9 0x16946a14aa1854e 0x1f3e3e78042954b 0x26a2419c5a31065) (w 0xe3441849a98ca6 0x20c63018876871b 0x90a29ac5351369 0x118c28148778736)) (q (w 0x24c62d589308a07 0xbd2185c1c30615 0xe6c77642f5879e 0x4ee0c5813a8737) (w 0x42a1e7c2a71195 0x82c427410b8cb2 0x476117811c8cb3 0x267a060c1c30181))) (q (q (w 0x194430d484f80a6 0x10f6328843c9197 0x272a30fc61f1949 0xf244e8499f8732) (w 0xd0632d8340936b 0x86a023c1bf008d 0x16a405d421b832a 0x195632a864e8177)) (q (w 0x196e1ce80430749 0xe324d4c6131351 0x1944406438d8b4e 0x24c61cb89309397) (w 0x213a4e8c171145d 0x169c30f484f8006 0x18fe267863e8c3f 0x11a4dac3cd1369))))) (q (q (q (q (w 0x9dc02a404784e6 0xc7c18c800680ab 0x2ade03e80d6945f 0x13b20dcc1310371) (w 0x17843b74ab98b06 0x291e5358a4695b7 0x2bc61ba83711301 0x1d8a4afc95f0e05)) (q (w 0x21da57dc76b09fa 0x1a3243bc26500de 0x110a346cb7d031a 0x1462221c7ef08c2) (w 0x4843594461832a 0x238404f847e8d67 0x22c468686090bf6 0xdfc1d78d2d12b6))) (q (q (w 0x1f3c6e9837b06da 0x5dc21588ab0ca6 0x27c5d0447f82a2 0x16544938ea10b0e) (w 0x25a466e8bf311c2 0x5dc215827f17b2 0x22c40a887cf0c1a 0x22dc68047cf8fae)) (q (w 0x1f3c1b682e3161e 0x2bf2171c47f060e 0x239c2f985830c1e 0x2094553898f0bf2) (w 0xdb4291813105be 0x3ac41fb430785c6 0x1bec090878487ef 0x1aea23fcbe10ca2)))) (q (q (q (w 0x2a643e7c6bf0ca2 0x544320817708fe 0x674183819502c2 0x1402a447f85c6) (w 0x266413f840f11be 0x5dc21585951162 0x11fc02ac60d060e 0xc1e1718195033a)) (q (w 0x146c43c84691671 0x32a4304887e88d3 0x38dc4f08469141e 0x5dc215851b0a32) (w 0x3ab20bbc2e302a2 0x6540ce830700aa 0x156171815102ee 0x20ca0a8c37b14cd))) (q (q (w 0x1c6c38b87151046 0x1cbc70441778e1a 0x194437b42e386da 0x19443c243078df6) (w 0x180c02a447f8f02 0x1fbe039830e80ab 0x1b523a4c0550e91 0x3002412ce511d1a)) (q (w 0x21fe22f8055131e 0x1322458c7570e75 0x1f140b08ba3075a 0x1b2c182878491c3) (w 0x26660c6888491cf 0x23a507c20f0211 0x3132533c0050012 0x3d43cb4afd81ba)))))) (q (q (q (q (q (w 0x257e4af871a9607 0x1f82173c2e70eb1 0x2c563b5879305f6 0x2b0631c8ac10769) (w 0x1e443cb8c2b0d99 0x28c438b4b178f1a 0x1c54381871b0d86 0x35dc38d4b1b8e1e)) (q (w 0x117c02a8c00963b 0x1c5c13786a29643 0x117c4af8dc2966b 0x356c3874b378e0e) (w 0x1ebc44086d09677 0x1c5c1338b369103 0x1c5c03e87ae966f 0x2d062f98c8c967f))) (q (q (w 0x1f72192c27b0649 0x9625acc7b30b52 0x2df471e415782ae 0x21c25b5c18516b7) (w 0x25f64e3841512fa 0x298e2c38a630b1d 0x2db63c985a30f21 0x1c525c1c43b1a11)) (q (w 0x39925c2c76901d2 0x12f456384ad01c2 0x3114190838681c3 0x18b43b64b8d858e) (w 0x2c340704b958eb2 0xf5c5ca896701c3 0x18040098415146e 0x2ece2ff8ceb0c06)))) (q (q (q (w 0x7240e181c71889 0x2eec0708b949777 0x180400983d712ce 0x3862ff8ceb0c06) (w 0x2eec5d98601163d 0x2c7c0708a36963f 0xee634803a81c3 0x6047328b7b0ee1)) (q (w 0x24c31686e902f6 0x29da0bdc03b02c2 0x38451b8017082a 0xd0a00bc5ff0382) (w 0x9ac1d243438ada 0x18ec2a084850d16 0x1e541eb86430c8e 0x15022b6c7390fa2))) (q (q (w 0x45406d84af0ba6 0x101c2b684fb1cca 0xf5c1a18a4b0af2 0xb1c315855d002e) (w 0x8941ad837b059a 0x7045dd864302f6 0x180c5ca85f70572 0x17fc675896701c2)) (q (w 0x33ba00bc6011caa 0x5c548881510b6 0x3840e085f70bfe 0xffc55a8abc802f) (w 0x190c31d85150892 0x292c39980e11776 0x2e2c739417b8aba 0xb1e23b84811bca))))) (q (q (q (q (w 0xb1c4928a23146d 0x7d40fd89670c02 0x16442ce8c450bfe 0x5c3998bbb157a) (w 0x5ec548855d1496 0x187441e858882f7 0x15cc49a8c450b3a 0x5ee00b817b0ad6)) (q (w 0x31142ce82290c71 0x32c454842c7802e 0x102c3218a7d0866 0xd0e20a8a3707ae) (w 0x101e3b8862d0f29 0x31142ce82c70565 0x2e346db42c7802e 0xb1e163803b037e))) (q (q (w 0x33ac72a834315ed 0x18ac2ff86010bea 0x384525817b058e 0x2b644de863881c3) (w 0x3841058595157a 0x2eec399803b002e 0x74402a8012802f 0x5ee321854481c3)) (q (w 0x7463c9844b0f11 0xb1e0b083ad0311 0x2e1200bc5fd002d 0x12ac2548bc51882) (w 0x1eca1a1c4a91046 0x16ec22587ad10b2 0x232a23bc6430c76 0xb1c0c245418abe)))) (q (q (q (w 0xdb41bb86c0858f 0x15ae09788408a8b 0x26d22b6c7130a79 0x26da2b9cc5f08ea) (w 0x15ca2bcc31d13c2 0x2a7c66589bb08ca 0x174e59385148ae7 0x297a30ec5a90da1)) (q (w 0xb24088481586f6 0x6dc353483d822e 0x1a9e02186cd0db6 0x216e37683610f11) (w 0x232e02a83811399 0xc2e2ca8a810615 0x24963ad81710d51 0xa4a4dac27b1ba1))) (q (q (w 0x113c65d49b7833a 0x200e4018788889f 0x16f251bce970a29 0x39143b143f387e6) (w 0x1e3431f851494ef 0x2ca42f683d294fb 0x2ad641f87928bdb 0x16c432785d111a9)) (q (w 0x186c2ae883f0f26 0x131402480431076 0x131402185110892 0x1e5c36685070b7e) (w 0x163a2dfc7510eb6 0x249c14845d18a52 0x18243ad483b9a1a 0x1c1c03580ff107f))))))) (q (q (q (q (q (q (w 0x145a56cc6070f16 0x296c53945179476 0x12b406f86cd141a 0x1e244f78517097a) (w 0x1e2c383878f12fa 0x25f60b086050f22 0x12fc25680e9107d 0x20fc2fe8796907f)) (q (w 0x2144f7878d0f16 0x181c4be87070312 0x2b6403580270c0a 0x25f618483a8907f) (w 0x28ee02981290e51 0x13ba52dc82f1509 0x1ca251dc83f1476 0x20fc51d849118d2))) (q (q (w 0x2b6655087709477 0x20fc6a38aa30e51 0x29cc50685169547 0x2b640b08a9d0d82) (w 0x1c1c3c7806b0f12 0x124409888130dd6 0x28ec55180530e52 0x18143c84517907e)) (q (w 0x181c3c545178a2e 0x157c55a45178a2e 0x16ac2a3483f8aba 0x24e45114a3b83a6) (w 0x20fc26d87930c3e 0x1e5c294804914fa 0x1e440e985ab0c02 0x1e24307875b0c16)))) (q (q (q (w 0x1624102861e89b7 0x14a402185b70b22 0x182c3c881d30b56 0x91a2dbc60f0eb6) (w 0x1e4c4a4820517ce 0x16ac29480490b6e 0x1d6c305879103a6 0x136e26d84490c1e)) (q (w 0x81412d8be71ae5 0x157c3c989491862 0x14a402484db0aba 0x182c3c886010f2e) (w 0x105448644db8f12 0x74c2d585290092 0x183c3ad860b0f22 0x1f92024c4db00d6))) (q (q (w 0x136c02485b7882a 0x136e1b38b6e8093 0x1c5a022c2010089 0x8063c986bb02e2) (w 0x303a30fc9250e05 0x1f963c786ad0a3a 0x5c434f86b70a39 0x197a35bc7e502da)) (q (w 0x12fc172465f805a 0x1ca4042893c85cb 0x21464847e580aa 0x454333897c907f) (w 0x13b42c3849d0b3a 0x1543c783d30bda 0x10ec3c686e50d9a 0x1e2c3fd883f08ca))))) (q (q (q (q (w 0xac02a8085126a 0xf541f383df0042 0x1c1c02a87290fca 0x15426f443b80aa) (w 0x10ee304843a8b3b 0x3342333c4891025 0x25a45c146e5897e 0x24f41f3864f16da)) (q (w 0x95c02180bd1922 0x154394808b03be 0x39ca3a1c0550e86 0x33d23a1c74312d2) (w 0xabc38347e58116 0x13c408d812f1506 0x2f43f280d7082a 0x10ec3a186ad0e52))) (q (q (w 0x26746d6443b80aa 0x81443b85910086 0x35c49a85870b1e 0x105452c8449017a) (w 0x16ac15786b88e87 0x46c05e80d70e86 0x1054278812f02fa 0x22e4497871682fb)) (q (w 0x1a8c38a82650b56 0x24d42c3853702fa 0x105452c84490c1a 0x10c05e87e501ae) (w 0x5f6304843b00aa 0x110c1a58b2d0c6d 0x24d42c3858f0a6e 0x182420a860d09e2)))) (q (q (q (w 0x12640884537810a 0x1f9643c88b08e87 0x14001853702f9 0x12a625f84a882fb) (w 0x1c5a29bc0550311 0x1f1241fc6bb00de 0x21de3dd87dd061a 0x22c636f816d0e35)) (q (w 0x31ac21e8ba30ff1 0x3d607a804304ce 0x3d438b81750f8d 0x10f602a862081eb) (w 0x29a184c3091bed 0x8bc056881701aa 0xada486cb1900c2 0xf7c27342b78c12))) (q (q (w 0x1914505802f01aa 0xc24486800703ba 0xc43078a9d0efa 0x1540b08537010a) (w 0x1d0a184c0f10c06 0xadc17743df893a 0x296429988b8856f 0x99c66344e7882a)) (q (w 0xc26184859c8a6f 0x18dc28c835b1e01 0x393c24d8b2904de 0x2f423288711026) (w 0x180c48f87488b3b 0x16743078a910612 0x11243048a4b080e 0x364427380550086)))))) (q (q (q (q (q (w 0x139c307817c89cf 0x139c20a853289cf 0x163c60381b489cf 0x336409881b08a67) (w 0x139c20a88f90a66 0x10545ab81b08a67 0x345c2c744e789ce 0x139e2738609082a)) (q (w 0x22fc2c88a011495 0x14c34e84491172 0x24d42788a1900b2 0x2f45dd8407129a) (w 0x14cc32180550086 0x101e30484e7082e 0x17620c805d0b15 0x1066001808910e9))) (q (q (w 0x77c106827504a5 0x1c4c0b386f289cf 0x59c34a45338f1e 0x1b0429e8a9c8b17) (w 0x1ca22cec5331506 0x7044d9458b8b16 0x7cc4d481e88d2b 0x8141a2469d803e)) (q (w 0x172c748821c8de7 0x369c20885970096 0x12943c0404b88b2 0x1a5a252c25b04fe) (w 0x64c2b947138112 0x237c04f8cb88ae7 0x9fc49f8d0d1862 0x106c20a82df043a)))) (q (q (q (w 0x3a1c2ca89490b0e 0x14a439b860b0c02 0xeec19a88de8e87 0x106c16f821d04fe) (w 0x3a1c2ca89490b0e 0x876294860b0c02 0x28dc3d884490b3d 0x1c6435e898b1486)) (q (w 0x8743a1819d1d2e 0x190c3e985290e6e 0x167e22a8a6c843b 0x102c20a869b0f61) (w 0x167e321863b0b3e 0x44c1db82cd17d5 0x1b7406d8f1317b6 0x1b723a1c52502ba))) (q (q (w 0x1f4c292874309aa 0x2c3448c80930c8e 0x182c4ea859f0d7a 0x8743ef84a70a52) (w 0x1b723a1c6011d0e 0x1af43a181971462 0x8743ef89d50b3e 0x182c48489190c02)) (q (w 0x1d0e29484a7122e 0x1db23a4c3810f55 0x1df622f805511d2 0x1e3e3be8a8b0c9d) (w 0x2c23d5c77d0c9d 0x1db43be815d11a6 0x2c6134806f00aa 0x21d60cd8afd0db9))))) (q (q (q (q (w 0x1af438c80b10ea9 0x31343d848d382c2 0x1efc10e864e91f3 0x1df454588f901d2) (w 0x58438c80550eda 0x1f2247cc7b10b5a 0x1db43d888f910ea 0x21d60b0871900aa)) (q (w 0x263247cc77d02b9 0x1f7c43a80c9019a 0x1b7243ac75511a6 0xeec1788f1311aa) (w 0x2c43ef899b1002 0x2c604980550eda 0x43c08984051661 0x101657f8f128227))) (q (q (w 0x1d5435e88750161 0x2c615487190536 0x65c2028c8f0e95 0x269c6478106880b) (w 0x1db436e80dd0efa 0x26343d8410780aa 0x1b7406e8755189a 0x41c0b080550eda)) (q (w 0x33405f80b1080a 0xa6c06480c50552 0x33643d840b18e32 0x1016189807d020f) (w 0x1d5406e83b702c2 0xafc57987190eda 0x1d2e02a80b1056a 0x2422400c09311f1)))) (q (q (q (w 0x2004074864f0b56 0x2a2c02a876d0efa 0x200638c86bd00de 0x8743df80e90809) (w 0x2bd410287f30fbe 0x1db40cb86bd1002 0xedc049871900aa 0x1d2c36e8a5f0f92)) (q (w 0xad415f8af30eaa 0x1f6a202c0550162 0x1544c4474b8bfe 0x1b740cb894e9003) (w 0x1d543be83b71002 0xad415f8af30e32 0x1be408d80550162 0x2c60498405025e))) (q (q (w 0x3c4c1db890f1b5d 0xaba202c1971c86 0x101435e480182ca 0x20063aa877d1002) (w 0xdac5be868d0d01 0x1543e988010df2 0xdac346834e9003 0x9a61348d6c8d1b)) (q (w 0x1db417589311211 0x81435e806f00aa 0x46c3aa840506b2 0x101638c80b11002) (w 0x1543b6877d1071 0x27ec4e048018dba 0x200438c48758a32 0x1842202c093080a))))))))) (q (q (q (q (q (q (q (q (w 0xf4c1f383e51322 0x29443fd893d05a2 0x1543e9836d113a 0x1bc03e86bd0f62) (w 0x1d54202806b0e32 0x1bc41c40b18162 0x1df47648718880b 0x20e627188c89003)) (q (w 0x234e262809309f9 0xec46acaa10df1 0x1f432780930f06 0x2c43be8a8b0e32) (w 0x310a47cc7550b5a 0x7f40f8855b0136 0xa241dd86110c52 0x13b472c8c450afe))) (q (q (w 0x11ec4dd849906f6 0x146431b895b0c66 0x127c28d89e109ba 0x5c01d873310d6) (w 0x2704067409b80aa 0x11a472f8e3b0fbe 0x127c28d85190c66 0x26c2d6877d0fa6)) (q (w 0x2c421588f90f92 0x1c62067c7550fa6 0x6740ca882d11aa 0x23e43e48093019e) (w 0x2c43c187550856 0x7f64a68e72819f 0x1df424fc82702b1 0x1c6406e86298126)))) (q (q (q (w 0x33c3d880550eda 0xee44778980905b 0x24f44e380a11392 0x7f45ed89350aaa) (w 0x1ec40588197082a 0x28641686dd019e 0xf63aa877d0079 0x1c640378aa91211)) (q (w 0x1543b687550efa 0x14ec05086bd0126 0x3c2c4e3403d807a 0x14a42aa87c9123e) (w 0x5c0fe8a4d126a 0x24c05887d3007a 0x20b436e80cf0f62 0x2a2c52687c8807b))) (q (q (w 0x1f4c41686dd007a 0x3bfa01ec0cf0f62 0xf43ca8305030e 0x10546c88e8a8143) (w 0x33e02187aa8163 0x2f542f5835b1901 0x131405087df1ac2 0x1e5436e877d060a)) (q (w 0x16ac3a540a1807a 0x10c3aa877d0c9e 0x2c23a5c7e3007a 0x23563d8882d88ce) (w 0x1d523a5c0a10e95 0xf43ca81871002 0x1db400b8ae711aa 0x2843f1874b0c06))))) (q (q (q (q (w 0x180c3b68b9f0dba 0x61c3aa80a10fc6 0x28601e87950dba 0x1db23a5c03d019d) (w 0x61c5d648018c06 0x1e540c387fe91ab 0x20043aa803d0086 0x1e5435e88d50fc6)) (q (w 0x2843aa803d0086 0x10c3fa40a18dba 0x1fd63aa803d0f2a 0xc143b686030fc5) (w 0x60c3fa82f985f2 0xf43ca86dd0d7a 0x10c3be83a68feb 0x1ffe01e87950126))) (q (q (w 0x11d43ff825b1a19 0x2863fa80a10f92 0x1d540508c1b0fbd 0xbe401e87950126) (w 0x28601e87950dba 0x18343b688a919f5 0x1f6c01e87950e32 0x1d5429e86bd0b56)) (q (w 0xaba17cc7d30142 0x102c157c4f10236 0x14543d88449086a 0x1bc0a0877d1316) (w 0x39d40cc86bd0e32 0xbe404980a10fa6 0x2cb431941998eaa 0x255c3d8859110e2)))) (q (q (q (w 0x145438c84490082 0x1d540cc87df04ce 0x50401e87950086 0x1f4c05082f90e96) (w 0x1f2422580408333 0xf43ca82670332 0x1cb41ef40418eaa 0x205c17cc031010a)) (q (w 0x204c5ab80b10d1e 0x105405087d315ce 0x1a3c4c3898c87bf 0x22a427f443594a2) (w 0x1f243c181fd126a 0x1ec4203876d0332 0xbc430a44ff8082 0xf9c1f2849d165e))) (q (q (w 0x17b41e98a511026 0xb443fd893d19b2 0x2840cc87c90fa6 0x1d5401e879504ce) (w 0x1cb627f80410f62 0x1ac04280810869 0x101c3b684ff0e5a 0x10604980410f62)) (q (w 0x2840c583df0075 0x1f4582869a8103 0xec09780810f62 0x6643e480410df2) (w 0x1df42d3864f0eaa 0x10601e80430eaa 0x1ec4040c0fd1059 0x1043ef87550b5a)))))) (q (q (q (q (q (w 0x10404087de8143 0x386c1b886388103 0x249c2ca85271292 0x1f7c49a87d31a1a) (w 0x31343aa40fd8082 0x62e04980810f62 0x18343b680e91211 0x3f607e853b0316)) (q (w 0x10c243830d0f7d 0x66401e80930f92 0x3f43e981550892 0x13d20c5c0410fbe) (w 0xf7e75e830d9dc6 0x119c3d8807d0316 0x1d543be80fd0892 0x28402087df0126))) (q (q (w 0x180c17589168083 0x1ec403e80410fc6 0xf12020c7550102 0x143c34c83f1092e) (w 0x193c51484370a22 0x1e8c45c87b10b5a 0x10c3be87d30fa2 0xf40cc80930f92)) (q (w 0x1d5402086bd00de 0x105415740818892 0x28632785ad0f62 0x282040c3310101) (w 0x1e0c5d886f90076 0x24c021877d0102 0x1af401e879504ca 0x24ba040c7550082)))) (q (q (q (w 0x23c42d384150e42 0x112404087df08fa 0x1e5413281990086 0x1d5402086bd007a) (w 0x107c11187f28103 0x13c4ab83f3092e 0x13e13284551202 0x16546868acd1075)) (q (w 0x1af402787df0102 0x6643e480930082 0x1d5401e80430f2a 0x171c046403d8f46) (w 0x1ec464884151b22 0x1d54040803d0b5a 0x231201ec7190082 0x234c3f140418076))) (q (q (w 0x12fc450404f802e 0x111c2c285c48103 0xf9c0f1840311e6 0x2632046c08b15a6) (w 0x2f142f084830236 0x24c04085108143 0x1f6c2ff87e30c7a 0xaf207ec7df0b46)) (q (w 0xf4c3df8495097e 0x1ff422283dd07c6 0x11442d886bd010e 0x3f4224845508a6) (w 0x1ec431e87d30f46 0x1f6c2ff87e30b4a 0x3f601e87df0b46 0x1db404984c30141))))) (q (q (q (q (w 0x29445ae40a18e32 0x29340c78795118a 0x242405086dd10d2 0x23407e87c90c1a) (w 0x1ec43ed85ff0fc6 0xf43e985a50b46 0x18a2050c7df06b6 0x14f477a40fd81d2)) (q (w 0x3f43d8893b0f92 0x24c3be87d301d2 0x1db207ec5ff0fc6 0x1c643ef80fd0c1a) (w 0x19443d540fd9142 0x242417f88f48317 0x19441ad80550eda 0xc140db80408333))) (q (q (w 0x1b740c581990f2a 0x17fc3f1865101fa 0x1f7c01e877d0a76 0x16e207ec0a10126) (w 0xd8c1b286650ac2 0x18bc12d86f90b22 0x85c6818b4909e6 0x1f4439c80410662)) (q (w 0x62e31d803d06b6 0x15410b89c30d01 0x1ec420a896c8333 0x2fa413e806b00e2) (w 0x3c4c3e483b50e86 0x184453786dd06be 0xec00b83390df2 0x1543b681990f06)))) (q (q (q (w 0x1f4c586818b0f2a 0x28438c87df06b6 0x3f449a8c1f0fb6 0x28c43f1418b807a) (w 0x62c05080ce8447 0x19c77e87948143 0x2a1457a868500aa 0x85400480db0fa6)) (q (w 0xe943ca418b807a 0x99614087de842b 0x3da157c0291805 0xf4157868f174e) (w 0x3dc0c5871881ef 0x19e42ab89348317 0x3dc0c58053126e 0x1e5207bc093007a))) (q (q (w 0x155c5f1418b91a2 0x96c13f8214857b 0x32c40987b085d7 0x5843be81351532) (w 0xf21e2c7190236 0x1af21eec0551dde 0x1c621e2c197078a 0xf741e286dd14de)) (q (w 0x1541d7876d0756 0x4e437c811b007a 0xf160ad87188757 0xebc02188530f29) (w 0x1e0c1ad816104b6 0x1ac550871887bb 0x1e0c09c86f902c2 0x1ce41358d5487e3))))))) (q (q (q (q (q (q (w 0x214c0e685a30fa2 0x95c6d0801713aa 0x256c3ef85a307e2 0xdec16780430f2a) (w 0x1e0c1ad81610572 0x9ae1ee803d0fb6 0x1dc74b87430f91 0xf643df86630976)) (q (w 0x24f434487b107ae 0x20cc2a183d5090a 0x168c3e987a30e72 0x30c06587190fb6) (w 0x19446d0868f016e 0x1f8c4ea81cd03b2 0xe1c1d783ab04ae 0x307c49b878317d6))) (q (q (w 0x168c09c803d126a 0x30c205bc7db0fbe 0xe1c05b8cb9075e 0x24d460f826b17d6) (w 0x22ea05bc139007a 0x16544a4824b19ae 0x2dc31c424b926e 0x24d401e85950496)) (q (w 0x2dc09c8638816f 0x1ac1e240b78b2a 0x22a40ac424b8efa 0x6fc507426b8efa) (w 0xf43be82ea8573 0xbae1ad8dd2859f 0x9ec13a88b717d5 0x347a1e2c03d0757)))) (q (q (q (w 0x2dc27743d985d6 0x2fac19a85690776 0x126c45b8c311c42 0x3a841e9803d12b6) (w 0x3b8c2c340b78fa6 0x32e42b4806b126a 0x21b21eec643007a 0x237c5f58c1f0452)) (q (w 0x22e43d888b707ba 0x30c468684491ba6 0x5c2ca803d0fa6 0xf41ec83ab07bb) (w 0x2841d243ab8662 0x1e5402183ab0efa 0x2a2c4ca43d984b6 0x2fa41d587df08aa))) (q (q (w 0x2fac4ba8591073a 0xf41ec827704e2 0x1f6c040890087e3 0x17dc3f183f10b46) (w 0x9c45f5837b0c6e 0x2fa41d587df04ee 0x20601e83d9073a 0x1f6c4ea85a30b79)) (q (w 0x20604087c887e3 0x18dc2f685f91b95 0xfce1bd87d30e66 0x368404d83b11581) (w 0xfcc3d88b910b4a 0x1f4c2ff87e30ca2 0x9f41d587df0662 0x9dc1388beb06f6))))) (q (q (q (q (w 0x2061ec8081007a 0x36841f8c01707e1 0x1f7c3ed85a30662 0x1f8c3008ef087e7) (w 0x1f7c5c883f30ca2 0xf413e825b0756 0x1f8a1f9c08107b2 0x1f7c1bd8651044a)) (q (w 0xfc422480b0883f 0x368401e8935115a 0x1f6c2d183f3083e 0x9c413b8beb0102) (w 0xcc401e825b07b2 0x3a2a040c3ab0fbe 0x204456841512a6 0x88a058c03d126a))) (q (q (w 0x88e3b687db002e 0x66c37c88b50e31 0x15406743ab832a 0xfc677d895487b3) (w 0x2faa1f9c77d0dc5 0x107e01e827304f2 0x26a221ac18d0759 0x11120f0c1df03c2)) (q (w 0x1732228c2570aa6 0x254c45c89c707da 0x105401e87d3043a 0xf41b68d0287db) (w 0x141c04989d888a7 0x251a24bc0171516 0x280c36e868f07ea 0x182c2948223123a)))) (q (q (q (w 0x254c3e98449092e 0x88e399803d082a 0x1c6422a8743092d 0x361464886bd00d6) (w 0xfb43ef84530446 0x31da111c055007a 0x114c2258017123e 0x1ec428380930fbe)) (q (w 0x1ccc05b43ed8446 0x1734224830c88ab 0x1ac1ac81f50206 0x144c44f8c0906ce) (w 0x11546818955042e 0x1ec402a803d0fa6 0x167a22ac78f0446 0x65c35e871900e2))) (q (q (w 0x14a42af86dd1e2e 0x3a1c3f18909009e 0x114c1f68017094e 0x88c3d884550fbe) (w 0xbec48c404f8f1e 0x129c54580931b32 0xec00b86f90fc6 0x13c3ca878f0f06)) (q (w 0xfb6081898c8447 0x183c0814453880e 0x114c3d8844b061a 0x30240358a850582) (w 0x88c6818955042e 0x28a111c03d0f1e 0x94c54281cd03c2 0xf7401e82171812)))))) (q (q (q (q (q (w 0x88c3ef89130fc6 0x13c3ca878f094e 0x1db42038f048147 0x1f7c04989f105f6) (w 0x13c3ca804107ba 0x28c00b891f0fc6 0xfc2020c78f0a0e 0x28743b6871901d2)) (q (w 0x302412980250d1e 0x1044aa82170422 0x24c3be80a30f7e 0x112c1324025807a) (w 0x106215803d1cf2 0x1df404b83a517d1 0x96c5458093007a 0xa62027c35b004a))) (q (q (w 0x25e11781c106ce 0x25c5f582770429 0x24c01e877d0b5e 0x8bc1ad825b1516) (w 0x1f7a027c025009e 0x2a2c049804f059e 0x3c0a027c02506b6 0x107c34086bd02fa)) (q (w 0x46c01280930efa 0x13c38c8b5d14a2 0x27aa051c03d042e 0x24c25380a3054a) (w 0x85c38c83510236 0x28e01e804f16ba 0x2d7438c811b07e5 0x452108c03d009e)))) (q (q (q (w 0x203c36e87e309ae 0x315c0e6801f0a72 0x96c01e86bd17d2 0x22c22340f781ee) (w 0x1db210ac41507ca 0xa9460882c301ee 0x1ec410886bd083e 0x1c6405187bf042a)) (q (w 0x2d741a88a510536 0x2a2c01e8217009e 0x1c43a1404f804a 0x9401e879517d2) (w 0x24c28840a38f1e 0x12fc01280411516 0x1e3c02780170fc6 0xcdc1d280a28083))) (q (q (w 0x48402080810f7e 0x2a2c049877d0e32 0x1be43c1802504b6 0x1063c7804f0076) (w 0x8142c7826b1269 0x9404981210102 0x13c01d86f90f06 0x1ec4203876d082a)) (q (w 0x9638c878f0082 0x94a020c4510b99 0x17243ef404f857a 0x13c43d885830b4a) (w 0x9542ac8551127a 0x3a40ae806b04ae 0x1df430689090eda 0x1c640128093007a))))) (q (q (q (q (w 0x16a408340818a76 0x20601280810fb6 0x255410280b10f05 0x92c049803d04aa) (w 0x24c3ed85a90f62 0x28e01280810236 0x24c306826b0ed9 0x20408d80b18e32)) (q (w 0x28e1e280818146 0x1f7c2d180b10fb5 0x28e41380250146 0x942d283c50fbd) (w 0x9605187b10102 0x1be2040c1e318ad 0x34a43ca819513fa 0x943e480930efa))) (q (q (w 0x9043ca40a38ca2 0x1b7429e819b0d7a 0x943e487d30146 0x34a404d87948147) (w 0x28c14f86dd0c9e 0x1f4c3d885a50e32 0x1f8c32887830efa 0x2d82051c0250f92)) (q (w 0x2d5c347894d0aaa 0x1db4051808d082a 0xf42ff860d01fa 0x62a046c7df1142) (w 0x3f4049877d06da 0x1944046860d0eda 0x12c43ef85ff0fc6 0x234306803d042e)))) (q (q (q (w 0x13e13a804e811b 0xd6c049877d114d 0x18343b687950086 0x9fc6e88bea8147) (w 0x2c6046803d0146 0x2c4027c20f009d 0x23401e80a306f6 0x17242a685888147)) (q (w 0x28c6e9808c8163 0x1b743118718811b 0x19443f189131072 0x11bc3ef80930086) (w 0x11c435e845d0f62 0x1f22051c0250f92 0x2b8207bc02513c2 0x1df407ec7950142))) (q (q (w 0x2592083c7df0126 0x1be4038812101ba 0x66c0ca87190dba 0x943e48783020e) (w 0x662083c6bd0f62 0x41c07e818b86da 0x1f7c35e80a301ee 0x1df4237845d08e2)) (q (w 0x943e48093007a 0x1df457086bc8147 0x34a438c40f78126 0x3dc07ec0750dba) (w 0x62c02187950142 0x943e487df007a 0x9407e87c8820f 0x10c3ca80a101ee)))))))) (q (q (q (q (q (q (w 0x41c3c183ab0fbe 0x31fa07bc0250f92 0x3dc07ec3c9125a 0x146c01287c90fa6) (w 0x28e01287c90146 0x2343ed877d1395 0x102442380b681ef 0xf413f808d126a)) (q (w 0x184c07b87df019e 0xedc13884a0816f 0x1b740cd89bf075a 0xbc417d82ff0f2a) (w 0x33e01287c9007a 0x1374586864908f5 0x87428a8519033a 0x23449a86111d2e))) (q (q (w 0x3de01287c90fa6 0x24c3be80a10745 0x1c62049c7950c76 0x11d420586bd08da) (w 0x145427687b10892 0x184426384870a06 0x3dc049873707a6 0x1f4c30980cf016e)) (q (w 0x23449a80250f92 0x2dfa049c0a305a6 0x27043d8851507ae 0x245c5e38bb50816) (w 0x1f4c00b8217189e 0xf404689350fb6 0x943e480930fc6 0x2863be80430c9e)))) (q (q (q (w 0x1d243c18b090df1 0x20e436e803d1dde 0x2faa051c0250f92 0x244c05182771aea) (w 0x23449a803d183e 0x28404987e305a6 0x22dc4938bea8127 0x1f7c3d88463183e)) (q (w 0xf404985a30b52 0x24d43ed80250f92 0x180c29a4093811a 0x118c050c59501fa) (w 0x943e4808d0fa6 0x1f7a051c0930eda 0x1df420380a3101a 0x154021808d0fb6))) (q (q (w 0xf62051c0930eda 0x1f6c05187b10b52 0x2de049876d011a 0x374c45b803b070d) (w 0xf45ec80b70812 0x180c02a808d126a 0x2ea01ec0930eda 0x125429e86dd0986)) (q (w 0x1e8c39c83d308f6 0x1ec404687db0fa6 0x1f8c48c84490146 0x1f2457c803d0c06) (w 0x24c3b6860f004a 0xf2455f8992816f 0x112402a8043016e 0x1f7c4ea80a30f62))))) (q (q (q (q (w 0x1db4301808d007a 0x2b2c3ef403d8126 0x2843f184bd0dba 0x2c343018515141a) (w 0x943e487d3007a 0x10c04689350fb6 0x24c3b680550f2a 0x1c1c26f8c4c804b)) (q (w 0x181c36b84dc807b 0x23626784c7099a 0x24e04686d718fd 0x1b0c03884871dc9) (w 0x262c36885a90892 0x145423a869f0db2 0x24e305808d0126 0x28e47488050d91))) (q (q (w 0x14aa05bc9ab0049 0x2512067c5a30086 0x15cc34f826f02e2 0x1b7c36186cd0dae) (w 0x1b6c2538c9b0c02 0x1b0435340f78126 0x28c06786cb01ee 0x326c4948607004a)) (q (w 0x182c36c8601094e 0x1462067c0930db6 0x1bc13440f782c2 0x28c1b681990d8e) (w 0x181c06780550d92 0x24c36d860b0db2 0x3f60ce85188147 0x1b0a046c0cf011a)))) (q (q (q (w 0x236046869f0146 0x168c303852b0049 0x234365860b0db2 0x1b7c04986db0ca2) (w 0x181c012408d8c02 0x24b44f184e88127 0x181401240a38b2a 0x41e2fe8024819f)) (q (w 0x1b6a0c5ce4b0da9 0x194c32b86df0416 0xb2c1448d448333 0xe043a083b90c6e) (w 0x187436c421182c2 0x1b3410886c2843b 0x39440c286d50316 0x23dc012418b8daa))) (q (q (w 0x1aa4038875e8423 0xb8c415898e8447 0x85c6b2424b84ee 0xdb402a824b076a) (w 0x83451f424b86d2 0x92e02a83690496 0x9963b586570ec5 0x28fa0ccc1990da9)) (q (w 0x2732109c0550426 0x1541db83b9023a 0x336a08ec1c506da 0x1545538d4918fa) (w 0x674134c1bf06da 0x476109824b023a 0xc52135c19b10d5 0x9ac08e820b065a)))))) (q (q (q (q (w 0x291c53b411d80aa 0x21ac0b0811d0026 0x9ae02a832305e2 0x29ac3b188eb0e1d) (w 0x9ac08d889d0536 0x154178811d0026 0x3a4776411d95da 0x4743b7871b0d7e)) (q (w 0x291406b80130646 0x65c0b0824b00aa 0x8c4553411d90d6 0x9a208ec11d18ea) (w 0x92c63a8e470506 0x2c92134c213023a 0x6fc0e2832b0bde 0x154109811d04d2))) (q (q (w 0x84e2c18af6823b 0x1a044c785f5154e 0x2c4c1b685fd00aa 0x35947178c7484d3) (w 0x9ae1b680550d02 0x1c0c38d8d510e29 0xb2c4c742bd8d86 0xdb402a83b7139a)) (q (w 0x17744c742c184d2 0x1541348611059f 0xdb417e82bd0292 0x92c06b82c102c2) (w 0x2f402a801304d2 0x2f424f87028293 0x1b245c080550ebe 0x28cc40d42bd80aa)))) (q (q (q (w 0xdb40b08b47139a 0xe6c381430d80aa 0x92c02a86a90e7e 0x1d7c15e8763061a) (w 0x1d8c130826900aa 0xbf402a875f057a 0x3134381426180aa 0x984160816105fa)) (q (w 0x98612580550e7e 0x18e42c08ed30ab5 0x7c40ff86051aca 0x1541b68289076a) (w 0xaec4b5870a857b 0x15f42208dcd0c9e 0xb6c0e6855b0aba 0x16042c884ad07aa))) (w 0x3044199811b0b06 0xb8c0b082f11216 0x15dc19d1156 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,14362787926),(11,16711630971),(12,15168258187),(18,1982578),(29,133053390495867),(30,67706930132734116616331286),(32,72845455409661261185933454),(33,1572993),(34,128102769434758),(35,52896887902249042893193350),(36,118210385412143),(37,1085481323408605322),(39,132506654728365),(40,61662153550824910076674192),(42,1581239),(46,129756332417163),(51,102816082632846),(58,123708548259985),(61,16309199036),(64,1040434330005020807),(70,123709487775768),(72,113261375783055),(73,1761394),(74,74962256289190918019350625),(75,8855288438526643150992),(76,106115422871725),(77,599231896087804767722026565755),(80,8892366596801725857975),(81,1117025213303406744),(83,7711585796857854591121),(88,8892393620045468876967),(91,118211057238130),(93,2312449737063961360003637638086690),(94,63),(96,9187568535829147361433),(103,1892466),(107,11677450286),(112,14362820694),(113,64684246648808370759524366),(115,1026944423991419033),(118,6899906538516784431238),(122,5030631862445970881592182605996065),(123,15101263905),(125,9187451439489452302414),(126,123709555220625),(127,391843406298734606),(128,508960090381475872),(129,1089987120515678387),(131,2039922),(132,8486322025807343861928),(133,4169256924873861881881),(137,477900471655506295856448012422),(142,117660697714861),(143,123615100178952994481725446),(157,534852967607865303783185719431),(159,292764215704543257),(160,1089996469250498713),(164,1035945574992928920),(165,3793251339715486237786613404139551),(168,16309035189),(169,1999053),(170,1085492868750647441),(171,7637758287067730985106),(172,279240771163602966),(173,279240771163602958),(174,279240771163570190),(175,279240221072211982),(187,74962256289207965280682014),(189,553999935684001830),(190,963884132261617799),(191,85771571437601),(194,123155504037921),(196,123158188392481),(197,123155503128600),(200,15101198369),(204,1008912429604675608),(208,9150593969691611562128),(212,737845511161783546451987890214),(213,2028404386284037923462673126735878),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,56523739003906202853113888),(220,842266049453834374),(221,95117554827398),(222,99515601338502),(229,23757373539),(231,129754922918058),(232,8855365002463449587776),(234,10847144907794660253702),(235,1080966727188471920),(240,824254950284402785),(242,1035927981531660455),(243,6899906539067949793447),(244,1035927981128999046),(254,124258706997422),(256,1080969473349779489),(261,16712081601),(264,1089904099132366874),(265,1090001416314585259),(266,118211392954503),(269,9150675055377772871837),(270,1035941174194331672),(273,7600878292668978028559),(274,16711647413),(275,13758849199),(277,4169428084752130891790),(278,37178933583177474428526617),(281,61661120465599488792330378),(282,1085495066498539680),(283,130302598029450),(288,508942496047554577),(292,8855446079355061403737),(293,12953542831),(303,9150593984536695742522),(304,963876435679969334),(305,16175087823),(306,1080987068086100022),(308,136903560536251),(309,73148867393137989752537232),(323,8892168412026620747834),(330,1080969475564880016),(331,6789194545579405934697),(334,1121521666641600657),(335,9150675057029187633305),(337,37178785752499914044407826),(339,516155),(343,102816082485383),(345,16712040618),(346,1089971177462849682),(347,56221839838157080735432850),(348,1035927981665935533),(349,12455241211598758988026597782971629995854974293524291785187350),(350,571986635720485564485972189206),(355,1008902535140999201),(359,133603616317619),(360,13893181582),(364,8412728726289198088337),(367,16174817467),(368,4169401057656271274009),(369,869297544500707496),(370,941318849084186656),(371,9150449853955188408377),(372,9150449837458353037343),(373,1974333),(374,463901001410535466),(378,1117025213840203945),(380,64383085352811203048644743),(382,117659959230487),(387,1117024659453255708),(388,1008920128266493985),(389,1094507215703343273),(391,4169428079254035374094),(392,16174776493),(393,211686776753012750),(395,132502694854686),(398,123709554925713),(402,8892357563211104788655),(404,1116998273120780440),(407,1085464828317253678),(410,132503567720617),(413,132506251952273),(415,549472143847866410),(416,302091525319101603154722488352),(417,8486430115491096485970),(418,549471593488007194),(430,1085497268072161425),(431,9150675057029187903641),(450,16175087789),(452,8892393616749014556841),(453,596756014607177867081553363110),(454,508942495175229478),(455,391848903789723673),(456,265742617940377622),(457,106114483224721),(458,1040437628540108969),(461,211686776753012753),(463,1085494517279621265),(464,131956428775454),(468,864790096045736000),(470,869290946692645017),(485,1085491218744606873),(487,304557128347483404903075020831),(488,67077591801918),(493,1085485721589465289),(495,519968064911733988011035320334),(502,8929156476865927864474),(507,74962255901851660701016143),(509,1085491767493902508),(510,8855473078960982540350),(512,1085473624679514269),(513,1040445325121503367),(514,18740379557561637011660817),(515,13893034107),(516,132506319282351),(518,181424519471114),(519,115461204443282),(524,8486434621845811880075),(528,968387733096882311),(529,67077793128495),(531,14362001441),(532,5030631862445675805811126671048840),(537,495439944778072134),(538,869290946692620441),(539,495439944778039310),(540,644075225155715142),(541,7896138809285666750528),(542,100613502124079),(543,9150512907648506642489),(545,8744783628215493673102),(551,38689795687284129890050065),(553,8929156475766348923003),(555,1035951623716331725),(557,8265082711157211136016),(559,1572927),(560,123709555220637),(564,132506252419232),(569,1121520016837656691),(571,614087780320789020779668578352),(574,1080987069898670224),(575,1117024661466521658),(578,23757471843),(591,932279209873891350),(594,32071398364781043779047431913393831953),(596,544988887064920134),(597,48384350765078),(598,48384350666774),(599,47834259308566),(612,1035951069798907937),(617,1417373),(618,1026940026482163865),(620,941312800562167822),(621,1094480824873951402),(622,1117025763797401800),(623,123158188458017),(624,16174751925),(626,8929156479064548163719),(627,8892172917275381571719),(633,129757540212911),(635,123314123386407213708361757),(636,1085495068646187153),(637,436896997308817433),(638,508960090113040416),(640,391843957598109727),(642,8892357570357997478059),(644,1121528812930728141),(645,869295894964732061),(646,576514084792107040),(648,576514084523606048),(651,133603548848192),(654,1085492869622636697),(657,136352395387034),(658,436879402505281550),(659,132506319274158),(660,1859799),(661,70376462598203),(662,517946396499173398),(663,1026944420635943057),(664,1121521666642010272),(665,125906967560225),(666,9150670557827942711496),(667,4169432588351288385583),(670,125359426314385),(672,544997684231733304),(674,103916399427617),(679,576527829425578046),(690,8892393618399490154656),(691,14362976371),(693,1026944422649266333),(694,123705326968862),(695,96218878451854),(696,136351656714294),(697,1026944424528289937),(698,1117024664621465800),(699,7600761162795520892959),(700,74055119180115725589389457),(701,1117020816129196200),(709,58034195383254618657267743),(710,1085468127255675049),(713,96768768483467),(718,12886179873),(729,1121528813669064864),(730,14429667475),(731,14430101646),(735,614076294640189571752417296415),(736,1103488024195801248),(744,14430060714),(745,9187564042676491387087),(746,3691784828681105426750080773521439),(752,391843406298734618),(758,125358889885900),(765,1117027414004367540),(778,436884901741330463),(783,864791193677381665),(784,105561304449071),(786,133605898068155),(787,1022377595532795942),(794,557131355064557495367439441974),(799,15101272279),(802,6752269527285920596103),(806,8855450582408893153424),(807,70376932360254),(810,549505682375188542),(812,1121528813668892750),(813,292768064666468384),(814,117570471175457090184601610),(815,69521130766660912129826958),(816,100066296062006),(817,14942159955973048975366),(818,14315123789751604543522),(819,16309199055),(820,14794739135668052885538),(821,217711557623866),(822,219910580879418),(823,13892796555),(825,11031603344631304355874),(826,869297544836251801),(827,80273610948638),(828,102816082608270),(829,4464634545523806445655),(830,3837386685927263756335),(832,8929070911221921120426),(833,1085491767695327406),(835,3252579),(838,68915893003517312235683993),(840,1121529363223486666),(841,1080944184179867760),(842,1080969475833340048),(843,1116972981198831736),(846,1035919732711039073),(850,391845605254864921),(857,58337459990890954885406734),(859,72846082531392026856136735),(864,105563586494497),(866,9150666047630171045977),(873,8855365002462174257199),(881,3579024168757156331537),(882,544988887064903712),(887,4464404833902378016800),(889,770182610449481754),(895,396364600662482975),(896,133606769811486),(905,74961038556363733322481784),(910,1040445326933483655),(914,837749804301860922),(916,864771402066083904),(917,927821796849270862),(919,1876156),(920,614073271218727776875710906400),(921,1982669),(923,16175087821),(925,1026919683100868776),(926,1085494515534741673),(928,106115221397649),(931,12885901422),(934,1117025213773193430),(935,1035941176476033082),(936,1116998272919207993),(937,85772108693537),(939,1482931),(944,1035883994690215951),(955,64684394222759312913334286),(987,851247403742085146),(988,544983388365709337),(993,1080987069696835665),(998,1035926881885814886),(999,1117024658647949328),(1010,12013895848),(1011,864786795631353905),(1012,508960089509019718),(1013,131956832059503),(1014,1026940026280878283),(1015,4169428079254035619857),(1016,131956831797359),(1017,508932599234945041),(1019,3800470679781707800623),(1020,9150621011627119288416),(1025,927847086555775009),(1027,508963937799643153),(1028,292751570045681678),(1029,1080943081916342302),(1030,576527830096863294),(1031,544971292731129894),(1032,752161617890566242),(1033,1720527),(1034,123708011618457),(1035,1026937277300465809),(1036,16308740243),(1038,134706483790026),(1039,4464621008333423632416),(1040,8855301932278463569979),(1041,1035941169831927838),(1042,1008892088638775327),(1043,1695771),(1044,7748127963547710390351),(1045,134702725243055),(1047,1094477525801844870),(1048,1121499673859096746),(1049,544997684231585830),(1050,8412526041763293757582),(1051,129754184671371),(1052,136904298733721),(1054,7969808679346279465096),(1055,1080943082922696719),(1056,125359426371738),(1057,16175087818),(1058,5755663391768342347790),(1059,136355684163789),(1060,869295894897623185),(1061,1085491219751624864),(1062,102816283861146),(1063,7896138809287613046923),(1064,38688024583653881299591185),(1065,4722659249834732945440),(1066,103914385440798),(1067,1085473625417785504),(1068,544997684567400496),(1069,7600923335263932358715),(1070,1085497266461343889),(1071,869298643206905886),(1072,1013416031379906705),(1073,86322065752122),(1074,1008886590141939808),(1075,123709487841433),(1076,1026944423991443609),(1079,842269899086946439),(1080,1026944424327389391),(1081,8301989711202151415872),(1082,9187505493130408624273),(1083,614087780985281643245237567520),(1084,229),(1085,119311240413393),(1086,1013429227398774944),(1087,1998911),(1088,614090802635468642497459511328),(1089,819735405792378934),(1090,869290946961080477),(1091,106114617548960),(1092,4169428061659701960721),(1093,9150593984536427307062),(1094,9150593972441799458873),(1095,67706967152371988312096814),(1096,869293696008462448),(1097,131955220668446),(1098,98967590600734),(1099,10336002195),(1100,1117027414004408500),(1101,1035945575999725768),(1102,106115422896282),(1103,102816149790886),(1105,1085473625686343855),(1106,133606502359210),(1109,136355549806721),(1110,124258706907275),(1111,1117015865105063990),(1112,1116976278525190177),(1113,1090003616411369646),(1115,1974453),(1116,132506453680335),(1118,1974389),(1119,1040432130981970062),(1120,126457662529566),(1121,85768417058849),(1123,8892357563210836279438),(1124,123709555220633),(1125,9150454354254805311640),(1126,127007485706375),(1127,102266863312926),(1131,1117019166458519654),(1132,842269899086766219),(1133,4058499894839288782862),(1134,1117024664419237999),(1135,9150670557827942449320),(1136,8486511176441534398497),(1137,1035930179346415643),(1138,846779546565255338),(1139,9150422813657874776121),(1140,516151),(1141,391843957598208031),(1142,1080990366889271354),(1147,517946946456313882),(1149,972895731307823254),(1150,1116998273120780461),(1151,1035929631336022183),(1153,1026938926702100680),(1154,968387732895285383),(1155,65289669010057027776749704),(1160,9150404801458388541468),(1162,136355750281302),(1165,4464503913093844484121),(1166,15168037003),(1167,74962330049162661013184601),(1168,3210089283434741751825),(1169,6530723898583773839392),(1171,16174940329),(1173,115461406023859),(1174,16175014089),(1175,68311761869355209122775088),(1177,113257751429198),(1178,16242229475),(1179,15167873163),(1181,4464621025927757422624),(1182,13893157006),(1183,72846488503903778604712080),(1184,544965794837291033),(1185,15167774859),(1188,16175087786),(1189,72846303919362302492926121),(1190,15168299147),(1192,958573),(1195,38689795687284129957158959),(1196,14361845782),(1197,1999089),(1198,14430060743),(1199,1116998272918429726),(1200,475423986523432632772171399199),(1201,4501523521823851372599),(1202,247715023680618510),(1203,2040035),(1204,1859767),(1207,118211057508499),(1208,846779546028187787),(1209,14094393491),(1210,1933493),(1211,103915594293390),(1212,96218677321870),(1213,1998957),(1215,1103514963975757970),(1216,124806650757288),(1217,13893214378),(1218,1085481323139809415),(1221,132506252411087),(1223,16376144059),(1224,16711852220),(1225,136355684122836),(1227,1080959577744744497),(1228,869290946961055897),(1231,2914833287466285522966),(1232,1026944974083186888),(1233,8412728726839155613899),(1234,15168258157),(1236,1035928528602734689),(1237,133605092835482),(1238,1040449725315760270),(1239,614090803521065507914061922360),(1240,4464621033075992485936),(1242,132506654728361),(1243,594279228055576300097644069025),(1244,134704738697353),(1245,1026944424662982860),(1246,7084401006900703273116),(1248,1121521666642092236),(1249,106115422920874),(1250,14429692051),(1251,13960339654),(1252,106115020226720),(1253,549505682576826430),(1254,74960522106096258303393944),(1255,1085492869623087313),(1256,355820106770726929),(1257,842273747645841542),(1259,8590934126),(1261,1094477526070542490),(1262,1017924576259162246),(1263,1080990369439408224),(1264,15101141152),(1266,3210012709596625575950),(1267,65289410679054060817121415),(1268,698105774689484831),(1270,1679514),(1271,8486466157489234174016),(1272,553978492321464352),(1273,6715263390866586460175),(1274,6715398548333900587023),(1275,851278746333962378),(1276,3210012709596625584153),(1277,123708817023121),(1279,9150666023438097121409),(1282,1085497268139204777),(1283,1116992773347090489),(1284,265729972281491478),(1285,65288746528717261354746001),(1286,1026944424662892697),(1288,1085473625417687185),(1289,265729972281516054),(1290,4464621008332886638617),(1291,1080966173405634672),(1293,8486430085806564032559),(1295,851283145722814619),(1296,15168299213),(1297,508966138500882511),(1298,131956831633519),(1299,7933036814229268979851),(1301,460557220002388177728395755551),(1302,2914864804417272725521),(1303,8412584594056007590023),(1304,4464621029226963197977),(1305,132506252337312),(1306,810742502202245148),(1308,9150562451642857742488),(1309,463924642386993199),(1310,477896845173195353846318374943),(1311,1089973926376087722),(1312,55616491349509745386070151),(1314,12215238719),(1316,544997684231815238),(1318,1026944423991713945),(1319,4464621031976145264719),(1321,74962330121226302499750032),(1322,14430150810),(1323,869291496716894365),(1324,114363102478471),(1325,8965959889170763694214),(1326,4538444013425616412704),(1328,4538254844097378598929),(1329,124258371403944),(1330,355825057190502431),(1331,113259563843727),(1332,1013416030842986649),(1335,247715023881977881),(1336,1035945575999725773),(1337,1720525),(1338,869298093518168209),(1340,12550815901),(1341,132506319446221),(1343,8412557571359201657000),(1344,16309387477),(1345,105563586428961),(1346,102816284008602),(1347,106115422896285),(1348,136905372303390),(1350,534854175943384603354314457224),(1351,16712081537),(1352,1089994267609227360),(1353,436897548205604886),(1354,508942496047685664),(1355,4722803380417381130272),(1357,3578947591070816616470),(1358,123158188490785),(1359,123708816728209),(1360,265729972281516046),(1362,508950193299922958),(1363,15839273147),(1364,3210012722241076453390),(1365,1654811),(1366,8412728721890614706329),(1367,16174981331),(1368,517946396431925270),(1369,4722875449008145956943),(1371,783669770032766991),(1372,15906521259),(1373,544983389170819097),(1374,1121526064889823432),(1377,14295728282),(1378,680011),(1379,1121521666105114777),(1380,792729753094414482),(1383,8295777898883607280199393268129810),(1384,136355684122841),(1386,1085473625686122641),(1387,133604220297363),(1389,74960115971429625296576538),(1390,133606502359242),(1391,927843786075037774),(1393,106115422896298),(1394,7084207325725359611937),(1395,1532043),(1396,106115422830746),(1397,1103448436743397464),(1399,134706483789994),(1400,124807254859944),(1401,1089975025887764626),(1402,8929066404872709161106),(1403,133055269994698),(1405,72543814137926288356589600),(1406,2914833287466285522969),(1408,1085492869623111840),(1409,1117015865776078881),(1411,133053390217246),(1413,15839273117),(1414,1851597),(1415,1532077),(1416,16376094901),(1417,16711639221),(1418,9150666030035837517881),(1419,614090803521236679886690058296),(1421,74962256289213461229142046),(1422,74962255937845270059155486),(1424,1523775),(1425,433330398336668531378723717152),(1428,14564368591),(1429,133055269953741),(1430,16443416783),(1433,119309226336310),(1434,1080943079768596510),(1435,614090802119094909274379517982),(1436,132506453745868),(1437,1008919572671488015),(1438,1094477525197996179),(1439,1080977167783157775),(1440,16308936861),(1441,123615100291544634567647238),(1442,102816485294234),(1444,12550750365),(1445,614076596982460081380659560600),(1446,1040428282691068039),(1447,819754099772031030),(1448,927841586246377526),(1449,1117025764669948121),(1450,15839223965),(1451,1654931),(1452,1117019165250486383),(1453,8265010639266032779297),(1454,103366643802266),(1455,55011880568462231627620377),(1457,8486322025257252274310),(1458,569508639837150428363871354927),(1459,896312544523829383),(1460,1085463728604979342),(1461,1008912431550955553),(1462,1080990367291924544),(1464,123708950970513),(1465,1008906376451637281),(1466,869291496448458905),(1467,869287647553724561),(1468,819708462119526429),(1469,106115020095641),(1470,106115020071065),(1475,1008919579114192929),(1476,932341341543014539),(1479,1040428282691272873),(1481,103366643761299),(1482,1089973376619864118),(1483,869296444452053046),(1484,136355885244596),(1485,4169243410226689130510),(1486,1103514961828012178),(1488,8265082710607321956496),(1489,1035933474257379361),(1490,133604488110110),(1492,752135226322731030),(1493,788210208669253766),(1495,837748703783444496),(1498,15168299178),(1499,8855274904080005603375),(1500,4169459592354651783182),(1502,1117025214175510701),(1503,8486511180284925698087),(1504,1094500067468443802),(1507,15168282794),(1508,62266542547501257544957978),(1509,79170139185167),(1510,113259361722383),(1511,4722875446807444717585),(1513,247725470450499606),(1515,34156212980569307139530766),(1516,1117025214175502509),(1517,106114214731921),(1518,3210012722242284470297),(1519,927843788289327131),(1520,1080966175620202523),(1521,132506319184045),(1523,927847080649941007),(1526,8412584591307564245127),(1527,68915892971992665942253714),(1528,837768498281513018),(1529,8412526042313250930856),(1532,12617982133),(1533,8375664084311025746090),(1535,102816753836205),(1538,111063292403859),(1540,842269899086971035),(1545,101716571013289),(1548,96218878623886),(1549,508942495779250208),(1550,15168135341),(1551,15168037037),(1552,842269349196808334),(1555,6973693518111768363158),(1556,4058576456583313965070),(1559,96768768712870),(1560,16175136944),(1562,8301958174457740894356),(1564,73146948904731627220058258),(1567,102816485359770),(1572,102816485359786),(1574,355810211233259542),(1575,124258371461295),(1576,123708816752781),(1577,1121502421899878560),(1578,846779546028318867),(1580,792729753027223687),(1581,842274846956445865),(1582,788223404620783751),(1583,1026944424327389329),(1584,265742616665235481),(1585,1085466478122491934),(1586,1026919682631098536),(1587,13557276811),(1588,1286283),(1589,4722875446807511826479),(1591,463919145969926223),(1592,1085466478122246174),(1594,106115422945456),(1598,8855504605810728960144),(1599,1085492869623120084),(1600,16376537276),(1602,463918595744325646),(1603,131956832092271),(1604,1121528813870096557),(1605,14094393501),(1608,13960339598),(1609,869298643475431454),(1610,123708951093393),(1612,1121502422705234089),(1614,1121502422503882782),(1615,1117015867252736089),(1619,36574175502955780592230438),(1620,1080981022584717456),(1623,134151224402075),(1624,15101263953),(1625,1080949679992348697),(1626,15503081502),(1627,7651246110),(1628,128104850071694),(1630,9150454359204419666040),(1631,3800466176732373311510),(1634,8855364996965891448886),(1635,4169432588351288246319),(1636,8412728726839155613856),(1638,932341341542989959),(1639,927841582420713487),(1642,596758433233301061579059953696),(1643,102265051635847),(1644,1695898),(1649,1035930177131929702),(1651,1008919573678522415),(1652,1049399193229869094),(1656,8929070908473007734847),(1658,842273747377438855),(1660,7121271967153038532638),(1661,292759816382890001),(1662,8412584591307564245134),(1663,1116994970424639603),(1664,1116991675178483832),(1665,103366643810479),(1666,1035945575932084363),(1667,15839084683),(1669,13557522589),(1670,16174940336),(1671,927840490828922958),(1672,788223404419457159),(1673,3800421135787424604191),(1674,1094478076094898346),(1676,792729753094529159),(1677,842264949942206598),(1678,8486430115490425069607),(1679,549472143847800858),(1680,846779546565165203),(1682,126457662529583),(1683,98967590600843),(1685,963853886832238615),(1686,1008905284121591904),(1688,963870386016215063),(1689,1008885483583037465),(1691,106115221594272),(1692,116004383023174),(1693,9150620988537844391975),(1696,1094476967924981783),(1710,355810761995763743),(1711,72542264228618128427761696),(1715,1085494517279613073),(1716,1035911484024561697),(1717,869298093920878737),(1719,9150688561780017922200),(1720,869298093786661009),(1721,2914864813214439653390),(1724,7121294487350735470616),(1727,12550791325),(1728,846779546430816403),(1729,824254950418817166),(1730,114363102257297),(1731,58035154348193384763744282),(1732,932341891634380939),(1733,1695891),(1734,914292853273387022),(1735,932345739992227975),(1736,13960339591),(1738,132506252337287),(1741,4243142982560129671199),(1742,1085497267669303441),(1744,70376932360251),(1748,15839371434),(1749,16174915754),(1754,115462278193299),(1756,72542264296171569928200206),(1757,62266764079580672197779488),(1759,1026944423790387353),(1761,4169256928722756698144),(1762,4501523500931586908202),(1763,1085495067438227601),(1765,1026944424595849423),(1766,131955220668463),(1767,4722875449006535335984),(1768,132506654736553),(1769,1974460),(1773,75264524610566624271114336),(1774,72542264296171569928200218),(1776,132506654679185),(1779,16174653597),(1780,8855274888140710928435),(1781,4543737650481146651058823999266847),(1782,15369453742),(1785,779210707002671249),(1788,815239504021635225),(1789,614087779435331775747003375647),(1790,8264983604474263158880),(1793,4464580493531110973495),(1795,9150512902143969075257),(1798,4722659249833994739744),(1800,1080962878159519856),(1802,9187564030578843320350),(1803,864793391291850816),(1805,1026919682966642856),(1806,6862891410292029530143),(1807,3210012722242284470303),(1808,16174817453),(1809,36573806509518714615291935),(1810,4464575989931483717654),(1811,124807523311784),(1812,124258707005615),(1813,869298093987930257),(1815,1080963428250927248),(1816,1085473625417654417),(1817,927843781712404495),(1818,1035945575932190859),(1820,914292852065034257),(1821,133056813514957),(1822,123155772473377),(1824,111611772813446),(1828,6530642833789474390030),(1830,14429937811),(1832,85772108308513),(1833,132506654875817),(1835,26297051441430848226975769),(1836,1720459),(1838,837753101829955608),(1839,8929251076100085965009),(1840,810742502202146832),(1841,8486367031562886520896),(1843,1121502421430018193),(1847,106114483200145),(1850,1085492869622661273),(1851,131953677680751),(1853,1035941176878686272),(1855,833229156942012438),(1856,1080949682677350433),(1858,1540269),(1859,1581229),(1860,1035951073422860384),(1863,797203662082244711),(1864,8707800065326412341423),(1865,16309215434),(1869,129757540212891),(1870,927847086018904097),(1872,16174882992),(1873,1080977166776803358),(1875,1117024662808698958),(1877,9150593965844059193473),(1878,136355549028382),(1879,1117024664419311718),(1882,7600761203478323535903),(1883,8486322008206566809616),(1884,62264992867878327208501290),(1888,2914878331708829286417),(1889,8855473083357954695207),(1899,463901001544753174),(1900,116004315774998),(1902,463918595878543382),(1906,945816400256688142),(1907,8486340029209193005143),(1909,75264044855604722401665196),(1915,2914864803867114258449),(1916,698092029250625558),(1923,4543735173391551892811294102880392),(1926,576527830096527407),(1927,576527827814826031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c2160c5831385 0xb04553430d9df2 0xb04522830c8583 0x327c17e82bd05c6) (w 0x92c134814902c2 0x67408e80550026 0x32447518510861b 0x274054830d0e1e)) (q (w 0x35c45582bb18ea 0x327c17e82bd148a 0x5241308161033a 0x154009824b04d2) (w 0x13841da4261823a 0xaf41718261051e 0x4c0ce8c9f05fa 0x154134811d06da))) (q (q (w 0x9a40d082618292 0x9ac1a685228343 0x9840a482690c0a 0x84a15dc24b05be) (w 0x18dc5538a530bf2 0xaec1a8860506da 0x9840a4826906da 0x27320a4c1a105be)) (q (w 0x5241db805517f2 0x161a0a4c26906da 0xa2c17185950582 0x52408e867518ea) (w 0xa4c49b81b88343 0x26442498ab88373 0x65c71785fd1062 0x31d4125836d076e)))) (q (q (q (w 0x84e08e81490cea 0x160c4c78b9909d9 0x6e400282131c5e 0xedc0d08c75032e) (w 0x92c1b6811d0cea 0xb3c34041b98292 0x38bc02a81b906a2 0x65c63a824b0342)) (q (w 0xdb408e8675076e 0x17745ce41a18292 0x68455341b98192 0x16542c0826a8343) (w 0x65c0d08625154e 0xdb408e8675076e 0xb720d0c1490496 0x181422942139d6e))) (q (q (w 0x90c1768bcd0e2a 0x1c3c2d386570c9e 0x227402a87030e2e 0xfb2130cae9040a) (w 0xc4c5e682130c0a 0x1543f986a901d2 0xa6c574820501ae 0x20fc5544213913a)) (q (w 0x35c02a82130ed6 0x96c06b8e2f04c2 0x14141628c808427 0x684574889d0426) (w 0xedc0b0819b032e 0x524522867518ea 0xdb4397824b023a 0x146208ec0550026))))) (q (q (q (q (w 0x19443b7414988d2 0x68602180550ed6 0x2320ccc1990085 0x674350421381ba) (w 0x9a676b8ee684c3 0x4a135c63b1b89 0xdec7554293990a 0xcaa15dc04306fe)) (q (w 0x1541dc83b50336 0x195c3bc42bd8086 0x195c37842c58f02 0x195c69642cf8dee) (w 0x46c42042df9c22 0x26dc1da430d9156 0x10c4ff82cb076e 0x195c3ec43159156))) (q (q (w 0xe6c35543238f8a 0xcce0ce8874865b 0x7240e181c713fd 0xdfc1bd89fe838f) (w 0x180408e41c98086 0x32a43f68690866f 0x146c19985310a32 0xcce43c80430bfa)) (q (w 0xcdc021434d951e 0x18f45db8b6486cf 0x9a21b4c04300aa 0x180417e8013032a) (w 0x17f401282a100aa 0x2a3c2ff836706d2 0x9a6021834d033a 0x27d41b38aa10eb1)))) (q (q (q (w 0x15413486e70e06 0x6540ce81610472 0xed2134c34d0086 0x194436d434d857e) (w 0x10c1478d9c86cf 0xe6e305811c86d3 0xc5431b43a58086 0x22dc0e481c50472)) (q (w 0x3a1c4ff41c584d2 0xc560218269038a 0x10c4c082e307f5 0xc5471083ab8472) (w 0x1b7a0e2c1c50086 0x1a94756431586ce 0x182c10d8013060e 0x11fc0e080550c0a))) (q (q (w 0x7147298315074a 0x3ab210dc2690086 0x18141084367880a 0x1f3c03682448423) (w 0x1f5412d82890356 0xbc417f83bb0f4a 0x10c320863d05b6 0x8240d081d303d6)) (q (w 0x18ec1c88d1f040e 0x68410d8eaf03a6 0xdb423f830d06b6 0x7040218055139a) (w 0x1b613481c50386 0x68403680dd1d59 0xd9c3e7406d84d2 0x6840368161033a)))))) (q (q (q (q (q (w 0x1b613480430c82 0x374c185836d1165 0x1b418a41ab85ea 0x9a40e2821b0356) (w 0xa4a036c2390086 0x66c02a851909a2 0x3a9c1fb87cf00e6 0x71c29e8043149a)) (q (w 0x1ce757850700da 0x2b720d5cc7d0c71 0xf4c0a087ed0b36 0x146c4f085191952) (w 0x71c29e8a4d00e6 0x1ce021806d0336 0xe946f685650a31 0x1b40cd82390b2a))) (q (q (w 0x29a20e1c0730086 0x20541d541c58516 0x66c1e5857b046a 0x1b403981c50386) (w 0x10c03688390086 0xc8418d82de80db 0x387c1d040738086 0x9415080130c82)) (q (w 0x180408e82c50bfa 0x1540368a8f04ca 0x2f740cc41c38086 0xc8c0e981c2838b) (w 0x1540368a8f04ca 0x18e20e1c5ff0086 0x16540218e530576 0x71e03681c31156)))) (q (q (q (w 0x70c0f5cdd31155 0xdb4341420780da 0x22ac11c8043040e 0x2812103c06d0386) (w 0x165431e8e2719d2 0x22bc46b81d31156 0x10c02a806d0386 0x374c0e382070a42)) (q (w 0x1b603681c31156 0x263c1658c5b0579 0x1b406b83b503d6 0x284a0e1c0430c82) (w 0x11fc756830701ba 0xaf419a81a1062a 0x6540cd8161076a 0x190403680d70772))) (q (q (w 0x2fe40e181eb0086 0x35a0e1c043076a 0x10c320806d0496 0x81e6308eac838f) (w 0xb2c1db8195060e 0x27fc40a83150342 0x11fc0f5827104ee 0x35c0e1827f038e)) (q (w 0x18dc021864100da 0x70e1098d2a8343 0x3bac03983b10665 0x35c02181a10416) (w 0x1ce397864100da 0x103a0e3c2250341 0x3430081950926 0x26440e382df05c6))))) (q (q (q (q (w 0x326403983b70bfa 0x35c02181a10416 0x3a14397864100da 0x22ac65c8c3080e7) (w 0x1cc1bd837f1d56 0x190403680d70086 0x71e2ec80248343 0x11e45d0881d108d)) (q (w 0x16544ad88791172 0x3a841dd809f1156 0x6844558d0d066a 0x35c1bf887917e6) (w 0x1cc1bd864100da 0x299c207409f8086 0xe241b48b991972 0xe044ad85951862))) (q (q (w 0xdfc43c8bf306da 0x35c04f807306f6 0x686021864100da 0x15c20f5caef0c65) (w 0xe041838055040e 0x68418a836d08fe 0x21e45f9809f14d2 0x35c039837b06fe)) (q (w 0x27e021864100da 0x18ec1298205067d 0x190403680d706b6 0x17f401282a100e6) (w 0x2b1c0e241a1813e 0x2f1c318862b1382 0x73412781f50566 0xdec5f982a10342)))) (q (q (q (w 0x1cc1bf88791dd6 0x259c320806d01ae 0x10c02a86010026 0x68604f85fd004a) (w 0x68416288390eed 0x314c0b0820b06da 0xdec1bf887917e6 0x1ac021860100e6)) (q (w 0x190403680d7013e 0x1c0c35987588343 0x3bac1b680550342 0x35c039837f10f2) (w 0x27c021864100da 0xbf442241a180d6 0xe040d082cf1072 0x2fcc62981610416))) (q (q (w 0x1b406b837f10f2 0x1804039837b0c82 0x1ac04f804300aa 0xe8463081988343) (w 0x65c13282c5059e 0x1b406b805510c2 0x1cc1b683810c82 0x20e417e41998086)) (q (w 0x180400980e90742 0x1dd20e2c04300aa 0x564516811b19b2 0x9ac35581610e0a) (w 0x68412a8205038a 0x940cc836d06b6 0x2fcc6298eeb0bfa 0x1b406b837f10f2))))))) (q (q (q (q (q (q (w 0x82c039837b0c82 0x1b220ccc043013e 0x1c0c3ac883916be 0x1804009819904ca) (w 0x82c1b6838100aa 0x27e0218073013e 0xebc0e4833305bd 0x35c04f827f04ee)) (q (w 0xdec1bf864100da 0x193c021c04300e6 0x1f2c29e86be80db 0x58c0b481650dbe) (w 0x2b6c039c6fb0fae 0x1c6c095884f0f82 0x46c20186970c16 0x1a5c0be8ada813f))) (q (q (w 0x27c08d84a71c6a 0x182449a8c4e8333 0x178202dc05b0832 0x46c097871b00e6) (w 0x8540cc87c08343 0x16e04f805b0d2e 0x2f4035815d0e35 0xd6c05e8b228333)) (q (w 0x6640218cbd0f2e 0x1f8447288c6838b 0x22fc3ee87d70b46 0x71420380bd0c9e) (w 0x348434b41c98086 0x7140e480890116 0x6645d482588393 0xa6c0e4876f017a)))) (q (q (q (w 0x1dba0ccc1c5069e 0x8543e081c90342 0x93404f8b630332 0x6640988ac90392) (w 0x33343898258813f 0x27e0cc8131013e 0xd640ccc0cd09dd 0x25e404586970262)) (q (w 0x3a43e041a19712 0x424039860b013e 0x1dbc11783730e36 0xd645a282ad1a02) (w 0x27e0d081311726 0x25dc6c4808b0375 0x2d141aa8d01045e 0x16a0ddc09f0342))) (q (q (w 0x8bc680836f00e6 0x71604f8ac90342 0x1afa0e4c09f00b5 0x22c40b5879704fa) (w 0xa400f810f0dbe 0x58403989710d2e 0x340415f82c30392 0xd440ab8ac90342)) (q (w 0x1ce04f81bb038a 0x1e5c35f817100b5 0x2b24039809904e6 0x16e38d809f0376) (w 0x1afc3cb82410fc1 0x94c03f8bef064a 0xd6c1ac8b3d04b2 0x1f5c5a2871b06aa))))) (q (q (q (q (w 0x3a44d587c080e7 0x1ecc0b8807f945a 0x15c3b788e90e36 0x7bc46c86bf04aa) (w 0x1cc4ed800303d2 0x59403f409f80b6 0x27c3cb836b0df6 0x95446c80570d7e)) (q (w 0x23a403981e903de 0xd5402d87b30e36 0x15e00189db0ede 0x2452039c25b04a5) (w 0x944035880901d2 0x248c4ed876f10de 0x1dbc474871b06b6 0x1fe02189db06aa))) (q (q (w 0xdcc35f8c5d1a01 0x1e5c03f82e902e2 0x1fe38d8355168a 0x1fc5f68d191979) (w 0x20bc1aa8b450fae 0x1afa02bc35900ae 0x117c67a808310a2 0x77c3cb80730e36)) (q (w 0x15c1ad8af300aa 0x1ce1aa8043000a 0x247403981990d2d 0x15e1ac8057126a) (w 0x2d141aa83751a01 0x19c6108d0080e7 0x1ca03fc217168a 0x18345794073842e)))) (q (q (q (w 0x1fc1aa835914ce 0x15c5c782790c0a 0x1ce10b805b00e6 0x10c2ae8bcf0fc1) (w 0x156c294811c80ff 0x1ecc640869500fe 0x1afc681825b00b6 0x1fe10b86050d02)) (q (w 0x27e3cb817102b5 0x18143068b9d00fd 0xc944158c8080ff 0x1cc1a48d030fae) (w 0x313c160869482af 0xd2410b89350d02 0x2fbc76087968333 0xe640ab81990556))) (q (q (w 0x1ecc08d87d70ede 0x1cc1a48d030192 0x85c02d86bf0e36 0x1f8471c8c4e82af) (w 0x55c68a838b126a 0x9c38d86bf00fe 0x340c34b824d0106 0x14c3eb83490192)) (q (w 0x85c02d87b300e6 0x25c5f6809e80ff 0x1c6c0478a671592 0x46c02d87d700d6) (w 0x1fc1a8807300a6 0x1a5a04bc6bf042e 0x14c04b80830262 0xa04604409780e6)))))) (q (q (q (q (q (w 0x55e04b8073042e 0x299c564827f013d 0x1ac04b81570d7e 0x1c6c10b811b00b6) (w 0xdb422f405b80e6 0x85c03f835100b6 0x1fe0ca856a80b7 0x1b0454185330a79)) (q (w 0x27e2bb8788812f 0x1e220abc0431e1d 0x28f444a403d807a 0x1ae40b887908333) (w 0x1a8c0b6869e8343 0x60c0b886c28377 0x183473d41838376 0x5742188a928377))) (q (q (w 0x71632580df0982 0x77c4d4860316b1 0x192c2d680d70856 0x7d613a8c2e8393) (w 0x81e35c844d10ed 0x16b406b86030502 0x10ac74487eb0c96 0x81a104c0430b52)) (q (w 0x26a410482570106 0x16b406b86030fba 0x16a42158e890c96 0x10ac74481c90086) (w 0x81e0218da08393 0x14aa104c8a50049 0x373429542138086 0x10c4eb421b8086)))) (q (q (q (w 0x8d60218a1a844b 0x92120c48d0049 0xaac012424b8c12 0x93e2f98024849b) (w 0x17ea128c5e90049 0x178c01242658b9e 0x9ae2f2802484d3 0xe9a155c5df0049)) (q (w 0x173c15a42ad8086 0xad602185108567 0x9215dc0430a19 0x10c30c42bd8be2) (w 0xb06021861a857f 0x92162c0430c2d 0x173c24942cf8912 0xb8e248802485bf))) (q (q (w 0x16ea174c5e70049 0x10c2dc43078086 0xc562e78610861b 0x9218dc5db0049) (w 0x10c1d142b18562 0xc8e02185bc8643 0x25fa199c04310a5 0x173c49a43498b9e)) (q (w 0xd9e2e78898869f 0x921b4c043152d 0x173c4c943739502 0xe460218ab28713) (w 0x921ccc5cf15ed 0x173c26e43a195ae 0xe962e78ad08747 0x921d3c5cf108d))))) (q (q (q (q (w 0x2f0401243ab9032 0xec60218c6a875f 0x2f3a1e2c5cf1871 0x173c67843cb8086) (w 0xf766a0802487b3 0x2caa14fc5cf053d 0x2e9401243e58b9e 0xfc6380802487db)) (q (w 0x1a021f9c0431c19 0x10c4d743f78b9e 0x107e2e78a52880b 0x252218c5cf1521) (w 0x173c71d40958086 0x11462e78b068883 0x397a22ac5cf09c9 0x173c48f445d8b9e))) (q (q (w 0x11b6021873088d3 0x2bca237ce930049 0x276c012447f8b9e 0x1236021854e8913) (w 0x6da248c0431b9d 0x173c06041b78086 0x124e2e78af48183 0x28fa0a0c5cf0281)) (q (w 0x173c39944978b9e 0xd7e2e7835e8943 0x92185c30b0049 0x2d04012415182a2) (w 0x13062e78b948963 0xea227c043089d 0x10c252403b8b9e 0x1ee03d8024894b)))) (q (q (q (w 0x92261c4db0049 0x10c40644d78a2e 0x13760218f0c89b7 0x921fec04307f9) (w 0x10c49744e194b6 0x10e021895689cb 0x26a081c5cf0205 0x199c012409b8b9e)) (q (w 0x13fe2e78b5289eb 0x92229c5cf08a5 0x20843c0402583d6 0x140e42c876a83d7) (w 0x70a282c7eb00d9 0x2ccc036450d8336 0x144608e845e8a1f 0x117c1b68c9907b1))) (q (q (w 0xa9c3ac8b13148a 0x144e415836687b3 0x1d641ec8a4510fe 0x144c4c743d9854e) (w 0x108472688828a27 0xad43af8449144e 0x1d8c3b584bd09fa 0x1d9c26a84d1074e)) (q (w 0x1d6c373870302ce 0xf640db44218a26 0x281c373870302ce 0x1804289875b0842) (w 0x133426383a28843 0x140a1d1c6010ece 0x166c63a825b1672 0x2a9c1b385910596)))))))) (q (q (q (q (q (q (q (w 0xb2e3b78767131e 0x1b2450a8b390ed5 0x1d6c3b7876709aa 0x112c4d0875e86cf) (w 0x1dac133855f198e 0xd9c1e383cd074e 0x1d8c165875b0302 0x182c3b4834f0746)) (q (w 0x108406b86010ede 0x6061ec86e70ece 0xb2e3ac84c1040d 0x60426083d90a1d) (w 0xd9e283874d0303 0x1dac1b385091671 0x1d9c25e82b50892 0x1d7c1f285ec86cf))) (q (q (w 0x12f43b3836709fa 0xd9e3738b790302 0xe621d1c53d0d51 0xbf21e3c4ed0932) (w 0xd9c3b187670282 0x56438143cd8302 0x12ac24184ef0236 0x130408e875b02f2)) (q (w 0x283403686c90026 0x12f43b383a50882 0x1d8c1ec86e71666 0x5e61e6818106ce) (w 0x1d8c0bc85671381 0x5e60c0876706ce 0x2d520c0c5111641 0x604287803b0882)))) (q (q (q (w 0x5e43b384cf1382 0xb7c066835686cf 0x18fc64585831586 0xe941bb812f1a16) (w 0x60403643cd8076 0x5e41b383cd1666 0x1d6c22f86548843 0x2ccc22e851b032a)) (q (w 0x10841b383cd0ede 0x1d8a1b3c1790ece 0x1d9c0b481650746 0x134c5cb43a38e06) (w 0x2dcc3ad8381076e 0xf363b3853d02c2 0xe8e1e683a30dcd 0x1b2437381630e05))) (q (q (w 0x15e431b43cd8746 0x1d8c3ad8a9f0702 0xf34381816f02da 0x5843b383a30d92) (w 0x28340868c348747 0x1b243b18519076e 0x187c0b581730702 0x1aa40b087670e06)) (q (w 0x33c3b4410d8746 0x1b9c0b28702879b 0x4361d186a9021a 0x2ab216cc0d505b1) (w 0x442052c063014a 0xb660318a0d05b2 0xe043ad87510641 0x43462f807b06b6))))) (q (q (q (q (w 0x64c14e852f0cc2 0x146c3b3831d06ce 0x2aec381429d8326 0x1b243b788130906) (w 0x268c6e543a38026 0x10866458d0b090e 0x24a220c0bd0ca9 0x1dbc3ad84410982)) (q (w 0x65466484608957 0xe8c3b384210956 0x108630582fc8747 0x1d6c3b5826f08d9) (w 0x1aa408684611316 0xe8c59980bd053a 0x1c0c0c089e48747 0x11ba0c0c013021a))) (q (q (w 0x1d9c0c089bb0826 0x117a236c6c906ce 0x1c0a22fc661032a 0xa74354846d00e2) (w 0x1d7a236c3a30ebe 0x342c2c884150922 0x1b426083770c72 0x1aa43ad844904de)) (q (w 0x168c18e84610a2a 0x1da41b3845f0ed6 0x31fc5578c8a84df 0x12ae1b387670982) (w 0x117c4c5848d0ebd 0x9bc255876906ce 0x131e1b3851484df 0xc1a266c45f00d9)))) (q (q (q (w 0x18e46bf85910fce 0x1fc3b5831d06ee 0x112426684c10956 0x1fe1b38767098e) (w 0x28b218ec60b04dd 0x1d9c28e831d05fa 0xa74354845f021a 0x1fc3af85a50ed6)) (q (w 0x108424f407f8e06 0x1c0c0868519031e 0x1fc137836708be 0xe8a137c10700ff) (w 0x9bc073c76701ce 0x18e42cd8a0c863b 0x6541c08461139a 0x117e1558b0c8747))) (q (q (w 0x112421286331dca 0x146c599846d141a 0x1fc3af87670a32 0x1c0c18e829d0446) (w 0x604364426f84de 0x88c253826f031e 0x606381831d053a 0x604009807f0125)) (q (w 0x6062098d0a80ff 0x168431c822f1779 0x168431c82290412 0x46c47b4209820e) (w 0x8a41a7894884df 0x8242d086391912 0xd3c5ec8526853b 0x82414e831106ea)))))) (q (q (q (q (q (w 0xc7607f8012853b 0x172411485490b11 0xc44117829d0b42 0x11602281148453) (w 0x4260df820d0211 0xcca0dfc2fb0589 0x2dac0c4420d86b6 0x28bc0188118845f)) (q (w 0x21940b9800e8233 0xa761d68894801f 0xedc0fb82c90015 0x169c103400b8772) (w 0xc46728870e858b 0x324a212c62d09b9 0x11b66b58887075a 0x175224fca130dcd))) (q (q (w 0x1d9c086807f0a7a 0x107408044ab854e 0x2b3c026867f081a 0x1d7438f87e9086e) (w 0x13622585a5021a 0x1cfa153c2a70919 0xa3c140875b079e 0x113468686a904b6)) (q (w 0x222c15382b50892 0x1dac0678769020e 0x1d640868507009a 0x136049801301ca) (w 0x1d6402684ab0ec5 0xf32026c09305fa 0x24c009804d07ae 0x1d7c59c8d5e809b)))) (q (q (q (w 0x1d9c08684bd0bda 0x1302072c3670ec6 0x143c07281790302 0x32e441a40e587b2) (w 0xb0c05f82b282f3 0x1e02161c353028e 0x2bec3af43678b4a 0x43a1e6c88b021a)) (q (w 0x81417643cf806e 0xbec25f834087b3 0x10762d28212881b 0x14f2226c36b0771) (w 0x2b9443244ab90f2 0x13362d58224898f 0x140e20384d18e2a 0x892186c2670619))) (q (q (w 0x21e44344509880e 0x3e00786768a1f 0x1446382816f0d95 0x144e0d881b50b1d) (w 0x15ca28bc4dd0e2d 0xc7c42b452390f2 0x14c601d806c8a57 0x14ce43c899917e5)) (q (w 0x13521e9c87907a5 0x21e442044d590f2 0x14f643c88708a73 0x240a2a1c8791375) (w 0x21e44e7454d90f2 0x154e43c89c08a9f 0x322abc8791419 0x21e4003400d90f2))))) (q (q (q (q (w 0x156643c8abc800f 0x2b1a2b0c8791671 0x21e439d456590f2 0xebe43c83ae8ad3) (w 0x31fa2b8c87918bd 0x21e45f9457390f2 0x15e643c8cfc8aef 0xa7a2bdc87914fd)) (q (w 0x21e46df429f90f2 0x14be43c852e8afb 0x11722c0c87918c9 0x21e40aa445d90f2) (w 0x161643c883482ab 0x386a28ec8790a39 0x21e440b458990f2 0x168643c88b88b3f))) (q (q (w 0xe2a2d8c8790cb1 0x21e40a0438b90f2 0x110e43c84428283 0xd7a2dcc879145d) (w 0x21e42b5435f90f2 0xc9643c83248ad7 0x372a2ddc8790d19 0x21e473a45bd90f2)) (q (w 0x26e43c809a8b8b 0x17b22d9c8790b65 0x21e427f45c790f2 0x173e43c8b0089ff) (w 0x292050c8790141 0x21e416c40a590f2 0xe8e43c83a285b3 0x2a08cc8790231)))) (q (q (q (w 0x21e40bc400b90f2 0x17562d58cb682f3 0x6344cc8b7d0539 0x1e6c07489588bb3) (w 0x177653287088bb7 0xab22efc5db0e11 0x2df4299423b8476 0x51a21ac27f086a)) (q (w 0xbac37745338252 0x157445e81be8bc7 0x176a0dfc5950b92 0x18b44b145db8c16) (w 0x1c222f2c3c10786 0xef425445db8bb6 0x24c2ef43c18782 0x1dca2f3c5e50953))) (q (q (w 0x12a41a785e70812 0x17943b945e78bb6 0x179c51d87448bd3 0x176c3cf83c3077a) (w 0xf0c1de8a3a8bcf 0xba617484ee8bdb 0x1e7c2f7ca490f49 0x1e7425586ce8be3)) (q (w 0x5c40ba816d0d5e 0x1e841338397055a 0x1e9417d87090bce 0x17fc2f6879e872f) (w 0xe5e3a28787072e 0x17761df83bd0bb9 0x474300839b0be1 0x179c3d083c3077a))))))) (q (q (q (q (q (q (w 0x17743cc4397872e 0x1dcc2f280928bbb 0x17ba1cbc5df072e 0x38a41cb45df802e) (w 0x12a6254834f0bd2 0x1e843cf85a3040d 0xef43b985df0bce 0x179c3d0879f0786)) (q (w 0xefc21c86788bbf 0x177c2548799072e 0x1e842d18547039a 0x1e7c1de83c30bce) (w 0x92c3ae43978bb6 0x24b42b943bd872e 0xf043d243bf8792 0x1d7430786030f36))) (q (q (w 0x1d721e0c79d072e 0x10f21e1c3970c1a 0x1d141e1879f0b56 0x177221cc3970eba) (w 0xe5c3ae8439080e 0x2843ae44398e8a 0x16a43cc8463072e 0xf043cf85a30f42)) (q (w 0xe5c3ae80550e8e 0x79c44f43c18786 0x16443d0885904b6 0x25a43cf84f30812) (w 0x85c301860d0f4a 0x10e41e0862d0ee6 0x79e1cb875d077a 0x77c48e8d1b01d9)))) (q (q (q (w 0x33fc65380e081db 0x3b400b8adf0c1e 0x14ec1a78643039a 0x16bc04a8430872f) (w 0xa621dec0170a76 0x9641298c13013a 0x33417783890b06 0x14e45ab80c70916)) (q (w 0x18b439283bd09de 0x27600b80550b5e 0x18cc32685831a21 0x13c4307834905be) (w 0x1142063c00509de 0x10c423484fd02ea 0xf0600b862d0ee2 0xf04063803b19ad))) (q (q (w 0x15456f83970b5e 0xe3c36540c78c1e 0x11440b38bc90956 0xef408d88630dd2) (w 0x183c07080c7013a 0x18b43238771183e 0x14ec1a7891d00aa 0x216402d409d872e)) (q (w 0x13cc2c886790c06 0x94c12d853b069e 0x2761cb809d042e 0x172a063c36f1b01) (w 0x75c3c0436f82aa 0xe5e6138350871f 0x101c316809d071d 0x5bc15d409d99c6))))) (q (q (q (q (w 0x30c465c88de8577 0x2b7c03886ab0502 0x182c2948843082a 0x5c035862d0b2a) (w 0xf241f584ba871f 0x1c942478389074a 0x5c316827918b2 0x14a42c384150c16)) (q (w 0xef44ba8584877b 0x105456f80710d56 0x14a460f806b0b0e 0x13c21dec62d0e0a) (w 0x95c2c181e919ae 0x33fc747803b04aa 0x7a62c88ce3002e 0x954392858316ad))) (q (q (w 0x1aac0f4827918b2 0xef42db8adf00e2 0x285c035860f0c16 0x7a63168705071e) (w 0x4d62788b570269 0x10540fe89ad069d 0x18b432380d71c66 0x7a60f4825580d6)) (q (w 0x1cac33b8bab156d 0x13ac249438f80d6 0xf841c484bb0b06 0x20ca1dece4d0792) (w 0x24cc3d687af1a3a 0xe44658870e8783 0x1c5c38d855f0fd2 0x16541e0807d0e2a)))) (q (q (q (w 0x19e406b8e9b0b22 0x13bc25d83d5005a 0x1ac25383bd0a9a 0x180430784130816) (w 0x39341c7860b069e 0xe46323841503d2 0x7940f78c751e0d 0x1a1dec02f11fe)) (q (w 0xef401989b91622 0x1ac32380d7179a 0xf063f28c488067 0x1a401980670b0a) (w 0x12cc1d28c8b0b06 0xe4431f84d5096a 0x1ac3238e4d071e 0x180430784150826))) (q (q (w 0x7a4305834f183a 0xf0e3b08d1c8723 0xfae440807d1639 0x2eac62781e3069d) (w 0x135401944078cf2 0xef2019c60f0c7e 0x121c06c8571022a 0x8dc05780330976)) (q (w 0x7040f782b314f2 0x307430788ff03ca 0x2f341a78b0d0b0e 0x25bc20380d7120a) (w 0x191c03581e90722 0xb6305801f005a 0xce1e9848709d9 0x2c344ae802f006a)))))) (q (q (q (q (q (w 0x2f34016860b069e 0x25bc20380d7120a 0x191c03581e90722 0x7a41c8896f0a26) (w 0xbe4b78512805b 0x6bc3958679156d 0x1054726806b0cee 0xaea017c647005e)) (q (w 0x30c2774035898a 0xbc3168725091e 0xf04003402f805a 0xca430585750406) (w 0x67423a84710c02 0x146428a8b0f0152 0xfac5f340af8c7e 0x7963ab82b2835f))) (q (q (w 0x2cec7288601035d 0x35c035802b127a 0x3cc0978647055e 0x1a0d7c02d005e) (w 0x2ac0d788b7051a 0x140f28ae30346 0xabc06b8bcd015e 0x1ac015893d0c8e)) (q (w 0x3e400e802901e6 0x4bc034802f005a 0x166c6d4401d961e 0x12e455c401d803a) (w 0xb400e834b0c72 0xa62b88514803b 0xb400e84b909dd 0x79c08f8a6e803b)))) (q (q (q (w 0x79c27b803480d3 0x1de431f8028806b 0x1aac1f78069006a 0x29544f6807107a6) (w 0x1c1472e8adf0dd2 0x1dec01d8cd70982 0x7400b8cff0e46 0x3e401580f3127a)) (q (w 0x18b4016802f0022 0x8642e8401d80d6 0x2b9c00e841b04aa 0x2d142c2401d803a) (w 0xa610b80671842 0x1c1a016c415016d 0x60c36686ad02d6 0x349419787ea805f))) (q (q (w 0xf8c37f8012806b 0x27ec2a1406987aa 0x2be11c83fc8157 0x1dac074860b0025) (w 0x2c54036823b02ba 0x1aaa05bc0af073a 0x96c191411f8796 0x6be05e848c8347)) (q (w 0x1784035811b0051 0x37450441e981fe 0x7be3c087171966 0x842101c5e10f79) (w 0x4c40f587810236 0x18343b541eb8252 0x285c03641eb83d6 0x92c6438211817a))))) (q (q (q (q (w 0x163a065c1310196 0x1fac20a82378de6 0x1e041508a170236 0xd3c065876b0262) (w 0x2f40988a1700da 0x46c04982028477 0x8ec065876b0e2e 0x1f1c25586ba8197)) (q (w 0x1c5c740816902ca 0x4a406581658dee 0x182c6ee87bc8197 0x1c5c08d81eb00aa) (w 0x32e09481650196 0x7ae37b81651425 0xb8c101c0cb09dd 0x1b6c0e282248477))) (q (q (w 0x9563e381750f7a 0x80a15dc0bd0a09 0x18343f542e3819a 0x1faa036c06d0653) (w 0x7ac38b432f8c16 0x336066897283d7 0x2f438b8b3f1551 0x1c5c59f8db88723)) (q (w 0x13c42c18632877b 0x32c17183590196 0xf2e0658cd88783 0xd4a0f7cbe103dd) (w 0x1b6a1f5c0cb05c6 0x159c1e980c11cae 0x2f454280d70f7a 0x994708871702ca)))) (q (q (q (w 0xf041bb837506e2 0xf2c3d7823b0196 0x80c245848f07d6 0x8ec10880c185c6) (w 0x18343f582108407 0x84606083cb0476 0x8ca052c0a505b1 0x63c0a280a518a2)) (q (w 0x7ac44b800901a2 0x2606087810196 0x14e40ca813f0f25 0x1b6c0f7876b0542) (w 0x8443b580e90012 0x8ec06087810196 0x892004c7bd0e2e 0x1dac15a8525085e))) (q (q (w 0x9240b7879300aa 0x1c5c3d786db04aa 0x122c1e940a58f8e 0x1faa065c4ef0ace) (w 0x4fe36283cb0bfe 0x5d40ae842f0569 0x12b20a2c0bd01d2 0x3a415a81eb885a)) (q (w 0xc7c18c8e1083df 0x5940c683ba8423 0x9f4129820f0422 0x1e4c0f781730d76) (w 0x1ebc0e6813f028a 0x2943e387bd0e2e 0x8ec0608a170012 0xf2c1018dcd01ae))))))))) (q (q (q (q (q (q (q (q (w 0xa8407482dd017a 0x3043de87170f02 0x1daa004c0bd0476 0x285c1e5800900da) (w 0x2605e823b0182 0xf2c004832f0405 0x1b605e86ee8013 0xff2052c18f0a1d)) (q (w 0x2f40ac413f817a 0x56605e8244828b 0x91a0b2c0bd0485 0x2f41564203817a) (w 0x84605e865a841f 0x56a0aec0bd02b9 0x2f40af415b817a 0x8ce05e82da82bf))) (q (q (w 0xb5a11dc0bd0641 0x2f416e4243817a 0x91e05e89f8848b 0x2a6a124c0bd0dc5) (w 0x2f466a4255817a 0xab60f3866284cb 0x35a000c1e70001 0x79c5a140d7817a)) (q (w 0xb5e05e89e4856b 0x6a216cc0bd1235 0x2f46b941a9817a 0x2ee0f380ba85b7) (w 0x28b20f3c1e70cb9 0x2f44e542dd817a 0xc8605e8dc285c7 0x2e6a197c0bd0681)))) (q (q (q (w 0x2f41e84341817a 0xf4605e86348783 0x136a0dbc0bd036d 0x2f426e43eb817a) (w 0xf7e05e83de87df 0x3bda0abc0bd02ad 0x2f428b43fd817a 0x8d605e8234880f)) (q (w 0x14c2206c0bd0819 0x2f42124413817a 0x10b605e85e2884b 0xd21c7c0bd071d) (w 0x2f40574035817a 0x2de05e80b6815f 0x51205ecc4d01ad 0x224349442f8236))) (q (q (w 0xc4641283108113 0xf4221cc5a5089d 0x169421b43d180aa 0x10f63018a38886f) (w 0x2a0a227c5a50449 0x842234c1890d6e 0xbf40a2447184b6 0x129e0748ab0891b)) (q (w 0x57a254c34f03f9 0x174468244b580de 0x19bc0298059082e 0x12e6228822480b3) (w 0x16422385551299 0x14e20b866f00a6 0x6d40298d8b13b9 0x89202ccb5700a6))))) (q (q (q (q (w 0x9042774417802e 0x165c02e804a898b 0x46c12a404b88b2 0x136e035815a80bb) (w 0x89226ec8930449 0x1d3c11244f79182 0x143e0418b688a0b 0x892289c64d05bd)) (q (w 0x22c3f58517813a 0x2f7a292c24b0c1a 0x256a294c8e30b52 0x46c27783498692) (w 0x894460846902b6 0x14306860f0a4a 0x1ac041808b0496 0x2e64207453180aa))) (q (q (w 0x14c401d895b116e 0x1412586030a4a 0xe2c1cb80068a4b 0xe5e0ef84e70b1a) (w 0x1a546098bff000d 0x20c02a8023072e 0x77c292821704a6 0x144c495841e89cf)) (q (w 0x139c17786030c1e 0x92c12983970d2a 0x20c0458525042e 0x77c00280550046) (w 0xadc0fb858485df 0x145c12542b784ae 0x1a5464a83290c1a 0x1433c8c19056e)))) (q (q (q (w 0x77c177825700aa 0x306400282b7116e 0xade0ef82ef0cf2 0xc02a843b0375) (w 0xe0c21e4003800a 0x3dc6c189e10b0a 0x1540b0802f0d82 0x18e42ca85168377)) (q (w 0x22dc04e87468653 0x183402a8329070e 0xbbc33c8c190826 0x22dc2c2432983be) (w 0x18e201ac7eb006a 0x118c2c188ed041a 0xc01a8445088e 0x306430681bb0652))) (q (q (w 0xac12b825b04b2 0x19e415b80f901e2 0xe12581df05de 0xcaa015c9c90aed) (w 0xeec4e485cd03fe 0x3e620a8058806b 0x9fc01a41bb9b22 0x224c42a8ad4806b)) (q (w 0x77e13e8257010e 0x230456a81db10bd 0x11c015420d9126 0x21c08281e303b6) (w 0xd2015c27d041a 0x1c5c23389c91c2a 0x83401584c90b46 0xc4402a827d03be)))))) (q (q (q (q (q (w 0x141c0b084df030a 0xae0b78187020a 0x1c5c233828f1a19 0x41426f81850e16) (w 0xac06b85a70b5a 0x1a4a015c50702de 0x662023c72b0b4a 0x5842008b7d0a56)) (q (w 0x1c5a082c507030a 0x39820c3c6bb02e6 0x6665be8885075a 0x141c0c2816102e6) (w 0x4140c385a701ae 0x61c2d380d70bb2 0x5fc2838185020a 0x76e2838189030f))) (q (q (w 0x77e3b881750e09 0x382106c98114c5 0x112c1ef42b78c16 0xca6035893c85df) (w 0x1daa10cc2191a0d 0x10fc107432b9bd2 0xf7e1508940872f 0x90a200c8b7169d)) (q (w 0xed412982f1039a 0x23dc1a2835b040a 0x9c40c441cd8542 0x28f42ec424384e6) (w 0xee413e824302fe 0x20f2121c161075a 0x1c12139c0f30062 0xac11243459c3a)))) (q (q (q (w 0xec09782c2876b 0xe740b08855076a 0xb0e02a8e5102de 0x39440b084b11195) (w 0x39bc64e42c38586 0x212406b43b5830a 0xed47338cf8883f 0x104a1dac1851ca2)) (q (w 0xed4161443d8662 0x62c283816102de 0x23436a418b8a0e 0xb0e6e68224811b) (w 0x146c23585430a31 0x30d402843b582c2 0x9dc73080518592 0x5ac1c083b9076e))) (q (q (w 0x62c0468161110a 0x22520b5c3b50ea6 0xee41db827700a2 0x1d4c0b58381110a) (w 0x340a028c161076a 0x14b4049416b86d6 0x23473387cb05fe 0xb2613e816b0ef2)) (q (w 0x1546ed8b4b1421 0x111630587c4876b 0x24c3e3843d0b46 0x5ac3bc82c9076a) (w 0xc44387827d01ba 0x4340b08051030a 0x1460c5808d00aa 0x11120b5c1610a15))))) (q (q (q (q (w 0x2efc11942c98b56 0x15421e80cf076b 0x11343bc42c98592 0x3740b582f10592) (w 0x15408681610e1e 0x14406b818b011a 0x2c0a1416b8a46 0x2192005c37900be)) (q (w 0x34b46fe800b018e 0x1d02063c2830512 0x1402a812f078a 0x34b41bc80c70126) (w 0x1614182890a46 0x31e06b80550769 0xbfc3e58425020d 0x1f1c0468055021a))) (q (q (w 0x62c3bc805101ae 0x10f406780c68513 0x169c00287790512 0x148c38787c701ba) (w 0x4340b0816b051e 0x35c0c5808d00aa 0x2ac28c400580a2 0x16002831102c2)) (q (w 0x1541d1845d02a1 0x61428c851b099e 0x160b080050ea6 0x12028c16110ce) (w 0x12046c16116ee 0x2902055c3811c56 0x4ac00540c781e6 0xc6406980c7037a)))) (q (q (q (w 0x2c2b48a868017 0x2ac141808d02c2 0xaa42dd400b800a 0x140058127001a) (w 0x2e0558283011a 0x50a093c0d30a65 0x49c0de805f025a 0x17e18c80d3018e)) (q (w 0x22445f884250125 0x14005805f018f 0x35c141808d02c2 0x31a005c0ab04fa) (w 0x35c005836b06f2 0x234055827d0506 0x22540b48d2c8017 0x5846b8405f946a))) (q (q (w 0x2c0028a7500be 0x394c1a740ab80a2 0x23402f40c787f6 0x2ac1bf80510016) (w 0xc640b08d368017 0x2d6c005c0050016 0x1a046c00500a2 0x2ae07985b9079e)) (q (w 0x140778c69001d 0x34e028800b1c7a 0xdf418f8deb10bd 0x4a400740ef9c7a) (w 0x44a093ce3d025a 0xdf405580d301de 0x2c71e800502c2 0xf4a069c08d00a2))))))) (q (q (q (q (q (q (w 0x44401c802111f6 0x3cc055806509aa 0x34c0a3814d024e 0x2c71e800502c2) (w 0x34b2010c08d00a2 0xa2c71e8285020a 0x1c693800e80cb 0x5840328b75001f)) (q (w 0x38f4002802101a2 0x295c04680510016 0x38f4046806502c2 0x1ad2010c0510016) (w 0x1c3c30587c51112 0x1f1c0058055021a 0x223a055c0510042 0x58405580d7058e))) (q (q (w 0x236028800b011a 0xedc1dc831f0355 0x234121802102c2 0x1440058e3d0702) (w 0x60454e4005800a 0x2e1c2d68413000a 0x2b4041808501ae 0x24c0b084d500c6)) (q (w 0x137c0c48031153a 0x241a005c0050322 0x1841e9800707c2 0x183c193402180c6) (w 0x8405a860103ee 0x9cc088811701aa 0x62407980310016 0x5840c884df153a)))) (q (q (q (w 0x2e8c3e2400b800a 0x1460ef87788043 0x1863608523005d 0x58401788670311) (w 0x148c3604063800a 0x14031803109be 0x219c002806080c7 0x3d4024406182c2)) (q (w 0xc9c0fb8c5901ae 0x9cc224860f0c02 0x3540aa860b022e 0x18c0b080f30222) (w 0x1840c48a9d09be 0x21ea031c00b000a 0x18426f80630996 0x902005c0050016))) (q (q (w 0x137c03184d50942 0x2e005800500c2 0x131a031c48f1b69 0x2a74005806318ce) (w 0x271454e4063800a 0x106c2634083800a 0x18c002800b0106 0xac673400580c2)) (q (w 0x18626680d68017 0x18e37481670e09 0x1f1a041c5a50825 0xa0406b408d87d6) (w 0x169400480468157 0x18b40318e16815b 0x5412240638076 0x2d613a80d6802b))))) (q (q (q (q (w 0x35a04cc09901ad 0x7a406b406780ce 0x8b417f88ea81a7 0x3ce260845101df) (w 0x3d63c685bf0e0d 0x38846e9837b169d 0x44629f82d8820b 0x13ea014c02901ad)) (q (w 0x35e46e941139046 0x3a1c27e86db1ca6 0x4ae0db80d6824f 0x1ea2096c06b02b9) (w 0x9c415c4143835e 0x313c06b414d80aa 0x754156867082d7 0x6460f586e48317))) (q (q (w 0x1aaa0d5c8b71129 0x2d443b441b79242 0x1d7c21f8d9a837b 0x77e46084b883ab) (w 0x1c1c4af832f0e2d 0x7ae476822483d3 0x422116c3eb0e2d 0x34007410984ea)) (q (w 0x1dac2d18768801f 0x23604687c48483 0x1da2121cb6d0449 0xe0c64042738b52) (w 0xa041b7424f849e 0x3a4026875e84eb 0xa0e16e86a8809b 0x624280010d15)))) (q (q (q (w 0xa166f384b11301 0x27a144c7b90d95 0x27e4018b870a3a 0xf02154c06b02bd) (w 0x182c12f42ad8b4a 0x4344468d9a8573 0xbfe25586da8593 0x113c3c443198402)) (q (w 0x2260458088864f 0xf4c4ad849b09dd 0x1d62197c3a71d42 0x8421b5c785085a) (w 0x165449f825b05d6 0x37445f84211874e 0x84411488b7050e 0x2d3c2a48c1e850f))) (q (q (w 0x35c14089b51862 0x46c47b875f02ae 0x18e424d835b09de 0xd741e9895b116e) (w 0xa1c31683a70b2a 0x4020abc60d0422 0x1dc0ad4101826e 0x1994080825503ce)) (q (w 0x83c1b2836304da 0xec374807780da 0x18343ac82e7089e 0x1de43c287230ef6) (w 0x4060ab87810eea 0x4de31682ad0fc1 0xad434581cb0bad 0x31a424186930022)))))) (q (q (q (q (q (w 0x18b408d8be109de 0xada008c0090e6a 0xcac3b580110bc2 0x55c306844f0a76) (w 0xada0e5c1010c5a 0x1ecc306875f081a 0x18b40ab81cb0f5e 0x10743d441cb8202)) (q (w 0x55c08081cb0f8e 0x99c6c684e48203 0x55e2d2844b1c66 0x13c2080c101019d) (w 0x16840dd41cb93d2 0x2da108c10103cf 0x1c7401d80d70846 0x14c20a8059026a))) (q (q (w 0x33c080860d0422 0x4062ca8388816f 0x1d6c30581cb01c1 0x8920e5c0b70c1a) (w 0x38425f80e90322 0x385c306875b0c16 0x2dc3c4878d0f2e 0x10540e540b7819e)) (q (w 0x30c02240b7816e 0x103c66b85c911fa 0x4e44de819f070e 0x126c251847509de) (w 0x256c45b86390a2a 0x5242ca84ff0202 0x30e3a88d9a808b 0x1163068045016d)))) (q (q (q (w 0x4de3d981370f09 0x11020c8c44f0ed5 0x1aac25586cb01de 0x1d642d280e913a2) (w 0x6420e5c7750f02 0x169400841918c5a 0x64415083c10bc2 0x182c07081cb0c5a)) (q (w 0x1834022853b026e 0x3840e581d5016e 0x183402281370c16 0x32ba008c0cf016e) (w 0x16f42788135165a 0x11602984150a32 0xf9c08d84db088d 0x4420a805909e2))) (q (q (w 0x4de50986ea8023 0x4da061c0c30eb5 0x1e4a09bc7710a3a 0x30c09b8191889e) (w 0x1d6c30580e101d2 0x1dc405b8e170c1a 0x30e06780110f12 0x169c09bce170449)) (q (w 0x14f43c980d7059e 0x1ca40dd8d950e3a 0x10540298b5709da 0x4605b80110186) (w 0x144213860d0591 0x2de0088175000a 0xe62061c4670375 0x1054409805905f2))))) (q (q (q (q (w 0x2de05b80ce8397 0x7560b0833b08d1 0x84674e80830401 0x14bc40180830db5) (w 0x25c0ea816d0422 0x35a041c0b70022 0xc643558211858a 0x6ec02c84650e3a)) (q (w 0x5c40318083082a 0x4405b81d502da 0x37841d44083819e 0x16740c488b71bce) (w 0x1e240c880110106 0x72c00880630106 0x62426f800502c2 0x1e4a05bc0cf0022))) (q (q (w 0x18c05b81d5064e 0x8420c8c0110106 0x64420a80590e3a 0x7543c9877100c6) (w 0x33c0418011016e 0x20e04980e08023 0x35c13382ff132d 0x2945b8802e816f)) (q (w 0x143c51540a582c2 0x1d643a789a903c2 0x6463ba87850ef2 0xccc66b825b065d) (w 0x2d640e489a910b6 0x183c31682251d12 0x31640d841c98022 0x13bc13d84790252)))) (q (q (q (w 0xf2424d85810a6a 0x724080895b116e 0x8645f18949074e 0x441a785270b2a) (w 0x1da4153875e8363 0x102c0c8862d0362 0xd3c2ca85270b0e 0x10b43c241918022)) (q (w 0x6fc5ac41b18322 0x22dc2c0820704f6 0x149c4a481b10c5a 0x6441148011069e) (w 0x441a782628323 0xf6c01941918322 0x6c667f82248067 0xd3c04e815701ad))) (q (q (w 0x1da0abc7810eea 0x1ba40ab875905ce 0x6c43ba82250076 0x6443c087230ef6) (w 0xec09a40778022 0x1dc0298415044a 0x3843628d3880ef 0x24f448284ed07aa)) (q (w 0x14c1e580890d26 0x84c03b4089882a 0x55e109877880ef 0xd6c053407780ee) (w 0x13b4240849d0666 0xb44221825b19ae 0x36440458d8f09e2 0x10542c38b0d1352)))))))) (q (q (q (q (q (q (q (w 0x85402c40a7869e 0x904044840d01c2 0x23b43f88643014e 0x277c3f5841511ba) (w 0x1de0c8801100ee 0x2d62044c8dd0449 0xe9c2b082251316 0x2240088cff00ee)) (q (w 0x1b62044c01119fe 0x13ba053c6f50a3a 0x4041c3849b0272 0x14646e9895b116e) (w 0x149c1d38be30ac2 0x40603b8011069e 0x11208ac5570229 0xd3c51081398b8e))) (q (q (w 0x4408082250fd6 0x2ef41c3410180ee 0x64645b8dd3137a 0x17ac31688e70809) (w 0x201c35541b18c6e 0x1dd41ad81b10956 0x157c31684a10272 0x47a0d8cce3142e)) (q (w 0xc1404e84ab016e 0x6c411d82e711ce 0x1dd40c88a170abe 0xec67184a10272) (w 0x4404481010c5a 0x9ec1d4407780ee 0x27603b81368113 0xd3c04e82631cf5)))) (q (q (q (w 0x385c12180770022 0xc2a03bc01100ee 0x15c428d409d85ea 0x1dc12540b78326) (w 0x1b2c03a81b68203 0x105455d83af0eea 0x13bc24184f113da 0x1e042af8e030ef2)) (q (w 0x384080875906d6 0x443c2877f0126 0xeba03ac11b00ee 0x1a0a08fc9ed1d42) (w 0x16544ad86390556 0x2f7c49d86f6826f 0x6de07480828363 0x1eca0e4c91113e1))) (q (q (w 0x1dbc20a80e91dba 0x331437241cb8fba 0x105425f8342840f 0x297403f87628423) (w 0x120c07081cb0422 0x72427784f1098a 0x1d409083390202 0x1dc008811b044a)) (q (w 0x7262f080e080eb 0x1b944c284490a69 0x12ac35c41cb9352 0x13b2108c7c50db2) (w 0xdbc2a78ba1026e 0x16541b98ea11a1a 0x1342d08c90842b 0x51210cc09301c2))))) (q (q (q (q (w 0x24c0e44243809a 0x90a12ac76f0393 0x11240dd424380ee 0x115c09c42638dca) (w 0xa1c1318762850f 0x384121814501d2 0x1d400882550126 0x15ca03ac0770202)) (q (w 0x79c5ac424386e6 0x9cc21f425591ba 0xb94132427385f6 0xaae140885c854f) (w 0x9cc156c2eb0475 0x4403a82550496 0x277a139c1e700ee 0x24c070828704c6))) (q (q (w 0x1d412a82730fd6 0x22203ac0770022 0x47c27781371bce 0x46c09086eb049e) (w 0x8640a240898ee2 0x1dc26b80890202 0x1b94041408980ea 0x1dc04481d10107)) (q (w 0x22603a878d0f2e 0x362c070843b1b0d 0x105466c811b08de 0x1d403b808900a6) (w 0x1ab403882d68113 0x1bac0c781930d9a 0x40608d81210a72 0x1ab425582470d99)))) (q (q (q (w 0x384080822514c2 0x1dc3c487710126 0x21ca080c0750112 0x135c2158c9109ea) (w 0x4dc73d8100826f 0x1d403b80110112 0x27c2d480a680eb 0x1de0b681670fd6)) (q (w 0x2260d084ab1ad1 0x1654493837302a9 0x5ec0788bbe813f 0x9e40fb80d7022e) (w 0x12f424184ef0276 0xc40b084ad095e 0x841eb818909be 0x18da018c005084e))) (q (q (w 0x120c277813d15d6 0x191450584bd18de 0x137c0b080db009a 0xeac63484c70312) (w 0x29e00284270b3a 0x10cc2058ed909d9 0xf5c05380310892 0x8400284270f52)) (q (w 0xeac63484c71606 0x34b404f87c70ff2 0x6242ce84b109a6 0x1d40ba822500c6) (w 0xb3c2cf40318022 0x62401888130376 0xc603a822500c6 0x21f4053c45f02a5)))))) (q (q (q (q (q (w 0x278428c8ca907a6 0x3c603181610a36 0x112440182cf1051 0x58428d84ab016e) (w 0x4062ce8005084e 0x84403181d501e2 0x5b40ba82250062 0x294008807502e2)) (q (w 0xc603a859d0062 0x16ac2338d8501ad 0x840c489df1d12 0x1fc464a82008043) (w 0x1dc04481d50b46 0x440ba80310042 0x27c1d4402180ea 0x1e42018cde70962))) (q (q (w 0x10da03bc7891c4a 0x1e4c0e88077029e 0x27bc11280630062 0x624008859d0f12) (w 0x109c01087970f1a 0x3242018c075000a 0x135c03bc4f50b3e 0x624018822500c6)) (q (w 0x29ca018c02100ea 0x125405d4089814e 0x112425e808907a6 0x18c28d89e10a32) (w 0x109c0b08789044a 0x443c88727000a 0x29401880750042 0xc603a859d0062)))) (q (q (q (w 0x146c059869d0f19 0x35c043828116d2 0x39ec2d5846908ce 0x1e5c3c8803116da) (w 0x4403a81610042 0x83a018c4170043 0x1b4203ac2f704da 0x84c3ba40a58aca)) (q (w 0x1654586893e814f 0x7b40d3818a8167 0x3c600e815c8177 0x45e29c819d0d55) (w 0x8941af80ef0d95 0x182c07082130f0a 0x14e2077c0550596 0x3bc0674137832a))) (q (q (w 0x2dec2bb40ef882e 0x65c1d6888704fa 0x4f607781568277 0x2eba0a7c0e9056d) (w 0xb7407981270276 0x15430580e104be 0x84c11280bd0f0a 0x29c077813d029e)) (q (w 0x6340cc40a7819e 0x2ec12240bd8d3e 0x2ee150852d0246 0x1541658417014d) (w 0xca40ae40a7819e 0x4e2077c0a707c6 0x3ce112843107ca 0x3cc112826319fd))))) (q (q (q (q (w 0x53c07780e1014e 0x33c02a82cb082e 0xbf421a86e6814f 0x3be02a815d1542) (w 0x1dbc079c26301c1 0x17466c412380aa 0x176070812301d2 0x23240738421093d)) (q (w 0x39e02a8b330ec6 0x39c091c9e919b1 0x17607080a700ba 0x159c2e384610269) (w 0x14c20a82630ef2 0x1743c280cf01c2 0x8fc122405d8c16 0x1d7c07482a101fe))) (q (q (w 0x922073c0550b5a 0x38c437386a90242 0x49e02a8435172e 0x2d341f4894b0209) (w 0x49c17e82831ace 0x1d7c1e6804f04fe 0x2ea027c50700aa 0x542f080bb824a)) (q (w 0x3a4150853b01fe 0x13c053805d01ce 0x17405380e701ae 0x97c0f7404f81c2) (w 0x141c02787750eb2 0x38402e80a700aa 0x39e0cd85c4809f 0x88c3b580ef01ad)))) (q (q (q (w 0x1d8c07e85a50b5a 0x3be02a8b330ebe 0x1ea407383df0da1 0x3f62d68dcd0f66) (w 0x4163d485a50f8d 0x3a415080150175 0x3bc07e80ff0bc2 0x154427c401581c2)) (q (w 0x1ac03882570d56 0x1e0406b827f01fe 0x1d643bc85a50b5a 0x15402780150eea) (w 0x38402e80a70a76 0x13e1b38774802b 0x17fc067860b0029 0x33640428862802b))) (q (q (w 0x5cc3558069127a 0x43415c8779068a 0x159c2e3851880bb 0x172034c00502c2) (w 0x21422a405d8426 0xf2c3e38693030e 0x14c034805d0b4e 0x17fc06b801500aa)) (q (w 0x9c4117800e80bb 0x5841dd827704fa 0x105438e805880d3 0x4a429c405980ba) (w 0x3c13e857680bb 0x5844428b7d075a 0x21602c821a801f 0x29e3bc84130689))))))) (q (q (w 0x16400a8dcd010a 0x144409d86aa8177 0x54109877902e6 0x1bb400786d081df) (w 0x164c02380090b4a 0x5a40b7827d169a 0x540778105030e 0x2605d80d700b2)) (w 0x397205dc0590585 0xec374835f02c6 0x21400480150176 0x21602c8dcd082e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4206303523861793161222),(1,123707340480647),(2,1761313),(3,98967590600839),(4,72544072581552236181479455),(5,8265069147571167174681),(6,98967590600851),(7,8265010635967766405153),(8,1117019714067316767),(9,14362787926),(10,1040437629277175839),(11,16711630971),(12,15168258187),(14,118205755318287),(16,136352328269855),(18,15839084658),(20,102814673125422),(21,61029405171737),(22,118211392782450),(23,105563317993505),(24,105565599416351),(25,1085485721589481674),(26,614091104940895227216301129880),(29,102265118482547),(30,67707446821752297753010198),(32,72845455409661261185933454),(33,4169459615996366561327),(34,123709555335354),(35,8855364977177434046575),(36,118210385412143),(37,132505044361402),(38,62266542718666632633507863),(39,1080977172749738042),(40,1008911882129981473),(41,1695883),(42,1581239),(43,74961887160650264221007992),(44,72544072504991042516181023),(45,1116995523670302840),(46,123705796829331),(47,8264952087524081369121),(48,11677941863),(49,864793391291850785),(50,72846045642420125663625249),(51,102815679758382),(52,1008912431752536097),(54,544971293066715168),(57,1116995523670392952),(58,508942495712092192),(59,113809185423474),(61,14295728242),(63,123707273224246),(64,1040434330005020807),(65,6862733793653538029600),(66,72544072441936794677010463),(68,1679474),(70,1080990369439498336),(72,113261375783055),(73,1761394),(74,9150666050926625734753),(75,123707944304673),(76,106115422855214),(77,68009678281178252814803059),(78,1117025213839908978),(79,132502493732978),(80,1085493969134682295),(81,1117025213303406744),(82,9187455943089884610584),(83,8264979077781871083553),(85,132503030603822),(86,8855364972779118911567),(87,131956831371311),(88,8892393620045468876967),(89,8892348580202917789840),(90,132503030833198),(91,123709286490257),(94,7121231428708003414032),(96,131953945895024),(97,16174932113),(99,72844901912759059409608819),(101,963880281756033139),(102,12550824083),(103,1892466),(105,6899474126974610571295),(107,1425454),(112,14362820694),(113,64684246648808370759524366),(114,119309226369078),(115,132506252222617),(118,1017916332405285031),(120,7932653957673340100630),(121,7896138810933256134688),(122,74961665822243224925659200),(123,15101263905),(124,1695878),(125,9187451439489452302414),(127,391843406298734606),(128,557135284442334086037085413409),(129,950359589014364275),(131,2039922),(132,8892366574258851537069),(133,4169256924873861881881),(134,12214255649),(136,36574101684445491195469849),(137,69520835123296542182850585),(138,68009604453651418717520008),(139,8301904130162297356304),(140,534848433988481306033139097735),(142,14362878139),(143,132502963568754),(145,932292955312750623),(149,842208868204658720),(150,78617229123606),(154,111063157932170),(155,123708011421850),(156,123708951331002),(159,131956831797370),(160,123709622001779),(161,1008919574416777312),(162,17594266632214),(164,16175079584),(165,3793251339715486237786613404139551),(166,126456790638765),(168,12953493618),(170,132505379938449),(172,495422350444249102),(173,17594266632206),(175,17044175241230),(178,495422350444281870),(181,124258371461166),(187,74962256289207965280682014),(188,1049437680969285774),(190,963884132261617799),(191,85771571437601),(192,13758849181),(193,83572547919905),(194,123155504037921),(195,869273900369584161),(196,123158188392481),(200,9150670554526857511068),(208,8486367044206531452959),(209,797199263834374224),(212,90069032106221259437998118),(213,132502695247902),(215,8188125263),(216,39881018510486675616896940574932959259),(217,98416089710726),(218,124804368777350),(219,837732206544936983),(220,134702389682331),(221,1704143),(222,1035941176207597622),(223,1085464275340238903),(225,1013393482733314071),(226,33551270554512859689377817),(227,16443531378),(228,6862702236016190939162),(229,337600155766162157794867645703721449087008),(230,477898054357129757973509759002),(231,129754922918058),(232,8855365002463449587776),(235,1080966727188471920),(237,79172287078433),(239,1035941176476065822),(240,824254950284402785),(242,100067571810419),(243,1974479),(244,5030631850959625753508387320234014),(245,1080990366889361466),(250,132502896615590),(254,124258706997422),(257,495421800352890894),(259,594273485251852517071418474528),(260,16174653554),(261,16712081601),(262,111062755410088),(264,1035883995830878224),(265,7718420539),(266,8892258487317636169842),(268,72844643640310032886915095),(270,1035941174194331672),(274,999534),(275,13758849199),(276,1974445),(277,4169428084752130891790),(278,131949583458334),(281,30790016876566),(282,126457662619695),(283,8338838115515615297562),(285,35738154893344),(288,1080990366620835894),(289,1085497267669631090),(293,1499250),(294,102816485367922),(295,132503299137650),(296,1099002567986659442),(303,9150593984536695742522),(304,8301904116418535981072),(305,932311649829445664),(306,72846488431799445993488416),(308,15235440754),(309,15235178610),(311,698121168188039223),(314,1085497266796880017),(322,1085492316041617522),(323,1035951623716331706),(324,56220658967262052693262391),(329,7896026175310087708686),(330,1080969475564880016),(331,6789194545579405934697),(334,58337312412496896646651934),(335,1117016413384679539),(337,37178785752499914044407826),(339,596758430023459518457370312736),(340,78617161973782),(341,1085497266461335697),(342,132495513681952),(343,102816082485383),(344,102816350888050),(345,819754100241612915),(349,131956832059514),(350,16443416690),(351,66528238829624),(352,66527433523256),(355,1008902535140999201),(359,14295916658),(360,13893181582),(363,391830761847857166),(364,544983387358937113),(365,355810761995796494),(367,963886882650996851),(368,4169401057656271274009),(369,67078330392679),(372,12013748338),(374,463901001410535466),(375,519968972712984417544630951950),(382,117659959230487),(387,508967238280806448),(388,1008920128266493985),(390,4169459615997977174063),(391,4169428079254035374094),(392,123155772538913),(393,211686776753012750),(394,1117019165787865203),(395,132502694854686),(397,16443400306),(398,7896026148918587023374),(400,508942495779258400),(401,508967238012370992),(402,1085466478256726191),(406,56220363535608104033181718),(407,1117025210551451763),(410,132503567720617),(411,16711688379),(413,132506251952273),(415,549472143847866410),(416,508933149326360590),(418,837755299107913761),(420,1085485172101628019),(422,869298094323687600),(423,15436898419),(431,1117016415599272051),(436,436897547735916576),(439,1085497266796888209),(441,15839436914),(450,16175087789),(452,136355281272947),(453,72844680538322124993282214),(454,508942495175229478),(455,927821796849270799),(456,72543149739887109530312736),(457,106114483224721),(458,1040437628540108969),(459,614080526249628192074428186656),(461,15503728827),(463,1085494517279621265),(464,111063224967282),(465,9150598476591183331485),(466,136355281313907),(469,10537295986),(470,869290946692645017),(472,508963937866612783),(478,72543150055152829489078304),(479,16175079625),(481,69520835506110756309753871),(483,119311374565491),(488,8301904116413368852534),(489,14228750536),(492,770172164820566063),(494,837732206746263575),(502,113257348980766),(503,8188207151),(504,131949046652958),(505,292766964349526048),(507,6936818044912748806259),(509,1085491767493902508),(510,355801414670401553),(512,1085467577298518070),(513,1040445325121503367),(515,131949582999582),(516,132506319282351),(523,16711630958),(524,8486434621845811880075),(527,869295893890867246),(531,14362001441),(532,5030631862445675805811126671048840),(534,1085434035012296736),(535,85214298890262),(538,1085473624813707417),(540,508966136822898705),(543,9150512907648506642489),(552,102262836715550),(553,7637762792865307517043),(555,1035951623716331725),(557,8265082711157211136016),(560,123709555220637),(566,7121231430357875826718),(568,97311141625888),(569,1121520016837656691),(571,614087780320789020779668578352),(574,1080987069898670224),(575,851280397144834163),(578,23757471843),(580,842273747041992818),(582,7896026202244900970522),(584,508966136890122288),(585,6899902032168378056819),(587,842273197487636595),(591,55011880442358691805782038),(592,1679475),(594,3914965620700810976649406358962193),(595,4243142982560062423071),(596,1035941726232363123),(597,15100747921),(600,12147990642),(602,211686226661654545),(604,102262299803678),(609,869297544567799922),(612,1035951069798907937),(614,8188125231),(616,126452024860702),(617,1417373),(618,119311441690777),(619,105562713768000),(620,941312800562167822),(621,78617229123610),(622,131955220758558),(623,123158188458017),(624,6899870498173819601010),(633,129757540212911),(634,14295883890),(635,126457662619678),(637,436896997308817433),(639,136355616858227),(640,391843957598109727),(641,1035941726029996062),(642,1035941176476123194),(644,13893034094),(646,8301904116411758010391),(648,837753100084658209),(649,594279228830492691171216851059),(654,132506251927705),(659,132506319274158),(660,8486430117694683340827),(662,517946396499173398),(667,4169432588351288385583),(668,15100805274),(670,123709286916303),(672,544997684231733304),(674,103916399427617),(678,118211661627592),(679,132506252378321),(681,136904298930380),(683,123709622419609),(684,136905037021384),(691,14362976371),(692,98968060395688),(693,123707608793245),(694,123705326968862),(695,96218878451854),(696,123709286916241),(699,810744701695393960),(700,869293696008708238),(701,842273747646120104),(702,123708749914265),(706,810744151738220686),(708,98967926169768),(709,58034195383254618657267743),(710,1085468127255675049),(713,96768768483467),(718,12886179873),(719,116562259992721),(728,136905372565582),(729,136905372737696),(730,14429667475),(732,869296444452053127),(734,123709555376335),(736,1103488024195801248),(739,14564319436),(743,132506252402848),(745,9187564042676491387087),(746,62679612252190),(778,436884901741330463),(784,105561304449071),(787,1022377595532795942),(799,15101272279),(815,69521130766660912129826958),(820,14794739135668052885538),(821,217711557623866),(822,219910580879418),(825,11031603344631304355874),(827,80273610948638),(828,102816082608270),(829,4464634545523806445655),(830,3837386685927263756335),(835,3252579),(842,1080969475833340048),(843,1116972981198831736),(864,105563586494497),(866,9150666047630171045977),(873,8855365002462174257199),(882,544988887064903712),(910,1040445326933483655),(914,837749804301860922),(916,864771402066083904),(917,927821796849270862),(923,16175087821),(926,1085494515534741673),(935,1035941176476033082),(936,1116998272919207993),(937,85772108693537),(939,1482931),(987,851247403742085146),(988,544983388365709337),(993,1080987069696835665),(998,1035926881885814886),(1013,131956832059503),(1015,4169428079254035619857),(1016,131956831797359),(1019,3800470679781707800623),(1020,9150621011627119288416),(1027,508963937799643153),(1028,292751570045681678),(1029,1080943081916342302),(1031,544971292731129894),(1032,752161617890566242),(1033,1720527),(1034,123708011618457),(1039,4464621008333423632416),(1041,1035941169831927838),(1043,1695771),(1051,129754184671371),(1057,16175087818),(1061,1085491219751624864),(1062,102816283861146),(1068,544997684567400496),(1075,123709487841433),(1089,819735405792378934),(1094,9150593972441799458873),(1097,131955220668446),(1098,98967590600734),(1101,1035945575999725768),(1102,106115422896282),(1105,1085473625686343855),(1110,124258706907275),(1115,1974453),(1120,126457662529566),(1121,85768417058849),(1126,127007485706375),(1127,102266863312926),(1133,4058499894839288782862),(1134,1117024664419237999),(1135,9150670557827942449320),(1136,8486511176441534398497),(1137,1035930179346415643),(1141,391843957598208031),(1142,1080990366889271354),(1166,15168037003),(1171,16174940329),(1181,4464621025927757422624),(1182,13893157006),(1185,15167774859),(1188,16175087786),(1192,958573),(1197,1999089),(1199,1116998272918429726),(1200,475423986523432632772171399199),(1202,247715023680618510),(1210,1933493),(1213,1998957),(1216,124806650757288),(1217,13893214378),(1221,132506252411087),(1224,16711852220),(1231,2914833287466285522966),(1234,15168258157),(1236,1035928528602734689),(1240,4464621033075992485936),(1242,132506654728361),(1251,13960339654),(1252,106115020226720),(1257,842273747645841542),(1263,1080990369439408224),(1264,15101141152),(1267,65289410679054060817121415),(1268,698105774689484831),(1270,1679514),(1273,6715263390866586460175),(1275,851278746333962378),(1282,1085497268139204777),(1284,265729972281491478),(1290,4464621008332886638617),(1295,851283145722814619),(1297,508966138500882511),(1298,131956831633519),(1304,4464621029226963197977),(1305,132506252337312),(1319,4464621031976145264719),(1324,114363102478471),(1330,355825057190502431),(1331,113259563843727),(1336,1035945575999725773),(1338,869298093518168209),(1341,132506319446221),(1346,102816284008602),(1348,136905372303390),(1350,534854175943384603354314457224),(1354,508942496047685664),(1358,123158188490785),(1359,123708816728209),(1362,508950193299922958),(1365,1654811),(1378,680011),(1380,792729753094414482),(1391,927843786075037774),(1393,106115422896298),(1395,1532043),(1396,106115422830746),(1400,124807254859944),(1406,2914833287466285522969),(1409,1117015865776078881),(1413,15839273117),(1414,1851597),(1415,1532077),(1419,614090803521236679886690058296),(1421,74962256289213461229142046),(1428,14564368591),(1430,16443416783),(1434,1080943079768596510),(1435,614090802119094909274379517982),(1437,1008919572671488015),(1439,1080977167783157775),(1442,102816485294234),(1444,12550750365),(1446,1040428282691068039),(1452,1117019165250486383),(1454,103366643802266),(1457,8486322025257252274310),(1459,896312544523829383),(1469,106115020095641),(1470,106115020071065),(1475,1008919579114192929),(1479,1040428282691272873),(1483,869296444452053046),(1484,136355885244596),(1498,15168299178),(1499,8855274904080005603375),(1500,4169459592354651783182),(1503,8486511180284925698087),(1507,15168282794),(1509,79170139185167),(1510,113259361722383),(1513,247725470450499606),(1515,34156212980569307139530766),(1516,1117025214175502509),(1517,106114214731921),(1519,927843788289327131),(1520,1080966175620202523),(1523,927847080649941007),(1528,837768498281513018),(1533,8375664084311025746090),(1538,111063292403859),(1540,842269899086971035),(1545,101716571013289),(1549,508942495779250208),(1556,4058576456583313965070),(1560,16175136944),(1567,102816485359770),(1574,355810211233259542),(1578,846779546028318867),(1585,1085466478122491934),(1588,1286283),(1591,463919145969926223),(1592,1085466478122246174),(1600,16376537276),(1602,463918595744325646),(1608,13960339598),(1620,1080981022584717456),(1624,15101263953),(1626,15503081502),(1631,3800466176732373311510),(1634,8855364996965891448886),(1638,932341341542989959),(1639,927841582420713487),(1643,102265051635847),(1644,1695898),(1661,292759816382890001),(1669,13557522589),(1670,16174940336),(1671,927840490828922958),(1673,3800421135787424604191),(1678,8486430115490425069607),(1682,126457662529583),(1688,963870386016215063),(1689,1008885483583037465),(1693,9150620988537844391975),(1710,355810761995763743),(1717,869298093920878737),(1719,9150688561780017922200),(1736,13960339591),(1749,16174915754),(1757,62266764079580672197779488),(1763,1085495067438227601),(1766,131955220668463),(1769,1974460),(1776,132506654679185),(1785,779210707002671249),(1788,815239504021635225),(1789,614087779435331775747003375647),(1795,9150512902143969075257),(1809,36573806509518714615291935),(1810,4464575989931483717654),(1811,124807523311784),(1822,123155772473377),(1824,111611772813446),(1828,6530642833789474390030),(1833,132506654875817),(1836,1720459),(1838,837753101829955608),(1841,8486367031562886520896),(1851,131953677680751),(1855,833229156942012438),(1860,1035951073422860384),(1864,8707800065326412341423),(1870,927847086018904097),(1872,16174882992),(1873,1080977166776803358),(1882,7600761203478323535903),(1883,8486322008206566809616),(1884,62264992867878327208501290),(1889,8855473083357954695207),(1899,463901001544753174),(1906,945816400256688142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c056805d1d69 0x9f42558b4d0b26 0x278423d404782c2 0x159c023805d8a36) (w 0x35c109800502c2 0x16400a8009010a 0x58404d8224808f 0x1640048047009e)) (q (w 0x152c4e34009802a 0x12d2023c4671b8e 0x76c27886b50236 0x3a420a81fd008e) (w 0x1540868005084e 0x2400a821301ae 0x12641be8118808f 0x32c27781470e56))) (q (q (w 0x354634800502c2 0x8f43db83b2809f 0x46c29684a705e2 0xe7c2b383d3009e) (w 0x61c0b4828f0dda 0x11c00587a90da2 0x1421380e902c2 0x16b402a810d0c5a)) (q (w 0x54004821301ae 0x2c73f80688017 0x109c02a810d01d2 0x29c005c015000a) (w 0x30c3ba4047802a 0x1aac06b80470b5a 0xd142888173001e 0x2400a800b0ef2)))) (q (q (q (w 0x11e0b081488017 0x52027c27f0399 0x260058009008e 0x109c074833d17a5) (w 0x24067400b800a 0x111c5b38b628013 0x245128224802b 0x2e6431b40478236)) (q (w 0x1b7c1c084ef16fa 0xa8411b40598df6 0x3ca042c415069e 0x41c46e80a78126) (w 0x2412087eb010a 0x89402389df00aa 0xb843d940478012 0x18da02cccd900b2))) (q (q (w 0x13bc1c080ad8636 0x16413181b10177 0x166070811b002e 0x24c02c80bb17c1) (w 0x484023862d0236 0x46c05d86f080b3 0x18b409080590177 0x2b44094059808e)) (q (w 0x98c10340ad8702 0x1d8c049876f01c2 0x18b400b80590392 0x2023c055008e) (w 0x197c12b4001835a 0x9f40438415127a 0x2411281870fd6 0x2409f8047000a))))) (q (q (q (q (w 0x38f202cc009011a 0xc7c188408d817a 0x1a44e483810aee 0x2f613e81611ad6) (w 0x240a6808d811a 0x32e023816f02e6 0x37e406aca750f99 0x132447183811be6)) (q (w 0x35c0058ed71d6e 0x58400481730196 0x434002842701d2 0xcf4023811b00aa) (w 0x18b409080bb00b2 0x3c71e40bb80b2 0x240a680bd030a 0x2f3416883d2817b))) (q (q (w 0x57c03d859b00d6 0x3a471e83811616 0x1540868005084e 0x18b405e80d70176) (w 0x352065c04700b2 0x1bd41c0815109a6 0x1caa06ac0090992 0x5442698a75000e)) (q (w 0x1bb41c083ab18d2 0x13d41e940ef8da2 0x1dc07740fd85a2 0x32c0af806b00fa) (w 0x109c074816902de 0x2ec02a810d000a 0x16431680bd01ae 0x116c07e4077808e)))) (q (q (q (w 0x1ac59d806f1922 0x2f406b807702be 0x3a402c862d0176 0x11c0028427021a) (w 0x21c020404780aa 0x10d410e404188ce 0xca02cc0090a52 0x2ca019c737082a)) (q (w 0x11c004834f04fe 0x374a037c11b19b2 0x10429480778702 0x11c13f805500de) (w 0x13ea037c2250012 0x2d640e287ad0222 0x38466c800900b2 0x89403781070126))) (q (q (w 0x11a02cc0470236 0x1640e48059009e 0x1be0d7875e80b3 0x6bc27884150ebd) (w 0x15408d80090ed2 0xcc03740bb80b2 0x1643b4804700aa 0x1be0048055069e)) (q (w 0x32e02a820b0629 0x1be004804700de 0x30c41bd84db02f1 0x15417e8b971146) (w 0x514004814d04fe 0x16405d806f0126 0x7f46924059808e 0x1641a7822501ae)))))) (q (q (q (q (q (w 0x3364692406f8012 0x2406b811b044a 0x1bc0db814500b2 0x2ee266876880df) (w 0x2402c806f01ae 0x3364744405980aa 0x164004811b044a 0x154027876280df)) (q (w 0x184037804700b2 0x13e00480590f8a 0x16402a81c90ec5 0x1b42027c04f00de) (w 0xb1c18f8041035e 0x5344e4857711c2 0x1540b0827f00d2 0x271c1fc889a80b3))) (q (q (w 0x61c69284671b8e 0x16406b8005044a 0x24023804f02de 0x34cc020814280d3) (w 0x1f1402a827f00b2 0x13c03487c500c2 0x47a027c0470012 0x13c316811b04fe)) (q (w 0x98c0264069808e 0x5c02a80e90ede 0x23a037c09301c2 0x5e413a811f19ae) (w 0x30c41bd8373106e 0x9fc2ca8dd300ee 0x1de00b800917b2 0x18b4034806f0289)))) (q (q (q (w 0x1340704069809e 0x1fdc5ef404d8126 0x2c2c29088e30dce 0x24c07085950a4e) (w 0x79c06b800900aa 0x1ba077c62d0242 0x1a407781450c5a 0x2ca034c047009e)) (q (w 0x9fc13a895b038e 0x862037c59506e6 0x2cec147815f0122 0x48403780d7042a) (w 0x16540f38b0b0de2 0x11c027862d00aa 0x245ec808c8123 0x5cc023804f002e))) (q (q (w 0x236048806902de 0x2c76b80d51d6d 0x13c3168009067a 0x109c074816902e6) (w 0x244034810d000a 0x2e04680d700aa 0x8544ba828f00c9 0x244034862d0b2a)) (q (w 0x196023804f011a 0x12c31682a901f9 0x434074800b00ca 0x2440348005084e) (w 0x2e02a8047009e 0x11e005800903d5 0x41c04980f30f09 0x1de400482250e9e))))) (q (q (q (q (w 0x164030404b8016 0x1dfc025816f008e 0x12e00587790012 0x1d3c025834f0065) (w 0x1543ac80e901c2 0x2c0048225008e 0xcc41381448067 0x2c00482250e9e)) (q (w 0x144400780608067 0x243bf8033068a 0x4d2019c00b0ef2 0xd3c01d88ad082a) (w 0x3a40708093008f 0x2c02a87590012 0x10bc016404b8066 0x12c023826301c2))) (q (q (w 0xcc00b87850ef2 0x10a2016c0090016 0x3640cb81c108fa 0xe42dc89e7151a) (w 0x121c25b83d30e4a 0xbbc58684b3091e 0xd3c01d801d123a 0x28c4365814d0c86)) (q (w 0x1e143c0802d0eea 0x243bf8033002e 0x3a407080db0ef2 0x24c02a800b0eb2) (w 0x1543ac80e901c2 0x3c418a40398016 0xcc00b800900aa 0x38412f8cbe808f)))) (q (q (q (w 0x1dd401c80470126 0x243bf8779005a 0xe60058033002e 0xf4c0cb803f1519) (w 0x13542478487176e 0x1dd425082ef0682 0xd3c01d801d03fa 0xcc3c086430ef2)) (q (w 0x1dfc01c80d703a6 0x3a407080db0012 0x1543ac80dd0d96 0xee00583dd0016) (w 0x190c01fc62703f9 0x11e3bf80d703a6 0xec0238c4d0ee9 0x5c3c287810abe))) (q (q (w 0x1d6401c80d70066 0x24005877f00aa 0x35c0e9803e8073 0x1e042af8643017a) (w 0x5c3c280090efe 0x2c01c80550eb2 0x38943ba403b8066 0x243bf803b0097)) (q (w 0x109c07480170f0a 0xe402a8759000a 0xe6019800b0ef2 0x2c02a81b70eb1) (w 0xee004802d0952 0x11c2ae8dc70659 0x2401680d70076 0x2c01980550eb2))))))) (q (q (q (q (q (q (w 0x2f6c46f402d8072 0x1654293827f0166 0x1b2c1ee8017069e 0x1543ac800901ba) (w 0x2c01680390066 0x102c26c8d0c8077 0x32c421827f003a 0x1dd4321834f0a4e)) (q (w 0xcc01c802d00ee 0x35a023c0090016 0x1dd401d8047133e 0x2c02a8759005a) (w 0x371c2ae803e805b 0x1d6406b81d30c86 0x3a4355804b00aa 0x5cc1a28511001e))) (q (q (w 0x1dfc0168005084e 0x1de402a87590012 0x2c01980170f0a 0x219c070400b8072) (w 0x2c07481c30a1a 0xb602a8759001f 0x1b2a019c4a10271 0x3f42be806b05ae)) (q (w 0xcc04980e108ae 0x45a01cc00b0012 0x39740a283fd0236 0xb400b800b06be) (w 0x2fc425289c8805b 0x66c25583ad0d56 0xee004877f0016 0xec07082890f09)))) (q (q (q (w 0x53404980e107ae 0x1543ac80090efe 0x1b2a01dc0170f0a 0x357457e8bb70956) (w 0xb401d80d703a6 0x23b411280390eea 0x2402a877f0eb2 0x18fc18a402d8016)) (q (w 0x15420a804508e6 0x89201cc0090016 0xbf4096403b8482 0x15422b857d01fa) (w 0x2c01c80930012 0x3c03f8134807f 0x3e005805300aa 0x116004803f0575))) (q (q (w 0x1540268415001d 0xb43168092801f 0x27a409b4047808a 0x1c4130404b8016) (w 0x4845ef80ff0a72 0x12e025800b0236 0x13b44fb857f04a1 0x18dc31982cf1cb2)) (q (w 0x14644f08d6f09d2 0x12c0a2404d8a72 0x18b4007804701c2 0xfe01f8045005a) (w 0x15401f807f093d 0xb4316800f0016 0x12c41d1400f808a 0x118c0dd402d80aa))))) (q (q (q (q (w 0x240058505007f 0xf443af4045801e 0x15417e81c30b9e 0x4dc294404781ce) (w 0x282400580090236 0xfc0228047044a 0x3b92022c00b001e 0x15342248adf003a)) (q (w 0x13fc28a81390196 0x2c00484a1077e 0x11400b8643001e 0x16540518242808f) (w 0x2c07380930097 0x11c0228017001e 0x2401c82ba801f 0x2c2d983148073))) (q (q (w 0x154007800502c2 0x171a01cc0390012 0x11e28c804588ae 0x140b0800b0012) (w 0x2415d804f801e 0x13b42c18a0480b3 0x153c0ff8c13059e 0xd41dd89c90aee)) (q (w 0x2402a827f029a 0x58400585b301ce 0x46c09b4035801e 0xcec5e6875312ca) (w 0x164073803501ae 0x109c07481610016 0x154007810d000a 0xb201ac04f0072)))) (q (q (q (w 0xb40264039820e 0x11c04d80170956 0x2c0078161000a 0x155a027c0350012) (w 0x3dc01c87530112 0x11c01a809b009e 0x2c0078161000a 0x7c42c240098012)) (q (w 0x95c2b7841f1392 0x2e11c808704fa 0x2438d8451014d 0x3e004870f002e) (w 0x17fc30580f30e35 0x1c3c38b85a30e2a 0x3c11281e70012 0x272419a8576801f))) (q (q (w 0xd6293827f0776 0xd201cc0090e05 0x240ef40358452 0x114426e4047801e) (w 0x3202027c00f0012 0xd471389810b82 0x13c01ac2291ca6 0x53414e4047808e)) (q (w 0x24751808280b3 0x18420b871a80c3 0x11c007870f07da 0x389c64040618012) (w 0xfec10a81c70516 0x184032c20900de 0xe2007c047001e 0x20c38d404780aa)))))) (q (q (q (q (q (w 0x3c00481971016 0x32d458d400f809e 0x13c007800900aa 0x13c00483f1082e) (w 0x3c004870e801f 0x18b40f38064801f 0x3c0048705044a 0x18672981aa809f)) (q (w 0x8a403081e71181 0x3e0278009001e 0xcc022c0930089 0x168c25c40338a32) (w 0x18638b8715009f 0x205402c40658012 0x24c07087ef01ae 0x2438a84ab0d46))) (q (q (w 0x164049804c80b3 0xcc3858065005a 0xa1a016c0090e2e 0x208c3dc40338126) (w 0x184019809301c2 0x1c6c016819b0d86 0x14c09a402d8012 0x9f406b4033882a)) (q (w 0x27413784ee809b 0x18e444a8b9906b6 0x165411488b712b6 0x13da02cc0090e0a) (w 0xfe00b8009007e 0x35a034c21701ad 0x78c06b406f8116 0x1de0ec80d680e3)))) (q (q (q (w 0x35a03fc25301ad 0x9fc06b408384f6 0x22e11c8290810f 0x1fc2046c25901ad) (w 0x9dc06b40918472 0x28e13c80d68137 0x35a053c2390529 0x2e3c06b40b384e2)) (q (w 0x32e63180d6817b 0x35a06acac901ad 0x19e406b40d99826 0x3762bc80d681b7) (w 0x35a073cc5501ad 0x302406b40ef97f6 0x3ce66680d681e3 0x149a07ece9101ad))) (q (q (w 0x163406b41058472 0x45e48e80d68223 0x35a08ccb5d01ad 0x75c06b411f950a) (w 0x49627980d68243 0x35a093c40901ad 0x100c06b41298e7a 0x4d611380d6825b)) (q (w 0x35a09bca1f01ad 0xc9406b41398716 0x4f627080d68277 0x35a09fc41901ad) (w 0x20406b4143855e 0x1ce03980d68103 0x35a02bc05701ad 0x7d406b405b80b6))))) (q (q (q (q (w 0x53e0f080d6829b 0x35a0a8c46d01ad 0x3b406b41098212 0x54e11c8e7681db) (w 0x31a0abc39501ad 0xc06b40c78472 0x5764da80d68007 0x35a0afc2390951)) (q (w 0x1c7406b40418082 0x5600a80d682c7 0x35a005c00b01ad 0x1421340d78556) (w 0x2f6c1c9820c82cf 0x2b4188817f16f6 0x1c3c032841502c2 0x542032c00f0012))) (q (q (w 0x2c2c188817f0cfa 0x1943858a230b22 0x1c5c2af816702c2 0x2438787150e36) (w 0x31c04f4065801e 0xc440bf805f02a2 0x8a42ca8b0b12ea 0x24387800f02c2)) (q (w 0x2c0ed405f80ca 0x1c540b085ab1182 0x3c02f8017044a 0x1b0a005c0090e1e) (w 0x8940ed802b02a2 0x3c004870f02c2 0x2c00480cf08a2 0x58401a84068057)))) (q (q (q (w 0x32d4228802b001e 0x32d2005c0090016 0x2c023400f8972 0x2ca423080328017) (w 0xae00581bb0a7a 0xb2019c2cf0b79 0x24007800b00b2 0xac449400f882e)) (q (w 0x2a004c00f0012 0x2c2007c00900b2 0x17fc01f402b8b32 0xe40058009001e) (w 0x24c386400980aa 0x1c5c0278541097e 0x257c38a871b0e1e 0x2e16980090042))) (q (q (w 0x1c1c06b81890859 0x2304109400f8b2a 0x1c141a78105001e 0x2c00480210e36) (w 0x93c06581be801f 0x93c638836e805b 0x1c1c38788c30312 0x1c1c1b9842d0b2a)) (q (w 0x1c6c005800f0b2a 0x1882005c0090042 0x10b4116400f8122 0x8401ac7070e2a) (w 0x2cd419040398012 0x18dc37082bd016e 0x1c5c11d835b06c2 0xfc0168190807f)))))))) (q (q (q (q (q (q (q (w 0x1c14005803908a2 0x24010895f0e0e 0xb8c38a402d85a6 0x89451988c08073) (w 0xe60b080390e2e 0x2784080808908f5 0x18c0a4851b050e 0x1401c8643008f)) (q (w 0x1c54005802d02c2 0x642016c0090042 0xfc082809d050a 0x1c14005803508a2) (w 0xb4169895f0e0e 0x133201ac0090042 0xd40b08005008e 0x8438a802d0b56))) (q (q (w 0x204a005c00b0012 0x2c38d402d8066 0x105c005c0090042 0x105455580848067) (w 0x23b401ac00b002e 0x41c00540398fd6 0x1b02019c0330072 0x138c2a9802f153e)) (q (w 0x27a4009403981ee 0x104407e85ca807f 0x2a023c59708b2 0x48c009404f8c02) (w 0x1c1402782d300b3 0xd60058107006a 0x57c0c480ab0081 0xd400482d30066)))) (q (q (q (w 0x174a01ac00b020e 0xcc01a800b08c6 0x1c143a78030806b 0x17dc64040318012) (w 0xcfc041858906b6 0x25242ac82051d42 0xd3c15087370b2a 0xd400580170062)) (q (w 0x8d400581070066 0x2e0058017006a 0xc600480110e09 0x1c6c38784bf03d1) (w 0x2c10980308067 0x10540b180f88063 0x11441128893006b 0x106004800b0022))) (q (q (w 0x1c1c027c42d0e35 0x17e004800b0022 0x44114815d0355 0x10602080090016) (w 0x10438b845107dd 0x18e004800b0022 0x159c032c5c71315 0x17c03140858c16)) (q (w 0x146004805080bf 0x16b40c480c3170d 0x10403180510426 0x1c2a028c00900be) (w 0x14401885ad010a 0x24005801100c6 0x17fc00580cf0082 0x34416f400b8016))))) (q (q (q (q (w 0x462778147093a 0x182018c2cf09dd 0xea020c0090042 0xfc4284403b8016) (w 0x24010800b0e06 0x183438140418082 0x2401080518016 0xea020c04100bf)) (q (w 0x1043018041002e 0x11c2d84035806a 0xd438180210856 0x72a01dc00b0012) (w 0x1c6c4d4806f0b2a 0xec01a860f01c2 0x282020c0090042 0x84020870f08c6))) (q (q (w 0x180c01d80350012 0x183401d40418076 0x26a4387403b8082 0x155c0c140418612) (w 0x118c19d884b14e2 0x58438d87070082 0xec0868035000a 0x183400480210016)) (q (w 0x180c005803b021a 0xd6005803b021a 0xd400585030e05 0x8402880090042) (w 0x17fc05d403b8012 0xec0058017006a 0x1a8a00bc03b0c06 0xd63858bcd154a)))) (q (q (q (w 0x89400588cf0e05 0x2401080171182 0x2c0de400980be 0x22005c603002e) (w 0x17fc004800b082e 0x2e19880098012 0x2ba457180c903c9 0x288c3c440178012)) (q (w 0x1e4c3cb878d1cc6 0x163c2c88415002e 0x24034834f024a 0x24049811c8043) (w 0x23424288108077 0x1e4426b86870abe 0xec33587930f2e 0x894005800900d2))) (q (q (w 0x7440d140218042 0x2540a780f300fe 0x1e5c3c687910abe 0x1a401080550242) (w 0x381c09540218012 0x56a023c0090083 0x46c0098051803a 0x30438b849301a6)) (q (w 0x17e00480690ed6 0x2a74527888d0255 0xc1a030c009073a 0x1f2c078844b04b6) (w 0x17c023806100ae 0x16442c78415044a 0xd3c5a48a9d024a 0x24010839d00d2)))))) (q (q (q (q (q (w 0x1f7417d812a808f 0x2d2454e80470ed2 0x24010839d00d2 0x5ac03781b4808f) (w 0x4fc20a80150742 0x10400ac00900d2 0x34c3de40418012 0x243b580930e2e)) (q (w 0x4c25f836880af 0x4a02fc44b0126 0x1c3c030c09301a6 0x1c6a031c0090ec6) (w 0x15c02f876f00c2 0x2a7402080630012 0x841ce80691692 0x482010c009008e))) (q (q (w 0xd3c092859110b2 0x112c24840418012 0x96c02087c50f5a 0x36c03f841500b6) (w 0x494076858f0b22 0x840908069069e 0x86010824b0012 0x5ac1a7824b0029)) (q (w 0x1c1a00ac009082a 0x106004875b01a6 0x11e00480cd03c9 0xd641ad8471026d) (w 0x4c020804706a2 0x2d2400b8a9d0c02 0x543f5802100d2 0x1fac01081070012)))) (q (q (q (w 0x1fac0108603002a 0xcdc0044021802a 0x17e15280088083 0x22030c24d0011) (w 0x1a4004406386e2 0x1be099800880d3 0x22042c1310011 0xd440044095825e)) (q (w 0x2861aa8008813f 0x22056c3570011 0xddc00440b186a6 0x3061ac80088177) (w 0x22061c36d0011 0xd1c00440c78562 0x32e1ba80088193 0xa8a066c34b0011))) (q (q (w 0x2b9c00440d18016 0x35e005866c81a7 0x22070c3a10011 0x2ba400440f3961e) (w 0x36e06d800881ef 0x2207ec57b0011 0x2c0d44101980a 0x41661f80088017)) (q (w 0x22073c0e70011 0x2b8c00440ef81de 0x3c607880088243 0x22095cd0b0011) (w 0xfdc004412f8912 0x46608c80088263 0x2208fc11f0011 0x4940044133839e))))) (q (q (q (q (w 0x49e0938008824b 0x22033c0670011 0x4d400440998132 0x4fe5788008826b) (w 0x2209bc1370011 0x124c00441398272 0x5260b58008828f 0x220a5c14b0011)) (q (w 0x15ac004414f892e 0x5762a2800882a3 0x220afc4c30011 0x4f40044163913a) (w 0x5a60be8008827b 0x220a1c1430011 0x204004411d823a 0x1ce03980088103))) (q (q (w 0x220b5cb450011 0x424004405b80b6 0x5b60c080088213 0x220b7c39b0011) (w 0x274c00440ed81da 0xa6014800882e3 0x1502004c84d0011 0x1c5438d895f097e)) (q (w 0xd3c09341738e2e 0x4fc4a441798042 0x30409b8083027f 0x9a400c4137813e) (w 0x1dc09e8e411cb2 0x4ec2b4807f01aa 0x5e409b8061018e 0x6603480210212)))) (q (q (q (w 0x4bc09c834f01d9 0x27a030c069023e 0x3c405a80fd027e 0x84034811100c2) (w 0x388c3c840198032 0x863cb875b0f12 0x18600680cb01cd 0xc5403485b5028d)) (q (w 0x3964134811680ef 0x32e174811e818f 0xd34159407780ee 0x8c25d40e788fe) (w 0xa641fa80671c82 0x145428c80a908f6 0x49c00b83150c7e 0x2f1c2c780150032))) (q (q (w 0x13ac1a781250462 0x2141a7858f01e2 0x1fa00bc07700d2 0x1232011c1f903e6) (w 0xc1c22485150aae 0x27c0dc863680cf 0x1c544d8871a80ff 0x15c012859100ce)) (q (w 0x46c00c80930112 0x96c00a87eb002e 0x9603b806901e2 0x145428d8557033d) (w 0x36ac04a81250b86 0x1a407880ab010e 0x6c00f80da80af 0x208c3dc86c28037))))))) (q (q (q (q (q (q (w 0xbf40a287030e36 0x50c166801b022a 0x9ac0da8981013e 0x36ac041805701de) (w 0x46c037808501e2 0x424034801500ee 0x6401280930026 0x1c0474017802e)) (q (w 0x26c059815f01ba 0x254078859d009a 0x5418a80cb018e 0x1e0348017000a) (w 0x11c08f40178082 0xa6406c862a803f 0x18c4054847b07fe 0x8c403f85150a32))) (q (q (w 0x2f1c09280d50aa6 0x6400a808500d2 0x7c1a78017000e 0xd3c00c801f00ae) (w 0x250a003c007020e 0x47c0978171069e 0x1c00c80030052 0x162c0ad401780d2)) (q (w 0x2140378677071e 0x640018055012a 0x5c08d8015000e 0x13bc24583888007) (w 0x260048096800f 0x1dac3c9806d0fc1 0x5e087802e802b 0x5ac0a380990019)))) (q (q (q (w 0x36034800302ae 0x69408780e301e9 0x1c1a00cc0130066 0x146407288eb00da) (w 0x6408a8751033e 0x114c30589830026 0x36401180a314ce 0xc05d8061017a)) (q (w 0x1ac039800d0536 0x5ac08c835b0052 0x1a40a380c5017e 0x5ac2b44019823e) (w 0x7e034811f029e 0x28c05f80c5002d 0x2f406c80230566 0x640b0801f0382))) (q (q (w 0x1a408f8003001a 0x532006c003019e 0x5ac2b4813b0056 0xc0068129023e) (w 0x6d40a4400d80d2 0x4b420a808500de 0x5e034800d0006 0x5bc1ad806d0e51)) (q (w 0x1a5c44181b3013e 0x1bc04280690006 0x1b43c64019801a 0x7e3e186e50ec6) (w 0x18cc1c484a30229 0x13b402e857f033e 0xd6c009801f0a26 0x7ec098855b0c16))))) (q (q (q (q (w 0x4d414c869501b2 0x21404a816f029e 0x50c040800d01e2 0x234013805b0036) (w 0x64001806900e2 0x4cc4c04017802e 0x3c405a89490b2a 0x1a400b8129001a)) (q (w 0x5bc00140178006 0x6404a859c8033 0xc0678017001a 0xc2ff80030c1a) (w 0x3622483228007 0x5e31c85830201 0x3dc0b182b30186 0x260048a9c8033))) (q (q (w 0x2ee2007c00f0005 0x24418a8049003a 0x54102800f0006 0xd6c06480bb0012) (w 0x2c400b82b28013 0xa004c0190012 0x36ec009400f815e 0x59417683c2802b)) (q (w 0x30a200bc267071a 0x207c001401b999e 0x34ec6ae87b2803f 0x40c060401f803e) (w 0x2a004c00909de 0x4a005c2210ce6 0xc4c07480238c02 0x2466c8be7004b)))) (q (q (q (w 0xc00c875b0e0e 0x81466c8016804f 0x5e00180270122 0x3ea014c8db0005) (w 0x42c014807d014a 0xa6001826713da 0x1f460d82d50625 0x5c5da80291a3a)) (q (w 0x2400c8091069e 0x3e001800f004e 0x2441028cd90035 0x3c001802704ce) (w 0x32146588762802f 0x1d7c66780230456 0x1da40728017176a 0xc004834f001e))) (q (q (w 0x9c13383d8801f 0xc00787030e2a 0xfcc1ad80a0801f 0x9c007800304ce) (w 0x336459f8024801f 0xc3b587170012 0x2ec008400f801e 0xe454e84df0023)) (q (w 0x3c00bc00502c2 0x374a004c0190012 0x79c692400f8186 0x660018009044a) (w 0x81418a8e490091 0xd3c0018949065e 0xc52011c6430037 0x8e0118025803a)))))) (q (q (q (q (q (w 0x3a84013c25b05b5 0x16542d88559040a 0xa639b80031292 0x8c014807d0b61) (w 0xd3c39b8003001e 0x2a24012801a8047 0xe143218023001e 0x261a780090032)) (q (w 0x1d5c4ba85830159 0x2600484f100c6 0x25242ca80cd0c71 0xc057834f001f) (w 0x39c09040198012 0x564101825b040a 0x14401f80088037 0x8e00480190236))) (q (q (w 0x6a012c00309a2 0x474012801d010a 0x1c540e985ab0012 0x2a5200dc0030046) (w 0x99c03a838d0016 0x3c38b8c1b05e6 0x16ac0e9801b0e0e 0x8c37e87110e2a)) (q (w 0x2e004834f0006 0x26443b182630edd 0x2ed42cf8465019a 0x333c4f98c910026) (w 0x640ad806b003a 0xd3c001800b0e06 0xc5a004c0090236 0x5bc3838229085a)))) (q (q (q (w 0x5bc3838b370012 0x242ff80030012 0x6646680f88017 0x2c004860b0639) (w 0x18c6f08d0e8037 0x6c03e8bcd1ba6 0x8a400580090006 0x8e3058008803b)) (q (w 0x1f45f386d3072d 0x2c004816f0036 0x2200dc003003a 0x6e00d801d8bfe) (w 0x62012cb2d12f5 0x6c00480ff00d6 0x2e00580230026 0xe2200ccc4d0005))) (q (q (w 0x10e42c885151952 0x81c3b184ab0d52 0x182c00988091a62 0x5bc3ad80e50ed6) (w 0xd2200dc75f0ede 0x56c08d84ef000e 0x249c20040078b2a 0x1a011c6e50892)) (q (w 0xc667801b0c16 0x2c00e80090e06 0x14f40128042800f 0x98c6c887630892) (w 0x1d6c00185a701f2 0x4c00e876f02de 0x2c00480070c16 0x240f3876a8013))))) (q (q (q (q (w 0x1834003c00b000e 0x2e30780068013 0x1e2a00dc603000d 0x1e243cb878d1276) (w 0x1644248401d8f26 0x112c1778b990c66 0x102c4d2402580fa 0x1ed41eb8a65061a)) (q (w 0x17c01287f90f8a 0xc133834f0296 0x11dc4a8867a804b 0x1eb43d487b30f4e) (w 0xc6e68267004a 0x31ba00ec055003a 0x1b143ec8d13158a 0xc00e87af0f7a))) (q (q (w 0x6c0058009000e 0x760018dcd044a 0x102c22483c70a29 0x1e2c012cd13190a) (w 0xc3c8878917ce 0x1452014c00700aa 0xec42c88449074a 0x1f043dd855f061a)) (q (w 0x29c14b402b84ce 0xbc42558037100e 0x37c60d86d90422 0xc03e85071012) (w 0x15a40ee802b004a 0x1f40a5805f02e2 0xae00180f300aa 0x1b440a0800d0a29)))) (q (q (q (w 0x1eb43d9855f142a 0x373401482670056 0x6c00580090006 0x3600e800701a6) (w 0x1ebc3de80250fb1 0x24001800d167e 0x3734112801d0016 0x24ec38d400d8006)) (q (w 0x1c307870d0c06 0x7600687170e16 0x208c361856d0069 0x1c6c307870d142a) (w 0x1c1c38b80090c06 0x1c3c001800700aa 0x1e2a006c00d003a 0x210c307840b1a26))) (q (q (w 0xd3c02a87890006 0x3400380550f22 0x814013401d8012 0xc4a4800f065e) (w 0xc1a7807d004b 0xa607e8104804f 0xa3475c402b9a1e 0xcbc102825b0056)) (q (w 0xe140138949001e 0xd3c00d800d000e 0x7400180091a4a 0xa340148c70803b) (w 0x3c012832f179a 0xc00e870b000e 0x241a783850036 0x1c284800d801a))))))))) (q (q (q (q (q (w 0x3c0a98006801f 0x1943e2401d8006 0xd3c3ee8a7b1352 0x3c2d5801b0012) (w 0x2c0b4801d0006 0x2a72003c00d000e 0x2601c8017012a 0x1b02005c0950021)) (q (w 0x58408e829f02a2 0x137a006c007000a 0x5840068a9d0016 0x1c0048007000a) (w 0x1c002811c8013 0x2608380078012 0x24a005c0070495 0x306c1de400d800e))) (q (q (w 0x137c3a88b17001f 0xc0068013019e 0x33a008c009000e 0x44c3814017800e) (w 0x99200dc6c30e1e 0x1ac43d9837302aa 0xf400d8cfb189a 0x3400982fd002e)) (q (w 0xc26f80110b2a 0x460048751000e 0x1c1c3ad8afd0f11 0x3e3a8800f0d9a) (w 0xbc0ae807b016d 0x3a00dc0070b3a 0x34009801b0096 0x2400380030022)))) (q (q (q (w 0x1d6a007c0070496 0x92c00987070246 0xb62008c007001e 0x1dac36d87e11d86) (w 0x243a880131836 0x1c12580030022 0x1c0a008c00d002e 0x79c008401d809e)) (q (w 0x6c26f400f801e 0x1c01d400f801e 0x1f1a007c00f0023 0x1e345df8b3b17ae) (w 0xa00dc0910e1e 0xe440014015802a 0x10fc17d8dfa804b 0x6c00a82670c2a))) (q (q (w 0x5cc38740158006 0x340098025002a 0xa4a00ac009002e 0x1d7c3b48ccf198a) (w 0xc00a87630126 0x16200ac017000e 0x2cdc383401b801a 0x14dc2248a58804f)) (q (w 0x1dac3b488830abe 0x6c3ad87630ede 0x105402980e1004e 0x5c0038003002a) (w 0x31343c440158012 0x4c07480188037 0x6421f82ac8033 0x4c07480030036))))) (q (q (q (q (w 0x660048015001a 0x5400c801d0e0d 0x87c01140198012 0xc0411280d70cd2) (w 0x1c2ca82a70606 0x1d8c3b787650e3e 0x3400980190eb6 0x2400b80031a4a)) (q (w 0x92c00a81e7002a 0x99c00f400d800e 0x664b08002802b 0x165404e808b11bd) (w 0x3c25580070006 0x54012401b802e 0x11401640158006 0x1d7a00ec017000e))) (q (q (w 0x1da4354876b061e 0x6c00e8bcd002a 0x4c07980170032 0x1c00184ab0126) (w 0x56004800d001e 0x38433b853d14b1 0x1c20a805309ea 0x1fbc00d87168033)) (q (w 0x1a8c004801301e6 0x3c00184ab0126 0x1c2c0038cb50e2a 0x92c00a800d0032) (w 0x25466c400d800e 0x3401081668027 0x1e3400b80090026 0x167200ac00d0b3a)))) (q (q (q (w 0x1402009c00d0026 0x5c5df8009111a 0x434001801502ea 0x1fda00ac00d02ce) (w 0x34415f40018002 0xc0e9815904ba 0x1c0008002802f 0x89403c80168003)) (q (w 0x8cc05c80eb0002 0x2e1c1608563101e 0x74c38385d50026 0x4340038cb50e2a) (w 0x2c0c25f895f0006 0x1c3c00681670012 0x32140d04001802a 0x15c40678e9d1796))) (q (q (w 0x155c20a851f0892 0x2540b6812b0062 0x40b381610006 0x342ce800f0016) (w 0x640bb4013800e 0x4c65a871503a6 0x434000851d0012 0x34002859d0016)) (w 0x4400780070006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h79 h95 h97 h109 h110 h111 h117 h123 h125 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1012 82),(R u98 Z1838 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨Z330,Z1218,Z2063,Z3706⟩,⟨(R Z563 u79 79),Z1407,(R u63 Z2399 63),(R Z3963 u79 79)⟩,⟨Z793,(R u126 Z1542 126),(R u117 Z2733 117),Z4061⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1081 18),(R u98 Z1932 98),(R u123 Z3101 123)⟩,⟨Z389,Z1248,(R u98 Z2158 98),Z3896⟩,⟨Z621,Z1438,Z2488,Z3984⟩,⟨(R Z825 u79 79),(R Z1628 u160 160),(R u126 Z2794 126),Z4095⟩⟩,⟨⟨Z187,(R Z1151 u151 151),(R (R Z2005 u111 111) u119 119),(R u63 Z3236 63)⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),Z2230,Z3918⟩,⟨Z714,(R Z1470 u157 157),(R (R Z2615 u59 59) u179 179),Z4018⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2898,Z4122⟩⟩,⟨⟨Z287,Z1186,Z2044,Z3324⟩,⟨Z522,(R u123 Z1371 123),Z2267,(R Z3940 u79 79)⟩,⟨Z777,Z1503,Z2654,Z4039⟩,⟨Z961,Z1781,Z2948,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1037,Z1850,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z342,Z1225,(R u109 Z2096 109),Z3773⟩,⟨Z594,Z1423,Z2446,(R Z3967 u79 79)⟩,⟨Z797,(R u63 Z1557 63),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4067⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1107 82),(R u98 Z1950 98),Z3117⟩,⟨Z399,Z1267,(R (R Z2191 u59 59) u171 171),Z3901⟩,⟨(R u109 Z651 109),Z1443,(R Z2538 u97 97),Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1632 u160 160),(R u63 Z2823 63),Z4105⟩⟩,⟨⟨(R Z193 u66 66),Z1156,Z2011,(R u63 Z3244 63)⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2252,Z3923⟩,⟨(R Z721 u110 110),Z1479,(R u123 Z2622 123),Z4023⟩,⟨(R u82 Z914 82),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4138⟩⟩,⟨⟨(R Z298 u66 66),Z1192,Z2051,Z3488⟩,⟨Z531,Z1381,Z2273,Z3945⟩,⟨Z781,Z1528,Z2680,Z4044⟩,⟨Z967,(R Z1794 u97 97),(R Z2963 u125 125),Z967⟩⟩⟩,⟨⟨⟨Z88,Z1057,(R u117 Z1881 117),(R u123 Z3068 123)⟩,⟨(R Z350 u79 79),Z1229,(R u109 Z2109 109),Z3848⟩,⟨Z613,Z1427,(R Z2460 u176 176),(R Z3973 u79 79)⟩,⟨Z817,(R u63 Z1566 63),Z2753,Z4073⟩⟩,⟨⟨Z172,(R u82 Z1115 82),Z1977,(R u126 Z3221 126)⟩,⟨Z403,Z1280,Z2198,Z3906⟩,⟨(R u109 Z663 109),Z1447,(R u34 (R u18 Z2561 18) 34),Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),Z1649,Z2865,Z4111⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),Z2025,(R u63 Z3269 63)⟩,⟨Z486,(R u82 Z1334 82),Z2256,Z3928⟩,⟨Z735,(R (R Z1495 u95 95) u125 125),(R u123 Z2629 123),Z4028⟩,⟨Z926,(R u98 Z1742 98),Z2919,Z4147⟩⟩,⟨⟨Z309,Z1210,Z2055,Z3505⟩,⟨Z546,Z1394,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3952⟩,⟨Z785,(R u126 Z1533 126),Z2692,Z4050⟩,⟨(R u82 Z998 82),(R u34 Z1801 34),(R u126 Z2997 126),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u117 Z1065 117),(R u117 Z1894 117),(R (R Z3094 u59 59) u188 188)⟩,⟨Z382,Z1234,(R u98 Z2145 98),Z3869⟩,⟨Z617,Z1432,(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z3978 u79 79)⟩,⟨Z821,(R u63 Z1572 63),(R u117 Z2783 117),Z4079⟩⟩,⟨⟨Z176,Z1129,(R Z1984 u167 167),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨(R u1 Z420 1),Z1288,(R u123 Z2212 123),Z3912⟩,⟨Z700,Z1457,(R u98 (R u82 Z2587 82) 98),Z4011⟩,⟨(R u82 Z901 82),(R (R Z1656 u95 95) u128 128),(R Z2881 u184 184),Z4117⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),Z2040,(R u63 Z3273 63)⟩,⟨(R Z510 u66 66),(R (R Z1364 u59 59) u155 155),Z2261,Z3934⟩,⟨(R Z747 u143 143),(R (R Z1499 u95 95) u125 125),(R u123 Z2640 123),Z4034⟩,⟨Z949,Z1765,(R u123 Z2940 123),Z4154⟩⟩,⟨⟨Z316,Z1214,Z2059,Z3635⟩,⟨Z558,Z1400,Z2344,Z3958⟩,⟨Z789,Z1538,Z2696,Z4056⟩,⟨(R u82 Z1008 82),(R u98 Z1828 98),(R u126 Z3010 126),(R u82 Z1008 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1021,(R u98 Z1839 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z332,Z1222,Z2064,Z3756⟩,⟨(R Z564 u79 79),Z1412,(R u63 Z2401 63),(R Z3964 u79 79)⟩,⟨Z794,(R u126 Z1545 126),(R u117 Z2736 117),Z4062⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1083 18),(R u98 Z1937 98),(R u123 Z3105 123)⟩,⟨Z391,Z1260,(R u98 Z2163 98),(R Z3897 u79 79)⟩,⟨Z630,Z1439,(R Z2511 u53 53),Z3985⟩,⟨(R Z826 u79 79),(R Z1629 u160 160),(R u63 Z2811 63),Z4097⟩⟩,⟨⟨(R Z188 u66 66),(R Z1153 u151 151),(R (R Z2008 u111 111) u119 119),(R u63 Z3238 63)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),Z2233,(R Z3919 u79 79)⟩,⟨Z718,(R Z1471 u157 157),(R (R Z2616 u59 59) u179 179),Z4019⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2901,Z4134⟩⟩,⟨⟨Z288,Z1189,Z2045,Z3325⟩,⟨Z524,Z1375,Z2268,Z3942⟩,⟨Z778,Z1512,Z2656,Z4041⟩,⟨Z962,Z1789,(R u123 Z2952 123),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1048 u53 53),Z1852,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z345,Z1226,(R u109 Z2097 109),Z3774⟩,⟨Z606,Z1424,(R Z2456 u176 176),(R Z3969 u79 79)⟩,⟨Z814,(R u63 Z1560 63),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4068⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1108 82),Z1958,(R Z3123 u128 128)⟩,⟨Z400,Z1268,(R (R Z2193 u59 59) u171 171),Z3902⟩,⟨Z652,Z1444,(R u34 (R u18 Z2551 18) 34),Z3994⟩,⟨(R u18 (R u1 Z838 1) 18),Z1643,(R u63 Z2824 63),Z4107⟩⟩,⟨⟨(R u1 Z206 1),Z1158,Z2019,(R u63 Z3245 63)⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),Z2253,Z3924⟩,⟨(R Z722 u110 110),Z1481,Z2623,Z4025⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1737 98),(R (R Z2909 u119 119) u128 128),Z4139⟩⟩,⟨⟨Z300,Z1197,Z2052,Z3493⟩,⟨Z532,(R u123 Z1382 123),(R u109 Z2320 109),Z3946⟩,⟨Z782,Z1529,Z2681,Z4046⟩,⟨Z970,(R Z1795 u97 97),Z2965,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1058 117),(R u117 (R u109 Z1886 109) 117),Z3071⟩,⟨(R Z351 u79 79),Z1231,(R Z2114 u97 97),Z3854⟩,⟨Z614,Z1428,Z2479,(R Z3974 u79 79)⟩,⟨Z818,(R u63 Z1568 63),(R (R Z2778 u53 53) u62 62),Z4075⟩⟩,⟨⟨Z173,(R u82 Z1119 82),(R Z1979 u167 167),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z404,Z1283,(R u123 Z2199 123),Z3907⟩,⟨(R u109 Z664 109),Z1452,(R u98 (R u82 Z2577 82) 98),Z4006⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1653 u95 95),Z2866,Z4112⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),Z2028,(R u63 Z3270 63)⟩,⟨Z497,Z1341,Z2257,Z3929⟩,⟨Z737,(R (R Z1496 u95 95) u125 125),Z2630,Z4030⟩,⟨Z935,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2929,Z4148⟩⟩,⟨⟨Z310,Z1211,Z2056,Z3517⟩,⟨Z547,Z1395,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3954⟩,⟨Z786,Z1534,Z2693,Z4051⟩,⟨(R u82 Z999 82),(R u34 Z1813 34),(R u126 Z2998 126),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u117 Z1069 117),(R u117 (R u109 Z1898 109) 117),(R (R Z3096 u59 59) u188 188)⟩,⟨Z383,Z1235,(R u98 Z2151 98),Z3870⟩,⟨Z618,Z1433,(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z3979 u79 79)⟩,⟨Z822,(R u63 Z1573 63),(R u126 (R u117 Z2787 117) 126),Z4081⟩⟩,⟨⟨Z177,Z1139,Z1985,(R u63 Z3232 63)⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),(R Z2218 u111 111),Z3914⟩,⟨Z702,Z1465,Z2594,Z4012⟩,⟨(R u82 Z902 82),(R (R Z1657 u95 95) u128 128),(R Z2883 u184 184),Z4118⟩⟩,⟨⟨(R u65 Z238 65),Z1182,Z2041,(R u63 Z3274 63)⟩,⟨Z512,(R (R Z1366 u59 59) u155 155),Z2262,Z3936⟩,⟨(R Z748 u143 143),Z1500,(R Z2643 u119 119),Z4035⟩,⟨Z950,Z1777,(R u123 Z2941 123),Z4155⟩⟩,⟨⟨Z317,Z1215,Z2060,Z3639⟩,⟨(R Z559 u79 79),Z1401,(R u63 Z2388 63),Z3959⟩,⟨Z790,(R u126 Z1539 126),Z2697,Z4057⟩,⟨(R u82 Z1009 82),(R u98 Z1829 98),Z3015,(R u82 Z1009 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1023,(R u98 Z1840 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z333,Z1223,(R Z2089 u45 45),Z3765⟩,⟨Z565,Z1413,(R u63 Z2402 63),(R Z3965 u79 79)⟩,⟨Z795,(R u126 Z1546 126),(R u117 Z2745 117),Z4063⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1089 18),(R u98 Z1943 98),(R u123 Z3106 123)⟩,⟨Z392,Z1262,(R Z2166 u110 110),Z3899⟩,⟨Z632,Z1440,(R Z2513 u53 53),Z3986⟩,⟨(R Z827 u79 79),(R Z1630 u160 160),(R u63 Z2814 63),Z4099⟩⟩,⟨⟨(R Z190 u66 66),(R Z1154 u151 151),(R (R Z2009 u111 111) u119 119),(R u63 Z3239 63)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2242,Z3921⟩,⟨(R Z719 u110 110),(R Z1473 u157 157),(R (R Z2619 u59 59) u179 179),Z4020⟩,⟨(R u82 Z910 82),(R u34 (R Z1729 u2 2) 34),Z2904,Z4135⟩⟩,⟨⟨Z293,Z1190,Z2046,Z3327⟩,⟨Z525,(R u123 Z1376 123),Z2269,Z3943⟩,⟨Z779,Z1514,Z2678,Z4042⟩,⟨Z965,Z1790,(R u123 Z2953 123),Z965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1051,(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3062 123) 127)⟩,⟨(R Z347 u79 79),Z1227,(R u109 Z2102 109),Z3813⟩,⟨Z607,Z1425,(R Z2458 u176 176),(R Z3970 u79 79)⟩,⟨Z815,(R u63 Z1562 63),(R (R u117 Z2751 117) u125 125),Z4070⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1109 82),Z1964,(R u63 Z3137 63)⟩,⟨Z401,Z1273,(R (R Z2195 u59 59) u171 171),Z3903⟩,⟨(R u109 Z653 109),Z1445,(R u34 (R u18 Z2557 18) 34),Z3995⟩,⟨(R u18 (R u1 Z840 1) 18),Z1644,(R u63 Z2826 63),Z4108⟩⟩,⟨⟨(R u1 Z207 1),Z1161,Z2020,(R u63 Z3246 63)⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),Z2254,Z3925⟩,⟨(R Z723 u110 110),Z1490,Z2624,Z4026⟩,⟨Z917,(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),Z4142⟩⟩,⟨⟨Z306,Z1200,Z2053,Z3495⟩,⟨Z541,(R u123 Z1387 123),(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3949⟩,⟨Z783,(R u126 Z1530 126),Z2690,Z4047⟩,⟨(R u18 Z972 18),(R Z1796 u97 97),(R Z2990 u62 62),(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1063,(R u117 (R u109 Z1892 109) 117),(R (R Z3092 u59 59) u188 188)⟩,⟨(R Z352 u79 79),Z1232,Z2117,Z3865⟩,⟨Z615,Z1429,(R (R (R Z2482 u110 110) u111 111) u128 128),(R Z3975 u79 79)⟩,⟨Z819,(R u63 Z1569 63),(R u126 (R u117 Z2781 117) 126),Z4076⟩⟩,⟨⟨Z174,(R u82 Z1120 82),(R Z1982 u167 167),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z405,Z1285,(R u123 Z2204 123),Z3909⟩,⟨(R Z665 u79 79),Z1454,(R u98 (R u82 Z2583 82) 98),Z4009⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1654 u95 95) u128 128),Z2869,Z4115⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),Z2031,(R u63 Z3271 63)⟩,⟨Z498,Z1349,Z2258,Z3931⟩,⟨(R Z745 u143 143),(R (R Z1497 u95 95) u125 125),(R u123 Z2634 123),Z4031⟩,⟨Z940,Z1746,(R (R Z2934 u59 59) u185 185),Z4149⟩⟩,⟨⟨Z314,Z1212,Z2057,Z3559⟩,⟨Z548,Z1398,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3955⟩,⟨Z787,(R u126 Z1535 126),Z2694,Z4053⟩,⟨(R u82 Z1000 82),(R u98 Z1826 98),(R u126 Z3003 126),(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1070,(R u34 Z1910 34),(R u123 Z3099 123)⟩,⟨Z387,Z1236,(R u98 Z2152 98),Z3871⟩,⟨Z619,Z1436,(R (R Z2486 u111 111) u128 128),Z3982⟩,⟨Z823,Z1606,(R u126 (R u117 Z2788 117) 126),Z4085⟩⟩,⟨⟨Z184,Z1142,Z1988,(R u63 Z3234 63)⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),Z2223,Z3915⟩,⟨Z703,Z1466,Z2607,Z4014⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),(R Z2884 u184 184),Z4120⟩⟩,⟨⟨(R u65 Z239 65),Z1184,Z2042,Z3317⟩,⟨Z518,(R (R Z1367 u59 59) u155 155),Z2265,Z3937⟩,⟨(R Z749 u143 143),Z1501,Z2647,Z4036⟩,⟨Z951,Z1778,(R u123 Z2942 123),Z4156⟩⟩,⟨⟨Z320,Z1216,Z2061,Z3641⟩,⟨(R Z560 u79 79),Z1403,(R u63 Z2390 63),(R Z3961 u79 79)⟩,⟨Z791,Z1540,Z2699,Z4058⟩,⟨(R u82 Z1010 82),(R u98 Z1836 98),(R u127 (R u123 Z3045 123) 127),(R u82 Z1010 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1025,(R u98 Z1841 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨Z336,Z1224,(R u109 Z2091 109),Z3769⟩,⟨Z593,Z1421,Z2435,(R Z3966 u79 79)⟩,⟨Z796,Z1547,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4065⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1103 82),(R u98 Z1944 98),Z3111⟩,⟨Z395,Z1264,Z2170,Z3900⟩,⟨Z650,Z1442,(R u117 Z2525 117),Z3987⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1631 u160 160),(R u63 Z2815 63),Z4103⟩⟩,⟨⟨(R Z191 u66 66),(R Z1155 u151 151),(R (R Z2010 u111 111) u119 119),(R u63 Z3240 63)⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),Z2250,Z3922⟩,⟨(R Z720 u110 110),Z1478,(R (R Z2620 u59 59) u179 179),Z4022⟩,⟨(R u82 Z912 82),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4137⟩⟩,⟨⟨(R Z296 u66 66),Z1191,Z2047,Z3328⟩,⟨Z529,(R u123 Z1377 123),Z2270,Z3944⟩,⟨Z780,Z1527,Z2679,Z4043⟩,⟨Z966,Z1791,(R u123 Z2954 123),Z966⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u117 Z1053 117),(R u109 Z1880 109),(R u127 (R u123 Z3063 123) 127)⟩,⟨(R Z348 u79 79),Z1228,(R u109 Z2103 109),Z3823⟩,⟨Z612,Z1426,(R Z2459 u176 176),(R Z3972 u79 79)⟩,⟨Z816,(R u63 Z1563 63),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4072⟩⟩,⟨⟨Z139,(R u82 Z1113 82),Z1968,(R (R (R Z3149 u45 45) u53 53) u62 62)⟩,⟨Z402,Z1274,(R (R Z2196 u59 59) u171 171),Z3904⟩,⟨(R u109 Z654 109),Z1446,(R u34 (R u18 Z2560 18) 34),Z3996⟩,⟨(R u82 (R u65 Z859 65) 82),Z1646,Z2859,Z4110⟩⟩,⟨⟨(R u65 Z221 65),Z1167,Z2021,(R (R u63 (R Z3247 u59 59) 63) u191 191)⟩,⟨Z455,(R u82 Z1332 82),Z2255,Z3926⟩,⟨Z729,(R Z1494 u95 95),(R u123 Z2628 123),Z4027⟩,⟨Z922,(R u98 Z1740 98),Z2912,Z4146⟩⟩,⟨⟨Z308,Z1202,Z2054,Z3496⟩,⟨Z542,(R Z1388 u95 95),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3950⟩,⟨Z784,Z1532,Z2691,Z4048⟩,⟨(R u82 Z997 82),Z1799,(R u126 Z2992 126),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u117 Z1064 117),(R u109 Z1893 109),(R (R Z3093 u59 59) u188 188)⟩,⟨Z353,Z1233,(R u34 Z2128 34),Z3866⟩,⟨Z616,Z1430,(R (R Z2483 u110 110) u111 111),(R Z3977 u79 79)⟩,⟨Z820,(R u63 Z1571 63),(R u117 Z2782 117),Z4077⟩⟩,⟨⟨Z175,(R u82 Z1121 82),(R Z1983 u167 167),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z406,Z1286,(R u123 Z2210 123),Z3911⟩,⟨Z681,Z1456,(R u98 (R u82 Z2586 82) 98),Z4010⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1655 u95 95) u128 128),(R Z2880 u184 184),Z4116⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),Z2039,(R u63 Z3272 63)⟩,⟨(R Z506 u66 66),(R (R Z1363 u59 59) u155 155),Z2259,Z3933⟩,⟨(R Z746 u143 143),(R Z1498 u125 125),(R u123 Z2635 123),Z4032⟩,⟨Z948,Z1763,(R (R Z2938 u59 59) u185 185),Z4150⟩⟩,⟨⟨Z315,Z1213,Z2058,Z3613⟩,⟨Z554,Z1399,Z2342,Z3957⟩,⟨Z788,(R u126 Z1536 126),Z2695,Z4054⟩,⟨(R u82 Z1007 82),(R u98 Z1827 98),(R u126 Z3004 126),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1076,(R u34 Z1922 34),(R u123 Z3100 123)⟩,⟨Z388,Z1247,(R u98 Z2157 98),Z3895⟩,⟨Z620,Z1437,(R (R Z2487 u110 110) u128 128),Z3983⟩,⟨(R Z824 u79 79),Z1619,(R u126 Z2793 126),Z4091⟩⟩,⟨⟨Z185,Z1148,Z1997,(R u63 Z3235 63)⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),Z2229,Z3916⟩,⟨Z705,(R Z1469 u157 157),Z2613,Z4017⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),Z2897,Z4121⟩⟩,⟨⟨Z275,Z1185,Z2043,Z3318⟩,⟨Z519,Z1369,Z2266,Z3938⟩,⟨(R Z750 u143 143),Z1502,Z2652,Z4038⟩,⟨Z960,Z1779,Z2946,Z4162⟩⟩,⟨⟨Z329,Z1217,Z2062,Z3670⟩,⟨(R Z561 u79 79),Z1404,(R u63 Z2392 63),(R Z3962 u79 79)⟩,⟨Z792,(R u126 Z1541 126),(R u117 Z2732 117),Z4059⟩,⟨(R u82 Z1011 82),(R u98 Z1837 98),(R u127 (R u123 Z3049 123) 127),(R u82 Z1011 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
