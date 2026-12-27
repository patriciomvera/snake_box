import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s1778934 : Store4 := (node (node (node (node (node (lf 1138823) (lf 974935) (lf 1138823) (lf 1138823)) (node (lf 35736342732825) (lf 117660227125306) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 14832722075)) (node (node (lf 1171471) (lf 8389615731) (lf 1171471) (lf 1171471)) (node (lf 4058562945784431853606) (lf 133054732320846) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 12953518256) (lf 4722803383716452892704)) (node (node (lf 12013756563) (lf 1007711) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 1884262) (lf 1466419) (lf 1466419)) (lf 1071970524325265550) (lf 7584211023)) (node (node (lf 1269787) (lf 113259361976336) (lf 1269787) (lf 1269787)) (lf 12886417560) (lf 4353854988144777773126) (lf 16174940336))) (node (node (node (lf 10134610055) (lf 16577880295) (lf 10134610055) (lf 10134610055)) (node (lf 35736342700049) (lf 131953878499386) (lf 35736342700049) (lf 35736342700049)) (lf 105565801365660) (lf 14094516378)) (node (node (lf 9731956871) (lf 8255332411) (lf 9731956871) (lf 9731956871)) (node (lf 792729753094504590) (lf 1753174) (lf 792729753094504590) (lf 792729753094504590)) (lf 117661570228358) (lf 15101264080)) (node (node (lf 1237015) (lf 4722915986902753198142) (lf 1237015) (lf 1237015)) (node (lf 16241868979) (lf 2064508) (lf 16241868979) (lf 16241868979)) (lf 123709085573265) (lf 7449927759)) (node (node (lf 1286299) (lf 117657945423896) (lf 1286299) (lf 1286299)) (lf 4501284810151336230954) (lf 1108003719927611542) (lf 4501537042520552914994))) (node (node (node (lf 13356032135) (lf 2039929) (lf 13356032135) (lf 13356032135)) (node (lf 6912598055) (lf 117660629778496) (lf 6912598055) (lf 6912598055)) (lf 516155) (lf 15101304989)) (node (node (lf 11745222791) (lf 2072796) (lf 11745222791) (lf 11745222791)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (lf 13893197963) (lf 135255904018630)) (node (node (lf 10268893319) (lf 8658067569) (lf 10268893319) (lf 10268893319)) (node (lf 531458844648587286) (lf 138553901154406) (lf 531458844648587286) (lf 531458844648587286)) (lf 131955422773392) (lf 16175194319)) (node (node (lf 1269899) (lf 123155772080156) (lf 1269899) (lf 1269899)) (lf 103916399648923) (lf 136904298930391) (lf 68727597867123))) (node (node (node (lf 13624270987) (lf 16712122584) (lf 13624270987) (lf 13624270987)) (node (lf 3959808043) (lf 123159127523406) (lf 3959808043) (lf 3959808043)) (lf 4722659250934043246624) (lf 6510338127)) (node (node (lf 792713258540826760) (lf 1056887) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 131956428636256) (lf 106114751783057) (lf 106114751783057)) (lf 114912858300559) (lf 8389533805)) (node (node (lf 14429642887) (lf 8658034785) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 138555109113976) (lf 8120705081) (lf 8120705081)) (lf 16309182611) (lf 16040714415)) (node (node (lf 1261718) (lf 123156980039726) (lf 1261718) (lf 1261718)) (lf 1548349) (lf 136354476007638) (lf 991351)))) (node (node (node (node (lf 1204363) (lf 16712130803) (lf 1204363) (lf 1204363)) (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472891) (lf 14765670602)) (node (node (lf 43433863553039) (lf 1024123) (lf 43433863553039) (lf 43433863553039)) (node (lf 4058562945784431853582) (lf 136353267253326) (lf 4058562945784431853582) (lf 4058562945784431853582)) (lf 1630279) (lf 123709890961617)) (node (node (lf 14161240211) (lf 974943) (lf 14161240211) (lf 14161240211)) (node (lf 7718002739) (lf 1966192) (lf 7718002739) (lf 7718002739)) (lf 1712209) (lf 909415)) (node (node (lf 10537361555) (lf 123154966773776) (lf 10537361555) (lf 10537361555)) (lf 16644571321) (lf 4353854988144777674774) (lf 1990771))) (node (node (node (lf 13355835527) (lf 16577880279) (lf 13355835527) (lf 13355835527)) (node (lf 53330676293657) (lf 133053390143546) (lf 53330676293657) (lf 53330676293657)) (lf 138551150198940) (lf 1810525)) (node (node (lf 13892722831) (lf 1007675) (lf 13892722831) (lf 13892722831)) (node (lf 1071953480082866318) (lf 126458199326806) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 126457663250566) (lf 7718363235)) (node (node (lf 5838675991) (lf 2023663) (lf 5838675991) (lf 5838675991)) (node (lf 16241811602) (lf 131956831289446) (lf 16241811602) (lf 16241811602)) (lf 132505178595473) (lf 7449927727)) (node (node (lf 12550627475) (lf 123155503644696) (lf 12550627475) (lf 12550627475)) (lf 4501284810151336230938) (lf 1777753) (lf 4501537041969656250418))) (node (node (node (lf 11476770955) (lf 4722911483303528562744) (lf 11476770955) (lf 11476770955)) (node (lf 11678310534) (lf 123158187999296) (lf 11678310534) (lf 11678310534)) (lf 516143) (lf 16980353181)) (node (node (lf 13892706439) (lf 2072764) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622097) (lf 138552827412566) (lf 35737416622097) (lf 35737416622097)) (lf 13826089098) (lf 135255904018598)) (node (node (lf 14429659287) (lf 8658067553) (lf 14429659287) (lf 14429659287)) (node (lf 531458844245934102) (lf 136355548954736) (lf 531458844245934102) (lf 531458844245934102)) (lf 1728595) (lf 16175194287)) (node (node (lf 1532059) (lf 1277980) (lf 1532059) (lf 1532059)) (lf 103366643826842) (lf 123709622509721) (lf 2023543))) (node (node (node (lf 11476885643) (lf 16712122552) (lf 11476885643) (lf 11476885643)) (node (lf 11678343306) (lf 1687630) (lf 11678343306) (lf 11678343306)) (lf 106115557171377) (lf 6376054863)) (node (node (lf 10403111059) (lf 1056879) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 133055940280416) (lf 132504104607919) (lf 132504104607919)) (lf 131405532717199) (lf 1957999)) (node (node (lf 963853893275631750) (lf 8658034753) (lf 963853893275631750) (lf 963853893275631750)) (lf 8120639513) (lf 133055269986450) (lf 1974385)) (node (node (lf 1261710) (lf 1425454) (lf 1261710) (lf 1261710)) (lf 68723839311931) (lf 123159866687640) (lf 7986896999)))) (node (node (node (node (lf 9799024774) (lf 16712130791) (lf 9799024774) (lf 9799024774)) (node (lf 53328528777233) (lf 1523770) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 14765670554)) (node (node (lf 9731956875) (lf 8389615675) (lf 9731956875) (lf 9731956875)) (node (lf 4058562945784431820814) (lf 138552290541646) (lf 4058562945784431820814) (lf 4058562945784431820814)) (lf 56630687948871) (lf 15101296856)) (node (node (lf 14161436819) (lf 909407) (lf 14161436819) (lf 14161436819)) (node (lf 133603213598867) (lf 1982578) (lf 133603213598867) (lf 133603213598867)) (lf 62127843434513) (lf 909391)) (node (node (lf 10537361547) (lf 1179664) (lf 10537361547) (lf 10537361547)) (lf 16644513944) (lf 119311441748119) (lf 4501537042520553046098))) (node (node (node (lf 11208417415) (lf 16577781975) (lf 11208417415) (lf 11208417415)) (node (lf 53330676293649) (lf 136351925076026) (lf 53330676293649) (lf 53330676293649)) (lf 138551351550108) (lf 68725987057693)) (node (node (lf 11745222795) (lf 4722929499901061201980) (lf 11745222795) (lf 11745222795)) (node (lf 1071953480082833550) (lf 131955757547606) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 126458200121478) (lf 1892455)) (node (node (lf 10268893331) (lf 2015470) (lf 10268893331) (lf 10268893331)) (node (lf 531458844648685606) (lf 133056342933606) (lf 531458844648685606) (lf 531458844648685606)) (lf 132506252353681) (lf 7449731119)) (node (node (lf 1269907) (lf 1245208) (lf 1269907) (lf 1269907)) (lf 4501284810151336165402) (lf 66526963769431) (lf 16510771410))) (node (node (node (lf 10403045515) (lf 4722911483303528431672) (lf 10403045515) (lf 10403045515)) (node (lf 15436406918) (lf 1572928) (lf 15436406918) (lf 15436406918)) (lf 4722659250934311747632) (lf 138553499295900)) (node (node (lf 13892968591) (lf 16980345020) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688721) (lf 1835104) (lf 62125695688721) (lf 62125695688721)) (lf 1695823) (lf 66528037642343)) (node (node (lf 118207768879239) (lf 8658067521) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (lf 16309215443) (lf 16040911055)) (node (node (lf 10403111055) (lf 113261375242286) (lf 10403111055) (lf 10403111055)) (lf 103366643761306) (lf 136903762043033) (lf 8121147507))) (node (node (node (lf 13624369291) (lf 136905708208312) (lf 13624369291) (lf 13624369291)) (node (lf 12483649674) (lf 126457662455886) (lf 12483649674) (lf 12483649674)) (lf 12953551032) (lf 1843297)) (node (node (lf 12013723795) (lf 1056863) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 136354475212896) (lf 132504104607889) (lf 132504104607889)) (lf 1071971074416656582) (lf 925807)) (node (node (lf 101715094462601) (lf 8657969249) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023577) (lf 1761367) (lf 16175186128)) (node (node (lf 1228942) (lf 136351119769646) (lf 1228942) (lf 1228942)) (lf 68723570860061) (lf 136354006220952) (lf 974963)))) (node (node (node (node (lf 13355786375) (lf 16712130775) (lf 13355786375) (lf 13355786375)) (node (lf 53330676293661) (lf 126456320278586) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 14765605018)) (node (node (lf 96216999387275) (lf 1007731) (lf 96216999387275) (lf 96216999387275)) (node (lf 4058562945234340462606) (lf 123159664394326) (lf 4058562945234340462606) (lf 4058562945234340462606)) (lf 127008023109831) (lf 15101296848)) (node (node (lf 86321931657363) (lf 778303) (lf 86321931657363) (lf 86321931657363)) (node (lf 12483715218) (lf 2031736) (lf 12483715218) (lf 12483715218)) (lf 132506252353743) (lf 909359)) (node (node (lf 12550643867) (lf 113259898847256) (lf 12550643867) (lf 12550643867)) (lf 1531963) (lf 1108004270018969750) (lf 4501537042520553046066))) (node (node (node (lf 13355901063) (lf 1117028513516142806) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 138550948364346) (lf 1368103) (lf 1368103)) (lf 532543) (lf 16980386013)) (node (node (lf 13892706443) (lf 4722929499900524331068) (lf 13892706443) (lf 13892706443)) (node (lf 1071952929991475342) (lf 133055269191766) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1663051) (lf 4353927054535982596134)) (node (node (lf 118207768879251) (lf 8658067577) (lf 118207768879251) (lf 118207768879251)) (node (lf 531458844648685590) (lf 136354877866086) (lf 531458844648685590) (lf 531458844648685590)) (lf 123159329751184) (lf 16175194343)) (node (node (lf 12550627467) (lf 117658213859356) (lf 12550627467) (lf 12550627467)) (lf 4501284809600976371738) (lf 66526963769369) (lf 16510771378))) (node (node (node (lf 11476787339) (lf 136905775325369) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 117661569302606) (lf 1400875) (lf 1400875)) (lf 4722659250934311747616) (lf 6510338135)) (node (node (lf 114910844559503) (lf 1056891) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446929) (lf 126458870415456) (lf 62126769446929) (lf 62126769446929)) (lf 4058707078566841466894) (lf 549499634927288394)) (node (node (lf 14429642899) (lf 8658034801) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 136355683172466) (lf 4362543129) (lf 4362543129)) (lf 14430134419) (lf 16040911023)) (node (node (lf 10335993998) (lf 117659421818926) (lf 10335993998) (lf 10335993998)) (lf 102816283967642) (lf 136904298930329) (lf 8121147495))) (node (node (node (lf 10470137994) (lf 16711876792) (lf 10470137994) (lf 10470137994)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (lf 12953551024) (lf 4722803383716721393696)) (node (node (lf 14161207443) (lf 1056831) (lf 14161207443) (lf 14161207443)) (node (lf 131953275027600) (lf 138553498501216) (lf 131953275027600) (lf 131953275027600)) (lf 1071971074416656526) (lf 7584211047)) (node (node (lf 972878684850667668) (lf 8657838145) (lf 972878684850667668) (lf 972878684850667668)) (lf 136902151184537) (lf 52232641470487) (lf 16175186096)) (node (node (lf 10335993998) (lf 113262180548666) (lf 10335993998) (lf 10335993998)) (lf 68723839311901) (lf 14832787611) (lf 974951)))))
set_option maxRecDepth 65536 in
private def p1778934 : Prog := (q (q (q (q (q (q (q (q (w 0x92205bc0b70231 0x2440504119837e 0xb76028807c85b7 0xb2e0de81c30595) (w 0x45216fc0990145 0x3ec08b411581f6 0xb8e0a381dc85c3 0x1f2172c20d0499)) (q (w 0x14c03c42e780a6 0xbae085811c85d3 0xbb6002802f0531 0xa5c177c02f0009) (w 0xa9a178c2ed032e 0xbc4179c1990336 0x1e4026805305e3 0xd413c42f580f6))) (q (q (w 0x65c14842f78532 0xd413b42f98526 0xbee17b8197052e 0x1b417ec0710009) (w 0xa4406c82b085ff 0xa4c06c82bc8523 0xc06017807a8527 0x1e2181c2210459)) (q (w 0x40c0794305809a 0xa0c0cb8280860f 0xbc01682748613 0xc360dd824c8617) (w 0x862187c06d00f1 0x93c15e43118406 0x97415e431384a6 0x964169431584ae)))) (q (q (q (w 0x34218ac3150572 0x13417e43178096 0xc6603e807b00a2 0x3b218dc09d015d) (w 0xc7e07e831d8132 0x1cc034828304e2 0x9c6123824100c2 0x3aa190c1970569)) (q (w 0xe2191c0fd0186 0x622009c013002e 0xc9e01a83258266 0x852194c05700f1) (w 0x30c0f3432b82de 0x3040f3432d8482 0xbbe01982ee865f 0x1b40ab81950309))) (q (q (w 0x18c03c418585de 0x6161778057030a 0x6160c283210551 0x3dc0c480170265) (w 0x30c0a9827f00e6 0x7cc0f381e50182 0xa7415081f10356 0x61414b820d0416)) (q (w 0xad40cc83210482 0x65602b8004830b 0x7cc10a41e580b2 0x82c1664215847a) (w 0x8241574331841a 0x3b2198c3310556 0xc7c13b433381fa 0x34057826f0612))))) (q (q (q (q (w 0x1a4002809d00b2 0xec030807300e2 0x904125807d00f6 0x6161908185048e) (w 0x1ec01d805905f9 0x1cc03d42fd80fa 0x15e02b830e863f 0xbc019830f800a)) (q (w 0xacc19bc2fd066b 0x6641908185054a 0xcdc1584185856a 0xad40cc81850546) (w 0xc8c13741858642 0x18403980690612 0x8ba191c2470482 0xc8c03d433781fa))) (q (q (w 0x81c10182af0566 0x2b413c4323830a 0x23e125808f0122 0xa0a056c3210645) (w 0x8f408a8323863e 0xc641344115848e 0x26405343198116 0xcee10382a88673)) (q (w 0xce612382450671 0x3da19ec2470199 0xcf4060833f8136 0x1403683390506) (w 0xa64048802f0066 0x27c19d8197056e 0xbcc056802105f6 0x3540c28205040e)))) (q (q (q (w 0xbc19f40ad83e6 0x66c14c818580e6 0x3dc00b809a867b 0xa0c1a0c0730137) (w 0x30404f80210672 0x30403980f68687 0xcd41844345812e 0xd141a3c19904fe)) (q (w 0x91c1228339014e 0xbb21a1c3430042 0xa641a080c50066 0x332062c20b05e6) (w 0xbb612381f30686 0x1403681570649 0x4d4179802d0062 0xc9a17bc2f704f2))) (q (q (w 0xc4002806d02ae 0xc2e1858275064f 0xc2e185803504f5 0xd0617b819905f6) (w 0x2441a042ed85da 0x57c06742ed85da 0x7a6123824103d2 0x304061833d0505)) (q (w 0x7c401a81e90683 0xbcc15382bd0532 0x82410682050576 0xbb40f982bf056e) (w 0xa0401a81848687 0x6160cb8199052e 0xa0610683350539 0xc1413443458332)))))) (q (q (q (q (q (w 0x14036821502de 0x66414b802f0066 0xaac10282b1032e 0xbb41a18197068a) (w 0x7c410282b082df 0x85619882b30556 0x83416781f105a1 0xcc40b78215040e)) (q (w 0x5be1768343032e 0x85617a80db04d5 0xbc019800500da 0xa9a176c2f30532) (w 0xbcc17d809f0682 0x79c198c2030576 0xaf410182bb0356 0x79e12081f305da))) (q (q (w 0x34c120815f03d5 0xaf4198809101a7 0x91c0f981ab03e2 0x57e17982fb054e) (w 0x80c0f5c2150579 0xaec0af81e6842b 0xbc002806d042a 0x57e17982990066)) (q (w 0x57c15b820503d5 0xbc019800500da 0x2920afc2f30532 0xbdc04881210162) (w 0xadc0108247048a 0x57c1038293041a 0x2b60b780ad057e 0x7cc039832d068d)))) (q (q (q (w 0xbd4133415f815a 0x79e1948005005e 0x79c10ac00900f1 0x36c056819902be) (w 0x6b410781ab02de 0xaca0afc1e30422 0x120f3c2a5066a 0xcc01782f500da)) (q (w 0xa04133c29704d2 0x6640b780db02be 0xac20afc0ad032e 0xaaa134c2cf041a) (w 0x9a61348205040e 0x7cc196832f0309 0x57c13481ab0482 0xa8a0c2c0ad032e))) (q (q (w 0x6141038269866a 0x57e0af80ad0332 0x9a40c2c1f103cd 0xcea0c2c1850562) (w 0x57c0c280ad032e 0x57e0568199032e 0x6161018207055d 0x61416b820b0561)) (q (w 0x82c19a82a083cf 0x57c0f380db04ce 0x2b40cb819902de 0x57e034807a815b) (w 0x1ea0b7c0db0655 0x90418e41e7815a 0x6e41174267848e 0x8f405d82ad045f))))) (q (q (q (q (w 0x27405542698482 0x92c133827704d2 0x1cc0388061031a 0x57c13782b301fa) (w 0xa9c0f380730612 0x3420f3c321015a 0x12412381f301ae 0x502024c07300fe)) (q (w 0x1440028131025a 0x12413580d1809a 0xa64125807300fe 0x92c068404985e6) (w 0x2ac04b80ec81a3 0x1fc030827104f2 0x91c120824b01a2 0xa0c07d82f30532))) (q (q (w 0xbe40d6808f0092 0x9ac06b83168093 0x91c0f9808f0092 0x1f2024c2a705f2) (w 0x1c40368005001a 0x2bc1388278801b 0x92c038809d001a 0x452006c07b01ce)) (q (w 0x1fc068826b01ae 0x2c4006828300e6 0xbe405681ad0092 0xbcc14c82bf03ce) (w 0x7a40618322801b 0xaec15e829303e2 0x3415b8209040a 0xafc0f380ad03e6)))) (q (q (q (w 0xa4408b400d854e 0x8f407580c3030a 0xc2407d82470482 0xc64159806100e6) (w 0x340f382f9032e 0x8f4170400d815a 0x3403d4049848e 0x2b417e400d815a)) (q (w 0x26413e400d801a 0x664150407f851a 0x30c077408f8576 0x29a04bc2470482) (w 0x65c14b40ad8122 0x24405240d18532 0x30c1838282814b 0x30c06640e78182))) (q (q (w 0x3b605a80a281d7 0x34207dc2ff0311 0x91405640d185e6 0x24419c40ad848e) (w 0x4c6065809a822b 0xaa204bc099012d 0x1e20c2c32105fa 0x8405641e7807a)) (q (w 0x1b419482a883d3 0x4c6105813084cf 0x4c413f81990505 0x6140028015005e) (w 0x664019827e84d3 0x9a60c2828304d2 0x61413480730261 0x264154809f04ce))))))) (q (q (q (q (q (q (w 0x834160818503d2 0x66414e41318552 0x66418541e9856e 0x614154813105ee) (w 0x31408a83088263 0x65c04f8021041e 0x6140ae82fb035a 0x34a062c1310336)) (q (w 0x80c19882bb0356 0x91c0f98091018a 0x66c0c2815d05f6 0xcf2062c131032e) (w 0x66c17d809f03ce 0xbc019800500da 0x65c0ae818501a2 0x12c06740d38262))) (q (q (w 0x39c17a826b019f 0x7cc05180b305f2 0x840068247048a 0xac131819b05f6) (w 0x8140f582090576 0xbc019800500da 0xadc0ae818501a2 0x360988197018a)) (q (w 0xbec04c80d30611 0x4c40ae81850336 0xcc16e400d801a 0x91c11e80b68167) (w 0x3160aa8188816f 0x26412382410665 0x39e038830081a7 0x3ea08ac091035d)))) (q (q (q (w 0x34c13d400f801e 0x9cc069c2c9050a 0x1cc03a814103b2 0x63c007818900c2) (w 0xbfa007c1830322 0x3c03e80790066 0x90c0da8114801f 0x39408e40fb848a)) (q (w 0x3dc085c10b022b 0x1ec00280170196 0x4741258218823b 0x5940d28191031e) (w 0x55c17f807900a6 0x9403d411d82aa 0x1ec00c81e48263 0x47417f818900f2))) (q (q (w 0x5c4118810a823b 0x1cc034817f02e6 0x2c0b4816700f2 0x92c08e805900fa) (w 0xaa40cd829a8217 0x62409d8132823b 0x1b403c807b007e 0x42c08e41338006)) (q (w 0x3a099c13305de 0x34a007c18102fe 0x76400782730462 0x1ec034807300c2) (w 0x3e085811d0266 0x5ba069c18f0469 0x7d4124410b83f2 0x55e12d81168267))))) (q (q (q (q (w 0x9220aec18d033d 0x2c09e4165844a 0x4f609e812d027e 0x6c40d980110251) (w 0x10602081e68253 0x42a0b7c2510491 0x97c0cf410b84b2 0x6b6081823282ff)) (q (w 0x6be0018043067d 0x1ea0f2c1d50499 0x744126409b8136 0xa6014807c83d7) (w 0x4820dbc1ab036d 0x21c0bf40bf817e 0x3de06580f6841f 0x10e0c3804302b5))) (q (q (w 0x4820d7c045035d 0x440494235817a 0x482049c1b30362 0x10c0c141b381be) (w 0x60e101824c8087 0x6c2121c021063d 0xc0a093c1d5024e 0x5540f641b183e2)) (q (w 0x50400e807a83ab 0x5061028092803b 0x1da093c20d024d 0x1c403d407780c6) (w 0x5cc0b34071804a 0x5fe0c6817e82cf 0x2ba117c223045d 0xfc19240af812a)))) (q (q (q (w 0x98e006824c84b7 0x99e01e80090009 0x2bc00d80950635 0x2be17e80d08037) (w 0x344057802d064d 0x72057c26303b2 0x22405b401d805e 0x2de04c8282805f)) (q (w 0x7a40e780ed053d 0x9141238099015a 0xad40cc80af04ea 0x5c13080f704fe) (w 0x3141778005004a 0x6640c4803f05e2 0x1e40048021056a 0x640ca8296807f))) (q (q (w 0x1e4004803f0276 0x6615a8199032e 0x5a40aa8097011d 0x9d417f827f0016) (w 0x65c057800d052e 0x1cc03082b50332 0x1b4177801900ea 0x360c282630032)) (q (w 0x59200cc21b058d 0x1b4182403f84a2 0x2a40eb809480eb 0x44c13d408f8156) (w 0x25e0358284812b 0x932055c1110509 0x18c19440ad8416 0x1ec00b80f480c7)))))) (q (q (q (q (q (w 0x99c079401780de 0x7c01c40af80f6 0x5e00b80ae803f 0xc604a8031063d) (w 0x1e201cc06f00f5 0xd4016806f84b6 0x254016800500d6 0x1ac03d402d8062)) (q (w 0xc401c800480d7 0xb6016806b005a 0x1ba018c10f0529 0x74c0ef40038006) (w 0x1ae0e781de8073 0xb62037c1d30499 0x25618982bf04b2 0x2be15a816d0031))) (q (q (w 0x32062c1c705bd 0x80c0f7400f801e 0x3b612781b081a3 0xa207ac251045d) (w 0x21c0bf405180a2 0xe036800281ef 0x8b2036c24f0265 0x6f40b7410f84aa)) (q (w 0x4ee0cd81608267 0x6a0aac2590341 0x884036401b83b2 0x4ce111813280db) (w 0x3b2087c0ff021d 0x49409d40ed81fa 0x5600a80048277 0x3ca0b0c11b0465)))) (q (q (q (w 0x7c4164403b8076 0x752079c2c7058a 0x75c17241658416 0x5be0d4800c82d3) (w 0xa2c1438227036d 0x444062417f838e 0x84400c40c582fe 0x53c059817a82ff)) (q (w 0x87c0ee80bd0346 0x81c12581df0462 0x740a7418582fe 0x87c0ee80bd0346) (w 0x140ef8231025a 0x5fc10382050496 0x1d40bd401d830a 0x8c410f81dd0346))) (q (q (w 0x5fc1258207003a 0x92c0b081de803b 0x68c118412d803a 0x7408d81e10432) (w 0x24a08dc233025a 0x2440754093839e 0xb120b0c11303fe 0x3540b0817f82ca)) (q (w 0x4b410c817b0582 0x6b414280df0236 0x4b404f8093003a 0x9ec05d8038803b) (w 0x7f4075401d803a 0x44401f40398222 0x24e0bb821c807f 0x932075c0b9023d))))) (q (q (q (q (w 0x72409b411b801e 0x5c03c412d824a 0x4c2033c067002f 0x404033406580ca) (w 0x1de026807680cf 0x31a07ec0fd01e9 0x44407440418082 0x122098c0c301d3)) (q (w 0x724160404981ba 0xae206ec29b0252 0x72c052412984a2 0x5860f682c4814b) (w 0xa120bdc0d9058d 0x88c14741858456 0x94c16a41958456 0x264144419784ba))) (q (q (w 0x9b404182728333 0x7d40fb82cc8343 0x6de0fd82d68363 0xb3a0ebc099051d) (w 0xb220d8c1b1036e 0x6ec06e41b78442 0x766082828481bb 0x4b2077c11101dd)) (q (w 0x40c0c2412d8336 0xee01e803a830b 0x29201ec225066d 0x73c0a040a58226) (w 0x4b6011812c8283 0x5a0cdc18f0461 0x6d4160401780e6 0x6c416180f30426)))) (q (q (q (w 0xb1c0b682b48363 0x89c16241b58552 0x39e073800483d3 0x8620adc15b0311) (w 0x69c00641f182e2 0x8460b882c683f7 0x55a0d8c1b1058d 0x16401440818102)) (q (w 0x9cc07f80808053 0x6440c782470592 0x46c14a4081801a 0x5cc13680db0102) (w 0x6c2040c00d0422 0x340c7823d03ba 0x204125820b041a 0x5cc136821101b6))) (q (q (w 0x2060b781fb001a 0x60409f40ff823a 0x2cc073413f80f6 0x5bc0be80b380ea) (w 0x16a040c08101fe 0x1ec03c80090006 0x26070821a8007 0x1cc0c481af02b5)) (q (w 0x6a40b8811c80b7 0x22070c00d0102 0x340d481770236 0x43401d40ff8102) (w 0x6e403c80bf018a 0x39c132827b016a 0xb0c09781810592 0x84019802b006a)))))))) (q (q (q (q (q (q (q (w 0x85c09f81dd027a 0x3fc1258203040a 0x69c0c7819101c2 0x3404081a902e2) (w 0xce120810e8057 0x69201dc1a50019 0x9ca040c00d02e6 0x340c581910066)) (q (w 0x3e400b82848067 0x2240ab8049002f 0x994019808104da 0x5ec0b2814d01e6) (w 0x3412382c70586 0x26a019c2c90056 0x24419c828500e6 0x8c08d820d0582))) (q (q (w 0x53405d826504f6 0xa6c16181df0196 0xa5400780ad00ae 0x3e015800d0066) (w 0x5440388029061d 0x66c015800f03b6 0x16400d400f801a 0xd403d807d00e6)) (q (w 0xb040d580fb04f6 0xb0c0b282c5024e 0x340078147058e 0x7c4006400f8056) (w 0x474007c00f040e 0x3d401e80168037 0xb2413981b9047a 0x64400d81470586)))) (q (q (q (w 0xac006818b031e 0xa60a382c2802f 0x5c007817d0075 0x1ea00bc01b0166) (w 0xba019c1870272 0xa4006402f81ae 0xbc13640298056 0x6c0a4802904ca)) (q (w 0x9ca017c00d0056 0x644164828501fa 0xa600680290316 0x10c175813902bd) (w 0x69408d8203042e 0xbc14a801b0052 0x3400b800f0056 0x1cc0078002805f))) (q (q (w 0xd4101805a8007 0x68c03d82190272 0x3400b800f0056 0xac019800f80e6) (w 0x66c017800300e6 0x3c0144003801a 0x5dc0d2818f0036 0xe00680170006)) (q (w 0x93c16a400d8492 0x944169400f84ae 0xc01f4017849e 0xa6001819e8037) (w 0xb1a007c00f05b1 0x9ea015c2b504b2 0x5c007402f8132 0x65c09482be801f))))) (q (q (q (q (w 0xce0018162802f 0x1b201ac003026d 0xc07b403b8006 0xfe0018132807b) (w 0x83a021c00302a9 0xc08c40498006 0xe001815c80af 0x7b202cc0df0125)) (q (w 0x33c136405b8406 0x35411f82390552 0x86c0b880c102ee 0x9ea036c20303de) (w 0xa52039c1df0176 0xca03ec2c904aa 0xc42019c2390096 0xca025c2c500da))) (q (q (w 0xaa4136829b024a 0x7440b581710582 0x8641258059039e 0x16612680338496) (w 0x99413d812d0535 0x2f405d8143028e 0xb040ef81dd0552 0xcc02c8207040a)) (q (w 0x8fc11d80a28067 0xb0c12882c880b3 0xd60a2803480db 0x20614a825f0569) (w 0x202044c23100f9 0x1f603e8089031e 0x32040c0c301dd 0x32044c1110452)))) (q (q (q (w 0x3640ab409383e6 0x28e0e582da8137 0xa2001c2530005 0x5ac10f40ad82da) (w 0x15e0fb80568167 0x1fc01782590505 0x1fe05c8120805f 0xb1a055c02d0155)) (q (w 0xb2205ac2c304ae 0x1205fc2c7049e 0x1c603a805100e2 0x1f203ac2230591) (w 0x44c05140338066 0xd60e080348147 0x30e03e8103017d 0x42202bc25700ad))) (q (q (w 0x2c405240c58326 0x1a410a815e814b 0xaa40f981d480d3 0x33e0fe82c50402) (w 0x740cc825d016d 0x75a017c27b005e 0x1f4017828304a6 0xa12017c099013e)) (q (w 0x26603e81ad0132 0x26405f803300d9 0xad412982c88133 0x35e03e801d016f) (w 0x1f406b81ad0129 0x3640d6801681b3 0xbe03e8099005e 0x2dc04cc01d0055)))))) (q (q (q (q (q (w 0x2c402c40d980fa 0x34e06980d880b3 0x2fc0a080a30581 0x34c058802f013e) (w 0x1f2051c23300da 0x28e05180d3823e 0x1f4020c1030081 0x32c07881e681b3)) (q (w 0x36400781830192 0x1140f640cb8146 0x1b408180c70192 0x28c03e80cb0496) (w 0x1f402080bf0066 0x96414640418146 0x11402d40cb8506 0x5c08180c70192))) (q (q (w 0x32a00bc07d062a 0x8dc081801d01d2 0x11603e80f90182 0x5c02280d70129) (w 0x5e01780a30082 0x4c2020c1310589 0x6cc05f4045846e 0x114025405b80fa)) (q (w 0x3e405b802f01ca 0x1f4090805b050a 0x24412180a6808b 0xbc022823f0476) (w 0xb4412782ce808b 0xce01980c280b7 0x12c0a08131050d 0xcc07c802f046e)))) (q (q (q (w 0xce04f80b7008a 0x114019806b00b5 0x504160403381a6 0x8ec0508091013e) (w 0xbc01980b1047e 0x8c40c78033817e 0x26401940458066 0x162019c04500fa)) (q (w 0x1b2022c0d3005e 0x97415a404b8066 0x34402040598586 0x5c0178237050a) (w 0x114025810301f2 0x10601980b500fa 0x63c0198231001d 0x3e019800f062a))) (q (q (w 0xa1406880810589 0x1ec030806d035a 0x5c017807d046e 0x3c02080210066) (w 0x5e00e8058801f 0x66c00b819b0055 0x2ec036401780fa 0x5c03e800f04f6)) (q (w 0x5e00b806c803b 0x5c0e9801d03bd 0x34007c00f04f6 0x5e0078088801b) (w 0xb1200ec20b0589 0x7bc162402b8406 0xa60078028805f 0xb12019c1590589))))) (q (q (q (q (w 0x3c08b40418412 0x12e0f180f2808b 0x2b202cc3110589 0x78c0f4405b801e) (w 0x3e007809280c3 0x7c2035c1f50019 0x2ac006406d840e 0x1f60e3827a80f7)) (q (w 0x9ca001c0830005 0x32040c265010a 0xb8c14d4083837a 0xb040e482cb010b) (w 0x24e12582e28113 0x2560f981b70019 0xac12582050112 0x252044c0ab0336))) (q (q (w 0x15c1634099837a 0x10416082230112 0x3a020c2c90132 0xb0c049829b038a) (w 0x66c05580750082 0x6840388080801f 0x8cc08382b50083 0x72c0394057801e)) (q (w 0x1c6160824b0596 0xac00e81b50051 0x5a039c00f056a 0x16c154408983e6) (w 0x1c4102820d058e 0xad402b80730112 0xa14118818b001e 0x15e1188233018a)))) (q (q (q (w 0x11401480d50165 0x21c118818b01f2 0xad4119810504e6 0x15c0d68295001e) (w 0x3e40bd80448053 0x8cc0828273010e 0x6b414a800f056a 0xaa014c02900ae)) (q (w 0xb02015c029012a 0x81401580458386 0x7cc111800c8057 0xb0a02bc0290592) (w 0x6d4021405b837a 0x92c02d81dd0286 0x10e00782b5058e 0x10a022c04500ad))) (q (q (w 0xac02b8045041a 0x77c05d807c8087 0x1dc00240458496 0x99401b805100ca) (w 0x22c046827304da 0x77c0228295007a 0x92c02d81b503ba 0xa4164800f056a)) (q (w 0x52c13240378086 0xa540ee829b011a 0xb0403882cb0392 0x10c00782b50496) (w 0x8141068036807b 0x6540064037807a 0xdc01481f300ce 0x10c00782b50082))))))) (q (q (q (q (q (w 0x11c026805e806f 0x194028800501c6 0x234139826d04ca 0xdc14a80870116) (w 0x10c00782b502f2 0xba40348014806f 0x42c136806305ce 0x12c00782b5058e)) (q (w 0x5601b8029003a 0x14401280970009 0x3b4173805300f2 0x541398081031a) (w 0x74025810b04da 0x3c15a82c7006e 0xac02180290592 0xc4006400f8156))) (q (q (w 0x72404282c2802b 0x86200ec1bb037e 0x96007800902ee 0x9416381f90029) (w 0xa601d82c8804b 0xb1a015c00f0619 0xc4015806d00d6 0xde0bf819b036e)) (q (w 0x74160800f03c9 0xee060802e803b 0xdc007801d01b9 0x741118024803b) (w 0x31a00ec19b0592 0x9601781610066 0x5ac0c5804904e5 0x8cc02c823103b2)))) (q (q (q (w 0x18400e82b5052a 0xce11182c90456 0x76413980870135 0x8ac15a803101f2) (w 0xa5416382230592 0xb24119801d0066 0x3c12640338446 0x33406a80ae806f)) (q (w 0xb0414d80910276 0x74c0e781d104f6 0x54c1548201006e 0xbc0b0817f0182) (w 0x7600e8031001e 0x9200ac0330029 0x7f400a4025801e 0x2200ac02b003a))) (q (q (w 0xaa4163821902ea 0x26007820103f2 0xb0c01980310105 0x92004c009002a) (w 0x240d68285002e 0x7f401240158056 0x5600481ad002a 0x2400780df0435)) (q (w 0x7600a8074802f 0xb0c0de8025801a 0xb22015c0cf005a 0x540de82850036) (w 0x6e01582c3019e 0x7740ef80bd029d 0xae004801b033a 0x332014c0150051))))) (q (q (q (q (w 0x7e400780290076 0x9ec0e782c10122 0xa600d802b03a6 0x53c01180a503c1) (w 0x73c160819d04ca 0x4d401581d304f6 0x35401440238036 0x6ec00b8235058e)) (q (w 0xac0e9827b0226 0x8c004801b026a 0x9cc0808284802f 0xbc0018039023e) (w 0x33410c80c102d6 0x24400780d501ca 0x541648023017a 0x44c0e782c103fe))) (q (q (w 0x4d401581d304f6 0x5c13680090036 0x6406d80288007 0x44c00b826d0006) (w 0xac0e981bb04f6 0xe00d800f026a 0x5600d800f03d5 0x1ea001c0030536)) (q (w 0x7340124017803a 0x2ac13d80150536 0x6e06781690033 0x2a400f81010139) (w 0x33c00c80b901d6 0xd4132401d8012 0x440058007003a 0x6c091812b0002)))) (q (q (w 0x32000c0150536 0x5cc1648115030a 0x2ac0a881a9007e 0xad40368009019e) (w 0x5414d81c50006 0x4c047400783b6 0x15402e8005004e 0x2e40728167009e)) (q (w 0x3c000800700fe 0x1b400480cf0032 0x1ba000c003056a 0xe0678019001e) (w 0x600180010585 0x6000802105f9 0x406e80cf002d 0xf002a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1778934 : (runProg 5 (evenMask 217) (s1778934,get4 s1778934 0) p1778934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h91 h95 h97 h109 h111 h114 h117 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u65 := Z2
  have u82 := Z884
  have u84 := (R u114 (R u82 Z909 82) 114)
  have u86 := (R u114 (R u82 Z912 82) 114)
  have u90 := (R u114 (R u82 Z914 82) 114)
  have u98 := Z1713
  have u100 := (R u114 (R u98 Z1737 98) 114)
  have u102 := (R u114 (R u98 Z1740 98) 114)
  have u106 := (R u114 (R u98 Z1742 98) 114)
  have u113 := (R u114 (R u98 (R u82 Z2577 82) 98) 114)
  have u116 := (R u114 (R u98 (R u82 Z2583 82) 98) 114)
  have u118 := (R u114 (R u98 (R u82 Z2586 82) 98) 114)
  have u122 := (R u114 (R u98 (R u82 Z2587 82) 98) 114)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u66 := Z3894
  have u81 := (R u114 Z4004 114)
  have u27 := (R u114 (R Z4043 u91 91) 114)
  have u53 := (R (R u114 Z4144 114) u117 117)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s1778934 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u27 Z3037 27) 63),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z789,Z4054,Z789,Z789⟩,Z1529,(R u109 Z2311 109)⟩,⟨⟨Z300,(R u63 Z3125 63),Z300,Z300⟩,⟨(R Z1151 u151 151),Z4111,(R Z1151 u151 151),(R Z1151 u151 151)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2460 u176 176)⟩,⟨⟨(R u65 Z449 65),(R u63 Z3239 63),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1235,(R u114 Z4142 114),Z1235,Z1235⟩,(R Z2010 u111 111),(R u63 Z2814 63)⟩,⟨⟨Z618,Z3906,Z618,Z618⟩,(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z2191 u171 171),(R (R (R Z2911 u116 116) u118 118) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u127 Z3055 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z794,Z4061,Z794,Z794⟩,(R (R Z1547 u86 86) u90 90),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨⟨(R u79 Z331 79),(R u63 Z3137 63),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u95 95),(R u114 Z4117 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,(R (R Z1794 u97 97) u100 100),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩,⟨⟨Z512,(R (R u63 Z3247 63) u191 191),Z512,Z512⟩,⟨(R (R (R Z1283 u81 81) u90 90) u91 91),(R u114 Z4152 114),(R (R (R Z1283 u81 81) u90 90) u91 91),(R (R (R Z1283 u81 81) u90 90) u91 91)⟩,Z2046,(R u63 Z2823 63)⟩,⟨⟨(R u109 (R u79 Z648 79) 109),Z3929,(R u109 (R u79 Z648 79) 109),(R u109 (R u79 Z648 79) 109)⟩,(R Z1469 u157 157),(R Z2222 u111 111),(R Z2935 u185 185)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3071,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z935 27),Z4068,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u63 (R u27 Z1566 27) 63),(R u109 Z2359 109)⟩,⟨⟨(R u79 Z343 79),(R (R (R (R Z3224 u118 118) u122 122) u125 125) u128 128),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1182,Z4122,Z1182,Z1182⟩,(R u109 Z1893 109),(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R u79 Z543 79),(R u63 Z3266 63),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R u27 Z1366 27) u155 155),Z4157,(R (R u27 Z1366 27) u155 155),(R (R u27 Z1366 27) u155 155)⟩,(R (R Z2060 u100 100) u102 102),(R u127 Z2840 127)⟩,⟨⟨(R u109 (R u79 Z659 79) 109),Z3952,(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,Z1479,Z2255,Z2966⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z3118 u116 116) u122 122) u128 128),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u53 Z1038 53),Z4105,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R Z1631 u160 160),(R u63 Z2390 63)⟩,⟨⟨(R Z400 u80 80),(R u63 Z3233 63),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1216,Z4137,Z1216,Z1216⟩,Z1988,(R u53 Z2755 53)⟩,⟨⟨(R u79 Z556 79),(R u63 Z3270 63),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u27 Z1401 27),Z4167,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u109 Z2109 109),(R u127 Z2852 127)⟩,⟨⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z4025,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,Z1500,(R (R Z2270 u100 100) u106 106),(R u63 (R u27 Z3025 27) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3045 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z790,Z4056,Z790,Z790⟩,Z1530,(R (R (R u109 Z2323 109) u111 111) u125 125)⟩,⟨⟨Z310,(R u63 (R u53 Z3126 53) 63),Z310,Z310⟩,⟨(R Z1153 u151 151),Z4112,(R Z1153 u151 151),(R Z1153 u151 151)⟩,Z1746,Z2472⟩,⟨⟨(R u65 Z450 65),(R u63 Z3242 63),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1248 27),(R u114 Z4146 114),(R u27 Z1248 27),(R u27 Z1248 27)⟩,Z2011,(R u63 (R u53 Z2817 53) 63)⟩,⟨⟨(R u79 Z645 79),Z3909,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z2195 u171 171),Z2912⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3056 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z796,Z4062,Z796,Z796⟩,(R (R Z1551 u86 86) u90 90),Z2329⟩,⟨⟨(R u79 Z335 79),(R u63 (R u53 Z3139 53) 63),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u95 95),Z4118,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R (R Z1795 u97 97) u100 100),(R u53 Z2499 53)⟩,⟨⟨(R u27 Z522 27),(R u127 Z3257 127),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u91 91),Z4154,(R (R (R Z1285 u81 81) u90 90) u91 91),(R (R (R Z1285 u81 81) u90 90) u91 91)⟩,Z2047,(R u63 Z2824 63)⟩,⟨⟨(R u79 Z656 79),Z3931,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1470 u157 157),Z2223,(R Z2938 u185 185)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3093 u188 188),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z964 u81 81) u84 84) u91 91),Z4070,(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,(R u63 (R u27 Z1571 27) 63),(R u109 Z2365 109)⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z3225 u118 118) u122 122) u125 125) u128 128),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1190,Z4123,Z1190,Z1190⟩,(R (R (R Z1901 u97 97) u102 102) u117 117),(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u79 Z545 79),(R u63 Z3267 63),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u27 Z1367 27) u155 155),Z4163,(R (R u27 Z1367 27) u155 155),(R (R u27 Z1367 27) u155 155)⟩,Z2064,(R u127 Z2841 127)⟩,⟨⟨(R u109 (R u79 Z660 79) 109),(R u114 Z3954 114),(R u109 (R u79 Z660 79) 109),(R u109 (R u79 Z660 79) 109)⟩,(R (R Z1496 u95 95) u125 125),Z2256,Z3018⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z3119 u116 116) u122 122) u128 128),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R u114 Z4107 114),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z1643,(R u63 Z2399 63)⟩,⟨⟨(R u65 Z443 65),(R u63 Z3234 63),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1217,Z4138,Z1217,Z1217⟩,Z2000,Z2806⟩,⟨⟨(R Z562 u91 91),(R u63 Z3271 63),(R Z562 u91 91),(R Z562 u91 91)⟩,(R u27 Z1404 27),(R (R Z2114 u97 97) u106 106),Z2859⟩,⟨⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u114 Z4027 114),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,Z1504,(R (R Z2271 u100 100) u106 106),(R u63 Z3029 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u127 Z3049 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z792,(R u114 Z4058 114),Z792,Z792⟩,Z1536,(R (R (R u109 Z2325 109) u111 111) u125 125)⟩,⟨⟨(R u79 Z328 79),(R u63 Z3128 63),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1154 u151 151),Z4113,(R Z1154 u151 151),(R Z1154 u151 151)⟩,Z1763,(R (R (R Z2484 u80 80) u111 111) u128 128)⟩,⟨⟨(R u65 Z452 65),(R u63 Z3244 63),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1280,(R u114 Z4148 114),Z1280,Z1280⟩,Z2021,(R u63 (R u53 Z2820 53) 63)⟩,⟨⟨(R u79 Z646 79),(R u114 Z3911 114),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R (R Z1444 u84 84) u90 90) u91 91),Z2200,(R Z2933 u185 185)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3061 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z797,Z4063,Z797,Z797⟩,(R (R Z1552 u86 86) u90 90),Z2345⟩,⟨⟨(R u79 Z340 79),(R Z3200 u190 190),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u95 95),Z4120,(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R (R Z1796 u97 97) u100 100),Z2594⟩,⟨⟨(R u79 Z539 79),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R u27 Z1363 27) u155 155),Z4155,(R (R u27 Z1363 27) u155 155),(R (R u27 Z1363 27) u155 155)⟩,Z2057,(R u63 Z2826 63)⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R u114 Z3933 114),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,(R Z1471 u157 157),Z2229,(R (R (R Z2959 u113 113) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3094 u188 188),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R u114 Z4072 114),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,(R Z1628 u160 160),(R (R Z2381 u102 102) u106 106)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z3226 u122 122) u125 125) u128 128),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1192,(R u114 Z4134 114),Z1192,Z1192⟩,Z1958,Z2652⟩,⟨⟨Z547,(R u63 Z3268 63),Z547,Z547⟩,⟨Z1394,Z4164,Z1394,Z1394⟩,(R u109 Z2102 109),(R u127 Z2849 127)⟩,⟨⟨(R u79 Z761 79),Z4022,(R u79 Z761 79),(R u79 Z761 79)⟩,(R (R Z1497 u95 95) u125 125),Z2259,(R u63 Z3019 63)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z3120 u122 122) u128 128),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),Z4108,(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2435⟩,⟨⟨(R u65 Z446 65),(R u63 Z3235 63),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1228,Z4139,Z1228,Z1228⟩,(R Z2005 u111 111),(R u63 (R u53 Z2808 53) 63)⟩,⟨⟨Z599,(R u63 Z3272 63),Z599,Z599⟩,Z1413,Z2170,(R (R (R Z2906 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z4032,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,Z1510,(R (R Z2273 u100 100) u106 106),(R u63 (R u27 Z3031 27) 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R u127 Z3050 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z793,Z4059,Z793,Z793⟩,Z1542,(R (R (R u109 Z2326 109) u111 111) u125 125)⟩,⟨⟨Z329,(R u63 (R u53 Z3135 53) 63),Z329,Z329⟩,⟨(R Z1155 u151 151),Z4115,(R Z1155 u151 151),(R Z1155 u151 151)⟩,Z1789,(R (R (R Z2485 u80 80) u111 111) u128 128)⟩,⟨⟨Z486,(R u63 Z3246 63),Z486,Z486⟩,⟨(R (R (R Z1282 u81 81) u90 90) u91 91),(R u114 Z4150 114),(R (R (R Z1282 u81 81) u90 90) u91 91),(R (R (R Z1282 u81 81) u90 90) u91 91)⟩,Z2045,(R u63 (R u53 Z2821 53) 63)⟩,⟨⟨(R u79 Z647 79),Z3928,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1447,(R Z2221 u111 111),(R Z2934 u185 185)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3068 u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z917,Z4064,Z917,Z917⟩,(R u63 (R u27 Z1560 27) 63),(R u109 Z2358 109)⟩,⟨⟨(R u79 Z341 79),(R Z3201 u190 190),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1181 u95 95),Z4121,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z1852,(R Z2616 u179 179)⟩,⟨⟨Z542,(R u63 Z3265 63),Z542,Z542⟩,⟨(R (R u27 Z1364 27) u155 155),Z4156,(R (R u27 Z1364 27) u155 155),(R (R u27 Z1364 27) u155 155)⟩,(R (R Z2059 u100 100) u102 102),(R u127 Z2837 127)⟩,⟨⟨(R u79 Z658 79),Z3950,(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1473 u157 157),Z2242,(R (R (R Z2960 u113 113) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3107,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1023,Z4103,Z1023,Z1023⟩,(R Z1629 u160 160),(R u63 Z2388 63)⟩,⟨⟨Z389,(R u63 Z3232 63),Z389,Z389⟩,⟨Z1202,Z4135,Z1202,Z1202⟩,(R Z1983 u167 167),(R (R u53 Z2721 53) u181 181)⟩,⟨⟨(R u79 Z551 79),(R u63 Z3269 63),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u27 Z1400 27),Z4165,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u109 Z2103 109),(R u127 Z2850 127)⟩,⟨⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z4023,(R (R (R u79 Z772 79) u80 80) u111 111),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,(R (R Z1499 u95 95) u125 125),Z2268,(R u63 Z3023 63)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1129,Z4110,Z1129,Z1129⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2458 u176 176)⟩,⟨⟨(R u65 Z447 65),(R u63 Z3236 63),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z4140,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R Z2008 u111 111),(R u63 Z2811 63)⟩,⟨⟨(R Z614 u80 80),(R u63 Z3274 63),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1439,Z2183,(R (R (R Z2907 u116 116) u118 118) u128 128)⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z4053,(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,Z1516,(R u109 Z2309 109),(R u63 (R u27 Z3036 27) 63)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1778934 ok1778934)
