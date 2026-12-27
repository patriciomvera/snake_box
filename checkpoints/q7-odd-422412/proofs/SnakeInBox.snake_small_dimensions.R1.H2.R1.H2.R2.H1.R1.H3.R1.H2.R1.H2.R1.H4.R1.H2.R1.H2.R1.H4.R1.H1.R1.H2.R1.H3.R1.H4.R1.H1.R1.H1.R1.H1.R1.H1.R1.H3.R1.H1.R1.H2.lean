import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 90119) (lf 35737416622121) (lf 118761685926038) (lf 3490139)) (node (lf 5570224147) (lf 35737953558553) (lf 62129454243881) (lf 128653330300956)) (node (lf 3959644179) (lf 851282596235411612) (lf 1099011914909499570) (lf 3959644179)) (node (lf 127005338427527) (lf 6241787981) (lf 3408159) (lf 127005338427527))) (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 136903761928345) (lf 3342697)) (node (lf 117108525703317) (lf 136901614297257) (lf 136904835670185) (lf 119859250413626)) (node (lf 981886983818403978) (lf 696397) (lf 13872528070710125199416) (lf 981886983818403978)) (node (lf 1400875) (lf 1712209) (lf 3408175) (lf 1400875))) (node (node (lf 11476787339) (lf 12416622771) (lf 12839352759550854397980) (lf 3375481)) (node (lf 100615582834823) (lf 32439015923739) (lf 7315742765) (lf 1785946)) (node (lf 157232310468622) (lf 117661167575174) (lf 1925307) (lf 157232310468622)) (node (lf 129205167055019) (lf 133605092925651) (lf 3211577) (lf 129205167055019))) (node (node (lf 3154239495) (lf 1396146674501730326) (lf 57731273482279) (lf 100065759117336)) (node (lf 119309428007063) (lf 4094124085) (lf 132506990739664) (lf 136355146301546)) (node (lf 1368103) (lf 6107537483) (lf 8657969217) (lf 1368103)) (node (lf 1433647) (lf 14564368533) (lf 3244363) (lf 1433647)))) (node (node (node (lf 1204363) (lf 62126769446953) (lf 66526426882133) (lf 3318163)) (node (lf 10403094675) (lf 35737953542169) (lf 66528037642281) (lf 1425454)) (node (lf 6107389979) (lf 35737953509409) (lf 7852679221) (lf 6107389979)) (node (lf 1035927981128999046) (lf 15906480331) (lf 3522847) (lf 1035927981128999046))) (node (node (lf 13490135177) (lf 102816485367955) (lf 51133398278171) (lf 3506539)) (node (lf 5838675991) (lf 136901614280857) (lf 1925227) (lf 131953878499386)) (node (lf 121508719730837) (lf 1745101) (lf 136905641238713) (lf 121508719730837)) (node (lf 32438747488267) (lf 16174948557) (lf 3211569) (lf 32438747488267))) (node (node (lf 13624500363) (lf 12685090997) (lf 121510666338460) (lf 3219847)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 132507057873101) (lf 133055537627226)) (node (lf 2214830105) (lf 5973352521) (lf 7852630077) (lf 2214830105)) (node (lf 1417261) (lf 981902380739747986) (lf 3473723) (lf 1417261))) (node (node (lf 11745222795) (lf 101717107859607) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 119309428007049) (lf 4362575917) (lf 16175136976) (lf 119309428007049)) (node (lf 30239724199943) (lf 7181262859) (lf 3227907) (lf 30239724199943)) (node (lf 1360113478899417126) (lf 1761367) (lf 3490127) (lf 1360113478899417126)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 66526426767385) (lf 3309923)) (node (lf 14161207443) (lf 94300641436780481642561560) (lf 136905372803303) (lf 119858981978166)) (node (lf 102814874558611) (lf 11806492703664302850080) (lf 136905641320661) (lf 102814874558611)) (node (lf 3825606697) (lf 15906611405) (lf 3309861) (lf 3825606697))) (node (node (lf 5033287691) (lf 1089971177462849682) (lf 1558295504352788506) (lf 3375473)) (node (lf 47832446984211) (lf 136901614182553) (lf 1630362445917470762) (lf 1572928)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 136905574121656) (lf 8117414157133615939724)) (node (lf 10994520702001000833034) (lf 50033618231379) (lf 3309875) (lf 10994520702001000833034))) (node (node (lf 112710479093899) (lf 16443220149) (lf 194620672491619) (lf 3539325)) (node (lf 1253401) (lf 12550824107) (lf 130307833036972) (lf 1966192)) (node (lf 106113677893785) (lf 14564270279) (lf 1711438234930348092) (lf 106113677893785)) (node (lf 7315267629) (lf 7852433491) (lf 3375425) (lf 7315267629))) (node (node (lf 87970460827784) (lf 101167352135830) (lf 127558852821190) (lf 131951596797976)) (node (lf 7969822190145161576584) (lf 106115557187765) (lf 1666395641519816786) (lf 7969822190145161576584)) (node (lf 10847144907794660253702) (lf 129206375243915) (lf 3350935) (lf 10847144907794660253702)) (node (lf 96218744414351) (lf 1540279456911474710) (lf 3293523) (lf 96218744414351)))) (node (node (node (lf 10134610055) (lf 63225878470707) (lf 136903762043081) (lf 3457383)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 136904835915945) (lf 131953610063926)) (node (lf 120409073885339) (lf 106115490054304) (lf 136355885252788) (lf 120409073885339)) (node (lf 11342766217) (lf 183623811153990) (lf 3309863) (lf 11342766217))) (node (node (lf 10403029131) (lf 4094074931) (lf 6241869901) (lf 3424627)) (node (lf 47832446984199) (lf 1531963) (lf 130307900137643) (lf 133053792796736)) (node (lf 2214813711) (lf 56630687883271) (lf 1990891) (lf 2214813711)) (node (lf 96218878664843) (lf 63227757748243) (lf 3424567) (lf 96218878664843))) (node (node (lf 1171471) (lf 31339772698647) (lf 15705358563) (lf 3441023)) (node (lf 119307280507029) (lf 35738222026805) (lf 13577380161132188991568) (lf 131956831289446)) (node (lf 1417385) (lf 15638077641) (lf 1056881) (lf 1417385)) (node (lf 12684992653) (lf 14832804051) (lf 3178821) (lf 12684992653))) (node (node (lf 114359947853960) (lf 1515577) (lf 127008761233574) (lf 105563585773596)) (node (lf 3959660571) (lf 103916399599773) (lf 16443662515) (lf 3959660571)) (node (lf 100616656707719) (lf 1679437) (lf 3547567) (lf 100616656707719)) (node (lf 11745411214) (lf 119311441748119) (lf 3178841) (lf 11745411214))))) (node (node (node (node (lf 141838208024582) (lf 62125695688745) (lf 118761685827734) (lf 3539291)) (node (lf 3422773267) (lf 66524816023607) (lf 66527500755017) (lf 131951865233436)) (node (lf 6107127827) (lf 1581121) (lf 2007157) (lf 6107127827)) (node (lf 127005875298439) (lf 7315628109) (lf 3440927) (lf 127005875298439))) (node (node (lf 13356032135) (lf 102816619602099) (lf 977398781112287384) (lf 3391851)) (node (lf 954862087519248530) (lf 136901614297241) (lf 1080992019110232232) (lf 1523770)) (node (lf 981886983751221386) (lf 178126521466952) (lf 13872528070710125068344) (lf 981886983751221386)) (node (lf 32438747504683) (lf 7583965261) (lf 3457327) (lf 32438747504683))) (node (node (lf 13624270987) (lf 12685058227) (lf 121510733455517) (lf 3424633)) (node (lf 118207768879239) (lf 11584825526706189451290) (lf 7584194637) (lf 126458467762266)) (node (lf 157232310435854) (lf 126457260597382) (lf 1794235) (lf 157232310435854)) (node (lf 129204361715851) (lf 118211795902611) (lf 3359035) (lf 129204361715851))) (node (node (lf 122887) (lf 1396146124410372118) (lf 1612345848116297798) (lf 102264782405656)) (node (lf 101715094446217) (lf 4094124077) (lf 16175169768) (lf 133057014022256)) (node (lf 30239724216359) (lf 7181279307) (lf 3162371) (lf 30239724216359)) (node (lf 26941189349415) (lf 16443482325) (lf 3342667) (lf 26941189349415)))) (node (node (node (lf 9799024774) (lf 11216124826914795126824) (lf 66526426882121) (lf 3514795)) (node (lf 12013707411) (lf 66524816023605) (lf 13282160193960348811304) (lf 102266795671606)) (node (lf 50031738707987) (lf 11806492703664571351088) (lf 8121131093) (lf 50031738707987)) (node (lf 1384489) (lf 14832771277) (lf 3178789) (lf 1384489))) (node (node (lf 13490266249) (lf 102816619585683) (lf 1558296054712647754) (lf 3539307)) (node (lf 47832447000599) (lf 106115288604825) (lf 59930564976683) (lf 136351925076026)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 136905641107641) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 16174948553) (lf 3244337) (lf 58827831894059))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 121510666272924) (lf 3375485)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 132507057873069) (lf 136354072559706)) (node (lf 4362346525) (lf 7047094345) (lf 7852499005) (lf 4362346525)) (node (lf 3288703019) (lf 1089990970819895442) (lf 3506491) (lf 3288703019))) (node (node (lf 11745222791) (lf 100617327796375) (lf 128108608643271) (lf 1245208)) (node (lf 6789122479188201341064) (lf 4362575901) (lf 1990771) (lf 6789122479188201341064)) (node (lf 56628540203047) (lf 58829979607051) (lf 3260675) (lf 56628540203047)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 3244369) (lf 1360113478899417102)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 12691900403601361141784) (lf 3342691)) (node (lf 12013756563) (lf 106115288719541) (lf 132506789404873) (lf 1490998)) (node (lf 120407060603027) (lf 106115557171361) (lf 136905641320629) (lf 120407060603027)) (node (lf 7046832169) (lf 8707854109071898132620) (lf 3326245) (lf 7046832169))) (node (node (lf 2885902347) (lf 1089973376486105234) (lf 990912328639266970) (lf 3457393)) (node (lf 3691175943) (lf 7084382990303170461848) (lf 1630362445917274154) (lf 126456722931776)) (node (lf 8117414155484147122316) (lf 6912925767) (lf 136905573990584) (lf 8117414155484147122316)) (node (lf 10994736874783114616842) (lf 63227757764691) (lf 3326259) (lf 10994736874783114616842))) (node (node (lf 11611119757) (lf 1499191) (lf 194621209362531) (lf 3359103)) (node (lf 48932092846103) (lf 12550824091) (lf 1974385) (lf 1982578)) (node (lf 12953329821) (lf 15638012103) (lf 1711438234393477180) (lf 12953329821)) (node (lf 7315365933) (lf 6241853525) (lf 3440961) (lf 7315365933))) (node (node (lf 936836692953890952) (lf 828762948696850582) (lf 127558852821158) (lf 136349643374616)) (node (lf 7969822190145161560200) (lf 106115557187757) (lf 1666395641519816754) (lf 7969822190145161560200)) (node (lf 10847144912192706764806) (lf 119860459298954) (lf 3449251) (lf 10847144912192706764806)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 3342675) (lf 96218677297294)))) (node (node (node (lf 11208351879) (lf 63225610002451) (lf 119311441666201) (lf 3539303)) (node (lf 86321931657363) (lf 106115288719513) (lf 136905372803273) (lf 136351656640566)) (node (lf 120409073868947) (lf 12953551008) (lf 2039929) (lf 120409073868947)) (node (lf 15637749927) (lf 183623811153934) (lf 3162411) (lf 15637749927))) (node (node (lf 11476770955) (lf 7852171315) (lf 6241869853) (lf 3309941)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 1062978719843958954) (lf 136352327729216)) (node (lf 2214780943) (lf 127008023060679) (lf 1990875) (lf 2214780943)) (node (lf 129204361732267) (lf 12470404365078758055954) (lf 3473719) (lf 129204361732267))) (node (node (lf 3154239499) (lf 30239992635415) (lf 16242229475) (lf 3473791)) (node (lf 119307817394327) (lf 35738222026797) (lf 13577380161132188991536) (lf 133056342933606)) (node (lf 1482921) (lf 15638143177) (lf 1056833) (lf 1482921)) (node (lf 15906349229) (lf 16443416787) (lf 3227973) (lf 15906349229))) (node (node (lf 1204243) (lf 35737953558581) (lf 1908841) (lf 119857237147676)) (node (lf 6107144219) (lf 106115557138589) (lf 134706483716307) (lf 6107144219)) (node (lf 127005875314855) (lf 5436448843) (lf 3383707) (lf 127005875314855)) (node (lf 96218677297294) (lf 119311441649815) (lf 3359067) (lf 96218677297294))))) (node (node (node (node (lf 1138823) (lf 62126769446959) (lf 118211594469526) (lf 3244381)) (node (lf 5570256915) (lf 66524279136297) (lf 66527500754985) (lf 133051376877596)) (node (lf 3959644171) (lf 35738222010417) (lf 8121131123) (lf 3959644171)) (node (lf 819750800968704134) (lf 14027432139) (lf 3473695) (lf 819750800968704134))) (node (node (lf 10268778631) (lf 100617462112403) (lf 1794139) (lf 3441003)) (node (lf 1237015) (lf 106115288703129) (lf 1117020816129196200) (lf 126456320278586)) (node (lf 1286173) (lf 1679561) (lf 13872528070709319761976) (lf 1286173)) (node (lf 58827026571307) (lf 7583965257) (lf 3522863) (lf 58827026571307))) (node (node (lf 11476885643) (lf 12148170901) (lf 121510733389981) (lf 3449251)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 7584194605) (lf 128657491050586)) (node (lf 157231907782670) (lf 5973286983) (lf 133056612221114) (lf 157231907782670)) (node (lf 1053944579064430763) (lf 120410953375891) (lf 3391803) (lf 1053944579064430763))) (node (node (lf 3154239495) (lf 101717107957927) (lf 1612345848116297766) (lf 105563317338136)) (node (lf 119307280490633) (lf 4094124061) (lf 132506990739664) (lf 136355548954736)) (node (lf 56628003282983) (lf 7181393995) (lf 3187075) (lf 56628003282983)) (node (lf 26941189316623) (lf 14832803989) (lf 3408207) (lf 26941189316623)))) (node (node (node (lf 1543626759) (lf 11216124835161333661736) (lf 66526426882073) (lf 3162467)) (node (lf 10403111059) (lf 66524816023593) (lf 13282196222757367775272) (lf 105565330604086)) (node (lf 50031738707979) (lf 11806492703664571351072) (lf 8121131061) (lf 50031738707979)) (node (lf 3288670247) (lf 15906513101) (lf 3195173) (lf 3288670247))) (node (node (lf 1812062219) (lf 133603213631667) (lf 1558296054712647706) (lf 3244397)) (node (lf 3691175955) (lf 136902151184553) (lf 58830516477995) (lf 117660629778496)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136904835801273) (lf 8117288054694580748428)) (node (lf 58827026554891) (lf 131955422757064) (lf 3162419) (lf 58827026554891))) (node (node (lf 10537246859) (lf 16443187381) (lf 1859683) (lf 3391869)) (node (lf 963853893275631750) (lf 103916399648939) (lf 132507057627309) (lf 1884262)) (node (lf 4362346521) (lf 7047159881) (lf 1711438234930479196) (lf 4362346521)) (node (lf 4094009387) (lf 5973385299) (lf 3522875) (lf 4094009387))) (node (node (lf 95667109314694) (lf 828762948696850582) (lf 128108608643239) (lf 126454038577176)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 64329148555315) (lf 7969714099905612644488)) (node (lf 56628003266567) (lf 12175328519691929477130) (lf 3293443) (lf 56628003266567)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 3342673) (lf 1360113478899384334)))) (node (node (node (lf 4764917767) (lf 63225878454323) (lf 136903762043093) (lf 3408231)) (node (lf 14161240211) (lf 101717107974297) (lf 132506789404841) (lf 126456051843126)) (node (lf 102814874558603) (lf 106115490054304) (lf 136905641074869) (lf 102814874558603)) (node (lf 7046897705) (lf 5436432399) (lf 3162407) (lf 7046897705))) (node (node (lf 5033385995) (lf 1482805) (lf 1810525) (lf 3482023)) (node (lf 5838659591) (lf 9150449853405433594024) (lf 1630361895557480490) (lf 128655746220096)) (node (lf 8117414157133615890572) (lf 5839052807) (lf 1121530463204868280) (lf 8117414157133615890572)) (node (lf 10994736881380184383498) (lf 63228026216531) (lf 3359031) (lf 10994736881380184383498))) (node (node (lf 13758603405) (lf 31339772796967) (lf 194621209395299) (lf 3383707)) (node (lf 84122774184073) (lf 846779546229620890) (lf 62129722695729) (lf 2031736)) (node (lf 12953329817) (lf 13490512009) (lf 3129472) (lf 12953329817)) (node (lf 12684992683) (lf 7852499029) (lf 3522881) (lf 12684992683))) (node (node (lf 114359947870348) (lf 101167352037526) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 1269787) (lf 106115557187741) (lf 1666395641519685682) (lf 1269787)) (node (lf 100617059377319) (lf 128656552321162) (lf 3482023) (lf 100617059377319)) (node (lf 11745444006) (lf 1540278906820018198) (lf 3424599) (lf 11745444006)))) (node (node (node (lf 13355835527) (lf 11289668611578937106450) (lf 136903762043033) (lf 3178857)) (node (lf 117108257235091) (lf 136902151184567) (lf 136905372803241) (lf 105565599039546)) (node (lf 120409073868939) (lf 12953518240) (lf 66528306077753) (lf 120409073868939)) (node (lf 15637881001) (lf 183623811121166) (lf 3244331) (lf 15637881001))) (node (node (lf 13624254603) (lf 4094107701) (lf 6241820701) (lf 3342709)) (node (lf 100615582834835) (lf 33539064487963) (lf 1941613) (lf 119861129461846)) (node (lf 1812127759) (lf 118210990497927) (lf 1990843) (lf 1812127759)) (node (lf 102815948431499) (lf 12470512451469814947858) (lf 3506487) (lf 102815948431499))) (node (node (lf 122891) (lf 1396146674501828646) (lf 16242262243) (lf 3506559)) (node (lf 101715094462601) (lf 35738222026781) (lf 13577380161132188794928) (lf 136354877866086)) (node (lf 1482925) (lf 8560262142083443769480) (lf 8658034801) (lf 1482925)) (node (lf 15906218125) (lf 14832836821) (lf 3293509) (lf 15906218125))) (node (node (lf 1812127763) (lf 66524279136309) (lf 66528037642343) (lf 1277980)) (node (lf 32437539397651) (lf 106115557073053) (lf 134706483585203) (lf 32437539397651)) (node (lf 100617059360903) (lf 6241755211) (lf 3211543) (lf 100617059360903)) (node (lf 35737416622125) (lf 118211661586583) (lf 3391835) (lf 35737416622125))))) (node (node (node (node (lf 1204359) (lf 62126769446957) (lf 1777753) (lf 3342685)) (node (lf 5570453523) (lf 66524279136281) (lf 66528037642313) (lf 136349911810076)) (node (lf 6107127819) (lf 35738222010401) (lf 7852679253) (lf 6107127819)) (node (lf 1035923583082487942) (lf 14832738507) (lf 3490079) (lf 1035923583082487942))) (node (node (lf 11342651529) (lf 133602945179827) (lf 51133398278219) (lf 3457387)) (node (lf 3691192343) (lf 136902151184565) (lf 1117024664621220008) (lf 128655343566906)) (node (lf 103914386186389) (lf 1745097) (lf 136905641238745) (lf 103914386186389)) (node (lf 58827831877675) (lf 1513271052884082760) (lf 3178801) (lf 58827831877675))) (node (node (lf 13624369291) (lf 16443154611) (lf 121510666338508) (lf 3187075)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 13429734148749316948012) (lf 131956025983066)) (node (lf 1318945) (lf 7047028807) (lf 7852630109) (lf 1318945)) (node (lf 1053944578930204810) (lf 133605092909203) (lf 3440955) (lf 1053944578930204810))) (node (node (lf 385039) (lf 101717107957911) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 119309428007061) (lf 4362575925) (lf 16175169744) (lf 136355683172466)) (node (lf 56628540153895) (lf 6107521035) (lf 3195139) (lf 56628540153895)) (node (lf 25841409253391) (lf 16443416725) (lf 3457359) (lf 25841409253391)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 66526426865689) (lf 3228003)) (node (lf 12013723795) (lf 66524816023577) (lf 13282196226605859799080) (lf 117659958689846)) (node (lf 85232590957988797898440714) (lf 11806492703664571285536) (lf 13724918087124272185396) (lf 85232590957988797898440714)) (node (lf 3825541159) (lf 14027432077) (lf 3227941) (lf 3825541159))) (node (node (lf 2885804043) (lf 133602945163411) (lf 1558296054712582170) (lf 3285391)) (node (lf 5838659603) (lf 136902151184537) (lf 1630362445917470794) (lf 119859653066816)) (node (lf 8117414157133615939732) (lf 5839069255) (lf 136905574121688) (lf 8117414157133615939732)) (node (lf 58827831861259) (lf 1728595) (lf 3277107) (lf 58827831861259))) (node (node (lf 95118293049483) (lf 12685058197) (lf 63229100089443) (lf 3416479)) (node (lf 963870385950048390) (lf 12685107379) (lf 131957302050988) (lf 1917034)) (node (lf 10805813401) (lf 14027399367) (lf 1711438234930479164) (lf 10805813401)) (node (lf 7315234859) (lf 6241820755) (lf 3350935) (lf 7315234859))) (node (node (lf 14027071631) (lf 101167352135846) (lf 128108608413863) (lf 128653061865496)) (node (lf 7969822190145161576596) (lf 4094009373) (lf 64329148424243) (lf 7969822190145161576596)) (node (lf 56628540137479) (lf 120410282221707) (lf 3326211) (lf 56628540137479)) (node (lf 1360112928808026126) (lf 1540279456911474758) (lf 3162451) (lf 1360112928808026126)))) (node (node (node (lf 11208302727) (lf 32439284424723) (lf 119311441764505) (lf 3424615)) (node (lf 14161436819) (lf 136901614297269) (lf 136904835915977) (lf 128655075131446)) (node (lf 120407060603019) (lf 12953551032) (lf 134706416484532) (lf 120407060603019)) (node (lf 12416524455) (lf 5033746447) (lf 3211559) (lf 12416524455))) (node (node (lf 5033517067) (lf 3825639475) (lf 6241869909) (lf 3391859)) (node (lf 5838921751) (lf 9150418326558640242840) (lf 15906726059) (lf 131954281152576)) (node (lf 2214813719) (lf 6912794631) (lf 136904768684216) (lf 2214813719)) (node (lf 102816082665643) (lf 50033618214931) (lf 3408183) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 31339772796951) (lf 133606435250403) (lf 3408255)) (node (lf 101715094462613) (lf 1548349) (lf 62129454063665) (lf 128658296356966)) (node (lf 160532187676712) (lf 14564335817) (lf 1056889) (lf 160532187676712)) (node (lf 15906218155) (lf 14564368595) (lf 3547567) (lf 15906218155))) (node (node (lf 114359947870344) (lf 100617260679318) (lf 127558852591782) (lf 102265050841116)) (node (lf 1946378251) (lf 103916399665309) (lf 1666395090623021106) (lf 1946378251)) (node (lf 127005338443943) (lf 128657491845258) (lf 3514795) (lf 127005338443943)) (node (lf 11745443982) (lf 119311441748167) (lf 3490135) (lf 11745443982)))) (node (node (node (lf 11208417415) (lf 11289920813158069854226) (lf 136903762026649) (lf 3309929)) (node (lf 99516339658901) (lf 101717107875993) (lf 132506789159081) (lf 117660227125306)) (node (lf 981886983818403986) (lf 630857) (lf 13872528070710125199448) (lf 981886983818403986)) (node (lf 1044936279962468488) (lf 183623408467982) (lf 3309867) (lf 1044936279962468488))) (node (node (lf 10403045515) (lf 7852204085) (lf 6241755165) (lf 3252619)) (node (lf 118207768879251) (lf 33539064422427) (lf 7584194667) (lf 1753174)) (node (lf 157232310468630) (lf 127008023044231) (lf 1925339) (lf 157232310468630)) (node (lf 102816082649227) (lf 12470512453668838203410) (lf 3522871) (lf 102816082649227))) (node (node (lf 3154239499) (lf 1396146674501828630) (lf 1892455) (lf 3539327)) (node (lf 119307280507017) (lf 4362575931) (lf 13577380161131920359472) (lf 131957099724906)) (node (lf 12081004712) (lf 1663051) (lf 8658034753) (lf 12081004712)) (node (lf 1062952877763674252) (lf 16443449557) (lf 3342661) (lf 1062952877763674252))) (node (node (lf 3422740499) (lf 35737953558569) (lf 62129454243913) (lf 126454307012636)) (node (lf 50031738724379) (lf 864795044787683500) (lf 16309313715) (lf 50031738724379)) (node (lf 127005875364007) (lf 7315497035) (lf 3244315) (lf 127005875364007)) (node (lf 62125695688749) (lf 118761685926086) (lf 3473755) (lf 62125695688749))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b52374c3570655 0x1742375c6cd08fa 0x42409f46ed8caa 0x17562bc85d48ddf) (w 0x174c321c6450c85 0x1bc608486a28ba7 0x147a379c41b0655 0x42435246f588fa)) (q (w 0x194c2aa46f78d86 0x1954320457b8af6 0x1bee32a86528df3 0x18622e1c6550b85) (w 0x1bfe23486fd8aea 0x155437dc6fb0c81 0x1c0e32085208e03 0x129a2dac6f90b69))) (q (q (w 0x8bc13846f98336 0x15e42c4422f817a 0x1c1e0b581e88e0b 0x1552384c2050621) (w 0x15e432f470b8cba 0x100a2c4c5890aaa 0x4240a0470d8186 0x1c460d581ea8e1f)) (q (w 0xc2a2d6c6470b59 0x93428c471385be 0x80c24484da8a33 0xd3c1ab84028e2b) (w 0x1c662e185d08e2f 0x176a38dc1510d61 0x110419186050c7e 0x1c7620e85368c0b)))) (q (q (q (w 0x179a38fc2a502bd 0xb0413145e78c6a 0x17a630585e88e43 0x2a2b9c5730b71) (w 0x17ea391c113022e 0x15dc2e545fb8caa 0x1c9632785c48cab 0x195430047278b02)) (q (w 0x44408a800a8cab 0x1cae2fd864a8e53 0x164c19185710bbd 0x196632c85548e5b) (w 0x1bca38fc2ab0e3d 0x5fc0fa46f3882e 0x1cc62ba85a28e5f 0x47e0908009023d))) (q (q (w 0x16f2090c5b504c1 0x16d62c382610aee 0x160a2fac6450be9 0x18d432d47338ae6) (w 0x1cde2aa85a30e6b 0x15e42d2473983da 0x1cee0dc81f68b4b 0x193239ec17f04ed)) (q (w 0x15dc2c3473f8c9e 0x1d0620e85328aef 0x1ac43a1c2830da9 0x19242c647458d26) (w 0x164a2e0c1570b82 0xc5a2b8c1570ae2 0x6fc005459385e6 0x1c942db47478d12))))) (q (q (q (q (w 0x1d2613182c70b6f 0x1b522fec64f0bf9 0x157436a474b8aae 0xf9409480a28e9b) (w 0x16140a140a3849e 0x7ea094c5a30aea 0x1bb4329424f82fe 0x119a1f2c555061e)) (q (w 0x113c36745a388fa 0x19f407d86c08ca7 0x1d3e09481ec8ddb 0x105c3a8c3c30801) (w 0x138c1ac84a48ea7 0x5d40fc475589ce 0x1976305865c8eaf 0x16240a145878b0e))) (q (q (w 0x1d363a686d08eb3 0x1d6e1ab835b09d1 0x1b022bac5750c65 0xb223aec67d0876) (w 0xada3afc2e50356 0x18e23b0c15902ba 0x171e2e386398c8a 0x1d8e01d804100e1)) (q (w 0x138c3b2c38d09a1 0x1da60ce876789d2 0x1dae348816b0d85 0x158a3b6c19d06b9) (w 0xc2c5876f8c8e 0x6940d6877182ae 0x1dd632786368ee7 0x18523bbc1ab03dd)))) (q (q (q (w 0x1ad230ac6370c9e 0xa31bc6e10506 0x13d22b1c5650ac6 0x16dc13145658a0a) (w 0x16823bcc219058a 0x19ca2e2c5c50c9e 0xc5a3bdc2810506 0x5640ad877d8602)) (q (w 0x15e62bc85cc8eff 0x192a2e6c16b08d1 0x16dc12e45c38b86 0x189e31a86268b6f) (w 0x7540fb45c98b92 0x1e0e10c82c68f03 0xb223c2c1ab0965 0x188a2e4c4b30b92))) (q (q (w 0x15e416246238c9e 0x17be32385ee8f0f 0x9c23c4c4bf0aa5 0xa1c35d478b841e) (w 0x1e3e25f84dc8f1b 0x148230bc6450c2d 0xf7419541218242 0x14dc12685168f23)) (q (w 0x113c35a47938a5e 0x189c25947958d66 0x1e6639881ea8f2f 0x1e6e18e82490635) (w 0xc8c001876f0bb1 0x84410b87708bb3 0x13c17e812a8edf 0x1cb639681568f3b)))))) (q (q (q (q (q (w 0x112a015c02b0655 0x1c32224c4490652 0x674299444b8de6 0x324005470d8a5e) (w 0x2a409f479f818e 0x1e8e11282708f43 0x148e2aa86fb0a45 0x17f432b47a58a0a)) (q (w 0x1ea62aa842b0f4f 0x1eae1b083670bb1 0x1eb61ac834f08ed 0x1e843d7c7270591) (w 0x1ccc0a147a181f2 0xbac18647b184be 0xe4426847b38ab6 0x1ede25f84ae8f6b))) (q (q (w 0x17623dcc49109d1 0x10ba1d8c3b70762 0x4fa3ddc36501f6 0x161c0a047bd81f2) (w 0x19622c3c0670aaa 0x16e612f85b90c8a 0x12a322c589027d 0x125423947bf809a)) (q (w 0x195c2aa47c182f6 0x1f16326864f0f87 0x19742fb47c78a9e 0xccc1f9865d8aaa) (w 0x5e414f82748f93 0x1934327865682f3 0x193e3e2854c8c9b 0x18622efc5df0645)))) (q (q (q (w 0x17da30cc5550e6a 0x19342a945f78c16 0x15e432f464d8aaa 0x1cd62aa82cb0caf) (w 0xc723e5c34307fd 0x175c2df47cd82aa 0xffc01084008b7f 0x1f3e17282c68baf)) (q (w 0x1f2a3e8c5bf04c5 0x8413a45d78bae 0x196c2aa47cb8046 0x18ce31986350cb7) (w 0x7c0c3463589b2 0x4fa3e9c26f04e2 0x5ec23947d5816e 0x176e2ed83228faf))) (q (q (w 0x11c423980230681 0x11c437c84788fb3 0x1f6e248852e8df3 0x10ba251c19b0945) (w 0x177419147dd8212 0x155437d85248647 0x1bee20f85328bbb 0x1552300c60b0c01)) (q (w 0x2dc12f460b8cae 0x182e30582c68caf 0x10b23efc2d7062d 0xe623d3c5550f4e) (w 0xa7429947e18666 0x1bd62ae86f48fc7 0x5e23a9c0bf0ea5 0x157438a41798182))))) (q (q (q (q (w 0x15b62b680028e2b 0xa2b7c56f0005 0x15a400145678ace 0xe2b580028ad3) (w 0x55a2b5c58b02ad 0x163c0ab458b8b1a 0x55e2c881568b1b 0x18322aac65f0aa9)) (q (w 0x191c2ca458f8c8e 0x1656323859a8b23 0x162a2b3c6490acd 0x18fc307458b8c92) (w 0x15a631f85688b37 0x176a2c6c63f0b19 0x18bc00145db8c7e 0x17c630485f08007))) (q (q (w 0xc8a2b6c6090ad9 0x173c2d943238c12 0x15be2e7856e8b67 0x1e822e7c55b0e25) (w 0x102419146098292 0x4f41cf460d8816 0x17d42f3843107ea 0x1f0c32c865b0bfa)) (q (w 0x18be1b287e08c1f 0x1f3a31fc5fd0bc9 0xc14290464781fe 0x1cfc32084db0a9e) (w 0x196c3e1857b0aea 0x5e00b81868c93 0x1cb232fc2dd0619 0x1742389c483090a)))) (q (q (q (w 0x18cc26e47a18af6 0x1f862b685b08f9f 0x50c05a80af0add 0x1f9e17485708fcb) (w 0x17623f4c5110fb5 0xc6a3f5c335065e 0x10ec3dd47ed85fa 0x1fc604883c88fdf)) (q (w 0x17ca3d0c7a10621 0x69c39647f38ade 0x1fde13c87de8feb 0x10123e7c4bf0f9d) (w 0xb5c18d47f9867e 0x1ff605386448ff7 0x139a3ffc5d50619 0x10b2400c553097a))) (q (q (w 0x13be2a8864709de 0x1cb2323c01b0015 0xc6a262c4c50986 0x12443ec480385e6) (w 0x201e26584e2900b 0x13be21d80ff09dd 0x15323d4c3650f51 0x2441e54809897e)) (q (w 0x131a405c40307fe 0x124c238480d8c5a 0xea4195480f8676 0x139c1ac84e29023) (w 0xef42f886109027 0x314201481588a6 0xe041be8398902f 0xdd61c483749033))))))) (q (q (q (q (q (q (w 0x11421c4c2570439 0xbec0af481b8c22 0x207e0618404903b 0x12ba410c1530639) (w 0x1882411c38306fa 0x141440448258ae2 0x209e013819e9013 0x20a623c835308e5)) (q (w 0xf92415c2430461 0x2d43d5482d85be 0xfbe19983ee905f 0x131414682090615) (w 0x154c2a8850d0a16 0xe8c26184d89063 0xc9c19d880a8987 0x20d624984e89067))) (q (q (w 0x20de22284430655 0x20e62c6859d0365 0x61241dc29d062d 0x61623984710046) (w 0x9dc13a82410465 0xee405783f4907b 0x210624d832a907f 0x105620c84150655)) (q (w 0x210e23883510fb1 0x2116210841f0655 0x1e4a423c2af0639 0x212624887db07c6) (w 0x1ba61ee838b0dd1 0x212e193849b0f25 0xc32426c2af0a6d 0xb7c187484f85be)))) (q (q (q (w 0x214e2cb817090a3 0xd6619383590f25 0x215632c863909e1 0x145a42bc2970a65) (w 0xa8429b485984a2 0x217601380f090b7 0x197632e83b507dd 0x4fa42bc51310ad)) (q (w 0x14c038485f814e 0x13be17284ee90c3 0x14ca431c4c90655 0x162c2d448658a2a) (w 0x12440c3420b8416 0x27404c458b893a 0x16a62828550813b 0x219e10382090ae1))) (q (q (w 0x1216242816708c9 0x143a434c0b70285 0x1e4231dc3230c76 0x1c14377486b870e) (w 0x214e0c6885290db 0x872437c1db0635 0xf5c1e545af8b5e 0x11c41ad86f890e3)) (q (w 0x195632a82c88df3 0x18a2439c0a70f61 0x15e416446298bd2 0x21de2df826090eb) (w 0x1386195839109c1 0x14da43cc49108e1 0xf8c42c487b855a 0x21fe1ef851690fb))))) (q (q (q (q (w 0x94429848818a62 0x221607f842c9107 0x2a443c7450a41 0x1a6a048c01f0122) (w 0xb942a94889851e 0x121c24484c49117 0x404082856e911b 0xa2c173830c911f)) (q (w 0x7f4100856a9123 0x40c083856c9127 0x7f41008156912b 0x226603581f8912f) (w 0xc721ebc3d70fe1 0xbf440e47f18556 0x4c404481349137 0x22760cd81888113))) (q (q (w 0x57a44fc17703e9 0x228e17988a185e2 0x502452c0ff0ebd 0x107433548a781f6) (w 0x22ae14087451153 0xb943af85c30f11 0x185630a84f08b87 0x100a456c5030a69)) (q (w 0x1d52048c3ff0122 0x21c420148af82b2 0x22ce047800a9163 0xd0a45ac4c10a9d) (w 0x22de202840106a2 0x9d245cc1cd0ee1 0x6ac36748bb82fe 0x22ae4558692917b)))) (q (q (q (w 0x14fc45ec8bd0d45 0x16dc16348bf8a86 0x17162e282c48b6f 0x56c0cb823304e1) (w 0x1012460c83d030e 0x5943b848b19162 0x86427a416582da 0x23163ba84f49187)) (q (w 0x972463c5a503d1 0xd4c20148c98432 0x78c16248cb86b6 0x17162e281ee919b) (w 0x233e32185050a41 0x11ca468c16b0d99 0xb8416248d38922 0x1d6c43142e18422))) (q (q (w 0x235625f854e90c7 0x7ba46bc44f09e5 0xccc1ce41298252 0x1cde39b81ee91b3) (w 0x1a4a46dc0670eb1 0x15403c48d191a2 0x237e156815e91bb 0x155226cc55909b1)) (q (w 0x238616f87878f0e 0x6c4471c56d0b3d 0x7d40ea81c68363 0x7d401f864691cb) (w 0x55418d464783ee 0xb5429e823091cf 0x23ae414834091d3 0x1ab635983330d59)))))) (q (q (q (q (q (w 0x7d222bc45708e5 0xf641e448ed832e 0xf2620183c891df 0xe62465c8cb0949) (w 0xf1c45b48f186ca 0x23d60be827691e7 0x22c246fc2a711bd 0x23c47448b18a7a)) (q (w 0x113c34a48f785aa 0x23ee178831891f3 0xc7247ec06903ed 0x1a400548ff855a) (w 0x1ae03581f29203 0x150429e845d08e5 0x6400f81f89207 0x116a483c8b3120b))) (q (q (w 0x128a484c4bb0a72 0x14c4299835b86b6 0xc9c25185369217 0x2436485851707be) (w 0x23b40fc8041038d 0x136a476c19702b2 0xa4076490f88fa 0xe22489c1551223)) (q (w 0x138a1c4c23700fe 0xd9421749158922 0x24661d5832a922f 0xd0a30ac61508c5) (w 0x246e1e5880b000e 0x18d62ac84bf0c69 0x11ca48ec1ab0961 0xa742c9491f8932)))) (q (q (q (w 0x248e2ad86b09243 0x1bfe22786ff0cb5 0x1d52048c0230121 0xa7429b492583b6) (w 0x1036206866a924f 0xa6418e49298daa 0x13f404b82329257 0x24a435f44fd848e)) (q (w 0x24b602081f49253 0x9d4137808f0465 0x24b649681f8925f 0x1d9c29883df10c5) (w 0xb3c13748638a6e 0x66c0fc4931925e 0x24d624e87669267 0xc6242fc14910bd))) (q (q (w 0x1bd249bc2af05ea 0x27c07949398e02 0xf5e1fc83d69277 0x24da1fcc40d0d7d) (w 0x156c428440d82a2 0x1e3e2ac878e90a3 0x1e222d4c5570b51 0x32447a47898ab2)) (q (w 0x22462ab889091eb 0x170a455c3031155 0x56449a45c38ab2 0x24de2ae8938926b) (w 0x19223d2c5570f49 0x156426146498aae 0x22c62a188b08987 0x20b2404c55d1011))))) (q (q (q (q (w 0x156c470482d8ab6 0x24e60be883c91c3 0xc5a49ec44f08c9 0x11bc44e493f8ec2) (w 0x75c0e340238046 0x13424a0c1f5125a 0xccc2334943864a 0x251e0b081f8928b)) (q (w 0x11ec3b3494980b2 0x8cc00381869297 0x253e03784e6929b 0x25460bf81750ea9) (w 0x12924a9c01904e9 0x20a425344a59286 0x2094246482988e6 0x14c41238270891b))) (q (q (w 0x1b6c23e86e6904b 0x1b5c23e86e08db7 0x250e149815e8dcf 0x10c2475c8eb08f1) (w 0xd9425a495586ca 0x256603784e892af 0x249c29883df10b1 0x9c24adc49d1076)) (q (w 0x88c0af495d818a 0x25861ed851692bf 0x1a6a4b1c5050dc5 0xab418b49658a0a) (w 0x25a623e852092cf 0x1e424b5c1530635 0xd46200840506a2 0x7ea3c8c01b12a5)))) (q (q (q (w 0x88c28b495380d2 0x12943b3496d845a 0x25be0638270894b 0x16a24b8c17f04dd) (w 0x249a3e2c5570f8a 0x21fc29b49279102 0x147a4b9c53110ff 0x155c262888d0816)) (q (w 0x25d610c825e911b 0xe7a4bbc06f0635 0x57a4bcc70b0bd2 0x894137497b8532) (w 0x25fe07c867a92fb 0x17224c0c4910309 0x2ac3a445c98356 0x1d2622786c28157))) (q (q (w 0x25fa4c1c3650d81 0x29c333497f8212 0x140484667816e 0x261607d86768123) (w 0x198e33180a90d3d 0x199c33080a90d1d 0x5ac053866c8d1f 0x231e4638554930f)) (q (w 0xe7a4c4c5590cb5 0x2dc130498b80ce 0x7a401788b8931b 0x9e418a498f83da) (w 0x264e07c885e9323 0xc3a4cac0670281 0x19c0f64997840a 0x266e10b82629333)))))))) (q (q (q (q (q (q (q (w 0x26760c7823f02ad 0x2a4cfc29d04dd 0x126443d49a18186 0x268e491870a8933) (w 0x1b423a7c0670e9d 0x29c33549a58ab2 0x26a610c88e0934f 0x15b24d5c14d0cd5)) (q (w 0xed446149ad80b6 0x143c2d9863c9187 0x247210fc23b043e 0xa0c3d0423b897e) (w 0x195632a842e8b67 0x4c20eec1dd00e9 0x1c0429049af886a 0x1f9e17387e68e03))) (q (q (w 0x8fc28788670c79 0x60c06082749363 0x26d6275892e9367 0x5c24dbc61108a5) (w 0x14742a749b98026 0x134095451d89b6 0x186630c84649377 0xc524dec1c303ed)) (q (w 0x189c25849bf85ae 0x270e08285629383 0x247a4e2c4910a61 0x1634406417782ee) (w 0x247e23d8472901b 0x271e48a81d70ecd 0x272625f89c11311 0x1fa243ac8750aa9)))) (q (q (q (w 0x12ac21749cb880e 0x6840fb49cd8aa6 0x274617e815e939f 0x14ca4e9c05903f1) (w 0x158a4eac513054e 0x90418b49d78166 0x33a4edc24313b3 0x6c44e49dd8136)) (q (w 0x27862c8856a93bf 0x148a4f1c61308a1 0xf8409a49e59252 0x25a62ae896887c3) (w 0x123a4f3c2051059 0x11a62328469068e 0x139c3ad83910655 0x7bc09e826293d3))) (q (q (w 0x270e08089c293d7 0x5a40b189ed8ad6 0xb1417089eb05c6 0x15e42df85a50e6a) (w 0x2b44eb49eb8aaa 0x27be153831893af 0x26b23c3c1ab0f0d 0x68c0f449ad80c2)) (q (w 0x27a61ee89e893e3 0x139c27484cd1081 0x24661d4891893e7 0x6ac16249f393e6) (w 0x9bc496890693eb 0x2432483c17f1176 0x7d24fbc90b048e 0x71c0fa495192a2))))) (q (q (q (q (w 0x6743eb49f9925a 0x9ce0b082728faf 0xa8c24b84210a6d 0x27ee31084688843) (w 0x92413749fd8ae2 0x19c38749ff8486 0x1e161b287849403 0x138a501c175125d)) (q (w 0x1f84110486390c6 0xbdc17c815e8443 0x15a42bf810e8fc3 0x15fe0fc8688821f) (w 0x281602c816103ca 0x24d2110c0830441 0xec0994a078382 0x282613d856a8077))) (q (q (w 0x7ba505c1db1229 0x18444a4a0d8066 0xf8e1f1896c941f 0x19863bd88890cc1) (w 0x1dee3bd878d0cc9 0x2a43c6c0670285 0x284610283e49113 0x1ce2319c63309bd)) (q (w 0xa540af473982d6 0x5ac19986fe9427 0x12425c8374942b 0x1a0c07d86c68093) (w 0x12e605288da86eb 0x1912453c705114d 0x83c3054a178212 0x286e0bd892e9433)))) (q (q (q (w 0xc440b0827904e9 0x124429b4a1d83da 0x1af405b8690943f 0x288608185d88d7b) (w 0x1e2511c95f0fa5 0x4243454a258742 0x28a602a812c944f 0x110e22180a10259)) (q (w 0x24ba515c09f01d5 0x12542744a2d8336 0x217614f885c945f 0x3ba05dc57d0175) (w 0x248c46d457d813e 0x18ee1a5863a9463 0x28ce2af82050b65 0xe9a508c5611421))) (q (q (w 0x14ca2edc5db0bd6 0x86430545eb92da 0x28de1b28680946b 0x13da4a2c16b1289) (w 0x5a51cc219076a 0x76c3b340178332 0x764096419989c6 0x23344644a3b85fe)) (q (w 0x4342b648cd8432 0x1704148410b8216 0xa462898530821b 0x10c22e0c3b30bb1) (w 0x24f21b5c10706d6 0x229c3014a3d82d6 0x1aa40d586de914f 0x1fbe45387ee947f)))))) (q (q (q (q (q (w 0x1aaa2e2c1ab0b89 0x23fa453c6cb0212 0x27fc4974a4182a6 0x29160a987ec9487) (w 0xc5a523c3df0801 0xe1c0254a4985fa 0x292e149897a8097 0x54c40ec81d0631)) (q (w 0x1e943714a4d9492 0x286e0ad8a1a949f 0x288e14e89211445 0x24c2527ca4f0dc9) (w 0xa6418b815b02f6 0x256e14c895a94a3 0x8ca529c47d0bb9 0x12543b34a55848e))) (q (q (w 0x256c5114a5782b2 0x211e0aa884694b3 0x296e0a8889b0629 0x1a8252ec0a50eb1) (w 0x1e8a52fc67701f6 0x243449747a3817a 0x298e113815e94c3 0x24be3e9894d125d)) (q (w 0x1b8c36f896311ad 0x235628288d48dc7 0x25363de86ef0cf5 0xc52532c4bf0c9d) (w 0x5643be4a6782a2 0x209614b88248efb 0x243a384c5610e11 0xa74493490f8aba)))) (q (q (q (w 0x20c62b08830924f 0x16ca1acc35706b1 0x15643e7455f8abe 0x1b9437186d88b67) (w 0x1f3e0eb815e8dc7 0x232c0ad82991459 0x29a625f86ce945b 0x155438288890cd5)) (q (w 0x29ae0a9867c9113 0x3e4335871b0cf9 0x51c3ac81410152 0x222238dc70b0aee) (w 0x222635f814702aa 0x23ea054c0a90f79 0x24ac401815f0526 0x29be27786c094db))) (q (q (w 0x1b54369875d0f89 0x29ce2a086ce94e3 0xc7253ac1490f79 0x9e418e4a778536) (w 0x1b4c49487a514f3 0x1f3253dc8890daa 0x29ee53d8a7d8536 0x29ec53fc29d0639)) (q (w 0x222418d4a7b9112 0x1a8c1798a4a9503 0x292e5408889063a 0xfe61fc86eb0bb9) (w 0x19f2540c8890639 0x57c36087ed114a 0x1f0c392853b0d9e 0x29ec29c88891256))))) (q (q (q (q (w 0x222654082931496 0x2a452c1530601 0x1e943694a4b8456 0x1b5414d892904f2) (w 0x5fc4144a7b862e 0xe00185ae9503 0x16be2ee87a50db5 0x1641668a5d04d9)) (q (w 0x228c0ba875703ea 0xc4c0a388890d12 0x12943aa426d94f6 0x19f430486a2859b) (w 0x7dc0d086bf0cd6 0x1afc38d86a2894b 0xb5c18184a500b2 0x29ec13688890d12))) (q (q (w 0x29b4136c15502a6 0x293c2d786d4894b 0xa6c0ea872f1252 0xc6c18e830104f2) (w 0xbf44bd45af8f36 0x18263cd831b063a 0x222434484a50b5e 0x1e6c0af44a584da)) (q (w 0x254236dc92b0b5f 0xc6c34481db03aa 0x222413684a50db6 0x15dc054866a84db) (w 0x1a8c35f867d0e16 0x9b429e8153028e 0x9e41fc40a982aa 0x1b4405486d5063a)))) (q (q (q (w 0xc6c49688e487f3 0x29dc1fc44a582fe 0x1a2429c80a9094a 0x2a613688890a7a) (w 0xc5c3bf89250599 0x1296445867c87f3 0x15ec325875d0d46 0x1a7c33183f08e5f)) (q (w 0x1d5425e872e87e3 0x27e2331c3f90532 0x1d9c166869f8336 0xfc438d86be8e5f) (w 0x27942818501075e 0x1b5432c85f51252 0xbf418b827904ca 0x116418186630fda))) (q (q (w 0x75c0fb80591282 0x1a2429d872f115e 0x2a429c88890a7a 0x7544bb43f184da) (w 0x24b40fc84e7038e 0x1a240bf894103ea 0x14e444483f10a7a 0x1cba1f8c26d0152)) (q (w 0x1a2418b83f905fa 0x1a22331c5390a7a 0xa6c331871b920e 0x222413680a907e2) (w 0x1b4446a86ce8153 0x15ec325826d8da6 0xc5c16b86d507e3 0x1dfe0a4867c8eaf))))))) (q (q (q (q (q (q (w 0x24dc2bd80d30e05 0x19ac28286eb11b6 0x1b4c36886cd0daa 0x1c02069c31d028e) (w 0x1b4436a85050dd6 0x34c380c2790da6 0x9b2069c53d0d12 0x15ec325831705ae)) (q (w 0x228c0ba89308e07 0x1c04069831705e2 0x8b43ab40d38a7a 0x2a4069829b12ba) (w 0x1c043ab40d38a82 0x22263ae87888eaf 0xc5c29d815305ae 0x15ec32586cf063a))) (q (q (w 0x1a8a46ac6d10eae 0x1d7425248e581a6 0x1d72252c4bf02a6 0xc6c16b878913a2) (w 0x15ec325853b094a 0xa64149875711ca 0x21d2252c6cf11aa 0x1b1c21d80ff139a)) (q (w 0x192c36f82e50a76 0x24963e185fd0af6 0x57c4928a450d05 0xa4c14c84a50d52) (w 0x34e3ab80d311aa 0x14fc3698a6f0cf9 0x192c2aa857901a6 0x23943e185fd0af6)))) (q (q (q (w 0x280a252c0d30a72 0x2084252475782b6 0x34e06985390e02 0x15c2252c5410e05) (w 0x177c38a826d05da 0x103c21f86310c96 0x724532857b0822 0x57c25f85050f4a)) (q (w 0x1b3c33e86d30cd6 0xa6414d829304f2 0x1b442a084a50d12 0xbb614c890684db) (w 0x150422e826d1502 0xb941f8426d81a6 0x29c21f8c67d0d46 0x104633e86a305ca))) (q (q (w 0x9b613683f10a7e 0x3e42e1853b0eb9 0xfc633e86a30d9e 0x10fe17280f9058d) (w 0x14e429e83f10d11 0x9da1f8c6d104da 0x2a0449684ff0f3e 0xfc40bf89070532)) (q (w 0x34e06980a904da 0x1694388426d82a6 0x12964a1881c87e3 0x1b54069826d0c11) (w 0x9c4052878c81a7 0x101c25c840084db 0x83c13682790f4a 0x1dd427884f3075e))))) (q (q (q (q (w 0x1f0c282844f0aee 0x1b3436986cf0e16 0x2a42a081470d12 0x103c38945c394da) (w 0xa6c3d285210cd6 0x83c10a826d04f2 0x130427984b506fe 0x141422781ab123a)) (q (w 0x1a8c36686d30d9e 0x1c2c2bb857b0c82 0x1a243e187750c46 0x54c208426d828e) (w 0x9b62e1826d0a7e 0x1a8c07c81491329 0xa6e3f684a48293 0x15dc33581490cfa))) (q (q (w 0x9b4495870b14fa 0x52636a85c30d12 0x19f438586010f75 0x150c36786c10eba) (w 0x21d2136c1530a82 0x3e43518411117e 0x1a24351867d05ca 0x103e0a9826d06ff)) (q (w 0xa6c2078a6d06fd 0x5260a4840f14a2 0x21d407f853b0d81 0x19f436782e50356) (w 0x1df21bfc6890d46 0xdfa207c15b0532 0x5260a4853d0a72 0xa6c0a4437f82a6)))) (q (q (q (w 0x245a0a4c37f1256 0x1b3c385829b8c02 0x9b61368a6c86ff 0x9a40fb8a2d12b1) (w 0x1cbc1fc894103ae 0x24021fcc40f0eaa 0x276c149817d12de 0x12dc0af81f503ee)) (q (w 0x103c3aa83f90996 0x34c054814904da 0x103e14c875687f3 0x1b6a1fcc15307f1) (w 0x103c3aa83f910de 0x9b6069814904da 0xcac1e08a470a01 0x99446584e90e2e))) (q (q (w 0x22bc266894104d2 0x198c22c872f0532 0x2a413685390a7a 0x2a6069814903c2) (w 0x1f3c0ea897709cd 0xbb4483829302be 0x2a40bf81f503f2 0xb12054c0d30292)) (q (w 0x512069c2d70342 0x5d4496414980ce 0x9b603489bc84cb 0x20f2149c06703dd) (w 0x3aa14cc277012e 0x4aa075c09b029e 0x18fc47842ed829e 0xf9e1f3813287f3)))))) (q (q (q (q (q (w 0xae24f802b06b9 0x20421aec3dd0bad 0x1d8c22180750052 0x103e47e804d00d2) (w 0x19da208c3b90b81 0x57a24fc2df05d6 0x1f5c50d44a58e76 0x17062e38782899b)) (q (w 0x210a2e1c44f0c29 0x24d44c045c78922 0xfe61fc89168c13 0x100a30ac77b0d19) (w 0x200200cc01d0032 0x1ac42bd82df0c96 0xfe231fc923086a 0xcb436786c10212))) (q (q (w 0xe2c22383d907fe 0x14e421a863f0742 0x18fe4d586b087f3 0x1d9c331c19d02bd) (w 0x291441081530f36 0x11241fc86778a72 0x1f74395878887f3 0x1b04367898305be)) (q (w 0x10d436dc6b10da2 0x27ba380c3f90a72 0x273c344470385f6 0x1c3c50084b300b2) (w 0x180c2ff87050c4e 0x1b3c4c184bf0fba 0x10d42ffc6d10d82 0x1fec3c446038a72)))) (q (q (q (w 0x260c3ee85fb0c96 0x1c4e36886c10d9e 0x14e421a8603028e 0x14f435183f90e02) (w 0x180e0a5867a87f3 0xf74223838b13d1 0xfe429c84350db6 0x3fc172865487f3)) (q (w 0xafc3c4465586ca 0x180432584b3122e 0x2624385857b0c4e 0x112236dc4bf0ab2) (w 0x17fc1fc84498cee 0x1c4a2ffc539086a 0xfe42ff81470892 0x14f43518539086a))) (q (q (w 0xc94193844687f3 0x17fe0b587368893 0x23fc3f6870302bd 0x1c0624e885a8cef) (w 0x1ac236dc3650db5 0xa8c4ae470385be 0x1cae53486d08e27 0xc6239bc4bf0f09)) (q (w 0xd943db473b8482 0x1dee50086c08eaf 0x19f2225c33d0895 0x1e16358877d8296) (w 0x3b23cfc5b5027d 0xc2a3ddc09b017e 0x3ec42f47d7840a 0x1f7633986870d36))))) (q (q (q (q (w 0x3ca400c1811131 0x6dc0ef4811804e 0xcfc0c0847883bf 0x208617a831a903b) (w 0xf641ae484382a6 0x216e23d84e486bb 0x21be36c816b0d31 0x18b244cc6e913d1)) (q (w 0xf5c138459b8b36 0x175c1ae891a87af 0x31c005435d87f2 0x21fa316c27711ea) (w 0x1a2243fc9c50922 0x127443d48af83ee 0x2196153886490f7 0x1274156888110f5))) (q (q (w 0xf5c280488182b6 0x1f4c121892e87af 0x6c0c448bf9446 0x7d44ef81f69197) (w 0x4fc377898491ab 0x23d6178831691cb 0xa74490895b02be 0x11a60b084689203)) (q (w 0x1f6c50f824d12c1 0x246e026812c849b 0x1c6a492c5411269 0x24ae4cb830d04f2) (w 0x7d447581bb08b9 0x8944b749439002 0x31e063875092a3 0x77a3a8c0670739)))) (q (q (q (w 0x25820efc2f900a6 0x25de1388401048e 0x276c4b788fd0015 0x76c4a7496f82fa) (w 0xfee1fd8536929f 0x17624bdc0f90281 0x22e24c0c3cf010a 0x1f40198013031e)) (q (w 0x50c0a081ed03d6 0x22e611e87050b4a 0x5ec24a829f104d 0x209e0ca848c892b) (w 0x175418888b9061d 0x17542d28a1c9173 0x25de4bb8534930b 0x55c13d82d90615))) (q (q (w 0x5a40d181a90ada 0x16940f681eb02c6 0x1ba407949958baa 0x16240a249ab825a) (w 0x273e3748078937b 0x192c41849d181da 0xb7c2aa857b0baa 0x39403c48318ab6)) (q (w 0x11024efc055025a 0x17f421849e58c0e 0x11e60bf847893d3 0x230a3d3c3b50f4d) (w 0x113c37045c18b82 0x27be10c86a89187 0x74e0e981cf0591 0x170230ac6610c29))))))))) (q (q (q (q (q (q (q (q (w 0xb42b145c181fe 0x280e2a181c48cc3 0x3cc078801f13b9 0xac4013871d033e) (w 0x10b20cfc49d0e02 0xed41fa442d876a 0x253447286a08e03 0x13cc31c865891cb)) (q (w 0x1f641a78470929b 0x27762fb83f488e3 0x17a40a283ed073d 0x231646287c287db) (w 0x10dc218836b1441 0xcd419785fd0872 0xd9430787c30f52 0xe5c1fa432f876a))) (q (q (w 0x155219ac431028a 0x1e5c32d47ff8ffe 0x1541d480788f2f 0x287604d812c9437) (w 0xa42441c2491105 0x189c32d4291854e 0x12fc2ac87c69443 0x7dc46581f48f8f)) (q (w 0x288e04b82309197 0x1c2a516c2050f41 0xd943cb4a478bd2 0x293e15283168f2f) (w 0xbc00681a70ee1 0x15dc32281410592 0x29463e187250e16 0x177a317ca470c5d)))) (q (q (q (w 0x193252ec3a50746 0x14143274a6585be 0x1cfc4e682c88c9f 0x1c3c2c087250bfa) (w 0x14f436f86a905ca 0x52c32f4a698a72 0x254e0df89528cbf 0x1f0a536c25102bd)) (q (w 0x180c3574a719246 0x29de21d86808c07 0x1a7225aca210969 0x1a02510c6ab0506) (w 0x4243544a7b81f6 0xe0c4064a7d8d8e 0x2a163e885549507 0x7a239ac2190e69))) (q (q (w 0x1c9c21f41e9840a 0x3e43938144950f 0xf341df4a89887e 0x143a1dfc3f307ea) (w 0xb7c532854f07aa 0x502287c57b0c96 0x9ec13f82db13da 0x1e841f287050166)) (q (w 0xc0c49185550eb2 0xb1c16c856a9517 0x2822546c13d13ae 0x2a3432285b91386) (w 0x248c2aa85790ede 0x7445414a098606 0x1740318a08951b 0x2a2c16d827f151f))))) (q (q (q (q (w 0x15ec2e8830f0622 0x285a545c3031246 0x53c4884a91814e 0x2a4e088812a9223) (w 0xf5a54ac15500f1 0x113c4a64a978a76 0x7ee16881fa929b 0x18fa0a6c14d0d61)) (q (w 0x1b3254cc147063a 0x269446d46538ca6 0x1e3e102878e9537 0x30454c89230971) (w 0x1a2225cc2671496 0x1e4413584b903f6 0x1e9a0fdca4b04ce 0x1b4c35f86c10dda))) (q (q (w 0xc5c4d282f50eba 0x8b44808543045a 0x99c52581fb0192 0x1f1c53d864483f7) (w 0xccc38044b98ab2 0x105442280cc8ab3 0x1b2446b86c4819b 0x1a1446b86808d93)) (q (w 0x1b0a342c6c901f6 0x1dd4342867f01f6 0x1e144918a710c8a 0x29410785330a06) (w 0x88c43f8a590a82 0x7ec1338953045a 0x27ca342c54304d6 0x1a14066c0cd0652)))) (q (q (q (w 0x12740af80050456 0x99c11681fb12e6 0x33429946858446 0xf9c4b640cd800a) (w 0x1a1402780cd07c6 0x12740af82d31262 0x88c115822d12e6 0x13e13581fb04ce)) (q (w 0x7ec0df826b03e5 0x33634481fb00d2 0x4ac05080d90bd5 0x2a643c28115009a) (w 0x99c0fd81470632 0x3340528a9a83f7 0x13e167804f03f6 0x51c3c281151235))) (q (q (w 0x7ee0a38070819b 0xc72111c5890e1d 0x2864138422d828e 0x107c1594267814a) (w 0x27cc28887e9138a 0x209a135c15902ba 0x144c4e242b38696 0xf5c42b42d3852e)) (q (w 0xf5e14b82270a26 0x287c1ef875b0845 0x237c18b43df938a 0xf8e0fb88a3036e) (w 0xf9e0af817513f1 0xdd4341843b14d1 0x1b3a20fc53b0d8e 0x2a1c3de45898a72)))))) (q (q (q (q (q (w 0x1a1607a812c8bd7 0x2754148835b133d 0x282c0af4291844e 0x1d2c054435b8fa6) (w 0x99e13386448153 0x57c137819b124d 0xa7417982cf05e2 0x128a0cdc53d0152)) (q (w 0x13c13a446f88de 0x128e14e899f009f 0x1ad4359894d0d71 0x13c13746b99246) (w 0x1b2624e84e8809f 0x1e8a380c205147d 0x156c427475b852a 0x209e2b089968f47))) (q (q (w 0x112a32ac43b0ca9 0xc9c015444b864a 0x67e0a7819e8057 0x277a2b0c5611255) (w 0xc9c1d6484f829e 0x89e1138a96864f 0x22fa207c14f081d 0x11b425d485792b6)) (q (w 0x7dc021890909c6 0x22fe0dd81f50996 0xc3e1818923061d 0x21fa2aec55d14a5) (w 0x155c327487f82ba 0x156e2ad8a648aaf 0xc9a015c3ab0055 0x144c11343278652)))) (q (q (q (w 0xeae08b840e844f 0x218a207c29d10ad 0x9ac3b245138922 0xffa135c9150f72) (w 0xb8c45a44fb89f6 0x16342d5820c85c7 0x10ac07a89ae8c9f 0xd4c23747658862)) (q (w 0x11be180883a86a7 0x2a449088a11075 0x243427c87d290af 0xa74485815d02b2) (w 0x298c4fb48a18152 0x1f4e054829d0fa6 0x20ec18e853d1149 0x22843e9815b121a))) (q (q (w 0x19f23e9c0a9053a 0x51c53f48a1887e 0x9d405288db114b 0x1a24054829d0fa6) (w 0x54c53f47d3934a 0x2940338a890cfa 0x128c13a820f0d46 0x1a24054829d133e)) (q (w 0x1c9452288a0916b 0x894351815f0f86 0x8964d2820f0456 0x29446d88a50151) (w 0x60c005822504e2 0x1a243e988b502f6 0x8964d280a9053a 0x22ec459879103f1))))) (q (q (q (q (w 0x2a414e817f12e2 0x9d448282248457 0x23c00580a9053a 0x2a414e899f04ea) (w 0x107c25c86c0811f 0x13e429d8271014a 0x51c1f3890d1492 0xc7442b82d704a2)) (q (w 0x5d44d280591076 0xa74047890b0a06 0xf9e05482250456 0xa440af87811075) (w 0x8ac04781750152 0xc5a148c3e7044a 0xa4448683e784a2 0x2a4115829d1216))) (q (q (w 0x2982148c225011e 0xa442a0853907ce 0x894115808f1216 0x1622047c0a9053a) (w 0x1b4435186c10db6 0x66c41d42258eba 0x944252419b8152 0x23c034890b02ea)) (q (w 0x8ae054829d1076 0x27fc0f981b90601 0x20ec18e81530456 0x23c054829d00d2) (w 0x17ac33e41b98336 0x29fc10780a502a6 0x2a414e899f04ea 0x290423741538d46)))) (q (q (q (w 0x54c0c3815b02b2 0x14054819b0372 0x2a414e822d011e 0x29fc0a38152811f) (w 0x22d20a9c0a90946 0x23c054829d120e 0x14fc53786d282b7 0x1c942fe873f0a72)) (q (w 0x51c033897b0b02 0x293433e86a3063a 0x1a24054829d02f6 0x2694047815b02fe) (w 0x10f4276821e830f 0x8ec3c4854f01fa 0x188c39f875f13ea 0xa4a07ec2e50e4a))) (q (q (w 0x1b3c0d580fd0b42 0x293433e81870e56 0xa7428d82530d46 0x1b440bd81610152) (w 0x23c0ad817f0d12 0x150c36040fd934a 0x51c03387ef030f 0x1a242a086cf14fe)) (q (w 0x2a4047815b02fe 0x293433e40fd81fa 0x23c0ad817b01fa 0x144a047c0a9053a) (w 0x14e420780fd9416 0x2a441d808f053a 0x220c49a835a82b7 0x23c138801f0b16))))))) (q (q (q (q (q (q (w 0x7e054829d1076 0x1b3c35180670b89 0xb5c0f0801f041e 0x66c0b080a91076) (w 0x7e0a981e102b6 0x25444b781c30015 0x11ec23383330d7e 0x58448386cd1106)) (q (w 0xc5c29c8a4302fa 0x7c34480a9053a 0xea41b941538336 0x6ec45f84e70976) (w 0x220429f815f0996 0x23c483853908b6 0x2a414e801f0d12 0x186c052886c82b7))) (q (q (w 0x56c4ed815304e2 0xc740a3853f0d82 0x66c35180a9053a 0x186c3828a7482a7) (w 0x1b4c335865308ca 0x1f8c052822701b6 0x9c40b0867d08f6 0x27fc17d888304a2)) (q (w 0x1a8c18e831713b6 0x241c0a984590d9a 0xa740cd801f0d12 0x253c3c040db8152) (w 0x54c49a80db02be 0x7c344831d062e 0x7e054829d011e 0x1b3436986530c31)))) (q (q (q (w 0x2a648c84e6811f 0x1a4206dc77f0cd5 0x4ca0a9c669014e 0xe409a415b80a6) (w 0x4ba08fc123023e 0x5443f6417b9476 0x6e608489548337 0x48a10fc1bb1195)) (q (w 0x1ff43354227807e 0x6dc465422b8d26 0x1b3c39587968523 0x1e1214ec9a50d82) (w 0x221a1adc1470262 0x1d3436886d50dd6 0x103e510868a86e7 0x1a6435b82830dc9))) (q (q (w 0x10f614187a2883f 0x18a41cd446f8d96 0x1bcc3dd44a3895e 0x26605f8098894b) (w 0x1cf208fc11f025d 0x113422d84f7041e 0x211442644b989d6 0xf7437484e089f3)) (q (w 0x144e02c839e89c3 0xcc2c4c1cb1071 0x2a4a2c5c2c7058a 0x138442445c58136) (w 0x92c07644e18922 0x25fc52f45eb81e2 0xfb62bb83ec8c33 0x1e0a30dc1ab10e9))))) (q (q (q (q (w 0x160439289750fee 0xe4a314c5830ae6 0x289c34846db8086 0x268c1f689e88ebf) (w 0x1dfe033836514e2 0xfe23c8c2a31365 0x1c47947d38a76 0x1fbe275884a8fc7)) (q (w 0x15aa3fec2a711f5 0x9ec13f889313e2 0x2c6058899a9073 0x6560ca818f08c9) (w 0x20ee48a838d0f71 0x21261e084170801 0x215e12481db02bd 0x21b6353844f0d49))) (q (q (w 0x1c1a443c8f90d2d 0x188424748a18356 0x167e2cf81b4891f 0x1eda452c47d1479) (w 0x22ce36886cf0ca6 0x257a175c2eb0cfd 0x9de13a8277033a 0x22d635189e70da1)) (q (w 0x28aa45fc0071271 0x22744964295852a 0x7540e38863000a 0x235e18b89351196) (w 0x22ba479c44f1391 0x67441448f9840a 0xf4c2a648fb88e6 0x1f9c2ef850b0a46)))) (q (q (q (w 0x15ec32585d10616 0x15ec31884db090e 0x1f9e06088be8a9b 0x1c4438389ad136d) (w 0x17fc22949018356 0x15ac0ab858f135a 0x8ec48081ff0406 0x13ec407423b8356)) (q (w 0x1f6c274832b069e 0x124441d84150fd2 0x200c03781f689f7 0x163e2748767036e) (w 0xc743cd88030cc5 0x160c46786d28cc7 0x1b54376885f0a7a 0x1d2c33e86930cd6))) (q (q (w 0x210c23d801f11be 0x163c331827902aa 0x124446a48cf884a 0x7c46781b70ec2) (w 0x233e2c7866302aa 0x1bc27384bd0c99 0x228c24e89330e96 0x1d74467831705ae)) (q (w 0x10942c786631086 0x143e31e850e80df 0x12c4470886709da 0x262431384bf05c2) (w 0xb7c3e385550af2 0x143e433850e8b1f 0x1e8c305813704bd 0x16fc2ea827b0422)))))) (q (q (q (q (q (w 0x110231ec2df0aaa 0x8643c1843f0212 0x15e4433850f0c0e 0x156c1c082df0aaa) (w 0x18ec26d44418c7a 0x12c4470858f09da 0x2624313857505c2 0x1f1c1ea85550af2)) (q (w 0x12fc2ad838105be 0xb841a587f485c3 0x16cc26d827f0702 0x17544c485750b9e) (w 0xb7c3e383d50aaa 0xe62170c4bf0ab6 0xfca1c0c5e9095a 0xeec2b6839d001a))) (q (q (w 0x13dc3db8427010a 0x177c1a3834d0702 0x189c38585f70bd2 0x1d343e187751312) (w 0xb7c3e383d509a6 0x1aac0d784bf0ab6 0x113c24641af8be6 0x135c0d7831f1046)) (q (w 0x219c2ad89890c4e 0x134c3a684bf0a1e 0x82410381570d56 0x6bc2208634835f) (w 0x163c28782190f06 0x1d342aa857905c2 0xb7c3e383d509a6 0x1aac37084bf0ab6)))) (q (q (q (w 0x1aac269874d0c7a 0xc7e46a8958835f 0x40c32280810861 0x25ea1c0c70b0c02) (w 0x1a7a1ccc43f0e4e 0xa8c138439d82b2 0xedc0578334887f 0xede24889c6866b)) (q (w 0x19143ff82bd0b71 0xefa220c3031246 0x7c35843bf8be6 0x135e0848144891b) (w 0x1d9a2bac5050f8d 0x163e00f8199127e 0x1d5a2d9ca4711e1 0x10a44624607889e))) (q (q (w 0x141410c87c5146a 0x18ee0d589ea8853 0x86410882170475 0x196c31d85a50c4e) (w 0x84c3b9423b8aaa 0x58c0b4863d8436 0x57a326c26104be 0x248c40188ff0ffa)) (q (w 0x1b4a34fc8bd0e96 0x193632687278a7a 0x5ac36684911205 0x1d364d2874b02c2) (w 0x7c304853d08b9 0x248a3abc9230e96 0x8343a747f591ea 0x57c0c5858d0b56))))) (q (q (q (q (w 0x98413182370fea 0x248c18185930e9a 0x134c0a386cf034a 0x15cc34f89a5117a) (w 0x62c13c864c8317 0x62e45e86cf0ae6 0x51c0c585830f19 0x7c349418b8d3e)) (q (w 0x1b4a2c6c923046f 0xebc196853d0b86 0x100420185030d9a 0x10743a0875708f6) (w 0x1d2c33582af0e3a 0x1afc05380a51246 0x26942c6818b016e 0x62e45e81e10d9e))) (q (q (w 0x10022d5c8a31245 0x272c1f944fd89fa 0x11dc3d6832d0656 0x16fc2fa898d02c2) (w 0xf7c315862504f2 0x13e425886bf0d1e 0x117441d84bd09f6 0x182427184e9089a)) (q (w 0xfce491801f0922 0x4a40a3867701b5 0x1b340b5892300ce 0x62c367874b07e6) (w 0x163433580a703c2 0x3e43d789928253 0xbc417d86a30cfa 0x62e16b858d1246)))) (q (q (q (w 0x248c3a588470251 0xfce314813e8253 0xcaa094c1291349 0x170e4ea88651096) (w 0x17d62dd86fd1289 0x245419583db0bad 0x170c0af84cb1026 0x248c094841510f6)) (q (w 0x19f42e086c087b7 0x1a8c16b82fd0a7e 0x14442c986d3062e 0x12742e1832b02be) (w 0x1634094849b0a52 0x248c1ed86bf0a06 0x16142f388d88b83 0x51c1d0806710d2))) (q (q (w 0x126436686bf0b1a 0x248c128815f11fe 0x161646f89228933 0x4a42e08807062e) (w 0x126427445c39246 0x4a42e088070b86 0x201c43143db87b6 0x4a41ed852b0a4e)) (q (w 0x16141f3815e87b7 0x14e428b43e79246 0x138a24cc32902ba 0x132424c83e7093a) (w 0x14c21edc12907b6 0x135a1f3c3db0b0a 0x15dc360849980ce 0x5ac10c82630b7a)))))))) (q (q (q (q (q (q (q (w 0x14fc2a086a30b1a 0xf6c2c289c50d9a 0x14e436944d78252 0x135e09484d709d3) (w 0x126c19487cd0845 0xf9e491858507ce 0x16341f38741134d 0xf9e26b83db0b0a)) (q (w 0xf9c20a88450ccd 0x1614299858d09ae 0x2ac33543e787b6 0x105442280ff0d7e) (w 0x14fc10c85330d82 0x5ac1ed85390da6 0x164c351858d0d9a 0xe1417e867d05ae))) (q (q (w 0x245418b81d51212 0xf9c09484cb09ce 0x17d446440ab9246 0x150435185390da6) (w 0x201c23d86cd02d6 0x4a42c684cb122a 0xe16055827907ce 0x1b0420180a50931)) (q (w 0xcb41c286bf0a7e 0x16f437e857708ce 0x1a8c36988c90b76 0x9e429685410a72) (w 0x11ec366816b0156 0xf9c2658807122a 0x1d2c4d281290b1a 0xc6c33181988157)))) (q (q (q (w 0xe1650588ca8253 0x1a240fb801f063d 0xc5a18fc9230156 0x15cc130827901fa) (w 0x19ac05381430b06 0xc7c248883b09f2 0x7d40b0874b028e 0x2ac34481f700b2)) (q (w 0x161207ec58d1246 0xc7418d88ff070a 0x248c3a5801f01fa 0x3f64d280ab0d12) (w 0x59e0b3816f0edd 0xc7418d81d511bd 0xc7e49180fd0e96 0x140436083af06d5))) (q (q (w 0xb2c10781670a76 0x18a439285fd0da6 0x68409f879f0b02 0x6dc35181c9028e) (w 0x138c29482790d9e 0x75c48a84590d9a 0xabc33580a70376 0x1a2407e81d5062e)) (q (w 0xc7c2c689230156 0x24f21b5c74b134a 0x21cc37e8059128e 0x51c4ba82190b76) (w 0x6ec36781b70d46 0x1b34271847b04f2 0x19ac05381d7122a 0x3f40ea8317055e))))) (q (q (q (q (w 0x163449180ab0d12 0x1b4a0ddc74b063e 0xf6e36083858a76 0x1a8c1b581090376) (w 0x3f40558689036e 0x29b21b5c9a50377 0x161418b853310f6 0xf9e49189a50e96)) (q (w 0x15dc43489490ef1 0x68410c82c50b96 0x51c055868901fa 0x108e18f858d016e) (w 0xf9a24dca070b55 0x126c07e436b86d6 0xf9e3a580ab0d12 0xf7c1f3853911ad))) (q (q (w 0x7c0dd8585062e 0x1d2c49180ab0d12 0x3e43d787bc87bf 0x19f416b83e70d46) (w 0x16140a880b7062e 0x6ec1ef81470b1a 0x6843a589a5063e 0xc7e49186bf01fa)) (q (w 0x13ec29e858511ad 0xc7c4d285390376 0x248c0558689003e 0x62c0af40ab8e96) (w 0xdac20e88810cd6 0xc5c07e81a10156 0x1d2c49181bb0b0a 0x3f421186be81fb)))) (q (q (q (w 0xc5c16b83e70d46 0x1d2c49181bb0b0a 0x2ae4d280ab0da6 0x1ada07ec7e30da5) (w 0x17720c5c6b50aea 0x121c1d284df0612 0x6ee055857b0c62 0xa2c14684c50a39)) (q (w 0x219c18fc0ab0616 0x2ac2c3436b8bbe 0x1ac43f680da874b 0x2ac3eb43df828e) (w 0x108e055863287cf 0x2152243c6e70dbd 0x126e05583b50a0a 0x131608482df058d))) (q (q (w 0xd9e08383670861 0x162a081c1030669 0xcd60c8821904f6 0x2a1226bc0690f7d) (w 0x2ac39a821903ce 0x8ce275823289bf 0x145a27cc5010da5 0x13ac22e44fb89d6)) (q (w 0x13fe27f86d288bb 0xc2a188c0ab0621 0x13ac118430b8156 0xf2e27583ca8463) (w 0x147a280c0ab0a49 0x2ac29045178156 0xf061e086d28a3b 0x13721e3c3c70da5)))))) (q (q (q (q (q (w 0x2ac2a944dd8156 0x136e05584da8a3f 0x1542290c0ab0a9d 0x13ac2a245258156) (w 0x144628886d28a4f 0x1d62186c0ab0619 0x13ac22d45298156 0x14ae275879288b7)) (q (w 0x202a29cc0ab0b71 0x1fa4369453b89d6 0x1516055860e8a7b 0x148a2a7c0ab0af5) (w 0x2ac2aa45238156 0x154e05586588aa3 0x1c2a2aac0ab0f85 0x2ac32d457b8156))) (q (q (w 0x161605587a88b07 0x13ba2c3c0ab0c89 0x13ac41944ef8156 0xd6627583588b1b) (w 0x23022d5c0ab0cb9 0x13ac41e45b989d6 0x170627588588b77 0x1bfa2e1c4eb10f9)) (q (w 0x13ac48645dd8156 0x179e05588548bbf 0x182a2fac4eb12c5 0x2ac4bc460b8156) (w 0x189605589cc8c1f 0xf92314c0ab0f0d 0x13ac4fb43e58156 0x8be11786d28c57)))) (q (q (q (w 0x1ce2319c0ab118d 0x2ac46d46458156 0x196605588748c9b 0x28d232dc0ab1429) (w 0x13ac497465d8156 0x199e2758a428cc7 0x222a33bc4eb0dc5 0x2ac50b468f8156)) (q (w 0xa6627582988d3f 0x1b4a266c4eb0999 0x2ac2ff43f987f2 0x1b8e275882a8bff) (w 0x21fa126c4eb0499 0x2ac45c46e789d6 0x1c2e05587a68dff 0x1e8239cc4eb12ed))) (q (q (w 0x2ac4c2474b8156 0x1d3e05589948e9b 0x25823abc4eb1285 0x2ac32f475989d6) (w 0x1cd605587348cbf 0x2a423bcc0ab14a1 0x115c36947878156 0x1e4e05587c888af)) (q (w 0x482197c0ab065d 0x2ac25a41218156 0x1e5e0558796896b 0x26f2317c0ab0c5d) (w 0xb4c36947a18156 0x9ae13586d285a7 0x99a3d3c4eb12e5 0x13ac35c42678156))))) (q (q (q (q (w 0x1ea627588708d73 0x23e05584eb011d 0x2312112c2250da5 0x2ac17147ad8156) (w 0xf5e1eb86d285c7 0x1ffa3d7c7d30da5 0x2ac11147bf8156 0x8ae055822a8447)) (q (w 0x186a270c4eb09c1 0x2ac1bf461b8156 0x1f0e0558a2c86ff 0x22fa170c0ab05c1) (w 0x13ac3f347c989d6 0x1b4e42486d28fa7 0x29522a6c0ab0a99 0x13ac51147d789d6))) (q (q (w 0x143e055850e89d7 0x16ca1c0c0ab0701 0x2ac21445b38156 0x18ee055863a8853) (w 0xc3a055c0ab0475 0x15ac16d82c30396 0x175413f827b04ae 0x22d4358423b8af2)) (q (w 0x31420e84fc8587 0x13f615187410e26 0x1a8c09284ef0449 0x155439f85fd0e4a) (w 0x5643b441258d82 0x10ec14d857a844b 0x13be4a5851c8537 0x14aa389c5050a39)))) (q (q (q (w 0x14d23b4c4010786 0x189416447e3880e 0x3fe07f843b05ca 0x270201dc0450075) (w 0x12c2164c583089e 0x160c31387970e92 0x1d260d084bd0c4b 0x7c496889d0ecd)) (q (w 0x13b429047e7800a 0x1f9c35988e105be 0x189c258844f10da 0x133c2a785830c96) (w 0x1d242a181c7038a 0x75c25b81a1097a 0x7e2276c4b70d9e 0x714020874982fe))) (q (q (w 0x1b3a020c4b703ae 0x26a434d47e9896e 0x153c32047f58d56 0x14823ffc51d0ffb) (w 0x103c16f854f0c96 0x1fd428287ff0606 0x9e43ef86ba8feb 0x8644648565058a)) (q (w 0x14743fb85208fbf 0x259434d868d0fef 0x190c31c864b0fbe 0x154c2a785bf0af2) (w 0x192c3fb47df8aa2 0x154c2a785050c86 0x1fd43ef86ab0d3a 0x1d9c23d892d02c2))))))) (q (q (q (q (q (q (w 0x10cc02083af076e 0x12f429387b5099e 0x11427680490342 0x10625b81d7038a) (w 0x260a024c7970d41 0x160c31384b30a86 0x13b63f481a1097a 0x13b40e340418082)) (q (w 0x1060eb84b70082 0x1a9a276c7970d95 0x195433c40498092 0x1e5c53b46558d6a) (w 0x17543c2830c8fbf 0x127c3ef851f0ca2 0x92c01d80490caa 0x23b43e782490f6a))) (q (q (w 0xe140eb81c7038a 0x68425b80410e4e 0x28dc215449f897a 0x1e5c340451f910a) (w 0x147c2fd864b0d1e 0x24b423684f9075e 0x1f9c527858f0fbe 0x68425e8049093e)) (q (w 0xca428c8385099e 0x92c01d824109a2 0x1f3c12481c70f6a 0x12dc0eb81c511da) (w 0x1962024c0410e4e 0x19ec172849f92fe 0x92c01d80490d42 0x68447687cf0492)))) (q (q (q (w 0x12dc0e387b5038a 0x104393838503ae 0x99448382cc8077 0x133c39381c5038e) (w 0x1afa024c1d7096e 0x183420380a50806 0x8c308850104c2 0x2504229847b02c2)) (q (w 0x12c4397845f0ece 0x160c32085bf0c4e 0x1b14348854f0aa2 0x133c0e281a1097a) (w 0x12dc0eb84d106f2 0xec0248727070a 0x1e5c34b424b8082 0x2941e484f884cb))) (q (q (w 0x99412e8261041e 0x14042df8503080e 0x241c285510a3a 0x24b40b0802308da) (w 0x7140d084bd08f6 0x13441948727038e 0xec02484b703ae 0x1d9c320824b0082)) (q (w 0x153c0eb84b7099e 0x12dc26781c50e5e 0x8e020872703ae 0x147a01dc7970d69) (w 0xebc3cb86a714ee 0x276c12882fb09f2 0xe7444e87cf08da 0x68425e892d0ece))))) (q (q (q (q (w 0x71c00284cf038a 0x15ec30081d7096e 0xec18b80410e4e 0x68425e82650506) (w 0x8c13c8049096e 0xb5c24f403b8082 0x1f9c517831714b6 0xa0c14386af0cd2)) (q (w 0x12401d86a10d22 0xe140d0802304f2 0x133c39381c5038e 0x75c02084d1071a) (w 0x13b43704023896e 0x12dc0d084bd0046 0xf5a011c041070a 0x126169803b88b2))) (q (q (w 0x75c26783b70045 0x6244a0424b896e 0x1240e380050496 0x1c9c0e286c90f9e) (w 0x133c01184d1071a 0x12dc020838503ae 0x22409181308047 0x12623e893c8083)) (q (w 0x22626e82b309b5 0x1acc35a8a3d0d19 0x71610c85388313 0x1ca0e3c0630289) (w 0x19c3d040e581ca 0x92e16f87be83af 0xa42128c20113f9 0x174c186426582b2)))) (q (q (q (w 0x972143c2830a3a 0x1e82148c25f1372 0x267427942b389be 0xf542f343c988a2) (w 0xcc423143b38766 0x49433e43318696 0xd2e052874c824b 0x1f121ebc2830619)) (q (w 0x175418544598876 0x62c35d430b8aa2 0x11442cd84c68317 0x20142e387ee88db) (w 0x10b621d842c893f 0x1974385854b0f59 0x155225bc219076a 0x99a263c7890e7e))) (q (q (w 0x3243e4426784f2 0xf4023812c8193 0x11e4ee857a807b 0x1592267c14f1235) (w 0x14403844db8432 0x13763798151007e 0x14426e89ab1529 0x36407080df0de6)) (q (w 0x140658151019e 0x9c06540cf803e 0xfe2070c01f000a 0x226c4dd44dd8796) (w 0x14065815101c2 0x1e7438f40e1803e 0x32c0a880e101e6 0x386067801f000a)))))) (q (q (q (q (q (w 0x12e028804b0261 0x54407080d70639 0x38600f80050196 0x226c093871f1021) (w 0x1c2093c15105fa 0xfc0a88a6701ba 0x33c07081270072 0xe600f80050196)) (q (w 0x57a01fc49d0e39 0xe44d040cb8336 0x38607f86c0819f 0x8aa07fc16704c1) (w 0x19f417986a301f2 0x57c3f683df0636 0xc0c15382af055a 0x3e432e4127803e))) (q (q (w 0x49c18e41518d46 0x1c9c3f68124824f 0x4963cd815f070a 0x1b4409287fb0ae9) (w 0x49609386d50d9e 0x49e294882101b5 0x1a4c33580a713a6 0x4940cb82ab003e)) (q (w 0x49618e812511da 0x59e360875d06fd 0x3e42db8219070a 0x1a4c15b80cb0cfa) (w 0x1a8c13c82d7003e 0x57c0ea81f502c2 0x1e6c18e812911da 0x2352065c1250636)))) (q (q (q (w 0x138c0ea80cb122a 0x4a4476885702be 0x49418d879b063a 0x41407f40cb803e) (w 0x154c29c85870ae6 0x1a4c36682650d46 0x16d40a140ff8392 0x7dc0fa805902c2)) (q (w 0x19ac05380ff076e 0x1a4c13c88df055e 0x3fe0658147003e 0x664451849111ad) (w 0x7c49a80ff062e 0x23c12c851c81ff 0x50c36083850a0a 0x15dc321805900de))) (q (q (w 0x154c23d8933073a 0x1a4c0cc82cd0af6 0x1b5400f80cb028e 0x75446a408f81fe) (w 0xc5c00f8199011e 0x1cfc1c280e0811f 0x8642c087250bfa 0x38602c839912f6)) (q (w 0x29243c086a30cfa 0x7c34986cf0b26 0x49618b80cb028e 0x1962070c0e103ed) (w 0x3e4070819b8342 0x57c35182fb0cfa 0x1a4c3678a571146 0xb5c00f80cb028e))))) (q (q (q (q (w 0x23e092808f062e 0xf6a037c06f030d 0x1e7c09081090a0a 0x293c0b0866b014e) (w 0x1d9c0af89f908f6 0x1b5400f81470d26 0x32c189827901fe 0x1bc351808f044a)) (q (w 0x1bc0aa876080df 0x23c00f80ff0196 0x25a4282872680df 0x237c36a85530c86) (w 0x9e4366806f0da2 0x1d72047c01f04ca 0xb5c17a84c70a86 0x1b3c03786d1062e))) (q (q (w 0x210c33e408f811e 0xa44109815705de 0x7841be83230b32 0x1a4c2a9857308be) (w 0x41c3b840e1803e 0x1b0405980ad0426 0x150c130825d0282 0x7d40fb816100b2)) (q (w 0x38425981a1039a 0x14741a683d30912 0x14142ab85750f4a 0x190c2bd8577028e) (w 0x155431185530ae6 0x9e4368801f0d26 0x29c29440e1862e 0xab41f1866b00b2)))) (q (q (q (w 0xc5c07086d5055e 0x3860a3801f0d26 0x228c2ba81770da9 0x1b3c22e80e105ae) (w 0x1cac04786d10196 0x19aa037c72700de 0x1ef4535408f82aa 0x15ec2bb86a3028e)) (q (w 0x384053808e81c3 0x32c037801f0d26 0xf941ea89b080df 0x23e3e384c70f7e) (w 0x4ba065c2590e95 0x2142070c8370226 0x3fe16f87a3066a 0x502090c6fd0b05))) (q (q (w 0x1172092c05d020e 0x161a0bbc7270a82 0x2720c3c66b014e 0xf641a8409d8786) (w 0x56410f41c9888e 0x209c20f87be843f 0x1bfa112c54f0ba2 0x8ae102855100ce)) (q (w 0x17e032805f0ac5 0x7bc1d2803313ad 0x1fc11c889300be 0x107c130825d0abe) (w 0x8ac34c886f0dca 0x160c39885530ae6 0x4fa032c303044a 0x145a112c143141e)))))))))) (q (q (q (q (q (w 0x9962418463068a 0x10c401688190bb1 0x10243d5860f0856 0x17e2016c3b50816) (w 0x104c1cf84310cc2 0x99c3df42ad8f56 0xade4be89b484cf 0x4fe12f8733027d)) (q (w 0x97e3a885e91345 0x1a22166c0b70b0d 0x5bc2b642ef874a 0x2dc32b8263133a) (w 0xbf622786de85f7 0xc52189c2d70589 0x1542069c1f501a6 0x2401c432390ee))) (q (q (w 0xcd626e88ee8073 0xc3c15fc2bf03d5 0x209414b83fa861f 0x1a9c21e86e0868b) (w 0x98a1a8c6970d6a 0xa8c483437d8436 0x12bc0e781b08733 0x24f20d8c36512ae)) (q (w 0x9e43df41218242 0xba4146856a839f 0x174444883e50e96 0xcc163439d8a9e) (w 0x95c2c342c7858a 0x197434942578c16 0xac442280f28787 0x67c28a815e81e7)))) (q (q (q (w 0x2942ac419f8fb6 0xf7e199860e87ab 0x1f6a1f1c9ef0d31 0x218a1fdc83b082a) (w 0xf5a209c4910dce 0x972215c7830e32 0xc5c0fa827902c2 0x1e0c16582d70342)) (q (w 0xb2e10c85bd0b96 0xcde0318337073d 0x1bbc03185670175 0x154205dc1250e1e) (w 0x942f544838dfe 0x1f1436a44898186 0x68c0d48770893b 0x1f1421d867c8967))) (q (q (w 0x131e274806e8877 0x1a8c2638a790389 0x51c03780a70a82 0x1376335801f0d26) (w 0x137e0a38a450b5d 0x1a8c05581990da1 0x1a240ce831b05ea 0x1a4c0a3831d0d9e)) (q (w 0x66626f84dd003e 0xc6e46887d10aa1 0x71422b88d10645 0x19c093431d803e) (w 0x6740cb831d0d46 0x137c0cc822d04f2 0x7c3498147014e 0x49e26e86890cd6))))) (q (q (q (w 0x65e36880ab0d9d 0x36a0ccc06703d5 0x275c3d040db824e 0x51c3f880da824f) (w 0x15438b832a833b 0x38c06b807100ee 0x35e18a811f0142 0x2c09a80e70031)) (q (w 0x14c0af431d80a6 0x67444d43238262 0x13760ce815e88af 0x51c22b8315054a) (w 0x20dc18e44df81b6 0x2c012844b10c2 0x13b638b8078863b 0x4c4095883701c6))) (q (q (w 0x14c18e8039022e 0x115c18a80db09be 0x106c4894039828e 0xe405f809b01c2) (w 0xe60a380db08ae 0x274404a80e90801 0x57c029804105da 0x38600480bf0136)) (w 0x47c20083d90669 0x3a437488dc85db 0x3a608f82ed0de6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(11,126455515504777),(12,118761685377159),(15,1581239),(17,1941675),(21,8892303533211192443049),(22,57495885442121480643095490468843241478),(28,986406528847421473),(29,75264266383184935540662386),(30,8117481711128026448011),(31,9187564034427402395801),(32,544759510679549847462585925770),(35,47834259308566),(36,108203325485551235583762470),(37,507612241893141447603477659787),(39,1121499123901980838),(47,213858165866511),(50,74962256289190363632361504),(53,96218677297287),(55,15705055407),(68,7464223873909382567510261274902572),(71,36271980955053267146473504),(72,118761685573767),(76,64987511238522682488291475),(78,64987621918987124745617555),(81,121508719665298),(84,16175169748),(85,508965585724825647),(88,11437373171306787553299),(93,708129208706739472801042989074),(99,972895731307700371),(100,7932937721842857205875),(101,2398324453952643661847),(102,8117432186374928293921),(103,7932969232745121374354),(105,777484682131205258824437424178),(107,299484708714506953271956012562372229218446),(109,12953255969),(112,296761950770998634854735890395436265185427),(114,65591900280288358920470668),(116,296761950770998634853997971089043221545106),(117,6789108968389319221384),(121,75263159303789047847223432),(126,1035946121862733938),(127,6491148534273734070906387322748960),(129,12766687287315840819219),(133,1824007880823758854),(134,36270136028414079079350296),(135,27202970889757340920266758),(144,517972787999858726),(146,157236269940747),(147,1751930493361831946),(148,1085496166010282144),(159,2066283061724913549334),(164,157233317101590),(166,12885172249),(168,837732756636491805),(169,981884784526180375),(171,222104838832168),(173,8117414164280441520276),(178,31131758528153741401669642),(179,128657491460122),(187,1859771),(188,100616656593031),(189,544751652587908354480348020884),(194,8560329705972183711912),(195,83566574960666),(196,7261682063566002567025611843829807),(197,74962256307210263055564860),(202,1612345298024603689),(203,1080992557389242415),(204,166029477404714),(205,94012271190042),(206,12953395233),(207,616566985868119814990397153433),(215,74962034730069013874352183),(216,7342497225312351914061631659786246),(220,1558304301049856059),(221,4464621020979015458849),(226,517946396499173398),(227,157231907782663),(228,995415378846384278),(231,101709188136992),(233,1414190210337841178),(235,3154329622),(238,1067467472507240590),(239,1062952328142102685),(244,11142342363015744405542),(253,78074721927201),(261,4132304886632685076520),(271,1058472368484507821),(272,34456525915544701768908806),(273,50031738748942),(274,14943150779229098213398),(275,981886983751221391),(277,62126769430560),(278,12953518113),(279,828762947018973298),(280,819754100241612915),(281,837768498751094899),(283,1581110),(285,8783244019498880289936320820887575),(293,35738087784480),(294,9187564043225643245683),(295,1040432130981970062),(296,487304290122605574295806762269036482232358),(299,2213875032562933694490),(303,105558485549103),(306,113652235457531251960594505),(307,6751801097942783492122),(309,75264524655623513413435506),(310,15772016779),(313,828762948696719399),(315,8597025012095827361942),(323,36574286156377732552253472),(328,767611684168065468537604784168),(329,166029410254886),(330,55315034689386229911437448),(332,7785363769252576936051),(333,58829979230234),(334,131957100593194),(342,3858483556528270033699254185809302377705127942),(345,4243016879570935824406),(347,6863017558367844589683),(351,91276150149420264703877134),(353,1080969476167819296),(355,1414163272303001611),(356,517973337956999210),(357,129362183930170934248792090),(358,47832447057946),(361,9187564043223428407410),(368,297139765530791377438882824240),(369,1711431637256331309),(373,1035913683047817277),(375,11677204506),(381,6287836686234260446678971253407754),(382,8855491060922825105507),(389,35738154893360),(390,1441187618913452064),(391,6491118808599484406086204083363854),(392,1441187618644951072),(393,1414234190802993194),(397,8486321959278500765718),(399,63145794518835847095676069033602940976),(401,66497856865316622042374298),(403,16107872465),(407,63229099991127),(408,13208332681419567013961),(410,995415378645115026),(411,183625354657799),(418,9187523502031762809013),(421,1072111384775679615552410804238),(424,792356587177400502835592642592),(425,131957033328807),(428,136903225057395),(429,8117432186925086769185),(430,8486497689285307326664),(435,190221619183627),(437,517290348698303259407778375541522428297268),(441,113648177709826069652488308),(442,1080983767806246939),(446,11437499269896189689875),(447,128649035210778),(448,50032745381907),(450,1794162),(452,1378133375638200343),(460,1121523313090617497),(462,1747463180235702304),(466,3154378778),(469,8892317028064202793099),(472,27506272503542194532073478),(473,517967839459205205),(475,1121528814071767211),(479,1010262439420710375717817466898),(480,118211795902578),(481,819718358127042586),(483,118211661160562),(484,67133519155187911042231414372339908647),(485,981901281160478835),(490,12618253053189897805911),(491,11806461178467179749408),(493,933978),(495,56630687907854),(496,66498926925102680015872140),(497,8855274924974552252467),(498,35738154827808),(499,11806425149670160793647),(502,15827698274045075341326),(503,1540287703315832914),(504,15975362285431414972430),(505,58334913813285427608764438),(508,121510666362994),(509,1121530463808970967),(518,1121502422637977753),(519,9150449853955188408377),(520,34759827421229969580310534),(521,1121528813870055539),(522,136903762043084),(527,9150666030035837517881),(528,1121523314298642585),(529,62129386946608),(532,4464630029826665177143),(533,299616248522722925113529073690),(534,12765664862997775097882),(541,702628070041542716),(542,11806461178467112640544),(543,1121496924475826326),(544,2398342472750273396758),(545,66196547657538609962229900),(548,14832845001),(549,118210990121095),(556,544998782937825309),(557,15436898419),(558,15705333875),(564,891425033308082321392344514600),(566,33853944816855327812714540),(567,792356586586645258786186911776),(568,1044962122311319761),(572,1040455772025577647),(577,292760367212527630),(578,13208413748962376736809),(579,9150666053128802877545),(580,7969961813278951940231),(582,1499200),(583,15053083657681976754216),(586,1085494516071604377),(588,1288079525166833686),(589,544998783407841367),(590,136347160117308),(591,9187564043226314358899),(593,3984978658962830868494),(594,64987289796530653948436616),(601,17833574512392270791196678),(602,58830449360938),(603,4243161012352003268634),(604,111834013960417611940257874),(609,202317723664461),(610,1414180315135959090),(611,12953444466),(614,8523413677836462268531),(615,8117274542246364086411),(619,7453272829182474403979),(620,1657386792527921232),(621,13651135613327402033207),(622,106114953084961),(624,9187564043225978699891),(628,1925234),(629,950359589014364275),(630,7933005263191206363272),(631,113647919428355549352067128),(637,134704402956403),(638,1121514517198987417),(639,15235178610),(647,297140067983800868063471370289),(648,136905641074802),(649,183628039012422),(651,1693419988130267224),(654,1693419988130267192),(656,208914994790460),(657,66528238829624),(658,208914994659388),(659,128657491705971),(660,2147663886),(661,1121523865061326963),(668,30790016974870),(669,8043753311868605218931),(670,9187564043225643262066),(674,409875400350056518),(678,299615645646305169030603210792),(679,413),(680,432),(681,420),(682,416),(683,66528171884636),(684,12618090917005437362198),(685,59379802447931),(686,544997684231733304),(687,544971292731113504),(688,96722588789153246367678496),(689,213856219643910),(690,1666398390298755122),(691,216055242899462),(692,218254266155014),(693,213308745809960),(694,222652312666118),(695,224851335921670),(696,224853617901608),(697,3449143),(698,544998784414605372),(699,3514655),(700,3547451),(701,428),(702,65288783476248604570755222),(703,11141234734),(705,424),(706,58830046847058),(707,2147696662),(708,32038452901873012317683722),(709,6368939076971017257972522568499240),(710,8523377665534265466995),(712,3186983),(713,106115422945453),(714,3186987),(719,14905446625006609326090),(721,13208413754460270542886),(722,3547439),(724,1711434386572542012),(725,517970588104065111),(726,3186995),(729,58829979648070),(732,569508639874179046496250413171),(733,6863013045421294633075),(735,3547447),(736,134704403030131),(737,134705007009907),(738,56826413324833400894414988),(740,32644945066126123295170586),(742,13208332681418425950255),(743,1441187618846343216),(746,3547457),(747,1035946675981140168),(749,504449343190302792),(750,517972787932479526),(751,75264487744095128156168307),(755,63779392733266),(756,3514703),(759,3187027),(760,3318099),(762,1080930438875078768),(763,3514711),(766,3416411),(767,463901001343385614),(768,3514715),(769,981890282352754721),(770,3431499767861029175324),(771,13355960685452451438683),(772,75264524655623515695136942),(773,32989308665882),(775,4966629390),(778,1116998272919207993),(779,3449191),(780,119859250954267),(781,481918149437284378),(785,3416427),(786,8486484121854327742506),(787,3481963),(788,481918149437308975),(789,75264487744095128089059443),(790,7932924208295196278922),(791,481941791085092944),(793,26391433527334),(794,62129588469840),(795,9150639008432972570679),(796,3449203),(797,481917599413059631),(798,284758549830683712087677796358),(799,12886147105),(802,463901001410535438),(803,96218677207186),(804,4464634545524142047297),(806,3154378774),(807,4132358931477682290728),(809,128658296430691),(811,1396163716999209010),(812,32989308600346),(813,4243233078744013266991),(814,517946946456313882),(815,1441187618846343197),(817,569508639911113083534869594227),(819,6973707030560253460595),(827,916150591327488634579128811570),(834,8117288054694178029595),(847,50031738748950),(854,1035945574924869696),(860,70730646814484620961644594),(862,981902378725490711),(868,136905372598441),(873,968391028141899890),(877,71334740861516985543000203),(881,851280397144834163),(884,14832836817),(885,136354877808745),(886,14631010331),(888,12482994203),(889,119311441690777),(890,13872496542763753201752),(891,1035947773545725979),(892,9150666051479267909830),(893,1121530461929537689),(894,3481959),(895,15975173128199684227086),(896,72544183090809514660061227),(897,12885401659),(898,3547423),(899,11142297321521979711530),(900,11806425149669892284448),(901,517964540790104090),(902,136905573990569),(904,11142315338119512449038),(905,1693419988063158328),(906,13577348635934796931113),(909,127005942538286),(912,93693927983656080322551830),(913,120407060603014),(914,3416379),(915,1532018),(916,102814874558598),(917,16108044397),(918,3099395317540793450536),(920,3481903),(922,517946396431958042),(923,13355951674953587712047),(924,616564265231618840321659682931),(925,869298094323687584),(926,1040432131183337622),(927,3416445),(928,1121530462063755417),(929,136343804387383),(930,136352328237113),(931,842267148361449518),(932,127005875363982),(933,35737886392352),(935,1072075721242671580855396352014),(937,118211795427475),(938,1117025214578606248),(939,8523359628592948756595),(940,134704335847539),(941,100617461899411),(942,14631010397),(943,981886985562406939),(944,1116994424628682904),(945,94018982731912),(946,856711332602670283501880361034),(947,132506856521900),(948,75264192533156594436956275),(949,8486484158686758821927),(950,65289669010057027776749704),(951,17833685210871661313736710),(952,1918659564040838266886),(953,32340684347767820887670790),(954,3416435),(955,11142315338119445266446),(956,264937304471315608136763785234),(957,1288149344155197472),(958,10469515297),(959,7084031659498214383642),(962,12886179873),(963,409860005374984217),(964,1711429987989159996),(965,101167351906355),(966,157233317150742),(967,13577312603837364183087),(968,1121523313090437255),(969,56630755123222),(970,8634112159971199967296),(972,1914056233065988110),(973,12953493664),(976,1745010702),(977,1441187618846343200),(978,66528171720760),(979,1121523862913581171),(980,981904029939548275),(982,63779392602162),(983,14832820338),(984,2066283061724913516558),(985,1441187618644819997),(987,1630365194696540234),(988,136905372786896),(989,65289927079803932852248712),(991,35738154893344),(992,1085494518957400233),(993,508942495779250208),(994,66528171753532),(995,63779258589244),(997,109413756493959),(998,12953518233),(1001,6863013050369298194547),(1002,1288077325875019802),(1003,1103484175300837491),(1004,1044962122311319752),(1006,86447346507247450219020379),(1008,103916399558813),(1009,1121530463204606041),(1010,15090724729618744590346),(1013,3210111812980367835146),(1015,1121528812863561843),(1016,106114214789273),(1017,186368428949510),(1020,1040449725516660871),(1021,12953321533),(1022,377),(1024,15503581319),(1025,106115422855328),(1026,9187564043226314358984),(1028,14020070494803673833564),(1030,33853944816841031007174696),(1031,1085494518957662409),(1034,34458149440711615975153682),(1035,972895730301067417),(1037,222108463186019),(1038,1040455773166362759),(1039,968389381894381703),(1041,1630361895557636173),(1044,9150666051479267508390),(1046,35738087718944),(1047,27506272508045244403736594),(1048,4464621023177971605563),(1050,132506654998729),(1051,121510733349021),(1052,960732746783178471124440047654),(1053,136905372786893),(1055,1540294300318351379),(1056,1121528814004502732),(1058,136903761952921),(1059,16711688345),(1062,1121523865061171353),(1063,66498926902594027526504601),(1065,14462706747891402465286),(1069,132506990542953),(1070,7969817691493806317718),(1071,1288059731944095769),(1076,1288077325875019790),(1077,121510599155912),(1078,8634112156672665083962),(1079,8855473083357954695207),(1084,1121528813870399686),(1089,136904768463029),(1091,8634112154473641828406),(1092,14020507366507517141052),(1094,7626485627525553365355790273511464),(1095,224854087524358),(1096,1441218405574549536),(1097,1747432393037717551),(1098,222657211752454),(1099,1819489987075645487),(1100,16175046873),(1101,106115557032093),(1102,1049465169229701254),(1103,127005338452137),(1104,91277847448039477437923375),(1105,106115557187752),(1106,886401642377635721902182293551),(1107,1117012566838542363),(1108,136903762042904),(1109,977399328853729337),(1110,1121523865061097589),(1111,11409670190),(1112,968382784086392978),(1113,13356523701934580719690),(1114,1080966169512763424),(1115,1035946125889290374),(1117,1040432681274695830),(1121,9150638968851158327395),(1124,11437499272096421175334),(1126,6369444173129812637842476311650351),(1128,126456051392551),(1129,1121528813870399654),(1132,1504258906229702670),(1136,35738087735338),(1137,164378196393990),(1138,10552519497145680920598),(1139,12953551001),(1140,56826413423925238221193362),(1141,1040455773099180166),(1144,1504261105521393734),(1145,517976086736068650),(1147,56826413423925238221193367),(1148,765690009562390577),(1149,9150666051479267647654),(1150,11745443979),(1155,127005942538415),(1157,9187577558973266985127),(1159,13577348635934797389872),(1160,7969898749689559433364),(1162,136905372827879),(1163,1558304301117038618),(1164,16174973137),(1166,13355929156955920621615),(1167,127008760971369),(1170,136905372426409),(1172,136353804386393),(1174,11745411211),(1177,128104850071694),(1179,544999334170386520),(1181,65288783476248604570755208),(1198,968375087236792473),(1199,842273747646120104),(1202,1116992770998689846),(1203,136902151209129),(1204,13872496542763753201720),(1205,12953551005),(1208,1040432681274720431),(1210,11437499272096421175318),(1216,28110587807869520008265734),(1217,14630608971),(1219,8486186851289478258711),(1221,183623408468015),(1222,1396163716999208998),(1223,6125438744705404038538038238920710),(1224,106115489857593),(1228,166029477404710),(1233,3506368),(1238,222654258888719),(1242,6863017558368784269427),(1247,106115221422141),(1249,213858971246598),(1255,995414825399058568),(1256,66799055180945065252061320),(1259,213858702778378),(1260,106115490029747),(1261,12953493683),(1264,162181455118376),(1265,224307486441571),(1266,15052962048396000591900),(1267,508942495980576800),(1270,2176950012070290743302),(1273,136905372631213),(1274,11585037196439035723823),(1277,1010267275345448851108805279782),(1278,7261399777570449922909246547361830),(1280,1288079525166833696),(1281,1053962721006289067),(1282,3288653839),(1284,1318502717786347765770225310580742),(1285,1121528813870096557),(1286,11142045110595588571147),(1288,508942496047685664),(1289,833266547921584281),(1293,1085480220876841096),(1294,66496823744058005826723980),(1295,1121528813870317752),(1298,87970326577233),(1300,8117490718327281238164),(1304,105556270645270),(1305,4464621008333423632416),(1308,111829881506892948957519927),(1312,136902151053469),(1323,132506856513705),(1326,224307956056145),(1331,869298094524833945),(1336,3408064),(1337,1532010),(1342,1080983769819512859),(1344,74962256293718160435437736),(1345,33853944816850376856010792),(1349,292766415063482400),(1350,33853944816850376856051752),(1351,19647221532260593261871119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd406b82270645 0x3a405080e70802 0x33c18a82a501c2 0x36c18a82a501c2) (w 0x226c01c819d028e 0xbd44734039833a 0x36a01cc0db0072 0x8643d640cf91ce)) (q (w 0x38642380da81af 0x137417981510cf9 0xb5c01c801f0d26 0x13a436740e7819e) (w 0x7c34980ab01d3 0x39c26386890d46 0x47e07387270da2 0x51c40187f102bd))) (q (q (w 0xe1430c87a082a3 0x29406e807100b2 0x1f3427389190da6 0x47c0a880e7028e) (w 0x33c0ed81d901b6 0x33c0a883010072 0x8b201cc03901b6 0xe606d8039054a)) (q (w 0x5a42b589c3024d 0x7b40d481a302c6 0x33e2a885a503d6 0x1b3c35183f10aa1) (w 0x1dc1c7807081b7 0x57c19e876c80ef 0x37602a80530656 0x51c012801900e5)))) (q (q (q (w 0x18fa073c0390c7e 0x28406e411f8072 0x9424480f101da 0x51c073811f0186) (w 0x1e206ec0390f0a 0x1bcc02a8147004a 0x18fc06e80390f0a 0x9431f40dd8072)) (q (w 0x1dc19540e78072 0x3b405080190896 0x1e1431f80e70186 0x1da00cc1470072) (w 0x1bcc0738147003a 0x7601c863f0032 0x3b601c881f0c7d 0x108c078c3090d61))) (q (q (w 0xe84093c47d0aba 0x1b4420e86d5080e 0x18fc00c84171232 0x128a0a8c03901ba) (w 0x129c23a844d1306 0x1dc0ac80590036 0x1b3c04f84bf05fe 0xf2c09184e9025a)) (q (w 0x1e1407383a1028e 0x1b441c7841d06ae 0x1b3400284171232 0x1c06e86e902a2) (w 0x64379801d01da 0x1be200dc0390c7e 0xe1428285e7089a 0xebc0a886cd0036))))) (q (q (q (q (w 0x107436a801d01da 0x18fc00c84171232 0x1c9c00dc03901ba 0x1b343d487f8803b) (w 0x6c2a18127003a 0x101c06183a1000e 0x2464368841d0daa 0x37431f8019082e)) (q (w 0x18043b2401b8072 0x13a436783650af6 0xcfc20283af0796 0x150c36081270d9a) (w 0x101c06183a1000e 0x2464368841d0daa 0xe3c0a3801b082e 0x643c280dd0de6))) (q (q (w 0x103a00ec0390c7e 0x60c1d7869301ae 0x11ec19f847701da 0x141409385170d9a) (w 0xe142a786410f4a 0x1b4400d801d0082 0x1bcc36a8919071e 0x101c374841d082e)) (q (w 0xe8431f87850032 0xe40a3800501ba 0x4c416b8574800b 0x13429f81170d9e) (w 0x10ca00cc785028e 0x18d200dc3c50226 0x1d0423d80e3144a 0x6436a841d0a56)))) (q (q (q (w 0xbfc0ed80a90da2 0x110c098809f0b82 0x14fc08b86cf099e 0xe1400d800b009a) (w 0x1e1431f8005028e 0x33c344401b8072 0x71426b823f0612 0x4e409b81a10a4a)) (q (w 0x153c30588e10c96 0x1e1435882df0432 0x1400580390d46 0x1a4c06284ec803b) (w 0x13421a8147003a 0x1ebc31f88370052 0x1400581170036 0x244200ec0390f0a))) (q (q (w 0x2fc04d88370de6 0x18fc00d8445003a 0x1c200dc0390f0a 0xdbc221832b0052) (w 0x18fc0a3804d0086 0x129200ec0390f0a 0x10622288370052 0x104097824302f5)) (q (w 0x2c04d83c50132 0x18fc0028147003a 0x6c39180390f0a 0x6e00280390f0a) (w 0x71200ec2df0f89 0x6e2020c65d060e 0x10e47885e50bfa 0xe2c1c78a1d0795)))))) (q (q (q (q (q (w 0x133c00540778652 0xcac0e480c70142 0x1e14002814700ee 0x26601c863f018a) (w 0x114127825f0d11 0x26404a800b044e 0xe8402186cf09d2 0xcb400d86c10d46)) (q (w 0xe41a780050686 0x16ca021c3f7075e 0xcb400d86c10742 0xc2421b831e808b) (w 0x1f142ea86310c96 0x6ec2a8854f0f4a 0x1b3c27482df0da2 0x107448c86d5008a))) (q (q (w 0x10c2008407082e 0x1b04351863f018a 0x13a2021c0390036 0x1b542d986cf0852) (w 0xcb431f83a1083a 0xb7c21440458072 0x6c36086a309d2 0x132c0cf40998d26)) (q (w 0x2a61c6832b075a 0x30e2958915064d 0x1b4421183090389 0x13a4061847b0922) (w 0x1b5405483a1014a 0x1a4c16f80450132 0x1a8c00d86c10086 0x1e141a780050686)))) (q (q (q (w 0xf2a054c0390c7e 0xca403bc077012a 0x1004274824d075a 0x51c04c86d50152) (w 0x141a187850c7e 0x1a4c16f8045069e 0x1a8c00d86c10086 0x16cc36740438072)) (q (w 0x6c36083a10086 0x192c1b54043865a 0x143428585d10c62 0xa0c291854f0376) (w 0x18fc20e86d5080e 0x24b2022c2df0072 0x4242e4868902fe 0x1b3c0058365097e))) (q (q (w 0x1b0400284e9078e 0x49c36680450d26 0x1b5420382df0da2 0x1dc01c863f083a) (w 0x1e141d08147080a 0x1bcc1bc84171232 0x7ea03bc0390c7e 0x2fc06c812d044e)) (q (w 0x6c0a3807701be 0x1ba402186a30f0a 0xe431f86f3071e 0x2661e083fe80ef) (w 0x2941ec86850081 0x2640a3840307fe 0x7cc34440998142 0x10c41b280e88153))))) (q (q (q (q (w 0x1c406a812d01ea 0x13431f814700d2 0x126434440718f0a 0x15ec2bb860100e2) (w 0x1a8c002800b0d82 0x14ec1d78403014a 0xe403b83ff066a 0x13404c801b0086)) (q (w 0x1a8c3c280050016 0x10c03b88170d26 0x100a038c0390c7e 0x10c03b8071017e) (w 0xe435880390c7e 0x9e44ae87448087 0x1de25e885a80e3 0x26628287030a41))) (q (q (w 0x129449d823300e1 0x1e140a383250052 0x1a4a038c2790072 0x175c40b83af09b6) (w 0x1b444b480710686 0x47c021800509ce 0x141453887750c82 0x153c3258099097a)) (q (w 0xe435186d50d9a 0x24dc27386d080e3 0x26425e8071080e 0x1b5435180430a0a) (w 0xe4366854f0c96 0x30e05f80fc80e3 0x1b442ae80f1121d 0xdc41c984bd0992)))) (q (q (q (w 0x31e36a854f0c62 0x1bcc06381b90d9d 0x1b342bd8601080e 0x1e2063c039009a) (w 0x31c201834306aa 0x10c0a388b7075e 0x6c36086a307f2 0x47c061800b009a)) (q (w 0xe40388785000a 0x13406a8078818f 0x1bac1ca84d8819f 0x1e8425e84c90da2) (w 0xd94367832b0726 0x1b041d783c10862 0x153c318857b0c02 0x35406f85d681ab))) (q (q (w 0x3d411380730052 0x294067812d007a 0x51c005804d018e 0xe43c28043000a) (w 0x1c4061801b07f2 0x254514403d823e 0x26c3a984010656 0x89c03a4071817e)) (q (w 0x30e0a380ce80e7 0x100a063c04d00f1 0x89c1a1812d0186 0x31c014804d083a) (w 0x6c3c280050016 0x51c021803d0c7e 0x2c02680750072 0x51c0218785000a))))))) (q (q (q (q (q (q (w 0x11241ae40298072 0x18fc20e801b0052 0xd0a014c03d0072 0x2fc04d84031222) (w 0x18fc3c2841d0052 0xa60028039007a 0x1b3c25d846b0ed1 0x1b439e82b50b0a)) (q (w 0x9240af81d500ea 0xebc04a80970256 0x100420180ef004e 0x10c00281470f76) (w 0x26c05f80090052 0xf601c801b0d82 0x1b5420382790a45 0x11ec3fe8516812f))) (q (q (w 0x1ac2063c40709ca 0x1b42022c039008a 0x22ec3498045018e 0x1d2022c6d50a0a) (w 0x141404b804500da 0xfe401e841d0daa 0xde402a8391070e 0x140a3832b0d46)) (q (w 0x2fc00480430036 0xf621a80290ea6 0x2052022c41b1221 0x10bc21884af079e) (w 0x15ec53886010c46 0xddc1b28393097a 0x2422f84e90d9e 0x1b636080f500f6)))) (q (q (q (w 0x12f4538873f0131 0x19c30740978072 0x1a2439e83c2818f 0x25c1c9835f018e) (w 0x1b54202832d00da 0x25404982d70d46 0x4b409a841d01ea 0xcac01e805500e2)) (q (w 0xe40a383e9008a 0x1d4c05f80430036 0xe43c2809b0052 0x11647e8688807b) (w 0xa8c39c83530b75 0x197434980c5102e 0xf4351849d09c2 0x6c1fc858d086a))) (q (q (w 0xb7c36081090052 0xe4358801b0d46 0x51c039812c80db 0x2c026801b0086) (w 0xe43c28005007a 0x10c061407180da 0x1c4002803d0016 0x1e2049c0390f0a)) (q (w 0x1b6c03a4079804e 0xcac03c815f03b6 0x51c04984030676 0x2c02680290086) (w 0x27c0368005007a 0xe43c280710142 0xa4039835a8053 0x1e14005804d00da))))) (q (q (q (q (w 0x6c0028039028e 0x392014c03d0086 0x51c1ad8135044e 0x1c0c3e2406d8f0a) (w 0x10c036843507f2 0x107436a801b0d46 0x1401e800b009a 0x1b601c80290f0a)) (q (w 0x1cfc42784350b51 0x213a038c78514e2 0x10c113807107f2 0x105c20d832b0036) (w 0x1e1401e841d0daa 0x1b416b80390052 0x1e14005804d00ea 0x1401c8147007a))) (q (q (w 0x6e01c863f0086 0xbdc09540298e4e 0xd94307403d813e 0x1b3c025832d00b2) (w 0x150436084471162 0x2844748543018a 0x4540de81310256 0x14c17c85c50016)) (q (w 0x6c002814702ba 0x10e01c87850c7e 0x23a406289cf10b9 0x51c00d803d0262) (w 0xb3c4ae404b804e 0xe431f801b053e 0x1e9445586b080db 0x107436a806d080e)))) (q (q (q (w 0x18fc021815f0052 0x15d4539406d8072 0x1c438686d480e3 0x9c50d86d10052) (w 0x1e14021815f0c7e 0x1c600d8039028e 0x1c2039c0c510b9 0x1c6014832909f6)) (q (w 0x170c27d80a10199 0x1272049c7850c7e 0x51c06680f3086a 0x1e204ac63f004e) (w 0x254050832b069e 0x12c16b806d00e2 0xa4004804302be 0x18fc3c28115007a))) (q (q (w 0x1e601c81470036 0x141400c858d06e5 0xe436880290a36 0xac425085348033) (w 0x153c32080190daa 0x28c19580790056 0x1c404980950142 0x12c16b806d00e6)) (q (w 0xf40af80090052 0xe431f8785022a 0x1d8c02181470036 0x45401e815f004e) (w 0x1e1431f801b028e 0x2742004c0430072 0xf4096815f004e 0x2c08880bf0136)))))) (q (q (q (q (q (w 0x6c00281470012 0x10c01c87850c7e 0x57c114809c8013 0x26c48880270656) (w 0x1bcc2528111017e 0x2402680550016 0x51c31f87850086 0x1600d80050072)) (q (w 0x1f32004c2050905 0x95416240198556 0x17c2b588390346 0x9fc13d83070e9e) (w 0xdb200dc5a50612 0x1772013c5690bc2 0x12d2008c00f0022 0x98a014c033006a))) (q (q (w 0x864131402b816e 0xf60db86888073 0x10e365832f0dc1 0x282c29e83dd07c1) (w 0x87a025c05313e6 0x15b42cc405f803e 0x1c637886c080db 0x159c02e81050f41)) (q (w 0x98c14281710b2e 0x15442df821912ea 0x1e6154857c80e7 0xe2049c4cd1501) (w 0x174407f4039816e 0x2562aa87250a9e 0x25e34b832f0d21 0x1b4436782df011d)))) (q (q (q (w 0x26e28782e0811f 0x184a04ec9e10521 0x2972050c4550ade 0x1c040f640a38ade) (w 0x1643a440bf83de 0x15ec2bb81410187 0x1a4a063c071018b 0x1a8c36a80cd887a)) (q (w 0x31c2a885d50d62 0x126c0e9846c818f 0x6e421883610132 0x1a8c36a83b50212) (w 0x31c00286bf0d82 0x17f439284d308be 0xe9204cca710e7e 0x264067c68900e2))) (q (q (w 0x184c228849a81ab 0x6e41b380b50ade 0x1b541da81030932 0x35400286bf0d46) (w 0x15dc53885fd08be 0x264344857b0bee 0x31c06740998d82 0xc2c4298260818f)) (q (w 0x1ac43a2856705be 0x2dc3d081c700ba 0x15442df81090d26 0x15dc53885fd0206) (w 0x1435f857b0bee 0x7d416f819a819f 0x784067817f091a 0x3a206ac10908be))))) (q (q (q (q (w 0x42406a86890efe 0x31c00286bf0d46 0x284a04cc6c10132 0x5fc24a89070eae) (w 0xe94062868881ab 0x36608480c481af 0x1a2206ec1090749 0x1a8c36080dd01b2)) (q (w 0x3764eb856a81b3 0x157c02e82091411 0x4fc16d80b30446 0x1b5436882190856) (w 0x1a8c08486930e8a 0x36636080d90132 0x9ca06fc0990da1 0x19c0a481ed014a))) (q (q (w 0x182c10789710d12 0x169413c83070612 0x11a071c5510e0a 0x12e41d980a50fd6) (w 0x1435f8093089a 0x15bc4f184f681cb 0xf9c0f580b50576 0x1a2403382050292)) (q (w 0x1afc22f80e301ca 0x154438285a50baa 0x2dc02040e3800a 0xd9c1b080e30d26) (w 0x1dd408184310372 0x1c2c38285f70c02 0xed42a8857b14e2 0x26435186c100e2)))) (q (q (q (w 0x37c06c80050d7e 0x3660b082b68133 0x158204cc0990d61 0x30c1f640df85be) (w 0xd943bf81b90d12 0x42400286bf0d9e 0x1a8c274857b0c02 0x26636080c70132)) (q (w 0x2dc3518499019d 0x154438286bf0d26 0x31c04c845f000a 0x2a0c29040998d82) (w 0xb7c28288910f8a 0x19c187820103fa 0x192c2a885a50baa 0x238c0d940c38a9e))) (q (q (w 0x30e06183a4818f 0x272067c53f0131 0x38e16d82d90412 0x2a3a072c1731419) (w 0x2a2c29482070412 0x1d1405b81c481cf 0x11e434440ed8d26 0x1a8c00e86d481df)) (q (w 0xff414c401d886a 0x4c036817281e3 0x4140808711031a 0x35c033864d0eee) (w 0x1694129845f0186 0x144c0fc406d8aa2 0xcb4078843306be 0x31423c817f01ea)))))))) (q (q (q (q (q (q (q (w 0x134c36a806d0d12 0x17a404c801d08ba 0xd0200ec0cf0af6 0x1a2413c84790f96) (w 0x11ec36a806d0e26 0x153c320801d0fb2 0x33c351845d09a6 0x124c2388834803b)) (q (w 0x33c22e801d101e 0x9ec0d3820a803b 0x1e8c31488e10322 0x1a6c10c8a8b05be) (w 0x17441a884d30d56 0x1b600e80cf0a9e 0x174403680cd0d45 0x1b4200ec01d0a9e))) (q (q (w 0x117404986890456 0x1b92036c01d019e 0xa42061c69b035e 0x15ac2c889c3074a) (w 0xb6c16c80b3031a 0x157c1eb84411192 0x174434c841f07c6 0x3162a985730a9e)) (q (w 0x157c10c80e307ad 0x31434987451466 0x17442b980c30d46 0x74036854f0aa6) (w 0x1c4a00ec0cf08be 0x1ddc1848161123e 0x354344806701b6 0x16942a7864108ba)))) (q (q (q (w 0x1afa036c0050aa2 0x30e00286a301da 0x1a24033820501b5 0x30c03686d10126) (w 0x18fc35186d50d9e 0x1ac4067845d003a 0x1b631d8688803b 0x3e416e82570cbd)) (q (w 0xe12049c54f0ba2 0x50a00ec099003a 0x1c542a640998166 0xdfc36040c38746) (w 0x1a240d081f2818b 0x14841468a8c819b 0x1e8c41688910a4a 0x1a8c36a850505be))) (q (q (w 0x12a42a785d10c96 0x257435f40d589a6 0x162c446866b041e 0xf4c13c828b051e) (w 0x1a4c32085790412 0x154441687c50f7e 0xb7c32482870a9e 0x22d4282893708fa)) (q (w 0x1a8c36a86cd0da2 0x35600e84a901aa 0x35e0d384c10961 0x64441183cf0e59) (w 0x1f14448826505c6 0x192c30b86230f7e 0x20b42f385d10c82 0x153c2a98a7105be))))) (q (q (q (q (w 0x1a8c36a86cd0a0a 0x7406a86530d9e 0x69c0e884b081ab 0x3b60e5820a81c7) (w 0x3c60c882890415 0x182c03f82150ef1 0x35435840f38b0e 0x8241038a0881ab)) (q (w 0x1a4a07eca8b00ba 0x1fcc1de40ff8faa 0x196414685888227 0x1a8c16f882d0f46) (w 0x224425483a500ba 0x1c40a0854f0ba2 0x4562bd85770daa 0x195c083816f0441))) (q (q (w 0x1a2c20787d5131a 0x35400e86a50d42 0x10c421b8112823f 0x1741b289170702) (w 0x15dc0a0800d0c02 0x1a9c03885870af6 0xfa406a81150d42 0xb7c03882668227)) (q (w 0x42423741158d46 0x2ec34841238ebe 0x161c305825700fe 0x1e8c30a80d10246) (w 0x15dc1f4811305be 0x4542a785d10af6 0x1aac448811e8177 0x44c09180fe8227)))) (q (q (q (w 0x15dc2b980bb0d7e 0x153c2bd85530ba2 0x225c1ce40bb822a 0x224402d89ad0ac6) (w 0x9a089c54f0ba2 0x23641cf837b006a 0x3541c24027816a 0xb201ac6b10176)) (q (w 0xccc0818559016a 0x17dc2f485770b56 0x74366857b0c02 0xd400286bf0daa) (w 0x102c1d8402d8d82 0x4ec031805d0f26 0x1435f843107be 0x11c205882e8177))) (q (q (w 0x10dc05d842707de 0x15dc2fb81030872 0x1afc199857b0c02 0x13a40624047800a) (w 0x243a023c6c1008e 0x1bd42ae85470612 0x1b3401680468177 0xd403886d5003a)) (q (w 0x1afc20581ba805b 0xf4c05d4047800a 0x11c26188310c0a 0x11f42a786410c62) (w 0x10241bd85da808f 0x1e4c46c83df0816 0x17a400286bf008e 0x52c09b81390af6)))))) (q (q (q (q (q (w 0x2ee36a86cd084a 0xfd402e840b0821 0xccc0a28793038e 0x12ac25d86ce81ab) (w 0x35409d83df06be 0x1f142908383097a 0x1435f845b0a0a 0x17dc2bb854f0c96)) (q (w 0x3560d086cd0af6 0x174043856f077d 0x15dc0a281c707ea 0x12b419841038bee) (w 0x178c2f6836d074e 0xf7c1bd80370ade 0x4ec05a80af11b2 0xccc02380d50206))) (q (q (w 0x17a40a580050d7e 0x1b342a986170af6 0x2ec16f86590c16 0xb421286a30daa) (w 0x76358801d006a 0xb613f82090621 0x57a01ac0630131 0x59201bc6c913e6)) (q (w 0x1e8a023c1050202 0x174402e89d70476 0x153c2a8869f0446 0x1a8c36080710d26) (w 0x1d64200405d822a 0x18e41d83fb082a 0x17443d182790825 0x10643f740998a9e)))) (q (q (q (w 0x1ddc10a8046815f 0x18842348274808f 0x15dc29487e5014a 0x2ee2a986170af6) (w 0x83c15e81cf04e1 0x29445b83af09ee 0x15ec2bb85290282 0x1b4206ac5530c72)) (q (w 0x153c2e8809901be 0x19aa06fc6a3003a 0x134c0f080f109fa 0x19c02389f481e3) (w 0x3cc06b80f10d12 0x64429f86cf0ca6 0x174416f882d0f46 0x15e42d286a30a9e))) (q (q (w 0x23e2023c6cd0aa2 0x16441688f30342 0x14fc367865301aa 0x1b4411586890192) (w 0x188c351805d008e 0x7406f86cd14e2 0x177450280ba808f 0x99c3678653020a)) (q (w 0x134c366851b0a7e 0x20b43d182790322 0x1a8c2a785d105be 0x2ee36686bf0666) (w 0xd8c1d9847f0c09 0x194c459878908c6 0x99c07c853f0d9e 0xccc05d86d105be))))) (q (q (q (q (w 0x185c31180470d7e 0x153c325855314e2 0x17421280df0d9a 0x1741c286a3003a) (w 0x2ee0d588e0808f 0xd407e888f0281 0x226a01ac57b0aee 0x15dc472896b1482)) (q (w 0x1bc34440c98af6 0x15dc274877b01ab 0x19aa06fc6a30af6 0x13d42818533055e) (w 0x18e44548401075e 0x29c35f80a50aa6 0x37c10c80c9016e 0x3c03940c98d46))) (q (q (w 0x1e3413188a70202 0x15ec2bb85290b0e 0x1ce10c85530ae6 0x1a240d984a900dd) (w 0x7342bd85771402 0xbc2b4859d0cba 0x1cd405680b30446 0x117c03986c10212)) (q (w 0x8dc35180c901be 0x1bc03686ce80e7 0x1cc35182190a7e 0x1b41c2807280db) (w 0x1a8c395891c80db 0x7c036869280e7 0x32628886fa80db 0x7aa06fc41d1099)))) (q (q (q (w 0x3c62a885a50966 0x3ce0f183130629 0x3c4228823f09e5 0x223c30980f30e22) (w 0x9e401c816902c6 0x15cc31c85a50af2 0x154429c81390202 0x117c10c81d70aa6)) (q (w 0x7c34980b7028e 0x1a8c03680050d7e 0x34e0b080d281e3 0x15cc2bc82790072) (w 0x8642a985510a72 0x7c34980b7028e 0x1b435180050d7e 0xf22078c0f10d12))) (q (q (w 0x223c0d1856d0c26 0x27d416382c50202 0x154c31c82190cba 0x3e60b485510af2) (w 0x3e41598139057d 0x15e42d2814701e6 0x2dc29c82790aa2 0x154c2b980390432)) (q (w 0x7c34980050d7e 0x184c229807281e7 0x4e43bb8169111e 0x188c2a885a50d9e) (w 0x1afc05b81d70aaa 0x1a24078845f000a 0x13a400f806d0d26 0x9e4069407381e2))))))) (q (q (q (q (q (q (w 0x154c2b9853904c6 0x26fa069c5510af2 0x1bc03940f984f2 0x38a039c0f109d2) (w 0x169c309820d08a6 0x6340b489c3111e 0x1b3c09c80db0eee 0x155431185510b4a)) (q (w 0x36c3fd861a81b7 0x51c22f83030d9e 0x3c4036801f0d26 0x13a4344807309a6) (w 0x1a8c07884c701e2 0x1ce10c863a80db 0x3cc06dc16b0071 0x7c00286bf0d26))) (q (q (w 0x3c60cb868881c7 0x3ce10181ff0edd 0x982078c0f1046d 0x3c207ec16b1322) (w 0xf441dd40f180de 0x1c2081c4f709e6 0x47e07881158a7e 0x2b401781cd018d)) (q (w 0x36006865d0e6a 0x1a4a017c53f01e1 0x161c2bb8141001a 0x3c4254801f0af6) (w 0x3c4274811f03c2 0x54c13c87cc818f 0x4243b582631192 0x154c2b98689003e)))) (q (q (q (w 0x1c1a08fc21900da 0x37a091c2c101e6 0x9f423288a708f6 0x184c12e89ed08aa) (w 0x223c16081a30406 0x1af40a985ff0c8a 0x185c2b9813d0166 0x1b43b586f70aa6)) (q (w 0x48a06fc109003e 0x37c294826300c2 0x41437b8a7d0ed6 0x154c2b9801f0212) (w 0x37e03685510b4a 0xe94078853f023d 0x37a08fc0c70d12 0x47c1d284a9070a))) (q (q (w 0x1a4c063868901e2 0x1c842ff40c7803e 0x34c34440df82d6 0x37a069c21901c6) (w 0x1435f80b70272 0x2dc0a380d281bf 0x154c2b986930d7e 0x34e00f80c7000a)) (q (w 0x58432c80f904c1 0x15cc0fb81f90342 0x7c34981470aa6 0x6543b740e380b2) (w 0x98431980a10346 0x18402d80f3042e 0x38c344831b11a2 0x34c3d085730c2e))))) (q (q (q (q (w 0x1b3436880710aa6 0x1b407884a9005e 0x1a4c00286bf016e 0x1d52017c01f018e) (w 0x24cc18b80910a5a 0x196427182d7113a 0x7dc0fc81a10046 0x2dc0a086bf00b2)) (q (w 0x7c2bd85870aee 0x340a0402380da 0x361f982cb0aee 0x1b3c03780730d11) (w 0x45402dc01f0d26 0x1a4c0f0800c80e7 0x1cc02d84a9003e 0x19f413c8a66801b))) (q (q (w 0x15cc16b82e51192 0x23442a9860b030e 0x864039800d0d12 0x36036801f0d26) (w 0x36006838500e1 0x3400f80230d25 0x3600682ef005e 0x1b3415589290f25)) (q (w 0x38402f879b02be 0x1afc05b8147045a 0x8e00f8693000a 0x1435f80b703ad) (w 0x1962017c01f0d26 0x6ac06f80fd05ae 0x1bc2a986890ae6 0x1afc05b81470d9e)))) (q (q (q (w 0x1b3400f8693000a 0x1b4006811500b7 0x8c017868880bf 0x1b4006805b00be) (w 0x98c030863c801b 0x8e2a985730a52 0xcc0e5856d0b3d 0x2cc09e85ff0c8a)) (q (w 0x34351402f815a 0x28e4085881a801b 0x114427b405b896e 0x1b60ba868880bf) (w 0x1a22037c1c30d11 0x5f434440718382 0x2460c0868880e7 0x1a22050c1f50d11))) (q (q (w 0x5fc34440c7837e 0x37e0f8868881a7 0x612034c0690d11 0x7842dc40e183c2) (w 0x3c644f868881c7 0x198a079c6470d11 0xeac34440f983c2 0x42e136868881fb)) (q (w 0x182200bc1e1002d 0x2074344411583c2 0x48e4008688823f 0x280a093c62d0d11) (w 0x1f4c344412d83c2 0x4de26b8688825f 0x1a2209cc1df0d11 0xe64344406b80d6)))))) (q (q (q (q (q (w 0x4f600286be8277 0x6a00ec00d0039 0x2e44c7401b8162 0xaec0b582630162) (w 0x6e00d88c8827f 0xe43ea800f13d9 0x11ec456400f90d2 0xcb41d784670f5a)) (q (w 0x98c05284030802 0x154c30b85510b7e 0x51600686b08287 0x52635184a9012a) (w 0x52e0a4800d0585 0x12da0a1c41d0285 0x54609e86c10212 0x52e0a586a30a7e))) (q (q (w 0x158c30983b900bd 0x158a02fc5710ad6 0x98c05880b9058e 0x36c35941539072) (w 0x8f413f813e81b7 0x16941f2874b0e0e 0x14da09fc5510b7e 0x56642280c91082)) (q (w 0x14fc0a481510d45 0x1720a8c4e90293 0x1a720b7c1450a7e 0x15442df800d01b6) (w 0x234400d40db827a 0x5bc09e80db0d46 0x15442bc85bf04a6 0x27200dc4e902a2)))) (q (q (q (w 0x232416d82d9031a 0x15442df87bf0e96 0x23342e7409d8432 0xb7c2ea85bf0af2) (w 0x2e40b4826281b7 0x17e0d1805e82a3 0x33a0b4c0db0aa1 0x1aba067c01b001a)) (q (w 0xb1c02f405b80b6 0xc1c13d827f058a 0x18e40a8805b02d2 0x15442a985bf0af2) (w 0x1a8a02dc219027a 0x17e00686b10132 0x2660a580cf0036 0x1a8c22f84a900b5))) (q (q (w 0x3429f81490132 0x279200dc4e90036 0xd427b8363079e 0x1b4432988b30ab6) (w 0x155431180930e56 0x154c31c8219084a 0x3435186b10036 0x3435186b1012a)) (q (w 0x16e26286c0806b 0xd601a805d0289 0xbec08681050081 0x2dc01c8657031e) (w 0x86409e85510b7e 0x141406b85090073 0xee427985550c46 0x154c31c844f09ee))))) (q (q (q (q (w 0x18fc068813d0432 0xd436786cd0d46 0x1b6201ac01b001a 0x135448e404185fa) (w 0x1ad43ca81891142 0x24e12986b30d6e 0x5ac45083051191 0x1a7204cc2190c52)) (q (w 0x15442d2800d0126 0x155431185530c2e 0x2fa049c0350036 0x5ac2e687b7072e) (w 0x1a9443686a70d52 0x154c30b85510b4a 0xd400d85550c46 0x279c36f40bf8126))) (q (q (w 0x2fc04980350036 0x41610c80ba819f 0xb7c0b581530279 0x41436b80cf01b6) (w 0xd404980bf0432 0x15442d285bf0af2 0xb1c06e40358036 0xb8416f80e7040e)) (q (w 0x8642a885790da2 0x25413f827b0506 0x1a8c0a2845f013a 0x15d40d74035806a) (w 0xb7c00d86cf0da2 0xc2432b40938d46 0x4f43e3850905c2 0x86416f85510b7e)))) (q (q (q (w 0x514049851b0da2 0xd4351801b0d9e 0x1adc05586b4806b 0x6c01a800d0d3a) (w 0x12fc17480888127 0x24c05d86ce8113 0x1a8c10c80350036 0x6c351808f006b)) (q (w 0x23e0a2801d0a36 0x26c13d82110cad 0x15442df86d10e56 0x7428d813d0d9e) (w 0x51400d80350d46 0x7f43834035811e 0xc14163408f834a 0x2e4058813f0ac6))) (q (q (w 0x19bc41c81430d7e 0x16940b5809904c6 0x8642a885790b7e 0x1002049c28104f2) (w 0x29c35f8665083a 0x8644ba8657014a 0x161c08083ba812b 0x55c05387870be2)) (q (w 0x2540ca810d001e 0x142406b84f7075e 0x1ae435987950a0e 0x15442df87050d6a) (w 0x146c2aa86230c2e 0x3e2a986390432 0x9fc41680ed11c1 0x134c007824b04f6))))))))) (q (q (q (q (q (q (q (q (w 0xd400686a30432 0x942007c01d0036 0x1744186874b05ce 0x2562a986170a9e) (w 0x9ec04cc27f13f9 0x1a940b5808f012a 0x34353869d10da 0x15442d2803509a6)) (q (w 0x26e00d85530c2e 0x1e5431485491239 0x155431186b50d72 0x24c06d409d8432) (w 0x26c04e81050dae 0x154400e851b001e 0xe2007c01b001a 0x13dc28285090772))) (q (q (w 0x113c06880d709e6 0x4f400686cd0c7e 0x154c31c800f0d9e 0x86400d85550c46) (w 0xe1402e400f8d46 0x134201cc145001e 0x1640ee807500aa 0xd941d083df09ce)) (q (w 0x1b341c286c10c5e 0x1b3c09e81470f0a 0x6c0078035001a 0x17c01a400f8072) (w 0x127a01cc01d001e 0x6c22e8039000a 0xe601a801d001e 0xd4129800d04d5)))) (q (q (q (w 0xe400d801d001e 0x6e11e8088801f 0x11a01ac00f0d25 0xd60a28035001a) (w 0x18ac36083d5087d 0x1a4037853f0152 0x4f4366863f0546 0xadc3ad85de8073)) (q (w 0x17dc15180390016 0x1a4c00e812f0af6 0xd4006863f001e 0x1f5c3f187928073) (w 0x9bc15b847b014a 0x113c0b0846304ea 0xa8c01c86cf0bba 0x160c37e83330c7e))) (q (q (w 0x7409e800d0d9a 0xe600780350d26 0x11e060807304e9 0x9bc10780cd11c1) (w 0x1f1c281890b00d2 0x11c351800b05be 0x13a4367863f0546 0x3401a800f0d26)) (q (w 0xa8c0a28039045e 0xd4349800d0c7e 0x1b0201cc01d001e 0x38c05285590a7e) (w 0x15ec2fb800f0d26 0x3e2023c13d0d9a 0x3040128179052a 0x960078693028e))))) (q (q (q (q (w 0x11c36781ab11e5 0x3aa023c6cd0d46 0x11c15b80bd002e 0x18fc1518785004a) (w 0xd40078693001a 0x3a200bc039003a 0x9bc10782df13ea 0x1554392863f0546)) (q (w 0x11e1028998804b 0x51402381610049 0x160c3988039002e 0xd4349800d0d46) (w 0x4ec00bc01d001e 0x1a4c006863f0da2 0x9600e800f006a 0x4ac1da81170d81))) (q (q (w 0x27c10784f7009a 0x9bc15b844d0016 0x51c4758667136a 0x4f41518785000a) (w 0x1a4c006863f0f22 0x11c0a24039801e 0x154c31c803902c2 0x1b442c18731002e)) (q (w 0xe601a8025003a 0x13fc475404789d2 0x1e44151800504de 0x18fc36880170072) (w 0x3400e800f0d26 0x1cdc1ed4017806a 0x58414985a10c46 0x11c36781ab002e)))) (q (q (q (w 0x1b4401c80250d46 0x96006863e802f 0x1e2a01cc0d90015 0x14fc005805b017a) (w 0x1a4c15186a30216 0x3f401c4047801e 0x11c36785270bba 0xccc2a88579028a)) (q (w 0xa8c09787850d9a 0x740078693004a 0x5c0068035027a 0x247403b8462804b) (w 0x1a8c00b86cf089e 0xf4c1a482ac8073 0x15642d5870b016a 0x14fc3608109076a))) (q (q (w 0x236441f83a10072 0x1a8c0a686cd0666 0x18042fb85e90a36 0x1bf453886231346) (w 0x19c00e813d0b06 0x96012800d006a 0x220c04f80550269 0x287c3d384e1108a)) (q (w 0x18fc3c282a30842 0xd43498147001a 0x5c0128491001e 0xec01b4025803a) (w 0xea406484e9070a 0x3431f82a302b2 0x5c012800f0d26 0x57a01bc01d006a)))))) (q (q (q (q (q (w 0xdc169804b092a 0x1a4c01287850c7e 0x3400e8035028e 0xae4006c017001e) (w 0x5e2a0800c801f 0x1b8424386370e25 0x762a786410d2e 0x32012c5430019)) (q (w 0xbc400640358452 0xe617b800c806f 0x3201dc0710019 0x46c0064047823a) (w 0x13608c800c8097 0x3202ac2f50019 0xb54006405b8222 0x17e00781b480bb))) (q (q (w 0x32034c00f0439 0xf4006406f8e4e 0x1c6063800c807b 0x32039c2d10019) (w 0xbe40064075859e 0x2262c9800c80ef 0x32049c8f70019 0x3c1c4409b91d2)) (q (w 0x27e4af800c813b 0x32054c40d0019 0x3c08740ab9146 0x2d6394800c8163) (w 0x3205cc9250019 0x13c00640bb8fc2 0x2f613b800c809f 0x32001c00f0005)))) (q (q (q (w 0x4a400640bf8e8e 0x31e09c800c8183 0x6c2006c1770019 0x3c01740c9801e) (w 0x20444384f6801f 0x13a017c0ad00fe 0x13c2036c2a100da 0x3fa066c88712ca)) (q (w 0x1b72067c5510e0a 0x5c06a40d19186 0x36614187be81af 0x36e0d0803b0539) (w 0x13a071c1610141 0xf406f815f052e 0xcdc064406d80da 0x1512064c365089e))) (q (q (w 0x1b0419983b506ca 0x37e09e86cf0d9a 0x17a431381250191 0x15ec1c085830aee) (w 0x1b3436086cf1306 0x1bc012801701be 0x1b0c47986c48193 0x276411840df8d8e)) (q (w 0x15d434c40e78dc6 0x1b5a074c69b0d2e 0x37e06f8559065e 0x1ad4357829b0cf1) (w 0x3b601280da81d7 0x1df207cc7430f7d 0x2ac0c580f90176 0x1bc16b80f101d2))))) (q (q (q (q (w 0x32400b80ed00ba 0x3e601d80d481d3 0x1d82039c07301d1 0x3f60af808911ce) (w 0x3a403a80e7006a 0x39e03980c901e2 0x97207fc0fb0d5d 0x16fc10786930e8a)) (q (w 0x32441481610aa2 0x5c07380e908ba 0x1bc03980c901e2 0x1a4c06c86b080e7) (w 0x153c32084ee81b3 0xa0c282803b007a 0x1b5407c80730d62 0x3fc07540e78d26))) (q (q (w 0x3ec14d40e98cf2 0x1a5c348867501d7 0x1b2c075868681f7 0xcbc35740eb8dc2) (w 0x48c05f40ff8d6a 0x41619786c08203 0x42609e86cf004a 0x2ac36a82d701b1)) (q (w 0x39c02e80c901e2 0x2ac4ed80fc81b3 0x3f607380c901e2 0x22c200889902b5) (w 0x8c4275815f0126 0x2a085c0c901e2 0x1d40858035008a 0x36406480e7023e)))) (q (q (q (w 0x116039801708ba 0x15442df80e304b9 0x3a407d80eb0506 0x3f4012820f008a) (w 0x116073801701b2 0x1ec402cc059115d 0x3fc04b80b70506 0x9402286bf0086)) (q (w 0x39c06c820f01fa 0x1bc00b8109002e 0x47c06786be8087 0x3d4064804b017e) (w 0x36c01d804308ba 0x13407c8784808b 0x116021804501b6 0x10c064804b0201))) (q (q (w 0x2fc02d8166809b 0x10c07a80c9023e 0x1ce026803b08ba 0x1cc35f82cd012d) (w 0xec02180f5009a 0x1e1402d8100809b 0x11402681470182 0x1bc01d80430192)) (q (w 0x13606a8784808b 0x11e023804b0015 0x502025c09100d5 0x11402180f500b2) (w 0x180a02cc57b0aee 0x2d433e842d008e 0x15ec300813d01ea 0x10c06480d70096))))))) (q (q (q (q (q (q (w 0x3ca02dc059008a 0x2d40264007800e 0x16c274800700b2 0x1c6a003c043008a) (w 0x1c00680d311f6 0x49c47540438192 0x3bc04f80bd0042 0x1c422e87c108e6)) (q (w 0x10c069803b007a 0x34c05080c9000e 0x1e03780c9000e 0x26a010c2a7062d) (w 0xe44063403b8176 0x100420a80570266 0x25a01ec077000e 0x15442df802b8056))) (q (q (w 0xf435f88eb02c2 0x24c10784eb0116 0xec0af807700ba 0x32400b845d01e2) (w 0x31201dc02501da 0xec01ec75d0dda 0x4da01dc025002e 0x1054028813310d6)) (q (w 0x14cc29884970016 0xaa005c0c9000e 0x2c35f88eb02c2 0x91c12085510b7e) (w 0x1741078035048a 0x3401280c90072 0x2e076803b002e 0x9400580170079)))) (q (q (q (w 0x5c07a81668017 0x12c0058047016a 0x2e03780c901da 0x18c049808d01e5) (w 0x1ee45058359100a 0x11741db80b902be 0x36064801700de 0x5c006815d0ecd)) (q (w 0x324003800b0922 0x15fc03680a08017 0x2c06480d3000e 0x2e3ee86ca800f) (w 0x1b3434980670bfd 0x1b3a006c1a1000e 0x10ec362402b9112 0x6405540358aea))) (q (q (w 0x6602a80250016 0x6401a84590d8d 0x15dc16b80550cfa 0x202200cc0250af6) (w 0x239c00586cf0eba 0x174107867712d6 0x192c2bd85770032 0x942a986390a9e)) (q (w 0xaa005c00d002e 0xae02a801985ae 0x1a0c42f88470ce1 0x154015869906ea) (w 0x9744c385388057 0x9e434985530ae6 0x83c4b3815f0112 0x15dc015805d11ce))))) (q (q (q (q (w 0x5c2a7864b0af6 0xabc18b402b804a 0x34015800a806b 0x19435b400b800e) (w 0x21bc20f898c801b 0xe610281988057 0x1a34007c00f0281 0x19451880670d66)) (q (w 0x1c4d185770952 0x3e00785288077 0x229435a403d80ce 0xec35986bb0d1a) (w 0x19400385830dfa 0x2c006800b000e 0x1ab42d1400d800e 0x1bf435986bb02d6))) (q (q (w 0x154c2b9802b0b06 0x1b7414180c28077 0x7425f878f0cb6 0xac01d8205002e) (w 0x34002813d0d26 0x153c2a986310ae6 0x263a002c00b000e 0x6840f3809b00f6)) (q (w 0x12a401e86b2801b 0xe200ec9a30aee 0x18400685830e62 0xb416b827b0012) (w 0x741028a110f86 0x160c398854f0ba2 0x76115868c801b 0x17cc081400d801a)))) (q (q (q (w 0x1dcc2b786070426 0x8c01780b3016e 0x5ac4798481035a 0x1acc35a81890f2a) (w 0x1b5a011c5830dfa 0x1ec04d401b8036 0x5ac383898f0342 0xb5c13d80610036)) (q (w 0x28443e1802d0dfe 0x17442a88023040a 0x160c398854f0c62 0x29c43ba8623003a) (w 0x972006c51b001a 0xf200ec21304f6 0x26404a402b8952 0xb602086df011e))) (q (q (w 0x1bf42b9801d0056 0x160c2a985770e62 0x1b6443786b71346 0x2c003800d0d32) (w 0x1a002c0050a36 0xce431e400d91a2 0x23cc2ee848104c6 0x1acc35a818902d6)) (q (w 0x1843b986ce8057 0x98c0f6827f0436 0x344c6801d03d2 0x1c05b802b040a) (w 0x1bf43988693027a 0x362a985730b06 0x2c00286d1002e 0x1afc158803e800b)))))) (q (q (q (q (q (w 0x15dc007400b8cda 0x76033800f8af6 0xae109827d04b9 0x113c2b6848502ad) (w 0xbc05981ad034a 0x1bf429485ff001e 0x5ac01586390b06 0x19c01cc5530ae6)) (q (w 0x27ea01ec0070077 0x2cc0c981ad0ade 0x14a432285ff005e 0x5ac23285530c72) (w 0x19c01fc5830dfa 0x134c01e80d10dc2 0x22541dd403d800e 0x122c30e861f0bde))) (q (q (w 0x14743d683cd069a 0x58c12c825b0f4a 0x2cc282854f0c82 0xa140c9851c8087) (w 0xac0f681ef0ee6 0xbc05980458086 0x15dc29488690282 0x1cc42a786410af6)) (q (w 0x154c31c85730b06 0x1b7403385050dae 0xf62698007007a 0x4426080310ee1) (w 0x462ff82c9096a 0x1f1429083831301 0xe04380030472 0xc0b680150bb9)))) (q (q (q (w 0x15dc29481410052 0x18e4279864b0af6 0x160c37e82650aa6 0x19c001c54f0c82) (w 0x221c34d89650d2e 0x18e401e8695019a 0x1400380170aa6 0x21a4053800a8063)) (q (w 0x2e2bd85770a52 0x3e007844f007d 0x3a008c7730021 0x3e28d84d300ce) (w 0x20dc361403f800e 0x53c02988950262 0xb5c17382eb112e 0xabc0c487bf0e96))) (q (q (w 0x14bc299847b04f2 0x2bc20e84010eb2 0x2cc05386bf0cda 0x21a40a0815f014a) (w 0x15ec2bb800b0a52 0xfc00385830dfa 0xc400b800700ce 0x15bc247400b800a)) (q (w 0x7b400a83470326 0x1a4a018c5dd0242 0x72c327400b8016 0x19142ff83090322) (w 0x84c01fc06709a6 0x2dc0b5826104c6 0x154c2b9813d0d26 0x2c00286cd000e))))) (q (q (q (q (w 0x1c00e86cc800b 0x1b3a005c6930952 0x124339401d91e6 0x98c05386cf02aa) (w 0x17410782410632 0x160c37e801d0342 0x5ac01b85530ae6 0x86c0308010803b)) (q (w 0x1b7c33b8039090a 0x8d400e86e50082 0x154c31c85830dfa 0x12fc01286248023) (w 0x1b0a00ec6d90dae 0x15ac01289d7044a 0x740d281ad02ae 0x1b5c36e84bf0e2a))) (q (q (w 0x15dc11a80110db2 0x462a786310af6 0x4400ec0370041 0x189c11580228023) (w 0x862c185530c72 0x8e010803b0dc9 0x146c010802d0d6d 0x1cc411a816b0046)) (q (w 0x6a010c5830dfa 0x81450887090506 0x4401086d90d66 0x1a4c2a786310ba2) (w 0x2e00280070016 0xdf2008c7990b05 0x58c06e401b815a 0x7b429481a5035a)))) (q (q (q (w 0x19c2c187310022 0x1e2010c235000e 0x3dc20e867f029e 0x29c4eb86bf0cda) (w 0x14a44348141014a 0x26b2011c57b0aee 0x224c01181e50036 0x8400e86b3112e)) (q (w 0x2c0028235007a 0x1b5c00385530ae6 0x3c01e401b802e 0x1c00d80170016) (w 0x6940178164801f 0x440f68529035a 0x154c31c85830e62 0x1a340fe81648023))) (q (q (w 0x8d428d801d0062 0x2594001401b89a6 0xa400d869b019a 0x14a40a08011005e) (w 0x15ec2bb823500ce 0x154c31c85830e62 0x3c34b88870d2a 0x14003800b002e)) (q (w 0x15cc01f898c8017 0x1c366816b0aa6 0x2c349813d046a 0x1cec02e400f800a) (w 0x2dc06f4011806e 0x57400881a1025a 0x4f42bd85f7001a 0x2c3498005028e)))))))) (q (q (q (q (q (w 0x1b44003800f002e 0x3d41d24005801e 0x7b2002c007000a 0x9ec3d9400b8196) (w 0xd944eb80b11126 0x100c196898b06d2 0x81436f8671083a 0x29c05680a50016)) (q (w 0x6401a400b8166 0x153c325866b0152 0xdd40548670801b 0x2c3588025001a) (w 0x1afc0a085d50bd2 0x29c2bd857710d2 0x5c2a885a50a52 0x2e0038067000e))) (q (q (w 0x6b41cd84370145 0xa744c186c11012 0x17a401286cf0daa 0x2cc056854f0c96) (w 0x36003857b0a52 0x1b7c37285f50089 0x153c32085bf001a 0x2b42a885a508be)) (q (w 0x50443485290166 0x19c003857b0aee 0x1c00b80050016 0x363b981ee8017) (w 0x7bc01582850ee5 0x1b5428280430a3a 0x295c070847b0d9e 0x153c32085bf08be)))) (q (q (q (w 0x1c0a0811509a6 0x2cc05685510b4a 0x15ec2bb88690a52 0x14005806708ba) (w 0x163498017000e 0x1c03380090d61 0x263688005003e 0x19c2a8834b0c99)) (q (w 0xe00185e68017 0xd143d3826900c5 0x12444698879093e 0x24002801708ba) (w 0x2540148164801f 0x1f4367844f05ce 0xc2008c7bf03fa 0x9e4014804f02c2))) (q (q (w 0x146c3678011089e 0x2c1d2864d00fa 0x1b3403385510b4a 0x32008c01709a6) (w 0x804449859102e6 0x3c008848c801b 0x3e0048005000e 0x224c2b6859101c9)) (q (w 0x13ca008c201112e 0x1a44c581ef095a 0x342d680150026 0x1414367800d9126) (w 0x117c12986d51122 0x18e42ea857b0bd2 0x19341d2807d0aa6 0x2c03385510b4a))))) (q (q (w 0x3c2468007002e 0x17c0f7400b800a 0x16540008013002b 0x7f403e88930022) (w 0x15ec2f4800c8003 0x15442d285530c72 0x20c2b2400d80ce 0x14a40308113010a)) (w 0x462a986390b0e 0x4e03f80810f59 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,411078713580404542099067230782862959763470),(1,20106926480519427773222075862729621518),(2,12214755360),(3,46),(4,16107069472),(5,15503089696),(6,157910128074225242218458814325073822015506),(7,16711049248),(8,4464630015532141379606),(9,63779392118803),(10,747805852612852412913304059914),(11,235),(18,219),(19,55497419014481076904577284605319725070),(20,58830448975883),(24,3367575879624170479068430520152726309609521162),(52,1378131176279400466),(55,114),(78,168229104672791),(104,9150639029324633497699),(130,119854485823575),(146,157236269940747),(158,704545),(178,31131758528153741401669642),(466,3154378778),(582,1499200),(651,1693419988130267224),(679,413),(680,432),(681,420),(683,66528171884636),(690,1666398390298755122),(694,222652312666118),(699,3514655),(701,428),(714,3186987),(722,3547439),(726,3186995),(746,3547457),(756,3514703),(760,3318099),(796,3449203),(806,3154378774),(895,15975173128199684227086),(991,35738154893344),(1030,33853944816841031007174696),(1096,1441218405574549536),(1097,1747432393037717551),(1099,1819489987075645487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x200cc48d0009 0x175436e86ff1122 0xccc01340018b4a 0x20342ab401b80fa) (w 0x15941dd8321079e 0x224c2f885ad00d2 0x1bfc0fe8201112e 0x6c00ec5d51122)) (q (w 0x18e42bd85e904a6 0x1f42a880670aa6 0x5200dc64d074a 0x7f444981650b2a) (w 0x49400ac5a50dfe 0x436a88910036 0x19c32683a500fa 0x15ec2bb84d304a6))) (q (q (w 0x12a400385510baa 0xfac23085168003 0x7bc034856509e6 0x41c01985ad003a) (w 0x50437f80151126 0x19042d2857b0aee 0x22442a986390a9e 0x4400985510baa)) (q (w 0x13cc04e87be8023 0x15b428482e70b62 0x7f4018816d02ca 0x1b7406886ff0052) (w 0x19c2a986390dc2 0xe9403e85510b4a 0x3437f40138c9a 0x1f42a880670dae)))) (q (q (w 0xa006c64d074a 0x342828011089e 0x19c00985051122 0x6400085510baa) (w 0x94c003800f0016 0x600484d3000a 0x409e81050d9d 0x378017004a)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1187,(R (R Z2219 u111 111) u123 123),Z3739⟩,⟨(R u1 Z421 1),Z1400,Z2654,Z3956⟩,⟨(R u15 Z630 15),(R Z1551 u126 126),(R Z2962 u123 123),(R u15 Z630 15)⟩,⟨Z962,(R u34 Z1916 34),Z3462,Z962⟩⟩,⟨⟨(R u65 Z129 65),(R Z1260 u17 17),Z2269,Z3800⟩,⟨Z498,Z1429,Z2693,Z4055⟩,⟨(R Z668 u79 79),(R u34 Z1723 34),(R Z3093 u59 59),(R Z668 u79 79)⟩,⟨Z1023,Z2011,Z3538,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),(R Z2351 u48 48),Z3858⟩,⟨Z546,Z1464,(R u62 Z2762 62),(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1794 u97 97) u103 103),(R u127 (R u125 Z3165 125) 127),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1064,Z2093,Z3582,Z1064⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1366 u31 31) u59 59),Z2598,Z3923⟩,⟨Z601,(R u62 Z1507 62),(R (R Z2906 u119 119) u128 128),Z4160⟩,⟨Z917,(R u39 Z1854 39),(R u63 Z3273 63),Z917⟩,⟨Z1129,(R u98 Z2158 98),Z3665,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1200,Z2226,Z3756⟩,⟨(R u65 Z437 65),Z1406,Z2665,(R (R Z4025 u48 48) u112 112)⟩,⟨(R u15 Z634 15),Z1623,(R u62 Z2972 62),(R u15 Z634 15)⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),Z3467,(R Z967 u81 81)⟩⟩,⟨⟨(R u72 Z185 72),Z1267,Z2283,Z3808⟩,⟨(R u15 Z519 15),Z1436,Z2700,Z4061⟩,⟨Z716,(R u98 Z1739 98),Z3112,Z716⟩,⟨Z1037,(R u72 Z2053 72),Z3546,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R (R Z2378 u112 112) u126 126),Z3868⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),Z2782,Z4130⟩,⟨(R u15 Z778 15),(R u34 Z1810 34),(R u62 Z3195 62),(R u15 Z778 15)⟩,⟨Z1076,(R Z2112 u97 97),Z3594,Z1076⟩⟩,⟨⟨(R u72 Z329 72),Z1375,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨Z611,(R u62 Z1515 62),(R (R (R Z2910 u88 88) u119 119) u128 128),Z611⟩,⟨Z934,(R u39 Z1868 39),Z3321,Z934⟩,⟨(R (R Z1151 u31 31) u55 55),Z2170,Z3686,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,Z2243,Z3773⟩,⟨(R u65 Z447 65),Z1420,Z2678,Z4040⟩,⟨Z650,(R Z1631 u31 31),Z2994,Z650⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),Z3495,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1285 u81 81),(R (R Z2302 u47 47) u61 61),Z3826⟩,⟨Z528,Z1440,(R (R Z2722 u55 55) u61 61),(R (R Z4070 u48 48) u112 112)⟩,⟨Z721,Z1754,(R (R Z3119 u123 123) u128 128),Z721⟩,⟨(R Z1044 u17 17),Z2065,Z3560,(R Z1044 u17 17)⟩⟩,⟨⟨Z282,(R u82 Z1332 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3879⟩,⟨Z565,(R u125 Z1491 125),(R (R Z2804 u114 114) u126 126),(R (R Z4137 u48 48) u112 112)⟩,⟨Z815,(R u98 Z1827 98),(R u62 (R Z3200 u61 61) 62),Z815⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3614,(R u18 Z1089 18)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z1390 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨Z616,Z1527,(R (R Z2933 u59 59) u61 61),Z616⟩,⟨(R Z940 u17 17),Z1888,Z3328,(R Z940 u17 17)⟩,⟨Z1167,(R (R Z2193 u47 47) u59 59),Z3704,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1248,Z2257,Z3789⟩,⟨Z455,Z1425,Z2682,Z4046⟩,⟨Z654,(R (R Z1655 u95 95) u128 128),(R (R Z3017 u114 114) u126 126),Z654⟩,⟨(R u82 Z999 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3505,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R u62 Z2337 62),Z3837⟩,⟨Z532,Z1447,Z2736,Z4076⟩,⟨(R u15 Z726 15),Z1766,(R u127 (R u125 Z3161 125) 127),(R u15 Z726 15)⟩,⟨Z1052,Z2080,Z3575,Z1052⟩⟩,⟨⟨Z300,Z1349,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3883⟩,⟨Z595,Z1501,(R Z2880 u55 55),Z4154⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R u63 (R u62 Z3266 62) 63),(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3632,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z1394,(R (R Z2646 u119 119) u123 123),Z3946⟩,⟨(R u15 Z621 15),Z1534,(R u125 Z2945 125),(R u15 Z621 15)⟩,⟨Z951,Z1905,Z3339,Z951⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z2200,Z3725,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1189,(R (R Z2221 u111 111) u123 123),Z3741⟩,⟨(R u1 Z423 1),Z1401,Z2655,Z3957⟩,⟨(R u15 Z631 15),Z1606,Z2965,(R u15 Z631 15)⟩,⟨Z963,(R u34 Z1922 34),Z3463,Z963⟩⟩,⟨⟨(R u65 Z130 65),Z1262,(R Z2271 u112 112),Z3803⟩,⟨(R Z510 u66 66),Z1430,(R Z2696 u114 114),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z670 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3094 u59 59),(R Z670 u79 79)⟩,⟨Z1025,(R u39 Z2014 39),Z3540,Z1025⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2362,Z3860⟩,⟨Z547,(R Z1468 u31 31),(R u62 Z2767 62),Z4127⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1795 u97 97) u103 103),(R u127 (R u125 Z3166 125) 127),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1065,Z2094,Z3589,Z1065⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3924⟩,⟨Z605,(R u62 Z1509 62),(R (R (R Z2907 u88 88) u119 119) u128 128),Z4162⟩,⟨Z922,(R u39 Z1855 39),Z3317,Z922⟩,⟨Z1130,(R u98 Z2160 98),Z3670,Z1130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1205 u8 8),Z2231,Z3763⟩,⟨(R u65 Z440 65),Z1407,(R Z2670 u50 50),Z4034⟩,⟨Z637,(R Z1628 u31 31),(R u62 Z2977 62),Z637⟩,⟨Z970,(R u98 Z1942 98),Z3488,Z970⟩⟩,⟨⟨(R u72 Z186 72),Z1273,(R (R Z2297 u47 47) u61 61),Z3809⟩,⟨Z522,Z1437,Z2710,Z4063⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3113,Z718⟩,⟨Z1038,(R u72 Z2056 72),Z3547,Z1038⟩⟩,⟨⟨Z244,(R u82 Z1328 82),(R (R Z2379 u112 112) u126 126),Z3873⟩,⟨(R Z559 u79 79),(R (R Z1473 u31 31) u61 61),Z2783,Z4131⟩,⟨(R u15 Z780 15),(R u34 Z1811 34),(R u62 Z3196 62),(R u15 Z780 15)⟩,⟨(R u18 Z1077 18),(R Z2115 u97 97),Z3595,(R u18 Z1077 18)⟩⟩,⟨⟨(R u72 Z332 72),Z1381,Z2623,(R (R Z3931 u48 48) u112 112)⟩,⟨Z612,(R u62 Z1516 62),Z2912,Z612⟩,⟨Z935,Z1872,Z3323,Z935⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,Z3691,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,(R Z2249 u48 48),Z3774⟩,⟨(R u65 Z449 65),Z1421,Z2679,(R (R Z4041 u48 48) u112 112)⟩,⟨Z651,Z1644,Z2995,Z651⟩,⟨(R u18 Z983 18),Z1955,Z3496,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1286 u81 81),(R Z2324 u111 111),Z3829⟩,⟨(R u15 Z529 15),Z1441,(R (R Z2724 u55 55) u61 61),Z4073⟩,⟨Z722,(R u39 Z1763 39),(R (R Z3120 u123 123) u128 128),Z722⟩,⟨(R Z1046 u17 17),Z2067,Z3561,(R Z1046 u17 17)⟩⟩,⟨⟨(R u72 Z287 72),Z1341,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3880⟩,⟨Z575,(R u125 Z1492 125),Z2859,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u72 Z817 72),(R u98 Z1828 98),(R u62 (R Z3201 u61 61) 62),(R u72 Z817 72)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3616,(R u18 Z1094 18)⟩⟩,⟨⟨(R u72 Z401 72),(R Z1391 u123 123),(R (R Z2642 u119 119) u123 123),Z3938⟩,⟨Z617,Z1528,(R (R Z2934 u59 59) u61 61),Z617⟩,⟨(R Z941 u17 17),(R (R Z1900 u97 97) u103 103),Z3333,(R Z941 u17 17)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z2195 u47 47) u59 59),Z3706,(R (R Z1176 u88 88) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1251,Z2258,Z3792⟩,⟨Z486,Z1426,Z2690,Z4048⟩,⟨Z663,(R (R (R Z1656 u88 88) u95 95) u128 128),Z3071,Z663⟩,⟨(R u82 Z1000 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3517,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),(R u62 Z2339 62),Z3848⟩,⟨Z536,Z1452,(R Z2749 u119 119),Z4077⟩,⟨(R u15 Z729 15),Z1780,(R u127 (R u125 Z3162 125) 127),(R u15 Z729 15)⟩,⟨Z1053,(R Z2086 u33 33),Z3577,Z1053⟩⟩,⟨⟨(R u15 Z314 15),Z1355,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3884⟩,⟨Z598,Z1502,(R Z2881 u55 55),Z4155⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R u63 (R u62 Z3268 62) 63),(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3635,(R u82 Z1120 82)⟩⟩,⟨⟨Z406,Z1395,Z2647,Z3951⟩,⟨(R u15 Z622 15),Z1538,Z2946,(R u15 Z622 15)⟩,⟨Z952,(R u34 Z1906 34),Z3341,Z952⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3733,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1191,(R (R Z2222 u111 111) u123 123),Z3745⟩,⟨(R u1 Z424 1),Z1403,Z2656,Z3958⟩,⟨(R u15 Z632 15),Z1617,(R u62 Z2966 62),(R u15 Z632 15)⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z3464,(R Z964 u81 81)⟩⟩,⟨⟨(R u72 Z172 72),Z1264,Z2276,Z3805⟩,⟨Z512,Z1432,(R Z2697 u114 114),Z4059⟩,⟨Z671,(R u98 Z1735 98),(R Z3096 u59 59),Z671⟩,⟨Z1027,(R u39 Z2017 39),Z3543,Z1027⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2364,Z3861⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u62 Z2768 62),Z4128⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1801 34),(R (R u125 Z3175 125) u126 126),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R Z1071 u81 81),Z2103,Z3591,(R Z1071 u81 81)⟩⟩,⟨⟨(R u39 Z319 39),Z1369,(R (R Z2616 u55 55) u59 59),Z3925⟩,⟨Z606,(R u62 Z1510 62),(R (R Z2908 u88 88) u119 119),Z4163⟩,⟨Z924,(R u39 Z1866 39),Z3318,Z924⟩,⟨Z1135,(R u98 Z2161 98),Z3682,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1208 u8 8),Z2233,Z3765⟩,⟨(R u65 Z443 65),Z1412,(R Z2671 u50 50),Z4035⟩,⟨Z638,(R Z1629 u31 31),(R u62 Z2978 62),Z638⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3489,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R Z2299 u47 47) u61 61),Z3813⟩,⟨(R u15 Z524 15),Z1438,Z2719,Z4068⟩,⟨Z719,Z1746,Z3117,Z719⟩,⟨Z1039,(R (R Z2058 u103 103) u112 112),Z3553,Z1039⟩⟩,⟨⟨(R u72 Z275 72),(R u82 Z1329 82),Z2488,Z3874⟩,⟨(R Z560 u79 79),Z1478,Z2795,(R (R Z4135 u48 48) u112 112)⟩,⟨(R u15 Z783 15),(R u34 Z1813 34),(R u62 (R Z3198 u61 61) 62),(R u15 Z783 15)⟩,⟨(R u18 Z1081 18),(R u34 Z2119 34),Z3596,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z1388 u95 95),Z2624,Z3934⟩,⟨Z613,(R u62 Z1519 62),Z2921,Z613⟩,⟨Z936,(R Z1877 u33 33),Z3325,Z936⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,Z3696,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1242,Z2252,Z3786⟩,⟨(R u65 Z450 65),Z1423,Z2680,Z4044⟩,⟨Z652,(R (R Z1653 u88 88) u95 95),Z3007,Z652⟩,⟨(R u18 Z985 18),(R u39 Z1962 39),Z3498,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1288,Z2329,Z3830⟩,⟨(R u15 Z530 15),Z1442,(R (R Z2726 u55 55) u61 61),Z4074⟩,⟨Z723,(R u39 Z1764 39),(R Z3121 u123 123),Z723⟩,⟨(R Z1048 u17 17),Z2076,Z3572,(R Z1048 u17 17)⟩⟩,⟨⟨(R u72 Z288 72),Z1343,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3881⟩,⟨Z593,(R Z1494 u95 95),Z2872,(R (R Z4139 u48 48) u112 112)⟩,⟨(R u72 Z820 72),(R u98 Z1829 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u72 Z820 72)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3619,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z1392 u95 95) u123 123),(R Z2644 u123 123),Z3944⟩,⟨Z618,Z1529,(R (R Z2935 u59 59) u61 61),Z618⟩,⟨Z948,(R (R Z1901 u97 97) u103 103),Z3335,Z948⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3719,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1256 u17 17),Z2259,Z3793⟩,⟨Z489,Z1427,Z2691,Z4050⟩,⟨Z664,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3086,Z664⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3521,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R u62 Z2348 62),Z3849⟩,⟨Z541,Z1453,Z2753,Z4114⟩,⟨(R u15 Z735 15),Z1781,(R u127 (R u125 Z3163 125) 127),(R u15 Z735 15)⟩,⟨Z1057,(R Z2088 u33 33),Z3578,Z1057⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z1363 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3885⟩,⟨Z599,Z1503,(R Z2883 u55 55),Z4156⟩,⟨(R u82 Z910 82),Z1850,(R u63 Z3269 63),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3639,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1398,Z2652,(R (R Z3952 u48 48) u112 112)⟩,⟨Z624,Z1540,Z2948,Z624⟩,⟨Z960,(R u34 Z1910 34),Z3424,Z960⟩,⟨Z1184,Z2211,Z3735,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1197,Z2223,Z3749⟩,⟨(R u1 Z426 1),Z1404,Z2664,Z3959⟩,⟨(R u15 Z633 15),Z1618,(R u62 Z2971 62),(R u15 Z633 15)⟩,⟨(R Z966 u81 81),(R u98 Z1936 98),Z3465,(R Z966 u81 81)⟩⟩,⟨⟨(R u72 Z184 72),Z1265,Z2281,Z3806⟩,⟨(R u15 Z518 15),Z1433,(R Z2699 u114 114),Z4060⟩,⟨Z703,(R u98 Z1736 98),Z3111,Z703⟩,⟨Z1032,(R (R Z2037 u8 8) u48 48),Z3545,Z1032⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R (R Z2376 u112 112) u126 126),Z3866⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),(R Z2776 u50 50),Z4129⟩,⟨Z777,(R u34 Z1802 34),(R u62 Z3194 62),Z777⟩,⟨(R Z1074 u81 81),Z2106,Z3593,(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1370,(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨Z607,(R u62 Z1513 62),(R (R (R Z2909 u88 88) u119 119) u128 128),Z4165⟩,⟨Z926,(R u39 Z1867 39),Z3319,Z926⟩,⟨Z1141,(R u98 Z2163 98),Z3684,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,Z2239,Z3769⟩,⟨(R u65 Z446 65),Z1413,(R Z2673 u50 50),Z4039⟩,⟨Z643,(R Z1630 u31 31),(R Z2989 u50 50),Z643⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z3491,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R (R Z2300 u47 47) u61 61),Z3823⟩,⟨(R u15 Z525 15),Z1439,(R (R Z2721 u55 55) u61 61),Z4069⟩,⟨Z720,(R u39 Z1751 39),(R (R Z3118 u123 123) u128 128),Z720⟩,⟨Z1043,Z2064,Z3559,Z1043⟩⟩,⟨⟨Z281,(R u82 Z1331 82),Z2499,Z3875⟩,⟨(R Z564 u79 79),(R u125 Z1480 125),(R (R Z2801 u114 114) u126 126),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u72 Z814 72),(R u98 Z1826 98),(R u62 (R Z3199 u61 61) 62),(R u72 Z814 72)⟩,⟨(R u18 Z1083 18),(R u34 Z2122 34),Z3613,(R u18 Z1083 18)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z1389 u95 95) u123 123),Z2630,Z3935⟩,⟨Z614,(R u62 Z1520 62),Z2922,Z614⟩,⟨Z937,Z1887,Z3327,Z937⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),Z3697,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1247,Z2253,Z3787⟩,⟨(R u65 Z452 65),Z1424,Z2681,Z4045⟩,⟨Z653,(R (R (R Z1654 u88 88) u95 95) u128 128),(R (R Z3016 u114 114) u126 126),Z653⟩,⟨(R u82 Z998 82),(R u39 Z1971 39),Z3500,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R u62 Z2335 62),Z3835⟩,⟨(R u15 Z531 15),Z1444,(R u125 Z2735 125),Z4075⟩,⟨(R u15 Z725 15),(R u39 Z1765 39),(R (R Z3122 u123 123) u128 128),(R u15 Z725 15)⟩,⟨Z1051,Z2077,Z3574,Z1051⟩⟩,⟨⟨Z293,Z1344,Z2525,Z3882⟩,⟨Z594,Z1500,Z2878,Z4153⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R u63 (R u62 Z3265 62) 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),Z3620,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z3945⟩,⟨(R u15 Z620 15),Z1532,(R (R Z2938 u59 59) u61 61),(R u15 Z620 15)⟩,⟨Z950,(R (R Z1904 u97 97) u103 103),Z3337,Z950⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z2198,Z3722,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1259 u17 17),Z2265,Z3799⟩,⟨Z497,Z1428,Z2692,Z4054⟩,⟨(R Z667 u79 79),(R u34 Z1719 34),(R Z3092 u59 59),(R Z667 u79 79)⟩,⟨(R Z1021 u88 88),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3524,(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R u62 Z2349 62),Z3854⟩,⟨Z542,Z1455,(R u62 Z2755 62),(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z1792,(R u127 (R u125 Z3164 125) 127),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1063,(R Z2089 u33 33),Z3579,Z1063⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1364 u31 31) u59 59),Z2594,Z3886⟩,⟨Z600,(R u62 Z1504 62),(R Z2884 u55 55),Z4158⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1852,(R u63 Z3271 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1126 u88 88),(R u98 Z2157 98),Z3641,(R Z1126 u88 88)⟩⟩,⟨⟨(R u1 Z420 1),Z1399,Z2653,Z3955⟩,⟨Z628,(R Z1548 u126 126),(R u125 Z2956 125),Z628⟩,⟨Z961,(R u34 Z1911 34),Z3445,Z961⟩,⟨Z1186,(R (R Z2217 u111 111) u123 123),Z3738,Z1186⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
